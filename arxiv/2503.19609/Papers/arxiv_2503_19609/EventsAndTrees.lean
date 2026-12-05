module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Thibault, Joseph Lenormand, Catalin
   Hritcu, "Nanopass Back-Translation of Call-Return Trees for Mechanized Secure Compilation
   Proofs", arXiv:2503.19609, https://arxiv.org/abs/2503.19609. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Events, Well-Formed Traces, and Call-Return Trees

Formalizes cross-compartment call-return events, compartment-local observable projections,
abstract call stacks, well-formed trace sets, and call-return trees with their determinacy
invariants and tree-construction functions from Sections 4.1 and 5.2 of `arXiv:2503.19609`.

## Main definitions

- `Event`, `Trace`, `LocalEvent`, `projectEvent`, `projectTrace`: cross-compartment call/return
  events and compartment-local observable projections.
- `CallStack`, `LocalStack`, `projectStack`, `wfStackTrace` (Listing 6, `lst:wf-stack-trace`),
  `WfTrace`, `WfTraceSet`: well-bracketed traces and context-deterministic trace sets.
- `Tree`, `Branches` (Listing 2, `lst:tree-type`), `BranchMem`, `BranchStep`, `HasPath`.
- `uniqueCurrentTree`, `uniqueCurrentBranches` (Listing 3, `lst:unique-current-tree`),
  `DeterministicTree`, `DeterministicBranches`, `NotInBranches` (Listing 4,
  `lst:deterministic-tree`), `AlternatingTree`, `AllEdgesTree`.
- `treeOfTrace`, `branchOfTrace`, `addTraceToTree`, `addTraceToBranch`, `treeOfTraceList`
  (Listing 5, `lst:initialization-functions`).

## Main results

- `alternatingTrace_projectTrace`, `wfStackTrace_of_wfTraceAux`: structural properties of
  well-formed traces.
- `treeHasPath_addTraceToTree_iff`, `treeHasPath_treeOfTraceList_iff`: exact path
  characterization for tree construction from trace lists.
- `deterministicTree_treeOfTraceList`, `alternatingTree_treeOfTraceList`,
  `uniqueCurrentTree_treeOfTraceList`: preservation of all tree determinacy invariants.
-/

public section

namespace Papers.arxiv_2503_19609

universe u v w

/-! ### Cross-Compartment Events and Local Projections -/

/-- A cross-compartment call or return event (Sections 2, 4.1, and 5.2 of `arXiv:2503.19609`,
generalized with procedure identifiers `ProcId` as in Listing 6 and Section 5). -/
inductive Event (CompId : Type u) (ProcId : Type v) where
  /-- Cross-compartment call from `curComp` to procedure `proc` of `nextComp` with argument
  `arg`. -/
  | call (curComp : CompId) (proc : ProcId) (arg : Int) (nextComp : CompId)
  /-- Cross-compartment return from `curComp` to `nextComp` with return value `val`. -/
  | ret (curComp : CompId) (val : Int) (nextComp : CompId)
  deriving DecidableEq, Repr

/-- A finite trace prefix is a list of cross-compartment events. -/
abbrev Trace (CompId : Type u) (ProcId : Type v) := List (Event CompId ProcId)

section Events

variable {CompId : Type u} {ProcId : Type v}

namespace Event

/-- The compartment relinquishing control in an event (`cur_comp_of_event`). -/
@[expose] def curComp : Event CompId ProcId → CompId
  | .call c _ _ _ => c
  | .ret c _ _ => c

/-- The compartment receiving control in an event. -/
@[expose] def nextComp : Event CompId ProcId → CompId
  | .call _ _ _ c => c
  | .ret _ _ c => c

/-- The pair `(curComp, nextComp)` of compartments involved in an event (`compartments(e)`). -/
@[expose] def compartments (e : Event CompId ProcId) : CompId × CompId :=
  (e.curComp, e.nextComp)

/-- An event is genuinely cross-compartment when its source and target compartments differ. -/
@[expose] def IsCrossComp (e : Event CompId ProcId) : Prop :=
  e.curComp ≠ e.nextComp

/-- The source compartment of a call event. -/
@[simp]
theorem curComp_call (c₁ : CompId) (p : ProcId) (z : Int) (c₂ : CompId) :
    (Event.call c₁ p z c₂).curComp = c₁ := rfl

/-- The source compartment of a return event. -/
@[simp]
theorem curComp_ret (c₁ : CompId) (z : Int) (c₂ : CompId) :
    (Event.ret (ProcId := ProcId) c₁ z c₂).curComp = c₁ := rfl

/-- The target compartment of a call event. -/
@[simp]
theorem nextComp_call (c₁ : CompId) (p : ProcId) (z : Int) (c₂ : CompId) :
    (Event.call c₁ p z c₂).nextComp = c₂ := rfl

/-- The target compartment of a return event. -/
@[simp]
theorem nextComp_ret (c₁ : CompId) (z : Int) (c₂ : CompId) :
    (Event.ret (ProcId := ProcId) c₁ z c₂).nextComp = c₂ := rfl

/-- Characterization of `IsCrossComp` on a call event. -/
theorem isCrossComp_call {c₁ c₂ : CompId} {p : ProcId} {z : Int} :
    (Event.call c₁ p z c₂).IsCrossComp ↔ c₁ ≠ c₂ := Iff.rfl

/-- Characterization of `IsCrossComp` on a return event. -/
theorem isCrossComp_ret {c₁ c₂ : CompId} {z : Int} :
    (Event.ret (ProcId := ProcId) c₁ z c₂).IsCrossComp ↔ c₁ ≠ c₂ := Iff.rfl

end Event

/-- Compartment-local observable view of a cross-compartment event.
A compartment observes its own outgoing calls/returns, incoming `(proc, arg)` pairs on calls,
and incoming return values `val`, without observing the caller identity of incoming calls or
events strictly between other compartments. -/
inductive LocalEvent (CompId : Type u) (ProcId : Type v) where
  /-- Outgoing call to `(callee, proc)` with argument `arg`. -/
  | outCall (callee : CompId) (proc : ProcId) (arg : Int)
  /-- Incoming call to local procedure `proc` with argument `arg`. -/
  | inCall (proc : ProcId) (arg : Int)
  /-- Outgoing return of value `val`. -/
  | outRet (val : Int)
  /-- Incoming return of value `val`. -/
  | inRet (val : Int)
  deriving DecidableEq, Repr

namespace LocalEvent

/-- Returns `true` iff the compartment itself has control and emits the event. -/
@[expose] def isOutgoing : LocalEvent CompId ProcId → Bool
  | .outCall _ _ _ => true
  | .outRet _ => true
  | .inCall _ _ => false
  | .inRet _ => false

/-- An outgoing call targets a distinct compartment from `C`. -/
@[expose] def NoSelfOutCall (C : CompId) : LocalEvent CompId ProcId → Prop
  | .outCall callee _ _ => callee ≠ C
  | _ => True

end LocalEvent

/-- Projects a global event `e` onto the local observation of compartment `C`, returning `none`
when `C` is not involved in `e`. -/
@[expose] def projectEvent [DecidableEq CompId] (C : CompId) :
    Event CompId ProcId → Option (LocalEvent CompId ProcId)
  | .call c₁ p z c₂ =>
    if c₁ = C then some (.outCall c₂ p z)
    else if c₂ = C then some (.inCall p z)
    else none
  | .ret c₁ z c₂ =>
    if c₁ = C then some (.outRet z)
    else if c₂ = C then some (.inRet z)
    else none

/-- Filters and projects a global trace onto the local event sequence of compartment `C`. -/
@[expose] def projectTrace [DecidableEq CompId] (C : CompId) (m : Trace CompId ProcId) :
    List (LocalEvent CompId ProcId) :=
  m.filterMap (projectEvent C)

/-- Empty trace projects to the empty local trace. -/
@[simp]
theorem projectTrace_nil [DecidableEq CompId] (C : CompId) :
    projectTrace (ProcId := ProcId) C [] = [] := rfl

/-- Projecting `e :: tra` when `e` projects to `some le` prepends `le`. -/
theorem projectTrace_cons_some [DecidableEq CompId] {C : CompId} {e : Event CompId ProcId}
    {le : LocalEvent CompId ProcId} (h : projectEvent C e = some le) (tra : Trace CompId ProcId) :
    projectTrace C (e :: tra) = le :: projectTrace C tra := by
  simp [projectTrace, h]

/-- Projecting `e :: tra` when `e` does not involve `C` drops `e`. -/
theorem projectTrace_cons_none [DecidableEq CompId] {C : CompId} {e : Event CompId ProcId}
    (h : projectEvent C e = none) (tra : Trace CompId ProcId) :
    projectTrace C (e :: tra) = projectTrace C tra := by
  simp [projectTrace, h]

/-- Projecting a call onto its caller yields `outCall`. -/
@[simp]
theorem projectEvent_call_left [DecidableEq CompId] (c₁ : CompId) (p : ProcId) (z : Int)
    (c₂ : CompId) :
    projectEvent c₁ (.call c₁ p z c₂) = some (.outCall c₂ p z) := by
  simp [projectEvent]

/-- Projecting a cross-compartment call onto its callee yields `inCall`. -/
theorem projectEvent_call_right [DecidableEq CompId] {c₁ c₂ : CompId} (hne : c₁ ≠ c₂)
    (p : ProcId) (z : Int) :
    projectEvent c₂ (.call c₁ p z c₂) = some (.inCall p z) := by
  simp [projectEvent, hne]

/-- Projecting a call onto an unrelated compartment yields `none`. -/
theorem projectEvent_call_other [DecidableEq CompId] {C c₁ c₂ : CompId} (h₁ : c₁ ≠ C)
    (h₂ : c₂ ≠ C) (p : ProcId) (z : Int) :
    projectEvent C (.call c₁ p z c₂) = none := by
  simp [projectEvent, h₁, h₂]

/-- Projecting a return onto the returning compartment yields `outRet`. -/
@[simp]
theorem projectEvent_ret_left [DecidableEq CompId] (c₁ : CompId) (z : Int) (c₂ : CompId) :
    projectEvent (ProcId := ProcId) c₁ (.ret c₁ z c₂) = some (.outRet z) := by
  simp [projectEvent]

/-- Projecting a cross-compartment return onto the receiving compartment yields `inRet`. -/
theorem projectEvent_ret_right [DecidableEq CompId] {c₁ c₂ : CompId} (hne : c₁ ≠ c₂) (z : Int) :
    projectEvent (ProcId := ProcId) c₂ (.ret c₁ z c₂) = some (.inRet z) := by
  simp [projectEvent, hne]

/-- Projecting a return onto an unrelated compartment yields `none`. -/
theorem projectEvent_ret_other [DecidableEq CompId] {C c₁ c₂ : CompId} (h₁ : c₁ ≠ C)
    (h₂ : c₂ ≠ C) (z : Int) :
    projectEvent (ProcId := ProcId) C (.ret c₁ z c₂) = none := by
  simp [projectEvent, h₁, h₂]

/-- Every cross-compartment event projected onto `C` satisfies `NoSelfOutCall C`. -/
theorem noSelfOutCall_of_projectEvent [DecidableEq CompId] {C : CompId}
    {e : Event CompId ProcId} {le : LocalEvent CompId ProcId}
    (hcross : e.IsCrossComp) (hproj : projectEvent C e = some le) :
    le.NoSelfOutCall C := by
  cases e with
  | call c₁ p z c₂ =>
    simp only [Event.IsCrossComp, Event.curComp, Event.nextComp] at hcross
    simp only [projectEvent] at hproj
    split at hproj
    · rename_i h₁
      cases hproj
      exact fun h ↦ hcross (h₁.trans h.symm)
    · split at hproj
      · cases hproj; trivial
      · cases hproj
  | ret c₁ z c₂ =>
    simp only [projectEvent] at hproj
    split at hproj
    · cases hproj; trivial
    · split at hproj
      · cases hproj; trivial
      · cases hproj

/-! ### Abstract Call Stacks and Well-Formed Traces -/

/-- A cross-compartment call-stack frame `(caller, proc, callee)` (Listing 6,
`lst:wf-stack-trace`). -/
abbrev StackFrame (CompId : Type u) (ProcId : Type v) := CompId × ProcId × CompId

/-- Abstract cross-compartment call stack. -/
abbrev CallStack (CompId : Type u) (ProcId : Type v) := List (StackFrame CompId ProcId)

/-- Compartment-local stack frame recording whether an active cross-compartment call involving
the compartment is outgoing (to `callee`) or incoming. -/
inductive LocalFrame (CompId : Type u) where
  /-- Frame for an outgoing call to `callee` awaiting a return. -/
  | outgoing (callee : CompId)
  /-- Frame for an incoming call awaiting a return from this compartment. -/
  | incoming
  deriving DecidableEq, Repr

/-- Compartment-local view of the cross-compartment call stack. -/
abbrev LocalStack (CompId : Type u) := List (LocalFrame CompId)

/-- Projects the global abstract call stack onto the local stack of compartment `C`. -/
@[expose] def projectStack [DecidableEq CompId] (C : CompId) :
    CallStack CompId ProcId → LocalStack CompId
  | [] => []
  | (c₁, _, c₂) :: st =>
    if c₁ = C then .outgoing c₂ :: projectStack C st
    else if c₂ = C then .incoming :: projectStack C st
    else projectStack C st

/-- Updates a compartment's local stack across a single local event. -/
@[expose] def stepLocalStack (st : LocalStack CompId) :
    LocalEvent CompId ProcId → LocalStack CompId
  | .outCall callee _ _ => .outgoing callee :: st
  | .inCall _ _ => .incoming :: st
  | .outRet _ => st.tail
  | .inRet _ => st.tail

/-- Stepping a local stack on `outCall` pushes `outgoing callee`. -/
@[simp]
theorem stepLocalStack_outCall (st : LocalStack CompId) (callee : CompId) (p : ProcId) (z : Int) :
    stepLocalStack st (.outCall callee p z) = .outgoing callee :: st := rfl

/-- Stepping a local stack on `inCall` pushes `incoming`. -/
@[simp]
theorem stepLocalStack_inCall (st : LocalStack CompId) (p : ProcId) (z : Int) :
    stepLocalStack st (.inCall p z) = .incoming :: st := rfl

/-- Stepping a local stack on `outRet` pops the top frame. -/
@[simp]
theorem stepLocalStack_outRet (st : LocalStack CompId) (z : Int) :
    stepLocalStack st (LocalEvent.outRet (ProcId := ProcId) z) = st.tail := rfl

/-- Stepping a local stack on `inRet` pops the top frame. -/
@[simp]
theorem stepLocalStack_inRet (st : LocalStack CompId) (z : Int) :
    stepLocalStack st (LocalEvent.inRet (ProcId := ProcId) z) = st.tail := rfl

/-- The empty global stack projects to the empty local stack. -/
@[simp]
theorem projectStack_nil [DecidableEq CompId] (C : CompId) :
    projectStack (ProcId := ProcId) C [] = [] := rfl

/-- Projecting a call frame onto its caller prepends `outgoing`. -/
theorem projectStack_cons_left [DecidableEq CompId] (c₁ : CompId) (p : ProcId) (c₂ : CompId)
    (st : CallStack CompId ProcId) :
    projectStack c₁ ((c₁, p, c₂) :: st) = .outgoing c₂ :: projectStack c₁ st := by
  simp [projectStack]

/-- Projecting a cross-compartment call frame onto its callee prepends `incoming`. -/
theorem projectStack_cons_right [DecidableEq CompId] {c₁ c₂ : CompId} (hne : c₁ ≠ c₂)
    (p : ProcId) (st : CallStack CompId ProcId) :
    projectStack c₂ ((c₁, p, c₂) :: st) = .incoming :: projectStack c₂ st := by
  simp [projectStack, hne]

/-- Projecting a call frame onto an unrelated compartment leaves the local stack unchanged. -/
theorem projectStack_cons_other [DecidableEq CompId] {C c₁ c₂ : CompId} (h₁ : c₁ ≠ C)
    (h₂ : c₂ ≠ C) (p : ProcId) (st : CallStack CompId ProcId) :
    projectStack C ((c₁, p, c₂) :: st) = projectStack C st := by
  simp [projectStack, h₁, h₂]

/-- **Listing 6 (`lst:wf-stack-trace`, Section 5.2)**: Checks that a remaining trace `tra` is
well-bracketed with respect to the current abstract call stack `st`. -/
@[expose] def wfStackTrace [DecidableEq CompId] :
    Trace CompId ProcId → CallStack CompId ProcId → Bool
  | [], _ => true
  | .call c₁ p _ c₂ :: tra', st => wfStackTrace tra' ((c₁, p, c₂) :: st)
  | .ret c₁ _ c₂ :: tra', (c₂', _, c₁') :: st' =>
    decide (c₁ = c₁') && decide (c₂ = c₂') && wfStackTrace tra' st'
  | .ret _ _ _ :: _, [] => false

/-- Checks that `tra` is well-bracketed, cross-compartment, and follows control transfers
starting from active compartment `active` and call stack `st`. -/
@[expose] def wfTraceAux [DecidableEq CompId] (active : CompId) :
    Trace CompId ProcId → CallStack CompId ProcId → Bool
  | [], _ => true
  | .call c₁ p _ c₂ :: tra', st =>
    decide (c₁ = active) && decide (c₁ ≠ c₂) && wfTraceAux c₂ tra' ((c₁, p, c₂) :: st)
  | .ret c₁ _ c₂ :: tra', (c₂', _, c₁') :: st' =>
    decide (c₁ = active) && decide (c₁ ≠ c₂) &&
      decide (c₁ = c₁') && decide (c₂ = c₂') && wfTraceAux c₂ tra' st'
  | .ret _ _ _ :: _, [] => false

/-- A trace `m` is well-formed from initial compartment `mainComp` when it is cross-compartment,
tracks active control transfer from `mainComp`, and is well-bracketed from the empty stack. -/
def WfTrace [DecidableEq CompId] (mainComp : CompId) (m : Trace CompId ProcId) : Prop :=
  wfTraceAux mainComp m [] = true

/-- Characterization of `WfTrace` in terms of `wfTraceAux`. -/
theorem wfTrace_iff [DecidableEq CompId] (mainComp : CompId) (m : Trace CompId ProcId) :
    WfTrace mainComp m ↔ wfTraceAux mainComp m [] = true :=
  Iff.rfl

/-- Extracts `wfTraceAux mainComp m [] = true` from `WfTrace mainComp m`. -/
theorem WfTrace.wfTraceAux [DecidableEq CompId] {mainComp : CompId} {m : Trace CompId ProcId}
    (h : WfTrace mainComp m) : wfTraceAux mainComp m [] = true :=
  h

/-- Every control-flow well-formed trace satisfies Listing 6's `wfStackTrace`. -/
theorem wfStackTrace_of_wfTraceAux [DecidableEq CompId] {active : CompId}
    {m : Trace CompId ProcId} {st : CallStack CompId ProcId}
    (h : wfTraceAux active m st = true) :
    wfStackTrace m st = true := by
  induction m generalizing active st with
  | nil => rfl
  | cons e tra ih =>
    cases e with
    | call c₁ p z c₂ =>
      simp only [wfTraceAux, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ih h.2
    | ret c₁ z c₂ =>
      cases st with
      | nil => simp [wfTraceAux] at h
      | cons fr st' =>
        rcases fr with ⟨c₂', p, c₁'⟩
        simp only [wfTraceAux, Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [wfStackTrace, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨h.1.1.2, h.1.2⟩, ih h.2⟩

/-- A well-formed trace satisfies `wfStackTrace m [] = true`. -/
theorem WfTrace.wfStackTrace [DecidableEq CompId] {mainComp : CompId}
    {m : Trace CompId ProcId} (h : WfTrace mainComp m) :
    wfStackTrace m [] = true :=
  wfStackTrace_of_wfTraceAux h

/-- Alternating control polarity along a list of events: starting from `hasCtrl`, every event
matches `hasCtrl` under `isOut` and flips `hasCtrl` for the tail. -/
def AlternatingTrace {E : Type u} (isOut : E → Bool) : Bool → List E → Prop
  | _, [] => True
  | hasCtrl, e :: es => isOut e = hasCtrl ∧ AlternatingTrace isOut (!hasCtrl) es

/-- Every trace satisfying `wfTraceAux active m st = true` projects to a strictly alternating
sequence of local events for every compartment `C`. -/
theorem alternatingTrace_projectTrace [DecidableEq CompId] (C : CompId) {active : CompId}
    {m : Trace CompId ProcId} {st : CallStack CompId ProcId}
    (h : wfTraceAux active m st = true) :
    AlternatingTrace LocalEvent.isOutgoing (decide (C = active)) (projectTrace C m) := by
  induction m generalizing active st with
  | nil => trivial
  | cons e tra ih =>
    cases e with
    | call c₁ p z c₂ =>
      simp only [wfTraceAux, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨rfl, hne⟩, hrest⟩
      by_cases hC₁ : C = c₁
      · subst hC₁
        have hne' : C ≠ c₂ := hne
        simp only [projectTrace, List.filterMap_cons, projectEvent_call_left]
        refine ⟨by simp [LocalEvent.isOutgoing], ?_⟩
        have hih := ih hrest
        simpa [projectTrace, hne'] using hih
      · by_cases hC₂ : C = c₂
        · subst hC₂
          have hne' : c₁ ≠ C := hne
          simp only [projectTrace, List.filterMap_cons, projectEvent_call_right hne']
          refine ⟨by simp [LocalEvent.isOutgoing, hC₁], ?_⟩
          have hih := ih hrest
          simpa [projectTrace, hC₁] using hih
        · have h₁ : c₁ ≠ C := fun h ↦ hC₁ h.symm
          have h₂ : c₂ ≠ C := fun h ↦ hC₂ h.symm
          simp only [projectTrace, List.filterMap_cons, projectEvent_call_other h₁ h₂]
          have hih := ih hrest
          simpa [projectTrace, hC₁, hC₂] using hih
    | ret c₁ z c₂ =>
      cases st with
      | nil => simp [wfTraceAux] at h
      | cons fr st' =>
        rcases fr with ⟨c₂', p, c₁'⟩
        simp only [wfTraceAux, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨⟨rfl, hne⟩, _⟩, _⟩, hrest⟩
        by_cases hC₁ : C = c₁
        · subst hC₁
          simp only [projectTrace, List.filterMap_cons, projectEvent_ret_left]
          refine ⟨by simp [LocalEvent.isOutgoing], ?_⟩
          have hih := ih hrest
          simpa [projectTrace, hne] using hih
        · by_cases hC₂ : C = c₂
          · subst hC₂
            simp only [projectTrace, List.filterMap_cons, projectEvent_ret_right hne]
            refine ⟨by simp [LocalEvent.isOutgoing, hC₁], ?_⟩
            have hih := ih hrest
            simpa [projectTrace, hC₁] using hih
          · have h₁ : c₁ ≠ C := fun h ↦ hC₁ h.symm
            have h₂ : c₂ ≠ C := fun h ↦ hC₂ h.symm
            simp only [projectTrace, List.filterMap_cons, projectEvent_ret_other h₁ h₂]
            have hih := ih hrest
            simpa [projectTrace, hC₁, hC₂] using hih

/-- Every local event in the projection of a well-formed trace satisfies `NoSelfOutCall C`. -/
theorem noSelfOutCall_projectTrace [DecidableEq CompId] (C : CompId) {active : CompId}
    {m : Trace CompId ProcId} {st : CallStack CompId ProcId}
    (h : wfTraceAux active m st = true) :
    ∀ le ∈ projectTrace C m, le.NoSelfOutCall C := by
  induction m generalizing active st with
  | nil => intro _ hmem; cases hmem
  | cons e tra ih =>
    cases e with
    | call c₁ p z c₂ =>
      simp only [wfTraceAux, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨_, hne⟩, hrest⟩
      intro le hmem
      simp only [projectTrace, List.filterMap_cons] at hmem
      cases hproj : projectEvent C (.call c₁ p z c₂) with
      | none =>
        rw [hproj] at hmem
        exact ih hrest le hmem
      | some le₀ =>
        rw [hproj] at hmem
        cases hmem with
        | head => exact noSelfOutCall_of_projectEvent (e := .call c₁ p z c₂) hne hproj
        | tail _ hmem' => exact ih hrest le hmem'
    | ret c₁ z c₂ =>
      cases st with
      | nil => simp [wfTraceAux] at h
      | cons fr st' =>
        rcases fr with ⟨c₂', p, c₁'⟩
        simp only [wfTraceAux, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨⟨_, hne⟩, _⟩, _⟩, hrest⟩
        intro le hmem
        simp only [projectTrace, List.filterMap_cons] at hmem
        cases hproj : projectEvent C (.ret c₁ z c₂) with
        | none =>
          rw [hproj] at hmem
          exact ih hrest le hmem
        | some le₀ =>
          rw [hproj] at hmem
          cases hmem with
          | head => exact noSelfOutCall_of_projectEvent (e := .ret c₁ z c₂) hne hproj
          | tail _ hmem' => exact ih hrest le hmem'

/-- A finite set (represented as a list) of traces `S` is well-formed with respect to initial
compartment `mainComp` and context compartment partition `ctx` when:
1. every trace `m ∈ S` is well-formed (`WfTrace mainComp m`);
2. every context compartment `C` (`ctx C = true`) behaves deterministically whenever it has
   control: if two traces in `S` agree on `C`'s local history `p` and `C` emits an outgoing event
   next, then both traces emit the same local event. -/
structure WfTraceSet [DecidableEq CompId] (mainComp : CompId) (ctx : CompId → Bool)
    (S : List (Trace CompId ProcId)) : Prop where
  /-- Every trace in `S` is cross-compartment and well-bracketed from `mainComp`. -/
  wf_mem : ∀ m ∈ S, WfTrace mainComp m
  /-- Determinacy of context compartments when they have control (Section 4.1). -/
  ctx_det : ∀ C, ctx C = true → ∀ m₁ ∈ S, ∀ m₂ ∈ S,
    ∀ (p : List (LocalEvent CompId ProcId)) (e₁ e₂ : LocalEvent CompId ProcId),
      List.IsPrefix (p ++ [e₁]) (projectTrace C m₁) →
      List.IsPrefix (p ++ [e₂]) (projectTrace C m₂) →
      e₁.isOutgoing = true → e₁ = e₂

/-! ### Call-Return Trees and Determinacy Invariants -/

end Events

section Trees

variable {E : Type u} {A : Type v} {B : Type w}

mutual
  /-- **Listing 2 (`lst:tree-type`, Section 4.1)**: Call-return tree with node annotations in
  `A` and branch labels in `E`. -/
  inductive Tree (E : Type u) (A : Type v) where
    /-- A tree node carrying annotation `info` and child branches `children`. -/
    | node (info : A) (children : Branches E A)
    deriving Repr

  /-- Branch list of a call-return tree (`branches` in Listing 2). -/
  inductive Branches (E : Type u) (A : Type v) where
    /-- Empty branch list. -/
    | bnil
    /-- A branch labeled by event `ev` leading to subtree `child`, followed by `rest`. -/
    | bcons (ev : E) (child : Tree E A) (rest : Branches E A)
    deriving Repr
end

namespace Tree

/-- Extracts the annotation stored at the root of a tree. -/
@[expose] def rootInfo : Tree E A → A
  | .node a _ => a

/-- Extracts the child branches at the root of a tree. -/
@[expose] def rootBranches : Tree E A → Branches E A
  | .node _ br => br

end Tree

mutual
  /-- Maps a function over all node annotations of a tree, preserving its branching structure. -/
  @[expose] def mapInfoTree (f : A → B) : Tree E A → Tree E B
    | .node a br => .node (f a) (mapInfoBranches f br)

  /-- Maps a function over all node annotations in a branch list. -/
  @[expose] def mapInfoBranches (f : A → B) : Branches E A → Branches E B
    | .bnil => .bnil
    | .bcons e t br => .bcons e (mapInfoTree f t) (mapInfoBranches f br)
end

/-- Membership of a labeled child `(e, t)` in a branch list. -/
inductive BranchMem {E : Type u} {A : Type v} (e : E) (t : Tree E A) : Branches E A → Prop where
  /-- The pair `(e, t)` is the head branch. -/
  | here (rest : Branches E A) : BranchMem e t (.bcons e t rest)
  /-- The pair `(e, t)` appears in the tail of the branch list. -/
  | there {e' : E} {t' : Tree E A} {rest : Branches E A} :
    BranchMem e t rest → BranchMem e t (.bcons e' t' rest)

/-- Single-event tree reduction `T ──e──▶ T'` (Figure 4, `fig:basis-step`): `T'` is a child of
`T` along a branch labeled by `e`. -/
def BranchStep {E : Type u} {A : Type v} (t : Tree E A) (e : E) (t' : Tree E A) : Prop :=
  BranchMem e t' t.rootBranches

/-- Characterization of `BranchStep` in terms of `BranchMem`. -/
theorem branchStep_iff {E : Type u} {A : Type v} {t t' : Tree E A} {e : E} :
    BranchStep t e t' ↔ BranchMem e t' t.rootBranches :=
  Iff.rfl

/-- Multi-event path from root `t` along event list `es` ending at subtree `t'`. -/
inductive HasPath {E : Type u} {A : Type v} : Tree E A → List E → Tree E A → Prop where
  /-- Empty path stays at the current node. -/
  | nil (t : Tree E A) : HasPath t [] t
  /-- Cons path takes one `BranchStep` followed by the remaining path. -/
  | cons {t t₁ t₂ : Tree E A} {e : E} {es : List E} :
    BranchStep t e t₁ → HasPath t₁ es t₂ → HasPath t (e :: es) t₂

/-- `TreeHasPath t es` holds when `es` is a valid path from the root of `t`. -/
def TreeHasPath {E : Type u} {A : Type v} (t : Tree E A) (es : List E) : Prop :=
  ∃ t', HasPath t es t'

/-- Characterization of `TreeHasPath` in terms of `HasPath`. -/
theorem treeHasPath_iff {E : Type u} {A : Type v} {t : Tree E A} {es : List E} :
    TreeHasPath t es ↔ ∃ t', HasPath t es t' :=
  Iff.rfl

/-- `mapInfoBranches` preserves branch membership. -/
theorem branchMem_mapInfoBranches {f : A → B} {e : E} {t : Tree E A} {br : Branches E A}
    (h : BranchMem e t br) :
    BranchMem e (mapInfoTree f t) (mapInfoBranches f br) := by
  induction h with
  | here rest => exact .here (mapInfoBranches f rest)
  | there _ ih => exact .there ih

/-- Lifting a branch membership back across `mapInfoBranches`. -/
theorem exists_branchMem_of_mapInfoBranches {f : A → B} {e : E} {t₂ : Tree E B}
    {br : Branches E A} (h : BranchMem e t₂ (mapInfoBranches f br)) :
    ∃ t₁, BranchMem e t₁ br ∧ mapInfoTree f t₁ = t₂ := by
  cases br with
  | bnil => cases h
  | bcons e' t' rest =>
    cases h with
    | here => exact ⟨t', .here rest, rfl⟩
    | there hrest =>
      obtain ⟨t₁, hmem, heq⟩ := exists_branchMem_of_mapInfoBranches hrest
      exact ⟨t₁, .there hmem, heq⟩

/-- `mapInfoTree` preserves `BranchStep`. -/
theorem branchStep_mapInfoTree {f : A → B} {t t' : Tree E A} {e : E}
    (h : BranchStep t e t') :
    BranchStep (mapInfoTree f t) e (mapInfoTree f t') := by
  cases t with
  | node a br => exact branchMem_mapInfoBranches h

/-- Lifting a `BranchStep` back across `mapInfoTree`. -/
theorem exists_branchStep_of_mapInfoTree {f : A → B} {t₁ : Tree E A} {t₂' : Tree E B} {e : E}
    (h : BranchStep (mapInfoTree f t₁) e t₂') :
    ∃ t₁', BranchStep t₁ e t₁' ∧ mapInfoTree f t₁' = t₂' := by
  cases t₁ with
  | node a br => exact exists_branchMem_of_mapInfoBranches h

mutual
  /-- **Listing 3 (`lst:unique-current-tree`, Section 4.1)**: Checks that whenever a compartment
  has control (`isOut e = true`), it has no alternative sibling branches. -/
  @[expose] def uniqueCurrentTree (isOut : E → Bool) : Tree E A → Bool
    | .node _ br => uniqueCurrentBranches isOut br

  /-- Branch-list companion to `uniqueCurrentTree` (Listing 3). -/
  @[expose] def uniqueCurrentBranches (isOut : E → Bool) : Branches E A → Bool
    | .bnil => true
    | .bcons e tr br' =>
      uniqueCurrentTree isOut tr &&
        (if isOut e then
          match br' with
          | .bnil => true
          | .bcons _ _ _ => false
         else uniqueCurrentBranches isOut br')
end

/-- **Listing 4 (`lst:deterministic-tree`, Section 4.1)**: Predicate asserting that event `e`
does not label any branch in `br` (`not_in`). -/
inductive NotInBranches {E : Type u} {A : Type v} (e : E) : Branches E A → Prop where
  /-- No event occurs in the empty branch list. -/
  | bnil : NotInBranches e .bnil
  /-- `e` is not in `bcons e' tr br` when `e ≠ e'` and `e` is not in `br`. -/
  | bcons {e' : E} {tr : Tree E A} {br : Branches E A} :
    e ≠ e' → NotInBranches e br → NotInBranches e (.bcons e' tr br)

mutual
  /-- **Listing 4 (`lst:deterministic-tree`, Section 4.1)**: No node in the tree has two distinct
  sibling branches labeled by the same event. -/
  inductive DeterministicTree {E : Type u} {A : Type v} : Tree E A → Prop where
    /-- A node is deterministic iff its child branch list is deterministic. -/
    | node {a : A} {br : Branches E A} :
      DeterministicBranches br → DeterministicTree (.node a br)

  /-- Branch-list companion to `DeterministicTree` (Listing 4). -/
  inductive DeterministicBranches {E : Type u} {A : Type v} : Branches E A → Prop where
    /-- The empty branch list is deterministic. -/
    | bnil : DeterministicBranches .bnil
    /-- A non-empty branch list is deterministic when its tail and head subtree are deterministic
    and the head event does not recur in the tail. -/
    | bcons {e : E} {tr : Tree E A} {br : Branches E A} :
      DeterministicBranches br →
      DeterministicTree tr →
      NotInBranches e br →
      DeterministicBranches (.bcons e tr br)
end

mutual
  /-- Alternating control polarity down a call-return tree starting from `hasCtrl`. -/
  inductive AlternatingTree {E : Type u} {A : Type v} (isOut : E → Bool) :
      Bool → Tree E A → Prop where
    /-- A node alternates with polarity `hasCtrl` iff its children do. -/
    | node {hasCtrl : Bool} {a : A} {br : Branches E A} :
      AlternatingBranches isOut hasCtrl br → AlternatingTree isOut hasCtrl (.node a br)

  /-- Branch-list companion to `AlternatingTree`. -/
  inductive AlternatingBranches {E : Type u} {A : Type v} (isOut : E → Bool) :
      Bool → Branches E A → Prop where
    /-- The empty branch list alternates with any polarity. -/
    | bnil {hasCtrl : Bool} : AlternatingBranches isOut hasCtrl .bnil
    /-- Every branch at polarity `hasCtrl` has `isOut e = hasCtrl` and its child subtree
    alternates with flipped polarity `!hasCtrl`. -/
    | bcons {hasCtrl : Bool} {e : E} {tr : Tree E A} {br : Branches E A} :
      isOut e = hasCtrl →
      AlternatingTree isOut (!hasCtrl) tr →
      AlternatingBranches isOut hasCtrl br →
      AlternatingBranches isOut hasCtrl (.bcons e tr br)
end

mutual
  /-- Every edge label occurring anywhere in a tree satisfies `P`. -/
  inductive AllEdgesTree {E : Type u} {A : Type v} (P : E → Prop) : Tree E A → Prop where
    /-- A node satisfies `AllEdgesTree P` iff its branches do. -/
    | node {a : A} {br : Branches E A} :
      AllEdgesBranches P br → AllEdgesTree P (.node a br)

  /-- Branch-list companion to `AllEdgesTree`. -/
  inductive AllEdgesBranches {E : Type u} {A : Type v} (P : E → Prop) : Branches E A → Prop where
    /-- Empty branch list trivially satisfies `AllEdgesBranches P`. -/
    | bnil : AllEdgesBranches P .bnil
    /-- Every head event satisfies `P`, and recursively for child and tail. -/
    | bcons {e : E} {tr : Tree E A} {br : Branches E A} :
      P e → AllEdgesTree P tr → AllEdgesBranches P br →
      AllEdgesBranches P (.bcons e tr br)
end

/-- `NotInBranches e br` precludes membership of `e` in `br`. -/
theorem NotInBranches.not_branchMem {e : E} {t : Tree E A} {br : Branches E A}
    (hni : NotInBranches e br) (hmem : BranchMem e t br) : False := by
  induction hmem with
  | here rest =>
    cases hni with
    | bcons hne _ => exact hne rfl
  | there _ ih =>
    cases hni with
    | bcons _ hni' => exact ih hni'

/-- In a deterministic branch list, an event determines its child subtree uniquely. -/
theorem DeterministicBranches.unique_child {e : E} {t₁ t₂ : Tree E A} {br : Branches E A}
    (hdet : DeterministicBranches br) (h₁ : BranchMem e t₁ br) (h₂ : BranchMem e t₂ br) :
    t₁ = t₂ := by
  induction h₁ with
  | here rest =>
    cases hdet with
    | bcons _ _ hni =>
      cases h₂ with
      | here => rfl
      | there h₂' => exact absurd h₂' hni.not_branchMem
  | there h₁' ih =>
    cases hdet with
    | bcons hdet' _ hni =>
      cases h₂ with
      | here => exact absurd h₁' hni.not_branchMem
      | there h₂' => exact ih hdet' h₂'

/-- `DeterministicTree` is hereditary along `BranchStep`. -/
theorem DeterministicTree.step {t t' : Tree E A} {e : E}
    (hdet : DeterministicTree t) (hstep : BranchStep t e t') :
    DeterministicTree t' := by
  cases hdet with
  | node hbr =>
    dsimp only [BranchStep, Tree.rootBranches] at hstep
    induction hstep with
    | here =>
      cases hbr with
      | bcons _ htr _ => exact htr
    | there _ ih =>
      cases hbr with
      | bcons hbr' _ _ => exact ih hbr'

/-- `uniqueCurrentTree` is hereditary along `BranchStep`. -/
theorem uniqueCurrentTree_step {isOut : E → Bool} {t t' : Tree E A} {e : E}
    (huniq : uniqueCurrentTree isOut t = true) (hstep : BranchStep t e t') :
    uniqueCurrentTree isOut t' = true := by
  cases t with
  | node a br =>
    simp only [uniqueCurrentTree] at huniq
    dsimp only [BranchStep, Tree.rootBranches] at hstep
    induction hstep with
    | here rest =>
      simp only [uniqueCurrentBranches, Bool.and_eq_true] at huniq
      exact huniq.1
    | there _ ih =>
      rename_i e' t₀ rest _
      simp only [uniqueCurrentBranches, Bool.and_eq_true] at huniq
      cases hOut : isOut e' with
      | true =>
        rw [hOut] at huniq
        cases rest with
        | bnil => cases ‹BranchMem e t' .bnil›
        | bcons _ _ _ => simp at huniq
      | false =>
        rw [hOut] at huniq
        exact ih huniq.2

/-- `AlternatingTree` flips polarity along `BranchStep`. -/
theorem AlternatingTree.step {isOut : E → Bool} {hasCtrl : Bool} {t t' : Tree E A} {e : E}
    (halt : AlternatingTree isOut hasCtrl t) (hstep : BranchStep t e t') :
    isOut e = hasCtrl ∧ AlternatingTree isOut (!hasCtrl) t' := by
  cases halt with
  | node hbr =>
    dsimp only [BranchStep, Tree.rootBranches] at hstep
    induction hstep with
    | here =>
      cases hbr with
      | bcons he htr _ => exact ⟨he, htr⟩
    | there _ ih =>
      cases hbr with
      | bcons _ _ hbr' => exact ih hbr'

/-- `AllEdgesTree` is hereditary along `BranchStep`. -/
theorem AllEdgesTree.step {P : E → Prop} {t t' : Tree E A} {e : E}
    (hall : AllEdgesTree P t) (hstep : BranchStep t e t') :
    P e ∧ AllEdgesTree P t' := by
  cases hall with
  | node hbr =>
    dsimp only [BranchStep, Tree.rootBranches] at hstep
    induction hstep with
    | here =>
      cases hbr with
      | bcons he htr _ => exact ⟨he, htr⟩
    | there _ ih =>
      cases hbr with
      | bcons _ _ hbr' => exact ih hbr'

/-- At any node satisfying `AlternatingTree` and `uniqueCurrentTree`, there is at most one
outgoing branch. -/
theorem unique_outgoing_branch {isOut : E → Bool} {hasCtrl : Bool} {t t₁ t₂ : Tree E A}
    {e₁ e₂ : E} (halt : AlternatingTree isOut hasCtrl t)
    (huniq : uniqueCurrentTree isOut t = true)
    (h₁ : BranchStep t e₁ t₁) (h₂ : BranchStep t e₂ t₂)
    (ho₁ : isOut e₁ = true) :
    e₁ = e₂ ∧ t₁ = t₂ := by
  cases halt with
  | node hbr =>
    cases hbr with
    | bnil => cases h₁
    | bcons he htr hrest =>
      rename_i e₀ t₀ br₀
      cases hasCtrl with
      | false =>
        have hfalse : isOut e₁ = false := by
          have := (AlternatingTree.node (.bcons he htr hrest)).step h₁
          exact this.1
        rw [ho₁] at hfalse
        cases hfalse
      | true =>
        simp only [uniqueCurrentTree, uniqueCurrentBranches, he, ite_true,
          Bool.and_eq_true] at huniq
        cases br₀ with
        | bcons _ _ _ => simp at huniq
        | bnil =>
          cases h₁ with
          | here =>
            cases h₂ with
            | here => exact ⟨rfl, rfl⟩
            | there h => cases h
          | there h => cases h

/-! ### Preservation of Tree Invariants under `mapInfoTree` -/

/-- `mapInfoBranches` preserves `NotInBranches`. -/
theorem notInBranches_mapInfoBranches {f : A → B} {e : E} {br : Branches E A}
    (h : NotInBranches e br) :
    NotInBranches e (mapInfoBranches f br) := by
  induction h with
  | bnil => exact .bnil
  | bcons hne _ ih => exact .bcons hne ih

mutual
  /-- `mapInfoTree` preserves `DeterministicTree`. -/
  theorem deterministicTree_mapInfoTree (f : A → B) {t : Tree E A}
      (h : DeterministicTree t) : DeterministicTree (mapInfoTree f t) := by
    cases h with
    | node hbr => exact .node (deterministicBranches_mapInfoBranches f hbr)

  /-- `mapInfoBranches` preserves `DeterministicBranches`. -/
  theorem deterministicBranches_mapInfoBranches (f : A → B) {br : Branches E A}
      (h : DeterministicBranches br) : DeterministicBranches (mapInfoBranches f br) := by
    cases h with
    | bnil => exact .bnil
    | bcons hbr htr hni =>
      exact .bcons (deterministicBranches_mapInfoBranches f hbr)
        (deterministicTree_mapInfoTree f htr)
        (notInBranches_mapInfoBranches hni)
end

mutual
  /-- `mapInfoTree` preserves `uniqueCurrentTree`. -/
  theorem uniqueCurrentTree_mapInfoTree (isOut : E → Bool) (f : A → B) (t : Tree E A) :
      uniqueCurrentTree isOut (mapInfoTree f t) = uniqueCurrentTree isOut t := by
    cases t with
    | node a br => exact uniqueCurrentBranches_mapInfoBranches isOut f br

  /-- `mapInfoBranches` preserves `uniqueCurrentBranches`. -/
  theorem uniqueCurrentBranches_mapInfoBranches (isOut : E → Bool) (f : A → B)
      (br : Branches E A) :
      uniqueCurrentBranches isOut (mapInfoBranches f br) = uniqueCurrentBranches isOut br := by
    cases br with
    | bnil => rfl
    | bcons e tr br' =>
      simp only [mapInfoBranches, uniqueCurrentBranches]
      rw [uniqueCurrentTree_mapInfoTree isOut f tr]
      cases isOut e with
      | true =>
        cases br' <;> rfl
      | false =>
        simp [uniqueCurrentBranches_mapInfoBranches isOut f br']
end

mutual
  /-- `mapInfoTree` preserves `AlternatingTree`. -/
  theorem alternatingTree_mapInfoTree {isOut : E → Bool} {hasCtrl : Bool} (f : A → B)
      {t : Tree E A} (h : AlternatingTree isOut hasCtrl t) :
      AlternatingTree isOut hasCtrl (mapInfoTree f t) := by
    cases h with
    | node hbr => exact .node (alternatingBranches_mapInfoBranches f hbr)

  /-- `mapInfoBranches` preserves `AlternatingBranches`. -/
  theorem alternatingBranches_mapInfoBranches {isOut : E → Bool} {hasCtrl : Bool} (f : A → B)
      {br : Branches E A} (h : AlternatingBranches isOut hasCtrl br) :
      AlternatingBranches isOut hasCtrl (mapInfoBranches f br) := by
    cases h with
    | bnil => exact .bnil
    | bcons he htr hbr =>
      exact .bcons he (alternatingTree_mapInfoTree f htr)
        (alternatingBranches_mapInfoBranches f hbr)
end

mutual
  /-- `mapInfoTree` preserves `AllEdgesTree`. -/
  theorem allEdgesTree_mapInfoTree {P : E → Prop} (f : A → B) {t : Tree E A}
      (h : AllEdgesTree P t) : AllEdgesTree P (mapInfoTree f t) := by
    cases h with
    | node hbr => exact .node (allEdgesBranches_mapInfoBranches f hbr)

  /-- `mapInfoBranches` preserves `AllEdgesBranches`. -/
  theorem allEdgesBranches_mapInfoBranches {P : E → Prop} (f : A → B) {br : Branches E A}
      (h : AllEdgesBranches P br) : AllEdgesBranches P (mapInfoBranches f br) := by
    cases h with
    | bnil => exact .bnil
    | bcons he htr hbr =>
      exact .bcons he (allEdgesTree_mapInfoTree f htr)
        (allEdgesBranches_mapInfoBranches f hbr)
end

/-! ### Tree Construction from Traces (Listing 5, `lst:initialization-functions`) -/

/-- Builds a linear `Tree E Unit` from a single sequence of events. -/
@[expose] def treeOfTrace : List E → Tree E Unit
  | [] => .node () .bnil
  | e :: es => .node () (.bcons e (treeOfTrace es) .bnil)

/-- Builds a singleton branch list from a non-empty sequence of events (`branch_of_trace`). -/
@[expose] def branchOfTrace : List E → Branches E Unit
  | [] => .bnil
  | e :: es => .bcons e (treeOfTrace es) .bnil

mutual
  /-- **Listing 5 (`lst:initialization-functions`, Section 4.1)**: Inserts a trace `tra` into an
  existing `Tree E Unit`, sharing any matching prefix branches. -/
  @[expose] def addTraceToTree [DecidableEq E] : List E → Tree E Unit → Tree E Unit
    | [], tr => tr
    | e :: q, .node () br => .node () (addTraceToBranch e q br)

  /-- **Listing 5 (`lst:initialization-functions`, Section 4.1)**: Inserts `(e :: tra)` into a
  branch list, merging with an existing `e`-labeled branch if present. -/
  @[expose] def addTraceToBranch [DecidableEq E] (e : E) (tra : List E) :
      Branches E Unit → Branches E Unit
    | .bnil => branchOfTrace (e :: tra)
    | .bcons e' tr br' =>
      if e = e' then
        .bcons e (addTraceToTree tra tr) br'
      else
        .bcons e' tr (addTraceToBranch e tra br')
end

/-- Iterates `addTraceToTree` over a list of traces (`tree_of_trace_list`, Section 4.1). -/
@[expose] def treeOfTraceList [DecidableEq E] : List (List E) → Tree E Unit
  | [] => .node () .bnil
  | tra :: tras => addTraceToTree tra (treeOfTraceList tras)

/-- Every prefix of `tra` is a path in `treeOfTrace tra`. -/
theorem treeHasPath_treeOfTrace_iff {tra p : List E} :
    TreeHasPath (treeOfTrace tra) p ↔ List.IsPrefix p tra := by
  induction tra generalizing p with
  | nil =>
    constructor
    · rintro ⟨t', hp⟩
      cases hp with
      | nil => exact ⟨[], rfl⟩
      | cons hstep _ => cases hstep
    · rintro ⟨s, hs⟩
      cases p with
      | nil => exact ⟨.node () .bnil, .nil _⟩
      | cons _ _ => cases hs
  | cons e rest ih =>
    cases p with
    | nil =>
      exact ⟨fun _ ↦ ⟨e :: rest, rfl⟩, fun _ ↦ ⟨treeOfTrace (e :: rest), .nil _⟩⟩
    | cons e' p' =>
      constructor
      · rintro ⟨t', hp⟩
        cases hp with
        | cons hstep hp' =>
          cases hstep with
          | here =>
            obtain ⟨s, hs⟩ := ih.mp ⟨t', hp'⟩
            exact ⟨s, by simp [hs]⟩
          | there h => cases h
      · rintro ⟨s, hs⟩
        simp only [List.cons_append, List.cons.injEq] at hs
        rcases hs with ⟨rfl, hrest⟩
        obtain ⟨t', hp'⟩ := ih.mpr ⟨s, hrest⟩
        exact ⟨t', .cons (.here .bnil) hp'⟩

/-- `treeOfTrace tra` is always deterministic. -/
theorem deterministicTree_treeOfTrace (tra : List E) : DeterministicTree (treeOfTrace tra) := by
  induction tra with
  | nil => exact .node .bnil
  | cons e rest ih => exact .node (.bcons .bnil ih .bnil)

/-- `treeOfTrace tra` is always unique-current. -/
theorem uniqueCurrentTree_treeOfTrace (isOut : E → Bool) (tra : List E) :
    uniqueCurrentTree isOut (treeOfTrace tra) = true := by
  induction tra with
  | nil => rfl
  | cons e rest ih =>
    simp only [treeOfTrace, uniqueCurrentTree, uniqueCurrentBranches, ih, Bool.true_and]
    cases isOut e <;> rfl

/-- `treeOfTrace tra` alternates with the same polarity as `tra`. -/
theorem alternatingTree_treeOfTrace {isOut : E → Bool} {hasCtrl : Bool} {tra : List E}
    (h : AlternatingTrace isOut hasCtrl tra) :
    AlternatingTree isOut hasCtrl (treeOfTrace tra) := by
  induction tra generalizing hasCtrl with
  | nil => exact .node .bnil
  | cons e rest ih =>
    exact .node (.bcons h.1 (ih h.2) .bnil)

/-- `treeOfTrace tra` satisfies `AllEdgesTree P` when all elements of `tra` satisfy `P`. -/
theorem allEdgesTree_treeOfTrace {P : E → Prop} {tra : List E} (h : ∀ e ∈ tra, P e) :
    AllEdgesTree P (treeOfTrace tra) := by
  induction tra with
  | nil => exact .node .bnil
  | cons e rest ih =>
    exact .node (.bcons (h e (.head _)) (ih fun x hx ↦ h x (.tail _ hx)) .bnil)

private theorem notInBranches_addTraceToBranch [DecidableEq E] {e e₀ : E} {tra : List E}
    {br : Branches E Unit} (hne : e₀ ≠ e) (hni : NotInBranches e₀ br) :
    NotInBranches e₀ (addTraceToBranch e tra br) := by
  cases br with
  | bnil => exact .bcons hne .bnil
  | bcons e' tr br' =>
    cases hni with
    | bcons hne' hni' =>
      simp only [addTraceToBranch]
      split
      · exact .bcons hne hni'
      · exact .bcons hne' (notInBranches_addTraceToBranch hne hni')

private theorem deterministicBranches_addTraceToBranch [DecidableEq E] (e : E) (q : List E)
    {br : Branches E Unit} (hbr : DeterministicBranches br)
    (ih : ∀ tr : Tree E Unit, DeterministicTree tr → DeterministicTree (addTraceToTree q tr)) :
    DeterministicBranches (addTraceToBranch e q br) := by
  cases hbr with
  | bnil => exact .bcons .bnil (deterministicTree_treeOfTrace q) .bnil
  | bcons hbr' htr' hni =>
    rename_i e' tr' br'
    simp only [addTraceToBranch]
    split
    · rename_i heq
      subst heq
      exact .bcons hbr' (ih tr' htr') hni
    · rename_i hne
      exact .bcons (deterministicBranches_addTraceToBranch e q hbr' ih) htr'
        (notInBranches_addTraceToBranch (Ne.symm hne) hni)

/-- `addTraceToTree` preserves `DeterministicTree`. -/
theorem deterministicTree_addTraceToTree [DecidableEq E] (tra : List E) {tr : Tree E Unit}
    (hdet : DeterministicTree tr) :
    DeterministicTree (addTraceToTree tra tr) := by
  induction tra generalizing tr with
  | nil => simpa [addTraceToTree] using hdet
  | cons e q ih =>
    cases hdet with
    | node hbr =>
      exact .node (deterministicBranches_addTraceToBranch e q hbr (fun t ht ↦ ih ht))

/-- `treeOfTraceList` always produces a deterministic tree. -/
theorem deterministicTree_treeOfTraceList [DecidableEq E] (tras : List (List E)) :
    DeterministicTree (treeOfTraceList tras) := by
  induction tras with
  | nil => exact .node .bnil
  | cons tra rest ih => exact deterministicTree_addTraceToTree tra ih

private theorem allEdgesBranches_addTraceToBranch [DecidableEq E] {P : E → Prop} {e : E}
    {q : List E} {br : Branches E Unit} (hbr : AllEdgesBranches P br) (he : P e)
    (hq : ∀ x ∈ q, P x)
    (ih : ∀ tr : Tree E Unit, AllEdgesTree P tr → AllEdgesTree P (addTraceToTree q tr)) :
    AllEdgesBranches P (addTraceToBranch e q br) := by
  cases hbr with
  | bnil => exact .bcons he (allEdgesTree_treeOfTrace hq) .bnil
  | bcons he' htr' hbr' =>
    simp only [addTraceToBranch]
    split
    · exact .bcons he (ih _ htr') hbr'
    · exact .bcons he' htr' (allEdgesBranches_addTraceToBranch hbr' he hq ih)

/-- `addTraceToTree` preserves `AllEdgesTree P` when all events of `tra` satisfy `P`. -/
theorem allEdgesTree_addTraceToTree [DecidableEq E] {P : E → Prop} {tra : List E}
    {tr : Tree E Unit} (htr : AllEdgesTree P tr) (htra : ∀ e ∈ tra, P e) :
    AllEdgesTree P (addTraceToTree tra tr) := by
  induction tra generalizing tr with
  | nil => simpa [addTraceToTree] using htr
  | cons e q ih =>
    cases htr with
    | node hbr =>
      have he : P e := htra e (.head _)
      have hq : ∀ x ∈ q, P x := fun x hx ↦ htra x (.tail _ hx)
      exact .node (allEdgesBranches_addTraceToBranch hbr he hq (fun t ht ↦ ih ht hq))

/-- `treeOfTraceList` preserves `AllEdgesTree P`. -/
theorem allEdgesTree_treeOfTraceList [DecidableEq E] {P : E → Prop} {tras : List (List E)}
    (h : ∀ tra ∈ tras, ∀ e ∈ tra, P e) :
    AllEdgesTree P (treeOfTraceList tras) := by
  induction tras with
  | nil => exact .node .bnil
  | cons tra rest ih =>
    exact allEdgesTree_addTraceToTree
      (ih fun t ht ↦ h t (.tail _ ht))
      (h tra (.head _))

private theorem alternatingBranches_addTraceToBranch [DecidableEq E] {isOut : E → Bool}
    (hasCtrl : Bool) {e : E} {q : List E} {br : Branches E Unit}
    (hbr : AlternatingBranches isOut hasCtrl br) (he : isOut e = hasCtrl)
    (hq : AlternatingTrace isOut (!hasCtrl) q)
    (ih : ∀ tr : Tree E Unit, AlternatingTree isOut (!hasCtrl) tr →
      AlternatingTree isOut (!hasCtrl) (addTraceToTree q tr)) :
    AlternatingBranches isOut hasCtrl (addTraceToBranch e q br) := by
  cases br with
  | bnil => exact .bcons he (alternatingTree_treeOfTrace hq) .bnil
  | bcons e' tr' br' =>
    cases hbr with
    | bcons he' htr' hbr' =>
      simp only [addTraceToBranch]
      split
      · exact .bcons he (ih _ htr') hbr'
      · exact .bcons he' htr' (alternatingBranches_addTraceToBranch hasCtrl hbr' he hq ih)

/-- `addTraceToTree` preserves `AlternatingTree`. -/
theorem alternatingTree_addTraceToTree [DecidableEq E] {isOut : E → Bool} {hasCtrl : Bool}
    {tra : List E} {tr : Tree E Unit}
    (htr : AlternatingTree isOut hasCtrl tr) (htra : AlternatingTrace isOut hasCtrl tra) :
    AlternatingTree isOut hasCtrl (addTraceToTree tra tr) := by
  induction tra generalizing hasCtrl tr with
  | nil => simpa [addTraceToTree] using htr
  | cons e q ih =>
    cases htr with
    | node hbr =>
      rcases htra with ⟨he, hq⟩
      exact .node (alternatingBranches_addTraceToBranch hasCtrl hbr he hq (fun t ht ↦ ih ht hq))

/-- `treeOfTraceList` preserves `AlternatingTree`. -/
theorem alternatingTree_treeOfTraceList [DecidableEq E] {isOut : E → Bool} {hasCtrl : Bool}
    {tras : List (List E)} (h : ∀ tra ∈ tras, AlternatingTrace isOut hasCtrl tra) :
    AlternatingTree isOut hasCtrl (treeOfTraceList tras) := by
  induction tras with
  | nil => exact .node .bnil
  | cons tra rest ih =>
    exact alternatingTree_addTraceToTree
      (ih fun t ht ↦ h t (.tail _ ht))
      (h tra (.head _))

private theorem branchMem_addTraceToBranch_iff [DecidableEq E] (e e₀ : E) (q p₀ : List E)
    (br : Branches E Unit)
    (ih : ∀ tr : Tree E Unit,
      TreeHasPath (addTraceToTree q tr) p₀ ↔ List.IsPrefix p₀ q ∨ TreeHasPath tr p₀) :
    (∃ t', BranchMem e₀ t' (addTraceToBranch e q br) ∧ TreeHasPath t' p₀) ↔
    (e₀ = e ∧ List.IsPrefix p₀ q) ∨
    (∃ t', BranchMem e₀ t' br ∧ TreeHasPath t' p₀) := by
  cases br with
  | bnil =>
    constructor
    · rintro ⟨t', hmem, hp'⟩
      cases hmem with
      | here =>
        exact Or.inl ⟨rfl, treeHasPath_treeOfTrace_iff.mp hp'⟩
      | there h => cases h
    · rintro (⟨rfl, hpref⟩ | ⟨_, hmem, _⟩)
      · exact ⟨treeOfTrace q, .here .bnil, treeHasPath_treeOfTrace_iff.mpr hpref⟩
      · cases hmem
  | bcons e' tr' br' =>
    simp only [addTraceToBranch]
    split
    · rename_i heq
      subst heq
      constructor
      · rintro ⟨t', hmem, hp'⟩
        cases hmem with
        | here =>
          rcases (ih tr').mp hp' with hpref | hold
          · exact Or.inl ⟨rfl, hpref⟩
          · exact Or.inr ⟨tr', .here br', hold⟩
        | there hmem' =>
          exact Or.inr ⟨t', .there hmem', hp'⟩
      · rintro (⟨rfl, hpref⟩ | ⟨t', hmem, hp'⟩)
        · exact ⟨addTraceToTree q tr', .here br', (ih tr').mpr (Or.inl hpref)⟩
        · cases hmem with
          | here =>
            exact ⟨addTraceToTree q tr', .here br', (ih tr').mpr (Or.inr hp')⟩
          | there hmem' =>
            exact ⟨t', .there hmem', hp'⟩
    · constructor
      · rintro ⟨t', hmem, hp'⟩
        cases hmem with
        | here =>
          exact Or.inr ⟨tr', .here br', hp'⟩
        | there hmem' =>
          rcases (branchMem_addTraceToBranch_iff e e₀ q p₀ br' ih).mp ⟨t', hmem', hp'⟩ with
            hnew | ⟨t₁, hmem₁, hp₁⟩
          · exact Or.inl hnew
          · exact Or.inr ⟨t₁, .there hmem₁, hp₁⟩
      · rintro (hnew | ⟨t', hmem, hp'⟩)
        · obtain ⟨t₁, hmem₁, hp₁⟩ :=
            (branchMem_addTraceToBranch_iff e e₀ q p₀ br' ih).mpr (Or.inl hnew)
          exact ⟨t₁, .there hmem₁, hp₁⟩
        · cases hmem with
          | here => exact ⟨tr', .here _, hp'⟩
          | there hmem' =>
            obtain ⟨t₁, hmem₁, hp₁⟩ :=
              (branchMem_addTraceToBranch_iff e e₀ q p₀ br' ih).mpr (Or.inr ⟨t', hmem', hp'⟩)
            exact ⟨t₁, .there hmem₁, hp₁⟩

/-- Exact characterization of root paths in `addTraceToTree tra tr`: a sequence `p` is a path in
`addTraceToTree tra tr` iff `p` is a prefix of `tra` or was already a path in `tr`. -/
theorem treeHasPath_addTraceToTree_iff [DecidableEq E] (tra : List E) (tr : Tree E Unit)
    (p : List E) :
    TreeHasPath (addTraceToTree tra tr) p ↔ List.IsPrefix p tra ∨ TreeHasPath tr p := by
  induction tra generalizing tr p with
  | nil =>
    simp only [addTraceToTree]
    cases p with
    | nil =>
      exact ⟨fun _ ↦ Or.inl ⟨[], rfl⟩, fun _ ↦ ⟨tr, .nil tr⟩⟩
    | cons _ _ =>
      constructor
      · exact Or.inr
      · rintro (⟨s, hs⟩ | h)
        · cases hs
        · exact h
  | cons e q ih =>
    cases tr with
    | node u br =>
      cases u
      cases p with
      | nil =>
        exact ⟨fun _ ↦ Or.inl ⟨e :: q, rfl⟩,
          fun _ ↦ ⟨addTraceToTree (e :: q) (.node () br), .nil _⟩⟩
      | cons e₀ p₀ =>
        have hbr := branchMem_addTraceToBranch_iff e e₀ q p₀ br (fun t ↦ ih t p₀)
        constructor
        · rintro ⟨t', hp⟩
          cases hp with
          | cons hstep hp' =>
            rcases hbr.mp ⟨_, hstep, _, hp'⟩ with ⟨rfl, ⟨s, hs⟩⟩ | ⟨t₁, hmem, t₂, hp₂⟩
            · exact Or.inl ⟨s, by simp [hs]⟩
            · exact Or.inr ⟨t₂, .cons hmem hp₂⟩
        · rintro (⟨s, hs⟩ | ⟨t', hp⟩)
          · simp only [List.cons_append, List.cons.injEq] at hs
            rcases hs with ⟨rfl, hrest⟩
            obtain ⟨t₁, hmem, t₂, hp₂⟩ := hbr.mpr (Or.inl ⟨rfl, ⟨s, hrest⟩⟩)
            exact ⟨t₂, .cons hmem hp₂⟩
          · cases hp with
            | cons hstep hp' =>
              obtain ⟨t₁, hmem, t₂, hp₂⟩ := hbr.mpr (Or.inr ⟨_, hstep, _, hp'⟩)
              exact ⟨t₂, .cons hmem hp₂⟩

/-- Exact characterization of root paths in `treeOfTraceList tras`. -/
theorem treeHasPath_treeOfTraceList_iff [DecidableEq E] (tras : List (List E)) (p : List E) :
    TreeHasPath (treeOfTraceList tras) p ↔ p = [] ∨ ∃ tra ∈ tras, List.IsPrefix p tra := by
  induction tras with
  | nil =>
    constructor
    · rintro ⟨t', hp⟩
      cases hp with
      | nil => exact Or.inl rfl
      | cons hstep _ => cases hstep
    · rintro (rfl | ⟨_, hmem, _⟩)
      · exact ⟨.node () .bnil, .nil _⟩
      · cases hmem
  | cons tra rest ih =>
    rw [treeOfTraceList, treeHasPath_addTraceToTree_iff, ih]
    constructor
    · rintro (hpref | rfl | ⟨t, ht, hpref⟩)
      · exact Or.inr ⟨tra, .head _, hpref⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨t, .tail _ ht, hpref⟩
    · rintro (rfl | ⟨t, ht, hpref⟩)
      · exact Or.inr (Or.inl rfl)
      · cases ht with
        | head => exact Or.inl hpref
        | tail _ ht' => exact Or.inr (Or.inr ⟨t, ht', hpref⟩)

/-- Every trace in `tras` is a root path in `treeOfTraceList tras`. -/
theorem treeHasPath_treeOfTraceList_of_mem [DecidableEq E] {tras : List (List E)}
    {tra : List E} (hmem : tra ∈ tras) :
    TreeHasPath (treeOfTraceList tras) tra :=
  (treeHasPath_treeOfTraceList_iff tras tra).mpr (Or.inr ⟨tra, hmem, ⟨[], List.append_nil tra⟩⟩)

private theorem uniqueCurrentBranches_addTraceToBranch_false [DecidableEq E]
    {isOut : E → Bool} {e : E} {q : List E} {br : Branches E Unit}
    (hbr : AlternatingBranches isOut false br)
    (he : isOut e = false)
    (huniq : uniqueCurrentBranches isOut br = true)
    (hdet : ∀ (p : List E) (e₁ e₂ : E),
      TreeHasPath (.node () br) (p ++ [e₁]) → List.IsPrefix (p ++ [e₂]) (e :: q) →
      isOut e₁ = true → e₁ = e₂)
    (ih : ∀ tr : Tree E Unit,
      AlternatingTree isOut true tr →
      uniqueCurrentTree isOut tr = true →
      (∀ (p : List E) (e₁ e₂ : E),
        TreeHasPath tr (p ++ [e₁]) → List.IsPrefix (p ++ [e₂]) q →
        isOut e₁ = true → e₁ = e₂) →
      uniqueCurrentTree isOut (addTraceToTree q tr) = true) :
    uniqueCurrentBranches isOut (addTraceToBranch e q br) = true := by
  cases hbr with
  | bnil =>
    simp only [addTraceToBranch, branchOfTrace, uniqueCurrentBranches,
      uniqueCurrentTree_treeOfTrace, he, Bool.false_eq_true, ite_false, Bool.and_self]
  | bcons he' htr' hrest =>
    rename_i e' tr' br'
    simp only [uniqueCurrentBranches, he', Bool.false_eq_true, ite_false,
      Bool.and_eq_true] at huniq
    simp only [addTraceToBranch]
    split
    · rename_i heq
      subst heq
      simp only [uniqueCurrentBranches, he, Bool.false_eq_true, ite_false,
        Bool.and_eq_true]
      refine ⟨ih tr' htr' huniq.1 ?_, huniq.2⟩
      intro p e₁ e₂ hp₁ hp₂ ho₁
      have hp₁' : TreeHasPath (.node () (.bcons e tr' br')) ((e :: p) ++ [e₁]) := by
        obtain ⟨t₁, h1⟩ := hp₁
        exact ⟨t₁, .cons (.here br') h1⟩
      have hp₂' : List.IsPrefix ((e :: p) ++ [e₂]) (e :: q) := by
        obtain ⟨s, hs⟩ := hp₂
        exact ⟨s, by simp [hs]⟩
      exact hdet (e :: p) e₁ e₂ hp₁' hp₂' ho₁
    · simp only [uniqueCurrentBranches, he', Bool.false_eq_true, ite_false,
        Bool.and_eq_true]
      refine ⟨huniq.1,
        uniqueCurrentBranches_addTraceToBranch_false hrest he huniq.2 ?_ ih⟩
      intro p e₁ e₂ hp₁ hp₂ ho₁
      have hp₁' : TreeHasPath (.node () (.bcons e' tr' br')) (p ++ [e₁]) := by
        obtain ⟨t₁, h1⟩ := hp₁
        cases p with
        | nil =>
          cases h1 with
          | cons hstep h1' => exact ⟨t₁, .cons (.there hstep) h1'⟩
        | cons ep ps =>
          cases h1 with
          | cons hstep h1' => exact ⟨t₁, .cons (.there hstep) h1'⟩
      exact hdet p e₁ e₂ hp₁' hp₂ ho₁

/-- `addTraceToTree` preserves `uniqueCurrentTree` under alternating control and outgoing
determinacy between existing tree paths and the inserted trace. -/
theorem uniqueCurrentTree_addTraceToTree [DecidableEq E] {isOut : E → Bool} {hasCtrl : Bool}
    {tra : List E} {tr : Tree E Unit}
    (haltTr : AlternatingTree isOut hasCtrl tr)
    (haltTra : AlternatingTrace isOut hasCtrl tra)
    (huniq : uniqueCurrentTree isOut tr = true)
    (hdet : ∀ (p : List E) (e₁ e₂ : E),
      TreeHasPath tr (p ++ [e₁]) → List.IsPrefix (p ++ [e₂]) tra →
      isOut e₁ = true → e₁ = e₂) :
    uniqueCurrentTree isOut (addTraceToTree tra tr) = true := by
  induction tra generalizing hasCtrl tr with
  | nil => simpa [addTraceToTree] using huniq
  | cons e q ih =>
    cases haltTr with
    | node hbr =>
      rename_i br
      rcases haltTra with ⟨he, hq⟩
      simp only [addTraceToTree, uniqueCurrentTree]
      simp only [uniqueCurrentTree] at huniq
      cases hasCtrl with
      | true =>
        cases hbr with
        | bnil =>
          simp only [addTraceToBranch, branchOfTrace, uniqueCurrentBranches,
            uniqueCurrentTree_treeOfTrace, he, ite_true, Bool.and_self]
        | bcons he' htr' hrest =>
          rename_i e' tr' br'
          have hpath : TreeHasPath (.node () (.bcons e' tr' br')) [e'] :=
            ⟨tr', .cons (.here br') (.nil tr')⟩
          have hpref : List.IsPrefix [e] (e :: q) := ⟨q, rfl⟩
          have heq : e' = e := hdet [] e' e hpath hpref he'
          subst heq
          simp only [addTraceToBranch, ite_true, uniqueCurrentBranches, he,
            Bool.and_eq_true]
          simp only [uniqueCurrentBranches, he, ite_true, Bool.and_eq_true] at huniq
          refine ⟨ih htr' hq huniq.1 ?_, huniq.2⟩
          intro p e₁ e₂ hp₁ hp₂ ho₁
          have hp₁' : TreeHasPath (.node () (.bcons e' tr' br')) ((e' :: p) ++ [e₁]) := by
            obtain ⟨t₁, h1⟩ := hp₁
            exact ⟨t₁, .cons (.here br') h1⟩
          have hp₂' : List.IsPrefix ((e' :: p) ++ [e₂]) (e' :: q) := by
            obtain ⟨s, hs⟩ := hp₂
            exact ⟨s, by simp [hs]⟩
          exact hdet (e' :: p) e₁ e₂ hp₁' hp₂' ho₁
      | false =>
        exact uniqueCurrentBranches_addTraceToBranch_false hbr he huniq hdet
          (fun t ht hu hd ↦ ih ht hq hu hd)

/-- `treeOfTraceList` produces a `uniqueCurrentTree` whenever all traces alternate with polarity
`hasCtrl` and agree on outgoing events after shared prefixes. -/
theorem uniqueCurrentTree_treeOfTraceList [DecidableEq E] {isOut : E → Bool} {hasCtrl : Bool}
    {tras : List (List E)}
    (halt : ∀ tra ∈ tras, AlternatingTrace isOut hasCtrl tra)
    (hdet : ∀ tra₁ ∈ tras, ∀ tra₂ ∈ tras, ∀ (p : List E) (e₁ e₂ : E),
      List.IsPrefix (p ++ [e₁]) tra₁ → List.IsPrefix (p ++ [e₂]) tra₂ →
      isOut e₁ = true → e₁ = e₂) :
    uniqueCurrentTree isOut (treeOfTraceList tras) = true := by
  induction tras with
  | nil => rfl
  | cons tra rest ih =>
    have haltRest : ∀ t ∈ rest, AlternatingTrace isOut hasCtrl t :=
      fun t ht ↦ halt t (.tail _ ht)
    have huniqRest : uniqueCurrentTree isOut (treeOfTraceList rest) = true :=
      ih haltRest (fun t₁ ht₁ t₂ ht₂ ↦ hdet t₁ (.tail _ ht₁) t₂ (.tail _ ht₂))
    refine uniqueCurrentTree_addTraceToTree
      (alternatingTree_treeOfTraceList haltRest) (halt tra (.head _)) huniqRest ?_
    intro p e₁ e₂ hp₁ hp₂ ho₁
    rcases (treeHasPath_treeOfTraceList_iff rest (p ++ [e₁])).mp hp₁ with hnil | ⟨t₁, ht₁, hpref₁⟩
    · simp at hnil
    · exact hdet t₁ (.tail _ ht₁) tra (.head _) p e₁ e₂ hpref₁ hp₂ ho₁

end Trees

end Papers.arxiv_2503_19609
