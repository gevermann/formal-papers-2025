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

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Simulation
public import Papers.arxiv_2503_19609.EventsAndTrees
public import Papers.arxiv_2503_19609.ForwardSimulation

/-!
# Intermediate Tree Languages (1)–(3) and Nanopasses (a)–(c)

Formalizes Levels (1), (2), and (3) of the nanopass back-translation from Sections 3.3, 4.1,
and 5.2 of `arXiv:2503.19609`:

- **Level (1)** (`Prog1`, `State1`, `lts1`): call-return trees `Tree (LocalEvent) Unit` with
  basic reduction rule `S-Step` (Figure 4, `fig:basis-step`).
- **Pass (a)** (`passA`): initialization from a well-formed set of traces (`Lemma 1`,
  `lemma:correct-init`).
- **Level (2)** (`Prog2`, `State2`, `lts2`) and **Pass (b)** (`assignIdsTree`, `passB`):
  unique node location identifiers `Tree (LocalEvent) Nat`, `UniqueLocsTree` invariant, and
  ghost state `locs` (`Lemma 3(b)`, `Lemma 4(b)`, `Lemma 2(b)`).
- **Level (3)** (`Prog3`, `State3`, `lts3`) and **Pass (c)** (`annotateStackTree`, `passC`):
  stack-aware trees `Tree (LocalEvent) (Nat × LocalStack)` with abstract call stack rules
  `S-Step-Stack-Call` and `S-Step-Stack-Return` (`Lemma 3(c)`, `Lemma 4(c)`, `Lemma 2(c)`).
-/

public section

namespace Papers.arxiv_2503_19609

universe u v w

/-! ### Compartment Map Updates and Tree-Invariant Reflection -/

/-- Pointwise update of a compartment-indexed map. -/
@[expose] def updateComp {CompId : Type u} [DecidableEq CompId] {α : Type w}
    (f : CompId → α) (c : CompId) (x : α) : CompId → α :=
  fun c' ↦ if c' = c then x else f c'

/-- Evaluating an updated compartment map at the updated compartment returns the new value. -/
@[simp]
theorem updateComp_same {CompId : Type u} [DecidableEq CompId] {α : Type w}
    (f : CompId → α) (c : CompId) (x : α) :
    updateComp f c x c = x := by
  simp [updateComp]

/-- Evaluating an updated compartment map at any distinct compartment returns the old value. -/
theorem updateComp_of_ne {CompId : Type u} [DecidableEq CompId] {α : Type w}
    (f : CompId → α) {c c' : CompId} (hne : c' ≠ c) (x : α) :
    updateComp f c x c' = f c' := by
  simp [updateComp, hne]

section TreeReflection

variable {E : Type u} {A : Type v} {B : Type w}

/-- Reflection of `NotInBranches` backwards along `mapInfoBranches`. -/
theorem notInBranches_of_mapInfoBranches {f : A → B} {e : E} {br : Branches E A}
    (h : NotInBranches e (mapInfoBranches f br)) :
    NotInBranches e br := by
  cases br with
  | bnil => exact .bnil
  | bcons e' t' br' =>
    cases h with
    | bcons hne hni => exact .bcons hne (notInBranches_of_mapInfoBranches hni)

mutual
  /-- Reflection of `DeterministicTree` backwards along `mapInfoTree`. -/
  theorem deterministicTree_of_mapInfoTree {f : A → B} {t : Tree E A}
      (h : DeterministicTree (mapInfoTree f t)) : DeterministicTree t := by
    cases t with
    | node a br =>
      cases h with
      | node hbr => exact .node (deterministicBranches_of_mapInfoBranches hbr)

  /-- Reflection of `DeterministicBranches` backwards along `mapInfoBranches`. -/
  theorem deterministicBranches_of_mapInfoBranches {f : A → B} {br : Branches E A}
      (h : DeterministicBranches (mapInfoBranches f br)) : DeterministicBranches br := by
    cases br with
    | bnil => exact .bnil
    | bcons e t br' =>
      cases h with
      | bcons hbr htr hni =>
        exact .bcons (deterministicBranches_of_mapInfoBranches hbr)
          (deterministicTree_of_mapInfoTree htr)
          (notInBranches_of_mapInfoBranches hni)
end

mutual
  /-- Reflection of `AlternatingTree` backwards along `mapInfoTree`. -/
  theorem alternatingTree_of_mapInfoTree {isOut : E → Bool} (hasCtrl : Bool) {f : A → B}
      {t : Tree E A} (h : AlternatingTree isOut hasCtrl (mapInfoTree f t)) :
      AlternatingTree isOut hasCtrl t := by
    cases t with
    | node a br =>
      cases h with
      | node hbr => exact .node (alternatingBranches_of_mapInfoBranches hasCtrl hbr)

  /-- Reflection of `AlternatingBranches` backwards along `mapInfoBranches`. -/
  theorem alternatingBranches_of_mapInfoBranches {isOut : E → Bool} (hasCtrl : Bool) {f : A → B}
      {br : Branches E A} (h : AlternatingBranches isOut hasCtrl (mapInfoBranches f br)) :
      AlternatingBranches isOut hasCtrl br := by
    cases br with
    | bnil => exact .bnil
    | bcons e t br' =>
      cases h with
      | bcons he htr hbr =>
        exact .bcons he (alternatingTree_of_mapInfoTree (!hasCtrl) htr)
          (alternatingBranches_of_mapInfoBranches hasCtrl hbr)
end

mutual
  /-- Reflection of `AllEdgesTree` backwards along `mapInfoTree`. -/
  theorem allEdgesTree_of_mapInfoTree {P : E → Prop} {f : A → B} {t : Tree E A}
      (h : AllEdgesTree P (mapInfoTree f t)) : AllEdgesTree P t := by
    cases t with
    | node a br =>
      cases h with
      | node hbr => exact .node (allEdgesBranches_of_mapInfoBranches hbr)

  /-- Reflection of `AllEdgesBranches` backwards along `mapInfoBranches`. -/
  theorem allEdgesBranches_of_mapInfoBranches {P : E → Prop} {f : A → B} {br : Branches E A}
      (h : AllEdgesBranches P (mapInfoBranches f br)) : AllEdgesBranches P br := by
    cases br with
    | bnil => exact .bnil
    | bcons e t br' =>
      cases h with
      | bcons he htr hbr =>
        exact .bcons he (allEdgesTree_of_mapInfoTree htr)
          (allEdgesBranches_of_mapInfoBranches hbr)
end

end TreeReflection

/-! ### Level (1): Call-Return Trees and Pass (a) (Initialization) -/

section Level1

variable {CompId : Type u} {ProcId : Type v}

/-- Program at Level (1): an initial compartment and a `Tree (LocalEvent) Unit` per compartment
(Section 4.1). -/
@[ext]
structure Prog1 (CompId : Type u) (ProcId : Type v) where
  /-- Initial compartment holding control at the start of execution. -/
  mainComp : CompId
  /-- Call-return tree assigned to each compartment. -/
  trees : CompId → Tree (LocalEvent CompId ProcId) Unit

/-- Execution state at Level (1): remaining trace to replay and current tree per compartment
(Figure 4, `fig:basis-step`). -/
@[ext]
structure State1 (CompId : Type u) (ProcId : Type v) where
  /-- Remaining trace prefix to be produced (`s.trace`). -/
  remTrace : Trace CompId ProcId
  /-- Current subtree for each compartment (`s.trees`). -/
  trees : CompId → Tree (LocalEvent CompId ProcId) Unit

/-- Initial state at Level (1) for program `p` replaying trace `m`. -/
@[expose] def initState1 (p : Prog1 CompId ProcId) (m : Trace CompId ProcId) :
    State1 CompId ProcId :=
  ⟨m, p.trees⟩

/-- **Figure 4 (`fig:basis-step`, `S-Step`)**: Small-step transition relation for Level (1).
Consumes the head event `e` of `remTrace` and steps both involved compartments' trees. -/
inductive Step1 [DecidableEq CompId] :
    State1 CompId ProcId → Event CompId ProcId → State1 CompId ProcId → Prop where
  /-- `S-Step`: advance the trees of `e.curComp` and `e.nextComp` along their local views of `e`. -/
  | step {t : Trace CompId ProcId} {e : Event CompId ProcId}
      {trees : CompId → Tree (LocalEvent CompId ProcId) Unit}
      {le₁ le₂ : LocalEvent CompId ProcId}
      {T₁' T₂' : Tree (LocalEvent CompId ProcId) Unit} :
    e.IsCrossComp →
    projectEvent e.curComp e = some le₁ →
    projectEvent e.nextComp e = some le₂ →
    BranchStep (trees e.curComp) le₁ T₁' →
    BranchStep (trees e.nextComp) le₂ T₂' →
    Step1 ⟨e :: t, trees⟩ e
      ⟨t, updateComp (updateComp trees e.curComp T₁') e.nextComp T₂'⟩

/-- `Cslib.LTS` for Level (1). -/
@[expose] def lts1 [DecidableEq CompId] :
    Cslib.LTS (State1 CompId ProcId) (Event CompId ProcId) where
  Tr := Step1

/-- Well-formedness invariants on a Level (1) program (Section 4.1). -/
structure WfProg1 [DecidableEq CompId] (p : Prog1 CompId ProcId) : Prop where
  /-- Every compartment's tree has distinct sibling branch labels (`deterministic_tree`). -/
  deterministic : ∀ C, DeterministicTree (p.trees C)
  /-- Every compartment has at most one outgoing branch when in control (`unique_current_tree`). -/
  uniqueCurrent : ∀ C, uniqueCurrentTree LocalEvent.isOutgoing (p.trees C) = true
  /-- Control polarity strictly alternates along every branch starting from `C = mainComp`. -/
  alternating : ∀ C, AlternatingTree LocalEvent.isOutgoing (decide (C = p.mainComp)) (p.trees C)
  /-- No compartment contains a self-call edge. -/
  noSelfCall : ∀ C, AllEdgesTree (LocalEvent.NoSelfOutCall C) (p.trees C)

/-- **Pass (a) (per-compartment tree construction)**: context compartments (`ctx C = true`)
receive the branching tree built from the entire set `S`, while program compartments
(`ctx C = false`) receive the linear tree for the single trace `m` (Section 4.1). -/
@[expose] def passATree [DecidableEq CompId] [DecidableEq ProcId]
    (ctx : CompId → Bool) (S : List (Trace CompId ProcId))
    (m : Trace CompId ProcId) (C : CompId) : Tree (LocalEvent CompId ProcId) Unit :=
  if ctx C then treeOfTraceList (S.map (projectTrace C))
  else treeOfTrace (projectTrace C m)

/-- **Pass (a) (`↑_{(a)}`)**: constructs a Level (1) program from a trace set `S` and trace `m`,
sharing the context trees across all `m ∈ S`. -/
@[expose] def passA [DecidableEq CompId] [DecidableEq ProcId]
    (mainComp : CompId) (ctx : CompId → Bool) (S : List (Trace CompId ProcId))
    (m : Trace CompId ProcId) : Prog1 CompId ProcId :=
  ⟨mainComp, passATree ctx S m⟩

/-- For context compartments (`ctx C = true`), Pass (a) depends only on `S`, never on `m`. -/
theorem passATree_ctx_indep [DecidableEq CompId] [DecidableEq ProcId]
    {ctx : CompId → Bool} {S : List (Trace CompId ProcId)}
    {m₁ m₂ : Trace CompId ProcId} {C : CompId} (hctx : ctx C = true) :
    passATree ctx S m₁ C = passATree ctx S m₂ C := by
  simp [passATree, hctx]

/-- Semantic projection of `passATree` on a context compartment (`ctx C = true`). -/
theorem passATree_of_ctx_true [DecidableEq CompId] [DecidableEq ProcId]
    {ctx : CompId → Bool} (S : List (Trace CompId ProcId))
    (m : Trace CompId ProcId) {C : CompId} (hctx : ctx C = true) :
    passATree ctx S m C = treeOfTraceList (S.map (projectTrace C)) := by
  simp [passATree, hctx]

/-- Semantic projection of `passATree` on a program compartment (`ctx C = false`). -/
theorem passATree_of_ctx_false [DecidableEq CompId] [DecidableEq ProcId]
    {ctx : CompId → Bool} (S : List (Trace CompId ProcId))
    (m : Trace CompId ProcId) {C : CompId} (hctx : ctx C = false) :
    passATree ctx S m C = treeOfTrace (projectTrace C m) := by
  simp [passATree, hctx]

/-- Initial compartment of `passA`. -/
@[simp]
theorem passA_mainComp [DecidableEq CompId] [DecidableEq ProcId]
    (mainComp : CompId) (ctx : CompId → Bool) (S : List (Trace CompId ProcId))
    (m : Trace CompId ProcId) :
    (passA mainComp ctx S m).mainComp = mainComp := rfl

/-- Tree map of `passA`. -/
@[simp]
theorem passA_trees [DecidableEq CompId] [DecidableEq ProcId]
    (mainComp : CompId) (ctx : CompId → Bool) (S : List (Trace CompId ProcId))
    (m : Trace CompId ProcId) (C : CompId) :
    (passA mainComp ctx S m).trees C = passATree ctx S m C := rfl

/-- Pass (a) produces a well-formed Level (1) program for every trace `m ∈ S` of a well-formed
trace set `S`. -/
theorem wfProg1_passA [DecidableEq CompId] [DecidableEq ProcId]
    {mainComp : CompId} {ctx : CompId → Bool} {S : List (Trace CompId ProcId)}
    {m : Trace CompId ProcId} (hS : WfTraceSet mainComp ctx S) (hm : m ∈ S) :
    WfProg1 (passA mainComp ctx S m) where
  deterministic C := by
    simp only [passA, passATree]
    split
    · exact deterministicTree_treeOfTraceList _
    · exact deterministicTree_treeOfTrace _
  uniqueCurrent C := by
    simp only [passA, passATree]
    split
    · rename_i hctx
      refine uniqueCurrentTree_treeOfTraceList (hasCtrl := decide (C = mainComp)) ?_ ?_
      · intro tra htra
        obtain ⟨m', hm', rfl⟩ := List.mem_map.mp htra
        exact alternatingTrace_projectTrace C (hS.wf_mem m' hm').wfTraceAux
      · intro tra₁ h₁ tra₂ h₂ p e₁ e₂ hp₁ hp₂ ho₁
        obtain ⟨m₁, hm₁, rfl⟩ := List.mem_map.mp h₁
        obtain ⟨m₂, hm₂, rfl⟩ := List.mem_map.mp h₂
        exact hS.ctx_det C hctx m₁ hm₁ m₂ hm₂ p e₁ e₂ hp₁ hp₂ ho₁
    · exact uniqueCurrentTree_treeOfTrace _ _
  alternating C := by
    simp only [passA, passATree]
    split
    · refine alternatingTree_treeOfTraceList ?_
      intro tra htra
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp htra
      exact alternatingTrace_projectTrace C (hS.wf_mem m' hm').wfTraceAux
    · exact alternatingTree_treeOfTrace
        (alternatingTrace_projectTrace C (hS.wf_mem m hm).wfTraceAux)
  noSelfCall C := by
    simp only [passA, passATree]
    split
    · refine allEdgesTree_treeOfTraceList ?_
      intro tra htra
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp htra
      exact noSelfOutCall_projectTrace C (hS.wf_mem m' hm').wfTraceAux
    · exact allEdgesTree_treeOfTrace
        (noSelfOutCall_projectTrace C (hS.wf_mem m hm).wfTraceAux)

private theorem lts1_mTr_of_hasPath [DecidableEq CompId] :
    ∀ {active : CompId} {m : Trace CompId ProcId} {st : CallStack CompId ProcId}
      {trees : CompId → Tree (LocalEvent CompId ProcId) Unit},
      wfTraceAux active m st = true →
      (∀ C, TreeHasPath (trees C) (projectTrace C m)) →
      ∃ s', (lts1 (CompId := CompId) (ProcId := ProcId)).MTr ⟨m, trees⟩ m s'
  | _, [], _, trees, _, _ => ⟨⟨[], trees⟩, .refl⟩
  | active, e :: tra, st, trees, hwf, hpaths => by
    have hcross : e.IsCrossComp := by
      cases e with
      | call c₁ p z c₂ =>
        simp only [wfTraceAux, Bool.and_eq_true, decide_eq_true_eq] at hwf
        exact hwf.1.2
      | ret c₁ z c₂ =>
        cases st with
        | nil => simp [wfTraceAux] at hwf
        | cons fr st' =>
          rcases fr with ⟨c₂', p, c₁'⟩
          simp only [wfTraceAux, Bool.and_eq_true, decide_eq_true_eq] at hwf
          exact hwf.1.1.1.2
    have hstepWf : ∃ active' st', wfTraceAux active' tra st' = true := by
      cases e with
      | call c₁ p z c₂ =>
        simp only [wfTraceAux, Bool.and_eq_true, decide_eq_true_eq] at hwf
        exact ⟨c₂, (c₁, p, c₂) :: st, hwf.2⟩
      | ret c₁ z c₂ =>
        cases st with
        | nil => simp [wfTraceAux] at hwf
        | cons fr st' =>
          rcases fr with ⟨c₂', p, c₁'⟩
          simp only [wfTraceAux, Bool.and_eq_true, decide_eq_true_eq] at hwf
          exact ⟨c₂, st', hwf.2⟩
    have hproj₁ : ∃ le₁, projectEvent e.curComp e = some le₁ := by
      cases e with
      | call c₁ p z c₂ => exact ⟨.outCall c₂ p z, projectEvent_call_left c₁ p z c₂⟩
      | ret c₁ z c₂ => exact ⟨.outRet z, projectEvent_ret_left c₁ z c₂⟩
    have hproj₂ : ∃ le₂, projectEvent e.nextComp e = some le₂ := by
      cases e with
      | call c₁ p z c₂ => exact ⟨.inCall p z, projectEvent_call_right hcross p z⟩
      | ret c₁ z c₂ => exact ⟨.inRet z, projectEvent_ret_right hcross z⟩
    obtain ⟨le₁, hle₁⟩ := hproj₁
    obtain ⟨le₂, hle₂⟩ := hproj₂
    have hp₁ := hpaths e.curComp
    rw [projectTrace_cons_some hle₁] at hp₁
    obtain ⟨_, hpath₁⟩ := treeHasPath_iff.mp hp₁
    cases hpath₁ with
    | @cons _ T₁' _ _ _ hbr₁ hrest₁ =>
      have hp₂ := hpaths e.nextComp
      rw [projectTrace_cons_some hle₂] at hp₂
      obtain ⟨_, hpath₂⟩ := treeHasPath_iff.mp hp₂
      cases hpath₂ with
      | @cons _ T₂' _ _ _ hbr₂ hrest₂ =>
        have hstep : Step1 ⟨e :: tra, trees⟩ e
            ⟨tra, updateComp (updateComp trees e.curComp T₁') e.nextComp T₂'⟩ :=
          .step hcross hle₁ hle₂ hbr₁ hbr₂
        obtain ⟨active', st', hwf'⟩ := hstepWf
        have hpaths' : ∀ C, TreeHasPath
            (updateComp (updateComp trees e.curComp T₁') e.nextComp T₂' C)
            (projectTrace C tra) := by
          intro C
          by_cases hC₂ : C = e.nextComp
          · subst hC₂
            rw [updateComp_same]
            exact treeHasPath_iff.mpr ⟨_, hrest₂⟩
          · rw [updateComp_of_ne _ hC₂]
            by_cases hC₁ : C = e.curComp
            · subst hC₁
              rw [updateComp_same]
              exact treeHasPath_iff.mpr ⟨_, hrest₁⟩
            · rw [updateComp_of_ne _ hC₁]
              have hnone : projectEvent C e = none := by
                cases e with
                | call c₁ p z c₂ =>
                  exact projectEvent_call_other (fun h ↦ hC₁ h.symm) (fun h ↦ hC₂ h.symm) p z
                | ret c₁ z c₂ =>
                  exact projectEvent_ret_other (fun h ↦ hC₁ h.symm) (fun h ↦ hC₂ h.symm) z
              have hpC := hpaths C
              rwa [projectTrace_cons_none hnone] at hpC
        obtain ⟨s', hmtr⟩ := lts1_mTr_of_hasPath hwf' hpaths'
        exact ⟨s', .stepL hstep hmtr⟩

/-- **Lemma 1 (`lemma:correct-init`, Section 3.3)**: *Initialization of the back-translation*.
For any well-formed set of traces `S` and any trace `m ∈ S`, the Level (1) program produced by
Pass (a) reproduces `m` under `lts1` (and satisfies `WfProg1`). -/
theorem correct_init [DecidableEq CompId] [DecidableEq ProcId]
    {mainComp : CompId} {ctx : CompId → Bool} {S : List (Trace CompId ProcId)}
    {m : Trace CompId ProcId} (hS : WfTraceSet mainComp ctx S) (hm : m ∈ S) :
    ProducesTrace lts1 (initState1 (passA mainComp ctx S m) m) m := by
  refine (producesTrace_iff _ _ _).mpr (lts1_mTr_of_hasPath (hS.wf_mem m hm).wfTraceAux ?_)
  intro C
  simp only [passA, passATree]
  split
  · exact treeHasPath_treeOfTraceList_of_mem (List.mem_map.mpr ⟨m, hm, rfl⟩)
  · exact treeHasPath_treeOfTrace_iff.mpr ⟨[], List.append_nil _⟩

end Level1

/-! ### Level (2): Trees with Unique Identifiers and Pass (b) -/

section Level2

variable {E : Type u}

mutual
  /-- Predicate asserting that location identifier `n` appears at some node of `t`. -/
  inductive LocMemTree (n : Nat) : Tree E Nat → Prop where
    /-- `n` is the identifier at the root node. -/
    | root (br : Branches E Nat) : LocMemTree n (.node n br)
    /-- `n` appears in one of the child branches. -/
    | child {m : Nat} {br : Branches E Nat} : LocMemBranches n br → LocMemTree n (.node m br)

  /-- Branch-list companion to `LocMemTree`. -/
  inductive LocMemBranches (n : Nat) : Branches E Nat → Prop where
    /-- `n` appears in the head child subtree. -/
    | head {e : E} {t : Tree E Nat} {br : Branches E Nat} :
      LocMemTree n t → LocMemBranches n (.bcons e t br)
    /-- `n` appears in the tail branch list. -/
    | tail {e : E} {t : Tree E Nat} {br : Branches E Nat} :
      LocMemBranches n br → LocMemBranches n (.bcons e t br)
end

mutual
  /-- Third determinacy invariant (Section 4.1): every node in a `Tree E Nat` carries a
  distinct location identifier. -/
  inductive UniqueLocsTree : Tree E Nat → Prop where
    /-- The root identifier `n` does not recur in its child branches, and all child branches
    have mutually disjoint unique identifiers. -/
    | node {n : Nat} {br : Branches E Nat} :
      ¬ LocMemBranches n br →
      UniqueLocsBranches br →
      UniqueLocsTree (.node n br)

  /-- Branch-list companion to `UniqueLocsTree`. -/
  inductive UniqueLocsBranches : Branches E Nat → Prop where
    /-- The empty branch list trivially has unique identifiers. -/
    | bnil : UniqueLocsBranches .bnil
    /-- The head subtree and tail branches each have unique identifiers and are disjoint. -/
    | bcons {e : E} {t : Tree E Nat} {br : Branches E Nat} :
      UniqueLocsTree t →
      UniqueLocsBranches br →
      (∀ n, LocMemTree n t → ¬ LocMemBranches n br) →
      UniqueLocsBranches (.bcons e t br)
end

mutual
  /-- **Pass (b) (tree transformation)**: assigns a fresh unique natural-number location
  identifier to every node of `Tree E Unit`, threading a monotonic counter `next`. -/
  @[expose] def assignIdsTree (next : Nat) : Tree E Unit → Tree E Nat × Nat
    | .node () br =>
      let res := assignIdsBranches (next + 1) br
      (.node next res.1, res.2)

  /-- Branch-list companion to `assignIdsTree`. -/
  @[expose] def assignIdsBranches (next : Nat) : Branches E Unit → Branches E Nat × Nat
    | .bnil => (.bnil, next)
    | .bcons e t br =>
      let r₁ := assignIdsTree next t
      let r₂ := assignIdsBranches r₁.2 br
      (.bcons e r₁.1 r₂.1, r₂.2)
end

/-- The root identifier assigned by `assignIdsTree next t` is `next`. -/
theorem assignIdsTree_rootInfo (next : Nat) (t : Tree E Unit) :
    (assignIdsTree next t).1.rootInfo = next := by
  cases t with
  | node u br =>
    cases u
    rfl

mutual
  /-- Erasing the identifiers assigned by `assignIdsTree` recovers the original `Tree E Unit`. -/
  theorem erase_assignIdsTree (next : Nat) (t : Tree E Unit) :
      mapInfoTree (fun _ : Nat ↦ ()) (assignIdsTree next t).1 = t := by
    cases t with
    | node u br =>
      cases u
      simp only [assignIdsTree, mapInfoTree]
      congr 1
      exact erase_assignIdsBranches (next + 1) br

  /-- Branch-list companion to `erase_assignIdsTree`. -/
  theorem erase_assignIdsBranches (next : Nat) (br : Branches E Unit) :
      mapInfoBranches (fun _ : Nat ↦ ()) (assignIdsBranches next br).1 = br := by
    cases br with
    | bnil => rfl
    | bcons e t br' =>
      simp only [assignIdsBranches, mapInfoBranches]
      rw [erase_assignIdsTree next t, erase_assignIdsBranches (assignIdsTree next t).2 br']
end

mutual
  /-- Interval and uniqueness invariant for `assignIdsTree`: all assigned identifiers lie in
  `[next, next')` and are pairwise distinct. -/
  theorem assignIdsTree_spec (next : Nat) (t : Tree E Unit) :
      next < (assignIdsTree next t).2 ∧
      (∀ n, LocMemTree n (assignIdsTree next t).1 →
        next ≤ n ∧ n < (assignIdsTree next t).2) ∧
      UniqueLocsTree (assignIdsTree next t).1 := by
    cases t with
    | node u br =>
      cases u
      have ⟨hle, hmem, huniq⟩ := assignIdsBranches_spec (next + 1) br
      refine ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self next) hle, ?_, .node ?_ huniq⟩
      · intro n hn
        cases hn with
        | root => exact ⟨Nat.le_refl next, Nat.lt_of_lt_of_le (Nat.lt_succ_self next) hle⟩
        | child hbr =>
          have ⟨hlo, hhi⟩ := hmem n hbr
          exact ⟨Nat.le_trans (Nat.le_succ next) hlo, hhi⟩
      · intro hroot
        have ⟨hlo, _⟩ := hmem next hroot
        exact Nat.not_succ_le_self next hlo

  /-- Branch-list companion to `assignIdsTree_spec`. -/
  theorem assignIdsBranches_spec (next : Nat) (br : Branches E Unit) :
      next ≤ (assignIdsBranches next br).2 ∧
      (∀ n, LocMemBranches n (assignIdsBranches next br).1 →
        next ≤ n ∧ n < (assignIdsBranches next br).2) ∧
      UniqueLocsBranches (assignIdsBranches next br).1 := by
    cases br with
    | bnil =>
      refine ⟨Nat.le_refl next, ?_, .bnil⟩
      intro _ h; cases h
    | bcons e t br' =>
      have ⟨hlt₁, hmem₁, huniq₁⟩ := assignIdsTree_spec next t
      have ⟨hle₂, hmem₂, huniq₂⟩ := assignIdsBranches_spec (assignIdsTree next t).2 br'
      refine ⟨Nat.le_trans (Nat.le_of_lt hlt₁) hle₂, ?_, .bcons huniq₁ huniq₂ ?_⟩
      · intro n hn
        cases hn with
        | head ht =>
          have ⟨hlo, hhi⟩ := hmem₁ n ht
          exact ⟨hlo, Nat.lt_of_lt_of_le hhi hle₂⟩
        | tail hbr =>
          have ⟨hlo, hhi⟩ := hmem₂ n hbr
          exact ⟨Nat.le_trans (Nat.le_of_lt hlt₁) hlo, hhi⟩
      · intro n ht hbr
        have ⟨_, hhi₁⟩ := hmem₁ n ht
        have ⟨hlo₂, _⟩ := hmem₂ n hbr
        exact Nat.not_lt_of_ge hlo₂ hhi₁
end

/-- `(assignIdsTree 0 t).1` satisfies `UniqueLocsTree`. -/
theorem uniqueLocsTree_assignIdsTree (next : Nat) (t : Tree E Unit) :
    UniqueLocsTree (assignIdsTree next t).1 :=
  (assignIdsTree_spec next t).2.2

variable {CompId : Type u} {ProcId : Type v}

/-- Program at Level (2): call-return trees annotated with unique `Nat` location identifiers. -/
@[ext]
structure Prog2 (CompId : Type u) (ProcId : Type v) where
  /-- Initial compartment. -/
  mainComp : CompId
  /-- Location-annotated tree for each compartment. -/
  trees : CompId → Tree (LocalEvent CompId ProcId) Nat

/-- Execution state at Level (2): adds the ghost location map `locs : CompId → Nat`
(Section 4.1). -/
@[ext]
structure State2 (CompId : Type u) (ProcId : Type v) where
  /-- Remaining trace to produce. -/
  remTrace : Trace CompId ProcId
  /-- Current location-annotated subtree per compartment. -/
  trees : CompId → Tree (LocalEvent CompId ProcId) Nat
  /-- Ghost location map (`gs.loc`). -/
  locs : CompId → Nat

/-- Initial state at Level (2) for program `p` replaying trace `m`. -/
@[expose] def initState2 (p : Prog2 CompId ProcId) (m : Trace CompId ProcId) :
    State2 CompId ProcId :=
  ⟨m, p.trees, fun C ↦ (p.trees C).rootInfo⟩

/-- Small-step semantics for Level (2): extends `Step1` with consistency and update of the
ghost location map `locs`. -/
inductive Step2 [DecidableEq CompId] :
    State2 CompId ProcId → Event CompId ProcId → State2 CompId ProcId → Prop where
  /-- Step along `e`, checking and updating `locs` for `e.curComp` and `e.nextComp`. -/
  | step {t : Trace CompId ProcId} {e : Event CompId ProcId}
      {trees : CompId → Tree (LocalEvent CompId ProcId) Nat}
      {locs : CompId → Nat}
      {le₁ le₂ : LocalEvent CompId ProcId}
      {T₁' T₂' : Tree (LocalEvent CompId ProcId) Nat} :
    e.IsCrossComp →
    projectEvent e.curComp e = some le₁ →
    projectEvent e.nextComp e = some le₂ →
    locs e.curComp = (trees e.curComp).rootInfo →
    locs e.nextComp = (trees e.nextComp).rootInfo →
    BranchStep (trees e.curComp) le₁ T₁' →
    BranchStep (trees e.nextComp) le₂ T₂' →
    Step2 ⟨e :: t, trees, locs⟩ e
      ⟨t,
       updateComp (updateComp trees e.curComp T₁') e.nextComp T₂',
       updateComp (updateComp locs e.curComp T₁'.rootInfo) e.nextComp T₂'.rootInfo⟩

/-- `Cslib.LTS` for Level (2). -/
@[expose] def lts2 [DecidableEq CompId] :
    Cslib.LTS (State2 CompId ProcId) (Event CompId ProcId) where
  Tr := Step2

/-- **Pass (b) (`↑_{(b)}`)**: assigns unique `Nat` identifiers starting at `0` to every
compartment's tree independently. -/
@[expose] def passB (p : Prog1 CompId ProcId) : Prog2 CompId ProcId :=
  ⟨p.mainComp, fun C ↦ (assignIdsTree 0 (p.trees C)).1⟩

/-- Initial compartment of `passB`. -/
@[simp]
theorem passB_mainComp (p : Prog1 CompId ProcId) : (passB p).mainComp = p.mainComp := rfl

/-- Tree map of `passB`. -/
@[simp]
theorem passB_trees (p : Prog1 CompId ProcId) (C : CompId) :
    (passB p).trees C = (assignIdsTree 0 (p.trees C)).1 := rfl

/-- Well-formedness invariants on a Level (2) program. -/
structure WfProg2 [DecidableEq CompId] (p : Prog2 CompId ProcId) : Prop where
  /-- Distinct sibling branch labels. -/
  deterministic : ∀ C, DeterministicTree (p.trees C)
  /-- At most one outgoing branch when in control. -/
  uniqueCurrent : ∀ C, uniqueCurrentTree LocalEvent.isOutgoing (p.trees C) = true
  /-- Strictly alternating control polarity. -/
  alternating : ∀ C, AlternatingTree LocalEvent.isOutgoing (decide (C = p.mainComp)) (p.trees C)
  /-- No self-call edges. -/
  noSelfCall : ∀ C, AllEdgesTree (LocalEvent.NoSelfOutCall C) (p.trees C)
  /-- Globally unique location identifiers within each compartment's tree. -/
  uniqueLocs : ∀ C, UniqueLocsTree (p.trees C)
  /-- Root identifier of every compartment's tree is `0`. -/
  rootZero : ∀ C, (p.trees C).rootInfo = 0

/-- Pass (b) preserves all Level (1) invariants and establishes `UniqueLocsTree` and `rootZero`. -/
theorem wfProg2_passB [DecidableEq CompId] {p : Prog1 CompId ProcId} (hp : WfProg1 p) :
    WfProg2 (passB p) where
  deterministic C :=
    deterministicTree_of_mapInfoTree (f := fun _ : Nat ↦ ())
      (by dsimp only [passB]; rw [erase_assignIdsTree]; exact hp.deterministic C)
  uniqueCurrent C := by
    dsimp only [passB]
    have h := uniqueCurrentTree_mapInfoTree LocalEvent.isOutgoing (fun _ : Nat ↦ ())
      (assignIdsTree 0 (p.trees C)).1
    rw [erase_assignIdsTree] at h
    exact h.symm.trans (hp.uniqueCurrent C)
  alternating C :=
    alternatingTree_of_mapInfoTree (decide (C = p.mainComp)) (f := fun _ : Nat ↦ ())
      (by dsimp only [passB]; rw [erase_assignIdsTree]; exact hp.alternating C)
  noSelfCall C :=
    allEdgesTree_of_mapInfoTree (f := fun _ : Nat ↦ ())
      (by dsimp only [passB]; rw [erase_assignIdsTree]; exact hp.noSelfCall C)
  uniqueLocs C := uniqueLocsTree_assignIdsTree 0 (p.trees C)
  rootZero C := assignIdsTree_rootInfo 0 (p.trees C)

/-- Simulation relation `~_{(b)}` between Level (1) and Level (2) states (Section 5.2). -/
def SimB (s₁ : State1 CompId ProcId) (s₂ : State2 CompId ProcId) : Prop :=
  s₂.remTrace = s₁.remTrace ∧
  (∀ C, mapInfoTree (fun _ : Nat ↦ ()) (s₂.trees C) = s₁.trees C) ∧
  (∀ C, s₂.locs C = (s₂.trees C).rootInfo)

/-- **Lemma 3 (`lemma:fwd-sim-ini`) for Pass (b)**: initial states at Levels (1) and (2) are
related by `SimB`. -/
theorem fwd_sim_init_b (p : Prog1 CompId ProcId) (m : Trace CompId ProcId) :
    SimB (initState1 p m) (initState2 (passB p) m) :=
  ⟨rfl, fun C ↦ erase_assignIdsTree 0 (p.trees C), fun _ ↦ rfl⟩

/-- **Lemma 4 (`lemma:fwd-sim`) for Pass (b)**: `SimB` is a `Cslib.LTS.IsSimulation` from
`lts1` to `lts2`. -/
theorem fwd_sim_b [DecidableEq CompId] :
    Cslib.LTS.IsSimulation (lts1 (CompId := CompId) (ProcId := ProcId)) lts2 SimB := by
  intro s₁ s₂ hrel e s₁' hstep
  rcases hrel with ⟨htr, herase, hlocs⟩
  cases hstep with
  | step hcross hle₁ hle₂ hbr₁ hbr₂ =>
    rename_i t trees₁ le₁ le₂ T₁' T₂'
    have hbr₁' : BranchStep (mapInfoTree (fun _ : Nat ↦ ()) (s₂.trees e.curComp)) le₁ T₁' := by
      rw [herase e.curComp]; exact hbr₁
    have hbr₂' : BranchStep (mapInfoTree (fun _ : Nat ↦ ()) (s₂.trees e.nextComp)) le₂ T₂' := by
      rw [herase e.nextComp]; exact hbr₂
    obtain ⟨U₁', hU₁, heq₁⟩ := exists_branchStep_of_mapInfoTree hbr₁'
    obtain ⟨U₂', hU₂, heq₂⟩ := exists_branchStep_of_mapInfoTree hbr₂'
    cases s₂ with
    | mk tr₂ trees₂ locs₂ =>
      simp only at htr herase hlocs hU₁ hU₂
      subst htr
      refine ⟨⟨t,
        updateComp (updateComp trees₂ e.curComp U₁') e.nextComp U₂',
        updateComp (updateComp locs₂ e.curComp U₁'.rootInfo) e.nextComp U₂'.rootInfo⟩,
        .step hcross hle₁ hle₂ (hlocs e.curComp) (hlocs e.nextComp) hU₁ hU₂, ?_⟩
      refine ⟨rfl, ?_, ?_⟩
      · intro C
        dsimp only
        by_cases hC₂ : C = e.nextComp
        · subst hC₂; simp [updateComp_same, heq₂]
        · rw [updateComp_of_ne _ hC₂, updateComp_of_ne _ hC₂]
          by_cases hC₁ : C = e.curComp
          · subst hC₁; simp [updateComp_same, heq₁]
          · rw [updateComp_of_ne _ hC₁, updateComp_of_ne _ hC₁]
            exact herase C
      · intro C
        dsimp only
        by_cases hC₂ : C = e.nextComp
        · subst hC₂; simp [updateComp_same]
        · rw [updateComp_of_ne _ hC₂, updateComp_of_ne _ hC₂]
          by_cases hC₁ : C = e.curComp
          · subst hC₁; simp [updateComp_same]
          · rw [updateComp_of_ne _ hC₁, updateComp_of_ne _ hC₁]
            exact hlocs C

/-- **Lemma 2 (`lemma:correct-step`) for Pass (b)**: Pass (b) preserves trace production. -/
theorem correct_step_b [DecidableEq CompId] {p : Prog1 CompId ProcId} {m : Trace CompId ProcId}
    (h : ProducesTrace lts1 (initState1 p m) m) :
    ProducesTrace lts2 (initState2 (passB p) m) m :=
  correct_step_of_fwd_sim (fwd_sim_init_b p m) fwd_sim_b h

end Level2

/-! ### Level (3): Stack-Aware Trees and Pass (c) -/

section Level3

variable {CompId : Type u} {ProcId : Type v}

mutual
  /-- **Pass (c) (tree transformation)**: annotates every node of a `Tree (LocalEvent) Nat`
  with the compartment-local stack snapshot reached along its path (Section 4.1). -/
  @[expose] def annotateStackTree (st : LocalStack CompId) :
      Tree (LocalEvent CompId ProcId) Nat →
      Tree (LocalEvent CompId ProcId) (Nat × LocalStack CompId)
    | .node n br => .node (n, st) (annotateStackBranches st br)

  /-- Branch-list companion to `annotateStackTree`. -/
  @[expose] def annotateStackBranches (st : LocalStack CompId) :
      Branches (LocalEvent CompId ProcId) Nat →
      Branches (LocalEvent CompId ProcId) (Nat × LocalStack CompId)
    | .bnil => .bnil
    | .bcons e t br =>
      .bcons e (annotateStackTree (stepLocalStack st e) t) (annotateStackBranches st br)
end

/-- Root annotation of `annotateStackTree st t` is `(t.rootInfo, st)`. -/
@[simp]
theorem annotateStackTree_rootInfo (st : LocalStack CompId)
    (t : Tree (LocalEvent CompId ProcId) Nat) :
    (annotateStackTree st t).rootInfo = (t.rootInfo, st) := by
  cases t; rfl

mutual
  /-- Projecting the first component of `annotateStackTree st t` recovers `t`. -/
  theorem mapFst_annotateStackTree (st : LocalStack CompId)
      (t : Tree (LocalEvent CompId ProcId) Nat) :
      mapInfoTree Prod.fst (annotateStackTree st t) = t := by
    cases t with
    | node n br =>
      simp only [annotateStackTree, mapInfoTree]
      congr 1
      exact mapFst_annotateStackBranches st br

  /-- Branch-list companion to `mapFst_annotateStackTree`. -/
  theorem mapFst_annotateStackBranches (st : LocalStack CompId)
      (br : Branches (LocalEvent CompId ProcId) Nat) :
      mapInfoBranches Prod.fst (annotateStackBranches st br) = br := by
    cases br with
    | bnil => rfl
    | bcons e t br' =>
      simp only [annotateStackBranches, mapInfoBranches]
      rw [mapFst_annotateStackTree (stepLocalStack st e) t, mapFst_annotateStackBranches st br']
end

private theorem branchMem_annotateStackBranches (st : LocalStack CompId)
    {e : LocalEvent CompId ProcId} {t : Tree (LocalEvent CompId ProcId) Nat}
    {br : Branches (LocalEvent CompId ProcId) Nat} (h : BranchMem e t br) :
    BranchMem e (annotateStackTree (stepLocalStack st e) t) (annotateStackBranches st br) := by
  induction h with
  | here rest => exact .here (annotateStackBranches st rest)
  | there _ ih => exact .there ih

/-- `BranchStep` lifts across `annotateStackTree`, updating the local stack by `stepLocalStack`. -/
theorem branchStep_annotateStackTree (st : LocalStack CompId)
    {t t' : Tree (LocalEvent CompId ProcId) Nat} {e : LocalEvent CompId ProcId}
    (h : BranchStep t e t') :
    BranchStep (annotateStackTree st t) e (annotateStackTree (stepLocalStack st e) t') := by
  cases t with
  | node n br =>
    exact branchStep_iff.mpr (branchMem_annotateStackBranches st (branchStep_iff.mp h))

/-- Program at Level (3): stack-aware call-return trees `Tree (LocalEvent) (Nat × LocalStack)`. -/
@[ext]
structure Prog3 (CompId : Type u) (ProcId : Type v) where
  /-- Initial compartment. -/
  mainComp : CompId
  /-- Stack-annotated tree for each compartment. -/
  trees : CompId → Tree (LocalEvent CompId ProcId) (Nat × LocalStack CompId)

/-- Execution state at Level (3): adds the active compartment and abstract cross-compartment
call stack `stack` (`gs.stack`, Section 4.1). -/
@[ext]
structure State3 (CompId : Type u) (ProcId : Type v) where
  /-- Remaining trace to produce. -/
  remTrace : Trace CompId ProcId
  /-- Compartment currently holding control. -/
  activeComp : CompId
  /-- Current stack-aware subtree per compartment. -/
  trees : CompId → Tree (LocalEvent CompId ProcId) (Nat × LocalStack CompId)
  /-- Ghost location map. -/
  locs : CompId → Nat
  /-- Abstract cross-compartment call stack (`gs.stack`). -/
  stack : CallStack CompId ProcId

/-- Initial state at Level (3) for program `p` replaying trace `m`. -/
@[expose] def initState3 (p : Prog3 CompId ProcId) (m : Trace CompId ProcId) :
    State3 CompId ProcId :=
  ⟨m, p.mainComp, p.trees, fun C ↦ (p.trees C).rootInfo.1, []⟩

/-- Small-step semantics for Level (3) enforcing `S-Step-Stack-Call` and `S-Step-Stack-Return`
(Section 4.1) and consistency with node stack snapshots. -/
inductive Step3 [DecidableEq CompId] :
    State3 CompId ProcId → Event CompId ProcId → State3 CompId ProcId → Prop where
  /-- `S-Step-Stack-Call`: cross-compartment call pushes `(c₁, p, c₂)` onto `stack`. -/
  | stepCall {t : Trace CompId ProcId} {c₁ c₂ : CompId} {p : ProcId} {z : Int}
      {trees : CompId → Tree (LocalEvent CompId ProcId) (Nat × LocalStack CompId)}
      {locs : CompId → Nat} {st : CallStack CompId ProcId}
      {T₁' T₂' : Tree (LocalEvent CompId ProcId) (Nat × LocalStack CompId)} :
    c₁ ≠ c₂ →
    locs c₁ = (trees c₁).rootInfo.1 →
    locs c₂ = (trees c₂).rootInfo.1 →
    (trees c₁).rootInfo.2 = projectStack c₁ st →
    (trees c₂).rootInfo.2 = projectStack c₂ st →
    BranchStep (trees c₁) (.outCall c₂ p z) T₁' →
    BranchStep (trees c₂) (.inCall p z) T₂' →
    T₁'.rootInfo.2 = projectStack c₁ ((c₁, p, c₂) :: st) →
    T₂'.rootInfo.2 = projectStack c₂ ((c₁, p, c₂) :: st) →
    Step3 ⟨.call c₁ p z c₂ :: t, c₁, trees, locs, st⟩ (.call c₁ p z c₂)
      ⟨t, c₂,
       updateComp (updateComp trees c₁ T₁') c₂ T₂',
       updateComp (updateComp locs c₁ T₁'.rootInfo.1) c₂ T₂'.rootInfo.1,
       (c₁, p, c₂) :: st⟩
  /-- `S-Step-Stack-Return`: cross-compartment return pops matching frame `(c₂, p, c₁)`. -/
  | stepRet {t : Trace CompId ProcId} {c₁ c₂ : CompId} {p : ProcId} {z : Int}
      {trees : CompId → Tree (LocalEvent CompId ProcId) (Nat × LocalStack CompId)}
      {locs : CompId → Nat} {st' : CallStack CompId ProcId}
      {T₁' T₂' : Tree (LocalEvent CompId ProcId) (Nat × LocalStack CompId)} :
    c₁ ≠ c₂ →
    locs c₁ = (trees c₁).rootInfo.1 →
    locs c₂ = (trees c₂).rootInfo.1 →
    (trees c₁).rootInfo.2 = projectStack c₁ ((c₂, p, c₁) :: st') →
    (trees c₂).rootInfo.2 = projectStack c₂ ((c₂, p, c₁) :: st') →
    BranchStep (trees c₁) (.outRet z) T₁' →
    BranchStep (trees c₂) (.inRet z) T₂' →
    T₁'.rootInfo.2 = projectStack c₁ st' →
    T₂'.rootInfo.2 = projectStack c₂ st' →
    Step3 ⟨.ret c₁ z c₂ :: t, c₁, trees, locs, (c₂, p, c₁) :: st'⟩ (.ret c₁ z c₂)
      ⟨t, c₂,
       updateComp (updateComp trees c₁ T₁') c₂ T₂',
       updateComp (updateComp locs c₁ T₁'.rootInfo.1) c₂ T₂'.rootInfo.1,
       st'⟩

/-- `Cslib.LTS` for Level (3). -/
@[expose] def lts3 [DecidableEq CompId] :
    Cslib.LTS (State3 CompId ProcId) (Event CompId ProcId) where
  Tr := Step3

/-- **Pass (c) (`↑_{(c)}`)**: annotates each compartment's tree with its local stack snapshot
starting from the empty stack. -/
@[expose] def passC (p : Prog2 CompId ProcId) : Prog3 CompId ProcId :=
  ⟨p.mainComp, fun C ↦ annotateStackTree [] (p.trees C)⟩

/-- Initial compartment of `passC`. -/
@[simp]
theorem passC_mainComp (p : Prog2 CompId ProcId) : (passC p).mainComp = p.mainComp := rfl

/-- Tree map of `passC`. -/
@[simp]
theorem passC_trees (p : Prog2 CompId ProcId) (C : CompId) :
    (passC p).trees C = annotateStackTree [] (p.trees C) := rfl

/-- Well-formedness invariants on a Level (3) program (projected onto `Nat` locations via
`mapInfoTree Prod.fst`). -/
structure WfProg3 [DecidableEq CompId] (p : Prog3 CompId ProcId) : Prop where
  /-- Distinct sibling branch labels. -/
  deterministic : ∀ C, DeterministicTree (p.trees C)
  /-- At most one outgoing branch when in control. -/
  uniqueCurrent : ∀ C, uniqueCurrentTree LocalEvent.isOutgoing (p.trees C) = true
  /-- Strictly alternating control polarity. -/
  alternating : ∀ C, AlternatingTree LocalEvent.isOutgoing (decide (C = p.mainComp)) (p.trees C)
  /-- No self-call edges. -/
  noSelfCall : ∀ C, AllEdgesTree (LocalEvent.NoSelfOutCall C) (p.trees C)
  /-- Globally unique `Nat` location identifiers in each compartment's tree. -/
  uniqueLocs : ∀ C, UniqueLocsTree (mapInfoTree Prod.fst (p.trees C))
  /-- Root `Nat` identifier of every compartment's tree is `0`. -/
  rootZero : ∀ C, (p.trees C).rootInfo.1 = 0

/-- Pass (c) preserves all Level (2) well-formedness invariants. -/
theorem wfProg3_passC [DecidableEq CompId] {p : Prog2 CompId ProcId} (hp : WfProg2 p) :
    WfProg3 (passC p) where
  deterministic C :=
    deterministicTree_of_mapInfoTree (f := Prod.fst)
      (by dsimp only [passC]; rw [mapFst_annotateStackTree]; exact hp.deterministic C)
  uniqueCurrent C := by
    dsimp only [passC]
    have h := uniqueCurrentTree_mapInfoTree LocalEvent.isOutgoing Prod.fst
      (annotateStackTree [] (p.trees C))
    rw [mapFst_annotateStackTree] at h
    exact h.symm.trans (hp.uniqueCurrent C)
  alternating C :=
    alternatingTree_of_mapInfoTree (decide (C = p.mainComp)) (f := Prod.fst)
      (by dsimp only [passC]; rw [mapFst_annotateStackTree]; exact hp.alternating C)
  noSelfCall C :=
    allEdgesTree_of_mapInfoTree (f := Prod.fst)
      (by dsimp only [passC]; rw [mapFst_annotateStackTree]; exact hp.noSelfCall C)
  uniqueLocs C := by
    simp only [passC, mapFst_annotateStackTree]
    exact hp.uniqueLocs C
  rootZero C := by
    simp only [passC, annotateStackTree_rootInfo]
    exact hp.rootZero C

/-- Simulation relation `~_{(c)}` between Level (2) and Level (3) states (Section 5.2,
using `wfTraceAux` which refines Listing 6's `wfStackTrace`). -/
def SimC [DecidableEq CompId] (s₂ : State2 CompId ProcId) (s₃ : State3 CompId ProcId) : Prop :=
  s₃.remTrace = s₂.remTrace ∧
  s₃.locs = s₂.locs ∧
  wfTraceAux s₃.activeComp s₂.remTrace s₃.stack = true ∧
  (∀ C, s₃.trees C = annotateStackTree (projectStack C s₃.stack) (s₂.trees C))

/-- **Lemma 3 (`lemma:fwd-sim-ini`) for Pass (c)**: initial states at Levels (2) and (3) are
related by `SimC` whenever `m` is a well-formed trace from `p.mainComp`. -/
theorem fwd_sim_init_c [DecidableEq CompId] (p : Prog2 CompId ProcId) {m : Trace CompId ProcId}
    (hm : WfTrace p.mainComp m) :
    SimC (initState2 p m) (initState3 (passC p) m) :=
  ⟨rfl, funext fun C ↦ by simp [initState2, initState3, passC], hm.wfTraceAux, fun _ ↦ rfl⟩

/-- **Lemma 4 (`lemma:fwd-sim`) for Pass (c)**: `SimC` is a `Cslib.LTS.IsSimulation` from
`lts2` to `lts3`. -/
theorem fwd_sim_c [DecidableEq CompId] :
    Cslib.LTS.IsSimulation (lts2 (CompId := CompId) (ProcId := ProcId)) lts3 SimC := by
  intro s₂ s₃ hrel e s₂' hstep
  rcases hrel with ⟨htr, hlocs, hwf, htrees⟩
  cases hstep with
  | step hcross hle₁ hle₂ hloc₁ hloc₂ hbr₁ hbr₂ =>
    rename_i t trees₂ locs₂ le₁ le₂ T₁' T₂'
    cases s₃ with
    | mk tr₃ active₃ trees₃ locs₃ st₃ =>
      simp only at htr hlocs hwf htrees
      subst htr
      subst hlocs
      cases e with
      | call c₁ p z c₂ =>
        rw [Event.isCrossComp_call] at hcross
        rw [Event.curComp_call] at hle₁ hloc₁ hbr₁
        rw [Event.nextComp_call] at hle₂ hloc₂ hbr₂
        rw [projectEvent_call_left] at hle₁
        rw [projectEvent_call_right hcross] at hle₂
        cases hle₁
        cases hle₂
        simp only [wfTraceAux, Bool.and_eq_true, decide_eq_true_eq] at hwf
        rcases hwf with ⟨⟨rfl, _⟩, hwf'⟩
        let U₁' := annotateStackTree (projectStack c₁ ((c₁, p, c₂) :: st₃)) T₁'
        let U₂' := annotateStackTree (projectStack c₂ ((c₁, p, c₂) :: st₃)) T₂'
        have hbr₁' : BranchStep (trees₃ c₁) (.outCall c₂ p z) U₁' := by
          rw [htrees c₁]
          dsimp only [U₁']
          rw [projectStack_cons_left]
          exact branchStep_annotateStackTree (projectStack c₁ st₃) hbr₁
        have hbr₂' : BranchStep (trees₃ c₂) (.inCall p z) U₂' := by
          rw [htrees c₂]
          dsimp only [U₂']
          rw [projectStack_cons_right hcross]
          exact branchStep_annotateStackTree (projectStack c₂ st₃) hbr₂
        have hstep₃ : Step3 ⟨.call c₁ p z c₂ :: t, c₁, trees₃, locs₃, st₃⟩ (.call c₁ p z c₂)
            ⟨t, c₂,
             updateComp (updateComp trees₃ c₁ U₁') c₂ U₂',
             updateComp (updateComp locs₃ c₁ U₁'.rootInfo.1) c₂ U₂'.rootInfo.1,
             (c₁, p, c₂) :: st₃⟩ :=
          .stepCall hcross
            (by rw [htrees c₁, annotateStackTree_rootInfo]; exact hloc₁)
            (by rw [htrees c₂, annotateStackTree_rootInfo]; exact hloc₂)
            (by rw [htrees c₁, annotateStackTree_rootInfo])
            (by rw [htrees c₂, annotateStackTree_rootInfo])
            hbr₁' hbr₂'
            (by simp [U₁'])
            (by simp [U₂'])
        refine ⟨_, hstep₃, rfl, ?_, hwf', ?_⟩
        · simp [U₁', U₂']
        · intro C
          simp only [Event.curComp_call, Event.nextComp_call]
          by_cases hC₂ : C = c₂
          · subst hC₂; simp [updateComp_same, U₂']
          · rw [updateComp_of_ne _ hC₂, updateComp_of_ne _ hC₂]
            by_cases hC₁ : C = c₁
            · subst hC₁; simp [updateComp_same, U₁']
            · rw [updateComp_of_ne _ hC₁, updateComp_of_ne _ hC₁, htrees C]
              rw [projectStack_cons_other (fun h ↦ hC₁ h.symm) (fun h ↦ hC₂ h.symm)]
      | ret c₁ z c₂ =>
        rw [Event.isCrossComp_ret] at hcross
        rw [Event.curComp_ret] at hle₁ hloc₁ hbr₁
        rw [Event.nextComp_ret] at hle₂ hloc₂ hbr₂
        rw [projectEvent_ret_left] at hle₁
        rw [projectEvent_ret_right hcross] at hle₂
        cases hle₁
        cases hle₂
        cases st₃ with
        | nil => simp [wfTraceAux] at hwf
        | cons fr st₃' =>
          rcases fr with ⟨c₂', p, c₁'⟩
          simp only [wfTraceAux, Bool.and_eq_true, decide_eq_true_eq] at hwf
          rcases hwf with ⟨⟨⟨⟨rfl, _⟩, rfl⟩, rfl⟩, hwf'⟩
          let U₁' := annotateStackTree (projectStack c₁ st₃') T₁'
          let U₂' := annotateStackTree (projectStack c₂ st₃') T₂'
          have hbr₁' : BranchStep (trees₃ c₁) (.outRet z) U₁' := by
            rw [htrees c₁]
            dsimp only [U₁']
            have hst₁ : stepLocalStack (projectStack c₁ ((c₂, p, c₁) :: st₃'))
                (LocalEvent.outRet (ProcId := ProcId) z) = projectStack c₁ st₃' := by
              rw [stepLocalStack_outRet, projectStack_cons_right (Ne.symm hcross)]
              rfl
            rw [← hst₁]
            exact branchStep_annotateStackTree _ hbr₁
          have hbr₂' : BranchStep (trees₃ c₂) (.inRet z) U₂' := by
            rw [htrees c₂]
            dsimp only [U₂']
            have hst₂ : stepLocalStack (projectStack c₂ ((c₂, p, c₁) :: st₃'))
                (LocalEvent.inRet (ProcId := ProcId) z) = projectStack c₂ st₃' := by
              rw [stepLocalStack_inRet, projectStack_cons_left]
              rfl
            rw [← hst₂]
            exact branchStep_annotateStackTree _ hbr₂
          have hstep₃ :
              Step3 ⟨.ret c₁ z c₂ :: t, c₁, trees₃, locs₃, (c₂, p, c₁) :: st₃'⟩ (.ret c₁ z c₂)
                ⟨t, c₂,
                 updateComp (updateComp trees₃ c₁ U₁') c₂ U₂',
                 updateComp (updateComp locs₃ c₁ U₁'.rootInfo.1) c₂ U₂'.rootInfo.1,
                 st₃'⟩ :=
            .stepRet hcross
              (by rw [htrees c₁, annotateStackTree_rootInfo]; exact hloc₁)
              (by rw [htrees c₂, annotateStackTree_rootInfo]; exact hloc₂)
              (by rw [htrees c₁, annotateStackTree_rootInfo])
              (by rw [htrees c₂, annotateStackTree_rootInfo])
              hbr₁' hbr₂'
              (by simp [U₁'])
              (by simp [U₂'])
          refine ⟨_, hstep₃, rfl, ?_, hwf', ?_⟩
          · simp [U₁', U₂']
          · intro C
            simp only [Event.curComp_ret, Event.nextComp_ret]
            by_cases hC₂ : C = c₂
            · subst hC₂; simp [updateComp_same, U₂']
            · rw [updateComp_of_ne _ hC₂, updateComp_of_ne _ hC₂]
              by_cases hC₁ : C = c₁
              · subst hC₁; simp [updateComp_same, U₁']
              · rw [updateComp_of_ne _ hC₁, updateComp_of_ne _ hC₁, htrees C]
                rw [projectStack_cons_other (fun h ↦ hC₂ h.symm) (fun h ↦ hC₁ h.symm)]

/-- **Lemma 2 (`lemma:correct-step`) for Pass (c)**: Pass (c) preserves trace production for
every well-formed trace `m`. -/
theorem correct_step_c [DecidableEq CompId] {p : Prog2 CompId ProcId} {m : Trace CompId ProcId}
    (hm : WfTrace p.mainComp m)
    (h : ProducesTrace lts2 (initState2 p m) m) :
    ProducesTrace lts3 (initState3 (passC p) m) m :=
  correct_step_of_fwd_sim (fwd_sim_init_c p hm) fwd_sim_c h

end Level3

end Papers.arxiv_2503_19609
