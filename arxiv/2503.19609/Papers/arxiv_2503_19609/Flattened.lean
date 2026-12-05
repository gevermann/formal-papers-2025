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
public import Papers.arxiv_2503_19609.TreeLevels

/-!
# Flattened Rule Representation (Level 4) and Nanopass (d)

Formalizes Level (4) (the flattened list-of-rules representation) and Pass (d) from
Sections 4.2 and 5.2 of `arXiv:2503.19609`:

- `Rule`, `flattenTree`, `flattenBranches`: flattens a Level (3) stack-aware tree into a static
  list of transition rules `(loc, localEvent, nextLoc)`.
- `UniquenessIn`, `incomingCalls`, `incomingReturns`, `outgoingEvents` (Listing 7,
  `lst:uniqueness-flat`): uniqueness invariants for incoming calls, incoming returns, and
  outgoing events.
- `wfProg4_passD`: proves that the tree determinacy invariants (`DeterministicTree`,
  `uniqueCurrentTree`, `AlternatingTree`, `UniqueLocsTree`, `AllEdgesTree`) imply all
  flattened uniqueness and well-formedness invariants.
- `Prog4`, `State4`, `Step4`, `lts4`, `SimD`, `fwd_sim_init_d`, `fwd_sim_d`,
  `correct_step_d`: Level (4) semantics and forward simulation for Pass (d).
-/

public section

namespace Papers.arxiv_2503_19609

universe u v w

/-! ### Subtrees and Flattening -/

section SubtreesAndFlattening

variable {E : Type u} {A : Type v} {S : Type w}

mutual
  /-- Reflexive-transitive subtree relation on `Tree E A`. -/
  inductive Subtree (sub : Tree E A) : Tree E A → Prop where
    /-- Every tree is a subtree of itself. -/
    | refl : Subtree sub sub
    /-- A subtree occurring inside one of the root's child branches. -/
    | child {a : A} {br : Branches E A} : SubtreeBranches sub br → Subtree sub (.node a br)

  /-- Subtree occurrence inside a branch list. -/
  inductive SubtreeBranches (sub : Tree E A) : Branches E A → Prop where
    /-- `sub` occurs in the head child subtree. -/
    | head {e : E} {t : Tree E A} {br : Branches E A} :
      Subtree sub t → SubtreeBranches sub (.bcons e t br)
    /-- `sub` occurs in the tail of the branch list. -/
    | tail {e : E} {t : Tree E A} {br : Branches E A} :
      SubtreeBranches sub br → SubtreeBranches sub (.bcons e t br)
end

mutual
  /-- Every subtree's root location appears in `LocMemTree` of the containing tree. -/
  theorem locMemTree_of_subtree {sub t : Tree E (Nat × S)} (h : Subtree sub t) :
      LocMemTree sub.rootInfo.1 (mapInfoTree Prod.fst t) := by
    cases h with
    | refl =>
      cases sub with
      | node info br => exact .root (mapInfoBranches Prod.fst br)
    | child hbr =>
      exact .child (locMemBranches_of_subtreeBranches hbr)

  /-- Branch-list companion to `locMemTree_of_subtree`. -/
  theorem locMemBranches_of_subtreeBranches {sub : Tree E (Nat × S)}
      {br : Branches E (Nat × S)} (h : SubtreeBranches sub br) :
      LocMemBranches sub.rootInfo.1 (mapInfoBranches Prod.fst br) := by
    cases h with
    | head ht => exact .head (locMemTree_of_subtree ht)
    | tail hbr => exact .tail (locMemBranches_of_subtreeBranches hbr)
end

mutual
  /-- In a tree with globally unique `Nat` location identifiers, any two subtrees sharing the
  same root identifier are identical. -/
  theorem uniqueLocs_subtree_eq {sub₁ sub₂ t : Tree E (Nat × S)}
      (huniq : UniqueLocsTree (mapInfoTree Prod.fst t))
      (h₁ : Subtree sub₁ t) (h₂ : Subtree sub₂ t)
      (heq : sub₁.rootInfo.1 = sub₂.rootInfo.1) :
      sub₁ = sub₂ := by
    cases t with
    | node info br =>
      cases huniq with
      | node hnotmem huniqBr =>
        cases h₁ with
        | refl =>
          cases h₂ with
          | refl => rfl
          | child hbr₂ =>
            have hmem := locMemBranches_of_subtreeBranches hbr₂
            rw [← heq] at hmem
            exact absurd hmem hnotmem
        | child hbr₁ =>
          cases h₂ with
          | refl =>
            have hmem := locMemBranches_of_subtreeBranches hbr₁
            rw [heq] at hmem
            exact absurd hmem hnotmem
          | child hbr₂ =>
            exact uniqueLocs_subtreeBranches_eq huniqBr hbr₁ hbr₂ heq

  /-- Branch-list companion to `uniqueLocs_subtree_eq`. -/
  theorem uniqueLocs_subtreeBranches_eq {sub₁ sub₂ : Tree E (Nat × S)}
      {br : Branches E (Nat × S)}
      (huniq : UniqueLocsBranches (mapInfoBranches Prod.fst br))
      (h₁ : SubtreeBranches sub₁ br) (h₂ : SubtreeBranches sub₂ br)
      (heq : sub₁.rootInfo.1 = sub₂.rootInfo.1) :
      sub₁ = sub₂ := by
    cases br with
    | bnil => cases h₁
    | bcons e t br' =>
      cases huniq with
      | bcons huniqT huniqBr hdisj =>
        cases h₁ with
        | head ht₁ =>
          cases h₂ with
          | head ht₂ => exact uniqueLocs_subtree_eq huniqT ht₁ ht₂ heq
          | tail hbr₂ =>
            have hm₁ := locMemTree_of_subtree ht₁
            have hm₂ := locMemBranches_of_subtreeBranches hbr₂
            rw [← heq] at hm₂
            exact absurd hm₂ (hdisj _ hm₁)
        | tail hbr₁ =>
          cases h₂ with
          | head ht₂ =>
            have hm₁ := locMemBranches_of_subtreeBranches hbr₁
            have hm₂ := locMemTree_of_subtree ht₂
            rw [heq] at hm₁
            exact absurd hm₁ (hdisj _ hm₂)
          | tail hbr₂ =>
            exact uniqueLocs_subtreeBranches_eq huniqBr hbr₁ hbr₂ heq
end

mutual
  /-- `DeterministicTree` is hereditary to all subtrees. -/
  theorem deterministicTree_of_subtree {sub t : Tree E A}
      (hdet : DeterministicTree t) (h : Subtree sub t) : DeterministicTree sub := by
    cases h with
    | refl => exact hdet
    | child hbr =>
      cases hdet with
      | node hdetBr => exact deterministicTree_of_subtreeBranches hdetBr hbr

  /-- Branch-list companion to `deterministicTree_of_subtree`. -/
  theorem deterministicTree_of_subtreeBranches {sub : Tree E A} {br : Branches E A}
      (hdet : DeterministicBranches br) (h : SubtreeBranches sub br) : DeterministicTree sub := by
    cases h with
    | head ht =>
      cases hdet with
      | bcons _ hdetT _ => exact deterministicTree_of_subtree hdetT ht
    | tail hbr =>
      cases hdet with
      | bcons hdetBr _ _ => exact deterministicTree_of_subtreeBranches hdetBr hbr
end

mutual
  /-- `uniqueCurrentTree` is hereditary to all subtrees. -/
  theorem uniqueCurrentTree_of_subtree {isOut : E → Bool} {sub t : Tree E A}
      (huniq : uniqueCurrentTree isOut t = true) (h : Subtree sub t) :
      uniqueCurrentTree isOut sub = true := by
    cases h with
    | refl => exact huniq
    | child hbr =>
      simp only [uniqueCurrentTree] at huniq
      exact uniqueCurrentTree_of_subtreeBranches huniq hbr

  /-- Branch-list companion to `uniqueCurrentTree_of_subtree`. -/
  theorem uniqueCurrentTree_of_subtreeBranches {isOut : E → Bool} {sub : Tree E A}
      {br : Branches E A} (huniq : uniqueCurrentBranches isOut br = true)
      (h : SubtreeBranches sub br) :
      uniqueCurrentTree isOut sub = true := by
    cases h with
    | head ht =>
      simp only [uniqueCurrentBranches, Bool.and_eq_true] at huniq
      exact uniqueCurrentTree_of_subtree huniq.1 ht
    | tail hbr =>
      rename_i e t rest
      simp only [uniqueCurrentBranches, Bool.and_eq_true] at huniq
      cases ho : isOut e with
      | true =>
        rw [ho] at huniq
        cases rest with
        | bnil => cases hbr
        | bcons _ _ _ => simp at huniq
      | false =>
        rw [ho] at huniq
        exact uniqueCurrentTree_of_subtreeBranches huniq.2 hbr
end

mutual
  /-- Every subtree of an alternating tree is alternating for some polarity. -/
  theorem alternatingTree_of_subtree {isOut : E → Bool} (hasCtrl : Bool) {sub t : Tree E A}
      (halt : AlternatingTree isOut hasCtrl t) (h : Subtree sub t) :
      ∃ b, AlternatingTree isOut b sub := by
    cases h with
    | refl => exact ⟨hasCtrl, halt⟩
    | child hbr =>
      cases halt with
      | node haltBr => exact alternatingTree_of_subtreeBranches hasCtrl haltBr hbr

  /-- Branch-list companion to `alternatingTree_of_subtree`. -/
  theorem alternatingTree_of_subtreeBranches {isOut : E → Bool} (hasCtrl : Bool) {sub : Tree E A}
      {br : Branches E A} (halt : AlternatingBranches isOut hasCtrl br)
      (h : SubtreeBranches sub br) :
      ∃ b, AlternatingTree isOut b sub := by
    cases h with
    | head ht =>
      cases halt with
      | bcons _ haltT _ => exact alternatingTree_of_subtree (!hasCtrl) haltT ht
    | tail hbr =>
      cases halt with
      | bcons _ _ haltBr => exact alternatingTree_of_subtreeBranches hasCtrl haltBr hbr
end

mutual
  /-- `AllEdgesTree` is hereditary to all subtrees. -/
  theorem allEdgesTree_of_subtree {P : E → Prop} {sub t : Tree E A}
      (hall : AllEdgesTree P t) (h : Subtree sub t) : AllEdgesTree P sub := by
    cases h with
    | refl => exact hall
    | child hbr =>
      cases hall with
      | node hallBr => exact allEdgesTree_of_subtreeBranches hallBr hbr

  /-- Branch-list companion to `allEdgesTree_of_subtree`. -/
  theorem allEdgesTree_of_subtreeBranches {P : E → Prop} {sub : Tree E A} {br : Branches E A}
      (hall : AllEdgesBranches P br) (h : SubtreeBranches sub br) : AllEdgesTree P sub := by
    cases h with
    | head ht =>
      cases hall with
      | bcons _ hallT _ => exact allEdgesTree_of_subtree hallT ht
    | tail hbr =>
      cases hall with
      | bcons _ _ hallBr => exact allEdgesTree_of_subtreeBranches hallBr hbr
end

mutual
  /-- **Pass (d) (flattening)**: collects every edge `(srcLoc, event, dstLoc)` of a Level (3)
  tree into a static list of transition rules (Section 4.2). -/
  @[expose] def flattenTree : Tree E (Nat × S) → List (Nat × E × Nat)
    | .node (n, _) br => flattenBranches n br

  /-- Branch-list companion to `flattenTree`. -/
  @[expose] def flattenBranches (src : Nat) : Branches E (Nat × S) → List (Nat × E × Nat)
    | .bnil => []
    | .bcons e t br => (src, e, t.rootInfo.1) :: (flattenTree t ++ flattenBranches src br)
end

private theorem mem_flattenBranches_of_branchMem {src : Nat} {e : E} {t' : Tree E (Nat × S)}
    {br : Branches E (Nat × S)} (h : BranchMem e t' br) :
    (src, e, t'.rootInfo.1) ∈ flattenBranches src br := by
  induction h with
  | here rest => exact .head _
  | there _ ih =>
    simp only [flattenBranches, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr ih)

/-- Every direct `BranchStep` out of `t` appears as a rule in `flattenTree t`. -/
theorem mem_flattenTree_of_branchStep {t t' : Tree E (Nat × S)} {e : E}
    (h : BranchStep t e t') :
    (t.rootInfo.1, e, t'.rootInfo.1) ∈ flattenTree t := by
  cases t with
  | node info br =>
    rcases info with ⟨n, s⟩
    exact mem_flattenBranches_of_branchMem (branchStep_iff.mp h)

private theorem flattenTree_subset_flattenBranches_of_branchMem {src : Nat} {e : E}
    {t' : Tree E (Nat × S)} {br : Branches E (Nat × S)} (h : BranchMem e t' br) :
    ∀ r ∈ flattenTree t', r ∈ flattenBranches src br := by
  induction h with
  | here rest =>
    intro r hr
    simp only [flattenBranches, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl hr)
  | there _ ih =>
    intro r hr
    simp only [flattenBranches, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (ih r hr))

/-- Stepping to a child subtree shrinks the set of derived rules (every rule of the child is
already in the parent's flattened rule list; Section 5.2). -/
theorem flattenTree_subset_of_branchStep {t t' : Tree E (Nat × S)} {e : E}
    (h : BranchStep t e t') :
    ∀ r ∈ flattenTree t', r ∈ flattenTree t := by
  cases t with
  | node info br =>
    rcases info with ⟨n, s⟩
    exact flattenTree_subset_flattenBranches_of_branchMem (branchStep_iff.mp h)

mutual
  /-- Every rule `(n, e, n')` in `flattenTree t` arises from a subtree `sub` of `t` rooted at
  `n` with a direct child `t'` along `e` rooted at `n'`. -/
  theorem exists_subtree_of_mem_flattenTree {t : Tree E (Nat × S)} {n n' : Nat} {e : E}
      (h : (n, e, n') ∈ flattenTree t) :
      ∃ (sub t' : Tree E (Nat × S)),
        Subtree sub t ∧ sub.rootInfo.1 = n ∧ BranchStep sub e t' ∧ t'.rootInfo.1 = n' := by
    cases t with
    | node info br =>
      rcases info with ⟨m, s⟩
      simp only [flattenTree] at h
      rcases exists_of_mem_flattenBranches h with
        ⟨rfl, t', hmem, hrt⟩ | ⟨sub, t', hsub, hrt₁, hstep, hrt₂⟩
      · exact ⟨.node (n, s) br, t', .refl, rfl, branchStep_iff.mpr hmem, hrt⟩
      · exact ⟨sub, t', .child hsub, hrt₁, hstep, hrt₂⟩

  /-- Branch-list companion to `exists_subtree_of_mem_flattenTree`. -/
  theorem exists_of_mem_flattenBranches {src : Nat} {br : Branches E (Nat × S)}
      {n n' : Nat} {e : E} (h : (n, e, n') ∈ flattenBranches src br) :
      (n = src ∧ ∃ t', BranchMem e t' br ∧ t'.rootInfo.1 = n') ∨
      ∃ (sub t' : Tree E (Nat × S)),
        SubtreeBranches sub br ∧ sub.rootInfo.1 = n ∧ BranchStep sub e t' ∧ t'.rootInfo.1 = n' := by
    cases br with
    | bnil => cases h
    | bcons e₀ t₀ br₀ =>
      simp only [flattenBranches, List.mem_cons, List.mem_append, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | ht₀ | hbr₀
      · exact Or.inl ⟨rfl, t₀, .here br₀, rfl⟩
      · obtain ⟨sub, t', hsub, hrt₁, hstep, hrt₂⟩ := exists_subtree_of_mem_flattenTree ht₀
        exact Or.inr ⟨sub, t', .head hsub, hrt₁, hstep, hrt₂⟩
      · rcases exists_of_mem_flattenBranches hbr₀ with
          ⟨rfl, t', hmem, hrt⟩ | ⟨sub, t', hsub, hrt₁, hstep, hrt₂⟩
        · exact Or.inl ⟨rfl, t', .there hmem, hrt⟩
        · exact Or.inr ⟨sub, t', .tail hsub, hrt₁, hstep, hrt₂⟩
end

end SubtreesAndFlattening

/-! ### Level (4): Flattened Rules, Uniqueness Invariants, and Forward Simulation -/

section Level4

variable {CompId : Type u} {ProcId : Type v}

/-- A single flattened transition rule `(srcLoc, localEvent, dstLoc)` (Section 4.2). -/
abbrev Rule (CompId : Type u) (ProcId : Type v) := Nat × LocalEvent CompId ProcId × Nat

/-- **Listing 7 (`lst:uniqueness-flat`, Section 5.2)**: Uniqueness of values associated with
each key in an association list (`uniqueness_in`). -/
def UniquenessIn {α : Type u} {β : Type v} (l : List (β × α)) : Prop :=
  ∀ b a a', (b, a) ∈ l → (b, a') ∈ l → a = a'

/-- Extracts the uniqueness implication from `UniquenessIn`. -/
theorem UniquenessIn.apply {α : Type u} {β : Type v} {l : List (β × α)}
    (h : UniquenessIn l) {b : β} {a a' : α} (h₁ : (b, a) ∈ l) (h₂ : (b, a') ∈ l) :
    a = a' :=
  h b a a' h₁ h₂

/-- `UniquenessIn` is downward-closed under list inclusion. -/
theorem UniquenessIn.of_subset {α : Type u} {β : Type v} {l₁ l₂ : List (β × α)}
    (h : UniquenessIn l₂) (hsub : ∀ x ∈ l₁, x ∈ l₂) : UniquenessIn l₁ :=
  fun b a a' h₁ h₂ ↦ h b a a' (hsub _ h₁) (hsub _ h₂)

/-- Extracts incoming-call `(loc, proc, arg) ↦ nextLoc` entries from a rule list
(`incoming_calls`, Listing 7). -/
@[expose] def incomingCalls (es : List (Rule CompId ProcId)) :
    List ((Nat × ProcId × Int) × Nat) :=
  es.filterMap fun
    | (n, .inCall p z, n') => some ((n, p, z), n')
    | _ => none

/-- Extracts incoming-return `(loc, val) ↦ nextLoc` entries from a rule list. -/
@[expose] def incomingReturns (es : List (Rule CompId ProcId)) :
    List ((Nat × Int) × Nat) :=
  es.filterMap fun
    | (n, .inRet z, n') => some ((n, z), n')
    | _ => none

/-- Extracts outgoing-event `loc ↦ (localEvent, nextLoc)` entries from a rule list. -/
@[expose] def outgoingEvents (es : List (Rule CompId ProcId)) :
    List (Nat × (LocalEvent CompId ProcId × Nat)) :=
  es.filterMap fun
    | (n, .outCall callee p z, n') => some (n, (.outCall callee p z, n'))
    | (n, .outRet z, n') => some (n, (.outRet z, n'))
    | _ => none

/-- Program at Level (4): an initial compartment and a static rule list per compartment
(Section 4.2). -/
@[ext]
structure Prog4 (CompId : Type u) (ProcId : Type v) where
  /-- Initial compartment. -/
  mainComp : CompId
  /-- Static flattened transition rules for each compartment (`prog_rules`). -/
  rules : CompId → List (Rule CompId ProcId)

/-- Execution state at Level (4): remaining trace, active compartment, ghost location map,
and abstract call stack (the rule lists do not shrink during execution). -/
@[ext]
structure State4 (CompId : Type u) (ProcId : Type v) where
  /-- Remaining trace to produce. -/
  remTrace : Trace CompId ProcId
  /-- Compartment currently holding control. -/
  activeComp : CompId
  /-- Current location identifier per compartment. -/
  locs : CompId → Nat
  /-- Abstract cross-compartment call stack. -/
  stack : CallStack CompId ProcId

/-- Initial state at Level (4) for program `p` replaying trace `m` (all compartments start at
root location `0` with empty call stack). -/
@[expose] def initState4 (p : Prog4 CompId ProcId) (m : Trace CompId ProcId) :
    State4 CompId ProcId :=
  ⟨m, p.mainComp, fun _ ↦ 0, []⟩

/-- Initial location of every compartment in `initState4` is `0`. -/
@[simp]
theorem initState4_locs (p : Prog4 CompId ProcId) (m : Trace CompId ProcId) (C : CompId) :
    (initState4 p m).locs C = 0 := rfl

/-- Small-step semantics for Level (4) (Section 4.2): a step can be taken iff both involved
compartments contain a matching rule in `p.rules` and the abstract call stack is respected. -/
inductive Step4 [DecidableEq CompId] (p : Prog4 CompId ProcId) :
    State4 CompId ProcId → Event CompId ProcId → State4 CompId ProcId → Prop where
  /-- Cross-compartment call step matching an outgoing call rule of `c₁` and an incoming call
  rule of `c₂`. -/
  | stepCall {t : Trace CompId ProcId} {c₁ c₂ : CompId} {proc : ProcId} {z : Int}
      {locs : CompId → Nat} {st : CallStack CompId ProcId} {n₁' n₂' : Nat} :
    c₁ ≠ c₂ →
    (locs c₁, .outCall c₂ proc z, n₁') ∈ p.rules c₁ →
    (locs c₂, .inCall proc z, n₂') ∈ p.rules c₂ →
    Step4 p ⟨.call c₁ proc z c₂ :: t, c₁, locs, st⟩ (.call c₁ proc z c₂)
      ⟨t, c₂, updateComp (updateComp locs c₁ n₁') c₂ n₂', (c₁, proc, c₂) :: st⟩
  /-- Cross-compartment return step popping `(c₂, proc, c₁)` and matching an outgoing return rule
  of `c₁` and an incoming return rule of `c₂`. -/
  | stepRet {t : Trace CompId ProcId} {c₁ c₂ : CompId} {proc : ProcId} {z : Int}
      {locs : CompId → Nat} {st' : CallStack CompId ProcId} {n₁' n₂' : Nat} :
    c₁ ≠ c₂ →
    (locs c₁, .outRet z, n₁') ∈ p.rules c₁ →
    (locs c₂, .inRet z, n₂') ∈ p.rules c₂ →
    Step4 p ⟨.ret c₁ z c₂ :: t, c₁, locs, (c₂, proc, c₁) :: st'⟩ (.ret c₁ z c₂)
      ⟨t, c₂, updateComp (updateComp locs c₁ n₁') c₂ n₂', st'⟩

/-- `Cslib.LTS` for Level (4) parameterized by program `p`. -/
@[expose] def lts4 [DecidableEq CompId] (p : Prog4 CompId ProcId) :
    Cslib.LTS (State4 CompId ProcId) (Event CompId ProcId) where
  Tr := Step4 p

/-- **Pass (d) (`↑_{(d)}`)**: flattens every compartment's Level (3) tree into its static rule
list. -/
@[expose] def passD (p : Prog3 CompId ProcId) : Prog4 CompId ProcId :=
  ⟨p.mainComp, fun C ↦ flattenTree (p.trees C)⟩

/-- Initial compartment of `passD`. -/
@[simp]
theorem passD_mainComp (p : Prog3 CompId ProcId) : (passD p).mainComp = p.mainComp := rfl

/-- Rule list of `passD`. -/
@[simp]
theorem passD_rules (p : Prog3 CompId ProcId) (C : CompId) :
    (passD p).rules C = flattenTree (p.trees C) := rfl

/-- Well-formedness of a flattened Level (4) program (Section 4.2 and Listing 7,
`lst:uniqueness-flat`). -/
structure WfProg4 (p : Prog4 CompId ProcId) : Prop where
  /-- Uniqueness of incoming-call rules per `(loc, proc, arg)` (`unique_incoming_calls`). -/
  uniqueIncomingCalls : ∀ C, UniquenessIn (incomingCalls (p.rules C))
  /-- Uniqueness of incoming-return rules per `(loc, val)`. -/
  uniqueIncomingReturns : ∀ C, UniquenessIn (incomingReturns (p.rules C))
  /-- Uniqueness of outgoing rules per `loc`. -/
  uniqueOutgoing : ∀ C, UniquenessIn (outgoingEvents (p.rules C))
  /-- No incoming call rule fires at location `0` of `mainComp` (where `mainComp` starts with
  control). -/
  noIncomingAtMainZero : ∀ proc z n', (0, .inCall proc z, n') ∉ p.rules p.mainComp
  /-- Every outgoing call targets a distinct compartment. -/
  noSelfCall : ∀ C n callee proc z n', (n, .outCall callee proc z, n') ∈ p.rules C → callee ≠ C

/-- Membership characterization for `incomingCalls`. -/
theorem mem_incomingCalls_iff {es : List (Rule CompId ProcId)} {n n' : Nat}
    {proc : ProcId} {z : Int} :
    ((n, proc, z), n') ∈ incomingCalls es ↔ (n, .inCall proc z, n') ∈ es := by
  simp only [incomingCalls, List.mem_filterMap]
  constructor
  · rintro ⟨⟨m, ev, m'⟩, hmem, hsome⟩
    cases ev with
    | inCall p₀ z₀ =>
      cases hsome
      exact hmem
    | outCall _ _ _ => cases hsome
    | outRet _ => cases hsome
    | inRet _ => cases hsome
  · intro hmem
    exact ⟨(n, .inCall proc z, n'), hmem, rfl⟩

/-- Membership characterization for `incomingReturns`. -/
theorem mem_incomingReturns_iff {es : List (Rule CompId ProcId)} {n n' : Nat} {z : Int} :
    ((n, z), n') ∈ incomingReturns es ↔ (n, .inRet z, n') ∈ es := by
  simp only [incomingReturns, List.mem_filterMap]
  constructor
  · rintro ⟨⟨m, ev, m'⟩, hmem, hsome⟩
    cases ev with
    | inRet z₀ =>
      cases hsome
      exact hmem
    | outCall _ _ _ => cases hsome
    | inCall _ _ => cases hsome
    | outRet _ => cases hsome
  · intro hmem
    exact ⟨(n, .inRet z, n'), hmem, rfl⟩

/-- Membership characterization for `outgoingEvents`. -/
theorem mem_outgoingEvents_iff {es : List (Rule CompId ProcId)} {n n' : Nat}
    {ev : LocalEvent CompId ProcId} :
    (n, (ev, n')) ∈ outgoingEvents es ↔ ev.isOutgoing = true ∧ (n, ev, n') ∈ es := by
  simp only [outgoingEvents, List.mem_filterMap]
  constructor
  · rintro ⟨⟨m, ev₀, m'⟩, hmem, hsome⟩
    cases ev₀ with
    | outCall c p z =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, hmem⟩
    | outRet z =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, hmem⟩
    | inCall _ _ => cases hsome
    | inRet _ => cases hsome
  · rintro ⟨ho, hmem⟩
    cases ev with
    | outCall c p z => exact ⟨(n, .outCall c p z, n'), hmem, rfl⟩
    | outRet z => exact ⟨(n, .outRet z, n'), hmem, rfl⟩
    | inCall _ _ => cases ho
    | inRet _ => cases ho

/-- `UniquenessIn (incomingCalls (r :: rest))` passes to the tail `rest`. -/
theorem UniquenessIn.incomingCalls_tail {r : Rule CompId ProcId} {rest : List (Rule CompId ProcId)}
    (h : UniquenessIn (incomingCalls (r :: rest))) :
    UniquenessIn (incomingCalls rest) :=
  h.of_subset fun ⟨⟨_, _, _⟩, _⟩ hx ↦
    mem_incomingCalls_iff.mpr (.tail _ (mem_incomingCalls_iff.mp hx))

/-- `UniquenessIn (incomingReturns (r :: rest))` passes to the tail `rest`. -/
theorem UniquenessIn.incomingReturns_tail {r : Rule CompId ProcId}
    {rest : List (Rule CompId ProcId)}
    (h : UniquenessIn (incomingReturns (r :: rest))) :
    UniquenessIn (incomingReturns rest) :=
  h.of_subset fun ⟨⟨_, _⟩, _⟩ hx ↦
    mem_incomingReturns_iff.mpr (.tail _ (mem_incomingReturns_iff.mp hx))

/-- `UniquenessIn (outgoingEvents (r :: rest))` passes to the tail `rest`. -/
theorem UniquenessIn.outgoingEvents_tail {r : Rule CompId ProcId}
    {rest : List (Rule CompId ProcId)}
    (h : UniquenessIn (outgoingEvents (r :: rest))) :
    UniquenessIn (outgoingEvents rest) :=
  h.of_subset fun ⟨_, ⟨_, _⟩⟩ hx ↦
    let ⟨ho, hm⟩ := mem_outgoingEvents_iff.mp hx
    mem_outgoingEvents_iff.mpr ⟨ho, .tail _ hm⟩

/-- **Flattened Uniqueness Theorem (Section 4.2 & Section 5.2, Listing 7)**:
Every well-formed Level (3) program flattens under Pass (d) to a well-formed Level (4) program
satisfying `uniqueIncomingCalls`, `uniqueIncomingReturns`, `uniqueOutgoing`,
`noIncomingAtMainZero`, and `noSelfCall`. -/
theorem wfProg4_passD [DecidableEq CompId] {p : Prog3 CompId ProcId} (hp : WfProg3 p) :
    WfProg4 (passD p) where
  uniqueIncomingCalls C := by
    rintro ⟨n, proc, z⟩ n₁' n₂' h₁ h₂
    have hm₁ := mem_incomingCalls_iff.mp h₁
    have hm₂ := mem_incomingCalls_iff.mp h₂
    obtain ⟨sub₁, t₁', hsub₁, hr₁, hst₁, ht₁⟩ := exists_subtree_of_mem_flattenTree hm₁
    obtain ⟨sub₂, t₂', hsub₂, hr₂, hst₂, ht₂⟩ := exists_subtree_of_mem_flattenTree hm₂
    have hsubEq : sub₁ = sub₂ := uniqueLocs_subtree_eq (hp.uniqueLocs C) hsub₁ hsub₂
      (hr₁.trans hr₂.symm)
    subst hsubEq
    have hdet : DeterministicTree sub₁ := deterministicTree_of_subtree (hp.deterministic C) hsub₁
    cases hdet with
    | node hbr =>
      have htEq : t₁' = t₂' :=
        hbr.unique_child (branchStep_iff.mp hst₁) (branchStep_iff.mp hst₂)
      rw [← ht₁, ← ht₂, htEq]
  uniqueIncomingReturns C := by
    rintro ⟨n, z⟩ n₁' n₂' h₁ h₂
    have hm₁ := mem_incomingReturns_iff.mp h₁
    have hm₂ := mem_incomingReturns_iff.mp h₂
    obtain ⟨sub₁, t₁', hsub₁, hr₁, hst₁, ht₁⟩ := exists_subtree_of_mem_flattenTree hm₁
    obtain ⟨sub₂, t₂', hsub₂, hr₂, hst₂, ht₂⟩ := exists_subtree_of_mem_flattenTree hm₂
    have hsubEq : sub₁ = sub₂ := uniqueLocs_subtree_eq (hp.uniqueLocs C) hsub₁ hsub₂
      (hr₁.trans hr₂.symm)
    subst hsubEq
    have hdet : DeterministicTree sub₁ := deterministicTree_of_subtree (hp.deterministic C) hsub₁
    cases hdet with
    | node hbr =>
      have htEq : t₁' = t₂' :=
        hbr.unique_child (branchStep_iff.mp hst₁) (branchStep_iff.mp hst₂)
      rw [← ht₁, ← ht₂, htEq]
  uniqueOutgoing C := by
    rintro n ⟨e₁, n₁'⟩ ⟨e₂, n₂'⟩ h₁ h₂
    obtain ⟨ho₁, hm₁⟩ := mem_outgoingEvents_iff.mp h₁
    obtain ⟨_, hm₂⟩ := mem_outgoingEvents_iff.mp h₂
    obtain ⟨sub₁, t₁', hsub₁, hr₁, hst₁, ht₁⟩ := exists_subtree_of_mem_flattenTree hm₁
    obtain ⟨sub₂, t₂', hsub₂, hr₂, hst₂, ht₂⟩ := exists_subtree_of_mem_flattenTree hm₂
    have hsubEq : sub₁ = sub₂ := uniqueLocs_subtree_eq (hp.uniqueLocs C) hsub₁ hsub₂
      (hr₁.trans hr₂.symm)
    subst hsubEq
    obtain ⟨b, halt⟩ := alternatingTree_of_subtree (decide (C = p.mainComp))
      (hp.alternating C) hsub₁
    have huniq := uniqueCurrentTree_of_subtree (hp.uniqueCurrent C) hsub₁
    obtain ⟨heEq, htEq⟩ := unique_outgoing_branch halt huniq hst₁ hst₂ ho₁
    rw [heEq, ← ht₁, ← ht₂, htEq]
  noIncomingAtMainZero proc z n' hmem := by
    obtain ⟨sub, t', hsub, hr, hst, _⟩ := exists_subtree_of_mem_flattenTree hmem
    have hsubEq : sub = p.trees p.mainComp :=
      uniqueLocs_subtree_eq (hp.uniqueLocs p.mainComp) hsub .refl
        (hr.trans (hp.rootZero p.mainComp).symm)
    subst hsubEq
    have halt : AlternatingTree LocalEvent.isOutgoing true (p.trees p.mainComp) := by
      simpa using hp.alternating p.mainComp
    have hstep := halt.step hst
    cases hstep.1
  noSelfCall C n callee proc z n' hmem := by
    obtain ⟨sub, t', hsub, _, hst, _⟩ := exists_subtree_of_mem_flattenTree hmem
    have hall := allEdgesTree_of_subtree (hp.noSelfCall C) hsub
    exact (hall.step hst).1

/-- Simulation relation `~_{(d)}` between Level (3) and Level (4) states (Section 5.2):
the flattened rule lists are supersets of all rules derivable from the current Level (3) trees. -/
def SimD (p₄ : Prog4 CompId ProcId) (s₃ : State3 CompId ProcId)
    (s₄ : State4 CompId ProcId) : Prop :=
  s₄.remTrace = s₃.remTrace ∧
  s₄.activeComp = s₃.activeComp ∧
  s₄.locs = s₃.locs ∧
  s₄.stack = s₃.stack ∧
  (∀ C r, r ∈ flattenTree (s₃.trees C) → r ∈ p₄.rules C)

/-- **Lemma 3 (`lemma:fwd-sim-ini`) for Pass (d)**: initial states at Levels (3) and (4) are
related by `SimD` whenever every compartment's root identifier is `0`. -/
theorem fwd_sim_init_d {p : Prog3 CompId ProcId} (hroot : ∀ C, (p.trees C).rootInfo.1 = 0)
    (m : Trace CompId ProcId) :
    SimD (passD p) (initState3 p m) (initState4 (passD p) m) :=
  ⟨rfl, rfl, funext fun C ↦ (hroot C).symm, rfl, fun _ _ hr ↦ hr⟩

/-- **Lemma 4 (`lemma:fwd-sim`) for Pass (d)**: `SimD (passD p)` is a `Cslib.LTS.IsSimulation`
from `lts3` to `lts4 (passD p)`. -/
theorem fwd_sim_d [DecidableEq CompId] (p₄ : Prog4 CompId ProcId) :
    Cslib.LTS.IsSimulation (lts3 (CompId := CompId) (ProcId := ProcId)) (lts4 p₄) (SimD p₄) := by
  intro s₃ s₄ hrel e s₃' hstep
  rcases hrel with ⟨htr, hact, hlocs, hst, hsub⟩
  cases hstep with
  | @stepCall t c₁ c₂ proc z trees locs st T₁' T₂' hne hloc₁ hloc₂ _ _ hbr₁ hbr₂ _ _ =>
    cases s₄ with
    | mk tr₄ act₄ locs₄ st₄ =>
      simp only at htr hact hlocs hst
      subst tr₄; subst act₄; subst locs₄; subst st₄
      have hr₁ : (locs c₁, .outCall c₂ proc z, T₁'.rootInfo.1) ∈ p₄.rules c₁ := by
        rw [hloc₁]; exact hsub c₁ _ (mem_flattenTree_of_branchStep hbr₁)
      have hr₂ : (locs c₂, .inCall proc z, T₂'.rootInfo.1) ∈ p₄.rules c₂ := by
        rw [hloc₂]; exact hsub c₂ _ (mem_flattenTree_of_branchStep hbr₂)
      refine ⟨_, .stepCall hne hr₁ hr₂, rfl, rfl, rfl, rfl, ?_⟩
      intro C r hr
      dsimp only at hr
      by_cases hC₂ : C = c₂
      · subst hC₂
        rw [updateComp_same] at hr
        exact hsub C r (flattenTree_subset_of_branchStep hbr₂ r hr)
      · rw [updateComp_of_ne _ hC₂] at hr
        by_cases hC₁ : C = c₁
        · subst hC₁
          rw [updateComp_same] at hr
          exact hsub C r (flattenTree_subset_of_branchStep hbr₁ r hr)
        · rw [updateComp_of_ne _ hC₁] at hr
          exact hsub C r hr
  | @stepRet t c₁ c₂ proc z trees locs st' T₁' T₂' hne hloc₁ hloc₂ _ _ hbr₁ hbr₂ _ _ =>
    cases s₄ with
    | mk tr₄ act₄ locs₄ st₄ =>
      simp only at htr hact hlocs hst
      subst tr₄; subst act₄; subst locs₄; subst st₄
      have hr₁ : (locs c₁, .outRet z, T₁'.rootInfo.1) ∈ p₄.rules c₁ := by
        rw [hloc₁]; exact hsub c₁ _ (mem_flattenTree_of_branchStep hbr₁)
      have hr₂ : (locs c₂, .inRet z, T₂'.rootInfo.1) ∈ p₄.rules c₂ := by
        rw [hloc₂]; exact hsub c₂ _ (mem_flattenTree_of_branchStep hbr₂)
      refine ⟨_, .stepRet hne hr₁ hr₂, rfl, rfl, rfl, rfl, ?_⟩
      intro C r hr
      dsimp only at hr
      by_cases hC₂ : C = c₂
      · subst hC₂
        rw [updateComp_same] at hr
        exact hsub C r (flattenTree_subset_of_branchStep hbr₂ r hr)
      · rw [updateComp_of_ne _ hC₂] at hr
        by_cases hC₁ : C = c₁
        · subst hC₁
          rw [updateComp_same] at hr
          exact hsub C r (flattenTree_subset_of_branchStep hbr₁ r hr)
        · rw [updateComp_of_ne _ hC₁] at hr
          exact hsub C r hr

/-- **Lemma 2 (`lemma:correct-step`) for Pass (d)**: Pass (d) preserves trace production for
every Level (3) program with root locations `0`. -/
theorem correct_step_d [DecidableEq CompId] {p : Prog3 CompId ProcId}
    (hroot : ∀ C, (p.trees C).rootInfo.1 = 0) {m : Trace CompId ProcId}
    (h : ProducesTrace lts3 (initState3 p m) m) :
    ProducesTrace (lts4 (passD p)) (initState4 (passD p) m) m :=
  correct_step_of_fwd_sim (fwd_sim_init_d hroot m) (fwd_sim_d (passD p)) h

end Level4

end Papers.arxiv_2503_19609
