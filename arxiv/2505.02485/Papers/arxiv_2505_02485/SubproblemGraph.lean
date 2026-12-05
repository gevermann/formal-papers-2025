module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kletzander, Tommaso Mannelli Mazzoli,
   Nysret Musliu, Pascal Van Hentenryck, "Integrating Column Generation and Large Neighborhood
   Search for Bus Driver Scheduling with Complex Break Constraints", arXiv:2505.02485v1,
   https://arxiv.org/abs/2505.02485v1, DOI: https://doi.org/10.1613/jair.1.19027. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.Chain
public import Mathlib.Order.WithBot
public import Papers.arxiv_2505_02485.MasterBranchPrice

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pricing Subproblem Network, 3-Hour Shift-End Extension, Branching Arcs, and Costs

This module formalizes the acyclic Resource-Constrained Shortest Path Problem (RCSPP) pricing
network for the Bus Driver Scheduling Problem (BDSP) in `arXiv:2505.02485v1`, its 3-hour
backward-reachability shift-end graph extension, the RCSPP branching arc filters (including a
counterexample and repair for the left-branch outgoing-only arc removal description), and the
node/arc cost structure under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_02485.RCSPPNode`, `hasRCSPPArc`, `rcsppTopoKey`, `hasRCSPPArc_acyclic`,
  `IsRCSPPShiftPath`, `rcsppShiftPathEquiv`: Base pricing network, topological embedding into
  `WithBot (WithTop I.legs)`, acyclicity, and bijection with nonempty chained shifts.
* `Papers.arxiv_2505_02485.hasRightBranchArc`, `hasLeftBranchArcLiteral`, `hasLeftBranchArc`,
  `shiftPathNodes_isChain_hasRightBranchArc_iff`, `shiftPathNodes_isChain_hasLeftBranchArc_iff`,
  `leftBranchArcLiteral_accepts_non_leftBranchShift`: Graph-level branching arc filters, exact
  correspondence with `IsRightBranchShift` / `IsLeftBranchShift`, and genuine-instance
  counterexample to removing only outgoing arcs from the first branched leg.
* `Papers.arxiv_2505_02485.ReachesLeg`, `backwardWindow3h`, `ExtRCSPPNode`, `hasExtRCSPPArc`,
  `hasExtRCSPPArc_acyclic`, `liftPathToExt`, `extRCSPPPathEquiv`, `optWindowTrimmedRest`,
  `extWindowRest_eq_exact`: 3-hour shift-end extended network, path-lift bijection, and exactness
  of window-trimmed rest along extended paths.
* `Papers.arxiv_2505_02485.nodeLength`, `nodeDrive`, `nodeCost`, `nodeDual`, `arcLength`,
  `arcRide`, `arcChange`, `arcSplit`, `arcRemain`, `arcRest`, `arcCost`: Node and arc quantities
  for pricing reduced-cost evaluation.

## Source correspondence

* Section 4.2, Figure 3, Figure 4, and
  Equations (5)–(11) (`\label{eq:length}`–`\label{eq:arc_cost}`): `RCSPPNode`, `hasRCSPPArc`,
  `ExtRCSPPNode`, `backwardWindow3h`, `extRCSPPPathEquiv`, `extWindowRest_eq_exact`, `arcCost`.
* Section 4.3 (`Branching`, lines 698–701): `hasRightBranchArc`, `hasLeftBranchArcLiteral`,
  `hasLeftBranchArc`, `shiftPathNodes_isChain_hasLeftBranchArc_iff`,
  `shiftPathNodes_isChain_hasRightBranchArc_iff`.

## Formalization Notes

* Section 4.3 (`Branching`, `arXiv:2505.02485v1` `main_arxiv.tex` line 700): Removing only outgoing
  arcs from leg `i` except `(i, j)` (`hasLeftBranchArcLiteral`) leaves paths visiting `j` without
  `i` (such as `source → j → target`) intact (`leftBranchArcLiteral_accepts_non_leftBranchShift`).
  `hasLeftBranchArc` additionally removes incoming arcs to `j` other than `(i, j)`.
-/

@[expose] public section

namespace Papers.arxiv_2505_02485

/-! ### 1. Base RCSPP Pricing Graph, Topological Order, Acyclicity, and Shift Bijection -/

/-- Nodes of the pricing RCSPP network (`source`, `leg l` for `l : I.legs`, and `target`). -/
inductive RCSPPNode (I : BDSPInstance) : Type
  | source : RCSPPNode I
  | leg (l : I.legs) : RCSPPNode I
  | target : RCSPPNode I

/-- Finite-type instance on `RCSPPNode I` via equivalence with `Option (Option I.legs)`. -/
noncomputable instance instFintypeRCSPPNode (I : BDSPInstance) : Fintype (RCSPPNode I) := by
  classical
  exact Fintype.ofEquiv (Option (Option I.legs))
    { toFun := fun | none => .source | some none => .target | some (some l) => .leg l
      invFun := fun | .source => none | .target => some none | .leg l => some (some l)
      left_inv := by rintro (_ | _ | l) <;> rfl
      right_inv := by rintro (_ | l | _) <;> rfl }

/-- Directed arc relation of the pricing RCSPP graph. -/
def hasRCSPPArc (I : BDSPInstance) : RCSPPNode I → RCSPPNode I → Prop
  | .source, .leg _ => True
  | .leg _, .target => True
  | .leg l₁, .leg l₂ => CanChainLegs I l₁.1 l₂.1
  | _, _ => False

theorem hasRCSPPArc_def (I : BDSPInstance) (u v : RCSPPNode I) :
    hasRCSPPArc I u v ↔ match u, v with
      | .source, .leg _ => True
      | .leg _, .target => True
      | .leg l₁, .leg l₂ => CanChainLegs I l₁.1 l₂.1
      | _, _ => False := by
  cases u <;> cases v <;> rfl

@[simp, grind =] theorem hasRCSPPArc_source_leg (I : BDSPInstance) (l : I.legs) :
    hasRCSPPArc I .source (.leg l) ↔ True := Iff.rfl
@[simp, grind =] theorem hasRCSPPArc_leg_target (I : BDSPInstance) (l : I.legs) :
    hasRCSPPArc I (.leg l) .target ↔ True := Iff.rfl
@[simp, grind =] theorem hasRCSPPArc_leg_leg (I : BDSPInstance) (l₁ l₂ : I.legs) :
    hasRCSPPArc I (.leg l₁) (.leg l₂) ↔ CanChainLegs I l₁.1 l₂.1 := Iff.rfl
@[simp] theorem not_hasRCSPPArc_to_source (I : BDSPInstance) (u : RCSPPNode I) :
    ¬ hasRCSPPArc I u .source := by cases u <;> simp [hasRCSPPArc]
@[simp] theorem not_hasRCSPPArc_from_target (I : BDSPInstance) (v : RCSPPNode I) :
    ¬ hasRCSPPArc I .target v := by cases v <;> simp [hasRCSPPArc]
@[simp] theorem not_hasRCSPPArc_source_target (I : BDSPInstance) :
    ¬ hasRCSPPArc I .source .target := by simp [hasRCSPPArc]

/-- Any leg-to-leg arc strictly advances in the canonical linear order on `I.legs`. -/
theorem hasRCSPPArc_leg_lt {I : BDSPInstance} {l₁ l₂ : I.legs}
    (h : hasRCSPPArc I (.leg l₁) (.leg l₂)) : l₁ < l₂ := by
  rw [hasRCSPPArc_leg_leg, canChainLegs_def] at h
  rw [legs_lt_iff, BusLeg.lt_def]
  exact Or.inl (lt_of_lt_of_le (I.startTime_lt_endTime l₁.1 l₁.2) h.1)

/-- Order-embedding key `source ↦ ⊥`, `leg l ↦ ↑↑l`, `target ↦ ↑⊤` in `WithBot (WithTop I.legs)`. -/
def rcsppTopoKey (I : BDSPInstance) : RCSPPNode I → WithBot (WithTop I.legs)
  | .source => ⊥
  | .leg l => ↑(l : WithTop I.legs)
  | .target => ↑(⊤ : WithTop I.legs)

@[simp] theorem rcsppTopoKey_source (I : BDSPInstance) : rcsppTopoKey I .source = ⊥ := rfl
@[simp] theorem rcsppTopoKey_leg (I : BDSPInstance) (l : I.legs) :
    rcsppTopoKey I (.leg l) = ↑(l : WithTop I.legs) := rfl
@[simp] theorem rcsppTopoKey_target (I : BDSPInstance) :
    rcsppTopoKey I .target = ↑(⊤ : WithTop I.legs) := rfl

theorem rcsppTopoKey_injective (I : BDSPInstance) : Function.Injective (rcsppTopoKey I) := by
  rintro (_ | l₁ | _) (_ | l₂ | _) h <;> try rfl
  all_goals simp only [rcsppTopoKey, WithBot.bot_ne_coe, WithBot.coe_ne_bot, WithBot.coe_inj,
    WithTop.coe_inj, WithTop.coe_ne_top, WithTop.top_ne_coe, RCSPPNode.leg.injEq] at h ⊢
  exact h

/-- Every directed arc of the RCSPP graph strictly increases `rcsppTopoKey`. -/
theorem rcsppTopoKey_lt_of_arc {I : BDSPInstance} {u v : RCSPPNode I}
    (h : hasRCSPPArc I u v) : rcsppTopoKey I u < rcsppTopoKey I v := by
  rcases u with _ | l₁ | _ <;> rcases v with _ | l₂ | _ <;> try exact False.elim h
  · exact WithBot.bot_lt_coe _
  · exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (hasRCSPPArc_leg_lt h))
  · exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top l₁)

private theorem isChain_map_of_imp {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hf : ∀ {a b}, R a b → S (f a) (f b)) :
    ∀ {xs : List α}, xs.IsChain R → (xs.map f).IsChain S
  | [], _ => .nil
  | [_], _ => .singleton _
  | _ :: _ :: _, h =>
      let ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
      List.isChain_cons_cons.mpr ⟨hf hab, isChain_map_of_imp f hf hr⟩

private theorem isChain_lt_head_getLast {α : Type*} [Preorder α] :
    ∀ (u : α) (vs : List α) (hne : vs ≠ []), (u :: vs).IsChain (· < ·) → u < vs.getLast hne
  | _, [_], _, h => (List.isChain_cons_cons.mp h).1
  | _, v :: w :: rest, _, h =>
      let ⟨huv, hr⟩ := List.isChain_cons_cons.mp h
      lt_trans huv (isChain_lt_head_getLast v (w :: rest) (List.cons_ne_nil _ _) hr)

/-- Every nonempty directed walk in the RCSPP graph strictly increases `rcsppTopoKey`. -/
theorem rcsppTopoKey_lt_of_walk {I : BDSPInstance} {u : RCSPPNode I} {vs : List (RCSPPNode I)}
    (hne : vs ≠ []) (hwalk : (u :: vs).IsChain (hasRCSPPArc I)) :
    rcsppTopoKey I u < rcsppTopoKey I (vs.getLast hne) := by
  have hne_map : vs.map (rcsppTopoKey I) ≠ [] := by simpa using hne
  rw [← List.getLast_map hne_map]
  exact isChain_lt_head_getLast _ _ hne_map
    (isChain_map_of_imp (rcsppTopoKey I) rcsppTopoKey_lt_of_arc hwalk)

/-- Acyclicity of the pricing RCSPP network: no nonempty directed walk returns to `u`. -/
theorem hasRCSPPArc_acyclic (I : BDSPInstance) (u : RCSPPNode I) (vs : List (RCSPPNode I))
    (hne : vs ≠ []) (hwalk : (u :: vs).IsChain (hasRCSPPArc I)) : vs.getLast hne ≠ u :=
  fun heq => lt_irrefl _ (heq ▸ rcsppTopoKey_lt_of_walk hne hwalk)

/-- Nonempty leg sequence forming a valid `source → ... → target` shift path in the RCSPP graph. -/
def IsRCSPPShiftPath (I : BDSPInstance) (legs : List I.legs) : Prop :=
  legs ≠ [] ∧ legs.IsChain (fun l₁ l₂ => CanChainLegs I l₁.1 l₂.1)

theorem isRCSPPShiftPath_def (I : BDSPInstance) (legs : List I.legs) :
  IsRCSPPShiftPath I legs ↔
    legs ≠ [] ∧ legs.IsChain (fun l₁ l₂ => CanChainLegs I l₁.1 l₂.1) := Iff.rfl

/-- Full node sequence `source :: legs.map .leg ++ [target]` associated with a leg list. -/
def shiftPathNodes (I : BDSPInstance) (legs : List I.legs) : List (RCSPPNode I) :=
  .source :: (legs.map RCSPPNode.leg ++ [RCSPPNode.target])

theorem shiftPathNodes_def (I : BDSPInstance) (legs : List I.legs) :
    shiftPathNodes I legs = .source :: (legs.map RCSPPNode.leg ++ [RCSPPNode.target]) := rfl

private theorem isChain_leg_append_target {I : BDSPInstance} :
    ∀ {legs : List I.legs}, legs ≠ [] →
      (legs.IsChain (fun l₁ l₂ => CanChainLegs I l₁.1 l₂.1) ↔
        (legs.map RCSPPNode.leg ++ [RCSPPNode.target]).IsChain (hasRCSPPArc I))
  | [], hne => absurd rfl hne
  | [_], _ => by simp
  | _ :: l₂ :: rest, _ => by
      simp only [List.map_cons, List.cons_append, List.isChain_cons_cons, hasRCSPPArc_leg_leg]
      exact and_congr_right fun _ => isChain_leg_append_target (List.cons_ne_nil l₂ rest)

/-- `legs` satisfies `IsRCSPPShiftPath` iff `shiftPathNodes I legs` is a walk in `hasRCSPPArc I`. -/
theorem shiftPathNodes_isChain_iff (I : BDSPInstance) (legs : List I.legs) :
    (shiftPathNodes I legs).IsChain (hasRCSPPArc I) ↔ IsRCSPPShiftPath I legs := by
  cases legs with
  | nil => simp [shiftPathNodes, IsRCSPPShiftPath]
  | cons l rest =>
      simp only [shiftPathNodes, List.map_cons, List.cons_append, List.isChain_cons_cons,
        hasRCSPPArc_source_leg, true_and, IsRCSPPShiftPath, ne_eq, reduceCtorEq, not_false_eq_true]
      exact (isChain_leg_append_target (List.cons_ne_nil l rest)).symm

private theorem pairwise_lt_of_isChain_lt {α : Type*} [Preorder α] :
    ∀ {xs : List α}, xs.IsChain (· < ·) → xs.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | _ :: _ :: _, h => by
      obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
      have ih := pairwise_lt_of_isChain_lt hr
      refine List.pairwise_cons.mpr ⟨fun z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hab)
        fun hzr => lt_trans hab ((List.pairwise_cons.mp ih).1 z hzr), ih⟩

private theorem isChain_iff_forall_zip_tail {α : Type*} (R : α → α → Prop) :
    ∀ (xs : List α), xs.IsChain R ↔ ∀ p ∈ xs.zip xs.tail, R p.1 p.2
  | [] | [_] => by simp
  | x :: y :: rest => by
      rw [List.isChain_cons_cons, List.tail_cons, List.zip_cons_cons, List.forall_mem_cons]
      exact and_congr_right fun _ => isChain_iff_forall_zip_tail R (y :: rest)

/-- Sorting the finset of legs of any valid `IsRCSPPShiftPath` recovers the exact original list. -/
theorem shiftLegList_toFinset_of_isRCSPPShiftPath {I : BDSPInstance} {legs : List I.legs}
    (hp : IsRCSPPShiftPath I legs) : shiftLegList I legs.toFinset = legs := by
  have hpw := pairwise_lt_of_isChain_lt (hp.2.imp fun _ _ h => hasRCSPPArc_leg_lt h)
  rw [shiftLegList_def]
  exact (List.toFinset_sort (· ≤ ·) (hpw.imp ne_of_lt)).mpr (hpw.imp le_of_lt)

/-- `shiftLegList I s` is a valid RCSPP shift path iff `s` is nonempty and chained. -/
theorem isRCSPPShiftPath_shiftLegList_iff (I : BDSPInstance) (s : Finset I.legs) :
    IsRCSPPShiftPath I (shiftLegList I s) ↔
      s.Nonempty ∧ ∀ p ∈ shiftConsecPairs I s, CanChainLegs I p.1.1 p.2.1 := by
  rw [isRCSPPShiftPath_def, shiftLegList_nonempty_iff, shiftConsecPairs_def,
    isChain_iff_forall_zip_tail (fun l₁ l₂ : I.legs => CanChainLegs I l₁.1 l₂.1)]

/-- Exact bijection between valid RCSPP shift paths and nonempty chained shifts `s`. -/
noncomputable def rcsppShiftPathEquiv (I : BDSPInstance) :
    {legs : List I.legs // IsRCSPPShiftPath I legs} ≃
      {s : Finset I.legs //
        s.Nonempty ∧ ∀ p ∈ shiftConsecPairs I s, CanChainLegs I p.1.1 p.2.1} where
  toFun p := ⟨p.1.toFinset, by
    rw [← isRCSPPShiftPath_shiftLegList_iff, shiftLegList_toFinset_of_isRCSPPShiftPath p.2]
    exact p.2⟩
  invFun s := ⟨shiftLegList I s.1, (isRCSPPShiftPath_shiftLegList_iff I s.1).mpr s.2⟩
  left_inv p := Subtype.ext (shiftLegList_toFinset_of_isRCSPPShiftPath p.2)
  right_inv s := Subtype.ext (by
    dsimp only; rw [shiftLegList_def]; exact s.1.sort_toFinset (· ≤ ·))

/-! ### 2. RCSPP Branching Arc Filters and Outgoing-Only Left-Branch Counterexample -/

/-- Right-branch RCSPP arc relation removing the single directed arc `(.leg l₁, .leg l₂)`. -/
def hasRightBranchArc (I : BDSPInstance) (l₁ l₂ : I.legs) (u v : RCSPPNode I) : Prop :=
  hasRCSPPArc I u v ∧ ¬ (u = .leg l₁ ∧ v = .leg l₂)

/-- Literal left-branch RCSPP arc relation removing only outgoing arcs from `.leg l₁` other than
`(.leg l₁, .leg l₂)`. -/
def hasLeftBranchArcLiteral (I : BDSPInstance) (l₁ l₂ : I.legs) (u v : RCSPPNode I) : Prop :=
  hasRCSPPArc I u v ∧ (u = .leg l₁ → v = .leg l₂)

/-- Repaired left-branch RCSPP arc relation removing all outgoing arcs from `.leg l₁` except
`(.leg l₁, .leg l₂)` and all incoming arcs to `.leg l₂` except `(.leg l₁, .leg l₂)`. -/
def hasLeftBranchArc (I : BDSPInstance) (l₁ l₂ : I.legs) (u v : RCSPPNode I) : Prop :=
  hasRCSPPArc I u v ∧ (u = .leg l₁ → v = .leg l₂) ∧ (v = .leg l₂ → u = .leg l₁)

private theorem isChain_and_iff {α : Type*} (R Q : α → α → Prop) :
    ∀ (xs : List α), xs.IsChain (fun a b => R a b ∧ Q a b) ↔ xs.IsChain R ∧ xs.IsChain Q
  | [] | [_] => by simp
  | x :: y :: rest => by
      simp only [List.isChain_cons_cons, isChain_and_iff R Q (y :: rest)]
      tauto

private theorem leg_append_target_zip_mem {I : BDSPInstance} :
    ∀ (legs : List I.legs) (hne : legs ≠ []),
      ∀ u v : RCSPPNode I,
        ((u, v) ∈ ((legs.map RCSPPNode.leg ++ [RCSPPNode.target]).zip
            (legs.map RCSPPNode.leg ++ [RCSPPNode.target]).tail) ↔
          (∃ p ∈ legs.zip legs.tail, u = .leg p.1 ∧ v = .leg p.2) ∨
            (u = .leg (legs.getLast hne) ∧ v = .target))
  | [], hne, _, _ => absurd rfl hne
  | [l], _, u, v => by simp [Prod.ext_iff]
  | a :: b :: rest, _, u, v => by
      have ih := leg_append_target_zip_mem (b :: rest) (List.cons_ne_nil b rest) u v
      simp only [List.map_cons, List.cons_append, List.tail_cons, List.zip_cons_cons,
        List.mem_cons, Prod.mk.injEq, exists_eq_or_imp,
        List.getLast_cons (List.cons_ne_nil b rest)] at ih ⊢
      rw [ih, or_assoc]

/-- A node sequence `shiftPathNodes I legs` is a valid walk in `hasRightBranchArc I l₁ l₂` iff
`legs` is a valid RCSPP shift path whose shift finset satisfies `IsRightBranchShift I l₁ l₂`. -/
theorem shiftPathNodes_isChain_hasRightBranchArc_iff (I : BDSPInstance) (l₁ l₂ : I.legs)
    (legs : List I.legs) :
    (shiftPathNodes I legs).IsChain (hasRightBranchArc I l₁ l₂) ↔
      IsRCSPPShiftPath I legs ∧ IsRightBranchShift I l₁ l₂ legs.toFinset := by
  unfold hasRightBranchArc
  rw [isChain_and_iff, shiftPathNodes_isChain_iff]
  refine and_congr_right fun hp => ?_
  rw [isRightBranchShift_iff_arc_filter, shiftConsecPairs_def,
    shiftLegList_toFinset_of_isRCSPPShiftPath hp]
  cases legs with
  | nil => exact absurd rfl hp.1
  | cons a rest =>
      rw [shiftPathNodes, List.map_cons, List.cons_append, List.isChain_cons_cons]
      simp only [reduceCtorEq, false_and, not_false_eq_true, true_and]
      rw [← List.cons_append, ← List.map_cons, isChain_iff_forall_zip_tail]
      constructor
      · intro h p hp_mem heq
        subst heq
        have hmem := (leg_append_target_zip_mem (a :: rest) hp.1 (.leg l₁) (.leg l₂)).mpr
          (Or.inl ⟨(l₁, l₂), hp_mem, rfl, rfl⟩)
        exact h _ hmem ⟨rfl, rfl⟩
      · rintro h ⟨u, v⟩ huv ⟨rfl, rfl⟩
        rcases (leg_append_target_zip_mem (a :: rest) hp.1 (.leg l₁) (.leg l₂)).mp huv with
          ⟨p, hp_mem, hp1, hp2⟩ | ⟨_, hvt⟩
        · exact h p hp_mem (Prod.ext (RCSPPNode.leg.inj hp1.symm) (RCSPPNode.leg.inj hp2.symm))
        · nomatch hvt

/-- A node sequence `shiftPathNodes I legs` is a valid walk in `hasLeftBranchArc I l₁ l₂` iff
`legs` is a valid RCSPP shift path whose shift finset satisfies `IsLeftBranchShift I l₁ l₂`. -/
theorem shiftPathNodes_isChain_hasLeftBranchArc_iff (I : BDSPInstance) (l₁ l₂ : I.legs)
    (legs : List I.legs) :
    (shiftPathNodes I legs).IsChain (hasLeftBranchArc I l₁ l₂) ↔
      IsRCSPPShiftPath I legs ∧ IsLeftBranchShift I l₁ l₂ legs.toFinset := by
  unfold hasLeftBranchArc
  rw [isChain_and_iff, shiftPathNodes_isChain_iff]
  refine and_congr_right fun hp => ?_
  have hlist := shiftLegList_toFinset_of_isRCSPPShiftPath hp
  have hs : legs.toFinset.Nonempty := by
    rw [← shiftLegList_nonempty_iff I, hlist]; exact hp.1
  rw [isLeftBranchShift_iff_arc_filter I hs l₁ l₂]
  cases legs with
  | nil => exact absurd rfl hp.1
  | cons a rest =>
      have hfirst : shiftFirstLeg I (a :: rest).toFinset hs = a := by
        have hmin : shiftFirstLeg I (a :: rest).toFinset hs =
            ((a :: rest).toFinset.sort (· ≤ ·))[0]'(by rw [← shiftLegList_def, hlist]; simp) :=
          Finset.min'_eq_sorted_zero
        rw [hmin]; simp_rw [← shiftLegList_def, hlist]; rfl
      have hlast : shiftLastLeg I (a :: rest).toFinset hs = (a :: rest).getLast hp.1 := by
        have hmax : shiftLastLeg I (a :: rest).toFinset hs =
            ((a :: rest).toFinset.sort (· ≤ ·)).getLast
              (by rw [← shiftLegList_def, hlist]; exact hp.1) := by
          change (a :: rest).toFinset.max' hs = _
          rw [List.getLast_eq_getElem]; exact Finset.max'_eq_sorted_last
        rw [hmax]; simp_rw [← shiftLegList_def, hlist]
      rw [hfirst, hlast, shiftConsecPairs_def, hlist, shiftPathNodes, List.map_cons,
        List.cons_append, List.isChain_cons_cons, ← List.cons_append, ← List.map_cons,
        isChain_iff_forall_zip_tail]
      constructor
      · rintro ⟨⟨_, hsrc⟩, hmid⟩
        refine ⟨fun ha => (nomatch hsrc (congrArg RCSPPNode.leg ha)),
          fun hgl => ?_, fun p hp_mem => ?_⟩
        · have hmem := (leg_append_target_zip_mem (a :: rest) hp.1 (.leg l₁) .target).mpr
            (Or.inr ⟨congrArg RCSPPNode.leg hgl.symm, rfl⟩)
          exact (nomatch (hmid _ hmem).1 rfl)
        · have hmem := (leg_append_target_zip_mem (a :: rest) hp.1 (.leg p.1) (.leg p.2)).mpr
            (Or.inl ⟨p, hp_mem, rfl, rfl⟩)
          exact ⟨fun h1 => RCSPPNode.leg.inj ((hmid _ hmem).1 (congrArg RCSPPNode.leg h1)),
            fun h2 => RCSPPNode.leg.inj ((hmid _ hmem).2 (congrArg RCSPPNode.leg h2))⟩
      · rintro ⟨hne_a, hne_last, hcon⟩
        refine ⟨⟨fun h => (nomatch h),
          fun h => absurd (RCSPPNode.leg.inj h) hne_a⟩, ?_⟩
        rintro ⟨u, v⟩ huv
        rcases (leg_append_target_zip_mem (a :: rest) hp.1 u v).mp huv with
          ⟨p, hp_mem, rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun h1 => congrArg RCSPPNode.leg ((hcon p hp_mem).1 (RCSPPNode.leg.inj h1)),
            fun h2 => congrArg RCSPPNode.leg ((hcon p hp_mem).2 (RCSPPNode.leg.inj h2))⟩
        · exact ⟨fun h1 => absurd (RCSPPNode.leg.inj h1) hne_last,
            fun h2 => (nomatch h2)⟩

/-- Counterexample on `lagrangianNuanceInstance` showing that removing only outgoing arcs from `l₁`
except `(l₁, l₂)` (`hasLeftBranchArcLiteral`) fails to exclude feasible shifts containing `l₂`
without `l₁`: the singleton path `[lagItem2]` traverses `hasLeftBranchArcLiteral` and induces a
feasible shift `{lagItem2}` violating `IsLeftBranchShift`. -/
theorem leftBranchArcLiteral_accepts_non_leftBranchShift :
    let I := lagrangianNuanceInstance
    (shiftPathNodes I [lagItem2]).IsChain (hasLeftBranchArcLiteral I lagItem1 lagItem2) ∧
      IsFeasibleShift I ([lagItem2].toFinset) ∧
      ¬ IsLeftBranchShift I lagItem1 lagItem2 ([lagItem2].toFinset) := by
  intro I
  have h12_ne : lagItem1 ≠ lagItem2 := fun h => by
    have hs : (100 : ℝ) = 195 := congrArg (fun x : I.legs => x.1.startTime) h; norm_num at hs
  have hto : ([lagItem2] : List I.legs).toFinset = {lagItem2} := by ext; simp
  refine ⟨?_, ?_, ?_⟩
  · simp [shiftPathNodes, hasLeftBranchArcLiteral, h12_ne.symm]
  · rw [hto]
    refine isFeasibleShift_singleton lagItem2 ?_ ?_
    · rw [BusLeg.duration_def]; change (280 : ℝ) - 195 ≤ 240; norm_num
    · rw [BusLeg.duration_def]
      change (if (0 : ℕ) = 0 then (15 : ℝ) else 0) + ((280 : ℝ) - 195) +
        (if (0 : ℕ) = 0 then 10 else 0) < 360
      norm_num
  · rw [hto, isLeftBranchShift_def]
    intro hL
    have hcon := hL (Or.inr (Finset.mem_singleton_self lagItem2))
    exact h12_ne (Finset.mem_singleton.mp ((areConsecutiveInShift_iff I _ _ _).mp hcon).1)

/-! ### 3. Extended RCSPP Graph for Shift-End Distance and Path Lift Bijection -/

/-- Reflexive-transitive leg-to-leg reachability in the RCSPP network. -/
def ReachesLeg (I : BDSPInstance) : I.legs → I.legs → Prop :=
  Relation.ReflTransGen (fun l₁ l₂ => CanChainLegs I l₁.1 l₂.1)

theorem reachesLeg_def (I : BDSPInstance) (i j : I.legs) :
    ReachesLeg I i j ↔ Relation.ReflTransGen (fun l₁ l₂ => CanChainLegs I l₁.1 l₂.1) i j :=
  Iff.rfl

@[simp] theorem reachesLeg_refl (I : BDSPInstance) (j : I.legs) : ReachesLeg I j j := .refl

theorem reachesLeg_head {I : BDSPInstance} {i k j : I.legs}
    (hik : CanChainLegs I i.1 k.1) (hkj : ReachesLeg I k j) : ReachesLeg I i j := .head hik hkj

theorem endTime_le_of_reachesLeg {I : BDSPInstance} {i j : I.legs}
    (h : ReachesLeg I i j) : i.1.endTime ≤ j.1.endTime := by
  induction h with
  | refl => exact le_rfl
  | @tail b c _ hbc ih =>
      rw [canChainLegs_def] at hbc; linarith [I.startTime_lt_endTime c.1 c.2, hbc.1]

/-- The 3-hour backward reachability set `N_j` of a candidate final leg `j`. -/
noncomputable def backwardWindow3h (I : BDSPInstance) (j : I.legs) : Finset I.legs :=
  by classical exact Finset.univ.filter fun i => ReachesLeg I i j ∧ j.1.endTime - i.1.endTime ≤ 180

theorem mem_backwardWindow3h_iff (I : BDSPInstance) (j i : I.legs) :
    i ∈ backwardWindow3h I j ↔ ReachesLeg I i j ∧ j.1.endTime - i.1.endTime ≤ 180 := by
  classical simp [backwardWindow3h]

@[simp] theorem self_mem_backwardWindow3h (I : BDSPInstance) (j : I.legs) :
    j ∈ backwardWindow3h I j :=
  (mem_backwardWindow3h_iff I j j).mpr ⟨reachesLeg_refl I j, by norm_num⟩

/-- `backwardWindow3h I j` is upward-closed along paths reaching `j`. -/
theorem backwardWindow3h_upward_closed {I : BDSPInstance} {i k j : I.legs}
    (hi : i ∈ backwardWindow3h I j) (hik : CanChainLegs I i.1 k.1) (hkj : ReachesLeg I k j) :
    k ∈ backwardWindow3h I j := by
  rw [mem_backwardWindow3h_iff] at hi ⊢; rw [canChainLegs_def] at hik
  exact ⟨hkj, by linarith [I.startTime_lt_endTime k.1 k.2, hik.1, hi.2]⟩

/-- Nodes of the shift-end-extended RCSPP graph (`source`, `orig i`, `indexed i j`, `target`). -/
inductive ExtRCSPPNode (I : BDSPInstance) : Type
  | source : ExtRCSPPNode I
  | orig (i : I.legs) : ExtRCSPPNode I
  | indexed (i j : I.legs) : ExtRCSPPNode I
  | target : ExtRCSPPNode I

/-- Finite-type instance on `ExtRCSPPNode I`. -/
noncomputable instance instFintypeExtRCSPPNode (I : BDSPInstance) : Fintype (ExtRCSPPNode I) := by
  classical
  exact Fintype.ofEquiv (Option (Option (I.legs ⊕ (I.legs × I.legs))))
    { toFun := fun
        | none => .source
        | some none => .target
        | some (some (Sum.inl i)) => .orig i
        | some (some (Sum.inr (i, j))) => .indexed i j
      invFun := fun
        | .source => none
        | .target => some none
        | .orig i => some (some (Sum.inl i))
        | .indexed i j => some (some (Sum.inr (i, j)))
      left_inv := by rintro (_ | _ | (_ | ⟨_, _⟩)) <;> rfl
      right_inv := by rintro (_ | _ | ⟨_, _⟩ | _) <;> rfl }

/-- Optional shift-end timestamp `Option ℝ` of an `ExtRCSPPNode` (`some j.endTime` on `indexed`). -/
def extNodeRefEnd {I : BDSPInstance} : ExtRCSPPNode I → Option ℝ
  | .indexed _ j => some j.1.endTime
  | _ => none

@[simp] theorem extNodeRefEnd_source (I : BDSPInstance) :
    extNodeRefEnd (.source : ExtRCSPPNode I) = none := rfl
@[simp] theorem extNodeRefEnd_orig {I : BDSPInstance} (i : I.legs) :
    extNodeRefEnd (.orig i) = none := rfl
@[simp] theorem extNodeRefEnd_indexed {I : BDSPInstance} (i j : I.legs) :
    extNodeRefEnd (.indexed i j) = some j.1.endTime := rfl
@[simp] theorem extNodeRefEnd_target (I : BDSPInstance) :
    extNodeRefEnd (.target : ExtRCSPPNode I) = none := rfl

/-- Projection from the extended RCSPP node set onto `RCSPPNode I`. -/
def extNodeProj {I : BDSPInstance} : ExtRCSPPNode I → RCSPPNode I
  | .source => .source
  | .orig i => .leg i
  | .indexed i _ => .leg i
  | .target => .target

@[simp] theorem extNodeProj_source (I : BDSPInstance) :
    extNodeProj (.source : ExtRCSPPNode I) = .source := rfl
@[simp] theorem extNodeProj_orig {I : BDSPInstance} (i : I.legs) :
    extNodeProj (.orig i) = .leg i := rfl
@[simp] theorem extNodeProj_indexed {I : BDSPInstance} (i j : I.legs) :
    extNodeProj (.indexed i j) = .leg i := rfl
@[simp] theorem extNodeProj_target (I : BDSPInstance) :
    extNodeProj (.target : ExtRCSPPNode I) = .target := rfl

/-- Directed arc relation of the shift-end-extended RCSPP graph. -/
def hasExtRCSPPArc (I : BDSPInstance) : ExtRCSPPNode I → ExtRCSPPNode I → Prop
  | .source, .orig _ => True
  | .source, .indexed i j => i ∈ backwardWindow3h I j
  | .orig i, .orig k => CanChainLegs I i.1 k.1
  | .orig i, .indexed k j =>
      i ∉ backwardWindow3h I j ∧ k ∈ backwardWindow3h I j ∧ CanChainLegs I i.1 k.1
  | .indexed i j, .indexed k j' =>
      j = j' ∧ i ∈ backwardWindow3h I j ∧ k ∈ backwardWindow3h I j ∧ CanChainLegs I i.1 k.1
  | .indexed i j, .target => i = j
  | _, _ => False

/-- Every arc in the extended RCSPP graph projects to a valid arc in the base RCSPP graph. -/
theorem hasRCSPPArc_of_hasExtRCSPPArc {I : BDSPInstance} {u v : ExtRCSPPNode I}
    (h : hasExtRCSPPArc I u v) : hasRCSPPArc I (extNodeProj u) (extNodeProj v) := by
  rcases u with _ | i | ⟨i, j⟩ | _ <;> rcases v with _ | k | ⟨k, j'⟩ | _ <;>
    simp only [hasExtRCSPPArc, extNodeProj, hasRCSPPArc] at h ⊢
  · exact h
  · exact h.2.2
  · exact h.2.2.2

/-- Acyclicity of the extended RCSPP graph, inherited via `extNodeProj` from `hasRCSPPArc`. -/
theorem hasExtRCSPPArc_acyclic (I : BDSPInstance) (u : ExtRCSPPNode I)
    (vs : List (ExtRCSPPNode I)) (hne : vs ≠ [])
    (hwalk : (u :: vs).IsChain (hasExtRCSPPArc I)) : vs.getLast hne ≠ u := fun heq => by
  have hne_map : vs.map extNodeProj ≠ [] := by simpa using hne
  apply hasRCSPPArc_acyclic I (extNodeProj u) (vs.map extNodeProj) hne_map
    (isChain_map_of_imp extNodeProj hasRCSPPArc_of_hasExtRCSPPArc hwalk)
  rw [List.getLast_map hne_map, heq]

/-- Canonical lift of leg `i` relative to final leg `j` (`indexed i j` on `N_j`, else `orig i`). -/
noncomputable def liftLegNode (I : BDSPInstance) (j i : I.legs) : ExtRCSPPNode I :=
  by classical exact if i ∈ backwardWindow3h I j then .indexed i j else .orig i

@[simp] theorem extNodeProj_liftLegNode (I : BDSPInstance) (j i : I.legs) :
    extNodeProj (liftLegNode I j i) = .leg i := by
  classical dsimp only [liftLegNode]; split_ifs <;> rfl

/-- Canonical extended `source → ... → target` node sequence of a nonempty shift path `legs`. -/
noncomputable def liftPathToExt (I : BDSPInstance) (legs : List I.legs) (hne : legs ≠ []) :
    List (ExtRCSPPNode I) :=
  .source :: (legs.map (liftLegNode I (legs.getLast hne)) ++ [ExtRCSPPNode.target])

theorem liftPathToExt_def (I : BDSPInstance) (legs : List I.legs) (hne : legs ≠ []) :
    liftPathToExt I legs hne =
      .source :: (legs.map (liftLegNode I (legs.getLast hne)) ++ [ExtRCSPPNode.target]) := rfl

theorem reachesLeg_getLast_of_isChain {I : BDSPInstance} :
    ∀ {legs : List I.legs} (hne : legs ≠ []),
      legs.IsChain (fun l₁ l₂ => CanChainLegs I l₁.1 l₂.1) →
      ∀ i ∈ legs, ReachesLeg I i (legs.getLast hne)
  | [], hne, _, _, _ => absurd rfl hne
  | [l], _, _, i, hi => by rw [List.mem_singleton.mp hi]; exact reachesLeg_refl I l
  | _ :: l₂ :: rest, _, hc, i, hi => by
      obtain ⟨h12, hr⟩ := List.isChain_cons_cons.mp hc
      have ih := reachesLeg_getLast_of_isChain (List.cons_ne_nil l₂ rest) hr
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact reachesLeg_head h12 (ih l₂ List.mem_cons_self)
      · exact ih i hi'

private theorem liftLegNode_step {I : BDSPInstance} {i k j : I.legs} (hik : CanChainLegs I i.1 k.1)
    (hkj : ReachesLeg I k j) : hasExtRCSPPArc I (liftLegNode I j i) (liftLegNode I j k) := by
  classical
  dsimp only [liftLegNode]
  by_cases hi : i ∈ backwardWindow3h I j
  · have hk := backwardWindow3h_upward_closed hi hik hkj
    rw [ite_eq_left hi, ite_eq_left hk]; exact ⟨rfl, hi, hk, hik⟩
  · rw [ite_eq_right hi]
    by_cases hk : k ∈ backwardWindow3h I j
    · rw [ite_eq_left hk]; exact ⟨hi, hk, hik⟩
    · rw [ite_eq_right hk]; exact hik

private theorem liftPathToExt_tail_isChain {I : BDSPInstance} (j : I.legs) :
    ∀ {legs : List I.legs} (hne : legs ≠ []), legs.getLast hne = j →
      legs.IsChain (fun l₁ l₂ => CanChainLegs I l₁.1 l₂.1) →
      (legs.map (liftLegNode I j) ++ [ExtRCSPPNode.target]).IsChain (hasExtRCSPPArc I)
  | [], hne, _, _ => absurd rfl hne
  | [l], _, hlast, _ => by
      classical
      simp only [List.getLast_singleton] at hlast; subst hlast
      simp only [List.map_singleton, List.singleton_append, List.isChain_cons_cons,
        List.isChain_singleton, and_true, liftLegNode, ite_eq_left (self_mem_backwardWindow3h I l)]
      trivial
  | l₁ :: l₂ :: rest, _, hlast, hc => by
      obtain ⟨h12, hr⟩ := List.isChain_cons_cons.mp hc
      have hlast' : (l₂ :: rest).getLast (List.cons_ne_nil _ _) = j := hlast
      simp only [List.map_cons, List.cons_append, List.isChain_cons_cons]
      exact ⟨liftLegNode_step h12
        (hlast' ▸ reachesLeg_getLast_of_isChain _ hr l₂ List.mem_cons_self),
        liftPathToExt_tail_isChain j (List.cons_ne_nil l₂ rest) hlast' hr⟩

/-- Every valid original shift path lifts via `liftPathToExt` to an extended RCSPP walk. -/
theorem liftPathToExt_isChain {I : BDSPInstance} {legs : List I.legs}
    (hp : IsRCSPPShiftPath I legs) : (liftPathToExt I legs hp.1).IsChain (hasExtRCSPPArc I) := by
  classical
  cases legs with
  | nil => exact absurd rfl hp.1
  | cons l₁ rest =>
      refine List.isChain_cons_cons.mpr ⟨?_, liftPathToExt_tail_isChain _ hp.1 rfl hp.2⟩
      dsimp only [liftLegNode]; split_ifs with hmem <;> simp [hasExtRCSPPArc, hmem]

/-- Predicate characterizing valid `source → ... → target` walks in the extended RCSPP graph. -/
def IsExtRCSPPShiftWalk (I : BDSPInstance) (w : List (ExtRCSPPNode I)) : Prop :=
  ∃ hne : w ≠ [], w.head hne = .source ∧ w.getLast hne = .target ∧ w.IsChain (hasExtRCSPPArc I)

/-- Extract the underlying sequence of bus legs visited by an extended RCSPP walk. -/
def extWalkLegs {I : BDSPInstance} : List (ExtRCSPPNode I) → List I.legs
  | [] => []
  | .orig i :: rest | .indexed i _ :: rest => i :: extWalkLegs rest
  | .source :: rest | .target :: rest => extWalkLegs rest

@[simp] theorem not_hasExtRCSPPArc_to_source (I : BDSPInstance) (u : ExtRCSPPNode I) :
    ¬ hasExtRCSPPArc I u .source := fun h =>
  not_hasRCSPPArc_to_source I (extNodeProj u) (hasRCSPPArc_of_hasExtRCSPPArc h)
@[simp] theorem not_hasExtRCSPPArc_from_target (I : BDSPInstance) (v : ExtRCSPPNode I) :
    ¬ hasExtRCSPPArc I .target v := fun h =>
  not_hasRCSPPArc_from_target I (extNodeProj v) (hasRCSPPArc_of_hasExtRCSPPArc h)
@[simp] theorem not_hasExtRCSPPArc_source_target (I : BDSPInstance) :
    ¬ hasExtRCSPPArc I .source .target := by simp [hasExtRCSPPArc]

private theorem ext_mid_characterization {I : BDSPInstance} :
    ∀ {mid : List (ExtRCSPPNode I)}, mid ≠ [] → (∀ v ∈ mid, v ≠ .source) →
      (mid ++ [ExtRCSPPNode.target]).IsChain (hasExtRCSPPArc I) →
      ∃ (legs : List I.legs) (hne : legs ≠ []), mid = legs.map (liftLegNode I (legs.getLast hne)) ∧
        legs.IsChain (fun l₁ l₂ => CanChainLegs I l₁.1 l₂.1)
  | [], hne, _, _ => absurd rfl hne
  | [v], _, _, hc => by
      classical
      simp only [List.singleton_append, List.isChain_cons_cons, List.isChain_singleton,
        and_true] at hc
      rcases v with _ | _ | ⟨i, j⟩ | _ <;> try exact False.elim hc
      change i = j at hc; subst hc
      refine ⟨[i], List.cons_ne_nil _ _, ?_, List.isChain_singleton i⟩
      simp only [List.getLast_singleton, List.map_singleton, liftLegNode,
        ite_eq_left (self_mem_backwardWindow3h I i)]
  | v :: w :: rest, _, hns, hc => by
      classical
      obtain ⟨hvw, hrest⟩ := List.isChain_cons_cons.mp (by simpa only [List.cons_append] using hc)
      obtain ⟨legs', hne', hmid', hc'⟩ := ext_mid_characterization (List.cons_ne_nil w rest)
        (fun x hx => hns x (List.mem_cons_of_mem _ hx)) hrest
      let j := legs'.getLast hne'
      obtain ⟨k, _, hlegs'⟩ := List.exists_cons_of_ne_nil hne'
      have hw_eq : w = liftLegNode I j k := by
        have hcons : w :: rest = legs'.map (liftLegNode I j) := hmid'
        rw [hlegs', List.map_cons, List.cons.injEq] at hcons; exact hcons.1
      have hkj := reachesLeg_getLast_of_isChain hne' hc' k (hlegs' ▸ List.mem_cons_self)
      rcases v with _ | i | ⟨i, _⟩ | _
      · exact absurd rfl (hns .source List.mem_cons_self)
      · have hstep : i ∉ backwardWindow3h I j ∧ CanChainLegs I i.1 k.1 := by
          rw [hw_eq] at hvw; dsimp only [liftLegNode] at hvw; split_ifs at hvw with hk
          · exact ⟨hvw.1, hvw.2.2⟩
          · exact ⟨fun hi => hk (backwardWindow3h_upward_closed hi hvw hkj), hvw⟩
        refine ⟨i :: legs', List.cons_ne_nil _ _, ?_, by
          rw [hlegs'] at hc' ⊢; exact List.isChain_cons_cons.mpr ⟨hstep.2, hc'⟩⟩
        rw [show (i :: legs').getLast _ = j from List.getLast_cons hne', List.map_cons, hmid']
        exact congrArg (· :: _) (ite_eq_right hstep.1).symm
      · rw [hw_eq] at hvw; dsimp only [liftLegNode] at hvw; split_ifs at hvw
        · rcases hvw with ⟨rfl, hi, _, hik⟩
          refine ⟨i :: legs', List.cons_ne_nil _ _, ?_, by
            rw [hlegs'] at hc' ⊢; exact List.isChain_cons_cons.mpr ⟨hik, hc'⟩⟩
          rw [show (i :: legs').getLast _ = j from List.getLast_cons hne', List.map_cons, hmid']
          exact congrArg (· :: _) (ite_eq_left hi).symm
        · exact False.elim hvw
      · exact False.elim (not_hasExtRCSPPArc_from_target I w hvw)

private theorem no_source_in_tail_of_isChain {I : BDSPInstance} :
    ∀ (u : ExtRCSPPNode I) (vs : List (ExtRCSPPNode I)),
      (u :: vs).IsChain (hasExtRCSPPArc I) → ∀ v ∈ vs, v ≠ .source
  | _, [], _, _, hv => False.elim (List.not_mem_nil hv)
  | u, v :: rest, hc, x, hx => by
      obtain ⟨huv, hr⟩ := List.isChain_cons_cons.mp hc
      exact (List.mem_cons.mp hx).elim
        (fun h heq => not_hasExtRCSPPArc_to_source I u (heq ▸ h ▸ huv))
        (no_source_in_tail_of_isChain v rest hr x)

@[simp] theorem extWalkLegs_map_liftLegNode_append_target (I : BDSPInstance) (j : I.legs) :
    ∀ (legs : List I.legs), extWalkLegs (legs.map (liftLegNode I j) ++ [ExtRCSPPNode.target]) = legs
  | [] => rfl
  | i :: rest => by
      classical
      simp only [List.map_cons, List.cons_append, liftLegNode]
      split_ifs <;> simp [extWalkLegs, extWalkLegs_map_liftLegNode_append_target I j rest]

@[simp] theorem extWalkLegs_liftPathToExt (I : BDSPInstance) (legs : List I.legs)
    (hne : legs ≠ []) : extWalkLegs (liftPathToExt I legs hne) = legs :=
  extWalkLegs_map_liftLegNode_append_target I (legs.getLast hne) legs

/-- Every valid extended walk `w` equals `liftPathToExt I legs hp.1` for a shift path `legs`. -/
theorem isExtRCSPPShiftWalk_iff (I : BDSPInstance) (w : List (ExtRCSPPNode I)) :
    IsExtRCSPPShiftWalk I w ↔
      ∃ (legs : List I.legs) (hp : IsRCSPPShiftPath I legs), w = liftPathToExt I legs hp.1 := by
  constructor
  · rintro ⟨hne, hhead, hlast, hc⟩
    obtain ⟨u, tail, hw⟩ := List.exists_cons_of_ne_nil hne
    have hu : u = .source := by rw [← hhead]; simp [hw]
    subst hu
    cases tail with
    | nil => simp [hw] at hlast
    | cons v rest =>
        have hlast_t : (v :: rest).getLast (List.cons_ne_nil v rest) = .target := by
          rw [← hlast]; simp [hw]
        have hmid_eq : (v :: rest).dropLast ++ [ExtRCSPPNode.target] = v :: rest :=
          hlast_t ▸ List.dropLast_append_getLast (List.cons_ne_nil v rest)
        cases hdl : (v :: rest).dropLast with
        | nil =>
            rw [hdl, List.nil_append] at hmid_eq; rw [hw, ← hmid_eq] at hc
            exact False.elim (not_hasExtRCSPPArc_source_target I (List.isChain_cons_cons.mp hc).1)
        | cons m₀ mrest =>
            rw [hdl] at hmid_eq
            have hns := no_source_in_tail_of_isChain .source (v :: rest) (hw ▸ hc)
            have hc_mid : ((m₀ :: mrest) ++ [ExtRCSPPNode.target]).IsChain (hasExtRCSPPArc I) := by
              rw [hw, ← hmid_eq] at hc; exact (List.isChain_cons_cons.mp hc).2
            obtain ⟨legs, hlegs_ne, hmap, hlegs_c⟩ :=
              ext_mid_characterization (List.cons_ne_nil _ _)
                (fun x hx => hns x (hmid_eq ▸ List.mem_append_left _ hx)) hc_mid
            exact ⟨legs, ⟨hlegs_ne, hlegs_c⟩, by rw [hw, ← hmid_eq, hmap]; rfl⟩
  · rintro ⟨legs, hp, rfl⟩
    refine ⟨List.cons_ne_nil _ _, rfl, ?_, liftPathToExt_isChain hp⟩
    dsimp only [liftPathToExt]
    rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl

/-- Exact bijection between original `IsRCSPPShiftPath`s and extended `IsExtRCSPPShiftWalk`s. -/
noncomputable def extRCSPPPathEquiv (I : BDSPInstance) :
    {legs : List I.legs // IsRCSPPShiftPath I legs} ≃
      {w : List (ExtRCSPPNode I) // IsExtRCSPPShiftWalk I w} where
  toFun p := ⟨liftPathToExt I p.1 p.2.1, (isExtRCSPPShiftWalk_iff I _).mpr ⟨p.1, p.2, rfl⟩⟩
  invFun w := ⟨extWalkLegs w.1, by
    obtain ⟨legs, hp, hw⟩ := (isExtRCSPPShiftWalk_iff I w.1).mp w.2
    rwa [hw, extWalkLegs_liftPathToExt]⟩
  left_inv p := Subtype.ext (extWalkLegs_liftPathToExt I p.1 p.2.1)
  right_inv w := Subtype.ext (by
    obtain ⟨legs, _, hw⟩ := (isExtRCSPPShiftWalk_iff I w.1).mp w.2
    have heq : extWalkLegs w.1 = legs := by rw [hw, extWalkLegs_liftPathToExt]
    dsimp only; conv_rhs => rw [hw]
    congr 1)

/-- Window-trimmed rest parameterized by `Option ℝ` shift-end reference (`none` represents `∞`). -/
def optWindowTrimmedRest (window spanAtEnd_i end_i rest_ij : ℝ) : Option ℝ → ℝ
  | none => rest_ij - max (window - spanAtEnd_i) 0
  | some E => windowTrimmedRest window spanAtEnd_i end_i rest_ij E

@[simp] theorem optWindowTrimmedRest_none (window spanAtEnd_i end_i rest_ij : ℝ) :
    optWindowTrimmedRest window spanAtEnd_i end_i rest_ij none =
      rest_ij - max (window - spanAtEnd_i) 0 := rfl

@[simp] theorem optWindowTrimmedRest_some (window spanAtEnd_i end_i rest_ij E : ℝ) :
    optWindowTrimmedRest window spanAtEnd_i end_i rest_ij (some E) =
      windowTrimmedRest window spanAtEnd_i end_i rest_ij E := rfl

/-- Zero-approximation-error identity for `optWindowTrimmedRest` on the extended RCSPP graph. -/
theorem extWindowRest_eq_exact {I : BDSPInstance} {i k j : I.legs} (hik : CanChainLegs I i.1 k.1)
    (hkj : ReachesLeg I k j) {window : ℝ} (hwin : window ≤ 180) (spanAtEnd_i : ℝ) :
    optWindowTrimmedRest window spanAtEnd_i i.1.endTime (legRest I i.1 k.1)
        (extNodeRefEnd (liftLegNode I j k)) =
      windowTrimmedRest window spanAtEnd_i i.1.endTime (legRest I i.1 k.1) j.1.endTime := by
  classical
  dsimp only [liftLegNode]; split_ifs with hk
  · rfl
  · dsimp only [extNodeRefEnd, optWindowTrimmedRest]; rw [windowTrimmedRest_def]
    have hnot : ¬ j.1.endTime - k.1.endTime ≤ 180 := fun hle =>
      hk ((mem_backwardWindow3h_iff I j k).mpr ⟨hkj, hle⟩)
    have hrest_le_gap : legRest I i.1 k.1 ≤ legGap i.1 k.1 := by
      rw [legRest_def]; split_ifs
      · rw [legRemain_def]; split_ifs
        · exact sub_nonneg.mpr ((canChainLegs_def I i.1 k.1).mp hik).1
        · linarith [legPassiveRide_nonneg I i.2 k.2]
      · exact sub_nonneg.mpr ((canChainLegs_def I i.1 k.1).mp hik).1
    have hnp : i.1.endTime + legRest I i.1 k.1 - (j.1.endTime - window) ≤ 0 := by
      linarith [legGap_def i.1 k.1, I.startTime_lt_endTime k.1 k.2]
    rw [max_eq_right hnp, sub_zero]

/-! ### 4. Pricing Network Node and Arc Cost Quantities -/

/-- Elapsed duration contributed by a pricing network node (`l.duration` on `leg l`, `0` else). -/
def nodeLength (I : BDSPInstance) : RCSPPNode I → ℝ | .leg l => l.1.duration | _ => 0
/-- Active bus-driving duration of a pricing network node (`l.duration` on `leg l`, `0` else). -/
def nodeDrive (I : BDSPInstance) : RCSPPNode I → ℝ | .leg l => l.1.duration | _ => 0
/-- Node cost `3 * nodeLength I u` (`3 * l.duration` on `leg l`, `0` on `source` and `target`). -/
def nodeCost (I : BDSPInstance) (u : RCSPPNode I) : ℝ := 3 * nodeLength I u
/-- Master-problem dual value attached to a node (`dual l` on `leg l`, `0` on `source`/`target`). -/
def nodeDual {I : BDSPInstance} (dual : I.legs → ℝ) : RCSPPNode I → ℝ | .leg l => dual l | _ => 0

@[simp] theorem nodeLength_source (I : BDSPInstance) : nodeLength I .source = 0 := rfl
@[simp] theorem nodeLength_target (I : BDSPInstance) : nodeLength I .target = 0 := rfl
@[simp] theorem nodeLength_leg (I : BDSPInstance) (l : I.legs) :
    nodeLength I (.leg l) = l.1.duration := rfl
@[simp] theorem nodeDrive_source (I : BDSPInstance) : nodeDrive I .source = 0 := rfl
@[simp] theorem nodeDrive_target (I : BDSPInstance) : nodeDrive I .target = 0 := rfl
@[simp] theorem nodeDrive_leg (I : BDSPInstance) (l : I.legs) :
    nodeDrive I (.leg l) = l.1.duration := rfl
@[simp] theorem nodeCost_source (I : BDSPInstance) : nodeCost I .source = 0 := by simp [nodeCost]
@[simp] theorem nodeCost_target (I : BDSPInstance) : nodeCost I .target = 0 := by simp [nodeCost]
@[simp] theorem nodeCost_leg (I : BDSPInstance) (l : I.legs) :
    nodeCost I (.leg l) = 3 * l.1.duration := rfl
@[simp] theorem nodeDual_source {I : BDSPInstance} (dual : I.legs → ℝ) :
    nodeDual dual .source = 0 := rfl
@[simp] theorem nodeDual_target {I : BDSPInstance} (dual : I.legs → ℝ) :
    nodeDual dual .target = 0 := rfl
@[simp] theorem nodeDual_leg {I : BDSPInstance} (dual : I.legs → ℝ) (l : I.legs) :
    nodeDual dual (.leg l) = dual l := rfl

/-- Elapsed time length `length_{ij}` of an arc in the pricing network. -/
def arcLength (I : BDSPInstance) : RCSPPNode I → RCSPPNode I → ℝ
  | .source, .leg l => I.startWork l.1.startPos
  | .leg l, .target => I.endWork l.1.endPos
  | .leg l₁, .leg l₂ => legGap l₁.1 l₂.1
  | _, _ => 0

/-- Passive ride duration `ride_{ij}` on an arc (`legPassiveRide` between legs, `0` otherwise). -/
def arcRide (I : BDSPInstance) : RCSPPNode I → RCSPPNode I → ℝ
  | .leg l₁, .leg l₂ => legPassiveRide I l₁.1 l₂.1
  | _, _ => 0

/-- Tour-change indicator `change_{ij}` on an arc (`legTourChange` between legs, `0` otherwise). -/
def arcChange (I : BDSPInstance) : RCSPPNode I → RCSPPNode I → ℝ
  | .leg l₁, .leg l₂ => legTourChange l₁.1 l₂.1
  | _, _ => 0

/-- Shift-split indicator `split_{ij}` on an arc (`legSplitInd` between legs, `0` otherwise). -/
noncomputable def arcSplit (I : BDSPInstance) : RCSPPNode I → RCSPPNode I → ℝ
  | .leg l₁, .leg l₂ => legSplitInd I l₁.1 l₂.1
  | _, _ => 0

/-- Non-split remaining arc time `remain_{ij}` (`arcLength - arcRide` if `arcSplit = 0`, else 0). -/
noncomputable def arcRemain (I : BDSPInstance) : RCSPPNode I → RCSPPNode I → ℝ
  | .source, .leg l => I.startWork l.1.startPos
  | .leg l, .target => I.endWork l.1.endPos
  | .leg l₁, .leg l₂ => legRemain I l₁.1 l₂.1
  | _, _ => 0

/-- Eligible rest-break duration `rest_{ij}` on an arc (`legRest` between legs, `0` otherwise). -/
noncomputable def arcRest (I : BDSPInstance) : RCSPPNode I → RCSPPNode I → ℝ
  | .leg l₁, .leg l₂ => legRest I l₁.1 l₂.1
  | _, _ => 0

/-- Pricing-network arc cost `2 * remain + length + 3 * ride + 30 * change + 180 * split`. -/
noncomputable def arcCost (I : BDSPInstance) (u v : RCSPPNode I) : ℝ :=
  2 * arcRemain I u v + arcLength I u v + 3 * arcRide I u v +
    30 * arcChange I u v + 180 * arcSplit I u v

theorem arcCost_def (I : BDSPInstance) (u v : RCSPPNode I) :
    arcCost I u v =
      2 * arcRemain I u v + arcLength I u v + 3 * arcRide I u v +
        30 * arcChange I u v + 180 * arcSplit I u v := rfl

@[simp] theorem arcLength_source_leg (I : BDSPInstance) (l : I.legs) :
    arcLength I .source (.leg l) = I.startWork l.1.startPos := rfl
@[simp] theorem arcLength_leg_target (I : BDSPInstance) (l : I.legs) :
    arcLength I (.leg l) .target = I.endWork l.1.endPos := rfl
@[simp] theorem arcLength_leg_leg (I : BDSPInstance) (l₁ l₂ : I.legs) :
    arcLength I (.leg l₁) (.leg l₂) = legGap l₁.1 l₂.1 := rfl
@[simp] theorem arcRide_source_leg (I : BDSPInstance) (l : I.legs) :
    arcRide I .source (.leg l) = 0 := rfl
@[simp] theorem arcRide_leg_target (I : BDSPInstance) (l : I.legs) :
    arcRide I (.leg l) .target = 0 := rfl
@[simp] theorem arcRide_leg_leg (I : BDSPInstance) (l₁ l₂ : I.legs) :
    arcRide I (.leg l₁) (.leg l₂) = legPassiveRide I l₁.1 l₂.1 := rfl
@[simp] theorem arcChange_source_leg (I : BDSPInstance) (l : I.legs) :
    arcChange I .source (.leg l) = 0 := rfl
@[simp] theorem arcChange_leg_target (I : BDSPInstance) (l : I.legs) :
    arcChange I (.leg l) .target = 0 := rfl
@[simp] theorem arcChange_leg_leg (I : BDSPInstance) (l₁ l₂ : I.legs) :
    arcChange I (.leg l₁) (.leg l₂) = legTourChange l₁.1 l₂.1 := rfl
@[simp] theorem arcSplit_source_leg (I : BDSPInstance) (l : I.legs) :
    arcSplit I .source (.leg l) = 0 := rfl
@[simp] theorem arcSplit_leg_target (I : BDSPInstance) (l : I.legs) :
    arcSplit I (.leg l) .target = 0 := rfl
@[simp] theorem arcSplit_leg_leg (I : BDSPInstance) (l₁ l₂ : I.legs) :
    arcSplit I (.leg l₁) (.leg l₂) = legSplitInd I l₁.1 l₂.1 := rfl
@[simp] theorem arcRemain_source_leg (I : BDSPInstance) (l : I.legs) :
    arcRemain I .source (.leg l) = I.startWork l.1.startPos := rfl
@[simp] theorem arcRemain_leg_target (I : BDSPInstance) (l : I.legs) :
    arcRemain I (.leg l) .target = I.endWork l.1.endPos := rfl
@[simp] theorem arcRemain_leg_leg (I : BDSPInstance) (l₁ l₂ : I.legs) :
    arcRemain I (.leg l₁) (.leg l₂) = legRemain I l₁.1 l₂.1 := rfl
@[simp] theorem arcRest_source_leg (I : BDSPInstance) (l : I.legs) :
    arcRest I .source (.leg l) = 0 := rfl
@[simp] theorem arcRest_leg_target (I : BDSPInstance) (l : I.legs) :
    arcRest I (.leg l) .target = 0 := rfl
@[simp] theorem arcRest_leg_leg (I : BDSPInstance) (l₁ l₂ : I.legs) :
    arcRest I (.leg l₁) (.leg l₂) = legRest I l₁.1 l₂.1 := rfl

theorem arcRemain_eq_ite_arcSplit (I : BDSPInstance) (u v : RCSPPNode I) :
    arcRemain I u v =
      by classical exact if arcSplit I u v = 0 then arcLength I u v - arcRide I u v else 0 := by
  classical
  match u, v with
  | .leg l₁, .leg l₂ =>
      change legRemain I l₁.1 l₂.1 =
        if legSplitInd I l₁.1 l₂.1 = 0 then legGap l₁.1 l₂.1 - legPassiveRide I l₁.1 l₂.1 else 0
      rw [legRemain_def, legSplitInd_def]
      by_cases hs : IsLegSplit I l₁.1 l₂.1
      · rw [ite_eq_left hs, ite_eq_left hs]; norm_num
      · rw [ite_eq_right hs, ite_eq_right hs]; simp
  | .source, .source | .source, .leg _ | .source, .target | .leg _, .source | .leg _, .target
  | .target, .source | .target, .leg _ | .target, .target =>
      simp [arcRemain, arcSplit, arcLength, arcRide]

@[simp] theorem arcCost_source_leg (I : BDSPInstance) (l : I.legs) :
    arcCost I .source (.leg l) = 3 * I.startWork l.1.startPos := by
  simp only [arcCost, arcRemain_source_leg, arcLength, arcRide, arcChange, arcSplit]; ring

@[simp] theorem arcCost_leg_target (I : BDSPInstance) (l : I.legs) :
    arcCost I (.leg l) .target = 3 * I.endWork l.1.endPos := by
  simp only [arcCost, arcRemain_leg_target, arcLength, arcRide, arcChange, arcSplit]; ring

theorem arcCost_leg_leg (I : BDSPInstance) (l₁ l₂ : I.legs) :
    arcCost I (.leg l₁) (.leg l₂) =
      2 * legRemain I l₁.1 l₂.1 + legGap l₁.1 l₂.1 + 3 * legPassiveRide I l₁.1 l₂.1 +
        30 * legTourChange l₁.1 l₂.1 + 180 * legSplitInd I l₁.1 l₂.1 := rfl

end Papers.arxiv_2505_02485
