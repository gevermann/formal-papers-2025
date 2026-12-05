module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Casassus, Margarita Castro,
   Gustavo Angulo, "A Decision Diagram Approach for the Parallel Machine Scheduling Problem with
   Chance Constraints", arXiv:2504.20889v1, https://arxiv.org/abs/2504.20889v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.DecisionDiagram.CapacitatedFlow
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Class Scheduling Capacitated Decision Diagrams and Chance-Constrained Benders Cuts

Formalization of the two-class assignment/non-assignment capacitated decision diagram carrier
(`SchedulingCapDD` with `assignArcs` `\mathcal{A}_1` and `nonAssignArcs` `\mathcal{A}_0`),
primal/dual network flow models (`IsSchedulingUnitFlow`, `IsSchedulingDualFlow`,
`schedulingDualObj`), and chance-constrained Big-`M` threshold Benders optimality cuts
(`basicDDBendersCutLHS`, `strategy1DDBendersCutLHS`, `strategy2DDBendersCutLHS`) for the
Chance-Constrained Parallel Machine Scheduling Problem (CC-PMSP), derived via an explicit
canonical bridge (`litCapVec`, `litDualMult`, `toLozanoSmithDD`, `lsPartition`) to Lozano and
Smith's single-class `Optimization.DecisionDiagram.CapacitatedDD` in
`PaperLib.Optimization.DecisionDiagram.CapacitatedFlow`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Two-class carrier & Lozano–Smith bridge**: `SchedulingCapDD`, `IsSchedulingCapLayeredDD`,
  `SchedulingCapDD.disjoint_assign_nonAssign`,
  `SchedulingCapDD.notMem_nonAssignArcs_of_mem_assignArcs`,
  `SchedulingCapDD.notMem_assignArcs_of_mem_nonAssignArcs`, `litCapVec`, `litCapVec_true`,
  `litCapVec_false`, `litCapVec_nonneg_of_isUnitIntervalVec`, `isUnitIntervalVec_litCapVec_iff`,
  `isBinaryVec_litCapVec_iff`, `SchedulingCapDD.toLozanoSmithDD`.
- **Compatibility, primal flow & dual weak duality**: `SchedulingCapDD.IsCapCompatiblePath`,
  `isCapCompatiblePath_toLozanoSmithDD_iff`, `IsSchedulingUnitFlow`,
  `isUnitDDNetworkFlow_toLozanoSmithDD_iff`,
  `isSchedulingUnitFlow_pathUnitFlow_of_isUnitIntervalVec`, `isSchedulingUnitFlow_pathUnitFlow`,
  `IsSchedulingDualFlow`, `IsSchedulingDualFlow.sub_const`, `schedulingDualObj`, `litDualMult`,
  `isDualDDNetworkFlow_toLozanoSmithDD`, `dualDDNetworkFlowObj_toLozanoSmithDD`,
  `schedulingDualObj_le_ddFlowCost`, `schedulingDualObj_le_pathCost_of_isUnitIntervalVec`,
  `schedulingDualObj_le_pathCost`.
- **Partitions & Big-`M` Benders cut hierarchy**: `IsAssignNonAssignPartition`,
  `SchedulingCapDD.outLayerAssignArcs`, `card_filter_nonAssignArcs_le_one_of_arcIn_eq_terminal`,
  `isAssignNonAssignPartition_outLayerAssignArcs`, `lsPartition`,
  `isPathDisjointArcPartition_lsPartition`, `basicDDBendersCutLHS`, `strategy1DDBendersCutLHS`,
  `strategy2DDBendersCutLHS`, `basicDDBendersCutLHS_eq_basicEpigraphCutLHS`,
  `strategy1DDBendersCutLHS_eq_strategy1EpigraphCutLHS`,
  `strategy2DDBendersCutLHS_eq_strategy2EpigraphCutLHS`,
  `basicDDBendersCutLHS_le_strategy1DDBendersCutLHS`,
  `strategy1DDBendersCutLHS_le_strategy2DDBendersCutLHS`, `ddBendersCut_dominance`,
  `strategy2DDBendersCutLHS_le`, `strategy1DDBendersCutLHS_le`, `basicDDBendersCutLHS_le`,
  `ddBendersCut_dominance_and_validity`.

## Source correspondence

Corresponds to `arXiv:2504.20889v1`:
- `sections-body.tex` §5.
- `sections-appendix.tex` App. F.1 and App. F.2
  (`\label{Asub:NetworkFlowCuts}`, primal `\label{FlujoEnRedes}`–`\label{NonAsignationConstr}`,
  dual `\label{FlujoEnRedesDual}`, basic cut `\label{FlujoRedes:Corte}`, Strategy 1
  `\label{FlujoRedes:CorteEstrategia1}`, Strategy 2 `\label{FlujoRedes:CorteEstrategia2}`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2504_20889/NetworkFlowCuts.lean`
regarding `\label{FlujoEnRedesDual}` omitting reduced-cost bounds on uncapacitated arcs outside
`\mathcal{A}_1 \cup \mathcal{A}_0`. `IsSchedulingDualFlow` includes `uncap_dual` to match the
exact LP dual of `\label{FlujoEnRedes}`.
-/

public section

namespace Papers.arxiv_2504_20889

open Optimization (IsBinary IsBinaryVec isBinaryVec_iff IsUnitIntervalVec isUnitIntervalVec_iff)
open Optimization.DecisionDiagram (ArcLayeredDD IsLayeredDD CapacitatedDD pathCost ddFlowCost
  pathUnitFlow IsUnitDDNetworkFlow IsDualDDNetworkFlow dualDDNetworkFlowObj
  IsPathDisjointArcPartition minArcDualCoeff liftedArcDualCoeff basicEpigraphCutLHS
  strategy1EpigraphCutLHS strategy2EpigraphCutLHS)

private lemma mem_cfilter {α : Type*} {p : α → Prop} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p (Classical.decPred _) s ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter α p (Classical.decPred _) s x

private lemma cfilter_subset {α : Type*} (p : α → Prop) (s : Finset α) :
    @Finset.filter α p (Classical.decPred _) s ⊆ s :=
  @Finset.filter_subset α p (Classical.decPred _) s

/-! ### 1. Two-Class Scheduling Capacitated DD and Lozano–Smith Canonical Bridge -/

section CarrierAndBridge
variable {N A V I : Type*} {k : ℕ}

/-- Two-class capacitated layered decision diagram carrier with assignment-capacitated arcs
`assignArcs` (`\mathcal{A}_1`, active when `x_q = 1` for all `q ∈ reqSet a`) and
non-assignment-capacitated arcs `nonAssignArcs` (`\mathcal{A}_0`, active when `x_q = 0` for all
`q ∈ reqSet a`). -/
@[ext]
structure SchedulingCapDD (N A V I : Type*) (k : ℕ) extends ArcLayeredDD N A V k where
  /-- Finite set of assignment-capacitated arcs (`\mathcal{A}_1`). -/
  assignArcs : Finset A
  /-- Finite set of non-assignment-capacitated arcs (`\mathcal{A}_0`). -/
  nonAssignArcs : Finset A
  /-- Finite subset of first-stage job indices (`\mathcal{U}_a`) controlling arc `a`. -/
  reqSet : A → Finset I

/-- Well-formedness axioms for a two-class `SchedulingCapDD`: `C.toArcLayeredDD` is a layered DD
and `C.assignArcs` is disjoint from `C.nonAssignArcs`. -/
class IsSchedulingCapLayeredDD {N A V I : Type*} {k : ℕ}
    (C : SchedulingCapDD N A V I k) : Prop extends IsLayeredDD C.toArcLayeredDD where
  /-- Assignment-capacitated arcs and non-assignment-capacitated arcs are disjoint. -/
  disjoint_assign_nonAssign : Disjoint C.assignArcs C.nonAssignArcs

namespace SchedulingCapDD

/-- Disjointness of `C.assignArcs` and `C.nonAssignArcs` from `[IsSchedulingCapLayeredDD C]`. -/
theorem disjoint_assign_nonAssign (C : SchedulingCapDD N A V I k) [IsSchedulingCapLayeredDD C] :
    Disjoint C.assignArcs C.nonAssignArcs :=
  IsSchedulingCapLayeredDD.disjoint_assign_nonAssign

/-- Any arc in `C.assignArcs` lies outside `C.nonAssignArcs`. -/
theorem notMem_nonAssignArcs_of_mem_assignArcs {C : SchedulingCapDD N A V I k}
    [IsSchedulingCapLayeredDD C] {a : A} (ha : a ∈ C.assignArcs) : a ∉ C.nonAssignArcs :=
  Finset.disjoint_left.mp C.disjoint_assign_nonAssign ha

/-- Any arc in `C.nonAssignArcs` lies outside `C.assignArcs`. -/
theorem notMem_assignArcs_of_mem_nonAssignArcs {C : SchedulingCapDD N A V I k}
    [IsSchedulingCapLayeredDD C] {a : A} (ha : a ∈ C.nonAssignArcs) : a ∉ C.assignArcs :=
  Finset.disjoint_right.mp C.disjoint_assign_nonAssign ha

end SchedulingCapDD

/-- First-stage literal capacity vector encoding `x q` on `(true, q)` and `1 - x q` on
`(false, q)`. -/
def litCapVec {I : Type*} (x : I → ℝ) : Bool × I → ℝ
  | (true, q) => x q
  | (false, q) => 1 - x q

/-- Definitional formula for `litCapVec`. -/
lemma litCapVec_def {I : Type*} (x : I → ℝ) :
    litCapVec x = fun p ↦ match p with | (true, q) => x q | (false, q) => 1 - x q := by
  rfl

/-- Evaluation of `litCapVec x` on positive literal `(true, q)`. -/
@[simp, grind =]
theorem litCapVec_true {I : Type*} (x : I → ℝ) (q : I) : litCapVec x (true, q) = x q := by rfl

/-- Evaluation of `litCapVec x` on negative literal `(false, q)`. -/
@[simp, grind =]
theorem litCapVec_false {I : Type*} (x : I → ℝ) (q : I) :
    litCapVec x (false, q) = 1 - x q := by rfl

/-- Every coordinate of `litCapVec x` is nonnegative when `x ∈ [0, 1]^I`. -/
theorem litCapVec_nonneg_of_isUnitIntervalVec {I : Type*} {x : I → ℝ}
    (hx : IsUnitIntervalVec x) : ∀ p : Bool × I, 0 ≤ litCapVec x p
  | (true, q) => (isUnitIntervalVec_iff.mp hx q).1
  | (false, q) => sub_nonneg.mpr (isUnitIntervalVec_iff.mp hx q).2

/-- `litCapVec x ∈ [0, 1]^{Bool × I}` if and only if `x ∈ [0, 1]^I`. -/
theorem isUnitIntervalVec_litCapVec_iff {I : Type*} {x : I → ℝ} :
    IsUnitIntervalVec (litCapVec x) ↔ IsUnitIntervalVec x := by
  rw [isUnitIntervalVec_iff, isUnitIntervalVec_iff]
  refine ⟨fun h q ↦ h (true, q), fun h ⟨b, q⟩ ↦ ?_⟩
  cases b
  · exact ⟨sub_nonneg.mpr (h q).2, sub_le_self 1 (h q).1⟩
  · exact h q

/-- `litCapVec x ∈ {0, 1}^{Bool × I}` if and only if `x ∈ {0, 1}^I`. -/
theorem isBinaryVec_litCapVec_iff {I : Type*} {x : I → ℝ} :
    IsBinaryVec (litCapVec x) ↔ IsBinaryVec x := by
  rw [isBinaryVec_iff, isBinaryVec_iff]
  refine ⟨fun h q ↦ h (true, q), fun h ⟨b, q⟩ ↦ ?_⟩
  cases b
  · exact (h q).one_sub
  · exact h q

/-- Canonical bridge embedding a two-class `SchedulingCapDD` into Lozano and Smith's single-class
`Optimization.DecisionDiagram.CapacitatedDD` over literal indices `Bool × I`. -/
@[expose] noncomputable def SchedulingCapDD.toLozanoSmithDD {N A V I : Type*} {k : ℕ}
    (C : SchedulingCapDD N A V I k) :
    CapacitatedDD N A V (Bool × I) k where
  toArcLayeredDD := C.toArcLayeredDD
  capArcs :=
    @Max.max (Finset A) (@Finset.instMax A (Classical.decEq A)) C.assignArcs C.nonAssignArcs
  reqSet a :=
    @ite (Finset (Bool × I)) (a ∈ C.assignArcs) (Classical.propDecidable _)
      ((C.reqSet a).map (Function.Embedding.sectR true I))
      (@ite (Finset (Bool × I)) (a ∈ C.nonAssignArcs) (Classical.propDecidable _)
        ((C.reqSet a).map (Function.Embedding.sectR false I)) ∅)

/-- The underlying `ArcLayeredDD` of `C.toLozanoSmithDD` is `C.toArcLayeredDD`. -/
@[simp]
theorem toLozanoSmithDD_toArcLayeredDD (C : SchedulingCapDD N A V I k) :
    C.toLozanoSmithDD.toArcLayeredDD = C.toArcLayeredDD := by rfl

/-- `C.toLozanoSmithDD.toArcLayeredDD` inherits `IsLayeredDD` from
`[IsSchedulingCapLayeredDD C]`. -/
instance instIsLayeredDDToLozanoSmithDD {N A V I : Type*} {k : ℕ}
    (C : SchedulingCapDD N A V I k) [IsSchedulingCapLayeredDD C] :
    IsLayeredDD C.toLozanoSmithDD.toArcLayeredDD :=
  IsSchedulingCapLayeredDD.toIsLayeredDD

/-- Membership in `C.toLozanoSmithDD.capArcs` is membership in `C.assignArcs ∪ C.nonAssignArcs`. -/
@[simp, grind =]
theorem mem_toLozanoSmithDD_capArcs_iff (C : SchedulingCapDD N A V I k) {a : A} :
    a ∈ C.toLozanoSmithDD.capArcs ↔ a ∈ C.assignArcs ∨ a ∈ C.nonAssignArcs :=
  @Finset.mem_union A (Classical.decEq A) C.assignArcs C.nonAssignArcs a

/-- On an assignment arc `a ∈ C.assignArcs`, `C.toLozanoSmithDD.reqSet a` embeds `C.reqSet a` via
`q ↦ (true, q)`. -/
theorem toLozanoSmithDD_reqSet_of_mem_assignArcs (C : SchedulingCapDD N A V I k) {a : A}
    (ha : a ∈ C.assignArcs) :
    C.toLozanoSmithDD.reqSet a = (C.reqSet a).map (Function.Embedding.sectR true I) :=
  (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd ha h

private lemma toLozanoSmithDD_reqSet_of_notMem_assign_mem_nonAssign
    (C : SchedulingCapDD N A V I k) {a : A} (ha1 : a ∉ C.assignArcs)
    (ha0 : a ∈ C.nonAssignArcs) :
    C.toLozanoSmithDD.reqSet a = (C.reqSet a).map (Function.Embedding.sectR false I) := by
  change @ite (Finset (Bool × I)) (a ∈ C.assignArcs) (Classical.propDecidable _) _ _ = _
  rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h ha1,
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd ha0 h]

/-- On a non-assignment arc `a ∈ C.nonAssignArcs`, `C.toLozanoSmithDD.reqSet a` embeds
`C.reqSet a` via `q ↦ (false, q)`. -/
theorem toLozanoSmithDD_reqSet_of_mem_nonAssignArcs (C : SchedulingCapDD N A V I k)
    [IsSchedulingCapLayeredDD C] {a : A} (ha : a ∈ C.nonAssignArcs) :
    C.toLozanoSmithDD.reqSet a = (C.reqSet a).map (Function.Embedding.sectR false I) :=
  toLozanoSmithDD_reqSet_of_notMem_assign_mem_nonAssign C
    (C.notMem_assignArcs_of_mem_nonAssignArcs ha) ha

/-- Outside `C.assignArcs ∪ C.nonAssignArcs`, `C.toLozanoSmithDD.reqSet a = ∅`. -/
theorem toLozanoSmithDD_reqSet_of_notMem (C : SchedulingCapDD N A V I k) {a : A}
    (ha1 : a ∉ C.assignArcs) (ha0 : a ∉ C.nonAssignArcs) :
    C.toLozanoSmithDD.reqSet a = ∅ := by
  change @ite (Finset (Bool × I)) (a ∈ C.assignArcs) (Classical.propDecidable _) _ _ = _
  rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h ha1,
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h ha0]

/-- Characterization of positive literal `(true, q) ∈ C.toLozanoSmithDD.reqSet a`. -/
@[simp]
theorem mem_toLozanoSmithDD_reqSet_true_iff (C : SchedulingCapDD N A V I k) {a : A} {q : I} :
    (true, q) ∈ C.toLozanoSmithDD.reqSet a ↔ a ∈ C.assignArcs ∧ q ∈ C.reqSet a := by
  classical
  by_cases ha1 : a ∈ C.assignArcs
  · rw [toLozanoSmithDD_reqSet_of_mem_assignArcs C ha1, Finset.mem_map]
    simp [ha1]
  · by_cases ha0 : a ∈ C.nonAssignArcs
    · rw [toLozanoSmithDD_reqSet_of_notMem_assign_mem_nonAssign C ha1 ha0, Finset.mem_map]
      simp [ha1]
    · rw [toLozanoSmithDD_reqSet_of_notMem C ha1 ha0]
      simp [ha1]

/-- Characterization of negative literal `(false, q) ∈ C.toLozanoSmithDD.reqSet a`. -/
@[simp]
theorem mem_toLozanoSmithDD_reqSet_false_iff (C : SchedulingCapDD N A V I k)
    [IsSchedulingCapLayeredDD C] {a : A} {q : I} :
    (false, q) ∈ C.toLozanoSmithDD.reqSet a ↔ a ∈ C.nonAssignArcs ∧ q ∈ C.reqSet a := by
  classical
  by_cases ha0 : a ∈ C.nonAssignArcs
  · rw [toLozanoSmithDD_reqSet_of_mem_nonAssignArcs C ha0, Finset.mem_map]
    simp [ha0]
  · by_cases ha1 : a ∈ C.assignArcs
    · rw [toLozanoSmithDD_reqSet_of_mem_assignArcs C ha1, Finset.mem_map]
      simp [ha0]
    · rw [toLozanoSmithDD_reqSet_of_notMem C ha1 ha0]
      simp [ha0]

end CarrierAndBridge

/-! ### 2. Compatibility, Primal Unit Flow, and Dual Network Flow Weak Duality -/

section CompatibilityPrimalAndDual
variable {N A V I : Type*} {k : ℕ}

namespace SchedulingCapDD

/-- Compatibility of an arc path `p` in `C` with a master vector `x : I → ℝ`: `p` is a
root-to-terminal path, assignment arcs `a ∈ C.assignArcs` require `x q = 1`, and non-assignment
arcs `a ∈ C.nonAssignArcs` require `x q = 0` for all `q ∈ C.reqSet a`. -/
def IsCapCompatiblePath (C : SchedulingCapDD N A V I k) (x : I → ℝ) (p : List A) : Prop :=
  C.toArcLayeredDD.IsRootTerminalPath p ∧
    (∀ a ∈ p, a ∈ C.assignArcs → ∀ q ∈ C.reqSet a, x q = 1) ∧
    (∀ a ∈ p, a ∈ C.nonAssignArcs → ∀ q ∈ C.reqSet a, x q = 0)

/-- Definitional formula for `SchedulingCapDD.IsCapCompatiblePath`. -/
lemma isCapCompatiblePath_def (C : SchedulingCapDD N A V I k) (x : I → ℝ) (p : List A) :
    C.IsCapCompatiblePath x p = (C.toArcLayeredDD.IsRootTerminalPath p ∧
      (∀ a ∈ p, a ∈ C.assignArcs → ∀ q ∈ C.reqSet a, x q = 1) ∧
      (∀ a ∈ p, a ∈ C.nonAssignArcs → ∀ q ∈ C.reqSet a, x q = 0)) := by rfl

/-- Unfolding characterization of `SchedulingCapDD.IsCapCompatiblePath`. -/
@[simp, grind =]
theorem isCapCompatiblePath_iff (C : SchedulingCapDD N A V I k) {x : I → ℝ} {p : List A} :
    C.IsCapCompatiblePath x p ↔ C.toArcLayeredDD.IsRootTerminalPath p ∧
      (∀ a ∈ p, a ∈ C.assignArcs → ∀ q ∈ C.reqSet a, x q = 1) ∧
      (∀ a ∈ p, a ∈ C.nonAssignArcs → ∀ q ∈ C.reqSet a, x q = 0) := by rfl

/-- Every `x`-compatible path is a root-to-terminal path in `C.toArcLayeredDD`. -/
theorem IsCapCompatiblePath.isRootTerminalPath {C : SchedulingCapDD N A V I k} {x : I → ℝ}
    {p : List A} (hp : C.IsCapCompatiblePath x p) : C.toArcLayeredDD.IsRootTerminalPath p :=
  hp.1

/-- Assignment-arc requirement equation along an `x`-compatible path. -/
theorem IsCapCompatiblePath.eq_one_of_mem_assignArcs {C : SchedulingCapDD N A V I k}
    {x : I → ℝ} {p : List A} (hp : C.IsCapCompatiblePath x p) {a : A} (hap : a ∈ p)
    (ha : a ∈ C.assignArcs) {q : I} (hq : q ∈ C.reqSet a) : x q = 1 :=
  hp.2.1 a hap ha q hq

/-- Non-assignment-arc requirement equation along an `x`-compatible path. -/
theorem IsCapCompatiblePath.eq_zero_of_mem_nonAssignArcs {C : SchedulingCapDD N A V I k}
    {x : I → ℝ} {p : List A} (hp : C.IsCapCompatiblePath x p) {a : A} (hap : a ∈ p)
    (ha : a ∈ C.nonAssignArcs) {q : I} (hq : q ∈ C.reqSet a) : x q = 0 :=
  hp.2.2 a hap ha q hq

/-- Every `x`-compatible path in a layered `SchedulingCapDD` is duplicate-free. -/
theorem IsCapCompatiblePath.nodup {C : SchedulingCapDD N A V I k}
    [IsLayeredDD C.toArcLayeredDD] {x : I → ℝ} {p : List A} (hp : C.IsCapCompatiblePath x p) :
    p.Nodup :=
  C.toArcLayeredDD.nodup_of_isRootTerminalPath hp.isRootTerminalPath

/-- Along any `x`-compatible path `p`, `ddFlowCost c (pathUnitFlow p) = pathCost c p`. -/
theorem IsCapCompatiblePath.ddFlowCost_pathUnitFlow [Fintype A] {C : SchedulingCapDD N A V I k}
    [IsLayeredDD C.toArcLayeredDD] {x : I → ℝ} {p : List A} (hp : C.IsCapCompatiblePath x p)
    (c : A → ℝ) : ddFlowCost c (pathUnitFlow p) = pathCost c p :=
  Optimization.DecisionDiagram.ddFlowCost_pathUnitFlow_of_nodup c hp.nodup

end SchedulingCapDD

/-- Bridge characterization: `C.toLozanoSmithDD` compatibility at `litCapVec x` coincides with
`C.IsCapCompatiblePath x`. -/
theorem isCapCompatiblePath_toLozanoSmithDD_iff {C : SchedulingCapDD N A V I k}
    [IsSchedulingCapLayeredDD C] {x : I → ℝ} {p : List A} :
    C.toLozanoSmithDD.IsCapCompatiblePath (litCapVec x) p ↔ C.IsCapCompatiblePath x p := by
  rw [Optimization.DecisionDiagram.CapacitatedDD.isCapCompatiblePath_iff,
    SchedulingCapDD.isCapCompatiblePath_iff, toLozanoSmithDD_toArcLayeredDD]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun a hap ha1 q hq ↦ ?_, fun a hap ha0 q hq ↦ ?_⟩,
    fun ⟨h1, h0⟩ a hap ha ⟨b, q⟩ hq ↦ ?_⟩
  · simpa using h a hap ((mem_toLozanoSmithDD_capArcs_iff C).mpr (Or.inl ha1)) (true, q)
      ((mem_toLozanoSmithDD_reqSet_true_iff C).mpr ⟨ha1, hq⟩)
  · have := h a hap ((mem_toLozanoSmithDD_capArcs_iff C).mpr (Or.inr ha0)) (false, q)
      ((mem_toLozanoSmithDD_reqSet_false_iff C).mpr ⟨ha0, hq⟩)
    simp only [litCapVec_false] at this; linarith
  · cases b
    · obtain ⟨ha0, hq'⟩ := (mem_toLozanoSmithDD_reqSet_false_iff C).mp hq
      simp only [litCapVec_false, h0 a hap ha0 q hq', sub_zero]
    · obtain ⟨ha1, hq'⟩ := (mem_toLozanoSmithDD_reqSet_true_iff C).mp hq
      simp only [litCapVec_true, h1 a hap ha1 q hq']

/-- Primal unit `root`-to-`terminal` network flow feasibility on a two-class `SchedulingCapDD` at
first-stage vector `x : I → ℝ`, matching `\label{FlujoEnRedes}`–`\label{NonAsignationConstr}`. -/
structure IsSchedulingUnitFlow [Fintype A] (C : SchedulingCapDD N A V I k) (x : I → ℝ)
    (v : A → ℝ) : Prop where
  /-- Arc flow values are nonnegative. -/
  nonneg : ∀ a, 0 ≤ v a
  /-- Net outflow at `C.root` equals `1`. -/
  root_balance : (∑ a ∈ C.toArcLayeredDD.outArcs C.root, v a) -
    (∑ a ∈ C.toArcLayeredDD.inArcs C.root, v a) = 1
  /-- Net outflow at `C.terminal` equals `-1`. -/
  terminal_balance : (∑ a ∈ C.toArcLayeredDD.outArcs C.terminal, v a) -
    (∑ a ∈ C.toArcLayeredDD.inArcs C.terminal, v a) = -1
  /-- Flow conservation (`0` net outflow) holds at every intermediate node. -/
  mid_balance : ∀ n, n ≠ C.root → n ≠ C.terminal →
    (∑ a ∈ C.toArcLayeredDD.outArcs n, v a) - (∑ a ∈ C.toArcLayeredDD.inArcs n, v a) = 0
  /-- Assignment-capacitated arcs satisfy `v a ≤ x q` for every `q ∈ C.reqSet a`. -/
  assign_cap : ∀ a ∈ C.assignArcs, ∀ q ∈ C.reqSet a, v a ≤ x q
  /-- Non-assignment-capacitated arcs satisfy `v a ≤ 1 - x q` for every `q ∈ C.reqSet a`. -/
  nonAssign_cap : ∀ a ∈ C.nonAssignArcs, ∀ q ∈ C.reqSet a, v a ≤ 1 - x q

/-- Characterization of `IsSchedulingUnitFlow`. -/
@[simp, grind =]
theorem isSchedulingUnitFlow_iff [Fintype A] {C : SchedulingCapDD N A V I k} {x : I → ℝ}
    {v : A → ℝ} : IsSchedulingUnitFlow C x v ↔ (∀ a, 0 ≤ v a) ∧
      ((∑ a ∈ C.toArcLayeredDD.outArcs C.root, v a) -
        (∑ a ∈ C.toArcLayeredDD.inArcs C.root, v a) = 1) ∧
      ((∑ a ∈ C.toArcLayeredDD.outArcs C.terminal, v a) -
        (∑ a ∈ C.toArcLayeredDD.inArcs C.terminal, v a) = -1) ∧
      (∀ n, n ≠ C.root → n ≠ C.terminal → (∑ a ∈ C.toArcLayeredDD.outArcs n, v a) -
        (∑ a ∈ C.toArcLayeredDD.inArcs n, v a) = 0) ∧
      (∀ a ∈ C.assignArcs, ∀ q ∈ C.reqSet a, v a ≤ x q) ∧
      (∀ a ∈ C.nonAssignArcs, ∀ q ∈ C.reqSet a, v a ≤ 1 - x q) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Bridge characterization: primal unit flow feasibility on `C.toLozanoSmithDD` at `litCapVec x`
is equivalent to `IsSchedulingUnitFlow C x`. -/
theorem isUnitDDNetworkFlow_toLozanoSmithDD_iff [Fintype A] {C : SchedulingCapDD N A V I k}
    [IsSchedulingCapLayeredDD C] {x : I → ℝ} {v : A → ℝ} :
    IsUnitDDNetworkFlow C.toLozanoSmithDD (litCapVec x) v ↔ IsSchedulingUnitFlow C x v := by
  rw [Optimization.DecisionDiagram.isUnitDDNetworkFlow_iff, isSchedulingUnitFlow_iff,
    toLozanoSmithDD_toArcLayeredDD]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun a ha1 q hq ↦ ?_, fun a ha0 q hq ↦ ?_⟩,
      fun ⟨h1, h0⟩ a ha ⟨b, q⟩ hq ↦ ?_⟩
  · simpa using h a ((mem_toLozanoSmithDD_capArcs_iff C).mpr (Or.inl ha1)) (true, q)
      ((mem_toLozanoSmithDD_reqSet_true_iff C).mpr ⟨ha1, hq⟩)
  · simpa using h a ((mem_toLozanoSmithDD_capArcs_iff C).mpr (Or.inr ha0)) (false, q)
      ((mem_toLozanoSmithDD_reqSet_false_iff C).mpr ⟨ha0, hq⟩)
  · cases b
    · obtain ⟨ha0, hq'⟩ := (mem_toLozanoSmithDD_reqSet_false_iff C).mp hq
      exact h0 a ha0 q hq'
    · obtain ⟨ha1, hq'⟩ := (mem_toLozanoSmithDD_reqSet_true_iff C).mp hq
      exact h1 a ha1 q hq'

/-- **Path-to-Flow Equivalence** (`x ∈ [0, 1]^I`): every `x`-compatible path `p` induces a
feasible primal unit network flow `pathUnitFlow p` for `x`. -/
theorem isSchedulingUnitFlow_pathUnitFlow_of_isUnitIntervalVec [Fintype A]
    {C : SchedulingCapDD N A V I k} [IsSchedulingCapLayeredDD C] {x : I → ℝ}
    (hx : IsUnitIntervalVec x) {p : List A} (hp : C.IsCapCompatiblePath x p) :
    IsSchedulingUnitFlow C x (pathUnitFlow p) :=
  isUnitDDNetworkFlow_toLozanoSmithDD_iff.mp
    (Optimization.DecisionDiagram.isUnitDDNetworkFlow_pathUnitFlow_of_isUnitIntervalVec
      (isUnitIntervalVec_litCapVec_iff.mpr hx) (isCapCompatiblePath_toLozanoSmithDD_iff.mpr hp))

/-- **Path-to-Flow Equivalence** (`x ∈ {0, 1}^I`): for binary `x`, every `x`-compatible path `p`
induces a feasible binary unit network flow `pathUnitFlow p`. -/
theorem isSchedulingUnitFlow_pathUnitFlow [Fintype A] {C : SchedulingCapDD N A V I k}
    [IsSchedulingCapLayeredDD C] {x : I → ℝ} (hx : IsBinaryVec x) {p : List A}
    (hp : C.IsCapCompatiblePath x p) : IsSchedulingUnitFlow C x (pathUnitFlow p) :=
  isSchedulingUnitFlow_pathUnitFlow_of_isUnitIntervalVec hx.isUnitIntervalVec hp

/-- Dual feasibility of node potentials `π : N → ℝ` and nonpositive capacity multipliers
`α, β : A → I → ℝ` for the primal unit network flow LP on `C` with arc costs `c : A → ℝ`. -/
structure IsSchedulingDualFlow (C : SchedulingCapDD N A V I k) (c : A → ℝ) (π : N → ℝ)
    (α β : A → I → ℝ) : Prop where
  /-- Assignment-arc capacity dual multipliers are nonpositive. -/
  alpha_nonpos : ∀ a q, α a q ≤ 0
  /-- Non-assignment-arc capacity dual multipliers are nonpositive. -/
  beta_nonpos : ∀ a q, β a q ≤ 0
  /-- Reduced-cost inequality on assignment-capacitated arcs `a ∈ C.assignArcs`. -/
  assign_dual : ∀ a ∈ C.assignArcs,
    π (C.arcOut a) - π (C.arcIn a) + (∑ q ∈ C.reqSet a, α a q) ≤ c a
  /-- Reduced-cost inequality on non-assignment-capacitated arcs `a ∈ C.nonAssignArcs`. -/
  nonAssign_dual : ∀ a ∈ C.nonAssignArcs,
    π (C.arcOut a) - π (C.arcIn a) + (∑ q ∈ C.reqSet a, β a q) ≤ c a
  /-- Reduced-cost inequality on uncapacitated arcs outside `C.assignArcs ∪ C.nonAssignArcs`. -/
  uncap_dual : ∀ a, a ∉ C.assignArcs → a ∉ C.nonAssignArcs →
    π (C.arcOut a) - π (C.arcIn a) ≤ c a

/-- Characterization of `IsSchedulingDualFlow`. -/
@[simp, grind =]
theorem isSchedulingDualFlow_iff {C : SchedulingCapDD N A V I k} {c : A → ℝ} {π : N → ℝ}
    {α β : A → I → ℝ} : IsSchedulingDualFlow C c π α β ↔
      (∀ a q, α a q ≤ 0) ∧
      (∀ a q, β a q ≤ 0) ∧
      (∀ a ∈ C.assignArcs, π (C.arcOut a) - π (C.arcIn a) + (∑ q ∈ C.reqSet a, α a q) ≤ c a) ∧
      (∀ a ∈ C.nonAssignArcs,
        π (C.arcOut a) - π (C.arcIn a) + (∑ q ∈ C.reqSet a, β a q) ≤ c a) ∧
      (∀ a, a ∉ C.assignArcs → a ∉ C.nonAssignArcs → π (C.arcOut a) - π (C.arcIn a) ≤ c a) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Shifting node potentials uniformly by a scalar `μ` preserves `IsSchedulingDualFlow`. -/
theorem IsSchedulingDualFlow.sub_const {C : SchedulingCapDD N A V I k} {c : A → ℝ}
    {π : N → ℝ} {α β : A → I → ℝ} (hdual : IsSchedulingDualFlow C c π α β) (μ : ℝ) :
    IsSchedulingDualFlow C c (fun n ↦ π n - μ) α β where
  alpha_nonpos := hdual.alpha_nonpos
  beta_nonpos := hdual.beta_nonpos
  assign_dual a ha := by simpa [sub_sub_sub_cancel_right] using hdual.assign_dual a ha
  nonAssign_dual a ha := by simpa [sub_sub_sub_cancel_right] using hdual.nonAssign_dual a ha
  uncap_dual a h1 h0 := by simpa [sub_sub_sub_cancel_right] using hdual.uncap_dual a h1 h0

/-- Dual network flow LP objective on `C` at master vector `x : I → ℝ`. -/
def schedulingDualObj (C : SchedulingCapDD N A V I k) (x : I → ℝ) (π : N → ℝ)
    (α β : A → I → ℝ) : ℝ :=
  π C.root - π C.terminal +
    (∑ a ∈ C.assignArcs, ∑ q ∈ C.reqSet a, x q * α a q) +
    (∑ a ∈ C.nonAssignArcs, ∑ q ∈ C.reqSet a, (1 - x q) * β a q)

/-- Definitional formula for `schedulingDualObj`. -/
lemma schedulingDualObj_def (C : SchedulingCapDD N A V I k) (x : I → ℝ) (π : N → ℝ)
    (α β : A → I → ℝ) : schedulingDualObj C x π α β =
      π C.root - π C.terminal +
        (∑ a ∈ C.assignArcs, ∑ q ∈ C.reqSet a, x q * α a q) +
        (∑ a ∈ C.nonAssignArcs, ∑ q ∈ C.reqSet a, (1 - x q) * β a q) := by rfl

/-- Uniform scalar shifts of node potentials leave `schedulingDualObj` invariant. -/
@[simp]
theorem schedulingDualObj_sub_const (C : SchedulingCapDD N A V I k) (x : I → ℝ) (π : N → ℝ)
    (α β : A → I → ℝ) (μ : ℝ) :
    schedulingDualObj C x (fun n ↦ π n - μ) α β = schedulingDualObj C x π α β := by
  simp [schedulingDualObj_def]

/-- Combined literal dual multiplier family on `Bool × I` encoding `α` on `(true, q)` and `β` on
`(false, q)`. -/
def litDualMult {A I : Type*} (α β : A → I → ℝ) (a : A) : Bool × I → ℝ
  | (true, q) => α a q
  | (false, q) => β a q

/-- Definitional formula for `litDualMult`. -/
lemma litDualMult_def {A I : Type*} (α β : A → I → ℝ) (a : A) :
    litDualMult α β a = fun p ↦ match p with | (true, q) => α a q | (false, q) => β a q := by
  rfl

/-- Evaluation of `litDualMult α β` on positive literal `(true, q)`. -/
@[simp, grind =]
theorem litDualMult_true {A I : Type*} (α β : A → I → ℝ) (a : A) (q : I) :
    litDualMult α β a (true, q) = α a q := by rfl

/-- Evaluation of `litDualMult α β` on negative literal `(false, q)`. -/
@[simp, grind =]
theorem litDualMult_false {A I : Type*} (α β : A → I → ℝ) (a : A) (q : I) :
    litDualMult α β a (false, q) = β a q := by rfl

/-- Bridge characterization: dual feasibility on `C.toLozanoSmithDD` with multipliers
`litDualMult α β` is equivalent to `IsSchedulingDualFlow C c π α β`. -/
theorem isDualDDNetworkFlow_toLozanoSmithDD_iff {C : SchedulingCapDD N A V I k}
    [IsSchedulingCapLayeredDD C] {c : A → ℝ} {π : N → ℝ} {α β : A → I → ℝ} :
    IsDualDDNetworkFlow C.toLozanoSmithDD c π (litDualMult α β) ↔
      IsSchedulingDualFlow C c π α β := by
  rw [Optimization.DecisionDiagram.isDualDDNetworkFlow_iff, isSchedulingDualFlow_iff,
    toLozanoSmithDD_toArcLayeredDD]
  refine ⟨fun ⟨hnonpos, hcap, huncap⟩ ↦ ⟨fun a q ↦ hnonpos a (true, q),
      fun a q ↦ hnonpos a (false, q), fun a ha1 ↦ ?_, fun a ha0 ↦ ?_, fun a h1 h0 ↦ ?_⟩,
    fun ⟨ha, hb, h1, h0, hunc⟩ ↦ ⟨fun a ⟨b, q⟩ ↦ by cases b <;> [exact hb a q; exact ha a q],
      fun a ha ↦ ?_, fun a ha ↦ ?_⟩⟩
  · have h := hcap a ((mem_toLozanoSmithDD_capArcs_iff C).mpr (Or.inl ha1))
    rwa [toLozanoSmithDD_reqSet_of_mem_assignArcs C ha1, Finset.sum_map] at h
  · have h := hcap a ((mem_toLozanoSmithDD_capArcs_iff C).mpr (Or.inr ha0))
    rwa [toLozanoSmithDD_reqSet_of_mem_nonAssignArcs C ha0, Finset.sum_map] at h
  · exact huncap a (fun h ↦ ((mem_toLozanoSmithDD_capArcs_iff C).mp h).elim h1 h0)
  · rcases (mem_toLozanoSmithDD_capArcs_iff C).mp ha with ha1 | ha0
    · rw [toLozanoSmithDD_reqSet_of_mem_assignArcs C ha1, Finset.sum_map]; exact h1 a ha1
    · rw [toLozanoSmithDD_reqSet_of_mem_nonAssignArcs C ha0, Finset.sum_map]; exact h0 a ha0
  · exact hunc a (fun h ↦ ha ((mem_toLozanoSmithDD_capArcs_iff C).mpr (Or.inl h)))
      (fun h ↦ ha ((mem_toLozanoSmithDD_capArcs_iff C).mpr (Or.inr h)))

/-- Dual feasibility bridge from `IsSchedulingDualFlow` to `C.toLozanoSmithDD`. -/
theorem isDualDDNetworkFlow_toLozanoSmithDD {C : SchedulingCapDD N A V I k}
    [IsSchedulingCapLayeredDD C] {c : A → ℝ} {π : N → ℝ} {α β : A → I → ℝ}
    (hdual : IsSchedulingDualFlow C c π α β) :
    IsDualDDNetworkFlow C.toLozanoSmithDD c π (litDualMult α β) :=
  isDualDDNetworkFlow_toLozanoSmithDD_iff.mpr hdual

/-- Bridge identity equating Lozano–Smith's dual objective on `C.toLozanoSmithDD` at
`(litCapVec x, litDualMult α β)` with `schedulingDualObj C x π α β`. -/
theorem dualDDNetworkFlowObj_toLozanoSmithDD {C : SchedulingCapDD N A V I k}
    [IsSchedulingCapLayeredDD C] (x : I → ℝ) (π : N → ℝ) (α β : A → I → ℝ) :
    dualDDNetworkFlowObj C.toLozanoSmithDD (litCapVec x) π (litDualMult α β) =
      schedulingDualObj C x π α β := by
  classical
  rw [Optimization.DecisionDiagram.dualDDNetworkFlowObj_def, schedulingDualObj_def]
  have hcap : C.toLozanoSmithDD.capArcs = C.assignArcs ∪ C.nonAssignArcs := by
    ext a; simp [mem_toLozanoSmithDD_capArcs_iff]
  have hsum1 : ∑ a ∈ C.assignArcs,
      ∑ p ∈ C.toLozanoSmithDD.reqSet a, litCapVec x p * litDualMult α β a p =
      ∑ a ∈ C.assignArcs, ∑ q ∈ C.reqSet a, x q * α a q :=
    Finset.sum_congr rfl fun a ha ↦ by
      rw [toLozanoSmithDD_reqSet_of_mem_assignArcs C ha, Finset.sum_map]; rfl
  have hsum0 : ∑ a ∈ C.nonAssignArcs,
      ∑ p ∈ C.toLozanoSmithDD.reqSet a, litCapVec x p * litDualMult α β a p =
      ∑ a ∈ C.nonAssignArcs, ∑ q ∈ C.reqSet a, (1 - x q) * β a q :=
    Finset.sum_congr rfl fun a ha ↦ by
      rw [toLozanoSmithDD_reqSet_of_mem_nonAssignArcs C ha, Finset.sum_map]; rfl
  rw [hcap, Finset.sum_union C.disjoint_assign_nonAssign, hsum1, hsum0]
  change (π C.root - π C.terminal) + (_ + _) = (π C.root - π C.terminal) + _ + _
  ring

/-- **Weak Duality for Two-Class Scheduling DD Flows**:
`schedulingDualObj C x π α β ≤ ddFlowCost c v` for any feasible primal unit flow `v` and dual
feasible `(π, α, β)`. -/
theorem schedulingDualObj_le_ddFlowCost [Fintype A] {C : SchedulingCapDD N A V I k}
    [IsSchedulingCapLayeredDD C] {x : I → ℝ} {v c : A → ℝ} {π : N → ℝ} {α β : A → I → ℝ}
    (hv : IsSchedulingUnitFlow C x v) (hdual : IsSchedulingDualFlow C c π α β) :
    schedulingDualObj C x π α β ≤ ddFlowCost c v := by
  rw [← dualDDNetworkFlowObj_toLozanoSmithDD]
  exact Optimization.DecisionDiagram.dualDDNetworkFlowObj_le_ddFlowCost
    (isUnitDDNetworkFlow_toLozanoSmithDD_iff.mpr hv) (isDualDDNetworkFlow_toLozanoSmithDD hdual)

/-- **Compatible-Path Weak Duality** (`x ∈ [0, 1]^I`): `schedulingDualObj C x π α β ≤ pathCost c p`
along every `x`-compatible path `p`. -/
theorem schedulingDualObj_le_pathCost_of_isUnitIntervalVec {C : SchedulingCapDD N A V I k}
    [IsSchedulingCapLayeredDD C] {x : I → ℝ} (hx : IsUnitIntervalVec x) {p : List A}
    (hp : C.IsCapCompatiblePath x p) {c : A → ℝ} {π : N → ℝ} {α β : A → I → ℝ}
    (hdual : IsSchedulingDualFlow C c π α β) :
    schedulingDualObj C x π α β ≤ pathCost c p := by
  rw [← dualDDNetworkFlowObj_toLozanoSmithDD]
  exact Optimization.DecisionDiagram.dualDDNetworkFlowObj_le_pathCost_of_isUnitIntervalVec
    (isUnitIntervalVec_litCapVec_iff.mpr hx) (isCapCompatiblePath_toLozanoSmithDD_iff.mpr hp)
    (isDualDDNetworkFlow_toLozanoSmithDD hdual)

/-- **Compatible-Path Weak Duality** (`x ∈ {0, 1}^I`): `schedulingDualObj C x π α β ≤ pathCost c p`
along every `x`-compatible path `p`. -/
theorem schedulingDualObj_le_pathCost {C : SchedulingCapDD N A V I k}
    [IsSchedulingCapLayeredDD C] {x : I → ℝ} (hx : IsBinaryVec x) {p : List A}
    (hp : C.IsCapCompatiblePath x p) {c : A → ℝ} {π : N → ℝ} {α β : A → I → ℝ}
    (hdual : IsSchedulingDualFlow C c π α β) :
    schedulingDualObj C x π α β ≤ pathCost c p :=
  schedulingDualObj_le_pathCost_of_isUnitIntervalVec hx.isUnitIntervalVec hp hdual

end CompatibilityPrimalAndDual

/-! ### 3. Partitions and Chance-Constrained Big-`M` Threshold Benders Cuts -/

section ChanceConstrainedBendersCuts
variable {N A V I D_idx : Type*} {k : ℕ}

/-- Path-at-most-one partition `Γ : D_idx → Finset A` of `C.assignArcs` together with the
path-at-most-one property on `C.nonAssignArcs`. -/
structure IsAssignNonAssignPartition (C : SchedulingCapDD N A V I k)
    (Γ : D_idx → Finset A) : Prop where
  /-- Every block `Γ d` is a subset of `C.assignArcs`. -/
  subset_assign : ∀ d, Γ d ⊆ C.assignArcs
  /-- Distinct blocks `Γ d₁` and `Γ d₂` are disjoint. -/
  pairwise_disjoint : ∀ d₁ d₂, d₁ ≠ d₂ → Disjoint (Γ d₁) (Γ d₂)
  /-- Every assignment arc `a ∈ C.assignArcs` belongs to some block `Γ d`. -/
  cover_assign : ∀ a ∈ C.assignArcs, ∃ d, a ∈ Γ d
  /-- Every root-to-terminal path traverses at most one arc from each block `Γ d`. -/
  path_assign_at_most_one : ∀ p, C.toArcLayeredDD.IsRootTerminalPath p → ∀ d,
    (@Finset.filter A (fun a ↦ a ∈ p) (Classical.decPred _) (Γ d)).card ≤ 1
  /-- Every root-to-terminal path traverses at most one arc from `C.nonAssignArcs`. -/
  path_nonAssign_at_most_one : ∀ p, C.toArcLayeredDD.IsRootTerminalPath p →
    (@Finset.filter A (fun a ↦ a ∈ p) (Classical.decPred _) C.nonAssignArcs).card ≤ 1

/-- Characterization of `IsAssignNonAssignPartition`. -/
@[simp, grind =]
theorem isAssignNonAssignPartition_iff {C : SchedulingCapDD N A V I k}
    {Γ : D_idx → Finset A} : IsAssignNonAssignPartition C Γ ↔
      (∀ d, Γ d ⊆ C.assignArcs) ∧ (∀ d₁ d₂, d₁ ≠ d₂ → Disjoint (Γ d₁) (Γ d₂)) ∧
      (∀ a ∈ C.assignArcs, ∃ d, a ∈ Γ d) ∧
      (∀ p, C.toArcLayeredDD.IsRootTerminalPath p → ∀ d,
        (@Finset.filter A (fun a ↦ a ∈ p) (Classical.decPred _) (Γ d)).card ≤ 1) ∧
      (∀ p, C.toArcLayeredDD.IsRootTerminalPath p →
        (@Finset.filter A (fun a ↦ a ∈ p) (Classical.decPred _) C.nonAssignArcs).card ≤ 1) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Canonical outgoing-layer slice `d : Fin k` of `C.assignArcs`. -/
noncomputable def SchedulingCapDD.outLayerAssignArcs (C : SchedulingCapDD N A V I k)
    (d : Fin k) : Finset A :=
  @Finset.filter A (fun a ↦ C.layer (C.arcOut a) = d.castSucc) (Classical.decPred _) C.assignArcs

/-- Definitional formula for `SchedulingCapDD.outLayerAssignArcs`. -/
lemma SchedulingCapDD.outLayerAssignArcs_def (C : SchedulingCapDD N A V I k) (d : Fin k) :
    C.outLayerAssignArcs d = @Finset.filter A (fun a ↦ C.layer (C.arcOut a) = d.castSucc)
      (Classical.decPred _) C.assignArcs := by rfl

/-- Membership characterization for `SchedulingCapDD.outLayerAssignArcs`. -/
@[simp, grind =]
theorem SchedulingCapDD.mem_outLayerAssignArcs_iff (C : SchedulingCapDD N A V I k) {d : Fin k}
    {a : A} :
    a ∈ C.outLayerAssignArcs d ↔ a ∈ C.assignArcs ∧ C.layer (C.arcOut a) = d.castSucc := by
  rw [SchedulingCapDD.outLayerAssignArcs_def, mem_cfilter]

/-- Any non-assignment arc subset entering `C.terminal` meets every root-to-terminal path in at
most one arc. -/
theorem card_filter_nonAssignArcs_le_one_of_arcIn_eq_terminal (C : SchedulingCapDD N A V I k)
    [IsLayeredDD C.toArcLayeredDD] (hnon : ∀ a ∈ C.nonAssignArcs, C.arcIn a = C.terminal)
    {p : List A} (hp : C.toArcLayeredDD.IsRootTerminalPath p) :
    (@Finset.filter A (fun a ↦ a ∈ p) (Classical.decPred _) C.nonAssignArcs).card ≤ 1 :=
  Optimization.DecisionDiagram.card_filter_le_one_of_arcIn_eq_terminal C.toArcLayeredDD hnon hp

/-- Outgoing-layer partitioning `C.outLayerAssignArcs` forms a valid `IsAssignNonAssignPartition`
whenever all arcs in `C.nonAssignArcs` terminate directly at `C.terminal`. -/
theorem isAssignNonAssignPartition_outLayerAssignArcs (C : SchedulingCapDD N A V I k)
    [IsLayeredDD C.toArcLayeredDD] (hnon : ∀ a ∈ C.nonAssignArcs, C.arcIn a = C.terminal) :
    IsAssignNonAssignPartition C C.outLayerAssignArcs := by
  let C_ass : CapacitatedDD N A V I k := ⟨C.toArcLayeredDD, C.assignArcs, C.reqSet⟩
  have hpart := Optimization.DecisionDiagram.isPathDisjointArcPartition_outLayerCapArcs C_ass
  have h_eq : ∀ d : Fin k, C.outLayerAssignArcs d = C_ass.outLayerCapArcs d := fun d ↦ by
    ext a
    rw [C.mem_outLayerAssignArcs_iff, C_ass.mem_outLayerCapArcs_iff]
  refine ⟨fun d ↦ ?_, fun d₁ d₂ hne ↦ ?_, fun a ha ↦ ?_, fun p hp d ↦ ?_,
    fun _ hp ↦ card_filter_nonAssignArcs_le_one_of_arcIn_eq_terminal C hnon hp⟩
  · rw [h_eq d]; exact hpart.subset_cap d
  · rw [h_eq d₁, h_eq d₂]; exact hpart.pairwise_disjoint d₁ d₂ hne
  · obtain ⟨d, hd⟩ := hpart.cover_cap a ha; exact ⟨d, (h_eq d).symm ▸ hd⟩
  · rw [h_eq d]; exact hpart.path_at_most_one p hp d

/-- Combined Lozano–Smith arc partition over `Option D_idx` placing `Γ d` at `some d` and
`C.nonAssignArcs` at `none`. -/
def lsPartition (C : SchedulingCapDD N A V I k) (Γ : D_idx → Finset A) :
    Option D_idx → Finset A
  | some d => Γ d
  | none => C.nonAssignArcs

/-- Definitional formula for `lsPartition`. -/
lemma lsPartition_def (C : SchedulingCapDD N A V I k) (Γ : D_idx → Finset A) :
    lsPartition C Γ = fun o ↦ match o with | some d => Γ d | none => C.nonAssignArcs := by rfl

/-- Evaluation of `lsPartition C Γ` at `some d`. -/
@[simp, grind =]
theorem lsPartition_some (C : SchedulingCapDD N A V I k) (Γ : D_idx → Finset A) (d : D_idx) :
    lsPartition C Γ (some d) = Γ d := by rfl

/-- Evaluation of `lsPartition C Γ` at `none`. -/
@[simp, grind =]
theorem lsPartition_none (C : SchedulingCapDD N A V I k) (Γ : D_idx → Finset A) :
    lsPartition C Γ none = C.nonAssignArcs := by rfl

/-- Bridge theorem: every `IsAssignNonAssignPartition C Γ` induces a valid Lozano–Smith
`IsPathDisjointArcPartition` on `C.toLozanoSmithDD` via `lsPartition C Γ`. -/
theorem isPathDisjointArcPartition_lsPartition {C : SchedulingCapDD N A V I k}
    [IsSchedulingCapLayeredDD C] {Γ : D_idx → Finset A}
    (hpart : IsAssignNonAssignPartition C Γ) :
    IsPathDisjointArcPartition C.toLozanoSmithDD (lsPartition C Γ) where
  subset_cap o a ha := by
    cases o with
    | none => exact (mem_toLozanoSmithDD_capArcs_iff C).mpr (Or.inr ha)
    | some d => exact (mem_toLozanoSmithDD_capArcs_iff C).mpr (Or.inl (hpart.subset_assign d ha))
  pairwise_disjoint o₁ o₂ hne := by
    cases o₁ <;> cases o₂
    · exact absurd rfl hne
    · rename_i d
      exact Disjoint.mono_right (hpart.subset_assign d) C.disjoint_assign_nonAssign.symm
    · rename_i d
      exact Disjoint.mono_left (hpart.subset_assign d) C.disjoint_assign_nonAssign
    · exact hpart.pairwise_disjoint _ _ (fun h ↦ hne (congrArg some h))
  cover_cap a ha := by
    rcases (mem_toLozanoSmithDD_capArcs_iff C).mp ha with ha1 | ha0
    · obtain ⟨d, hd⟩ := hpart.cover_assign a ha1; exact ⟨some d, hd⟩
    · exact ⟨none, ha0⟩
  path_at_most_one p hp o := by
    cases o with
    | none => exact hpart.path_nonAssign_at_most_one p hp
    | some d => exact hpart.path_assign_at_most_one p hp d

/-- Basic chance-constrained Big-`M` threshold Benders optimality cut LHS
(`M(z - 1) + (π_r - π_t) + ∑_{A_1} α x + ∑_{A_0} β (1 - x)`,
equation `\eqref{FlujoRedes:Corte}`). -/
def basicDDBendersCutLHS (C : SchedulingCapDD N A V I k) (bigM : ℝ) (π : N → ℝ)
    (α β : A → I → ℝ) (x : I → ℝ) (z : ℝ) : ℝ :=
  bigM * (z - 1) + (π C.root - π C.terminal) +
    (∑ a ∈ C.assignArcs, ∑ q ∈ C.reqSet a, α a q * x q) +
    (∑ a ∈ C.nonAssignArcs, ∑ q ∈ C.reqSet a, β a q * (1 - x q))

/-- Definitional formula for `basicDDBendersCutLHS`. -/
lemma basicDDBendersCutLHS_def (C : SchedulingCapDD N A V I k) (bigM : ℝ) (π : N → ℝ)
    (α β : A → I → ℝ) (x : I → ℝ) (z : ℝ) :
    basicDDBendersCutLHS C bigM π α β x z =
      bigM * (z - 1) + (π C.root - π C.terminal) +
        (∑ a ∈ C.assignArcs, ∑ q ∈ C.reqSet a, α a q * x q) +
        (∑ a ∈ C.nonAssignArcs, ∑ q ∈ C.reqSet a, β a q * (1 - x q)) := by rfl

/-- At `z = 1`, `basicDDBendersCutLHS` reduces to `schedulingDualObj C x π α β`. -/
@[simp]
theorem basicDDBendersCutLHS_one (C : SchedulingCapDD N A V I k) (bigM : ℝ) (π : N → ℝ)
    (α β : A → I → ℝ) (x : I → ℝ) :
    basicDDBendersCutLHS C bigM π α β x 1 = schedulingDualObj C x π α β := by
  rw [basicDDBendersCutLHS_def, schedulingDualObj_def]
  simp only [sub_self, mul_zero, zero_add]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Strategy 1 chance-constrained Big-`M` threshold Benders optimality cut LHS
(equation `\eqref{FlujoRedes:CorteEstrategia1}`). -/
noncomputable def strategy1DDBendersCutLHS [Fintype I] [Fintype D_idx]
    (C : SchedulingCapDD N A V I k) (Γ : D_idx → Finset A) (bigM : ℝ) (π : N → ℝ)
    (α β : A → I → ℝ) (x : I → ℝ) (z : ℝ) : ℝ :=
  bigM * (z - 1) + (π C.root - π C.terminal) +
    (∑ q : I, ∑ d : D_idx, minArcDualCoeff (Γ d) C.reqSet α q * x q) +
    (∑ q : I, minArcDualCoeff C.nonAssignArcs C.reqSet β q * (1 - x q))

/-- Definitional formula for `strategy1DDBendersCutLHS`. -/
lemma strategy1DDBendersCutLHS_def [Fintype I] [Fintype D_idx] (C : SchedulingCapDD N A V I k)
    (Γ : D_idx → Finset A) (bigM : ℝ) (π : N → ℝ) (α β : A → I → ℝ) (x : I → ℝ) (z : ℝ) :
    strategy1DDBendersCutLHS C Γ bigM π α β x z =
      bigM * (z - 1) + (π C.root - π C.terminal) +
        (∑ q : I, ∑ d : D_idx, minArcDualCoeff (Γ d) C.reqSet α q * x q) +
        (∑ q : I, minArcDualCoeff C.nonAssignArcs C.reqSet β q * (1 - x q)) := by rfl

/-- Strategy 2 (forced-arc lower-bound lifted) chance-constrained Big-`M` threshold Benders
optimality cut LHS (equation `\eqref{FlujoRedes:CorteEstrategia2}`). -/
noncomputable def strategy2DDBendersCutLHS [Fintype I] [Fintype D_idx]
    (C : SchedulingCapDD N A V I k) (Γ : D_idx → Finset A) (bigM : ℝ) (π : N → ℝ)
    (α β : A → I → ℝ) (l : A → ℝ) (x : I → ℝ) (z : ℝ) : ℝ :=
  strategy1DDBendersCutLHS C Γ bigM π (liftedArcDualCoeff (π C.root - π C.terminal) l α)
    (liftedArcDualCoeff (π C.root - π C.terminal) l β) x z

/-- Definitional expanded formula for `strategy2DDBendersCutLHS`. -/
lemma strategy2DDBendersCutLHS_def [Fintype I] [Fintype D_idx] (C : SchedulingCapDD N A V I k)
    (Γ : D_idx → Finset A) (bigM : ℝ) (π : N → ℝ) (α β : A → I → ℝ) (l : A → ℝ) (x : I → ℝ)
    (z : ℝ) :
    strategy2DDBendersCutLHS C Γ bigM π α β l x z =
      bigM * (z - 1) + (π C.root - π C.terminal) +
        (∑ q : I, ∑ d : D_idx, minArcDualCoeff (Γ d) C.reqSet
          (liftedArcDualCoeff (π C.root - π C.terminal) l α) q * x q) +
        (∑ q : I, minArcDualCoeff C.nonAssignArcs C.reqSet
          (liftedArcDualCoeff (π C.root - π C.terminal) l β) q * (1 - x q)) := by rfl

private lemma strategy2DDBendersCutLHS_eq_strategy1 [Fintype I] [Fintype D_idx]
    (C : SchedulingCapDD N A V I k) (Γ : D_idx → Finset A) (bigM : ℝ) (π : N → ℝ)
    (α β : A → I → ℝ) (l : A → ℝ) (x : I → ℝ) (z : ℝ) :
    strategy2DDBendersCutLHS C Γ bigM π α β l x z =
      strategy1DDBendersCutLHS C Γ bigM π (liftedArcDualCoeff (π C.root - π C.terminal) l α)
        (liftedArcDualCoeff (π C.root - π C.terminal) l β) x z := by rfl

private lemma minArcDualCoeff_toLozanoSmithDD_true {C : SchedulingCapDD N A V I k}
    {S : Finset A} (hS : S ⊆ C.assignArcs) (α β : A → I → ℝ) (q : I) :
    minArcDualCoeff S C.toLozanoSmithDD.reqSet (litDualMult α β) (true, q) =
      minArcDualCoeff S C.reqSet α q := by
  have hfilt : @Finset.filter A (fun a ↦ (true, q) ∈ C.toLozanoSmithDD.reqSet a)
      (Classical.decPred _) S = @Finset.filter A (fun a ↦ q ∈ C.reqSet a)
      (Classical.decPred _) S := by
    ext a
    simp only [mem_cfilter, mem_toLozanoSmithDD_reqSet_true_iff]
    exact ⟨fun ⟨haS, _, hq⟩ ↦ ⟨haS, hq⟩, fun ⟨haS, hq⟩ ↦ ⟨haS, hS haS, hq⟩⟩
  rw [Optimization.DecisionDiagram.minArcDualCoeff_def,
    Optimization.DecisionDiagram.minArcDualCoeff_def]
  dsimp only; simp_rw [hfilt]; rfl

private lemma minArcDualCoeff_toLozanoSmithDD_false_of_subset_assign
    {C : SchedulingCapDD N A V I k} [IsSchedulingCapLayeredDD C] {S : Finset A}
    (hS : S ⊆ C.assignArcs) (α β : A → I → ℝ) (q : I) :
    minArcDualCoeff S C.toLozanoSmithDD.reqSet (litDualMult α β) (false, q) = 0 := by
  have hemp : @Finset.filter A (fun a ↦ (false, q) ∈ C.toLozanoSmithDD.reqSet a)
      (Classical.decPred _) S = ∅ := by
    ext a
    simp only [mem_cfilter, mem_toLozanoSmithDD_reqSet_false_iff, Finset.notMem_empty, iff_false]
    intro ⟨haS, ha0, _⟩
    exact C.notMem_nonAssignArcs_of_mem_assignArcs (hS haS) ha0
  rw [Optimization.DecisionDiagram.minArcDualCoeff_def]; dsimp only; simp [hemp]

private lemma minArcDualCoeff_toLozanoSmithDD_nonAssign_true {C : SchedulingCapDD N A V I k}
    [IsSchedulingCapLayeredDD C] (α β : A → I → ℝ) (q : I) :
    minArcDualCoeff C.nonAssignArcs C.toLozanoSmithDD.reqSet (litDualMult α β) (true, q) = 0 := by
  have hemp : @Finset.filter A (fun a ↦ (true, q) ∈ C.toLozanoSmithDD.reqSet a)
      (Classical.decPred _) C.nonAssignArcs = ∅ := by
    ext a
    simp only [mem_cfilter, mem_toLozanoSmithDD_reqSet_true_iff, Finset.notMem_empty, iff_false]
    intro ⟨ha0, ha1, _⟩
    exact C.notMem_assignArcs_of_mem_nonAssignArcs ha0 ha1
  rw [Optimization.DecisionDiagram.minArcDualCoeff_def]; dsimp only; simp [hemp]

private lemma minArcDualCoeff_toLozanoSmithDD_nonAssign_false {C : SchedulingCapDD N A V I k}
    [IsSchedulingCapLayeredDD C] (α β : A → I → ℝ) (q : I) :
    minArcDualCoeff C.nonAssignArcs C.toLozanoSmithDD.reqSet (litDualMult α β) (false, q) =
      minArcDualCoeff C.nonAssignArcs C.reqSet β q := by
  have hfilt : @Finset.filter A (fun a ↦ (false, q) ∈ C.toLozanoSmithDD.reqSet a)
      (Classical.decPred _) C.nonAssignArcs = @Finset.filter A (fun a ↦ q ∈ C.reqSet a)
      (Classical.decPred _) C.nonAssignArcs := by
    ext a
    simp only [mem_cfilter, mem_toLozanoSmithDD_reqSet_false_iff]
    exact ⟨fun ⟨ha0, _, hq⟩ ↦ ⟨ha0, hq⟩, fun ⟨ha0, hq⟩ ↦ ⟨ha0, ha0, hq⟩⟩
  rw [Optimization.DecisionDiagram.minArcDualCoeff_def,
    Optimization.DecisionDiagram.minArcDualCoeff_def]
  dsimp only; simp_rw [hfilt]; rfl

private lemma litDualMult_liftedArcDualCoeff (πRT : ℝ) (l : A → ℝ) (α β : A → I → ℝ) :
    litDualMult (liftedArcDualCoeff πRT l α) (liftedArcDualCoeff πRT l β) =
      liftedArcDualCoeff πRT l (litDualMult α β) := by
  funext a ⟨b, q⟩
  cases b <;> simp [Optimization.DecisionDiagram.liftedArcDualCoeff_def]

/-- Bridge identity relating `basicDDBendersCutLHS` to Lozano–Smith's `basicEpigraphCutLHS` on
`C.toLozanoSmithDD`. -/
theorem basicDDBendersCutLHS_eq_basicEpigraphCutLHS (C : SchedulingCapDD N A V I k)
    [IsSchedulingCapLayeredDD C] (bigM : ℝ) (π : N → ℝ) (α β : A → I → ℝ) (x : I → ℝ)
    (z : ℝ) :
    basicDDBendersCutLHS C bigM π α β x z =
      bigM * (z - 1) +
        basicEpigraphCutLHS C.toLozanoSmithDD π (litDualMult α β) (litCapVec x) := by
  rw [Optimization.DecisionDiagram.basicEpigraphCutLHS_eq_dualDDNetworkFlowObj,
    dualDDNetworkFlowObj_toLozanoSmithDD, basicDDBendersCutLHS_def, schedulingDualObj_def]
  have h1 : ∑ a ∈ C.assignArcs, ∑ q ∈ C.reqSet a, α a q * x q =
      ∑ a ∈ C.assignArcs, ∑ q ∈ C.reqSet a, x q * α a q :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h0 : ∑ a ∈ C.nonAssignArcs, ∑ q ∈ C.reqSet a, β a q * (1 - x q) =
      ∑ a ∈ C.nonAssignArcs, ∑ q ∈ C.reqSet a, (1 - x q) * β a q :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h1, h0]; ring

/-- Bridge identity relating `strategy1DDBendersCutLHS` to Lozano–Smith's `strategy1EpigraphCutLHS`
on `C.toLozanoSmithDD` with partition `lsPartition C Γ`. -/
theorem strategy1DDBendersCutLHS_eq_strategy1EpigraphCutLHS [Fintype I] [Fintype D_idx]
    (C : SchedulingCapDD N A V I k) [IsSchedulingCapLayeredDD C] (Γ : D_idx → Finset A)
    (hsub : ∀ d, Γ d ⊆ C.assignArcs) (bigM : ℝ) (π : N → ℝ) (α β : A → I → ℝ) (x : I → ℝ)
    (z : ℝ) :
    strategy1DDBendersCutLHS C Γ bigM π α β x z =
      bigM * (z - 1) + strategy1EpigraphCutLHS C.toLozanoSmithDD (lsPartition C Γ) π
        (litDualMult α β) (litCapVec x) := by
  rw [strategy1DDBendersCutLHS_def, Optimization.DecisionDiagram.strategy1EpigraphCutLHS_def,
    toLozanoSmithDD_toArcLayeredDD]
  have hsum : (∑ p : Bool × I, ∑ o : Option D_idx,
      minArcDualCoeff (lsPartition C Γ o) C.toLozanoSmithDD.reqSet (litDualMult α β) p *
        litCapVec x p) =
      (∑ q : I, ∑ d : D_idx, minArcDualCoeff (Γ d) C.reqSet α q * x q) +
      (∑ q : I, minArcDualCoeff C.nonAssignArcs C.reqSet β q * (1 - x q)) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue : (∑ q : I, ∑ o : Option D_idx,
        minArcDualCoeff (lsPartition C Γ o) C.toLozanoSmithDD.reqSet (litDualMult α β)
          (true, q) * litCapVec x (true, q)) =
        ∑ q : I, ∑ d : D_idx, minArcDualCoeff (Γ d) C.reqSet α q * x q := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Fintype.sum_option, lsPartition_none, minArcDualCoeff_toLozanoSmithDD_nonAssign_true]
      simp only [zero_mul, zero_add, lsPartition_some, litCapVec_true]
      exact Finset.sum_congr rfl fun d _ ↦ by rw [minArcDualCoeff_toLozanoSmithDD_true (hsub d)]
    have hfalse : (∑ q : I, ∑ o : Option D_idx,
        minArcDualCoeff (lsPartition C Γ o) C.toLozanoSmithDD.reqSet (litDualMult α β)
          (false, q) * litCapVec x (false, q)) =
        ∑ q : I, minArcDualCoeff C.nonAssignArcs C.reqSet β q * (1 - x q) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Fintype.sum_option, lsPartition_none, minArcDualCoeff_toLozanoSmithDD_nonAssign_false,
        litCapVec_false]
      have hzeros : ∑ d : D_idx, minArcDualCoeff (lsPartition C Γ (some d))
          C.toLozanoSmithDD.reqSet (litDualMult α β) (false, q) * (1 - x q) = 0 :=
        Finset.sum_eq_zero fun d _ ↦ by
          rw [lsPartition_some, minArcDualCoeff_toLozanoSmithDD_false_of_subset_assign (hsub d),
            zero_mul]
      rw [hzeros, add_zero]
    rw [htrue, hfalse]
  rw [hsum]; ring

/-- Bridge identity relating `strategy2DDBendersCutLHS` to Lozano–Smith's `strategy2EpigraphCutLHS`
on `C.toLozanoSmithDD` with partition `lsPartition C Γ`. -/
theorem strategy2DDBendersCutLHS_eq_strategy2EpigraphCutLHS [Fintype I] [Fintype D_idx]
    (C : SchedulingCapDD N A V I k) [IsSchedulingCapLayeredDD C] (Γ : D_idx → Finset A)
    (hsub : ∀ d, Γ d ⊆ C.assignArcs) (bigM : ℝ) (π : N → ℝ) (α β : A → I → ℝ) (l : A → ℝ)
    (x : I → ℝ) (z : ℝ) :
    strategy2DDBendersCutLHS C Γ bigM π α β l x z =
      bigM * (z - 1) + strategy2EpigraphCutLHS C.toLozanoSmithDD (lsPartition C Γ) π
        (litDualMult α β) l (litCapVec x) := by
  rw [strategy2DDBendersCutLHS_eq_strategy1,
    strategy1DDBendersCutLHS_eq_strategy1EpigraphCutLHS C Γ hsub,
    litDualMult_liftedArcDualCoeff, Optimization.DecisionDiagram.strategy2EpigraphCutLHS_def,
    toLozanoSmithDD_toArcLayeredDD]

/-- **Three-Level Cut Dominance Hierarchy** on `[0, 1]^I`:
`basicDDBendersCutLHS ≤ strategy1DDBendersCutLHS ≤ strategy2DDBendersCutLHS`. -/
theorem ddBendersCut_dominance [Fintype I] [Fintype D_idx] {C : SchedulingCapDD N A V I k}
    [IsSchedulingCapLayeredDD C] {Γ : D_idx → Finset A} {c : A → ℝ} {bigM : ℝ} {π : N → ℝ}
    {α β : A → I → ℝ} (l : A → ℝ) {x : I → ℝ} (hx : IsUnitIntervalVec x)
    (hpart : IsAssignNonAssignPartition C Γ) (hdual : IsSchedulingDualFlow C c π α β) (z : ℝ) :
    basicDDBendersCutLHS C bigM π α β x z ≤ strategy1DDBendersCutLHS C Γ bigM π α β x z ∧
      strategy1DDBendersCutLHS C Γ bigM π α β x z ≤
        strategy2DDBendersCutLHS C Γ bigM π α β l x z := by
  rw [basicDDBendersCutLHS_eq_basicEpigraphCutLHS C,
    strategy1DDBendersCutLHS_eq_strategy1EpigraphCutLHS C Γ hpart.subset_assign,
    strategy2DDBendersCutLHS_eq_strategy2EpigraphCutLHS C Γ hpart.subset_assign]
  obtain ⟨h1, h2⟩ := Optimization.DecisionDiagram.epigraphCut_dominance l
    (litCapVec_nonneg_of_isUnitIntervalVec hx) (isPathDisjointArcPartition_lsPartition hpart)
    (isDualDDNetworkFlow_toLozanoSmithDD hdual)
  exact ⟨add_le_add le_rfl h1, add_le_add le_rfl h2⟩

/-- **Cut Dominance (`Basic ≤ Strategy 1`)** on `[0, 1]^I`. -/
theorem basicDDBendersCutLHS_le_strategy1DDBendersCutLHS [Fintype I] [Fintype D_idx]
    {C : SchedulingCapDD N A V I k} [IsSchedulingCapLayeredDD C] {Γ : D_idx → Finset A}
    {c : A → ℝ} {bigM : ℝ} {π : N → ℝ} {α β : A → I → ℝ} {x : I → ℝ}
    (hx : IsUnitIntervalVec x) (hpart : IsAssignNonAssignPartition C Γ)
    (hdual : IsSchedulingDualFlow C c π α β) (z : ℝ) :
    basicDDBendersCutLHS C bigM π α β x z ≤ strategy1DDBendersCutLHS C Γ bigM π α β x z :=
  (ddBendersCut_dominance (fun _ ↦ 0) hx hpart hdual z).1

/-- **Cut Dominance (`Strategy 1 ≤ Strategy 2`)** on `[0, 1]^I`. -/
theorem strategy1DDBendersCutLHS_le_strategy2DDBendersCutLHS [Fintype I] [Fintype D_idx]
    (C : SchedulingCapDD N A V I k) (Γ : D_idx → Finset A) (bigM : ℝ) (π : N → ℝ)
    (α β : A → I → ℝ) (l : A → ℝ) {x : I → ℝ} (hx : IsUnitIntervalVec x) (z : ℝ) :
    strategy1DDBendersCutLHS C Γ bigM π α β x z ≤
      strategy2DDBendersCutLHS C Γ bigM π α β l x z := by
  let C_ass : CapacitatedDD N A V I k := ⟨C.toArcLayeredDD, C.assignArcs, C.reqSet⟩
  let C_non : CapacitatedDD N A V I k := ⟨C.toArcLayeredDD, C.nonAssignArcs, C.reqSet⟩
  have h1 := Optimization.DecisionDiagram.strategy1EpigraphCutLHS_le_strategy2EpigraphCutLHS
    (C := C_ass) Γ π α l fun q ↦ (isUnitIntervalVec_iff.mp hx q).1
  have h0 := Optimization.DecisionDiagram.strategy1EpigraphCutLHS_le_strategy2EpigraphCutLHS
    (C := C_non) (fun _ : Unit ↦ C.nonAssignArcs) π β l
    fun q ↦ sub_nonneg.mpr (isUnitIntervalVec_iff.mp hx q).2
  rw [Optimization.DecisionDiagram.strategy1EpigraphCutLHS_def,
    Optimization.DecisionDiagram.strategy2EpigraphCutLHS_eq] at h1 h0
  simp only [Fintype.sum_unique] at h0
  rw [strategy1DDBendersCutLHS_def, strategy2DDBendersCutLHS_def]
  change bigM * (z - 1) + (π C.root - π C.terminal) + _ + _ ≤
    bigM * (z - 1) + (π C.root - π C.terminal) + _ + _
  linarith

/-- **Chance-Constrained Validity of Strategy 2** (`x ∈ [0, 1]^I`, `z ∈ {0, 1}`). -/
theorem strategy2DDBendersCutLHS_le_of_isUnitIntervalVec [Fintype I] [Fintype D_idx]
    {C : SchedulingCapDD N A V I k} [IsSchedulingCapLayeredDD C] {Γ : D_idx → Finset A}
    {c : A → ℝ} {bigM : ℝ} {π : N → ℝ} {α β : A → I → ℝ} {l : A → ℝ} {x : I → ℝ} {z T : ℝ}
    (hx : IsUnitIntervalVec x) (hz : IsBinary z)
    (hpart : IsAssignNonAssignPartition C Γ) (hdual : IsSchedulingDualFlow C c π α β)
    (hM : z = 0 → π C.root - π C.terminal - T ≤ bigM)
    (hl : ∀ p : List A, C.IsCapCompatiblePath x p →
      ∀ a ∈ p, a ∈ C.assignArcs ∨ a ∈ C.nonAssignArcs →
        (C.reqSet a).Nonempty → l a ≤ pathCost c p)
    (hpath : z = 1 → ∃ p : List A, C.IsCapCompatiblePath x p ∧ pathCost c p ≤ T) :
    strategy2DDBendersCutLHS C Γ bigM π α β l x z ≤ T := by
  rw [strategy2DDBendersCutLHS_eq_strategy2EpigraphCutLHS C Γ hpart.subset_assign]
  have hdual_ls := isDualDDNetworkFlow_toLozanoSmithDD hdual
  have hy_nonneg := litCapVec_nonneg_of_isUnitIntervalVec hx
  rcases hz with rfl | rfl
  · have hpi := Optimization.DecisionDiagram.strategy2EpigraphCutLHS_le_pi_sub_pi
      (C := C.toLozanoSmithDD) (lsPartition C Γ) π l hdual_ls.psi_nonpos hy_nonneg
    rw [toLozanoSmithDD_toArcLayeredDD] at hpi
    linarith [hM rfl]
  · obtain ⟨p, hp, hcost⟩ := hpath rfl
    have hle := Optimization.DecisionDiagram.strategy2EpigraphCutLHS_le_pathCost_of_nonneg
      hy_nonneg (isCapCompatiblePath_toLozanoSmithDD_iff.mpr hp)
      (isPathDisjointArcPartition_lsPartition hpart) hdual_ls fun a hap ha hne ↦ by
        rcases (mem_toLozanoSmithDD_capArcs_iff C).mp ha with ha1 | ha0
        · refine hl p hp a hap (Or.inl ha1) ?_
          obtain ⟨⟨b, q⟩, hq⟩ := hne
          cases b
          · exact False.elim (C.notMem_nonAssignArcs_of_mem_assignArcs ha1
              ((mem_toLozanoSmithDD_reqSet_false_iff C).mp hq).1)
          · exact ⟨q, ((mem_toLozanoSmithDD_reqSet_true_iff C).mp hq).2⟩
        · refine hl p hp a hap (Or.inr ha0) ?_
          obtain ⟨⟨b, q⟩, hq⟩ := hne
          cases b
          · exact ⟨q, ((mem_toLozanoSmithDD_reqSet_false_iff C).mp hq).2⟩
          · exact False.elim (C.notMem_assignArcs_of_mem_nonAssignArcs ha0
              ((mem_toLozanoSmithDD_reqSet_true_iff C).mp hq).1)
    linarith

/-- **Chance-Constrained Validity of Strategy 2** (`x ∈ {0, 1}^I`, `z ∈ {0, 1}`). -/
theorem strategy2DDBendersCutLHS_le [Fintype I] [Fintype D_idx] {C : SchedulingCapDD N A V I k}
    [IsSchedulingCapLayeredDD C] {Γ : D_idx → Finset A} {c : A → ℝ} {bigM : ℝ} {π : N → ℝ}
    {α β : A → I → ℝ} {l : A → ℝ} {x : I → ℝ} {z T : ℝ}
    (hx : IsBinaryVec x) (hz : IsBinary z)
    (hpart : IsAssignNonAssignPartition C Γ) (hdual : IsSchedulingDualFlow C c π α β)
    (hM : z = 0 → π C.root - π C.terminal - T ≤ bigM)
    (hl : ∀ p : List A, C.IsCapCompatiblePath x p →
      ∀ a ∈ p, a ∈ C.assignArcs ∨ a ∈ C.nonAssignArcs →
        (C.reqSet a).Nonempty → l a ≤ pathCost c p)
    (hpath : z = 1 → ∃ p : List A, C.IsCapCompatiblePath x p ∧ pathCost c p ≤ T) :
    strategy2DDBendersCutLHS C Γ bigM π α β l x z ≤ T :=
  strategy2DDBendersCutLHS_le_of_isUnitIntervalVec hx.isUnitIntervalVec hz hpart hdual hM hl hpath

/-- **Chance-Constrained Validity of Strategy 1** (`x ∈ [0, 1]^I`, `z ∈ {0, 1}`). -/
theorem strategy1DDBendersCutLHS_le_of_isUnitIntervalVec [Fintype I] [Fintype D_idx]
    {C : SchedulingCapDD N A V I k} [IsSchedulingCapLayeredDD C] {Γ : D_idx → Finset A}
    {c : A → ℝ} {bigM : ℝ} {π : N → ℝ} {α β : A → I → ℝ} {x : I → ℝ} {z T : ℝ}
    (hx : IsUnitIntervalVec x) (hz : IsBinary z)
    (hpart : IsAssignNonAssignPartition C Γ) (hdual : IsSchedulingDualFlow C c π α β)
    (hM : z = 0 → π C.root - π C.terminal - T ≤ bigM)
    (hpath : z = 1 → ∃ p : List A, C.IsCapCompatiblePath x p ∧ pathCost c p ≤ T) :
    strategy1DDBendersCutLHS C Γ bigM π α β x z ≤ T := by
  have hdual_ls := isDualDDNetworkFlow_toLozanoSmithDD hdual
  have hy_nonneg := litCapVec_nonneg_of_isUnitIntervalVec hx
  rcases hz with rfl | rfl
  · have h12 := strategy1DDBendersCutLHS_le_strategy2DDBendersCutLHS
      C Γ bigM π α β (fun _ ↦ 0) hx 0
    rw [strategy2DDBendersCutLHS_eq_strategy2EpigraphCutLHS C Γ hpart.subset_assign] at h12
    have hpi := Optimization.DecisionDiagram.strategy2EpigraphCutLHS_le_pi_sub_pi
      (C := C.toLozanoSmithDD) (lsPartition C Γ) π (fun _ ↦ 0) hdual_ls.psi_nonpos hy_nonneg
    rw [toLozanoSmithDD_toArcLayeredDD] at hpi
    linarith [hM rfl]
  · obtain ⟨p, hp, hcost⟩ := hpath rfl
    rw [strategy1DDBendersCutLHS_eq_strategy1EpigraphCutLHS C Γ hpart.subset_assign]
    have hle := Optimization.DecisionDiagram.strategy1EpigraphCutLHS_le_pathCost_of_nonneg
      hy_nonneg (isCapCompatiblePath_toLozanoSmithDD_iff.mpr hp)
      (isPathDisjointArcPartition_lsPartition hpart) hdual_ls
    linarith

/-- **Chance-Constrained Validity of Strategy 1** (`x ∈ {0, 1}^I`, `z ∈ {0, 1}`). -/
theorem strategy1DDBendersCutLHS_le [Fintype I] [Fintype D_idx] {C : SchedulingCapDD N A V I k}
    [IsSchedulingCapLayeredDD C] {Γ : D_idx → Finset A} {c : A → ℝ} {bigM : ℝ} {π : N → ℝ}
    {α β : A → I → ℝ} {x : I → ℝ} {z T : ℝ}
    (hx : IsBinaryVec x) (hz : IsBinary z)
    (hpart : IsAssignNonAssignPartition C Γ) (hdual : IsSchedulingDualFlow C c π α β)
    (hM : z = 0 → π C.root - π C.terminal - T ≤ bigM)
    (hpath : z = 1 → ∃ p : List A, C.IsCapCompatiblePath x p ∧ pathCost c p ≤ T) :
    strategy1DDBendersCutLHS C Γ bigM π α β x z ≤ T :=
  strategy1DDBendersCutLHS_le_of_isUnitIntervalVec hx.isUnitIntervalVec hz hpart hdual hM hpath

/-- **Chance-Constrained Validity of the Basic Benders Cut** (`x ∈ [0, 1]^I`, `z ∈ {0, 1}`). -/
theorem basicDDBendersCutLHS_le_of_isUnitIntervalVec {C : SchedulingCapDD N A V I k}
    [IsSchedulingCapLayeredDD C] {c : A → ℝ} {bigM : ℝ} {π : N → ℝ} {α β : A → I → ℝ}
    {x : I → ℝ} {z T : ℝ} (hx : IsUnitIntervalVec x) (hz : IsBinary z)
    (hdual : IsSchedulingDualFlow C c π α β)
    (hM : z = 0 → π C.root - π C.terminal - T ≤ bigM)
    (hpath : z = 1 → ∃ p : List A, C.IsCapCompatiblePath x p ∧ pathCost c p ≤ T) :
    basicDDBendersCutLHS C bigM π α β x z ≤ T := by
  rcases hz with rfl | rfl
  · rw [basicDDBendersCutLHS_eq_basicEpigraphCutLHS C,
      Optimization.DecisionDiagram.basicEpigraphCutLHS_eq_dualDDNetworkFlowObj,
      Optimization.DecisionDiagram.dualDDNetworkFlowObj_def, toLozanoSmithDD_toArcLayeredDD]
    have hsum : ∑ a ∈ C.toLozanoSmithDD.capArcs, ∑ p ∈ C.toLozanoSmithDD.reqSet a,
        litCapVec x p * litDualMult α β a p ≤ 0 :=
      Finset.sum_nonpos fun a _ ↦ Finset.sum_nonpos fun p _ ↦ mul_nonpos_of_nonneg_of_nonpos
        (litCapVec_nonneg_of_isUnitIntervalVec hx p)
        ((isDualDDNetworkFlow_toLozanoSmithDD hdual).psi_nonpos a p)
    linarith [hM rfl]
  · obtain ⟨p, hp, hcost⟩ := hpath rfl
    rw [basicDDBendersCutLHS_one]
    exact (schedulingDualObj_le_pathCost_of_isUnitIntervalVec hx hp hdual).trans hcost

/-- **Chance-Constrained Validity of the Basic Benders Cut** (`x ∈ {0, 1}^I`, `z ∈ {0, 1}`). -/
theorem basicDDBendersCutLHS_le {C : SchedulingCapDD N A V I k} [IsSchedulingCapLayeredDD C]
    {c : A → ℝ} {bigM : ℝ} {π : N → ℝ} {α β : A → I → ℝ} {x : I → ℝ} {z T : ℝ}
    (hx : IsBinaryVec x) (hz : IsBinary z) (hdual : IsSchedulingDualFlow C c π α β)
    (hM : z = 0 → π C.root - π C.terminal - T ≤ bigM)
    (hpath : z = 1 → ∃ p : List A, C.IsCapCompatiblePath x p ∧ pathCost c p ≤ T) :
    basicDDBendersCutLHS C bigM π α β x z ≤ T :=
  basicDDBendersCutLHS_le_of_isUnitIntervalVec hx.isUnitIntervalVec hz hdual hM hpath

/-- **Unified Three-Level Cut Dominance and Chance-Constrained Validity Chain**:
`basicDDBendersCutLHS ≤ strategy1DDBendersCutLHS ≤ strategy2DDBendersCutLHS ≤ T`. -/
theorem ddBendersCut_dominance_and_validity [Fintype I] [Fintype D_idx]
    {C : SchedulingCapDD N A V I k} [IsSchedulingCapLayeredDD C] {Γ : D_idx → Finset A}
    {c : A → ℝ} {bigM : ℝ} {π : N → ℝ} {α β : A → I → ℝ} (l : A → ℝ) {x : I → ℝ} {z T : ℝ}
    (hx : IsBinaryVec x) (hz : IsBinary z)
    (hpart : IsAssignNonAssignPartition C Γ) (hdual : IsSchedulingDualFlow C c π α β)
    (hM : z = 0 → π C.root - π C.terminal - T ≤ bigM)
    (hl : ∀ p : List A, C.IsCapCompatiblePath x p →
      ∀ a ∈ p, a ∈ C.assignArcs ∨ a ∈ C.nonAssignArcs →
        (C.reqSet a).Nonempty → l a ≤ pathCost c p)
    (hpath : z = 1 → ∃ p : List A, C.IsCapCompatiblePath x p ∧ pathCost c p ≤ T) :
    basicDDBendersCutLHS C bigM π α β x z ≤ strategy1DDBendersCutLHS C Γ bigM π α β x z ∧
      strategy1DDBendersCutLHS C Γ bigM π α β x z ≤
        strategy2DDBendersCutLHS C Γ bigM π α β l x z ∧
      strategy2DDBendersCutLHS C Γ bigM π α β l x z ≤ T :=
  let hdom := ddBendersCut_dominance l hx.isUnitIntervalVec hpart hdual z
  ⟨hdom.1, hdom.2, strategy2DDBendersCutLHS_le hx hz hpart hdual hM hl hpath⟩

end ChanceConstrainedBendersCuts

end Papers.arxiv_2504_20889
