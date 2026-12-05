module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Samir Khuller, Emilie Rivkin,
   "Capacitated Partition Vertex Cover and Partition Edge Cover", arXiv:2512.17844,
   https://arxiv.org/abs/2512.17844. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17844.LPExtremePoint

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic `LP-IR` Matrix Realization and Optimal Extreme Points

This module defines the dynamic iterative-rounding state `IRState`, its structural invariant
`IRState.Valid`, the dynamic linear program `LP-IR` (`main.tex:413-425`), its explicit finite
matrix encoding `irMatrix *ᵥ z ≤ irRhs`, and unconditional existence of optimal basic feasible
extreme points for both the initial LP (`exists_opt_initialLP`) and every dynamic `LP-IR`
(`exists_opt_vertex_LPIR`).
-/

public section

namespace Papers.arxiv_2512_17844

open Finset Matrix

section IterativeRounding

variable {V : Type*} [Fintype V] [DecidableEq V] {ω : ℕ}

/-! ### Part 1: State, Invariants, and Dynamic `LP-IR` Formulation -/

/-- State maintained across iterations of Algorithm 1 (`main.tex:410-470`):
- `D`: decided vertices whose final integral multiplicity `xBar v` has been fixed;
- `Uset`: undecided vertices constrained to `1/f ≤ x_v` (and `x_v ≤ 1` when `isHard = true`);
- `T`: hyperedges definitively covered via tight edge assignments;
- `owner e`: vertex owning edge `e ∈ T`;
- `xBar`: fixed integer multiplicities on `D`;
- `yBar`: fixed fractional assignments on `D` for edges not yet in `T`. -/
structure IRState (I : CPVCInstance V ω) where
  /-- Decided vertices `D` whose final integral multiplicities have been fixed. -/
  D : Finset V
  /-- Undecided vertices `U` constrained to `1/f ≤ x_v` (and `x_v ≤ 1` in the hard variant). -/
  Uset : Finset V
  /-- Tight hyperedges `T` definitively covered and owned by fixed vertices. -/
  T : Finset (Set V)
  /-- Owning vertex assigned to each tight hyperedge `e ∈ T`. -/
  owner : Set V → Option V
  /-- Fixed integer multiplicities `xBar v` on decided vertices `v ∈ D`. -/
  xBar : V → ℕ
  /-- Fixed fractional edge assignments `yBar e v` for decided vertices `v ∈ D` and `e ∉ T`. -/
  yBar : Set V → V → ℝ

namespace IRState

variable {I : CPVCInstance V ω}

/-- Undecided vertices `V \ D`. -/
@[expose] def undecided (S : IRState I) : Finset V := Finset.univ \ S.D

/-- Low-fractional undecided vertices `W = (V \ D) \ Uset`. -/
@[expose] def Wset (S : IRState I) : Finset V := S.undecided \ S.Uset

/-- Remaining uncovered edges `E \ T`. -/
@[expose] noncomputable def remEdges (S : IRState I) : Finset (Set V) := I.edgeFinset \ S.T

/-- Tight edges in `T` assigned to vertex `v`. -/
@[expose] def ownedBy (S : IRState I) (v : V) : Finset (Set V) :=
  S.T.filter fun e ↦ S.owner e = some v

/-- Undecided vertices incident to edge `e`: `e \ D`. -/
@[expose] noncomputable def incUndec (S : IRState I) (e : Set V) : Finset V := by
  classical exact S.undecided.filter fun v ↦ v ∈ e

/-- Decided vertices incident to edge `e`: `e ∩ D`. -/
@[expose] noncomputable def incDec (S : IRState I) (e : Set V) : Finset V := by
  classical exact S.D.filter fun v ↦ v ∈ e

/-- Remaining uncovered edges incident to vertex `v`: `δ(v) \ T`. -/
@[expose] noncomputable def remInc (S : IRState I) (v : V) : Finset (Set V) := by
  classical exact S.remEdges.filter fun e ↦ v ∈ e

/-- Active `(edge, vertex)` pairs `(e, v)` with `e ∈ E \ T`, `v ∈ e`, and `v ∈ V \ D`. -/
@[expose] noncomputable def activePairs (S : IRState I) : Finset (Set V × V) := by
  classical exact (S.remEdges ×ˢ S.undecided).filter fun p ↦ p.2 ∈ p.1

/-- Total fixed objective cost `∑_{v ∈ D} w_v xBar_v`. -/
@[expose] def fixedCost (S : IRState I) : ℝ :=
  ∑ v ∈ S.D, I.weight v * (S.xBar v : ℝ)

/-- Fractional objective `∑_{v ∈ V \ D} w_v x_v` of the dynamic `LP-IR`. -/
@[expose] def fracObj (S : IRState I) (x : V → ℝ) : ℝ :=
  ∑ v ∈ S.undecided, I.weight v * x v

theorem undecided_eq_sdiff (S : IRState I) : S.undecided = Finset.univ \ S.D :=
  rfl

theorem mem_undecided {S : IRState I} {v : V} : v ∈ S.undecided ↔ v ∉ S.D := by
  simp [undecided]

theorem Wset_eq_sdiff (S : IRState I) : S.Wset = S.undecided \ S.Uset :=
  rfl

theorem mem_Wset {S : IRState I} {v : V} : v ∈ S.Wset ↔ v ∈ S.undecided ∧ v ∉ S.Uset := by
  simp [Wset]

omit [DecidableEq V] in
theorem remEdges_eq_sdiff (S : IRState I) : S.remEdges = I.edgeFinset \ S.T :=
  rfl

omit [DecidableEq V] in
theorem mem_remEdges {S : IRState I} {e : Set V} :
    e ∈ S.remEdges ↔ e ∈ I.edgeFinset ∧ e ∉ S.T := by
  simp [remEdges]

omit [Fintype V] in
theorem ownedBy_eq_filter (S : IRState I) (v : V) :
    S.ownedBy v = S.T.filter fun e ↦ S.owner e = some v :=
  rfl

omit [Fintype V] in
theorem mem_ownedBy {S : IRState I} {v : V} {e : Set V} :
    e ∈ S.ownedBy v ↔ e ∈ S.T ∧ S.owner e = some v := by
  simp [ownedBy]

omit [Fintype V] [DecidableEq V] in
theorem fixedCost_eq_sum (S : IRState I) :
    S.fixedCost = ∑ v ∈ S.D, I.weight v * (S.xBar v : ℝ) :=
  rfl

theorem fracObj_eq_sum (S : IRState I) (x : V → ℝ) :
    S.fracObj x = ∑ v ∈ S.undecided, I.weight v * x v :=
  rfl

theorem incUndec_subset (S : IRState I) (e : Set V) : S.incUndec e ⊆ S.undecided := by
  classical exact Finset.filter_subset _ _

omit [Fintype V] [DecidableEq V] in
theorem incDec_subset (S : IRState I) (e : Set V) : S.incDec e ⊆ S.D := by
  classical exact Finset.filter_subset _ _

omit [DecidableEq V] in
theorem remInc_subset (S : IRState I) (v : V) : S.remInc v ⊆ S.remEdges := by
  classical exact Finset.filter_subset _ _

theorem mem_incUndec {S : IRState I} {e : Set V} {v : V} :
    v ∈ S.incUndec e ↔ v ∈ S.undecided ∧ v ∈ e := by
  classical simp [incUndec]

omit [Fintype V] [DecidableEq V] in
theorem mem_incDec {S : IRState I} {e : Set V} {v : V} :
    v ∈ S.incDec e ↔ v ∈ S.D ∧ v ∈ e := by
  classical simp [incDec]

omit [DecidableEq V] in
theorem mem_remInc {S : IRState I} {v : V} {e : Set V} :
    e ∈ S.remInc v ↔ e ∈ S.remEdges ∧ v ∈ e := by
  classical simp [remInc]

theorem sum_incUndec (S : IRState I) (e : Set V) (f : V → ℝ) [DecidablePred (· ∈ e)] :
    ∑ v ∈ S.incUndec e, f v = ∑ v ∈ S.undecided, if v ∈ e then f v else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v; simp [mem_incUndec]

omit [Fintype V] [DecidableEq V] in
theorem sum_incDec (S : IRState I) (e : Set V) (f : V → ℝ) [DecidablePred (· ∈ e)] :
    ∑ v ∈ S.incDec e, f v = ∑ v ∈ S.D, if v ∈ e then f v else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v; simp [mem_incDec]

omit [DecidableEq V] in
theorem sum_remInc (S : IRState I) (v : V) (f : Set V → ℝ) [DecidablePred fun e : Set V ↦ v ∈ e] :
    ∑ e ∈ S.remInc v, f e = ∑ e ∈ S.remEdges, if v ∈ e then f e else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e; simp [mem_remInc]

theorem mem_activePairs {S : IRState I} {p : Set V × V} :
    p ∈ S.activePairs ↔ p.1 ∈ S.remEdges ∧ p.2 ∈ p.1 ∧ p.2 ∈ S.undecided := by
  classical
  simp only [activePairs, Finset.mem_filter, Finset.mem_product]
  tauto

theorem undecided_eq_union {S : IRState I} (hU : S.Uset ⊆ S.undecided) :
    S.Uset ∪ S.Wset = S.undecided := by
  rw [Wset, Finset.union_sdiff_of_subset hU]

theorem disjoint_Uset_Wset (S : IRState I) : Disjoint S.Uset S.Wset :=
  Finset.disjoint_sdiff

theorem card_undecided_eq {S : IRState I} (hU : S.Uset ⊆ S.undecided) :
    S.undecided.card = S.Uset.card + S.Wset.card := by
  rw [← undecided_eq_union hU, Finset.card_union_of_disjoint (disjoint_Uset_Wset S)]

/-- Structural invariants preserved throughout Algorithm 1. -/
structure Valid (I : CPVCInstance V ω) (isHard : Bool) (S : IRState I) : Prop where
  Uset_sub : S.Uset ⊆ S.undecided
  T_sub : S.T ⊆ I.edgeFinset
  owner_mem : ∀ e ∈ S.T, ∃ v ∈ e, S.owner e = some v
  owner_not_W : ∀ e ∈ S.T, ∀ v, S.owner e = some v → v ∉ S.Wset
  owned_card_le : ∀ v : V, (S.ownedBy v).card ≤ I.cap v
  xBar_le_one : isHard = true → ∀ v ∈ S.D, S.xBar v ≤ 1
  owned_zero_of_xBar_zero : ∀ v ∈ S.D, S.xBar v = 0 → S.ownedBy v = ∅
  yBar_nonneg : ∀ e v, 0 ≤ S.yBar e v
  yBar_zero_outside : ∀ e v, (e ∉ I.H.edgeSet ∨ v ∉ e ∨ v ∉ S.D) → S.yBar e v = 0
  yBar_le_invF : ∀ e ∈ S.remEdges, ∀ v ∈ S.D, S.yBar e v ≤ (I.rank : ℝ)⁻¹
  yBar_le_xBar : ∀ e ∈ S.remEdges, ∀ v ∈ S.D, S.yBar e v ≤ (S.xBar v : ℝ)
  yBar_cap : ∀ v ∈ S.D,
    ∑ e ∈ S.remEdges, S.yBar e v ≤
      ((I.cap v - (S.ownedBy v).card : ℕ) : ℝ) * (S.xBar v : ℝ)

/-- Feasibility of `(x, y)` for the dynamic linear program `LP-IR(S)` (`main.tex:413-425`).
When `hasBox = true` (normal iterations), enforces `1/f ≤ x_u` on `Uset` and `0 ≤ x_w ≤ 1/f` on
`Wset`; when `hasBox = false` (initial LP), enforces only `0 ≤ x_v` on all `v ∈ V \ D`. -/
structure IsLPIRFeasibleGen (I : CPVCInstance V ω) (isHard hasBox : Bool) (S : IRState I)
    (x : V → ℝ) (y : Set V → V → ℝ) : Prop where
  edge_cov : ∀ e ∈ S.remEdges,
    ∑ v ∈ S.incUndec e, y e v ≤ 1 - ∑ v ∈ S.incDec e, S.yBar e v
  group_cov : ∀ g : Fin ω,
    (I.req g : ℝ) - ((I.groupEdges g ∩ S.T).card : ℝ) -
      ∑ e ∈ I.groupEdges g \ S.T, ∑ v ∈ S.incDec e, S.yBar e v ≤
      ∑ e ∈ I.groupEdges g \ S.T, ∑ v ∈ S.incUndec e, y e v
  coupling : ∀ e ∈ S.remEdges, ∀ v ∈ S.undecided, v ∈ e → y e v ≤ x v
  cap : ∀ v ∈ S.undecided,
    ∑ e ∈ S.remInc v, y e v ≤ ((I.cap v - (S.ownedBy v).card : ℕ) : ℝ) * x v
  x_nonneg : ∀ v ∈ S.undecided, 0 ≤ x v
  x_lb_U : hasBox = true → ∀ u ∈ S.Uset, (I.rank : ℝ)⁻¹ ≤ x u
  x_ub_W : hasBox = true → ∀ w ∈ S.Wset, x w ≤ (I.rank : ℝ)⁻¹
  x_ub_hard : isHard = true → ∀ v ∈ S.undecided, x v ≤ 1
  y_nonneg : ∀ e ∈ S.remEdges, ∀ v ∈ S.undecided, v ∈ e → 0 ≤ y e v

/-- Standard dynamic `LP-IR(S)` feasibility (`hasBox = true`). -/
abbrev IsLPIRFeasible (I : CPVCInstance V ω) (isHard : Bool) (S : IRState I)
    (x : V → ℝ) (y : Set V → V → ℝ) : Prop :=
  S.IsLPIRFeasibleGen I isHard true x y

/-- Termination condition of Algorithm 1 (`main.tex:463`):
no zero-valued undecided vertices (`Z = ∅`), no boundary vertices (`U_= = ∅`), and no tight
edge `y*_{e,u} = x*_u` for `u ∈ U`. -/
structure IsTerminating (I : CPVCInstance V ω) (S : IRState I)
    (x : V → ℝ) (y : Set V → V → ℝ) : Prop where
  no_zero : ∀ v ∈ S.undecided, x v ≠ 0
  no_boundary : ∀ v ∈ S.undecided, x v ≠ (I.rank : ℝ)⁻¹
  no_tight_edge : ∀ u ∈ S.undecided, (I.rank : ℝ)⁻¹ ≤ x u →
    ∀ e ∈ S.remEdges, u ∈ e → y e u ≠ x u

end IRState

/-! ### Part 2: Matrix Realization and Optimal Extreme Points -/

section MatrixLP

variable {I : CPVCInstance V ω}

/-- Variable index type of `LP-IR(S)`: `x_v` for `v ∈ V \ D`, and `y_{e,v}` for `(e, v)` active. -/
abbrev IRVar (I : CPVCInstance V ω) (S : IRState I) :=
  {v : V // v ∈ S.undecided} ⊕ {p : Set V × V // p ∈ S.activePairs}

/-- Constraint row index type of `LP-IR(S)`. -/
inductive IRRow (I : CPVCInstance V ω) (S : IRState I) (isHard hasBox : Bool) where
  | edgeCov (e : {e : Set V // e ∈ S.remEdges})
  | groupCov (g : Fin ω)
  | coupling (p : {p : Set V × V // p ∈ S.activePairs})
  | cap (v : {v : V // v ∈ S.undecided})
  | xLB (v : {v : V // v ∈ S.undecided})
  | xUB_W (w : {w : V // w ∈ S.Wset}) (hb : hasBox = true)
  | xUB_hard (v : {v : V // v ∈ S.undecided}) (hh : isHard = true)
  | yNN (p : {p : Set V × V // p ∈ S.activePairs})

/-- Explicit equivalence establishing finiteness of `IRRow`. -/
def irRowEquiv (I : CPVCInstance V ω) (S : IRState I) (isHard hasBox : Bool) :
    IRRow I S isHard hasBox ≃
      {e : Set V // e ∈ S.remEdges} ⊕ Fin ω ⊕ {p : Set V × V // p ∈ S.activePairs} ⊕
        {v : V // v ∈ S.undecided} ⊕ {v : V // v ∈ S.undecided} ⊕
        (PLift (hasBox = true) × {w : V // w ∈ S.Wset}) ⊕
        (PLift (isHard = true) × {v : V // v ∈ S.undecided}) ⊕
        {p : Set V × V // p ∈ S.activePairs} where
  toFun
    | .edgeCov e => Sum.inl e
    | .groupCov g => Sum.inr (Sum.inl g)
    | .coupling p => Sum.inr (Sum.inr (Sum.inl p))
    | .cap v => Sum.inr (Sum.inr (Sum.inr (Sum.inl v)))
    | .xLB v => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl v))))
    | .xUB_W w hb =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨hb⟩, w))))))
    | .xUB_hard v hh =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨hh⟩, v)))))))
    | .yNN p =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))))
  invFun
    | Sum.inl e => .edgeCov e
    | Sum.inr (Sum.inl g) => .groupCov g
    | Sum.inr (Sum.inr (Sum.inl p)) => .coupling p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl v))) => .cap v
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl v)))) => .xLB v
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨hb⟩, w)))))) => .xUB_W w hb
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨hh⟩, v))))))) =>
        .xUB_hard v hh
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))))) => .yNN p
  left_inv r := by cases r <;> rfl
  right_inv x := by
    rcases x with e | g | p | v | v | ⟨⟨hb⟩, w⟩ | ⟨⟨hh⟩, v⟩ | p <;> rfl

noncomputable instance instFintypeIRRow (I : CPVCInstance V ω) (S : IRState I)
    (isHard hasBox : Bool) : Fintype (IRRow I S isHard hasBox) := by
  classical exact Fintype.ofEquiv _ (irRowEquiv I S isHard hasBox).symm

/-- Constraint matrix `A` of `LP-IR(S)`. -/
noncomputable def irMatrix (I : CPVCInstance V ω) (S : IRState I) (isHard hasBox : Bool) :
    Matrix (IRRow I S isHard hasBox) (IRVar I S) ℝ := by
  classical
  exact Matrix.of fun r c ↦
    match r, c with
    | .edgeCov e, Sum.inr p => if p.1.1 = e.1 then 1 else 0
    | .groupCov g, Sum.inr p => if I.group p.1.1 = g then -1 else 0
    | .coupling p, Sum.inl v => if p.1.2 = v.1 then -1 else 0
    | .coupling p, Sum.inr q => if q = p then 1 else 0
    | .cap v, Sum.inl u => if u = v then -((I.cap v.1 - (S.ownedBy v.1).card : ℕ) : ℝ) else 0
    | .cap v, Sum.inr p => if p.1.2 = v.1 then 1 else 0
    | .xLB v, Sum.inl u => if u = v then -1 else 0
    | .xUB_W w _, Sum.inl u => if u.1 = w.1 then 1 else 0
    | .xUB_hard v _, Sum.inl u => if u = v then 1 else 0
    | .yNN p, Sum.inr q => if q = p then -1 else 0
    | _, _ => 0

/-- Right-hand side vector `b` of `LP-IR(S)`. -/
@[expose] noncomputable def irRhs (I : CPVCInstance V ω) (S : IRState I) (isHard hasBox : Bool) :
    IRRow I S isHard hasBox → ℝ := by
  classical
  exact fun r ↦
    match r with
    | .edgeCov e => 1 - ∑ v ∈ S.incDec e.1, S.yBar e.1 v
    | .groupCov g =>
        -((I.req g : ℝ) - ((I.groupEdges g ∩ S.T).card : ℝ) -
          ∑ e ∈ I.groupEdges g \ S.T, ∑ v ∈ S.incDec e, S.yBar e v)
    | .coupling _ => 0
    | .cap _ => 0
    | .xLB v => if hasBox = true ∧ v.1 ∈ S.Uset then -((I.rank : ℝ)⁻¹) else 0
    | .xUB_W _ _ => (I.rank : ℝ)⁻¹
    | .xUB_hard _ _ => 1
    | .yNN _ => 0

@[simp]
theorem irRhs_edgeCov (S : IRState I) (isHard hasBox : Bool) (e : {e // e ∈ S.remEdges}) :
    irRhs I S isHard hasBox (.edgeCov e) = 1 - ∑ v ∈ S.incDec e.1, S.yBar e.1 v := by
  classical rfl

@[simp]
theorem irRhs_groupCov (S : IRState I) (isHard hasBox : Bool) (g : Fin ω) :
    irRhs I S isHard hasBox (.groupCov g) =
      -((I.req g : ℝ) - ((I.groupEdges g ∩ S.T).card : ℝ) -
        ∑ e ∈ I.groupEdges g \ S.T, ∑ v ∈ S.incDec e, S.yBar e v) := by
  classical rfl

@[simp]
theorem irRhs_coupling (S : IRState I) (isHard hasBox : Bool) (p : {p // p ∈ S.activePairs}) :
    irRhs I S isHard hasBox (.coupling p) = 0 := by
  classical rfl

@[simp]
theorem irRhs_cap (S : IRState I) (isHard hasBox : Bool) (v : {v // v ∈ S.undecided}) :
    irRhs I S isHard hasBox (.cap v) = 0 := by
  classical rfl

@[simp]
theorem irRhs_xLB (S : IRState I) (isHard hasBox : Bool) (v : {v // v ∈ S.undecided}) :
    irRhs I S isHard hasBox (.xLB v) =
      if hasBox = true ∧ v.1 ∈ S.Uset then -((I.rank : ℝ)⁻¹) else 0 := by
  classical rfl

@[simp]
theorem irRhs_xUB_W (S : IRState I) (isHard hasBox : Bool) (w : {w // w ∈ S.Wset})
    (hb : hasBox = true) :
    irRhs I S isHard hasBox (.xUB_W w hb) = (I.rank : ℝ)⁻¹ := by
  classical rfl

@[simp]
theorem irRhs_xUB_hard (S : IRState I) (isHard hasBox : Bool) (v : {v // v ∈ S.undecided})
    (hh : isHard = true) :
    irRhs I S isHard hasBox (.xUB_hard v hh) = 1 := by
  classical rfl

@[simp]
theorem irRhs_yNN (S : IRState I) (isHard hasBox : Bool) (p : {p // p ∈ S.activePairs}) :
    irRhs I S isHard hasBox (.yNN p) = 0 := by
  classical rfl

/-- Objective vector `c` of `LP-IR(S)`. -/
@[expose] noncomputable def irObj (I : CPVCInstance V ω) (S : IRState I) : IRVar I S → ℝ
  | Sum.inl v => I.weight v.1
  | Sum.inr _ => 0

/-- Decode the `x`-coordinates of `z : IRVar I S → ℝ` (zero on decided vertices `S.D`). -/
@[expose] noncomputable def decodeX (S : IRState I) (z : IRVar I S → ℝ) (v : V) : ℝ :=
  if h : v ∈ S.undecided then z (Sum.inl ⟨v, h⟩) else 0

/-- Decode the `y`-coordinates of `z : IRVar I S → ℝ` (zero outside `S.activePairs`). -/
@[expose] noncomputable def decodeY (S : IRState I) (z : IRVar I S → ℝ) (e : Set V)
    (v : V) : ℝ := by
  classical exact if h : (e, v) ∈ S.activePairs then z (Sum.inr ⟨(e, v), h⟩) else 0

theorem decodeX_of_mem {S : IRState I} {z : IRVar I S → ℝ} {v : V} (hv : v ∈ S.undecided) :
    decodeX S z v = z (Sum.inl ⟨v, hv⟩) :=
  dite_eq_left hv

theorem decodeX_of_notMem {S : IRState I} {z : IRVar I S → ℝ} {v : V} (hv : v ∉ S.undecided) :
    decodeX S z v = 0 :=
  dite_eq_right hv

theorem decodeY_of_mem {S : IRState I} {z : IRVar I S → ℝ} {e : Set V} {v : V}
    (hp : (e, v) ∈ S.activePairs) :
    decodeY S z e v = z (Sum.inr ⟨(e, v), hp⟩) := by
  classical exact dite_eq_left hp

theorem decodeY_of_notMem {S : IRState I} {z : IRVar I S → ℝ} {e : Set V} {v : V}
    (hp : (e, v) ∉ S.activePairs) :
    decodeY S z e v = 0 := by
  classical exact dite_eq_right hp

/-- Encode `(x, y)` into a vector `IRVar I S → ℝ`. -/
def encodeVar (S : IRState I) (x : V → ℝ) (y : Set V → V → ℝ) : IRVar I S → ℝ
  | Sum.inl v => x v.1
  | Sum.inr p => y p.1.1 p.1.2

theorem irObj_dotProduct (S : IRState I) (z : IRVar I S → ℝ) :
    irObj I S ⬝ᵥ z = S.fracObj (decodeX S z) := by
  classical
  simp only [dotProduct, Fintype.sum_sum_type, irObj, zero_mul, Finset.sum_const_zero, add_zero,
    IRState.fracObj, decodeX]
  rw [← Finset.sum_attach S.undecided]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [dite_eq_left v.2]

theorem irObj_dotProduct_encode (S : IRState I) (x : V → ℝ) (y : Set V → V → ℝ) :
    irObj I S ⬝ᵥ encodeVar S x y = S.fracObj x := by
  classical
  simp only [dotProduct, Fintype.sum_sum_type, irObj, encodeVar, zero_mul, Finset.sum_const_zero,
    add_zero, IRState.fracObj]
  exact Finset.sum_coe_sort S.undecided (fun v ↦ I.weight v * x v)

theorem irMatrix_mulVec_edgeCov (S : IRState I) (isHard hasBox : Bool) (z : IRVar I S → ℝ)
    (e : {e : Set V // e ∈ S.remEdges}) :
    (irMatrix I S isHard hasBox *ᵥ z) (.edgeCov e) =
      ∑ v ∈ S.incUndec e.1, decodeY S z e.1 v := by
  classical
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, irMatrix, Matrix.of_apply, zero_mul,
    Finset.sum_const_zero, zero_add]
  have hL : ∑ p : {p : Set V × V // p ∈ S.activePairs},
      (if p.1.1 = e.1 then (1 : ℝ) else 0) * z (Sum.inr p) =
      ∑ p ∈ Finset.univ.filter (fun p : {p // p ∈ S.activePairs} ↦ p.1.1 = e.1), z (Sum.inr p) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
  rw [hL]
  refine Finset.sum_bij (fun p _ ↦ p.1.2) ?_ ?_ ?_ ?_
  · intro p hp
    have hpe : p.1.1 = e.1 := (Finset.mem_filter.1 hp).2
    have hact := IRState.mem_activePairs.1 p.2
    exact IRState.mem_incUndec.2 ⟨hact.2.2, hpe ▸ hact.2.1⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.1.1 = e.1 := (Finset.mem_filter.1 hp₁).2
    have h2 : p₂.1.1 = e.1 := (Finset.mem_filter.1 hp₂).2
    exact Subtype.ext (Prod.ext (h1.trans h2.symm) heq)
  · intro v hv
    rw [IRState.mem_incUndec] at hv
    have hp : (e.1, v) ∈ S.activePairs := IRState.mem_activePairs.2 ⟨e.2, hv.2, hv.1⟩
    exact ⟨⟨(e.1, v), hp⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro p hp
    have hpe : p.1.1 = e.1 := (Finset.mem_filter.1 hp).2
    have hact : (e.1, p.1.2) ∈ S.activePairs := (Prod.ext hpe rfl : p.1 = (e.1, p.1.2)) ▸ p.2
    simp only [decodeY, dite_eq_left hact]
    exact congrArg (fun q ↦ z (Sum.inr q)) (Subtype.ext (Prod.ext hpe rfl))

theorem irMatrix_mulVec_groupCov (S : IRState I) (isHard hasBox : Bool) (z : IRVar I S → ℝ)
    (g : Fin ω) :
    (irMatrix I S isHard hasBox *ᵥ z) (.groupCov g) =
      -(∑ e ∈ I.groupEdges g \ S.T, ∑ v ∈ S.incUndec e, decodeY S z e v) := by
  classical
  have hedge (e : Set V) (he : e ∈ S.remEdges) :
      ∑ v ∈ S.incUndec e, decodeY S z e v =
        ∑ p : {p : Set V × V // p ∈ S.activePairs},
          (if p.1.1 = e then (1 : ℝ) else 0) * z (Sum.inr p) := by
    have h := irMatrix_mulVec_edgeCov S isHard hasBox z ⟨e, he⟩
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, irMatrix, Matrix.of_apply, zero_mul,
      Finset.sum_const_zero, zero_add] at h
    exact h.symm
  have hsum_R : ∑ e ∈ I.groupEdges g \ S.T, ∑ v ∈ S.incUndec e, decodeY S z e v =
      ∑ p : {p : Set V × V // p ∈ S.activePairs},
        (if I.group p.1.1 = g then (1 : ℝ) else 0) * z (Sum.inr p) := by
    calc ∑ e ∈ I.groupEdges g \ S.T, ∑ v ∈ S.incUndec e, decodeY S z e v
        = ∑ e ∈ I.groupEdges g \ S.T, ∑ p : {p : Set V × V // p ∈ S.activePairs},
            (if p.1.1 = e then (1 : ℝ) else 0) * z (Sum.inr p) :=
          Finset.sum_congr rfl fun e he ↦ hedge e (by
            rw [Finset.mem_sdiff] at he
            exact Finset.mem_sdiff.2 ⟨I.mem_edgeFinset.2 (I.mem_groupEdges.1 he.1).1, he.2⟩)
      _ = ∑ p : {p : Set V × V // p ∈ S.activePairs},
            (∑ e ∈ I.groupEdges g \ S.T, if p.1.1 = e then (1 : ℝ) else 0) * z (Sum.inr p) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ p : {p : Set V × V // p ∈ S.activePairs},
            (if I.group p.1.1 = g then (1 : ℝ) else 0) * z (Sum.inr p) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          congr 1
          have hrem := Finset.mem_sdiff.1 (IRState.mem_activePairs.1 p.2).1
          by_cases hg : I.group p.1.1 = g
          · rw [ite_eq_left hg, Finset.sum_eq_single p.1.1]
            · simp
            · intro e _ hne; simp [Ne.symm hne]
            · intro hnot
              exact absurd (Finset.mem_sdiff.2
                ⟨I.mem_groupEdges.2 ⟨I.mem_edgeFinset.1 hrem.1, hg⟩, hrem.2⟩) hnot
          · rw [ite_eq_right hg]
            refine Finset.sum_eq_zero fun e he ↦ ?_
            have hne : p.1.1 ≠ e :=
              fun h ↦ hg (h ▸ (I.mem_groupEdges.1 (Finset.mem_sdiff.1 he).1).2)
            simp [hne]
  rw [hsum_R]
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, irMatrix, Matrix.of_apply, zero_mul,
    Finset.sum_const_zero, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring

theorem irMatrix_mulVec_coupling (S : IRState I) (isHard hasBox : Bool) (z : IRVar I S → ℝ)
    (p : {p : Set V × V // p ∈ S.activePairs}) :
    (irMatrix I S isHard hasBox *ᵥ z) (.coupling p) =
      decodeY S z p.1.1 p.1.2 - decodeX S z p.1.2 := by
  classical
  have hv_mem : p.1.2 ∈ S.undecided := (IRState.mem_activePairs.1 p.2).2.2
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, irMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (⟨p.1.2, hv_mem⟩ : {v : V // v ∈ S.undecided})
      (fun u _ hu ↦ by
        have hne : p.1.2 ≠ u.1 := fun h ↦ hu (Subtype.ext h.symm)
        simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single p
      (fun q _ hq ↦ by simp [hq])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, neg_one_mul, one_mul, decodeY, decodeX, p.2, hv_mem, dite_eq_left]
  ring

theorem irMatrix_mulVec_cap (S : IRState I) (isHard hasBox : Bool) (z : IRVar I S → ℝ)
    (v : {v : V // v ∈ S.undecided}) :
    (irMatrix I S isHard hasBox *ᵥ z) (.cap v) =
      (∑ e ∈ S.remInc v.1, decodeY S z e v.1) -
        ((I.cap v.1 - (S.ownedBy v.1).card : ℕ) : ℝ) * decodeX S z v.1 := by
  classical
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, irMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single v
      (fun u _ hu ↦ by simp [hu])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hR : ∑ p : {p : Set V × V // p ∈ S.activePairs},
      (if p.1.2 = v.1 then (1 : ℝ) else 0) * z (Sum.inr p) =
      ∑ e ∈ S.remInc v.1, decodeY S z e v.1 := by
    have h1 : ∑ p : {p : Set V × V // p ∈ S.activePairs},
        (if p.1.2 = v.1 then (1 : ℝ) else 0) * z (Sum.inr p) =
        ∑ p ∈ Finset.univ.filter (fun p : {p // p ∈ S.activePairs} ↦ p.1.2 = v.1),
          z (Sum.inr p) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
    rw [h1]
    refine Finset.sum_bij (fun p _ ↦ p.1.1) ?_ ?_ ?_ ?_
    · intro p hp
      have hpv : p.1.2 = v.1 := (Finset.mem_filter.1 hp).2
      have hact := IRState.mem_activePairs.1 p.2
      exact IRState.mem_remInc.2 ⟨hact.1, hpv ▸ hact.2.1⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1.2 = v.1 := (Finset.mem_filter.1 hp₁).2
      have h2 : p₂.1.2 = v.1 := (Finset.mem_filter.1 hp₂).2
      exact Subtype.ext (Prod.ext heq (h1.trans h2.symm))
    · intro e he
      rw [IRState.mem_remInc] at he
      have hp : (e, v.1) ∈ S.activePairs := IRState.mem_activePairs.2 ⟨he.1, he.2, v.2⟩
      exact ⟨⟨(e, v.1), hp⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro p hp
      have hpv : p.1.2 = v.1 := (Finset.mem_filter.1 hp).2
      have hact : (p.1.1, v.1) ∈ S.activePairs := (Prod.ext rfl hpv : p.1 = (p.1.1, v.1)) ▸ p.2
      simp only [decodeY, dite_eq_left hact]
      exact congrArg (fun q ↦ z (Sum.inr q)) (Subtype.ext (Prod.ext rfl hpv))
  rw [hR]
  simp only [↓reduceIte, decodeX, dite_eq_left v.2]
  ring

theorem irMatrix_mulVec_xLB (S : IRState I) (isHard hasBox : Bool) (z : IRVar I S → ℝ)
    (v : {v : V // v ∈ S.undecided}) :
    (irMatrix I S isHard hasBox *ᵥ z) (.xLB v) = -z (Sum.inl v) := by
  classical
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, irMatrix, Matrix.of_apply, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single v (fun u _ hu ↦ by simp [hu]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

theorem irMatrix_mulVec_xUB_W (S : IRState I) (isHard hasBox : Bool) (z : IRVar I S → ℝ)
    (w : {w : V // w ∈ S.Wset}) (hb : hasBox = true) :
    (irMatrix I S isHard hasBox *ᵥ z) (.xUB_W w hb) = decodeX S z w.1 := by
  classical
  have hw_und : w.1 ∈ S.undecided := (Finset.mem_sdiff.1 w.2).1
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, irMatrix, Matrix.of_apply, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single (⟨w.1, hw_und⟩ : {v : V // v ∈ S.undecided})
      (fun u _ hu ↦ by
        have hne : u.1 ≠ w.1 := fun h ↦ hu (Subtype.ext h)
        simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [decodeX, hw_und]

theorem irMatrix_mulVec_xUB_hard (S : IRState I) (isHard hasBox : Bool) (z : IRVar I S → ℝ)
    (v : {v : V // v ∈ S.undecided}) (hh : isHard = true) :
    (irMatrix I S isHard hasBox *ᵥ z) (.xUB_hard v hh) = decodeX S z v.1 := by
  classical
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, irMatrix, Matrix.of_apply, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single v (fun u _ hu ↦ by simp [hu]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [decodeX, v.2]

theorem irMatrix_mulVec_yNN (S : IRState I) (isHard hasBox : Bool) (z : IRVar I S → ℝ)
    (p : {p : Set V × V // p ∈ S.activePairs}) :
    (irMatrix I S isHard hasBox *ᵥ z) (.yNN p) = -z (Sum.inr p) := by
  classical
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, irMatrix, Matrix.of_apply, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- Equivalence between matrix feasibility `irMatrix *ᵥ z ≤ irRhs` and `S.IsLPIRFeasibleGen`. -/
theorem irMatrix_mulVec_le_iff (S : IRState I) (isHard hasBox : Bool) (hU : S.Uset ⊆ S.undecided)
    (z : IRVar I S → ℝ) :
    irMatrix I S isHard hasBox *ᵥ z ≤ irRhs I S isHard hasBox ↔
      S.IsLPIRFeasibleGen I isHard hasBox (decodeX S z) (decodeY S z) := by
  classical
  constructor
  · intro hz
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      simpa [irMatrix_mulVec_edgeCov, irRhs] using hz (.edgeCov ⟨e, he⟩)
    · intro g
      have hg := hz (.groupCov g)
      rw [irMatrix_mulVec_groupCov] at hg
      dsimp only [irRhs] at hg
      linarith
    · intro e he v hv hve
      have hp : (e, v) ∈ S.activePairs := IRState.mem_activePairs.2 ⟨he, hve, hv⟩
      have hc := hz (.coupling ⟨(e, v), hp⟩)
      rw [irMatrix_mulVec_coupling] at hc
      dsimp only [irRhs] at hc
      linarith
    · intro v hv
      have hc := hz (.cap ⟨v, hv⟩)
      rw [irMatrix_mulVec_cap] at hc
      dsimp only [irRhs] at hc
      linarith
    · intro v hv
      have hlb := hz (.xLB ⟨v, hv⟩)
      rw [irMatrix_mulVec_xLB] at hlb
      dsimp only [irRhs] at hlb
      simp only [decodeX, dite_eq_left hv]
      split_ifs at hlb with h
      · have hinv : (0 : ℝ) ≤ (I.rank : ℝ)⁻¹ := by positivity
        linarith
      · linarith
    · intro hb u hu
      have hlb := hz (.xLB ⟨u, hU hu⟩)
      rw [irMatrix_mulVec_xLB] at hlb
      simp only [irRhs, hb, hu, and_self, ↓reduceIte, neg_le_neg_iff] at hlb
      simpa [decodeX, hU hu] using hlb
    · intro hb w hw
      have hub := hz (.xUB_W ⟨w, hw⟩ hb)
      rwa [irMatrix_mulVec_xUB_W] at hub
    · intro hh v hv
      have hub := hz (.xUB_hard ⟨v, hv⟩ hh)
      rwa [irMatrix_mulVec_xUB_hard] at hub
    · intro e he v hv hve
      have hp : (e, v) ∈ S.activePairs := IRState.mem_activePairs.2 ⟨he, hve, hv⟩
      have hnn := hz (.yNN ⟨(e, v), hp⟩)
      rw [irMatrix_mulVec_yNN] at hnn
      simp only [irRhs, neg_nonpos] at hnn
      simpa [decodeY, hp] using hnn
  · intro hF r
    cases r with
    | edgeCov e =>
      rw [irMatrix_mulVec_edgeCov]; exact hF.edge_cov e.1 e.2
    | groupCov g =>
      rw [irMatrix_mulVec_groupCov]; dsimp only [irRhs]; linarith [hF.group_cov g]
    | coupling p =>
      rw [irMatrix_mulVec_coupling]; dsimp only [irRhs]
      have hact := IRState.mem_activePairs.1 p.2
      linarith [hF.coupling p.1.1 hact.1 p.1.2 hact.2.2 hact.2.1]
    | cap v =>
      rw [irMatrix_mulVec_cap]; dsimp only [irRhs]; linarith [hF.cap v.1 v.2]
    | xLB v =>
      rw [irMatrix_mulVec_xLB]; dsimp only [irRhs]
      split_ifs with h
      · rw [neg_le_neg_iff]
        simpa [decodeX, v.2] using hF.x_lb_U h.1 v.1 h.2
      · rw [neg_nonpos]
        simpa [decodeX, v.2] using hF.x_nonneg v.1 v.2
    | xUB_W w hb =>
      rw [irMatrix_mulVec_xUB_W]; exact hF.x_ub_W hb w.1 w.2
    | xUB_hard v hh =>
      rw [irMatrix_mulVec_xUB_hard]; exact hF.x_ub_hard hh v.1 v.2
    | yNN p =>
      rw [irMatrix_mulVec_yNN]; dsimp only [irRhs, neg_nonpos]
      have hact := IRState.mem_activePairs.1 p.2
      have hnn := hF.y_nonneg p.1.1 hact.1 p.1.2 hact.2.2 hact.2.1
      simpa [decodeY, p.2] using hnn

private theorem irMatrix_lineFree (S : IRState I) (isHard hasBox : Bool) :
    ∀ z : IRVar I S → ℝ, irMatrix I S isHard hasBox *ᵥ z = 0 → z = 0 := by
  intro z hz
  ext c
  cases c with
  | inl v =>
    have h0 := congrFun hz (.xLB v)
    rw [irMatrix_mulVec_xLB, Pi.zero_apply] at h0
    simp only [Pi.zero_apply]
    linarith
  | inr p =>
    have h0 := congrFun hz (.yNN p)
    rw [irMatrix_mulVec_yNN, Pi.zero_apply] at h0
    simp only [Pi.zero_apply]
    linarith

private theorem decodeX_encodeVar (S : IRState I) (x : V → ℝ) (y : Set V → V → ℝ)
    {v : V} (hv : v ∈ S.undecided) : decodeX S (encodeVar S x y) v = x v := by
  simp [decodeX, encodeVar, hv]

private theorem decodeY_encodeVar (S : IRState I) (x : V → ℝ) (y : Set V → V → ℝ)
    {e : Set V} {v : V} (he : e ∈ S.remEdges) (hv : v ∈ S.undecided) (hve : v ∈ e) :
    decodeY S (encodeVar S x y) e v = y e v := by
  have hp : (e, v) ∈ S.activePairs := IRState.mem_activePairs.2 ⟨he, hve, hv⟩
  simp [decodeY, encodeVar, hp]

private theorem isLPIRFeasibleGen_decode_encode {isHard hasBox : Bool} {S : IRState I}
    (hU : S.Uset ⊆ S.undecided) {x : V → ℝ} {y : Set V → V → ℝ}
    (hF : S.IsLPIRFeasibleGen I isHard hasBox x y) :
    S.IsLPIRFeasibleGen I isHard hasBox
      (decodeX S (encodeVar S x y)) (decodeY S (encodeVar S x y)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    have hsum : ∑ v ∈ S.incUndec e, decodeY S (encodeVar S x y) e v =
        ∑ v ∈ S.incUndec e, y e v :=
      Finset.sum_congr rfl fun v hv ↦ by
        rw [IRState.mem_incUndec] at hv
        exact decodeY_encodeVar S x y he hv.1 hv.2
    rw [hsum]; exact hF.edge_cov e he
  · intro g
    have hsum : ∑ e ∈ I.groupEdges g \ S.T, ∑ v ∈ S.incUndec e, decodeY S (encodeVar S x y) e v =
        ∑ e ∈ I.groupEdges g \ S.T, ∑ v ∈ S.incUndec e, y e v :=
      Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun v hv ↦ by
        rw [Finset.mem_sdiff] at he; rw [IRState.mem_incUndec] at hv
        exact decodeY_encodeVar S x y
          (Finset.mem_sdiff.2 ⟨I.mem_edgeFinset.2 (I.mem_groupEdges.1 he.1).1, he.2⟩) hv.1 hv.2
    rw [hsum]; exact hF.group_cov g
  · intro e he v hv hve
    rw [decodeY_encodeVar S x y he hv hve, decodeX_encodeVar S x y hv]
    exact hF.coupling e he v hv hve
  · intro v hv
    have hsum : ∑ e ∈ S.remInc v, decodeY S (encodeVar S x y) e v =
        ∑ e ∈ S.remInc v, y e v :=
      Finset.sum_congr rfl fun e he ↦ by
        rw [IRState.mem_remInc] at he
        exact decodeY_encodeVar S x y he.1 hv he.2
    rw [hsum, decodeX_encodeVar S x y hv]; exact hF.cap v hv
  · intro v hv
    rw [decodeX_encodeVar S x y hv]; exact hF.x_nonneg v hv
  · intro hb u hu
    rw [decodeX_encodeVar S x y (hU hu)]; exact hF.x_lb_U hb u hu
  · intro hb w hw
    rw [decodeX_encodeVar S x y (Finset.mem_sdiff.1 hw).1]; exact hF.x_ub_W hb w hw
  · intro hh v hv
    rw [decodeX_encodeVar S x y hv]; exact hF.x_ub_hard hh v hv
  · intro e he v hv hve
    rw [decodeY_encodeVar S x y he hv hve]; exact hF.y_nonneg e he v hv hve

/-- Every feasible dynamic `LP-IR(S)` (with or without `1/f` split box bounds) attains its minimum
at a basic feasible vertex `zOpt`. -/
theorem exists_opt_vertex_LPIRGen (S : IRState I) (isHard hasBox : Bool)
    (hU : S.Uset ⊆ S.undecided) (hFeas : ∃ x y, S.IsLPIRFeasibleGen I isHard hasBox x y) :
    ∃ zOpt : IRVar I S → ℝ,
      Matrix.IsVertex (irMatrix I S isHard hasBox) (irRhs I S isHard hasBox) zOpt ∧
      S.IsLPIRFeasibleGen I isHard hasBox (decodeX S zOpt) (decodeY S zOpt) ∧
      ∀ x y, S.IsLPIRFeasibleGen I isHard hasBox x y →
        S.fracObj (decodeX S zOpt) ≤ S.fracObj x := by
  classical
  obtain ⟨x₀, y₀, hF₀⟩ := hFeas
  have hP : ∃ z, irMatrix I S isHard hasBox *ᵥ z ≤ irRhs I S isHard hasBox :=
    ⟨encodeVar S x₀ y₀, (irMatrix_mulVec_le_iff S isHard hasBox hU _).2
      (isLPIRFeasibleGen_decode_encode hU hF₀)⟩
  have hbdd : BddBelow ((irObj I S ⬝ᵥ ·) ''
      {z | irMatrix I S isHard hasBox *ᵥ z ≤ irRhs I S isHard hasBox}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [irObj_dotProduct]
    have hFz := (irMatrix_mulVec_le_iff S isHard hasBox hU z).1 hz
    exact Finset.sum_nonneg fun v hv ↦ mul_nonneg (I.weight_nonneg v) (hFz.x_nonneg v hv)
  obtain ⟨zOpt, hvtx, _, hopt⟩ := exists_min_vertex_of_lineFree
    (irMatrix I S isHard hasBox) (irRhs I S isHard hasBox) (irObj I S) hP hbdd
    (irMatrix_lineFree S isHard hasBox)
  refine ⟨zOpt, hvtx, (irMatrix_mulVec_le_iff S isHard hasBox hU zOpt).1
    (Matrix.isVertex_iff.1 hvtx).1, fun x y hF ↦ ?_⟩
  have hle := hopt (encodeVar S x y)
    ((irMatrix_mulVec_le_iff S isHard hasBox hU _).2 (isLPIRFeasibleGen_decode_encode hU hF))
  rwa [irObj_dotProduct, irObj_dotProduct_encode] at hle

/-- Every feasible dynamic `LP-IR(S)` (`hasBox = true`) attains its minimum at a basic feasible
vertex `zOpt`. -/
theorem exists_opt_vertex_LPIR (S : IRState I) (isHard : Bool) (hV : S.Valid I isHard)
    (hFeas : ∃ x y, S.IsLPIRFeasible I isHard x y) :
    ∃ zOpt : IRVar I S → ℝ,
      Matrix.IsVertex (irMatrix I S isHard true) (irRhs I S isHard true) zOpt ∧
      S.IsLPIRFeasible I isHard (decodeX S zOpt) (decodeY S zOpt) ∧
      ∀ x y, S.IsLPIRFeasible I isHard x y → S.fracObj (decodeX S zOpt) ≤ S.fracObj x :=
  exists_opt_vertex_LPIRGen S isHard true hV.Uset_sub hFeas

omit [DecidableEq V] in
/-- Unconditional existence of an optimal fractional solution to the initial LP (with optional
forbidden set `D₀` and optional hard bound `isHard`), obtained directly from
`exists_opt_vertex_LPIRGen` with `hasBox = false`. -/
theorem exists_opt_initialLP (I : CPVCInstance V ω) (D₀ : Finset V) (isHard : Bool)
    (hFeas : ∃ x y, I.IsFracFeasible x y ∧ (∀ v ∈ D₀, x v = 0) ∧
      (isHard = true → ∀ v, x v ≤ 1)) :
    ∃ xOpt yOpt,
      I.IsFracFeasible xOpt yOpt ∧
      (∀ v ∈ D₀, xOpt v = 0) ∧
      (isHard = true → ∀ v, xOpt v ≤ 1) ∧
      ∀ x y, I.IsFracFeasible x y → (∀ v ∈ D₀, x v = 0) → (isHard = true → ∀ v, x v ≤ 1) →
        I.fracCost xOpt ≤ I.fracCost x := by
  classical
  let S : IRState I :=
    { D := D₀, Uset := ∅, T := ∅, owner := fun _ ↦ none, xBar := fun _ ↦ 0, yBar := fun _ _ ↦ 0 }
  have htoLP (x : V → ℝ) (y : Set V → V → ℝ)
      (hF : I.IsFracFeasible x y) (hD0 : ∀ v ∈ D₀, x v = 0)
      (hH : isHard = true → ∀ v, x v ≤ 1) :
      S.IsLPIRFeasibleGen I isHard false x y ∧ S.fracObj x = I.fracCost x := by
    have hy0_D0 (e : Set V) (he : e ∈ I.H.edgeSet) (v : V) (hv : v ∈ D₀) : y e v = 0 := by
      by_cases hve : v ∈ e
      · exact le_antisymm ((hF.y_le_x e he v hve).trans (hD0 v hv).le) (hF.y_nonneg e v)
      · exact hF.y_zero e v (Or.inr hve)
    constructor
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        have heE : e ∈ I.H.edgeSet :=
          I.mem_edgeFinset.1 (by simpa [S, IRState.remEdges] using he)
        simp only [S, Finset.sum_const_zero, sub_zero]
        exact (Finset.sum_le_univ_sum_of_nonneg fun v ↦ hF.y_nonneg e v).trans
          (hF.edge_sum_le e heE)
      · intro g
        simp only [S, Finset.inter_empty, Finset.card_empty, Nat.cast_zero, sub_zero,
          Finset.sdiff_empty, Finset.sum_const_zero]
        have hsum : ∑ e ∈ I.groupEdges g, ∑ v ∈ S.incUndec e, y e v =
            ∑ e ∈ I.groupEdges g, ∑ v : V, y e v :=
          Finset.sum_congr rfl fun e he ↦ by
            refine Finset.sum_subset (Finset.subset_univ _) fun v _ hnot ↦ ?_
            by_cases hve : v ∈ e
            · have hvD : v ∈ D₀ := by
                by_contra h
                exact hnot (IRState.mem_incUndec.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩, hve⟩)
              exact hy0_D0 e (I.mem_groupEdges.1 he).1 v hvD
            · exact hF.y_zero e v (Or.inr hve)
        rw [hsum]; exact hF.group_cov g
      · intro e he v _ hve
        exact hF.y_le_x e (I.mem_edgeFinset.1 (by simpa [S, IRState.remEdges] using he)) v hve
      · intro v _
        have hsub : S.remInc v ⊆ I.edgeFinset := by
          intro e he
          have he' := (IRState.mem_remInc.1 he).1
          simpa [S, IRState.remEdges] using he'
        have hown : (S.ownedBy v).card = 0 := by simp [S, IRState.ownedBy]
        rw [hown, Nat.sub_zero]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hF.y_nonneg e v).trans
          (hF.cap_le v)
      · intro v _; exact hF.x_nonneg v
      · intro h; cases h
      · intro h; cases h
      · intro hh v _; exact hH hh v
      · intro e _ v _ _; exact hF.y_nonneg e v
    · simp only [IRState.fracObj, IRState.undecided, CPVCInstance.fracCost_eq_sum, S]
      exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ by
        have hvD : v ∈ D₀ := by
          by_contra h; exact hv (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩)
        simp [hD0 v hvD]
  obtain ⟨x₀, y₀, hF₀, hD₀, hH₀⟩ := hFeas
  obtain ⟨zOpt, _, hFz, hopt⟩ := exists_opt_vertex_LPIRGen S isHard false (Finset.empty_subset _)
    ⟨x₀, y₀, (htoLP x₀ y₀ hF₀ hD₀ hH₀).1⟩
  have hdec_feas : I.IsFracFeasible (decodeX S zOpt) (decodeY S zOpt) ∧
      (∀ v ∈ D₀, decodeX S zOpt v = 0) ∧ (isHard = true → ∀ v, decodeX S zOpt v ≤ 1) := by
    have hx_nn : ∀ v, 0 ≤ decodeX S zOpt v := fun v ↦ by
      by_cases hv : v ∈ S.undecided
      · exact hFz.x_nonneg v hv
      · simp [decodeX, hv]
    have hy_nn : ∀ e v, 0 ≤ decodeY S zOpt e v := fun e v ↦ by
      by_cases hp : (e, v) ∈ S.activePairs
      · have hact := IRState.mem_activePairs.1 hp
        exact hFz.y_nonneg e hact.1 v hact.2.2 hact.2.1
      · simp [decodeY, hp]
    have hy_zero : ∀ e v, (e ∉ I.H.edgeSet ∨ v ∉ e) → decodeY S zOpt e v = 0 := by
      intro e v hor
      have hnot : (e, v) ∉ S.activePairs := by
        rw [IRState.mem_activePairs]; rintro ⟨he, hve, _⟩
        rcases hor with h | h
        · exact h (I.mem_edgeFinset.1 (by simpa [S, IRState.remEdges] using he))
        · exact h hve
      simp [decodeY, hnot]
    refine ⟨⟨hx_nn, hy_nn, hy_zero, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro e he
      have heRem : e ∈ S.remEdges := by simpa [S, IRState.remEdges] using I.mem_edgeFinset.2 he
      have hsum : ∑ v : V, decodeY S zOpt e v = ∑ v ∈ S.incUndec e, decodeY S zOpt e v :=
        (Finset.sum_subset (Finset.subset_univ _) fun v _ hnot ↦ by
          have hnotP : (e, v) ∉ S.activePairs := fun hp ↦ by
            have hact := IRState.mem_activePairs.1 hp
            exact hnot (IRState.mem_incUndec.2 ⟨hact.2.2, hact.2.1⟩)
          simp [decodeY, hnotP]).symm
      rw [hsum]
      simpa [S] using hFz.edge_cov e heRem
    · intro g
      have hST : S.T = ∅ := rfl
      have hsum : ∑ e ∈ I.groupEdges g, ∑ v : V, decodeY S zOpt e v =
          ∑ e ∈ I.groupEdges g \ S.T, ∑ v ∈ S.incUndec e, decodeY S zOpt e v := by
        rw [hST, Finset.sdiff_empty]
        refine Finset.sum_congr rfl fun e _ ↦
          (Finset.sum_subset (Finset.subset_univ _) fun v _ hnot ↦ by
            have hnotP : (e, v) ∉ S.activePairs := fun hp ↦ by
              have hact := IRState.mem_activePairs.1 hp
              exact hnot (IRState.mem_incUndec.2 ⟨hact.2.2, hact.2.1⟩)
            simp [decodeY, hnotP]).symm
      rw [hsum]
      simpa [S] using hFz.group_cov g
    · intro v
      by_cases hv : v ∈ S.undecided
      · have hsum : ∑ e ∈ I.edgeFinset, decodeY S zOpt e v =
            ∑ e ∈ S.remInc v, decodeY S zOpt e v := by
          have hsub : S.remInc v ⊆ I.edgeFinset := fun e he ↦ by
            have := (IRState.mem_remInc.1 he).1; simpa [S, IRState.remEdges] using this
          refine (Finset.sum_subset hsub fun e he hnot ↦ ?_).symm
          have hnotP : (e, v) ∉ S.activePairs := fun hp ↦ by
            have hact := IRState.mem_activePairs.1 hp
            exact hnot (IRState.mem_remInc.2 ⟨hact.1, hact.2.1⟩)
          simp [decodeY, hnotP]
        rw [hsum]
        simpa [S, IRState.ownedBy] using hFz.cap v hv
      · have hsum0 : ∑ e ∈ I.edgeFinset, decodeY S zOpt e v = 0 :=
          Finset.sum_eq_zero fun e _ ↦ by
            have hnotP : (e, v) ∉ S.activePairs := fun hp ↦ hv (IRState.mem_activePairs.1 hp).2.2
            simp [decodeY, hnotP]
        simp [hsum0, decodeX, hv]
    · intro e he v hve
      by_cases hv : v ∈ S.undecided
      · exact hFz.coupling e (by simpa [S, IRState.remEdges] using I.mem_edgeFinset.2 he) v hv hve
      · have hnotP : (e, v) ∉ S.activePairs := fun hp ↦ hv (IRState.mem_activePairs.1 hp).2.2
        simp [decodeY, decodeX, hnotP, hv]
    · intro v hv
      have hnot : v ∉ S.undecided := fun h ↦ (Finset.mem_sdiff.1 h).2 hv
      simp [decodeX, hnot]
    · intro hh v
      by_cases hv : v ∈ S.undecided
      · exact hFz.x_ub_hard hh v hv
      · simp [decodeX, hv]
  refine ⟨decodeX S zOpt, decodeY S zOpt, hdec_feas.1, hdec_feas.2.1, hdec_feas.2.2,
    fun x y hF hD hH ↦ ?_⟩
  have hobj_z : S.fracObj (decodeX S zOpt) = I.fracCost (decodeX S zOpt) :=
    (htoLP _ _ hdec_feas.1 hdec_feas.2.1 hdec_feas.2.2).2
  rw [← hobj_z, ← (htoLP x y hF hD hH).2]
  exact hopt x y (htoLP x y hF hD hH).1

end MatrixLP

end IterativeRounding

end Papers.arxiv_2512_17844
