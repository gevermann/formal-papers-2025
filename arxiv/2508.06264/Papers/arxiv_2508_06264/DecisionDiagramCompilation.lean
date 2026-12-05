module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randal E. Bryant, "Numerical Considerations
   in Weighted Model Counting", arXiv:2508.06264 (v1), https://arxiv.org/abs/2508.06264v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Bool.AlgebraicDecisionDiagram.Basic
public import Papers.arxiv_2508_06264.WmcPrecisionBounds

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Free and Ordered Binary Decision Diagram Compilation to Decision-DNNF (`arXiv:2508.06264v1`)

Formalizes the compilation of Free Binary Decision Diagrams (FBDDs, Wegener 2000) and Ordered
Binary Decision Diagrams (OBDDs, Bryant 1986) into decision-DNNF and smooth d-DNNF formulas, the
linear-in-$n$ DAG size-expansion bound under smoothing, and the resulting Equation (6) decimal
digit-precision guarantees for weighted model counting (`\label{sect:ddnnf}`, lines 463--464 and
812--818 of `arXiv:2508.06264v1`) on `AlgebraicDecisionDiagram`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_06264.IsReadOnceBDD`,
  `Papers.arxiv_2508_06264.isReadOnceBDD_of_isOrdered`,
  `Papers.arxiv_2508_06264.HasTrueLeaf`,
  `Papers.arxiv_2508_06264.eval_eq_false_of_not_hasTrueLeaf`,
  `Papers.arxiv_2508_06264.IsZeroCollapsed`,
  `Papers.arxiv_2508_06264.isZeroCollapsed_of_isReduced`,
  `Papers.arxiv_2508_06264.HasNoDoubleTrueBranch`,
  `Papers.arxiv_2508_06264.hasNoDoubleTrueBranch_of_isReduced`.
- `Papers.arxiv_2508_06264.bddToDecisionDNNF`,
  `Papers.arxiv_2508_06264.nnfVars_bddToDecisionDNNF_subset`,
  `Papers.arxiv_2508_06264.eval_bddToDecisionDNNF`,
  `Papers.arxiv_2508_06264.isDecisionDNNF_bddToDecisionDNNF_of_isReadOnceBDD`,
  `Papers.arxiv_2508_06264.isDecisionDNNF_bddToDecisionDNNF`,
  `Papers.arxiv_2508_06264.isDDNNF_bddToDecisionDNNF`,
  `Papers.arxiv_2508_06264.dagSize_bddToDecisionDNNF_le`.
- `Papers.arxiv_2508_06264.bddToSmoothFormula`,
  `Papers.arxiv_2508_06264.eval_bddToSmoothFormula`,
  `Papers.arxiv_2508_06264.isSmooth_bddToSmoothFormula`,
  `Papers.arxiv_2508_06264.nnfVars_bddToSmoothFormula`,
  `Papers.arxiv_2508_06264.isDecomposable_bddToSmoothFormula`,
  `Papers.arxiv_2508_06264.isDeterministic_bddToSmoothFormula`,
  `Papers.arxiv_2508_06264.bddWMC`,
  `Papers.arxiv_2508_06264.wmc_bddToSmoothFormula`,
  `Papers.arxiv_2508_06264.dagSize_bddToSmoothFormula_le`,
  `Papers.arxiv_2508_06264.dagSize_bddToSmoothFormula_le_mul_bdd_dagSize`,
  `Papers.arxiv_2508_06264.decimalPrecision_fbdd_rescaled_ge`,
  `Papers.arxiv_2508_06264.decimalPrecision_bdd_rescaled_ge`,
  `Papers.arxiv_2508_06264.decimalPrecision_fbdd_unrescaled_ge`,
  `Papers.arxiv_2508_06264.decimalPrecision_bdd_unrescaled_ge`,
  `Papers.arxiv_2508_06264.exists_reduced_bdd_smooth_ddnnf_witness`,
  `Papers.arxiv_2508_06264.exists_reduced_implication_bdd_witness`.

## Source correspondence

From `wmc-arxiv.tex` (`arXiv:2508.06264v1`):
- Section 2 (`\label{sect:background:boolean}`, lines 463--464): linear-in-$n$ smoothing of
  decision-DNNF formulas compiled from ordered/read-once decision diagrams (`bddToSmoothFormula`,
  `dagSize_bddToSmoothFormula_le`, `dagSize_bddToSmoothFormula_le_mul_bdd_dagSize`).
- Section 4.4 (`\label{sect:ddnnf}`, lines 809--818): translation of all satisfiable non-leaf
  FBDDs (`IsReadOnceBDD`, `IsZeroCollapsed`, `HasNoDoubleTrueBranch`) and reduced OBDDs
  (`IsOrdered`, `IsReduced`, `hasNoDoubleTrueBranch_of_isReduced`) into smooth decision-DNNF
  (`bddToDecisionDNNF`, `isDecisionDNNF_bddToDecisionDNNF`, `isDDNNF_bddToDecisionDNNF`,
  `exists_reduced_bdd_smooth_ddnnf_witness`, `exists_reduced_implication_bdd_witness`),
  preserving weighted model counts (`wmc_bddToSmoothFormula`) and inheriting Equation (6)
  precision bounds (`decimalPrecision_fbdd_rescaled_ge`,
  `decimalPrecision_bdd_rescaled_ge`, `decimalPrecision_fbdd_unrescaled_ge`,
  `decimalPrecision_bdd_unrescaled_ge`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_06264

open PaperLib
open BooleanCircuit FloatingPoint NumericalAnalysis AlgebraicDecisionDiagram

/-! ### Free Binary Decision Diagrams (`IsReadOnceBDD`), Ordered BDDs, and leaf invariants -/

/-- Read-once predicate characterizing Free Binary Decision Diagrams (FBDDs): on every
root-to-leaf path, no decision variable is tested more than once. -/
def IsReadOnceBDD {V : Type*} [DecidableEq V] : AlgebraicDecisionDiagram V Bool → Prop
  | .leaf _ => True
  | .branch v lo hi => v ∉ lo.vars ∧ v ∉ hi.vars ∧ IsReadOnceBDD lo ∧ IsReadOnceBDD hi

/-- Definitional unfolding lemma for `IsReadOnceBDD`. -/
lemma isReadOnceBDD_def {V : Type*} [DecidableEq V] (D : AlgebraicDecisionDiagram V Bool) :
    IsReadOnceBDD D ↔ match D with
      | .leaf _ => True
      | .branch v lo hi => v ∉ lo.vars ∧ v ∉ hi.vars ∧ IsReadOnceBDD lo ∧ IsReadOnceBDD hi := by
  cases D <;> rfl

/-- Every terminal leaf satisfies `IsReadOnceBDD`. -/
@[simp] lemma isReadOnceBDD_leaf {V : Type*} [DecidableEq V] (b : Bool) :
    IsReadOnceBDD (.leaf b : AlgebraicDecisionDiagram V Bool) := trivial

/-- A branch node satisfies `IsReadOnceBDD` iff its root variable is absent from both children and
both children satisfy `IsReadOnceBDD`. -/
@[simp, grind =] lemma isReadOnceBDD_branch {V : Type*} [DecidableEq V]
    (v : V) (lo hi : AlgebraicDecisionDiagram V Bool) :
    IsReadOnceBDD (.branch v lo hi) ↔
      v ∉ lo.vars ∧ v ∉ hi.vars ∧ IsReadOnceBDD lo ∧ IsReadOnceBDD hi := Iff.rfl

/-- Every Ordered Binary Decision Diagram (OBDD) is a Free Binary Decision Diagram
(`IsReadOnceBDD`), since strict variable ordering `AllVarsGt v` excludes `v` from both children. -/
theorem isReadOnceBDD_of_isOrdered {V : Type*} [LinearOrder V]
    {D : AlgebraicDecisionDiagram V Bool} (h : D.IsOrdered) : IsReadOnceBDD D := by
  induction D with
  | leaf _ => trivial
  | branch v lo hi ih_lo ih_hi =>
    rw [isOrdered_branch] at h
    rw [isReadOnceBDD_branch]
    refine ⟨?_, ?_, ih_lo h.2.2.1, ih_hi h.2.2.2⟩
    · intro hv
      exact (lt_irrefl v) ((allVarsGt_iff_forall_mem_vars v lo).mp h.1 v hv)
    · intro hv
      exact (lt_irrefl v) ((allVarsGt_iff_forall_mem_vars v hi).mp h.2.1 v hv)

/-- Predicate stating that at least one terminal leaf reachable in `D` has value `true`. -/
def HasTrueLeaf {V : Type*} : AlgebraicDecisionDiagram V Bool → Prop
  | .leaf b => b = true
  | .branch _ lo hi => HasTrueLeaf lo ∨ HasTrueLeaf hi

/-- Definitional unfolding lemma for `HasTrueLeaf`. -/
lemma hasTrueLeaf_def {V : Type*} (D : AlgebraicDecisionDiagram V Bool) :
    HasTrueLeaf D ↔ match D with
      | .leaf b => b = true
      | .branch _ lo hi => HasTrueLeaf lo ∨ HasTrueLeaf hi := by
  cases D <;> rfl

/-- A leaf node has a `true` leaf iff its terminal Boolean value is `true`. -/
@[simp, grind =] lemma hasTrueLeaf_leaf {V : Type*} (b : Bool) :
    HasTrueLeaf (.leaf b : AlgebraicDecisionDiagram V Bool) ↔ b = true := Iff.rfl

/-- A branch node has a `true` leaf iff either its `false`-child or `true`-child does. -/
@[simp, grind =] lemma hasTrueLeaf_branch {V : Type*}
    (v : V) (lo hi : AlgebraicDecisionDiagram V Bool) :
    HasTrueLeaf (.branch v lo hi) ↔ HasTrueLeaf lo ∨ HasTrueLeaf hi := Iff.rfl

/-- Structural decidability of `HasTrueLeaf`. -/
instance instDecidableHasTrueLeaf {V : Type*} :
    (D : AlgebraicDecisionDiagram V Bool) → Decidable (HasTrueLeaf D)
  | .leaf b => inferInstanceAs (Decidable (b = true))
  | .branch _ lo hi => by
    have := instDecidableHasTrueLeaf lo
    have := instDecidableHasTrueLeaf hi
    exact inferInstanceAs (Decidable (HasTrueLeaf lo ∨ HasTrueLeaf hi))

/-- Any diagram with no reachable `true` leaf evaluates to `false` on every assignment. -/
theorem eval_eq_false_of_not_hasTrueLeaf {V : Type*} {D : AlgebraicDecisionDiagram V Bool}
    (h : ¬ HasTrueLeaf D) (α : V → Bool) : D.eval α = false := by
  induction D with
  | leaf b =>
    simp only [hasTrueLeaf_leaf, Bool.not_eq_true] at h
    exact h
  | branch _ lo hi ih_lo ih_hi =>
    simp only [hasTrueLeaf_branch, not_or] at h
    simp only [eval_branch, ih_lo h.1, ih_hi h.2, ite_self]

/-- Predicate ensuring every unsatisfiable child subdiagram in `D` is collapsed to `leaf false`. -/
def IsZeroCollapsed {V : Type*} : AlgebraicDecisionDiagram V Bool → Prop
  | .leaf _ => True
  | .branch _ lo hi =>
    (¬ HasTrueLeaf lo → lo = .leaf false) ∧
    (¬ HasTrueLeaf hi → hi = .leaf false) ∧
    IsZeroCollapsed lo ∧ IsZeroCollapsed hi

/-- Definitional unfolding lemma for `IsZeroCollapsed`. -/
lemma isZeroCollapsed_def {V : Type*} (D : AlgebraicDecisionDiagram V Bool) :
    IsZeroCollapsed D ↔ match D with
      | .leaf _ => True
      | .branch _ lo hi =>
        (¬ HasTrueLeaf lo → lo = .leaf false) ∧
        (¬ HasTrueLeaf hi → hi = .leaf false) ∧
        IsZeroCollapsed lo ∧ IsZeroCollapsed hi := by
  cases D <;> rfl

/-- Every leaf satisfies `IsZeroCollapsed`. -/
@[simp] lemma isZeroCollapsed_leaf {V : Type*} (b : Bool) :
    IsZeroCollapsed (.leaf b : AlgebraicDecisionDiagram V Bool) := trivial

/-- Branch characterization of `IsZeroCollapsed`. -/
@[simp, grind =] lemma isZeroCollapsed_branch {V : Type*}
    (v : V) (lo hi : AlgebraicDecisionDiagram V Bool) :
    IsZeroCollapsed (.branch v lo hi) ↔
      (¬ HasTrueLeaf lo → lo = .leaf false) ∧
      (¬ HasTrueLeaf hi → hi = .leaf false) ∧
      IsZeroCollapsed lo ∧ IsZeroCollapsed hi := Iff.rfl

/-- Every reduced ordered diagram has all unsatisfiable subdiagrams collapsed to `leaf false`. -/
theorem isZeroCollapsed_of_isReduced {V : Type*} [LinearOrder V]
    {D : AlgebraicDecisionDiagram V Bool} (h : D.IsReduced) : IsZeroCollapsed D := by
  induction D with
  | leaf _ => trivial
  | branch _ lo hi ih_lo ih_hi =>
    rw [isReduced_branch] at h
    rw [isZeroCollapsed_branch]
    refine ⟨?_, ?_, ih_lo h.2.2.2.1, ih_hi h.2.2.2.2⟩
    · intro hlo
      exact eq_of_isReduced_of_eval_eq h.2.2.2.1 (isReduced_leaf false)
        (eval_eq_false_of_not_hasTrueLeaf hlo)
    · intro hhi
      exact eq_of_isReduced_of_eval_eq h.2.2.2.2 (isReduced_leaf false)
        (eval_eq_false_of_not_hasTrueLeaf hhi)

/-- Predicate stating that no branch node in `D` has both children equal to `leaf true`. -/
def HasNoDoubleTrueBranch {V : Type*} : AlgebraicDecisionDiagram V Bool → Prop
  | .leaf _ => True
  | .branch _ lo hi =>
    ¬ (lo = .leaf true ∧ hi = .leaf true) ∧
    HasNoDoubleTrueBranch lo ∧ HasNoDoubleTrueBranch hi

/-- Definitional unfolding lemma for `HasNoDoubleTrueBranch`. -/
lemma hasNoDoubleTrueBranch_def {V : Type*} (D : AlgebraicDecisionDiagram V Bool) :
    HasNoDoubleTrueBranch D ↔ match D with
      | .leaf _ => True
      | .branch _ lo hi =>
        ¬ (lo = .leaf true ∧ hi = .leaf true) ∧
        HasNoDoubleTrueBranch lo ∧ HasNoDoubleTrueBranch hi := by
  cases D <;> rfl

/-- Every leaf satisfies `HasNoDoubleTrueBranch`. -/
@[simp] lemma hasNoDoubleTrueBranch_leaf {V : Type*} (b : Bool) :
    HasNoDoubleTrueBranch (.leaf b : AlgebraicDecisionDiagram V Bool) := trivial

/-- Branch characterization of `HasNoDoubleTrueBranch`. -/
@[simp, grind =] lemma hasNoDoubleTrueBranch_branch {V : Type*}
    (v : V) (lo hi : AlgebraicDecisionDiagram V Bool) :
    HasNoDoubleTrueBranch (.branch v lo hi) ↔
      ¬ (lo = .leaf true ∧ hi = .leaf true) ∧
      HasNoDoubleTrueBranch lo ∧ HasNoDoubleTrueBranch hi := Iff.rfl

/-- Every reduced ordered diagram has no branch node with both children equal to `leaf true`,
since `IsReduced` requires `lo ≠ hi`. -/
theorem hasNoDoubleTrueBranch_of_isReduced {V : Type*} [LT V]
    {D : AlgebraicDecisionDiagram V Bool} (h : D.IsReduced) : HasNoDoubleTrueBranch D := by
  induction D with
  | leaf _ => trivial
  | branch _ lo hi ih_lo ih_hi =>
    rw [isReduced_branch] at h
    rw [hasNoDoubleTrueBranch_branch]
    refine ⟨?_, ih_lo h.2.2.2.1, ih_hi h.2.2.2.2⟩
    rintro ⟨rfl, hhi⟩
    exact h.1 hhi.symm

/-! ### Direct compilation of satisfiable FBDDs and OBDDs to `IsDecisionDNNF` -/

/-- Direct compilation of a Boolean decision diagram `D` into an `NNFFormula X`:
- terminal `leaf _` maps to `.const true` (reached only at a leaf root or unsatisfiable branch);
- `branch v (leaf false) (leaf true)` maps to `.posVar v`;
- `branch v (leaf true) (leaf false)` maps to `.negVar v`;
- `branch v lo hi` with `¬ HasTrueLeaf lo` maps to `.inf (.posVar v) (bddToDecisionDNNF hi)`;
- `branch v lo hi` with `¬ HasTrueLeaf hi` maps to `.inf (.negVar v) (bddToDecisionDNNF lo)`;
- `branch v (leaf true) hi` (with `HasTrueLeaf hi`) maps to
  `.sup (.negVar v) (.inf (.posVar v) (bddToDecisionDNNF hi))`;
- `branch v lo (leaf true)` (with `HasTrueLeaf lo` and `lo ≠ leaf true`) maps to
  `.sup (.posVar v) (.inf (.negVar v) (bddToDecisionDNNF lo))`;
- otherwise `branch v lo hi` maps to the Shannon decision node
  `(v ∧ bddToDecisionDNNF hi) ∨ (¬v ∧ bddToDecisionDNNF lo)`. -/
noncomputable def bddToDecisionDNNF {X : Type*} [DecidableEq X] :
    AlgebraicDecisionDiagram X Bool → NNFFormula X
  | .leaf _ => .const true
  | .branch v lo hi =>
    if lo = .leaf false ∧ hi = .leaf true then .posVar v
    else if lo = .leaf true ∧ hi = .leaf false then .negVar v
    else if ¬ HasTrueLeaf lo then .inf (.posVar v) (bddToDecisionDNNF hi)
    else if ¬ HasTrueLeaf hi then .inf (.negVar v) (bddToDecisionDNNF lo)
    else if lo = .leaf true then .sup (.negVar v) (.inf (.posVar v) (bddToDecisionDNNF hi))
    else if hi = .leaf true then .sup (.posVar v) (.inf (.negVar v) (bddToDecisionDNNF lo))
    else .sup (.inf (.posVar v) (bddToDecisionDNNF hi)) (.inf (.negVar v) (bddToDecisionDNNF lo))

/-- Definitional unfolding lemma for `bddToDecisionDNNF`. -/
lemma bddToDecisionDNNF_def {X : Type*} [DecidableEq X]
    (D : AlgebraicDecisionDiagram X Bool) :
    bddToDecisionDNNF D = match D with
      | .leaf _ => .const true
      | .branch v lo hi =>
        if lo = .leaf false ∧ hi = .leaf true then .posVar v
        else if lo = .leaf true ∧ hi = .leaf false then .negVar v
        else if ¬ HasTrueLeaf lo then .inf (.posVar v) (bddToDecisionDNNF hi)
        else if ¬ HasTrueLeaf hi then .inf (.negVar v) (bddToDecisionDNNF lo)
        else if lo = .leaf true then .sup (.negVar v) (.inf (.posVar v) (bddToDecisionDNNF hi))
        else if hi = .leaf true then .sup (.posVar v) (.inf (.negVar v) (bddToDecisionDNNF lo))
        else .sup (.inf (.posVar v) (bddToDecisionDNNF hi))
          (.inf (.negVar v) (bddToDecisionDNNF lo)) := by
  cases D <;> rfl

/-- Compilation of a terminal leaf produces `.const true`. -/
@[simp] lemma bddToDecisionDNNF_leaf {X : Type*} [DecidableEq X] (b : Bool) :
    bddToDecisionDNNF (.leaf b : AlgebraicDecisionDiagram X Bool) = .const true := by
  rw [bddToDecisionDNNF_def]

/-- Compilation of a branch node unfolds to the seven-case Shannon decision translation. -/
lemma bddToDecisionDNNF_branch {X : Type*} [DecidableEq X]
    (v : X) (lo hi : AlgebraicDecisionDiagram X Bool) :
    bddToDecisionDNNF (.branch v lo hi) =
      if lo = .leaf false ∧ hi = .leaf true then .posVar v
      else if lo = .leaf true ∧ hi = .leaf false then .negVar v
      else if ¬ HasTrueLeaf lo then .inf (.posVar v) (bddToDecisionDNNF hi)
      else if ¬ HasTrueLeaf hi then .inf (.negVar v) (bddToDecisionDNNF lo)
      else if lo = .leaf true then .sup (.negVar v) (.inf (.posVar v) (bddToDecisionDNNF hi))
      else if hi = .leaf true then .sup (.posVar v) (.inf (.negVar v) (bddToDecisionDNNF lo))
      else .sup (.inf (.posVar v) (bddToDecisionDNNF hi))
        (.inf (.negVar v) (bddToDecisionDNNF lo)) := by
  rw [bddToDecisionDNNF_def]

private lemma bddToDecisionDNNF_branch_of_pos {X : Type*} [DecidableEq X] (v : X)
    {lo hi : AlgebraicDecisionDiagram X Bool} (h1 : lo = .leaf false ∧ hi = .leaf true) :
    bddToDecisionDNNF (.branch v lo hi) = .posVar v := by
  rw [bddToDecisionDNNF_branch, ite_eq_left_iff.mpr fun h => absurd h1 h]

private lemma bddToDecisionDNNF_branch_of_neg {X : Type*} [DecidableEq X] (v : X)
    {lo hi : AlgebraicDecisionDiagram X Bool} (h1 : ¬(lo = .leaf false ∧ hi = .leaf true))
    (h2 : lo = .leaf true ∧ hi = .leaf false) :
    bddToDecisionDNNF (.branch v lo hi) = .negVar v := by
  rw [bddToDecisionDNNF_branch, ite_eq_right_iff.mpr (fun h => absurd h h1),
    ite_eq_left_iff.mpr fun h => absurd h2 h]

private lemma bddToDecisionDNNF_branch_of_not_lo {X : Type*} [DecidableEq X] (v : X)
    {lo hi : AlgebraicDecisionDiagram X Bool} (h1 : ¬(lo = .leaf false ∧ hi = .leaf true))
    (h2 : ¬(lo = .leaf true ∧ hi = .leaf false)) (hlo : ¬ HasTrueLeaf lo) :
    bddToDecisionDNNF (.branch v lo hi) = .inf (.posVar v) (bddToDecisionDNNF hi) := by
  rw [bddToDecisionDNNF_branch, ite_eq_right_iff.mpr (fun h => absurd h h1),
    ite_eq_right_iff.mpr (fun h => absurd h h2), ite_eq_left_iff.mpr fun h => absurd hlo h]

private lemma bddToDecisionDNNF_branch_of_not_hi {X : Type*} [DecidableEq X] (v : X)
    {lo hi : AlgebraicDecisionDiagram X Bool} (h1 : ¬(lo = .leaf false ∧ hi = .leaf true))
    (h2 : ¬(lo = .leaf true ∧ hi = .leaf false)) (hlo : HasTrueLeaf lo) (hhi : ¬ HasTrueLeaf hi) :
    bddToDecisionDNNF (.branch v lo hi) = .inf (.negVar v) (bddToDecisionDNNF lo) := by
  rw [bddToDecisionDNNF_branch, ite_eq_right_iff.mpr (fun h => absurd h h1),
    ite_eq_right_iff.mpr (fun h => absurd h h2), ite_eq_right_iff.mpr (fun h => absurd hlo h),
    ite_eq_left_iff.mpr fun h => absurd hhi h]

private lemma bddToDecisionDNNF_branch_of_lo_true {X : Type*} [DecidableEq X] (v : X)
    {lo hi : AlgebraicDecisionDiagram X Bool} (h1 : ¬(lo = .leaf false ∧ hi = .leaf true))
    (h2 : ¬(lo = .leaf true ∧ hi = .leaf false)) (hlo : HasTrueLeaf lo) (hhi : HasTrueLeaf hi)
    (hlo_t : lo = .leaf true) :
    bddToDecisionDNNF (.branch v lo hi) =
      .sup (.negVar v) (.inf (.posVar v) (bddToDecisionDNNF hi)) := by
  rw [bddToDecisionDNNF_branch, ite_eq_right_iff.mpr (fun h => absurd h h1),
    ite_eq_right_iff.mpr (fun h => absurd h h2), ite_eq_right_iff.mpr (fun h => absurd hlo h),
    ite_eq_right_iff.mpr (fun h => absurd hhi h), ite_eq_left_iff.mpr fun h => absurd hlo_t h]

private lemma bddToDecisionDNNF_branch_of_hi_true {X : Type*} [DecidableEq X] (v : X)
    {lo hi : AlgebraicDecisionDiagram X Bool} (h1 : ¬(lo = .leaf false ∧ hi = .leaf true))
    (h2 : ¬(lo = .leaf true ∧ hi = .leaf false)) (hlo : HasTrueLeaf lo) (hhi : HasTrueLeaf hi)
    (hlo_nt : lo ≠ .leaf true) (hhi_t : hi = .leaf true) :
    bddToDecisionDNNF (.branch v lo hi) =
      .sup (.posVar v) (.inf (.negVar v) (bddToDecisionDNNF lo)) := by
  rw [bddToDecisionDNNF_branch, ite_eq_right_iff.mpr (fun h => absurd h h1),
    ite_eq_right_iff.mpr (fun h => absurd h h2), ite_eq_right_iff.mpr (fun h => absurd hlo h),
    ite_eq_right_iff.mpr (fun h => absurd hhi h),
    ite_eq_right_iff.mpr (fun h => absurd h hlo_nt),
    ite_eq_left_iff.mpr fun h => absurd hhi_t h]

private lemma bddToDecisionDNNF_branch_of_both {X : Type*} [DecidableEq X] (v : X)
    {lo hi : AlgebraicDecisionDiagram X Bool} (h1 : ¬(lo = .leaf false ∧ hi = .leaf true))
    (h2 : ¬(lo = .leaf true ∧ hi = .leaf false)) (hlo : HasTrueLeaf lo) (hhi : HasTrueLeaf hi)
    (hlo_nt : lo ≠ .leaf true) (hhi_nt : hi ≠ .leaf true) :
    bddToDecisionDNNF (.branch v lo hi) =
      .sup (.inf (.posVar v) (bddToDecisionDNNF hi)) (.inf (.negVar v) (bddToDecisionDNNF lo)) := by
  rw [bddToDecisionDNNF_branch, ite_eq_right_iff.mpr (fun h => absurd h h1),
    ite_eq_right_iff.mpr (fun h => absurd h h2), ite_eq_right_iff.mpr (fun h => absurd hlo h),
    ite_eq_right_iff.mpr (fun h => absurd hhi h),
    ite_eq_right_iff.mpr (fun h => absurd h hlo_nt),
    ite_eq_right_iff.mpr (fun h => absurd h hhi_nt)]

/-- Every variable occurring in `bddToDecisionDNNF D` already occurs in `D.vars`. -/
theorem nnfVars_bddToDecisionDNNF_subset {X : Type*} [DecidableEq X]
    (D : AlgebraicDecisionDiagram X Bool) :
    nnfVars (bddToDecisionDNNF D) ⊆ D.vars := by
  induction D with
  | leaf _ => simp
  | branch v lo hi ih_lo ih_hi =>
    rw [vars_branch]
    by_cases h1 : lo = .leaf false ∧ hi = .leaf true
    · rw [bddToDecisionDNNF_branch_of_pos v h1, nnfVars_posVar]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _)
    · by_cases h2 : lo = .leaf true ∧ hi = .leaf false
      · rw [bddToDecisionDNNF_branch_of_neg v h1 h2, nnfVars_negVar]
        exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _)
      · by_cases hlo : HasTrueLeaf lo
        · by_cases hhi : HasTrueLeaf hi
          · by_cases hlo_t : lo = .leaf true
            · rw [bddToDecisionDNNF_branch_of_lo_true v h1 h2 hlo hhi hlo_t,
                nnfVars_sup, nnfVars_negVar, nnfVars_inf, nnfVars_posVar]
              refine Finset.union_subset
                (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _)) ?_
              exact Finset.union_subset
                (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _))
                (ih_hi.trans (Finset.subset_union_right.trans (Finset.subset_insert v _)))
            · by_cases hhi_t : hi = .leaf true
              · rw [bddToDecisionDNNF_branch_of_hi_true v h1 h2 hlo hhi hlo_t hhi_t,
                  nnfVars_sup, nnfVars_posVar, nnfVars_inf, nnfVars_negVar]
                refine Finset.union_subset
                  (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _)) ?_
                exact Finset.union_subset
                  (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _))
                  (ih_lo.trans (Finset.subset_union_left.trans (Finset.subset_insert v _)))
              · rw [bddToDecisionDNNF_branch_of_both v h1 h2 hlo hhi hlo_t hhi_t,
                  nnfVars_sup, nnfVars_inf, nnfVars_inf, nnfVars_posVar, nnfVars_negVar]
                refine Finset.union_subset ?_ ?_
                · exact Finset.union_subset
                    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _))
                    (ih_hi.trans (Finset.subset_union_right.trans (Finset.subset_insert v _)))
                · exact Finset.union_subset
                    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _))
                    (ih_lo.trans (Finset.subset_union_left.trans (Finset.subset_insert v _)))
          · rw [bddToDecisionDNNF_branch_of_not_hi v h1 h2 hlo hhi, nnfVars_inf, nnfVars_negVar]
            exact Finset.union_subset
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _))
              (ih_lo.trans (Finset.subset_union_left.trans (Finset.subset_insert v _)))
        · rw [bddToDecisionDNNF_branch_of_not_lo v h1 h2 hlo, nnfVars_inf, nnfVars_posVar]
          exact Finset.union_subset
            (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _))
            (ih_hi.trans (Finset.subset_union_right.trans (Finset.subset_insert v _)))

/-- Boolean evaluation of `bddToDecisionDNNF D` agrees with `D.eval` on every assignment whenever
`D` contains at least one `true` leaf (`HasTrueLeaf D`). -/
theorem eval_bddToDecisionDNNF {X : Type*} [DecidableEq X]
    {D : AlgebraicDecisionDiagram X Bool} (hT : HasTrueLeaf D) (α : X → Bool) :
    (bddToDecisionDNNF D).eval α = D.eval α := by
  induction D with
  | leaf b =>
    rw [hasTrueLeaf_leaf] at hT
    subst hT
    simp
  | branch v lo hi ih_lo ih_hi =>
    rw [hasTrueLeaf_branch] at hT
    by_cases h1 : lo = .leaf false ∧ hi = .leaf true
    · rw [bddToDecisionDNNF_branch_of_pos v h1]
      rcases h1 with ⟨rfl, rfl⟩
      rw [eval_branch]
      cases hα : α v <;> simp [hα]
    · by_cases h2 : lo = .leaf true ∧ hi = .leaf false
      · rw [bddToDecisionDNNF_branch_of_neg v h1 h2]
        rcases h2 with ⟨rfl, rfl⟩
        rw [eval_branch]
        cases hα : α v <;> simp [hα]
      · by_cases hlo : HasTrueLeaf lo
        · by_cases hhi : HasTrueLeaf hi
          · by_cases hlo_t : lo = .leaf true
            · rw [bddToDecisionDNNF_branch_of_lo_true v h1 h2 hlo hhi hlo_t, eval_branch,
                NNFFormula.eval_sup, NNFFormula.eval_negVar, NNFFormula.eval_inf,
                NNFFormula.eval_posVar, ih_hi hhi, hlo_t, eval_leaf]
              cases α v <;> simp
            · by_cases hhi_t : hi = .leaf true
              · rw [bddToDecisionDNNF_branch_of_hi_true v h1 h2 hlo hhi hlo_t hhi_t, eval_branch,
                  NNFFormula.eval_sup, NNFFormula.eval_posVar, NNFFormula.eval_inf,
                  NNFFormula.eval_negVar, ih_lo hlo, hhi_t, eval_leaf]
                cases α v <;> simp
              · rw [bddToDecisionDNNF_branch_of_both v h1 h2 hlo hhi hlo_t hhi_t, eval_branch,
                  NNFFormula.eval_sup, NNFFormula.eval_inf, NNFFormula.eval_inf,
                  NNFFormula.eval_posVar, NNFFormula.eval_negVar, ih_hi hhi, ih_lo hlo]
                cases α v <;> simp
          · rw [bddToDecisionDNNF_branch_of_not_hi v h1 h2 hlo hhi, eval_branch,
              NNFFormula.eval_inf, NNFFormula.eval_negVar, ih_lo hlo,
              eval_eq_false_of_not_hasTrueLeaf hhi α]
            cases α v <;> simp
        · have hT_hi : HasTrueLeaf hi := hT.resolve_left hlo
          rw [bddToDecisionDNNF_branch_of_not_lo v h1 h2 hlo, eval_branch,
            NNFFormula.eval_inf, NNFFormula.eval_posVar, ih_hi hT_hi,
            eval_eq_false_of_not_hasTrueLeaf hlo α]
          cases α v <;> simp

/-- Any satisfiable non-leaf Free Binary Decision Diagram (`IsReadOnceBDD`) with collapsed
unsatisfiable subdiagrams (`IsZeroCollapsed`) and no double `true` branch
(`HasNoDoubleTrueBranch`) compiles directly to a valid `IsDecisionDNNF` formula. -/
theorem isDecisionDNNF_bddToDecisionDNNF_of_isReadOnceBDD {X : Type*} [DecidableEq X]
    {D : AlgebraicDecisionDiagram X Bool} (hro : IsReadOnceBDD D) (hzc : IsZeroCollapsed D)
    (hdt : HasNoDoubleTrueBranch D) (hT : HasTrueLeaf D) (hne : ∀ b, D ≠ .leaf b) :
    IsDecisionDNNF (bddToDecisionDNNF D) := by
  induction D with
  | leaf b => exact False.elim (hne b rfl)
  | branch v lo hi ih_lo ih_hi =>
    rw [isReadOnceBDD_branch] at hro
    rw [isZeroCollapsed_branch] at hzc
    rw [hasNoDoubleTrueBranch_branch] at hdt
    rw [hasTrueLeaf_branch] at hT
    by_cases h1 : lo = .leaf false ∧ hi = .leaf true
    · rw [bddToDecisionDNNF_branch_of_pos v h1]
      exact .posVar v
    · by_cases h2 : lo = .leaf true ∧ hi = .leaf false
      · rw [bddToDecisionDNNF_branch_of_neg v h1 h2]
        exact .negVar v
      · by_cases hlo : HasTrueLeaf lo
        · by_cases hhi : HasTrueLeaf hi
          · by_cases hlo_t : lo = .leaf true
            · rw [bddToDecisionDNNF_branch_of_lo_true v h1 h2 hlo hhi hlo_t]
              have hne_hi : ∀ b, hi ≠ .leaf b := by
                rintro b rfl
                rw [hasTrueLeaf_leaf] at hhi
                subst hhi
                exact hdt.1 ⟨hlo_t, rfl⟩
              have hv_hi : v ∉ nnfVars (bddToDecisionDNNF hi) :=
                fun hv => hro.2.1 (nnfVars_bddToDecisionDNNF_subset hi hv)
              exact .decision_neg_right v hv_hi
                (ih_hi hro.2.2.2 hzc.2.2.2 hdt.2.2 hhi hne_hi)
            · by_cases hhi_t : hi = .leaf true
              · rw [bddToDecisionDNNF_branch_of_hi_true v h1 h2 hlo hhi hlo_t hhi_t]
                have hne_lo : ∀ b, lo ≠ .leaf b := by
                  rintro b rfl
                  rw [hasTrueLeaf_leaf] at hlo
                  subst hlo
                  exact hlo_t rfl
                have hv_lo : v ∉ nnfVars (bddToDecisionDNNF lo) :=
                  fun hv => hro.1 (nnfVars_bddToDecisionDNNF_subset lo hv)
                exact .decision_pos_right v hv_lo
                  (ih_lo hro.2.2.1 hzc.2.2.1 hdt.2.1 hlo hne_lo)
              · rw [bddToDecisionDNNF_branch_of_both v h1 h2 hlo hhi hlo_t hhi_t]
                have hne_lo : ∀ b, lo ≠ .leaf b := by
                  rintro b rfl
                  rw [hasTrueLeaf_leaf] at hlo
                  subst hlo
                  exact hlo_t rfl
                have hne_hi : ∀ b, hi ≠ .leaf b := by
                  rintro b rfl
                  rw [hasTrueLeaf_leaf] at hhi
                  subst hhi
                  exact hhi_t rfl
                have hv_hi : v ∉ nnfVars (bddToDecisionDNNF hi) :=
                  fun hv => hro.2.1 (nnfVars_bddToDecisionDNNF_subset hi hv)
                have hv_lo : v ∉ nnfVars (bddToDecisionDNNF lo) :=
                  fun hv => hro.1 (nnfVars_bddToDecisionDNNF_subset lo hv)
                exact .decision v hv_hi hv_lo
                  (ih_hi hro.2.2.2 hzc.2.2.2 hdt.2.2 hhi hne_hi)
                  (ih_lo hro.2.2.1 hzc.2.2.1 hdt.2.1 hlo hne_lo)
          · rw [bddToDecisionDNNF_branch_of_not_hi v h1 h2 hlo hhi]
            have hhi_f : hi = .leaf false := hzc.2.1 hhi
            have hne_lo : ∀ b, lo ≠ .leaf b := by
              rintro b rfl
              rw [hasTrueLeaf_leaf] at hlo
              subst hlo
              exact h2 ⟨rfl, hhi_f⟩
            have hdisj : Disjoint (nnfVars (.negVar v)) (nnfVars (bddToDecisionDNNF lo)) := by
              rw [nnfVars_negVar, Finset.disjoint_singleton_left]
              exact fun hv => hro.1 (nnfVars_bddToDecisionDNNF_subset lo hv)
            exact .inf hdisj (.negVar v) (ih_lo hro.2.2.1 hzc.2.2.1 hdt.2.1 hlo hne_lo)
        · rw [bddToDecisionDNNF_branch_of_not_lo v h1 h2 hlo]
          have hT_hi : HasTrueLeaf hi := hT.resolve_left hlo
          have hlo_f : lo = .leaf false := hzc.1 hlo
          have hne_hi : ∀ b, hi ≠ .leaf b := by
            rintro b rfl
            rw [hasTrueLeaf_leaf] at hT_hi
            subst hT_hi
            exact h1 ⟨hlo_f, rfl⟩
          have hdisj : Disjoint (nnfVars (.posVar v)) (nnfVars (bddToDecisionDNNF hi)) := by
            rw [nnfVars_posVar, Finset.disjoint_singleton_left]
            exact fun hv => hro.2.1 (nnfVars_bddToDecisionDNNF_subset hi hv)
          exact .inf hdisj (.posVar v) (ih_hi hro.2.2.2 hzc.2.2.2 hdt.2.2 hT_hi hne_hi)

/-- Any satisfiable non-leaf reduced Ordered Binary Decision Diagram (`IsReduced`) compiles
directly to a valid `IsDecisionDNNF` formula. -/
theorem isDecisionDNNF_bddToDecisionDNNF {X : Type*} [LinearOrder X]
    {D : AlgebraicDecisionDiagram X Bool} (hred : D.IsReduced)
    (hT : HasTrueLeaf D) (hne : ∀ b, D ≠ .leaf b) :
    IsDecisionDNNF (bddToDecisionDNNF D) :=
  isDecisionDNNF_bddToDecisionDNNF_of_isReadOnceBDD
    (isReadOnceBDD_of_isOrdered hred.isOrdered) (isZeroCollapsed_of_isReduced hred)
    (hasNoDoubleTrueBranch_of_isReduced hred) hT hne

/-- Direct decision-DNNF compilation produces a d-DNNF formula (`IsDDNNF`). -/
theorem isDDNNF_bddToDecisionDNNF {X : Type*} [LinearOrder X]
    {D : AlgebraicDecisionDiagram X Bool} (hred : D.IsReduced)
    (hT : HasTrueLeaf D) (hne : ∀ b, D ≠ .leaf b) :
    IsDDNNF (bddToDecisionDNNF D) :=
  (isDecisionDNNF_bddToDecisionDNNF hred hT hne).isDDNNF

private noncomputable def bddNodeSubformulas {X : Type*} [DecidableEq X] :
    AlgebraicDecisionDiagram X Bool → Finset (NNFFormula X)
  | .leaf _ => {.const true}
  | .branch v lo hi =>
    {bddToDecisionDNNF (.branch v lo hi), .posVar v, .negVar v,
      .inf (.posVar v) (bddToDecisionDNNF hi), .inf (.negVar v) (bddToDecisionDNNF lo)}

private lemma card_bddNodeSubformulas_le {X : Type*} [DecidableEq X]
    (E : AlgebraicDecisionDiagram X Bool) : (bddNodeSubformulas E).card ≤ 5 := by
  cases E with
  | leaf _ => simp [bddNodeSubformulas]
  | branch v lo hi =>
    dsimp only [bddNodeSubformulas]
    have h1 := Finset.card_insert_le (bddToDecisionDNNF (.branch v lo hi))
      ({.posVar v, .negVar v, .inf (.posVar v) (bddToDecisionDNNF hi),
        .inf (.negVar v) (bddToDecisionDNNF lo)} : Finset (NNFFormula X))
    have h2 := Finset.card_insert_le (.posVar v)
      ({.negVar v, .inf (.posVar v) (bddToDecisionDNNF hi),
        .inf (.negVar v) (bddToDecisionDNNF lo)} : Finset (NNFFormula X))
    have h3 := Finset.card_insert_le (.negVar v)
      ({.inf (.posVar v) (bddToDecisionDNNF hi),
        .inf (.negVar v) (bddToDecisionDNNF lo)} : Finset (NNFFormula X))
    have h4 := Finset.card_insert_le (.inf (.posVar v) (bddToDecisionDNNF hi))
      ({.inf (.negVar v) (bddToDecisionDNNF lo)} : Finset (NNFFormula X))
    rw [Finset.card_singleton] at h4
    omega

private lemma subformulas_bddToDecisionDNNF_subset {X : Type*} [DecidableEq X]
    (D : AlgebraicDecisionDiagram X Bool) :
    subformulas (bddToDecisionDNNF D) ⊆ D.subdiagrams.biUnion bddNodeSubformulas := by
  induction D with
  | leaf b =>
    intro ψ hψ
    rw [bddToDecisionDNNF_leaf, subformulas_const, Finset.mem_singleton] at hψ
    subst hψ
    exact Finset.mem_biUnion.mpr ⟨.leaf b, self_mem_subdiagrams _, by simp [bddNodeSubformulas]⟩
  | branch v lo hi ih_lo ih_hi =>
    have hself : ∀ φ ∈ bddNodeSubformulas (.branch v lo hi),
        φ ∈ (branch v lo hi).subdiagrams.biUnion bddNodeSubformulas := fun φ hφ =>
      Finset.mem_biUnion.mpr ⟨branch v lo hi, self_mem_subdiagrams _, hφ⟩
    have hlift_lo : ∀ φ ∈ subformulas (bddToDecisionDNNF lo),
        φ ∈ (branch v lo hi).subdiagrams.biUnion bddNodeSubformulas := fun φ hφ => by
      obtain ⟨E, hE, hφE⟩ := Finset.mem_biUnion.mp (ih_lo hφ)
      exact Finset.mem_biUnion.mpr ⟨E, by simp [hE], hφE⟩
    have hlift_hi : ∀ φ ∈ subformulas (bddToDecisionDNNF hi),
        φ ∈ (branch v lo hi).subdiagrams.biUnion bddNodeSubformulas := fun φ hφ => by
      obtain ⟨E, hE, hφE⟩ := Finset.mem_biUnion.mp (ih_hi hφ)
      exact Finset.mem_biUnion.mpr ⟨E, by simp [hE], hφE⟩
    intro ψ hψ
    by_cases h1 : lo = .leaf false ∧ hi = .leaf true
    · rw [bddToDecisionDNNF_branch_of_pos v h1, subformulas_posVar, Finset.mem_singleton] at hψ
      subst hψ
      exact hself _ (by simp [bddNodeSubformulas])
    · by_cases h2 : lo = .leaf true ∧ hi = .leaf false
      · rw [bddToDecisionDNNF_branch_of_neg v h1 h2, subformulas_negVar, Finset.mem_singleton] at hψ
        subst hψ
        exact hself _ (by simp [bddNodeSubformulas])
      · by_cases hlo : HasTrueLeaf lo
        · by_cases hhi : HasTrueLeaf hi
          · by_cases hlo_t : lo = .leaf true
            · rw [bddToDecisionDNNF_branch_of_lo_true v h1 h2 hlo hhi hlo_t] at hψ
              simp only [subformulas_sup, subformulas_negVar, subformulas_inf, subformulas_posVar,
                Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hψ
              rcases hψ with rfl | rfl | rfl | rfl | hhi'
              · exact hself _ (by simp [bddNodeSubformulas,
                  bddToDecisionDNNF_branch_of_lo_true v h1 h2 hlo hhi hlo_t])
              · exact hself _ (by simp [bddNodeSubformulas])
              · exact hself _ (by simp [bddNodeSubformulas])
              · exact hself _ (by simp [bddNodeSubformulas])
              · exact hlift_hi ψ hhi'
            · by_cases hhi_t : hi = .leaf true
              · rw [bddToDecisionDNNF_branch_of_hi_true v h1 h2 hlo hhi hlo_t hhi_t] at hψ
                simp only [subformulas_sup, subformulas_posVar, subformulas_inf, subformulas_negVar,
                  Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hψ
                rcases hψ with rfl | rfl | rfl | rfl | hlo'
                · exact hself _ (by simp [bddNodeSubformulas,
                    bddToDecisionDNNF_branch_of_hi_true v h1 h2 hlo hhi hlo_t hhi_t])
                · exact hself _ (by simp [bddNodeSubformulas])
                · exact hself _ (by simp [bddNodeSubformulas])
                · exact hself _ (by simp [bddNodeSubformulas])
                · exact hlift_lo ψ hlo'
              · rw [bddToDecisionDNNF_branch_of_both v h1 h2 hlo hhi hlo_t hhi_t] at hψ
                simp only [subformulas_sup, subformulas_inf, subformulas_posVar, subformulas_negVar,
                  Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hψ
                rcases hψ with rfl | (rfl | rfl | hhi') | (rfl | rfl | hlo')
                · exact hself _ (by simp [bddNodeSubformulas,
                    bddToDecisionDNNF_branch_of_both v h1 h2 hlo hhi hlo_t hhi_t])
                · exact hself _ (by simp [bddNodeSubformulas])
                · exact hself _ (by simp [bddNodeSubformulas])
                · exact hlift_hi ψ hhi'
                · exact hself _ (by simp [bddNodeSubformulas])
                · exact hself _ (by simp [bddNodeSubformulas])
                · exact hlift_lo ψ hlo'
          · rw [bddToDecisionDNNF_branch_of_not_hi v h1 h2 hlo hhi] at hψ
            simp only [subformulas_inf, subformulas_negVar, Finset.mem_insert, Finset.mem_union,
              Finset.mem_singleton] at hψ
            rcases hψ with rfl | rfl | hlo'
            · exact hself _ (by simp [bddNodeSubformulas])
            · exact hself _ (by simp [bddNodeSubformulas])
            · exact hlift_lo ψ hlo'
        · rw [bddToDecisionDNNF_branch_of_not_lo v h1 h2 hlo] at hψ
          simp only [subformulas_inf, subformulas_posVar, Finset.mem_insert, Finset.mem_union,
            Finset.mem_singleton] at hψ
          rcases hψ with rfl | rfl | hhi'
          · exact hself _ (by simp [bddNodeSubformulas])
          · exact hself _ (by simp [bddNodeSubformulas])
          · exact hlift_hi ψ hhi'

/-- Linear DAG-size bound for direct decision-DNNF compilation: every subdiagram of `D`
contributes at most `5` unique subformulas, so `dagSize (bddToDecisionDNNF D) ≤ 5 * D.dagSize`. -/
theorem dagSize_bddToDecisionDNNF_le {X : Type*} [DecidableEq X]
    (D : AlgebraicDecisionDiagram X Bool) :
    dagSize (bddToDecisionDNNF D) ≤ 5 * D.dagSize := by
  rw [dagSize_def, AlgebraicDecisionDiagram.dagSize_def]
  calc (subformulas (bddToDecisionDNNF D)).card
      ≤ (D.subdiagrams.biUnion bddNodeSubformulas).card :=
        Finset.card_le_card (subformulas_bddToDecisionDNNF_subset D)
    _ ≤ ∑ E ∈ D.subdiagrams, (bddNodeSubformulas E).card := Finset.card_biUnion_le
    _ ≤ ∑ _E ∈ D.subdiagrams, 5 :=
        Finset.sum_le_sum fun E _ => card_bddNodeSubformulas_le E
    _ = 5 * D.subdiagrams.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Smooth full-dependency compilation, linear-in-$n$ size bound, and Equation (6) -/

/-- Full-dependency smooth NNF compilation `toSmoothFull (bddToDecisionDNNF D)` over finite
variable set `X`. -/
noncomputable def bddToSmoothFormula {X : Type*} [Fintype X] [DecidableEq X]
    (D : AlgebraicDecisionDiagram X Bool) : NNFFormula X :=
  toSmoothFull (bddToDecisionDNNF D)

/-- Definitional unfolding lemma for `bddToSmoothFormula`. -/
lemma bddToSmoothFormula_def {X : Type*} [Fintype X] [DecidableEq X]
    (D : AlgebraicDecisionDiagram X Bool) :
    bddToSmoothFormula D = toSmoothFull (bddToDecisionDNNF D) := by
  rw [bddToSmoothFormula]

/-- Smooth compilation preserves Boolean evaluation semantics on every satisfiable BDD `D`. -/
theorem eval_bddToSmoothFormula {X : Type*} [Fintype X] [DecidableEq X]
    {D : AlgebraicDecisionDiagram X Bool} (hT : HasTrueLeaf D) (α : X → Bool) :
    (bddToSmoothFormula D).eval α = D.eval α := by
  rw [bddToSmoothFormula_def, eval_toSmoothFull, eval_bddToDecisionDNNF hT]

/-- `bddToSmoothFormula D` is unconditionally smooth (`IsSmooth`). -/
theorem isSmooth_bddToSmoothFormula {X : Type*} [Fintype X] [DecidableEq X]
    (D : AlgebraicDecisionDiagram X Bool) : IsSmooth (bddToSmoothFormula D) :=
  isSmooth_toSmoothFull (bddToDecisionDNNF D)

/-- `bddToSmoothFormula D` mentions every variable in `Finset.univ`. -/
theorem nnfVars_bddToSmoothFormula {X : Type*} [Fintype X] [DecidableEq X]
    (D : AlgebraicDecisionDiagram X Bool) : nnfVars (bddToSmoothFormula D) = Finset.univ :=
  nnfVars_toSmoothFull (bddToDecisionDNNF D)

/-- `bddToSmoothFormula D` is decomposable (`IsDecomposable`) for any satisfiable non-leaf
reduced OBDD `D`. -/
theorem isDecomposable_bddToSmoothFormula {X : Type*} [Fintype X] [LinearOrder X]
    {D : AlgebraicDecisionDiagram X Bool} (hred : D.IsReduced)
    (hT : HasTrueLeaf D) (hne : ∀ b, D ≠ .leaf b) : IsDecomposable (bddToSmoothFormula D) :=
  isDecomposable_toSmoothFull (isDecisionDNNF_bddToDecisionDNNF hred hT hne).isDecomposable

/-- `bddToSmoothFormula D` is deterministic (`IsDeterministic`) for any satisfiable non-leaf
reduced OBDD `D`. -/
theorem isDeterministic_bddToSmoothFormula {X : Type*} [Fintype X] [LinearOrder X]
    {D : AlgebraicDecisionDiagram X Bool} (hred : D.IsReduced)
    (hT : HasTrueLeaf D) (hne : ∀ b, D ≠ .leaf b) : IsDeterministic (bddToSmoothFormula D) :=
  isDeterministic_toSmoothFull (isDecisionDNNF_bddToDecisionDNNF hred hT hne).isDeterministic

/-- Exact weighted model count of an algebraic decision diagram `D` over finite variable set `X`,
summing `w.assignWeight α` over all Boolean assignments `α` with `D.eval α = true`. -/
def bddWMC {X R : Type*} [Fintype X] [DecidableEq X] [CommSemiring R]
    (w : WeightAssignment X R) (D : AlgebraicDecisionDiagram X Bool) : R :=
  ∑ α ∈ Finset.univ.filter (fun α ↦ D.eval α = true), w.assignWeight α

/-- Exact weighted model count of `bddToSmoothFormula D` equals `bddWMC w D`. -/
theorem wmc_bddToSmoothFormula {X R : Type*} [Fintype X] [DecidableEq X] [CommSemiring R]
    (w : WeightAssignment X R) {D : AlgebraicDecisionDiagram X Bool} (hT : HasTrueLeaf D) :
    wmc w (bddToSmoothFormula D) = bddWMC w D := by
  simp only [bddToSmoothFormula_def, wmc_def, bddWMC]
  congr 1
  ext α
  simp [eval_toSmoothFull, eval_bddToDecisionDNNF hT]

/-- Linear-in-$n$ size-expansion bound (`\label{sect:ddnnf}`, lines 463--464 and 812--818):
smoothing `bddToDecisionDNNF D` over `n = Fintype.card X` variables produces at most
`(n + 1) * dagSize (bddToDecisionDNNF D) + 4 * n` unique subformulas. -/
theorem dagSize_bddToSmoothFormula_le {X : Type*} [Fintype X] [DecidableEq X]
    (D : AlgebraicDecisionDiagram X Bool) :
    dagSize (bddToSmoothFormula D) ≤
      (Fintype.card X + 1) * dagSize (bddToDecisionDNNF D) + 4 * Fintype.card X :=
  dagSize_toSmoothFull_le (bddToDecisionDNNF D)

/-- Size-expansion bound expressed directly in terms of `D.dagSize`: at most
`5 * (n + 1) * D.dagSize + 4 * n` unique subformulas (`n = Fintype.card X`). -/
theorem dagSize_bddToSmoothFormula_le_mul_bdd_dagSize {X : Type*} [Fintype X] [DecidableEq X]
    (D : AlgebraicDecisionDiagram X Bool) :
    dagSize (bddToSmoothFormula D) ≤
      5 * (Fintype.card X + 1) * D.dagSize + 4 * Fintype.card X := by
  have h1 := dagSize_bddToSmoothFormula_le D
  have h2 := dagSize_bddToDecisionDNNF_le D
  nlinarith

/-- Equation (6) rescaled precision guarantee for Free Binary Decision Diagrams (FBDDs, lines
812--818): when `log₂ N ≤ p / 2 - 1` (`N = Fintype.card X`) and all
literal weights are nonnegative, rescaled floating-point evaluation at precision `p` achieves
decimal digit precision at least `p * log₁₀ 2 - log₁₀ N - log₁₀ 7` relative to the smooth-compiled
WMC `wmc w (bddToSmoothFormula D)` (and `bddWMC w D`). -/
theorem decimalPrecision_fbdd_rescaled_ge {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {D : AlgebraicDecisionDiagram X Bool} (hro : IsReadOnceBDD D) (hzc : IsZeroCollapsed D)
    (hdt : HasNoDoubleTrueBranch D) (hT : HasTrueLeaf D) (hne : ∀ b, D ≠ .leaf b)
    {p : ℕ} (hN : Real.logb 2 (Fintype.card X : ℝ) ≤ (p : ℝ) / 2 - 1)
    {w : WeightAssignment X ℝ} (hw : ∀ ℓ, 0 ≤ w.litWeight ℓ) :
    (((p : ℝ) * Real.logb 10 2 - Real.logb 10 (Fintype.card X : ℝ) -
      Real.logb 10 7 : ℝ) : EReal) ≤
        decimalPrecision (flRescaledWMC (rnBinade p) w (bddToDecisionDNNF D))
          (wmc w (bddToSmoothFormula D)) := by
  have hwmc : wmc w (bddToSmoothFormula D) = wmc w (bddToDecisionDNNF D) := by
    simp only [bddToSmoothFormula_def, wmc_def]
    congr 1
    ext α
    simp [eval_toSmoothFull]
  rw [hwmc]
  exact thm_approx_pos_rescaled_univ
    (isDecisionDNNF_bddToDecisionDNNF_of_isReadOnceBDD hro hzc hdt hT hne) hN hw

/-- Equation (6) rescaled precision guarantee for reduced Ordered Binary Decision Diagrams
(OBDDs, lines 812--818). -/
theorem decimalPrecision_bdd_rescaled_ge {X : Type*} [Fintype X] [LinearOrder X] [Nonempty X]
    {D : AlgebraicDecisionDiagram X Bool} (hred : D.IsReduced)
    (hT : HasTrueLeaf D) (hne : ∀ b, D ≠ .leaf b)
    {p : ℕ} (hN : Real.logb 2 (Fintype.card X : ℝ) ≤ (p : ℝ) / 2 - 1)
    {w : WeightAssignment X ℝ} (hw : ∀ ℓ, 0 ≤ w.litWeight ℓ) :
    (((p : ℝ) * Real.logb 10 2 - Real.logb 10 (Fintype.card X : ℝ) -
      Real.logb 10 7 : ℝ) : EReal) ≤
        decimalPrecision (flRescaledWMC (rnBinade p) w (bddToDecisionDNNF D))
          (wmc w (bddToSmoothFormula D)) :=
  decimalPrecision_fbdd_rescaled_ge
    (isReadOnceBDD_of_isOrdered hred.isOrdered) (isZeroCollapsed_of_isReduced hred)
    (hasNoDoubleTrueBranch_of_isReduced hred) hT hne hN hw

/-- Equation (6) unrescaled precision guarantee (`c = log₁₀ 4`) for Free Binary Decision Diagrams
(FBDDs) under unit variable sums `w(x) + w(¬x) = 1`. -/
theorem decimalPrecision_fbdd_unrescaled_ge {X : Type*} [Fintype X] [DecidableEq X]
    {D : AlgebraicDecisionDiagram X Bool} (hro : IsReadOnceBDD D) (hzc : IsZeroCollapsed D)
    (hdt : HasNoDoubleTrueBranch D) (hT : HasTrueLeaf D) (hne : ∀ b, D ≠ .leaf b)
    {p : ℕ} (hN : Real.logb 2 (Fintype.card X : ℝ) ≤ (p : ℝ) / 2 - 1)
    {w : WeightAssignment X ℝ} (hw : ∀ ℓ, 0 ≤ w.litWeight ℓ)
    (hsum : ∀ x, w.varSum x = 1) :
    (((p : ℝ) * Real.logb 10 2 - Real.logb 10 (Fintype.card X : ℝ) -
      Real.logb 10 4 : ℝ) : EReal) ≤
        decimalPrecision (flArithEval (rnBinade p) w.litWeight (bddToDecisionDNNF D))
          (wmc w (bddToSmoothFormula D)) := by
  have hφ := isDecisionDNNF_bddToDecisionDNNF_of_isReadOnceBDD hro hzc hdt hT hne
  have hwmc : wmc w (bddToSmoothFormula D) = wmc w (bddToDecisionDNNF D) := by
    simp only [bddToSmoothFormula_def, wmc_def]
    congr 1
    ext α
    simp [eval_toSmoothFull]
  have hcard : ((nnfVars (bddToDecisionDNNF D)).card : ℝ) ≤ (Fintype.card X : ℝ) := by
    exact_mod_cast Finset.card_le_univ (nnfVars (bddToDecisionDNNF D))
  have hcard_pos : (0 : ℝ) < ((nnfVars (bddToDecisionDNNF D)).card : ℝ) := by
    exact_mod_cast hφ.one_le_card_nnfVars
  have hN_pos : (0 : ℝ) < (Fintype.card X : ℝ) := lt_of_lt_of_le hcard_pos hcard
  have hn_sub : Real.logb 2 ((nnfVars (bddToDecisionDNNF D)).card : ℝ) ≤ (p : ℝ) / 2 - 1 :=
    le_trans ((Real.logb_le_logb (by norm_num) hcard_pos hN_pos).mpr hcard) hN
  rw [hwmc]
  refine le_trans (EReal.coe_le_coe ?_)
    (thm_approx_pos_unrescaled hφ hn_sub hw (Or.inl hsum))
  have hlog10 : Real.logb 10 ((nnfVars (bddToDecisionDNNF D)).card : ℝ) ≤
      Real.logb 10 (Fintype.card X : ℝ) :=
    (Real.logb_le_logb (by norm_num) hcard_pos hN_pos).mpr hcard
  linarith

/-- Equation (6) unrescaled precision guarantee (`c = log₁₀ 4`) for reduced Ordered Binary Decision
Diagrams (OBDDs) under unit variable sums `w(x) + w(¬x) = 1`. -/
theorem decimalPrecision_bdd_unrescaled_ge {X : Type*} [Fintype X] [LinearOrder X]
    {D : AlgebraicDecisionDiagram X Bool} (hred : D.IsReduced)
    (hT : HasTrueLeaf D) (hne : ∀ b, D ≠ .leaf b)
    {p : ℕ} (hN : Real.logb 2 (Fintype.card X : ℝ) ≤ (p : ℝ) / 2 - 1)
    {w : WeightAssignment X ℝ} (hw : ∀ ℓ, 0 ≤ w.litWeight ℓ)
    (hsum : ∀ x, w.varSum x = 1) :
    (((p : ℝ) * Real.logb 10 2 - Real.logb 10 (Fintype.card X : ℝ) -
      Real.logb 10 4 : ℝ) : EReal) ≤
        decimalPrecision (flArithEval (rnBinade p) w.litWeight (bddToDecisionDNNF D))
          (wmc w (bddToSmoothFormula D)) :=
  decimalPrecision_fbdd_unrescaled_ge
    (isReadOnceBDD_of_isOrdered hred.isOrdered) (isZeroCollapsed_of_isReduced hred)
    (hasNoDoubleTrueBranch_of_isReduced hred) hT hne hN hw hsum

/-- Non-vacuity witness: on `X = Fin 2`, the equivalence OBDD `x₀ ↔ x₁` is reduced, non-leaf,
satisfiable, and compiles to a valid smooth decomposable deterministic NNF formula. -/
theorem exists_reduced_bdd_smooth_ddnnf_witness :
    ∃ D : AlgebraicDecisionDiagram (Fin 2) Bool,
      D.IsReduced ∧ HasTrueLeaf D ∧ (∀ b, D ≠ .leaf b) ∧
      IsDecisionDNNF (bddToDecisionDNNF D) ∧ IsDDNNF (bddToDecisionDNNF D) ∧
      IsSmooth (bddToSmoothFormula D) ∧ IsDecomposable (bddToSmoothFormula D) ∧
      IsDeterministic (bddToSmoothFormula D) := by
  let D : AlgebraicDecisionDiagram (Fin 2) Bool :=
    .branch 0 (.branch 1 (.leaf true) (.leaf false)) (.branch 1 (.leaf false) (.leaf true))
  have hred : D.IsReduced := by
    simp [D, isReduced_branch, allVarsGt_branch]
  have hT : HasTrueLeaf D := by
    simp [D, hasTrueLeaf_branch]
  have hne : ∀ b, D ≠ .leaf b := by
    intro b h
    dsimp [D] at h
    cases h
  exact ⟨D, hred, hT, hne, isDecisionDNNF_bddToDecisionDNNF hred hT hne,
    isDDNNF_bddToDecisionDNNF hred hT hne, isSmooth_bddToSmoothFormula D,
    isDecomposable_bddToSmoothFormula hred hT hne,
    isDeterministic_bddToSmoothFormula hred hT hne⟩

/-- Non-vacuity witness for one-literal-branch compilation: on `X = Fin 2`, the implication OBDD
`x₀ → x₁` (`branch 0 (leaf true) (branch 1 (leaf false) (leaf true))`) is reduced, satisfiable,
and non-leaf, compiles to a valid `IsDecisionDNNF` formula, and has unit-weight model count `3`. -/
theorem exists_reduced_implication_bdd_witness :
    ∃ D : AlgebraicDecisionDiagram (Fin 2) Bool,
      D.IsReduced ∧ HasTrueLeaf D ∧ (∀ b, D ≠ .leaf b) ∧
      IsDecisionDNNF (bddToDecisionDNNF D) ∧
      bddWMC (WeightAssignment.unit (Fin 2) ℚ) D = 3 := by
  let D : AlgebraicDecisionDiagram (Fin 2) Bool :=
    .branch 0 (.leaf true) (.branch 1 (.leaf false) (.leaf true))
  have hred : D.IsReduced := by
    simp [D, isReduced_branch, allVarsGt_branch]
  have hT : HasTrueLeaf D := by
    simp [D, hasTrueLeaf_branch]
  have hne : ∀ b, D ≠ .leaf b := by
    intro b h
    dsimp [D] at h
    cases h
  have hwmc : bddWMC (WeightAssignment.unit (Fin 2) ℚ) D = 3 := by
    have hfilter : Finset.univ.filter (fun α : Fin 2 → Bool ↦ D.eval α = true) =
        {fun _ ↦ false, fun i ↦ decide (i = 1), fun _ ↦ true} := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, funext_iff, Fin.forall_fin_two]
      cases h0 : α 0 <;> cases h1 : α 1 <;> simp [D, h0, h1]
    rw [bddWMC, hfilter]
    simp only [WeightAssignment.assignWeight_unit, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
      Finset.card_singleton]
    norm_num
  exact ⟨D, hred, hT, hne, isDecisionDNNF_bddToDecisionDNNF hred hT hne, hwmc⟩

end Papers.arxiv_2508_06264
