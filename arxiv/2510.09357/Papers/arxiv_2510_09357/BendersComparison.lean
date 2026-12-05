module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Santosuosso, Bettina Klinz, Sonja
   Wogrin, "What Are We Clustering For? Establishing Performance Guarantees for Time Series
   Aggregation in Generation Expansion Planning", arXiv:2510.09357,
   https://arxiv.org/abs/2510.09357v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.Basic
public import Papers.arxiv_2510_09357.Algorithm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Comparison with Classical Benders Decomposition for Two-Stage GEP Models

Formalizes the two-stage decomposition bridge between Generation Expansion Planning (GEP) and
classical Benders decomposition using `PaperLib.Optimization.Benders.Basic` under standard Lean
axioms:

1. **First-stage / second-stage splitting & recourse convexity**: linear isomorphism between
   `FullDecision G N T` and `FirstStageVec G N × OpScheduleVec G N T`, recourse value functions
   defined via `Optimization.infimalValue`, nonnegativity-driven `BddBelow` guarantees, and
   convexity of fixed-binary and LP-relaxation operational recourse via
   `Optimization.convexOn_infimalValue`.
2. **Benders master lower bounds**: master optimality and point-free
   `Optimization.bendersMasterLowerBound` under `Optimization.IsBendersCutFamily`, plus monotone
   bound improvement under cut addition via `Optimization.bendersMasterLowerBound_mono_cuts`.
3. **Subproblem tightness comparison (Benders vs. Algorithm 1 / TSA)**: fixed-capacity Benders
   subproblems (`fullFixedFirstStageSet`) form a subset of TSA's fixed-binary subproblems
   (`fullFixedBinaryFeasibleSet`), so TSA's capacity re-optimization yields subproblem upper bounds
   at least as tight as Benders (`sInf_fullFixedBinary_le_sInf_fullFixedFirstStage`), and can
   strictly outperform Benders (`bendersVsTSA_tsaSub_lt_bendersSub`).

## Main declarations

- **Two-stage decomposition & recourse**: `FirstStageVec`, `OpScheduleVec`, `toFullDecision`,
  `firstStage`, `opSchedule`, `toFullDecisionLM`, `firstStageInvCost`, `gepBendersCoupledSet`,
  `gepBendersCoupledFixedBinarySet`, `gepBendersCoupledLPRelaxSet`, `bendersOpMILPRecourse`,
  `bendersOpMILPRecourseFixedBinary`, `bendersOpMIQPRecourse`, `bendersOpMIQPRecourseFixedBinary`,
  `convexOn_bendersOpMILPRecourseFixedBinary`, `convexOn_bendersOpMIQPRecourseFixedBinary`.
- **Master bounds & cut monotonicity**: `bendersMaster_isMinOn_le_fullMILPObj`,
  `bendersMasterLowerBound_le_sInf_fullMILPObj`, `bendersMasterLowerBound_mono_cuts_gep`,
  `bendersMaster_isMinOn_le_fullMIQPObj`, `bendersMasterLowerBound_le_sInf_fullMIQPObj`.
- **Subproblem comparison & witness**: `fullFixedFirstStageSet`,
  `fullFixedFirstStageSet_subset_fullFixedBinaryFeasibleSet`,
  `sInf_fullFixedBinary_le_sInf_fullFixedFirstStage`,
  `sInf_fullFixedBinary_miqp_le_sInf_fullFixedFirstStage`, `bendersVsTSAProgram`,
  `bendersVsTSA_exact_cuts_and_strict_gap`.

## Source correspondence

Corresponds to `elsarticle-template-num.tex` (`arXiv:2510.09357v1`),
Section 2.6: `\label{subsec:comparison_benders_decomposition}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_09357

/-! ### Two-stage variable splitting and recourse convexity -/

section TwoStageBendersDecomposition

variable {G N T R : ℕ}

/-- First-stage complicating investment vector $(\boldsymbol{x}^{\mathrm{p}},
\boldsymbol{x}^{\mathrm{s}}, \boldsymbol{b})$ of a two-stage GEP program. -/
abbrev FirstStageVec (G N : ℕ) : Type :=
  (Fin G → ℝ) × (Fin N → ℝ) × (Fin (G + N) → ℝ)

/-- Second-stage operational schedule vector $(\boldsymbol{p}, \boldsymbol{s},
\boldsymbol{p}^{\mathrm{c}}, \boldsymbol{p}^{\mathrm{d}}, d^{\mathrm{ns}})$ over `Fin T`. -/
abbrev OpScheduleVec (G N T : ℕ) : Type :=
  (Fin T → Fin G → ℝ) × (Fin (T + 1) → Fin N → ℝ) × (Fin T → Fin N → ℝ) ×
    (Fin T → Fin N → ℝ) × (Fin T → ℝ)

/-- Reassemble a `FullDecision G N T` trajectory from first-stage and second-stage vectors. -/
def toFullDecision (pair : FirstStageVec G N × OpScheduleVec G N T) : FullDecision G N T where
  xP := pair.1.1
  xS := pair.1.2.1
  b := pair.1.2.2
  p := pair.2.1
  s := pair.2.2.1
  pC := pair.2.2.2.1
  pD := pair.2.2.2.2.1
  dNs := pair.2.2.2.2.2

/-- Extract the first-stage investment triple `(xP, xS, b)` from a `FullDecision G N T`. -/
def firstStage (z : FullDecision G N T) : FirstStageVec G N := (z.xP, z.xS, z.b)

/-- Extract the second-stage operational schedule `(p, s, pC, pD, dNs)` from `FullDecision`. -/
def opSchedule (z : FullDecision G N T) : OpScheduleVec G N T :=
  (z.p, z.s, z.pC, z.pD, z.dNs)

/-- Extract the first-stage investment triple `(xP, xS, b)` from an `AggDecision G N K`. -/
def aggFirstStage {K : ℕ} (zHat : AggDecision G N K) : FirstStageVec G N :=
  (zHat.xP, zHat.xS, zHat.b)

@[simp] lemma toFullDecision_firstStage_opSchedule (z : FullDecision G N T) :
    toFullDecision (firstStage z, opSchedule z) = z := rfl

@[simp] lemma firstStage_toFullDecision (y : FirstStageVec G N) (w : OpScheduleVec G N T) :
    firstStage (toFullDecision (y, w)) = y := rfl

@[simp] lemma opSchedule_toFullDecision (y : FirstStageVec G N) (w : OpScheduleVec G N T) :
    opSchedule (toFullDecision (y, w)) = w := rfl

@[simp] lemma firstStage_aggregateDecision {K : ℕ} (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (z : FullDecision G N T) :
    aggFirstStage (aggregateDecision clusters hC z) = firstStage z := rfl

/-- Bundled `ℝ`-linear map `toFullDecisionLM` reassembling `FirstStageVec × OpScheduleVec`. -/
def toFullDecisionLM (G N T : ℕ) :
    FirstStageVec G N × OpScheduleVec G N T →ₗ[ℝ] FullDecision G N T where
  toFun := toFullDecision
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma toFullDecisionLM_apply (p : FirstStageVec G N × OpScheduleVec G N T) :
    toFullDecisionLM G N T p = toFullDecision p := rfl

@[simp] lemma toFullDecision_add (u v : FirstStageVec G N × OpScheduleVec G N T) :
    toFullDecision (u + v) = toFullDecision u + toFullDecision v := rfl

@[simp] lemma toFullDecision_smul (c : ℝ) (u : FirstStageVec G N × OpScheduleVec G N T) :
    toFullDecision (c • u) = c • toFullDecision u := rfl

/-- First-stage investment cost ${\boldsymbol{C}^{\mathrm{inv}}}^\top \boldsymbol{x}$ on
`FirstStageVec G N`. -/
def firstStageInvCost (P : GEPProgram G N T) (y : FirstStageVec G N) : ℝ :=
  dotProduct P.cInv (concatCap y.1 y.2.1)

lemma firstStageInvCost_def (P : GEPProgram G N T) (y : FirstStageVec G N) :
    firstStageInvCost P y = dotProduct P.cInv (concatCap y.1 y.2.1) := rfl

@[simp, grind =] lemma firstStageInvCost_firstStage (P : GEPProgram G N T)
    (z : FullDecision G N T) : firstStageInvCost P (firstStage z) = fullInvCost P z := rfl

theorem fullMILPObj_toFullDecision (P : GEPProgram G N T) (y : FirstStageVec G N)
    (w : OpScheduleVec G N T) :
    fullMILPObj P (toFullDecision (y, w)) =
      firstStageInvCost P y + fullOpCost P (toFullDecision (y, w)) := rfl

theorem fullMIQPObj_toFullDecision (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (y : FirstStageVec G N) (w : OpScheduleVec G N T) :
    fullMIQPObj P A zRef (toFullDecision (y, w)) =
      firstStageInvCost P y +
        (fullOpCost P (toFullDecision (y, w)) +
          fullQuadPenalty A zRef (toFullDecision (y, w))) := by
  rw [fullMIQPObj_apply, fullMILPObj_eq_invCost_add_opCost, ← fullQuadPenalty_apply, add_assoc]
  rfl

/-- Coupled full-scale feasible set in `(FirstStageVec, OpScheduleVec)` product coordinates. -/
def gepBendersCoupledSet (P : GEPProgram G N T) :
    Set (FirstStageVec G N × OpScheduleVec G N T) :=
  {p | toFullDecision p ∈ fullFeasibleSet P}

@[simp] lemma mem_gepBendersCoupledSet_iff {P : GEPProgram G N T}
    {p : FirstStageVec G N × OpScheduleVec G N T} :
    p ∈ gepBendersCoupledSet P ↔ toFullDecision p ∈ fullFeasibleSet P := Iff.rfl

/-- Coupled fixed-binary feasible set in `(FirstStageVec, OpScheduleVec)` coordinates. -/
def gepBendersCoupledFixedBinarySet (P : GEPProgram G N T) (bStar : Fin (G + N) → ℝ) :
    Set (FirstStageVec G N × OpScheduleVec G N T) :=
  {p | toFullDecision p ∈ fullFixedBinaryFeasibleSet P bStar}

@[simp] lemma mem_gepBendersCoupledFixedBinarySet_iff {P : GEPProgram G N T}
    {bStar : Fin (G + N) → ℝ} {p : FirstStageVec G N × OpScheduleVec G N T} :
    p ∈ gepBendersCoupledFixedBinarySet P bStar ↔
      toFullDecision p ∈ fullFixedBinaryFeasibleSet P bStar := Iff.rfl

/-- Coupled LP/QP unit-interval relaxation feasible set in `(FirstStageVec, OpScheduleVec)`
coordinates. -/
def gepBendersCoupledLPRelaxSet (P : GEPProgram G N T) :
    Set (FirstStageVec G N × OpScheduleVec G N T) :=
  {p | toFullDecision p ∈ fullLPRelaxFeasibleSet P}

@[simp] lemma mem_gepBendersCoupledLPRelaxSet_iff {P : GEPProgram G N T}
    {p : FirstStageVec G N × OpScheduleVec G N T} :
    p ∈ gepBendersCoupledLPRelaxSet P ↔ toFullDecision p ∈ fullLPRelaxFeasibleSet P := Iff.rfl

/-- Convexity of `gepBendersCoupledFixedBinarySet P bStar`. -/
theorem convex_gepBendersCoupledFixedBinarySet (P : GEPProgram G N T) (bStar : Fin (G + N) → ℝ) :
    Convex ℝ (gepBendersCoupledFixedBinarySet P bStar) := by
  intro u hu v hv a b ha hb hab
  change a • toFullDecision u + b • toFullDecision v ∈ fullFixedBinaryFeasibleSet P bStar
  exact convex_fullFixedBinaryFeasibleSet P bStar hu hv ha hb hab

/-- Convexity of `gepBendersCoupledLPRelaxSet P`. -/
theorem convex_gepBendersCoupledLPRelaxSet (P : GEPProgram G N T) :
    Convex ℝ (gepBendersCoupledLPRelaxSet P) := by
  intro u hu v hv a b ha hb hab
  change a • toFullDecision u + b • toFullDecision v ∈ fullLPRelaxFeasibleSet P
  exact convex_fullLPRelaxFeasibleSet P hu hv ha hb hab

/-- Exact MILP second-stage operational recourse cost as a function of first-stage `(xP, xS, b)`.
-/
noncomputable def bendersOpMILPRecourse (P : GEPProgram G N T) (y : FirstStageVec G N) : ℝ :=
  Optimization.infimalValue (gepBendersCoupledSet P) (fun p ↦ fullOpCost P (toFullDecision p)) y

/-- Fixed-binary MILP operational recourse function in `(xP, xS, b)`. -/
noncomputable def bendersOpMILPRecourseFixedBinary (P : GEPProgram G N T)
    (bStar : Fin (G + N) → ℝ) (y : FirstStageVec G N) : ℝ :=
  Optimization.infimalValue (gepBendersCoupledFixedBinarySet P bStar)
    (fun p ↦ fullOpCost P (toFullDecision p)) y

/-- Unit-interval LP-relaxation MILP operational recourse function in `(xP, xS, b)`. -/
noncomputable def bendersOpMILPRecourseLPRelax (P : GEPProgram G N T) (y : FirstStageVec G N) :
    ℝ :=
  Optimization.infimalValue (gepBendersCoupledLPRelaxSet P)
    (fun p ↦ fullOpCost P (toFullDecision p)) y

/-- Exact MIQP second-stage operational plus quadratic-penalty recourse function in `(xP, xS, b)`.
-/
noncomputable def bendersOpMIQPRecourse (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (y : FirstStageVec G N) : ℝ :=
  Optimization.infimalValue (gepBendersCoupledSet P)
    (fun p ↦ fullOpCost P (toFullDecision p) + fullQuadPenalty A zRef (toFullDecision p)) y

/-- Fixed-binary MIQP second-stage recourse function in `(xP, xS, b)`. -/
noncomputable def bendersOpMIQPRecourseFixedBinary (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (bStar : Fin (G + N) → ℝ) (y : FirstStageVec G N) : ℝ :=
  Optimization.infimalValue (gepBendersCoupledFixedBinarySet P bStar)
    (fun p ↦ fullOpCost P (toFullDecision p) + fullQuadPenalty A zRef (toFullDecision p)) y

/-- Unit-interval QP-relaxation MIQP second-stage recourse function in `(xP, xS, b)`. -/
noncomputable def bendersOpMIQPRecourseLPRelax (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (y : FirstStageVec G N) : ℝ :=
  Optimization.infimalValue (gepBendersCoupledLPRelaxSet P)
    (fun p ↦ fullOpCost P (toFullDecision p) + fullQuadPenalty A zRef (toFullDecision p)) y

/-- Nonnegativity of `fullOpCost P z` for continuously feasible schedules under nonnegative costs
and sampling time. -/
theorem fullOpCost_nonneg_of_nonneg_costs {P : GEPProgram G N T} (hcP : ∀ g, 0 ≤ P.cP g)
    (hDelta : 0 ≤ P.delta) (hcNs : 0 ≤ P.cNs) {z : FullDecision G N T}
    (hz : IsFullContinuousFeasible P z) : 0 ≤ fullOpCost P z := by
  rw [fullOpCost_apply]
  refine Finset.sum_nonneg fun t _ ↦ add_nonneg (mul_nonneg ?_ hDelta) (mul_nonneg hcNs ?_)
  · exact Finset.sum_nonneg fun g _ ↦ mul_nonneg (hcP g) ((hz.gen_limits t).1 g)
  · exact hz.dNs_nonneg t

/-- Auxiliary zero-investment program having `fullMILPObj (zeroInvProgram P) = fullOpCost P`. -/
def zeroInvProgram (P : GEPProgram G N T) : GEPProgram G N T := { P with cInv := 0 }

lemma fullMILPObj_zeroInvProgram (P : GEPProgram G N T) (z : FullDecision G N T) :
    fullMILPObj (zeroInvProgram P) z = fullOpCost P z := by
  rw [fullMILPObj_eq_invCost_add_opCost, fullInvCost_apply]
  change dotProduct 0 z.x + fullOpCost P z = fullOpCost P z
  simp

lemma fullMIQPObj_zeroInvProgram (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (z : FullDecision G N T) :
    fullMIQPObj (zeroInvProgram P) A zRef z = fullOpCost P z + fullQuadPenalty A zRef z := by
  rw [fullMIQPObj_apply, fullMILPObj_zeroInvProgram, fullQuadPenalty_apply]

/-- Convexity of the fixed-binary MILP operational recourse function on its projected domain, proved
via `Optimization.convexOn_infimalValue`. -/
theorem convexOn_bendersOpMILPRecourseFixedBinary (P : GEPProgram G N T)
    (bStar : Fin (G + N) → ℝ)
    (hBdd : ∀ y ∈ Prod.fst '' gepBendersCoupledFixedBinarySet P bStar,
      BddBelow ((fun w ↦ fullOpCost P (toFullDecision (y, w))) ''
        {w | (y, w) ∈ gepBendersCoupledFixedBinarySet P bStar})) :
    ConvexOn ℝ (Prod.fst '' gepBendersCoupledFixedBinarySet P bStar)
      (bendersOpMILPRecourseFixedBinary P bStar) := by
  refine Optimization.convexOn_infimalValue (convex_gepBendersCoupledFixedBinarySet P bStar) ?_
    hBdd
  refine ⟨convex_gepBendersCoupledFixedBinarySet P bStar, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hIne := (convexOn_fullMILPObj (zeroInvProgram P) convex_univ).2
    (Set.mem_univ (toFullDecision u)) (Set.mem_univ (toFullDecision v)) ha hb hab
  simpa only [toFullDecision_add, toFullDecision_smul, fullMILPObj_zeroInvProgram,
    smul_eq_mul] using hIne

/-- Convexity of the LP-relaxation MILP operational recourse function on its projected domain. -/
theorem convexOn_bendersOpMILPRecourseLPRelax (P : GEPProgram G N T)
    (hBdd : ∀ y ∈ Prod.fst '' gepBendersCoupledLPRelaxSet P,
      BddBelow ((fun w ↦ fullOpCost P (toFullDecision (y, w))) ''
        {w | (y, w) ∈ gepBendersCoupledLPRelaxSet P})) :
    ConvexOn ℝ (Prod.fst '' gepBendersCoupledLPRelaxSet P) (bendersOpMILPRecourseLPRelax P) := by
  refine Optimization.convexOn_infimalValue (convex_gepBendersCoupledLPRelaxSet P) ?_ hBdd
  refine ⟨convex_gepBendersCoupledLPRelaxSet P, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hIne := (convexOn_fullMILPObj (zeroInvProgram P) convex_univ).2
    (Set.mem_univ (toFullDecision u)) (Set.mem_univ (toFullDecision v)) ha hb hab
  simpa only [toFullDecision_add, toFullDecision_smul, fullMILPObj_zeroInvProgram,
    smul_eq_mul] using hIne

/-- Convexity of the fixed-binary MIQP operational plus quadratic-penalty recourse function on its
projected domain via `Optimization.convexOn_infimalValue`. -/
theorem convexOn_bendersOpMIQPRecourseFixedBinary (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (bStar : Fin (G + N) → ℝ)
    (hBdd : ∀ y ∈ Prod.fst '' gepBendersCoupledFixedBinarySet P bStar,
      BddBelow ((fun w ↦ fullOpCost P (toFullDecision (y, w)) +
        fullQuadPenalty A zRef (toFullDecision (y, w))) ''
        {w | (y, w) ∈ gepBendersCoupledFixedBinarySet P bStar})) :
    ConvexOn ℝ (Prod.fst '' gepBendersCoupledFixedBinarySet P bStar)
      (bendersOpMIQPRecourseFixedBinary P A zRef bStar) := by
  refine Optimization.convexOn_infimalValue (convex_gepBendersCoupledFixedBinarySet P bStar) ?_
    hBdd
  refine ⟨convex_gepBendersCoupledFixedBinarySet P bStar, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hIne := (convexOn_fullMIQPObj (zeroInvProgram P) A zRef convex_univ).2
    (Set.mem_univ (toFullDecision u)) (Set.mem_univ (toFullDecision v)) ha hb hab
  simpa only [toFullDecision_add, toFullDecision_smul, fullMIQPObj_zeroInvProgram,
    smul_eq_mul] using hIne

/-- Convexity of the QP-relaxation MIQP recourse function on its projected domain. -/
theorem convexOn_bendersOpMIQPRecourseLPRelax (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (hBdd : ∀ y ∈ Prod.fst '' gepBendersCoupledLPRelaxSet P,
      BddBelow ((fun w ↦ fullOpCost P (toFullDecision (y, w)) +
        fullQuadPenalty A zRef (toFullDecision (y, w))) ''
        {w | (y, w) ∈ gepBendersCoupledLPRelaxSet P})) :
    ConvexOn ℝ (Prod.fst '' gepBendersCoupledLPRelaxSet P)
      (bendersOpMIQPRecourseLPRelax P A zRef) := by
  refine Optimization.convexOn_infimalValue (convex_gepBendersCoupledLPRelaxSet P) ?_ hBdd
  refine ⟨convex_gepBendersCoupledLPRelaxSet P, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hIne := (convexOn_fullMIQPObj (zeroInvProgram P) A zRef convex_univ).2
    (Set.mem_univ (toFullDecision u)) (Set.mem_univ (toFullDecision v)) ha hb hab
  simpa only [toFullDecision_add, toFullDecision_smul, fullMIQPObj_zeroInvProgram,
    smul_eq_mul] using hIne

end TwoStageBendersDecomposition

/-! ### Benders master lower bounds and cut monotonicity for GEP -/

section BendersMasterLowerBounds

variable {G N T R ι ι' : ℕ} {αIdx βIdx : Type*}

/-- Any optimal solution `(yMaster, αMaster)` of the Benders master problem over
`Prod.fst '' gepBendersCoupledSet P` with valid cuts for `bendersOpMILPRecourse P` provides a
valid lower bound on `fullMILPObj P z` for every full-scale feasible decision `z`. -/
theorem bendersMaster_isMinOn_le_fullMILPObj {P : GEPProgram G N T}
    {cuts : αIdx → FirstStageVec G N → ℝ}
    (hCuts : Optimization.IsBendersCutFamily (Prod.fst '' gepBendersCoupledSet P)
      (bendersOpMILPRecourse P) cuts)
    {yMaster : FirstStageVec G N} {αMaster : ℝ}
    (hMin : IsMinOn (fun p : FirstStageVec G N × ℝ ↦
        Optimization.bendersMasterObj (firstStageInvCost P) p.1 p.2)
      (Optimization.bendersMasterFeasibleSet (Prod.fst '' gepBendersCoupledSet P) cuts)
      (yMaster, αMaster))
    {z : FullDecision G N T} (hz : z ∈ fullFeasibleSet P)
    (hBdd : BddBelow ((fun w ↦ fullOpCost P (toFullDecision (firstStage z, w))) ''
      {w | (firstStage z, w) ∈ gepBendersCoupledSet P})) :
    Optimization.bendersMasterObj (firstStageInvCost P) yMaster αMaster ≤ fullMILPObj P z := by
  have hyMem : firstStage z ∈ Prod.fst '' gepBendersCoupledSet P :=
    ⟨(firstStage z, opSchedule z), hz, rfl⟩
  have hMaster := Optimization.isMinOn_bendersMaster_le_true_obj hCuts hMin hyMem
  have hRec : bendersOpMILPRecourse P (firstStage z) ≤ fullOpCost P z :=
    Optimization.infimalValue_le hBdd (x := firstStage z) (y := opSchedule z) hz
  calc Optimization.bendersMasterObj (firstStageInvCost P) yMaster αMaster
      ≤ firstStageInvCost P (firstStage z) + bendersOpMILPRecourse P (firstStage z) := hMaster
    _ ≤ firstStageInvCost P (firstStage z) + fullOpCost P z := add_le_add_right hRec _
    _ = fullMILPObj P z := rfl

/-- Point-free `Optimization.bendersMasterLowerBound` provides a valid lower bound on
`sInf (fullMILPObj P '' fullFeasibleSet P)`. -/
theorem bendersMasterLowerBound_le_sInf_fullMILPObj {P : GEPProgram G N T}
    (cuts : αIdx → FirstStageVec G N → ℝ)
    (hCuts : Optimization.IsBendersCutFamily (Prod.fst '' gepBendersCoupledSet P)
      (bendersOpMILPRecourse P) cuts)
    (hNe : (fullFeasibleSet P).Nonempty)
    (hBddMaster : BddBelow {r | ∃ y α, Optimization.BendersMasterFeasible
      (Prod.fst '' gepBendersCoupledSet P) cuts y α ∧ r = firstStageInvCost P y + α})
    (hBddRec : ∀ z ∈ fullFeasibleSet P,
      BddBelow ((fun w ↦ fullOpCost P (toFullDecision (firstStage z, w))) ''
        {w | (firstStage z, w) ∈ gepBendersCoupledSet P})) :
    Optimization.bendersMasterLowerBound (Prod.fst '' gepBendersCoupledSet P)
        (firstStageInvCost P) cuts ≤
      sInf (fullMILPObj P '' fullFeasibleSet P) := by
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hyMem : firstStage z ∈ Prod.fst '' gepBendersCoupledSet P :=
    ⟨(firstStage z, opSchedule z), hz, rfl⟩
  have hRec : bendersOpMILPRecourse P (firstStage z) ≤ fullOpCost P z :=
    Optimization.infimalValue_le (hBddRec z hz) (x := firstStage z) (y := opSchedule z) hz
  have hLB := Optimization.bendersMasterLowerBound_le_true_obj hCuts hBddMaster hyMem
  calc Optimization.bendersMasterLowerBound (Prod.fst '' gepBendersCoupledSet P)
          (firstStageInvCost P) cuts
      ≤ firstStageInvCost P (firstStage z) + bendersOpMILPRecourse P (firstStage z) := hLB
    _ ≤ firstStageInvCost P (firstStage z) + fullOpCost P z := add_le_add_right hRec _
    _ = fullMILPObj P z := rfl

/-- Benders decomposition guarantees monotonically non-decreasing lower bounds whenever cuts are
preserved/accumulated across iterations. -/
theorem bendersMasterLowerBound_mono_cuts_gep {P : GEPProgram G N T}
    {cuts₁ : αIdx → FirstStageVec G N → ℝ} {cuts₂ : βIdx → FirstStageVec G N → ℝ}
    (φ : αIdx → βIdx) (hSub : ∀ k, cuts₂ (φ k) = cuts₁ k)
    (hNe : (Optimization.bendersMasterFeasibleSet (Prod.fst '' gepBendersCoupledSet P)
      cuts₂).Nonempty)
    (hBdd : BddBelow {r | ∃ y α, Optimization.BendersMasterFeasible
      (Prod.fst '' gepBendersCoupledSet P) cuts₁ y α ∧ r = firstStageInvCost P y + α}) :
    Optimization.bendersMasterLowerBound (Prod.fst '' gepBendersCoupledSet P)
        (firstStageInvCost P) cuts₁ ≤
      Optimization.bendersMasterLowerBound (Prod.fst '' gepBendersCoupledSet P)
        (firstStageInvCost P) cuts₂ :=
  Optimization.bendersMasterLowerBound_mono_cuts φ hSub hNe hBdd

/-- MIQP Benders master optimality provides a valid lower bound on `fullMIQPObj P A zRef z` for
every full-scale feasible `z`. -/
theorem bendersMaster_isMinOn_le_fullMIQPObj {P : GEPProgram G N T}
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    {cuts : αIdx → FirstStageVec G N → ℝ}
    (hCuts : Optimization.IsBendersCutFamily (Prod.fst '' gepBendersCoupledSet P)
      (bendersOpMIQPRecourse P A zRef) cuts)
    {yMaster : FirstStageVec G N} {αMaster : ℝ}
    (hMin : IsMinOn (fun p : FirstStageVec G N × ℝ ↦
        Optimization.bendersMasterObj (firstStageInvCost P) p.1 p.2)
      (Optimization.bendersMasterFeasibleSet (Prod.fst '' gepBendersCoupledSet P) cuts)
      (yMaster, αMaster))
    {z : FullDecision G N T} (hz : z ∈ fullFeasibleSet P)
    (hBdd : BddBelow ((fun w ↦ fullOpCost P (toFullDecision (firstStage z, w)) +
      fullQuadPenalty A zRef (toFullDecision (firstStage z, w))) ''
      {w | (firstStage z, w) ∈ gepBendersCoupledSet P})) :
    Optimization.bendersMasterObj (firstStageInvCost P) yMaster αMaster ≤
      fullMIQPObj P A zRef z := by
  have hyMem : firstStage z ∈ Prod.fst '' gepBendersCoupledSet P :=
    ⟨(firstStage z, opSchedule z), hz, rfl⟩
  have hMaster := Optimization.isMinOn_bendersMaster_le_true_obj hCuts hMin hyMem
  have hRec : bendersOpMIQPRecourse P A zRef (firstStage z) ≤
      fullOpCost P z + fullQuadPenalty A zRef z :=
    Optimization.infimalValue_le hBdd (x := firstStage z) (y := opSchedule z) hz
  calc Optimization.bendersMasterObj (firstStageInvCost P) yMaster αMaster
      ≤ firstStageInvCost P (firstStage z) + bendersOpMIQPRecourse P A zRef (firstStage z) :=
        hMaster
    _ ≤ firstStageInvCost P (firstStage z) + (fullOpCost P z + fullQuadPenalty A zRef z) :=
        add_le_add_right hRec _
    _ = fullMIQPObj P A zRef z := (fullMIQPObj_toFullDecision P A zRef (firstStage z)
        (opSchedule z)).symm

/-- Point-free `Optimization.bendersMasterLowerBound` provides a valid lower bound on
`sInf (fullMIQPObj P A zRef '' fullFeasibleSet P)`. -/
theorem bendersMasterLowerBound_le_sInf_fullMIQPObj {P : GEPProgram G N T}
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (cuts : αIdx → FirstStageVec G N → ℝ)
    (hCuts : Optimization.IsBendersCutFamily (Prod.fst '' gepBendersCoupledSet P)
      (bendersOpMIQPRecourse P A zRef) cuts)
    (hNe : (fullFeasibleSet P).Nonempty)
    (hBddMaster : BddBelow {r | ∃ y α, Optimization.BendersMasterFeasible
      (Prod.fst '' gepBendersCoupledSet P) cuts y α ∧ r = firstStageInvCost P y + α})
    (hBddRec : ∀ z ∈ fullFeasibleSet P,
      BddBelow ((fun w ↦ fullOpCost P (toFullDecision (firstStage z, w)) +
        fullQuadPenalty A zRef (toFullDecision (firstStage z, w))) ''
        {w | (firstStage z, w) ∈ gepBendersCoupledSet P})) :
    Optimization.bendersMasterLowerBound (Prod.fst '' gepBendersCoupledSet P)
        (firstStageInvCost P) cuts ≤
      sInf (fullMIQPObj P A zRef '' fullFeasibleSet P) := by
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hyMem : firstStage z ∈ Prod.fst '' gepBendersCoupledSet P :=
    ⟨(firstStage z, opSchedule z), hz, rfl⟩
  have hRec : bendersOpMIQPRecourse P A zRef (firstStage z) ≤
      fullOpCost P z + fullQuadPenalty A zRef z :=
    Optimization.infimalValue_le (hBddRec z hz) (x := firstStage z) (y := opSchedule z) hz
  have hLB := Optimization.bendersMasterLowerBound_le_true_obj hCuts hBddMaster hyMem
  calc Optimization.bendersMasterLowerBound (Prod.fst '' gepBendersCoupledSet P)
          (firstStageInvCost P) cuts
      ≤ firstStageInvCost P (firstStage z) + bendersOpMIQPRecourse P A zRef (firstStage z) := hLB
    _ ≤ firstStageInvCost P (firstStage z) + (fullOpCost P z + fullQuadPenalty A zRef z) :=
        add_le_add_right hRec _
    _ = fullMIQPObj P A zRef z := (fullMIQPObj_toFullDecision P A zRef (firstStage z)
        (opSchedule z)).symm

end BendersMasterLowerBounds

/-! ### Subproblem comparison: Benders fixed-(x, b) vs. TSA fixed-b -/

section SubproblemComparison

variable {G N T R : ℕ}

/-- Feasible set of the classical Benders subproblem optimizing only second-stage operational
variables $\boldsymbol{z}^{\mathrm{op}}$ with ALL first-stage variables $(\boldsymbol{x},
\boldsymbol{b})$ fixed to `yStar`. -/
def fullFixedFirstStageSet (P : GEPProgram G N T) (yStar : FirstStageVec G N) :
    Set (FullDecision G N T) :=
  {z | IsFullContinuousFeasible P z ∧ firstStage z = yStar}

@[simp, grind =] lemma mem_fullFixedFirstStageSet_iff {P : GEPProgram G N T}
    {yStar : FirstStageVec G N} {z : FullDecision G N T} :
    z ∈ fullFixedFirstStageSet P yStar ↔ IsFullContinuousFeasible P z ∧ firstStage z = yStar :=
  Iff.rfl

/-- Every Benders fixed-first-stage subproblem feasible schedule is feasible for TSA's fixed-binary
subproblem `fullFixedBinaryFeasibleSet P yStar.2.2`. -/
theorem fullFixedFirstStageSet_subset_fullFixedBinaryFeasibleSet (P : GEPProgram G N T)
    (yStar : FirstStageVec G N) :
    fullFixedFirstStageSet P yStar ⊆ fullFixedBinaryFeasibleSet P yStar.2.2 := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  exact congrArg (fun u : FirstStageVec G N ↦ u.2.2) hz.2

/-- TSA's fixed-binary subproblem (re-optimizing continuous capacities $\boldsymbol{x}$ alongside
operations) produces an MILP upper bound at least as tight as fixing all first-stage decisions `(x,
b)` in Benders decomposition. -/
theorem sInf_fullFixedBinary_le_sInf_fullFixedFirstStage (P : GEPProgram G N T)
    (yStar : FirstStageVec G N) (hb : Optimization.IsBinaryVec yStar.2.2)
    (hNe : (fullFixedFirstStageSet P yStar).Nonempty)
    (hBdd : BddBelow (fullMILPObj P '' fullFeasibleSet P)) :
    sInf (fullMILPObj P '' fullFeasibleSet P) ≤
        sInf (fullMILPObj P '' fullFixedBinaryFeasibleSet P yStar.2.2) ∧
      sInf (fullMILPObj P '' fullFixedBinaryFeasibleSet P yStar.2.2) ≤
        sInf (fullMILPObj P '' fullFixedFirstStageSet P yStar) := by
  have hSub1 : fullFixedBinaryFeasibleSet P yStar.2.2 ⊆ fullFeasibleSet P :=
    fullFixedBinaryFeasibleSet_subset_fullFeasibleSet P hb
  have hSub2 : fullFixedFirstStageSet P yStar ⊆ fullFixedBinaryFeasibleSet P yStar.2.2 :=
    fullFixedFirstStageSet_subset_fullFixedBinaryFeasibleSet P yStar
  have hNeBin : (fullFixedBinaryFeasibleSet P yStar.2.2).Nonempty :=
    hNe.mono hSub2
  have hBddBin : BddBelow (fullMILPObj P '' fullFixedBinaryFeasibleSet P yStar.2.2) :=
    hBdd.mono (Set.image_mono hSub1)
  exact ⟨Optimization.csInf_le_csInf_of_relaxation hSub1 hNeBin hBdd,
    Optimization.csInf_le_csInf_of_relaxation hSub2 hNe hBddBin⟩

/-- MIQP subproblem tightness comparison: TSA's fixed-binary MIQP subproblem upper bound is at
least as tight as the fixed-first-stage Benders MIQP subproblem upper bound. -/
theorem sInf_fullFixedBinary_miqp_le_sInf_fullFixedFirstStage (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (yStar : FirstStageVec G N) (hb : Optimization.IsBinaryVec yStar.2.2)
    (hNe : (fullFixedFirstStageSet P yStar).Nonempty)
    (hBdd : BddBelow (fullMIQPObj P A zRef '' fullFeasibleSet P)) :
    sInf (fullMIQPObj P A zRef '' fullFeasibleSet P) ≤
        sInf (fullMIQPObj P A zRef '' fullFixedBinaryFeasibleSet P yStar.2.2) ∧
      sInf (fullMIQPObj P A zRef '' fullFixedBinaryFeasibleSet P yStar.2.2) ≤
        sInf (fullMIQPObj P A zRef '' fullFixedFirstStageSet P yStar) := by
  have hSub1 : fullFixedBinaryFeasibleSet P yStar.2.2 ⊆ fullFeasibleSet P :=
    fullFixedBinaryFeasibleSet_subset_fullFeasibleSet P hb
  have hSub2 : fullFixedFirstStageSet P yStar ⊆ fullFixedBinaryFeasibleSet P yStar.2.2 :=
    fullFixedFirstStageSet_subset_fullFixedBinaryFeasibleSet P yStar
  have hNeBin : (fullFixedBinaryFeasibleSet P yStar.2.2).Nonempty := hNe.mono hSub2
  have hBddBin : BddBelow (fullMIQPObj P A zRef '' fullFixedBinaryFeasibleSet P yStar.2.2) :=
    hBdd.mono (Set.image_mono hSub1)
  exact ⟨Optimization.csInf_le_csInf_of_relaxation hSub1 hNeBin hBdd,
    Optimization.csInf_le_csInf_of_relaxation hSub2 hNe hBddBin⟩

end SubproblemComparison

/-! ### Concrete Benders vs. TSA witness with exact cuts and strict subproblem gap -/

section BendersVsTSAWitness

/-- Two-period strictly positive GEP program (`G = 1`, `N = 1`, `T = 2`) where single-cluster
TSA under-sizes capacity `(xP = 2)`, yet TSA's fixed-binary subproblem recovers the exact global
optimum `34` while the fixed-capacity Benders subproblem incurs load-shedding cost `≥ 1023`. -/
noncomputable def bendersVsTSAProgram : GEPProgram 1 1 2 where
  cInv := ![10, 100]
  cP := ![1]
  cNs := 1000
  delta := 1
  etaC := ![1]
  etaD := ![1]
  sInit := ![0]
  pCLower := ![0]
  pCUpper := ![1]
  pDLower := ![0]
  pDUpper := ![1]
  xLower := ![1, 1]
  xUpper := ![10, 10]
  demand := ![1, 3]
  capFactor := ![![1], ![1]]

/-- Single-cluster chronological partition `T₀ = {0, 1}` of `Fin 2`. -/
def singleClusterTwo : Fin 1 → Finset (Fin 2) := ![({0, 1} : Finset (Fin 2))]

theorem isChronologicalClustering_singleClusterTwo :
    IsChronologicalClustering singleClusterTwo where
  nonempty k := by fin_cases k; simp [singleClusterTwo]
  cover t := by fin_cases t <;> exact ⟨0, by decide⟩
  chronological k₁ k₂ hk := by fin_cases k₁; fin_cases k₂; exact absurd hk (lt_irrefl _)

/-- Optimal full-scale schedule for `bendersVsTSAProgram` (`xP = 3`, `xS = 0`, cost `34`). -/
noncomputable def bendersVsTSAOpt : FullDecision 1 1 2 where
  xP := ![3]
  xS := ![0]
  b := ![1, 0]
  p := ![![1], ![3]]
  s := ![![0], ![0], ![0]]
  pC := ![![0], ![0]]
  pD := ![![0], ![0]]
  dNs := ![0, 0]

/-- Aggregated single-cluster decision proposing under-sized capacity `xP = 2`, `b = ![1, 0]`. -/
noncomputable def bendersVsTSAAgg : AggDecision 1 1 1 where
  xP := ![2]
  xS := ![0]
  b := ![1, 0]
  p := ![![2]]
  s := ![![0], ![0]]
  pC := ![![0]]
  pD := ![![0]]
  dNs := ![0]

private theorem isFullFeasible_bendersVsTSAOpt :
    IsFullFeasible bendersVsTSAProgram bendersVsTSAOpt := by
  rw [isFullFeasible_iff]
  refine ⟨?_, fun i ↦ by fin_cases i <;>
    [exact Optimization.isBinary_one; exact Optimization.isBinary_zero]⟩
  constructor
  · intro g; fin_cases g; norm_num [bendersVsTSAOpt]
  · intro n; fin_cases n; norm_num [bendersVsTSAOpt]
  · intro i; fin_cases i <;> norm_num [bendersVsTSAOpt]
  · intro t n; fin_cases t <;> fin_cases n <;> norm_num [bendersVsTSAOpt]
  · intro t n; fin_cases t <;> fin_cases n <;> norm_num [bendersVsTSAOpt]
  · intro t; fin_cases t <;> norm_num [bendersVsTSAOpt]
  · intro t; fin_cases t <;> simp [bendersVsTSAProgram, bendersVsTSAOpt]
  · intro t; ext n; fin_cases n; fin_cases t <;> simp [bendersVsTSAProgram, bendersVsTSAOpt]
  · ext n; fin_cases n; simp [bendersVsTSAProgram, bendersVsTSAOpt]
  · intro t
    rw [GEPProgram.pSLower_def, GEPProgram.pSUpper_def, FullDecision.pS_def,
      concatStoPower_le_concatStoPower_iff, concatStoPower_le_concatStoPower_iff]
    refine ⟨⟨fun n ↦ ?_, fun n ↦ ?_⟩, ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩ <;>
      (fin_cases t <;> fin_cases n <;> norm_num [bendersVsTSAProgram, bendersVsTSAOpt])
  · intro t; refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩ <;>
      (fin_cases t <;> fin_cases n <;> norm_num [bendersVsTSAProgram, bendersVsTSAOpt])
  · intro t; refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩ <;>
      (fin_cases t <;> fin_cases g <;> norm_num [bendersVsTSAProgram, bendersVsTSAOpt])
  · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> (fin_cases i <;>
      norm_num [FullDecision.x_def, concatCap_def, Fin.append, Fin.addCases,
        bendersVsTSAProgram, bendersVsTSAOpt])

private theorem fullMILPObj_bendersVsTSAOpt :
    fullMILPObj bendersVsTSAProgram bendersVsTSAOpt = 34 := by
  rw [fullMILPObj_apply]
  simp [dotProduct, Fin.sum_univ_two, FullDecision.x_def, concatCap_def, Fin.append,
    Fin.addCases, bendersVsTSAProgram, bendersVsTSAOpt]; norm_num

private lemma bendersVsTSA_fullOpCost_lower (z : FullDecision 1 1 2)
    (hz : IsFullContinuousFeasible bendersVsTSAProgram z) :
    4 ≤ fullOpCost bendersVsTSAProgram z ∧
      3001 - 999 * z.xP 0 - 999 * z.xS 0 ≤ fullOpCost bendersVsTSAProgram z := by
  have hOp : fullOpCost bendersVsTSAProgram z =
      z.p 0 0 + z.p 1 0 + 1000 * (z.dNs 0 + z.dNs 1) := by
    simp [fullOpCost_apply, Fin.sum_univ_two, dotProduct, bendersVsTSAProgram]; ring
  have hBal0 : z.p 0 0 + (z.pD 0 0 - z.pC 0 0) + z.dNs 0 = 1 := by
    simpa [bendersVsTSAProgram] using hz.power_balance 0
  have hBal1 : z.p 1 0 + (z.pD 1 0 - z.pC 1 0) + z.dNs 1 = 3 := by
    simpa [bendersVsTSAProgram] using hz.power_balance 1
  have hS0 : z.s 0 0 = 0 := by simpa [bendersVsTSAProgram] using congrFun hz.storage_init 0
  have hS1 : z.s 1 0 = z.s 0 0 + (z.pC 0 0 - z.pD 0 0) := by
    simpa [bendersVsTSAProgram] using congrFun (hz.storage_state 0) 0
  have hS2 : z.s 2 0 = z.s 1 0 + (z.pC 1 0 - z.pD 1 0) := by
    simpa [bendersVsTSAProgram] using congrFun (hz.storage_state 1) 0
  have hS1Le : z.s 1 0 ≤ z.xS 0 := by simpa [bendersVsTSAProgram] using (hz.storage_limits 1).2 0
  have hS2Ge : 0 ≤ z.s 2 0 := (hz.storage_limits 2).1 0
  have hp1Le : z.p 1 0 ≤ z.xP 0 := by simpa [bendersVsTSAProgram] using (hz.gen_limits 1).2 0
  have hpc1 : 0 ≤ z.pC 1 0 := hz.pC_nonneg 1 0
  have hpd1 : 0 ≤ z.pD 1 0 := hz.pD_nonneg 1 0
  have hd0 : 0 ≤ z.dNs 0 := hz.dNs_nonneg 0
  have hd1 : 0 ≤ z.dNs 1 := hz.dNs_nonneg 1
  have hSumGe : 4 ≤ z.p 0 0 + z.p 1 0 + z.dNs 0 + z.dNs 1 := by linarith
  have hD1Ge : 3 - z.xP 0 - z.xS 0 ≤ z.dNs 1 := by linarith
  rw [hOp]; constructor <;> linarith

private theorem bendersVsTSA_twoCuts_valid :
    let cuts : Fin 2 → FirstStageVec 1 1 → ℝ :=
      ![fun _ ↦ 4, fun y ↦ 3001 - 999 * y.1 0 - 999 * y.2.1 0]
    Optimization.IsBendersCutFamily (Prod.fst '' gepBendersCoupledSet bendersVsTSAProgram)
      (bendersOpMILPRecourse bendersVsTSAProgram) cuts := by
  intro cuts k y hy
  rcases hy with ⟨⟨y', w⟩, hMem, rfl⟩
  have hNe : {w' | (y', w') ∈ gepBendersCoupledSet bendersVsTSAProgram}.Nonempty := ⟨w, hMem⟩
  refine Optimization.le_infimalValue hNe fun w' hw' ↦ ?_
  have hLow := bendersVsTSA_fullOpCost_lower (toFullDecision (y', w')) hw'.1
  fin_cases k
  · exact hLow.1
  · exact hLow.2

/-- Joint witness comparing Benders decomposition and Algorithm 1 on `bendersVsTSAProgram`:
1. Two linear Benders cuts achieve the exact full-scale MILP optimum `34`.
2. Fixed-binary TSA subproblem recovers the exact optimum `34`, whereas fixing both `(x, b)` from
   the aggregated model (`xP = 2`, `b = ![1, 0]`) forces cost `≥ 1023 > 34` in Benders. -/
theorem bendersVsTSA_exact_cuts_and_strict_gap :
    let cuts : Fin 2 → FirstStageVec 1 1 → ℝ :=
      ![fun _ ↦ 4, fun y ↦ 3001 - 999 * y.1 0 - 999 * y.2.1 0]
    let yOpt := firstStage bendersVsTSAOpt
    let yAgg := aggFirstStage bendersVsTSAAgg
    Optimization.IsBendersCutFamily (Prod.fst '' gepBendersCoupledSet bendersVsTSAProgram)
        (bendersOpMILPRecourse bendersVsTSAProgram) cuts ∧
      Optimization.BendersMasterFeasible (Prod.fst '' gepBendersCoupledSet bendersVsTSAProgram)
        cuts yOpt 4 ∧
      Optimization.bendersMasterObj (firstStageInvCost bendersVsTSAProgram) yOpt 4 = 34 ∧
      sInf (fullMILPObj bendersVsTSAProgram '' fullFeasibleSet bendersVsTSAProgram) = 34 ∧
      sInf (fullMILPObj bendersVsTSAProgram ''
        fullFixedBinaryFeasibleSet bendersVsTSAProgram yAgg.2.2) = 34 ∧
      (∀ z ∈ fullFixedFirstStageSet bendersVsTSAProgram yAgg,
        1023 ≤ fullMILPObj bendersVsTSAProgram z) ∧
      34 < (1023 : ℝ) := by
  intro cuts yOpt yAgg
  have hOptMin : IsMinOn (fullMILPObj bendersVsTSAProgram) (fullFeasibleSet bendersVsTSAProgram)
      bendersVsTSAOpt := by
    intro z hz
    change fullMILPObj bendersVsTSAProgram bendersVsTSAOpt ≤ fullMILPObj bendersVsTSAProgram z
    rw [fullMILPObj_bendersVsTSAOpt]
    have hLow := bendersVsTSA_fullOpCost_lower z hz.1
    have hInv : fullInvCost bendersVsTSAProgram z = 10 * z.xP 0 + 100 * z.xS 0 := by
      have h0 : z.x 0 = z.xP 0 := FullDecision.x_castAdd z 0
      have h1 : z.x 1 = z.xS 0 := FullDecision.x_natAdd z 0
      simp [fullInvCost_apply, dotProduct, Fin.sum_univ_two, bendersVsTSAProgram, h0, h1]
    rw [fullMILPObj_eq_invCost_add_opCost, hInv]
    have hxP : 0 ≤ z.xP 0 := hz.1.xP_nonneg 0
    have hxS : 0 ≤ z.xS 0 := hz.1.xS_nonneg 0
    linarith [hLow.1, hLow.2]
  have hBinAgg : yAgg.2.2 = bendersVsTSAOpt.b := rfl
  have hSInfOpt : sInf (fullMILPObj bendersVsTSAProgram '' fullFeasibleSet bendersVsTSAProgram) =
      34 := by
    rw [Optimization.sInf_eq_value_of_isMinOn hOptMin isFullFeasible_bendersVsTSAOpt,
      fullMILPObj_bendersVsTSAOpt]
  have hSInfFix : sInf (fullMILPObj bendersVsTSAProgram ''
      fullFixedBinaryFeasibleSet bendersVsTSAProgram yAgg.2.2) = 34 := by
    have hEq := (Optimization.sInf_eq_of_relaxation_exact
      (fullFixedBinaryFeasibleSet_subset_fullFeasibleSet bendersVsTSAProgram
        isFullFeasible_bendersVsTSAOpt.2) hOptMin ⟨isFullFeasible_bendersVsTSAOpt.1, hBinAgg⟩).1
    simpa [hBinAgg, hSInfOpt] using hEq
  refine ⟨bendersVsTSA_twoCuts_valid, ⟨⟨(yOpt, opSchedule bendersVsTSAOpt),
    isFullFeasible_bendersVsTSAOpt, rfl⟩, fun k ↦ by
      fin_cases k <;> norm_num [cuts, firstStage, yOpt, bendersVsTSAOpt]⟩,
    ?_, hSInfOpt, hSInfFix, ?_, by norm_num⟩
  · simp [Optimization.bendersMasterObj_apply, firstStageInvCost, dotProduct, concatCap_def,
      Fin.append, Fin.addCases, firstStage, yOpt, bendersVsTSAProgram, bendersVsTSAOpt]
    norm_num
  · intro z hz
    have hLow := bendersVsTSA_fullOpCost_lower z hz.1
    have hXP : z.xP 0 = 2 := congrFun (congrArg (fun u : FirstStageVec 1 1 ↦ u.1) hz.2) 0
    have hXS : z.xS 0 = 0 := congrFun (congrArg (fun u : FirstStageVec 1 1 ↦ u.2.1) hz.2) 0
    have hInv : fullInvCost bendersVsTSAProgram z = 20 := by
      have h0 : z.x 0 = z.xP 0 := FullDecision.x_castAdd z 0
      have h1 : z.x 1 = z.xS 0 := FullDecision.x_natAdd z 0
      simp [fullInvCost_apply, dotProduct, Fin.sum_univ_two, bendersVsTSAProgram, h0, h1, hXP, hXS]
      norm_num
    rw [fullMILPObj_eq_invCost_add_opCost, hInv]
    linarith [hLow.2]

end BendersVsTSAWitness

end Papers.arxiv_2510_09357
