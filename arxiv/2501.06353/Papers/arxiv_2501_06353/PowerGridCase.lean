module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ovalle, Stefan Mazzadi, Carl D.
   Laird, Ignacio E. Grossmann, Joshua L. Pulsipher, "Event Constrained Programming",
   arXiv:2501.06353, https://arxiv.org/abs/2501.06353v1, DOI:
   https://doi.org/10.1016/j.compchemeng.2025.109145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2501_06353.GDPFormulation
public import TauCeti.Combinatorics.Network.Excess

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# IEEE-14 Power Grid Event-Constrained Capacity Expansion and Pareto Separation

Formalization of the stochastic power-grid capacity-expansion generalized disjunctive program,
its directed `TauCeti.Network` bridge and global power conservation identity, generator and
bidirectional transmission-line safety disjunctions, joint intersection (`Ω_∧`) versus `ATLEAST`
(`Ω_atleast`) event logic and 2-disjunct MIP coupling, Pareto frontier monotonicity, the IEEE-14
benchmark with positive-definite Gaussian demand covariance, and strict Pareto cost separation
from Ovalle, Mazzadi, Laird, Grossmann, and Pulsipher, *Event Constrained Programming*
(`arXiv:2501.06353v1`), proved under standard Lean axioms.

## Main declarations
- **Network & conservation**: `PowerGrid`, `PowerGrid.toTauCetiNetwork`, `gridObjective`,
  `PowerGrid.excessAt_lineAssignment`, `IsGridNodalBalanced`,
  `IsGridNodalBalanced.sum_gen_eq_sum_demand`.
- **Safety disjunctions & logic**: `IsGenSafetyDisjunction`, `IsLineSafetyDisjunction`,
  `isLineSafetyDisjunction_iff_of_nonneg`, `gridSafetyResidual`, `gridIntersectionLogic`,
  `gridAtLeastLogic`, `isAtLeastDisjunct_pair_iff_gridAtLeastLogic`.
- **Feasibility & Pareto frontier**: `IsGridGDPFeasible`, `IsGridDesignFeasible`,
  `isGridDesignFeasible_gridSampleMeasure_iff`, `gridParetoCost`, `gridParetoCost_mono_alpha`,
  `gridParetoCost_mono_atLeast`, `gridParetoCost_atLeast_le_intersection`,
  `gridObjective_lower_bound_of_intersection`.
- **IEEE-14 benchmark**: `ieee14Grid`, `ieee14DemandMean`, `ieee14DemandCov`,
  `posDef_ieee14DemandCov`, `ieee14DemandLaw`, `truncateDemand`,
  `ieee14_strict_pareto_separation`.

## Source correspondence
Anchored to `main.tex` and `appendix.tex` (`arXiv:2501.06353v1`):
- `\label{sec:grid_case}`, `\eqref{eq:grid_objective}`,
  `\eqref{eq:grid_balance}`: `PowerGrid`, `PowerGrid.toTauCetiNetwork`, `gridObjective`,
  `IsGridNodalBalanced`, `IsGridNodalBalanced.sum_gen_eq_sum_demand`.
- `\eqref{eq:gen_disjunction}`, `\eqref{eq:line_disjunction}`, `\eqref{eq:grid_event_constr}`:
  `IsGenSafetyDisjunction`, `IsLineSafetyDisjunction`, `IsGridGDPFeasible`,
  `IsGridDesignFeasible`, `isGridDesignFeasible_gridSampleMeasure_iff`, `truncateDemand`.
- `\eqref{eq:case_joint_logic}`, `\eqref{eq:case_atleast_logic}`, `\label{tab:grid_bounds}`:
  `gridIntersectionLogic`, `gridAtLeastLogic`,
  `gridParetoCost_mono_alpha`, `gridParetoCost_mono_atLeast`,
  `gridParetoCost_atLeast_le_intersection`, `ieee14Grid`, `ieee14DemandMean`, `ieee14DemandCov`,
  `posDef_ieee14DemandCov`, `ieee14DemandLaw`, `ieee14_strict_pareto_separation`.

## Formalization Notes
None.
-/

public section

open Matrix MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2501_06353

/-! ### 1. Directed power grid network, `TauCeti.Network` bridge, and nodal energy balance -/

/-- Directed electric power transmission network on `nN` buses with `nG` generators, `nL`
oriented transmission lines, `nR` demand loads, and nominal safety operating thresholds. -/
@[ext] structure PowerGrid (nN nG nL nR : ℕ) where
  /-- Bus index to which each generator is connected. -/
  genNode : Fin nG → Fin nN
  /-- Bus index at which each demand load is located. -/
  demandNode : Fin nR → Fin nN
  /-- Sending-end bus index of each oriented transmission line. -/
  lineSrc : Fin nL → Fin nN
  /-- Receiving-end bus index of each oriented transmission line. -/
  lineDst : Fin nL → Fin nN
  /-- Nominal safety operating threshold of each generator. -/
  genThreshold : Fin nG → ℝ
  /-- Nominal safety operating threshold of each transmission line. -/
  lineThreshold : Fin nL → ℝ

section NetworkBridge
variable {nN nG nL nR : ℕ}

/-- Arrow family `{j : Fin nL // G.lineSrc j = u ∧ G.lineDst j = v}` of lines from `u` to `v`. -/
abbrev PowerGrid.LineHom (G : PowerGrid nN nG nL nR) (u v : Fin nN) : Type :=
  {j : Fin nL // G.lineSrc j = u ∧ G.lineDst j = v}

/-- Canonical `TauCeti.Network ℝ (Fin nN)` on `G` with symmetric bounds `[-flowBound, flowBound]`,
exposed so its dependent `Hom` projection reduces to `G.LineHom`. -/
@[expose] def PowerGrid.toTauCetiNetwork (G : PowerGrid nN nG nL nR) (flowBound : ℝ)
    (hfb : 0 ≤ flowBound) : TauCeti.Network ℝ (Fin nN) :=
  ⟨G.LineHom, fun _ _ _ ↦ -flowBound, fun _ _ _ ↦ flowBound, fun _ ↦ by linarith⟩
@[simp, grind =] lemma PowerGrid.toTauCetiNetwork_Hom (G : PowerGrid nN nG nL nR) (b : ℝ)
    (hb : 0 ≤ b) : (G.toTauCetiNetwork b hb).Hom = G.LineHom := rfl
@[simp, grind =] lemma PowerGrid.toTauCetiNetwork_lower (G : PowerGrid nN nG nL nR) (b : ℝ)
    (hb : 0 ≤ b) {u v : Fin nN} (e : G.LineHom u v) :
    (G.toTauCetiNetwork b hb).lower e = -b := rfl
@[simp, grind =] lemma PowerGrid.toTauCetiNetwork_upper (G : PowerGrid nN nG nL nR) (b : ℝ)
    (hb : 0 ≤ b) {u v : Fin nN} (e : G.LineHom u v) : (G.toTauCetiNetwork b hb).upper e = b := rfl

/-- Arrow assignment on `G.LineHom` induced by a line-flow vector `qL : Fin nL → ℝ`. -/
def PowerGrid.lineAssignment (G : PowerGrid nN nG nL nR) (qL : Fin nL → ℝ) :
    TauCeti.Assignment G.LineHom ℝ := fun _ _ e ↦ qL e.1
@[simp, grind =] lemma PowerGrid.lineAssignment_apply (G : PowerGrid nN nG nL nR)
    (qL : Fin nL → ℝ) {u v : Fin nN} (e : G.LineHom u v) :
    G.lineAssignment qL e = qL e.1 := by rfl

private lemma sum_fiber_eq_univ {k m : ℕ} (f : Fin k → Fin m) (v : Fin k → ℝ) :
    (∑ n : Fin m, ∑ i ∈ Finset.univ.filter (fun i ↦ f i = n), v i) = ∑ i : Fin k, v i :=
  Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) v

/-- `TauCeti.excessAt` on `G.lineAssignment qL` equals net transmission line inflow at bus `n`. -/
theorem PowerGrid.excessAt_lineAssignment (G : PowerGrid nN nG nL nR) (qL : Fin nL → ℝ)
    (n : Fin nN) : TauCeti.excessAt (G.lineAssignment qL) n =
      (∑ j ∈ Finset.univ.filter (fun j ↦ G.lineDst j = n), qL j) -
        ∑ j ∈ Finset.univ.filter (fun j ↦ G.lineSrc j = n), qL j := by
  have hsub (u v : Fin nN) : (∑ e : G.LineHom u v, qL e.1) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ G.lineSrc j = u ∧ G.lineDst j = v), qL j :=
    (Finset.sum_subtype _ (fun _ ↦ by simp) qL).symm
  rw [TauCeti.excessAt_def]; simp only [PowerGrid.lineAssignment_apply, hsub, Finset.sum_filter]
  congr 1 <;>
    { rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp_all }

/-- Total capacity-expansion objective `(∑ i, zG i) + ∑ j, zL j`. -/
def gridObjective {nG nL : ℕ} (zG : Fin nG → ℝ) (zL : Fin nL → ℝ) : ℝ := (∑ i, zG i) + ∑ j, zL j
@[simp, grind =] lemma gridObjective_apply {nG nL : ℕ} (zG : Fin nG → ℝ) (zL : Fin nL → ℝ) :
    gridObjective zG zL = (∑ i, zG i) + ∑ j, zL j := by rfl

/-- Nodal power-balance constraint at every bus `n : Fin nN`. -/
def IsGridNodalBalanced (G : PowerGrid nN nG nL nR) (qL : Fin nL → ℝ) (qG : Fin nG → ℝ)
    (ξ : Fin nR → ℝ) : Prop :=
  ∀ n : Fin nN, (∑ j ∈ Finset.univ.filter (fun j ↦ G.lineDst j = n), qL j) -
    (∑ j ∈ Finset.univ.filter (fun j ↦ G.lineSrc j = n), qL j) +
    (∑ i ∈ Finset.univ.filter (fun i ↦ G.genNode i = n), qG i) -
    (∑ r ∈ Finset.univ.filter (fun r ↦ G.demandNode r = n), ξ r) = 0
@[simp, grind =] theorem isGridNodalBalanced_iff {G : PowerGrid nN nG nL nR} {qL : Fin nL → ℝ}
    {qG : Fin nG → ℝ} {ξ : Fin nR → ℝ} : IsGridNodalBalanced G qL qG ξ ↔ ∀ n : Fin nN,
      (∑ j ∈ Finset.univ.filter (fun j ↦ G.lineDst j = n), qL j) -
        (∑ j ∈ Finset.univ.filter (fun j ↦ G.lineSrc j = n), qL j) +
        (∑ i ∈ Finset.univ.filter (fun i ↦ G.genNode i = n), qG i) -
        (∑ r ∈ Finset.univ.filter (fun r ↦ G.demandNode r = n), ξ r) = 0 := by exact Iff.rfl

/-- Reformulation of `IsGridNodalBalanced` via `TauCeti.excessAt` on `G.lineAssignment qL`. -/
theorem isGridNodalBalanced_iff_excessAt {G : PowerGrid nN nG nL nR} {qL : Fin nL → ℝ}
    {qG : Fin nG → ℝ} {ξ : Fin nR → ℝ} : IsGridNodalBalanced G qL qG ξ ↔
      ∀ n : Fin nN, TauCeti.excessAt (G.lineAssignment qL) n +
        (∑ i ∈ Finset.univ.filter (fun i ↦ G.genNode i = n), qG i) -
        (∑ r ∈ Finset.univ.filter (fun r ↦ G.demandNode r = n), ξ r) = 0 := by
  rw [isGridNodalBalanced_iff]; exact forall_congr' fun n ↦ by rw [G.excessAt_lineAssignment]

/-- Global power conservation: summing nodal balance over all buses cancels every internal line
flow `qL j` between `G.lineDst j` and `G.lineSrc j`, forcing `(∑ i, qG i) = ∑ r, ξ r`. -/
theorem IsGridNodalBalanced.sum_gen_eq_sum_demand {G : PowerGrid nN nG nL nR} {qL : Fin nL → ℝ}
    {qG : Fin nG → ℝ} {ξ : Fin nR → ℝ} (hbal : IsGridNodalBalanced G qL qG ξ) :
    (∑ i : Fin nG, qG i) = ∑ r : Fin nR, ξ r := by
  have hsum := Finset.sum_eq_zero (s := Finset.univ) fun n _ ↦ hbal n
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_fiber_eq_univ G.lineDst qL,
    sum_fiber_eq_univ G.lineSrc qL, sum_fiber_eq_univ G.genNode qG,
    sum_fiber_eq_univ G.demandNode ξ] at hsum; linarith
end NetworkBridge

/-! ### 2. Generator 2-disjunction, line 3-disjunction, and residual vector -/

section SafetyDisjunctions
/-- Two-term GDP safety disjunction for generator `i` at threshold `qBarG + zGi`. -/
def IsGenSafetyDisjunction (qBarG zGi qGi : ℝ) (YGi : Bool) : Prop :=
  (YGi = true ∧ qGi ≤ qBarG + zGi) ∨ (YGi = false ∧ qBarG + zGi < qGi)
theorem isGenSafetyDisjunction_iff_isGDPConstraintDisjunction {qBarG zGi qGi : ℝ} {YGi : Bool} :
    IsGenSafetyDisjunction qBarG zGi qGi YGi ↔
      IsGDPConstraintDisjunction (qGi - (qBarG + zGi)) YGi := by
  rw [IsGenSafetyDisjunction, isGDPConstraintDisjunction_def, sub_nonpos, sub_pos]
/-- Exact Boolean characterization `IsGenSafetyDisjunction ↔ YGi = decide (qGi ≤ qBarG + zGi)`. -/
@[simp, grind =] theorem isGenSafetyDisjunction_iff {qBarG zGi qGi : ℝ} {YGi : Bool} :
    IsGenSafetyDisjunction qBarG zGi qGi YGi ↔ YGi = decide (qGi ≤ qBarG + zGi) := by
  rw [isGenSafetyDisjunction_iff_isGDPConstraintDisjunction,
    isGDPConstraintDisjunction_iff_eq_decide]; simp only [sub_nonpos]
theorem existsUnique_isGenSafetyDisjunction (qBarG zGi qGi : ℝ) :
    ∃! YGi : Bool, IsGenSafetyDisjunction qBarG zGi qGi YGi :=
  ⟨_, isGenSafetyDisjunction_iff.mpr rfl, fun _ h ↦ isGenSafetyDisjunction_iff.mp h⟩

/-- Three-term GDP safety disjunction for bidirectional line `j` under `EXACTLY(1)`. -/
def IsLineSafetyDisjunction (qBarL zLj qLj : ℝ) (YL Yl YU : Bool) : Prop :=
  logicExactly 1 ![YL, Yl, YU] = true ∧ (YL = true → qLj < -qBarL - zLj) ∧
    (Yl = true → -qBarL - zLj ≤ qLj ∧ qLj ≤ qBarL + zLj) ∧ (YU = true → qBarL + zLj < qLj)
private lemma logicExactly_one_triple (a b c : Bool) :
    logicExactly 1 ![a, b, c] = ((a && !b && !c) || (!a && b && !c) || (!a && !b && c)) := by
  rw [logicExactly_apply]; cases a <;> cases b <;> cases c <;> decide
/-- Explicit three-branch expansion of `IsLineSafetyDisjunction`. -/
theorem isLineSafetyDisjunction_iff_or {qBarL zLj qLj : ℝ} {YL Yl YU : Bool} :
    IsLineSafetyDisjunction qBarL zLj qLj YL Yl YU ↔
      (YL = true ∧ Yl = false ∧ YU = false ∧ qLj < -qBarL - zLj) ∨
      (YL = false ∧ Yl = true ∧ YU = false ∧ -qBarL - zLj ≤ qLj ∧ qLj ≤ qBarL + zLj) ∨
      (YL = false ∧ Yl = false ∧ YU = true ∧ qBarL + zLj < qLj) := by
  rw [IsLineSafetyDisjunction, logicExactly_one_triple]
  cases YL <;> cases Yl <;> cases YU <;> simp

/-- Partition and pairwise disjointness of `(-∞, -B)`, `[-B, B]`, and `(B, +∞)` when `0 ≤ B`. -/
theorem lineIntervals_partition_and_disjoint {B : ℝ} (hB : 0 ≤ B) :
    Iio (-B) ∪ Icc (-B) B ∪ Ioi B = (univ : Set ℝ) ∧ Disjoint (Iio (-B)) (Icc (-B) B) ∧
      Disjoint (Icc (-B) B) (Ioi B) ∧ Disjoint (Iio (-B)) (Ioi B) :=
  ⟨ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ (lt_or_ge x (-B)).elim (Or.inl ∘ Or.inl)
    fun hge ↦ (le_or_gt x B).elim (fun hle ↦ Or.inl (Or.inr ⟨hge, hle⟩)) Or.inr⟩,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.out, h2.1],
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.out],
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.out, h2.out]⟩

/-- When `0 ≤ qBarL + zLj`, `(YL || Yl || YU) = true` and the one-way disjunct implications
automatically force `logicExactly 1 ![YL, Yl, YU] = true`. -/
theorem logicExactly_one_of_line_implications {qBarL zLj qLj : ℝ} (hB : 0 ≤ qBarL + zLj)
    {YL Yl YU : Bool} (hor : (YL || Yl || YU) = true) (hL : YL = true → qLj < -qBarL - zLj)
    (hl : Yl = true → -qBarL - zLj ≤ qLj ∧ qLj ≤ qBarL + zLj)
    (hU : YU = true → qBarL + zLj < qLj) : logicExactly 1 ![YL, Yl, YU] = true := by
  rw [logicExactly_one_triple]; cases YL <;> cases Yl <;> cases YU <;> simp_all <;> linarith

/-- Sharpness of `0 ≤ qBarL + zLj`: when `qBarL + zLj < 0`, `(true, false, true)` satisfies all
three one-way implications at `qLj = 0` while violating `logicExactly 1`. -/
theorem not_logicExactly_one_of_neg_line_bound {qBarL zLj : ℝ} (hneg : qBarL + zLj < 0) :
    (true = true → (0 : ℝ) < -qBarL - zLj) ∧
      (false = true → -qBarL - zLj ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ qBarL + zLj) ∧
      (true = true → qBarL + zLj < (0 : ℝ)) ∧ logicExactly 1 ![true, false, true] = false := by
  rw [logicExactly_one_triple]; exact ⟨fun _ ↦ by linarith, by simp, fun _ ↦ hneg, rfl⟩

/-- Exact Boolean characterization of `IsLineSafetyDisjunction` when `0 ≤ qBarL + zLj`. -/
theorem isLineSafetyDisjunction_iff_of_nonneg {qBarL zLj qLj : ℝ} (hB : 0 ≤ qBarL + zLj)
    {YL Yl YU : Bool} : IsLineSafetyDisjunction qBarL zLj qLj YL Yl YU ↔
      YL = decide (qLj < -qBarL - zLj) ∧ Yl = decide (|qLj| ≤ qBarL + zLj) ∧
        YU = decide (qBarL + zLj < qLj) := by
  have habs : (|qLj| ≤ qBarL + zLj) ↔ (-qBarL - zLj ≤ qLj ∧ qLj ≤ qBarL + zLj) := by
    rw [abs_le]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩
  rw [isLineSafetyDisjunction_iff_or]; simp only [habs]
  by_cases h1 : qLj < -qBarL - zLj <;> by_cases h2 : qLj ≤ qBarL + zLj <;>
    cases YL <;> cases Yl <;> cases YU <;> simp [h1, h2, not_le.mpr, not_lt.mp] <;> linarith

/-- Unique solvability of `IsLineSafetyDisjunction` for all `qLj : ℝ` when `0 ≤ qBarL + zLj`. -/
theorem existsUnique_isLineSafetyDisjunction {qBarL zLj : ℝ} (hB : 0 ≤ qBarL + zLj) (qLj : ℝ) :
    ∃! b : Bool × Bool × Bool, IsLineSafetyDisjunction qBarL zLj qLj b.1 b.2.1 b.2.2 :=
  ⟨(_, _, _), (isLineSafetyDisjunction_iff_of_nonneg hB).mpr ⟨rfl, rfl, rfl⟩, fun ⟨_, _, _⟩ h ↦ by
    rcases (isLineSafetyDisjunction_iff_of_nonneg hB).mp h with ⟨rfl, rfl, rfl⟩; rfl⟩

/-- Combined `(nG + nL)`-component safety residual vector for generators and lines. -/
def gridSafetyResidual {nN nG nL nR : ℕ} (G : PowerGrid nN nG nL nR)
    (zG : Fin nG → ℝ) (zL : Fin nL → ℝ) (qG : Fin nG → ℝ) (qL : Fin nL → ℝ) : Fin (nG + nL) → ℝ :=
  Fin.append (fun i ↦ qG i - (G.genThreshold i + zG i))
    (fun j ↦ |qL j| - (G.lineThreshold j + zL j))
@[simp, grind =] lemma gridSafetyResidual_castAdd {nN nG nL nR : ℕ} (G : PowerGrid nN nG nL nR)
    (zG : Fin nG → ℝ) (zL : Fin nL → ℝ) (qG : Fin nG → ℝ) (qL : Fin nL → ℝ) (i : Fin nG) :
    gridSafetyResidual G zG zL qG qL (Fin.castAdd nL i) = qG i - (G.genThreshold i + zG i) := by
  simp [gridSafetyResidual]
@[simp, grind =] lemma gridSafetyResidual_natAdd {nN nG nL nR : ℕ} (G : PowerGrid nN nG nL nR)
    (zG : Fin nG → ℝ) (zL : Fin nL → ℝ) (qG : Fin nG → ℝ) (qL : Fin nL → ℝ) (j : Fin nL) :
    gridSafetyResidual G zG zL qG qL (Fin.natAdd nG j) = |qL j| - (G.lineThreshold j + zL j) := by
  simp [gridSafetyResidual]
end SafetyDisjunctions

/-! ### 3. Intersection vs `ATLEAST` event logic, MIP coupling, and Pareto monotonicity -/

section EventLogicAndPareto
/-- Classical joint intersection event logic `Ω_∧` over all generator and line safety limits. -/
def gridIntersectionLogic (nG nL : ℕ) : EventLogic (nG + nL) := logicAll
lemma gridIntersectionLogic_def (nG nL : ℕ) :
    gridIntersectionLogic nG nL = (logicAll : EventLogic (nG + nL)) := by rfl
@[simp, grind =] theorem gridIntersectionLogic_append_eq_true_iff {nG nL : ℕ}
    {YG : Fin nG → Bool} {Yl : Fin nL → Bool} :
    gridIntersectionLogic nG nL (Fin.append YG Yl) = true ↔
      (∀ i, YG i = true) ∧ (∀ j, Yl j = true) := by
  rw [gridIntersectionLogic_def, logicAll_eq_true_iff, Fin.forall_fin_add]; simp

/-- Domain-specific `ATLEAST` grid event logic `Ω_atleast(YG, Yl; mG, mL)`. -/
def gridAtLeastLogic (nG nL mG mL : ℕ) : EventLogic (nG + nL) :=
  fun b ↦ logicAtLeast mG (fun i : Fin nG ↦ b (Fin.castAdd nL i)) &&
    logicAtLeast mL (fun j : Fin nL ↦ b (Fin.natAdd nG j))
@[simp, grind =] lemma gridAtLeastLogic_apply {nG nL mG mL : ℕ} (b : Fin (nG + nL) → Bool) :
    gridAtLeastLogic nG nL mG mL b = (logicAtLeast mG (fun i : Fin nG ↦ b (Fin.castAdd nL i)) &&
      logicAtLeast mL (fun j : Fin nL ↦ b (Fin.natAdd nG j))) := by rfl
lemma gridAtLeastLogic_append {nG nL mG mL : ℕ}
    (YG : Fin nG → Bool) (Yl : Fin nL → Bool) : gridAtLeastLogic nG nL mG mL (Fin.append YG Yl) =
      (logicAtLeast mG YG && logicAtLeast mL Yl) := by simp [gridAtLeastLogic_apply]

/-- Setting `mG = nG` and `mL = nL` in `gridAtLeastLogic` recovers `gridIntersectionLogic`. -/
theorem gridAtLeastLogic_full_eq_gridIntersectionLogic (nG nL : ℕ) :
    gridAtLeastLogic nG nL nG nL = gridIntersectionLogic nG nL := by
  ext b; apply Bool.eq_iff_iff.mpr
  rw [gridAtLeastLogic_apply, logicAtLeast_card_eq_logicAll, logicAtLeast_card_eq_logicAll,
    Bool.and_eq_true, logicAll_eq_true_iff, logicAll_eq_true_iff, gridIntersectionLogic_def,
    logicAll_eq_true_iff, Fin.forall_fin_add]
theorem isMonotoneLogic_gridIntersectionLogic (nG nL : ℕ) :
    IsMonotoneLogic (gridIntersectionLogic nG nL) := isMonotoneLogic_logicAll
/-- `gridAtLeastLogic nG nL mG mL` is a monotone event-logic operator for all `(mG, mL)`. -/
theorem isMonotoneLogic_gridAtLeastLogic (nG nL mG mL : ℕ) :
    IsMonotoneLogic (gridAtLeastLogic nG nL mG mL) :=
  isMonotoneLogic_iff.mpr fun _ _ h ↦ by
    simp only [Bool.le_iff_imp, gridAtLeastLogic_apply, Bool.and_eq_true]
    exact fun ⟨hG, hL⟩ ↦ ⟨Bool.le_iff_imp.mp
      (isMonotoneLogic_iff.mp (isMonotoneLogic_logicAtLeast mG) fun _ ↦ h _) hG,
      Bool.le_iff_imp.mp
        (isMonotoneLogic_iff.mp (isMonotoneLogic_logicAtLeast mL) fun _ ↦ h _) hL⟩
/-- Increasing `(mG, mL)` makes `gridAtLeastLogic` pointwise more restrictive. -/
theorem gridAtLeastLogic_anti {nG nL mG₁ mG₂ mL₁ mL₂ : ℕ} (hmG : mG₁ ≤ mG₂) (hmL : mL₁ ≤ mL₂) :
    gridAtLeastLogic nG nL mG₂ mL₂ ≤ gridAtLeastLogic nG nL mG₁ mL₁ := fun _ ↦ by
  simp only [Bool.le_iff_imp, gridAtLeastLogic_apply, Bool.and_eq_true]
  exact fun ⟨hG, hL⟩ ↦ ⟨Bool.le_iff_imp.mp (logicAtLeast_anti_threshold hmG _) hG,
    Bool.le_iff_imp.mp (logicAtLeast_anti_threshold hmL _) hL⟩
/-- Whenever `mG ≤ nG` and `mL ≤ nL`, `gridIntersectionLogic ≤ gridAtLeastLogic nG nL mG mL`. -/
theorem gridIntersectionLogic_le_gridAtLeastLogic {nG nL mG mL : ℕ}
    (hmG : mG ≤ nG) (hmL : mL ≤ nL) :
    gridIntersectionLogic nG nL ≤ gridAtLeastLogic nG nL mG mL := by
  rw [← gridAtLeastLogic_full_eq_gridIntersectionLogic]; exact gridAtLeastLogic_anti hmG hmL
/-- Strictness of `gridIntersectionLogic ≤ gridAtLeastLogic` on `(5, 20; 4, 19)`. -/
theorem not_gridAtLeastLogic_le_gridIntersectionLogic :
    ¬ (gridAtLeastLogic 5 20 4 19 ≤ gridIntersectionLogic 5 20) := fun h ↦ by
  let b := Fin.append (![false, true, true, true, true] : Fin 5 → Bool) (fun _ : Fin 20 ↦ true)
  have h1 : gridAtLeastLogic 5 20 4 19 b = true := by
    rw [gridAtLeastLogic_append, logicAtLeast_apply, logicAtLeast_apply]; decide
  exact Bool.false_ne_true ((gridIntersectionLogic_append_eq_true_iff.mp
    (Bool.le_iff_imp.mp (h b) h1)).1 0)

/-- Exact coupling of the two-disjunct `ATLEAST` MIP encoding on binary `(yG, yL)`. -/
theorem isAtLeastDisjunct_pair_iff_gridAtLeastLogic {nG nL mG mL : ℕ}
    {yG : Fin nG → ℝ} {yL : Fin nL → ℝ} {wG wL : Bool}
    (hyG : ∀ i, Optimization.IsBinary (yG i)) (hyL : ∀ j, Optimization.IsBinary (yL j)) :
    (IsAtLeastDisjunct mG yG wG ∧ IsAtLeastDisjunct mL yL wL) ↔
      (wG = logicAtLeast mG (fun i ↦ decide (yG i = 1)) ∧
        wL = logicAtLeast mL (fun j ↦ decide (yL j = 1)) ∧
        (wG && wL) = gridAtLeastLogic nG nL mG mL
          (Fin.append (fun i ↦ decide (yG i = 1)) (fun j ↦ decide (yL j = 1)))) := by
  rw [isAtLeastDisjunct_iff hyG, isAtLeastDisjunct_iff hyL, gridAtLeastLogic_append]
  exact ⟨fun ⟨hG, hL⟩ ↦ ⟨hG.symm, hL.symm, by rw [hG, hL]⟩, fun ⟨hG, hL, _⟩ ↦ ⟨hG.symm, hL.symm⟩⟩

section DesignFeasibility
variable {nN nG nL nR N : ℕ} {D : Type*} [MeasurableSpace D] {G : PowerGrid nN nG nL nR}
  {P : Measure D} {ξ : D → Fin nR → ℝ} {Ω : EventLogic (nG + nL)} {α : ℝ}
  {zG : Fin nG → ℝ} {zL : Fin nL → ℝ}

/-- Box constraints `zG i ∈ [0, 300]` and `zL j ∈ [0, 100]` on installed capacity expansions. -/
def IsGridCapacityBoxFeasible (zG : Fin nG → ℝ) (zL : Fin nL → ℝ) : Prop :=
  (∀ i, zG i ∈ Icc (0 : ℝ) 300) ∧ ∀ j, zL j ∈ Icc (0 : ℝ) 100
@[simp, grind =] theorem isGridCapacityBoxFeasible_iff : IsGridCapacityBoxFeasible zG zL ↔
    (∀ i, zG i ∈ Icc (0 : ℝ) 300) ∧ ∀ j, zL j ∈ Icc (0 : ℝ) 100 := by exact Iff.rfl
theorem IsGridCapacityBoxFeasible.gridObjective_nonneg (hbox : IsGridCapacityBoxFeasible zG zL) :
    0 ≤ gridObjective zG zL :=
  add_nonneg (Finset.sum_nonneg fun i _ ↦ (hbox.1 i).1) (Finset.sum_nonneg fun j _ ↦ (hbox.2 j).1)

/-- Operational dispatch feasibility: `qG ∈ [0, 632]`, `qL ∈ [-150, 150]`, and nodal balance. -/
def IsGridDispatchFeasible (G : PowerGrid nN nG nL nR) (qG : Fin nG → ℝ) (qL : Fin nL → ℝ)
    (d : Fin nR → ℝ) : Prop :=
  (∀ i, qG i ∈ Icc (0 : ℝ) 632) ∧ (∀ j, qL j ∈ Icc (-150 : ℝ) 150) ∧ IsGridNodalBalanced G qL qG d
@[simp, grind =] theorem isGridDispatchFeasible_iff {qG : Fin nG → ℝ} {qL : Fin nL → ℝ}
    {d : Fin nR → ℝ} : IsGridDispatchFeasible G qG qL d ↔ (∀ i, qG i ∈ Icc (0 : ℝ) 632) ∧
      (∀ j, qL j ∈ Icc (-150 : ℝ) 150) ∧ IsGridNodalBalanced G qL qG d := by exact Iff.rfl

/-- Full infinite-dimensional GDP power-grid formulation with explicit Boolean disjunction
variables `(YG, YL, Yl, YU, W)` coupled to `Ω` and expectation threshold `α`. -/
def IsGridGDPFeasible (G : PowerGrid nN nG nL nR) (P : Measure D) (ξ : D → Fin nR → ℝ)
    (Ω : EventLogic (nG + nL)) (α : ℝ) (zG : Fin nG → ℝ) (zL : Fin nL → ℝ) : Prop :=
  IsGridCapacityBoxFeasible zG zL ∧
    ∃ (qG : D → Fin nG → ℝ) (qL : D → Fin nL → ℝ) (YG : D → Fin nG → Bool)
      (YL Yl YU : D → Fin nL → Bool) (W : D → Bool),
      (∀ i, Measurable fun d ↦ qG d i) ∧ (∀ j, Measurable fun d ↦ qL d j) ∧
      (∀ d, IsGridDispatchFeasible G (qG d) (qL d) (ξ d)) ∧
      (∀ d i, IsGenSafetyDisjunction (G.genThreshold i) (zG i) (qG d i) (YG d i)) ∧
      (∀ d j, IsLineSafetyDisjunction (G.lineThreshold j) (zL j) (qL d j)
        (YL d j) (Yl d j) (YU d j)) ∧
      (∀ d, (W d = true ↔ Ω (Fin.append (YG d) (Yl d)) = true)) ∧
      MeasurableSet {d | W d = true} ∧ α ≤ ∫ d, (if W d = true then (1 : ℝ) else 0) ∂P

/-- Measure-theoretic event-constrained power-grid design feasibility over `(P, ξ)`. -/
def IsGridDesignFeasible (G : PowerGrid nN nG nL nR) (P : Measure D) (ξ : D → Fin nR → ℝ)
    (Ω : EventLogic (nG + nL)) (α : ℝ) (zG : Fin nG → ℝ) (zL : Fin nL → ℝ) : Prop :=
  IsGridCapacityBoxFeasible zG zL ∧ ∃ (qG : D → Fin nG → ℝ) (qL : D → Fin nL → ℝ),
    (∀ i, Measurable fun d ↦ qG d i) ∧ (∀ j, Measurable fun d ↦ qL d j) ∧
    (∀ d, IsGridDispatchFeasible G (qG d) (qL d) (ξ d)) ∧
    IsMeasureEventFeasible P Ω (fun k d ↦ gridSafetyResidual G zG zL (qG d) (qL d) k) α
@[simp, grind =] theorem isGridDesignFeasible_iff : IsGridDesignFeasible G P ξ Ω α zG zL ↔
    IsGridCapacityBoxFeasible zG zL ∧ ∃ (qG : D → Fin nG → ℝ) (qL : D → Fin nL → ℝ),
      (∀ i, Measurable fun d ↦ qG d i) ∧ (∀ j, Measurable fun d ↦ qL d j) ∧
      (∀ d, IsGridDispatchFeasible G (qG d) (qL d) (ξ d)) ∧
      IsMeasureEventFeasible P Ω (fun k d ↦ gridSafetyResidual G zG zL (qG d) (qL d) k) α := by
  exact Iff.rfl

private lemma measurable_gridSafetyResidual (G : PowerGrid nN nG nL nR)
    (zG : Fin nG → ℝ) (zL : Fin nL → ℝ) {qG : D → Fin nG → ℝ} {qL : D → Fin nL → ℝ}
    (hqG : ∀ i, Measurable fun d ↦ qG d i) (hqL : ∀ j, Measurable fun d ↦ qL d j) :
    ∀ k : Fin (nG + nL), Measurable fun d ↦ gridSafetyResidual G zG zL (qG d) (qL d) k :=
  Fin.addCases (fun i ↦ by simp only [gridSafetyResidual_castAdd]; exact (hqG i).sub_const _)
    fun j ↦ by
      simp only [gridSafetyResidual_natAdd]
      exact (continuous_abs.measurable.comp (hqL j)).sub_const _

private lemma integral_ite_true_eq {P : Measure D} {W : D → Bool} {S : Set D}
    (hS : {d | W d = true} = S) (hm : MeasurableSet S) :
    ∫ d, (if W d = true then (1 : ℝ) else 0) ∂P = P.real S := by
  have hfn : (fun d ↦ if W d = true then (1 : ℝ) else 0) = S.indicator (1 : D → ℝ) := by
    ext d; by_cases hW : W d = true <;> simp [hW, ← hS]
  rw [hfn, integral_indicator_one hm]

/-- Equivalence of `IsGridGDPFeasible` and `IsGridDesignFeasible` when `0 ≤ G.lineThreshold`. -/
theorem isGridGDPFeasible_iff_isGridDesignFeasible (hLine : ∀ j, 0 ≤ G.lineThreshold j) :
    IsGridGDPFeasible G P ξ Ω α zG zL ↔ IsGridDesignFeasible G P ξ Ω α zG zL := by
  refine and_congr_right fun hbox ↦ ⟨?_, ?_⟩
  · rintro ⟨qG, qL, YG, YL, Yl, YU, W, hqG, hqL, hdisp, hgen, hline, hWiff, hWmeas, hint⟩
    have hcb (d) : Fin.append (YG d) (Yl d) =
        constraintBool (fun k d' ↦ gridSafetyResidual G zG zL (qG d') (qL d') k) d :=
      funext (Fin.addCases (fun i ↦ by simp [isGenSafetyDisjunction_iff.mp (hgen d i)]) fun j ↦ by
        simp [((isLineSafetyDisjunction_iff_of_nonneg
          (add_nonneg (hLine j) (hbox.2 j).1)).mp (hline d j)).2.1])
    have hset : {d | W d = true} =
        eventSatisfiedSet Ω (fun k d ↦ gridSafetyResidual G zG zL (qG d) (qL d) k) := by
      ext d; simp [hWiff d, hcb d]
    rw [integral_ite_true_eq hset (hset ▸ hWmeas)] at hint
    exact ⟨qG, qL, hqG, hqL, hdisp, isMeasureEventFeasible_iff.mpr hint⟩
  · rintro ⟨qG, qL, hqG, hqL, hdisp, hfeas⟩
    let YG : D → Fin nG → Bool := fun d i ↦ decide (qG d i ≤ G.genThreshold i + zG i)
    let Yl : D → Fin nL → Bool := fun d j ↦ decide (|qL d j| ≤ G.lineThreshold j + zL j)
    have hset : {d | Ω (Fin.append (YG d) (Yl d)) = true} =
        eventSatisfiedSet Ω (fun k d ↦ gridSafetyResidual G zG zL (qG d) (qL d) k) := by
      ext d; have hcb : Fin.append (YG d) (Yl d) =
          constraintBool (fun k d' ↦ gridSafetyResidual G zG zL (qG d') (qL d') k) d :=
        funext (Fin.addCases (fun i ↦ by simp [YG]) fun j ↦ by simp [Yl]); simp [hcb]
    have hm := measurableSet_eventSatisfiedSet Ω _ (measurable_gridSafetyResidual G zG zL hqG hqL)
    refine ⟨qG, qL, YG, fun d j ↦ decide (qL d j < -G.lineThreshold j - zL j), Yl,
      fun d j ↦ decide (G.lineThreshold j + zL j < qL d j), fun d ↦ Ω (Fin.append (YG d) (Yl d)),
      hqG, hqL, hdisp, fun _ _ ↦ isGenSafetyDisjunction_iff.mpr rfl, fun d j ↦
        (isLineSafetyDisjunction_iff_of_nonneg (add_nonneg (hLine j) (hbox.2 j).1)).mpr
          ⟨rfl, rfl, rfl⟩, fun _ ↦ Iff.rfl, hset ▸ hm, ?_⟩
    rw [integral_ite_true_eq hset hm]; exact isMeasureEventFeasible_iff.mp hfeas

/-- Uniform empirical probability measure on `Fin N` indexing SAA scenarios. -/
noncomputable abbrev gridSampleMeasure (N : ℕ) : Measure (Fin N) :=
  TauCeti.Probability.empiricalFiniteMeasure (fun s : Fin N ↦ s)

/-- Under `gridSampleMeasure N`, `IsGridDesignFeasible` reduces to SAA sample feasibility. -/
theorem isGridDesignFeasible_gridSampleMeasure_iff (G : PowerGrid nN nG nL nR)
    (ξSample : Fin N → Fin nR → ℝ) (Ω : EventLogic (nG + nL)) (α : ℝ)
    (zG : Fin nG → ℝ) (zL : Fin nL → ℝ) :
    IsGridDesignFeasible G (gridSampleMeasure N) ξSample Ω α zG zL ↔
      IsGridCapacityBoxFeasible zG zL ∧ ∃ (qG : Fin N → Fin nG → ℝ) (qL : Fin N → Fin nL → ℝ),
        (∀ s, IsGridDispatchFeasible G (qG s) (qL s) (ξSample s)) ∧
        IsSampleEventFeasible (fun s : Fin N ↦ s) Ω
          (fun k s ↦ gridSafetyResidual G zG zL (qG s) (qL s) k) α := by
  refine and_congr_right fun _ ↦ ⟨fun ⟨qG, qL, hqG, hqL, hd, hm_ev⟩ ↦ ⟨qG, qL, hd,
    (isSampleEventFeasible_iff_empiricalFiniteMeasure _ Ω _ α
      (measurableSet_eventSatisfiedSet Ω _ (measurable_gridSafetyResidual G zG zL hqG hqL))).mpr
        hm_ev⟩, fun ⟨qG, qL, hd, hsamp⟩ ↦ ?_⟩
  have hqG : ∀ i, Measurable fun s : Fin N ↦ qG s i := fun _ ↦ measurable_of_finite _
  have hqL : ∀ j, Measurable fun s : Fin N ↦ qL s j := fun _ ↦ measurable_of_finite _
  have hm := measurableSet_eventSatisfiedSet Ω _ (measurable_gridSafetyResidual G zG zL hqG hqL)
  exact ⟨qG, qL, hqG, hqL, hd,
    (isSampleEventFeasible_iff_empiricalFiniteMeasure _ Ω _ α hm).mp hsamp⟩

/-- Pareto feasibility monotonicity when lowering `α₁ ≤ α₂`. -/
theorem IsGridDesignFeasible.mono_alpha {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (hfeas : IsGridDesignFeasible G P ξ Ω α₂ zG zL) : IsGridDesignFeasible G P ξ Ω α₁ zG zL :=
  ⟨hfeas.1, let ⟨qG, qL, hqG, hqL, hd, he⟩ := hfeas.2; ⟨qG, qL, hqG, hqL, hd, he.mono_alpha hα⟩⟩
/-- Pareto feasibility monotonicity when relaxing event logic `Ω₁ ≤ Ω₂` on finite `P`. -/
theorem IsGridDesignFeasible.mono_logic [IsFiniteMeasure P] {Ω₁ Ω₂ : EventLogic (nG + nL)}
    (hΩ : Ω₁ ≤ Ω₂) (hfeas : IsGridDesignFeasible G P ξ Ω₁ α zG zL) :
    IsGridDesignFeasible G P ξ Ω₂ α zG zL :=
  ⟨hfeas.1, let ⟨qG, qL, hqG, hqL, hd, he⟩ := hfeas.2; ⟨qG, qL, hqG, hqL, hd, he.mono_logic hΩ⟩⟩
/-- Decreasing `ATLEAST` thresholds `mG₁ ≤ mG₂` and `mL₁ ≤ mL₂` enlarges grid feasibility. -/
theorem IsGridDesignFeasible.mono_atLeast [IsFiniteMeasure P] {mG₁ mG₂ mL₁ mL₂ : ℕ}
    (hmG : mG₁ ≤ mG₂) (hmL : mL₁ ≤ mL₂)
    (hf : IsGridDesignFeasible G P ξ (gridAtLeastLogic nG nL mG₂ mL₂) α zG zL) :
    IsGridDesignFeasible G P ξ (gridAtLeastLogic nG nL mG₁ mL₁) α zG zL :=
  hf.mono_logic (gridAtLeastLogic_anti hmG hmL)
/-- Feasibility under `gridIntersectionLogic` implies feasibility under `gridAtLeastLogic`. -/
theorem IsGridDesignFeasible.of_intersection [IsFiniteMeasure P] {mG mL : ℕ}
    (hmG : mG ≤ nG) (hmL : mL ≤ nL)
    (hf : IsGridDesignFeasible G P ξ (gridIntersectionLogic nG nL) α zG zL) :
    IsGridDesignFeasible G P ξ (gridAtLeastLogic nG nL mG mL) α zG zL :=
  hf.mono_logic (gridIntersectionLogic_le_gridAtLeastLogic hmG hmL)

/-- Optimal Pareto expansion cost `inf {gridObjective zG zL | IsGridDesignFeasible ...}`. -/
noncomputable def gridParetoCost (G : PowerGrid nN nG nL nR) (P : Measure D)
    (ξ : D → Fin nR → ℝ) (Ω : EventLogic (nG + nL)) (α : ℝ) : ℝ :=
  sInf {c : ℝ | ∃ zG zL, IsGridDesignFeasible G P ξ Ω α zG zL ∧ gridObjective zG zL = c}
private lemma bddBelow_gridParetoCostSet (G : PowerGrid nN nG nL nR) (P : Measure D)
    (ξ : D → Fin nR → ℝ) (Ω : EventLogic (nG + nL)) (α : ℝ) :
    BddBelow {c : ℝ | ∃ zG zL, IsGridDesignFeasible G P ξ Ω α zG zL ∧ gridObjective zG zL = c} :=
  ⟨0, fun _ ⟨_, _, hfeas, hobj⟩ ↦ hobj ▸ hfeas.1.gridObjective_nonneg⟩

/-- Optimal Pareto cost is monotone nondecreasing in `α` whenever `α₂` is feasible. -/
theorem gridParetoCost_mono_alpha {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (hne : ∃ zG zL, IsGridDesignFeasible G P ξ Ω α₂ zG zL) :
    gridParetoCost G P ξ Ω α₁ ≤ gridParetoCost G P ξ Ω α₂ :=
  let ⟨zG, zL, hf⟩ := hne
  csInf_le_csInf (bddBelow_gridParetoCostSet G P ξ Ω α₁) ⟨gridObjective zG zL, zG, zL, hf, rfl⟩
    fun _ ⟨zG', zL', hf', hc⟩ ↦ ⟨zG', zL', hf'.mono_alpha hα, hc⟩

/-- Optimal Pareto cost under `gridAtLeastLogic` increases with `(mG, mL)` whenever feasible. -/
theorem gridParetoCost_mono_atLeast [IsFiniteMeasure P] {mG₁ mG₂ mL₁ mL₂ : ℕ}
    (hmG : mG₁ ≤ mG₂) (hmL : mL₁ ≤ mL₂)
    (hne : ∃ zG zL, IsGridDesignFeasible G P ξ (gridAtLeastLogic nG nL mG₂ mL₂) α zG zL) :
    gridParetoCost G P ξ (gridAtLeastLogic nG nL mG₁ mL₁) α ≤
      gridParetoCost G P ξ (gridAtLeastLogic nG nL mG₂ mL₂) α :=
  let ⟨zG, zL, hf⟩ := hne
  csInf_le_csInf (bddBelow_gridParetoCostSet G P ξ _ α) ⟨gridObjective zG zL, zG, zL, hf, rfl⟩
    fun _ ⟨zG', zL', hf', hc⟩ ↦ ⟨zG', zL', hf'.mono_atLeast hmG hmL, hc⟩

/-- Pareto frontier domination: `gridAtLeastLogic` never exceeds `gridIntersectionLogic` cost. -/
theorem gridParetoCost_atLeast_le_intersection [IsFiniteMeasure P] {mG mL : ℕ}
    (hmG : mG ≤ nG) (hmL : mL ≤ nL)
    (hne : ∃ zG zL, IsGridDesignFeasible G P ξ (gridIntersectionLogic nG nL) α zG zL) :
    gridParetoCost G P ξ (gridAtLeastLogic nG nL mG mL) α ≤
      gridParetoCost G P ξ (gridIntersectionLogic nG nL) α := by
  rw [← gridAtLeastLogic_full_eq_gridIntersectionLogic] at hne ⊢
  exact gridParetoCost_mono_atLeast hmG hmL hne

/-- Universal Global-Power-Conservation lower bound under `gridIntersectionLogic`: if `0 < α` and
every scenario has total load at least `C`, then `C - ∑ i, G.genThreshold i ≤ gridObjective`. -/
theorem gridObjective_lower_bound_of_intersection {C : ℝ} (hα : 0 < α)
    (hload : ∀ d, C ≤ ∑ r, ξ d r)
    (hfeas : IsGridDesignFeasible G P ξ (gridIntersectionLogic nG nL) α zG zL) :
    C - (∑ i, G.genThreshold i) ≤ gridObjective zG zL := by
  rcases hfeas with ⟨hbox, qG, qL, _, _, hdisp, hev⟩
  have ⟨d₀, hd₀⟩ : (eventSatisfiedSet (gridIntersectionLogic nG nL)
      (fun k d ↦ gridSafetyResidual G zG zL (qG d) (qL d) k)).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 := isMeasureEventFeasible_iff.mp hev; rw [hemp, measureReal_empty] at h0; linarith
  rw [mem_eventSatisfiedSet_iff, gridIntersectionLogic_def, logicAll_eq_true_iff] at hd₀
  have hsum_le : (∑ i : Fin nG, qG d₀ i) ≤ (∑ i, G.genThreshold i) + ∑ i, zG i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by simpa [constraintBool_apply] using hd₀ (Fin.castAdd nL i)
  linarith [(hdisp d₀).2.2.sum_gen_eq_sum_demand,
    Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ (hbox.2 j).1, hload d₀,
    gridObjective_apply zG zL]
end DesignFeasibility
end EventLogicAndPareto

/-! ### 4. IEEE-14 benchmark, Gaussian demand covariance, and strict Pareto separation -/

section IEEE14Benchmark
/-- The 20 directed transmission-line endpoint pairs `(src, dst)` of the IEEE-14 bus network. -/
def ieee14LineEndpoints : Fin 20 → Fin 14 × Fin 14 :=
  ![(0, 1), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (3, 4), (3, 6), (3, 8), (4, 5),
    (5, 10), (5, 11), (5, 12), (6, 7), (6, 8), (8, 9), (8, 13), (9, 10), (11, 12), (12, 13)]
/-- Canonical IEEE-14 power network (14 buses, 5 generators, 20 lines, 11 demands). -/
def ieee14Grid : PowerGrid 14 5 20 11 :=
  ⟨![0, 1, 2, 5, 7], ![1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13],
   fun j ↦ (ieee14LineEndpoints j).1, fun j ↦ (ieee14LineEndpoints j).2,
   ![332, 140, 100, 100, 100], fun _ ↦ 50⟩
lemma sum_genThreshold_ieee14Grid : (∑ i : Fin 5, ieee14Grid.genThreshold i) = 772 := by
  simp [ieee14Grid, Fin.sum_univ_five]; norm_num

/-- Mean demand vector `μ ∈ EuclideanSpace ℝ (Fin 11)` of the IEEE-14 stochastic demand law. -/
noncomputable def ieee14DemandMean : EuclideanSpace ℝ (Fin 11) :=
  WithLp.toLp 2 ![87.3, 50, 25, 28.8, 50, 25, 0, 0, 0, 0, 0]
/-- Covariance matrix `Σ ∈ Matrix (Fin 11) (Fin 11) ℝ` (`1200` diagonal, `240` off-diagonal). -/
def ieee14DemandCov : Matrix (Fin 11) (Fin 11) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1200 else 240
lemma ieee14DemandCov_apply (i j : Fin 11) :
    ieee14DemandCov i j = if i = j then 1200 else 240 := by rfl

/-- Quadratic-form decomposition `xᵀ Σ x = 960 ∑ x_i² + 240 (∑ x_i)²` of `ieee14DemandCov`. -/
theorem dotProduct_mulVec_ieee14DemandCov (x : Fin 11 → ℝ) :
    star x ⬝ᵥ ieee14DemandCov *ᵥ x = 960 * (∑ i, x i ^ 2) + 240 * (∑ i, x i) ^ 2 := by
  have hmv (i : Fin 11) : (ieee14DemandCov *ᵥ x) i = 960 * x i + 240 * ∑ j, x j := by
    have ht (j : Fin 11) : ieee14DemandCov i j * x j =
        (if i = j then 960 * x j else 0) + 240 * x j := by
      by_cases hij : i = j <;> simp [ieee14DemandCov_apply, hij]; ring
    simp [Matrix.mulVec, dotProduct, ht, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [dotProduct, star_trivial, hmv, mul_add, Finset.sum_add_distrib]
  rw [show (∑ i : Fin 11, x i * (960 * x i)) = 960 * ∑ i, x i ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show (∑ i : Fin 11, x i * (240 * ∑ j, x j)) = 240 * (∑ i, x i) ^ 2 by
      rw [← Finset.sum_mul]; ring]

/-- Positive definiteness of the IEEE-14 demand covariance matrix `ieee14DemandCov`. -/
theorem posDef_ieee14DemandCov : ieee14DemandCov.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; by_cases h : i = j <;> simp [ieee14DemandCov_apply, h, eq_comm]) fun x hx ↦ ?_
  rcases Function.ne_iff.mp hx with ⟨i₀, hi₀⟩
  have hsq : 0 < ∑ i : Fin 11, x i ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ i₀))
  rw [dotProduct_mulVec_ieee14DemandCov]; nlinarith [sq_nonneg (∑ i : Fin 11, x i)]
theorem posSemidef_ieee14DemandCov : ieee14DemandCov.PosSemidef :=
  posDef_ieee14DemandCov.posSemidef

/-- Multivariate Gaussian demand distribution `N(μ, Σ)` on `EuclideanSpace ℝ (Fin 11)`. -/
noncomputable def ieee14DemandLaw : Measure (EuclideanSpace ℝ (Fin 11)) :=
  ProbabilityTheory.multivariateGaussian ieee14DemandMean ieee14DemandCov
instance instIsProbabilityMeasureIeee14DemandLaw : IsProbabilityMeasure ieee14DemandLaw :=
  inferInstanceAs (IsProbabilityMeasure (multivariateGaussian ieee14DemandMean ieee14DemandCov))

/-- Mean, pairwise covariance, and coordinate variance of `ieee14DemandLaw`. -/
theorem mean_and_covariance_ieee14DemandLaw :
    (∫ x, x ∂ieee14DemandLaw) = ieee14DemandMean ∧
      (∀ i j : Fin 11, cov[fun x ↦ x i, fun x ↦ x j; ieee14DemandLaw] = ieee14DemandCov i j) ∧
      ∀ i : Fin 11, Var[fun x ↦ x i; ieee14DemandLaw] = 1200 :=
  ⟨integral_id_multivariateGaussian,
    covariance_eval_multivariateGaussian posSemidef_ieee14DemandCov,
    fun i ↦ (variance_eval_multivariateGaussian posSemidef_ieee14DemandCov i).trans
      (by simp [ieee14DemandCov_apply])⟩

/-- Coordinatewise demand truncation `ξ ↦ (r ↦ max 0 (ξ r))` ensuring nonnegative demands. -/
def truncateDemand (ξ : EuclideanSpace ℝ (Fin 11)) : Fin 11 → ℝ := fun r ↦ max 0 (ξ r)
@[simp, grind =] lemma truncateDemand_apply (ξ : EuclideanSpace ℝ (Fin 11)) (r : Fin 11) :
    truncateDemand ξ r = max 0 (ξ r) := by rfl
theorem truncateDemand_nonneg (ξ : EuclideanSpace ℝ (Fin 11)) (r : Fin 11) :
    0 ≤ truncateDemand ξ r := by rw [truncateDemand_apply]; exact le_max_left 0 (ξ r)
theorem measurable_truncateDemand : Measurable truncateDemand :=
  measurable_pi_iff.mpr fun r ↦ measurable_const.max (EuclideanSpace.proj r).continuous.measurable

/-! ### 5. Joint non-vacuity and strict Pareto cost separation on `ieee14Grid` -/

/-- First nonnegative peak-demand realization (`800` MW total) on `ieee14Grid`. -/
def ieee14PeakScenarioA : Fin 11 → ℝ := ![550, 100, 0, 50, 100, 0, 0, 0, 0, 0, 0]
/-- Second nonnegative peak-demand realization (`800` MW total) shifting peak load to bus `3`. -/
def ieee14PeakScenarioB : Fin 11 → ℝ := ![250, 400, 0, 50, 100, 0, 0, 0, 0, 0, 0]
/-- Two-scenario nonnegative SAA demand sample on `ieee14Grid`. -/
def ieee14ScenarioPair : Fin 2 → Fin 11 → ℝ := ![ieee14PeakScenarioA, ieee14PeakScenarioB]
private def ieee14FlowPair : Fin 20 → ℝ :=
  fun j ↦ (if j = 0 then (150 : ℝ) else 0) + (if j = 1 then (50 : ℝ) else 0)
private def ieee14GenPair : Fin 2 → Fin 5 → ℝ :=
  ![![200, 400, 100, 100, 0], ![200, 100, 400, 100, 0]]

private lemma sum_filter_ite_single {k m : ℕ} (f : Fin k → Fin m) (i₀ : Fin k) (c : ℝ)
    (n : Fin m) : (∑ i ∈ Finset.univ.filter (fun i ↦ f i = n), (if i = i₀ then c else 0)) =
      if f i₀ = n then c else 0 := by
  have heq : (fun i : Fin k ↦ if f i = n then (if i = i₀ then c else 0) else 0) =
      fun i ↦ if i = i₀ then (if f i₀ = n then c else 0) else 0 := by
    ext i; by_cases hi : i = i₀ <;> simp [hi]
  rw [Finset.sum_filter, heq, Finset.sum_ite_eq']; simp

private lemma isGridDispatchFeasible_ieee14ScenarioPair (s : Fin 2) :
    IsGridDispatchFeasible ieee14Grid (ieee14GenPair s) ieee14FlowPair
      (ieee14ScenarioPair s) := by
  refine ⟨fun i ↦ by fin_cases s <;> fin_cases i <;> simp [ieee14GenPair] <;> norm_num,
    fun j ↦ ?_, fun n ↦ ?_⟩
  · by_cases h0 : j = 0; · subst h0; norm_num [ieee14FlowPair]
    by_cases h1 : j = 1 <;> [subst h1; simp [ieee14FlowPair, h0, h1]]; norm_num [ieee14FlowPair]
  · simp only [ieee14FlowPair, Finset.sum_add_distrib, sum_filter_ite_single]
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    fin_cases s <;> fin_cases n <;> simp [ieee14Grid, ieee14LineEndpoints, ieee14GenPair,
      ieee14ScenarioPair, ieee14PeakScenarioA, ieee14PeakScenarioB] <;> norm_num

private lemma line_atLeast_nineteen_zero_ieee14FlowPair : logicAtLeast 19
    (fun j : Fin 20 ↦ decide (|ieee14FlowPair j| - (ieee14Grid.lineThreshold j + 0) ≤ 0)) =
      true := by
  have hfilt : (Finset.univ.filter fun j : Fin 20 ↦
      decide (|ieee14FlowPair j| - (ieee14Grid.lineThreshold j + 0) ≤ 0) = true) =
      Finset.univ.erase 0 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_erase, ne_eq]
    by_cases h0 : j = 0; · subst h0; norm_num [ieee14FlowPair, ieee14Grid]
    by_cases h1 : j = 1 <;> [subst h1; simp [ieee14FlowPair, ieee14Grid, h0, h1]]
    simp [h0]; norm_num [ieee14FlowPair, ieee14Grid]
  rw [logicAtLeast_eq_true_iff, hfilt, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_fin]

/-- Zero-cost capacity design `(zG = 0, zL = 0)` is SAA-feasible on `ieee14Grid` for
`gridAtLeastLogic 5 20 4 19` at every `α ≤ 1`. -/
theorem isGridDesignFeasible_zero_ieee14_atLeast {α : ℝ} (hα : α ≤ 1) :
    IsGridDesignFeasible ieee14Grid (gridSampleMeasure 2) ieee14ScenarioPair
      (gridAtLeastLogic 5 20 4 19) α 0 0 := by
  rw [isGridDesignFeasible_gridSampleMeasure_iff]
  refine ⟨⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩,
    ieee14GenPair, fun _ ↦ ieee14FlowPair, isGridDispatchFeasible_ieee14ScenarioPair, ?_⟩
  have hall (s : Fin 2) : gridAtLeastLogic 5 20 4 19 (constraintBool (fun k s' ↦
      gridSafetyResidual ieee14Grid 0 0 (ieee14GenPair s') ieee14FlowPair k) s) = true := by
    have hsp : constraintBool (fun k s' ↦
        gridSafetyResidual ieee14Grid 0 0 (ieee14GenPair s') ieee14FlowPair k) s =
        Fin.append (fun i ↦ decide (ieee14GenPair s i - (ieee14Grid.genThreshold i + 0) ≤ 0))
          (fun j ↦ decide (|ieee14FlowPair j| - (ieee14Grid.lineThreshold j + 0) ≤ 0)) :=
      funext (Fin.addCases (fun _ ↦ by simp [constraintBool_apply])
        fun _ ↦ by simp [constraintBool_apply])
    rw [hsp, gridAtLeastLogic_append, line_atLeast_nineteen_zero_ieee14FlowPair, Bool.and_true,
      logicAtLeast_eq_true_iff]
    fin_cases s
    · refine (show 4 ≤ ({0, 2, 3, 4} : Finset (Fin 5)).card by decide).trans (Finset.card_le_card
        fun i hi ↦ ?_); fin_cases i <;> simp [ieee14GenPair, ieee14Grid] at hi ⊢; norm_num
    · refine (show 4 ≤ ({0, 1, 3, 4} : Finset (Fin 5)).card by decide).trans (Finset.card_le_card
        fun i hi ↦ ?_); fin_cases i <;> simp [ieee14GenPair, ieee14Grid] at hi ⊢ <;> norm_num
  rw [isSampleEventFeasible_iff]; simp only [hall, ↓reduceIte, Fin.sum_univ_two]; linarith

/-- Non-vacuity of `gridIntersectionLogic 5 20` on `ieee14Grid` across `ieee14ScenarioPair`. -/
theorem exists_isGridDesignFeasible_ieee14_intersection {α : ℝ} (hα : α ≤ 1) :
    ∃ zG zL, IsGridDesignFeasible ieee14Grid (gridSampleMeasure 2) ieee14ScenarioPair
      (gridIntersectionLogic 5 20) α zG zL := by
  let zG : Fin 5 → ℝ := ![0, 260, 300, 0, 0]
  let zL : Fin 20 → ℝ := fun j ↦ if j = 0 then 100 else 0
  refine ⟨zG, zL, (isGridDesignFeasible_gridSampleMeasure_iff _ _ _ _ _ _).mpr
    ⟨⟨fun i ↦ by fin_cases i <;> simp [zG]; norm_num,
      fun j ↦ by by_cases hj : j = 0 <;> simp [zL, hj]⟩,
      ieee14GenPair, fun _ ↦ ieee14FlowPair, isGridDispatchFeasible_ieee14ScenarioPair, ?_⟩⟩
  have hall (s : Fin 2) : gridIntersectionLogic 5 20 (constraintBool (fun k s' ↦
      gridSafetyResidual ieee14Grid zG zL (ieee14GenPair s') ieee14FlowPair k) s) = true := by
    rw [gridIntersectionLogic_def, logicAll_eq_true_iff, Fin.forall_fin_add]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [constraintBool_apply, gridSafetyResidual_castAdd, decide_eq_true_eq]
      fin_cases s <;> fin_cases i <;> simp [ieee14GenPair, ieee14Grid, zG] <;> norm_num
    · simp only [constraintBool_apply, gridSafetyResidual_natAdd, decide_eq_true_eq]
      by_cases h0 : j = 0; · subst h0; norm_num [ieee14FlowPair, ieee14Grid, zL]
      by_cases h1 : j = 1 <;> [subst h1; simp [ieee14FlowPair, ieee14Grid, zL, h0, h1]]
      norm_num [ieee14FlowPair, ieee14Grid, zL]
  rw [isSampleEventFeasible_iff]; simp only [hall, ↓reduceIte, Fin.sum_univ_two]; linarith

/-- Strict Pareto cost separation on `ieee14Grid`: for every `α ∈ (0, 1]`, both
`Ω_atleast(4, 19)` and `Ω_∧` are feasible on `ieee14ScenarioPair`, yet `Ω_atleast(4, 19)`
achieves optimal cost `0` whereas every `Ω_∧`-feasible design incurs `28 ≤ gridObjective`. -/
theorem ieee14_strict_pareto_separation {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsGridDesignFeasible ieee14Grid (gridSampleMeasure 2) ieee14ScenarioPair
        (gridAtLeastLogic 5 20 4 19) α 0 0 ∧
      (∃ zG zL, IsGridDesignFeasible ieee14Grid (gridSampleMeasure 2) ieee14ScenarioPair
        (gridIntersectionLogic 5 20) α zG zL) ∧
      (∀ zG zL, IsGridDesignFeasible ieee14Grid (gridSampleMeasure 2) ieee14ScenarioPair
        (gridIntersectionLogic 5 20) α zG zL → 28 ≤ gridObjective zG zL) ∧
      gridParetoCost ieee14Grid (gridSampleMeasure 2) ieee14ScenarioPair
        (gridAtLeastLogic 5 20 4 19) α = 0 ∧
      28 ≤ gridParetoCost ieee14Grid (gridSampleMeasure 2) ieee14ScenarioPair
        (gridIntersectionLogic 5 20) α := by
  have h0d := isGridDesignFeasible_zero_ieee14_atLeast hα1
  have ⟨zG, zL, hz⟩ := exists_isGridDesignFeasible_ieee14_intersection hα1
  have hload (s : Fin 2) : (800 : ℝ) ≤ ∑ r : Fin 11, ieee14ScenarioPair s r := by
    fin_cases s <;>
      simp [ieee14ScenarioPair, ieee14PeakScenarioA, ieee14PeakScenarioB, Fin.sum_univ_succ] <;>
      norm_num
  have hlb (zG' zL')
      (hf : IsGridDesignFeasible ieee14Grid (gridSampleMeasure 2) ieee14ScenarioPair
        (gridIntersectionLogic 5 20) α zG' zL') : 28 ≤ gridObjective zG' zL' := by
    have hb := gridObjective_lower_bound_of_intersection hα0 hload hf
    rw [sum_genThreshold_ieee14Grid] at hb; linarith
  exact ⟨h0d, ⟨zG, zL, hz⟩, hlb,
    le_antisymm (csInf_le (bddBelow_gridParetoCostSet _ _ _ _ _) ⟨0, 0, h0d, by simp⟩)
      (le_csInf ⟨0, 0, 0, h0d, by simp⟩ fun _ ⟨_, _, hf, hc⟩ ↦ hc ▸ hf.1.gridObjective_nonneg),
    le_csInf ⟨gridObjective zG zL, zG, zL, hz, rfl⟩ fun _ ⟨zG', zL', hf, hc⟩ ↦
      hc ▸ hlb zG' zL' hf⟩
end IEEE14Benchmark

end Papers.arxiv_2501_06353
