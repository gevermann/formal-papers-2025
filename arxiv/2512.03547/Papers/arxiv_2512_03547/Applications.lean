module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Clarke, Bartolomeo Stellato,
   "Learning-Based Hierarchical Approach for Fast Mixed-Integer Optimization", arXiv:2512.03547,
   https://arxiv.org/abs/2512.03547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03547.Setup
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Hierarchical Mixed-Integer Optimization: Section 5 Applications

Formalizes Section 5 (computational application formulations and structural decompositions) from
Clarke and Stellato (`arXiv:2512.03547`):

1. **Section 5.1: Hierarchical Knapsack (`\mathcal{P}_K`, `\hat{\mathcal{P}}_K`)**:
   `KnapsackProblem`, `KnapsackProblem.upperFeasible`, `KnapsackProblem.lowerFeasible`,
   `KnapsackProblem.toDecomposableProgram`,
   `KnapsackProblem.toHierarchicalProgram_recursiveFeasible`,
   `KnapsackProblem.toHierarchicalProgram_masterFeasible_iff`,
   `KnapsackProblem.trueCost_eq_sum`, `KnapsackProblem.upperApprox_isMaxOn_iff_upperMinimizers`,
   and `knapsackExample`.
2. **Section 5.2: Capacitated Facility Location (`\eqref{eq:facloc}`, `\eqref{eq:facloctop}`)**:
   `FacilityLocationProblem`, `FacilityLocationProblem.upperFeasible`,
   `FacilityLocationProblem.fullFeasible`, `FacilityLocationProblem.fullObjective`,
   `FacilityLocationProblem.toHierarchicalProgram`,
   `FacilityLocationProblem.toHierarchicalProgram_recursiveFeasible`,
   `FacilityLocationProblem.lowerFeasible_convex`,
   `FacilityLocationProblem.mem_masterFeasible_iff_fullFeasible`,
   `FacilityLocationProblem.masterCost_eq_fullObjective`,
   `FacilityLocationProblem.bddBelow_lower`, `FacilityLocationProblem.trueCost_eq_sInf`,
   and `facilityLocationExample`.
3. **Section 5.3: Multi-Agent Heterogeneous Routing (`\eqref{eq:vrp}`,
   `\hat{\mathcal{P}}_{VRP}^1`, `\mathcal{P}_{VRP}^2`)**:
   `GEdge`, `outEdges`, `cutOutEdges`, `incidenceMatrix`, `walkEdgeIndicator`,
   `VehicleRoutingProblem`, `VehicleRoutingProblem.fullFeasible`,
   `VehicleRoutingProblem.upperFeasible`, `VehicleRoutingProblem.depotUpperFeasible`,
   `VehicleRoutingProblem.vehicleRouteFeasible`, `VehicleRoutingProblem.fullFeasible_iff_decoupled`,
   `VehicleRoutingProblem.optimal_reward_indicator`,
   `VehicleRoutingProblem.closedWalk_flow_conservation`,
   `VehicleRoutingProblem.closedWalk_subtour_cut`,
   `VehicleRoutingProblem.toHierarchicalProgram`,
   `VehicleRoutingProblem.mem_masterFeasible_iff_fullFeasible`,
   `VehicleRoutingProblem.masterCost_eq_neg_fullObjective`,
   `VehicleRoutingProblem.bddBelow_lower`,
   `VehicleRoutingProblem.exists_upperFeasible_not_mem_depotUpperFeasible`, and `vrpExample`.

## Source correspondence

Read against `main_arxiv.tex` (`arXiv:2512.03547`):
- Section 5.1 (lines 1234–1261): `\mathcal{P}_K`, `\hat{\mathcal{P}}_K`.
- Section 5.2 (lines 1328–1356): `\eqref{eq:facloc}`, `\eqref{eq:facloctop}`.
- Section 5.3 (lines 1422–1479): `\eqref{eq:vrp}`, `\hat{\mathcal{P}}_{VRP}^1`,
  `\mathcal{P}_{VRP}^2`.

## Formalization Notes

None formalized here; in `\hat{\mathcal{P}}_{VRP}^1` (lines 1456–1462), the depot constraint
`\eqref{eq:vrp:start}` (`x k v₀ = 1`) is separated explicitly into `depotUpperFeasible` (witnessed
by `VehicleRoutingProblem.exists_upperFeasible_not_mem_depotUpperFeasible`) so both the paper's
`\hat{\mathcal{P}}_{VRP}^1` and full `\eqref{eq:vrp}` decoupling are represented.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_03547

open Finset Set

/-! ### Section 5.1: Hierarchical Knapsack Problems -/

section HierarchicalKnapsack

/-- Parametric two-level hierarchical knapsack problem `\mathcal{P}_K` with upper weights `a₀`,
upper capacity `b₀`, `J` lower knapsacks of size `K` with weights `a j` and capacities `b j`, and
lower cost vectors `d j θ`. -/
structure KnapsackProblem (Θ J K : Type*) [Fintype J] [Fintype K] where
  /-- Admissible parameter support `Θ`. -/
  paramSpace : Set Θ
  /-- Upper knapsack weight vector `a₀`. -/
  a₀ : J → ℝ
  /-- Upper knapsack capacity `b₀`. -/
  b₀ : ℝ
  /-- Lower knapsack weight vectors `a_j`. -/
  a : J → K → ℝ
  /-- Lower knapsack capacities `b_j`. -/
  b : J → ℝ
  /-- Parameter-dependent lower cost vectors `d_j(θ)`. -/
  d : J → Θ → K → ℝ
  /-- Nonnegativity of upper weights. -/
  ha₀ : 0 ≤ a₀
  /-- Nonnegativity of upper capacity. -/
  hb₀ : 0 ≤ b₀
  /-- Nonnegativity of lower weights. -/
  ha : ∀ j, 0 ≤ a j
  /-- Nonnegativity of lower capacities. -/
  hb : ∀ j, 0 ≤ b j

/-- Upper-level feasible set `{x ∈ {0, 1}^J | x ⬝ᵥ a₀ ≤ b₀}` for `\mathcal{P}_K` and
`\hat{\mathcal{P}}_K`. -/
def KnapsackProblem.upperFeasible {Θ J K : Type*} [Fintype J] [Fintype K]
    (P : KnapsackProblem Θ J K) : Set (J → ℝ) :=
  {x : J → ℝ | x ⬝ᵥ P.a₀ ≤ P.b₀ ∧ ∀ j, x j = 0 ∨ x j = 1}

/-- Definitional equality for `KnapsackProblem.upperFeasible`. -/
lemma KnapsackProblem.upperFeasible_def {Θ J K : Type*} [Fintype J] [Fintype K]
    (P : KnapsackProblem Θ J K) :
    P.upperFeasible = {x : J → ℝ | x ⬝ᵥ P.a₀ ≤ P.b₀ ∧ ∀ j, x j = 0 ∨ x j = 1} :=
  rfl

/-- Membership characterization for `KnapsackProblem.upperFeasible`. -/
@[simp, grind =]
lemma KnapsackProblem.mem_upperFeasible_iff {Θ J K : Type*} [Fintype J] [Fintype K]
    (P : KnapsackProblem Θ J K) {x : J → ℝ} :
    x ∈ P.upperFeasible ↔ x ⬝ᵥ P.a₀ ≤ P.b₀ ∧ ∀ j, x j = 0 ∨ x j = 1 :=
  Iff.rfl

/-- The zero vector is always upper-feasible in `\mathcal{P}_K`. -/
lemma KnapsackProblem.zero_mem_upperFeasible {Θ J K : Type*} [Fintype J] [Fintype K]
    (P : KnapsackProblem Θ J K) : (0 : J → ℝ) ∈ P.upperFeasible := by
  rw [P.mem_upperFeasible_iff]
  refine ⟨?_, fun _ ↦ Or.inl rfl⟩
  simpa only [zero_dotProduct] using P.hb₀

/-- Every upper-feasible knapsack decision lies in `intPoints J`. -/
theorem KnapsackProblem.upperFeasible_subset_intPoints {Θ J K : Type*} [Fintype J] [Fintype K]
    (P : KnapsackProblem Θ J K) : P.upperFeasible ⊆ intPoints J := by
  intro x hx
  rw [mem_intPoints_iff]
  intro j
  rcases (P.mem_upperFeasible_iff.mp hx).2 j with h0 | h1
  · exact ⟨0, by simp [h0]⟩
  · exact ⟨1, by simp [h1]⟩

/-- Lower-level feasible set `Y_j(x, θ)` for knapsack `j` in `\mathcal{P}_K`. -/
def KnapsackProblem.lowerFeasible {Θ J K : Type*} [Fintype J] [Fintype K]
    (P : KnapsackProblem Θ J K) (j : J) (x : J → ℝ) (_ : Θ) : Set (K → ℝ) :=
  {yⱼ : K → ℝ | P.a j ⬝ᵥ yⱼ ≤ P.b j ∧ (∀ i, yⱼ i ≤ x j) ∧ ∀ i, yⱼ i = 0 ∨ yⱼ i = 1}

/-- Definitional equality for `KnapsackProblem.lowerFeasible`. -/
lemma KnapsackProblem.lowerFeasible_def {Θ J K : Type*} [Fintype J] [Fintype K]
    (P : KnapsackProblem Θ J K) (j : J) (x : J → ℝ) (θ : Θ) :
    P.lowerFeasible j x θ =
      {yⱼ : K → ℝ | P.a j ⬝ᵥ yⱼ ≤ P.b j ∧ (∀ i, yⱼ i ≤ x j) ∧ ∀ i, yⱼ i = 0 ∨ yⱼ i = 1} :=
  rfl

/-- Membership characterization for `KnapsackProblem.lowerFeasible`. -/
@[simp, grind =]
lemma KnapsackProblem.mem_lowerFeasible_iff {Θ J K : Type*} [Fintype J] [Fintype K]
    (P : KnapsackProblem Θ J K) {j : J} {x : J → ℝ} {θ : Θ} {yⱼ : K → ℝ} :
    yⱼ ∈ P.lowerFeasible j x θ ↔
      P.a j ⬝ᵥ yⱼ ≤ P.b j ∧ (∀ i, yⱼ i ≤ x j) ∧ ∀ i, yⱼ i = 0 ∨ yⱼ i = 1 :=
  Iff.rfl

/-- The zero vector is feasible in lower knapsack `j` whenever `0 ≤ x j`. -/
lemma KnapsackProblem.zero_mem_lowerFeasible {Θ J K : Type*} [Fintype J] [Fintype K]
    (P : KnapsackProblem Θ J K) {j : J} {x : J → ℝ} (θ : Θ) (hx : 0 ≤ x j) :
    (0 : K → ℝ) ∈ P.lowerFeasible j x θ := by
  rw [P.mem_lowerFeasible_iff]
  refine ⟨?_, fun _ ↦ hx, fun _ ↦ Or.inl rfl⟩
  simpa only [dotProduct_zero] using P.hb j

/-- Joint feasible set of `\mathcal{P}_K` over `(x, y)`. -/
def KnapsackProblem.fullFeasible {Θ J K : Type*} [Fintype J] [Fintype K]
    (P : KnapsackProblem Θ J K) : Set ((J → ℝ) × (J → K → ℝ)) :=
  {q | q.1 ∈ P.upperFeasible ∧
    ∀ j, P.a j ⬝ᵥ q.2 j ≤ P.b j ∧ (∀ i, q.2 j i ≤ q.1 j) ∧ ∀ i, q.2 j i = 0 ∨ q.2 j i = 1}

/-- Membership characterization for `KnapsackProblem.fullFeasible`. -/
@[simp, grind =]
lemma KnapsackProblem.mem_fullFeasible_iff {Θ J K : Type*} [Fintype J] [Fintype K]
    (P : KnapsackProblem Θ J K) {x : J → ℝ} {y : J → K → ℝ} :
    (x, y) ∈ P.fullFeasible ↔
      x ∈ P.upperFeasible ∧
        ∀ j, P.a j ⬝ᵥ y j ≤ P.b j ∧ (∀ i, y j i ≤ x j) ∧ ∀ i, y j i = 0 ∨ y j i = 1 :=
  Iff.rfl

/-- Objective function `∑ j, d_j(θ) ⬝ᵥ y_j` of `\mathcal{P}_K`. -/
def KnapsackProblem.fullObjective {Θ J K : Type*} [Fintype J] [Fintype K]
    (P : KnapsackProblem Θ J K) (θ : Θ) (y : J → K → ℝ) : ℝ :=
  ∑ j : J, P.d j θ ⬝ᵥ y j

/-- View a `KnapsackProblem` as a `DecomposableProgram` with `c = 0` and `J` independent lower
knapsack blocks. -/
def KnapsackProblem.toDecomposableProgram {Θ J K : Type*} [Fintype J] [Fintype K]
    (P : KnapsackProblem Θ J K) : DecomposableProgram Θ J J (fun _ ↦ K) where
  paramSpace := P.paramSpace
  X _ := P.upperFeasible
  Y := P.lowerFeasible
  c := 0
  d := P.d

/-- `KnapsackProblem.toDecomposableProgram.toHierarchicalProgram` unconditionally satisfies
recursive feasibility (`Assumption 2.1`) since `y_j = 0` is always feasible when `x ∈ X`. -/
theorem KnapsackProblem.toHierarchicalProgram_recursiveFeasible {Θ J K : Type*}
    [Fintype J] [Fintype K] (P : KnapsackProblem Θ J K) :
    P.toDecomposableProgram.toHierarchicalProgram.RecursiveFeasible := by
  rw [DecomposableProgram.toHierarchicalProgram_recursiveFeasible_iff]
  intro θ _ x hx j
  refine ⟨0, P.zero_mem_lowerFeasible θ ?_⟩
  rcases (P.mem_upperFeasible_iff.mp hx).2 j with h0 | h1 <;> linarith

/-- Master feasibility in `P.toDecomposableProgram.toHierarchicalProgram` coincides with
`P.fullFeasible`. -/
theorem KnapsackProblem.toHierarchicalProgram_masterFeasible_iff {Θ J K : Type*}
    [Fintype J] [Fintype K] (P : KnapsackProblem Θ J K) {θ : Θ}
    {x : J → ℝ} {y : Sigma (fun _ : J ↦ K) → ℝ} :
    (x, y) ∈ P.toDecomposableProgram.toHierarchicalProgram.masterFeasible θ ↔
      (x, fun j i ↦ y ⟨j, i⟩) ∈ P.fullFeasible := by
  rw [HierarchicalProgram.mem_masterFeasible_iff, P.mem_fullFeasible_iff]
  rfl

/-- Master cost in `P.toDecomposableProgram.toHierarchicalProgram` coincides with
`P.fullObjective`. -/
theorem KnapsackProblem.masterCost_eq_fullObjective {Θ J K : Type*} [Fintype J] [Fintype K]
    (P : KnapsackProblem Θ J K) (θ : Θ) (x : J → ℝ) (y : Sigma (fun _ : J ↦ K) → ℝ) :
    P.toDecomposableProgram.toHierarchicalProgram.masterCost θ x y =
      P.fullObjective θ fun j i ↦ y ⟨j, i⟩ := by
  rw [HierarchicalProgram.masterCost_def]
  change (0 : J → ℝ) ⬝ᵥ x + P.toDecomposableProgram.toHierarchicalProgram.d θ ⬝ᵥ y = _
  rw [zero_dotProduct, zero_add, DecomposableProgram.dotProduct_sigma_eq_sum]
  rfl

/-- For every `x ∈ P.upperFeasible`, `trueCost θ x` decomposes additively across the `J` lower
knapsacks. -/
theorem KnapsackProblem.trueCost_eq_sum {Θ J K : Type*} [Fintype J] [Fintype K]
    (P : KnapsackProblem Θ J K) (θ : Θ) {x : J → ℝ} (hx : x ∈ P.upperFeasible) :
    P.toDecomposableProgram.toHierarchicalProgram.trueCost θ x =
      ∑ j : J, sInf ((fun yⱼ ↦ P.d j θ ⬝ᵥ yⱼ) '' P.lowerFeasible j x θ) := by
  have hne : ∀ j : J, (P.toDecomposableProgram.Y j x θ).Nonempty := fun j ↦
    ⟨0, P.zero_mem_lowerFeasible θ <| by
      rcases (P.mem_upperFeasible_iff.mp hx).2 j with h0 | h1 <;> linarith⟩
  have hbdd : ∀ j : J,
      BddBelow ((fun yⱼ ↦ P.toDecomposableProgram.d j θ ⬝ᵥ yⱼ) ''
        P.toDecomposableProgram.Y j x θ) := by
    intro j
    refine ⟨- ∑ i : K, |P.d j θ i|, ?_⟩
    rintro _ ⟨yⱼ, hyⱼ, rfl⟩
    change yⱼ ∈ P.lowerFeasible j x θ at hyⱼ
    have hbin : ∀ i : K, -|P.d j θ i| ≤ P.d j θ i * yⱼ i := fun i ↦ by
      rcases (P.mem_lowerFeasible_iff.mp hyⱼ).2.2 i with h0 | h1
      · rw [h0, mul_zero, neg_nonpos]; exact abs_nonneg _
      · rw [h1, mul_one]; exact neg_abs_le _
    calc
      - ∑ i : K, |P.d j θ i| = ∑ i : K, -|P.d j θ i| := by rw [Finset.sum_neg_distrib]
      _ ≤ ∑ i : K, P.d j θ i * yⱼ i := Finset.sum_le_sum fun i _ ↦ hbin i
  rw [P.toDecomposableProgram.toHierarchicalProgram_trueCost_eq hne hbdd]
  change (0 : J → ℝ) ⬝ᵥ x + _ = _
  rw [zero_dotProduct, zero_add]
  rfl

/-- Maximizing `cHat ⬝ᵥ x` over `P.upperFeasible` in `\hat{\mathcal{P}}_K` is equivalent to
belonging to `upperMinimizers P.upperFeasible (-cHat)`. -/
theorem KnapsackProblem.upperApprox_isMaxOn_iff_upperMinimizers {Θ J K : Type*}
    [Fintype J] [Fintype K] (P : KnapsackProblem Θ J K) (cHat x : J → ℝ) :
    (x ∈ P.upperFeasible ∧ IsMaxOn (fun z ↦ cHat ⬝ᵥ z) P.upperFeasible x) ↔
      x ∈ upperMinimizers P.upperFeasible (-cHat) := by
  rw [mem_upperMinimizers_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor <;> intro h z hz
  · have hz' : cHat ⬝ᵥ z ≤ cHat ⬝ᵥ x := h hz
    change (-cHat) ⬝ᵥ x ≤ (-cHat) ⬝ᵥ z
    rw [neg_dotProduct, neg_dotProduct]; linarith
  · have hz' : (-cHat) ⬝ᵥ x ≤ (-cHat) ⬝ᵥ z := h hz
    change cHat ⬝ᵥ z ≤ cHat ⬝ᵥ x
    rw [neg_dotProduct, neg_dotProduct] at hz'; linarith

/-- Non-degenerate `2 × 2` hierarchical knapsack instance in which upper capacity `3` precludes
selecting both upper items and lower capacities preclude selecting both items in either block. -/
def knapsackExample : KnapsackProblem Unit (Fin 2) (Fin 2) where
  paramSpace := {()}
  a₀ := ![2, 2]
  b₀ := 3
  a := ![ ![1, 2], ![2, 2] ]
  b := ![2, 3]
  d j _ := (![ ![-4, -3], ![-2, -1] ] : Fin 2 → Fin 2 → ℝ) j
  ha₀ := fun i ↦ by fin_cases i <;> norm_num
  hb₀ := by norm_num
  ha := fun j i ↦ by fin_cases j <;> fin_cases i <;> norm_num
  hb := fun j ↦ by fin_cases j <;> norm_num

/-- `knapsackExample` is recursively feasible, evaluates `trueCost () ![1, 0] = -4`, achieves the
upper-approximation optimum for `cHat = ![4, 1]` at `![1, 0]`, and attains `masterValue () = -4`. -/
theorem knapsackExample_faithful :
    knapsackExample.toDecomposableProgram.toHierarchicalProgram.RecursiveFeasible ∧
      knapsackExample.toDecomposableProgram.toHierarchicalProgram.trueCost () ![1, 0] = -4 ∧
      (![1, 0] ∈ knapsackExample.upperFeasible ∧
        IsMaxOn (fun z ↦ ![4, 1] ⬝ᵥ z) knapsackExample.upperFeasible ![1, 0]) ∧
      knapsackExample.toDecomposableProgram.toHierarchicalProgram.masterValue () = -4 := by
  have hrec := knapsackExample.toHierarchicalProgram_recursiveFeasible
  have hx10 : ![1, 0] ∈ knapsackExample.upperFeasible := by
    rw [knapsackExample.mem_upperFeasible_iff]
    refine ⟨?_, fun j ↦ by fin_cases j <;> simp⟩
    simp [knapsackExample, dotProduct, Fin.sum_univ_two]; norm_num
  have hmax : ![1, 0] ∈ knapsackExample.upperFeasible ∧
      IsMaxOn (fun z ↦ ![4, 1] ⬝ᵥ z) knapsackExample.upperFeasible ![1, 0] := by
    refine ⟨hx10, fun z hz ↦ ?_⟩
    rw [knapsackExample.mem_upperFeasible_iff] at hz
    change ![4, 1] ⬝ᵥ z ≤ ![4, 1] ⬝ᵥ ![1, 0]
    simp only [knapsackExample, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hz ⊢
    rcases hz.2 0 with h0 | h0 <;> rcases hz.2 1 with h1 | h1 <;> linarith
  let yOpt : Sigma (fun _ : Fin 2 ↦ Fin 2) → ℝ :=
    fun p ↦ if p.1 = 0 ∧ p.2 = 0 then 1 else 0
  have hyOpt : yOpt ∈ knapsackExample.toDecomposableProgram.toHierarchicalProgram.Y ![1, 0] () := by
    intro j
    change (fun i ↦ yOpt ⟨j, i⟩) ∈ knapsackExample.lowerFeasible j ![1, 0] ()
    rw [knapsackExample.mem_lowerFeasible_iff]
    fin_cases j <;>
      refine ⟨by simp [knapsackExample, yOpt, dotProduct],
        fun i ↦ by fin_cases i <;> simp [yOpt], fun i ↦ by fin_cases i <;> simp [yOpt]⟩
  have hopt : (![1, 0], yOpt) ∈
        knapsackExample.toDecomposableProgram.toHierarchicalProgram.masterFeasible () ∧
      IsMinOn (fun p : (Fin 2 → ℝ) × (Sigma (fun _ : Fin 2 ↦ Fin 2) → ℝ) ↦
          knapsackExample.toDecomposableProgram.toHierarchicalProgram.masterCost () p.1 p.2)
        (knapsackExample.toDecomposableProgram.toHierarchicalProgram.masterFeasible ())
        (![1, 0], yOpt) := by
    refine ⟨⟨hx10, hyOpt⟩, fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_⟩
    change knapsackExample.toDecomposableProgram.toHierarchicalProgram.masterCost () ![1, 0] yOpt ≤
      knapsackExample.toDecomposableProgram.toHierarchicalProgram.masterCost () x y
    rw [knapsackExample.masterCost_eq_fullObjective, knapsackExample.masterCost_eq_fullObjective]
    have hyOpt00 : yOpt ⟨0, 0⟩ = 1 := by simp [yOpt]
    have hyOpt01 : yOpt ⟨0, 1⟩ = 0 := by simp [yOpt]
    have hyOpt10 : yOpt ⟨1, 0⟩ = 0 := by simp [yOpt]
    have hyOpt11 : yOpt ⟨1, 1⟩ = 0 := by simp [yOpt]
    simp only [KnapsackProblem.fullObjective, knapsackExample, dotProduct, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hyOpt00, hyOpt01, hyOpt10, hyOpt11]
    have hx' := knapsackExample.mem_upperFeasible_iff.mp hx
    have hy0 := (knapsackExample.mem_lowerFeasible_iff (θ := ())).mp (hy 0)
    have hy1 := (knapsackExample.mem_lowerFeasible_iff (θ := ())).mp (hy 1)
    simp only [knapsackExample, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx' hy0 hy1
    have hle00 := hy0.2.1 0
    have hle01 := hy0.2.1 1
    have hle10 := hy1.2.1 0
    have hle11 := hy1.2.1 1
    rcases hx'.2 0 with hx0 | hx0 <;> rcases hx'.2 1 with hx1 | hx1 <;>
      rcases hy0.2.2 0 with hy00 | hy00 <;> rcases hy0.2.2 1 with hy01 | hy01 <;>
      rcases hy1.2.2 0 with hy10 | hy10 <;> rcases hy1.2.2 1 with hy11 | hy11 <;>
      linarith [hx'.1, hy0.1, hy1.1, hle00, hle01, hle10, hle11]
  have hres :=
    knapsackExample.toDecomposableProgram.toHierarchicalProgram.isMinOn_trueCost_of_masterOptimal
      hopt (hrec () (mem_singleton ()))
  have hvalOpt :
      knapsackExample.toDecomposableProgram.toHierarchicalProgram.masterCost ()
        ![1, 0] yOpt = -4 := by
    rw [knapsackExample.masterCost_eq_fullObjective]
    simp [KnapsackProblem.fullObjective, knapsackExample, yOpt, dotProduct, Fin.sum_univ_two]
  exact ⟨hrec, hres.2.2.2.1.trans hvalOpt, hmax, hres.2.2.2.2.symm.trans hvalOpt⟩

end HierarchicalKnapsack

/-! ### Section 5.2: Capacitated Facility Location Problems -/

section FacilityLocation

/-- Parametric capacitated facility location problem `\eqref{eq:facloc}` over clients `I`,
facility sites `J`, and complicating constraints `A x ≤ b` indexed by `Q`. -/
structure FacilityLocationProblem (Θ I J Q : Type*) [Fintype I] [Fintype J] where
  /-- Admissible parameter support `Θ`. -/
  paramSpace : Set Θ
  /-- Facility construction cost `c_j(θ)`. -/
  c : Θ → J → ℝ
  /-- Service cost `d_{ij}(θ)` from site `j` to client `i`. -/
  d : Θ → I → J → ℝ
  /-- Client demand `e_i(θ)`. -/
  e : Θ → I → ℝ
  /-- Facility capacity `s_j`. -/
  s : J → ℝ
  /-- Nonnegativity of facility capacities. -/
  hs : 0 ≤ s
  /-- Unmet-demand penalty coefficient `γ`. -/
  γ : ℝ
  /-- Positivity of unmet-demand penalty `γ > 0`. -/
  hγ : 0 < γ
  /-- Complicating constraint matrix `A`. -/
  A : Matrix Q J ℝ
  /-- Complicating constraint right-hand side `b`. -/
  b : Q → ℝ

/-- Upper-level feasible set `{x ∈ {0, 1}^J | A x ≤ b}` for `\eqref{eq:facloctop}`. -/
def FacilityLocationProblem.upperFeasible {Θ I J Q : Type*} [Fintype I] [Fintype J]
    (P : FacilityLocationProblem Θ I J Q) : Set (J → ℝ) :=
  P.A.halfspacePolyhedron P.b ∩ {x : J → ℝ | ∀ j, x j = 0 ∨ x j = 1}

/-- Definitional equality for `FacilityLocationProblem.upperFeasible`. -/
lemma FacilityLocationProblem.upperFeasible_def {Θ I J Q : Type*} [Fintype I] [Fintype J]
    (P : FacilityLocationProblem Θ I J Q) :
    P.upperFeasible = P.A.halfspacePolyhedron P.b ∩ {x : J → ℝ | ∀ j, x j = 0 ∨ x j = 1} :=
  rfl

/-- Membership characterization for `FacilityLocationProblem.upperFeasible`. -/
@[simp, grind =]
lemma FacilityLocationProblem.mem_upperFeasible_iff {Θ I J Q : Type*} [Fintype I] [Fintype J]
    (P : FacilityLocationProblem Θ I J Q) {x : J → ℝ} :
    x ∈ P.upperFeasible ↔ x ∈ P.A.halfspacePolyhedron P.b ∧ ∀ j, x j = 0 ∨ x j = 1 :=
  Iff.rfl

/-- Every upper-level facility location decision lies in `mixedIntPoints Set.univ = intPoints J`. -/
theorem FacilityLocationProblem.upperFeasible_subset {Θ I J Q : Type*} [Fintype I] [Fintype J]
    (P : FacilityLocationProblem Θ I J Q) :
    P.upperFeasible ⊆ mixedIntPoints (Set.univ : Set J) := by
  intro x hx
  rw [mixedIntPoints_univ, mem_intPoints_iff]
  intro j
  rcases (P.mem_upperFeasible_iff.mp hx).2 j with h0 | h1
  · exact ⟨0, by simp [h0]⟩
  · exact ⟨1, by simp [h1]⟩

/-- Joint feasible set of `\eqref{eq:facloc}` over `(x, y, η)`. -/
def FacilityLocationProblem.fullFeasible {Θ I J Q : Type*} [Fintype I] [Fintype J]
    (P : FacilityLocationProblem Θ I J Q) (θ : Θ) :
    Set ((J → ℝ) × (I × J → ℝ) × (I → ℝ)) :=
  {q | q.1 ∈ P.A.halfspacePolyhedron P.b ∧
    (∀ j, q.1 j = 0 ∨ q.1 j = 1) ∧
    (∀ i j, q.2.1 (i, j) ∈ Set.Icc 0 1) ∧
    (∀ i, q.2.2 i ∈ Set.Icc 0 1) ∧
    (∀ i, ∑ j : J, q.2.1 (i, j) = 1 - q.2.2 i) ∧
    (∀ j, ∑ i : I, P.e θ i * q.2.1 (i, j) ≤ P.s j * q.1 j)}

/-- Membership characterization for `FacilityLocationProblem.fullFeasible`. -/
@[simp, grind =]
lemma FacilityLocationProblem.mem_fullFeasible_iff {Θ I J Q : Type*} [Fintype I] [Fintype J]
    (P : FacilityLocationProblem Θ I J Q) {θ : Θ} {x : J → ℝ} {y : I × J → ℝ} {η : I → ℝ} :
    (x, y, η) ∈ P.fullFeasible θ ↔
      x ∈ P.A.halfspacePolyhedron P.b ∧
        (∀ j, x j = 0 ∨ x j = 1) ∧
        (∀ i j, y (i, j) ∈ Set.Icc 0 1) ∧
        (∀ i, η i ∈ Set.Icc 0 1) ∧
        (∀ i, ∑ j : J, y (i, j) = 1 - η i) ∧
        (∀ j, ∑ i : I, P.e θ i * y (i, j) ≤ P.s j * x j) :=
  Iff.rfl

/-- Joint objective function of `\eqref{eq:facloc}`. -/
def FacilityLocationProblem.fullObjective {Θ I J Q : Type*} [Fintype I] [Fintype J]
    (P : FacilityLocationProblem Θ I J Q) (θ : Θ) (x : J → ℝ) (y : I × J → ℝ) (η : I → ℝ) : ℝ :=
  (∑ i : I, ∑ j : J, P.d θ i j * y (i, j)) + ∑ j : J, P.c θ j * x j + P.γ * ∑ i : I, η i

/-- Definitional equality for `FacilityLocationProblem.fullObjective`. -/
lemma FacilityLocationProblem.fullObjective_def {Θ I J Q : Type*} [Fintype I] [Fintype J]
    (P : FacilityLocationProblem Θ I J Q) (θ : Θ) (x : J → ℝ) (y : I × J → ℝ) (η : I → ℝ) :
    P.fullObjective θ x y η =
      (∑ i : I, ∑ j : J, P.d θ i j * y (i, j)) + ∑ j : J, P.c θ j * x j + P.γ * ∑ i : I, η i :=
  rfl

/-- Embed `FacilityLocationProblem` into `HierarchicalProgram Θ J ((I × J) ⊕ I)` by pairing
service fractions `y : I × J → ℝ` and unmet-demand slacks `η : I → ℝ`. -/
def FacilityLocationProblem.toHierarchicalProgram {Θ I J Q : Type*} [Fintype I] [Fintype J]
    (P : FacilityLocationProblem Θ I J Q) : HierarchicalProgram Θ J ((I × J) ⊕ I) where
  paramSpace := P.paramSpace
  X _ := P.upperFeasible
  Y x θ := {w : (I × J) ⊕ I → ℝ |
    (∀ i j, w (.inl (i, j)) ∈ Set.Icc 0 1) ∧
    (∀ i, w (.inr i) ∈ Set.Icc 0 1) ∧
    (∀ i, ∑ j : J, w (.inl (i, j)) = 1 - w (.inr i)) ∧
    (∀ j, ∑ i : I, P.e θ i * w (.inl (i, j)) ≤ P.s j * x j)}
  c := P.c
  d θ := Sum.elim (fun p : I × J ↦ P.d θ p.1 p.2) (fun _ : I ↦ P.γ)

/-- `FacilityLocationProblem.toHierarchicalProgram` unconditionally satisfies recursive
feasibility (`Assumption 2.1`) via `y = 0` and `η = 1`. -/
theorem FacilityLocationProblem.toHierarchicalProgram_recursiveFeasible {Θ I J Q : Type*}
    [Fintype I] [Fintype J] (P : FacilityLocationProblem Θ I J Q) :
    P.toHierarchicalProgram.RecursiveFeasible := by
  intro θ _ x hx
  refine ⟨Sum.elim (fun _ ↦ 0) (fun _ ↦ 1),
    fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ by simp, fun j ↦ ?_⟩
  have hxj : 0 ≤ x j := by
    rcases (P.mem_upperFeasible_iff.mp hx).2 j with h0 | h1 <;> linarith
  simpa using mul_nonneg (P.hs j) hxj

/-- Fixing `x` and `θ` in `\eqref{eq:facloc}` yields a convex lower-level feasible set. -/
theorem FacilityLocationProblem.lowerFeasible_convex {Θ I J Q : Type*} [Fintype I] [Fintype J]
    (P : FacilityLocationProblem Θ I J Q) (θ : Θ) (x : J → ℝ) :
    Convex ℝ (P.toHierarchicalProgram.Y x θ) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rcases hw₁ with ⟨hy₁, hη₁, hsum₁, hcap₁⟩
  rcases hw₂ with ⟨hy₂, hη₂, hsum₂, hcap₂⟩
  refine ⟨fun i j ↦ convex_Icc (0 : ℝ) 1 (hy₁ i j) (hy₂ i j) ha hb hab,
    fun i ↦ convex_Icc (0 : ℝ) 1 (hη₁ i) (hη₂ i) ha hb hab, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl (fun j _ ↦ by rfl), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum₁ i, hsum₂ i]
    nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hrewrite :
        (∑ i : I, P.e θ i * (a * w₁ (.inl (i, j)) + b * w₂ (.inl (i, j)))) =
          a * (∑ i : I, P.e θ i * w₁ (.inl (i, j))) +
            b * (∑ i : I, P.e θ i * w₂ (.inl (i, j))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1 <;> rw [Finset.mul_sum] <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrewrite]
    have hle : a * (∑ i : I, P.e θ i * w₁ (.inl (i, j))) +
        b * (∑ i : I, P.e θ i * w₂ (.inl (i, j))) ≤
        a * (P.s j * x j) + b * (P.s j * x j) :=
      add_le_add (mul_le_mul_of_nonneg_left (hcap₁ j) ha)
        (mul_le_mul_of_nonneg_left (hcap₂ j) hb)
    rw [← add_mul, hab, one_mul] at hle
    exact hle

/-- Master feasibility in `P.toHierarchicalProgram` coincides with `P.fullFeasible θ`. -/
theorem FacilityLocationProblem.mem_masterFeasible_iff_fullFeasible {Θ I J Q : Type*}
    [Fintype I] [Fintype J] (P : FacilityLocationProblem Θ I J Q) {θ : Θ} {x : J → ℝ}
    {y : I × J → ℝ} {η : I → ℝ} :
    (x, Sum.elim y η) ∈ P.toHierarchicalProgram.masterFeasible θ ↔
      (x, y, η) ∈ P.fullFeasible θ := by
  rw [HierarchicalProgram.mem_masterFeasible_iff, P.mem_fullFeasible_iff]
  simp only [FacilityLocationProblem.toHierarchicalProgram, FacilityLocationProblem.upperFeasible,
    Set.mem_inter_iff, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
  tauto

/-- Master objective in `P.toHierarchicalProgram` matches `P.fullObjective` verbatim. -/
theorem FacilityLocationProblem.masterCost_eq_fullObjective {Θ I J Q : Type*}
    [Fintype I] [Fintype J] (P : FacilityLocationProblem Θ I J Q) (θ : Θ) (x : J → ℝ)
    (y : I × J → ℝ) (η : I → ℝ) :
    P.toHierarchicalProgram.masterCost θ x (Sum.elim y η) = P.fullObjective θ x y η := by
  rw [HierarchicalProgram.masterCost_def, P.fullObjective_def]
  change P.c θ ⬝ᵥ x +
      (Sum.elim (fun p : I × J ↦ P.d θ p.1 p.2) (fun _ : I ↦ P.γ) ⬝ᵥ Sum.elim y η) = _
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type, ← Finset.mul_sum]
  ring

private lemma facilityLocation_lowerDot_eq {Θ I J Q : Type*} [Fintype I] [Fintype J]
    (P : FacilityLocationProblem Θ I J Q) (θ : Θ) (w : (I × J) ⊕ I → ℝ) :
    P.toHierarchicalProgram.d θ ⬝ᵥ w =
      (∑ i : I, ∑ j : J, P.d θ i j * w (.inl (i, j))) + P.γ * ∑ i : I, w (.inr i) := by
  change Sum.elim (fun p : I × J ↦ P.d θ p.1 p.2) (fun _ : I ↦ P.γ) ⬝ᵥ w = _
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type, ← Finset.mul_sum]

/-- The lower-level objective image of `P.toHierarchicalProgram` is bounded below for any
`x` and `θ`. -/
theorem FacilityLocationProblem.bddBelow_lower {Θ I J Q : Type*} [Fintype I] [Fintype J]
    (P : FacilityLocationProblem Θ I J Q) (θ : Θ) (x : J → ℝ) :
    BddBelow ((fun w ↦ P.toHierarchicalProgram.d θ ⬝ᵥ w) '' P.toHierarchicalProgram.Y x θ) := by
  refine ⟨- ∑ i : I, ∑ j : J, |P.d θ i j|, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rcases hw with ⟨hy, hη, _, _⟩
  dsimp only
  rw [facilityLocation_lowerDot_eq]
  have hserv : - ∑ i : I, ∑ j : J, |P.d θ i j| ≤
      ∑ i : I, ∑ j : J, P.d θ i j * w (.inl (i, j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases le_total 0 (P.d θ i j) with hd | hd
    · have h1 : 0 ≤ P.d θ i j * w (.inl (i, j)) := mul_nonneg hd (hy i j).1
      have h2 : -|P.d θ i j| ≤ 0 := neg_nonpos.mpr (abs_nonneg _)
      linarith
    · have h1 : P.d θ i j * 1 ≤ P.d θ i j * w (.inl (i, j)) :=
        mul_le_mul_of_nonpos_left (hy i j).2 hd
      have h2 : -|P.d θ i j| = P.d θ i j := by rw [abs_of_nonpos hd, neg_neg]
      linarith
  have hpen : 0 ≤ P.γ * ∑ i : I, w (.inr i) :=
    mul_nonneg P.hγ.le (Finset.sum_nonneg fun i _ ↦ (hη i).1)
  linarith

/-- True cost `P.toHierarchicalProgram.trueCost θ x` written in terms of the service and
unmet-demand objective of `\eqref{eq:facloc}`. -/
theorem FacilityLocationProblem.trueCost_eq_sInf {Θ I J Q : Type*} [Fintype I] [Fintype J]
    (P : FacilityLocationProblem Θ I J Q) (θ : Θ) (x : J → ℝ) :
    P.toHierarchicalProgram.trueCost θ x =
      P.c θ ⬝ᵥ x +
        sInf ((fun w : (I × J) ⊕ I → ℝ ↦
          (∑ i : I, ∑ j : J, P.d θ i j * w (.inl (i, j))) + P.γ * ∑ i : I, w (.inr i)) ''
          P.toHierarchicalProgram.Y x θ) := by
  rw [HierarchicalProgram.trueCost_def]
  have hfun : (fun w : (I × J) ⊕ I → ℝ ↦ P.toHierarchicalProgram.d θ ⬝ᵥ w) =
      fun w : (I × J) ⊕ I → ℝ ↦
        (∑ i : I, ∑ j : J, P.d θ i j * w (.inl (i, j))) + P.γ * ∑ i : I, w (.inr i) :=
    funext (facilityLocation_lowerDot_eq P θ)
  rw [hfun]
  rfl

/-- Non-degenerate `2 × 2` capacitated facility location instance with complicating constraint
`x₀ + x₁ ≤ 1`, fractional optimal allocation `y(1, 0) = 1/2`, and interior slack `η₁ = 1/2`. -/
def facilityLocationExample : FacilityLocationProblem Unit (Fin 2) (Fin 2) (Fin 1) where
  paramSpace := {()}
  c _ := ![2, 3]
  d _ := ![ ![1, 2], ![1, 3] ]
  e _ := ![2, 2]
  s := ![3, 2]
  hs := fun j ↦ by fin_cases j <;> norm_num
  γ := 10
  hγ := by norm_num
  A := !![1, 1]
  b := ![1]

/-- `facilityLocationExample` satisfies recursive feasibility, has convex lower feasible sets, and
attains its exact master optimum `17/2` with fractional recourse. -/
theorem facilityLocationExample_faithful :
    facilityLocationExample.toHierarchicalProgram.RecursiveFeasible ∧
      Convex ℝ (facilityLocationExample.toHierarchicalProgram.Y ![1, 0] ()) ∧
      facilityLocationExample.toHierarchicalProgram.masterValue () = 17 / 2 := by
  have hrec := facilityLocationExample.toHierarchicalProgram_recursiveFeasible
  have hconv := facilityLocationExample.lowerFeasible_convex () ![1, 0]
  let yStar : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else if p = (1, 0) then 1 / 2 else 0
  let ηStar : Fin 2 → ℝ := ![0, 1 / 2]
  have hx10 : ![1, 0] ∈ facilityLocationExample.upperFeasible := by
    rw [facilityLocationExample.mem_upperFeasible_iff]
    refine ⟨fun q ↦ ?_, fun j ↦ by fin_cases j <;> simp⟩
    fin_cases q; simp [facilityLocationExample, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfeas : (![1, 0], yStar, ηStar) ∈ facilityLocationExample.fullFeasible () := by
    rw [facilityLocationExample.mem_fullFeasible_iff]
    refine ⟨hx10.1, hx10.2, fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [yStar]; norm_num
    · fin_cases i <;> simp [ηStar]; norm_num
    · fin_cases i <;> simp [yStar, ηStar]; norm_num
    · fin_cases j <;> simp [facilityLocationExample, yStar, Fin.sum_univ_two]; norm_num
  have hopt : (![1, 0], Sum.elim yStar ηStar) ∈
        facilityLocationExample.toHierarchicalProgram.masterFeasible () ∧
      IsMinOn (fun p : (Fin 2 → ℝ) × ((Fin 2 × Fin 2) ⊕ Fin 2 → ℝ) ↦
          facilityLocationExample.toHierarchicalProgram.masterCost () p.1 p.2)
        (facilityLocationExample.toHierarchicalProgram.masterFeasible ())
        (![1, 0], Sum.elim yStar ηStar) := by
    refine ⟨facilityLocationExample.mem_masterFeasible_iff_fullFeasible.mpr hfeas, ?_⟩
    rintro ⟨x, w⟩ ⟨hx, hy, hη, hsum, hcap⟩
    dsimp only at hx hy hη hsum hcap
    change facilityLocationExample.toHierarchicalProgram.masterCost () ![1, 0]
        (Sum.elim yStar ηStar) ≤
      facilityLocationExample.toHierarchicalProgram.masterCost () x w
    let y : Fin 2 × Fin 2 → ℝ := fun p ↦ w (.inl p)
    let η : Fin 2 → ℝ := fun i ↦ w (.inr i)
    have hw : w = Sum.elim y η := by ext p; cases p <;> rfl
    rw [hw, facilityLocationExample.masterCost_eq_fullObjective,
      facilityLocationExample.masterCost_eq_fullObjective]
    simp only [FacilityLocationProblem.fullObjective_def, facilityLocationExample,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, yStar, ηStar]
    have hxA : x 0 + x 1 ≤ 1 := by
      have := (facilityLocationExample.mem_upperFeasible_iff.mp hx).1 0
      simpa [facilityLocationExample, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have hxbin := (facilityLocationExample.mem_upperFeasible_iff.mp hx).2
    have hsum0 := hsum 0
    have hsum1 := hsum 1
    have hcap0 := hcap 0
    have hcap1 := hcap 1
    simp only [Fin.sum_univ_two, Fin.isValue] at hsum0 hsum1
    simp only [facilityLocationExample, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hcap0 hcap1
    simp only [y, η] at hxA hcap0 hcap1 ⊢
    norm_num
    rcases hxbin 0 with hx0 | hx0 <;> rcases hxbin 1 with hx1 | hx1 <;>
      simp only [hx0, hx1] at hxA hcap0 hcap1 ⊢ <;>
      linarith [(hy 0 0).1, (hy 0 1).1, (hy 1 0).1, (hy 1 1).1]
  have hres := facilityLocationExample.toHierarchicalProgram.isMinOn_trueCost_of_masterOptimal
    hopt (hrec () (mem_singleton ()))
  have hvalStar :
      facilityLocationExample.toHierarchicalProgram.masterCost () ![1, 0]
        (Sum.elim yStar ηStar) = 17 / 2 := by
    rw [facilityLocationExample.masterCost_eq_fullObjective]
    simp [FacilityLocationProblem.fullObjective_def, facilityLocationExample, yStar, ηStar,
      Fin.sum_univ_two]
    norm_num
  exact ⟨hrec, hconv, hres.2.2.2.2.symm.trans hvalStar⟩

end FacilityLocation

/-! ### Section 5.3: Multi-Agent Heterogeneous Routing Problems -/

section MultiAgentRouting

/-- Directed edge subtype `{e : V × V // G.Adj e.1 e.2}` of a digraph `G`. -/
abbrev GEdge {V : Type*} (G : Digraph V) : Type _ :=
  {e : V × V // G.Adj e.1 e.2}

/-- Finite set of outgoing edges leaving vertex `v` in `G`. -/
def outEdges {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (v : V) : Finset (GEdge G) :=
  Finset.univ.filter fun e ↦ e.1.1 = v

/-- Membership characterization for `outEdges`. -/
@[simp, grind =]
lemma mem_outEdges_iff {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] {v : V} {e : GEdge G} :
    e ∈ outEdges G v ↔ e.1.1 = v := by
  simp [outEdges]

/-- Cut-edge set `E^+_S` of directed edges leaving vertex set `S`. -/
abbrev cutOutEdges {V : Type*} (G : Digraph V) (S : Set V) : Set (GEdge G) :=
  {e | e.1.1 ∈ S ∧ e.1.2 ∉ S}

/-- Membership characterization for `cutOutEdges`. -/
lemma mem_cutOutEdges_iff {V : Type*} {G : Digraph V} {S : Set V} {e : GEdge G} :
    e ∈ cutOutEdges G S ↔ e.1.1 ∈ S ∧ e.1.2 ∉ S :=
  Iff.rfl

/-- Directed vertex-edge incidence matrix `A ∈ ℝ^{|V| × |E|}` of `G`, with `+1` at the tail and
`-1` at the head (self-loops contribute `0`). -/
def incidenceMatrix {V : Type*} [DecidableEq V] (G : Digraph V) : Matrix V (GEdge G) ℝ :=
  Matrix.of fun v e ↦ (if e.1.1 = v then 1 else 0) - (if e.1.2 = v then 1 else 0)

/-- Entry formula for `incidenceMatrix`. -/
@[simp]
lemma incidenceMatrix_apply {V : Type*} [DecidableEq V] (G : Digraph V) (v : V) (e : GEdge G) :
    incidenceMatrix G v e = (if e.1.1 = v then 1 else 0) - (if e.1.2 = v then 1 else 0) :=
  rfl

/-- Binary edge-incidence indicator vector `GEdge G → ℝ` of a directed walk
`w : TauCeti.ArrowWalk G.AdjHom s t`. -/
def walkEdgeIndicator {V : Type*} [DecidableEq V] (G : Digraph V) {s t : V}
    (w : TauCeti.ArrowWalk G.AdjHom s t) : GEdge G → ℝ :=
  fun e ↦ if e ∈ w.arrows.map (Digraph.sigmaAdjHomEquiv G) then 1 else 0

/-- Definitional equality for `walkEdgeIndicator`. -/
lemma walkEdgeIndicator_def {V : Type*} [DecidableEq V] (G : Digraph V) {s t : V}
    (w : TauCeti.ArrowWalk G.AdjHom s t) :
    walkEdgeIndicator G w =
      fun e ↦ if e ∈ w.arrows.map (Digraph.sigmaAdjHomEquiv G) then 1 else 0 :=
  rfl

/-- Values of `walkEdgeIndicator` lie in `{0, 1}`. -/
lemma walkEdgeIndicator_binary {V : Type*} [DecidableEq V] (G : Digraph V) {s t : V}
    (w : TauCeti.ArrowWalk G.AdjHom s t) (e : GEdge G) :
    walkEdgeIndicator G w e = 0 ∨ walkEdgeIndicator G w e = 1 := by
  dsimp [walkEdgeIndicator]; split_ifs <;> simp

/-- Values of `walkEdgeIndicator` are nonnegative. -/
lemma walkEdgeIndicator_nonneg {V : Type*} [DecidableEq V] (G : Digraph V) {s t : V}
    (w : TauCeti.ArrowWalk G.AdjHom s t) (e : GEdge G) :
    0 ≤ walkEdgeIndicator G w e := by
  rcases walkEdgeIndicator_binary G w e with h0 | h1 <;> linarith

/-- Multi-agent capacitated vehicle routing problem with heterogeneous capacities `γ`, fuel
budgets `f`, and edge fuel costs `l` from `\eqref{eq:vrp}`. -/
structure VehicleRoutingProblem (Θ V K : Type*) [Fintype V] [DecidableEq V] [Fintype K] where
  /-- Admissible parameter support `Θ`. -/
  paramSpace : Set Θ
  /-- Underlying directed road network `G`. -/
  G : Digraph V
  /-- Decidability of adjacency on `G`. -/
  adjDec : DecidableRel G.Adj
  /-- Common depot vertex `v₀`. -/
  v₀ : V
  /-- Parameter-dependent node demands `δ_v(θ)`. -/
  δ : Θ → V → ℝ
  /-- Heterogeneous vehicle capacities `γ_k`. -/
  γ : K → ℝ
  /-- Heterogeneous vehicle fuel limits `f_k`. -/
  f : K → ℝ
  /-- Edge fuel traversal costs `l_e`. -/
  l : GEdge G → ℝ
  /-- Nonnegativity of demands on `paramSpace`. -/
  hδ : ∀ θ ∈ paramSpace, 0 ≤ δ θ
  /-- Nonnegativity of edge fuel costs. -/
  hl : 0 ≤ l

/-- Local adjacency decidability instance extracted from a `VehicleRoutingProblem`. -/
local instance instDecidableRelVRPAdj {Θ V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    (P : VehicleRoutingProblem Θ V K) : DecidableRel P.G.Adj :=
  P.adjDec

/-- Full feasible set of `\eqref{eq:vrp}` (constraints 12a–12i) over `(x, s, ω)`. -/
def VehicleRoutingProblem.fullFeasible {Θ V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    (P : VehicleRoutingProblem Θ V K) (θ : Θ) :
    Set ((K → V → ℝ) × (V → ℝ) × (K → GEdge P.G → ℝ)) :=
  {q | (∀ v : V, v ≠ P.v₀ → ∑ k : K, q.1 k v ≤ 1) ∧
    (∀ k : K, ∑ v : V, P.δ θ v * q.1 k v ≤ P.γ k) ∧
    (∀ k : K, ∀ v : V, q.1 k v ≤ ∑ e ∈ outEdges P.G v, q.2.2 k e) ∧
    (∀ k : K, q.1 k P.v₀ = 1) ∧
    (∀ k : K, Matrix.mulVec (incidenceMatrix P.G) (q.2.2 k) = 0) ∧
    (∀ k : K, ∀ (S : Set V) [DecidablePred (· ∈ S)], ∀ v ∈ S, P.v₀ ∉ S →
      q.1 k v ≤ ∑ e ∈ Finset.univ.filter (· ∈ cutOutEdges P.G S), q.2.2 k e) ∧
    (∀ k : K, ∑ e : GEdge P.G, P.l e * q.2.2 k e ≤ P.f k) ∧
    (∀ v : V, q.2.1 v ≤ ∑ k : K, q.1 k v) ∧
    (∀ v : V, q.2.1 v = 0 ∨ q.2.1 v = 1) ∧
    (∀ k : K, ∀ e : GEdge P.G, q.2.2 k e = 0 ∨ q.2.2 k e = 1) ∧
    (∀ k : K, ∀ v : V, q.1 k v = 0 ∨ q.1 k v = 1)}

/-- Membership characterization for `VehicleRoutingProblem.fullFeasible`. -/
@[simp, grind =]
lemma VehicleRoutingProblem.mem_fullFeasible_iff {Θ V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] (P : VehicleRoutingProblem Θ V K) {θ : Θ}
    {x : K → V → ℝ} {s : V → ℝ} {ω : K → GEdge P.G → ℝ} :
    (x, s, ω) ∈ P.fullFeasible θ ↔
      (∀ v : V, v ≠ P.v₀ → ∑ k : K, x k v ≤ 1) ∧
        (∀ k : K, ∑ v : V, P.δ θ v * x k v ≤ P.γ k) ∧
        (∀ k : K, ∀ v : V, x k v ≤ ∑ e ∈ outEdges P.G v, ω k e) ∧
        (∀ k : K, x k P.v₀ = 1) ∧
        (∀ k : K, Matrix.mulVec (incidenceMatrix P.G) (ω k) = 0) ∧
        (∀ k : K, ∀ (S : Set V) [DecidablePred (· ∈ S)], ∀ v ∈ S, P.v₀ ∉ S →
          x k v ≤ ∑ e ∈ Finset.univ.filter (· ∈ cutOutEdges P.G S), ω k e) ∧
        (∀ k : K, ∑ e : GEdge P.G, P.l e * ω k e ≤ P.f k) ∧
        (∀ v : V, s v ≤ ∑ k : K, x k v) ∧
        (∀ v : V, s v = 0 ∨ s v = 1) ∧
        (∀ k : K, ∀ e : GEdge P.G, ω k e = 0 ∨ ω k e = 1) ∧
        (∀ k : K, ∀ v : V, x k v = 0 ∨ x k v = 1) :=
  Iff.rfl

/-- Total satisfied demand objective `∑ v, δ_v(θ) * s_v` of `\eqref{eq:vrp}`. -/
def VehicleRoutingProblem.fullObjective {Θ V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    (P : VehicleRoutingProblem Θ V K) (θ : Θ) (s : V → ℝ) : ℝ :=
  ∑ v : V, P.δ θ v * s v

/-- Definitional equality for `VehicleRoutingProblem.fullObjective`. -/
lemma VehicleRoutingProblem.fullObjective_def {Θ V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] (P : VehicleRoutingProblem Θ V K) (θ : Θ) (s : V → ℝ) :
    P.fullObjective θ s = ∑ v : V, P.δ θ v * s v :=
  rfl

/-- Upper-level vehicle-assignment feasible set for `\hat{\mathcal{P}}_{VRP}^1`. -/
def VehicleRoutingProblem.upperFeasible {Θ V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    (P : VehicleRoutingProblem Θ V K) (θ : Θ) : Set (K → V → ℝ) :=
  {x | (∀ v : V, v ≠ P.v₀ → ∑ k : K, x k v ≤ 1) ∧
    (∀ k : K, ∑ v : V, P.δ θ v * x k v ≤ P.γ k) ∧
    (∀ k : K, ∀ v : V, x k v = 0 ∨ x k v = 1)}

/-- Membership characterization for `VehicleRoutingProblem.upperFeasible`. -/
@[simp, grind =]
lemma VehicleRoutingProblem.mem_upperFeasible_iff {Θ V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] (P : VehicleRoutingProblem Θ V K) {θ : Θ} {x : K → V → ℝ} :
    x ∈ P.upperFeasible θ ↔
      (∀ v : V, v ≠ P.v₀ → ∑ k : K, x k v ≤ 1) ∧
        (∀ k : K, ∑ v : V, P.δ θ v * x k v ≤ P.γ k) ∧
        (∀ k : K, ∀ v : V, x k v = 0 ∨ x k v = 1) :=
  Iff.rfl

/-- Upper-level assignment set refined by the depot constraint `\eqref{eq:vrp:start}`. -/
def VehicleRoutingProblem.depotUpperFeasible {Θ V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] (P : VehicleRoutingProblem Θ V K) (θ : Θ) : Set (K → V → ℝ) :=
  {x ∈ P.upperFeasible θ | ∀ k : K, x k P.v₀ = 1}

/-- Membership characterization for `VehicleRoutingProblem.depotUpperFeasible`. -/
@[simp, grind =]
lemma VehicleRoutingProblem.mem_depotUpperFeasible_iff {Θ V K : Type*} [Fintype V]
    [DecidableEq V] [Fintype K] (P : VehicleRoutingProblem Θ V K) {θ : Θ} {x : K → V → ℝ} :
    x ∈ P.depotUpperFeasible θ ↔ x ∈ P.upperFeasible θ ∧ ∀ k : K, x k P.v₀ = 1 :=
  Iff.rfl

/-- Single-vehicle lower-level routing feasible set `\mathcal{P}_{VRP}^2` for vehicle `k` given
upper assignment `x`. -/
def VehicleRoutingProblem.vehicleRouteFeasible {Θ V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] (P : VehicleRoutingProblem Θ V K) (k : K) (x : K → V → ℝ) (_ : Θ) :
    Set (GEdge P.G → ℝ) :=
  {ωₖ | (∀ e : GEdge P.G, ωₖ e = 0 ∨ ωₖ e = 1) ∧
    (∀ v : V, x k v ≤ ∑ e ∈ outEdges P.G v, ωₖ e) ∧
    Matrix.mulVec (incidenceMatrix P.G) ωₖ = 0 ∧
    (∀ (S : Set V) [DecidablePred (· ∈ S)], ∀ v ∈ S, P.v₀ ∉ S →
      x k v ≤ ∑ e ∈ Finset.univ.filter (· ∈ cutOutEdges P.G S), ωₖ e) ∧
    ∑ e : GEdge P.G, P.l e * ωₖ e ≤ P.f k}

/-- Membership characterization for `VehicleRoutingProblem.vehicleRouteFeasible`. -/
@[simp, grind =]
lemma VehicleRoutingProblem.mem_vehicleRouteFeasible_iff {Θ V K : Type*} [Fintype V]
    [DecidableEq V] [Fintype K] (P : VehicleRoutingProblem Θ V K) {k : K}
    {x : K → V → ℝ} {θ : Θ} {ωₖ : GEdge P.G → ℝ} :
    ωₖ ∈ P.vehicleRouteFeasible k x θ ↔
      (∀ e : GEdge P.G, ωₖ e = 0 ∨ ωₖ e = 1) ∧
        (∀ v : V, x k v ≤ ∑ e ∈ outEdges P.G v, ωₖ e) ∧
        Matrix.mulVec (incidenceMatrix P.G) ωₖ = 0 ∧
        (∀ (S : Set V) [DecidablePred (· ∈ S)], ∀ v ∈ S, P.v₀ ∉ S →
          x k v ≤ ∑ e ∈ Finset.univ.filter (· ∈ cutOutEdges P.G S), ωₖ e) ∧
        ∑ e : GEdge P.G, P.l e * ωₖ e ≤ P.f k :=
  Iff.rfl

/-- Once `x` is fixed in `P.depotUpperFeasible θ`, `\eqref{eq:vrp}` decouples into the demand
indicator `s` and `K` independent single-vehicle routing problems `P.vehicleRouteFeasible k x θ`. -/
theorem VehicleRoutingProblem.fullFeasible_iff_decoupled {Θ V K : Type*} [Fintype V]
    [DecidableEq V] [Fintype K] (P : VehicleRoutingProblem Θ V K) {θ : Θ}
    {x : K → V → ℝ} {s : V → ℝ} {ω : K → GEdge P.G → ℝ} :
    (x, s, ω) ∈ P.fullFeasible θ ↔
      x ∈ P.depotUpperFeasible θ ∧
        (∀ v : V, s v = 0 ∨ s v = 1) ∧
        (∀ v : V, s v ≤ ∑ k : K, x k v) ∧
        ∀ k : K, ω k ∈ P.vehicleRouteFeasible k x θ := by
  simp only [VehicleRoutingProblem.mem_fullFeasible_iff,
    VehicleRoutingProblem.mem_depotUpperFeasible_iff, VehicleRoutingProblem.mem_upperFeasible_iff,
    VehicleRoutingProblem.mem_vehicleRouteFeasible_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨⟨⟨h1, h2, h11⟩, h4⟩, h9, h8, fun k ↦ ⟨h10 k, h3 k, h5 k, h6 k, h7 k⟩⟩
  · rintro ⟨⟨⟨h1, h2, h11⟩, h4⟩, h9, h8, hroute⟩
    exact ⟨h1, h2, fun k ↦ (hroute k).2.1, h4, fun k ↦ (hroute k).2.2.1,
      fun k ↦ (hroute k).2.2.2.1, fun k ↦ (hroute k).2.2.2.2, h8, h9,
      fun k ↦ (hroute k).1, h11⟩

/-- For nonnegative demands `δ θ`, `sStar v = if ∃ k, x k v = 1 then 1 else 0` preserves
feasibility in `P.fullFeasible θ` and maximizes `P.fullObjective θ s` over all feasible `s`. -/
theorem VehicleRoutingProblem.optimal_reward_indicator {Θ V K : Type*} [Fintype V]
    [DecidableEq V] [Fintype K] (P : VehicleRoutingProblem Θ V K) {θ : Θ}
    (hθ : θ ∈ P.paramSpace) {x : K → V → ℝ} {s : V → ℝ} {ω : K → GEdge P.G → ℝ}
    (hfeas : (x, s, ω) ∈ P.fullFeasible θ) :
    let sStar : V → ℝ := fun v ↦ if ∃ k : K, x k v = 1 then 1 else 0
    (x, sStar, ω) ∈ P.fullFeasible θ ∧ P.fullObjective θ s ≤ P.fullObjective θ sStar := by
  classical
  intro sStar
  have hdec := P.fullFeasible_iff_decoupled.mp hfeas
  have hxbin := hdec.1.1.2.2
  have hsbin := hdec.2.1
  have hsle := hdec.2.2.1
  have hxnonneg : ∀ k v, 0 ≤ x k v := fun k v ↦ by
    rcases hxbin k v with h0 | h1 <;> linarith
  have hsStarBin : ∀ v : V, sStar v = 0 ∨ sStar v = 1 := fun v ↦ by
    dsimp [sStar]; split_ifs <;> simp
  have hsStarLe : ∀ v : V, sStar v ≤ ∑ k : K, x k v := fun v ↦ by
    dsimp [sStar]
    split_ifs with hv
    · obtain ⟨k₀, hk₀⟩ := hv
      exact hk₀ ▸ Finset.single_le_sum (fun k _ ↦ hxnonneg k v) (Finset.mem_univ k₀)
    · exact Finset.sum_nonneg fun k _ ↦ hxnonneg k v
  refine ⟨P.fullFeasible_iff_decoupled.mpr ⟨hdec.1, hsStarBin, hsStarLe, hdec.2.2.2⟩, ?_⟩
  rw [P.fullObjective_def, P.fullObjective_def]
  refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (P.hδ θ hθ v)
  dsimp [sStar]
  split_ifs with hv
  · rcases hsbin v with h0 | h1 <;> linarith
  · have hsum0 : ∑ k : K, x k v = 0 := Finset.sum_eq_zero fun k _ ↦ by
      rcases hxbin k v with h0 | h1
      · exact h0
      · exact absurd ⟨k, h1⟩ hv
    have hsv : s v ≤ 0 := hsum0 ▸ hsle v
    rcases hsbin v with h0 | h1 <;> linarith

/-- Sum of `f e * walkEdgeIndicator G w e` over all edges equals the list sum along `w.arrows`
whenever `w.arrows.Nodup`. -/
private lemma sum_mul_walkEdgeIndicator {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {w : TauCeti.ArrowWalk G.AdjHom s t} (hw : w.arrows.Nodup) (f : GEdge G → ℝ) :
    ∑ e : GEdge G, f e * walkEdgeIndicator G w e =
      ((w.arrows.map (Digraph.sigmaAdjHomEquiv G)).map f).sum := by
  let L : List (GEdge G) := w.arrows.map (Digraph.sigmaAdjHomEquiv G)
  have hL : L.Nodup := hw.map (Digraph.sigmaAdjHomEquiv G).injective
  have hterm : ∀ e : GEdge G,
      f e * walkEdgeIndicator G w e = if e ∈ L.toFinset then f e else 0 := fun e ↦ by
    by_cases he : e ∈ L
    · have heFin : e ∈ L.toFinset := List.mem_toFinset.mpr he
      simp [walkEdgeIndicator, L, he, heFin]
    · have heFin : e ∉ L.toFinset := fun h ↦ he (List.mem_toFinset.mp h)
      simp [walkEdgeIndicator, L, he, heFin]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, List.sum_toFinset _ hL]
  rfl

/-- Telescoping incidence sum along any directed walk `w : TauCeti.ArrowWalk G.AdjHom s t`. -/
private lemma sum_arrows_incidence {V : Type*} [DecidableEq V] (G : Digraph V) {s t : V}
    (w : TauCeti.ArrowWalk G.AdjHom s t) (v : V) :
    ((w.arrows.map (Digraph.sigmaAdjHomEquiv G)).map fun e ↦ incidenceMatrix G v e).sum =
      (if s = v then 1 else 0) - (if t = v then 1 else 0) := by
  induction w with
  | nil => simp
  | @cons u x p a ih =>
    simp only [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    rw [ih]
    simp [incidenceMatrix_apply, Digraph.sigmaAdjHomEquiv_apply_coe]

/-- Any closed walk `w : TauCeti.ArrowWalk P.G.AdjHom P.v₀ P.v₀` without repeated edges satisfies
directed flow conservation `Matrix.mulVec (incidenceMatrix P.G) (walkEdgeIndicator P.G w) = 0`. -/
theorem VehicleRoutingProblem.closedWalk_flow_conservation {Θ V K : Type*} [Fintype V]
    [DecidableEq V] [Fintype K] (P : VehicleRoutingProblem Θ V K)
    {w : TauCeti.ArrowWalk P.G.AdjHom P.v₀ P.v₀} (hw : w.arrows.Nodup) :
    Matrix.mulVec (incidenceMatrix P.G) (walkEdgeIndicator P.G w) = 0 := by
  ext v
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct]
  rw [sum_mul_walkEdgeIndicator hw (incidenceMatrix P.G v), sum_arrows_incidence, sub_self]

/-- Any closed walk `w : TauCeti.ArrowWalk P.G.AdjHom P.v₀ P.v₀` visiting vertex `v ∈ S` with
`P.v₀ ∉ S` crosses `cutOutEdges P.G S` at least once, witnessing `\eqref{eq:vrp:subtour}`. -/
theorem VehicleRoutingProblem.closedWalk_subtour_cut {Θ V K : Type*} [Fintype V]
    [DecidableEq V] [Fintype K] (P : VehicleRoutingProblem Θ V K)
    {w : TauCeti.ArrowWalk P.G.AdjHom P.v₀ P.v₀}
    {v : V} (hv : v ∈ w.vertices) {S : Set V} [DecidablePred (· ∈ S)]
    (hvS : v ∈ S) (hv₀ : P.v₀ ∉ S) :
    1 ≤ ∑ e ∈ Finset.univ.filter (· ∈ cutOutEdges P.G S), walkEdgeIndicator P.G w e := by
  obtain ⟨w₁, w₂, rfl⟩ :
      ∃ (w₁ : TauCeti.ArrowWalk P.G.AdjHom P.v₀ v)
        (w₂ : TauCeti.ArrowWalk P.G.AdjHom v P.v₀), w = w₁.comp w₂ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨P.G.AdjHom⟩ _ _ w _ hv
  obtain ⟨x, y, a, ha, hxS, hyS⟩ :=
    TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem w₂ hvS hv₀
  have haw : ⟨x, y, a⟩ ∈ (w₁.comp w₂).arrows := by
    rw [TauCeti.ArrowWalk.arrows_comp]; exact List.mem_append_right _ ha
  let e : GEdge P.G := Digraph.sigmaAdjHomEquiv P.G ⟨x, y, a⟩
  have he_coe : (e : V × V) = (x, y) := Digraph.sigmaAdjHomEquiv_apply_coe ⟨x, y, a⟩
  have heInd : walkEdgeIndicator P.G (w₁.comp w₂) e = 1 := by
    dsimp [walkEdgeIndicator]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (List.mem_map_of_mem haw) h
  have heCut : e ∈ Finset.univ.filter (· ∈ cutOutEdges P.G S) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ e, by simp [he_coe, hxS, hyS]⟩
  calc
    1 = walkEdgeIndicator P.G (w₁.comp w₂) e := heInd.symm
    _ ≤ ∑ e' ∈ Finset.univ.filter (· ∈ cutOutEdges P.G S),
          walkEdgeIndicator P.G (w₁.comp w₂) e' :=
      Finset.single_le_sum (fun e' _ ↦ walkEdgeIndicator_nonneg P.G (w₁.comp w₂) e') heCut

/-- Every walk of positive length starting at `s` contains an arrow leaving `s`. -/
private lemma exists_arrow_out_of_pos_length {V : Type*} {G : Digraph V} {s t : V}
    (w : TauCeti.ArrowWalk G.AdjHom s t) (hw : 0 < w.length) :
    ∃ y : V, ∃ a : G.AdjHom s y, ⟨s, y, a⟩ ∈ w.arrows := by
  induction w with
  | nil => simp at hw
  | @cons z x p a ih =>
    cases p with
    | nil => exact ⟨x, a, by simp⟩
    | cons p' a' =>
      obtain ⟨y, ay, hay⟩ := ih (by simp)
      exact ⟨y, ay, by rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append]; exact Or.inl hay⟩

/-- Any positive-length closed walk `w` at `P.v₀` leaves every visited vertex `v ∈ w.vertices` at
least once, witnessing constraint `\eqref{eq:vrp:3}`. -/
theorem VehicleRoutingProblem.closedWalk_outEdges_ge_one {Θ V K : Type*} [Fintype V]
    [DecidableEq V] [Fintype K] (P : VehicleRoutingProblem Θ V K)
    {w : TauCeti.ArrowWalk P.G.AdjHom P.v₀ P.v₀} (hlen : 0 < w.length)
    {v : V} (hv : v ∈ w.vertices) :
    1 ≤ ∑ e ∈ outEdges P.G v, walkEdgeIndicator P.G w e := by
  by_cases hv₀ : v = P.v₀
  · subst hv₀
    obtain ⟨y, a, ha⟩ := exists_arrow_out_of_pos_length w hlen
    let e : GEdge P.G := Digraph.sigmaAdjHomEquiv P.G ⟨P.v₀, y, a⟩
    have he_coe : (e : V × V) = (P.v₀, y) := Digraph.sigmaAdjHomEquiv_apply_coe ⟨P.v₀, y, a⟩
    have heOut : e ∈ outEdges P.G P.v₀ := by simp [mem_outEdges_iff, he_coe]
    have heInd : walkEdgeIndicator P.G w e = 1 := by
      dsimp [walkEdgeIndicator]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (List.mem_map_of_mem ha) h
    calc
      1 = walkEdgeIndicator P.G w e := heInd.symm
      _ ≤ ∑ e' ∈ outEdges P.G P.v₀, walkEdgeIndicator P.G w e' :=
        Finset.single_le_sum (fun e' _ ↦ walkEdgeIndicator_nonneg P.G w e') heOut
  · obtain ⟨w₁, w₂, rfl⟩ :
        ∃ (w₁ : TauCeti.ArrowWalk P.G.AdjHom P.v₀ v)
          (w₂ : TauCeti.ArrowWalk P.G.AdjHom v P.v₀), w = w₁.comp w₂ :=
      @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨P.G.AdjHom⟩ _ _ w _ hv
    obtain ⟨x, y, a, ha, hx, _⟩ :=
      TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem w₂ (Set.mem_singleton v)
        (fun h ↦ hv₀ (Set.mem_singleton_iff.mp h).symm)
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have haw : ⟨x, y, a⟩ ∈ (w₁.comp w₂).arrows := by
      rw [TauCeti.ArrowWalk.arrows_comp]; exact List.mem_append_right _ ha
    let e : GEdge P.G := Digraph.sigmaAdjHomEquiv P.G ⟨x, y, a⟩
    have he_coe : (e : V × V) = (x, y) := Digraph.sigmaAdjHomEquiv_apply_coe ⟨x, y, a⟩
    have heOut : e ∈ outEdges P.G x := by simp [mem_outEdges_iff, he_coe]
    have heInd : walkEdgeIndicator P.G (w₁.comp w₂) e = 1 := by
      dsimp [walkEdgeIndicator]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (List.mem_map_of_mem haw) h
    calc
      1 = walkEdgeIndicator P.G (w₁.comp w₂) e := heInd.symm
      _ ≤ ∑ e' ∈ outEdges P.G x, walkEdgeIndicator P.G (w₁.comp w₂) e' :=
        Finset.single_le_sum (fun e' _ ↦ walkEdgeIndicator_nonneg P.G (w₁.comp w₂) e') heOut

/-- Concrete `3`-vertex, `2`-vehicle heterogeneous loopless complete-digraph routing problem
with depot `0`, node demands `![0, 3, 5]`, capacities `![4, 6]`, and fuel budgets `![3, 4]`. -/
def vrpExample : VehicleRoutingProblem Unit (Fin 3) (Fin 2) where
  paramSpace := {()}
  G := ⟨fun u v ↦ u ≠ v⟩
  adjDec := inferInstance
  v₀ := 0
  δ _ := ![0, 3, 5]
  γ := ![4, 6]
  f := ![3, 4]
  l e := if e.1 = (1, 2) ∨ e.1 = (2, 1) then 2 else 1
  hδ _ _ v := by fin_cases v <;> norm_num
  hl e := by dsimp; split_ifs <;> norm_num

/-- `vrpExample` admits a decoupled feasible two-vehicle closed-walk routing plan serving both
non-depot vertices `1` and `2` and achieving the maximum total demand `8`. -/
theorem vrpExample_faithful :
    ∃ (x : Fin 2 → Fin 3 → ℝ) (s : Fin 3 → ℝ) (ω : Fin 2 → GEdge vrpExample.G → ℝ),
      (x, s, ω) ∈ vrpExample.fullFeasible () ∧
        x ∈ vrpExample.depotUpperFeasible () ∧
        (∀ k, ω k ∈ vrpExample.vehicleRouteFeasible k x ()) ∧
        vrpExample.fullObjective () s = 8 ∧
        ∀ x' s' ω', (x', s', ω') ∈ vrpExample.fullFeasible () →
          vrpExample.fullObjective () s' ≤ vrpExample.fullObjective () s := by
  classical
  let e01 : vrpExample.G.AdjHom 0 1 := ⟨by decide⟩
  let e10 : vrpExample.G.AdjHom 1 0 := ⟨by decide⟩
  let e02 : vrpExample.G.AdjHom 0 2 := ⟨by decide⟩
  let e20 : vrpExample.G.AdjHom 2 0 := ⟨by decide⟩
  let w₀ : TauCeti.ArrowWalk vrpExample.G.AdjHom 0 0 :=
    ((TauCeti.ArrowWalk.nil 0).cons e01).cons e10
  let w₁ : TauCeti.ArrowWalk vrpExample.G.AdjHom 0 0 :=
    ((TauCeti.ArrowWalk.nil 0).cons e02).cons e20
  have hw₀Nodup : w₀.arrows.Nodup := by
    simp only [w₀, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, List.nil_append,
      List.singleton_append, List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
    refine ⟨fun h ↦ ?_, by simp⟩
    have hfst := congrArg Sigma.fst h
    simp at hfst
  have hw₁Nodup : w₁.arrows.Nodup := by
    simp only [w₁, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, List.nil_append,
      List.singleton_append, List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
    refine ⟨fun h ↦ ?_, by simp⟩
    have hfst := congrArg Sigma.fst h
    simp at hfst
  let x : Fin 2 → Fin 3 → ℝ := ![ ![1, 1, 0], ![1, 0, 1] ]
  let sStar : Fin 3 → ℝ := fun v ↦ if ∃ k : Fin 2, x k v = 1 then 1 else 0
  let ω : Fin 2 → GEdge vrpExample.G → ℝ :=
    ![walkEdgeIndicator vrpExample.G w₀, walkEdgeIndicator vrpExample.G w₁]
  have hxUpper : x ∈ vrpExample.depotUpperFeasible () := by
    refine ⟨⟨fun v hv ↦ ?_, fun k ↦ ?_, fun k v ↦ ?_⟩, fun k ↦ ?_⟩
    · fin_cases v
      · exact absurd rfl hv
      · simp [x, Fin.sum_univ_two]
      · simp [x, Fin.sum_univ_two]
    · fin_cases k <;> simp [vrpExample, x, Fin.sum_univ_three] <;> norm_num
    · fin_cases k <;> fin_cases v <;> simp [x]
    · fin_cases k <;> simp [vrpExample, x]
  have hl_apply (u v : Fin 3) (a : vrpExample.G.AdjHom u v) :
      vrpExample.l (Digraph.sigmaAdjHomEquiv vrpExample.G ⟨u, v, a⟩) =
        if (u, v) = (1, 2) ∨ (u, v) = (2, 1) then 2 else 1 := by
    change (if (Digraph.sigmaAdjHomEquiv vrpExample.G ⟨u, v, a⟩ : Fin 3 × Fin 3) = (1, 2) ∨
        (Digraph.sigmaAdjHomEquiv vrpExample.G ⟨u, v, a⟩ : Fin 3 × Fin 3) = (2, 1) then 2 else 1) =
      if (u, v) = (1, 2) ∨ (u, v) = (2, 1) then 2 else 1
    rw [Digraph.sigmaAdjHomEquiv_apply_coe]
  have hroute : ∀ k : Fin 2, ω k ∈ vrpExample.vehicleRouteFeasible k x () := by
    have hωk : ∀ k : Fin 2, ∀ {w : TauCeti.ArrowWalk vrpExample.G.AdjHom 0 0},
        w.arrows.Nodup → 0 < w.length → (∀ v : Fin 3, x k v = 1 → v ∈ w.vertices) →
        (∑ e : GEdge vrpExample.G, vrpExample.l e * walkEdgeIndicator vrpExample.G w e ≤
          vrpExample.f k) →
        walkEdgeIndicator vrpExample.G w ∈ vrpExample.vehicleRouteFeasible k x () := by
      intro k w hwnodup hwlen hvis hfuel
      refine ⟨walkEdgeIndicator_binary vrpExample.G w, fun v ↦ ?_,
        vrpExample.closedWalk_flow_conservation hwnodup, fun S _ v hvS hv₀ ↦ ?_, hfuel⟩
      · rcases hxUpper.1.2.2 k v with h0 | h1
        · rw [h0]; exact Finset.sum_nonneg fun e _ ↦ walkEdgeIndicator_nonneg vrpExample.G w e
        · rw [h1]; exact vrpExample.closedWalk_outEdges_ge_one hwlen (hvis v h1)
      · rcases hxUpper.1.2.2 k v with h0 | h1
        · rw [h0]; exact Finset.sum_nonneg fun e _ ↦ walkEdgeIndicator_nonneg vrpExample.G w e
        · rw [h1]; exact vrpExample.closedWalk_subtour_cut (hvis v h1) hvS hv₀
    intro k
    fin_cases k
    · refine hωk 0 hw₀Nodup (by simp [w₀]) (fun v hv ↦ ?_) ?_
      · fin_cases v
        · simp [w₀]
        · simp [w₀]
        · simp [x] at hv
      · rw [sum_mul_walkEdgeIndicator hw₀Nodup vrpExample.l]
        simp only [w₀, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, List.nil_append,
          List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil, add_zero, hl_apply]
        simp [vrpExample]; norm_num
    · refine hωk 1 hw₁Nodup (by simp [w₁]) (fun v hv ↦ ?_) ?_
      · fin_cases v
        · simp [w₁]
        · simp [x] at hv
        · simp [w₁]
      · rw [sum_mul_walkEdgeIndicator hw₁Nodup vrpExample.l]
        simp only [w₁, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, List.nil_append,
          List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil, add_zero, hl_apply]
        simp [vrpExample]; norm_num
  have hfull : (x, sStar, ω) ∈ vrpExample.fullFeasible () := by
    refine vrpExample.fullFeasible_iff_decoupled.mpr ⟨hxUpper, fun v ↦ ?_, fun v ↦ ?_, hroute⟩
    · dsimp [sStar]; split_ifs <;> simp
    · dsimp [sStar]
      split_ifs with hv
      · obtain ⟨k₀, hk₀⟩ := hv
        have hle : x k₀ v ≤ ∑ k : Fin 2, x k v :=
          Finset.single_le_sum (f := fun k ↦ x k v)
            (fun k _ ↦ by fin_cases k <;> fin_cases v <;> simp [x]) (Finset.mem_univ k₀)
        linarith
      · exact Finset.sum_nonneg fun k _ ↦ by fin_cases k <;> fin_cases v <;> simp [x]
  have hobj : vrpExample.fullObjective () sStar = 8 := by
    have hs0 : sStar 0 = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ⟨0, by simp [x]⟩ h
    have hs1 : sStar 1 = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ⟨0, by simp [x]⟩ h
    have hs2 : sStar 2 = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ⟨1, by simp [x]⟩ h
    simp [VehicleRoutingProblem.fullObjective_def, vrpExample, Fin.sum_univ_three, hs0, hs1, hs2]
    norm_num
  refine ⟨x, sStar, ω, hfull, hxUpper, hroute, hobj, fun x' s' ω' hfeas' ↦ ?_⟩
  rw [hobj, vrpExample.fullObjective_def]
  have hs'bin := (vrpExample.fullFeasible_iff_decoupled.mp hfeas').2.1
  simp only [vrpExample, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rcases hs'bin 0 with h0 | h0 <;> rcases hs'bin 1 with h1 | h1 <;>
    rcases hs'bin 2 with h2 | h2 <;> linarith

/-- Embed `VehicleRoutingProblem` into `HierarchicalProgram Θ (K × V) (V ⊕ (K × GEdge P.G))`,
flattening vehicle-vertex assignments `x : K × V → ℝ` at the upper level and pairing
satisfied-demand indicators `s : V → ℝ` with per-vehicle route edge indicators
`ω : K × GEdge P.G → ℝ` at the lower level, negating demand rewards to express maximization as
minimization. -/
def VehicleRoutingProblem.toHierarchicalProgram {Θ V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] (P : VehicleRoutingProblem Θ V K) :
    HierarchicalProgram Θ (K × V) (V ⊕ (K × GEdge P.G)) where
  paramSpace := P.paramSpace
  X θ := {xFlat : K × V → ℝ | (fun k v ↦ xFlat (k, v)) ∈ P.depotUpperFeasible θ}
  Y xFlat θ := {yFlat : V ⊕ (K × GEdge P.G) → ℝ |
    (∀ v, yFlat (.inl v) = 0 ∨ yFlat (.inl v) = 1) ∧
    (∀ v, yFlat (.inl v) ≤ ∑ k : K, xFlat (k, v)) ∧
    ∀ k : K, (fun e ↦ yFlat (.inr (k, e))) ∈
      P.vehicleRouteFeasible k (fun k' v ↦ xFlat (k', v)) θ}
  c _ := 0
  d θ := Sum.elim (fun v ↦ -(P.δ θ v)) (fun _ ↦ 0)

/-- Master feasibility in `P.toHierarchicalProgram` coincides with `P.fullFeasible θ`. -/
theorem VehicleRoutingProblem.mem_masterFeasible_iff_fullFeasible {Θ V K : Type*} [Fintype V]
    [DecidableEq V] [Fintype K] (P : VehicleRoutingProblem Θ V K) {θ : Θ}
    {xFlat : K × V → ℝ} {yFlat : V ⊕ (K × GEdge P.G) → ℝ} :
    (xFlat, yFlat) ∈ P.toHierarchicalProgram.masterFeasible θ ↔
      ((fun k v ↦ xFlat (k, v)), (fun v ↦ yFlat (.inl v)),
        (fun k e ↦ yFlat (.inr (k, e)))) ∈ P.fullFeasible θ := by
  rw [HierarchicalProgram.mem_masterFeasible_iff, P.fullFeasible_iff_decoupled]
  rfl

/-- Master cost in `P.toHierarchicalProgram` equals `- P.fullObjective θ s` where
`s v = yFlat (.inl v)`. -/
theorem VehicleRoutingProblem.masterCost_eq_neg_fullObjective {Θ V K : Type*} [Fintype V]
    [DecidableEq V] [Fintype K] (P : VehicleRoutingProblem Θ V K) (θ : Θ)
    (xFlat : K × V → ℝ) (yFlat : V ⊕ (K × GEdge P.G) → ℝ) :
    P.toHierarchicalProgram.masterCost θ xFlat yFlat =
      - P.fullObjective θ (fun v ↦ yFlat (.inl v)) := by
  simp only [HierarchicalProgram.masterCost_def, P.fullObjective_def,
    VehicleRoutingProblem.toHierarchicalProgram, dotProduct, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    add_zero, neg_mul, Finset.sum_neg_distrib]

/-- The lower-level objective image of `P.toHierarchicalProgram` is bounded below for any
`xFlat` and `θ`. -/
theorem VehicleRoutingProblem.bddBelow_lower {Θ V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] (P : VehicleRoutingProblem Θ V K) (θ : Θ) (xFlat : K × V → ℝ) :
    BddBelow ((fun yFlat ↦ P.toHierarchicalProgram.d θ ⬝ᵥ yFlat) ''
      P.toHierarchicalProgram.Y xFlat θ) := by
  refine ⟨- ∑ v : V, |P.δ θ v|, ?_⟩
  rintro _ ⟨yFlat, hyFlat, rfl⟩
  dsimp only
  have hdot : P.toHierarchicalProgram.d θ ⬝ᵥ yFlat = - ∑ v : V, P.δ θ v * yFlat (.inl v) := by
    change Sum.elim (fun v ↦ -(P.δ θ v)) (fun _ : K × GEdge P.G ↦ (0 : ℝ)) ⬝ᵥ yFlat = _
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero, neg_mul, Finset.sum_neg_distrib]
  rw [hdot, neg_le_neg_iff]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rcases hyFlat.1 v with h0 | h1
  · rw [h0, mul_zero]; exact abs_nonneg _
  · rw [h1, mul_one]; exact le_abs_self _

/-- In `vrpExample`, the zero assignment `0` belongs to `vrpExample.upperFeasible ()` (the
relaxation omitting the depot-departure constraint) but not to `vrpExample.depotUpperFeasible ()`,
witnessing why enforcing `x k v₀ = 1` is required for equivalence with the full routing
feasible set. -/
theorem VehicleRoutingProblem.exists_upperFeasible_not_mem_depotUpperFeasible :
    (0 : Fin 2 → Fin 3 → ℝ) ∈ vrpExample.upperFeasible () ∧
      (0 : Fin 2 → Fin 3 → ℝ) ∉ vrpExample.depotUpperFeasible () := by
  refine ⟨⟨fun v _ ↦ ?_, fun k ↦ ?_, fun _ _ ↦ Or.inl rfl⟩, fun h ↦ ?_⟩
  · simp
  · fin_cases k <;> simp [vrpExample]
  · have h0 : (0 : Fin 2 → Fin 3 → ℝ) 0 vrpExample.v₀ = 1 :=
      (vrpExample.mem_depotUpperFeasible_iff.mp h).2 0
    simp at h0

end MultiAgentRouting

end Papers.arxiv_2512_03547
