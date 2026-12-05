module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Gourvès, Michael Lampis, Nikolaos
   Melissinos, Aris Pagourtzis, "Satisfactory Budget Division", arXiv:2502.00484,
   https://arxiv.org/abs/2502.00484. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Satisfactory Budget Division: Core Model, Observation 1, and Instance 1

This module formalizes the core mathematical model of satisfactory budget division from
Section 1 of Gourvès, Lampis, Melissinos, and Pagourtzis, *"Satisfactory Budget Division"*
(`arXiv:2502.00484`, `techreport.tex`), together with:

* **Definition 1** (`\label{def_cov}`, `techreport.tex:401-404`): `Covers τ x y`, stating that an
  `m`-vector `x` `τ`-covers `y` when `y j ≤ x j` for at least `τ` distinct coordinates `j`.
* **Section 1.1 Model** (`\label{mass_l}`, `techreport.tex:115-142`): `BudgetDivisionInstance`,
  `IsTight`, `IsAllocation`, `totalBudget`, `IsBudgetFeasible`, `LocallySatisfies`, `Satisfies`,
  `SatisfiesOn`, `SatisfiesAll`, `satisfiedCount`, and the utilitarian objective `localSatCount`
  (`f_{util}`, `techreport.tex:1770`).
* **Definition 2** (`ALL-AGENTS-SAT(τ)`, `techreport.tex:825-826`): `AllAgentsSat`, together with
  the Section 5 minimum-budget predicate `MinBudgetSat` and exact minimum `minTotalBudget`.
* **Observation 1** (`\label{obs2}`, `techreport.tex:228-232`): `roundToDemands` and
  `exists_demand_valued_allocation`, showing that any allocation can be rounded down coordinatewise
  into `{0} ∪ {d^i_j : i ∈ N}` without increasing the total budget or losing any local
  satisfaction.
* **Instance 1** (`\label{instance_nocover}`, `techreport.tex:155-168`) and **Observation 5**
  (`\label{imposs}`, `techreport.tex:1474-1487`): the 4-agent, 3-project multimedia library
  instance, the behavior of the allocation `(0.3, 0.6, 0.1)`, and the impossibility of satisfying
  all four agents when `τ = 2` (equivalently `τ = 3 / 2` or `τ = 3 - 1`).
-/

public section

namespace Papers.arxiv_2502_00484

/-! ### Allocations, total budget, and `τ`-coverage (Definition 1) -/

/-- A budget allocation (or solution) across `m` projects assigns a nonnegative real expenditure
to each project (`techreport.tex:126, 1179-1188`). -/
@[expose] def IsAllocation {m : ℕ} (x : Fin m → ℝ) : Prop :=
  ∀ j, 0 ≤ x j

/-- The total budget spent by a vector `x : Fin m → ℝ` across all `m` projects. -/
def totalBudget {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  ∑ j, x j

/-- A solution `x : Fin m → ℝ` is *budget-feasible* if `0 ≤ x j` for every project `j` (hence also
`x j ≤ 1`) and `∑ j, x j ≤ 1` (`techreport.tex:126`). -/
@[expose] def IsBudgetFeasible {m : ℕ} (x : Fin m → ℝ) : Prop :=
  IsAllocation x ∧ totalBudget x ≤ 1

/-- The number of coordinates `j : Fin m` on which `x` meets or exceeds `y` (`y j ≤ x j`). -/
noncomputable def coverCount {m : ℕ} (x y : Fin m → ℝ) : ℕ :=
  {j : Fin m | y j ≤ x j}.ncard

/-- **Definition 1** (`\label{def_cov}`, `techreport.tex:401-404`): an `m`-vector `x` *`τ`-covers*
an `m`-vector `y` when `y j ≤ x j` holds for at least `τ` distinct coordinates `j`. -/
def Covers (τ : ℝ) {m : ℕ} (x y : Fin m → ℝ) : Prop :=
  τ ≤ (coverCount x y : ℝ)

/-- Every coordinate of a nonnegative allocation is bounded by its total budget. -/
theorem le_totalBudget_of_isAllocation {m : ℕ} {x : Fin m → ℝ} (hx : IsAllocation x) (j : Fin m) :
    x j ≤ totalBudget x :=
  Finset.single_le_sum (fun k _ => hx k) (Finset.mem_univ j)

/-- Every coordinate of a budget-feasible solution lies in `[0, 1]` (`techreport.tex:126`). -/
theorem mem_Icc_of_isBudgetFeasible {m : ℕ} {x : Fin m → ℝ} (hx : IsBudgetFeasible x) (j : Fin m) :
    x j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hx.1 j, (le_totalBudget_of_isAllocation hx.1 j).trans hx.2⟩

/-- The total budget of a nonnegative allocation is nonnegative. -/
theorem totalBudget_nonneg {m : ℕ} {x : Fin m → ℝ} (hx : IsAllocation x) : 0 ≤ totalBudget x :=
  Finset.sum_nonneg fun j _ => hx j

/-- The zero vector is budget-feasible. -/
theorem isBudgetFeasible_zero (m : ℕ) : IsBudgetFeasible (0 : Fin m → ℝ) :=
  ⟨fun _ => le_rfl, by simp [totalBudget]⟩

/-- Characterization of `totalBudget` as the sum of project allocations. -/
theorem totalBudget_eq_sum {m : ℕ} (x : Fin m → ℝ) : totalBudget x = ∑ j, x j := by
  rfl

/-- Characterization of `coverCount` as the cardinality of the filtered `Finset` of projects. -/
theorem coverCount_eq_card_filter {m : ℕ} (x y : Fin m → ℝ)
    [DecidablePred fun j : Fin m => y j ≤ x j] :
    coverCount x y = (Finset.univ.filter fun j : Fin m => y j ≤ x j).card := by
  rw [coverCount, Set.ncard_eq_toFinset_card']
  congr 1
  ext j
  simp

/-- The coverage count between two `m`-vectors is at most `m`. -/
theorem coverCount_le {m : ℕ} (x y : Fin m → ℝ) : coverCount x y ≤ m := by
  classical
  rw [coverCount_eq_card_filter]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

/-- Partition of `m` into locally satisfied and strictly unsatisfied coordinates. -/
theorem coverCount_add_card_lt {m : ℕ} (x y : Fin m → ℝ)
    [DecidablePred fun j : Fin m => x j < y j] :
    coverCount x y + (Finset.univ.filter fun j : Fin m => x j < y j).card = m := by
  classical
  rw [coverCount_eq_card_filter]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun j : Fin m => y j ≤ x j)
  convert h using 2
  · congr 1
    ext j
    simp
  · simp

/-- Exact characterization of `Covers τ x y`. -/
theorem covers_iff {τ : ℝ} {m : ℕ} {x y : Fin m → ℝ} :
    Covers τ x y ↔ τ ≤ (coverCount x y : ℝ) := by
  rfl

/-- Natural-number threshold specialization of `Covers`. -/
theorem covers_natCast_iff {k m : ℕ} {x y : Fin m → ℝ} :
    Covers (k : ℝ) x y ↔ k ≤ coverCount x y := by
  exact Nat.cast_le

/-- At-least-half threshold characterization: `Covers (m / 2) x y` holds iff
`m ≤ 2 * coverCount`. -/
theorem covers_half_iff {m : ℕ} {x y : Fin m → ℝ} :
    Covers ((m : ℝ) / 2) x y ↔ m ≤ 2 * coverCount x y := by
  rw [covers_iff, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm _ (2 : ℝ)]
  exact_mod_cast Iff.rfl

/-- All-but-`c` threshold characterization: for `c ≤ m`, `Covers (m - c) x y` holds iff
`m - c ≤ coverCount x y`. -/
theorem covers_sub_natCast_iff {m c : ℕ} (hc : c ≤ m) {x y : Fin m → ℝ} :
    Covers ((m : ℝ) - (c : ℝ)) x y ↔ m - c ≤ coverCount x y := by
  rw [← Nat.cast_sub hc, covers_natCast_iff]

/-- All-but-one threshold characterization in terms of at most one unsatisfied project. -/
theorem covers_allButOne_iff {m : ℕ} {x y : Fin m → ℝ}
    [DecidablePred fun j : Fin m => x j < y j] :
    Covers ((m : ℝ) - 1) x y ↔ (Finset.univ.filter fun j : Fin m => x j < y j).card ≤ 1 := by
  have hpart := coverCount_add_card_lt x y
  rw [covers_iff]
  constructor
  · intro h
    have hnat : (m : ℝ) - 1 ≤ (coverCount x y : ℝ) := h
    have : (m : ℝ) ≤ (coverCount x y : ℝ) + 1 := by linarith
    have hm : m ≤ coverCount x y + 1 := by exact_mod_cast this
    omega
  · intro h
    have hm : m ≤ coverCount x y + 1 := by omega
    have : (m : ℝ) ≤ (coverCount x y : ℝ) + 1 := by exact_mod_cast hm
    linarith

/-- Threshold `τ = 1` characterization: `x` `1`-covers `y` iff `y j ≤ x j` for some project `j`. -/
theorem covers_one_iff {m : ℕ} {x y : Fin m → ℝ} :
    Covers 1 x y ↔ ∃ j : Fin m, y j ≤ x j := by
  classical
  rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, covers_natCast_iff, coverCount_eq_card_filter,
    Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Threshold `τ = m` characterization: `x` `m`-covers `y` iff `y j ≤ x j` for every project `j`. -/
theorem covers_all_iff {m : ℕ} {x y : Fin m → ℝ} :
    Covers (m : ℝ) x y ↔ ∀ j : Fin m, y j ≤ x j := by
  classical
  rw [covers_natCast_iff, coverCount_eq_card_filter]
  constructor
  · intro h
    have heq : (Finset.univ.filter fun j : Fin m => y j ≤ x j) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using h)
    intro j
    have hj : j ∈ Finset.univ.filter (fun k : Fin m => y k ≤ x k) := by simp [heq]
    exact (Finset.mem_filter.mp hj).2
  · intro h
    have heq : (Finset.univ.filter fun j : Fin m => y j ≤ x j) = Finset.univ := by
      ext j
      simp [h j]
    simp [heq]

/-- Every `m`-vector `τ`-covers itself whenever `τ ≤ m`. -/
theorem covers_self {τ : ℝ} {m : ℕ} (hτ : τ ≤ m) (x : Fin m → ℝ) : Covers τ x x := by
  classical
  rw [covers_iff, coverCount_eq_card_filter]
  simpa using hτ

/-- `Covers` is antitone in the threshold `τ`. -/
theorem Covers.of_le_threshold {τ₁ τ₂ : ℝ} {m : ℕ} {x y : Fin m → ℝ}
    (h : Covers τ₂ x y) (hτ : τ₁ ≤ τ₂) : Covers τ₁ x y :=
  hτ.trans h

/-- Increasing an allocation coordinatewise preserves `τ`-coverage. -/
theorem Covers.mono_left {τ : ℝ} {m : ℕ} {x x' y : Fin m → ℝ}
    (h : Covers τ x y) (hxx' : ∀ j, x j ≤ x' j) : Covers τ x' y := by
  rw [covers_iff] at h ⊢
  refine h.trans (Nat.cast_le.mpr ?_)
  exact Set.ncard_le_ncard (fun j (hj : y j ≤ x j) => hj.trans (hxx' j)) (Set.toFinite _)

/-- Decreasing a demand vector coordinatewise preserves `τ`-coverage. -/
theorem Covers.mono_right {τ : ℝ} {m : ℕ} {x y y' : Fin m → ℝ}
    (h : Covers τ x y) (hy'y : ∀ j, y' j ≤ y j) : Covers τ x y' := by
  rw [covers_iff] at h ⊢
  refine h.trans (Nat.cast_le.mpr ?_)
  exact Set.ncard_le_ncard (fun j (hj : y j ≤ x j) => (hy'y j).trans hj) (Set.toFinite _)

/-- If the local-satisfaction relation agrees at every coordinate, `coverCount` is equal. -/
theorem coverCount_congr {m : ℕ} {x₁ x₂ y : Fin m → ℝ}
    (h : ∀ j, y j ≤ x₁ j ↔ y j ≤ x₂ j) : coverCount x₁ y = coverCount x₂ y := by
  unfold coverCount
  congr 1
  ext j
  exact h j

/-! ### Budget division instances (Section 1.1) -/

/-- An instance of the satisfactory budget division problem with `n` agents and `m` projects
(`techreport.tex:115-130`, equation `\label{mass_l}`): each agent `i` reports nonnegative demands
`demand i j` summing to at most `1`. -/
@[ext]
structure BudgetDivisionInstance (n m : ℕ) where
  /-- The demand `d^i_j` reported by agent `i` for project `j`. -/
  demand : Fin n → Fin m → ℝ
  /-- Every reported demand is nonnegative. -/
  demand_nonneg : ∀ i j, 0 ≤ demand i j
  /-- Equation (1): every agent's demands sum to at most `1`. -/
  sum_demand_le_one : ∀ i, ∑ j, demand i j ≤ 1

/-- Characterization of `IsBudgetFeasible` as nonnegativity plus unit budget cap. -/
theorem isBudgetFeasible_iff {m : ℕ} {x : Fin m → ℝ} :
    IsBudgetFeasible x ↔ IsAllocation x ∧ totalBudget x ≤ 1 := Iff.rfl

namespace BudgetDivisionInstance

variable {n m : ℕ} (I : BudgetDivisionInstance n m)

/-- Every agent's own demand vector is a budget-feasible allocation. -/
theorem demand_isBudgetFeasible (i : Fin n) : IsBudgetFeasible (I.demand i) :=
  ⟨I.demand_nonneg i, I.sum_demand_le_one i⟩

/-- Every reported demand lies in `[0, 1]`. -/
theorem demand_le_one (i : Fin n) (j : Fin m) : I.demand i j ≤ 1 :=
  (mem_Icc_of_isBudgetFeasible (I.demand_isBudgetFeasible i) j).2

/-- An instance has *tight demands* if every agent's total demand equals `1`
(`techreport.tex:355, 835, 864-867, 1175`). -/
@[expose] def IsTight : Prop :=
  ∀ i, ∑ j, I.demand i j = 1

/-- Agent `i` is *locally satisfied* by `x` on project `j` if `I.demand i j ≤ x j`
(`techreport.tex:141`). -/
@[expose] def LocallySatisfies (x : Fin m → ℝ) (i : Fin n) (j : Fin m) : Prop :=
  I.demand i j ≤ x j

/-- Agent `i` is *satisfied* (or *covered*) by `x` at threshold `τ` if `x` `τ`-covers `I.demand i`
(`techreport.tex:141, 401-404`). -/
@[expose] def Satisfies (τ : ℝ) (x : Fin m → ℝ) (i : Fin n) : Prop :=
  Covers τ x (I.demand i)

/-- Characterization of `Satisfies` in terms of `Covers`. -/
theorem satisfies_iff_covers {τ : ℝ} {x : Fin m → ℝ} {i : Fin n} :
    I.Satisfies τ x i ↔ Covers τ x (I.demand i) := Iff.rfl

/-- A solution `x` satisfies every agent in a subset `S ⊆ Set.univ` (`techreport.tex:228`). -/
@[expose] def SatisfiesOn (τ : ℝ) (x : Fin m → ℝ) (S : Set (Fin n)) : Prop :=
  ∀ i ∈ S, I.Satisfies τ x i

/-- A solution `x` satisfies all `n` agents at threshold `τ`. -/
@[expose] def SatisfiesAll (τ : ℝ) (x : Fin m → ℝ) : Prop :=
  ∀ i, I.Satisfies τ x i

/-- The number of agents satisfied by `x` at threshold `τ`. -/
noncomputable def satisfiedCount (τ : ℝ) (x : Fin m → ℝ) : ℕ :=
  {i : Fin n | I.Satisfies τ x i}.ncard

/-- The utilitarian social welfare `f_{util}(x)` (`techreport.tex:1770`): the total number of
agent-project pairs `(i, j)` for which agent `i` is locally satisfied on project `j`. -/
noncomputable def localSatCount (x : Fin m → ℝ) : ℕ :=
  {p : Fin n × Fin m | I.demand p.1 p.2 ≤ x p.2}.ncard

/-- **Definition 2** (`ALL-AGENTS-SAT(τ)`, `techreport.tex:825-826`): the instance `I` admits a
budget-feasible solution satisfying all agents at threshold `τ`. -/
@[expose] def AllAgentsSat (τ : ℝ) : Prop :=
  ∃ x : Fin m → ℝ, IsBudgetFeasible x ∧ I.SatisfiesAll τ x

/-- Section 5 decision predicate (`techreport.tex:1174-1194`): the instance `I` admits a
nonnegative allocation of total budget at most `B` satisfying all agents at threshold `τ`. -/
@[expose] def MinBudgetSat (τ B : ℝ) : Prop :=
  ∃ x : Fin m → ℝ, IsAllocation x ∧ totalBudget x ≤ B ∧ I.SatisfiesAll τ x

/-- Existential characterization of `AllAgentsSat`. -/
theorem allAgentsSat_iff_exists {τ : ℝ} :
    I.AllAgentsSat τ ↔ ∃ x : Fin m → ℝ, IsBudgetFeasible x ∧ I.SatisfiesAll τ x := Iff.rfl

/-- Existential characterization of `MinBudgetSat`. -/
theorem minBudgetSat_iff_exists {τ B : ℝ} :
    I.MinBudgetSat τ B ↔
      ∃ x : Fin m → ℝ, IsAllocation x ∧ totalBudget x ≤ B ∧ I.SatisfiesAll τ x := Iff.rfl

/-- Section 5 optimization objective (`techreport.tex:1174-1176`): the infimum total budget over
all nonnegative allocations satisfying every agent of `I` at threshold `τ`. -/
noncomputable def minTotalBudget (τ : ℝ) : ℝ :=
  sInf (totalBudget '' {x : Fin m → ℝ | IsAllocation x ∧ I.SatisfiesAll τ x})

/-- The zero-agent-or-zero-demand trivial instance exists for all `n, m`. -/
instance instInhabited : Inhabited (BudgetDivisionInstance n m) :=
  ⟨⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => by simp⟩⟩

/-- Characterization of `satisfiedCount` as the cardinality of the filtered agent `Finset`. -/
theorem satisfiedCount_eq_card_filter (τ : ℝ) (x : Fin m → ℝ)
    [DecidablePred fun i : Fin n => I.Satisfies τ x i] :
    I.satisfiedCount τ x = (Finset.univ.filter fun i : Fin n => I.Satisfies τ x i).card := by
  rw [satisfiedCount, Set.ncard_eq_toFinset_card']
  congr 1
  ext i
  simp

/-- The number of satisfied agents never exceeds `n`. -/
theorem satisfiedCount_le (τ : ℝ) (x : Fin m → ℝ) : I.satisfiedCount τ x ≤ n := by
  classical
  rw [satisfiedCount_eq_card_filter]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- All agents are satisfied iff `satisfiedCount τ x = n`. -/
theorem satisfiesAll_iff_satisfiedCount_eq (τ : ℝ) (x : Fin m → ℝ) :
    I.SatisfiesAll τ x ↔ I.satisfiedCount τ x = n := by
  classical
  rw [SatisfiesAll, satisfiedCount_eq_card_filter]
  constructor
  · intro h
    have heq : (Finset.univ.filter fun i : Fin n => I.Satisfies τ x i) = Finset.univ := by
      ext i
      simp [h i]
    simp [heq]
  · intro h i
    have heq : (Finset.univ.filter fun k : Fin n => I.Satisfies τ x k) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h])
    have hi : i ∈ Finset.univ.filter (fun k : Fin n => I.Satisfies τ x k) := by simp [heq]
    exact (Finset.mem_filter.mp hi).2

/-- `localSatCount` agrees literally with `f_{util}(x) = ∑ i, ∑ j, 1(x_j ≥ d^i_j)`
(`techreport.tex:1770`). -/
theorem localSatCount_eq_sum (x : Fin m → ℝ)
    [∀ i j, Decidable (I.demand i j ≤ x j)] :
    I.localSatCount x = ∑ i : Fin n, ∑ j : Fin m, if I.demand i j ≤ x j then 1 else 0 := by
  classical
  rw [localSatCount, Set.ncard_eq_toFinset_card']
  have hcard :
      ({p : Fin n × Fin m | I.demand p.1 p.2 ≤ x p.2}.toFinset).card =
        ∑ p : Fin n × Fin m, if I.demand p.1 p.2 ≤ x p.2 then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext p
    simp
  rw [hcard, Fintype.sum_prod_type]

/-- Any agent's demand vector satisfies that agent herself whenever `τ ≤ m`. -/
theorem satisfies_self {τ : ℝ} (hτ : τ ≤ m) (i : Fin n) : I.Satisfies τ (I.demand i) i :=
  covers_self hτ (I.demand i)

/-- Increasing an allocation coordinatewise preserves satisfaction of an agent. -/
theorem Satisfies.mono {τ : ℝ} {x x' : Fin m → ℝ} {i : Fin n}
    (h : I.Satisfies τ x i) (hxx' : ∀ j, x j ≤ x' j) : I.Satisfies τ x' i :=
  Covers.mono_left h hxx'

/-- Increasing an allocation coordinatewise preserves `SatisfiesAll`. -/
theorem SatisfiesAll.mono {τ : ℝ} {x x' : Fin m → ℝ}
    (h : I.SatisfiesAll τ x) (hxx' : ∀ j, x j ≤ x' j) : I.SatisfiesAll τ x' :=
  fun i => (h i).mono I hxx'

/-- For `m ≥ 1`, any instance can be tightened row-by-row to an `IsTight` instance with
coordinatewise larger demands, so any solution satisfying the tightened instance also satisfies `I`
(`techreport.tex:355, 1513-1515`). -/
noncomputable def tighten (hm : 0 < m) : BudgetDivisionInstance n m where
  demand i j :=
    if j = ⟨0, hm⟩ then I.demand i j + (1 - ∑ k, I.demand i k) else I.demand i j
  demand_nonneg i j := by
    split_ifs
    · linarith [I.demand_nonneg i j, I.sum_demand_le_one i]
    · exact I.demand_nonneg i j
  sum_demand_le_one i := by
    have hsum :
        (∑ j : Fin m,
          if j = ⟨0, hm⟩ then I.demand i j + (1 - ∑ k, I.demand i k) else I.demand i j) = 1 := by
      rw [Finset.sum_congr rfl fun j _ =>
        (show (if j = ⟨0, hm⟩ then I.demand i j + (1 - ∑ k, I.demand i k) else I.demand i j) =
          I.demand i j + if j = ⟨0, hm⟩ then 1 - ∑ k, I.demand i k else 0 by split_ifs <;> ring)]
      rw [Finset.sum_add_distrib]
      simp
    exact hsum.le

/-- The tightened instance has every row sum equal to `1`. -/
theorem isTight_tighten (hm : 0 < m) : (I.tighten hm).IsTight := by
  intro i
  simp only [tighten]
  rw [Finset.sum_congr rfl fun j _ =>
    (show (if j = ⟨0, hm⟩ then I.demand i j + (1 - ∑ k, I.demand i k) else I.demand i j) =
      I.demand i j + if j = ⟨0, hm⟩ then 1 - ∑ k, I.demand i k else 0 by split_ifs <;> ring)]
  rw [Finset.sum_add_distrib]
  simp

/-- Tightening only increases demands, so satisfaction transfers back to `I`. -/
theorem demand_le_tighten (hm : 0 < m) (i : Fin n) (j : Fin m) :
    I.demand i j ≤ (I.tighten hm).demand i j := by
  simp only [tighten]
  split_ifs
  · linarith [I.sum_demand_le_one i]
  · exact le_rfl

/-- Any allocation satisfying agent `i` in `I.tighten hm` satisfies agent `i` in `I`. -/
theorem satisfies_of_tighten {τ : ℝ} (hm : 0 < m) {x : Fin m → ℝ} {i : Fin n}
    (h : (I.tighten hm).Satisfies τ x i) : I.Satisfies τ x i :=
  Covers.mono_right h (I.demand_le_tighten hm i)

/-! ### Observation 1: rounding allocations to `{0} ∪ {d^i_j : i ∈ N}` -/

/-- The finite candidate set `{0} ∪ {d^i_j : i ∈ N}` for project `j` (`techreport.tex:229`). -/
@[expose] def IsDemandOrZero (j : Fin m) (v : ℝ) : Prop :=
  v = 0 ∨ ∃ i : Fin n, v = I.demand i j

/-- Canonical coordinatewise rounding of a nonnegative allocation `x` down to the largest value in
`{0} ∪ {d^i_j : i ∈ N}` not exceeding `x j` (`techreport.tex:231-232`). -/
noncomputable def roundToDemands (x : Fin m → ℝ) (j : Fin m) : ℝ := by
  classical
  exact if hx : 0 ≤ x j then
    ((insert (0 : ℝ) (Finset.univ.image fun i : Fin n => I.demand i j)).filter
      fun v => v ≤ x j).max'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 _, hx⟩⟩
  else 0

/-- Every coordinate of `I.roundToDemands x` belongs to `{0} ∪ {d^i_j : i ∈ N}`. -/
theorem roundToDemands_isDemandOrZero (x : Fin m → ℝ) (j : Fin m) :
    I.IsDemandOrZero j (I.roundToDemands x j) := by
  classical
  unfold roundToDemands
  split_ifs with hx
  · have hmem := Finset.max'_mem
      ((insert (0 : ℝ) (Finset.univ.image fun i : Fin n => I.demand i j)).filter fun v => v ≤ x j)
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 _, hx⟩⟩
    rcases Finset.mem_insert.mp (Finset.mem_filter.mp hmem).1 with h0 | himg
    · exact Or.inl h0
    · rcases Finset.mem_image.mp himg with ⟨i, _, hi⟩
      exact Or.inr ⟨i, hi.symm⟩
  · exact Or.inl rfl

/-- `I.roundToDemands x` is always a nonnegative allocation. -/
theorem isAllocation_roundToDemands (x : Fin m → ℝ) : IsAllocation (I.roundToDemands x) := by
  intro j
  rcases I.roundToDemands_isDemandOrZero x j with h0 | ⟨i, hi⟩
  · simp [h0]
  · rw [hi]
    exact I.demand_nonneg i j

/-- For any allocation `x`, `I.roundToDemands x j ≤ x j` at every project `j`. -/
theorem roundToDemands_le {x : Fin m → ℝ} (hx : IsAllocation x) (j : Fin m) :
    I.roundToDemands x j ≤ x j := by
  classical
  unfold roundToDemands
  rw [dite_eq_left (hx j)]
  have hmem := Finset.max'_mem
    ((insert (0 : ℝ) (Finset.univ.image fun i : Fin n => I.demand i j)).filter fun v => v ≤ x j)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 _, hx j⟩⟩
  exact (Finset.mem_filter.mp hmem).2

/-- Rounding an allocation down to `{0} ∪ {d^i_j : i ∈ N}` never increases total budget. -/
theorem totalBudget_roundToDemands_le {x : Fin m → ℝ} (hx : IsAllocation x) :
    totalBudget (I.roundToDemands x) ≤ totalBudget x :=
  Finset.sum_le_sum fun j _ => I.roundToDemands_le hx j

/-- Rounding preserves exact local satisfaction for every agent-project pair `(i, j)`. -/
theorem demand_le_roundToDemands_iff {x : Fin m → ℝ} (hx : IsAllocation x)
    (i : Fin n) (j : Fin m) :
    I.demand i j ≤ I.roundToDemands x j ↔ I.demand i j ≤ x j := by
  classical
  constructor
  · intro h
    exact h.trans (I.roundToDemands_le hx j)
  · intro h
    unfold roundToDemands
    rw [dite_eq_left (hx j)]
    refine Finset.le_max' _ (I.demand i j) ?_
    refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ?_, h⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- Rounding preserves satisfaction of every agent at every threshold `τ`. -/
theorem satisfies_roundToDemands_iff {τ : ℝ} {x : Fin m → ℝ} (hx : IsAllocation x) (i : Fin n) :
    I.Satisfies τ (I.roundToDemands x) i ↔ I.Satisfies τ x i := by
  simp only [Satisfies, Covers, coverCount_congr (I.demand_le_roundToDemands_iff hx i)]

/-- Rounding preserves the utilitarian local-satisfaction count `f_{util}`. -/
theorem localSatCount_roundToDemands {x : Fin m → ℝ} (hx : IsAllocation x) :
    I.localSatCount (I.roundToDemands x) = I.localSatCount x := by
  unfold localSatCount
  congr 1
  ext ⟨i, j⟩
  exact I.demand_le_roundToDemands_iff hx i j

/-- Rounding preserves budget feasibility. -/
theorem isBudgetFeasible_roundToDemands {x : Fin m → ℝ} (hx : IsBudgetFeasible x) :
    IsBudgetFeasible (I.roundToDemands x) :=
  ⟨I.isAllocation_roundToDemands x, (I.totalBudget_roundToDemands_le hx.1).trans hx.2⟩

/-- **Observation 1** (`\label{obs2}`, `techreport.tex:228-232`): for every threshold `τ ∈ [1, m]`
(and in fact any real `τ`), from any nonnegative solution `x` satisfying a subset of agents
`S`, one can construct a nonnegative solution `z` also satisfying `S` such that
`z j ∈ {0} ∪ {d^i_j : i ∈ N}` for every project `j` and `∑ j, z j ≤ ∑ j, x j`. -/
theorem exists_demand_valued_solution (τ : ℝ) {x : Fin m → ℝ} (hx : IsAllocation x)
    (S : Set (Fin n)) (hS : I.SatisfiesOn τ x S) :
    ∃ z : Fin m → ℝ, IsAllocation z ∧ I.SatisfiesOn τ z S ∧
      (∀ j, I.IsDemandOrZero j (z j)) ∧ totalBudget z ≤ totalBudget x :=
  ⟨I.roundToDemands x, I.isAllocation_roundToDemands x,
    fun i hi => (I.satisfies_roundToDemands_iff hx i).mpr (hS i hi),
    I.roundToDemands_isDemandOrZero x, I.totalBudget_roundToDemands_le hx⟩

/-- For every `τ ≤ m`, `I.minTotalBudget τ` is attained by a demand-valued nonnegative allocation
satisfying all agents. -/
theorem exists_attains_minTotalBudget {τ : ℝ} (hτ : τ ≤ m) :
    ∃ z : Fin m → ℝ, IsAllocation z ∧ I.SatisfiesAll τ z ∧
      (∀ j, I.IsDemandOrZero j (z j)) ∧ totalBudget z = I.minTotalBudget τ := by
  classical
  let choices : Fin m → Finset ℝ :=
    fun j => insert 0 (Finset.univ.image fun i : Fin n => I.demand i j)
  let grid : Finset (Fin m → ℝ) := Fintype.piFinset choices
  let feas : Finset (Fin m → ℝ) := grid.filter fun z => IsAllocation z ∧ I.SatisfiesAll τ z
  have hones : IsAllocation (fun _ : Fin m => (1 : ℝ)) ∧
      I.SatisfiesAll τ (fun _ : Fin m => (1 : ℝ)) := by
    refine ⟨fun _ => by norm_num, fun i => ?_⟩
    exact (covers_all_iff.mpr fun j => I.demand_le_one i j).of_le_threshold hτ
  have hgrid_mem : ∀ x : Fin m → ℝ, IsAllocation x → I.roundToDemands x ∈ grid := by
    intro x _
    rw [Fintype.mem_piFinset]
    intro j
    rcases I.roundToDemands_isDemandOrZero x j with h0 | ⟨i, hi⟩
    · simp [choices, h0]
    · exact Finset.mem_insert_of_mem (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hne : feas.Nonempty := by
    refine ⟨I.roundToDemands (fun _ => 1), Finset.mem_filter.mpr ⟨hgrid_mem _ hones.1, ?_, ?_⟩⟩
    · exact I.isAllocation_roundToDemands _
    · exact fun i => (I.satisfies_roundToDemands_iff hones.1 i).mpr (hones.2 i)
  obtain ⟨z, hz_mem, hz_min⟩ := feas.exists_min_image totalBudget hne
  have hz_grid : z ∈ grid := (Finset.mem_filter.mp hz_mem).1
  have hz_feas : IsAllocation z ∧ I.SatisfiesAll τ z := (Finset.mem_filter.mp hz_mem).2
  have hz_dom : ∀ j, I.IsDemandOrZero j (z j) := by
    intro j
    have hj := (Fintype.mem_piFinset.mp hz_grid) j
    rcases Finset.mem_insert.mp hj with h0 | himg
    · exact Or.inl h0
    · rcases Finset.mem_image.mp himg with ⟨i, _, hi⟩
      exact Or.inr ⟨i, hi.symm⟩
  refine ⟨z, hz_feas.1, hz_feas.2, hz_dom, le_antisymm ?_ ?_⟩
  · unfold minTotalBudget
    refine le_csInf ⟨totalBudget z, ⟨z, hz_feas, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hrx : I.roundToDemands x ∈ feas :=
      Finset.mem_filter.mpr ⟨hgrid_mem x hx.1, I.isAllocation_roundToDemands x,
        fun i => (I.satisfies_roundToDemands_iff hx.1 i).mpr (hx.2 i)⟩
    exact (hz_min _ hrx).trans (I.totalBudget_roundToDemands_le hx.1)
  · unfold minTotalBudget
    refine csInf_le ⟨0, ?_⟩ ⟨z, hz_feas, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact totalBudget_nonneg hx.1

/-- For `τ ≤ m`, `I.minTotalBudget τ ≤ B` holds iff `I.MinBudgetSat τ B`. -/
theorem minTotalBudget_le_iff {τ B : ℝ} (hτ : τ ≤ m) :
    I.minTotalBudget τ ≤ B ↔ I.MinBudgetSat τ B := by
  obtain ⟨z, hz_alloc, hz_sat, _, hz_eq⟩ := I.exists_attains_minTotalBudget hτ
  rw [← hz_eq]
  constructor
  · intro hle
    exact ⟨z, hz_alloc, hle, hz_sat⟩
  · rintro ⟨x, hx_alloc, hx_le, hx_sat⟩
    have hle : I.minTotalBudget τ ≤ totalBudget x := by
      unfold minTotalBudget
      refine csInf_le ⟨0, ?_⟩ ⟨x, ⟨hx_alloc, hx_sat⟩, rfl⟩
      rintro _ ⟨y, hy, rfl⟩
      exact totalBudget_nonneg hy.1
    exact (hz_eq ▸ hle).trans hx_le

end BudgetDivisionInstance

/-! ### Instance 1 and Observation 5 (multimedia library counterexample) -/

/-- Raw `4 × 3` demand matrix of **Instance 1** (`\label{instance_nocover}`,
`techreport.tex:155-168`): Alice `(0.5, 0.5, 0)`, Bob `(0, 0.5, 0.5)`, Carl `(0.6, 0.1, 0.3)`,
and Diana `(0.3, 0.1, 0.6)`. -/
noncomputable def libraryDemand : Fin 4 → Fin 3 → ℝ
  | 0 => ![1 / 2, 1 / 2, 0]
  | 1 => ![0, 1 / 2, 1 / 2]
  | 2 => ![3 / 5, 1 / 10, 3 / 10]
  | 3 => ![3 / 10, 1 / 10, 3 / 5]

/-- **Instance 1** (`\label{instance_nocover}`, `techreport.tex:155-168`): the 4-employee,
3-project multimedia library instance. -/
noncomputable def libraryInstance : BudgetDivisionInstance 4 3 where
  demand := libraryDemand
  demand_nonneg i j := by
    fin_cases i <;> fin_cases j <;> norm_num [libraryDemand]
  sum_demand_le_one i := by
    fin_cases i <;> norm_num [libraryDemand, Fin.sum_univ_three]

/-- Every employee in Instance 1 has tight total demand equal to `1`. -/
theorem libraryInstance_isTight : libraryInstance.IsTight := by
  intro i
  fin_cases i <;> norm_num [libraryInstance, libraryDemand, Fin.sum_univ_three]

/-- The illustrative budget division `x = (0.3, 0.6, 0.1)` from Instance 1
(`techreport.tex:167`). -/
noncomputable def libraryExampleAlloc : Fin 3 → ℝ :=
  ![3 / 10, 3 / 5, 1 / 10]

/-- In **Instance 1** (`\label{instance_nocover}`, `techreport.tex:167-168`), with `τ = 2`, the
allocation `x = (0.3, 0.6, 0.1)` is budget-feasible, satisfies Alice (`0`), Bob (`1`), and Diana
(`3`), and does not satisfy Carl (`2`). -/
theorem libraryInstance_exampleAlloc_spec :
    IsBudgetFeasible libraryExampleAlloc ∧
      libraryInstance.Satisfies 2 libraryExampleAlloc 0 ∧
      libraryInstance.Satisfies 2 libraryExampleAlloc 1 ∧
      ¬ libraryInstance.Satisfies 2 libraryExampleAlloc 2 ∧
      libraryInstance.Satisfies 2 libraryExampleAlloc 3 := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num [libraryExampleAlloc]
  · norm_num [totalBudget, libraryExampleAlloc, Fin.sum_univ_three]
  · rw [BudgetDivisionInstance.Satisfies,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, covers_natCast_iff, coverCount_eq_card_filter]
    have hsub : ({1, 2} : Finset (Fin 3)) ⊆
        Finset.univ.filter (fun j : Fin 3 => libraryInstance.demand 0 j ≤ libraryExampleAlloc j) :=
      by intro j hj
         simp only [Finset.mem_insert, Finset.mem_singleton] at hj
         rcases hj with rfl | rfl <;>
           norm_num [libraryInstance, libraryDemand, libraryExampleAlloc]
    exact le_trans (by decide) (Finset.card_le_card hsub)
  · rw [BudgetDivisionInstance.Satisfies,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, covers_natCast_iff, coverCount_eq_card_filter]
    have hsub : ({0, 1} : Finset (Fin 3)) ⊆
        Finset.univ.filter (fun j : Fin 3 => libraryInstance.demand 1 j ≤ libraryExampleAlloc j) :=
      by intro j hj
         simp only [Finset.mem_insert, Finset.mem_singleton] at hj
         rcases hj with rfl | rfl <;>
           norm_num [libraryInstance, libraryDemand, libraryExampleAlloc]
    exact le_trans (by decide) (Finset.card_le_card hsub)
  · rw [BudgetDivisionInstance.Satisfies,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, covers_natCast_iff, coverCount_eq_card_filter]
    have hsub :
        Finset.univ.filter (fun j : Fin 3 => libraryInstance.demand 2 j ≤ libraryExampleAlloc j) ⊆
          ({1} : Finset (Fin 3)) := by
      intro j hj
      have hle := (Finset.mem_filter.mp hj).2
      fin_cases j <;>
        simp [libraryInstance, libraryDemand, libraryExampleAlloc] at hle ⊢ <;> norm_num at hle
    have hcard := Finset.card_le_card hsub
    simp at hcard
    omega
  · rw [BudgetDivisionInstance.Satisfies,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, covers_natCast_iff, coverCount_eq_card_filter]
    have hsub : ({0, 1} : Finset (Fin 3)) ⊆
        Finset.univ.filter (fun j : Fin 3 => libraryInstance.demand 3 j ≤ libraryExampleAlloc j) :=
      by intro j hj
         simp only [Finset.mem_insert, Finset.mem_singleton] at hj
         rcases hj with rfl | rfl <;>
           norm_num [libraryInstance, libraryDemand, libraryExampleAlloc]
    exact le_trans (by decide) (Finset.card_le_card hsub)

/-- Helper: in `Fin 3`, covering at threshold `2` holds iff at least one of each pair of
unsatisfied coordinates is avoided (i.e. at most one coordinate fails). -/
theorem covers_two_fin3_iff {x y : Fin 3 → ℝ} :
    Covers 2 x y ↔
      (y 0 ≤ x 0 ∧ y 1 ≤ x 1) ∨ (y 0 ≤ x 0 ∧ y 2 ≤ x 2) ∨ (y 1 ≤ x 1 ∧ y 2 ≤ x 2) := by
  classical
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, covers_natCast_iff, coverCount_eq_card_filter]
  constructor
  · intro h
    by_cases h0 : y 0 ≤ x 0
    · by_cases h1 : y 1 ≤ x 1
      · exact Or.inl ⟨h0, h1⟩
      · by_cases h2 : y 2 ≤ x 2
        · exact Or.inr (Or.inl ⟨h0, h2⟩)
        · have hsub : (Finset.univ.filter fun j : Fin 3 => y j ≤ x j) ⊆ {0} := by
            intro j hj
            have hle := (Finset.mem_filter.mp hj).2
            fin_cases j
            · simp
            · exact absurd hle h1
            · exact absurd hle h2
          have hc := Finset.card_le_card hsub
          simp at hc
          omega
    · by_cases h1 : y 1 ≤ x 1
      · by_cases h2 : y 2 ≤ x 2
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
        · have hsub : (Finset.univ.filter fun j : Fin 3 => y j ≤ x j) ⊆ {1} := by
            intro j hj
            have hle := (Finset.mem_filter.mp hj).2
            fin_cases j
            · exact absurd hle h0
            · simp
            · exact absurd hle h2
          have hc := Finset.card_le_card hsub
          simp at hc
          omega
      · have hsub : (Finset.univ.filter fun j : Fin 3 => y j ≤ x j) ⊆ {2} := by
          intro j hj
          have hle := (Finset.mem_filter.mp hj).2
          fin_cases j
          · exact absurd hle h0
          · exact absurd hle h1
          · simp
        have hc := Finset.card_le_card hsub
        simp at hc
        omega
  · intro h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine le_trans (by decide : 2 ≤ ({0, 1} : Finset (Fin 3)).card) (Finset.card_le_card ?_)
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp [ha, hb]
    · refine le_trans (by decide : 2 ≤ ({0, 2} : Finset (Fin 3)).card) (Finset.card_le_card ?_)
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp [ha, hb]
    · refine le_trans (by decide : 2 ≤ ({1, 2} : Finset (Fin 3)).card) (Finset.card_le_card ?_)
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp [ha, hb]

/-- For `m = 3`, `(3 / 2)`-coverage coincides with `2`-coverage. -/
theorem covers_three_halves_iff {x y : Fin 3 → ℝ} :
    Covers ((3 : ℝ) / 2) x y ↔ Covers 2 x y := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, covers_half_iff,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, covers_natCast_iff]
  omega

/-- **Observation 5** (`\label{imposs}`, `techreport.tex:1474-1487`): no budget-feasible solution
satisfies all four agents of Instance 1 (`libraryInstance`) when `τ = 2`. -/
theorem not_allAgentsSat_libraryInstance : ¬ libraryInstance.AllAgentsSat 2 := by
  rintro ⟨x, ⟨hx0, hxsum⟩, hsat⟩
  have hsum : x 0 + x 1 + x 2 ≤ 1 := by simpa [totalBudget, Fin.sum_univ_three] using hxsum
  have hn0 := hx0 0
  have hn1 := hx0 1
  have hn2 := hx0 2
  have h0 := covers_two_fin3_iff.mp (hsat 0)
  have h1 := covers_two_fin3_iff.mp (hsat 1)
  have h2 := covers_two_fin3_iff.mp (hsat 2)
  have h3 := covers_two_fin3_iff.mp (hsat 3)
  simp only [libraryInstance, libraryDemand, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2 h3
  by_cases hx1 : (1 : ℝ) / 2 ≤ x 1
  · have hx2 : (3 : ℝ) / 10 ≤ x 2 := by
      rcases h2 with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, hb⟩ <;> linarith
    have hx0' : (3 : ℝ) / 10 ≤ x 0 := by
      rcases h3 with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, hb⟩ <;> linarith
    linarith
  · have hx0' : (1 : ℝ) / 2 ≤ x 0 := by
      rcases h0 with ⟨_, hb⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith
    have hx2 : (1 : ℝ) / 2 ≤ x 2 := by
      rcases h1 with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨ha, _⟩ <;> linarith
    rcases h2 with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith

/-- Corollary of Observation 5 for the at-least-half threshold `τ = m / 2 = 3 / 2` on Instance 1
(`techreport.tex:661, 672`). -/
theorem not_allAgentsSat_libraryInstance_half : ¬ libraryInstance.AllAgentsSat ((3 : ℝ) / 2) := by
  rintro ⟨x, hx, hsat⟩
  exact not_allAgentsSat_libraryInstance ⟨x, hx, fun i => covers_three_halves_iff.mp (hsat i)⟩

end Papers.arxiv_2502_00484
