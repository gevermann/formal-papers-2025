module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fabian Michel, "Wasserstein error bounds for aggregations of continuous-time Markov chains",
arXiv:2512.16634 (2025-12-18), https://arxiv.org/abs/2512.16634. Original paper copyright (c)
2025 Fabian Michel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2512_16634.Preliminaries

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Linear Programming Formulations and Strong Duality for Finite $W_1$

This module formalizes Section 2.2.2 (`\label{prop:wasserstein_equiv}`) of Fabian Michel,
*"Wasserstein error bounds for aggregations of continuous-time Markov chains"*
(`arXiv:2512.16634`), establishing:

1. **Dual potential and primal flow linear programs**: `IsWassersteinPrimalLPFeasible`,
   `IsWassersteinPrimalLPOptimal`, `IsWassersteinDualFlowFeasible`,
   `IsWassersteinDualFlowOptimal`, and `HasNoSimulInOutFlow`, with flow conservation
   (`sum_flow_eq_sub_of_sum_eq`), coupling inclusion
   (`isWassersteinDualFlowFeasible_of_isDiscreteCoupling`), and weak duality bounds.
2. **LP strong duality and Wasserstein identification**: direct reduction to inequality-form LP
   strong duality (`LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible`)
   yielding `wasserstein_lp_strong_duality`, `isWassersteinPrimalLPOptimal_dotProduct_eq`, and
   `isWassersteinDualFlowOptimal_cost_eq`.
3. **Complementary slackness and canonical optimal pair `(f*, γ*)`**: flow and coupling
   complementary slackness (`wasserstein_lp_complementary_slackness`,
   `wasserstein_flow_complementary_slackness`, `wasserstein_complementary_slackness`), and
   existence of an optimal pair `(f*, γ*)` satisfying conditions (i)–(iv) on finite metric spaces
   (`exists_optimal_potential_and_coupling_equiv_of_sum_eq`,
   `exists_optimal_potential_and_coupling_equiv`).

## Main declarations

* `Papers.«arxiv-2512.16634».IsWassersteinPrimalLPFeasible`,
  `Papers.«arxiv-2512.16634».isWassersteinPrimalLPFeasible_iff_isLipOne_and_nonneg`,
  `Papers.«arxiv-2512.16634».IsBoundedLipPot.isWassersteinPrimalLPFeasible`.
* `Papers.«arxiv-2512.16634».IsWassersteinPrimalLPOptimal`,
  `Papers.«arxiv-2512.16634».IsWassersteinDualFlowFeasible`,
  `Papers.«arxiv-2512.16634».sum_flow_eq_sub_of_sum_eq`,
  `Papers.«arxiv-2512.16634».isWassersteinDualFlowFeasible_of_isDiscreteCoupling`,
  `Papers.«arxiv-2512.16634».IsWassersteinDualFlowOptimal`,
  `Papers.«arxiv-2512.16634».HasNoSimulInOutFlow`.
* `Papers.«arxiv-2512.16634».dotProduct_sub_le_flow_cost`,
  `Papers.«arxiv-2512.16634».dotProduct_sub_le_flow_cost_of_sum_eq`,
  `Papers.«arxiv-2512.16634».wassersteinVec_le_flow_cost`.
* `Papers.«arxiv-2512.16634».wasserstein_lp_strong_duality`,
  `Papers.«arxiv-2512.16634».isWassersteinPrimalLPOptimal_dotProduct_eq`,
  `Papers.«arxiv-2512.16634».isWassersteinDualFlowOptimal_cost_eq`.
* `Papers.«arxiv-2512.16634».wasserstein_lp_complementary_slackness`,
  `Papers.«arxiv-2512.16634».wasserstein_flow_complementary_slackness`,
  `Papers.«arxiv-2512.16634».wasserstein_complementary_slackness`.
* `Papers.«arxiv-2512.16634».exists_optimal_potential_and_coupling_equiv_of_sum_eq`,
  `Papers.«arxiv-2512.16634».exists_optimal_potential_and_coupling_equiv`.

## Source correspondence

`main.tex`, `arXiv:2512.16634` (Section 2.2.2):
* Equation `\eqref{eq:wasserstein_finite_primallp}`: `IsWassersteinPrimalLPFeasible`,
  `IsWassersteinPrimalLPOptimal`, `isWassersteinPrimalLPOptimal_dotProduct_eq`.
* Equation `\eqref{eq:wasserstein_finite_duallp}`: `IsWassersteinDualFlowFeasible`,
  `IsWassersteinDualFlowOptimal`, `sum_flow_eq_sub_of_sum_eq`,
  `isWassersteinDualFlowFeasible_of_isDiscreteCoupling`,
  `isWassersteinDualFlowOptimal_cost_eq`.
* Proposition `\label{prop:wasserstein_equiv}` and properties `(i)`–`(iv)`:
  `wasserstein_lp_strong_duality`, `HasNoSimulInOutFlow`,
  `wasserstein_lp_complementary_slackness`, `wasserstein_flow_complementary_slackness`,
  `wasserstein_complementary_slackness`, `exists_optimal_potential_and_coupling_equiv_of_sum_eq`,
  `exists_optimal_potential_and_coupling_equiv`.

-/

@[expose] public section

open scoped BigOperators Matrix
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_16634

/-! ### 1. Linear programming feasibility and optimality predicates -/

section PrimalLPDefs

variable {S : Type*} [PseudoMetricSpace S]

/-- Feasibility for the potential linear program: `0 ≤ f s` for all `s` and
`f r - f s ≤ dist r s` for all `r, s`. -/
def IsWassersteinPrimalLPFeasible (f : S → ℝ) : Prop :=
  (∀ s, 0 ≤ f s) ∧ ∀ r s, f r - f s ≤ dist r s

/-- Definitional equation for `IsWassersteinPrimalLPFeasible`. -/
theorem isWassersteinPrimalLPFeasible_def (f : S → ℝ) :
    IsWassersteinPrimalLPFeasible f = ((∀ s, 0 ≤ f s) ∧ ∀ r s, f r - f s ≤ dist r s) :=
  rfl

/-- Characterization of `IsWassersteinPrimalLPFeasible`. -/
@[simp, grind =]
theorem isWassersteinPrimalLPFeasible_iff (f : S → ℝ) :
    IsWassersteinPrimalLPFeasible f ↔ (∀ s, 0 ≤ f s) ∧ ∀ r s, f r - f s ≤ dist r s :=
  Iff.rfl

/-- A primal LP feasible potential is pointwise nonnegative. -/
theorem IsWassersteinPrimalLPFeasible.nonneg {f : S → ℝ}
    (hf : IsWassersteinPrimalLPFeasible f) (s : S) : 0 ≤ f s :=
  hf.1 s

/-- A primal LP feasible potential satisfies `f r - f s ≤ dist r s` for all `r, s`. -/
theorem IsWassersteinPrimalLPFeasible.sub_le {f : S → ℝ}
    (hf : IsWassersteinPrimalLPFeasible f) (r s : S) : f r - f s ≤ dist r s :=
  hf.2 r s

/-- Every primal LP feasible potential is $1$-Lipschitz. -/
theorem IsWassersteinPrimalLPFeasible.isLipOne {f : S → ℝ}
    (hf : IsWassersteinPrimalLPFeasible f) : IsLipOne f := by
  rw [isLipOne_iff]
  intro r s
  rw [abs_le]
  refine ⟨?_, hf.sub_le r s⟩
  have hsr := hf.sub_le s r
  rw [dist_comm] at hsr
  linarith

/-- Equivalence between `IsWassersteinPrimalLPFeasible f` and `IsLipOne f ∧ ∀ s, 0 ≤ f s`. -/
theorem isWassersteinPrimalLPFeasible_iff_isLipOne_and_nonneg (f : S → ℝ) :
    IsWassersteinPrimalLPFeasible f ↔ IsLipOne f ∧ ∀ s, 0 ≤ f s := by
  refine ⟨fun hf ↦ ⟨hf.isLipOne, hf.nonneg⟩, fun ⟨hlip, hnn⟩ ↦ ⟨hnn, fun r s ↦ ?_⟩⟩
  rw [isLipOne_iff] at hlip
  exact (le_abs_self _).trans (hlip r s)

/-- Every bounded $1$-Lipschitz potential is feasible for the Wasserstein primal LP. -/
theorem IsBoundedLipPot.isWassersteinPrimalLPFeasible [Fintype S] [Nonempty S] {f : S → ℝ}
    (hf : IsBoundedLipPot f) : IsWassersteinPrimalLPFeasible f :=
  (isWassersteinPrimalLPFeasible_iff_isLipOne_and_nonneg f).mpr ⟨hf.isLipOne, hf.nonneg⟩

/-- Optimality for the potential linear program: `f` is primal LP feasible and maximizes
`(p - q) ⬝ᵥ f` over all primal LP feasible potentials. -/
def IsWassersteinPrimalLPOptimal [Fintype S] (p q f : S → ℝ) : Prop :=
  IsWassersteinPrimalLPFeasible f ∧
    ∀ f', IsWassersteinPrimalLPFeasible f' → (p - q) ⬝ᵥ f' ≤ (p - q) ⬝ᵥ f

/-- Definitional equation for `IsWassersteinPrimalLPOptimal`. -/
theorem isWassersteinPrimalLPOptimal_def [Fintype S] (p q f : S → ℝ) :
    IsWassersteinPrimalLPOptimal p q f =
      (IsWassersteinPrimalLPFeasible f ∧
        ∀ f', IsWassersteinPrimalLPFeasible f' → (p - q) ⬝ᵥ f' ≤ (p - q) ⬝ᵥ f) :=
  rfl

/-- Characterization of `IsWassersteinPrimalLPOptimal`. -/
@[simp, grind =]
theorem isWassersteinPrimalLPOptimal_iff [Fintype S] (p q f : S → ℝ) :
    IsWassersteinPrimalLPOptimal p q f ↔
      IsWassersteinPrimalLPFeasible f ∧
        ∀ f', IsWassersteinPrimalLPFeasible f' → (p - q) ⬝ᵥ f' ≤ (p - q) ⬝ᵥ f :=
  Iff.rfl

/-- An optimal primal LP potential is primal LP feasible. -/
theorem IsWassersteinPrimalLPOptimal.isWassersteinPrimalLPFeasible [Fintype S] {p q f : S → ℝ}
    (hf : IsWassersteinPrimalLPOptimal p q f) : IsWassersteinPrimalLPFeasible f :=
  hf.1

/-- An optimal primal LP potential maximizes `(p - q) ⬝ᵥ f'` over feasible potentials. -/
theorem IsWassersteinPrimalLPOptimal.dotProduct_le [Fintype S] {p q f f' : S → ℝ}
    (hf : IsWassersteinPrimalLPOptimal p q f) (hf' : IsWassersteinPrimalLPFeasible f') :
    (p - q) ⬝ᵥ f' ≤ (p - q) ⬝ᵥ f :=
  hf.2 f' hf'

/-- Every optimal primal LP potential is $1$-Lipschitz. -/
theorem IsWassersteinPrimalLPOptimal.isLipOne [Fintype S] {p q f : S → ℝ}
    (hf : IsWassersteinPrimalLPOptimal p q f) : IsLipOne f :=
  hf.isWassersteinPrimalLPFeasible.isLipOne

end PrimalLPDefs

section DualFlowDefs

/-- Feasibility for the dual flow linear program: `γ r s ≥ 0` everywhere and net outflow at each
state `r` is at least `p r - q r`. -/
def IsWassersteinDualFlowFeasible {S : Type*} [Fintype S] (p q : S → ℝ) (γ : S → S → ℝ) : Prop :=
  (∀ r s, 0 ≤ γ r s) ∧ ∀ r, p r - q r ≤ ∑ s, γ r s - ∑ s, γ s r

/-- Definitional equation for `IsWassersteinDualFlowFeasible`. -/
theorem isWassersteinDualFlowFeasible_def {S : Type*} [Fintype S] (p q : S → ℝ)
    (γ : S → S → ℝ) :
    IsWassersteinDualFlowFeasible p q γ =
      ((∀ r s, 0 ≤ γ r s) ∧ ∀ r, p r - q r ≤ ∑ s, γ r s - ∑ s, γ s r) :=
  rfl

/-- Characterization of `IsWassersteinDualFlowFeasible`. -/
@[simp, grind =]
theorem isWassersteinDualFlowFeasible_iff {S : Type*} [Fintype S] (p q : S → ℝ)
    (γ : S → S → ℝ) :
    IsWassersteinDualFlowFeasible p q γ ↔
      (∀ r s, 0 ≤ γ r s) ∧ ∀ r, p r - q r ≤ ∑ s, γ r s - ∑ s, γ s r :=
  Iff.rfl

/-- Every entry of a dual flow feasible matrix is nonnegative. -/
theorem IsWassersteinDualFlowFeasible.nonneg {S : Type*} [Fintype S] {p q : S → ℝ}
    {γ : S → S → ℝ} (hγ : IsWassersteinDualFlowFeasible p q γ) (r s : S) : 0 ≤ γ r s :=
  hγ.1 r s

/-- Net outflow lower bound `p r - q r ≤ ∑ s, γ r s - ∑ s, γ s r` for a dual feasible flow. -/
theorem IsWassersteinDualFlowFeasible.sub_le_flow {S : Type*} [Fintype S] {p q : S → ℝ}
    {γ : S → S → ℝ} (hγ : IsWassersteinDualFlowFeasible p q γ) (r : S) :
    p r - q r ≤ ∑ s, γ r s - ∑ s, γ s r :=
  hγ.2 r

/-- When `∑ s, p s = ∑ s, q s`, every dual feasible flow `γ` satisfies exact flow conservation
`∑ s, γ r s - ∑ s, γ s r = p r - q r` at every state `r`. -/
theorem sum_flow_eq_sub_of_sum_eq {S : Type*} [Fintype S] {p q : S → ℝ} {γ : S → S → ℝ}
    (hγ : IsWassersteinDualFlowFeasible p q γ) (hmass : ∑ s, p s = ∑ s, q s) (r : S) :
    ∑ s, γ r s - ∑ s, γ s r = p r - q r := by
  have hnn : ∀ i : S, 0 ≤ (∑ s, γ i s - ∑ s, γ s i) - (p i - q i) := fun i ↦
    sub_nonneg.mpr (hγ.sub_le_flow i)
  have hsum : ∑ i : S, ((∑ s, γ i s - ∑ s, γ s i) - (p i - q i)) = 0 := by
    simp only [Finset.sum_sub_distrib, hmass, sub_self, sub_zero]
    rw [Finset.sum_comm]
    exact sub_self _
  have hr := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp hsum r (Finset.mem_univ r)
  exact sub_eq_zero.mp hr

/-- Every discrete coupling `MeasureTheory.IsDiscreteCoupling p q γ` is feasible for the
Wasserstein dual flow linear program. -/
theorem isWassersteinDualFlowFeasible_of_isDiscreteCoupling {S : Type*}
    [Fintype S] {p q : S → ℝ} {γ : S → S → ℝ} (hγ : MeasureTheory.IsDiscreteCoupling p q γ) :
    IsWassersteinDualFlowFeasible p q γ :=
  ⟨hγ.nonneg, fun r ↦ by rw [hγ.sum_snd r, hγ.sum_fst r]⟩

/-- Optimality for the dual flow linear program: `γ` is dual flow feasible and minimizes the
transport cost `∑ r, ∑ s, dist r s * γ r s` over all dual flow feasible matrices. -/
def IsWassersteinDualFlowOptimal {S : Type*} [Fintype S] [PseudoMetricSpace S] (p q : S → ℝ)
    (γ : S → S → ℝ) : Prop :=
  IsWassersteinDualFlowFeasible p q γ ∧
    ∀ γ', IsWassersteinDualFlowFeasible p q γ' →
      ∑ r, ∑ s, dist r s * γ r s ≤ ∑ r, ∑ s, dist r s * γ' r s

/-- Definitional equation for `IsWassersteinDualFlowOptimal`. -/
theorem isWassersteinDualFlowOptimal_def {S : Type*} [Fintype S] [PseudoMetricSpace S]
    (p q : S → ℝ) (γ : S → S → ℝ) :
    IsWassersteinDualFlowOptimal p q γ =
      (IsWassersteinDualFlowFeasible p q γ ∧
        ∀ γ', IsWassersteinDualFlowFeasible p q γ' →
          ∑ r, ∑ s, dist r s * γ r s ≤ ∑ r, ∑ s, dist r s * γ' r s) :=
  rfl

/-- Characterization of `IsWassersteinDualFlowOptimal`. -/
@[simp, grind =]
theorem isWassersteinDualFlowOptimal_iff {S : Type*} [Fintype S] [PseudoMetricSpace S]
    (p q : S → ℝ) (γ : S → S → ℝ) :
    IsWassersteinDualFlowOptimal p q γ ↔
      IsWassersteinDualFlowFeasible p q γ ∧
        ∀ γ', IsWassersteinDualFlowFeasible p q γ' →
          ∑ r, ∑ s, dist r s * γ r s ≤ ∑ r, ∑ s, dist r s * γ' r s :=
  Iff.rfl

/-- An optimal dual flow matrix is dual flow feasible. -/
theorem IsWassersteinDualFlowOptimal.isWassersteinDualFlowFeasible {S : Type*} [Fintype S]
    [PseudoMetricSpace S] {p q : S → ℝ} {γ : S → S → ℝ}
    (hγ : IsWassersteinDualFlowOptimal p q γ) : IsWassersteinDualFlowFeasible p q γ :=
  hγ.1

/-- An optimal dual flow matrix minimizes transport cost over all dual feasible flows. -/
theorem IsWassersteinDualFlowOptimal.cost_le {S : Type*} [Fintype S] [PseudoMetricSpace S]
    {p q : S → ℝ} {γ γ' : S → S → ℝ} (hγ : IsWassersteinDualFlowOptimal p q γ)
    (hγ' : IsWassersteinDualFlowFeasible p q γ') :
    ∑ r, ∑ s, dist r s * γ r s ≤ ∑ r, ∑ s, dist r s * γ' r s :=
  hγ.2 γ' hγ'

/-- A flow matrix `γ` has no simultaneous incoming and outgoing off-diagonal flow if at every
state `r`, either `∑ s ≠ r, γ r s = 0` or `∑ s ≠ r, γ s r = 0`. -/
def HasNoSimulInOutFlow {S : Type*} [Fintype S] [DecidableEq S] (γ : S → S → ℝ) : Prop :=
  ∀ r : S, (∑ s ∈ Finset.univ.erase r, γ r s = 0) ∨ (∑ s ∈ Finset.univ.erase r, γ s r = 0)

/-- Definitional equation for `HasNoSimulInOutFlow`. -/
theorem hasNoSimulInOutFlow_def {S : Type*} [Fintype S] [DecidableEq S] (γ : S → S → ℝ) :
    HasNoSimulInOutFlow γ =
      ∀ r : S, (∑ s ∈ Finset.univ.erase r, γ r s = 0) ∨ (∑ s ∈ Finset.univ.erase r, γ s r = 0) :=
  rfl

/-- Characterization of `HasNoSimulInOutFlow`. -/
@[simp, grind =]
theorem hasNoSimulInOutFlow_iff {S : Type*} [Fintype S] [DecidableEq S] (γ : S → S → ℝ) :
    HasNoSimulInOutFlow γ ↔
      ∀ r : S, (∑ s ∈ Finset.univ.erase r, γ r s = 0) ∨ (∑ s ∈ Finset.univ.erase r, γ s r = 0) :=
  Iff.rfl

/-- At each state `r`, a matrix satisfying `HasNoSimulInOutFlow` has zero total off-diagonal
outflow or zero total off-diagonal inflow. -/
theorem HasNoSimulInOutFlow.out_eq_zero_or_in_eq_zero {S : Type*} [Fintype S] [DecidableEq S]
    {γ : S → S → ℝ} (hγ : HasNoSimulInOutFlow γ) (r : S) :
    (∑ s ∈ Finset.univ.erase r, γ r s = 0) ∨ (∑ s ∈ Finset.univ.erase r, γ s r = 0) :=
  hγ r

end DualFlowDefs

/-! ### 2. Weak duality between potentials and dual flows -/

section WeakDuality

private lemma dotProduct_flow_eq_sum_sub {S : Type*} [Fintype S] (γ : S → S → ℝ) (f : S → ℝ) :
    (∑ r : S, (∑ s : S, γ r s - ∑ s : S, γ s r) * f r) =
      ∑ r : S, ∑ s : S, (f r - f s) * γ r s := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- Weak duality between any primal LP feasible potential `f` and any dual feasible flow `γ`
(without assuming equal total mass of `p` and `q`). -/
theorem dotProduct_sub_le_flow_cost {S : Type*} [Fintype S] [PseudoMetricSpace S]
    {p q f : S → ℝ} {γ : S → S → ℝ} (hf : IsWassersteinPrimalLPFeasible f)
    (hγ : IsWassersteinDualFlowFeasible p q γ) :
    (p - q) ⬝ᵥ f ≤ ∑ r, ∑ s, dist r s * γ r s := by
  calc
    (p - q) ⬝ᵥ f = ∑ r : S, (p r - q r) * f r := rfl
    _ ≤ ∑ r : S, (∑ s : S, γ r s - ∑ s : S, γ s r) * f r :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hγ.sub_le_flow r) (hf.nonneg r)
    _ = ∑ r : S, ∑ s : S, (f r - f s) * γ r s := dotProduct_flow_eq_sum_sub γ f
    _ ≤ ∑ r : S, ∑ s : S, dist r s * γ r s :=
      Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_right (hf.sub_le r s) (hγ.nonneg r s)

/-- Weak duality between any $1$-Lipschitz potential `f` and any dual feasible flow `γ` when
`∑ s, p s = ∑ s, q s`. -/
theorem dotProduct_sub_le_flow_cost_of_sum_eq {S : Type*} [Fintype S] [PseudoMetricSpace S]
    {p q f : S → ℝ} {γ : S → S → ℝ} (hmass : ∑ s, p s = ∑ s, q s) (hf : IsLipOne f)
    (hγ : IsWassersteinDualFlowFeasible p q γ) :
    (p - q) ⬝ᵥ f ≤ ∑ r, ∑ s, dist r s * γ r s := by
  have hsub : ∀ r s : S, f r - f s ≤ dist r s := fun r s ↦ by
    rw [isLipOne_iff] at hf
    exact (le_abs_self _).trans (hf r s)
  calc
    (p - q) ⬝ᵥ f = ∑ r : S, (p r - q r) * f r := rfl
    _ = ∑ r : S, (∑ s : S, γ r s - ∑ s : S, γ s r) * f r :=
      Finset.sum_congr rfl fun r _ ↦ by rw [sum_flow_eq_sub_of_sum_eq hγ hmass r]
    _ = ∑ r : S, ∑ s : S, (f r - f s) * γ r s := dotProduct_flow_eq_sum_sub γ f
    _ ≤ ∑ r : S, ∑ s : S, dist r s * γ r s :=
      Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_right (hsub r s) (hγ.nonneg r s)

/-- Every dual feasible flow `γ` bounds `wassersteinVec p q` from below by its transport cost
`∑ r, ∑ s, dist r s * γ r s`. -/
theorem wassersteinVec_le_flow_cost {S : Type*} [Fintype S] [PseudoMetricSpace S] {p q : S → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, p s = ∑ s, q s) {γ : S → S → ℝ}
    (hγ : IsWassersteinDualFlowFeasible p q γ) :
    wassersteinVec p q ≤ ∑ r, ∑ s, dist r s * γ r s := by
  by_cases hne : Nonempty S
  · obtain ⟨f, hf, hfeq⟩ := exists_isBoundedLipPot_wassersteinVec_eq hp hq hmass
    rw [← hfeq]
    exact dotProduct_sub_le_flow_cost hf.isWassersteinPrimalLPFeasible hγ
  · have hnn : 0 ≤ ∑ r, ∑ s, dist r s * γ r s :=
      Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦
        mul_nonneg dist_nonneg (hγ.nonneg r s)
    have hE : IsEmpty S := not_nonempty_iff.mp hne
    have hpq : p = q := funext fun s ↦ False.elim (hE.false s)
    subst hpq
    rwa [wassersteinVec_self hp]

end WeakDuality

/-! ### 3. Strong LP duality and Wasserstein identification -/

section StrongDualityBridge

private noncomputable def flowIncidenceMatrix (S : Type*) [DecidableEq S] :
    Matrix S (S × S) ℝ :=
  Matrix.of fun r e ↦ (if e.1 = r then (1 : ℝ) else 0) - (if e.2 = r then (1 : ℝ) else 0)

private lemma flowIncidenceMatrix_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    (x : S × S → ℝ) (r : S) :
    (flowIncidenceMatrix S *ᵥ x) r = (∑ s : S, x (r, s)) - (∑ s : S, x (s, r)) := by
  simp only [flowIncidenceMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib, Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_eq_single r]
    · simp
    · intro u _ hur; simp [hur]
    · intro hr; exact False.elim (hr (Finset.mem_univ r))
  · rw [Finset.sum_comm, Finset.sum_eq_single r]
    · simp
    · intro v _ hvr; simp [hvr]
    · intro hr; exact False.elim (hr (Finset.mem_univ r))

private lemma flowIncidenceMatrix_transpose_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    (y : S → ℝ) (e : S × S) :
    ((flowIncidenceMatrix S)ᵀ *ᵥ y) e = y e.1 - y e.2 := by
  simp only [flowIncidenceMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  simp

private lemma isIneqPrimalFeasible_flowIncidenceMatrix_iff {S : Type*} [Fintype S] [DecidableEq S]
    (p q : S → ℝ) (x : S × S → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible (flowIncidenceMatrix S) (p - q) x ↔
      IsWassersteinDualFlowFeasible p q (fun r s ↦ x (r, s)) := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, isWassersteinDualFlowFeasible_iff, and_comm]
  refine and_congr Prod.forall (forall_congr' fun r ↦ ?_)
  rw [flowIncidenceMatrix_mulVec, Pi.sub_apply]

private lemma isIneqDualFeasible_flowIncidenceMatrix_iff {S : Type*} [Fintype S]
    [PseudoMetricSpace S] [DecidableEq S] (y : S → ℝ) :
    LinearProgramming.IsIneqDualFeasible (flowIncidenceMatrix S)
        (fun e : S × S ↦ dist e.1 e.2) y ↔
      IsWassersteinPrimalLPFeasible y := by
  rw [LinearProgramming.isIneqDualFeasible_iff, isWassersteinPrimalLPFeasible_iff, and_comm]
  refine and_congr Iff.rfl (Prod.forall.trans (forall₂_congr fun r s ↦ ?_))
  rw [flowIncidenceMatrix_transpose_mulVec]

private lemma isIneqPrimalOptimal_flowIncidenceMatrix_iff {S : Type*} [Fintype S]
    [PseudoMetricSpace S] [DecidableEq S] (p q : S → ℝ) (x : S × S → ℝ) :
    LinearProgramming.IsIneqPrimalOptimal (flowIncidenceMatrix S) (p - q)
        (fun e : S × S ↦ dist e.1 e.2) x ↔
      IsWassersteinDualFlowOptimal p q (fun r s ↦ x (r, s)) := by
  rw [LinearProgramming.isIneqPrimalOptimal_iff, isWassersteinDualFlowOptimal_iff,
    isIneqPrimalFeasible_flowIncidenceMatrix_iff]
  refine and_congr Iff.rfl ⟨fun h γ' hγ' ↦ ?_, fun h x' hx' ↦ ?_⟩
  · have hle := h (fun e ↦ γ' e.1 e.2)
      ((isIneqPrimalFeasible_flowIncidenceMatrix_iff p q (fun e ↦ γ' e.1 e.2)).mpr hγ')
    simpa [dotProduct, Fintype.sum_prod_type] using hle
  · have hle := h (fun r s ↦ x' (r, s))
      ((isIneqPrimalFeasible_flowIncidenceMatrix_iff p q x').mp hx')
    simpa [dotProduct, Fintype.sum_prod_type] using hle

private lemma isIneqDualOptimal_flowIncidenceMatrix_iff {S : Type*} [Fintype S]
    [PseudoMetricSpace S] [DecidableEq S] (p q y : S → ℝ) :
    LinearProgramming.IsIneqDualOptimal (flowIncidenceMatrix S) (p - q)
        (fun e : S × S ↦ dist e.1 e.2) y ↔
      IsWassersteinPrimalLPOptimal p q y := by
  rw [LinearProgramming.isIneqDualOptimal_iff, isWassersteinPrimalLPOptimal_iff,
    isIneqDualFeasible_flowIncidenceMatrix_iff]
  exact and_congr Iff.rfl
    (forall_congr' fun f' ↦ imp_congr_left (isIneqDualFeasible_flowIncidenceMatrix_iff f'))

/-- Strong linear programming duality for the finite-state Wasserstein potential LP and dual flow
LP via `LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible`, together
with identification of the common optimal value with `wassersteinVec p q`. -/
theorem wasserstein_lp_strong_duality {S : Type*} [Fintype S] [PseudoMetricSpace S]
    {p q : S → ℝ} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, p s = ∑ s, q s) :
    ∃ (f : S → ℝ) (γ : S → S → ℝ),
      IsWassersteinPrimalLPOptimal p q f ∧
      IsWassersteinDualFlowOptimal p q γ ∧
      (p - q) ⬝ᵥ f = ∑ r, ∑ s, dist r s * γ r s ∧
      (p - q) ⬝ᵥ f = wassersteinVec p q := by
  classical
  obtain ⟨γ₀, hγ₀, -⟩ := exists_isDiscreteCoupling_wassersteinVec_eq hp hq hmass
  have hP : ∃ x : S × S → ℝ,
      LinearProgramming.IsIneqPrimalFeasible (flowIncidenceMatrix S) (p - q) x :=
    ⟨fun e ↦ γ₀ e.1 e.2,
      (isIneqPrimalFeasible_flowIncidenceMatrix_iff p q (fun e ↦ γ₀ e.1 e.2)).mpr
        (isWassersteinDualFlowFeasible_of_isDiscreteCoupling hγ₀)⟩
  have hD : ∃ y : S → ℝ,
      LinearProgramming.IsIneqDualFeasible (flowIncidenceMatrix S)
        (fun e : S × S ↦ dist e.1 e.2) y :=
    ⟨0, (isIneqDualFeasible_flowIncidenceMatrix_iff (0 : S → ℝ)).mpr
      ⟨fun _ ↦ le_rfl, fun r s ↦ by simp [dist_nonneg]⟩⟩
  obtain ⟨x, f, hxOpt, hfOpt, hgap⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  have hf_opt : IsWassersteinPrimalLPOptimal p q f :=
    (isIneqDualOptimal_flowIncidenceMatrix_iff p q f).mp hfOpt
  have hγ_opt : IsWassersteinDualFlowOptimal p q (fun r s ↦ x (r, s)) :=
    (isIneqPrimalOptimal_flowIncidenceMatrix_iff p q x).mp hxOpt
  have hEq : (p - q) ⬝ᵥ f = ∑ r, ∑ s, dist r s * x (r, s) := by
    simpa [dotProduct, Fintype.sum_prod_type] using hgap.symm
  have hW : (p - q) ⬝ᵥ f = wassersteinVec p q := by
    refine le_antisymm (dotProduct_sub_le_wassersteinVec hp hq hmass hf_opt.isLipOne) ?_
    by_cases hne : Nonempty S
    · obtain ⟨f₀, hf₀, hf₀eq⟩ := exists_isBoundedLipPot_wassersteinVec_eq hp hq hmass
      rw [← hf₀eq]
      exact hf_opt.dotProduct_le hf₀.isWassersteinPrimalLPFeasible
    · have hE : IsEmpty S := not_nonempty_iff.mp hne
      have hpq : p = q := funext fun s ↦ False.elim (hE.false s)
      subst hpq
      simp [wassersteinVec_self hp]
  exact ⟨f, fun r s ↦ x (r, s), hf_opt, hγ_opt, hEq, hW⟩

/-- Every optimal solution `f` of the primal potential LP attains `wassersteinVec p q`. -/
theorem isWassersteinPrimalLPOptimal_dotProduct_eq {S : Type*} [Fintype S] [PseudoMetricSpace S]
    {p q f : S → ℝ} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, p s = ∑ s, q s)
    (hf : IsWassersteinPrimalLPOptimal p q f) :
    (p - q) ⬝ᵥ f = wassersteinVec p q := by
  obtain ⟨f₀, _, hf₀_opt, _, _, hf₀W⟩ := wasserstein_lp_strong_duality hp hq hmass
  exact le_antisymm (hf₀W ▸ hf₀_opt.dotProduct_le hf.isWassersteinPrimalLPFeasible)
    (hf₀W ▸ hf.dotProduct_le hf₀_opt.isWassersteinPrimalLPFeasible)

/-- Every optimal solution `γ` of the dual flow LP attains `wassersteinVec p q`. -/
theorem isWassersteinDualFlowOptimal_cost_eq {S : Type*} [Fintype S] [PseudoMetricSpace S]
    {p q : S → ℝ} {γ : S → S → ℝ} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (hmass : ∑ s, p s = ∑ s, q s) (hγ : IsWassersteinDualFlowOptimal p q γ) :
    ∑ r, ∑ s, dist r s * γ r s = wassersteinVec p q := by
  obtain ⟨γ₀, hγ₀, hγ₀eq⟩ := exists_isDiscreteCoupling_wassersteinVec_eq hp hq hmass
  exact le_antisymm
    ((hγ.cost_le (isWassersteinDualFlowFeasible_of_isDiscreteCoupling hγ₀)).trans_eq hγ₀eq)
    (wassersteinVec_le_flow_cost hp hq hmass hγ.isWassersteinDualFlowFeasible)

end StrongDualityBridge

/-! ### 4. Complementary slackness -/

section ComplementarySlackness

private lemma eq_dist_of_slack_sum_nonpos {S : Type*} [Fintype S] [PseudoMetricSpace S]
    {f : S → ℝ} {γ : S → S → ℝ} (hγ0 : ∀ r s, 0 ≤ γ r s) (hdiff : ∀ r s, f r - f s ≤ dist r s)
    (hle : ∑ r, ∑ s, (dist r s - (f r - f s)) * γ r s ≤ 0) {r s : S} (hpos : 0 < γ r s) :
    f r - f s = dist r s := by
  have hterm : ∀ u v, 0 ≤ (dist u v - (f u - f v)) * γ u v := fun u v ↦
    mul_nonneg (sub_nonneg.mpr (hdiff u v)) (hγ0 u v)
  have hzero : ∑ u, ∑ v, (dist u v - (f u - f v)) * γ u v = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hterm u v)
  have hr := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
    Finset.sum_nonneg fun v _ ↦ hterm u v).mp hzero r (Finset.mem_univ r)
  have hrs := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hterm r v).mp hr s (Finset.mem_univ s)
  have hfac := (mul_eq_zero.mp hrs).resolve_right hpos.ne'
  linarith

/-- Complementary slackness for an arbitrary feasible primal potential `f` and feasible dual flow
`γ` achieving zero duality gap `(p - q) ⬝ᵥ f = ∑ r, ∑ s, dist r s * γ r s`. -/
theorem wasserstein_lp_complementary_slackness {S : Type*} [Fintype S] [PseudoMetricSpace S]
    {p q f : S → ℝ} {γ : S → S → ℝ} (hγ : IsWassersteinDualFlowFeasible p q γ)
    (hf : IsWassersteinPrimalLPFeasible f) (hEq : (p - q) ⬝ᵥ f = ∑ r, ∑ s, dist r s * γ r s)
    {r s : S} (hpos : 0 < γ r s) : f r - f s = dist r s := by
  have hle : ∑ u, ∑ v, (dist u v - (f u - f v)) * γ u v ≤ 0 := by
    have h1 : (p - q) ⬝ᵥ f ≤ ∑ u, ∑ v, (f u - f v) * γ u v := by
      calc
        (p - q) ⬝ᵥ f = ∑ u, (p u - q u) * f u := rfl
        _ ≤ ∑ u, (∑ v, γ u v - ∑ v, γ v u) * f u :=
          Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right (hγ.sub_le_flow u) (hf.nonneg u)
        _ = ∑ u, ∑ v, (f u - f v) * γ u v := dotProduct_flow_eq_sum_sub γ f
    have hsplit : ∑ u, ∑ v, (dist u v - (f u - f v)) * γ u v =
        (∑ u, ∑ v, dist u v * γ u v) - ∑ u, ∑ v, (f u - f v) * γ u v := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  exact eq_dist_of_slack_sum_nonpos hγ.nonneg hf.sub_le hle hpos

/-- Complementary slackness for a $1$-Lipschitz potential `f` and an equal-mass dual feasible
flow `γ` achieving zero duality gap `(p - q) ⬝ᵥ f = ∑ r, ∑ s, dist r s * γ r s`. -/
theorem wasserstein_flow_complementary_slackness {S : Type*} [Fintype S] [PseudoMetricSpace S]
    {p q f : S → ℝ} {γ : S → S → ℝ} (hmass : ∑ s, p s = ∑ s, q s)
    (hγ : IsWassersteinDualFlowFeasible p q γ) (hf : IsLipOne f)
    (hEq : (p - q) ⬝ᵥ f = ∑ r, ∑ s, dist r s * γ r s) {r s : S} (hpos : 0 < γ r s) :
    f r - f s = dist r s := by
  have hdiff : ∀ u v : S, f u - f v ≤ dist u v := fun u v ↦ by
    rw [isLipOne_iff] at hf
    exact (le_abs_self _).trans (hf u v)
  have hle : ∑ u, ∑ v, (dist u v - (f u - f v)) * γ u v ≤ 0 := by
    have h1 : (p - q) ⬝ᵥ f = ∑ u, ∑ v, (f u - f v) * γ u v := by
      calc
        (p - q) ⬝ᵥ f = ∑ u, (p u - q u) * f u := rfl
        _ = ∑ u, (∑ v, γ u v - ∑ v, γ v u) * f u :=
          Finset.sum_congr rfl fun u _ ↦ by rw [sum_flow_eq_sub_of_sum_eq hγ hmass u]
        _ = ∑ u, ∑ v, (f u - f v) * γ u v := dotProduct_flow_eq_sum_sub γ f
    have hsplit : ∑ u, ∑ v, (dist u v - (f u - f v)) * γ u v =
        (∑ u, ∑ v, dist u v * γ u v) - ∑ u, ∑ v, (f u - f v) * γ u v := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  exact eq_dist_of_slack_sum_nonpos hγ.nonneg hdiff hle hpos

/-- Complementary slackness for any optimal discrete coupling `γ` and any optimal $1$-Lipschitz
potential `f` attaining `wassersteinVec p q`. -/
theorem wasserstein_complementary_slackness {S : Type*} [Fintype S] [PseudoMetricSpace S]
    {p q f : S → ℝ} {γ : S → S → ℝ} (hγ : MeasureTheory.IsDiscreteCoupling p q γ)
    (hf : IsLipOne f) (hγeq : ∑ r, ∑ s, dist r s * γ r s = wassersteinVec p q)
    (hfeq : (p - q) ⬝ᵥ f = wassersteinVec p q) {r s : S} (hpos : 0 < γ r s) :
    f r - f s = dist r s := by
  have hmass : ∑ s, p s = ∑ s, q s :=
    hγ.sum_sum_eq_sum_left.symm.trans hγ.sum_sum_eq_sum_right
  exact wasserstein_flow_complementary_slackness hmass
    (isWassersteinDualFlowFeasible_of_isDiscreteCoupling hγ) hf
    (hfeq.trans hγeq.symm) hpos

end ComplementarySlackness

/-! ### 5. Optimal potential and coupling equivalence (`prop:wasserstein_equiv`) -/

section OptimalPairEquiv

private def isOptimalZeroDiagFlow {S : Type*} [Fintype S] [PseudoMetricSpace S] (p q : S → ℝ)
    (γ : S → S → ℝ) : Prop :=
  IsWassersteinDualFlowFeasible p q γ ∧ (∀ r, γ r r = 0) ∧
    ∑ r, ∑ s, dist r s * γ r s ≤ wassersteinVec p q

private lemma exists_isOptimalZeroDiagFlow {S : Type*} [Fintype S] [PseudoMetricSpace S]
    {p q : S → ℝ} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (hmass : ∑ s, p s = ∑ s, q s) : ∃ γ : S → S → ℝ, isOptimalZeroDiagFlow p q γ := by
  classical
  obtain ⟨γ₀, hγ₀, hγ₀eq⟩ := exists_isDiscreteCoupling_wassersteinVec_eq hp hq hmass
  let γ : S → S → ℝ := fun r s ↦ if r = s then 0 else γ₀ r s
  refine ⟨γ, ⟨fun r s ↦ ?_, fun r ↦ ?_⟩, fun r ↦ ite_eq_left rfl, ?_⟩
  · dsimp only [γ]
    split_ifs
    · exact le_rfl
    · exact hγ₀.nonneg r s
  · have hout : ∑ s : S, γ r s = (∑ s : S, γ₀ r s) - γ₀ r r := by
      rw [← Finset.add_sum_erase Finset.univ (fun s ↦ γ r s) (Finset.mem_univ r),
        ← Finset.add_sum_erase Finset.univ (fun s ↦ γ₀ r s) (Finset.mem_univ r)]
      have hdiag : γ r r = 0 := ite_eq_left rfl
      have hoff : ∑ s ∈ Finset.univ.erase r, γ r s = ∑ s ∈ Finset.univ.erase r, γ₀ r s :=
        Finset.sum_congr rfl fun s hs ↦ ite_eq_right (Finset.ne_of_mem_erase hs).symm
      rw [hdiag, hoff]
      ring
    have hin : ∑ s : S, γ s r = (∑ s : S, γ₀ s r) - γ₀ r r := by
      rw [← Finset.add_sum_erase Finset.univ (fun s ↦ γ s r) (Finset.mem_univ r),
        ← Finset.add_sum_erase Finset.univ (fun s ↦ γ₀ s r) (Finset.mem_univ r)]
      have hdiag : γ r r = 0 := ite_eq_left rfl
      have hoff : ∑ s ∈ Finset.univ.erase r, γ s r = ∑ s ∈ Finset.univ.erase r, γ₀ s r :=
        Finset.sum_congr rfl fun s hs ↦ ite_eq_right (Finset.ne_of_mem_erase hs)
      rw [hdiag, hoff]
      ring
    rw [hout, hin, hγ₀.sum_snd r, hγ₀.sum_fst r]
    exact le_of_eq (by ring)
  · have hcost : ∑ r, ∑ s, dist r s * γ r s = ∑ r, ∑ s, dist r s * γ₀ r s := by
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hrs : r = s
      · subst hrs; simp [dist_self]
      · simp [γ, hrs]
    rw [hcost, hγ₀eq]

private lemma isCompact_setOf_isOptimalZeroDiagFlow {S : Type*} [Fintype S] [MetricSpace S]
    (p q : S → ℝ) : IsCompact {γ : S → S → ℝ | isOptimalZeroDiagFlow p q γ} := by
  classical
  have hnonneg : IsClosed {γ : S → S → ℝ | ∀ r s, 0 ≤ γ r s} := by
    rw [show {γ : S → S → ℝ | ∀ r s, 0 ≤ γ r s} = ⋂ r, ⋂ s, {γ | 0 ≤ γ r s} by ext; simp]
    exact isClosed_iInter fun r ↦ isClosed_iInter fun s ↦
      isClosed_le continuous_const ((continuous_apply s).comp (continuous_apply r))
  have hflow : IsClosed {γ : S → S → ℝ | ∀ r, p r - q r ≤ ∑ s, γ r s - ∑ s, γ s r} := by
    rw [show {γ : S → S → ℝ | ∀ r, p r - q r ≤ ∑ s, γ r s - ∑ s, γ s r} =
        ⋂ r, {γ | p r - q r ≤ ∑ s, γ r s - ∑ s, γ s r} by ext; simp]
    refine isClosed_iInter fun r ↦ isClosed_le continuous_const ?_
    exact (continuous_finsetSum Finset.univ fun s _ ↦
        (continuous_apply s).comp (continuous_apply r)).sub
      (continuous_finsetSum Finset.univ fun s _ ↦
        (continuous_apply r).comp (continuous_apply s))
  have hdiag : IsClosed {γ : S → S → ℝ | ∀ r, γ r r = 0} := by
    rw [show {γ : S → S → ℝ | ∀ r, γ r r = 0} = ⋂ r, {γ | γ r r = 0} by ext; simp]
    exact isClosed_iInter fun r ↦
      isClosed_eq ((continuous_apply r).comp (continuous_apply r)) continuous_const
  have hcost : IsClosed {γ : S → S → ℝ | ∑ r, ∑ s, dist r s * γ r s ≤ wassersteinVec p q} :=
    isClosed_le (continuous_finsetSum Finset.univ fun r _ ↦ continuous_finsetSum Finset.univ
      fun s _ ↦ continuous_const.mul ((continuous_apply s).comp (continuous_apply r)))
      continuous_const
  have hclosed : IsClosed {γ : S → S → ℝ | isOptimalZeroDiagFlow p q γ} := by
    rw [show {γ : S → S → ℝ | isOptimalZeroDiagFlow p q γ} =
        {γ | ∀ r s, 0 ≤ γ r s} ∩
          ({γ | ∀ r, p r - q r ≤ ∑ s, γ r s - ∑ s, γ s r} ∩
            ({γ | ∀ r, γ r r = 0} ∩
              {γ | ∑ r, ∑ s, dist r s * γ r s ≤ wassersteinVec p q})) by
      ext γ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, isOptimalZeroDiagFlow,
        isWassersteinDualFlowFeasible_iff, and_assoc]]
    exact hnonneg.inter (hflow.inter (hdiag.inter hcost))
  by_cases hnt : Nontrivial S
  · obtain ⟨r₀, s₀, hrs₀⟩ := exists_pair_ne S
    let offDiag : Finset (S × S) := Finset.univ.filter fun z : S × S ↦ z.1 ≠ z.2
    have hoff : offDiag.Nonempty := ⟨(r₀, s₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs₀⟩⟩
    let dmin : ℝ := offDiag.inf' hoff fun z ↦ dist z.1 z.2
    have hdmin : 0 < dmin := by
      obtain ⟨z, hz, hzEq⟩ := Finset.exists_mem_eq_inf' hoff fun z : S × S ↦ dist z.1 z.2
      change dmin = dist z.1 z.2 at hzEq
      rw [hzEq]
      exact dist_pos.mpr (Finset.mem_filter.mp hz).2
    have hbox : IsCompact (Set.univ.pi fun _ : S ↦ Set.univ.pi fun _ : S ↦
        Set.Icc (0 : ℝ) (wassersteinVec p q / dmin)) :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine hbox.of_isClosed_subset hclosed fun γ hγ r _ s _ ↦ ⟨hγ.1.nonneg r s, ?_⟩
    by_cases hrs : r = s
    · rw [hrs, hγ.2.1 s]
      exact div_nonneg (wassersteinVec_nonneg p q) hdmin.le
    · have hle_dist : dmin ≤ dist r s :=
        Finset.inf'_le (fun z : S × S ↦ dist z.1 z.2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (r, s), hrs⟩)
      have hterm : dmin * γ r s ≤ dist r s * γ r s :=
        mul_le_mul_of_nonneg_right hle_dist (hγ.1.nonneg r s)
      have hrow : dist r s * γ r s ≤ ∑ v, dist r v * γ r v :=
        Finset.single_le_sum (f := fun v ↦ dist r v * γ r v)
          (fun v _ ↦ mul_nonneg dist_nonneg (hγ.1.nonneg r v)) (Finset.mem_univ s)
      have htot : ∑ v, dist r v * γ r v ≤ ∑ u, ∑ v, dist u v * γ u v :=
        Finset.single_le_sum (f := fun u ↦ ∑ v, dist u v * γ u v)
          (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg dist_nonneg (hγ.1.nonneg u v))
          (Finset.mem_univ r)
      exact (le_div_iff₀' hdmin).mpr (hterm.trans (hrow.trans (htot.trans hγ.2.2)))
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hbox : IsCompact (Set.univ.pi fun _ : S ↦ Set.univ.pi fun _ : S ↦ Set.Icc (0 : ℝ) 0) :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine hbox.of_isClosed_subset hclosed fun γ hγ r _ s _ ↦ ?_
    rw [Subsingleton.elim s r, hγ.2.1 r]
    exact ⟨le_rfl, le_rfl⟩

private lemma exists_pos_mem_erase_of_sum_pos {S : Type*} [Fintype S] [DecidableEq S]
    {f : S → ℝ} (hf : ∀ s, 0 ≤ f s) {r : S} (hpos : 0 < ∑ s ∈ Finset.univ.erase r, f s) :
    ∃ s : S, s ≠ r ∧ 0 < f s := by
  by_contra hnone
  push Not at hnone
  have hzero : ∑ s ∈ Finset.univ.erase r, f s = 0 := Finset.sum_eq_zero fun s hs ↦
    le_antisymm (hnone s (Finset.ne_of_mem_erase hs)) (hf s)
  linarith

private lemma sum_erase_ite_pair_eq {S : Type*} [Fintype S] [DecidableEq S] {x y : S}
    (hxy : x ≠ y) (c : ℝ) :
    ∑ a : S, ∑ b ∈ Finset.univ.erase a, (if a = x ∧ b = y then c else 0) = c := by
  have hrow : ∀ a : S,
      ∑ b ∈ Finset.univ.erase a, (if a = x ∧ b = y then c else 0) = if a = x then c else 0 := by
    intro a
    by_cases hax : a = x
    · subst hax
      rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hby; simp [hby]
      · intro hy; exact False.elim (hy (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩))
    · simp [hax]
  simp_rw [hrow]
  simp

private lemma sum_univ_ite_pair_row {S : Type*} [Fintype S] [DecidableEq S] (x y a : S) (c : ℝ) :
    ∑ b : S, (if a = x ∧ b = y then c else 0) = if a = x then c else 0 := by
  by_cases hax : a = x
  · subst hax; simp
  · simp [hax]

private lemma sum_univ_ite_pair_col {S : Type*} [Fintype S] [DecidableEq S] (x y a : S) (c : ℝ) :
    ∑ b : S, (if b = x ∧ a = y then c else 0) = if a = y then c else 0 := by
  by_cases hay : a = y
  · subst hay; simp
  · simp [hay]

private lemma reroute_of_simul_flow {S : Type*} [Fintype S] [MetricSpace S] [DecidableEq S]
    {p q : S → ℝ} {γ : S → S → ℝ} (hγ : isOptimalZeroDiagFlow p q γ) {r : S}
    (hout : 0 < ∑ u ∈ Finset.univ.erase r, γ r u)
    (hin : 0 < ∑ s ∈ Finset.univ.erase r, γ s r) :
    ∃ γ' : S → S → ℝ, isOptimalZeroDiagFlow p q γ' ∧
      ∑ a : S, ∑ b ∈ Finset.univ.erase a, γ' a b <
        ∑ a : S, ∑ b ∈ Finset.univ.erase a, γ a b := by
  obtain ⟨u, hur, hru⟩ := exists_pos_mem_erase_of_sum_pos (hγ.1.nonneg r) hout
  obtain ⟨s, hsr, hsr_pos⟩ := exists_pos_mem_erase_of_sum_pos (fun t ↦ hγ.1.nonneg t r) hin
  let ε : ℝ := min (γ r u) (γ s r)
  have hε : 0 < ε := lt_min hru hsr_pos
  have hε_ru : ε ≤ γ r u := min_le_left _ _
  have hε_sr : ε ≤ γ s r := min_le_right _ _
  by_cases hsu : s = u
  · subst hsu
    let γ' : S → S → ℝ := fun a b ↦
      γ a b - (if a = r ∧ b = s then ε else 0) - (if a = s ∧ b = r then ε else 0)
    refine ⟨γ', ⟨⟨fun a b ↦ ?_, fun a ↦ ?_⟩, fun a ↦ ?_, ?_⟩, ?_⟩
    · dsimp only [γ']
      by_cases h1 : a = r ∧ b = s
      · have h2 : ¬(a = s ∧ b = r) := fun h ↦ hsr (h.1.symm.trans h1.1)
        rw [ite_eq_left h1, ite_eq_right h2, h1.1, h1.2]
        linarith
      · by_cases h2 : a = s ∧ b = r
        · rw [ite_eq_right h1, ite_eq_left h2, h2.1, h2.2]
          linarith
        · rw [ite_eq_right h1, ite_eq_right h2]
          linarith [hγ.1.nonneg a b]
    · have h1 : ∑ b : S, γ' a b =
          (∑ b : S, γ a b) - (if a = r then ε else 0) - (if a = s then ε else 0) := by
        simp only [γ', Finset.sum_sub_distrib, sum_univ_ite_pair_row]
      have h2 : ∑ b : S, γ' b a =
          (∑ b : S, γ b a) - (if a = s then ε else 0) - (if a = r then ε else 0) := by
        simp only [γ', Finset.sum_sub_distrib, sum_univ_ite_pair_col]
      rw [h1, h2]
      linarith [hγ.1.sub_le_flow a]
    · dsimp only [γ']
      by_cases har : a = r
      · subst har; simp [hsr.symm, hγ.2.1 a]
      · simp [har, hγ.2.1 a]
    · have hcost : ∑ a, ∑ b, dist a b * γ' a b =
          (∑ a, ∑ b, dist a b * γ a b) - ε * dist r s - ε * dist s r := by
        simp only [γ', mul_sub, Finset.sum_sub_distrib]
        congr 1
        · congr 1
          rw [Finset.sum_eq_single r (fun a _ har ↦ Finset.sum_eq_zero fun b _ ↦ by simp [har])
            (by simp), Finset.sum_eq_single s (fun b _ hbs ↦ by simp [hbs]) (by simp)]
          simp [mul_comm]
        · rw [Finset.sum_eq_single s (fun a _ has ↦ Finset.sum_eq_zero fun b _ ↦ by simp [has])
            (by simp), Finset.sum_eq_single r (fun b _ hbr ↦ by simp [hbr]) (by simp)]
          simp [mul_comm]
      rw [hcost]
      have hnn : 0 ≤ ε * dist r s := mul_nonneg hε.le dist_nonneg
      have hnn' : 0 ≤ ε * dist s r := mul_nonneg hε.le dist_nonneg
      linarith [hγ.2.2]
    · have hoff : ∑ a : S, ∑ b ∈ Finset.univ.erase a, γ' a b =
          (∑ a : S, ∑ b ∈ Finset.univ.erase a, γ a b) - ε - ε := by
        simp only [γ', Finset.sum_sub_distrib, sum_erase_ite_pair_eq hsr.symm ε,
          sum_erase_ite_pair_eq hsr ε]
      linarith
  · let γ' : S → S → ℝ := fun a b ↦
      γ a b - (if a = r ∧ b = u then ε else 0) - (if a = s ∧ b = r then ε else 0) +
        (if a = s ∧ b = u then ε else 0)
    refine ⟨γ', ⟨⟨fun a b ↦ ?_, fun a ↦ ?_⟩, fun a ↦ ?_, ?_⟩, ?_⟩
    · dsimp only [γ']
      by_cases h1 : a = r ∧ b = u
      · have h2 : ¬(a = s ∧ b = r) := fun h ↦ hsr (h.1.symm.trans h1.1)
        have h3 : ¬(a = s ∧ b = u) := fun h ↦ hsr (h.1.symm.trans h1.1)
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, h1.1, h1.2]
        linarith
      · by_cases h2 : a = s ∧ b = r
        · have h3 : ¬(a = s ∧ b = u) := fun h ↦ hur (h.2.symm.trans h2.2)
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, h2.1, h2.2]
          linarith
        · by_cases h3 : a = s ∧ b = u
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
            linarith [hγ.1.nonneg a b]
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
            linarith [hγ.1.nonneg a b]
    · have h1 : ∑ b : S, γ' a b = (∑ b : S, γ a b) - (if a = r then ε else 0) := by
        simp only [γ', Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_univ_ite_pair_row]
        ring
      have h2 : ∑ b : S, γ' b a = (∑ b : S, γ b a) - (if a = r then ε else 0) := by
        simp only [γ', Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_univ_ite_pair_col]
        ring
      rw [h1, h2]
      linarith [hγ.1.sub_le_flow a]
    · dsimp only [γ']
      by_cases has : a = s
      · subst has; simp [hsr, hsu, hγ.2.1 a]
      · by_cases har : a = r
        · subst har; simp [hur.symm, hsr.symm, hγ.2.1 a]
        · simp [has, har, hγ.2.1 a]
    · have hcost : ∑ a, ∑ b, dist a b * γ' a b =
          (∑ a, ∑ b, dist a b * γ a b) + ε * (dist s u - dist s r - dist r u) := by
        simp only [γ', mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have h1 : ∑ a, ∑ b, dist a b * (if a = r ∧ b = u then ε else 0) = ε * dist r u := by
          rw [Finset.sum_eq_single r (fun a _ har ↦ Finset.sum_eq_zero fun b _ ↦ by simp [har])
            (by simp), Finset.sum_eq_single u (fun b _ hbu ↦ by simp [hbu]) (by simp)]
          simp [mul_comm]
        have h2 : ∑ a, ∑ b, dist a b * (if a = s ∧ b = r then ε else 0) = ε * dist s r := by
          rw [Finset.sum_eq_single s (fun a _ has ↦ Finset.sum_eq_zero fun b _ ↦ by simp [has])
            (by simp), Finset.sum_eq_single r (fun b _ hbr ↦ by simp [hbr]) (by simp)]
          simp [mul_comm]
        have h3 : ∑ a, ∑ b, dist a b * (if a = s ∧ b = u then ε else 0) = ε * dist s u := by
          rw [Finset.sum_eq_single s (fun a _ has ↦ Finset.sum_eq_zero fun b _ ↦ by simp [has])
            (by simp), Finset.sum_eq_single u (fun b _ hbu ↦ by simp [hbu]) (by simp)]
          simp [mul_comm]
        rw [h1, h2, h3]
        ring
      rw [hcost]
      have htri : dist s u - dist s r - dist r u ≤ 0 := by linarith [dist_triangle s r u]
      have hmul : ε * (dist s u - dist s r - dist r u) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hε.le htri
      linarith [hγ.2.2]
    · have hoff : ∑ a : S, ∑ b ∈ Finset.univ.erase a, γ' a b =
          (∑ a : S, ∑ b ∈ Finset.univ.erase a, γ a b) - ε := by
        simp only [γ', Finset.sum_add_distrib, Finset.sum_sub_distrib,
          sum_erase_ite_pair_eq hur.symm ε, sum_erase_ite_pair_eq hsr ε,
          sum_erase_ite_pair_eq hsu ε]
        ring
      linarith

private lemma exists_isOptimalZeroDiagFlow_hasNoSimulInOutFlow {S : Type*} [Fintype S]
    [MetricSpace S] [DecidableEq S] {p q : S → ℝ} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (hmass : ∑ s, p s = ∑ s, q s) :
    ∃ γ : S → S → ℝ, isOptimalZeroDiagFlow p q γ ∧ HasNoSimulInOutFlow γ := by
  have hcont : Continuous (fun γ : S → S → ℝ ↦ ∑ a : S, ∑ b ∈ Finset.univ.erase a, γ a b) :=
    continuous_finsetSum Finset.univ fun a _ ↦
      continuous_finsetSum (Finset.univ.erase a) fun b _ ↦
        (continuous_apply b).comp (continuous_apply a)
  obtain ⟨γ, hγ, hmin⟩ := (isCompact_setOf_isOptimalZeroDiagFlow p q).exists_isMinOn
    (exists_isOptimalZeroDiagFlow hp hq hmass) hcont.continuousOn
  refine ⟨γ, hγ, ?_⟩
  by_contra hnot
  rw [hasNoSimulInOutFlow_iff] at hnot
  push Not at hnot
  obtain ⟨r, hout0, hin0⟩ := hnot
  have hout : 0 < ∑ u ∈ Finset.univ.erase r, γ r u :=
    lt_of_le_of_ne (Finset.sum_nonneg fun u _ ↦ hγ.1.nonneg r u) (Ne.symm hout0)
  have hin : 0 < ∑ s ∈ Finset.univ.erase r, γ s r :=
    lt_of_le_of_ne (Finset.sum_nonneg fun s _ ↦ hγ.1.nonneg s r) (Ne.symm hin0)
  obtain ⟨γ', hγ', hlt⟩ := reroute_of_simul_flow hγ hout hin
  exact not_lt_of_ge (isMinOn_iff.mp hmin γ' hγ') hlt

private lemma isDiscreteCoupling_addDiag_of_hasNoSimulInOutFlow {S : Type*} [Fintype S]
    [PseudoMetricSpace S] [DecidableEq S] {p q : S → ℝ} {γ : S → S → ℝ} (hp : ∀ s, 0 ≤ p s)
    (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, p s = ∑ s, q s) (hγ : isOptimalZeroDiagFlow p q γ)
    (hno : HasNoSimulInOutFlow γ) :
    let γStar : S → S → ℝ :=
      fun r s ↦ if r = s then p r - ∑ t ∈ Finset.univ.erase r, γ r t else γ r s
    MeasureTheory.IsDiscreteCoupling p q γStar ∧ HasNoSimulInOutFlow γStar ∧
      ∑ r, ∑ s, dist r s * γStar r s = wassersteinVec p q := by
  intro γStar
  have hcons : ∀ r : S,
      (∑ t ∈ Finset.univ.erase r, γ r t) - (∑ t ∈ Finset.univ.erase r, γ t r) = p r - q r := by
    intro r
    have heq := sum_flow_eq_sub_of_sum_eq hγ.1 hmass r
    rw [← Finset.add_sum_erase Finset.univ (fun t ↦ γ r t) (Finset.mem_univ r),
      ← Finset.add_sum_erase Finset.univ (fun t ↦ γ t r) (Finset.mem_univ r)] at heq
    linarith
  have hle_p : ∀ r : S, ∑ t ∈ Finset.univ.erase r, γ r t ≤ p r := by
    intro r
    rcases hno.out_eq_zero_or_in_eq_zero r with hz | hz
    · rw [hz]; exact hp r
    · linarith [hcons r, hq r]
  have hcpl : MeasureTheory.IsDiscreteCoupling p q γStar := by
    refine ⟨fun r s ↦ ?_, fun r ↦ ?_, fun s ↦ ?_⟩
    · dsimp only [γStar]
      split_ifs with hrs
      · exact sub_nonneg.mpr (hle_p r)
      · exact hγ.1.nonneg r s
    · rw [← Finset.add_sum_erase Finset.univ (fun s ↦ γStar r s) (Finset.mem_univ r)]
      have hdiag : γStar r r = p r - ∑ t ∈ Finset.univ.erase r, γ r t := ite_eq_left rfl
      have hoff : ∑ s ∈ Finset.univ.erase r, γStar r s = ∑ s ∈ Finset.univ.erase r, γ r s :=
        Finset.sum_congr rfl fun s hs ↦ ite_eq_right (Finset.ne_of_mem_erase hs).symm
      rw [hdiag, hoff]
      ring
    · rw [← Finset.add_sum_erase Finset.univ (fun r ↦ γStar r s) (Finset.mem_univ s)]
      have hdiag : γStar s s = p s - ∑ t ∈ Finset.univ.erase s, γ s t := ite_eq_left rfl
      have hoff : ∑ r ∈ Finset.univ.erase s, γStar r s = ∑ r ∈ Finset.univ.erase s, γ r s :=
        Finset.sum_congr rfl fun r hr ↦ ite_eq_right (Finset.ne_of_mem_erase hr)
      rw [hdiag, hoff]
      linarith [hcons s]
  have hno_star : HasNoSimulInOutFlow γStar := by
    intro r
    have h1 : ∑ s ∈ Finset.univ.erase r, γStar r s = ∑ s ∈ Finset.univ.erase r, γ r s :=
      Finset.sum_congr rfl fun s hs ↦ ite_eq_right (Finset.ne_of_mem_erase hs).symm
    have h2 : ∑ s ∈ Finset.univ.erase r, γStar s r = ∑ s ∈ Finset.univ.erase r, γ s r :=
      Finset.sum_congr rfl fun s hs ↦ ite_eq_right (Finset.ne_of_mem_erase hs)
    rw [h1, h2]
    exact hno r
  have hcost : ∑ r, ∑ s, dist r s * γStar r s = wassersteinVec p q := by
    have hsame : ∑ r, ∑ s, dist r s * γStar r s = ∑ r, ∑ s, dist r s * γ r s := by
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hrs : r = s
      · subst hrs; simp [dist_self]
      · simp [γStar, hrs]
    exact le_antisymm (hsame.trans_le hγ.2.2) (wassersteinVec_le_of_isDiscreteCoupling hcpl)
  exact ⟨hcpl, hno_star, hcost⟩

/-- Existence of an optimal potential and coupling pair for equal-mass nonnegative vectors on a
nonempty finite metric space: there exist primal LP optimal potential `f*` and dual flow optimal
`γ*` attaining `wassersteinVec p q` and satisfying coupling, no simultaneous in/out flow, bounded
potential, and complementary slackness conditions. -/
theorem exists_optimal_potential_and_coupling_equiv_of_sum_eq {S : Type*} [Fintype S] [Nonempty S]
    [MetricSpace S] [DecidableEq S] {p q : S → ℝ} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (hmass : ∑ s, p s = ∑ s, q s) :
    ∃ (f : S → ℝ) (γ : S → S → ℝ),
      IsWassersteinPrimalLPOptimal p q f ∧
      IsWassersteinDualFlowOptimal p q γ ∧
      (p - q) ⬝ᵥ f = wassersteinVec p q ∧
      ∑ r, ∑ s, dist r s * γ r s = wassersteinVec p q ∧
      MeasureTheory.IsDiscreteCoupling p q γ ∧
      HasNoSimulInOutFlow γ ∧
      IsBoundedLipPot f ∧
      ∀ r s, 0 < γ r s → f r - f s = dist r s := by
  obtain ⟨f, hf, hfeq⟩ := exists_isBoundedLipPot_wassersteinVec_eq hp hq hmass
  obtain ⟨γ, hγ, hno⟩ := exists_isOptimalZeroDiagFlow_hasNoSimulInOutFlow hp hq hmass
  let γStar : S → S → ℝ :=
    fun r s ↦ if r = s then p r - ∑ t ∈ Finset.univ.erase r, γ r t else γ r s
  obtain ⟨hcpl, hno_star, hcost⟩ :=
    isDiscreteCoupling_addDiag_of_hasNoSimulInOutFlow hp hq hmass hγ hno
  have hf_opt : IsWassersteinPrimalLPOptimal p q f :=
    ⟨hf.isWassersteinPrimalLPFeasible, fun f' hf' ↦
      hfeq.symm ▸ dotProduct_sub_le_wassersteinVec hp hq hmass hf'.isLipOne⟩
  have hγ_opt : IsWassersteinDualFlowOptimal p q γStar :=
    ⟨isWassersteinDualFlowFeasible_of_isDiscreteCoupling hcpl, fun γ' hγ' ↦
      hcost.trans_le (wassersteinVec_le_flow_cost hp hq hmass hγ')⟩
  have hcs : ∀ r s, 0 < γStar r s → f r - f s = dist r s := fun r s hpos ↦
    wasserstein_complementary_slackness hcpl hf.isLipOne hcost hfeq hpos
  exact ⟨f, γStar, hf_opt, hγ_opt, hfeq, hcost, hcpl, hno_star, hf, hcs⟩

/-- Existence of an optimal potential and coupling pair for probability distributions `p, q` on a
nonempty finite metric space `S`, attaining `wassersteinVec p q` and satisfying coupling, no
simultaneous in/out flow, bounded potential, and complementary slackness conditions. -/
theorem exists_optimal_potential_and_coupling_equiv {S : Type*} [Fintype S] [Nonempty S]
    [MetricSpace S] [DecidableEq S] {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    ∃ (f : S → ℝ) (γ : S → S → ℝ),
      IsWassersteinPrimalLPOptimal p q f ∧
      IsWassersteinDualFlowOptimal p q γ ∧
      (p - q) ⬝ᵥ f = wassersteinVec p q ∧
      ∑ r, ∑ s, dist r s * γ r s = wassersteinVec p q ∧
      MeasureTheory.IsDiscreteCoupling p q γ ∧
      HasNoSimulInOutFlow γ ∧
      IsBoundedLipPot f ∧
      ∀ r s, 0 < γ r s → f r - f s = dist r s :=
  exists_optimal_potential_and_coupling_equiv_of_sum_eq hp.nonneg hq.nonneg
    (hp.sum_eq_one.trans hq.sum_eq_one.symm)

end OptimalPairEquiv

end Papers.arxiv_2512_16634
