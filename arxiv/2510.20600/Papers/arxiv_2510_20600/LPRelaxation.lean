module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Balanced Popularity in Multi-Product Billboard Advertisement", arXiv:2510.20600,
   https://arxiv.org/abs/2510.20600. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2510_20600.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integer Linear Program, LP Relaxation, and Linear Surrogate for MPIM

This module formalizes Section 3.1 (`main.tex:156-179`) of Dildar Ali, Suman Banerjee, and Yamuna
Prasad, *Balanced Popularity in Multi-Product Billboard Advertisement* (`arXiv:2510.20600`).

## Main definitions

* `Papers.arxiv_2510_20600.FractionalSolution`: fractional decision variables
  `(x_{s,i}, y_{u,i})` (`main.tex:159`).
* `Papers.arxiv_2510_20600.MPIMInstance.lpObjective`: linear surrogate objective
  `\sum_{i \in \mathcal{P}} \sum_{u \in \mathcal{U}_i} y_{u,i}` (`main.tex:163`).
* `Papers.arxiv_2510_20600.MPIMInstance.IsLPFeasible` and
  `Papers.arxiv_2510_20600.MPIMInstance.IsILPFeasible`: LP relaxation and ILP feasibility
  constraints (`main.tex:166-176`).
* `Papers.arxiv_2510_20600.MPIMInstance.surrogateInfluence`: capped linear coverage surrogate
  `\widehat{\mathcal{I}}_i(\mathcal{S}_i) = \sum_{u \in \mathcal{U}_i}
  \min(1, \sum_{s \in \mathcal{S}_i} p_{s,u})` (`main.tex:178, 216`).
* `Papers.arxiv_2510_20600.MPIMInstance.allocationToILP`: canonical embedding of an integral MPIM
  allocation into a feasible ILP/LP solution.

## Main results

* `Papers.arxiv_2510_20600.one_sub_prod_le_sum` and
  `Papers.arxiv_2510_20600.MPIMInstance.productInfluence_le_surrogateInfluence`: Remark
  (`main.tex:178`) proving `1 - \prod_{s \in S} (1 - p_{s,u}) \le \min(1, \sum_{s \in S} p_{s,u})`.
* `Papers.arxiv_2510_20600.MPIMInstance.monotone_surrogateInfluence` and
  `Papers.arxiv_2510_20600.MPIMInstance.isSubmodular_surrogateInfluence`: monotonicity and
  submodularity of `\widehat{\mathcal{I}}_i`.
* `Papers.arxiv_2510_20600.MPIMInstance.isILPFeasible_allocationToILP`: every feasible MPIM
  allocation maps to a feasible ILP (and LP) solution of equal objective value.
* `Papers.arxiv_2510_20600.MPIMInstance.exists_lpOptSolution`: exact existence of an optimal
  fractional LP solution `(x^*, y^*)` via `CslibFrontier`'s LP duality theorem
  (`Matrix.exists_isGreatest_of_bddAbove`), whose objective upper-bounds `I.optInfluence`.
-/

public section

namespace Papers.arxiv_2510_20600

open scoped BigOperators
open Cslib.Algorithms.Lean.Submodular

/-! ### Remark (`main.tex:178`): Linear Upper Bound on Nonlinear Activation Probability -/

/-- Union-bound / Weierstrass inequality (`main.tex:178`): for `p s ∈ [0, 1]`,
`1 - \prod_{s \in S} (1 - p s) \le \sum_{s \in S} p s`. -/
theorem one_sub_prod_le_sum {Slot : Type*} (S : Finset Slot) (p : Slot → ℝ)
    (h0 : ∀ s ∈ S, 0 ≤ p s) (h1 : ∀ s ∈ S, p s ≤ 1) :
    1 - ∏ s ∈ S, (1 - p s) ≤ ∑ s ∈ S, p s := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert s S' hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    have h0' : ∀ t ∈ S', 0 ≤ p t := fun t ht => h0 t (Finset.mem_insert_of_mem ht)
    have h1' : ∀ t ∈ S', p t ≤ 1 := fun t ht => h1 t (Finset.mem_insert_of_mem ht)
    have hs0 : 0 ≤ p s := h0 s (Finset.mem_insert_self s S')
    have hs1 : p s ≤ 1 := h1 s (Finset.mem_insert_self s S')
    have hprod_le : ∏ t ∈ S', (1 - p t) ≤ 1 := by
      have := userActivationProb_nonneg (pr := fun t (_ : Unit) => p t) (u := ()) h0' h1'
      rw [userActivationProb_eq] at this
      linarith
    have hih := ih h0' h1'
    have hmul : 0 ≤ p s * (1 - ∏ t ∈ S', (1 - p t)) := mul_nonneg hs0 (by linarith)
    nlinarith

/-- Capped linear upper bound (`main.tex:178, 216`): for `p s ∈ [0, 1]`,
`1 - \prod_{s \in S} (1 - p s) \le \min(1, \sum_{s \in S} p s)`. -/
theorem one_sub_prod_le_min_one_sum {Slot : Type*} (S : Finset Slot) (p : Slot → ℝ)
    (h0 : ∀ s ∈ S, 0 ≤ p s) (h1 : ∀ s ∈ S, p s ≤ 1) :
    1 - ∏ s ∈ S, (1 - p s) ≤ min 1 (∑ s ∈ S, p s) := by
  refine le_min ?_ (one_sub_prod_le_sum S p h0 h1)
  have hnn : 0 ≤ ∏ s ∈ S, (1 - p s) := Finset.prod_nonneg fun s hs => sub_nonneg.2 (h1 s hs)
  linarith

/-! ### Fractional & Integral LP Formulation (`main.tex:156-176`) -/

/-- Decision variables `(x_{s,i}, y_{u,i})` of the MPIM ILP and LP relaxation (`main.tex:159`). -/
@[ext]
structure FractionalSolution (Slot User Prod : Type*) where
  /-- Assignment variable `x_{s,i}` indicating fractional assignment of slot `s` to product `i`. -/
  x : Slot → Prod → ℝ
  /-- Auxiliary coverage variable `y_{u,i}` approximating influence of product `i` on user `u`. -/
  y : User → Prod → ℝ

namespace MPIMInstance

variable {Slot User Prod : Type*}

/-- Linear surrogate objective `\sum_{i \in \mathcal{P}} \sum_{u \in \mathcal{U}_i} y_{u,i}`
(`main.tex:163`). -/
def lpObjective (I : MPIMInstance Slot User Prod) (sol : FractionalSolution Slot User Prod) : ℝ :=
  ∑ p ∈ I.products, ∑ u ∈ I.relevantUsers p, sol.y u p

/-- Capped linear coverage surrogate
`\widehat{\mathcal{I}}_p(\mathcal{S}) = \sum_{u \in \mathcal{U}_p}
\min(1, \sum_{s \in \mathcal{S}} p_{s,u})` (`main.tex:216`). -/
def surrogateInfluence (I : MPIMInstance Slot User Prod) (p : Prod)
    (S : Finset Slot) : ℝ :=
  ∑ u ∈ I.relevantUsers p, min 1 (∑ s ∈ S, I.prob s u)

/-- Formula for `surrogateInfluence`. -/
theorem surrogateInfluence_eq (I : MPIMInstance Slot User Prod) (p : Prod) (S : Finset Slot) :
    I.surrogateInfluence p S = ∑ u ∈ I.relevantUsers p, min 1 (∑ s ∈ S, I.prob s u) := by
  rfl

/-- Total capped linear coverage surrogate `\sum_{p \in \mathcal{P}} \widehat{\mathcal{I}}_p(S_p)`.
-/
def totalSurrogateInfluence (I : MPIMInstance Slot User Prod)
    (alloc : Prod → Finset Slot) : ℝ :=
  ∑ p ∈ I.products, I.surrogateInfluence p (alloc p)

/-- Formula for `totalSurrogateInfluence`. -/
theorem totalSurrogateInfluence_eq (I : MPIMInstance Slot User Prod)
    (alloc : Prod → Finset Slot) :
    I.totalSurrogateInfluence alloc = ∑ p ∈ I.products, I.surrogateInfluence p (alloc p) := by
  rfl

/-- Surrogate influence of the empty slot set is `0`. -/
@[simp]
theorem surrogateInfluence_empty (I : MPIMInstance Slot User Prod) (p : Prod) :
    I.surrogateInfluence p ∅ = 0 := by
  simp [surrogateInfluence]

/-- Surrogate influence is nonnegative. -/
theorem surrogateInfluence_nonneg (I : MPIMInstance Slot User Prod) (p : Prod) (S : Finset Slot) :
    0 ≤ I.surrogateInfluence p S :=
  Finset.sum_nonneg fun u _ =>
    le_min zero_le_one (Finset.sum_nonneg fun s _ => (I.prob_mem_Icc s u).1)

/-- Surrogate influence upper-bounds exact product-specific influence (`main.tex:178, 216`). -/
theorem productInfluence_le_surrogateInfluence (I : MPIMInstance Slot User Prod) (p : Prod)
    (S : Finset Slot) :
    I.productInfluence p S ≤ I.surrogateInfluence p S := by
  rw [productInfluence_eq, slotInfluence_eq, surrogateInfluence]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [userActivationProb_eq]
  exact one_sub_prod_le_min_one_sum S (fun s => I.prob s u)
    (fun s _ => (I.prob_mem_Icc s u).1) (fun s _ => (I.prob_mem_Icc s u).2)

/-- Monotonicity of `surrogateInfluence`. -/
theorem monotone_surrogateInfluence (I : MPIMInstance Slot User Prod) (p : Prod) :
    Monotone (I.surrogateInfluence p) := by
  intro A B hAB
  refine Finset.sum_le_sum fun u _ => min_le_min_left 1 ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hAB fun s _ _ => (I.prob_mem_Icc s u).1

/-- Submodularity (`Cslib.Algorithms.Lean.Submodular.IsSubmodular`) of `surrogateInfluence`. -/
theorem isSubmodular_surrogateInfluence [DecidableEq Slot] (I : MPIMInstance Slot User Prod)
    (p : Prod) : IsSubmodular (I.surrogateInfluence p) := by
  have hterm : ∀ u ∈ I.relevantUsers p,
      IsSubmodular (fun S : Finset Slot => min 1 (∑ s ∈ S, I.prob s u)) := by
    intro u _
    have hmin : IsSubmodular (fun S : Finset Slot => min (modularSum (fun s => I.prob s u) S) 1) :=
      (isSubmodular_modularSum (fun s => I.prob s u)).min_const
        (monotone_modularSum fun s => (I.prob_mem_Icc s u).1) 1
    simpa only [min_comm, modularSum] using hmin
  exact isSubmodular_sum (I.relevantUsers p) hterm

/-- LP relaxation feasibility constraints (`main.tex:166-178`). -/
structure IsLPFeasible (I : MPIMInstance Slot User Prod)
    (sol : FractionalSolution Slot User Prod) : Prop where
  /-- Relaxed assignment bounds `0 ≤ x_{s,i} ≤ 1`. -/
  x_mem_Icc : ∀ s ∈ I.slots, ∀ p ∈ I.products, 0 ≤ sol.x s p ∧ sol.x s p ≤ 1
  /-- Budget constraint `\sum_{s \in \mathcal{BS}} x_{s,i} \le k_i`. -/
  budget_le : ∀ p ∈ I.products, ∑ s ∈ I.slots, sol.x s p ≤ I.budget p
  /-- Disjointness constraint `\sum_{i \in \mathcal{P}} x_{s,i} \le 1`. -/
  disjoint_le : ∀ s ∈ I.slots, ∑ p ∈ I.products, sol.x s p ≤ 1
  /-- Linking / coverage upper bound `y_{u,i} \le \sum_{s \in \mathcal{BS}} p_{s,u} x_{s,i}`. -/
  linking_le : ∀ p ∈ I.products, ∀ u ∈ I.relevantUsers p,
    sol.y u p ≤ ∑ s ∈ I.slots, I.prob s u * sol.x s p
  /-- Auxiliary variable bounds `0 ≤ y_{u,i} ≤ 1`. -/
  y_mem_Icc : ∀ p ∈ I.products, ∀ u ∈ I.relevantUsers p, 0 ≤ sol.y u p ∧ sol.y u p ≤ 1
  /-- Balance constraints `\sum_{u \in U_i} y_{u,i} - \sum_{u \in U_j} y_{u,j} \le \theta` for all
  `i ≠ j`. -/
  balance_le : ∀ p ∈ I.products, ∀ q ∈ I.products, p ≠ q →
    (∑ u ∈ I.relevantUsers p, sol.y u p) - (∑ u ∈ I.relevantUsers q, sol.y u q) ≤ I.theta

/-- ILP feasibility adds integrality `x_{s,i} ∈ {0, 1}` (`main.tex:174`). -/
structure IsILPFeasible (I : MPIMInstance Slot User Prod)
    (sol : FractionalSolution Slot User Prod) : Prop extends I.IsLPFeasible sol where
  /-- Integrality constraint `x_{s,i} ∈ {0, 1}`. -/
  x_binary : ∀ s ∈ I.slots, ∀ p ∈ I.products, sol.x s p = 0 ∨ sol.x s p = 1

/-- The all-zero fractional solution. -/
@[expose] def zeroFractionalSolution : FractionalSolution Slot User Prod :=
  ⟨fun _ _ => 0, fun _ _ => 0⟩

/-- The all-zero solution is LP-feasible with objective `0`. -/
theorem isLPFeasible_zero (I : MPIMInstance Slot User Prod) :
    I.IsLPFeasible zeroFractionalSolution where
  x_mem_Icc _ _ _ _ := ⟨le_rfl, zero_le_one⟩
  budget_le _ _ := by simp [zeroFractionalSolution]
  disjoint_le _ _ := by simp [zeroFractionalSolution]
  linking_le _ _ _ _ := by simp [zeroFractionalSolution]
  y_mem_Icc _ _ _ _ := ⟨le_rfl, zero_le_one⟩
  balance_le _ _ _ _ _ := by simpa [zeroFractionalSolution] using I.theta_nonneg

/-- Every LP-feasible solution has objective bounded above by `\sum_{p \in P} |U_p|`. -/
theorem lpObjective_le_sum_card (I : MPIMInstance Slot User Prod)
    {sol : FractionalSolution Slot User Prod} (hfeas : I.IsLPFeasible sol) :
    I.lpObjective sol ≤ ∑ p ∈ I.products, ((I.relevantUsers p).card : ℝ) := by
  refine Finset.sum_le_sum fun p hp => ?_
  calc
    ∑ u ∈ I.relevantUsers p, sol.y u p ≤ ∑ _u ∈ I.relevantUsers p, (1 : ℝ) :=
      Finset.sum_le_sum fun u hu => (hfeas.y_mem_Icc p hp u hu).2
    _ = ((I.relevantUsers p).card : ℝ) := by simp

/-- Canonical embedding of an integral MPIM allocation `(\mathcal{S}_1, \dots, \mathcal{S}_\ell)`
into an ILP solution with `x_{s,p} = \mathbf{1}[s \in \mathcal{S}_p]` and
`y_{u,p} = 1 - \prod_{s \in \mathcal{S}_p} (1 - p_{s,u})`. -/
noncomputable def allocationToILP (I : MPIMInstance Slot User Prod)
    (alloc : Prod → Finset Slot) : FractionalSolution Slot User Prod where
  x s p := by classical exact if s ∈ alloc p then 1 else 0
  y u p := userActivationProb I.prob u (alloc p)

/-- Objective value of `allocationToILP` equals the exact MPIM `totalInfluence`. -/
theorem lpObjective_allocationToILP (I : MPIMInstance Slot User Prod)
    (alloc : Prod → Finset Slot) :
    I.lpObjective (I.allocationToILP alloc) = I.totalInfluence alloc := by
  rw [lpObjective, totalInfluence_eq]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [productInfluence_eq, slotInfluence_eq]
  rfl

/-- Every feasible MPIM allocation induces a feasible ILP (and hence LP) solution. -/
theorem isILPFeasible_allocationToILP (I : MPIMInstance Slot User Prod)
    {alloc : Prod → Finset Slot} (hfeas : I.IsFeasibleAllocation alloc) :
    I.IsILPFeasible (I.allocationToILP alloc) := by
  classical
  refine
    { x_mem_Icc := fun s _ p _ => by
        dsimp only [allocationToILP]; split_ifs <;> norm_num
      budget_le := fun p hp => by
        have hsum : ∑ s ∈ I.slots, (if s ∈ alloc p then (1 : ℝ) else 0) =
            ((alloc p).card : ℝ) := by
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.2 (hfeas.subset_slots p hp)]
        dsimp only [allocationToILP]
        rw [hsum]
        exact_mod_cast hfeas.budget_le p hp
      disjoint_le := fun s _ => by
        dsimp only [allocationToILP]
        rw [Finset.sum_boole]
        have hcard : (I.products.filter fun p => s ∈ alloc p).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro p hp q hq
          by_contra hpq
          rw [Finset.mem_filter] at hp hq
          exact Finset.disjoint_left.1 (hfeas.pairwise_disjoint p hp.1 q hq.1 hpq) hp.2 hq.2
        exact_mod_cast hcard
      linking_le := fun p hp u _ => by
        dsimp only [allocationToILP]
        have hsum : ∑ s ∈ I.slots, I.prob s u * (if s ∈ alloc p then (1 : ℝ) else 0) =
            ∑ s ∈ alloc p, I.prob s u := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
            Finset.inter_eq_right.2 (hfeas.subset_slots p hp)]
        rw [hsum, userActivationProb_eq]
        exact one_sub_prod_le_sum (alloc p) (fun s => I.prob s u)
          (fun s _ => (I.prob_mem_Icc s u).1) (fun s _ => (I.prob_mem_Icc s u).2)
      y_mem_Icc := fun p _ u _ =>
        ⟨userActivationProb_nonneg (fun s _ => (I.prob_mem_Icc s u).1)
          (fun s _ => (I.prob_mem_Icc s u).2),
        userActivationProb_le_one (fun s _ => (I.prob_mem_Icc s u).2)⟩
      balance_le := fun p hp q hq hpq => by
        have hbal := hfeas.balanced p hp q hq hpq
        rw [productInfluence_eq, slotInfluence_eq, productInfluence_eq, slotInfluence_eq] at hbal
        exact (le_abs_self _).trans hbal
      x_binary := fun s _ p _ => by
        dsimp only [allocationToILP]; split_ifs <;> simp }

/-! ### Existence of Optimal Fractional LP Solution via `CslibFrontier` LP Duality -/

section LPExistence

open Matrix

private abbrev LPCol (I : MPIMInstance Slot User Prod) :=
  ({s // s ∈ I.slots} × {p // p ∈ I.products}) ⊕
    (Σ p : {p // p ∈ I.products}, {u // u ∈ I.relevantUsers p.1})

private inductive LPRow (I : MPIMInstance Slot User Prod) where
  | xNonneg (s : {s // s ∈ I.slots}) (p : {p // p ∈ I.products})
  | xLeOne (s : {s // s ∈ I.slots}) (p : {p // p ∈ I.products})
  | budget (p : {p // p ∈ I.products})
  | disjoint (s : {s // s ∈ I.slots})
  | linking (p : {p // p ∈ I.products}) (u : {u // u ∈ I.relevantUsers p.1})
  | yNonneg (p : {p // p ∈ I.products}) (u : {u // u ∈ I.relevantUsers p.1})
  | yLeOne (p : {p // p ∈ I.products}) (u : {u // u ∈ I.relevantUsers p.1})
  | balance (p : {p // p ∈ I.products}) (q : {q // q ∈ I.products}) (hpq : p.1 ≠ q.1)

private abbrev LPRowDom (I : MPIMInstance Slot User Prod) :=
  ((({s // s ∈ I.slots} × {p // p ∈ I.products}) ⊕
    ({s // s ∈ I.slots} × {p // p ∈ I.products})) ⊕
    ({p // p ∈ I.products} ⊕ {s // s ∈ I.slots})) ⊕
  ((((Σ p : {p // p ∈ I.products}, {u // u ∈ I.relevantUsers p.1}) ⊕
    (Σ p : {p // p ∈ I.products}, {u // u ∈ I.relevantUsers p.1})) ⊕
    (Σ p : {p // p ∈ I.products}, {u // u ∈ I.relevantUsers p.1})) ⊕
    {pq : {p // p ∈ I.products} × {p // p ∈ I.products} // pq.1.1 ≠ pq.2.1})

private theorem finite_LPRow (I : MPIMInstance Slot User Prod) : Finite (LPRow I) := by
  let f : LPRowDom I → LPRow I := fun t =>
    match t with
    | .inl (.inl (.inl (s, p))) => .xNonneg s p
    | .inl (.inl (.inr (s, p))) => .xLeOne s p
    | .inl (.inr (.inl p)) => .budget p
    | .inl (.inr (.inr s)) => .disjoint s
    | .inr (.inl (.inl (.inl ⟨p, u⟩))) => .linking p u
    | .inr (.inl (.inl (.inr ⟨p, u⟩))) => .yNonneg p u
    | .inr (.inl (.inr ⟨p, u⟩)) => .yLeOne p u
    | .inr (.inr ⟨(p, q), hpq⟩) => .balance p q hpq
  have hsurj : Function.Surjective f := by
    rintro (⟨s, p⟩ | ⟨s, p⟩ | p | s | ⟨p, u⟩ | ⟨p, u⟩ | ⟨p, u⟩ | ⟨p, q, hpq⟩)
    · exact ⟨.inl (.inl (.inl (s, p))), rfl⟩
    · exact ⟨.inl (.inl (.inr (s, p))), rfl⟩
    · exact ⟨.inl (.inr (.inl p)), rfl⟩
    · exact ⟨.inl (.inr (.inr s)), rfl⟩
    · exact ⟨.inr (.inl (.inl (.inl ⟨p, u⟩))), rfl⟩
    · exact ⟨.inr (.inl (.inl (.inr ⟨p, u⟩))), rfl⟩
    · exact ⟨.inr (.inl (.inr ⟨p, u⟩)), rfl⟩
    · exact ⟨.inr (.inr ⟨(p, q), hpq⟩), rfl⟩
  exact Finite.of_surjective f hsurj

/-- **Existence of an optimal LP relaxation solution** (`main.tex:178-181`): every MPIM instance
admits an LP-feasible solution `(x^*, y^*)` maximizing `I.lpObjective` over all LP-feasible
solutions, and its objective value upper-bounds the exact MPIM optimum `I.optInfluence`. -/
theorem exists_lpOptSolution (I : MPIMInstance Slot User Prod) :
    ∃ sol : FractionalSolution Slot User Prod,
      I.IsLPFeasible sol ∧
      (∀ sol', I.IsLPFeasible sol' → I.lpObjective sol' ≤ I.lpObjective sol) ∧
      I.optInfluence ≤ I.lpObjective sol := by
  classical
  let A : Matrix (LPRow I) (LPCol I) ℝ := fun r col =>
    match r, col with
    | .xNonneg s p, .inl (s', p') => if s' = s ∧ p' = p then -1 else 0
    | .xLeOne s p, .inl (s', p') => if s' = s ∧ p' = p then 1 else 0
    | .budget p, .inl (_, p') => if p' = p then 1 else 0
    | .disjoint s, .inl (s', _) => if s' = s then 1 else 0
    | .linking p u, .inl (s', p') => if p' = p then -I.prob s'.1 u.1 else 0
    | .linking p u, .inr ⟨p', u'⟩ => if (⟨p', u'⟩ : Σ q : {q // q ∈ I.products},
        {v // v ∈ I.relevantUsers q.1}) = ⟨p, u⟩ then 1 else 0
    | .yNonneg p u, .inr ⟨p', u'⟩ => if (⟨p', u'⟩ : Σ q : {q // q ∈ I.products},
        {v // v ∈ I.relevantUsers q.1}) = ⟨p, u⟩ then -1 else 0
    | .yLeOne p u, .inr ⟨p', u'⟩ => if (⟨p', u'⟩ : Σ q : {q // q ∈ I.products},
        {v // v ∈ I.relevantUsers q.1}) = ⟨p, u⟩ then 1 else 0
    | .balance p q _, .inr ⟨p', _⟩ => if p' = p then 1 else if p' = q then -1 else 0
    | _, _ => 0
  let b : LPRow I → ℝ := fun r =>
    match r with
    | .xNonneg _ _ => 0
    | .xLeOne _ _ => 1
    | .budget p => (I.budget p.1 : ℝ)
    | .disjoint _ => 1
    | .linking _ _ => 0
    | .yNonneg _ _ => 0
    | .yLeOne _ _ => 1
    | .balance _ _ _ => I.theta
  let c : LPCol I → ℝ := fun col =>
    match col with
    | .inl _ => 0
    | .inr _ => 1
  let vecOfSol : FractionalSolution Slot User Prod → LPCol I → ℝ := fun sol col =>
    match col with
    | .inl (s, p) => sol.x s.1 p.1
    | .inr ⟨p, u⟩ => sol.y u.1 p.1
  let solOfVec : (LPCol I → ℝ) → FractionalSolution Slot User Prod := fun v =>
    { x := fun s p => if h : s ∈ I.slots ∧ p ∈ I.products then v (.inl (⟨s, h.1⟩, ⟨p, h.2⟩)) else 0
      y := fun u p => if h : p ∈ I.products then
        if hu : u ∈ I.relevantUsers p then v (.inr ⟨⟨p, h⟩, ⟨u, hu⟩⟩) else 0 else 0 }
  have hobj : ∀ v : LPCol I → ℝ, c ⬝ᵥ v = I.lpObjective (solOfVec v) := by
    intro v
    simp only [dotProduct, Fintype.sum_sum_type, c, zero_mul, one_mul, Finset.sum_const_zero,
      zero_add, Fintype.sum_sigma, lpObjective, solOfVec]
    rw [← Finset.sum_attach I.products]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_attach (I.relevantUsers p.1)]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [p.2, u.2]
  have hobj_sol : ∀ sol : FractionalSolution Slot User Prod,
      c ⬝ᵥ vecOfSol sol = I.lpObjective sol := by
    intro sol
    simp only [dotProduct, Fintype.sum_sum_type, c, zero_mul, one_mul, Finset.sum_const_zero,
      zero_add, Fintype.sum_sigma, lpObjective, vecOfSol]
    rw [← Finset.sum_attach I.products]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_attach (I.relevantUsers p.1)]
    rfl
  have hfeas_vec : ∀ sol : FractionalSolution Slot User Prod,
      I.IsLPFeasible sol → A *ᵥ vecOfSol sol ≤ b := by
    intro sol hfeas r
    cases r with
    | xNonneg s p =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, vecOfSol, zero_mul,
        Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
      have h1 : (∑ x : {s // s ∈ I.slots},
          ∑ y : {p // p ∈ I.products},
            (if x = s ∧ y = p then (-1 : ℝ) else 0) * sol.x x.1 y.1) = -sol.x s.1 p.1 := by
        simp [ite_mul, ite_and]
      rw [h1]
      linarith [(hfeas.x_mem_Icc s.1 s.2 p.1 p.2).1]
    | xLeOne s p =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, vecOfSol, zero_mul,
        Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
      have h1 : ∑ x : {s // s ∈ I.slots},
          ∑ y : {p // p ∈ I.products}, (if x = s ∧ y = p then (1 : ℝ) else 0) * sol.x x.1 y.1 =
          sol.x s.1 p.1 := by
        simp [ite_mul, ite_and]
      rw [h1]
      exact (hfeas.x_mem_Icc s.1 s.2 p.1 p.2).2
    | budget p =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, vecOfSol, zero_mul,
        Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
      have h1 : ∑ s : {s // s ∈ I.slots},
          ∑ q : {q // q ∈ I.products}, (if q = p then (1 : ℝ) else 0) * sol.x s.1 q.1 =
          ∑ s ∈ I.slots, sol.x s p.1 := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact Finset.sum_attach I.slots fun s => sol.x s p.1
      rw [h1]
      exact hfeas.budget_le p.1 p.2
    | disjoint s =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, vecOfSol, zero_mul,
        Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
      have h1 : ∑ t : {t // t ∈ I.slots},
          ∑ p : {p // p ∈ I.products}, (if t = s then (1 : ℝ) else 0) * sol.x t.1 p.1 =
          ∑ p ∈ I.products, sol.x s.1 p := by
        have hinner : ∀ t : {t // t ∈ I.slots},
            ∑ p : {p // p ∈ I.products}, (if t = s then (1 : ℝ) else 0) * sol.x t.1 p.1 =
              if t = s then ∑ p : {p // p ∈ I.products}, sol.x t.1 p.1 else 0 := by
          intro t; split_ifs <;> simp
        simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact Finset.sum_attach I.products fun p => sol.x s.1 p
      rw [h1]
      exact hfeas.disjoint_le s.1 s.2
    | linking p u =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, vecOfSol,
        Fintype.sum_prod_type]
      have hleft : ∑ s : {s // s ∈ I.slots},
          ∑ q : {q // q ∈ I.products}, (if q = p then -I.prob s.1 u.1 else 0) * sol.x s.1 q.1 =
          -(∑ s ∈ I.slots, I.prob s u.1 * sol.x s p.1) := by
        simp only [ite_mul, neg_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_attach I.slots fun s => I.prob s u.1 * sol.x s p.1
      have hright : ∑ x : (Σ q : {q // q ∈ I.products}, {v // v ∈ I.relevantUsers q.1}),
          (if x = ⟨p, u⟩ then (1 : ℝ) else 0) * sol.y x.2.1 x.1.1 = sol.y u.1 p.1 := by
        simp [ite_mul]
      rw [hleft, hright]
      linarith [hfeas.linking_le p.1 p.2 u.1 u.2]
    | yNonneg p u =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, vecOfSol, zero_mul,
        Finset.sum_const_zero, zero_add]
      have hright : ∑ x : (Σ q : {q // q ∈ I.products}, {v // v ∈ I.relevantUsers q.1}),
          (if x = ⟨p, u⟩ then (-1 : ℝ) else 0) * sol.y x.2.1 x.1.1 = -sol.y u.1 p.1 := by
        simp [ite_mul]
      rw [hright]
      linarith [(hfeas.y_mem_Icc p.1 p.2 u.1 u.2).1]
    | yLeOne p u =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, vecOfSol, zero_mul,
        Finset.sum_const_zero, zero_add]
      have hright : ∑ x : (Σ q : {q // q ∈ I.products}, {v // v ∈ I.relevantUsers q.1}),
          (if x = ⟨p, u⟩ then (1 : ℝ) else 0) * sol.y x.2.1 x.1.1 = sol.y u.1 p.1 := by
        simp [ite_mul]
      rw [hright]
      exact (hfeas.y_mem_Icc p.1 p.2 u.1 u.2).2
    | balance p q hpq =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, vecOfSol, zero_mul,
        Finset.sum_const_zero, zero_add, Fintype.sum_sigma]
      have hpq' : q ≠ p := fun h => hpq (congrArg Subtype.val h).symm
      have hsum : ∑ r : {r // r ∈ I.products},
          ∑ u : {u // u ∈ I.relevantUsers r.1},
            (if r = p then (1 : ℝ) else if r = q then -1 else 0) * sol.y u.1 r.1 =
          (∑ u ∈ I.relevantUsers p.1, sol.y u p.1) - (∑ u ∈ I.relevantUsers q.1, sol.y u q.1) := by
        have hinner : ∀ r : {r // r ∈ I.products},
            ∑ u : {u // u ∈ I.relevantUsers r.1},
              (if r = p then (1 : ℝ) else if r = q then -1 else 0) * sol.y u.1 r.1 =
              (if r = p then ∑ u : {u // u ∈ I.relevantUsers r.1}, sol.y u.1 r.1 else 0) +
              (if r = q then -(∑ u : {u // u ∈ I.relevantUsers r.1}, sol.y u.1 r.1) else 0) := by
          intro r
          by_cases hrp : r = p
          · subst hrp
            have hne : r ≠ q := fun h => hpq (congrArg Subtype.val h)
            simp [hne]
          · by_cases hrq : r = q
            · subst hrq; simp [hpq']
            · simp [hrp, hrq]
        simp only [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          ← sub_eq_add_neg]
        congr 1
        · exact Finset.sum_coe_sort (I.relevantUsers p.1) fun u => sol.y u p.1
        · exact Finset.sum_coe_sort (I.relevantUsers q.1) fun u => sol.y u q.1
      rw [hsum]
      exact hfeas.balance_le p.1 p.2 q.1 q.2 hpq
  have hfeas_of_vec : ∀ v : LPCol I → ℝ, A *ᵥ v ≤ b → I.IsLPFeasible (solOfVec v) := by
    intro v hv
    have hsol_vec : vecOfSol (solOfVec v) = v := by
      ext col
      cases col with
      | inl sp => simp [vecOfSol, solOfVec, sp.1.2, sp.2.2]
      | inr pu => simp [vecOfSol, solOfVec, pu.1.2, pu.2.2]
    refine
      { x_mem_Icc := fun s hs p hp => by
          have h1 := hv (.xNonneg ⟨s, hs⟩ ⟨p, hp⟩)
          have h2 := hv (.xLeOne ⟨s, hs⟩ ⟨p, hp⟩)
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, zero_mul,
            Finset.sum_const_zero, add_zero, Fintype.sum_prod_type] at h1 h2
          have h1' : ∑ x : {s // s ∈ I.slots},
              ∑ y : {p // p ∈ I.products},
                (if x = ⟨s, hs⟩ ∧ y = ⟨p, hp⟩ then (-1 : ℝ) else 0) * v (.inl (x, y)) =
              -v (.inl (⟨s, hs⟩, ⟨p, hp⟩)) := by simp [ite_mul, ite_and]
          have h2' : ∑ x : {s // s ∈ I.slots},
              ∑ y : {p // p ∈ I.products},
                (if x = ⟨s, hs⟩ ∧ y = ⟨p, hp⟩ then (1 : ℝ) else 0) * v (.inl (x, y)) =
              v (.inl (⟨s, hs⟩, ⟨p, hp⟩)) := by simp [ite_mul, ite_and]
          rw [h1'] at h1; rw [h2'] at h2
          simp only [solOfVec, hs, hp, and_self, ↓reduceDIte]
          constructor <;> linarith
        budget_le := fun p hp => by
          have h1 := hv (.budget ⟨p, hp⟩)
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, zero_mul,
            Finset.sum_const_zero, add_zero, Fintype.sum_prod_type] at h1
          have h1' : ∑ s : {s // s ∈ I.slots},
              ∑ q : {q // q ∈ I.products},
                (if q = ⟨p, hp⟩ then (1 : ℝ) else 0) * v (.inl (s, q)) =
              ∑ s ∈ I.slots, (solOfVec v).x s p := by
            simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [← Finset.sum_attach I.slots]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp [solOfVec, s.2, hp]
          rwa [h1'] at h1
        disjoint_le := fun s hs => by
          have h1 := hv (.disjoint ⟨s, hs⟩)
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, zero_mul,
            Finset.sum_const_zero, add_zero, Fintype.sum_prod_type] at h1
          have h1' : ∑ t : {t // t ∈ I.slots},
              ∑ p : {p // p ∈ I.products},
                (if t = ⟨s, hs⟩ then (1 : ℝ) else 0) * v (.inl (t, p)) =
              ∑ p ∈ I.products, (solOfVec v).x s p := by
            have hinner : ∀ t : {t // t ∈ I.slots},
                ∑ p : {p // p ∈ I.products},
                  (if t = ⟨s, hs⟩ then (1 : ℝ) else 0) * v (.inl (t, p)) =
                  if t = ⟨s, hs⟩ then ∑ p : {p // p ∈ I.products}, v (.inl (t, p)) else 0 := by
              intro t; split_ifs <;> simp
            simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [← Finset.sum_attach I.products]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp [solOfVec, hs, p.2]
          rwa [h1'] at h1
        linking_le := fun p hp u hu => by
          have h1 := hv (.linking ⟨p, hp⟩ ⟨u, hu⟩)
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b,
            Fintype.sum_prod_type] at h1
          have hleft : ∑ s : {s // s ∈ I.slots},
              ∑ q : {q // q ∈ I.products},
                (if q = ⟨p, hp⟩ then -I.prob s.1 u else 0) * v (.inl (s, q)) =
              -(∑ s ∈ I.slots, I.prob s u * (solOfVec v).x s p) := by
            simp only [ite_mul, neg_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              Finset.sum_neg_distrib]
            congr 1
            rw [← Finset.sum_attach I.slots]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp [solOfVec, s.2, hp]
          have hright : ∑ x : (Σ q : {q // q ∈ I.products}, {v // v ∈ I.relevantUsers q.1}),
              (if x = ⟨⟨p, hp⟩, ⟨u, hu⟩⟩ then (1 : ℝ) else 0) * v (.inr x) =
              (solOfVec v).y u p := by
            simp [ite_mul, solOfVec, hp, hu]
          rw [hleft, hright] at h1
          linarith
        y_mem_Icc := fun p hp u hu => by
          have h1 := hv (.yNonneg ⟨p, hp⟩ ⟨u, hu⟩)
          have h2 := hv (.yLeOne ⟨p, hp⟩ ⟨u, hu⟩)
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, zero_mul,
            Finset.sum_const_zero, zero_add] at h1 h2
          have h1' : ∑ x : (Σ q : {q // q ∈ I.products}, {v // v ∈ I.relevantUsers q.1}),
              (if x = ⟨⟨p, hp⟩, ⟨u, hu⟩⟩ then (-1 : ℝ) else 0) * v (.inr x) =
              -(solOfVec v).y u p := by simp [ite_mul, solOfVec, hp, hu]
          have h2' : ∑ x : (Σ q : {q // q ∈ I.products}, {v // v ∈ I.relevantUsers q.1}),
              (if x = ⟨⟨p, hp⟩, ⟨u, hu⟩⟩ then (1 : ℝ) else 0) * v (.inr x) =
              (solOfVec v).y u p := by simp [ite_mul, solOfVec, hp, hu]
          rw [h1'] at h1; rw [h2'] at h2
          constructor <;> linarith
        balance_le := fun p hp q hq hpq => by
          have h1 := hv (.balance ⟨p, hp⟩ ⟨q, hq⟩ hpq)
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, zero_mul,
            Finset.sum_const_zero, zero_add, Fintype.sum_sigma] at h1
          have hpq' : (⟨q, hq⟩ : {r // r ∈ I.products}) ≠ ⟨p, hp⟩ :=
            fun h => hpq (congrArg Subtype.val h).symm
          have hsum : ∑ r : {r // r ∈ I.products},
              ∑ u : {u // u ∈ I.relevantUsers r.1},
                (if r = ⟨p, hp⟩ then (1 : ℝ) else if r = ⟨q, hq⟩ then -1 else 0) *
                  v (.inr ⟨r, u⟩) =
              (∑ u ∈ I.relevantUsers p, (solOfVec v).y u p) -
                (∑ u ∈ I.relevantUsers q, (solOfVec v).y u q) := by
            have hinner : ∀ r : {r // r ∈ I.products},
                ∑ u : {u // u ∈ I.relevantUsers r.1},
                  (if r = ⟨p, hp⟩ then (1 : ℝ) else if r = ⟨q, hq⟩ then -1 else 0) *
                    v (.inr ⟨r, u⟩) =
                  (if r = ⟨p, hp⟩ then
                    ∑ u : {u // u ∈ I.relevantUsers r.1}, v (.inr ⟨r, u⟩) else 0) +
                  (if r = ⟨q, hq⟩ then
                    -(∑ u : {u // u ∈ I.relevantUsers r.1}, v (.inr ⟨r, u⟩)) else 0) := by
              intro r
              by_cases hrp : r = ⟨p, hp⟩
              · subst hrp
                have hne : (⟨p, hp⟩ : {r // r ∈ I.products}) ≠ ⟨q, hq⟩ :=
                  fun h => hpq (congrArg Subtype.val h)
                simp [hne]
              · by_cases hrq : r = ⟨q, hq⟩
                · subst hrq; simp [hpq']
                · simp [hrp, hrq]
            simp only [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte, ← sub_eq_add_neg]
            congr 1
            · rw [← Finset.sum_attach (I.relevantUsers p)]
              refine Finset.sum_congr rfl fun u _ => ?_
              simp [solOfVec, hp, u.2]
            · rw [← Finset.sum_attach (I.relevantUsers q)]
              refine Finset.sum_congr rfl fun u _ => ?_
              simp [solOfVec, hq, u.2]
          rwa [hsum] at h1 }
  have : Finite (LPRow I) := finite_LPRow I
  have hP : ∃ v : LPCol I → ℝ, A *ᵥ v ≤ b :=
    ⟨vecOfSol zeroFractionalSolution, hfeas_vec zeroFractionalSolution I.isLPFeasible_zero⟩
  have hbdd : BddAbove ((c ⬝ᵥ ·) '' {v : LPCol I → ℝ | A *ᵥ v ≤ b}) := by
    refine ⟨∑ p ∈ I.products, ((I.relevantUsers p).card : ℝ), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [hobj v]
    exact I.lpObjective_le_sum_card (hfeas_of_vec v hv)
  obtain ⟨vStar, hvStar, hgreat⟩ := Matrix.exists_isGreatest_of_bddAbove A b c hP hbdd
  refine ⟨solOfVec vStar, hfeas_of_vec vStar hvStar, ?_, ?_⟩
  · intro sol' hsol'
    rw [← hobj vStar, ← hobj_sol sol']
    exact hgreat.2 ⟨vecOfSol sol', hfeas_vec sol' hsol', rfl⟩
  · refine I.optInfluence_le_of_forall fun alloc hfeas => ?_
    rw [← I.lpObjective_allocationToILP alloc, ← hobj vStar, ← hobj_sol (I.allocationToILP alloc)]
    exact hgreat.2 ⟨vecOfSol (I.allocationToILP alloc),
      hfeas_vec _ (I.isILPFeasible_allocationToILP hfeas).toIsLPFeasible, rfl⟩

end LPExistence

end MPIMInstance

end Papers.arxiv_2510_20600
