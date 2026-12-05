module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Adelman, Christiane Barz, Alba V.
   Olivares-Nadal, "Dynamic Basis Function Generation for Network Revenue Management",
   arXiv:2502.16830 (v1), https://arxiv.org/abs/2502.16830. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2502_16830.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonlinear Value Function Approximation, Greedy Policy, and Approximate Program

Nonlinear basis-function approximation, greedy opportunity-cost policy, approximate linear/nonlinear
master programs, row-generation subproblem slacks, initial row-generation sets, and
monotonicity-tightened constraints from Sections 3.2, 3.3, 4.1, 5.1, and 7.1 of
`arXiv:2502.16830v1` (Daniel Adelman, Christiane Barz, and Alba V. Olivares-Nadal, *Dynamic Basis
Function Generation for Network Revenue Management*).

## Main declarations

- `Papers.«arxiv-2502.16830».approxValue`, `discreteApproxValue`, `affineApprox`
- `Papers.«arxiv-2502.16830».nlaOpportunityCost`, `nlaPolicy`
- `Papers.«arxiv-2502.16830».apObj`, `apSlack`, `relaxedAPSlack`, `apSlack_eq_relaxedAPSlack`
- `Papers.«arxiv-2502.16830».IsRestrictedAPFeasible`, `IsAPFeasible`, `IsLinearizedAPOptimal`,
  `defaultInitRows`, `defaultInitRows_subset_feasiblePairs`
- `Papers.«arxiv-2502.16830».monoSlack`, `discreteApproxValue_affineApprox_unitStep_sub`,
  `discreteApproxValue_affineApprox_le_unitStep_iff`, `IsTightenedAPFeasible`

## Source correspondence

Compiled source `Working_paper_version.tex` (`arXiv:2502.16830v1`):
- Section 3.2 (`\label{sec:NLA}`, `\eqref{NLA}`, `\eqref{policy}`) and Section 7.1 (`\eqref{AA}`):
  `approxValue`, `discreteApproxValue`, `affineApprox`, `nlaOpportunityCost`, `nlaPolicy`.
- Section 3.3 (`\label{sec:ALP}`, `\eqref{AP}`), Section 3.4 (line 431), Section 4.1
  (`\eqref{subproblem_t_primal}`, `\eqref{subproblem_Tau_primal}`), and Section 7.1 (line 857):
  `apObj`, `apSlack`, `relaxedAPSlack`, `IsRestrictedAPFeasible`, `IsAPFeasible`,
  `IsLinearizedAPOptimal`, `defaultInitRows`.
- Section 5.1 (`\eqref{constraint_extra}`, lines 705–716): `monoSlack`,
  `discreteApproxValue_affineApprox_unitStep_sub`, `IsTightenedAPFeasible`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_16830

section Approximation

variable {ιRes ιProd : Type*} {τ K : ℕ}

/-- Nonlinear value function approximation `\eqref{NLA}` (`Working_paper_version.tex`, line 357):
`v_t(x) = ψ_t(x) + ξ_t - ∑_{k=1}^K V_{t,k} φ(x; β_k)`. -/
def approxValue (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℝ) : ℝ :=
  ψ t x + ξ t - ∑ k : Fin K, V t k * φ x (β k)

lemma approxValue_def (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℝ) :
    approxValue ψ φ ξ V β t x = ψ t x + ξ t - ∑ k : Fin K, V t k * φ x (β k) := by rfl

@[simp, grind =]
lemma approxValue_apply (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℝ) :
    approxValue ψ φ ξ V β t x = ψ t x + ξ t - ∑ k : Fin K, V t k * φ x (β k) := by rfl

lemma approxValue_zero_basis (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin 0 → ℝ) (β : Fin 0 → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℝ) :
    approxValue ψ φ ξ V β t x = ψ t x + ξ t := by
  simp [approxValue]

/-- Discrete-state evaluation `x ↦ approxValue ψ φ ξ V β t (realVec x)` on `ιRes → ℕ`. -/
def discreteApproxValue (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℕ) : ℝ :=
  approxValue ψ φ ξ V β t (realVec x)

lemma discreteApproxValue_def (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℕ) :
    discreteApproxValue ψ φ ξ V β t x = approxValue ψ φ ξ V β t (realVec x) := by rfl

@[simp, grind =]
lemma discreteApproxValue_apply (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℕ) :
    discreteApproxValue ψ φ ξ V β t x =
      ψ t (realVec x) + ξ t - ∑ k : Fin K, V t k * φ (realVec x) (β k) := by rfl

/-- Affine Approximation baseline `\eqref{AA}` (`Working_paper_version.tex`, line 846):
`ψ_t(x) = θ_t + ∑_{i=1}^I W_{t,i} x_i`. -/
def affineApprox [Fintype ιRes] (θ : Fin τ → ℝ) (W : Fin τ → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℝ) : ℝ :=
  θ t + ∑ i : ιRes, W t i * x i

lemma affineApprox_def [Fintype ιRes] (θ : Fin τ → ℝ) (W : Fin τ → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℝ) :
    affineApprox θ W t x = θ t + ∑ i : ιRes, W t i * x i := by rfl

@[simp, grind =]
lemma affineApprox_apply [Fintype ιRes] (θ : Fin τ → ℝ) (W : Fin τ → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℝ) :
    affineApprox θ W t x = θ t + ∑ i : ιRes, W t i * x i := by rfl

/-- Opportunity cost of accepting product `j` at `(t, x)` under `(NLA)` (`0` at `t = τ`). -/
def nlaOpportunityCost (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℕ) (j : ιProd) : ℝ :=
  if h : t.val + 1 < τ then
    let tNext : Fin τ := ⟨t.val + 1, h⟩
    let xAfter : ιRes → ℝ := realVec x - N.colVec j
    (ψ tNext (realVec x) - ψ tNext xAfter) -
      ∑ k : Fin K, V tNext k * (φ (realVec x) (β k) - φ xAfter (β k))
  else
    0

lemma nlaOpportunityCost_def (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℕ) (j : ιProd) :
    nlaOpportunityCost N ψ φ V β t x j =
      if h : t.val + 1 < τ then
        (ψ ⟨t.val + 1, h⟩ (realVec x) - ψ ⟨t.val + 1, h⟩ (realVec x - N.colVec j)) -
          ∑ k : Fin K, V ⟨t.val + 1, h⟩ k *
            (φ (realVec x) (β k) - φ (realVec x - N.colVec j) (β k))
      else 0 := by rfl

@[simp]
lemma nlaOpportunityCost_of_lt (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    {t : Fin τ} (h : t.val + 1 < τ) (x : ιRes → ℕ) (j : ιProd) :
    nlaOpportunityCost N ψ φ V β t x j =
      (ψ ⟨t.val + 1, h⟩ (realVec x) - ψ ⟨t.val + 1, h⟩ (realVec x - N.colVec j)) -
        ∑ k : Fin K, V ⟨t.val + 1, h⟩ k *
          (φ (realVec x) (β k) - φ (realVec x - N.colVec j) (β k)) := by
  simp [nlaOpportunityCost, h]

@[simp]
lemma nlaOpportunityCost_of_not_lt (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    {t : Fin τ} (h : ¬ (t.val + 1 < τ)) (x : ιRes → ℕ) (j : ιProd) :
    nlaOpportunityCost N ψ φ V β t x j = 0 := by
  simp [nlaOpportunityCost, h]

/-- Greedy policy `u_{t,j}(x) ∈ {0, 1}` induced by substituting `\eqref{NLA}` into the right-hand
side of `\eqref{OE}` (`\eqref{policy}`, `Working_paper_version.tex`, lines 390–396). -/
noncomputable def nlaPolicy (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℕ) (j : ιProd) : ℕ := by
  classical
  exact if (∀ i, N.consumption i j ≤ x i) ∧ nlaOpportunityCost N ψ φ V β t x j ≤ N.fare j
    then 1 else 0

lemma nlaPolicy_eq_one_iff (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℕ) (j : ιProd) :
    nlaPolicy N ψ φ V β t x j = 1 ↔
      (∀ i, N.consumption i j ≤ x i) ∧ nlaOpportunityCost N ψ φ V β t x j ≤ N.fare j := by
  classical
  simp [nlaPolicy]

lemma nlaPolicy_eq_zero_iff (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℕ) (j : ιProd) :
    nlaPolicy N ψ φ V β t x j = 0 ↔
      ¬ ((∀ i, N.consumption i j ≤ x i) ∧ nlaOpportunityCost N ψ φ V β t x j ≤ N.fare j) := by
  classical
  simp [nlaPolicy]

/-- Objective `ψ_1(c) + ξ_1 - ∑_{k=1}^K V_{1,k} φ(c; β_k)` of the Approximate Program `\eqref{AP}`
(`Working_paper_version.tex`, line 415). -/
def apObj [NeZero τ] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) : ℝ :=
  discreteApproxValue ψ φ ξ V β 0 N.cap

lemma apObj_def [NeZero τ] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) :
    apObj N ψ φ ξ V β = discreteApproxValue ψ φ ξ V β 0 N.cap := by rfl

@[simp, grind =]
lemma apObj_apply [NeZero τ] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) :
    apObj N ψ φ ξ V β =
      ψ 0 (realVec N.cap) + ξ 0 - ∑ k : Fin K, V 0 k * φ (realVec N.cap) (β k) := by rfl

/-- Constraint slack of `\eqref{AP}` at `(t, x, u)` — equal to the objective of row-generation
subproblem `\eqref{subproblem_t_primal}` for `t < τ` and `\eqref{subproblem_Tau_primal}` for
`t = τ` (`Working_paper_version.tex`, lines 568–575). -/
def apSlack [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℕ) (u : ιProd → ℕ) : ℝ :=
  discreteApproxValue ψ φ ξ V β t x -
    N.bellmanRHS (discreteApproxValue ψ φ ξ V β) t x u

lemma apSlack_def [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℕ) (u : ιProd → ℕ) :
    apSlack N ψ φ ξ V β t x u =
      discreteApproxValue ψ φ ξ V β t x -
        N.bellmanRHS (discreteApproxValue ψ φ ξ V β) t x u := by rfl

/-- Continuous-argument counterpart of `apSlack` on `(x, u) ∈ ℝ^I × ℝ^J` for the continuous
relaxations of `\eqref{subproblem_t_primal}` and `\eqref{subproblem_Tau_primal}` (Proposition 4). -/
def relaxedAPSlack [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℝ) (u : ιProd → ℝ) : ℝ :=
  if h : t.val + 1 < τ then
    let tNext : Fin τ := ⟨t.val + 1, h⟩
    approxValue ψ φ ξ V β t x -
      ((∑ j, N.arrivalProb t j *
          (N.fare j * u j + approxValue ψ φ ξ V β tNext (x - u j • N.colVec j))) +
        N.noArrivalProb t * approxValue ψ φ ξ V β tNext x)
  else
    approxValue ψ φ ξ V β t x - ∑ j, N.arrivalProb t j * N.fare j * u j

lemma relaxedAPSlack_def [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (x : ιRes → ℝ) (u : ιProd → ℝ) :
    relaxedAPSlack N ψ φ ξ V β t x u =
      if h : t.val + 1 < τ then
        approxValue ψ φ ξ V β t x -
          ((∑ j, N.arrivalProb t j *
              (N.fare j * u j +
                approxValue ψ φ ξ V β ⟨t.val + 1, h⟩ (x - u j • N.colVec j))) +
            N.noArrivalProb t * approxValue ψ φ ξ V β ⟨t.val + 1, h⟩ x)
      else
        approxValue ψ φ ξ V β t x - ∑ j, N.arrivalProb t j * N.fare j * u j := by rfl

lemma apSlack_eq_relaxedAPSlack [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) {x : ιRes → ℕ} {u : ιProd → ℕ}
    (hu : ∀ i j, u j * N.consumption i j ≤ x i) :
    apSlack N ψ φ ξ V β t x u = relaxedAPSlack N ψ φ ξ V β t (realVec x) (realVec u) := by
  simp only [apSlack, relaxedAPSlack, discreteApproxValue_def, NRMNetwork.bellmanRHS_def]
  split_ifs with h
  · congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [N.realVec_postSaleState hu j, realVec_apply]
  · simp only [realVec_apply]

/-- Feasibility for the Row-Generation Master Problem over constraint subsets
`B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ))` (`Working_paper_version.tex`, Section 4.1). -/
def IsRestrictedAPFeasible [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) : Prop :=
  ∀ t : Fin τ, ∀ p ∈ B t, 0 ≤ apSlack N ψ φ ξ V β t p.1 p.2

lemma isRestrictedAPFeasible_def [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) :
    IsRestrictedAPFeasible N B ψ φ ξ V β =
      ∀ t : Fin τ, ∀ p ∈ B t, 0 ≤ apSlack N ψ φ ξ V β t p.1 p.2 := by rfl

@[simp, grind =]
lemma isRestrictedAPFeasible_iff [Fintype ιProd] {N : NRMNetwork ιRes ιProd τ}
    {B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ))}
    {ψ : Fin τ → (ιRes → ℝ) → ℝ} {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    {ξ : Fin τ → ℝ} {V : Fin τ → Fin K → ℝ} {β : Fin K → ιRes → ℝ} :
    IsRestrictedAPFeasible N B ψ φ ξ V β ↔
      ∀ t : Fin τ, ∀ p ∈ B t, 0 ≤ apSlack N ψ φ ξ V β t p.1 p.2 := by rfl

/-- Feasibility for the full Approximate Program `\eqref{AP}` across all `p ∈ N.feasiblePairs t`. -/
def IsAPFeasible [Fintype ιRes] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) : Prop :=
  IsRestrictedAPFeasible N N.feasiblePairs ψ φ ξ V β

lemma isAPFeasible_def [Fintype ιRes] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) :
    IsAPFeasible N ψ φ ξ V β = IsRestrictedAPFeasible N N.feasiblePairs ψ φ ξ V β := by rfl

@[simp, grind =]
lemma isAPFeasible_iff [Fintype ιRes] [Fintype ιProd] {N : NRMNetwork ιRes ιProd τ}
    {ψ : Fin τ → (ιRes → ℝ) → ℝ} {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    {ξ : Fin τ → ℝ} {V : Fin τ → Fin K → ℝ} {β : Fin K → ιRes → ℝ} :
    IsAPFeasible N ψ φ ξ V β ↔
      ∀ t : Fin τ, ∀ p ∈ N.feasiblePairs t, 0 ≤ apSlack N ψ φ ξ V β t p.1 p.2 := by rfl

lemma isAPFeasible_iff_isLPFeasible [Fintype ιRes] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) :
    IsAPFeasible N ψ φ ξ V β ↔ N.IsLPFeasible (discreteApproxValue ψ φ ξ V β) := by
  simp only [isAPFeasible_iff, NRMNetwork.isLPFeasible_iff, apSlack, sub_nonneg]

/-- Primal optimality for *linearized* `\eqref{AP}` with fixed basis parameters `β_1, ..., β_K`
(`Working_paper_version.tex`, Section 3.4, line 431). -/
def IsLinearizedAPOptimal [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (β : Fin K → ιRes → ℝ) (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) : Prop :=
  IsAPFeasible N ψ φ ξ V β ∧
    ∀ (ξ' : Fin τ → ℝ) (V' : Fin τ → Fin K → ℝ),
      IsAPFeasible N ψ φ ξ' V' β → apObj N ψ φ ξ V β ≤ apObj N ψ φ ξ' V' β

lemma isLinearizedAPOptimal_def [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (β : Fin K → ιRes → ℝ) (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) :
    IsLinearizedAPOptimal N ψ φ β ξ V =
      (IsAPFeasible N ψ φ ξ V β ∧
        ∀ ξ' V', IsAPFeasible N ψ φ ξ' V' β → apObj N ψ φ ξ V β ≤ apObj N ψ φ ξ' V' β) := by rfl

@[simp, grind =]
lemma isLinearizedAPOptimal_iff [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ}
    {ψ : Fin τ → (ιRes → ℝ) → ℝ} {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    {β : Fin K → ιRes → ℝ} {ξ : Fin τ → ℝ} {V : Fin τ → Fin K → ℝ} :
    IsLinearizedAPOptimal N ψ φ β ξ V ↔
      IsAPFeasible N ψ φ ξ V β ∧
        ∀ ξ' V', IsAPFeasible N ψ φ ξ' V' β → apObj N ψ φ ξ V β ≤ apObj N ψ φ ξ' V' β := by rfl

/-- Componentwise state-monotonicity slack
`W_{t,i} + ∑_{k=1}^K V_{t,k} (φ(x; β_k) - φ(x^{+i}; β_k))` for continuous states `x ∈ ℝ^I`
(`\eqref{constraint_extra}`, `Working_paper_version.tex`, line 705). -/
noncomputable def monoSlack (W : Fin τ → ιRes → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (i : ιRes) (x : ιRes → ℝ) : ℝ :=
  W t i + ∑ k : Fin K, V t k * (φ x (β k) - φ (unitStepReal i x) (β k))

lemma monoSlack_def (W : Fin τ → ιRes → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (i : ιRes) (x : ιRes → ℝ) :
    monoSlack W φ V β t i x =
      W t i + ∑ k : Fin K, V t k * (φ x (β k) - φ (unitStepReal i x) (β k)) := by rfl

/-- Feasibility for the monotonicity-tightened master problem
`\eqref{AP} + \eqref{constraint_extra}` over row subsets `B` and monotonicity subsets `Bmu`
(`Working_paper_version.tex`, lines 705–716). -/
def IsTightenedAPFeasible [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ)))
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (W : Fin τ → ιRes → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) : Prop :=
  IsRestrictedAPFeasible N B ψ φ ξ V β ∧
    ∀ t : Fin τ, ∀ q ∈ Bmu t, 0 ≤ monoSlack W φ V β t q.1 (realVec q.2)

lemma isTightenedAPFeasible_def [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ)))
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (W : Fin τ → ιRes → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) :
    IsTightenedAPFeasible N B Bmu ψ W φ ξ V β =
      (IsRestrictedAPFeasible N B ψ φ ξ V β ∧
        ∀ t : Fin τ, ∀ q ∈ Bmu t, 0 ≤ monoSlack W φ V β t q.1 (realVec q.2)) := by rfl

@[simp, grind =]
lemma isTightenedAPFeasible_iff [Fintype ιProd] {N : NRMNetwork ιRes ιProd τ}
    {B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ))}
    {Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ))}
    {ψ : Fin τ → (ιRes → ℝ) → ℝ} {W : Fin τ → ιRes → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    {ξ : Fin τ → ℝ} {V : Fin τ → Fin K → ℝ} {β : Fin K → ιRes → ℝ} :
    IsTightenedAPFeasible N B Bmu ψ W φ ξ V β ↔
      IsRestrictedAPFeasible N B ψ φ ξ V β ∧
        ∀ t : Fin τ, ∀ q ∈ Bmu t, 0 ≤ monoSlack W φ V β t q.1 (realVec q.2) := by rfl

/-- Under the Affine Approximation baseline `affineApprox θ W`, the discrete marginal value gain
from adding one unit of resource `i` equals `monoSlack W φ V β t i (realVec x)`
(`\eqref{constraint_extra}`, `Working_paper_version.tex`, lines 701–706). -/
theorem discreteApproxValue_affineApprox_unitStep_sub [Fintype ιRes]
    (θ : Fin τ → ℝ) (W : Fin τ → ιRes → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (i : ιRes) (x : ιRes → ℕ) :
    discreteApproxValue (affineApprox θ W) φ ξ V β t (unitStep i x) -
        discreteApproxValue (affineApprox θ W) φ ξ V β t x =
      monoSlack W φ V β t i (realVec x) := by
  classical
  rw [discreteApproxValue_apply, discreteApproxValue_apply, realVec_unitStep,
    affineApprox_apply, affineApprox_apply, monoSlack_def]
  have hw : (∑ s : ιRes, W t s * unitStepReal i (realVec x) s) -
      ∑ s : ιRes, W t s * realVec x s = W t i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [unitStepReal_self]; ring
    · intro s _ hs; rw [unitStepReal_of_ne hs, sub_self]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hphi : (∑ k : Fin K, V t k * φ (realVec x) (β k)) -
      ∑ k : Fin K, V t k * φ (unitStepReal i (realVec x)) (β k) =
      ∑ k : Fin K, V t k * (φ (realVec x) (β k) - φ (unitStepReal i (realVec x)) (β k)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith [hw, hphi]

/-- Under `affineApprox θ W`, componentwise monotonicity `v_t(x) ≤ v_t(x^{+i})` holds if and only
if `0 ≤ monoSlack W φ V β t i (realVec x)` (`\eqref{constraint_extra}`). -/
theorem discreteApproxValue_affineApprox_le_unitStep_iff [Fintype ιRes]
    (θ : Fin τ → ℝ) (W : Fin τ → ιRes → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ)
    (t : Fin τ) (i : ιRes) (x : ιRes → ℕ) :
    discreteApproxValue (affineApprox θ W) φ ξ V β t x ≤
        discreteApproxValue (affineApprox θ W) φ ξ V β t (unitStep i x) ↔
      0 ≤ monoSlack W φ V β t i (realVec x) := by
  rw [← sub_nonneg, discreteApproxValue_affineApprox_unitStep_sub]

/-- Initial row-generation constraint subsets `\mathcal{B}_t^\lambda` from Section 7.1
(`Working_paper_version.tex`, line 857): `{(c, 0)}` at `t = 1` and `{(c, 0), (0, 0)}` for
`t ≥ 2`. -/
def defaultInitRows [Fintype ιRes] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ) (t : Fin τ) :
    Finset ((ιRes → ℕ) × (ιProd → ℕ)) :=
  if t.val = 0 then {(N.cap, 0)} else {(N.cap, 0), (0, 0)}

/-- Every initial constraint pair in `defaultInitRows N t` belongs to `N.feasiblePairs t`. -/
theorem defaultInitRows_subset_feasiblePairs [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (t : Fin τ) :
    defaultInitRows N t ⊆ N.feasiblePairs t := by
  intro p hp
  simp only [defaultInitRows] at hp
  split_ifs at hp with ht
  · rw [Finset.mem_singleton] at hp
    subst hp
    exact N.cap_zero_mem_feasiblePairs t
  · rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact N.cap_zero_mem_feasiblePairs t
    · refine N.mem_feasiblePairs_iff.mpr ⟨?_, N.isFeasibleAction_zero 0⟩
      rw [N.stateSpace_of_pos (Nat.pos_of_ne_zero ht)]
      exact N.zero_mem_stateGrid

/-- The initial full-capacity no-sale pair `(N.cap, 0)` belongs to `defaultInitRows N t` at every
period `t`. -/
theorem cap_zero_mem_defaultInitRows [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (t : Fin τ) :
    (N.cap, (0 : ιProd → ℕ)) ∈ defaultInitRows N t := by
  simp only [defaultInitRows]
  split_ifs <;> simp

end Approximation

end Papers.arxiv_2502_16830
