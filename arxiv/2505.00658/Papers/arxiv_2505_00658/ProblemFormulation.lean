module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Saif, Shahrokh Valaee, "RIS
   Partitioning and User Clustering for Resilient Non-Orthogonal Multiple Access UAV Networks",
   arXiv:2505.00658 (v1), https://arxiv.org/abs/2505.00658v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2505_00658.ChannelMoments
public import Papers.arxiv_2505_00658.GraphLaplacian
public import Papers.arxiv_2505_00658.LinearSumAssignment
public import Papers.arxiv_2505_00658.SystemModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Joint Connectivity Optimization Problems and Alternating Convergence (`arXiv:2505.00658v1`)

This module formalizes the mixed-integer nonlinear optimization problems $\mathcal{P}$,
$\mathcal{P}^{\mathrm{sum}}$, and $\mathcal{P}^{\mathrm{sum}}_1$, constraints
$\mathrm{C}_1$–$\mathrm{C}_9$, concrete `approxSINR`-wired joint feasibility and algebraic
connectivity objectives, existence of globally optimal binary clustering assignments for
$\mathcal{P}^{\mathrm{sum}}_1$, and the alternating optimization convergence criterion from
Sections III-C, III-D, and IV of Mohammed Saif and Shahrokh Valaee, *"RIS Partitioning and User
Clustering for Resilient Non-Orthogonal Multiple Access UAV Networks"* (`arXiv:2505.00658v1`), in
Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_00658.ConstraintC1`–`Papers.arxiv_2505_00658.ConstraintC9`,
  `Papers.arxiv_2505_00658.IsFeasibleClusteringSubproblem`,
  `Papers.arxiv_2505_00658.IsFeasibleJointProblem`: constraints $\mathrm{C}_1$–$\mathrm{C}_9$ and
  feasibility predicates for the joint problem $\mathcal{P}$ ($\mathcal{P}^{\mathrm{sum}}$) and
  clustering subproblem $\mathcal{P}^{\mathrm{sum}}_1$, with constraint implication theorems and
  multi-round LSA clustering satisfaction theorems.
* `Papers.arxiv_2505_00658.jointConnectivityObjective`,
  `Papers.arxiv_2505_00658.clusterApproxSINRWeight`,
  `Papers.arxiv_2505_00658.IsFeasibleJointProblemApprox`,
  `Papers.arxiv_2505_00658.jointApproxConnectivityObjective`: algebraic connectivity objective
  $\lambda_2(\mathbf{L}_{\mathrm{mod}}(\mathbf{Z}, \mathbf{X}, \boldsymbol{\alpha}))$, its concrete
  instantiation with `approxSINR` link weights, connectivity gain over
  $\lambda_2(\mathbf{L}_{\mathrm{org}})$, and monotonicity with respect to RIS-aided link SINRs.
* `Papers.arxiv_2505_00658.exists_optimal_clusteringSubproblem`: existence of a globally optimal
  binary assignment pair $(\mathbf{Z}^*, \mathbf{X}^*)$ maximizing `jointConnectivityObjective`
  over all binary feasible solutions of $\mathcal{P}^{\mathrm{sum}}_1$.
* `Papers.arxiv_2505_00658.HasConvergedConnectivity`,
  `Papers.arxiv_2505_00658.exists_hasConvergedConnectivity_of_mono_bddAbove`: iterative
  alternating optimization stopping criterion $|\lambda_{2,t} - \lambda_{2,t-1}| < \delta$ and
  finite-step termination for bounded monotone connectivity sequences.

## Source correspondence

* Section III-C (, , lines 519–543): `ConstraintC1`–`ConstraintC9`,
  `IsFeasibleJointProblem`, `IsFeasibleJointProblemApprox`, `constraintC2_implies_constraintC3`,
  `constraintC4_implies_constraintC5_of_card_le`, `constraintC5_of_sum_uav_le_one`,
  `constraintC6_of_sum_uav_le_one`, `multiRoundNOMA_Z_satisfies_constraintC1`,
  `multiRoundNOMA_Z_satisfies_constraintC2`, `multiRoundNOMA_Z_satisfies_constraintC3`.
* Section III-D (, , , Algorithm 1 ,
  lines 545–608): `jointConnectivityObjective`, `clusterApproxSINRWeight`,
  `jointApproxConnectivityObjective`, `algebraicConnectivity_le_jointConnectivityObjective`,
  `algebraicConnectivity_le_jointApproxConnectivityObjective`,
  `jointConnectivityObjective_mono_sinr`, `HasConvergedConnectivity`,
  `hasConvergedConnectivity_self`, `exists_hasConvergedConnectivity_of_mono_bddAbove`.
* Section IV (, Subproblem $\mathcal{P}^{\mathrm{sum}}_1$, lines 611–621):
  `IsFeasibleClusteringSubproblem`, `exists_optimal_clusteringSubproblem`.

## Statement Discrepancies and Repairs

None in Sections III-C or III-D; minor index notation conventions in `arXiv:2505.00658v1` (line 520
writing $\mathrm{UAV}_k$ for $\mathrm{UAV}_a$, line 534 reusing dummy summation index $u$ in the
outer quantifier where $a \in \mathcal{A}$ is the free UAV index, and line 536 writing $x^{(r)}_k$
for $x^{(r)}_a$) are resolved directly in `ConstraintC8` and `ConstraintC9`.
-/

public section

namespace Papers.arxiv_2505_00658

open scoped BigOperators

/-! ### Section III-C: Joint Optimization Constraints $\mathrm{C}_1$–$\mathrm{C}_9$ -/

/-- Constraint $\mathrm{C}_1$: every transmitting UE $u \in \mathcal{U}_t$ is assigned to at most
one RIS ($\sum_{r \in \mathcal{R}} z^{(r)}_u \le 1$). -/
def ConstraintC1 {ρ V : Type*} (R_set : Finset ρ) (U_t : Finset V) (Z : ρ → V → ℝ) : Prop :=
  ∀ u ∈ U_t, ∑ r ∈ R_set, Z r u ≤ 1
/-- Definitional unfolding of `ConstraintC1`. -/
theorem constraintC1_def {ρ V : Type*} (R_set : Finset ρ) (U_t : Finset V) (Z : ρ → V → ℝ) :
    ConstraintC1 R_set U_t Z = (∀ u ∈ U_t, ∑ r ∈ R_set, Z r u ≤ 1) := by rfl
/-- Equivalence characterization of `ConstraintC1`. -/
@[simp]
theorem constraintC1_iff {ρ V : Type*} (R_set : Finset ρ) (U_t : Finset V) (Z : ρ → V → ℝ) :
    ConstraintC1 R_set U_t Z ↔ ∀ u ∈ U_t, ∑ r ∈ R_set, Z r u ≤ 1 := Iff.rfl

/-- Constraint $\mathrm{C}_2$: every RIS $r \in \mathcal{R}$ serves at most $U_r$ transmitting UEs
($\sum_{u \in \mathcal{U}_t} z^{(r)}_u \le U_r$). -/
def ConstraintC2 {ρ V : Type*} (R_set : Finset ρ) (U_t : Finset V) (U_r : ℕ)
    (Z : ρ → V → ℝ) : Prop :=
  ∀ r ∈ R_set, ∑ u ∈ U_t, Z r u ≤ (U_r : ℝ)
/-- Definitional unfolding of `ConstraintC2`. -/
theorem constraintC2_def {ρ V : Type*} (R_set : Finset ρ) (U_t : Finset V) (U_r : ℕ)
    (Z : ρ → V → ℝ) :
    ConstraintC2 R_set U_t U_r Z = (∀ r ∈ R_set, ∑ u ∈ U_t, Z r u ≤ (U_r : ℝ)) := by rfl
/-- Equivalence characterization of `ConstraintC2`. -/
@[simp]
theorem constraintC2_iff {ρ V : Type*} (R_set : Finset ρ) (U_t : Finset V) (U_r : ℕ)
    (Z : ρ → V → ℝ) :
    ConstraintC2 R_set U_t U_r Z ↔ ∀ r ∈ R_set, ∑ u ∈ U_t, Z r u ≤ (U_r : ℝ) := Iff.rfl

/-- Constraint $\mathrm{C}_3$: the total number of UE-RIS links across all RISs and transmitting
UEs is at most $U_r |\mathcal{R}|$
($\sum_{r \in \mathcal{R}} \sum_{u \in \mathcal{U}_t} z^{(r)}_u \le U_r |\mathcal{R}|$). -/
def ConstraintC3 {ρ V : Type*} (R_set : Finset ρ) (U_t : Finset V) (U_r : ℕ)
    (Z : ρ → V → ℝ) : Prop :=
  ∑ r ∈ R_set, ∑ u ∈ U_t, Z r u ≤ (U_r : ℝ) * (R_set.card : ℝ)
/-- Definitional unfolding of `ConstraintC3`. -/
theorem constraintC3_def {ρ V : Type*} (R_set : Finset ρ) (U_t : Finset V) (U_r : ℕ)
    (Z : ρ → V → ℝ) :
    ConstraintC3 R_set U_t U_r Z =
      (∑ r ∈ R_set, ∑ u ∈ U_t, Z r u ≤ (U_r : ℝ) * (R_set.card : ℝ)) := by rfl
/-- Equivalence characterization of `ConstraintC3`. -/
@[simp]
theorem constraintC3_iff {ρ V : Type*} (R_set : Finset ρ) (U_t : Finset V) (U_r : ℕ)
    (Z : ρ → V → ℝ) :
    ConstraintC3 R_set U_t U_r Z ↔
      ∑ r ∈ R_set, ∑ u ∈ U_t, Z r u ≤ (U_r : ℝ) * (R_set.card : ℝ) := Iff.rfl

/-- Constraint $\mathrm{C}_4$: every UAV $a \in \mathcal{A}$ is associated with at most one RIS
($\sum_{r \in \mathcal{R}} x^{(r)}_a \le 1$). -/
def ConstraintC4 {ρ V : Type*} (R_set : Finset ρ) (A_set : Finset V) (X : ρ → V → ℝ) : Prop :=
  ∀ a ∈ A_set, ∑ r ∈ R_set, X r a ≤ 1
/-- Definitional unfolding of `ConstraintC4`. -/
theorem constraintC4_def {ρ V : Type*} (R_set : Finset ρ) (A_set : Finset V) (X : ρ → V → ℝ) :
    ConstraintC4 R_set A_set X = (∀ a ∈ A_set, ∑ r ∈ R_set, X r a ≤ 1) := by rfl
/-- Equivalence characterization of `ConstraintC4`. -/
@[simp]
theorem constraintC4_iff {ρ V : Type*} (R_set : Finset ρ) (A_set : Finset V) (X : ρ → V → ℝ) :
    ConstraintC4 R_set A_set X ↔ ∀ a ∈ A_set, ∑ r ∈ R_set, X r a ≤ 1 := Iff.rfl

/-- Constraint $\mathrm{C}_5$: at most $|\mathcal{R}|$ RIS-UAV links are created across the network
($\sum_{r \in \mathcal{R}} \sum_{a \in \mathcal{A}} x^{(r)}_a \le |\mathcal{R}|$). -/
def ConstraintC5 {ρ V : Type*} (R_set : Finset ρ) (A_set : Finset V) (X : ρ → V → ℝ) : Prop :=
  ∑ r ∈ R_set, ∑ a ∈ A_set, X r a ≤ (R_set.card : ℝ)
/-- Definitional unfolding of `ConstraintC5`. -/
theorem constraintC5_def {ρ V : Type*} (R_set : Finset ρ) (A_set : Finset V) (X : ρ → V → ℝ) :
    ConstraintC5 R_set A_set X = (∑ r ∈ R_set, ∑ a ∈ A_set, X r a ≤ (R_set.card : ℝ)) := by rfl
/-- Equivalence characterization of `ConstraintC5`. -/
@[simp]
theorem constraintC5_iff {ρ V : Type*} (R_set : Finset ρ) (A_set : Finset V) (X : ρ → V → ℝ) :
    ConstraintC5 R_set A_set X ↔ ∑ r ∈ R_set, ∑ a ∈ A_set, X r a ≤ (R_set.card : ℝ) := Iff.rfl

/-- Constraint $\mathrm{C}_6$: for every RIS $r \in \mathcal{R}$ and UE $u \in \mathcal{U}_r$, at
most one complete UE-RIS-UAV path is created
($\sum_{a \in \mathcal{A}} x^{(r)}_a z^{(r)}_u \le 1$). -/
def ConstraintC6 {ρ V : Type*} (R_set : Finset ρ) (U_set : ρ → Finset V) (A_set : Finset V)
    (Z X : ρ → V → ℝ) : Prop :=
  ∀ r ∈ R_set, ∀ u ∈ U_set r, ∑ a ∈ A_set, X r a * Z r u ≤ 1
/-- Definitional unfolding of `ConstraintC6`. -/
theorem constraintC6_def {ρ V : Type*} (R_set : Finset ρ) (U_set : ρ → Finset V)
    (A_set : Finset V) (Z X : ρ → V → ℝ) :
    ConstraintC6 R_set U_set A_set Z X =
      (∀ r ∈ R_set, ∀ u ∈ U_set r, ∑ a ∈ A_set, X r a * Z r u ≤ 1) := by rfl
/-- Equivalence characterization of `ConstraintC6`. -/
@[simp]
theorem constraintC6_iff {ρ V : Type*} (R_set : Finset ρ) (U_set : ρ → Finset V)
    (A_set : Finset V) (Z X : ρ → V → ℝ) :
    ConstraintC6 R_set U_set A_set Z X ↔
      ∀ r ∈ R_set, ∀ u ∈ U_set r, ∑ a ∈ A_set, X r a * Z r u ≤ 1 := Iff.rfl

/-- Constraint $\mathrm{C}_7$: quality-of-service (QoS) SINR constraint weighted by the UAV node
reliability $C_a = \lambda_2(\mathcal{G}_{\mathrm{org}}^{-a})$, requiring
$\gamma^{(r)}_{u,a} \ge C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}}$ on every active UE-RIS-UAV link
($z^{(r)}_u x^{(r)}_a = 1$). -/
def ConstraintC7 {ρ V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℝ)
    (R_set : Finset ρ) (U_set : ρ → Finset V) (A_set : Finset V)
    (Z X : ρ → V → ℝ) (γ : ρ → V → V → ℝ) (γ_th : ℝ) : Prop :=
  ∀ r ∈ R_set, ∀ a ∈ A_set, ∀ u ∈ U_set r,
    Z r u * X r a = 1 → nodeReliability W a * γ_th ≤ γ r u a
/-- Definitional unfolding of `ConstraintC7`. -/
theorem constraintC7_def {ρ V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℝ)
    (R_set : Finset ρ) (U_set : ρ → Finset V) (A_set : Finset V)
    (Z X : ρ → V → ℝ) (γ : ρ → V → V → ℝ) (γ_th : ℝ) :
    ConstraintC7 W R_set U_set A_set Z X γ γ_th =
      (∀ r ∈ R_set, ∀ a ∈ A_set, ∀ u ∈ U_set r,
        Z r u * X r a = 1 → nodeReliability W a * γ_th ≤ γ r u a) := by rfl
/-- Equivalence characterization of `ConstraintC7`. -/
@[simp]
theorem constraintC7_iff {ρ V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℝ)
    (R_set : Finset ρ) (U_set : ρ → Finset V) (A_set : Finset V)
    (Z X : ρ → V → ℝ) (γ : ρ → V → V → ℝ) (γ_th : ℝ) :
    ConstraintC7 W R_set U_set A_set Z X γ γ_th ↔
      ∀ r ∈ R_set, ∀ a ∈ A_set, ∀ u ∈ U_set r,
        Z r u * X r a = 1 → nodeReliability W a * γ_th ≤ γ r u a := Iff.rfl

/-- Constraint $\mathrm{C}_8$: the total RIS partition fraction allocated across all UEs in cluster
$\mathcal{U}_r$ does not exceed unity
($\sum_{u \in \mathcal{U}_r} \alpha^a_{u,r} z^{(r)}_u x^{(r)}_a \le 1$). -/
def ConstraintC8 {ρ V : Type*} (R_set : Finset ρ) (U_set : ρ → Finset V) (A_set : Finset V)
    (Z X : ρ → V → ℝ) (α : ρ → V → V → ℝ) : Prop :=
  ∀ r ∈ R_set, ∀ a ∈ A_set, ∑ u ∈ U_set r, α r a u * Z r u * X r a ≤ 1
/-- Definitional unfolding of `ConstraintC8`. -/
theorem constraintC8_def {ρ V : Type*} (R_set : Finset ρ) (U_set : ρ → Finset V)
    (A_set : Finset V) (Z X : ρ → V → ℝ) (α : ρ → V → V → ℝ) :
    ConstraintC8 R_set U_set A_set Z X α =
      (∀ r ∈ R_set, ∀ a ∈ A_set, ∑ u ∈ U_set r, α r a u * Z r u * X r a ≤ 1) := by rfl
/-- Equivalence characterization of `ConstraintC8`. -/
@[simp]
theorem constraintC8_iff {ρ V : Type*} (R_set : Finset ρ) (U_set : ρ → Finset V)
    (A_set : Finset V) (Z X : ρ → V → ℝ) (α : ρ → V → V → ℝ) :
    ConstraintC8 R_set U_set A_set Z X α ↔
      ∀ r ∈ R_set, ∀ a ∈ A_set, ∑ u ∈ U_set r, α r a u * Z r u * X r a ≤ 1 := Iff.rfl

/-- Constraint $\mathrm{C}_9$: variable domain constraints $0 \le \alpha^a_{u,r} \le 1$ and binary
integrality $x^{(r)}_a \in \{0, 1\}$, $z^{(r)}_u \in \{0, 1\}$. -/
def ConstraintC9 {ρ V : Type*} (R_set : Finset ρ) (U_set : ρ → Finset V) (A_set : Finset V)
    (Z X : ρ → V → ℝ) (α : ρ → V → V → ℝ) : Prop :=
  (∀ r ∈ R_set, ∀ a ∈ A_set, ∀ u ∈ U_set r, 0 ≤ α r a u ∧ α r a u ≤ 1) ∧
    (∀ r ∈ R_set, ∀ a ∈ A_set, X r a = 0 ∨ X r a = 1) ∧
    (∀ r ∈ R_set, ∀ u ∈ U_set r, Z r u = 0 ∨ Z r u = 1)
/-- Definitional unfolding of `ConstraintC9`. -/
theorem constraintC9_def {ρ V : Type*} (R_set : Finset ρ) (U_set : ρ → Finset V)
    (A_set : Finset V) (Z X : ρ → V → ℝ) (α : ρ → V → V → ℝ) :
    ConstraintC9 R_set U_set A_set Z X α =
      ((∀ r ∈ R_set, ∀ a ∈ A_set, ∀ u ∈ U_set r, 0 ≤ α r a u ∧ α r a u ≤ 1) ∧
        (∀ r ∈ R_set, ∀ a ∈ A_set, X r a = 0 ∨ X r a = 1) ∧
        (∀ r ∈ R_set, ∀ u ∈ U_set r, Z r u = 0 ∨ Z r u = 1)) := by rfl
/-- Equivalence characterization of `ConstraintC9`. -/
@[simp]
theorem constraintC9_iff {ρ V : Type*} (R_set : Finset ρ) (U_set : ρ → Finset V)
    (A_set : Finset V) (Z X : ρ → V → ℝ) (α : ρ → V → V → ℝ) :
    ConstraintC9 R_set U_set A_set Z X α ↔
      (∀ r ∈ R_set, ∀ a ∈ A_set, ∀ u ∈ U_set r, 0 ≤ α r a u ∧ α r a u ≤ 1) ∧
        (∀ r ∈ R_set, ∀ a ∈ A_set, X r a = 0 ∨ X r a = 1) ∧
        (∀ r ∈ R_set, ∀ u ∈ U_set r, Z r u = 0 ∨ Z r u = 1) := Iff.rfl

/-- Feasibility predicate for the UE-RIS-UAV clustering subproblem $\mathcal{P}^{\mathrm{sum}}_1$
comprising constraints $\mathrm{C}_1$–$\mathrm{C}_7$. -/
def IsFeasibleClusteringSubproblem {ρ V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (R_set : Finset ρ) (U_t : Finset V) (U_set : ρ → Finset V)
    (A_set : Finset V) (U_r : ℕ) (Z X : ρ → V → ℝ) (γ : ρ → V → V → ℝ) (γ_th : ℝ) : Prop :=
  ConstraintC1 R_set U_t Z ∧ ConstraintC2 R_set U_t U_r Z ∧ ConstraintC3 R_set U_t U_r Z ∧
    ConstraintC4 R_set A_set X ∧ ConstraintC5 R_set A_set X ∧
    ConstraintC6 R_set U_set A_set Z X ∧ ConstraintC7 W R_set U_set A_set Z X γ γ_th
/-- Definitional unfolding of `IsFeasibleClusteringSubproblem`. -/
theorem isFeasibleClusteringSubproblem_def {ρ V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (R_set : Finset ρ) (U_t : Finset V) (U_set : ρ → Finset V)
    (A_set : Finset V) (U_r : ℕ) (Z X : ρ → V → ℝ) (γ : ρ → V → V → ℝ) (γ_th : ℝ) :
    IsFeasibleClusteringSubproblem W R_set U_t U_set A_set U_r Z X γ γ_th =
      (ConstraintC1 R_set U_t Z ∧ ConstraintC2 R_set U_t U_r Z ∧ ConstraintC3 R_set U_t U_r Z ∧
        ConstraintC4 R_set A_set X ∧ ConstraintC5 R_set A_set X ∧
        ConstraintC6 R_set U_set A_set Z X ∧ ConstraintC7 W R_set U_set A_set Z X γ γ_th) := by rfl
/-- Equivalence characterization of `IsFeasibleClusteringSubproblem`. -/
@[simp]
theorem isFeasibleClusteringSubproblem_iff {ρ V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (R_set : Finset ρ) (U_t : Finset V) (U_set : ρ → Finset V)
    (A_set : Finset V) (U_r : ℕ) (Z X : ρ → V → ℝ) (γ : ρ → V → V → ℝ) (γ_th : ℝ) :
    IsFeasibleClusteringSubproblem W R_set U_t U_set A_set U_r Z X γ γ_th ↔
      ConstraintC1 R_set U_t Z ∧ ConstraintC2 R_set U_t U_r Z ∧ ConstraintC3 R_set U_t U_r Z ∧
        ConstraintC4 R_set A_set X ∧ ConstraintC5 R_set A_set X ∧
        ConstraintC6 R_set U_set A_set Z X ∧ ConstraintC7 W R_set U_set A_set Z X γ γ_th := Iff.rfl

/-- Feasibility predicate for the full joint optimization problem $\mathcal{P}$ (and
$\mathcal{P}^{\mathrm{sum}}$) comprising all nine constraints $\mathrm{C}_1$–$\mathrm{C}_9$. -/
def IsFeasibleJointProblem {ρ V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (R_set : Finset ρ) (U_t : Finset V) (U_set : ρ → Finset V)
    (A_set : Finset V) (U_r : ℕ) (Z X : ρ → V → ℝ) (α γ : ρ → V → V → ℝ) (γ_th : ℝ) : Prop :=
  IsFeasibleClusteringSubproblem W R_set U_t U_set A_set U_r Z X γ γ_th ∧
    ConstraintC8 R_set U_set A_set Z X α ∧ ConstraintC9 R_set U_set A_set Z X α
/-- Definitional unfolding of `IsFeasibleJointProblem`. -/
theorem isFeasibleJointProblem_def {ρ V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (R_set : Finset ρ) (U_t : Finset V) (U_set : ρ → Finset V)
    (A_set : Finset V) (U_r : ℕ) (Z X : ρ → V → ℝ) (α γ : ρ → V → V → ℝ) (γ_th : ℝ) :
    IsFeasibleJointProblem W R_set U_t U_set A_set U_r Z X α γ γ_th =
      (IsFeasibleClusteringSubproblem W R_set U_t U_set A_set U_r Z X γ γ_th ∧
        ConstraintC8 R_set U_set A_set Z X α ∧ ConstraintC9 R_set U_set A_set Z X α) := by rfl
/-- Equivalence characterization of `IsFeasibleJointProblem`. -/
@[simp]
theorem isFeasibleJointProblem_iff {ρ V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (R_set : Finset ρ) (U_t : Finset V) (U_set : ρ → Finset V)
    (A_set : Finset V) (U_r : ℕ) (Z X : ρ → V → ℝ) (α γ : ρ → V → V → ℝ) (γ_th : ℝ) :
    IsFeasibleJointProblem W R_set U_t U_set A_set U_r Z X α γ γ_th ↔
      IsFeasibleClusteringSubproblem W R_set U_t U_set A_set U_r Z X γ γ_th ∧
        ConstraintC8 R_set U_set A_set Z X α ∧ ConstraintC9 R_set U_set A_set Z X α := Iff.rfl

/-- Every feasible solution of the full joint problem $\mathcal{P}$ satisfies the constraints
$\mathrm{C}_1$–$\mathrm{C}_7$ of the clustering subproblem $\mathcal{P}^{\mathrm{sum}}_1$. -/
theorem IsFeasibleJointProblem.isFeasibleClusteringSubproblem
    {ρ V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {R_set : Finset ρ} {U_t : Finset V} {U_set : ρ → Finset V}
    {A_set : Finset V} {U_r : ℕ} {Z X : ρ → V → ℝ} {α γ : ρ → V → V → ℝ} {γ_th : ℝ}
    (h : IsFeasibleJointProblem W R_set U_t U_set A_set U_r Z X α γ γ_th) :
    IsFeasibleClusteringSubproblem W R_set U_t U_set A_set U_r Z X γ γ_th := h.1

/-- Constraint $\mathrm{C}_2$ summed across all RISs $r \in \mathcal{R}$ automatically implies
constraint $\mathrm{C}_3$ ($\sum_{r \in \mathcal{R}} \sum_{u \in \mathcal{U}_t} z^{(r)}_u \le
U_r |\mathcal{R}|$). -/
theorem constraintC2_implies_constraintC3 {ρ V : Type*}
    {R_set : Finset ρ} {U_t : Finset V} {U_r : ℕ} {Z : ρ → V → ℝ}
    (hC2 : ConstraintC2 R_set U_t U_r Z) :
    ConstraintC3 R_set U_t U_r Z := by
  rw [constraintC3_iff]
  calc ∑ r ∈ R_set, ∑ u ∈ U_t, Z r u
      ≤ ∑ _r ∈ R_set, (U_r : ℝ) := Finset.sum_le_sum hC2
    _ = (U_r : ℝ) * (R_set.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- When $|\mathcal{A}| \le |\mathcal{R}|$, constraint $\mathrm{C}_4$ ($\sum_{r \in \mathcal{R}}
x^{(r)}_a \le 1$ for all $a \in \mathcal{A}$) implies constraint $\mathrm{C}_5$
($\sum_{r \in \mathcal{R}} \sum_{a \in \mathcal{A}} x^{(r)}_a \le |\mathcal{R}|$). -/
theorem constraintC4_implies_constraintC5_of_card_le {ρ V : Type*}
    {R_set : Finset ρ} {A_set : Finset V} {X : ρ → V → ℝ}
    (hC4 : ConstraintC4 R_set A_set X) (hcard : A_set.card ≤ R_set.card) :
    ConstraintC5 R_set A_set X := by
  rw [constraintC5_iff, Finset.sum_comm]
  calc ∑ a ∈ A_set, ∑ r ∈ R_set, X r a
      ≤ ∑ _a ∈ A_set, (1 : ℝ) := Finset.sum_le_sum hC4
    _ = (A_set.card : ℝ) := by simp
    _ ≤ (R_set.card : ℝ) := Nat.cast_le.mpr hcard

/-- When each RIS cluster is associated with at most one UAV ($\sum_{a \in \mathcal{A}} x^{(r)}_a
\le 1$ for all $r \in \mathcal{R}$), constraint $\mathrm{C}_5$ holds regardless of the number of
UAVs $|\mathcal{A}|$. -/
theorem constraintC5_of_sum_uav_le_one {ρ V : Type*}
    {R_set : Finset ρ} {A_set : Finset V} {X : ρ → V → ℝ}
    (hX : ∀ r ∈ R_set, ∑ a ∈ A_set, X r a ≤ 1) :
    ConstraintC5 R_set A_set X := by
  rw [constraintC5_iff]
  calc ∑ r ∈ R_set, ∑ a ∈ A_set, X r a
      ≤ ∑ _r ∈ R_set, (1 : ℝ) := Finset.sum_le_sum hX
    _ = (R_set.card : ℝ) := by simp

/-- When each RIS cluster is associated with at most one UAV ($\sum_{a \in \mathcal{A}} x^{(r)}_a
\le 1$), $X \ge 0$, and $z^{(r)}_u \le 1$, constraint $\mathrm{C}_6$ holds automatically. -/
theorem constraintC6_of_sum_uav_le_one {ρ V : Type*}
    {R_set : Finset ρ} {U_set : ρ → Finset V} {A_set : Finset V} {Z X : ρ → V → ℝ}
    (hX_sum : ∀ r ∈ R_set, ∑ a ∈ A_set, X r a ≤ 1)
    (hX_nonneg : ∀ r ∈ R_set, ∀ a ∈ A_set, 0 ≤ X r a)
    (hZ_le : ∀ r ∈ R_set, ∀ u ∈ U_set r, Z r u ≤ 1) :
    ConstraintC6 R_set U_set A_set Z X := by
  intro r hr u hu
  calc ∑ a ∈ A_set, X r a * Z r u
      ≤ ∑ a ∈ A_set, X r a * 1 :=
        Finset.sum_le_sum fun a ha ↦
          mul_le_mul_of_nonneg_left (hZ_le r hr u hu) (hX_nonneg r hr a ha)
    _ = ∑ a ∈ A_set, X r a := by simp
    _ ≤ 1 := hX_sum r hr

/-- The multi-round LSA NOMA assignment matrix `multiRoundNOMA_Z` satisfies `ConstraintC1` under
pairwise disjoint per-round candidate UE pools. -/
theorem multiRoundNOMA_Z_satisfies_constraintC1 {ρ V : Type*} [Fintype ρ] [DecidableEq V]
    {U_r : ℕ} (U_t : Finset V) (I : Fin U_r → Finset V)
    (hDisj : ∀ i j : Fin U_r, i ≠ j → Disjoint (I i) (I j))
    (σ : (i : Fin U_r) → (ρ ≃ I i)) :
    ConstraintC1 Finset.univ U_t (multiRoundNOMA_Z I σ) :=
  fun u _ ↦ sum_ris_multiRoundNOMA_Z_le_one I hDisj σ u

/-- The multi-round LSA NOMA assignment matrix `multiRoundNOMA_Z` satisfies `ConstraintC2` over the
full UE set. -/
theorem multiRoundNOMA_Z_satisfies_constraintC2 {ρ V : Type*} [Fintype V] [DecidableEq V]
    {U_r : ℕ} (R_set : Finset ρ) (I : Fin U_r → Finset V)
    (σ : (i : Fin U_r) → (ρ ≃ I i)) :
    ConstraintC2 R_set Finset.univ U_r (multiRoundNOMA_Z I σ) :=
  fun r _ ↦ le_of_eq (sum_ue_multiRoundNOMA_Z I σ r)

/-- The multi-round LSA NOMA assignment matrix `multiRoundNOMA_Z` satisfies `ConstraintC3` over the
full UE set. -/
theorem multiRoundNOMA_Z_satisfies_constraintC3 {ρ V : Type*} [Fintype V] [DecidableEq V]
    {U_r : ℕ} (R_set : Finset ρ) (I : Fin U_r → Finset V)
    (σ : (i : Fin U_r) → (ρ ≃ I i)) :
    ConstraintC3 R_set Finset.univ U_r (multiRoundNOMA_Z I σ) :=
  constraintC2_implies_constraintC3 (multiRoundNOMA_Z_satisfies_constraintC2 R_set I σ)

/-! ### Section III-D & IV: Joint Connectivity Objective, Subproblem $\mathcal{P}^{\mathrm{sum}}_1$,
and Alternating Convergence -/

/-- Network algebraic connectivity objective
$\lambda_2(\mathbf{L}_{\mathrm{mod}}(\mathbf{Z}, \mathbf{X}, \boldsymbol{\alpha}))$ of the joint
optimization problems $\mathcal{P}$ and $\mathcal{P}^{\mathrm{sum}}$, where the weight of each added
$\mathrm{UE}_u \xrightarrow{\mathrm{RIS}_r} \mathrm{UAV}_a$ link is $\omega^o_{u,a} =
\gamma^{(r)}_{u,a}$. -/
noncomputable def jointConnectivityObjective {V ρ : Type*} [Fintype V] [DecidableEq V]
    (L_org : Matrix V V ℝ) (R_set : Finset ρ) (U_set : ρ → Finset V) (A_set : Finset V)
    (Z X : ρ → V → ℝ) (γ : ρ → V → V → ℝ) : ℝ :=
  algebraicConnectivity (modifiedLaplacian L_org R_set U_set A_set Z X γ)
/-- Definitional unfolding of `jointConnectivityObjective`. -/
theorem jointConnectivityObjective_def {V ρ : Type*} [Fintype V] [DecidableEq V]
    (L_org : Matrix V V ℝ) (R_set : Finset ρ) (U_set : ρ → Finset V) (A_set : Finset V)
    (Z X : ρ → V → ℝ) (γ : ρ → V → V → ℝ) :
    jointConnectivityObjective L_org R_set U_set A_set Z X γ =
      algebraicConnectivity (modifiedLaplacian L_org R_set U_set A_set Z X γ) := by rfl

/-- Adding RIS-assisted links with nonnegative assignment indicators $Z, X \ge 0$ and nonnegative
link SINRs $\gamma \ge 0$ ensures that the joint objective is at least the original network
algebraic connectivity $\lambda_2(\mathbf{L}_{\mathrm{org}})$. -/
theorem algebraicConnectivity_le_jointConnectivityObjective
    {V ρ : Type*} [Fintype V] [DecidableEq V] {L_org : Matrix V V ℝ}
    (hcard : 2 ≤ Fintype.card V)
    (hBdd : BddBelow (laplacianQuadraticForm L_org '' FiedlerSphere V))
    (R_set : Finset ρ) (U_set : ρ → Finset V) (A_set : Finset V)
    {Z X : ρ → V → ℝ} {γ : ρ → V → V → ℝ}
    (hZ : ∀ r ∈ R_set, ∀ u ∈ U_set r, 0 ≤ Z r u)
    (hX : ∀ r ∈ R_set, ∀ a ∈ A_set, 0 ≤ X r a)
    (hγ : ∀ r ∈ R_set, ∀ a ∈ A_set, ∀ u ∈ U_set r, 0 ≤ γ r u a) :
    algebraicConnectivity L_org ≤
      jointConnectivityObjective L_org R_set U_set A_set Z X γ :=
  algebraicConnectivity_le_modifiedLaplacian hcard hBdd R_set U_set A_set hZ hX hγ

/-- Pointwise increasing the SINRs $\gamma^{(r)}_{u,a}$ of the RIS-aided links monotonically
increases the network algebraic connectivity objective `jointConnectivityObjective`. -/
theorem jointConnectivityObjective_mono_sinr
    {V ρ : Type*} [Fintype V] [DecidableEq V] {L_org : Matrix V V ℝ}
    (hcard : 2 ≤ Fintype.card V)
    (hBdd : BddBelow (laplacianQuadraticForm L_org '' FiedlerSphere V))
    (R_set : Finset ρ) (U_set : ρ → Finset V) (A_set : Finset V)
    {Z X : ρ → V → ℝ} {γ₁ γ₂ : ρ → V → V → ℝ}
    (hZ : ∀ r ∈ R_set, ∀ u ∈ U_set r, 0 ≤ Z r u)
    (hX : ∀ r ∈ R_set, ∀ a ∈ A_set, 0 ≤ X r a)
    (hγ₁ : ∀ r ∈ R_set, ∀ a ∈ A_set, ∀ u ∈ U_set r, 0 ≤ γ₁ r u a)
    (hγ_le : ∀ r ∈ R_set, ∀ a ∈ A_set, ∀ u ∈ U_set r, γ₁ r u a ≤ γ₂ r u a) :
    jointConnectivityObjective L_org R_set U_set A_set Z X γ₁ ≤
      jointConnectivityObjective L_org R_set U_set A_set Z X γ₂ :=
  algebraicConnectivity_modifiedLaplacian_mono_weights
    hcard hBdd R_set U_set A_set hZ hX hγ₁ hγ_le

/-- Concrete RIS-aided link weight map $\omega^o_{u,a} = \gamma^{(r)}_{u,a}(\boldsymbol{\alpha}_r)$
wired directly to `approxSINR` on cluster $\mathcal{U}_r$. -/
noncomputable def clusterApproxSINRWeight {ρ V : Type*} [DecidableEq V]
    (U_set : ρ → Finset V) (γ_tilde : V → V → ℝ) (γ_hat : ρ → V → V → ℝ)
    (K : ℕ) (m : ℝ) (α : ρ → V → V → ℝ) (r : ρ) (u a : V) : ℝ :=
  approxSINR (U_set r) (fun u' ↦ γ_tilde u' a) (fun u' ↦ γ_hat r u' a) K m (α r a) u
/-- Definitional unfolding of `clusterApproxSINRWeight`. -/
theorem clusterApproxSINRWeight_def {ρ V : Type*} [DecidableEq V]
    (U_set : ρ → Finset V) (γ_tilde : V → V → ℝ) (γ_hat : ρ → V → V → ℝ)
    (K : ℕ) (m : ℝ) (α : ρ → V → V → ℝ) (r : ρ) (u a : V) :
    clusterApproxSINRWeight U_set γ_tilde γ_hat K m α r u a =
      approxSINR (U_set r) (fun u' ↦ γ_tilde u' a) (fun u' ↦ γ_hat r u' a) K m (α r a) u := by rfl

/-- Concrete joint problem feasibility predicate `IsFeasibleJointProblemApprox` wired directly to
the moment-approximated SINR `clusterApproxSINRWeight`. -/
def IsFeasibleJointProblemApprox {ρ V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (R_set : Finset ρ) (U_t : Finset V) (U_set : ρ → Finset V)
    (A_set : Finset V) (U_r K : ℕ) (m : ℝ) (γ_tilde : V → V → ℝ)
    (γ_hat : ρ → V → V → ℝ) (Z X : ρ → V → ℝ) (α : ρ → V → V → ℝ) (γ_th : ℝ) : Prop :=
  IsFeasibleJointProblem W R_set U_t U_set A_set U_r Z X α
    (clusterApproxSINRWeight U_set γ_tilde γ_hat K m α) γ_th
/-- Definitional unfolding of `IsFeasibleJointProblemApprox`. -/
theorem isFeasibleJointProblemApprox_def {ρ V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (R_set : Finset ρ) (U_t : Finset V) (U_set : ρ → Finset V)
    (A_set : Finset V) (U_r K : ℕ) (m : ℝ) (γ_tilde : V → V → ℝ)
    (γ_hat : ρ → V → V → ℝ) (Z X : ρ → V → ℝ) (α : ρ → V → V → ℝ) (γ_th : ℝ) :
    IsFeasibleJointProblemApprox W R_set U_t U_set A_set U_r K m γ_tilde γ_hat Z X α γ_th =
      IsFeasibleJointProblem W R_set U_t U_set A_set U_r Z X α
        (clusterApproxSINRWeight U_set γ_tilde γ_hat K m α) γ_th := by rfl

/-- Concrete network algebraic connectivity objective `jointApproxConnectivityObjective` wired
directly to `graphLaplacian W` and `clusterApproxSINRWeight`. -/
noncomputable def jointApproxConnectivityObjective {ρ V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (R_set : Finset ρ) (U_set : ρ → Finset V) (A_set : Finset V)
    (K : ℕ) (m : ℝ) (γ_tilde : V → V → ℝ) (γ_hat : ρ → V → V → ℝ)
    (Z X : ρ → V → ℝ) (α : ρ → V → V → ℝ) : ℝ :=
  jointConnectivityObjective (graphLaplacian W) R_set U_set A_set Z X
    (clusterApproxSINRWeight U_set γ_tilde γ_hat K m α)
/-- Definitional unfolding of `jointApproxConnectivityObjective`. -/
theorem jointApproxConnectivityObjective_def {ρ V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (R_set : Finset ρ) (U_set : ρ → Finset V) (A_set : Finset V)
    (K : ℕ) (m : ℝ) (γ_tilde : V → V → ℝ) (γ_hat : ρ → V → V → ℝ)
    (Z X : ρ → V → ℝ) (α : ρ → V → V → ℝ) :
    jointApproxConnectivityObjective W R_set U_set A_set K m γ_tilde γ_hat Z X α =
      jointConnectivityObjective (graphLaplacian W) R_set U_set A_set Z X
        (clusterApproxSINRWeight U_set γ_tilde γ_hat K m α) := by rfl

/-- Under symmetric nonnegative original edge weights $W$ and nonnegative SNR/moment parameters,
`jointApproxConnectivityObjective` is at least the original network algebraic connectivity
$\lambda_2(\mathbf{L}_{\mathrm{org}})$. -/
theorem algebraicConnectivity_le_jointApproxConnectivityObjective
    {ρ V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hcard : 2 ≤ Fintype.card V)
    (hsymm : ∀ u v : V, W u v = W v u) (hW : ∀ u v : V, 0 ≤ W u v)
    (R_set : Finset ρ) (U_set : ρ → Finset V) (A_set : Finset V)
    (K : ℕ) {m : ℝ} (hm : 0 ≤ m)
    {γ_tilde : V → V → ℝ} {γ_hat : ρ → V → V → ℝ}
    (hγt : ∀ r ∈ R_set, ∀ a ∈ A_set, ∀ u ∈ U_set r, 0 ≤ γ_tilde u a)
    (hγh : ∀ r ∈ R_set, ∀ a ∈ A_set, ∀ u ∈ U_set r, 0 ≤ γ_hat r u a)
    {Z X : ρ → V → ℝ} (α : ρ → V → V → ℝ)
    (hZ : ∀ r ∈ R_set, ∀ u ∈ U_set r, 0 ≤ Z r u)
    (hX : ∀ r ∈ R_set, ∀ a ∈ A_set, 0 ≤ X r a) :
    algebraicConnectivity (graphLaplacian W) ≤
      jointApproxConnectivityObjective W R_set U_set A_set K m γ_tilde γ_hat Z X α := by
  refine algebraicConnectivity_le_jointConnectivityObjective hcard
    (bddBelow_graphLaplacian_fiedlerSphere hsymm hW) R_set U_set A_set hZ hX ?_
  intro r hr a ha u hu
  rw [clusterApproxSINRWeight_def]
  exact approxSINR_nonneg (U_set r) K (α r a) u (hγt r hr a ha u hu) (hγh r hr a ha u hu)
    (fun u' hu' ↦ hγt r hr a ha u' (Finset.mem_of_mem_erase hu'))
    (fun u' hu' ↦ hγh r hr a ha u' (Finset.mem_of_mem_erase hu')) hm

/-- Helper encoding of a Boolean indicator table `ρ → V → Bool` as a $\{0, 1\}$-valued real matrix
`ρ → V → ℝ`. -/
private def boolAssignmentMatrix {ρ V : Type*} (bM : ρ → V → Bool) (r : ρ) (v : V) : ℝ :=
  if bM r v then 1 else 0

private theorem boolAssignmentMatrix_binary {ρ V : Type*}
    (bM : ρ → V → Bool) (r : ρ) (v : V) :
    boolAssignmentMatrix bM r v = 0 ∨ boolAssignmentMatrix bM r v = 1 := by
  unfold boolAssignmentMatrix
  cases bM r v <;> simp

private theorem exists_boolAssignmentMatrix_of_binary {ρ V : Type*} {M : ρ → V → ℝ}
    (hbin : ∀ r v, M r v = 0 ∨ M r v = 1) :
    ∃ bM : ρ → V → Bool, boolAssignmentMatrix bM = M := by
  classical
  refine ⟨fun r v ↦ decide (M r v = 1), ?_⟩
  ext r v
  unfold boolAssignmentMatrix
  rcases hbin r v with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Global optimal solution existence for the combinatorial UE-RIS-UAV clustering subproblem
$\mathcal{P}^{\mathrm{sum}}_1$: whenever at least one binary assignment pair $(\mathbf{Z}_0,
\mathbf{X}_0)$ satisfies `IsFeasibleClusteringSubproblem` ($\mathrm{C}_1$–$\mathrm{C}_7$), there
exists a binary feasible pair $(\mathbf{Z}^*, \mathbf{X}^*)$ maximizing
`jointConnectivityObjective` over all binary feasible pairs. -/
theorem exists_optimal_clusteringSubproblem {ρ V : Type*} [Finite ρ] [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (L_org : Matrix V V ℝ) (R_set : Finset ρ) (U_t : Finset V)
    (U_set : ρ → Finset V) (A_set : Finset V) (U_r : ℕ) (γ : ρ → V → V → ℝ) (γ_th : ℝ)
    (hfeas₀ : ∃ Z₀ X₀ : ρ → V → ℝ,
      (∀ r u, Z₀ r u = 0 ∨ Z₀ r u = 1) ∧
      (∀ r a, X₀ r a = 0 ∨ X₀ r a = 1) ∧
      IsFeasibleClusteringSubproblem W R_set U_t U_set A_set U_r Z₀ X₀ γ γ_th) :
    ∃ Z_star X_star : ρ → V → ℝ,
      (∀ r u, Z_star r u = 0 ∨ Z_star r u = 1) ∧
      (∀ r a, X_star r a = 0 ∨ X_star r a = 1) ∧
      IsFeasibleClusteringSubproblem W R_set U_t U_set A_set U_r Z_star X_star γ γ_th ∧
      ∀ Z X : ρ → V → ℝ,
        (∀ r u, Z r u = 0 ∨ Z r u = 1) →
        (∀ r a, X r a = 0 ∨ X r a = 1) →
        IsFeasibleClusteringSubproblem W R_set U_t U_set A_set U_r Z X γ γ_th →
        jointConnectivityObjective L_org R_set U_set A_set Z X γ ≤
          jointConnectivityObjective L_org R_set U_set A_set Z_star X_star γ := by
  classical
  let _ : Fintype ρ := Fintype.ofFinite ρ
  rcases hfeas₀ with ⟨Z₀, X₀, hZ₀, hX₀, hf₀⟩
  rcases exists_boolAssignmentMatrix_of_binary hZ₀ with ⟨bZ₀, rfl⟩
  rcases exists_boolAssignmentMatrix_of_binary hX₀ with ⟨bX₀, rfl⟩
  let S : Finset ((ρ → V → Bool) × (ρ → V → Bool)) :=
    Finset.univ.filter fun p ↦
      IsFeasibleClusteringSubproblem W R_set U_t U_set A_set U_r
        (boolAssignmentMatrix p.1) (boolAssignmentMatrix p.2) γ γ_th
  have hS_ne : S.Nonempty := ⟨(bZ₀, bX₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀⟩⟩
  obtain ⟨p_star, hp_mem, hp_max⟩ :=
    Finset.exists_max_image S
      (fun p ↦ jointConnectivityObjective L_org R_set U_set A_set
        (boolAssignmentMatrix p.1) (boolAssignmentMatrix p.2) γ) hS_ne
  refine ⟨boolAssignmentMatrix p_star.1, boolAssignmentMatrix p_star.2,
    boolAssignmentMatrix_binary p_star.1, boolAssignmentMatrix_binary p_star.2,
    (Finset.mem_filter.mp hp_mem).2, fun Z X hZ hX hf ↦ ?_⟩
  rcases exists_boolAssignmentMatrix_of_binary hZ with ⟨bZ, rfl⟩
  rcases exists_boolAssignmentMatrix_of_binary hX with ⟨bX, rfl⟩
  exact hp_max (bZ, bX) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)

/-- Convergence stopping criterion $|\lambda_{2,t} - \lambda_{2,t-1}| < \delta$ for the iterative
alternating clustering and RIS partitioning procedure. -/
def HasConvergedConnectivity (lam_curr lam_prev δ : ℝ) : Prop := |lam_curr - lam_prev| < δ
/-- Definitional unfolding of `HasConvergedConnectivity`. -/
theorem hasConvergedConnectivity_def (lam_curr lam_prev δ : ℝ) :
    HasConvergedConnectivity lam_curr lam_prev δ = (|lam_curr - lam_prev| < δ) := by rfl
/-- Equivalence characterization of `HasConvergedConnectivity`. -/
@[simp]
theorem hasConvergedConnectivity_iff (lam_curr lam_prev δ : ℝ) :
    HasConvergedConnectivity lam_curr lam_prev δ ↔ |lam_curr - lam_prev| < δ := Iff.rfl

/-- A stationary connectivity value $\lambda_{2,t} = \lambda_{2,t-1}$ satisfies the convergence
criterion for any positive tolerance $\delta > 0$. -/
theorem hasConvergedConnectivity_self {δ : ℝ} (hδ : 0 < δ) (lam_val : ℝ) :
    HasConvergedConnectivity lam_val lam_val δ := by
  simp [HasConvergedConnectivity, hδ]

/-- Every monotonically nondecreasing sequence of algebraic connectivity values $\lambda_{2,t}$
bounded above by $B$ satisfies the convergence stopping criterion
$|\lambda_{2,t+1} - \lambda_{2,t}| < \delta$ in finitely many iterations for any tolerance
$\delta > 0$. -/
theorem exists_hasConvergedConnectivity_of_mono_bddAbove
    {lam_seq : ℕ → ℝ} {B δ : ℝ} (hmono : Monotone lam_seq)
    (hbdd : ∀ t : ℕ, lam_seq t ≤ B) (hδ : 0 < δ) :
    ∃ t : ℕ, HasConvergedConnectivity (lam_seq (t + 1)) (lam_seq t) δ := by
  by_contra! hnot
  have hstep : ∀ t : ℕ, δ ≤ lam_seq (t + 1) - lam_seq t := fun t ↦ by
    have hge : 0 ≤ lam_seq (t + 1) - lam_seq t := sub_nonneg.mpr (hmono (Nat.le_succ t))
    have habs : δ ≤ |lam_seq (t + 1) - lam_seq t| := by
      simpa [HasConvergedConnectivity] using hnot t
    rwa [abs_of_nonneg hge] at habs
  have hind : ∀ n : ℕ, lam_seq 0 + (n : ℝ) * δ ≤ lam_seq n := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => have hk := hstep k; push_cast; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - lam_seq 0) / δ)
  have hgt : B < lam_seq 0 + (n : ℝ) * δ := by
    have hmul := (div_lt_iff₀ hδ).mp hn
    linarith
  linarith [hind n, hbdd n]

end Papers.arxiv_2505_00658
