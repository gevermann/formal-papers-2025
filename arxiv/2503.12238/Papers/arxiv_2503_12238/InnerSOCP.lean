module

public import PaperLib.LinearAlgebra.Matrix.InverseMMatrix
public import PaperLib.Optimization.Conic.SecondOrderProgram
public import Papers.arxiv_2503_12238.ClassicalCMDP

/-!
# Transition Uncertainty Sets and Inner Second-Order Cone Reformulation

Formalization of polyhedral and second-order cone transition uncertainty sets, the robust
constrained Markov decision process (CMDP) restricted to stationary policies, and the exact inner
second-order cone programming (SOCP) reformulations under positive initial state distributions
and under lower-envelope irreducibility conditions, following Section 3.1, Remark 1, and Appendix A
of V. Varagapriya, *Generalized transition uncertainties in constrained Markov decision processes*
(arXiv:2503.12238).

## Main declarations

- **State slices and transition uncertainty sets**: `stateSlice`, `TransitionUncertaintySet`,
  `TransitionUncertaintySet.IsPolyFeasible`, `TransitionUncertaintySet.IsFeasible`,
  `TransitionUncertaintySet.kernel`, `TransitionUncertaintySet.cmdp`,
  `TransitionUncertaintySet.IsStrictlySOCFeasible`.
- **Robust CMDP problems**: `IsRobustHDFeasible`, `robustHDFeasibleValues`, `robustHDOptVal`,
  `IsRobustStationaryFeasible`, `robustStationaryFeasibleValues`, `robustStationaryOptVal`,
  `robustHDOptVal_le_robustStationaryOptVal`.
- **Inner SOCP reformulation (Lemma 1)**: `policyFlowMatrix`, `InnerSOCPVars`,
  `IsInnerSOCPFeasible`, `toInnerSOCPVars`, `isInnerSOCPFeasible_toInnerSOCPVars`,
  `ofInnerSOCPVars`, `ofInnerSOCPVars_mem_and_eq`,
  `forall_discountedCost_le_iff_forall_innerSOCP_le`, `innerRobustOptVal_eq_innerSOCPOptVal`.
- **Lower-envelope matrix, Remark 1, and alternative inner SOCP (Appendix A Lemma 2)**:
  `TransitionUncertaintySet.minTransitionMatrix`,
  `TransitionUncertaintySet.minTransitionMatrix_nonneg`,
  `TransitionUncertaintySet.minTransitionMatrix_le_stationaryTransitionMatrix`,
  `TransitionUncertaintySet.inv_one_sub_smul_minTransitionMatrix_le`,
  `TransitionUncertaintySet.vecMul_inv_minTransitionMatrix_pos_of_inv_pos`,
  and `isIrreducible_stationaryTransitionMatrix_of_inv_minTransitionMatrix_pos`
  (in `TransitionUncertaintySet`),
  `IsAltInnerSOCPFeasible`, `forall_discountedCost_le_iff_forall_altInnerSOCP_le`,
  `innerRobustOptVal_eq_altInnerSOCPOptVal`.

## Source correspondence

Corresponds to `sn-article.tex`, Section 3
(`\label{Robust CMDP problem}`, lines 257–368) and Appendix A
(`\label{Alternative_equivalence_appendix}`, lines 600–620):
- Robust CMDP `\eqref{robust_cmdp}` (lines 262–265): `IsRobustHDFeasible`,
  `robustHDFeasibleValues`, `robustHDOptVal`.
- Affine transition uncertainty set `\eqref{uncertainty_set_with_p}` and polyhedral-SOCP set
  `\eqref{general_US_combined}` (lines 269–305): `stateSlice`, `TransitionUncertaintySet`,
  `TransitionUncertaintySet.IsFeasible`, `TransitionUncertaintySet.kernel`,
  `TransitionUncertaintySet.cmdp`.
- Robust stationary CMDP `\eqref{robust_cmdp_with_stationary_policy}` (lines 281–293):
  `IsRobustStationaryFeasible`, `robustStationaryFeasibleValues`, `robustStationaryOptVal`,
  `robustHDOptVal_le_robustStationaryOptVal`.
- Positive initial distribution assumption `\label{assumption_positive_gamma}` and inner SOCP
  `\eqref{Inner_opt_with_c_combined}`–`\eqref{equivalent_LP_problem_specific_combined}`
  (`\label{lemma_equivalent_LP_problem_specific_combined}`, lines 313–363): `policyFlowMatrix`,
  `InnerSOCPVars`, `IsInnerSOCPFeasible`, `toInnerSOCPVars`, `ofInnerSOCPVars`,
  `forall_discountedCost_le_iff_forall_innerSOCP_le`, `innerRobustOptVal_eq_innerSOCPOptVal`.
- Lower-envelope matrix $P_{\min}$ and irreducibility remark `\label{irreducibility_remark}`
  (lines 364–368): `TransitionUncertaintySet.minTransitionMatrix`,
  `TransitionUncertaintySet.vecMul_inv_minTransitionMatrix_pos_of_inv_pos`, and
  `TransitionUncertaintySet`'s
  `isIrreducible_stationaryTransitionMatrix_of_inv_minTransitionMatrix_pos`.
- Alternative inner SOCP `\eqref{equivalent_SOCP_problem_specific_combined_alternative_formulation}`
  (`\label{lemma_alternative_equivalent_LP_problem_specific_combined}`, lines 602–620):
  `IsAltInnerSOCPFeasible`, `forall_discountedCost_le_iff_forall_altInnerSOCP_le`,
  `innerRobustOptVal_eq_altInnerSOCPOptVal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Matrix ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2503_12238

/-! ### 1. State-Indexed Slices and Transition Uncertainty Sets -/

section UncertaintySet

/-- State-local slice `u(\cdot \mid s, \cdot)` of a perturbation vector `u` indexed by
`(s, a, s')`. -/
@[expose] def stateSlice {S : Type*} {A : S → Type*}
    (u : ((s : S) × A s) → S → ℝ) (s : S) : A s × S → ℝ :=
  fun as' ↦ u ⟨s, as'.1⟩ as'.2

theorem stateSlice_def {S : Type*} {A : S → Type*}
    (u : ((s : S) × A s) → S → ℝ) (s : S) :
    stateSlice u s = fun as' ↦ u ⟨s, as'.1⟩ as'.2 := rfl

@[simp, grind =] theorem stateSlice_apply {S : Type*} {A : S → Type*}
    (u : ((s : S) × A s) → S → ℝ) (s : S) (as' : A s × S) :
    stateSlice u s as' = u ⟨s, as'.1⟩ as'.2 := rfl

theorem stateSlice_smul_left {S : Type*} {A : S → Type*}
    (w : S → ℝ) (u : ((s : S) × A s) → S → ℝ) (s : S) :
    stateSlice (fun sa s' ↦ w sa.1 * u sa s') s = w s • stateSlice u s := rfl

/-- Polyhedral and second-order cone transition perturbation uncertainty set `\mathfrak{U}` in
`\eqref{uncertainty_set_with_p}`–`\eqref{general_US_combined}` around a nominal transition kernel
`\bar{p}`. -/
@[ext]
structure TransitionUncertaintySet (S : Type*) (A : S → Type*)
    [Fintype S] [∀ s, Fintype (A s)] where
  /-- Polyhedral constraint index type `\ell_p(s)` at each state `s`. -/
  ℓp : S → Type*
  /-- Second-order cone dimension index type `\ell_{sc}(s)` at each state `s`. -/
  ℓsc : S → Type*
  /-- Observed nominal transition probabilities `\bar{p}(s' \mid s, a)`. -/
  pbar : ((s : S) × A s) → S → ℝ
  /-- Nonnegativity of observed transition probabilities. -/
  pbar_nonneg : ∀ sa s', 0 ≤ pbar sa s'
  /-- Row-sum normalization of observed transition probabilities. -/
  pbar_sum : ∀ sa, ∑ s', pbar sa s' = 1
  /-- Polyhedral constraint matrix `B(s)` at each state `s`. -/
  B : ∀ s : S, Matrix (ℓp s) (A s × S) ℝ
  /-- Polyhedral right-hand side vector `b(s)` at each state `s`. -/
  b : ∀ s : S, ℓp s → ℝ
  /-- Second-order cone linear map matrix `M(s)` at each state `s`. -/
  M : ∀ s : S, Matrix (A s × S) (ℓsc s) ℝ
  /-- Second-order cone affine shift vector `m(s)` at each state `s`. -/
  m : ∀ s : S, ℓsc s → ℝ
  /-- Second-order cone scalar linear vector `x(s)` at each state `s`. -/
  x : ∀ s : S, (A s × S) → ℝ
  /-- Second-order cone scalar constant offset `y(s)` at each state `s`. -/
  y : S → ℝ
  /-- Entrywise lower perturbation bounds `\ubar{u}(s' \mid s, a)` in
  `\eqref{uncertainty_set_with_p}`. -/
  uLower : ((s : S) × A s) → S → ℝ
  /-- Entrywise upper perturbation bounds `\bar{u}(s' \mid s, a)` in
  `\eqref{uncertainty_set_with_p}`. -/
  uUpper : ((s : S) × A s) → S → ℝ
  /-- Lower-perturbed probabilities remain nonnegative:
  `0 ≤ \bar{p}(s' \mid s, a) + \ubar{u}(s' \mid s, a)`. -/
  pbar_add_uLower_nonneg : ∀ sa s', 0 ≤ pbar sa s' + uLower sa s'
  /-- Polyhedral constraints `B(s) u(\cdot \mid s, \cdot) ≤ b(s)` imply the box bounds
  `u(s' \mid s, a) ∈ [\ubar{u}(s' \mid s, a), \bar{u}(s' \mid s, a)]`. -/
  box_of_poly : ∀ (u : ((s : S) × A s) → S → ℝ),
    (∀ s : S, B s *ᵥ stateSlice u s ≤ b s) →
    ∀ sa s', uLower sa s' ≤ u sa s' ∧ u sa s' ≤ uUpper sa s'
  /-- Polyhedral constraints `B(s) u(\cdot \mid s, \cdot) ≤ b(s)` imply zero row-sum
  perturbation `\sum_{s' \in S} u(s' \mid s, a) = 0`. -/
  sum_zero_of_poly : ∀ (u : ((s : S) × A s) → S → ℝ),
    (∀ s : S, B s *ᵥ stateSlice u s ≤ b s) →
    ∀ sa, ∑ s', u sa s' = 0

namespace TransitionUncertaintySet

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]

/-- Polyhedral feasibility `B(s) u(\cdot \mid s, \cdot) ≤ b(s)` for all `s ∈ S`. -/
@[expose] def IsPolyFeasible (U : TransitionUncertaintySet S A)
    (u : ((s : S) × A s) → S → ℝ) : Prop :=
  ∀ s : S, U.B s *ᵥ stateSlice u s ≤ U.b s

theorem isPolyFeasible_def (U : TransitionUncertaintySet S A)
    (u : ((s : S) × A s) → S → ℝ) :
    U.IsPolyFeasible u ↔ ∀ s : S, U.B s *ᵥ stateSlice u s ≤ U.b s := Iff.rfl

@[simp, grind =] theorem isPolyFeasible_iff (U : TransitionUncertaintySet S A)
    (u : ((s : S) × A s) → S → ℝ) :
    U.IsPolyFeasible u ↔ ∀ s : S, U.B s *ᵥ stateSlice u s ≤ U.b s := Iff.rfl

/-- Combined polyhedral and second-order cone feasibility `u ∈ \mathfrak{U}` in
`\eqref{general_US_combined}`. -/
@[expose] def IsFeasible (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (u : ((s : S) × A s) → S → ℝ) : Prop :=
  ∀ s : S, U.B s *ᵥ stateSlice u s ≤ U.b s ∧
    ‖WithLp.toLp 2 ((U.M s)ᵀ *ᵥ stateSlice u s + U.m s)‖ ≤ U.x s ⬝ᵥ stateSlice u s + U.y s

theorem isFeasible_def (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (u : ((s : S) × A s) → S → ℝ) :
    U.IsFeasible u ↔ ∀ s : S, U.B s *ᵥ stateSlice u s ≤ U.b s ∧
      ‖WithLp.toLp 2 ((U.M s)ᵀ *ᵥ stateSlice u s + U.m s)‖ ≤ U.x s ⬝ᵥ stateSlice u s + U.y s :=
  Iff.rfl

@[simp, grind =] theorem isFeasible_iff (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (u : ((s : S) × A s) → S → ℝ) :
    U.IsFeasible u ↔ ∀ s : S, U.B s *ᵥ stateSlice u s ≤ U.b s ∧
      ‖WithLp.toLp 2 ((U.M s)ᵀ *ᵥ stateSlice u s + U.m s)‖ ≤ U.x s ⬝ᵥ stateSlice u s + U.y s :=
  Iff.rfl

theorem isPolyFeasible_of_isFeasible {U : TransitionUncertaintySet S A} [∀ s, Fintype (U.ℓsc s)]
    {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u) : U.IsPolyFeasible u :=
  fun s ↦ (hu s).1

theorem uLower_le_of_isFeasible {U : TransitionUncertaintySet S A} [∀ s, Fintype (U.ℓsc s)]
    {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u) (sa : (s : S) × A s) (s' : S) :
    U.uLower sa s' ≤ u sa s' :=
  (U.box_of_poly u (U.isPolyFeasible_of_isFeasible hu) sa s').1

theorem le_uUpper_of_isFeasible {U : TransitionUncertaintySet S A} [∀ s, Fintype (U.ℓsc s)]
    {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u) (sa : (s : S) × A s) (s' : S) :
    u sa s' ≤ U.uUpper sa s' :=
  (U.box_of_poly u (U.isPolyFeasible_of_isFeasible hu) sa s').2

/-- Perturbed transition probability kernel `p = \bar{p} + u` for `u` feasible in `U`. -/
@[expose] def kernel (U : TransitionUncertaintySet S A)
    (u : ((s : S) × A s) → S → ℝ) : ((s : S) × A s) → S → ℝ :=
  fun sa s' ↦ U.pbar sa s' + u sa s'

theorem kernel_def (U : TransitionUncertaintySet S A)
    (u : ((s : S) × A s) → S → ℝ) :
    U.kernel u = fun sa s' ↦ U.pbar sa s' + u sa s' := rfl

@[simp, grind =] theorem kernel_apply (U : TransitionUncertaintySet S A)
    (u : ((s : S) × A s) → S → ℝ) (sa : (s : S) × A s) (s' : S) :
    U.kernel u sa s' = U.pbar sa s' + u sa s' := rfl

theorem kernel_nonneg (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u) (sa : (s : S) × A s) (s' : S) :
    0 ≤ U.kernel u sa s' := by
  have h1 := U.pbar_add_uLower_nonneg sa s'
  have h2 := U.uLower_le_of_isFeasible hu sa s'
  rw [kernel_apply]; linarith

theorem kernel_sum (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u) (sa : (s : S) × A s) :
    ∑ s' : S, U.kernel u sa s' = 1 := by
  simp_rw [kernel_apply, Finset.sum_add_distrib, U.pbar_sum sa,
    U.sum_zero_of_poly u (U.isPolyFeasible_of_isFeasible hu) sa, add_zero]

/-- Instantiated CMDP `M₀` with perturbed transition kernel `U.kernel u` for `U.IsFeasible u`. -/
@[expose] def cmdp {K : Type*} (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (M₀ : ConstrainedMDP S A K) {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u) :
    ConstrainedMDP S A K :=
  M₀.withTransition (U.kernel u) (U.kernel_nonneg hu) (U.kernel_sum hu)

theorem cmdp_def {K : Type*} (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (M₀ : ConstrainedMDP S A K) {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u) :
    U.cmdp M₀ hu = M₀.withTransition (U.kernel u) (U.kernel_nonneg hu) (U.kernel_sum hu) := rfl

@[simp] theorem cmdp_p {K : Type*} (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (M₀ : ConstrainedMDP S A K) {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u) :
    (U.cmdp M₀ hu).p = U.kernel u := rfl

/-- Strict second-order cone feasibility: there exists
`u₀` feasible in `U` satisfying every second-order cone constraint strictly while satisfying
`B(s) u₀(\cdot \mid s, \cdot) ≤ b(s)`. -/
@[expose] def IsStrictlySOCFeasible (U : TransitionUncertaintySet S A)
    [∀ s, Fintype (U.ℓsc s)] : Prop :=
  ∃ u₀ : ((s : S) × A s) → S → ℝ, U.IsFeasible u₀ ∧
    ∀ s : S, ‖WithLp.toLp 2 ((U.M s)ᵀ *ᵥ stateSlice u₀ s + U.m s)‖ <
      U.x s ⬝ᵥ stateSlice u₀ s + U.y s

theorem isStrictlySOCFeasible_def (U : TransitionUncertaintySet S A)
    [∀ s, Fintype (U.ℓsc s)] :
    U.IsStrictlySOCFeasible ↔
      ∃ u₀ : ((s : S) × A s) → S → ℝ, U.IsFeasible u₀ ∧
        ∀ s : S, ‖WithLp.toLp 2 ((U.M s)ᵀ *ᵥ stateSlice u₀ s + U.m s)‖ <
          U.x s ⬝ᵥ stateSlice u₀ s + U.y s := Iff.rfl

@[simp, grind =] theorem isStrictlySOCFeasible_iff (U : TransitionUncertaintySet S A)
    [∀ s, Fintype (U.ℓsc s)] :
    U.IsStrictlySOCFeasible ↔
      ∃ u₀ : ((s : S) × A s) → S → ℝ, U.IsFeasible u₀ ∧
        ∀ s : S, ‖WithLp.toLp 2 ((U.M s)ᵀ *ᵥ stateSlice u₀ s + U.m s)‖ <
          U.x s ⬝ᵥ stateSlice u₀ s + U.y s := Iff.rfl

end TransitionUncertaintySet

end UncertaintySet

/-! ### 2. Robust CMDP Formulations over History-Dependent and Stationary Policies -/

section RobustCMDP

variable {S : Type*} {A : S → Type*} {K : Type*} [Fintype S] [∀ s, Fintype (A s)]

/-- Feasibility of `(z, fh)` for the general history-dependent robust CMDP `\eqref{robust_cmdp}`. -/
@[expose] def IsRobustHDFeasible (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (z : ℝ) (fh : HistoryPolicy S A) : Prop :=
  (∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
    (U.cmdp M₀ hu).objectiveCost fh ≤ z) ∧
  (∀ k : K, ∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
    (U.cmdp M₀ hu).constraintCost fh k ≤ M₀.ξ k)

theorem isRobustHDFeasible_def (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (z : ℝ) (fh : HistoryPolicy S A) :
    IsRobustHDFeasible M₀ U z fh ↔
      (∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
        (U.cmdp M₀ hu).objectiveCost fh ≤ z) ∧
      (∀ k : K, ∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
        (U.cmdp M₀ hu).constraintCost fh k ≤ M₀.ξ k) := Iff.rfl

@[simp, grind =] theorem isRobustHDFeasible_iff (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (z : ℝ) (fh : HistoryPolicy S A) :
    IsRobustHDFeasible M₀ U z fh ↔
      (∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
        (U.cmdp M₀ hu).objectiveCost fh ≤ z) ∧
      (∀ k : K, ∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
        (U.cmdp M₀ hu).constraintCost fh k ≤ M₀.ξ k) := Iff.rfl

/-- Set of achievable worst-case objective bounds for `\eqref{robust_cmdp}`. -/
@[expose] def robustHDFeasibleValues (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)] : Set ℝ :=
  {z | ∃ fh : HistoryPolicy S A, IsRobustHDFeasible M₀ U z fh}

theorem robustHDFeasibleValues_def (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)] :
    robustHDFeasibleValues M₀ U =
      {z | ∃ fh : HistoryPolicy S A, IsRobustHDFeasible M₀ U z fh} := rfl

/-- Extended-real optimal value of the history-dependent robust CMDP `\eqref{robust_cmdp}`. -/
@[expose] def robustHDOptVal (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)] : EReal :=
  ⨅ z ∈ robustHDFeasibleValues M₀ U, (z : EReal)

theorem robustHDOptVal_def (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)] :
    robustHDOptVal M₀ U = ⨅ z ∈ robustHDFeasibleValues M₀ U, (z : EReal) := rfl

/-- Feasibility of `(z, f)` for the stationary robust CMDP
`\eqref{robust_cmdp_with_stationary_policy}`. -/
@[expose] def IsRobustStationaryFeasible (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (z : ℝ) (f : StationaryPolicy S A) : Prop :=
  (∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
    (U.cmdp M₀ hu).objectiveCost f.toHistoryPolicy ≤ z) ∧
  (∀ k : K, ∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
    (U.cmdp M₀ hu).constraintCost f.toHistoryPolicy k ≤ M₀.ξ k)

theorem isRobustStationaryFeasible_def (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (z : ℝ) (f : StationaryPolicy S A) :
    IsRobustStationaryFeasible M₀ U z f ↔
      (∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
        (U.cmdp M₀ hu).objectiveCost f.toHistoryPolicy ≤ z) ∧
      (∀ k : K, ∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
        (U.cmdp M₀ hu).constraintCost f.toHistoryPolicy k ≤ M₀.ξ k) := Iff.rfl

@[simp, grind =] theorem isRobustStationaryFeasible_iff (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (z : ℝ) (f : StationaryPolicy S A) :
    IsRobustStationaryFeasible M₀ U z f ↔
      (∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
        (U.cmdp M₀ hu).objectiveCost f.toHistoryPolicy ≤ z) ∧
      (∀ k : K, ∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
        (U.cmdp M₀ hu).constraintCost f.toHistoryPolicy k ≤ M₀.ξ k) := Iff.rfl

/-- Set of achievable worst-case objective bounds for
`\eqref{robust_cmdp_with_stationary_policy}`. -/
@[expose] def robustStationaryFeasibleValues (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)] : Set ℝ :=
  {z | ∃ f : StationaryPolicy S A, IsRobustStationaryFeasible M₀ U z f}

theorem robustStationaryFeasibleValues_def (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)] :
    robustStationaryFeasibleValues M₀ U =
      {z | ∃ f : StationaryPolicy S A, IsRobustStationaryFeasible M₀ U z f} := rfl

/-- Extended-real optimal value of the stationary robust CMDP
`\eqref{robust_cmdp_with_stationary_policy}`. -/
@[expose] def robustStationaryOptVal (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)] : EReal :=
  ⨅ z ∈ robustStationaryFeasibleValues M₀ U, (z : EReal)

theorem robustStationaryOptVal_def (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)] :
    robustStationaryOptVal M₀ U =
      ⨅ z ∈ robustStationaryFeasibleValues M₀ U, (z : EReal) := rfl

/-- Restricting `\eqref{robust_cmdp}` from history-dependent policies to stationary policies yields
a subset of feasible objective bounds and hence an upper bound on the optimal value. -/
theorem robustHDOptVal_le_robustStationaryOptVal (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)] :
    robustHDOptVal M₀ U ≤ robustStationaryOptVal M₀ U :=
  le_iInf₂ fun z ⟨f, hf⟩ ↦ iInf₂_le z ⟨f.toHistoryPolicy, hf.1, hf.2⟩

end RobustCMDP

/-! ### 3. Policy Flow Matrix and Inner SOCP Reformulation (Lemma 1) -/

section PolicyFlowMatrix

variable {S : Type*} {A : S → Type*} [∀ s, Fintype (A s)]

/-- Policy-induced transition routing matrix `F_f(s)` of dimension `(|A(s)| |S|) × |S|`, whose
`s'`-th column pairs with `z(\cdot \mid s, \cdot)` to give
`\sum_{a \in A(s)} f(s, a) z(s' \mid s, a)`. -/
@[expose] def policyFlowMatrix [DecidableEq S] (f : StationaryPolicy S A) (s : S) :
    Matrix (A s × S) S ℝ :=
  Matrix.of fun as' s' ↦ if s' = as'.2 then f s as'.1 else 0

theorem policyFlowMatrix_def [DecidableEq S] (f : StationaryPolicy S A) (s : S) :
    policyFlowMatrix f s = Matrix.of fun as' s' ↦ if s' = as'.2 then f s as'.1 else 0 := rfl

@[simp, grind =] theorem vecMul_policyFlowMatrix_apply [DecidableEq S] [Fintype S]
    (f : StationaryPolicy S A) (s s' : S) (v : A s × S → ℝ) :
    (v ᵥ* policyFlowMatrix f s) s' = ∑ a : A s, f s a * v (a, s') := by
  rw [vecMul, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [policyFlowMatrix, Matrix.of_apply, mul_ite, mul_zero]
  rw [Finset.sum_eq_single s']
  · simp [mul_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ s') h

end PolicyFlowMatrix

section InnerSOCPDef

/-- Lifted decision variables `(\mathfrak{w}, \mathfrak{z})` for the inner SOCP reformulations
`\eqref{equivalent_LP_problem_specific_combined}` and
`\eqref{equivalent_SOCP_problem_specific_combined_alternative_formulation}`. -/
@[ext]
structure InnerSOCPVars (S : Type*) (A : S → Type*) where
  /-- State-indexed occupation weight vector `\mathfrak{w} = (w(s))_{s \in S}`. -/
  w : S → ℝ
  /-- Lifted perturbation vector `\mathfrak{z} = (z(s' \mid s, a))_{(s, a, s') \in \mathcal{H}}`. -/
  z : ((s : S) × A s) → S → ℝ

/-- Backward conic-to-nonlinear recovery `u(s' \mid s, a) = z(s' \mid s, a) / w(s)` from Lemma 1. -/
@[expose] def ofInnerSOCPVars {S : Type*} {A : S → Type*}
    (wz : InnerSOCPVars S A) : ((s : S) × A s) → S → ℝ :=
  fun sa s' ↦ wz.z sa s' / wz.w sa.1

theorem ofInnerSOCPVars_def {S : Type*} {A : S → Type*} (wz : InnerSOCPVars S A) :
    ofInnerSOCPVars wz = fun sa s' ↦ wz.z sa s' / wz.w sa.1 := rfl

@[simp, grind =] theorem ofInnerSOCPVars_apply {S : Type*} {A : S → Type*}
    (wz : InnerSOCPVars S A) (sa : (s : S) × A s) (s' : S) :
    ofInnerSOCPVars wz sa s' = wz.z sa s' / wz.w sa.1 := rfl

variable {S : Type*} {A : S → Type*} {K : Type*} [Fintype S] [∀ s, Fintype (A s)]

/-- Feasibility of `(\mathfrak{w}, \mathfrak{z})` for the lifted inner SOCP
`\eqref{equivalent_LP_problem_specific_combined}` under Assumption 1 (`\gamma > 0`). -/
@[expose] def IsInnerSOCPFeasible [DecidableEq S] (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (wz : InnerSOCPVars S A) : Prop :=
  (∀ s : S, U.B s *ᵥ stateSlice wz.z s - wz.w s • U.b s ≤ 0) ∧
  (∀ s : S, ‖WithLp.toLp 2 ((U.M s)ᵀ *ᵥ stateSlice wz.z s + wz.w s • U.m s)‖ ≤
    U.x s ⬝ᵥ stateSlice wz.z s + wz.w s * U.y s) ∧
  (∀ s : S, (1 - M₀.α) * M₀.γ s ≤ wz.w s) ∧
  (∀ s' : S,
    (wz.w ᵥ* (1 - M₀.α • stationaryTransitionMatrix U.pbar f)) s' -
      M₀.α * ∑ s : S, ∑ a : A s, f s a * wz.z ⟨s, a⟩ s' = (1 - M₀.α) * M₀.γ s')

theorem isInnerSOCPFeasible_def [DecidableEq S] (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (wz : InnerSOCPVars S A) :
    IsInnerSOCPFeasible M₀ U f wz ↔
      (∀ s : S, U.B s *ᵥ stateSlice wz.z s - wz.w s • U.b s ≤ 0) ∧
      (∀ s : S, ‖WithLp.toLp 2 ((U.M s)ᵀ *ᵥ stateSlice wz.z s + wz.w s • U.m s)‖ ≤
        U.x s ⬝ᵥ stateSlice wz.z s + wz.w s * U.y s) ∧
      (∀ s : S, (1 - M₀.α) * M₀.γ s ≤ wz.w s) ∧
      (∀ s' : S,
        (wz.w ᵥ* (1 - M₀.α • stationaryTransitionMatrix U.pbar f)) s' -
          M₀.α * ∑ s : S, ∑ a : A s, f s a * wz.z ⟨s, a⟩ s' = (1 - M₀.α) * M₀.γ s') :=
  Iff.rfl

@[simp, grind =] theorem isInnerSOCPFeasible_iff [DecidableEq S] (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (wz : InnerSOCPVars S A) :
    IsInnerSOCPFeasible M₀ U f wz ↔
      (∀ s : S, U.B s *ᵥ stateSlice wz.z s - wz.w s • U.b s ≤ 0) ∧
      (∀ s : S, ‖WithLp.toLp 2 ((U.M s)ᵀ *ᵥ stateSlice wz.z s + wz.w s • U.m s)‖ ≤
        U.x s ⬝ᵥ stateSlice wz.z s + wz.w s * U.y s) ∧
      (∀ s : S, (1 - M₀.α) * M₀.γ s ≤ wz.w s) ∧
      (∀ s' : S,
        (wz.w ᵥ* (1 - M₀.α • stationaryTransitionMatrix U.pbar f)) s' -
          M₀.α * ∑ s : S, ∑ a : A s, f s a * wz.z ⟨s, a⟩ s' = (1 - M₀.α) * M₀.γ s') :=
  Iff.rfl

/-- Matrix-vector form of the flow-balance equation `\eqref{flow_balance_constr_specific_combined}`
using `policyFlowMatrix`. -/
theorem flow_balance_eq_vecMul_policyFlowMatrix [DecidableEq S]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A)
    (f : StationaryPolicy S A) (wz : InnerSOCPVars S A) (s' : S) :
    (wz.w ᵥ* (1 - M₀.α • stationaryTransitionMatrix U.pbar f)) s' -
      M₀.α * ∑ s : S, ∑ a : A s, f s a * wz.z ⟨s, a⟩ s' =
    ((wz.w ᵥ* (1 - M₀.α • stationaryTransitionMatrix U.pbar f) -
      M₀.α • ∑ s : S, stateSlice wz.z s ᵥ* policyFlowMatrix f s : S → ℝ)) s' := by
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    vecMul_policyFlowMatrix_apply, stateSlice_apply]

/-- Forward nonlinear-to-conic variable transformation `\eqref{definition_w_c_combined}`–
`\eqref{definition_z_c_combined}` sending `u ∈ U` to `(\mathfrak{w}, \mathfrak{z})`. -/
@[expose] def toInnerSOCPVars [DecidableEq S] (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) {u : ((s : S) × A s) → S → ℝ} (_ : U.IsFeasible u) :
    InnerSOCPVars S A where
  w s := (1 - M₀.α) *
    (M₀.γ ᵥ* (1 - M₀.α • stationaryTransitionMatrix (U.kernel u) f)⁻¹) s
  z sa s' := ((1 - M₀.α) *
    (M₀.γ ᵥ* (1 - M₀.α • stationaryTransitionMatrix (U.kernel u) f)⁻¹) sa.1) * u sa s'

theorem toInnerSOCPVars_w_apply [DecidableEq S] (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u) (s : S) :
    (toInnerSOCPVars M₀ U f hu).w s =
      (1 - M₀.α) * (M₀.γ ᵥ* (1 - M₀.α • stationaryTransitionMatrix (U.kernel u) f)⁻¹) s :=
  rfl

theorem toInnerSOCPVars_z_apply [DecidableEq S] (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u)
    (sa : (s : S) × A s) (s' : S) :
    (toInnerSOCPVars M₀ U f hu).z sa s' = (toInnerSOCPVars M₀ U f hu).w sa.1 * u sa s' :=
  rfl

end InnerSOCPDef

/-! ### 4. Proof of Lemma 1: Inner SOCP Equivalence under Positive Initial Distribution -/

section InnerSOCPProofs

variable {S : Type*} {A : S → Type*} {K : Type*} [Fintype S] [∀ s, Fintype (A s)]

private lemma stationaryTransitionMatrix_kernel_eq_add
    (U : TransitionUncertaintySet S A) (u : ((s : S) × A s) → S → ℝ)
    (f : StationaryPolicy S A) :
    stationaryTransitionMatrix (U.kernel u) f =
      stationaryTransitionMatrix U.pbar f + stationaryTransitionMatrix u f := by
  ext s s'
  simp only [stationaryTransitionMatrix_apply, TransitionUncertaintySet.kernel_apply,
    Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma rowStochastic_stationaryTransitionMatrix_of_kernel [DecidableEq S]
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u) (f : StationaryPolicy S A) :
    stationaryTransitionMatrix (U.kernel u) f ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun s s' ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (f.prob_nonneg s a) (U.kernel_nonneg hu ⟨s, a⟩ s'), fun s ↦ ?_⟩
  simp_rw [stationaryTransitionMatrix_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, U.kernel_sum hu, mul_one, f.sum_prob]

/-- Resolvent lower bound `I ≤ (I - \alpha P_f)^{-1}` for every `U.IsFeasible u` and `f ∈ F_S`. -/
theorem one_le_inv_one_sub_smul_stationaryTransitionMatrix_kernel [DecidableEq S]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u) (f : StationaryPolicy S A) (s s' : S) :
    (1 : Matrix S S ℝ) s s' ≤
      (1 - M₀.α • stationaryTransitionMatrix (U.kernel u) f)⁻¹ s s' := by
  have hsto := rowStochastic_stationaryTransitionMatrix_of_kernel U hu f
  have hsub := Matrix.IsRowSubstochastic.of_mem_rowStochastic hsto
  exact (Matrix.inv_one_sub_smul_mono_of_isRowSubstochastic
    (fun a b ↦ Matrix.nonneg_of_mem_rowStochastic hsto) (fun _ _ ↦ le_rfl)
    hsub M₀.α_pos.le M₀.α_lt_one s s').1

/-- Every feasible perturbation `u` induces `w(s) ≥ (1 - \alpha) \gamma(s)` in
`toInnerSOCPVars`. -/
theorem one_sub_mul_gamma_le_toInnerSOCPVars_w [DecidableEq S]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u) (s : S) :
    (1 - M₀.α) * M₀.γ s ≤ (toInnerSOCPVars M₀ U f hu).w s := by
  rw [toInnerSOCPVars_w_apply]
  refine mul_le_mul_of_nonneg_left ?_ M₀.one_sub_α_pos.le
  let Q := (1 - M₀.α • stationaryTransitionMatrix (U.kernel u) f)⁻¹
  have hQ_nn : ∀ i j, 0 ≤ Q i j := fun i j ↦
    ((by by_cases h : i = j <;> simp [Matrix.one_apply, h] : (0 : ℝ) ≤ (1 : Matrix S S ℝ) i j).trans
      (one_le_inv_one_sub_smul_stationaryTransitionMatrix_kernel M₀ U hu f i j))
  have hdiag : (1 : ℝ) ≤ Q s s := by
    simpa only [Matrix.one_apply_eq] using
      one_le_inv_one_sub_smul_stationaryTransitionMatrix_kernel M₀ U hu f s s
  rw [Matrix.vecMul, dotProduct]
  calc M₀.γ s = M₀.γ s * (1 : ℝ) := (mul_one _).symm
    _ ≤ M₀.γ s * Q s s := mul_le_mul_of_nonneg_left hdiag (M₀.γ_nonneg s)
    _ ≤ ∑ i : S, M₀.γ i * Q i s :=
        Finset.single_le_sum (fun i _ ↦ mul_nonneg (M₀.γ_nonneg i) (hQ_nn i s))
          (Finset.mem_univ s)

/-- Under Assumption 1 (`\gamma > 0`), `toInnerSOCPVars` has strictly positive weights
`w(s) > 0`. -/
theorem toInnerSOCPVars_w_pos_of_gamma_pos [DecidableEq S]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (hγ : ∀ s : S, 0 < M₀.γ s) (f : StationaryPolicy S A)
    {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u) (s : S) :
    0 < (toInnerSOCPVars M₀ U f hu).w s :=
  lt_of_lt_of_le (mul_pos M₀.one_sub_α_pos (hγ s))
    (one_sub_mul_gamma_le_toInnerSOCPVars_w M₀ U f hu s)

/-- Forward direction of Lemma 1: for any `U.IsFeasible u`, `toInnerSOCPVars M₀ U f hu` is feasible
for `\eqref{equivalent_LP_problem_specific_combined}` and achieves the same objective value. -/
theorem isInnerSOCPFeasible_toInnerSOCPVars [DecidableEq S]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u) :
    IsInnerSOCPFeasible M₀ U f (toInnerSOCPVars M₀ U f hu) := by
  let wz := toInnerSOCPVars M₀ U f hu
  have hw_nn : ∀ s : S, 0 ≤ wz.w s := fun s ↦
    (mul_nonneg M₀.one_sub_α_pos.le (M₀.γ_nonneg s)).trans
      (one_sub_mul_gamma_le_toInnerSOCPVars_w M₀ U f hu s)
  refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun s ↦ one_sub_mul_gamma_le_toInnerSOCPVars_w M₀ U f hu s,
    fun s' ↦ ?_⟩
  · have hslice : stateSlice wz.z s = wz.w s • stateSlice u s := rfl
    rw [hslice, Matrix.mulVec_smul, ← smul_sub]
    exact smul_nonpos_of_nonneg_of_nonpos (hw_nn s) (sub_nonpos.mpr (hu s).1)
  · have hslice : stateSlice wz.z s = wz.w s • stateSlice u s := rfl
    rw [hslice, Matrix.mulVec_smul, ← smul_add, dotProduct_smul, smul_eq_mul]
    have hlp : WithLp.toLp 2 (wz.w s • ((U.M s)ᵀ *ᵥ stateSlice u s + U.m s)) =
        wz.w s • WithLp.toLp 2 ((U.M s)ᵀ *ᵥ stateSlice u s + U.m s) := rfl
    rw [hlp, norm_smul, Real.norm_of_nonneg (hw_nn s), ← mul_add]
    exact mul_le_mul_of_nonneg_left (hu s).2 (hw_nn s)
  · let P := stationaryTransitionMatrix (U.kernel u) f
    let Pbar := stationaryTransitionMatrix U.pbar f
    let Pu := stationaryTransitionMatrix u f
    have hP_eq : P = Pbar + Pu := stationaryTransitionMatrix_kernel_eq_add U u f
    have hunit : IsUnit (1 - M₀.α • P) :=
      isUnit_one_sub_smul_stationaryTransitionMatrix (U.cmdp M₀ hu) f
    have hw_vec : wz.w = (1 - M₀.α) • (M₀.γ ᵥ* (1 - M₀.α • P)⁻¹) := rfl
    have hbal : wz.w ᵥ* (1 - M₀.α • P) = (1 - M₀.α) • M₀.γ := by
      rw [hw_vec, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
        Matrix.vecMul_one]
    have hbal_s' := congrFun hbal s'
    have hsplit : (wz.w ᵥ* (1 - M₀.α • P)) s' =
        (wz.w ᵥ* (1 - M₀.α • Pbar)) s' - M₀.α * (wz.w ᵥ* Pu) s' := by
      have hmat : (1 : Matrix S S ℝ) - M₀.α • P = (1 - M₀.α • Pbar) - M₀.α • Pu := by
        rw [hP_eq, smul_add, sub_sub]
      rw [hmat, Matrix.vecMul_sub, Matrix.vecMul_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hPu : (wz.w ᵥ* Pu) s' = ∑ s : S, ∑ a : A s, f s a * wz.z ⟨s, a⟩ s' := by
      rw [Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Pu, stationaryTransitionMatrix_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [wz, toInnerSOCPVars]
      ring
    rw [hsplit, hPu] at hbal_s'
    simpa [Pi.smul_apply, smul_eq_mul] using hbal_s'

/-- Objective value identity for `toInnerSOCPVars`:
`\mathfrak{w}^T c_f = C_\alpha(\gamma, f, \bar{p} + u)`. -/
theorem toInnerSOCPVars_obj_eq [DecidableEq S]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u)
    (cost : ((s : S) × A s) → ℝ) :
    (toInnerSOCPVars M₀ U f hu).w ⬝ᵥ stationaryCostVec f cost =
      (U.cmdp M₀ hu).discountedCost f.toHistoryPolicy cost := by
  rw [ConstrainedMDP.discountedCost_stationary_eq_matrix]
  simp only [toInnerSOCPVars_w_apply, TransitionUncertaintySet.cmdp_def,
    ConstrainedMDP.withTransition_p, ConstrainedMDP.withTransition_γ,
    ConstrainedMDP.withTransition_α, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

private lemma ofInnerSOCPVars_mem_and_eq_aux [DecidableEq S]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (wz : InnerSOCPVars S A)
    (hw_pos : ∀ s : S, 0 < wz.w s)
    (hpoly : ∀ s : S, U.B s *ᵥ stateSlice wz.z s - wz.w s • U.b s ≤ 0)
    (hsoc : ∀ s : S, ‖WithLp.toLp 2 ((U.M s)ᵀ *ᵥ stateSlice wz.z s + wz.w s • U.m s)‖ ≤
      U.x s ⬝ᵥ stateSlice wz.z s + wz.w s * U.y s)
    (hbal : ∀ s' : S,
      (wz.w ᵥ* (1 - M₀.α • stationaryTransitionMatrix U.pbar f)) s' -
        M₀.α * ∑ s : S, ∑ a : A s, f s a * wz.z ⟨s, a⟩ s' = (1 - M₀.α) * M₀.γ s') :
    ∃ hu : U.IsFeasible (ofInnerSOCPVars wz),
      wz.w = (toInnerSOCPVars M₀ U f hu).w ∧
      ∀ cost : ((s : S) × A s) → ℝ,
        wz.w ⬝ᵥ stationaryCostVec f cost =
          (U.cmdp M₀ hu).discountedCost f.toHistoryPolicy cost := by
  have hslice_eq (s : S) : stateSlice wz.z s = wz.w s • stateSlice (ofInnerSOCPVars wz) s := by
    ext ⟨a, s'⟩
    simp only [stateSlice_apply, Pi.smul_apply, smul_eq_mul, ofInnerSOCPVars_apply]
    exact (mul_div_cancel₀ _ (hw_pos s).ne').symm
  have hu_mem : U.IsFeasible (ofInnerSOCPVars wz) := by
    intro s
    refine ⟨?_, ?_⟩
    · have hp := hpoly s
      rw [hslice_eq s, Matrix.mulVec_smul, ← smul_sub] at hp
      intro i
      have hpi := hp i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.sub_apply] at hpi
      have hsub_le : (U.B s *ᵥ stateSlice (ofInnerSOCPVars wz) s) i - U.b s i ≤ 0 :=
        nonpos_of_mul_nonpos_right hpi (hw_pos s)
      exact sub_nonpos.mp hsub_le
    · have hs := hsoc s
      rw [hslice_eq s, Matrix.mulVec_smul, ← smul_add, dotProduct_smul, smul_eq_mul] at hs
      have hlp : WithLp.toLp 2 (wz.w s • ((U.M s)ᵀ *ᵥ stateSlice (ofInnerSOCPVars wz) s + U.m s)) =
          wz.w s • WithLp.toLp 2 ((U.M s)ᵀ *ᵥ stateSlice (ofInnerSOCPVars wz) s + U.m s) := rfl
      rw [hlp, norm_smul, Real.norm_of_nonneg (hw_pos s).le, ← mul_add] at hs
      exact le_of_mul_le_mul_left hs (hw_pos s)
  have hw_eq : wz.w = (toInnerSOCPVars M₀ U f hu_mem).w := by
    let P := stationaryTransitionMatrix (U.kernel (ofInnerSOCPVars wz)) f
    let Pbar := stationaryTransitionMatrix U.pbar f
    let Pu := stationaryTransitionMatrix (ofInnerSOCPVars wz) f
    have hP_eq : P = Pbar + Pu := stationaryTransitionMatrix_kernel_eq_add U _ f
    have hvec : wz.w ᵥ* (1 - M₀.α • P) = (1 - M₀.α) • M₀.γ := by
      ext s'
      have hmat : (1 : Matrix S S ℝ) - M₀.α • P = (1 - M₀.α • Pbar) - M₀.α • Pu := by
        rw [hP_eq, smul_add, sub_sub]
      rw [hmat, Matrix.vecMul_sub, Matrix.vecMul_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hPu : (wz.w ᵥ* Pu) s' = ∑ s : S, ∑ a : A s, f s a * wz.z ⟨s, a⟩ s' := by
        rw [Matrix.vecMul, dotProduct]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [Pu, stationaryTransitionMatrix_apply, ofInnerSOCPVars_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hmul : wz.w s * (f s a * (wz.z ⟨s, a⟩ s' / wz.w s)) =
            f s a * (wz.w s * (wz.z ⟨s, a⟩ s' / wz.w s)) := by ring
        rw [hmul, mul_div_cancel₀ _ (hw_pos s).ne']
      rw [hPu]
      exact hbal s'
    have hunit : IsUnit (1 - M₀.α • P) :=
      isUnit_one_sub_smul_stationaryTransitionMatrix (U.cmdp M₀ hu_mem) f
    calc wz.w = wz.w ᵥ* 1 := (Matrix.vecMul_one wz.w).symm
      _ = wz.w ᵥ* ((1 - M₀.α • P) * (1 - M₀.α • P)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
      _ = (wz.w ᵥ* (1 - M₀.α • P)) ᵥ* (1 - M₀.α • P)⁻¹ := (Matrix.vecMul_vecMul _ _ _).symm
      _ = ((1 - M₀.α) • M₀.γ) ᵥ* (1 - M₀.α • P)⁻¹ := by rw [hvec]
      _ = (1 - M₀.α) • (M₀.γ ᵥ* (1 - M₀.α • P)⁻¹) := Matrix.smul_vecMul _ _ _
  refine ⟨hu_mem, hw_eq, fun cost ↦ ?_⟩
  rw [hw_eq, toInnerSOCPVars_obj_eq]

/-- Reverse mapping: any inner-SOCP feasible `(\mathfrak{w}, \mathfrak{z})` with `\mathfrak{w} > 0`
induces a feasible perturbation `u(s' \mid s, a) = \mathfrak{z}(s, a, s') / \mathfrak{w}(s)` in
`U` with identical stationary occupation vector and discounted cost (`Lemma 1`, line 336). -/
theorem ofInnerSOCPVars_mem_and_eq [DecidableEq S]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (wz : InnerSOCPVars S A)
    (hw_pos : ∀ s : S, 0 < wz.w s) (hwz : IsInnerSOCPFeasible M₀ U f wz) :
    ∃ hu : U.IsFeasible (ofInnerSOCPVars wz),
      wz.w = (toInnerSOCPVars M₀ U f hu).w ∧
      ∀ cost : ((s : S) × A s) → ℝ,
        wz.w ⬝ᵥ stationaryCostVec f cost =
          (U.cmdp M₀ hu).discountedCost f.toHistoryPolicy cost :=
  ofInnerSOCPVars_mem_and_eq_aux M₀ U f wz hw_pos hwz.1 hwz.2.1 hwz.2.2.2

/-- **Lemma 1 (threshold equivalence)**:
under Assumption 1 (`\forall s \in S, \gamma(s) > 0`), for a fixed stationary policy `f`, the inner
worst-case cost bound `\forall u \in U, J_\alpha(\gamma, f, \bar{p} + u) \le z` holds if and only
if the lifted SOCP bound `\mathfrak{w}^T c_f \le z` holds for all feasible
`(\mathfrak{w}, \mathfrak{z})` of `\eqref{equivalent_LP_problem_specific_combined}`. -/
theorem forall_discountedCost_le_iff_forall_innerSOCP_le [DecidableEq S]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (hγ : ∀ s : S, 0 < M₀.γ s) (f : StationaryPolicy S A)
    (cost : ((s : S) × A s) → ℝ) (zVal : ℝ) :
    (∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
      (U.cmdp M₀ hu).discountedCost f.toHistoryPolicy cost ≤ zVal) ↔
    (∀ wz : InnerSOCPVars S A, IsInnerSOCPFeasible M₀ U f wz →
      wz.w ⬝ᵥ stationaryCostVec f cost ≤ zVal) := by
  refine ⟨fun h wz hwz ↦ ?_, fun h u hu ↦ ?_⟩
  · have hw_pos : ∀ s : S, 0 < wz.w s := fun s ↦
      lt_of_lt_of_le (mul_pos M₀.one_sub_α_pos (hγ s)) (hwz.2.2.1 s)
    obtain ⟨hu, _, hobj⟩ := ofInnerSOCPVars_mem_and_eq M₀ U f wz hw_pos hwz
    rw [hobj cost]
    exact h _ hu
  · rw [← toInnerSOCPVars_obj_eq M₀ U f hu cost]
    exact h _ (isInnerSOCPFeasible_toInnerSOCPVars M₀ U f hu)

/-- **Lemma 1 (`EReal` optimal value equality)**: under Assumption 1, the inner worst-case
supremum equals the lifted inner SOCP supremum. -/
theorem innerRobustOptVal_eq_innerSOCPOptVal [DecidableEq S]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (hγ : ∀ s : S, 0 < M₀.γ s) (f : StationaryPolicy S A)
    (cost : ((s : S) × A s) → ℝ) :
    (⨆ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
      (((U.cmdp M₀ hu).discountedCost f.toHistoryPolicy cost : ℝ) : EReal)) =
    ⨆ wz ∈ {wz : InnerSOCPVars S A | IsInnerSOCPFeasible M₀ U f wz},
      ((wz.w ⬝ᵥ stationaryCostVec f cost : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun u hu ↦ ?_) (iSup₂_le fun wz hwz ↦ ?_)
  · rw [← toInnerSOCPVars_obj_eq M₀ U f hu cost]
    exact le_iSup₂_of_le (toInnerSOCPVars M₀ U f hu)
      (isInnerSOCPFeasible_toInnerSOCPVars M₀ U f hu) le_rfl
  · have hw_pos : ∀ s : S, 0 < wz.w s := fun s ↦
      lt_of_lt_of_le (mul_pos M₀.one_sub_α_pos (hγ s)) (hwz.2.2.1 s)
    obtain ⟨hu, _, hobj⟩ := ofInnerSOCPVars_mem_and_eq M₀ U f wz hw_pos hwz
    rw [hobj cost]
    exact le_iSup₂_of_le (ofInnerSOCPVars wz) hu le_rfl

end InnerSOCPProofs

/-! ### 5. Lower-Envelope Matrix `P_min`, Remark 1, and Appendix A Lemma 2 -/

section AlternativeInnerSOCP

variable {S : Type*} {A : S → Type*} {K : Type*}
  [Fintype S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]

/-- Lower-envelope transition matrix `P_{\min}` from Remark 1
with entries
`p_{\min}(s' \mid s) = \min_{a \in A(s)} (\bar{p}(s' \mid s, a) + \ubar{u}(s' \mid s, a))`. -/
@[expose] def TransitionUncertaintySet.minTransitionMatrix
    (U : TransitionUncertaintySet S A) : Matrix S S ℝ :=
  fun s s' ↦ Finset.univ.inf' Finset.univ_nonempty
    fun a : A s ↦ U.pbar ⟨s, a⟩ s' + U.uLower ⟨s, a⟩ s'

theorem TransitionUncertaintySet.minTransitionMatrix_def
    (U : TransitionUncertaintySet S A) :
    U.minTransitionMatrix =
      fun s s' ↦ Finset.univ.inf' Finset.univ_nonempty
        fun a : A s ↦ U.pbar ⟨s, a⟩ s' + U.uLower ⟨s, a⟩ s' := rfl

@[simp, grind =] theorem TransitionUncertaintySet.minTransitionMatrix_apply
    (U : TransitionUncertaintySet S A) (s s' : S) :
    U.minTransitionMatrix s s' =
      Finset.univ.inf' Finset.univ_nonempty
        fun a : A s ↦ U.pbar ⟨s, a⟩ s' + U.uLower ⟨s, a⟩ s' := rfl

theorem TransitionUncertaintySet.minTransitionMatrix_nonneg
    (U : TransitionUncertaintySet S A) (s s' : S) :
    0 ≤ U.minTransitionMatrix s s' := by
  rw [minTransitionMatrix_apply, Finset.le_inf'_iff]
  intro a _
  exact U.pbar_add_uLower_nonneg ⟨s, a⟩ s'

theorem TransitionUncertaintySet.minTransitionMatrix_le_stationaryTransitionMatrix
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u) (f : StationaryPolicy S A) (s s' : S) :
    U.minTransitionMatrix s s' ≤ stationaryTransitionMatrix (U.kernel u) f s s' := by
  rw [stationaryTransitionMatrix_apply]
  calc U.minTransitionMatrix s s'
      = (∑ a : A s, f s a) * U.minTransitionMatrix s s' := by rw [f.sum_prob, one_mul]
    _ = ∑ a : A s, f s a * U.minTransitionMatrix s s' := Finset.sum_mul _ _ _
    _ ≤ ∑ a : A s, f s a * U.kernel u ⟨s, a⟩ s' := by
        refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (f.prob_nonneg s a)
        have hinf : U.minTransitionMatrix s s' ≤ U.pbar ⟨s, a⟩ s' + U.uLower ⟨s, a⟩ s' :=
          Finset.inf'_le _ (Finset.mem_univ a)
        have hbox := U.uLower_le_of_isFeasible hu ⟨s, a⟩ s'
        rw [TransitionUncertaintySet.kernel_apply]
        linarith

/-- Resolvent comparison `(I - \alpha P_{\min})^{-1} \le (I - \alpha P_f)^{-1}` entrywise for
every `U.IsFeasible u` and `f ∈ F_S` (`Appendix A`, line 618). -/
theorem TransitionUncertaintySet.inv_one_sub_smul_minTransitionMatrix_le [DecidableEq S]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u) (f : StationaryPolicy S A) (s s' : S) :
    (1 - M₀.α • U.minTransitionMatrix)⁻¹ s s' ≤
      (1 - M₀.α • stationaryTransitionMatrix (U.kernel u) f)⁻¹ s s' := by
  have hsto := rowStochastic_stationaryTransitionMatrix_of_kernel U hu f
  have hsub := Matrix.IsRowSubstochastic.of_mem_rowStochastic hsto
  exact (Matrix.inv_one_sub_smul_mono_of_isRowSubstochastic
    U.minTransitionMatrix_nonneg
    (U.minTransitionMatrix_le_stationaryTransitionMatrix hu f)
    hsub M₀.α_pos.le M₀.α_lt_one s s').2

/-- **Remark 1 (`\label{irreducibility_remark}`, part 1)**: strict entrywise positivity of
`(I - \alpha P_{\min})^{-1}` implies Assumption 2 (`\gamma^T (I - \alpha P_{\min})^{-1} > 0`). -/
theorem TransitionUncertaintySet.vecMul_inv_minTransitionMatrix_pos_of_inv_pos [DecidableEq S]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A)
    (hpos : ∀ s s' : S, 0 < (1 - M₀.α • U.minTransitionMatrix)⁻¹ s s') (s' : S) :
    0 < (M₀.γ ᵥ* (1 - M₀.α • U.minTransitionMatrix)⁻¹) s' := by
  have hγ_ne : ∃ s₀ : S, 0 < M₀.γ s₀ := by
    by_contra hall
    push Not at hall
    have hsum : ∑ s : S, M₀.γ s ≤ 0 := Finset.sum_nonpos fun s _ ↦ hall s
    linarith [M₀.sum_γ]
  exact Matrix.vecMul_inv_one_sub_smul_pos_of_inv_pos M₀.γ_nonneg hγ_ne hpos s'

namespace TransitionUncertaintySet

/-- **Remark 1 (`\label{irreducibility_remark}`, part 2)**: strict entrywise positivity of
`(I - \alpha P_{\min})^{-1}` implies that the Markov chain transition matrix under every
stationary policy `f` (in particular every stationary deterministic policy) and every `u` feasible
in `U` is irreducible (`Matrix.IsIrreducible`). -/
theorem isIrreducible_stationaryTransitionMatrix_of_inv_minTransitionMatrix_pos
    [DecidableEq S] (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A)
    [∀ s, Fintype (U.ℓsc s)]
    (hpos : ∀ s s' : S, 0 < (1 - M₀.α • U.minTransitionMatrix)⁻¹ s s')
    {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u) (f : StationaryPolicy S A) :
    (stationaryTransitionMatrix (U.kernel u) f).IsIrreducible :=
  Matrix.isIrreducible_of_le_of_inv_one_sub_smul_pos_of_lt_one
    U.minTransitionMatrix_nonneg M₀.α_pos M₀.α_lt_one
    (U.minTransitionMatrix_le_stationaryTransitionMatrix hu f)
    (rowStochastic_stationaryTransitionMatrix_of_kernel U hu f) hpos

end TransitionUncertaintySet

/-- Assumption 2 (`\gamma^T (I - \alpha P_{\min})^{-1} > 0`,
line 603): every state has strictly positive discounted visitation weight under the initial
distribution `\gamma` and lower-envelope transition matrix `P_{\min}`. -/
irreducible_def MinTransitionReachable [DecidableEq S] (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) : Prop :=
  ∀ s' : S, 0 < (M₀.γ ᵥ* (1 - M₀.α • U.minTransitionMatrix)⁻¹) s'

@[simp, grind =] theorem minTransitionReachable_iff [DecidableEq S]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A) :
    MinTransitionReachable M₀ U ↔
      ∀ s' : S, 0 < (M₀.γ ᵥ* (1 - M₀.α • U.minTransitionMatrix)⁻¹) s' := by
  simp [MinTransitionReachable]

/-- Feasibility of `(\mathfrak{w}, \mathfrak{z})` for the alternative inner SOCP
`\eqref{equivalent_SOCP_problem_specific_combined_alternative_formulation}` under Assumption 2
(`\gamma^T (I - \alpha P_{\min})^{-1} > 0`). -/
@[expose] def IsAltInnerSOCPFeasible [DecidableEq S] (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (wz : InnerSOCPVars S A) : Prop :=
  (∀ s : S, U.B s *ᵥ stateSlice wz.z s - wz.w s • U.b s ≤ 0) ∧
  (∀ s : S, ‖WithLp.toLp 2 ((U.M s)ᵀ *ᵥ stateSlice wz.z s + wz.w s • U.m s)‖ ≤
    U.x s ⬝ᵥ stateSlice wz.z s + wz.w s * U.y s) ∧
  (∀ s : S, (1 - M₀.α) * (M₀.γ ᵥ* (1 - M₀.α • U.minTransitionMatrix)⁻¹) s ≤ wz.w s) ∧
  (∀ s' : S,
    (wz.w ᵥ* (1 - M₀.α • stationaryTransitionMatrix U.pbar f)) s' -
      M₀.α * ∑ s : S, ∑ a : A s, f s a * wz.z ⟨s, a⟩ s' = (1 - M₀.α) * M₀.γ s')

theorem isAltInnerSOCPFeasible_def [DecidableEq S] (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (wz : InnerSOCPVars S A) :
    IsAltInnerSOCPFeasible M₀ U f wz ↔
      (∀ s : S, U.B s *ᵥ stateSlice wz.z s - wz.w s • U.b s ≤ 0) ∧
      (∀ s : S, ‖WithLp.toLp 2 ((U.M s)ᵀ *ᵥ stateSlice wz.z s + wz.w s • U.m s)‖ ≤
        U.x s ⬝ᵥ stateSlice wz.z s + wz.w s * U.y s) ∧
      (∀ s : S, (1 - M₀.α) * (M₀.γ ᵥ* (1 - M₀.α • U.minTransitionMatrix)⁻¹) s ≤ wz.w s) ∧
      (∀ s' : S,
        (wz.w ᵥ* (1 - M₀.α • stationaryTransitionMatrix U.pbar f)) s' -
          M₀.α * ∑ s : S, ∑ a : A s, f s a * wz.z ⟨s, a⟩ s' = (1 - M₀.α) * M₀.γ s') :=
  Iff.rfl

@[simp, grind =] theorem isAltInnerSOCPFeasible_iff [DecidableEq S] (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (wz : InnerSOCPVars S A) :
    IsAltInnerSOCPFeasible M₀ U f wz ↔
      (∀ s : S, U.B s *ᵥ stateSlice wz.z s - wz.w s • U.b s ≤ 0) ∧
      (∀ s : S, ‖WithLp.toLp 2 ((U.M s)ᵀ *ᵥ stateSlice wz.z s + wz.w s • U.m s)‖ ≤
        U.x s ⬝ᵥ stateSlice wz.z s + wz.w s * U.y s) ∧
      (∀ s : S, (1 - M₀.α) * (M₀.γ ᵥ* (1 - M₀.α • U.minTransitionMatrix)⁻¹) s ≤ wz.w s) ∧
      (∀ s' : S,
        (wz.w ᵥ* (1 - M₀.α • stationaryTransitionMatrix U.pbar f)) s' -
          M₀.α * ∑ s : S, ∑ a : A s, f s a * wz.z ⟨s, a⟩ s' = (1 - M₀.α) * M₀.γ s') :=
  Iff.rfl

/-- Lower bound `(1 - \alpha)(\gamma^T (I - \alpha P_{\min})^{-1})_s \le w(s)` for
`toInnerSOCPVars M₀ U f hu`. -/
theorem one_sub_mul_vecMul_minTransitionMatrix_le_toInnerSOCPVars_w [DecidableEq S]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u) (s' : S) :
    (1 - M₀.α) * (M₀.γ ᵥ* (1 - M₀.α • U.minTransitionMatrix)⁻¹) s' ≤
      (toInnerSOCPVars M₀ U f hu).w s' := by
  rw [toInnerSOCPVars_w_apply]
  refine mul_le_mul_of_nonneg_left ?_ M₀.one_sub_α_pos.le
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
    (U.inv_one_sub_smul_minTransitionMatrix_le M₀ hu f s s') (M₀.γ_nonneg s)

/-- Forward feasibility of `toInnerSOCPVars` in the alternative inner SOCP
`\eqref{equivalent_SOCP_problem_specific_combined_alternative_formulation}`. -/
theorem isAltInnerSOCPFeasible_toInnerSOCPVars [DecidableEq S]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) {u : ((s : S) × A s) → S → ℝ} (hu : U.IsFeasible u) :
    IsAltInnerSOCPFeasible M₀ U f (toInnerSOCPVars M₀ U f hu) := by
  obtain ⟨h1, h2, _, h4⟩ := isInnerSOCPFeasible_toInnerSOCPVars M₀ U f hu
  exact ⟨h1, h2,
    fun s ↦ one_sub_mul_vecMul_minTransitionMatrix_le_toInnerSOCPVars_w M₀ U f hu s, h4⟩

/-- **Appendix A Lemma 2 (threshold equivalence)**: under Assumption 2
(`\gamma^T (I - \alpha P_{\min})^{-1} > 0`), the inner worst-case cost bound is equivalent to
the alternative inner SOCP
`\eqref{equivalent_SOCP_problem_specific_combined_alternative_formulation}`. -/
theorem forall_discountedCost_le_iff_forall_altInnerSOCP_le [DecidableEq S]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (hirr : ∀ s' : S, 0 < (M₀.γ ᵥ* (1 - M₀.α • U.minTransitionMatrix)⁻¹) s')
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) (zVal : ℝ) :
    (∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
      (U.cmdp M₀ hu).discountedCost f.toHistoryPolicy cost ≤ zVal) ↔
    (∀ wz : InnerSOCPVars S A, IsAltInnerSOCPFeasible M₀ U f wz →
      wz.w ⬝ᵥ stationaryCostVec f cost ≤ zVal) := by
  refine ⟨fun h wz hwz ↦ ?_, fun h u hu ↦ ?_⟩
  · have hw_pos : ∀ s : S, 0 < wz.w s := fun s ↦
      lt_of_lt_of_le (mul_pos M₀.one_sub_α_pos (hirr s)) (hwz.2.2.1 s)
    obtain ⟨hu, _, hobj⟩ :=
      ofInnerSOCPVars_mem_and_eq_aux M₀ U f wz hw_pos hwz.1 hwz.2.1 hwz.2.2.2
    rw [hobj cost]
    exact h _ hu
  · rw [← toInnerSOCPVars_obj_eq M₀ U f hu cost]
    exact h _ (isAltInnerSOCPFeasible_toInnerSOCPVars M₀ U f hu)

/-- **Appendix A Lemma 2 (`EReal` optimal value equality)**: under Assumption 2, the
inner worst-case supremum equals the alternative inner SOCP supremum. -/
theorem innerRobustOptVal_eq_altInnerSOCPOptVal [DecidableEq S]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (hirr : ∀ s' : S, 0 < (M₀.γ ᵥ* (1 - M₀.α • U.minTransitionMatrix)⁻¹) s')
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) :
    (⨆ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
      (((U.cmdp M₀ hu).discountedCost f.toHistoryPolicy cost : ℝ) : EReal)) =
    ⨆ wz ∈ {wz : InnerSOCPVars S A | IsAltInnerSOCPFeasible M₀ U f wz},
      ((wz.w ⬝ᵥ stationaryCostVec f cost : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun u hu ↦ ?_) (iSup₂_le fun wz hwz ↦ ?_)
  · rw [← toInnerSOCPVars_obj_eq M₀ U f hu cost]
    exact le_iSup₂_of_le (toInnerSOCPVars M₀ U f hu)
      (isAltInnerSOCPFeasible_toInnerSOCPVars M₀ U f hu) le_rfl
  · have hw_pos : ∀ s : S, 0 < wz.w s := fun s ↦
      lt_of_lt_of_le (mul_pos M₀.one_sub_α_pos (hirr s)) (hwz.2.2.1 s)
    obtain ⟨hu, _, hobj⟩ :=
      ofInnerSOCPVars_mem_and_eq_aux M₀ U f wz hw_pos hwz.1 hwz.2.1 hwz.2.2.2
    rw [hobj cost]
    exact le_iSup₂_of_le (ofInnerSOCPVars wz) hu le_rfl

end AlternativeInnerSOCP

end Papers.arxiv_2503_12238

end
