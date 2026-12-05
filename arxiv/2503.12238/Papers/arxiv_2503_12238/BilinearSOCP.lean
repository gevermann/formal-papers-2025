module

public import Papers.arxiv_2503_12238.InnerSOCP

/-!
# Bilinear–Second-Order Cone Reformulations of Robust CMDPs

Formalization of the finite-dimensional bilinear–second-order cone programming (bilinear-SOCP)
reformulations of the robust constrained Markov decision process (CMDP) under stationary policies,
following Section 3.2 (Theorem 1), Appendix A (Theorem 2), and Appendix B (Lagrangian dual
derivation) of V. Varagapriya,
*Generalized transition uncertainties in constrained Markov decision processes* (arXiv:2503.12238).

## Main declarations

- **Dual multiplier structures and bilinear-SOCP feasibility**: `BilinearDualVars`,
  `BilinearDualBundle`, `bilinearDualObj`, `IsBilinearDualBlockFeasible`,
  `IsBilinearSOCPFeasible`, `bilinearSOCPFeasibleValues`, `bilinearSOCPOptVal`.
- **Appendix B Lagrangian & multi-block SOCP dual correspondence**: `innerSOCPLagrangian`,
  `innerSOCPLagrangian_eq_expanded`, `innerMixedSOCPProgram`, `toMixedSOCPDualVars`,
  `ofMixedSOCPDualVars`, `isDualFeasible_toMixedSOCPDualVars_iff`,
  `dualObj_toMixedSOCPDualVars_eq_bilinear`, `dualObj_toMixedSOCPDualVars_eq_altBilinear`.
- **Theorem 1**:
  `innerSOCP_le_iff_exists_bilinearDual`,
  `robustStationaryFeasibleValues_eq_bilinearSOCPFeasibleValues`,
  `robustStationaryOptVal_eq_bilinearSOCPOptVal`.
- **Appendix A Theorem 2**:
  `altBilinearDualObj`, `IsAltBilinearSOCPFeasible`, `altBilinearSOCPFeasibleValues`,
  `altBilinearSOCPOptVal`, `altInnerSOCP_le_iff_exists_altBilinearDual`,
  `robustStationaryFeasibleValues_eq_altBilinearSOCPFeasibleValues`,
  `robustStationaryOptVal_eq_altBilinearSOCPOptVal`.

## Source correspondence

Corresponds to `sn-article.tex`, Section 3.2 (lines 369–407),
Appendix A (lines 620–637), and Appendix B (lines 643–691):
- Strict conic feasibility assumption `\label{Strict_feasibility_assumption}` (lines 370–374):
  `TransitionUncertaintySet.IsStrictlySOCFeasible` from `InnerSOCP.lean`.
- Bilinear-SOCP problem `\eqref{robust_cmdp_BP_SOCP_formulation}` (lines 375–394):
  `BilinearDualVars`, `BilinearDualBundle`, `bilinearDualObj`, `IsBilinearDualBlockFeasible`,
  `IsBilinearSOCPFeasible`, `bilinearSOCPFeasibleValues`, `bilinearSOCPOptVal`.
- Theorem 1 (lines 375–403): `robustStationaryFeasibleValues_eq_bilinearSOCPFeasibleValues`,
  `robustStationaryOptVal_eq_bilinearSOCPOptVal`.
- Alternative bilinear-SOCP problem
  `\eqref{robust_cmdp_BP_SOCP_formulation_alternate_reformulation}` and Theorem 2
  (`\label{Theorem_duality_bilinear_socp}`, lines 621–637): `altBilinearDualObj`,
  `IsAltBilinearSOCPFeasible`, `altBilinearSOCPFeasibleValues`, `altBilinearSOCPOptVal`,
  `robustStationaryFeasibleValues_eq_altBilinearSOCPFeasibleValues`,
  `robustStationaryOptVal_eq_altBilinearSOCPOptVal`.
- Appendix B Lagrangian derivation (`\label{Deriving_dual_appendix}`, lines 643–691):
  `innerSOCPLagrangian`, `innerSOCPLagrangian_eq_expanded`, `innerMixedSOCPProgram`,
  `isDualFeasible_toMixedSOCPDualVars_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix BigOperators
open Optimization

namespace Papers.arxiv_2503_12238

/-! ### 1. Bilinear-SOCP Dual Variables and Feasibility
(`\eqref{robust_cmdp_BP_SOCP_formulation}`) -/

section BilinearDefs

variable {S : Type*} {A : S → Type*} {K : Type*} {ℓp ℓsc : S → Type*}

/-- Dual multiplier tuple `\mathfrak{d} = ((\beta(s))_{s \in S}, (\theta(s))_{s \in S},
(\mu(s))_{s \in S}, \eta, \varsigma)` associated with an inner SOCP block (line 393). -/
@[ext]
structure BilinearDualVars (S : Type*) (ℓp ℓsc : S → Type*) where
  /-- Nonnegative polyhedral multipliers `\beta(s) \in \mathbb{R}^{\ell_p(s)}`. -/
  β : ∀ s : S, ℓp s → ℝ
  /-- Second-order cone scalar multipliers `\theta(s) \in \mathbb{R}`. -/
  θ : S → ℝ
  /-- Second-order cone vector multipliers `\mu(s) \in \mathbb{R}^{\ell_{sc}(s)}`. -/
  μ : ∀ s : S, ℓsc s → ℝ
  /-- Nonnegative weight lower-bound multipliers `\eta \in \mathbb{R}^{|S|}`. -/
  η : S → ℝ
  /-- Flow-balance equality multipliers `\varsigma \in \mathbb{R}^{|S|}`. -/
  varsigma : S → ℝ

/-- Complete decision-variable bundle `(z, \mathfrak{d}_c, (\mathfrak{d}_{d^k})_{k \in \mathbb{K}})`
for a fixed stationary policy `f` in `\eqref{robust_cmdp_BP_SOCP_formulation}`. -/
@[ext]
structure BilinearDualBundle (S K : Type*) (ℓp ℓsc : S → Type*) where
  /-- Epigraph threshold scalar `z`. -/
  z : ℝ
  /-- Dual multiplier tuple `\mathfrak{d}_c` for the objective cost `c`. -/
  dc : BilinearDualVars S ℓp ℓsc
  /-- Indexed family of dual multiplier tuples `\mathfrak{d}_{d^k}` for constraint costs `d^k`. -/
  dd : K → BilinearDualVars S ℓp ℓsc

@[simp, grind =] theorem mulVec_policyFlowMatrix_apply [DecidableEq S] [Fintype S]
    [∀ s, Fintype (A s)] (f : StationaryPolicy S A) (s : S) (varsigma : S → ℝ) (a : A s)
    (s' : S) :
    (policyFlowMatrix f s *ᵥ varsigma) (a, s') = f s a * varsigma s' := by
  rw [Matrix.mulVec, dotProduct, policyFlowMatrix_def]
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single s']
  · simp
  · intro t _ ht; simp [ht]
  · intro h; exact absurd (Finset.mem_univ s') h

/-- Dual objective `(1 - \alpha) \gamma^T (\varsigma - \eta)` appearing in
`\eqref{robust_cmdp_BP_SOCP_formulation}` (lines 380, 384, 398). -/
@[expose] def bilinearDualObj [Fintype S] (α : ℝ) (γ : S → ℝ)
    (d : BilinearDualVars S ℓp ℓsc) : ℝ :=
  (1 - α) * (γ ⬝ᵥ (d.varsigma - d.η))

theorem bilinearDualObj_def [Fintype S] (α : ℝ) (γ : S → ℝ) (d : BilinearDualVars S ℓp ℓsc) :
    bilinearDualObj α γ d = (1 - α) * (γ ⬝ᵥ (d.varsigma - d.η)) := rfl

@[simp, grind =] theorem bilinearDualObj_apply [Fintype S] (α : ℝ) (γ : S → ℝ)
    (d : BilinearDualVars S ℓp ℓsc) :
    bilinearDualObj α γ d = (1 - α) * (γ ⬝ᵥ (d.varsigma - d.η)) := rfl

/-- Dual block constraints `\eqref{bilinear_c_constraint}`–`\eqref{SOC_c_constraints}` (and
`\eqref{bilinear_dk_constraint}`–`\eqref{SOC_dk_constraints}`) for a given policy `f` and
state-action cost `cost`. -/
@[expose] def IsBilinearDualBlockFeasible [DecidableEq S] [Fintype S] [∀ s, Fintype (A s)]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A)
    [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ)
    (d : BilinearDualVars S U.ℓp U.ℓsc) : Prop :=
  (∀ s : S,
    stationaryCostVec f cost s + d.β s ⬝ᵥ U.b s + d.μ s ⬝ᵥ U.m s + d.θ s * U.y s + d.η s -
      ((1 - M₀.α • stationaryTransitionMatrix U.pbar f) *ᵥ d.varsigma) s = 0) ∧
  (∀ (s : S) (a : A s) (s' : S),
    ((U.B s)ᵀ *ᵥ d.β s) ⟨a, s'⟩ - (U.M s *ᵥ d.μ s) ⟨a, s'⟩ -
      d.θ s * U.x s ⟨a, s'⟩ - M₀.α * f s a * d.varsigma s' = 0) ∧
  (∀ s : S, ‖WithLp.toLp 2 (d.μ s)‖ ≤ d.θ s) ∧
  (∀ s : S, 0 ≤ d.β s) ∧
  (∀ s : S, 0 ≤ d.η s)

theorem isBilinearDualBlockFeasible_def [DecidableEq S] [Fintype S] [∀ s, Fintype (A s)]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A)
    [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ)
    (d : BilinearDualVars S U.ℓp U.ℓsc) :
    IsBilinearDualBlockFeasible M₀ U f cost d ↔
      (∀ s : S,
        stationaryCostVec f cost s + d.β s ⬝ᵥ U.b s + d.μ s ⬝ᵥ U.m s + d.θ s * U.y s + d.η s -
          ((1 - M₀.α • stationaryTransitionMatrix U.pbar f) *ᵥ d.varsigma) s = 0) ∧
      (∀ (s : S) (a : A s) (s' : S),
        ((U.B s)ᵀ *ᵥ d.β s) ⟨a, s'⟩ - (U.M s *ᵥ d.μ s) ⟨a, s'⟩ -
          d.θ s * U.x s ⟨a, s'⟩ - M₀.α * f s a * d.varsigma s' = 0) ∧
      (∀ s : S, ‖WithLp.toLp 2 (d.μ s)‖ ≤ d.θ s) ∧
      (∀ s : S, 0 ≤ d.β s) ∧
      (∀ s : S, 0 ≤ d.η s) :=
  Iff.rfl

@[simp, grind =] theorem isBilinearDualBlockFeasible_iff [DecidableEq S] [Fintype S]
    [∀ s, Fintype (A s)] (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A)
    [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ)
    (d : BilinearDualVars S U.ℓp U.ℓsc) :
    IsBilinearDualBlockFeasible M₀ U f cost d ↔
      (∀ s : S,
        stationaryCostVec f cost s + d.β s ⬝ᵥ U.b s + d.μ s ⬝ᵥ U.m s + d.θ s * U.y s + d.η s -
          ((1 - M₀.α • stationaryTransitionMatrix U.pbar f) *ᵥ d.varsigma) s = 0) ∧
      (∀ (s : S) (a : A s) (s' : S),
        ((U.B s)ᵀ *ᵥ d.β s) ⟨a, s'⟩ - (U.M s *ᵥ d.μ s) ⟨a, s'⟩ -
          d.θ s * U.x s ⟨a, s'⟩ - M₀.α * f s a * d.varsigma s' = 0) ∧
      (∀ s : S, ‖WithLp.toLp 2 (d.μ s)‖ ≤ d.θ s) ∧
      (∀ s : S, 0 ≤ d.β s) ∧
      (∀ s : S, 0 ≤ d.η s) :=
  Iff.rfl

/-- Matrix-vector equivalence for `\eqref{bilinear_c_constraint_2}`:
`B(s)^T \beta(s) - M(s) \mu(s) - \theta(s) x(s) - \alpha F_f(s) \varsigma = 0`. -/
theorem bilinear_stationarity_z_matrix_iff [DecidableEq S] [Fintype S] [∀ s, Fintype (A s)]
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (α : ℝ) (f : StationaryPolicy S A) (d : BilinearDualVars S U.ℓp U.ℓsc) (s : S) :
    ((U.B s)ᵀ *ᵥ d.β s - U.M s *ᵥ d.μ s - d.θ s • U.x s -
        α • (policyFlowMatrix f s *ᵥ d.varsigma) = 0) ↔
      ∀ (a : A s) (s' : S),
        ((U.B s)ᵀ *ᵥ d.β s) ⟨a, s'⟩ - (U.M s *ᵥ d.μ s) ⟨a, s'⟩ -
          d.θ s * U.x s ⟨a, s'⟩ - α * f s a * d.varsigma s' = 0 := by
  rw [funext_iff, Prod.forall]
  refine forall₂_congr fun a s' ↦ ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    mulVec_policyFlowMatrix_apply]
  ring_nf

/-- Feasibility of `(f, sol)` in the bilinear–SOCP reformulation
`\eqref{robust_cmdp_BP_SOCP_formulation}` (lines 377–392). -/
@[expose] def IsBilinearSOCPFeasible [DecidableEq S] [Fintype S] [∀ s, Fintype (A s)]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A)
    [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (sol : BilinearDualBundle S K U.ℓp U.ℓsc) : Prop :=
  bilinearDualObj M₀.α M₀.γ sol.dc ≤ sol.z ∧
  IsBilinearDualBlockFeasible M₀ U f M₀.c sol.dc ∧
  (∀ k : K, bilinearDualObj M₀.α M₀.γ (sol.dd k) ≤ M₀.ξ k) ∧
  (∀ k : K, IsBilinearDualBlockFeasible M₀ U f (M₀.d k) (sol.dd k))

theorem isBilinearSOCPFeasible_def [DecidableEq S] [Fintype S] [∀ s, Fintype (A s)]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A)
    [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (sol : BilinearDualBundle S K U.ℓp U.ℓsc) :
    IsBilinearSOCPFeasible M₀ U f sol ↔
      bilinearDualObj M₀.α M₀.γ sol.dc ≤ sol.z ∧
      IsBilinearDualBlockFeasible M₀ U f M₀.c sol.dc ∧
      (∀ k : K, bilinearDualObj M₀.α M₀.γ (sol.dd k) ≤ M₀.ξ k) ∧
      (∀ k : K, IsBilinearDualBlockFeasible M₀ U f (M₀.d k) (sol.dd k)) :=
  Iff.rfl

@[simp, grind =] theorem isBilinearSOCPFeasible_iff [DecidableEq S] [Fintype S]
    [∀ s, Fintype (A s)] (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A)
    [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (sol : BilinearDualBundle S K U.ℓp U.ℓsc) :
    IsBilinearSOCPFeasible M₀ U f sol ↔
      bilinearDualObj M₀.α M₀.γ sol.dc ≤ sol.z ∧
      IsBilinearDualBlockFeasible M₀ U f M₀.c sol.dc ∧
      (∀ k : K, bilinearDualObj M₀.α M₀.γ (sol.dd k) ≤ M₀.ξ k) ∧
      (∀ k : K, IsBilinearDualBlockFeasible M₀ U f (M₀.d k) (sol.dd k)) :=
  Iff.rfl

/-- Set of achievable threshold values `z` in `\eqref{robust_cmdp_BP_SOCP_formulation}`. -/
@[expose] def bilinearSOCPFeasibleValues [DecidableEq S] [Fintype S] [∀ s, Fintype (A s)]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A)
    [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)] : Set ℝ :=
  {z : ℝ | ∃ (f : StationaryPolicy S A) (sol : BilinearDualBundle S K U.ℓp U.ℓsc),
    sol.z = z ∧ IsBilinearSOCPFeasible M₀ U f sol}

theorem bilinearSOCPFeasibleValues_def [DecidableEq S] [Fintype S] [∀ s, Fintype (A s)]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A)
    [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)] :
    bilinearSOCPFeasibleValues M₀ U =
      {z : ℝ | ∃ (f : StationaryPolicy S A) (sol : BilinearDualBundle S K U.ℓp U.ℓsc),
        sol.z = z ∧ IsBilinearSOCPFeasible M₀ U f sol} :=
  rfl

/-- Extended-real optimal value of `\eqref{robust_cmdp_BP_SOCP_formulation}`. -/
@[expose] def bilinearSOCPOptVal [DecidableEq S] [Fintype S] [∀ s, Fintype (A s)]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A)
    [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)] : EReal :=
  ⨅ z ∈ bilinearSOCPFeasibleValues M₀ U, (z : EReal)

theorem bilinearSOCPOptVal_def [DecidableEq S] [Fintype S] [∀ s, Fintype (A s)]
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A)
    [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)] :
    bilinearSOCPOptVal M₀ U = ⨅ z ∈ bilinearSOCPFeasibleValues M₀ U, (z : EReal) :=
  rfl

end BilinearDefs

/-! ### 2. Appendix B Lagrangian and Multi-Block SOCP Encoding -/

section InnerSOCPEncoding

variable {S : Type*} {A : S → Type*} {K : Type*}
  [DecidableEq S] [Fintype S] [∀ s, Fintype (A s)]

/-- Explicit Lagrangian function `L(\mathfrak{w}, \mathfrak{z}, q, r, \mathfrak{d}, \lambda)`
from Appendix B (`\label{Deriving_dual_appendix}`, lines 656–666) for lower bound `wLower`. -/
@[expose] def innerSOCPLagrangian (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) (wLower : S → ℝ)
    (wz : InnerSOCPVars S A) (q : ∀ s : S, U.ℓsc s → ℝ) (r : S → ℝ)
    (d : BilinearDualVars S U.ℓp U.ℓsc) (lam : S → ℝ) : ℝ :=
  wz.w ⬝ᵥ stationaryCostVec f cost +
    ∑ s : S, d.β s ⬝ᵥ (wz.w s • U.b s - U.B s *ᵥ stateSlice wz.z s) +
    ∑ s : S, d.θ s * (r s - ‖WithLp.toLp 2 (q s)‖) +
    ∑ s : S, d.μ s ⬝ᵥ ((U.M s)ᵀ *ᵥ stateSlice wz.z s + wz.w s • U.m s - q s) +
    ∑ s : S, lam s * (U.x s ⬝ᵥ stateSlice wz.z s + wz.w s * U.y s - r s) +
    d.η ⬝ᵥ (wz.w - wLower) +
    ((1 - M₀.α) • M₀.γ +
      (fun s' ↦ M₀.α * ∑ s : S, ∑ a : A s, f s a * wz.z ⟨s, a⟩ s') -
      (wz.w ᵥ* (1 - M₀.α • stationaryTransitionMatrix U.pbar f))) ⬝ᵥ d.varsigma

/-- Grouped-variable identity for `innerSOCPLagrangian` matching Appendix B lines 667–676. -/
theorem innerSOCPLagrangian_eq_expanded (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) (wLower : S → ℝ)
    (wz : InnerSOCPVars S A) (q : ∀ s : S, U.ℓsc s → ℝ) (r : S → ℝ)
    (d : BilinearDualVars S U.ℓp U.ℓsc) (lam : S → ℝ) :
    innerSOCPLagrangian M₀ U f cost wLower wz q r d lam =
      ∑ s : S, wz.w s *
        (stationaryCostVec f cost s + d.β s ⬝ᵥ U.b s + d.μ s ⬝ᵥ U.m s +
          lam s * U.y s + d.η s -
          ((1 - M₀.α • stationaryTransitionMatrix U.pbar f) *ᵥ d.varsigma) s) +
      ∑ s : S, ∑ a : A s, ∑ s' : S, wz.z ⟨s, a⟩ s' *
        (-((U.B s)ᵀ *ᵥ d.β s) ⟨a, s'⟩ + (U.M s *ᵥ d.μ s) ⟨a, s'⟩ +
          lam s * U.x s ⟨a, s'⟩ + M₀.α * f s a * d.varsigma s') +
      ∑ s : S, (-d.θ s * ‖WithLp.toLp 2 (q s)‖ - d.μ s ⬝ᵥ q s) +
      ∑ s : S, (d.θ s - lam s) * r s +
      ((1 - M₀.α) * (M₀.γ ⬝ᵥ d.varsigma) - wLower ⬝ᵥ d.η) := by
  simp only [innerSOCPLagrangian, dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, Matrix.transpose_apply, Matrix.vecMul]
  simp only [Finset.mul_sum, sub_eq_add_neg, mul_add, mul_neg, neg_mul]
  have hw :
      ∑ s : S, wz.w s * stationaryCostVec f cost s +
        ∑ s : S, ∑ i : U.ℓp s, d.β s i * (wz.w s * U.b s i) +
        ∑ s : S, ∑ j : U.ℓsc s, d.μ s j * (wz.w s * U.m s j) +
        ∑ s : S, lam s * (wz.w s * U.y s) +
        ∑ s : S, d.η s * wz.w s +
        -(∑ s' : S, (∑ t : S, wz.w t *
            (1 - M₀.α • stationaryTransitionMatrix U.pbar f) t s') * d.varsigma s') =
      ∑ s : S, wz.w s * (stationaryCostVec f cost s +
        ∑ i : U.ℓp s, d.β s i * U.b s i +
        ∑ j : U.ℓsc s, d.μ s j * U.m s j +
        lam s * U.y s + d.η s +
        -(∑ s' : S,
          (1 - M₀.α • stationaryTransitionMatrix U.pbar f) s s' * d.varsigma s')) := by
    have h1 : ∀ s : S, ∑ i : U.ℓp s, d.β s i * (wz.w s * U.b s i) =
        wz.w s * ∑ i : U.ℓp s, d.β s i * U.b s i := fun s ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∀ s : S, ∑ j : U.ℓsc s, d.μ s j * (wz.w s * U.m s j) =
        wz.w s * ∑ j : U.ℓsc s, d.μ s j * U.m s j := fun s ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h3 : (∑ s' : S, (∑ t : S, wz.w t *
        (1 - M₀.α • stationaryTransitionMatrix U.pbar f) t s') * d.varsigma s') =
        ∑ t : S, wz.w t * ∑ s' : S,
          (1 - M₀.α • stationaryTransitionMatrix U.pbar f) t s' * d.varsigma s' := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [h3, sub_eq_add_neg]
    simp only [h1, h2, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Finset.sum_neg_distrib]
    ring
  have hz :
      ∑ s : S, ∑ i : U.ℓp s,
        -(d.β s i * ∑ as' : A s × S, U.B s i as' * wz.z ⟨s, as'.1⟩ as'.2) +
        ∑ s : S, ∑ j : U.ℓsc s,
          d.μ s j * ∑ as' : A s × S, U.M s as' j * wz.z ⟨s, as'.1⟩ as'.2 +
        ∑ s : S, lam s * ∑ as' : A s × S, U.x s as' * wz.z ⟨s, as'.1⟩ as'.2 +
        ∑ s' : S, (M₀.α * ∑ s : S, ∑ a : A s, f s a * wz.z ⟨s, a⟩ s') * d.varsigma s' =
      ∑ s : S, ∑ a : A s, ∑ s' : S, wz.z ⟨s, a⟩ s' *
        (-(∑ i : U.ℓp s, U.B s i (a, s') * d.β s i) +
          ∑ j : U.ℓsc s, U.M s (a, s') j * d.μ s j +
          lam s * U.x s (a, s') + M₀.α * f s a * d.varsigma s') := by
    have hz1 : ∑ s : S, ∑ i : U.ℓp s,
        -(d.β s i * ∑ as' : A s × S, U.B s i as' * wz.z ⟨s, as'.1⟩ as'.2) =
        ∑ s : S, ∑ a : A s, ∑ s' : S, wz.z ⟨s, a⟩ s' *
          -(∑ i : U.ℓp s, U.B s i (a, s') * d.β s i) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hz2 : ∑ s : S, ∑ j : U.ℓsc s,
        d.μ s j * ∑ as' : A s × S, U.M s as' j * wz.z ⟨s, as'.1⟩ as'.2 =
        ∑ s : S, ∑ a : A s, ∑ s' : S, wz.z ⟨s, a⟩ s' *
          ∑ j : U.ℓsc s, U.M s (a, s') j * d.μ s j := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hz3 : ∑ s : S, lam s *
        ∑ as' : A s × S, U.x s as' * wz.z ⟨s, as'.1⟩ as'.2 =
        ∑ s : S, ∑ a : A s, ∑ s' : S, wz.z ⟨s, a⟩ s' * (lam s * U.x s (a, s')) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
    have hz4 : ∑ s' : S, (M₀.α * ∑ s : S, ∑ a : A s, f s a * wz.z ⟨s, a⟩ s') * d.varsigma s' =
        ∑ s : S, ∑ a : A s, ∑ s' : S, wz.z ⟨s, a⟩ s' * (M₀.α * f s a * d.varsigma s') := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [hz1, hz2, hz3, hz4]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun s' _ ↦ by ring
  have hq :
      ∑ s : S, -(d.θ s * ‖WithLp.toLp 2 (q s)‖) +
        ∑ s : S, -(d.μ s ⬝ᵥ q s) =
      ∑ s : S, (-d.θ s * ‖WithLp.toLp 2 (q s)‖ - d.μ s ⬝ᵥ q s) := by
    simp only [sub_eq_add_neg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hr :
      ∑ s : S, d.θ s * r s + ∑ s : S, -(lam s * r s) =
      ∑ s : S, (d.θ s - lam s) * r s := by
    simp only [sub_eq_add_neg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hc :
      ∑ i : S, (1 + -M₀.α) * M₀.γ i * d.varsigma i + ∑ i : S, -(d.η i * wLower i) =
      (1 - M₀.α) * (M₀.γ ⬝ᵥ d.varsigma) - wLower ⬝ᵥ d.η := by
    simp only [dotProduct, sub_eq_add_neg, Finset.mul_sum]
    refine congr_arg₂ (· + ·)
      (Finset.sum_congr rfl fun s _ ↦ by ring)
      (by simp only [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s _ ↦ by ring)
  simp only [dotProduct, Fintype.sum_prod_type, stateSlice_apply, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul, add_mul, mul_add, mul_neg, sub_eq_add_neg, neg_mul, mul_assoc,
    Finset.sum_neg_distrib] at *
  linarith [hw, hz, hq, hr, hc]

/-- Multi-block polyhedral–SOCP program (`Optimization.MixedSOCPProgram`) representing the inner
SOCP `\eqref{equivalent_LP_problem_specific_combined}` (with `wLower = (1 - \alpha)\gamma`) and its
alternative `\eqref{equivalent_SOCP_problem_specific_combined_alternative_formulation}` (with
`wLower = (1 - \alpha)\gamma^T (I - \alpha P_{\min})^{-1}`). -/
@[expose] def innerMixedSOCPProgram (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A)
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) (wLower : S → ℝ) :
    MixedSOCPProgram (S ⊕ ((s : S) × A s × S)) S (((s : S) × U.ℓp s) ⊕ S) S U.ℓsc where
  c
    | Sum.inl s => stationaryCostVec f cost s
    | Sum.inr _ => 0
  A s'
    | Sum.inl s => ((1 : Matrix S S ℝ) - M₀.α • stationaryTransitionMatrix U.pbar f) s s'
    | Sum.inr ⟨s, a, t'⟩ => if t' = s' then -M₀.α * f s a else 0
  b s' := (1 - M₀.α) * M₀.γ s'
  G
    | Sum.inl ⟨s, i⟩, Sum.inl t => if t = s then -U.b s i else 0
    | Sum.inl ⟨s, i⟩, Sum.inr ⟨t, a, s'⟩ => if ht : t = s then U.B s i ⟨ht ▸ a, s'⟩ else 0
    | Sum.inr s, Sum.inl t => if t = s then -1 else 0
    | Sum.inr _, Sum.inr _ => 0
  h
    | Sum.inl _ => 0
    | Sum.inr s => -wLower s
  M s
    | Sum.inl t, j => if t = s then U.m s j else 0
    | Sum.inr ⟨t, a, s'⟩, j => if ht : t = s then U.M s ⟨ht ▸ a, s'⟩ j else 0
  m _ _ := 0
  d s
    | Sum.inl t => if t = s then U.y s else 0
    | Sum.inr ⟨t, a, s'⟩ => if ht : t = s then U.x s ⟨ht ▸ a, s'⟩ else 0
  e _ := 0

/-- Embed `InnerSOCPVars S A` into the primal variable space `(S ⊕ ((s : S) × A s × S)) → ℝ`. -/
@[expose] def toInnerPrimalVec (wz : InnerSOCPVars S A) :
    (S ⊕ ((s : S) × A s × S)) → ℝ
  | Sum.inl s => wz.w s
  | Sum.inr ⟨s, a, s'⟩ => wz.z ⟨s, a⟩ s'

/-- Extract `InnerSOCPVars S A` from a primal vector `x : (S ⊕ ((s : S) × A s × S)) → ℝ`. -/
@[expose] def ofInnerPrimalVec (x : (S ⊕ ((s : S) × A s × S)) → ℝ) : InnerSOCPVars S A where
  w s := x (Sum.inl s)
  z sa s' := x (Sum.inr ⟨sa.1, sa.2, s'⟩)

omit [DecidableEq S] [Fintype S] [∀ s, Fintype (A s)] in
@[simp] lemma ofInnerPrimalVec_toInnerPrimalVec (wz : InnerSOCPVars S A) :
    ofInnerPrimalVec (toInnerPrimalVec wz) = wz := by
  ext s <;> rfl

omit [DecidableEq S] [Fintype S] [∀ s, Fintype (A s)] in
@[simp] lemma toInnerPrimalVec_ofInnerPrimalVec (x : (S ⊕ ((s : S) × A s × S)) → ℝ) :
    toInnerPrimalVec (ofInnerPrimalVec x) = x := by
  ext v
  rcases v with s | ⟨s, a, s'⟩ <;> rfl

/-- Embed `BilinearDualVars S U.ℓp U.ℓsc` into `Optimization.MixedSOCPDualVars`. -/
@[expose] def toMixedSOCPDualVars (U : TransitionUncertaintySet S A)
    (d : BilinearDualVars S U.ℓp U.ℓsc) :
    MixedSOCPDualVars S (((s : S) × U.ℓp s) ⊕ S) S U.ℓsc where
  ν := d.varsigma
  β
    | Sum.inl ⟨s, i⟩ => d.β s i
    | Sum.inr s => d.η s
  μ := d.μ
  θ := d.θ

/-- Extract `BilinearDualVars S U.ℓp U.ℓsc` from `Optimization.MixedSOCPDualVars`. -/
@[expose] def ofMixedSOCPDualVars (U : TransitionUncertaintySet S A)
    (w : MixedSOCPDualVars S (((s : S) × U.ℓp s) ⊕ S) S U.ℓsc) :
    BilinearDualVars S U.ℓp U.ℓsc where
  β s i := w.β (Sum.inl ⟨s, i⟩)
  θ := w.θ
  μ := w.μ
  η s := w.β (Sum.inr s)
  varsigma := w.ν

omit [DecidableEq S] in
@[simp] lemma ofMixedSOCPDualVars_toMixedSOCPDualVars (U : TransitionUncertaintySet S A)
    (d : BilinearDualVars S U.ℓp U.ℓsc) :
    ofMixedSOCPDualVars U (toMixedSOCPDualVars U d) = d := by
  ext <;> rfl

omit [DecidableEq S] in
@[simp] lemma toMixedSOCPDualVars_ofMixedSOCPDualVars (U : TransitionUncertaintySet S A)
    (w : MixedSOCPDualVars S (((s : S) × U.ℓp s) ⊕ S) S U.ℓsc) :
    toMixedSOCPDualVars U (ofMixedSOCPDualVars U w) = w := by
  ext v
  · rfl
  · rcases v with ⟨s, i⟩ | s <;> rfl
  · rfl
  · rfl

private lemma innerMixedSOCPProgram_c_dot (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A)
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) (wLower : S → ℝ)
    (wz : InnerSOCPVars S A) :
    (innerMixedSOCPProgram M₀ U f cost wLower).c ⬝ᵥ toInnerPrimalVec wz =
      wz.w ⬝ᵥ stationaryCostVec f cost := by
  simp [innerMixedSOCPProgram, toInnerPrimalVec, dotProduct, Fintype.sum_sum_type, mul_comm]

private lemma innerMixedSOCPProgram_mulVec_A (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A)
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) (wLower : S → ℝ)
    (wz : InnerSOCPVars S A) (s' : S) :
    ((innerMixedSOCPProgram M₀ U f cost wLower).A *ᵥ toInnerPrimalVec wz) s' =
      (wz.w ᵥ* (1 - M₀.α • stationaryTransitionMatrix U.pbar f)) s' -
        M₀.α * ∑ s : S, ∑ a : A s, f s a * wz.z ⟨s, a⟩ s' := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [innerMixedSOCPProgram, toInnerPrimalVec, Matrix.vecMul, dotProduct]
  refine congr_arg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  · simp only [Fintype.sum_sigma, Fintype.sum_prod_type, ite_mul, zero_mul, neg_mul,
      Finset.mul_sum]
    rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Finset.sum_eq_single s']
    · simp; ring
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ s') h

private lemma innerMixedSOCPProgram_mulVec_G_inl (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A)
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) (wLower : S → ℝ)
    (wz : InnerSOCPVars S A) (s : S) (i : U.ℓp s) :
    ((innerMixedSOCPProgram M₀ U f cost wLower).G *ᵥ toInnerPrimalVec wz) (Sum.inl ⟨s, i⟩) =
      (U.B s *ᵥ stateSlice wz.z s - wz.w s • U.b s) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [innerMixedSOCPProgram, toInnerPrimalVec]
  have h1 : ∑ t : S, (if t = s then -U.b s i else 0) * wz.w t = -wz.w s * U.b s i := by
    rw [Finset.sum_eq_single s]
    · simp [mul_comm]
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ s) h
  have h2 : ∑ tas : (t : S) × A t × S,
      (if ht : tas.1 = s then U.B s i ⟨ht ▸ tas.2.1, tas.2.2⟩ else 0) *
        wz.z ⟨tas.1, tas.2.1⟩ tas.2.2 =
      (U.B s *ᵥ stateSlice wz.z s) i := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single s]
    · simp only [↓reduceDIte, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, stateSlice_apply]
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ s) h
  rw [h1, h2]
  simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg, add_comm]

private lemma innerMixedSOCPProgram_mulVec_G_inr (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A)
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) (wLower : S → ℝ)
    (wz : InnerSOCPVars S A) (s : S) :
    ((innerMixedSOCPProgram M₀ U f cost wLower).G *ᵥ toInnerPrimalVec wz) (Sum.inr s) =
      -wz.w s := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [innerMixedSOCPProgram, toInnerPrimalVec, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ ht; simp [ht]
  · intro h; exact absurd (Finset.mem_univ s) h

private lemma innerMixedSOCPProgram_mulVec_M (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A)
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) (wLower : S → ℝ)
    (wz : InnerSOCPVars S A) (s : S) :
    ((innerMixedSOCPProgram M₀ U f cost wLower).M s)ᵀ *ᵥ toInnerPrimalVec wz +
        (innerMixedSOCPProgram M₀ U f cost wLower).m s =
      (U.M s)ᵀ *ᵥ stateSlice wz.z s + wz.w s • U.m s := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [innerMixedSOCPProgram, toInnerPrimalVec]
  simp only [add_zero]
  have h1 : ∑ t : S, (if t = s then U.m s j else 0) * wz.w t = wz.w s * U.m s j := by
    rw [Finset.sum_eq_single s]
    · simp [mul_comm]
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ s) h
  have h2 : ∑ tas : (t : S) × A t × S,
      (if ht : tas.1 = s then U.M s ⟨ht ▸ tas.2.1, tas.2.2⟩ j else 0) *
        wz.z ⟨tas.1, tas.2.1⟩ tas.2.2 =
      ((U.M s)ᵀ *ᵥ stateSlice wz.z s) j := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single s]
    · simp only [↓reduceDIte, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Fintype.sum_prod_type, stateSlice_apply]
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ s) h
  rw [h1, h2]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, add_comm]

private lemma innerMixedSOCPProgram_d_dot (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A)
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) (wLower : S → ℝ)
    (wz : InnerSOCPVars S A) (s : S) :
    (innerMixedSOCPProgram M₀ U f cost wLower).d s ⬝ᵥ toInnerPrimalVec wz +
        (innerMixedSOCPProgram M₀ U f cost wLower).e s =
      U.x s ⬝ᵥ stateSlice wz.z s + wz.w s * U.y s := by
  simp only [innerMixedSOCPProgram, toInnerPrimalVec, dotProduct, Fintype.sum_sum_type, add_zero]
  have h1 : ∑ t : S, (if t = s then U.y s else 0) * wz.w t = wz.w s * U.y s := by
    rw [Finset.sum_eq_single s]
    · simp [mul_comm]
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ s) h
  have h2 : ∑ tas : (t : S) × A t × S,
      (if ht : tas.1 = s then U.x s ⟨ht ▸ tas.2.1, tas.2.2⟩ else 0) *
        wz.z ⟨tas.1, tas.2.1⟩ tas.2.2 =
      U.x s ⬝ᵥ stateSlice wz.z s := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single s]
    · simp only [↓reduceDIte, dotProduct, Fintype.sum_prod_type, stateSlice_apply]
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ s) h
  rw [h1, h2]
  simp only [dotProduct, add_comm]

/-- Primal feasibility of `innerMixedSOCPProgram` at `wLower = (1 - \alpha)\gamma` is equivalent
to `IsInnerSOCPFeasible`. -/
theorem isPrimalFeasible_innerMixedSOCPProgram_iff (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) (wz : InnerSOCPVars S A) :
    (innerMixedSOCPProgram M₀ U f cost (fun s ↦ (1 - M₀.α) * M₀.γ s)).IsPrimalFeasible
        (toInnerPrimalVec wz) ↔
      IsInnerSOCPFeasible M₀ U f wz := by
  rw [MixedSOCPProgram.isPrimalFeasible_iff, isInnerSOCPFeasible_iff]
  constructor
  · rintro ⟨hA, hG, hM⟩
    refine ⟨fun s i ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s' ↦ ?_⟩
    · have hi := hG (Sum.inl ⟨s, i⟩)
      rw [innerMixedSOCPProgram_mulVec_G_inl] at hi
      exact hi
    · have hs := hM s
      rw [innerMixedSOCPProgram_mulVec_M, innerMixedSOCPProgram_d_dot] at hs
      exact hs
    · have hs := hG (Sum.inr s)
      rw [innerMixedSOCPProgram_mulVec_G_inr] at hs
      simp only [innerMixedSOCPProgram] at hs
      linarith
    · have hs' := congr_fun hA s'
      rw [innerMixedSOCPProgram_mulVec_A] at hs'
      exact hs'
  · rintro ⟨hpoly, hsoc, hw, hbal⟩
    refine ⟨funext fun s' ↦ ?_, ?_, fun s ↦ ?_⟩
    · rw [innerMixedSOCPProgram_mulVec_A]
      exact hbal s'
    · rintro (⟨s, i⟩ | s)
      · rw [innerMixedSOCPProgram_mulVec_G_inl]
        exact hpoly s i
      · rw [innerMixedSOCPProgram_mulVec_G_inr]
        simp only [innerMixedSOCPProgram]
        linarith [hw s]
    · rw [innerMixedSOCPProgram_mulVec_M, innerMixedSOCPProgram_d_dot]
      exact hsoc s

/-- Primal feasibility of `innerMixedSOCPProgram` at
`wLower = (1 - \alpha)\gamma^T (I - \alpha P_{\min})^{-1}` is equivalent to
`IsAltInnerSOCPFeasible`. -/
theorem isPrimalFeasible_altInnerMixedSOCPProgram_iff (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    [∀ s, Nonempty (A s)]
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) (wz : InnerSOCPVars S A) :
    (innerMixedSOCPProgram M₀ U f cost
        (fun s ↦ (1 - M₀.α) * (M₀.γ ᵥ* (1 - M₀.α • U.minTransitionMatrix)⁻¹) s)).IsPrimalFeasible
        (toInnerPrimalVec wz) ↔
      IsAltInnerSOCPFeasible M₀ U f wz := by
  rw [MixedSOCPProgram.isPrimalFeasible_iff, isAltInnerSOCPFeasible_iff]
  constructor
  · rintro ⟨hA, hG, hM⟩
    refine ⟨fun s i ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s' ↦ ?_⟩
    · have hi := hG (Sum.inl ⟨s, i⟩)
      rw [innerMixedSOCPProgram_mulVec_G_inl] at hi
      exact hi
    · have hs := hM s
      rw [innerMixedSOCPProgram_mulVec_M, innerMixedSOCPProgram_d_dot] at hs
      exact hs
    · have hs := hG (Sum.inr s)
      rw [innerMixedSOCPProgram_mulVec_G_inr] at hs
      simp only [innerMixedSOCPProgram] at hs
      linarith
    · have hs' := congr_fun hA s'
      rw [innerMixedSOCPProgram_mulVec_A] at hs'
      exact hs'
  · rintro ⟨hpoly, hsoc, hw, hbal⟩
    refine ⟨funext fun s' ↦ ?_, ?_, fun s ↦ ?_⟩
    · rw [innerMixedSOCPProgram_mulVec_A]
      exact hbal s'
    · rintro (⟨s, i⟩ | s)
      · rw [innerMixedSOCPProgram_mulVec_G_inl]
        exact hpoly s i
      · rw [innerMixedSOCPProgram_mulVec_G_inr]
        simp only [innerMixedSOCPProgram]
        linarith [hw s]
    · rw [innerMixedSOCPProgram_mulVec_M, innerMixedSOCPProgram_d_dot]
      exact hsoc s

/-- Dual feasibility of `toMixedSOCPDualVars U d` in `innerMixedSOCPProgram` is equivalent to
`IsBilinearDualBlockFeasible M₀ U f cost d` (independent of `wLower`). -/
theorem isDualFeasible_toMixedSOCPDualVars_iff (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) (wLower : S → ℝ)
    (d : BilinearDualVars S U.ℓp U.ℓsc) :
    (innerMixedSOCPProgram M₀ U f cost wLower).IsDualFeasible (toMixedSOCPDualVars U d) ↔
      IsBilinearDualBlockFeasible M₀ U f cost d := by
  rw [MixedSOCPProgram.isDualFeasible_iff, isBilinearDualBlockFeasible_iff]
  have hβ : (0 ≤ (toMixedSOCPDualVars U d).β) ↔ (∀ s, 0 ≤ d.β s) ∧ (∀ s, 0 ≤ d.η s) := by
    constructor
    · intro h
      exact ⟨fun s i ↦ h (Sum.inl ⟨s, i⟩), fun s ↦ h (Sum.inr s)⟩
    · rintro ⟨h1, h2⟩ (⟨s, i⟩ | s)
      · exact h1 s i
      · exact h2 s
  have hstat_inl (s : S) :
      ((innerMixedSOCPProgram M₀ U f cost wLower).c -
        (innerMixedSOCPProgram M₀ U f cost wLower).Aᵀ *ᵥ (toMixedSOCPDualVars U d).ν -
        (innerMixedSOCPProgram M₀ U f cost wLower).Gᵀ *ᵥ (toMixedSOCPDualVars U d).β +
        ∑ k : S, ((innerMixedSOCPProgram M₀ U f cost wLower).M k *ᵥ (toMixedSOCPDualVars U d).μ k +
          (toMixedSOCPDualVars U d).θ k • (innerMixedSOCPProgram M₀ U f cost wLower).d k))
        (Sum.inl s) =
      stationaryCostVec f cost s + d.β s ⬝ᵥ U.b s + d.μ s ⬝ᵥ U.m s + d.θ s * U.y s + d.η s -
        ((1 - M₀.α • stationaryTransitionMatrix U.pbar f) *ᵥ d.varsigma) s := by
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type]
    dsimp only [innerMixedSOCPProgram, toMixedSOCPDualVars]
    simp only [Finset.sum_add_distrib]
    have hG1 : ∑ si : (t : S) × U.ℓp t, (if s = si.1 then -U.b si.1 si.2 else 0) * d.β si.1 si.2 =
        -(d.β s ⬝ᵥ U.b s) := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single s]
      · simp [dotProduct, mul_comm, Finset.sum_neg_distrib]
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ s) h
    have hG2 : ∑ t : S, (if s = t then (-1 : ℝ) else 0) * d.η t = -d.η s := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ s) h
    have hM : ∑ k : S, ∑ j : U.ℓsc k, (if s = k then U.m k j else 0) * d.μ k j =
        d.μ s ⬝ᵥ U.m s := by
      rw [Finset.sum_eq_single s]
      · simp [dotProduct, mul_comm]
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ s) h
    have hd : ∑ k : S, d.θ k * (if s = k then U.y k else 0) = d.θ s * U.y s := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ s) h
    rw [hG1, hG2, hM, hd]
    simp only [dotProduct]
    ring
  have hstat_inr (s : S) (a : A s) (s' : S) :
      ((innerMixedSOCPProgram M₀ U f cost wLower).c -
        (innerMixedSOCPProgram M₀ U f cost wLower).Aᵀ *ᵥ (toMixedSOCPDualVars U d).ν -
        (innerMixedSOCPProgram M₀ U f cost wLower).Gᵀ *ᵥ (toMixedSOCPDualVars U d).β +
        ∑ k : S, ((innerMixedSOCPProgram M₀ U f cost wLower).M k *ᵥ (toMixedSOCPDualVars U d).μ k +
          (toMixedSOCPDualVars U d).θ k • (innerMixedSOCPProgram M₀ U f cost wLower).d k))
        (Sum.inr ⟨s, a, s'⟩) =
      -(((U.B s)ᵀ *ᵥ d.β s) ⟨a, s'⟩ - (U.M s *ᵥ d.μ s) ⟨a, s'⟩ -
        d.θ s * U.x s ⟨a, s'⟩ - M₀.α * f s a * d.varsigma s') := by
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type]
    dsimp only [innerMixedSOCPProgram, toMixedSOCPDualVars]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]
    have hA : ∑ t' : S, (if s' = t' then -M₀.α * f s a else 0) * d.varsigma t' =
        -(M₀.α * f s a * d.varsigma s') := by
      rw [Finset.sum_eq_single s']
      · simp
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ s') h
    have hG : ∑ si : (t : S) × U.ℓp t,
        (if ht : s = si.1 then U.B si.1 si.2 ⟨ht ▸ a, s'⟩ else 0) * d.β si.1 si.2 =
        ((U.B s)ᵀ *ᵥ d.β s) ⟨a, s'⟩ := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single s]
      · simp [Matrix.mulVec, dotProduct, mul_comm]
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ s) h
    have hM : ∑ k : S, ∑ j : U.ℓsc k,
        (if ht : s = k then U.M k ⟨ht ▸ a, s'⟩ j else 0) * d.μ k j =
        (U.M s *ᵥ d.μ s) ⟨a, s'⟩ := by
      let term : S → ℝ := fun k ↦
        ∑ j : U.ℓsc k, (if ht : s = k then U.M k ⟨ht ▸ a, s'⟩ j else 0) * d.μ k j
      change ∑ k : S, term k = _
      rw [Finset.sum_eq_single s]
      · simp [term, Matrix.mulVec, dotProduct, mul_comm]
      · intro t _ ht; simp [term, Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ s) h
    have hd : ∑ k : S, d.θ k * (if ht : s = k then U.x k ⟨ht ▸ a, s'⟩ else 0) =
        d.θ s * U.x s ⟨a, s'⟩ := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ s) h
    rw [hA, hG, hM, hd]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    ring
  rw [hβ]
  constructor
  · rintro ⟨⟨hβ1, hβ2⟩, hμ, hstat⟩
    refine ⟨fun s ↦ ?_, fun s a s' ↦ ?_, hμ, hβ1, hβ2⟩
    · rw [← hstat_inl s]; exact congr_fun hstat (Sum.inl s)
    · have hs := congr_fun hstat (Sum.inr ⟨s, a, s'⟩)
      rw [hstat_inr] at hs
      simp only [Pi.zero_apply] at hs
      linarith
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨h4, h5⟩, h3, funext fun v ↦ ?_⟩
    rcases v with s | ⟨s, a, s'⟩
    · rw [hstat_inl]; exact h1 s
    · rw [hstat_inr]; simp only [Pi.zero_apply]; linarith [h2 s a s']

/-- Dual objective identity for `wLower = (1 - \alpha)\gamma` (`Theorem 1`). -/
theorem dualObj_toMixedSOCPDualVars_eq_bilinear (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ)
    (d : BilinearDualVars S U.ℓp U.ℓsc) :
    (innerMixedSOCPProgram M₀ U f cost (fun s ↦ (1 - M₀.α) * M₀.γ s)).dualObj
        (toMixedSOCPDualVars U d) =
      bilinearDualObj M₀.α M₀.γ d := by
  rw [MixedSOCPProgram.dualObj_apply, bilinearDualObj]
  dsimp only [innerMixedSOCPProgram, toMixedSOCPDualVars]
  simp only [dotProduct, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero, Pi.sub_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

end InnerSOCPEncoding

/-! ### 3. Refined Slater Strict Feasibility and Theorem 1 -/

section Theorem1

variable {S : Type*} {A : S → Type*} {K : Type*}
  [DecidableEq S] [Fintype S] [∀ s, Fintype (A s)]

private lemma hasRefinedSlater_innerMixedSOCPProgram_of_w_pos (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) (wLower : S → ℝ)
    {u₀ : ((s : S) × A s) → S → ℝ}
    (hpoly₀ : U.IsPolyFeasible u₀)
    (hsoc₀ : ∀ s : S, ‖WithLp.toLp 2 ((U.M s)ᵀ *ᵥ stateSlice u₀ s + U.m s)‖ <
      U.x s ⬝ᵥ stateSlice u₀ s + U.y s)
    (hwLower : ∀ (hu₀ : U.IsFeasible u₀) (s : S), wLower s ≤ (toInnerSOCPVars M₀ U f hu₀).w s)
    (hwPos : ∀ (hu₀ : U.IsFeasible u₀) (s : S), 0 < (toInnerSOCPVars M₀ U f hu₀).w s) :
    (innerMixedSOCPProgram M₀ U f cost wLower).HasRefinedSlater := by
  have hu₀ : U.IsFeasible u₀ := fun s ↦ ⟨hpoly₀ s, (hsoc₀ s).le⟩
  let wz₀ := toInnerPrimalVec (toInnerSOCPVars M₀ U f hu₀)
  obtain ⟨h1, _, _, h4⟩ := isInnerSOCPFeasible_toInnerSOCPVars M₀ U f hu₀
  refine ⟨wz₀, funext fun s' ↦ ?_, ?_, fun s ↦ ?_⟩
  · rw [innerMixedSOCPProgram_mulVec_A]
    exact h4 s'
  · rintro (⟨s, i⟩ | s)
    · rw [innerMixedSOCPProgram_mulVec_G_inl]
      exact h1 s i
    · rw [innerMixedSOCPProgram_mulVec_G_inr]
      simp only [innerMixedSOCPProgram]
      linarith [hwLower hu₀ s]
  · rw [innerMixedSOCPProgram_mulVec_M, innerMixedSOCPProgram_d_dot]
    have hslice : stateSlice (toInnerSOCPVars M₀ U f hu₀).z s =
        (toInnerSOCPVars M₀ U f hu₀).w s • stateSlice u₀ s := by
      ext ⟨a, s'⟩
      simp [stateSlice_apply, toInnerSOCPVars_z_apply, Pi.smul_apply, smul_eq_mul]
    rw [hslice, Matrix.mulVec_smul, ← smul_add, dotProduct_smul, smul_eq_mul]
    have hlp : WithLp.toLp 2
        ((toInnerSOCPVars M₀ U f hu₀).w s • ((U.M s)ᵀ *ᵥ stateSlice u₀ s + U.m s)) =
        (toInnerSOCPVars M₀ U f hu₀).w s •
          WithLp.toLp 2 ((U.M s)ᵀ *ᵥ stateSlice u₀ s + U.m s) := rfl
    rw [hlp, norm_smul, Real.norm_of_nonneg (hwPos hu₀ s).le, ← mul_add]
    exact mul_lt_mul_of_pos_left (hsoc₀ s) (hwPos hu₀ s)

/-- Inner strong-duality threshold equivalence under Assumption 1 (`\gamma > 0`) and Assumption 3
(`U.IsStrictlySOCFeasible`) (`Theorem 1`, lines 396–402). -/
theorem innerSOCP_le_iff_exists_bilinearDual (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (hγ : ∀ s : S, 0 < M₀.γ s) (hslater : U.IsStrictlySOCFeasible)
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) (zVal : ℝ) :
    (∀ wz : InnerSOCPVars S A, IsInnerSOCPFeasible M₀ U f wz →
      wz.w ⬝ᵥ stationaryCostVec f cost ≤ zVal) ↔
    (∃ d : BilinearDualVars S U.ℓp U.ℓsc,
      IsBilinearDualBlockFeasible M₀ U f cost d ∧ bilinearDualObj M₀.α M₀.γ d ≤ zVal) := by
  let wLower : S → ℝ := fun s ↦ (1 - M₀.α) * M₀.γ s
  let P := innerMixedSOCPProgram M₀ U f cost wLower
  obtain ⟨u₀, hu₀, hsoc₀⟩ := hslater
  have hP_slater : P.HasRefinedSlater :=
    hasRefinedSlater_innerMixedSOCPProgram_of_w_pos M₀ U f cost wLower (fun s ↦ (hu₀ s).1) hsoc₀
      (fun hu₀' s ↦ one_sub_mul_gamma_le_toInnerSOCPVars_w M₀ U f hu₀' s)
      (fun hu₀' s ↦ toInnerSOCPVars_w_pos_of_gamma_pos M₀ U hγ f hu₀' s)
  have hprimal :
      (∀ wz : InnerSOCPVars S A, IsInnerSOCPFeasible M₀ U f wz →
        wz.w ⬝ᵥ stationaryCostVec f cost ≤ zVal) ↔
      (∀ x : (S ⊕ ((s : S) × A s × S)) → ℝ, P.IsPrimalFeasible x → P.c ⬝ᵥ x ≤ zVal) := by
    refine ⟨fun h x hx ↦ ?_, fun h wz hwz ↦ ?_⟩
    · rw [← toInnerPrimalVec_ofInnerPrimalVec x] at hx
      have hwz :=
        (isPrimalFeasible_innerMixedSOCPProgram_iff M₀ U f cost (ofInnerPrimalVec x)).mp hx
      rw [← toInnerPrimalVec_ofInnerPrimalVec x, innerMixedSOCPProgram_c_dot M₀ U f cost wLower]
      exact h _ hwz
    · rw [← innerMixedSOCPProgram_c_dot M₀ U f cost wLower wz]
      exact h _ ((isPrimalFeasible_innerMixedSOCPProgram_iff M₀ U f cost wz).mpr hwz)
  rw [hprimal, hP_slater.forall_primalObj_le_iff_exists_dualObj_le]
  refine ⟨fun ⟨w, hw, hobj⟩ ↦ ?_, fun ⟨d, hd, hobj⟩ ↦ ?_⟩
  · refine ⟨ofMixedSOCPDualVars U w, ?_, ?_⟩
    · rw [← isDualFeasible_toMixedSOCPDualVars_iff M₀ U f cost wLower,
        toMixedSOCPDualVars_ofMixedSOCPDualVars]
      exact hw
    · rw [← dualObj_toMixedSOCPDualVars_eq_bilinear M₀ U f cost,
        toMixedSOCPDualVars_ofMixedSOCPDualVars]
      exact hobj
  · refine ⟨toMixedSOCPDualVars U d, ?_, ?_⟩
    · exact (isDualFeasible_toMixedSOCPDualVars_iff M₀ U f cost wLower d).mpr hd
    · rw [dualObj_toMixedSOCPDualVars_eq_bilinear]
      exact hobj

/-- **Theorem 1 (feasible threshold set equality)**:
under Assumption 1 (`\gamma > 0`) and Assumption 3 (`U.IsStrictlySOCFeasible`), the set of
achievable objective thresholds `z` in the stationary robust CMDP
`\eqref{robust_cmdp_with_stationary_policy}` equals the set of achievable thresholds `z` in the
finite-dimensional bilinear–SOCP problem `\eqref{robust_cmdp_BP_SOCP_formulation}`. -/
theorem robustStationaryFeasibleValues_eq_bilinearSOCPFeasibleValues
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A)
    [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (hγ : ∀ s : S, 0 < M₀.γ s) (hslater : U.IsStrictlySOCFeasible) :
    robustStationaryFeasibleValues M₀ U = bilinearSOCPFeasibleValues M₀ U := by
  ext z
  simp only [robustStationaryFeasibleValues_def, bilinearSOCPFeasibleValues_def,
    Set.mem_ofPred_eq, isRobustStationaryFeasible_iff, ConstrainedMDP.objectiveCost_def,
    ConstrainedMDP.constraintCost_def]
  refine exists_congr fun f ↦ ?_
  change ((∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
      (U.cmdp M₀ hu).discountedCost f.toHistoryPolicy M₀.c ≤ z) ∧
    (∀ k : K, ∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
      (U.cmdp M₀ hu).discountedCost f.toHistoryPolicy (M₀.d k) ≤ M₀.ξ k)) ↔ _
  rw [forall_discountedCost_le_iff_forall_innerSOCP_le M₀ U hγ f M₀.c z,
    innerSOCP_le_iff_exists_bilinearDual M₀ U hγ hslater f M₀.c z]
  have hcon :
      (∀ k : K, ∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
        (U.cmdp M₀ hu).discountedCost f.toHistoryPolicy (M₀.d k) ≤ M₀.ξ k) ↔
      (∀ k : K, ∃ dk : BilinearDualVars S U.ℓp U.ℓsc,
        IsBilinearDualBlockFeasible M₀ U f (M₀.d k) dk ∧
        bilinearDualObj M₀.α M₀.γ dk ≤ M₀.ξ k) := by
    refine forall_congr' fun k ↦ ?_
    rw [forall_discountedCost_le_iff_forall_innerSOCP_le M₀ U hγ f (M₀.d k) (M₀.ξ k),
      innerSOCP_le_iff_exists_bilinearDual M₀ U hγ hslater f (M₀.d k) (M₀.ξ k)]
  rw [hcon, Classical.skolem]
  constructor
  · rintro ⟨⟨dc, hdc_feas, hdc_obj⟩, ⟨dd, hdd⟩⟩
    exact ⟨({ z := z, dc := dc, dd := dd } : BilinearDualBundle S K U.ℓp U.ℓsc),
      rfl, hdc_obj, hdc_feas, fun k ↦ (hdd k).2, fun k ↦ (hdd k).1⟩
  · rintro ⟨sol, rfl, hdc_obj, hdc_feas, hdd_obj, hdd_feas⟩
    exact ⟨⟨sol.dc, hdc_feas, hdc_obj⟩, ⟨sol.dd, fun k ↦ ⟨hdd_feas k, hdd_obj k⟩⟩⟩

/-- **Theorem 1 (`EReal` optimal value equality)**:
under Assumption 1 and Assumption 3, the optimal value of the stationary robust CMDP
`\eqref{robust_cmdp_with_stationary_policy}` equals the optimal value of the bilinear–SOCP
reformulation `\eqref{robust_cmdp_BP_SOCP_formulation}`. -/
theorem robustStationaryOptVal_eq_bilinearSOCPOptVal
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A)
    [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (hγ : ∀ s : S, 0 < M₀.γ s) (hslater : U.IsStrictlySOCFeasible) :
    robustStationaryOptVal M₀ U = bilinearSOCPOptVal M₀ U := by
  rw [robustStationaryOptVal_def, bilinearSOCPOptVal_def,
    robustStationaryFeasibleValues_eq_bilinearSOCPFeasibleValues M₀ U hγ hslater]

end Theorem1

/-! ### 4. Appendix A Alternative Bilinear-SOCP Reformulation (Theorem 2) -/

section Theorem2

variable {S : Type*} {A : S → Type*} {K : Type*}
  [DecidableEq S] [Fintype S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]

/-- Alternative dual objective `(1 - \alpha) \gamma^T (\varsigma - (I - \alpha P_{\min})^{-1} \eta)`
appearing in Appendix A `\eqref{robust_cmdp_BP_SOCP_formulation_alternate_reformulation}`
(lines 625–626, 633). -/
@[expose] def altBilinearDualObj (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) (d : BilinearDualVars S U.ℓp U.ℓsc) : ℝ :=
  (1 - M₀.α) * (M₀.γ ⬝ᵥ (d.varsigma - (1 - M₀.α • U.minTransitionMatrix)⁻¹ *ᵥ d.η))

theorem altBilinearDualObj_def (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) (d : BilinearDualVars S U.ℓp U.ℓsc) :
    altBilinearDualObj M₀ U d =
      (1 - M₀.α) * (M₀.γ ⬝ᵥ (d.varsigma - (1 - M₀.α • U.minTransitionMatrix)⁻¹ *ᵥ d.η)) :=
  rfl

@[simp, grind =] theorem altBilinearDualObj_apply (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) (d : BilinearDualVars S U.ℓp U.ℓsc) :
    altBilinearDualObj M₀ U d =
      (1 - M₀.α) * (M₀.γ ⬝ᵥ (d.varsigma - (1 - M₀.α • U.minTransitionMatrix)⁻¹ *ᵥ d.η)) :=
  rfl

/-- Dual objective identity for `wLower = (1 - \alpha)\gamma^T (I - \alpha P_{\min})^{-1}`
(`Theorem 2`, line 633). -/
theorem dualObj_toMixedSOCPDualVars_eq_altBilinear (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ)
    (d : BilinearDualVars S U.ℓp U.ℓsc) :
    (innerMixedSOCPProgram M₀ U f cost
        (fun s ↦ (1 - M₀.α) * (M₀.γ ᵥ* (1 - M₀.α • U.minTransitionMatrix)⁻¹) s)).dualObj
        (toMixedSOCPDualVars U d) =
      altBilinearDualObj M₀ U d := by
  rw [MixedSOCPProgram.dualObj_apply, altBilinearDualObj]
  dsimp only [innerMixedSOCPProgram, toMixedSOCPDualVars]
  simp only [dotProduct, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero]
  have h1 : (∑ s : S, ((1 - M₀.α) * M₀.γ s) * d.varsigma s) =
      (1 - M₀.α) * ∑ s : S, M₀.γ s * d.varsigma s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
  have h2 : (∑ s : S, (-((1 - M₀.α) * (M₀.γ ᵥ* (1 - M₀.α • U.minTransitionMatrix)⁻¹) s)) * d.η s) =
      -((1 - M₀.α) * ((M₀.γ ᵥ* (1 - M₀.α • U.minTransitionMatrix)⁻¹) ⬝ᵥ d.η)) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [h1, h2, ← Matrix.dotProduct_mulVec]
  simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Feasibility of `(f, sol)` in the alternative bilinear–SOCP reformulation
`\eqref{robust_cmdp_BP_SOCP_formulation_alternate_reformulation}` (lines 623–628). -/
@[expose] def IsAltBilinearSOCPFeasible (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (sol : BilinearDualBundle S K U.ℓp U.ℓsc) : Prop :=
  altBilinearDualObj M₀ U sol.dc ≤ sol.z ∧
  IsBilinearDualBlockFeasible M₀ U f M₀.c sol.dc ∧
  (∀ k : K, altBilinearDualObj M₀ U (sol.dd k) ≤ M₀.ξ k) ∧
  (∀ k : K, IsBilinearDualBlockFeasible M₀ U f (M₀.d k) (sol.dd k))

theorem isAltBilinearSOCPFeasible_def (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (sol : BilinearDualBundle S K U.ℓp U.ℓsc) :
    IsAltBilinearSOCPFeasible M₀ U f sol ↔
      altBilinearDualObj M₀ U sol.dc ≤ sol.z ∧
      IsBilinearDualBlockFeasible M₀ U f M₀.c sol.dc ∧
      (∀ k : K, altBilinearDualObj M₀ U (sol.dd k) ≤ M₀.ξ k) ∧
      (∀ k : K, IsBilinearDualBlockFeasible M₀ U f (M₀.d k) (sol.dd k)) :=
  Iff.rfl

@[simp, grind =] theorem isAltBilinearSOCPFeasible_iff (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (f : StationaryPolicy S A) (sol : BilinearDualBundle S K U.ℓp U.ℓsc) :
    IsAltBilinearSOCPFeasible M₀ U f sol ↔
      altBilinearDualObj M₀ U sol.dc ≤ sol.z ∧
      IsBilinearDualBlockFeasible M₀ U f M₀.c sol.dc ∧
      (∀ k : K, altBilinearDualObj M₀ U (sol.dd k) ≤ M₀.ξ k) ∧
      (∀ k : K, IsBilinearDualBlockFeasible M₀ U f (M₀.d k) (sol.dd k)) :=
  Iff.rfl

/-- Set of achievable threshold values `z` in
`\eqref{robust_cmdp_BP_SOCP_formulation_alternate_reformulation}`. -/
@[expose] def altBilinearSOCPFeasibleValues (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)] :
    Set ℝ :=
  {z : ℝ | ∃ (f : StationaryPolicy S A) (sol : BilinearDualBundle S K U.ℓp U.ℓsc),
    sol.z = z ∧ IsAltBilinearSOCPFeasible M₀ U f sol}

theorem altBilinearSOCPFeasibleValues_def (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)] :
    altBilinearSOCPFeasibleValues M₀ U =
      {z : ℝ | ∃ (f : StationaryPolicy S A) (sol : BilinearDualBundle S K U.ℓp U.ℓsc),
        sol.z = z ∧ IsAltBilinearSOCPFeasible M₀ U f sol} :=
  rfl

/-- Extended-real optimal value of
`\eqref{robust_cmdp_BP_SOCP_formulation_alternate_reformulation}`. -/
@[expose] def altBilinearSOCPOptVal (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)] :
    EReal :=
  ⨅ z ∈ altBilinearSOCPFeasibleValues M₀ U, (z : EReal)

theorem altBilinearSOCPOptVal_def (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)] :
    altBilinearSOCPOptVal M₀ U = ⨅ z ∈ altBilinearSOCPFeasibleValues M₀ U, (z : EReal) :=
  rfl

/-- Alternative inner strong-duality threshold equivalence under Assumption 2
(`\gamma^T (I - \alpha P_{\min})^{-1} > 0`) and Assumption 3 (`U.IsStrictlySOCFeasible`)
(`Appendix A`, lines 631–636). -/
theorem altInnerSOCP_le_iff_exists_altBilinearDual (M₀ : ConstrainedMDP S A K)
    (U : TransitionUncertaintySet S A) [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (hirr : ∀ s' : S, 0 < (M₀.γ ᵥ* (1 - M₀.α • U.minTransitionMatrix)⁻¹) s')
    (hslater : U.IsStrictlySOCFeasible)
    (f : StationaryPolicy S A) (cost : ((s : S) × A s) → ℝ) (zVal : ℝ) :
    (∀ wz : InnerSOCPVars S A, IsAltInnerSOCPFeasible M₀ U f wz →
      wz.w ⬝ᵥ stationaryCostVec f cost ≤ zVal) ↔
    (∃ d : BilinearDualVars S U.ℓp U.ℓsc,
      IsBilinearDualBlockFeasible M₀ U f cost d ∧ altBilinearDualObj M₀ U d ≤ zVal) := by
  let wLower : S → ℝ := fun s ↦ (1 - M₀.α) * (M₀.γ ᵥ* (1 - M₀.α • U.minTransitionMatrix)⁻¹) s
  let P := innerMixedSOCPProgram M₀ U f cost wLower
  obtain ⟨u₀, hu₀, hsoc₀⟩ := hslater
  have hP_slater : P.HasRefinedSlater :=
    hasRefinedSlater_innerMixedSOCPProgram_of_w_pos M₀ U f cost wLower (fun s ↦ (hu₀ s).1) hsoc₀
      (fun hu₀' s ↦ one_sub_mul_vecMul_minTransitionMatrix_le_toInnerSOCPVars_w M₀ U f hu₀' s)
      (fun hu₀' s ↦ lt_of_lt_of_le (mul_pos M₀.one_sub_α_pos (hirr s))
        (one_sub_mul_vecMul_minTransitionMatrix_le_toInnerSOCPVars_w M₀ U f hu₀' s))
  have hprimal :
      (∀ wz : InnerSOCPVars S A, IsAltInnerSOCPFeasible M₀ U f wz →
        wz.w ⬝ᵥ stationaryCostVec f cost ≤ zVal) ↔
      (∀ x : (S ⊕ ((s : S) × A s × S)) → ℝ, P.IsPrimalFeasible x → P.c ⬝ᵥ x ≤ zVal) := by
    refine ⟨fun h x hx ↦ ?_, fun h wz hwz ↦ ?_⟩
    · rw [← toInnerPrimalVec_ofInnerPrimalVec x] at hx
      have hwz :=
        (isPrimalFeasible_altInnerMixedSOCPProgram_iff M₀ U f cost (ofInnerPrimalVec x)).mp hx
      rw [← toInnerPrimalVec_ofInnerPrimalVec x, innerMixedSOCPProgram_c_dot M₀ U f cost wLower]
      exact h _ hwz
    · rw [← innerMixedSOCPProgram_c_dot M₀ U f cost wLower wz]
      exact h _ ((isPrimalFeasible_altInnerMixedSOCPProgram_iff M₀ U f cost wz).mpr hwz)
  rw [hprimal, hP_slater.forall_primalObj_le_iff_exists_dualObj_le]
  refine ⟨fun ⟨w, hw, hobj⟩ ↦ ?_, fun ⟨d, hd, hobj⟩ ↦ ?_⟩
  · refine ⟨ofMixedSOCPDualVars U w, ?_, ?_⟩
    · rw [← isDualFeasible_toMixedSOCPDualVars_iff M₀ U f cost wLower,
        toMixedSOCPDualVars_ofMixedSOCPDualVars]
      exact hw
    · rw [← dualObj_toMixedSOCPDualVars_eq_altBilinear M₀ U f cost,
        toMixedSOCPDualVars_ofMixedSOCPDualVars]
      exact hobj
  · refine ⟨toMixedSOCPDualVars U d, ?_, ?_⟩
    · exact (isDualFeasible_toMixedSOCPDualVars_iff M₀ U f cost wLower d).mpr hd
    · rw [dualObj_toMixedSOCPDualVars_eq_altBilinear]
      exact hobj

/-- **Appendix A Theorem 2 (feasible threshold set equality)**: under Assumption 2
(`\gamma^T (I - \alpha P_{\min})^{-1} > 0`) and Assumption 3 (`U.IsStrictlySOCFeasible`), the set
of achievable objective thresholds `z` in the stationary robust CMDP
`\eqref{robust_cmdp_with_stationary_policy}` equals the set of achievable thresholds `z` in the
alternative bilinear–SOCP problem
`\eqref{robust_cmdp_BP_SOCP_formulation_alternate_reformulation}`. -/
theorem robustStationaryFeasibleValues_eq_altBilinearSOCPFeasibleValues
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A)
    [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (hirr : ∀ s' : S, 0 < (M₀.γ ᵥ* (1 - M₀.α • U.minTransitionMatrix)⁻¹) s')
    (hslater : U.IsStrictlySOCFeasible) :
    robustStationaryFeasibleValues M₀ U = altBilinearSOCPFeasibleValues M₀ U := by
  ext z
  simp only [robustStationaryFeasibleValues_def, altBilinearSOCPFeasibleValues_def,
    Set.mem_ofPred_eq, isRobustStationaryFeasible_iff, ConstrainedMDP.objectiveCost_def,
    ConstrainedMDP.constraintCost_def]
  refine exists_congr fun f ↦ ?_
  change ((∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
      (U.cmdp M₀ hu).discountedCost f.toHistoryPolicy M₀.c ≤ z) ∧
    (∀ k : K, ∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
      (U.cmdp M₀ hu).discountedCost f.toHistoryPolicy (M₀.d k) ≤ M₀.ξ k)) ↔ _
  rw [forall_discountedCost_le_iff_forall_altInnerSOCP_le M₀ U hirr f M₀.c z,
    altInnerSOCP_le_iff_exists_altBilinearDual M₀ U hirr hslater f M₀.c z]
  have hcon :
      (∀ k : K, ∀ (u : ((s : S) × A s) → S → ℝ) (hu : U.IsFeasible u),
        (U.cmdp M₀ hu).discountedCost f.toHistoryPolicy (M₀.d k) ≤ M₀.ξ k) ↔
      (∀ k : K, ∃ dk : BilinearDualVars S U.ℓp U.ℓsc,
        IsBilinearDualBlockFeasible M₀ U f (M₀.d k) dk ∧
        altBilinearDualObj M₀ U dk ≤ M₀.ξ k) := by
    refine forall_congr' fun k ↦ ?_
    rw [forall_discountedCost_le_iff_forall_altInnerSOCP_le M₀ U hirr f (M₀.d k) (M₀.ξ k),
      altInnerSOCP_le_iff_exists_altBilinearDual M₀ U hirr hslater f (M₀.d k) (M₀.ξ k)]
  rw [hcon, Classical.skolem]
  constructor
  · rintro ⟨⟨dc, hdc_feas, hdc_obj⟩, ⟨dd, hdd⟩⟩
    exact ⟨({ z := z, dc := dc, dd := dd } : BilinearDualBundle S K U.ℓp U.ℓsc),
      rfl, hdc_obj, hdc_feas, fun k ↦ (hdd k).2, fun k ↦ (hdd k).1⟩
  · rintro ⟨sol, rfl, hdc_obj, hdc_feas, hdd_obj, hdd_feas⟩
    exact ⟨⟨sol.dc, hdc_feas, hdc_obj⟩, ⟨sol.dd, fun k ↦ ⟨hdd_feas k, hdd_obj k⟩⟩⟩

/-- **Appendix A Theorem 2 (`EReal` optimal value equality)**: under Assumption 2 and Assumption
3, the optimal value
of the stationary robust CMDP `\eqref{robust_cmdp_with_stationary_policy}` equals the optimal value
of the alternative bilinear–SOCP reformulation
`\eqref{robust_cmdp_BP_SOCP_formulation_alternate_reformulation}`. -/
theorem robustStationaryOptVal_eq_altBilinearSOCPOptVal
    (M₀ : ConstrainedMDP S A K) (U : TransitionUncertaintySet S A)
    [∀ s, Fintype (U.ℓp s)] [∀ s, Fintype (U.ℓsc s)]
    (hirr : ∀ s' : S, 0 < (M₀.γ ᵥ* (1 - M₀.α • U.minTransitionMatrix)⁻¹) s')
    (hslater : U.IsStrictlySOCFeasible) :
    robustStationaryOptVal M₀ U = altBilinearSOCPOptVal M₀ U := by
  rw [robustStationaryOptVal_def, altBilinearSOCPOptVal_def,
    robustStationaryFeasibleValues_eq_altBilinearSOCPFeasibleValues M₀ U hirr hslater]

end Theorem2

end Papers.arxiv_2503_12238

end
