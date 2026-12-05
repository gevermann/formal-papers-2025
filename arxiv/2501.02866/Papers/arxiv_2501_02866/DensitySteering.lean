module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas,
   "Constrained Multi-Modal Density Control of Linear Systems via Covariance Steering Theory",
   arXiv:2501.02866v1, https://arxiv.org/abs/2501.02866. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2501_02866.GmmWasserstein
public import Papers.arxiv_2501_02866.LinearSystem

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Randomized Control Policies, Density Steering Formulations, and Physical System Models

Formalization of randomized Markov control policies, state probability law propagation, expected
stage/terminal/total quadratic costs, Problems 1–5 (hard-constrained, soft-constrained,
total-cost-constrained, step-cost-constrained GMM density steering, and Gaussian covariance
steering), and the 2D single-integrator and 4D planar double-integrator physical models from
Section 2, Section 3, and Section 8 of Balci and Bakolas, *Constrained Multi-Modal Density Control
of Linear Systems via Covariance Steering Theory* (`arXiv:2501.02866v1`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2501_02866.jointPolicyMeasure`, `stateLawAt`, `terminalStateLaw`,
  `expectedStepCost`, `expectedTerminalCost`, `expectedTotalCost`, `expectedTotalCost_eq_add_sum`.
- `Papers.arxiv_2501_02866.IsHardGmmPolicyFeasible`, `softGmmPolicyObjective`,
  `IsTotalCostGmmPolicyFeasible`, `IsStepCostGmmPolicyFeasible`, `IsGaussianCovSteeringFeasible`.
- `Papers.arxiv_2501_02866.singleIntegrator2D`, `isControllable_singleIntegrator2D`,
  `singleIntegrator2DCost`, `doubleIntegrator4D`, `isControllable_doubleIntegrator4D`,
  `doubleIntegrator4DCost`.

## Source correspondence

- `\eqref{eq:hard-problem-init-constr}`–`\eqref{eq:hard-problem-policy-constr}`:
  `jointPolicyMeasure`, `stateLawAt`, `terminalStateLaw`.
- `\label{prob:hard-GMM-density-steering}`: `IsHardGmmPolicyFeasible`.
- `\label{prob:soft-GMM-density-steering}`: `softGmmPolicyObjective`.
- `\label{prob:total-cost-constrained-GMM-density-steering}`: `IsTotalCostGmmPolicyFeasible`.
- `\label{prob:step-cost-constrained-GMM-density-steering}`: `IsStepCostGmmPolicyFeasible`.
- `\label{prob:covariance-steering}`: `IsGaussianCovSteeringFeasible`.
- `\label{s:num-exp-prob1}`, `\label{s:num-exp-prob23}`: `singleIntegrator2D`,
  `isControllable_singleIntegrator2D`, `singleIntegrator2DCost`.
- `\label{s:num-exp-prob4}`: `doubleIntegrator4D`, `isControllable_doubleIntegrator4D`,
  `doubleIntegrator4DCost`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2501_02866

/-! ### 1. Randomized Control Policies and Density Steering Formulations -/

section PoliciesAndProblems

variable {N n m : ℕ}

/-- Joint probability law $\mu_0 \otimes_{\mathrm{m}} \pi$ on initial state and stacked horizon
control `(x₀, U)` induced by initial state distribution `μ₀` and randomized policy kernel `π`. -/
def jointPolicyMeasure (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m)) :=
  μ₀.compProd π

theorem jointPolicyMeasure_def (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    jointPolicyMeasure μ₀ π = μ₀.compProd π := rfl

/-- `jointPolicyMeasure μ₀ π` is a probability measure for probability `μ₀` and Markov `π`. -/
instance instIsProbabilityMeasureJointPolicyMeasure
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ₀]
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)))
    [ProbabilityTheory.IsMarkovKernel π] :
    IsProbabilityMeasure (jointPolicyMeasure μ₀ π) := by
  unfold jointPolicyMeasure; infer_instance

@[simp, grind =]
theorem fst_jointPolicyMeasure
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ₀]
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)))
    [ProbabilityTheory.IsMarkovKernel π] :
    (jointPolicyMeasure μ₀ π).fst = μ₀ :=
  Measure.fst_compProd μ₀ π

/-- Induced state probability distribution at time step `k : Fin (N + 1)` under initial law `μ₀`
and randomized control policy `π`. -/
def stateLawAt (sys : LinearDynamics N n m) (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)))
    (k : Fin (N + 1)) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (jointPolicyMeasure μ₀ π).map (fun p ↦ stateTraj sys p.1 (unstackControl p.2) k)

theorem stateLawAt_def (sys : LinearDynamics N n m) (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)))
    (k : Fin (N + 1)) :
    stateLawAt sys μ₀ π k =
      (jointPolicyMeasure μ₀ π).map (fun p ↦ stateTraj sys p.1 (unstackControl p.2) k) := rfl

private lemma continuous_jointStateAt (sys : LinearDynamics N n m) (k : Fin (N + 1)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m) ↦
      stateTraj sys p.1 (unstackControl p.2) k) :=
  (continuous_stateTraj_apply sys k).comp
    (continuous_fst.prodMk (continuous_unstackControl.comp continuous_snd))

/-- Every `stateLawAt sys μ₀ π k` is a probability measure for probability `μ₀` and Markov `π`. -/
instance instIsProbabilityMeasureStateLawAt (sys : LinearDynamics N n m)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ₀]
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)))
    [ProbabilityTheory.IsMarkovKernel π] (k : Fin (N + 1)) :
    IsProbabilityMeasure (stateLawAt sys μ₀ π k) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_jointStateAt sys k).measurable.aemeasurable).mpr inferInstance

@[simp, grind =]
theorem stateLawAt_zero (sys : LinearDynamics N n m)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ₀]
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)))
    [ProbabilityTheory.IsMarkovKernel π] :
    stateLawAt sys μ₀ π 0 = μ₀ := by
  simp only [stateLawAt_def, stateTraj_zero]; exact fst_jointPolicyMeasure μ₀ π

/-- Terminal state distribution `stateLawAt sys μ₀ π (Fin.last N)` at horizon `N`. -/
def terminalStateLaw (sys : LinearDynamics N n m) (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  stateLawAt sys μ₀ π (Fin.last N)

theorem terminalStateLaw_def (sys : LinearDynamics N n m)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    terminalStateLaw sys μ₀ π = stateLawAt sys μ₀ π (Fin.last N) := rfl

/-- `terminalStateLaw sys μ₀ π` is a probability measure for probability `μ₀` and Markov `π`. -/
instance instIsProbabilityMeasureTerminalStateLaw (sys : LinearDynamics N n m)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ₀]
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)))
    [ProbabilityTheory.IsMarkovKernel π] :
    IsProbabilityMeasure (terminalStateLaw sys μ₀ π) := by
  unfold terminalStateLaw; infer_instance

/-- Pushforward characterization of `terminalStateLaw` via `stateTransition sys N 0` and
`bnMat sys`. -/
theorem stateLawAt_last_eq (sys : LinearDynamics N n m)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    terminalStateLaw sys μ₀ π =
      (jointPolicyMeasure μ₀ π).map (fun p ↦
        (stateTransition sys N 0).toEuclideanLin p.1 + (bnMat sys).toEuclideanLin p.2) := by
  rw [terminalStateLaw_def, stateLawAt_def]
  refine congrArg (fun f ↦ (jointPolicyMeasure μ₀ π).map f) (funext fun p ↦ ?_)
  rw [stateTraj_last, stackControl_unstackControl]

/-- Expected stage quadratic cost $\mathbb{E}[J_k(x_k, u_k)]$ at step `k : Fin N`. -/
def expectedStepCost (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)))
    (k : Fin N) : ℝ :=
  ∫ p, stepCost cost k (stateTraj sys p.1 (unstackControl p.2) k.castSucc) (unstackControl p.2 k)
    ∂jointPolicyMeasure μ₀ π

theorem expectedStepCost_def (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)))
    (k : Fin N) :
    expectedStepCost sys cost μ₀ π k =
      ∫ p, stepCost cost k (stateTraj sys p.1 (unstackControl p.2) k.castSucc)
        (unstackControl p.2 k) ∂jointPolicyMeasure μ₀ π := rfl

/-- Nonnegativity of `expectedStepCost`. -/
theorem expectedStepCost_nonneg (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)))
    (k : Fin N) : 0 ≤ expectedStepCost sys cost μ₀ π k :=
  integral_nonneg fun p ↦ stepCost_nonneg cost k _ (unstackControl p.2 k)

/-- Expected terminal quadratic cost $\mathbb{E}[J_N(x_N)]$. -/
def expectedTerminalCost (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    ℝ :=
  ∫ p, terminalCost cost (stateTraj sys p.1 (unstackControl p.2) (Fin.last N))
    ∂jointPolicyMeasure μ₀ π

theorem expectedTerminalCost_def (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    expectedTerminalCost sys cost μ₀ π =
      ∫ p, terminalCost cost (stateTraj sys p.1 (unstackControl p.2) (Fin.last N))
        ∂jointPolicyMeasure μ₀ π := rfl

/-- Nonnegativity of `expectedTerminalCost`. -/
theorem expectedTerminalCost_nonneg (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    0 ≤ expectedTerminalCost sys cost μ₀ π :=
  integral_nonneg fun _ ↦ terminalCost_nonneg cost _

/-- Expected total horizon quadratic cost $\mathbb{E}[J(X_{0:N}, U_{0:N-1})]$. -/
def expectedTotalCost (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    ℝ :=
  ∫ p, totalCost cost (stateTraj sys p.1 (unstackControl p.2)) (unstackControl p.2)
    ∂jointPolicyMeasure μ₀ π

theorem expectedTotalCost_def (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    expectedTotalCost sys cost μ₀ π =
      ∫ p, totalCost cost (stateTraj sys p.1 (unstackControl p.2)) (unstackControl p.2)
        ∂jointPolicyMeasure μ₀ π := rfl

/-- Nonnegativity of `expectedTotalCost`. -/
theorem expectedTotalCost_nonneg (sys : LinearDynamics N n m) (cost : QuadraticCost N n m)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    0 ≤ expectedTotalCost sys cost μ₀ π :=
  integral_nonneg fun _ ↦ totalCost_nonneg cost _ _

private lemma integrable_weightedNormSq_of_memLp_two {α ι : Type*} [MeasurableSpace α]
    {ν : Measure α} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    {f : α → EuclideanSpace ℝ ι} (hf : MemLp f 2 ν) :
    Integrable (fun z ↦ weightedNormSq W (f z)) ν := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := W.toEuclideanLin.toContinuousLinearMap
  have hmeas : AEStronglyMeasurable (fun z ↦ weightedNormSq W (f z)) ν :=
    (continuous_weightedNormSq W).comp_aestronglyMeasurable hf.aestronglyMeasurable
  refine Integrable.mono' ((hf.integrable_norm_pow two_ne_zero).const_mul ‖T‖) hmeas
    (.of_forall fun z ↦ ?_)
  calc ‖weightedNormSq W (f z)‖
      = |⟪f z, T (f z)⟫_ℝ| := rfl
    _ ≤ ‖f z‖ * ‖T (f z)‖ := abs_real_inner_le_norm (f z) (T (f z))
    _ ≤ ‖f z‖ * (‖T‖ * ‖f z‖) := mul_le_mul_of_nonneg_left (T.le_opNorm (f z)) (norm_nonneg _)
    _ = ‖T‖ * ‖f z‖ ^ 2 := by ring

private lemma memLp_two_stateTraj_of_memLp_two (sys : LinearDynamics N n m)
    {ν : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m))}
    (hLp : MemLp id 2 ν) (k : Fin (N + 1)) :
    MemLp (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m) ↦
      stateTraj sys p.1 (unstackControl p.2) k) 2 ν := by
  have hx0 : MemLp Prod.fst 2 ν := by simpa using (ContinuousLinearMap.fst ℝ _ _).comp_memLp' hLp
  have hU : MemLp Prod.snd 2 ν := by simpa using (ContinuousLinearMap.snd ℝ _ _).comp_memLp' hLp
  induction k using Fin.induction with
  | zero => simpa [stateTraj_zero] using hx0
  | succ k ih =>
    simp_rw [stateTraj_succ]
    have hA := (sys.A k).toEuclideanLin.toContinuousLinearMap.comp_memLp' ih
    have hproj : MemLp (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m) ↦
        unstackControl p.2 k) 2 ν := by
      simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap',
        toEuclideanLin_projControl] using
        (projControl N m k).toEuclideanLin.toContinuousLinearMap.comp_memLp' hU
    exact hA.add ((sys.B k).toEuclideanLin.toContinuousLinearMap.comp_memLp' hproj)

/-- Finite second joint moment `MemLp id 2 (jointPolicyMeasure μ₀ π)` implies integrability of
every stage quadratic cost `stepCost`. -/
theorem integrable_stepCost_of_memLp_two (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ₀]
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)))
    [ProbabilityTheory.IsFiniteKernel π]
    (hLp : MemLp id 2 (jointPolicyMeasure μ₀ π)) (k : Fin N) :
    Integrable (fun p ↦ stepCost cost k
      (stateTraj sys p.1 (unstackControl p.2) k.castSucc) (unstackControl p.2 k))
      (jointPolicyMeasure μ₀ π) := by
  have hfin : IsFiniteMeasure (jointPolicyMeasure μ₀ π) := by
    unfold jointPolicyMeasure; infer_instance
  have hU : MemLp Prod.snd 2 (jointPolicyMeasure μ₀ π) := by
    simpa using (ContinuousLinearMap.snd ℝ _ _).comp_memLp' hLp
  have huk : MemLp (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N × Fin m) ↦
      unstackControl p.2 k) 2 (jointPolicyMeasure μ₀ π) := by
    simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap',
      toEuclideanLin_projControl] using
      (projControl N m k).toEuclideanLin.toContinuousLinearMap.comp_memLp' hU
  have hxk := (memLp_two_stateTraj_of_memLp_two sys hLp k.castSucc).sub
    (memLp_const (cost.xRef k.castSucc))
  exact (integrable_weightedNormSq_of_memLp_two (cost.R k) huk).add
    (integrable_weightedNormSq_of_memLp_two (cost.Q k.castSucc) hxk)

/-- Finite second joint moment `MemLp id 2 (jointPolicyMeasure μ₀ π)` implies integrability of the
terminal quadratic cost `terminalCost`. -/
theorem integrable_terminalCost_of_memLp_two (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ₀]
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)))
    [ProbabilityTheory.IsFiniteKernel π]
    (hLp : MemLp id 2 (jointPolicyMeasure μ₀ π)) :
    Integrable (fun p ↦ terminalCost cost
      (stateTraj sys p.1 (unstackControl p.2) (Fin.last N)))
      (jointPolicyMeasure μ₀ π) := by
  have hfin : IsFiniteMeasure (jointPolicyMeasure μ₀ π) := by
    unfold jointPolicyMeasure; infer_instance
  have hxN := (memLp_two_stateTraj_of_memLp_two sys hLp (Fin.last N)).sub
    (memLp_const (cost.xRef (Fin.last N)))
  exact integrable_weightedNormSq_of_memLp_two (cost.Q (Fin.last N)) hxN

/-- Finite second joint moment `MemLp id 2 (jointPolicyMeasure μ₀ π)` implies integrability of the
total horizon quadratic cost `totalCost`. -/
theorem integrable_totalCost_of_memLp_two (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ₀]
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)))
    [ProbabilityTheory.IsFiniteKernel π]
    (hLp : MemLp id 2 (jointPolicyMeasure μ₀ π)) :
    Integrable (fun p ↦ totalCost cost
      (stateTraj sys p.1 (unstackControl p.2)) (unstackControl p.2))
      (jointPolicyMeasure μ₀ π) :=
  (integrable_terminalCost_of_memLp_two sys cost μ₀ π hLp).add
    (integrable_finsetSum Finset.univ fun k _ ↦
      integrable_stepCost_of_memLp_two sys cost μ₀ π hLp k)

/-- Under `MemLp id 2 (jointPolicyMeasure μ₀ π)`, `expectedTotalCost` decomposes as
`expectedTerminalCost` plus the sum of `expectedStepCost` over `k : Fin N`. -/
theorem expectedTotalCost_eq_add_sum (sys : LinearDynamics N n m)
    (cost : QuadraticCost N n m) (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ₀]
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m)))
    [ProbabilityTheory.IsFiniteKernel π]
    (hLp : MemLp id 2 (jointPolicyMeasure μ₀ π)) :
    expectedTotalCost sys cost μ₀ π =
      expectedTerminalCost sys cost μ₀ π + ∑ k : Fin N, expectedStepCost sys cost μ₀ π k := by
  rw [expectedTotalCost_def]
  simp_rw [totalCost_def]
  rw [integral_add (integrable_terminalCost_of_memLp_two sys cost μ₀ π hLp)
      (integrable_finsetSum Finset.univ fun k _ ↦
        integrable_stepCost_of_memLp_two sys cost μ₀ π hLp k),
    integral_finsetSum Finset.univ fun k _ ↦
      integrable_stepCost_of_memLp_two sys cost μ₀ π hLp k]
  rfl

/-- Feasibility predicate for hard-constrained GMM density steering: `π` is a Markov policy kernel
with finite second joint moment steering initial GMM `g₀` exactly to desired terminal GMM `gd`. -/
def IsHardGmmPolicyFeasible {r t : ℕ}
    (sys : LinearDynamics N n m) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    Prop :=
  ProbabilityTheory.IsMarkovKernel π ∧
    MemLp id 2 (jointPolicyMeasure g₀.toMeasure π) ∧
    terminalStateLaw sys g₀.toMeasure π = gd.toMeasure

theorem isHardGmmPolicyFeasible_def {r t : ℕ}
    (sys : LinearDynamics N n m) (g₀ : GaussianMixture r n) (gd : GaussianMixture t n)
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    IsHardGmmPolicyFeasible sys g₀ gd π =
      (ProbabilityTheory.IsMarkovKernel π ∧
        MemLp id 2 (jointPolicyMeasure g₀.toMeasure π) ∧
        terminalStateLaw sys g₀.toMeasure π = gd.toMeasure) := rfl

@[simp, grind =]
theorem isHardGmmPolicyFeasible_iff {r t : ℕ}
    {sys : LinearDynamics N n m} {g₀ : GaussianMixture r n} {gd : GaussianMixture t n}
    {π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))} :
    IsHardGmmPolicyFeasible sys g₀ gd π ↔
      ProbabilityTheory.IsMarkovKernel π ∧
        MemLp id 2 (jointPolicyMeasure g₀.toMeasure π) ∧
        terminalStateLaw sys g₀.toMeasure π = gd.toMeasure := Iff.rfl

/-- Objective functional $\mathbb{E}[J(X_{0:N}, U_{0:N-1})] + \kappa W_{\mathrm{GMM}}^2(g_N, g_d)$
for soft-constrained GMM density steering when the terminal state follows GMM `gN`. -/
def softGmmPolicyObjective {r q t : ℕ}
    (sys : LinearDynamics N n m) (cost : QuadraticCost N n m) (κ : ℝ)
    (g₀ : GaussianMixture r n) (gN : GaussianMixture q n) (gd : GaussianMixture t n)
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    ℝ :=
  expectedTotalCost sys cost g₀.toMeasure π + κ * gmmWassersteinSq gN gd

theorem softGmmPolicyObjective_def {r q t : ℕ}
    (sys : LinearDynamics N n m) (cost : QuadraticCost N n m) (κ : ℝ)
    (g₀ : GaussianMixture r n) (gN : GaussianMixture q n) (gd : GaussianMixture t n)
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    softGmmPolicyObjective sys cost κ g₀ gN gd π =
      expectedTotalCost sys cost g₀.toMeasure π + κ * gmmWassersteinSq gN gd := rfl

/-- Nonnegativity of `softGmmPolicyObjective` for nonnegative penalty weight `0 ≤ κ`. -/
theorem softGmmPolicyObjective_nonneg {r q t : ℕ}
    (sys : LinearDynamics N n m) (cost : QuadraticCost N n m) {κ : ℝ} (hκ : 0 ≤ κ)
    (g₀ : GaussianMixture r n) (gN : GaussianMixture q n) (gd : GaussianMixture t n)
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    0 ≤ softGmmPolicyObjective sys cost κ g₀ gN gd π :=
  add_nonneg (expectedTotalCost_nonneg sys cost g₀.toMeasure π)
    (mul_nonneg hκ (gmmWassersteinSq_nonneg gN gd))

/-- Feasibility predicate for total-cost-constrained GMM density steering: `π` is a Markov policy
kernel with finite second joint moment steering `g₀` to terminal GMM `gN` while keeping expected
total quadratic cost at most `κ`. -/
def IsTotalCostGmmPolicyFeasible {r q : ℕ}
    (sys : LinearDynamics N n m) (cost : QuadraticCost N n m) (κ : ℝ)
    (g₀ : GaussianMixture r n) (gN : GaussianMixture q n)
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    Prop :=
  ProbabilityTheory.IsMarkovKernel π ∧
    MemLp id 2 (jointPolicyMeasure g₀.toMeasure π) ∧
    terminalStateLaw sys g₀.toMeasure π = gN.toMeasure ∧
    expectedTotalCost sys cost g₀.toMeasure π ≤ κ

theorem isTotalCostGmmPolicyFeasible_def {r q : ℕ}
    (sys : LinearDynamics N n m) (cost : QuadraticCost N n m) (κ : ℝ)
    (g₀ : GaussianMixture r n) (gN : GaussianMixture q n)
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    IsTotalCostGmmPolicyFeasible sys cost κ g₀ gN π =
      (ProbabilityTheory.IsMarkovKernel π ∧
        MemLp id 2 (jointPolicyMeasure g₀.toMeasure π) ∧
        terminalStateLaw sys g₀.toMeasure π = gN.toMeasure ∧
        expectedTotalCost sys cost g₀.toMeasure π ≤ κ) := rfl

@[simp, grind =]
theorem isTotalCostGmmPolicyFeasible_iff {r q : ℕ}
    {sys : LinearDynamics N n m} {cost : QuadraticCost N n m} {κ : ℝ}
    {g₀ : GaussianMixture r n} {gN : GaussianMixture q n}
    {π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))} :
    IsTotalCostGmmPolicyFeasible sys cost κ g₀ gN π ↔
      ProbabilityTheory.IsMarkovKernel π ∧
        MemLp id 2 (jointPolicyMeasure g₀.toMeasure π) ∧
        terminalStateLaw sys g₀.toMeasure π = gN.toMeasure ∧
        expectedTotalCost sys cost g₀.toMeasure π ≤ κ := Iff.rfl

/-- Feasibility predicate for step-cost-constrained GMM density steering: `π` is a Markov policy
kernel with finite second joint moment steering `g₀` to terminal GMM `gN` while keeping expected
stage cost `expectedStepCost sys cost g₀.toMeasure π k` at most `κ k` at every step `k : Fin N`. -/
def IsStepCostGmmPolicyFeasible {r q : ℕ}
    (sys : LinearDynamics N n m) (cost : QuadraticCost N n m) (κ : Fin N → ℝ)
    (g₀ : GaussianMixture r n) (gN : GaussianMixture q n)
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    Prop :=
  ProbabilityTheory.IsMarkovKernel π ∧
    MemLp id 2 (jointPolicyMeasure g₀.toMeasure π) ∧
    terminalStateLaw sys g₀.toMeasure π = gN.toMeasure ∧
    ∀ k : Fin N, expectedStepCost sys cost g₀.toMeasure π k ≤ κ k

theorem isStepCostGmmPolicyFeasible_def {r q : ℕ}
    (sys : LinearDynamics N n m) (cost : QuadraticCost N n m) (κ : Fin N → ℝ)
    (g₀ : GaussianMixture r n) (gN : GaussianMixture q n)
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    IsStepCostGmmPolicyFeasible sys cost κ g₀ gN π =
      (ProbabilityTheory.IsMarkovKernel π ∧
        MemLp id 2 (jointPolicyMeasure g₀.toMeasure π) ∧
        terminalStateLaw sys g₀.toMeasure π = gN.toMeasure ∧
        ∀ k : Fin N, expectedStepCost sys cost g₀.toMeasure π k ≤ κ k) := rfl

@[simp, grind =]
theorem isStepCostGmmPolicyFeasible_iff {r q : ℕ}
    {sys : LinearDynamics N n m} {cost : QuadraticCost N n m} {κ : Fin N → ℝ}
    {g₀ : GaussianMixture r n} {gN : GaussianMixture q n}
    {π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))} :
    IsStepCostGmmPolicyFeasible sys cost κ g₀ gN π ↔
      ProbabilityTheory.IsMarkovKernel π ∧
        MemLp id 2 (jointPolicyMeasure g₀.toMeasure π) ∧
        terminalStateLaw sys g₀.toMeasure π = gN.toMeasure ∧
        ∀ k : Fin N, expectedStepCost sys cost g₀.toMeasure π k ≤ κ k := Iff.rfl

/-- Feasibility predicate for unimodal Gaussian covariance steering: `π` is a Markov policy kernel
with finite second joint moment steering `multivariateGaussian μ₀ S₀` to
`multivariateGaussian μd Sd`. -/
def IsGaussianCovSteeringFeasible (sys : LinearDynamics N n m)
    (μ₀ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (μd : EuclideanSpace ℝ (Fin n)) (Sd : Matrix (Fin n) (Fin n) ℝ)
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    Prop :=
  ProbabilityTheory.IsMarkovKernel π ∧
    MemLp id 2 (jointPolicyMeasure (multivariateGaussian μ₀ S₀) π) ∧
    terminalStateLaw sys (multivariateGaussian μ₀ S₀) π = multivariateGaussian μd Sd

theorem isGaussianCovSteeringFeasible_def (sys : LinearDynamics N n m)
    (μ₀ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (μd : EuclideanSpace ℝ (Fin n)) (Sd : Matrix (Fin n) (Fin n) ℝ)
    (π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))) :
    IsGaussianCovSteeringFeasible sys μ₀ S₀ μd Sd π =
      (ProbabilityTheory.IsMarkovKernel π ∧
        MemLp id 2 (jointPolicyMeasure (multivariateGaussian μ₀ S₀) π) ∧
        terminalStateLaw sys (multivariateGaussian μ₀ S₀) π = multivariateGaussian μd Sd) := rfl

@[simp, grind =]
theorem isGaussianCovSteeringFeasible_iff
    {sys : LinearDynamics N n m}
    {μ₀ : EuclideanSpace ℝ (Fin n)} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {μd : EuclideanSpace ℝ (Fin n)} {Sd : Matrix (Fin n) (Fin n) ℝ}
    {π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin N × Fin m))} :
    IsGaussianCovSteeringFeasible sys μ₀ S₀ μd Sd π ↔
      ProbabilityTheory.IsMarkovKernel π ∧
        MemLp id 2 (jointPolicyMeasure (multivariateGaussian μ₀ S₀) π) ∧
        terminalStateLaw sys (multivariateGaussian μ₀ S₀) π = multivariateGaussian μd Sd :=
  Iff.rfl

end PoliciesAndProblems

/-! ### 2. Concrete 2D Single-Integrator and 4D Planar Double-Integrator Models -/

section PhysicalSystems

/-- Discrete-time 2D single-integrator linear dynamics $A_k = I_2$, $B_k = \Delta t \, I_2$ over
horizon `N` with step size `dt`. -/
def singleIntegrator2D (N : ℕ) (dt : ℝ) : LinearDynamics N 2 2 where
  A := fun _ ↦ 1
  B := fun _ ↦ dt • 1

theorem singleIntegrator2D_def (N : ℕ) (dt : ℝ) :
    singleIntegrator2D N dt = { A := fun _ ↦ 1, B := fun _ ↦ dt • 1 } := rfl

@[simp, grind =]
theorem singleIntegrator2D_A (N : ℕ) (dt : ℝ) (k : Fin N) :
    (singleIntegrator2D N dt).A k = 1 := rfl

@[simp, grind =]
theorem singleIntegrator2D_B (N : ℕ) (dt : ℝ) (k : Fin N) :
    (singleIntegrator2D N dt).B k = dt • 1 := rfl

@[simp, grind =]
theorem stateTransition_singleIntegrator2D (N : ℕ) (dt : ℝ) (k₂ k₁ : ℕ) :
    stateTransition (singleIntegrator2D N dt) k₂ k₁ = 1 := by
  induction k₂ with
  | zero => exact stateTransition_of_le _ (Nat.zero_le _)
  | succ k ih =>
    rw [stateTransition_def]
    simp only [Nat.add_sub_cancel, singleIntegrator2D_A, dite_eq_ite, ite_self, Matrix.one_mul,
      ih]

/-- Closed-form controllability Gramian $\mathcal{G}_{N:0} = (N \Delta t^2) I_2$ for the 2D single
integrator. -/
@[simp, grind =]
theorem controllabilityGramian_singleIntegrator2D (N : ℕ) (dt : ℝ) :
    controllabilityGramian (singleIntegrator2D N dt) =
      (N * dt ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [controllabilityGramian_def]
  have hterm : ∀ k : Fin N,
      stateTransition (singleIntegrator2D N dt) N (k.val + 1) *
          (singleIntegrator2D N dt).B k * ((singleIntegrator2D N dt).B k)ᵀ *
          (stateTransition (singleIntegrator2D N dt) N (k.val + 1))ᵀ =
        (dt ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun _ ↦ by
    simp [sq, smul_smul]
  simp_rw [hterm]
  ext i j
  simp only [Matrix.sum_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The 2D single integrator `singleIntegrator2D N dt` is controllable whenever `0 < N` and
`dt ≠ 0`. -/
theorem isControllable_singleIntegrator2D {N : ℕ} {dt : ℝ} (hN : 0 < N) (hdt : dt ≠ 0) :
    (singleIntegrator2D N dt).IsControllable := by
  rw [isControllable_iff_posDef, controllabilityGramian_singleIntegrator2D]
  exact Matrix.PosDef.one.smul (mul_pos (Nat.cast_pos.mpr hN) (sq_pos_of_ne_zero hdt))

/-- Exact characterization: `singleIntegrator2D N dt` is controllable if and only if `0 < N` and
`dt ≠ 0`. -/
theorem isControllable_singleIntegrator2D_iff {N : ℕ} {dt : ℝ} :
    (singleIntegrator2D N dt).IsControllable ↔ 0 < N ∧ dt ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hN, hdt⟩ ↦ isControllable_singleIntegrator2D hN hdt⟩
  by_contra! hnot
  rw [isControllable_iff, controllabilityGramian_singleIntegrator2D] at h
  rcases eq_or_ne N 0 with rfl | hN
  · simp at h
  · rw [hnot (Nat.pos_of_ne_zero hN)] at h
    simp at h

/-- Isotropic quadratic cost on the 2D single integrator with $R_k = I_2$, state weight
$Q_k = q_{\mathrm{w}} I_2$ (`0 ≤ qWeight`), and zero reference trajectory $x'_k = 0$. -/
def singleIntegrator2DCost (N : ℕ) (qWeight : ℝ) (hq : 0 ≤ qWeight) : QuadraticCost N 2 2 where
  R := fun _ ↦ 1
  Q := fun _ ↦ qWeight • 1
  xRef := 0
  posDef_R := fun _ ↦ Matrix.PosDef.one
  posSemidef_Q := fun _ ↦ Matrix.PosSemidef.one.smul hq

theorem singleIntegrator2DCost_def (N : ℕ) (qWeight : ℝ) (hq : 0 ≤ qWeight) :
    singleIntegrator2DCost N qWeight hq =
      { R := fun _ ↦ 1, Q := fun _ ↦ qWeight • 1, xRef := 0,
        posDef_R := fun _ ↦ Matrix.PosDef.one,
        posSemidef_Q := fun _ ↦ Matrix.PosSemidef.one.smul hq } := rfl

/-- Non-vacuity witness: on `singleIntegrator2D N 1`, the zero deterministic feedback policy is
feasible for `IsGaussianCovSteeringFeasible` on any Gaussian distribution. -/
theorem exists_isGaussianCovSteeringFeasible_singleIntegrator2D (N : ℕ)
    (μ₀ : EuclideanSpace ℝ (Fin 2)) (S₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin N × Fin 2)),
      IsGaussianCovSteeringFeasible (singleIntegrator2D N 1) μ₀ S₀ μ₀ S₀ π := by
  let π : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin N × Fin 2)) :=
    ProbabilityTheory.Kernel.const _ (Measure.dirac 0)
  let inl0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin N × Fin 2) :=
    ContinuousLinearMap.inl ℝ _ _
  have hmap0 : jointPolicyMeasure (multivariateGaussian μ₀ S₀) π =
      (multivariateGaussian μ₀ S₀).map inl0 := by
    rw [jointPolicyMeasure_def, Measure.compProd_const, Measure.prod_dirac]; rfl
  refine ⟨π, inferInstance, ?_, ?_⟩
  · rw [hmap0, memLp_map_measure_iff aestronglyMeasurable_id inl0.measurable.aemeasurable]
    exact inl0.comp_memLp' IsGaussian.memLp_two_id
  · rw [stateLawAt_last_eq, hmap0, Measure.map_map (by fun_prop) inl0.measurable]
    have hid : ((fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin N × Fin 2) ↦
          (stateTransition (singleIntegrator2D N 1) N 0).toEuclideanLin p.1 +
            (bnMat (singleIntegrator2D N 1)).toEuclideanLin p.2) ∘ inl0) = id := by
      ext x i; simp [inl0]
    rw [hid, Measure.map_id]

/-- Discrete-time 4D planar double-integrator drone dynamics from Section 8.C with state $x_k =
[p_x, p_y, v_x, v_y]^\top \in \mathbb{R}^4$,
input $u_k = [a_x, a_y]^\top \in \mathbb{R}^2$,
$A_k = \begin{bmatrix} I_2 & \Delta t \, I_2 \\ 0 & I_2 \end{bmatrix}$, and
$B_k = \begin{bmatrix} (\Delta t^2 / 2) I_2 \\ I_2 \end{bmatrix}$. -/
def doubleIntegrator4D (N : ℕ) (dt : ℝ) : LinearDynamics N 4 2 where
  A := fun _ ↦ Matrix.of fun i j : Fin 4 ↦
    if i = j then 1
    else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3) then dt
    else 0
  B := fun _ ↦ Matrix.of fun (i : Fin 4) (j : Fin 2) ↦
    if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 1) then dt ^ 2 / 2
    else if (i.val = 2 ∧ j.val = 0) ∨ (i.val = 3 ∧ j.val = 1) then 1
    else 0

theorem doubleIntegrator4D_def (N : ℕ) (dt : ℝ) :
    doubleIntegrator4D N dt =
      { A := fun _ ↦ Matrix.of fun i j : Fin 4 ↦
          if i = j then 1
          else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3) then dt
          else 0
        B := fun _ ↦ Matrix.of fun (i : Fin 4) (j : Fin 2) ↦
          if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 1) then dt ^ 2 / 2
          else if (i.val = 2 ∧ j.val = 0) ∨ (i.val = 3 ∧ j.val = 1) then 1
          else 0 } := rfl

/-- Over horizon `N = 2` with nonzero step size `dt ≠ 0`, `doubleIntegrator4D 2 dt` has strictly
positive definite controllability Gramian and is therefore controllable. -/
theorem isControllable_doubleIntegrator4D_two {dt : ℝ} (hdt : dt ≠ 0) :
    (doubleIntegrator4D 2 dt).IsControllable := by
  rw [isControllable_iff_posDef]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_controllabilityGramian _) fun v hv ↦ ?_
  rw [star_trivial]
  have hst21 : stateTransition (doubleIntegrator4D 2 dt) 2 1 =
      (doubleIntegrator4D 2 dt).A 1 := by
    simpa using stateTransition_succ_of_le (doubleIntegrator4D 2 dt)
      (le_rfl : 1 ≤ 1) (by decide : 1 < 2)
  have hquad : v ⬝ᵥ (controllabilityGramian (doubleIntegrator4D 2 dt) *ᵥ v) =
      (dt * (dt / 2 + 1) * v 0 + v 2) ^ 2 +
        (dt ^ 2 / 2 * v 0 + v 2) ^ 2 +
        (dt * (dt / 2 + 1) * v 1 + v 3) ^ 2 +
        (dt ^ 2 / 2 * v 1 + v 3) ^ 2 := by
    rw [controllabilityGramian_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, zero_add, hst21, stateTransition_self]
    simp [doubleIntegrator4D, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  rw [hquad]
  by_contra! hle
  have hnn1 : 0 ≤ (dt * (dt / 2 + 1) * v 0 + v 2) ^ 2 := sq_nonneg _
  have hnn2 : 0 ≤ (dt ^ 2 / 2 * v 0 + v 2) ^ 2 := sq_nonneg _
  have hnn3 : 0 ≤ (dt * (dt / 2 + 1) * v 1 + v 3) ^ 2 := sq_nonneg _
  have hnn4 : 0 ≤ (dt ^ 2 / 2 * v 1 + v 3) ^ 2 := sq_nonneg _
  have hz1 : dt * (dt / 2 + 1) * v 0 + v 2 = 0 :=
    sq_eq_zero_iff.mp (by linarith)
  have hz2 : dt ^ 2 / 2 * v 0 + v 2 = 0 :=
    sq_eq_zero_iff.mp (by linarith)
  have hz3 : dt * (dt / 2 + 1) * v 1 + v 3 = 0 :=
    sq_eq_zero_iff.mp (by linarith)
  have hz4 : dt ^ 2 / 2 * v 1 + v 3 = 0 :=
    sq_eq_zero_iff.mp (by linarith)
  have hv0_mul : dt * v 0 = 0 := by linarith
  have hv0 : v 0 = 0 := (mul_eq_zero.mp hv0_mul).resolve_left hdt
  have hv2 : v 2 = 0 := by rw [hv0] at hz2; linarith
  have hv1_mul : dt * v 1 = 0 := by linarith
  have hv1 : v 1 = 0 := (mul_eq_zero.mp hv1_mul).resolve_left hdt
  have hv3 : v 3 = 0 := by rw [hv1] at hz4; linarith
  apply hv
  ext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2
  · exact hv3

/-- For any horizon `2 ≤ N` and nonzero step size `dt ≠ 0`, the 4D planar double integrator
`doubleIntegrator4D N dt` is controllable (including the drone swarm horizon `N = 8` in
Section 8.C). -/
theorem isControllable_doubleIntegrator4D {N : ℕ} {dt : ℝ} (hN : 2 ≤ N) (hdt : dt ≠ 0) :
    (doubleIntegrator4D N dt).IsControllable := by
  rw [isControllable_iff_posDef]
  have h2 := isControllable_iff_posDef.mp (isControllable_doubleIntegrator4D_two hdt)
  let f : Fin 2 ↪ Fin N :=
    ⟨fun r ↦ ⟨N - 2 + r.val, by omega⟩, fun r₁ r₂ heq ↦ by
      simp only [Fin.mk.injEq] at heq; ext; omega⟩
  have htrans : ∀ r : Fin 2,
      stateTransition (doubleIntegrator4D N dt) N ((f r).val + 1) *
          (doubleIntegrator4D N dt).B (f r) =
        stateTransition (doubleIntegrator4D 2 dt) 2 (r.val + 1) *
          (doubleIntegrator4D 2 dt).B r := by
    intro r
    fin_cases r
    · change stateTransition (doubleIntegrator4D N dt) N ((N - 2 + 0) + 1) *
          (doubleIntegrator4D N dt).B ⟨N - 2 + 0, _⟩ =
        stateTransition (doubleIntegrator4D 2 dt) 2 1 * (doubleIntegrator4D 2 dt).B 0
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := Nat.exists_eq_add_of_le' hN
      have hstN : stateTransition (doubleIntegrator4D (m + 2) dt) (m + 2) ((m + 2 - 2 + 0) + 1) =
          (doubleIntegrator4D (m + 2) dt).A ⟨m + 1, by omega⟩ := by
        have hidx : (m + 2 - 2 + 0) + 1 = m + 1 := by omega
        rw [hidx]
        simpa using stateTransition_succ_of_le (doubleIntegrator4D (m + 2) dt)
          (le_rfl : m + 1 ≤ m + 1) (by omega : m + 1 < m + 2)
      have hst2 : stateTransition (doubleIntegrator4D 2 dt) 2 1 =
          (doubleIntegrator4D 2 dt).A ⟨1, by decide⟩ := by
        simpa using stateTransition_succ_of_le (doubleIntegrator4D 2 dt)
          (le_rfl : 1 ≤ 1) (by decide : 1 < 2)
      rw [hstN, hst2]
      rfl
    · change stateTransition (doubleIntegrator4D N dt) N ((N - 2 + 1) + 1) *
          (doubleIntegrator4D N dt).B ⟨N - 2 + 1, _⟩ =
        stateTransition (doubleIntegrator4D 2 dt) 2 2 * (doubleIntegrator4D 2 dt).B 1
      have hidx : (N - 2 + 1) + 1 = N := by omega
      rw [hidx, stateTransition_self, stateTransition_self]
      rfl
  have hsub : (controllabilityGramian (doubleIntegrator4D N dt) -
      controllabilityGramian (doubleIntegrator4D 2 dt)).PosSemidef := by
    rw [controllabilityGramian_def, controllabilityGramian_def]
    let termN : Fin N → Matrix (Fin 4) (Fin 4) ℝ := fun k ↦
      stateTransition (doubleIntegrator4D N dt) N (k.val + 1) *
        (doubleIntegrator4D N dt).B k * ((doubleIntegrator4D N dt).B k)ᵀ *
        (stateTransition (doubleIntegrator4D N dt) N (k.val + 1))ᵀ
    have hpsdN : ∀ k : Fin N, (termN k).PosSemidef := fun k ↦ by
      let M := stateTransition (doubleIntegrator4D N dt) N (k.val + 1) *
        (doubleIntegrator4D N dt).B k
      have hM : M * Mᴴ = termN k := by
        simp [M, termN, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
          Matrix.mul_assoc]
      rw [← hM]; exact Matrix.posSemidef_self_mul_conjTranspose M
    have heq2 : ∑ r : Fin 2,
        stateTransition (doubleIntegrator4D 2 dt) 2 (r.val + 1) *
          (doubleIntegrator4D 2 dt).B r * ((doubleIntegrator4D 2 dt).B r)ᵀ *
          (stateTransition (doubleIntegrator4D 2 dt) 2 (r.val + 1))ᵀ =
        ∑ k ∈ Finset.univ.map f, termN k := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have ht := htrans r
      calc stateTransition (doubleIntegrator4D 2 dt) 2 (r.val + 1) *
              (doubleIntegrator4D 2 dt).B r * ((doubleIntegrator4D 2 dt).B r)ᵀ *
              (stateTransition (doubleIntegrator4D 2 dt) 2 (r.val + 1))ᵀ
          = (stateTransition (doubleIntegrator4D 2 dt) 2 (r.val + 1) *
              (doubleIntegrator4D 2 dt).B r) *
            (stateTransition (doubleIntegrator4D 2 dt) 2 (r.val + 1) *
              (doubleIntegrator4D 2 dt).B r)ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (stateTransition (doubleIntegrator4D N dt) N ((f r).val + 1) *
              (doubleIntegrator4D N dt).B (f r)) *
            (stateTransition (doubleIntegrator4D N dt) N ((f r).val + 1) *
              (doubleIntegrator4D N dt).B (f r))ᵀ := by rw [ht]
        _ = termN (f r) := by simp [termN, Matrix.transpose_mul, Matrix.mul_assoc]
    change (∑ k : Fin N, termN k - _).PosSemidef
    rw [heq2, ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map f)), add_sub_cancel_right]
    exact Matrix.posSemidef_sum _ fun k _ ↦ hpsdN k
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_controllabilityGramian _) fun v hv ↦ ?_
  rw [star_trivial]
  have hpos := h2.dotProduct_mulVec_pos hv
  rw [star_trivial] at hpos
  have hnonneg := hsub.dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hnonneg
  linarith

/-- Drone-swarm quadratic cost from Section 8.C with control weight
$R_k = r_{\mathrm{w}} I_2$ (`0 < rWeight`), velocity-only state weight
$Q_k = \mathrm{bdiag}(0, q_{\mathrm{w}} I_2)$ (`0 ≤ qWeight`), and $x'_k = 0$. -/
def doubleIntegrator4DCost (N : ℕ) (rWeight : ℝ) (hr : 0 < rWeight)
    (qWeight : ℝ) (hq : 0 ≤ qWeight) : QuadraticCost N 4 2 where
  R := fun _ ↦ rWeight • 1
  Q := fun _ ↦ Matrix.diagonal fun i : Fin 4 ↦ if i.val < 2 then 0 else qWeight
  xRef := 0
  posDef_R := fun _ ↦ Matrix.PosDef.one.smul hr
  posSemidef_Q := fun _ ↦ Matrix.PosSemidef.diagonal fun i ↦ by
    split_ifs
    · exact le_rfl
    · exact hq

theorem doubleIntegrator4DCost_def (N : ℕ) (rWeight : ℝ) (hr : 0 < rWeight)
    (qWeight : ℝ) (hq : 0 ≤ qWeight) :
    doubleIntegrator4DCost N rWeight hr qWeight hq =
      { R := fun _ ↦ rWeight • 1
        Q := fun _ ↦ Matrix.diagonal fun i : Fin 4 ↦ if i.val < 2 then 0 else qWeight
        xRef := 0
        posDef_R := fun _ ↦ Matrix.PosDef.one.smul hr
        posSemidef_Q := fun _ ↦ Matrix.PosSemidef.diagonal fun i ↦ by
          split_ifs
          · exact le_rfl
          · exact hq } := rfl

end PhysicalSystems

end Papers.arxiv_2501_02866

end

end
