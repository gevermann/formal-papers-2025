module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Abdelmouamin Messilem, Guido
   Carnevale, Ruggero Carli, "Distributed Constraint-Coupled Optimization: Harnessing
   ADMM-consensus for robustness", arXiv:2502.06763, https://arxiv.org/abs/2502.06763. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteTimescale.CompositeLyapunov
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2502_06763.ProblemSetup

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Centralized Primal-Dual Consensus Analysis

Formalization of the centralized primal-dual consensus dynamics, its equilibrium characterization,
its global Lipschitz continuity, and its quadratic slow Lyapunov certificate:

* **Centralized aggregate dynamics**: `centralizedDrift`, `centralizedDrift_toLp`,
  `centralizedDrift_fst_blockProj`, `centralizedDrift_snd_agentDualBlock`, `centralizedStep`, and
  `centralizedTraj`.
* **Equilibrium characterization**: `centralizedDrift_eq_zero_iff` and
  `existsUnique_centralizedDrift_eq_zero`, proving that `(xStar, consensusLift N m lamStar)` is the
  unique equilibrium of the centralized drift under `IsProblemAssumptions` and `0 < κ`.
* **Quadratic slow Lyapunov certificate**: `centralizedLyapunov`, `centralizedLyapunovGrad`,
  `hasGradientAt_centralizedLyapunov`, `lipschitzWith_centralizedLyapunovGrad`,
  `hasLipschitzGrad_centralizedLyapunov`, `centralizedLyapunov_quad_bounds`,
  `centralizedLyapunov_quad_bounds_pos`, `inner_centralizedLyapunovGrad_drift_le`,
  `isSlowLyapunov_centralizedLyapunov`, `lemma_centralized_method`,
  `exists_centralized_slowLyapunov`, and `lipschitz_centralizedDrift`.
* **Concrete non-vacuity witness**: `twoAgent_centralizedAnalysis_witness`.

## Source correspondence

Formalizes the centralized primal-dual analysis and its Lyapunov proof in
`main_.tex` (aggregate centralized iteration, unique equilibrium
characterization, quadratic Lyapunov function, Lipschitz gradient bounds, negative-definite drift
inner product, and `Optimization.IsSlowLyapunov` certificate).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open PaperLib
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace NNReal Matrix

namespace Papers.arxiv_2502_06763

/-! ### Helper estimates on consensus and product operators -/

section Helpers

private lemma blockProj_neg {N : ℕ} {n : Fin N → ℕ} (x : PrimalSpace n) (i : Fin N) :
    blockProj (-x) i = -blockProj x i := by
  ext j
  rfl

private lemma inner_inv_nat_consensusLift_eq (N m : ℕ) (u : ConsensusDual m)
    (w : AgentDual N m) :
    ⟪(1 / (N : ℝ)) • consensusLift N m u, w⟫_ℝ = ⟪u, consensusAvg N m w⟫_ℝ := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hw : w = 0 := by
      ext ⟨i, _⟩
      exact Fin.elim0 i
    simp [hw]
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [inner_smul_left, RCLike.conj_to_real, inner_consensusLift_eq, ← mul_assoc,
      one_div_mul_cancel hNne, one_mul]

private lemma inner_right_inv_nat_consensusLift_eq (N m : ℕ) (w : AgentDual N m)
    (u : ConsensusDual m) :
    ⟪w, (1 / (N : ℝ)) • consensusLift N m u⟫_ℝ = ⟪consensusAvg N m w, u⟫_ℝ := by
  rw [real_inner_comm, inner_inv_nat_consensusLift_eq, real_inner_comm]

private lemma norm_consensusAvg_le (N m : ℕ) (v : AgentDual N m) :
    ‖consensusAvg N m v‖ ≤ ‖v‖ := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hv : v = 0 := by
      ext ⟨i, _⟩
      exact Fin.elim0 i
    simp [hv]
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hsq := norm_sq_agentDual_decomp N m v
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have havg_sq : ‖consensusAvg N m v‖ ^ 2 ≤ (N : ℝ) * ‖consensusAvg N m v‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) h1
    have hnn : 0 ≤ ‖consensusDisagree N m v‖ ^ 2 := sq_nonneg _
    linarith only [hsq, havg_sq, hnn]

private lemma norm_consensusDisagree_le (N m : ℕ) (v : AgentDual N m) :
    ‖consensusDisagree N m v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsq := norm_sq_agentDual_decomp N m v
  have hnn : 0 ≤ (N : ℝ) * ‖consensusAvg N m v‖ ^ 2 := by positivity
  linarith only [hsq, hnn]

private lemma norm_inv_nat_consensusLift_le (N m : ℕ) (u : ConsensusDual m) :
    ‖(1 / (N : ℝ)) • consensusLift N m u‖ ≤ ‖u‖ := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, norm_sq_consensusLift]
    have heq : (1 / (N : ℝ)) ^ 2 * ((N : ℝ) * ‖u‖ ^ 2) = (1 / (N : ℝ)) * ‖u‖ ^ 2 := by
      field_simp [hNpos.ne']
    rw [heq]
    have hdiv : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ h1 hNpos.le
    exact mul_le_of_le_one_left (sq_nonneg _) hdiv

private lemma norm_toLp_prod_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (a : E) (b : F) :
    ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
  nlinarith [norm_nonneg a, norm_nonneg b]

end Helpers

/-! ### Centralized aggregate drift and trajectory -/

section CentralizedDynamics

/-- Aggregate centralized primal-dual consensus drift on `WithLp 2 (PrimalSpace n × AgentDual N m)`:
primal component `-totalGrad f_loc χ.fst - (coupledLin A_loc).adjoint (consensusAvg N m χ.snd)` and
dual component
`-κ • consensusDisagree N m χ.snd + (1 / N) • consensusLift N m (coupledLin A_loc χ.fst - b)`. -/
def centralizedDrift {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    WithLp 2 (PrimalSpace n × AgentDual N m) :=
  WithLp.toLp 2
    (-totalGrad f_loc χ.fst - (coupledLin A_loc).adjoint (consensusAvg N m χ.snd),
     -κ • consensusDisagree N m χ.snd +
       (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc χ.fst - b))

/-- Definitional formula for `centralizedDrift`. -/
theorem centralizedDrift_def {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    centralizedDrift f_loc A_loc b κ χ =
      WithLp.toLp 2
        (-totalGrad f_loc χ.fst - (coupledLin A_loc).adjoint (consensusAvg N m χ.snd),
         -κ • consensusDisagree N m χ.snd +
           (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc χ.fst - b)) := rfl

/-- First (primal) component of `centralizedDrift`. -/
@[simp, grind =]
theorem centralizedDrift_fst {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    (centralizedDrift f_loc A_loc b κ χ).fst =
      -totalGrad f_loc χ.fst - (coupledLin A_loc).adjoint (consensusAvg N m χ.snd) := rfl

/-- Second (dual) component of `centralizedDrift`. -/
@[simp, grind =]
theorem centralizedDrift_snd {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    (centralizedDrift f_loc A_loc b κ χ).snd =
      -κ • consensusDisagree N m χ.snd +
        (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc χ.fst - b) := rfl

/-- Evaluation of `centralizedDrift` on a pair `WithLp.toLp 2 (x, lam)`. -/
@[simp]
theorem centralizedDrift_toLp {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ : ℝ)
    (x : PrimalSpace n) (lam : AgentDual N m) :
    centralizedDrift f_loc A_loc b κ (WithLp.toLp 2 (x, lam)) =
      WithLp.toLp 2
        (-totalGrad f_loc x - (coupledLin A_loc).adjoint (consensusAvg N m lam),
         -κ • consensusDisagree N m lam +
           (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc x - b)) := rfl

/-- Agent-wise primal block projection of `centralizedDrift`. -/
theorem centralizedDrift_fst_blockProj {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) (i : Fin N) :
    blockProj (centralizedDrift f_loc A_loc b κ χ).fst i =
      -gradient (f_loc i) (blockProj χ.fst i) -
        (localCoupledLin (A_loc i)).adjoint (consensusAvg N m χ.snd) := by
  rw [centralizedDrift_fst, blockProj_sub, blockProj_neg, blockProj_totalGrad,
    blockProj_coupledLin_adjoint]

/-- Matrix-transpose form of the agent-wise primal block projection of `centralizedDrift`. -/
theorem centralizedDrift_fst_blockProj_transpose {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) (i : Fin N) :
    blockProj (centralizedDrift f_loc A_loc b κ χ).fst i =
      -gradient (f_loc i) (blockProj χ.fst i) -
        localCoupledLin (A_loc i)ᵀ (consensusAvg N m χ.snd) := by
  rw [centralizedDrift_fst_blockProj, localCoupledLin_adjoint_eq_transpose]

/-- Agent-wise dual block projection of `centralizedDrift`. -/
theorem centralizedDrift_snd_agentDualBlock {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) (i : Fin N) :
    agentDualBlock (centralizedDrift f_loc A_loc b κ χ).snd i =
      κ • (consensusAvg N m χ.snd - agentDualBlock χ.snd i) +
        (1 / (N : ℝ)) • (coupledLin A_loc χ.fst - b) :=
  agentDualBlock_consensusLagrangianDualGrad A_loc b κ χ.fst χ.snd i

/-- One forward-Euler step `χ + γ • centralizedDrift f_loc A_loc b κ χ` of the centralized
primal-dual consensus iteration with stepsize `γ : ℝ`. -/
def centralizedStep {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ γ : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    WithLp 2 (PrimalSpace n × AgentDual N m) :=
  χ + γ • centralizedDrift f_loc A_loc b κ χ

/-- Definitional formula for `centralizedStep`. -/
theorem centralizedStep_def {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ γ : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    centralizedStep f_loc A_loc b κ γ χ =
      χ + γ • centralizedDrift f_loc A_loc b κ χ := rfl

/-- First (primal) coordinate of `centralizedStep`. -/
@[simp, grind =]
theorem centralizedStep_fst {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ γ : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    (centralizedStep f_loc A_loc b κ γ χ).fst =
      χ.fst + γ • (centralizedDrift f_loc A_loc b κ χ).fst := rfl

/-- Second (dual) coordinate of `centralizedStep`. -/
@[simp, grind =]
theorem centralizedStep_snd {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ γ : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    (centralizedStep f_loc A_loc b κ γ χ).snd =
      χ.snd + γ • (centralizedDrift f_loc A_loc b κ χ).snd := rfl

/-- Any equilibrium `centralizedDrift f_loc A_loc b κ χ = 0` is a fixed point of
`centralizedStep` for every stepsize `γ`. -/
theorem centralizedStep_eq_self_of_drift_eq_zero {N m : ℕ} {n : Fin N → ℕ}
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    {b : ConsensusDual m} {κ : ℝ} {χ : WithLp 2 (PrimalSpace n × AgentDual N m)}
    (hχ : centralizedDrift f_loc A_loc b κ χ = 0) (γ : ℝ) :
    centralizedStep f_loc A_loc b κ γ χ = χ := by
  simp [centralizedStep_def, hχ]

/-- Discrete-time trajectory `t ↦ χ_t` of the centralized primal-dual consensus iteration starting
at `χ₀ : WithLp 2 (PrimalSpace n × AgentDual N m)`. -/
def centralizedTraj {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ γ : ℝ)
    (χ₀ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    ℕ → WithLp 2 (PrimalSpace n × AgentDual N m)
  | 0 => χ₀
  | t + 1 => centralizedStep f_loc A_loc b κ γ (centralizedTraj f_loc A_loc b κ γ χ₀ t)

/-- Definitional unfolding of `centralizedTraj`. -/
theorem centralizedTraj_def {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ γ : ℝ)
    (χ₀ : WithLp 2 (PrimalSpace n × AgentDual N m)) (t : ℕ) :
    centralizedTraj f_loc A_loc b κ γ χ₀ t = match t with
      | 0 => χ₀
      | k + 1 => centralizedStep f_loc A_loc b κ γ (centralizedTraj f_loc A_loc b κ γ χ₀ k) := by
  cases t <;> rfl

/-- Initial state `t = 0` of `centralizedTraj`. -/
@[simp, grind =]
theorem centralizedTraj_zero {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ γ : ℝ)
    (χ₀ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    centralizedTraj f_loc A_loc b κ γ χ₀ 0 = χ₀ := rfl

/-- One-step recurrence `t + 1` of `centralizedTraj`. -/
@[simp, grind =]
theorem centralizedTraj_succ {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ γ : ℝ)
    (χ₀ : WithLp 2 (PrimalSpace n × AgentDual N m)) (t : ℕ) :
    centralizedTraj f_loc A_loc b κ γ χ₀ (t + 1) =
      centralizedStep f_loc A_loc b κ γ (centralizedTraj f_loc A_loc b κ γ χ₀ t) := rfl

/-- Iteration representation `(centralizedStep f_loc A_loc b κ γ)^[t] χ₀` of `centralizedTraj`. -/
theorem centralizedTraj_eq_iterate {N m : ℕ} {n : Fin N → ℕ}
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) (κ γ : ℝ)
    (χ₀ : WithLp 2 (PrimalSpace n × AgentDual N m)) (t : ℕ) :
    centralizedTraj f_loc A_loc b κ γ χ₀ t =
      (centralizedStep f_loc A_loc b κ γ)^[t] χ₀ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [centralizedTraj_succ, ih, Function.iterate_succ_apply']

end CentralizedDynamics

/-! ### Equilibrium characterization -/

section CentralizedEquilibrium

private lemma dual_drift_eq_zero_iff {N m : ℕ} [NeZero N] {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b : ConsensusDual m) {κ : ℝ} (hκ : 0 < κ)
    (x : PrimalSpace n) (lam : AgentDual N m) :
    -κ • consensusDisagree N m lam +
      (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc x - b) = 0 ↔
      coupledLin A_loc x = b ∧ consensusDisagree N m lam = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hlam⟩ ↦ by simp [hx, hlam]⟩
  have havg := congrArg (consensusAvg N m) h
  rw [map_add, map_smul, map_smul, consensusAvg_consensusDisagree, consensusAvg_consensusLift,
    map_zero, smul_zero, zero_add, smul_eq_zero] at havg
  have hN : (1 / (N : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hsub : coupledLin A_loc x - b = 0 := havg.resolve_left hN
  have hx : coupledLin A_loc x = b := sub_eq_zero.mp hsub
  rw [hsub, map_zero, smul_zero, add_zero, neg_smul, neg_eq_zero, smul_eq_zero] at h
  exact ⟨hx, h.resolve_left hκ.ne'⟩

/-- Equivalence between equilibria of `centralizedDrift` and saddle points of
`consensusLagrangian` under convexity, differentiability, graph connectivity, and `0 < κ`. -/
theorem centralizedDrift_eq_zero_iff_isConsensusSaddlePoint {N m : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} (hG : G.Connected)
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hf_conv : ConvexOn ℝ Set.univ (totalCost f_loc))
    (hf_diff : ∀ i : Fin N, Differentiable ℝ (f_loc i))
    {b : ConsensusDual m} {κ : ℝ} (hκ : 0 < κ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    centralizedDrift f_loc A_loc b κ χ = 0 ↔
      IsConsensusSaddlePoint f_loc A_loc b κ χ.fst χ.snd := by
  have : NeZero N := neZero_of_connected hG
  rw [isConsensusSaddlePoint_iff_kkt hf_conv hf_diff hκ, WithLp.ext_iff, Prod.ext_iff]
  change (centralizedDrift f_loc A_loc b κ χ).fst = 0 ∧
      (centralizedDrift f_loc A_loc b κ χ).snd = 0 ↔ _
  rw [centralizedDrift_fst, centralizedDrift_snd, dual_drift_eq_zero_iff A_loc b hκ]
  refine and_congr_left fun _ ↦ ?_
  have hneg : -totalGrad f_loc χ.fst - (coupledLin A_loc).adjoint (consensusAvg N m χ.snd) =
      -(totalGrad f_loc χ.fst + (coupledLin A_loc).adjoint (consensusAvg N m χ.snd)) := by
    abel
  rw [hneg, neg_eq_zero]

/-- Characterization of the unique equilibrium of `centralizedDrift` in terms of a standard
Lagrangian saddle point `(xStar, lamStar)`. -/
theorem centralizedDrift_eq_zero_iff {N m : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} (hG : G.Connected)
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hAssump : IsProblemAssumptions f_loc A_loc)
    {b : ConsensusDual m} {κ : ℝ} (hκ : 0 < κ)
    {xStar : PrimalSpace n} {lamStar : ConsensusDual m}
    (hstd : IsStdSaddlePoint f_loc A_loc b xStar lamStar)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    centralizedDrift f_loc A_loc b κ χ = 0 ↔
      χ = WithLp.toLp 2 (xStar, consensusLift N m lamStar) := by
  have : NeZero N := neZero_of_connected hG
  obtain ⟨_, _, hconv⟩ := hAssump.strongConvex
  have hf_conv : ConvexOn ℝ Set.univ (totalCost f_loc) :=
    hconv.convexOn fun _ ↦ by positivity
  rw [centralizedDrift_eq_zero_iff_isConsensusSaddlePoint hG hf_conv hAssump.differentiable hκ]
  obtain ⟨hsaddle, huniq⟩ := consensusSaddlePoint_eq_consensusLift hAssump b hstd κ hκ
  rw [WithLp.ext_iff, Prod.ext_iff]
  change IsConsensusSaddlePoint f_loc A_loc b κ χ.fst χ.snd ↔
    χ.fst = xStar ∧ χ.snd = consensusLift N m lamStar
  exact ⟨fun h ↦ huniq χ.fst χ.snd h, fun ⟨hx, hlam⟩ ↦ hx ▸ hlam ▸ hsaddle⟩

/-- Under `G.Connected`, `IsProblemAssumptions f_loc A_loc`, and `0 < κ`, `centralizedDrift`
admits a unique equilibrium `χStar : WithLp 2 (PrimalSpace n × AgentDual N m)`. -/
theorem existsUnique_centralizedDrift_eq_zero {N m : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} (hG : G.Connected)
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hAssump : IsProblemAssumptions f_loc A_loc)
    (b : ConsensusDual m) {κ : ℝ} (hκ : 0 < κ) :
    ∃! χStar : WithLp 2 (PrimalSpace n × AgentDual N m),
      centralizedDrift f_loc A_loc b κ χStar = 0 := by
  obtain ⟨⟨xStar, lamStar⟩, hstd, _⟩ := existsUnique_stdSaddlePoint hAssump b
  refine ⟨WithLp.toLp 2 (xStar, consensusLift N m lamStar), ?_, fun χ hχ ↦ ?_⟩
  · exact (centralizedDrift_eq_zero_iff hG hAssump hκ hstd _).2 rfl
  · exact (centralizedDrift_eq_zero_iff hG hAssump hκ hstd χ).1 hχ

end CentralizedEquilibrium

/-! ### Quadratic slow Lyapunov certificate and Lipschitz drift -/

section CentralizedLyapunov

/-- Quadratic slow Lyapunov function centered at `(xStar, consensusLift N m lamStar)` with
diagonal weight `p : ℝ`. -/
def centralizedLyapunov {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (xStar : PrimalSpace n) (lamStar : ConsensusDual m) (p : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) : ℝ :=
  (p / 2) * ‖χ.fst - xStar‖ ^ 2 + (p / 2) * ‖χ.snd - consensusLift N m lamStar‖ ^ 2 +
    ⟪coupledLin A_loc (χ.fst - xStar), consensusAvg N m (χ.snd - consensusLift N m lamStar)⟫_ℝ

/-- Definitional formula for `centralizedLyapunov`. -/
theorem centralizedLyapunov_def {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (xStar : PrimalSpace n) (lamStar : ConsensusDual m) (p : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    centralizedLyapunov A_loc xStar lamStar p χ =
      (p / 2) * ‖χ.fst - xStar‖ ^ 2 + (p / 2) * ‖χ.snd - consensusLift N m lamStar‖ ^ 2 +
        ⟪coupledLin A_loc (χ.fst - xStar),
          consensusAvg N m (χ.snd - consensusLift N m lamStar)⟫_ℝ := rfl

/-- `centralizedLyapunov` vanishes at `WithLp.toLp 2 (xStar, consensusLift N m lamStar)`. -/
@[simp]
theorem centralizedLyapunov_self {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (xStar : PrimalSpace n) (lamStar : ConsensusDual m) (p : ℝ) :
    centralizedLyapunov A_loc xStar lamStar p
      (WithLp.toLp 2 (xStar, consensusLift N m lamStar)) = 0 := by
  simp [centralizedLyapunov_def]

/-- Exact Hilbert-space gradient of `centralizedLyapunov` on
`WithLp 2 (PrimalSpace n × AgentDual N m)`. -/
def centralizedLyapunovGrad {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (xStar : PrimalSpace n) (lamStar : ConsensusDual m) (p : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    WithLp 2 (PrimalSpace n × AgentDual N m) :=
  WithLp.toLp 2
    (p • (χ.fst - xStar) +
       (coupledLin A_loc).adjoint (consensusAvg N m (χ.snd - consensusLift N m lamStar)),
     p • (χ.snd - consensusLift N m lamStar) +
       (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc (χ.fst - xStar)))

/-- Definitional formula for `centralizedLyapunovGrad`. -/
theorem centralizedLyapunovGrad_def {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (xStar : PrimalSpace n) (lamStar : ConsensusDual m) (p : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    centralizedLyapunovGrad A_loc xStar lamStar p χ =
      WithLp.toLp 2
        (p • (χ.fst - xStar) +
           (coupledLin A_loc).adjoint (consensusAvg N m (χ.snd - consensusLift N m lamStar)),
         p • (χ.snd - consensusLift N m lamStar) +
           (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc (χ.fst - xStar))) := rfl

/-- First (primal) coordinate of `centralizedLyapunovGrad`. -/
@[simp, grind =]
theorem centralizedLyapunovGrad_fst {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (xStar : PrimalSpace n) (lamStar : ConsensusDual m) (p : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    (centralizedLyapunovGrad A_loc xStar lamStar p χ).fst =
      p • (χ.fst - xStar) +
        (coupledLin A_loc).adjoint (consensusAvg N m (χ.snd - consensusLift N m lamStar)) := rfl

/-- Second (dual) coordinate of `centralizedLyapunovGrad`. -/
@[simp, grind =]
theorem centralizedLyapunovGrad_snd {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (xStar : PrimalSpace n) (lamStar : ConsensusDual m) (p : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    (centralizedLyapunovGrad A_loc xStar lamStar p χ).snd =
      p • (χ.snd - consensusLift N m lamStar) +
        (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc (χ.fst - xStar)) := rfl

/-- `centralizedLyapunovGrad` vanishes at `WithLp.toLp 2 (xStar, consensusLift N m lamStar)`. -/
@[simp]
theorem centralizedLyapunovGrad_self {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (xStar : PrimalSpace n) (lamStar : ConsensusDual m) (p : ℝ) :
    centralizedLyapunovGrad A_loc xStar lamStar p
      (WithLp.toLp 2 (xStar, consensusLift N m lamStar)) = 0 := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (centralizedLyapunovGrad A_loc xStar lamStar p
      (WithLp.toLp 2 (xStar, consensusLift N m lamStar))).fst = 0
    simp
  · change (centralizedLyapunovGrad A_loc xStar lamStar p
      (WithLp.toLp 2 (xStar, consensusLift N m lamStar))).snd = 0
    simp

/-- `centralizedLyapunovGrad` is the exact Hilbert-space gradient of `centralizedLyapunov` at every
point `χ : WithLp 2 (PrimalSpace n × AgentDual N m)`. -/
theorem hasGradientAt_centralizedLyapunov {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (xStar : PrimalSpace n) (lamStar : ConsensusDual m) (p : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    HasGradientAt (centralizedLyapunov A_loc xStar lamStar p)
      (centralizedLyapunovGrad A_loc xStar lamStar p χ) χ := by
  let E := WithLp 2 (PrimalSpace n × AgentDual N m)
  let fstL : E →L[ℝ] PrimalSpace n := WithLp.fstL 2 ℝ (PrimalSpace n) (AgentDual N m)
  let sndL : E →L[ℝ] AgentDual N m := WithLp.sndL 2 ℝ (PrimalSpace n) (AgentDual N m)
  set lamLift : AgentDual N m := consensusLift N m lamStar
  set u : PrimalSpace n := χ.fst - xStar
  set v : AgentDual N m := χ.snd - lamLift
  have hfst : HasFDerivAt (fun z : E ↦ z.fst - xStar) fstL χ :=
    (fstL.hasFDerivAt (x := χ)).sub_const xStar
  have hsnd : HasFDerivAt (fun z : E ↦ z.snd - lamLift) sndL χ :=
    (sndL.hasFDerivAt (x := χ)).sub_const lamLift
  have h1 : HasFDerivAt (fun z : E ↦ (p / 2) * ‖z.fst - xStar‖ ^ 2)
      ((p / 2) • (2 • (innerSL ℝ u).comp fstL)) χ :=
    hfst.norm_sq.const_mul (p / 2)
  have h2 : HasFDerivAt (fun z : E ↦ (p / 2) * ‖z.snd - lamLift‖ ^ 2)
      ((p / 2) • (2 • (innerSL ℝ v).comp sndL)) χ :=
    hsnd.norm_sq.const_mul (p / 2)
  have hA : HasFDerivAt (fun z : E ↦ coupledLin A_loc (z.fst - xStar))
      ((coupledLin A_loc).comp fstL) χ :=
    (coupledLin A_loc).hasFDerivAt.comp χ hfst
  have hM : HasFDerivAt (fun z : E ↦ consensusAvg N m (z.snd - lamLift))
      ((consensusAvg N m).comp sndL) χ :=
    (consensusAvg N m).hasFDerivAt.comp χ hsnd
  have h3 := hA.inner ℝ hM
  have hsum := (h1.add h2).add h3
  have hclm :
      ((p / 2) • (2 • (innerSL ℝ u).comp fstL) + (p / 2) • (2 • (innerSL ℝ v).comp sndL)) +
        (fderivInnerCLM ℝ (coupledLin A_loc u, consensusAvg N m v)).comp
          (((coupledLin A_loc).comp fstL).prod ((consensusAvg N m).comp sndL)) =
      innerSL ℝ (centralizedLyapunovGrad A_loc xStar lamStar p χ) := by
    ext h
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, innerSL_apply_apply, fderivInnerCLM_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, WithLp.prod_inner_apply]
    change p / 2 * (2 * ⟪u, h.fst⟫_ℝ) + p / 2 * (2 * ⟪v, h.snd⟫_ℝ) +
        (⟪coupledLin A_loc u, consensusAvg N m h.snd⟫_ℝ +
          ⟪coupledLin A_loc h.fst, consensusAvg N m v⟫_ℝ) =
      ⟪(centralizedLyapunovGrad A_loc xStar lamStar p χ).fst, h.fst⟫_ℝ +
        ⟪(centralizedLyapunovGrad A_loc xStar lamStar p χ).snd, h.snd⟫_ℝ
    have hadj1 : ⟪coupledLin A_loc h.fst, consensusAvg N m v⟫_ℝ =
        ⟪(coupledLin A_loc).adjoint (consensusAvg N m v), h.fst⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    have hadj2 : ⟪coupledLin A_loc u, consensusAvg N m h.snd⟫_ℝ =
        ⟪(1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc u), h.snd⟫_ℝ :=
      (inner_inv_nat_consensusLift_eq N m (coupledLin A_loc u) h.snd).symm
    rw [hadj1, hadj2, centralizedLyapunovGrad_fst, centralizedLyapunovGrad_snd]
    simp_rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    ring
  rw [hclm] at hsum
  exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hsum

/-- Global Lipschitz continuity of `centralizedLyapunovGrad A_loc xStar lamStar p` for `0 ≤ p`
with Lipschitz constant `p + ‖coupledLin A_loc‖`. -/
theorem lipschitzWith_centralizedLyapunovGrad {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (xStar : PrimalSpace n) (lamStar : ConsensusDual m) {p : ℝ} (hp : 0 ≤ p) :
    LipschitzWith ⟨p + ‖coupledLin A_loc‖, add_nonneg hp (norm_nonneg _)⟩
      (centralizedLyapunovGrad A_loc xStar lamStar p) := by
  refine LipschitzWith.of_dist_le_mul fun χ χ' ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  let δ := χ - χ'
  let off : WithLp 2 (PrimalSpace n × AgentDual N m) :=
    WithLp.toLp 2
      ((coupledLin A_loc).adjoint (consensusAvg N m δ.snd),
       (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc δ.fst))
  have hdiff : centralizedLyapunovGrad A_loc xStar lamStar p χ -
      centralizedLyapunovGrad A_loc xStar lamStar p χ' = p • δ + off := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change (centralizedLyapunovGrad A_loc xStar lamStar p χ).fst -
          (centralizedLyapunovGrad A_loc xStar lamStar p χ').fst =
        p • δ.fst + off.fst
      simp only [centralizedLyapunovGrad_fst, WithLp.toLp_fst, WithLp.sub_fst, WithLp.sub_snd,
        δ, off]
      simp only [map_sub, smul_sub]
      abel
    · change (centralizedLyapunovGrad A_loc xStar lamStar p χ).snd -
          (centralizedLyapunovGrad A_loc xStar lamStar p χ').snd =
        p • δ.snd + off.snd
      simp only [centralizedLyapunovGrad_snd, WithLp.toLp_snd, WithLp.sub_fst, WithLp.sub_snd,
        δ, off]
      simp only [map_sub, smul_sub]
      abel
  have hoff_sq : ‖off‖ ^ 2 ≤ (‖coupledLin A_loc‖ * ‖δ‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    dsimp only [off]
    rw [WithLp.toLp_fst, WithLp.toLp_snd]
    have h1 : ‖(coupledLin A_loc).adjoint (consensusAvg N m δ.snd)‖ ≤
        ‖coupledLin A_loc‖ * ‖δ.snd‖ := by
      calc ‖(coupledLin A_loc).adjoint (consensusAvg N m δ.snd)‖
          ≤ ‖(coupledLin A_loc).adjoint‖ * ‖consensusAvg N m δ.snd‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖coupledLin A_loc‖ * ‖consensusAvg N m δ.snd‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ ‖coupledLin A_loc‖ * ‖δ.snd‖ :=
            mul_le_mul_of_nonneg_left (norm_consensusAvg_le N m δ.snd) (norm_nonneg _)
    have h2 : ‖(1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc δ.fst)‖ ≤
        ‖coupledLin A_loc‖ * ‖δ.fst‖ := by
      calc ‖(1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc δ.fst)‖
          ≤ ‖coupledLin A_loc δ.fst‖ := norm_inv_nat_consensusLift_le N m _
        _ ≤ ‖coupledLin A_loc‖ * ‖δ.fst‖ := ContinuousLinearMap.le_opNorm _ _
    have h1sq : ‖(coupledLin A_loc).adjoint (consensusAvg N m δ.snd)‖ ^ 2 ≤
        (‖coupledLin A_loc‖ * ‖δ.snd‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
    have h2sq : ‖(1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc δ.fst)‖ ^ 2 ≤
        (‖coupledLin A_loc‖ * ‖δ.fst‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h2
    calc ‖(coupledLin A_loc).adjoint (consensusAvg N m δ.snd)‖ ^ 2 +
          ‖(1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc δ.fst)‖ ^ 2
        ≤ (‖coupledLin A_loc‖ * ‖δ.snd‖) ^ 2 + (‖coupledLin A_loc‖ * ‖δ.fst‖) ^ 2 :=
          add_le_add h1sq h2sq
      _ = ‖coupledLin A_loc‖ ^ 2 * (‖δ.fst‖ ^ 2 + ‖δ.snd‖ ^ 2) := by ring
      _ = (‖coupledLin A_loc‖ * ‖δ‖) ^ 2 := by
          rw [← WithLp.prod_norm_sq_eq_of_L2 δ]; ring
  have hoff : ‖off‖ ≤ ‖coupledLin A_loc‖ * ‖δ‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hoff_sq
  have hnorm_smul : ‖p • δ‖ = p * ‖δ‖ := by rw [norm_smul, Real.norm_of_nonneg hp]
  have htri : ‖p • δ + off‖ ≤ ‖p • δ‖ + ‖off‖ := norm_add_le _ _
  rw [hdiff]
  change ‖p • δ + off‖ ≤ (p + ‖coupledLin A_loc‖) * ‖δ‖
  linarith

/-- `TauCeti.HasLipschitzGrad` certificate for `centralizedLyapunov A_loc xStar lamStar p`. -/
theorem hasLipschitzGrad_centralizedLyapunov {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (xStar : PrimalSpace n) (lamStar : ConsensusDual m) {p : ℝ} (hp : 0 ≤ p) :
    TauCeti.HasLipschitzGrad (p + ‖coupledLin A_loc‖)
      (centralizedLyapunov A_loc xStar lamStar p)
      (centralizedLyapunovGrad A_loc xStar lamStar p) := by
  refine ⟨add_nonneg hp (norm_nonneg _), fun χ ↦ ?_, fun χ χ' ↦ ?_⟩
  · exact hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_centralizedLyapunov A_loc xStar lamStar p χ)
  · have h := (lipschitzWith_centralizedLyapunovGrad A_loc xStar lamStar hp).dist_le_mul χ χ'
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h

/-- Quadratic sandwich bounds on `centralizedLyapunov A_loc xStar lamStar p` for all `p : ℝ`. -/
theorem centralizedLyapunov_quad_bounds_raw {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (xStar : PrimalSpace n) (lamStar : ConsensusDual m) (p : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    let χStar := WithLp.toLp 2 (xStar, consensusLift N m lamStar)
    ((p - ‖coupledLin A_loc‖) / 2) * ‖χ - χStar‖ ^ 2 ≤
      centralizedLyapunov A_loc xStar lamStar p χ ∧
    centralizedLyapunov A_loc xStar lamStar p χ ≤
      ((p + ‖coupledLin A_loc‖) / 2) * ‖χ - χStar‖ ^ 2 := by
  intro χStar
  let u := χ.fst - xStar
  let v := χ.snd - consensusLift N m lamStar
  have hnorm_sq : ‖χ - χStar‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hcross : |⟪coupledLin A_loc u, consensusAvg N m v⟫_ℝ| ≤
      (‖coupledLin A_loc‖ / 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    calc |⟪coupledLin A_loc u, consensusAvg N m v⟫_ℝ|
        ≤ ‖coupledLin A_loc u‖ * ‖consensusAvg N m v‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖coupledLin A_loc‖ * ‖u‖) * ‖v‖ := by
          gcongr
          · exact ContinuousLinearMap.le_opNorm _ _
          · exact norm_consensusAvg_le N m v
      _ = ‖coupledLin A_loc‖ * (‖u‖ * ‖v‖) := by ring
      _ ≤ ‖coupledLin A_loc‖ * ((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2) := by
          gcongr
          nlinarith only [sq_nonneg (‖u‖ - ‖v‖)]
      _ = (‖coupledLin A_loc‖ / 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
  obtain ⟨hlo, hhi⟩ := abs_le.mp hcross
  rw [centralizedLyapunov_def, hnorm_sq]
  change ((p - ‖coupledLin A_loc‖) / 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
      (p / 2) * ‖u‖ ^ 2 + (p / 2) * ‖v‖ ^ 2 + ⟪coupledLin A_loc u, consensusAvg N m v⟫_ℝ ∧
    (p / 2) * ‖u‖ ^ 2 + (p / 2) * ‖v‖ ^ 2 + ⟪coupledLin A_loc u, consensusAvg N m v⟫_ℝ ≤
      ((p + ‖coupledLin A_loc‖) / 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2)
  constructor <;> linarith only [hlo, hhi]

/-- Quadratic sandwich bounds on `centralizedLyapunov A_loc xStar lamStar p` for any `p : ℝ`. -/
theorem centralizedLyapunov_quad_bounds {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (xStar : PrimalSpace n) (lamStar : ConsensusDual m) (p : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    let χStar := WithLp.toLp 2 (xStar, consensusLift N m lamStar)
    ((p - ‖coupledLin A_loc‖) / 2) * ‖χ - χStar‖ ^ 2 ≤
      centralizedLyapunov A_loc xStar lamStar p χ ∧
    centralizedLyapunov A_loc xStar lamStar p χ ≤
      ((p + ‖coupledLin A_loc‖) / 2) * ‖χ - χStar‖ ^ 2 :=
  centralizedLyapunov_quad_bounds_raw A_loc xStar lamStar p χ

/-- Positive-definite quadratic coercivity and upper growth bounds on `centralizedLyapunov` when
`‖coupledLin A_loc‖ < p`. -/
theorem centralizedLyapunov_quad_bounds_pos {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (xStar : PrimalSpace n) (lamStar : ConsensusDual m) {p : ℝ}
    (hp : ‖coupledLin A_loc‖ < p)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    let χStar := WithLp.toLp 2 (xStar, consensusLift N m lamStar)
    0 < (p - ‖coupledLin A_loc‖) / 2 ∧
    ((p - ‖coupledLin A_loc‖) / 2) * ‖χ - χStar‖ ^ 2 ≤
      centralizedLyapunov A_loc xStar lamStar p χ ∧
    centralizedLyapunov A_loc xStar lamStar p χ ≤
      ((p + ‖coupledLin A_loc‖) / 2) * ‖χ - χStar‖ ^ 2 :=
  ⟨by linarith only [hp], centralizedLyapunov_quad_bounds A_loc xStar lamStar p χ⟩

/-- Exact inner-product identity for `⟪centralizedLyapunovGrad ..., centralizedDrift ...⟫_ℝ`
around a standard Lagrangian saddle point `(xStar, lamStar)`. -/
theorem inner_centralizedLyapunovGrad_drift_eq {N m : ℕ} [NeZero N] {n : Fin N → ℕ}
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hf_conv : ConvexOn ℝ Set.univ (totalCost f_loc))
    (hf_diff : ∀ i : Fin N, Differentiable ℝ (f_loc i))
    {b : ConsensusDual m} (κ p : ℝ)
    {xStar : PrimalSpace n} {lamStar : ConsensusDual m}
    (hstd : IsStdSaddlePoint f_loc A_loc b xStar lamStar)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    ⟪centralizedLyapunovGrad A_loc xStar lamStar p χ,
      centralizedDrift f_loc A_loc b κ χ⟫_ℝ =
      -p * ⟪χ.fst - xStar, totalGrad f_loc χ.fst - totalGrad f_loc xStar⟫_ℝ +
        (1 / (N : ℝ)) * ‖coupledLin A_loc (χ.fst - xStar)‖ ^ 2 -
        ⟪(coupledLin A_loc).adjoint (consensusAvg N m (χ.snd - consensusLift N m lamStar)),
          totalGrad f_loc χ.fst - totalGrad f_loc xStar⟫_ℝ -
        ‖(coupledLin A_loc).adjoint (consensusAvg N m (χ.snd - consensusLift N m lamStar))‖ ^ 2 -
        p * κ * ‖consensusDisagree N m (χ.snd - consensusLift N m lamStar)‖ ^ 2 := by
  set u := χ.fst - xStar
  set v := χ.snd - consensusLift N m lamStar
  set gradDiff := totalGrad f_loc χ.fst - totalGrad f_loc xStar
  obtain ⟨hkkt1, hkkt2⟩ := (isStdSaddlePoint_iff_kkt hf_conv hf_diff b xStar lamStar).1 hstd
  have hg1 : (centralizedDrift f_loc A_loc b κ χ).fst =
      -gradDiff - (coupledLin A_loc).adjoint (consensusAvg N m v) := by
    rw [centralizedDrift_fst]
    have havg : consensusAvg N m χ.snd = consensusAvg N m v + lamStar := by
      simp only [v, map_sub, consensusAvg_consensusLift]
      abel
    rw [havg, map_add]
    have hstar : totalGrad f_loc xStar = -(coupledLin A_loc).adjoint lamStar :=
      eq_neg_of_add_eq_zero_left hkkt1
    dsimp only [gradDiff]
    rw [hstar]
    abel
  have hg2 : (centralizedDrift f_loc A_loc b κ χ).snd =
      -κ • consensusDisagree N m v + (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc u) := by
    rw [centralizedDrift_snd]
    have hdis : consensusDisagree N m χ.snd = consensusDisagree N m v := by
      simp [v]
    have hcon : coupledLin A_loc χ.fst - b = coupledLin A_loc u := by
      simp only [u, map_sub, hkkt2]
    rw [hdis, hcon]
  rw [WithLp.prod_inner_apply]
  change ⟪(centralizedLyapunovGrad A_loc xStar lamStar p χ).fst,
      (centralizedDrift f_loc A_loc b κ χ).fst⟫_ℝ +
    ⟪(centralizedLyapunovGrad A_loc xStar lamStar p χ).snd,
      (centralizedDrift f_loc A_loc b κ χ).snd⟫_ℝ = _
  rw [centralizedLyapunovGrad_fst, centralizedLyapunovGrad_snd, hg1, hg2]
  change ⟪p • u + (coupledLin A_loc).adjoint (consensusAvg N m v),
      -gradDiff - (coupledLin A_loc).adjoint (consensusAvg N m v)⟫_ℝ +
    ⟪p • v + (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc u),
      -κ • consensusDisagree N m v + (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc u)⟫_ℝ = _
  have hfst_in :
      ⟪p • u + (coupledLin A_loc).adjoint (consensusAvg N m v),
        -gradDiff - (coupledLin A_loc).adjoint (consensusAvg N m v)⟫_ℝ =
      -p * ⟪u, gradDiff⟫_ℝ - p * ⟪coupledLin A_loc u, consensusAvg N m v⟫_ℝ -
        ⟪(coupledLin A_loc).adjoint (consensusAvg N m v), gradDiff⟫_ℝ -
        ‖(coupledLin A_loc).adjoint (consensusAvg N m v)‖ ^ 2 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_neg_right, inner_neg_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      ContinuousLinearMap.adjoint_inner_right]
    ring
  have hsnd_in :
      ⟪p • v + (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc u),
        -κ • consensusDisagree N m v + (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc u)⟫_ℝ =
      -p * κ * ‖consensusDisagree N m v‖ ^ 2 + p * ⟪coupledLin A_loc u, consensusAvg N m v⟫_ℝ +
        (1 / (N : ℝ)) * ‖coupledLin A_loc u‖ ^ 2 := by
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_smul_right]
    simp only [RCLike.conj_to_real]
    have h1 : ⟪v, consensusDisagree N m v⟫_ℝ = ‖consensusDisagree N m v‖ ^ 2 :=
      inner_self_consensusDisagree N m v
    have h2 : ⟪v, consensusLift N m (coupledLin A_loc u)⟫_ℝ =
        (N : ℝ) * ⟪coupledLin A_loc u, consensusAvg N m v⟫_ℝ := by
      rw [inner_consensusLift_right, real_inner_comm]
    have h3 : ⟪consensusLift N m (coupledLin A_loc u), consensusDisagree N m v⟫_ℝ = 0 :=
      inner_consensusLift_consensusDisagree N m _ v
    have h4 : ⟪consensusLift N m (coupledLin A_loc u),
        consensusLift N m (coupledLin A_loc u)⟫_ℝ =
        (N : ℝ) * ‖coupledLin A_loc u‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq, norm_sq_consensusLift]
    rw [h1, h2, h3, h4]
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp [hN]
    ring
  rw [hfst_in, hsnd_in]
  ring

private lemma injective_adjoint_of_surjective {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {T : E →L[ℝ] F} (hT : Function.Surjective T) :
    Function.Injective T.adjoint := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, hx⟩ := hT y
  have hsq : ‖y‖ ^ 2 = 0 := by
    calc ‖y‖ ^ 2 = ⟪y, y⟫_ℝ := (real_inner_self_eq_norm_sq y).symm
      _ = ⟪T x, y⟫_ℝ := by rw [hx]
      _ = ⟪x, T.adjoint y⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right T x y).symm
      _ = 0 := by rw [hy, inner_zero_right]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Negative-definite drift inequality `⟪gradW χ, centralizedDrift ... χ⟫_ℝ ≤ -c₁ * ‖χ - χStar‖^2`
for all sufficiently large `p > ‖coupledLin A_loc‖`. -/
theorem inner_centralizedLyapunovGrad_drift_le {N m : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} (hG : G.Connected)
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hAssump : IsProblemAssumptions f_loc A_loc)
    {b : ConsensusDual m} {κ : ℝ} (hκ : 0 < κ)
    {xStar : PrimalSpace n} {lamStar : ConsensusDual m}
    (hstd : IsStdSaddlePoint f_loc A_loc b xStar lamStar) :
    ∃ p₀ : ℝ, ‖coupledLin A_loc‖ ≤ p₀ ∧
      ∀ p : ℝ, p₀ < p → ∃ c₁ > 0,
        ∀ χ : WithLp 2 (PrimalSpace n × AgentDual N m),
          ⟪centralizedLyapunovGrad A_loc xStar lamStar p χ,
            centralizedDrift f_loc A_loc b κ χ⟫_ℝ ≤
            -c₁ * ‖χ - WithLp.toLp 2 (xStar, consensusLift N m lamStar)‖ ^ 2 := by
  have : NeZero N := neZero_of_connected hG
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨μ, hμ, hstrong⟩ := hAssump.strongConvex
  obtain ⟨c, hc, hlip⟩ := hAssump.lipschitzGrad
  have hf_conv : ConvexOn ℝ Set.univ (totalCost f_loc) :=
    hstrong.convexOn fun _ ↦ by positivity
  have hgrad_mono : ∀ x : PrimalSpace n,
      μ * ‖x - xStar‖ ^ 2 ≤ ⟪x - xStar, totalGrad f_loc x - totalGrad f_loc xStar⟫_ℝ := by
    intro x
    have hsc := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hasGradientAt_totalCost hAssump.differentiable z)).1 hstrong xStar
      (mem_univ xStar) x (mem_univ x)
    rwa [real_inner_comm] at hsc
  have hgrad_lip : ∀ x : PrimalSpace n,
      ‖totalGrad f_loc x - totalGrad f_loc xStar‖ ≤ c * ‖x - xStar‖ := by
    intro x
    have h := (lipschitzWith_totalGrad_of_forall hlip).dist_le_mul x xStar
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h
  have hinj : Function.Injective (coupledLin A_loc).adjoint :=
    injective_adjoint_of_surjective hAssump.surjective
  obtain ⟨K, hKpos, hanti⟩ :=
    ((coupledLin A_loc).adjoint : ConsensusDual m →ₗ[ℝ] PrimalSpace n).exists_antilipschitzWith
      (LinearMap.ker_eq_bot.mpr hinj)
  have hK : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.mpr hKpos
  have hadj_lb : ∀ y : ConsensusDual m,
      (1 / (2 * (K : ℝ) ^ 2)) * ‖y‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖(coupledLin A_loc).adjoint y‖ ^ 2 := by
    intro y
    have hy : ‖y‖ ≤ (K : ℝ) * ‖(coupledLin A_loc).adjoint y‖ := by
      simpa [dist_eq_norm] using hanti.le_mul_dist y 0
    have hysq : ‖y‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖(coupledLin A_loc).adjoint y‖ ^ 2 := by
      have hsq := (sq_le_sq₀ (norm_nonneg y) (by positivity)).mpr hy
      rwa [mul_pow] at hsq
    have hdiv : (1 / (2 * (K : ℝ) ^ 2)) * ‖y‖ ^ 2 = ‖y‖ ^ 2 / (2 * (K : ℝ) ^ 2) := by ring
    rw [hdiv, div_le_iff₀ (by positivity)]
    linarith only [hysq]
  let A_op := ‖coupledLin A_loc‖
  let p₀ := max A_op ((A_op ^ 2 / (N : ℝ) + c ^ 2 / 2) / μ)
  refine ⟨p₀, le_max_left _ _, fun p hp ↦ ?_⟩
  have hp_A : A_op < p := (le_max_left _ _).trans_lt hp
  have hp_pos : 0 < p := (norm_nonneg (coupledLin A_loc)).trans_lt hp_A
  have hp_x : (A_op ^ 2 / (N : ℝ) + c ^ 2 / 2) / μ < p := (le_max_right _ _).trans_lt hp
  let αx := p * μ - A_op ^ 2 / (N : ℝ) - c ^ 2 / 2
  have hαx : 0 < αx := by
    have hmul : A_op ^ 2 / (N : ℝ) + c ^ 2 / 2 < p * μ := (div_lt_iff₀ hμ).mp hp_x
    dsimp only [αx]
    linarith only [hmul]
  let σ := 1 / (2 * (K : ℝ) ^ 2)
  have hσ : 0 < σ := by positivity
  let αlam := min (σ / (N : ℝ)) (p * κ)
  have hαlam : 0 < αlam := lt_min (by positivity) (by positivity)
  let c₁ := min αx αlam
  have hc₁ : 0 < c₁ := lt_min hαx hαlam
  refine ⟨c₁, hc₁, fun χ ↦ ?_⟩
  set χStar := WithLp.toLp 2 (xStar, consensusLift N m lamStar)
  set u := χ.fst - xStar
  set v := χ.snd - consensusLift N m lamStar
  set gradDiff := totalGrad f_loc χ.fst - totalGrad f_loc xStar
  have heq : ⟪centralizedLyapunovGrad A_loc xStar lamStar p χ,
      centralizedDrift f_loc A_loc b κ χ⟫_ℝ =
      -p * ⟪u, gradDiff⟫_ℝ +
        (1 / (N : ℝ)) * ‖coupledLin A_loc u‖ ^ 2 -
        ⟪(coupledLin A_loc).adjoint (consensusAvg N m v), gradDiff⟫_ℝ -
        ‖(coupledLin A_loc).adjoint (consensusAvg N m v)‖ ^ 2 -
        p * κ * ‖consensusDisagree N m v‖ ^ 2 :=
    inner_centralizedLyapunovGrad_drift_eq hf_conv hAssump.differentiable κ p hstd χ
  have hterm1 : -p * ⟪u, gradDiff⟫_ℝ ≤ -(p * μ) * ‖u‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (hgrad_mono χ.fst) hp_pos.le
    linarith only [h1]
  have hterm2 : (1 / (N : ℝ)) * ‖coupledLin A_loc u‖ ^ 2 ≤ (A_op ^ 2 / (N : ℝ)) * ‖u‖ ^ 2 := by
    have hAu : ‖coupledLin A_loc u‖ ^ 2 ≤ (A_op * ‖u‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (ContinuousLinearMap.le_opNorm _ _)
    have hmul := mul_le_mul_of_nonneg_left hAu (by positivity : 0 ≤ 1 / (N : ℝ))
    refine hmul.trans_eq ?_
    ring
  have hterm3 : -⟪(coupledLin A_loc).adjoint (consensusAvg N m v), gradDiff⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖(coupledLin A_loc).adjoint (consensusAvg N m v)‖ ^ 2 +
        (c ^ 2 / 2) * ‖u‖ ^ 2 := by
    have hcs : -⟪(coupledLin A_loc).adjoint (consensusAvg N m v), gradDiff⟫_ℝ ≤
        ‖(coupledLin A_loc).adjoint (consensusAvg N m v)‖ * ‖gradDiff‖ := by
      rw [← inner_neg_left]
      simpa [norm_neg] using
        real_inner_le_norm (-(coupledLin A_loc).adjoint (consensusAvg N m v)) gradDiff
    have hyoung : ‖(coupledLin A_loc).adjoint (consensusAvg N m v)‖ * ‖gradDiff‖ ≤
        (1 / 2 : ℝ) * ‖(coupledLin A_loc).adjoint (consensusAvg N m v)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖gradDiff‖ ^ 2 := by
      nlinarith only [sq_nonneg (‖(coupledLin A_loc).adjoint (consensusAvg N m v)‖ - ‖gradDiff‖)]
    have hgd : ‖gradDiff‖ ^ 2 ≤ (c * ‖u‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hgrad_lip χ.fst)
    linarith only [hcs, hyoung, hgd]
  have hterm4 : -(1 / 2 : ℝ) * ‖(coupledLin A_loc).adjoint (consensusAvg N m v)‖ ^ 2 ≤
      -(σ / (N : ℝ)) * ((N : ℝ) * ‖consensusAvg N m v‖ ^ 2) := by
    have hadj := hadj_lb (consensusAvg N m v)
    have hNmul : (σ / (N : ℝ)) * ((N : ℝ) * ‖consensusAvg N m v‖ ^ 2) =
        σ * ‖consensusAvg N m v‖ ^ 2 := by
      field_simp [hNpos.ne']
    linarith only [hadj, hNmul]
  have hlam_sum : -(σ / (N : ℝ)) * ((N : ℝ) * ‖consensusAvg N m v‖ ^ 2) -
      p * κ * ‖consensusDisagree N m v‖ ^ 2 ≤ -αlam * ‖v‖ ^ 2 := by
    have hdecomp := norm_sq_agentDual_decomp N m v
    have h1 : αlam ≤ σ / (N : ℝ) := min_le_left _ _
    have h2 : αlam ≤ p * κ := min_le_right _ _
    have hnn1 : 0 ≤ (N : ℝ) * ‖consensusAvg N m v‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ ‖consensusDisagree N m v‖ ^ 2 := sq_nonneg _
    have hm1 := mul_le_mul_of_nonneg_right h1 hnn1
    have hm2 := mul_le_mul_of_nonneg_right h2 hnn2
    calc -(σ / (N : ℝ)) * ((N : ℝ) * ‖consensusAvg N m v‖ ^ 2) -
          p * κ * ‖consensusDisagree N m v‖ ^ 2
        ≤ -(αlam * ((N : ℝ) * ‖consensusAvg N m v‖ ^ 2)) -
            αlam * ‖consensusDisagree N m v‖ ^ 2 := by linarith only [hm1, hm2]
      _ = -αlam * ((N : ℝ) * ‖consensusAvg N m v‖ ^ 2 + ‖consensusDisagree N m v‖ ^ 2) := by
          ring
      _ = -αlam * ‖v‖ ^ 2 := by rw [← hdecomp]
  have hnorm_tot : ‖χ - χStar‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hc1_x : c₁ ≤ αx := min_le_left _ _
  have hc1_lam : c₁ ≤ αlam := min_le_right _ _
  have h13 : -p * ⟪u, gradDiff⟫_ℝ + (1 / (N : ℝ)) * ‖coupledLin A_loc u‖ ^ 2 -
      ⟪(coupledLin A_loc).adjoint (consensusAvg N m v), gradDiff⟫_ℝ -
      ‖(coupledLin A_loc).adjoint (consensusAvg N m v)‖ ^ 2 ≤
      -αx * ‖u‖ ^ 2 - (1 / 2 : ℝ) * ‖(coupledLin A_loc).adjoint (consensusAvg N m v)‖ ^ 2 := by
    dsimp only [αx]
    linarith only [hterm1, hterm2, hterm3]
  have hfinal : -αx * ‖u‖ ^ 2 - αlam * ‖v‖ ^ 2 ≤ -c₁ * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    nlinarith only [hc1_x, hc1_lam, sq_nonneg ‖u‖, sq_nonneg ‖v‖]
  change ⟪centralizedLyapunovGrad A_loc xStar lamStar p χ,
      centralizedDrift f_loc A_loc b κ χ⟫_ℝ ≤ -c₁ * ‖χ - χStar‖ ^ 2
  rw [heq, hnorm_tot]
  linarith only [h13, hterm4, hlam_sum, hfinal]

/-- Joint negative-definite drift and gradient-to-drift bound `‖gradW χ‖ ≤ c₃ * ‖g χ‖` (with
`c₁, c₃ > 0`) for `centralizedLyapunov`. -/
theorem norm_centralizedLyapunovGrad_le_drift {N m : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} (hG : G.Connected)
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hAssump : IsProblemAssumptions f_loc A_loc)
    {b : ConsensusDual m} {κ : ℝ} (hκ : 0 < κ)
    {xStar : PrimalSpace n} {lamStar : ConsensusDual m}
    (hstd : IsStdSaddlePoint f_loc A_loc b xStar lamStar) :
    ∃ p₀ : ℝ, ‖coupledLin A_loc‖ ≤ p₀ ∧
      ∀ p : ℝ, p₀ < p → ∃ c₁ > 0, ∃ c₃ > 0,
        (∀ χ : WithLp 2 (PrimalSpace n × AgentDual N m),
          ⟪centralizedLyapunovGrad A_loc xStar lamStar p χ,
            centralizedDrift f_loc A_loc b κ χ⟫_ℝ ≤
            -c₁ * ‖χ - WithLp.toLp 2 (xStar, consensusLift N m lamStar)‖ ^ 2) ∧
        (∀ χ : WithLp 2 (PrimalSpace n × AgentDual N m),
          ‖centralizedLyapunovGrad A_loc xStar lamStar p χ‖ ≤
            c₃ * ‖centralizedDrift f_loc A_loc b κ χ‖) := by
  obtain ⟨p₀, hp₀, hdec⟩ := inner_centralizedLyapunovGrad_drift_le hG hAssump hκ hstd
  refine ⟨p₀, hp₀, fun p hp ↦ ?_⟩
  obtain ⟨c₁, hc₁, hinner⟩ := hdec p hp
  have hp_pos : 0 < p := (norm_nonneg (coupledLin A_loc)).trans_lt (hp₀.trans_lt hp)
  let LW := p + ‖coupledLin A_loc‖
  have hLW_pos : 0 < LW := add_pos_of_pos_of_nonneg hp_pos (norm_nonneg _)
  let c₃ := LW ^ 2 / c₁
  have hc₃ : 0 < c₃ := div_pos (sq_pos_of_pos hLW_pos) hc₁
  refine ⟨c₁, hc₁, c₃, hc₃, hinner, fun χ ↦ ?_⟩
  let χStar := WithLp.toLp 2 (xStar, consensusLift N m lamStar)
  have hgrad_lip : ‖centralizedLyapunovGrad A_loc xStar lamStar p χ‖ ≤ LW * ‖χ - χStar‖ := by
    have h := (lipschitzWith_centralizedLyapunovGrad A_loc xStar lamStar hp_pos.le).dist_le_mul
      χ χStar
    rw [dist_eq_norm, dist_eq_norm, centralizedLyapunovGrad_self, sub_zero] at h
    exact h
  have hcs : c₁ * ‖χ - χStar‖ ^ 2 ≤
      ‖centralizedLyapunovGrad A_loc xStar lamStar p χ‖ *
        ‖centralizedDrift f_loc A_loc b κ χ‖ := by
    have h1 := hinner χ
    have h2 : -⟪centralizedLyapunovGrad A_loc xStar lamStar p χ,
        centralizedDrift f_loc A_loc b κ χ⟫_ℝ ≤
        ‖centralizedLyapunovGrad A_loc xStar lamStar p χ‖ *
          ‖centralizedDrift f_loc A_loc b κ χ‖ := by
      rw [← inner_neg_left]
      simpa [norm_neg] using real_inner_le_norm
        (-centralizedLyapunovGrad A_loc xStar lamStar p χ)
        (centralizedDrift f_loc A_loc b κ χ)
    dsimp only [χStar]
    linarith only [h1, h2]
  have hnorm_chi : ‖χ - χStar‖ ≤ (LW / c₁) * ‖centralizedDrift f_loc A_loc b κ χ‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (χ - χStar)) with h0 | hpos
    · rw [← h0]
      positivity
    · have hmul : c₁ * ‖χ - χStar‖ ^ 2 ≤
          (LW * ‖χ - χStar‖) * ‖centralizedDrift f_loc A_loc b κ χ‖ :=
        hcs.trans (mul_le_mul_of_nonneg_right hgrad_lip (norm_nonneg _))
      have hcancel : c₁ * ‖χ - χStar‖ ≤ LW * ‖centralizedDrift f_loc A_loc b κ χ‖ := by
        nlinarith only [hpos, hmul]
      have hdiv : (LW / c₁) * ‖centralizedDrift f_loc A_loc b κ χ‖ =
          (LW * ‖centralizedDrift f_loc A_loc b κ χ‖) / c₁ := by ring
      rw [hdiv, le_div_iff₀ hc₁]
      linarith only [hcancel]
  calc ‖centralizedLyapunovGrad A_loc xStar lamStar p χ‖
      ≤ LW * ‖χ - χStar‖ := hgrad_lip
    _ ≤ LW * ((LW / c₁) * ‖centralizedDrift f_loc A_loc b κ χ‖) :=
        mul_le_mul_of_nonneg_left hnorm_chi hLW_pos.le
    _ = c₃ * ‖centralizedDrift f_loc A_loc b κ χ‖ := by dsimp only [c₃]; ring

/-- Explicit `Optimization.IsSlowLyapunov` certificate for `centralizedLyapunov` and
`centralizedLyapunovGrad` around `(xStar, consensusLift N m lamStar)` with strictly positive
constants `cLo, cHi, c₁, c₂, c₃ > 0`. -/
theorem isSlowLyapunov_centralizedLyapunov {N m : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} (hG : G.Connected)
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hAssump : IsProblemAssumptions f_loc A_loc)
    {b : ConsensusDual m} {κ : ℝ} (hκ : 0 < κ)
    {xStar : PrimalSpace n} {lamStar : ConsensusDual m}
    (hstd : IsStdSaddlePoint f_loc A_loc b xStar lamStar) :
    ∃ p > ‖coupledLin A_loc‖, ∃ cLo cHi c₁ c₂ c₃,
      0 < c₂ ∧ 0 < c₃ ∧
      Optimization.IsSlowLyapunov
        (centralizedLyapunov A_loc xStar lamStar p)
        (centralizedLyapunovGrad A_loc xStar lamStar p)
        (centralizedDrift f_loc A_loc b κ)
        (WithLp.toLp 2 (xStar, consensusLift N m lamStar))
        cLo cHi c₁ c₂ c₃ := by
  obtain ⟨p₀, hp₀, hbound⟩ := norm_centralizedLyapunovGrad_le_drift hG hAssump hκ hstd
  let p := p₀ + 1
  have hp : p₀ < p := lt_add_one p₀
  have hp_A : ‖coupledLin A_loc‖ < p := hp₀.trans_lt hp
  have hp_pos : 0 < p := (norm_nonneg (coupledLin A_loc)).trans_lt hp_A
  obtain ⟨c₁, hc₁, c₃, hc₃, hinner, hgrad_drift⟩ := hbound p hp
  let cLo := (p - ‖coupledLin A_loc‖) / 2
  let cHi := (p + ‖coupledLin A_loc‖) / 2
  let c₂ := p + ‖coupledLin A_loc‖
  have hcLo : 0 < cLo := by dsimp only [cLo]; linarith only [hp_A]
  have hcHi : 0 < cHi := by
    dsimp only [cHi]
    linarith only [hp_A, norm_nonneg (coupledLin A_loc)]
  have hc₂ : 0 < c₂ := add_pos_of_pos_of_nonneg hp_pos (norm_nonneg _)
  refine ⟨p, hp_A, cLo, cHi, c₁, c₂, c₃, hc₂, hc₃, ?_⟩
  rw [Optimization.isSlowLyapunov_iff]
  refine ⟨hcLo, hcHi, hc₁, hc₂.le, hc₃.le, ?_, ?_, hinner, hgrad_drift⟩
  · intro χ
    exact centralizedLyapunov_quad_bounds A_loc xStar lamStar p χ
  · exact hasLipschitzGrad_centralizedLyapunov A_loc xStar lamStar hp_pos.le

/-- **Centralized primal-dual consensus convergence certificate**: under `G.Connected`,
`IsProblemAssumptions f_loc A_loc`, and `0 < κ`, for any standard Lagrangian saddle point
`(xStar, lamStar)` (`existsUnique_stdSaddlePoint`),
`WithLp.toLp 2 (xStar, consensusLift N m lamStar)` is the unique equilibrium of
`centralizedDrift f_loc A_loc b κ` and admits a differentiable quadratic slow Lyapunov certificate
`Optimization.IsSlowLyapunov` with strictly positive constants `cLo, cHi, c₁, c₂, c₃ > 0`. -/
theorem lemma_centralized_method {N m : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} (hG : G.Connected)
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hAssump : IsProblemAssumptions f_loc A_loc)
    (b : ConsensusDual m) {κ : ℝ} (hκ : 0 < κ) :
    (∃! χStar : WithLp 2 (PrimalSpace n × AgentDual N m),
      centralizedDrift f_loc A_loc b κ χStar = 0) ∧
    (∀ (xStar : PrimalSpace n) (lamStar : ConsensusDual m),
      IsStdSaddlePoint f_loc A_loc b xStar lamStar →
      let χStar : WithLp 2 (PrimalSpace n × AgentDual N m) :=
        WithLp.toLp 2 (xStar, consensusLift N m lamStar)
      (∀ χ : WithLp 2 (PrimalSpace n × AgentDual N m),
        centralizedDrift f_loc A_loc b κ χ = 0 ↔ χ = χStar) ∧
      ∃ W gradW cLo cHi c₁ c₂ c₃,
        0 < c₂ ∧ 0 < c₃ ∧
        Optimization.IsSlowLyapunov W gradW (centralizedDrift f_loc A_loc b κ)
          χStar cLo cHi c₁ c₂ c₃) := by
  refine ⟨existsUnique_centralizedDrift_eq_zero hG hAssump b hκ,
    fun xStar lamStar hstd ↦ ⟨centralizedDrift_eq_zero_iff hG hAssump hκ hstd, ?_⟩⟩
  obtain ⟨p, _, cLo, cHi, c₁, c₂, c₃, hc₂, hc₃, hW⟩ :=
    isSlowLyapunov_centralizedLyapunov hG hAssump hκ hstd
  exact ⟨centralizedLyapunov A_loc xStar lamStar p,
    centralizedLyapunovGrad A_loc xStar lamStar p, cLo, cHi, c₁, c₂, c₃, hc₂, hc₃, hW⟩

/-- Existential bundle form of `lemma_centralized_method` returning the unique equilibrium
`χStar` together with its slow Lyapunov certificate and strict positivity `0 < c₂ ∧ 0 < c₃`. -/
theorem exists_centralized_slowLyapunov {N m : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} (hG : G.Connected)
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hAssump : IsProblemAssumptions f_loc A_loc)
    (b : ConsensusDual m) {κ : ℝ} (hκ : 0 < κ) :
    ∃ χStar : WithLp 2 (PrimalSpace n × AgentDual N m),
      (centralizedDrift f_loc A_loc b κ χStar = 0 ∧
        ∀ χ : WithLp 2 (PrimalSpace n × AgentDual N m),
          centralizedDrift f_loc A_loc b κ χ = 0 → χ = χStar) ∧
      ∃ W gradW cLo cHi c₁ c₂ c₃,
        0 < c₂ ∧ 0 < c₃ ∧
        Optimization.IsSlowLyapunov W gradW (centralizedDrift f_loc A_loc b κ)
          χStar cLo cHi c₁ c₂ c₃ := by
  obtain ⟨⟨xStar, lamStar⟩, hstd, _⟩ := existsUnique_stdSaddlePoint hAssump b
  obtain ⟨_, hmain⟩ := lemma_centralized_method hG hAssump b hκ
  obtain ⟨hiff, hlyap⟩ := hmain xStar lamStar hstd
  exact ⟨WithLp.toLp 2 (xStar, consensusLift N m lamStar),
    ⟨(hiff _).2 rfl, fun χ h0 ↦ (hiff χ).1 h0⟩, hlyap⟩

/-- Global Lipschitz continuity of `centralizedDrift f_loc A_loc b κ` on
`WithLp 2 (PrimalSpace n × AgentDual N m)`. -/
theorem lipschitz_centralizedDrift {N m : ℕ} {n : Fin N → ℕ}
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hAssump : IsProblemAssumptions f_loc A_loc)
    (b : ConsensusDual m) (κ : ℝ) :
    ∃ Lg : ℝ, 0 ≤ Lg ∧
      ∀ χ χ' : WithLp 2 (PrimalSpace n × AgentDual N m),
        ‖centralizedDrift f_loc A_loc b κ χ - centralizedDrift f_loc A_loc b κ χ'‖ ≤
          Lg * ‖χ - χ'‖ := by
  obtain ⟨c, hc, hlip⟩ := hAssump.lipschitzGrad
  let A_op := ‖coupledLin A_loc‖
  let Lg := c + |κ| + 2 * A_op
  have hLg : 0 ≤ Lg := by positivity
  refine ⟨Lg, hLg, fun χ χ' ↦ ?_⟩
  let δ := χ - χ'
  have hdiff : centralizedDrift f_loc A_loc b κ χ - centralizedDrift f_loc A_loc b κ χ' =
      WithLp.toLp 2
        (-(totalGrad f_loc χ.fst - totalGrad f_loc χ'.fst) -
           (coupledLin A_loc).adjoint (consensusAvg N m δ.snd),
         -κ • consensusDisagree N m δ.snd +
           (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc δ.fst)) := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change (centralizedDrift f_loc A_loc b κ χ).fst -
          (centralizedDrift f_loc A_loc b κ χ').fst =
        -(totalGrad f_loc χ.fst - totalGrad f_loc χ'.fst) -
          (coupledLin A_loc).adjoint (consensusAvg N m δ.snd)
      simp only [centralizedDrift_fst, WithLp.sub_snd, map_sub, δ]
      abel
    · change (centralizedDrift f_loc A_loc b κ χ).snd -
          (centralizedDrift f_loc A_loc b κ χ').snd =
        -κ • consensusDisagree N m δ.snd +
          (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc δ.fst)
      simp only [centralizedDrift_snd, WithLp.sub_fst, WithLp.sub_snd, map_sub, smul_sub, δ]
      abel
  have hfst_norm :
      ‖-(totalGrad f_loc χ.fst - totalGrad f_loc χ'.fst) -
          (coupledLin A_loc).adjoint (consensusAvg N m δ.snd)‖ ≤
        (c + A_op) * ‖δ‖ := by
    have h1 : ‖-(totalGrad f_loc χ.fst - totalGrad f_loc χ'.fst)‖ ≤ c * ‖δ.fst‖ := by
      rw [norm_neg]
      have h := (lipschitzWith_totalGrad_of_forall hlip).dist_le_mul χ.fst χ'.fst
      rw [dist_eq_norm, dist_eq_norm] at h
      exact h
    have h2 : ‖(coupledLin A_loc).adjoint (consensusAvg N m δ.snd)‖ ≤ A_op * ‖δ.snd‖ := by
      calc ‖(coupledLin A_loc).adjoint (consensusAvg N m δ.snd)‖
          ≤ ‖(coupledLin A_loc).adjoint‖ * ‖consensusAvg N m δ.snd‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = A_op * ‖consensusAvg N m δ.snd‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ A_op * ‖δ.snd‖ :=
            mul_le_mul_of_nonneg_left (norm_consensusAvg_le N m δ.snd) (norm_nonneg _)
    calc ‖-(totalGrad f_loc χ.fst - totalGrad f_loc χ'.fst) -
            (coupledLin A_loc).adjoint (consensusAvg N m δ.snd)‖
        ≤ ‖-(totalGrad f_loc χ.fst - totalGrad f_loc χ'.fst)‖ +
            ‖(coupledLin A_loc).adjoint (consensusAvg N m δ.snd)‖ := norm_sub_le _ _
      _ ≤ c * ‖δ.fst‖ + A_op * ‖δ.snd‖ := add_le_add h1 h2
      _ ≤ c * ‖δ‖ + A_op * ‖δ‖ := by
          gcongr
          · exact WithLp.norm_fst_le _ δ
          · exact WithLp.norm_snd_le _ δ
      _ = (c + A_op) * ‖δ‖ := by ring
  have hsnd_norm :
      ‖-κ • consensusDisagree N m δ.snd +
          (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc δ.fst)‖ ≤
        (|κ| + A_op) * ‖δ‖ := by
    have h1 : ‖-κ • consensusDisagree N m δ.snd‖ ≤ |κ| * ‖δ.snd‖ := by
      rw [norm_smul, norm_neg, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_consensusDisagree_le N m δ.snd) (abs_nonneg κ)
    have h2 : ‖(1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc δ.fst)‖ ≤ A_op * ‖δ.fst‖ := by
      calc ‖(1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc δ.fst)‖
          ≤ ‖coupledLin A_loc δ.fst‖ := norm_inv_nat_consensusLift_le N m _
        _ ≤ A_op * ‖δ.fst‖ := ContinuousLinearMap.le_opNorm _ _
    calc ‖-κ • consensusDisagree N m δ.snd +
            (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc δ.fst)‖
        ≤ ‖-κ • consensusDisagree N m δ.snd‖ +
            ‖(1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc δ.fst)‖ := norm_add_le _ _
      _ ≤ |κ| * ‖δ.snd‖ + A_op * ‖δ.fst‖ := add_le_add h1 h2
      _ ≤ |κ| * ‖δ‖ + A_op * ‖δ‖ := by
          gcongr
          · exact WithLp.norm_snd_le _ δ
          · exact WithLp.norm_fst_le _ δ
      _ = (|κ| + A_op) * ‖δ‖ := by ring
  rw [hdiff]
  calc ‖WithLp.toLp 2
          (-(totalGrad f_loc χ.fst - totalGrad f_loc χ'.fst) -
             (coupledLin A_loc).adjoint (consensusAvg N m δ.snd),
           -κ • consensusDisagree N m δ.snd +
             (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc δ.fst))‖
      ≤ ‖-(totalGrad f_loc χ.fst - totalGrad f_loc χ'.fst) -
            (coupledLin A_loc).adjoint (consensusAvg N m δ.snd)‖ +
          ‖-κ • consensusDisagree N m δ.snd +
            (1 / (N : ℝ)) • consensusLift N m (coupledLin A_loc δ.fst)‖ :=
        norm_toLp_prod_le _ _
    _ ≤ (c + A_op) * ‖δ‖ + (|κ| + A_op) * ‖δ‖ := add_le_add hfst_norm hsnd_norm
    _ = Lg * ‖χ - χ'‖ := by dsimp only [Lg, δ]; ring

end CentralizedLyapunov

/-! ### Non-vacuity witness -/

section Witnesses

/-- Concrete two-agent centralized analysis witness instantiating
`twoAgent_problemAssumptions_witness` (`N = 2`, `m = 1`, local dimensions `2` and `1`):
for every `κ > 0`, `χStar = WithLp.toLp 2 (xStar, consensusLift 2 1 lamStar)` is the unique
equilibrium of `centralizedDrift`, `centralizedDrift` is globally Lipschitz, and
`lemma_centralized_method` yields a quadratic `Optimization.IsSlowLyapunov` certificate. -/
theorem twoAgent_centralizedAnalysis_witness {κ : ℝ} (hκ : 0 < κ) :
    let f_loc : (i : Fin 2) → LocalPrimal ![2, 1] i → ℝ := fun i ↦
      match i with
      | ⟨0, _⟩ => fun x ↦ ‖x‖ ^ 2
      | ⟨1, _⟩ => fun x ↦ 2 * ‖x‖ ^ 2
    let A_loc : (i : Fin 2) → Matrix (Fin 1) (Fin (![2, 1] i)) ℝ := fun i ↦
      match i with
      | ⟨0, _⟩ => !![(1 : ℝ), 0]
      | ⟨1, _⟩ => !![(1 : ℝ)]
    let b : ConsensusDual 1 := WithLp.toLp 2 ![(3 : ℝ)]
    let xStar : PrimalSpace ![2, 1] :=
      blockAssemble fun i : Fin 2 ↦
        match i with
        | ⟨0, _⟩ => (WithLp.toLp 2 ![(2 : ℝ), 0] : LocalPrimal ![2, 1] 0)
        | ⟨1, _⟩ => (WithLp.toLp 2 ![(1 : ℝ)] : LocalPrimal ![2, 1] 1)
    let lamStar : ConsensusDual 1 := WithLp.toLp 2 ![(-4 : ℝ)]
    let χStar : WithLp 2 (PrimalSpace ![2, 1] × AgentDual 2 1) :=
      WithLp.toLp 2 (xStar, consensusLift 2 1 lamStar)
    χStar ≠ 0 ∧
    centralizedDrift f_loc A_loc b κ 0 ≠ 0 ∧
    (centralizedDrift f_loc A_loc b κ χStar = 0 ∧
      ∀ χ : WithLp 2 (PrimalSpace ![2, 1] × AgentDual 2 1),
        centralizedDrift f_loc A_loc b κ χ = 0 → χ = χStar) ∧
    (∃ W gradW cLo cHi c₁ c₂ c₃,
      0 < c₂ ∧ 0 < c₃ ∧
      Optimization.IsSlowLyapunov W gradW (centralizedDrift f_loc A_loc b κ)
        χStar cLo cHi c₁ c₂ c₃) ∧
    (∃ Lg : ℝ, 0 ≤ Lg ∧
      ∀ χ χ' : WithLp 2 (PrimalSpace ![2, 1] × AgentDual 2 1),
        ‖centralizedDrift f_loc A_loc b κ χ - centralizedDrift f_loc A_loc b κ χ'‖ ≤
          Lg * ‖χ - χ'‖) := by
  intro f_loc A_loc b xStar lamStar χStar
  obtain ⟨hconn, hassump, _, hstd, _, _⟩ := twoAgent_problemAssumptions_witness
  have hdrift0 : centralizedDrift f_loc A_loc b κ 0 ≠ 0 := by
    intro h0
    have hsnd : (centralizedDrift f_loc A_loc b κ 0).snd = 0 := by rw [h0, WithLp.zero_snd]
    have havg := congrArg (consensusAvg 2 1) hsnd
    rw [centralizedDrift_snd, WithLp.zero_fst, WithLp.zero_snd, map_zero, smul_zero, zero_add,
      map_smul, consensusAvg_consensusLift, map_zero, zero_sub, map_zero] at havg
    have heval := congrArg (fun v : ConsensusDual 1 ↦ v 0) havg
    change (1 / (2 : ℝ)) * -(3 : ℝ) = 0 at heval
    norm_num at heval
  have heq0 : centralizedDrift f_loc A_loc b κ χStar = 0 :=
    (centralizedDrift_eq_zero_iff hconn hassump hκ hstd χStar).2 rfl
  have hchi_ne : χStar ≠ 0 := fun h ↦ hdrift0 (h ▸ heq0)
  refine ⟨hchi_ne, hdrift0, ⟨heq0, ?_⟩, ?_, ?_⟩
  · exact fun χ hχ ↦ (centralizedDrift_eq_zero_iff hconn hassump hκ hstd χ).1 hχ
  · obtain ⟨p, _, cLo, cHi, c₁, c₂, c₃, hc₂, hc₃, hW⟩ :=
      isSlowLyapunov_centralizedLyapunov hconn hassump hκ hstd
    exact ⟨centralizedLyapunov A_loc xStar lamStar p,
      centralizedLyapunovGrad A_loc xStar lamStar p, cLo, cHi, c₁, c₂, c₃, hc₂, hc₃, hW⟩
  · exact lipschitz_centralizedDrift hassump b κ

end Witnesses

end Papers.arxiv_2502_06763

end
