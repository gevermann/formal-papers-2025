module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Amiri, Mehdi Hosseinzadeh, "REAP-T:
   A MATLAB Toolbox for Implementing Robust-to-Early Termination Model Predictive Control",
   arXiv:2507.00863, https://arxiv.org/abs/2507.00863v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00863.SystemAndConstraints
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.InvariantSet
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition

import Mathlib.Analysis.Matrix.Order

/-!
# Prediction-Based and Lyapunov-Based Terminal Constraint Sets

This module formalizes the two terminal constraint set constructions and their theoretical
properties from Amiri and Hosseinzadeh (*REAP-T: A MATLAB Toolbox for Implementing Robust-to-Early
Termination Model Predictive Control*, `arXiv:2507.00863`, Section 3.6):

1. **Prediction-based terminal constraint set and Algorithm 1**:
   - Closed-loop predicted state and input trajectories `predTermState` and `predTermInput` under
     the terminal feedback law $\kappa(x, r) = \bar{\mathbf{u}}_r + K(x - \bar{\mathbf{x}}_r)$,
     together with steady-state error contraction `predTermState_sub_steadyState` and one-step
     time-shift identities `predTermState_shift` and `predTermInput_shift`.
   - The finite-horizon prediction terminal set `predTerminalSet`
     ($\Omega_{\mathrm{pred}}(\omega^\ast)$) and infinite-horizon maximal output admissible set
     `maximalOutputAdmissibleSet` ($\mathcal{O}_\infty$).
   - Constraint count `algo1ConstraintCount` ($2(n + p)$), constraint functions
     `algo1ConstraintFun` ($\Phi_i(\phi \mid x)$), termination condition `IsAlgo1TerminatedAt`,
     and supremum characterization `algo1SupVal` ($J_i^\ast = \sup \Phi_i(\phi + 1 \mid x)$).
   - Equivalence `predTerminalSet_eq_maximalOutputAdmissibleSet_of_isAlgo1TerminatedAt`, positive
     invariance `isPositiveInvariantSet_predTerminalSet_of_isAlgo1TerminatedAt`, finite
     termination `exists_isAlgo1TerminatedAt_of_isSchurStable` whenever $A + BK$ is Schur stable
     and the steady-state configuration lies strictly inside the state and input boxes, and the
     Kalman observability rank check `isObservable_output_iff_kalmanRank`.
2. **Lyapunov-based terminal constraint set and conservatism comparison**:
   - Existence of a discrete-time quadratic Lyapunov matrix $\Psi \succ 0$ solving Stein's
     inequality $\Psi - (A + BK)^\top \Psi (A + BK) \succ 0$ (`exists_lyapMatrix_of_isSchurStable`).
   - Ellipsoidal constraint thresholds `lyapGamma` ($\Gamma_i$) and terminal set
     `lyapTerminalSet` ($\Omega_{\mathrm{lyap}}$).
   - Quadratic Cauchy–Schwarz hyperplane bound `sq_dotProduct_le_quadForm_mul_inv`, box
     containment `lyapTerminalSet_mem_stateBox_and_inputBox`, positive invariance
     `isPositiveInvariantSet_lyapTerminalSet`, conservatism inclusions
     $\Omega_{\mathrm{lyap}} \subseteq \mathcal{O}_\infty \subseteq
     \Omega_{\mathrm{pred}}(\omega^\ast)$ (`lyapTerminalSet_subset_maximalOutputAdmissibleSet`,
     `lyapTerminalSet_subset_predTerminalSet`), and a 2-state strict inclusion witness
     `exists_lyapTerminalSet_ssubset_predTerminalSet_witness`.

## Main declarations

- `predTermState`, `predTermInput`, `printedPredTermInput`, `predTermInput_eq_terminalControl`,
  `predTermState_step`, `predTermState_shift`, `predTermInput_shift`,
  `predTermState_sub_steadyState`.
- `predTerminalSet`, `maximalOutputAdmissibleSet`,
  `maximalOutputAdmissibleSet_subset_predTerminalSet`.
- `algo1ConstraintCount`, `algo1ConstraintFun`, `algo1ConstraintFun_nonpos_iff`,
  `IsAlgo1TerminatedAt`, `algo1SupVal`,
  `isAlgo1TerminatedAt_iff_forall_algo1SupVal_nonpos`,
  `predTerminalSet_eq_maximalOutputAdmissibleSet_of_isAlgo1TerminatedAt`,
  `isPositiveInvariantSet_predTerminalSet_of_isAlgo1TerminatedAt`,
  `exists_isAlgo1TerminatedAt_of_isSchurStable`, `isObservable_output_iff_kalmanRank`.
- `exists_lyapMatrix_of_isSchurStable`, `lyapGamma`, `printedLyapGammaUpperInput`,
  `lyapTerminalSet`, `sq_dotProduct_le_quadForm_mul_inv`,
  `lyapTerminalSet_mem_stateBox_and_inputBox`, `isPositiveInvariantSet_lyapTerminalSet`,
  `lyapTerminalSet_subset_maximalOutputAdmissibleSet`,
  `lyapTerminalSet_subset_predTerminalSet`.

## Source correspondence

Corresponds to `mainarXive.tex`, Section 3.6:
- Equation `\eqref{eq:MaxiamlOutputAdmissibleSet}`: `predTermState`, `predTermInput`,
  `predTerminalSet`, `maximalOutputAdmissibleSet`.
- Algorithm `\ref{al:Omegastar}`: `algo1ConstraintCount`, `algo1ConstraintFun`,
  `IsAlgo1TerminatedAt`, `algo1SupVal`,
  `predTerminalSet_eq_maximalOutputAdmissibleSet_of_isAlgo1TerminatedAt`,
  `isPositiveInvariantSet_predTerminalSet_of_isAlgo1TerminatedAt`,
  `exists_isAlgo1TerminatedAt_of_isSchurStable`.
- Remarks 3.4 and 3.5: `isObservable_output_iff_kalmanRank` and finite termination of
  Algorithm 1.
- Lyapunov-based terminal set and Comparison: `exists_lyapMatrix_of_isSchurStable`, `lyapGamma`,
  `lyapTerminalSet`, `sq_dotProduct_le_quadForm_mul_inv`,
  `lyapTerminalSet_mem_stateBox_and_inputBox`, `isPositiveInvariantSet_lyapTerminalSet`,
  `lyapTerminalSet_subset_maximalOutputAdmissibleSet`,
  `lyapTerminalSet_subset_predTerminalSet`,
  `exists_lyapTerminalSet_ssubset_predTerminalSet_witness`.

## Formalization Notes

Two statement discrepancies in Section 3.6 of `mainarXive.tex`
(`arXiv:2507.00863v1`) are documented and verified by explicit counterexamples:
1. For $\omega \ge 1$, the printed formula for $\hat{u}(\omega \mid x)$ adds
   $+(B\bar{\mathbf{u}}_r - BK\bar{\mathbf{x}}_r)$ instead of
   $+(\bar{\mathbf{u}}_r - K\bar{\mathbf{x}}_r)$, which is ill-typed when $n \neq p$ and violates
   the terminal feedback law and input box feasibility at steady state when $n = p$
   (`printedPredTermInput`, `printedPredTermInput_steadyState_counterexample`).
2. In the input-constraint cases ($i = 2n+1, \dots, 2(n+p)$) of $\Gamma_i$, the numerators are
   printed with $K\bar{\mathbf{u}}_r$ instead of $\bar{\mathbf{u}}_r$, which is ill-typed when
   $n \neq p$ and fails to enforce $u \in \mathcal{U}$ on the resulting ellipsoid when $n = p$
   (`printedLyapGammaUpperInput`, `printedLyapGamma_counterexample`).
-/

@[expose] public section

open Filter Finset Set
open scoped Topology Matrix

namespace Papers.arxiv_2507_00863

/-! ### 1. Prediction-Based Terminal Constraint Set and Algorithm 1 -/

section PredictionTerminalSet

/-- Closed-loop predicted state trajectory $\tilde{x}(\omega \mid x)$ under the terminal control
law $\kappa(x, r) = \bar{\mathbf{u}}_r + K(x - \bar{\mathbf{x}}_r)$. -/
def predTermState {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) : ℕ → n → ℝ
  | 0 => x
  | ω + 1 =>
    (sys.A + sys.B * K) ^ (ω + 1) *ᵥ x +
      ∑ j ∈ Finset.range (ω + 1),
        (sys.A + sys.B * K) ^ j *ᵥ (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr))

/-- Closed-form power-and-sum representation of `predTermState` for every step `ω : ℕ`. -/
theorem predTermState_eq_pow_add_sum {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) (ω : ℕ) :
    predTermState sys K xr ur x ω =
      (sys.A + sys.B * K) ^ ω *ᵥ x +
        ∑ j ∈ Finset.range ω,
          (sys.A + sys.B * K) ^ j *ᵥ (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr)) := by
  cases ω <;> simp [predTermState]

/-- Function-level characterization of `predTermState`. -/
theorem predTermState_def {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) :
    predTermState sys K xr ur x = fun ω ↦
      (sys.A + sys.B * K) ^ ω *ᵥ x +
        ∑ j ∈ Finset.range ω,
          (sys.A + sys.B * K) ^ j *ᵥ (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr)) :=
  funext (predTermState_eq_pow_add_sum sys K xr ur x)

/-- At step `0`, `predTermState sys K xr ur x 0` equals `x`. -/
@[simp, grind =]
lemma predTermState_zero {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) :
    predTermState sys K xr ur x 0 = x := rfl

/-- Step-`ω + 1` evaluation of `predTermState`. -/
@[simp, grind =]
lemma predTermState_succ {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) (ω : ℕ) :
    predTermState sys K xr ur x (ω + 1) =
      (sys.A + sys.B * K) ^ (ω + 1) *ᵥ x +
        ∑ j ∈ Finset.range (ω + 1),
          (sys.A + sys.B * K) ^ j *ᵥ (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr)) := rfl

/-- Closed-loop predicted control input sequence $\tilde{u}(\omega \mid x)$ under
$\kappa(x, r) = \bar{\mathbf{u}}_r + K(x - \bar{\mathbf{x}}_r)$. -/
def predTermInput {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) : ℕ → p → ℝ
  | 0 => K *ᵥ (x - xr) + ur
  | ω + 1 =>
    K *ᵥ ((sys.A + sys.B * K) ^ (ω + 1) *ᵥ x) +
      K *ᵥ (∑ j ∈ Finset.range (ω + 1),
        (sys.A + sys.B * K) ^ j *ᵥ (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr))) +
      (ur - K *ᵥ xr)

/-- Function-level characterization of `predTermInput`. -/
theorem predTermInput_def {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) :
    predTermInput sys K xr ur x =
      Nat.rec (K *ᵥ (x - xr) + ur) fun ω _ ↦
        K *ᵥ ((sys.A + sys.B * K) ^ (ω + 1) *ᵥ x) +
          K *ᵥ (∑ j ∈ Finset.range (ω + 1),
            (sys.A + sys.B * K) ^ j *ᵥ (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr))) +
          (ur - K *ᵥ xr) := by
  funext ω
  cases ω <;> rfl

/-- At step `0`, `predTermInput sys K xr ur x 0` equals `K *ᵥ (x - xr) + ur`. -/
@[simp, grind =]
lemma predTermInput_zero {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) :
    predTermInput sys K xr ur x 0 = K *ᵥ (x - xr) + ur := rfl

/-- Step-`ω + 1` evaluation of `predTermInput`. -/
@[simp, grind =]
lemma predTermInput_succ {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) (ω : ℕ) :
    predTermInput sys K xr ur x (ω + 1) =
      K *ᵥ ((sys.A + sys.B * K) ^ (ω + 1) *ᵥ x) +
        K *ᵥ (∑ j ∈ Finset.range (ω + 1),
          (sys.A + sys.B * K) ^ j *ᵥ (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr))) +
        (ur - K *ᵥ xr) := rfl

/-- Exact terminal feedback law identity: for every `ω : ℕ`,
`predTermInput sys K xr ur x ω = ur + K *ᵥ (predTermState sys K xr ur x ω - xr)`. -/
theorem predTermInput_eq_terminalControl {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) (ω : ℕ) :
    predTermInput sys K xr ur x ω = ur + K *ᵥ (predTermState sys K xr ur x ω - xr) := by
  cases ω with
  | zero =>
    rw [predTermInput_zero, predTermState_zero, add_comm]
  | succ ω =>
    rw [predTermInput_succ, predTermState_succ, Matrix.mulVec_sub, Matrix.mulVec_add]
    abel

/-- One-step closed-loop dynamics recurrence for `predTermState`. -/
theorem predTermState_step {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) (ω : ℕ) :
    predTermState sys K xr ur x (ω + 1) =
      sys.A *ᵥ predTermState sys K xr ur x ω +
        sys.B *ᵥ (ur + K *ᵥ (predTermState sys K xr ur x ω - xr)) := by
  let Acl : Matrix n n ℝ := sys.A + sys.B * K
  let v : n → ℝ := sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr)
  have hcl : ∀ z : n → ℝ,
      sys.A *ᵥ z + sys.B *ᵥ (ur + K *ᵥ (z - xr)) = Acl *ᵥ z + v := by
    intro z
    dsimp only [Acl, v]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.mulVec_mulVec]
    abel
  rw [hcl, predTermState_eq_pow_add_sum sys K xr ur x ω, predTermState_succ]
  change Acl ^ (ω + 1) *ᵥ x + ∑ j ∈ Finset.range (ω + 1), Acl ^ j *ᵥ v =
    Acl *ᵥ (Acl ^ ω *ᵥ x + ∑ j ∈ Finset.range ω, Acl ^ j *ᵥ v) + v
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
    show Acl *ᵥ ∑ j ∈ Finset.range ω, Acl ^ j *ᵥ v =
      ∑ j ∈ Finset.range ω, Acl *ᵥ (Acl ^ j *ᵥ v) from map_sum Acl.mulVecLin _ _,
    Finset.sum_range_succ', pow_zero, Matrix.one_mulVec]
  have hsum :
      (∑ j ∈ Finset.range ω, Acl ^ (j + 1) *ᵥ v) =
        ∑ j ∈ Finset.range ω, Acl *ᵥ (Acl ^ j *ᵥ v) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ', Matrix.mulVec_mulVec]
  rw [hsum]
  abel

/-- One-step time-shift identity for `predTermState`. -/
theorem predTermState_shift {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) (ω : ℕ) :
    predTermState sys K xr ur x (ω + 1) =
      predTermState sys K xr ur (sys.A *ᵥ x + sys.B *ᵥ (ur + K *ᵥ (x - xr))) ω := by
  induction ω with
  | zero => rw [predTermState_zero, predTermState_step, predTermState_zero]
  | succ ω ih => rw [predTermState_step sys K xr ur x (ω + 1), ih, predTermState_step]

/-- One-step time-shift identity for `predTermInput`. -/
theorem predTermInput_shift {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) (ω : ℕ) :
    predTermInput sys K xr ur x (ω + 1) =
      predTermInput sys K xr ur (sys.A *ᵥ x + sys.B *ᵥ (ur + K *ᵥ (x - xr))) ω := by
  rw [predTermInput_eq_terminalControl, predTermInput_eq_terminalControl, predTermState_shift]

private lemma closedLoop_sub_steadyState {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (z : n → ℝ) :
    (sys.A *ᵥ z + sys.B *ᵥ (ur + K *ᵥ (z - xr))) - xr =
      (sys.A + sys.B * K) *ᵥ (z - xr) := by
  have hxeq : xr = sys.A *ᵥ xr + sys.B *ᵥ ur := (isSteadyState_iff.mp hss).1
  nth_rw 2 [hxeq]
  simp only [Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  abel

/-- Closed-loop error contraction identity at a steady-state configuration `(xr, ur)`:
$\tilde{x}(\omega \mid x) - \bar{\mathbf{x}}_r = (A + BK)^\omega (x - \bar{\mathbf{x}}_r)$. -/
theorem predTermState_sub_steadyState {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (x : n → ℝ) (ω : ℕ) :
    predTermState sys K xr ur x ω - xr = (sys.A + sys.B * K) ^ ω *ᵥ (x - xr) := by
  induction ω with
  | zero => simp [predTermState_zero]
  | succ ω ih =>
    rw [predTermState_step, closedLoop_sub_steadyState hss (predTermState sys K xr ur x ω), ih,
      pow_succ', Matrix.mulVec_mulVec]

/-- At the steady state `xr`, `predTermState sys K xr ur xr ω = xr` for all `ω : ℕ`. -/
theorem predTermState_steadyState {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} (K : Matrix p n ℝ)
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (ω : ℕ) :
    predTermState sys K xr ur xr ω = xr := by
  have hsub := predTermState_sub_steadyState (K := K) hss xr ω
  rw [sub_self, Matrix.mulVec_zero, sub_eq_zero] at hsub
  exact hsub

/-- At the steady state `xr`, `predTermInput sys K xr ur xr ω = ur` for all `ω : ℕ`. -/
theorem predTermInput_steadyState {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} (K : Matrix p n ℝ)
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (ω : ℕ) :
    predTermInput sys K xr ur xr ω = ur := by
  rw [predTermInput_eq_terminalControl, predTermState_steadyState K hss ω,
    sub_self, Matrix.mulVec_zero, add_zero]

/-- Literal printed expression for $\hat{u}(\omega \mid x)$ in the square-dimension case $n = p$,
with trailing term $+(B\bar{\mathbf{u}}_r - BK\bar{\mathbf{x}}_r)$ for $\omega \ge 1$. -/
def printedPredTermInput {n m : Type*} [Fintype n] [DecidableEq n]
    (sys : DiscreteLTISystem n n m) (K : Matrix n n ℝ) (xr : n → ℝ) (ur : n → ℝ)
    (x : n → ℝ) : ℕ → n → ℝ
  | 0 => K *ᵥ (x - xr) + ur
  | ω + 1 =>
    K *ᵥ ((sys.A + sys.B * K) ^ (ω + 1) *ᵥ x) +
      K *ᵥ (∑ j ∈ Finset.range (ω + 1),
        (sys.A + sys.B * K) ^ j *ᵥ (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr))) +
      (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr))

/-- At step `0`, `printedPredTermInput sys K xr ur x 0` equals `K *ᵥ (x - xr) + ur`. -/
@[simp, grind =]
lemma printedPredTermInput_zero {n m : Type*} [Fintype n] [DecidableEq n]
    (sys : DiscreteLTISystem n n m) (K : Matrix n n ℝ) (xr : n → ℝ) (ur : n → ℝ)
    (x : n → ℝ) :
    printedPredTermInput sys K xr ur x 0 = K *ᵥ (x - xr) + ur := rfl

/-- Step-`ω + 1` evaluation of `printedPredTermInput`. -/
@[simp, grind =]
lemma printedPredTermInput_succ {n m : Type*} [Fintype n] [DecidableEq n]
    (sys : DiscreteLTISystem n n m) (K : Matrix n n ℝ) (xr : n → ℝ) (ur : n → ℝ)
    (x : n → ℝ) (ω : ℕ) :
    printedPredTermInput sys K xr ur x (ω + 1) =
      K *ᵥ ((sys.A + sys.B * K) ^ (ω + 1) *ᵥ x) +
        K *ᵥ (∑ j ∈ Finset.range (ω + 1),
          (sys.A + sys.B * K) ^ j *ᵥ (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr))) +
        (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr)) := rfl

/-- Counterexample showing that `printedPredTermInput` fails both steady-state consistency and
input box feasibility on a controllable, observable, Schur-stable 1-state system with interior
steady state `(xr, ur)`. -/
theorem printedPredTermInput_steadyState_counterexample :
    ∃ (sys : DiscreteLTISystem (Fin 1) (Fin 1) (Fin 1))
      (K : Matrix (Fin 1) (Fin 1) ℝ)
      (uMin uMax : Fin 1 → ℝ) (r xr ur : Fin 1 → ℝ),
      Matrix.IsControllable sys.A sys.B ∧
      Matrix.IsObservable sys.A sys.C ∧
      (sys.A + sys.B * K).IsSchurStable ∧
      IsSteadyState sys r xr ur ∧
      ur ∈ interior (inputBox uMin uMax) ∧
      predTermInput sys K xr ur xr 1 ∈ inputBox uMin uMax ∧
      printedPredTermInput sys K xr ur xr 1 ≠ ur ∧
      printedPredTermInput sys K xr ur xr 1 ∉ inputBox uMin uMax := by
  let sys : DiscreteLTISystem (Fin 1) (Fin 1) (Fin 1) :=
    { A := 0
      B := !![2]
      C := 1
      D := 0 }
  let K : Matrix (Fin 1) (Fin 1) ℝ := 0
  let uMin : Fin 1 → ℝ := ![-3 / 2]
  let uMax : Fin 1 → ℝ := ![3 / 2]
  let r : Fin 1 → ℝ := ![2]
  let xr : Fin 1 → ℝ := ![2]
  let ur : Fin 1 → ℝ := ![1]
  have hss : IsSteadyState sys r xr ur := by
    rw [isSteadyState_iff]
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [sys, r, xr, ur]
  refine ⟨sys, K, uMin, uMax, r, xr, ur, ?_, ?_, ?_, hss, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro x
    have hB : sys.B *ᵥ ![(1 / 2 : ℝ) * x 0] = x := by
      ext i
      fin_cases i
      simp [sys, Matrix.mulVec, dotProduct]
    rw [← hB]
    exact Matrix.mulVec_mem_reachableSubmodule sys.A sys.B _
  · rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    ext i
    fin_cases i
    simpa [sys] using congrFun (hx 0) 0
  · simpa [sys, K] using (Matrix.isSchurStable_zero (n := Fin 1))
  · rw [mem_interior_inputBox_iff]
    intro i
    fin_cases i
    norm_num [uMin, uMax, ur]
  · rw [predTermInput_steadyState K hss 1, mem_inputBox_iff]
    intro i
    fin_cases i
    norm_num [uMin, uMax, ur]
  · intro heq
    have h0 := congrFun heq 0
    simp [printedPredTermInput, sys, K, xr, ur] at h0
  · intro hmem
    have h0 := (mem_inputBox_iff.mp hmem 0).2
    simp [printedPredTermInput, sys, K, xr, ur, uMax] at h0
    norm_num at h0

/-- Finite-horizon prediction-based terminal constraint set
$\Omega_{\mathrm{pred}}(\omega^\ast) = \{(x, r) : \tilde{x}(\omega \mid x) \in \mathcal{X},\;
\tilde{u}(\omega \mid x) \in \mathcal{U},\; \omega = 0, \dots, \omega^\ast\}$. -/
def predTerminalSet {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (ωStar : ℕ) : Set ((n → ℝ) × (m → ℝ)) :=
  {q : (n → ℝ) × (m → ℝ) |
    ∀ ω ≤ ωStar,
      predTermState sys K xr ur q.1 ω ∈ stateBox xMin xMax ∧
        predTermInput sys K xr ur q.1 ω ∈ inputBox uMin uMax}

/-- Definitional unfolding of `predTerminalSet`. -/
theorem predTerminalSet_def {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (ωStar : ℕ) :
    predTerminalSet sys K xMin xMax uMin uMax xr ur ωStar =
      {q : (n → ℝ) × (m → ℝ) |
        ∀ ω ≤ ωStar,
          predTermState sys K xr ur q.1 ω ∈ stateBox xMin xMax ∧
            predTermInput sys K xr ur q.1 ω ∈ inputBox uMin uMax} := rfl

/-- Membership characterization for `predTerminalSet`. -/
@[simp, grind =]
lemma mem_predTerminalSet_iff {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {xMin xMax : n → ℝ} {uMin uMax : p → ℝ}
    {xr : n → ℝ} {ur : p → ℝ} {ωStar : ℕ} {q : (n → ℝ) × (m → ℝ)} :
    q ∈ predTerminalSet sys K xMin xMax uMin uMax xr ur ωStar ↔
      ∀ ω ≤ ωStar,
        predTermState sys K xr ur q.1 ω ∈ stateBox xMin xMax ∧
          predTermInput sys K xr ur q.1 ω ∈ inputBox uMin uMax := Iff.rfl

/-- Infinite-horizon maximal output admissible set
$\mathcal{O}_\infty = \{(x, r) : \tilde{x}(\omega \mid x) \in \mathcal{X},\;
\tilde{u}(\omega \mid x) \in \mathcal{U},\; \forall \omega \in \mathbb{N}\}$. -/
def maximalOutputAdmissibleSet {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) : Set ((n → ℝ) × (m → ℝ)) :=
  {q : (n → ℝ) × (m → ℝ) |
    ∀ ω : ℕ,
      predTermState sys K xr ur q.1 ω ∈ stateBox xMin xMax ∧
        predTermInput sys K xr ur q.1 ω ∈ inputBox uMin uMax}

/-- Definitional unfolding of `maximalOutputAdmissibleSet`. -/
theorem maximalOutputAdmissibleSet_def {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) :
    maximalOutputAdmissibleSet sys K xMin xMax uMin uMax xr ur =
      {q : (n → ℝ) × (m → ℝ) |
        ∀ ω : ℕ,
          predTermState sys K xr ur q.1 ω ∈ stateBox xMin xMax ∧
            predTermInput sys K xr ur q.1 ω ∈ inputBox uMin uMax} := rfl

/-- Membership characterization for `maximalOutputAdmissibleSet`. -/
@[simp, grind =]
lemma mem_maximalOutputAdmissibleSet_iff {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {xMin xMax : n → ℝ} {uMin uMax : p → ℝ}
    {xr : n → ℝ} {ur : p → ℝ} {q : (n → ℝ) × (m → ℝ)} :
    q ∈ maximalOutputAdmissibleSet sys K xMin xMax uMin uMax xr ur ↔
      ∀ ω : ℕ,
        predTermState sys K xr ur q.1 ω ∈ stateBox xMin xMax ∧
          predTermInput sys K xr ur q.1 ω ∈ inputBox uMin uMax := Iff.rfl

/-- For every horizon `ωStar : ℕ`, `maximalOutputAdmissibleSet` is contained in
`predTerminalSet ... ωStar`. -/
theorem maximalOutputAdmissibleSet_subset_predTerminalSet
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (ωStar : ℕ) :
    maximalOutputAdmissibleSet sys K xMin xMax uMin uMax xr ur ⊆
      predTerminalSet sys K xMin xMax uMin uMax xr ur ωStar :=
  fun _ hq ω _ ↦ hq ω

/-- Antitonicity of `predTerminalSet` with respect to the horizon `ωStar`. -/
theorem predTerminalSet_antitone {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) :
    Antitone (predTerminalSet sys K xMin xMax uMin uMax xr ur) :=
  fun _ _ hle _ hq ω hω ↦ hq ω (hω.trans hle)

/-- Total number of inequality constraints $2(n + p)$ at each prediction step in Algorithm 1. -/
def algo1ConstraintCount (n p : Type*) [Fintype n] [Fintype p] : ℕ :=
  2 * (Fintype.card n + Fintype.card p)

/-- Definitional unfolding of `algo1ConstraintCount`. -/
theorem algo1ConstraintCount_def (n p : Type*) [Fintype n] [Fintype p] :
    algo1ConstraintCount n p = 2 * (Fintype.card n + Fintype.card p) := rfl

/-- The sum index type `(n ⊕ n) ⊕ (p ⊕ p)` has cardinality `algo1ConstraintCount n p`. -/
theorem card_sum_sum_eq_algo1ConstraintCount (n p : Type*) [Fintype n] [Fintype p] :
    Fintype.card ((n ⊕ n) ⊕ (p ⊕ p)) = algo1ConstraintCount n p := by
  simp only [Fintype.card_sum, algo1ConstraintCount]
  ring

/-- Inequality constraint function $\Phi_i(\phi \mid x)$ in Algorithm 1 indexed by
`idx : (n ⊕ n) ⊕ (p ⊕ p)`. -/
def algo1ConstraintFun {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) :
    (n ⊕ n) ⊕ (p ⊕ p) → ℕ → (n → ℝ) → ℝ
  | Sum.inl (Sum.inl i), φ, x => predTermState sys K xr ur x φ i - xMax i
  | Sum.inl (Sum.inr i), φ, x => xMin i - predTermState sys K xr ur x φ i
  | Sum.inr (Sum.inl j), φ, x => predTermInput sys K xr ur x φ j - uMax j
  | Sum.inr (Sum.inr j), φ, x => uMin j - predTermInput sys K xr ur x φ j

/-- Evaluation of `algo1ConstraintFun` on upper state index `Sum.inl (Sum.inl i)`. -/
@[simp, grind =]
lemma algo1ConstraintFun_inl_inl {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (i : n) (φ : ℕ) (x : n → ℝ) :
    algo1ConstraintFun sys K xMin xMax uMin uMax xr ur (Sum.inl (Sum.inl i)) φ x =
      predTermState sys K xr ur x φ i - xMax i := rfl

/-- Evaluation of `algo1ConstraintFun` on lower state index `Sum.inl (Sum.inr i)`. -/
@[simp, grind =]
lemma algo1ConstraintFun_inl_inr {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (i : n) (φ : ℕ) (x : n → ℝ) :
    algo1ConstraintFun sys K xMin xMax uMin uMax xr ur (Sum.inl (Sum.inr i)) φ x =
      xMin i - predTermState sys K xr ur x φ i := rfl

/-- Evaluation of `algo1ConstraintFun` on upper input index `Sum.inr (Sum.inl j)`. -/
@[simp, grind =]
lemma algo1ConstraintFun_inr_inl {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (j : p) (φ : ℕ) (x : n → ℝ) :
    algo1ConstraintFun sys K xMin xMax uMin uMax xr ur (Sum.inr (Sum.inl j)) φ x =
      predTermInput sys K xr ur x φ j - uMax j := rfl

/-- Evaluation of `algo1ConstraintFun` on lower input index `Sum.inr (Sum.inr j)`. -/
@[simp, grind =]
lemma algo1ConstraintFun_inr_inr {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (j : p) (φ : ℕ) (x : n → ℝ) :
    algo1ConstraintFun sys K xMin xMax uMin uMax xr ur (Sum.inr (Sum.inr j)) φ x =
      uMin j - predTermInput sys K xr ur x φ j := rfl

/-- Equivalence between `∀ idx, algo1ConstraintFun ... idx φ x ≤ 0` and box feasibility of the
step-`φ` predicted state and control input. -/
theorem algo1ConstraintFun_nonpos_iff {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (x : n → ℝ) (φ : ℕ) :
    (∀ idx, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx φ x ≤ 0) ↔
      predTermState sys K xr ur x φ ∈ stateBox xMin xMax ∧
        predTermInput sys K xr ur x φ ∈ inputBox uMin uMax := by
  rw [mem_stateBox_iff, mem_inputBox_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · exact ⟨sub_nonpos.mp (h (Sum.inl (Sum.inr i))), sub_nonpos.mp (h (Sum.inl (Sum.inl i)))⟩
    · exact ⟨sub_nonpos.mp (h (Sum.inr (Sum.inr j))), sub_nonpos.mp (h (Sum.inr (Sum.inl j)))⟩
  · rintro ⟨hx, hu⟩ ((i | i) | (j | j))
    · exact sub_nonpos.mpr (hx i).2
    · exact sub_nonpos.mpr (hx i).1
    · exact sub_nonpos.mpr (hu j).2
    · exact sub_nonpos.mpr (hu j).1

/-- Termination predicate for Algorithm 1 at horizon index `φ`: every initial state `x`
satisfying $\Phi_i(q \mid x) \le 0$ for all $i$ and $0 \le q \le \phi$ automatically satisfies
$\Phi_i(\phi + 1 \mid x) \le 0$ for all $i$. -/
def IsAlgo1TerminatedAt {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (φ : ℕ) : Prop :=
  ∀ x : n → ℝ,
    (∀ idx, ∀ q ≤ φ, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx q x ≤ 0) →
      ∀ idx, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx (φ + 1) x ≤ 0

/-- Definitional unfolding of `IsAlgo1TerminatedAt`. -/
theorem isAlgo1TerminatedAt_def {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (φ : ℕ) :
    IsAlgo1TerminatedAt sys K xMin xMax uMin uMax xr ur φ =
      (∀ x : n → ℝ,
        (∀ idx, ∀ q ≤ φ, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx q x ≤ 0) →
          ∀ idx, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx (φ + 1) x ≤ 0) := rfl

/-- Characterization of `IsAlgo1TerminatedAt`. -/
@[simp, grind =]
lemma isAlgo1TerminatedAt_iff {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {xMin xMax : n → ℝ} {uMin uMax : p → ℝ}
    {xr : n → ℝ} {ur : p → ℝ} {φ : ℕ} :
    IsAlgo1TerminatedAt sys K xMin xMax uMin uMax xr ur φ ↔
      ∀ x : n → ℝ,
        (∀ idx, ∀ q ≤ φ, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx q x ≤ 0) →
          ∀ idx, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx (φ + 1) x ≤ 0 := Iff.rfl

/-- Supremum objective value $J_i^\ast$ at step `φ` for constraint `idx` in Algorithm 1. -/
noncomputable def algo1SupVal {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (φ : ℕ) (idx : (n ⊕ n) ⊕ (p ⊕ p)) : ℝ :=
  sSup {v : ℝ | ∃ x : n → ℝ,
    (∀ j, ∀ q ≤ φ, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur j q x ≤ 0) ∧
      v = algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx (φ + 1) x}

/-- Definitional unfolding of `algo1SupVal`. -/
theorem algo1SupVal_def {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (φ : ℕ) (idx : (n ⊕ n) ⊕ (p ⊕ p)) :
    algo1SupVal sys K xMin xMax uMin uMax xr ur φ idx =
      sSup {v : ℝ | ∃ x : n → ℝ,
        (∀ j, ∀ q ≤ φ, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur j q x ≤ 0) ∧
          v = algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx (φ + 1) x} := rfl

private lemma continuous_predTermState_coord {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (ω : ℕ) (i : n) :
    Continuous (fun x : n → ℝ ↦ predTermState sys K xr ur x ω i) := by
  have hfn : (fun x : n → ℝ ↦ predTermState sys K xr ur x ω i) =
      fun x : n → ℝ ↦
        (∑ k : n, ((sys.A + sys.B * K) ^ ω) i k * x k) +
          (∑ j ∈ Finset.range ω,
            (sys.A + sys.B * K) ^ j *ᵥ (sys.B *ᵥ ur - sys.B *ᵥ (K *ᵥ xr))) i := by
    ext x
    rw [predTermState_eq_pow_add_sum]
    simp [Matrix.mulVec, dotProduct]
  rw [hfn]
  fun_prop

private lemma continuous_algo1ConstraintFun {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (idx : (n ⊕ n) ⊕ (p ⊕ p)) (φ : ℕ) :
    Continuous (fun x : n → ℝ ↦ algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx φ x) := by
  have hstate := continuous_predTermState_coord sys K xr ur φ
  rcases idx with (i | i) | (j | j)
  · simp only [algo1ConstraintFun_inl_inl]
    exact (hstate i).sub continuous_const
  · simp only [algo1ConstraintFun_inl_inr]
    exact continuous_const.sub (hstate i)
  · have hfn : (fun x : n → ℝ ↦
        algo1ConstraintFun sys K xMin xMax uMin uMax xr ur (Sum.inr (Sum.inl j)) φ x) =
        fun x : n → ℝ ↦
          ur j + (∑ i : n, K j i * (predTermState sys K xr ur x φ i - xr i)) - uMax j := by
      ext x
      rw [algo1ConstraintFun_inr_inl, predTermInput_eq_terminalControl]
      simp [Matrix.mulVec, dotProduct]
    rw [hfn]
    fun_prop
  · have hfn : (fun x : n → ℝ ↦
        algo1ConstraintFun sys K xMin xMax uMin uMax xr ur (Sum.inr (Sum.inr j)) φ x) =
        fun x : n → ℝ ↦
          uMin j - (ur j + ∑ i : n, K j i * (predTermState sys K xr ur x φ i - xr i)) := by
      ext x
      rw [algo1ConstraintFun_inr_inr, predTermInput_eq_terminalControl]
      simp [Matrix.mulVec, dotProduct]
    rw [hfn]
    fun_prop

/-- Exact equivalence between Algorithm 1 termination at `φ` and nonpositivity of all supremum
objective values `algo1SupVal ... φ idx ≤ 0`. -/
theorem isAlgo1TerminatedAt_iff_forall_algo1SupVal_nonpos
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (φ : ℕ) :
    IsAlgo1TerminatedAt sys K xMin xMax uMin uMax xr ur φ ↔
      ∀ idx, algo1SupVal sys K xMin xMax uMin uMax xr ur φ idx ≤ 0 := by
  rw [isAlgo1TerminatedAt_iff]
  constructor
  · intro h idx
    rw [algo1SupVal_def]
    refine Real.sSup_le ?_ le_rfl
    rintro v ⟨x, hx, rfl⟩
    exact h x hx idx
  · intro h x hx idx
    let f : (n → ℝ) → ℝ :=
      fun z ↦ algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx (φ + 1) z
    let S : Set ℝ := {v : ℝ | ∃ z : n → ℝ,
      (∀ j, ∀ q ≤ φ, algo1ConstraintFun sys K xMin xMax uMin uMax xr ur j q z ≤ 0) ∧
        v = f z}
    have hbdd : BddAbove S := by
      refine ((isCompact_stateBox xMin xMax).image
        (continuous_algo1ConstraintFun sys K xMin xMax uMin uMax xr ur idx (φ + 1))).bddAbove.mono
        ?_
      rintro v ⟨z, hz, rfl⟩
      have hz0 : z ∈ stateBox xMin xMax := by
        have h0 := (algo1ConstraintFun_nonpos_iff sys K xMin xMax uMin uMax xr ur z 0).mp
          fun j ↦ hz j 0 (Nat.zero_le φ)
        simpa [predTermState_zero] using h0.1
      exact ⟨z, hz0, rfl⟩
    exact (le_csSup hbdd ⟨x, hx, rfl⟩).trans (h idx)

private lemma predTermState_eq_iterate {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x : n → ℝ) (ω : ℕ) :
    predTermState sys K xr ur x ω =
      (fun z : n → ℝ ↦ sys.A *ᵥ z + sys.B *ᵥ (ur + K *ᵥ (z - xr)))^[ω] x := by
  induction ω generalizing x with
  | zero => rfl
  | succ ω ih => rw [predTermState_shift, ih, ← Function.iterate_succ_apply]

private lemma mem_maximalOutputAdmissibleSet_of_invariant
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {xMin xMax : n → ℝ} {uMin uMax : p → ℝ}
    {xr : n → ℝ} {ur : p → ℝ} {S : Set (n → ℝ)}
    (hbox : ∀ x ∈ S, x ∈ stateBox xMin xMax ∧ ur + K *ᵥ (x - xr) ∈ inputBox uMin uMax)
    (hstep : ∀ x ∈ S, sys.A *ᵥ x + sys.B *ᵥ (ur + K *ᵥ (x - xr)) ∈ S)
    {x : n → ℝ} (hx : x ∈ S) (r' : m → ℝ) :
    (x, r') ∈ maximalOutputAdmissibleSet sys K xMin xMax uMin uMax xr ur := by
  rw [mem_maximalOutputAdmissibleSet_iff]
  let f : (n → ℝ) → (n → ℝ) := fun z ↦ sys.A *ᵥ z + sys.B *ᵥ (ur + K *ᵥ (z - xr))
  have horbit : ∀ ω : ℕ, f^[ω] x ∈ S := by
    intro ω
    induction ω with
    | zero => exact hx
    | succ ω ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  intro ω
  have hmem := hbox (f^[ω] x) (horbit ω)
  rw [← predTermState_eq_iterate sys K xr ur x ω] at hmem
  rw [predTermInput_eq_terminalControl]
  exact hmem

private lemma predTerminalSet_step_of_isAlgo1TerminatedAt
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {xMin xMax : n → ℝ} {uMin uMax : p → ℝ}
    {xr : n → ℝ} {ur : p → ℝ} {ωStar : ℕ}
    (hTerm : IsAlgo1TerminatedAt sys K xMin xMax uMin uMax xr ur ωStar)
    {r : m → ℝ} {x : n → ℝ}
    (hx : (x, r) ∈ predTerminalSet sys K xMin xMax uMin uMax xr ur ωStar) :
    (sys.A *ᵥ x + sys.B *ᵥ (ur + K *ᵥ (x - xr)), r) ∈
      predTerminalSet sys K xMin xMax uMin uMax xr ur ωStar := by
  rw [mem_predTerminalSet_iff] at hx ⊢
  have hnext :
      predTermState sys K xr ur x (ωStar + 1) ∈ stateBox xMin xMax ∧
        predTermInput sys K xr ur x (ωStar + 1) ∈ inputBox uMin uMax := by
    rw [← algo1ConstraintFun_nonpos_iff]
    refine (isAlgo1TerminatedAt_iff.mp hTerm) x fun idx q hq ↦ ?_
    exact (algo1ConstraintFun_nonpos_iff sys K xMin xMax uMin uMax xr ur x q).mpr (hx q hq) idx
  intro q hq
  rw [← predTermState_shift, ← predTermInput_shift]
  rcases eq_or_lt_of_le hq with rfl | hlt
  · exact hnext
  · exact hx (q + 1) hlt

/-- **Positive invariance of the prediction-based terminal constraint set**: once Algorithm 1
terminates at `ωStar`, `{x | (x, r) ∈ predTerminalSet ... ωStar}` is positive invariant under
`x ↦ A x + B (ur + K (x - xr))` inside `stateBox xMin xMax`, and every state in the slice
satisfies the terminal input box constraint. -/
theorem isPositiveInvariantSet_predTerminalSet_of_isAlgo1TerminatedAt
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {xMin xMax : n → ℝ} {uMin uMax : p → ℝ}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} {ωStar : ℕ}
    (hTerm : IsAlgo1TerminatedAt sys K xMin xMax uMin uMax xr ur ωStar) :
    Dynamics.IsPositiveInvariantSet
        (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ (ur + K *ᵥ (x - xr)))
        (stateBox xMin xMax)
        {x | (x, r) ∈ predTerminalSet sys K xMin xMax uMin uMax xr ur ωStar} ∧
      ∀ x, (x, r) ∈ predTerminalSet sys K xMin xMax uMin uMax xr ur ωStar →
        ur + K *ᵥ (x - xr) ∈ inputBox uMin uMax := by
  refine ⟨Dynamics.isPositiveInvariantSet_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    have h0 := (mem_predTerminalSet_iff.mp hx) 0 (Nat.zero_le ωStar)
    simpa [predTermState_zero] using h0.1
  · intro x hx
    exact predTerminalSet_step_of_isAlgo1TerminatedAt hTerm hx
  · intro x hx
    have h0 := (mem_predTerminalSet_iff.mp hx) 0 (Nat.zero_le ωStar)
    simpa [predTermInput_zero, add_comm] using h0.2

/-- **Exactness of Algorithm 1 termination**: whenever `IsAlgo1TerminatedAt ... ωStar` holds,
`predTerminalSet ... ωStar` coincides with `maximalOutputAdmissibleSet` ($\mathcal{O}_\infty$). -/
theorem predTerminalSet_eq_maximalOutputAdmissibleSet_of_isAlgo1TerminatedAt
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {xMin xMax : n → ℝ} {uMin uMax : p → ℝ}
    {xr : n → ℝ} {ur : p → ℝ} {ωStar : ℕ}
    (hTerm : IsAlgo1TerminatedAt sys K xMin xMax uMin uMax xr ur ωStar) :
    predTerminalSet sys K xMin xMax uMin uMax xr ur ωStar =
      maximalOutputAdmissibleSet sys K xMin xMax uMin uMax xr ur := by
  refine Set.Subset.antisymm ?_
    (maximalOutputAdmissibleSet_subset_predTerminalSet sys K xMin xMax uMin uMax xr ur ωStar)
  rintro ⟨x, r⟩ hx
  have hinv := isPositiveInvariantSet_predTerminalSet_of_isAlgo1TerminatedAt (r := r) hTerm
  exact mem_maximalOutputAdmissibleSet_of_invariant
    (fun z hz ↦ ⟨hinv.1.subset hz, hinv.2 z hz⟩)
    (fun z hz ↦ hinv.1.mapsTo hz) hx r

private lemma exists_nat_finset_sum_mul_lt {ι : Type*} (s : Finset ι)
    {a : ι → ℕ → ℝ} (ha : ∀ k ∈ s, Tendsto (fun ω : ℕ ↦ a k ω) atTop (𝓝 0))
    (b : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ ω ≥ N, ∑ k ∈ s, |a k ω| * b k < ε := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨0, fun _ _ ↦ by simpa using hε⟩
  | insert k s hks ih =>
    obtain ⟨N₁, hN₁⟩ :=
      ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)) (ε := ε / 2) (half_pos hε)
    have hterm : Tendsto (fun ω : ℕ ↦ |a k ω| * b k) atTop (𝓝 0) := by
      simpa using ((ha k (Finset.mem_insert_self k s)).abs).mul_const (b k)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hterm (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun ω hω ↦ ?_⟩
    rw [Finset.sum_insert hks]
    have h1 : ∑ j ∈ s, |a j ω| * b j < ε / 2 := hN₁ ω ((le_max_left N₁ N₂).trans hω)
    have h2 : |a k ω| * b k < ε / 2 := by
      have hd := hN₂ ω ((le_max_right N₁ N₂).trans hω)
      rw [Real.dist_eq, sub_zero] at hd
      exact (le_abs_self _).trans_lt hd
    linarith

private lemma exists_nat_sum_mul_lt_of_tendsto_zero {ι : Type*} [Fintype ι]
    {a : ι → ℕ → ℝ} (ha : ∀ k, Tendsto (fun ω : ℕ ↦ a k ω) atTop (𝓝 0))
    (b : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ ω ≥ N, ∑ k : ι, |a k ω| * b k < ε :=
  exists_nat_finset_sum_mul_lt Finset.univ (fun k _ ↦ ha k) b hε

/-- **Unconditional finite termination of Algorithm 1**: whenever
`(sys.A + sys.B * K).IsSchurStable` and `(xr, ur)` is a steady-state pair lying strictly in
`interior (stateBox xMin xMax) × interior (inputBox uMin uMax)`, Algorithm 1 terminates at some
finite horizon `ωStar : ℕ`. -/
theorem exists_isAlgo1TerminatedAt_of_isSchurStable
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ}
    {xMin xMax : n → ℝ} {uMin uMax : p → ℝ}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur)
    (hSchur : (sys.A + sys.B * K).IsSchurStable)
    (hxr : xr ∈ interior (stateBox xMin xMax))
    (hur : ur ∈ interior (inputBox uMin uMax)) :
    ∃ ωStar : ℕ, IsAlgo1TerminatedAt sys K xMin xMax uMin uMax xr ur ωStar := by
  have hxr' := (mem_interior_stateBox_iff xMin xMax xr).mp hxr
  have hur' := (mem_interior_inputBox_iff uMin uMax ur).mp hur
  let Acl : Matrix n n ℝ := sys.A + sys.B * K
  have hAcl : Tendsto (fun ω : ℕ ↦ Acl ^ ω) atTop (𝓝 0) :=
    Matrix.isSchurStable_iff.mp hSchur
  have hKAcl : Tendsto (fun ω : ℕ ↦ K * Acl ^ ω) atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix n n ℝ ↦ K * M) :=
      continuous_const.matrix_mul continuous_id
    have hcomp := (hcont.tendsto 0).comp hAcl
    rw [Matrix.mul_zero] at hcomp
    exact hcomp
  let Bx : n → ℝ := fun k ↦ max (xMax k - xr k) (xr k - xMin k)
  have hBx : ∀ x ∈ stateBox xMin xMax, ∀ k : n, |x k - xr k| ≤ Bx k := by
    intro x hx k
    have hxk := (mem_stateBox_iff.mp hx) k
    exact abs_sub_le_iff.mpr ⟨by linarith [le_max_left (xMax k - xr k) (xr k - xMin k)],
      by linarith [le_max_right (xMax k - xr k) (xr k - xMin k)]⟩
  have hNx : ∀ i : n, ∃ N : ℕ, ∀ ω ≥ N,
      ∑ k : n, |(Acl ^ ω) i k| * Bx k < min (xMax i - xr i) (xr i - xMin i) := fun i ↦
    exists_nat_sum_mul_lt_of_tendsto_zero
      (fun k ↦ by simpa using (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hAcl) i)) k) Bx
      (lt_min (sub_pos.mpr (hxr' i).2) (sub_pos.mpr (hxr' i).1))
  have hNu : ∀ j : p, ∃ N : ℕ, ∀ ω ≥ N,
      ∑ k : n, |(K * Acl ^ ω) j k| * Bx k < min (uMax j - ur j) (ur j - uMin j) := fun j ↦
    exists_nat_sum_mul_lt_of_tendsto_zero
      (fun k ↦ by simpa using (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hKAcl) j)) k) Bx
      (lt_min (sub_pos.mpr (hur' j).2) (sub_pos.mpr (hur' j).1))
  choose Nx hNx_spec using hNx
  choose Nu hNu_spec using hNu
  let ωStar : ℕ := max (Finset.univ.sup Nx) (Finset.univ.sup Nu)
  refine ⟨ωStar, isAlgo1TerminatedAt_iff.mpr fun x hx ↦
    (algo1ConstraintFun_nonpos_iff sys K xMin xMax uMin uMax xr ur x (ωStar + 1)).mpr ⟨?_, ?_⟩⟩
  · have hx0 : x ∈ stateBox xMin xMax := by
      have h0 := (algo1ConstraintFun_nonpos_iff sys K xMin xMax uMin uMax xr ur x 0).mp
        fun idx ↦ hx idx 0 (Nat.zero_le ωStar)
      simpa [predTermState_zero] using h0.1
    rw [mem_stateBox_iff]
    intro i
    have hω : Nx i ≤ ωStar + 1 :=
      (Finset.le_sup (Finset.mem_univ i)).trans ((le_max_left _ _).trans (Nat.le_succ ωStar))
    have hbound : |predTermState sys K xr ur x (ωStar + 1) i - xr i| <
        min (xMax i - xr i) (xr i - xMin i) := by
      calc
        |predTermState sys K xr ur x (ωStar + 1) i - xr i|
            = |(Acl ^ (ωStar + 1) *ᵥ (x - xr)) i| := by
              rw [← Pi.sub_apply, predTermState_sub_steadyState hss x (ωStar + 1)]
        _ = |∑ k : n, (Acl ^ (ωStar + 1)) i k * (x k - xr k)| := by
              simp [Matrix.mulVec, dotProduct]
        _ ≤ ∑ k : n, |(Acl ^ (ωStar + 1)) i k * (x k - xr k)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : n, |(Acl ^ (ωStar + 1)) i k| * |x k - xr k| := by
              refine Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
        _ ≤ ∑ k : n, |(Acl ^ (ωStar + 1)) i k| * Bx k := by
              refine Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_left (hBx x hx0 k) (abs_nonneg _)
        _ < min (xMax i - xr i) (xr i - xMin i) := hNx_spec i (ωStar + 1) hω
    have habs := abs_sub_lt_iff.mp hbound
    exact ⟨by linarith [habs.2, min_le_right (xMax i - xr i) (xr i - xMin i)],
      by linarith [habs.1, min_le_left (xMax i - xr i) (xr i - xMin i)]⟩
  · have hx0 : x ∈ stateBox xMin xMax := by
      have h0 := (algo1ConstraintFun_nonpos_iff sys K xMin xMax uMin uMax xr ur x 0).mp
        fun idx ↦ hx idx 0 (Nat.zero_le ωStar)
      simpa [predTermState_zero] using h0.1
    rw [mem_inputBox_iff]
    intro j
    have hω : Nu j ≤ ωStar + 1 :=
      (Finset.le_sup (Finset.mem_univ j)).trans ((le_max_right _ _).trans (Nat.le_succ ωStar))
    have hbound : |predTermInput sys K xr ur x (ωStar + 1) j - ur j| <
        min (uMax j - ur j) (ur j - uMin j) := by
      have hdiff : predTermInput sys K xr ur x (ωStar + 1) - ur =
          (K * Acl ^ (ωStar + 1)) *ᵥ (x - xr) := by
        rw [predTermInput_eq_terminalControl, add_sub_cancel_left,
          predTermState_sub_steadyState hss x (ωStar + 1), Matrix.mulVec_mulVec]
      calc
        |predTermInput sys K xr ur x (ωStar + 1) j - ur j|
            = |((K * Acl ^ (ωStar + 1)) *ᵥ (x - xr)) j| := by
              rw [← Pi.sub_apply, hdiff]
        _ = |∑ k : n, (K * Acl ^ (ωStar + 1)) j k * (x k - xr k)| := by
              simp [Matrix.mulVec, dotProduct]
        _ ≤ ∑ k : n, |(K * Acl ^ (ωStar + 1)) j k * (x k - xr k)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : n, |(K * Acl ^ (ωStar + 1)) j k| * |x k - xr k| := by
              refine Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
        _ ≤ ∑ k : n, |(K * Acl ^ (ωStar + 1)) j k| * Bx k := by
              refine Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_left (hBx x hx0 k) (abs_nonneg _)
        _ < min (uMax j - ur j) (ur j - uMin j) := hNu_spec j (ωStar + 1) hω
    have habs := abs_sub_lt_iff.mp hbound
    exact ⟨by linarith [habs.2, min_le_right (uMax j - ur j) (ur j - uMin j)],
      by linarith [habs.1, min_le_left (uMax j - ur j) (ur j - uMin j)]⟩

/-- Remark 3.4 observability check: `(C, A)` is observable if and only if its Kalman observability
rank equals `Fintype.card n`. -/
theorem isObservable_output_iff_kalmanRank {n p m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (sys : DiscreteLTISystem n p m) :
    Matrix.IsObservable sys.A sys.C ↔
      Matrix.observabilityRank sys.A sys.C = Fintype.card n :=
  (Matrix.observabilityRank_eq_card_iff_isObservable sys.A sys.C).symm

end PredictionTerminalSet

/-! ### 2. Lyapunov-Based Terminal Constraint Set and Conservatism Comparison -/

section LyapunovTerminalSet

/-- Existence of a symmetric positive definite quadratic Lyapunov matrix $\Psi \succ 0$ solving
Stein's discrete-time Lyapunov inequality $\Psi - (A + BK)^\top \Psi (A + BK) \succ 0$ whenever
$A + BK$ is Schur stable. -/
theorem exists_lyapMatrix_of_isSchurStable {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (hSchur : (sys.A + sys.B * K).IsSchurStable) :
    ∃ Ψ : Matrix n n ℝ, Ψ.PosDef ∧ (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosDef := by
  obtain ⟨Ψ, Q, hΨ, hQ, hPQ⟩ :=
    (Matrix.isSchurStable_iff_exists_posDef_steinLinearMap).mp hSchur
  exact ⟨Ψ, hΨ, hPQ ▸ hQ⟩

/-- Ellipsoidal level thresholds $\Gamma_i$ for the Lyapunov-based terminal constraint set
$\Omega_{\mathrm{lyap}}$ in `WithTop ℝ` (returning `⊤` if a denominator vanishes) indexed by
`idx : (n ⊕ n) ⊕ (p ⊕ p)`. -/
noncomputable def lyapGamma {n p : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix p n ℝ) (Ψ : Matrix n n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) : (n ⊕ n) ⊕ (p ⊕ p) → WithTop ℝ
  | Sum.inl (Sum.inl i) =>
      if Ψ⁻¹ i i = 0 then ⊤ else ↑((xr i - xMax i) ^ 2 / (Ψ⁻¹ i i))
  | Sum.inl (Sum.inr i) =>
      if Ψ⁻¹ i i = 0 then ⊤ else ↑((-xr i + xMin i) ^ 2 / (Ψ⁻¹ i i))
  | Sum.inr (Sum.inl j) =>
      if (K * Ψ⁻¹ * Kᵀ) j j = 0 then ⊤
      else ↑((ur j - uMax j) ^ 2 / ((K * Ψ⁻¹ * Kᵀ) j j))
  | Sum.inr (Sum.inr j) =>
      if (K * Ψ⁻¹ * Kᵀ) j j = 0 then ⊤
      else ↑((-ur j + uMin j) ^ 2 / ((K * Ψ⁻¹ * Kᵀ) j j))

/-- Evaluation of `lyapGamma` on upper state index `Sum.inl (Sum.inl i)`. -/
@[simp, grind =]
lemma lyapGamma_inl_inl {n p : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix p n ℝ) (Ψ : Matrix n n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (i : n) :
    lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inl (Sum.inl i)) =
      if Ψ⁻¹ i i = 0 then ⊤ else ↑((xr i - xMax i) ^ 2 / (Ψ⁻¹ i i)) := rfl

/-- Evaluation of `lyapGamma` on lower state index `Sum.inl (Sum.inr i)`. -/
@[simp, grind =]
lemma lyapGamma_inl_inr {n p : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix p n ℝ) (Ψ : Matrix n n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (i : n) :
    lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inl (Sum.inr i)) =
      if Ψ⁻¹ i i = 0 then ⊤ else ↑((-xr i + xMin i) ^ 2 / (Ψ⁻¹ i i)) := rfl

/-- Evaluation of `lyapGamma` on upper input index `Sum.inr (Sum.inl j)`. -/
@[simp, grind =]
lemma lyapGamma_inr_inl {n p : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix p n ℝ) (Ψ : Matrix n n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (j : p) :
    lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inr (Sum.inl j)) =
      if (K * Ψ⁻¹ * Kᵀ) j j = 0 then ⊤
      else ↑((ur j - uMax j) ^ 2 / ((K * Ψ⁻¹ * Kᵀ) j j)) := rfl

/-- Evaluation of `lyapGamma` on lower input index `Sum.inr (Sum.inr j)`. -/
@[simp, grind =]
lemma lyapGamma_inr_inr {n p : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix p n ℝ) (Ψ : Matrix n n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (j : p) :
    lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inr (Sum.inr j)) =
      if (K * Ψ⁻¹ * Kᵀ) j j = 0 then ⊤
      else ↑((-ur j + uMin j) ^ 2 / ((K * Ψ⁻¹ * Kᵀ) j j)) := rfl

/-- Literal printed upper-input threshold formula in the square-dimension case $n = p$. -/
noncomputable def printedLyapGammaUpperInput {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (Ψ : Matrix n n ℝ) (uMax : n → ℝ) (ur : n → ℝ) (j : n) : ℝ :=
  ((K *ᵥ ur) j - uMax j) ^ 2 / ((K * Ψ⁻¹ * Kᵀ) j j)

/-- Definitional unfolding of `printedLyapGammaUpperInput`. -/
theorem printedLyapGammaUpperInput_def {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (Ψ : Matrix n n ℝ) (uMax : n → ℝ) (ur : n → ℝ) (j : n) :
    printedLyapGammaUpperInput K Ψ uMax ur j =
      ((K *ᵥ ur) j - uMax j) ^ 2 / ((K * Ψ⁻¹ * Kᵀ) j j) := rfl

/-- Lyapunov-based terminal constraint set
$\Omega_{\mathrm{lyap}} = \{(x, r) : (x - \bar{\mathbf{x}}_r)^\top \Psi (x - \bar{\mathbf{x}}_r)
\le \Gamma_i,\; \forall i\}$. -/
def lyapTerminalSet {n p m : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix p n ℝ) (Ψ : Matrix n n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) : Set ((n → ℝ) × (m → ℝ)) :=
  {q : (n → ℝ) × (m → ℝ) |
    ∀ idx, ↑((q.1 - xr) ⬝ᵥ (Ψ *ᵥ (q.1 - xr))) ≤
      lyapGamma K Ψ xMin xMax uMin uMax xr ur idx}

/-- Definitional unfolding of `lyapTerminalSet`. -/
theorem lyapTerminalSet_def {n p m : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix p n ℝ) (Ψ : Matrix n n ℝ)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ)
    (xr : n → ℝ) (ur : p → ℝ) :
    lyapTerminalSet K Ψ xMin xMax uMin uMax xr ur =
      {q : (n → ℝ) × (m → ℝ) |
        ∀ idx, ↑((q.1 - xr) ⬝ᵥ (Ψ *ᵥ (q.1 - xr))) ≤
          lyapGamma K Ψ xMin xMax uMin uMax xr ur idx} := rfl

/-- Membership characterization for `lyapTerminalSet`. -/
@[simp, grind =]
lemma mem_lyapTerminalSet_iff {n p m : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix p n ℝ} {Ψ : Matrix n n ℝ}
    {xMin xMax : n → ℝ} {uMin uMax : p → ℝ}
    {xr : n → ℝ} {ur : p → ℝ} {q : (n → ℝ) × (m → ℝ)} :
    q ∈ lyapTerminalSet K Ψ xMin xMax uMin uMax xr ur ↔
      ∀ idx, ↑((q.1 - xr) ⬝ᵥ (Ψ *ᵥ (q.1 - xr))) ≤
        lyapGamma K Ψ xMin xMax uMin uMax xr ur idx := Iff.rfl

/-- **Weighted Cauchy–Schwarz inequality for positive definite matrices**: for any `Ψ.PosDef` and
any vectors `c v : n → ℝ`,
$(c \cdot v)^2 \le (c \cdot \Psi^{-1} c)(v \cdot \Psi v)$. -/
theorem sq_dotProduct_le_quadForm_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) (c v : n → ℝ) :
    (c ⬝ᵥ v) ^ 2 ≤ (c ⬝ᵥ (Ψ⁻¹ *ᵥ c)) * (v ⬝ᵥ (Ψ *ᵥ v)) := by
  have hdet : IsUnit Ψ.det := (Matrix.isUnit_iff_isUnit_det Ψ).mp hΨ.isUnit
  have hΨ_inv : Ψ *ᵥ (Ψ⁻¹ *ᵥ c) = c := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Ψ hdet, Matrix.one_mulVec]
  have ha_nonneg : 0 ≤ c ⬝ᵥ (Ψ⁻¹ *ᵥ c) := by
    simpa using hΨ.inv.posSemidef.dotProduct_mulVec_nonneg c
  by_cases ha : c ⬝ᵥ (Ψ⁻¹ *ᵥ c) = 0
  · have hinv_zero : Ψ⁻¹ *ᵥ c = 0 :=
      (hΨ.inv.posSemidef.dotProduct_mulVec_zero_iff).mp (by simpa using ha)
    have hc_zero : c = 0 := by rw [← hΨ_inv, hinv_zero, Matrix.mulVec_zero]
    simp [hc_zero]
  · have ha_pos : 0 < c ⬝ᵥ (Ψ⁻¹ *ᵥ c) := lt_of_le_of_ne ha_nonneg (Ne.symm ha)
    let w : n → ℝ := Ψ⁻¹ *ᵥ c
    let t : ℝ := (c ⬝ᵥ v) / (c ⬝ᵥ w)
    have hquad : 0 ≤ (v - t • w) ⬝ᵥ (Ψ *ᵥ (v - t • w)) := by
      simpa using hΨ.posSemidef.dotProduct_mulVec_nonneg (v - t • w)
    have hΨ_symm : Ψᵀ = Ψ := Matrix.isHermitian_iff_isSymm.mp hΨ.isHermitian
    have hwv : w ⬝ᵥ (Ψ *ᵥ v) = c ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, ← hΨ_symm, Matrix.vecMul_transpose, hΨ_inv]
    have hvw : v ⬝ᵥ (Ψ *ᵥ w) = c ⬝ᵥ v := by
      rw [hΨ_inv, dotProduct_comm]
    have hww : w ⬝ᵥ (Ψ *ᵥ w) = c ⬝ᵥ w := by
      rw [hΨ_inv, dotProduct_comm]
    have hexpand :
        (v - t • w) ⬝ᵥ (Ψ *ᵥ (v - t • w)) =
          v ⬝ᵥ (Ψ *ᵥ v) - t * (v ⬝ᵥ (Ψ *ᵥ w)) -
            t * (w ⬝ᵥ (Ψ *ᵥ v)) + t * t * (w ⬝ᵥ (Ψ *ᵥ w)) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [hexpand, hvw, hwv, hww] at hquad
    have hmul : 0 ≤ (c ⬝ᵥ w) *
        (v ⬝ᵥ (Ψ *ᵥ v) - t * (c ⬝ᵥ v) - t * (c ⬝ᵥ v) + t * t * (c ⬝ᵥ w)) :=
      mul_nonneg ha_pos.le hquad
    have ht : (c ⬝ᵥ w) * t = c ⬝ᵥ v := mul_div_cancel₀ _ ha_pos.ne'
    have hident :
        (c ⬝ᵥ w) * (v ⬝ᵥ (Ψ *ᵥ v) - t * (c ⬝ᵥ v) - t * (c ⬝ᵥ v) + t * t * (c ⬝ᵥ w)) =
          (c ⬝ᵥ w) * (v ⬝ᵥ (Ψ *ᵥ v)) - (c ⬝ᵥ v) ^ 2 := by
      calc
        (c ⬝ᵥ w) * (v ⬝ᵥ (Ψ *ᵥ v) - t * (c ⬝ᵥ v) - t * (c ⬝ᵥ v) + t * t * (c ⬝ᵥ w))
            = (c ⬝ᵥ w) * (v ⬝ᵥ (Ψ *ᵥ v)) - 2 * ((c ⬝ᵥ w) * t) * (c ⬝ᵥ v) +
                ((c ⬝ᵥ w) * t) ^ 2 := by ring
        _ = (c ⬝ᵥ w) * (v ⬝ᵥ (Ψ *ᵥ v)) - (c ⬝ᵥ v) ^ 2 := by rw [ht]; ring
    linarith

private lemma coord_sub_le_of_sq_bound {x xr bound V d : ℝ}
    (hxr : xr ≤ bound) (hd : 0 ≤ d) (hcs : (x - xr) ^ 2 ≤ d * V)
    (hV : V ≤ (xr - bound) ^ 2 / d) :
    x ≤ bound := by
  by_cases hd0 : d = 0
  · subst hd0
    rw [zero_mul] at hcs
    nlinarith
  · have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    have hsq : (x - xr) ^ 2 ≤ (bound - xr) ^ 2 := by
      calc
        (x - xr) ^ 2 ≤ d * V := hcs
        _ ≤ d * ((xr - bound) ^ 2 / d) := mul_le_mul_of_nonneg_left hV hd
        _ = (bound - xr) ^ 2 := by rw [mul_div_cancel₀ _ hd_pos.ne']; ring
    have habs : x - xr ≤ bound - xr :=
      (abs_le_of_sq_le_sq' hsq (sub_nonneg.mpr hxr)).2
    linarith

private lemma bound_le_coord_of_sq_bound {x xr bound V d : ℝ}
    (hxr : bound ≤ xr) (hd : 0 ≤ d) (hcs : (x - xr) ^ 2 ≤ d * V)
    (hV : V ≤ (-xr + bound) ^ 2 / d) :
    bound ≤ x := by
  by_cases hd0 : d = 0
  · subst hd0
    rw [zero_mul] at hcs
    nlinarith
  · have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    have hsq : (xr - x) ^ 2 ≤ (xr - bound) ^ 2 := by
      calc
        (xr - x) ^ 2 = (x - xr) ^ 2 := by ring
        _ ≤ d * V := hcs
        _ ≤ d * ((-xr + bound) ^ 2 / d) := mul_le_mul_of_nonneg_left hV hd
        _ = (xr - bound) ^ 2 := by rw [mul_div_cancel₀ _ hd_pos.ne']; ring
    have habs : xr - x ≤ xr - bound :=
      (abs_le_of_sq_le_sq' hsq (sub_nonneg.mpr hxr)).2
    linarith

/-- **Box feasibility of the Lyapunov terminal ellipsoid**: whenever `Ψ.PosDef`,
`xr ∈ stateBox xMin xMax`, and `ur ∈ inputBox uMin uMax`, every state `x` with
`(x, r) ∈ lyapTerminalSet ...` satisfies `x ∈ stateBox xMin xMax` and
`ur + K *ᵥ (x - xr) ∈ inputBox uMin uMax`. -/
theorem lyapTerminalSet_mem_stateBox_and_inputBox
    {n p m : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix p n ℝ} {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef)
    {xMin xMax : n → ℝ} {uMin uMax : p → ℝ}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hxr : xr ∈ stateBox xMin xMax)
    (hur : ur ∈ inputBox uMin uMax)
    {x : n → ℝ} (hx : (x, r) ∈ lyapTerminalSet K Ψ xMin xMax uMin uMax xr ur) :
    x ∈ stateBox xMin xMax ∧ (ur + K *ᵥ (x - xr)) ∈ inputBox uMin uMax := by
  have hxr' := mem_stateBox_iff.mp hxr
  have hur' := mem_inputBox_iff.mp hur
  have hx' := mem_lyapTerminalSet_iff.mp hx
  let V : ℝ := (x - xr) ⬝ᵥ (Ψ *ᵥ (x - xr))
  refine ⟨mem_stateBox_iff.mpr fun i ↦ ?_, mem_inputBox_iff.mpr fun j ↦ ?_⟩
  · let e : n → ℝ := Pi.single i 1
    have hdot : e ⬝ᵥ (x - xr) = x i - xr i := by simp [e, dotProduct, Pi.single_apply]
    have hquad : e ⬝ᵥ (Ψ⁻¹ *ᵥ e) = Ψ⁻¹ i i := by
      simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
    have hcs : (x i - xr i) ^ 2 ≤ Ψ⁻¹ i i * V := by
      simpa [hdot, hquad, V] using sq_dotProduct_le_quadForm_mul_inv hΨ e (x - xr)
    have hd_pos : 0 < Ψ⁻¹ i i := hΨ.inv.diag_pos
    have hlo := hx' (Sum.inl (Sum.inr i))
    have hhi := hx' (Sum.inl (Sum.inl i))
    simp only [lyapGamma_inl_inr, lyapGamma_inl_inl, ite_eq_right hd_pos.ne',
      WithTop.coe_le_coe] at hlo hhi
    exact ⟨bound_le_coord_of_sq_bound (hxr' i).1 hd_pos.le hcs hlo,
      coord_sub_le_of_sq_bound (hxr' i).2 hd_pos.le hcs hhi⟩
  · let c : n → ℝ := fun i ↦ K j i
    have hdot : c ⬝ᵥ (x - xr) = (ur + K *ᵥ (x - xr)) j - ur j := by
      simp [c, dotProduct, Matrix.mulVec]
    have hquad : c ⬝ᵥ (Ψ⁻¹ *ᵥ c) = (K * Ψ⁻¹ * Kᵀ) j j := by
      simp only [c, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hd_nonneg : 0 ≤ (K * Ψ⁻¹ * Kᵀ) j j :=
      hquad ▸ (by simpa using hΨ.inv.posSemidef.dotProduct_mulVec_nonneg c)
    have hcs : ((ur + K *ᵥ (x - xr)) j - ur j) ^ 2 ≤ (K * Ψ⁻¹ * Kᵀ) j j * V := by
      simpa [hdot, hquad, V] using sq_dotProduct_le_quadForm_mul_inv hΨ c (x - xr)
    by_cases h0 : (K * Ψ⁻¹ * Kᵀ) j j = 0
    · have hsq0 : ((ur + K *ᵥ (x - xr)) j - ur j) ^ 2 ≤ 0 := by simpa [h0] using hcs
      have heq : (ur + K *ᵥ (x - xr)) j = ur j :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
      exact heq ▸ hur' j
    · have hlo := hx' (Sum.inr (Sum.inr j))
      have hhi := hx' (Sum.inr (Sum.inl j))
      simp only [lyapGamma_inr_inr, lyapGamma_inr_inl, ite_eq_right h0,
        WithTop.coe_le_coe] at hlo hhi
      exact ⟨bound_le_coord_of_sq_bound (hur' j).1 hd_nonneg hcs hlo,
        coord_sub_le_of_sq_bound (hur' j).2 hd_nonneg hcs hhi⟩

private lemma lyapTerminalSet_step
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ} {Ψ : Matrix n n ℝ}
    {xMin xMax : n → ℝ} {uMin uMax : p → ℝ}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur)
    (hStein : (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosSemidef)
    {x : n → ℝ} (hx : (x, r) ∈ lyapTerminalSet K Ψ xMin xMax uMin uMax xr ur) :
    (sys.A *ᵥ x + sys.B *ᵥ (ur + K *ᵥ (x - xr)), r) ∈
      lyapTerminalSet K Ψ xMin xMax uMin uMax xr ur := by
  have hdiff := closedLoop_sub_steadyState (K := K) hss x
  have htele := Matrix.dotProduct_steinLinearMap_mulVec (sys.A + sys.B * K) Ψ (x - xr)
  have hnonneg :
      0 ≤ (x - xr) ⬝ᵥ (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ *ᵥ (x - xr)) := by
    simpa using hStein.dotProduct_mulVec_nonneg (x - xr)
  have hdec :
      ((sys.A *ᵥ x + sys.B *ᵥ (ur + K *ᵥ (x - xr))) - xr) ⬝ᵥ
          (Ψ *ᵥ ((sys.A *ᵥ x + sys.B *ᵥ (ur + K *ᵥ (x - xr))) - xr)) ≤
        (x - xr) ⬝ᵥ (Ψ *ᵥ (x - xr)) := by
    rw [hdiff]
    linarith
  rw [mem_lyapTerminalSet_iff] at hx ⊢
  intro idx
  exact (WithTop.coe_le_coe.mpr hdec).trans (hx idx)

/-- **Positive invariance of the Lyapunov-based terminal constraint set**: whenever `(xr, ur)` is
a steady state for `r` inside `stateBox xMin xMax × inputBox uMin uMax`, `Ψ.PosDef`, and
`steinLinearMap (A + B * K) Ψ` is positive semidefinite,
`{x | (x, r) ∈ lyapTerminalSet ...}` is positive invariant under
`x ↦ A x + B (ur + K (x - xr))` inside `stateBox xMin xMax`. -/
theorem isPositiveInvariantSet_lyapTerminalSet
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ} {Ψ : Matrix n n ℝ}
    {xMin xMax : n → ℝ} {uMin uMax : p → ℝ}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur)
    (hΨ : Ψ.PosDef)
    (hStein : (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosSemidef)
    (hxr : xr ∈ stateBox xMin xMax)
    (hur : ur ∈ inputBox uMin uMax) :
    Dynamics.IsPositiveInvariantSet
      (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ (ur + K *ᵥ (x - xr)))
      (stateBox xMin xMax)
      {x | (x, r) ∈ lyapTerminalSet K Ψ xMin xMax uMin uMax xr ur} :=
  Dynamics.isPositiveInvariantSet_iff.mpr
    ⟨fun _ hx ↦ (lyapTerminalSet_mem_stateBox_and_inputBox hΨ hxr hur hx).1,
      fun _ hx ↦ lyapTerminalSet_step hss hStein hx⟩

/-- **Conservatism inclusion ($\Omega_{\mathrm{lyap}} \subseteq \mathcal{O}_\infty$)**: every
point in `lyapTerminalSet` belongs to `maximalOutputAdmissibleSet`. -/
theorem lyapTerminalSet_subset_maximalOutputAdmissibleSet
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ} {Ψ : Matrix n n ℝ}
    {xMin xMax : n → ℝ} {uMin uMax : p → ℝ}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur)
    (hΨ : Ψ.PosDef)
    (hStein : (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosSemidef)
    (hxr : xr ∈ stateBox xMin xMax)
    (hur : ur ∈ inputBox uMin uMax) :
    lyapTerminalSet K Ψ xMin xMax uMin uMax xr ur ⊆
      maximalOutputAdmissibleSet sys K xMin xMax uMin uMax xr ur := by
  rintro ⟨x, r'⟩ hx
  have hx_r : x ∈ {z : n → ℝ | (z, r) ∈ lyapTerminalSet K Ψ xMin xMax uMin uMax xr ur} :=
    mem_lyapTerminalSet_iff.mpr (mem_lyapTerminalSet_iff.mp hx)
  exact mem_maximalOutputAdmissibleSet_of_invariant
    (S := {z : n → ℝ | (z, r) ∈ lyapTerminalSet K Ψ xMin xMax uMin uMax xr ur})
    (fun z hz ↦ lyapTerminalSet_mem_stateBox_and_inputBox hΨ hxr hur hz)
    (fun z hz ↦ lyapTerminalSet_step hss hStein hz) hx_r r'

/-- **Conservatism comparison
($\Omega_{\mathrm{lyap}} \subseteq \Omega_{\mathrm{pred}}(\omega^\ast)$)**:
for every horizon `ωStar : ℕ`, `lyapTerminalSet` is contained in `predTerminalSet ... ωStar`. -/
theorem lyapTerminalSet_subset_predTerminalSet
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ} {Ψ : Matrix n n ℝ}
    {xMin xMax : n → ℝ} {uMin uMax : p → ℝ}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur)
    (hΨ : Ψ.PosDef)
    (hStein : (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosSemidef)
    (hxr : xr ∈ stateBox xMin xMax)
    (hur : ur ∈ inputBox uMin uMax)
    (ωStar : ℕ) :
    lyapTerminalSet K Ψ xMin xMax uMin uMax xr ur ⊆
      predTerminalSet sys K xMin xMax uMin uMax xr ur ωStar :=
  (lyapTerminalSet_subset_maximalOutputAdmissibleSet hss hΨ hStein hxr hur).trans
    (maximalOutputAdmissibleSet_subset_predTerminalSet sys K xMin xMax uMin uMax xr ur ωStar)

/-- Counterexample demonstrating that replacing $\bar{\mathbf{u}}_r$ by $K\bar{\mathbf{u}}_r$ in
`printedLyapGammaUpperInput` admits states whose terminal control input violates
`inputBox uMin uMax`. -/
theorem printedLyapGamma_counterexample :
    ∃ (sys : DiscreteLTISystem (Fin 1) (Fin 1) (Fin 1))
      (K Ψ : Matrix (Fin 1) (Fin 1) ℝ)
      (xMin xMax uMin uMax : Fin 1 → ℝ) (r xr ur x : Fin 1 → ℝ),
      Matrix.IsControllable sys.A sys.B ∧
      Matrix.IsObservable sys.A sys.C ∧
      (sys.A + sys.B * K).IsSchurStable ∧
      Ψ.PosDef ∧
      (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosDef ∧
      IsSteadyState sys r xr ur ∧
      xr ∈ interior (stateBox xMin xMax) ∧
      ur ∈ interior (inputBox uMin uMax) ∧
      (∀ i : Fin 1,
        ↑((x - xr) ⬝ᵥ (Ψ *ᵥ (x - xr))) ≤
          lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inl (Sum.inl i)) ∧
        ↑((x - xr) ⬝ᵥ (Ψ *ᵥ (x - xr))) ≤
          lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inl (Sum.inr i)) ∧
        (x - xr) ⬝ᵥ (Ψ *ᵥ (x - xr)) ≤ printedLyapGammaUpperInput K Ψ uMax ur i ∧
        (x - xr) ⬝ᵥ (Ψ *ᵥ (x - xr)) ≤
          ((-K *ᵥ ur) i + uMin i) ^ 2 / ((K * Ψ⁻¹ * Kᵀ) i i)) ∧
      (ur + K *ᵥ (x - xr)) ∉ inputBox uMin uMax ∧
      (x, r) ∉ lyapTerminalSet K Ψ xMin xMax uMin uMax xr ur := by
  let sys : DiscreteLTISystem (Fin 1) (Fin 1) (Fin 1) := { A := 0, B := 1, C := 1, D := 0 }
  let K : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let Ψ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let xMin : Fin 1 → ℝ := ![-2]; let xMax : Fin 1 → ℝ := ![2]
  let uMin : Fin 1 → ℝ := ![-1]; let uMax : Fin 1 → ℝ := ![1]
  let r : Fin 1 → ℝ := ![1 / 2]; let xr : Fin 1 → ℝ := ![1 / 2]; let ur : Fin 1 → ℝ := ![1 / 2]
  let x : Fin 1 → ℝ := ![7 / 4]
  have hΨ : Ψ.PosDef := Matrix.PosDef.one
  have hStein_eq : Matrix.steinLinearMap (sys.A + sys.B * K) Ψ = (3 / 4 : ℝ) • 1 := by
    rw [Matrix.steinLinearMap_apply]
    ext i j; fin_cases i; fin_cases j; simp [sys, K, Ψ]; norm_num
  have hStein : (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosDef :=
    hStein_eq ▸ Matrix.PosDef.one.smul (by norm_num)
  have hxr : xr ∈ interior (stateBox xMin xMax) := by
    rw [mem_interior_stateBox_iff]; intro i; fin_cases i; norm_num [xMin, xMax, xr]
  have hur : ur ∈ interior (inputBox uMin uMax) := by
    rw [mem_interior_inputBox_iff]; intro i; fin_cases i; norm_num [uMin, uMax, ur]
  have hu_not_mem : (ur + K *ᵥ (x - xr)) ∉ inputBox uMin uMax := by
    intro hmem
    have h0 := (mem_inputBox_iff.mp hmem 0).2
    simp [K, ur, x, xr, uMax, Matrix.mulVec, dotProduct] at h0
    norm_num at h0
  refine ⟨sys, K, Ψ, xMin, xMax, uMin, uMax, r, xr, ur, x,
    ?_, ?_, ?_, hΨ, hStein, ?_, hxr, hur, ?_, hu_not_mem, ?_⟩
  · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro z
    simpa [sys] using Matrix.mulVec_mem_reachableSubmodule sys.A sys.B z
  · rw [Matrix.isObservable_iff_forall_eq_zero]
    intro z hz
    simpa [sys] using hz 0
  · simpa [sys, K] using (Matrix.isSchurStable_smul_one (n := Fin 1) (r := 1 / 2) (by norm_num))
  · rw [isSteadyState_iff]
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [sys, r, xr, ur]
  · intro i
    fin_cases i
    simp only [lyapGamma_inl_inl, lyapGamma_inl_inr, Ψ, inv_one, Matrix.one_apply_eq,
      ite_eq_right one_ne_zero, WithTop.coe_le_coe]
    simp only [K, xMin, xMax, uMin, uMax, xr, ur, x, printedLyapGammaUpperInput_def,
      Matrix.mulVec, dotProduct]
    norm_num
  · intro hx_mem
    exact hu_not_mem (lyapTerminalSet_mem_stateBox_and_inputBox hΨ
      (interior_subset hxr) (interior_subset hur) hx_mem).2

/-- Concrete 2-state, 2-input, 2-output witness demonstrating strict conservatism
$\Omega_{\mathrm{lyap}} \subsetneq \mathcal{O}_\infty = \Omega_{\mathrm{pred}}(0)$ on a
controllable, observable, Schur-stable system with non-degenerate feedback gain (`K ≠ 0` and
strictly positive `lyapGamma` denominators). -/
theorem exists_lyapTerminalSet_ssubset_predTerminalSet_witness :
    ∃ (sys : DiscreteLTISystem (Fin 2) (Fin 2) (Fin 2))
      (K Ψ : Matrix (Fin 2) (Fin 2) ℝ)
      (xMin xMax uMin uMax r xr ur : Fin 2 → ℝ)
      (ωStar : ℕ),
      Matrix.IsControllable sys.A sys.B ∧
      Matrix.IsObservable sys.A sys.C ∧
      (sys.A + sys.B * K).IsSchurStable ∧
      Ψ.PosDef ∧
      (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosDef ∧
      (∀ j, 0 < (K * Ψ⁻¹ * Kᵀ) j j) ∧
      IsSteadyState sys r xr ur ∧
      xr ∈ interior (stateBox xMin xMax) ∧
      ur ∈ interior (inputBox uMin uMax) ∧
      IsAlgo1TerminatedAt sys K xMin xMax uMin uMax xr ur ωStar ∧
      predTerminalSet sys K xMin xMax uMin uMax xr ur ωStar =
        maximalOutputAdmissibleSet sys K xMin xMax uMin uMax xr ur ∧
      lyapTerminalSet K Ψ xMin xMax uMin uMax xr ur ⊂
        predTerminalSet sys K xMin xMax uMin uMax xr ur ωStar := by
  let sys : DiscreteLTISystem (Fin 2) (Fin 2) (Fin 2) :=
    { A := (1 / 2 : ℝ) • 1, B := 1, C := 1, D := 0 }
  let K : Matrix (Fin 2) (Fin 2) ℝ := (-1 / 4 : ℝ) • 1
  let Ψ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let xMin : Fin 2 → ℝ := ![-1, -1]; let xMax : Fin 2 → ℝ := ![1, 1]
  let uMin : Fin 2 → ℝ := ![-1, -1]; let uMax : Fin 2 → ℝ := ![1, 1]
  let r : Fin 2 → ℝ := ![0, 0]; let xr : Fin 2 → ℝ := ![0, 0]; let ur : Fin 2 → ℝ := ![0, 0]
  have hctrl : Matrix.IsControllable sys.A sys.B := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro z
    simpa [sys] using Matrix.mulVec_mem_reachableSubmodule sys.A sys.B z
  have hobs : Matrix.IsObservable sys.A sys.C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro z hz
    simpa [sys] using hz 0
  have hAcl : sys.A + sys.B * K = (1 / 4 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sys, K] <;> norm_num
  have hSchur : (sys.A + sys.B * K).IsSchurStable :=
    hAcl ▸ Matrix.isSchurStable_smul_one (n := Fin 2) (r := 1 / 4) (by norm_num)
  have hΨ : Ψ.PosDef := Matrix.PosDef.one
  have hStein_eq : Matrix.steinLinearMap (sys.A + sys.B * K) Ψ = (15 / 16 : ℝ) • 1 := by
    rw [Matrix.steinLinearMap_apply, hAcl]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ψ] <;> norm_num
  have hStein : (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosDef :=
    hStein_eq ▸ Matrix.PosDef.one.smul (by norm_num)
  have hDenom : ∀ j, 0 < (K * Ψ⁻¹ * Kᵀ) j j := fun j ↦ by
    fin_cases j <;> simp [K, Ψ]
  have hss : IsSteadyState sys r xr ur := by
    rw [isSteadyState_iff]
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;> simp [sys, xr, ur, Matrix.smul_mulVec]
    · ext i; fin_cases i <;> simp [sys, r, xr, ur]
  have hxr : xr ∈ interior (stateBox xMin xMax) := by
    rw [mem_interior_stateBox_iff]; intro i; fin_cases i <;> norm_num [xMin, xMax, xr]
  have hur : ur ∈ interior (inputBox uMin uMax) := by
    rw [mem_interior_inputBox_iff]; intro i; fin_cases i <;> norm_num [uMin, uMax, ur]
  have hTerm : IsAlgo1TerminatedAt sys K xMin xMax uMin uMax xr ur 0 := by
    rw [isAlgo1TerminatedAt_iff]
    intro x hx
    have h0 := (algo1ConstraintFun_nonpos_iff sys K xMin xMax uMin uMax xr ur x 0).mp
      fun idx ↦ hx idx 0 le_rfl
    have hx0 : ∀ i : Fin 2, -1 ≤ x i ∧ x i ≤ 1 := by
      simpa [predTermState_zero, mem_stateBox_iff, xMin, xMax] using h0.1
    refine (algo1ConstraintFun_nonpos_iff sys K xMin xMax uMin uMax xr ur x 1).mpr ⟨?_, ?_⟩
    · rw [mem_stateBox_iff]
      intro i
      have hxi0 := hx0 0; have hxi1 := hx0 1
      fin_cases i <;>
        simp [predTermState_succ, sys, K, xr, ur, xMin, xMax,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_mulVec] <;>
        constructor <;> linarith
    · rw [mem_inputBox_iff]
      intro j
      have hxi0 := hx0 0; have hxi1 := hx0 1
      fin_cases j <;>
        simp [predTermInput_succ, sys, K, xr, ur, uMin, uMax,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_mulVec] <;>
        constructor <;> linarith
  have hSub : lyapTerminalSet K Ψ xMin xMax uMin uMax xr ur ⊆
      predTerminalSet sys K xMin xMax uMin uMax xr ur 0 :=
    lyapTerminalSet_subset_predTerminalSet hss hΨ hStein.posSemidef
      (interior_subset hxr) (interior_subset hur) 0
  have hStrict : ¬ (predTerminalSet sys K xMin xMax uMin uMax xr ur 0 ⊆
      lyapTerminalSet K Ψ xMin xMax uMin uMax xr ur) := by
    intro hsup
    let corner : Fin 2 → ℝ := ![1, 1]
    have hcorner_pred :
        (corner, r) ∈ predTerminalSet sys K xMin xMax uMin uMax xr ur 0 := by
      rw [mem_predTerminalSet_iff]
      intro ω hω
      obtain rfl : ω = 0 := Nat.le_zero.mp hω
      refine ⟨mem_stateBox_iff.mpr fun i ↦ ?_, mem_inputBox_iff.mpr fun j ↦ ?_⟩
      · fin_cases i <;> norm_num [predTermState_zero, corner, xMin, xMax]
      · fin_cases j <;> norm_num [predTermInput_zero, K, corner, xr, ur, uMin, uMax,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_mulVec]
    have hcorner_lyap := (mem_lyapTerminalSet_iff.mp (hsup hcorner_pred)) (Sum.inl (Sum.inl 0))
    simp [Ψ, K, corner, xr, xMax, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hcorner_lyap
    norm_num at hcorner_lyap
  exact ⟨sys, K, Ψ, xMin, xMax, uMin, uMax, r, xr, ur, 0,
    hctrl, hobs, hSchur, hΨ, hStein, hDenom, hss, hxr, hur, hTerm,
    predTerminalSet_eq_maximalOutputAdmissibleSet_of_isAlgo1TerminatedAt hTerm,
    ssubset_iff_subset_ne.mpr ⟨hSub, fun heq ↦ hStrict (heq ▸ Set.Subset.rfl)⟩⟩

end LyapunovTerminalSet

end Papers.arxiv_2507_00863

end
