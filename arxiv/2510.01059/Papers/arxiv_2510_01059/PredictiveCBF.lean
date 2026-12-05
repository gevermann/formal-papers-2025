module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Augusto Paredes Salazar, James
   Usevitch, Ankit Goel, "Predictive Control Barrier Functions for Discrete-Time Linear Systems
   with Unmodeled Delays", arXiv:2510.01059 (v1), https://arxiv.org/abs/2510.01059. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2510_01059.HighOrderCBF
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Predictive Control Barrier Functions for Discrete-Time Linear Systems

This module formalizes Section IV (`\label{sec:pcbf}`, lines 622–890 of `main.tex`) of
`arXiv:2510.01059v1` together with the 1D constrained linear least-squares projection solver used in
Section V, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Iterated horizon dynamics (`\label{eq:chi_dyn}`)**:
   - Constant-input $\ell_{\mathrm{h}}$-step iteration `iteratedStep f l x u` and its equivalence
     `iteratedStep_eq_stateRollout_const` with `Dynamics.stateRollout` under a constant input.
2. **Multi-step LTI prediction matrices (`\label{eq:linear_ss_dt}`–`\label{eq:B_pred}`)**:
   - Prediction state matrix `predStateMatrix A l_h = A ^ l_h` and prediction input matrix
     `predInputMatrix A B l_h = (∑ i ∈ Finset.range l_h, A ^ i) * B`.
   - Multi-step expansion `controlTrajectory_add_horizon` along `Matrix.controlTrajectory` (with
     counterexample `linear_ss_dt_horizon_index_counterexample` to the reversed input index in
     line 708), constant-input specialization `controlTrajectory_const_horizon`, and LTI iterated
     step identity `iteratedStep_lti_eq`.
3. **Subsampled LTI relative degree (`\label{eq:chi_dynamics}`, Proposition IV.1)**:
   - LTI relative degree predicate `HasLtiRelativeDegree A B C ρ` and equivalence
     `hasRelativeDegree_lti_iff_hasLtiRelativeDegree` with nonlinear `HasRelativeDegree`.
   - Subsampled output expansion `subsampled_output_expansion` and Markov parameter isolation
     `subsampled_output_expansion_split`.
   - Repaired Proposition IV.1 for both the proof's subsampled Markov parameters
     (`subsampled_markov_eq_zero_of_lt_ceil`, `subsampled_relative_degree_ceil`) and the
     constant-input horizon system $(A_{\ell_{\mathrm{h}}}, B_{\ell_{\mathrm{h}}}, C)$
     (`pred_markov_eq_sum`, `pred_markov_eq_zero_of_lt_ceil`, `hasLtiRelativeDegree_pred_ceil`,
     `hasLtiRelativeDegree_pred_of_dvd`, `hasLtiRelativeDegree_pred_one_of_eq`), together with
     counterexamples `subsampled_relative_degree_ceil_counterexample` (to the inverted ratio
     $\lceil \ell_{\mathrm{h}} / \rho \rceil$) and
     `pred_relative_degree_cancellation_counterexample` (sharpness of non-cancellation when
     $\ell_{\mathrm{h}} \nmid \rho$).
4. **Polytopic PCBF safety filter (`\label{eq:poly_CBF}`–`\label{eq:mpcbf_3}`)**:
   - Polytopic barrier `polytopicBarrier A_cbf b_cbf x = A_cbf *ᵥ x + b_cbf`, filter matrix
     `pcbfFilterMatrix`, and filter right-hand side `pcbfFilterRHS`.
   - Equivalence `pcbf_filter_iff_barrier_decay` between the linear filter inequality and
     geometric barrier decay, closed-loop forward invariance `pcbf_closedLoop_mem_cbfSafeSet` and
     `pcbf_closedLoop_pos`, and intended-domain non-vacuity witness `pcbf_closedLoop_nonvacuous`.
5. **1D constrained linear least-squares projection solver**:
   - Scalar linear inequality feasible set `scalarLinearFeasibleSet a b`, interval characterization
     `mem_scalarLinearFeasibleSet_iff_Icc`, Euclidean projector `scalarLinearProjector`, and
     optimality bounds `scalarLinearProjector_sq_le` and `scalarLinearProjector_dist_le`.

## Main declarations

- `Papers.arxiv_2510_01059.iteratedStep`,
  `Papers.arxiv_2510_01059.iteratedStep_eq_stateRollout_const`.
- `Papers.arxiv_2510_01059.predStateMatrix`, `Papers.arxiv_2510_01059.predInputMatrix`,
  `Papers.arxiv_2510_01059.controlTrajectory_add_horizon`,
  `Papers.arxiv_2510_01059.linear_ss_dt_horizon_index_counterexample`,
  `Papers.arxiv_2510_01059.controlTrajectory_const_horizon`,
  `Papers.arxiv_2510_01059.iteratedStep_lti_eq`.
- `Papers.arxiv_2510_01059.HasLtiRelativeDegree`,
  `Papers.arxiv_2510_01059.hasRelativeDegree_lti_iff_hasLtiRelativeDegree`,
  `Papers.arxiv_2510_01059.subsampled_output_expansion`,
  `Papers.arxiv_2510_01059.subsampled_markov_eq_zero_of_lt_ceil`,
  `Papers.arxiv_2510_01059.subsampled_relative_degree_ceil`,
  `Papers.arxiv_2510_01059.pred_markov_eq_sum`,
  `Papers.arxiv_2510_01059.pred_markov_eq_zero_of_lt_ceil`,
  `Papers.arxiv_2510_01059.hasLtiRelativeDegree_pred_ceil`,
  `Papers.arxiv_2510_01059.hasLtiRelativeDegree_pred_of_dvd`,
  `Papers.arxiv_2510_01059.hasLtiRelativeDegree_pred_one_of_eq`,
  `Papers.arxiv_2510_01059.subsampled_relative_degree_ceil_counterexample`,
  `Papers.arxiv_2510_01059.pred_relative_degree_cancellation_counterexample`.
- `Papers.arxiv_2510_01059.polytopicBarrier`, `Papers.arxiv_2510_01059.pcbfFilterMatrix`,
  `Papers.arxiv_2510_01059.pcbfFilterRHS`,
  `Papers.arxiv_2510_01059.pcbf_filter_iff_barrier_decay`,
  `Papers.arxiv_2510_01059.pcbf_closedLoop_mem_cbfSafeSet`,
  `Papers.arxiv_2510_01059.pcbf_closedLoop_pos`,
  `Papers.arxiv_2510_01059.pcbf_closedLoop_nonvacuous`.
- `Papers.arxiv_2510_01059.scalarLinearFeasibleSet`,
  `Papers.arxiv_2510_01059.mem_scalarLinearFeasibleSet_iff_Icc`,
  `Papers.arxiv_2510_01059.scalarLinearProjector`,
  `Papers.arxiv_2510_01059.scalarLinearProjector_sq_le`,
  `Papers.arxiv_2510_01059.scalarLinearProjector_dist_le`.

## Source correspondence

In `main.tex` (`arXiv:2510.01059v1`):
- `\label{eq:chi_dyn}` (lines 651–660): `iteratedStep`, `iteratedStep_eq_stateRollout_const`.
- `\label{eq:linear_ss_dt}`–`\label{eq:B_pred}` (lines 698–729): `predStateMatrix`,
  `predInputMatrix`, `controlTrajectory_add_horizon`,
  `linear_ss_dt_horizon_index_counterexample`, `controlTrajectory_const_horizon`,
  `iteratedStep_lti_eq`.
- `\label{eq:chi_dynamics}`, Proposition IV.1 (lines 760–793): `HasLtiRelativeDegree`,
  `hasRelativeDegree_lti_iff_hasLtiRelativeDegree`, `subsampled_output_expansion`,
  `subsampled_output_expansion_split`, `subsampled_markov_eq_zero_of_lt_ceil`,
  `subsampled_relative_degree_ceil`, `pred_markov_eq_sum`, `pred_markov_eq_zero_of_lt_ceil`,
  `hasLtiRelativeDegree_pred_ceil`, `hasLtiRelativeDegree_pred_of_dvd`,
  `mul_predInputMatrix_eq_sum`, `hasLtiRelativeDegree_pred_one_of_eq`,
  `subsampled_relative_degree_ceil_counterexample`,
  `pred_relative_degree_cancellation_counterexample`.
- `\label{eq:poly_CBF}`–`\label{eq:mpcbf_3}` (lines 842–890): `polytopicBarrier`,
  `pcbfFilterMatrix`, `pcbfFilterRHS`, `pcbf_filter_iff_barrier_decay`,
  `pcbf_closedLoop_mem_cbfSafeSet`, `pcbf_closedLoop_pos`, `pcbf_closedLoop_nonvacuous`.
- Section V, eqs. (24) & (30)–(32) (lines 1105–1113): `scalarLinearFeasibleSet`,
  `mem_scalarLinearFeasibleSet_iff_Icc`, `scalarLinearProjector`, `scalarLinearProjector_sq_le`,
  `scalarLinearProjector_dist_le`.
-/

public section

namespace Papers.arxiv_2510_01059

open Matrix Set

/-! ### 1. Iterated horizon dynamics -/

section IteratedDynamics

variable {X U : Type*}

/-- Constant-input $\ell$-step iterated transition map
$f^\ell(x, u) = f(f(\ldots f(x, u), \ldots), u)$ applying $f(\cdot, u)$ recursively $\ell$ times
(`\label{eq:chi_dyn}`). -/
def iteratedStep (f : X → U → X) : ℕ → X → U → X :=
  Nat.rec (fun x _ ↦ x) (fun _ ih x u ↦ f (ih x u) u)

/-- Definitional identity for `iteratedStep`. -/
theorem iteratedStep_def (f : X → U → X) :
    iteratedStep f = Nat.rec (fun x _ ↦ x) (fun _ ih x u ↦ f (ih x u) u) := by rfl

@[simp, grind =]
lemma iteratedStep_zero (f : X → U → X) (x : X) (u : U) :
    iteratedStep f 0 x u = x := by rfl

@[simp, grind =]
lemma iteratedStep_succ (f : X → U → X) (k : ℕ) (x : X) (u : U) :
    iteratedStep f (k + 1) x u = f (iteratedStep f k x u) u := by rfl

/-- Applying `iteratedStep f l x₀ u` coincides with evaluating `Dynamics.stateRollout` at step `l`
under the constant control sequence `fun _ ↦ u`. -/
theorem iteratedStep_eq_stateRollout_const (f : X → U → X) (l : ℕ) (x₀ : X) (u : U) :
    iteratedStep f l x₀ u = Dynamics.stateRollout (fun _ ↦ f) x₀ (fun _ ↦ u) l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [iteratedStep_succ, Dynamics.stateRollout_succ, ih]

end IteratedDynamics

/-! ### 2. Multi-step LTI prediction matrices -/

section LinearPrediction

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Multi-step LTI prediction state matrix $A_{\ell_{\mathrm{h}}} = A^{\ell_{\mathrm{h}}}$
(`\label{eq:B_pred}`). -/
def predStateMatrix (A : Matrix n n ℝ) (l_h : ℕ) : Matrix n n ℝ :=
  A ^ l_h

/-- Definitional identity for `predStateMatrix`. -/
theorem predStateMatrix_def (A : Matrix n n ℝ) (l_h : ℕ) :
    predStateMatrix A l_h = A ^ l_h := by rfl

@[simp, grind =]
lemma predStateMatrix_zero (A : Matrix n n ℝ) :
    predStateMatrix A 0 = 1 :=
  pow_zero A

@[simp, grind =]
lemma predStateMatrix_succ (A : Matrix n n ℝ) (l_h : ℕ) :
    predStateMatrix A (l_h + 1) = predStateMatrix A l_h * A :=
  pow_succ A l_h

/-- Multi-step LTI prediction input matrix
$B_{\ell_{\mathrm{h}}} = \left(\sum_{i = 0}^{\ell_{\mathrm{h}} - 1} A^i\right) B$
(`\label{eq:B_pred}`). -/
def predInputMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ) (l_h : ℕ) : Matrix n m ℝ :=
  (∑ i ∈ Finset.range l_h, A ^ i) * B

/-- Definitional identity for `predInputMatrix`. -/
theorem predInputMatrix_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (l_h : ℕ) :
    predInputMatrix A B l_h = (∑ i ∈ Finset.range l_h, A ^ i) * B := by rfl

@[simp, grind =]
lemma predInputMatrix_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    predInputMatrix A B 0 = 0 := by
  simp [predInputMatrix]

/-- **Multi-step LTI state expansion (`\label{eq:linear_ss_dt_horizon}`)**: along
`Matrix.controlTrajectory A B x₀ u`, the state at step $k + \ell_{\mathrm{h}}$ expands as
$x_{k + \ell_{\mathrm{h}}} = A_{\ell_{\mathrm{h}}} x_k +
\sum_{i = 0}^{\ell_{\mathrm{h}} - 1} A^i B u_{k + \ell_{\mathrm{h}} - 1 - i}$. -/
theorem controlTrajectory_add_horizon [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k l_h : ℕ) :
    Matrix.controlTrajectory A B x₀ u (k + l_h) =
      predStateMatrix A l_h *ᵥ Matrix.controlTrajectory A B x₀ u k +
        ∑ i ∈ Finset.range l_h, (A ^ i * B) *ᵥ u (k + (l_h - 1 - i)) := by
  rw [Matrix.controlTrajectory_add_time, Matrix.controlTrajectory_eq_pow_add_sum,
    predStateMatrix_def]
  congr 1
  refine Finset.sum_nbij (fun j ↦ l_h - 1 - j)
    (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
    (fun a ha b hb hab ↦ by
      dsimp only at hab
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      omega)
    (fun i hi ↦ ⟨l_h - 1 - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
      by dsimp only; have := Finset.mem_range.mp hi; omega⟩)
    (fun j hj ↦ ?_)
  have hjl : j < l_h := Finset.mem_range.mp hj
  have hsub : l_h - 1 - (l_h - 1 - j) = j := by omega
  rw [hsub]

/-- **Counterexample to the reversed input index in eq. (13) (`\label{eq:linear_ss_dt_horizon}`,
`main.tex` line 708)**: for scalar LTI system $A = [2]$, $B = [1]$, $x_0 = 0$, $u_0 = 1$,
$u_1 = 0$, and $\ell_{\mathrm{h}} = 2$, the actual state is $x_2 = A B u_0 + B u_1 = 2$, whereas
the unedited sum $A^2 x_0 + \sum_{i=0}^{1} A^i B u_i$ evaluates to $1 \ne 2$. -/
theorem linear_ss_dt_horizon_index_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let x₀ : Fin 1 → ℝ := ![0]
    let u : ℕ → Fin 1 → ℝ := fun t ↦ if t = 0 then ![1] else ![0]
    Matrix.controlTrajectory A B x₀ u 2 0 = 2 ∧
      ((A ^ 2 *ᵥ x₀ + ∑ i ∈ Finset.range 2, (A ^ i * B) *ᵥ u i : Fin 1 → ℝ) 0) = 1 ∧
      Matrix.controlTrajectory A B x₀ u 2 ≠
        A ^ 2 *ᵥ x₀ + ∑ i ∈ Finset.range 2, (A ^ i * B) *ᵥ u i := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  set B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  set x₀ : Fin 1 → ℝ := ![0]
  set u : ℕ → Fin 1 → ℝ := fun t ↦ if t = 0 then ![1] else ![0]
  have htrue : Matrix.controlTrajectory A B x₀ u 2 0 = 2 := by
    simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, A, B, x₀, u, dotProduct]
  have hlit : ((A ^ 2 *ᵥ x₀ + ∑ i ∈ Finset.range 2, (A ^ i * B) *ᵥ u i : Fin 1 → ℝ) 0) = 1 := by
    simp [Finset.sum_range_succ, A, B, x₀, u]
    simp [mulVec, dotProduct]
  refine ⟨htrue, hlit, fun heq ↦ ?_⟩
  have h0 := congrFun heq 0
  linarith

/-- **Constant-input horizon prediction (`\label{eq:linear_ss_dt_horizon_uk}`)**: when
$u_{k + i} = u_k$ for all $0 \le i < \ell_{\mathrm{h}}$, the state at step $k + \ell_{\mathrm{h}}$
satisfies $x_{k + \ell_{\mathrm{h}}} = A_{\ell_{\mathrm{h}}} x_k + B_{\ell_{\mathrm{h}}} u_k$. -/
theorem controlTrajectory_const_horizon [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) {k l_h : ℕ} {u_k : m → ℝ}
    (hconst : ∀ i < l_h, u (k + i) = u_k) :
    Matrix.controlTrajectory A B x₀ u (k + l_h) =
      predStateMatrix A l_h *ᵥ Matrix.controlTrajectory A B x₀ u k +
        predInputMatrix A B l_h *ᵥ u_k := by
  rw [controlTrajectory_add_horizon]
  congr 1
  have hsum : (∑ i ∈ Finset.range l_h, (A ^ i * B) *ᵥ u (k + (l_h - 1 - i))) =
      ∑ i ∈ Finset.range l_h, (A ^ i * B) *ᵥ u_k := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hil : i < l_h := Finset.mem_range.mp hi
    rw [hconst (l_h - 1 - i) (by omega)]
  rw [hsum, predInputMatrix_def, ← Matrix.mulVec_mulVec, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_mulVec]

omit [DecidableEq n] in
private lemma controlTrajectory_lti_eq_stateRollout [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (x : n → ℝ) (u : ℕ → m → ℝ) (l : ℕ) :
    Matrix.controlTrajectory A B x u l =
      Dynamics.stateRollout (fun _ z v ↦ A *ᵥ z + B *ᵥ v) x u l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Matrix.controlTrajectory_succ, Dynamics.stateRollout_succ, ih]

/-- **Explicit formula for $\ell_{\mathrm{h}}$-step iterated LTI dynamics**: applying
$x \mapsto A x + B u_k$ recursively $\ell_{\mathrm{h}}$ times yields
$A_{\ell_{\mathrm{h}}} x + B_{\ell_{\mathrm{h}}} u_k$. -/
theorem iteratedStep_lti_eq [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (l_h : ℕ)
    (x : n → ℝ) (u_k : m → ℝ) :
    iteratedStep (fun z v ↦ A *ᵥ z + B *ᵥ v) l_h x u_k =
      predStateMatrix A l_h *ᵥ x + predInputMatrix A B l_h *ᵥ u_k := by
  rw [iteratedStep_eq_stateRollout_const, ← controlTrajectory_lti_eq_stateRollout]
  simpa using controlTrajectory_const_horizon A B x (fun _ ↦ u_k) (k := 0) (l_h := l_h)
    (u_k := u_k) (fun _ _ ↦ rfl)

end LinearPrediction

/-! ### 3. Subsampled LTI relative degree (Proposition IV.1) -/

section SubsampledRelativeDegree

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- An LTI state-space triple $(A, B, C)$ has relative degree $\rho \in \mathbb{N}$ if $\rho > 0$,
all Markov parameters $C A^q B = 0$ for $0 \le q < \rho - 1$, and $C A^{\rho - 1} B \ne 0$. -/
def HasLtiRelativeDegree (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (ρ : ℕ) :
    Prop :=
  0 < ρ ∧ (∀ q < ρ - 1, C * A ^ q * B = 0) ∧ C * A ^ (ρ - 1) * B ≠ 0

/-- Definitional characterization of `HasLtiRelativeDegree`. -/
theorem hasLtiRelativeDegree_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (ρ : ℕ) :
    HasLtiRelativeDegree A B C ρ =
      (0 < ρ ∧ (∀ q < ρ - 1, C * A ^ q * B = 0) ∧ C * A ^ (ρ - 1) * B ≠ 0) := by rfl

@[simp, grind =]
lemma hasLtiRelativeDegree_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {ρ : ℕ} :
    HasLtiRelativeDegree A B C ρ ↔
      0 < ρ ∧ (∀ q < ρ - 1, C * A ^ q * B = 0) ∧ C * A ^ (ρ - 1) * B ≠ 0 := by exact Iff.rfl

/-- **Exact equivalence between nonlinear relative degree (`HasRelativeDegree`) and LTI relative
degree (`HasLtiRelativeDegree`)**: for discrete-time linear dynamics $x_{k+1} = A x_k + B u_k$
and affine output $h(x) = C x + d$, $h$ has relative degree $\rho$ with respect to $u$ if and
only if `HasLtiRelativeDegree A B C ρ`. -/
theorem hasRelativeDegree_lti_iff_hasLtiRelativeDegree [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (d : p → ℝ) (ρ : ℕ) :
    HasRelativeDegree (fun z v ↦ A *ᵥ z + B *ᵥ v) (fun z ↦ C *ᵥ z + d) ρ ↔
      HasLtiRelativeDegree A B C ρ := by
  classical
  rw [hasRelativeDegree_iff]
  have hexp : ∀ (x : n → ℝ) (u : ℕ → m → ℝ) (q : ℕ),
      C *ᵥ Dynamics.stateRollout (fun _ z v ↦ A *ᵥ z + B *ᵥ v) x u q + d =
        (C * A ^ q) *ᵥ x +
          (∑ i ∈ Finset.range q, (C * A ^ (q - 1 - i) * B) *ᵥ u i) + d := fun x u q ↦ by
    rw [← controlTrajectory_lti_eq_stateRollout, Matrix.controlTrajectory_eq_pow_add_sum,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · rintro ⟨hρ, hind, x, u₁, u₂, htail, hne⟩
    refine ⟨hρ, fun q hq ↦ ?_, fun hzero ↦ hne ?_⟩
    · ext i j
      have hq' := hind (q + 1) (by omega) 0 (fun t ↦ if t = 0 then Pi.single j 1 else 0)
        (fun _ ↦ 0)
      rw [hexp, hexp] at hq'
      simp only [Matrix.mulVec_zero, zero_add, Finset.sum_const_zero] at hq'
      rw [Finset.sum_range_succ'] at hq'
      have htail0 :
          (∑ k ∈ Finset.range q,
              (C * A ^ (q + 1 - 1 - (k + 1)) * B) *ᵥ
                (if k + 1 = 0 then (Pi.single j (1 : ℝ) : m → ℝ) else 0)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp
      rw [htail0, zero_add] at hq'
      have h0 : q + 1 - 1 - 0 = q := by omega
      rw [h0] at hq'
      simp only [↓reduceIte] at hq'
      have hi := congrFun hq' i
      simpa [Matrix.mulVec_single] using hi
    · rw [hexp, hexp]
      congr 2
      have hlen : ρ = (ρ - 1) + 1 := (Nat.sub_add_cancel hρ).symm
      rw [hlen, Finset.sum_range_succ', Finset.sum_range_succ']
      have hhead : (ρ - 1) + 1 - 1 - 0 = ρ - 1 := by omega
      rw [hhead, hzero, Matrix.zero_mulVec, Matrix.zero_mulVec]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [htail (k + 1) (Nat.succ_le_succ (Nat.zero_le k))]
  · rintro ⟨hρ, hzero, hne⟩
    refine ⟨hρ, fun q hq x u₁ u₂ ↦ ?_, ?_⟩
    · rw [hexp, hexp]
      have hz : ∀ u : ℕ → m → ℝ,
          (∑ i ∈ Finset.range q, (C * A ^ (q - 1 - i) * B) *ᵥ u i) = 0 := fun u ↦
        Finset.sum_eq_zero fun i hi ↦ by
          have hiq : i < q := Finset.mem_range.mp hi
          rw [hzero (q - 1 - i) (by omega), Matrix.zero_mulVec]
      rw [hz u₁, hz u₂]
    · have hexists : ∃ (i : p) (j : m), (C * A ^ (ρ - 1) * B) i j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (Matrix.ext fun i j ↦ hall i j)
      rcases hexists with ⟨i, j, hij⟩
      refine ⟨0, fun t ↦ if t = 0 then Pi.single j 1 else 0, fun _ ↦ 0,
        fun t ht ↦ by simp [show t ≠ 0 by omega], fun heq ↦ hij ?_⟩
      rw [hexp, hexp] at heq
      simp only [Matrix.mulVec_zero, zero_add, Finset.sum_const_zero] at heq
      have hlen : ρ = (ρ - 1) + 1 := (Nat.sub_add_cancel hρ).symm
      rw [hlen, Finset.sum_range_succ'] at heq
      have htail0 :
          (∑ k ∈ Finset.range (ρ - 1),
              (C * A ^ (ρ - 1 + 1 - 1 - (k + 1)) * B) *ᵥ
                (if k + 1 = 0 then (Pi.single j (1 : ℝ) : m → ℝ) else 0)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp
      rw [htail0, zero_add] at heq
      have h0 : ρ - 1 + 1 - 1 - 0 = ρ - 1 := by omega
      rw [h0] at heq
      simp only [↓reduceIte] at heq
      have hi := congrFun heq i
      simpa [Matrix.mulVec_single] using hi

/-- **Subsampled output expansion (`\label{eq:chi_dynamics}`)**: at subsampled index
$j = \ell_{\mathrm{h}} k$, the output $y_{j + m} = C x_{\ell_{\mathrm{h}}(k + m)}$ expands as
$C A^{m \ell_{\mathrm{h}}} x_{\ell_{\mathrm{h}} k} +
\sum_{i = 0}^{m \ell_{\mathrm{h}} - 1}
C A^{m \ell_{\mathrm{h}} - 1 - i} B u_{\ell_{\mathrm{h}} k + i}$. -/
theorem subsampled_output_expansion [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (l_h k m_step : ℕ) :
    C *ᵥ Matrix.controlTrajectory A B x₀ u (l_h * (k + m_step)) =
      (C * A ^ (m_step * l_h)) *ᵥ Matrix.controlTrajectory A B x₀ u (l_h * k) +
        ∑ i ∈ Finset.range (m_step * l_h),
          (C * A ^ (m_step * l_h - 1 - i) * B) *ᵥ u (l_h * k + i) := by
  have hidx : l_h * (k + m_step) = l_h * k + m_step * l_h := by ring
  rw [hidx, Matrix.controlTrajectory_add_time, Matrix.controlTrajectory_eq_pow_add_sum,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Isolating the $i = 0$ term in `subsampled_output_expansion` shows that the coefficient
multiplying $v_j = u_{\ell_{\mathrm{h}} k}$ in $y_{j + m}$ is the Markov parameter
$C A^{m \ell_{\mathrm{h}} - 1} B$. -/
theorem subsampled_output_expansion_split [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) {l_h m_step : ℕ}
    (hl : 1 ≤ l_h) (hm : 1 ≤ m_step) (k : ℕ) :
    C *ᵥ Matrix.controlTrajectory A B x₀ u (l_h * (k + m_step)) =
      (C * A ^ (m_step * l_h)) *ᵥ Matrix.controlTrajectory A B x₀ u (l_h * k) +
        (C * A ^ (m_step * l_h - 1) * B) *ᵥ u (l_h * k) +
          ∑ i ∈ Finset.range (m_step * l_h - 1),
            (C * A ^ (m_step * l_h - 2 - i) * B) *ᵥ u (l_h * k + (i + 1)) := by
  have hpos : 0 < m_step * l_h := Nat.mul_pos hm hl
  have hlen : m_step * l_h = (m_step * l_h - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  conv_lhs =>
    rw [subsampled_output_expansion]
    arg 2
    rw [hlen, Finset.sum_range_succ']
  rw [add_assoc]
  congr 1
  have h0 : m_step * l_h - 1 + 1 - 1 - 0 = m_step * l_h - 1 := by omega
  rw [h0, add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : m_step * l_h - 1 + 1 - 1 - (i + 1) = m_step * l_h - 2 - i := by omega
  rw [hsub]

/-- Ceiling division identity $\lceil \rho / \ell_{\mathrm{h}} \rceil =
(\rho + \ell_{\mathrm{h}} - 1) / \ell_{\mathrm{h}}$ for $\ell_{\mathrm{h}} > 0$. -/
theorem natCeil_div_eq (ρ : ℕ) {l_h : ℕ} (hl : 0 < l_h) :
    ⌈(ρ : ℝ) / (l_h : ℝ)⌉₊ = (ρ + l_h - 1) / l_h := by
  have hlR : (0 : ℝ) < (l_h : ℝ) := Nat.cast_pos.mpr hl
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hlR]
    have h1 : ρ + l_h - 1 ≤ l_h * ((ρ + l_h - 1) / l_h) + (l_h - 1) :=
      (Nat.div_le_iff_le_mul_add_pred hl).mp le_rfl
    have h2 : l_h * ((ρ + l_h - 1) / l_h) = ((ρ + l_h - 1) / l_h) * l_h := Nat.mul_comm _ _
    exact_mod_cast show ρ ≤ ((ρ + l_h - 1) / l_h) * l_h by omega
  · rw [Nat.div_le_iff_le_mul_add_pred hl]
    have hceil : (ρ : ℝ) ≤ (l_h : ℝ) * (⌈(ρ : ℝ) / (l_h : ℝ)⌉₊ : ℝ) := by
      have h := (div_le_iff₀ hlR).mp (Nat.le_ceil ((ρ : ℝ) / (l_h : ℝ)))
      linarith [mul_comm (⌈(ρ : ℝ) / (l_h : ℝ)⌉₊ : ℝ) (l_h : ℝ)]
    have hnat : ρ ≤ l_h * ⌈(ρ : ℝ) / (l_h : ℝ)⌉₊ := by exact_mod_cast hceil
    omega

/-- **Vanishing of subsampled Markov parameters below
$r = \lceil \rho / \ell_{\mathrm{h}} \rceil$**: if $(A, B, C)$ has relative degree $\rho$,
$\ell_{\mathrm{h}} > 0$, and $1 \le m < (\rho + \ell_{\mathrm{h}} - 1) / \ell_{\mathrm{h}}$, then
$C A^{m \ell_{\mathrm{h}} - 1} B = 0$. -/
theorem subsampled_markov_eq_zero_of_lt_ceil {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {ρ l_h m_step : ℕ}
    (hrel : HasLtiRelativeDegree A B C ρ) (hl : 0 < l_h)
    (hm₁ : 1 ≤ m_step) (hm₂ : m_step < (ρ + l_h - 1) / l_h) :
    C * A ^ (m_step * l_h - 1) * B = 0 := by
  have hlt : m_step * l_h - 1 < ρ - 1 := by
    have h1 : m_step + 1 ≤ (ρ + l_h - 1) / l_h := hm₂
    have h2 : (m_step + 1) * l_h ≤ ((ρ + l_h - 1) / l_h) * l_h :=
      Nat.mul_le_mul_right l_h h1
    have h3 : ((ρ + l_h - 1) / l_h) * l_h ≤ ρ + l_h - 1 :=
      Nat.div_mul_le_self (ρ + l_h - 1) l_h
    have h4 : 1 ≤ m_step * l_h := Nat.mul_pos hm₁ hl
    have h0 : 0 < ρ := hrel.1
    have h5 : (m_step + 1) * l_h = m_step * l_h + l_h := by simp [Nat.add_mul]
    omega
  exact hrel.2.1 (m_step * l_h - 1) hlt

/-- For $\rho > 0$ and $\ell_{\mathrm{h}} > 0$,
$r = (\rho + \ell_{\mathrm{h}} - 1) / \ell_{\mathrm{h}}$ satisfies $r \ge 1$ and
$\rho - 1 \le r \ell_{\mathrm{h}} - 1$. -/
theorem ceil_div_pos_and_le {ρ l_h : ℕ} (hρ : 0 < ρ) (hl : 0 < l_h) :
    1 ≤ (ρ + l_h - 1) / l_h ∧ ρ - 1 ≤ ((ρ + l_h - 1) / l_h) * l_h - 1 := by
  have hpos : 1 ≤ (ρ + l_h - 1) / l_h := (Nat.le_div_iff_mul_le hl).mpr (by omega)
  have hmul : ρ ≤ ((ρ + l_h - 1) / l_h) * l_h := by
    have h1 : ρ + l_h - 1 ≤ l_h * ((ρ + l_h - 1) / l_h) + (l_h - 1) :=
      (Nat.div_le_iff_le_mul_add_pred hl).mp le_rfl
    have h2 : l_h * ((ρ + l_h - 1) / l_h) = ((ρ + l_h - 1) / l_h) * l_h := Nat.mul_comm _ _
    omega
  exact ⟨hpos, by omega⟩

/-- **Repaired Proposition IV.1**: if $(A, B, C)$ has relative degree $\rho > 0$,
$\ell_{\mathrm{h}} > 0$, and $C A^{r \ell_{\mathrm{h}} - 1} B \ne 0$ at
$r = (\rho + \ell_{\mathrm{h}} - 1) / \ell_{\mathrm{h}} = \lceil \rho / \ell_{\mathrm{h}} \rceil$,
then $r$ is the least positive integer $m$ for which $C A^{m \ell_{\mathrm{h}} - 1} B \ne 0$. -/
theorem subsampled_relative_degree_ceil {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {ρ l_h : ℕ}
    (hrel : HasLtiRelativeDegree A B C ρ) (hl : 0 < l_h)
    (hne : C * A ^ (((ρ + l_h - 1) / l_h) * l_h - 1) * B ≠ 0) :
    IsLeast {m_step : ℕ | 1 ≤ m_step ∧ C * A ^ (m_step * l_h - 1) * B ≠ 0}
      ((ρ + l_h - 1) / l_h) := by
  refine ⟨⟨(ceil_div_pos_and_le hrel.1 hl).1, hne⟩, fun m_step hm ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact hm.2 (subsampled_markov_eq_zero_of_lt_ceil hrel hl hm.1 hlt)

/-- Specialization of `subsampled_relative_degree_ceil` when all higher-order Markov parameters
$C A^q B$ ($q \ge \rho - 1$) are nonzero. -/
theorem subsampled_relative_degree_ceil_of_nonvanishing {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {ρ l_h : ℕ}
    (hrel : HasLtiRelativeDegree A B C ρ) (hl : 0 < l_h)
    (hnonvan : ∀ q ≥ ρ - 1, C * A ^ q * B ≠ 0) :
    IsLeast {m_step : ℕ | 1 ≤ m_step ∧ C * A ^ (m_step * l_h - 1) * B ≠ 0}
      ((ρ + l_h - 1) / l_h) :=
  subsampled_relative_degree_ceil hrel hl
    (hnonvan _ (ceil_div_pos_and_le hrel.1 hl).2)

/-- **Unit subsampled relative degree when $\rho = \ell_{\mathrm{h}}$**: if $(A, B, C)$ has
relative degree $\rho$ and $\rho = \ell_{\mathrm{h}}$, then
$(\rho + \ell_{\mathrm{h}} - 1) / \ell_{\mathrm{h}} = 1$ and
$C A^{\ell_{\mathrm{h}} - 1} B \ne 0$. -/
theorem subsampled_relative_degree_eq_one_of_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {ρ l_h : ℕ}
    (hrel : HasLtiRelativeDegree A B C ρ) (heq : ρ = l_h) :
    (ρ + l_h - 1) / l_h = 1 ∧ C * A ^ (1 * l_h - 1) * B ≠ 0 := by
  subst heq
  have hpos : 0 < ρ := hrel.1
  have hdiv : (ρ + ρ - 1) / ρ = 1 := by
    apply le_antisymm
    · rw [Nat.div_le_iff_le_mul_add_pred hpos]
      omega
    · exact (Nat.le_div_iff_mul_le hpos).mpr (by omega)
  simpa [hdiv] using hrel.2.2

/-- **Unit subsampled relative degree when $\rho \le \ell_{\mathrm{h}}$**: if $(A, B, C)$ has
relative degree $\rho$, $\rho \le \ell_{\mathrm{h}}$, and $C A^{\ell_{\mathrm{h}} - 1} B \ne 0$,
then $(\rho + \ell_{\mathrm{h}} - 1) / \ell_{\mathrm{h}} = 1$. -/
theorem subsampled_relative_degree_eq_one_of_le {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {ρ l_h : ℕ}
    (hrel : HasLtiRelativeDegree A B C ρ) (hle : ρ ≤ l_h)
    (hne : C * A ^ (l_h - 1) * B ≠ 0) :
    (ρ + l_h - 1) / l_h = 1 ∧ C * A ^ (1 * l_h - 1) * B ≠ 0 := by
  have hρ : 0 < ρ := hrel.1
  have hl : 0 < l_h := lt_of_lt_of_le hρ hle
  have hdiv : (ρ + l_h - 1) / l_h = 1 := by
    apply le_antisymm
    · rw [Nat.div_le_iff_le_mul_add_pred hl]
      omega
    · exact (Nat.le_div_iff_mul_le hl).mpr (by omega)
  simpa [hdiv] using hne

/-- Expansion of the output-prediction product $C B_{\ell_{\mathrm{h}}}$ as the sum of Markov
parameters $\sum_{i = 0}^{\ell_{\mathrm{h}} - 1} C A^i B$. -/
theorem mul_predInputMatrix_eq_sum (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (l_h : ℕ) :
    C * predInputMatrix A B l_h = ∑ i ∈ Finset.range l_h, C * A ^ i * B := by
  rw [predInputMatrix_def, ← Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul]

/-- When $(A, B, C)$ has relative degree $\rho$ and $\rho = \ell_{\mathrm{h}}$, the horizon input
coupling matrix simplifies to $C B_{\ell_{\mathrm{h}}} = C A^{\ell_{\mathrm{h}} - 1} B$. -/
theorem mul_predInputMatrix_eq_markov_of_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {ρ l_h : ℕ}
    (hrel : HasLtiRelativeDegree A B C ρ) (heq : ρ = l_h) :
    C * predInputMatrix A B l_h = C * A ^ (l_h - 1) * B := by
  subst heq
  have hpos : 0 < ρ := hrel.1
  have hlen : ρ = (ρ - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  conv_lhs => rw [mul_predInputMatrix_eq_sum, hlen, Finset.sum_range_succ]
  have hzero : (∑ i ∈ Finset.range (ρ - 1), C * A ^ i * B) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hrel.2.1 i (Finset.mem_range.mp hi)
  rw [hzero, zero_add]

/-- **Relative-degree-one reduction for the constant-input horizon system**: when $(A, B, C)$ has
relative degree $\rho$ and $\rho = \ell_{\mathrm{h}}$, the constant-input horizon triple
$(A_{\ell_{\mathrm{h}}}, B_{\ell_{\mathrm{h}}}, C)$ unconditionally has relative degree $1$. -/
theorem hasLtiRelativeDegree_pred_one_of_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {ρ l_h : ℕ}
    (hrel : HasLtiRelativeDegree A B C ρ) (heq : ρ = l_h) :
    HasLtiRelativeDegree (predStateMatrix A l_h) (predInputMatrix A B l_h) C 1 := by
  refine ⟨Nat.zero_lt_one, fun q hq ↦ by omega, ?_⟩
  simp only [Nat.sub_self, pow_zero, Matrix.mul_one, mul_predInputMatrix_eq_markov_of_eq hrel heq]
  subst heq
  exact hrel.2.2

/-- Expansion of the $q$-th Markov parameter of the constant-input horizon system (16)
$(A_{\ell_{\mathrm{h}}}, B_{\ell_{\mathrm{h}}}, C)$:
$C A_{\ell_{\mathrm{h}}}^q B_{\ell_{\mathrm{h}}} =
\sum_{i = 0}^{\ell_{\mathrm{h}} - 1} C A^{q \ell_{\mathrm{h}} + i} B$. -/
theorem pred_markov_eq_sum (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (l_h q : ℕ) :
    C * predStateMatrix A l_h ^ q * predInputMatrix A B l_h =
      ∑ i ∈ Finset.range l_h, C * A ^ (q * l_h + i) * B := by
  rw [predStateMatrix_def, predInputMatrix_def, ← pow_mul, mul_comm l_h q,
    ← Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_assoc C, ← pow_add]

/-- **Vanishing of horizon-system (16) Markov parameters below $r = \lceil \rho / \ell_{\mathrm{h}}
\rceil$**: if $(A, B, C)$ has relative degree $\rho$, $\ell_{\mathrm{h}} > 0$, and
$q < (\rho + \ell_{\mathrm{h}} - 1) / \ell_{\mathrm{h}} - 1$, then
$C A_{\ell_{\mathrm{h}}}^q B_{\ell_{\mathrm{h}}} = 0$. -/
theorem pred_markov_eq_zero_of_lt_ceil {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {ρ l_h q : ℕ}
    (hrel : HasLtiRelativeDegree A B C ρ) (hl : 0 < l_h)
    (hq : q < (ρ + l_h - 1) / l_h - 1) :
    C * predStateMatrix A l_h ^ q * predInputMatrix A B l_h = 0 := by
  rw [pred_markov_eq_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hil : i < l_h := Finset.mem_range.mp hi
  have hq1 : q + 1 < (ρ + l_h - 1) / l_h := by omega
  have h1 : q + 2 ≤ (ρ + l_h - 1) / l_h := hq1
  have h2 : (q + 2) * l_h ≤ ((ρ + l_h - 1) / l_h) * l_h := Nat.mul_le_mul_right l_h h1
  have h3 : ((ρ + l_h - 1) / l_h) * l_h ≤ ρ + l_h - 1 := Nat.div_mul_le_self (ρ + l_h - 1) l_h
  have h4 : (q + 2) * l_h = q * l_h + l_h + l_h := by ring
  have h0 : 0 < ρ := hrel.1
  exact hrel.2.1 (q * l_h + i) (by omega)

/-- **Repaired Proposition IV.1 for the constant-input horizon system (16)**: if $(A, B, C)$ has
relative degree $\rho$, $\ell_{\mathrm{h}} > 0$, and the $r$-th horizon Markov parameter
$C A_{\ell_{\mathrm{h}}}^{r - 1} B_{\ell_{\mathrm{h}}}$ at
$r = (\rho + \ell_{\mathrm{h}} - 1) / \ell_{\mathrm{h}} = \lceil \rho / \ell_{\mathrm{h}} \rceil$
is nonzero (no cancellation among terms $C A^s B$ with $\rho - 1 \le s < r \ell_{\mathrm{h}}$),
then $(A_{\ell_{\mathrm{h}}}, B_{\ell_{\mathrm{h}}}, C)$ has exact relative degree $r$. -/
theorem hasLtiRelativeDegree_pred_ceil {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {ρ l_h : ℕ}
    (hrel : HasLtiRelativeDegree A B C ρ) (hl : 0 < l_h)
    (hne : C * predStateMatrix A l_h ^ ((ρ + l_h - 1) / l_h - 1) * predInputMatrix A B l_h ≠ 0) :
    HasLtiRelativeDegree (predStateMatrix A l_h) (predInputMatrix A B l_h) C
      ((ρ + l_h - 1) / l_h) :=
  ⟨(ceil_div_pos_and_le hrel.1 hl).1,
    fun _ hq ↦ pred_markov_eq_zero_of_lt_ceil hrel hl hq, hne⟩

/-- **Unconditional Proposition IV.1 when $\ell_{\mathrm{h}} \mid \rho$**: if $(A, B, C)$ has
relative degree $\rho$, $\ell_{\mathrm{h}} > 0$, and $\ell_{\mathrm{h}} \mid \rho$, then
$(A_{\ell_{\mathrm{h}}}, B_{\ell_{\mathrm{h}}}, C)$ unconditionally has relative degree
$\rho / \ell_{\mathrm{h}}$ with no additional non-cancellation assumption. -/
theorem hasLtiRelativeDegree_pred_of_dvd {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {ρ l_h : ℕ}
    (hrel : HasLtiRelativeDegree A B C ρ) (hl : 0 < l_h) (hdvd : l_h ∣ ρ) :
    HasLtiRelativeDegree (predStateMatrix A l_h) (predInputMatrix A B l_h) C (ρ / l_h) := by
  obtain ⟨r, rfl⟩ := hdvd
  have hr_pos : 0 < r := by
    by_contra hr0
    have : r = 0 := by omega
    subst this
    exact Nat.lt_irrefl 0 (by simpa using hrel.1)
  have hdiv : (l_h * r) / l_h = r := Nat.mul_div_cancel_left r hl
  have hceil : (l_h * r + l_h - 1) / l_h = r := by
    apply le_antisymm
    · rw [Nat.div_le_iff_le_mul_add_pred hl]
      omega
    · exact (Nat.le_div_iff_mul_le hl).mpr (by rw [mul_comm]; omega)
  rw [hdiv, ← hceil]
  refine hasLtiRelativeDegree_pred_ceil hrel hl ?_
  rw [hceil, pred_markov_eq_sum]
  have hsplit : (∑ i ∈ Finset.range l_h, C * A ^ ((r - 1) * l_h + i) * B) =
      (∑ i ∈ Finset.range (l_h - 1), C * A ^ ((r - 1) * l_h + i) * B) +
        C * A ^ ((r - 1) * l_h + (l_h - 1)) * B := by
    rw [← Finset.sum_range_succ, Nat.sub_add_cancel hl]
  rw [hsplit]
  have hzero : (∑ i ∈ Finset.range (l_h - 1), C * A ^ ((r - 1) * l_h + i) * B) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ hrel.2.1 ((r - 1) * l_h + i) ?_
    have hil : i < l_h - 1 := Finset.mem_range.mp hi
    have hmul : (r - 1) * l_h + l_h = l_h * r := by
      have hr1 : (r - 1) + 1 = r := Nat.sub_add_cancel hr_pos
      calc
        (r - 1) * l_h + l_h = ((r - 1) + 1) * l_h := by ring
        _ = r * l_h := by rw [hr1]
        _ = l_h * r := mul_comm r l_h
    omega
  rw [hzero, zero_add]
  have hexp : (r - 1) * l_h + (l_h - 1) = l_h * r - 1 := by
    have hr1 : (r - 1) + 1 = r := Nat.sub_add_cancel hr_pos
    have hmul : (r - 1) * l_h + l_h = l_h * r := by
      calc
        (r - 1) * l_h + l_h = ((r - 1) + 1) * l_h := by ring
        _ = r * l_h := by rw [hr1]
        _ = l_h * r := mul_comm r l_h
    omega
  rw [hexp]
  exact hrel.2.2

/-- **Counterexample to the unedited Proposition IV.1 ratio
$\lceil \ell_{\mathrm{h}} / \rho \rceil$**: for the discrete-time double integrator
$A = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$, $B = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$,
$C = [1 \; 0]$ (which has relative degree $\rho = 2$) and horizon $\ell_{\mathrm{h}} = 4$, the
paper's statement formula gives $\lceil \ell_{\mathrm{h}} / \rho \rceil = \lceil 4 / 2 \rceil = 2$,
whereas BOTH the proof's subsampled Markov parameter and the constant-input horizon system (16)
$(A_4, B_4, C)$ have relative degree $\lceil \rho / \ell_{\mathrm{h}} \rceil = \lceil 2 / 4 \rceil
= 1$ (with $C A^3 B = 3 \ne 0$ and $C B_4 = 6 \ne 0$). -/
theorem subsampled_relative_degree_ceil_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    HasLtiRelativeDegree A B C 2 ∧
      ⌈(4 : ℝ) / (2 : ℝ)⌉₊ = 2 ∧
      ⌈(2 : ℝ) / (4 : ℝ)⌉₊ = 1 ∧
      ((C * A ^ (1 * 4 - 1) * B : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 3) ∧
      IsLeast {m_step : ℕ | 1 ≤ m_step ∧ C * A ^ (m_step * 4 - 1) * B ≠ 0} 1 ∧
      HasLtiRelativeDegree (predStateMatrix A 4) (predInputMatrix A B 4) C 1 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  set B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  set C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  have hCB : C * B = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [B, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hCAB : ((C * A * B : Matrix (Fin 1) (Fin 1) ℝ) 0 0) = 1 := by
    simp [A, B, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hrel : HasLtiRelativeDegree A B C 2 := by
    refine ⟨by norm_num, fun q hq ↦ ?_, ?_⟩
    · obtain rfl : q = 0 := by omega
      simpa using hCB
    · intro h0
      have h00 : ((C * A ^ (2 - 1) * B : Matrix (Fin 1) (Fin 1) ℝ) 0 0) = 0 :=
        congrFun (congrFun h0 0) 0
      change ((C * A ^ 1 * B : Matrix (Fin 1) (Fin 1) ℝ) 0 0) = 0 at h00
      rw [pow_one, hCAB] at h00
      norm_num at h00
  have hA2 : A ^ 2 = Matrix.of ![![1, 2], ![0, 1]] := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hA3 : A ^ 3 = Matrix.of ![![1, 3], ![0, 1]] := by
    rw [pow_succ, hA2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hCA2B : ((C * A ^ 2 * B : Matrix (Fin 1) (Fin 1) ℝ) 0 0) = 2 := by
    rw [hA2]
    simp [B, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hCA3B : ((C * A ^ (1 * 4 - 1) * B : Matrix (Fin 1) (Fin 1) ℝ) 0 0) = 3 := by
    change ((C * A ^ 3 * B : Matrix (Fin 1) (Fin 1) ℝ) 0 0) = 3
    rw [hA3]
    simp [B, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hCA3B_ne : C * A ^ (1 * 4 - 1) * B ≠ 0 := by
    intro h0
    have h00 : ((C * A ^ (1 * 4 - 1) * B : Matrix (Fin 1) (Fin 1) ℝ) 0 0) = 0 :=
      congrFun (congrFun h0 0) 0
    rw [hCA3B] at h00
    norm_num at h00
  have hCB4_ne : C * predStateMatrix A 4 ^ 0 * predInputMatrix A B 4 ≠ 0 := by
    intro h0
    have h00 : ((C * predStateMatrix A 4 ^ 0 * predInputMatrix A B 4 :
        Matrix (Fin 1) (Fin 1) ℝ) 0 0) = 0 := congrFun (congrFun h0 0) 0
    rw [pred_markov_eq_sum] at h00
    simp only [zero_mul, zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Matrix.add_apply, pow_zero, Matrix.mul_one, pow_one, hCB, hCAB, hCA2B]
      at h00
    have h3 : ((C * A ^ 3 * B : Matrix (Fin 1) (Fin 1) ℝ) 0 0) = 3 := hCA3B
    linarith
  have hceil42 : ⌈(4 : ℝ) / (2 : ℝ)⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have hceil24 : ⌈(2 : ℝ) / (4 : ℝ)⌉₊ = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  refine ⟨hrel, hceil42, hceil24, hCA3B, ?_, ?_⟩
  · simpa using subsampled_relative_degree_ceil hrel (l_h := 4) (by norm_num) hCA3B_ne
  · simpa using hasLtiRelativeDegree_pred_ceil hrel (l_h := 4) (by norm_num) hCB4_ne

/-- **Sharpness of non-cancellation in Proposition IV.1 when $\ell_{\mathrm{h}} \nmid \rho$**:
for $A = \begin{bmatrix} 0 & 1 \\ 1 & -1 \end{bmatrix}$,
$B = \begin{bmatrix} 1 \\ -1 \end{bmatrix}$,
$C = [1 \; 0]$ (relative degree $\rho = 1$) and horizon $\ell_{\mathrm{h}} = 2$, we have
$\lceil \rho / \ell_{\mathrm{h}} \rceil = 1$, yet $C B_2 = C B + C A B = 1 + (-1) = 0$ while
$C A_2 B_2 = C A^2 B + C A^3 B = 2 + (-3) = -1 \ne 0$, so the constant-input horizon system (16)
$(A_2, B_2, C)$ has exact relative degree $2 > \lceil \rho / \ell_{\mathrm{h}} \rceil$. -/
theorem pred_relative_degree_cancellation_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, -1]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    HasLtiRelativeDegree A B C 1 ∧
      ⌈(1 : ℝ) / (2 : ℝ)⌉₊ = 1 ∧
      C * predInputMatrix A B 2 = 0 ∧
      HasLtiRelativeDegree (predStateMatrix A 2) (predInputMatrix A B 2) C 2 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, -1]]
  set B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
  set C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  have hCB : ((C * B : Matrix (Fin 1) (Fin 1) ℝ) 0 0) = 1 := by
    simp [B, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hrel1 : HasLtiRelativeDegree A B C 1 := by
    refine ⟨Nat.zero_lt_one, fun q hq ↦ by omega, fun h0 ↦ ?_⟩
    have h00 : ((C * A ^ 0 * B : Matrix (Fin 1) (Fin 1) ℝ) 0 0) = 0 := congrFun (congrFun h0 0) 0
    simp only [pow_zero, Matrix.mul_one, hCB] at h00
    norm_num at h00
  have hceil12 : ⌈(1 : ℝ) / (2 : ℝ)⌉₊ = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have hA2 : A ^ 2 = Matrix.of ![![1, -1], ![-1, 2]] := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hA3 : A ^ 3 = Matrix.of ![![-1, 2], ![2, -3]] := by
    rw [pow_succ, hA2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have hCB2 : C * predInputMatrix A B 2 = 0 := by
    rw [mul_predInputMatrix_eq_sum]
    ext i j
    fin_cases i; fin_cases j
    simp [Finset.sum_range_succ, A, B, C]
  have hCA2B2 : ((C * predStateMatrix A 2 * predInputMatrix A B 2 :
      Matrix (Fin 1) (Fin 1) ℝ) 0 0) = -1 := by
    have hsum := pred_markov_eq_sum A B C 2 1
    rw [pow_one] at hsum
    rw [hsum]
    simp only [one_mul, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Matrix.add_apply, hA2, hA3]
    simp [B, C, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  refine ⟨hrel1, hceil12, hCB2, by norm_num, fun q hq ↦ ?_, fun h0 ↦ ?_⟩
  · obtain rfl : q = 0 := by omega
    simpa [pow_zero, Matrix.mul_one] using hCB2
  · have h00 : ((C * predStateMatrix A 2 ^ 1 * predInputMatrix A B 2 :
        Matrix (Fin 1) (Fin 1) ℝ) 0 0) = 0 := congrFun (congrFun h0 0) 0
    rw [pow_one, hCA2B2] at h00
    norm_num at h00

end SubsampledRelativeDegree

/-! ### 4. Polytopic PCBF safety filter -/

section PolytopicPCBF

variable {n m p : Type*} [Fintype n]

/-- Polytopic control barrier function $h(\chi) = A_{\mathrm{cbf}} \chi + b_{\mathrm{cbf}}$
(`\label{eq:poly_CBF}`). -/
def polytopicBarrier (A_cbf : Matrix p n ℝ) (b_cbf : p → ℝ) (x : n → ℝ) : p → ℝ :=
  A_cbf *ᵥ x + b_cbf

/-- Definitional identity for `polytopicBarrier`. -/
theorem polytopicBarrier_def (A_cbf : Matrix p n ℝ) (b_cbf : p → ℝ) :
    polytopicBarrier A_cbf b_cbf = fun x : n → ℝ ↦ A_cbf *ᵥ x + b_cbf := by rfl

@[simp, grind =]
lemma polytopicBarrier_apply (A_cbf : Matrix p n ℝ) (b_cbf : p → ℝ) (x : n → ℝ) (i : p) :
    polytopicBarrier A_cbf b_cbf x i = (A_cbf *ᵥ x) i + b_cbf i := by rfl

/-- Polytopic PCBF safety-filter input matrix
$\mathcal{A}_{\mathrm{s}} = A_{\mathrm{cbf}} B_{\ell_{\mathrm{h}}}$ (`\label{eq:mpcbf_3}`). -/
def pcbfFilterMatrix [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (A_cbf : Matrix p n ℝ) (l_h : ℕ) : Matrix p m ℝ :=
  A_cbf * predInputMatrix A B l_h

/-- Definitional identity for `pcbfFilterMatrix`. -/
theorem pcbfFilterMatrix_def [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (A_cbf : Matrix p n ℝ) (l_h : ℕ) :
    pcbfFilterMatrix A B A_cbf l_h = A_cbf * predInputMatrix A B l_h := by rfl

@[simp, grind =]
lemma pcbfFilterMatrix_apply [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (A_cbf : Matrix p n ℝ) (l_h : ℕ) (i : p) (j : m) :
    pcbfFilterMatrix A B A_cbf l_h i j = (A_cbf * predInputMatrix A B l_h) i j := by rfl

/-- Polytopic PCBF safety-filter right-hand side
$\mathcal{B}_{\mathrm{s}}(\chi) = A_{\mathrm{cbf}} (\gamma I_n - A_{\ell_{\mathrm{h}}}) \chi -
(1 - \gamma) b_{\mathrm{cbf}}$ (`\label{eq:mpcbf_3}`). -/
def pcbfFilterRHS [DecidableEq n] (A : Matrix n n ℝ) (A_cbf : Matrix p n ℝ) (b_cbf : p → ℝ)
    (l_h : ℕ) (γ : ℝ) (χ : n → ℝ) : p → ℝ :=
  (A_cbf * (γ • (1 : Matrix n n ℝ) - predStateMatrix A l_h)) *ᵥ χ - (1 - γ) • b_cbf

/-- Definitional identity for `pcbfFilterRHS`. -/
theorem pcbfFilterRHS_def [DecidableEq n] (A : Matrix n n ℝ) (A_cbf : Matrix p n ℝ) (b_cbf : p → ℝ)
    (l_h : ℕ) (γ : ℝ) :
    pcbfFilterRHS A A_cbf b_cbf l_h γ = fun χ : n → ℝ ↦
      (A_cbf * (γ • (1 : Matrix n n ℝ) - predStateMatrix A l_h)) *ᵥ χ - (1 - γ) • b_cbf := by
  rfl

@[simp, grind =]
lemma pcbfFilterRHS_apply [DecidableEq n] (A : Matrix n n ℝ) (A_cbf : Matrix p n ℝ) (b_cbf : p → ℝ)
    (l_h : ℕ) (γ : ℝ) (χ : n → ℝ) (i : p) :
    pcbfFilterRHS A A_cbf b_cbf l_h γ χ i =
      ((A_cbf * (γ • (1 : Matrix n n ℝ) - predStateMatrix A l_h)) *ᵥ χ) i -
        (1 - γ) * b_cbf i := by rfl

/-- **Equivalence of the polytopic PCBF filter inequality
(`\label{eq:mpcbf_1}`–`\label{eq:mpcbf_3}`)**:
$\mathcal{B}_{\mathrm{s}}(\chi) \le \mathcal{A}_{\mathrm{s}} v$ holds componentwise if and only if
$h(A_{\ell_{\mathrm{h}}} \chi + B_{\ell_{\mathrm{h}}} v) \ge \gamma h(\chi)$. -/
theorem pcbf_filter_iff_barrier_decay [DecidableEq n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (A_cbf : Matrix p n ℝ) (b_cbf : p → ℝ) (l_h : ℕ) (γ : ℝ) (χ : n → ℝ)
    (v : m → ℝ) :
    pcbfFilterRHS A A_cbf b_cbf l_h γ χ ≤ pcbfFilterMatrix A B A_cbf l_h *ᵥ v ↔
      γ • polytopicBarrier A_cbf b_cbf χ ≤
        polytopicBarrier A_cbf b_cbf
          (predStateMatrix A l_h *ᵥ χ + predInputMatrix A B l_h *ᵥ v) := by
  have hmat : A_cbf * (γ • (1 : Matrix n n ℝ) - predStateMatrix A l_h) =
      γ • A_cbf - A_cbf * predStateMatrix A l_h := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  refine forall_congr' fun i ↦ ?_
  have hlhs : pcbfFilterRHS A A_cbf b_cbf l_h γ χ i =
      γ * (A_cbf *ᵥ χ) i - ((A_cbf * predStateMatrix A l_h) *ᵥ χ) i - (1 - γ) * b_cbf i := by
    simp only [pcbfFilterRHS_apply, hmat, sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
  have hrhs : polytopicBarrier A_cbf b_cbf
      (predStateMatrix A l_h *ᵥ χ + predInputMatrix A B l_h *ᵥ v) i =
      ((A_cbf * predStateMatrix A l_h) *ᵥ χ) i +
        ((A_cbf * predInputMatrix A B l_h) *ᵥ v) i + b_cbf i := by
    simp only [polytopicBarrier_apply, mulVec_add, mulVec_mulVec, Pi.add_apply]
  rw [hlhs, hrhs, pcbfFilterMatrix_def]
  simp only [Pi.smul_apply, polytopicBarrier_apply, smul_eq_mul]
  constructor <;> intro h <;> linarith

/-- **Closed-loop forward invariance under the polytopic PCBF safety filter**: if
$\chi_0 \in \mathcal{C}_s$, $\gamma \in (0, 1)$, and
$\mathcal{B}_{\mathrm{s}}(\chi_j) \le \mathcal{A}_{\mathrm{s}} v_j$ holds at every step $j \ge 0$
along $\chi_{j+1} = A_{\ell_{\mathrm{h}}} \chi_j + B_{\ell_{\mathrm{h}}} v_j$, then
$\chi_j \in \mathcal{C}_s$ for all $j \in \mathbb{N}$. -/
theorem pcbf_closedLoop_mem_cbfSafeSet [DecidableEq n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (A_cbf : Matrix p n ℝ) (b_cbf : p → ℝ) (l_h : ℕ) {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) {χ₀ : n → ℝ} (v : ℕ → m → ℝ)
    (hx₀ : χ₀ ∈ cbfSafeSet (polytopicBarrier A_cbf b_cbf))
    (hfilter : ∀ j : ℕ,
      pcbfFilterRHS A A_cbf b_cbf l_h γ
          (Matrix.controlTrajectory (predStateMatrix A l_h) (predInputMatrix A B l_h) χ₀ v j) ≤
        pcbfFilterMatrix A B A_cbf l_h *ᵥ v j)
    (j : ℕ) :
    Matrix.controlTrajectory (predStateMatrix A l_h) (predInputMatrix A B l_h) χ₀ v j ∈
      cbfSafeSet (polytopicBarrier A_cbf b_cbf) := by
  have hx₀' : 0 ≤ polytopicBarrier A_cbf b_cbf
      (Matrix.controlTrajectory (predStateMatrix A l_h) (predInputMatrix A B l_h) χ₀ v 0) := by
    rw [Matrix.controlTrajectory_zero]
    exact fun i ↦ mem_cbfSafeSet_iff.mp hx₀ i
  have hstep : ∀ k : ℕ,
      γ • polytopicBarrier A_cbf b_cbf
        (Matrix.controlTrajectory (predStateMatrix A l_h) (predInputMatrix A B l_h) χ₀ v k) ≤
      polytopicBarrier A_cbf b_cbf
        (Matrix.controlTrajectory (predStateMatrix A l_h) (predInputMatrix A B l_h) χ₀ v
          (k + 1)) := by
    intro k
    rw [Matrix.controlTrajectory_succ]
    exact (pcbf_filter_iff_barrier_decay A B A_cbf b_cbf l_h γ _ (v k)).mp (hfilter k)
  exact mem_cbfSafeSet_iff.mpr (cbf_nonneg_of_geometric_step hγ hx₀' hstep j)

/-- **Strict positivity preservation under the polytopic PCBF safety filter (`main.tex` line 850)**:
if $h(\chi_0) > 0$ componentwise, $\gamma \in (0, 1)$, and
$\mathcal{B}_{\mathrm{s}}(\chi_j) \le \mathcal{A}_{\mathrm{s}} v_j$ for all $j \ge 0$, then
$h(\chi_j) > 0$ componentwise for all $j \in \mathbb{N}$. -/
theorem pcbf_closedLoop_pos [DecidableEq n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (A_cbf : Matrix p n ℝ) (b_cbf : p → ℝ) (l_h : ℕ) {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) {χ₀ : n → ℝ} (v : ℕ → m → ℝ)
    (hx₀ : ∀ i : p, 0 < polytopicBarrier A_cbf b_cbf χ₀ i)
    (hfilter : ∀ j : ℕ,
      pcbfFilterRHS A A_cbf b_cbf l_h γ
          (Matrix.controlTrajectory (predStateMatrix A l_h) (predInputMatrix A B l_h) χ₀ v j) ≤
        pcbfFilterMatrix A B A_cbf l_h *ᵥ v j)
    (j : ℕ) (i : p) :
    0 < polytopicBarrier A_cbf b_cbf
      (Matrix.controlTrajectory (predStateMatrix A l_h) (predInputMatrix A B l_h) χ₀ v j) i := by
  have hx₀' : 0 < polytopicBarrier A_cbf b_cbf
      (Matrix.controlTrajectory (predStateMatrix A l_h) (predInputMatrix A B l_h) χ₀ v 0) i := by
    rw [Matrix.controlTrajectory_zero]
    exact hx₀ i
  have hstep : ∀ k : ℕ,
      γ • polytopicBarrier A_cbf b_cbf
        (Matrix.controlTrajectory (predStateMatrix A l_h) (predInputMatrix A B l_h) χ₀ v k) ≤
      polytopicBarrier A_cbf b_cbf
        (Matrix.controlTrajectory (predStateMatrix A l_h) (predInputMatrix A B l_h) χ₀ v
          (k + 1)) := by
    intro k
    rw [Matrix.controlTrajectory_succ]
    exact (pcbf_filter_iff_barrier_decay A B A_cbf b_cbf l_h γ _ (v k)).mp (hfilter k)
  exact cbf_pos_of_geometric_step hγ hx₀' hstep j

/-- **Intended-domain non-vacuity of the polytopic PCBF safety filter**: on the 2D double
integrator with box barrier $x_1 \in [-4, 4]$, $x_2 \in [-1, 1]$, horizon $\ell_{\mathrm{h}} = 2$,
and $\gamma = 1/2$, the hypotheses of `pcbf_closedLoop_mem_cbfSafeSet` and `pcbf_closedLoop_pos`
are jointly inhabited by $\chi_0 = [1, 0]^\top$ and $v_j \equiv [0]^\top$. -/
theorem pcbf_closedLoop_nonvacuous :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let A_cbf : Matrix (Fin 4) (Fin 2) ℝ := boxPolytopeMatrix
    let b_cbf : Fin 4 → ℝ := ![4, 4, 1, 1]
    let χ₀ : Fin 2 → ℝ := ![1, 0]
    let v : ℕ → Fin 1 → ℝ := fun _ ↦ ![0]
    (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      (∀ i : Fin 4, 0 < polytopicBarrier A_cbf b_cbf χ₀ i) ∧
      ∀ j : ℕ,
        pcbfFilterRHS A A_cbf b_cbf 2 (1 / 2)
            (Matrix.controlTrajectory (predStateMatrix A 2) (predInputMatrix A B 2) χ₀ v j) ≤
          pcbfFilterMatrix A B A_cbf 2 *ᵥ v j := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  set B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  set A_cbf : Matrix (Fin 4) (Fin 2) ℝ := boxPolytopeMatrix
  set b_cbf : Fin 4 → ℝ := ![4, 4, 1, 1]
  set χ₀ : Fin 2 → ℝ := ![1, 0]
  set v : ℕ → Fin 1 → ℝ := fun _ ↦ ![0]
  have hA2 : predStateMatrix A 2 = Matrix.of ![![1, 2], ![0, 1]] := by
    rw [predStateMatrix_def, sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hfix : predStateMatrix A 2 *ᵥ χ₀ + predInputMatrix A B 2 *ᵥ ![0] = χ₀ := by
    rw [hA2]
    ext i
    fin_cases i <;> simp [χ₀, mulVec, dotProduct]
  have htraj : ∀ j : ℕ,
      Matrix.controlTrajectory (predStateMatrix A 2) (predInputMatrix A B 2) χ₀ v j = χ₀ := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Matrix.controlTrajectory_succ, ih]
      exact hfix
  have hpos : ∀ i : Fin 4, 0 < polytopicBarrier A_cbf b_cbf χ₀ i := by
    intro i
    fin_cases i <;> simp [polytopicBarrier_apply, A_cbf, b_cbf, χ₀]
    norm_num
  refine ⟨by norm_num, hpos, fun j ↦ ?_⟩
  rw [htraj j, pcbf_filter_iff_barrier_decay, hfix]
  intro i
  have hi := hpos i
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

end PolytopicPCBF

/-! ### 5. 1D constrained linear least-squares projection solver -/

section ScalarProjectionSolver

/-- Feasible set $\{\nu \in \mathbb{R} : \forall i, b_i \le a_i \nu\}$ of a system of scalar
linear inequalities. -/
def scalarLinearFeasibleSet {p : Type*} (a b : p → ℝ) : Set ℝ :=
  {ν : ℝ | ∀ i, b i ≤ a i * ν}

/-- Definitional identity for `scalarLinearFeasibleSet`. -/
theorem scalarLinearFeasibleSet_def {p : Type*} (a b : p → ℝ) :
    scalarLinearFeasibleSet a b = {ν : ℝ | ∀ i, b i ≤ a i * ν} := by rfl

@[simp, grind =]
lemma mem_scalarLinearFeasibleSet_iff {p : Type*} {a b : p → ℝ} {ν : ℝ} :
    ν ∈ scalarLinearFeasibleSet a b ↔ ∀ i, b i ≤ a i * ν := by exact Iff.rfl

/-- Interval representation of `scalarLinearFeasibleSet a b` for a finite system of inequalities
whose nonzero coefficients are partitioned into positive indices `I_pos` and negative indices
`I_neg`: $\nu \in \text{scalarLinearFeasibleSet}(a, b) \iff
\nu \in [\max_{i \in I_+} b_i / a_i, \min_{i \in I_-} b_i / a_i]$. -/
theorem mem_scalarLinearFeasibleSet_iff_Icc {p : Type*} (a b : p → ℝ)
    {I_pos I_neg : Finset p} (hpos_ne : I_pos.Nonempty) (hneg_ne : I_neg.Nonempty)
    (hpos : ∀ i ∈ I_pos, 0 < a i) (hneg : ∀ i ∈ I_neg, a i < 0)
    (hcover : ∀ i : p, i ∈ I_pos ∨ i ∈ I_neg) (ν : ℝ) :
    ν ∈ scalarLinearFeasibleSet a b ↔
      ν ∈ Icc (I_pos.sup' hpos_ne fun i ↦ b i / a i)
        (I_neg.inf' hneg_ne fun i ↦ b i / a i) := by
  rw [mem_scalarLinearFeasibleSet_iff, mem_Icc, Finset.sup'_le_iff, Finset.le_inf'_iff]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · exact (div_le_iff₀ (hpos i hi)).mpr (by simpa [mul_comm] using h i)
    · exact (le_div_iff_of_neg (hneg i hi)).mpr (by simpa [mul_comm] using h i)
  · rintro ⟨hlo, hhi⟩ i
    rcases hcover i with hi | hi
    · have h1 := (div_le_iff₀ (hpos i hi)).mp (hlo i hi)
      linarith [mul_comm (a i) ν]
    · have h1 := (le_div_iff_of_neg (hneg i hi)).mp (hhi i hi)
      linarith [mul_comm (a i) ν]

/-- Exact 1D Euclidean projection onto a closed interval $[L, U]$ (`L ≤ U`), clamping a requested
scalar control $u_{\mathrm{r}} \in \mathbb{R}$ via `Set.projIcc`. -/
noncomputable def scalarLinearProjector (L U : ℝ) (hLU : L ≤ U) (u_r : ℝ) : ℝ :=
  (Set.projIcc L U hLU u_r : ℝ)

/-- Definitional identity for `scalarLinearProjector`. -/
theorem scalarLinearProjector_def (L U : ℝ) (hLU : L ≤ U) (u_r : ℝ) :
    scalarLinearProjector L U hLU u_r = (Set.projIcc L U hLU u_r : ℝ) := by rfl

@[simp, grind =]
lemma scalarLinearProjector_apply (L U : ℝ) (hLU : L ≤ U) (u_r : ℝ) :
    scalarLinearProjector L U hLU u_r = max L (min U u_r) :=
  Set.coe_projIcc L U hLU u_r

/-- The output of `scalarLinearProjector L U hLU u_r` belongs to $[L, U]$. -/
theorem scalarLinearProjector_mem_Icc (L U : ℝ) (hLU : L ≤ U) (u_r : ℝ) :
    scalarLinearProjector L U hLU u_r ∈ Icc L U :=
  (Set.projIcc L U hLU u_r).property

/-- **Squared-error optimality of the 1D interval projector**:
`(scalarLinearProjector L U hLU u_r - u_r) ^ 2 ≤ (ν - u_r) ^ 2` for every $\nu \in [L, U]$. -/
theorem scalarLinearProjector_sq_le {L U : ℝ} (hLU : L ≤ U) (u_r : ℝ)
    {ν : ℝ} (hν : ν ∈ Icc L U) :
    (scalarLinearProjector L U hLU u_r - u_r) ^ 2 ≤ (ν - u_r) ^ 2 := by
  rw [scalarLinearProjector_apply]
  rcases lt_trichotomy u_r L with hlt | rfl | hgt
  · have hmin : min U u_r = u_r := min_eq_right (le_of_lt (lt_of_lt_of_le hlt hLU))
    have hmax : max L u_r = L := max_eq_left (le_of_lt hlt)
    rw [hmin, hmax]
    have h1 : 0 < L - u_r := sub_pos.mpr hlt
    have h2 : L - u_r ≤ ν - u_r := sub_le_sub_right hν.1 u_r
    nlinarith
  · have hmin : min U u_r = u_r := min_eq_right hLU
    have hmax : max u_r u_r = u_r := max_self u_r
    rw [hmin, hmax, sub_self, sq]
    simpa [zero_mul] using sq_nonneg (ν - u_r)
  · rcases le_total u_r U with hleU | hgtU
    · have hmin : min U u_r = u_r := min_eq_right hleU
      have hmax : max L u_r = u_r := max_eq_right (le_of_lt hgt)
      rw [hmin, hmax, sub_self, sq]
      simpa [zero_mul] using sq_nonneg (ν - u_r)
    · have hmin : min U u_r = U := min_eq_left hgtU
      have hmax : max L U = U := max_eq_right hLU
      rw [hmin, hmax]
      have h1 : ν - u_r ≤ U - u_r := sub_le_sub_right hν.2 u_r
      have h2 : U - u_r ≤ 0 := sub_nonpos.mpr hgtU
      nlinarith

/-- **Euclidean norm optimality of the 1D interval projector**:
`‖scalarLinearProjector L U hLU u_r - u_r‖ ≤ ‖ν - u_r‖` for every $\nu \in [L, U]$. -/
theorem scalarLinearProjector_dist_le {L U : ℝ} (hLU : L ≤ U) (u_r : ℝ)
    {ν : ℝ} (hν : ν ∈ Icc L U) :
    ‖scalarLinearProjector L U hLU u_r - u_r‖ ≤ ‖ν - u_r‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact sq_le_sq.mp (scalarLinearProjector_sq_le hLU u_r hν)

end ScalarProjectionSolver

end Papers.arxiv_2510_01059

end
