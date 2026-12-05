module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Eilyan Bitar,
   "Distributionally Robust Regret Optimal Control Under Moment-Based Ambiguity Sets",
   arXiv:2512.10906, https://arxiv.org/abs/2512.10906. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha and Eilyan Bitar,
"Distributionally Robust Regret Optimal Control Under Moment-Based Ambiguity Sets",
arXiv:2512.10906 (2026-04-20 revision), https://arxiv.org/abs/2512.10906. Original paper
copyright (c) 2026 Feras Al Taha and Eilyan Bitar, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2512_10906/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite-Horizon Linear Time-Varying Dynamics, Causal Policies, and Ex-Post Regret

This module formalizes the deterministic linear-quadratic optimal control foundation of Feras Al
Taha and Eilyan Bitar, *Distributionally Robust Regret Optimal Control Under Moment-Based Ambiguity
Sets* (`arXiv:2512.10906`, Section 2 up to Section 2.1):

1. **Finite-horizon linear time-varying (LTV) dynamics and trajectory operators**:
   step-by-step state rollout $x_{t+1} = A_t x_t + B_t u_t + w_t$ over horizon $T$, stacked
   Euclidean state, input, and disturbance trajectories (with $x_0$ as initial disturbance block
   $w_{-1}$), the LTV state-transition operator, causal block lower-triangular trajectory matrices
   $F$ and $G$, explicit block lower-bidiagonal inverse $G^{-1}$, single-subdiagonal block formula
   for $G^{-1} F$, and the stacked trajectory equation $x = F u + G w$.
2. **Strictly causal affine disturbance feedback and state-feedback equivalence**:
   the linear subspace $\mathcal{L}$ of strictly causal gain matrices, its block-sum rollout
   $u_t = v_t + \sum_{k=0}^t K_{t,k} w_{k-1}$ and zero terminal column, the admissible affine
   policy class $\mathcal{A}$, and the bidirectional equivalence between strictly causal affine
   disturbance feedback $\phi(w) = K w + v$ and causal affine state feedback $\psi(x) = L x + c$
   via $L = (I + K G^{-1} F)^{-1} K G^{-1}$ and $c = (I + K G^{-1} F)^{-1} v$.
3. **Quadratic cost, optimal noncausal controller, and regret completion of squares**:
   the quadratic trajectory cost $J(u, w) = x^\top Q x + u^\top R u$ for $Q \succeq 0$ and
   $R \succ 0$, positive definiteness of $D = R + F^\top Q F$, the unique linear optimal noncausal
   controller $u^o(w) = K^o w$ with $K^o = -D^{-1} F^\top Q G$, completion of squares
   $R(u, w) = (u - K^o w)^\top D (u - K^o w)$, global optimality and uniqueness, and affine/linear
   policy regret formulas via $C(K) = (K - K^o)^\top D (K - K^o)$.

## Main declarations

- **Trajectory index types, step rollout, and stacked operators**:
  - `StateTrajIdx`, `card_stateTrajIdx`, `InputTrajIdx`, `card_inputTrajIdx`.
  - `ltvStateSeq`, `stackState`, `stackInput`, `stackDisturbance`, `ltvTransition`.
  - `inputTrajMatrix`, `disturbanceTrajMatrix`, `disturbanceTrajInvMatrix`,
    `isUnit_disturbanceTrajMatrix`, `inv_disturbanceTrajMatrix`,
    `inv_disturbanceTrajMatrix_mul_inputTrajMatrix_apply`.
  - `ofLp_stackState_ltvStateSeq`, `stackState_ltvStateSeq`.
- **Strictly causal affine policies and state-feedback equivalence**:
  - `causalGainSubspace`, `mem_causalGainSubspace_iff`,
    `apply_last_eq_zero_of_mem_causalGainSubspace`, `gainBlock`,
    `causalGain_mulVec_stackDisturbance_add_block`.
  - `affinePolicy`, `admissiblePolicies`, `mem_admissiblePolicies_iff`,
    `affinePolicy_mem_admissiblePolicies`.
  - `mul_inv_disturbanceTraj_mul_inputTraj_eq_zero_of_le`,
    `pow_horizon_mul_inv_disturbanceTraj_mul_inputTraj_eq_zero`,
    `isUnit_one_add_mul_inv_disturbanceTraj_mul_inputTraj`.
  - `stateFeedbackGain`, `stateFeedbackOffset`,
    `stateFeedbackGain_mem_causalGainSubspace`,
    `affinePolicy_stateFeedback_mem_admissiblePolicies`,
    `affinePolicy_stateFeedback_closedLoop`.
  - `disturbanceFeedbackGain`, `disturbanceFeedbackOffset`,
    `disturbanceFeedbackGain_mem_causalGainSubspace`,
    `closedLoop_stateFeedback_iff_disturbanceFeedback`,
    `affinePolicy_disturbanceFeedback_closedLoop`,
    `disturbanceFeedbackGain_stateFeedbackGain`,
    `stateFeedbackGain_disturbanceFeedbackGain`.
- **Quadratic cost, optimal noncausal controller, and ex-post regret**:
  - `lqCost`, `lqCost_eq_dotProduct`, `regretWeight`,
    `posDef_regretWeight`, `isSymm_regretWeight`,
    `isUnit_regretWeight`, `posDef_inv_regretWeight`.
  - `noncausalGain`, `noncausalPolicy`, `exPostRegret`, `regretMatrix`,
    `isSymm_regretMatrix`, `posSemidef_regretMatrix`,
    `posSemidef_regretMatrix_of_posDef`.
  - `exPostRegret_eq_inner`, `exPostRegret_eq_dotProduct`,
    `exPostRegret_nonneg`, `exPostRegret_eq_zero_iff`,
    `isLeast_range_lqCost`, `isMinOn_univ_lqCost_iff`,
    `exPostRegret_affinePolicy`, `exPostRegret_linearPolicy`,
    `horizonTwo_coupledLtv_nonvacuity`.

## Source correspondence

- `Formulation.tex` (`\label{sec:formulation}`, lines 9–68):
  - LTV state rollout (`\eqref{eq:dyn}`, lines 11–18): `ltvStateSeq`.
  - Stacked trajectory operators and $x = F u + G w$ (`\eqref{eq:IO}`, lines 19–26):
    `StateTrajIdx`, `InputTrajIdx`, `stackState`, `stackInput`, `stackDisturbance`,
    `inputTrajMatrix`, `disturbanceTrajMatrix`, `disturbanceTrajInvMatrix`,
    `stackState_ltvStateSeq`.
  - Quadratic cost (`\eqref{eq:cost}`, lines 27–31): `lqCost`.
  - Strictly causal affine disturbance feedback (`\eqref{eq:aff}`, lines 31–40):
    `causalGainSubspace`, `causalGain_mulVec_stackDisturbance_add_block`,
    `affinePolicy`, `admissiblePolicies`.
  - Causal state-feedback equivalence (`lines 42–44`): `stateFeedbackGain`,
    `stateFeedbackOffset`, `affinePolicy_stateFeedback_closedLoop`,
    `disturbanceFeedbackGain`, `closedLoop_stateFeedback_iff_disturbanceFeedback`.
  - Ex-post regret (`\eqref{eq:reg}`), optimal noncausal gain (`\eqref{eq:Kor}`), and regret
    reformulation (`\eqref{eq:mro_reform}`, lines 50–68): `regretWeight`,
    `posDef_regretWeight`, `noncausalGain`, `noncausalPolicy`, `exPostRegret`,
    `regretMatrix`, `exPostRegret_eq_inner`, `isLeast_range_lqCost`,
    `isMinOn_univ_lqCost_iff`, `exPostRegret_affinePolicy`, `exPostRegret_linearPolicy`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2512_10906

/-! ### Part 1: Finite-Horizon Linear Time-Varying Dynamics -/

/-- Block-component index `(t, i)` for a stacked state or disturbance trajectory over horizon `T`
with state dimension `n_x`. -/
abbrev StateTrajIdx (T n_x : ℕ) : Type := Fin (T + 1) × Fin n_x

/-- Cardinality of `StateTrajIdx T n_x` equals `(T + 1) * n_x`. -/
theorem card_stateTrajIdx (T n_x : ℕ) : Fintype.card (StateTrajIdx T n_x) = (T + 1) * n_x := by
  simp [StateTrajIdx]

/-- Block-component index `(t, i)` for a stacked control-input trajectory over horizon `T` with
input dimension `n_u`. -/
abbrev InputTrajIdx (T n_u : ℕ) : Type := Fin T × Fin n_u

/-- Cardinality of `InputTrajIdx T n_u` equals `T * n_u`. -/
theorem card_inputTrajIdx (T n_u : ℕ) : Fintype.card (InputTrajIdx T n_u) = T * n_u := by
  simp [InputTrajIdx]

section Rollout

variable {T n_x n_u : ℕ} (A : Fin T → Matrix (Fin n_x) (Fin n_x) ℝ)
  (B : Fin T → Matrix (Fin n_x) (Fin n_u) ℝ)
  (x₀ : Fin n_x → ℝ) (u : Fin T → Fin n_u → ℝ) (w : Fin T → Fin n_x → ℝ)

/-- Step-by-step finite-horizon LTV state rollout satisfying `x 0 = x₀` and
`x (t + 1) = A t *ᵥ x t + B t *ᵥ u t + w t`. -/
def ltvStateSeq : Fin (T + 1) → Fin n_x → ℝ :=
  Fin.induction x₀ (fun t xt ↦ A t *ᵥ xt + B t *ᵥ u t + w t)

theorem ltvStateSeq_def :
    ltvStateSeq A B x₀ u w = Fin.induction x₀ (fun t xt ↦ A t *ᵥ xt + B t *ᵥ u t + w t) := rfl

@[simp, grind =]
theorem ltvStateSeq_zero : ltvStateSeq A B x₀ u w 0 = x₀ := Fin.induction_zero _ _

@[simp, grind =]
theorem ltvStateSeq_succ (t : Fin T) :
    ltvStateSeq A B x₀ u w t.succ =
      A t *ᵥ ltvStateSeq A B x₀ u w t.castSucc + B t *ᵥ u t + w t :=
  Fin.induction_succ _ _ t

end Rollout

/-- Stacked Euclidean state trajectory `(x_0, ..., x_T)`. -/
def stackState {T n_x : ℕ} (x : Fin (T + 1) → Fin n_x → ℝ) :
    EuclideanSpace ℝ (StateTrajIdx T n_x) := WithLp.toLp 2 (fun p ↦ x p.1 p.2)

theorem stackState_def {T n_x : ℕ} (x : Fin (T + 1) → Fin n_x → ℝ) :
    stackState x = WithLp.toLp 2 (fun p ↦ x p.1 p.2) := rfl

@[simp, grind =]
theorem ofLp_stackState {T n_x : ℕ} (x : Fin (T + 1) → Fin n_x → ℝ) (p : StateTrajIdx T n_x) :
    (stackState x).ofLp p = x p.1 p.2 := rfl

/-- Stacked Euclidean control-input trajectory `(u_0, ..., u_{T-1})`. -/
def stackInput {T n_u : ℕ} (u : Fin T → Fin n_u → ℝ) :
    EuclideanSpace ℝ (InputTrajIdx T n_u) := WithLp.toLp 2 (fun p ↦ u p.1 p.2)

theorem stackInput_def {T n_u : ℕ} (u : Fin T → Fin n_u → ℝ) :
    stackInput u = WithLp.toLp 2 (fun p ↦ u p.1 p.2) := rfl

@[simp, grind =]
theorem ofLp_stackInput {T n_u : ℕ} (u : Fin T → Fin n_u → ℝ) (p : InputTrajIdx T n_u) :
    (stackInput u).ofLp p = u p.1 p.2 := rfl

/-- Stacked Euclidean disturbance trajectory `(x₀, w_0, ..., w_{T-1})` placing `x₀` in block `0`
and `w t` in block `t.succ`. -/
def stackDisturbance {T n_x : ℕ} (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) :
    EuclideanSpace ℝ (StateTrajIdx T n_x) := WithLp.toLp 2 (fun p ↦ Fin.cases x₀ w p.1 p.2)

theorem stackDisturbance_def {T n_x : ℕ} (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) :
    stackDisturbance x₀ w = WithLp.toLp 2 (fun p ↦ Fin.cases x₀ w p.1 p.2) := rfl

@[simp, grind =]
theorem ofLp_stackDisturbance_apply {T n_x : ℕ} (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ)
    (p : StateTrajIdx T n_x) : (stackDisturbance x₀ w).ofLp p = Fin.cases x₀ w p.1 p.2 := rfl

theorem ofLp_stackDisturbance_zero {T n_x : ℕ} (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ)
    (i : Fin n_x) : (stackDisturbance x₀ w).ofLp (0, i) = x₀ i := rfl

theorem ofLp_stackDisturbance_succ {T n_x : ℕ} (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ)
    (t : Fin T) (i : Fin n_x) : (stackDisturbance x₀ w).ofLp (t.succ, i) = w t i := by simp

section TransitionAndDisturbance

variable {T n_x : ℕ} (A : Fin T → Matrix (Fin n_x) (Fin n_x) ℝ)

/-- Causal discrete-time LTV state-transition matrix `Φ(t, k)` from stage `k` to stage `t`. -/
def ltvTransition : Fin (T + 1) → Fin (T + 1) → Matrix (Fin n_x) (Fin n_x) ℝ :=
  Fin.induction (fun k ↦ if k = 0 then 1 else 0)
    (fun s prev k ↦ if k = s.succ then 1 else A s * prev k)

theorem ltvTransition_def :
    ltvTransition A = Fin.induction (fun k ↦ if k = 0 then 1 else 0)
      (fun s prev k ↦ if k = s.succ then 1 else A s * prev k) := rfl

@[simp, grind =]
theorem ltvTransition_zero (k : Fin (T + 1)) :
    ltvTransition A 0 k = if k = 0 then 1 else 0 := rfl

@[simp, grind =]
theorem ltvTransition_succ (s : Fin T) (k : Fin (T + 1)) :
    ltvTransition A s.succ k = if k = s.succ then 1 else A s * ltvTransition A s.castSucc k := by
  simp [ltvTransition]

/-- On the diagonal `t = k`, `ltvTransition A t t = 1`. -/
@[grind =]
theorem ltvTransition_self (t : Fin (T + 1)) : ltvTransition A t t = 1 := by
  induction t using Fin.induction with
  | zero => simp
  | succ _ _ => simp

/-- For `t < k`, `ltvTransition A t k = 0`. -/
theorem ltvTransition_eq_zero_of_lt {t k : Fin (T + 1)} (h : t < k) :
    ltvTransition A t k = 0 := by
  induction t using Fin.induction with
  | zero => simp [ne_of_gt h]
  | succ _ ih => simp [ne_of_gt h, ih (lt_trans Fin.castSucc_lt_succ h)]

/-- Left-step recurrence `Φ(s + 1, k) = A_s Φ(s, k)` whenever `k ≠ s.succ`. -/
theorem ltvTransition_succ_of_ne (s : Fin T) {k : Fin (T + 1)} (hk : k ≠ s.succ) :
    ltvTransition A s.succ k = A s * ltvTransition A s.castSucc k := by simp [hk]

/-- Left-step recurrence `Φ(s + 1, k) = A_s Φ(s, k)` for `k ≤ s.castSucc`. -/
theorem ltvTransition_succ_of_le (s : Fin T) {k : Fin (T + 1)} (hk : k ≤ s.castSucc) :
    ltvTransition A s.succ k = A s * ltvTransition A s.castSucc k :=
  ltvTransition_succ_of_ne A s (ne_of_lt (lt_of_le_of_lt hk Fin.castSucc_lt_succ))

/-- Block lower-triangular disturbance trajectory matrix `G` with `(t, k)` block `Φ(t, k)`. -/
def disturbanceTrajMatrix : Matrix (StateTrajIdx T n_x) (StateTrajIdx T n_x) ℝ :=
  Matrix.of fun p q ↦ ltvTransition A p.1 q.1 p.2 q.2

theorem disturbanceTrajMatrix_def :
    disturbanceTrajMatrix A = Matrix.of fun p q ↦ ltvTransition A p.1 q.1 p.2 q.2 := rfl

@[simp, grind =]
theorem disturbanceTrajMatrix_apply (p q : StateTrajIdx T n_x) :
    disturbanceTrajMatrix A p q = ltvTransition A p.1 q.1 p.2 q.2 := rfl

/-- Superdiagonal blocks `p.1 < q.1` of `disturbanceTrajMatrix A` vanish. -/
theorem disturbanceTrajMatrix_eq_zero_of_lt {p q : StateTrajIdx T n_x} (hpq : p.1 < q.1) :
    disturbanceTrajMatrix A p q = 0 := by simp [ltvTransition_eq_zero_of_lt A hpq]

/-- Diagonal blocks `(t, t)` of `disturbanceTrajMatrix A` equal the identity matrix. -/
theorem disturbanceTrajMatrix_same_block (t : Fin (T + 1)) (i j : Fin n_x) :
    disturbanceTrajMatrix A (t, i) (t, j) = (1 : Matrix (Fin n_x) (Fin n_x) ℝ) i j := by
  simp [ltvTransition_self]

/-- Every diagonal entry of `disturbanceTrajMatrix A` equals `1`. -/
theorem disturbanceTrajMatrix_diag (p : StateTrajIdx T n_x) :
    disturbanceTrajMatrix A p p = 1 := by simp [ltvTransition_self]

/-- Explicit block lower-bidiagonal inverse of `disturbanceTrajMatrix A`, with `1` on blocks
`(t, t)`, `-A s` on blocks `(s.succ, s.castSucc)`, and `0` elsewhere. -/
def disturbanceTrajInvMatrix : Matrix (StateTrajIdx T n_x) (StateTrajIdx T n_x) ℝ :=
  Matrix.of fun p q ↦
    Fin.cases (if q.1 = 0 then (1 : Matrix (Fin n_x) (Fin n_x) ℝ) p.2 q.2 else 0)
      (fun s ↦ if q.1 = s.succ then (1 : Matrix (Fin n_x) (Fin n_x) ℝ) p.2 q.2
        else if q.1 = s.castSucc then -A s p.2 q.2 else 0) p.1

theorem disturbanceTrajInvMatrix_def :
    disturbanceTrajInvMatrix A = Matrix.of fun p q ↦
      Fin.cases (if q.1 = 0 then (1 : Matrix (Fin n_x) (Fin n_x) ℝ) p.2 q.2 else 0)
        (fun s ↦ if q.1 = s.succ then (1 : Matrix (Fin n_x) (Fin n_x) ℝ) p.2 q.2
          else if q.1 = s.castSucc then -A s p.2 q.2 else 0) p.1 := rfl

@[simp, grind =]
theorem disturbanceTrajInvMatrix_zero_left (i : Fin n_x) (q : StateTrajIdx T n_x) :
    disturbanceTrajInvMatrix A (0, i) q =
      if q.1 = 0 then (1 : Matrix (Fin n_x) (Fin n_x) ℝ) i q.2 else 0 := rfl

@[simp, grind =]
theorem disturbanceTrajInvMatrix_succ_left (s : Fin T) (i : Fin n_x) (q : StateTrajIdx T n_x) :
    disturbanceTrajInvMatrix A (s.succ, i) q =
      if q.1 = s.succ then (1 : Matrix (Fin n_x) (Fin n_x) ℝ) i q.2
      else if q.1 = s.castSucc then -A s i q.2 else 0 := by simp [disturbanceTrajInvMatrix]

/-- Diagonal blocks `(t, t)` of `disturbanceTrajInvMatrix A` equal `1`. -/
theorem disturbanceTrajInvMatrix_same_block (t : Fin (T + 1)) (i j : Fin n_x) :
    disturbanceTrajInvMatrix A (t, i) (t, j) = (1 : Matrix (Fin n_x) (Fin n_x) ℝ) i j := by
  induction t using Fin.induction with
  | zero => simp
  | succ _ _ => simp

/-- First-subdiagonal blocks `(s.succ, s.castSucc)` of `disturbanceTrajInvMatrix A` equal `-A s`. -/
theorem disturbanceTrajInvMatrix_succ_castSucc (s : Fin T) (i j : Fin n_x) :
    disturbanceTrajInvMatrix A (s.succ, i) (s.castSucc, j) = -A s i j := by
  simp [ne_of_lt Fin.castSucc_lt_succ]

/-- Outside `(t, t)` and `(s.succ, s.castSucc)`, `disturbanceTrajInvMatrix A` vanishes. -/
theorem disturbanceTrajInvMatrix_eq_zero {p q : StateTrajIdx T n_x}
    (hdiag : p.1 ≠ q.1) (hsub : ∀ s : Fin T, ¬ (p.1 = s.succ ∧ q.1 = s.castSucc)) :
    disturbanceTrajInvMatrix A p q = 0 := by
  rcases p with ⟨t, i⟩
  induction t using Fin.induction with
  | zero => simp [show q.1 ≠ 0 from fun h ↦ hdiag h.symm]
  | succ s _ =>
    simp [show q.1 ≠ s.succ from fun h ↦ hdiag h.symm,
      show q.1 ≠ s.castSucc from fun h ↦ hsub s ⟨rfl, h⟩]

/-- Superdiagonal blocks `p.1 < q.1` of `disturbanceTrajInvMatrix A` vanish. -/
theorem disturbanceTrajInvMatrix_eq_zero_of_lt {p q : StateTrajIdx T n_x} (hpq : p.1 < q.1) :
    disturbanceTrajInvMatrix A p q = 0 := by
  refine disturbanceTrajInvMatrix_eq_zero A (ne_of_lt hpq) ?_
  rintro s ⟨hp, hq⟩; rw [hp, hq] at hpq; exact not_lt_of_gt Fin.castSucc_lt_succ hpq

private lemma disturbanceTrajInvMatrix_mul_zero_apply {α : Type*}
    (M : Matrix (StateTrajIdx T n_x) α ℝ) (i : Fin n_x) (q : α) :
    (disturbanceTrajInvMatrix A * M) (0, i) q = M (0, i) q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp [Matrix.one_apply]

private lemma disturbanceTrajInvMatrix_mul_succ_apply {α : Type*}
    (M : Matrix (StateTrajIdx T n_x) α ℝ) (s : Fin T) (i : Fin n_x) (q : α) :
    (disturbanceTrajInvMatrix A * M) (s.succ, i) q =
      M (s.succ, i) q - ∑ l : Fin n_x, A s i l * M (s.castSucc, l) q := by
  have hne : s.castSucc ≠ s.succ := ne_of_lt Fin.castSucc_lt_succ
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  let f : Fin (T + 1) → ℝ :=
    fun k ↦ ∑ l : Fin n_x, disturbanceTrajInvMatrix A (s.succ, i) (k, l) * M (k, l) q
  have hsum : (∑ k : Fin (T + 1), f k) = f s.succ + f s.castSucc := by
    rw [← Finset.sum_pair hne.symm]
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [f, hk.1, hk.2]
  change (∑ k : Fin (T + 1), f k) = _
  rw [hsum]
  simp [f, hne, Matrix.one_apply, sub_eq_add_neg, Finset.sum_neg_distrib]

/-- Left inverse identity `disturbanceTrajInvMatrix A * disturbanceTrajMatrix A = 1`. -/
@[simp, grind =]
theorem disturbanceTrajInvMatrix_mul_disturbanceTrajMatrix :
    disturbanceTrajInvMatrix A * disturbanceTrajMatrix A = 1 := by
  ext ⟨t, i⟩ ⟨k, j⟩
  induction t using Fin.induction with
  | zero =>
    rw [disturbanceTrajInvMatrix_mul_zero_apply]
    by_cases hk : k = 0
    · subst hk; simp [Matrix.one_apply]
    · simp [hk, show (0 : Fin (T + 1)) ≠ k from fun h ↦ hk h.symm]
  | succ s _ =>
    rw [disturbanceTrajInvMatrix_mul_succ_apply]
    have hmul : (∑ l : Fin n_x, A s i l * disturbanceTrajMatrix A (s.castSucc, l) (k, j)) =
        (A s * ltvTransition A s.castSucc k) i j := by simp [Matrix.mul_apply]
    rw [hmul, disturbanceTrajMatrix_apply]
    by_cases hk : k = s.succ
    · subst hk
      simp [ltvTransition_self, ltvTransition_eq_zero_of_lt A Fin.castSucc_lt_succ,
        Matrix.one_apply]
    · rw [ltvTransition_succ_of_ne A s hk, sub_self]
      simp [show s.succ ≠ k from fun h ↦ hk h.symm]

/-- Right inverse identity `disturbanceTrajMatrix A * disturbanceTrajInvMatrix A = 1`. -/
@[simp, grind =]
theorem disturbanceTrajMatrix_mul_disturbanceTrajInvMatrix :
    disturbanceTrajMatrix A * disturbanceTrajInvMatrix A = 1 :=
  mul_eq_one_comm.mp (disturbanceTrajInvMatrix_mul_disturbanceTrajMatrix A)

/-- Invertibility of `disturbanceTrajMatrix A`. -/
theorem isUnit_disturbanceTrajMatrix : IsUnit (disturbanceTrajMatrix A) :=
  isUnit_iff_exists_inv.mpr ⟨disturbanceTrajInvMatrix A,
    disturbanceTrajMatrix_mul_disturbanceTrajInvMatrix A⟩

/-- Explicit inverse `(disturbanceTrajMatrix A)⁻¹ = disturbanceTrajInvMatrix A`. -/
@[simp, grind =]
theorem inv_disturbanceTrajMatrix : (disturbanceTrajMatrix A)⁻¹ = disturbanceTrajInvMatrix A :=
  Matrix.inv_eq_left_inv (disturbanceTrajInvMatrix_mul_disturbanceTrajMatrix A)

end TransitionAndDisturbance

section InputAndTrajectoryEquation

variable {T n_x n_u : ℕ} (A : Fin T → Matrix (Fin n_x) (Fin n_x) ℝ)
  (B : Fin T → Matrix (Fin n_x) (Fin n_u) ℝ)

/-- Strictly causal block lower-triangular input trajectory matrix `F` with `(t, s)` block
`Φ(t, s + 1) B_s`. -/
def inputTrajMatrix : Matrix (StateTrajIdx T n_x) (InputTrajIdx T n_u) ℝ :=
  Matrix.of fun p q ↦ (ltvTransition A p.1 q.1.succ * B q.1) p.2 q.2

theorem inputTrajMatrix_def :
    inputTrajMatrix A B = Matrix.of fun p q ↦ (ltvTransition A p.1 q.1.succ * B q.1) p.2 q.2 := rfl

@[simp, grind =]
theorem inputTrajMatrix_apply (p : StateTrajIdx T n_x) (q : InputTrajIdx T n_u) :
    inputTrajMatrix A B p q = (ltvTransition A p.1 q.1.succ * B q.1) p.2 q.2 := rfl

/-- Strict block lower-triangularity of `inputTrajMatrix A B`: entries with `p.1.1 ≤ q.1.1` are
zero. -/
theorem inputTrajMatrix_eq_zero_of_le {p : StateTrajIdx T n_x} {q : InputTrajIdx T n_u}
    (hpq : p.1.1 ≤ q.1.1) : inputTrajMatrix A B p q = 0 := by
  have hlt : p.1 < q.1.succ := Fin.lt_def.mpr (by simp [Fin.val_succ]; omega)
  simp [ltvTransition_eq_zero_of_lt A hlt]

/-- First-subdiagonal block `(s.succ, s)` of `inputTrajMatrix A B` equals `B s`. -/
theorem inputTrajMatrix_succ_self (s : Fin T) (i : Fin n_x) (j : Fin n_u) :
    inputTrajMatrix A B (s.succ, i) (s, j) = B s i j := by simp [ltvTransition_self]

/-- Explicit single-subdiagonal block formula for
`(disturbanceTrajMatrix A)⁻¹ * inputTrajMatrix A B`: block `(p.1, q.1)` equals `B q.1` when
`p.1 = q.1.succ` and `0` otherwise. -/
theorem inv_disturbanceTrajMatrix_mul_inputTrajMatrix_apply
    (p : StateTrajIdx T n_x) (q : InputTrajIdx T n_u) :
    ((disturbanceTrajMatrix A)⁻¹ * inputTrajMatrix A B) p q =
      if p.1 = q.1.succ then B q.1 p.2 q.2 else 0 := by
  rw [inv_disturbanceTrajMatrix]
  rcases p with ⟨t, i⟩; rcases q with ⟨r, j⟩
  induction t using Fin.induction with
  | zero =>
    rw [disturbanceTrajInvMatrix_mul_zero_apply]
    have h0 : (0 : Fin (T + 1)) < r.succ := Fin.succ_pos r
    simp [ne_of_lt h0, ltvTransition_eq_zero_of_lt A h0]
  | succ s _ =>
    rw [disturbanceTrajInvMatrix_mul_succ_apply]
    have hmul : (∑ l : Fin n_x, A s i l * inputTrajMatrix A B (s.castSucc, l) (r, j)) =
        (A s * (ltvTransition A s.castSucc r.succ * B r)) i j := by simp [Matrix.mul_apply]
    rw [hmul, inputTrajMatrix_apply]
    by_cases hsr : s = r
    · subst hsr; simp [ltvTransition_self, ltvTransition_eq_zero_of_lt A Fin.castSucc_lt_succ]
    · have hsucc : s.succ ≠ r.succ := fun h ↦ hsr (Fin.succ_inj.mp h)
      rw [ltvTransition_succ_of_ne A s hsucc.symm, Matrix.mul_assoc, sub_self]; simp [hsucc]

/-- Matrix-vector stacked trajectory dynamics identity:
`(stackState (ltvStateSeq A B x₀ u w)).ofLp = F *ᵥ stackInput u + G *ᵥ stackDisturbance x₀ w`. -/
theorem ofLp_stackState_ltvStateSeq
    (x₀ : Fin n_x → ℝ) (u : Fin T → Fin n_u → ℝ) (w : Fin T → Fin n_x → ℝ) :
    (stackState (ltvStateSeq A B x₀ u w)).ofLp =
      inputTrajMatrix A B *ᵥ (stackInput u).ofLp +
        disturbanceTrajMatrix A *ᵥ (stackDisturbance x₀ w).ofLp := by
  let x := (stackState (ltvStateSeq A B x₀ u w)).ofLp
  let H := disturbanceTrajInvMatrix A
  let G := disturbanceTrajMatrix A
  let F := inputTrajMatrix A B
  have hCol : ∀ v : StateTrajIdx T n_x → ℝ, ∀ p,
      (H *ᵥ v) p = (H * Matrix.of fun r (_ : Unit) ↦ v r) p () := fun _ _ ↦ by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hHx : H *ᵥ x = (H * F) *ᵥ (stackInput u).ofLp + (stackDisturbance x₀ w).ofLp := by
    ext ⟨t, i⟩
    induction t using Fin.induction with
    | zero =>
      have hH0 : (H *ᵥ x) (0, i) = x₀ i := by
        rw [hCol, disturbanceTrajInvMatrix_mul_zero_apply]; simp [x]
      have hHF0 : ((H * F) *ᵥ (stackInput u).ofLp) (0, i) = 0 := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        have hEntry := inv_disturbanceTrajMatrix_mul_inputTrajMatrix_apply A B (0, i) q
        rw [inv_disturbanceTrajMatrix] at hEntry
        dsimp [H, F]; rw [hEntry]; simp [(Fin.succ_ne_zero q.1).symm]
      rw [hH0, Pi.add_apply, hHF0, zero_add]; rfl
    | succ s _ =>
      have hHs : (H *ᵥ x) (s.succ, i) =
          ltvStateSeq A B x₀ u w s.succ i - (A s *ᵥ ltvStateSeq A B x₀ u w s.castSucc) i := by
        rw [hCol, disturbanceTrajInvMatrix_mul_succ_apply]; simp [x, Matrix.mulVec, dotProduct]
      have hHFs : ((H * F) *ᵥ (stackInput u).ofLp) (s.succ, i) = (B s *ᵥ u s) i := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        have hEntry : ∀ r j, (H * F) (s.succ, i) (r, j) = if s = r then B r i j else 0 := by
          intro r j
          have h1 := inv_disturbanceTrajMatrix_mul_inputTrajMatrix_apply A B (s.succ, i) (r, j)
          rw [inv_disturbanceTrajMatrix] at h1; simpa [H, F, Fin.succ_inj] using h1
        simp [hEntry, Matrix.mulVec, dotProduct]
      rw [hHs, Pi.add_apply, hHFs]; simp [ltvStateSeq_succ]; ring
  calc
    x = (G * H) *ᵥ x := by simp [G, H]
    _ = G *ᵥ (H *ᵥ x) := (Matrix.mulVec_mulVec x G H).symm
    _ = G *ᵥ ((H * F) *ᵥ (stackInput u).ofLp + (stackDisturbance x₀ w).ofLp) := by rw [hHx]
    _ = (G * (H * F)) *ᵥ (stackInput u).ofLp + G *ᵥ (stackDisturbance x₀ w).ofLp := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
    _ = F *ᵥ (stackInput u).ofLp + G *ᵥ (stackDisturbance x₀ w).ofLp := by
      rw [← Matrix.mul_assoc, disturbanceTrajMatrix_mul_disturbanceTrajInvMatrix, Matrix.one_mul]

/-- Euclidean stacked trajectory dynamics identity `x = F u + G w`. -/
theorem stackState_ltvStateSeq
    (x₀ : Fin n_x → ℝ) (u : Fin T → Fin n_u → ℝ) (w : Fin T → Fin n_x → ℝ) :
    stackState (ltvStateSeq A B x₀ u w) =
      (inputTrajMatrix A B).toEuclideanLin (stackInput u) +
        (disturbanceTrajMatrix A).toEuclideanLin (stackDisturbance x₀ w) := by
  apply WithLp.ofLp_injective 2
  simpa using ofLp_stackState_ltvStateSeq A B x₀ u w

end InputAndTrajectoryEquation

/-! ### Part 2: Strictly Causal Affine Disturbance Feedback and State-Feedback Equivalence -/

section AffinePolicies

variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- Affine control policy `φ(w) = K w + v` mapping `w` to `K.toEuclideanLin w + v`. -/
noncomputable def affinePolicy (K : Matrix m n ℝ) (v : EuclideanSpace ℝ m)
    (w : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  K.toEuclideanLin w + v

theorem affinePolicy_def (K : Matrix m n ℝ) (v : EuclideanSpace ℝ m) :
    affinePolicy K v = fun w ↦ K.toEuclideanLin w + v := rfl

@[simp, grind =]
theorem affinePolicy_apply (K : Matrix m n ℝ) (v : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    affinePolicy K v w = K.toEuclideanLin w + v := rfl

theorem ofLp_affinePolicy (K : Matrix m n ℝ) (v : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    (affinePolicy K v w).ofLp = K *ᵥ w.ofLp + v.ofLp := rfl

/-- Admissible affine control policies `φ(w) = K w + v` with `K ∈ L`. -/
def admissiblePolicies (L : Submodule ℝ (Matrix m n ℝ)) :
    Set (EuclideanSpace ℝ n → EuclideanSpace ℝ m) :=
  {φ | ∃ v : EuclideanSpace ℝ m, ∃ K ∈ L, φ = affinePolicy K v}

theorem admissiblePolicies_def (L : Submodule ℝ (Matrix m n ℝ)) :
    admissiblePolicies L = {φ | ∃ v : EuclideanSpace ℝ m, ∃ K ∈ L, φ = affinePolicy K v} := rfl

@[simp, grind =]
theorem mem_admissiblePolicies_iff {L : Submodule ℝ (Matrix m n ℝ)}
    {φ : EuclideanSpace ℝ n → EuclideanSpace ℝ m} :
    φ ∈ admissiblePolicies L ↔ ∃ v : EuclideanSpace ℝ m, ∃ K ∈ L, φ = affinePolicy K v := Iff.rfl

/-- Every affine policy with `K ∈ L` belongs to `admissiblePolicies L`. -/
theorem affinePolicy_mem_admissiblePolicies {L : Submodule ℝ (Matrix m n ℝ)}
    {K : Matrix m n ℝ} (hK : K ∈ L) (v : EuclideanSpace ℝ m) :
    affinePolicy K v ∈ admissiblePolicies L := ⟨v, K, hK, rfl⟩

/-- The zero policy belongs to `admissiblePolicies L` for every submodule `L`. -/
theorem zero_mem_admissiblePolicies (L : Submodule ℝ (Matrix m n ℝ)) :
    (0 : EuclideanSpace ℝ n → EuclideanSpace ℝ m) ∈ admissiblePolicies L :=
  ⟨0, 0, L.zero_mem, by ext w i; simp⟩

end AffinePolicies

section CausalSubspace

/-- Linear subspace `ℒ` of block lower-triangular feedback gains satisfying `K p q = 0` whenever
`p.1.1 < q.1.1`. -/
def causalGainSubspace (T n_x n_u : ℕ) :
    Submodule ℝ (Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ) where
  carrier := {K | ∀ (p : InputTrajIdx T n_u) (q : StateTrajIdx T n_x), p.1.1 < q.1.1 → K p q = 0}
  add_mem' {K₁ K₂} h₁ h₂ p q hpq := by simp [h₁ p q hpq, h₂ p q hpq]
  zero_mem' _ _ _ := rfl
  smul_mem' c {K} hK p q hpq := by simp [hK p q hpq]

theorem causalGainSubspace_def (T n_x n_u : ℕ) :
    (causalGainSubspace T n_x n_u :
      Set (Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ)) =
      {K | ∀ p q, p.1.1 < q.1.1 → K p q = 0} := rfl

@[simp, grind =]
theorem mem_causalGainSubspace_iff {T n_x n_u : ℕ}
    {K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ} :
    K ∈ causalGainSubspace T n_x n_u ↔
      ∀ (p : InputTrajIdx T n_u) (q : StateTrajIdx T n_x), p.1.1 < q.1.1 → K p q = 0 := Iff.rfl

/-- Superdiagonal block entries `p.1.1 < q.1.1` of `K ∈ causalGainSubspace T n_x n_u` vanish. -/
theorem apply_eq_zero_of_mem_causalGainSubspace {T n_x n_u : ℕ}
    {K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hK : K ∈ causalGainSubspace T n_x n_u)
    {p : InputTrajIdx T n_u} {q : StateTrajIdx T n_x} (hpq : p.1.1 < q.1.1) : K p q = 0 :=
  hK p q hpq

/-- Every column in terminal block `Fin.last T` of `K ∈ causalGainSubspace T n_x n_u` vanishes. -/
theorem apply_last_eq_zero_of_mem_causalGainSubspace {T n_x n_u : ℕ}
    {K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hK : K ∈ causalGainSubspace T n_x n_u) (p : InputTrajIdx T n_u) (j : Fin n_x) :
    K p (Fin.last T, j) = 0 := hK p (Fin.last T, j) p.1.isLt

/-- Extracted `(t, k)` subblock `K_{t, k}` of a trajectory gain matrix `K`. -/
def gainBlock {T n_x n_u : ℕ} (K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ)
    (t : Fin T) (k : Fin (T + 1)) : Matrix (Fin n_u) (Fin n_x) ℝ :=
  Matrix.of fun i j ↦ K (t, i) (k, j)

theorem gainBlock_def {T n_x n_u : ℕ} (K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ)
    (t : Fin T) (k : Fin (T + 1)) : gainBlock K t k = Matrix.of fun i j ↦ K (t, i) (k, j) := rfl

@[simp, grind =]
theorem gainBlock_apply {T n_x n_u : ℕ} (K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ)
    (t : Fin T) (k : Fin (T + 1)) (i : Fin n_u) (j : Fin n_x) :
    gainBlock K t k i j = K (t, i) (k, j) := rfl

/-- Componentwise block sum rollout of strictly causal affine disturbance feedback: at stage `t`,
the `t`-th block of `K *ᵥ (stackDisturbance x₀ w).ofLp + v.ofLp` equals
`v_t + ∑_{k : Fin (T + 1), k.1 ≤ t.1} K_{t, k} *ᵥ w_{k - 1}` where `w_{-1} = x₀`. -/
theorem causalGain_mulVec_stackDisturbance_add_block {T n_x n_u : ℕ}
    {K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hK : K ∈ causalGainSubspace T n_x n_u) (v : EuclideanSpace ℝ (InputTrajIdx T n_u))
    (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (t : Fin T) :
    (fun i ↦ (K *ᵥ (stackDisturbance x₀ w).ofLp + v.ofLp) (t, i)) =
      (fun i ↦ v.ofLp (t, i)) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ k.1 ≤ t.1),
          gainBlock K t k *ᵥ Fin.cases x₀ w k := by
  ext i
  rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, add_comm (v.ofLp (t, i))]
  congr 1
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  let P : Fin (T + 1) → Prop := fun k ↦ k.1 ≤ t.1
  rw [← Finset.sum_subset (Finset.filter_subset P Finset.univ)]
  · rfl
  · intro k _ hk
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hK (t, i) (k, j) hk]

/-- Componentwise block sum rollout of `affinePolicy K v (stackDisturbance x₀ w)` at stage `t`. -/
theorem affinePolicy_stackDisturbance_block {T n_x n_u : ℕ}
    {K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hK : K ∈ causalGainSubspace T n_x n_u) (v : EuclideanSpace ℝ (InputTrajIdx T n_u))
    (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (t : Fin T) :
    (fun i ↦ (affinePolicy K v (stackDisturbance x₀ w)).ofLp (t, i)) =
      (fun i ↦ v.ofLp (t, i)) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ k.1 ≤ t.1),
          gainBlock K t k *ᵥ Fin.cases x₀ w k :=
  causalGain_mulVec_stackDisturbance_add_block hK v x₀ w t

private lemma pow_eq_zero_of_strictBlockLower {T n_u : ℕ}
    {M : Matrix (InputTrajIdx T n_u) (InputTrajIdx T n_u) ℝ}
    (hM : ∀ p q : InputTrajIdx T n_u, p.1.1 ≤ q.1.1 → M p q = 0) :
    ∀ (k : ℕ) (p q : InputTrajIdx T n_u), p.1.1 < q.1.1 + k → (M ^ k) p q = 0
  | 0, p, q, hpq => by simp [show p ≠ q from fun h ↦ by rw [h] at hpq; exact Nat.lt_irrefl _ hpq]
  | k + 1, p, q, hpq => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hrq : r.1.1 ≤ q.1.1
    · simp [hM r q hrq]
    · have hqr : q.1.1 + 1 ≤ r.1.1 := Nat.succ_le_of_lt (lt_of_not_ge hrq)
      simp [pow_eq_zero_of_strictBlockLower hM k p r (by omega)]

private lemma pow_horizon_eq_zero_of_strictBlockLower {T n_u : ℕ}
    {M : Matrix (InputTrajIdx T n_u) (InputTrajIdx T n_u) ℝ}
    (hM : ∀ p q : InputTrajIdx T n_u, p.1.1 ≤ q.1.1 → M p q = 0) : M ^ T = 0 := by
  ext p q; exact pow_eq_zero_of_strictBlockLower hM T p q (by omega)

private lemma inv_one_sub_eq_geom_sum_of_strictBlockLower {T n_u : ℕ}
    {M : Matrix (InputTrajIdx T n_u) (InputTrajIdx T n_u) ℝ}
    (hM : ∀ p q : InputTrajIdx T n_u, p.1.1 ≤ q.1.1 → M p q = 0) :
    (1 - M)⁻¹ = ∑ k ∈ Finset.range T, M ^ k := by
  apply Matrix.inv_eq_left_inv
  have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range m, M ^ k) * (1 - M) = 1 - M ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ihm => rw [Finset.sum_range_succ, add_mul, ihm, mul_sub, mul_one, ← pow_succ]; abel
  rw [hgeom T, pow_horizon_eq_zero_of_strictBlockLower hM, sub_zero]

private lemma inv_one_sub_blockLower_of_strictBlockLower {T n_u : ℕ}
    {M : Matrix (InputTrajIdx T n_u) (InputTrajIdx T n_u) ℝ}
    (hM : ∀ p q : InputTrajIdx T n_u, p.1.1 ≤ q.1.1 → M p q = 0)
    {p q : InputTrajIdx T n_u} (hpq : p.1.1 < q.1.1) : (1 - M)⁻¹ p q = 0 := by
  rw [inv_one_sub_eq_geom_sum_of_strictBlockLower hM, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k _ ↦ pow_eq_zero_of_strictBlockLower hM k p q (by omega)

private lemma mul_left_mem_causalGainSubspace {T n_x n_u : ℕ}
    {S : Matrix (InputTrajIdx T n_u) (InputTrajIdx T n_u) ℝ}
    (hS : ∀ p q : InputTrajIdx T n_u, p.1.1 < q.1.1 → S p q = 0)
    {K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hK : K ∈ causalGainSubspace T n_x n_u) : S * K ∈ causalGainSubspace T n_x n_u := by
  intro p q hpq; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hpr : p.1.1 < r.1.1
  · simp [hS p r hpr]
  · simp [hK r q (lt_of_le_of_lt (le_of_not_gt hpr) hpq)]

private lemma mul_right_mem_causalGainSubspace {T n_x n_u : ℕ}
    {K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hK : K ∈ causalGainSubspace T n_x n_u)
    {H : Matrix (StateTrajIdx T n_x) (StateTrajIdx T n_x) ℝ}
    (hH : ∀ p q : StateTrajIdx T n_x, p.1 < q.1 → H p q = 0) :
    K * H ∈ causalGainSubspace T n_x n_u := by
  intro p q hpq; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hpr : p.1.1 < r.1.1
  · simp [hK p r hpr]
  · simp [hH r q (Fin.lt_def.mpr (lt_of_le_of_lt (le_of_not_gt hpr) hpq))]

end CausalSubspace

section StateFeedbackEquivalence

variable {T n_x n_u : ℕ} (A : Fin T → Matrix (Fin n_x) (Fin n_x) ℝ)
  (B : Fin T → Matrix (Fin n_x) (Fin n_u) ℝ)

/-- Strict block lower-triangularity of `K * (disturbanceTrajMatrix A)⁻¹ * inputTrajMatrix A B` for
`K ∈ causalGainSubspace T n_x n_u`. -/
theorem mul_inv_disturbanceTraj_mul_inputTraj_eq_zero_of_le
    {K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hK : K ∈ causalGainSubspace T n_x n_u)
    {p q : InputTrajIdx T n_u} (hpq : p.1.1 ≤ q.1.1) :
    (K * (disturbanceTrajMatrix A)⁻¹ * inputTrajMatrix A B) p q = 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hpr : p.1.1 < r.1.1
  · simp [hK p r hpr]
  · rw [inv_disturbanceTrajMatrix_mul_inputTrajMatrix_apply]
    have hne : r.1 ≠ q.1.succ := fun h ↦ by
      have hval : r.1.1 = q.1.1 + 1 := by simpa [Fin.val_succ] using congr_arg Fin.val h
      omega
    simp [hne]

/-- Nilpotency `(K * (disturbanceTrajMatrix A)⁻¹ * inputTrajMatrix A B) ^ T = 0` for
`K ∈ causalGainSubspace T n_x n_u`. -/
theorem pow_horizon_mul_inv_disturbanceTraj_mul_inputTraj_eq_zero
    {K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hK : K ∈ causalGainSubspace T n_x n_u) :
    (K * (disturbanceTrajMatrix A)⁻¹ * inputTrajMatrix A B) ^ T = 0 :=
  pow_horizon_eq_zero_of_strictBlockLower fun _ _ hpq ↦
    mul_inv_disturbanceTraj_mul_inputTraj_eq_zero_of_le A B hK hpq

/-- Invertibility of `1 + K * (disturbanceTrajMatrix A)⁻¹ * inputTrajMatrix A B` for
`K ∈ causalGainSubspace T n_x n_u`. -/
theorem isUnit_one_add_mul_inv_disturbanceTraj_mul_inputTraj
    {K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hK : K ∈ causalGainSubspace T n_x n_u) :
    IsUnit (1 + K * (disturbanceTrajMatrix A)⁻¹ * inputTrajMatrix A B) :=
  IsNilpotent.isUnit_one_add ⟨T, pow_horizon_mul_inv_disturbanceTraj_mul_inputTraj_eq_zero A B hK⟩

/-- Causal state-feedback gain `L = (1 + K G⁻¹ F)⁻¹ K G⁻¹` induced by `K`. -/
noncomputable def stateFeedbackGain
    (K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ) :
    Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ :=
  (1 + K * (disturbanceTrajMatrix A)⁻¹ * inputTrajMatrix A B)⁻¹ * K *
    (disturbanceTrajMatrix A)⁻¹

theorem stateFeedbackGain_def (K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ) :
    stateFeedbackGain A B K =
      (1 + K * (disturbanceTrajMatrix A)⁻¹ * inputTrajMatrix A B)⁻¹ * K *
        (disturbanceTrajMatrix A)⁻¹ := rfl

@[simp, grind =]
theorem stateFeedbackGain_zero : stateFeedbackGain A B 0 = 0 := by simp [stateFeedbackGain]

/-- Causal state-feedback offset `c = (1 + K G⁻¹ F)⁻¹ v` induced by `(K, v)`. -/
noncomputable def stateFeedbackOffset
    (K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ)
    (v : EuclideanSpace ℝ (InputTrajIdx T n_u)) : EuclideanSpace ℝ (InputTrajIdx T n_u) :=
  ((1 + K * (disturbanceTrajMatrix A)⁻¹ * inputTrajMatrix A B)⁻¹).toEuclideanLin v

theorem stateFeedbackOffset_def (K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ)
    (v : EuclideanSpace ℝ (InputTrajIdx T n_u)) :
    stateFeedbackOffset A B K v =
      ((1 + K * (disturbanceTrajMatrix A)⁻¹ * inputTrajMatrix A B)⁻¹).toEuclideanLin v := rfl

@[simp, grind =]
theorem stateFeedbackOffset_zero (K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ) :
    stateFeedbackOffset A B K 0 = 0 := by simp [stateFeedbackOffset]

/-- Membership `stateFeedbackGain A B K ∈ causalGainSubspace T n_x n_u` for causal `K`. -/
theorem stateFeedbackGain_mem_causalGainSubspace
    {K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hK : K ∈ causalGainSubspace T n_x n_u) :
    stateFeedbackGain A B K ∈ causalGainSubspace T n_x n_u := by
  let M : Matrix (InputTrajIdx T n_u) (InputTrajIdx T n_u) ℝ :=
    K * (disturbanceTrajMatrix A)⁻¹ * inputTrajMatrix A B
  have hnegM : ∀ p q : InputTrajIdx T n_u, p.1.1 ≤ q.1.1 → (-M) p q = 0 := fun p q hpq ↦ by
    dsimp [M]
    exact neg_eq_zero.mpr (mul_inv_disturbanceTraj_mul_inputTraj_eq_zero_of_le A B hK hpq)
  have hInv : ∀ p q : InputTrajIdx T n_u, p.1.1 < q.1.1 → (1 + M)⁻¹ p q = 0 := fun p q hpq ↦ by
    have h1 : (1 : Matrix (InputTrajIdx T n_u) (InputTrajIdx T n_u) ℝ) + M = 1 - (-M) :=
      (sub_neg_eq_add 1 M).symm
    rw [h1]; exact inv_one_sub_blockLower_of_strictBlockLower hnegM hpq
  change (1 + M)⁻¹ * K * (disturbanceTrajMatrix A)⁻¹ ∈ causalGainSubspace T n_x n_u
  rw [inv_disturbanceTrajMatrix]
  exact mul_right_mem_causalGainSubspace (H := disturbanceTrajInvMatrix A)
    (mul_left_mem_causalGainSubspace hInv hK) fun _ _ hpq ↦
      disturbanceTrajInvMatrix_eq_zero_of_lt A hpq

/-- Admissibility of the induced causal state-feedback policy `ψ(x) = L x + c`. -/
theorem affinePolicy_stateFeedback_mem_admissiblePolicies
    {K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hK : K ∈ causalGainSubspace T n_x n_u) (v : EuclideanSpace ℝ (InputTrajIdx T n_u)) :
    affinePolicy (stateFeedbackGain A B K) (stateFeedbackOffset A B K v) ∈
      admissiblePolicies (causalGainSubspace T n_x n_u) :=
  affinePolicy_mem_admissiblePolicies (stateFeedbackGain_mem_causalGainSubspace A B hK) _

/-- Closed-loop state-feedback equivalence: evaluating `ψ(x) = L x + c` on
`x = F (K w + v) + G w` yields `K w + v` for all `w`. -/
theorem affinePolicy_stateFeedback_closedLoop
    {K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hK : K ∈ causalGainSubspace T n_x n_u)
    (v : EuclideanSpace ℝ (InputTrajIdx T n_u)) (w : EuclideanSpace ℝ (StateTrajIdx T n_x)) :
    affinePolicy (stateFeedbackGain A B K) (stateFeedbackOffset A B K v)
        ((inputTrajMatrix A B).toEuclideanLin (affinePolicy K v w) +
          (disturbanceTrajMatrix A).toEuclideanLin w) =
      affinePolicy K v w := by
  set F := inputTrajMatrix A B
  set G := disturbanceTrajMatrix A
  set M := K * G⁻¹ * F
  set L := stateFeedbackGain A B K
  have hdetM : IsUnit (1 + M).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_add_mul_inv_disturbanceTraj_mul_inputTraj A B hK)
  have hLF : L * F = (1 + M)⁻¹ * M := by
    simp only [L, M, F, G, stateFeedbackGain_def, Matrix.mul_assoc]
  have hLG : L * G = (1 + M)⁻¹ * K := by
    change (1 + M)⁻¹ * K * G⁻¹ * G = (1 + M)⁻¹ * K
    rw [Matrix.mul_assoc ((1 + M)⁻¹ * K) G⁻¹ G, inv_disturbanceTrajMatrix A,
      disturbanceTrajInvMatrix_mul_disturbanceTrajMatrix A, Matrix.mul_one]
  apply WithLp.ofLp_injective 2
  have hLHS : (affinePolicy L (stateFeedbackOffset A B K v)
      (F.toEuclideanLin (affinePolicy K v w) + G.toEuclideanLin w)).ofLp =
      L *ᵥ (F *ᵥ (K *ᵥ w.ofLp + v.ofLp) + G *ᵥ w.ofLp) + (1 + M)⁻¹ *ᵥ v.ofLp := rfl
  rw [hLHS, ofLp_affinePolicy, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hLF, hLG, ← Matrix.mulVec_mulVec _ (1 + M)⁻¹ M, ← Matrix.mulVec_mulVec _ (1 + M)⁻¹ K,
    ← Matrix.mulVec_add, ← Matrix.mulVec_add, add_assoc (M *ᵥ (K *ᵥ w.ofLp + v.ofLp))]
  have hinside : M *ᵥ (K *ᵥ w.ofLp + v.ofLp) + (K *ᵥ w.ofLp + v.ofLp) =
      (1 + M) *ᵥ (K *ᵥ w.ofLp + v.ofLp) := by rw [Matrix.add_mulVec, Matrix.one_mulVec, add_comm]
  rw [hinside, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetM, Matrix.one_mulVec]

/-- Strict block lower-triangularity of `L * inputTrajMatrix A B` for causal `L`. -/
theorem mul_inputTrajMatrix_eq_zero_of_le
    {L : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hL : L ∈ causalGainSubspace T n_x n_u)
    {p q : InputTrajIdx T n_u} (hpq : p.1.1 ≤ q.1.1) : (L * inputTrajMatrix A B) p q = 0 := by
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hpr : p.1.1 < r.1.1
  · simp [hL p r hpr]
  · rw [inputTrajMatrix_eq_zero_of_le A B (le_trans (le_of_not_gt hpr) hpq), mul_zero]

/-- Nilpotency `(L * inputTrajMatrix A B) ^ T = 0` for `L ∈ causalGainSubspace T n_x n_u`. -/
theorem pow_horizon_mul_inputTrajMatrix_eq_zero
    {L : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hL : L ∈ causalGainSubspace T n_x n_u) : (L * inputTrajMatrix A B) ^ T = 0 :=
  pow_horizon_eq_zero_of_strictBlockLower fun _ _ hpq ↦
    mul_inputTrajMatrix_eq_zero_of_le A B hL hpq

/-- Invertibility of `1 - L * inputTrajMatrix A B` for `L ∈ causalGainSubspace T n_x n_u`. -/
theorem isUnit_one_sub_mul_inputTrajMatrix
    {L : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hL : L ∈ causalGainSubspace T n_x n_u) : IsUnit (1 - L * inputTrajMatrix A B) :=
  IsNilpotent.isUnit_one_sub ⟨T, pow_horizon_mul_inputTrajMatrix_eq_zero A B hL⟩

/-- Disturbance-feedback gain `K = (1 - L F)⁻¹ L G` induced by a state-feedback gain `L`. -/
noncomputable def disturbanceFeedbackGain
    (L : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ) :
    Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ :=
  (1 - L * inputTrajMatrix A B)⁻¹ * L * disturbanceTrajMatrix A

theorem disturbanceFeedbackGain_def (L : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ) :
    disturbanceFeedbackGain A B L =
      (1 - L * inputTrajMatrix A B)⁻¹ * L * disturbanceTrajMatrix A := rfl

@[simp, grind =]
theorem disturbanceFeedbackGain_zero : disturbanceFeedbackGain A B 0 = 0 := by
  simp [disturbanceFeedbackGain]

/-- Disturbance-feedback offset `v = (1 - L F)⁻¹ c` induced by `(L, c)`. -/
noncomputable def disturbanceFeedbackOffset
    (L : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ)
    (c : EuclideanSpace ℝ (InputTrajIdx T n_u)) : EuclideanSpace ℝ (InputTrajIdx T n_u) :=
  ((1 - L * inputTrajMatrix A B)⁻¹).toEuclideanLin c

theorem disturbanceFeedbackOffset_def (L : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ)
    (c : EuclideanSpace ℝ (InputTrajIdx T n_u)) :
    disturbanceFeedbackOffset A B L c = ((1 - L * inputTrajMatrix A B)⁻¹).toEuclideanLin c := rfl

@[simp, grind =]
theorem disturbanceFeedbackOffset_zero (L : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ) :
    disturbanceFeedbackOffset A B L 0 = 0 := by simp [disturbanceFeedbackOffset]

/-- Membership `disturbanceFeedbackGain A B L ∈ causalGainSubspace T n_x n_u` for causal `L`. -/
theorem disturbanceFeedbackGain_mem_causalGainSubspace
    {L : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hL : L ∈ causalGainSubspace T n_x n_u) :
    disturbanceFeedbackGain A B L ∈ causalGainSubspace T n_x n_u := by
  let N : Matrix (InputTrajIdx T n_u) (InputTrajIdx T n_u) ℝ := L * inputTrajMatrix A B
  have hInv : ∀ p q : InputTrajIdx T n_u, p.1.1 < q.1.1 → (1 - N)⁻¹ p q = 0 :=
    fun _ _ hpq ↦ inv_one_sub_blockLower_of_strictBlockLower
      (fun _ _ h ↦ mul_inputTrajMatrix_eq_zero_of_le A B hL h) hpq
  exact mul_right_mem_causalGainSubspace (H := disturbanceTrajMatrix A)
    (mul_left_mem_causalGainSubspace hInv hL) fun _ _ hpq ↦
      disturbanceTrajMatrix_eq_zero_of_lt A hpq

/-- Admissibility of the induced strictly causal disturbance-feedback policy. -/
theorem affinePolicy_disturbanceFeedback_mem_admissiblePolicies
    {L : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hL : L ∈ causalGainSubspace T n_x n_u) (c : EuclideanSpace ℝ (InputTrajIdx T n_u)) :
    affinePolicy (disturbanceFeedbackGain A B L) (disturbanceFeedbackOffset A B L c) ∈
      admissiblePolicies (causalGainSubspace T n_x n_u) :=
  affinePolicy_mem_admissiblePolicies (disturbanceFeedbackGain_mem_causalGainSubspace A B hL) _

/-- Converse state-feedback equivalence: `u` satisfies the closed-loop equation
`u = L (F u + G w) + c` if and only if
`u = affinePolicy (disturbanceFeedbackGain A B L) (disturbanceFeedbackOffset A B L c) w`. -/
theorem closedLoop_stateFeedback_iff_disturbanceFeedback
    {L : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hL : L ∈ causalGainSubspace T n_x n_u)
    (c u : EuclideanSpace ℝ (InputTrajIdx T n_u)) (w : EuclideanSpace ℝ (StateTrajIdx T n_x)) :
    u = affinePolicy L c
          ((inputTrajMatrix A B).toEuclideanLin u + (disturbanceTrajMatrix A).toEuclideanLin w) ↔
      u = affinePolicy (disturbanceFeedbackGain A B L) (disturbanceFeedbackOffset A B L c) w := by
  set F := inputTrajMatrix A B
  set G := disturbanceTrajMatrix A
  have hdet : IsUnit (1 - L * F).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_mul_inputTrajMatrix A B hL)
  constructor
  · intro hu
    apply WithLp.ofLp_injective 2
    have hu' : u.ofLp = L *ᵥ (F *ᵥ u.ofLp + G *ᵥ w.ofLp) + c.ofLp := congr_arg WithLp.ofLp hu
    have hsub : (1 - L * F) *ᵥ u.ofLp = (L * G) *ᵥ w.ofLp + c.ofLp := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      refine sub_eq_of_eq_add' ?_
      simpa [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc] using hu'
    change u.ofLp = ((1 - L * F)⁻¹ * L * G) *ᵥ w.ofLp + (1 - L * F)⁻¹ *ᵥ c.ofLp
    calc
      u.ofLp = ((1 - L * F)⁻¹ * (1 - L * F)) *ᵥ u.ofLp := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (1 - L * F)⁻¹ *ᵥ ((1 - L * F) *ᵥ u.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (1 - L * F)⁻¹ *ᵥ ((L * G) *ᵥ w.ofLp + c.ofLp) := by rw [hsub]
      _ = ((1 - L * F)⁻¹ * L * G) *ᵥ w.ofLp + (1 - L * F)⁻¹ *ᵥ c.ofLp := by
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · intro hu
    apply WithLp.ofLp_injective 2
    have hu' : u.ofLp = ((1 - L * F)⁻¹ * L * G) *ᵥ w.ofLp + (1 - L * F)⁻¹ *ᵥ c.ofLp :=
      congr_arg WithLp.ofLp hu
    have hmul : (1 - L * F) *ᵥ u.ofLp = (L * G) *ᵥ w.ofLp + c.ofLp := by
      rw [hu', Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc (1 - L * F), ← Matrix.mul_assoc (1 - L * F),
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hmul
    change u.ofLp = L *ᵥ (F *ᵥ u.ofLp + G *ᵥ w.ofLp) + c.ofLp
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, add_assoc]
    exact eq_add_of_sub_eq' hmul

/-- Evaluating `(L, c)` on the closed-loop state generated by its disturbance-feedback counterpart
recovers the exact closed-loop control trajectory. -/
theorem affinePolicy_disturbanceFeedback_closedLoop
    {L : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hL : L ∈ causalGainSubspace T n_x n_u)
    (c : EuclideanSpace ℝ (InputTrajIdx T n_u)) (w : EuclideanSpace ℝ (StateTrajIdx T n_x)) :
    affinePolicy L c
        ((inputTrajMatrix A B).toEuclideanLin
            (affinePolicy (disturbanceFeedbackGain A B L) (disturbanceFeedbackOffset A B L c) w) +
          (disturbanceTrajMatrix A).toEuclideanLin w) =
      affinePolicy (disturbanceFeedbackGain A B L) (disturbanceFeedbackOffset A B L c) w :=
  ((closedLoop_stateFeedback_iff_disturbanceFeedback A B hL c _ w).mpr rfl).symm

/-- Left inverse `disturbanceFeedbackGain A B (stateFeedbackGain A B K) = K` on causal gains. -/
theorem disturbanceFeedbackGain_stateFeedbackGain
    {K : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hK : K ∈ causalGainSubspace T n_x n_u) :
    disturbanceFeedbackGain A B (stateFeedbackGain A B K) = K := by
  set F := inputTrajMatrix A B
  set G := disturbanceTrajMatrix A
  set M := K * G⁻¹ * F
  have hdetM : IsUnit (1 + M).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_add_mul_inv_disturbanceTraj_mul_inputTraj A B hK)
  have hLF : stateFeedbackGain A B K * F = (1 + M)⁻¹ * M := by
    simp only [M, F, G, stateFeedbackGain_def, Matrix.mul_assoc]
  have hSub : 1 - stateFeedbackGain A B K * F = (1 + M)⁻¹ := calc
    1 - stateFeedbackGain A B K * F = (1 + M)⁻¹ * (1 + M) - (1 + M)⁻¹ * M := by
      rw [Matrix.nonsing_inv_mul (1 + M) hdetM, hLF]
    _ = (1 + M)⁻¹ := by rw [← Matrix.mul_sub, add_sub_cancel_right, Matrix.mul_one]
  have hInv : (1 - stateFeedbackGain A B K * F)⁻¹ = 1 + M := by
    rw [hSub]; exact Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv (1 + M) hdetM)
  rw [disturbanceFeedbackGain_def, hInv, stateFeedbackGain_def]
  change (1 + M) * ((1 + M)⁻¹ * K * G⁻¹) * G = K
  rw [Matrix.mul_assoc (1 + M) ((1 + M)⁻¹ * K * G⁻¹) G,
    Matrix.mul_assoc ((1 + M)⁻¹ * K) G⁻¹ G, inv_disturbanceTrajMatrix A,
    disturbanceTrajInvMatrix_mul_disturbanceTrajMatrix A, Matrix.mul_one,
    ← Matrix.mul_assoc (1 + M) (1 + M)⁻¹ K, Matrix.mul_nonsing_inv _ hdetM, Matrix.one_mul]

/-- Right inverse `stateFeedbackGain A B (disturbanceFeedbackGain A B L) = L` on causal gains. -/
theorem stateFeedbackGain_disturbanceFeedbackGain
    {L : Matrix (InputTrajIdx T n_u) (StateTrajIdx T n_x) ℝ}
    (hL : L ∈ causalGainSubspace T n_x n_u) :
    stateFeedbackGain A B (disturbanceFeedbackGain A B L) = L := by
  set F := inputTrajMatrix A B
  set G := disturbanceTrajMatrix A
  set N := L * F
  have hdetN : IsUnit (1 - N).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_mul_inputTrajMatrix A B hL)
  have hKG : disturbanceFeedbackGain A B L * G⁻¹ = (1 - N)⁻¹ * L := by
    change (1 - N)⁻¹ * L * G * G⁻¹ = (1 - N)⁻¹ * L
    rw [Matrix.mul_assoc ((1 - N)⁻¹ * L) G G⁻¹, inv_disturbanceTrajMatrix A,
      disturbanceTrajMatrix_mul_disturbanceTrajInvMatrix A, Matrix.mul_one]
  have hAdd : 1 + disturbanceFeedbackGain A B L * G⁻¹ * F = (1 - N)⁻¹ := calc
    1 + disturbanceFeedbackGain A B L * G⁻¹ * F = (1 - N)⁻¹ * (1 - N) + (1 - N)⁻¹ * N := by
      rw [Matrix.nonsing_inv_mul (1 - N) hdetN, hKG, Matrix.mul_assoc]
    _ = (1 - N)⁻¹ := by rw [← Matrix.mul_add, sub_add_cancel, Matrix.mul_one]
  have hInv : (1 + disturbanceFeedbackGain A B L * G⁻¹ * F)⁻¹ = 1 - N := by
    rw [hAdd]; exact Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv (1 - N) hdetN)
  rw [stateFeedbackGain_def, hInv, disturbanceFeedbackGain_def]
  change (1 - N) * ((1 - N)⁻¹ * L * G) * G⁻¹ = L
  rw [Matrix.mul_assoc (1 - N) ((1 - N)⁻¹ * L * G) G⁻¹,
    Matrix.mul_assoc ((1 - N)⁻¹ * L) G G⁻¹, inv_disturbanceTrajMatrix A,
    disturbanceTrajMatrix_mul_disturbanceTrajInvMatrix A, Matrix.mul_one,
    ← Matrix.mul_assoc (1 - N) (1 - N)⁻¹ L, Matrix.mul_nonsing_inv _ hdetN, Matrix.one_mul]

end StateFeedbackEquivalence

/-! ### Part 3: Quadratic Cost, Optimal Noncausal Controller, and Regret Completion of Squares -/

section RegretMatrixAndWeights

private lemma posSemidef_transpose_mul_mul {m n : Type*} [Fintype m]
    {A : Matrix m m ℝ} (hA : A.PosSemidef) (B : Matrix m n ℝ) :
    (Bᵀ * A * B).PosSemidef := by
  have hSymm : (Bᵀ * A * B).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul B hA.isHermitian
  refine ⟨hSymm, fun x ↦ ?_⟩
  let y : m → ℝ := fun k ↦ x.sum fun i xi ↦ B k i * xi
  convert hA.dotProduct_mulVec_nonneg y using 1
  simp only [y, star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Finsupp.sum]
  have hLHS :
      (∑ i ∈ x.support, ∑ j ∈ x.support, x i * (∑ k, (∑ l, B l i * A l k) * B k j) * x j) =
        ∑ p ∈ x.support ×ˢ x.support, ∑ q ∈ (Finset.univ : Finset m) ×ˢ Finset.univ,
          x p.1 * B q.1 p.1 * A q.1 q.2 * B q.2 p.2 * x p.2 := by
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hRHS :
      (∑ l, (∑ i ∈ x.support, B l i * x i) * ∑ k, A l k * ∑ j ∈ x.support, B k j * x j) =
        ∑ q ∈ (Finset.univ : Finset m) ×ˢ Finset.univ, ∑ p ∈ x.support ×ˢ x.support,
          x p.1 * B q.1 p.1 * A q.1 q.2 * B q.2 p.2 * x p.2 := by
    have h1 : (∑ l, (∑ i ∈ x.support, B l i * x i) * ∑ k, A l k * ∑ j ∈ x.support, B k j * x j) =
        ∑ l, ∑ k, (∑ i ∈ x.support, B l i * x i) * (A l k * ∑ j ∈ x.support, B k j * x j) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    rw [h1, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hLHS, hRHS, Finset.sum_comm]

/-- Regret curvature weight matrix `D = R + Fᵀ * Q * F`. -/
def regretWeight {n m : Type*} [Fintype n]
    (F : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) : Matrix m m ℝ :=
  R + Fᵀ * Q * F

theorem regretWeight_def {n m : Type*} [Fintype n]
    (F : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    regretWeight F Q R = R + Fᵀ * Q * F := rfl

/-- Symmetry of `regretWeight F Q R` when `Q` and `R` are symmetric. -/
theorem isSymm_regretWeight {n m : Type*} [Fintype n]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (F : Matrix n m ℝ)
    (hQ : Q.IsSymm) (hR : R.IsSymm) : (regretWeight F Q R).IsSymm := by
  rw [Matrix.IsSymm, regretWeight_def, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hQ.eq, hR.eq, Matrix.mul_assoc]

/-- Positive definiteness of `regretWeight F Q R = R + Fᵀ * Q * F` for `Q.PosSemidef` and
`R.PosDef`. -/
theorem posDef_regretWeight {n m : Type*} [Fintype n]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (F : Matrix n m ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) : (regretWeight F Q R).PosDef :=
  hR.add_posSemidef (posSemidef_transpose_mul_mul hQ F)

/-- Invertibility of `regretWeight F Q R` when `Q.PosSemidef` and `R.PosDef`. -/
theorem isUnit_regretWeight {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (F : Matrix n m ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) : IsUnit (regretWeight F Q R) :=
  (posDef_regretWeight F hQ hR).isUnit

/-- Positive definiteness of `(regretWeight F Q R)⁻¹` when `Q.PosSemidef` and `R.PosDef`. -/
theorem posDef_inv_regretWeight {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (F : Matrix n m ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) : (regretWeight F Q R)⁻¹.PosDef :=
  (posDef_regretWeight F hQ hR).inv

/-- Optimal noncausal feedback gain `K^o = -(R + Fᵀ * Q * F)⁻¹ * Fᵀ * Q * G`. -/
noncomputable def noncausalGain {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (F : Matrix n m ℝ) (G : Matrix n n ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) : Matrix m n ℝ :=
  -(regretWeight F Q R)⁻¹ * Fᵀ * Q * G

theorem noncausalGain_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (F : Matrix n m ℝ) (G : Matrix n n ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    noncausalGain F G Q R = -(regretWeight F Q R)⁻¹ * Fᵀ * Q * G := rfl

/-- Normal-equation identity `D K^o = -Fᵀ Q G` when `Q.PosSemidef` and `R.PosDef`. -/
theorem regretWeight_mul_noncausalGain {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) :
    regretWeight F Q R * noncausalGain F G Q R = -(Fᵀ * Q * G) := by
  have hdet : IsUnit (regretWeight F Q R).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_regretWeight F hQ hR)
  rw [noncausalGain_def]
  simp only [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Closed-loop linear regret matrix `C(K) = (K - Ko)ᵀ * D * (K - Ko)`. -/
def regretMatrix {m n : Type*} [Fintype m]
    (D : Matrix m m ℝ) (Ko K : Matrix m n ℝ) : Matrix n n ℝ :=
  (K - Ko)ᵀ * D * (K - Ko)

theorem regretMatrix_def {m n : Type*} [Fintype m] (D : Matrix m m ℝ) (Ko K : Matrix m n ℝ) :
    regretMatrix D Ko K = (K - Ko)ᵀ * D * (K - Ko) := rfl

@[simp, grind =]
theorem regretMatrix_self {m n : Type*} [Fintype m] (D : Matrix m m ℝ) (Ko : Matrix m n ℝ) :
    regretMatrix D Ko Ko = 0 := by simp [regretMatrix]

/-- Symmetry of `regretMatrix D Ko K` when `D` is symmetric. -/
theorem isSymm_regretMatrix {m n : Type*} [Fintype m] {D : Matrix m m ℝ} (hD : D.IsSymm)
    (Ko K : Matrix m n ℝ) : (regretMatrix D Ko K).IsSymm := by
  rw [Matrix.IsSymm, regretMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hD.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `regretMatrix D Ko K` when `D` is positive semidefinite. -/
theorem posSemidef_regretMatrix {m n : Type*} [Fintype m] {D : Matrix m m ℝ} (hD : D.PosSemidef)
    (Ko K : Matrix m n ℝ) : (regretMatrix D Ko K).PosSemidef :=
  posSemidef_transpose_mul_mul hD (K - Ko)

/-- Positive semidefiniteness of `regretMatrix D Ko K` when `D` is positive definite. -/
theorem posSemidef_regretMatrix_of_posDef {m n : Type*} [Fintype m] {D : Matrix m m ℝ}
    (hD : D.PosDef) (Ko K : Matrix m n ℝ) : (regretMatrix D Ko K).PosSemidef :=
  posSemidef_regretMatrix hD.posSemidef Ko K

end RegretMatrixAndWeights

private lemma real_inner_eq_dotProduct {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) : ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma real_inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  rw [real_inner_eq_dotProduct]; rfl

private lemma mulVec_dotProduct_eq_transpose_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (x : β → ℝ) (y : α → ℝ) : (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec]

section QuadraticCostAndRegret

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Trajectory linear-quadratic cost `J(u, w) = ⟪F u + G w, Q (F u + G w)⟫ + ⟪u, R u⟫`. -/
noncomputable def lqCost (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (u : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) : ℝ :=
  ⟪F.toEuclideanLin u + G.toEuclideanLin w,
      Q.toEuclideanLin (F.toEuclideanLin u + G.toEuclideanLin w)⟫_ℝ +
    ⟪u, R.toEuclideanLin u⟫_ℝ

theorem lqCost_def (F : Matrix n m ℝ) (G : Matrix n n ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (u : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    lqCost F G Q R u w =
      ⟪F.toEuclideanLin u + G.toEuclideanLin w,
          Q.toEuclideanLin (F.toEuclideanLin u + G.toEuclideanLin w)⟫_ℝ +
        ⟪u, R.toEuclideanLin u⟫_ℝ := rfl

/-- Dot-product formula `(F u + G w) ⬝ᵥ Q (F u + G w) + u ⬝ᵥ R u` for `lqCost F G Q R u w`. -/
theorem lqCost_eq_dotProduct (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (u : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    lqCost F G Q R u w =
      (F *ᵥ u.ofLp + G *ᵥ w.ofLp) ⬝ᵥ (Q *ᵥ (F *ᵥ u.ofLp + G *ᵥ w.ofLp)) +
        u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) := by
  rw [lqCost_def, real_inner_toEuclideanLin_eq_dotProduct, real_inner_toEuclideanLin_eq_dotProduct]
  rfl

@[simp, grind =]
theorem lqCost_zero (F : Matrix n m ℝ) (G : Matrix n n ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    lqCost F G Q R 0 0 = 0 := by simp [lqCost]

/-- Optimal noncausal control policy `u^o(w) = (noncausalGain F G Q R).toEuclideanLin w`. -/
noncomputable def noncausalPolicy (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (w : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  (noncausalGain F G Q R).toEuclideanLin w

theorem noncausalPolicy_def (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    noncausalPolicy F G Q R = (noncausalGain F G Q R).toEuclideanLin := rfl

@[grind =]
theorem noncausalPolicy_apply (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (w : EuclideanSpace ℝ n) :
    noncausalPolicy F G Q R w = (noncausalGain F G Q R).toEuclideanLin w := rfl

theorem ofLp_noncausalPolicy (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (w : EuclideanSpace ℝ n) :
    (noncausalPolicy F G Q R w).ofLp = noncausalGain F G Q R *ᵥ w.ofLp := rfl

@[simp, grind =]
theorem noncausalPolicy_zero (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) : noncausalPolicy F G Q R 0 = 0 := by
  simp [noncausalPolicy]

theorem noncausalPolicy_add (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (w₁ w₂ : EuclideanSpace ℝ n) :
    noncausalPolicy F G Q R (w₁ + w₂) =
      noncausalPolicy F G Q R w₁ + noncausalPolicy F G Q R w₂ :=
  map_add (noncausalGain F G Q R).toEuclideanLin w₁ w₂

theorem noncausalPolicy_sub (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (w₁ w₂ : EuclideanSpace ℝ n) :
    noncausalPolicy F G Q R (w₁ - w₂) =
      noncausalPolicy F G Q R w₁ - noncausalPolicy F G Q R w₂ :=
  map_sub (noncausalGain F G Q R).toEuclideanLin w₁ w₂

theorem noncausalPolicy_smul (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (c : ℝ) (w : EuclideanSpace ℝ n) :
    noncausalPolicy F G Q R (c • w) = c • noncausalPolicy F G Q R w :=
  map_smul (noncausalGain F G Q R).toEuclideanLin c w

/-- Ex-post regret `R(u, w) = J(u, w) - J(u^o(w), w)`. -/
noncomputable def exPostRegret (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (u : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) : ℝ :=
  lqCost F G Q R u w - lqCost F G Q R (noncausalPolicy F G Q R w) w

theorem exPostRegret_def (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (u : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    exPostRegret F G Q R u w =
      lqCost F G Q R u w - lqCost F G Q R (noncausalPolicy F G Q R w) w := rfl

@[simp, grind =]
theorem exPostRegret_self (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (w : EuclideanSpace ℝ n) :
    exPostRegret F G Q R (noncausalPolicy F G Q R w) w = 0 := sub_self _

/-- Dot-product completion of squares `exPostRegret F G Q R u w = (u - u^o(w)) ⬝ᵥ D (u - u^o(w))`
when `Q.PosSemidef` and `R.PosDef`. -/
theorem exPostRegret_eq_dotProduct {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (F : Matrix n m ℝ) (G : Matrix n n ℝ) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (u : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    exPostRegret F G Q R u w =
      (u - noncausalPolicy F G Q R w).ofLp ⬝ᵥ
        (regretWeight F Q R *ᵥ (u - noncausalPolicy F G Q R w).ofLp) := by
  let u₀ := (noncausalPolicy F G Q R w).ofLp
  let d := (u - noncausalPolicy F G Q R w).ofLp
  let x₀ := F *ᵥ u₀ + G *ᵥ w.ofLp
  have hu : u.ofLp = u₀ + d := by ext j; simp [u₀, d]
  have hx : F *ᵥ u.ofLp + G *ᵥ w.ofLp = x₀ + F *ᵥ d := by
    rw [hu, Matrix.mulVec_add]; dsimp [x₀]; abel
  have hQsymm : Qᵀ = Q := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
  have hRsymm : Rᵀ = R := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian
  have hQcomm' : (F *ᵥ d) ⬝ᵥ (Q *ᵥ x₀) = d ⬝ᵥ ((Fᵀ * Q) *ᵥ x₀) := by
    rw [mulVec_dotProduct_eq_transpose_mulVec, Matrix.mulVec_mulVec]
  have hQcomm : x₀ ⬝ᵥ (Q *ᵥ (F *ᵥ d)) = d ⬝ᵥ ((Fᵀ * Q) *ᵥ x₀) := by
    rw [dotProduct_comm, mulVec_dotProduct_eq_transpose_mulVec, hQsymm, hQcomm']
  have hQquad : (F *ᵥ d) ⬝ᵥ (Q *ᵥ (F *ᵥ d)) = d ⬝ᵥ ((Fᵀ * Q * F) *ᵥ d) := by
    rw [mulVec_dotProduct_eq_transpose_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hRcomm : u₀ ⬝ᵥ (R *ᵥ d) = d ⬝ᵥ (R *ᵥ u₀) := by
    rw [dotProduct_comm, mulVec_dotProduct_eq_transpose_mulVec, hRsymm]
  have hgrad : (Fᵀ * Q) *ᵥ x₀ + R *ᵥ u₀ = 0 := by
    have h1 : (Fᵀ * Q) *ᵥ x₀ + R *ᵥ u₀ =
        regretWeight F Q R *ᵥ u₀ + (Fᵀ * Q * G) *ᵥ w.ofLp := by
      dsimp [x₀]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, regretWeight_def,
        Matrix.add_mulVec]; abel
    rw [h1]; dsimp [u₀]
    rw [ofLp_noncausalPolicy, Matrix.mulVec_mulVec, regretWeight_mul_noncausalGain F G hQ hR,
      Matrix.neg_mulVec, neg_add_cancel]
  rw [exPostRegret_def, lqCost_eq_dotProduct, lqCost_eq_dotProduct]
  change (F *ᵥ u.ofLp + G *ᵥ w.ofLp) ⬝ᵥ (Q *ᵥ (F *ᵥ u.ofLp + G *ᵥ w.ofLp)) +
      u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) - (x₀ ⬝ᵥ (Q *ᵥ x₀) + u₀ ⬝ᵥ (R *ᵥ u₀)) =
    d ⬝ᵥ (regretWeight F Q R *ᵥ d)
  rw [hx, hu, Matrix.mulVec_add Q, Matrix.mulVec_add R]
  simp only [add_dotProduct, dotProduct_add]
  rw [hQcomm, hQcomm', hQquad, hRcomm]
  have hlin : d ⬝ᵥ ((Fᵀ * Q) *ᵥ x₀) + d ⬝ᵥ (R *ᵥ u₀) = 0 := by
    rw [← dotProduct_add, hgrad, dotProduct_zero]
  have hD : d ⬝ᵥ (regretWeight F Q R *ᵥ d) = d ⬝ᵥ (R *ᵥ d) + d ⬝ᵥ ((Fᵀ * Q * F) *ᵥ d) := by
    rw [regretWeight_def, Matrix.add_mulVec, dotProduct_add]
  rw [hD]; linarith

/-- Euclidean inner-product completion of squares
`exPostRegret F G Q R u w = ⟪u - u^o(w), D (u - u^o(w))⟫_ℝ` for `Q.PosSemidef` and `R.PosDef`. -/
theorem exPostRegret_eq_inner {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (F : Matrix n m ℝ) (G : Matrix n n ℝ) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (u : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    exPostRegret F G Q R u w =
      ⟪u - noncausalPolicy F G Q R w,
        (regretWeight F Q R).toEuclideanLin (u - noncausalPolicy F G Q R w)⟫_ℝ := by
  rw [exPostRegret_eq_dotProduct F G hQ hR u w, real_inner_toEuclideanLin_eq_dotProduct]

/-- Nonnegativity `0 ≤ exPostRegret F G Q R u w` for `Q.PosSemidef` and `R.PosDef`. -/
theorem exPostRegret_nonneg {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (F : Matrix n m ℝ) (G : Matrix n n ℝ) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (u : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    0 ≤ exPostRegret F G Q R u w := by
  rw [exPostRegret_eq_dotProduct F G hQ hR]
  simpa using (posDef_regretWeight F hQ hR).posSemidef.dotProduct_mulVec_nonneg
    (u - noncausalPolicy F G Q R w).ofLp

/-- Zero-regret characterization `exPostRegret F G Q R u w = 0 ↔ u = noncausalPolicy F G Q R w`. -/
theorem exPostRegret_eq_zero_iff {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (F : Matrix n m ℝ) (G : Matrix n n ℝ) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (u : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    exPostRegret F G Q R u w = 0 ↔ u = noncausalPolicy F G Q R w := by
  have hD : (regretWeight F Q R).PosDef := posDef_regretWeight F hQ hR
  constructor
  · intro hzero; by_contra hne
    have hd : (u - noncausalPolicy F G Q R w).ofLp ≠ 0 := fun h0 ↦
      hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
    have hpos : 0 < exPostRegret F G Q R u w := by
      rw [exPostRegret_eq_dotProduct F G hQ hR]; simpa using hD.dotProduct_mulVec_pos hd
    exact ne_of_gt hpos hzero
  · rintro rfl; exact exPostRegret_self F G Q R w

/-- Strict positivity `0 < exPostRegret F G Q R u w ↔ u ≠ noncausalPolicy F G Q R w`. -/
theorem exPostRegret_pos_iff {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (F : Matrix n m ℝ) (G : Matrix n n ℝ) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (u : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    0 < exPostRegret F G Q R u w ↔ u ≠ noncausalPolicy F G Q R w := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, exPostRegret_eq_zero_iff F G hQ hR]
  exact and_iff_right (exPostRegret_nonneg F G hQ hR u w)

/-- Global optimality of `noncausalPolicy F G Q R w` over all inputs `u`. -/
theorem isLeast_range_lqCost {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (F : Matrix n m ℝ) (G : Matrix n n ℝ) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (w : EuclideanSpace ℝ n) :
    IsLeast (Set.range fun u ↦ lqCost F G Q R u w)
      (lqCost F G Q R (noncausalPolicy F G Q R w) w) := by
  refine ⟨⟨noncausalPolicy F G Q R w, rfl⟩, ?_⟩
  rintro _ ⟨u, rfl⟩; exact sub_nonneg.mp (exPostRegret_nonneg F G hQ hR u w)

/-- Unique global minimizer characterization of `noncausalPolicy F G Q R w`. -/
theorem isMinOn_univ_lqCost_iff {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (F : Matrix n m ℝ) (G : Matrix n n ℝ) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (w : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    IsMinOn (fun u' ↦ lqCost F G Q R u' w) Set.univ u ↔ u = noncausalPolicy F G Q R w := by
  constructor
  · intro hmin
    have hzero : exPostRegret F G Q R u w = 0 :=
      le_antisymm (sub_nonpos.mpr (hmin (Set.mem_univ _))) (exPostRegret_nonneg F G hQ hR u w)
    exact (exPostRegret_eq_zero_iff F G hQ hR u w).mp hzero
  · rintro rfl u' _; exact sub_nonneg.mp (exPostRegret_nonneg F G hQ hR u' w)

/-- Ex-post regret of an affine policy `affinePolicy K v`. -/
theorem exPostRegret_affinePolicy {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (F : Matrix n m ℝ) (G : Matrix n n ℝ) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (K : Matrix m n ℝ) (v : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    exPostRegret F G Q R (affinePolicy K v w) w =
      ⟪(K - noncausalGain F G Q R).toEuclideanLin w + v,
        (regretWeight F Q R).toEuclideanLin
          ((K - noncausalGain F G Q R).toEuclideanLin w + v)⟫_ℝ := by
  rw [exPostRegret_eq_inner F G hQ hR]
  have hdiff : affinePolicy K v w - noncausalPolicy F G Q R w =
      (K - noncausalGain F G Q R).toEuclideanLin w + v := by
    apply WithLp.ofLp_injective 2
    change (K *ᵥ w.ofLp + v.ofLp) - noncausalGain F G Q R *ᵥ w.ofLp =
      (K - noncausalGain F G Q R) *ᵥ w.ofLp + v.ofLp
    rw [Matrix.sub_mulVec, add_sub_right_comm]
  rw [hdiff]

/-- Ex-post regret of a linear policy `K.toEuclideanLin w` via `regretMatrix`. -/
theorem exPostRegret_linearPolicy {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (F : Matrix n m ℝ) (G : Matrix n n ℝ) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (K : Matrix m n ℝ) (w : EuclideanSpace ℝ n) :
    exPostRegret F G Q R (K.toEuclideanLin w) w =
      ⟪w, (regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K).toEuclideanLin w⟫_ℝ := by
  rw [exPostRegret_eq_dotProduct F G hQ hR, real_inner_toEuclideanLin_eq_dotProduct,
    regretMatrix_def]
  have hdiff : (K.toEuclideanLin w - noncausalPolicy F G Q R w).ofLp =
      (K - noncausalGain F G Q R) *ᵥ w.ofLp := (Matrix.sub_mulVec K _ w.ofLp).symm
  rw [hdiff, mulVec_dotProduct_eq_transpose_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

end QuadraticCostAndRegret

/-! ### Concrete Multi-Stage Non-Vacuity Verification -/

section NonVacuity

private lemma posDef_one_real {ι : Type*} [Finite ι] [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).PosDef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  rw [Matrix.one_mulVec, star_trivial, dotProduct]
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i))

/-- Concrete coupled two-stage (`T = 2`), two-state (`n_x = 2`), single-input (`n_u = 1`) LTV
benchmark jointly instantiating causal disturbance-feedback rollout, state-feedback equivalence,
and positive definite regret completion of squares. -/
theorem horizonTwo_coupledLtv_nonvacuity :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ)
      (Q : Matrix (StateTrajIdx 2 2) (StateTrajIdx 2 2) ℝ)
      (R : Matrix (InputTrajIdx 2 1) (InputTrajIdx 2 1) ℝ)
      (K : Matrix (InputTrajIdx 2 1) (StateTrajIdx 2 2) ℝ)
      (v : EuclideanSpace ℝ (InputTrajIdx 2 1))
      (x₀ : Fin 2 → ℝ) (w : Fin 2 → Fin 2 → ℝ),
      Q.PosSemidef ∧ R.PosDef ∧ K ∈ causalGainSubspace 2 2 1 ∧ K ≠ 0 ∧
      stateFeedbackGain A B K ∈ causalGainSubspace 2 2 1 ∧
      affinePolicy (stateFeedbackGain A B K) (stateFeedbackOffset A B K v)
          ((inputTrajMatrix A B).toEuclideanLin (affinePolicy K v (stackDisturbance x₀ w)) +
            (disturbanceTrajMatrix A).toEuclideanLin (stackDisturbance x₀ w)) =
        affinePolicy K v (stackDisturbance x₀ w) ∧
      0 ≤ exPostRegret (inputTrajMatrix A B) (disturbanceTrajMatrix A) Q R
        (affinePolicy K v (stackDisturbance x₀ w)) (stackDisturbance x₀ w) := by
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ Matrix.of fun i j ↦ if i = j then (1 : ℝ) else if i.1 < j.1 then (t.1 + 1 : ℝ) else 0
  let B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun i _ ↦ (i.1 + 1 : ℝ)
  let Q : Matrix (StateTrajIdx 2 2) (StateTrajIdx 2 2) ℝ := 1
  let R : Matrix (InputTrajIdx 2 1) (InputTrajIdx 2 1) ℝ := 1
  let K : Matrix (InputTrajIdx 2 1) (StateTrajIdx 2 2) ℝ :=
    Matrix.of fun p q ↦ if p.1.1 < q.1.1 then 0 else 1
  let v : EuclideanSpace ℝ (InputTrajIdx 2 1) := WithLp.toLp 2 (fun p ↦ (p.1.1 + 1 : ℝ))
  let x₀ : Fin 2 → ℝ := fun i ↦ (i.1 + 1 : ℝ)
  let w : Fin 2 → Fin 2 → ℝ := fun t i ↦ (t.1 + i.1 : ℝ)
  have hQ : Q.PosSemidef := posDef_one_real.posSemidef
  have hR : R.PosDef := posDef_one_real
  have hK : K ∈ causalGainSubspace 2 2 1 := fun p q hpq ↦ by simp [K, hpq]
  have hKne : K ≠ 0 := fun h0 ↦ by
    have h10 : K ((0 : Fin 2), (0 : Fin 1)) ((0 : Fin 3), (0 : Fin 2)) = 0 := by simp [h0]
    simp [K] at h10
  exact ⟨A, B, Q, R, K, v, x₀, w, hQ, hR, hK, hKne,
    stateFeedbackGain_mem_causalGainSubspace A B hK,
    affinePolicy_stateFeedback_closedLoop A B hK v (stackDisturbance x₀ w),
    exPostRegret_nonneg (inputTrajMatrix A B) (disturbanceTrajMatrix A) hQ hR
      (affinePolicy K v (stackDisturbance x₀ w)) (stackDisturbance x₀ w)⟩

end NonVacuity

end Papers.arxiv_2512_10906
