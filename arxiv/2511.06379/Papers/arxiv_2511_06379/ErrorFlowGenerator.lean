module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, John Paul Strachan, Christian
   Ebenbauer, "A Poisson Jump-driven SDE Approach to Distributed Gradient Descent with Sparse
   Communication", arXiv:2511.06379 (v1), https://arxiv.org/abs/2511.06379v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticDifferentialEquation.PoissonJumpLyapunov
public import Papers.arxiv_2511_06379.ErrorFlowConjugation

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lyapunov Regularity and Infinitesimal Generator Expansion

This module establishes $C^1$ regularity, exact Fréchet derivative formulas, and linear/quadratic
growth bounds for $V(s) = \|s\|^2$ on `DistGDState ι d`, and proves the exact generator expansion
`multiPoissonJumpGenerator_lyapunov_norm_sq_eq` decomposing
`ProbabilityTheory.multiPoissonJumpGenerator` into `W1Term` through `W7Term` (Step 2 of
`thm:pes-ms` in Weber, Strachan, and Ebenbauer, `arXiv:2511.06379v1`).

## Main declarations

- `Papers.arxiv_2511_06379.contDiff_norm_sq_distGDState`, `fderiv_norm_sq_distGDState`,
  `fderiv_norm_sq_distGDState_apply`, `norm_fderiv_norm_sq_distGDState_le`, and
  `abs_norm_sq_distGDState_le`: smoothness and growth bounds for $V(s) = \|s\|^2$.
- `Papers.arxiv_2511_06379.W1Term`, `W2Term`, `W3Term`, `W4Term`, `W5Term`, `W6Term`, and
  `W7Term`: constituent terms of the expanded infinitesimal generator.
- `Papers.arxiv_2511_06379.multiPoissonJumpGenerator_lyapunov_norm_sq_eq`: exact generator
  decomposition (`eqn:proof_LV_expanded_exact`).

## Source correspondence

`src/statements/thm.pes-ms.proof.tex` (`arXiv:2511.06379v1`,
Step 2, `eqn:proof_LV_expanded_exact`, and `eqn:infinitesimal-generator:W7`).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2511_06379

/-! ### Lyapunov Regularity and Generator Expansion (`thm:pes-ms`, Step 2) -/

section GeneratorExpansion

/-- $C^1$ smoothness of $V(s) = \|s\|^2$ on `DistGDState ι d`. -/
theorem contDiff_norm_sq_distGDState {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} :
    ContDiff ℝ 1 (fun s : DistGDState ι d ↦ ‖s‖ ^ 2) :=
  contDiff_norm_sq ℝ

/-- Exact Fréchet derivative of $V(s) = \|s\|^2$ on `DistGDState ι d`. -/
theorem fderiv_norm_sq_distGDState {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (s : DistGDState ι d) :
    fderiv ℝ (fun x : DistGDState ι d ↦ ‖x‖ ^ 2) s = (2 : ℝ) • innerSL ℝ s := by
  rw [fderiv_norm_sq_apply s, ← Nat.cast_smul_eq_nsmul ℝ 2 (innerSL ℝ s)]
  norm_num

theorem fderiv_norm_sq_distGDState_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} (s v : DistGDState ι d) :
    fderiv ℝ (fun x : DistGDState ι d ↦ ‖x‖ ^ 2) s v = 2 * ⟪s, v⟫_ℝ := by
  rw [fderiv_norm_sq_distGDState s]
  simp [smul_eq_mul]

/-- Linear-growth gradient bound `‖fderiv ℝ (fun s ↦ ‖s‖ ^ 2) s‖ ≤ (2 : ℝ≥0) * (1 + ‖s‖)`. -/
theorem norm_fderiv_norm_sq_distGDState_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (s : DistGDState ι d) :
    ‖fderiv ℝ (fun x : DistGDState ι d ↦ ‖x‖ ^ 2) s‖ ≤ (2 : ℝ≥0) * (1 + ‖s‖) := by
  rw [fderiv_norm_sq_distGDState s, norm_smul, Real.norm_of_nonneg (by positivity),
    innerSL_apply_norm]
  norm_cast
  nlinarith [norm_nonneg s]

/-- Quadratic-growth bound `|‖s‖ ^ 2| ≤ (1 : ℝ≥0) * (1 + ‖s‖ ^ 2)`. -/
theorem abs_norm_sq_distGDState_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (s : DistGDState ι d) :
    |‖s‖ ^ 2| ≤ (1 : ℝ≥0) * (1 + ‖s‖ ^ 2) := by
  rw [abs_of_nonneg (sq_nonneg ‖s‖)]
  norm_cast
  linarith

private lemma inner_distGDState {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (s₁ s₂ : DistGDState ι d) :
    ⟪s₁, s₂⟫_ℝ =
      (∑ i : ι, primalPart s₁ i ⬝ᵥ primalPart s₂ i) +
        (∑ e : CommEdge ι, copyPart s₁ e ⬝ᵥ copyPart s₂ e) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Finset.sum_sigma']
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [primalPart_apply, primalPart_apply]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [copyPart_apply, copyPart_apply]

/-- Term $W_1(s) := -2 \tilde{x}^\top Q \tilde{x}$ (`eqn:proof_LV_expanded_exact`). -/
def W1Term {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (s : DistGDState ι d) : ℝ :=
  -2 * ((fun p : AgentCoord ι d ↦ primalPart s p.1 p.2) ⬝ᵥ
    Q *ᵥ (fun p : AgentCoord ι d ↦ primalPart s p.1 p.2))

theorem W1Term_def {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (s : DistGDState ι d) :
    W1Term Q s = -2 * ((fun p : AgentCoord ι d ↦ primalPart s p.1 p.2) ⬝ᵥ
      Q *ᵥ (fun p : AgentCoord ι d ↦ primalPart s p.1 p.2)) := by unfold W1Term; rfl

theorem W1Term_apply {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (s : DistGDState ι d) :
    W1Term Q s = -2 * ((fun p : AgentCoord ι d ↦ primalPart s p.1 p.2) ⬝ᵥ
      Q *ᵥ (fun p : AgentCoord ι d ↦ primalPart s p.1 p.2)) := by unfold W1Term; rfl

/-- Term $W_2(s) := \sum_{e=(j,i)} e_{(j,i)}^\top Q_{ji} \tilde{x}_i$
(`eqn:proof_LV_expanded_exact`). -/
def W2Term {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (s : DistGDState ι d) : ℝ :=
  ∑ e : CommEdge ι, copyPart s e ⬝ᵥ (QBlock Q e.1.1 e.1.2 *ᵥ primalPart s e.1.2)

theorem W2Term_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (s : DistGDState ι d) :
    W2Term Q s =
      ∑ e : CommEdge ι, copyPart s e ⬝ᵥ (QBlock Q e.1.1 e.1.2 *ᵥ primalPart s e.1.2) := by
  unfold W2Term; rfl

theorem W2Term_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (s : DistGDState ι d) :
    W2Term Q s =
      ∑ e : CommEdge ι, copyPart s e ⬝ᵥ (QBlock Q e.1.1 e.1.2 *ᵥ primalPart s e.1.2) := by
  unfold W2Term; rfl

/-- Term $W_3(s) := 2 \sum_{e_1=(j,i)} \sum_{e_2=(k,j)} e_{(j,i)}^\top Q_{jk} e_{(k,j)}$
(`eqn:proof_LV_expanded_exact`). -/
def W3Term {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (s : DistGDState ι d) : ℝ :=
  2 * ∑ e₁ : CommEdge ι, ∑ e₂ : CommEdge ι,
    if e₂.1.2 = e₁.1.1 then copyPart s e₁ ⬝ᵥ (QBlock Q e₁.1.1 e₂.1.1 *ᵥ copyPart s e₂) else 0

theorem W3Term_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (s : DistGDState ι d) :
    W3Term Q s = 2 * ∑ e₁ : CommEdge ι, ∑ e₂ : CommEdge ι,
      if e₂.1.2 = e₁.1.1 then copyPart s e₁ ⬝ᵥ (QBlock Q e₁.1.1 e₂.1.1 *ᵥ copyPart s e₂)
      else 0 := by unfold W3Term; rfl

theorem W3Term_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (s : DistGDState ι d) :
    W3Term Q s = 2 * ∑ e₁ : CommEdge ι, ∑ e₂ : CommEdge ι,
      if e₂.1.2 = e₁.1.1 then copyPart s e₁ ⬝ᵥ (QBlock Q e₁.1.1 e₂.1.1 *ᵥ copyPart s e₂)
      else 0 := by unfold W3Term; rfl

/-- Term $W_4(s) := -\sum_{e=(j,i)} e_{(j,i)}^\top \sum_k Q_{jk} \tilde{x}_k$
(`eqn:proof_LV_expanded_exact`). -/
def W4Term {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (s : DistGDState ι d) : ℝ :=
  - ∑ e : CommEdge ι, copyPart s e ⬝ᵥ ∑ k : ι, (QBlock Q e.1.1 k *ᵥ primalPart s k)

theorem W4Term_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (s : DistGDState ι d) :
    W4Term Q s =
      - ∑ e : CommEdge ι, copyPart s e ⬝ᵥ ∑ k : ι, (QBlock Q e.1.1 k *ᵥ primalPart s k) := by
  unfold W4Term; rfl

theorem W4Term_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (s : DistGDState ι d) :
    W4Term Q s =
      - ∑ e : CommEdge ι, copyPart s e ⬝ᵥ ∑ k : ι, (QBlock Q e.1.1 k *ᵥ primalPart s k) := by
  unfold W4Term; rfl

/-- Term $W_5(t, s) := -\sum_{e=(j,i)} a_e(t) e_{(j,i)}^\top \tilde{x}_j$
(`eqn:proof_LV_expanded_exact`). -/
def W5Term {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (s : DistGDState ι d) : ℝ :=
  - ∑ e : CommEdge ι, a e t * (copyPart s e ⬝ᵥ primalPart s e.1.1)

theorem W5Term_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (s : DistGDState ι d) :
    W5Term a t s = - ∑ e : CommEdge ι, a e t * (copyPart s e ⬝ᵥ primalPart s e.1.1) := by
  unfold W5Term; rfl

theorem W5Term_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (s : DistGDState ι d) :
    W5Term a t s = - ∑ e : CommEdge ι, a e t * (copyPart s e ⬝ᵥ primalPart s e.1.1) := by
  unfold W5Term; rfl

/-- Term $W_6(t, s) := \sum_{e=(j,i)} (2 a_e(t) - \lambda_e) \|e_{(j,i)}\|^2$
(`eqn:proof_LV_expanded_exact`). -/
def W6Term {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (a : CommEdge ι → ℝ → ℝ) (lam : CommEdge ι → ℝ≥0) (t : ℝ) (s : DistGDState ι d) : ℝ :=
  ∑ e : CommEdge ι, (2 * a e t - (lam e : ℝ)) * (copyPart s e ⬝ᵥ copyPart s e)

theorem W6Term_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (a : CommEdge ι → ℝ → ℝ) (lam : CommEdge ι → ℝ≥0) (t : ℝ) (s : DistGDState ι d) :
    W6Term a lam t s =
      ∑ e : CommEdge ι, (2 * a e t - (lam e : ℝ)) * (copyPart s e ⬝ᵥ copyPart s e) := by
  unfold W6Term; rfl

theorem W6Term_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (a : CommEdge ι → ℝ → ℝ) (lam : CommEdge ι → ℝ≥0) (t : ℝ) (s : DistGDState ι d) :
    W6Term a lam t s =
      ∑ e : CommEdge ι, (2 * a e t - (lam e : ℝ)) * (copyPart s e ⬝ᵥ copyPart s e) := by
  unfold W6Term; rfl

/-- Term $W_7(t, s) := -2 \sum_{e=(j,i)} a_e(t) e_{(j,i)}^\top y^*_j$
(`eqn:infinitesimal-generator:W7`). -/
def W7Term {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (s : DistGDState ι d) : ℝ :=
  -2 * ∑ e : CommEdge ι, a e t * (copyPart s e ⬝ᵥ qBlock (quadraticMinimizer Q q) e.1.1)

theorem W7Term_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (s : DistGDState ι d) :
    W7Term Q q a t s =
      -2 * ∑ e : CommEdge ι,
        a e t * (copyPart s e ⬝ᵥ qBlock (quadraticMinimizer Q q) e.1.1) := by
  unfold W7Term; rfl

theorem W7Term_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (s : DistGDState ι d) :
    W7Term Q q a t s =
      -2 * ∑ e : CommEdge ι,
        a e t * (copyPart s e ⬝ᵥ qBlock (quadraticMinimizer Q q) e.1.1) := by
  unfold W7Term; rfl

private def commEdgeEquivSigma {ι : Type*} : CommEdge ι ≃ (i : ι) × {j : ι // j ≠ i} where
  toFun e := ⟨e.1.2, ⟨e.1.1, e.2⟩⟩
  invFun p := ⟨(p.2.1, p.1), p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sum_commEdge_eq_sum_sum_ite {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid α] (F : CommEdge ι → α) :
    ∑ e : CommEdge ι, F e = ∑ i : ι, ∑ j : ι, if hj : j = i then 0 else F ⟨(j, i), hj⟩ := by
  refine (Fintype.sum_equiv commEdgeEquivSigma _
    (fun p : (i : ι) × {j : ι // j ≠ i} ↦ F ⟨(p.2.1, p.1), p.2.2⟩) (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ j : {j : ι // j ≠ i}, F ⟨(j.1, i), j.2⟩
      = ∑ j ∈ (Finset.univ.filter (fun j : ι ↦ j ≠ i)).attach,
          F ⟨(j.1, i), (Finset.mem_filter.mp j.2).2⟩ :=
          Fintype.sum_equiv (Equiv.subtypeEquivRight fun j ↦ by simp) _ _ (fun _ ↦ rfl)
    _ = ∑ j ∈ Finset.univ.filter (fun j : ι ↦ j ≠ i),
          if hj : j = i then 0 else F ⟨(j, i), hj⟩ := by
          rw [← Finset.sum_attach (s := Finset.univ.filter (fun j : ι ↦ j ≠ i))
            (f := fun j ↦ if hj : j = i then 0 else F ⟨(j, i), hj⟩)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hne : j.1 ≠ i := (Finset.mem_filter.mp j.2).2
          simp [hne]
    _ = ∑ j : ι, if hj : j = i then 0 else F ⟨(j, i), hj⟩ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j = i <;> simp [hj]

private lemma sum_commEdge_filter_snd_eq {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid α] (j : ι) (F : CommEdge ι → α) :
    (∑ e : CommEdge ι, if e.1.2 = j then F e else 0) =
      ∑ k : ι, if hk : k = j then 0 else F ⟨(k, j), hk⟩ := by
  rw [sum_commEdge_eq_sum_sum_ite (fun e ↦ if e.1.2 = j then F e else 0),
    Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k = j
    · simp [hk]
    · simp [hk]
  · intro i _ hne
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hk : k = i
      · simp [hk]
      · simp [hk, hne]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Exact generator expansion for `V(s) = ‖s‖ ^ 2` along `lyapunovDrift` and `lyapunovJump`
(`thm:pes-ms`, Step 2, `eqn:proof_LV_expanded_exact`). -/
theorem multiPoissonJumpGenerator_lyapunov_norm_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (hQ : Q.IsHermitian)
    (q : AgentCoord ι d → ℝ) (a : CommEdge ι → ℝ → ℝ) (lam : CommEdge ι → ℝ≥0)
    (t : ℝ) (s : DistGDState ι d) :
    ProbabilityTheory.multiPoissonJumpGenerator (lyapunovDrift Q q a)
        (fun e ↦ lyapunovJump e) lam (fun s ↦ ‖s‖ ^ 2) t s =
      W1Term Q s + 2 * W2Term Q s + W3Term Q s + 2 * W4Term Q s +
        2 * W5Term a t s + W6Term a lam t s + W7Term Q q a t s := by
  rw [ProbabilityTheory.multiPoissonJumpGenerator_def, fderiv_norm_sq_distGDState_apply]
  have hjump : (∑ e : CommEdge ι,
      (lam e : ℝ) * (‖s + lyapunovJump e t s‖ ^ 2 - ‖s‖ ^ 2)) =
      - ∑ e : CommEdge ι, (lam e : ℝ) * (copyPart s e ⬝ᵥ copyPart s e) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [norm_sq_distGDState (s + lyapunovJump e t s), norm_sq_distGDState s]
    have hp : (∑ i : ι, ∑ k : Fin (d i), (primalPart (s + lyapunovJump e t s) i k) ^ 2) =
        ∑ i : ι, ∑ k : Fin (d i), (primalPart s i k) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [primalPart_add, primalPart_lyapunovJump, Pi.add_apply, Pi.zero_apply, add_zero]
    have hc : (∑ e' : CommEdge ι, ∑ k : Fin (d e'.1.1),
          (copyPart (s + lyapunovJump e t s) e' k) ^ 2) -
        (∑ e' : CommEdge ι, ∑ k : Fin (d e'.1.1), (copyPart s e' k) ^ 2) =
        -(copyPart s e ⬝ᵥ copyPart s e) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e]
      · have he : copyPart (s + lyapunovJump e t s) e = 0 := by
          ext k
          rw [copyPart_add, copyPart_lyapunovJump]
          split_ifs with h
          · simp
          · exact absurd rfl h
        rw [he]
        simp [dotProduct, sq]
      · intro e' _ hne
        have he' : copyPart (s + lyapunovJump e t s) e' = copyPart s e' := by
          ext k
          rw [copyPart_add, copyPart_lyapunovJump]
          split_ifs with h
          · exact absurd h hne
          · simp
        rw [he']
        simp
      · intro he; exact absurd (Finset.mem_univ e) he
    have hdiff : (∑ i : ι, ∑ k : Fin (d i), (primalPart (s + lyapunovJump e t s) i k) ^ 2) +
          (∑ e' : CommEdge ι, ∑ k : Fin (d e'.1.1),
            (copyPart (s + lyapunovJump e t s) e' k) ^ 2) -
          ((∑ i : ι, ∑ k : Fin (d i), (primalPart s i k) ^ 2) +
            (∑ e' : CommEdge ι, ∑ k : Fin (d e'.1.1), (copyPart s e' k) ^ 2)) =
        -(copyPart s e ⬝ᵥ copyPart s e) := by linarith [hp, hc]
    rw [hdiff]; ring
  have hprimal : (∑ i : ι, primalPart s i ⬝ᵥ primalPart (lyapunovDrift Q q a t s) i) =
      -((fun p : AgentCoord ι d ↦ primalPart s p.1 p.2) ⬝ᵥ
          Q *ᵥ (fun p : AgentCoord ι d ↦ primalPart s p.1 p.2)) + W2Term Q s := by
    have h1 : (∑ i : ι, primalPart s i ⬝ᵥ ∑ j : ι, QBlock Q i j *ᵥ primalPart s j) =
        (fun p : AgentCoord ι d ↦ primalPart s p.1 p.2) ⬝ᵥ
          Q *ᵥ (fun p : AgentCoord ι d ↦ primalPart s p.1 p.2) := by
      rw [dotProduct, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [dotProduct, Matrix.mulVec, Finset.sum_apply, Finset.mul_sum, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun l _ ↦ ?_
      rw [QBlock_apply]
    have h2 : (∑ i : ι, primalPart s i ⬝ᵥ ∑ j : ι, if hj : j = i then 0 else
          QBlock Q i j *ᵥ copyPart s ⟨(j, i), hj⟩) = W2Term Q s := by
      have hs : (∑ i : ι, primalPart s i ⬝ᵥ ∑ j : ι, if hj : j = i then 0 else
            QBlock Q i j *ᵥ copyPart s ⟨(j, i), hj⟩) =
          ∑ i : ι, ∑ j : ι, if hj : j = i then 0 else
            primalPart s i ⬝ᵥ (QBlock Q i j *ᵥ copyPart s ⟨(j, i), hj⟩) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [dotProduct_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [hs, ← sum_commEdge_eq_sum_sum_ite
        (fun e ↦ primalPart s e.1.2 ⬝ᵥ (QBlock Q e.1.2 e.1.1 *ᵥ copyPart s e)), W2Term_def]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hsym : Q ⟨e.1.2, l⟩ ⟨e.1.1, k⟩ = Q ⟨e.1.1, k⟩ ⟨e.1.2, l⟩ := by
        simpa using congrArg (fun M : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ ↦
          M ⟨e.1.1, k⟩ ⟨e.1.2, l⟩) hQ.eq
      simp only [QBlock_apply, hsym]; ring
    have hsplit : (∑ i : ι, primalPart s i ⬝ᵥ primalPart (lyapunovDrift Q q a t s) i) =
        -(∑ i : ι, primalPart s i ⬝ᵥ ∑ j : ι, QBlock Q i j *ᵥ primalPart s j) +
          (∑ i : ι, primalPart s i ⬝ᵥ ∑ j : ι, if hj : j = i then 0 else
            QBlock Q i j *ᵥ copyPart s ⟨(j, i), hj⟩) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [primalPart_lyapunovDrift, dotProduct_add, dotProduct_neg]
    rw [hsplit, h1, h2]
  have hcopy : 2 * (∑ e : CommEdge ι, copyPart s e ⬝ᵥ copyPart (lyapunovDrift Q q a t s) e) =
      W3Term Q s + 2 * W4Term Q s + 2 * W5Term a t s +
        (∑ e : CommEdge ι, (2 * a e t) * (copyPart s e ⬝ᵥ copyPart s e)) +
        W7Term Q q a t s := by
    have hedge (e : CommEdge ι) : copyPart s e ⬝ᵥ copyPart (lyapunovDrift Q q a t s) e =
        -(copyPart s e ⬝ᵥ ∑ k : ι, QBlock Q e.1.1 k *ᵥ primalPart s k) +
          (copyPart s e ⬝ᵥ ∑ k : ι, if hk : k = e.1.1 then 0 else
            QBlock Q e.1.1 k *ᵥ copyPart s ⟨(k, e.1.1), hk⟩) -
          a e t * (copyPart s e ⬝ᵥ primalPart s e.1.1) +
          a e t * (copyPart s e ⬝ᵥ copyPart s e) -
          a e t * (copyPart s e ⬝ᵥ qBlock (quadraticMinimizer Q q) e.1.1) := by
      rw [copyPart_lyapunovDrift, dotProduct_sub, dotProduct_add, dotProduct_sub, dotProduct_add,
        dotProduct_neg, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
    have hsplit : (∑ e : CommEdge ι, copyPart s e ⬝ᵥ copyPart (lyapunovDrift Q q a t s) e) =
        W4Term Q s +
          (∑ e : CommEdge ι, copyPart s e ⬝ᵥ ∑ k : ι, if hk : k = e.1.1 then 0 else
            QBlock Q e.1.1 k *ᵥ copyPart s ⟨(k, e.1.1), hk⟩) +
          W5Term a t s +
          (∑ e : CommEdge ι, a e t * (copyPart s e ⬝ᵥ copyPart s e)) -
          (∑ e : CommEdge ι,
            a e t * (copyPart s e ⬝ᵥ qBlock (quadraticMinimizer Q q) e.1.1)) := by
      simp only [hedge, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      rw [W4Term_def, W5Term_def]
      ring
    have hw3 : 2 * (∑ e : CommEdge ι, copyPart s e ⬝ᵥ ∑ k : ι, if hk : k = e.1.1 then 0 else
          QBlock Q e.1.1 k *ᵥ copyPart s ⟨(k, e.1.1), hk⟩) = W3Term Q s := by
      rw [W3Term_def]
      congr 1
      refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
      have hite : (copyPart s e₁ ⬝ᵥ ∑ k : ι, if hk : k = e₁.1.1 then 0 else
            QBlock Q e₁.1.1 k *ᵥ copyPart s ⟨(k, e₁.1.1), hk⟩) =
          ∑ k : ι, if hk : k = e₁.1.1 then 0 else
            copyPart s e₁ ⬝ᵥ (QBlock Q e₁.1.1 k *ᵥ copyPart s ⟨(k, e₁.1.1), hk⟩) := by
        rw [dotProduct_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
      rw [hite, ← sum_commEdge_filter_snd_eq e₁.1.1
        (fun e₂ ↦ copyPart s e₁ ⬝ᵥ (QBlock Q e₁.1.1 e₂.1.1 *ᵥ copyPart s e₂))]
    have h2a : 2 * (∑ e : CommEdge ι, a e t * (copyPart s e ⬝ᵥ copyPart s e)) =
        ∑ e : CommEdge ι, (2 * a e t) * (copyPart s e ⬝ᵥ copyPart s e) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hsplit, mul_sub, mul_add, mul_add, mul_add, hw3, h2a, W7Term_def]; ring
  rw [inner_distGDState, mul_add, hprimal, hcopy, hjump]
  have hw6 : (∑ e : CommEdge ι, (2 * a e t) * (copyPart s e ⬝ᵥ copyPart s e)) +
      (-∑ e : CommEdge ι, (lam e : ℝ) * (copyPart s e ⬝ᵥ copyPart s e)) = W6Term a lam t s := by
    rw [W6Term_def, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  rw [W1Term_def]
  linarith [hw6]

end GeneratorExpansion

end Papers.arxiv_2511_06379
