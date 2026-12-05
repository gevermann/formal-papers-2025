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

public import PaperLib.Probability.StochasticDifferentialEquation.PoissonJumpFlow
public import Papers.arxiv_2511_06379.DistributedGradientFlow

/-!
# Sample-Path Flows, Coordinate Equivalence Continuity, and Global Regularity

This module defines the sample-path Poisson-jump SDE solution flows `distGDFlow`,
`distGDErrorFlow`, and `lyapunovErrorFlow`, constructs the continuous linear equivalence
`errorToLyapunovCLE` on `DistGDState ι d`, and proves joint continuity, uniform spatial Lipschitz
bounds, and baseline norm bounds for `distGDJump`, `lyapunovJump`, `distGDErrorDrift`, and
`distGDDrift` (Steps 1–2 preliminaries of `thm:pes-ms` in Weber, Strachan, and Ebenbauer,
`arXiv:2511.06379v1`).

## Main declarations

- `Papers.arxiv_2511_06379.distGDFlow`, `distGDErrorFlow`, `lyapunovErrorFlow`, and
  `errorToLyapunovCLE`: sample-path solution flows and continuous coordinate equivalence.
- `Papers.arxiv_2511_06379.continuous_distGDJump`, `lipschitz_distGDJump`,
  `norm_distGDJump_zero_le`, `continuous_lyapunovJump`, `lipschitz_lyapunovJump`, and
  `norm_lyapunovJump_zero_le`: continuity and global bounds for the jump maps.
- `Papers.arxiv_2511_06379.continuous_distGDErrorDrift`, `lipschitz_distGDErrorDrift`,
  `norm_distGDErrorDrift_zero_le`, `continuous_distGDDrift`, `lipschitz_distGDDrift`, and
  `norm_distGDDrift_zero_le`: continuity and global bounds for the drift fields.

## Source correspondence

`src/statements/thm.pes-ms.proof.tex` (`arXiv:2511.06379v1`,
`def:distributed-gd-flow`, `lemma:distributed-error-dynamics`, and Step 1 of `thm:pes-ms`).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2511_06379

/-! ### Solution Flows and Coordinate Equivalence Continuity -/

section FlowsAndCLE

/-- Sample-path solution flow of the distributed gradient descent Poisson-jump SDE
(`def:distributed-gd-flow`). -/
def distGDFlow {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (N : CommEdge ι → ℝ≥0 → Ω → ℕ)
    (t₀ : ℝ≥0) (s₀ : DistGDState ι d) (t : ℝ≥0) (ω : Ω) : DistGDState ι d :=
  ProbabilityTheory.multiPoissonJumpSDEFlow (distGDDrift Q q a) (fun e ↦ distGDJump e) N
    t₀ s₀ t ω

theorem distGDFlow_def {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (N : CommEdge ι → ℝ≥0 → Ω → ℕ)
    (t₀ : ℝ≥0) (s₀ : DistGDState ι d) (t : ℝ≥0) (ω : Ω) :
    distGDFlow Q q a N t₀ s₀ t ω =
      ProbabilityTheory.multiPoissonJumpSDEFlow (distGDDrift Q q a) (fun e ↦ distGDJump e) N
        t₀ s₀ t ω := by unfold distGDFlow; rfl

@[simp] theorem distGDFlow_self {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (N : CommEdge ι → ℝ≥0 → Ω → ℕ)
    (t₀ : ℝ≥0) (s₀ : DistGDState ι d) (ω : Ω) :
    distGDFlow Q q a N t₀ s₀ t₀ ω = s₀ := by
  rw [distGDFlow_def]
  exact ProbabilityTheory.multiPoissonJumpSDEFlow_self _ _ _ t₀ s₀ ω

/-- Sample-path solution flow of the shifted error Poisson-jump SDE
(`lemma:distributed-error-dynamics`). -/
def distGDErrorFlow {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (N : CommEdge ι → ℝ≥0 → Ω → ℕ)
    (t₀ : ℝ≥0) (sErr₀ : DistGDState ι d) (t : ℝ≥0) (ω : Ω) : DistGDState ι d :=
  ProbabilityTheory.multiPoissonJumpSDEFlow (distGDErrorDrift Q q a)
    (fun e ↦ distGDErrorJump e) N t₀ sErr₀ t ω

theorem distGDErrorFlow_def {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (N : CommEdge ι → ℝ≥0 → Ω → ℕ)
    (t₀ : ℝ≥0) (sErr₀ : DistGDState ι d) (t : ℝ≥0) (ω : Ω) :
    distGDErrorFlow Q q a N t₀ sErr₀ t ω =
      ProbabilityTheory.multiPoissonJumpSDEFlow (distGDErrorDrift Q q a)
        (fun e ↦ distGDErrorJump e) N t₀ sErr₀ t ω := by unfold distGDErrorFlow; rfl

@[simp] theorem distGDErrorFlow_self {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (N : CommEdge ι → ℝ≥0 → Ω → ℕ)
    (t₀ : ℝ≥0) (sErr₀ : DistGDState ι d) (ω : Ω) :
    distGDErrorFlow Q q a N t₀ sErr₀ t₀ ω = sErr₀ := by
  rw [distGDErrorFlow_def]
  exact ProbabilityTheory.multiPoissonJumpSDEFlow_self _ _ _ t₀ sErr₀ ω

/-- Sample-path solution flow of the distributed error dynamics in Lyapunov coordinates
(`thm:pes-ms`, Step 1). -/
def lyapunovErrorFlow {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (N : CommEdge ι → ℝ≥0 → Ω → ℕ)
    (t₀ : ℝ≥0) (s₀ : DistGDState ι d) (t : ℝ≥0) (ω : Ω) : DistGDState ι d :=
  ProbabilityTheory.multiPoissonJumpSDEFlow (lyapunovDrift Q q a) (fun e ↦ lyapunovJump e) N
    t₀ s₀ t ω

theorem lyapunovErrorFlow_def {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (N : CommEdge ι → ℝ≥0 → Ω → ℕ)
    (t₀ : ℝ≥0) (s₀ : DistGDState ι d) (t : ℝ≥0) (ω : Ω) :
    lyapunovErrorFlow Q q a N t₀ s₀ t ω =
      ProbabilityTheory.multiPoissonJumpSDEFlow (lyapunovDrift Q q a) (fun e ↦ lyapunovJump e) N
        t₀ s₀ t ω := by unfold lyapunovErrorFlow; rfl

@[simp] theorem lyapunovErrorFlow_self {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (N : CommEdge ι → ℝ≥0 → Ω → ℕ)
    (t₀ : ℝ≥0) (s₀ : DistGDState ι d) (ω : Ω) :
    lyapunovErrorFlow Q q a N t₀ s₀ t₀ ω = s₀ := by
  rw [lyapunovErrorFlow_def]
  exact ProbabilityTheory.multiPoissonJumpSDEFlow_self _ _ _ t₀ s₀ ω

/-- Continuous linear equivalence realizing `errorToLyapunovEquiv` on `DistGDState ι d`. -/
def errorToLyapunovCLE {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} :
    DistGDState ι d ≃L[ℝ] DistGDState ι d :=
  let C : ℝ := Real.sqrt (2 * (Fintype.card ι : ℝ) + 2)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hsqC : C ^ 2 = 2 * (Fintype.card ι : ℝ) + 2 := Real.sq_sqrt (by positivity)
  { errorToLyapunovEquiv with
    continuous_toFun := AddMonoidHomClass.continuous_of_bound errorToLyapunovEquiv C fun s ↦ by
      have hle := norm_sq_errorToLyapunovEquiv_le s
      rw [← hsqC, ← mul_pow] at hle
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hle
    continuous_invFun :=
      AddMonoidHomClass.continuous_of_bound errorToLyapunovEquiv.symm C fun s ↦ by
        have hle := norm_sq_symm_errorToLyapunovEquiv_le s
        rw [← hsqC, ← mul_pow] at hle
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hle }

@[simp] theorem errorToLyapunovCLE_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (s : DistGDState ι d) :
    errorToLyapunovCLE s = errorToLyapunovEquiv s := by unfold errorToLyapunovCLE; rfl

@[simp] theorem errorToLyapunovCLE_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (s : DistGDState ι d) :
    errorToLyapunovCLE.symm s = errorToLyapunovEquiv.symm s := by unfold errorToLyapunovCLE; rfl

end FlowsAndCLE

/-! ### Global Continuity, Lipschitz, and Baseline Bounds -/

section Regularity

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_distGDState_of_parts {α ι : Type*} [TopologicalSpace α] {d : ι → ℕ}
    {F : α → DistGDState ι d}
    (hprimal : ∀ i k, Continuous (fun p ↦ primalPart (F p) i k))
    (hcopy : ∀ e k, Continuous (fun p ↦ copyPart (F p) e k)) :
    Continuous F := by
  have heq : F = WithLp.toLp 2 ∘ fun p : α ↦
      Sum.elim (fun c : AgentCoord ι d ↦ primalPart (F p) c.1 c.2)
        (fun c : CopyCoord ι d ↦ copyPart (F p) c.1 c.2) := by
    ext p (⟨i, k⟩ | ⟨e, k⟩)
    · rw [Function.comp_apply, ← primalPart_apply (F p) i k]; rfl
    · rw [Function.comp_apply, ← copyPart_apply (F p) e k]; rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2
    (fun _ : AgentCoord ι d ⊕ CopyCoord ι d ↦ ℝ)).comp (continuous_pi_iff.mpr ?_)
  rintro (⟨i, k⟩ | ⟨e, k⟩)
  · exact hprimal i k
  · exact hcopy e k

/-- Joint continuity of `distGDJump e` in `(t, s)`. -/
theorem continuous_distGDJump {ι : Type*} [DecidableEq ι] {d : ι → ℕ} (e : CommEdge ι) :
    Continuous (Function.uncurry (distGDJump (d := d) e)) := by
  refine continuous_distGDState_of_parts
    (fun _ _ ↦ by
      dsimp only [Function.uncurry]
      simp_rw [primalPart_distGDJump]
      exact continuous_const)
    (fun e' k ↦ ?_)
  dsimp only [Function.uncurry]
  simp_rw [copyPart_distGDJump]
  split_ifs with h
  · subst h
    simp only [Pi.sub_apply, primalPart_apply, copyPart_apply]
    have hcoord (x : AgentCoord ι d ⊕ CopyCoord ι d) :
        Continuous (fun p : ℝ × DistGDState ι d ↦ p.2.ofLp x) :=
      (PiLp.continuous_apply 2 (fun _ : AgentCoord ι d ⊕ CopyCoord ι d ↦ ℝ) x).comp continuous_snd
    exact (hcoord (Sum.inl ⟨e'.1.1, k⟩)).sub (hcoord (Sum.inr ⟨e', k⟩))
  · exact continuous_const

private lemma distGDJump_sub {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (e : CommEdge ι) (t : ℝ) (s₁ s₂ : DistGDState ι d) :
    distGDJump e t s₁ - distGDJump e t s₂ = distGDJump e t (s₁ - s₂) := by
  refine distGDState_ext (fun i ↦ by simp) (fun e' ↦ ?_)
  simp only [copyPart_sub, copyPart_distGDJump]
  split_ifs with h
  · subst h; ext k; simp only [primalPart_sub, Pi.sub_apply]; ring
  · simp

private lemma norm_distGDJump_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (e : CommEdge ι) (t : ℝ) (s : DistGDState ι d) :
    ‖distGDJump e t s‖ ≤ (2 : ℝ≥0) * ‖s‖ := by
  have hsq : ‖distGDJump e t s‖ ^ 2 ≤ ((2 : ℝ) * ‖s‖) ^ 2 := by
    rw [mul_pow, norm_sq_distGDState, norm_sq_distGDState]
    have hprimal : (∑ i : ι, ∑ k : Fin (d i), (primalPart (distGDJump e t s) i k) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [primalPart_distGDJump]; simp
    have hcopy : (∑ e' : CommEdge ι, ∑ k : Fin (d e'.1.1),
        (copyPart (distGDJump e t s) e' k) ^ 2) =
        ∑ k : Fin (d e.1.1), (primalPart s e.1.1 k - copyPart s e k) ^ 2 := by
      rw [Finset.sum_eq_single e]
      · rw [copyPart_distGDJump]; simp
      · intro e' _ hne
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [copyPart_distGDJump, dite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; simp
      · intro he; exact absurd (Finset.mem_univ e) he
    have hle_sum : (∑ k : Fin (d e.1.1), (primalPart s e.1.1 k - copyPart s e k) ^ 2) ≤
        2 * (∑ k : Fin (d e.1.1), (primalPart s e.1.1 k) ^ 2) +
          2 * (∑ k : Fin (d e.1.1), (copyPart s e k) ^ 2) := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      nlinarith [sq_nonneg (primalPart s e.1.1 k + copyPart s e k)]
    have h1 : (∑ k : Fin (d e.1.1), (primalPart s e.1.1 k) ^ 2) ≤
        ∑ i : ι, ∑ k : Fin (d i), (primalPart s i k) ^ 2 :=
      Finset.single_le_sum (f := fun i ↦ ∑ k : Fin (d i), (primalPart s i k) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e.1.1)
    have h2 : (∑ k : Fin (d e.1.1), (copyPart s e k) ^ 2) ≤
        ∑ e' : CommEdge ι, ∑ k : Fin (d e'.1.1), (copyPart s e' k) ^ 2 :=
      Finset.single_le_sum (f := fun e' ↦ ∑ k : Fin (d e'.1.1), (copyPart s e' k) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e)
    have hnn1 : 0 ≤ ∑ i : ι, ∑ k : Fin (d i), (primalPart s i k) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∑ e' : CommEdge ι, ∑ k : Fin (d e'.1.1), (copyPart s e' k) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hprimal, zero_add, hcopy]
    norm_num at *; linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp hsq

/-- Uniform spatial Lipschitz bound for `distGDJump`. -/
theorem lipschitz_distGDJump {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} :
    ∃ L : ℝ≥0, ∀ (e : CommEdge ι) (t : ℝ) (s₁ s₂ : DistGDState ι d),
      ‖distGDJump e t s₁ - distGDJump e t s₂‖ ≤ L * ‖s₁ - s₂‖ :=
  ⟨2, fun e t s₁ s₂ ↦ by rw [distGDJump_sub]; exact norm_distGDJump_le e t (s₁ - s₂)⟩

/-- Uniform baseline bound on `‖distGDJump e t 0‖`. -/
theorem norm_distGDJump_zero_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} :
    ∃ B : ℝ≥0, ∀ (e : CommEdge ι) (t : ℝ), ‖distGDJump e t (0 : DistGDState ι d)‖ ≤ B :=
  ⟨0, fun e t ↦ by simpa using norm_distGDJump_le e t (0 : DistGDState ι d)⟩

/-- `lyapunovJump e t 0 = 0`. -/
theorem lyapunovJump_zero {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (e : CommEdge ι) (t : ℝ) :
    lyapunovJump e t (0 : DistGDState ι d) = 0 := by
  refine distGDState_ext (fun _ ↦ by simp) (fun e' ↦ ?_)
  simp only [copyPart_lyapunovJump, copyPart_zero]
  split_ifs with h
  · subst h; simp
  · rfl

/-- Exact contraction bound `‖lyapunovJump e t s‖ ≤ 1 * ‖s‖`. -/
theorem norm_lyapunovJump_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (e : CommEdge ι) (t : ℝ) (s : DistGDState ι d) :
    ‖lyapunovJump e t s‖ ≤ (1 : ℝ≥0) * ‖s‖ := by
  have hsq : ‖lyapunovJump e t s‖ ^ 2 ≤ ((1 : ℝ) * ‖s‖) ^ 2 := by
    rw [mul_pow, norm_sq_distGDState, norm_sq_distGDState, one_pow, one_mul]
    have hprimal : (∑ i : ι, ∑ k : Fin (d i), (primalPart (lyapunovJump e t s) i k) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [primalPart_lyapunovJump]; simp
    have hcopy : (∑ e' : CommEdge ι, ∑ k : Fin (d e'.1.1),
        (copyPart (lyapunovJump e t s) e' k) ^ 2) =
        ∑ k : Fin (d e.1.1), (copyPart s e k) ^ 2 := by
      rw [Finset.sum_eq_single e]
      · rw [copyPart_lyapunovJump]; simp
      · intro e' _ hne
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [copyPart_lyapunovJump, dite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; simp
      · intro he; exact absurd (Finset.mem_univ e) he
    have hle : (∑ k : Fin (d e.1.1), (copyPart s e k) ^ 2) ≤
        ∑ e' : CommEdge ι, ∑ k : Fin (d e'.1.1), (copyPart s e' k) ^ 2 :=
      Finset.single_le_sum (f := fun e' ↦ ∑ k : Fin (d e'.1.1), (copyPart s e' k) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e)
    have hnn1 : 0 ≤ ∑ i : ι, ∑ k : Fin (d i), (primalPart s i k) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp hsq

/-- Joint continuity of `lyapunovJump e` in `(t, s)`. -/
theorem continuous_lyapunovJump {ι : Type*} [DecidableEq ι] {d : ι → ℕ} (e : CommEdge ι) :
    Continuous (Function.uncurry (lyapunovJump (d := d) e)) := by
  refine continuous_distGDState_of_parts
    (fun _ _ ↦ by
      dsimp only [Function.uncurry]
      simp_rw [primalPart_lyapunovJump]
      exact continuous_const)
    (fun e' k ↦ ?_)
  dsimp only [Function.uncurry]
  simp_rw [copyPart_lyapunovJump]
  split_ifs with h
  · subst h
    simp only [Pi.neg_apply, copyPart_apply]
    exact ((PiLp.continuous_apply 2 (fun _ : AgentCoord ι d ⊕ CopyCoord ι d ↦ ℝ)
      (Sum.inr ⟨e', k⟩)).comp continuous_snd).neg
  · exact continuous_const

private lemma lyapunovJump_sub {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (e : CommEdge ι) (t : ℝ) (s₁ s₂ : DistGDState ι d) :
    lyapunovJump e t s₁ - lyapunovJump e t s₂ = lyapunovJump e t (s₁ - s₂) := by
  refine distGDState_ext (fun i ↦ by simp) (fun e' ↦ ?_)
  simp only [copyPart_sub, copyPart_lyapunovJump]
  split_ifs with h
  · subst h; ext k; simp only [Pi.neg_apply, Pi.sub_apply]; ring
  · simp

/-- Uniform spatial Lipschitz bound for `lyapunovJump`. -/
theorem lipschitz_lyapunovJump {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} :
    ∃ L : ℝ≥0, ∀ (e : CommEdge ι) (t : ℝ) (s₁ s₂ : DistGDState ι d),
      ‖lyapunovJump e t s₁ - lyapunovJump e t s₂‖ ≤ L * ‖s₁ - s₂‖ :=
  ⟨1, fun e t s₁ s₂ ↦ by rw [lyapunovJump_sub]; exact norm_lyapunovJump_le e t (s₁ - s₂)⟩

/-- Uniform baseline bound on `‖lyapunovJump e t 0‖`. -/
theorem norm_lyapunovJump_zero_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} :
    ∃ B : ℝ≥0, ∀ (e : CommEdge ι) (t : ℝ), ‖lyapunovJump e t (0 : DistGDState ι d)‖ ≤ B :=
  ⟨0, fun e t ↦ by rw [lyapunovJump_zero, norm_zero]; exact le_rfl⟩

private lemma distGDErrorDrift_eq_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (sErr : DistGDState ι d) :
    distGDErrorDrift Q q a t sErr =
      errorToLyapunovCLE.symm (lyapunovDrift Q q a t (errorToLyapunovCLE sErr)) := by
  have h := congrArg errorToLyapunovEquiv.symm
    (lyapunovDrift_apply_errorToLyapunovEquiv Q q a t sErr)
  simpa using h

/-- Joint continuity of `distGDErrorDrift Q q a` in `(t, sErr)`. -/
theorem continuous_distGDErrorDrift {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    {a : CommEdge ι → ℝ → ℝ} (ha_cont : ∀ e, Continuous (a e)) :
    Continuous (Function.uncurry (distGDErrorDrift Q q a)) := by
  have heq : Function.uncurry (distGDErrorDrift Q q a) = fun p : ℝ × DistGDState ι d ↦
      errorToLyapunovCLE.symm
        (Function.uncurry (lyapunovDrift Q q a) (p.1, errorToLyapunovCLE p.2)) := by
    ext1 ⟨t, sErr⟩; exact distGDErrorDrift_eq_conj Q q a t sErr
  rw [heq]
  exact errorToLyapunovCLE.symm.continuous.comp ((continuous_lyapunovDrift Q q ha_cont).comp
    (continuous_fst.prodMk (errorToLyapunovCLE.continuous.comp continuous_snd)))

/-- Uniform spatial Lipschitz bound for `distGDErrorDrift Q q a`. -/
theorem lipschitz_distGDErrorDrift {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    {a : CommEdge ι → ℝ → ℝ} {aBound : CommEdge ι → ℝ}
    (ha_bound : ∀ e t, |a e t| ≤ aBound e) :
    ∃ L : ℝ≥0, ∀ t s₁ s₂,
      ‖distGDErrorDrift Q q a t s₁ - distGDErrorDrift Q q a t s₂‖ ≤ L * ‖s₁ - s₂‖ := by
  obtain ⟨L, hL⟩ := lipschitz_lyapunovDrift Q q ha_bound
  let T : DistGDState ι d →L[ℝ] DistGDState ι d := errorToLyapunovCLE.toContinuousLinearMap
  let Tinv : DistGDState ι d →L[ℝ] DistGDState ι d :=
    errorToLyapunovCLE.symm.toContinuousLinearMap
  refine ⟨‖Tinv‖₊ * L * ‖T‖₊, fun t s₁ s₂ ↦ ?_⟩
  rw [distGDErrorDrift_eq_conj, distGDErrorDrift_eq_conj]
  change ‖Tinv (lyapunovDrift Q q a t (T s₁)) - Tinv (lyapunovDrift Q q a t (T s₂))‖ ≤ _
  rw [← map_sub]
  calc ‖Tinv (lyapunovDrift Q q a t (T s₁) - lyapunovDrift Q q a t (T s₂))‖
      ≤ ‖Tinv‖ * ‖lyapunovDrift Q q a t (T s₁) - lyapunovDrift Q q a t (T s₂)‖ :=
          Tinv.le_opNorm _
    _ ≤ ‖Tinv‖ * ((L : ℝ) * ‖T s₁ - T s₂‖) := mul_le_mul_of_nonneg_left (hL t _ _) (norm_nonneg _)
    _ = ‖Tinv‖ * ((L : ℝ) * ‖T (s₁ - s₂)‖) := by rw [← map_sub]
    _ ≤ ‖Tinv‖ * ((L : ℝ) * (‖T‖ * ‖s₁ - s₂‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (T.le_opNorm _) L.2) (norm_nonneg _)
    _ = ((‖Tinv‖₊ * L * ‖T‖₊ : ℝ≥0) : ℝ) * ‖s₁ - s₂‖ := by push_cast; ring

/-- Uniform baseline bound on `‖distGDErrorDrift Q q a t 0‖`. -/
theorem norm_distGDErrorDrift_zero_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    {a : CommEdge ι → ℝ → ℝ} {aBound : CommEdge ι → ℝ}
    (ha_bound : ∀ e t, |a e t| ≤ aBound e) :
    ∃ B : ℝ≥0, ∀ t, ‖distGDErrorDrift Q q a t 0‖ ≤ B := by
  obtain ⟨B, hB⟩ := norm_lyapunovDrift_zero_le Q q ha_bound
  let Tinv : DistGDState ι d →L[ℝ] DistGDState ι d :=
    errorToLyapunovCLE.symm.toContinuousLinearMap
  refine ⟨‖Tinv‖₊ * B, fun t ↦ ?_⟩
  rw [distGDErrorDrift_eq_conj, map_zero]
  change ‖Tinv (lyapunovDrift Q q a t 0)‖ ≤ _
  calc ‖Tinv (lyapunovDrift Q q a t 0)‖
      ≤ ‖Tinv‖ * ‖lyapunovDrift Q q a t 0‖ := Tinv.le_opNorm _
    _ ≤ ‖Tinv‖ * (B : ℝ) := mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _)
    _ = ((‖Tinv‖₊ * B : ℝ≥0) : ℝ) := by push_cast; ring

/-- Joint continuity of `distGDDrift Q q a` in `(t, s)`. -/
theorem continuous_distGDDrift {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    {a : CommEdge ι → ℝ → ℝ} (ha_cont : ∀ e, Continuous (a e)) :
    Continuous (Function.uncurry (distGDDrift Q q a)) := by
  have hcoord (x : AgentCoord ι d ⊕ CopyCoord ι d) :
      Continuous (fun p : ℝ × DistGDState ι d ↦ p.2.ofLp x) :=
    (PiLp.continuous_apply 2 (fun _ : AgentCoord ι d ⊕ CopyCoord ι d ↦ ℝ) x).comp continuous_snd
  refine continuous_distGDState_of_parts (fun i k ↦ ?_) (fun e k ↦ ?_)
  · dsimp only [Function.uncurry]
    simp_rw [primalPart_distGDDrift]
    simp only [Pi.neg_apply, Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct,
      primalPart_apply]
    refine (((continuous_sum_finset (Finset.univ : Finset (Fin (d i))) fun l _ ↦
      continuous_const.mul (hcoord (Sum.inl ⟨i, l⟩))).add
      (continuous_sum_finset (Finset.univ : Finset ι) fun j _ ↦ ?_)).add continuous_const).neg
    split_ifs with hj
    · exact continuous_const
    · simp only [Matrix.mulVec, dotProduct, copyPart_apply]
      exact continuous_sum_finset (Finset.univ : Finset (Fin (d j))) fun l _ ↦
        continuous_const.mul (hcoord (Sum.inr ⟨⟨(j, i), hj⟩, l⟩))
  · dsimp only [Function.uncurry]
    simp_rw [copyPart_distGDDrift]
    simp only [Pi.smul_apply, smul_eq_mul, copyPart_apply]
    exact ((ha_cont e).comp continuous_fst).mul (hcoord (Sum.inr ⟨e, k⟩))

private lemma distGDDrift_sub_eq_errorDrift_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) (t : ℝ) (s₁ s₂ : DistGDState ι d) :
    distGDDrift Q q a t s₁ - distGDDrift Q q a t s₂ = distGDErrorDrift Q 0 a t (s₁ - s₂) := by
  have hmin0 : quadraticMinimizer Q (0 : AgentCoord ι d → ℝ) = 0 := by
    rw [quadraticMinimizer_def, Matrix.mulVec_zero, neg_zero]
  refine distGDState_ext (fun i ↦ ?_) (fun e ↦ ?_)
  · ext k
    simp only [primalPart_sub, primalPart_distGDDrift, primalPart_distGDErrorDrift,
      copyPart_sub, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Finset.sum_apply]
    rw [Matrix.mulVec_sub, Pi.sub_apply]
    have hdiff : (∑ j : ι, (if hj : j = i then (0 : Fin (d i) → ℝ) else
        QBlock Q i j *ᵥ copyPart s₁ ⟨(j, i), hj⟩) k) -
        (∑ j : ι, (if hj : j = i then (0 : Fin (d i) → ℝ) else
        QBlock Q i j *ᵥ copyPart s₂ ⟨(j, i), hj⟩) k) =
        ∑ j : ι, (if hj : j = i then (0 : Fin (d i) → ℝ) else
        QBlock Q i j *ᵥ (copyPart s₁ ⟨(j, i), hj⟩ - copyPart s₂ ⟨(j, i), hj⟩)) k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · simp
      · simp [Matrix.mulVec_sub]
    linarith [hdiff]
  · ext k
    simp only [copyPart_sub, copyPart_distGDDrift, copyPart_distGDErrorDrift, hmin0,
      qBlock_apply, Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Uniform spatial Lipschitz bound for `distGDDrift Q q a`. -/
theorem lipschitz_distGDDrift {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    {a : CommEdge ι → ℝ → ℝ} {aBound : CommEdge ι → ℝ}
    (ha_bound : ∀ e t, |a e t| ≤ aBound e) :
    ∃ L : ℝ≥0, ∀ t s₁ s₂, ‖distGDDrift Q q a t s₁ - distGDDrift Q q a t s₂‖ ≤ L * ‖s₁ - s₂‖ := by
  obtain ⟨L, hL⟩ := lipschitz_distGDErrorDrift Q 0 ha_bound
  have hmin0 : quadraticMinimizer Q (0 : AgentCoord ι d → ℝ) = 0 := by
    rw [quadraticMinimizer_def, Matrix.mulVec_zero, neg_zero]
  refine ⟨L, fun t s₁ s₂ ↦ ?_⟩
  have hz : distGDErrorDrift Q 0 a t 0 = 0 := by
    refine distGDState_ext (fun i ↦ ?_) (fun e ↦ ?_)
    · rw [primalPart_distGDErrorDrift, primalPart_zero]
      have hsum : (∑ j : ι, if hj : j = i then (0 : Fin (d i) → ℝ) else
          QBlock Q i j *ᵥ copyPart (0 : DistGDState ι d) ⟨(j, i), hj⟩) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> simp
      rw [hsum, Matrix.mulVec_zero, add_zero, neg_zero]
    · ext k
      simp only [copyPart_distGDErrorDrift, copyPart_zero, hmin0, qBlock_apply,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_zero, add_zero]
  rw [distGDDrift_sub_eq_errorDrift_zero]
  simpa only [hz, sub_zero] using hL t (s₁ - s₂) 0

/-- Uniform baseline bound on `‖distGDDrift Q q a t 0‖`. -/
theorem norm_distGDDrift_zero_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (a : CommEdge ι → ℝ → ℝ) :
    ∃ B : ℝ≥0, ∀ t, ‖distGDDrift Q q a t 0‖ ≤ B := by
  refine ⟨‖mkDistGDState (fun i ↦ -qBlock q i) (fun _ ↦ 0)‖₊, fun t ↦ ?_⟩
  have h0 : distGDDrift Q q a t 0 = mkDistGDState (fun i ↦ -qBlock q i) (fun _ ↦ 0) := by
    refine distGDState_ext (fun i ↦ ?_) (fun e ↦ ?_)
    · rw [primalPart_distGDDrift, primalPart_mkDistGDState, primalPart_zero]
      have hsum : (∑ j : ι, if hj : j = i then (0 : Fin (d i) → ℝ) else
          QBlock Q i j *ᵥ copyPart (0 : DistGDState ι d) ⟨(j, i), hj⟩) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> simp
      rw [hsum, Matrix.mulVec_zero, zero_add, zero_add]
    · rw [copyPart_distGDDrift, copyPart_mkDistGDState, copyPart_zero, smul_zero]
  rw [h0, coe_nnNorm]

end Regularity

end Papers.arxiv_2511_06379
