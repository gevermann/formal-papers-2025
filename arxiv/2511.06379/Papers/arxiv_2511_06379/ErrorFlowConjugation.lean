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

public import Papers.arxiv_2511_06379.ErrorFlowRegularity

/-!
# Sample-Path Conjugation Between Distributed Gradient, Error, and Lyapunov Flows

This module proves exact sample-path conjugation identities relating `distGDFlow`,
`distGDErrorFlow`, and `lyapunovErrorFlow` (`distGDErrorFlow_eq_sub_equilibrium`,
`lyapunovErrorFlow_eq_equiv`) together with two-sided squared-norm comparison bounds
(`norm_sq_distGDFlow_sub_equilibrium_le`, `norm_sq_lyapunov_init_le`) for Step 1 of `thm:pes-ms`
in Weber, Strachan, and Ebenbauer (`arXiv:2511.06379v1`).

## Main declarations

- `Papers.arxiv_2511_06379.distGDErrorFlow_eq_sub_equilibrium`: translation conjugation
  between `distGDErrorFlow` and `distGDFlow`.
- `Papers.arxiv_2511_06379.lyapunovErrorFlow_eq_equiv`: linear conjugation between
  `lyapunovErrorFlow` and `distGDErrorFlow` via `errorToLyapunovEquiv`.
- `Papers.arxiv_2511_06379.norm_sq_distGDFlow_sub_equilibrium_le` and
  `Papers.arxiv_2511_06379.norm_sq_lyapunov_init_le`: two-sided norm comparison bounds between
  error and Lyapunov states.

## Source correspondence

`src/statements/thm.pes-ms.proof.tex` (`arXiv:2511.06379v1`,
Step 1 of `thm:pes-ms`).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2511_06379

/-! ### Conjugation of Solution Flows and Norm Comparison -/

section Conjugation

private lemma timeDepODEFlow_distGDErrorDrift_eq_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (hQ : Q.PosDef)
    (q : AgentCoord ι d → ℝ) {a : CommEdge ι → ℝ → ℝ} {aBound : CommEdge ι → ℝ}
    (ha_cont : ∀ e, Continuous (a e)) (ha_bound : ∀ e t, |a e t| ≤ aBound e)
    (τ₀ : ℝ) (s₀ : DistGDState ι d) (u : ℝ) :
    ProbabilityTheory.timeDepODEFlow (distGDErrorDrift Q q a) τ₀ (s₀ - distGDEquilibrium Q q) u =
      ProbabilityTheory.timeDepODEFlow (distGDDrift Q q a) τ₀ s₀ u - distGDEquilibrium Q q := by
  obtain ⟨Ld, hLd⟩ := lipschitz_distGDDrift Q q ha_bound
  obtain ⟨Bd, hBd⟩ := norm_distGDDrift_zero_le Q q a
  obtain ⟨Le, hLe⟩ := lipschitz_distGDErrorDrift Q q ha_bound
  obtain ⟨Be, hBe⟩ := norm_distGDErrorDrift_zero_le Q q ha_bound
  let γ : ℝ → DistGDState ι d := fun v ↦
    ProbabilityTheory.timeDepODEFlow (distGDDrift Q q a) τ₀ s₀ v - distGDEquilibrium Q q
  have hinit : γ τ₀ = s₀ - distGDEquilibrium Q q := by
    dsimp [γ]; rw [ProbabilityTheory.timeDepODEFlow_self]
  have hderiv : ∀ v, HasDerivAt γ (distGDErrorDrift Q q a v (γ v)) v := fun v ↦ by
    have hd := (ProbabilityTheory.hasDerivAt_timeDepODEFlow
      (continuous_distGDDrift Q q ha_cont) hLd hBd τ₀ s₀ v).sub_const (distGDEquilibrium Q q)
    have hshift := distGDDrift_add_equilibrium hQ q a v (γ v)
    have hadd : γ v + distGDEquilibrium Q q =
        ProbabilityTheory.timeDepODEFlow (distGDDrift Q q a) τ₀ s₀ v := sub_add_cancel _ _
    rw [hadd] at hshift
    rwa [hshift] at hd
  exact (congrFun (ProbabilityTheory.timeDepODEFlow_unique
    (continuous_distGDErrorDrift Q q ha_cont) hLe hBe hinit hderiv) u).symm

private lemma nat_rec_jump_conj {Ω E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f₁ f₂ : ℝ → E → E) (g₁ g₂ : κ → ℝ → E → E)
    (N : κ → ℝ≥0 → Ω → ℕ) (M : ℝ≥0 → ℕ) (t₀ t : ℝ≥0) (ω : Ω)
    (Φ : E → E) (x₀ : E)
    (hf : ∀ τ₀ x u, ProbabilityTheory.timeDepODEFlow f₁ τ₀ (Φ x) u =
      Φ (ProbabilityTheory.timeDepODEFlow f₂ τ₀ x u))
    (hg : ∀ e τ x, Φ x + g₁ e τ (Φ x) = Φ (x + g₂ e τ x)) (j : ℕ) :
    Nat.rec (Φ x₀) (fun j xj ↦
      @dite E (∃ k : κ, ∀ s < ProbabilityTheory.jumpTimeSeq M t₀ t (j + 1),
          N k s ω < N k (ProbabilityTheory.jumpTimeSeq M t₀ t (j + 1)) ω)
        (Classical.propDecidable _)
        (fun h ↦ ProbabilityTheory.timeDepODEFlow f₁
            (ProbabilityTheory.jumpTimeSeq M t₀ t j : ℝ) xj
            (ProbabilityTheory.jumpTimeSeq M t₀ t (j + 1) : ℝ) +
          g₁ h.choose (ProbabilityTheory.jumpTimeSeq M t₀ t (j + 1) : ℝ)
            (ProbabilityTheory.timeDepODEFlow f₁
              (ProbabilityTheory.jumpTimeSeq M t₀ t j : ℝ) xj
              (ProbabilityTheory.jumpTimeSeq M t₀ t (j + 1) : ℝ)))
        (fun _ ↦ ProbabilityTheory.timeDepODEFlow f₁
          (ProbabilityTheory.jumpTimeSeq M t₀ t j : ℝ) xj
          (ProbabilityTheory.jumpTimeSeq M t₀ t (j + 1) : ℝ))) j =
      Φ (Nat.rec x₀ (fun j xj ↦
        @dite E (∃ k : κ, ∀ s < ProbabilityTheory.jumpTimeSeq M t₀ t (j + 1),
            N k s ω < N k (ProbabilityTheory.jumpTimeSeq M t₀ t (j + 1)) ω)
          (Classical.propDecidable _)
          (fun h ↦ ProbabilityTheory.timeDepODEFlow f₂
              (ProbabilityTheory.jumpTimeSeq M t₀ t j : ℝ) xj
              (ProbabilityTheory.jumpTimeSeq M t₀ t (j + 1) : ℝ) +
            g₂ h.choose (ProbabilityTheory.jumpTimeSeq M t₀ t (j + 1) : ℝ)
              (ProbabilityTheory.timeDepODEFlow f₂
                (ProbabilityTheory.jumpTimeSeq M t₀ t j : ℝ) xj
                (ProbabilityTheory.jumpTimeSeq M t₀ t (j + 1) : ℝ)))
          (fun _ ↦ ProbabilityTheory.timeDepODEFlow f₂
            (ProbabilityTheory.jumpTimeSeq M t₀ t j : ℝ) xj
            (ProbabilityTheory.jumpTimeSeq M t₀ t (j + 1) : ℝ))) j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    dsimp only
    rw [ih, hf]
    split_ifs with h
    · exact hg _ _ _
    · rfl

/-- Exact sample-path conjugation between `distGDErrorFlow` and `distGDFlow`. -/
theorem distGDErrorFlow_eq_sub_equilibrium {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (hQ : Q.PosDef) (q : AgentCoord ι d → ℝ)
    {a : CommEdge ι → ℝ → ℝ} {aBound : CommEdge ι → ℝ}
    (ha_cont : ∀ e, Continuous (a e)) (ha_bound : ∀ e t, |a e t| ≤ aBound e)
    (N : CommEdge ι → ℝ≥0 → Ω → ℕ) (t₀ : ℝ≥0) (s₀ : DistGDState ι d)
    (t : ℝ≥0) (ω : Ω) :
    distGDErrorFlow Q q a N t₀ (s₀ - distGDEquilibrium Q q) t ω =
      distGDFlow Q q a N t₀ s₀ t ω - distGDEquilibrium Q q := by
  rw [distGDErrorFlow_def, distGDFlow_def,
    ProbabilityTheory.multiPoissonJumpSDEFlow_def, ProbabilityTheory.multiPoissonJumpSDEFlow_def]
  by_cases ht : t₀ ≤ t
  · simp only [ht, ↓reduceIte]
    rw [nat_rec_jump_conj (distGDErrorDrift Q q a) (distGDDrift Q q a)
      (fun e ↦ distGDErrorJump e) (fun e ↦ distGDJump e) N _ t₀ t ω
      (fun x ↦ x - distGDEquilibrium Q q) s₀
      (timeDepODEFlow_distGDErrorDrift_eq_sub hQ q ha_cont ha_bound)
      (fun e τ x ↦ by
        have hjmp := distGDJump_add_equilibrium Q q e τ (x - distGDEquilibrium Q q)
        rw [sub_add_cancel] at hjmp
        rw [← hjmp]
        abel),
      timeDepODEFlow_distGDErrorDrift_eq_sub hQ q ha_cont ha_bound]
  · simp only [ht, ↓reduceIte]

private lemma timeDepODEFlow_lyapunovDrift_eq_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    {a : CommEdge ι → ℝ → ℝ} {aBound : CommEdge ι → ℝ}
    (ha_cont : ∀ e, Continuous (a e)) (ha_bound : ∀ e t, |a e t| ≤ aBound e)
    (τ₀ : ℝ) (sErr₀ : DistGDState ι d) (u : ℝ) :
    ProbabilityTheory.timeDepODEFlow (lyapunovDrift Q q a) τ₀
        (errorToLyapunovEquiv sErr₀) u =
      errorToLyapunovEquiv
        (ProbabilityTheory.timeDepODEFlow (distGDErrorDrift Q q a) τ₀ sErr₀ u) := by
  obtain ⟨Le, hLe⟩ := lipschitz_distGDErrorDrift Q q ha_bound
  obtain ⟨Be, hBe⟩ := norm_distGDErrorDrift_zero_le Q q ha_bound
  obtain ⟨Ll, hLl⟩ := lipschitz_lyapunovDrift Q q ha_bound
  obtain ⟨Bl, hBl⟩ := norm_lyapunovDrift_zero_le Q q ha_bound
  let γ : ℝ → DistGDState ι d := fun v ↦
    errorToLyapunovEquiv (ProbabilityTheory.timeDepODEFlow (distGDErrorDrift Q q a) τ₀ sErr₀ v)
  have hinit : γ τ₀ = errorToLyapunovEquiv sErr₀ := by
    dsimp [γ]; rw [ProbabilityTheory.timeDepODEFlow_self]
  have hderiv : ∀ v, HasDerivAt γ (lyapunovDrift Q q a v (γ v)) v := fun v ↦ by
    have hcomp := errorToLyapunovCLE.hasFDerivAt.comp_hasDerivAt v
      (ProbabilityTheory.hasDerivAt_timeDepODEFlow
        (continuous_distGDErrorDrift Q q ha_cont) hLe hBe τ₀ sErr₀ v)
    rw [show (⇑errorToLyapunovCLE ∘
          ProbabilityTheory.timeDepODEFlow (distGDErrorDrift Q q a) τ₀ sErr₀) = γ from
        funext fun _ ↦ errorToLyapunovCLE_apply _,
      ContinuousLinearEquiv.coe_coe, errorToLyapunovCLE_apply] at hcomp
    rwa [lyapunovDrift_apply_errorToLyapunovEquiv] at hcomp
  exact (congrFun (ProbabilityTheory.timeDepODEFlow_unique
    (continuous_lyapunovDrift Q q ha_cont) hLl hBl hinit hderiv) u).symm

/-- Exact sample-path conjugation between `lyapunovErrorFlow` and `distGDErrorFlow` via
`errorToLyapunovEquiv`. -/
theorem lyapunovErrorFlow_eq_equiv {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    {a : CommEdge ι → ℝ → ℝ} {aBound : CommEdge ι → ℝ}
    (ha_cont : ∀ e, Continuous (a e)) (ha_bound : ∀ e t, |a e t| ≤ aBound e)
    (N : CommEdge ι → ℝ≥0 → Ω → ℕ) (t₀ : ℝ≥0) (sErr₀ : DistGDState ι d)
    (t : ℝ≥0) (ω : Ω) :
    lyapunovErrorFlow Q q a N t₀ (errorToLyapunovEquiv sErr₀) t ω =
      errorToLyapunovEquiv (distGDErrorFlow Q q a N t₀ sErr₀ t ω) := by
  rw [lyapunovErrorFlow_def, distGDErrorFlow_def,
    ProbabilityTheory.multiPoissonJumpSDEFlow_def, ProbabilityTheory.multiPoissonJumpSDEFlow_def]
  by_cases ht : t₀ ≤ t
  · simp only [ht, ↓reduceIte]
    rw [nat_rec_jump_conj (lyapunovDrift Q q a) (distGDErrorDrift Q q a)
      (fun e ↦ lyapunovJump e) (fun e ↦ distGDErrorJump e) N _ t₀ t ω
      errorToLyapunovEquiv sErr₀
      (timeDepODEFlow_lyapunovDrift_eq_equiv Q q ha_cont ha_bound)
      (fun e τ x ↦ by rw [map_add, lyapunovJump_apply_errorToLyapunovEquiv]),
      timeDepODEFlow_lyapunovDrift_eq_equiv Q q ha_cont ha_bound]
  · simp only [ht, ↓reduceIte]

/-- Squared-norm bound recovering original equilibrium tracking error from `lyapunovErrorFlow`. -/
theorem norm_sq_distGDFlow_sub_equilibrium_le {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (hQ : Q.PosDef)
    (q : AgentCoord ι d → ℝ) {a : CommEdge ι → ℝ → ℝ} {aBound : CommEdge ι → ℝ}
    (ha_cont : ∀ e, Continuous (a e)) (ha_bound : ∀ e t, |a e t| ≤ aBound e)
    (N : CommEdge ι → ℝ≥0 → Ω → ℕ) (t₀ : ℝ≥0) (s₀ : DistGDState ι d)
    (t : ℝ≥0) (ω : Ω) :
    ‖distGDFlow Q q a N t₀ s₀ t ω - distGDEquilibrium Q q‖ ^ 2 ≤
      (2 * (Fintype.card ι : ℝ) + 2) *
        ‖lyapunovErrorFlow Q q a N t₀ (errorToLyapunovEquiv (s₀ - distGDEquilibrium Q q))
          t ω‖ ^ 2 := by
  rw [← distGDErrorFlow_eq_sub_equilibrium hQ q ha_cont ha_bound,
    lyapunovErrorFlow_eq_equiv Q q ha_cont ha_bound]
  simpa using norm_sq_symm_errorToLyapunovEquiv_le
    (errorToLyapunovEquiv (distGDErrorFlow Q q a N t₀ (s₀ - distGDEquilibrium Q q) t ω))

/-- Initial squared-norm comparison between Lyapunov coordinates and shifted equilibrium error. -/
theorem norm_sq_lyapunov_init_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    (s₀ : DistGDState ι d) :
    ‖errorToLyapunovEquiv (s₀ - distGDEquilibrium Q q)‖ ^ 2 ≤
      (2 * (Fintype.card ι : ℝ) + 2) * ‖s₀ - distGDEquilibrium Q q‖ ^ 2 :=
  norm_sq_errorToLyapunovEquiv_le (s₀ - distGDEquilibrium Q q)

end Conjugation

end Papers.arxiv_2511_06379
