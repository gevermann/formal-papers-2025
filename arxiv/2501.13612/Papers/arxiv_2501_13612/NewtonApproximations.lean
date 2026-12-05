/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matilde Gargiani, Francesco Micheli, Anastasios Tsiamis, and John Lygeros, "Semismooth Newton
Methods for Risk-Averse Markov Decision Processes", arXiv:2501.13612v1 (2025-01-23),
https://arxiv.org/abs/2501.13612. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import PaperLib.Optimization.TrustRegion.ConvergenceRate
public import Papers.arxiv_2501_13612.RiskAverseMDP

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Newton Approximation Schemes and Auxiliary Risk-Neutral Bellman Operators

Formalization of Section 3 (`\label{sec:newton_f}`) of *Semismooth Newton Methods for Risk-Averse
Markov Decision Processes*:

1. **Risk-averse Bellman residual and general semismooth Newton theorem (`Theorem 3`)**:
   - `riskBellmanResidual` (`r(v) = v - D v`) and unique root characterization `r v = 0 ↔ v = v*`.
   - Repaired `Theorem 3` (`newtonApprox_quadratic_convergence`): when `ξ(v, ·) ∈ Ξ(v)` vanishes at
     `0` and is uniformly bijective with inverse Lipschitz modulus `L_Ξ ≥ 0`, and the strong
     semismooth approximation inequality `‖r u + ξ (v* - u) - r v*‖ ≤ C_Ξ * ‖u - v*‖ ^ 2` holds on
     `U'`, requiring a ball `Metric.ball v* ρ ⊆ U'` with `v₀ ∈ Metric.ball v* ρ` and
     `L_Ξ * C_Ξ * ‖v₀ - v*‖ < 1` ensures iterates remain inside `Metric.ball v* ρ` and converge
     Q-quadratically (`‖v_{k+1} - v*‖ ≤ L_Ξ * C_Ξ * ‖v_k - v*‖ ^ 2`) and Q-superlinearly to `v*`.
   - Concrete `Fin 2` MDP counterexample (`exists_literal_theorem3_counterexample_fin_two`) showing
     that without a ball containment assumption `Metric.ball v* ρ ⊆ U'`, iterates starting inside
     `{v ∈ U' | ‖v - v*‖ < 1 / (L_Ξ * C_Ξ)}` can exit `U'` on step 1 and diverge geometrically.
2. **Worst-case transition kernels, auxiliary operators `T^{\tilde{v}}`, `T^{\tilde{v}}_\pi`, and
   `Lemma 4`**:
   - `IsWorstCaseDist`, `IsWorstCaseKernel`, existence (`exists_isWorstCaseKernel`), and
     row-stochastic matrix representation `worstCaseKernelMatrix` together with the `(1 - γ)⁻¹`
     supremum-norm bound on `(1 - γ • M)⁻¹ *ᵥ u` via
     `Matrix.inv_one_sub_smul_nonneg_of_mem_rowStochastic`.
   - `auxOptRiskOp` (`T^{\tilde{v}}`) and `auxPolicyRiskOp` (`T^{\tilde{v}}_\pi`), `(27)` comparison
     `T^{\tilde{v}} v ≤ D v` and equality at `\tilde{v}`, monotonicity, constant shift,
     `γ`-contraction, unique fixed points, and bridges to `ProbabilityTheory.policyValue` /
     `ProbabilityTheory.optValue`.
3. **Approximation families `Ξ₁`, `Ξ₂`, `Ξ₃` and `Lemma 5`**:
   - `newtonApproxSet1`, `newtonApproxSet2`, `newtonApproxSet3`, residual-update identities
     `(29)`–`(31)`, `(1 - γ • P_π^v) *ᵥ d` linearization of `Ξ₃`, uniform Lipschitz homeomorphism
     with Lipschitz constant `1 + γ` and inverse Lipschitz modulus `(1 - γ)⁻¹`.

## Main declarations

- `Papers.arxiv_2501_13612.riskBellmanResidual`,
  `Papers.arxiv_2501_13612.riskBellmanResidual_eq_zero_iff`,
  `Papers.arxiv_2501_13612.newtonApprox_quadratic_convergence`,
  `Papers.arxiv_2501_13612.existsUnique_newtonApprox_quadratic_convergence`,
  `Papers.arxiv_2501_13612.exists_literal_theorem3_counterexample_fin_two`.
- `Papers.arxiv_2501_13612.IsWorstCaseDist`,
  `Papers.arxiv_2501_13612.IsWorstCaseKernel`,
  `Papers.arxiv_2501_13612.exists_isWorstCaseKernel`,
  `Papers.arxiv_2501_13612.worstCaseKernelMatrix`,
  `Papers.arxiv_2501_13612.norm_inv_one_sub_smul_mulVec_le`,
  `Papers.arxiv_2501_13612.auxOptRiskOp`,
  `Papers.arxiv_2501_13612.auxPolicyRiskOp`,
  `Papers.arxiv_2501_13612.auxOptRiskOp_le_optRiskOp`,
  `Papers.arxiv_2501_13612.auxOptRiskValue`,
  `Papers.arxiv_2501_13612.auxPolicyRiskValue`.
- `Papers.arxiv_2501_13612.newtonApproxMap1`,
  `Papers.arxiv_2501_13612.newtonApproxSet1`,
  `Papers.arxiv_2501_13612.newtonApproxMap2`,
  `Papers.arxiv_2501_13612.newtonApproxSet2`,
  `Papers.arxiv_2501_13612.newtonApproxMap3`,
  `Papers.arxiv_2501_13612.newtonApproxSet3`,
  `Papers.arxiv_2501_13612.newtonApproxSet1_spec`,
  `Papers.arxiv_2501_13612.newtonApproxSet2_spec`,
  `Papers.arxiv_2501_13612.newtonApproxSet3_spec`.

## Source correspondence

Formalizes Section 3 (`\label{sec:newton_f}`) of `autosam.tex`:
- `(15)` (`\label{eq:risk-averse_rootfinding}`): `riskBellmanResidual`.
- Theorem 3.1 (`\label{th:quadratic_convergence_NA}`): `newtonApprox_quadratic_convergence`
  (repaired)
  and `exists_literal_theorem3_counterexample_fin_two` (counterexample to literal statement).
- `(25)`–`(28)` (`\label{eq:auxiliary_T}`, `\label{eq:matrix_maximization}`,
  `\label{eq:relation_operators}`, `\label{eq:auxiliary_Tpi}`): `IsWorstCaseKernel`,
  `auxOptRiskOp`, `auxOptRiskOp_le_optRiskOp`, `auxPolicyRiskOp`.
- Lemma 3.2 (`\label{lm:auxiliary_operators}`): `auxOptRiskOp_mono`, `auxOptRiskOp_add_const`,
  `norm_auxOptRiskOp_sub_le`, `auxOptRiskValue`, `auxPolicyRiskOp_mono`,
  `auxPolicyRiskOp_add_const`, `norm_auxPolicyRiskOp_sub_le`, `auxPolicyRiskValue`,
  `auxPolicyRiskValue_eq_neg_policyValue`, `auxOptRiskValue_eq_neg_optValue`.
- Approximation families `Ξ₁`, `Ξ₂`, `Ξ₃` (Section 3 list items 1–3), `(29)`–`(31)`
  (`\label{eq:derivation_newtonupdate1}`, `\label{eq:local_model2}`, `\label{eq:newton_model3}`),
  and Lemma 3.3 (`\label{lm:fundamental_properties_newton_approximations}`): `newtonApproxSet1`,
  `newtonApproxSet2`, `newtonApproxSet3`, `newtonApproxSet1_spec`, `newtonApproxSet2_spec`,
  `newtonApproxSet3_spec`.
-/

@[expose] public section

open Filter Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2501_13612

/-! ### Risk-Averse Bellman Residual and General Semismooth Newton Theorem -/

section ResidualAndTheorem3

/-- Risk-averse Bellman residual `r(v) = v - D v`. -/
def riskBellmanResidual {S A : Type*} (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : S → ℝ) : S → ℝ :=
  v - optRiskOp χ P g avail γ hAvail v

theorem riskBellmanResidual_def {S A : Type*} (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : S → ℝ) :
    riskBellmanResidual χ P g avail γ hAvail v = v - optRiskOp χ P g avail γ hAvail v := rfl

@[simp, grind =]
theorem riskBellmanResidual_apply {S A : Type*} (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : S → ℝ) (s : S) :
    riskBellmanResidual χ P g avail γ hAvail v s = v s - optRiskOp χ P g avail γ hAvail v s := rfl

/-- Zero-root characterization of the risk-averse Bellman residual: `r(v) = 0 ↔ v = v*`. -/
theorem riskBellmanResidual_eq_zero_iff {S A : Type*} [Fintype S]
    (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    (hχ : IsRiskTransitionMap χ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hAvail : ∀ s : S, (avail s).Nonempty) (v : S → ℝ) :
    riskBellmanResidual χ P g avail γ hAvail v = 0 ↔
      v = optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail := by
  rw [riskBellmanResidual_def, sub_eq_zero, eq_comm]
  exact optRiskOp_eq_self_iff_eq_optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail v

@[simp]
theorem riskBellmanResidual_optRiskValue {S A : Type*} [Fintype S]
    (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    (hχ : IsRiskTransitionMap χ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hAvail : ∀ s : S, (avail s).Nonempty) :
    riskBellmanResidual χ P g avail γ hAvail (optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail) = 0 :=
  (riskBellmanResidual_eq_zero_iff χ P g avail hχ hγ₀ hγ₁ hAvail _).2 rfl

/-- Local Q-quadratic convergence for a general semismooth Newton approximation scheme: if every
`ξ ∈ Ξ u` satisfies `‖d₁ - d₂‖ ≤ L_Ξ * ‖ξ d₁ - ξ d₂‖`, strong semismooth approximation with
constant `C_Ξ ≥ 0` holds on `U'`, `Metric.ball vStar ρ ⊆ U'`, and `v 0 ∈ Metric.ball vStar ρ`
satisfies `L_Ξ * C_Ξ * ‖v 0 - vStar‖ < 1`, then every semismooth Newton trajectory stays in
`Metric.ball vStar ρ` and converges Q-quadratically and Q-superlinearly to `vStar`. -/
theorem newtonApprox_quadratic_convergence {E : Type*} [NormedAddCommGroup E]
    {r : E → E} {vStar : E} (hrStar : r vStar = 0) {Ξ : E → Set (E → E)}
    {L_Ξ : ℝ} (hL₀ : 0 ≤ L_Ξ)
    (hInvLip : ∀ u : E, ∀ ξ ∈ Ξ u, ∀ d₁ d₂ : E, ‖d₁ - d₂‖ ≤ L_Ξ * ‖ξ d₁ - ξ d₂‖)
    {U' : Set E} {ρ C_Ξ : ℝ} (hBall : Metric.ball vStar ρ ⊆ U') (hC₀ : 0 ≤ C_Ξ)
    (hApprox : ∀ u ∈ U', ∀ ξ ∈ Ξ u, ‖r u + ξ (vStar - u) - r vStar‖ ≤ C_Ξ * ‖u - vStar‖ ^ 2)
    {v : ℕ → E} {ξseq : ℕ → E → E}
    (hSeq : ∀ k : ℕ, ξseq k ∈ Ξ (v k) ∧ r (v k) + ξseq k (v (k + 1) - v k) = 0)
    (hv0_ball : v 0 ∈ Metric.ball vStar ρ) (hv0_rate : L_Ξ * C_Ξ * ‖v 0 - vStar‖ < 1) :
    let δ := L_Ξ * C_Ξ * ‖v 0 - vStar‖
    (∀ k : ℕ, v k ∈ Metric.ball vStar ρ) ∧
    (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ δ * ‖v k - vStar‖) ∧
    (∀ k : ℕ, ‖v k - vStar‖ ≤ δ ^ k * ‖v 0 - vStar‖) ∧
    (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ L_Ξ * C_Ξ * ‖v k - vStar‖ ^ 2) ∧
    Tendsto v atTop (𝓝 vStar) ∧
    Optimization.ConvergesQSuperlinearlyTo v vStar := by
  intro δ
  have hδ₀ : 0 ≤ δ := by positivity
  have hstep : ∀ u : E, ∀ ξ ∈ Ξ u, ∀ u' : E,
      r u + ξ (u' - u) = 0 → u ∈ U' →
      ‖u' - vStar‖ ≤ L_Ξ * C_Ξ * ‖u - vStar‖ ^ 2 := fun u ξ hξ u' heq huU ↦ by
    have hinv := hInvLip u ξ hξ (u' - u) (vStar - u)
    have hdiff : (u' - u) - (vStar - u) = u' - vStar := by abel
    have hξ_eq : ξ (u' - u) = -r u := eq_neg_of_add_eq_zero_right heq
    have hrhs : ξ (u' - u) - ξ (vStar - u) = -(r u + ξ (vStar - u) - r vStar) := by
      rw [hξ_eq, hrStar]; abel
    rw [hdiff, hrhs, norm_neg] at hinv
    calc ‖u' - vStar‖ ≤ L_Ξ * ‖r u + ξ (vStar - u) - r vStar‖ := hinv
      _ ≤ L_Ξ * (C_Ξ * ‖u - vStar‖ ^ 2) := mul_le_mul_of_nonneg_left (hApprox u huU ξ hξ) hL₀
      _ = L_Ξ * C_Ξ * ‖u - vStar‖ ^ 2 := by ring
  have hmain : ∀ k : ℕ, v k ∈ Metric.ball vStar ρ ∧ ‖v k - vStar‖ ≤ δ ^ k * ‖v 0 - vStar‖ := by
    intro k
    induction k with
    | zero => exact ⟨hv0_ball, by simp⟩
    | succ k ih =>
      rcases ih with ⟨hk_ball, hk_pow⟩
      have hquad : ‖v (k + 1) - vStar‖ ≤ L_Ξ * C_Ξ * ‖v k - vStar‖ ^ 2 :=
        hstep (v k) (ξseq k) (hSeq k).1 (v (k + 1)) (hSeq k).2 (hBall hk_ball)
      have hk_le0 : ‖v k - vStar‖ ≤ ‖v 0 - vStar‖ := by
        calc ‖v k - vStar‖ ≤ δ ^ k * ‖v 0 - vStar‖ := hk_pow
          _ ≤ 1 * ‖v 0 - vStar‖ :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hδ₀ hv0_rate.le) (norm_nonneg _)
          _ = ‖v 0 - vStar‖ := one_mul _
      have hlin : ‖v (k + 1) - vStar‖ ≤ δ * ‖v k - vStar‖ := by
        calc ‖v (k + 1) - vStar‖ ≤ L_Ξ * C_Ξ * ‖v k - vStar‖ ^ 2 := hquad
          _ = (L_Ξ * C_Ξ * ‖v k - vStar‖) * ‖v k - vStar‖ := by ring
          _ ≤ (L_Ξ * C_Ξ * ‖v 0 - vStar‖) * ‖v k - vStar‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le0 (by positivity))
              (norm_nonneg _)
      have hlt_ball : v (k + 1) ∈ Metric.ball vStar ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hk_dist : ‖v k - vStar‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hk_ball
        calc ‖v (k + 1) - vStar‖ ≤ δ * ‖v k - vStar‖ := hlin
          _ ≤ 1 * ‖v k - vStar‖ := mul_le_mul_of_nonneg_right hv0_rate.le (norm_nonneg _)
          _ = ‖v k - vStar‖ := one_mul _
          _ < ρ := hk_dist
      refine ⟨hlt_ball, ?_⟩
      calc ‖v (k + 1) - vStar‖ ≤ δ * ‖v k - vStar‖ := hlin
        _ ≤ δ * (δ ^ k * ‖v 0 - vStar‖) := mul_le_mul_of_nonneg_left hk_pow hδ₀
        _ = δ ^ (k + 1) * ‖v 0 - vStar‖ := by rw [pow_succ']; dsimp only [δ]; ring
  have hBall_all : ∀ k : ℕ, v k ∈ Metric.ball vStar ρ := fun k ↦ (hmain k).1
  have hPow_all : ∀ k : ℕ, ‖v k - vStar‖ ≤ δ ^ k * ‖v 0 - vStar‖ := fun k ↦ (hmain k).2
  have hQuad_all : ∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ L_Ξ * C_Ξ * ‖v k - vStar‖ ^ 2 := fun k ↦
    hstep (v k) (ξseq k) (hSeq k).1 (v (k + 1)) (hSeq k).2 (hBall (hBall_all k))
  have hLin_all : ∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ δ * ‖v k - vStar‖ := fun k ↦ by
    have hk_le0 : ‖v k - vStar‖ ≤ ‖v 0 - vStar‖ := by
      calc ‖v k - vStar‖ ≤ δ ^ k * ‖v 0 - vStar‖ := hPow_all k
        _ ≤ 1 * ‖v 0 - vStar‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hδ₀ hv0_rate.le) (norm_nonneg _)
        _ = ‖v 0 - vStar‖ := one_mul _
    calc ‖v (k + 1) - vStar‖ ≤ L_Ξ * C_Ξ * ‖v k - vStar‖ ^ 2 := hQuad_all k
      _ = (L_Ξ * C_Ξ * ‖v k - vStar‖) * ‖v k - vStar‖ := by ring
      _ ≤ (L_Ξ * C_Ξ * ‖v 0 - vStar‖) * ‖v k - vStar‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le0 (by positivity))
          (norm_nonneg _)
  have hLim : Tendsto v atTop (𝓝 vStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hPow_all ?_
    have hδ_pow : Tendsto (fun k : ℕ ↦ δ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hδ₀ hv0_rate
    simpa using hδ_pow.mul_const ‖v 0 - vStar‖
  have hSuper : Optimization.ConvergesQSuperlinearlyTo v vStar :=
    Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul_sq hLim
      (Eventually.of_forall fun k ↦ by simpa [dist_eq_norm] using hQuad_all k)
  exact ⟨hBall_all, hLin_all, hPow_all, hQuad_all, hLim, hSuper⟩

/-- Existence, uniqueness, and Q-quadratic convergence for a semismooth Newton selection `ξsel`:
when each `ξsel u ∈ Ξ u` is bijective with inverse Lipschitz modulus `L_Ξ ≥ 0`, strong
semismoothness holds on `U' ⊇ Metric.ball vStar ρ`, and `v₀ ∈ Metric.ball vStar ρ` satisfies
`L_Ξ * C_Ξ * ‖v₀ - vStar‖ < 1`, there exists a unique Newton trajectory from `v₀` and it
converges Q-quadratically and Q-superlinearly to `vStar`. -/
theorem existsUnique_newtonApprox_quadratic_convergence {E : Type*} [NormedAddCommGroup E]
    {r : E → E} {vStar : E} (hrStar : r vStar = 0) {Ξ : E → Set (E → E)}
    {ξsel : E → E → E} (hξsel : ∀ u : E, ξsel u ∈ Ξ u)
    (hBij : ∀ u : E, ∀ ξ ∈ Ξ u, Function.Bijective ξ)
    {L_Ξ : ℝ} (hL₀ : 0 ≤ L_Ξ)
    (hInvLip : ∀ u : E, ∀ ξ ∈ Ξ u, ∀ d₁ d₂ : E, ‖d₁ - d₂‖ ≤ L_Ξ * ‖ξ d₁ - ξ d₂‖)
    {U' : Set E} {ρ C_Ξ : ℝ} (hBall : Metric.ball vStar ρ ⊆ U') (hC₀ : 0 ≤ C_Ξ)
    (hApprox : ∀ u ∈ U', ∀ ξ ∈ Ξ u, ‖r u + ξ (vStar - u) - r vStar‖ ≤ C_Ξ * ‖u - vStar‖ ^ 2)
    {v₀ : E} (hv0_ball : v₀ ∈ Metric.ball vStar ρ) (hv0_rate : L_Ξ * C_Ξ * ‖v₀ - vStar‖ < 1) :
    let δ := L_Ξ * C_Ξ * ‖v₀ - vStar‖
    ∃! v : ℕ → E, v 0 = v₀ ∧ (∀ k : ℕ, r (v k) + ξsel (v k) (v (k + 1) - v k) = 0) ∧
      (∀ k : ℕ, v k ∈ Metric.ball vStar ρ) ∧
      (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ δ * ‖v k - vStar‖) ∧
      (∀ k : ℕ, ‖v k - vStar‖ ≤ δ ^ k * ‖v₀ - vStar‖) ∧
      (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ L_Ξ * C_Ξ * ‖v k - vStar‖ ^ 2) ∧
      Tendsto v atTop (𝓝 vStar) ∧
      Optimization.ConvergesQSuperlinearlyTo v vStar := by
  classical
  intro δ
  let v : ℕ → E := Nat.rec v₀ (fun _ vk ↦ vk + Function.invFun (ξsel vk) (-r vk))
  have hv_step : ∀ k : ℕ, r (v k) + ξsel (v k) (v (k + 1) - v k) = 0 := fun k ↦ by
    have hvsucc : v (k + 1) = v k + Function.invFun (ξsel (v k)) (-r (v k)) := rfl
    rw [hvsucc, add_sub_cancel_left,
      Function.rightInverse_invFun (hBij (v k) (ξsel (v k)) (hξsel (v k))).2 (-r (v k)),
      add_neg_cancel]
  have hconv := newtonApprox_quadratic_convergence hrStar hL₀ hInvLip hBall hC₀ hApprox
    (ξseq := fun k ↦ ξsel (v k)) (fun k ↦ ⟨hξsel (v k), hv_step k⟩) hv0_ball hv0_rate
  refine ⟨v, ⟨rfl, hv_step, hconv⟩, ?_⟩
  rintro w ⟨hw0, hw_step, _⟩
  funext k
  induction k with
  | zero => exact hw0
  | succ k ih =>
    have h1 : ξsel (v k) (w (k + 1) - v k) = -r (v k) := by
      have hk := hw_step k
      rw [ih] at hk
      exact eq_neg_of_add_eq_zero_right hk
    have h2 : ξsel (v k) (v (k + 1) - v k) = -r (v k) :=
      eq_neg_of_add_eq_zero_right (hv_step k)
    have hinj := (hBij (v k) (ξsel (v k)) (hξsel (v k))).1 (h1.trans h2.symm)
    exact sub_left_inj.1 hinj

/-- Counterexample on a `Fin 2` risk-neutral MDP showing that requiring `v₀ ∈ U'` with
`‖v₀ - v*‖ < 1 / (L_Ξ * C_Ξ)` is insufficient without a ball containment condition
`Metric.ball v* ρ ⊆ U'`. The residual `r(v) = (1/2) • v` has unique root `v* = 0`, `U'` is open
and convex, `ξ(v, ·)` is a uniform Lipschitz homeomorphism (`1/2`-Lipschitz with `4`-Lipschitz
inverse), and `‖r v + ξ v (0 - v) - r 0‖ ≤ (5/6) * ‖v‖^2` on `U'`, yet starting at
`v₀ = (![1/10, 0]) ∈ U''` makes the sequence exit `U'` on step `1` and diverge. -/
theorem exists_literal_theorem3_counterexample_fin_two :
    let P : Fin 2 → Fin 1 → PMF (Fin 2) := fun s _ ↦ PMF.pure s
    let g : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
    let avail : Fin 2 → Finset (Fin 1) := fun _ ↦ Finset.univ
    let hAvail : ∀ s : Fin 2, (avail s).Nonempty := fun _ ↦ ⟨0, Finset.mem_univ 0⟩
    let γ : ℝ := 1 / 2
    let r : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      riskBellmanResidual expectedRisk P g avail γ hAvail
    let vStar : Fin 2 → ℝ := optRiskValue expectedRisk P g avail
      isRiskTransitionMap_expectedRisk (γ := γ) (by norm_num) (by norm_num) hAvail
    let U' : Set (Fin 2 → ℝ) := {v | -(1 / 100 : ℝ) < v 0 ∧ ‖v‖ < 1}
    let C_Ξ : ℝ := 5 / 6
    let L_Ξ : ℝ := 4
    let U'' : Set (Fin 2 → ℝ) := {v ∈ U' | ‖v - vStar‖ < 1 / (L_Ξ * C_Ξ)}
    ∃ (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (v : ℕ → Fin 2 → ℝ),
      vStar = 0 ∧
      IsOpen U' ∧ Convex ℝ U' ∧ vStar ∈ U' ∧
      (∀ u : Fin 2 → ℝ, ξ u 0 = 0 ∧ Function.Bijective (ξ u) ∧
        LipschitzWith (1 / 2 : ℝ≥0) (ξ u) ∧
        LipschitzWith (4 : ℝ≥0) (Function.invFun (ξ u))) ∧
      (∀ u ∈ U', ‖r u + ξ u (vStar - u) - r vStar‖ ≤ C_Ξ * ‖u - vStar‖ ^ 2) ∧
      v 0 ∈ U'' ∧
      (∀ k : ℕ, r (v k) + ξ (v k) (v (k + 1) - v k) = 0) ∧
      (∀ k : ℕ, 1 ≤ k → 1 / 50 ≤ ‖v k‖) ∧
      ¬ Tendsto v atTop (𝓝 vStar) := by
  classical
  intro P g avail hAvail γ r vStar U' C_Ξ L_Ξ U''
  have hvStar_zero : vStar = 0 := by
    symm
    refine optRiskValue_unique expectedRisk P g avail isRiskTransitionMap_expectedRisk
      (γ := γ) (by norm_num) (by norm_num) hAvail ?_
    ext s
    fin_cases s <;>
      simp [riskActionVal_def, expectedRisk_def, avail, P, g, PMF.pure_apply]
  have hr_eq : ∀ u : Fin 2 → ℝ, r u = (1 / 2 : ℝ) • u := fun u ↦ by
    ext s
    have hD : optRiskOp expectedRisk P g avail γ hAvail u s = (1 / 2 : ℝ) * u s := by
      fin_cases s <;>
        simp [riskActionVal_def, expectedRisk_def, avail, P, g, γ, PMF.pure_apply]
    simp only [r, riskBellmanResidual_apply, hD, Pi.smul_apply, smul_eq_mul]
    ring
  have hU'_open : IsOpen U' := by
    have h1 : IsOpen {v : Fin 2 → ℝ | -(1 / 100 : ℝ) < v 0} :=
      isOpen_lt continuous_const (continuous_apply 0)
    have h2 : IsOpen {v : Fin 2 → ℝ | ‖v‖ < 1} :=
      isOpen_lt continuous_norm continuous_const
    change IsOpen ({v : Fin 2 → ℝ | -(1 / 100 : ℝ) < v 0} ∩ {v : Fin 2 → ℝ | ‖v‖ < 1})
    exact h1.inter h2
  have hU'_convex : Convex ℝ U' := by
    refine Convex.inter (s := {v : Fin 2 → ℝ | -(1 / 100 : ℝ) < v 0})
      (t := {v : Fin 2 → ℝ | ‖v‖ < 1}) ?_ ?_
    · intro x hx y hy a b ha hb hab
      change -(1 / 100 : ℝ) < a * x 0 + b * y 0
      have hx' : -(1 / 100 : ℝ) < x 0 := hx
      have hy' : -(1 / 100 : ℝ) < y 0 := hy
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hy'
      · have h1 : a * (-(1 / 100 : ℝ)) < a * x 0 := mul_lt_mul_of_pos_left hx' ha_pos
        have h2 : b * (-(1 / 100 : ℝ)) ≤ b * y 0 := mul_le_mul_of_nonneg_left hy'.le hb
        linarith [show a * (-(1 / 100 : ℝ)) + b * (-(1 / 100 : ℝ)) = -(1 / 100 : ℝ) by
          linear_combination hab * (-(1 / 100 : ℝ))]
    · simpa [Metric.ball, dist_zero_right] using convex_ball (0 : Fin 2 → ℝ) 1
  have hvStar_U' : vStar ∈ U' := by
    rw [hvStar_zero]
    exact ⟨by norm_num, by simp⟩
  let c : (Fin 2 → ℝ) → ℝ := fun u ↦
    if u ∈ U' then 1 / 2 - (5 / 6) * min ‖u‖ (3 / 10) else -(1 / 4)
  let ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u d ↦ c u • d
  have hc_bounds : ∀ u : Fin 2 → ℝ, 1 / 4 ≤ |c u| ∧ |c u| ≤ 1 / 2 := fun u ↦ by
    by_cases hu : u ∈ U'
    · have hmin0 : 0 ≤ min ‖u‖ (3 / 10 : ℝ) := le_min (norm_nonneg u) (by norm_num)
      have hmin1 : min ‖u‖ (3 / 10 : ℝ) ≤ 3 / 10 := min_le_right _ _
      have hcu_lo : 1 / 4 ≤ c u := by simp only [c, hu, ↓reduceIte]; linarith
      have hcu_hi : c u ≤ 1 / 2 := by simp only [c, hu, ↓reduceIte]; linarith
      rw [abs_of_nonneg (by linarith)]
      exact ⟨hcu_lo, hcu_hi⟩
    · simp [c, hu]; norm_num
  have hξ_props : ∀ u : Fin 2 → ℝ, ξ u 0 = 0 ∧ Function.Bijective (ξ u) ∧
      LipschitzWith (1 / 2 : ℝ≥0) (ξ u) ∧ LipschitzWith (4 : ℝ≥0) (Function.invFun (ξ u)) := by
    intro u
    have hcu_ne : c u ≠ 0 := fun h0 ↦ by
      have := (hc_bounds u).1
      rw [h0, abs_zero] at this
      norm_num at this
    have hinj : Function.Injective (ξ u) := fun d₁ d₂ hd ↦ by
      have h := congrArg ((c u)⁻¹ • ·) hd
      simpa [ξ, smul_smul, inv_mul_cancel₀ hcu_ne] using h
    have hinv_formula : Function.invFun (ξ u) = fun y ↦ (c u)⁻¹ • y := by
      ext y s
      have heq : Function.invFun (ξ u) (ξ u ((c u)⁻¹ • y)) = (c u)⁻¹ • y :=
        Function.leftInverse_invFun hinj ((c u)⁻¹ • y)
      have hrinv : ξ u ((c u)⁻¹ • y) = y := by
        simp [ξ, smul_smul, mul_inv_cancel₀ hcu_ne]
      rw [hrinv] at heq
      exact congrFun heq s
    refine ⟨by simp [ξ], ⟨hinj, fun y ↦ ⟨(c u)⁻¹ • y, by
        simp [ξ, smul_smul, mul_inv_cancel₀ hcu_ne]⟩⟩, ?_, ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun d₁ d₂ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm]
      change ‖c u • d₁ - c u • d₂‖ ≤ (1 / 2 : ℝ) * ‖d₁ - d₂‖
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hc_bounds u).2 (norm_nonneg _)
    · rw [hinv_formula]
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm]
      change ‖(c u)⁻¹ • y₁ - (c u)⁻¹ • y₂‖ ≤ (4 : ℝ) * ‖y₁ - y₂‖
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv]
      have hinv_le : |c u|⁻¹ ≤ 4 := by
        rw [inv_eq_one_div, div_le_iff₀ (by linarith [(hc_bounds u).1])]
        linarith [(hc_bounds u).1]
      exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
  have hApprox : ∀ u ∈ U', ‖r u + ξ u (vStar - u) - r vStar‖ ≤ C_Ξ * ‖u - vStar‖ ^ 2 := by
    intro u hu
    rw [hvStar_zero, hr_eq u, hr_eq 0, smul_zero, sub_zero, sub_zero]
    have hdiff : (1 / 2 : ℝ) • u + c u • (-u) = ((5 / 6 : ℝ) * min ‖u‖ (3 / 10)) • u := by
      simp only [c, hu, ↓reduceIte]
      ext s
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
    dsimp only [ξ, C_Ξ]
    rw [zero_sub, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num)
      (le_min (norm_nonneg u) (by norm_num)))]
    calc (5 / 6 : ℝ) * min ‖u‖ (3 / 10) * ‖u‖
        ≤ (5 / 6 : ℝ) * ‖u‖ * ‖u‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
            (norm_nonneg u)
      _ = (5 / 6 : ℝ) * ‖u‖ ^ 2 := by ring
  let v0 : Fin 2 → ℝ := ![(1 / 10 : ℝ), 0]
  let v1 : Fin 2 → ℝ := ![-(1 / 50 : ℝ), 0]
  let v : ℕ → Fin 2 → ℝ
    | 0 => v0
    | k + 1 => ((3 : ℝ) ^ k) • v1
  have hv0_norm : ‖v 0‖ = 1 / 10 := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_
      fin_cases i <;> simp [v, v0]
    · calc (1 / 10 : ℝ) = ‖v 0 0‖ := by simp [v, v0]
        _ ≤ ‖v 0‖ := norm_le_pi_norm (v 0) 0
  have hv0_mem : v 0 ∈ U'' := by
    refine ⟨⟨by simp [v, v0]; norm_num, by rw [hv0_norm]; norm_num⟩, ?_⟩
    rw [hvStar_zero, sub_zero, hv0_norm]
    norm_num [L_Ξ, C_Ξ]
  have hv_not_U' : ∀ k : ℕ, 1 ≤ k → v k ∉ U' := fun k hk hmem ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h0 : -(1 / 100 : ℝ) < (v (m + 1)) 0 := hmem.1
    have hval : (v (m + 1)) 0 = (3 : ℝ) ^ m * (-(1 / 50 : ℝ)) := by simp [v, v1]
    have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith
  have hSeq : ∀ k : ℕ, r (v k) + ξ (v k) (v (k + 1) - v k) = 0 := fun k ↦ by
    cases k with
    | zero =>
      have hv0_U' : v 0 ∈ U' := hv0_mem.1
      have hc0 : c (v 0) = 5 / 12 := by
        simp only [c, hv0_U', ↓reduceIte, hv0_norm]
        rw [min_eq_left (by norm_num)]
        norm_num
      rw [hr_eq (v 0)]
      ext i
      dsimp only [ξ]
      rw [hc0]
      fin_cases i
      · simp [v, v0, v1]; norm_num
      · simp [v, v0, v1]
    | succ m =>
      have hm_not : v (m + 1) ∉ U' := hv_not_U' (m + 1) (Nat.succ_pos m)
      have hcm : c (v (m + 1)) = -(1 / 4) := by simp [c, hm_not]
      rw [hr_eq (v (m + 1))]
      ext i
      simp only [ξ, hcm, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
      change (1 / 2 : ℝ) * (((3 : ℝ) ^ m) • v1) i +
          -(1 / 4) * ((((3 : ℝ) ^ (m + 1)) • v1) i - (((3 : ℝ) ^ m) • v1) i) = 0
      simp only [Pi.smul_apply, smul_eq_mul, pow_succ]
      ring
  have hv_norm_lb : ∀ k : ℕ, 1 ≤ k → 1 / 50 ≤ ‖v k‖ := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h0 : ‖v (m + 1) 0‖ ≤ ‖v (m + 1)‖ := norm_le_pi_norm (v (m + 1)) 0
    have hval : ‖v (m + 1) 0‖ = (3 : ℝ) ^ m * (1 / 50) := by simp [v, v1]
    have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith
  have hnot_lim : ¬ Tendsto v atTop (𝓝 vStar) := fun hlim ↦ by
    rw [hvStar_zero] at hlim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (1 / 100) (by norm_num)
    have h1 := hv_norm_lb (N + 1) (Nat.succ_pos N)
    have h2 : ‖v (N + 1)‖ < 1 / 100 := by
      simpa [dist_zero_right] using hN (N + 1) (Nat.le_add_right N 1)
    linarith
  exact ⟨ξ, v, hvStar_zero, hU'_open, hU'_convex, hvStar_U', hξ_props, hApprox, hv0_mem, hSeq,
    hv_norm_lb, hnot_lim⟩

end ResidualAndTheorem3

/-! ### Worst-Case Transition Kernels, Auxiliary Operators, and Lemma 4 -/

section WorstCaseKernelAndAuxOps

variable {S A : Type*} [Fintype S]

/-- A probability mass function `q' : PMF S` is a worst-case distribution at `(q, \tilde{v})` for
`χ` if its mass vector belongs to `dualRiskArgmax χ q \tilde{v}`. -/
def IsWorstCaseDist (χ : (S → ℝ) → PMF S → ℝ) (q : PMF S) (v_tilde : S → ℝ)
    (q' : PMF S) : Prop :=
  (fun s' ↦ (q' s').toReal) ∈ dualRiskArgmax χ q v_tilde

theorem isWorstCaseDist_def (χ : (S → ℝ) → PMF S → ℝ) (q : PMF S) (v_tilde : S → ℝ)
    (q' : PMF S) :
    IsWorstCaseDist χ q v_tilde q' =
      ((fun s' ↦ (q' s').toReal) ∈ dualRiskArgmax χ q v_tilde) := rfl

@[simp, grind =]
theorem isWorstCaseDist_iff {χ : (S → ℝ) → PMF S → ℝ} {q : PMF S} {v_tilde : S → ℝ}
    {q' : PMF S} :
    IsWorstCaseDist χ q v_tilde q' ↔
      (fun s' ↦ (q' s').toReal) ∈ dualRiskSet χ q ∧
        v_tilde ⬝ᵥ (fun s' ↦ (q' s').toReal) = χ v_tilde q :=
  Iff.rfl

/-- A controlled kernel `K : S → A → PMF S` is a worst-case kernel at `\tilde{v}` if `K s a`
belongs to `dualRiskArgmax χ (P s a) \tilde{v}` for every admissible `(s, a)`. -/
def IsWorstCaseKernel (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (avail : S → Finset A)
    (v_tilde : S → ℝ) (K : S → A → PMF S) : Prop :=
  ∀ s : S, ∀ a ∈ avail s, IsWorstCaseDist χ (P s a) v_tilde (K s a)

theorem isWorstCaseKernel_def (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (avail : S → Finset A) (v_tilde : S → ℝ) (K : S → A → PMF S) :
    IsWorstCaseKernel χ P avail v_tilde K =
      ∀ s : S, ∀ a ∈ avail s, IsWorstCaseDist χ (P s a) v_tilde (K s a) := rfl

@[simp, grind =]
theorem isWorstCaseKernel_iff {χ : (S → ℝ) → PMF S → ℝ} {P : S → A → PMF S}
    {avail : S → Finset A} {v_tilde : S → ℝ} {K : S → A → PMF S} :
    IsWorstCaseKernel χ P avail v_tilde K ↔
      ∀ s : S, ∀ a ∈ avail s, IsWorstCaseDist χ (P s a) v_tilde (K s a) := Iff.rfl

/-- Convert a probability vector `p : S → ℝ` (`Matrix.IsProbVec p`) into a `PMF S`. -/
noncomputable def probVecToPMF {p : S → ℝ} (hp : Matrix.IsProbVec p) : PMF S :=
  PMF.ofFintype (fun s ↦ ENNReal.ofReal (p s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hp.nonneg s), hp.sum_eq_one, ENNReal.ofReal_one])

@[simp]
theorem probVecToPMF_toReal {p : S → ℝ} (hp : Matrix.IsProbVec p) (s : S) :
    (probVecToPMF hp s).toReal = p s := by
  simp [probVecToPMF, ENNReal.toReal_ofReal (hp.nonneg s)]

/-- Existence of a worst-case kernel `K` achieving the credal dual supremum at every admissible
state-action pair for any vector `\tilde{v}`. -/
theorem exists_isWorstCaseKernel {χ : (S → ℝ) → PMF S → ℝ} (hχ : IsRiskTransitionMap χ)
    (P : S → A → PMF S) (avail : S → Finset A) (v_tilde : S → ℝ) :
    ∃ K : S → A → PMF S, IsWorstCaseKernel χ P avail v_tilde K := by
  have hsa : ∀ s : S, ∀ a : A, ∃ q' : PMF S, IsWorstCaseDist χ (P s a) v_tilde q' := fun s a ↦ by
    obtain ⟨p, hp_set, hp_eq⟩ := exists_mem_dualRiskSet_dotProduct_eq hχ (P s a) v_tilde
    refine ⟨probVecToPMF hp_set.1, ?_⟩
    have hfun : (fun s' ↦ (probVecToPMF hp_set.1 s').toReal) = p :=
      funext (probVecToPMF_toReal hp_set.1)
    rw [isWorstCaseDist_iff, hfun]
    exact ⟨hp_set, hp_eq⟩
  choose K hK using hsa
  exact ⟨K, fun s a _ ↦ hK s a⟩

end WorstCaseKernelAndAuxOps

section WorstCaseKernelMatrixDef

variable {S A : Type*}

/-- Transition probability matrix `P_π^{\tilde{v}}` associated with kernel `K` and policy `π`. -/
noncomputable def worstCaseKernelMatrix {avail : S → Finset A} (K : S → A → PMF S)
    (π : RiskPolicy avail) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ (K s (π.act s) s').toReal

theorem worstCaseKernelMatrix_def {avail : S → Finset A} (K : S → A → PMF S)
    (π : RiskPolicy avail) :
    worstCaseKernelMatrix K π = Matrix.of fun s s' ↦ (K s (π.act s) s').toReal := rfl

@[simp, grind =]
theorem worstCaseKernelMatrix_apply {avail : S → Finset A} (K : S → A → PMF S)
    (π : RiskPolicy avail) (s s' : S) :
    worstCaseKernelMatrix K π s s' = (K s (π.act s) s').toReal := rfl

end WorstCaseKernelMatrixDef

section AuxOpsAndLemma4

variable {S A : Type*} [Fintype S]

/-- For every policy `π`, `worstCaseKernelMatrix K π` is row-stochastic. -/
theorem worstCaseKernelMatrix_mem_rowStochastic [DecidableEq S] {avail : S → Finset A}
    (K : S → A → PMF S) (π : RiskPolicy avail) :
    worstCaseKernelMatrix K π ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun s ↦ PMF.sum_toReal_eq_one _⟩

/-- Uniform `(1 - γ)⁻¹` supremum-norm resolvent bound for any row-stochastic matrix `M`:
`‖(1 - γ • M)⁻¹ *ᵥ u‖ ≤ (1 - γ)⁻¹ * ‖u‖` for `0 ≤ γ < 1`. -/
theorem norm_inv_one_sub_smul_mulVec_le [DecidableEq S] {M : Matrix S S ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (u : S → ℝ) :
    ‖((1 : Matrix S S ℝ) - γ • M)⁻¹ *ᵥ u‖ ≤ (1 - γ)⁻¹ * ‖u‖ := by
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ₁
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.2 h1γ.le) (norm_nonneg u))).2 fun i ↦ ?_
  have hne : Nonempty S := ⟨i⟩
  have hnn : ∀ j : S, 0 ≤ ((1 : Matrix S S ℝ) - γ • M)⁻¹ i j := fun j ↦
    Matrix.inv_one_sub_smul_nonneg_of_mem_rowStochastic hM ⟨hγ₀, hγ₁⟩ i j
  have hrow : ∑ j : S, ((1 : Matrix S S ℝ) - γ • M)⁻¹ i j = (1 - γ)⁻¹ := by
    have h1 := congrFun (Matrix.inv_one_sub_smul_mulVec_one hM (abs_lt.2 ⟨by linarith, hγ₁⟩)) i
    simpa [Matrix.mulVec, dotProduct] using h1
  calc ‖(((1 : Matrix S S ℝ) - γ • M)⁻¹ *ᵥ u) i‖
      = |∑ j : S, ((1 : Matrix S S ℝ) - γ • M)⁻¹ i j * u j| := rfl
    _ ≤ ∑ j : S, |((1 : Matrix S S ℝ) - γ • M)⁻¹ i j * u j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : S, ((1 : Matrix S S ℝ) - γ • M)⁻¹ i j * ‖u‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (hnn j)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u j) (hnn j)
    _ = (1 - γ)⁻¹ * ‖u‖ := by rw [← Finset.sum_mul, hrow]

/-- Auxiliary optimal risk-neutral Bellman operator `T^{\tilde{v}}` associated with transition
kernel `P_K`. -/
noncomputable def auxOptRiskOp (P_K : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty) (v : S → ℝ) : S → ℝ :=
  optRiskOp expectedRisk P_K g avail γ hAvail v

theorem auxOptRiskOp_def (P_K : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty) (v : S → ℝ) :
    auxOptRiskOp P_K g avail γ hAvail v = optRiskOp expectedRisk P_K g avail γ hAvail v := rfl

@[simp, grind =]
theorem auxOptRiskOp_apply (P_K : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty) (v : S → ℝ) (s : S) :
    auxOptRiskOp P_K g avail γ hAvail v s =
      (avail s).inf' (hAvail s) (fun a ↦ g s a + γ * expectedRisk v (P_K s a)) := rfl

/-- Auxiliary policy risk-neutral Bellman operator `T^{\tilde{v}}_π` associated with transition
kernel `P_K`. -/
noncomputable def auxPolicyRiskOp (P_K : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    (γ : ℝ) (π : RiskPolicy avail) (v : S → ℝ) : S → ℝ :=
  policyRiskOp expectedRisk P_K g avail γ π v

theorem auxPolicyRiskOp_def (P_K : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    (γ : ℝ) (π : RiskPolicy avail) (v : S → ℝ) :
    auxPolicyRiskOp P_K g avail γ π v = policyRiskOp expectedRisk P_K g avail γ π v := rfl

@[simp, grind =]
theorem auxPolicyRiskOp_apply (P_K : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    (γ : ℝ) (π : RiskPolicy avail) (v : S → ℝ) (s : S) :
    auxPolicyRiskOp P_K g avail γ π v s =
      g s (π.act s) + γ * expectedRisk v (P_K s (π.act s)) := rfl

/-- Matrix-vector form of the auxiliary policy operator `T^v_π`. -/
theorem auxPolicyRiskOp_eq_add_smul_mulVec (P_K : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (π : RiskPolicy avail) (v : S → ℝ) :
    auxPolicyRiskOp P_K g avail γ π v =
      (fun s ↦ g s (π.act s)) + γ • (worstCaseKernelMatrix P_K π *ᵥ v) := by
  ext s
  simp only [auxPolicyRiskOp_apply, expectedRisk_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, worstCaseKernelMatrix_apply]
  congr 2
  exact Finset.sum_congr rfl fun s' _ ↦ mul_comm _ _

/-- Operator lower-bound comparison: for any worst-case kernel `K` at `\tilde{v}`,
`auxOptRiskOp K g avail γ hAvail v ≤ optRiskOp χ P g avail γ hAvail v` whenever `0 ≤ γ`. -/
theorem auxOptRiskOp_le_optRiskOp {χ : (S → ℝ) → PMF S → ℝ} {P K : S → A → PMF S}
    (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hAvail : ∀ s : S, (avail s).Nonempty) {v_tilde : S → ℝ}
    (hK : IsWorstCaseKernel χ P avail v_tilde K) (v : S → ℝ) :
    auxOptRiskOp K g avail γ hAvail v ≤ optRiskOp χ P g avail γ hAvail v := by
  intro s
  refine Finset.le_inf' (hAvail s) _ fun a ha ↦ ?_
  have hact : riskActionVal expectedRisk K g γ v s a ≤ riskActionVal χ P g γ v s a := by
    rw [riskActionVal_def, riskActionVal_def]
    have hdot : expectedRisk v (K s a) ≤ χ v (P s a) := by
      have hk := ((hK s a ha).1.2 v)
      simpa [expectedRisk_def, dotProduct] using hk
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdot hγ₀)
  exact (Finset.inf'_le (f := fun b ↦ riskActionVal expectedRisk K g γ v s b) ha).trans hact

/-- Coincidence at `\tilde{v}`: for any worst-case kernel `K` at `\tilde{v}`,
`auxOptRiskOp K g avail γ hAvail v_tilde = optRiskOp χ P g avail γ hAvail v_tilde`. -/
theorem auxOptRiskOp_self_eq {χ : (S → ℝ) → PMF S → ℝ} {P K : S → A → PMF S}
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    {v_tilde : S → ℝ} (hK : IsWorstCaseKernel χ P avail v_tilde K) :
    auxOptRiskOp K g avail γ hAvail v_tilde = optRiskOp χ P g avail γ hAvail v_tilde := by
  ext s
  refine Finset.inf'_congr (hAvail s) rfl fun a ha ↦ ?_
  have heq : expectedRisk v_tilde (K s a) = χ v_tilde (P s a) := by
    simpa [expectedRisk_def, dotProduct] using (hK s a ha).2
  simp [riskActionVal_def, heq]

/-- Policywise inequality `T^{\tilde{v}}_π v ≤ D_π v` for `0 ≤ γ`. -/
theorem auxPolicyRiskOp_le_policyRiskOp {χ : (S → ℝ) → PMF S → ℝ} {P K : S → A → PMF S}
    (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {v_tilde : S → ℝ} (hK : IsWorstCaseKernel χ P avail v_tilde K)
    (π : RiskPolicy avail) (v : S → ℝ) :
    auxPolicyRiskOp K g avail γ π v ≤ policyRiskOp χ P g avail γ π v := by
  intro s
  have hdot : expectedRisk v (K s (π.act s)) ≤ χ v (P s (π.act s)) := by
    simpa [expectedRisk_def, dotProduct] using (hK s (π.act s) (π.mem s)).1.2 v
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdot hγ₀)

/-- Policywise equality at `\tilde{v}`: `T^{\tilde{v}}_π \tilde{v} = D_π \tilde{v}`. -/
theorem auxPolicyRiskOp_self_eq {χ : (S → ℝ) → PMF S → ℝ} {P K : S → A → PMF S}
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) {v_tilde : S → ℝ}
    (hK : IsWorstCaseKernel χ P avail v_tilde K) (π : RiskPolicy avail) :
    auxPolicyRiskOp K g avail γ π v_tilde = policyRiskOp χ P g avail γ π v_tilde := by
  ext s
  have heq : expectedRisk v_tilde (K s (π.act s)) = χ v_tilde (P s (π.act s)) := by
    simpa [expectedRisk_def, dotProduct] using (hK s (π.act s) (π.mem s)).2
  simp [auxPolicyRiskOp_apply, policyRiskOp_apply, heq]

/-- Monotonicity of `auxOptRiskOp` for `0 ≤ γ`. -/
theorem auxOptRiskOp_mono (K : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hAvail : ∀ s : S, (avail s).Nonempty) :
    Monotone (auxOptRiskOp K g avail γ hAvail) :=
  optRiskOp_mono expectedRisk K g avail isRiskTransitionMap_expectedRisk hγ₀ hAvail

/-- Constant-shift equivariance of `auxOptRiskOp`. -/
theorem auxOptRiskOp_add_const (K : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty) (v : S → ℝ) (b : ℝ) :
    auxOptRiskOp K g avail γ hAvail (v + Function.const S b) =
      auxOptRiskOp K g avail γ hAvail v + Function.const S (γ * b) :=
  optRiskOp_add_const expectedRisk K g avail isRiskTransitionMap_expectedRisk γ hAvail v b

/-- Supremum-norm `γ`-Lipschitz contraction bound for `auxOptRiskOp`. -/
theorem norm_auxOptRiskOp_sub_le (K : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hAvail : ∀ s : S, (avail s).Nonempty) (v w : S → ℝ) :
    ‖auxOptRiskOp K g avail γ hAvail v - auxOptRiskOp K g avail γ hAvail w‖ ≤ γ * ‖v - w‖ :=
  norm_optRiskOp_sub_le expectedRisk K g avail isRiskTransitionMap_expectedRisk hγ₀ hAvail v w

/-- `auxOptRiskOp` is a Banach `γ`-contraction for `0 ≤ γ < 1`. -/
theorem contractingWith_auxOptRiskOp (K : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (auxOptRiskOp K g avail γ hAvail) :=
  contractingWith_optRiskOp expectedRisk K g avail isRiskTransitionMap_expectedRisk hγ₀ hγ₁ hAvail

/-- Unique fixed point of `auxOptRiskOp` (the optimal risk-neutral cost for kernel `K`). -/
noncomputable def auxOptRiskValue (K : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) : S → ℝ :=
  optRiskValue expectedRisk K g avail isRiskTransitionMap_expectedRisk hγ₀ hγ₁ hAvail

@[simp, grind =]
theorem auxOptRiskOp_auxOptRiskValue (K : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) :
    auxOptRiskOp K g avail γ hAvail (auxOptRiskValue K g avail hγ₀ hγ₁ hAvail) =
      auxOptRiskValue K g avail hγ₀ hγ₁ hAvail :=
  optRiskOp_optRiskValue expectedRisk K g avail isRiskTransitionMap_expectedRisk hγ₀ hγ₁ hAvail

/-- Uniqueness of `auxOptRiskValue` among fixed points of `auxOptRiskOp`. -/
theorem auxOptRiskValue_unique (K : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) {v : S → ℝ}
    (hv : auxOptRiskOp K g avail γ hAvail v = v) :
    v = auxOptRiskValue K g avail hγ₀ hγ₁ hAvail :=
  optRiskValue_unique expectedRisk K g avail isRiskTransitionMap_expectedRisk hγ₀ hγ₁ hAvail hv

/-- Monotonicity of `auxPolicyRiskOp` for `0 ≤ γ`. -/
theorem auxPolicyRiskOp_mono (K : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : RiskPolicy avail) :
    Monotone (auxPolicyRiskOp K g avail γ π) :=
  policyRiskOp_mono expectedRisk K g avail isRiskTransitionMap_expectedRisk hγ₀ π

/-- Constant-shift equivariance of `auxPolicyRiskOp`. -/
theorem auxPolicyRiskOp_add_const (K : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    (γ : ℝ) (π : RiskPolicy avail) (v : S → ℝ) (b : ℝ) :
    auxPolicyRiskOp K g avail γ π (v + Function.const S b) =
      auxPolicyRiskOp K g avail γ π v + Function.const S (γ * b) :=
  policyRiskOp_add_const expectedRisk K g avail isRiskTransitionMap_expectedRisk γ π v b

/-- Supremum-norm `γ`-Lipschitz contraction bound for `auxPolicyRiskOp`. -/
theorem norm_auxPolicyRiskOp_sub_le (K : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : RiskPolicy avail) (v w : S → ℝ) :
    ‖auxPolicyRiskOp K g avail γ π v - auxPolicyRiskOp K g avail γ π w‖ ≤ γ * ‖v - w‖ :=
  norm_policyRiskOp_sub_le expectedRisk K g avail isRiskTransitionMap_expectedRisk hγ₀ π v w

/-- `auxPolicyRiskOp` is a Banach `γ`-contraction for `0 ≤ γ < 1`. -/
theorem contractingWith_auxPolicyRiskOp (K : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : RiskPolicy avail) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (auxPolicyRiskOp K g avail γ π) :=
  contractingWith_policyRiskOp expectedRisk K g avail isRiskTransitionMap_expectedRisk hγ₀ hγ₁ π

/-- Unique fixed point of `auxPolicyRiskOp` (the risk-neutral cost of `π` under kernel `K`). -/
noncomputable def auxPolicyRiskValue (K : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : RiskPolicy avail) : S → ℝ :=
  policyRiskValue expectedRisk K g avail isRiskTransitionMap_expectedRisk hγ₀ hγ₁ π

@[simp, grind =]
theorem auxPolicyRiskOp_auxPolicyRiskValue (K : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : RiskPolicy avail) :
    auxPolicyRiskOp K g avail γ π (auxPolicyRiskValue K g avail hγ₀ hγ₁ π) =
      auxPolicyRiskValue K g avail hγ₀ hγ₁ π :=
  policyRiskOp_policyRiskValue expectedRisk K g avail isRiskTransitionMap_expectedRisk hγ₀ hγ₁ π

/-- Uniqueness of `auxPolicyRiskValue` among fixed points of `auxPolicyRiskOp`. -/
theorem auxPolicyRiskValue_unique (K : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : RiskPolicy avail) {v : S → ℝ}
    (hv : auxPolicyRiskOp K g avail γ π v = v) :
    v = auxPolicyRiskValue K g avail hγ₀ hγ₁ π :=
  policyRiskValue_unique expectedRisk K g avail isRiskTransitionMap_expectedRisk hγ₀ hγ₁ π hv

/-- Risk-neutral bridge: `auxPolicyRiskValue` equals `-ProbabilityTheory.policyValue` for `-g`. -/
theorem auxPolicyRiskValue_eq_neg_policyValue (K : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : RiskPolicy avail) :
    auxPolicyRiskValue K g avail hγ₀ hγ₁ π = -policyValue K (-g) hγ₀ hγ₁ π.act :=
  policyRiskValue_expectedRisk K g avail hγ₀ hγ₁ π

/-- Risk-neutral bridge: when all actions are allowed, `auxOptRiskValue` equals
`-ProbabilityTheory.optValue` for `-g`. -/
theorem auxOptRiskValue_eq_neg_optValue [Fintype A] [Nonempty A] (K : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hAll : ∀ s : S, avail s = Finset.univ) (hAvail : ∀ s : S, (avail s).Nonempty) :
    auxOptRiskValue K g avail hγ₀ hγ₁ hAvail = -optValue K (-g) hγ₀ hγ₁ :=
  optRiskValue_expectedRisk_univ K g avail hγ₀ hγ₁ hAll hAvail

/-- Closed-form matrix resolvent formula for `auxPolicyRiskValue` when `0 ≤ γ < 1`. -/
theorem auxPolicyRiskValue_eq_inv_one_sub_smul_mulVec [DecidableEq S] (K : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : RiskPolicy avail) :
    auxPolicyRiskValue K g avail hγ₀ hγ₁ π =
      ((1 : Matrix S S ℝ) - γ • worstCaseKernelMatrix K π)⁻¹ *ᵥ fun s ↦ g s (π.act s) := by
  by_cases hne : Nonempty S
  · set M := worstCaseKernelMatrix K π
    have hM : M ∈ Matrix.rowStochastic ℝ S := worstCaseKernelMatrix_mem_rowStochastic K π
    have hdet : IsUnit ((1 : Matrix S S ℝ) - γ • M).det :=
      ((Matrix.isUnit_iff_isUnit_det _).1
        (Matrix.isUnit_one_sub_smul_of_mem_rowStochastic hM (abs_lt.2 ⟨by linarith, hγ₁⟩)))
    let w : S → ℝ := ((1 : Matrix S S ℝ) - γ • M)⁻¹ *ᵥ fun s ↦ g s (π.act s)
    have hw_fix : auxPolicyRiskOp K g avail γ π w = w := by
      rw [auxPolicyRiskOp_eq_add_smul_mulVec]
      have hMw : ((1 : Matrix S S ℝ) - γ • M) *ᵥ w = fun s ↦ g s (π.act s) := by
        dsimp [w]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      have hsplit : w - γ • (M *ᵥ w) = fun s ↦ g s (π.act s) := by
        simpa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] using hMw
      exact ((eq_add_of_sub_eq' hsplit).trans (add_comm _ _)).symm
    exact (auxPolicyRiskValue_unique K g avail hγ₀ hγ₁ π hw_fix).symm
  · ext s; exact False.elim (hne ⟨s⟩)

end AuxOpsAndLemma4

/-! ### Newton Approximation Families `Ξ₁`, `Ξ₂`, `Ξ₃` and Lemma 5 -/

section ApproximationFamily2Def

variable {S A : Type*}

/-- Second Newton approximation map `ξ₂(v, d) = d + D v - D_π (v + d)` with `π` greedy at `v`.
-/
def newtonApproxMap2 (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (π : RiskPolicy avail) (v d : S → ℝ) : S → ℝ :=
  d + optRiskOp χ P g avail γ hAvail v - policyRiskOp χ P g avail γ π (v + d)

theorem newtonApproxMap2_def (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (π : RiskPolicy avail) (v d : S → ℝ) :
    newtonApproxMap2 χ P g avail γ hAvail π v d =
      d + optRiskOp χ P g avail γ hAvail v - policyRiskOp χ P g avail γ π (v + d) := rfl

@[simp, grind =]
theorem newtonApproxMap2_apply (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (π : RiskPolicy avail) (v d : S → ℝ) (s : S) :
    newtonApproxMap2 χ P g avail γ hAvail π v d s =
      d s + optRiskOp χ P g avail γ hAvail v s - policyRiskOp χ P g avail γ π (v + d) s := rfl

/-- Second Newton approximation family at `v`, indexed by all greedy policies `π` at `v`. -/
def newtonApproxSet2 (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty) (v : S → ℝ) :
    Set ((S → ℝ) → (S → ℝ)) :=
  {ξ | ∃ π : RiskPolicy avail, IsRiskGreedyPolicy χ P g avail γ hAvail v π ∧
    ξ = newtonApproxMap2 χ P g avail γ hAvail π v}

end ApproximationFamily2Def

section ApproximationFamilies

variable {S A : Type*} [Fintype S]

private lemma op_sub_bijective_and_invLip {op : (S → ℝ) → (S → ℝ)} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hLip : ∀ v w : S → ℝ, ‖op v - op w‖ ≤ γ * ‖v - w‖)
    (v : S → ℝ) (base : S → ℝ) :
    let ξ : (S → ℝ) → (S → ℝ) := fun d ↦ d + base - op (v + d)
    Function.Bijective ξ ∧
    (∀ d₁ d₂ : S → ℝ, ‖d₁ - d₂‖ ≤ (1 - γ)⁻¹ * ‖ξ d₁ - ξ d₂‖) ∧
    LipschitzWith (⟨1 + γ, by linarith⟩ : ℝ≥0) ξ ∧
    LipschitzWith (⟨(1 - γ)⁻¹, inv_nonneg.2 (sub_nonneg.2 hγ₁.le)⟩ : ℝ≥0)
      (Function.invFun ξ) := by
  intro ξ
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ₁
  have hInv : ∀ d₁ d₂ : S → ℝ, ‖d₁ - d₂‖ ≤ (1 - γ)⁻¹ * ‖ξ d₁ - ξ d₂‖ := fun d₁ d₂ ↦ by
    have htri : ‖d₁ - d₂‖ - ‖op (v + d₁) - op (v + d₂)‖ ≤ ‖ξ d₁ - ξ d₂‖ := by
      have hdiff : ξ d₁ - ξ d₂ = (d₁ - d₂) - (op (v + d₁) - op (v + d₂)) := by
        dsimp [ξ]; abel
      rw [hdiff]
      exact norm_sub_norm_le _ _
    have hcontr : ‖op (v + d₁) - op (v + d₂)‖ ≤ γ * ‖d₁ - d₂‖ := by
      simpa [add_sub_add_left_eq_sub] using hLip (v + d₁) (v + d₂)
    have hmul : (1 - γ) * ‖d₁ - d₂‖ ≤ ‖ξ d₁ - ξ d₂‖ := by linarith
    exact (le_inv_mul_iff₀ h1γ).2 hmul
  have hBij : Function.Bijective ξ := by
    refine ⟨fun d₁ d₂ hd ↦ ?_, fun y ↦ ?_⟩
    · have hle := hInv d₁ d₂
      rw [hd, sub_self, norm_zero, mul_zero] at hle
      exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hle (norm_nonneg _)))
    · let F : (S → ℝ) → (S → ℝ) := fun u ↦ y + v - base + op u
      have hF : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) F := by
        refine ⟨Subtype.mk_lt_mk.2 hγ₁, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
        change dist (F u₁) (F u₂) ≤ γ * dist u₁ u₂
        have hsub : F u₁ - F u₂ = op u₁ - op u₂ := by dsimp [F]; abel
        simpa only [dist_eq_norm, hsub] using hLip u₁ u₂
      let u : S → ℝ := hF.fixedPoint F
      have hu : F u = u := hF.fixedPoint_isFixedPt
      refine ⟨u - v, ?_⟩
      dsimp [ξ]
      have hadd : v + (u - v) = u := by abel
      rw [hadd]
      have hu_eq : y + v - base + op u = u := hu
      calc u - v + base - op u = (y + v - base + op u) - v + base - op u := by rw [hu_eq]
        _ = y := by abel
  have hFwd : LipschitzWith (⟨1 + γ, by linarith⟩ : ℝ≥0) ξ := by
    refine LipschitzWith.of_dist_le_mul fun d₁ d₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : ξ d₁ - ξ d₂ = (d₁ - d₂) - (op (v + d₁) - op (v + d₂)) := by
      dsimp [ξ]; abel
    have hcontr : ‖op (v + d₁) - op (v + d₂)‖ ≤ γ * ‖d₁ - d₂‖ := by
      simpa [add_sub_add_left_eq_sub] using hLip (v + d₁) (v + d₂)
    calc ‖ξ d₁ - ξ d₂‖ ≤ ‖d₁ - d₂‖ + ‖op (v + d₁) - op (v + d₂)‖ := by
          rw [hdiff]; exact norm_sub_le _ _
      _ ≤ ‖d₁ - d₂‖ + γ * ‖d₁ - d₂‖ := add_le_add le_rfl hcontr
      _ = ((1 + γ : ℝ)) * ‖d₁ - d₂‖ := by ring
  have hInvLip_with : LipschitzWith (⟨(1 - γ)⁻¹, inv_nonneg.2 h1γ.le⟩ : ℝ≥0)
      (Function.invFun ξ) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := Function.rightInverse_invFun hBij.2 y₁
    have h2 := Function.rightInverse_invFun hBij.2 y₂
    change ‖Function.invFun ξ y₁ - Function.invFun ξ y₂‖ ≤ (1 - γ)⁻¹ * ‖y₁ - y₂‖
    simpa [h1, h2] using hInv (Function.invFun ξ y₁) (Function.invFun ξ y₂)
  exact ⟨hBij, hInv, hFwd, hInvLip_with⟩

/-- First Newton approximation map `ξ₁(v, d) = d + D v - T^v (v + d)` using worst-case kernel
`K`. -/
noncomputable def newtonApproxMap1 (χ : (S → ℝ) → PMF S → ℝ) (P K : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v d : S → ℝ) : S → ℝ :=
  d + optRiskOp χ P g avail γ hAvail v - auxOptRiskOp K g avail γ hAvail (v + d)

theorem newtonApproxMap1_def (χ : (S → ℝ) → PMF S → ℝ) (P K : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v d : S → ℝ) :
    newtonApproxMap1 χ P K g avail γ hAvail v d =
      d + optRiskOp χ P g avail γ hAvail v - auxOptRiskOp K g avail γ hAvail (v + d) := rfl

@[simp, grind =]
theorem newtonApproxMap1_apply (χ : (S → ℝ) → PMF S → ℝ) (P K : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v d : S → ℝ) (s : S) :
    newtonApproxMap1 χ P K g avail γ hAvail v d s =
      d s + optRiskOp χ P g avail γ hAvail v s - auxOptRiskOp K g avail γ hAvail (v + d) s := rfl

/-- First Newton approximation family at `v`, indexed by all worst-case kernels `K` at `v`. -/
def newtonApproxSet1 (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty) (v : S → ℝ) :
    Set ((S → ℝ) → (S → ℝ)) :=
  {ξ | ∃ K : S → A → PMF S, IsWorstCaseKernel χ P avail v K ∧
    ξ = newtonApproxMap1 χ P K g avail γ hAvail v}

/-- Third Newton approximation map `ξ₃(v, d) = d + D v - T^v_π (v + d)` with `π` greedy at `v`
and worst-case kernel `K` at `v`. -/
noncomputable def newtonApproxMap3 (χ : (S → ℝ) → PMF S → ℝ) (P K : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (π : RiskPolicy avail) (v d : S → ℝ) : S → ℝ :=
  d + optRiskOp χ P g avail γ hAvail v - auxPolicyRiskOp K g avail γ π (v + d)

theorem newtonApproxMap3_def (χ : (S → ℝ) → PMF S → ℝ) (P K : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (π : RiskPolicy avail) (v d : S → ℝ) :
    newtonApproxMap3 χ P K g avail γ hAvail π v d =
      d + optRiskOp χ P g avail γ hAvail v - auxPolicyRiskOp K g avail γ π (v + d) := rfl

@[simp, grind =]
theorem newtonApproxMap3_apply (χ : (S → ℝ) → PMF S → ℝ) (P K : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (π : RiskPolicy avail) (v d : S → ℝ) (s : S) :
    newtonApproxMap3 χ P K g avail γ hAvail π v d s =
      d s + optRiskOp χ P g avail γ hAvail v s - auxPolicyRiskOp K g avail γ π (v + d) s := rfl

/-- Third Newton approximation family at `v`, indexed by greedy policies `π` and worst-case
kernels `K` at `v`. -/
def newtonApproxSet3 (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty) (v : S → ℝ) :
    Set ((S → ℝ) → (S → ℝ)) :=
  {ξ | ∃ (K : S → A → PMF S) (π : RiskPolicy avail),
    IsWorstCaseKernel χ P avail v K ∧ IsRiskGreedyPolicy χ P g avail γ hAvail v π ∧
    ξ = newtonApproxMap3 χ P K g avail γ hAvail π v}

/-- Linear matrix formula `ξ₃(v, d) = (1 - γ • P_π^v) *ᵥ d` whenever `π` is greedy and `K` is
worst-case at `v`. -/
theorem newtonApproxMap3_eq_one_sub_smul_mulVec [DecidableEq S] {χ : (S → ℝ) → PMF S → ℝ}
    {P K : S → A → PMF S} {g : S → A → ℝ} {avail : S → Finset A} {γ : ℝ}
    {hAvail : ∀ s : S, (avail s).Nonempty} {v : S → ℝ} {π : RiskPolicy avail}
    (hK : IsWorstCaseKernel χ P avail v K) (hπ : IsRiskGreedyPolicy χ P g avail γ hAvail v π)
    (d : S → ℝ) :
    newtonApproxMap3 χ P K g avail γ hAvail π v d =
      ((1 : Matrix S S ℝ) - γ • worstCaseKernelMatrix K π) *ᵥ d := by
  have hD : optRiskOp χ P g avail γ hAvail v = auxPolicyRiskOp K g avail γ π v :=
    ((isRiskGreedyPolicy_iff _ _ _ _ _ _ _ _).1 hπ).symm.trans
      (auxPolicyRiskOp_self_eq g avail γ hK π).symm
  rw [newtonApproxMap3, hD, auxPolicyRiskOp_eq_add_smul_mulVec,
    auxPolicyRiskOp_eq_add_smul_mulVec, Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec]
  ext s
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Fundamental properties for `newtonApproxSet1`: `r(v) + ξ d = (v + d) - auxOptRiskOp ...`,
`ξ 0 = 0`, and `ξ` is a `(1 + γ)`-Lipschitz bijection with `(1 - γ)⁻¹`-Lipschitz inverse. -/
theorem newtonApproxSet1_spec {χ : (S → ℝ) → PMF S → ℝ}
    (P : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) (v : S → ℝ)
    {ξ : (S → ℝ) → (S → ℝ)} (hξ : ξ ∈ newtonApproxSet1 χ P g avail γ hAvail v) :
    ∃ K : S → A → PMF S, IsWorstCaseKernel χ P avail v K ∧
      ξ 0 = 0 ∧
      (∀ d : S → ℝ, riskBellmanResidual χ P g avail γ hAvail v + ξ d =
        (v + d) - auxOptRiskOp K g avail γ hAvail (v + d)) ∧
      Function.Bijective ξ ∧
      (∀ d₁ d₂ : S → ℝ, ‖d₁ - d₂‖ ≤ (1 - γ)⁻¹ * ‖ξ d₁ - ξ d₂‖) ∧
      LipschitzWith (⟨1 + γ, by linarith⟩ : ℝ≥0) ξ ∧
      LipschitzWith (⟨(1 - γ)⁻¹, inv_nonneg.2 (sub_nonneg.2 hγ₁.le)⟩ : ℝ≥0)
        (Function.invFun ξ) := by
  obtain ⟨K, hK, rfl⟩ := hξ
  have h0 : newtonApproxMap1 χ P K g avail γ hAvail v 0 = 0 := by
    simp [newtonApproxMap1, auxOptRiskOp_self_eq g avail γ hAvail hK]
  have hres : ∀ d : S → ℝ, riskBellmanResidual χ P g avail γ hAvail v +
      newtonApproxMap1 χ P K g avail γ hAvail v d =
      (v + d) - auxOptRiskOp K g avail γ hAvail (v + d) := fun d ↦ by
    simp only [riskBellmanResidual_def, newtonApproxMap1]
    abel
  have hbij := op_sub_bijective_and_invLip hγ₀ hγ₁
    (norm_auxOptRiskOp_sub_le K g avail hγ₀ hAvail) v (optRiskOp χ P g avail γ hAvail v)
  exact ⟨K, hK, h0, hres, hbij.1, hbij.2.1, hbij.2.2.1, hbij.2.2.2⟩

/-- Fundamental properties for `newtonApproxSet2`: `r(v) + ξ d = (v + d) - policyRiskOp ...`,
`ξ 0 = 0`, and `ξ` is a `(1 + γ)`-Lipschitz bijection with `(1 - γ)⁻¹`-Lipschitz inverse. -/
theorem newtonApproxSet2_spec {χ : (S → ℝ) → PMF S → ℝ} (hχ : IsRiskTransitionMap χ)
    (P : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) (v : S → ℝ)
    {ξ : (S → ℝ) → (S → ℝ)} (hξ : ξ ∈ newtonApproxSet2 χ P g avail γ hAvail v) :
    ∃ π : RiskPolicy avail, IsRiskGreedyPolicy χ P g avail γ hAvail v π ∧
      ξ 0 = 0 ∧
      (∀ d : S → ℝ, riskBellmanResidual χ P g avail γ hAvail v + ξ d =
        (v + d) - policyRiskOp χ P g avail γ π (v + d)) ∧
      Function.Bijective ξ ∧
      (∀ d₁ d₂ : S → ℝ, ‖d₁ - d₂‖ ≤ (1 - γ)⁻¹ * ‖ξ d₁ - ξ d₂‖) ∧
      LipschitzWith (⟨1 + γ, by linarith⟩ : ℝ≥0) ξ ∧
      LipschitzWith (⟨(1 - γ)⁻¹, inv_nonneg.2 (sub_nonneg.2 hγ₁.le)⟩ : ℝ≥0)
        (Function.invFun ξ) := by
  obtain ⟨π, hπ, rfl⟩ := hξ
  have h0 : newtonApproxMap2 χ P g avail γ hAvail π v 0 = 0 := by
    simp [newtonApproxMap2, (isRiskGreedyPolicy_iff _ _ _ _ _ _ _ _).1 hπ]
  have hres : ∀ d : S → ℝ, riskBellmanResidual χ P g avail γ hAvail v +
      newtonApproxMap2 χ P g avail γ hAvail π v d =
      (v + d) - policyRiskOp χ P g avail γ π (v + d) := fun d ↦ by
    simp only [riskBellmanResidual_def, newtonApproxMap2]
    abel
  have hbij := op_sub_bijective_and_invLip hγ₀ hγ₁
    (norm_policyRiskOp_sub_le χ P g avail hχ hγ₀ π) v (optRiskOp χ P g avail γ hAvail v)
  exact ⟨π, hπ, h0, hres, hbij.1, hbij.2.1, hbij.2.2.1, hbij.2.2.2⟩

/-- Fundamental properties for `newtonApproxSet3`: `r(v) + ξ d = (v + d) - auxPolicyRiskOp ...`,
`ξ 0 = 0`, and `ξ` is a `(1 + γ)`-Lipschitz bijection with `(1 - γ)⁻¹`-Lipschitz inverse. -/
theorem newtonApproxSet3_spec {χ : (S → ℝ) → PMF S → ℝ}
    (P : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) (v : S → ℝ)
    {ξ : (S → ℝ) → (S → ℝ)} (hξ : ξ ∈ newtonApproxSet3 χ P g avail γ hAvail v) :
    ∃ (K : S → A → PMF S) (π : RiskPolicy avail),
      IsWorstCaseKernel χ P avail v K ∧ IsRiskGreedyPolicy χ P g avail γ hAvail v π ∧
      ξ 0 = 0 ∧
      (∀ d : S → ℝ, riskBellmanResidual χ P g avail γ hAvail v + ξ d =
        (v + d) - auxPolicyRiskOp K g avail γ π (v + d)) ∧
      Function.Bijective ξ ∧
      (∀ d₁ d₂ : S → ℝ, ‖d₁ - d₂‖ ≤ (1 - γ)⁻¹ * ‖ξ d₁ - ξ d₂‖) ∧
      LipschitzWith (⟨1 + γ, by linarith⟩ : ℝ≥0) ξ ∧
      LipschitzWith (⟨(1 - γ)⁻¹, inv_nonneg.2 (sub_nonneg.2 hγ₁.le)⟩ : ℝ≥0)
        (Function.invFun ξ) := by
  obtain ⟨K, π, hK, hπ, rfl⟩ := hξ
  have h0 : newtonApproxMap3 χ P K g avail γ hAvail π v 0 = 0 := by
    simp [newtonApproxMap3, auxPolicyRiskOp_self_eq g avail γ hK π,
      (isRiskGreedyPolicy_iff _ _ _ _ _ _ _ _).1 hπ]
  have hres : ∀ d : S → ℝ, riskBellmanResidual χ P g avail γ hAvail v +
      newtonApproxMap3 χ P K g avail γ hAvail π v d =
      (v + d) - auxPolicyRiskOp K g avail γ π (v + d) := fun d ↦ by
    simp only [riskBellmanResidual_def, newtonApproxMap3]
    abel
  have hbij := op_sub_bijective_and_invLip hγ₀ hγ₁
    (norm_auxPolicyRiskOp_sub_le K g avail hγ₀ π) v (optRiskOp χ P g avail γ hAvail v)
  exact ⟨K, π, hK, hπ, h0, hres, hbij.1, hbij.2.1, hbij.2.2.1, hbij.2.2.2⟩

end ApproximationFamilies

end Papers.arxiv_2501_13612
