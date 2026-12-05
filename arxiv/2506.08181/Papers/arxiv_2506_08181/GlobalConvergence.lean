module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Gonçalves, Max L. N.
   Gonçalves, Jefferson G. Melo, "A Cubic Regularization Method for Multiobjective
   Optimization", arXiv:2506.08181 (v1), https://arxiv.org/abs/2506.08181. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08181.Algorithm1

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Worst-Case Iteration Complexity and Global Convergence of Algorithm 1 (M-CRM)

This module formalizes the `O(Δ₀ * Δ₁ * ε^(-3/2))` worst-case iteration complexity, asymptotic
vanishing of cubic displacements and weighted gradients, Pareto criticality of cluster points,
single-objective (`m = 1`) gradient convergence, and a concrete multi-step 2D bi-objective
execution trace from Subsection 3.1 of `arXiv:2506.08181v1`, proved under standard Lean axioms:

- **Complexity constants (`deltaZero`, `deltaOne`)**: exact constants `Δ₀` and `Δ₁` with positivity
  and nonnegativity properties under `HasLipschitzHessian` and `HasLowerBound`.
- **Worst-case iteration complexity**: cubic displacement sum bounds `sum_norm_next_step_cubed_le`,
  `sum_max_norm_step_cubed_le`, and `sum_norm_step_cubed_le`; `3/2`-power weighted-gradient sum
  bound `sum_norm_weightedGrad_rpow_le`; minimum weighted-gradient bound `min_norm_weightedGrad_le`
  (`O((Δ₀ * Δ₁ / (T - 1))^(2/3))`); and `ε`-approximate Pareto criticality within
  `T = max 2 (1 + ⌈Δ₀ * Δ₁ * ε^(-3/2)⌉₊)` outer iterations
  (`exists_approxParetoCritical_of_MCRMTrace`).
- **Global convergence and single-objective specialization**: `tendsto_norm_step_zero`,
  `tendsto_norm_weightedGrad_zero`, `isParetoCritical_of_clusterPt`,
  `isParetoCritical_of_tendsto_subseq`, `tendsto_norm_grad_zero_of_single_objective`, and
  `isParetoCritical_of_clusterPt_single_objective`.
- **Multi-step realizability witness (`exactQuadraticMCRMTrace`)**: concrete 2D bi-objective
  quadratic instance starting at `x₀ = (1, 1)` and `x₁ = (0, 1)` that takes a non-zero first step
  `x₁ = (0, 1) → x₂ = (0, 0)` (`‖x₂ - x₁‖ = 1`) strictly decreasing both objectives onto the Pareto
  set `[0, e₀]`.

## Main declarations

- `Papers.arxiv_2506_08181.deltaZero`, `Papers.arxiv_2506_08181.deltaOne`
- `Papers.arxiv_2506_08181.sum_norm_step_cubed_le`,
  `Papers.arxiv_2506_08181.sum_norm_weightedGrad_rpow_le`,
  `Papers.arxiv_2506_08181.min_norm_weightedGrad_le`,
  `Papers.arxiv_2506_08181.exists_approxParetoCritical_of_MCRMTrace`
- `Papers.arxiv_2506_08181.tendsto_norm_step_zero`,
  `Papers.arxiv_2506_08181.tendsto_norm_weightedGrad_zero`,
  `Papers.arxiv_2506_08181.isParetoCritical_of_clusterPt`,
  `Papers.arxiv_2506_08181.isParetoCritical_of_tendsto_subseq`,
  `Papers.arxiv_2506_08181.tendsto_norm_grad_zero_of_single_objective`
- `Papers.arxiv_2506_08181.exactQuadraticMCRMTrace`,
  `Papers.arxiv_2506_08181.exactQuadraticMCRMTrace_step_norm_eq_one`

## Source correspondence

Anchored to `manuscript_mcrm.tex` (`arXiv:2506.08181v1`,
Subsection 3.1, lines 649–730):
- Complexity constants `\label{def:delta0,1}` (lines 654–658): `deltaZero`, `deltaOne`.
- Theorem 3.3 (`\label{thm:sumNablaF_j<-Delta0}`, lines 660–714):
  `sum_norm_next_step_cubed_le`, `sum_max_norm_step_cubed_le`, `sum_norm_step_cubed_le`,
  `norm_weightedGrad_succ_le_deltaZero`, `sum_norm_weightedGrad_rpow_le`,
  `min_norm_weightedGrad_le`, `exists_approxParetoCritical_of_MCRMTrace`.
- Corollary 3.4 (`\label{cor:conv}`, lines 718–725):
  `tendsto_norm_step_zero`, `tendsto_norm_weightedGrad_zero`, `isParetoCritical_of_clusterPt`,
  `isParetoCritical_of_tendsto_subseq`.
- Remark 3.5 (scalar `m = 1`, lines 727–729):
  `tendsto_norm_grad_zero_of_single_objective`, `isParetoCritical_of_clusterPt_single_objective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_08181

open Filter Set
open scoped Topology BigOperators RealInnerProductSpace InnerProductSpace Gradient

section IterationComplexity

/-- Complexity constant
`Δ₀ := ((L + 2 * θ + (sigmaMax cfg L + 2 * κGBar + 2 * κHBar) * α) / 2) ^ (3 / 2 : ℝ)`. -/
noncomputable def deltaZero {n m : ℕ} (cfg : MCRMConfig n m) (L : ℝ) : ℝ :=
  ((L + 2 * cfg.θ + (sigmaMax cfg L + 2 * cfg.κGBar + 2 * cfg.κHBar) * cfg.α) / 2 : ℝ) ^
    (3 / 2 : ℝ)

/-- Definitional unfolding of `deltaZero`. -/
theorem deltaZero_def {n m : ℕ} (cfg : MCRMConfig n m) (L : ℝ) :
    deltaZero cfg L =
      ((L + 2 * cfg.θ + (sigmaMax cfg L + 2 * cfg.κGBar + 2 * cfg.κHBar) * cfg.α) / 2 : ℝ) ^
        (3 / 2 : ℝ) := by
  rfl

/-- Evaluation formula for `deltaZero`. -/
@[simp, grind =]
theorem deltaZero_apply {n m : ℕ} (cfg : MCRMConfig n m) (L : ℝ) :
    deltaZero cfg L =
      ((L + 2 * cfg.θ + (sigmaMax cfg L + 2 * cfg.κGBar + 2 * cfg.κHBar) * cfg.α) / 2 : ℝ) ^
        (3 / 2 : ℝ) := by
  rfl

/-- Nonnegativity `0 ≤ deltaZero cfg L` when `0 ≤ L`. -/
theorem deltaZero_nonneg {n m : ℕ} (cfg : MCRMConfig n m) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ deltaZero cfg L := by
  rw [deltaZero_def]
  have h1 : 0 ≤ sigmaMax cfg L := (sigmaMax_pos cfg hL).le
  have h2 := cfg.hθ
  have h3 := cfg.hα
  have h4 := cfg.hκG
  have h5 := cfg.hκH
  positivity

/-- Strict positivity `0 < deltaZero cfg L` when `0 ≤ L`. -/
theorem deltaZero_pos {n m : ℕ} (cfg : MCRMConfig n m) {L : ℝ} (hL : 0 ≤ L) :
    0 < deltaZero cfg L := by
  rw [deltaZero_def]
  have h1 : 0 < sigmaMax cfg L := sigmaMax_pos cfg hL
  have h2 := cfg.hθ
  have h3 := cfg.hα
  have h4 := cfg.hκG
  have h5 := cfg.hκH
  positivity

/-- Complexity constant
`Δ₁ := (24 * min_{j} (F x₁ j - F_star j)) / ((α - 1) * σ₁) + ((α + 1) / (α - 1)) * ‖x₁ - x₀‖^3`. -/
noncomputable def deltaOne {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (F_star : Fin m → ℝ) (cfg : MCRMConfig n m) :
    ℝ :=
  (24 * Finset.univ.inf' Finset.univ_nonempty fun j ↦ F cfg.x₁ j - F_star j) /
      ((cfg.α - 1) * cfg.σ₁) +
    ((cfg.α + 1) / (cfg.α - 1)) * ‖cfg.x₁ - cfg.x₀‖ ^ 3

/-- Definitional unfolding of `deltaOne`. -/
theorem deltaOne_def {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (F_star : Fin m → ℝ) (cfg : MCRMConfig n m) :
    deltaOne F F_star cfg =
      (24 * Finset.univ.inf' Finset.univ_nonempty fun j ↦ F cfg.x₁ j - F_star j) /
          ((cfg.α - 1) * cfg.σ₁) +
        ((cfg.α + 1) / (cfg.α - 1)) * ‖cfg.x₁ - cfg.x₀‖ ^ 3 := by
  rfl

/-- Evaluation formula for `deltaOne`. -/
@[simp, grind =]
theorem deltaOne_apply {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (F_star : Fin m → ℝ) (cfg : MCRMConfig n m) :
    deltaOne F F_star cfg =
      (24 * Finset.univ.inf' Finset.univ_nonempty fun j ↦ F cfg.x₁ j - F_star j) /
          ((cfg.α - 1) * cfg.σ₁) +
        ((cfg.α + 1) / (cfg.α - 1)) * ‖cfg.x₁ - cfg.x₀‖ ^ 3 := by
  rfl

/-- Nonnegativity `0 ≤ deltaOne F F_star cfg` under `HasLowerBound F F_star`. -/
theorem deltaOne_nonneg {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {F_star : Fin m → ℝ}
    (hB : HasLowerBound F F_star) (cfg : MCRMConfig n m) :
    0 ≤ deltaOne F F_star cfg := by
  rw [deltaOne_def]
  have hB' := hasLowerBound_iff.mp hB
  have hinf : 0 ≤ Finset.univ.inf' Finset.univ_nonempty fun j ↦ F cfg.x₁ j - F_star j :=
    (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ sub_nonneg.mpr (hB' j cfg.x₁)
  have hα_sub : 0 < cfg.α - 1 := sub_pos.mpr cfg.hα
  have hσ₁ := cfg.hσ₁
  have hα_pos : 0 < cfg.α := zero_lt_one.trans cfg.hα
  positivity

/-- Telescoping bound on `∑ t ∈ Finset.Icc 1 (T - 1), ‖x_{t+1} - x_t‖ ^ 3` under
`HasLowerBound F F_star` for `T ≥ 2`. -/
theorem sum_norm_next_step_cubed_le {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {F_star : Fin m → ℝ}
    (hB : HasLowerBound F F_star) {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) {T : ℕ} (hT : 2 ≤ T) :
    ∑ t ∈ Finset.Icc 1 (T - 1), ‖tr.x (t + 1) - tr.x t‖ ^ 3 ≤
      (12 * (Finset.univ.inf' Finset.univ_nonempty fun j ↦ F cfg.x₁ j - F_star j) +
          cfg.σ₁ * ‖cfg.x₁ - cfg.x₀‖ ^ 3) /
        ((cfg.α - 1) * cfg.σ₁) := by
  have hB' := hasLowerBound_iff.mp hB
  have hα_sub : 0 < cfg.α - 1 := sub_pos.mpr cfg.hα
  have hσ₁ := cfg.hσ₁
  have hden_pos : 0 < (cfg.α - 1) * cfg.σ₁ := mul_pos hα_sub hσ₁
  rw [le_div_iff₀ hden_pos, Finset.sum_mul]
  have hj_bound : ∀ j : Fin m,
      ∑ t ∈ Finset.Icc 1 (T - 1), ‖tr.x (t + 1) - tr.x t‖ ^ 3 * ((cfg.α - 1) * cfg.σ₁) ≤
        12 * (F cfg.x₁ j - F_star j) + cfg.σ₁ * ‖cfg.x₁ - cfg.x₀‖ ^ 3 := by
    intro j
    have hstep_j : ∀ t ∈ Finset.Icc 1 (T - 1),
        ((cfg.α - 1) * cfg.σ₁ / 12 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ ^ 3 +
            ((tr.σ (t + 1) / 12 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ ^ 3 -
              (tr.σ t / 12 : ℝ) * ‖tr.x t - tr.x (t - 1)‖ ^ 3) ≤
          F (tr.x t) j - F (tr.x (t + 1)) j := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hacc := isLineSearchAccepted_iff.mp (tr.hstep_accept t ht1) j
      rw [← tr.hx_next t ht1] at hacc
      have hσ_mul : cfg.α ^ tr.iAcc t * tr.σ t = cfg.α * tr.σ (t + 1) := by
        have hα_pos : 0 < cfg.α := zero_lt_one.trans cfg.hα
        rw [tr.hσ_next t ht1, ← mul_assoc, ← zpow_one_add₀ hα_pos.ne', ← zpow_natCast]
        congr 2
        omega
      have hσ_ge : cfg.σ₁ ≤ tr.σ (t + 1) := sigma_ge_sigma1 tr (t + 1) (by omega)
      have h1 :
          (cfg.α - 1) * cfg.σ₁ / 12 * ‖tr.x (t + 1) - tr.x t‖ ^ 3 ≤
            (cfg.α - 1) * tr.σ (t + 1) / 12 * ‖tr.x (t + 1) - tr.x t‖ ^ 3 := by
        have hnn : 0 ≤ ‖tr.x (t + 1) - tr.x t‖ ^ 3 := pow_nonneg (norm_nonneg _) 3
        have hα1 : 0 ≤ cfg.α - 1 := sub_nonneg.mpr cfg.hα.le
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_ge hα1) (by norm_num)) hnn
      rw [hσ_mul] at hacc
      linarith
    have hsum_step := Finset.sum_le_sum hstep_j
    have htel_F :
        ∑ t ∈ Finset.Icc 1 (T - 1), (F (tr.x t) j - F (tr.x (t + 1)) j) =
          F (tr.x 1) j - F (tr.x T) j := by
      have hIcc : ∀ k : ℕ, 1 ≤ k →
          ∑ t ∈ Finset.Icc 1 k, (F (tr.x t) j - F (tr.x (t + 1)) j) =
            F (tr.x 1) j - F (tr.x (k + 1)) j := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ m hm ihm =>
          have hmem : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext u
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hmem, Finset.sum_insert (by simp), ihm]
          ring
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ T)] using hIcc (T - 1) (by omega)
    have htel_norm :
        ∑ t ∈ Finset.Icc 1 (T - 1),
            ((tr.σ (t + 1) / 12 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ ^ 3 -
              (tr.σ t / 12 : ℝ) * ‖tr.x t - tr.x (t - 1)‖ ^ 3) =
          (tr.σ T / 12 : ℝ) * ‖tr.x T - tr.x (T - 1)‖ ^ 3 -
            (tr.σ 1 / 12 : ℝ) * ‖tr.x 1 - tr.x 0‖ ^ 3 := by
      have hIcc : ∀ k : ℕ, 1 ≤ k →
          ∑ t ∈ Finset.Icc 1 k,
              ((tr.σ (t + 1) / 12 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ ^ 3 -
                (tr.σ t / 12 : ℝ) * ‖tr.x t - tr.x (t - 1)‖ ^ 3) =
            (tr.σ (k + 1) / 12 : ℝ) * ‖tr.x (k + 1) - tr.x k‖ ^ 3 -
              (tr.σ 1 / 12 : ℝ) * ‖tr.x 1 - tr.x 0‖ ^ 3 := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ m hm ihm =>
          have hmem : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext u
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hmem, Finset.sum_insert (by simp), ihm]
          simp only [Nat.add_sub_cancel]
          ring
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ T)] using hIcc (T - 1) (by omega)
    rw [Finset.sum_add_distrib, htel_F, htel_norm] at hsum_step
    have hF_lb : F (tr.x 1) j - F (tr.x T) j ≤ F cfg.x₁ j - F_star j := by
      rw [tr.hx1]
      linarith [hB' j (tr.x T)]
    have hT_nn : 0 ≤ (tr.σ T / 12 : ℝ) * ‖tr.x T - tr.x (T - 1)‖ ^ 3 :=
      mul_nonneg (div_nonneg (sigma_pos tr (by omega)).le (by norm_num))
        (pow_nonneg (norm_nonneg _) 3)
    have h12 :
        ∑ t ∈ Finset.Icc 1 (T - 1),
            ((cfg.α - 1) * cfg.σ₁ / 12 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ ^ 3 ≤
          F cfg.x₁ j - F_star j + (cfg.σ₁ / 12 : ℝ) * ‖cfg.x₁ - cfg.x₀‖ ^ 3 := by
      have h12' :
          ∑ t ∈ Finset.Icc 1 (T - 1),
              ((cfg.α - 1) * cfg.σ₁ / 12 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ ^ 3 ≤
            F (tr.x 1) j - F (tr.x T) j + (tr.σ 1 / 12 : ℝ) * ‖tr.x 1 - tr.x 0‖ ^ 3 := by
        linarith
      rw [tr.hσ1, tr.hx1, tr.hx0] at h12'
      rw [tr.hx1] at hF_lb
      linarith
    have hrewrite :
        ∑ t ∈ Finset.Icc 1 (T - 1),
            ((cfg.α - 1) * cfg.σ₁ / 12 : ℝ) * ‖tr.x (t + 1) - tr.x t‖ ^ 3 =
          (∑ t ∈ Finset.Icc 1 (T - 1),
            ‖tr.x (t + 1) - tr.x t‖ ^ 3 * ((cfg.α - 1) * cfg.σ₁)) / 12 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      ring
    rw [hrewrite] at h12
    linarith
  have hinf := (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ hj_bound j
  obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun j : Fin m ↦ F cfg.x₁ j - F_star j
  have hmin_eq :
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ 12 * (F cfg.x₁ j - F_star j) +
        cfg.σ₁ * ‖cfg.x₁ - cfg.x₀‖ ^ 3) ≤
      12 * (Finset.univ.inf' Finset.univ_nonempty fun j ↦ F cfg.x₁ j - F_star j) +
        cfg.σ₁ * ‖cfg.x₁ - cfg.x₀‖ ^ 3 :=
    (Finset.inf'_le _ (Finset.mem_univ j0)).trans_eq (by rw [hj0])
  exact hinf.trans hmin_eq

/-- Sum of cubed max-displacements bound: under `HasLowerBound F F_star`, for `T ≥ 2`,
`∑ t ∈ Finset.Icc 1 (T - 1), max ‖x_{t+1} - x_t‖ ‖x_t - x_{t-1}‖ ^ 3 ≤ deltaOne F F_star cfg`. -/
theorem sum_max_norm_step_cubed_le {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {F_star : Fin m → ℝ}
    (hB : HasLowerBound F F_star) {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) {T : ℕ} (hT : 2 ≤ T) :
    ∑ t ∈ Finset.Icc 1 (T - 1), max ‖tr.x (t + 1) - tr.x t‖ ‖tr.x t - tr.x (t - 1)‖ ^ 3 ≤
      deltaOne F F_star cfg := by
  have hnext := sum_norm_next_step_cubed_le hB tr hT
  have hmax_le :
      ∑ t ∈ Finset.Icc 1 (T - 1), max ‖tr.x (t + 1) - tr.x t‖ ‖tr.x t - tr.x (t - 1)‖ ^ 3 ≤
        ∑ t ∈ Finset.Icc 1 (T - 1),
          (‖tr.x (t + 1) - tr.x t‖ ^ 3 + ‖tr.x t - tr.x (t - 1)‖ ^ 3) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rcases le_total ‖tr.x (t + 1) - tr.x t‖ ‖tr.x t - tr.x (t - 1)‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) 3)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) 3)
  have hshift :
      ∑ t ∈ Finset.Icc 1 (T - 1), ‖tr.x t - tr.x (t - 1)‖ ^ 3 =
        ‖cfg.x₁ - cfg.x₀‖ ^ 3 +
          ∑ t ∈ Finset.Icc 1 (T - 2), ‖tr.x (t + 1) - tr.x t‖ ^ 3 := by
    have hsplit : Finset.Icc 1 (T - 1) = insert 1 (Finset.Icc 2 (T - 1)) := by
      ext u
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, tr.hx1, tr.hx0]
    congr 1
    refine Finset.sum_bij (fun u _ ↦ u - 1) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_Icc] at hu ⊢
      omega
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [Finset.mem_Icc] at hu₁ hu₂
      omega
    · intro v hv
      refine ⟨v + 1, ?_, by simp⟩
      simp only [Finset.mem_Icc] at hv ⊢
      omega
    · intro u hu
      simp only [Finset.mem_Icc] at hu
      rw [Nat.sub_add_cancel (by omega : 1 ≤ u)]
  have hsub_le :
      ∑ t ∈ Finset.Icc 1 (T - 2), ‖tr.x (t + 1) - tr.x t‖ ^ 3 ≤
        ∑ t ∈ Finset.Icc 1 (T - 1), ‖tr.x (t + 1) - tr.x t‖ ^ 3 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun u hu ↦ by simp only [Finset.mem_Icc] at hu ⊢; omega)
      fun _ _ _ ↦ pow_nonneg (norm_nonneg _) 3
  have htwo :
      2 * ((12 * (Finset.univ.inf' Finset.univ_nonempty fun j ↦ F cfg.x₁ j - F_star j) +
          cfg.σ₁ * ‖cfg.x₁ - cfg.x₀‖ ^ 3) / ((cfg.α - 1) * cfg.σ₁)) +
        ‖cfg.x₁ - cfg.x₀‖ ^ 3 = deltaOne F F_star cfg := by
    rw [deltaOne_def]
    have hα_sub : cfg.α - 1 ≠ 0 := (sub_pos.mpr cfg.hα).ne'
    have hσ₁ : cfg.σ₁ ≠ 0 := cfg.hσ₁.ne'
    field_simp [hα_sub, hσ₁]
    ring
  rw [Finset.sum_add_distrib] at hmax_le
  have hcomb :
      ∑ t ∈ Finset.Icc 1 (T - 1), ‖tr.x (t + 1) - tr.x t‖ ^ 3 +
          ∑ t ∈ Finset.Icc 1 (T - 1), ‖tr.x t - tr.x (t - 1)‖ ^ 3 ≤
        2 * ((12 * (Finset.univ.inf' Finset.univ_nonempty fun j ↦ F cfg.x₁ j - F_star j) +
          cfg.σ₁ * ‖cfg.x₁ - cfg.x₀‖ ^ 3) / ((cfg.α - 1) * cfg.σ₁)) +
          ‖cfg.x₁ - cfg.x₀‖ ^ 3 := by
    rw [hshift]
    have h2 := hsub_le.trans hnext
    linarith
  exact hmax_le.trans (hcomb.trans_eq htwo)

/-- Cubic step-displacement summability bound: under `HasLowerBound F F_star`, for `T ≥ 2`,
`∑ t ∈ Finset.Icc 1 (T - 1), ‖x_t - x_{t-1}‖ ^ 3 ≤ deltaOne F F_star cfg`. -/
theorem sum_norm_step_cubed_le {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {F_star : Fin m → ℝ}
    (hB : HasLowerBound F F_star) {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) {T : ℕ} (hT : 2 ≤ T) :
    ∑ t ∈ Finset.Icc 1 (T - 1), ‖tr.x t - tr.x (t - 1)‖ ^ 3 ≤ deltaOne F F_star cfg := by
  have hle :
      ∑ t ∈ Finset.Icc 1 (T - 1), ‖tr.x t - tr.x (t - 1)‖ ^ 3 ≤
        ∑ t ∈ Finset.Icc 1 (T - 1), max ‖tr.x (t + 1) - tr.x t‖ ‖tr.x t - tr.x (t - 1)‖ ^ 3 :=
    Finset.sum_le_sum fun _ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 3
  exact hle.trans (sum_max_norm_step_cubed_le hB tr hT)

/-- Single-step weighted-gradient bound at `t + 1` in terms of `Δ₀^(2/3)` and the squared
max-displacement `max ‖x_{t+1} - x_t‖ ‖x_t - x_{t-1}‖ ^ 2`. -/
theorem norm_weightedGrad_succ_le_deltaZero {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {cfg : MCRMConfig n m}
    (tr : MCRMTrace F cfg) {t : ℕ} (ht : 1 ≤ t) :
    ‖∑ j : Fin m, tr.lam (t + 1) j • gradient (fun y ↦ F y j) (tr.x (t + 1))‖ ≤
      ((maxLipschitzConst L_vec + 2 * cfg.θ +
          (sigmaMax cfg (maxLipschitzConst L_vec) + 2 * cfg.κGBar + 2 * cfg.κHBar) *
            cfg.α) / 2 : ℝ) *
        max ‖tr.x (t + 1) - tr.x t‖ ‖tr.x t - tr.x (t - 1)‖ ^ 2 := by
  have hvalid := isValidInnerStep_iff.mp (tr.accepted_isValidInnerStep ht)
  rcases hvalid with ⟨_, hG, hH, hkkt⟩
  have hα_pos : 0 < cfg.α := zero_lt_one.trans cfg.hα
  have hσt_pos : 0 < tr.σ t := sigma_pos tr ht
  have hσ_reg : 0 ≤ cfg.α ^ tr.iAcc t * tr.σ t :=
    mul_nonneg (pow_nonneg hα_pos.le _) hσt_pos.le
  have hlem := norm_weightedGrad_le_of_isApproxKKTPair_max hF hσ_reg hkkt hG hH
  rw [← tr.hx_next t ht, ← tr.hlam_next t ht] at hlem
  have hσ_next_le : tr.σ (t + 1) ≤ sigmaMax cfg (maxLipschitzConst L_vec) :=
    sigma_le_sigmaMax hF tr (t + 1) (by omega)
  have hpow_i : cfg.α ^ tr.iAcc t * tr.σ t = cfg.α * tr.σ (t + 1) := by
    rw [tr.hσ_next t ht, ← mul_assoc, ← zpow_one_add₀ hα_pos.ne', ← zpow_natCast]
    congr 2
    omega
  have hinv_pow : (cfg.α ^ ((tr.iAcc t : ℤ) - 1))⁻¹ ≤ cfg.α := by
    have hpow_ge : cfg.α⁻¹ ≤ cfg.α ^ ((tr.iAcc t : ℤ) - 1) := by
      have hle : (-1 : ℤ) ≤ (tr.iAcc t : ℤ) - 1 := by omega
      simpa only [zpow_neg_one] using zpow_le_zpow_right₀ cfg.hα.le hle
    have hinv := inv_anti₀ (inv_pos.mpr hα_pos) hpow_ge
    simpa only [inv_inv] using hinv
  have hdiv_κG : cfg.κGBar / cfg.α ^ ((tr.iAcc t : ℤ) - 1) ≤ cfg.κGBar * cfg.α := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv_pow cfg.hκG
  have hdiv_κH : cfg.κHBar / cfg.α ^ ((tr.iAcc t : ℤ) - 1) ≤ cfg.κHBar * cfg.α := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv_pow cfg.hκH
  let M : ℝ := max ‖tr.x (t + 1) - tr.x t‖ ‖tr.x t - tr.x (t - 1)‖
  have hM1 : ‖tr.x (t + 1) - tr.x t‖ ≤ M := le_max_left _ _
  have hM2 : ‖tr.x t - tr.x (t - 1)‖ ≤ M := le_max_right _ _
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans hM1
  have hsq1 : ‖tr.x (t + 1) - tr.x t‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hM1 2
  have hsq2 : ‖tr.x t - tr.x (t - 1)‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hM2 2
  have hmul12 : ‖tr.x t - tr.x (t - 1)‖ * ‖tr.x (t + 1) - tr.x t‖ ≤ M ^ 2 := by
    calc
      ‖tr.x t - tr.x (t - 1)‖ * ‖tr.x (t + 1) - tr.x t‖ ≤ M * M :=
        mul_le_mul hM2 hM1 (norm_nonneg _) hM_nn
      _ = M ^ 2 := (sq M).symm
  have h1 :
      (maxLipschitzConst L_vec / 2 + cfg.α ^ tr.iAcc t * tr.σ t / 2 + cfg.θ) *
          ‖tr.x (t + 1) - tr.x t‖ ^ 2 ≤
        (maxLipschitzConst L_vec / 2 + sigmaMax cfg (maxLipschitzConst L_vec) * cfg.α / 2 +
            cfg.θ) * M ^ 2 := by
    have hcoef_le :
        maxLipschitzConst L_vec / 2 + cfg.α ^ tr.iAcc t * tr.σ t / 2 + cfg.θ ≤
          maxLipschitzConst L_vec / 2 + sigmaMax cfg (maxLipschitzConst L_vec) * cfg.α / 2 +
            cfg.θ := by
      rw [hpow_i]
      nlinarith [cfg.hα]
    have hcoef_nn :
        0 ≤ maxLipschitzConst L_vec / 2 + cfg.α ^ tr.iAcc t * tr.σ t / 2 + cfg.θ := by
      have := maxLipschitzConst_nonneg hF.nonneg
      have := cfg.hθ
      positivity
    exact mul_le_mul hcoef_le hsq1 (sq_nonneg _) (hcoef_nn.trans hcoef_le)
  have h2 :
      cfg.κGBar / cfg.α ^ ((tr.iAcc t : ℤ) - 1) * ‖tr.x t - tr.x (t - 1)‖ ^ 2 ≤
        (cfg.κGBar * cfg.α) * M ^ 2 :=
    mul_le_mul hdiv_κG hsq2 (sq_nonneg _) (mul_nonneg cfg.hκG hα_pos.le)
  have h3 :
      cfg.κHBar / cfg.α ^ ((tr.iAcc t : ℤ) - 1) * ‖tr.x t - tr.x (t - 1)‖ *
          ‖tr.x (t + 1) - tr.x t‖ ≤
        (cfg.κHBar * cfg.α) * M ^ 2 := by
    rw [mul_assoc]
    exact mul_le_mul hdiv_κH hmul12 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg cfg.hκH hα_pos.le)
  have hsum_coef :
      (maxLipschitzConst L_vec / 2 + sigmaMax cfg (maxLipschitzConst L_vec) * cfg.α / 2 +
            cfg.θ) * M ^ 2 +
          (cfg.κGBar * cfg.α) * M ^ 2 + (cfg.κHBar * cfg.α) * M ^ 2 =
        ((maxLipschitzConst L_vec + 2 * cfg.θ +
            (sigmaMax cfg (maxLipschitzConst L_vec) + 2 * cfg.κGBar + 2 * cfg.κHBar) *
              cfg.α) / 2 : ℝ) * M ^ 2 := by
    ring
  linarith

/-- Cumulative `3/2`-power weighted-gradient norm bound: under `HasLipschitzHessian F L_vec` and
`HasLowerBound F F_star`, for every `T ≥ 2`,
`∑ t ∈ Finset.Icc 2 T, ‖∑ j, λ_{t,j} ∇ F_j(x_t)‖ ^ (3 / 2 : ℝ) ≤ Δ₀ * Δ₁`. -/
theorem sum_norm_weightedGrad_rpow_le {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {F_star : Fin m → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n m} (tr : MCRMTrace F cfg) {T : ℕ} (hT : 2 ≤ T) :
    ∑ t ∈ Finset.Icc 2 T,
        ‖∑ j : Fin m, tr.lam t j • gradient (fun y ↦ F y j) (tr.x t)‖ ^ (3 / 2 : ℝ) ≤
      deltaZero cfg (maxLipschitzConst L_vec) * deltaOne F F_star cfg := by
  let L := maxLipschitzConst L_vec
  let c0 : ℝ :=
    (L + 2 * cfg.θ + (sigmaMax cfg L + 2 * cfg.κGBar + 2 * cfg.κHBar) * cfg.α) / 2
  have hc0_nn : 0 ≤ c0 := by
    have hL_nn : 0 ≤ L := maxLipschitzConst_nonneg hF.nonneg
    have h1 := (sigmaMax_pos cfg hL_nn).le
    have h2 := cfg.hθ
    have h3 := cfg.hα
    have h4 := cfg.hκG
    have h5 := cfg.hκH
    positivity
  have hshift :
      ∑ t ∈ Finset.Icc 2 T,
          ‖∑ j : Fin m, tr.lam t j • gradient (fun y ↦ F y j) (tr.x t)‖ ^ (3 / 2 : ℝ) =
        ∑ t ∈ Finset.Icc 1 (T - 1),
          ‖∑ j : Fin m, tr.lam (t + 1) j • gradient (fun y ↦ F y j) (tr.x (t + 1))‖ ^
            (3 / 2 : ℝ) := by
    refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_Icc] at ht ⊢
      omega
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_Icc] at ht₁ ht₂
      omega
    · intro s hs
      refine ⟨s + 1, ?_, by simp⟩
      simp only [Finset.mem_Icc] at hs ⊢
      omega
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]
  rw [hshift]
  have hterm_le : ∀ t ∈ Finset.Icc 1 (T - 1),
      ‖∑ j : Fin m, tr.lam (t + 1) j • gradient (fun y ↦ F y j) (tr.x (t + 1))‖ ^ (3 / 2 : ℝ) ≤
        deltaZero cfg L * max ‖tr.x (t + 1) - tr.x t‖ ‖tr.x t - tr.x (t - 1)‖ ^ 3 := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hbase := norm_weightedGrad_succ_le_deltaZero hF tr ht1
    let M : ℝ := max ‖tr.x (t + 1) - tr.x t‖ ‖tr.x t - tr.x (t - 1)‖
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
    have hrpow :
        ‖∑ j : Fin m, tr.lam (t + 1) j • gradient (fun y ↦ F y j) (tr.x (t + 1))‖ ^ (3 / 2 : ℝ) ≤
          (c0 * M ^ 2) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hbase (by norm_num)
    have hpow_eq : (c0 * M ^ 2) ^ (3 / 2 : ℝ) = deltaZero cfg L * M ^ 3 := by
      rw [Real.mul_rpow hc0_nn (sq_nonneg M), deltaZero_def]
      congr 1
      rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM_nn]
      norm_num
    exact hrpow.trans_eq hpow_eq
  calc
    ∑ t ∈ Finset.Icc 1 (T - 1),
        ‖∑ j : Fin m, tr.lam (t + 1) j • gradient (fun y ↦ F y j) (tr.x (t + 1))‖ ^ (3 / 2 : ℝ)
        ≤ ∑ t ∈ Finset.Icc 1 (T - 1),
            deltaZero cfg L * max ‖tr.x (t + 1) - tr.x t‖ ‖tr.x t - tr.x (t - 1)‖ ^ 3 :=
          Finset.sum_le_sum hterm_le
    _ = deltaZero cfg L *
          ∑ t ∈ Finset.Icc 1 (T - 1),
            max ‖tr.x (t + 1) - tr.x t‖ ‖tr.x t - tr.x (t - 1)‖ ^ 3 :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ deltaZero cfg L * deltaOne F F_star cfg :=
          mul_le_mul_of_nonneg_left (sum_max_norm_step_cubed_le hB tr hT)
            (deltaZero_nonneg cfg (maxLipschitzConst_nonneg hF.nonneg))

/-- Minimum weighted-gradient bound over `t ∈ {2, ..., T}`: for every `T ≥ 2`,
`min_{t ∈ [2, T]} ‖∑ j, λ_{t,j} ∇ F_j(x_t)‖ ≤ ((Δ₀ * Δ₁) / (T - 1)) ^ (2 / 3 : ℝ)`. -/
theorem min_norm_weightedGrad_le {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {F_star : Fin m → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n m} (tr : MCRMTrace F cfg) {T : ℕ} (hT : 2 ≤ T) :
    (Finset.Icc 2 T).inf' ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
        (fun t ↦ ‖∑ j : Fin m, tr.lam t j • gradient (fun y ↦ F y j) (tr.x t)‖) ≤
      (deltaZero cfg (maxLipschitzConst L_vec) * deltaOne F F_star cfg /
        ((T : ℝ) - 1)) ^ (2 / 3 : ℝ) := by
  let S := Finset.Icc 2 T
  have hS_ne : S.Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  let gNorm : ℕ → ℝ := fun t ↦ ‖∑ j : Fin m, tr.lam t j • gradient (fun y ↦ F y j) (tr.x t)‖
  let mVal : ℝ := S.inf' hS_ne gNorm
  have hm_nn : 0 ≤ mVal := by
    obtain ⟨t0, ht0, ht0_eq⟩ := Finset.exists_mem_eq_inf' hS_ne gNorm
    rw [show mVal = gNorm t0 from ht0_eq]
    exact norm_nonneg _
  have hsum := sum_norm_weightedGrad_rpow_le hF hB tr hT
  have hcard : (S.card : ℝ) = (T : ℝ) - 1 := by
    have hc : S.card = T - 1 := by
      dsimp only [S]
      rw [Nat.card_Icc]
      omega
    rw [hc, Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ T := Nat.ofNat_le_cast.mpr hT
    linarith
  have hmul_le :
      ((T : ℝ) - 1) * mVal ^ (3 / 2 : ℝ) ≤
        deltaZero cfg (maxLipschitzConst L_vec) * deltaOne F F_star cfg := by
    have hlow :
        ∑ _t ∈ S, mVal ^ (3 / 2 : ℝ) ≤ ∑ t ∈ S, gNorm t ^ (3 / 2 : ℝ) :=
      Finset.sum_le_sum fun t ht ↦
        Real.rpow_le_rpow hm_nn (Finset.inf'_le gNorm ht) (by norm_num)
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hlow
    exact hlow.trans hsum
  have hdiv_le :
      mVal ^ (3 / 2 : ℝ) ≤
        deltaZero cfg (maxLipschitzConst L_vec) * deltaOne F F_star cfg / ((T : ℝ) - 1) :=
    (le_div_iff₀ hT1_pos).mpr (by linarith)
  have hr23 := Real.rpow_le_rpow (Real.rpow_nonneg hm_nn _) hdiv_le (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rw [← Real.rpow_mul hm_nn, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one] at hr23
  exact hr23

/-- Worst-case `O(Δ₀ * Δ₁ * ε^(-3/2))` iteration complexity of Algorithm 1: given `ε > 0`, within
`T = max 2 (1 + ⌈Δ₀ * Δ₁ * ε^(-3/2)⌉₊)` outer iterations there exists `t ∈ Finset.Icc 2 T` such
that `tr.x t` is an `ε`-approximate Pareto critical point of `F`. -/
theorem exists_approxParetoCritical_of_MCRMTrace {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {F_star : Fin m → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n m} (tr : MCRMTrace F cfg) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Finset.Icc 2 (max 2 (1 + ⌈deltaZero cfg (maxLipschitzConst L_vec) *
        deltaOne F F_star cfg * ε ^ (-(3 / 2 : ℝ))⌉₊)),
      IsApproxParetoCritical F ε (tr.x t) := by
  let L := maxLipschitzConst L_vec
  let D : ℝ := deltaZero cfg L * deltaOne F F_star cfg
  let K : ℕ := ⌈D * ε ^ (-(3 / 2 : ℝ))⌉₊
  let T : ℕ := max 2 (1 + K)
  have hT2 : 2 ≤ T := le_max_left 2 (1 + K)
  have hD_nn : 0 ≤ D :=
    mul_nonneg (deltaZero_nonneg cfg (maxLipschitzConst_nonneg hF.nonneg))
      (deltaOne_nonneg hB cfg)
  have hmin := min_norm_weightedGrad_le hF hB tr hT2
  obtain ⟨t_min, ht_mem, ht_eq⟩ := Finset.exists_mem_eq_inf'
    ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hT2⟩⟩
    (fun t ↦ ‖∑ j : Fin m, tr.lam t j • gradient (fun y ↦ F y j) (tr.x t)‖)
  rw [ht_eq] at hmin
  have hquot_le : D / ((T : ℝ) - 1) ≤ ε ^ (3 / 2 : ℝ) := by
    have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ T := Nat.ofNat_le_cast.mpr hT2
      linarith
    have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hT1_pos]
    by_cases hK0 : K = 0
    · have hceil : D * ε ^ (-(3 / 2 : ℝ)) ≤ 0 := by
        simpa [K, hK0] using Nat.le_ceil (D * ε ^ (-(3 / 2 : ℝ)))
      have hD0 : D = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_left hceil (Real.rpow_pos_of_pos hε _)) hD_nn
      rw [hD0]
      exact mul_nonneg (Real.rpow_nonneg hε.le _) hT1_pos.le
    · have hK_le : (K : ℝ) ≤ (T : ℝ) - 1 := by
        have hTK : 1 + K ≤ T := le_max_right 2 (1 + K)
        have hTK' : (1 : ℝ) + K ≤ T := by exact_mod_cast hTK
        linarith
      have hceil := Nat.le_ceil (D * ε ^ (-(3 / 2 : ℝ)))
      calc
        D = (D * ε ^ (-(3 / 2 : ℝ))) * ε ^ (3 / 2 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hε]
          norm_num
        _ ≤ (K : ℝ) * ε ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hceil (Real.rpow_nonneg hε.le _)
        _ ≤ ((T : ℝ) - 1) * ε ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hε.le _)
        _ = ε ^ (3 / 2 : ℝ) * ((T : ℝ) - 1) := mul_comm _ _
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ T := Nat.ofNat_le_cast.mpr hT2
    linarith
  have hrhs_le : (D / ((T : ℝ) - 1)) ^ (2 / 3 : ℝ) ≤ ε := by
    have hr := Real.rpow_le_rpow (div_nonneg hD_nn hT1_pos.le) hquot_le
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul hε.le] at hr
    norm_num at hr
    exact hr
  have ht2 : 2 ≤ t_min := (Finset.mem_Icc.mp ht_mem).1
  have hprev1 : 1 ≤ t_min - 1 := by omega
  have hkkt_t := isApproxKKTPair_iff.mp
    (isValidInnerStep_iff.mp (tr.accepted_isValidInnerStep hprev1)).2.2.2
  rw [← tr.hlam_next (t_min - 1) hprev1, Nat.sub_add_cancel (by omega : 1 ≤ t_min)] at hkkt_t
  exact ⟨t_min, ht_mem,
    isApproxParetoCritical_iff.mpr ⟨tr.lam t_min, hkkt_t.2.1, hkkt_t.2.2.1, hmin.trans hrhs_le⟩⟩

end IterationComplexity

section GlobalConvergence

/-- Asymptotic step-norm convergence `‖x_t - x_{t-1}‖ → 0` as `t → ∞` under
`HasLipschitzHessian F L_vec` and `HasLowerBound F F_star`. -/
theorem tendsto_norm_step_zero {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (_hF : HasLipschitzHessian F L_vec) {F_star : Fin m → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n m} (tr : MCRMTrace F cfg) :
    Tendsto (fun t : ℕ ↦ ‖tr.x t - tr.x (t - 1)‖) atTop (𝓝 0) := by
  have hsum_bdd :
      ∀ N : ℕ, ∑ t ∈ Finset.range N, ‖tr.x (t + 1) - tr.x t‖ ^ 3 ≤ deltaOne F F_star cfg := by
    intro N
    have hsub :
        ∑ t ∈ Finset.range N, ‖tr.x (t + 1) - tr.x t‖ ^ 3 =
          ∑ t ∈ Finset.Icc 1 N, ‖tr.x t - tr.x (t - 1)‖ ^ 3 := by
      refine Finset.sum_bij (fun t _ ↦ t + 1) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_range, Finset.mem_Icc] at ht ⊢
        omega
      · intro _ _ _ _ heq
        omega
      · intro s hs
        simp only [Finset.mem_Icc] at hs
        exact ⟨s - 1, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hs.1⟩
      · intro _ _
        simp
    rw [hsub]
    have hT2 : 2 ≤ max 2 (N + 1) := le_max_left _ _
    have h1 := sum_norm_step_cubed_le hB tr hT2
    have hIcc_sub : Finset.Icc 1 N ⊆ Finset.Icc 1 (max 2 (N + 1) - 1) := by
      intro u hu
      simp only [Finset.mem_Icc] at hu ⊢
      omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub
      fun _ _ _ ↦ pow_nonneg (norm_nonneg _) 3).trans h1
  have hsumm : Summable (fun t : ℕ ↦ ‖tr.x (t + 1) - tr.x t‖ ^ 3) :=
    summable_of_sum_range_le (fun _ ↦ pow_nonneg (norm_nonneg _) 3) hsum_bdd
  have htend3 : Tendsto (fun t : ℕ ↦ ‖tr.x (t + 1) - tr.x t‖ ^ 3) atTop (𝓝 0) :=
    hsumm.tendsto_atTop_zero
  have htend_shift : Tendsto (fun t : ℕ ↦ ‖tr.x (t + 1) - tr.x t‖) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend3 (ε ^ 3) (pow_pos hε 3)
    refine ⟨N, fun t ht ↦ ?_⟩
    have hlt := hN t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)] at hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    by_contra hge
    push Not at hge
    have hp := pow_le_pow_left₀ hε.le hge 3
    linarith
  rw [Metric.tendsto_atTop] at htend_shift ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := htend_shift ε hε
  refine ⟨N + 1, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := by omega
  have hprev : N ≤ t - 1 := by omega
  simpa only [Nat.sub_add_cancel ht1] using hN (t - 1) hprev

/-- Asymptotic weighted-gradient norm convergence `‖∑ j, λ_{t,j} ∇ F_j(x_t)‖ → 0` as `t → ∞`
under `HasLipschitzHessian F L_vec` and `HasLowerBound F F_star`. -/
theorem tendsto_norm_weightedGrad_zero {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {F_star : Fin m → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n m} (tr : MCRMTrace F cfg) :
    Tendsto
      (fun t : ℕ ↦ ‖∑ j : Fin m, tr.lam t j • gradient (fun y ↦ F y j) (tr.x t)‖)
      atTop (𝓝 0) := by
  let L := maxLipschitzConst L_vec
  have hsum_bdd :
      ∀ N : ℕ,
        ∑ t ∈ Finset.range N,
            ‖∑ j : Fin m, tr.lam (t + 2) j • gradient (fun y ↦ F y j) (tr.x (t + 2))‖ ^
              (3 / 2 : ℝ) ≤
          deltaZero cfg L * deltaOne F F_star cfg := by
    intro N
    have hsub :
        ∑ t ∈ Finset.range N,
            ‖∑ j : Fin m, tr.lam (t + 2) j • gradient (fun y ↦ F y j) (tr.x (t + 2))‖ ^
              (3 / 2 : ℝ) =
          ∑ t ∈ Finset.Icc 2 (N + 1),
            ‖∑ j : Fin m, tr.lam t j • gradient (fun y ↦ F y j) (tr.x t)‖ ^ (3 / 2 : ℝ) := by
      refine Finset.sum_bij (fun t _ ↦ t + 2) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_range, Finset.mem_Icc] at ht ⊢
        omega
      · intro _ _ _ _ heq
        omega
      · intro s hs
        simp only [Finset.mem_Icc] at hs
        exact ⟨s - 2, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hs.1⟩
      · intro _ _
        rfl
    rw [hsub]
    have hT2 : 2 ≤ max 2 (N + 1) := le_max_left _ _
    have hsum := sum_norm_weightedGrad_rpow_le hF hB tr hT2
    have hIcc_sub : Finset.Icc 2 (N + 1) ⊆ Finset.Icc 2 (max 2 (N + 1)) := by
      intro u hu
      simp only [Finset.mem_Icc] at hu ⊢
      omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub
      fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _).trans hsum
  have hsumm :
      Summable (fun t : ℕ ↦
        ‖∑ j : Fin m, tr.lam (t + 2) j • gradient (fun y ↦ F y j) (tr.x (t + 2))‖ ^
          (3 / 2 : ℝ)) :=
    summable_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum_bdd
  have htend_rpow := hsumm.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend_rpow ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := htend_rpow (ε ^ (3 / 2 : ℝ)) (Real.rpow_pos_of_pos hε _)
  refine ⟨N + 2, fun t ht ↦ ?_⟩
  have hlt := hN (t - 2) (by omega)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ t), Real.dist_eq, sub_zero,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_contra hge
  push Not at hge
  have hp := Real.rpow_le_rpow hε.le hge (by norm_num : (0 : ℝ) ≤ 3 / 2)
  linarith

/-- Cluster-point Pareto criticality: under `HasLipschitzHessian F L_vec` and
`HasLowerBound F F_star`, every cluster point `xStar` of `{tr.x t}` is Pareto critical for `F`
(`Multiobjective.IsParetoCritical F xStar`). -/
theorem isParetoCritical_of_clusterPt {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {F_star : Fin m → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n m} (tr : MCRMTrace F cfg)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : MapClusterPt xStar atTop tr.x) :
    Multiobjective.IsParetoCritical F xStar := by
  have hcont_grad : ∀ j : Fin m, Continuous (fun y ↦ gradient (fun z ↦ F z j) y) := by
    intro j
    let toDualInv :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
    have heq : (fun y ↦ gradient (fun z ↦ F z j) y) =
        toDualInv ∘ fderiv ℝ (fun z ↦ F z j) := rfl
    rw [heq]
    exact toDualInv.continuous.comp ((hF.contDiff j).continuous_fderiv (by norm_num))
  let S : Set (Fin m → ℝ) :=
    {w | (∀ j : Fin m, 0 ≤ w j) ∧ ∑ j : Fin m, w j = 1}
  have hS_compact : IsCompact S := by
    have hsub : S ⊆ Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 := by
      intro w hw j _
      refine ⟨hw.1 j, ?_⟩
      calc
        w j ≤ ∑ k : Fin m, w k :=
          Finset.single_le_sum (fun k _ ↦ hw.1 k) (Finset.mem_univ j)
        _ = 1 := hw.2
    have hclosed : IsClosed S := by
      have hset : S = (⋂ j : Fin m, {w : Fin m → ℝ | 0 ≤ w j}) ∩
          {w : Fin m → ℝ | ∑ j : Fin m, w j = 1} := by
        ext w
        simp [S]
      rw [hset]
      refine IsClosed.inter ?_ ?_
      · exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)
      · exact isClosed_eq (by fun_prop : Continuous fun w : Fin m → ℝ ↦ ∑ j : Fin m, w j)
          (continuous_const : Continuous fun _ : Fin m → ℝ ↦ (1 : ℝ))
    have hcompact : IsCompact (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    exact hcompact.of_isClosed_subset hclosed hsub
  have hev_mem : ∀ᶠ t : ℕ in atTop, tr.lam t ∈ S := by
    rw [eventually_atTop]
    refine ⟨2, fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t - 1 := by omega
    have hkkt := isApproxKKTPair_iff.mp
      (isValidInnerStep_iff.mp (tr.accepted_isValidInnerStep ht1)).2.2.2
    rw [← tr.hlam_next (t - 1) ht1, Nat.sub_add_cancel (by omega : 1 ≤ t)] at hkkt
    exact ⟨hkkt.2.1, hkkt.2.2.1⟩
  have hlam_tend := tendsto_norm_weightedGrad_zero hF hB tr
  obtain ⟨u, hu_strict, hu_x⟩ := hx.tendsto_subseq
  have hu_atTop : Tendsto u atTop atTop := hu_strict.tendsto_atTop
  have hev_lam_u : ∃ᶠ k : ℕ in atTop, tr.lam (u k) ∈ S :=
    (hu_atTop.eventually hev_mem).frequently
  obtain ⟨lamStar, hlamStar_mem, v, hv_strict, hv_lam⟩ :=
    hS_compact.tendsto_subseq' hev_lam_u
  have hv_atTop : Tendsto (u ∘ v) atTop atTop := hu_atTop.comp hv_strict.tendsto_atTop
  have hcomp_x : Tendsto (fun k ↦ tr.x ((u ∘ v) k)) atTop (𝓝 xStar) :=
    hu_x.comp hv_strict.tendsto_atTop
  have hcomp_grad :
      Tendsto (fun k ↦ ∑ j : Fin m, tr.lam ((u ∘ v) k) j •
          gradient (fun y ↦ F y j) (tr.x ((u ∘ v) k)))
        atTop (𝓝 (∑ j : Fin m, lamStar j • gradient (fun y ↦ F y j) xStar)) := by
    have hcomp_term : ∀ j : Fin m,
        Tendsto (fun k ↦ tr.lam ((u ∘ v) k) j •
            gradient (fun y ↦ F y j) (tr.x ((u ∘ v) k)))
          atTop (𝓝 (lamStar j • gradient (fun y ↦ F y j) xStar)) := fun j ↦
      ((continuous_apply j).continuousAt.tendsto.comp hv_lam).smul
        ((hcont_grad j).continuousAt.tendsto.comp hcomp_x)
    classical
    induction (Finset.univ : Finset (Fin m)) using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hcomp_term a).add ih
  have hcomp_norm0 :
      Tendsto (fun k ↦ ‖∑ j : Fin m, tr.lam ((u ∘ v) k) j •
          gradient (fun y ↦ F y j) (tr.x ((u ∘ v) k))‖) atTop (𝓝 0) :=
    hlam_tend.comp hv_atTop
  have hcomp_norm_lim :
      Tendsto (fun k ↦ ‖∑ j : Fin m, tr.lam ((u ∘ v) k) j •
          gradient (fun y ↦ F y j) (tr.x ((u ∘ v) k))‖)
        atTop (𝓝 ‖∑ j : Fin m, lamStar j • gradient (fun y ↦ F y j) xStar‖) :=
    hcomp_grad.norm
  have hnorm_eq : ‖∑ j : Fin m, lamStar j • gradient (fun y ↦ F y j) xStar‖ = 0 :=
    tendsto_nhds_unique hcomp_norm_lim hcomp_norm0
  rw [Multiobjective.isParetoCritical_iff_gradient]
  exact ⟨lamStar, hlamStar_mem.1, hlamStar_mem.2, norm_eq_zero.mp hnorm_eq⟩

/-- Subsequential Pareto criticality: if `φ : ℕ → ℕ` is strictly monotone and `tr.x ∘ φ → xStar`,
then `Multiobjective.IsParetoCritical F xStar`. -/
theorem isParetoCritical_of_tendsto_subseq {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hF : HasLipschitzHessian F L_vec) {F_star : Fin m → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n m} (tr : MCRMTrace F cfg)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto (fun k ↦ tr.x (φ k)) atTop (𝓝 xStar)) :
    Multiobjective.IsParetoCritical F xStar := by
  have hcl : MapClusterPt xStar atTop tr.x := by
    have hnb : (Filter.map (tr.x ∘ φ) atTop).NeBot := Filter.map_neBot
    exact hnb.mono (le_inf hx (by rw [← Filter.map_map]; exact Filter.map_mono hφ.tendsto_atTop))
  exact isParetoCritical_of_clusterPt hF hB tr hcl

/-- Scalar (`m = 1`) gradient convergence: when `m = 1`, `‖∇ F_0(x_t)‖ → 0` as `t → ∞` along the
full sequence generated by Algorithm 1. -/
theorem tendsto_norm_grad_zero_of_single_objective {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin 1 → ℝ} {L_vec : Fin 1 → ℝ}
    (hF : HasLipschitzHessian F L_vec) {F_star : Fin 1 → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n 1} (tr : MCRMTrace F cfg) :
    Tendsto (fun t : ℕ ↦ ‖gradient (fun y ↦ F y 0) (tr.x t)‖) atTop (𝓝 0) := by
  have htend := tendsto_norm_weightedGrad_zero hF hB tr
  have hev : ∀ᶠ t : ℕ in atTop,
      ‖∑ j : Fin 1, tr.lam t j • gradient (fun y ↦ F y j) (tr.x t)‖ =
        ‖gradient (fun y ↦ F y 0) (tr.x t)‖ := by
    rw [eventually_atTop]
    refine ⟨2, fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t - 1 := by omega
    have hkkt := isApproxKKTPair_iff.mp
      (isValidInnerStep_iff.mp (tr.accepted_isValidInnerStep ht1)).2.2.2
    rw [← tr.hlam_next (t - 1) ht1, Nat.sub_add_cancel (by omega : 1 ≤ t)] at hkkt
    have hsum1 : tr.lam t 0 = 1 := by simpa using hkkt.2.2.1
    simp [hsum1]
  exact htend.congr' hev

/-- Scalar (`m = 1`) cluster-point stationarity: every cluster point `xStar` of `{tr.x t}`
satisfies `gradient (fun y ↦ F y 0) xStar = 0`. -/
theorem isParetoCritical_of_clusterPt_single_objective {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin 1 → ℝ} {L_vec : Fin 1 → ℝ}
    (hF : HasLipschitzHessian F L_vec) {F_star : Fin 1 → ℝ} (hB : HasLowerBound F F_star)
    {cfg : MCRMConfig n 1} (tr : MCRMTrace F cfg)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : MapClusterPt xStar atTop tr.x) :
    gradient (fun y ↦ F y 0) xStar = 0 := by
  have hcrit := isParetoCritical_of_clusterPt hF hB tr hx
  rw [Multiobjective.isParetoCritical_iff_gradient] at hcrit
  obtain ⟨lam, _, hsum, hgrad⟩ := hcrit
  have hlam0 : lam 0 = 1 := by simpa using hsum
  simpa [hlam0] using hgrad

end GlobalConvergence

section RealizabilityWitness

/-- Bi-objective quadratic test problem on `ℝ²`:
`F(y)_0 = (1 / 2) * ‖y‖ ^ 2` and `F(y)_1 = (1 / 2) * ‖y - e₀‖ ^ 2`. -/
noncomputable def exactQuadraticObj (y : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) : ℝ :=
  if j = 0 then (1 / 2 : ℝ) * ‖y‖ ^ 2 else (1 / 2 : ℝ) * ‖y - EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2

/-- Gradient of `exactQuadraticObj · j` at `y`. -/
theorem hasGradientAt_exactQuadraticObj (y : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    HasGradientAt (fun z ↦ exactQuadraticObj z j)
      (if j = 0 then y else y - EuclideanSpace.single 0 (1 : ℝ)) y := by
  fin_cases j
  · have hfn : (fun z ↦ exactQuadraticObj z 0) = fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
      ext z; simp [exactQuadraticObj]
    change HasGradientAt (fun z ↦ exactQuadraticObj z 0)
      (if (0 : Fin 2) = 0 then y else y - EuclideanSpace.single 0 (1 : ℝ)) y
    rw [hfn, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hasGradientAt_iff_hasFDerivAt]
    refine ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  · have hne : (1 : Fin 2) ≠ 0 := by decide
    have hfn : (fun z ↦ exactQuadraticObj z 1) =
        fun z ↦ (1 / 2 : ℝ) * ‖z - EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 := by
      ext z; simp [exactQuadraticObj, hne]
    change HasGradientAt (fun z ↦ exactQuadraticObj z 1)
      (if (1 : Fin 2) = 0 then y else y - EuclideanSpace.single 0 (1 : ℝ)) y
    rw [hfn, ite_eq_right_iff.mpr fun h ↦ absurd h hne, hasGradientAt_iff_hasFDerivAt]
    have hsub :
        HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - EuclideanSpace.single 0 (1 : ℝ))
          (ContinuousLinearMap.id ℝ _) y := (hasFDerivAt_id y).sub_const _
    have hc := ((hasStrictFDerivAt_norm_sq
      (y - EuclideanSpace.single 0 (1 : ℝ))).hasFDerivAt.comp y hsub).const_mul (1 / 2 : ℝ)
    refine hc.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, smul_eq_mul]
    ring

/-- Explicit `hessianOp` of `exactQuadraticObj · j` equals the identity operator `id`. -/
theorem hessianOp_exactQuadraticObj (y : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    hessianOp (fun z ↦ exactQuadraticObj z j) y = ContinuousLinearMap.id ℝ _ := by
  have hgrad_eq : gradient (fun w ↦ exactQuadraticObj w j) =
      fun z ↦ if j = 0 then z else z - EuclideanSpace.single 0 (1 : ℝ) :=
    funext fun z ↦ (hasGradientAt_exactQuadraticObj z j).gradient
  rw [hessianOp_def, hgrad_eq]
  fin_cases j
  · simp [fderiv_fun_id]
  · change fderiv ℝ (fun z ↦ z - EuclideanSpace.single 0 (1 : ℝ)) y = ContinuousLinearMap.id ℝ _
    exact ((hasFDerivAt_id y).sub_const _).fderiv

/-- `HasLipschitzHessian` holds on `exactQuadraticObj` with `L_vec = 0`. -/
theorem hasLipschitzHessian_exactQuadraticObj :
    HasLipschitzHessian exactQuadraticObj (fun _ ↦ (0 : ℝ)) := by
  rw [hasLipschitzHessian_iff]
  intro j
  refine ⟨?_, le_rfl, fun y z ↦ ?_⟩
  · fin_cases j
    · simp only [exactQuadraticObj]
      exact contDiff_const.mul (contDiff_norm_sq ℝ)
    · simp only [exactQuadraticObj]
      exact contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  · rw [hessianOp_exactQuadraticObj, hessianOp_exactQuadraticObj, sub_self, norm_zero, zero_mul]

/-- `HasLowerBound` holds on `exactQuadraticObj` with `F_star = 0`. -/
theorem hasLowerBound_exactQuadraticObj :
    HasLowerBound exactQuadraticObj (fun _ ↦ (0 : ℝ)) := by
  rw [hasLowerBound_iff]
  intro j y
  fin_cases j <;> simp only [exactQuadraticObj] <;> positivity

/-- Concrete `MCRMConfig` on `ℝ²` starting off the Pareto front at `x₀ = e₀ + e₁ = (1, 1)` and
`x₁ = e₁ = (0, 1)` with `σ₁ = 1`, `θ = 1`, `α = 2`, `κGBar = 0`, `κHBar = 0`. -/
noncomputable def exactQuadraticConfig : MCRMConfig 2 2 where
  x₀ := EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
  x₁ := EuclideanSpace.single 1 (1 : ℝ)
  σ₁ := 1
  θ := 1
  α := 2
  κGBar := 0
  κHBar := 0
  hσ₁ := zero_lt_one
  hθ := zero_le_one
  hα := one_lt_two
  hκG := le_rfl
  hκH := le_rfl

/-- Concrete multi-step `MCRMTrace` on `exactQuadraticObj`: at outer step `t = 1` the iterate
moves from `x₁ = (0, 1)` (outside the Pareto set `[0, e₀]`) to `x₂ = (0, 0)` on the Pareto set,
strictly decreasing both objectives (`1/2 → 0` and `1 → 1/2`), and stays at `(0, 0)` thereafter. -/
noncomputable def exactQuadraticMCRMTrace :
    MCRMTrace exactQuadraticObj exactQuadraticConfig where
  x t :=
    if t = 0 then EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
    else if t = 1 then EuclideanSpace.single 1 (1 : ℝ)
    else 0
  lam _ j := if j = 0 then 1 else 0
  σ _ := 1
  iAcc _ := 1
  gTrial t _ j := gradient (fun y ↦ exactQuadraticObj y j)
    (if t = 0 then EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
     else if t = 1 then EuclideanSpace.single 1 (1 : ℝ)
     else 0)
  hTrial _ _ _ := ContinuousLinearMap.id ℝ _
  xTrial _ _ := 0
  lamTrial _ _ j := if j = 0 then 1 else 0
  hx0 := rfl
  hx1 := rfl
  hσ1 := rfl
  hstep_valid t ht k hk hkσ := by
    have hk1 : k = 1 := by
      by_cases hk0 : k = 0
      · subst hk0
        norm_num [exactQuadraticConfig] at hkσ
      · omega
    subst hk1
    have ht0 : t ≠ 0 := by omega
    have hid_sa : IsSelfAdjoint (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro _ _
      rfl
    refine isValidInnerStep_iff.mpr ⟨hkσ, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · simp [exactQuadraticConfig]
    · rw [hessResidual_def, hessianOp_exactQuadraticObj]
      simp [exactQuadraticConfig]
    · refine isApproxKKTPair_iff.mpr ⟨?_, fun j ↦ by fin_cases j <;> norm_num, by simp, ?_⟩
      · rw [cubicModel_le_iff]
        intro j
        by_cases ht1 : t = 1
        · subst ht1
          have hg_eq : gradient (fun y ↦ exactQuadraticObj y j)
              (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
              (if j = 0 then EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
               else EuclideanSpace.single (1 : Fin 2) (1 : ℝ) -
                 EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
            (hasGradientAt_exactQuadraticObj _ j).gradient
          have he1_norm : ‖-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by simp
          rw [cubicModelComp_apply]
          simp only [exactQuadraticConfig, pow_one, mul_one, zero_sub, ContinuousLinearMap.id_apply,
            ↓reduceIte, one_ne_zero, hg_eq, he1_norm]
          fin_cases j
          · simp
            norm_num
          · have hne10 : (1 : Fin 2) ≠ 0 := by decide
            simp [hne10, inner_sub_left, EuclideanSpace.inner_single_right]
            norm_num
        · simp [cubicModelComp_apply, ht0, ht1]
      · by_cases ht1 : t = 1
        · subst ht1
          have hg0 : gradient (fun y ↦ exactQuadraticObj y 0)
              (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
              EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
            simpa using (hasGradientAt_exactQuadraticObj _ 0).gradient
          have he1_norm : ‖-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by simp
          have hcomp0 :
              gradient (cubicModelComp
                (fun j ↦ gradient (fun y ↦ exactQuadraticObj y j)
                  (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
                (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
                (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 2 0) 0 =
                -EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
            rw [gradient_cubicModelComp_of_isSelfAdjoint _ _ _ _ hid_sa 0, hg0]
            simp [he1_norm]
          simp only [exactQuadraticConfig, pow_one, mul_one, ↓reduceIte, one_ne_zero,
            Fin.sum_univ_two, one_smul, zero_smul, add_zero, hcomp0, zero_sub, he1_norm]
          norm_num
        · have hg0 : gradient (fun y ↦ exactQuadraticObj y 0) 0 = 0 := by
            simpa using (hasGradientAt_exactQuadraticObj 0 0).gradient
          have hcomp0 :
              gradient (cubicModelComp
                (fun j ↦ gradient (fun y ↦ exactQuadraticObj y j) 0)
                (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
                0 2 0) 0 = 0 := by
            rw [gradient_cubicModelComp_of_isSelfAdjoint _ _ _ _ hid_sa 0, hg0]
            simp
          simp [exactQuadraticConfig, ht0, ht1, hcomp0]
  hstep_i_ge _ _ := by norm_num [exactQuadraticConfig]
  hstep_accept t ht := by
    rw [isLineSearchAccepted_iff]
    intro j
    have ht0 : t ≠ 0 := by omega
    by_cases ht1 : t = 1
    · subst ht1
      have he1_norm : ‖-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by simp
      have he0_norm : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ) -
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ = 1 := by
        rw [show EuclideanSpace.single (1 : Fin 2) (1 : ℝ) -
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
            -EuclideanSpace.single (0 : Fin 2) (1 : ℝ) from by abel]
        simp
      simp only [exactQuadraticConfig, pow_one, mul_one, ↓reduceIte, one_ne_zero, Nat.sub_self,
        zero_sub, he1_norm, he0_norm]
      fin_cases j
      · simp [exactQuadraticObj]
        norm_num
      · have hne10 : (1 : Fin 2) ≠ 0 := by decide
        have hsq_diff :
            ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ) -
                EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp
          norm_num
        have hf1_e1 : exactQuadraticObj (EuclideanSpace.single 1 1) 1 = 1 := by
          simp only [exactQuadraticObj, hne10, ↓reduceIte, hsq_diff]
          norm_num
        have hf1_0 : exactQuadraticObj 0 1 = 1 / 2 := by
          have hn0 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - EuclideanSpace.single 0 (1 : ℝ)‖ = 1 := by
            simp
          simp only [exactQuadraticObj, hne10, ↓reduceIte, hn0]
          norm_num
        change (2 : ℝ) / 12 * 1 ^ 3 - 1 / 12 * 1 ^ 3 ≤
          exactQuadraticObj (EuclideanSpace.single 1 1) 1 - exactQuadraticObj 0 1
        rw [hf1_e1, hf1_0]
        norm_num
    · simp only [exactQuadraticConfig, ht0, ht1, ↓reduceIte, sub_self, norm_zero,
        zero_pow three_ne_zero, mul_zero, zero_sub]
      have hnn : 0 ≤ (1 / 12 : ℝ) *
          ‖-(if t - 1 = 0 then
              EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
                EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
            else if t - 1 = 1 then EuclideanSpace.single (1 : Fin 2) (1 : ℝ) else 0)‖ ^ 3 :=
        mul_nonneg (by norm_num) (pow_nonneg (norm_nonneg _) 3)
      linarith
  hstep_reject _ _ k hk hkσ := by
    exfalso
    have hk0 : k = 0 := by omega
    subst hk0
    norm_num [exactQuadraticConfig] at hkσ
  hx_next t ht := by
    have ht0 : t ≠ 0 := by omega
    simp [ht0]
  hlam_next _ _ := rfl
  hσ_next _ _ := by norm_num [exactQuadraticConfig]

/-- The concrete witness `exactQuadraticMCRMTrace` takes a genuine non-zero step of norm `1` at
outer iteration `t = 1` (`x₁ = (0, 1) → x₂ = (0, 0)`). -/
theorem exactQuadraticMCRMTrace_step_norm_eq_one :
    ‖exactQuadraticMCRMTrace.x 2 - exactQuadraticMCRMTrace.x 1‖ = 1 := by
  change ‖(0 : EuclideanSpace ℝ (Fin 2)) - EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1
  simp

end RealizabilityWitness

end Papers.arxiv_2506_08181
