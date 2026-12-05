module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kang Liu, Wei Peng, and Jianchen Hu, "Learning
based convex approximation for constrained parametric optimization", arXiv:2505.04037 (v1),
https://arxiv.org/abs/2505.04037v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2505_04037.InnerApproximationAndRelu

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences

/-!
# Outer Inexact Augmented Lagrangian Convergence to KKT Points

Outer-loop inexact Augmented Lagrangian Method (ALM) primal-dual convergence analysis for
Liu, Peng, and Hu, *"Learning based convex approximation for constrained parametric optimization"*
(`arXiv:2505.04037v1`, Appendix A.1.2):

1. **Step 1 — Primal Compactness (`inexact_alm_step1_primal_compact_subseq`)**: compactness of
   `P.domain` yields boundedness and convergent subsequences (`IsCompact.tendsto_subseq`) for
   primal iterates in `P.domain`.
2. **Penalty-Schedule Dichotomy & Interior Smooth Stationarity**:
   - `tendsto_zero_or_atTop_of_almUpdatePenaltyUncapped`: for the uncapped geometric penalty update
     `almUpdatePenaltyUncapped`, either $\rho^k \to +\infty$ or the constraint violation
     $\nu_k \to 0$.
   - `norm_grad_le_sqrt_two_mul_lip_eps`: when $y^{k+1}$ is an $\varepsilon_k$-approximate minimizer
     of an $M$-smooth function on `P.domain` at distance $> \sqrt{2 \varepsilon_k / M}$ from
     `P.domainᶜ`, one has $\|\nabla_y L_{\rho^k}(y^{k+1})\| \le \sqrt{2 M \varepsilon_k}$, bridging
     value-inexactness to gradient-inexactness on interior points.
3. **Step 2 — Dual Multiplier Boundedness (`inexact_alm_dual_bounded_along_subseq`)**: under
   `HasMFCQ` at a feasible limit point $\bar{y}$, continuity of $f, g, h$ and their gradients forces
   the effective ALM multipliers $\tilde{\mu}^k_j = \max(0, \mu^k_j + \rho^k g_j(x, y^{k+1}))$ and
   $\tilde{\lambda}^k_i = \lambda^k_i + \rho^k h_i(x, y^{k+1})$ to remain bounded whenever the
   augmented Lagrangian gradient $\nabla_y L_{\rho^k}(y^{k+1}, \mu^k, \lambda^k) \to 0$ (proved
   directly by contradiction via normalization on the unit sphere and MFCQ).
4. **Step 3 — Feasibility & KKT Stationarity (`isFeasible_limit_of_classical_alm_subseq`,
   `isKKTPoint_of_classical_alm_subseq`, `exists_convergent_subseq_isKKTPoint_classical`)**: for
   classical ALM multiplier updates ($\mu^{k+1} = \max(0, \mu^k + \rho^k g(y^{k+1}))$,
   $\lambda^{k+1} = \lambda^k + \rho^k h(y^{k+1}))$, under either $\rho^k \to +\infty$ (with
   bounded pre-update multipliers and suboptimality) or vanishing maximal constraint violation
   $\nu_k \to 0$, every primal limit point $\bar{y}$ of $(y^{k+1})$ is feasible and
   $(\mu^{k+1}, \lambda^{k+1})$ admits a convergent subsequence along which
   $(\bar{y}, \bar{\mu}, \bar{\lambda})$ satisfies all four KKT conditions (and every joint
   primal-dual limit point of $(y^{k+1}, \mu^{k+1}, \lambda^{k+1})$ is a KKT point).

Companion ReLU multiplier impact analysis, end-to-end ICNN-proxy ALM convergence, concrete 2D
joint non-vacuity, and compiling counterexamples for the implicit hypotheses noted below are
proved in `Papers/arxiv_2505_04037/ReluKktAndMainConvergence.lean`.

## Main declarations

- **Step 1, penalty dichotomy, and interior gradient bound**:
  `inexact_alm_step1_primal_compact_subseq`, `norm_grad_le_sqrt_two_mul_lip_eps`,
  `tendsto_zero_or_atTop_of_almUpdatePenaltyUncapped`.
- **Step 2 & Step 3 (MFCQ multiplier boundedness, primal feasibility, and KKT convergence)**:
  `inexact_alm_dual_bounded_along_subseq`, `isFeasible_limit_of_classical_alm_subseq`,
  `isKKTPoint_of_classical_alm_subseq`, `exists_convergent_subseq_isKKTPoint_classical`.

## Source correspondence

Formalizes compiled material from `arXiv:2505.04037v1` (`neurips_2025.tex`):

- Appendix A.1.2 (`\label{thm:inexact_alm_app}`, lines 632–682):
  `inexact_alm_step1_primal_compact_subseq`, `norm_grad_le_sqrt_two_mul_lip_eps`,
  `tendsto_zero_or_atTop_of_almUpdatePenaltyUncapped`, `inexact_alm_dual_bounded_along_subseq`,
  `isFeasible_limit_of_classical_alm_subseq`, `isKKTPoint_of_classical_alm_subseq`,
  `exists_convergent_subseq_isKKTPoint_classical`.

## Formalization Notes

- **Appendix A.1.2, Theorem A.6 (`\label{thm:inexact_alm_app}`, lines 632–682) — penalty
  enforcement, interior approximate stationarity, and post-update multiplier pairing**:
  (1) Condition 2 (lines 639–640) permits any non-decreasing $\rho^k > 0$ (or Algorithm 1's capped
  $\rho_{\max}$), under which constant $\rho^k \equiv 1$ with exact inner minimization can stall at
  an infeasible point (`counterexample_constant_penalty_inexact_alm` in
  `ReluKktAndMainConvergence.lean`); primal feasibility requires either $\rho^{k_j} \to +\infty$
  (with bounded pre-update multipliers and suboptimality) or vanishing constraint violation
  $\nu_{k_j} \to 0$ (which holds automatically for `almUpdatePenaltyUncapped`).
  (2) Lines 663–665 infer $\|\nabla_y L_{\rho^k}(y^{k+1}, \mu^k, \lambda^k)\| \to 0$ directly from
  value suboptimality $L_{\rho^k}(y^{k+1}) \le \min_{\mathcal{Y}} L_{\rho^k} + \varepsilon_k$
  ($\varepsilon_k \to 0$); when global minimizers lie on the boundary $\partial \mathcal{Y}$ of the
  compact box $\mathcal{Y}$, the unconstrained gradient at an exact minimizer can remain nonzero
  (`counterexample_boundary_value_min_nonzero_grad` in `ReluKktAndMainConvergence.lean`), whereas
  interior points with $\sqrt{M_k \varepsilon_k} \to 0$ satisfy
  $\|\nabla_y L_{\rho^k}(y^{k+1})\| \to 0$ (`norm_grad_le_sqrt_two_mul_lip_eps`). Standard ALM KKT
  stationarity also pairs $y^{k+1}$ with the post-update multipliers $(\mu^{k+1}, \lambda^{k+1})$.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2505_04037

open Optimization

/-! ### 1. Step 1, Penalty Schedule Dichotomy, and Interior Smooth Stationarity -/

section Step1AndPenaltyDichotomy

/-- **Step 1 of Inexact ALM Convergence (Primal Compactness & Convergent Subsequence)**:
any sequence `y : ℕ → EuclideanSpace ℝ (Fin n)` lying in `P.domain` under `P.HasCompactFeasible x`
is bounded (`Bornology.IsBounded (Set.range y)`) and admits a strictly increasing subsequence
`φ : ℕ → ℕ` converging to a limit `yBar ∈ P.domain`. -/
theorem inexact_alm_step1_primal_compact_subseq {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X} (hcomp : P.HasCompactFeasible x)
    {y : ℕ → EuclideanSpace ℝ (Fin n)} (hy : ∀ k, y k ∈ P.domain) :
    Bornology.IsBounded (Set.range y) ∧
      ∃ yBar ∈ P.domain, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 yBar) :=
  ⟨hcomp.1.isBounded.subset (by rintro _ ⟨k, rfl⟩; exact hy k),
    hcomp.1.tendsto_subseq hy⟩

/-- **Interior smooth approximate-minimizer gradient bound**: if `L : EuclideanSpace ℝ (Fin n) → ℝ`
is differentiable with `M`-Lipschitz gradient on `D` (`M > 0`), `y` is an interior point of `D`
(`D ∈ 𝓝 y`) satisfying `L y ≤ L z + ε` (`ε ≥ 0`) for all `z ∈ D`, and the closed ball
`Metric.closedBall y (Real.sqrt (2 * ε / M))` is contained in `D`, then
`‖∇ L y‖ ≤ Real.sqrt (2 * M * ε)`. -/
theorem norm_grad_le_sqrt_two_mul_lip_eps {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {L : EuclideanSpace ℝ (Fin n) → ℝ} {M ε : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hM : 0 < M) (hε : 0 ≤ ε) (hdiff : Differentiable ℝ L)
    (hlip : LipschitzOnWith M.toNNReal (fun z ↦ ∇ L z) D)
    (hint : D ∈ 𝓝 y) (hmin : ∀ z ∈ D, L y ≤ L z + ε)
    (hball : Metric.closedBall y (Real.sqrt (2 * ε / M)) ⊆ D) :
    ‖∇ L y‖ ≤ Real.sqrt (2 * M * ε) := by
  by_cases hε0 : ε = 0
  · subst hε0
    have hloc : IsLocalMin L y := by
      filter_upwards [hint] with z hz
      simpa using hmin z hz
    have hf0 : fderiv ℝ L y = 0 := hloc.fderiv_eq_zero
    have hg0 : ∇ L y = 0 := by
      have := (hdiff y).hasGradientAt.hasFDerivAt.fderiv
      rw [hf0] at this
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
        (by simpa using this.symm)
    simp [hg0]
  · by_cases hg0 : ∇ L y = 0
    · rw [hg0, norm_zero]; exact Real.sqrt_nonneg _
    · let g := ∇ L y
      have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
      have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
      let r := Real.sqrt (2 * ε / M)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (by positivity) hM)
      let z := y - (r / ‖g‖) • g
      have hdist : dist z y ≤ r := by
        rw [dist_eq_norm]
        have hsub : z - y = -((r / ‖g‖) • g) := by simp [z]
        rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hg_pos.le),
          div_mul_cancel₀ _ hg_pos.ne']
      have hzD : z ∈ D := hball hdist
      have hstep_le : L z - L y ≤ -r * ‖g‖ + (M / 2) * r ^ 2 := by
        let φ : ℝ → ℝ := L ∘ fun t : ℝ ↦ y + t • (z - y)
        have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            HasDerivAt φ ⟪∇ L (y + t • (z - y)), z - y⟫_ℝ t := fun t _ ↦ by
          have hline : HasDerivAt (fun s : ℝ ↦ y + s • (z - y)) (z - y) t := by
            have hd := (hasDerivAt_id t).smul_const (z - y)
            rw [one_smul] at hd
            exact hd.const_add y
          have hcomp :=
            ((hdiff (y + t • (z - y))).hasGradientAt.hasFDerivAt).comp_hasDerivAt t hline
          rw [InnerProductSpace.toDual_apply_apply] at hcomp
          exact hcomp
        let ψ : ℝ → ℝ := fun t ↦ φ t - t * ⟪g, z - y⟫_ℝ - (M / 2) * ‖z - y‖ ^ 2 * t ^ 2
        have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            HasDerivAt ψ (⟪∇ L (y + t • (z - y)) - g, z - y⟫_ℝ - M * ‖z - y‖ ^ 2 * t) t := by
          intro t ht
          have hd1 := hφ_deriv t ht
          have hd2 : HasDerivAt (fun s : ℝ ↦ s * ⟪g, z - y⟫_ℝ) ⟪g, z - y⟫_ℝ t := by
            simpa using (hasDerivAt_id t).mul_const ⟪g, z - y⟫_ℝ
          have hd3 : HasDerivAt (fun s : ℝ ↦ (M / 2) * ‖z - y‖ ^ 2 * s ^ 2)
              (M * ‖z - y‖ ^ 2 * t) t := by
            convert (hasDerivAt_pow 2 t).const_mul ((M / 2) * ‖z - y‖ ^ 2) using 1
            ring
          convert (hd1.sub hd2).sub hd3 using 1
          rw [inner_sub_left]
        have hψ_nonpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
            ⟪∇ L (y + t • (z - y)) - g, z - y⟫_ℝ - M * ‖z - y‖ ^ 2 * t ≤ 0 := by
          intro t ht
          have hcs := real_inner_le_norm (∇ L (y + t • (z - y)) - g) (z - y)
          have hlip_t : ‖∇ L (y + t • (z - y)) - g‖ ≤ M * (t * ‖z - y‖) := by
            have hyD : y ∈ D := hball (Metric.mem_closedBall_self hr_pos.le)
            have htD : y + t • (z - y) ∈ D := hball <| by
              rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg ht.1.le]
              have hzn : ‖z - y‖ ≤ r := by rwa [← dist_eq_norm]
              nlinarith [ht.1, ht.2, norm_nonneg (z - y)]
            have hd := hlip.dist_le_mul (y + t • (z - y)) htD y hyD
            rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg ht.1.le, Real.coe_toNNReal M hM.le] at hd
            exact hd
          nlinarith [norm_nonneg (z - y)]
        have hψ_anti : AntitoneOn ψ (Set.Icc 0 1) :=
          antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
            (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
            (fun t ht ↦ by
              rw [interior_Icc] at ht
              exact (hψ_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
            (fun t ht ↦ by
              rw [interior_Icc] at ht
              rw [(hψ_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
              exact hψ_nonpos t ht)
        have h01 := hψ_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
        have hφ0 : φ 0 = L y := by simp [φ]
        have hφ1 : φ 1 = L z := by simp [φ]
        have hzy_eq : z - y = -((r / ‖g‖) • g) := by simp [z]
        have hinner : ⟪g, z - y⟫_ℝ = -r * ‖g‖ := by
          rw [hzy_eq, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hg_pos.ne']
        have hnorm_zy : ‖z - y‖ = r := by
          rw [hzy_eq, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hg_pos.le),
            div_mul_cancel₀ _ hg_pos.ne']
        dsimp only [ψ] at h01
        rw [hφ0, hφ1, hinner, hnorm_zy] at h01
        linarith
      have hmin_z := hmin z hzD
      have hr_sq : r ^ 2 = 2 * ε / M := Real.sq_sqrt (div_nonneg (by positivity) hM.le)
      have hMr : (M / 2) * r ^ 2 = ε := by rw [hr_sq]; field_simp [hM.ne']
      have hineq : r * ‖g‖ ≤ 2 * ε := by linarith
      have hg_le : ‖g‖ ≤ 2 * ε / r := (le_div_iff₀' hr_pos).mpr hineq
      have hquot : 2 * ε / r = Real.sqrt (2 * M * ε) := by
        have hpos1 : 0 < 2 * ε := by positivity
        have hsq_eq : (2 * ε / r) ^ 2 = (Real.sqrt (2 * M * ε)) ^ 2 := by
          rw [div_pow, hr_sq, Real.sq_sqrt (by positivity)]
          field_simp [hM.ne', hpos1.ne']
        nlinarith [sq_nonneg (2 * ε / r - Real.sqrt (2 * M * ε)),
          div_nonneg hpos1.le hr_pos.le, Real.sqrt_nonneg (2 * M * ε)]
      rwa [← hquot]

/-- **Uncapped geometric penalty-schedule dichotomy**: if `ρ` and nonnegative violation `ν`
satisfy `ρ 0 > 0`, `α > 1`, `τ ∈ (0, 1)`, and `ρ (k + 1) = almUpdatePenaltyUncapped α τ (ρ k)
(ν k) (ν (k + 1))` for all `k`, then either `Tendsto ρ atTop atTop` or `Tendsto ν atTop (𝓝 0)`. -/
theorem tendsto_zero_or_atTop_of_almUpdatePenaltyUncapped {α τ : ℝ}
    (hα : 1 < α) (hτ0 : 0 < τ) (hτ1 : τ < 1) {ρ ν : ℕ → ℝ}
    (hρ0 : 0 < ρ 0) (hν_nn : ∀ k, 0 ≤ ν k)
    (hstep : ∀ k, ρ (k + 1) = almUpdatePenaltyUncapped α τ (ρ k) (ν k) (ν (k + 1))) :
    Tendsto ρ atTop atTop ∨ Tendsto ν atTop (𝓝 0) := by
  have hρ_pos : ∀ k, 0 < ρ k := by
    intro k; induction k with
    | zero => exact hρ0
    | succ m ih => rw [hstep m]; exact almUpdatePenaltyUncapped_pos (by linarith) ih
  have hρ_mono : Monotone ρ := monotone_nat_of_le_succ fun k ↦ by
    rw [hstep k]; exact le_almUpdatePenaltyUncapped hα.le (hρ_pos k).le
  by_cases hfin : ∃ K : ℕ, ∀ k ≥ K, ν (k + 1) ≤ τ * ν k
  · right
    obtain ⟨K, hK⟩ := hfin
    have hpow : ∀ m : ℕ, ν (K + m) ≤ τ ^ m * ν K := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        calc ν (K + (m + 1)) = ν ((K + m) + 1) := by ring_nf
          _ ≤ τ * ν (K + m) := hK (K + m) (Nat.le_add_right K m)
          _ ≤ τ * (τ ^ m * ν K) := mul_le_mul_of_nonneg_left ih hτ0.le
          _ = τ ^ (m + 1) * ν K := by ring
    have hlim_shift : Tendsto (fun m : ℕ ↦ ν (K + m)) atTop (𝓝 0) :=
      squeeze_zero (fun m ↦ hν_nn (K + m)) hpow
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hτ0.le hτ1).mul_const (ν K))
    have hshift_eq : (fun m : ℕ ↦ ν (m + K)) = fun m : ℕ ↦ ν (K + m) :=
      funext fun m ↦ congr_arg ν (Nat.add_comm m K)
    exact (tendsto_add_atTop_iff_nat K).mp (hshift_eq ▸ hlim_shift)
  · left
    push Not at hfin
    rw [Filter.tendsto_atTop_atTop]
    intro B
    -- Construct a strictly increasing index sequence j : ℕ → ℕ where penalty multiplies by α
    have hex_next : ∀ N : ℕ, ∃ k ≥ N, τ * ν k < ν (k + 1) := hfin
    let stepIdx : ℕ → ℕ := fun m ↦
      Nat.rec (Classical.choose (hex_next 0))
        (fun _ prev ↦ Classical.choose (hex_next (prev + 1))) m
    have hstepIdx_mono : ∀ m, stepIdx m < stepIdx (m + 1) := fun m ↦
      Nat.lt_iff_add_one_le.mpr (Classical.choose_spec (hex_next (stepIdx m + 1))).1
    have hstepIdx_jump : ∀ m, τ * ν (stepIdx m) < ν (stepIdx m + 1) := by
      intro m; cases m with
      | zero => exact (Classical.choose_spec (hex_next 0)).2
      | succ m => exact (Classical.choose_spec (hex_next (stepIdx m + 1))).2
    have hρ_pow : ∀ m : ℕ, α ^ m * ρ 0 ≤ ρ (stepIdx m) := by
      intro m; induction m with
      | zero =>
        simpa using hρ_mono (Nat.zero_le (stepIdx 0))
      | succ m ih =>
        have h1 : stepIdx m + 1 ≤ stepIdx (m + 1) := hstepIdx_mono m
        have hmult : ρ (stepIdx m + 1) = α * ρ (stepIdx m) := by
          rw [hstep (stepIdx m), almUpdatePenaltyUncapped_def,
            ite_eq_left_iff.mpr fun h ↦ absurd (hstepIdx_jump m) h]
        calc α ^ (m + 1) * ρ 0 = α * (α ^ m * ρ 0) := by ring
          _ ≤ α * ρ (stepIdx m) := mul_le_mul_of_nonneg_left ih (by linarith)
          _ = ρ (stepIdx m + 1) := hmult.symm
          _ ≤ ρ (stepIdx (m + 1)) := hρ_mono h1
    have hpow_top : Tendsto (fun m : ℕ ↦ α ^ m * ρ 0) atTop atTop :=
      Filter.Tendsto.atTop_mul_const hρ0 (tendsto_pow_atTop_atTop_of_one_lt hα)
    obtain ⟨M, hM⟩ := (Filter.tendsto_atTop_atTop.mp hpow_top B)
    refine ⟨stepIdx M, fun k hk ↦ ?_⟩
    exact (hM M le_rfl).trans ((hρ_pow M).trans (hρ_mono hk))

end Step1AndPenaltyDichotomy

/-! ### 2. Step 2 & Step 3: MFCQ Multiplier Boundedness and Classical Inexact ALM Convergence -/

section Step2AndStep3ClassicalAlm

/-- **Step 2 of Inexact ALM Convergence (Multiplier Boundedness along Convergent Subsequence under
MFCQ)**: let `ySeq : ℕ → EuclideanSpace ℝ (Fin n)` converge to `yBar ∈ P.feasibleSet x` where
`P.HasSmoothFunctions x` and `P.HasMFCQOnFeasible x` hold. Suppose nonnegative multipliers
`μEff : ℕ → Fin p → ℝ` and equality multipliers `lamEff : ℕ → Fin q → ℝ` satisfy:
1. Active-only eventual vanishing on inactive constraints: for every `j` with `P.ineqCon x yBar j <
   0`, eventually `μEff k j = 0`;
2. Vanishing stationarity residual:
   `∇ (P.obj x) (ySeq k) + ∑ j, μEff k j • ∇ g_j (ySeq k) + ∑ i, lamEff k i • ∇ h_i (ySeq k) → 0`.
Then `(μEff, lamEff)` is bounded: there exists `M ≥ 0` such that `‖μEff k‖ ≤ M` and
`‖lamEff k‖ ≤ M` for all `k : ℕ`. -/
theorem inexact_alm_dual_bounded_along_subseq {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X}
    {ySeq : ℕ → EuclideanSpace ℝ (Fin n)} {yBar : EuclideanSpace ℝ (Fin n)}
    (hyBar : yBar ∈ P.feasibleSet x) (hsmooth : P.HasSmoothFunctions x)
    (hmfcq : P.HasMFCQOnFeasible x) (hy_lim : Tendsto ySeq atTop (𝓝 yBar))
    {μEff : ℕ → Fin p → ℝ} {lamEff : ℕ → Fin q → ℝ}
    (hμ_nn : ∀ k j, 0 ≤ μEff k j)
    (hμ_inact : ∀ j, P.ineqCon x yBar j < 0 → ∀ᶠ k in atTop, μEff k j = 0)
    (hstat : Tendsto (fun k ↦
      ∇ (P.obj x) (ySeq k) +
        (∑ j, μEff k j • ∇ (fun z ↦ P.ineqCon x z j) (ySeq k)) +
        (∑ i, lamEff k i • ∇ (fun z ↦ P.eqCon x z i) (ySeq k))) atTop (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ‖μEff k‖ ≤ M ∧ ‖lamEff k‖ ≤ M := by
  let r : ℕ → ℝ := fun k ↦ max ‖μEff k‖ ‖lamEff k‖
  by_cases hbdd : ∃ M : ℝ, ∀ k, r k ≤ M
  · obtain ⟨M, hM⟩ := hbdd
    refine ⟨max 0 M, le_max_left _ _, fun k ↦ ?_⟩
    have hk : max ‖μEff k‖ ‖lamEff k‖ ≤ max 0 M := (hM k).trans (le_max_right _ _)
    exact ⟨(le_max_left _ _).trans hk, (le_max_right _ _).trans hk⟩
  · exfalso
    have hbdd_not : ∀ M : ℝ, ∃ k, M < r k := by
      push Not at hbdd; exact hbdd
    have hex_step : ∀ (N : ℕ) (B : ℝ), ∃ k ≥ N, B < r k := by
      intro N B
      by_contra hall
      push Not at hall
      let M₀ : ℝ := max B ((Finset.range (N + 1)).sup' (Finset.nonempty_range_add_one) r)
      refine hbdd ⟨M₀, fun k ↦ ?_⟩
      by_cases hk : k < N
      · exact (Finset.le_sup' r (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
      · exact (hall k (Nat.le_of_not_lt hk)).trans (le_max_left _ _)
    let φ : ℕ → ℕ := fun m ↦
      Nat.rec (Classical.choose (hex_step 0 1))
        (fun m' prev ↦ Classical.choose (hex_step (prev + 1) ((m' : ℝ) + 2))) m
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
      Nat.lt_iff_add_one_le.mpr
        (Classical.choose_spec (hex_step (φ m + 1) ((m : ℝ) + 2))).1
    have hr_gt : ∀ m : ℕ, (m : ℝ) + 1 < r (φ m) := by
      intro m; cases m with
      | zero =>
        change ((0 : ℕ) : ℝ) + 1 < r (Classical.choose (hex_step 0 1))
        simpa using (Classical.choose_spec (hex_step 0 1)).2
      | succ m' =>
        have h := (Classical.choose_spec (hex_step (φ m' + 1) ((m' : ℝ) + 2))).2
        push_cast; linarith
    have hr_pos : ∀ m, 0 < r (φ m) := fun m ↦ by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [hr_gt m]
    have hr_inv_zero : Tendsto (fun m ↦ (r (φ m))⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_)
      obtain ⟨M, hM⟩ := exists_nat_gt B
      exact ⟨M, fun m hm ↦ le_of_lt (hM.trans ((by exact_mod_cast hm : (M : ℝ) ≤ m).trans_lt
        (by linarith [hr_gt m])))⟩
    let uSeq : ℕ → (Fin p → ℝ) × (Fin q → ℝ) :=
      fun m ↦ ((r (φ m))⁻¹ • μEff (φ m), (r (φ m))⁻¹ • lamEff (φ m))
    have hu_norm : ∀ m, ‖uSeq m‖ = 1 := fun m ↦ by
      have hp_pos := hr_pos m
      simp only [uSeq, Prod.norm_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le)]
      change max ((r (φ m))⁻¹ * ‖μEff (φ m)‖) ((r (φ m))⁻¹ * ‖lamEff (φ m)‖) = 1
      rw [← mul_max_of_nonneg _ _ (inv_nonneg.mpr hp_pos.le)]
      exact inv_mul_cancel₀ hp_pos.ne'
    have hu_mem : ∀ m, uSeq m ∈ Metric.sphere (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1 := fun m ↦ by
      rw [Metric.mem_sphere, dist_zero_right]; exact hu_norm m
    obtain ⟨⟨μHat, lamHat⟩, h_sphere, ψ, hψ_mono, hu_lim⟩ :=
      (isCompact_sphere (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1).tendsto_subseq hu_mem
    have hnorm_hat : max ‖μHat‖ ‖lamHat‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right, Prod.norm_def] using h_sphere
    have hμHat_lim : Tendsto (fun m ↦ (uSeq (ψ m)).1) atTop (𝓝 μHat) :=
      (continuous_fst.tendsto (μHat, lamHat)).comp hu_lim
    have hlamHat_lim : Tendsto (fun m ↦ (uSeq (ψ m)).2) atTop (𝓝 lamHat) :=
      (continuous_snd.tendsto (μHat, lamHat)).comp hu_lim
    have hμHat_nn : ∀ j, 0 ≤ μHat j := fun j ↦
      ge_of_tendsto ((continuous_apply j).tendsto μHat |>.comp hμHat_lim)
        (Eventually.of_forall fun m ↦
          mul_nonneg (inv_nonneg.mpr (hr_pos (ψ m)).le) (hμ_nn (φ (ψ m)) j))
    have hμHat_inact : ∀ j, P.ineqCon x yBar j < 0 → μHat j = 0 := fun j hj ↦ by
      have hev := (hφ_mono.comp hψ_mono).tendsto_atTop.eventually (hμ_inact j hj)
      refine tendsto_nhds_unique ((continuous_apply j).tendsto μHat |>.comp hμHat_lim) ?_
      refine tendsto_const_nhds.congr' (hev.mono fun m hm ↦ ?_)
      have hm' : μEff (φ (ψ m)) j = 0 := hm
      simp [uSeq, hm']
    have hy_sub : Tendsto (fun m ↦ ySeq (φ (ψ m))) atTop (𝓝 yBar) :=
      hy_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop
    have hgrad_f_cont : Continuous (fun z ↦ ∇ (P.obj x) z) := by
      have hcd := hsmooth.1.continuous_fderiv one_ne_zero
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hcd
    have hgrad_g_cont : ∀ j, Continuous (fun z ↦ ∇ (fun w ↦ P.ineqCon x w j) z) := fun j ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        ((hsmooth.2.1 j).continuous_fderiv one_ne_zero)
    have hgrad_h_cont : ∀ i, Continuous (fun z ↦ ∇ (fun w ↦ P.eqCon x w i) z) := fun i ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        ((hsmooth.2.2 i).continuous_fderiv one_ne_zero)
    -- Scale stationarity residual by (r (φ (ψ m)))⁻¹ → 0
    have hscaled_zero : Tendsto (fun m ↦ (r (φ (ψ m)))⁻¹ •
        (∇ (P.obj x) (ySeq (φ (ψ m))) +
          (∑ j, μEff (φ (ψ m)) j • ∇ (fun z ↦ P.ineqCon x z j) (ySeq (φ (ψ m)))) +
          (∑ i, lamEff (φ (ψ m)) i • ∇ (fun z ↦ P.eqCon x z i) (ySeq (φ (ψ m))))))
        atTop (𝓝 0) := by
      simpa using (hr_inv_zero.comp hψ_mono.tendsto_atTop).smul
        (hstat.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
    have hscaled_lim : Tendsto (fun m ↦ (r (φ (ψ m)))⁻¹ •
        (∇ (P.obj x) (ySeq (φ (ψ m))) +
          (∑ j, μEff (φ (ψ m)) j • ∇ (fun z ↦ P.ineqCon x z j) (ySeq (φ (ψ m)))) +
          (∑ i, lamEff (φ (ψ m)) i • ∇ (fun z ↦ P.eqCon x z i) (ySeq (φ (ψ m))))))
        atTop (𝓝 (0 + (∑ j, μHat j • ∇ (fun z ↦ P.ineqCon x z j) yBar) +
          (∑ i, lamHat i • ∇ (fun z ↦ P.eqCon x z i) yBar))) := by
      have hterm0 : Tendsto (fun m ↦ (r (φ (ψ m)))⁻¹ • ∇ (P.obj x) (ySeq (φ (ψ m))))
          atTop (𝓝 0) := by
        simpa using (hr_inv_zero.comp hψ_mono.tendsto_atTop).smul
          (hgrad_f_cont.tendsto yBar |>.comp hy_sub)
      have hterm1 : Tendsto
          (fun m ↦ ∑ j, (uSeq (ψ m)).1 j • ∇ (fun z ↦ P.ineqCon x z j) (ySeq (φ (ψ m))))
          atTop (𝓝 (∑ j, μHat j • ∇ (fun z ↦ P.ineqCon x z j) yBar)) :=
        tendsto_finsetSum _ fun j _ ↦
          ((continuous_apply j).tendsto μHat |>.comp hμHat_lim).smul
            ((hgrad_g_cont j).tendsto yBar |>.comp hy_sub)
      have hterm2 : Tendsto
          (fun m ↦ ∑ i, (uSeq (ψ m)).2 i • ∇ (fun z ↦ P.eqCon x z i) (ySeq (φ (ψ m))))
          atTop (𝓝 (∑ i, lamHat i • ∇ (fun z ↦ P.eqCon x z i) yBar)) :=
        tendsto_finsetSum _ fun i _ ↦
          ((continuous_apply i).tendsto lamHat |>.comp hlamHat_lim).smul
            ((hgrad_h_cont i).tendsto yBar |>.comp hy_sub)
      refine ((hterm0.add hterm1).add hterm2).congr fun m ↦ ?_
      simp only [uSeq, smul_add, Finset.smul_sum, Pi.smul_apply, smul_smul, smul_eq_mul]
    have hcomb_zero :
        (∑ j, μHat j • ∇ (fun z ↦ P.ineqCon x z j) yBar) +
          (∑ i, lamHat i • ∇ (fun z ↦ P.eqCon x z i) yBar) = 0 := by
      have heq := tendsto_nhds_unique hscaled_lim hscaled_zero
      simpa only [zero_add] using heq
    -- Contradict MFCQ at yBar!
    have hmfcq_grad := ((P.toNonlinearProgram x).hasMFCQ_iff_gradient yBar).mp (hmfcq yBar hyBar)
    obtain ⟨hEqIndep, d, hdEq, hdIneq⟩ := hmfcq_grad
    have h_eq_grad : ∀ i, ∇ ((P.toNonlinearProgram x).eqCon i) yBar =
        ∇ (fun z ↦ P.eqCon x z i) yBar := fun _ ↦ rfl
    have h_ineq_grad : ∀ j, ∇ ((P.toNonlinearProgram x).ineqCon j) yBar =
        -∇ (fun z ↦ P.ineqCon x z j) yBar := fun j ↦ by
      have hdiff := (hsmooth.2.1 j).differentiable one_ne_zero yBar
      have hfd : HasFDerivAt (fun z ↦ -P.ineqCon x z j)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (-∇ (fun z ↦ P.ineqCon x z j) yBar)) yBar := by
        rw [map_neg]; exact hdiff.hasGradientAt.hasFDerivAt.neg
      exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
    -- Pair hcomb_zero against d to force μHat = 0
    have hinner_zero :
        ⟪(∑ j, μHat j • ∇ (fun z ↦ P.ineqCon x z j) yBar) +
          (∑ i, lamHat i • ∇ (fun z ↦ P.eqCon x z i) yBar), d⟫_ℝ = 0 := by
      rw [hcomb_zero, inner_zero_left]
    rw [inner_add_left, sum_inner, sum_inner] at hinner_zero
    have heq_part : ∑ i : Fin q, ⟪lamHat i • ∇ (fun z ↦ P.eqCon x z i) yBar, d⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [inner_smul_left, RCLike.conj_to_real, ← h_eq_grad i, hdEq i, mul_zero]
    rw [heq_part, add_zero] at hinner_zero
    have hμHat_zero : μHat = 0 := by
      ext j; rw [Pi.zero_apply]
      rcases lt_or_eq_of_le (hyBar.2.1 j) with hneg | hact
      · exact hμHat_inact j hneg
      · have hj_act : j ∈ (P.toNonlinearProgram x).activeSet yBar :=
          (P.mem_activeSet_toNonlinearProgram_iff x).mpr hact
        have hdj_neg : ⟪∇ (fun z ↦ P.ineqCon x z j) yBar, d⟫_ℝ < 0 := by
          have := hdIneq j hj_act
          rw [h_ineq_grad j, inner_neg_left] at this; linarith
        have hnonpos_all : ∀ r : Fin p,
            ⟪μHat r • ∇ (fun z ↦ P.ineqCon x z r) yBar, d⟫_ℝ ≤ 0 := fun r ↦ by
          rw [inner_smul_left, RCLike.conj_to_real]
          rcases lt_or_eq_of_le (hyBar.2.1 r) with hr_neg | hr_act
          · rw [hμHat_inact r hr_neg, zero_mul]
          · have hr_mem : r ∈ (P.toNonlinearProgram x).activeSet yBar :=
              (P.mem_activeSet_toNonlinearProgram_iff x).mpr hr_act
            have := hdIneq r hr_mem
            rw [h_ineq_grad r, inner_neg_left] at this
            exact mul_nonpos_of_nonneg_of_nonpos (hμHat_nn r) (by linarith)
        have hall_zero := (Finset.sum_eq_zero_iff_of_nonpos fun r _ ↦ hnonpos_all r).mp
          hinner_zero j (Finset.mem_univ j)
        rw [inner_smul_left, RCLike.conj_to_real] at hall_zero
        exact (mul_eq_zero.mp hall_zero).resolve_right hdj_neg.ne
    -- With μHat = 0, linear independence of equality gradients forces lamHat = 0
    rw [hμHat_zero] at hcomb_zero
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hcomb_zero
    have hlamHat_zero : lamHat = 0 :=
      funext (Fintype.linearIndependent_iff.mp hEqIndep lamHat hcomb_zero)
    rw [hμHat_zero, hlamHat_zero] at hnorm_hat
    simp at hnorm_hat

/-- **Primal feasibility of classical inexact ALM limit points**: suppose `ySeq k ∈ P.domain`
converges to `yBar` under `P.HasCompactFeasible x` and `P.HasSmoothFunctions x`, `ρ k > 0`, and
either:
- `Tendsto ρ atTop atTop` with `L_{ρ_k}(ySeq k, μPre k, lamPre k) ≤ sInf (L_{ρ_k} '' P.domain) +
  ε k`, bounded `ε`, and bounded pre-update multipliers `(μPre, lamPre)` (or classical safeguarded
  ALM); or
- vanishing maximal constraint violation `Tendsto (fun k ↦ P.maxConstrViolation x (ρ k) (μPre k)
  (ySeq k)) atTop (𝓝 0)` with `μPre k ≥ 0`.
Then `yBar ∈ P.feasibleSet x` (and in the vanishing-violation branch, `μ + ρ g` also vanishes on
strictly inactive constraints). -/
theorem isFeasible_limit_of_classical_alm_subseq {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X}
    (hcomp : P.HasCompactFeasible x) (hsmooth : P.HasSmoothFunctions x)
    {ySeq : ℕ → EuclideanSpace ℝ (Fin n)} {yBar : EuclideanSpace ℝ (Fin n)}
    (hy_dom : ∀ k, ySeq k ∈ P.domain) (hy_lim : Tendsto ySeq atTop (𝓝 yBar))
    {ρ : ℕ → ℝ} {μPre : ℕ → Fin p → ℝ} {lamPre : ℕ → Fin q → ℝ} {ε : ℕ → ℝ}
    (hρ_pos : ∀ k, 0 < ρ k)
    (henforce :
      (Tendsto ρ atTop atTop ∧
        (∀ k z, z ∈ P.domain →
          P.classicalAugLagrangian x (ρ k) (μPre k) (lamPre k) (ySeq k) ≤
            P.classicalAugLagrangian x (ρ k) (μPre k) (lamPre k) z + ε k) ∧
        (∃ B : ℝ, ∀ k, ε k ≤ B ∧ ‖μPre k‖ ≤ B ∧ ‖lamPre k‖ ≤ B)) ∨
      Tendsto (fun k ↦ P.maxConstrViolation x (ρ k) (μPre k) (ySeq k)) atTop (𝓝 0)) :
    yBar ∈ P.feasibleSet x := by
  have hyBar_dom : yBar ∈ P.domain := hcomp.1.isClosed.mem_of_tendsto hy_lim
    (Eventually.of_forall hy_dom)
  rw [ParametricConstrainedProgram.mem_feasibleSet_iff,
    ParametricConstrainedProgram.isFeasible_iff]
  refine ⟨hyBar_dom, ?_⟩
  rcases henforce with ⟨hρ_top, hmin, ⟨B, hB⟩⟩ | hviol_zero
  · obtain ⟨yFeas, hyFeas⟩ := hcomp.2.1
    have hyFeas_dom : yFeas ∈ P.domain := P.feasibleSet_subset_domain x hyFeas
    -- Upper bound on L_{ρ_k}(ySeq k) ≤ f(yFeas) + B
    have hupper : ∀ k, P.classicalAugLagrangian x (ρ k) (μPre k) (lamPre k) (ySeq k) ≤
        P.obj x yFeas + B := fun k ↦ by
      have h1 := hmin k yFeas hyFeas_dom
      have h2 := P.classicalAugLagrangian_le_obj_of_isFeasible (hρ_pos k) (μPre k) (lamPre k)
        hyFeas.2.1 hyFeas.2.2
      linarith [(hB k).1]
    -- Lower bound on f(x, ·) over compact P.domain
    obtain ⟨fMin, hfMin⟩ := (hcomp.1.image_of_continuousOn
      hsmooth.1.continuous.continuousOn).bddBelow
    have hf_ge : ∀ k, fMin ≤ P.obj x (ySeq k) := fun k ↦ hfMin ⟨ySeq k, hy_dom k, rfl⟩
    let B₀ : ℝ := max 0 B
    have hB₀_nn : 0 ≤ B₀ := le_max_left 0 B
    have hμ_le : ∀ k j, |μPre k j| ≤ B₀ := fun k j ↦
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm (μPre k) j).trans ((hB k).2.1.trans (le_max_right 0 B))
    have hlam_le : ∀ k i, |lamPre k i| ≤ B₀ := fun k i ↦
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm (lamPre k) i).trans
        ((hB k).2.2.trans (le_max_right 0 B))
    -- Complete the square on equality terms
    have heq_sq : ∀ k i,
        lamPre k i * P.eqCon x (ySeq k) i + (ρ k / 2) * (P.eqCon x (ySeq k) i) ^ 2 =
          (ρ k / 2) * (P.eqCon x (ySeq k) i + lamPre k i / ρ k) ^ 2 -
            (lamPre k i) ^ 2 / (2 * ρ k) := fun k i ↦ by
      have hne := (hρ_pos k).ne'; field_simp [hne]; ring
    have hineq_nonneg : ∀ k j,
        -(B₀ ^ 2 / (2 * ρ k)) ≤
          (1 / (2 * ρ k)) *
            ((max 0 (μPre k j + ρ k * P.ineqCon x (ySeq k) j)) ^ 2 - (μPre k j) ^ 2) := fun k j ↦ by
      have hρk := hρ_pos k
      have hsq : (μPre k j) ^ 2 ≤ B₀ ^ 2 := by
        rw [← sq_abs, ← sq_abs B₀, abs_of_nonneg hB₀_nn]
        exact pow_le_pow_left₀ (abs_nonneg _) (hμ_le k j) 2
      have hsub : -(B₀ ^ 2) ≤
          (max 0 (μPre k j + ρ k * P.ineqCon x (ySeq k) j)) ^ 2 - (μPre k j) ^ 2 := by
        nlinarith [sq_nonneg (max 0 (μPre k j + ρ k * P.ineqCon x (ySeq k) j))]
      have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 1 / (2 * ρ k))
      have hlhs : (1 / (2 * ρ k)) * (-(B₀ ^ 2)) = -(B₀ ^ 2 / (2 * ρ k)) := by ring
      linarith
    have heq_nonneg : ∀ k i,
        -(B₀ ^ 2 / (2 * ρ k)) ≤
          lamPre k i * P.eqCon x (ySeq k) i + (ρ k / 2) * (P.eqCon x (ySeq k) i) ^ 2 := fun k i ↦ by
      rw [heq_sq k i]
      have hρk := hρ_pos k
      have hsq : (lamPre k i) ^ 2 ≤ B₀ ^ 2 := by
        rw [← sq_abs, ← sq_abs B₀, abs_of_nonneg hB₀_nn]
        exact pow_le_pow_left₀ (abs_nonneg _) (hlam_le k i) 2
      have hdiv : (lamPre k i) ^ 2 / (2 * ρ k) ≤ B₀ ^ 2 / (2 * ρ k) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      have hpos_sq : 0 ≤ (ρ k / 2) * (P.eqCon x (ySeq k) i + lamPre k i / ρ k) ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      linarith
    refine ⟨fun j₀ ↦ ?_, fun i₀ ↦ ?_⟩
    · by_contra hpos
      push Not at hpos
      have hg_lim : Tendsto (fun k ↦ P.ineqCon x (ySeq k) j₀) atTop (𝓝 (P.ineqCon x yBar j₀)) :=
        ((hsmooth.2.1 j₀).continuous.tendsto yBar).comp hy_lim
      let δ : ℝ := P.ineqCon x yBar j₀ / 2
      have hδ : 0 < δ := half_pos hpos
      have hev_g : ∀ᶠ k in atTop, δ < P.ineqCon x (ySeq k) j₀ :=
        hg_lim.eventually (Ioi_mem_nhds (half_lt_self hpos))
      have hev_ρ : ∀ᶠ k in atTop, max 1 (max ((2 * B₀) / δ)
          ((2 * (P.obj x yFeas + B - fMin + ((p : ℝ) + (q : ℝ)) * B₀ ^ 2) + 1) / (δ ^ 2 / 4))) <
            ρ k :=
        hρ_top.eventually (Filter.eventually_gt_atTop _)
      obtain ⟨k, hgk, hρk_big⟩ := (hev_g.and hev_ρ).exists
      have hρ1 : 1 < ρ k := (le_max_left _ _).trans_lt hρk_big
      have hρ_mid : (2 * B₀) / δ < ρ k :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hρk_big
      have hρ_hi :
          (2 * (P.obj x yFeas + B - fMin + ((p : ℝ) + (q : ℝ)) * B₀ ^ 2) + 1) / (δ ^ 2 / 4) <
            ρ k :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hρk_big
      have hμ_ge : -B₀ ≤ μPre k j₀ := neg_le_of_abs_le (hμ_le k j₀)
      have hterm_pos : ρ k * (δ / 2) ≤ μPre k j₀ + ρ k * P.ineqCon x (ySeq k) j₀ := by
        have h1 : 2 * B₀ < ρ k * δ := (div_lt_iff₀ hδ).mp hρ_mid
        nlinarith [hρ_pos k]
      have hmax_ge : ρ k * (δ / 2) ≤ max 0 (μPre k j₀ + ρ k * P.ineqCon x (ySeq k) j₀) :=
        hterm_pos.trans (le_max_right _ _)
      have hj₀_lb :
          (ρ k * δ ^ 2) / 8 - B₀ ^ 2 / 2 ≤
            (1 / (2 * ρ k)) *
              ((max 0 (μPre k j₀ + ρ k * P.ineqCon x (ySeq k) j₀)) ^ 2 - (μPre k j₀) ^ 2) := by
        have hsq1 : (ρ k * (δ / 2)) ^ 2 ≤
            (max 0 (μPre k j₀ + ρ k * P.ineqCon x (ySeq k) j₀)) ^ 2 :=
          sq_le_sq' (by nlinarith [hρ_pos k]) hmax_ge
        have hsq2 : (μPre k j₀) ^ 2 ≤ B₀ ^ 2 := by
          rw [← sq_abs, ← sq_abs B₀, abs_of_nonneg hB₀_nn]
          exact pow_le_pow_left₀ (abs_nonneg _) (hμ_le k j₀) 2
        have hρ_ne := (hρ_pos k).ne'
        have h1 : (1 / (2 * ρ k)) * ((ρ k * (δ / 2)) ^ 2 - B₀ ^ 2) ≤
            (1 / (2 * ρ k)) *
              ((max 0 (μPre k j₀ + ρ k * P.ineqCon x (ySeq k) j₀)) ^ 2 - (μPre k j₀) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : (1 / (2 * ρ k)) * ((ρ k * (δ / 2)) ^ 2 - B₀ ^ 2) =
            (ρ k * δ ^ 2) / 8 - B₀ ^ 2 / (2 * ρ k) := by field_simp [hρ_ne]; ring
        have h3 : B₀ ^ 2 / (2 * ρ k) ≤ B₀ ^ 2 / 2 :=
          div_le_div_of_nonneg_left (sq_nonneg B₀) (by norm_num) (by linarith)
        linarith
      -- Sum over all j and all i
      have hineq_other : ∀ j : Fin p, -(B₀ ^ 2 / 2) ≤
          (1 / (2 * ρ k)) *
            ((max 0 (μPre k j + ρ k * P.ineqCon x (ySeq k) j)) ^ 2 - (μPre k j) ^ 2) := fun j ↦ by
        have h := hineq_nonneg k j
        have hdiv : B₀ ^ 2 / (2 * ρ k) ≤ B₀ ^ 2 / 2 :=
          div_le_div_of_nonneg_left (sq_nonneg B₀) (by norm_num) (by linarith)
        linarith
      have hineq_sum :
          (ρ k * δ ^ 2) / 8 - (p : ℝ) * (B₀ ^ 2 / 2) ≤
            (1 / (2 * ρ k)) *
              ∑ j, ((max 0 (μPre k j + ρ k * P.ineqCon x (ySeq k) j)) ^ 2 - (μPre k j) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        have herase :
            ∑ j ∈ Finset.univ.erase j₀, (-(B₀ ^ 2 / 2) : ℝ) ≤
              ∑ j ∈ Finset.univ.erase j₀,
                (1 / (2 * ρ k)) *
                  ((max 0 (μPre k j + ρ k * P.ineqCon x (ySeq k) j)) ^ 2 - (μPre k j) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hineq_other j
        have hp_eq : ((Finset.univ.erase j₀).card : ℝ) + 1 = (p : ℝ) := by
          have hp_pos : 1 ≤ p := Nat.succ_le_of_lt (Nat.zero_le j₀.val |>.trans_lt j₀.isLt)
          rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin,
            Nat.cast_sub hp_pos, Nat.cast_one]
          ring
        rw [Finset.sum_const, nsmul_eq_mul] at herase
        nlinarith [hj₀_lb]
      have heq_sum :
          -(q : ℝ) * (B₀ ^ 2 / 2) ≤
            (∑ i, lamPre k i * P.eqCon x (ySeq k) i) +
              (ρ k / 2) * ∑ i, (P.eqCon x (ySeq k) i) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        have h1 : ∑ _i : Fin q, (-(B₀ ^ 2 / 2) : ℝ) ≤
            ∑ i : Fin q,
              (lamPre k i * P.eqCon x (ySeq k) i + (ρ k / 2) * (P.eqCon x (ySeq k) i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ by
            have h := heq_nonneg k i
            have hdiv : B₀ ^ 2 / (2 * ρ k) ≤ B₀ ^ 2 / 2 :=
              div_le_div_of_nonneg_left (sq_nonneg B₀) (by norm_num) (by linarith)
            linarith
        simpa [Finset.sum_const, nsmul_eq_mul, mul_neg] using h1
      have htot_lb :
          fMin + (ρ k * δ ^ 2) / 8 - ((p : ℝ) + (q : ℝ)) * (B₀ ^ 2 / 2) ≤
            P.classicalAugLagrangian x (ρ k) (μPre k) (lamPre k) (ySeq k) := by
        rw [ParametricConstrainedProgram.classicalAugLagrangian_apply]
        linarith [hf_ge k]
      have hbig :
          2 * (P.obj x yFeas + B - fMin + ((p : ℝ) + (q : ℝ)) * B₀ ^ 2) + 1 <
            ρ k * (δ ^ 2 / 4) := (div_lt_iff₀ (by positivity)).mp hρ_hi
      nlinarith [hupper k, sq_nonneg B₀]
    · by_contra hne
      have hh_lim : Tendsto (fun k ↦ |P.eqCon x (ySeq k) i₀|) atTop (𝓝 |P.eqCon x yBar i₀|) :=
        (continuous_abs.tendsto _).comp (((hsmooth.2.2 i₀).continuous.tendsto yBar).comp hy_lim)
      have hpos : 0 < |P.eqCon x yBar i₀| := abs_pos.mpr hne
      let δ : ℝ := |P.eqCon x yBar i₀| / 2
      have hδ : 0 < δ := half_pos hpos
      have hev_h : ∀ᶠ k in atTop, δ < |P.eqCon x (ySeq k) i₀| :=
        hh_lim.eventually (Ioi_mem_nhds (half_lt_self hpos))
      have hev_ρ : ∀ᶠ k in atTop, max 1 (max ((2 * B₀) / δ)
          ((2 * (P.obj x yFeas + B - fMin + ((p : ℝ) + (q : ℝ)) * B₀ ^ 2) + 1) / (δ ^ 2 / 4))) <
            ρ k :=
        hρ_top.eventually (Filter.eventually_gt_atTop _)
      obtain ⟨k, hhk, hρk_big⟩ := (hev_h.and hev_ρ).exists
      have hρ1 : 1 < ρ k := (le_max_left _ _).trans_lt hρk_big
      have hρ_mid : (2 * B₀) / δ < ρ k :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hρk_big
      have hρ_hi :
          (2 * (P.obj x yFeas + B - fMin + ((p : ℝ) + (q : ℝ)) * B₀ ^ 2) + 1) / (δ ^ 2 / 4) <
            ρ k :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hρk_big
      have hlam_abs : |lamPre k i₀ / ρ k| ≤ δ / 2 := by
        rw [abs_div, abs_of_pos (hρ_pos k), div_le_iff₀ (hρ_pos k)]
        have h1 : 2 * B₀ < ρ k * δ := (div_lt_iff₀ hδ).mp hρ_mid
        linarith [hlam_le k i₀]
      have hshift_ge : δ / 2 ≤ |P.eqCon x (ySeq k) i₀ + lamPre k i₀ / ρ k| := by
        have htri := abs_sub_abs_le_abs_sub (P.eqCon x (ySeq k) i₀) (-(lamPre k i₀ / ρ k))
        rw [abs_neg, sub_neg_eq_add] at htri
        linarith
      have hi₀_lb :
          (ρ k * δ ^ 2) / 8 - B₀ ^ 2 / 2 ≤
            lamPre k i₀ * P.eqCon x (ySeq k) i₀ + (ρ k / 2) * (P.eqCon x (ySeq k) i₀) ^ 2 := by
        rw [heq_sq k i₀]
        have hsq1 : (δ / 2) ^ 2 ≤ (P.eqCon x (ySeq k) i₀ + lamPre k i₀ / ρ k) ^ 2 := by
          rw [← sq_abs (P.eqCon x (ySeq k) i₀ + lamPre k i₀ / ρ k)]
          exact pow_le_pow_left₀ (by positivity) hshift_ge 2
        have hsq2 : (lamPre k i₀) ^ 2 ≤ B₀ ^ 2 := by
          rw [← sq_abs, ← sq_abs B₀, abs_of_nonneg hB₀_nn]
          exact pow_le_pow_left₀ (abs_nonneg _) (hlam_le k i₀) 2
        have hdiv : (lamPre k i₀) ^ 2 / (2 * ρ k) ≤ B₀ ^ 2 / 2 :=
          (div_le_div_of_nonneg_right hsq2 (by positivity)).trans
            (div_le_div_of_nonneg_left (sq_nonneg B₀) (by norm_num) (by linarith))
        have hmul : (ρ k / 2) * (δ / 2) ^ 2 ≤
            (ρ k / 2) * (P.eqCon x (ySeq k) i₀ + lamPre k i₀ / ρ k) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq1 (by positivity)
        linarith
      have hineq_sum :
          -(p : ℝ) * (B₀ ^ 2 / 2) ≤
            (1 / (2 * ρ k)) *
              ∑ j, ((max 0 (μPre k j + ρ k * P.ineqCon x (ySeq k) j)) ^ 2 - (μPre k j) ^ 2) := by
        rw [Finset.mul_sum]
        have h1 : ∑ _j : Fin p, (-(B₀ ^ 2 / 2) : ℝ) ≤
            ∑ j : Fin p, (1 / (2 * ρ k)) *
              ((max 0 (μPre k j + ρ k * P.ineqCon x (ySeq k) j)) ^ 2 - (μPre k j) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ by
            have h := hineq_nonneg k j
            have hdiv : B₀ ^ 2 / (2 * ρ k) ≤ B₀ ^ 2 / 2 :=
              div_le_div_of_nonneg_left (sq_nonneg B₀) (by norm_num) (by linarith)
            linarith
        simpa [Finset.sum_const, nsmul_eq_mul, mul_neg] using h1
      have heq_sum :
          (ρ k * δ ^ 2) / 8 - (q : ℝ) * (B₀ ^ 2 / 2) ≤
            (∑ i, lamPre k i * P.eqCon x (ySeq k) i) +
              (ρ k / 2) * ∑ i, (P.eqCon x (ySeq k) i) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have herase :
            ∑ _i ∈ Finset.univ.erase i₀, (-(B₀ ^ 2 / 2) : ℝ) ≤
              ∑ i ∈ Finset.univ.erase i₀,
                (lamPre k i * P.eqCon x (ySeq k) i + (ρ k / 2) * (P.eqCon x (ySeq k) i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ by
            have h := heq_nonneg k i
            have hdiv : B₀ ^ 2 / (2 * ρ k) ≤ B₀ ^ 2 / 2 :=
              div_le_div_of_nonneg_left (sq_nonneg B₀) (by norm_num) (by linarith)
            linarith
        have hq_eq : ((Finset.univ.erase i₀).card : ℝ) + 1 = (q : ℝ) := by
          have hq_pos : 1 ≤ q := Nat.succ_le_of_lt (Nat.zero_le i₀.val |>.trans_lt i₀.isLt)
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
            Nat.cast_sub hq_pos, Nat.cast_one]
          ring
        rw [Finset.sum_const, nsmul_eq_mul] at herase
        nlinarith [hi₀_lb]
      have htot_lb :
          fMin + (ρ k * δ ^ 2) / 8 - ((p : ℝ) + (q : ℝ)) * (B₀ ^ 2 / 2) ≤
            P.classicalAugLagrangian x (ρ k) (μPre k) (lamPre k) (ySeq k) := by
        rw [ParametricConstrainedProgram.classicalAugLagrangian_apply]
        linarith [hf_ge k]
      have hbig :
          2 * (P.obj x yFeas + B - fMin + ((p : ℝ) + (q : ℝ)) * B₀ ^ 2) + 1 <
            ρ k * (δ ^ 2 / 4) := (div_lt_iff₀ (by positivity)).mp hρ_hi
      nlinarith [hupper k, sq_nonneg B₀]
  · -- Branch 2: maxConstrViolation → 0
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · have hg_le : ∀ k, P.ineqCon x (ySeq k) j ≤
          P.maxConstrViolation x (ρ k) (μPre k) (ySeq k) := fun k ↦ by
        calc P.ineqCon x (ySeq k) j
            ≤ P.auxIneqViolation x (ρ k) (μPre k) (ySeq k) j := le_max_left _ _
          _ ≤ |P.auxIneqViolation x (ρ k) (μPre k) (ySeq k) j| := le_abs_self _
          _ ≤ ‖P.auxIneqViolation x (ρ k) (μPre k) (ySeq k)‖ :=
              Real.norm_eq_abs _ ▸ norm_le_pi_norm _ j
          _ ≤ P.maxConstrViolation x (ρ k) (μPre k) (ySeq k) := le_max_right _ _
      exact le_of_tendsto_of_tendsto (((hsmooth.2.1 j).continuous.tendsto yBar).comp hy_lim)
        hviol_zero (Eventually.of_forall hg_le)
    · have hh_le : ∀ k, |P.eqCon x (ySeq k) i| ≤
          P.maxConstrViolation x (ρ k) (μPre k) (ySeq k) := fun k ↦
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm (P.eqCon x (ySeq k)) i).trans (le_max_left _ _)
      have habs_zero : Tendsto (fun k ↦ |P.eqCon x (ySeq k) i|) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ abs_nonneg _) hh_le hviol_zero
      have habs_lim : Tendsto (fun k ↦ |P.eqCon x (ySeq k) i|) atTop (𝓝 |P.eqCon x yBar i|) :=
        (continuous_abs.tendsto _).comp (((hsmooth.2.2 i).continuous.tendsto yBar).comp hy_lim)
      exact abs_eq_zero.mp (tendsto_nhds_unique habs_lim habs_zero)

/-- **Classical Inexact ALM KKT Limit Theorem**: let `ySeq k ∈ P.domain` converge to `yBar` under
`P.HasCompactFeasible x` and `P.HasSmoothFunctions x` with `ρ k ≥ ρMin > 0`, and let post-update
multipliers be `μPost k = P.classicalUpdateMu x (ρ k) (μPre k) (ySeq k)` and
`lamPost k = P.almUpdateLam x (ρ k) (lamPre k) (ySeq k)`. Suppose:
1. Feasibility enforcement: either (`Tendsto ρ atTop atTop`, `L_{ρ_k}(ySeq k) ≤ min + ε k`, and
   `(ε, μPre, lamPre)` bounded) or (`maxConstrViolation x (ρ k) (μPre k) (ySeq k) → 0` with
   `μPre k ≥ 0`);
2. Vanishing classical augmented Lagrangian gradient:
   `Tendsto (fun k ↦ ∇ (P.classicalAugLagrangian x (ρ k) (μPre k) (lamPre k)) (ySeq k)) atTop
   (𝓝 0)`;
3. Convergence of post-update multipliers `(μPost k, lamPost k) → (μBar, lamBar)` (or of pre-update
   multipliers `(μPre k, lamPre k) → (μBar, lamBar)` when `yBar ∈ P.feasibleSet x` and either
   `ρ k → ∞` or `maxConstrViolation → 0`).
Then `P.IsKKTPoint x yBar μBar lamBar` holds. -/
theorem isKKTPoint_of_classical_alm_subseq {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X}
    (hcomp : P.HasCompactFeasible x) (hsmooth : P.HasSmoothFunctions x)
    {ySeq : ℕ → EuclideanSpace ℝ (Fin n)} {yBar : EuclideanSpace ℝ (Fin n)}
    (hy_dom : ∀ k, ySeq k ∈ P.domain) (hy_lim : Tendsto ySeq atTop (𝓝 yBar))
    {ρ : ℕ → ℝ} {ρMin : ℝ} (hρMin : 0 < ρMin) (hρ_ge : ∀ k, ρMin ≤ ρ k)
    {μPre : ℕ → Fin p → ℝ} {lamPre : ℕ → Fin q → ℝ} {ε : ℕ → ℝ}
    (henforce :
      (Tendsto ρ atTop atTop ∧
        (∀ k z, z ∈ P.domain →
          P.classicalAugLagrangian x (ρ k) (μPre k) (lamPre k) (ySeq k) ≤
            P.classicalAugLagrangian x (ρ k) (μPre k) (lamPre k) z + ε k) ∧
        (∃ B : ℝ, ∀ k, ε k ≤ B ∧ ‖μPre k‖ ≤ B ∧ ‖lamPre k‖ ≤ B)) ∨
      (Tendsto (fun k ↦ P.maxConstrViolation x (ρ k) (μPre k) (ySeq k)) atTop (𝓝 0) ∧
        ∀ k j, 0 ≤ μPre k j))
    (hgrad_zero : Tendsto
      (fun k ↦ ∇ (P.classicalAugLagrangian x (ρ k) (μPre k) (lamPre k)) (ySeq k)) atTop (𝓝 0))
    {μBar : Fin p → ℝ} {lamBar : Fin q → ℝ}
    (hμ_lim : Tendsto (fun k ↦ P.classicalUpdateMu x (ρ k) (μPre k) (ySeq k)) atTop (𝓝 μBar))
    (hlam_lim : Tendsto (fun k ↦ P.almUpdateLam x (ρ k) (lamPre k) (ySeq k)) atTop (𝓝 lamBar)) :
    P.IsKKTPoint x yBar μBar lamBar := by
  have hρ_pos : ∀ k, 0 < ρ k := fun k ↦ hρMin.trans_le (hρ_ge k)
  have hyBar_feas : yBar ∈ P.feasibleSet x :=
    isFeasible_limit_of_classical_alm_subseq P hcomp hsmooth hy_dom hy_lim hρ_pos
      (henforce.imp id And.left)
  -- Dual feasibility: μBar ≥ 0
  have hμBar_nn : ∀ j, 0 ≤ μBar j := fun j ↦
    ge_of_tendsto ((continuous_apply j).tendsto μBar |>.comp hμ_lim)
      (Eventually.of_forall fun k ↦ P.classicalUpdateMu_nonneg x (ρ k) (μPre k) (ySeq k) j)
  -- Complementary slackness: if g_j(x, yBar) < 0, eventually classicalUpdateMu k j = 0
  have hinact_zero : ∀ j, P.ineqCon x yBar j < 0 →
      ∀ᶠ k in atTop, P.classicalUpdateMu x (ρ k) (μPre k) (ySeq k) j = 0 := fun j hj ↦ by
    have hg_lim : Tendsto (fun k ↦ P.ineqCon x (ySeq k) j) atTop (𝓝 (P.ineqCon x yBar j)) :=
      ((hsmooth.2.1 j).continuous.tendsto yBar).comp hy_lim
    let δ : ℝ := -(P.ineqCon x yBar j) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hev_g : ∀ᶠ k in atTop, P.ineqCon x (ySeq k) j < -δ :=
      hg_lim.eventually (Iio_mem_nhds (by dsimp [δ]; linarith))
    rcases henforce with ⟨hρ_top, -, ⟨B, hB⟩⟩ | ⟨hviol_zero, _⟩
    · let B₀ : ℝ := max 0 B
      have hev_ρ : ∀ᶠ k in atTop, B₀ / δ < ρ k :=
        hρ_top.eventually (Filter.eventually_gt_atTop _)
      filter_upwards [hev_g, hev_ρ] with k hgk hρk
      rw [ParametricConstrainedProgram.classicalUpdateMu_apply]
      have hμ_le : μPre k j ≤ B₀ :=
        (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (μPre k) j).trans
          ((hB k).2.1.trans (le_max_right 0 B)))
      have hB_lt : B₀ < ρ k * δ := (div_lt_iff₀ hδ).mp hρk
      exact max_eq_left (by nlinarith [hρ_pos k])
    · -- When maxConstrViolation → 0, max(g_j, -μ_j/ρ_k) → 0 while g_j < -δ < 0!
      -- Since max(g_j, -μ_j/ρ_k) ≥ -δ/2 eventually and g_j < -δ, max = -μ_j/ρ_k → 0,
      -- so μ_j / ρ_k < δ eventually, hence μ_j + ρ_k g_j < ρ_k δ - ρ_k δ = 0!
      have hev_viol : ∀ᶠ k in atTop, P.maxConstrViolation x (ρ k) (μPre k) (ySeq k) < δ / 2 :=
        hviol_zero.eventually (Iio_mem_nhds (half_pos hδ))
      filter_upwards [hev_g, hev_viol] with k hgk hvk
      rw [ParametricConstrainedProgram.classicalUpdateMu_apply]
      have haux_abs : |P.auxIneqViolation x (ρ k) (μPre k) (ySeq k) j| ≤
          P.maxConstrViolation x (ρ k) (μPre k) (ySeq k) := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm (P.auxIneqViolation x (ρ k) (μPre k) (ySeq k)) j).trans
          (le_max_right _ _)
      have haux_gt : -(δ / 2) < P.auxIneqViolation x (ρ k) (μPre k) (ySeq k) j := by
        linarith [(abs_le.mp haux_abs).1]
      rw [ParametricConstrainedProgram.auxIneqViolation_apply] at haux_gt
      have hdiv_gt : -(δ / 2) < -μPre k j / ρ k := by
        rcases max_choice (P.ineqCon x (ySeq k) j) (-μPre k j / ρ k) with h1 | h2
        · rw [h1] at haux_gt; linarith
        · rwa [h2] at haux_gt
      have hμ_lt : μPre k j < ρ k * (δ / 2) := by
        have h1 : -(δ / 2) * ρ k < (-μPre k j / ρ k) * ρ k :=
          mul_lt_mul_of_pos_right hdiv_gt (hρ_pos k)
        rw [div_mul_cancel₀ _ (hρ_pos k).ne'] at h1
        linarith
      exact max_eq_left (by nlinarith [hρ_pos k])
  have hcomp_slack : ∀ j, μBar j * P.ineqCon x yBar j = 0 := fun j ↦ by
    rcases lt_or_eq_of_le (hyBar_feas.2.1 j) with hneg | hact
    · have hμ0 : μBar j = 0 :=
        tendsto_nhds_unique ((continuous_apply j).tendsto μBar |>.comp hμ_lim)
          (tendsto_const_nhds.congr' ((hinact_zero j hneg).mono fun _ hk ↦ hk.symm))
      rw [hμ0, zero_mul]
    · rw [hact, mul_zero]
  -- Stationarity: pass to limit in gradient_classicalAugLagrangian
  have hgrad_f_cont : Continuous (fun z ↦ ∇ (P.obj x) z) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hsmooth.1.continuous_fderiv one_ne_zero)
  have hgrad_g_cont : ∀ j, Continuous (fun z ↦ ∇ (fun w ↦ P.ineqCon x w j) z) := fun j ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      ((hsmooth.2.1 j).continuous_fderiv one_ne_zero)
  have hgrad_h_cont : ∀ i, Continuous (fun z ↦ ∇ (fun w ↦ P.eqCon x w i) z) := fun i ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      ((hsmooth.2.2 i).continuous_fderiv one_ne_zero)
  have hgrad_lim : Tendsto
      (fun k ↦ ∇ (P.classicalAugLagrangian x (ρ k) (μPre k) (lamPre k)) (ySeq k))
      atTop (𝓝 (∇ (P.obj x) yBar +
        (∑ j, μBar j • ∇ (fun z ↦ P.ineqCon x z j) yBar) +
        (∑ i, lamBar i • ∇ (fun z ↦ P.eqCon x z i) yBar))) := by
    have h0 := (hgrad_f_cont.tendsto yBar).comp hy_lim
    have h1 : Tendsto
        (fun k ↦ ∑ j, P.classicalUpdateMu x (ρ k) (μPre k) (ySeq k) j •
          ∇ (fun z ↦ P.ineqCon x z j) (ySeq k))
        atTop (𝓝 (∑ j, μBar j • ∇ (fun z ↦ P.ineqCon x z j) yBar)) :=
      tendsto_finsetSum _ fun j _ ↦
        ((continuous_apply j).tendsto μBar |>.comp hμ_lim).smul
          ((hgrad_g_cont j).tendsto yBar |>.comp hy_lim)
    have h2 : Tendsto
        (fun k ↦ ∑ i, P.almUpdateLam x (ρ k) (lamPre k) (ySeq k) i •
          ∇ (fun z ↦ P.eqCon x z i) (ySeq k))
        atTop (𝓝 (∑ i, lamBar i • ∇ (fun z ↦ P.eqCon x z i) yBar)) :=
      tendsto_finsetSum _ fun i _ ↦
        ((continuous_apply i).tendsto lamBar |>.comp hlam_lim).smul
          ((hgrad_h_cont i).tendsto yBar |>.comp hy_lim)
    refine ((h0.add h1).add h2).congr fun k ↦ ?_
    rw [P.gradient_classicalAugLagrangian (hρ_pos k) (μPre k) (lamPre k) hsmooth (ySeq k)]
    rfl
  have hstat : ∇ (P.obj x) yBar +
      (∑ j, μBar j • ∇ (fun z ↦ P.ineqCon x z j) yBar) +
      (∑ i, lamBar i • ∇ (fun z ↦ P.eqCon x z i) yBar) = 0 :=
    tendsto_nhds_unique hgrad_lim hgrad_zero
  exact ⟨hyBar_feas, hμBar_nn, hcomp_slack, hstat⟩

/-- **Full Classical Inexact ALM Subsequential KKT Existence Theorem**: under
`HasCompactFeasible`, `HasSmoothFunctions`, and `HasMFCQOnFeasible`, let `yNext k ∈ P.domain` be
the inner-solver iterate at outer iteration `k` with `ρ k ≥ ρMin > 0`,
`μ (k + 1) = P.classicalUpdateMu x (ρ k) (μ k) (yNext k)`, and
`lam (k + 1) = P.almUpdateLam x (ρ k) (lam k) (yNext k)`. Suppose:
1. Diminishing inner gradient residual: `∇ (P.classicalAugLagrangian x (ρ k) (μ k) (lam k))
   (yNext k) → 0`;
2. Feasibility enforcement: either (`Tendsto ρ atTop atTop`, `L_{ρ_k}(yNext k) ≤ min + ε k`, and
   `(ε, μ, lam)` bounded — e.g. safeguarded ALM) or (`maxConstrViolation x (ρ k) (μ k) (yNext k) →
   0` with `μ k ≥ 0`).
Then:
- Every primal limit point `yBar` of `yNext` belongs to `P.feasibleSet x`;
- The sequence `(yNext k, μ (k + 1), lam (k + 1))` has a convergent subsequence whose limit
  `(yBar, μBar, lamBar)` satisfies `P.IsKKTPoint x yBar μBar lamBar`, and **every** joint limit
  point `(yBar, μBar, lamBar)` of `(yNext k, μ (k + 1), lam (k + 1))` is a KKT point of `P`. -/
theorem exists_convergent_subseq_isKKTPoint_classical {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X}
    (hcomp : P.HasCompactFeasible x) (hsmooth : P.HasSmoothFunctions x)
    (hmfcq : P.HasMFCQOnFeasible x)
    {yNext : ℕ → EuclideanSpace ℝ (Fin n)} (hy_dom : ∀ k, yNext k ∈ P.domain)
    {ρ : ℕ → ℝ} {ρMin : ℝ} (hρMin : 0 < ρMin) (hρ_ge : ∀ k, ρMin ≤ ρ k)
    {μ : ℕ → Fin p → ℝ} {lam : ℕ → Fin q → ℝ} {ε : ℕ → ℝ}
    (hμ_step : ∀ k, μ (k + 1) = P.classicalUpdateMu x (ρ k) (μ k) (yNext k))
    (hlam_step : ∀ k, lam (k + 1) = P.almUpdateLam x (ρ k) (lam k) (yNext k))
    (henforce :
      (Tendsto ρ atTop atTop ∧
        (∀ k z, z ∈ P.domain →
          P.classicalAugLagrangian x (ρ k) (μ k) (lam k) (yNext k) ≤
            P.classicalAugLagrangian x (ρ k) (μ k) (lam k) z + ε k) ∧
        (∃ B : ℝ, ∀ k, ε k ≤ B ∧ ‖μ k‖ ≤ B ∧ ‖lam k‖ ≤ B)) ∨
      (Tendsto (fun k ↦ P.maxConstrViolation x (ρ k) (μ k) (yNext k)) atTop (𝓝 0) ∧
        ∀ k j, 0 ≤ μ k j))
    (hgrad_zero : Tendsto
      (fun k ↦ ∇ (P.classicalAugLagrangian x (ρ k) (μ k) (lam k)) (yNext k)) atTop (𝓝 0)) :
    (∃ (yBar : EuclideanSpace ℝ (Fin n)) (μBar : Fin p → ℝ) (lamBar : Fin q → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun m ↦ yNext (φ m)) atTop (𝓝 yBar) ∧
      Tendsto (fun m ↦ μ (φ m + 1)) atTop (𝓝 μBar) ∧
      Tendsto (fun m ↦ lam (φ m + 1)) atTop (𝓝 lamBar) ∧
      P.IsKKTPoint x yBar μBar lamBar) ∧
    (∀ (yBar : EuclideanSpace ℝ (Fin n)) (μBar : Fin p → ℝ) (lamBar : Fin q → ℝ) (φ : ℕ → ℕ),
      StrictMono φ →
      Tendsto (fun m ↦ yNext (φ m)) atTop (𝓝 yBar) →
      Tendsto (fun m ↦ μ (φ m + 1)) atTop (𝓝 μBar) →
      Tendsto (fun m ↦ lam (φ m + 1)) atTop (𝓝 lamBar) →
      P.IsKKTPoint x yBar μBar lamBar) := by
  have hρ_pos : ∀ k, 0 < ρ k := fun k ↦ hρMin.trans_le (hρ_ge k)
  -- Helper: any joint convergent subsequence φ gives a KKT point
  have hjoint : ∀ (yBar : EuclideanSpace ℝ (Fin n)) (μBar : Fin p → ℝ) (lamBar : Fin q → ℝ)
      (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun m ↦ yNext (φ m)) atTop (𝓝 yBar) →
      Tendsto (fun m ↦ μ (φ m + 1)) atTop (𝓝 μBar) →
      Tendsto (fun m ↦ lam (φ m + 1)) atTop (𝓝 lamBar) →
      P.IsKKTPoint x yBar μBar lamBar := by
    intro yBar μBar lamBar φ hφ hy_sub hμ_sub hlam_sub
    refine isKKTPoint_of_classical_alm_subseq P hcomp hsmooth (fun m ↦ hy_dom (φ m)) hy_sub
      hρMin (fun m ↦ hρ_ge (φ m)) (ε := fun m ↦ ε (φ m)) ?_
      (hgrad_zero.comp hφ.tendsto_atTop)
      (hμ_sub.congr fun m ↦ hμ_step (φ m))
      (hlam_sub.congr fun m ↦ hlam_step (φ m))
    rcases henforce with ⟨hρ_top, hmin, ⟨B, hB⟩⟩ | ⟨hviol, hμ_nn⟩
    · exact Or.inl ⟨hρ_top.comp hφ.tendsto_atTop, fun m z hz ↦ hmin (φ m) z hz,
        ⟨B, fun m ↦ hB (φ m)⟩⟩
    · exact Or.inr ⟨hviol.comp hφ.tendsto_atTop, fun m j ↦ hμ_nn (φ m) j⟩
  refine ⟨?_, hjoint⟩
  -- Step 1: Extract primal convergent subsequence φ₁ with yNext (φ₁ m) → yBar
  obtain ⟨-, yBar, -, φ₁, hφ₁, hy₁⟩ := inexact_alm_step1_primal_compact_subseq P hcomp hy_dom
  have henf₁ :
      (Tendsto (fun m ↦ ρ (φ₁ m)) atTop atTop ∧
        (∀ m z, z ∈ P.domain →
          P.classicalAugLagrangian x (ρ (φ₁ m)) (μ (φ₁ m)) (lam (φ₁ m)) (yNext (φ₁ m)) ≤
            P.classicalAugLagrangian x (ρ (φ₁ m)) (μ (φ₁ m)) (lam (φ₁ m)) z + ε (φ₁ m)) ∧
        (∃ B : ℝ, ∀ m, ε (φ₁ m) ≤ B ∧ ‖μ (φ₁ m)‖ ≤ B ∧ ‖lam (φ₁ m)‖ ≤ B)) ∨
      Tendsto (fun m ↦ P.maxConstrViolation x (ρ (φ₁ m)) (μ (φ₁ m)) (yNext (φ₁ m)))
        atTop (𝓝 0) := by
    rcases henforce with ⟨hρ_top, hmin, ⟨B, hB⟩⟩ | ⟨hviol, _⟩
    · exact Or.inl ⟨hρ_top.comp hφ₁.tendsto_atTop, fun m z hz ↦ hmin (φ₁ m) z hz,
        ⟨B, fun m ↦ hB (φ₁ m)⟩⟩
    · exact Or.inr (hviol.comp hφ₁.tendsto_atTop)
  have hyBar_feas : yBar ∈ P.feasibleSet x :=
    isFeasible_limit_of_classical_alm_subseq P hcomp hsmooth (fun m ↦ hy_dom (φ₁ m)) hy₁
      (fun m ↦ hρ_pos (φ₁ m)) henf₁
  -- Step 2: Show μ (φ₁ m + 1) and lam (φ₁ m + 1) are bounded via MFCQ!
  have hinact₁ : ∀ j, P.ineqCon x yBar j < 0 → ∀ᶠ m in atTop, μ (φ₁ m + 1) j = 0 := fun j hj ↦ by
    have hg_lim : Tendsto (fun m ↦ P.ineqCon x (yNext (φ₁ m)) j) atTop (𝓝 (P.ineqCon x yBar j)) :=
      ((hsmooth.2.1 j).continuous.tendsto yBar).comp hy₁
    let δ : ℝ := -(P.ineqCon x yBar j) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hev_g : ∀ᶠ m in atTop, P.ineqCon x (yNext (φ₁ m)) j < -δ :=
      hg_lim.eventually (Iio_mem_nhds (by dsimp [δ]; linarith))
    rcases henforce with ⟨hρ_top, -, ⟨B, hB⟩⟩ | ⟨hviol_zero, _⟩
    · let B₀ : ℝ := max 0 B
      have hev_ρ : ∀ᶠ m in atTop, B₀ / δ < ρ (φ₁ m) :=
        (hρ_top.comp hφ₁.tendsto_atTop).eventually (Filter.eventually_gt_atTop _)
      filter_upwards [hev_g, hev_ρ] with m hgm hρm
      rw [hμ_step (φ₁ m), ParametricConstrainedProgram.classicalUpdateMu_apply]
      have hμ_le : μ (φ₁ m) j ≤ B₀ :=
        (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (μ (φ₁ m)) j).trans
          ((hB (φ₁ m)).2.1.trans (le_max_right 0 B)))
      have hB_lt : B₀ < ρ (φ₁ m) * δ := (div_lt_iff₀ hδ).mp hρm
      exact max_eq_left (by nlinarith [hρ_pos (φ₁ m)])
    · have hev_viol : ∀ᶠ m in atTop,
          P.maxConstrViolation x (ρ (φ₁ m)) (μ (φ₁ m)) (yNext (φ₁ m)) < δ / 2 :=
        (hviol_zero.comp hφ₁.tendsto_atTop).eventually (Iio_mem_nhds (half_pos hδ))
      filter_upwards [hev_g, hev_viol] with m hgm hvm
      rw [hμ_step (φ₁ m), ParametricConstrainedProgram.classicalUpdateMu_apply]
      have haux_abs : |P.auxIneqViolation x (ρ (φ₁ m)) (μ (φ₁ m)) (yNext (φ₁ m)) j| ≤
          P.maxConstrViolation x (ρ (φ₁ m)) (μ (φ₁ m)) (yNext (φ₁ m)) := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm (P.auxIneqViolation x (ρ (φ₁ m)) (μ (φ₁ m)) (yNext (φ₁ m))) j).trans
          (le_max_right _ _)
      have haux_gt : -(δ / 2) < P.auxIneqViolation x (ρ (φ₁ m)) (μ (φ₁ m)) (yNext (φ₁ m)) j := by
        linarith [(abs_le.mp haux_abs).1]
      rw [ParametricConstrainedProgram.auxIneqViolation_apply] at haux_gt
      have hdiv_gt : -(δ / 2) < -μ (φ₁ m) j / ρ (φ₁ m) := by
        rcases max_choice (P.ineqCon x (yNext (φ₁ m)) j) (-μ (φ₁ m) j / ρ (φ₁ m)) with h1 | h2
        · rw [h1] at haux_gt; linarith
        · rwa [h2] at haux_gt
      have hμ_lt : μ (φ₁ m) j < ρ (φ₁ m) * (δ / 2) := by
        have h1 : -(δ / 2) * ρ (φ₁ m) < (-μ (φ₁ m) j / ρ (φ₁ m)) * ρ (φ₁ m) :=
          mul_lt_mul_of_pos_right hdiv_gt (hρ_pos (φ₁ m))
        rw [div_mul_cancel₀ _ (hρ_pos (φ₁ m)).ne'] at h1
        linarith
      exact max_eq_left (by nlinarith [hρ_pos (φ₁ m)])
  have hstat₁ : Tendsto (fun m ↦
      ∇ (P.obj x) (yNext (φ₁ m)) +
        (∑ j, μ (φ₁ m + 1) j • ∇ (fun z ↦ P.ineqCon x z j) (yNext (φ₁ m))) +
        (∑ i, lam (φ₁ m + 1) i • ∇ (fun z ↦ P.eqCon x z i) (yNext (φ₁ m)))) atTop (𝓝 0) := by
    refine (hgrad_zero.comp hφ₁.tendsto_atTop).congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [P.gradient_classicalAugLagrangian (hρ_pos (φ₁ m)) (μ (φ₁ m)) (lam (φ₁ m)) hsmooth
      (yNext (φ₁ m))]
    simp only [hμ_step (φ₁ m), hlam_step (φ₁ m),
      ParametricConstrainedProgram.classicalUpdateMu_apply,
      ParametricConstrainedProgram.almUpdateLam_apply]
  obtain ⟨M, -, hM_bdd⟩ := inexact_alm_dual_bounded_along_subseq P hyBar_feas hsmooth hmfcq hy₁
    (fun m j ↦ by rw [hμ_step (φ₁ m)]; exact P.classicalUpdateMu_nonneg _ _ _ _ j)
    hinact₁ hstat₁
  -- Extract convergent subsequence φ₂ of (μ (φ₁ m + 1), lam (φ₁ m + 1)) in closedBall 0 M
  let dualSeq : ℕ → (Fin p → ℝ) × (Fin q → ℝ) := fun m ↦ (μ (φ₁ m + 1), lam (φ₁ m + 1))
  have hdual_mem : ∀ m, dualSeq m ∈ Metric.closedBall (0 : (Fin p → ℝ) × (Fin q → ℝ)) M :=
    fun m ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (hM_bdd m).1 (hM_bdd m).2
  obtain ⟨⟨μBar, lamBar⟩, -, φ₂, hφ₂, hdual_lim⟩ :=
    (isCompact_closedBall (0 : (Fin p → ℝ) × (Fin q → ℝ)) M).tendsto_subseq hdual_mem
  have hφ_comp : StrictMono (φ₁ ∘ φ₂) := hφ₁.comp hφ₂
  have hy_final : Tendsto (fun m ↦ yNext ((φ₁ ∘ φ₂) m)) atTop (𝓝 yBar) :=
    hy₁.comp hφ₂.tendsto_atTop
  have hμ_final : Tendsto (fun m ↦ μ ((φ₁ ∘ φ₂) m + 1)) atTop (𝓝 μBar) :=
    (continuous_fst.tendsto (μBar, lamBar)).comp hdual_lim
  have hlam_final : Tendsto (fun m ↦ lam ((φ₁ ∘ φ₂) m + 1)) atTop (𝓝 lamBar) :=
    (continuous_snd.tendsto (μBar, lamBar)).comp hdual_lim
  exact ⟨yBar, μBar, lamBar, φ₁ ∘ φ₂, hφ_comp, hy_final, hμ_final, hlam_final,
    hjoint yBar μBar lamBar (φ₁ ∘ φ₂) hφ_comp hy_final hμ_final hlam_final⟩

end Step2AndStep3ClassicalAlm

end Papers.arxiv_2505_04037
