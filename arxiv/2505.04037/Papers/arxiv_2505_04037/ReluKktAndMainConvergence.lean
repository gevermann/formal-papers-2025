module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kang Liu, Wei Peng, and Jianchen Hu, "Learning
based convex approximation for constrained parametric optimization", arXiv:2505.04037 (v1),
https://arxiv.org/abs/2505.04037v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2505_04037.InexactAlmConvergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences

/-!
# ReLU Multiplier KKT Impact, Main ICNN-ALM Convergence, and Sharpness Counterexamples

ReLU multiplier update KKT analysis, Clarke subdifferential stationarity of `alnAugLagrangian`,
end-to-end ICNN-ALM convergence theorems, 2D joint non-vacuity, and sharpness counterexamples for
Liu, Peng, and Hu, *"Learning based convex approximation for constrained parametric optimization"*
(`arXiv:2505.04037v1`, Section 5.1 and Appendix A.1.2–A.1.3).

## Main declarations

- `relu_update_caseA_inactive`, `relu_update_caseB_active`, `relu_update_caseC_no_violation`,
  `isFeasible_limit_of_aln_subseq`.
- `exists_effective_multipliers_of_mem_clarkeSubdiff_alnAugLagrangian`,
  `exists_convergent_subseq_isKKTPoint_aln`.
- `icnn_alm_converges_to_kkt_classical`, `icnn_aln_exact_inner_converges_to_kkt`.
- `constantPenalty1DProgram`, `counterexample_constant_penalty_inexact_alm`,
  `boundaryLinear1DProgram`, `counterexample_boundary_value_min_nonzero_grad`,
  `inactiveBox1DProgram`, `counterexample_relu_update_positive_init_slackness`,
  `joint2DProgram`, `exists_joint_nonvacuity_2d_icnn_alm`.

## Source correspondence

Formalizes compiled material from `arXiv:2505.04037v1` (`neurips_2025.tex`):

- Appendix A.1.3 (`\label{app:sub:relu_kkt}`, lines 704–750): `relu_update_caseA_inactive`,
  `relu_update_caseB_active`, `relu_update_caseC_no_violation`, `isFeasible_limit_of_aln_subseq`,
  `exists_effective_multipliers_of_mem_clarkeSubdiff_alnAugLagrangian`,
  `exists_convergent_subseq_isKKTPoint_aln`, `inactiveBox1DProgram`,
  `counterexample_relu_update_positive_init_slackness`.
- Section 5.1 (`\label{thm:aln_to_kkt_main}`, lines 377–388) & Appendix A.1.2
  (`\label{thm:inexact_alm_app}`, lines 632–682): `icnn_alm_converges_to_kkt_classical`,
  `icnn_aln_exact_inner_converges_to_kkt`, `constantPenalty1DProgram`,
  `counterexample_constant_penalty_inexact_alm`, `boundaryLinear1DProgram`,
  `counterexample_boundary_value_min_nonzero_grad`, `joint2DProgram`,
  `exists_joint_nonvacuity_2d_icnn_alm`.

## Formalization Notes

- **Appendix A.1.2 (`\label{thm:inexact_alm_app}`, lines 639–640 & 663–665)**: constant
  $\rho^k \equiv 1$ can stall outside the feasible set
  (`counterexample_constant_penalty_inexact_alm`), and exact boundary minimizers on $\mathcal{Y}$
  need not satisfy $\|\nabla_y L_{\rho^k}\| \to 0$
  (`counterexample_boundary_value_min_nonzero_grad`).
- **Appendix A.1.3, Case A (`\label{app:sub:relu_kkt}`, lines 706–713)**: raw ReLU updates keep
  $\mu^k_j = \mu^0_j > 0$ on strictly inactive constraints unless $\mu^0_j = 0$ or bounded $\rho$
  is paired with $\nu_k \to 0$ (`counterexample_relu_update_positive_init_slackness`), whereas the
  effective Clarke multiplier of `alnAugLagrangian` vanishes whenever $g_j < 0$.
-/

public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2505_04037

open Optimization

/-! ### 1. ReLU Multiplier Update Impact Analysis and ALN Feasibility -/

section ReluMultiplierImpact

/-- **Case A of ReLU multiplier update analysis (strictly inactive constraint at the limit)**:
when `yNext (φ m) → yBar`, `P.ineqCon x · j` is continuous at `yBar`, and `P.ineqCon x yBar j < 0`,
eventually `P.ineqCon x (yNext (φ m)) j < 0`, `Real.relu (P.ineqCon x (yNext (φ m)) j) = 0`, and
`P.alnUpdateMu x (ρ (φ m)) (μ (φ m)) (yNext (φ m)) j = max (μ (φ m) j) 0`; moreover, if
`μ (k + 1) = P.alnUpdateMu x (ρ k) (μ k) (yNext k)` and `μ (φ m + 1) j → μBar`, then under either
(`μ 0 j = 0` and `∀ k, P.ineqCon x (yNext k) j ≤ 0`) or (`0 < ρ (φ m) ≤ ρMax`, `0 ≤ μ (φ m) j`,
and `maxConstrViolation → 0` along `φ`), `μBar = 0` and `μBar * P.ineqCon x yBar j = 0`. -/
theorem relu_update_caseA_inactive {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X} {j : Fin p}
    {yNext : ℕ → EuclideanSpace ℝ (Fin n)} {yBar : EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → ℕ} (hy_lim : Tendsto (fun m ↦ yNext (φ m)) atTop (𝓝 yBar))
    (hg_cont : ContinuousAt (fun z ↦ P.ineqCon x z j) yBar)
    (hneg : P.ineqCon x yBar j < 0) (ρ : ℕ → ℝ) (μ : ℕ → Fin p → ℝ) :
    (∀ᶠ m in atTop,
      P.ineqCon x (yNext (φ m)) j < 0 ∧ Real.relu (P.ineqCon x (yNext (φ m)) j) = 0 ∧
      P.alnUpdateMu x (ρ (φ m)) (μ (φ m)) (yNext (φ m)) j = max (μ (φ m) j) 0 ∧
      (0 ≤ μ (φ m) j → P.alnUpdateMu x (ρ (φ m)) (μ (φ m)) (yNext (φ m)) j = μ (φ m) j)) ∧
    ∀ {μBar ρMax : ℝ},
      (∀ k, μ (k + 1) = P.alnUpdateMu x (ρ k) (μ k) (yNext k)) →
      Tendsto (fun m ↦ μ (φ m + 1) j) atTop (𝓝 μBar) →
      ((μ 0 j = 0 ∧ ∀ k, P.ineqCon x (yNext k) j ≤ 0) ∨
        ((∀ m, 0 < ρ (φ m) ∧ ρ (φ m) ≤ ρMax ∧ 0 ≤ μ (φ m) j) ∧
          Tendsto (fun m ↦ P.maxConstrViolation x (ρ (φ m)) (μ (φ m)) (yNext (φ m)))
            atTop (𝓝 0))) →
      μBar = 0 ∧ μBar * P.ineqCon x yBar j = 0 := by
  have hg_lim : Tendsto (fun m ↦ P.ineqCon x (yNext (φ m)) j) atTop (𝓝 (P.ineqCon x yBar j)) :=
    hg_cont.tendsto.comp hy_lim
  have hpart1 : ∀ᶠ m in atTop,
      P.ineqCon x (yNext (φ m)) j < 0 ∧ Real.relu (P.ineqCon x (yNext (φ m)) j) = 0 ∧
      P.alnUpdateMu x (ρ (φ m)) (μ (φ m)) (yNext (φ m)) j = max (μ (φ m) j) 0 ∧
      (0 ≤ μ (φ m) j → P.alnUpdateMu x (ρ (φ m)) (μ (φ m)) (yNext (φ m)) j = μ (φ m) j) := by
    filter_upwards [hg_lim.eventually (Iio_mem_nhds hneg)] with m hm
    have hr0 : Real.relu (P.ineqCon x (yNext (φ m)) j) = 0 := Real.relu_of_nonpos hm.le
    have hupd : P.alnUpdateMu x (ρ (φ m)) (μ (φ m)) (yNext (φ m)) j = max (μ (φ m) j) 0 := by
      rw [ParametricConstrainedProgram.alnUpdateMu_apply, hr0, mul_zero, add_zero]
    exact ⟨hm, hr0, hupd, fun hnn ↦ hupd.trans (max_eq_left hnn)⟩
  refine ⟨hpart1, fun {μBar ρMax} hμ_step hμ_lim hbranch ↦ ?_⟩
  suffices hzero : μBar = 0 from ⟨hzero, by rw [hzero, zero_mul]⟩
  rcases hbranch with ⟨hμ0, hall_le⟩ | ⟨hρμ, hviol⟩
  · have hall_zero : ∀ k, μ k j = 0 := fun k ↦ by
      induction k with
      | zero => exact hμ0
      | succ k ih =>
        rw [hμ_step k, ParametricConstrainedProgram.alnUpdateMu_apply, ih,
          Real.relu_of_nonpos (hall_le k), mul_zero, add_zero, max_self]
    exact tendsto_nhds_unique hμ_lim (tendsto_const_nhds.congr fun m ↦ (hall_zero (φ m + 1)).symm)
  · let δ : ℝ := -(P.ineqCon x yBar j) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hg_lt_neg_δ : P.ineqCon x yBar j < -δ := by dsimp [δ]; linarith
    let C : ℝ := max 0 ρMax
    have hub_zero : Tendsto
        (fun m ↦ P.maxConstrViolation x (ρ (φ m)) (μ (φ m)) (yNext (φ m)) * C) atTop (𝓝 0) := by
      simpa using hviol.mul_const C
    have hev_le : ∀ᶠ m in atTop,
        μ (φ m + 1) j ≤ P.maxConstrViolation x (ρ (φ m)) (μ (φ m)) (yNext (φ m)) * C := by
      filter_upwards [hpart1, hg_lim.eventually (Iio_mem_nhds hg_lt_neg_δ),
        hviol.eventually (Iio_mem_nhds (half_pos hδ))] with m hm hgm hvm
      obtain ⟨hρ_pos, hρ_le, hμ_nn⟩ := hρμ m
      rw [hμ_step (φ m), hm.2.2.2 hμ_nn]
      have haux_ge : -(P.maxConstrViolation x (ρ (φ m)) (μ (φ m)) (yNext (φ m))) ≤
          P.auxIneqViolation x (ρ (φ m)) (μ (φ m)) (yNext (φ m)) j :=
        (abs_le.mp ((Real.norm_eq_abs _ ▸
          norm_le_pi_norm (P.auxIneqViolation x (ρ (φ m)) (μ (φ m)) (yNext (φ m))) j).trans
          (le_max_right _ _))).1
      rw [ParametricConstrainedProgram.auxIneqViolation_apply] at haux_ge
      have hdiv_ge : -(P.maxConstrViolation x (ρ (φ m)) (μ (φ m)) (yNext (φ m))) ≤
          -μ (φ m) j / ρ (φ m) := by
        rcases max_choice (P.ineqCon x (yNext (φ m)) j) (-μ (φ m) j / ρ (φ m)) with h1 | h2
        · rw [h1] at haux_ge; linarith
        · rwa [h2] at haux_ge
      have hmul := mul_le_mul_of_nonneg_right hdiv_ge hρ_pos.le
      rw [div_mul_cancel₀ _ hρ_pos.ne'] at hmul
      exact (by linarith : μ (φ m) j ≤ _ * ρ (φ m)).trans
        (mul_le_mul_of_nonneg_left (hρ_le.trans (le_max_right 0 ρMax))
          (P.maxConstrViolation_nonneg _ _ _ _))
    exact tendsto_nhds_unique hμ_lim (squeeze_zero'
      (Eventually.of_forall fun m ↦ by rw [hμ_step (φ m)]; exact P.alnUpdateMu_nonneg _ _ _ _ j)
      hev_le hub_zero)

/-- **Case B of ReLU multiplier update analysis (active constraint at the limit)**: when
`P.ineqCon x yBar j = 0` and `P.alnUpdateMu x (ρ m) (μPre m) (ySeq m) j → μBar`, both dual
feasibility `0 ≤ μBar` and complementary slackness `μBar * P.ineqCon x yBar j = 0` hold. -/
theorem relu_update_caseB_active {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X} {j : Fin p}
    {yBar : EuclideanSpace ℝ (Fin n)} (hact : P.ineqCon x yBar j = 0)
    {ρ : ℕ → ℝ} {μPre : ℕ → Fin p → ℝ} {ySeq : ℕ → EuclideanSpace ℝ (Fin n)} {μBar : ℝ}
    (hμ_lim : Tendsto (fun m ↦ P.alnUpdateMu x (ρ m) (μPre m) (ySeq m) j) atTop (𝓝 μBar)) :
    0 ≤ μBar ∧ μBar * P.ineqCon x yBar j = 0 :=
  ⟨ge_of_tendsto hμ_lim
      (Eventually.of_forall fun m ↦ P.alnUpdateMu_nonneg x (ρ m) (μPre m) (ySeq m) j),
    by rw [hact, mul_zero]⟩

/-- **Case C of ReLU multiplier update analysis (impossibility of persistent violation)**: if
`0 ≤ ρ k` and `μ (k + 1) = P.alnUpdateMu x (ρ k) (μ k) (yNext k)` for all `k`, and along a
strictly increasing subsequence `φ`, `yNext (φ m) → yBar`, `P.ineqCon x · j` is continuous at
`yBar`, `0 < ρMin ≤ ρ (φ m)`, and `μ (φ m) j` is bounded above, then `P.ineqCon x yBar j ≤ 0`. -/
theorem relu_update_caseC_no_violation {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X} {j : Fin p}
    {ρ : ℕ → ℝ} (hρ_nn : ∀ k, 0 ≤ ρ k)
    {μ : ℕ → Fin p → ℝ} {yNext : ℕ → EuclideanSpace ℝ (Fin n)}
    (hμ_step : ∀ k, μ (k + 1) = P.alnUpdateMu x (ρ k) (μ k) (yNext k))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {yBar : EuclideanSpace ℝ (Fin n)}
    (hy_lim : Tendsto (fun m ↦ yNext (φ m)) atTop (𝓝 yBar))
    (hg_cont : ContinuousAt (fun z ↦ P.ineqCon x z j) yBar)
    {ρMin : ℝ} (hρMin : 0 < ρMin) (hρ_ge : ∀ m, ρMin ≤ ρ (φ m))
    (hbdd : ∃ B : ℝ, ∀ m, μ (φ m) j ≤ B) :
    P.ineqCon x yBar j ≤ 0 := by
  by_contra hpos; push Not at hpos; obtain ⟨B, hB⟩ := hbdd
  have hμ_mono : Monotone (fun k ↦ μ k j) := monotone_nat_of_le_succ fun k ↦ by
    rw [hμ_step k]; exact P.le_alnUpdateMu x (hρ_nn k) (yNext k)
  let δ : ℝ := P.ineqCon x yBar j / 2
  have hδ : 0 < δ := half_pos hpos
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    ((hg_cont.tendsto.comp hy_lim).eventually (Ioi_mem_nhds (half_lt_self hpos)))
  have hstep_inc : ∀ m ≥ M₀, μ (φ m) j + ρMin * δ ≤ μ (φ (m + 1)) j := fun m hm ↦ by
    have hg_pos : δ < P.ineqCon x (yNext (φ m)) j := hM₀ m hm
    have h1 : μ (φ m) j + ρMin * δ ≤ μ (φ m + 1) j := by
      rw [hμ_step (φ m), ParametricConstrainedProgram.alnUpdateMu_apply,
        Real.relu_of_nonneg (hδ.trans hg_pos).le]
      exact (add_le_add_right (mul_le_mul (hρ_ge m) hg_pos.le hδ.le
        (hρMin.le.trans (hρ_ge m))) _).trans (le_max_left _ _)
    exact h1.trans (hμ_mono (Nat.succ_le_of_lt (hφ (Nat.lt_succ_self m))))
  have hind : ∀ r : ℕ, μ (φ M₀) j + (r : ℝ) * (ρMin * δ) ≤ μ (φ (M₀ + r)) j := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      have hinc := hstep_inc (M₀ + r) (Nat.le_add_right M₀ r)
      rw [← Nat.add_assoc]; push_cast; linarith
  obtain ⟨r, hr⟩ := exists_nat_gt ((B - μ (φ M₀) j) / (ρMin * δ))
  have := (div_lt_iff₀ (mul_pos hρMin hδ)).mp hr
  linarith [hind r, hB (M₀ + r)]

/-- **Primal feasibility of ALN augmented Lagrangian limit points**: under `P.HasCompactFeasible x`
and `P.HasSmoothFunctions x`, if `ySeq k ∈ P.domain` converges to `yBar`, `0 < ρ k`, and either
(`Tendsto ρ atTop atTop` with `ε`-optimality of `P.alnAugLagrangian`, `0 ≤ μPre k j`, and bounded
`(ε, lamPre)`) or `maxConstrViolation → 0`, then `yBar ∈ P.feasibleSet x`. -/
theorem isFeasible_limit_of_aln_subseq {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X}
    (hcomp : P.HasCompactFeasible x) (hsmooth : P.HasSmoothFunctions x)
    {ySeq : ℕ → EuclideanSpace ℝ (Fin n)} {yBar : EuclideanSpace ℝ (Fin n)}
    (hy_dom : ∀ k, ySeq k ∈ P.domain) (hy_lim : Tendsto ySeq atTop (𝓝 yBar))
    {ρ : ℕ → ℝ} {μPre : ℕ → Fin p → ℝ} {lamPre : ℕ → Fin q → ℝ} {ε : ℕ → ℝ}
    (hρ_pos : ∀ k, 0 < ρ k)
    (henforce :
      (Tendsto ρ atTop atTop ∧
        (∀ k z, z ∈ P.domain →
          P.alnAugLagrangian x (ρ k) (μPre k) (lamPre k) (ySeq k) ≤
            P.alnAugLagrangian x (ρ k) (μPre k) (lamPre k) z + ε k) ∧
        (∀ k j, 0 ≤ μPre k j) ∧ (∃ B : ℝ, ∀ k, ε k ≤ B ∧ ‖lamPre k‖ ≤ B)) ∨
      Tendsto (fun k ↦ P.maxConstrViolation x (ρ k) (μPre k) (ySeq k)) atTop (𝓝 0)) :
    yBar ∈ P.feasibleSet x := by
  rcases henforce with ⟨hρ_top, hmin, hμ_nn, ⟨B, hB⟩⟩ | hviol_zero
  · have hyBar_dom : yBar ∈ P.domain :=
      hcomp.1.isClosed.mem_of_tendsto hy_lim (Eventually.of_forall hy_dom)
    obtain ⟨yFeas, hyFeas⟩ := hcomp.2.1
    obtain ⟨fMin, hfMin⟩ :=
      (hcomp.1.image_of_continuousOn hsmooth.1.continuous.continuousOn).bddBelow
    let B₀ : ℝ := max 0 B
    let C : ℝ := max 0 (P.obj x yFeas + B - fMin + (q : ℝ) * B₀ ^ 2)
    have hpen_bound : ∀ k, 1 ≤ ρ k →
        (ρ k / 4) * ((∑ j, (Real.relu (P.ineqCon x (ySeq k) j)) ^ 2) +
          (∑ i, (P.eqCon x (ySeq k) i) ^ 2)) ≤ C := fun k hρ1 ↦ by
      have hupper :
          P.alnAugLagrangian x (ρ k) (μPre k) (lamPre k) (ySeq k) ≤ P.obj x yFeas + B := by
        have h1 := hmin k yFeas (P.feasibleSet_subset_domain x hyFeas)
        rw [P.alnAugLagrangian_eq_obj_of_isFeasible (ρ k) (μPre k) (lamPre k) hyFeas] at h1
        linarith [(hB k).1]
      have hμ_sum : 0 ≤ ∑ j, μPre k j * Real.relu (P.ineqCon x (ySeq k) j) :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hμ_nn k j) (Real.relu_nonneg _)
      have heq_sum : (ρ k / 4) * (∑ i, (P.eqCon x (ySeq k) i) ^ 2) - (q : ℝ) * B₀ ^ 2 ≤
          (∑ i, lamPre k i * P.eqCon x (ySeq k) i) +
            (ρ k / 2) * (∑ i, (P.eqCon x (ySeq k) i) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hsum : ∑ i : Fin q, ((ρ k / 4) * (P.eqCon x (ySeq k) i) ^ 2 - B₀ ^ 2) ≤
            ∑ i : Fin q, (lamPre k i * P.eqCon x (ySeq k) i +
              (ρ k / 2) * (P.eqCon x (ySeq k) i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ by
            have hlam_sq : (lamPre k i) ^ 2 ≤ B₀ ^ 2 := by
              rw [← sq_abs, ← sq_abs B₀, abs_of_nonneg (le_max_left 0 B)]
              exact pow_le_pow_left₀ (abs_nonneg _) ((Real.norm_eq_abs _ ▸
                norm_le_pi_norm (lamPre k) i).trans ((hB k).2.trans (le_max_right 0 B))) 2
            have hdiv : (lamPre k i) ^ 2 / ρ k ≤ B₀ ^ 2 :=
              (div_le_iff₀ (hρ_pos k)).mpr (hlam_sq.trans (by nlinarith [sq_nonneg B₀]))
            have hident : lamPre k i * P.eqCon x (ySeq k) i +
                (ρ k / 2) * (P.eqCon x (ySeq k) i) ^ 2 =
                (ρ k / 4) * (P.eqCon x (ySeq k) i) ^ 2 +
                  (ρ k / 4) * (P.eqCon x (ySeq k) i + 2 * lamPre k i / ρ k) ^ 2 -
                  (lamPre k i) ^ 2 / ρ k := by
              have hne := (hρ_pos k).ne'; field_simp [hne]; ring
            linarith [mul_nonneg (by positivity : 0 ≤ ρ k / 4)
              (sq_nonneg (P.eqCon x (ySeq k) i + 2 * lamPre k i / ρ k))]
        simpa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] using hsum
      have hineq_ge : (ρ k / 4) * (∑ j, (Real.relu (P.ineqCon x (ySeq k) j)) ^ 2) ≤
          (ρ k / 2) * (∑ j, almIneqPenalty (P.ineqCon x (ySeq k) j)) := by
        have hsum_nn : 0 ≤ ∑ j, (Real.relu (P.ineqCon x (ySeq k) j)) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        simp only [almIneqPenalty_apply]
        nlinarith [hρ_pos k, hsum_nn]
      rw [ParametricConstrainedProgram.alnAugLagrangian_apply, mul_add] at hupper
      simp only [almEqPenalty_apply] at hupper
      exact le_trans (by linarith [hfMin ⟨ySeq k, hy_dom k, rfl⟩]) (le_max_right 0 _)
    have hsq_zero : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ), Continuous u →
        (∀ k, (u (ySeq k)) ^ 2 ≤ (∑ j', (Real.relu (P.ineqCon x (ySeq k) j')) ^ 2) +
          (∑ i', (P.eqCon x (ySeq k) i') ^ 2)) → u yBar = 0 := fun u hu hle ↦ by
      have hev : ∀ᶠ k in atTop, (u (ySeq k)) ^ 2 ≤ (4 * C) / ρ k := by
        filter_upwards [hρ_top.eventually (Filter.eventually_ge_atTop 1)] with k hρ1
        rw [le_div_iff₀ (hρ_pos k)]; nlinarith [hle k, hpen_bound k hρ1, hρ_pos k]
      have hinv : Tendsto (fun k ↦ (4 * C) / ρ k) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hρ_top).const_mul (4 * C)
      exact sq_eq_zero_iff.mp (tendsto_nhds_unique (((hu.pow 2).tendsto yBar).comp hy_lim)
        (squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) hev hinv))
    refine ⟨hyBar_dom, fun j ↦ ?_, fun i ↦ hsq_zero _ (hsmooth.2.2 i).continuous fun k ↦
      (Finset.single_le_sum (f := fun i' ↦ (P.eqCon x (ySeq k) i') ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))⟩
    have hr0 := hsq_zero (fun z ↦ Real.relu (P.ineqCon x z j))
      (Real.continuous_relu.comp (hsmooth.2.1 j).continuous) fun k ↦
      (Finset.single_le_sum (f := fun j' ↦ (Real.relu (P.ineqCon x (ySeq k) j')) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    by_contra hgt; push Not at hgt; rw [Real.relu_of_nonneg hgt.le] at hr0; linarith
  · exact isFeasible_limit_of_classical_alm_subseq P hcomp hsmooth hy_dom hy_lim
      (lamPre := lamPre) (ε := ε) hρ_pos (Or.inr hviol_zero)

end ReluMultiplierImpact

/-! ### 2. Nonsmooth Clarke Stationarity of `alnAugLagrangian` and ALN KKT Convergence -/

section AlnClarkeStationarity

private lemma hasStrictFDerivAt_congr_of_eventuallyEq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasStrictFDerivAt f f' x) (heq : g =ᶠ[𝓝 x] f) : HasStrictFDerivAt g f' x := by
  rw [hasStrictFDerivAt_iff_isLittleO] at hf ⊢
  refine hf.congr' ?_ EventuallyEq.rfl
  filter_upwards [prod_mem_nhds heq heq] with q hq
  have h1 : g q.1 = f q.1 := hq.1
  have h2 : g q.2 = f q.2 := hq.2
  rw [h1, h2]

private lemma isLocallyLipschitzWithAt_of_hasStrictFDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hf : HasStrictFDerivAt f f' x) :
    VariationalAnalysis.IsLocallyLipschitzWithAt (‖f'‖ + 1) f x := by
  obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := mem_nhds_prod_iff.mp (hf.isLittleO.bound zero_lt_one)
  refine ⟨add_nonneg (norm_nonneg _) zero_le_one, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂,
    fun y hy z hz ↦ ?_⟩
  have hbd : ‖f y - f z - f' (y - z)‖ ≤ 1 * ‖y - z‖ := hsub (mk_mem_prod hy.1 hz.2)
  calc |f y - f z|
      = ‖(f y - f z - f' (y - z)) + f' (y - z)‖ := by rw [← Real.norm_eq_abs, sub_add_cancel]
    _ ≤ ‖f y - f z - f' (y - z)‖ + ‖f' (y - z)‖ := norm_add_le _ _
    _ ≤ 1 * ‖y - z‖ + ‖f'‖ * ‖y - z‖ := add_le_add hbd (f'.le_opNorm (y - z))
    _ = (‖f'‖ + 1) * ‖y - z‖ := by ring

private lemma relu_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (z : ℝ) :
    Real.relu (c * z) = c * Real.relu z := by
  rcases le_total z 0 with hz | hz
  · rw [Real.relu_of_nonpos hz, mul_zero,
      Real.relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hz)]
  · rw [Real.relu_of_nonneg hz, Real.relu_of_nonneg (mul_nonneg hc hz)]

private lemma relu_add_le_add_relu (a b : ℝ) :
    Real.relu (a + b) ≤ Real.relu a + Real.relu b := by
  rw [Real.relu_def, Real.relu_def, Real.relu_def]
  exact max_le (by positivity) (by linarith [le_max_right (0 : ℝ) a, le_max_right (0 : ℝ) b])

private lemma abs_relu_sub_relu_le (a b : ℝ) : |Real.relu a - Real.relu b| ≤ |a - b| := by
  have hone : ∀ u v : ℝ, Real.relu u - Real.relu v ≤ |u - v| := fun u v ↦ by
    rw [Real.relu_def, Real.relu_def]
    exact sub_le_iff_le_add.mpr (max_le (add_nonneg (abs_nonneg _) (le_max_left 0 v))
      (by linarith [le_abs_self (u - v), le_max_right (0 : ℝ) v]))
  exact abs_sub_le_iff.mpr ⟨hone a b, abs_sub_comm a b ▸ hone b a⟩

private lemma clarkeDirDeriv_finset_sum_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {g : ι → E → ℝ} {y : E}
    (hlip : ∀ j ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (g j) y) (v : E) {b : ι → ℝ}
    (hb : ∀ j ∈ s, VariationalAnalysis.clarkeDirDeriv (g j) y v ≤ (b j : EReal)) :
    VariationalAnalysis.clarkeDirDeriv (fun z ↦ ∑ j ∈ s, g j z) y v ≤
      ((∑ j ∈ s, b j : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [show (fun _ : E ↦ (0 : ℝ)) = (0 : E → ℝ) from rfl]
  | insert j₀ s hj₀ ih =>
    have heq : (fun z ↦ ∑ j ∈ insert j₀ s, g j z) = g j₀ + fun z ↦ ∑ j ∈ s, g j z :=
      funext fun _ ↦ Finset.sum_insert hj₀
    rw [heq, Finset.sum_insert hj₀, EReal.coe_add]
    exact (VariationalAnalysis.clarkeDirDeriv_add_le
      (.inl (hlip j₀ (Finset.mem_insert_self j₀ s))) v).trans
      (add_le_add (hb j₀ (Finset.mem_insert_self j₀ s))
        (ih (fun j hj ↦ hlip j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))))

private lemma exists_Icc_weights_of_le_sum_relu {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℕ} (η : E →L[ℝ] ℝ) (T : E →ₗ[ℝ] (Fin p → ℝ))
    (hle : ∀ v : E, η v ≤ ∑ j, Real.relu (T v j)) :
    ∃ α : Fin p → ℝ, (∀ j, α j ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ v : E, η v = ∑ j, α j * T v j := by
  let pSub : (Fin p → ℝ) → ℝ := fun u ↦ ∑ j, Real.relu (u j)
  have hker : LinearMap.ker T ≤ LinearMap.ker η.toLinearMap := fun v hv ↦ by
    rw [LinearMap.mem_ker] at hv ⊢
    have hp1 : η v ≤ 0 := by have h := hle v; rw [hv] at h; simpa using h
    have hp2 : -(η v) ≤ 0 := by
      have h := hle (-v); rw [T.map_neg, hv, neg_zero, η.map_neg] at h; simpa using h
    change η v = 0; linarith
  let f₀ : (Fin p → ℝ) →ₗ.[ℝ] ℝ := ⟨LinearMap.range T,
    ((LinearMap.ker T).liftQ η.toLinearMap hker).comp T.quotKerEquivRange.symm.toLinearMap⟩
  have hf₀_apply : ∀ v : E, f₀ ⟨T v, LinearMap.mem_range_self T v⟩ = η v := fun v ↦ by
    change ((LinearMap.ker T).liftQ η.toLinearMap hker)
      (T.quotKerEquivRange.symm (T.quotKerEquivRange (Submodule.Quotient.mk v))) = _
    rw [LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]; rfl
  obtain ⟨gExt, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear f₀ pSub
    (fun c hc u ↦ by
      dsimp only [pSub]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ relu_mul_of_nonneg hc.le (u j))
    (fun u w ↦ by
      dsimp only [pSub]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ relu_add_le_add_relu (u j) (w j))
    (by rintro ⟨u, v, rfl⟩; rw [hf₀_apply v]; exact hle v)
  let α : Fin p → ℝ := fun j ↦ gExt (Pi.single j (1 : ℝ) : Fin p → ℝ)
  refine ⟨α, fun j ↦ ⟨?_, ?_⟩, fun v ↦ ?_⟩
  · have h := hg_le (-(Pi.single j (1 : ℝ) : Fin p → ℝ)); dsimp only [pSub] at h
    rw [gExt.map_neg, Finset.sum_eq_single j (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)] at h
    simp only [Pi.neg_apply, Pi.single_eq_same] at h
    rw [Real.relu_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)] at h
    change 0 ≤ gExt (Pi.single j (1 : ℝ) : Fin p → ℝ); linarith
  · have h := hg_le (Pi.single j (1 : ℝ) : Fin p → ℝ); dsimp only [pSub] at h
    rw [Finset.sum_eq_single j (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)] at h
    simpa [α, Real.relu_of_nonneg zero_le_one] using h
  · have h1 : η v = gExt (T v) :=
      (hf₀_apply v).symm.trans (hg_ext ⟨T v, LinearMap.mem_range_self T v⟩).symm
    have hTv : T v = ∑ j, T v j • (Pi.single j (1 : ℝ) : Fin p → ℝ) := by
      ext r; simp [Pi.single_apply]
    conv_lhs => rw [h1, hTv, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [gExt.map_smul, smul_eq_mul, mul_comm]

/-- **Effective multiplier representation for Clarke subgradients of `alnAugLagrangian`**: under
`P.HasSmoothFunctions x`, `0 ≤ ρ`, and `∀ j, 0 ≤ μ j`, for every `y : EuclideanSpace ℝ (Fin n)` and
every `ξ ∈ VariationalAnalysis.clarkeSubdiff (P.alnAugLagrangian x ρ μ lam) y`, there exists an
effective inequality multiplier `μEff : Fin p → ℝ` with `0 ≤ μEff j`, `μEff j = 0` when `g_j < 0`,
`μEff j ≤ μ j` when `g_j = 0`, `μEff j = P.alnUpdateMu x ρ μ y j` when `0 < g_j`, and Riesz dual
matching `∇ f_x(y) + ∑_j μEff_j ∇ g_{x,j}(y) + ∑_i almUpdateLam_i ∇ h_{x,i}(y)`. -/
theorem exists_effective_multipliers_of_mem_clarkeSubdiff_alnAugLagrangian
    {X : Type*} {n p q : ℕ} (P : ParametricConstrainedProgram X n p q) {x : X}
    (hsmooth : P.HasSmoothFunctions x) {ρ : ℝ} (hρ : 0 ≤ ρ) {μ : Fin p → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) (lam : Fin q → ℝ) (y : EuclideanSpace ℝ (Fin n))
    {ξ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hξ : ξ ∈ VariationalAnalysis.clarkeSubdiff (P.alnAugLagrangian x ρ μ lam) y) :
    ∃ μEff : Fin p → ℝ,
      (∀ j, 0 ≤ μEff j) ∧
      (∀ j, P.ineqCon x y j < 0 → μEff j = 0) ∧
      (∀ j, P.ineqCon x y j = 0 → μEff j ≤ μ j) ∧
      (∀ j, 0 < P.ineqCon x y j → μEff j = P.alnUpdateMu x ρ μ y j) ∧
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ξ =
        ∇ (P.obj x) y +
          (∑ j, μEff j • ∇ (fun z ↦ P.ineqCon x z j) y) +
          (∑ i, P.almUpdateLam x ρ lam y i • ∇ (fun z ↦ P.eqCon x z i) y) := by
  let E := EuclideanSpace ℝ (Fin n)
  let toD := InnerProductSpace.toDual ℝ E
  let N_all : E → ℝ := fun z ↦ ∑ j, μ j * Real.relu (P.ineqCon x z j)
  let S_core : E → ℝ := fun z ↦
    P.obj x z + (∑ i, lam i * P.eqCon x z i) +
      (ρ / 2) * ((∑ j, almIneqPenalty (P.ineqCon x z j)) + (∑ i, almEqPenalty (P.eqCon x z i)))
  have hdecomp : P.alnAugLagrangian x ρ μ lam = S_core + N_all := by
    funext z; change P.alnAugLagrangian x ρ μ lam z = S_core z + N_all z
    simp only [ParametricConstrainedProgram.alnAugLagrangian_apply, S_core, N_all]; ring
  let S_grad : E := ∇ (P.obj x) y +
    (∑ j, (ρ * Real.relu (P.ineqCon x y j)) • ∇ (fun z ↦ P.ineqCon x z j) y) +
    (∑ i, P.almUpdateLam x ρ lam y i • ∇ (fun z ↦ P.eqCon x z i) y)
  have hs_S : HasStrictFDerivAt S_core (toD S_grad) y := by
    rcases eq_or_lt_of_le hρ with rfl | hρ_pos
    · have hS0 : S_core = P.stdLagrangian x 0 lam := by
        funext z; simp [S_core, ParametricConstrainedProgram.stdLagrangian_apply]
      have hcd : ContDiff ℝ 1 (P.stdLagrangian x 0 lam) :=
        (hsmooth.1.add (ContDiff.sum fun j _ ↦ contDiff_const.mul (hsmooth.2.1 j))).add
          (ContDiff.sum fun i _ ↦ contDiff_const.mul (hsmooth.2.2 i))
      have hg_eq : ∇ (P.stdLagrangian x 0 lam) y = S_grad := by
        rw [P.gradient_stdLagrangian x 0 lam (hsmooth.1.differentiable one_ne_zero y)
          (fun j ↦ (hsmooth.2.1 j).differentiable one_ne_zero y)
          (fun i ↦ (hsmooth.2.2 i).differentiable one_ne_zero y)]
        simp [S_grad, ParametricConstrainedProgram.almUpdateLam_apply]
      rw [hS0, ← hg_eq, ← (hcd.differentiable one_ne_zero y).hasGradientAt.hasFDerivAt.fderiv]
      exact hcd.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
    · have hS_cl : S_core = P.classicalAugLagrangian x ρ 0 lam := by
        funext z
        simp only [S_core, ParametricConstrainedProgram.classicalAugLagrangian_apply,
          almIneqPenalty_apply, almEqPenalty_apply, Pi.zero_apply, zero_add, zero_pow two_ne_zero,
          sub_zero, mul_add, Finset.mul_sum]
        have hmax : ∀ j : Fin p,
            1 / (2 * ρ) * max 0 (ρ * P.ineqCon x z j) ^ 2 =
              ρ / 2 * Real.relu (P.ineqCon x z j) ^ 2 := fun j ↦ by
          have hr : max 0 (ρ * P.ineqCon x z j) = ρ * Real.relu (P.ineqCon x z j) := by
            rw [← Real.relu_def, relu_mul_of_nonneg hρ_pos.le]
          rw [hr]; have hne := hρ_pos.ne'; field_simp [hne]
        simp only [hmax]; ring
      have hcd := P.contDiff_classicalAugLagrangian hρ_pos 0 lam hsmooth
      have hg_eq : ∇ (P.classicalAugLagrangian x ρ 0 lam) y = S_grad := by
        rw [P.gradient_classicalAugLagrangian hρ_pos 0 lam hsmooth y]
        dsimp only [S_grad, ParametricConstrainedProgram.almUpdateLam_apply]
        congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Pi.zero_apply, zero_add, ← Real.relu_def, relu_mul_of_nonneg hρ_pos.le]
      rw [hS_cl, ← hg_eq, ← (hcd.differentiable one_ne_zero y).hasGradientAt.hasFDerivAt.fderiv]
      exact hcd.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
  have hgj_lip : ∀ j : Fin p, VariationalAnalysis.IsLocallyLipschitzWithAt
      (‖fderiv ℝ (fun z ↦ P.ineqCon x z j) y‖ + 1)
      (fun z ↦ Real.relu (P.ineqCon x z j)) y := fun j ↦ by
    obtain ⟨hK, U, hU, hlip⟩ := isLocallyLipschitzWithAt_of_hasStrictFDerivAt
      ((hsmooth.2.1 j).contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero)
    exact ⟨hK, U, hU, fun z₁ hz₁ z₂ hz₂ ↦ (abs_relu_sub_relu_le _ _).trans (hlip z₁ hz₁ z₂ hz₂)⟩
  have hNj_lip : ∀ j : Fin p,
      VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ μ j * Real.relu (P.ineqCon x z j)) y :=
    fun j ↦ by
      obtain ⟨hK, U, hU, hlip⟩ := hgj_lip j
      refine ⟨μ j * (‖fderiv ℝ (fun z ↦ P.ineqCon x z j) y‖ + 1), mul_nonneg (hμ j) hK, U, hU,
        fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
      rw [← mul_sub, abs_mul, abs_of_nonneg (hμ j), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlip z₁ hz₁ z₂ hz₂) (hμ j)
  have hNj_bound : ∀ (v : E) (j : Fin p),
      VariationalAnalysis.clarkeDirDeriv (fun z ↦ μ j * Real.relu (P.ineqCon x z j)) y v ≤
        (((if 0 < P.ineqCon x y j then μ j * fderiv ℝ (fun z ↦ P.ineqCon x z j) y v else 0) +
          Real.relu (if P.ineqCon x y j = 0 then
            μ j * fderiv ℝ (fun z ↦ P.ineqCon x z j) y v else 0) : ℝ) : EReal) := by
    intro v j
    rcases lt_trichotomy (P.ineqCon x y j) 0 with hneg | hzero | hpos
    · have h1 : ¬ (0 < P.ineqCon x y j) := by linarith
      have h2 : P.ineqCon x y j ≠ 0 := by linarith
      simp only [h1, h2, ↓reduceIte, Real.relu_zero, add_zero]
      have hev : (fun z ↦ μ j * Real.relu (P.ineqCon x z j)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [((hsmooth.2.1 j).continuous.tendsto y).eventually (Iio_mem_nhds hneg)]
          with z hz; rw [Real.relu_of_nonpos hz.le, mul_zero]
      exact (hasStrictFDerivAt_congr_of_eventuallyEq (hasStrictFDerivAt_const (0 : ℝ) y)
        hev).clarkeDirDeriv_eq v |>.le
    · simp only [hzero, lt_irrefl, ↓reduceIte, zero_add]
      rcases eq_or_lt_of_le (hμ j) with hμ0 | hμ_pos
      · have hμj0 : μ j = 0 := hμ0.symm
        simp only [hμj0, zero_mul, Real.relu_zero]
        exact (VariationalAnalysis.clarkeDirDeriv_zero_left (E := E) y v).le
      · change VariationalAnalysis.clarkeDirDeriv
          (μ j • fun z ↦ Real.relu (P.ineqCon x z j)) y v ≤ _
        rw [VariationalAnalysis.clarkeDirDeriv_smul_left_of_pos hμ_pos y v,
          (hgj_lip j).clarkeDirDeriv_eq_iSup v, relu_mul_of_nonneg hμ_pos.le, EReal.coe_mul]
        refine mul_le_mul_of_nonneg_left (iSup₂_le fun η hη ↦ ?_) (EReal.coe_nonneg.mpr hμ_pos.le)
        rw [relu_comp_zero_clarkeSubdiff hzero (hsmooth.2.1 j).contDiffAt] at hη
        obtain ⟨α, hα, rfl⟩ := hη
        rw [EReal.coe_le_coe_iff, smul_apply, smul_eq_mul]
        rcases le_total (fderiv ℝ (fun z ↦ P.ineqCon x z j) y v) 0 with hle | hge
        · rw [Real.relu_of_nonpos hle]; exact mul_nonpos_of_nonneg_of_nonpos hα.1 hle
        · rw [Real.relu_of_nonneg hge]; exact mul_le_of_le_one_left hge hα.2
    · have h2 : P.ineqCon x y j ≠ 0 := by linarith
      simp only [hpos, h2, ↓reduceIte, Real.relu_zero, add_zero]
      have hcd : ContDiff ℝ 1 (fun z ↦ μ j * P.ineqCon x z j) :=
        contDiff_const.mul (hsmooth.2.1 j)
      have hfd := (((hsmooth.2.1 j).differentiable one_ne_zero y).hasFDerivAt.const_mul (μ j))
      have hs : HasStrictFDerivAt (fun z ↦ μ j * P.ineqCon x z j)
          (μ j • fderiv ℝ (fun z ↦ P.ineqCon x z j) y) y := by
        rw [← hfd.fderiv]; exact hcd.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
      have hev : (fun z ↦ μ j * Real.relu (P.ineqCon x z j)) =ᶠ[𝓝 y]
          fun z ↦ μ j * P.ineqCon x z j := by
        filter_upwards [((hsmooth.2.1 j).continuous.tendsto y).eventually (Ioi_mem_nhds hpos)]
          with z hz; rw [Real.relu_of_nonneg hz.le]
      exact (hasStrictFDerivAt_congr_of_eventuallyEq hs hev).clarkeDirDeriv_eq v |>.le
  let μBase : Fin p → ℝ := fun j ↦ if 0 < P.ineqCon x y j then P.alnUpdateMu x ρ μ y j else 0
  let Base' : E →L[ℝ] ℝ := toD (∇ (P.obj x) y +
    (∑ j, μBase j • ∇ (fun z ↦ P.ineqCon x z j) y) +
    (∑ i, P.almUpdateLam x ρ lam y i • ∇ (fun z ↦ P.eqCon x z i) y))
  let T : E →ₗ[ℝ] (Fin p → ℝ) := LinearMap.pi fun j ↦
    if P.ineqCon x y j = 0 then μ j • (fderiv ℝ (fun z ↦ P.ineqCon x z j) y).toLinearMap else 0
  have hdiff_le : ∀ v : E, (ξ - Base') v ≤ ∑ j, Real.relu (T v j) := fun v ↦ by
    have h1 : (ξ v : EReal) ≤ VariationalAnalysis.clarkeDirDeriv (S_core + N_all) y v := by
      rw [← hdecomp]; exact VariationalAnalysis.mem_clarkeSubdiff_iff.mp hξ v
    have h2a := VariationalAnalysis.clarkeDirDeriv_add_le (f := S_core) (g := N_all)
      (.inl (isLocallyLipschitzWithAt_of_hasStrictFDerivAt hs_S).isLocallyLipschitzAt) v
    have h2b : VariationalAnalysis.clarkeDirDeriv S_core y v +
        VariationalAnalysis.clarkeDirDeriv N_all y v ≤
        ((toD S_grad) v : EReal) + ((∑ j : Fin p,
          ((if 0 < P.ineqCon x y j then μ j * fderiv ℝ (fun z ↦ P.ineqCon x z j) y v else 0) +
          Real.relu (if P.ineqCon x y j = 0 then
            μ j * fderiv ℝ (fun z ↦ P.ineqCon x z j) y v else 0)) : ℝ) : EReal) := by
      rw [hs_S.clarkeDirDeriv_eq v]
      exact add_le_add le_rfl (clarkeDirDeriv_finset_sum_le Finset.univ
        (fun j _ ↦ hNj_lip j) v (fun j _ ↦ hNj_bound v j))
    have hreal := EReal.coe_le_coe_iff.mp (((h1.trans h2a).trans h2b).trans_eq
      (EReal.coe_add _ _).symm)
    rw [Finset.sum_add_distrib] at hreal
    have hgj_fd : ∀ j : Fin p,
        fderiv ℝ (fun z ↦ P.ineqCon x z j) y v = toD (∇ (fun z ↦ P.ineqCon x z j) y) v :=
      fun j ↦ by
        rw [((hsmooth.2.1 j).differentiable one_ne_zero y).hasGradientAt.hasFDerivAt.fderiv]
    have hBase_eq : (toD S_grad) v +
        ∑ j, (if 0 < P.ineqCon x y j then μ j * fderiv ℝ (fun z ↦ P.ineqCon x z j) y v else 0) =
        Base' v := by
      dsimp only [S_grad, Base', μBase]
      simp only [map_add, map_sum, map_smul, add_apply, sum_apply, smul_apply, smul_eq_mul, hgj_fd]
      have hsum : (∑ j, ρ * Real.relu (P.ineqCon x y j) * toD (∇ (fun z ↦ P.ineqCon x z j) y) v) +
          (∑ j, if 0 < P.ineqCon x y j then μ j * toD (∇ (fun z ↦ P.ineqCon x z j) y) v else 0) =
          ∑ j, (if 0 < P.ineqCon x y j then P.alnUpdateMu x ρ μ y j else 0) *
            toD (∇ (fun z ↦ P.ineqCon x z j) y) v := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hpos : 0 < P.ineqCon x y j
        · simp only [hpos, ↓reduceIte, ParametricConstrainedProgram.alnUpdateMu_apply,
            max_eq_left (add_nonneg (hμ j) (mul_nonneg hρ (Real.relu_nonneg _))), add_comm, add_mul]
        · simp [hpos, Real.relu_of_nonpos (not_lt.mp hpos)]
      linear_combination hsum
    have hpT : ∑ j, Real.relu (if P.ineqCon x y j = 0 then
        μ j * fderiv ℝ (fun z ↦ P.ineqCon x z j) y v else 0) = ∑ j, Real.relu (T v j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [T]; by_cases hj : P.ineqCon x y j = 0 <;> simp [hj]
    change ξ v - Base' v ≤ _; linarith
  obtain ⟨α, hα, hg_eval⟩ := exists_Icc_weights_of_le_sum_relu (ξ - Base') T hdiff_le
  let μEff : Fin p → ℝ := fun j ↦
    if P.ineqCon x y j < 0 then 0
    else if P.ineqCon x y j = 0 then α j * μ j
    else P.alnUpdateMu x ρ μ y j
  refine ⟨μEff, fun j ↦ ?_, fun j hj ↦ by simp [μEff, hj], fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · dsimp only [μEff]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (hα j).1 (hμ j)
    · exact P.alnUpdateMu_nonneg x ρ μ y j
  · dsimp only [μEff]
    simp only [hj, lt_irrefl, ↓reduceIte]
    exact mul_le_of_le_one_left (hμ j) (hα j).2
  · dsimp only [μEff]; have h1 : ¬ (P.ineqCon x y j < 0) := by linarith
    have h2 : P.ineqCon x y j ≠ 0 := by linarith
    simp [h1, h2]
  · apply toD.injective; rw [LinearIsometryEquiv.apply_symm_apply]; ext v
    have hξ_eq : ξ v = Base' v + (ξ - Base') v := by simp
    rw [hξ_eq, hg_eval v]
    dsimp only [Base', μBase]
    simp only [map_add, map_sum, map_smul, add_apply, sum_apply, smul_apply, smul_eq_mul]
    have hcomb : (∑ j, (if 0 < P.ineqCon x y j then P.alnUpdateMu x ρ μ y j else 0) *
          toD (∇ (fun z ↦ P.ineqCon x z j) y) v) +
        (∑ j, α j * T v j) =
        ∑ j, μEff j * toD (∇ (fun z ↦ P.ineqCon x z j) y) v := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfd := ((hsmooth.2.1 j).differentiable one_ne_zero y).hasGradientAt.hasFDerivAt.fderiv
      dsimp only [T, μEff]
      rcases lt_trichotomy (P.ineqCon x y j) 0 with hlt | heq | hgt
      · have h1 : ¬ (0 < P.ineqCon x y j) := by linarith
        have h2 : P.ineqCon x y j ≠ 0 := by linarith
        simp [hlt, h1, h2]
      · simp only [heq, lt_irrefl, ↓reduceIte, zero_mul, zero_add, LinearMap.pi_apply,
          LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul, hfd]
        ring
      · have h1 : ¬ (P.ineqCon x y j < 0) := by linarith
        have h2 : P.ineqCon x y j ≠ 0 := by linarith
        simp [hgt, h1, h2]
    linear_combination hcomb

/-- **Subsequential KKT Convergence for Nonsmooth ALN Augmented Lagrangian**: under
`HasCompactFeasible`, `HasSmoothFunctions`, and `HasMFCQOnFeasible`, suppose `yNext k ∈ P.domain`,
`0 < ρMin ≤ ρ k`, `0 ≤ μ k j`, `lam (k + 1) = P.almUpdateLam x (ρ k) (lam k) (yNext k)`,
feasibility enforcement holds, and Clarke subgradients
`ξ k ∈ VariationalAnalysis.clarkeSubdiff (P.alnAugLagrangian x (ρ k) (μ k) (lam k)) (yNext k)`
tend to `0`. Then there exist `(yBar, μBar, lamBar)`, effective multipliers `μEff`, and a strictly
increasing `φ` with `yNext (φ m) → yBar`, `μEff (φ m) → μBar`, `lam (φ m + 1) → lamBar`, and
`P.IsKKTPoint x yBar μBar lamBar`. -/
theorem exists_convergent_subseq_isKKTPoint_aln {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X}
    (hcomp : P.HasCompactFeasible x) (hsmooth : P.HasSmoothFunctions x)
    (hmfcq : P.HasMFCQOnFeasible x)
    {yNext : ℕ → EuclideanSpace ℝ (Fin n)} (hy_dom : ∀ k, yNext k ∈ P.domain)
    {ρ : ℕ → ℝ} {ρMin : ℝ} (hρMin : 0 < ρMin) (hρ_ge : ∀ k, ρMin ≤ ρ k)
    {μ : ℕ → Fin p → ℝ} (hμ_nn : ∀ k j, 0 ≤ μ k j)
    {lam : ℕ → Fin q → ℝ} {ε : ℕ → ℝ}
    (hlam_step : ∀ k, lam (k + 1) = P.almUpdateLam x (ρ k) (lam k) (yNext k))
    (henforce :
      (Tendsto ρ atTop atTop ∧
        (∀ k z, z ∈ P.domain →
          P.alnAugLagrangian x (ρ k) (μ k) (lam k) (yNext k) ≤
            P.alnAugLagrangian x (ρ k) (μ k) (lam k) z + ε k) ∧
        (∃ B : ℝ, ∀ k, ε k ≤ B ∧ ‖lam k‖ ≤ B)) ∨
      Tendsto (fun k ↦ P.maxConstrViolation x (ρ k) (μ k) (yNext k)) atTop (𝓝 0))
    (hclarke_zero : ∃ ξ : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
      (∀ k, ξ k ∈ VariationalAnalysis.clarkeSubdiff
        (P.alnAugLagrangian x (ρ k) (μ k) (lam k)) (yNext k)) ∧
      Tendsto ξ atTop (𝓝 0)) :
    ∃ (yBar : EuclideanSpace ℝ (Fin n)) (μBar : Fin p → ℝ) (lamBar : Fin q → ℝ)
      (μEff : ℕ → Fin p → ℝ) (φ : ℕ → ℕ),
      (∀ k j, 0 ≤ μEff k j) ∧ (∀ k j, P.ineqCon x (yNext k) j < 0 → μEff k j = 0) ∧
      (∀ k j, P.ineqCon x (yNext k) j = 0 → μEff k j ≤ μ k j) ∧
      (∀ k j, 0 < P.ineqCon x (yNext k) j →
        μEff k j = P.alnUpdateMu x (ρ k) (μ k) (yNext k) j) ∧
      StrictMono φ ∧ Tendsto (fun m ↦ yNext (φ m)) atTop (𝓝 yBar) ∧
      Tendsto (fun m ↦ μEff (φ m)) atTop (𝓝 μBar) ∧
      Tendsto (fun m ↦ lam (φ m + 1)) atTop (𝓝 lamBar) ∧ P.IsKKTPoint x yBar μBar lamBar := by
  obtain ⟨ξ, hξ_mem, hξ_zero⟩ := hclarke_zero
  have hρ_pos : ∀ k, 0 < ρ k := fun k ↦ hρMin.trans_le (hρ_ge k)
  have hex_eff := fun k ↦ exists_effective_multipliers_of_mem_clarkeSubdiff_alnAugLagrangian P
    hsmooth (hρ_pos k).le (hμ_nn k) (lam k) (yNext k) (hξ_mem k)
  let μEff : ℕ → Fin p → ℝ := fun k ↦ Classical.choose (hex_eff k)
  have hμEff_spec := fun k ↦ Classical.choose_spec (hex_eff k)
  have hstat_zero : Tendsto (fun k ↦
      ∇ (P.obj x) (yNext k) + (∑ j, μEff k j • ∇ (fun z ↦ P.ineqCon x z j) (yNext k)) +
        (∑ i, lam (k + 1) i • ∇ (fun z ↦ P.eqCon x z i) (yNext k))) atTop (𝓝 0) := by
    let symmD := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    have h0 : Tendsto (fun k ↦ symmD (ξ k)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (symmD.continuous.tendsto 0).comp hξ_zero
    exact h0.congr fun k ↦ by rw [(hμEff_spec k).2.2.2.2, hlam_step k]
  obtain ⟨-, yBar, -, φ₁, hφ₁, hy₁⟩ := inexact_alm_step1_primal_compact_subseq P hcomp hy_dom
  have hyBar_feas : yBar ∈ P.feasibleSet x :=
    isFeasible_limit_of_aln_subseq P hcomp hsmooth (fun m ↦ hy_dom (φ₁ m)) hy₁
      (μPre := fun m ↦ μ (φ₁ m)) (lamPre := fun m ↦ lam (φ₁ m)) (ε := fun m ↦ ε (φ₁ m))
      (fun m ↦ hρ_pos (φ₁ m)) <| by
      rcases henforce with ⟨hρ_top, hmin, ⟨B, hB⟩⟩ | hviol
      · exact Or.inl ⟨hρ_top.comp hφ₁.tendsto_atTop, fun m z hz ↦ hmin (φ₁ m) z hz,
          fun m j ↦ hμ_nn (φ₁ m) j, ⟨B, fun m ↦ hB (φ₁ m)⟩⟩
      · exact Or.inr (hviol.comp hφ₁.tendsto_atTop)
  have hinact₁ : ∀ j, P.ineqCon x yBar j < 0 → ∀ᶠ m in atTop, μEff (φ₁ m) j = 0 := fun j hj ↦ by
    filter_upwards [(((hsmooth.2.1 j).continuous.tendsto yBar).comp hy₁).eventually
      (Iio_mem_nhds hj)] with m hm
    exact (hμEff_spec (φ₁ m)).2.1 j hm
  obtain ⟨M, -, hM_bdd⟩ := inexact_alm_dual_bounded_along_subseq P hyBar_feas hsmooth hmfcq hy₁
    (fun m j ↦ (hμEff_spec (φ₁ m)).1 j) hinact₁ (hstat_zero.comp hφ₁.tendsto_atTop)
  have hdual_mem : ∀ m, (μEff (φ₁ m), lam (φ₁ m + 1)) ∈
      Metric.closedBall (0 : (Fin p → ℝ) × (Fin q → ℝ)) M := fun m ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (hM_bdd m).1 (hM_bdd m).2
  obtain ⟨⟨μBar, lamBar⟩, -, φ₂, hφ₂, hdual_lim⟩ :=
    (isCompact_closedBall (0 : (Fin p → ℝ) × (Fin q → ℝ)) M).tendsto_subseq hdual_mem
  let φ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hy_sub : Tendsto (fun m ↦ yNext (φ m)) atTop (𝓝 yBar) := hy₁.comp hφ₂.tendsto_atTop
  have hμ_sub : Tendsto (fun m ↦ μEff (φ m)) atTop (𝓝 μBar) :=
    (continuous_fst.tendsto (μBar, lamBar)).comp hdual_lim
  have hlam_sub : Tendsto (fun m ↦ lam (φ m + 1)) atTop (𝓝 lamBar) :=
    (continuous_snd.tendsto (μBar, lamBar)).comp hdual_lim
  refine ⟨yBar, μBar, lamBar, μEff, φ,
    fun k j ↦ (hμEff_spec k).1 j, fun k j ↦ (hμEff_spec k).2.1 j,
    fun k j ↦ (hμEff_spec k).2.2.1 j, fun k j ↦ (hμEff_spec k).2.2.2.1 j,
    hφ, hy_sub, hμ_sub, hlam_sub, hyBar_feas,
    fun j ↦ ge_of_tendsto ((continuous_apply j).tendsto μBar |>.comp hμ_sub)
      (Eventually.of_forall fun m ↦ (hμEff_spec (φ m)).1 j), fun j ↦ ?_, ?_⟩
  · rcases lt_or_eq_of_le (hyBar_feas.2.1 j) with hneg | hact
    · have hμ0 : μBar j = 0 := tendsto_nhds_unique
        ((continuous_apply j).tendsto μBar |>.comp hμ_sub)
        (tendsto_const_nhds.congr' ((hφ₂.tendsto_atTop.eventually (hinact₁ j hneg)).mono
          fun _ hm ↦ hm.symm))
      rw [hμ0, zero_mul]
    · rw [hact, mul_zero]
  · have hgrad_f : Continuous (fun z ↦ ∇ (P.obj x) z) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        (hsmooth.1.continuous_fderiv one_ne_zero)
    have hgrad_g : ∀ j, Continuous (fun z ↦ ∇ (fun w ↦ P.ineqCon x w j) z) := fun j ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        ((hsmooth.2.1 j).continuous_fderiv one_ne_zero)
    have hgrad_h : ∀ i, Continuous (fun z ↦ ∇ (fun w ↦ P.eqCon x w i) z) := fun i ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        ((hsmooth.2.2 i).continuous_fderiv one_ne_zero)
    exact tendsto_nhds_unique
      ((((hgrad_f.tendsto yBar).comp hy_sub).add
        (tendsto_finsetSum _ fun j _ ↦
          ((continuous_apply j).tendsto μBar |>.comp hμ_sub).smul
            ((hgrad_g j).tendsto yBar |>.comp hy_sub))).add
        (tendsto_finsetSum _ fun i _ ↦
          ((continuous_apply i).tendsto lamBar |>.comp hlam_sub).smul
            ((hgrad_h i).tendsto yBar |>.comp hy_sub)))
      (hstat_zero.comp hφ.tendsto_atTop)

end AlnClarkeStationarity

/-! ### 3. Primary End-to-End ICNN-ALM Convergence Theorems -/

section MainIcnnAlmConvergence

/-- **Primary End-to-End ICNN-ALM Convergence Theorem (Classical Smooth Augmented Lagrangian)**:
under `HasCompactFeasible`, `HasSmoothFunctions`, and `HasMFCQOnFeasible`, with `0 < ρMin ≤ ρ k`,
`0 < ε k`, `ε → 0`, `0 < M k`, and `Real.sqrt (2 * M k * ε k) → 0`:
1. **(Inner ICNN Proxy Capability)** At every outer step `k`, there exists a nonnegative-weight ReLU
   `Ficnn` attaining its minimum on `P.domain` whose minimizers satisfy `L_{ρ_k}(y_k) ≤
   sInf (L_{ρ_k} '' P.domain) + ε k` (and achieving simultaneous `ε k / 2` uniform approximation
   when `L_{ρ_k}` is convex on `P.domain`).
2. **(Outer Convergence to KKT Points)** For any sequence of nonnegative-weight ReLU `Ficnn` inner
   proxies `net k` and interior minimizers `yNext k ∈ P.domain` satisfying either the inner
   `ε k`-accuracy guarantee or uniform `ε k / 2` error, with `M k`-Lipschitz augmented Lagrangian
   gradients on `P.domain`, closed-ball interiority, classical multiplier updates, and feasibility
   enforcement, each inner proxy is convex, `(yNext k, μ (k + 1), lam (k + 1))` admits a convergent
   subsequence converging to a KKT point, and every joint limit point is a KKT point of `P`. -/
theorem icnn_alm_converges_to_kkt_classical {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X}
    (hcomp : P.HasCompactFeasible x) (hsmooth : P.HasSmoothFunctions x)
    (hmfcq : P.HasMFCQOnFeasible x)
    {ρ ε M : ℕ → ℝ} {ρMin : ℝ} (hρMin : 0 < ρMin) (hρ_ge : ∀ k, ρMin ≤ ρ k)
    (hε_pos : ∀ k, 0 < ε k) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hM_pos : ∀ k, 0 < M k)
    (hgrad_rate : Tendsto (fun k ↦ Real.sqrt (2 * M k * ε k)) atTop (𝓝 0)) :
    (∀ (k : ℕ) (μ_k : Fin p → ℝ) (lam_k : Fin q → ℝ),
      (∃ (d : ℕ) (width : Fin (d + 1) → ℕ) (net : Ficnn (k := d) n 1 width),
        net.IsNonnegWeights ∧
        (∃ y_k ∈ P.domain, IsMinOn (evalFicnnEuclidean net) P.domain y_k) ∧
        ∀ y_k ∈ P.domain, IsMinOn (evalFicnnEuclidean net) P.domain y_k →
          P.classicalAugLagrangian x (ρ k) μ_k lam_k y_k ≤
            sInf (P.classicalAugLagrangian x (ρ k) μ_k lam_k '' P.domain) + ε k) ∧
      (ConvexOn ℝ P.domain (P.classicalAugLagrangian x (ρ k) μ_k lam_k) →
        ∃ (d : ℕ) (net : Ficnn (k := d) n 1 (fun _ ↦ 1)),
          net.IsNonnegWeights ∧
          (∀ y ∈ P.domain,
            |P.classicalAugLagrangian x (ρ k) μ_k lam_k y - evalFicnnEuclidean net y| ≤
              ε k / 2) ∧
          (∃ y_k ∈ P.domain, IsMinOn (evalFicnnEuclidean net) P.domain y_k) ∧
          ∀ y_k ∈ P.domain, IsMinOn (evalFicnnEuclidean net) P.domain y_k →
            P.classicalAugLagrangian x (ρ k) μ_k lam_k y_k ≤
              sInf (P.classicalAugLagrangian x (ρ k) μ_k lam_k '' P.domain) + ε k)) ∧
    ∀ {d : ℕ → ℕ} {width : (k : ℕ) → Fin (d k + 1) → ℕ}
      (net : (k : ℕ) → Ficnn (k := d k) n 1 (width k))
      {yNext : ℕ → EuclideanSpace ℝ (Fin n)} {μ : ℕ → Fin p → ℝ} {lam : ℕ → Fin q → ℝ},
      (∀ k, (net k).IsNonnegWeights) → (∀ k, yNext k ∈ P.domain) →
      (∀ k, IsMinOn (evalFicnnEuclidean (net k)) P.domain (yNext k)) →
      (∀ k,
        (∀ y ∈ P.domain, IsMinOn (evalFicnnEuclidean (net k)) P.domain y →
          P.classicalAugLagrangian x (ρ k) (μ k) (lam k) y ≤
            sInf (P.classicalAugLagrangian x (ρ k) (μ k) (lam k) '' P.domain) + ε k) ∨
        (∀ z ∈ P.domain,
          |P.classicalAugLagrangian x (ρ k) (μ k) (lam k) z - evalFicnnEuclidean (net k) z| ≤
            ε k / 2)) →
      (∀ k, LipschitzOnWith (M k).toNNReal
        (fun z ↦ ∇ (P.classicalAugLagrangian x (ρ k) (μ k) (lam k)) z) P.domain) →
      (∀ k, Metric.closedBall (yNext k) (Real.sqrt (2 * ε k / M k)) ⊆ P.domain) →
      (∀ k, μ (k + 1) = P.classicalUpdateMu x (ρ k) (μ k) (yNext k)) →
      (∀ k, lam (k + 1) = P.almUpdateLam x (ρ k) (lam k) (yNext k)) →
      ((Tendsto ρ atTop atTop ∧ ∃ B : ℝ, ∀ k, ‖μ k‖ ≤ B ∧ ‖lam k‖ ≤ B) ∨
        (Tendsto (fun k ↦ P.maxConstrViolation x (ρ k) (μ k) (yNext k)) atTop (𝓝 0) ∧
          ∀ k j, 0 ≤ μ k j)) →
      (∀ k, ConvexOn ℝ Set.univ (evalFicnnEuclidean (net k))) ∧
      (∃ (yBar : EuclideanSpace ℝ (Fin n)) (μBar : Fin p → ℝ) (lamBar : Fin q → ℝ) (φ : ℕ → ℕ),
        StrictMono φ ∧ Tendsto (fun m ↦ yNext (φ m)) atTop (𝓝 yBar) ∧
        Tendsto (fun m ↦ μ (φ m + 1)) atTop (𝓝 μBar) ∧
        Tendsto (fun m ↦ lam (φ m + 1)) atTop (𝓝 lamBar) ∧ P.IsKKTPoint x yBar μBar lamBar) ∧
      (∀ (yBar : EuclideanSpace ℝ (Fin n)) (μBar : Fin p → ℝ) (lamBar : Fin q → ℝ) (φ : ℕ → ℕ),
        StrictMono φ → Tendsto (fun m ↦ yNext (φ m)) atTop (𝓝 yBar) →
        Tendsto (fun m ↦ μ (φ m + 1)) atTop (𝓝 μBar) →
        Tendsto (fun m ↦ lam (φ m + 1)) atTop (𝓝 lamBar) → P.IsKKTPoint x yBar μBar lamBar) := by
  have hρ_pos : ∀ k, 0 < ρ k := fun k ↦ hρMin.trans_le (hρ_ge k)
  refine ⟨fun k μ_k lam_k ↦ ⟨exists_ficnn_inner_approx_classical P hcomp hsmooth (hρ_pos k) μ_k
      lam_k (hε_pos k),
    fun hconv ↦ exists_ficnn_uniform_and_inner_approx_classical P hcomp hsmooth (hρ_pos k) hconv
      (hε_pos k)⟩, ?_⟩
  intro d width net yNext μ lam hW hy_dom hnet_min hproxy hlip hball hμ_step hlam_step henf
  have hint : ∀ k, P.domain ∈ 𝓝 (yNext k) := fun k ↦
    Filter.mem_of_superset
      (Metric.closedBall_mem_nhds (yNext k)
        (Real.sqrt_pos.mpr (div_pos (by linarith [hε_pos k]) (hM_pos k))))
      (hball k)
  have hval_min : ∀ k z, z ∈ P.domain →
      P.classicalAugLagrangian x (ρ k) (μ k) (lam k) (yNext k) ≤
        P.classicalAugLagrangian x (ρ k) (μ k) (lam k) z + ε k := fun k z hz ↦ by
    rcases hproxy k with hacc | hunif
    · have hle_inf := hacc (yNext k) (hy_dom k) (hnet_min k)
      have hbdd := (hcomp.1.image_of_continuousOn
        (P.contDiff_classicalAugLagrangian (hρ_pos k) (μ k) (lam k)
          hsmooth).continuous.continuousOn).bddBelow
      linarith [csInf_le hbdd ⟨z, hz, rfl⟩]
    · linarith [sub_le_two_mul_of_uniform_approx (hy_dom k) hz hunif (hnet_min k)]
  have hgrad_zero : Tendsto
      (fun k ↦ ∇ (P.classicalAugLagrangian x (ρ k) (μ k) (lam k)) (yNext k)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ norm_grad_le_sqrt_two_mul_lip_eps (hM_pos k) (hε_pos k).le
      ((P.contDiff_classicalAugLagrangian (hρ_pos k) (μ k) (lam k) hsmooth).differentiable
        one_ne_zero) (hlip k) (hint k) (hval_min k) (hball k)) hgrad_rate
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hε_zero.eventually (Iio_mem_nhds zero_lt_one))
  let Bε : ℝ := max 1 ((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one ε)
  have hε_bdd : ∀ k, ε k ≤ Bε := fun k ↦ by
    by_cases hk : k < K
    · exact (Finset.le_sup' ε (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    · exact (hK k (Nat.le_of_not_lt hk)).le.trans (le_max_left _ _)
  refine ⟨fun k ↦ convexOn_evalFicnnEuclidean (net k) (hW k),
    exists_convergent_subseq_isKKTPoint_classical P hcomp hsmooth hmfcq hy_dom hρMin hρ_ge
      hμ_step hlam_step (ε := ε) ?_ hgrad_zero⟩
  rcases henf with ⟨hρ_top, ⟨B, hB⟩⟩ | hviol
  · exact Or.inl ⟨hρ_top, hval_min, ⟨max Bε B, fun k ↦ ⟨(hε_bdd k).trans (le_max_left _ _),
      ((hB k).1).trans (le_max_right _ _), ((hB k).2).trans (le_max_right _ _)⟩⟩⟩
  · exact Or.inr hviol

/-- **End-to-End ICNN-ALN Convergence Theorem for Exact Interior Proxy Minimizers**: under
`HasCompactFeasible`, `HasSmoothFunctions`, and `HasMFCQOnFeasible`, with `0 < ρMin ≤ ρ k` and
`0 ≤ μ k j`, at every outer step `exists_ficnn_exact_min_aln` provides a nonnegative-weight ReLU
`Ficnn` whose minimizers exactly minimize `P.alnAugLagrangian x (ρ k) (μ k) (lam k)` on `P.domain`,
and any sequence of interior minimizers `yNext k` (`P.domain ∈ 𝓝 (yNext k)`) with equality update
`lam (k + 1) = P.almUpdateLam ...` and feasibility enforcement satisfies `0 ∈ clarkeSubdiff` and
admits a convergent subsequence converging to a KKT point of `P`. -/
theorem icnn_aln_exact_inner_converges_to_kkt {X : Type*} {n p q : ℕ}
    (P : ParametricConstrainedProgram X n p q) {x : X}
    (hcomp : P.HasCompactFeasible x) (hsmooth : P.HasSmoothFunctions x)
    (hmfcq : P.HasMFCQOnFeasible x)
    {ρ : ℕ → ℝ} {ρMin : ℝ} (hρMin : 0 < ρMin) (hρ_ge : ∀ k, ρMin ≤ ρ k)
    {μ : ℕ → Fin p → ℝ} (hμ_nn : ∀ k j, 0 ≤ μ k j) (lam : ℕ → Fin q → ℝ) :
    (∀ k : ℕ, ∃ (d : ℕ) (width : Fin (d + 1) → ℕ) (net : Ficnn (k := d) n 1 width),
      net.IsNonnegWeights ∧
      (∃ y_k ∈ P.domain, IsMinOn (evalFicnnEuclidean net) P.domain y_k) ∧
      ∀ y_k ∈ P.domain, IsMinOn (evalFicnnEuclidean net) P.domain y_k →
        IsMinOn (P.alnAugLagrangian x (ρ k) (μ k) (lam k)) P.domain y_k ∧
        P.alnAugLagrangian x (ρ k) (μ k) (lam k) y_k =
          sInf (P.alnAugLagrangian x (ρ k) (μ k) (lam k) '' P.domain)) ∧
    ∀ {d : ℕ → ℕ} {width : (k : ℕ) → Fin (d k + 1) → ℕ}
      (net : (k : ℕ) → Ficnn (k := d k) n 1 (width k))
      {yNext : ℕ → EuclideanSpace ℝ (Fin n)},
      (∀ k, (net k).IsNonnegWeights) → (∀ k, yNext k ∈ P.domain) →
      (∀ k, IsMinOn (evalFicnnEuclidean (net k)) P.domain (yNext k)) →
      (∀ k y_k, y_k ∈ P.domain → IsMinOn (evalFicnnEuclidean (net k)) P.domain y_k →
        IsMinOn (P.alnAugLagrangian x (ρ k) (μ k) (lam k)) P.domain y_k) →
      (∀ k, P.domain ∈ 𝓝 (yNext k)) →
      (∀ k, lam (k + 1) = P.almUpdateLam x (ρ k) (lam k) (yNext k)) →
      ((Tendsto ρ atTop atTop ∧ ∃ B : ℝ, ∀ k, ‖lam k‖ ≤ B) ∨
        Tendsto (fun k ↦ P.maxConstrViolation x (ρ k) (μ k) (yNext k)) atTop (𝓝 0)) →
      (∀ k, ConvexOn ℝ Set.univ (evalFicnnEuclidean (net k))) ∧
      (∀ k, (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∈
        VariationalAnalysis.clarkeSubdiff
          (P.alnAugLagrangian x (ρ k) (μ k) (lam k)) (yNext k)) ∧
      ∃ (yBar : EuclideanSpace ℝ (Fin n)) (μBar : Fin p → ℝ) (lamBar : Fin q → ℝ)
        (μEff : ℕ → Fin p → ℝ) (φ : ℕ → ℕ),
        StrictMono φ ∧ Tendsto (fun m ↦ yNext (φ m)) atTop (𝓝 yBar) ∧
        Tendsto (fun m ↦ μEff (φ m)) atTop (𝓝 μBar) ∧
        Tendsto (fun m ↦ lam (φ m + 1)) atTop (𝓝 lamBar) ∧ P.IsKKTPoint x yBar μBar lamBar := by
  refine ⟨fun k ↦ exists_ficnn_exact_min_aln P hcomp hsmooth (ρ k) (μ k) (lam k), ?_⟩
  intro d width net yNext hW hy_dom hnet_min hexact hint hlam_step henf
  have hmin_aln : ∀ k, IsMinOn (P.alnAugLagrangian x (ρ k) (μ k) (lam k)) P.domain (yNext k) :=
    fun k ↦ hexact k (yNext k) (hy_dom k) (hnet_min k)
  have hclarke0 : ∀ k, (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∈
      VariationalAnalysis.clarkeSubdiff (P.alnAugLagrangian x (ρ k) (μ k) (lam k)) (yNext k) :=
    fun k ↦ VariationalAnalysis.zero_mem_clarkeSubdiff_of_isLocalMin
      (Filter.mem_of_superset (hint k) fun z hz ↦ hmin_aln k hz)
  obtain ⟨yBar, μBar, lamBar, μEff, φ, -, -, -, -, hφ, hy_s, hμ_s, hlam_s, hkkt⟩ :=
    exists_convergent_subseq_isKKTPoint_aln P hcomp hsmooth hmfcq hy_dom hρMin hρ_ge hμ_nn
      hlam_step (ε := fun _ ↦ 0)
      (by rcases henf with ⟨hρ_top, ⟨B, hB⟩⟩ | hviol
          · exact Or.inl ⟨hρ_top, fun k z hz ↦ by simpa using hmin_aln k hz,
              ⟨max 0 B, fun k ↦ ⟨le_max_left 0 B, (hB k).trans (le_max_right 0 B)⟩⟩⟩
          · exact Or.inr hviol)
      ⟨fun _ ↦ 0, hclarke0, tendsto_const_nhds⟩
  exact ⟨fun k ↦ convexOn_evalFicnnEuclidean (net k) (hW k), hclarke0,
    yBar, μBar, lamBar, μEff, φ, hφ, hy_s, hμ_s, hlam_s, hkkt⟩

end MainIcnnAlmConvergence

/-! ### 4. Compiling Sharpness Counterexamples and Concrete 2D Joint Non-Vacuity -/

section CounterexamplesAndNonVacuity

private lemma isCompact_box1D (a b : ℝ) :
    IsCompact {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc a b} := by
  have heq : {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc a b} =
      (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' Set.Icc a b := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun hy ↦ ⟨y 0, hy, by ext i; rw [Fin.eq_zero i]⟩, by rintro ⟨t, ht, rfl⟩; exact ht⟩
  rw [heq]
  exact isCompact_Icc.image
    ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id))

private lemma gradient_coord0_1d (z : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) z = EuclideanSpace.single 0 1 := by
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 1)) z := by
    refine ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := z)).congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

/-- Concrete 1D smooth double-well program on `[-2, 2]` with
`obj _ y = (1 / 4) * (y 0)^4 - (3 / 4) * (y 0)^2` and `eqCon _ y _ = y 0`. -/
noncomputable def constantPenalty1DProgram : ParametricConstrainedProgram Unit 1 0 1 where
  domain := {y | y 0 ∈ Set.Icc (-2 : ℝ) 2}
  obj := fun _ y ↦ (1 / 4 : ℝ) * (y 0) ^ 4 - (3 / 4 : ℝ) * (y 0) ^ 2
  ineqCon := fun _ _ ↦ Fin.elim0
  eqCon := fun _ y _ ↦ y 0
theorem constantPenalty1DProgram_def :
    constantPenalty1DProgram =
      ⟨{y | y 0 ∈ Set.Icc (-2 : ℝ) 2},
        fun _ y ↦ (1 / 4 : ℝ) * (y 0) ^ 4 - (3 / 4 : ℝ) * (y 0) ^ 2,
        fun _ _ ↦ Fin.elim0, fun _ y _ ↦ y 0⟩ := by rfl
@[simp, grind =] theorem constantPenalty1DProgram_domain :
    constantPenalty1DProgram.domain = {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc (-2 : ℝ) 2} :=
  by rfl
@[simp, grind =] theorem constantPenalty1DProgram_obj (x : Unit) (y : EuclideanSpace ℝ (Fin 1)) :
    constantPenalty1DProgram.obj x y = (1 / 4 : ℝ) * (y 0) ^ 4 - (3 / 4 : ℝ) * (y 0) ^ 2 := by
  rfl
@[simp, grind =] theorem constantPenalty1DProgram_ineqCon (x : Unit)
    (y : EuclideanSpace ℝ (Fin 1)) (j : Fin 0) :
    constantPenalty1DProgram.ineqCon x y j = j.elim0 := by rfl
@[simp, grind =] theorem constantPenalty1DProgram_eqCon (x : Unit)
    (y : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    constantPenalty1DProgram.eqCon x y i = y 0 := by rfl

/-- **Counterexample to constant-penalty ALM feasibility (strictly interior iterates with exact
stationarity)**: `constantPenalty1DProgram` satisfies `HasCompactFeasible ()`,
`HasSmoothFunctions ()`, `HasLICQOnFeasible ()`, and `HasMFCQOnFeasible ()`, yet under constant
nondecreasing penalty `ρ k = 1` with exact global inner minimization of both
`classicalAugLagrangian` and `alnAugLagrangian` at strictly interior points `yNext k = ±1`
(`constantPenalty1DProgram.domain ∈ 𝓝 (yNext k)` and `∇ L_{ρ_k}(yNext k) = 0`), the ALM iterates
oscillate between `1` and `-1`, so no subsequential limit point is feasible or a KKT point. -/
theorem counterexample_constant_penalty_inexact_alm :
    constantPenalty1DProgram.HasCompactFeasible () ∧
    constantPenalty1DProgram.HasSmoothFunctions () ∧
    constantPenalty1DProgram.HasLICQOnFeasible () ∧
    constantPenalty1DProgram.HasMFCQOnFeasible () ∧
    ∃ (ρ : ℕ → ℝ) (μ : ℕ → Fin 0 → ℝ) (lam : ℕ → Fin 1 → ℝ)
      (yNext : ℕ → EuclideanSpace ℝ (Fin 1)),
      (∀ k, 0 < ρ k ∧ ρ k ≤ ρ (k + 1)) ∧
      (∀ k, yNext k ∈ constantPenalty1DProgram.domain) ∧
      (∀ k, constantPenalty1DProgram.domain ∈ 𝓝 (yNext k)) ∧
      (∀ k, IsMinOn (constantPenalty1DProgram.classicalAugLagrangian () (ρ k) (μ k) (lam k))
        constantPenalty1DProgram.domain (yNext k)) ∧
      (∀ k, IsMinOn (constantPenalty1DProgram.alnAugLagrangian () (ρ k) (μ k) (lam k))
        constantPenalty1DProgram.domain (yNext k)) ∧
      (∀ k, ∇ (constantPenalty1DProgram.classicalAugLagrangian () (ρ k) (μ k) (lam k))
        (yNext k) = 0) ∧
      (∀ k, μ (k + 1) = constantPenalty1DProgram.classicalUpdateMu () (ρ k) (μ k) (yNext k)) ∧
      (∀ k, lam (k + 1) = constantPenalty1DProgram.almUpdateLam () (ρ k) (lam k) (yNext k)) ∧
      ∀ (yBar : EuclideanSpace ℝ (Fin 1)) (φ : ℕ → ℕ),
        StrictMono φ → Tendsto (fun m ↦ yNext (φ m)) atTop (𝓝 yBar) →
          yBar ∉ constantPenalty1DProgram.feasibleSet () ∧
          ∀ μBar lamBar, ¬ constantPenalty1DProgram.IsKKTPoint () yBar μBar lamBar := by
  have hfeas_eq : constantPenalty1DProgram.feasibleSet () = {0} := by
    ext y; simp only [ParametricConstrainedProgram.mem_feasibleSet_iff,
      ParametricConstrainedProgram.isFeasible_iff, constantPenalty1DProgram_domain,
      constantPenalty1DProgram_eqCon, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hh⟩ ↦ by ext i; rw [Fin.eq_zero i, hh 0]; rfl,
      fun hy ↦ by subst hy; exact ⟨⟨by norm_num, by norm_num⟩, fun j ↦ j.elim0, fun _ ↦ rfl⟩⟩
  have hcomp : constantPenalty1DProgram.HasCompactFeasible () := by
    rw [ParametricConstrainedProgram.hasCompactFeasible_iff, hfeas_eq]
    exact ⟨isCompact_box1D (-2) 2, singleton_nonempty 0, isCompact_singleton⟩
  have hcoord : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hsmooth : constantPenalty1DProgram.HasSmoothFunctions () :=
    ⟨(contDiff_const.mul (hcoord.pow 4)).sub (contDiff_const.mul (hcoord.pow 2)),
      fun j ↦ j.elim0, fun _ ↦ hcoord⟩
  have hlicq : constantPenalty1DProgram.HasLICQOnFeasible () := fun y _ ↦ by
    rw [(constantPenalty1DProgram.toNonlinearProgram ()).hasLICQ_iff_forall_sum_eq_zero y]
    intro ν lam _ hsum
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ j.elim0⟩
    rw [Fin.eq_zero i, Pi.zero_apply]
    have heval := DFunLike.congr_fun hsum (EuclideanSpace.single 0 1)
    have hfd : fderiv ℝ ((constantPenalty1DProgram.toNonlinearProgram ()).eqCon 0) y =
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.fderiv
    simpa [Fin.sum_univ_one, Finset.univ_eq_empty, hfd] using heval
  let ρ : ℕ → ℝ := fun _ ↦ 1
  let μ : ℕ → Fin 0 → ℝ := fun _ ↦ Fin.elim0
  let lam : ℕ → Fin 1 → ℝ := fun k _ ↦ if k % 2 = 0 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)
  let yPos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let yNeg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  have hyPos0 : yPos 0 = 1 := rfl
  have hyNeg0 : yNeg 0 = -1 := rfl
  let yNext : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ if k % 2 = 0 then yPos else yNeg
  have hint : ∀ k, constantPenalty1DProgram.domain ∈ 𝓝 (yNext k) := fun k ↦ by
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Set.Ioo (-2 : ℝ) 2}
    have hU : IsOpen U := isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    have hyU : yNext k ∈ U := by
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
        simp [U, yNext, hk, hyPos0, hyNeg0] <;> norm_num
    exact Filter.mem_of_superset (hU.mem_nhds hyU) fun _ hy ↦ Ioo_subset_Icc_self hy
  have hL_eq : ∀ k y, constantPenalty1DProgram.alnAugLagrangian () (ρ k) (μ k) (lam k) y =
      constantPenalty1DProgram.classicalAugLagrangian () (ρ k) (μ k) (lam k) y := fun k y ↦ by
    simp [ParametricConstrainedProgram.alnAugLagrangian_apply,
      ParametricConstrainedProgram.classicalAugLagrangian_apply]
  have hmin_cl : ∀ k, IsMinOn (constantPenalty1DProgram.classicalAugLagrangian () (ρ k) (μ k)
      (lam k)) constantPenalty1DProgram.domain (yNext k) := fun k ↦
    isMinOn_iff.mpr fun z _ ↦ by
      simp only [ParametricConstrainedProgram.classicalAugLagrangian_apply,
        constantPenalty1DProgram_obj, constantPenalty1DProgram_eqCon, Finset.univ_eq_empty,
        Finset.sum_empty, Fin.sum_univ_one, ρ, lam, yNext]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp only [hk, ↓reduceIte, one_ne_zero]
      · rw [hyPos0]
        have hnn : 0 ≤ (1 / 4 : ℝ) * (z 0 - 1) ^ 2 * ((z 0 + 1) ^ 2 + 1) := by positivity
        linarith
      · rw [hyNeg0]
        have hnn : 0 ≤ (1 / 4 : ℝ) * (z 0 + 1) ^ 2 * ((z 0 - 1) ^ 2 + 1) := by positivity
        linarith
  have hgrad0 : ∀ k,
      ∇ (constantPenalty1DProgram.classicalAugLagrangian () (ρ k) (μ k) (lam k)) (yNext k) = 0 :=
    fun k ↦ by
      have hloc : IsLocalMin
          (constantPenalty1DProgram.classicalAugLagrangian () (ρ k) (μ k) (lam k)) (yNext k) :=
        (hmin_cl k).isLocalMin (hint k)
      have hdiff := (constantPenalty1DProgram.contDiff_classicalAugLagrangian zero_lt_one (μ k)
        (lam k) hsmooth).differentiable one_ne_zero (yNext k)
      have hf := hdiff.hasGradientAt.hasFDerivAt.fderiv
      rw [hloc.fderiv_eq_zero] at hf
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
        (by simpa using hf.symm)
  refine ⟨hcomp, hsmooth, hlicq, hlicq.hasMFCQOnFeasible, ρ, μ, lam, yNext,
    fun _ ↦ ⟨zero_lt_one, le_rfl⟩,
    fun k ↦ by
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
        simp [yNext, hk, hyPos0, hyNeg0] <;> norm_num,
    hint, hmin_cl,
    fun k ↦ isMinOn_iff.mpr fun z hz ↦ by rw [hL_eq, hL_eq]; exact isMinOn_iff.mp (hmin_cl k) z hz,
    hgrad0,
    fun _ ↦ funext fun j ↦ j.elim0,
    fun k ↦ funext fun i ↦ ?_, fun yBar φ _ hy_lim ↦ ?_⟩
  · rw [ParametricConstrainedProgram.almUpdateLam_apply]
    dsimp only [ρ, lam, yNext]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp only [hk, hk1, ↓reduceIte, one_ne_zero, constantPenalty1DProgram_eqCon, hyPos0]
      norm_num
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [hk, hk1, ↓reduceIte, one_ne_zero, constantPenalty1DProgram_eqCon, hyNeg0]
      norm_num
  · have hsq_one : ∀ m, (yNext (φ m) 0) ^ 2 = 1 := fun m ↦ by
      rcases Nat.mod_two_eq_zero_or_one (φ m) with hk | hk <;>
        simp [yNext, hk, hyPos0, hyNeg0]
    have hsq_lim : Tendsto (fun m ↦ (yNext (φ m) 0) ^ 2) atTop (𝓝 ((yBar 0) ^ 2)) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.pow 2).tendsto yBar).comp hy_lim
    have hyBar_sq : (yBar 0) ^ 2 = 1 :=
      tendsto_nhds_unique hsq_lim (tendsto_const_nhds.congr fun m ↦ (hsq_one m).symm)
    have hnot_feas : yBar ∉ constantPenalty1DProgram.feasibleSet () := by
      rw [hfeas_eq, Set.mem_singleton_iff]; intro h0; subst h0; norm_num at hyBar_sq
    exact ⟨hnot_feas, fun _ _ hkkt ↦ hnot_feas hkkt.1⟩

/-- Concrete 1D unconstrained linear program on `[0, 1]` with `obj _ y = y 0`. -/
def boundaryLinear1DProgram : ParametricConstrainedProgram Unit 1 0 0 where
  domain := {y | y 0 ∈ Set.Icc (0 : ℝ) 1}
  obj := fun _ y ↦ y 0
  ineqCon := fun _ _ ↦ Fin.elim0
  eqCon := fun _ _ ↦ Fin.elim0
theorem boundaryLinear1DProgram_def :
    boundaryLinear1DProgram =
      ⟨{y | y 0 ∈ Set.Icc (0 : ℝ) 1}, fun _ y ↦ y 0,
        fun _ _ ↦ Fin.elim0, fun _ _ ↦ Fin.elim0⟩ := by rfl
@[simp, grind =] theorem boundaryLinear1DProgram_domain :
    boundaryLinear1DProgram.domain = {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc (0 : ℝ) 1} :=
  by rfl
@[simp, grind =] theorem boundaryLinear1DProgram_obj (x : Unit) (y : EuclideanSpace ℝ (Fin 1)) :
    boundaryLinear1DProgram.obj x y = y 0 := by rfl
@[simp, grind =] theorem boundaryLinear1DProgram_ineqCon (x : Unit)
    (y : EuclideanSpace ℝ (Fin 1)) (j : Fin 0) :
    boundaryLinear1DProgram.ineqCon x y j = j.elim0 := by rfl
@[simp, grind =] theorem boundaryLinear1DProgram_eqCon (x : Unit)
    (y : EuclideanSpace ℝ (Fin 1)) (i : Fin 0) :
    boundaryLinear1DProgram.eqCon x y i = i.elim0 := by rfl

/-- **Counterexample to boundary value minimization implying vanishing unconstrained gradient**:
`boundaryLinear1DProgram` satisfies all standing regularity assumptions, and for `ρ k = k + 1`,
`yNext k = 0` is the exact global minimizer on `domain` with `maxConstrViolation = 0`, yet
`‖∇ L_{ρ_k}(0)‖ = 1` for all `k` and `0` is not an unconstrained KKT stationary point. -/
theorem counterexample_boundary_value_min_nonzero_grad :
    boundaryLinear1DProgram.HasCompactFeasible () ∧
    boundaryLinear1DProgram.HasSmoothFunctions () ∧
    boundaryLinear1DProgram.HasLICQOnFeasible () ∧
    boundaryLinear1DProgram.HasMFCQOnFeasible () ∧
    let ρ : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let yNext : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    Tendsto ρ atTop atTop ∧
    (∀ k, yNext k ∈ boundaryLinear1DProgram.domain ∧
      IsMinOn (boundaryLinear1DProgram.classicalAugLagrangian () (ρ k) Fin.elim0 Fin.elim0)
        boundaryLinear1DProgram.domain (yNext k) ∧
      IsMinOn (boundaryLinear1DProgram.alnAugLagrangian () (ρ k) Fin.elim0 Fin.elim0)
        boundaryLinear1DProgram.domain (yNext k) ∧
      boundaryLinear1DProgram.maxConstrViolation () (ρ k) Fin.elim0 (yNext k) = 0 ∧
      ‖∇ (boundaryLinear1DProgram.classicalAugLagrangian () (ρ k) Fin.elim0 Fin.elim0)
        (yNext k)‖ = 1) ∧
    ¬ boundaryLinear1DProgram.IsKKTPoint () 0 Fin.elim0 Fin.elim0 := by
  have hfeas : boundaryLinear1DProgram.feasibleSet () = boundaryLinear1DProgram.domain := by
    ext y; simp [ParametricConstrainedProgram.isFeasible_iff]
  have hcomp_dom := isCompact_box1D 0 1
  have hlicq : boundaryLinear1DProgram.HasLICQOnFeasible () := fun y _ ↦ by
    rw [(boundaryLinear1DProgram.toNonlinearProgram ()).hasLICQ_iff_forall_sum_eq_zero y]
    exact fun _ _ _ _ ↦ ⟨funext fun i ↦ i.elim0, funext fun j ↦ j.elim0⟩
  have hnorm1 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = 1 := by simp
  refine ⟨⟨hcomp_dom, by rw [hfeas]; exact ⟨0, by simp⟩, by rwa [hfeas]⟩,
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff, fun j ↦ j.elim0, fun i ↦ i.elim0⟩,
    hlicq, hlicq.hasMFCQOnFeasible, tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds,
    fun k ↦ ?_, ?_⟩
  · have hcl : boundaryLinear1DProgram.classicalAugLagrangian () ((k : ℝ) + 1) Fin.elim0
        Fin.elim0 = fun y ↦ y 0 := by
      funext y; simp [ParametricConstrainedProgram.classicalAugLagrangian_apply]
    refine ⟨by simp,
      isMinOn_iff.mpr fun z hz ↦ by simp [hz.1],
      isMinOn_iff.mpr fun z hz ↦ by simp [hz.1], ?_, ?_⟩
    · rw [ParametricConstrainedProgram.maxConstrViolation_eq_zero_iff _ _ (by positivity)
        (fun j ↦ j.elim0)]
      exact ⟨fun i ↦ i.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
    · rw [hcl, gradient_coord0_1d, hnorm1]
  · intro hkkt
    have hstat := hkkt.2.2.2
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hstat
    have h1 : ‖∇ (boundaryLinear1DProgram.obj ()) 0‖ = 1 := by
      change ‖∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) 0‖ = 1
      rw [gradient_coord0_1d, hnorm1]
    rw [hstat, norm_zero] at h1; norm_num at h1

/-- Concrete 1D smooth convex program on `[-1, 1]` with `obj _ y = (1/2) * (y 0)^2` and strictly
inactive inequality constraint `y 0 - 1 ≤ 0` at `0`. -/
noncomputable def inactiveBox1DProgram : ParametricConstrainedProgram Unit 1 1 0 where
  domain := {y | y 0 ∈ Set.Icc (-1 : ℝ) 1}
  obj := fun _ y ↦ (1 / 2 : ℝ) * (y 0) ^ 2
  ineqCon := fun _ y _ ↦ y 0 - 1
  eqCon := fun _ _ ↦ Fin.elim0
theorem inactiveBox1DProgram_def :
    inactiveBox1DProgram =
      ⟨{y | y 0 ∈ Set.Icc (-1 : ℝ) 1}, fun _ y ↦ (1 / 2 : ℝ) * (y 0) ^ 2,
        fun _ y _ ↦ y 0 - 1, fun _ _ ↦ Fin.elim0⟩ := by rfl
@[simp, grind =] theorem inactiveBox1DProgram_domain :
    inactiveBox1DProgram.domain = {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc (-1 : ℝ) 1} :=
  by rfl
@[simp, grind =] theorem inactiveBox1DProgram_obj (x : Unit) (y : EuclideanSpace ℝ (Fin 1)) :
    inactiveBox1DProgram.obj x y = (1 / 2 : ℝ) * (y 0) ^ 2 := by rfl
@[simp, grind =] theorem inactiveBox1DProgram_ineqCon (x : Unit)
    (y : EuclideanSpace ℝ (Fin 1)) (j : Fin 1) :
    inactiveBox1DProgram.ineqCon x y j = y 0 - 1 := by rfl
@[simp, grind =] theorem inactiveBox1DProgram_eqCon (x : Unit)
    (y : EuclideanSpace ℝ (Fin 1)) (i : Fin 0) :
    inactiveBox1DProgram.eqCon x y i = i.elim0 := by rfl

/-- **Counterexample to raw ReLU complementary slackness under positive initialization**:
`inactiveBox1DProgram` satisfies all standing regularity assumptions, and from `μ 0 = fun _ ↦ 1 ≥ 0`
with `ρ k = k + 1` and exact interior minimizer `yNext k = 0 ∈ interior domain` (`g_0(0) = -1 < 0`),
`alnUpdateMu` keeps `μ k 0 = 1` for all `k` (`1 * g_0(0) = -1 ≠ 0`), whereas the effective Clarke
multiplier `μBar = 0` satisfies `inactiveBox1DProgram.IsKKTPoint () 0 0 Fin.elim0`. -/
theorem counterexample_relu_update_positive_init_slackness :
    inactiveBox1DProgram.HasCompactFeasible () ∧
    inactiveBox1DProgram.HasSmoothFunctions () ∧
    inactiveBox1DProgram.HasLICQOnFeasible () ∧
    inactiveBox1DProgram.HasMFCQOnFeasible () ∧
    inactiveBox1DProgram.domain ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 1)) ∧
    let ρ : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let μ : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    let yNext : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    (∀ j, 0 ≤ μ 0 j) ∧
    (∀ k, IsMinOn (inactiveBox1DProgram.alnAugLagrangian () (ρ k) (μ k) Fin.elim0)
      inactiveBox1DProgram.domain (yNext k)) ∧
    (∀ k, μ (k + 1) = inactiveBox1DProgram.alnUpdateMu () (ρ k) (μ k) (yNext k)) ∧
    Tendsto (fun k ↦ μ k 0) atTop (𝓝 1) ∧
    ¬ inactiveBox1DProgram.IsKKTPoint () 0 (fun _ ↦ 1) Fin.elim0 ∧
    inactiveBox1DProgram.IsKKTPoint () 0 0 Fin.elim0 := by
  have hfeas : inactiveBox1DProgram.feasibleSet () = inactiveBox1DProgram.domain := by
    ext y; simp only [ParametricConstrainedProgram.mem_feasibleSet_iff,
      ParametricConstrainedProgram.isFeasible_iff, inactiveBox1DProgram_domain,
      inactiveBox1DProgram_ineqCon, Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun h ↦ h.1, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, fun _ ↦ by linarith, fun i ↦ i.elim0⟩⟩
  have hcomp_dom := isCompact_box1D (-1) 1
  have hcoord : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hlicq : inactiveBox1DProgram.HasLICQOnFeasible () := fun y _ ↦ by
    rw [(inactiveBox1DProgram.toNonlinearProgram ()).hasLICQ_iff_forall_sum_eq_zero y]
    intro ν lam _ hsum
    refine ⟨funext fun i ↦ i.elim0, funext fun j ↦ ?_⟩
    rw [Fin.eq_zero j, Pi.zero_apply]
    have hfd : HasFDerivAt ((inactiveBox1DProgram.toNonlinearProgram ()).ineqCon 0)
        (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) y :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := y)).sub_const 1).neg
    have heval := DFunLike.congr_fun hsum (EuclideanSpace.single 0 1)
    simpa [Finset.univ_eq_empty, Fin.sum_univ_one, hfd.fderiv] using heval
  have hint : inactiveBox1DProgram.domain ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 1)) := by
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Set.Ioo (-1 : ℝ) 1}
    have hU : IsOpen U := isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    exact Filter.mem_of_superset (hU.mem_nhds ⟨by norm_num, by norm_num⟩)
      fun _ hy ↦ Ioo_subset_Icc_self hy
  refine ⟨⟨hcomp_dom, by rw [hfeas]; exact ⟨0, by simp⟩, by rwa [hfeas]⟩,
    ⟨contDiff_const.mul (hcoord.pow 2), fun _ ↦ hcoord.sub contDiff_const, fun i ↦ i.elim0⟩,
    hlicq, hlicq.hasMFCQOnFeasible, hint, fun _ ↦ zero_le_one,
    fun k ↦ isMinOn_iff.mpr fun z hz ↦ ?_,
    fun k ↦ funext fun _ ↦ ?_, tendsto_const_nhds, ?_, ?_⟩
  · have hzf : inactiveBox1DProgram.IsFeasible () z := by
      rw [← inactiveBox1DProgram.mem_feasibleSet_iff, hfeas]; exact hz
    have h0f : inactiveBox1DProgram.IsFeasible () 0 := by
      rw [← inactiveBox1DProgram.mem_feasibleSet_iff, hfeas]; simp
    rw [inactiveBox1DProgram.alnAugLagrangian_eq_obj_of_isFeasible _ _ _ hzf,
      inactiveBox1DProgram.alnAugLagrangian_eq_obj_of_isFeasible _ _ _ h0f]
    simp [sq_nonneg (z 0)]
  · simp [ParametricConstrainedProgram.alnUpdateMu_apply,
      Real.relu_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
  · intro hkkt; have hcs := hkkt.2.2.1 0; norm_num at hcs
  · refine ⟨by rw [hfeas]; simp, fun _ ↦ le_rfl, fun _ ↦ by simp, ?_⟩
    have hfd : HasFDerivAt (inactiveBox1DProgram.obj ())
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 := by
      change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2) 0 0
      refine ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
        (x := (0 : EuclideanSpace ℝ (Fin 1)))).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v; simp
    have hg0 : ∇ (inactiveBox1DProgram.obj ()) 0 = 0 :=
      (hasGradientAt_iff_hasFDerivAt.mpr (by simpa using hfd)).gradient
    simp [hg0]

/-- Concrete 2D parametric constrained program (`n = 2`, `p = 1`, `q = 1`) on the closed Euclidean
ball of radius `2` with both an inequality constraint `y 0 + y 1 - 1 ≤ 0` and an equality
constraint `y 0 - y 1 = 0`. -/
noncomputable def joint2DProgram : ParametricConstrainedProgram ℝ 2 1 1 where
  domain := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
  obj := fun x y ↦ (1 / 2 : ℝ) * ((y 0 - x) ^ 2 + (y 1 - x) ^ 2)
  ineqCon := fun _ y _ ↦ y 0 + y 1 - 1
  eqCon := fun _ y _ ↦ y 0 - y 1
theorem joint2DProgram_def :
    joint2DProgram =
      ⟨Metric.closedBall 0 2, fun x y ↦ (1 / 2 : ℝ) * ((y 0 - x) ^ 2 + (y 1 - x) ^ 2),
        fun _ y _ ↦ y 0 + y 1 - 1, fun _ y _ ↦ y 0 - y 1⟩ := by rfl
@[simp, grind =] theorem joint2DProgram_domain :
    joint2DProgram.domain = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by rfl
@[simp, grind =] theorem joint2DProgram_obj (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    joint2DProgram.obj x y = (1 / 2 : ℝ) * ((y 0 - x) ^ 2 + (y 1 - x) ^ 2) := by rfl
@[simp, grind =] theorem joint2DProgram_ineqCon (x : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (j : Fin 1) : joint2DProgram.ineqCon x y j = y 0 + y 1 - 1 := by rfl
@[simp, grind =] theorem joint2DProgram_eqCon (x : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (i : Fin 1) : joint2DProgram.eqCon x y i = y 0 - y 1 := by rfl

/-- **Concrete 2D joint non-vacuity of the end-to-end ICNN-ALN convergence hypotheses**:
`joint2DProgram` (`n = 2`, `p = 1`, `q = 1`) satisfies `HasCompactFeasible 0`,
`HasSmoothFunctions 0`, `HasLICQOnFeasible 0`, and `HasMFCQOnFeasible 0` (including an active-set
feasible boundary point `(1/2, 1/2)`), and instantiating `icnn_aln_exact_inner_converges_to_kkt`
with `pointInfNormFicnn 0` yields subsequential convergence to a KKT point of `joint2DProgram`. -/
theorem exists_joint_nonvacuity_2d_icnn_alm :
    joint2DProgram.HasCompactFeasible 0 ∧
    joint2DProgram.HasSmoothFunctions 0 ∧
    joint2DProgram.HasLICQOnFeasible 0 ∧
    joint2DProgram.HasMFCQOnFeasible 0 ∧
    ∃ (yBar : EuclideanSpace ℝ (Fin 2)) (μBar : Fin 1 → ℝ) (lamBar : Fin 1 → ℝ),
      joint2DProgram.IsKKTPoint 0 yBar μBar lamBar := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h0_feas : (0 : EuclideanSpace ℝ (Fin 2)) ∈ joint2DProgram.feasibleSet 0 :=
    ⟨by simp, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hclosed_feas : IsClosed (joint2DProgram.feasibleSet 0) := by
    have heq : joint2DProgram.feasibleSet 0 =
        Metric.closedBall 0 2 ∩ ({y | y 0 + y 1 - 1 ≤ 0} ∩ {y | y 0 - y 1 = 0}) := by
      ext y; simp [ParametricConstrainedProgram.isFeasible_iff]
    rw [heq]
    exact Metric.isClosed_closedBall.inter
      ((isClosed_le ((p0.continuous.add p1.continuous).sub continuous_const) continuous_const).inter
        (isClosed_eq (p0.continuous.sub p1.continuous) continuous_const))
  have hcomp : joint2DProgram.HasCompactFeasible 0 :=
    ⟨isCompact_closedBall 0 2, ⟨0, h0_feas⟩,
      (isCompact_closedBall 0 2).of_isClosed_subset hclosed_feas
        (joint2DProgram.feasibleSet_subset_domain 0)⟩
  have hsmooth : joint2DProgram.HasSmoothFunctions 0 :=
    ⟨contDiff_const.mul (((p0.contDiff.sub contDiff_const).pow 2).add
        ((p1.contDiff.sub contDiff_const).pow 2)),
      fun _ ↦ (p0.contDiff.add p1.contDiff).sub contDiff_const,
      fun _ ↦ p0.contDiff.sub p1.contDiff⟩
  have hlicq : joint2DProgram.HasLICQOnFeasible 0 := fun y _ ↦ by
    rw [(joint2DProgram.toNonlinearProgram 0).hasLICQ_iff_forall_sum_eq_zero y]
    intro ν lam _ hsum
    have hfd_eq : HasFDerivAt ((joint2DProgram.toNonlinearProgram 0).eqCon 0) (p0 - p1) y :=
      (p0.hasFDerivAt (x := y)).sub (p1.hasFDerivAt (x := y))
    have hfd_in : HasFDerivAt ((joint2DProgram.toNonlinearProgram 0).ineqCon 0) (-(p0 + p1)) y :=
      (((p0.hasFDerivAt (x := y)).add (p1.hasFDerivAt (x := y))).sub_const 1).neg
    have he0 := DFunLike.congr_fun hsum (EuclideanSpace.single 0 1)
    have he1 := DFunLike.congr_fun hsum (EuclideanSpace.single 1 1)
    simp only [Fin.sum_univ_one, hfd_eq.fderiv, hfd_in.fderiv, add_apply, smul_apply, sub_apply,
      neg_apply, smul_eq_mul, zero_apply, p0, p1] at he0 he1
    have hp00 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (EuclideanSpace.single 0 1) = 1 := by simp
    have hp01 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (EuclideanSpace.single 1 1) = 0 := by simp
    have hp10 : EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) (EuclideanSpace.single 0 1) = 0 := by simp
    have hp11 : EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) (EuclideanSpace.single 1 1) = 1 := by simp
    rw [hp00, hp10] at he0; rw [hp01, hp11] at he1
    exact ⟨funext fun i ↦ by rw [Fin.eq_zero i, Pi.zero_apply]; linarith,
      funext fun j ↦ by rw [Fin.eq_zero j, Pi.zero_apply]; linarith⟩
  have h0_obj : joint2DProgram.obj 0 0 = 0 := by simp
  have hmain := (icnn_aln_exact_inner_converges_to_kkt joint2DProgram hcomp hsmooth
    hlicq.hasMFCQOnFeasible (ρ := fun k ↦ (k : ℝ) + 1) zero_lt_one
    (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
    (μ := fun _ _ ↦ 0) (fun _ _ ↦ le_rfl) (fun _ _ ↦ 0)).2
    (fun _ ↦ pointInfNormFicnn 0) (yNext := fun _ ↦ 0)
    (fun _ ↦ isNonnegWeights_pointInfNormFicnn 0) (fun _ ↦ by simp)
    (fun _ ↦ isMinOn_iff.mpr fun z _ ↦ by
      rw [evalFicnnEuclidean_pointInfNormFicnn_self]
      exact evalFicnnEuclidean_pointInfNormFicnn_nonneg 0 z)
    (fun k y_k _ hmin ↦ isMinOn_iff.mpr fun z _ ↦ by
      obtain rfl := eq_of_isMinOn_pointInfNormFicnn (by simp : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        joint2DProgram.domain) hmin
      rw [joint2DProgram.alnAugLagrangian_eq_obj_of_isFeasible _ _ _ h0_feas, h0_obj]
      simp only [ParametricConstrainedProgram.alnAugLagrangian_apply, joint2DProgram_obj, sub_zero,
        zero_mul, Finset.sum_const_zero, add_zero]
      have h1 : 0 ≤ (1 / 2 : ℝ) * ((z 0) ^ 2 + (z 1) ^ 2) := by positivity
      have h2 : 0 ≤ (((k : ℝ) + 1) / 2) *
          ((∑ j, almIneqPenalty (joint2DProgram.ineqCon 0 z j)) +
            (∑ i, almEqPenalty (joint2DProgram.eqCon 0 z i))) :=
        mul_nonneg (by positivity) (add_nonneg
          (Finset.sum_nonneg fun _ _ ↦ almIneqPenalty_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ almEqPenalty_nonneg _))
      linarith)
    (fun _ ↦ Metric.closedBall_mem_nhds 0 two_pos)
    (fun _ ↦ funext fun _ ↦ by simp [ParametricConstrainedProgram.almUpdateLam_apply])
    (Or.inl ⟨tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds, ⟨0, fun _ ↦ by simp⟩⟩)
  obtain ⟨yBar, μBar, lamBar, _, _, _, _, _, _, hkkt⟩ := hmain.2.2
  exact ⟨hcomp, hsmooth, hlicq, hlicq.hasMFCQOnFeasible, yBar, μBar, lamBar, hkkt⟩

end CounterexamplesAndNonVacuity

end Papers.arxiv_2505_04037
