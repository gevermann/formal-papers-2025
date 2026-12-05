/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson E. Schwertner, Francisco N. C.
   Sobral, "A derivative-free trust-region approach for Low Order-Value Optimization problems",
   arXiv:2511.20783, https://arxiv.org/abs/2511.20783. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20783.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Global Convergence Analysis for the Derivative-Free LOVO Trust-Region Algorithm

Formalizes the sound global convergence theory from Section 3 of Schwertner and Sobral
(*A derivative-free trust-region approach for Low Order-Value Optimization problems*,
`arXiv:2511.20783v2`), including:

- Model Hessian operator norm bound (`lema_hessiana_limitada`).
- Small trust-region radius implies a successful iteration (`lema_Delta_sucesso`).
- Uniform trust-region radius lower bounds under positive stationarity prefixes
  (`corolario_Delta_min_from`, `corolario_Delta_min_prefix`).
- Convergence of the sample radius to zero (`lema_infinitos_sucessos`,
  `lema_delta_converge_zero`).
- Subsequence and `liminf` convergence to zero for model stationarity
  (`lema_pi_sub_converge_zero`, `liminf_pi_eq_zero`, `corolario_pi_sub_converge_zero`,
  `exists_indexSubseq_liminf_pi_eq_zero`).
- Projected-gradient bridge and active-index cluster properties (`abs_pi_sub_piF_le`,
  `teorema_principal_part1`, `teorema_principal_part3`, `teorema_principal_part3_subseq`).
- Weak criticality of accumulation points for `η > 0` (`corollary_weak1`,
  `corollary_weak1_subseq`) and of full limit points for any `η ≥ 0` (`corollary_weak2`).

All theorems hold under standard Lean axioms.
-/

public section

open Filter
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2511_20783

section Convergence

variable {n r : ℕ} [NeZero r] {P : LovoProblem n r} {params : LowderParams}

/-! ### Helper lemmas for model gradients, step transitions, and objective decrease -/

private lemma gradient_model (run : LowderRun P params) (k : ℕ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∇ (run.model k) y = run.g k + run.H k (y - run.x k) := by
  have hfun : run.model k =
      Optimization.quadraticModel (run.b k) (run.g k) (run.H k) (run.x k) :=
    funext fun z ↦ run.model_def k z
  rw [hfun]
  exact Optimization.gradient_quadraticModel (run.b k) (run.g k) (run.H_symm k) (run.x k) y

private lemma gradient_model_self (run : LowderRun P params) (k : ℕ) :
    ∇ (run.model k) (run.x k) = run.g k := by
  rw [gradient_model, sub_self, map_zero, add_zero]

private lemma mem_X_of_mem_closedBall_delta {run : LowderRun P params}
    (asm : LovoAssumptions P params run) {k : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ Metric.closedBall (run.x k) (run.δ k)) : y ∈ asm.X :=
  asm.balls_subset k (Metric.closedBall_subset_closedBall (run.δ_le_Δ k) hy)

private lemma x_mem_X_inter_closedBall {run : LowderRun P params}
    (asm : LovoAssumptions P params run) (k : ℕ) :
    run.x k ∈ asm.X ∩ Metric.closedBall (run.x k) (run.δ k) :=
  let hx := Metric.mem_closedBall_self (run.δ_pos k).le
  ⟨mem_X_of_mem_closedBall_delta asm hx, hx⟩

private lemma isNonCrit_of_mem_succSetAll {run : LowderRun P params} {k : ℕ}
    (hk : k ∈ run.succSetAll) : run.isNonCrit k := by
  rw [LowderRun.isNonCrit_def, LowderRun.π_def]
  by_contra hlt
  push Not at hlt
  have hρ : run.ρ k = 0 := (run.step_criticality k hlt).2.2.1
  have hη₁ : 0 < params.η₁ := lt_of_le_of_lt params.η_nonneg params.η_lt_η₁
  rw [LowderRun.mem_succSetAll_iff] at hk
  linarith

private lemma isNonCrit_of_mem_accSet {run : LowderRun P params} (hη : 0 < params.η) {k : ℕ}
    (hk : k ∈ run.accSet) : run.isNonCrit k := by
  rw [LowderRun.isNonCrit_def, LowderRun.π_def]
  by_contra hlt
  push Not at hlt
  have hρ : run.ρ k = 0 := (run.step_criticality k hlt).2.2.1
  rw [LowderRun.mem_accSet_iff] at hk
  linarith

private lemma noncrit_x_succ {run : LowderRun P params} {k : ℕ} (hncrit : run.isNonCrit k) :
    (params.η ≤ run.ρ k →
      run.x (k + 1) = run.x k + run.d k ∧ run.idx (k + 1) ∈ Imin P.f (run.x (k + 1))) ∧
    (run.ρ k < params.η →
      run.x (k + 1) = run.x k ∧ run.idx (k + 1) = run.idx k) := by
  rw [LowderRun.isNonCrit_def, LowderRun.π_def] at hncrit
  obtain ⟨_, _, _, hacc, _⟩ := run.step_noncriticality k hncrit
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn] at hacc; exact hacc
  · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn (not_le.mpr h)] at hacc; exact hacc

private lemma noncrit_radii_cases (run : LowderRun P params) {k : ℕ}
    (hncrit : run.isNonCrit k) :
    (run.Γ_mid k ≤ params.Γ_max ∧ params.η ≤ run.ρ k ∧ run.idx (k + 1) ≠ run.idx k ∧
      run.δ (k + 1) = params.τ₄ * run.δ k ∧ run.Δ (k + 1) = params.τ₄ * run.Δ k ∧
      run.Γ (k + 1) = run.Γ_mid k + 1) ∨
    (run.Γ (k + 1) = run.Γ_mid k ∧
      ((run.ρ k < params.η₁ ∧
          run.δ (k + 1) = params.τ₁ * run.δ k ∧ run.Δ (k + 1) = params.τ₁ * run.Δ k) ∨
       (params.η₁ ≤ run.ρ k ∧ params.η₂ < run.ρ k ∧ ‖run.d k‖ = run.Δ k ∧
          run.δ (k + 1) = params.τ₃ * run.δ k ∧ run.Δ (k + 1) = params.τ₃ * run.Δ k) ∨
       (params.η₁ ≤ run.ρ k ∧ ¬(params.η₂ < run.ρ k ∧ ‖run.d k‖ = run.Δ k) ∧
          run.δ (k + 1) = run.δ k ∧ run.Δ (k + 1) = run.Δ k))) := by
  rw [LowderRun.isNonCrit_def, LowderRun.π_def] at hncrit
  obtain ⟨_, _, _, _, hadj⟩ := run.step_noncriticality k hncrit
  dsimp only at hadj
  rw [← LowderRun.Γ_mid_def] at hadj
  by_cases ha : params.η ≤ run.ρ k ∧ run.idx (k + 1) ≠ run.idx k ∧ run.Γ_mid k ≤ params.Γ_max
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd ha hn] at hadj
    exact Or.inl ⟨ha.2.2, ha.1, ha.2.1, hadj⟩
  · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn ha] at hadj
    refine Or.inr ⟨hadj.1, ?_⟩
    have hupd := hadj.2
    by_cases hρ1 : run.ρ k < params.η₁
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hρ1 hn] at hupd
      exact Or.inl ⟨hρ1, hupd⟩
    · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hρ1] at hupd
      have hρ1' : params.η₁ ≤ run.ρ k := not_lt.mp hρ1
      by_cases hρ2 : params.η₂ < run.ρ k ∧ ‖run.d k‖ = run.Δ k
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hρ2 hn] at hupd
        exact Or.inr (Or.inl ⟨hρ1', hρ2.1, hρ2.2, hupd⟩)
      · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hρ2] at hupd
        exact Or.inr (Or.inr ⟨hρ1', hρ2, hupd⟩)

/-! ### Lemma 3.1: Boundedness of the model Hessian -/

/-- Boundedness of the model Hessian operator norm along any run satisfying the standing
assumptions. -/
theorem lema_hessiana_limitada {run : LowderRun P params}
    (asm : LovoAssumptions P params run) (k : ℕ) :
    ‖run.H k‖ ≤ asm.κ_H - 1 := by
  have hnonneg : 0 ≤ asm.κ_H - 1 := by linarith [asm.one_lt_κ_H]
  refine ContinuousLinearMap.opNorm_le_bound (run.H k) hnonneg fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hδ_pos : 0 < run.δ k := run.δ_pos k
    let d : EuclideanSpace ℝ (Fin n) := (run.δ k / ‖v‖) • v
    have hd_norm : ‖d‖ = run.δ k := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hδ_pos.le hv_pos.le),
        div_mul_cancel₀ _ hv_pos.ne']
    have hxd_ball : run.x k + d ∈ Metric.closedBall (run.x k) (run.δ k) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hd_norm]
    have hxd_mem : run.x k + d ∈ asm.X ∩ Metric.closedBall (run.x k) (run.δ k) :=
      ⟨mem_X_of_mem_closedBall_delta asm hxd_ball, hxd_ball⟩
    have hx_mem := x_mem_X_inter_closedBall asm k
    have hHd : run.H k d = ∇ (run.model k) (run.x k + d) - ∇ (run.model k) (run.x k) := by
      rw [gradient_model, add_sub_cancel_left, gradient_model_self]; abel
    have h1 : ‖∇ (run.model k) (run.x k + d) - ∇ (P.f (run.idx k)) (run.x k + d)‖ ≤
        asm.κ_g * run.δ k := by
      simpa only [norm_sub_rev] using asm.grad_error k (run.x k + d) hxd_mem
    have h2 := asm.grad_error k (run.x k) hx_mem
    have hlip := asm.grad_lip (run.idx k) (run.x k + d) hxd_mem.1 (run.x k) hx_mem.1
    rw [add_sub_cancel_left, hd_norm] at hlip
    have hlip' : ‖∇ (P.f (run.idx k)) (run.x k + d) - ∇ (P.f (run.idx k)) (run.x k)‖ ≤
        asm.L * run.δ k :=
      hlip.trans (mul_le_mul_of_nonneg_right (asm.L_comp_le_L (run.idx k)) hδ_pos.le)
    have hbound_d : ‖run.H k d‖ ≤ (asm.κ_H - 1) * run.δ k := by
      have hdecomp : ∇ (run.model k) (run.x k + d) - ∇ (run.model k) (run.x k) =
          (∇ (run.model k) (run.x k + d) - ∇ (P.f (run.idx k)) (run.x k + d)) +
          (∇ (P.f (run.idx k)) (run.x k + d) - ∇ (P.f (run.idx k)) (run.x k)) +
          (∇ (P.f (run.idx k)) (run.x k) - ∇ (run.model k) (run.x k)) := by abel
      rw [hHd, hdecomp, asm.κ_H_def]
      have htri : ‖(∇ (run.model k) (run.x k + d) - ∇ (P.f (run.idx k)) (run.x k + d)) +
          (∇ (P.f (run.idx k)) (run.x k + d) - ∇ (P.f (run.idx k)) (run.x k)) +
          (∇ (P.f (run.idx k)) (run.x k) - ∇ (run.model k) (run.x k))‖ ≤
          ‖∇ (run.model k) (run.x k + d) - ∇ (P.f (run.idx k)) (run.x k + d)‖ +
          ‖∇ (P.f (run.idx k)) (run.x k + d) - ∇ (P.f (run.idx k)) (run.x k)‖ +
          ‖∇ (P.f (run.idx k)) (run.x k) - ∇ (run.model k) (run.x k)‖ := norm_add₃_le
      linarith
    have hscale : ‖run.H k d‖ = run.δ k * (‖run.H k v‖ / ‖v‖) := by
      dsimp only [d]
      rw [map_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hδ_pos.le hv_pos.le)]
      ring
    rw [hscale] at hbound_d
    exact (div_le_iff₀ hv_pos).mp (le_of_mul_le_mul_left (by linarith) hδ_pos)

private lemma model_drop_ge_κ_H {run : LowderRun P params}
    (asm : LovoAssumptions P params run) {k : ℕ} (hncrit : run.isNonCrit k) :
    asm.θ * run.π k * min (run.π k / asm.κ_H) (min (run.Δ k) 1) ≤
      run.model k (run.x k) - run.model k (run.x k + run.d k) := by
  rw [LowderRun.isNonCrit_def] at hncrit
  have hdec := asm.sufficient_decrease k hncrit
  have hπ_nonneg : 0 ≤ run.π k := run.π_nonneg k
  have hH_le : 1 + ‖run.H k‖ ≤ asm.κ_H := by linarith [lema_hessiana_limitada asm k]
  have hH_pos : 0 < 1 + ‖run.H k‖ := by linarith [norm_nonneg (run.H k)]
  have hdiv_le := div_le_div_of_nonneg_left hπ_nonneg hH_pos hH_le
  exact (mul_le_mul_of_nonneg_left (min_le_min hdiv_le le_rfl)
    (mul_nonneg asm.θ_pos.le hπ_nonneg)).trans hdec

private lemma fmin_step_drop_ge {run : LowderRun P params}
    (asm : LovoAssumptions P params run) {k : ℕ} (hncrit : run.isNonCrit k)
    (hacc : params.η ≤ run.ρ k) :
    run.ρ k * (asm.θ * run.π k * min (run.π k / asm.κ_H) (min (run.Δ k) 1)) ≤
      fmin P.f (run.x k) - fmin P.f (run.x (k + 1)) := by
  have hx1 := (noncrit_x_succ hncrit).1 hacc |>.1
  rw [LowderRun.isNonCrit_def, LowderRun.π_def] at hncrit
  obtain ⟨_, _, hρ_eq, _, _⟩ := run.step_noncriticality k hncrit
  have hdrop_pos : 0 < run.model k (run.x k) - run.model k (run.x k + run.d k) :=
    (run.model_drop_pos asm hncrit).2
  have hρ_eq' : run.ρ k = (fmin P.f (run.x k) - fmin P.f (run.x k + run.d k)) /
      (run.model k (run.x k) - run.model k (run.x k + run.d k)) := by
    simpa only [LowderRun.model_def] using hρ_eq
  rw [hx1, show fmin P.f (run.x k) - fmin P.f (run.x k + run.d k) =
      run.ρ k * (run.model k (run.x k) - run.model k (run.x k + run.d k)) by
    rw [hρ_eq', div_mul_cancel₀ _ hdrop_pos.ne']]
  exact mul_le_mul_of_nonneg_left (model_drop_ge_κ_H asm hncrit) (params.η_nonneg.trans hacc)

private lemma fmin_step_drop_lower {run : LowderRun P params}
    (asm : LovoAssumptions P params run) {k : ℕ} (hncrit : run.isNonCrit k)
    (hacc : params.η ≤ run.ρ k) {ρ_lo ε D : ℝ} (hρ_nonneg : 0 ≤ ρ_lo) (hρ : ρ_lo ≤ run.ρ k)
    (hε : 0 ≤ ε) (hπ : ε ≤ run.π k) (hD : 0 ≤ D) (hΔ : D ≤ run.Δ k) :
    ρ_lo * (asm.θ * ε * min (ε / asm.κ_H) (min D 1)) ≤
      fmin P.f (run.x k) - fmin P.f (run.x (k + 1)) := by
  have hκ : 0 < asm.κ_H := by linarith [asm.one_lt_κ_H]
  have hmin_ge : min (ε / asm.κ_H) (min D 1) ≤
      min (run.π k / asm.κ_H) (min (run.Δ k) 1) :=
    min_le_min (div_le_div_of_nonneg_right hπ hκ.le) (min_le_min hΔ le_rfl)
  have hθ_ge : asm.θ * ε * min (ε / asm.κ_H) (min D 1) ≤
      asm.θ * run.π k * min (run.π k / asm.κ_H) (min (run.Δ k) 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hπ asm.θ_pos.le) hmin_ge
      (le_min (div_nonneg hε hκ.le) (le_min hD zero_le_one))
      (mul_nonneg asm.θ_pos.le (run.π_nonneg k))
  have h1 := mul_le_mul hρ hθ_ge
    (mul_nonneg (mul_nonneg asm.θ_pos.le hε)
      (le_min (div_nonneg hε hκ.le) (le_min hD zero_le_one)))
    (hρ_nonneg.trans hρ)
  exact h1.trans (fmin_step_drop_ge asm hncrit hacc)

/-! ### Lemma 3.2: Sufficiently small trust-region radius yields a successful step -/

/-- If the trust-region radius is below the critical threshold at iteration `k`, then iteration `k`
is successful (`k ∈ run.succSetAll`). -/
theorem lema_Delta_sucesso {run : LowderRun P params}
    (asm : LovoAssumptions P params run) {k : ℕ}
    (hΔ : run.Δ k ≤ min (run.π k / asm.κ_H)
      (min ((1 - params.η₁) * run.π k / asm.c₁) (min (params.β * run.π k) 1))) :
    k ∈ run.succSetAll := by
  have hΔ_κ : run.Δ k ≤ run.π k / asm.κ_H := hΔ.trans (min_le_left _ _)
  have hΔ_c₁ : run.Δ k ≤ (1 - params.η₁) * run.π k / asm.c₁ :=
    hΔ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hΔ_β : run.Δ k ≤ params.β * run.π k :=
    hΔ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hΔ_one : run.Δ k ≤ 1 :=
    hΔ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hncrit : run.isNonCrit k := by
    rw [LowderRun.isNonCrit_def]; exact (run.δ_le_Δ k).trans hΔ_β
  have hncrit' : run.δ k ≤ params.β * modelStat P.Ω (run.x k) (run.g k) := by
    simpa only [LowderRun.isNonCrit_def, LowderRun.π_def] using hncrit
  obtain ⟨_, hd_le, hρ_eq, _, _⟩ := run.step_noncriticality k hncrit'
  have hπ_pos : 0 < run.π k := (run.model_drop_pos asm hncrit').1
  have hm_pos : 0 < run.model k (run.x k) - run.model k (run.x k + run.d k) :=
    (run.model_drop_pos asm hncrit').2
  let i : Fin r := run.idx k
  let φ : ℝ → ℝ := fun t ↦ P.f i (run.x k + t • run.d k)
  let φ' : ℝ → ℝ := fun t ↦ ⟪∇ (P.f i) (run.x k + t • run.d k), run.d k⟫_ℝ
  have hdiff_f : ∀ y, DifferentiableAt ℝ (P.f i) y := fun y ↦
    ((asm.f_contDiff i).differentiable one_ne_zero).differentiableAt
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hline : HasDerivAt (fun τ : ℝ ↦ run.x k + τ • run.d k) (run.d k) t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (run.d k)).const_add _
    have hg := HasFDerivAt.comp_hasDerivAt t
      (hdiff_f (run.x k + t • run.d k)).hasGradientAt.hasFDerivAt hline
    simpa only [φ, φ', Function.comp_def, InnerProductSpace.toDual_apply_apply] using hg
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hφ_deriv t)
  have hmvt : P.f i (run.x k + run.d k) - P.f i (run.x k) =
      ⟪∇ (P.f i) (run.x k + ξ • run.d k), run.d k⟫_ℝ := by
    have hslope := hξ_eq.symm
    simp only [φ, φ', one_smul, zero_smul, add_zero, sub_zero, div_one] at hslope
    exact hslope
  have hxξ_ball : run.x k + ξ • run.d k ∈ Metric.closedBall (run.x k) (run.Δ k) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hξ.1.le]
    nlinarith [hξ.2, norm_nonneg (run.d k), hd_le]
  have hx_mem := x_mem_X_inter_closedBall asm k
  have hdiff_eq : run.model k (run.x k) - run.model k (run.x k + run.d k) +
      P.f i (run.x k + run.d k) - P.f i (run.x k) =
      ⟪∇ (P.f i) (run.x k + ξ • run.d k) - run.g k, run.d k⟫_ℝ -
        (1 / 2 : ℝ) * ⟪run.d k, run.H k (run.d k)⟫_ℝ := by
    rw [LowderRun.model_def, Optimization.quadraticModel_self,
      LowderRun.model_def, Optimization.quadraticModel_add, add_sub_assoc, hmvt, inner_sub_left]
    ring
  have hgrad_err : ‖∇ (P.f i) (run.x k + ξ • run.d k) - run.g k‖ ≤
      (asm.L + asm.κ_g) * run.Δ k := by
    have hsplit : ∇ (P.f i) (run.x k + ξ • run.d k) - run.g k =
        (∇ (P.f i) (run.x k + ξ • run.d k) - ∇ (P.f i) (run.x k)) +
        (∇ (P.f i) (run.x k) - ∇ (run.model k) (run.x k)) := by
      rw [gradient_model_self]; abel
    have hlip := asm.grad_lip i (run.x k + ξ • run.d k) (asm.balls_subset k hxξ_ball)
      (run.x k) hx_mem.1
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hξ.1.le] at hlip
    have hlip' : ‖∇ (P.f i) (run.x k + ξ • run.d k) - ∇ (P.f i) (run.x k)‖ ≤
        asm.L * run.Δ k := by
      have hξd : ξ * ‖run.d k‖ ≤ run.Δ k := by nlinarith [hξ.2, norm_nonneg (run.d k), hd_le]
      exact hlip.trans ((mul_le_mul_of_nonneg_left hξd (asm.L_comp_pos i).le).trans
        (mul_le_mul_of_nonneg_right (asm.L_comp_le_L i) (run.Δ_pos k).le))
    have herr := (asm.grad_error k (run.x k) hx_mem).trans
      (mul_le_mul_of_nonneg_left (run.δ_le_Δ k) asm.κ_g_pos.le)
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  have hterm1 : |⟪∇ (P.f i) (run.x k + ξ • run.d k) - run.g k, run.d k⟫_ℝ| ≤
      (asm.L + asm.κ_g) * run.Δ k ^ 2 := by
    calc |⟪∇ (P.f i) (run.x k + ξ • run.d k) - run.g k, run.d k⟫_ℝ|
        ≤ ‖∇ (P.f i) (run.x k + ξ • run.d k) - run.g k‖ * ‖run.d k‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ((asm.L + asm.κ_g) * run.Δ k) * run.Δ k :=
          mul_le_mul hgrad_err hd_le (norm_nonneg _)
            (mul_nonneg (by linarith [asm.L_pos, asm.κ_g_pos]) (run.Δ_pos k).le)
      _ = (asm.L + asm.κ_g) * run.Δ k ^ 2 := by ring
  have hterm2 : |(1 / 2 : ℝ) * ⟪run.d k, run.H k (run.d k)⟫_ℝ| ≤
      (asm.κ_H / 2) * run.Δ k ^ 2 := by
    have hH_le : ‖run.H k‖ ≤ asm.κ_H := by linarith [lema_hessiana_limitada asm k]
    have hcs : |⟪run.d k, run.H k (run.d k)⟫_ℝ| ≤ asm.κ_H * run.Δ k ^ 2 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans
        ((mul_le_mul hd_le (mul_le_mul hH_le hd_le (norm_nonneg _)
          (by linarith [asm.one_lt_κ_H])) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (run.Δ_pos k).le).trans_eq (by ring)))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  have herr_abs : |run.model k (run.x k) - run.model k (run.x k + run.d k) +
      P.f i (run.x k + run.d k) - P.f i (run.x k)| ≤
      (asm.L + asm.κ_g + asm.κ_H / 2) * run.Δ k ^ 2 := by
    rw [hdiff_eq]
    exact (abs_sub _ _).trans (by linarith)
  have hf_le : P.f i (run.x k) - P.f i (run.x k + run.d k) ≤
      fmin P.f (run.x k) - fmin P.f (run.x k + run.d k) := by
    linarith [run.f_idx_eq_fmin k, fmin_le P.f (run.x k + run.d k) i]
  have hm_drop : asm.θ * run.π k * run.Δ k ≤
      run.model k (run.x k) - run.model k (run.x k + run.d k) := by
    have hmin_eq : min (run.π k / asm.κ_H) (min (run.Δ k) 1) = run.Δ k := by
      rw [min_eq_left hΔ_one, min_eq_right hΔ_κ]
    simpa only [hmin_eq] using model_drop_ge_κ_H asm hncrit
  have hρ_eq' : run.ρ k = (fmin P.f (run.x k) - fmin P.f (run.x k + run.d k)) /
      (run.model k (run.x k) - run.model k (run.x k + run.d k)) := by
    simpa only [LowderRun.model_def] using hρ_eq
  have h1mρ : 1 - run.ρ k ≤ asm.c₁ * run.Δ k / run.π k := by
    have hm_den : 0 < asm.θ * run.π k * run.Δ k :=
      mul_pos (mul_pos asm.θ_pos hπ_pos) (run.Δ_pos k)
    have hnum_le : (run.model k (run.x k) - run.model k (run.x k + run.d k)) -
        (fmin P.f (run.x k) - fmin P.f (run.x k + run.d k)) ≤
        (asm.L + asm.κ_g + asm.κ_H / 2) * run.Δ k ^ 2 :=
      (show _ ≤ run.model k (run.x k) - run.model k (run.x k + run.d k) +
          P.f i (run.x k + run.d k) - P.f i (run.x k) by linarith).trans
        ((le_abs_self _).trans herr_abs)
    calc 1 - run.ρ k
        = ((run.model k (run.x k) - run.model k (run.x k + run.d k)) -
            (fmin P.f (run.x k) - fmin P.f (run.x k + run.d k))) /
            (run.model k (run.x k) - run.model k (run.x k + run.d k)) := by
          rw [hρ_eq', one_sub_div hm_pos.ne']
      _ ≤ ((asm.L + asm.κ_g + asm.κ_H / 2) * run.Δ k ^ 2) /
            (run.model k (run.x k) - run.model k (run.x k + run.d k)) :=
          div_le_div_of_nonneg_right hnum_le hm_pos.le
      _ ≤ ((asm.L + asm.κ_g + asm.κ_H / 2) * run.Δ k ^ 2) / (asm.θ * run.π k * run.Δ k) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (by linarith [asm.L_pos, asm.κ_g_pos, asm.one_lt_κ_H]) (sq_nonneg _))
            hm_den hm_drop
      _ = asm.c₁ * run.Δ k / run.π k := by
          rw [asm.c₁_def]
          have hΔ_ne := (run.Δ_pos k).ne'; have hθ_ne := asm.θ_pos.ne'; have hπ_ne := hπ_pos.ne'
          field_simp
  have hc₁_le : asm.c₁ * run.Δ k / run.π k ≤ 1 - params.η₁ := by
    rw [div_le_iff₀ hπ_pos]
    exact (mul_le_mul_of_nonneg_left hΔ_c₁ asm.c₁_pos.le).trans_eq
      (mul_div_cancel₀ _ asm.c₁_pos.ne')
  rw [LowderRun.mem_succSetAll_iff]
  linarith

/-! ### Corollary 3.3: Uniform trust-region radius lower bounds -/

private lemma τ₁_mul_Δ_le_Δ_succ (run : LowderRun P params) (j : ℕ) :
    params.τ₁ * run.Δ j ≤ run.Δ (j + 1) := by
  have hΔj := (run.Δ_pos j).le
  have hτ₁_le_one : params.τ₁ ≤ 1 := params.τ₁_le_τ₂.trans params.τ₂_lt_one.le
  have hτ₁_le_τ₃ : params.τ₁ ≤ params.τ₃ := hτ₁_le_one.trans params.one_le_τ₃
  have hτ₁_le_τ₄ : params.τ₁ ≤ params.τ₄ := hτ₁_le_τ₃.trans params.τ₃_le_τ₄
  by_cases hcrit : run.δ j > params.β * run.π j
  · exact (run.step_criticality j hcrit).2.2.2.2.2.1
  · rcases noncrit_radii_cases run (not_lt.mp hcrit) with
      ⟨_, _, _, _, hΔ, _⟩ | ⟨_, ⟨_, _, hΔ⟩ | ⟨_, _, _, _, hΔ⟩ | ⟨_, _, _, hΔ⟩⟩
    · rw [hΔ]; exact mul_le_mul_of_nonneg_right hτ₁_le_τ₄ hΔj
    · rw [hΔ]
    · rw [hΔ]; exact mul_le_mul_of_nonneg_right hτ₁_le_τ₃ hΔj
    · rw [hΔ]; exact mul_le_of_le_one_left hΔj hτ₁_le_one

private lemma Δ_le_Δ_succ_of_succ (run : LowderRun P params) {j : ℕ}
    (hj : j ∈ run.succSetAll) : run.Δ j ≤ run.Δ (j + 1) := by
  have hΔj := (run.Δ_pos j).le
  have hncrit := isNonCrit_of_mem_succSetAll hj
  rw [LowderRun.mem_succSetAll_iff] at hj
  rcases noncrit_radii_cases run hncrit with
    ⟨_, _, _, _, hΔ, _⟩ | ⟨_, ⟨hρ1, _⟩ | ⟨_, _, _, _, hΔ⟩ | ⟨_, _, _, hΔ⟩⟩
  · rw [hΔ]; exact le_mul_of_one_le_left hΔj (params.one_le_τ₃.trans params.τ₃_le_τ₄)
  · exact absurd hρ1 (not_lt.mpr hj)
  · rw [hΔ]; exact le_mul_of_one_le_left hΔj params.one_le_τ₃
  · rw [hΔ]

/-- Sharp tail form of the trust-region radius lower bound starting from iteration `k₀`. -/
theorem corolario_Delta_min_from {run : LowderRun P params}
    (asm : LovoAssumptions P params run) {ε : ℝ} (_hε : 0 < ε) {k₀ k : ℕ}
    (hk₀ : k₀ ≤ k) (hπ : ∀ j, k₀ ≤ j → j < k → ε ≤ run.π j) :
    min (run.Δ k₀) (params.τ₁ * min (ε / asm.κ_H)
      (min ((1 - params.η₁) * ε / asm.c₁) (min (params.β * ε) 1))) ≤ run.Δ k := by
  let T : ℝ := min (ε / asm.κ_H) (min ((1 - params.η₁) * ε / asm.c₁) (min (params.β * ε) 1))
  have hT_κ : T ≤ ε / asm.κ_H := min_le_left _ _
  have hT_c₁ : T ≤ (1 - params.η₁) * ε / asm.c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hT_β : T ≤ params.β * ε :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hT_one : T ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  induction k, hk₀ using Nat.le_induction with
  | base => exact min_le_left _ _
  | succ j hj ih =>
      have hj_lt : j < j + 1 := Nat.lt_succ_self j
      have hπj : ε ≤ run.π j := hπ j hj hj_lt
      have ih' : min (run.Δ k₀) (params.τ₁ * T) ≤ run.Δ j :=
        ih fun m hm hmj ↦ hπ m hm (hmj.trans hj_lt)
      by_cases hcrit : run.δ j > params.β * run.π j
      · have hδ1 := (run.step_criticality j hcrit).2.2.2.2.1
        have hδ_gt : T < run.δ j := hT_β.trans_lt (by nlinarith [params.β_pos])
        have h1 : params.τ₁ * T ≤ run.δ (j + 1) := by
          rw [hδ1]; exact mul_le_mul_of_nonneg_left hδ_gt.le params.τ₁_pos.le
        exact (min_le_right _ _).trans (h1.trans (run.δ_le_Δ (j + 1)))
      · by_cases hΔj : run.Δ j ≤ T
        · have hκ_pos : 0 < asm.κ_H := by linarith [asm.one_lt_κ_H]
          have h1η₁_nonneg : 0 ≤ 1 - params.η₁ := sub_nonneg.mpr params.η₁_lt_one.le
          have hΔ_succ : j ∈ run.succSetAll := lema_Delta_sucesso asm <|
            le_min (hΔj.trans (hT_κ.trans (div_le_div_of_nonneg_right hπj hκ_pos.le)))
              (le_min (hΔj.trans (hT_c₁.trans (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hπj h1η₁_nonneg) asm.c₁_pos.le)))
              (le_min (hΔj.trans (hT_β.trans (mul_le_mul_of_nonneg_left hπj params.β_pos.le)))
                (hΔj.trans hT_one)))
          exact ih'.trans (Δ_le_Δ_succ_of_succ run hΔ_succ)
        · push Not at hΔj
          have h1 := mul_le_mul_of_nonneg_left hΔj.le params.τ₁_pos.le
          exact (min_le_right _ _).trans (h1.trans (τ₁_mul_Δ_le_Δ_succ run j))

/-- Prefix form of the trust-region radius lower bound: if `ε ≤ π_j` for all `j < k`, then
`asm.Δ_min ε ≤ Δ_k`. -/
theorem corolario_Delta_min_prefix {run : LowderRun P params}
    (asm : LovoAssumptions P params run) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hπ : ∀ j < k, ε ≤ run.π j) :
    asm.Δ_min ε ≤ run.Δ k := by
  rw [asm.Δ_min_def, ← run.Δ_zero]
  exact corolario_Delta_min_from asm hε (Nat.zero_le k) fun j _ hjk ↦ hπ j hjk

/-! ### Lemma 3.4 & Lemma 3.5: Convergence of the sample radius `δ_k` to zero -/

private lemma fmin_tendsto_sub_zero {run : LowderRun P params}
    (asm : LovoAssumptions P params run) :
    Tendsto (fun k ↦ fmin P.f (run.x k) - fmin P.f (run.x (k + 1))) atTop (𝓝 0) := by
  have hbdd : BddBelow (Set.range (fun k ↦ fmin P.f (run.x k))) :=
    ⟨asm.M_inf, fun _ ⟨k, hk⟩ ↦ hk ▸ asm.M_inf_le_fmin (run.x_mem k)⟩
  have ht := tendsto_atTop_ciInf (run.fmin_antitone asm) hbdd
  simpa only [Function.comp_def, sub_self] using ht.sub (ht.comp (tendsto_add_atTop_nat 1))

/-- If infinitely many iterations are successful, then `δ_k → 0` along successful iterations. -/
theorem lema_infinitos_sucessos {run : LowderRun P params}
    (asm : LovoAssumptions P params run) (_hinf : run.succSetAll.Infinite) :
    Tendsto run.δ (atTop ⊓ 𝓟 run.succSetAll) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let F : Filter ℕ := atTop ⊓ 𝓟 run.succSetAll
  have hη₁ : 0 < params.η₁ := lt_of_le_of_lt params.η_nonneg params.η_lt_η₁
  have hκ : 0 < asm.κ_H := by linarith [asm.one_lt_κ_H]
  let c : ℝ := params.η₁ * (asm.θ * (ε / params.β) * min ((ε / params.β) / asm.κ_H) (min ε 1))
  have hc_pos : 0 < c := mul_pos hη₁ (mul_pos (mul_pos asm.θ_pos (div_pos hε params.β_pos))
    (lt_min (div_pos (div_pos hε params.β_pos) hκ) (lt_min hε zero_lt_one)))
  have hdrop : ∀ᶠ k in F, fmin P.f (run.x k) - fmin P.f (run.x (k + 1)) < c :=
    ((Metric.tendsto_nhds.mp (fmin_tendsto_sub_zero asm)) c hc_pos).filter_mono inf_le_left
      |>.mono fun k hk ↦ by
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (run.fmin_antitone_step asm k))]
          at hk
  filter_upwards [hdrop, Filter.mem_inf_of_right (Filter.mem_principal_self run.succSetAll)]
    with k hk_lt hk_succ
  have hδ_lt : run.δ k < ε := by
    by_contra hle; push Not at hle
    have hncrit := isNonCrit_of_mem_succSetAll hk_succ
    have hπ_ge : ε / params.β ≤ run.π k := by
      rw [LowderRun.isNonCrit_def] at hncrit
      exact (div_le_iff₀ params.β_pos).mpr (by linarith)
    have hc_le := fmin_step_drop_lower asm hncrit (run.succSetAll_subset_accSet hk_succ)
      hη₁.le hk_succ (div_pos hε params.β_pos).le hπ_ge hε.le (hle.trans (run.δ_le_Δ k))
    linarith
  rwa [Real.dist_eq, sub_zero, abs_of_pos (run.δ_pos k)]

private lemma Γ_le_Γ_max_add_one (run : LowderRun P params) (k : ℕ) :
    run.Γ k ≤ params.Γ_max + 1 := by
  induction k with
  | zero => rw [run.Γ_zero]; exact Nat.zero_le _
  | succ k ih =>
      by_cases hcrit : run.δ k > params.β * run.π k
      · rw [(run.step_criticality k hcrit).2.2.2.2.2.2.2]; exact ih
      · have hmid : run.Γ_mid k ≤ params.Γ_max + 1 := by
          rw [LowderRun.Γ_mid_def]; split_ifs <;> [exact Nat.zero_le _; exact ih]
        rcases noncrit_radii_cases run (not_lt.mp hcrit) with
          ⟨hΓm, _, _, _, _, hΓ⟩ | ⟨hΓ, _⟩
        · rw [hΓ]; exact Nat.succ_le_succ hΓm
        · rw [hΓ]; exact hmid

private lemma step_not_succSetAll (run : LowderRun P params) {j : ℕ}
    (hj : j ∉ run.succSetAll) :
    (run.δ (j + 1) = params.τ₄ * run.δ j ∧ run.Γ (j + 1) = run.Γ j + 1) ∨
      (run.δ (j + 1) = params.τ₁ * run.δ j ∧ run.Γ (j + 1) = run.Γ j) := by
  rw [LowderRun.mem_succSetAll_iff, not_le] at hj
  by_cases hcrit : run.δ j > params.β * run.π j
  · have hs := run.step_criticality j hcrit
    exact Or.inr ⟨hs.2.2.2.2.1, hs.2.2.2.2.2.2.2⟩
  · have hmid : run.Γ_mid j = run.Γ j := by
      rw [LowderRun.Γ_mid_def]
      exact ite_eq_right_iff.mpr fun h ↦ absurd hj (not_lt.mpr h)
    rcases noncrit_radii_cases run (not_lt.mp hcrit) with
      ⟨_, _, _, hδ, _, hΓ⟩ | ⟨hΓ, ⟨_, hδ, _⟩ | ⟨hρ1, _⟩ | ⟨hρ1, _⟩⟩
    · exact Or.inl ⟨hδ, hΓ.trans (congrArg (· + 1) hmid)⟩
    · exact Or.inr ⟨hδ, hΓ.trans hmid⟩
    · exact absurd hρ1 (not_le.mpr hj)
    · exact absurd hρ1 (not_le.mpr hj)

private lemma δ_eq_of_no_succ (run : LowderRun P params) {a k : ℕ} (hak : a ≤ k)
    (hno : ∀ j, a ≤ j → j < k → j ∉ run.succSetAll) :
    run.Γ a ≤ run.Γ k ∧ run.Γ k - run.Γ a ≤ k - a ∧
      run.δ k = params.τ₄ ^ (run.Γ k - run.Γ a) *
        params.τ₁ ^ ((k - a) - (run.Γ k - run.Γ a)) * run.δ a := by
  induction k, hak using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
      obtain ⟨hΓ_le, _, hδ_eq⟩ := ih fun m hm hmj ↦ hno m hm (hmj.trans (Nat.lt_succ_self j))
      rcases step_not_succSetAll run (hno j hj (Nat.lt_succ_self j)) with
        ⟨hδ1, hΓ1⟩ | ⟨hδ1, hΓ1⟩
      · have hΓ_sub : run.Γ (j + 1) - run.Γ a = (run.Γ j - run.Γ a) + 1 := by omega
        have hrem : (j + 1 - a) - ((run.Γ j - run.Γ a) + 1) =
            (j - a) - (run.Γ j - run.Γ a) := by omega
        refine ⟨hΓ1 ▸ hΓ_le.trans (Nat.le_succ _), by omega, ?_⟩
        rw [hδ1, hδ_eq, hΓ_sub, hrem, pow_succ']; ring
      · have hΓ_sub : run.Γ (j + 1) - run.Γ a = run.Γ j - run.Γ a := by omega
        have hrem : (j + 1 - a) - (run.Γ j - run.Γ a) =
            ((j - a) - (run.Γ j - run.Γ a)) + 1 := by omega
        refine ⟨hΓ1 ▸ hΓ_le, by omega, ?_⟩
        rw [hδ1, hδ_eq, hΓ_sub, hrem, pow_succ']; ring

private lemma δ_succ_le_τ₄_mul_δ (run : LowderRun P params) (j : ℕ) :
    run.δ (j + 1) ≤ params.τ₄ * run.δ j := by
  have hδj := (run.δ_pos j).le
  have hτ₁_le_τ₄ : params.τ₁ ≤ params.τ₄ :=
    params.τ₁_le_τ₂.trans (params.τ₂_lt_one.le.trans (params.one_le_τ₃.trans params.τ₃_le_τ₄))
  have h1_le_τ₄ : 1 ≤ params.τ₄ := params.one_le_τ₃.trans params.τ₃_le_τ₄
  by_cases hcrit : run.δ j > params.β * run.π j
  · rw [(run.step_criticality j hcrit).2.2.2.2.1]
    exact mul_le_mul_of_nonneg_right hτ₁_le_τ₄ hδj
  · rcases noncrit_radii_cases run (not_lt.mp hcrit) with
      ⟨_, _, _, hδ, _, _⟩ | ⟨_, ⟨_, hδ, _⟩ | ⟨_, _, _, hδ, _⟩ | ⟨_, _, hδ, _⟩⟩
    · rw [hδ]
    · rw [hδ]; exact mul_le_mul_of_nonneg_right hτ₁_le_τ₄ hδj
    · rw [hδ]; exact mul_le_mul_of_nonneg_right params.τ₃_le_τ₄ hδj
    · rw [hδ]; exact le_mul_of_one_le_left hδj h1_le_τ₄

/-- Global convergence of the sample-region radius: `δ_k → 0` as `k → ∞`. -/
theorem lema_delta_converge_zero {run : LowderRun P params}
    (asm : LovoAssumptions P params run) :
    Tendsto run.δ atTop (𝓝 0) := by
  classical
  have hτ₁_pos : 0 < params.τ₁ := params.τ₁_pos
  have hτ₁_lt_one : params.τ₁ < 1 := params.τ₁_le_τ₂.trans_lt params.τ₂_lt_one
  have h1_le_τ₄ : 1 ≤ params.τ₄ := params.one_le_τ₃.trans params.τ₃_le_τ₄
  by_cases hinf : run.succSetAll.Infinite
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := params.τ₄ ^ (params.Γ_max + 2)
    have hC_ge_one : 1 ≤ C := one_le_pow₀ h1_le_τ₄
    have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge_one
    have ht := (Metric.tendsto_nhds.mp (lema_infinitos_sucessos asm hinf)) (ε / C)
      (div_pos hε hC_pos)
    rw [Filter.eventually_inf_principal] at ht
    obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp ht
    obtain ⟨l₀, hl₀_succ, hl₀_ge⟩ := hinf.exists_gt L
    refine Filter.eventually_atTop.mpr ⟨l₀, fun k hk ↦ ?_⟩
    let S : Finset ℕ := (Finset.range (k + 1)).filter (· ∈ run.succSetAll)
    have hl₀_mem : l₀ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hl₀_succ⟩
    have hS_ne : S.Nonempty := ⟨l₀, hl₀_mem⟩
    let l := S.max' hS_ne
    have hl_mem : l ∈ S := Finset.max'_mem S hS_ne
    have hl_succ : l ∈ run.succSetAll := (Finset.mem_filter.mp hl_mem).2
    have hl_le_k : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl_mem).1)
    have hl_δ : run.δ l < ε / C := by
      have hdist := hL l (hl₀_ge.le.trans (Finset.le_max' S l₀ hl₀_mem)) hl_succ
      rwa [Real.dist_eq, sub_zero, abs_of_pos (run.δ_pos l)] at hdist
    have hδk_lt : run.δ k < ε := by
      rcases eq_or_lt_of_le hl_le_k with hl_eq | hl_lt_k
      · rw [← hl_eq]
        exact hl_δ.trans_le (div_le_self hε.le hC_ge_one)
      · have hno : ∀ j, l + 1 ≤ j → j < k → j ∉ run.succSetAll := fun j hlj hjk hj_succ ↦ by
          have hj_le_l := Finset.le_max' S j
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjk.le), hj_succ⟩)
          omega
        obtain ⟨_, _, hδ_eq⟩ := δ_eq_of_no_succ run hl_lt_k hno
        have hτ₁_pow : params.τ₁ ^ ((k - (l + 1)) - (run.Γ k - run.Γ (l + 1))) ≤ 1 :=
          pow_le_one₀ hτ₁_pos.le hτ₁_lt_one.le
        have hτ₄_pow : params.τ₄ ^ (run.Γ k - run.Γ (l + 1)) ≤ params.τ₄ ^ (params.Γ_max + 1) :=
          pow_le_pow_right₀ h1_le_τ₄ ((Nat.sub_le _ _).trans (Γ_le_Γ_max_add_one run k))
        calc run.δ k
            = params.τ₄ ^ (run.Γ k - run.Γ (l + 1)) *
                params.τ₁ ^ ((k - (l + 1)) - (run.Γ k - run.Γ (l + 1))) * run.δ (l + 1) := hδ_eq
          _ ≤ params.τ₄ ^ (params.Γ_max + 1) * 1 * (params.τ₄ * run.δ l) :=
              mul_le_mul (mul_le_mul hτ₄_pow hτ₁_pow (pow_nonneg hτ₁_pos.le _)
                (pow_nonneg (zero_le_one.trans h1_le_τ₄) _)) (δ_succ_le_τ₄_mul_δ run l)
                (run.δ_pos _).le
                (mul_nonneg (pow_nonneg (zero_le_one.trans h1_le_τ₄) _) zero_le_one)
          _ = C * run.δ l := by dsimp only [C]; rw [mul_one, pow_succ']; ring
          _ < C * (ε / C) := mul_lt_mul_of_pos_left hl_δ hC_pos
          _ = ε := mul_div_cancel₀ _ hC_pos.ne'
    rwa [Real.dist_eq, sub_zero, abs_of_pos (run.δ_pos k)]
  · rw [Set.not_infinite] at hinf
    obtain ⟨a, ha⟩ : ∃ a : ℕ, ∀ j, a ≤ j → j ∉ run.succSetAll := by
      rcases hinf.bddAbove with ⟨m, hm⟩
      exact ⟨m + 1, fun j hj hjm ↦ absurd (hm hjm) (not_le.mpr hj)⟩
    let M : ℝ := params.τ₄ ^ (params.Γ_max + 1) * run.δ a
    have hupper : ∀ᶠ k in atTop, run.δ k ≤ M * params.τ₁ ^ (k - a - (params.Γ_max + 1)) := by
      refine Filter.eventually_atTop.mpr ⟨a + (params.Γ_max + 1), fun k hk ↦ ?_⟩
      obtain ⟨_, _, hδ_eq⟩ := δ_eq_of_no_succ run ((Nat.le_add_right a _).trans hk)
        fun j hj _ ↦ ha j hj
      have hΓ_diff : run.Γ k - run.Γ a ≤ params.Γ_max + 1 :=
        (Nat.sub_le _ _).trans (Γ_le_Γ_max_add_one run k)
      have hτ₄_pow := pow_le_pow_right₀ h1_le_τ₄ hΓ_diff
      have hτ₁_pow := pow_le_pow_of_le_one hτ₁_pos.le hτ₁_lt_one.le
        (Nat.sub_le_sub_left hΓ_diff (k - a))
      calc run.δ k
          = params.τ₄ ^ (run.Γ k - run.Γ a) *
              params.τ₁ ^ ((k - a) - (run.Γ k - run.Γ a)) * run.δ a := hδ_eq
        _ ≤ params.τ₄ ^ (params.Γ_max + 1) * params.τ₁ ^ (k - a - (params.Γ_max + 1)) * run.δ a :=
            mul_le_mul (mul_le_mul hτ₄_pow hτ₁_pow (pow_nonneg hτ₁_pos.le _)
              (pow_nonneg (zero_le_one.trans h1_le_τ₄) _)) le_rfl (run.δ_pos a).le
              (mul_nonneg (pow_nonneg (zero_le_one.trans h1_le_τ₄) _) (pow_nonneg hτ₁_pos.le _))
        _ = M * params.τ₁ ^ (k - a - (params.Γ_max + 1)) := by dsimp only [M]; ring
    have ht_pow : Tendsto (fun k ↦ M * params.τ₁ ^ (k - a - (params.Γ_max + 1))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k : ℕ ↦ k - a - (params.Γ_max + 1)) atTop atTop :=
        (tendsto_sub_atTop_nat (params.Γ_max + 1)).comp (tendsto_sub_atTop_nat a)
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hτ₁_pos.le hτ₁_lt_one).comp hsub
      simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_pow
      (Filter.Eventually.of_forall fun k ↦ (run.δ_pos k).le) hupper

/-! ### Lemma 3.6 & Corollary 3.7: Subsequence and `liminf` convergence of `π_k` -/

private lemma frequently_pi_lt {run : LowderRun P params}
    (asm : LovoAssumptions P params run) {ε : ℝ} (hε : 0 < ε) (k₀ : ℕ) :
    ∃ k ≥ k₀, run.π k < ε := by
  by_contra hcon; push Not at hcon
  have hπ : ∀ k ≥ k₀, ε ≤ run.π k := hcon
  let Δ_low : ℝ := min (run.Δ k₀) (params.τ₁ * min (ε / asm.κ_H)
    (min ((1 - params.η₁) * ε / asm.c₁) (min (params.β * ε) 1)))
  have hκ : 0 < asm.κ_H := by linarith [asm.one_lt_κ_H]
  have hη₁ : 0 < params.η₁ := lt_of_le_of_lt params.η_nonneg params.η_lt_η₁
  have hΔ_low_pos : 0 < Δ_low := lt_min (run.Δ_pos k₀) (mul_pos params.τ₁_pos
    (lt_min (div_pos hε hκ) (lt_min (div_pos (mul_pos (sub_pos.mpr params.η₁_lt_one) hε)
      asm.c₁_pos) (lt_min (mul_pos params.β_pos hε) zero_lt_one))))
  have hΔ_ge : ∀ k ≥ k₀, Δ_low ≤ run.Δ k := fun k hk ↦
    corolario_Delta_min_from asm hε hk fun j hj _ ↦ hπ j hj
  let c : ℝ := params.η₁ * (asm.θ * ε * min (ε / asm.κ_H) (min Δ_low 1))
  have hc_pos : 0 < c := mul_pos hη₁ (mul_pos (mul_pos asm.θ_pos hε)
    (lt_min (div_pos hε hκ) (lt_min hΔ_low_pos zero_lt_one)))
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (fmin_tendsto_sub_zero asm)) c hc_pos)
  obtain ⟨k₂, hk₂⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (lema_delta_converge_zero asm)) (params.β * ε)
      (mul_pos params.β_pos hε))
  let a : ℕ := max k₀ (max k₁ k₂)
  have hno_succ : ∀ j ≥ a, j ∉ run.succSetAll := fun j hj hj_succ ↦ by
    have hj0 : k₀ ≤ j := (le_max_left _ _).trans hj
    have hlt := hk₁ j (((le_max_left _ _).trans (le_max_right _ _)).trans hj)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (run.fmin_antitone_step asm j))]
      at hlt
    have hc_le := fmin_step_drop_lower asm (isNonCrit_of_mem_succSetAll hj_succ)
      (run.succSetAll_subset_accSet hj_succ) hη₁.le hj_succ hε.le (hπ j hj0) hΔ_low_pos.le
      (hΔ_ge j hj0)
    linarith
  have hratio : ∀ j ≥ a, run.Δ (j + 1) * run.δ j = run.Δ j * run.δ (j + 1) := fun j hj ↦ by
    have hj0 : k₀ ≤ j := (le_max_left _ _).trans hj
    have hδ_lt := hk₂ j (((le_max_right _ _).trans (le_max_right _ _)).trans hj)
    rw [Real.dist_eq, sub_zero, abs_of_pos (run.δ_pos j)] at hδ_lt
    have hncrit : run.isNonCrit j := by
      rw [LowderRun.isNonCrit_def]
      exact hδ_lt.le.trans (mul_le_mul_of_nonneg_left (hπ j hj0) params.β_pos.le)
    have hnot_succ : run.ρ j < params.η₁ := by
      simpa only [LowderRun.mem_succSetAll_iff, not_le] using hno_succ j hj
    rcases noncrit_radii_cases run hncrit with
      ⟨_, _, _, hδ, hΔ, _⟩ | ⟨_, ⟨_, hδ, hΔ⟩ | ⟨hρ1, _⟩ | ⟨hρ1, _⟩⟩
    · rw [hδ, hΔ]; ring
    · rw [hδ, hΔ]; ring
    · exact absurd hρ1 (not_le.mpr hnot_succ)
    · exact absurd hρ1 (not_le.mpr hnot_succ)
  have hΔ_eq : ∀ k ≥ a, run.Δ k = (run.Δ a / run.δ a) * run.δ k := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => rw [div_mul_cancel₀ _ (run.δ_pos a).ne']
    | succ j hj ih =>
        have h1 := hratio j hj; have hδj_ne := (run.δ_pos j).ne'; have hδa_ne := (run.δ_pos a).ne'
        calc run.Δ (j + 1)
            = (run.Δ (j + 1) * run.δ j) / run.δ j := (mul_div_cancel_right₀ _ hδj_ne).symm
          _ = (run.Δ j * run.δ (j + 1)) / run.δ j := by rw [h1]
          _ = (((run.Δ a / run.δ a) * run.δ j) * run.δ (j + 1)) / run.δ j := by rw [ih]
          _ = (run.Δ a / run.δ a) * run.δ (j + 1) := by field_simp
  have hΔ_tend : Tendsto (fun k ↦ (run.Δ a / run.δ a) * run.δ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (lema_delta_converge_zero asm)
  obtain ⟨k₃, hk₃⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hΔ_tend) (Δ_low / 2) (half_pos hΔ_low_pos))
  let m := max a k₃
  have hlt := hk₃ m (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (div_nonneg (run.Δ_pos a).le
    (run.δ_pos a).le) (run.δ_pos m).le), ← hΔ_eq m (le_max_left _ _)] at hlt
  linarith [hΔ_ge m ((le_max_left _ _).trans (le_max_left _ _))]

private lemma liminf_eq_zero_of_nonneg_of_subseq {u : ℕ → ℝ} {S : Set ℕ} {φ : ℕ → ℕ}
    (hu : ∀ k, 0 ≤ u k) (hφ : StrictMono φ) (hmem : ∀ m, φ m ∈ S)
    (hlim : Tendsto (u ∘ φ) atTop (𝓝 0)) :
    liminf u (atTop ⊓ 𝓟 S) = 0 := by
  let F : Filter ℕ := atTop ⊓ 𝓟 S
  have hφ_tend : Tendsto φ atTop F :=
    tendsto_inf.mpr ⟨hφ.tendsto_atTop, tendsto_principal.mpr (Eventually.of_forall hmem)⟩
  have hu' : ∀ k, u k ≥ 0 := hu
  have hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ k in F, u k ≤ ε := fun ε hε ↦ by
    have hev : ∀ᶠ m in atTop, u (φ m) ≤ ε :=
      ((Metric.tendsto_nhds.mp hlim) ε hε).mono fun m hm ↦ by
        rw [Real.dist_eq, sub_zero] at hm
        change |u (φ m)| < ε at hm
        rw [abs_of_nonneg (hu (φ m))] at hm
        exact hm.le
    exact hφ_tend.frequently hev.frequently
  have hcobdd : IsCoboundedUnder (· ≥ ·) F u :=
    IsCoboundedUnder.of_frequently_le (hfreq 1 zero_lt_one)
  have hbdd : IsBoundedUnder (· ≥ ·) F u := ⟨0, eventually_map.mpr (Eventually.of_forall hu')⟩
  have h0_le : 0 ≤ liminf u F := le_liminf_of_le hcobdd (Eventually.of_forall hu')
  have h_le_pos : ∀ ε : ℝ, 0 < ε → liminf u F ≤ ε := fun ε hε ↦
    liminf_le_of_frequently_le (hfreq ε hε) hbdd
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by simpa using h_le_pos ε hε) h0_le

/-- Existence of a subsequence along which the model stationarity measure `π_k` converges to
zero. -/
theorem lema_pi_sub_converge_zero {run : LowderRun P params}
    (asm : LovoAssumptions P params run) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (run.π ∘ φ) atTop (𝓝 0) := by
  have hex : ∀ m k₀ : ℕ, ∃ k ≥ k₀, run.π k < 1 / ((m : ℝ) + 1) := fun m k₀ ↦
    frequently_pi_lt asm (by positivity) k₀
  let step : ℕ → ℕ := Nat.rec (Classical.choose (hex 0 0))
    fun k prev ↦ Classical.choose (hex (k + 1) (prev + 1))
  have hstep_mono : ∀ m, step m < step (m + 1) := fun m ↦
    (Classical.choose_spec (hex (m + 1) (step m + 1))).1
  have hstep_lt : ∀ m, run.π (step m) < 1 / ((m : ℝ) + 1) := fun m ↦ by
    cases m with
    | zero => exact (Classical.choose_spec (hex 0 0)).2
    | succ k => exact (Classical.choose_spec (hex (k + 1) (step k + 1))).2
  refine ⟨step, strictMono_nat_of_lt_succ hstep_mono, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun m ↦ run.π_nonneg (step m))
    (fun m ↦ (hstep_lt m).le)

/-- `liminf_{k → ∞} π_k = 0`. -/
theorem liminf_pi_eq_zero {run : LowderRun P params}
    (asm : LovoAssumptions P params run) :
    liminf run.π atTop = 0 := by
  obtain ⟨φ, hφ, hlim⟩ := lema_pi_sub_converge_zero asm
  simpa only [principal_univ, inf_top_eq] using
    liminf_eq_zero_of_nonneg_of_subseq run.π_nonneg hφ (fun _ ↦ Set.mem_univ _) hlim

/-- Pigeonhole refinement: some active index `i` is selected infinitely often and admits a
subsequence along which `π_k → 0`. -/
theorem corolario_pi_sub_converge_zero {run : LowderRun P params}
    (asm : LovoAssumptions P params run) :
    ∃ i : Fin r, (run.indexSubseq i).Infinite ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ m, φ m ∈ run.indexSubseq i) ∧
        Tendsto (run.π ∘ φ) atTop (𝓝 0)) := by
  obtain ⟨φ, hφ, hlim⟩ := lema_pi_sub_converge_zero asm
  obtain ⟨i, hi_inf⟩ := Finite.exists_infinite_fiber (fun m ↦ run.idx (φ m))
  let S : Set ℕ := (fun m ↦ run.idx (φ m)) ⁻¹' {i}
  have hS_inf : S.Infinite := Set.infinite_coe_iff.mp hi_inf
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hS_inf.exists_gt 0))
    fun _ prev ↦ Classical.choose (hS_inf.exists_gt prev)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
    (Classical.choose_spec (hS_inf.exists_gt (ψ m))).2
  have hψ_mem : ∀ m, ψ m ∈ S := fun m ↦ by
    cases m with
    | zero => exact (Classical.choose_spec (hS_inf.exists_gt 0)).1
    | succ k => exact (Classical.choose_spec (hS_inf.exists_gt (ψ k))).1
  let φ' : ℕ → ℕ := φ ∘ ψ
  have hφ'_mono : StrictMono φ' := hφ.comp hψ_mono
  have hφ'_mem : ∀ m, φ' m ∈ run.indexSubseq i := fun m ↦ hψ_mem m
  exact ⟨i, Set.infinite_of_injective_forall_mem hφ'_mono.injective hφ'_mem,
    φ', hφ'_mono, hφ'_mem, hlim.comp hψ_mono.tendsto_atTop⟩

/-- `liminf` form on an infinitely active index subsequence: some `i` is active infinitely often
with `liminf_{k ∈ J(i)} π_k = 0`. -/
theorem exists_indexSubseq_liminf_pi_eq_zero {run : LowderRun P params}
    (asm : LovoAssumptions P params run) :
    ∃ i : Fin r, (run.indexSubseq i).Infinite ∧
      liminf run.π (atTop ⊓ 𝓟 (run.indexSubseq i)) = 0 := by
  obtain ⟨i, hi_inf, φ, hφ, hmem, hlim⟩ := corolario_pi_sub_converge_zero asm
  exact ⟨i, hi_inf, liminf_eq_zero_of_nonneg_of_subseq run.π_nonneg hφ hmem hlim⟩

/-! ### Relation between `π_k` and `π_k^f`, and Theorem 3.9(i), (iii) -/

/-- The discrepancy between model stationarity `π_k` and component-objective stationarity `π_k^f`
is bounded by `κ_g * δ_k`. -/
theorem abs_pi_sub_piF_le {run : LowderRun P params}
    (asm : LovoAssumptions P params run) (k : ℕ) :
    |run.π k - run.πf k| ≤ asm.κ_g * run.δ k := by
  rw [LowderRun.π_def, LowderRun.πf_def]
  have herr := asm.grad_error k (run.x k) (x_mem_X_inter_closedBall asm k)
  rw [gradient_model_self, norm_sub_rev] at herr
  exact (abs_modelStat_sub_le P.Ω (run.x k) (run.g k) _).trans herr

/-- First-order stationarity convergence for the component objective measure `π_k^f` (valid for
all `η ≥ 0`), both globally and along an infinitely active index subsequence. -/
theorem teorema_principal_part1 {run : LowderRun P params}
    (asm : LovoAssumptions P params run) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (run.πf ∘ φ) atTop (𝓝 0)) ∧
    liminf run.πf atTop = 0 ∧
    (∃ i : Fin r, (run.indexSubseq i).Infinite ∧
      (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (∀ m, ψ m ∈ run.indexSubseq i) ∧
        Tendsto (run.πf ∘ ψ) atTop (𝓝 0)) ∧
      liminf run.πf (atTop ⊓ 𝓟 (run.indexSubseq i)) = 0) := by
  obtain ⟨i, hi_inf, ψ, hψ, hmem, hlim_π⟩ := corolario_pi_sub_converge_zero asm
  have hlim_δ : Tendsto (fun m ↦ asm.κ_g * run.δ (ψ m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul ((lema_delta_converge_zero asm).comp hψ.tendsto_atTop)
  have hlim_upper : Tendsto (fun m ↦ run.π (ψ m) + asm.κ_g * run.δ (ψ m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_zero] using hlim_π.add hlim_δ
  have hle_upper : ∀ m, run.πf (ψ m) ≤ run.π (ψ m) + asm.κ_g * run.δ (ψ m) := fun m ↦ by
    linarith [(abs_le.mp (abs_pi_sub_piF_le asm (ψ m))).1]
  have hlim_πf : Tendsto (run.πf ∘ ψ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_upper
      (fun m ↦ run.πf_nonneg (ψ m)) hle_upper
  have hliminf_all : liminf run.πf atTop = 0 := by
    simpa only [principal_univ, inf_top_eq] using
      liminf_eq_zero_of_nonneg_of_subseq run.πf_nonneg hψ (fun _ ↦ Set.mem_univ _) hlim_πf
  exact ⟨⟨ψ, hψ, hlim_πf⟩, hliminf_all, ⟨i, hi_inf, ⟨ψ, hψ, hmem, hlim_πf⟩,
    liminf_eq_zero_of_nonneg_of_subseq run.πf_nonneg hψ hmem hlim_πf⟩⟩

private lemma mem_closed_of_mapClusterPt {F : Filter ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsClosed S) {xStar : EuclideanSpace ℝ (Fin n)} {u : ℕ → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ k, u k ∈ S) (hx : MapClusterPt xStar F u) :
    xStar ∈ S := by
  have hcl : xStar ∈ closure S := by
    rw [mem_closure_iff_nhds]
    intro U hU
    have hmem : U ∩ S ∈ 𝓝 xStar ⊓ map u F :=
      inter_mem (mem_inf_of_left hU)
        (mem_inf_of_right (mem_map.mpr (Eventually.of_forall hu)))
    obtain ⟨y, hyU, hyS⟩ := Filter.nonempty_of_mem (hf := hx) hmem
    exact ⟨y, hyU, hyS⟩
  rwa [hS.closure_eq] at hcl

/-- Any cluster point of the subsequence of iterates where index `i` is active lies in the
feasible set `Ω` and keeps index `i` active. -/
theorem teorema_principal_part3 {run : LowderRun P params}
    (asm : LovoAssumptions P params run) {i : Fin r}
    (_hinf : (run.indexSubseq i).Infinite) {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : MapClusterPt xStar (atTop ⊓ 𝓟 (run.indexSubseq i)) run.x) :
    xStar ∈ P.Ω ∧ i ∈ Imin P.f xStar := by
  refine ⟨mem_closed_of_mapClusterPt P.Ω_closed run.x_mem hx, ?_⟩
  let F : Filter ℕ := atTop ⊓ 𝓟 (run.indexSubseq i)
  let G : Filter (EuclideanSpace ℝ (Fin n)) := 𝓝 xStar ⊓ map run.x F
  have hG_ne : G.NeBot := hx
  have hcont : ∀ j : Fin r, Continuous (P.f j) := fun j ↦ (asm.f_contDiff j).continuous
  have hle_j : ∀ j : Fin r, P.f i xStar ≤ P.f j xStar := fun j ↦ by
    have hti : Tendsto (P.f i) G (𝓝 (P.f i xStar)) :=
      (hcont i).continuousAt.tendsto.mono_left inf_le_left
    have htj : Tendsto (P.f j) G (𝓝 (P.f j xStar)) :=
      (hcont j).continuousAt.tendsto.mono_left inf_le_left
    have hev : ∀ᶠ y in G, P.f i y ≤ P.f j y := by
      have hF_ev : ∀ᶠ k in F, P.f i (run.x k) ≤ P.f j (run.x k) := by
        filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self (run.indexSubseq i))]
          with k hk
        rw [LowderRun.mem_indexSubseq_iff] at hk
        rw [← hk, run.f_idx_eq_fmin k]
        exact fmin_le P.f (run.x k) j
      exact Filter.Eventually.filter_mono inf_le_right (Filter.mem_map.mpr hF_ev)
    exact le_of_tendsto_of_tendsto hti htj hev
  exact (mem_Imin_iff).mpr (le_antisymm (fmin_le_of_forall hle_j) (fmin_le P.f xStar i))

/-- Sequential version of the active-index cluster theorem along a subsequence in `J(i)`. -/
theorem teorema_principal_part3_subseq {run : LowderRun P params}
    (asm : LovoAssumptions P params run) {i : Fin r}
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hmem : ∀ m, φ m ∈ run.indexSubseq i)
    (hx : Tendsto (run.x ∘ φ) atTop (𝓝 xStar)) :
    xStar ∈ P.Ω ∧ i ∈ Imin P.f xStar := by
  have hinf := Set.infinite_of_injective_forall_mem hφ.injective hmem
  have hφ_tend : Tendsto φ atTop (atTop ⊓ 𝓟 (run.indexSubseq i)) :=
    tendsto_inf.mpr ⟨hφ.tendsto_atTop, tendsto_principal.mpr (Eventually.of_forall hmem)⟩
  have hcl : MapClusterPt xStar (atTop ⊓ 𝓟 (run.indexSubseq i)) run.x :=
    Filter.NeBot.mono inferInstance
      (le_inf hx ((map_mono hφ_tend).trans_eq map_map.symm))
  exact teorema_principal_part3 asm hinf hcl

/-! ### Corollaries 3.11 and 3.12: Weak criticality of accumulation and limit points -/

private lemma continuous_gradient_f {run : LowderRun P params}
    (asm : LovoAssumptions P params run) (i : Fin r) :
    Continuous (fun x ↦ ∇ (P.f i) x) := by
  have hfd : Continuous (fderiv ℝ (P.f i)) := (asm.f_contDiff i).continuous_fderiv one_ne_zero
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hfd

private lemma min_sum_le_sum_min {ι : Type*} (s : Finset ι) {A : ℝ} (hA : 0 ≤ A)
    {f : ι → ℝ} (hf : ∀ j ∈ s, 0 ≤ f j) :
    min A (∑ j ∈ s, f j) ≤ ∑ j ∈ s, min A (f j) := by
  by_cases hex : ∃ j ∈ s, A ≤ f j
  · obtain ⟨j, hj, hAj⟩ := hex
    calc min A (∑ m ∈ s, f m) ≤ A := min_le_left _ _
      _ = min A (f j) := (min_eq_left hAj).symm
      _ ≤ ∑ m ∈ s, min A (f m) :=
          Finset.single_le_sum (fun m hm ↦ le_min hA (hf m hm)) hj
  · push Not at hex
    rw [Finset.sum_congr rfl fun j hj ↦ min_eq_right (hex j hj).le]
    exact min_le_right _ _

private lemma norm_sub_le_sum_Ico {E : Type*} [NormedAddCommGroup E] (u : ℕ → E)
    {a b : ℕ} (hab : a ≤ b) :
    ‖u b - u a‖ ≤ ∑ j ∈ Finset.Ico a b, ‖u (j + 1) - u j‖ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
      rw [Finset.sum_Ico_succ_top hj]
      have htri : ‖u (j + 1) - u a‖ ≤ ‖u (j + 1) - u j‖ + ‖u j - u a‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (u (j + 1) - u j) (u j - u a)
      linarith

private lemma sum_Ico_sub_fmin {run : LowderRun P params} {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (fmin P.f (run.x j) - fmin P.f (run.x (j + 1))) =
      fmin P.f (run.x a) - fmin P.f (run.x b) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ j hj ih => rw [Finset.sum_Ico_succ_top hj, ih]; ring

/-- Every accumulation point of `{x_k}` when `η > 0` is weakly critical for the LOVO problem. -/
theorem corollary_weak1 {run : LowderRun P params}
    (asm : LovoAssumptions P params run) (hη : 0 < params.η)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : MapClusterPt xStar atTop run.x) :
    IsWeaklyCritical P xStar := by
  classical
  have hx_mem : xStar ∈ P.Ω := mem_closed_of_mapClusterPt P.Ω_closed run.x_mem hx
  by_contra hnot_wc
  rw [isWeaklyCritical_def] at hnot_wc; push Not at hnot_wc
  have hstat_pos : ∀ i ∈ Imin P.f xStar, 0 < modelStat P.Ω xStar (∇ (P.f i) xStar) :=
    fun i hi ↦ lt_of_le_of_ne (modelStat_nonneg _ _ _) (Ne.symm (hnot_wc hx_mem i hi))
  let S_min : Finset (Fin r) := Finset.univ.filter (· ∈ Imin P.f xStar)
  have hS_min_ne : S_min.Nonempty :=
    let ⟨i₀, hi₀⟩ := Imin_nonempty P.f xStar; ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let m_stat : ℝ := S_min.inf' hS_min_ne fun i ↦ modelStat P.Ω xStar (∇ (P.f i) xStar)
  have hm_pos : 0 < m_stat := (Finset.lt_inf'_iff hS_min_ne).mpr fun i hi ↦
    hstat_pos i (Finset.mem_filter.mp hi).2
  let ε : ℝ := m_stat / 2
  have hε : 0 < ε := half_pos hm_pos
  have hrad : ∀ i : Fin r, ∃ ri : ℝ, 0 < ri ∧
      (i ∈ Imin P.f xStar → ∀ x ∈ Metric.ball xStar ri, ε ≤ modelStat P.Ω x (∇ (P.f i) x)) ∧
      (i ∉ Imin P.f xStar → ∀ x ∈ Metric.ball xStar ri, i ∉ Imin P.f x) := fun i ↦ by
    by_cases hi : i ∈ Imin P.f xStar
    · have hge := Finset.inf'_le (fun j ↦ modelStat P.Ω xStar (∇ (P.f j) xStar))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      have hcont := continuous_modelStat P.Ω (continuous_gradient_f asm i)
      obtain ⟨ri, hri_pos, hri⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
      refine ⟨ri, hri_pos, fun _ x hx_ball ↦ ?_, fun hno ↦ absurd hi hno⟩
      have hdist := hri hx_ball; rw [Real.dist_eq, abs_lt] at hdist
      linarith [show 2 * ε = m_stat by dsimp only [ε]; ring]
    · obtain ⟨i₀, hi₀⟩ := Imin_nonempty P.f xStar
      have hlt : P.f i₀ xStar < P.f i xStar := by
        rw [mem_Imin_iff] at hi₀ hi; rw [hi₀]
        exact lt_of_le_of_ne (fmin_le P.f xStar i) (Ne.symm hi)
      let diff : ℝ := P.f i xStar - P.f i₀ xStar
      have hcont := (asm.f_contDiff i).continuous.sub (asm.f_contDiff i₀).continuous
      obtain ⟨ri, hri_pos, hri⟩ :=
        Metric.continuousAt_iff.mp hcont.continuousAt diff (sub_pos.mpr hlt)
      refine ⟨ri, hri_pos, fun hin ↦ absurd hin hi, fun _ x hx_ball hx_imin ↦ ?_⟩
      have hdist := hri hx_ball; rw [Real.dist_eq, abs_lt] at hdist
      rw [mem_Imin_iff] at hx_imin
      have : 0 < P.f i x - P.f i₀ x := by
        dsimp only [diff, Pi.sub_apply] at hdist; linarith
      linarith [fmin_le P.f x i₀]
  let r_fn : Fin r → ℝ := fun i ↦ Classical.choose (hrad i)
  have hr_fn_spec := fun i ↦ Classical.choose_spec (hrad i)
  let r_ball : ℝ := Finset.univ.inf' Finset.univ_nonempty r_fn
  have hr_pos : 0 < r_ball := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
    (hr_fn_spec i).1
  have hball_sub : ∀ i : Fin r, Metric.ball xStar r_ball ⊆ Metric.ball xStar (r_fn i) := fun i ↦
    Metric.ball_subset_ball (Finset.inf'_le r_fn (Finset.mem_univ i))
  have hπf_ball : ∀ k : ℕ, run.x k ∈ Metric.ball xStar r_ball → ε ≤ run.πf k := fun k hxk ↦ by
    have hidx_star : run.idx k ∈ Imin P.f xStar := by
      by_contra hnot
      exact (hr_fn_spec (run.idx k)).2.2 hnot (run.x k) (hball_sub _ hxk) (run.idx_mem_Imin k)
    rw [LowderRun.πf_def]
    exact (hr_fn_spec (run.idx k)).2.1 hidx_star (run.x k) (hball_sub _ hxk)
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (lema_delta_converge_zero asm)) (ε / (2 * asm.κ_g))
      (div_pos hε (by linarith [asm.κ_g_pos])))
  have hπ_ball : ∀ k ≥ k₀, run.x k ∈ Metric.ball xStar r_ball → ε / 2 ≤ run.π k :=
    fun k hk hxk ↦ by
      have hδ_lt := hk₀ k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (run.δ_pos k)] at hδ_lt
      have hκ_ne := asm.κ_g_pos.ne'
      have hκ_le : asm.κ_g * run.δ k ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_left hδ_lt.le asm.κ_g_pos.le).trans_eq (by field_simp)
      have hdiff : run.πf k - run.π k ≤ asm.κ_g * run.δ k :=
        (abs_le.mp (by simpa only [abs_sub_comm] using abs_pi_sub_piF_le asm k)).2
      linarith [hπf_ball k hxk]
  have hκ_pos : 0 < asm.κ_H := by linarith [asm.one_lt_κ_H]
  let δ_fmin : ℝ := params.η * (asm.θ * (ε / 2) *
    min (min ((ε / 2) / asm.κ_H) 1) (r_ball / 2))
  have hδ_fmin_pos : 0 < δ_fmin := mul_pos hη (mul_pos (mul_pos asm.θ_pos (half_pos hε))
    (lt_min (lt_min (div_pos (half_pos hε) hκ_pos) zero_lt_one) (half_pos hr_pos)))
  have hbdd : BddBelow (Set.range (fun k ↦ fmin P.f (run.x k))) :=
    ⟨asm.M_inf, fun _ ⟨k, hk⟩ ↦ hk ▸ asm.M_inf_le_fmin (run.x_mem k)⟩
  let L_f : ℝ := ⨅ k, fmin P.f (run.x k)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (tendsto_atTop_ciInf (run.fmin_antitone asm) hbdd))
      δ_fmin hδ_fmin_pos)
  have hK_lt : fmin P.f (run.x K) - L_f < δ_fmin := by
    have h1 := hK K le_rfl
    rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ciInf_le hbdd K))] at h1
  have hfreq_ball : ∃ᶠ k in atTop, run.x k ∈ Metric.ball xStar (r_ball / 2) :=
    Filter.frequently_map.mp ((hx : ClusterPt xStar (map run.x atTop)).frequently
      (Metric.ball_mem_nhds xStar (half_pos hr_pos)))
  obtain ⟨a, ha_ge, ha_ball⟩ := Filter.frequently_atTop.mp hfreq_ball (max K k₀)
  have ha_K : K ≤ a := (le_max_left _ _).trans ha_ge
  have ha_k₀ : k₀ ≤ a := (le_max_right _ _).trans ha_ge
  have ha_full_ball : run.x a ∈ Metric.ball xStar r_ball :=
    Metric.ball_subset_ball (by linarith) ha_ball
  obtain ⟨m, hm_ge, hm_lt⟩ := frequently_pi_lt asm (half_pos hε) a
  have hm_not_ball : run.x m ∉ Metric.ball xStar r_ball := fun hm_in ↦ by
    linarith [hπ_ball m (ha_k₀.trans hm_ge) hm_in]
  have hex_exit : ∃ j, a < j ∧ run.x j ∉ Metric.ball xStar r_ball :=
    ⟨m, lt_of_le_of_ne hm_ge fun h_eq ↦ hm_not_ball (h_eq ▸ ha_full_ball), hm_not_ball⟩
  let b : ℕ := Nat.find hex_exit
  have hb_spec := Nat.find_spec hex_exit
  have hb_lt_in : ∀ j, a ≤ j → j < b → run.x j ∈ Metric.ball xStar r_ball := fun j haj hjb ↦ by
    rcases eq_or_lt_of_le haj with rfl | h_lt
    · exact ha_full_ball
    · by_contra hnot; exact Nat.find_min hex_exit hjb ⟨h_lt, hnot⟩
  have hnorm_ba : r_ball / 2 < ‖run.x b - run.x a‖ := by
    have hdist_b : r_ball ≤ dist (run.x b) xStar := by
      have hnb := hb_spec.2; rwa [Metric.mem_ball, not_lt] at hnb
    have hdist_a : dist (run.x a) xStar < r_ball / 2 := ha_ball
    have htri := dist_triangle (run.x b) (run.x a) xStar
    rw [dist_eq_norm (run.x b) (run.x a)] at htri
    linarith
  let s : ℕ → ℝ := fun j ↦ if j ∈ run.accSet then run.Δ j else 0
  have hs_nonneg : ∀ j, 0 ≤ s j := fun j ↦ by
    dsimp only [s]; split_ifs <;> [exact (run.Δ_pos j).le; exact le_rfl]
  have hstep_norm : ∀ j, ‖run.x (j + 1) - run.x j‖ ≤ s j := fun j ↦ by
    dsimp only [s]; split_ifs with hj
    · have hncrit := isNonCrit_of_mem_accSet hη hj
      have hncrit' := hncrit; rw [LowderRun.isNonCrit_def, LowderRun.π_def] at hncrit'
      obtain ⟨_, hd_le, _⟩ := run.step_noncriticality j hncrit'
      rw [LowderRun.mem_accSet_iff] at hj
      rwa [((noncrit_x_succ hncrit).1 hj).1, add_sub_cancel_left]
    · rw [LowderRun.mem_accSet_iff, not_le] at hj
      by_cases hcrit : run.δ j > params.β * run.π j
      · rw [(run.step_criticality j hcrit).1, sub_self, norm_zero]
      · rw [((noncrit_x_succ (not_lt.mp hcrit)).2 hj).1, sub_self, norm_zero]
  have hr2_le_sum : r_ball / 2 ≤ ∑ j ∈ Finset.Ico a b, s j :=
    hnorm_ba.le.trans ((norm_sub_le_sum_Ico run.x hb_spec.1.le).trans
      (Finset.sum_le_sum fun j _ ↦ hstep_norm j))
  let A : ℝ := min ((ε / 2) / asm.κ_H) 1
  have hA_nonneg : 0 ≤ A := le_min (div_nonneg (half_pos hε).le hκ_pos.le) zero_le_one
  let C_mul : ℝ := params.η * (asm.θ * (ε / 2))
  have hC_nonneg : 0 ≤ C_mul := mul_nonneg hη.le (mul_nonneg asm.θ_pos.le (half_pos hε).le)
  have hstep_drop : ∀ j ∈ Finset.Ico a b,
      C_mul * min A (s j) ≤ fmin P.f (run.x j) - fmin P.f (run.x (j + 1)) := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj; dsimp only [s]; split_ifs with hj_acc
    · have hmin_eq : min ((ε / 2) / asm.κ_H) (min (run.Δ j) 1) = min A (run.Δ j) := by
        dsimp only [A]; rw [min_comm (run.Δ j) 1, ← min_assoc]
      have hdrop := fmin_step_drop_lower asm (isNonCrit_of_mem_accSet hη hj_acc) hj_acc
        hη.le hj_acc (half_pos hε).le (hπ_ball j (ha_k₀.trans hj.1) (hb_lt_in j hj.1 hj.2))
        (run.Δ_pos j).le le_rfl
      rw [hmin_eq, ← mul_assoc] at hdrop
      exact hdrop
    · rw [min_eq_right hA_nonneg, mul_zero]
      exact sub_nonneg.mpr (run.fmin_antitone_step asm j)
  have hδ_le_diff : δ_fmin ≤ fmin P.f (run.x a) - fmin P.f (run.x b) := by
    calc δ_fmin = C_mul * min A (r_ball / 2) := by dsimp only [δ_fmin, C_mul, A]; ring
      _ ≤ C_mul * min A (∑ j ∈ Finset.Ico a b, s j) :=
          mul_le_mul_of_nonneg_left (min_le_min le_rfl hr2_le_sum) hC_nonneg
      _ ≤ C_mul * ∑ j ∈ Finset.Ico a b, min A (s j) :=
          mul_le_mul_of_nonneg_left
            (min_sum_le_sum_min (Finset.Ico a b) hA_nonneg fun j _ ↦ hs_nonneg j) hC_nonneg
      _ = ∑ j ∈ Finset.Ico a b, C_mul * min A (s j) := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.Ico a b, (fmin P.f (run.x j) - fmin P.f (run.x (j + 1))) :=
          Finset.sum_le_sum hstep_drop
      _ = fmin P.f (run.x a) - fmin P.f (run.x b) := sum_Ico_sub_fmin hb_spec.1.le
  linarith [run.fmin_antitone asm ha_K, ciInf_le hbdd b]

/-- Sequential form of weak criticality of accumulation points when `η > 0`. -/
theorem corollary_weak1_subseq {run : LowderRun P params}
    (asm : LovoAssumptions P params run) (hη : 0 < params.η)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hx : Tendsto (run.x ∘ φ) atTop (𝓝 xStar)) :
    IsWeaklyCritical P xStar :=
  corollary_weak1 asm hη <|
    Filter.NeBot.mono inferInstance (le_inf hx ((map_mono hφ.tendsto_atTop).trans_eq map_map.symm))

/-- Every full limit point of `{x_k}` is weakly critical for the LOVO problem for all
`η ≥ 0`, proved without relying on componentwise stationarity convergence along `J(i)`. -/
theorem corollary_weak2 {run : LowderRun P params}
    (asm : LovoAssumptions P params run) {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto run.x atTop (𝓝 xStar)) :
    IsWeaklyCritical P xStar := by
  obtain ⟨i, _, φ, hφ, hmem, hlim_π⟩ := corolario_pi_sub_converge_zero asm
  have hx_sub : Tendsto (run.x ∘ φ) atTop (𝓝 xStar) := hx.comp hφ.tendsto_atTop
  obtain ⟨hx_mem, hi_mem⟩ := teorema_principal_part3_subseq asm hφ hmem hx_sub
  have hlim_δ : Tendsto (fun m ↦ asm.κ_g * run.δ (φ m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul ((lema_delta_converge_zero asm).comp hφ.tendsto_atTop)
  have hlim_upper : Tendsto (fun m ↦ run.π (φ m) + asm.κ_g * run.δ (φ m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_zero] using hlim_π.add hlim_δ
  have hle_upper : ∀ m, run.πf (φ m) ≤ run.π (φ m) + asm.κ_g * run.δ (φ m) := fun m ↦ by
    linarith [(abs_le.mp (abs_pi_sub_piF_le asm (φ m))).1]
  have hlim_πf : Tendsto (run.πf ∘ φ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_upper
      (fun m ↦ run.πf_nonneg (φ m)) hle_upper
  have hlim_stat : Tendsto (fun m ↦ modelStat P.Ω (run.x (φ m)) (∇ (P.f i) (run.x (φ m))))
      atTop (𝓝 (modelStat P.Ω xStar (∇ (P.f i) xStar))) :=
    (continuous_modelStat P.Ω (continuous_gradient_f asm i)).continuousAt.tendsto.comp hx_sub
  have heq_fn : (fun m ↦ modelStat P.Ω (run.x (φ m)) (∇ (P.f i) (run.x (φ m)))) = run.πf ∘ φ :=
    funext fun m ↦ by
      change modelStat P.Ω (run.x (φ m)) (∇ (P.f i) (run.x (φ m))) = run.πf (φ m)
      rw [LowderRun.πf_def, hmem m]
  rw [heq_fn] at hlim_stat
  rw [isWeaklyCritical_def]
  exact ⟨hx_mem, i, hi_mem, tendsto_nhds_unique hlim_stat hlim_πf⟩

end Convergence

end Papers.arxiv_2511_20783
