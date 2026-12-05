module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Leticia Pardo-Simón,
   "Simply Connected Wandering Domains of Small Order Entire Functions", arXiv:2511.23343v1,
   https://arxiv.org/abs/2511.23343. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import PaperLib.Dynamics.Complex.WanderingDomain
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2511_23343.LocalLemma
public import Papers.arxiv_2511_23343.OrderExtremesAux
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Analysis.Complex.HadamardFactorization.Factorization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2511_23343.ApproxMethod
import Papers.arxiv_2511_23343.OrderExtremesStage
import Papers.arxiv_2511_23343.Parameters
import TauCeti.Analysis.Complex.Wirtinger.Weyl

/-!
# Unified Radial-Weight Stage Recursion Engine (`arXiv:2511.23343v1`, Corollary)

Paper-specific helper module supporting `OrderExtremes.lean`: constructs a collar-scale stage
family `fSeq : ℕ → ℂ → ℂ` and extracts an entire limit `f : ℂ → ℂ` with `Metric.ball 0 1` as a
wandering domain with univalent iterates, lower-growth targeting at `-τ k`, and two-region global
upper growth bounds for any radial plurisubharmonic outer weight `z ↦ φ ‖z‖`.

## Main declarations

* `stageIseq`: recursive `L²` error envelope for the radial-weight stage construction.
* `collar_seq_sq_le`, `collar_seq_rho_pow_le`: basic growth and geometric decay inequalities for
  collar scale sequences `IsCollarScaleSeq τ`.
* `exists_wandering_of_radial_weight`: unified stage-recursion theorem yielding an entire function
  `f` with `Metric.ball 0 1` as a wandering domain, univalent iterates, `-τ k` value targeting,
  and two-region annulus bounds from radial outer weight hypotheses.
-/

public section

namespace Papers.arxiv_2511_23343

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Laplacian Real Topology

/-! ### 1. Scale Helpers and Recursive Error Envelope -/

/-- Recursive `L²` error envelope `I_seq` for the radial-weight stage construction. -/
noncomputable def stageIseq (K : ℝ) (τ : ℕ → ℝ) (Q : ℝ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => K * (1 + τ (k + 1) ^ 2) * Q (τ (k + 1)) * stageIseq K τ Q k

/-- Definitional equation for `stageIseq` at index `0`. -/
@[simp] theorem stageIseq_zero (K : ℝ) (τ : ℕ → ℝ) (Q : ℝ → ℝ) : stageIseq K τ Q 0 = 1 := by rfl
/-- Definitional equation for `stageIseq` at successor indices. -/
@[simp] theorem stageIseq_succ (K : ℝ) (τ : ℕ → ℝ) (Q : ℝ → ℝ) (k : ℕ) :
    stageIseq K τ Q (k + 1) = K * (1 + τ (k + 1) ^ 2) * Q (τ (k + 1)) * stageIseq K τ Q k := by
  rfl

/-- Positivity and lower bound `1 ≤ stageIseq K τ Q k`. -/
lemma one_le_stageIseq {K : ℝ} (hK : 1 ≤ K) {τ : ℕ → ℝ} {Q : ℝ → ℝ}
    (hQ : ∀ k ≥ 1, 1 ≤ Q (τ k)) (k : ℕ) : 1 ≤ stageIseq K τ Q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [stageIseq_succ]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hK (by nlinarith [sq_nonneg (τ (k + 1))]))
      (hQ (k + 1) (by omega))) ih

/-- Super-quadratic separation `τ k ^ 2 ≤ τ (k + 1)` for every `IsCollarScaleSeq τ` and `k ≥ 1`. -/
lemma collar_seq_sq_le {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ) {k : ℕ} (hk : 1 ≤ k) :
    τ k ^ 2 ≤ τ (k + 1) := by
  have h1τ : (1 : ℝ) < τ k := (Real.exp_zero.symm.trans_lt
    (Real.exp_lt_exp.mpr (Real.exp_pos 8))).trans (collar_seq_tau_gt hτ hk)
  have hlog_k : 0 < Real.log (τ k) := Real.log_pos h1τ
  have hlog_k1 : 0 < Real.log (τ (k + 1)) := Real.log_pos (h1τ.trans_le (hτ.tau_mono k hk))
  have hmul : 2 * Real.log (Real.log (τ k)) ≤ Real.log (Real.log (τ (k + 1))) := by
    linarith [(div_le_iff₀ (by linarith [collar_seq_log_log_gt hτ (by omega : 1 ≤ k + 1)])).mp
      (hτ.log_log_ratio k hk)]
  have hsq : Real.log (τ k) ^ 2 ≤ Real.log (τ (k + 1)) := by
    simpa [show (2 : ℝ) * Real.log (Real.log (τ k)) = ((2 : ℕ) : ℝ) * Real.log (Real.log (τ k)) by
      norm_num, Real.exp_nat_mul, Real.exp_log hlog_k, Real.exp_log hlog_k1] using
      Real.exp_le_exp.mpr hmul
  have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 10) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ k + 10)
  have hle : (2 : ℝ) ≤ Real.log (τ k) := h2pow.trans (collar_seq_two_pow_le hτ hk).1
  simpa [show (2 : ℝ) * Real.log (τ k) = ((2 : ℕ) : ℝ) * Real.log (τ k) by norm_num,
    Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans h1τ),
    Real.exp_log ((zero_lt_one.trans h1τ).trans_le (hτ.tau_mono k hk))] using
    Real.exp_le_exp.mpr (by nlinarith : 2 * Real.log (τ k) ≤ Real.log (τ (k + 1)))

/-- Geometric decay `collarRadius τ b ≤ (1 / 2) ^ (b - a) * collarRadius τ a` for `a ≤ b`. -/
lemma collar_seq_rho_pow_le {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ) {a b : ℕ} (hab : a ≤ b) :
    collarRadius τ b ≤ (1 / 2 : ℝ) ^ (b - a) * collarRadius τ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    calc collarRadius τ (a + (d + 1)) ≤ collarRadius τ (a + d) / 2 :=
          (collar_seq_collarRadius_bounds hτ (a + d)).2.2.1
      _ ≤ ((1 / 2 : ℝ) ^ d * collarRadius τ a) / 2 :=
          div_le_div_of_nonneg_right (ih (Nat.le_add_right a d)) (by norm_num)
      _ = (1 / 2 : ℝ) ^ (d + 1) * collarRadius τ a := by rw [pow_succ]; ring

/-- Quantitative lower bound `1000 < τ k` for every `IsCollarScaleSeq τ` and `k ≥ 1`. -/
lemma collar_seq_tau_gt_thousand {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ) {k : ℕ} (hk : 1 ≤ k) :
    1000 < τ k := by
  have h1 := (collar_seq_two_pow_le hτ hk).2
  have h2 : (2 : ℝ) ^ 11 ≤ (2 : ℝ) ^ (k + 10) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [show (1000 : ℝ) < (2 : ℝ) ^ 11 by norm_num]

/-! ### 2. Three-Disc Stage Model Map and Single-Stage `∂̄`-Approximation -/

private noncomputable def stageUhol (τk : ℝ) : Set ℂ :=
  ball (0 : ℂ) ((11 / 36 : ℝ) * τk) ∪ ball (τk : ℂ) ((11 / 36 : ℝ) * τk) ∪
    ball (-(τk : ℂ)) ((11 / 36 : ℝ) * τk)

private noncomputable def stageModelMap (τk : ℝ) (f_prev H_pos : ℂ → ℂ) (val_neg : ℂ)
    (z : ℂ) : ℂ := by
  classical
  exact if z ∈ ball (0 : ℂ) ((11 / 36 : ℝ) * τk) then f_prev z
    else if z ∈ ball (τk : ℂ) ((11 / 36 : ℝ) * τk) then H_pos z
    else if z ∈ ball (-(τk : ℂ)) ((11 / 36 : ℝ) * τk) then val_neg else 0

private lemma stageBalls_disjoint {τk : ℝ} (hτk : 0 < τk) :
    Disjoint (ball (0 : ℂ) ((11 / 36 : ℝ) * τk)) (ball (τk : ℂ) ((11 / 36 : ℝ) * τk)) ∧
    Disjoint (ball (0 : ℂ) ((11 / 36 : ℝ) * τk)) (ball (-(τk : ℂ)) ((11 / 36 : ℝ) * τk)) ∧
    Disjoint (ball (τk : ℂ) ((11 / 36 : ℝ) * τk)) (ball (-(τk : ℂ)) ((11 / 36 : ℝ) * τk)) := by
  refine ⟨Metric.ball_disjoint_ball ?_, Metric.ball_disjoint_ball ?_,
    Metric.ball_disjoint_ball ?_⟩
  · simp [Complex.norm_real, abs_of_pos hτk]; linarith
  · simp [Complex.norm_real, abs_of_pos hτk]; linarith
  · rw [dist_eq_norm, show (τk : ℂ) - -(τk : ℂ) = ((2 * τk : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

private lemma stageModelMap_zero {τk : ℝ} {f_prev H_pos : ℂ → ℂ} {val_neg z : ℂ}
    (hz : z ∈ ball (0 : ℂ) ((11 / 36 : ℝ) * τk)) :
    stageModelMap τk f_prev H_pos val_neg z = f_prev z := by
  dsimp [stageModelMap]; split_ifs <;> simp_all

private lemma stageModelMap_pos {τk : ℝ} (hτk : 0 < τk) {f_prev H_pos : ℂ → ℂ} {val_neg z : ℂ}
    (hz : z ∈ ball (τk : ℂ) ((11 / 36 : ℝ) * τk)) :
    stageModelMap τk f_prev H_pos val_neg z = H_pos z := by
  have := Set.disjoint_right.mp (stageBalls_disjoint hτk).1 hz
  dsimp [stageModelMap]; split_ifs <;> simp_all

private lemma stageModelMap_neg {τk : ℝ} (hτk : 0 < τk) {f_prev H_pos : ℂ → ℂ} {val_neg z : ℂ}
    (hz : z ∈ ball (-(τk : ℂ)) ((11 / 36 : ℝ) * τk)) :
    stageModelMap τk f_prev H_pos val_neg z = val_neg := by
  have := Set.disjoint_right.mp (stageBalls_disjoint hτk).2.1 hz
  have := Set.disjoint_right.mp (stageBalls_disjoint hτk).2.2 hz
  dsimp [stageModelMap]; split_ifs <;> simp_all

private lemma differentiableOn_stageModelMap {τk : ℝ} (hτk : 0 < τk)
    {f_prev H_pos : ℂ → ℂ} (hf_prev : Differentiable ℂ f_prev) (hH : Differentiable ℂ H_pos)
    (val_neg : ℂ) :
    DifferentiableOn ℂ (stageModelMap τk f_prev H_pos val_neg) (stageUhol τk) := fun z hz ↦ by
  rcases hz with (h | h) | h
  · exact ((hf_prev z).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds h)
      fun _ hw ↦ stageModelMap_zero hw)).differentiableWithinAt
  · exact ((hH z).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds h)
      fun _ hw ↦ stageModelMap_pos hτk hw)).differentiableWithinAt
  · exact ((differentiableAt_const val_neg).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds h)
        fun _ hw ↦ stageModelMap_neg hτk hw)).differentiableWithinAt

private noncomputable def stageEpsTarget (τ : ℕ → ℝ) (k : ℕ) : ℝ :=
  collarRadius τ (k + 1) ^ 2 / ((2 : ℝ) ^ (k + 28) * (τ (k + 1) + τ k + τ 1 + 10))

private lemma stageEpsTarget_nonneg {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ stageEpsTarget τ k := by
  have h1 : 0 < τ 1 := (Real.exp_pos _).trans (collar_seq_tau_gt hτ le_rfl)
  have h2 : 0 < τ k := (Real.exp_pos _).trans (collar_seq_tau_gt hτ hk)
  have h3 : 0 < τ (k + 1) := (Real.exp_pos _).trans (collar_seq_tau_gt hτ (by omega))
  dsimp [stageEpsTarget]; positivity

private noncomputable def stageShrinkDelta (τ : ℕ → ℝ) (k : ℕ) : ℝ :=
  collarRadius τ (k + 1) ^ 2 / ((2 : ℝ) ^ 24 * (τ (k + 1) + τ k + τ 1 + 10))

private lemma stage_dbar_l2_estimate
    {C_χ τk Qk I_prev : ℝ} (hC_χ : 0 < C_χ) (hτk : 1000 < τk) (hQk : 1 ≤ Qk) (hIp : 1 ≤ I_prev)
    {χ : ℂ → ℝ} (hχ_c : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport (fderiv ℝ χ) ⊆
      (ball (0 : ℂ) ((11 / 36 : ℝ) * τk) \ ball (0 : ℂ) ((10 / 36 : ℝ) * τk)) ∪
        (ball (τk : ℂ) ((11 / 36 : ℝ) * τk) \ ball (τk : ℂ) ((10 / 36 : ℝ) * τk)) ∪
        (ball (-(τk : ℂ)) ((11 / 36 : ℝ) * τk) \ ball (-(τk : ℂ)) ((10 / 36 : ℝ) * τk)))
    (hχ_grad : ∀ z : ℂ, ‖fderiv ℝ χ z‖ ≤ C_χ / τk)
    {h_k : ℂ → ℂ} (hh_hol : DifferentiableOn ℂ h_k (stageUhol τk))
    {φ : ℝ → ℝ} (hφ_cont : Continuous (fun z : ℂ ↦ φ ‖z‖))
    {u_k : ℂ → EReal}
    (hu_eq : ∀ z : ℂ, τk / 4 < ‖z‖ → z ∉ ball (τk : ℂ) (τk / 4) → z ∉ ball (-(τk : ℂ)) (τk / 4) →
      u_k z = (φ ‖z‖ : EReal))
    (h_pt_bd : ∀ z ∈
      (ball (0 : ℂ) ((11 / 36 : ℝ) * τk) \ ball (0 : ℂ) ((10 / 36 : ℝ) * τk)) ∪
        (ball (τk : ℂ) ((11 / 36 : ℝ) * τk) \ ball (τk : ℂ) ((10 / 36 : ℝ) * τk)) ∪
        (ball (-(τk : ℂ)) ((11 / 36 : ℝ) * τk) \ ball (-(τk : ℂ)) ((10 / 36 : ℝ) * τk)),
      ‖h_k z‖ ^ 2 * Real.exp (-φ ‖z‖) ≤
        (2 * Real.exp 1 * (1 + τk ^ 2) * Qk * I_prev) ^ 2) :
    let K : ℝ := 6 * C_χ * Real.exp 1 + 1
    let I_curr : ℝ := K * (1 + τk ^ 2) * Qk * I_prev
    (∀ᵐ z ∂volume, u_k z = ⊥ →
      TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h_k z = 0) ∧
    Integrable (fun z ↦
      ‖TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h_k z‖ ^ 2 *
        Real.exp (-(u_k z).toReal)) volume ∧
    2⁻¹ * ∫ z,
      ‖TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h_k z‖ ^ 2 *
        Real.exp (-(u_k z).toReal) ≤ I_curr ^ 2 := by
  intro K I_curr
  have hτk_pos : 0 < τk := by linarith
  let S : Set ℂ :=
    (ball (0 : ℂ) ((11 / 36 : ℝ) * τk) \ ball (0 : ℂ) ((10 / 36 : ℝ) * τk)) ∪
      (ball (τk : ℂ) ((11 / 36 : ℝ) * τk) \ ball (τk : ℂ) ((10 / 36 : ℝ) * τk)) ∪
      (ball (-(τk : ℂ)) ((11 / 36 : ℝ) * τk) \ ball (-(τk : ℂ)) ((10 / 36 : ℝ) * τk))
  have hS_meas : MeasurableSet S :=
    ((isOpen_ball.measurableSet.diff isOpen_ball.measurableSet).union
      (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)).union
      (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
  have hS_sub_U : S ⊆ stageUhol τk := by
    rintro z ((hz | hz) | hz); · exact Or.inl (Or.inl hz.1)
    · exact Or.inl (Or.inr hz.1)
    · exact Or.inr hz.1
  have hS_u_eq : ∀ z ∈ S, u_k z = (φ ‖z‖ : EReal) := by
    rintro z ((hz | hz) | hz)
    · have h1 : (10 / 36 : ℝ) * τk ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hz.2)
      have h2 : ‖z‖ < (11 / 36 : ℝ) * τk := mem_ball_zero_iff.mp hz.1
      refine hu_eq z (by linarith) ?_ ?_
      · rw [mem_ball, dist_eq_norm, not_lt]; have h := norm_sub_norm_le (τk : ℂ) z
        rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hτk_pos.le] at h; linarith
      · rw [mem_ball, dist_eq_norm, not_lt]; have h := norm_sub_norm_le (-(τk : ℂ)) z
        rw [norm_sub_rev, norm_neg, Complex.norm_real, Real.norm_of_nonneg hτk_pos.le] at h
        linarith
    · have h1 : (10 / 36 : ℝ) * τk ≤ ‖z - (τk : ℂ)‖ := by simpa [mem_ball, dist_eq_norm] using hz.2
      have h2 : ‖z - (τk : ℂ)‖ < (11 / 36 : ℝ) * τk := by simpa [mem_ball, dist_eq_norm] using hz.1
      have hzn : (25 / 36 : ℝ) * τk < ‖z‖ := by
        have h := norm_sub_norm_le (τk : ℂ) z
        rw [norm_sub_rev (τk : ℂ) z, Complex.norm_real, Real.norm_of_nonneg hτk_pos.le] at h
        linarith
      refine hu_eq z (by linarith) (by rw [mem_ball, dist_eq_norm, not_lt]; linarith) ?_
      rw [mem_ball, dist_eq_norm, not_lt]
      have h := norm_sub_norm_le ((2 * τk : ℝ) : ℂ) (-(z - (τk : ℂ)))
      have heq : ((2 * τk : ℝ) : ℂ) - -(z - (τk : ℂ)) = z - -(τk : ℂ) := by push_cast; ring
      rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h; linarith
    · have h1 : (10 / 36 : ℝ) * τk ≤ ‖z - -(τk : ℂ)‖ := by simpa [mem_ball, dist_eq_norm] using hz.2
      have h2 : ‖z - -(τk : ℂ)‖ < (11 / 36 : ℝ) * τk := by simpa [mem_ball, dist_eq_norm] using hz.1
      have hzn : (25 / 36 : ℝ) * τk < ‖z‖ := by
        have h := norm_sub_norm_le (-(τk : ℂ)) z
        rw [norm_sub_rev (-(τk : ℂ)) z, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hτk_pos.le] at h; linarith
      refine hu_eq z (by linarith) ?_ (by rw [mem_ball, dist_eq_norm, not_lt]; linarith)
      rw [mem_ball, dist_eq_norm, not_lt]
      have h := norm_sub_norm_le ((2 * τk : ℝ) : ℂ) (z - -(τk : ℂ))
      have heq : ((2 * τk : ℝ) : ℂ) - (z - -(τk : ℂ)) = -(z - (τk : ℂ)) := by push_cast; ring
      rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h; linarith
  have hχ_c1 : ContDiff ℝ 1 χ := hχ_c.of_le (by simp)
  have hdbar_zero : ∀ z : ℂ, z ∉ S →
      TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 = 0 := fun z hz ↦ by
    have hns : z ∉ tsupport (fderiv ℝ χ) := fun hm ↦ hz (hχ_supp hm)
    have hf0 : fderiv ℝ χ z = 0 := (notMem_tsupport_iff_eventuallyEq.1 hns).self_of_nhds
    have hfd_c : fderiv ℝ (fun w ↦ (χ w : ℂ)) z = Complex.ofRealCLM.comp (fderiv ℝ χ z) :=
      (Complex.ofRealCLM.hasFDerivAt.comp z
        (hχ_c1.differentiable one_ne_zero z).hasFDerivAt).fderiv
    rw [TauCeti.conjWirtingerDeriv_apply, hfd_c, hf0]; simp
  let F : ℂ → ℝ := fun z ↦
    ‖TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h_k z‖ ^ 2 *
      Real.exp (-(u_k z).toReal)
  have hF_bot : ∀ᵐ z ∂volume, u_k z = ⊥ →
      TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h_k z = 0 := by
    refine Filter.Eventually.of_forall fun z hz ↦ ?_
    by_cases hS : z ∈ S
    · rw [hS_u_eq z hS] at hz; exact absurd hz (EReal.coe_ne_bot _)
    · rw [hdbar_zero z hS, zero_mul]
  let M : ℝ := (C_χ / τk) ^ 2 * (2 * Real.exp 1 * (1 + τk ^ 2) * Qk * I_prev) ^ 2
  have hM_nn : 0 ≤ M := by positivity
  have hF_eq_ind : F = S.indicator (fun z ↦
      ‖TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h_k z‖ ^ 2 * Real.exp (-φ ‖z‖)) := by
    ext z; by_cases hz : z ∈ S
    · simp only [F, indicator_of_mem hz, hS_u_eq z hz, EReal.toReal_coe]
    · simp only [F, indicator_of_notMem hz, hdbar_zero z hz, zero_mul, norm_zero, sq, mul_zero,
        zero_mul]
  have hF_meas : AEStronglyMeasurable F volume := by
    rw [hF_eq_ind]
    have hdbar_cont : Continuous fun z ↦ TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 :=
      continuous_iff_continuousAt.2 fun z ↦
        ((Complex.ofRealCLM.contDiff.comp hχ_c1).contDiffAt.conjWirtingerDeriv_apply
          (m := 0) (by norm_num) 1).continuousAt
    refine (aestronglyMeasurable_indicator_iff hS_meas).2 ?_
    have hcont_S : ContinuousOn (fun z ↦
        ‖TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h_k z‖ ^ 2 * Real.exp (-φ ‖z‖)) S :=
      (((hdbar_cont.continuousOn.mul (hh_hol.continuousOn.mono hS_sub_U)).norm).pow 2).mul
        (Real.continuous_exp.comp hφ_cont.neg).continuousOn
    exact hcont_S.aestronglyMeasurable hS_meas
  have hF_bd : ∀ z : ℂ, ‖F z‖ ≤ S.indicator (fun _ ↦ M) z := fun z ↦ by
    have hF_nn : 0 ≤ F z := by positivity
    rw [Real.norm_of_nonneg hF_nn]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      have h1 := ((norm_conjWirtingerDeriv_ofReal_le_norm_fderiv χ z).trans (hχ_grad z))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 := h_pt_bd z hz
      simp only [F, hS_u_eq z hz, EReal.toReal_coe, norm_mul, mul_pow, mul_assoc]
      exact mul_le_mul h2 h3 (by positivity) (by positivity)
    · rw [indicator_of_notMem hz]; simp [F, hdbar_zero z hz]
  have hS_vol : volume S ≤ ENNReal.ofReal (12 * τk ^ 2) := by
    have hvol_ball : ∀ c : ℂ, volume (ball c ((11 / 36 : ℝ) * τk)) ≤
        ENNReal.ofReal (4 * τk ^ 2) := fun c ↦ by
      rw [Complex.volume_ball, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal,
        NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity)]
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hle : ((11 / 36 : ℝ) * τk) ^ 2 * Real.pi ≤ 4 * τk ^ 2 := by nlinarith
      exact ENNReal.ofReal_le_ofReal hle
    have hsub1 : S ⊆ ball (0 : ℂ) ((11 / 36 : ℝ) * τk) ∪ ball (τk : ℂ) ((11 / 36 : ℝ) * τk) ∪
        ball (-(τk : ℂ)) ((11 / 36 : ℝ) * τk) := hS_sub_U
    calc volume S ≤ volume (ball (0 : ℂ) ((11 / 36 : ℝ) * τk) ∪
            ball (τk : ℂ) ((11 / 36 : ℝ) * τk) ∪ ball (-(τk : ℂ)) ((11 / 36 : ℝ) * τk)) :=
          measure_mono hsub1
      _ ≤ volume (ball (0 : ℂ) ((11 / 36 : ℝ) * τk)) +
            volume (ball (τk : ℂ) ((11 / 36 : ℝ) * τk)) +
            volume (ball (-(τk : ℂ)) ((11 / 36 : ℝ) * τk)) := by
          exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ ENNReal.ofReal (4 * τk ^ 2) + ENNReal.ofReal (4 * τk ^ 2) +
            ENNReal.ofReal (4 * τk ^ 2) :=
          add_le_add (add_le_add (hvol_ball 0) (hvol_ball (τk : ℂ))) (hvol_ball (-(τk : ℂ)))
      _ = ENNReal.ofReal (12 * τk ^ 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hS_fin : volume S < ⊤ := hS_vol.trans_lt ENNReal.ofReal_lt_top
  have h_ind_int : Integrable (S.indicator (fun _ : ℂ ↦ M)) volume :=
    (integrableOn_const hS_fin.ne).integrable_indicator hS_meas
  have hF_int : Integrable F volume :=
    h_ind_int.mono' hF_meas (Filter.Eventually.of_forall hF_bd)
  refine ⟨hF_bot, hF_int, ?_⟩
  have hint_le : ∫ z, F z ≤ M * (volume S).toReal := by
    calc ∫ z, F z ≤ ∫ z, S.indicator (fun _ ↦ M) z :=
          integral_mono hF_int h_ind_int fun z ↦ (le_abs_self (F z)).trans (hF_bd z)
      _ = (volume S).toReal * M := by
          rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, Measure.real]
      _ = M * (volume S).toReal := mul_comm _ _
  have hvol_real : (volume S).toReal ≤ 12 * τk ^ 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS_vol).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hprod : 2⁻¹ * (M * (12 * τk ^ 2)) ≤ I_curr ^ 2 := by
    have hK_sq : 24 * C_χ ^ 2 * Real.exp 1 ^ 2 ≤ K ^ 2 := by
      dsimp [K]
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith
    have hcalc : 2⁻¹ * (M * (12 * τk ^ 2)) =
        (24 * C_χ ^ 2 * Real.exp 1 ^ 2) * ((1 + τk ^ 2) * Qk * I_prev) ^ 2 := by
      dsimp [M]; field_simp [hτk_pos.ne']; ring
    rw [hcalc]
    have hI_sq : I_curr ^ 2 = K ^ 2 * ((1 + τk ^ 2) * Qk * I_prev) ^ 2 := by
      dsimp [I_curr]; ring
    rw [hI_sq]
    exact mul_le_mul_of_nonneg_right hK_sq (by positivity)
  exact (mul_le_mul_of_nonneg_left
    (hint_le.trans (mul_le_mul_of_nonneg_left hvol_real hM_nn)) (by norm_num)).trans hprod

private lemma stage_step_pos_bounds {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ) {k : ℕ} (hk : 1 ≤ k)
    {F_prev g_k f_k : ℂ → ℂ} (hg_diff : Differentiable ℂ g_k) (hf_k_diff : Differentiable ℂ f_k)
    (hF_approx : ∀ z ∈ closedBall (0 : ℂ) (1 + collarRadius τ k),
      ‖F_prev z - (z + (τ k : ℂ))‖ < collarRadius τ k ^ 2 / 2 ^ 20)
    (hg_net : ∀ a ∈ unitCircleNet τ k, Set.MapsTo (fun w ↦ (midRadius τ k : ℂ) * g_k w)
      (ball ((F_prev a - (τ k : ℂ)) / (midRadius τ k : ℂ))
        (collarRadius τ k ^ 2 / (2 ^ 19 * midRadius τ k))) (ball (-(τ 1 : ℂ)) (1 / 8)))
    (hg_inv : ∀ z ∈ closedBall (0 : ℂ) (1 + collarRadius τ (k + 1)),
      ‖(midRadius τ k : ℂ) * g_k ((F_prev z - (τ k : ℂ)) / (midRadius τ k : ℂ)) -
        (z + (τ (k + 1) : ℂ))‖ < collarRadius τ (k + 1) ^ 2 / 2 ^ 21)
    (hg_der : ∀ w ∈ ball (τ k : ℂ) (1 + collarRadius τ (k + 1) + collarRadius τ k / 12),
      ‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) - 1‖ ≤ 1 / 16)
    (hf_pos_bd : ∀ z ∈ ball (τ k : ℂ) 3,
      ‖f_k z - (((1 - stageShrinkDelta τ k : ℝ) : ℂ) * ((midRadius τ k : ℂ) *
          g_k ((z - (τ k : ℂ)) / (midRadius τ k : ℂ))) + (stageShrinkDelta τ k : ℂ) * z)‖ ≤
        stageEpsTarget τ k) :
    (∀ z ∈ closedBall (0 : ℂ) (1 + collarRadius τ (k + 1)),
      ‖f_k (F_prev z) - (z + (τ (k + 1) : ℂ))‖ <
        (5 / 8 : ℝ) * collarRadius τ (k + 1) ^ 2 / 2 ^ 20) ∧
    (∀ w ∈ ball (τ k : ℂ) (1 + collarRadius τ (k + 1) + collarRadius τ k / 12),
      ‖deriv f_k w - 1‖ ≤ 1 / 16) ∧
    (∀ a ∈ unitCircleNet τ k, Set.MapsTo f_k
      (ball (F_prev a) (collarRadius τ k ^ 2 / 2 ^ 19)) (closedBall (-(τ 1 : ℂ)) (1 / 4))) := by
  have hτ1_pos : 0 < τ 1 := by linarith only [collar_seq_tau_gt_thousand hτ le_rfl]
  have hτk_pos : 0 < τ k := by linarith only [collar_seq_tau_gt_thousand hτ hk]
  have hτk1_pos : 0 < τ (k + 1) := by
    linarith only [collar_seq_tau_gt_thousand hτ (by omega : 1 ≤ k + 1)]
  have hρk_pos := (collar_seq_collarRadius_bounds hτ k).1
  have hρk_lt := (collar_seq_collarRadius_bounds hτ k).2.1
  have hρk1_pos := (collar_seq_collarRadius_bounds hτ (k + 1)).1
  have hρk1_lt := (collar_seq_collarRadius_bounds hτ (k + 1)).2.1
  have hrk_pos : 0 < midRadius τ k := by
    linarith only [(collar_seq_midRadius_bounds hτ k).1, hρk1_pos]
  let δ_k : ℝ := stageShrinkDelta τ k
  let H_k : ℂ → ℂ := fun z ↦ (midRadius τ k : ℂ) * g_k ((z - (τ k : ℂ)) / (midRadius τ k : ℂ))
  let H_s : ℂ → ℂ := fun z ↦ ((1 - δ_k : ℝ) : ℂ) * H_k z + (δ_k : ℂ) * z
  have hH_k_diff : Differentiable ℂ H_k :=
    (hg_diff.comp ((differentiable_id.sub_const _).div_const _)).const_mul _
  have hH_s_diff : Differentiable ℂ H_s :=
    (hH_k_diff.const_mul _).add (differentiable_id.const_mul _)
  have hδ_pos : 0 < δ_k := by dsimp [δ_k, stageShrinkDelta]; positivity
  have hsq1 : collarRadius τ (k + 1) ^ 2 ≤ 1 := by nlinarith only [hρk1_pos, hρk1_lt]
  have hsqk : collarRadius τ k ^ 2 ≤ 1 := by nlinarith only [hρk_pos, hρk_lt]
  have hδ_le_half : δ_k ≤ 1 / 2 := by
    dsimp [δ_k, stageShrinkDelta]
    exact div_le_div₀ (by positivity) hsq1 (by positivity)
      (by nlinarith only [hτk1_pos, hτk_pos, hτ1_pos])
  have hδ_mul : δ_k * (τ (k + 1) + τ k + τ 1 + 10) = collarRadius τ (k + 1) ^ 2 / 2 ^ 24 := by
    dsimp [δ_k, stageShrinkDelta]
    rw [← div_div, div_mul_cancel₀ _ (by linarith only [hτk1_pos, hτk_pos, hτ1_pos])]
  have hε_le_δ16 : stageEpsTarget τ k ≤ δ_k / 16 := by
    dsimp [stageEpsTarget, δ_k, stageShrinkDelta]; rw [div_div]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    have hpow : (2 : ℝ) ^ 24 * 16 ≤ (2 : ℝ) ^ (k + 28) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith only [hpow, hτk1_pos, hτk_pos, hτ1_pos]
  have hε_small : stageEpsTarget τ k ≤ collarRadius τ (k + 1) ^ 2 / 2 ^ 28 := by
    dsimp [stageEpsTarget]; refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    have hpow : (2 : ℝ) ^ 28 ≤ (2 : ℝ) ^ (k + 28) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith only [hpow, hτk1_pos, hτk_pos, hτ1_pos]
  refine ⟨fun z hz ↦ ?_, fun w hw ↦ ?_, fun a ha w hw ↦ ?_⟩
  · have hρ_le := collar_seq_collarRadius_anti hτ (show k ≤ k + 1 by omega)
    have hFz_approx := hF_approx z (closedBall_subset_closedBall (by linarith only [hρ_le]) hz)
    have hzn : ‖z‖ ≤ 1 + collarRadius τ (k + 1) := mem_closedBall_zero_iff.mp hz
    have hFz_ball : F_prev z ∈ ball (τ k : ℂ) 3 := by
      rw [mem_ball, dist_eq_norm]
      have htri := norm_add_le (F_prev z - (z + (τ k : ℂ))) z
      rw [show F_prev z - (z + (τ k : ℂ)) + z = F_prev z - (τ k : ℂ) by ring] at htri
      linarith only [htri, hFz_approx, hzn, hρk1_lt, hsqk]
    have h1 := hf_pos_bd (F_prev z) hFz_ball; have h2 := hg_inv z hz
    have hH_norm : ‖H_k (F_prev z)‖ ≤ τ (k + 1) + 3 := by
      have htri := norm_add_le (H_k (F_prev z) - (z + (τ (k + 1) : ℂ))) (z + (τ (k + 1) : ℂ))
      rw [sub_add_cancel] at htri
      have htri2 := norm_add_le z (τ (k + 1) : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hτk1_pos.le] at htri2
      dsimp [H_k] at htri ⊢; linarith only [htri, htri2, h2, hzn, hρk1_lt, hsq1]
    have hFz_norm : ‖F_prev z‖ ≤ τ k + 3 := by
      have h := norm_le_norm_add_norm_sub' (F_prev z) (τ k : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hτk_pos.le] at h
      linarith only [h, mem_ball_iff_norm.mp hFz_ball]
    have hHs_diff : ‖H_s (F_prev z) - H_k (F_prev z)‖ ≤ collarRadius τ (k + 1) ^ 2 / 2 ^ 24 := by
      rw [show H_s (F_prev z) - H_k (F_prev z) = (δ_k : ℂ) * (F_prev z - H_k (F_prev z)) by
        dsimp [H_s]; push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      have hsub : ‖F_prev z - H_k (F_prev z)‖ ≤ τ (k + 1) + τ k + τ 1 + 10 := by
        linarith only [norm_sub_le (F_prev z) (H_k (F_prev z)), hFz_norm, hH_norm, hτ1_pos]
      exact (mul_le_mul_of_nonneg_left hsub hδ_pos.le).trans_eq hδ_mul
    have htri :=
      norm_sub_le_norm_sub_add_norm_sub (f_k (F_prev z)) (H_s (F_prev z)) (z + (τ (k + 1) : ℂ))
    have htri2 :=
      norm_sub_le_norm_sub_add_norm_sub (H_s (F_prev z)) (H_k (F_prev z)) (z + (τ (k + 1) : ℂ))
    dsimp [H_k] at htri2
    linarith only [htri, htri2, h1, h2, hHs_diff, hε_small, sq_pos_of_pos hρk1_pos]
  · have hw_sub : ball w 1 ⊆ ball (τ k : ℂ) 3 := fun v hv ↦ by
      rw [mem_ball] at hv hw ⊢; linarith only [dist_triangle v w (τ k : ℂ), hv, hw, hρk1_lt, hρk_lt]
    have hcauchy := cauchy_deriv_le_of_ball_bound one_pos (hf_k_diff.sub hH_s_diff).differentiableOn
      (z₀ := w) (M := stageEpsTarget τ k) fun v hv ↦ hf_pos_bd v (hw_sub hv)
    rw [div_one, ((hf_k_diff w).hasDerivAt.sub (hH_s_diff w).hasDerivAt).deriv] at hcauchy
    have hderiv_Hk : deriv H_k w = deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) := by
      have h1 : HasDerivAt (fun z : ℂ ↦ (z - (τ k : ℂ)) / (midRadius τ k : ℂ))
          ((midRadius τ k : ℂ)⁻¹) w := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_id w).sub_const (τ k : ℂ)).div_const (midRadius τ k : ℂ)
      have h2 := ((hg_diff _).hasDerivAt.comp w h1).const_mul (midRadius τ k : ℂ)
      rw [mul_left_comm, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hrk_pos.ne'), mul_one] at h2
      exact h2.deriv
    have hderiv_Hs : deriv H_s w - 1 = ((1 - δ_k : ℝ) : ℂ) * (deriv H_k w - 1) := by
      have h1 : HasDerivAt H_s (((1 - δ_k : ℝ) : ℂ) * deriv H_k w + (δ_k : ℂ)) w := by
        simpa only [mul_one] using ((hH_k_diff w).hasDerivAt.const_mul ((1 - δ_k : ℝ) : ℂ)).fun_add
          ((hasDerivAt_id' w).const_mul (δ_k : ℂ))
      rw [h1.deriv]; push_cast; ring
    have hHs_der_bd : ‖deriv H_s w - 1‖ ≤ (1 - δ_k) / 16 := by
      rw [hderiv_Hs, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith only [hδ_le_half]), hderiv_Hk]
      exact (mul_le_mul_of_nonneg_left (hg_der w hw) (by linarith only [hδ_le_half])).trans_eq
        (by ring)
    have htri := norm_add_le (deriv f_k w - deriv H_s w) (deriv H_s w - 1)
    rw [sub_add_sub_cancel] at htri
    exact htri.trans ((add_le_add (hcauchy.trans hε_le_δ16) hHs_der_bd).trans_eq (by ring))
  · have ha_norm : ‖a‖ = 1 + collarRadius τ k := (unitCircleNet_props hτ k).2.2.1 a ha
    have hFa := hF_approx a (by rw [mem_closedBall_zero_iff, ha_norm])
    have hw' : ‖w - F_prev a‖ < collarRadius τ k ^ 2 / 2 ^ 19 := by
      simpa [mem_ball, dist_eq_norm] using hw
    have hw_div : (w - (τ k : ℂ)) / (midRadius τ k : ℂ) ∈
        ball ((F_prev a - (τ k : ℂ)) / (midRadius τ k : ℂ))
          (collarRadius τ k ^ 2 / (2 ^ 19 * midRadius τ k)) := by
      rw [mem_ball, dist_eq_norm, ← sub_div, show w - (τ k : ℂ) - (F_prev a - (τ k : ℂ)) =
        w - F_prev a by ring, norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le,
        div_lt_div_iff₀ hrk_pos (by positivity)]
      have hmul := mul_lt_mul_of_pos_right hw' (by positivity : 0 < 2 ^ 19 * midRadius τ k)
      have heq : collarRadius τ k ^ 2 / 2 ^ 19 * (2 ^ 19 * midRadius τ k) =
          collarRadius τ k ^ 2 * midRadius τ k := by ring
      linarith only [hmul, heq]
    have hHw : H_k w ∈ ball (-(τ 1 : ℂ)) (1 / 8) := hg_net a ha hw_div
    have hw_ball3 : w ∈ ball (τ k : ℂ) 3 := by
      rw [mem_ball, dist_eq_norm]
      have htri1 := norm_add_le (w - F_prev a) (F_prev a - (a + (τ k : ℂ)))
      have htri2 := norm_add_le (w - (a + (τ k : ℂ))) a
      rw [show w - F_prev a + (F_prev a - (a + (τ k : ℂ))) = w - (a + (τ k : ℂ)) by ring] at htri1
      rw [show w - (a + (τ k : ℂ)) + a = w - (τ k : ℂ) by ring, ha_norm] at htri2
      linarith only [htri1, htri2, hw', hFa, hρk_lt, hsqk]
    have hw_norm : ‖w‖ ≤ τ k + 3 := by
      have h := norm_le_norm_add_norm_sub' w (τ k : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hτk_pos.le] at h
      linarith only [h, mem_ball_iff_norm.mp hw_ball3]
    have hHw_norm : ‖H_k w‖ ≤ τ 1 + 1 := by
      have h := norm_le_norm_add_norm_sub' (H_k w) (-(τ 1 : ℂ))
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le] at h
      linarith only [h, mem_ball_iff_norm.mp hHw]
    have hHs_diff : ‖H_s w - H_k w‖ ≤ 1 / 16 := by
      rw [show H_s w - H_k w = (δ_k : ℂ) * (w - H_k w) by dsimp [H_s]; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      have hsub : ‖w - H_k w‖ ≤ τ (k + 1) + τ k + τ 1 + 10 := by
        linarith only [norm_sub_le w (H_k w), hw_norm, hHw_norm, hτk1_pos]
      linarith only [(mul_le_mul_of_nonneg_left hsub hδ_pos.le).trans_eq hδ_mul, hsq1]
    have hfk_diff : ‖f_k w - H_s w‖ ≤ 1 / 16 := by
      linarith only [(hf_pos_bd w hw_ball3).trans hε_small, hsq1]
    rw [mem_closedBall, dist_eq_norm]
    have htri1 := norm_sub_le_norm_sub_add_norm_sub (f_k w) (H_s w) (-(τ 1 : ℂ))
    have htri2 := norm_sub_le_norm_sub_add_norm_sub (H_s w) (H_k w) (-(τ 1 : ℂ))
    linarith only [htri1, htri2, hfk_diff, hHs_diff, mem_ball_iff_norm.mp hHw]

/-- Single-stage `∂̄`-approximation step producing `f_k` from `f_prev`, `F_prev`, and the radial
weight at stage `k ≥ 1`. -/
private lemma exists_stage_step_map
    {T_gk C_χ : ℝ} (_hT_gk : Real.exp (Real.exp 8) < T_gk) (hC_χ : 0 < C_χ)
    (h_gk_thm : ∀ (τ : ℕ → ℝ), IsCollarScaleSeq τ → T_gk < τ 1 →
      ∀ (k : ℕ), 1 ≤ k → 1 / collarRadius τ (k + 1) ≤ Real.log (τ (k + 1)) →
      ∀ (F_prev : ℂ → ℂ),
        DifferentiableOn ℂ F_prev (Metric.ball (0 : ℂ) (1 + collarRadius τ k)) →
        (∀ z ∈ Metric.closedBall (0 : ℂ) (1 + collarRadius τ k),
          ‖F_prev z - (z + (τ k : ℂ))‖ < collarRadius τ k ^ 2 / 2 ^ 20) →
        ∃ g_k : ℂ → ℂ, Differentiable ℂ g_k ∧
          (∀ a ∈ unitCircleNet τ k, Set.MapsTo (fun w ↦ (midRadius τ k : ℂ) * g_k w)
            (Metric.ball ((F_prev a - (τ k : ℂ)) / (midRadius τ k : ℂ))
              (collarRadius τ k ^ 2 / (2 ^ 19 * midRadius τ k)))
            (Metric.ball (-(τ 1 : ℂ)) (1 / 8))) ∧
          (∀ z ∈ Metric.closedBall (0 : ℂ) (1 + collarRadius τ (k + 1)),
            ‖(midRadius τ k : ℂ) * g_k ((F_prev z - (τ k : ℂ)) / (midRadius τ k : ℂ)) -
              (z + (τ (k + 1) : ℂ))‖ < collarRadius τ (k + 1) ^ 2 / 2 ^ 21) ∧
          (∀ w ∈ Metric.ball (τ k : ℂ) (1 + collarRadius τ (k + 1) + collarRadius τ k / 12),
            ‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) - 1‖ ≤ 1 / 16) ∧
          Complex.maxModulus g_k (τ k / 3) ≤
            τ (k + 1) / midRadius τ k +
              (τ k / 3 + 1) ^ (localConstD / scaleGap τ k * Real.exp (1 / scaleGap τ k)))
    (h_cut_thm : ∀ (τ : ℕ → ℝ) (k : ℕ), 0 < τ k →
      let r_in : ℝ := (10 / 36 : ℝ) * τ k
      let r_out : ℝ := (11 / 36 : ℝ) * τ k
      ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
        (∀ z : ℂ, χ z ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ z ∈ ball (0 : ℂ) r_in, χ z = 1) ∧
        (∀ z ∈ ball (τ k : ℂ) r_in, χ z = 1) ∧
        (∀ z ∈ ball (-(τ k : ℂ)) r_in, χ z = 1) ∧
        (∀ z : ℂ, z ∉ ball (0 : ℂ) r_out ∪ ball (τ k : ℂ) r_out ∪ ball (-(τ k : ℂ)) r_out →
          χ z = 0) ∧
        tsupport (fderiv ℝ χ) ⊆
          (ball (0 : ℂ) r_out \ ball (0 : ℂ) r_in) ∪
            (ball (τ k : ℂ) r_out \ ball (τ k : ℂ) r_in) ∪
            (ball (-(τ k : ℂ)) r_out \ ball (-(τ k : ℂ)) r_in) ∧
        (∀ z : ℂ, ‖fderiv ℝ χ z‖ ≤ C_χ / τ k))
    {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ) (hT1 : T_gk < τ 1)
    {k : ℕ} (hk : 1 ≤ k) (hρ_next : 1 / collarRadius τ (k + 1) ≤ Real.log (τ (k + 1)))
    {φ g g' Q : ℝ → ℝ} (hφ_mono : MonotoneOn φ (Ici 0)) (hφ_cont : Continuous (fun z : ℂ ↦ φ ‖z‖))
    (hφ_psh : IsPlurisubharmonicOn (fun z : ℂ ↦ (φ ‖z‖ : EReal)) Set.univ)
    (hφ_log : ∀ r : ℝ, τ k / 4 < r → r < τ k / 3 → φ r = g (Real.log r))
    (hg_deriv : ∀ s, Real.log (τ k / 4) ≤ s → HasDerivAt g (g' s) s)
    (hg'_mono : MonotoneOn g' (Ici (Real.log (τ k / 4))))
    (hg'_pos : 0 < g' (Real.log (τ k / 4)))
    (hQ_ge1 : ∀ R ≥ τ k / 4, 1 ≤ Q R) (hQ_mono : MonotoneOn Q (Ici (τ k / 4)))
    (hφ_step : ∀ R ≥ 2 * τ k, φ (R + 1 / Q R) ≤ φ R + 2)
    {r_p m_p D_k R_sp I_prev : ℝ}
    (hr_p0 : 4 < r_p) (hr_p4 : r_p ≤ τ k / 4) (hm_p : 0 ≤ m_p) (hIp : 1 ≤ I_prev)
    (_hR_sp_lo : 2 ≤ R_sp) (hR_sp_hi : R_sp + 1 < (10 / 36 : ℝ) * τ k)
    (hφ_c2 : ∀ c ∈ ({(τ k : ℂ), -(τ k : ℂ)} : Set ℂ),
      ContDiffOn ℝ 2 (fun z : ℂ ↦ φ ‖z‖) (ball c r_p) ∧
        ∀ z ∈ ball c r_p, m_p ≤ Δ (fun z : ℂ ↦ φ ‖z‖) z)
    (hdrop_tan : logTangentFn g g' (Real.log (τ k / 4)) (Real.log (R_sp + 1)) ≤ -D_k)
    (hdrop_punc : φ (τ k + r_p) - punctureConstC * r_p ^ 2 * m_p * Real.log (r_p / 4) ≤ -D_k)
    (hdrop_err :
      let K : ℝ := 6 * C_χ * Real.exp 1 + 1
      let I_curr : ℝ := K * (1 + τ k ^ 2) * Q (τ k) * I_prev
      (2 + 2 * τ k ^ 2) * 4 * I_curr * Real.exp (-D_k / 2) ≤ stageEpsTarget τ k)
    (h_gk_dom :
      (τ (k + 1) + 2 * (τ k / 3 + 1) ^ (localConstD / scaleGap τ k * Real.exp (1 / scaleGap τ k)) +
        2 * τ k) ^ 2 ≤ Real.exp (φ ((25 / 36 : ℝ) * τ k)))
    {val_neg_k : ℂ}
    (h_val_dom : ‖val_neg_k‖ ^ 2 ≤ (1 + τ k ^ 2) ^ 2 * Real.exp (φ ((25 / 36 : ℝ) * τ k)))
    {f_prev F_prev : ℂ → ℂ} (hf_prev_diff : Differentiable ℂ f_prev)
    (hf_prev_ann : ∀ z : ℂ, (10 / 36 : ℝ) * τ k ≤ ‖z‖ → ‖z‖ < (11 / 36 : ℝ) * τ k →
      ‖f_prev z‖ ≤ Real.exp 1 * (2 + 2 * ‖z‖ ^ 2) * Q ‖z‖ * I_prev * Real.exp (2⁻¹ * φ ‖z‖))
    (hF_diff : DifferentiableOn ℂ F_prev (Metric.ball (0 : ℂ) (1 + collarRadius τ k)))
    (hF_approx : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 + collarRadius τ k),
      ‖F_prev z - (z + (τ k : ℂ))‖ < collarRadius τ k ^ 2 / 2 ^ 20) :
    let K : ℝ := 6 * C_χ * Real.exp 1 + 1
    let I_curr : ℝ := K * (1 + τ k ^ 2) * Q (τ k) * I_prev
    ∃ f_k : ℂ → ℂ, Differentiable ℂ f_k ∧
      (∀ z ∈ closedBall (0 : ℂ) R_sp, ‖f_k z - f_prev z‖ ≤ stageEpsTarget τ k) ∧
      (∀ z ∈ closedBall (0 : ℂ) (1 + collarRadius τ (k + 1)),
        ‖f_k (F_prev z) - (z + (τ (k + 1) : ℂ))‖ <
          (5 / 8 : ℝ) * collarRadius τ (k + 1) ^ 2 / 2 ^ 20) ∧
      (∀ w ∈ ball (τ k : ℂ) (1 + collarRadius τ (k + 1) + collarRadius τ k / 12),
        ‖deriv f_k w - 1‖ ≤ 1 / 16) ∧
      (∀ z ∈ ball (-(τ k : ℂ)) 3, ‖f_k z - val_neg_k‖ ≤ stageEpsTarget τ k) ∧
      (∀ a ∈ unitCircleNet τ k, Set.MapsTo f_k
        (ball (F_prev a) (collarRadius τ k ^ 2 / 2 ^ 19))
        (closedBall (-(τ 1 : ℂ)) (1 / 4))) ∧
      (∀ z : ℂ, 2 * τ k ≤ ‖z‖ →
        ‖f_k z‖ ≤ Real.exp 1 * (2 + 2 * ‖z‖ ^ 2) * Q ‖z‖ * I_curr * Real.exp (2⁻¹ * φ ‖z‖)) := by
  intro K I_curr
  have hτk_gt : 1000 < τ k := collar_seq_tau_gt_thousand hτ hk
  have hτk_pos : 0 < τ k := by linarith
  have hτ1_pos : 0 < τ 1 := by linarith [collar_seq_tau_gt_thousand hτ le_rfl]
  have hτk1_pos : 0 < τ (k + 1) := by
    linarith [collar_seq_tau_gt_thousand hτ (by omega : 1 ≤ k + 1)]
  have hρk_pos := (collar_seq_collarRadius_bounds hτ k).1
  have hρk_lt := (collar_seq_collarRadius_bounds hτ k).2.1
  have hρk1_pos := (collar_seq_collarRadius_bounds hτ (k + 1)).1
  have hρk1_lt := (collar_seq_collarRadius_bounds hτ (k + 1)).2.1
  have hmb := collar_seq_midRadius_bounds hτ k
  have hrk_gt1 : 1 < midRadius τ k := by linarith [hmb.1]
  have hrk_lt2 : midRadius τ k < 2 := hmb.2.2.1
  have hrk_pos : 0 < midRadius τ k := by linarith
  obtain ⟨g_k, hg_diff, hg_net, hg_inv, hg_der, hg_max⟩ :=
    h_gk_thm τ hτ hT1 k hk hρ_next F_prev hF_diff hF_approx
  let H_k : ℂ → ℂ := fun z ↦
    (midRadius τ k : ℂ) * g_k ((z - (τ k : ℂ)) / (midRadius τ k : ℂ))
  let δ_k : ℝ := stageShrinkDelta τ k
  have hδ_pos : 0 < δ_k := by dsimp [δ_k, stageShrinkDelta]; positivity
  have hδ_le_half : δ_k ≤ 1 / 2 := by
    dsimp [δ_k, stageShrinkDelta]
    have hnum : collarRadius τ (k + 1) ^ 2 ≤ 1 := by nlinarith
    have hden : (2 : ℝ) ≤ (2 : ℝ) ^ 24 * (τ (k + 1) + τ k + τ 1 + 10) := by nlinarith
    exact (div_le_div₀ (by positivity) hnum (by positivity) hden)
  let H_s : ℂ → ℂ := fun z ↦ ((1 - δ_k : ℝ) : ℂ) * H_k z + (δ_k : ℂ) * z
  have hH_k_diff : Differentiable ℂ H_k :=
    (differentiable_const _).mul (hg_diff.comp ((differentiable_id.sub_const _).div_const _))
  have hH_s_diff : Differentiable ℂ H_s :=
    ((differentiable_const _).mul hH_k_diff).add ((differentiable_const _).mul differentiable_id)
  let h_k : ℂ → ℂ := stageModelMap (τ k) f_prev H_s val_neg_k
  have hh_hol : DifferentiableOn ℂ h_k (stageUhol (τ k)) :=
    differentiableOn_stageModelMap hτk_pos hf_prev_diff hH_s_diff val_neg_k
  obtain ⟨u_k, hu_psh, hu_out, hu_in, hu_zero, hu_punc, _⟩ :=
    exists_two_disc_puncture_log_tangent (τ := τ k) (r_p := r_p) (m := m_p)
      (u_outer := fun z ↦ φ ‖z‖) (g := g) (g' := g')
      hτk_pos (by linarith) hr_p4 hm_p hφ_cont hφ_psh hφ_c2
      (fun z h1 h2 ↦ hφ_log ‖z‖ h1 h2) hg_deriv hg'_mono hg'_pos
  obtain ⟨χ, hχ_c, _, hχ1_0, hχ1_p, hχ1_n, hχ0, hχ_supp, hχ_grad⟩ := h_cut_thm τ k hτk_pos
  have hpt_bd : ∀ z ∈
      (ball (0 : ℂ) ((11 / 36 : ℝ) * τ k) \ ball (0 : ℂ) ((10 / 36 : ℝ) * τ k)) ∪
        (ball (τ k : ℂ) ((11 / 36 : ℝ) * τ k) \ ball (τ k : ℂ) ((10 / 36 : ℝ) * τ k)) ∪
        (ball (-(τ k : ℂ)) ((11 / 36 : ℝ) * τ k) \ ball (-(τ k : ℂ)) ((10 / 36 : ℝ) * τ k)),
      ‖h_k z‖ ^ 2 * Real.exp (-φ ‖z‖) ≤
        (2 * Real.exp 1 * (1 + τ k ^ 2) * Q (τ k) * I_prev) ^ 2 := by
    have hQk : 1 ≤ Q (τ k) := hQ_ge1 (τ k) (by linarith only [hτk_gt])
    have hfac_ge1 : 1 ≤ 2 * Real.exp 1 * (1 + τ k ^ 2) * Q (τ k) * I_prev := by
      have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have h1t : 1 ≤ 1 + τ k ^ 2 := by nlinarith only [sq_nonneg (τ k)]
      have hA : 1 ≤ 2 * Real.exp 1 := by linarith only [he]
      have hB : 1 ≤ 2 * Real.exp 1 * (1 + τ k ^ 2) := by nlinarith only [hA, h1t]
      have hC : 1 ≤ 2 * Real.exp 1 * (1 + τ k ^ 2) * Q (τ k) := by nlinarith only [hB, hQk]
      nlinarith only [hC, hIp]
    rintro z ((hz | hz) | hz)
    · dsimp only [h_k]; rw [stageModelMap_zero hz.1]
      have h1 : (10 / 36 : ℝ) * τ k ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hz.2)
      have h2 : ‖z‖ < (11 / 36 : ℝ) * τ k := mem_ball_zero_iff.mp hz.1
      have hf_le := hf_prev_ann z h1 h2
      have hQ_le : Q ‖z‖ ≤ Q (τ k) :=
        hQ_mono (mem_Ici.mpr (by linarith only [h1, hτk_pos]))
          (mem_Ici.mpr (by linarith only [hτk_pos])) (by linarith only [h2, hτk_pos])
      have h2z : 2 + 2 * ‖z‖ ^ 2 ≤ 2 * (1 + τ k ^ 2) := by
        have hsq : ‖z‖ ^ 2 ≤ τ k ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg z) (by linarith only [h2, hτk_pos]) 2
        linarith only [hsq]
      have hQ_nn : 0 ≤ Q ‖z‖ := by
        linarith only [hQ_ge1 ‖z‖ (by linarith only [h1, hτk_pos])]
      have hnorm_le : ‖f_prev z‖ ≤
          (2 * Real.exp 1 * (1 + τ k ^ 2) * Q (τ k) * I_prev) * Real.exp (2⁻¹ * φ ‖z‖) := by
        refine hf_le.trans ?_
        have hmul1 : Real.exp 1 * (2 + 2 * ‖z‖ ^ 2) * Q ‖z‖ * I_prev ≤
            2 * Real.exp 1 * (1 + τ k ^ 2) * Q (τ k) * I_prev := by
          have hstep1 : (2 + 2 * ‖z‖ ^ 2) * Q ‖z‖ ≤ (2 * (1 + τ k ^ 2)) * Q (τ k) :=
            mul_le_mul h2z hQ_le hQ_nn (by positivity)
          have hstep2 := mul_le_mul_of_nonneg_left hstep1 (Real.exp_pos 1).le
          have hstep3 := mul_le_mul_of_nonneg_right hstep2 (by linarith only [hIp] : 0 ≤ I_prev)
          linarith only [hstep3]
        exact mul_le_mul_of_nonneg_right hmul1 (Real.exp_pos _).le
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      rw [mul_pow, ← Real.exp_nat_mul] at hsq
      have hexp_mul : Real.exp (((2 : ℕ) : ℝ) * (2⁻¹ * φ ‖z‖)) * Real.exp (-φ ‖z‖) = 1 := by
        rw [← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
      calc ‖f_prev z‖ ^ 2 * Real.exp (-φ ‖z‖)
          ≤ (2 * Real.exp 1 * (1 + τ k ^ 2) * Q (τ k) * I_prev) ^ 2 *
              Real.exp (((2 : ℕ) : ℝ) * (2⁻¹ * φ ‖z‖)) * Real.exp (-φ ‖z‖) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
        _ = (2 * Real.exp 1 * (1 + τ k ^ 2) * Q (τ k) * I_prev) ^ 2 := by
            rw [mul_assoc, hexp_mul, mul_one]
    · dsimp only [h_k]; rw [stageModelMap_pos hτk_pos hz.1]
      have h2 : ‖z - (τ k : ℂ)‖ < (11 / 36 : ℝ) * τ k := by
        simpa [mem_ball, dist_eq_norm] using hz.1
      have hzn_lo : (25 / 36 : ℝ) * τ k ≤ ‖z‖ := by
        have h := norm_sub_norm_le (τ k : ℂ) z
        rw [norm_sub_rev (τ k : ℂ) z, Complex.norm_real, Real.norm_of_nonneg hτk_pos.le] at h
        linarith only [h, h2]
      have hzn_hi : ‖z‖ ≤ 2 * τ k := by
        have h := norm_le_norm_add_norm_sub' z (τ k : ℂ)
        rw [Complex.norm_real, Real.norm_of_nonneg hτk_pos.le] at h; linarith only [h, h2, hτk_pos]
      have hw_cb : (z - (τ k : ℂ)) / (midRadius τ k : ℂ) ∈ closedBall (0 : ℂ) (τ k / 3) := by
        rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le,
          div_le_iff₀ hrk_pos]
        nlinarith only [h2, hrk_gt1, hτk_pos]
      have hHk_le : ‖H_k z‖ ≤ τ (k + 1) +
          2 * (τ k / 3 + 1) ^ (localConstD / scaleGap τ k * Real.exp (1 / scaleGap τ k)) := by
        dsimp [H_k]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
        have hg_le := (Complex.norm_le_maxModulus_of_mem_closedBall hg_diff hw_cb).trans hg_max
        have hmul := mul_le_mul_of_nonneg_left hg_le hrk_pos.le
        rw [mul_add, mul_div_cancel₀ _ hrk_pos.ne'] at hmul
        have hpow_nn : 0 ≤ (τ k / 3 + 1) ^
            (localConstD / scaleGap τ k * Real.exp (1 / scaleGap τ k)) := by positivity
        nlinarith only [hmul, hrk_lt2, hpow_nn]
      have hHs_le : ‖H_s z‖ ≤ τ (k + 1) +
          2 * (τ k / 3 + 1) ^ (localConstD / scaleGap τ k * Real.exp (1 / scaleGap τ k)) +
          2 * τ k := by
        dsimp [H_s]
        have htri := norm_add_le (((1 - δ_k : ℝ) : ℂ) * H_k z) ((δ_k : ℂ) * z)
        have hna : ‖((1 - δ_k : ℝ) : ℂ) * H_k z‖ = (1 - δ_k) * ‖H_k z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hδ_le_half])]
        have hnb : ‖(δ_k : ℂ) * z‖ = δ_k * ‖z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
        rw [hna, hnb] at htri
        have h1 : (1 - δ_k) * ‖H_k z‖ ≤ ‖H_k z‖ := by nlinarith only [hδ_pos, norm_nonneg (H_k z)]
        have h2' : δ_k * ‖z‖ ≤ ‖z‖ := by nlinarith only [hδ_le_half, norm_nonneg z]
        linarith only [htri, h1, h2', hHk_le, hzn_hi]
      have hsq_le : ‖H_s z‖ ^ 2 ≤ Real.exp (φ ‖z‖) :=
        (pow_le_pow_left₀ (norm_nonneg _) hHs_le 2).trans
          (h_gk_dom.trans (Real.exp_le_exp.mpr
            (hφ_mono (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (norm_nonneg z)) hzn_lo)))
      have hle1 : ‖H_s z‖ ^ 2 * Real.exp (-φ ‖z‖) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact hsq_le
      exact hle1.trans (by nlinarith only [hfac_ge1])
    · dsimp only [h_k]; rw [stageModelMap_neg hτk_pos hz.1]
      have h2 : ‖z - -(τ k : ℂ)‖ < (11 / 36 : ℝ) * τ k := by
        simpa [mem_ball, dist_eq_norm] using hz.1
      have hzn_lo : (25 / 36 : ℝ) * τ k ≤ ‖z‖ := by
        have h := norm_sub_norm_le (-(τ k : ℂ)) z
        rw [norm_sub_rev (-(τ k : ℂ)) z, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hτk_pos.le] at h
        linarith only [h, h2]
      have hsq_le : ‖val_neg_k‖ ^ 2 ≤ (1 + τ k ^ 2) ^ 2 * Real.exp (φ ‖z‖) :=
        h_val_dom.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr
            (hφ_mono (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (norm_nonneg z)) hzn_lo))
          (by positivity))
      have hle_t : ‖val_neg_k‖ ^ 2 * Real.exp (-φ ‖z‖) ≤ (1 + τ k ^ 2) ^ 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; exact hsq_le
      have hcomp : (1 + τ k ^ 2) ≤ 2 * Real.exp 1 * (1 + τ k ^ 2) * Q (τ k) * I_prev := by
        have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        have h1t : 0 ≤ 1 + τ k ^ 2 := by nlinarith only [sq_nonneg (τ k)]
        have h2e : 1 ≤ 2 * Real.exp 1 := by linarith only [he]
        have hqI : 1 ≤ Q (τ k) * I_prev := by nlinarith only [hQk, hIp]
        have h2eqI : 1 ≤ 2 * Real.exp 1 * (Q (τ k) * I_prev) := by nlinarith only [h2e, hqI]
        nlinarith only [h1t, h2eqI]
      exact hle_t.trans (pow_le_pow_left₀ (by positivity) hcomp 2)
  have hu_eq' : ∀ z : ℂ, τ k / 4 < ‖z‖ → z ∉ ball (τ k : ℂ) (τ k / 4) →
      z ∉ ball (-(τ k : ℂ)) (τ k / 4) → u_k z = (φ ‖z‖ : EReal) := fun z hz h1 h2 ↦
    hu_out z hz (fun hm ↦ h1 (Metric.ball_subset_ball hr_p4 hm))
      (fun hm ↦ h2 (Metric.ball_subset_ball hr_p4 hm))
  obtain ⟨hg_bot, hg_int, hg_bound⟩ :=
    stage_dbar_l2_estimate hC_χ hτk_gt (hQ_ge1 (τ k) (by linarith only [hτk_pos])) hIp hχ_c hχ_supp
      hχ_grad hh_hol hφ_cont hu_eq' hpt_bd
  have hU_open : IsOpen (stageUhol (τ k)) := (isOpen_ball.union isOpen_ball).union isOpen_ball
  have hχ_c1 : ContDiff ℝ 1 χ := hχ_c.of_le (by simp)
  have hU_supp : tsupport (fderiv ℝ χ) ⊆ stageUhol (τ k) := by
    refine hχ_supp.trans ?_
    rintro z ((hz | hz) | hz)
    · exact Or.inl (Or.inl hz.1)
    · exact Or.inl (Or.inr hz.1)
    · exact Or.inr hz.1
  have hI_curr_nn : 0 ≤ I_curr := by
    have hQk := hQ_ge1 (τ k) (by linarith only [hτk_pos]); dsimp [I_curr, K]; positivity
  obtain ⟨f_k, hf_k_diff, hf_int, hf_ext⟩ :=
    exists_entire_dbar_approx_ball hχ_c1 hU_open hχ0 hU_supp hh_hol hu_psh hI_curr_nn
      hg_bot hg_int hg_bound
  have hsSup_le : ∀ c ∈ ({(τ k : ℂ), -(τ k : ℂ)} : Set ℂ),
      sSup ((fun z : ℂ ↦ φ ‖z‖) '' closedBall c r_p) ≤ φ (τ k + r_p) := by
    intro c hc
    have hcn : ‖c‖ = τ k := by
      rcases hc with rfl | rfl <;>
        simp [Complex.norm_real, Real.norm_of_nonneg hτk_pos.le]
    refine csSup_le ((nonempty_closedBall.mpr (by linarith only [hr_p0])).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hwn : ‖w‖ ≤ τ k + r_p := by
      have h := norm_le_norm_add_norm_sub' w c
      rw [hcn] at h; linarith only [h, mem_closedBall_iff_norm.mp hw]
    exact hφ_mono (mem_Ici.mpr (norm_nonneg w))
      (mem_Ici.mpr (by linarith only [hτk_pos, hr_p0])) hwn
  have hu_le_zero : ∀ w ∈ ball (0 : ℂ) (R_sp + 1), u_k w ≠ ⊥ →
      Real.exp ((2⁻¹ : ℝ) * (u_k w).toReal) ≤ Real.exp (-D_k / 2) := by
    intro w hw hw_bot
    have hw_ne0 : w ≠ 0 := fun h0 ↦ hw_bot (h0 ▸ hu_zero)
    have hwn : ‖w‖ < R_sp + 1 := mem_ball_zero_iff.mp hw
    rw [hu_in w hw_ne0 (by linarith only [hwn, hR_sp_hi, hτk_pos]), EReal.toReal_coe]
    refine Real.exp_le_exp.mpr ?_
    have hmono_tan : logTangentFn g g' (Real.log (τ k / 4)) (Real.log ‖w‖) ≤
        logTangentFn g g' (Real.log (τ k / 4)) (Real.log (R_sp + 1)) := by
      set s₀ := Real.log (τ k / 4)
      have hlog : Real.log ‖w‖ ≤ Real.log (R_sp + 1) :=
        Real.log_le_log (norm_pos_iff.mpr hw_ne0) hwn.le
      have hg_mono : MonotoneOn g (Ici s₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici s₀) ?_ ?_ ?_
        · exact fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
        · exact fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [(hg_deriv s (interior_subset hs)).deriv]
          exact hg'_pos.le.trans (hg'_mono le_rfl (interior_subset hs) (interior_subset hs))
      simp only [logTangentFn_apply]
      split_ifs with h1 h2 h2
      · nlinarith only [hlog, hg'_pos]
      · exact (show g s₀ + g' s₀ * (Real.log ‖w‖ - s₀) ≤ g s₀ by nlinarith only [h1, hg'_pos]).trans
          (hg_mono le_rfl (le_of_not_ge h2) (le_of_not_ge h2))
      · exfalso; linarith only [h1, h2, hlog]
      · exact hg_mono (le_of_not_ge h1) (le_of_not_ge h2) hlog
    linarith only [hmono_tan, hdrop_tan]
  have hu_le_pm : ∀ c ∈ ({(τ k : ℂ), -(τ k : ℂ)} : Set ℂ), ∀ w ∈ ball c 4, u_k w ≠ ⊥ →
      Real.exp ((2⁻¹ : ℝ) * (u_k w).toReal) ≤ Real.exp (-D_k / 2) := by
    intro c hc w hw hw_bot
    have hδ_mem : 4 / r_p ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one (by linarith only [hr_p0])).mpr hr_p0⟩
    have hw' : w ∈ ball c ((4 / r_p) * r_p) := by rwa [div_mul_cancel₀ _ (by linarith only [hr_p0])]
    have hle := hu_punc c hc (4 / r_p) hδ_mem w hw'
    rw [one_div_div] at hle
    have hreal : (u_k w).toReal ≤ -D_k := by
      have h1 := EReal.toReal_le_toReal hle hw_bot (EReal.coe_ne_top _)
      rw [EReal.toReal_coe] at h1
      linarith only [h1, hsSup_le c hc, hdrop_punc]
    exact Real.exp_le_exp.mpr (by linarith only [hreal])
  have hf_zero_bd : ∀ z ∈ closedBall (0 : ℂ) R_sp, ‖f_k z - f_prev z‖ ≤ stageEpsTarget τ k := by
    intro z hz
    have hzn : ‖z‖ ≤ R_sp := mem_closedBall_zero_iff.mp hz
    have hsub_in : ball z 1 ⊆ ball (0 : ℂ) (R_sp + 1) := fun w hw ↦ by
      rw [mem_ball_zero_iff]
      linarith only [norm_le_norm_add_norm_sub' w z, hzn, mem_ball_iff_norm.mp hw]
    have h1 := hf_int z 1 one_pos (le_max_left _ _)
      (fun w hw ↦ hχ1_0 w (Metric.ball_subset_ball hR_sp_hi.le (hsub_in hw)))
      (Real.exp (-D_k / 2)) (Real.exp_pos _).le (fun w hw ↦ hu_le_zero w (hsub_in hw))
    dsimp only [h_k] at h1
    rw [stageModelMap_zero (mem_ball_zero_iff.mpr (by linarith only [hzn, hR_sp_hi, hτk_pos])),
      div_one] at h1
    have h2z : 2 + 2 * ‖z‖ ^ 2 ≤ (2 + 2 * τ k ^ 2) * 4 := by
      have hsq : ‖z‖ ^ 2 ≤ τ k ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg z) (by linarith only [hzn, hR_sp_hi, hτk_pos]) 2
      nlinarith only [hsq]
    exact h1.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2z hI_curr_nn) (Real.exp_pos _).le).trans hdrop_err)
  have hf_pm_bd : ∀ c ∈ ({(τ k : ℂ), -(τ k : ℂ)} : Set ℂ), ∀ z ∈ ball c 3,
      ‖f_k z - h_k z‖ ≤ stageEpsTarget τ k := by
    intro c hc z hz
    have hsub4 : ball z 1 ⊆ ball c 4 := fun w hw ↦ by
      rw [mem_ball] at hw hz ⊢; linarith only [dist_triangle w z c, hw, hz]
    have hsub_in : ball z 1 ⊆ ball c ((10 / 36 : ℝ) * τ k) :=
      hsub4.trans (Metric.ball_subset_ball (by linarith only [hτk_gt]))
    have hχ_one : ∀ w ∈ ball z 1, χ w = 1 := fun w hw ↦ by
      rcases hc with rfl | rfl
      · exact hχ1_p w (hsub_in hw)
      · exact hχ1_n w (hsub_in hw)
    have h1 := hf_int z 1 one_pos (le_max_left _ _) hχ_one
      (Real.exp (-D_k / 2)) (Real.exp_pos _).le (fun w hw ↦ hu_le_pm c hc w (hsub4 hw))
    rw [div_one] at h1
    have hcn : ‖c‖ = τ k := by
      rcases hc with rfl | rfl <;> simp [Complex.norm_real, Real.norm_of_nonneg hτk_pos.le]
    have hzn : ‖z‖ ≤ 2 * τ k := by
      have h := norm_le_norm_add_norm_sub' z c
      rw [hcn] at h; linarith only [h, mem_ball_iff_norm.mp hz, hτk_gt]
    have h2z : 2 + 2 * ‖z‖ ^ 2 ≤ (2 + 2 * τ k ^ 2) * 4 := by
      have hsq : ‖z‖ ^ 2 ≤ (2 * τ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzn 2
      nlinarith only [hsq]
    exact h1.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2z hI_curr_nn) (Real.exp_pos _).le).trans hdrop_err)
  have hf_pos_bd : ∀ z ∈ ball (τ k : ℂ) 3, ‖f_k z - H_s z‖ ≤ stageEpsTarget τ k := fun z hz ↦ by
    have h := hf_pm_bd (τ k : ℂ) (by simp) z hz
    dsimp only [h_k] at h
    rwa [stageModelMap_pos hτk_pos (Metric.ball_subset_ball (by linarith only [hτk_gt]) hz)] at h
  have hf_neg_bd : ∀ z ∈ ball (-(τ k : ℂ)) 3, ‖f_k z - val_neg_k‖ ≤ stageEpsTarget τ k :=
    fun z hz ↦ by
      have h := hf_pm_bd (-(τ k : ℂ)) (by simp) z hz
      dsimp only [h_k] at h
      rwa [stageModelMap_neg hτk_pos (Metric.ball_subset_ball (by linarith only [hτk_gt]) hz)] at h
  obtain ⟨hf_Fprev, hf_der, hf_net⟩ :=
    stage_step_pos_bounds hτ hk hg_diff hf_k_diff hF_approx hg_net hg_inv hg_der hf_pos_bd
  have hf_ext_bd : ∀ z : ℂ, 2 * τ k ≤ ‖z‖ →
      ‖f_k z‖ ≤ Real.exp 1 * (2 + 2 * ‖z‖ ^ 2) * Q ‖z‖ * I_curr * Real.exp (2⁻¹ * φ ‖z‖) := by
    intro z hz
    have hQz_ge1 : 1 ≤ Q ‖z‖ := hQ_ge1 ‖z‖ (by linarith only [hz, hτk_pos])
    have hQz_pos : 0 < Q ‖z‖ := by linarith only [hQz_ge1]
    let r : ℝ := 1 / Q ‖z‖
    have hr_pos : 0 < r := one_div_pos.mpr hQz_pos
    have hr_le1 : r ≤ 1 := div_le_one_of_le₀ hQz_ge1 hQz_pos.le
    have hw_norm_bounds : ∀ w ∈ ball z r, ‖z‖ - 1 < ‖w‖ ∧ ‖w‖ ≤ ‖z‖ + r := fun w hw ↦ by
      have hd : ‖w - z‖ < r := mem_ball_iff_norm.mp hw
      have hlo := norm_sub_norm_le z w; rw [norm_sub_rev] at hlo
      have hhi := norm_le_norm_add_norm_sub' w z
      exact ⟨by linarith only [hlo, hd, hr_le1], by linarith only [hhi, hd]⟩
    have hw_far : ∀ w ∈ ball z r, 2 * τ k - 1 < ‖w‖ ∧
        ‖w - (τ k : ℂ)‖ ≥ (11 / 36 : ℝ) * τ k ∧ ‖w - -(τ k : ℂ)‖ ≥ (11 / 36 : ℝ) * τ k := by
      intro w hw; have hwn : 2 * τ k - 1 < ‖w‖ := by linarith only [hz, (hw_norm_bounds w hw).1]
      have hp := norm_sub_norm_le w (τ k : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hτk_pos.le] at hp
      have hn := norm_sub_norm_le w (-(τ k : ℂ))
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hτk_pos.le] at hn
      exact ⟨hwn, by linarith only [hp, hwn, hτk_gt], by linarith only [hn, hwn, hτk_gt]⟩
    have hχ_zero_ball : ∀ w ∈ ball z r, χ w = 0 := fun w hw ↦ by
      have ⟨hwn, hp, hn⟩ := hw_far w hw
      refine hχ0 w ?_
      simp only [mem_union, mem_ball, dist_eq_norm, sub_zero, not_or, not_lt]
      exact ⟨⟨by linarith only [hwn, hτk_gt], hp⟩, hn⟩
    have hu_ball : ∀ w ∈ ball z r, u_k w ≠ ⊥ →
        Real.exp ((2⁻¹ : ℝ) * (u_k w).toReal) ≤ Real.exp 1 * Real.exp (2⁻¹ * φ ‖z‖) := by
      intro w hw _; have ⟨hwn, hp, hn⟩ := hw_far w hw
      have huw : u_k w = (φ ‖w‖ : EReal) := hu_eq' w (by linarith only [hwn, hτk_gt])
        (by rw [mem_ball, dist_eq_norm, not_lt]; linarith only [hp, hτk_gt])
        (by rw [mem_ball, dist_eq_norm, not_lt]; linarith only [hn, hτk_gt])
      rw [huw, EReal.toReal_coe, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hstep := (hφ_mono (mem_Ici.mpr (norm_nonneg w))
        (mem_Ici.mpr (by linarith only [norm_nonneg z, hr_pos])) (hw_norm_bounds w hw).2).trans
        (hφ_step ‖z‖ hz)
      linarith only [hstep]
    have hbd := hf_ext z r hr_pos hr_le1 hχ_zero_ball
      (Real.exp 1 * Real.exp (2⁻¹ * φ ‖z‖)) (by positivity) hu_ball
    rw [show (2 + 2 * ‖z‖ ^ 2) / r = (2 + 2 * ‖z‖ ^ 2) * Q ‖z‖ by
      dsimp [r]; rw [one_div, div_inv_eq_mul]] at hbd
    exact hbd.trans_eq (by ring)
  exact ⟨f_k, hf_k_diff, hf_zero_bd, hf_Fprev, hf_der, hf_neg_bd, hf_net, hf_ext_bd⟩

/-! ### 3. Unified Radial-Weight Stage Recursion Theorem -/

/-- Unified stage-recursion engine for radial plurisubharmonic outer weights `z ↦ φ ‖z‖`:
produces a single universal threshold `T_stage > exp (exp 8)` and constant `K_stage ≥ 1` such that
any `IsCollarScaleSeq τ` with `T_stage < τ 1` and compatible radial outer weight `(φ, g, g', Q)`,
puncture data `(r_p, m_p, D_p, R_split)`, and target values `val_neg` yields an entire function
`f : ℂ → ℂ` with `Metric.ball 0 1` as a wandering domain, univalent iterates, `-τ k` value
targeting, and two-region annulus bounds on `2 * τ (k - 1) ≤ ‖z‖ ≤ 2 * τ k`. -/
theorem exists_wandering_of_radial_weight :
    ∃ T_stage > Real.exp (Real.exp 8), ∃ K_stage ≥ (1 : ℝ),
      ∀ {τ : ℕ → ℝ} (_hτ : IsCollarScaleSeq τ) (_hT1 : T_stage < τ 1)
        (_hρ_next : ∀ k ≥ 1, 1 / collarRadius τ (k + 1) ≤ Real.log (τ (k + 1)))
        {φ g g' Q : ℝ → ℝ}
        (_hφ_nonneg : ∀ r ≥ 0, 0 ≤ φ r)
        (_hφ_mono : MonotoneOn φ (Ici 0))
        (_hφ_cont : Continuous (fun z : ℂ ↦ φ ‖z‖))
        (_hφ_psh : IsPlurisubharmonicOn (fun z : ℂ ↦ (φ ‖z‖ : EReal)) Set.univ)
        (_hφ_log : ∀ r : ℝ, τ 1 / 4 ≤ r → φ r = g (Real.log r))
        (_hg_deriv : ∀ s, Real.log (τ 1 / 4) ≤ s → HasDerivAt g (g' s) s)
        (_hg'_mono : MonotoneOn g' (Ici (Real.log (τ 1 / 4))))
        (_hg'_pos : 0 < g' (Real.log (τ 1 / 4)))
        (_hQ_ge1 : ∀ R ≥ τ 1 / 4, 1 ≤ Q R)
        (_hQ_mono : MonotoneOn Q (Ici (τ 1 / 4)))
        (_hφ_step : ∀ R ≥ 2 * τ 1, φ (R + 1 / Q R) ≤ φ R + 2)
        {r_p m_p D_p R_split : ℕ → ℝ} {val_neg : ℕ → ℂ}
        (_hr_p0 : ∀ k ≥ 1, 4 < r_p k)
        (_hr_p4 : ∀ k ≥ 1, r_p k ≤ τ k / 4)
        (_hm_p : ∀ k ≥ 1, 0 ≤ m_p k)
        (_hR_sp_lo1 : 2 ≤ R_split 1)
        (_hR_sp_lo : ∀ k ≥ 2, 2 * τ (k - 1) + 1 ≤ R_split k)
        (_hR_sp_hi : ∀ k ≥ 1, R_split k + 1 < (10 / 36 : ℝ) * τ k)
        (_hφ_c2 : ∀ k ≥ 1, ∀ c ∈ ({(τ k : ℂ), -(τ k : ℂ)} : Set ℂ),
          ContDiffOn ℝ 2 (fun z : ℂ ↦ φ ‖z‖) (ball c (r_p k)) ∧
            ∀ z ∈ ball c (r_p k), m_p k ≤ Δ (fun z : ℂ ↦ φ ‖z‖) z)
        (_hdrop_tan : ∀ k ≥ 1,
          logTangentFn g g' (Real.log (τ k / 4)) (Real.log (R_split k + 1)) ≤ -D_p k)
        (_hdrop_punc : ∀ k ≥ 1,
          φ (τ k + r_p k) - punctureConstC * r_p k ^ 2 * m_p k * Real.log (r_p k / 4) ≤ -D_p k)
        (_hdrop_err : ∀ k ≥ 1,
          (2 + 2 * τ k ^ 2) * 4 * stageIseq K_stage τ Q k * Real.exp (-D_p k / 2) ≤
            collarRadius τ (k + 1) ^ 2 / ((2 : ℝ) ^ (k + 28) * (τ (k + 1) + τ k + τ 1 + 10)))
        (_h_gk_dom : ∀ k ≥ 1,
          (τ (k + 1) +
            2 * (τ k / 3 + 1) ^ (localConstD / scaleGap τ k * Real.exp (1 / scaleGap τ k)) +
            2 * τ k) ^ 2 ≤ Real.exp (φ ((25 / 36 : ℝ) * τ k)))
        (_h_val_dom : ∀ k ≥ 2,
          ‖val_neg k‖ ^ 2 ≤ (1 + τ k ^ 2) ^ 2 * Real.exp (φ ((25 / 36 : ℝ) * τ k))),
        ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
          Dynamics.DisjointIterateWanderingDomain f (Metric.ball 0 1) ∧
          (∀ n : ℕ, Set.InjOn (f^[n]) (Metric.ball 0 1)) ∧
          (∀ k ≥ 2, ‖f (-(τ k : ℂ)) - val_neg k‖ < 1 / 2) ∧
          (∀ k ≥ 2, ∀ z : ℂ, 2 * τ (k - 1) ≤ ‖z‖ → ‖z‖ ≤ 2 * τ k →
            (‖z‖ ≤ R_split k →
              ‖f z‖ ≤ Real.exp 1 * (2 + 2 * ‖z‖ ^ 2) * Q ‖z‖ * stageIseq K_stage τ Q (k - 1) *
                Real.exp (2⁻¹ * φ ‖z‖) + 2) ∧
            (R_split k ≤ ‖z‖ →
              ‖f z‖ ≤ Real.exp 1 * (2 + 2 * (2 * τ k) ^ 2) * Q (2 * τ k) *
                stageIseq K_stage τ Q k * Real.exp (2⁻¹ * φ (2 * τ k)) + 1)) := by
  classical
  obtain ⟨T_gk, hT_gk, h_gk_thm⟩ := exists_circle_stage_gk
  obtain ⟨C_χ, hC_χ, h_cut_thm⟩ := exists_stage_cutoff_uniform
  let K_stage : ℝ := 6 * C_χ * Real.exp 1 + 1
  have hK_ge1 : (1 : ℝ) ≤ K_stage := by
    dsimp [K_stage]; linarith only [mul_pos hC_χ (Real.exp_pos 1)]
  refine ⟨T_gk, hT_gk, K_stage, hK_ge1, fun {τ} hτ hT1 hρ_next {φ g g' Q} hφ_nn hφ_mono hφ_cont
    hφ_psh hφ_log hg_deriv hg'_mono hg'_pos hQ_ge1 hQ_mono hφ_step {r_p m_p D_p R_split val_neg}
    hr_p0 hr_p4 hm_p hR_sp_lo1 hR_sp_lo hR_sp_hi hφ_c2 hdrop_tan hdrop_punc hdrop_err
    h_gk_dom h_val_dom ↦ ?_⟩
  have hτ_pos : ∀ k ≥ 1, 0 < τ k := fun k hk ↦ by linarith only [collar_seq_tau_gt_thousand hτ hk]
  have hI_ge1 : ∀ k, 1 ≤ stageIseq K_stage τ Q k := fun k ↦
    one_le_stageIseq hK_ge1 (fun m hm ↦ hQ_ge1 (τ m) (by
      linarith only [collar_seq_tau_mono hτ le_rfl hm, hτ_pos 1 le_rfl])) k
  let Inv : ℕ → (ℂ → ℂ) → Prop := fun k f_k ↦
    Differentiable ℂ f_k ∧
    (∀ j, 1 ≤ j → j ≤ k → ∀ z ∈ closedBall (0 : ℂ) (1 + collarRadius τ j),
      ‖f_k^[j] z - (z + (τ j : ℂ))‖ <
        (2 - (1 / 2 : ℝ) ^ (k - j)) * collarRadius τ j ^ 2 / 2 ^ 20) ∧
    (∀ z ∈ closedBall (0 : ℂ) (1 + collarRadius τ (k + 1)),
      ‖f_k^[k + 1] z - (z + (τ (k + 1) : ℂ))‖ <
        (3 / 4 : ℝ) * collarRadius τ (k + 1) ^ 2 / 2 ^ 20) ∧
    (∀ j, 1 ≤ j → j ≤ k →
      ∀ w ∈ ball (τ j : ℂ) (1 + collarRadius τ (j + 1) + collarRadius τ j / 12),
        ‖deriv f_k w - 1‖ ≤ (2 - (1 / 2 : ℝ) ^ (k - j)) / 16) ∧
    (∀ z : ℂ, 2 * τ k ≤ ‖z‖ →
      ‖f_k z‖ ≤ Real.exp 1 * (2 + 2 * ‖z‖ ^ 2) * Q ‖z‖ * stageIseq K_stage τ Q k *
        Real.exp (2⁻¹ * φ ‖z‖))
  have hbase : ∃ f₁ : ℂ → ℂ, Inv 1 f₁ ∧
      (∀ z ∈ closedBall (-(τ 1 : ℂ)) (3 / 4), ‖f₁ z - (-(τ 1 : ℂ))‖ ≤ 1 / 4) ∧
      (∀ a ∈ unitCircleNet τ 1, Set.MapsTo f₁
        (closedBall (f₁ a) (collarRadius τ 1 ^ 2 / 2 ^ 24))
        (closedBall (-(τ 1 : ℂ)) (1 / 4))) := by
    have hτ1_gt := collar_seq_tau_gt_thousand hτ le_rfl
    have hρ1_pos := (collar_seq_collarRadius_bounds hτ 1).1
    have hρ1_lt := (collar_seq_collarRadius_bounds hτ 1).2.1
    have hρ2_pos := (collar_seq_collarRadius_bounds hτ 2).1
    have hρ2_lt := (collar_seq_collarRadius_bounds hτ 2).2.1
    have hprev_ann : ∀ z : ℂ, (10 / 36 : ℝ) * τ 1 ≤ ‖z‖ → ‖z‖ < (11 / 36 : ℝ) * τ 1 →
        ‖z + (τ 1 : ℂ)‖ ≤ Real.exp 1 * (2 + 2 * ‖z‖ ^ 2) * Q ‖z‖ * (1 : ℝ) *
          Real.exp (2⁻¹ * φ ‖z‖) := fun z h1 _ ↦ by
      have htri : ‖z + (τ 1 : ℂ)‖ ≤ ‖z‖ + τ 1 := by
        simpa [Complex.norm_real, Real.norm_of_nonneg (hτ_pos 1 le_rfl).le] using
          norm_add_le z (τ 1 : ℂ)
      have hQ1 : 1 ≤ Q ‖z‖ := hQ_ge1 ‖z‖ (by linarith only [h1, hτ1_gt])
      have hexpφ : 1 ≤ Real.exp (2⁻¹ * φ ‖z‖) :=
        Real.one_le_exp (mul_nonneg (by norm_num) (hφ_nn ‖z‖ (norm_nonneg z)))
      calc ‖z + (τ 1 : ℂ)‖ ≤ 2 + 2 * ‖z‖ ^ 2 := htri.trans (by nlinarith only [h1, hτ1_gt])
        _ ≤ Real.exp 1 * (2 + 2 * ‖z‖ ^ 2) * Q ‖z‖ * 1 * Real.exp (2⁻¹ * φ ‖z‖) := by
          have hA := le_mul_of_one_le_left (by positivity : 0 ≤ 2 + 2 * ‖z‖ ^ 2)
            (Real.one_le_exp zero_le_one)
          have hB : Real.exp 1 * (2 + 2 * ‖z‖ ^ 2) ≤
              Real.exp 1 * (2 + 2 * ‖z‖ ^ 2) * Q ‖z‖ * 1 := by
            rw [mul_one]; exact le_mul_of_one_le_right (by positivity) hQ1
          exact (hA.trans hB).trans (le_mul_of_one_le_right (by positivity) hexpφ)
    have hval1 : ‖-(τ 1 : ℂ)‖ ^ 2 ≤ (1 + τ 1 ^ 2) ^ 2 * Real.exp (φ ((25 / 36 : ℝ) * τ 1)) := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (hτ_pos 1 le_rfl).le]
      have h1 := Real.one_le_exp (hφ_nn ((25 / 36 : ℝ) * τ 1) (by linarith only [hτ1_gt]))
      nlinarith only [h1, sq_nonneg (τ 1)]
    have hshift_diff : Differentiable ℂ (fun z : ℂ ↦ z + (τ 1 : ℂ)) :=
      differentiable_id.add_const (τ 1 : ℂ)
    obtain ⟨f₁, hf₁_diff, hf₁_zero, hf₁_Fprev, hf₁_der, hf₁_neg, hf₁_net, hf₁_ext⟩ :=
      exists_stage_step_map hT_gk hC_χ h_gk_thm h_cut_thm hτ hT1 le_rfl (hρ_next 1 le_rfl)
        hφ_mono hφ_cont hφ_psh (fun r h1 _ ↦ hφ_log r h1.le) hg_deriv hg'_mono hg'_pos
        hQ_ge1 hQ_mono hφ_step (hr_p0 1 le_rfl) (hr_p4 1 le_rfl) (hm_p 1 le_rfl) le_rfl
        hR_sp_lo1 (hR_sp_hi 1 le_rfl) (hφ_c2 1 le_rfl) (hdrop_tan 1 le_rfl)
        (hdrop_punc 1 le_rfl)
        (by simpa [stageIseq, K_stage, stageEpsTarget] using hdrop_err 1 le_rfl)
        (h_gk_dom 1 le_rfl) hval1 (f_prev := fun z : ℂ ↦ z + (τ 1 : ℂ))
        (F_prev := fun z : ℂ ↦ z + (τ 1 : ℂ)) hshift_diff hprev_ann hshift_diff.differentiableOn
        (fun z _ ↦ by
          simpa using div_pos (sq_pos_of_pos hρ1_pos) (by positivity : (0 : ℝ) < 2 ^ 20))
    have hε1_lt_ρ2 : stageEpsTarget τ 1 < collarRadius τ 2 ^ 2 / 2 ^ 28 := by
      dsimp [stageEpsTarget]
      have hpow : (2 : ℝ) ^ 28 ≤ (2 : ℝ) ^ (1 + 28) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact div_lt_div_of_pos_left (sq_pos_of_pos hρ2_pos) (by positivity)
        (by nlinarith only [hτ_pos 2 (by omega), hτ1_gt, hpow])
    have hε1_lt_ρ1 : stageEpsTarget τ 1 < collarRadius τ 1 ^ 2 / 2 ^ 24 := by
      have hsq := pow_le_pow_left₀ hρ2_pos.le (collar_seq_collarRadius_anti hτ (by omega : 1 ≤ 2)) 2
      have hdiv := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 2 ^ 28)
      linarith only [hε1_lt_ρ2, hdiv, sq_pos_of_pos hρ1_pos]
    refine ⟨f₁, ⟨hf₁_diff, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro j hj1 hjle z hz; obtain rfl : j = 1 := by omega
      simp only [Nat.sub_self, pow_zero, Function.iterate_one]
      exact (hf₁_zero z (closedBall_subset_closedBall (by linarith only [hρ1_lt, hR_sp_lo1])
        hz)).trans_lt (by linarith only [hε1_lt_ρ1, sq_pos_of_pos hρ1_pos])
    · intro z hz
      have hdiff1 := hf₁_zero z (closedBall_subset_closedBall
        (by linarith only [hρ2_lt, hR_sp_lo1]) hz)
      have hzn : ‖z‖ ≤ 1 + collarRadius τ 2 := mem_closedBall_zero_iff.mp hz
      have hball1 :
          z + (τ 1 : ℂ) ∈ ball (τ 1 : ℂ) (1 + collarRadius τ 2 + collarRadius τ 1 / 12) := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; linarith only [hzn, hρ1_pos]
      have hball2 : f₁ z ∈ ball (τ 1 : ℂ) (1 + collarRadius τ 2 + collarRadius τ 1 / 12) := by
        rw [mem_ball, dist_eq_norm]
        have htri := norm_add_le (f₁ z - (z + (τ 1 : ℂ))) z
        rw [show f₁ z - (z + (τ 1 : ℂ)) + z = f₁ z - (τ 1 : ℂ) by ring] at htri
        nlinarith only [htri, hdiff1, hzn, hε1_lt_ρ1, hρ1_pos, hρ1_lt]
      have hlip : ‖f₁ (f₁ z) - f₁ (z + (τ 1 : ℂ))‖ ≤ 2 * ‖f₁ z - (z + (τ 1 : ℂ))‖ :=
        (convex_ball _ _).norm_image_sub_le_of_norm_deriv_le (fun w _ ↦ hf₁_diff w)
          (fun w hw ↦ by
            have h := hf₁_der w hw
            have htri := norm_le_norm_add_norm_sub' (deriv f₁ w) 1
            rw [norm_one] at htri; linarith only [h, htri])
          hball1 hball2
      have h2 := hf₁_Fprev z hz
      rw [show (1 + 1 : ℕ) = 2 by rfl, Function.iterate_succ_apply', Function.iterate_one]
      have htri := norm_sub_le_norm_sub_add_norm_sub (f₁ (f₁ z)) (f₁ (z + (τ 1 : ℂ)))
        (z + (τ 2 : ℂ))
      linarith only [htri, hlip, hdiff1, h2, hε1_lt_ρ2, sq_pos_of_pos hρ2_pos]
    · intro j hj1 hjle w hw
      obtain rfl : j = 1 := by omega
      simp only [Nat.sub_self, pow_zero]
      linarith only [hf₁_der w hw]
    · intro z hz
      simpa [stageIseq, K_stage] using hf₁_ext z hz
    · intro z hz
      have hball3 : z ∈ ball (-(τ 1 : ℂ)) 3 := closedBall_subset_ball (by norm_num) hz
      have hsq1 : collarRadius τ 1 ^ 2 / 2 ^ 24 < 1 / 4 := by nlinarith only [hρ1_pos, hρ1_lt]
      exact (hf₁_neg z hball3).trans (by linarith only [hε1_lt_ρ1, hsq1])
    · intro a ha w hw
      have ha_norm : ‖a‖ = 1 + collarRadius τ 1 := (unitCircleNet_props hτ 1).2.2.1 a ha
      have ha_R : a ∈ closedBall (0 : ℂ) (R_split 1) := by
        rw [mem_closedBall_zero_iff, ha_norm]; linarith only [hρ1_lt, hR_sp_lo1]
      have hfa := hf₁_zero a ha_R
      have hw_in : w ∈ ball (a + (τ 1 : ℂ)) (collarRadius τ 1 ^ 2 / 2 ^ 19) := by
        rw [mem_ball, dist_eq_norm]
        have htri := norm_sub_le_norm_sub_add_norm_sub w (f₁ a) (a + (τ 1 : ℂ))
        have hw' : ‖w - f₁ a‖ ≤ collarRadius τ 1 ^ 2 / 2 ^ 24 := by
          simpa [mem_closedBall, dist_eq_norm] using hw
        linarith only [htri, hw', hfa, hε1_lt_ρ1, sq_pos_of_pos hρ1_pos]
      exact hf₁_net a ha hw_in
  have hstep : ∀ k ≥ 2, ∀ f_prev : ℂ → ℂ, Inv (k - 1) f_prev →
      ∃ f_k : ℂ → ℂ, Inv k f_k ∧
        (∀ z ∈ closedBall (0 : ℂ) (R_split k), ‖f_k z - f_prev z‖ ≤ stageEpsTarget τ k) ∧
        (‖f_k (-(τ k : ℂ)) - val_neg k‖ ≤ stageEpsTarget τ k) ∧
        (∀ a ∈ unitCircleNet τ k, Set.MapsTo f_k
          (closedBall (f_prev^[k] a) (collarRadius τ k ^ 2 / 2 ^ 24))
          (closedBall (-(τ 1 : ℂ)) (1 / 4))) := by
    intro k hk f_prev ⟨hfp_diff, hfp_all, hfp_next, hfp_der, hfp_ext⟩
    have hk1 : 1 ≤ k := by omega
    have hkm1 : 1 ≤ k - 1 := by omega
    have hk_eq : k - 1 + 1 = k := by omega
    have hτk_gt := collar_seq_tau_gt_thousand hτ hk1
    have hτp_gt := collar_seq_tau_gt_thousand hτ hkm1
    have hτ_gap : 2 * τ (k - 1) ≤ (10 / 36 : ℝ) * τ k := by
      have hsq := collar_seq_sq_le hτ hkm1
      rw [hk_eq] at hsq
      nlinarith only [hsq, hτp_gt]
    have hτ1_le_k : τ 1 / 4 ≤ τ k / 4 := by linarith only [collar_seq_tau_mono hτ le_rfl hk1]
    have hlog_le : Real.log (τ 1 / 4) ≤ Real.log (τ k / 4) :=
      Real.log_le_log (by linarith only [hτ_pos 1 le_rfl]) hτ1_le_k
    have hg'_pos_k : 0 < g' (Real.log (τ k / 4)) :=
      hg'_pos.trans_le (hg'_mono le_rfl hlog_le hlog_le)
    have hprev_ann : ∀ z : ℂ, (10 / 36 : ℝ) * τ k ≤ ‖z‖ → ‖z‖ < (11 / 36 : ℝ) * τ k →
        ‖f_prev z‖ ≤ Real.exp 1 * (2 + 2 * ‖z‖ ^ 2) * Q ‖z‖ *
          stageIseq K_stage τ Q (k - 1) * Real.exp (2⁻¹ * φ ‖z‖) := fun z h1 _ ↦
      hfp_ext z (hτ_gap.trans h1)
    have hF_approx : ∀ z ∈ closedBall (0 : ℂ) (1 + collarRadius τ k),
        ‖f_prev^[k] z - (z + (τ k : ℂ))‖ < collarRadius τ k ^ 2 / 2 ^ 20 := fun z hz ↦ by
      have h := hfp_next z (by rwa [hk_eq])
      rw [hk_eq] at h
      linarith only [h, sq_pos_of_pos (collar_seq_collarRadius_bounds hτ k).1]
    have hdrop_err_k : (2 + 2 * τ k ^ 2) * 4 *
        (K_stage * (1 + τ k ^ 2) * Q (τ k) * stageIseq K_stage τ Q (k - 1)) *
        Real.exp (-D_p k / 2) ≤ stageEpsTarget τ k := by
      have heq : stageIseq K_stage τ Q k =
          K_stage * (1 + τ k ^ 2) * Q (τ k) * stageIseq K_stage τ Q (k - 1) := by
        conv_lhs => rw [← hk_eq, stageIseq_succ, hk_eq]
      rw [← heq]; exact hdrop_err k hk1
    obtain ⟨f_k, hfk_diff, hfk_zero, hfk_Fprev, hfk_der, hfk_neg, hfk_net, hfk_ext⟩ :=
      exists_stage_step_map hT_gk hC_χ h_gk_thm h_cut_thm hτ hT1 hk1 (hρ_next k hk1)
        hφ_mono hφ_cont hφ_psh
        (fun r h1 _ ↦ hφ_log r (hτ1_le_k.trans h1.le))
        (fun s hs ↦ hg_deriv s (hlog_le.trans hs))
        (hg'_mono.mono (Ici_subset_Ici.mpr hlog_le)) hg'_pos_k
        (fun R hR ↦ hQ_ge1 R (hτ1_le_k.trans hR))
        (hQ_mono.mono (Ici_subset_Ici.mpr hτ1_le_k))
        (fun R hR ↦ hφ_step R (by linarith only [hR, collar_seq_tau_mono hτ le_rfl hk1]))
        (hr_p0 k hk1) (hr_p4 k hk1) (hm_p k hk1) (hI_ge1 (k - 1))
        (by linarith only [hR_sp_lo k hk, hτp_gt]) (hR_sp_hi k hk1) (hφ_c2 k hk1)
        (hdrop_tan k hk1) (hdrop_punc k hk1) hdrop_err_k (h_gk_dom k hk1) (h_val_dom k hk)
        hfp_diff hprev_ann (hfp_diff.iterate k).differentiableOn hF_approx
    have hρk1_pos := (collar_seq_collarRadius_bounds hτ (k + 1)).1
    have hρk_pos := (collar_seq_collarRadius_bounds hτ k).1
    have hε_nn : 0 ≤ stageEpsTarget τ k := stageEpsTarget_nonneg hτ hk1
    have hεk_pow : (2 : ℝ) ^ k * stageEpsTarget τ k ≤ collarRadius τ (k + 1) ^ 2 / 2 ^ 28 := by
      dsimp [stageEpsTarget]
      rw [show (2 : ℝ) ^ (k + 28) = (2 : ℝ) ^ k * (2 : ℝ) ^ 28 by rw [pow_add]]
      have hden : (2 : ℝ) ^ 28 ≤ (2 : ℝ) ^ 28 * (τ (k + 1) + τ k + τ 1 + 10) := by
        nlinarith only [hτ_pos (k + 1) (by omega), hτk_gt, hτ_pos 1 le_rfl]
      rw [mul_div_assoc', show (2 : ℝ) ^ k * collarRadius τ (k + 1) ^ 2 /
        ((2 : ℝ) ^ k * (2 : ℝ) ^ 28 * (τ (k + 1) + τ k + τ 1 + 10)) =
        collarRadius τ (k + 1) ^ 2 / ((2 : ℝ) ^ 28 * (τ (k + 1) + τ k + τ 1 + 10)) by
          field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    have hiter_diff : ∀ m, 1 ≤ m → m ≤ k → ∀ z ∈ closedBall (0 : ℂ) (1 + collarRadius τ m),
        ∀ j ≤ m, ‖f_k^[j] z - f_prev^[j] z‖ ≤ ((2 : ℝ) ^ j - 1) * stageEpsTarget τ k := by
      intro m hm1 hmk z hz j hjm
      induction j with
      | zero => simp
      | succ j ih =>
        have ih' := ih (by omega)
        rcases Nat.eq_zero_or_pos j with rfl | hj1
        · rw [Function.iterate_one, Function.iterate_one, pow_one,
            show ((2 : ℝ) - 1) * stageEpsTarget τ k = stageEpsTarget τ k by ring]
          have hρm_lt := (collar_seq_collarRadius_bounds hτ m).2.1
          have hz_R : z ∈ closedBall (0 : ℂ) (R_split k) :=
            closedBall_subset_closedBall (by linarith only [hρm_lt, hτp_gt, hR_sp_lo k hk]) hz
          exact hfk_zero z hz_R
        · have hj_le_p : j ≤ k - 1 := by omega
          have hρj_pos := (collar_seq_collarRadius_bounds hτ j).1
          have hρj_lt := (collar_seq_collarRadius_bounds hτ j).2.1
          have hρm_le_j1 : collarRadius τ m ≤ collarRadius τ (j + 1) :=
            collar_seq_collarRadius_anti hτ (by omega)
          have hρm_le_j : collarRadius τ m ≤ collarRadius τ j :=
            collar_seq_collarRadius_anti hτ (by omega)
          have hz_j : z ∈ closedBall (0 : ℂ) (1 + collarRadius τ j) :=
            closedBall_subset_closedBall (by linarith only [hρm_le_j]) hz
          have hfp_j := hfp_all j hj1 hj_le_p z hz_j
          have h2pow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k - 1 - j) := by positivity
          have hfp_j_bd : ‖f_prev^[j] z - (z + (τ j : ℂ))‖ < collarRadius τ j ^ 2 / 2 ^ 19 := by
            have h1 : (2 - (1 / 2 : ℝ) ^ (k - 1 - j)) * collarRadius τ j ^ 2 / 2 ^ 20 ≤
                2 * collarRadius τ j ^ 2 / 2 ^ 20 := by
              nlinarith only [h2pow_nn, sq_nonneg (collarRadius τ j)]
            linarith only [hfp_j, h1]
          have hzn : ‖z‖ ≤ 1 + collarRadius τ (j + 1) :=
            (mem_closedBall_zero_iff.mp hz).trans (by linarith only [hρm_le_j1])
          have hfp_ball : f_prev^[j] z ∈
              ball (τ j : ℂ) (1 + collarRadius τ (j + 1) + collarRadius τ j / 12) := by
            rw [mem_ball, dist_eq_norm]
            have htri := norm_add_le (f_prev^[j] z - (z + (τ j : ℂ))) z
            rw [show f_prev^[j] z - (z + (τ j : ℂ)) + z = f_prev^[j] z - (τ j : ℂ) by ring] at htri
            nlinarith only [htri, hfp_j_bd, hzn, hρj_pos, hρj_lt]
          have hdiff_small : ‖f_k^[j] z - f_prev^[j] z‖ ≤ collarRadius τ j ^ 2 / 2 ^ 28 := by
            have hρk1_le_j : collarRadius τ (k + 1) ≤ collarRadius τ j :=
              collar_seq_collarRadius_anti hτ (by omega)
            have hsq : collarRadius τ (k + 1) ^ 2 ≤ collarRadius τ j ^ 2 :=
              pow_le_pow_left₀ hρk1_pos.le hρk1_le_j 2
            have h2j : (2 : ℝ) ^ j - 1 ≤ (2 : ℝ) ^ k := by
              have hle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
              linarith only [hle]
            calc ‖f_k^[j] z - f_prev^[j] z‖
                ≤ ((2 : ℝ) ^ j - 1) * stageEpsTarget τ k := ih'
              _ ≤ (2 : ℝ) ^ k * stageEpsTarget τ k := mul_le_mul_of_nonneg_right h2j hε_nn
              _ ≤ collarRadius τ (k + 1) ^ 2 / 2 ^ 28 := hεk_pow
              _ ≤ collarRadius τ j ^ 2 / 2 ^ 28 := div_le_div_of_nonneg_right hsq (by positivity)
          have hfk_ball : f_k^[j] z ∈
              ball (τ j : ℂ) (1 + collarRadius τ (j + 1) + collarRadius τ j / 12) := by
            rw [mem_ball, dist_eq_norm]
            have htri1 := norm_sub_le_norm_sub_add_norm_sub (f_k^[j] z) (f_prev^[j] z) (τ j : ℂ)
            have htri2 := norm_add_le (f_prev^[j] z - (z + (τ j : ℂ))) z
            rw [show f_prev^[j] z - (z + (τ j : ℂ)) + z = f_prev^[j] z - (τ j : ℂ) by ring] at htri2
            nlinarith only [htri1, htri2, hdiff_small, hfp_j_bd, hzn, hρj_pos, hρj_lt]
          have hlip : ‖f_prev (f_k^[j] z) - f_prev (f_prev^[j] z)‖ ≤
              2 * ‖f_k^[j] z - f_prev^[j] z‖ :=
            (convex_ball _ _).norm_image_sub_le_of_norm_deriv_le (fun w _ ↦ hfp_diff w)
              (fun w hw ↦ by
                have h := hfp_der j hj1 hj_le_p w hw
                have htri := norm_le_norm_add_norm_sub' (deriv f_prev w) 1
                rw [norm_one] at htri
                linarith only [h, htri, h2pow_nn])
              hfp_ball hfk_ball
          have hfk_R : f_k^[j] z ∈ closedBall (0 : ℂ) (R_split k) := by
            rw [mem_closedBall_zero_iff]
            have htri := norm_le_norm_add_norm_sub' (f_k^[j] z) (τ j : ℂ)
            rw [Complex.norm_real, Real.norm_of_nonneg (hτ_pos j hj1).le] at htri
            have hτj_le : τ j ≤ τ (k - 1) := collar_seq_tau_mono hτ hj1 hj_le_p
            have hρj1_lt := (collar_seq_collarRadius_bounds hτ (j + 1)).2.1
            linarith only [htri, hτj_le, hρj_lt, hρj1_lt, hτp_gt,
              mem_ball_iff_norm.mp hfk_ball, hR_sp_lo k hk]
          have hstep_f := hfk_zero (f_k^[j] z) hfk_R
          calc ‖f_k^[j + 1] z - f_prev^[j + 1] z‖
              = ‖f_k (f_k^[j] z) - f_prev (f_prev^[j] z)‖ := by simp [Function.iterate_succ_apply']
            _ ≤ ‖f_k (f_k^[j] z) - f_prev (f_k^[j] z)‖ +
                ‖f_prev (f_k^[j] z) - f_prev (f_prev^[j] z)‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ stageEpsTarget τ k + 2 * ‖f_k^[j] z - f_prev^[j] z‖ := add_le_add hstep_f hlip
            _ ≤ stageEpsTarget τ k + 2 * (((2 : ℝ) ^ j - 1) * stageEpsTarget τ k) := by
                linarith only [ih']
            _ = ((2 : ℝ) ^ (j + 1) - 1) * stageEpsTarget τ k := by rw [pow_succ]; ring
    refine ⟨f_k, ⟨hfk_diff, ?_, ?_, ?_, ?_⟩, hfk_zero, hfk_neg _ (mem_ball_self (by norm_num)), ?_⟩
    · intro j hj1 hjk z hz
      have hdiff_j := hiter_diff j hj1 hjk z hz j le_rfl
      have h2j_le :
          ((2 : ℝ) ^ j - 1) * stageEpsTarget τ k ≤ collarRadius τ (k + 1) ^ 2 / 2 ^ 28 := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjk
        exact (mul_le_mul_of_nonneg_right (by linarith only [this]) hε_nn).trans hεk_pow
      rcases eq_or_lt_of_le hjk with rfl | hjlt
      · simp only [Nat.sub_self, pow_zero]
        have h1 := hfp_next z (by rwa [hk_eq])
        rw [hk_eq] at h1
        have hsq : collarRadius τ (j + 1) ^ 2 ≤ collarRadius τ j ^ 2 :=
          pow_le_pow_left₀ hρk1_pos.le (collar_seq_collarRadius_anti hτ (by omega)) 2
        have hdiv := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 2 ^ 28)
        have htri := norm_sub_le_norm_sub_add_norm_sub (f_k^[j] z) (f_prev^[j] z) (z + (τ j : ℂ))
        linarith only [htri, h1, hdiff_j, h2j_le, hdiv,
          sq_pos_of_pos (collar_seq_collarRadius_bounds hτ j).1]
      · have hj_le_p : j ≤ k - 1 := by omega
        have h1 := hfp_all j hj1 hj_le_p z hz
        have hgeom := collar_seq_rho_pow_le hτ (show j ≤ k + 1 by omega)
        have hsq : collarRadius τ (k + 1) ^ 2 ≤
            (1 / 2 : ℝ) ^ (k - j) * collarRadius τ j ^ 2 := by
          have h2 := pow_le_pow_left₀ hρk1_pos.le hgeom 2
          rw [mul_pow, ← pow_mul] at h2
          have hpow_le : (1 / 2 : ℝ) ^ ((k + 1 - j) * 2) ≤ (1 / 2 : ℝ) ^ (k - j) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          exact h2.trans (mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _))
        have hdiff_bd : ‖f_k^[j] z - f_prev^[j] z‖ ≤
            (1 / 2 : ℝ) ^ (k - j) * collarRadius τ j ^ 2 / 2 ^ 20 := by
          have hdiv := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 2 ^ 28)
          have h20 : (1 / 2 : ℝ) ^ (k - j) * collarRadius τ j ^ 2 / 2 ^ 28 ≤
              (1 / 2 : ℝ) ^ (k - j) * collarRadius τ j ^ 2 / 2 ^ 20 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by norm_num)
          exact (hdiff_j.trans h2j_le).trans (hdiv.trans h20)
        have hpow_split : (1 / 2 : ℝ) ^ (k - 1 - j) = 2 * (1 / 2 : ℝ) ^ (k - j) := by
          have : k - j = (k - 1 - j) + 1 := by omega
          rw [this, pow_succ]; ring
        have htri := norm_sub_le_norm_sub_add_norm_sub (f_k^[j] z) (f_prev^[j] z) (z + (τ j : ℂ))
        nlinarith only [htri, h1, hdiff_bd, hpow_split]
    · intro z hz
      have hρ_le : collarRadius τ (k + 1) ≤ collarRadius τ k :=
        collar_seq_collarRadius_anti hτ (by omega)
      have hz_k : z ∈ closedBall (0 : ℂ) (1 + collarRadius τ k) :=
        closedBall_subset_closedBall (by linarith only [hρ_le]) hz
      have hdiff_k := hiter_diff k hk1 le_rfl z hz_k k le_rfl
      have hdiff_k_bd : ‖f_k^[k] z - f_prev^[k] z‖ ≤ collarRadius τ (k + 1) ^ 2 / 2 ^ 28 := by
        have hle : (2 : ℝ) ^ k - 1 ≤ (2 : ℝ) ^ k := by linarith only []
        exact hdiff_k.trans ((mul_le_mul_of_nonneg_right hle hε_nn).trans hεk_pow)
      have hzn : ‖z‖ ≤ 1 + collarRadius τ (k + 1) := mem_closedBall_zero_iff.mp hz
      have hfp_k_bd := hF_approx z hz_k
      have hρk_lt := (collar_seq_collarRadius_bounds hτ k).2.1
      have hfp_ball : f_prev^[k] z ∈
          ball (τ k : ℂ) (1 + collarRadius τ (k + 1) + collarRadius τ k / 12) := by
        rw [mem_ball, dist_eq_norm]
        have htri := norm_add_le (f_prev^[k] z - (z + (τ k : ℂ))) z
        rw [show f_prev^[k] z - (z + (τ k : ℂ)) + z = f_prev^[k] z - (τ k : ℂ) by ring] at htri
        nlinarith only [htri, hfp_k_bd, hzn, hρk_pos, hρk_lt]
      have hfk_ball : f_k^[k] z ∈
          ball (τ k : ℂ) (1 + collarRadius τ (k + 1) + collarRadius τ k / 12) := by
        rw [mem_ball, dist_eq_norm]
        have htri1 := norm_sub_le_norm_sub_add_norm_sub (f_k^[k] z) (f_prev^[k] z) (τ k : ℂ)
        have htri2 := norm_add_le (f_prev^[k] z - (z + (τ k : ℂ))) z
        rw [show f_prev^[k] z - (z + (τ k : ℂ)) + z = f_prev^[k] z - (τ k : ℂ) by ring] at htri2
        have hsq : collarRadius τ (k + 1) ^ 2 ≤ collarRadius τ k ^ 2 :=
          pow_le_pow_left₀ hρk1_pos.le hρ_le 2
        nlinarith only [htri1, htri2, hdiff_k_bd, hsq, hfp_k_bd, hzn, hρk_pos, hρk_lt]
      have hlip : ‖f_k (f_k^[k] z) - f_k (f_prev^[k] z)‖ ≤ 2 * ‖f_k^[k] z - f_prev^[k] z‖ :=
        (convex_ball _ _).norm_image_sub_le_of_norm_deriv_le (fun w _ ↦ hfk_diff w)
          (fun w hw ↦ by
            have h := hfk_der w hw
            have htri := norm_le_norm_add_norm_sub' (deriv f_k w) 1
            rw [norm_one] at htri; linarith only [h, htri])
          hfp_ball hfk_ball
      have hF_step := hfk_Fprev z hz
      rw [Function.iterate_succ_apply']
      have htri := norm_sub_le_norm_sub_add_norm_sub (f_k (f_k^[k] z)) (f_k (f_prev^[k] z))
        (z + (τ (k + 1) : ℂ))
      linarith only [htri, hlip, hdiff_k_bd, hF_step, sq_pos_of_pos hρk1_pos]
    · intro j hj1 hjk w hw
      rcases eq_or_lt_of_le hjk with rfl | hjlt
      · simp only [Nat.sub_self, pow_zero]
        linarith only [hfk_der w hw]
      · have hj_le_p : j ≤ k - 1 := by omega
        have hw_sub : ball w 1 ⊆ closedBall (0 : ℂ) (R_split k) := fun v hv ↦ by
          rw [mem_closedBall_zero_iff]
          have htri1 := norm_le_norm_add_norm_sub' v w
          have htri2 := norm_le_norm_add_norm_sub' w (τ j : ℂ)
          rw [Complex.norm_real, Real.norm_of_nonneg (hτ_pos j hj1).le] at htri2
          have hτj_le : τ j ≤ τ (k - 1) := collar_seq_tau_mono hτ hj1 hj_le_p
          have hρj_lt := (collar_seq_collarRadius_bounds hτ j).2.1
          have hρj1_lt := (collar_seq_collarRadius_bounds hτ (j + 1)).2.1
          linarith only [htri1, htri2, hτj_le, hρj_lt, hρj1_lt, hτp_gt,
            mem_ball_iff_norm.mp hv, mem_ball_iff_norm.mp hw, hR_sp_lo k hk]
        have hcauchy := cauchy_deriv_le_of_ball_bound one_pos
          (hfk_diff.sub hfp_diff).differentiableOn (z₀ := w) (M := stageEpsTarget τ k)
          fun v hv ↦ hfk_zero v (hw_sub hv)
        rw [div_one, ((hfk_diff w).hasDerivAt.sub (hfp_diff w).hasDerivAt).deriv] at hcauchy
        have hε_der : stageEpsTarget τ k ≤ (1 / 2 : ℝ) ^ (k - j) / 16 := by
          dsimp [stageEpsTarget]
          have hnum : collarRadius τ (k + 1) ^ 2 ≤ 1 := by
            have := (collar_seq_collarRadius_bounds hτ (k + 1)).2.1
            nlinarith only [hρk1_pos, this]
          have hpow : (2 : ℝ) ^ (k - j) * 16 ≤ (2 : ℝ) ^ (k + 28) := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          have hden : (2 : ℝ) ^ (k - j) * 16 ≤
              (2 : ℝ) ^ (k + 28) * (τ (k + 1) + τ k + τ 1 + 10) := by
            have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 28) := by positivity
            nlinarith only [hpow, h2p, hτ_pos (k + 1) (by omega), hτk_gt, hτ_pos 1 le_rfl]
          rw [show (1 / 2 : ℝ) ^ (k - j) / 16 = 1 / ((2 : ℝ) ^ (k - j) * 16) by
            rw [one_div_pow, div_div]]
          exact div_le_div₀ (by positivity) hnum (by positivity) hden
        have hpow_split : (1 / 2 : ℝ) ^ (k - 1 - j) = 2 * (1 / 2 : ℝ) ^ (k - j) := by
          have : k - j = (k - 1 - j) + 1 := by omega
          rw [this, pow_succ]; ring
        have hprev_d := hfp_der j hj1 hj_le_p w hw
        have htri := norm_sub_le_norm_sub_add_norm_sub (deriv f_k w) (deriv f_prev w) 1
        linarith only [htri, hcauchy, hε_der, hprev_d, hpow_split]
    · intro z hz
      rw [show stageIseq K_stage τ Q k =
        K_stage * (1 + τ k ^ 2) * Q (τ k) * stageIseq K_stage τ Q (k - 1) by
        conv_lhs => rw [← hk_eq, stageIseq_succ, hk_eq]]
      exact hfk_ext z hz
    · intro a ha w hw
      exact hfk_net a ha (closedBall_subset_ball (by nlinarith only [sq_pos_of_pos hρk_pos]) hw)
  let recState : (n : ℕ) → { g : ℂ → ℂ // Inv (n + 1) g } :=
    Nat.rec ⟨Classical.choose hbase, (Classical.choose_spec hbase).1⟩ fun n prev ↦
      ⟨Classical.choose (hstep (n + 2) (by omega) prev.1 prev.2),
        (Classical.choose_spec (hstep (n + 2) (by omega) prev.1 prev.2)).1⟩
  let fSeq : ℕ → ℂ → ℂ := fun k ↦ if hk : 1 ≤ k then (recState (k - 1)).1 else fun _ ↦ 0
  have hfSeq_inv : ∀ k ≥ 1, Inv k (fSeq k) := fun k hk ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; simpa [fSeq] using (recState n).2
  have hfSeq_step_spec : ∀ k ≥ 2,
      (∀ z ∈ closedBall (0 : ℂ) (R_split k), ‖fSeq k z - fSeq (k - 1) z‖ ≤ stageEpsTarget τ k) ∧
      (‖fSeq k (-(τ k : ℂ)) - val_neg k‖ ≤ stageEpsTarget τ k) ∧
      (∀ a ∈ unitCircleNet τ k, Set.MapsTo (fSeq k)
        (closedBall ((fSeq (k - 1))^[k] a) (collarRadius τ k ^ 2 / 2 ^ 24))
        (closedBall (-(τ 1 : ℂ)) (1 / 4))) := fun k hk ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h1 : fSeq (n + 2) =
        Classical.choose (hstep (n + 2) (by omega) (recState n).1 (recState n).2) := by
      simp [fSeq, recState]
    rw [h1, show fSeq (n + 2 - 1) = (recState n).1 by simp [fSeq]]
    exact (Classical.choose_spec (hstep (n + 2) (by omega) (recState n).1 (recState n).2)).2
  have hf_cauchy : ∀ k ≥ 2, ∀ z ∈ closedBall (0 : ℂ) (2 * τ (k - 1) + 1),
      ‖fSeq k z - fSeq (k - 1) z‖ ≤ collarRadius τ (k + 1) ^ 2 / (2 : ℝ) ^ (k + 25) := by
    intro k hk z hz
    refine ((hfSeq_step_spec k hk).1 z (closedBall_subset_closedBall (hR_sp_lo k hk) hz)).trans ?_
    dsimp [stageEpsTarget]; refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k + 25 ≤ k + 28)
    nlinarith only [hpow, (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 28)),
      hτ_pos (k + 1) (by omega), hτ_pos k (by omega), hτ_pos 1 le_rfl]
  have hf_base_spec := (Classical.choose_spec hbase).2
  have hf1_eq : fSeq 1 = Classical.choose hbase := by simp [fSeq, recState]
  obtain ⟨f, hf_hol, hf_wd, hf_inj, hf_bound⟩ :=
    wandering_of_stage_family hτ (fun k hk ↦ (hfSeq_inv k hk).1) hf_cauchy
      (fun z hz ↦ by
        have h := (hfSeq_inv 1 le_rfl).2.1 1 le_rfl le_rfl z hz
        simp only [Nat.sub_self, pow_zero, Function.iterate_one] at h; linarith only [h])
      (fun k hk z hz ↦ by
        linarith only [(hfSeq_inv k hk).2.2.1 z hz,
          sq_pos_of_pos (collar_seq_collarRadius_bounds hτ (k + 1)).1])
      (fun k hk w hw ↦ by
        have h := (hfSeq_inv k hk).2.2.2.1 k hk le_rfl w hw
        simp only [Nat.sub_self, pow_zero] at h; linarith only [h])
      (by simpa [hf1_eq] using hf_base_spec.1) (by simpa [hf1_eq] using hf_base_spec.2)
      (fun k hk ↦ (hfSeq_step_spec k hk).2.2)
  have hε_lt_quarter : ∀ k ≥ 1, stageEpsTarget τ k < 1 / 4 := fun k hk ↦ by
    dsimp [stageEpsTarget]; have hb := collar_seq_collarRadius_bounds hτ (k + 1)
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 28 ≤ k + 28)
    have hden : (4 : ℝ) < (2 : ℝ) ^ (k + 28) * (τ (k + 1) + τ k + τ 1 + 10) := by
      nlinarith only [hpow, (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 28)),
        hτ_pos (k + 1) (by omega), hτ_pos k hk, hτ_pos 1 le_rfl]
    exact (div_le_div_of_nonneg_right (by nlinarith only [hb.1, hb.2.1])
      (by linarith only [hden])).trans_lt (div_lt_div_of_pos_left one_pos (by norm_num) hden)
  have htail_lt_quarter : ∀ k ≥ 1,
      collarRadius τ (k + 2) ^ 2 / (2 : ℝ) ^ (k + 25) < 1 / 4 := fun k hk ↦ by
    have hb := collar_seq_collarRadius_bounds hτ (k + 2)
    have hnum : collarRadius τ (k + 2) ^ 2 ≤ 1 := by nlinarith only [hb.1, hb.2.1]
    exact (div_le_div₀ (by positivity) hnum (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 26 ≤ k + 25))).trans_lt
      (by norm_num)
  refine ⟨f, hf_hol, hf_wd, hf_inj, fun k hk ↦ ?_, fun k hk z hlo hhi ↦ ?_⟩
  · have hcb : -(τ k : ℂ) ∈ closedBall (0 : ℂ) (2 * τ k + 1) := by
      rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (hτ_pos k (by omega)).le]; linarith only [hτ_pos k (by omega)]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (f (-(τ k : ℂ))) (fSeq k (-(τ k : ℂ))) (val_neg k)
    linarith only [htri, hf_bound k (by omega) (-(τ k : ℂ)) hcb, (hfSeq_step_spec k hk).2.1,
      hε_lt_quarter k (by omega), htail_lt_quarter k (by omega)]
  · have hfk_close :=
      (hf_bound k (by omega) z (by rw [mem_closedBall_zero_iff]; linarith only [hhi])).trans
        (by linarith only [htail_lt_quarter k (by omega)] :
          collarRadius τ (k + 2) ^ 2 / (2 : ℝ) ^ (k + 25) ≤ 1)
    have hfz_le : ‖f z‖ ≤ ‖fSeq k z‖ + 1 := by
      linarith only [norm_le_norm_add_norm_sub' (f z) (fSeq k z), hfk_close]
    refine ⟨fun hz_le ↦ ?_, fun _ ↦ ?_⟩
    · linarith only [hfz_le, norm_le_norm_add_norm_sub' (fSeq k z) (fSeq (k - 1) z),
        (hfSeq_step_spec k hk).1 z (mem_closedBall_zero_iff.mpr hz_le),
        (hfSeq_inv (k - 1) (by omega)).2.2.2.2 z hlo, hε_lt_quarter k (by omega)]
    · have hmax_le : Complex.maxModulus (fSeq k) (2 * τ k) ≤
          Real.exp 1 * (2 + 2 * (2 * τ k) ^ 2) * Q (2 * τ k) * stageIseq K_stage τ Q k *
            Real.exp (2⁻¹ * φ (2 * τ k)) :=
        (Complex.maxModulus_le_iff (hfSeq_inv k (by omega)).1.continuous
          (by linarith only [hτ_pos k (by omega)])).2 fun w hw ↦ by
          have hwn : ‖w‖ = 2 * τ k := mem_sphere_zero_iff_norm.mp hw
          simpa [hwn] using (hfSeq_inv k (by omega)).2.2.2.2 w hwn.ge
      linarith only [hfz_le, Complex.norm_le_maxModulus_of_mem_closedBall
        (hfSeq_inv k (by omega)).1 (mem_closedBall_zero_iff.mpr hhi), hmax_le]

end Papers.arxiv_2511_23343
