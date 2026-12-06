module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Vyguzov, F. S. Stonyakin, "A Fully
   Adaptive Frank-Wolfe Algorithm for Relatively Smooth Problems and Its Application to
   Centralized Distributed Optimization", arXiv:2507.05669 (v2),
   https://arxiv.org/abs/2507.05669. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.RelativeSmoothness
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2507_05669.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sublinear Convergence and Adaptation Analysis for Fully Adaptive Frank–Wolfe

Formalization of Sections 2.1 and 2.2 of Vyguzov and Stonyakin,
*A Fully Adaptive Frank-Wolfe Algorithm for Relatively Smooth Problems and Its Application to
Centralized Distributed Optimization* (`arXiv:2507.05669v2`).

## Main declarations

* `Papers.arxiv_2507_05669.adaptiveFW_acceptance_of_le`: monotonicity of the surrogate
  upper bound under `L ≤ L_k` and `1 < γ_k ≤ γ`.
* `Papers.arxiv_2507_05669.adaptiveFW_inner_loop_terminates_odd` and
  `Papers.arxiv_2507_05669.adaptiveFW_inner_loop_acceptance_odd`: finite termination of the
  exponent backtracking loop on odd iterations.
* `Papers.arxiv_2507_05669.adaptiveFW_inner_loop_terminates_even`: finite termination of the
  smoothness backtracking loop on even iterations even when `γ_k > γ`.
* `Papers.arxiv_2507_05669.IsAlgorithm1IterParams`,
  `Papers.arxiv_2507_05669.IsAlgorithm1ParamSeq`, and
  `Papers.arxiv_2507_05669.algorithm1_param_pos_and_mem_Ioc`: exact one-step and trajectory
  parameter update rules and positivity/interval invariants of Algorithm 1.
* `Papers.arxiv_2507_05669.adaptiveFW_param_bounds` and
  `Papers.arxiv_2507_05669.counterexample_remark1_gamma_min_gt_true`: `L_max` and `γ_min` bounds
  along the trajectory, together with a counterexample showing
  `γ_min > γTrue` when inner checks accept at `γ_k > γTrue`.
* `Papers.arxiv_2507_05669.recurrence_sublinear_bound`: inductive sequence bound
  `h_k ≤ (2 / (k + 2)) ^ (γ - 1) * K`.
* `Papers.arxiv_2507_05669.adaptiveFW_sublinear_rate`: `O(1 / k ^ (γ_min - 1))` sublinear
  convergence rate of Algorithm 1.
* `Papers.arxiv_2507_05669.algorithm1_iter_check_count_le`,
  `Papers.arxiv_2507_05669.adaptiveFW_check_count_bound`,
  `Papers.arxiv_2507_05669.adaptiveFW_check_count_bound_of_two_le`, and
  `Papers.arxiv_2507_05669.counterexample_remark2_check_count_strict_ineq`: per-iteration and
  telescoping `O(N)` bounds on total inner-loop acceptance checks
  and strict-inequality / clipping witnesses.

## Source correspondence

Read against
`FW_rs_distributed_and_full_adaptive_long_version.tex`
(`arXiv:2507.05669v2`, Sections 2.1 and 2.2):

* Algorithm 1 (`FW_rs_distributed_and_full_adaptive_long_version.tex:189-212`) and Remark 1
  (`FW_rs_distributed_and_full_adaptive_long_version.tex:400-402`):
  `adaptiveFW_acceptance_of_le`, `adaptiveFW_inner_loop_terminates_odd`,
  `adaptiveFW_inner_loop_acceptance_odd`, `adaptiveFW_inner_loop_terminates_even`,
  `IsAlgorithm1IterParams`, `IsAlgorithm1ParamSeq`, `algorithm1_param_pos_and_mem_Ioc`,
  `adaptiveFW_param_bounds`, `counterexample_remark1_gamma_min_gt_true`.
* Lemma 3 (`FW_rs_distributed_and_full_adaptive_long_version.tex:275-284`):
  `recurrence_sublinear_bound`.
* Theorem 1, Eq. (12) (`FW_rs_distributed_and_full_adaptive_long_version.tex:324-331`):
  `adaptiveFW_sublinear_rate`.
* Remark 2 (`FW_rs_distributed_and_full_adaptive_long_version.tex:404-414`):
  `algorithm1_iter_check_count_le`,
  `algorithm1_iter_check_count_le_four_of_two_le`,
  `algorithm1_iter_check_count_le_three_of_clip_le`, `adaptiveFW_check_count_bound`,
  `adaptiveFW_check_count_bound_of_two_le`, `counterexample_remark2_check_count_strict_ineq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_05669

open Set Real
open scoped InnerProductSpace BigOperators

/-! ### Inner-loop acceptance, termination, and Algorithm 1 parameter dynamics -/

section InnerLoopAndRemark1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Monotonicity of the adaptive Frank–Wolfe surrogate upper bound: if `f` is `L`-relatively
smooth (`0 ≤ L`) with respect to `h` on convex `Q`, `h` has TSE exponent `γ`,
`0 ≤ bregmanDivergence h s x`, `L ≤ L_k`, and `1 < γ_k ≤ γ`, then the acceptance condition
holds at `α = adaptiveStepSize L_k γ_k (-⟪gf x, s - x⟫_ℝ) (bregmanDivergence h s x)`. -/
theorem adaptiveFW_acceptance_of_le [CompleteSpace H] {Q : Set H} (hQ : Convex ℝ Q)
    {L γ L_k γ_k : ℝ} {h f : H → ℝ} {gf : H → H}
    (hL : 0 ≤ L) (hrs : Optimization.IsRelativelySmoothOn Q L h f)
    (htse : HasTriangleScalingOn Q γ h) (hf : ∀ x ∈ Q, HasGradientAt f (gf x) x)
    {x s : H} (hx : x ∈ Q) (hs : Optimization.IsLinearMinOracle Q (gf x) s)
    (hV : 0 ≤ bregmanDivergence h s x)
    (hL_k_pos : 0 < L_k) (hL_le : L ≤ L_k)
    (hγ_k : 1 < γ_k) (hγ_le : γ_k ≤ γ) :
    let α := adaptiveStepSize L_k γ_k (-⟪gf x, s - x⟫_ℝ) (bregmanDivergence h s x)
    f (x + α • (s - x)) ≤
      f x + α * ⟪gf x, s - x⟫_ℝ + α ^ γ_k * L_k * bregmanDivergence h s x := by
  intro α
  have hα : α ∈ Icc (0 : ℝ) 1 :=
    adaptiveStepSize_mem_Icc hL_k_pos (neg_inner_sub_nonneg_of_isLinearMinOracle hs hx)
  have hbase := relSmooth_tse_step_le hQ hL hrs htse hf hx hs.mem hα
  have hrpow : α ^ γ ≤ α ^ γ_k := by
    rcases eq_or_lt_of_le hα.1 with hα0 | hα_pos
    · rw [← hα0, zero_rpow (by linarith), zero_rpow (by linarith)]
    · exact rpow_le_rpow_of_exponent_ge hα_pos hα.2 hγ_le
  have h1 : α ^ γ * L * bregmanDivergence h s x ≤ α ^ γ_k * L * bregmanDivergence h s x := by
    have hmul := mul_le_mul_of_nonneg_right hrpow (mul_nonneg hL hV)
    linarith [show α ^ γ * L * bregmanDivergence h s x =
        α ^ γ * (L * bregmanDivergence h s x) by ring,
      show α ^ γ_k * L * bregmanDivergence h s x =
        α ^ γ_k * (L * bregmanDivergence h s x) by ring]
  have h2 : α ^ γ_k * L * bregmanDivergence h s x ≤ α ^ γ_k * L_k * bregmanDivergence h s x := by
    have hα_pow_nn : 0 ≤ α ^ γ_k := rpow_nonneg hα.1 _
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL_le hV) hα_pow_nn
    linarith [show α ^ γ_k * L * bregmanDivergence h s x =
        α ^ γ_k * (L * bregmanDivergence h s x) by ring,
      show α ^ γ_k * L_k * bregmanDivergence h s x =
        α ^ γ_k * (L_k * bregmanDivergence h s x) by ring]
  linarith

/-- On odd iterations of Algorithm 1, halving the excess TSE exponent
`γ_m = 1 + (γ_init - 1) / η ^ m` (`η > 1`) reaches `γ_m ∈ (1, 2]` with `γ_m ≤ γ` in
finitely many inner steps. -/
theorem adaptiveFW_inner_loop_terminates_odd {γ γ_init η : ℝ}
    (hγ : 1 < γ) (hγ_init : γ_init ∈ Ioc (1 : ℝ) 2) (hη : 1 < η) :
    ∃ m : ℕ,
      1 + (γ_init - 1) / η ^ m ∈ Ioc (1 : ℝ) 2 ∧
      1 + (γ_init - 1) / η ^ m ≤ γ := by
  have hη_pos : 0 < η := zero_lt_one.trans hη
  have hinv_nn : 0 ≤ η⁻¹ := inv_nonneg.2 hη_pos.le
  have hinv_lt : η⁻¹ < 1 := inv_lt_one_of_one_lt₀ hη
  have hlim : Filter.Tendsto (fun m : ℕ ↦ (γ_init - 1) * (η⁻¹) ^ m)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt).const_mul (γ_init - 1)
  have hev : ∀ᶠ m : ℕ in Filter.atTop, (γ_init - 1) * (η⁻¹) ^ m < γ - 1 :=
    hlim.eventually (gt_mem_nhds (sub_pos.2 hγ))
  obtain ⟨m, hm⟩ := hev.exists
  refine ⟨m, ⟨?_, ?_⟩, ?_⟩
  · have hpos : 0 < (γ_init - 1) / η ^ m := div_pos (sub_pos.2 hγ_init.1) (pow_pos hη_pos m)
    linarith
  · have hpow_ge : (1 : ℝ) ≤ η ^ m := one_le_pow₀ hη.le
    have hdiv_le : (γ_init - 1) / η ^ m ≤ γ_init - 1 :=
      div_le_self (sub_nonneg.2 hγ_init.1.le) hpow_ge
    linarith [hγ_init.2]
  · have heq : (γ_init - 1) / η ^ m = (γ_init - 1) * (η⁻¹) ^ m := by
      rw [div_eq_mul_inv, inv_pow]
    linarith

/-- Combining `adaptiveFW_inner_loop_terminates_odd` with `adaptiveFW_acceptance_of_le`: when
`0 ≤ L ≤ L_init` (`0 < L_init`), on odd iterations `γ_m = 1 + (γ_init - 1) / η ^ m` reaches
`γ_m ∈ (1, 2]` with `γ_m ≤ γ` and satisfies the acceptance inequality in finitely many steps. -/
theorem adaptiveFW_inner_loop_acceptance_odd [CompleteSpace H] {Q : Set H} (hQ : Convex ℝ Q)
    {L γ L_init γ_init η : ℝ} {h f : H → ℝ} {gf : H → H}
    (hL : 0 ≤ L) (hrs : Optimization.IsRelativelySmoothOn Q L h f)
    (htse : HasTriangleScalingOn Q γ h) (hf : ∀ x ∈ Q, HasGradientAt f (gf x) x)
    {x s : H} (hx : x ∈ Q) (hs : Optimization.IsLinearMinOracle Q (gf x) s)
    (hV : 0 ≤ bregmanDivergence h s x)
    (hL_init_pos : 0 < L_init) (hL_le : L ≤ L_init)
    (hγ : 1 < γ) (hγ_init : γ_init ∈ Ioc (1 : ℝ) 2) (hη : 1 < η) :
    ∃ m : ℕ,
      let γ_m := 1 + (γ_init - 1) / η ^ m
      let α_m := adaptiveStepSize L_init γ_m (-⟪gf x, s - x⟫_ℝ) (bregmanDivergence h s x)
      γ_m ∈ Ioc (1 : ℝ) 2 ∧
        γ_m ≤ γ ∧
        f (x + α_m • (s - x)) ≤
          f x + α_m * ⟪gf x, s - x⟫_ℝ + α_m ^ γ_m * L_init * bregmanDivergence h s x := by
  obtain ⟨m, hγm_mem, hγm_le⟩ := adaptiveFW_inner_loop_terminates_odd hγ hγ_init hη
  refine ⟨m, hγm_mem, hγm_le, ?_⟩
  exact adaptiveFW_acceptance_of_le hQ hL hrs htse hf hx hs hV hL_init_pos hL_le hγm_mem.1 hγm_le

/-- On even iterations of Algorithm 1, doubling `L_m = 2 ^ m * L_init` at a fixed
`γ_k ∈ (1, 2]` achieves the acceptance inequality in finitely many inner steps even when
`γ_k > γ`, because `(γ - 1) / (γ_k - 1) > 0` makes `α_m ^ (γ_k - γ) * L_m → ∞`. -/
theorem adaptiveFW_inner_loop_terminates_even [CompleteSpace H] {Q : Set H} (hQ : Convex ℝ Q)
    {L γ L_init γ_k : ℝ} {h f : H → ℝ} {gf : H → H}
    (hL : 0 ≤ L) (hrs : Optimization.IsRelativelySmoothOn Q L h f)
    (htse : HasTriangleScalingOn Q γ h) (hf : ∀ x ∈ Q, HasGradientAt f (gf x) x)
    {x s : H} (hx : x ∈ Q) (hs : Optimization.IsLinearMinOracle Q (gf x) s)
    (hV : 0 ≤ bregmanDivergence h s x)
    (hL_init : 0 < L_init) (hγ : 1 < γ) (hγ_k : γ_k ∈ Ioc (1 : ℝ) 2) :
    ∃ m : ℕ,
      let L_m := (2 : ℝ) ^ m * L_init
      let α_m := adaptiveStepSize L_m γ_k (-⟪gf x, s - x⟫_ℝ) (bregmanDivergence h s x)
      f (x + α_m • (s - x)) ≤
        f x + α_m * ⟪gf x, s - x⟫_ℝ + α_m ^ γ_k * L_m * bregmanDivergence h s x := by
  set G := -⟪gf x, s - x⟫_ℝ
  set V := bregmanDivergence h s x
  have hG_nn : 0 ≤ G := neg_inner_sub_nonneg_of_isLinearMinOracle hs hx
  by_cases hV0 : V = 0
  · refine ⟨0, ?_⟩
    dsimp only
    have hα0 : adaptiveStepSize ((2 : ℝ) ^ 0 * L_init) γ_k G V ∈ Icc (0 : ℝ) 1 :=
      adaptiveStepSize_mem_Icc (by positivity) hG_nn
    have hbase := relSmooth_tse_step_le hQ hL hrs htse hf hx hs.mem hα0
    simpa [V, hV0] using hbase
  by_cases hL0 : L = 0
  · refine ⟨0, ?_⟩
    dsimp only
    set L_0 := (2 : ℝ) ^ 0 * L_init
    set α_0 := adaptiveStepSize L_0 γ_k G V
    have hα0 : α_0 ∈ Icc (0 : ℝ) 1 := adaptiveStepSize_mem_Icc (by positivity) hG_nn
    have hbase := relSmooth_tse_step_le hQ hL hrs htse hf hx hs.mem hα0
    rw [hL0, mul_zero, zero_mul, add_zero] at hbase
    have hrhs : 0 ≤ α_0 ^ γ_k * L_0 * V := by
      have : 0 ≤ α_0 ^ γ_k := rpow_nonneg hα0.1 _
      positivity
    linarith
  by_cases hG0 : G = 0
  · refine ⟨0, ?_⟩
    dsimp only
    set L_0 := (2 : ℝ) ^ 0 * L_init
    set α_0 := adaptiveStepSize L_0 γ_k G V
    have hα0 : α_0 ∈ Icc (0 : ℝ) 1 := adaptiveStepSize_mem_Icc (by positivity) hG_nn
    have hbase := relSmooth_tse_step_le hQ hL hrs htse hf hx hs.mem hα0
    have hV_pos : 0 < V := lt_of_le_of_ne hV (Ne.symm hV0)
    have hα_eq0 : α_0 = 0 := by
      have hexp_ne : (γ_k - 1)⁻¹ ≠ 0 := inv_ne_zero (sub_pos.2 hγ_k.1).ne'
      rw [show α_0 = adaptiveStepSize L_0 γ_k G V from rfl, adaptiveStepSize_of_pos hV_pos]
      simp [hG0, zero_rpow hexp_ne]
    rw [hα_eq0, zero_rpow (by linarith)] at hbase
    rw [hα_eq0, zero_rpow (by linarith [hγ_k.1])]
    simp only [zero_smul, add_zero, zero_mul] at hbase ⊢
    exact hbase
  have hV_pos : 0 < V := lt_of_le_of_ne hV (Ne.symm hV0)
  have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  have hG_pos : 0 < G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
  set p : ℝ := (γ - 1) / (γ_k - 1)
  have hp_pos : 0 < p := div_pos (sub_pos.2 hγ) (sub_pos.2 hγ_k.1)
  set C : ℝ := (G / (2 * V)) ^ ((γ_k - γ) / (γ_k - 1))
  have hC_pos : 0 < C := rpow_pos_of_pos (div_pos hG_pos (by positivity)) _
  have htend_L : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m * L_init) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hL_init (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have htend_rpow : Filter.Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ m * L_init) ^ p)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hp_pos).comp htend_L
  have hev1 : ∀ᶠ m : ℕ in Filter.atTop, G < 2 * ((2 : ℝ) ^ m * L_init) * V := by
    have ht : Filter.Tendsto (fun m : ℕ ↦ 2 * ((2 : ℝ) ^ m * L_init) * V)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const hV_pos (Filter.Tendsto.const_mul_atTop two_pos htend_L)
    exact ht.eventually_gt_atTop G
  have hev2 : ∀ᶠ m : ℕ in Filter.atTop, L / C ≤ ((2 : ℝ) ^ m * L_init) ^ p :=
    htend_rpow.eventually_ge_atTop (L / C)
  obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
  refine ⟨m, ?_⟩
  dsimp only
  set L_m := (2 : ℝ) ^ m * L_init
  set α_m := adaptiveStepSize L_m γ_k G V
  have hL_m_pos : 0 < L_m := by positivity
  have hα_mem : α_m ∈ Icc (0 : ℝ) 1 := adaptiveStepSize_mem_Icc hL_m_pos hG_nn
  have hbase := relSmooth_tse_step_le hQ hL hrs htse hf hx hs.mem hα_mem
  have hα_lt1 : α_m < 1 := by
    rw [show α_m = adaptiveStepSize L_m γ_k G V from rfl, adaptiveStepSize_of_pos hV_pos,
      min_lt_iff]
    left
    have hlt1 : G / (2 * L_m * V) < 1 := (div_lt_one (by positivity)).2 hm1
    exact rpow_lt_one (div_nonneg hG_nn (by positivity)) hlt1
      (div_pos zero_lt_one (sub_pos.2 hγ_k.1))
  have hα_eq : α_m = (G / (2 * L_m * V)) ^ (1 / (γ_k - 1)) :=
    (adaptiveStepSize_eq_of_lt_one hα_lt1).2
  have hα_pos : 0 < α_m := by
    rw [hα_eq]
    exact rpow_pos_of_pos (div_pos hG_pos (by positivity)) _
  have hdecomp : G / (2 * L_m * V) = (G / (2 * V)) * L_m⁻¹ := by
    field_simp
  have hα_decomp : α_m = (G / (2 * V)) ^ (1 / (γ_k - 1)) * L_m ^ (-(1 / (γ_k - 1))) := by
    rw [hα_eq, hdecomp, mul_rpow (div_nonneg hG_nn (by positivity)) (inv_nonneg.2 hL_m_pos.le),
      inv_rpow hL_m_pos.le, rpow_neg hL_m_pos.le]
  have hpow_diff : α_m ^ (γ_k - γ) * L_m = C * L_m ^ p := by
    rw [hα_decomp,
      mul_rpow (rpow_nonneg (div_nonneg hG_nn (by positivity)) _) (rpow_nonneg hL_m_pos.le _),
      ← rpow_mul (div_nonneg hG_nn (by positivity)), ← rpow_mul hL_m_pos.le]
    have hexp1 : 1 / (γ_k - 1) * (γ_k - γ) = (γ_k - γ) / (γ_k - 1) := by ring
    have hexp2 : -(1 / (γ_k - 1)) * (γ_k - γ) + 1 = p := by
      have hne : γ_k - 1 ≠ 0 := (sub_pos.2 hγ_k.1).ne'
      dsimp only [p]
      field_simp
      ring
    rw [hexp1, mul_assoc, ← rpow_add_one hL_m_pos.ne', hexp2]
  have hL_le_pow : L ≤ α_m ^ (γ_k - γ) * L_m := by
    rw [hpow_diff]
    have hmul := mul_le_mul_of_nonneg_left hm2 hC_pos.le
    rwa [mul_div_cancel₀ _ hC_pos.ne'] at hmul
  have hrpow_cmp : α_m ^ γ * L ≤ α_m ^ γ_k * L_m := by
    have hsplit : α_m ^ γ_k = α_m ^ γ * α_m ^ (γ_k - γ) := by
      rw [← rpow_add hα_pos, add_sub_cancel]
    rw [hsplit, mul_assoc]
    exact mul_le_mul_of_nonneg_left hL_le_pow (rpow_pos_of_pos hα_pos _).le
  have hcurv : α_m ^ γ * L * V ≤ α_m ^ γ_k * L_m * V :=
    mul_le_mul_of_nonneg_right hrpow_cmp hV
  linarith

/-- One outer iteration `k` of Algorithm 1 starting from
`(LPrev, γPrev)` and performing `i ≥ 1` inner acceptance checks (`m = i - 1` failed checks):
on even `k`, `LCurr = 2 ^ (i - 1) * (LPrev / 2)` and `γCurr = min (γPrev + η * (γPrev - 1)) 2`;
on odd `k`, `LCurr = LPrev / 2` and `γCurr =
  1 + (min (γPrev + η * (γPrev - 1)) 2 - 1) / η ^ (i - 1)`. -/
@[nolint defsWithUnderscore]
def IsAlgorithm1IterParams (η LPrev γPrev LCurr γCurr : ℝ) (k i : ℕ) : Prop :=
  1 ≤ i ∧
    (k % 2 = 0 →
      LCurr = (2 : ℝ) ^ (i - 1) * (LPrev / 2) ∧
        γCurr = min (γPrev + η * (γPrev - 1)) 2) ∧
    (k % 2 ≠ 0 →
      LCurr = LPrev / 2 ∧
        γCurr = 1 + (min (γPrev + η * (γPrev - 1)) 2 - 1) / η ^ (i - 1))

/-- Definitional unfolding of `IsAlgorithm1IterParams`. -/
theorem isAlgorithm1IterParams_def (η LPrev γPrev LCurr γCurr : ℝ) (k i : ℕ) :
    IsAlgorithm1IterParams η LPrev γPrev LCurr γCurr k i =
      (1 ≤ i ∧
        (k % 2 = 0 →
          LCurr = (2 : ℝ) ^ (i - 1) * (LPrev / 2) ∧
            γCurr = min (γPrev + η * (γPrev - 1)) 2) ∧
        (k % 2 ≠ 0 →
          LCurr = LPrev / 2 ∧
            γCurr = 1 + (min (γPrev + η * (γPrev - 1)) 2 - 1) / η ^ (i - 1))) :=
  (rfl)

/-- Equivalence characterization of `IsAlgorithm1IterParams`. -/
@[grind =]
theorem isAlgorithm1IterParams_iff {η LPrev γPrev LCurr γCurr : ℝ} {k i : ℕ} :
    IsAlgorithm1IterParams η LPrev γPrev LCurr γCurr k i ↔
      1 ≤ i ∧
        (k % 2 = 0 →
          LCurr = (2 : ℝ) ^ (i - 1) * (LPrev / 2) ∧
            γCurr = min (γPrev + η * (γPrev - 1)) 2) ∧
        (k % 2 ≠ 0 →
          LCurr = LPrev / 2 ∧
            γCurr = 1 + (min (γPrev + η * (γPrev - 1)) 2 - 1) / η ^ (i - 1)) :=
  (Iff.rfl)

/-- Parameter sequence `(L, γ, i)` generated by Algorithm 1
from initial `(L_{-1}, γ_{-1}) = (LInit, 2)` and growth/decay factor `η`. -/
@[nolint defsWithUnderscore]
def IsAlgorithm1ParamSeq (η LInit : ℝ) (L γ : ℕ → ℝ) (i : ℕ → ℕ) : Prop :=
  IsAlgorithm1IterParams η LInit 2 (L 0) (γ 0) 0 (i 0) ∧
    ∀ k : ℕ, IsAlgorithm1IterParams η (L k) (γ k) (L (k + 1)) (γ (k + 1)) (k + 1) (i (k + 1))

/-- Definitional unfolding of `IsAlgorithm1ParamSeq`. -/
theorem isAlgorithm1ParamSeq_def (η LInit : ℝ) (L γ : ℕ → ℝ) (i : ℕ → ℕ) :
    IsAlgorithm1ParamSeq η LInit L γ i =
      (IsAlgorithm1IterParams η LInit 2 (L 0) (γ 0) 0 (i 0) ∧
        ∀ k : ℕ, IsAlgorithm1IterParams η (L k) (γ k) (L (k + 1)) (γ (k + 1)) (k + 1) (i (k +
          1))) :=
  (rfl)

/-- Equivalence characterization of `IsAlgorithm1ParamSeq`. -/
@[grind =]
theorem isAlgorithm1ParamSeq_iff {η LInit : ℝ} {L γ : ℕ → ℝ} {i : ℕ → ℕ} :
    IsAlgorithm1ParamSeq η LInit L γ i ↔
      IsAlgorithm1IterParams η LInit 2 (L 0) (γ 0) 0 (i 0) ∧
        ∀ k : ℕ, IsAlgorithm1IterParams η (L k) (γ k) (L (k + 1)) (γ (k + 1)) (k + 1) (i (k + 1)) :=
  (Iff.rfl)

private theorem isAlgorithm1IterParams_pos_and_mem_Ioc {η LPrev γPrev LCurr γCurr : ℝ} {k i : ℕ}
    (hη : 1 < η) (hLPrev : 0 < LPrev) (hγPrev : γPrev ∈ Ioc (1 : ℝ) 2)
    (hparams : IsAlgorithm1IterParams η LPrev γPrev LCurr γCurr k i) :
    0 < LCurr ∧ γCurr ∈ Ioc (1 : ℝ) 2 := by
  obtain ⟨_, heven, hodd⟩ := hparams
  have hη_pos : 0 < η := zero_lt_one.trans hη
  set γ0 : ℝ := min (γPrev + η * (γPrev - 1)) 2
  have hγ0_mem : γ0 ∈ Ioc (1 : ℝ) 2 :=
    ⟨lt_min (by nlinarith [hγPrev.1]) one_lt_two, min_le_right _ _⟩
  by_cases hk : k % 2 = 0
  · obtain ⟨hL, hγ⟩ := heven hk
    refine ⟨?_, ?_⟩
    · rw [hL]; positivity
    · rwa [hγ]
  · obtain ⟨hL, hγ⟩ := hodd hk
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · rw [hL]; positivity
    · rw [hγ]
      have hpos : 0 < (γ0 - 1) / η ^ (i - 1) := div_pos (sub_pos.2 hγ0_mem.1) (pow_pos hη_pos _)
      linarith
    · rw [hγ]
      have hpow_ge : (1 : ℝ) ≤ η ^ (i - 1) := one_le_pow₀ hη.le
      have hdiv_le : (γ0 - 1) / η ^ (i - 1) ≤ γ0 - 1 :=
        div_le_self (sub_nonneg.2 hγ0_mem.1.le) hpow_ge
      linarith [hγ0_mem.2]

/-- Invariant of Algorithm 1 parameter updates: if `1 < η` and
`0 < LInit`, then `0 < L k` and `γ k ∈ (1, 2]` for every iteration `k : ℕ`. -/
theorem algorithm1_param_pos_and_mem_Ioc {η LInit : ℝ} {L γ : ℕ → ℝ} {i : ℕ → ℕ}
    (hη : 1 < η) (hLInit : 0 < LInit)
    (hseq : IsAlgorithm1ParamSeq η LInit L γ i) :
    ∀ k : ℕ, 0 < L k ∧ γ k ∈ Ioc (1 : ℝ) 2 := by
  intro k
  induction k with
  | zero =>
    exact isAlgorithm1IterParams_pos_and_mem_Ioc hη hLInit ⟨one_lt_two, le_rfl⟩ hseq.1
  | succ k ih =>
    exact isAlgorithm1IterParams_pos_and_mem_Ioc hη ih.1 ih.2 (hseq.2 k)

/-- **Remark 1.** Along iterations `0, …, k`, `L k ≤ L_max` and
`γ_min ≤ γ k` hold unconditionally, and whenever at least one iterate `i ≤ k` satisfies
`γ i ≤ γTrue`, we also have `γ_min - 1 ≤ γTrue - 1`. -/
theorem adaptiveFW_param_bounds (L γ : ℕ → ℝ) (k : ℕ) {γTrue : ℝ} :
    let L_max := (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one L
    let γ_min := (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one γ
    L k ≤ L_max ∧ γ_min ≤ γ k ∧
      ((∃ i ∈ Finset.range (k + 1), γ i ≤ γTrue) → γ_min - 1 ≤ γTrue - 1) := by
  intro L_max γ_min
  have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_self k)
  refine ⟨Finset.le_sup' L hk_mem, Finset.inf'_le γ hk_mem, ?_⟩
  rintro ⟨i, hi, hγi⟩
  have hmin_le : γ_min ≤ γ i := Finset.inf'_le γ hi
  linarith

/-- **Counterexample to Remark 1.** On the compact convex set
`Q = Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 1)` with `x 0 = 0 ∈ interior Q`, convex
`f = 0`, convex `h x = (1 / 2) * ‖x‖ ^ 2`, true TSE exponent `γTrue = 3 / 2 ∈ (1, 2]`, `LInit = 2`,
and `η = 2`, all standing hypotheses of Algorithm 1 hold and Algorithm 1 accepts every step at the
first inner check (`i k = 1`, `γ k = 2`), so `γ_min = 2 > 3 / 2 = γTrue`, refuting the literal
inequality `γ - 1 ≥ γ_min - 1`. -/
theorem counterexample_remark1_gamma_min_gt_true :
    let Q : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let gf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let γTrue : ℝ := 3 / 2
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let s : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let L : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℤ))
    let γ : ℕ → ℝ := fun _ ↦ 2
    let α : ℕ → ℝ := fun _ ↦ 1
    let i : ℕ → ℕ := fun _ ↦ 1
    IsCompact Q ∧
      Convex ℝ Q ∧
      ConvexOn ℝ Q f ∧
      ConvexOn ℝ Q h ∧
      x 0 ∈ interior Q ∧
      (∀ z ∈ Q, HasGradientAt f (gf z) z) ∧
      Optimization.IsRelativelySmoothOn Q 1 h f ∧
      γTrue ∈ Ioc (1 : ℝ) 2 ∧
      HasTriangleScalingOn Q γTrue h ∧
      IsAlgorithm1ParamSeq 2 2 L γ i ∧
      IsAdaptiveFWRunOn Q h f gf x s L γ α ∧
      ∀ k : ℕ,
        i k = 1 ∧
          γ k = 2 ∧
          γTrue < (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one γ := by
  intro Q f gf h γTrue x s L γ α i
  refine ⟨isCompact_closedBall 0 1, convex_closedBall 0 1,
    convexOn_const (0 : ℝ) (convex_closedBall 0 1), ?_, ?_, ?_, ?_,
    ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨convex_closedBall 0 1, fun u _ v _ a b ha hb hab ↦ ?_⟩
    dsimp only [h, smul_eq_mul]
    have hnorm : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
      calc ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
        _ = a * ‖u‖ + b * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖a • u + b • v‖ ^ 2 ≤ (a * ‖u‖ + b * ‖v‖) ^ 2 := by
      gcongr
    have hquad : (a * ‖u‖ + b * ‖v‖) ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
      have : 0 ≤ a * b * (‖u‖ - ‖v‖) ^ 2 := by positivity
      nlinarith
    linarith
  · exact interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)
  · intro z _
    rw [PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL]
    have h0 : innerSL ℝ (gf z) = (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
      ext
      simp [gf]
    rw [h0]
    exact hasFDerivAt_const (0 : ℝ) z
  · intro u _ v _
    have hf0 : fderiv ℝ f v = 0 := fderiv_const_apply (0 : ℝ)
    have hV_nn : 0 ≤ bregmanDivergence h u v := by
      rw [bregmanDivergence_half_norm_sq]
      positivity
    dsimp only [f]
    rw [hf0, zero_apply]
    linarith
  · rw [hasTriangleScalingOn_iff]
    intro u _ z _ zTilde _ θ hθ
    rw [bregmanDivergence_half_norm_sq, bregmanDivergence_half_norm_sq]
    have hdiff : ((1 - θ) • u + θ • z) - ((1 - θ) • u + θ • zTilde) = θ • (z - zTilde) := by
      module
    rw [hdiff, norm_smul, Real.norm_of_nonneg hθ.1, mul_pow]
    have hrpow : θ ^ (2 : ℝ) ≤ θ ^ γTrue := by
      rcases eq_or_lt_of_le hθ.1 with h0 | hpos
      · rw [← h0, zero_rpow (by norm_num), zero_rpow (by norm_num [γTrue])]
      · exact rpow_le_rpow_of_exponent_ge hpos hθ.2 (by norm_num [γTrue])
    rw [rpow_two] at hrpow
    have hsq_nn : 0 ≤ (1 / 2 : ℝ) * ‖z - zTilde‖ ^ 2 := by positivity
    nlinarith
  · refine ⟨⟨le_rfl, fun _ ↦ ⟨by simp [L, i], by norm_num [γ]⟩, fun h ↦ absurd rfl h⟩, ?_⟩
    intro k
    have hL_step : L (k + 1) = L k / 2 := by
      dsimp only [L]
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num), zpow_neg_one,
        div_eq_mul_inv]
    refine ⟨le_rfl, fun _ ↦ ⟨?_, by norm_num [γ]⟩, fun _ ↦ ⟨hL_step, by norm_num [γ, i]⟩⟩
    simp [i, hL_step]
  · rw [isAdaptiveFWRunOn_iff]
    intro k
    rw [isAdaptiveFWStepOn_iff]
    refine ⟨?_, ⟨?_, fun y _ ↦ by simp [gf]⟩, ?_, ⟨by norm_num, le_rfl⟩, ?_, ?_, ?_⟩
    · exact Metric.mem_closedBall_self zero_le_one
    · exact Metric.mem_closedBall_self zero_le_one
    · dsimp only [L]
      positivity
    · simp [α, gf, s, x, bregmanDivergence_self, adaptiveStepSize_of_nonpos]
    · simp [x, s]
    · simp [f, gf, x, s, bregmanDivergence_self]
  · intro k
    have hinf : (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one γ = 2 := by
      apply le_antisymm
      · exact Finset.inf'_le γ (Finset.mem_range.2 (Nat.zero_lt_succ k))
      · rw [Finset.le_inf'_iff]
        intro _ _
        exact le_rfl
    rw [hinf]
    exact ⟨rfl, rfl, by norm_num [γTrue]⟩

end InnerLoopAndRemark1

/-! ### Auxiliary sublinear recurrence (Lemma 3) -/

section SublinearRecurrence

/-- **Lemma 3.** Any positive sequence `hSeq : ℕ → ℝ`
bounded above by `K > 0` satisfying `hSeq (k + 1) ≤ hSeq k * (1 - (hSeq k / K) ^ (1 / (γ - 1)))`
for `γ ∈ (1, 2]` satisfies `hSeq k ≤ (2 / (k + 2)) ^ (γ - 1) * K` for all `k : ℕ`. -/
theorem recurrence_sublinear_bound {hSeq : ℕ → ℝ} {K γ : ℝ}
    (hγ : γ ∈ Ioc (1 : ℝ) 2) (hK : 0 < K)
    (hbounds : ∀ k : ℕ, 0 < hSeq k ∧ hSeq k < K)
    (hrec : ∀ k : ℕ, hSeq (k + 1) ≤ hSeq k * (1 - (hSeq k / K) ^ (1 / (γ - 1)))) :
    ∀ k : ℕ, hSeq k ≤ (2 / ((k : ℝ) + 2)) ^ (γ - 1) * K := by
  have hp_pos : 0 < γ - 1 := sub_pos.2 hγ.1
  have hp_le1 : γ - 1 ≤ 1 := by linarith [hγ.2]
  intro k
  induction k with
  | zero =>
    have h0 : (2 / (((0 : ℕ) : ℝ) + 2)) ^ (γ - 1) * K = K := by norm_num
    rw [h0]
    exact (hbounds 0).2.le
  | succ k ih =>
    set B : ℝ := (2 / (((k + 1 : ℕ) : ℝ) + 2)) ^ (γ - 1) * K
    by_cases hle : hSeq k ≤ B
    · have hpow_nn : 0 ≤ (hSeq k / K) ^ (1 / (γ - 1)) :=
        rpow_nonneg (div_nonneg (hbounds k).1.le hK.le) _
      have hstep := hrec k
      have hmul_le : hSeq k * (1 - (hSeq k / K) ^ (1 / (γ - 1))) ≤ hSeq k * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (hbounds k).1.le
      linarith
    · push Not at hle
      have hB_pos : 0 < B := by
        dsimp only [B]
        positivity
      have hcast : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
      have hratio_ge : (2 / ((k : ℝ) + 3)) ^ (γ - 1) ≤ hSeq k / K := by
        rw [le_div_iff₀ hK]
        have hle' : (2 / ((k : ℝ) + 3)) ^ (γ - 1) * K ≤ hSeq k := by
          dsimp only [B] at hle
          rw [hcast] at hle
          exact hle.le
        exact hle'
      have hbase_nn : 0 ≤ (2 / ((k : ℝ) + 3)) ^ (γ - 1) := by positivity
      have hrpow_ge : 2 / ((k : ℝ) + 3) ≤ (hSeq k / K) ^ (1 / (γ - 1)) := by
        have h1 := rpow_le_rpow hbase_nn hratio_ge (by positivity : (0 : ℝ) ≤ 1 / (γ - 1))
        rw [← rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', rpow_one] at h1
        exact h1
      have hfac_le : 1 - (hSeq k / K) ^ (1 / (γ - 1)) ≤ ((k : ℝ) + 1) / ((k : ℝ) + 3) := by
        have h1 : 1 - (hSeq k / K) ^ (1 / (γ - 1)) ≤ 1 - 2 / ((k : ℝ) + 3) := by linarith
        have h2 : 1 - 2 / ((k : ℝ) + 3) = ((k : ℝ) + 1) / ((k : ℝ) + 3) := by
          have : (k : ℝ) + 3 ≠ 0 := by positivity
          field_simp
          ring
        linarith
      have hstep1 : hSeq (k + 1) ≤
          ((2 / ((k : ℝ) + 2)) ^ (γ - 1) * K) * (((k : ℝ) + 1) / ((k : ℝ) + 3)) := by
        have h1 := (hrec k).trans
          (mul_le_mul_of_nonneg_left hfac_le (hbounds k).1.le)
        exact h1.trans (mul_le_mul_of_nonneg_right ih (by positivity))
      have hq_pos : 0 < ((k : ℝ) + 2) / ((k : ℝ) + 3) := by positivity
      have hq_le1 : ((k : ℝ) + 2) / ((k : ℝ) + 3) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have hlin_le_rpow :
          ((k : ℝ) + 1) / ((k : ℝ) + 3) ≤ (((k : ℝ) + 2) / ((k : ℝ) + 3)) ^ (γ - 1) := by
        have hlin : ((k : ℝ) + 1) / ((k : ℝ) + 3) ≤ ((k : ℝ) + 2) / ((k : ℝ) + 3) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hrp : (((k : ℝ) + 2) / ((k : ℝ) + 3)) ^ (1 : ℝ) ≤
            (((k : ℝ) + 2) / ((k : ℝ) + 3)) ^ (γ - 1) :=
          rpow_le_rpow_of_exponent_ge hq_pos hq_le1 hp_le1
        rw [rpow_one] at hrp
        exact hlin.trans hrp
      have hprod :
          (2 / ((k : ℝ) + 2)) ^ (γ - 1) * (((k : ℝ) + 2) / ((k : ℝ) + 3)) ^ (γ - 1) =
            (2 / ((k : ℝ) + 3)) ^ (γ - 1) := by
        rw [← mul_rpow (by positivity) hq_pos.le]
        congr 1
        have hne : (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp
      have hcast : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
      dsimp only [B]
      rw [hcast]
      calc
        hSeq (k + 1) ≤ ((2 / ((k : ℝ) + 2)) ^ (γ - 1) * K) * (((k : ℝ) + 1) / ((k : ℝ) + 3)) :=
          hstep1
        _ ≤ ((2 / ((k : ℝ) + 2)) ^ (γ - 1) * K) * (((k : ℝ) + 2) / ((k : ℝ) + 3)) ^ (γ - 1) :=
          mul_le_mul_of_nonneg_left hlin_le_rpow (by positivity)
        _ = (2 / ((k : ℝ) + 3)) ^ (γ - 1) * K := by
          rw [mul_right_comm, hprod]

end SublinearRecurrence

/-! ### Sublinear convergence rate of Algorithm 1 (Theorem 1) -/

section SublinearRate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Theorem 1.** For any trajectory of the fully adaptive
Frank–Wolfe method on a convex set `Q` in a Hilbert space `H` where `f` is convex on `Q` with
gradient `gf`, `xStar ∈ Q` minimizes `f` on `Q`, and `0 ≤ bregmanDivergence h x y ≤ R ^ 2 / 2`
for all `x, y ∈ Q`, we have for every `k ≥ 1`:
`f (x k) - f xStar ≤ (2 / (k + 2)) ^ (γ_min - 1) * L_max * R ^ 2`. -/
theorem adaptiveFW_sublinear_rate [CompleteSpace H] {Q : Set H} (hQ : Convex ℝ Q)
    {h f : H → ℝ} {gf : H → H} (hconv : ConvexOn ℝ Q f)
    (hf : ∀ x ∈ Q, HasGradientAt f (gf x) x)
    {xStar : H} (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar)
    {R : ℝ}
    (hV : ∀ x ∈ Q, ∀ y ∈ Q, 0 ≤ bregmanDivergence h x y ∧ bregmanDivergence h x y ≤ R ^ 2 / 2)
    {x s : ℕ → H} {L γ α : ℕ → ℝ}
    (hrun : IsAdaptiveFWRunOn Q h f gf x s L γ α)
    {k : ℕ} (hk : 1 ≤ k) :
    f (x k) - f xStar ≤
      (2 / ((k : ℝ) + 2)) ^
          ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one γ - 1) *
        (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one L * R ^ 2 := by
  rw [isAdaptiveFWRunOn_iff] at hrun
  have hstep := fun m ↦ isAdaptiveFWStepOn_iff.1 (hrun m)
  set LMax : ℝ := (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one L
  set γMin : ℝ := (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one γ
  set p : ℝ := γMin - 1
  set K0 : ℝ := LMax * R ^ 2
  have hx_mem : ∀ m : ℕ, x m ∈ Q := by
    intro m
    induction m with
    | zero => exact (hstep 0).1
    | succ m _ => exact (hrun m).next_mem hQ
  have hΔ_nn : ∀ m : ℕ, 0 ≤ f (x m) - f xStar := fun m ↦
    sub_nonneg.2 (isMinOn_iff.1 hmin (x m) (hx_mem m))
  have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.zero_lt_succ k)
  have hLMax_pos : 0 < LMax :=
    lt_of_lt_of_le (hstep 0).2.2.1 (Finset.le_sup' L h0_mem)
  have hγMin_gt : 1 < γMin := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact (hstep i).2.2.2.1.1
  have hγMin_le2 : γMin ≤ 2 :=
    (Finset.inf'_le γ h0_mem).trans (hstep 0).2.2.2.1.2
  have hp_pos : 0 < p := sub_pos.2 hγMin_gt
  have hp_le1 : p ≤ 1 := by linarith
  have hK0_nn : 0 ≤ K0 := mul_nonneg hLMax_pos.le (sq_nonneg R)
  have hunit_step : ∀ j ≤ k, α j = 1 →
      f (x (j + 1)) - f xStar ≤ (1 / 2) * K0 ∧
        f (x (j + 1)) - f xStar ≤ (1 / 2) * (f (x j) - f xStar) := by
    intro j hj hα1
    obtain ⟨hxj, hsj, _, _, _, hxnext, hdesc⟩ := hstep j
    have hj_mem : j ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
    have hLj_le : L j ≤ LMax := Finset.le_sup' L hj_mem
    have hVj := hV (s j) hsj.mem (x j) hxj
    have hgap := sub_le_neg_inner_of_convexOn hconv hf hxj hxStar hsj
    rw [hα1, one_mul, one_rpow, one_mul] at hdesc
    have hbound1 : f (x (j + 1)) - f xStar ≤ (1 / 2) * K0 := by
      have h1 : f (x (j + 1)) - f xStar ≤
          L j * bregmanDivergence h (s j) (x j) := by linarith
      have h2 : L j * bregmanDivergence h (s j) (x j) ≤ LMax * (R ^ 2 / 2) :=
        mul_le_mul hLj_le hVj.2 hVj.1 hLMax_pos.le
      linarith [show LMax * (R ^ 2 / 2) = (1 / 2) * K0 by dsimp only [K0]; ring]
    have hbound2 : f (x (j + 1)) - f xStar ≤ (1 / 2) * (f (x j) - f xStar) := by
      have hV_le : L j * bregmanDivergence h (s j) (x j) ≤ -(1 / 2) * ⟪gf (x j), s j - x j⟫_ℝ := by
        have hα_eq := (hstep j).2.2.2.2.1
        by_cases hV0 : bregmanDivergence h (s j) (x j) ≤ 0
        · have hVeq : bregmanDivergence h (s j) (x j) = 0 := le_antisymm hV0 hVj.1
          rw [hVeq, mul_zero]
          linarith [neg_inner_sub_nonneg_of_isLinearMinOracle hsj hxj]
        · push Not at hV0
          have h2LV := (adaptiveStepSize_eq_one_iff (hstep j).2.2.1 (hstep j).2.2.2.1.1
            (neg_inner_sub_nonneg_of_isLinearMinOracle hsj hxj) hV0).1 (hα_eq ▸ hα1)
          linarith
      linarith
    exact ⟨hbound1, hbound2⟩
  have hfrac_step : ∀ j ≤ k, α j < 1 →
      f (x j) - f xStar < K0 ∧
        f (x (j + 1)) - f xStar ≤
          (f (x j) - f xStar) *
            (1 - (1 / 2) * ((f (x j) - f xStar) / K0) ^ (1 / p)) := by
    intro j hj hαlt
    obtain ⟨hxj, hsj, hLj, hγj, hα_eq, _, _⟩ := hstep j
    have hj_mem : j ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
    have hLj_le : L j ≤ LMax := Finset.le_sup' L hj_mem
    have hγMin_le : γMin ≤ γ j := Finset.inf'_le γ hj_mem
    have hVj := hV (s j) hsj.mem (x j) hxj
    have hV_pos : 0 < bregmanDivergence h (s j) (x j) :=
      (adaptiveStepSize_eq_of_lt_one (hα_eq ▸ hαlt)).1
    set Gj : ℝ := -⟪gf (x j), s j - x j⟫_ℝ
    set Δj : ℝ := f (x j) - f xStar
    have hGj_nn : 0 ≤ Gj := neg_inner_sub_nonneg_of_isLinearMinOracle hsj hxj
    have hgap := sub_le_neg_inner_of_convexOn hconv hf hxj hxStar hsj
    have hΔj_le_Gj : Δj ≤ Gj := hgap.1.trans hgap.2
    have hGj_lt_2LV : Gj < 2 * L j * bregmanDivergence h (s j) (x j) := by
      by_contra hge
      push Not at hge
      have h1 : α j = 1 :=
        hα_eq.trans ((adaptiveStepSize_eq_one_iff hLj hγj.1 hGj_nn hV_pos).2 hge)
      linarith
    have h2LV_le_K0 : 2 * LMax * bregmanDivergence h (s j) (x j) ≤ K0 := by
      have h1 : 2 * LMax * bregmanDivergence h (s j) (x j) ≤ 2 * LMax * (R ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hVj.2 (by positivity)
      linarith [show 2 * LMax * (R ^ 2 / 2) = K0 by dsimp only [K0]; ring]
    have hΔj_lt_K0 : Δj < K0 := by
      have h2LV_le : 2 * L j * bregmanDivergence h (s j) (x j) ≤
          2 * LMax * bregmanDivergence h (s j) (x j) := by nlinarith
      linarith
    have hK0_pos : 0 < K0 := (hΔ_nn j).trans_lt hΔj_lt_K0
    refine ⟨hΔj_lt_K0, ?_⟩
    have hprog := adaptiveFW_progress_le (hrun j) hVj.1 hLj_le hγMin_gt hγMin_le
    have hmin_ge :
        (1 / 2) * (Δj / K0) ^ (1 / p) ≤
          min (1 / 2)
            ((1 / 2) * (Gj / (2 * LMax * bregmanDivergence h (s j) (x j))) ^ (1 / p)) := by
      have hratio_le1 : Δj / K0 ≤ 1 := (div_le_one hK0_pos).2 hΔj_lt_K0.le
      have hpow_le1 : (Δj / K0) ^ (1 / p) ≤ 1 :=
        rpow_le_one (div_nonneg (hΔ_nn j) hK0_pos.le) hratio_le1 (by positivity)
      refine le_min (by linarith) ?_
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hratio_le : Δj / K0 ≤ Gj / (2 * LMax * bregmanDivergence h (s j) (x j)) :=
        div_le_div₀ hGj_nn hΔj_le_Gj (by positivity) h2LV_le_K0
      exact rpow_le_rpow (div_nonneg (hΔ_nn j) hK0_pos.le) hratio_le (by positivity)
    have hmin_nn :
        0 ≤ min (1 / 2)
          ((1 / 2) * (Gj / (2 * LMax * bregmanDivergence h (s j) (x j))) ^ (1 / p)) :=
      le_min (by norm_num) (mul_nonneg (by norm_num)
        (rpow_nonneg (div_nonneg hGj_nn (by positivity)) _))
    have hneg : ⟪gf (x j), s j - x j⟫_ℝ = -Gj := by simp [Gj]
    rw [hneg] at hprog
    have hneg_Gj : - -Gj = Gj := neg_neg Gj
    rw [hneg_Gj] at hprog
    dsimp only [p]
    have hstep1 : f (x (j + 1)) - f (x j) ≤
        -Δj * ((1 / 2) * (Δj / K0) ^ (1 / (γMin - 1))) := by
      have h1' : -Gj * min (1 / 2)
            ((1 / 2) * (Gj / (2 * LMax * bregmanDivergence h (s j) (x j))) ^ (1 / (γMin - 1))) ≤
          -Δj * min (1 / 2)
            ((1 / 2) * (Gj / (2 * LMax * bregmanDivergence h (s j) (x j))) ^ (1 / (γMin - 1))) := by
        nlinarith
      have h2' : -Δj * min (1 / 2)
            ((1 / 2) * (Gj / (2 * LMax * bregmanDivergence h (s j) (x j))) ^ (1 / (γMin - 1))) ≤
          -Δj * ((1 / 2) * (Δj / K0) ^ (1 / (γMin - 1))) := by
        nlinarith [hΔ_nn j]
      linarith
    have hdiff : f (x (j + 1)) - f xStar = (f (x (j + 1)) - f (x j)) + Δj := by
      dsimp only [Δj]; ring
    rw [hdiff]
    linarith [show Δj + -Δj * ((1 / 2) * (Δj / K0) ^ (1 / (γMin - 1))) =
      Δj * (1 - (1 / 2) * (Δj / K0) ^ (1 / (γMin - 1))) by ring]
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      f (x m) - f xStar ≤ (2 / ((m : ℝ) + 2)) ^ p * K0 := by
    intro m hm1 hmk
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm1 with hm0 | hm_gt1
      · obtain rfl : m = 0 := by omega
        have hcast : (((0 + 1 : ℕ) : ℝ) + 2) = 3 := by norm_num
        rw [hcast]
        have h23_le_rpow : (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) ^ p := by
          simpa [rpow_one] using
            rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 2 / 3)
              (by norm_num : (2 / 3 : ℝ) ≤ 1) hp_le1
        have hα0_le := adaptiveStepSize_le_one (γ := γ 0)
          (divVal := bregmanDivergence h (s 0) (x 0))
          (hstep 0).2.2.1 (neg_inner_sub_nonneg_of_isLinearMinOracle (hstep 0).2.1 (hstep 0).1)
        rw [← (hstep 0).2.2.2.2.1] at hα0_le
        rcases eq_or_lt_of_le hα0_le with hα0_1 | hα0_lt
        · have hb := (hunit_step 0 (Nat.zero_le k) hα0_1).1
          have h12_le : (1 / 2 : ℝ) * K0 ≤ (2 / 3 : ℝ) ^ p * K0 :=
            mul_le_mul_of_nonneg_right ((by norm_num : (1 / 2 : ℝ) ≤ 2 / 3).trans h23_le_rpow)
              hK0_nn
          linarith
        · obtain ⟨hΔ0_lt, hstep0⟩ := hfrac_step 0 (Nat.zero_le k) hα0_lt
          have hK0_pos : 0 < K0 := (hΔ_nn 0).trans_lt hΔ0_lt
          set Δ0 := f (x 0) - f xStar
          set u := (Δ0 / K0) ^ (1 / p)
          have hu_nn : 0 ≤ u := rpow_nonneg (div_nonneg (hΔ_nn 0) hK0_pos.le) _
          have hu_le1 : u ≤ 1 :=
            rpow_le_one (div_nonneg (hΔ_nn 0) hK0_pos.le) ((div_le_one hK0_pos).2 hΔ0_lt.le)
              (by positivity)
          have hΔ0_eq : Δ0 = K0 * u ^ p := by
            have h1 : u ^ p = Δ0 / K0 := by
              rw [show u = (Δ0 / K0) ^ (1 / p) from rfl,
                ← rpow_mul (div_nonneg (hΔ_nn 0) hK0_pos.le), one_div_mul_cancel hp_pos.ne',
                rpow_one]
            rw [h1, mul_div_cancel₀ _ hK0_pos.ne']
          have hprod_le : u ^ p * (1 - (1 / 2) * u) ≤ (2 / 3 : ℝ) ^ p := by
            by_cases hu23 : u ≤ 2 / 3
            · have hup : u ^ p ≤ (2 / 3 : ℝ) ^ p := rpow_le_rpow hu_nn hu23 hp_pos.le
              have hfac : 1 - (1 / 2) * u ≤ 1 := by linarith
              calc
                u ^ p * (1 - (1 / 2) * u) ≤ (2 / 3 : ℝ) ^ p * 1 :=
                  mul_le_mul hup hfac (by linarith) (by positivity)
                _ = (2 / 3 : ℝ) ^ p := mul_one _
            · push Not at hu23
              have hup : u ^ p ≤ 1 := rpow_le_one hu_nn hu_le1 hp_pos.le
              have hfac : 1 - (1 / 2) * u ≤ 2 / 3 := by linarith
              calc
                u ^ p * (1 - (1 / 2) * u) ≤ 1 * (2 / 3 : ℝ) :=
                  mul_le_mul hup hfac (by linarith) zero_le_one
                _ = 2 / 3 := one_mul _
                _ ≤ (2 / 3 : ℝ) ^ p := h23_le_rpow
          have hrewrite : Δ0 * (1 - (1 / 2) * u) = (u ^ p * (1 - (1 / 2) * u)) * K0 := by
            rw [hΔ0_eq]; ring
          calc
            f (x 1) - f xStar ≤ Δ0 * (1 - (1 / 2) * u) := hstep0
            _ = (u ^ p * (1 - (1 / 2) * u)) * K0 := hrewrite
            _ ≤ (2 / 3 : ℝ) ^ p * K0 := mul_le_mul_of_nonneg_right hprod_le hK0_nn
      · have hm1' : 1 ≤ m := by omega
        have hih := ih hm1' (Nat.le_of_succ_le hmk)
        have hcast : (((m + 1 : ℕ) : ℝ) + 2) = (m : ℝ) + 3 := by push_cast; ring
        rw [hcast]
        have hq_pos : 0 < ((m : ℝ) + 2) / ((m : ℝ) + 3) := by positivity
        have hq_le1 : ((m : ℝ) + 2) / ((m : ℝ) + 3) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        have hq_rpow : ((m : ℝ) + 2) / ((m : ℝ) + 3) ≤
            (((m : ℝ) + 2) / ((m : ℝ) + 3)) ^ p := by
          simpa [rpow_one] using rpow_le_rpow_of_exponent_ge hq_pos hq_le1 hp_le1
        have hprod_id :
            (2 / ((m : ℝ) + 2)) ^ p * (((m : ℝ) + 2) / ((m : ℝ) + 3)) ^ p =
              (2 / ((m : ℝ) + 3)) ^ p := by
          rw [← mul_rpow (by positivity) hq_pos.le]
          congr 1
          have hne : (m : ℝ) + 2 ≠ 0 := by positivity
          field_simp
        have hαm_le := adaptiveStepSize_le_one (γ := γ m)
          (divVal := bregmanDivergence h (s m) (x m))
          (hstep m).2.2.1 (neg_inner_sub_nonneg_of_isLinearMinOracle (hstep m).2.1 (hstep m).1)
        rw [← (hstep m).2.2.2.2.1] at hαm_le
        rcases eq_or_lt_of_le hαm_le with hαm_1 | hαm_lt
        · have hb := (hunit_step m (Nat.le_of_succ_le hmk) hαm_1).2
          have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1'
          have h12_le_q : (1 / 2 : ℝ) ≤ ((m : ℝ) + 2) / ((m : ℝ) + 3) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          calc
            f (x (m + 1)) - f xStar ≤ (1 / 2) * (f (x m) - f xStar) := hb
            _ ≤ (1 / 2) * ((2 / ((m : ℝ) + 2)) ^ p * K0) :=
              mul_le_mul_of_nonneg_left hih (by norm_num)
            _ ≤ (((m : ℝ) + 2) / ((m : ℝ) + 3)) ^ p * ((2 / ((m : ℝ) + 2)) ^ p * K0) :=
              mul_le_mul_of_nonneg_right (h12_le_q.trans hq_rpow) (by positivity)
            _ = (2 / ((m : ℝ) + 3)) ^ p * K0 := by
              rw [← mul_assoc, mul_comm ((((m : ℝ) + 2) / ((m : ℝ) + 3)) ^ p), hprod_id]
        · obtain ⟨hΔm_lt, hstepm⟩ := hfrac_step m (Nat.le_of_succ_le hmk) hαm_lt
          have hK0_pos : 0 < K0 := (hΔ_nn m).trans_lt hΔm_lt
          set Δm := f (x m) - f xStar
          set B := (2 / ((m : ℝ) + 3)) ^ p * K0
          by_cases hleB : Δm ≤ B
          · have hfac_le1 : 1 - (1 / 2) * (Δm / K0) ^ (1 / p) ≤ 1 := by
              have : 0 ≤ (Δm / K0) ^ (1 / p) :=
                rpow_nonneg (div_nonneg (hΔ_nn m) hK0_pos.le) _
              linarith
            calc
              f (x (m + 1)) - f xStar ≤ Δm * (1 - (1 / 2) * (Δm / K0) ^ (1 / p)) := hstepm
              _ ≤ Δm * 1 := mul_le_mul_of_nonneg_left hfac_le1 (hΔ_nn m)
              _ ≤ B := by linarith
          · push Not at hleB
            have hratio_ge : (2 / ((m : ℝ) + 3)) ^ p ≤ Δm / K0 := by
              rw [le_div_iff₀ hK0_pos]
              exact hleB.le
            have hrpow_ge : 2 / ((m : ℝ) + 3) ≤ (Δm / K0) ^ (1 / p) := by
              have h1 := rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 / ((m : ℝ) + 3)) ^ p)
                hratio_ge (by positivity : (0 : ℝ) ≤ 1 / p)
              rw [← rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', rpow_one] at h1
              exact h1
            have hfac_le : 1 - (1 / 2) * (Δm / K0) ^ (1 / p) ≤ ((m : ℝ) + 2) / ((m : ℝ) + 3) := by
              have h1 : 1 - (1 / 2) * (Δm / K0) ^ (1 / p) ≤
                  1 - (1 / 2) * (2 / ((m : ℝ) + 3)) := by linarith
              have h2 : 1 - (1 / 2) * (2 / ((m : ℝ) + 3)) = ((m : ℝ) + 2) / ((m : ℝ) + 3) := by
                have : (m : ℝ) + 3 ≠ 0 := by positivity
                field_simp
                ring
              linarith
            calc
              f (x (m + 1)) - f xStar ≤ Δm * (1 - (1 / 2) * (Δm / K0) ^ (1 / p)) := hstepm
              _ ≤ Δm * (((m : ℝ) + 2) / ((m : ℝ) + 3)) :=
                mul_le_mul_of_nonneg_left hfac_le (hΔ_nn m)
              _ ≤ ((2 / ((m : ℝ) + 2)) ^ p * K0) * (((m : ℝ) + 2) / ((m : ℝ) + 3)) :=
                mul_le_mul_of_nonneg_right hih hq_pos.le
              _ ≤ ((2 / ((m : ℝ) + 2)) ^ p * K0) * (((m : ℝ) + 2) / ((m : ℝ) + 3)) ^ p :=
                mul_le_mul_of_nonneg_left hq_rpow (by positivity)
              _ = B := by
                dsimp only [B]
                rw [mul_right_comm, hprod_id]
  simpa [LMax, γMin, p, K0, mul_assoc] using hind k hk (le_refl k)

end SublinearRate

/-! ### Total inner-loop check count bound (Remark 2) -/

section CheckCountBound

/-- Per-iteration inner-loop check bound for Algorithm 1:
since `min (γPrev + η * (γPrev - 1)) 2 - 1 ≤ (1 + η) * (γPrev - 1)` for all `1 < η` and
`1 < γPrev`, any outer iteration `k` with `i` inner checks satisfies
`i ≤ 2 + Real.logb η (1 + η) + Real.logb 2 (LCurr / LPrev) +
  Real.logb η ((γPrev - 1) / (γCurr - 1))`. -/
theorem algorithm1_iter_check_count_le {η LPrev γPrev LCurr γCurr : ℝ} {k i : ℕ}
    (hη : 1 < η) (hLPrev : 0 < LPrev) (hγPrev : 1 < γPrev)
    (hparams : IsAlgorithm1IterParams η LPrev γPrev LCurr γCurr k i) :
    (i : ℝ) ≤
      2 + Real.logb η (1 + η) + Real.logb 2 (LCurr / LPrev) +
        Real.logb η ((γPrev - 1) / (γCurr - 1)) := by
  obtain ⟨hi1, heven, hodd⟩ := hparams
  have hη_pos : 0 < η := zero_lt_one.trans hη
  have h1pη_pos : 0 < 1 + η := by linarith
  have hγPrev1 : 0 < γPrev - 1 := sub_pos.2 hγPrev
  set γ0 : ℝ := min (γPrev + η * (γPrev - 1)) 2
  have hγ0_gt1 : 1 < γ0 := lt_min (by nlinarith) one_lt_two
  have hγ01_pos : 0 < γ0 - 1 := sub_pos.2 hγ0_gt1
  have hγ01_le : γ0 - 1 ≤ (1 + η) * (γPrev - 1) := by
    have hle : γ0 ≤ γPrev + η * (γPrev - 1) := min_le_left _ _
    linarith
  have hi_sub : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub hi1, Nat.cast_one]
  by_cases hk : k % 2 = 0
  · obtain ⟨hLCurr, hγCurr⟩ := heven hk
    have hL_ratio : LCurr / LPrev = (2 : ℝ) ^ ((i : ℝ) - 2) := by
      rw [hLCurr]
      have h1 : (2 : ℝ) ^ (i - 1) * (LPrev / 2) / LPrev = (2 : ℝ) ^ (i - 1) / 2 := by
        field_simp
      rw [h1, ← rpow_natCast (2 : ℝ) (i - 1), hi_sub]
      have h2 : (i : ℝ) - 2 = ((i : ℝ) - 1) - 1 := by ring
      rw [h2, rpow_sub two_pos ((i : ℝ) - 1) 1, rpow_one]
    have hlogL : Real.logb 2 (LCurr / LPrev) = (i : ℝ) - 2 := by
      rw [hL_ratio, Real.logb_rpow two_pos one_lt_two.ne']
    have hγCurr1_pos : 0 < γCurr - 1 := by
      rw [hγCurr]
      exact hγ01_pos
    have hratio_ge : (1 + η)⁻¹ ≤ (γPrev - 1) / (γCurr - 1) := by
      rw [inv_eq_one_div, div_le_div_iff₀ h1pη_pos hγCurr1_pos, one_mul, hγCurr]
      linarith
    have hlogγ : -Real.logb η (1 + η) ≤ Real.logb η ((γPrev - 1) / (γCurr - 1)) := by
      rw [← Real.logb_inv]
      exact Real.logb_le_logb_of_le hη (inv_pos.2 h1pη_pos) hratio_ge
    linarith
  · obtain ⟨hLCurr, hγCurr⟩ := hodd hk
    have hL_ratio : LCurr / LPrev = (2 : ℝ) ^ (-1 : ℝ) := by
      rw [hLCurr]
      have h1 : LPrev / 2 / LPrev = (2 : ℝ)⁻¹ := by field_simp
      rw [h1, rpow_neg_one]
    have hlogL : Real.logb 2 (LCurr / LPrev) = -1 := by
      rw [hL_ratio, Real.logb_rpow two_pos one_lt_two.ne']
    have hpow_pos : 0 < η ^ (i - 1) := pow_pos hη_pos _
    have hγCurr1 : γCurr - 1 = (γ0 - 1) / η ^ (i - 1) := by
      rw [hγCurr]
      ring
    have hγCurr1_pos : 0 < γCurr - 1 := by
      rw [hγCurr1]
      exact div_pos hγ01_pos hpow_pos
    have hratio_ge : η ^ (i - 1) / (1 + η) ≤ (γPrev - 1) / (γCurr - 1) := by
      rw [div_le_div_iff₀ h1pη_pos hγCurr1_pos, hγCurr1, mul_div_cancel₀ _ hpow_pos.ne']
      linarith [hγ01_le]
    have hlogγ_le : Real.logb η (η ^ (i - 1) / (1 + η)) ≤
        Real.logb η ((γPrev - 1) / (γCurr - 1)) :=
      Real.logb_le_logb_of_le hη (div_pos hpow_pos h1pη_pos) hratio_ge
    have hlogγ_eval : Real.logb η (η ^ (i - 1) / (1 + η)) =
        ((i : ℝ) - 1) - Real.logb η (1 + η) := by
      rw [Real.logb_div hpow_pos.ne' h1pη_pos.ne', Real.logb_pow, Real.logb_self_eq_one hη, hi_sub]
      ring
    linarith

/-- For `2 ≤ η`, `1 + η ≤ η ^ 2`, so `Real.logb η (1 + η) ≤ 2` and every outer iteration `k`
satisfies `(i : ℝ) ≤ 4 + Real.logb 2 (LCurr / LPrev) + Real.logb η ((γPrev - 1) / (γCurr - 1))`. -/
theorem algorithm1_iter_check_count_le_four_of_two_le {η LPrev γPrev LCurr γCurr : ℝ} {k i : ℕ}
    (hη : 2 ≤ η) (hLPrev : 0 < LPrev) (hγPrev : 1 < γPrev)
    (hparams : IsAlgorithm1IterParams η LPrev γPrev LCurr γCurr k i) :
    (i : ℝ) ≤
      4 + Real.logb 2 (LCurr / LPrev) + Real.logb η ((γPrev - 1) / (γCurr - 1)) := by
  have hη_gt1 : 1 < η := by linarith
  have hbase := algorithm1_iter_check_count_le hη_gt1 hLPrev hγPrev hparams
  have hsq : 1 + η ≤ η ^ (2 : ℕ) := by nlinarith
  have hlog_le : Real.logb η (1 + η) ≤ 2 := by
    have h1 := Real.logb_le_logb_of_le hη_gt1 (by linarith : (0 : ℝ) < 1 + η) hsq
    rw [Real.logb_pow, Real.logb_self_eq_one hη_gt1] at h1
    norm_num at h1
    exact h1
  linarith

/-- Whenever `min (γPrev + η * (γPrev - 1)) 2 - 1 ≤ η * (γPrev - 1)` holds (for instance when
`γPrev = 2`), the per-iteration bound sharpens to Remark 2's constant `3`:
`(i : ℝ) ≤ 3 + Real.logb 2 (LCurr / LPrev) + Real.logb η ((γPrev - 1) / (γCurr - 1))`. -/
theorem algorithm1_iter_check_count_le_three_of_clip_le {η LPrev γPrev LCurr γCurr : ℝ} {k i : ℕ}
    (hη : 1 < η) (hLPrev : 0 < LPrev) (hγPrev : 1 < γPrev)
    (hparams : IsAlgorithm1IterParams η LPrev γPrev LCurr γCurr k i)
    (hclip : min (γPrev + η * (γPrev - 1)) 2 - 1 ≤ η * (γPrev - 1)) :
    (i : ℝ) ≤
      3 + Real.logb 2 (LCurr / LPrev) + Real.logb η ((γPrev - 1) / (γCurr - 1)) := by
  obtain ⟨hi1, heven, hodd⟩ := hparams
  have hη_pos : 0 < η := zero_lt_one.trans hη
  have hγPrev1 : 0 < γPrev - 1 := sub_pos.2 hγPrev
  set γ0 : ℝ := min (γPrev + η * (γPrev - 1)) 2
  have hγ0_gt1 : 1 < γ0 := lt_min (by nlinarith) one_lt_two
  have hγ01_pos : 0 < γ0 - 1 := sub_pos.2 hγ0_gt1
  have hi_sub : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub hi1, Nat.cast_one]
  by_cases hk : k % 2 = 0
  · obtain ⟨hLCurr, hγCurr⟩ := heven hk
    have hL_ratio : LCurr / LPrev = (2 : ℝ) ^ ((i : ℝ) - 2) := by
      rw [hLCurr]
      have h1 : (2 : ℝ) ^ (i - 1) * (LPrev / 2) / LPrev = (2 : ℝ) ^ (i - 1) / 2 := by
        field_simp
      rw [h1, ← rpow_natCast (2 : ℝ) (i - 1), hi_sub]
      have h2 : (i : ℝ) - 2 = ((i : ℝ) - 1) - 1 := by ring
      rw [h2, rpow_sub two_pos ((i : ℝ) - 1) 1, rpow_one]
    have hlogL : Real.logb 2 (LCurr / LPrev) = (i : ℝ) - 2 := by
      rw [hL_ratio, Real.logb_rpow two_pos one_lt_two.ne']
    have hγCurr1_pos : 0 < γCurr - 1 := by
      rw [hγCurr]
      exact hγ01_pos
    have hratio_ge : η⁻¹ ≤ (γPrev - 1) / (γCurr - 1) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hη_pos hγCurr1_pos, one_mul, hγCurr]
      linarith
    have hlogγ : -1 ≤ Real.logb η ((γPrev - 1) / (γCurr - 1)) := by
      have h1 := Real.logb_le_logb_of_le hη (inv_pos.2 hη_pos) hratio_ge
      rw [Real.logb_inv, Real.logb_self_eq_one hη] at h1
      exact h1
    linarith
  · obtain ⟨hLCurr, hγCurr⟩ := hodd hk
    have hL_ratio : LCurr / LPrev = (2 : ℝ) ^ (-1 : ℝ) := by
      rw [hLCurr]
      have h1 : LPrev / 2 / LPrev = (2 : ℝ)⁻¹ := by field_simp
      rw [h1, rpow_neg_one]
    have hlogL : Real.logb 2 (LCurr / LPrev) = -1 := by
      rw [hL_ratio, Real.logb_rpow two_pos one_lt_two.ne']
    have hpow_pos : 0 < η ^ (i - 1) := pow_pos hη_pos _
    have hγCurr1 : γCurr - 1 = (γ0 - 1) / η ^ (i - 1) := by
      rw [hγCurr]
      ring
    have hγCurr1_pos : 0 < γCurr - 1 := by
      rw [hγCurr1]
      exact div_pos hγ01_pos hpow_pos
    have hratio_ge : η ^ (i - 1) / η ≤ (γPrev - 1) / (γCurr - 1) := by
      rw [div_le_div_iff₀ hη_pos hγCurr1_pos, hγCurr1, mul_div_cancel₀ _ hpow_pos.ne']
      linarith [hclip]
    have hlogγ_le : Real.logb η (η ^ (i - 1) / η) ≤
        Real.logb η ((γPrev - 1) / (γCurr - 1)) :=
      Real.logb_le_logb_of_le hη (div_pos hpow_pos hη_pos) hratio_ge
    have hlogγ_eval : Real.logb η (η ^ (i - 1) / η) = (i : ℝ) - 2 := by
      rw [Real.logb_div hpow_pos.ne' hη_pos.ne', Real.logb_pow, hi_sub, Real.logb_self_eq_one hη]
      ring
    linarith

private theorem algorithm1_iter_zero_check_count_eq {η LInit : ℝ} {L γ : ℕ → ℝ} {i : ℕ → ℕ}
    (hη : 1 < η) (hLInit : 0 < LInit)
    (h0 : IsAlgorithm1IterParams η LInit 2 (L 0) (γ 0) 0 (i 0)) :
    γ 0 = 2 ∧ (i 0 : ℝ) = 2 + Real.logb 2 (L 0 / LInit) := by
  obtain ⟨hi1, heven, _⟩ := h0
  obtain ⟨hL0, hγ0⟩ := heven rfl
  have hγ0_eq : γ 0 = 2 := by
    rw [hγ0, min_eq_right]
    linarith
  have hi_sub : ((i 0 - 1 : ℕ) : ℝ) = (i 0 : ℝ) - 1 := by
    rw [Nat.cast_sub hi1, Nat.cast_one]
  have hL_ratio : L 0 / LInit = (2 : ℝ) ^ ((i 0 : ℝ) - 2) := by
    rw [hL0]
    have h1 : (2 : ℝ) ^ (i 0 - 1) * (LInit / 2) / LInit = (2 : ℝ) ^ (i 0 - 1) / 2 := by
      field_simp
    rw [h1, ← rpow_natCast (2 : ℝ) (i 0 - 1), hi_sub]
    have h2 : (i 0 : ℝ) - 2 = ((i 0 : ℝ) - 1) - 1 := by ring
    rw [h2, rpow_sub two_pos ((i 0 : ℝ) - 1) 1, rpow_one]
  have hlogL : Real.logb 2 (L 0 / LInit) = (i 0 : ℝ) - 2 := by
    rw [hL_ratio, Real.logb_rpow two_pos one_lt_two.ne']
  exact ⟨hγ0_eq, by linarith⟩

/-- **Remark 2.** Derived directly from the Algorithm 1
parameter dynamics `IsAlgorithm1ParamSeq η LInit L γ i` (`1 < η`, `0 < LInit`), the cumulative
number of inner-loop acceptance checks telescopes over both `Finset.Icc 1 N` and the full run
`Finset.range (N + 1)` (`k = 0, …, N`) to an `O(N)` bound. -/
theorem adaptiveFW_check_count_bound {η LInit : ℝ} {L γ : ℕ → ℝ} {i : ℕ → ℕ}
    (hη : 1 < η) (hLInit : 0 < LInit)
    (hseq : IsAlgorithm1ParamSeq η LInit L γ i) (N : ℕ) :
    let L_max := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one L
    let γ_min := (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one γ
    (∑ k ∈ Finset.Icc 1 N, (i k : ℝ)) ≤
        (2 + Real.logb η (1 + η)) * (N : ℝ) +
          Real.logb 2 (L N / L 0) + Real.logb η ((γ 0 - 1) / (γ N - 1)) ∧
      (∑ k ∈ Finset.range (N + 1), (i k : ℝ)) ≤
        (2 + Real.logb η (1 + η)) * (N : ℝ) + 2 +
          Real.logb 2 (L N / LInit) + Real.logb η ((γ 0 - 1) / (γ N - 1)) ∧
      (∑ k ∈ Finset.range (N + 1), (i k : ℝ)) ≤
        (2 + Real.logb η (1 + η)) * (N : ℝ) + 2 +
          Real.logb 2 (L_max / LInit) + Real.logb η ((γ 0 - 1) / (γ_min - 1)) := by
  intro L_max γ_min
  have hinv := algorithm1_param_pos_and_mem_Ioc hη hLInit hseq
  have hL_pos : ∀ k : ℕ, 0 < L k := fun k ↦ (hinv k).1
  have hγ_gt : ∀ k : ℕ, 1 < γ k := fun k ↦ (hinv k).2.1
  have hstep : ∀ x : ℕ,
      (i (x + 1) : ℝ) ≤
        (2 + Real.logb η (1 + η)) +
          (Real.logb 2 (L (x + 1)) - Real.logb 2 (L x)) +
          (Real.logb η (γ x - 1) - Real.logb η (γ (x + 1) - 1)) := by
    intro x
    have hs := algorithm1_iter_check_count_le hη (hL_pos x) (hγ_gt x) (hseq.2 x)
    rw [Real.logb_div (hL_pos (x + 1)).ne' (hL_pos x).ne',
      Real.logb_div (sub_pos.2 (hγ_gt x)).ne' (sub_pos.2 (hγ_gt (x + 1))).ne'] at hs
    exact hs
  have hIcc_eq : Finset.Icc 1 N = (Finset.range N).map ⟨(· + 1), Nat.succ_injective⟩ := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hm1, hmN⟩
      exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨x, hxN, rfl⟩
      omega
  have hsum_Icc :
      (∑ k ∈ Finset.Icc 1 N, (i k : ℝ)) ≤
        (2 + Real.logb η (1 + η)) * (N : ℝ) +
          Real.logb 2 (L N / L 0) + Real.logb η ((γ 0 - 1) / (γ N - 1)) := by
    rw [hIcc_eq, Finset.sum_map, Function.Embedding.coeFn_mk]
    have hsum_le := Finset.sum_le_sum fun x (_ : x ∈ Finset.range N) ↦ hstep x
    simp only [Finset.sum_add_distrib] at hsum_le
    have hsum_c :
        (∑ _ ∈ Finset.range N, (2 : ℝ)) + (∑ _ ∈ Finset.range N, Real.logb η (1 + η)) =
          (2 + Real.logb η (1 + η)) * (N : ℝ) := by
      simp
      ring
    have hsumL :
        (∑ x ∈ Finset.range N, (Real.logb 2 (L (x + 1)) - Real.logb 2 (L x))) =
          Real.logb 2 (L N / L 0) := by
      rw [Finset.sum_range_sub (fun x ↦ Real.logb 2 (L x)) N,
        Real.logb_div (hL_pos N).ne' (hL_pos 0).ne']
    have hsumγ :
        (∑ x ∈ Finset.range N, (Real.logb η (γ x - 1) - Real.logb η (γ (x + 1) - 1))) =
          Real.logb η ((γ 0 - 1) / (γ N - 1)) := by
      rw [Finset.sum_range_sub' (fun x ↦ Real.logb η (γ x - 1)) N,
        Real.logb_div (sub_pos.2 (hγ_gt 0)).ne' (sub_pos.2 (hγ_gt N)).ne']
    rw [hsum_c, hsumL, hsumγ] at hsum_le
    exact hsum_le
  have hsum_range_eq :
      (∑ k ∈ Finset.range (N + 1), (i k : ℝ)) =
        (∑ k ∈ Finset.Icc 1 N, (i k : ℝ)) + (i 0 : ℝ) := by
    rw [Finset.sum_range_succ', hIcc_eq, Finset.sum_map, Function.Embedding.coeFn_mk]
  have hi0_eq := (algorithm1_iter_zero_check_count_eq hη hLInit hseq.1).2
  have hlogL_tele :
      Real.logb 2 (L 0 / LInit) + Real.logb 2 (L N / L 0) = Real.logb 2 (L N / LInit) := by
    rw [Real.logb_div (hL_pos 0).ne' hLInit.ne',
      Real.logb_div (hL_pos N).ne' (hL_pos 0).ne',
      Real.logb_div (hL_pos N).ne' hLInit.ne']
    ring
  have hsum_range :
      (∑ k ∈ Finset.range (N + 1), (i k : ℝ)) ≤
        (2 + Real.logb η (1 + η)) * (N : ℝ) + 2 +
          Real.logb 2 (L N / LInit) + Real.logb η ((γ 0 - 1) / (γ N - 1)) := by
    linarith [hsum_range_eq, hsum_Icc, hi0_eq, hlogL_tele]
  have hN_mem : N ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.lt_succ_self N)
  have hL_le : L N ≤ L_max := Finset.le_sup' L hN_mem
  have hγ_ge_min : γ_min ≤ γ N := Finset.inf'_le γ hN_mem
  have hγ_min_gt : 1 < γ_min :=
    (Finset.lt_inf'_iff Finset.nonempty_range_add_one).2 fun k _ ↦ hγ_gt k
  have hlogL_max : Real.logb 2 (L N / LInit) ≤ Real.logb 2 (L_max / LInit) :=
    Real.logb_le_logb_of_le one_lt_two (div_pos (hL_pos N) hLInit)
      (div_le_div_of_nonneg_right hL_le hLInit.le)
  have hlogγ_min :
      Real.logb η ((γ 0 - 1) / (γ N - 1)) ≤ Real.logb η ((γ 0 - 1) / (γ_min - 1)) :=
    Real.logb_le_logb_of_le hη
      (div_pos (sub_pos.2 (hγ_gt 0)) (sub_pos.2 (hγ_gt N)))
      (div_le_div_of_nonneg_left (sub_pos.2 (hγ_gt 0)).le (sub_pos.2 hγ_min_gt)
        (sub_le_sub_right hγ_ge_min 1))
  exact ⟨hsum_Icc, hsum_range, by linarith⟩

/-- Specialization of `adaptiveFW_check_count_bound` when `2 ≤ η`, where
`2 + Real.logb η (1 + η) ≤ 4` gives explicit linear coefficient `4 * N`. -/
theorem adaptiveFW_check_count_bound_of_two_le {η LInit : ℝ} {L γ : ℕ → ℝ} {i : ℕ → ℕ}
    (hη : 2 ≤ η) (hLInit : 0 < LInit)
    (hseq : IsAlgorithm1ParamSeq η LInit L γ i) (N : ℕ) :
    let L_max := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one L
    let γ_min := (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one γ
    (∑ k ∈ Finset.Icc 1 N, (i k : ℝ)) ≤
        4 * (N : ℝ) + Real.logb 2 (L N / L 0) + Real.logb η ((γ 0 - 1) / (γ N - 1)) ∧
      (∑ k ∈ Finset.range (N + 1), (i k : ℝ)) ≤
        4 * (N : ℝ) + 2 + Real.logb 2 (L N / LInit) +
          Real.logb η ((γ 0 - 1) / (γ N - 1)) ∧
      (∑ k ∈ Finset.range (N + 1), (i k : ℝ)) ≤
        4 * (N : ℝ) + 2 + Real.logb 2 (L_max / LInit) +
          Real.logb η ((γ 0 - 1) / (γ_min - 1)) := by
  intro L_max γ_min
  have hη_gt1 : 1 < η := by linarith
  obtain ⟨h1, h2, h3⟩ := adaptiveFW_check_count_bound hη_gt1 hLInit hseq N
  have hsq : 1 + η ≤ η ^ (2 : ℕ) := by nlinarith
  have hlog_le : Real.logb η (1 + η) ≤ 2 := by
    have hle := Real.logb_le_logb_of_le hη_gt1 (by linarith : (0 : ℝ) < 1 + η) hsq
    rw [Real.logb_pow, Real.logb_self_eq_one hη_gt1] at hle
    norm_num at hle
    exact hle
  have hmul_le : (2 + Real.logb η (1 + η)) * (N : ℝ) ≤ 4 * (N : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Counterexample to equality in Remark 2.**
When `η = 2`, `LInit = 2`, and `i k = 1` for all `k` (`γ k = 2`, clipped by `γ_max = 2`),
`IsAlgorithm1ParamSeq 2 2 L γ i` holds, yet strict inequality `<` holds in Remark 2's sum
formula at `N = 2` (`2 < 4` on `Finset.Icc 1 2` and `3 < 4` on `Finset.range 3`); moreover, on an
unclipped even step (`γPrev = 5 / 4`, `γCurr = 7 / 4`, `η = 2`, `i = 1`), the per-step bound with
constant `3` fails because `1 > 3 + Real.logb 2 (1 / 2) +
  Real.logb 2 ((5 / 4 - 1) / (7 / 4 - 1))`. -/
theorem counterexample_remark2_check_count_strict_ineq :
    let L : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℤ))
    let γ : ℕ → ℝ := fun _ ↦ 2
    let i : ℕ → ℕ := fun _ ↦ 1
    IsAlgorithm1ParamSeq 2 2 L γ i ∧
      (∑ k ∈ Finset.Icc 1 2, (i k : ℝ)) <
        3 * (2 : ℝ) + Real.logb 2 (L 2 / L 0) + Real.logb 2 ((γ 0 - 1) / (γ 2 - 1)) ∧
      (∑ k ∈ Finset.range 3, (i k : ℝ)) <
        3 * (2 : ℝ) + Real.logb 2 (L 2 / L 0) + Real.logb 2 ((γ 0 - 1) / (γ 2 - 1)) ∧
      (IsAlgorithm1IterParams 2 2 (5 / 4) 1 (7 / 4) 0 1 ∧
        3 + Real.logb 2 (1 / 2) + Real.logb 2 ((5 / 4 - 1) / (7 / 4 - 1)) < (1 : ℝ)) := by
  intro L γ i
  have hseq : IsAlgorithm1ParamSeq 2 2 L γ i := by
    refine ⟨⟨le_rfl, fun _ ↦ ⟨by simp [L, i], by norm_num [γ]⟩, fun h ↦ absurd rfl h⟩, ?_⟩
    intro k
    have hL_step : L (k + 1) = L k / 2 := by
      dsimp only [L]
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num), zpow_neg_one,
        div_eq_mul_inv]
    refine ⟨le_rfl, fun _ ↦ ⟨?_, by norm_num [γ]⟩, fun _ ↦ ⟨hL_step, by norm_num [γ, i]⟩⟩
    simp [i, hL_step]
  have hL0 : L 0 = 1 := by simp [L]
  have hL2 : L 2 = (2 : ℝ) ^ (-2 : ℝ) := by
    dsimp only [L]
    norm_num
  have hlogL : Real.logb 2 (L 2 / L 0) = -2 := by
    rw [hL2, hL0, div_one, Real.logb_rpow two_pos one_lt_two.ne']
  have hlogγ : Real.logb 2 ((γ 0 - 1) / (γ 2 - 1)) = 0 := by
    norm_num [γ]
  have hsum_Icc : (∑ k ∈ Finset.Icc 1 2, (i k : ℝ)) = 2 := by
    norm_num [i, Finset.sum_Ico_succ_top]
  have hsum_range : (∑ k ∈ Finset.range 3, (i k : ℝ)) = 3 := by
    norm_num [i, Finset.sum_range_succ]
  have hunclipped : IsAlgorithm1IterParams 2 2 (5 / 4) 1 (7 / 4) 0 1 := by
    refine ⟨le_rfl, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun h ↦ absurd rfl h⟩
  have hlog_third : Real.logb 2 ((5 / 4 - 1) / (7 / 4 - 1)) < -1 := by
    have hrat : ((5 / 4 : ℝ) - 1) / ((7 / 4 : ℝ) - 1) = 3⁻¹ := by norm_num
    rw [hrat, Real.logb_inv]
    have hlt : (1 : ℝ) < Real.logb 2 3 := by
      have h1 := Real.logb_lt_logb one_lt_two two_pos (by norm_num : (2 : ℝ) < 3)
      rwa [Real.logb_self_eq_one one_lt_two] at h1
    linarith
  have hlog_half : Real.logb 2 (1 / 2) = -1 := by
    have h1 : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
    rw [h1, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  refine ⟨hseq, ?_, ?_, hunclipped, ?_⟩
  · rw [hsum_Icc, hlogL, hlogγ]
    norm_num
  · rw [hsum_range, hlogL, hlogγ]
    norm_num
  · linarith

end CheckCountBound

end Papers.arxiv_2507_05669
