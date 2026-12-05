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

public import PaperLib.Dynamics.Complex.WanderingDomain
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2511_23343.LocalLemma
public import Papers.arxiv_2511_23343.OrderExtremesAux

import PaperLib.Analysis.Complex.WarschawskiApprox
import PaperLib.Dynamics.Complex.FatouJulia
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Deriv
import Papers.arxiv_2511_23343.ApproxMethod
import Papers.arxiv_2511_23343.Parameters
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# Stage Limit Engine and Circle Local-Map Wrapper (`arXiv:2511.23343v1`, Corollary)

Paper-specific helper lemmas supporting `OrderExtremesZero.lean` and `OrderExtremes.lean`:
diagonal stage convergence, derivative and iterate stability, unit-disc wandering-domain and
univalence extraction (`wandering_of_stage_family`), and circle-domain local map construction
(`exists_circle_stage_gk`) under standard Lean axioms.

## Main declarations

* `isSimplyConnected_unitBall_stage`: simple connectedness of `Metric.ball 0 1`.
* `stage_cauchy_limit`, `stage_deriv_sub_one`, `stage_iterate_approx`: diagonal entire limit and
  iterative approximation on `closedBall 0 (1 + collarRadius τ n)`.
* `wandering_of_stage_family`: deduces `DisjointIterateWanderingDomain f (ball 0 1)`, iterate
  univalence, and pointwise stage approximation from any compatible collar-scale stage family
  `fSeq`.
* `exists_circle_stage_gk`: stage-`k` local construction map `g_k` on the unit disc via
  `exists_entire_local_construction`, valid for any `IsCollarScaleSeq τ` with large `τ 1`.
-/

public section

namespace Papers.arxiv_2511_23343

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Real Topology

/-! ### 1. Scale Helpers, Diagonal Limit, and Iterate Stability -/

/-- Simple connectedness of the open unit disc `Metric.ball (0 : ℂ) 1`. -/
lemma isSimplyConnected_unitBall_stage : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
  have hcs : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  exact @SimplyConnectedSpace.ofContractible _ _ hcs

/-- Monotonicity of a collar scale sequence on indices `≥ 1`. -/
lemma collar_seq_tau_mono {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) : τ j ≤ τ k := by
  induction hjk with
  | refl => exact le_rfl
  | @step m hm ih => exact ih.trans (hτ.tau_mono m (hj.trans hm))

/-- Antitonicity `collarRadius τ b ≤ collarRadius τ a` for `a ≤ b`. -/
lemma collar_seq_collarRadius_anti {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ) {a b : ℕ}
    (hab : a ≤ b) : collarRadius τ b ≤ collarRadius τ a := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ihm =>
    exact (collar_seq_collarRadius_bounds hτ m).2.2.1.trans
      (by linarith [(collar_seq_collarRadius_bounds hτ m).1, ihm])

/-- Exponential growth lower bounds `2 ^ (k + 10) ≤ log (τ k)` and `2 ^ (k + 10) ≤ τ k`. -/
lemma collar_seq_two_pow_le {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ) {k : ℕ}
    (hk : 1 ≤ k) : (2 : ℝ) ^ (k + 10) ≤ Real.log (τ k) ∧ (2 : ℝ) ^ (k + 10) ≤ τ k := by
  have he2 : (7 : ℝ) < Real.exp 2 := by
    have h1 := Real.exp_one_gt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have h1 : (2 : ℝ) ^ 11 ≤ Real.exp 8 := by
    rw [show (8 : ℝ) = ((4 : ℕ) : ℝ) * 2 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (2 : ℝ) ^ 11 ≤ 7 ^ 4).trans (pow_le_pow_left₀ (by norm_num) he2.le 4)
  have hlog : (2 : ℝ) ^ (k + 10) ≤ Real.log (τ k) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero =>
      have ht := Real.log_lt_log (Real.exp_pos _) hτ.tau_one_gt
      rw [Real.log_exp] at ht
      exact (by simpa using h1 : (2 : ℝ) ^ (1 + 10) ≤ Real.exp 8).trans ht.le
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := by omega
      have ih' := ih hm1
      have hll1 := collar_seq_log_log_gt hτ hm1
      have hll2 := collar_seq_log_log_gt hτ (by omega : 1 ≤ m + 2)
      have hc2 := hτ.log_log_ratio (m + 1) hm1
      have hmul : 2 * Real.log (Real.log (τ (m + 1))) ≤ Real.log (Real.log (τ (m + 2))) := by
        linarith [(div_le_iff₀ (by linarith)).mp hc2]
      have hlog1 : 0 < Real.log (τ (m + 1)) :=
        Real.log_pos ((Real.exp_zero.symm.trans_lt (Real.exp_lt_exp.mpr (Real.exp_pos 8))).trans
          (collar_seq_tau_gt hτ hm1))
      have hlog2 : 0 < Real.log (τ (m + 2)) :=
        Real.log_pos ((Real.exp_zero.symm.trans_lt (Real.exp_lt_exp.mpr (Real.exp_pos 8))).trans
          (collar_seq_tau_gt hτ (by omega : 1 ≤ m + 2)))
      have hsq : Real.log (τ (m + 1)) ^ 2 ≤ Real.log (τ (m + 2)) := by
        have h3 := Real.exp_le_exp.mpr hmul
        rw [show (2 : ℝ) * Real.log (Real.log (τ (m + 1))) =
          ((2 : ℕ) : ℝ) * Real.log (Real.log (τ (m + 1))) by norm_num, Real.exp_nat_mul,
          Real.exp_log hlog1, Real.exp_log hlog2] at h3
        exact h3
      have hpow : (2 : ℝ) ^ (m + 1 + 1 + 10) ≤ ((2 : ℝ) ^ (m + 1 + 10)) ^ 2 := by
        rw [← pow_mul, show m + 1 + 1 + 10 = m + 12 by omega, show (m + 1 + 10) * 2 =
          2 * m + 22 by omega]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact hpow.trans ((pow_le_pow_left₀ (by positivity) ih' 2).trans
        (by simpa only [show m + 1 + 1 = m + 2 by omega] using hsq))
  have hτ_pos : 0 < τ k := (Real.exp_pos _).trans (collar_seq_tau_gt hτ hk)
  exact ⟨hlog, hlog.trans ((Real.log_le_sub_one_of_pos hτ_pos).trans (by linarith))⟩

/-- Divergence `τ k → ∞` for any collar scale sequence. -/
lemma collar_seq_tau_tendsto_atTop {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ) :
    Tendsto τ atTop atTop := by
  refine tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦
    (collar_seq_two_pow_le hτ hk).2⟩) ?_
  have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact (hpow.const_mul_atTop (by positivity : (0 : ℝ) < (2 : ℝ) ^ 10)).congr
    fun k ↦ by rw [mul_comm, ← pow_add]

/-- Diagonal entire limit and quantitative uniform approximation on `closedBall 0 (2 * τ k + 1)`. -/
lemma stage_cauchy_limit {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ)
    {fSeq : ℕ → ℂ → ℂ} (hf_diff : ∀ k ≥ 1, Differentiable ℂ (fSeq k))
    (hf_cauchy : ∀ k ≥ 2, ∀ z ∈ closedBall (0 : ℂ) (2 * τ (k - 1) + 1),
      ‖fSeq k z - fSeq (k - 1) z‖ ≤ collarRadius τ (k + 1) ^ 2 / (2 : ℝ) ^ (k + 25)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ k ≥ 1, ∀ z ∈ closedBall (0 : ℂ) (2 * τ k + 1),
        ‖f z - fSeq k z‖ ≤ collarRadius τ (k + 2) ^ 2 / (2 : ℝ) ^ (k + 25)) := by
  have hgeom : ∀ (z : ℂ) (k : ℕ), 1 ≤ k → z ∈ closedBall (0 : ℂ) (2 * τ k + 1) →
      ∀ m : ℕ, ‖fSeq (k + m) z - fSeq k z‖ ≤
        collarRadius τ (k + 2) ^ 2 / (2 : ℝ) ^ (k + 25) * (1 - (1 / 2 : ℝ) ^ m) := by
    intro z k hk hz m
    induction m with
    | zero => simp
    | succ m ih =>
      have hkm : k ≤ k + m := Nat.le_add_right k m
      have hz_km : z ∈ closedBall (0 : ℂ) (2 * τ (k + m) + 1) := by
        rw [mem_closedBall_zero_iff] at hz ⊢
        linarith [collar_seq_tau_mono hτ hk hkm]
      have hstep := hf_cauchy (k + m + 1) (by omega) z hz_km
      rw [show k + m + 1 - 1 = k + m by omega] at hstep
      have hρ_le : collarRadius τ (k + m + 1 + 1) ≤ collarRadius τ (k + 2) :=
        collar_seq_collarRadius_anti hτ (by omega)
      have hρ_pos : 0 ≤ collarRadius τ (k + m + 2) :=
        (collar_seq_collarRadius_bounds hτ (k + m + 2)).1.le
      have hsq : collarRadius τ (k + m + 2) ^ 2 ≤ collarRadius τ (k + 2) ^ 2 :=
        pow_le_pow_left₀ hρ_pos hρ_le 2
      have hstep' : ‖fSeq (k + (m + 1)) z - fSeq (k + m) z‖ ≤
          collarRadius τ (k + 2) ^ 2 / (2 : ℝ) ^ (k + 25) * ((1 / 2 : ℝ) ^ (m + 1)) := by
        refine hstep.trans ?_
        rw [show (k + m + 1 + 25 : ℕ) = (k + 25) + (m + 1) by omega, pow_add,
          show (1 / 2 : ℝ) ^ (m + 1) = 1 / (2 : ℝ) ^ (m + 1) by simp [one_div],
          show collarRadius τ (k + 2) ^ 2 / (2 : ℝ) ^ (k + 25) * (1 / (2 : ℝ) ^ (m + 1)) =
            collarRadius τ (k + 2) ^ 2 / ((2 : ℝ) ^ (k + 25) * (2 : ℝ) ^ (m + 1)) by ring]
        exact div_le_div_of_nonneg_right hsq (by positivity)
      have htri := norm_add_le (fSeq (k + (m + 1)) z - fSeq (k + m) z) (fSeq (k + m) z - fSeq k z)
      rw [sub_add_sub_cancel] at htri
      have hpow : (1 - (1 / 2 : ℝ) ^ m) + (1 / 2 : ℝ) ^ (m + 1) = 1 - (1 / 2 : ℝ) ^ (m + 1) := by
        rw [pow_succ]; ring
      have hcomb : collarRadius τ (k + 2) ^ 2 / (2 : ℝ) ^ (k + 25) * ((1 / 2 : ℝ) ^ (m + 1)) +
          collarRadius τ (k + 2) ^ 2 / (2 : ℝ) ^ (k + 25) * (1 - (1 / 2 : ℝ) ^ m) =
          collarRadius τ (k + 2) ^ 2 / (2 : ℝ) ^ (k + 25) * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by
        rw [← mul_add, add_comm ((1 / 2 : ℝ) ^ (m + 1)), hpow]
      linarith only [htri, hstep', ih, hcomb]
  have hcauchy_pt : ∀ z : ℂ, CauchySeq (fun n : ℕ ↦ fSeq n z) := by
    intro z; rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨K, hK⟩ :=
      ((collar_seq_tau_tendsto_atTop hτ).eventually_ge_atTop (‖z‖)).exists_forall_of_atTop
    have hK1 : 1 ≤ max K 1 := le_max_right _ _
    have hz_ball : z ∈ closedBall (0 : ℂ) (2 * τ (max K 1) + 1) := by
      rw [mem_closedBall_zero_iff]
      have h1 := hK (max K 1) (le_max_left _ _)
      have hτ_pos := (Real.exp_pos _).trans (collar_seq_tau_gt hτ hK1)
      linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨max K 1 + N, fun m hm n hn ↦ ?_⟩
    have hm1 : 1 ≤ m := by omega
    have hn1 : 1 ≤ n := by omega
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm hn1 hm1 (le_of_not_ge hmn)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hz_m : z ∈ closedBall (0 : ℂ) (2 * τ m + 1) := by
      rw [mem_closedBall_zero_iff]
      have h1 := mem_closedBall_zero_iff.mp hz_ball
      linarith [collar_seq_tau_mono hτ hK1 (by omega : max K 1 ≤ m)]
    have hbd := hgeom z m hm1 hz_m d
    have hρ_lt : collarRadius τ (m + 2) ^ 2 ≤ 1 := by
      have h := (collar_seq_collarRadius_bounds hτ (m + 2)).2.1
      nlinarith [(collar_seq_collarRadius_bounds hτ (m + 2)).1]
    have hpow_ge : (N : ℝ) ≤ (2 : ℝ) ^ (m + 25) := by
      have h1 : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : N ≤ m)
      have h2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
      have h3 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 25) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hdiv_lt : (1 : ℝ) / (2 : ℝ) ^ (m + 25) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    have hsub1 : 1 - (1 / 2 : ℝ) ^ d ≤ 1 := by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) d]
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖fSeq (m + d) z - fSeq m z‖
        ≤ collarRadius τ (m + 2) ^ 2 / (2 : ℝ) ^ (m + 25) * (1 - (1 / 2 : ℝ) ^ d) := hbd
      _ ≤ 1 / (2 : ℝ) ^ (m + 25) * 1 := by
          refine mul_le_mul (div_le_div_of_nonneg_right hρ_lt (by positivity)) hsub1 ?_
            (by positivity)
          linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
            (n := d)]
      _ < ε := by linarith
  let f : ℂ → ℂ := fun z ↦ (cauchySeq_tendsto_of_complete (hcauchy_pt z)).choose
  have hf_tend : ∀ z : ℂ, Tendsto (fun n : ℕ ↦ fSeq n z) atTop (𝓝 (f z)) := fun z ↦
    (cauchySeq_tendsto_of_complete (hcauchy_pt z)).choose_spec
  have hf_bound : ∀ k ≥ 1, ∀ z ∈ closedBall (0 : ℂ) (2 * τ k + 1),
      ‖f z - fSeq k z‖ ≤ collarRadius τ (k + 2) ^ 2 / (2 : ℝ) ^ (k + 25) := by
    intro k hk z hz
    have h_ev : ∀ᶠ m in atTop, ‖fSeq (k + m) z - fSeq k z‖ ≤
        collarRadius τ (k + 2) ^ 2 / (2 : ℝ) ^ (k + 25) := by
      refine Eventually.of_forall fun m ↦ (hgeom z k hk hz m).trans ?_
      have hρ_nn : 0 ≤ collarRadius τ (k + 2) ^ 2 / (2 : ℝ) ^ (k + 25) := by positivity
      have h1 : 1 - (1 / 2 : ℝ) ^ m ≤ 1 := by
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
      exact mul_le_of_le_one_right hρ_nn h1
    have ht_lim : Tendsto (fun m ↦ ‖fSeq (k + m) z - fSeq k z‖) atTop (𝓝 ‖f z - fSeq k z‖) :=
      ((((hf_tend z).comp (tendsto_add_atTop_nat k)).congr fun m ↦ by
        simp [add_comm]).sub_const (fSeq k z)).norm
    exact le_of_tendsto ht_lim h_ev
  have hf_loc : TendstoLocallyUniformlyOn (fun k : ℕ ↦ fSeq (k + 1)) f atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨k₀, hk₀⟩ :=
      ((collar_seq_tau_tendsto_atTop hτ).eventually_ge_atTop (max R 0)).exists_forall_of_atTop
    let k : ℕ := max k₀ 1; have hk1 : 1 ≤ k := le_max_right _ _
    have hK_cb : K ⊆ closedBall (0 : ℂ) (2 * τ k + 1) := fun z hz ↦ by
      have h1 := mem_closedBall_zero_iff.mp (hKR hz)
      have h2 := hk₀ k (le_max_left _ _)
      have hτ_pos := (Real.exp_pos _).trans (collar_seq_tau_gt hτ hk1)
      rw [mem_closedBall_zero_iff]; linarith [le_max_left R 0]
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine Filter.eventually_atTop.mpr ⟨k + N, fun n hn z hz ↦ ?_⟩
    have hzn : z ∈ closedBall (0 : ℂ) (2 * τ (n + 1) + 1) := by
      have h1 := mem_closedBall_zero_iff.mp (hK_cb hz)
      rw [mem_closedBall_zero_iff]; linarith [collar_seq_tau_mono hτ hk1 (by omega : k ≤ n + 1)]
    have hbd := hf_bound (n + 1) (by omega) z hzn
    have hρ_le : collarRadius τ (n + 1 + 2) ^ 2 ≤ 1 := by
      have h := (collar_seq_collarRadius_bounds hτ (n + 1 + 2)).2.1
      nlinarith [(collar_seq_collarRadius_bounds hτ (n + 1 + 2)).1]
    have hpow_ge : (N : ℝ) ≤ (2 : ℝ) ^ (n + 1 + 25) := by
      have h1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N ≤ n)
      have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
      have h3 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1 + 25) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hdiv_lt : (1 : ℝ) / (2 : ℝ) ^ (n + 1 + 25) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    rw [dist_eq_norm]
    exact hbd.trans_lt ((div_le_div_of_nonneg_right hρ_le (by positivity)).trans_lt hdiv_lt)
  have hf_diff_univ : DifferentiableOn ℂ f Set.univ :=
    TendstoLocallyUniformlyOn.differentiableOn hf_loc (Eventually.of_forall fun k ↦
      (hf_diff (k + 1) (by omega)).differentiableOn) isOpen_univ
  exact ⟨f, differentiableOn_univ.mp hf_diff_univ, hf_bound⟩

/-- Transfers stage derivative control `‖deriv (fSeq k) w - 1‖ ≤ 1 / 16` to the limit `f`. -/
lemma stage_deriv_sub_one {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ)
    {fSeq : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf_diff : ∀ k ≥ 1, Differentiable ℂ (fSeq k))
    (hf_bound : ∀ k ≥ 1, ∀ z ∈ closedBall (0 : ℂ) (2 * τ k + 1),
      ‖f z - fSeq k z‖ ≤ collarRadius τ (k + 2) ^ 2 / (2 : ℝ) ^ (k + 25))
    (hf_deriv : ∀ k ≥ 1, ∀ w ∈ ball (τ k : ℂ)
      (1 + collarRadius τ (k + 1) + collarRadius τ k / 12), ‖deriv (fSeq k) w - 1‖ ≤ 1 / 16) :
    ∀ m ≥ 1, ∀ w ∈ ball (τ m : ℂ) (1 + collarRadius τ (m + 1) + collarRadius τ m / 24),
      ‖deriv f w - 1‖ ≤ 1 / 8 := by
  intro m hm w hw
  have hρm_pos := (collar_seq_collarRadius_bounds hτ m).1
  have hρm_lt := (collar_seq_collarRadius_bounds hτ m).2.1
  have hρm1_lt := (collar_seq_collarRadius_bounds hτ (m + 1)).2.1
  have hτm_ge4 : 4 < τ m := by
    have h1 := collar_seq_tau_gt hτ hm
    have h9 : 9 < Real.exp 8 := by linarith [Real.add_one_lt_exp (by norm_num : (8 : ℝ) ≠ 0)]
    linarith [Real.add_one_lt_exp (by linarith : (Real.exp 8 : ℝ) ≠ 0), h1]
  let R : ℝ := collarRadius τ m / 24; have hR_pos : 0 < R := by positivity
  have hball_sub : ball w R ⊆ ball (τ m : ℂ) (1 + collarRadius τ (m + 1) + collarRadius τ m / 12) :=
    fun v hv ↦ by
      rw [mem_ball] at hw hv ⊢
      calc dist v (τ m : ℂ) ≤ dist v w + dist w (τ m : ℂ) := dist_triangle _ _ _
        _ < R + (1 + collarRadius τ (m + 1) + collarRadius τ m / 24) := add_lt_add hv hw
        _ = 1 + collarRadius τ (m + 1) + collarRadius τ m / 12 := by dsimp [R]; ring
  have hball_cb : ball w R ⊆ closedBall (0 : ℂ) (2 * τ m + 1) := fun v hv ↦ by
    have hv' := mem_ball.mp (hball_sub hv); rw [mem_closedBall_zero_iff]
    have htri := norm_le_norm_add_norm_sub' v (τ m : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at htri
    rw [dist_eq_norm] at hv'; linarith
  have hcauchy := cauchy_deriv_le_of_ball_bound hR_pos
    (hf.sub (hf_diff m hm)).differentiableOn (z₀ := w)
    (M := collarRadius τ (m + 2) ^ 2 / (2 : ℝ) ^ (m + 25))
    fun v hv ↦ hf_bound m hm v (hball_cb hv)
  have hρ_le : collarRadius τ (m + 2) ≤ collarRadius τ m :=
    collar_seq_collarRadius_anti hτ (by omega)
  have hdiv_le : collarRadius τ (m + 2) ^ 2 / (2 : ℝ) ^ (m + 25) / R ≤ 1 / 16 := by
    have hsq : collarRadius τ (m + 2) ^ 2 ≤ collarRadius τ m ^ 2 :=
      pow_le_pow_left₀ (collar_seq_collarRadius_bounds hτ (m + 2)).1.le hρ_le 2
    have hpow : (2 : ℝ) ^ 26 ≤ (2 : ℝ) ^ (m + 25) := pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp [R]
    calc collarRadius τ (m + 2) ^ 2 / (2 : ℝ) ^ (m + 25) / (collarRadius τ m / 24)
        ≤ collarRadius τ m ^ 2 / (2 : ℝ) ^ 26 / (collarRadius τ m / 24) := by gcongr
      _ = 24 * collarRadius τ m / (2 : ℝ) ^ 26 := by field_simp [hρm_pos.ne']
      _ ≤ 1 / 16 := by linarith
  have hderiv_sub : deriv (f - fSeq m) w = deriv f w - deriv (fSeq m) w :=
    ((hf w).hasDerivAt.sub ((hf_diff m hm w).hasDerivAt)).deriv
  rw [hderiv_sub] at hcauchy
  have hderiv_m := hf_deriv m hm w (mem_ball.mpr (lt_trans (mem_ball.mp hw) (by linarith)))
  have htri := norm_add_le (deriv f w - deriv (fSeq m) w) (deriv (fSeq m) w - 1)
  rw [sub_add_sub_cancel] at htri; linarith

/-- Iterate approximation for the limit `f` against `z + τ n` and `(fSeq (n - 1))^[n] z`. -/
lemma stage_iterate_approx {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ)
    {fSeq : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf_bound : ∀ k ≥ 1, ∀ z ∈ closedBall (0 : ℂ) (2 * τ k + 1),
      ‖f z - fSeq k z‖ ≤ collarRadius τ (k + 2) ^ 2 / (2 : ℝ) ^ (k + 25))
    (hf_approx1 : ∀ z ∈ closedBall (0 : ℂ) (1 + collarRadius τ 1),
      ‖fSeq 1 z - (z + (τ 1 : ℂ))‖ < collarRadius τ 1 ^ 2 / 2 ^ 20)
    (hf_approx_succ : ∀ k ≥ 1, ∀ z ∈ closedBall (0 : ℂ) (1 + collarRadius τ (k + 1)),
      ‖(fSeq k)^[k + 1] z - (z + (τ (k + 1) : ℂ))‖ < collarRadius τ (k + 1) ^ 2 / 2 ^ 20)
    (hf_deriv : ∀ m ≥ 1, ∀ w ∈ ball (τ m : ℂ)
      (1 + collarRadius τ (m + 1) + collarRadius τ m / 24), ‖deriv f w - 1‖ ≤ 1 / 8) :
    ∀ n ≥ 1, ∀ z ∈ closedBall (0 : ℂ) (1 + collarRadius τ n),
      ‖f^[n] z - (z + (τ n : ℂ))‖ < collarRadius τ n ^ 2 / 2 ^ 19 ∧
        (2 ≤ n → ‖f^[n] z - (fSeq (n - 1))^[n] z‖ ≤ collarRadius τ n ^ 2 / 2 ^ 24) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn z hz
    have hρn_pos := (collar_seq_collarRadius_bounds hτ n).1
    have hρn_lt := (collar_seq_collarRadius_bounds hτ n).2.1
    have hτ_pos : ∀ m ≥ 1, 0 < τ m := fun m hm ↦ (Real.exp_pos _).trans (collar_seq_tau_gt hτ hm)
    have hτ_ge4 : ∀ m ≥ 1, 4 < τ m := fun m hm ↦ by
      have h1 := collar_seq_tau_gt hτ hm
      have h9 : 9 < Real.exp 8 := by linarith [Real.add_one_lt_exp (by norm_num : (8 : ℝ) ≠ 0)]
      linarith [Real.add_one_lt_exp (by linarith : (Real.exp 8 : ℝ) ≠ 0), h1]
    rcases eq_or_lt_of_le hn with rfl | hn2
    · refine ⟨?_, fun h2 ↦ absurd h2 (by omega)⟩
      have hz_cb : z ∈ closedBall (0 : ℂ) (2 * τ 1 + 1) := by
        rw [mem_closedBall_zero_iff] at hz ⊢; linarith [hτ_ge4 1 le_rfl]
      have hbd := hf_bound 1 le_rfl z hz_cb
      have hsq : collarRadius τ 3 ^ 2 ≤ collarRadius τ 1 ^ 2 :=
        pow_le_pow_left₀ (collar_seq_collarRadius_bounds hτ 3).1.le
          (collar_seq_collarRadius_anti hτ (by omega)) 2
      have hbd' : ‖f z - fSeq 1 z‖ ≤ collarRadius τ 1 ^ 2 / 2 ^ 26 :=
        hbd.trans (div_le_div_of_nonneg_right hsq (by positivity))
      have htri := norm_add_le (f z - fSeq 1 z) (fSeq 1 z - (z + (τ 1 : ℂ)))
      rw [sub_add_sub_cancel] at htri; rw [Function.iterate_one]
      have h1 := hf_approx1 z hz; have hpos : 0 < collarRadius τ 1 ^ 2 := sq_pos_of_pos hρn_pos
      linarith
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
      have hk1 : 1 ≤ k + 1 := by omega
      let δ : ℝ := collarRadius τ (k + 2) ^ 2 / (2 : ℝ) ^ (k + 26)
      have hδ_pos : 0 < δ := by positivity
      have hdiff_j : ∀ j ≤ k + 2,
          ‖f^[j] z - (fSeq (k + 1))^[j] z‖ ≤ ((2 : ℝ) ^ j - 1) * δ := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ihj =>
          have hj_le : j ≤ k + 1 := by omega
          have ihj' := ihj (by omega)
          rcases eq_or_ne j 0 with rfl | hj0
          · rw [zero_add, Function.iterate_one, Function.iterate_one, pow_one]
            have hz_cb : z ∈ closedBall (0 : ℂ) (2 * τ (k + 1) + 1) := by
              rw [mem_closedBall_zero_iff] at hz ⊢; linarith [hτ_ge4 (k + 1) hk1]
            have hbd := hf_bound (k + 1) hk1 z hz_cb
            have hsq : collarRadius τ (k + 3) ^ 2 ≤ collarRadius τ (k + 2) ^ 2 :=
              pow_le_pow_left₀ (collar_seq_collarRadius_bounds hτ (k + 3)).1.le
                (collar_seq_collarRadius_anti hτ (by omega)) 2
            have hbd' : ‖f z - fSeq (k + 1) z‖ ≤ δ := by
              refine hbd.trans ?_; dsimp [δ]; rw [show k + 1 + 25 = k + 26 by omega]
              exact div_le_div_of_nonneg_right hsq (by positivity)
            exact hbd'.trans_eq (by ring)
          · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
            have hz_j : z ∈ closedBall (0 : ℂ) (1 + collarRadius τ j) := by
              rw [mem_closedBall_zero_iff] at hz ⊢
              linarith [collar_seq_collarRadius_anti hτ (show j ≤ k + 2 by omega)]
            have hfj := (ih j (by omega) hj1 z hz_j).1
            have hρj_pos := (collar_seq_collarRadius_bounds hτ j).1
            have hρj_lt := (collar_seq_collarRadius_bounds hτ j).2.1
            have hρj1_le : collarRadius τ (k + 2) ≤ collarRadius τ (j + 1) :=
              collar_seq_collarRadius_anti hτ (by omega)
            have hρj_sq : collarRadius τ (k + 2) ^ 2 ≤ collarRadius τ j ^ 2 :=
              pow_le_pow_left₀ hρn_pos.le (collar_seq_collarRadius_anti hτ (by omega)) 2
            have hfj_ball : f^[j] z ∈
                ball (τ j : ℂ) (1 + collarRadius τ (j + 1) + collarRadius τ j / 24) := by
              rw [mem_ball, dist_eq_norm]
              have htri := norm_add_le (f^[j] z - (z + (τ j : ℂ))) z
              rw [show f^[j] z - (z + (τ j : ℂ)) + z = f^[j] z - (τ j : ℂ) by ring] at htri
              have hz_norm : ‖z‖ ≤ 1 + collarRadius τ (j + 1) :=
                (mem_closedBall_zero_iff.mp hz).trans (by linarith)
              have hsmall : collarRadius τ j ^ 2 / 2 ^ 19 < collarRadius τ j / 24 := by
                nlinarith [hρj_pos, hρj_lt]
              linarith
            have hpow_le : ((2 : ℝ) ^ j - 1) * δ ≤ collarRadius τ j ^ 2 / 2 ^ 25 := by
              have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) hj_le
              calc ((2 : ℝ) ^ j - 1) * δ ≤ (2 : ℝ) ^ j * δ := by nlinarith
                _ ≤ (2 : ℝ) ^ (k + 1) * (collarRadius τ j ^ 2 / (2 : ℝ) ^ (k + 26)) :=
                  mul_le_mul h1 (div_le_div_of_nonneg_right hρj_sq (by positivity))
                    hδ_pos.le (by positivity)
                _ = collarRadius τ j ^ 2 / 2 ^ 25 := by
                  rw [mul_div_assoc', show (2 : ℝ) ^ (k + 26) = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ 25 by
                    rw [← pow_add, show k + 1 + 25 = k + 26 by omega]]
                  field_simp
            let r_j : ℝ := 1 + collarRadius τ (j + 1) + collarRadius τ j / 24
            have hfj_seq_ball : (fSeq (k + 1))^[j] z ∈ ball (τ j : ℂ) r_j := by
              rw [mem_ball, dist_eq_norm]
              have htri1 :=
                norm_add_le ((fSeq (k + 1))^[j] z - f^[j] z) (f^[j] z - (z + (τ j : ℂ)))
              have htri2 := norm_add_le ((fSeq (k + 1))^[j] z - (z + (τ j : ℂ))) z
              rw [sub_add_sub_cancel] at htri1
              rw [show (fSeq (k + 1))^[j] z - (z + (τ j : ℂ)) + z =
                (fSeq (k + 1))^[j] z - (τ j : ℂ) by ring] at htri2
              rw [norm_sub_rev] at ihj'
              have hz_norm : ‖z‖ ≤ 1 + collarRadius τ (j + 1) :=
                (mem_closedBall_zero_iff.mp hz).trans (by linarith)
              have hsmall : collarRadius τ j ^ 2 / 2 ^ 19 + collarRadius τ j ^ 2 / 2 ^ 25 <
                  collarRadius τ j / 24 := by nlinarith [hρj_pos, hρj_lt]
              dsimp [r_j]; linarith
            have hderiv_bd : ∀ w ∈ ball (τ j : ℂ) r_j, ‖deriv f w‖ ≤ 2 := fun w hw ↦ by
              have h1 := hf_deriv j hj1 w hw
              have htri := norm_add_le (deriv f w - 1) 1
              rw [sub_add_cancel, norm_one] at htri; linarith
            have hlip := (convex_ball (τ j : ℂ) r_j).norm_image_sub_le_of_norm_deriv_le
              (fun w _ ↦ hf w) hderiv_bd hfj_seq_ball hfj_ball
            have hcb_seq : (fSeq (k + 1))^[j] z ∈ closedBall (0 : ℂ) (2 * τ (k + 1) + 1) := by
              rw [mem_closedBall_zero_iff]
              have htri := norm_le_norm_add_norm_sub' ((fSeq (k + 1))^[j] z) (τ j : ℂ)
              rw [Complex.norm_real, Real.norm_of_nonneg (hτ_pos j hj1).le] at htri
              have hρj1_lt := (collar_seq_collarRadius_bounds hτ (j + 1)).2.1
              have hmem := mem_ball.mp hfj_seq_ball; rw [dist_eq_norm] at hmem
              have hτ_le := collar_seq_tau_mono hτ hj1 hj_le; have h4 := hτ_ge4 (k + 1) hk1
              dsimp [r_j] at hmem; linarith
            have hbd_step := hf_bound (k + 1) hk1 ((fSeq (k + 1))^[j] z) hcb_seq
            have hsq3 : collarRadius τ (k + 3) ^ 2 ≤ collarRadius τ (k + 2) ^ 2 :=
              pow_le_pow_left₀ (collar_seq_collarRadius_bounds hτ (k + 3)).1.le
                (collar_seq_collarRadius_anti hτ (by omega)) 2
            have hbd_step' :
                ‖f ((fSeq (k + 1))^[j] z) - fSeq (k + 1) ((fSeq (k + 1))^[j] z)‖ ≤ δ := by
              refine hbd_step.trans ?_; dsimp [δ]; rw [show k + 1 + 25 = k + 26 by omega]
              exact div_le_div_of_nonneg_right hsq3 (by positivity)
            calc ‖f^[j + 1] z - (fSeq (k + 1))^[j + 1] z‖
                = ‖f (f^[j] z) - fSeq (k + 1) ((fSeq (k + 1))^[j] z)‖ := by
                  simp only [Function.iterate_succ_apply']
              _ ≤ ‖f (f^[j] z) - f ((fSeq (k + 1))^[j] z)‖ +
                  ‖f ((fSeq (k + 1))^[j] z) - fSeq (k + 1) ((fSeq (k + 1))^[j] z)‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ 2 * ‖f^[j] z - (fSeq (k + 1))^[j] z‖ + δ := add_le_add hlip hbd_step'
              _ ≤ 2 * (((2 : ℝ) ^ j - 1) * δ) + δ :=
                  add_le_add (mul_le_mul_of_nonneg_left ihj' (by norm_num)) le_rfl
              _ = ((2 : ℝ) ^ (j + 1) - 1) * δ := by rw [pow_succ]; ring
      have hfinal := hdiff_j (k + 2) le_rfl
      have hpow_final : ((2 : ℝ) ^ (k + 2) - 1) * δ ≤ collarRadius τ (k + 2) ^ 2 / 2 ^ 24 := by
        calc ((2 : ℝ) ^ (k + 2) - 1) * δ ≤ (2 : ℝ) ^ (k + 2) * δ := by nlinarith
          _ = collarRadius τ (k + 2) ^ 2 / 2 ^ 24 := by
              dsimp [δ]
              rw [mul_div_assoc', show (2 : ℝ) ^ (k + 26) = (2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ 24 by
                rw [← pow_add, show k + 2 + 24 = k + 26 by omega]]
              field_simp
      have hpart2 : ‖f^[k + 2] z - (fSeq (k + 2 - 1))^[k + 2] z‖ ≤
          collarRadius τ (k + 2) ^ 2 / 2 ^ 24 := by
        simpa [show k + 2 - 1 = k + 1 by omega] using hfinal.trans hpow_final
      refine ⟨?_, fun _ ↦ hpart2⟩
      have htri := norm_add_le (f^[k + 2] z - (fSeq (k + 1))^[k + 2] z)
        ((fSeq (k + 1))^[k + 2] z - (z + (τ (k + 2) : ℂ)))
      rw [sub_add_sub_cancel] at htri
      have hseq := hf_approx_succ (k + 1) hk1 z hz
      rw [show k + 1 + 1 = k + 2 by omega] at hseq
      have hpos2 : 0 < collarRadius τ (k + 2) ^ 2 :=
        sq_pos_of_pos (collar_seq_collarRadius_bounds hτ (k + 2)).1
      linarith [hfinal.trans hpow_final, hseq]

/-! ### 2. Unit-Disc Wandering Domain & Univalence Extraction -/

/-- Extracts `Dynamics.DisjointIterateWanderingDomain f (ball 0 1)`, univalence of all iterates
`f^[n]` on `ball 0 1`, and the diagonal stage approximation `‖f z - fSeq k z‖` from a collar
stage family. -/
lemma wandering_of_stage_family {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ)
    {fSeq : ℕ → ℂ → ℂ}
    (hf_diff : ∀ k ≥ 1, Differentiable ℂ (fSeq k))
    (hf_cauchy : ∀ k ≥ 2, ∀ z ∈ closedBall (0 : ℂ) (2 * τ (k - 1) + 1),
      ‖fSeq k z - fSeq (k - 1) z‖ ≤ collarRadius τ (k + 1) ^ 2 / (2 : ℝ) ^ (k + 25))
    (hf_approx1 : ∀ z ∈ closedBall (0 : ℂ) (1 + collarRadius τ 1),
      ‖fSeq 1 z - (z + (τ 1 : ℂ))‖ < collarRadius τ 1 ^ 2 / 2 ^ 20)
    (hf_approx_succ : ∀ k ≥ 1, ∀ z ∈ closedBall (0 : ℂ) (1 + collarRadius τ (k + 1)),
      ‖(fSeq k)^[k + 1] z - (z + (τ (k + 1) : ℂ))‖ < collarRadius τ (k + 1) ^ 2 / 2 ^ 20)
    (hf_deriv : ∀ k ≥ 1, ∀ w ∈ ball (τ k : ℂ)
      (1 + collarRadius τ (k + 1) + collarRadius τ k / 12), ‖deriv (fSeq k) w - 1‖ ≤ 1 / 16)
    (hf1_attr : ∀ z ∈ closedBall (-(τ 1 : ℂ)) (3 / 4), ‖fSeq 1 z - (-(τ 1 : ℂ))‖ ≤ 1 / 4)
    (hf_net1 : ∀ a ∈ unitCircleNet τ 1,
      Set.MapsTo (fSeq 1) (closedBall (fSeq 1 a) (collarRadius τ 1 ^ 2 / 2 ^ 24))
        (closedBall (-(τ 1 : ℂ)) (1 / 4)))
    (hf_net_succ : ∀ k ≥ 2, ∀ a ∈ unitCircleNet τ k,
      Set.MapsTo (fSeq k) (closedBall ((fSeq (k - 1))^[k] a) (collarRadius τ k ^ 2 / 2 ^ 24))
        (closedBall (-(τ 1 : ℂ)) (1 / 4))) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      Dynamics.DisjointIterateWanderingDomain f (Metric.ball 0 1) ∧
      (∀ n : ℕ, Set.InjOn (f^[n]) (Metric.ball 0 1)) ∧
      (∀ k ≥ 1, ∀ z ∈ closedBall (0 : ℂ) (2 * τ k + 1),
        ‖f z - fSeq k z‖ ≤ collarRadius τ (k + 2) ^ 2 / (2 : ℝ) ^ (k + 25)) := by
  obtain ⟨f, hf_hol, hf_bound⟩ := stage_cauchy_limit hτ hf_diff hf_cauchy
  have hf_der := stage_deriv_sub_one hτ hf_hol hf_diff hf_bound hf_deriv
  have hf_iter :=
    stage_iterate_approx hτ hf_hol hf_bound hf_approx1 hf_approx_succ hf_der
  have hτ_pos : ∀ k ≥ 1, 0 < τ k := fun k hk ↦ (Real.exp_pos _).trans (collar_seq_tau_gt hτ hk)
  have hτ1_gt : 8 < τ 1 := by
    have h1 := collar_seq_tau_gt hτ le_rfl
    have h9 : 9 < Real.exp 8 := by linarith [Real.add_one_lt_exp (by norm_num : (8 : ℝ) ≠ 0)]
    linarith [Real.add_one_lt_exp (by linarith : (Real.exp 8 : ℝ) ≠ 0), h1]
  have hf_iter_ball : ∀ n ≥ 1, ∀ z ∈ ball (0 : ℂ) 1,
      ‖f^[n] z‖ ≥ τ n - 2 := fun n hn z hz ↦ by
    have hρn := (collar_seq_collarRadius_bounds hτ n).1
    have hρn_lt := (collar_seq_collarRadius_bounds hτ n).2.1
    have hcb : z ∈ closedBall (0 : ℂ) (1 + collarRadius τ n) :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz)
    have h1 := (hf_iter n hn z hcb).1
    have htri := norm_sub_norm_le (τ n : ℂ) (f^[n] z)
    have h2 := norm_add_le (f^[n] z - (z + (τ n : ℂ))) z
    rw [show f^[n] z - (z + (τ n : ℂ)) + z = f^[n] z - (τ n : ℂ) by ring, norm_sub_rev] at h2
    rw [Complex.norm_real, Real.norm_of_nonneg (hτ_pos n hn).le] at htri
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hsq : collarRadius τ n ^ 2 / 2 ^ 19 < 1 := by nlinarith
    linarith
  have hcob : Dynamics.TendstoLocallyUniformlyCoboundedOn
      (fun n : ℕ ↦ f^[n]) (ball (0 : ℂ) 1) := by
    rw [Dynamics.tendstoLocallyUniformlyCoboundedOn_iff]
    intro K hKU _ M
    obtain ⟨N, hN⟩ :=
      ((collar_seq_tau_tendsto_atTop hτ).eventually_ge_atTop (M + 2)).exists_forall_of_atTop
    refine eventually_atTop.mpr ⟨max N 1, fun n hn z hz ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    linarith [hf_iter_ball n hn1 z (hKU hz), hN n (le_trans (le_max_left _ _) hn)]
  let A : Set ℂ := ball (-(τ 1 : ℂ)) (3 / 4)
  have hf_maps_A : Set.MapsTo f (closedBall (-(τ 1 : ℂ)) (3 / 4)) A := fun z hz ↦ by
    have hzn : z ∈ closedBall (0 : ℂ) (2 * τ 1 + 1) := by
      rw [mem_closedBall_zero_iff]
      have htri := norm_le_norm_add_norm_sub' z (-(τ 1 : ℂ))
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (hτ_pos 1 le_rfl).le] at htri
      linarith [mem_closedBall_iff_norm.mp hz, hτ1_gt]
    have hbd := hf_bound 1 le_rfl z hzn
    have hρ3_lt : collarRadius τ 3 ^ 2 / (2 : ℝ) ^ 26 < 1 / 4 := by
      have h := (collar_seq_collarRadius_bounds hτ 3).2.1
      nlinarith [(collar_seq_collarRadius_bounds hτ 3).1]
    have htri := norm_add_le (f z - fSeq 1 z) (fSeq 1 z - (-(τ 1 : ℂ)))
    rw [sub_add_sub_cancel] at htri
    rw [mem_ball, dist_eq_norm]; linarith [hf1_attr z hz]
  have hf_iter_A : ∀ {z : ℂ}, z ∈ A → ∀ m : ℕ, f^[m] z ∈ A := by
    intro z hz m; induction m with
    | zero => simpa using hz
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hf_maps_A (ball_subset_closedBall ih)
  have hfr_julia : frontier (ball (0 : ℂ) 1) ⊆ Dynamics.juliaSet f := by
    intro ζ hζ; rw [Dynamics.mem_juliaSet_iff, Dynamics.mem_fatouSet_iff]
    rintro ⟨V, hVo, _, hζV, hVn⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hVo ζ hζV
    obtain ⟨k, hk1_max, a, ha, ha_dist⟩ :=
      frontier_unitBall_accum_unitCircleNet hτ hζ hr_pos 1
    have hk1 : 1 ≤ k := (le_max_right _ _).trans hk1_max
    have haV : a ∈ V := hr_sub (mem_ball_iff_norm.mpr ha_dist)
    have hζ_norm : ‖ζ‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (frontier_ball (0 : ℂ) one_ne_zero ▸ hζ)
    let δ : ℝ := min (r / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
    let z₀ : ℂ := ((1 - δ : ℝ) : ℂ) * ζ
    have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
        linarith [min_le_right (r / 2) (1 / 2)]), hζ_norm, mul_one]
      linarith
    have hz₀_V : z₀ ∈ V := hr_sub (by
      rw [mem_ball, dist_eq_norm, show z₀ - ζ = ((-(δ : ℝ) : ℝ) : ℂ) * ζ by
        dsimp [z₀]; push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos hδ_pos, hζ_norm, mul_one]
      linarith [min_le_left (r / 2) (1 / 2)])
    have ha_fk1_A : f^[k + 1] a ∈ A := by
      have ha_norm : ‖a‖ = 1 + collarRadius τ k := (unitCircleNet_props hτ k).2.2.1 a ha
      have ha_cb_k : a ∈ closedBall (0 : ℂ) (1 + collarRadius τ k) := by
        rw [mem_closedBall_zero_iff, ha_norm]
      have hρk_lt := (collar_seq_collarRadius_bounds hτ k).2.1
      have hf_in_ball : ∀ x ∈ closedBall (-(τ 1 : ℂ)) (1 / 4), ∀ u : ℂ,
          ‖u - x‖ ≤ collarRadius τ (k + 2) ^ 2 / (2 : ℝ) ^ (k + 25) → u ∈ A := by
        intro x hx u hux
        have hρ_lt := (collar_seq_collarRadius_bounds hτ (k + 2)).2.1
        have hρ_nn := (collar_seq_collarRadius_bounds hτ (k + 2)).1.le
        have hpow : (2 : ℝ) ^ 26 ≤ (2 : ℝ) ^ (k + 25) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hq : collarRadius τ (k + 2) ^ 2 / (2 : ℝ) ^ (k + 25) < 1 / 4 := by
          have h1 : collarRadius τ (k + 2) ^ 2 ≤ 1 / 64 := by nlinarith
          have h2 : (1 / 64 : ℝ) / (2 : ℝ) ^ (k + 25) ≤ (1 / 64) / 2 ^ 26 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
          linarith [div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ (2 : ℝ) ^ (k + 25))]
        have htri := norm_add_le (u - x) (x - (-(τ 1 : ℂ)))
        rw [sub_add_sub_cancel] at htri
        rw [mem_ball, dist_eq_norm]; linarith [mem_closedBall_iff_norm.mp hx]
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · have ha_cb2 : a ∈ closedBall (0 : ℂ) (2 * τ 1 + 1) := by
          rw [mem_closedBall_zero_iff, ha_norm]; linarith [hτ1_gt]
        have hfa := hf_bound 1 le_rfl a ha_cb2
        have hfa_close : f a ∈ closedBall (fSeq 1 a) (collarRadius τ 1 ^ 2 / 2 ^ 24) := by
          have hsq : collarRadius τ 3 ^ 2 ≤ collarRadius τ 1 ^ 2 :=
            pow_le_pow_left₀ (collar_seq_collarRadius_bounds hτ 3).1.le
              (collar_seq_collarRadius_anti hτ (by omega)) 2
          rw [mem_closedBall, dist_eq_norm]
          exact hfa.trans (div_le_div₀ (by positivity) hsq (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by omega)))
        have hf1_fa := hf_net1 a ha hfa_close
        have hfa_norm : ‖f a‖ ≤ 2 * τ 1 + 1 := by
          have htri := norm_add_le (f a - (a + (τ 1 : ℂ))) (a + (τ 1 : ℂ))
          rw [sub_add_cancel] at htri
          have htri2 := norm_add_le a (τ 1 : ℂ)
          rw [Complex.norm_real, Real.norm_of_nonneg (hτ_pos 1 le_rfl).le] at htri2
          have hρ1_pos := (collar_seq_collarRadius_bounds hτ 1).1
          have hρ1_lt := (collar_seq_collarRadius_bounds hτ 1).2.1
          have hiter1 := (hf_iter 1 le_rfl a ha_cb_k).1; rw [Function.iterate_one] at hiter1
          have hsq : collarRadius τ 1 ^ 2 / 2 ^ 19 < 1 := by nlinarith
          linarith
        rw [show (1 + 1 : ℕ) = 2 by rfl, Function.iterate_succ_apply', Function.iterate_one]
        exact hf_in_ball (fSeq 1 (f a)) hf1_fa (f (f a))
          (hf_bound 1 le_rfl (f a) (mem_closedBall_zero_iff.mpr hfa_norm))
      · have hk1' : 1 ≤ k - 1 := by omega
        have hiter_k := hf_iter k hk1 a ha_cb_k
        have hfk_close : f^[k] a ∈
            closedBall ((fSeq (k - 1))^[k] a) (collarRadius τ k ^ 2 / 2 ^ 24) := by
          rw [mem_closedBall, dist_eq_norm]; exact hiter_k.2 hk2
        have hfk_net := hf_net_succ k hk2 a ha hfk_close
        have hfk_norm : ‖f^[k] a‖ ≤ 2 * τ k + 1 := by
          have htri := norm_add_le (f^[k] a - (a + (τ k : ℂ))) (a + (τ k : ℂ))
          rw [sub_add_cancel] at htri
          have htri2 := norm_add_le a (τ k : ℂ)
          rw [Complex.norm_real, Real.norm_of_nonneg (hτ_pos k hk1).le] at htri2
          have hρk_pos := (collar_seq_collarRadius_bounds hτ k).1
          have hsq : collarRadius τ k ^ 2 / 2 ^ 19 < 1 := by nlinarith
          have hk4 : 8 < τ k := hτ1_gt.trans_le (collar_seq_tau_mono hτ le_rfl hk1)
          linarith [hiter_k.1]
        rw [Function.iterate_succ_apply']
        exact hf_in_ball (fSeq k (f^[k] a)) hfk_net (f (f^[k] a))
          (hf_bound k hk1 (f^[k] a) (mem_closedBall_zero_iff.mpr hfk_norm))
    obtain ⟨φ, hφ_mono, ⟨h, _, hh_conv⟩ | hV_cob⟩ := hVn (fun n ↦ f^[n]) fun n ↦ ⟨n, rfl⟩
    · have hcomp := (hh_conv.tendsto_at hz₀_V).norm
      have hbd : ∀ᶠ m in atTop, ‖h z₀‖ + 1 ≤ ‖f^[φ m] z₀‖ := by
        have htau := (collar_seq_tau_tendsto_atTop hτ).eventually_ge_atTop (‖h z₀‖ + 3)
        obtain ⟨N, hN⟩ := htau.exists_forall_of_atTop
        refine (hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop (max N 1))).mono fun m hm ↦ ?_
        have hφ1 : 1 ≤ φ m := le_trans (le_max_right _ _) hm
        linarith [hf_iter_ball (φ m) hφ1 z₀ hz₀_ball, hN (φ m) (le_trans (le_max_left _ _) hm)]
      have hle := ge_of_tendsto hcomp hbd; linarith
    · have ha_bdd : ∀ m ≥ k + 1, ‖f^[m] a‖ ≤ τ 1 + 3 / 4 := fun m hm ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        rw [add_comm, Function.iterate_add_apply]
        have hmem : f^[d] (f^[k + 1] a) ∈ A := hf_iter_A ha_fk1_A d
        have htri := norm_add_le (f^[d] (f^[k + 1] a) - (-(τ 1 : ℂ))) (-(τ 1 : ℂ))
        rw [sub_add_cancel, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hτ_pos 1 le_rfl).le]
          at htri
        linarith [mem_ball_iff_norm.mp hmem]
      have hcob_a := hV_cob {a} (singleton_subset_iff.mpr haV) isCompact_singleton (τ 1 + 1)
      obtain ⟨N, hN⟩ := hcob_a.exists_forall_of_atTop
      let m : ℕ := max N (k + 1)
      have hm_le : k + 1 ≤ φ m := (le_max_right N (k + 1)).trans (hφ_mono.id_le m)
      have h_lo := hN m (le_max_left _ _) a rfl
      have h_hi := ha_bdd (φ m) hm_le; linarith
  have hfc : Dynamics.PlanarFatouComponent f (ball 0 1) :=
    Dynamics.planarFatouComponent_of_tendstoLocallyUniformlyCoboundedOn hf_hol isOpen_ball
      ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩) hcob hfr_julia
  have hdisj :
      Pairwise fun m n : ℕ ↦ Disjoint (f^[m] '' ball (0 : ℂ) 1) (f^[n] '' ball (0 : ℂ) 1) := by
    have hdisj_lt : ∀ {m n : ℕ}, m < n →
        Disjoint (f^[m] '' ball (0 : ℂ) 1) (f^[n] '' ball (0 : ℂ) 1) := by
      intro m n hmn
      rw [disjoint_left]; rintro y ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
      have hn1 : 1 ≤ n := by omega
      have hz₂_cb : z₂ ∈ closedBall (0 : ℂ) (1 + collarRadius τ n) :=
        closedBall_subset_closedBall (by linarith [(collar_seq_collarRadius_bounds hτ n).1])
          (ball_subset_closedBall hz₂)
      have h2 := (hf_iter n hn1 z₂ hz₂_cb).1
      have hρn_lt := (collar_seq_collarRadius_bounds hτ n).2.1
      have hρn_pos := (collar_seq_collarRadius_bounds hτ n).1
      have hsq_n : collarRadius τ n ^ 2 / 2 ^ 19 < 1 := by nlinarith
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
      · simp only [Function.iterate_zero, id_eq] at heq
        have htri := norm_sub_norm_le (τ n : ℂ) (f^[n] z₂)
        have htri2 := norm_add_le (f^[n] z₂ - (z₂ + (τ n : ℂ))) z₂
        rw [show f^[n] z₂ - (z₂ + (τ n : ℂ)) + z₂ = f^[n] z₂ - (τ n : ℂ) by ring,
          norm_sub_rev] at htri2
        rw [Complex.norm_real, Real.norm_of_nonneg (hτ_pos n hn1).le] at htri
        have hτn_gt : 8 < τ n := hτ1_gt.trans_le (collar_seq_tau_mono hτ le_rfl hn1)
        have htn_lo : τ n - 2 < ‖f^[n] z₂‖ := by linarith [mem_ball_zero_iff.mp hz₂]
        rw [heq] at htn_lo
        linarith [mem_ball_zero_iff.mp hz₁, htn_lo]
      · have hz₁_cb : z₁ ∈ closedBall (0 : ℂ) (1 + collarRadius τ m) :=
          closedBall_subset_closedBall (by linarith [(collar_seq_collarRadius_bounds hτ m).1])
            (ball_subset_closedBall hz₁)
        have h1 := (hf_iter m hm1 z₁ hz₁_cb).1
        have hρm_lt := (collar_seq_collarRadius_bounds hτ m).2.1
        have hρm_pos := (collar_seq_collarRadius_bounds hτ m).1
        have hsq_m : collarRadius τ m ^ 2 / 2 ^ 19 < 1 := by nlinarith
        have htri1 := norm_add_le (f^[m] z₁ - (z₁ + (τ m : ℂ))) z₁
        rw [show f^[m] z₁ - (z₁ + (τ m : ℂ)) + z₁ = f^[m] z₁ - (τ m : ℂ) by ring] at htri1
        have htri2 := norm_sub_norm_le (τ n : ℂ) (f^[n] z₂)
        have htri3 := norm_add_le (f^[n] z₂ - (z₂ + (τ n : ℂ))) z₂
        rw [show f^[n] z₂ - (z₂ + (τ n : ℂ)) + z₂ = f^[n] z₂ - (τ n : ℂ) by ring,
          norm_sub_rev] at htri3
        rw [Complex.norm_real, Real.norm_of_nonneg (hτ_pos n hn1).le] at htri2
        have htm_hi : ‖f^[m] z₁‖ < τ m + 2 := by
          have h := norm_le_norm_add_norm_sub' (f^[m] z₁) (τ m : ℂ)
          rw [Complex.norm_real, Real.norm_of_nonneg (hτ_pos m hm1).le] at h
          linarith [mem_ball_zero_iff.mp hz₁]
        have htn_lo : τ n - 2 < ‖f^[n] z₂‖ := by linarith [mem_ball_zero_iff.mp hz₂]
        have hstep4 : τ m + 4 ≤ τ n := by
          have hpow := (collar_seq_two_pow_le hτ hm1).2
          have hm1_le : m + 1 ≤ n := by omega
          have h1τm : (1 : ℝ) < τ m := (by norm_num : (1 : ℝ) < 8).trans
            (hτ1_gt.trans_le (collar_seq_tau_mono hτ le_rfl hm1))
          have hlog_m : 0 < Real.log (τ m) := Real.log_pos h1τm
          have hll_m := collar_seq_log_log_gt hτ hm1
          have hc2 := hτ.log_log_ratio m hm1
          have hll_m1 := collar_seq_log_log_gt hτ (by omega : 1 ≤ m + 1)
          have hmul : 2 * Real.log (Real.log (τ m)) ≤ Real.log (Real.log (τ (m + 1))) := by
            linarith [(div_le_iff₀ (by linarith)).mp hc2]
          have h1τm1 : (1 : ℝ) < τ (m + 1) := h1τm.trans_le (hτ.tau_mono m hm1)
          have hlog_m1 : 0 < Real.log (τ (m + 1)) := Real.log_pos h1τm1
          have hsq : Real.log (τ m) ^ 2 ≤ Real.log (τ (m + 1)) := by
            have h3 := Real.exp_le_exp.mpr hmul
            rw [show (2 : ℝ) * Real.log (Real.log (τ m)) =
              ((2 : ℕ) : ℝ) * Real.log (Real.log (τ m)) by norm_num, Real.exp_nat_mul,
              Real.exp_log hlog_m, Real.exp_log hlog_m1] at h3
            exact h3
          have h2le : 2 * Real.log (τ m) ≤ Real.log (τ (m + 1)) := by
            have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 10) := by
              simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ m + 10)
            have hle : (2 : ℝ) ≤ Real.log (τ m) := h2pow.trans (collar_seq_two_pow_le hτ hm1).1
            nlinarith
          have hpow2 : τ m ^ 2 ≤ τ (m + 1) := by
            have h3 := Real.exp_le_exp.mpr h2le
            rw [show (2 : ℝ) * Real.log (τ m) = ((2 : ℕ) : ℝ) * Real.log (τ m) by norm_num,
              Real.exp_nat_mul, Real.exp_log (hτ_pos m hm1),
              Real.exp_log (hτ_pos (m + 1) (by omega))] at h3
            exact h3
          have htm_gt8 : 8 < τ m := hτ1_gt.trans_le (collar_seq_tau_mono hτ le_rfl hm1)
          have hm1_le_n : τ (m + 1) ≤ τ n := collar_seq_tau_mono hτ (by omega) hm1_le
          nlinarith
        rw [← heq] at htm_hi; linarith
    intro m n hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact hdisj_lt hlt
    · exact absurd rfl hmn
    · exact (hdisj_lt hgt).symm
  have hinj : ∀ n : ℕ, Set.InjOn (f^[n]) (ball (0 : ℂ) 1) := by
    intro n; rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hρn_pos := (collar_seq_collarRadius_bounds hτ n).1
      have hρn_lt := (collar_seq_collarRadius_bounds hτ n).2.1
      have hR : 1 < 1 + collarRadius τ n := by linarith
      have hinj_cb := Complex.injOn_closedBall_of_norm_sub_affine_lt_half (r := 1)
        (R := 1 + collarRadius τ n) (c := (τ n : ℂ)) one_pos hR (hf_hol.iterate n).differentiableOn
        fun z hz ↦ by
          have h1 := (hf_iter n hn z (ball_subset_closedBall hz)).1
          have hhalf : collarRadius τ n ^ 2 / 2 ^ 19 < (1 + collarRadius τ n - 1) / 2 := by
            nlinarith
          exact h1.trans hhalf
      exact hinj_cb.mono ball_subset_closedBall
  exact ⟨f, hf_hol, ⟨hfc, hdisj⟩, hinj, hf_bound⟩

/-! ### 3. Circle Stage Local Construction (`g_k`) via `LocalLemma` -/

private lemma exists_circle_stage_gk_err_bound {γ r τk1 ρk1 : ℝ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 4) (hr_gt1 : 1 < r) (hτk1_gt1 : 1 < τk1)
    (hρk1_pos : 0 < ρk1) (hρk1_inv : 1 / ρk1 ≤ Real.log τk1)
    (hγ_log : 2 * Real.log (Real.log τk1) ≤ 1 / γ)
    (hγ_up : 1 / γ ≤ 5 * Real.log (Real.log τk1))
    (hL_ge : 4800 + 960 * Real.log (324000 * 2 ^ 21 * localConstD + 1) ≤ Real.log τk1) :
    36 * localErrE1 (1 / 6) γ (τk1 / r) / γ *
        (localErrE2 (1 / 6) γ) ^ ((1 : ℝ) / 40) < ρk1 ^ 2 / 2 ^ 21 := by
  set L : ℝ := Real.log τk1; have hD_pos := lt_trans zero_lt_one one_lt_localConstD
  have hL_pos := Real.log_pos hτk1_gt1; have hτk1_pos : 0 < τk1 := by linarith
  have hL_ge4800 : 4800 ≤ L := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 324000 * 2 ^ 21 * localConstD + 1)]
  have hγ_pow : (1 / γ) ^ ((5 : ℝ) / 2) ≤ 125 * L ^ 3 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le ((one_le_div hγ_pos).mpr (by linarith : γ ≤ 1))
      (by norm_num : (5 : ℝ) / 2 ≤ (3 : ℕ)); rw [Real.rpow_natCast] at h1
    have hlogL := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith : L - 1 ≤ L)
    exact h1.trans ((pow_le_pow_left₀ (by positivity)
      (hγ_up.trans (by linarith only [hlogL] : 5 * Real.log L ≤ 5 * L)) 3).trans_eq (by ring))
  have hL3_le : L ^ 3 ≤ 6 * τk1 := by
    have hsum := (Finset.single_le_sum (f := fun i : ℕ ↦ L ^ i / (Nat.factorial i : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (show 3 < 4 by decide))).trans
      (Real.sum_le_exp_of_nonneg hL_pos.le 4)
    rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial], Real.exp_log hτk1_pos] at hsum
    linarith
  have hE1_le : 36 * localErrE1 (1 / 6) γ (τk1 / r) / γ ≤ 81000 * localConstD * τk1 ^ 2 := by
    rw [localErrE1_apply]
    have hden : γ ^ ((3 : ℝ) / 2) * γ = γ ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_add_one hγ_pos.ne']; norm_num
    have hsqrt6 : (1 / 3 : ℝ) ≤ Real.sqrt (1 / 6) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hfrac : 36 * localConstD * τk1 / (r * Real.sqrt (1 / 6)) ≤ 108 * localConstD * τk1 :=
      (div_le_iff₀ (by positivity)).mpr (by
        have hr_s : (1 / 3 : ℝ) ≤ r * Real.sqrt (1 / 6) := by nlinarith only [hr_gt1, hsqrt6]
        nlinarith only [hr_s, show 0 ≤ localConstD * τk1 by positivity])
    have hrew : 36 * (localConstD * (τk1 / r) / (γ ^ ((3 : ℝ) / 2) * Real.sqrt (1 / 6))) / γ =
        36 * localConstD * τk1 / (r * Real.sqrt (1 / 6)) * (1 / γ) ^ ((5 : ℝ) / 2) := by
      rw [one_div γ, Real.inv_rpow hγ_pos.le, ← hden]
      have hs : Real.sqrt (1 / 6) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hγ_pos.ne', hr_gt1.ne', (Real.rpow_pos_of_pos hγ_pos _).ne', hs]
    rw [hrew]; exact (mul_le_mul hfrac hγ_pow (by positivity) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL3_le (by positivity))
        (by positivity)).trans_eq (by ring))
  have hE2_le : (localErrE2 (1 / 6) γ) ^ ((1 : ℝ) / 40) ≤ Real.exp (-(L ^ 2 / 960)) := by
    rw [localErrE2_apply, ← Real.exp_mul]; apply Real.exp_le_exp.mpr
    have h1 : Real.exp (2 * Real.log L) = L ^ 2 := by
      rw [show (2 : ℝ) * Real.log L = ((2 : ℕ) : ℝ) * Real.log L by norm_num, Real.exp_nat_mul,
        Real.exp_log hL_pos]
    have hexp_inv : L ^ 2 / 2 ≤ Real.exp (1 / γ - 1 / 12) := by
      rw [show (1 / γ - 1 / 12 : ℝ) = -(1 / 12 : ℝ) + 1 / γ by ring, Real.exp_add, ← h1,
        div_eq_mul_inv, mul_comm (Real.exp (2 * Real.log L)) _]
      exact mul_le_mul (by linarith only [Real.add_one_le_exp (-(1 / 12 : ℝ))])
        (Real.exp_le_exp.mpr hγ_log) (Real.exp_pos _).le (Real.exp_pos _).le
    nlinarith only [hexp_inv]
  have hprod : 324000 * 2 ^ 21 * localConstD * τk1 ^ 4 ≤ Real.exp (L ^ 2 / 960) := by
    have h4 : (324000 * 2 ^ 21 * localConstD + 1) * τk1 ^ 4 =
        Real.exp (Real.log (324000 * 2 ^ 21 * localConstD + 1) + 4 * L) := by
      rw [Real.exp_add, Real.exp_log (by linarith), show (4 : ℝ) * L = ((4 : ℕ) : ℝ) * L by
        norm_num, Real.exp_nat_mul, Real.exp_log hτk1_pos]
    have hmul : 324000 * 2 ^ 21 * localConstD * τk1 ^ 4 ≤
        (324000 * 2 ^ 21 * localConstD + 1) * τk1 ^ 4 := by
      gcongr; linarith
    refine hmul.trans (h4 ▸ Real.exp_le_exp.mpr ?_)
    have hC_le : 960 * Real.log (324000 * 2 ^ 21 * localConstD + 1) ≤ L :=
      (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4800)).trans hL_ge
    have hLL : 4800 * L ≤ L ^ 2 := by nlinarith only [hL_ge4800]
    calc Real.log (324000 * 2 ^ 21 * localConstD + 1) + 4 * L
        ≤ L / 960 + 4 * L := by linarith only [(le_div_iff₀' (by norm_num)).mpr hC_le]
      _ ≤ 5 * L := by linarith only [hL_ge4800]
      _ ≤ L ^ 2 / 960 := by linarith only [hLL]
  have h_le : 36 * localErrE1 (1 / 6) γ (τk1 / r) / γ *
      (localErrE2 (1 / 6) γ) ^ ((1 : ℝ) / 40) ≤ 1 / (4 * 2 ^ 21 * τk1 ^ 2) := by
    refine (mul_le_mul hE1_le hE2_le (by rw [localErrE2_apply]; positivity)
      (by positivity)).trans ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith [show 81000 * localConstD * τk1 ^ 2 * (4 * 2 ^ 21 * τk1 ^ 2) =
      324000 * 2 ^ 21 * localConstD * τk1 ^ 4 by ring]
  have h1_lt : (1 / ρk1) ^ 2 < 4 * τk1 ^ 2 := by
    have hL_lt : L < τk1 := (Real.log_le_sub_one_of_pos hτk1_pos).trans_lt (by linarith)
    have hsq := pow_lt_pow_left₀ (hρk1_inv.trans_lt hL_lt) (by positivity) (by decide : 2 ≠ 0)
    nlinarith [sq_pos_of_pos hτk1_pos]
  have hinv_eq : (1 / ρk1) ^ 2 = 1 / ρk1 ^ 2 := by ring
  have hlt2 : 1 / (4 * 2 ^ 21 * τk1 ^ 2) < ρk1 ^ 2 / 2 ^ 21 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [hinv_eq, div_lt_iff₀ (sq_pos_of_pos hρk1_pos)] at h1_lt
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) 21]
  exact h_le.trans_lt hlt2

private lemma circle_stage_map_and_net {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ)
    {k : ℕ} (_hk : 1 ≤ k) (hρk_lt_big : collarRadius τ k < 1 / (10 ^ 14 : ℝ))
    {F_prev : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F_prev (Metric.ball (0 : ℂ) (1 + collarRadius τ k)))
    (hF_approx : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 + collarRadius τ k),
      ‖F_prev z - (z + (τ k : ℂ))‖ < collarRadius τ k ^ 2 / 2 ^ 20) :
    let r_k := midRadius τ k; let γ_k := scaleGap τ k
    let c₀ := (F_prev 0 - (τ k : ℂ)) / (r_k : ℂ)
    let φ_k : ℂ → ℂ := fun z ↦ (F_prev ((r_k : ℂ) * z) - (τ k : ℂ)) / (r_k : ℂ)
    let φt : ℂ → ℂ := fun z ↦ φ_k z - c₀
    let Wt : Set ℂ := φt '' Metric.ball (0 : ℂ) 1
    let ε₀ : ℝ := collarRadius τ k ^ 2 / (2 ^ 20 * r_k)
    let ε : ℝ := 3 * ε₀
    let e := (unitCircleNet τ k).equivFin
    let a_loc : Fin (unitCircleNet τ k).card → ℂ :=
      fun n ↦ (F_prev (e.symm n).1 - (τ k : ℂ)) / (r_k : ℂ) - c₀
    DifferentiableOn ℂ φ_k (Metric.ball (0 : ℂ) ((1 + collarRadius τ k) / r_k)) ∧
    DifferentiableOn ℂ φt (Metric.ball (0 : ℂ) 1) ∧
    Set.BijOn φt (Metric.ball (0 : ℂ) 1) Wt ∧ IsOpen Wt ∧ IsSimplyConnected Wt ∧ φt 0 = 0 ∧
    ‖c₀‖ < ε₀ ∧ (∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖φ_k z - z‖ < ε₀) ∧
    ε ∈ Set.Ioo (0 : ℝ) (Real.exp (-2)) ∧ ε < 1 / 2 ∧
    frontier Wt ⊆ Complex.openAnnulusAt 0 (1 / (1 + ε)) (1 + ε) ∧
    3 * ε * Real.log (1 / ε) < (1 / 6) * γ_k ∧
    12 / ((1 / 6 : ℝ) * γ_k) * ε * Real.log (1 / ε) < 1 / 32 ∧
    (∀ n, a_loc n ∈ Complex.openAnnulusAt 0 (1 + γ_k - ε) (1 + γ_k + ε)) ∧
    Pairwise fun m n ↦
      Disjoint (Metric.ball (a_loc m) (γ_k / 5)) (Metric.ball (a_loc n) (γ_k / 5)) := by
  intro r_k γ_k c₀ φ_k φt Wt ε₀ ε e a_loc
  have hcb := collar_seq_collarRadius_bounds hτ k
  have hmb := collar_seq_midRadius_bounds hτ k
  have hρk_pos : 0 < collarRadius τ k := hcb.1
  have hrk_gt1 : 1 < r_k :=
    hmb.1.trans' (by linarith [(collar_seq_collarRadius_bounds hτ (k + 1)).1])
  have hrk_lt2 : r_k < 2 := hmb.2.2.1
  have hrk_pos : 0 < r_k := by linarith
  have hrkC : (r_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrk_pos.ne'
  have hγ_pos : 0 < γ_k := by linarith [hmb.2.2.2.1]
  have hρk_lt_400 : collarRadius τ k < 1 / 400 := hρk_lt_big.trans (by norm_num)
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε₀_lt : ε₀ ≤ collarRadius τ k ^ 2 / 2 ^ 20 := by
    dsimp [ε₀]; exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by nlinarith [hrk_gt1])
  have hε_lt_exp : ε < Real.exp (-2) := by
    have hexp : (1 / 9 : ℝ) < Real.exp (-2) := by
      rw [Real.exp_neg, one_div]; refine inv_strictAnti₀ (Real.exp_pos 2) ?_
      have h1 := lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    dsimp [ε]; nlinarith [hε₀_lt, hρk_lt_400]
  have hε_lt_half : ε < 1 / 2 := by dsimp [ε]; nlinarith only [hε₀_lt, hρk_lt_400, hρk_pos]
  have hε_le_sqrt : ε * Real.log (1 / ε) ≤ 2 ^ 9 * (collarRadius τ k) ^ (3 / 2 : ℝ) := by
    have hε_up : ε ≤ 3 * collarRadius τ k ^ 2 / 2 ^ 20 := by dsimp [ε]; linarith [hε₀_lt]
    have hε_inv_le : 1 / ε ≤ 2 ^ 20 / collarRadius τ k ^ 2 := by
      dsimp [ε, ε₀]
      rw [mul_div_assoc', one_div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [sq_pos_of_pos hρk_pos, hrk_lt2]
    have hlog_bd : Real.log (1 / ε) ≤ 2 ^ 11 / Real.sqrt (collarRadius τ k) := by
      have h1 := Real.log_le_log (one_div_pos.mpr hε_pos) hε_inv_le
      have h2 : Real.log (2 ^ 20 / collarRadius τ k ^ 2) =
          2 * Real.log (2 ^ 10 / collarRadius τ k) := by
        rw [show (2 ^ 20 / collarRadius τ k ^ 2 : ℝ) = (2 ^ 10 / collarRadius τ k) ^ 2 by ring,
          Real.log_pow]; push_cast; ring
      have hsqrt_le : Real.log (2 ^ 10 / collarRadius τ k) ≤
          2 ^ 6 / Real.sqrt (collarRadius τ k) := by
        have h_lin := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (2 ^ 10 / collarRadius τ k) by
          positivity)
        have h_log : Real.log (2 ^ 10 / collarRadius τ k) =
            2 * Real.log (Real.sqrt (2 ^ 10 / collarRadius τ k)) := by
          conv_lhs => rw [← Real.sq_sqrt (show 0 ≤ 2 ^ 10 / collarRadius τ k by positivity)]
          rw [Real.log_pow]; push_cast; ring
        have h_rw : Real.sqrt (2 ^ 10 / collarRadius τ k) =
            2 ^ 5 / Real.sqrt (collarRadius τ k) := by
          rw [Real.sqrt_div (by positivity), show (2 ^ 10 : ℝ) = (2 ^ 5) ^ 2 by norm_num,
            Real.sqrt_sq (by positivity)]
        rw [h_rw] at h_lin h_log
        have h2p : 2 * ((2 : ℝ) ^ 5 / Real.sqrt (collarRadius τ k) - 1) ≤
            (2 : ℝ) ^ 6 / Real.sqrt (collarRadius τ k) := by
          have hpos_s : 0 ≤ (1 : ℝ) := zero_le_one
          have heq : 2 * ((2 : ℝ) ^ 5 / Real.sqrt (collarRadius τ k)) =
              (2 : ℝ) ^ 6 / Real.sqrt (collarRadius τ k) := by ring
          linarith only [heq, hpos_s]
        linarith only [h_lin, h_log, h2p]
      have hpos_s : 0 < Real.sqrt (collarRadius τ k) := Real.sqrt_pos.mpr hρk_pos
      have hpow_le : (2 ^ 7 : ℝ) / Real.sqrt (collarRadius τ k) ≤
          2 ^ 11 / Real.sqrt (collarRadius τ k) :=
        div_le_div_of_nonneg_right (by norm_num) hpos_s.le
      have hdouble : 2 * ((2 : ℝ) ^ 6 / Real.sqrt (collarRadius τ k)) =
          (2 : ℝ) ^ 7 / Real.sqrt (collarRadius τ k) := by ring
      linarith only [h1, h2, hsqrt_le, hpow_le, hdouble]
    have hpow_eq : collarRadius τ k ^ 2 / Real.sqrt (collarRadius τ k) =
        collarRadius τ k ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (collarRadius τ k) 2, Real.sqrt_eq_rpow, ← Real.rpow_sub hρk_pos]
      congr 1; norm_num
    have hmul := mul_le_mul hε_up hlog_bd (Real.log_nonneg ((one_le_div hε_pos).mpr
      (by linarith [hε_lt_exp, Real.exp_le_one_iff.mpr (by norm_num : (-2 : ℝ) ≤ 0)])))
      (by positivity)
    refine hmul.trans ?_
    rw [show 3 * collarRadius τ k ^ 2 / 2 ^ 20 * (2 ^ 11 / Real.sqrt (collarRadius τ k)) =
      (3 * 2 ^ 11 / 2 ^ 20) * (collarRadius τ k ^ 2 / Real.sqrt (collarRadius τ k)) by ring,
      hpow_eq]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hρk_pos.le _)
  have hterm2_bd : 12 / ((1 / 6 : ℝ) * γ_k) * ε * Real.log (1 / ε) < 1 / 32 := by
    have hγ_inv : 1 / γ_k ≤ 5 / collarRadius τ k := by
      rw [div_le_div_iff₀ hγ_pos hρk_pos]; linarith [hmb.2.2.2.1]
    have h_rew : 12 / ((1 / 6 : ℝ) * γ_k) * ε * Real.log (1 / ε) =
        72 * (1 / γ_k) * (ε * Real.log (1 / ε)) := by ring
    rw [h_rew]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hγ_inv (by norm_num : (0 : ℝ) ≤ 72))
      hε_le_sqrt (mul_nonneg hε_pos.le (Real.log_nonneg ((one_le_div hε_pos).mpr
      (by linarith [hε_lt_exp, Real.exp_le_one_iff.mpr (by norm_num : (-2 : ℝ) ≤ 0)]))))
      (by positivity)
    have hpow_simp : (1 / collarRadius τ k) * collarRadius τ k ^ (3 / 2 : ℝ) =
        Real.sqrt (collarRadius τ k) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hρk_pos, Real.sqrt_eq_rpow]
      congr 1; norm_num
    have hsqrt_lt : Real.sqrt (collarRadius τ k) < 1 / (10 ^ 7 : ℝ) := by
      rw [Real.sqrt_lt' (by positivity)]; linarith [hρk_lt_big]
    have hfin : 72 * (5 / collarRadius τ k) * (2 ^ 9 * collarRadius τ k ^ (3 / 2 : ℝ)) =
        360 * 2 ^ 9 * Real.sqrt (collarRadius τ k) := by
      rw [← hpow_simp]; ring
    have hnum : 360 * 2 ^ 9 * Real.sqrt (collarRadius τ k) < 1 / 32 := by nlinarith [hsqrt_lt]
    rw [← hfin] at hnum; exact h1.trans_lt hnum
  have hε_small : 3 * ε * Real.log (1 / ε) < (1 / 6 : ℝ) * γ_k := by
    have hmul := mul_lt_mul_of_pos_left hterm2_bd (show 0 < (1 / 24 : ℝ) * γ_k by positivity)
    have hrew : (1 / 24 : ℝ) * γ_k * (12 / ((1 / 6 : ℝ) * γ_k) * ε * Real.log (1 / ε)) =
        3 * ε * Real.log (1 / ε) := by field_simp [hγ_pos.ne']; ring
    linarith [hrew]
  have hφ_ext_diff :
      DifferentiableOn ℂ φ_k (Metric.ball (0 : ℂ) ((1 + collarRadius τ k) / r_k)) := by
    refine (((hF_diff.comp ((differentiableOn_const _).mul differentiableOn_id)
      fun z hz ↦ ?_).sub (differentiableOn_const _)).div_const _)
    dsimp; rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
    exact (lt_div_iff₀' hrk_pos).mp (mem_ball_zero_iff.mp hz)
  have hcb_sub_dom : Metric.closedBall (0 : ℂ) 1 ⊆
      Metric.ball (0 : ℂ) ((1 + collarRadius τ k) / r_k) := fun z hz ↦
    mem_ball_zero_iff.mpr ((lt_div_iff₀ hrk_pos).mpr (by
      nlinarith [mem_closedBall_zero_iff.mp hz, hmb.2.1, hrk_pos]))
  have hφt_diff : DifferentiableOn ℂ φt (Metric.ball (0 : ℂ) 1) :=
    (hφ_ext_diff.sub (differentiableOn_const c₀)).mono (ball_subset_closedBall.trans hcb_sub_dom)
  have hF_inj : InjOn F_prev (Metric.closedBall (0 : ℂ) r_k) := by
    refine Complex.injOn_closedBall_of_norm_sub_affine_lt_half hrk_pos hmb.2.1 hF_diff
      fun z hz ↦ (hF_approx z (ball_subset_closedBall hz)).trans ?_
    have hgap_r : collarRadius τ k / 8 ≤ (1 + collarRadius τ k - r_k) / 2 := by
      rw [show r_k = 1 + (collarRadius τ (k + 1) + collarRadius τ k) / 2 from
        midRadius_apply τ k]
      linarith [hcb.2.2.1]
    have hsq : collarRadius τ k ^ 2 / 2 ^ 20 < collarRadius τ k / 8 := by
      nlinarith only [hρk_pos, hρk_lt_400]
    exact hsq.trans_le hgap_r
  have hφt_inj : InjOn φt (Metric.ball (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have h1 : (r_k : ℂ) * z₁ ∈ Metric.closedBall (0 : ℂ) r_k := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
      nlinarith [mem_ball_zero_iff.mp hz₁, hrk_pos]
    have h2 : (r_k : ℂ) * z₂ ∈ Metric.closedBall (0 : ℂ) r_k := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
      nlinarith [mem_ball_zero_iff.mp hz₂, hrk_pos]
    have hFeq : F_prev ((r_k : ℂ) * z₁) = F_prev ((r_k : ℂ) * z₂) := by
      have h : (F_prev ((r_k : ℂ) * z₁) - (τ k : ℂ)) / (r_k : ℂ) - c₀ =
          (F_prev ((r_k : ℂ) * z₂) - (τ k : ℂ)) / (r_k : ℂ) - c₀ := heq
      have h' : (F_prev ((r_k : ℂ) * z₁) - (τ k : ℂ)) / (r_k : ℂ) =
          (F_prev ((r_k : ℂ) * z₂) - (τ k : ℂ)) / (r_k : ℂ) := sub_left_inj.mp h
      have h'' := congrArg (fun x ↦ x * (r_k : ℂ) + (τ k : ℂ)) h'
      simpa [div_mul_cancel₀ _ hrkC] using h''
    exact mul_left_cancel₀ hrkC (hF_inj h1 h2 hFeq)
  have hWt_open := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hφt_diff hφt_inj
  have hWt_sc := TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_ball
    isSimplyConnected_unitBall_stage hφt_diff hφt_inj
  have hc₀_lt : ‖c₀‖ < ε₀ := by
    have h0 := hF_approx 0 (mem_closedBall_self (by linarith [hρk_pos]))
    rw [zero_add] at h0
    dsimp [c₀]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le, div_lt_iff₀ hrk_pos]
    refine h0.trans_eq ?_
    dsimp [ε₀]; field_simp [hrk_pos.ne']
  have hφ_close_cb : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖φ_k z - z‖ < ε₀ := fun z hz ↦ by
    have hrz : (r_k : ℂ) * z ∈ Metric.closedBall (0 : ℂ) (1 + collarRadius τ k) := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
      nlinarith [mem_closedBall_zero_iff.mp hz, hmb.2.1, hrk_pos]
    have hfz := hF_approx ((r_k : ℂ) * z) hrz
    rw [show φ_k z - z = (F_prev ((r_k : ℂ) * z) - ((r_k : ℂ) * z + (τ k : ℂ))) / (r_k : ℂ) by
        dsimp [φ_k]; field_simp [hrkC]; ring,
      norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le, div_lt_iff₀ hrk_pos]
    refine hfz.trans_eq ?_
    dsimp [ε₀]; field_simp [hrk_pos.ne']
  have hfr_Wt : frontier Wt ⊆ Complex.openAnnulusAt 0 (1 / (1 + ε)) (1 + ε) := fun w hw ↦ by
    have hcl := closure_minimal (Set.image_mono (f := φt) ball_subset_closedBall)
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
        ((hφ_ext_diff.sub (differentiableOn_const c₀)).continuousOn.mono hcb_sub_dom)).isClosed
    obtain ⟨z, hz_cb, rfl⟩ := hcl hw.1
    have hzn : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hz_cb) (not_lt.mp fun hzb ↦
      (hWt_open.interior_eq ▸ hw.2) (Set.mem_image_of_mem φt (mem_ball_zero_iff.mpr hzb)))
    have hdiff_lt : ‖φt z - z‖ < 2 * ε₀ := (show φt z - z = (φ_k z - z) - c₀ by
      dsimp [φt]; ring) ▸ (norm_sub_le _ _).trans_lt (by linarith [hφ_close_cb z hz_cb, hc₀_lt])
    have hlo : 1 - 2 * ε₀ < ‖φt z‖ := by
      have h := norm_sub_norm_le z (φt z); rw [norm_sub_rev z (φt z), hzn] at h; linarith
    have hhi : ‖φt z‖ < 1 + 2 * ε₀ := by
      have h := norm_add_le (φt z - z) z; rw [sub_add_cancel, hzn] at h; linarith
    rw [Complex.mem_openAnnulusAt, sub_zero]
    have hmul : 1 < (1 + ε) * (1 - 2 * ε₀) := by dsimp [ε]; nlinarith only [hε_lt_half, hε₀_pos]
    exact ⟨((div_lt_iff₀' (by linarith)).mpr hmul).trans hlo, by dsimp [ε] at hhi ⊢; linarith⟩
  have hnet_props := unitCircleNet_props hτ k
  have ha_mem : ∀ n, a_loc n ∈ Complex.openAnnulusAt 0 (1 + γ_k - ε) (1 + γ_k + ε) := fun n ↦ by
    let a : ℂ := (e.symm n).1
    have ha_norm : ‖a‖ = 1 + collarRadius τ k := hnet_props.2.2.1 a (e.symm n).2
    have ha_cb : a ∈ Metric.closedBall (0 : ℂ) (1 + collarRadius τ k) := by
      rw [mem_closedBall_zero_iff, ha_norm]
    have hfa := hF_approx a ha_cb
    have hdiv : ‖(F_prev a - (a + (τ k : ℂ))) / (r_k : ℂ)‖ < ε₀ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le, div_lt_iff₀ hrk_pos]
      refine hfa.trans_eq ?_; dsimp [ε₀]; field_simp [hrk_pos.ne']
    have hdiff_lt : ‖a_loc n - a / (r_k : ℂ)‖ < 2 * ε₀ := (show a_loc n - a / (r_k : ℂ) =
        (F_prev a - (a + (τ k : ℂ))) / (r_k : ℂ) - c₀ by
        dsimp [a_loc, a]; field_simp [hrkC]; ring) ▸
      (norm_sub_le _ _).trans_lt (by linarith [hc₀_lt])
    have ha_div : ‖a / (r_k : ℂ)‖ = 1 + γ_k := by
      rw [norm_div, ha_norm, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
      dsimp [γ_k, r_k]; rw [scaleGap_apply, midRadius_apply]
      set ρ₀ := collarRadius τ k; set ρ₁ := collarRadius τ (k + 1)
      have hd2 : 2 + ρ₁ + ρ₀ ≠ 0 := by
        linarith [(collar_seq_collarRadius_bounds hτ (k + 1)).1, hρk_pos]
      rw [show 1 + (ρ₁ + ρ₀) / 2 = (2 + ρ₁ + ρ₀) / 2 by ring]; field_simp [hd2]; ring
    have hlo : 1 + γ_k - 2 * ε₀ < ‖a_loc n‖ := by
      have h := norm_sub_norm_le (a / (r_k : ℂ)) (a_loc n)
      rw [norm_sub_rev (a / (r_k : ℂ)) (a_loc n), ha_div] at h
      linarith only [h, hdiff_lt]
    have hhi : ‖a_loc n‖ < 1 + γ_k + 2 * ε₀ := by
      have h := norm_add_le (a_loc n - a / (r_k : ℂ)) (a / (r_k : ℂ))
      rw [sub_add_cancel, ha_div] at h; linarith only [h, hdiff_lt]
    rw [Complex.mem_openAnnulusAt, sub_zero]; dsimp [ε]; exact ⟨by linarith, by linarith⟩
  have ha_disj : Pairwise fun m n ↦
      Disjoint (Metric.ball (a_loc m) (γ_k / 5)) (Metric.ball (a_loc n) (γ_k / 5)) := by
    intro m n hmn; apply Metric.ball_disjoint_ball
    let a₁ : ℂ := (e.symm m).1; let a₂ : ℂ := (e.symm n).1
    have hne : a₁ ≠ a₂ := fun heq ↦ hmn (e.symm.injective (Subtype.ext heq))
    have ha₁_mem := (e.symm m).2; have ha₂_mem := (e.symm n).2
    have hj_of : ∀ a ∈ unitCircleNet τ k, ∃ j < unitCircleNetCard τ k, a =
        ((1 + collarRadius τ k : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (j : ℝ) / (unitCircleNetCard τ k : ℝ) : ℝ) : ℂ) *
            Complex.I) := fun a ha ↦ by
      rw [unitCircleNet_def, Finset.mem_image] at ha
      obtain ⟨j, hj, rfl⟩ := ha; exact ⟨j, Finset.mem_range.mp hj, rfl⟩
    obtain ⟨j₁, hj₁, ha₁_eq⟩ := hj_of a₁ ha₁_mem
    obtain ⟨j₂, hj₂, ha₂_eq⟩ := hj_of a₂ ha₂_mem
    have hj_ne : j₁ ≠ j₂ := fun heq ↦ hne (by rw [ha₁_eq, ha₂_eq, heq])
    have hsep_base := hnet_props.2.2.2.1 j₁ hj₁ j₂ hj₂ hj_ne
    rw [← ha₁_eq, ← ha₂_eq] at hsep_base
    have hfa1 := hF_approx a₁ (by rw [mem_closedBall_zero_iff, hnet_props.2.2.1 a₁ ha₁_mem])
    have hfa2 := hF_approx a₂ (by rw [mem_closedBall_zero_iff, hnet_props.2.2.1 a₂ ha₂_mem])
    have htri : ‖a₁ - a₂‖ - 2 * (collarRadius τ k ^ 2 / 2 ^ 20) ≤ ‖F_prev a₁ - F_prev a₂‖ := by
      have h1 := norm_add_le ((a₁ + (τ k : ℂ) - F_prev a₁) + (F_prev a₁ - F_prev a₂))
        (F_prev a₂ - (a₂ + (τ k : ℂ)))
      have h2 := norm_add_le (a₁ + (τ k : ℂ) - F_prev a₁) (F_prev a₁ - F_prev a₂)
      rw [show (a₁ + (τ k : ℂ) - F_prev a₁) + (F_prev a₁ - F_prev a₂) +
          (F_prev a₂ - (a₂ + (τ k : ℂ))) = a₁ - a₂ by ring] at h1
      rw [norm_sub_rev (a₁ + (τ k : ℂ))] at h2; linarith only [h1, h2, hfa1, hfa2]
    have h2ε₀_le : 2 * (collarRadius τ k ^ 2 / 2 ^ 20) ≤ (3 / 5 : ℝ) * r_k * γ_k := by
      have h1 : collarRadius τ k ^ 2 ≤ collarRadius τ k * (1 / 400) := by
        nlinarith only [hρk_pos, hρk_lt_400]
      nlinarith only [h1, hmb.2.2.2.1, hrk_gt1, hρk_pos]
    have hdiv : (2 / 5 : ℝ) * γ_k ≤ ‖F_prev a₁ - F_prev a₂‖ / r_k := by
      rw [le_div_iff₀ hrk_pos]; nlinarith only [hsep_base, htri, h2ε₀_le, hrk_pos]
    rw [dist_eq_norm, show a_loc m - a_loc n = (F_prev a₁ - F_prev a₂) / (r_k : ℂ) by
      dsimp [a_loc, a₁, a₂]; ring, norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
    linarith only [hdiv, hγ_pos]
  exact ⟨hφ_ext_diff, hφt_diff, hφt_inj.bijOn_image, hWt_open, hWt_sc,
    by simp [φt, φ_k, c₀], hc₀_lt, hφ_close_cb, ⟨hε_pos, hε_lt_exp⟩, hε_lt_half, hfr_Wt,
    hε_small, hterm2_bd, ha_mem, ha_disj⟩

/-- Stage-`k` local entire map `g_k` on the unit disc via `exists_entire_local_construction`,
approximating the shifted inverse of `F_prev` within `collarRadius τ (k + 1) ^ 2 / 2 ^ 21`,
sending `unitCircleNet τ k` discs near `-(τ 1 : ℂ)`, and controlling `deriv g_k` and
`maxModulus g_k (τ k / 3)` for any `IsCollarScaleSeq τ` with large `τ 1`. -/
lemma exists_circle_stage_gk :
    ∃ T > Real.exp (Real.exp 8), ∀ (τ : ℕ → ℝ), IsCollarScaleSeq τ → T < τ 1 →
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
              (τ k / 3 + 1) ^ (localConstD / scaleGap τ k * Real.exp (1 / scaleGap τ k)) := by
  classical
  let L₀ : ℝ := max (max (10 ^ 14 : ℝ) (2 * Real.log (3 * localConstD + 1)))
    (max (4800 + 960 * Real.log (324000 * 2 ^ 21 * localConstD + 1))
      ((10 ^ 14 : ℝ) / localConstS))
  let T : ℝ := Real.exp (Real.exp L₀)
  have hT_gt : Real.exp (Real.exp 8) < T := by
    apply Real.exp_lt_exp.mpr; apply Real.exp_lt_exp.mpr
    exact (by norm_num : (8 : ℝ) < (10 ^ 14 : ℝ)).trans_le
      ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨T, hT_gt, fun τ hτ hT1 k hk hρ_next F_prev hF_diff hF_approx ↦ ?_⟩
  have hD_pos := lt_trans zero_lt_one one_lt_localConstD
  have hτk_pos := (Real.exp_pos _).trans (collar_seq_tau_gt hτ hk)
  have hτ1_gt1 : 1 < τ 1 :=
    (Real.exp_zero.symm.trans_lt (Real.exp_lt_exp.mpr (Real.exp_pos 8))).trans hτ.tau_one_gt
  have hτk_gt1 : 1 < τ k :=
    (Real.exp_zero.symm.trans_lt (Real.exp_lt_exp.mpr (Real.exp_pos 8))).trans
      (collar_seq_tau_gt hτ hk)
  have hτk1_gt1 : 1 < τ (k + 1) :=
    (Real.exp_zero.symm.trans_lt (Real.exp_lt_exp.mpr (Real.exp_pos 8))).trans
      (collar_seq_tau_gt hτ (by omega))
  have hτk_le_k1 : τ k ≤ τ (k + 1) := hτ.tau_mono k hk
  have hτ1_le_k : τ 1 ≤ τ k := collar_seq_tau_mono hτ le_rfl hk
  have hcb := collar_seq_collarRadius_bounds hτ k
  have hmb := collar_seq_midRadius_bounds hτ k
  let r_k := midRadius τ k; let γ_k := scaleGap τ k
  have hρk_pos : 0 < collarRadius τ k := hcb.1
  have hrk_gt1 : 1 < r_k :=
    hmb.1.trans' (by linarith [(collar_seq_collarRadius_bounds hτ (k + 1)).1])
  have hrk_lt2 : r_k < 2 := hmb.2.2.1
  have hrk_pos : 0 < r_k := by linarith
  have hrkC : (r_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrk_pos.ne'
  have hγ_pos : 0 < γ_k := by linarith [hmb.2.2.2.1]
  have hll1_gt : L₀ < Real.log (Real.log (τ 1)) := by
    have h1 := (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hT1)).mpr hT1
    exact (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) h1)).mpr h1
  have hll_k1_gt : L₀ < Real.log (Real.log (τ (k + 1))) := hll1_gt.trans_le
    (Real.log_le_log (Real.log_pos hτ1_gt1)
      (Real.log_le_log ((Real.exp_pos _).trans hτ.tau_one_gt) (hτ1_le_k.trans hτk_le_k1)))
  have hL_ge : L₀ < Real.log (τ (k + 1)) := by
    have h4 := Real.exp_lt_exp.mpr hll_k1_gt
    rw [Real.exp_log (Real.log_pos hτk1_gt1)] at h4
    exact lt_of_le_of_lt (by linarith only [Real.add_one_le_exp L₀]) h4
  have hρk_lt_big : collarRadius τ k < 1 / (10 ^ 14 : ℝ) := by
    rw [collarRadius_apply]
    exact one_div_lt_one_div_of_lt (by norm_num)
      (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hll_k1_gt)
  have hρk_lt_400 : collarRadius τ k < 1 / 400 := hρk_lt_big.trans (by norm_num)
  have hρk_lt_S : collarRadius τ k < localConstS / (10 ^ 14 : ℝ) := by
    rw [collarRadius_apply]
    have hS := localConstS_mem_Ioo.1
    rw [show localConstS / (10 ^ 14 : ℝ) = 1 / ((10 ^ 14 : ℝ) / localConstS) by
      field_simp [hS.ne']]
    exact one_div_lt_one_div_of_lt (div_pos (by norm_num) hS)
      (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hll_k1_gt)
  have hγ_le : γ_k ≤ 1 / 4 := by linarith [hmb.2.2.2.2, hρk_lt_400]
  let c₀ : ℂ := (F_prev 0 - (τ k : ℂ)) / (r_k : ℂ)
  let φ_k : ℂ → ℂ := fun z ↦ (F_prev ((r_k : ℂ) * z) - (τ k : ℂ)) / (r_k : ℂ)
  let φt : ℂ → ℂ := fun z ↦ φ_k z - c₀
  let Wt : Set ℂ := φt '' Metric.ball (0 : ℂ) 1
  let ε₀ : ℝ := collarRadius τ k ^ 2 / (2 ^ 20 * r_k)
  let ε : ℝ := 3 * ε₀
  let e := (unitCircleNet τ k).equivFin
  let a_loc : Fin (unitCircleNet τ k).card → ℂ :=
    fun n ↦ (F_prev (e.symm n).1 - (τ k : ℂ)) / (r_k : ℂ) - c₀
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε_pos : 0 < ε := by dsimp [ε]; linarith only [hε₀_pos]
  have hε₀_lt : ε₀ ≤ collarRadius τ k ^ 2 / 2 ^ 20 := by
    dsimp [ε₀]; exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by nlinarith only [hrk_gt1])
  obtain ⟨hφ_ext_diff, hφt_diff, hφt_bij, hWt_open, hWt_sc, hφt0, hc₀_lt, hφ_close_cb, hε_Ioo,
      _, hfr_Wt, hε_small, hterm2_bd, ha_mem, ha_disj⟩ :=
    circle_stage_map_and_net hτ hk hρk_lt_big hF_diff hF_approx
  change ‖c₀‖ < ε₀ at hc₀_lt
  change ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖φ_k z - z‖ < ε₀ at hφ_close_cb
  have hε_small' : 3 * ε * Real.log (1 / ε) < (1 / 6 : ℝ) * γ_k := hε_small
  have hterm2_bd' : 12 / ((1 / 6 : ℝ) * γ_k) * ε * Real.log (1 / ε) < 1 / 32 := hterm2_bd
  have hA_gt2 : 2 < τ 1 / r_k := (lt_div_iff₀ hrk_pos).mpr (by
    have h1 := hτ.tau_one_gt
    have h9 : 9 < Real.exp 8 := by linarith only [Real.add_one_lt_exp (by norm_num : (8 : ℝ) ≠ 0)]
    have h10 := Real.add_one_lt_exp (by linarith only [h9] : (Real.exp 8 : ℝ) ≠ 0)
    linarith only [h10, h9, h1, hrk_lt2])
  obtain ⟨gt, hgt_diff, hL1, hL2a, hL2b, hL3⟩ := exists_entire_local_construction
    (κ := (1 / 6 : ℝ)) (η := γ_k) (A := τ 1 / r_k) (τ := τ (k + 1) / r_k)
    ⟨by norm_num, by norm_num⟩ ⟨hγ_pos.le, hγ_le⟩ hA_gt2
    (div_le_div_of_nonneg_right (hτ1_le_k.trans hτk_le_k1) hrk_pos.le)
    hWt_open hWt_sc hφt_diff hφt_bij hφt0 hε_Ioo hfr_Wt hε_small ha_mem ha_disj
  have hinv_ρ : 1 / collarRadius τ k = Real.log (Real.log (τ (k + 1))) := by
    rw [collarRadius_apply, one_div_one_div]
  have hγ_log : 2 * Real.log (Real.log (τ (k + 1))) ≤ 1 / γ_k := by
    rw [← hinv_ρ, mul_one_div, div_le_div_iff₀ hρk_pos hγ_pos]; linarith only [hmb.2.2.2.2]
  have hγ_up : 1 / γ_k ≤ 5 * Real.log (Real.log (τ (k + 1))) := by
    rw [← hinv_ρ, mul_one_div, div_le_div_iff₀ hγ_pos hρk_pos]; linarith only [hmb.2.2.2.1]
  have hρk1_pos := (collar_seq_collarRadius_bounds hτ (k + 1)).1
  have herr_bd := exists_circle_stage_gk_err_bound hγ_pos hγ_le hrk_gt1 hτk1_gt1 hρk1_pos hρ_next
    hγ_log hγ_up (((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge.le)
  have hE1_nn : 0 ≤ localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) := by
    rw [localErrE1_apply]; positivity
  have hE2_pos : 0 < localErrE2 (1 / 6) γ_k := by rw [localErrE2_apply]; positivity
  have hE2_le_pow : localErrE2 (1 / 6) γ_k ≤ (localErrE2 (1 / 6) γ_k) ^ ((1 : ℝ) / 40) :=
    (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hE2_pos (by
      rw [localErrE2_apply]; exact Real.exp_le_one_iff.mpr
        (by nlinarith only [Real.exp_pos (1 / γ_k - 1 / 12)])) (by norm_num))
  have hE12_le : localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) * localErrE2 (1 / 6) γ_k ≤ 1 / 16 := by
    have hcoeff : 1 ≤ 36 / γ_k := by
      have h1 : γ_k ≤ 36 := by linarith only [hγ_le]
      exact (le_div_iff₀ hγ_pos).mpr (by linarith only [h1])
    have h1 := mul_le_mul hcoeff (mul_le_mul_of_nonneg_left hE2_le_pow hE1_nn)
      (by positivity) (by positivity)
    have hρk1_lt := (collar_seq_collarRadius_bounds hτ (k + 1)).2.1
    have hlt : collarRadius τ (k + 1) ^ 2 / 2 ^ 21 < 1 / 16 := by nlinarith only [hρk1_pos, hρk1_lt]
    linarith only [h1, herr_bd, hlt, show 36 / γ_k * (localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) *
      (localErrE2 (1 / 6) γ_k) ^ ((1 : ℝ) / 40)) =
      36 * localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) / γ_k *
      (localErrE2 (1 / 6) γ_k) ^ ((1 : ℝ) / 40) by ring]
  have h1_sub_γ : (1 + collarRadius τ (k + 1)) / r_k = 1 - γ_k := by
    dsimp [γ_k, r_k]; rw [scaleGap_apply, midRadius_apply]
    set ρ₀ := collarRadius τ k; set ρ₁ := collarRadius τ (k + 1)
    have hd2 : 2 + ρ₁ + ρ₀ ≠ 0 := by linarith only [hρk1_pos, hρk_pos]
    rw [show 1 + (ρ₁ + ρ₀) / 2 = (2 + ρ₁ + ρ₀) / 2 by ring]; field_simp [hd2]; ring
  have h2ε₀ : 2 * ε₀ ≤ (1 / 3 : ℝ) * γ_k := by
    have h1 : Real.exp 1 ≤ 1 / ε := (le_div_iff₀ hε_pos).mpr
      ((mul_lt_mul_of_pos_left hε_Ioo.2 (Real.exp_pos 1)).le.trans (by
        rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by norm_num)))
    have hlog1 := Real.log_le_log (Real.exp_pos 1) h1; rw [Real.log_exp] at hlog1
    linarith only [le_mul_of_one_le_right (show 0 ≤ 3 * ε by positivity) hlog1, hε_small',
      show ε = 3 * ε₀ from rfl, hε₀_pos]
  refine ⟨fun w ↦ gt (w - c₀), hgt_diff.comp (differentiable_id.sub_const c₀), ?_, ?_, ?_, ?_⟩
  · intro a ha w hw
    let n := e ⟨a, ha⟩
    have hw' : w - c₀ ∈ Metric.ball (a_loc n) ((1 / 10 : ℝ) * (1 / 2 : ℝ) * localConstS * γ_k) := by
      rw [mem_ball, dist_eq_norm, show w - c₀ - a_loc n = w - (F_prev a - (τ k : ℂ)) / (r_k : ℂ) by
        dsimp [a_loc, n]; rw [Equiv.symm_apply_apply]; ring]
      have hw_lt := (mem_ball_iff_norm.mp hw)
      have hS := localConstS_mem_Ioo.1
      have hrad : collarRadius τ k ^ 2 / (2 ^ 19 * r_k) ≤
          (1 / 10 : ℝ) * (1 / 2 : ℝ) * localConstS * γ_k := by
        have h1 : collarRadius τ k ^ 2 / (2 ^ 19 * r_k) ≤ collarRadius τ k ^ 2 / 2 ^ 19 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith only [hrk_gt1])
        have h3 : collarRadius τ k ^ 2 / 2 ^ 19 ≤ localConstS * collarRadius τ k / 100 := by
          have h2 := mul_le_mul_of_nonneg_right hρk_lt_S.le hρk_pos.le
          have hpos_sc : 0 ≤ localConstS * collarRadius τ k := mul_nonneg hS.le hρk_pos.le
          have h2' := div_le_div_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 2 ^ 19)
          linarith only [hpos_sc, h2']
        have h4 : localConstS * collarRadius τ k / 100 ≤
            (1 / 10 : ℝ) * (1 / 2 : ℝ) * localConstS * γ_k := by
          nlinarith only [hmb.2.2.2.1, hS]
        linarith only [h1, h3, h4]
      exact hw_lt.trans_le hrad
    have hL1' := mem_ball_iff_norm.mp (hL1 (1 / 2) ⟨by norm_num, by norm_num⟩ n hw')
    have hpow_le1 : (1 / 2 : ℝ) ^ (1 / localConstD * Real.exp (1 / γ_k) - 1) ≤ 1 := by
      refine Real.rpow_le_one (by norm_num) (by norm_num) ?_
      have h2D : 2 * Real.log (3 * localConstD + 1) < 1 / γ_k :=
        (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hll_k1_gt).trans_le
          ((by linarith only [collar_seq_log_log_gt hτ (by omega : 1 ≤ k + 1)] :
            Real.log (Real.log (τ (k + 1))) ≤ 2 * Real.log (Real.log (τ (k + 1)))).trans hγ_log)
      have hexp := Real.exp_lt_exp.mpr h2D
      rw [show 2 * Real.log (3 * localConstD + 1) = ((2 : ℕ) : ℝ) * Real.log (3 * localConstD + 1)
        by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith only [hD_pos])] at hexp
      rw [one_div_mul_eq_div, sub_nonneg, le_div_iff₀ hD_pos]
      nlinarith only [hexp, hD_pos]
    have hrk_E_lt : r_k * (localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) * localErrE2 (1 / 6) γ_k *
        (1 / 2 : ℝ) ^ (1 / localConstD * Real.exp (1 / γ_k) - 1)) < 1 / 8 := by
      have hprod1 : localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) * localErrE2 (1 / 6) γ_k *
          (1 / 2 : ℝ) ^ (1 / localConstD * Real.exp (1 / γ_k) - 1) ≤ 1 / 16 :=
        (mul_le_of_le_one_right (by positivity) hpow_le1).trans hE12_le
      nlinarith only [hprod1, hrk_lt2, hrk_pos]
    rw [mem_ball, dist_eq_norm, show (r_k : ℂ) * gt (w - c₀) - (-(τ 1 : ℂ)) = (r_k : ℂ) *
        (gt (w - c₀) - -((τ 1 / r_k : ℝ) : ℂ)) by rw [Complex.ofReal_div, mul_sub, mul_neg,
        mul_div_cancel₀ _ hrkC], norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
    exact (mul_lt_mul_of_pos_left hL1' hrk_pos).trans hrk_E_lt
  · intro z hz
    have hz_cb1 : z ∈ Metric.closedBall (0 : ℂ) (1 + collarRadius τ k) :=
      closedBall_subset_closedBall (by linarith only [hcb.2.2.1, hρk_pos]) hz
    have hfa := hF_approx z hz_cb1
    have hinv_φt := hφt_bij.injOn.leftInvOn_invFunOn (show z / (r_k : ℂ) ∈ Metric.ball (0 : ℂ) 1 by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le,
        div_lt_one hrk_pos]
      exact (mem_closedBall_zero_iff.mp hz).trans_lt hmb.1)
    let w : ℂ := (F_prev z - (τ k : ℂ)) / (r_k : ℂ) - c₀
    have hinv_eq : Function.invFunOn
        (fun z ↦ (F_prev ((midRadius τ k : ℂ) * z) - (τ k : ℂ)) / (midRadius τ k : ℂ) -
          (F_prev 0 - (τ k : ℂ)) / (midRadius τ k : ℂ))
        (Metric.ball (0 : ℂ) 1) w = z / (r_k : ℂ) := by
      have hrkMC : (midRadius τ k : ℂ) ≠ 0 := hrkC
      simpa only [w, φt, φ_k, c₀, r_k, mul_div_cancel₀ _ hrkMC] using hinv_φt
    have hdiv : ‖(F_prev z - (z + (τ k : ℂ))) / (r_k : ℂ)‖ < ε₀ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le, div_lt_iff₀ hrk_pos]
      refine hfa.trans_eq ?_; dsimp [ε₀]; field_simp [hrk_pos.ne']
    have hz_div : ‖z / (r_k : ℂ)‖ ≤ 1 - γ_k := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le, ← h1_sub_γ]
      exact div_le_div_of_nonneg_right (mem_closedBall_zero_iff.mp hz) hrk_pos.le
    have hw_norm : ‖w‖ ≤ 1 - (1 / 6 : ℝ) * γ_k := by
      calc ‖w‖ = ‖(F_prev z - (z + (τ k : ℂ))) / (r_k : ℂ) + z / (r_k : ℂ) - c₀‖ := by
            congr 1; dsimp [w]; ring
        _ ≤ ‖(F_prev z - (z + (τ k : ℂ))) / (r_k : ℂ)‖ + ‖z / (r_k : ℂ)‖ + ‖c₀‖ := by
            grw [norm_sub_le, norm_add_le]
        _ ≤ 1 - (1 / 6 : ℝ) * γ_k := by linarith only [hdiv, hz_div, hc₀_lt, h2ε₀, hγ_pos]
    have hL2a' := hL2a w hw_norm
    change ‖gt w - (Function.invFunOn
        (fun z ↦ (F_prev ((midRadius τ k : ℂ) * z) - (τ k : ℂ)) / (midRadius τ k : ℂ) -
          (F_prev 0 - (τ k : ℂ)) / (midRadius τ k : ℂ))
        (Metric.ball (0 : ℂ) 1) w + ((τ (k + 1) / r_k : ℝ) : ℂ))‖ ≤ _ at hL2a'
    rw [hinv_eq] at hL2a'
    have hr_bd : r_k * (localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) / (1 / 6 : ℝ) *
        (localErrE2 (1 / 6) γ_k) ^ ((1 : ℝ) / 40)) < collarRadius τ (k + 1) ^ 2 / 2 ^ 21 := by
      have h6r : 6 * r_k ≤ 36 / γ_k :=
        (le_div_iff₀ hγ_pos).mpr (by nlinarith only [hrk_lt2, hrk_pos, hγ_pos, hγ_le])
      have hmul := mul_le_mul_of_nonneg_right h6r (mul_nonneg hE1_nn
        (Real.rpow_nonneg hE2_pos.le ((1 : ℝ) / 40)))
      have heq1 : r_k * (localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) / (1 / 6 : ℝ) *
          (localErrE2 (1 / 6) γ_k) ^ ((1 : ℝ) / 40)) =
          6 * r_k * (localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) *
          (localErrE2 (1 / 6) γ_k) ^ ((1 : ℝ) / 40)) := by ring
      have heq2 : 36 / γ_k * (localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) *
          (localErrE2 (1 / 6) γ_k) ^ ((1 : ℝ) / 40)) =
          36 * localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) / γ_k *
          (localErrE2 (1 / 6) γ_k) ^ ((1 : ℝ) / 40) := by ring
      linarith only [hmul, heq1, heq2, herr_bd]
    change ‖(r_k : ℂ) * gt ((F_prev z - (τ k : ℂ)) / (r_k : ℂ) - c₀) - (z + (τ (k + 1) : ℂ))‖ < _
    rw [show (r_k : ℂ) * gt w - (z + (τ (k + 1) : ℂ)) = (r_k : ℂ) *
        (gt w - (z / (r_k : ℂ) + ((τ (k + 1) / r_k : ℝ) : ℂ))) by
      rw [Complex.ofReal_div, mul_sub, mul_add, mul_div_cancel₀ _ hrkC, mul_div_cancel₀ _ hrkC],
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
    exact (mul_le_mul_of_nonneg_left hL2a' hrk_pos.le).trans_lt hr_bd
  · intro w hw
    let w' : ℂ := (w - (τ k : ℂ)) / (r_k : ℂ) - c₀
    have hw'_norm : ‖w'‖ ≤ 1 - (1 / 6 : ℝ) * γ_k := by
      have hw_r : ‖(w - (τ k : ℂ)) / (r_k : ℂ)‖ <
          (1 + collarRadius τ (k + 1) + collarRadius τ k / 12) / r_k := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
        exact div_lt_div_of_pos_right (mem_ball_iff_norm.mp hw) hrk_pos
      have hrad_le : (1 + collarRadius τ (k + 1) + collarRadius τ k / 12) / r_k ≤
          1 - (1 / 3 : ℝ) * γ_k := by
        rw [div_le_iff₀ hrk_pos]
        have h_eq : (1 - (1 / 3 : ℝ) * γ_k) * r_k =
            1 + collarRadius τ (k + 1) + (collarRadius τ k - collarRadius τ (k + 1)) / 3 := by
          dsimp [γ_k, r_k]; rw [scaleGap_apply, midRadius_apply]
          have hd : 1 + (collarRadius τ (k + 1) + collarRadius τ k) / 2 ≠ 0 := by
            linarith only [hρk_pos, hρk1_pos]
          field_simp [hd]; ring
        linarith only [h_eq, hcb.2.2.1, hρk_pos]
      have hc₀_lt' : ‖c₀‖ < (1 / 6 : ℝ) * γ_k := hc₀_lt.trans_le (by linarith only [h2ε₀, hε₀_pos])
      calc ‖w'‖ = ‖(w - (τ k : ℂ)) / (r_k : ℂ) - c₀‖ := rfl
        _ ≤ ‖(w - (τ k : ℂ)) / (r_k : ℂ)‖ + ‖c₀‖ := norm_sub_le _ _
        _ ≤ 1 - (1 / 6 : ℝ) * γ_k := by linarith only [hw_r, hrad_le, hc₀_lt']
    have hL2b' := hL2b w' hw'_norm
    have hderiv_g : deriv (fun y ↦ gt (y - c₀)) ((w - (τ k : ℂ)) / (r_k : ℂ)) = deriv gt w' := by
      simpa [w', Function.comp_def] using ((hgt_diff w').hasDerivAt.comp
        ((w - (τ k : ℂ)) / (r_k : ℂ)) ((hasDerivAt_id _).sub_const c₀)).deriv
    have hderiv_φt : deriv φt 0 = deriv φ_k 0 := ((hφ_ext_diff.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))).hasDerivAt.sub_const c₀).deriv
    rw [hderiv_φt, ← hderiv_g] at hL2b'
    have hrot_close_1 : ‖(deriv φ_k 0)⁻¹ * (‖deriv φ_k 0‖ : ℂ) - 1‖ ≤ 4 * ε₀ := by
      have hcauchy_φ : ‖deriv φ_k 0 - 1‖ ≤ (4 / 3 : ℝ) * ε₀ := by
        have hc := Complex.norm_deriv_sub_one_le_of_norm_sub_affine_le (r := 0) (R := 3 / 4)
          (c := 0) le_rfl (by norm_num) (hφ_ext_diff.mono (Metric.ball_subset_ball (by
            rw [le_div_iff₀ hrk_pos]; linarith only [hmb.2.1, hrk_pos])))
          (fun ζ hζ ↦ by rw [add_zero]; exact (hφ_close_cb ζ
            (ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hζ))).le)
          (mem_closedBall_self le_rfl)
        change ‖deriv φ_k 0 - 1‖ ≤ ε₀ / (3 / 4 - 0) at hc
        linarith only [hc, show ε₀ / (3 / 4 - 0) = (4 / 3 : ℝ) * ε₀ by ring]
      have hdφ0_ne : deriv φ_k 0 ≠ 0 := fun h0 ↦ by
        rw [h0, zero_sub, norm_neg, norm_one] at hcauchy_φ
        nlinarith only [hcauchy_φ, hε₀_lt, hρk_lt_400, hρk_pos]
      have hdφ0_ge : (3 / 4 : ℝ) ≤ ‖deriv φ_k 0‖ := by
        have h := norm_sub_norm_le 1 (deriv φ_k 0)
        rw [norm_one, norm_sub_rev (1 : ℂ) (deriv φ_k 0)] at h
        nlinarith only [h, hcauchy_φ, hε₀_lt, hρk_lt_400, hρk_pos]
      rw [show (deriv φ_k 0)⁻¹ * (‖deriv φ_k 0‖ : ℂ) - 1 = (deriv φ_k 0)⁻¹ *
          (((‖deriv φ_k 0‖ : ℂ) - 1) + (1 - deriv φ_k 0)) by field_simp [hdφ0_ne]; ring,
        norm_mul, norm_inv]
      have ha : ‖(‖deriv φ_k 0‖ : ℂ) - 1‖ ≤ ‖deriv φ_k 0 - 1‖ := by
        simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          norm_one] using abs_norm_sub_norm_le (deriv φ_k 0) 1
      have h1 : ‖(‖deriv φ_k 0‖ : ℂ) - 1 + (1 - deriv φ_k 0)‖ ≤ 2 * ((4 / 3 : ℝ) * ε₀) :=
        (norm_add_le _ _).trans (by rw [norm_sub_rev (1 : ℂ)]; linarith only [ha, hcauchy_φ])
      have hinv_le : ‖deriv φ_k 0‖⁻¹ ≤ (4 / 3 : ℝ) :=
        (inv_anti₀ (by norm_num) hdφ0_ge).trans_eq (by norm_num)
      exact (mul_le_mul hinv_le h1 (norm_nonneg _) (by norm_num)).trans
        (by linarith only [hε₀_pos])
    have h4ε₀_lt : 4 * ε₀ < 1 / 64 := by nlinarith only [hε₀_lt, hρk_lt_400, hρk_pos]
    have herr_lt : localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) / ((1 / 6 : ℝ) ^ 2 * γ_k) *
        (localErrE2 (1 / 6) γ_k) ^ ((1 : ℝ) / 40) < 1 / 64 := by
      have hρk1_lt := (collar_seq_collarRadius_bounds hτ (k + 1)).2.1
      have hlt : collarRadius τ (k + 1) ^ 2 / 2 ^ 21 < 1 / 64 := by
        nlinarith only [hρk1_pos, hρk1_lt]
      linarith only [herr_bd, hlt,
        show localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) / ((1 / 6 : ℝ) ^ 2 * γ_k) *
          (localErrE2 (1 / 6) γ_k) ^ ((1 : ℝ) / 40) = 36 * localErrE1 (1 / 6) γ_k
          (τ (k + 1) / r_k) / γ_k * (localErrE2 (1 / 6) γ_k) ^ ((1 : ℝ) / 40) by ring]
    have htri := norm_add_le (deriv (fun y ↦ gt (y - c₀)) ((w - (τ k : ℂ)) / (r_k : ℂ)) -
      (deriv φ_k 0)⁻¹ * (‖deriv φ_k 0‖ : ℂ)) ((deriv φ_k 0)⁻¹ * (‖deriv φ_k 0‖ : ℂ) - 1)
    rw [sub_add_sub_cancel] at htri
    change ‖deriv (fun y ↦ gt (y - c₀)) ((w - (τ k : ℂ)) / (r_k : ℂ)) -
        (deriv φ_k 0)⁻¹ * (‖deriv φ_k 0‖ : ℂ)‖ ≤
      localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) / ((1 / 6 : ℝ) ^ 2 * γ_k) *
        (localErrE2 (1 / 6) γ_k) ^ ((1 : ℝ) / 40) +
        12 / ((1 / 6 : ℝ) * γ_k) * ε * Real.log (1 / ε) at hL2b'
    change ‖deriv (fun y ↦ gt (y - c₀)) ((w - (τ k : ℂ)) / (r_k : ℂ)) - 1‖ ≤ 1 / 16
    linarith only [htri, hL2b', herr_lt, hterm2_bd', hrot_close_1, h4ε₀_lt]
  · have hc₀_lt1 : ‖c₀‖ < 1 := by nlinarith only [hc₀_lt, hε₀_lt, hρk_lt_400, hρk_pos]
    have hmax_shift : Complex.maxModulus (fun w ↦ gt (w - c₀)) (τ k / 3) ≤
        Complex.maxModulus gt (τ k / 3 + 1) := by
      refine (Complex.maxModulus_le_iff ((hgt_diff.comp (differentiable_id.sub_const
        c₀)).continuous) (by positivity)).2 fun w hw ↦ ?_
      have hw_norm : ‖w‖ = τ k / 3 := mem_sphere_zero_iff_norm.mp hw
      exact Complex.norm_le_maxModulus_of_mem_closedBall hgt_diff (mem_closedBall_zero_iff.mpr
        ((norm_sub_le w c₀).trans (by linarith only [hw_norm, hc₀_lt1])))
    have hτk_ge9 : 9 ≤ τ k / 3 + 1 := by
      have he4 : (49 : ℝ) < Real.exp 4 := by
        have h1 := Real.exp_one_gt_d9
        have he2 : (7 : ℝ) < Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith only [h1]
        rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith only [he2]
      have h24 : (49 : ℝ) < τ k := he4.trans ((Real.exp_lt_exp.mpr (by
        have h9 : 9 < Real.exp 8 := by
          linarith only [Real.add_one_lt_exp (by norm_num : (8 : ℝ) ≠ 0)]
        linarith only [h9])).trans (collar_seq_tau_gt hτ hk))
      linarith only [h24]
    have hL3' := hL3 (τ k / 3 + 1) (by linarith only [hτk_ge9])
    have hpow_nn : 0 ≤ (τ k / 3 + 1) ^ (localConstD / γ_k * Real.exp (1 / γ_k)) := by positivity
    have hmul_le := mul_le_of_le_one_left hpow_nn (hE12_le.trans (by norm_num))
    change Complex.maxModulus (fun w ↦ gt (w - c₀)) (τ k / 3) ≤ _
    linarith only [hmax_shift, hL3', hmul_le]

end Papers.arxiv_2511_23343
