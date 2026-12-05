module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Taimur Rahman, "Bohr
   inequality and Bohr-Rogosinski inequality for $K$-Quasiconformal harmonic mappings",
   arXiv:2508.00012, https://arxiv.org/abs/2508.00012. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00012.ConcaveBohr
public import Papers.arxiv_2508_00012.Janowski

import PaperLib.Geometry.Euclidean.DirectionalCone
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counterexamples and Strict Slack Proofs for Source Discrepancies (`arXiv:2508.00012`)

Formalizes compiling counterexamples on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
establishing each of the five errata recorded in `README.md#formalization-notes` for
Ahamed–Rahman (`arXiv:2508.00012`, `Aha-Rah-P3-21-07-2025.tex`):

1. **Erratum 1 (`\label{lem-2.1}`, L375–380)**: `erratum_lemma_2_1_ge_two` shows that the
   subordination Bohr-tail inequality fails at `r = 1 / 3` for every `N ≥ 2`.
2. **Erratum 2 (`\label{thm-2.1}` & `\label{thm-2.2}`, L388–503)**:
   `erratum_concaveExtremal_not_differentiableOn_ball` proves `k_p` is not holomorphic on `𝔻`,
   `erratum_thm_2_1_2_2_holomorphic_tail_contraction` and
   `erratum_thm_2_1_2_2_holomorphic_strict_slack_extremal` establish strict holomorphic slack at
   `p = 1 / 5` under pure standard Lean axioms, and `erratum_thm_2_1_2_2_holomorphic_strict_slack`
   proves strict slack past `concaveBohrRadius K (1 / 5)` and
   `concaveBohrRogosinskiRadius K (1 / 5)` for arbitrary `φ ∈ IsConcaveUnivalent (1 / 5)` and
   holomorphic `K`-quasiconformal harmonic mappings `f = h + conj g` on `𝔻`.
3. **Erratum 3 (`\label{thm-2.2}`, L463)**: `erratum_thm_2_2_missing_abs_phi_zero` constructs an
   explicit holomorphic conformal counterexample at `z = 0` violating the inequality when `|φ(0)|`
   is omitted from the right-hand side (`2 / 9 < 1`).
4. **Erratum 4 (Remark L612 & `\label{cor-3.1}` L622)**: `erratum_rem612_cor31_diverges` proves
   divergence at `A = 1, B = -1 / 2` for every `r > 0`, and `erratum_cor31_wrong_root_at_half`
   proves that at `A = 1, B = 1 / 2, K = 3` the literal `P_{A, B, k}` produces a false root
   strictly below `1 / 3` (`7 / 72 > 0`) while the true Bohr inequality holds strictly on `[0, 1/3]`
   (`13 / 24 < 3 / 4`).
5. **Erratum 5 (Remark L665 & `\label{cor-3.3}` L673)**: `erratum_rem665_koebe_not_convex` proves
   that the Koebe function is not convex (`re = -1 < 0` at `z = -1 / 2`) while
   `z ↦ z / (1 - z)` is the true convex extremal, and `erratum_cor33_literal_rhs_not_sharp` proves
   that the literal right-hand side `d(φ(0), ∂φ(𝔻)) = 1` exhibits strict slack at `K = 3`,
   `r = 1 / 3 > (K + 1) / (5 K + 1) = 1 / 4` (`3 / 4 < 1`).
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2508_00012

/-! ### Erratum 1: Failure of `\label{lem-2.1}` for all `N ≥ 2` -/

section Erratum1

/-- **Erratum 1 (`\label{lem-2.1}`, L375–380)**: for every `N ≥ 2`, there exist holomorphic
functions `h, g` on `Metric.ball 0 1` with `IsSubordinate h g` such that
`bohrTailSum g N (1 / 3) < bohrTailSum h N (1 / 3)`. -/
theorem erratum_lemma_2_1_ge_two {N : ℕ} (hN : 2 ≤ N) :
    ∃ h g : ℂ → ℂ,
      DifferentiableOn ℂ h (Metric.ball 0 1) ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
        IsSubordinate h g ∧ bohrTailSum g N (1 / 3) < bohrTailSum h N (1 / 3) :=
  exists_isSubordinate_bohrTailSum_gt_of_two_le hN

end Erratum1

/-! ### Erratum 2: Non-holomorphicity of `k_p` and strict holomorphic slack at `p = 1 / 5` -/

section Erratum2

/-- **Erratum 2a (`\label{thm-2.1}` & `\label{thm-2.2}` sharpness)**: for every `p ∈ (0, 1)`,
`concaveExtremal p` has a simple pole at `(p : ℂ) ∈ Metric.ball 0 1` and is therefore not
holomorphic on `Metric.ball 0 1`. -/
theorem erratum_concaveExtremal_not_differentiableOn_ball {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ DifferentiableOn ℂ (concaveExtremal p) (Metric.ball 0 1) := by
  intro hdiff
  have hp0 : 0 < p := hp.1
  have hp_mem : (p : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hp0.le]
    exact hp.2
  have hcont : ContinuousAt (concaveExtremal p) (p : ℂ) :=
    (hdiff.differentiableAt (isOpen_ball.mem_nhds hp_mem)).continuousAt
  have hval_p : concaveExtremal p (p : ℂ) = 0 := by
    simp [concaveExtremal_apply, div_self (Complex.ofReal_ne_zero.mpr hp0.ne')]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  let ε : ℝ := min (δ / 2) (min (p / 2) (p ^ 2 / 2))
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (lt_min (half_pos hp0) (by positivity))
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hε_le_p2 : ε ≤ p / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_psq : ε ≤ p ^ 2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let z : ℂ := ((p - ε : ℝ) : ℂ)
  have hz_dist : dist z (p : ℂ) < δ := by
    rw [Complex.dist_eq, show z - (p : ℂ) = (-(ε : ℝ) : ℂ) by dsimp [z]; push_cast; ring,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
    exact hε_lt_δ
  have hlt1 : ‖concaveExtremal p z‖ < 1 := by
    have h1 := hδ hz_dist
    rwa [Complex.dist_eq, hval_p, sub_zero] at h1
  have hpm_ge : p / 2 ≤ p - ε := by linarith
  have hpm_pos : 0 < p - ε := lt_of_lt_of_le (half_pos hp0) hpm_ge
  have hden1_pos : 0 < 1 - (p - ε) / p := sub_pos.mpr ((div_lt_one hp0).mpr (by linarith))
  have hden2_pos : 0 < 1 - p * (p - ε) :=
    sub_pos.mpr (by nlinarith [hp0, hp.2, hpm_pos])
  have hden2_le : 1 - p * (p - ε) ≤ 1 := by nlinarith [hp0, hpm_pos]
  have hval_ge : (1 : ℝ) ≤ ‖concaveExtremal p z‖ := by
    have hcast : concaveExtremal p z =
        (((p - ε) / ((1 - (p - ε) / p) * (1 - p * (p - ε))) : ℝ) : ℂ) := by
      simp only [concaveExtremal_apply, z]; push_cast; rfl
    have hnn : 0 ≤ (p - ε) / ((1 - (p - ε) / p) * (1 - p * (p - ε))) :=
      div_nonneg hpm_pos.le (mul_pos hden1_pos hden2_pos).le
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hnn,
      le_div_iff₀ (mul_pos hden1_pos hden2_pos), one_mul]
    have hden1_eq : 1 - (p - ε) / p = ε / p := by field_simp [hp0.ne']; ring
    have hprod_le : (1 - (p - ε) / p) * (1 - p * (p - ε)) ≤ ε / p := by
      rw [hden1_eq]; exact mul_le_of_le_one_right (div_pos hε_pos hp0).le hden2_le
    exact hprod_le.trans (((div_le_iff₀ hp0).mpr (by linarith)).trans hpm_ge)
  linarith

private lemma exists_holomorphic_log_on_ball_err {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) (hne : ∀ z ∈ Metric.ball (0 : ℂ) r, g z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 r) ∧ L 0 = Complex.log (g 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt L (deriv g z / g z) z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, Complex.exp (L z) = g z := by
  obtain ⟨H, hH⟩ := ((hg.deriv isOpen_ball).div hg hne).isExactOn_ball
  let L : ℂ → ℂ := fun z ↦ H z - H 0 + Complex.log (g 0)
  have hL : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt L (deriv g z / g z) z :=
    fun z hz ↦ ((hH z hz).sub_const (H 0)).add_const (Complex.log (g 0))
  have hL0 : L 0 = Complex.log (g 0) := by simp [L]
  let k : ℂ → ℂ := fun z ↦ g z * Complex.exp (-L z)
  have hk : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt k 0 z := fun z hz ↦
    (((hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).mul
      (hL z hz).neg.cexp).congr_deriv (by have := hne z hz; field_simp [this]; ring)
  have hk0 : k 0 = 1 := by
    have hg0 := hne 0 (mem_ball_self hr)
    simp only [k, hL0, Complex.exp_neg, Complex.exp_log hg0, mul_inv_cancel₀ hg0]
  refine ⟨L, fun z hz ↦ (hL z hz).differentiableAt.differentiableWithinAt, hL0, hL, fun z hz ↦ ?_⟩
  have hkz : g z * Complex.exp (-L z) = 1 := (isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) r).isPreconnected
    (fun w hw ↦ (hk w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hk w hw).deriv) hz (mem_ball_self hr)).trans hk0
  rw [← one_mul (Complex.exp (L z)), ← hkz, mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

private lemma schwarzMap_ne_fifth_of_subordinate_isConcaveUnivalent
    {φ h ω : ℂ → ℂ} (hφ : IsConcaveUnivalent (1 / 5) φ)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hω : IsSchwarzMap ω)
    (heq : Set.EqOn h (φ ∘ ω) (Metric.ball 0 1)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ω z ≠ ((1 / 5 : ℝ) : ℂ) := by
  intro z₀ hz₀ hωz₀
  let ψ : ℂ → ℂ := fun z ↦ ω z - ((1 / 5 : ℝ) : ℂ)
  have hψ_ana : AnalyticOnNhd ℂ ψ (Metric.ball 0 1) :=
    (hω.differentiableOn.analyticOnNhd isOpen_ball).sub
      (differentiableOn_const _ |>.analyticOnNhd isOpen_ball)
  rcases (hψ_ana z₀ hz₀).eventually_eq_or_eventually_ne analyticAt_const with hzero | hne
  · have hψ0 : ψ 0 = 0 := hψ_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hz₀ hzero (mem_ball_self one_pos)
    simp only [ψ, hω.map_zero, zero_sub, neg_eq_zero, Complex.ofReal_eq_zero] at hψ0
    norm_num at hψ0
  · obtain ⟨u, hu_ana, hu_ne, hev_pole⟩ := (meromorphicOrderAt_eq_int_iff hφ.meromorphicAt).mp
      hφ.meromorphicOrderAt_eq
    have hev_pole' : ∀ᶠ w in 𝓝[≠] ((1 / 5 : ℝ) : ℂ),
        φ w = (w - ((1 / 5 : ℝ) : ℂ))⁻¹ * u w :=
      hev_pole.mono fun w hw ↦ by simpa [zpow_neg_one, smul_eq_mul] using hw
    have hω_cont : ContinuousAt ω z₀ :=
      (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz₀)).continuousAt
    have hω_lim : Tendsto ω (𝓝[≠] z₀) (𝓝 ((1 / 5 : ℝ) : ℂ)) := by
      simpa only [hωz₀] using hω_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hω_ne_nhds : ∀ᶠ z in 𝓝[≠] z₀, ω z ≠ ((1 / 5 : ℝ) : ℂ) :=
      hne.mono fun z hz ↦ sub_ne_zero.mp hz
    have hω_tend : Tendsto ω (𝓝[≠] z₀) (𝓝[≠] ((1 / 5 : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hω_lim, hω_ne_nhds⟩
    let M : ℝ := ‖h z₀‖ + 1
    have hM_pos : 0 < M := by positivity
    let c : ℝ := ‖u ((1 / 5 : ℝ) : ℂ)‖ / 2
    have hc_pos : 0 < c := half_pos (norm_pos_iff.mpr hu_ne)
    have hh_cont : ContinuousAt h z₀ :=
      (hh.differentiableAt (isOpen_ball.mem_nhds hz₀)).continuousAt
    have hu_cont : ContinuousAt (fun z ↦ u (ω z)) z₀ := by
      change ContinuousAt (u ∘ ω) z₀
      exact (hωz₀ ▸ hu_ana.continuousAt).comp hω_cont
    have h1 : ∀ᶠ z in 𝓝[≠] z₀, z ∈ Metric.ball (0 : ℂ) 1 :=
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz₀)
    have h2 : ∀ᶠ z in 𝓝[≠] z₀, ‖h z‖ < M :=
      (hh_cont.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by dsimp [M]; linarith))
    have h3 : ∀ᶠ z in 𝓝[≠] z₀, φ (ω z) = (ω z - ((1 / 5 : ℝ) : ℂ))⁻¹ * u (ω z) :=
      hω_tend.eventually hev_pole'
    have h4 : ∀ᶠ z in 𝓝[≠] z₀, c < ‖u (ω z)‖ := by
      have hc_lt : c < ‖u (ω z₀)‖ := by
        rw [hωz₀]; dsimp [c]; linarith [norm_pos_iff.mpr hu_ne]
      exact (hu_cont.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hc_lt)
    have h5 : ∀ᶠ z in 𝓝[≠] z₀, ‖ω z - ((1 / 5 : ℝ) : ℂ)‖ < c / M := by
      have ht : Tendsto (fun z ↦ ‖ω z - ((1 / 5 : ℝ) : ℂ)‖) (𝓝 z₀) (𝓝 0) := by
        have h0 : ‖ω z₀ - ((1 / 5 : ℝ) : ℂ)‖ = 0 := by rw [hωz₀, sub_self, norm_zero]
        rw [← h0]
        exact (hω_cont.sub continuousAt_const).norm.tendsto
      exact (ht.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (div_pos hc_pos hM_pos))
    obtain ⟨z, hz_ball, hz_lt, hφ_eq, hu_ge, hdiff_lt, hω_ne⟩ :=
      (h1.and (h2.and (h3.and (h4.and (h5.and hω_ne_nhds))))).exists
    have hdiff_pos : 0 < ‖ω z - ((1 / 5 : ℝ) : ℂ)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hω_ne)
    have hhz_eq : ‖h z‖ = ‖ω z - ((1 / 5 : ℝ) : ℂ)‖⁻¹ * ‖u (ω z)‖ := by
      rw [heq hz_ball, Function.comp_apply, hφ_eq, norm_mul, norm_inv]
    have hinv_gt : M / c < ‖ω z - ((1 / 5 : ℝ) : ℂ)‖⁻¹ := by
      rwa [lt_inv_comm₀ (div_pos hM_pos hc_pos) hdiff_pos, inv_div]
    have h_gt : M < ‖ω z - ((1 / 5 : ℝ) : ℂ)‖⁻¹ * ‖u (ω z)‖ := by
      calc M = (M / c) * c := by field_simp [hc_pos.ne']
        _ < ‖ω z - ((1 / 5 : ℝ) : ℂ)‖⁻¹ * c := mul_lt_mul_of_pos_right hinv_gt hc_pos
        _ ≤ ‖ω z - ((1 / 5 : ℝ) : ℂ)‖⁻¹ * ‖u (ω z)‖ :=
          mul_le_mul_of_nonneg_left hu_ge.le (inv_nonneg.mpr hdiff_pos.le)
    linarith

private lemma real_log_five_lt : Real.log 5 < 21 / 13 := by
  have hexp_gt : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow_gt : (5 : ℝ) ^ 13 < (Real.exp 1) ^ 21 :=
    (by norm_num : (5 : ℝ) ^ 13 < (271 / 100 : ℝ) ^ 21).trans
      (pow_lt_pow_left₀ hexp_gt (by norm_num) (by norm_num))
  have hlog : Real.log ((5 : ℝ) ^ 13) < Real.log (Real.exp 21) :=
    Real.log_lt_log (by positivity) (by simpa [Real.exp_nat_mul, mul_one] using hpow_gt)
  rw [Real.log_pow, Real.log_exp] at hlog
  norm_num at hlog
  linarith

private lemma norm_deriv_zero_schwarzMap_le_of_ne_fifth {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, ω z ≠ ((1 / 5 : ℝ) : ℂ)) :
    ‖deriv ω 0‖ ≤ 35 / 52 := by
  let F : ℂ → ℂ := fun z ↦ diskMoebiusSub (1 / 5) (ω z)
  have h15_Ioo : (1 / 5 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - ((1 / 5 : ℝ) : ℂ) * ω z ≠ 0 := by
    intro z hz
    have hωz := mem_ball_zero_iff.mp (hω.mapsTo hz)
    refine (isUnit_one_sub_of_norm_lt_one ?_).ne_zero
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    nlinarith [norm_nonneg (ω z)]
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) := fun z hz ↦ by
    have hωz_at : DifferentiableWithinAt ℂ ω (Metric.ball 0 1) z := hω.differentiableOn z hz
    have hquot : DifferentiableWithinAt ℂ
        (fun w ↦ (((1 / 5 : ℝ) : ℂ) - ω w) / (1 - ((1 / 5 : ℝ) : ℂ) * ω w))
        (Metric.ball 0 1) z :=
      ((differentiableWithinAt_const _).fun_sub hωz_at).fun_div
        ((differentiableWithinAt_const _).fun_sub
          ((differentiableWithinAt_const _).fun_mul hωz_at)) (hden_ne z hz)
    exact hquot.congr (fun w _ ↦ diskMoebiusSub_apply (1 / 5) (ω w))
      (diskMoebiusSub_apply (1 / 5) (ω z))
  have hF_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, F z ≠ 0 := fun z hz ↦ by
    dsimp only [F]; rw [diskMoebiusSub_apply]
    exact div_ne_zero (sub_ne_zero.mpr (hne z hz).symm) (hden_ne z hz)
  have hF_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F z‖ < 1 := fun z hz ↦
    mem_ball_zero_iff.mp (mapsTo_ball_diskMoebiusSub h15_Ioo (hω.mapsTo hz))
  have hF0 : F 0 = ((1 / 5 : ℝ) : ℂ) := by
    simp [F, diskMoebiusSub_apply, hω.map_zero]
  obtain ⟨L, hL_diff, hL0, hL_deriv, hL_exp⟩ :=
    exists_holomorphic_log_on_ball_err one_pos hF_diff hF_ne
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlog_eq : Complex.log ((1 / 5 : ℝ) : ℂ) = ((-(Real.log 5) : ℝ) : ℂ) := by
    rw [show (1 / 5 : ℝ) = (5 : ℝ)⁻¹ by norm_num,
      ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 5⁻¹), Real.log_inv]
  let P : ℂ → ℂ := fun z ↦ -(L z) / (Real.log 5 : ℂ)
  have hP_diff : DifferentiableOn ℂ P (Metric.ball 0 1) :=
    hL_diff.neg.div_const (Real.log 5 : ℂ)
  have hP_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (P z).re := fun z hz ↦ by
    have hexp_lt : Real.exp (L z).re < 1 := by
      rw [← Complex.norm_exp, hL_exp z hz]; exact hF_ball z hz
    have hLre_neg : (L z).re < 0 := by rwa [Real.exp_lt_one_iff] at hexp_lt
    have hPre : (P z).re = -(L z).re / Real.log 5 := by
      simp only [P]; rw [Complex.div_ofReal_re, Complex.neg_re]
    rw [hPre]
    exact (div_pos (neg_pos.mpr hLre_neg) hlog5_pos).le
  have hP0 : P 0 = 1 := by
    have hc : (Real.log 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog5_pos.ne'
    simp only [P, hL0, hF0, hlog_eq, Complex.ofReal_neg, neg_neg, div_self hc]
  have hP_car : IsNormalizedCaratheodory P :=
    isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr ⟨hP_diff, hP_re⟩, hP0⟩
  have hbound := hP_car.norm_iteratedDeriv_zero_div_factorial_le (n := 1) le_rfl
  simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] at hbound
  have hF_hasDeriv0 : HasDerivAt F (-((24 / 25 : ℝ) : ℂ) * deriv ω 0) 0 := by
    have h0 : 1 - ((1 / 5 : ℝ) : ℂ) * ω 0 ≠ 0 := by simp [hω.map_zero]
    have hdm : HasDerivAt (diskMoebiusSub (1 / 5)) (-((24 / 25 : ℝ) : ℂ)) (ω 0) := by
      have hd_eq : deriv (diskMoebiusSub (1 / 5)) (ω 0) = -((24 / 25 : ℝ) : ℂ) := by
        rw [deriv_diskMoebiusSub h0, hω.map_zero]; norm_num
      have hdiff_dm : DifferentiableAt ℂ (diskMoebiusSub (1 / 5)) (ω 0) := by
        rw [diskMoebiusSub_def]
        exact ((differentiableAt_const _).fun_sub differentiableAt_id).fun_div
          ((differentiableAt_const _).fun_sub
            ((differentiableAt_const _).fun_mul differentiableAt_id)) h0
      exact hd_eq ▸ hdiff_dm.hasDerivAt
    have hω0_at : HasDerivAt ω (deriv ω 0) 0 :=
      (hω.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    exact hdm.comp 0 hω0_at
  have hL0_deriv : deriv L 0 = -((24 / 5 : ℝ) : ℂ) * deriv ω 0 := by
    rw [(hL_deriv 0 (mem_ball_self one_pos)).deriv, hF_hasDeriv0.deriv, hF0]
    norm_num
    ring
  have hP0_deriv : deriv P 0 = ((24 / 5 : ℝ) : ℂ) * deriv ω 0 / (Real.log 5 : ℂ) := by
    have hL0_at : HasDerivAt L (deriv L 0) 0 :=
      (hL_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hP_at : HasDerivAt P (-deriv L 0 / (Real.log 5 : ℂ)) 0 :=
      hL0_at.neg.div_const (Real.log 5 : ℂ)
    rw [hP_at.deriv, hL0_deriv]
    ring
  rw [hP0_deriv, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg hlog5_pos.le,
    div_le_iff₀ hlog5_pos] at hbound
  linarith [real_log_five_lt]

private lemma schwarz_contraction_at_quarter {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (hderiv : ‖deriv ω 0‖ ≤ 35 / 52) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    ‖ω ((((1 / 4 : ℝ) : ℂ)) * u)‖ ≤
      (1 / 4 : ℝ) * (((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4))) * ‖u‖ := by
  let a₀ : ℝ := 35 / 52
  let y₀ : ℝ := 1 / 4
  let θ₀ : ℝ := (a₀ + y₀) / (1 + a₀ * y₀)
  let z : ℂ := (((1 / 4 : ℝ) : ℂ)) * u
  have hz_norm : ‖z‖ = (1 / 4 : ℝ) * ‖u‖ := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz_norm]
    linarith [mem_ball_zero_iff.mp hu]
  have hdslope_schur : IsDiskSchur (dslope ω 0) :=
    isDiskSchur_iff.mpr
      ⟨(Complex.differentiableOn_dslope
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn,
        fun w hw ↦ hω.norm_dslope_le_one hw⟩
  have hd_le := hdslope_schur.norm_le_add_div_one_add_mul hz_ball
  rw [dslope_same] at hd_le
  have hy_lt : ‖z‖ < y₀ := by rw [hz_norm]; linarith [mem_ball_zero_iff.mp hu]
  have hy_lt1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
  have h1 : (‖deriv ω 0‖ + ‖z‖) / (1 + ‖deriv ω 0‖ * ‖z‖) ≤
      (a₀ + ‖z‖) / (1 + a₀ * ‖z‖) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (a₀ + ‖z‖) * (1 + ‖deriv ω 0‖ * ‖z‖) -
        (‖deriv ω 0‖ + ‖z‖) * (1 + a₀ * ‖z‖) = (a₀ - ‖deriv ω 0‖) * (1 - ‖z‖ ^ 2) := by ring
    have hnn : 0 ≤ (a₀ - ‖deriv ω 0‖) * (1 - ‖z‖ ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hderiv) (by nlinarith [norm_nonneg z, hy_lt1])
    linarith
  have h2 : (a₀ + ‖z‖) / (1 + a₀ * ‖z‖) ≤ θ₀ := by
    dsimp [θ₀]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (a₀ + y₀) * (1 + a₀ * ‖z‖) - (a₀ + ‖z‖) * (1 + a₀ * y₀) =
        (y₀ - ‖z‖) * (1 - a₀ ^ 2) := by ring
    have hnn : 0 ≤ (y₀ - ‖z‖) * (1 - a₀ ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hy_lt.le) (by dsimp [a₀]; norm_num)
    linarith
  have hds_le : ‖dslope ω 0 z‖ ≤ θ₀ := hd_le.trans (h1.trans h2)
  have hωz_eq : ω z = z * dslope ω 0 z := by
    simpa [smul_eq_mul] using (sub_smul_dslope_of_zero hω.map_zero z).symm
  calc ‖ω z‖ = ‖z‖ * ‖dslope ω 0 z‖ := by rw [hωz_eq, norm_mul]
    _ ≤ ‖z‖ * θ₀ := mul_le_mul_of_nonneg_left hds_le (norm_nonneg z)
    _ = (1 / 4 : ℝ) * θ₀ * ‖u‖ := by rw [hz_norm]; ring

private lemma taylorCoeffZero_comp_const_mul {f : ℂ → ℂ} {R c : ℝ} (hc0 : 0 < c)
    (hcR : c ≤ R) (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (n : ℕ) :
    taylorCoeffZero (fun u : ℂ ↦ f ((c : ℂ) * u)) n = taylorCoeffZero f n * (c : ℂ) ^ n := by
  have hsum : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ (taylorCoeffZero f m * (c : ℂ) ^ m) * u ^ m) (f ((c : ℂ) * u)) := by
    intro u hu
    have hcu : (c : ℂ) * u ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
      nlinarith [mem_ball_zero_iff.mp hu]
    have hs := Complex.hasSum_taylorSeries_on_ball hf hcu
    refine hs.congr_fun fun m ↦ ?_
    rw [sub_zero, smul_eq_mul, smul_eq_mul, taylorCoeffZero_def, div_eq_inv_mul, mul_pow]
    ring
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum n

private lemma bohrTailSum_comp_const_mul {f : ℂ → ℂ} {R c : ℝ} (hc0 : 0 < c) (hcR : c ≤ R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (N : ℕ) {s : ℝ} :
    bohrTailSum (fun u : ℂ ↦ f ((c : ℂ) * u)) N s = bohrTailSum f N (c * s) := by
  rw [bohrTailSum_apply, bohrTailSum_apply]
  refine tsum_congr fun n ↦ ?_
  rw [taylorCoeffZero_comp_const_mul hc0 hcR hf (n + N), norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hc0.le, mul_pow]
  ring

/-- Pure under standard Lean axioms subordination contraction bound for holomorphic mappings into a
  concave
univalent image with pole at `p = 1 / 5`: for `θ₀ = (35 / 52 + 1 / 4) / (1 + 35 / 208) = 64 / 81`,
`bohrTailSum h 1 r ≤ bohrTailSum φ 1 (θ₀ * r)` holds for all `r ∈ [0, 1 / 12]`. -/
theorem erratum_thm_2_1_2_2_holomorphic_tail_contraction {φ h : ℂ → ℂ}
    (hφ : IsConcaveUnivalent (1 / 5) φ) (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hsub : IsSubordinate h φ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 12)) :
    bohrTailSum h 1 r ≤
      bohrTailSum φ 1 ((((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4))) * r) := by
  let θ₀ : ℝ := ((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4))
  let c₁ : ℝ := 1 / 4
  let c₂ : ℝ := c₁ * θ₀
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; norm_num
  have hc₂_pos : 0 < c₂ := by dsimp [c₂, c₁, θ₀]; norm_num
  have hc₂_lt_fifth : c₂ < 1 / 5 := by dsimp [c₂, c₁, θ₀]; norm_num
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp hsub
  have hne := schwarzMap_ne_fifth_of_subordinate_isConcaveUnivalent hφ hh hω heq
  have hderiv := norm_deriv_zero_schwarzMap_le_of_ne_fifth hω hne
  let h₁ : ℂ → ℂ := fun u ↦ h ((c₁ : ℂ) * u)
  let φ₁ : ℂ → ℂ := fun u ↦ φ ((c₂ : ℂ) * u)
  let ω₁ : ℂ → ℂ := fun u ↦ ω ((c₁ : ℂ) * u) / (c₂ : ℂ)
  have hmaps₁ : Set.MapsTo (fun u : ℂ ↦ (c₁ : ℂ) * u) (Metric.ball 0 1) (Metric.ball 0 1) :=
    fun u hu ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₁_pos.le]
      dsimp [c₁] at *; linarith [mem_ball_zero_iff.mp hu]
  have hmaps₂ : Set.MapsTo (fun u : ℂ ↦ (c₂ : ℂ) * u)
      (Metric.ball 0 1) (Metric.ball 0 (1 / 5)) := fun u hu ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₂_pos.le]
    nlinarith [mem_ball_zero_iff.mp hu, norm_nonneg u]
  have hh₁_diff : DifferentiableOn ℂ h₁ (Metric.ball 0 1) :=
    hh.comp (differentiableOn_id.const_mul (c₁ : ℂ)) hmaps₁
  have hφ₁_diff : DifferentiableOn ℂ φ₁ (Metric.ball 0 1) :=
    hφ.differentiableOn_ball_pole.comp (differentiableOn_id.const_mul (c₂ : ℂ)) hmaps₂
  have hω₁_sch : IsSchwarzMap ω₁ := by
    refine isSchwarzMap_iff.mpr ⟨?_, fun u hu ↦ ?_, by simp [ω₁, hω.map_zero]⟩
    · exact (hω.differentiableOn.comp (differentiableOn_id.const_mul (c₁ : ℂ)) hmaps₁).div_const
        (c₂ : ℂ)
    · rw [mem_ball_zero_iff]
      dsimp only [ω₁]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc₂_pos.le, div_lt_one hc₂_pos]
      have hcon : ‖ω ((c₁ : ℂ) * u)‖ ≤ c₂ * ‖u‖ :=
        schwarz_contraction_at_quarter hω hderiv hu
      exact hcon.trans_lt (mul_lt_of_lt_one_right hc₂_pos (mem_ball_zero_iff.mp hu))
  have hsub₁ : IsSubordinate h₁ φ₁ := by
    refine isSubordinate_iff.mpr ⟨ω₁, hω₁_sch, fun u hu ↦ ?_⟩
    have hc₂_ne : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂_pos.ne'
    dsimp only [h₁, Function.comp_apply, φ₁, ω₁]
    rw [mul_div_cancel₀ _ hc₂_ne]
    exact heq (hmaps₁ hu)
  have htail := hsub₁.bohrTailSum_one_le hh₁_diff hφ₁_diff (r := 4 * r)
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rw [bohrTailSum_comp_const_mul hc₁_pos (by dsimp [c₁]; norm_num) hh 1 (s := 4 * r),
    bohrTailSum_comp_const_mul hc₂_pos hc₂_lt_fifth.le hφ.differentiableOn_ball_pole 1
      (s := 4 * r)] at htail
  have harg1 : c₁ * (4 * r) = r := by dsimp [c₁]; ring
  have harg2 : c₂ * (4 * r) = θ₀ * r := by dsimp [c₂, c₁]; ring
  rwa [harg1, harg2] at htail

private lemma concaveBohrRadius_fifth_lt_twelfth {K : ℝ} (hK : 1 ≤ K) :
    concaveBohrRadius K (1 / 5) < 1 / 12 := by
  have hp : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h2K : 1 ≤ 2 * K / (K + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hpos : 0 < concaveBohrEquation K (1 / 5) (1 / 12) := by
    rw [concaveBohrEquation_def,
      show (1 / 12 : ℝ) / ((1 - (1 / 12) / (1 / 5)) * (1 - (1 / 5) * (1 / 12))) = 60 / 413 by
        norm_num]
    have hm : (60 / 413 : ℝ) ≤ (2 * K / (K + 1)) * (60 / 413) :=
      le_mul_of_one_le_left (by norm_num) h2K
    norm_num at *
    linarith
  exact (concaveBohrEquation_pos_iff hK hp (by norm_num : (1 / 12 : ℝ) ∈ Set.Ico 0 (1 / 5))).mp hpos

private lemma concaveBohrRadius_fifth_lt_min {K : ℝ} (hK : 1 ≤ K) :
    concaveBohrRadius K (1 / 5) <
      min (1 / 12) (concaveBohrRadius K (1 / 5) /
        (((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4)))) := by
  have hp : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  refine lt_min (concaveBohrRadius_fifth_lt_twelfth hK) ?_
  rw [lt_div_iff₀ (by norm_num)]
  exact mul_lt_of_lt_one_right (concaveBohrRadius_spec hK hp).1.1 (by norm_num)

private lemma concaveBohrRogosinskiRadius_fifth_lt_min {K : ℝ} (hK : 1 ≤ K) :
    concaveBohrRogosinskiRadius K (1 / 5) <
      min (1 / 12) (concaveBohrRogosinskiRadius K (1 / 5) /
        (((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4)))) := by
  have hp : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hlt12 : concaveBohrRogosinskiRadius K (1 / 5) < 1 / 12 :=
    (concaveBohrRogosinskiRadius_lt_concaveBohrRadius hK hp).trans
      (concaveBohrRadius_fifth_lt_twelfth hK)
  refine lt_min hlt12 ?_
  rw [lt_div_iff₀ (by norm_num)]
  exact mul_lt_of_lt_one_right (concaveBohrRogosinskiRadius_spec hK hp).1.1 (by norm_num)

private lemma norm_le_norm_zero_add_bohrTailSum_one_err {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖h z‖ ≤ ‖h 0‖ + bohrTailSum h 1 ‖z‖ := by
  have hsum_tail : HasSum (fun n : ℕ ↦ taylorCoeffZero h (n + 1) * z ^ (n + 1))
      (h z - ∑ k ∈ Finset.range 1, taylorCoeffZero h k * z ^ k) :=
    (hasSum_nat_add_iff' 1).mpr (hasSum_taylorCoeffZero_mul_pow hh hz)
  rw [Finset.sum_range_one, taylorCoeffZero_zero, pow_zero, mul_one] at hsum_tail
  have hs_norm : Summable (fun n : ℕ ↦ ‖taylorCoeffZero h (n + 1) * z ^ (n + 1)‖) :=
    (summable_bohrTailSum_of_ball hh 1 (norm_nonneg z) (mem_ball_zero_iff.mp hz)).congr fun n ↦ by
      rw [norm_mul, norm_pow]
  have hsub_le : ‖h z - h 0‖ ≤ bohrTailSum h 1 ‖z‖ := by
    rw [← hsum_tail.tsum_eq, bohrTailSum_apply]
    exact (norm_tsum_le_tsum_norm hs_norm).trans_eq
      (tsum_congr fun n ↦ by rw [norm_mul, norm_pow])
  calc ‖h z‖ = ‖h 0 + (h z - h 0)‖ := by ring_nf
    _ ≤ ‖h 0‖ + ‖h z - h 0‖ := norm_add_le _ _
    _ ≤ ‖h 0‖ + bohrTailSum h 1 ‖z‖ := add_le_add le_rfl hsub_le

private lemma concaveBohrEquation_lt_zero_of_lt {K p r : ℝ} (hK : 1 ≤ K)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hr0 : 0 ≤ r) (hr_lt : r < concaveBohrRadius K p) :
    concaveBohrEquation K p r < 0 := by
  have hrp : r < p := hr_lt.trans (concaveBohrRadius_spec hK hp).1.2
  have hne : concaveBohrEquation K p r ≠ 0 := fun h0 ↦ by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · rw [concaveBohrEquation_def, zero_div, mul_zero, zero_sub, neg_eq_zero] at h0
      exact (div_pos hp.1 (sq_pos_of_pos (by linarith [hp.1]))).ne' h0
    · exact hr_lt.ne (concaveBohrRadius_unique hK hp ⟨hr_pos, hrp⟩ h0)
  exact lt_of_le_of_ne ((concaveBohrEquation_le_zero_iff hK hp ⟨hr0, hrp⟩).mpr hr_lt.le) hne

private lemma concaveBohrRogosinskiEquation_lt_zero_of_lt {K p r : ℝ} (hK : 1 ≤ K)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hr0 : 0 ≤ r) (hr_lt : r < concaveBohrRogosinskiRadius K p) :
    concaveBohrRogosinskiEquation K p r < 0 := by
  have hrp : r < p := hr_lt.trans (concaveBohrRogosinskiRadius_spec hK hp).1.2
  have hne : concaveBohrRogosinskiEquation K p r ≠ 0 := fun h0 ↦ by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · rw [concaveBohrRogosinskiEquation_def, zero_div, mul_zero, zero_sub, neg_eq_zero] at h0
      exact (div_pos hp.1 (sq_pos_of_pos (by linarith [hp.1]))).ne' h0
    · exact hr_lt.ne (concaveBohrRogosinskiRadius_unique hK hp ⟨hr_pos, hrp⟩ h0)
  exact lt_of_le_of_ne
    ((concaveBohrRogosinskiEquation_le_zero_iff hK hp ⟨hr0, hrp⟩).mpr hr_lt.le) hne

private lemma bohr_tail_factor_bd {K M : ℝ} {φ h g : ℂ → ℂ}
    (hφ : IsConcaveUnivalent (1 / 5) φ) (hsub : IsSubordinate h φ)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hf : IsQuasiregularHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    (htail_le : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 5),
      bohrTailSum φ 1 s ≤ M * (s / ((1 - s / (1 / 5)) * (1 - (1 / 5) * s))))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (min (1 / 12) (concaveBohrRadius K (1 / 5) /
      (((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4)))))) :
    let θ₀ : ℝ := ((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4))
    harmonicBohrSum h g r ≤ M * ((2 * K / (K + 1)) *
      ((θ₀ * r) / ((1 - (θ₀ * r) / (1 / 5)) * (1 - (1 / 5) * (θ₀ * r))))) := by
  dsimp only
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hf).1
  have hp : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  let θ₀ : ℝ := ((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4))
  have hθ₀_pos : 0 < θ₀ := by dsimp [θ₀]; norm_num
  have h2K_nn : 0 ≤ 2 * K / (K + 1) := div_nonneg (by linarith) (by linarith)
  have hr12 : r ∈ Set.Icc (0 : ℝ) (1 / 12) := ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
  have hhar := harmonicBohrSum_le_of_isQuasiregularHarmonicOn one_pos hf hh hg hr.1
    (by linarith [hr12.2])
  have hcon := erratum_thm_2_1_2_2_holomorphic_tail_contraction hφ hh hsub hr12
  have hθr_lt : θ₀ * r < 1 / 5 :=
    ((le_div_iff₀' hθ₀_pos).mp (hr.2.trans (min_le_right _ _))).trans_lt
      (concaveBohrRadius_spec hK hp).1.2
  have hext := htail_le (θ₀ * r) ⟨mul_nonneg hθ₀_pos.le hr.1, hθr_lt⟩
  calc harmonicBohrSum h g r ≤ (2 * K / (K + 1)) * bohrTailSum h 1 r := hhar
    _ ≤ (2 * K / (K + 1)) * bohrTailSum φ 1 (θ₀ * r) := mul_le_mul_of_nonneg_left hcon h2K_nn
    _ ≤ (2 * K / (K + 1)) *
          (M * ((θ₀ * r) / ((1 - (θ₀ * r) / (1 / 5)) * (1 - (1 / 5) * (θ₀ * r))))) :=
        mul_le_mul_of_nonneg_left hext h2K_nn
    _ = M * ((2 * K / (K + 1)) *
          ((θ₀ * r) / ((1 - (θ₀ * r) / (1 / 5)) * (1 - (1 / 5) * (θ₀ * r))))) := by ring

private lemma bohr_slack_le {K M : ℝ} {φ h g : ℂ → ℂ}
    (hM_pos : 0 < M) (hφ : IsConcaveUnivalent (1 / 5) φ) (hsub : IsSubordinate h φ)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hf : IsQuasiregularHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    (htail_le : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 5),
      bohrTailSum φ 1 s ≤ M * (s / ((1 - s / (1 / 5)) * (1 - (1 / 5) * s))))
    (hinf_ge : M * ((1 / 5 : ℝ) / (1 + (1 / 5 : ℝ)) ^ 2) ≤
      Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 5 : ℝ) : ℂ)}))))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (min (1 / 12) (concaveBohrRadius K (1 / 5) /
      (((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4)))))) :
    harmonicBohrSum h g r ≤
      Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 5 : ℝ) : ℂ)}))) := by
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hf).1
  have hp : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  let θ₀ : ℝ := ((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4))
  have hθ₀_pos : 0 < θ₀ := by dsimp [θ₀]; norm_num
  have hθr_le : θ₀ * r ≤ concaveBohrRadius K (1 / 5) :=
    (le_div_iff₀' hθ₀_pos).mp (hr.2.trans (min_le_right _ _))
  have heq := (concaveBohrEquation_le_zero_iff hK hp ⟨mul_nonneg hθ₀_pos.le hr.1,
    hθr_le.trans_lt (concaveBohrRadius_spec hK hp).1.2⟩).mpr hθr_le
  rw [concaveBohrEquation_def] at heq
  exact (bohr_tail_factor_bd hφ hsub hh hg hf htail_le hr).trans
    ((mul_le_mul_of_nonneg_left (by linarith) hM_pos.le).trans hinf_ge)

private lemma bohr_slack_lt {K M : ℝ} {φ h g : ℂ → ℂ}
    (hM_pos : 0 < M) (hφ : IsConcaveUnivalent (1 / 5) φ) (hsub : IsSubordinate h φ)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hf : IsQuasiregularHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    (htail_le : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 5),
      bohrTailSum φ 1 s ≤ M * (s / ((1 - s / (1 / 5)) * (1 - (1 / 5) * s))))
    (hinf_ge : M * ((1 / 5 : ℝ) / (1 + (1 / 5 : ℝ)) ^ 2) ≤
      Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 5 : ℝ) : ℂ)}))))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) (min (1 / 12) (concaveBohrRadius K (1 / 5) /
      (((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4)))))) :
    harmonicBohrSum h g r <
      Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 5 : ℝ) : ℂ)}))) := by
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hf).1
  have hp : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  let θ₀ : ℝ := ((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4))
  have hθ₀_pos : 0 < θ₀ := by dsimp [θ₀]; norm_num
  have hθr_lt : θ₀ * r < concaveBohrRadius K (1 / 5) :=
    (lt_div_iff₀' hθ₀_pos).mp (hr.2.trans_le (min_le_right _ _))
  have heq := concaveBohrEquation_lt_zero_of_lt hK hp (mul_nonneg hθ₀_pos.le hr.1) hθr_lt
  rw [concaveBohrEquation_def] at heq
  exact (bohr_tail_factor_bd hφ hsub hh hg hf htail_le ⟨hr.1, hr.2.le⟩).trans_lt
    ((mul_lt_mul_of_pos_left (by linarith) hM_pos).trans_le hinf_ge)

private lemma bohrRogosinski_tail_factor_bd {K M : ℝ} {φ h g : ℂ → ℂ}
    (hφ : IsConcaveUnivalent (1 / 5) φ) (hsub : IsSubordinate h φ)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hf : IsQuasiregularHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    (htail_le : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 5),
      bohrTailSum φ 1 s ≤ M * (s / ((1 - s / (1 / 5)) * (1 - (1 / 5) * s))))
    {z : ℂ} (hz : ‖z‖ ≤ min (1 / 12) (concaveBohrRogosinskiRadius K (1 / 5) /
      (((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4))))) :
    let θ₀ : ℝ := ((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4))
    harmonicBohrRogosinskiSum h g z ≤ ‖φ 0‖ + M * (((3 * K + 1) / (K + 1)) *
      ((θ₀ * ‖z‖) / ((1 - (θ₀ * ‖z‖) / (1 / 5)) * (1 - (1 / 5) * (θ₀ * ‖z‖))))) := by
  dsimp only
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hf).1
  have hp : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  let θ₀ : ℝ := ((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4))
  have hθ₀_pos : 0 < θ₀ := by dsimp [θ₀]; norm_num
  have h3K_nn : 0 ≤ (3 * K + 1) / (K + 1) := div_nonneg (by linarith) (by linarith)
  have hz12 : ‖z‖ ∈ Set.Icc (0 : ℝ) (1 / 12) := ⟨norm_nonneg z, hz.trans (min_le_left _ _)⟩
  have hnorm_z := norm_le_norm_zero_add_bohrTailSum_one_err hh
    (mem_ball_zero_iff.mpr (by linarith [hz12.2]))
  rw [hsub.map_zero_eq] at hnorm_z
  have hhar := harmonicBohrSum_le_of_isQuasiregularHarmonicOn one_pos hf hh hg (norm_nonneg z)
    (by linarith [hz12.2])
  have hcon := erratum_thm_2_1_2_2_holomorphic_tail_contraction hφ hh hsub hz12
  have hθz_lt : θ₀ * ‖z‖ < 1 / 5 :=
    ((le_div_iff₀' hθ₀_pos).mp (hz.trans (min_le_right _ _))).trans_lt
      (concaveBohrRogosinskiRadius_spec hK hp).1.2
  have hext := htail_le (θ₀ * ‖z‖) ⟨mul_nonneg hθ₀_pos.le (norm_nonneg z), hθz_lt⟩
  have hcoeff : 1 + 2 * K / (K + 1) = (3 * K + 1) / (K + 1) := by
    have hK1 : K + 1 ≠ 0 := by linarith
    field_simp [hK1]; ring
  calc harmonicBohrRogosinskiSum h g z
      = ‖h z‖ + harmonicBohrSum h g ‖z‖ := harmonicBohrRogosinskiSum_apply h g z
    _ ≤ (‖φ 0‖ + bohrTailSum h 1 ‖z‖) + (2 * K / (K + 1)) * bohrTailSum h 1 ‖z‖ :=
        add_le_add hnorm_z hhar
    _ = ‖φ 0‖ + ((3 * K + 1) / (K + 1)) * bohrTailSum h 1 ‖z‖ := by rw [← hcoeff]; ring
    _ ≤ ‖φ 0‖ + ((3 * K + 1) / (K + 1)) * (M *
          ((θ₀ * ‖z‖) / ((1 - (θ₀ * ‖z‖) / (1 / 5)) * (1 - (1 / 5) * (θ₀ * ‖z‖))))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hcon.trans hext) h3K_nn)
    _ = ‖φ 0‖ + M * (((3 * K + 1) / (K + 1)) *
          ((θ₀ * ‖z‖) / ((1 - (θ₀ * ‖z‖) / (1 / 5)) * (1 - (1 / 5) * (θ₀ * ‖z‖))))) := by ring

private lemma bohrRogosinski_slack_le {K M : ℝ} {φ h g : ℂ → ℂ}
    (hM_pos : 0 < M) (hφ : IsConcaveUnivalent (1 / 5) φ) (hsub : IsSubordinate h φ)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hf : IsQuasiregularHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    (htail_le : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 5),
      bohrTailSum φ 1 s ≤ M * (s / ((1 - s / (1 / 5)) * (1 - (1 / 5) * s))))
    (hinf_ge : M * ((1 / 5 : ℝ) / (1 + (1 / 5 : ℝ)) ^ 2) ≤
      Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 5 : ℝ) : ℂ)}))))
    {z : ℂ} (hz : ‖z‖ ≤ min (1 / 12) (concaveBohrRogosinskiRadius K (1 / 5) /
      (((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4))))) :
    harmonicBohrRogosinskiSum h g z ≤ ‖φ 0‖ +
      Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 5 : ℝ) : ℂ)}))) := by
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hf).1
  have hp : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  let θ₀ : ℝ := ((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4))
  have hθ₀_pos : 0 < θ₀ := by dsimp [θ₀]; norm_num
  have hθz_le : θ₀ * ‖z‖ ≤ concaveBohrRogosinskiRadius K (1 / 5) :=
    (le_div_iff₀' hθ₀_pos).mp (hz.trans (min_le_right _ _))
  have heq := (concaveBohrRogosinskiEquation_le_zero_iff hK hp
    ⟨mul_nonneg hθ₀_pos.le (norm_nonneg z),
      hθz_le.trans_lt (concaveBohrRogosinskiRadius_spec hK hp).1.2⟩).mpr hθz_le
  rw [concaveBohrRogosinskiEquation_def] at heq
  exact (bohrRogosinski_tail_factor_bd hφ hsub hh hg hf htail_le hz).trans
    (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (by linarith) hM_pos.le).trans hinf_ge))

private lemma bohrRogosinski_slack_lt {K M : ℝ} {φ h g : ℂ → ℂ}
    (hM_pos : 0 < M) (hφ : IsConcaveUnivalent (1 / 5) φ) (hsub : IsSubordinate h φ)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hf : IsQuasiregularHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    (htail_le : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 5),
      bohrTailSum φ 1 s ≤ M * (s / ((1 - s / (1 / 5)) * (1 - (1 / 5) * s))))
    (hinf_ge : M * ((1 / 5 : ℝ) / (1 + (1 / 5 : ℝ)) ^ 2) ≤
      Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 5 : ℝ) : ℂ)}))))
    {z : ℂ} (hz : ‖z‖ < min (1 / 12) (concaveBohrRogosinskiRadius K (1 / 5) /
      (((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4))))) :
    harmonicBohrRogosinskiSum h g z < ‖φ 0‖ +
      Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 5 : ℝ) : ℂ)}))) := by
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hf).1
  have hp : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  let θ₀ : ℝ := ((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4))
  have hθ₀_pos : 0 < θ₀ := by dsimp [θ₀]; norm_num
  have hθz_lt : θ₀ * ‖z‖ < concaveBohrRogosinskiRadius K (1 / 5) :=
    (lt_div_iff₀' hθ₀_pos).mp (hz.trans_le (min_le_right _ _))
  have heq := concaveBohrRogosinskiEquation_lt_zero_of_lt hK hp
    (mul_nonneg hθ₀_pos.le (norm_nonneg z)) hθz_lt
  rw [concaveBohrRogosinskiEquation_def] at heq
  have hlt_rhs : M * (((3 * K + 1) / (K + 1)) *
      ((θ₀ * ‖z‖) / ((1 - (θ₀ * ‖z‖) / (1 / 5)) * (1 - (1 / 5) * (θ₀ * ‖z‖))))) <
      Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 5 : ℝ) : ℂ)}))) :=
    (mul_lt_mul_of_pos_left (by linarith) hM_pos).trans_le hinf_ge
  exact (bohrRogosinski_tail_factor_bd hφ hsub hh hg hf htail_le hz.le).trans_lt
    ((add_lt_add_iff_left ‖φ 0‖).mpr hlt_rhs)

/-- Pure under standard Lean axioms version of strict holomorphic slack for `φ = concaveExtremal (1
  / 5)`
(the extremal target in the paper's sharpness proof): for every `1 ≤ K` and every holomorphic
`K`-quasiregular harmonic mapping `f = h + conj g` on `Metric.ball 0 1` with
`IsSubordinate h (concaveExtremal (1 / 5))`, both the Bohr and Bohr–Rogosinski inequalities hold
strictly past `concaveBohrRadius K (1 / 5)` and `concaveBohrRogosinskiRadius K (1 / 5)` under pure
standard Lean axioms. -/
theorem erratum_thm_2_1_2_2_holomorphic_strict_slack_extremal {K : ℝ} {h g : ℂ → ℂ}
    (hsub : IsSubordinate h (concaveExtremal (1 / 5)))
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hf : IsQuasiregularHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1)) :
    let φ : ℂ → ℂ := concaveExtremal (1 / 5)
    let θ₀ : ℝ := ((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4))
    let R₁ : ℝ := min (1 / 12) (concaveBohrRadius K (1 / 5) / θ₀)
    let R₂ : ℝ := min (1 / 12) (concaveBohrRogosinskiRadius K (1 / 5) / θ₀)
    concaveBohrRadius K (1 / 5) < R₁ ∧
      (∀ r ∈ Set.Icc (0 : ℝ) R₁, harmonicBohrSum h g r ≤
        Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 5 : ℝ) : ℂ)})))) ∧
      (∀ r ∈ Set.Ico (0 : ℝ) R₁, harmonicBohrSum h g r <
        Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 5 : ℝ) : ℂ)})))) ∧
      concaveBohrRogosinskiRadius K (1 / 5) < R₂ ∧
      (∀ z : ℂ, ‖z‖ ≤ R₂ → harmonicBohrRogosinskiSum h g z ≤ ‖φ 0‖ +
        Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 5 : ℝ) : ℂ)})))) ∧
      (∀ z : ℂ, ‖z‖ < R₂ → harmonicBohrRogosinskiSum h g z < ‖φ 0‖ +
        Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 5 : ℝ) : ℂ)})))) := by
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hf).1
  have hp : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hφ := isConcaveUnivalent_concaveExtremal hp
  have htail : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 5), bohrTailSum (concaveExtremal (1 / 5)) 1 s ≤
      1 * (s / ((1 - s / (1 / 5)) * (1 - (1 / 5) * s))) := fun s hs ↦ by
    have hrec := bohrTailSum_succ_add
      (summable_bohrTailSum_of_ball hφ.differentiableOn_ball_pole 0 hs.1 hs.2)
    rw [zero_add, bohrTailSum_zero_eq_bohrMajorantSum, taylorCoeffZero_concaveExtremal_zero,
      norm_zero, zero_mul, add_zero, bohrMajorantSum_concaveExtremal_eq hp hs] at hrec
    rw [← hrec, one_mul]
  have hinf : (1 : ℝ) * ((1 / 5 : ℝ) / (1 + (1 / 5 : ℝ)) ^ 2) ≤
      Metric.infDist (concaveExtremal (1 / 5) 0)
        (frontier (concaveExtremal (1 / 5) '' (Metric.ball 0 1 \ {((1 / 5 : ℝ) : ℂ)}))) := by
    rw [one_mul, concaveExtremal_zero, infDist_frontier_concaveExtremal hp]
  exact ⟨concaveBohrRadius_fifth_lt_min hK,
    fun _ hr ↦ bohr_slack_le one_pos hφ hsub hh hg hf htail hinf hr,
    fun _ hr ↦ bohr_slack_lt one_pos hφ hsub hh hg hf htail hinf hr,
    concaveBohrRogosinskiRadius_fifth_lt_min hK,
    fun _ hz ↦ bohrRogosinski_slack_le one_pos hφ hsub hh hg hf htail hinf hz,
    fun _ hz ↦ bohrRogosinski_slack_lt one_pos hφ hsub hh hg hf htail hinf hz⟩

/-- **Erratum 2b (`\label{thm-2.1}` & `\label{thm-2.2}`, holomorphic non-sharpness at `p = 1/5`)**:
for every `1 ≤ K`, every `φ ∈ IsConcaveUnivalent (1 / 5)`, and every holomorphic `K`-quasiregular
harmonic mapping `f = h + conj g` on `Metric.ball 0 1` with `IsSubordinate h φ`, both the Bohr
inequality and the Bohr–Rogosinski inequality hold strictly past `concaveBohrRadius K (1 / 5)` and
`concaveBohrRogosinskiRadius K (1 / 5)`, and strictly `<` holds throughout `[0, R₁)` and `‖z‖ < R₂`
(in particular at the paper's stated radii). -/
theorem erratum_thm_2_1_2_2_holomorphic_strict_slack {K : ℝ} {φ h g : ℂ → ℂ}
    (hφ : IsConcaveUnivalent (1 / 5) φ) (hsub : IsSubordinate h φ)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hf : IsQuasiregularHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1)) :
    let θ₀ : ℝ := ((35 / 52 : ℝ) + 1 / 4) / (1 + (35 / 52 : ℝ) * (1 / 4))
    let R₁ : ℝ := min (1 / 12) (concaveBohrRadius K (1 / 5) / θ₀)
    let R₂ : ℝ := min (1 / 12) (concaveBohrRogosinskiRadius K (1 / 5) / θ₀)
    concaveBohrRadius K (1 / 5) < R₁ ∧
      (∀ r ∈ Set.Icc (0 : ℝ) R₁, harmonicBohrSum h g r ≤
        Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 5 : ℝ) : ℂ)})))) ∧
      (∀ r ∈ Set.Ico (0 : ℝ) R₁, harmonicBohrSum h g r <
        Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 5 : ℝ) : ℂ)})))) ∧
      concaveBohrRogosinskiRadius K (1 / 5) < R₂ ∧
      (∀ z : ℂ, ‖z‖ ≤ R₂ → harmonicBohrRogosinskiSum h g z ≤ ‖φ 0‖ +
        Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 5 : ℝ) : ℂ)})))) ∧
      (∀ z : ℂ, ‖z‖ < R₂ → harmonicBohrRogosinskiSum h g z < ‖φ 0‖ +
        Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 5 : ℝ) : ℂ)})))) := by
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hf).1
  have hM : 0 < ‖deriv φ 0‖ := norm_pos_iff.mpr hφ.deriv_zero_ne_zero
  have htail : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 5), bohrTailSum φ 1 s ≤
      ‖deriv φ 0‖ * (s / ((1 - s / (1 / 5)) * (1 - (1 / 5) * s))) :=
    fun _ hs ↦ bohrTailSum_one_le_concaveExtremal hφ hs
  have hinf : ‖deriv φ 0‖ * ((1 / 5 : ℝ) / (1 + (1 / 5 : ℝ)) ^ 2) ≤
      Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 5 : ℝ) : ℂ)}))) := by
    rw [mul_comm]; exact hφ.le_infDist_frontier
  exact ⟨concaveBohrRadius_fifth_lt_min hK,
    fun _ hr ↦ bohr_slack_le hM hφ hsub hh hg hf htail hinf hr,
    fun _ hr ↦ bohr_slack_lt hM hφ hsub hh hg hf htail hinf hr,
    concaveBohrRogosinskiRadius_fifth_lt_min hK,
    fun _ hz ↦ bohrRogosinski_slack_le hM hφ hsub hh hg hf htail hinf hz,
    fun _ hz ↦ bohrRogosinski_slack_lt hM hφ hsub hh hg hf htail hinf hz⟩

end Erratum2

/-! ### Erratum 3: Omitted `|φ(0)|` on the RHS of `\label{thm-2.2}` -/

section Erratum3

/-- **Erratum 3 (`\label{thm-2.2}`, L463)**: taking `φ z = concaveExtremal (1 / 2) z + 1`,
`h z = φ (z / 2)`, `g = 0`, `K = 1`, and `z = 0`, all unit-disk analyticity, subordination, and
conformal harmonic hypotheses hold with `‖0‖ ≤ concaveBohrRogosinskiRadius 1 (1 / 2)`, yet the
literal RHS without `‖φ 0‖` fails strictly (`2 / 9 < 1`). -/
theorem erratum_thm_2_2_missing_abs_phi_zero :
    let φ : ℂ → ℂ := fun z ↦ concaveExtremal (1 / 2) z + 1
    let h : ℂ → ℂ := fun z ↦ φ (z / 2)
    let g : ℂ → ℂ := fun _ ↦ 0
    let f : ℂ → ℂ := fun z ↦ h z + starRingEnd ℂ (g z)
    IsConcaveUnivalent (1 / 2) φ ∧
      IsSubordinate h φ ∧
      DifferentiableOn ℂ h (Metric.ball 0 1) ∧
      DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      IsQuasiconformalHarmonicOn 1 f (Metric.ball 0 1) (f '' Metric.ball 0 1) ∧
      ‖(0 : ℂ)‖ ≤ concaveBohrRogosinskiRadius 1 (1 / 2) ∧
      Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 2 : ℝ) : ℂ)}))) = 2 / 9 ∧
      harmonicBohrRogosinskiSum h g 0 = 1 ∧
      Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {((1 / 2 : ℝ) : ℂ)}))) <
        harmonicBohrRogosinskiSum h g 0 := by
  dsimp only
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hconc : IsConcaveUnivalent (1 / 2) (fun z ↦ concaveExtremal (1 / 2) z + 1) :=
    (isConcaveUnivalent_concaveExtremal hp).add_const 1
  let ω : ℂ → ℂ := fun z ↦ z / 2
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) := differentiableOn_id.div_const 2
  have hω_maps_half : Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 (1 / 2)) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    dsimp only [ω]; rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  have hω_sch : IsSchwarzMap ω := isSchwarzMap_iff.mpr
    ⟨hω_diff, fun _ hz ↦ ball_subset_ball (by norm_num) (hω_maps_half hz), by simp [ω]⟩
  have hsub : IsSubordinate (fun z ↦ concaveExtremal (1 / 2) (z / 2) + 1)
      (fun z ↦ concaveExtremal (1 / 2) z + 1) :=
    isSubordinate_iff.mpr ⟨ω, hω_sch, fun _ _ ↦ rfl⟩
  have hh_diff : DifferentiableOn ℂ (fun z ↦ concaveExtremal (1 / 2) (z / 2) + 1)
      (Metric.ball 0 1) :=
    hconc.differentiableOn_ball_pole.comp hω_diff hω_maps_half
  have hg_diff : DifferentiableOn ℂ (fun _ : ℂ ↦ (0 : ℂ)) (Metric.ball 0 1) :=
    differentiableOn_const 0
  have hinj_h : Set.InjOn (fun z ↦ concaveExtremal (1 / 2) (z / 2) + 1) (Metric.ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hmem : ∀ z ∈ Metric.ball (0 : ℂ) 1, ω z ∈ Metric.ball (0 : ℂ) 1 \ {((1 / 2 : ℝ) : ℂ)} :=
      fun z hz ↦ ⟨ball_subset_ball (by norm_num) (hω_maps_half hz), fun hzp ↦ by
        have h1 := hω_maps_half hz
        rw [mem_ball_zero_iff, hzp, show ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 by norm_num] at h1
        exact lt_irrefl _ h1⟩
    have hω_eq := hconc.injOn (hmem z₁ hz₁) (hmem z₂ hz₂) heq
    dsimp only [ω] at hω_eq
    linear_combination 2 * hω_eq
  have hqc : IsQuasiconformalHarmonicOn 1
      (fun z ↦ (concaveExtremal (1 / 2) (z / 2) + 1) + starRingEnd ℂ 0) (Metric.ball 0 1)
      ((fun z ↦ (concaveExtremal (1 / 2) (z / 2) + 1) + starRingEnd ℂ 0) '' Metric.ball 0 1) := by
    simpa only [sub_self, zero_div, Complex.ofReal_zero, zero_mul] using
      isQuasiconformalHarmonicOn_add_conj_smul isOpen_ball hh_diff hinj_h le_rfl (lam := 1) norm_one
  have hrad_nn : ‖(0 : ℂ)‖ ≤ concaveBohrRogosinskiRadius 1 (1 / 2) := by
    rw [norm_zero]; exact (concaveBohrRogosinskiRadius_spec le_rfl hp).1.1.le
  have hinf : Metric.infDist (concaveExtremal (1 / 2) 0 + 1)
      (frontier ((fun z ↦ concaveExtremal (1 / 2) z + 1) ''
        (Metric.ball 0 1 \ {((1 / 2 : ℝ) : ℂ)}))) = 2 / 9 := by
    have him : (fun z ↦ concaveExtremal (1 / 2) z + 1) ''
        (Metric.ball 0 1 \ {((1 / 2 : ℝ) : ℂ)}) =
        (fun w : ℂ ↦ 1 + 1 * w) ''
          (concaveExtremal (1 / 2) '' (Metric.ball 0 1 \ {((1 / 2 : ℝ) : ℂ)})) := by
      ext y
      simp only [Set.mem_image]
      exact ⟨fun ⟨z, hz, hy⟩ ↦ ⟨concaveExtremal (1 / 2) z, ⟨z, hz, rfl⟩,
          by linear_combination hy⟩,
        fun ⟨w, ⟨z, hz, hw⟩, hy⟩ ↦ ⟨z, hz, by linear_combination hw + hy⟩⟩
    rw [him, show concaveExtremal (1 / 2) 0 + 1 = 1 + 1 * concaveExtremal (1 / 2) 0 by ring,
      infDist_frontier_const_add_mul one_ne_zero, norm_one, one_mul, concaveExtremal_zero,
      infDist_frontier_concaveExtremal hp]
    norm_num
  have hsum : harmonicBohrRogosinskiSum (fun z ↦ concaveExtremal (1 / 2) (z / 2) + 1)
      (fun _ ↦ 0) 0 = 1 := by
    rw [harmonicBohrRogosinskiSum_apply, norm_zero, harmonicBohrSum_apply,
      bohrTailSum_zero_right _ le_rfl, bohrTailSum_zero_right _ le_rfl, zero_div,
      concaveExtremal_zero, zero_add, norm_one, add_zero, add_zero]
  refine ⟨hconc, hsub, hh_diff, hg_diff, hqc, hrad_nn, hinf, hsum, ?_⟩
  rw [hinf, hsum]
  norm_num

end Erratum3

/-! ### Erratum 4: Janowski Remark L612 and Corollary 3.1 L622 -/

section Erratum4

/-- Verbatim `k̂_φ(r)` series from Remark L612 (`Aha-Rah-P3-21-07-2025.tex`), omitting `1 / n!` in
the `B ≠ 0, A ≠ 0` branch. -/
noncomputable def paperRem612Series (A B r : ℝ) : ℝ :=
  if B = 0 then (Real.exp (A * r) - 1) / A
  else if A = 0 then r + ∑' n : ℕ, (|B| ^ (n + 1) / ((n : ℝ) + 2)) * r ^ (n + 2)
  else r + ∑' n : ℕ, (∏ m ∈ Finset.Icc 2 (n + 2), |A - ((m : ℝ) - 1) * B|) * r ^ (n + 2)

/-- Pointwise formula for `paperRem612Series`. -/
theorem paperRem612Series_apply (A B r : ℝ) :
    paperRem612Series A B r =
      if B = 0 then (Real.exp (A * r) - 1) / A
      else if A = 0 then r + ∑' n : ℕ, (|B| ^ (n + 1) / ((n : ℝ) + 2)) * r ^ (n + 2)
      else r + ∑' n : ℕ, (∏ m ∈ Finset.Icc 2 (n + 2), |A - ((m : ℝ) - 1) * B|) * r ^ (n + 2) := by
  rfl

/-- Verbatim inner `k̂` expression appearing inside `P_{A, B, k}(r)` in `\label{cor-3.1}` (L622),
which both omits `1 / n!` and uses the shifted product range `0 ≤ m ≤ n - 2`. -/
noncomputable def paperCor31InnerSeries (A B r : ℝ) : ℝ :=
  if B = 0 then (Real.exp (A * r) - 1) / A
  else if A = 0 then r + ∑' n : ℕ, (|B| ^ (n + 1) / ((n : ℝ) + 2)) * r ^ (n + 2)
  else r + ∑' n : ℕ, (∏ m ∈ Finset.range (n + 1), |A - ((m : ℝ) - 1) * B|) * r ^ (n + 2)

/-- Pointwise formula for `paperCor31InnerSeries`. -/
theorem paperCor31InnerSeries_apply (A B r : ℝ) :
    paperCor31InnerSeries A B r =
      if B = 0 then (Real.exp (A * r) - 1) / A
      else if A = 0 then r + ∑' n : ℕ, (|B| ^ (n + 1) / ((n : ℝ) + 2)) * r ^ (n + 2)
      else r + ∑' n : ℕ, (∏ m ∈ Finset.range (n + 1), |A - ((m : ℝ) - 1) * B|) * r ^ (n + 2) := by
  rfl

/-- Verbatim `P_{A, B, k}(r)` function from `\label{cor-3.1}` (L622). -/
noncomputable def paperCor31Fn (A B K r : ℝ) : ℝ :=
  if B = 0 then ((2 * K / (K + 1)) * (Real.exp (A * r) - 1) + (Real.exp (-A) - 1)) / A
  else if A = 0 then
    (2 * K / (K + 1)) * paperCor31InnerSeries A B r + Real.log (1 - B) / B
  else
    (2 * K / (K + 1)) * paperCor31InnerSeries A B r + ((1 - B) ^ (A / B) - 1) / A

/-- Pointwise formula for `paperCor31Fn`. -/
theorem paperCor31Fn_apply (A B K r : ℝ) :
    paperCor31Fn A B K r =
      if B = 0 then ((2 * K / (K + 1)) * (Real.exp (A * r) - 1) + (Real.exp (-A) - 1)) / A
      else if A = 0 then
        (2 * K / (K + 1)) * paperCor31InnerSeries A B r + Real.log (1 - B) / B
      else
        (2 * K / (K + 1)) * paperCor31InnerSeries A B r + ((1 - B) ^ (A / B) - 1) / A := by
  rfl

private lemma not_summable_of_tail_monotone {a : ℕ → ℝ} (M : ℕ) (hpos : 0 < a M)
    (hstep : ∀ k : ℕ, M ≤ k → a k ≤ a (k + 1)) : ¬ Summable a := by
  have hmono : ∀ n : ℕ, M ≤ n → a M ≤ a n := by
    intro n hn
    induction n with
    | zero =>
      have hM0 : M = 0 := by omega
      subst hM0; exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hn with rfl | hk_gt
      · exact le_rfl
      · have hkM : M ≤ k := Nat.le_of_lt_succ hk_gt
        exact (ih hkM).trans (hstep k hkM)
  intro hs
  have hle : a M ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hs.tendsto_atTop_zero
    (Filter.eventually_ge_atTop M |>.mono hmono)
  linarith

/-- **Erratum 4a (Remark L612 & `\label{cor-3.1}` L622 divergence)**: at the valid Janowski
parameters `A = 1`, `B = -1 / 2` (`-1 ≤ B < A ≤ 1`), both omitted-`1/n!` series in Remark L612
and Corollary 3.1 diverge for every `r > 0`. -/
theorem erratum_rem612_cor31_diverges {r : ℝ} (hr : 0 < r) :
    (-1 : ℝ) ≤ -(1 / 2 : ℝ) ∧ -(1 / 2 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
      ¬ Summable (fun n : ℕ ↦
        (∏ m ∈ Finset.Icc 2 (n + 2), |1 - ((m : ℝ) - 1) * (-(1 / 2 : ℝ))|) * r ^ (n + 2)) ∧
      ¬ Summable (fun n : ℕ ↦
        (∏ m ∈ Finset.range (n + 1), |1 - ((m : ℝ) - 1) * (-(1 / 2 : ℝ))|) * r ^ (n + 2)) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (2 / r)
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · refine not_summable_of_tail_monotone M (mul_pos (Finset.prod_pos fun m hm ↦ ?_)
      (pow_pos hr (M + 2))) fun k hkM ↦ ?_
    · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [abs_pos]; linarith
    · have hprod : ∏ m ∈ Finset.Icc 2 (k + 3), |(1 : ℝ) - ((m : ℝ) - 1) * (-(1 / 2))| =
          (∏ m ∈ Finset.Icc 2 (k + 2), |(1 : ℝ) - ((m : ℝ) - 1) * (-(1 / 2))|) *
            |(1 : ℝ) - (((k + 3 : ℕ) : ℝ) - 1) * (-(1 / 2))| := by
        rw [show k + 3 = (k + 2) + 1 from rfl,
          Finset.prod_Icc_succ_top (by omega : 2 ≤ (k + 2) + 1)]
      have hfac : (1 : ℝ) ≤ |(1 : ℝ) - (((k + 3 : ℕ) : ℝ) - 1) * (-(1 / 2))| * r := by
        have hval : (1 : ℝ) - (((k + 3 : ℕ) : ℝ) - 1) * (-(1 / 2)) = 2 + (k : ℝ) / 2 := by
          push_cast; ring
        rw [hval, abs_of_pos (by positivity)]
        have h1 : 2 ≤ (k : ℝ) * r := (div_le_iff₀ hr).mp (hM.trans (by exact_mod_cast hkM))
        nlinarith
      have ha_nn : 0 ≤ (∏ m ∈ Finset.Icc 2 (k + 2), |(1 : ℝ) - ((m : ℝ) - 1) * (-(1 / 2))|) *
          r ^ (k + 2) :=
        mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (pow_nonneg hr.le _)
      rw [hprod, pow_succ r (k + 2)]
      calc (∏ m ∈ Finset.Icc 2 (k + 2), |(1 : ℝ) - ((m : ℝ) - 1) * (-(1 / 2))|) * r ^ (k + 2)
          ≤ ((∏ m ∈ Finset.Icc 2 (k + 2), |(1 : ℝ) - ((m : ℝ) - 1) * (-(1 / 2))|) * r ^ (k + 2)) *
              (|(1 : ℝ) - (((k + 3 : ℕ) : ℝ) - 1) * (-(1 / 2))| * r) :=
            le_mul_of_one_le_right ha_nn hfac
        _ = _ := by ring
  · refine not_summable_of_tail_monotone M (mul_pos (Finset.prod_pos fun m _ ↦ ?_)
      (pow_pos hr (M + 2))) fun k hkM ↦ ?_
    · have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [abs_pos]; linarith
    · have hprod : ∏ m ∈ Finset.range (k + 2), |(1 : ℝ) - ((m : ℝ) - 1) * (-(1 / 2))| =
          (∏ m ∈ Finset.range (k + 1), |(1 : ℝ) - ((m : ℝ) - 1) * (-(1 / 2))|) *
            |(1 : ℝ) - (((k + 1 : ℕ) : ℝ) - 1) * (-(1 / 2))| :=
        Finset.prod_range_succ _ (k + 1)
      have hfac : (1 : ℝ) ≤ |(1 : ℝ) - (((k + 1 : ℕ) : ℝ) - 1) * (-(1 / 2))| * r := by
        have hval : (1 : ℝ) - (((k + 1 : ℕ) : ℝ) - 1) * (-(1 / 2)) = 1 + (k : ℝ) / 2 := by
          push_cast; ring
        rw [hval, abs_of_pos (by positivity)]
        have h1 : 2 ≤ (k : ℝ) * r := (div_le_iff₀ hr).mp (hM.trans (by exact_mod_cast hkM))
        nlinarith
      have hb_nn : 0 ≤ (∏ m ∈ Finset.range (k + 1), |(1 : ℝ) - ((m : ℝ) - 1) * (-(1 / 2))|) *
          r ^ (k + 2) :=
        mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (pow_nonneg hr.le _)
      rw [hprod, pow_succ r (k + 2)]
      calc (∏ m ∈ Finset.range (k + 1), |(1 : ℝ) - ((m : ℝ) - 1) * (-(1 / 2))|) * r ^ (k + 2)
          ≤ ((∏ m ∈ Finset.range (k + 1), |(1 : ℝ) - ((m : ℝ) - 1) * (-(1 / 2))|) * r ^ (k + 2)) *
              (|(1 : ℝ) - (((k + 1 : ℕ) : ℝ) - 1) * (-(1 / 2))| * r) :=
            le_mul_of_one_le_right hb_nn hfac
        _ = _ := by ring

private lemma paperCor31Fn_one_half_three_eq (r : ℝ) :
    paperCor31Fn 1 (1 / 2) 3 r =
      (3 / 2 : ℝ) * (r + (3 / 2) * r ^ 2 + (3 / 2) * r ^ 3 + (3 / 4) * r ^ 4) - 3 / 4 := by
  have hvan : ∀ n : ℕ, n ∉ Finset.range 3 →
      (∏ m ∈ Finset.range (n + 1), |(1 : ℝ) - ((m : ℝ) - 1) * (1 / 2)|) * r ^ (n + 2) = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hzero : ∏ m ∈ Finset.range (n + 1), |(1 : ℝ) - ((m : ℝ) - 1) * (1 / 2)| = 0 :=
      Finset.prod_eq_zero (i := 3) (Finset.mem_range.mpr (by omega)) (by norm_num)
    rw [hzero, zero_mul]
  have hts : (∑' n : ℕ,
      (∏ m ∈ Finset.range (n + 1), |(1 : ℝ) - ((m : ℝ) - 1) * (1 / 2)|) * r ^ (n + 2)) =
      (3 / 2 : ℝ) * r ^ 2 + (3 / 2) * r ^ 3 + (3 / 4) * r ^ 4 := by
    rw [tsum_eq_sum hvan, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Finset.prod_range_succ, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    norm_num
  have h12 : (1 - (1 / 2 : ℝ)) ^ ((1 : ℝ) / (1 / 2)) = 1 / 4 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) / (1 / 2) = 2 by norm_num,
      Real.rpow_two]
    norm_num
  rw [paperCor31Fn_apply, paperCor31InnerSeries_apply]
  simp only [show (1 / 2 : ℝ) ≠ 0 by norm_num, show (1 : ℝ) ≠ 0 by norm_num, ↓reduceIte, hts, h12]
  ring

/-- **Erratum 4b (`\label{cor-3.1}` L622 spurious sub-`1/3` root at `A = 1, B = 1 / 2, K = 3`)**:
at `A = 1`, `B = 1 / 2`, `K = 3`, the literal `paperCor31Fn 1 (1 / 2) 3` evaluates to `7 / 72 > 0`
at `r = 1 / 3` and thus admits a root `r₀ ∈ (0, 1 / 3)`, whereas the true harmonic Bohr inequality
for all `h ∈ IsMaMindaConvex (janowskiPhi 1 (1 / 2))` holds strictly throughout `[0, 1 / 3]`
(`≤ 13 / 24 < 3 / 4`). -/
theorem erratum_cor31_wrong_root_at_half :
    (-1 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
      paperCor31Fn 1 (1 / 2) 3 0 = -(3 / 4) ∧
      paperCor31Fn 1 (1 / 2) 3 (1 / 3) = 7 / 72 ∧
      (∃ r₀ ∈ Set.Ioo (0 : ℝ) (1 / 3), paperCor31Fn 1 (1 / 2) 3 r₀ = 0) ∧
      negOneExtremalLimit (maMindaConvexExtremal (janowskiPhi 1 (1 / 2))) = 3 / 4 ∧
      (∀ {h f g : ℂ → ℂ},
        IsMaMindaConvex (janowskiPhi 1 (1 / 2)) h → IsSubordinate f h →
        DifferentiableOn ℂ f (Metric.ball 0 1) → DifferentiableOn ℂ g (Metric.ball 0 1) →
        IsQuasiregularHarmonicOn 3 (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1) →
        ∀ r ∈ Set.Icc (0 : ℝ) (1 / 3),
          harmonicBohrSum f g r ≤ 13 / 24 ∧ (13 / 24 : ℝ) < 3 / 4 ∧
          3 / 4 ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) ∧
          harmonicBohrSum f g r < Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1))) ∧
      (let k := maMindaConvexExtremal (janowskiPhi 1 (1 / 2))
       let g₀ : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * k z
       let F₀ : ℂ → ℂ := fun z ↦ k z + starRingEnd ℂ (g₀ z)
       IsMaMindaConvex (janowskiPhi 1 (1 / 2)) k ∧ IsSubordinate k k ∧
         DifferentiableOn ℂ k (Metric.ball 0 1) ∧ DifferentiableOn ℂ g₀ (Metric.ball 0 1) ∧
         IsQuasiconformalHarmonicOn 3 F₀ (Metric.ball 0 1) (F₀ '' Metric.ball 0 1) ∧
         harmonicBohrSum k g₀ (1 / 3) = 13 / 24 ∧
         Metric.infDist (k 0) (frontier (k '' Metric.ball 0 1)) = 3 / 4 ∧
         harmonicBohrSum k g₀ (1 / 3) <
           Metric.infDist (k 0) (frontier (k '' Metric.ball 0 1))) := by
  have hΦ := isMaMindaFunction_janowskiPhi (A := 1) (B := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  have h0 : paperCor31Fn 1 (1 / 2) 3 0 = -(3 / 4) := by
    rw [paperCor31Fn_one_half_three_eq]; norm_num
  have hthird : paperCor31Fn 1 (1 / 2) 3 (1 / 3) = 7 / 72 := by
    rw [paperCor31Fn_one_half_three_eq]; norm_num
  have hex_root : ∃ r₀ ∈ Set.Ioo (0 : ℝ) (1 / 3), paperCor31Fn 1 (1 / 2) 3 r₀ = 0 := by
    have hcont : ContinuousOn (paperCor31Fn 1 (1 / 2) 3) (Set.Icc 0 (1 / 3)) :=
      (by fun_prop : Continuous fun r : ℝ ↦
        (3 / 2 : ℝ) * (r + (3 / 2) * r ^ 2 + (3 / 2) * r ^ 3 + (3 / 4) * r ^ 4) - 3 / 4
        ).continuousOn.congr fun r _ ↦ paperCor31Fn_one_half_three_eq r
    obtain ⟨r₀, hr₀_Icc, hr₀_eq⟩ := intermediate_value_Icc (by norm_num) hcont
      (by rw [h0, hthird]; norm_num : (0 : ℝ) ∈ Set.Icc _ _)
    exact ⟨r₀, ⟨lt_of_le_of_ne hr₀_Icc.1 fun he ↦ by rw [← he, h0] at hr₀_eq; norm_num at hr₀_eq,
      lt_of_le_of_ne hr₀_Icc.2 fun he ↦ by rw [he, hthird] at hr₀_eq; norm_num at hr₀_eq⟩, hr₀_eq⟩
  have hlim : negOneExtremalLimit (maMindaConvexExtremal (janowskiPhi 1 (1 / 2))) = 3 / 4 := by
    rw [negOneExtremalLimit_maMindaConvexExtremal_janowskiPhi (by norm_num) (by norm_num)
      (by norm_num)]
    simp only [show (1 / 2 : ℝ) ≠ 0 by norm_num, show (1 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) / (1 / 2) = 2 by norm_num,
      Real.rpow_two]
    norm_num
  have hbohr_ext : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      bohrTailSum (maMindaConvexExtremal (janowskiPhi 1 (1 / 2))) 1 r = r + r ^ 2 / 4 := by
    intro r hr
    rw [bohrTailSum_maMindaConvexExtremal_janowskiPhi (by norm_num) (by norm_num) (by norm_num) hr]
    simp only [show (1 / 2 : ℝ) ≠ 0 by norm_num, show (1 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
    have hvan : ∀ n : ℕ, n ≠ 0 →
        ((∏ m ∈ Finset.Icc 2 (n + 2), |(1 : ℝ) - ((m : ℝ) - 1) * (1 / 2)|) /
          ((n + 2).factorial : ℝ)) * r ^ (n + 2) = 0 := fun n hn ↦ by
      have hzero : ∏ m ∈ Finset.Icc 2 (n + 2), |(1 : ℝ) - ((m : ℝ) - 1) * (1 / 2)| = 0 :=
        Finset.prod_eq_zero (i := 3) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by norm_num)
      rw [hzero, zero_div, zero_mul]
    rw [tsum_eq_single 0 hvan]
    norm_num [Finset.Icc_self, Nat.factorial]
    ring
  have hbound : ∀ {h f g : ℂ → ℂ},
      IsMaMindaConvex (janowskiPhi 1 (1 / 2)) h → IsSubordinate f h →
      DifferentiableOn ℂ f (Metric.ball 0 1) → DifferentiableOn ℂ g (Metric.ball 0 1) →
      IsQuasiregularHarmonicOn 3 (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1) →
      ∀ r ∈ Set.Icc (0 : ℝ) (1 / 3),
        harmonicBohrSum f g r ≤ 13 / 24 ∧ (13 / 24 : ℝ) < 3 / 4 ∧
        3 / 4 ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) ∧
        harmonicBohrSum f g r < Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) := by
    intro h f g hh hsub hf_diff hg_diff hqc r hr
    have hhar := harmonicBohrSum_le_of_isQuasiregularHarmonicOn one_pos hqc hf_diff hg_diff
      hr.1 (by linarith [hr.2])
    have htail_le : bohrTailSum f 1 r ≤ 13 / 36 := by
      have h1 := hsub.bohrTailSum_one_le hf_diff hh.isNormalizedAnalytic.differentiableOn hr
      have h2 := hh.bohrTailSum_one_le_maMindaConvexExtremal hΦ hr
      rw [hbohr_ext r ⟨hr.1, by linarith [hr.2]⟩] at h2
      nlinarith [hr.1, hr.2]
    have hhar_le : harmonicBohrSum f g r ≤ 13 / 24 := by
      calc harmonicBohrSum f g r ≤ (2 * 3 / (3 + 1)) * bohrTailSum f 1 r := hhar
        _ ≤ (2 * 3 / (3 + 1)) * (13 / 36) := by nlinarith
        _ = 13 / 24 := by norm_num
    have hinf_ge : 3 / 4 ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) :=
      hlim ▸ hh.negOneExtremalLimit_le_infDist_frontier hΦ
    exact ⟨hhar_le, by norm_num, hinf_ge, hhar_le.trans_lt (by linarith)⟩
  refine ⟨by norm_num, by norm_num, by norm_num, h0, hthird, hex_root, hlim, hbound, ?_⟩
  dsimp only
  let k := maMindaConvexExtremal (janowskiPhi 1 (1 / 2))
  let g₀ : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * k z
  let F₀ : ℂ → ℂ := fun z ↦ k z + starRingEnd ℂ (g₀ z)
  have hk_conv : IsMaMindaConvex (janowskiPhi 1 (1 / 2)) k :=
    hΦ.isMaMindaConvex_maMindaConvexExtremal
  have hk_diff : DifferentiableOn ℂ k (Metric.ball 0 1) :=
    hk_conv.isNormalizedAnalytic.differentiableOn
  have hg₀_diff : DifferentiableOn ℂ g₀ (Metric.ball 0 1) := hk_diff.const_mul (1 / 2 : ℂ)
  have hqc₀ : IsQuasiconformalHarmonicOn 3 F₀ (Metric.ball 0 1) (F₀ '' Metric.ball 0 1) := by
    have hc3 : ((((3 - 1 : ℝ) / (3 + 1)) : ℝ) : ℂ) * 1 = (1 / 2 : ℂ) := by norm_num
    simpa only [hc3] using isQuasiconformalHarmonicOn_add_conj_smul isOpen_ball hk_diff
      hΦ.isSchlicht_maMindaConvexExtremal.injOn (K := 3) (by norm_num) (lam := 1) norm_one
  have hsum₀ : harmonicBohrSum k g₀ (1 / 3) = 13 / 24 := by
    rw [harmonicBohrSum_apply, bohrTailSum_const_mul one_pos hk_diff 1 (1 / 3),
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, hbohr_ext (1 / 3) (by norm_num)]
    norm_num
  have hinf₀ : Metric.infDist (k 0) (frontier (k '' Metric.ball 0 1)) = 3 / 4 := by
    rw [hΦ.infDist_frontier_maMindaConvexExtremal, hlim]
  refine ⟨hk_conv, IsSubordinate.refl k, hk_diff, hg₀_diff, hqc₀, hsum₀, hinf₀, ?_⟩
  rw [hsum₀, hinf₀]
  norm_num

end Erratum4

/-! ### Erratum 5: Koebe misprint (Rem L665) and literal RHS non-sharpness -/

section Erratum5

private lemma one_sub_ne_zero_of_mem_ball_err {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ≠ 0 := fun h ↦ by
  have h1 : z = 1 := (sub_eq_zero.mp h).symm
  rw [h1, mem_ball_zero_iff, norm_one] at hz
  exact lt_irrefl _ hz

/-- **Erratum 5a (Remark L665)**: the Koebe function `koebeFun z = z / (1 - z) ^ 2` cited as
`k_φ` in Remark L665 is not convex (`(1 + z * f''(z) / f'(z)).re = -1 < 0` at `z = -1 / 2`),
whereas the true `maMindaConvexExtremal cayleyCaratheodoryKernel` agrees on `Metric.ball 0 1` with
`fun z ↦ z / (1 - z)` (which lies in `IsMaMindaConvex cayleyCaratheodoryKernel` and
`IsConvexAnalytic`). -/
theorem erratum_rem665_koebe_not_convex :
    ¬ IsConvexAnalytic koebeFun ∧
      (1 + (-1 / 2 : ℂ) * deriv (deriv koebeFun) (-1 / 2) / deriv koebeFun (-1 / 2)).re = -1 ∧
      Set.EqOn (maMindaConvexExtremal cayleyCaratheodoryKernel)
        (fun z : ℂ ↦ z / (1 - z)) (Metric.ball 0 1) ∧
      IsMaMindaConvex cayleyCaratheodoryKernel (fun z : ℂ ↦ z / (1 - z)) ∧
      IsConvexAnalytic (fun z : ℂ ↦ z / (1 - z)) := by
  have hd1_eq : Set.EqOn (deriv koebeFun) (fun z : ℂ ↦ (1 + z) / (1 - z) ^ 3)
      (Metric.ball 0 1) := fun z hz ↦ by
    have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball_err hz
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)
    have hden : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 2) (-2 * (1 - z)) z := by
      simpa [mul_comm, mul_assoc] using hsub.fun_pow 2
    have hq := (hasDerivAt_id z).fun_div hden (pow_ne_zero 2 h1z)
    have hkoebe : HasDerivAt koebeFun ((1 + z) / (1 - z) ^ 3) z := by
      refine (hq.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        simp only [koebeFun_apply, id_eq])).congr_deriv ?_
      dsimp only [id_eq]; field_simp [h1z]; ring
    exact hkoebe.deriv
  have hmhalf_mem : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have hd1_val : deriv koebeFun (-1 / 2 : ℂ) = (4 / 27 : ℂ) := by
    rw [hd1_eq hmhalf_mem]; norm_num
  have hd2_val : deriv (deriv koebeFun) (-1 / 2 : ℂ) = (16 / 27 : ℂ) := by
    have hev : deriv koebeFun =ᶠ[𝓝 (-1 / 2 : ℂ)] fun z : ℂ ↦ (1 + z) / (1 - z) ^ 3 :=
      hd1_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hmhalf_mem)
    have hnum : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 (-1 / 2 : ℂ) := by
      simpa using (hasDerivAt_const (-1 / 2 : ℂ) (1 : ℂ)).fun_add (hasDerivAt_id (-1 / 2 : ℂ))
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) (-1 / 2 : ℂ) := by
      simpa using (hasDerivAt_const (-1 / 2 : ℂ) (1 : ℂ)).fun_sub (hasDerivAt_id (-1 / 2 : ℂ))
    have hden : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 3) (-3 * (1 - (-1 / 2 : ℂ)) ^ 2)
        (-1 / 2 : ℂ) := by
      simpa [mul_comm, mul_assoc] using hsub.fun_pow 3
    have hq := hnum.fun_div hden (pow_ne_zero 3 (by norm_num : 1 - (-1 / 2 : ℂ) ≠ 0))
    rw [hev.deriv_eq, hq.deriv]
    norm_num
  have hre_neg :
      (1 + (-1 / 2 : ℂ) * deriv (deriv koebeFun) (-1 / 2) / deriv koebeFun (-1 / 2)).re = -1 := by
    rw [hd1_val, hd2_val]; norm_num
  have hnot_conv : ¬ IsConvexAnalytic koebeFun := fun hc ↦ by
    have hpos := (isConvexAnalytic_iff.mp hc).2.2 (-1 / 2) hmhalf_mem
    linarith
  have hma : IsMaMindaConvex cayleyCaratheodoryKernel (fun z : ℂ ↦ z / (1 - z)) :=
    isMaMindaFunction_cayleyCaratheodoryKernel.isMaMindaConvex_maMindaConvexExtremal.congr
      eqOn_maMindaConvexExtremal_cayleyCaratheodoryKernel
  exact ⟨hnot_conv, hre_neg, eqOn_maMindaConvexExtremal_cayleyCaratheodoryKernel, hma,
    isMaMindaConvex_cayleyCaratheodoryKernel_iff.mp hma⟩

/-- **Erratum 5b (`\label{cor-3.3}` L673 literal RHS non-sharpness)**:
the Cayley–Carathéodory boundary distance `Metric.infDist (cayleyCaratheodoryKernel 0)
(frontier (cayleyCaratheodoryKernel '' Metric.ball 0 1))` equals `1`, whereas for `K = 3` at
`r = 1 / 3 > (3 + 1) / (5 * 3 + 1) = 1 / 4`, every harmonic mapping `f + conj g` with
`f ≺ h ∈ IsConvexAnalytic` satisfies `harmonicBohrSum f g (1 / 3) ≤ 3 / 4 < 1` (showing that
`(K + 1) / (5K + 1)` is sharp only for the intended RHS `d(h(0), ∂h(𝔻)) = 1 / 2`, not for the
misprinted literal RHS `d(φ(0), ∂φ(𝔻)) = 1`). -/
theorem erratum_cor33_literal_rhs_not_sharp :
    Metric.infDist (cayleyCaratheodoryKernel 0)
        (frontier (cayleyCaratheodoryKernel '' Metric.ball 0 1)) = 1 ∧
      (∀ {h f g : ℂ → ℂ},
        IsConvexAnalytic h → IsSubordinate f h →
        DifferentiableOn ℂ f (Metric.ball 0 1) → DifferentiableOn ℂ g (Metric.ball 0 1) →
        IsQuasiregularHarmonicOn 3 (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1) →
        harmonicBohrSum f g (1 / 3) ≤ 3 / 4 ∧ (3 / 4 : ℝ) < 1 ∧
        harmonicBohrSum f g (1 / 3) < Metric.infDist (cayleyCaratheodoryKernel 0)
          (frontier (cayleyCaratheodoryKernel '' Metric.ball 0 1))) ∧
      (let h₀ : ℂ → ℂ := fun z ↦ z / (1 - z)
       let g₀ : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * h₀ z
       let F₀ : ℂ → ℂ := fun z ↦ h₀ z + starRingEnd ℂ (g₀ z)
       IsConvexAnalytic h₀ ∧ IsSubordinate h₀ h₀ ∧
         DifferentiableOn ℂ h₀ (Metric.ball 0 1) ∧ DifferentiableOn ℂ g₀ (Metric.ball 0 1) ∧
         IsQuasiconformalHarmonicOn 3 F₀ (Metric.ball 0 1) (F₀ '' Metric.ball 0 1) ∧
         ((3 + 1 : ℝ) / (5 * 3 + 1) = 1 / 4) ∧ ((1 / 4 : ℝ) < 1 / 3) ∧
         harmonicBohrSum h₀ g₀ (1 / 3) = 3 / 4 ∧
         Metric.infDist (h₀ 0) (frontier (h₀ '' Metric.ball 0 1)) = 1 / 2 ∧
         Metric.infDist (h₀ 0) (frontier (h₀ '' Metric.ball 0 1)) <
           harmonicBohrSum h₀ g₀ (1 / 3) ∧
         harmonicBohrSum h₀ g₀ (1 / 3) < Metric.infDist (cayleyCaratheodoryKernel 0)
           (frontier (cayleyCaratheodoryKernel '' Metric.ball 0 1))) := by
  have himg_eq : cayleyCaratheodoryKernel '' Metric.ball 0 1 = {w : ℂ | 0 < w.re} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz
    · intro hw
      have hw_re : 0 < w.re := hw
      have hw1_ne : w + 1 ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h
        simp only [add_re, one_re, zero_re] at this
        linarith
      let z : ℂ := (w - 1) / (w + 1)
      have hnorm_lt : ‖z‖ < 1 := by
        rw [show z = (w - 1) / (w + 1) from rfl, norm_div, div_lt_one (norm_pos_iff.mpr hw1_ne),
          ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
        simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im, add_zero]
        nlinarith
      refine ⟨z, mem_ball_zero_iff.mpr hnorm_lt, ?_⟩
      rw [cayleyCaratheodoryKernel_apply]
      dsimp only [z]
      field_simp [hw1_ne]
      ring
  have hinf_cayley : Metric.infDist (cayleyCaratheodoryKernel 0)
      (frontier (cayleyCaratheodoryKernel '' Metric.ball 0 1)) = 1 := by
    have h0_mem : cayleyCaratheodoryKernel 0 ∈ cayleyCaratheodoryKernel '' Metric.ball 0 1 :=
      ⟨0, mem_ball_self one_pos, rfl⟩
    rw [EuclideanGeometry.infDist_frontier_eq_infDist_compl h0_mem, himg_eq,
      cayleyCaratheodoryKernel_zero]
    refine le_antisymm ?_ ?_
    · have hle := Metric.infDist_le_dist_of_mem (x := (1 : ℂ)) (y := (0 : ℂ))
        (s := {w : ℂ | 0 < w.re}ᶜ) (by simp)
      simpa only [dist_zero_right, norm_one] using hle
    · refine (Metric.le_infDist ⟨0, by simp⟩).mpr fun w hw ↦ ?_
      have hw_le : w.re ≤ 0 := by simpa using hw
      have hre_le : 1 ≤ (1 - w).re := by simp only [sub_re, one_re]; linarith
      rw [Complex.dist_eq]
      exact hre_le.trans (Complex.re_le_norm (1 - w))
  have hbound : ∀ {h f g : ℂ → ℂ},
      IsConvexAnalytic h → IsSubordinate f h →
      DifferentiableOn ℂ f (Metric.ball 0 1) → DifferentiableOn ℂ g (Metric.ball 0 1) →
      IsQuasiregularHarmonicOn 3 (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1) →
      harmonicBohrSum f g (1 / 3) ≤ 3 / 4 ∧ (3 / 4 : ℝ) < 1 ∧
      harmonicBohrSum f g (1 / 3) < Metric.infDist (cayleyCaratheodoryKernel 0)
        (frontier (cayleyCaratheodoryKernel '' Metric.ball 0 1)) := by
    intro h f g hh hsub hf_diff hg_diff hqc
    have hhar := harmonicBohrSum_le_of_isQuasiregularHarmonicOn one_pos hqc hf_diff hg_diff
      (r := 1 / 3) (by norm_num) (by norm_num)
    have hf_le_h := hsub.bohrTailSum_one_le hf_diff hh.isNormalizedAnalytic.differentiableOn
      (r := 1 / 3) (by norm_num)
    have hh_le_ext := (isMaMindaConvex_cayleyCaratheodoryKernel_iff.mpr
      hh).bohrTailSum_one_le_maMindaConvexExtremal isMaMindaFunction_cayleyCaratheodoryKernel
      (r := 1 / 3) (by norm_num)
    have hext_eq : bohrTailSum (maMindaConvexExtremal cayleyCaratheodoryKernel) 1 (1 / 3) =
        1 / 2 := by
      rw [bohrTailSum_maMindaConvexExtremal_cayleyCaratheodoryKernel (by norm_num)]; norm_num
    have hle34 : harmonicBohrSum f g (1 / 3) ≤ 3 / 4 := by
      have := hf_le_h.trans (hh_le_ext.trans hext_eq.le)
      nlinarith
    exact ⟨hle34, by norm_num, hle34.trans_lt (by rw [hinf_cayley]; norm_num)⟩
  refine ⟨hinf_cayley, hbound, ?_⟩
  dsimp only
  let h₀ : ℂ → ℂ := fun z ↦ z / (1 - z)
  let g₀ : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * h₀ z
  let F₀ : ℂ → ℂ := fun z ↦ h₀ z + starRingEnd ℂ (g₀ z)
  have heq_ext := eqOn_maMindaConvexExtremal_cayleyCaratheodoryKernel
  have hh₀_ma : IsMaMindaConvex cayleyCaratheodoryKernel h₀ :=
    isMaMindaFunction_cayleyCaratheodoryKernel.isMaMindaConvex_maMindaConvexExtremal.congr heq_ext
  have hh₀_conv : IsConvexAnalytic h₀ := isMaMindaConvex_cayleyCaratheodoryKernel_iff.mp hh₀_ma
  have hh₀_diff : DifferentiableOn ℂ h₀ (Metric.ball 0 1) :=
    hh₀_conv.isNormalizedAnalytic.differentiableOn
  have hg₀_diff : DifferentiableOn ℂ g₀ (Metric.ball 0 1) := hh₀_diff.const_mul (1 / 2 : ℂ)
  have hqc₀ : IsQuasiconformalHarmonicOn 3 F₀ (Metric.ball 0 1) (F₀ '' Metric.ball 0 1) := by
    have hc3 : ((((3 - 1 : ℝ) / (3 + 1)) : ℝ) : ℂ) * 1 = (1 / 2 : ℂ) := by norm_num
    simpa only [hc3] using isQuasiconformalHarmonicOn_add_conj_smul isOpen_ball hh₀_diff
      hh₀_conv.isSchlicht.injOn (K := 3) (by norm_num) (lam := 1) norm_one
  have hbohr_h₀ : bohrTailSum h₀ 1 (1 / 3) = 1 / 2 := by
    have hcongr : bohrTailSum (maMindaConvexExtremal cayleyCaratheodoryKernel) 1 (1 / 3) =
        bohrTailSum h₀ 1 (1 / 3) := by
      rw [bohrTailSum_apply, bohrTailSum_apply]
      refine tsum_congr fun n ↦ ?_
      have hev := heq_ext.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      dsimp only [h₀]
      simp only [taylorCoeffZero_def, hev.iteratedDeriv_eq]
    rw [← hcongr, bohrTailSum_maMindaConvexExtremal_cayleyCaratheodoryKernel (by norm_num)]
    norm_num
  have hsum₀ : harmonicBohrSum h₀ g₀ (1 / 3) = 3 / 4 := by
    rw [harmonicBohrSum_apply, bohrTailSum_const_mul one_pos hh₀_diff 1 (1 / 3),
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, hbohr_h₀]
    norm_num
  have hinf_h₀ : Metric.infDist (h₀ 0) (frontier (h₀ '' Metric.ball 0 1)) = 1 / 2 := by
    have himg : h₀ '' Metric.ball 0 1 =
        maMindaConvexExtremal cayleyCaratheodoryKernel '' Metric.ball 0 1 := by
      ext y
      exact ⟨fun ⟨z, hz, hy⟩ ↦ ⟨z, hz, (heq_ext hz).trans hy⟩,
        fun ⟨z, hz, hy⟩ ↦ ⟨z, hz, (heq_ext hz).symm.trans hy⟩⟩
    rw [himg, show h₀ 0 = maMindaConvexExtremal cayleyCaratheodoryKernel 0 from
        (heq_ext (mem_ball_self one_pos)).symm,
      isMaMindaFunction_cayleyCaratheodoryKernel.infDist_frontier_maMindaConvexExtremal,
      negOneExtremalLimit_maMindaConvexExtremal_cayleyCaratheodoryKernel]
  refine ⟨hh₀_conv, IsSubordinate.refl h₀, hh₀_diff, hg₀_diff, hqc₀, by norm_num, by norm_num,
    hsum₀, hinf_h₀, ?_, ?_⟩
  · rw [hinf_h₀, hsum₀]; norm_num
  · rw [hsum₀, hinf_cayley]; norm_num

end Erratum5

end Papers.arxiv_2508_00012
