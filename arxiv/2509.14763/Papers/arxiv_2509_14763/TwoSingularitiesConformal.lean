module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14763.TwoSingularitiesTrajectory

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Holomorphic Regularity and Uniform Bounds of `tsInvSingulant` (`arXiv:2509.14763`, Section 5)

Establishes complex analyticity, exact derivative `X'(z) = -D(X(z)) / S(X(z))`, uniform global
bounds `‖X(z)‖ ≤ tsMaxX b c`, `tsMinD b c ≤ ‖D(X(z))‖`, `c_Xz * ‖z‖ ≤ ‖X(z)‖`, and quadratic
branch-point expansions at `X_+` and `X_-` for `tsInvSingulant b c` on `pacManDomain`.
-/

public section

noncomputable section

open Complex Filter Function Metric MeasureTheory Set Topology
open scoped Interval NNReal Real

namespace Papers.arxiv_2509_14763

theorem pacManDomain_mono {χ₀ : ℂ} {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    pacManDomain χ₀ δ₁ ⊆ pacManDomain χ₀ δ₂ := by
  intro z hz
  rw [pacManDomain_def] at hz ⊢
  refine ⟨Metric.ball_subset_ball ?_ hz.1, hz.2⟩
  nlinarith [norm_nonneg χ₀]

/-! ### Gronwall continuity, analyticity, and `HasDerivAt` of `tsInvSingulant` -/

theorem continuousAt_tsInvSingulant_and_logLift {b c : ℝ} {z₀ : ℂ}
    (hb : 0 < b) (hc : 0 < c)
    (hz₀ : z₀ ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c)) :
    ContinuousAt (tsInvSingulant b c) z₀ ∧ ContinuousAt (tsLogLift b c) z₀ := by
  have hχ_ne : tsSingulant₀ b c ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_pacManDomain hχ_ne (tsPacManDelta b c)) z₀ hz₀
  set d₀ : ℝ := min ((3 / 8) * ‖tsSingulant₀ b c‖) (η / 4)
  have hd₀_pos : 0 < d₀ :=
    lt_min (mul_pos (by norm_num) (norm_pos_iff.mpr hχ_ne)) (by linarith)
  set ρ : ℝ := tsBranchExclRadius b c d₀
  have hρ_pos : 0 < ρ := tsBranchExclRadius_pos hb hc hd₀_pos
  set r : ℝ := min (ρ / 2) (Real.sqrt (b ^ 2 + c ^ 2) / 2)
  have hr_pos : 0 < r :=
    lt_min (half_pos hρ_pos) (half_pos (Real.sqrt_pos.mpr (by positivity)))
  have hr_le_ρ : r ≤ ρ := (min_le_left _ _).trans (half_le_self hρ_pos.le)
  have h_ball_trunc : ∀ z ∈ Metric.ball z₀ (η / 2),
      (∀ s ∈ Icc (0 : ℝ) 1,
        r ≤ ‖tsGamma b c z s - tsBranchPlus b c‖ ∧ r ≤ ‖tsGamma b c z s - tsBranchMinus b c‖) ∧
      ContinuousOn (tsGamma b c z) (Icc 0 1) ∧
      ∀ s ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt (tsGamma b c z) (tsTruncField b c z r (tsGamma b c z s)) (Ici s) s := by
    intro z hz_b
    have hz_mem : z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c) :=
      hball (Metric.ball_subset_ball (by linarith) hz_b)
    obtain ⟨h0, hSne, hderiv⟩ := tsGamma_spec hb hc hz_mem
    have hinv := ts_ode_invariants_on_Icc hc zero_lt_one h0 hSne hderiv
    have hdist : ∀ s ∈ Icc (0 : ℝ) 1,
        r ≤ ‖tsGamma b c z s - tsBranchPlus b c‖ ∧
        r ≤ ‖tsGamma b c z s - tsBranchMinus b c‖ := by
      intro s hs
      obtain ⟨hp_sep, hm_sep⟩ := pacMan_ball_segment_sep (tsPacManDelta_le_eighth b c) hη
        hball hz_b hs.1 hs.2
      obtain ⟨hDs, hchis⟩ := hinv s hs
      have hz_ball : ‖z‖ < ‖tsSingulant₀ b c‖ * (1 + 2 * tsPacManDelta b c) := by
        have hm := hz_mem; rw [pacManDomain_def] at hm; exact mem_ball_zero_iff.mp hm.1
      obtain ⟨hgp, hgm⟩ := ts_invariant_branch_dist_ge hb hc hd₀_pos hs.1 hs.2
        hz_ball hp_sep hm_sep hDs hchis
      exact ⟨hr_le_ρ.trans hgp, hr_le_ρ.trans hgm⟩
    refine ⟨hdist, fun s hs ↦ (hderiv s hs).continuousWithinAt, fun s hs ↦ ?_⟩
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    have hd_ico : HasDerivWithinAt (tsGamma b c z)
        (-z * (tsD b c (tsGamma b c z s) / tsS b c (tsGamma b c z s))) (Ico s 1) s :=
      (hderiv s hs_icc).mono (fun x hx ↦ ⟨hs.1.trans hx.1, hx.2.le⟩)
    have hnhds : Ico s 1 ∈ 𝓝[Ici s] s :=
      mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, hs.2, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
    have hd_ici := hd_ico.mono_of_mem_nhdsWithin hnhds
    rwa [← tsTruncField_eq_exact hr_pos (hdist s hs_icc).1 (hdist s hs_icc).2] at hd_ici
  set K₀ : ℝ≥0 := ⟨3 * ‖z₀‖ * Real.sqrt (b ^ 2 + c ^ 2) / r ^ 2, by positivity⟩
  set M₁ : ℝ := Real.sqrt (b ^ 2 + c ^ 2) / r
  have hM₁_pos : 0 < M₁ := by dsimp only [M₁]; positivity
  have h_gronwall : ∀ z ∈ Metric.ball z₀ (η / 2), ∀ s ∈ Icc (0 : ℝ) 1,
      ‖tsGamma b c z s - tsGamma b c z₀ s‖ ≤
        gronwallBound 0 K₀ (‖z - z₀‖ * M₁) 1 := by
    intro z hz_b s hs
    have hz_mem : z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c) :=
      hball (Metric.ball_subset_ball (by linarith) hz_b)
    obtain ⟨_, hc_z, hd_z⟩ := h_ball_trunc z hz_b
    obtain ⟨_, hc_z0, hd_z0⟩ := h_ball_trunc z₀ (Metric.mem_ball_self (half_pos hη))
    have hf_err : ∀ t ∈ Ico (0 : ℝ) 1,
        dist (tsTruncField b c z r (tsGamma b c z t))
          (tsTruncField b c z₀ r (tsGamma b c z t)) ≤ ‖z - z₀‖ * M₁ := by
      intro t _
      rw [dist_eq_norm]
      have hdiff : tsTruncField b c z r (tsGamma b c z t) -
          tsTruncField b c z₀ r (tsGamma b c z t) =
          tsTruncField b c (z - z₀) r (tsGamma b c z t) := by
        simp only [tsTruncField_def]; ring
      rw [hdiff]
      exact (norm_tsTruncField_le hr_pos (z - z₀) _).trans_eq (by dsimp only [M₁]; ring)
    have hg_err : ∀ t ∈ Ico (0 : ℝ) 1,
        dist (tsTruncField b c z₀ r (tsGamma b c z₀ t))
          (tsTruncField b c z₀ r (tsGamma b c z₀ t)) ≤ 0 := by intros; rw [dist_self]
    have ha0 : dist (tsGamma b c z 0) (tsGamma b c z₀ 0) ≤ 0 := by
      rw [(tsGamma_spec hb hc hz_mem).1, (tsGamma_spec hb hc hz₀).1, dist_self]
    have hgb := dist_le_of_approx_trajectories_ODE
      (fun _ ↦ lipschitzWith_tsTruncField hr_pos z₀)
      hc_z hd_z hf_err hc_z0 hd_z0 hg_err ha0 s hs
    rw [add_zero, sub_zero, dist_eq_norm] at hgb
    exact hgb.trans (gronwallBound_mono le_rfl (by positivity) K₀.2 hs.2)
  have hgb_lim : Tendsto (fun z : ℂ ↦ gronwallBound 0 K₀ (‖z - z₀‖ * M₁) 1) (𝓝 z₀) (𝓝 0) := by
    have h0 : gronwallBound 0 (K₀ : ℝ) 0 1 = 0 := gronwallBound_ε0_δ0 K₀ 1
    conv_rhs => rw [← h0]
    have hinner : Tendsto (fun z : ℂ ↦ ‖z - z₀‖ * M₁) (𝓝 z₀) (𝓝 0) := by
      have hc : Continuous fun z : ℂ ↦ ‖z - z₀‖ * M₁ :=
        (continuous_norm.comp (continuous_id.sub (continuous_const (y := z₀)))).mul
          (continuous_const (y := M₁))
      simpa using hc.tendsto z₀
    exact (gronwallBound_continuous_ε 0 K₀ 1).continuousAt.tendsto.comp hinner
  have hcont_X : ContinuousAt (tsInvSingulant b c) z₀ := by
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ hgb_lim
    filter_upwards [Metric.ball_mem_nhds z₀ (half_pos hη)] with z hz_b
    simp only [tsInvSingulant_def, norm_norm]
    exact h_gronwall z hz_b 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨hcont_X, ?_⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set C_gb : ℝ := c * (‖z₀‖ + η / 2) *
    (2 * (‖z₀‖ + η / 2) * M₁ + 2 * Real.sqrt (b ^ 2 + c ^ 2) + 1) / r ^ 4
  have hC_gb_pos : 0 < C_gb := by dsimp only [C_gb]; positivity
  have hgb_L : Tendsto
      (fun z : ℂ ↦ (c / r ^ 2) * ‖z - z₀‖ +
        C_gb * gronwallBound 0 K₀ (‖z - z₀‖ * M₁) 1)
      (𝓝 z₀) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ ↦ (c / r ^ 2) * ‖z - z₀‖) (𝓝 z₀) (𝓝 0) := by
      have hc1 : Continuous fun z : ℂ ↦ (c / r ^ 2) * ‖z - z₀‖ :=
        (continuous_const (y := c / r ^ 2)).mul
          (continuous_norm.comp (continuous_id.sub (continuous_const (y := z₀))))
      simpa using hc1.tendsto z₀
    simpa using h1.add (hgb_lim.const_mul C_gb)
  refine squeeze_zero_norm' ?_ hgb_L
  filter_upwards [Metric.ball_mem_nhds z₀ (half_pos hη)] with z hz_b
  obtain ⟨hd_z, hc_z, _⟩ := h_ball_trunc z hz_b
  obtain ⟨hd_z0, hc_z0, _⟩ := h_ball_trunc z₀ (Metric.mem_ball_self (half_pos hη))
  have hz_norm_le : ‖z‖ ≤ ‖z₀‖ + η / 2 := by
    have hlt := Metric.mem_ball.mp hz_b
    rw [dist_eq_norm] at hlt
    linarith [norm_sub_norm_le z z₀]
  have hγ_norm_le : ∀ w ∈ Metric.ball z₀ (η / 2), ∀ s ∈ Icc (0 : ℝ) 1,
      ‖tsGamma b c w s‖ ≤ (‖z₀‖ + η / 2) * M₁ := by
    intro w hw_b s hs
    have hw_mem := hball (Metric.ball_subset_ball (by linarith) hw_b)
    obtain ⟨hw0, _, hwderiv⟩ := tsGamma_spec hb hc hw_mem
    have hw_norm : ‖w‖ ≤ ‖z₀‖ + η / 2 := by
      have hlt := Metric.mem_ball.mp hw_b; rw [dist_eq_norm] at hlt
      linarith [norm_sub_norm_le w z₀]
    have hgb_w := norm_le_gronwallBound_of_norm_deriv_right_le
      (fun t ht ↦ (hwderiv t ht).continuousWithinAt)
      (fun t ht ↦ (h_ball_trunc w hw_b).2.2 t ht)
      (by simp [hw0] : ‖tsGamma b c w 0‖ ≤ 0)
      (fun t _ ↦ by
        rw [zero_mul, zero_add]
        calc
          ‖tsTruncField b c w r (tsGamma b c w t)‖
            ≤ ‖w‖ * Real.sqrt (b ^ 2 + c ^ 2) / r := norm_tsTruncField_le hr_pos w _
          _ = ‖w‖ * M₁ := by dsimp only [M₁]; ring
          _ ≤ (‖z₀‖ + η / 2) * M₁ := mul_le_mul_of_nonneg_right hw_norm (by positivity))
      s hs
    simp only [gronwallBound_K0, zero_add, sub_zero] at hgb_w
    exact hgb_w.trans (mul_le_of_le_one_right (by positivity) hs.2)
  have hint_z : IntervalIntegrable
      (fun τ ↦ -((c : ℂ) * z) / tsS b c (tsGamma b c z τ)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    refine ContinuousOn.integrableOn_Icc (continuousOn_const.div ?_ fun τ hτ ↦ ?_)
    · have hS_eq : (fun τ ↦ tsS b c (tsGamma b c z τ)) =
          fun τ ↦ (b : ℂ) ^ 2 + ((c : ℂ) + tsGamma b c z τ) ^ 2 := by ext τ; exact tsS_def _ _ _
      rw [hS_eq]
      exact continuousOn_const.add ((continuousOn_const.add hc_z).pow 2)
    · exact (tsGamma_spec hb hc (hball (Metric.ball_subset_ball (by linarith) hz_b))).2.1 τ hτ
  have hint_z0 : IntervalIntegrable
      (fun τ ↦ -((c : ℂ) * z₀) / tsS b c (tsGamma b c z₀ τ)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    refine ContinuousOn.integrableOn_Icc (continuousOn_const.div ?_ fun τ hτ ↦ ?_)
    · have hS_eq : (fun τ ↦ tsS b c (tsGamma b c z₀ τ)) =
          fun τ ↦ (b : ℂ) ^ 2 + ((c : ℂ) + tsGamma b c z₀ τ) ^ 2 := by ext τ; exact tsS_def _ _ _
      rw [hS_eq]
      exact continuousOn_const.add ((continuousOn_const.add hc_z0).pow 2)
    · exact (tsGamma_spec hb hc hz₀).2.1 τ hτ
  simp only [tsLogLift_def, norm_norm]
  rw [← intervalIntegral.integral_sub hint_z hint_z0]
  have hpt : ∀ τ ∈ uIoc (0 : ℝ) 1,
      ‖-((c : ℂ) * z) / tsS b c (tsGamma b c z τ) -
        -((c : ℂ) * z₀) / tsS b c (tsGamma b c z₀ τ)‖ ≤
      (c / r ^ 2) * ‖z - z₀‖ + C_gb * gronwallBound 0 K₀ (‖z - z₀‖ * M₁) 1 := by
    intro τ hτ_u
    rw [uIoc_of_le zero_le_one] at hτ_u
    have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ_u.1.le, hτ_u.2⟩
    set X₁ := tsGamma b c z τ
    set X₀ := tsGamma b c z₀ τ
    have hS1_ge : r ^ 2 ≤ ‖tsS b c X₁‖ := by
      rw [tsS_eq_mul_branches, norm_mul, sq]
      exact mul_le_mul (hd_z τ hτ).1 (hd_z τ hτ).2 hr_pos.le (norm_nonneg _)
    have hS0_ge : r ^ 2 ≤ ‖tsS b c X₀‖ := by
      rw [tsS_eq_mul_branches, norm_mul, sq]
      exact mul_le_mul (hd_z0 τ hτ).1 (hd_z0 τ hτ).2 hr_pos.le (norm_nonneg _)
    have hS1_ne : tsS b c X₁ ≠ 0 := by
      rw [← norm_pos_iff]; exact (sq_pos_of_pos hr_pos).trans_le hS1_ge
    have hS0_ne : tsS b c X₀ ≠ 0 := by
      rw [← norm_pos_iff]; exact (sq_pos_of_pos hr_pos).trans_le hS0_ge
    have hdecomp : -((c : ℂ) * z) / tsS b c X₁ - -((c : ℂ) * z₀) / tsS b c X₀ =
        -((c : ℂ) * (z - z₀)) / tsS b c X₀ -
          ((c : ℂ) * z) * (tsS b c X₀ - tsS b c X₁) / (tsS b c X₁ * tsS b c X₀) := by
      field_simp [hS1_ne, hS0_ne]; ring
    rw [hdecomp]
    have ht1 : ‖-((c : ℂ) * (z - z₀)) / tsS b c X₀‖ ≤ (c / r ^ 2) * ‖z - z₀‖ := by
      rw [norm_div, norm_neg, norm_mul, Complex.norm_of_nonneg hc.le]
      calc
        c * ‖z - z₀‖ / ‖tsS b c X₀‖ ≤ c * ‖z - z₀‖ / r ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hr_pos) hS0_ge
        _ = (c / r ^ 2) * ‖z - z₀‖ := by ring
    have hS_diff : ‖tsS b c X₀ - tsS b c X₁‖ ≤
        (2 * (‖z₀‖ + η / 2) * M₁ + 2 * Real.sqrt (b ^ 2 + c ^ 2) + 1) * ‖X₁ - X₀‖ := by
      have hfac : tsS b c X₀ - tsS b c X₁ = -(X₁ - X₀) * (2 * (c : ℂ) + X₁ + X₀) := by
        simp only [tsS_def]; ring
      rw [hfac, norm_mul, norm_neg]
      have hsum_le : ‖2 * (c : ℂ) + X₁ + X₀‖ ≤
          2 * (‖z₀‖ + η / 2) * M₁ + 2 * Real.sqrt (b ^ 2 + c ^ 2) + 1 := by
        have ha := norm_add_le (2 * (c : ℂ) + X₁) X₀
        have hb1 := norm_add_le (2 * (c : ℂ)) X₁
        rw [norm_mul, norm_ofNat, Complex.norm_of_nonneg hc.le] at hb1
        have hc_le : c ≤ Real.sqrt (b ^ 2 + c ^ 2) := by
          conv_lhs => rw [← Real.sqrt_sq hc.le]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
        have hX1 := hγ_norm_le z hz_b τ hτ
        have hX0 := hγ_norm_le z₀ (Metric.mem_ball_self (half_pos hη)) τ hτ
        linarith
      exact (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)).trans_eq (mul_comm _ _)
    have ht2 : ‖((c : ℂ) * z) * (tsS b c X₀ - tsS b c X₁) / (tsS b c X₁ * tsS b c X₀)‖ ≤
        C_gb * gronwallBound 0 K₀ (‖z - z₀‖ * M₁) 1 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_of_nonneg hc.le, norm_mul]
      have hden_ge : r ^ 4 ≤ ‖tsS b c X₁‖ * ‖tsS b c X₀‖ := by
        have : r ^ 4 = r ^ 2 * r ^ 2 := by ring
        rw [this]
        exact mul_le_mul hS1_ge hS0_ge (by positivity) (norm_nonneg _)
      have hX_gb := h_gronwall z hz_b τ hτ
      have hgb_nn : 0 ≤ gronwallBound 0 K₀ (‖z - z₀‖ * M₁) 1 :=
        (norm_nonneg _).trans hX_gb
      have hnum_le : c * ‖z‖ * ‖tsS b c X₀ - tsS b c X₁‖ ≤
          c * (‖z₀‖ + η / 2) *
            ((2 * (‖z₀‖ + η / 2) * M₁ + 2 * Real.sqrt (b ^ 2 + c ^ 2) + 1) *
              gronwallBound 0 K₀ (‖z - z₀‖ * M₁) 1) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hz_norm_le hc.le)
          (hS_diff.trans (mul_le_mul_of_nonneg_left hX_gb (by positivity)))
          (norm_nonneg _) (by positivity)
      calc
        c * ‖z‖ * ‖tsS b c X₀ - tsS b c X₁‖ / (‖tsS b c X₁‖ * ‖tsS b c X₀‖)
          ≤ c * (‖z₀‖ + η / 2) *
              ((2 * (‖z₀‖ + η / 2) * M₁ + 2 * Real.sqrt (b ^ 2 + c ^ 2) + 1) *
                gronwallBound 0 K₀ (‖z - z₀‖ * M₁) 1) / r ^ 4 :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = C_gb * gronwallBound 0 K₀ (‖z - z₀‖ * M₁) 1 := by dsimp only [C_gb]; ring
    have htri := norm_sub_le
      (-((c : ℂ) * (z - z₀)) / tsS b c X₀)
      (((c : ℂ) * z) * (tsS b c X₀ - tsS b c X₁) / (tsS b c X₁ * tsS b c X₀))
    linarith
  have hint_bound := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simpa using hint_bound

/-- Complex analyticity and exact derivative `X'(z) = -D(X(z)) / S(X(z))` at every point of
`pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c)`. -/
theorem analyticAt_and_hasDerivAt_tsInvSingulant {b c : ℝ} {z₀ : ℂ}
    (hb : 0 < b) (hc : 0 < c)
    (hz₀ : z₀ ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c)) :
    AnalyticAt ℂ (tsInvSingulant b c) z₀ ∧
      HasDerivAt (tsInvSingulant b c)
        (-tsD b c (tsInvSingulant b c z₀) / tsS b c (tsInvSingulant b c z₀)) z₀ := by
  obtain ⟨hS0_ne, hD0_inv, hchi0_inv⟩ := tsInvSingulant_invariants hb hc hz₀
  obtain ⟨hcont_X, hcont_L⟩ := continuousAt_tsInvSingulant_and_logLift hb hc hz₀
  set X₀ : ℂ := tsInvSingulant b c z₀
  set L₀ : ℂ := tsLogLift b c z₀
  have hD0_ne : tsD b c X₀ ≠ 0 := by
    rw [hD0_inv]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero L₀)
  set P : ℂ → ℂ := fun X ↦
    (2 * Complex.I * (b : ℂ) ^ 3 + (c : ℂ) * ((c : ℂ) + X) ^ 2 -
      (b : ℂ) ^ 2 * ((c : ℂ) + 2 * X)) / (2 * (c : ℂ) ^ 2)
  set F : ℂ → ℂ := fun X ↦
    z₀ - ((P X - P X₀) + (tsLambdaPer b c : ℂ) * Complex.log (tsD b c X / tsD b c X₀))
  have hF_X0 : F X₀ = z₀ := by
    simp [F, div_self hD0_ne]
  have hrat_slit : tsD b c X₀ / tsD b c X₀ ∈ Complex.slitPlane := by
    rw [div_self hD0_ne]; exact Complex.one_mem_slitPlane
  have hP_an : AnalyticAt ℂ P X₀ := by
    dsimp only [P]
    fun_prop
  have hD_an : AnalyticAt ℂ (fun X ↦ tsD b c X / tsD b c X₀) X₀ := by
    have hD_eq : (fun X ↦ tsD b c X / tsD b c X₀) =
        fun X ↦ ((b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + X)) / tsD b c X₀ := by
      ext X; rw [tsD_def]
    rw [hD_eq]
    fun_prop
  have hlog_an : AnalyticAt ℂ (fun X ↦ Complex.log (tsD b c X / tsD b c X₀)) X₀ := by
    set U : Set ℂ := {X : ℂ | tsD b c X / tsD b c X₀ ∈ Complex.slitPlane}
    have hD_cont : Continuous fun X : ℂ ↦ tsD b c X / tsD b c X₀ := by
      have hD_eq : (fun X ↦ tsD b c X / tsD b c X₀) =
          fun X ↦ ((b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + X)) / tsD b c X₀ := by
        ext X; rw [tsD_def]
      rw [hD_eq]; fun_prop
    have hU_open : IsOpen U := Complex.isOpen_slitPlane.preimage hD_cont
    have hdiff_U : DifferentiableOn ℂ (fun X ↦ Complex.log (tsD b c X / tsD b c X₀)) U := by
      intro X hX
      have hdX : DifferentiableAt ℂ (fun Y ↦ tsD b c Y / tsD b c X₀) X := by
        have hD_eq : (fun Y ↦ tsD b c Y / tsD b c X₀) =
            fun Y ↦ ((b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + Y)) / tsD b c X₀ := by
          ext Y; rw [tsD_def]
        rw [hD_eq]; fun_prop
      exact ((Complex.hasDerivAt_log hX).differentiableAt.comp X hdX).differentiableWithinAt
    exact hdiff_U.analyticAt (hU_open.mem_nhds hrat_slit)
  have hF_an : AnalyticAt ℂ F X₀ := by
    dsimp only [F]
    exact analyticAt_const.sub ((hP_an.sub analyticAt_const).add (analyticAt_const.mul hlog_an))
  have hF_deriv : HasDerivAt F (-tsS b c X₀ / tsD b c X₀) X₀ := by
    have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hd_P : HasDerivAt P
        (((c : ℂ) * (2 * ((c : ℂ) + X₀)) - 2 * (b : ℂ) ^ 2) / (2 * (c : ℂ) ^ 2)) X₀ := by
      dsimp only [P]
      have hcx := (hasDerivAt_id X₀).const_add (c : ℂ)
      have hsq := (hcx.pow 2).const_mul (c : ℂ)
      have hlin := (((hasDerivAt_id X₀).const_mul 2).const_add (c : ℂ)).const_mul ((b : ℂ) ^ 2)
      exact (((hsq.const_add _).sub hlin).div_const _).congr_deriv (by dsimp only [id]; ring)
    have hd_D : HasDerivAt (fun X ↦ tsD b c X / tsD b c X₀) ((c : ℂ) / tsD b c X₀) X₀ := by
      have hD_eq : (fun X ↦ tsD b c X / tsD b c X₀) =
          fun X ↦ ((b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + X)) / tsD b c X₀ := by
        ext X; rw [tsD_def]
      rw [hD_eq]
      exact ((((hasDerivAt_id X₀).const_add (c : ℂ)).const_mul (c : ℂ)).const_add _
        |>.div_const _).congr_deriv (by ring)
    have hd_log : HasDerivAt (fun X ↦ Complex.log (tsD b c X / tsD b c X₀))
        ((c : ℂ) / tsD b c X₀) X₀ := by
      have h := (Complex.hasDerivAt_log hrat_slit).comp X₀ hd_D
      rw [div_self hD0_ne, inv_one, one_mul] at h
      exact h
    refine ((hasDerivAt_const X₀ z₀).sub
      ((hd_P.sub_const (P X₀)).add (hd_log.const_mul (tsLambdaPer b c : ℂ)))).congr_deriv ?_
    have hD_ne_exp := hD0_ne
    rw [tsD_def] at hD_ne_exp
    rw [tsLambdaPer_def, tsS_def, tsD_def]
    push_cast
    field_simp [hc_c, hD_ne_exp]
    ring
  have hderiv_F_eq : deriv F X₀ = -tsS b c X₀ / tsD b c X₀ := hF_deriv.deriv
  have hderiv_F_ne : deriv F X₀ ≠ 0 := by
    rw [hderiv_F_eq]
    exact div_ne_zero (neg_ne_zero.mpr hS0_ne) hD0_ne
  let g := hF_an.hasStrictDerivAt.localInverse F (deriv F X₀) X₀ hderiv_F_ne
  have hg_an : AnalyticAt ℂ g z₀ := by
    rw [← hF_X0]
    exact hF_an.analyticAt_localInverse hderiv_F_ne
  have hg_left : ∀ᶠ X in 𝓝 X₀, g (F X) = X :=
    HasStrictDerivAt.eventually_left_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hderiv_F_ne)
  have hFX_eq : ∀ᶠ z in 𝓝 z₀, F (tsInvSingulant b c z) = z := by
    have hop := isOpen_pacManDomain (tsSingulant₀_ne_zero hb.ne' hc) (tsPacManDelta b c)
    have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c) :=
      hop.mem_nhds hz₀
    have h2 : ∀ᶠ z in 𝓝 z₀, ‖tsLogLift b c z - L₀‖ < 1 := by
      have hlim : Tendsto (fun z ↦ ‖tsLogLift b c z - L₀‖) (𝓝 z₀) (𝓝 0) := by
        have hcL : ContinuousAt (fun z ↦ ‖tsLogLift b c z - L₀‖) z₀ :=
          continuous_norm.continuousAt.comp (hcont_L.sub continuousAt_const)
        simpa [L₀] using hcL.tendsto
      exact hlim.eventually (gt_mem_nhds zero_lt_one)
    have h3 : ∀ᶠ z in 𝓝 z₀, ‖tsD b c (tsInvSingulant b c z) / tsD b c X₀ - 1‖ < 1 / 2 := by
      have hcont_rat :
          ContinuousAt (fun z ↦ tsD b c (tsInvSingulant b c z) / tsD b c X₀ - 1) z₀ := by
        have hcD : ContinuousAt (fun z ↦ tsD b c (tsInvSingulant b c z)) z₀ := by
          have hD_eq : (fun z ↦ tsD b c (tsInvSingulant b c z)) =
              fun z ↦ (b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + tsInvSingulant b c z) := by
            ext z; exact tsD_def _ _ _
          rw [hD_eq]
          exact continuousAt_const.add (continuousAt_const.mul (continuousAt_const.add hcont_X))
        exact (hcD.div_const _).sub continuousAt_const
      have hval0 : tsD b c X₀ / tsD b c X₀ - 1 = 0 := by rw [div_self hD0_ne, sub_self]
      have hlim : Tendsto (fun z ↦ ‖tsD b c (tsInvSingulant b c z) / tsD b c X₀ - 1‖)
          (𝓝 z₀) (𝓝 0) := by
        have hc_n : ContinuousAt (fun z ↦ ‖tsD b c (tsInvSingulant b c z) / tsD b c X₀ - 1‖) z₀ :=
          continuous_norm.continuousAt.comp hcont_rat
        simpa [X₀, hval0] using hc_n.tendsto
      exact hlim.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [h1, h2, h3] with z hz hL_close hD_close
    obtain ⟨_, hDz_inv, hchiz_inv⟩ := tsInvSingulant_invariants hb hc hz
    set u : ℂ := tsD b c (tsInvSingulant b c z) / tsD b c X₀ - 1
    have hu_norm : ‖u‖ ≤ 1 / 2 := hD_close.le
    have hu1_ne : 1 + u ≠ 0 := by
      intro h0
      have : (1 : ℝ) = ‖u‖ := by
        have hu_m1 : u = -1 := by linear_combination h0
        rw [hu_m1, norm_neg, norm_one]
      linarith
    have h1u_eq : 1 + u = tsD b c (tsInvSingulant b c z) / tsD b c X₀ := by dsimp only [u]; ring
    have hexp_diff : Complex.exp (tsLogLift b c z - L₀) = Complex.exp (Complex.log (1 + u)) := by
      rw [Complex.exp_sub, Complex.exp_log hu1_ne, h1u_eq, hDz_inv, hD0_inv]
      have hbc_ne : ((b ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      field_simp [hbc_ne, Complex.exp_ne_zero L₀]
    obtain ⟨k, hk⟩ := exp_eq_exp_exists_int hexp_diff
    have hk0 : k = 0 := by
      by_contra hkne
      have hk_abs : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      have hlog_le : ‖Complex.log (1 + u)‖ ≤ 3 / 4 := by
        have := Complex.norm_log_one_add_half_le_self hu_norm
        linarith
      have h2pi_norm : ‖2 * Real.pi * Complex.I * (k : ℂ)‖ = 2 * Real.pi * |(k : ℝ)| := by
        rw [norm_mul, norm_mul, norm_mul, norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le, norm_I,
          mul_one, Complex.norm_intCast]
      have htri : ‖2 * Real.pi * Complex.I * (k : ℂ)‖ ≤
          ‖tsLogLift b c z - L₀‖ + ‖Complex.log (1 + u)‖ := by
        have hrew : 2 * Real.pi * Complex.I * (k : ℂ) =
            (tsLogLift b c z - L₀) - Complex.log (1 + u) := by linear_combination -hk
        rw [hrew]; exact norm_sub_le _ _
      rw [h2pi_norm] at htri
      have hpi_gt : 3 < Real.pi := Real.pi_gt_three
      nlinarith
    rw [hk0] at hk
    simp only [Int.cast_zero, mul_zero, add_zero, h1u_eq] at hk
    have hdiff_chi : tsChiLift b c (tsInvSingulant b c z) (tsLogLift b c z) -
        tsChiLift b c X₀ L₀ = -z + z₀ := by
      rw [hchiz_inv, hchi0_inv]; ring
    dsimp only [F, P]
    simp only [tsChiLift_def] at hdiff_chi
    linear_combination -hdiff_chi + (tsLambdaPer b c : ℂ) * hk
  have hX_eq_g : tsInvSingulant b c =ᶠ[𝓝 z₀] g := by
    filter_upwards [hcont_X.eventually hg_left, hFX_eq] with z hgl hfx
    rw [← hgl, hfx]
  have hX_an : AnalyticAt ℂ (tsInvSingulant b c) z₀ := hg_an.congr hX_eq_g.symm
  refine ⟨hX_an, ?_⟩
  have hg_deriv : HasStrictDerivAt g (-tsS b c X₀ / tsD b c X₀)⁻¹ z₀ := by
    rw [← hF_X0, ← hderiv_F_eq]
    exact HasStrictDerivAt.to_localInverse (hf := hF_an.hasStrictDerivAt) hderiv_F_ne
  have hinv_eq : (-tsS b c X₀ / tsD b c X₀)⁻¹ = -tsD b c X₀ / tsS b c X₀ := by
    rw [inv_div]; ring
  rw [hinv_eq] at hg_deriv
  exact hg_deriv.hasDerivAt.congr_of_eventuallyEq hX_eq_g

theorem differentiableOn_tsInvSingulant {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    DifferentiableOn ℂ (tsInvSingulant b c)
      (pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c)) :=
  fun _ hz ↦ (analyticAt_and_hasDerivAt_tsInvSingulant hb hc hz).1.differentiableAt
    |>.differentiableWithinAt

/-! ### Uniform global bounds on `pacManDomain` -/

/-- Uniform upper bound `M_X(b, c)` on `‖tsInvSingulant b c z‖` across all `z ∈ pacManDomain`. -/
def tsMaxX (b c : ℝ) : ℝ :=
  max 1 (max (9 * c) (max (3 * Real.sqrt (b ^ 2 + c ^ 2 + 3 * ‖tsSingulant₀ b c‖ * c))
    (15 * ‖tsSingulant₀ b c‖ * (b ^ 2 + c ^ 2)))) + 1

theorem tsMaxX_def (b c : ℝ) :
    tsMaxX b c =
      max 1 (max (9 * c) (max (3 * Real.sqrt (b ^ 2 + c ^ 2 + 3 * ‖tsSingulant₀ b c‖ * c))
        (15 * ‖tsSingulant₀ b c‖ * (b ^ 2 + c ^ 2)))) + 1 := by
  rw [tsMaxX]

theorem norm_tsGamma_le_tsMaxX {b c s : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c)
    (hz : z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c)) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖tsGamma b c z s‖ ≤ tsMaxX b c := by
  obtain ⟨h0, hSne, hderiv⟩ := tsGamma_spec hb hc hz
  have hγ_cont : ContinuousOn (tsGamma b c z) (Icc 0 1) :=
    fun t ht ↦ (hderiv t ht).continuousWithinAt
  obtain ⟨s_max, hs_max_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) (continuous_norm.comp_continuousOn hγ_cont)
  suffices hM : ‖tsGamma b c z s_max‖ ≤ tsMaxX b c from (hs_max hs).trans hM
  set M : ℝ := ‖tsGamma b c z s_max‖
  by_contra hgt
  have hM_gt : tsMaxX b c < M := lt_of_not_ge hgt
  set Φ : ℂ → ℂ := fun X ↦ X ^ 3 / 3 + (c : ℂ) * X ^ 2 + ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * X
  have hd_Φ : ∀ t ∈ Icc (0 : ℝ) s_max,
      HasDerivWithinAt (fun τ ↦ Φ (tsGamma b c z τ))
        (-z * tsD b c (tsGamma b c z t)) (Icc 0 s_max) t := by
    intro t ht
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hs_max_mem.2⟩
    have hdγ := (hderiv t ht1).mono (Icc_subset_Icc_right hs_max_mem.2)
    have h1 := (hdγ.pow 3).div_const (3 : ℂ)
    have h2 := (hdγ.pow 2).const_mul (c : ℂ)
    have h3 := hdγ.const_mul ((b ^ 2 + c ^ 2 : ℝ) : ℂ)
    refine ((h1.add h2).add h3).congr_deriv ?_
    have hSt := hSne t ht1
    rw [tsS_def] at hSt
    rw [tsS_def, tsD_def]
    push_cast
    field_simp [hSt]
    ring
  have hcont_Φ : ContinuousOn (fun τ ↦ Φ (tsGamma b c z τ)) (Icc 0 s_max) :=
    fun t ht ↦ (hd_Φ t ht).continuousWithinAt
  have hint_Φ : IntervalIntegrable (fun t ↦ -z * tsD b c (tsGamma b c z t)) volume 0 s_max := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs_max_mem.1]
    refine ContinuousOn.integrableOn_Icc (continuousOn_const.mul ?_)
    have hD_eq : (fun t ↦ tsD b c (tsGamma b c z t)) =
        fun t ↦ (b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + tsGamma b c z t) := by ext t; exact tsD_def _ _ _
    rw [hD_eq]
    exact continuousOn_const.add (continuousOn_const.mul
      (continuousOn_const.add (hγ_cont.mono (Icc_subset_Icc_right hs_max_mem.2))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs_max_mem.1 hcont_Φ
    (fun t ht ↦ (hd_Φ t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hint_Φ
  have hΦ0 : Φ (tsGamma b c z 0) = 0 := by simp [Φ, h0]
  rw [hΦ0, sub_zero] at hftc
  have hz_le : ‖z‖ ≤ (3 / 2) * ‖tsSingulant₀ b c‖ := by
    have hz' := hz; rw [pacManDomain_def] at hz'
    have h1 := (mem_ball_zero_iff.mp hz'.1).le
    have hδ8 := tsPacManDelta_le_eighth b c
    nlinarith [norm_nonneg (tsSingulant₀ b c)]
  have hΦ_upper : ‖Φ (tsGamma b c z s_max)‖ ≤
      (3 / 2) * ‖tsSingulant₀ b c‖ * (b ^ 2 + c ^ 2 + c * M) := by
    rw [← hftc]
    have hpt : ∀ t ∈ uIoc (0 : ℝ) s_max,
        ‖-z * tsD b c (tsGamma b c z t)‖ ≤
          (3 / 2) * ‖tsSingulant₀ b c‖ * (b ^ 2 + c ^ 2 + c * M) := by
      intro t ht
      rw [uIoc_of_le hs_max_mem.1] at ht
      have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans hs_max_mem.2⟩
      have hMt : ‖tsGamma b c z t‖ ≤ M := hs_max ht1
      have hDt : ‖tsD b c (tsGamma b c z t)‖ ≤ b ^ 2 + c ^ 2 + c * M := by
        have heq : tsD b c (tsGamma b c z t) =
            ((b ^ 2 + c ^ 2 : ℝ) : ℂ) + (c : ℂ) * tsGamma b c z t := by
          rw [tsD_def]; push_cast; ring
        rw [heq]
        have htri := norm_add_le ((b ^ 2 + c ^ 2 : ℝ) : ℂ) ((c : ℂ) * tsGamma b c z t)
        rw [Complex.norm_of_nonneg (by positivity), norm_mul, Complex.norm_of_nonneg hc.le] at htri
        linarith [mul_le_mul_of_nonneg_left hMt hc.le]
      rw [norm_mul, norm_neg]
      exact mul_le_mul hz_le hDt (norm_nonneg _) (by positivity)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [sub_zero, abs_of_nonneg hs_max_mem.1] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) hs_max_mem.2)
  have hΦ_lower : M ^ 3 / 3 ≤
      ‖Φ (tsGamma b c z s_max)‖ + c * M ^ 2 + (b ^ 2 + c ^ 2) * M := by
    set W := tsGamma b c z s_max
    have hW : W ^ 3 / 3 = Φ W - (c : ℂ) * W ^ 2 - ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * W := by
      dsimp only [Φ]; ring
    have hnW3 : M ^ 3 / 3 = ‖W ^ 3 / 3‖ := by
      rw [norm_div, Complex.norm_pow, norm_ofNat]
    rw [hnW3, hW]
    have ht1 := norm_sub_le (Φ W - (c : ℂ) * W ^ 2) (((b ^ 2 + c ^ 2 : ℝ) : ℂ) * W)
    have ht2 := norm_sub_le (Φ W) ((c : ℂ) * W ^ 2)
    rw [norm_mul, Complex.norm_of_nonneg (by positivity)] at ht1
    rw [norm_mul, Complex.norm_of_nonneg hc.le, Complex.norm_pow] at ht2
    linarith
  set R₀ := ‖tsSingulant₀ b c‖
  have hM1 : 1 < M := lt_of_le_of_lt ((le_max_left _ _).trans (by dsimp only [tsMaxX]; linarith))
    hM_gt
  have hMc : 9 * c < M :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans
      (by dsimp only [tsMaxX]; linarith)) hM_gt
  have hMlin : 3 * Real.sqrt (b ^ 2 + c ^ 2 + 3 * R₀ * c) < M :=
    lt_of_le_of_lt (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
      (by dsimp only [tsMaxX]; linarith)) hM_gt
  have hMconst : 15 * R₀ * (b ^ 2 + c ^ 2) < M :=
    lt_of_le_of_lt (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
      (by dsimp only [tsMaxX]; linarith)) hM_gt
  have hterm1 : c * M ^ 2 < M ^ 3 / 9 := by
    have hM2_pos : 0 < M ^ 2 := by positivity
    have hm := mul_lt_mul_of_pos_right hMc hM2_pos
    have hM3 : M * M ^ 2 = M ^ 3 := by ring
    linarith
  have hterm2 : (b ^ 2 + c ^ 2 + (3 / 2) * R₀ * c) * M < M ^ 3 / 9 := by
    have hsq : 9 * (b ^ 2 + c ^ 2 + 3 * R₀ * c) < M ^ 2 := by
      have hm := mul_lt_mul' hMlin.le hMlin (by positivity) (by positivity)
      rwa [show 3 * Real.sqrt (b ^ 2 + c ^ 2 + 3 * R₀ * c) *
        (3 * Real.sqrt (b ^ 2 + c ^ 2 + 3 * R₀ * c)) =
        9 * (b ^ 2 + c ^ 2 + 3 * R₀ * c) by
          rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]; ring, ← sq] at hm
    have hm2 := mul_lt_mul_of_pos_right hsq (by linarith : 0 < M)
    have h0R : 0 ≤ R₀ * c * M := mul_nonneg (mul_nonneg (norm_nonneg _) hc.le) (by linarith)
    have hM3 : M ^ 2 * M = M ^ 3 := by ring
    linarith
  have hterm3 : (3 / 2) * R₀ * (b ^ 2 + c ^ 2) < M ^ 3 / 9 := by
    have h1M2 : 1 < M ^ 2 := by nlinarith
    have hm3 := mul_lt_mul'' hMconst h1M2 (by positivity) (by positivity)
    rw [mul_one] at hm3
    have h0R : 0 ≤ R₀ * (b ^ 2 + c ^ 2) := by positivity
    have h15 : 15 * (R₀ * (b ^ 2 + c ^ 2)) = 15 * R₀ * (b ^ 2 + c ^ 2) := by ring
    have h32 : (3 / 2) * (R₀ * (b ^ 2 + c ^ 2)) = (3 / 2) * R₀ * (b ^ 2 + c ^ 2) := by ring
    have hM3 : M * M ^ 2 = M ^ 3 := by ring
    linarith
  have hexp_u : (3 / 2) * R₀ * (b ^ 2 + c ^ 2 + c * M) + c * M ^ 2 + (b ^ 2 + c ^ 2) * M =
      c * M ^ 2 + (b ^ 2 + c ^ 2 + (3 / 2) * R₀ * c) * M + (3 / 2) * R₀ * (b ^ 2 + c ^ 2) := by
    ring
  linarith

theorem norm_tsInvSingulant_le {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c)
    (hz : z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c)) :
    ‖tsInvSingulant b c z‖ ≤ tsMaxX b c := by
  rw [tsInvSingulant_def]
  exact norm_tsGamma_le_tsMaxX hb hc hz ⟨zero_le_one, le_rfl⟩

/-- Uniform positive lower bound `tsMinD b c` on `‖tsD b c (tsInvSingulant b c z)‖` across all
`z ∈ pacManDomain`, derived from `Re (tsChiLift)`. -/
def tsMinD (b c : ℝ) : ℝ :=
  (b ^ 2 + c ^ 2) *
    Real.exp (-((3 * ‖tsSingulant₀ b c‖ + (c + tsMaxX b c) ^ 2 / c +
      b ^ 2 * (c + 2 * tsMaxX b c) / c ^ 2 + tsLambdaPer b c * Real.log (1 + c ^ 2 / b ^ 2)) /
      tsLambdaPer b c))

theorem tsMinD_def (b c : ℝ) :
    tsMinD b c =
      (b ^ 2 + c ^ 2) *
        Real.exp (-((3 * ‖tsSingulant₀ b c‖ + (c + tsMaxX b c) ^ 2 / c +
          b ^ 2 * (c + 2 * tsMaxX b c) / c ^ 2 +
            tsLambdaPer b c * Real.log (1 + c ^ 2 / b ^ 2)) /
          tsLambdaPer b c)) := by
  rw [tsMinD]

theorem tsMinD_pos {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : 0 < tsMinD b c :=
  mul_pos (by positivity) (Real.exp_pos _)

theorem tsMinD_le_norm_tsD {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c)
    (hz : z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c)) :
    tsMinD b c ≤ ‖tsD b c (tsInvSingulant b c z)‖ := by
  obtain ⟨_, hD_inv, hchi_inv⟩ := tsInvSingulant_invariants hb hc hz
  set X := tsInvSingulant b c z
  set L := tsLogLift b c z
  have hX_le : ‖X‖ ≤ tsMaxX b c := norm_tsInvSingulant_le hb hc hz
  have hL_pos : 0 < tsLambdaPer b c := by rw [tsLambdaPer_def]; positivity
  have hre_rhs : -(5 / 2) * ‖tsSingulant₀ b c‖ ≤ (tsSingulant₀ b c - z).re := by
    have h1 := Complex.abs_re_le_norm (tsSingulant₀ b c - z)
    have htri := norm_sub_le (tsSingulant₀ b c) z
    have hz_le : ‖z‖ ≤ (5 / 4) * ‖tsSingulant₀ b c‖ := by
      have hz' := hz; rw [pacManDomain_def] at hz'
      have hm := (mem_ball_zero_iff.mp hz'.1).le
      have hδ8 := tsPacManDelta_le_eighth b c
      nlinarith [norm_nonneg (tsSingulant₀ b c)]
    rw [abs_le] at h1
    linarith
  have hpoly_re :
      ((2 * Complex.I * (b : ℂ) ^ 3 + (c : ℂ) * ((c : ℂ) + X) ^ 2 -
        (b : ℂ) ^ 2 * ((c : ℂ) + 2 * X)) / (2 * (c : ℂ) ^ 2)).re ≤
      (c + tsMaxX b c) ^ 2 / c + b ^ 2 * (c + 2 * tsMaxX b c) / c ^ 2 := by
    have hsplit : (2 * Complex.I * (b : ℂ) ^ 3 + (c : ℂ) * ((c : ℂ) + X) ^ 2 -
        (b : ℂ) ^ 2 * ((c : ℂ) + 2 * X)) / (2 * (c : ℂ) ^ 2) =
        ((b ^ 3 / c ^ 2 : ℝ) : ℂ) * Complex.I +
          ((c : ℂ) * ((c : ℂ) + X) ^ 2 - (b : ℂ) ^ 2 * ((c : ℂ) + 2 * X)) /
            (2 * (c : ℂ) ^ 2) := by
      have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      push_cast; field_simp [hc_c]; ring
    rw [hsplit, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, zero_add]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, norm_mul, norm_ofNat, Complex.norm_pow, Complex.norm_of_nonneg hc.le]
    have hsub := norm_sub_le ((c : ℂ) * ((c : ℂ) + X) ^ 2) ((b : ℂ) ^ 2 * ((c : ℂ) + 2 * X))
    have hcX : ‖(c : ℂ) + X‖ ≤ c + tsMaxX b c := by
      have ht := norm_add_le (c : ℂ) X
      rw [Complex.norm_of_nonneg hc.le] at ht; linarith
    have hc2X : ‖(c : ℂ) + 2 * X‖ ≤ c + 2 * tsMaxX b c := by
      have ht := norm_add_le (c : ℂ) (2 * X)
      rw [Complex.norm_of_nonneg hc.le, norm_mul, norm_ofNat] at ht; linarith
    have ht1 : ‖(c : ℂ) * ((c : ℂ) + X) ^ 2‖ ≤ c * (c + tsMaxX b c) ^ 2 := by
      rw [norm_mul, Complex.norm_of_nonneg hc.le, Complex.norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hcX 2) hc.le
    have ht2 : ‖(b : ℂ) ^ 2 * ((c : ℂ) + 2 * X)‖ ≤ b ^ 2 * (c + 2 * tsMaxX b c) := by
      rw [norm_mul, Complex.norm_pow, Complex.norm_of_nonneg hb.le]
      exact mul_le_mul_of_nonneg_left hc2X (by positivity)
    have hsum : ‖(c : ℂ) * ((c : ℂ) + X) ^ 2 - (b : ℂ) ^ 2 * ((c : ℂ) + 2 * X)‖ / (2 * c ^ 2) ≤
        (c + tsMaxX b c) ^ 2 / (2 * c) + b ^ 2 * (c + 2 * tsMaxX b c) / (2 * c ^ 2) := by
      calc
        ‖(c : ℂ) * ((c : ℂ) + X) ^ 2 - (b : ℂ) ^ 2 * ((c : ℂ) + 2 * X)‖ / (2 * c ^ 2)
          ≤ (c * (c + tsMaxX b c) ^ 2 + b ^ 2 * (c + 2 * tsMaxX b c)) / (2 * c ^ 2) := by
            gcongr; linarith
        _ = (c + tsMaxX b c) ^ 2 / (2 * c) + b ^ 2 * (c + 2 * tsMaxX b c) / (2 * c ^ 2) := by
            field_simp [hc.ne']
    have hpos1 : 0 ≤ (c + tsMaxX b c) ^ 2 / (2 * c) := by positivity
    have hpos2 : 0 ≤ b ^ 2 * (c + 2 * tsMaxX b c) / (2 * c ^ 2) := by
      have : 0 ≤ tsMaxX b c := by dsimp only [tsMaxX]; positivity
      positivity
    have hh1 : (c + tsMaxX b c) ^ 2 / (2 * c) + (c + tsMaxX b c) ^ 2 / (2 * c) =
        (c + tsMaxX b c) ^ 2 / c := by ring
    have hh2 : b ^ 2 * (c + 2 * tsMaxX b c) / (2 * c ^ 2) +
        b ^ 2 * (c + 2 * tsMaxX b c) / (2 * c ^ 2) =
        b ^ 2 * (c + 2 * tsMaxX b c) / c ^ 2 := by ring
    linarith
  have hlog_re : (Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ))).re ≤
      Real.log (1 + c ^ 2 / b ^ 2) := by
    have hz1 : (1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ) =
        ((1 : ℝ) : ℂ) + (-(c / b) : ℝ) * Complex.I := by push_cast; ring
    have hn : ‖(1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ)‖ = Real.sqrt (1 + c ^ 2 / b ^ 2) := by
      rw [hz1, Complex.norm_def, Complex.normSq_add_mul_I]; congr 1; ring
    rw [Complex.log_re, hn, Real.log_sqrt (by positivity)]
    have hcb0 : 0 ≤ c ^ 2 / b ^ 2 := by positivity
    have hlog_nonneg : 0 ≤ Real.log (1 + c ^ 2 / b ^ 2) := Real.log_nonneg (by linarith)
    linarith
  have hL_re_ge : -((3 * ‖tsSingulant₀ b c‖ + (c + tsMaxX b c) ^ 2 / c +
      b ^ 2 * (c + 2 * tsMaxX b c) / c ^ 2 + tsLambdaPer b c * Real.log (1 + c ^ 2 / b ^ 2)) /
      tsLambdaPer b c) ≤ L.re := by
    have hre_eq := congr_arg Complex.re hchi_inv
    rw [tsChiLift_def, Complex.add_re, Complex.re_ofReal_mul, Complex.add_re] at hre_eq
    have hmul_le : tsLambdaPer b c * (Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ))).re ≤
        tsLambdaPer b c * Real.log (1 + c ^ 2 / b ^ 2) :=
      mul_le_mul_of_nonneg_left hlog_re hL_pos.le
    rw [← neg_div, div_le_iff₀ hL_pos]
    have hR0_nonneg : 0 ≤ ‖tsSingulant₀ b c‖ := norm_nonneg _
    linarith
  rw [hD_inv, norm_mul, Complex.norm_of_nonneg (by positivity), Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL_re_ge) (by positivity)

/-! ### Non-vanishing for `z ≠ 0` and uniform lower bound `c_Xz * ‖z‖ ≤ ‖X(z)‖` -/

/-- Non-vanishing of `tsInvSingulant b c z` for all `z ≠ 0` in `pacManDomain`, proved via the
two-regime (`2 b^4 ≤ c^4` vs `c^4 < 2 b^4`) real-part/period contradiction. -/
theorem tsInvSingulant_ne_zero {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c)
    (hz : z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c)) (hz0 : z ≠ 0) :
    tsInvSingulant b c z ≠ 0 := by
  intro hX0
  obtain ⟨_, hD_inv, hchi_inv⟩ := tsInvSingulant_invariants hb hc hz
  rw [hX0] at hD_inv hchi_inv
  have hD0 : tsD b c 0 = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by rw [tsD_def]; push_cast; ring
  have hbc_ne : ((b ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hexp1 : Complex.exp (tsLogLift b c z) = Complex.exp 0 := by
    rw [Complex.exp_zero]
    exact mul_left_cancel₀ hbc_ne ((hD_inv.symm.trans hD0).trans (mul_one _).symm)
  obtain ⟨k, hk⟩ := exp_eq_exp_exists_int hexp1
  rw [zero_add] at hk
  have hz_eq : z = -2 * Real.pi * Complex.I * (k : ℂ) * (tsLambdaPer b c : ℂ) := by
    rw [hk, tsChiLift_def, tsSingulant₀_def, tsLambdaPer_def] at hchi_inv
    rw [tsLambdaPer_def]
    push_cast at hchi_inv ⊢
    linear_combination hchi_inv
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0] at hz_eq
    simp only [Int.cast_zero, mul_zero, zero_mul] at hz_eq
    exact hz0 hz_eq
  have hk_abs : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
  have hL_pos : 0 < tsLambdaPer b c := by rw [tsLambdaPer_def]; positivity
  have hz_norm_eq : ‖z‖ = 2 * Real.pi * |(k : ℝ)| * tsLambdaPer b c := by
    have hz_eq' : z = -(2 * Real.pi * Complex.I * (k : ℂ) * (tsLambdaPer b c : ℂ)) := by
      rw [hz_eq]; ring
    rw [hz_eq', norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one, Complex.norm_intCast,
      Complex.norm_of_nonneg hL_pos.le]
  have hz_norm_lt : ‖z‖ < (5 / 4) * ‖tsSingulant₀ b c‖ := by
    have hz' := hz; rw [pacManDomain_def] at hz'
    have hm := mem_ball_zero_iff.mp hz'.1
    have hδ8 := tsPacManDelta_le_eighth b c
    nlinarith [norm_pos_iff.mpr (tsSingulant₀_ne_zero hb.ne' hc)]
  rcases le_or_gt (2 * b ^ 4) (c ^ 4) with h_small_b | h_large_b
  · set Lcurve : ℝ → ℂ := fun s ↦ ∫ τ in (0 : ℝ)..s, -((c : ℂ) * z) / tsS b c (tsGamma b c z τ)
    obtain ⟨hγ0, hSne, hderiv⟩ := tsGamma_spec hb hc hz
    have hLcurve_cont : ContinuousOn (fun s ↦ (Lcurve s).im) (Icc 0 1) := by
      have hγ_cont : ContinuousOn (tsGamma b c z) (Icc 0 1) :=
        fun t ht ↦ (hderiv t ht).continuousWithinAt
      have hg_cont :
          ContinuousOn (fun τ ↦ -((c : ℂ) * z) / tsS b c (tsGamma b c z τ)) (Icc 0 1) := by
        refine continuousOn_const.div ?_ hSne
        have hS_eq : (fun τ ↦ tsS b c (tsGamma b c z τ)) =
            fun τ ↦ (b : ℂ) ^ 2 + ((c : ℂ) + tsGamma b c z τ) ^ 2 := by ext τ; exact tsS_def _ _ _
        rw [hS_eq]
        exact continuousOn_const.add ((continuousOn_const.add hγ_cont).pow 2)
      have hprim : ContinuousOn Lcurve (Icc 0 1) := by
        intro s hs
        have : Fact (s ∈ Icc (0 : ℝ) 1) := ⟨hs⟩
        have hint_s : IntervalIntegrable
            (fun τ ↦ -((c : ℂ) * z) / tsS b c (tsGamma b c z τ)) volume 0 s := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1]
          exact (hg_cont.mono (Icc_subset_Icc_right hs.2)).integrableOn_Icc
        exact (intervalIntegral.integral_hasDerivWithinAt_right hint_s
          (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s)
          (hg_cont s hs)).continuousWithinAt
      exact Complex.continuous_im.comp_continuousOn hprim
    have hL0_im : (Lcurve 0).im = 0 := by simp [Lcurve]
    have hL1_im : |(Lcurve 1).im| ≥ 2 * Real.pi := by
      have h1 : Lcurve 1 = tsLogLift b c z := (tsLogLift_def b c z).symm
      rw [h1, hk]
      have him : (2 * Real.pi * Complex.I * (k : ℂ)).im = 2 * Real.pi * (k : ℝ) := by
        have hrew : 2 * Real.pi * Complex.I * (k : ℂ) =
            ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew]; simp
      rw [him, abs_mul, abs_of_pos (by positivity)]
      exact le_mul_of_one_le_right (by positivity) hk_abs
    have hivt : Real.pi / 2 ∈ (fun s ↦ |(Lcurve s).im|) '' Icc 0 1 := by
      refine intermediate_value_Icc zero_le_one (continuous_abs.comp_continuousOn hLcurve_cont) ?_
      simp only [Function.comp_apply, hL0_im, abs_zero]
      exact ⟨by positivity, by linarith [Real.pi_pos]⟩
    rcases hivt with ⟨sstar, hsstar, habs_im⟩
    dsimp only at habs_im
    obtain ⟨hDs, hchis⟩ := ts_ode_invariants_on_Icc hc zero_lt_one hγ0 hSne hderiv sstar hsstar
    have hcos0 : Real.cos (Lcurve sstar).im = 0 := by
      rcases abs_cases (Lcurve sstar).im with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [← h1, habs_im, Real.cos_pi_div_two]
      · have hneg : (Lcurve sstar).im = -(Real.pi / 2) := by linarith
        rw [hneg, Real.cos_neg, Real.cos_pi_div_two]
    have hDre0 : (tsD b c (tsGamma b c z sstar)).re = 0 := by
      rw [hDs, Complex.re_ofReal_mul, Complex.exp_re, hcos0, mul_zero, mul_zero]
    set γs := tsGamma b c z sstar
    have hγs_re : γs.re = -c - b ^ 2 / c := by
      have hD_re : (tsD b c γs).re = b ^ 2 + c * (c + γs.re) := by
        rw [tsD_def]; simp [← Complex.ofReal_pow]
      rw [hD_re] at hDre0
      field_simp [hc.ne']
      linarith
    set y : ℝ := γs.im
    have hγs_eq : γs = ((-c - b ^ 2 / c : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [hγs_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
          mul_zero, add_zero]
      · rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.I_im,
          mul_one]
    have hy_ne : y ≠ 0 := by
      intro hy0
      have hD_zero : tsD b c γs = 0 := by
        rw [tsD_def, hγs_eq, hy0]
        have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
        push_cast; field_simp [hc_c]; ring
      rw [hDs] at hD_zero
      exact mul_ne_zero hbc_ne (Complex.exp_ne_zero _) hD_zero
    have hD_norm : ‖tsD b c γs‖ = c * |y| := by
      have hDi : tsD b c γs = ((c * y : ℝ) : ℂ) * Complex.I := by
        rw [tsD_def, hγs_eq]
        have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
        push_cast; field_simp [hc_c]; ring
      rw [hDi, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos hc]
    have hexp_Ls : Real.exp (Lcurve sstar).re = c * |y| / (b ^ 2 + c ^ 2) := by
      have hn := congr_arg norm hDs
      rw [hD_norm, norm_mul, Complex.norm_of_nonneg (by positivity), Complex.norm_exp] at hn
      field_simp [(by positivity : (0 : ℝ) < b ^ 2 + c ^ 2).ne']
      linarith
    have hLs_re : (Lcurve sstar).re = Real.log (c * |y| / (b ^ 2 + c ^ 2)) := by
      rw [← hexp_Ls, Real.log_exp]
    have hz_re0 : ((sstar : ℂ) * z).re = 0 := by
      rw [hz_eq]
      have hrew : (sstar : ℂ) * (-2 * Real.pi * Complex.I * (k : ℂ) * (tsLambdaPer b c : ℂ)) =
          ((-2 * Real.pi * sstar * (k : ℝ) * tsLambdaPer b c : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrew]; simp
    have hchi_re_eq : (tsSingulant₀ b c).re = (tsChiLift b c γs (Lcurve sstar)).re := by
      have h := congr_arg Complex.re hchis
      rw [Complex.sub_re, hz_re0, sub_zero] at h
      exact h.symm
    have hlog1_re : (Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ))).re =
        Real.log (Real.sqrt (b ^ 2 + c ^ 2) / b) := by
      have hz1 : (1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ) =
          ((1 : ℝ) : ℂ) + (-(c / b) : ℝ) * Complex.I := by push_cast; ring
      have hn : ‖(1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ)‖ = Real.sqrt (b ^ 2 + c ^ 2) / b := by
        rw [hz1, Complex.norm_def, Complex.normSq_add_mul_I]
        have hsq : 1 ^ 2 + (-(c / b)) ^ 2 = (b ^ 2 + c ^ 2) / b ^ 2 := by field_simp [hb.ne']
        rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hb.le]
      rw [Complex.log_re, hn]
    have hsum_log : (Lcurve sstar).re + (Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ))).re =
        (1 / 2) * Real.log (c ^ 2 * y ^ 2 / (b ^ 2 * (b ^ 2 + c ^ 2))) := by
      rw [hLs_re, hlog1_re, ← Real.log_mul (by positivity) (by positivity)]
      have hsq_arg : (c * |y| / (b ^ 2 + c ^ 2) * (Real.sqrt (b ^ 2 + c ^ 2) / b)) ^ 2 =
          c ^ 2 * y ^ 2 / (b ^ 2 * (b ^ 2 + c ^ 2)) := by
        have hbc_pos : 0 < b ^ 2 + c ^ 2 := by positivity
        rw [mul_pow, div_pow, div_pow, mul_pow, sq_abs, Real.sq_sqrt hbc_pos.le]
        field_simp [hb.ne', hbc_pos.ne']
      rw [← hsq_arg, Real.log_pow]; push_cast; ring
    have hpoly_s : ((2 * Complex.I * (b : ℂ) ^ 3 + (c : ℂ) * ((c : ℂ) + γs) ^ 2 -
        (b : ℂ) ^ 2 * ((c : ℂ) + 2 * γs)) / (2 * (c : ℂ) ^ 2)).re =
        (3 * b ^ 4 + b ^ 2 * c ^ 2) / (2 * c ^ 3) - y ^ 2 / (2 * c) := by
      rw [hγs_eq]
      have hsplit : (2 * Complex.I * (b : ℂ) ^ 3 +
          (c : ℂ) * ((c : ℂ) + (((-c - b ^ 2 / c : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ^ 2 -
          (b : ℂ) ^ 2 * ((c : ℂ) + 2 * (((-c - b ^ 2 / c : ℝ) : ℂ) + (y : ℂ) * Complex.I))) /
          (2 * (c : ℂ) ^ 2) =
          (((3 * b ^ 4 + b ^ 2 * c ^ 2) / (2 * c ^ 3) - y ^ 2 / (2 * c) : ℝ) : ℂ) +
            (((b ^ 3 - 2 * b ^ 2 * y) / c ^ 2 : ℝ) : ℂ) * Complex.I := by
        have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
        push_cast; field_simp [hc_c]
        apply Complex.ext <;> simp [pow_succ, pow_zero] <;> ring
      rw [hsplit, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
        mul_zero, add_zero]
    have hchi_le_b4 : (tsSingulant₀ b c).re ≤ b ^ 4 / c ^ 3 := by
      rw [hchi_re_eq, tsChiLift_def, Complex.add_re, hpoly_s, Complex.re_ofReal_mul,
        Complex.add_re, hsum_log]
      set q : ℝ := c ^ 2 * y ^ 2 / (b ^ 2 * (b ^ 2 + c ^ 2))
      have hq_pos : 0 < q := by
        dsimp only [q]
        exact div_pos (mul_pos (sq_pos_of_pos hc) (sq_pos_of_ne_zero hy_ne)) (by positivity)
      have hlog_q : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hq_pos
      have hm := mul_le_mul_of_nonneg_left hlog_q
        (by rw [tsLambdaPer_def]; positivity : 0 ≤ tsLambdaPer b c * (1 / 2))
      have hid : (3 * b ^ 4 + b ^ 2 * c ^ 2) / (2 * c ^ 3) - y ^ 2 / (2 * c) +
          tsLambdaPer b c * (1 / 2) * (q - 1) = b ^ 4 / c ^ 3 := by
        dsimp only [q]; rw [tsLambdaPer_def]
        have hbc_ne' : b ^ 2 + c ^ 2 ≠ 0 := (by positivity : 0 < b ^ 2 + c ^ 2).ne'
        field_simp [hb.ne', hc.ne', hbc_ne']; ring
      linarith
    have hb4_le_half : b ^ 4 / c ^ 3 ≤ c / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith [tsSingulant₀_re_gt_half hb.ne' hc]
  · have hc2_lt : c ^ 2 < (3 / 2) * b ^ 2 := by
      by_contra hge
      have hge' : (3 / 2) * b ^ 2 ≤ c ^ 2 := le_of_not_gt hge
      have hsq := pow_le_pow_left₀ (by positivity) hge' 2
      nlinarith [sq_nonneg (b ^ 2)]
    have hre_le_L : (tsSingulant₀ b c).re ≤ (6 / 5) * tsLambdaPer b c := by
      set t : ℝ := c ^ 2 / b ^ 2
      have ht_pos : 0 < t := by dsimp only [t]; positivity
      have hlog_le_t : Real.log (1 + t) ≤ t := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)]
      have hz1 : (1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ) =
          ((1 : ℝ) : ℂ) + (-(c / b) : ℝ) * Complex.I := by push_cast; ring
      have hnorm1 : ‖(1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ)‖ = Real.sqrt (1 + t) := by
        rw [hz1, Complex.norm_def, Complex.normSq_add_mul_I]; congr 1; dsimp only [t]; ring
      have hlog_re : (Complex.log ((1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ))).re =
          (1 / 2) * Real.log (1 + t) := by
        rw [Complex.log_re, hnorm1, Real.log_sqrt (by linarith)]; ring
      have hre_eq : (tsSingulant₀ b c).re =
          (c ^ 2 - b ^ 2) / (2 * c) + tsLambdaPer b c * ((1 / 2) * Real.log (1 + t)) := by
        have h1 : (2 * Complex.I * (b : ℂ) ^ 3 - (b : ℂ) ^ 2 * (c : ℂ) + (c : ℂ) ^ 3) /
            (2 * (c : ℂ) ^ 2) =
            (((c ^ 2 - b ^ 2) / (2 * c) : ℝ) : ℂ) +
              ((b ^ 3 / c ^ 2 : ℝ) : ℂ) * Complex.I := by
          have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
          push_cast; field_simp [hc_c]; ring
        rw [tsSingulant₀_def, tsLambdaPer_def, h1]
        have h2 : ((b : ℂ) ^ 2 * ((b : ℂ) ^ 2 + (c : ℂ) ^ 2) / (c : ℂ) ^ 3) =
            ((b ^ 2 * (b ^ 2 + c ^ 2) / c ^ 3 : ℝ) : ℂ) := by push_cast; rfl
        rw [h2, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
          Complex.I_re, mul_zero, add_zero, Complex.re_ofReal_mul, hlog_re]
      rw [hre_eq]
      have hm := mul_le_mul_of_nonneg_left hlog_le_t
        (by positivity : 0 ≤ tsLambdaPer b c * (1 / 2))
      have hsimp : (c ^ 2 - b ^ 2) / (2 * c) + tsLambdaPer b c * (1 / 2) * t = c := by
        dsimp only [t]; rw [tsLambdaPer_def]; field_simp [hb.ne', hc.ne']; ring
      have hc_le_L : c ≤ (6 / 5) * tsLambdaPer b c := by
        rw [tsLambdaPer_def, mul_div_assoc', le_div_iff₀ (by positivity)]
        have hb2_gt : (2 / 3) * c ^ 2 < b ^ 2 := by linarith
        have hprod : (2 / 3 * c ^ 2) * (5 / 3 * c ^ 2) < b ^ 2 * (b ^ 2 + c ^ 2) :=
          mul_lt_mul'' hb2_gt (by linarith) (by positivity) (by positivity)
        nlinarith [sq_pos_of_pos hc]
      linarith
    obtain ⟨him_gt, him_lt⟩ := tsSingulant₀_im_bounds hb hc
    have hre_pos := tsSingulant₀_re_pos hb.ne' hc
    have hnorm_le : ‖tsSingulant₀ b c‖ ≤
        |(tsSingulant₀ b c).re| + |(tsSingulant₀ b c).im| := Complex.norm_le_abs_re_add_abs_im _
    rw [abs_of_pos hre_pos, abs_of_neg him_lt] at hnorm_le
    have hpi_gt : 3 < Real.pi := Real.pi_gt_three
    have hL_ge : 2 * Real.pi * tsLambdaPer b c ≤ ‖z‖ := by
      rw [hz_norm_eq]
      have hm := mul_le_mul_of_nonneg_left hk_abs (by positivity : 0 ≤ 2 * Real.pi)
      exact (mul_le_mul_of_nonneg_right hm hL_pos.le).trans_eq' (by ring)
    have hLm_eq : b ^ 2 * (b ^ 2 + c ^ 2) / c ^ 3 = tsLambdaPer b c :=
      (tsLambdaPer_def b c).symm
    rw [hLm_eq] at him_gt
    nlinarith

/-- Uniform lower bound `c_Xz * ‖z‖ ≤ ‖tsInvSingulant b c z‖` across the shrunk Pac-Man domain
`pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c / 2)`. -/
theorem exists_norm_tsInvSingulant_ge_mul_norm {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ c_Xz > 0, ∀ z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c / 2),
      c_Xz * ‖z‖ ≤ ‖tsInvSingulant b c z‖ := by
  set χ₀ := tsSingulant₀ b c
  set δ := tsPacManDelta b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  have hδ : 0 < δ := tsPacManDelta_pos hb hc
  have h0_mem : (0 : ℂ) ∈ pacManDomain χ₀ δ := zero_mem_pacManDomain hχ_ne hδ.le
  have hd0 : HasDerivAt (tsInvSingulant b c) (-1) 0 := by
    have hd := (analyticAt_and_hasDerivAt_tsInvSingulant hb hc h0_mem).2
    rw [tsInvSingulant_zero hb hc] at hd
    have hD0 : tsD b c 0 = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by rw [tsD_def]; push_cast; ring
    have hS0 : tsS b c 0 = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by rw [tsS_def]; push_cast; ring
    have hbc_ne : ((b ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact hd.congr_deriv (by rw [hD0, hS0, neg_div, div_self hbc_ne])
  have ho := hasDerivAt_iff_isLittleO.mp hd0
  have hev0 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖tsInvSingulant b c z - (-z)‖ ≤ (1 / 2) * ‖z‖ := by
    filter_upwards [ho.bound (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    simpa [tsInvSingulant_zero hb hc, sub_eq_add_neg] using hz
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.eventually_nhds_iff_ball.mp hev0
  have hnear : ∀ z : ℂ, ‖z‖ < r₁ → (1 / 2) * ‖z‖ ≤ ‖tsInvSingulant b c z‖ := by
    intro z hz
    have hb_z : ‖tsInvSingulant b c z - (-z)‖ ≤ (1 / 2) * ‖z‖ :=
      hr₁_ball z (by simpa [Metric.mem_ball] using hz)
    have htri : ‖-z‖ - ‖tsInvSingulant b c z - (-z)‖ ≤ ‖tsInvSingulant b c z‖ := by
      have := norm_sub_norm_le (-z) (-z - tsInvSingulant b c z)
      rw [sub_sub_cancel, norm_sub_rev] at this
      exact this
    rw [norm_neg] at htri
    linarith
  have hfar_ex : ∃ N : ℕ, ∀ z ∈ pacManDomain χ₀ (δ / 2), r₁ ≤ ‖z‖ →
      1 / ((N : ℝ) + 1) ≤ ‖tsInvSingulant b c z‖ := by
    by_contra hall
    have hseq : ∀ n : ℕ, ∃ z ∈ pacManDomain χ₀ (δ / 2),
        r₁ ≤ ‖z‖ ∧ ‖tsInvSingulant b c z‖ < 1 / ((n : ℝ) + 1) := by
      intro n
      rcases not_forall.mp (not_exists.mp hall n) with ⟨z, hz⟩
      rcases not_imp.mp hz with ⟨hz_mem, hz2⟩
      rcases not_imp.mp hz2 with ⟨hr1, hlt⟩
      exact ⟨z, hz_mem, hr1, lt_of_not_ge hlt⟩
    choose zseq hzseq_mem hzseq_ge hzseq_lt using hseq
    have hzseq_cb : ∀ n : ℕ, zseq n ∈ Metric.closedBall (0 : ℂ) (‖χ₀‖ * (1 + δ)) := by
      intro n
      have h := hzseq_mem n
      rw [pacManDomain_def] at h
      have hlt := mem_ball_zero_iff.mp h.1
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    obtain ⟨zlim, hzlim_cb, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) (‖χ₀‖ * (1 + δ))).tendsto_subseq hzseq_cb
    have hX_lim0 : Tendsto (fun n ↦ tsInvSingulant b c (zseq (φ n))) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      filter_upwards with n
      simpa using (hzseq_lt (φ n)).le
    have hz_re_lim0 : Tendsto (fun n ↦ (zseq (φ n)).re) atTop (𝓝 0) := by
      set g_lift : ℂ → ℂ := fun X ↦
        tsChiLift b c 0 0 -
          tsChiLift b c X (Complex.log (1 + (c : ℂ) * X / ((b ^ 2 + c ^ 2 : ℝ) : ℂ)))
      have hg_cont : ContinuousAt g_lift 0 := by
        have hu_cont : ContinuousAt
            (fun X : ℂ ↦ 1 + (c : ℂ) * X / ((b ^ 2 + c ^ 2 : ℝ) : ℂ)) 0 :=
          continuousAt_const.add ((continuousAt_const.mul continuousAt_id).div_const _)
        have hu0 : (1 : ℂ) + (c : ℂ) * 0 / ((b ^ 2 + c ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane := by
          simp [Complex.one_mem_slitPlane]
        have hlog_c : ContinuousAt
            (fun X : ℂ ↦ Complex.log (1 + (c : ℂ) * X / ((b ^ 2 + c ^ 2 : ℝ) : ℂ))) 0 :=
          ContinuousAt.comp (g := Complex.log)
            (f := fun X : ℂ ↦ 1 + (c : ℂ) * X / ((b ^ 2 + c ^ 2 : ℝ) : ℂ))
            (Complex.hasDerivAt_log hu0).continuousAt hu_cont
        dsimp only [g_lift]
        refine continuousAt_const.sub ?_
        have hchi_eq : (fun X : ℂ ↦ tsChiLift b c X
            (Complex.log (1 + (c : ℂ) * X / ((b ^ 2 + c ^ 2 : ℝ) : ℂ)))) =
            fun X : ℂ ↦ (2 * Complex.I * (b : ℂ) ^ 3 + (c : ℂ) * ((c : ℂ) + X) ^ 2 -
              (b : ℂ) ^ 2 * ((c : ℂ) + 2 * X)) / (2 * (c : ℂ) ^ 2) +
              (tsLambdaPer b c : ℂ) *
                (Complex.log (1 + (c : ℂ) * X / ((b ^ 2 + c ^ 2 : ℝ) : ℂ)) +
                  Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ))) := by
          ext X; exact tsChiLift_def _ _ _ _
        rw [hchi_eq]
        exact (((continuousAt_const.add (continuousAt_const.mul
            ((continuousAt_const.add continuousAt_id).pow 2))).sub
            (continuousAt_const.mul
              (continuousAt_const.add (continuousAt_const.mul continuousAt_id)))).div_const _
            |>.add (continuousAt_const.mul (hlog_c.add continuousAt_const)))
      have hg0 : g_lift 0 = 0 := by simp [g_lift]
      have hg_re_lim :
          Tendsto (fun n ↦ (g_lift (tsInvSingulant b c (zseq (φ n)))).re) atTop (𝓝 0) := by
        have := Complex.continuous_re.continuousAt.tendsto.comp (hg_cont.tendsto.comp hX_lim0)
        rwa [Function.comp_def, hg0, Complex.zero_re] at this
      refine hg_re_lim.congr' ?_
      have hev_small : ∀ᶠ n in atTop,
          ‖(c : ℂ) * tsInvSingulant b c (zseq (φ n)) / ((b ^ 2 + c ^ 2 : ℝ) : ℂ)‖ < 1 / 2 := by
        have hlim_u : Tendsto
            (fun n ↦ ‖(c : ℂ) * tsInvSingulant b c (zseq (φ n)) / ((b ^ 2 + c ^ 2 : ℝ) : ℂ)‖)
            atTop (𝓝 0) := by
          have hc_u : Continuous
              fun X : ℂ ↦ ‖(c : ℂ) * X / ((b ^ 2 + c ^ 2 : ℝ) : ℂ)‖ :=
            continuous_norm.comp
              (((continuous_const (y := (c : ℂ))).mul continuous_id).div_const _)
          have h := (hc_u.tendsto 0).comp hX_lim0
          simpa [Function.comp_def] using h
        exact hlim_u.eventually (gt_mem_nhds (by norm_num))
      filter_upwards [hev_small] with n hn
      set zn := zseq (φ n)
      set Xn := tsInvSingulant b c zn
      have hzn_mem : zn ∈ pacManDomain χ₀ δ :=
        pacManDomain_mono (half_le_self hδ.le) (hzseq_mem (φ n))
      obtain ⟨_, hDn_inv, hchin_inv⟩ := tsInvSingulant_invariants hb hc hzn_mem
      set un : ℂ := (c : ℂ) * Xn / ((b ^ 2 + c ^ 2 : ℝ) : ℂ)
      have hun_ne : 1 + un ≠ 0 := by
        intro h0
        have : (1 : ℝ) = ‖un‖ := by
          have : un = -1 := by linear_combination h0
          rw [this, norm_neg, norm_one]
        linarith [hn]
      have hbc_ne : ((b ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have h1un : 1 + un = tsD b c Xn / ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by
        dsimp only [un]
        rw [tsD_def]
        have hbc_ne' : (b : ℂ) ^ 2 + (c : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hbc_ne
        push_cast
        field_simp [hbc_ne']
        ring
      have hexp_n : Complex.exp (tsLogLift b c zn) = Complex.exp (Complex.log (1 + un)) := by
        rw [Complex.exp_log hun_ne, h1un, hDn_inv, mul_div_cancel_left₀ _ hbc_ne]
      obtain ⟨kn, hkn⟩ := exp_eq_exp_exists_int hexp_n
      have hzn_eq : zn + 2 * Real.pi * Complex.I * (kn : ℂ) * (tsLambdaPer b c : ℂ) =
          g_lift Xn := by
        have hchin' : tsChiLift b c Xn (tsLogLift b c zn) = tsSingulant₀ b c - zn := hchin_inv
        rw [hkn] at hchin'
        dsimp only [g_lift]
        rw [tsChiLift_zero]
        simp only [tsChiLift_def, un] at hchin' ⊢
        linear_combination hchin'
      have hre := congr_arg Complex.re hzn_eq
      have him_part : (2 * Real.pi * Complex.I * (kn : ℂ) * (tsLambdaPer b c : ℂ)).re = 0 := by
        have hrew : 2 * Real.pi * Complex.I * (kn : ℂ) * (tsLambdaPer b c : ℂ) =
            ((2 * Real.pi * (kn : ℝ) * tsLambdaPer b c : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hrew]; simp
      rw [Complex.add_re, him_part, add_zero] at hre
      exact hre.symm
    have hzlim_re : zlim.re = 0 :=
      tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp hφ_lim) hz_re_lim0
    have hzlim_norm_ge : r₁ ≤ ‖zlim‖ :=
      ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp hφ_lim)
        (Eventually.of_forall fun n ↦ hzseq_ge (φ n))
    have hzlim_ne0 : zlim ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hzlim_norm_ge; linarith
    have hzlim_mem : zlim ∈ pacManDomain χ₀ δ := by
      rw [pacManDomain_def]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        have hle := Metric.mem_closedBall.mp hzlim_cb
        rw [dist_zero_right] at hle
        nlinarith
      · rintro (hm | hm)
        · rw [radialSlit_def] at hm
          rcases hm with ⟨t, ht, rfl⟩
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hzlim_re
          have hre_pos := tsSingulant₀_re_pos hb.ne' hc
          nlinarith
        · rw [radialSlit_def] at hm
          rcases hm with ⟨t, ht, rfl⟩
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.conj_re] at hzlim_re
          have hre_pos := tsSingulant₀_re_pos hb.ne' hc
          nlinarith
    have hcont_at := (continuousAt_tsInvSingulant_and_logLift hb hc hzlim_mem).1
    have hX_zlim : tsInvSingulant b c zlim = 0 :=
      tendsto_nhds_unique (hcont_at.tendsto.comp hφ_lim) hX_lim0
    exact tsInvSingulant_ne_zero hb hc hzlim_mem hzlim_ne0 hX_zlim
  obtain ⟨N, hN⟩ := hfar_ex
  set c_far : ℝ := 1 / (((N : ℝ) + 1) * ((5 / 4) * ‖χ₀‖))
  have hc_far_pos : 0 < c_far := by dsimp only [c_far]; positivity
  refine ⟨min (1 / 2) c_far, lt_min (by norm_num) hc_far_pos, fun z hz ↦ ?_⟩
  rcases lt_or_ge ‖z‖ r₁ with hlt | hge
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg z)).trans (hnear z hlt)
  · have hz_norm : ‖z‖ ≤ (5 / 4) * ‖χ₀‖ := by
      rw [pacManDomain_def] at hz
      have h1 := (mem_ball_zero_iff.mp hz.1).le
      have hδ8 := tsPacManDelta_le_eighth b c
      nlinarith
    have hge_N := hN z hz hge
    calc
      min (1 / 2) c_far * ‖z‖ ≤ c_far * ‖z‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg z)
      _ ≤ c_far * ((5 / 4) * ‖χ₀‖) := mul_le_mul_of_nonneg_left hz_norm hc_far_pos.le
      _ = 1 / ((N : ℝ) + 1) := by
        dsimp only [c_far]
        field_simp [(by positivity : (0 : ℝ) < (5 / 4) * ‖χ₀‖).ne',
          (by positivity : (0 : ℝ) < (N : ℝ) + 1).ne']
      _ ≤ ‖tsInvSingulant b c z‖ := hge_N

/-! ### Quadratic branch-point expansions at `X_+` and `X_-` -/

private lemma quad_branchPlus_alg {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (w : ℂ) :
    let Dp : ℂ := tsD b c (tsBranchPlus b c)
    let u : ℂ := (c : ℂ) * w / Dp
    w * (2 * Complex.I * (b : ℂ) * (c : ℂ) - 2 * (b : ℂ) ^ 2 + (c : ℂ) * w) /
        (2 * (c : ℂ) ^ 2) +
      (tsLambdaPer b c : ℂ) * (u - u ^ 2 / 2) =
      w ^ 2 / ((c : ℂ) - Complex.I * (b : ℂ)) := by
  intro Dp u
  obtain ⟨hDp_norm, _⟩ := norm_tsD_branchPlus (c := c) hb
  have hDp_ne : Dp ≠ 0 := by
    rw [← norm_pos_iff, hDp_norm]
    exact mul_pos hb (Real.sqrt_pos.mpr (by positivity))
  have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hcm_ne : (c : ℂ) - Complex.I * (b : ℂ) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    rw [Complex.zero_re] at hre
    simp at hre
    linarith
  dsimp only [u, Dp] at hDp_ne ⊢
  rw [tsD_def, tsBranchPlus_def] at hDp_ne
  rw [tsLambdaPer_def, tsD_def, tsBranchPlus_def]
  push_cast
  field_simp [hc_c, hcm_ne, hDp_ne]
  apply Complex.ext
  · simp only [pow_succ, pow_zero, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im]
    ring
  · simp only [pow_succ, pow_zero, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im]
    ring

/-- Quadratic branch-point expansion of `χ_0 - z` in `w = X(z) - X_+` on `pacManDomain`:
whenever `‖X(z) - X_+‖ ≤ rp`,
`‖(χ_0 - z) - (X(z) - X_+)^2 / (c - i b)‖ ≤ C_q * ‖X(z) - X_+‖^3`. -/
theorem tsInvSingulant_quad_branchPlus {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ rp > 0, ∃ C_q > 0,
      ∀ z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c),
        ‖tsInvSingulant b c z - tsBranchPlus b c‖ ≤ rp →
        ‖(tsSingulant₀ b c - z) -
          (tsInvSingulant b c z - tsBranchPlus b c) ^ 2 /
            ((c : ℂ) - Complex.I * (b : ℂ))‖ ≤
          C_q * ‖tsInvSingulant b c z - tsBranchPlus b c‖ ^ 3 := by
  have hL_pos : 0 < tsLambdaPer b c := by rw [tsLambdaPer_def]; positivity
  obtain ⟨hDp_norm, _⟩ := norm_tsD_branchPlus (c := c) hb
  have hDp_pos : 0 < b * Real.sqrt (b ^ 2 + c ^ 2) :=
    mul_pos hb (Real.sqrt_pos.mpr (by positivity))
  set K_lip : ℝ := (b + c + 1) ^ 2 / c ^ 2 +
    2 * tsLambdaPer b c * (c + 1) / (b * Real.sqrt (b ^ 2 + c ^ 2)) + 1
  have hK_pos : 0 < K_lip := by dsimp only [K_lip]; positivity
  set rp : ℝ := min (min (b / 2) (b * Real.sqrt (b ^ 2 + c ^ 2) / (2 * (c + 1))))
    (tsSheetMargin b c / (2 * K_lip))
  have hr_pos : 0 < rp := by
    dsimp only [rp]
    exact lt_min (lt_min (half_pos hb) (div_pos hDp_pos (by positivity)))
      (div_pos (tsSheetMargin_pos hb hc) (by positivity))
  set C_q : ℝ := tsLambdaPer b c * (2 / 3) * (c / (b * Real.sqrt (b ^ 2 + c ^ 2))) ^ 3 + 1
  refine ⟨rp, hr_pos, C_q, by dsimp only [C_q]; positivity, fun z hz hw_le ↦ ?_⟩
  obtain ⟨_, hD_inv, hchi_inv⟩ := tsInvSingulant_invariants hb hc hz
  have hchi_inv1 : tsChiLift b c (tsInvSingulant b c z) (tsLogLift b c z) =
      tsSingulant₀ b c - ((1 : ℝ) : ℂ) * z := by simpa using hchi_inv
  obtain ⟨k, hk_rew, hk_bound⟩ := ts_branchPlus_local_sheet hb hc hD_inv hchi_inv1
    (hw_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (hw_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hr_D : rp ≤ b * Real.sqrt (b ^ 2 + c ^ 2) / (2 * (c + 1)) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hk0 : k = 0 := by
    by_contra hkne
    have hz_ball : ‖z‖ < ‖tsSingulant₀ b c‖ * (1 + 2 * tsPacManDelta b c) := by
      have hz' := hz; rw [pacManDomain_def] at hz'; exact mem_ball_zero_iff.mp hz'.1
    have hsep := ts_sheet_sep_chi0 hb hc zero_le_one le_rfl hz_ball hkne
    have hr_le_m : rp ≤ tsSheetMargin b c / (2 * K_lip) := min_le_right _ _
    have hK_def : ((b + c + 1) ^ 2 / c ^ 2 +
        2 * tsLambdaPer b c * (c + 1) / (b * Real.sqrt (b ^ 2 + c ^ 2)) + 1) = K_lip := rfl
    rw [hK_def] at hk_bound
    clear_value rp K_lip
    have hlt_m : K_lip * ‖tsInvSingulant b c z - tsBranchPlus b c‖ ≤ tsSheetMargin b c / 2 := by
      have hm := mul_le_mul_of_nonneg_left (hw_le.trans hr_le_m) hK_pos.le
      have hrew : K_lip * (tsSheetMargin b c / (2 * K_lip)) = tsSheetMargin b c / 2 := by
        field_simp [hK_pos.ne']
      linarith
    have hm_pos := tsSheetMargin_pos hb hc
    linarith
  rw [hk0] at hk_rew
  simp only [Complex.ofReal_one, one_mul, Int.cast_zero, mul_zero, zero_mul, sub_zero] at hk_rew
  set w : ℂ := tsInvSingulant b c z - tsBranchPlus b c
  set u : ℂ := (c : ℂ) * w / tsD b c (tsBranchPlus b c)
  have hu_half : ‖u‖ ≤ 1 / 2 := by
    dsimp only [u]
    rw [norm_div, norm_mul, Complex.norm_of_nonneg hc.le, hDp_norm]
    have hw_D : ‖w‖ ≤ b * Real.sqrt (b ^ 2 + c ^ 2) / (2 * (c + 1)) := hw_le.trans hr_D
    calc
      c * ‖w‖ / (b * Real.sqrt (b ^ 2 + c ^ 2))
        ≤ (c + 1) * (b * Real.sqrt (b ^ 2 + c ^ 2) / (2 * (c + 1))) /
            (b * Real.sqrt (b ^ 2 + c ^ 2)) := by gcongr; linarith
      _ = 1 / 2 := by field_simp [hDp_pos.ne', (by positivity : (0 : ℝ) < c + 1).ne']
  have hlogT3 : Complex.logTaylor 3 u = u - u ^ 2 / 2 := by
    simp [Complex.logTaylor_succ, Complex.logTaylor_zero]
    ring
  have hquad_alg := quad_branchPlus_alg hb hc w
  have hdiff_eq : (tsSingulant₀ b c - z) - w ^ 2 / ((c : ℂ) - Complex.I * (b : ℂ)) =
      (tsLambdaPer b c : ℂ) * (Complex.log (1 + u) - Complex.logTaylor 3 u) := by
    rw [hk_rew, hlogT3, ← hquad_alg]
    dsimp only [w, u]; ring
  rw [hdiff_eq, norm_mul, Complex.norm_of_nonneg hL_pos.le]
  have hlog_rem := Complex.norm_log_sub_logTaylor_le 2 (lt_of_le_of_lt hu_half (by norm_num))
  have hinv_le : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [← one_div]
    exact (one_div_le (by linarith) (by norm_num)).mpr (by linarith)
  have hu_norm : ‖u‖ = (c / (b * Real.sqrt (b ^ 2 + c ^ 2))) * ‖w‖ := by
    dsimp only [u]
    rw [norm_div, norm_mul, Complex.norm_of_nonneg hc.le, hDp_norm, div_eq_mul_inv]
    ring
  have hrem_le : ‖Complex.log (1 + u) - Complex.logTaylor 3 u‖ ≤
      (2 / 3) * (c / (b * Real.sqrt (b ^ 2 + c ^ 2))) ^ 3 * ‖w‖ ^ 3 := by
    calc
      ‖Complex.log (1 + u) - Complex.logTaylor 3 u‖
        ≤ ‖u‖ ^ 3 * (1 - ‖u‖)⁻¹ / (2 + 1 : ℝ) := by simpa using hlog_rem
      _ ≤ ‖u‖ ^ 3 * 2 / 3 := by gcongr; norm_num
      _ = (2 / 3) * (c / (b * Real.sqrt (b ^ 2 + c ^ 2))) ^ 3 * ‖w‖ ^ 3 := by
          rw [hu_norm]; ring
  calc
    tsLambdaPer b c * ‖Complex.log (1 + u) - Complex.logTaylor 3 u‖
      ≤ tsLambdaPer b c * ((2 / 3) * (c / (b * Real.sqrt (b ^ 2 + c ^ 2))) ^ 3 * ‖w‖ ^ 3) :=
        mul_le_mul_of_nonneg_left hrem_le hL_pos.le
    _ ≤ C_q * ‖w‖ ^ 3 := by
        dsimp only [C_q]
        have : 0 ≤ ‖w‖ ^ 3 := by positivity
        linarith

/-- Conjugate quadratic branch-point expansion of `\bar{χ}_0 - z` in `w = X(z) - X_-`. -/
theorem tsInvSingulant_quad_branchMinus {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ rm > 0, ∃ C_q > 0,
      ∀ z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c),
        ‖tsInvSingulant b c z - tsBranchMinus b c‖ ≤ rm →
        ‖(starRingEnd ℂ (tsSingulant₀ b c) - z) -
          (tsInvSingulant b c z - tsBranchMinus b c) ^ 2 /
            ((c : ℂ) + Complex.I * (b : ℂ))‖ ≤
          C_q * ‖tsInvSingulant b c z - tsBranchMinus b c‖ ^ 3 := by
  obtain ⟨rp, hrp, C_q, hC_q, hplus⟩ := tsInvSingulant_quad_branchPlus hb hc
  refine ⟨rp, hrp, C_q, hC_q, fun z hz hw_le ↦ ?_⟩
  have hz_conj : starRingEnd ℂ z ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c) :=
    conj_mem_pacManDomain hz
  have hw_conj_eq : tsInvSingulant b c (starRingEnd ℂ z) - tsBranchPlus b c =
      starRingEnd ℂ (tsInvSingulant b c z - tsBranchMinus b c) := by
    rw [tsInvSingulant_conj hb hc hz, tsBranchPlus_def, tsBranchMinus_def]
    simp [sub_eq_add_neg]
  have hw_conj_norm :
      ‖tsInvSingulant b c (starRingEnd ℂ z) - tsBranchPlus b c‖ =
        ‖tsInvSingulant b c z - tsBranchMinus b c‖ := by
    rw [hw_conj_eq, Complex.norm_conj]
  have hp := hplus (starRingEnd ℂ z) hz_conj (hw_conj_norm.trans_le hw_le)
  rw [hw_conj_norm] at hp
  have hlhs_eq :
      ‖(starRingEnd ℂ (tsSingulant₀ b c) - z) -
          (tsInvSingulant b c z - tsBranchMinus b c) ^ 2 /
            ((c : ℂ) + Complex.I * (b : ℂ))‖ =
        ‖(tsSingulant₀ b c - starRingEnd ℂ z) -
          (tsInvSingulant b c (starRingEnd ℂ z) - tsBranchPlus b c) ^ 2 /
            ((c : ℂ) - Complex.I * (b : ℂ))‖ := by
    rw [hw_conj_eq]
    have hconj : (tsSingulant₀ b c - starRingEnd ℂ z) -
        (starRingEnd ℂ (tsInvSingulant b c z - tsBranchMinus b c)) ^ 2 /
          ((c : ℂ) - Complex.I * (b : ℂ)) =
        starRingEnd ℂ ((starRingEnd ℂ (tsSingulant₀ b c) - z) -
          (tsInvSingulant b c z - tsBranchMinus b c) ^ 2 /
            ((c : ℂ) + Complex.I * (b : ℂ))) := by
      simp [sub_eq_add_neg]
    rw [hconj, Complex.norm_conj]
  rwa [hlhs_eq]

end Papers.arxiv_2509_14763
