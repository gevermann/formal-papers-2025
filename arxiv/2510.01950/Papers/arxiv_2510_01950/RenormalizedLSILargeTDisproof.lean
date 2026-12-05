module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiyuan Cui, Fuzhou Gong, "The log-Sobolev
   inequality and correlation functions for the renormalization of 1D Ising model",
   arXiv:2510.01950, https://arxiv.org/abs/2510.01950. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01950.LogSobolevDisproofs

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Large-`T`, Positive-`C(T)` Refutation of Theorem 4.9

This module proves `not_thm_4_8_renormalized_lsi_large_T`, refuting Theorem 4.9
(`\label{thm:4.8}`, `tex:1247-1266`) of Kaiyuan Cui and Fuzhou Gong
(`arXiv:2510.01950v1`) even when restricted to arbitrarily large time horizon `T ≥ T₀`,
arbitrarily large spatial half-width `M ≥ M₀`, supercritical horizon beyond the Gershgorin pole
`√(8π) max_i \hat{C}_{x_i} < T`, and strictly positive `C(T) > 0`.
-/

open MeasureTheory Filter Set Real ProbabilityTheory TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2510_01950

public section

/-! ### 1. Elementary analysis, Cauchy–Schwarz, and Gaussian entropy helpers -/

private lemma amgm_bound {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    a * b ≤ r * a ^ 2 + b ^ 2 / (4 * r) := by
  have h4 : 0 < 4 * r := by positivity
  rw [← sub_le_iff_le_add', le_div_iff₀ h4]
  nlinarith [sq_nonneg (2 * r * a - b)]

private lemma intervalIntegral_sq_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ s in a..b, f s) ^ 2 ≤ (b - a) * ∫ s in a..b, (f s) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  let c : ℝ := (∫ s in a..b, f s) / (b - a)
  have hnn : 0 ≤ ∫ s in a..b, (f s - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hi1 : IntervalIntegrable (fun s ↦ (f s) ^ 2) volume a b := (hf.pow 2).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun s ↦ (2 * c) * f s) volume a b :=
    (continuous_const.mul hf).intervalIntegrable a b
  have hexp : ∫ s in a..b, (f s - c) ^ 2 =
      (∫ s in a..b, (f s) ^ 2) - (∫ s in a..b, f s) ^ 2 / (b - a) := by
    have hfn : (fun s ↦ (f s - c) ^ 2) = fun s ↦ ((f s) ^ 2 - (2 * c) * f s) + c ^ 2 := by
      ext s; ring
    rw [hfn, intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    have hba : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
    dsimp [c]; field_simp [hba]; ring
  have hdiv : (∫ s in a..b, f s) ^ 2 / (b - a) ≤ ∫ s in a..b, (f s) ^ 2 := by linarith
  linarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp hdiv]

private lemma integral_intervalIntegral_le_of_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {b B : ℝ} (hb : 0 ≤ b) {F : ℝ → Ω → ℝ}
    (hF_nn : ∀ s ∈ Icc (0 : ℝ) b, ∀ ω, 0 ≤ F s ω)
    (hF_cont : ∀ᵐ ω ∂P, ContinuousOn (fun s ↦ F s ω) (Icc (0 : ℝ) b))
    (hF_int : ∀ s ∈ Icc (0 : ℝ) b, Integrable (F s) P ∧ ∫ ω, F s ω ∂P ≤ B) :
    Integrable (fun ω ↦ ∫ s in (0 : ℝ)..b, F s ω) P ∧
      ∫ ω, (∫ s in (0 : ℝ)..b, F s ω) ∂P ≤ b * B := by
  rcases eq_or_lt_of_le hb with rfl | hlt
  · simp only [intervalIntegral.integral_same, zero_mul]
    exact ⟨integrable_zero _ _ _, by simp⟩
  let R : ℕ → Ω → ℝ := fun m ω ↦
    b * (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 1),
      F ((j : ℝ) / ((m + 1 : ℕ) : ℝ) * b) ω)
  have hgrid : ∀ m : ℕ, ∀ j ∈ Finset.range (m + 1),
      (j : ℝ) / ((m + 1 : ℕ) : ℝ) * b ∈ Icc (0 : ℝ) b := fun m j hj ↦ by
    have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hj_le : (j : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
    exact ⟨by positivity, mul_le_of_le_one_left hlt.le ((div_le_one hm).mpr hj_le)⟩
  have hR_nn : ∀ m ω, 0 ≤ R m ω := fun m ω ↦
    mul_nonneg hlt.le (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j hj ↦ hF_nn _ (hgrid m j hj) ω))
  have hR_int : ∀ m, Integrable (R m) P := fun m ↦
    ((integrable_finsetSum _ fun j hj ↦ (hF_int _ (hgrid m j hj)).1).const_mul _).const_mul _
  have hR_le : ∀ m, ∫ ω, R m ω ∂P ≤ b * B := fun m ↦ by
    dsimp [R]
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j hj ↦ (hF_int _ (hgrid m j hj)).1]
    have hsum : ∑ j ∈ Finset.range (m + 1),
        ∫ ω, F ((j : ℝ) / ((m + 1 : ℕ) : ℝ) * b) ω ∂P ≤ ((m + 1 : ℕ) : ℝ) * B :=
      (Finset.sum_le_sum fun j hj ↦ (hF_int _ (hgrid m j hj)).2).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    calc b * (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 1),
          ∫ ω, F ((j : ℝ) / ((m + 1 : ℕ) : ℝ) * b) ω ∂P)
        ≤ b * (((m + 1 : ℕ) : ℝ)⁻¹ * (((m + 1 : ℕ) : ℝ) * B)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) hlt.le
      _ = b * B := by field_simp [hm.ne']
  let g_lim : Ω → ℝ := fun ω ↦ max 0 (∫ s in (0 : ℝ)..b, F s ω)
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ R m ω) atTop (𝓝 (g_lim ω)) := by
    filter_upwards [hF_cont] with ω hcont
    rw [show g_lim ω = ∫ s in (0 : ℝ)..b, F s ω from
      max_eq_right (intervalIntegral.integral_nonneg hlt.le fun s hs ↦ hF_nn s hs ω)]
    let H : ℝ → ℝ := fun u ↦ F (u * b) ω
    have hH : ContinuousOn H (Icc (0 : ℝ) 1) :=
      hcont.comp (continuous_id.mul continuous_const).continuousOn
        fun u hu ↦ ⟨mul_nonneg hu.1 hlt.le, mul_le_of_le_one_left hlt.le hu.2⟩
    have hriem := ((TauCeti.PDE.tendsto_riemannSum_range_zero_one hH).comp
      (tendsto_add_atTop_nat 1)).const_mul b
    have hint_eq : b * (∫ u in (0 : ℝ)..1, H u) = ∫ s in (0 : ℝ)..b, F s ω := by
      have hc := intervalIntegral.integral_comp_mul_right (fun s : ℝ ↦ F s ω) hlt.ne'
        (a := (0 : ℝ)) (b := 1)
      simp only [zero_mul, one_mul, smul_eq_mul] at hc
      change b * (∫ u in (0 : ℝ)..1, F (u * b) ω) = _
      rw [hc, ← mul_assoc, mul_inv_cancel₀ hlt.ne', one_mul]
    rw [← hint_eq]; exact hriem
  have hg_meas : AEStronglyMeasurable g_lim P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hR_int m).aestronglyMeasurable) hlim_ae
  obtain ⟨hg_int, hg_bd⟩ := integrable_and_integral_le_of_ae_tendsto hR_nn
    (fun _ ↦ le_max_left 0 _) hR_int hg_meas hR_le tendsto_const_nhds hlim_ae
  have hae : g_lim =ᵐ[P] fun ω ↦ ∫ s in (0 : ℝ)..b, F s ω :=
    hF_cont.mono fun ω _ ↦
      max_eq_right (intervalIntegral.integral_nonneg hlt.le fun s hs ↦ hF_nn s hs ω)
  exact ⟨hg_int.congr hae, (integral_congr_ae hae).symm.trans_le hg_bd⟩

private lemma integrable_sq_and_sq_mul_log_of_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY_meas : AEStronglyMeasurable Y P) (hY4 : Integrable (fun ω ↦ (Y ω) ^ 4) P) :
    Integrable (fun ω ↦ (Y ω) ^ 2) P ∧
      Integrable (fun ω ↦ (Y ω) ^ 2 * Real.log ((Y ω) ^ 2)) P := by
  have h1_4 : Integrable (fun ω ↦ (1 : ℝ) + (Y ω) ^ 4) P := (integrable_const 1).add hY4
  refine ⟨h1_4.mono' (hY_meas.pow 2) (Eventually.of_forall fun ω ↦ ?_), ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg ((Y ω) ^ 2 - 1)]
  refine h1_4.mono'
    ((Real.continuous_mul_log.comp (continuous_pow 2)).comp_aestronglyMeasurable hY_meas)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  let y : ℝ := (Y ω) ^ 2
  have hy : 0 ≤ y := sq_nonneg _
  rw [show (Y ω) ^ 4 = y ^ 2 by dsimp [y]; ring]
  rcases eq_or_lt_of_le hy with h0 | hy_pos
  · have hY0 : Y ω = 0 := sq_eq_zero_iff.mp h0.symm
    simp [y, hY0]
  · rcases le_or_gt y 1 with hy1 | hy1
    · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hy_pos.le (Real.log_nonpos hy_pos.le hy1)),
        ← mul_neg, ← Real.log_inv]
      have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hy_pos))
        hy_pos.le
      rw [mul_sub, mul_inv_cancel₀ hy_pos.ne', mul_one] at h1
      dsimp [y] at *; linarith [sq_nonneg y]
    · rw [abs_of_pos (mul_pos hy_pos (Real.log_pos hy1))]
      have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy_pos) hy_pos.le
      dsimp [y] at *; nlinarith

private lemma entropy_sq_gaussianReal_one_pos' :
    0 < (gaussianReal 0 1).entropy (fun x : ℝ ↦ x ^ 2) := by
  have hp4_int : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' 4 (by simp)).integrable_norm_pow (by norm_num)).congr
      (Eventually.of_forall fun x ↦ by
        dsimp only [id_eq]
        rw [Real.norm_eq_abs, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring)
  obtain ⟨hg_int, hglog_int⟩ :=
    integrable_sq_and_sq_mul_log_of_pow_four measurable_id.aestronglyMeasurable hp4_int
  have hg0 : 0 ≤ᵐ[gaussianReal 0 1] fun x : ℝ ↦ x ^ 2 := Eventually.of_forall fun _ ↦ sq_nonneg _
  refine lt_of_le_of_ne (Measure.entropy_nonneg hg0 hg_int hglog_int) fun hzero ↦ ?_
  have hae := (Measure.entropy_eq_zero_iff_ae_eq_integral hg0 hg_int hglog_int).mp hzero.symm
  have hm1 : ∫ y : ℝ, y ^ 2 ∂(gaussianReal 0 1) = 1 := by simp [integral_sq_gaussianReal]
  rw [hm1] at hae
  have hp4_one : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 1 := by
    have h4 := hae.mono fun x hx ↦ by
      dsimp only at hx ⊢
      calc x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hx]; norm_num
    rw [integral_congr_ae h4, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hp4_three : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
    have h4 := integral_sub_pow_four_gaussianReal 0 1
    simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h4
    exact h4
  linarith

/-! ### 2. `L⁴` entropy perturbation around `N(0, 1)` -/

private lemma abs_sq_mul_log_sq_sub_le (s t : ℝ) :
    |t ^ 2 * Real.log (t ^ 2) - s ^ 2 * Real.log (s ^ 2)| ≤
      |t - s| * (6 + 12 * s ^ 2 + 12 * (t - s) ^ 2) := by
  have hylog : ∀ {y : ℝ}, 0 < y → y * |Real.log y| ≤ 1 + y ^ 2 := fun {y} hy ↦ by
    rcases le_or_gt y 1 with hy1 | hy1
    · rw [abs_of_nonpos (Real.log_nonpos hy.le hy1), ← Real.log_inv]
      have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hy)) hy.le
      rw [mul_sub, mul_inv_cancel₀ hy.ne', mul_one] at h1
      linarith [sq_nonneg y]
    · rw [abs_of_pos (Real.log_pos hy1)]
      have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy) hy.le
      nlinarith
  have hord : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      |y ^ 2 * Real.log (y ^ 2) - x ^ 2 * Real.log (x ^ 2)| ≤ (y - x) * (6 + 6 * y ^ 2) := by
    intro x y hx hxy
    rcases eq_or_lt_of_le (hx.trans hxy) with h0 | hy
    · have hy0 : y = 0 := h0.symm
      have hx0 : x = 0 := by linarith
      subst hy0 hx0; simp
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [zero_pow two_ne_zero, Real.log_zero, mul_zero, sub_zero, Real.log_pow]
      push_cast
      have h1 : |y ^ 2 * (2 * Real.log y)| = 2 * y * (y * |Real.log y|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y), abs_of_pos two_pos]; ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left (hylog hy) (by positivity : 0 ≤ 2 * y)
      have h3 : 0 ≤ 4 * y + 4 * y ^ 3 := by positivity
      linarith
    · have hlog_yx : 0 ≤ Real.log (y / x) ∧ Real.log (y / x) ≤ (y - x) / x := by
        refine ⟨Real.log_nonneg ((one_le_div hx_pos).mpr hxy), ?_⟩
        have h2 := Real.log_le_sub_one_of_pos (div_pos hy hx_pos)
        calc Real.log (y / x) ≤ y / x - 1 := h2
          _ = (y - x) / x := by field_simp [hx_pos.ne']
      have hid : y ^ 2 * Real.log (y ^ 2) - x ^ 2 * Real.log (x ^ 2) =
          2 * (y - x) * (y + x) * Real.log y + 2 * x ^ 2 * Real.log (y / x) := by
        rw [Real.log_pow, Real.log_pow, Real.log_div hy.ne' hx_pos.ne']; push_cast; ring
      rw [hid]
      have hterm1 : |2 * (y - x) * (y + x) * Real.log y| ≤ 4 * (y - x) * (1 + y ^ 2) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (sub_nonneg.mpr hxy),
          abs_of_pos (by linarith)]
        have ha : 2 * (y - x) * (y + x) ≤ 4 * (y - x) * y := by nlinarith
        have hb : 2 * (y - x) * (y + x) * |Real.log y| ≤
            4 * (y - x) * (y * |Real.log y|) :=
          (mul_le_mul_of_nonneg_right ha (abs_nonneg (Real.log y))).trans_eq (by ring)
        exact hb.trans (mul_le_mul_of_nonneg_left (hylog hy) (by linarith))
      have hterm2 : |2 * x ^ 2 * Real.log (y / x)| ≤ (y - x) * (1 + y ^ 2) := by
        rw [abs_of_nonneg (mul_nonneg (by positivity) hlog_yx.1)]
        have h1 : 2 * x ^ 2 * Real.log (y / x) ≤ 2 * x ^ 2 * ((y - x) / x) :=
          mul_le_mul_of_nonneg_left hlog_yx.2 (by positivity)
        have h2 : 2 * x ^ 2 * ((y - x) / x) = (y - x) * (2 * x) := by
          field_simp [hx_pos.ne']
        have h3 : (y - x) * (2 * x) ≤ (y - x) * (1 + y ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (y - 1)]) (sub_nonneg.mpr hxy)
        linarith
      have hsum := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
      have h4 : 0 ≤ (y - x) * (1 + y ^ 2) := mul_nonneg (sub_nonneg.mpr hxy) (by positivity)
      linarith
  let x : ℝ := min |s| |t|
  let y : ℝ := max |s| |t|
  have hy_bd : y ≤ |s| + |t - s| := by
    rcases le_total |s| |t| with h | h
    · dsimp [y]; rw [max_eq_right h]; linarith [abs_sub_abs_le_abs_sub t s]
    · dsimp [y]; rw [max_eq_left h]; linarith [abs_nonneg (t - s)]
  have hy_sq : y ^ 2 ≤ 2 * s ^ 2 + 2 * (t - s) ^ 2 := by
    have h1 := pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg s)) hy_bd 2
    nlinarith [sq_nonneg (|s| - |t - s|), sq_abs s, sq_abs (t - s)]
  have hyx_le : y - x ≤ |t - s| := by
    have h1 : y - x = |(|t| - |s|)| := by
      rcases le_total |s| |t| with h | h
      · simp only [x, y, min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      · simp only [x, y, min_eq_right h, max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    rw [h1]; exact abs_abs_sub_abs_le_abs_sub t s
  have hlhs : |t ^ 2 * Real.log (t ^ 2) - s ^ 2 * Real.log (s ^ 2)| =
      |y ^ 2 * Real.log (y ^ 2) - x ^ 2 * Real.log (x ^ 2)| := by
    rcases le_total |s| |t| with h | h
    · simp only [x, y, min_eq_left h, max_eq_right h, sq_abs]
    · simp only [x, y, min_eq_right h, max_eq_left h, sq_abs]; rw [abs_sub_comm]
  rw [hlhs]
  exact (hord (le_min (abs_nonneg s) (abs_nonneg t))
    ((min_le_left _ _).trans (le_max_left _ _))).trans
    (mul_le_mul hyx_le (by linarith) (by positivity) (abs_nonneg _))

private lemma abs_mul_log_le_two_mul_sub_one {m : ℝ} (hm : |m - 1| ≤ 1 / 2) :
    |m * Real.log m| ≤ 2 * |m - 1| := by
  have hm_lo : 1 / 2 ≤ m := by linarith [(abs_le.mp hm).1]
  have hm_pos : 0 < m := by linarith
  rcases le_or_gt 1 m with hm1 | hm1
  · rw [abs_of_nonneg (mul_nonneg hm_pos.le (Real.log_nonneg hm1)),
      abs_of_nonneg (sub_nonneg.mpr hm1)]
    nlinarith [Real.log_le_sub_one_of_pos hm_pos, (abs_le.mp hm).2]
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hm_pos.le (Real.log_nonpos hm_pos.le hm1.le)),
      abs_of_neg (sub_neg.mpr hm1)]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hm_pos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hm_pos.le
    rw [mul_sub, mul_inv_cancel₀ hm_pos.ne', mul_one] at hmul
    linarith

private lemma exists_entropy_sq_ge_half_of_sub_pow_four_le :
    ∃ δ_max > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X Z : Ω → ℝ},
      HasLaw Z (gaussianReal 0 1) P →
      AEStronglyMeasurable X P →
      Integrable (fun ω ↦ (X ω) ^ 4) P →
      ∫ ω, (X ω - Z ω) ^ 4 ∂P ≤ δ_max →
      (gaussianReal 0 1).entropy (fun z : ℝ ↦ z ^ 2) / 2 ≤ P.entropy (fun ω ↦ (X ω) ^ 2) := by
  let c_ent : ℝ := (gaussianReal 0 1).entropy (fun z : ℝ ↦ z ^ 2)
  have hc_pos : 0 < c_ent := entropy_sq_gaussianReal_one_pos'
  let r₁ : ℝ := c_ent / 9792
  let K₁ : ℝ := 1 / (4 * r₁) + 12
  let C₂ : ℝ := 4 * K₁ ^ 2 / c_ent + 3
  let ε₁ : ℝ := min (1 / 2) (c_ent / 16)
  let K₂ : ℝ := 1 + 2 / ε₁
  have hr₁_pos : 0 < r₁ := by positivity
  have hK₁_pos : 0 < K₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hK₂_pos : 0 < K₂ := by positivity
  let δ_max : ℝ := min (c_ent / (8 * C₂)) (ε₁ ^ 2 / (4 * K₂ ^ 2))
  refine ⟨δ_max, lt_min (by positivity) (by positivity), ?_⟩
  intro Ω _ P _ X Z hZ hX_meas hX4 hΔ4_le
  have hZ4 : Integrable (fun ω ↦ (Z ω) ^ 4) P := by
    have hp4 : Integrable (fun r : ℝ ↦ r ^ 4) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal' 4 (by simp)).integrable_norm_pow (by norm_num)).congr
        (Eventually.of_forall fun r ↦ by
          dsimp only [id_eq]
          rw [Real.norm_eq_abs, (by decide : Even 4).pow_abs])
    exact hZ.integrable_fun_comp hp4
  have hZ_meas : AEStronglyMeasurable Z P := hZ.aemeasurable.aestronglyMeasurable
  obtain ⟨hZ2, hZ2log⟩ := integrable_sq_and_sq_mul_log_of_pow_four hZ_meas hZ4
  obtain ⟨hX2, hX2log⟩ := integrable_sq_and_sq_mul_log_of_pow_four hX_meas hX4
  have hZ2_eq : ∫ ω, (Z ω) ^ 2 ∂P = 1 := by
    have hc := hZ.integral_comp (f := fun r : ℝ ↦ r ^ 2) (by fun_prop)
    have h2 : ∫ r : ℝ, r ^ 2 ∂(gaussianReal 0 1) = 1 := by simp [integral_sq_gaussianReal]
    exact hc.trans h2
  have hZ4_eq : ∫ ω, (Z ω) ^ 4 ∂P = 3 := by
    have hc := hZ.integral_comp (f := fun r : ℝ ↦ r ^ 4) (by fun_prop)
    have h4 := integral_sub_pow_four_gaussianReal 0 1
    simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h4
    exact hc.trans h4
  have hent_Z : P.entropy (fun ω ↦ (Z ω) ^ 2) = c_ent := by
    dsimp only [c_ent]
    rw [← hZ.map_eq]
    exact (Measure.entropy_map_of_aestronglyMeasurable hZ.aemeasurable
      (by rw [hZ.map_eq]; exact (continuous_pow 2).aestronglyMeasurable)
      (by rw [hZ.map_eq]
          exact (Real.continuous_mul_log.comp (continuous_pow 2)).aestronglyMeasurable)).symm
  let Δ : Ω → ℝ := fun ω ↦ X ω - Z ω
  have hΔ4 : Integrable (fun ω ↦ (Δ ω) ^ 4) P := by
    refine ((hX4.add hZ4).const_mul 8).mono' ((hX_meas.sub hZ_meas).pow 4)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h2 : (Δ ω) ^ 2 ≤ 2 * (X ω) ^ 2 + 2 * (Z ω) ^ 2 := by
      dsimp [Δ]; nlinarith [sq_nonneg (X ω + Z ω)]
    have h4 := pow_le_pow_left₀ (sq_nonneg (Δ ω)) h2 2
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg ((X ω) ^ 2 - (Z ω) ^ 2)]
  have h612_int : Integrable (fun ω ↦ (6 + 12 * (Z ω) ^ 2) ^ 2) P := by
    have hfn : (fun ω ↦ (6 + 12 * (Z ω) ^ 2) ^ 2) =
        fun ω ↦ 36 + 144 * (Z ω) ^ 2 + 144 * (Z ω) ^ 4 := by ext ω; ring
    rw [hfn]; exact ((integrable_const 36).add (hZ2.const_mul 144)).add (hZ4.const_mul 144)
  have h612_eq : ∫ ω, (6 + 12 * (Z ω) ^ 2) ^ 2 ∂P = 612 := by
    have hfn : (fun ω ↦ (6 + 12 * (Z ω) ^ 2) ^ 2) =
        fun ω ↦ 36 + 144 * (Z ω) ^ 2 + 144 * (Z ω) ^ 4 := by ext ω; ring
    rw [hfn,
      integral_add (f := fun ω ↦ 36 + 144 * (Z ω) ^ 2) (g := fun ω ↦ 144 * (Z ω) ^ 4)
        ((integrable_const 36).add (hZ2.const_mul 144)) (hZ4.const_mul 144),
      integral_add (f := fun _ ↦ (36 : ℝ)) (g := fun ω ↦ 144 * (Z ω) ^ 2)
        (integrable_const 36) (hZ2.const_mul 144),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
      hZ2_eq, hZ4_eq]
    norm_num
  have hpiece1 : |∫ ω, (X ω) ^ 2 * Real.log ((X ω) ^ 2) ∂P -
      ∫ ω, (Z ω) ^ 2 * Real.log ((Z ω) ^ 2) ∂P| ≤ c_ent / 4 := by
    let r₂ : ℝ := c_ent / (16 * K₁)
    have hr₂_pos : 0 < r₂ := by positivity
    have hpt : ∀ ω, |(X ω) ^ 2 * Real.log ((X ω) ^ 2) - (Z ω) ^ 2 * Real.log ((Z ω) ^ 2)| ≤
        r₁ * (6 + 12 * (Z ω) ^ 2) ^ 2 + (c_ent / 16 + C₂ * (Δ ω) ^ 4) := fun ω ↦ by
      have hmvt := abs_sq_mul_log_sq_sub_le (Z ω) (X ω)
      have ham1 := amgm_bound hr₁_pos (6 + 12 * (Z ω) ^ 2) |Δ ω|
      have ham2 := amgm_bound one_pos |Δ ω| ((Δ ω) ^ 2)
      have ham3 := amgm_bound hr₂_pos 1 ((Δ ω) ^ 2)
      rw [sq_abs] at ham1 ham2
      rw [mul_one, show ((Δ ω) ^ 2) ^ 2 = (Δ ω) ^ 4 by ring] at ham2
      rw [one_pow, mul_one, one_mul, show ((Δ ω) ^ 2) ^ 2 = (Δ ω) ^ 4 by ring] at ham3
      have hK1 : K₁ * (Δ ω) ^ 2 ≤ c_ent / 16 + (4 * K₁ ^ 2 / c_ent) * (Δ ω) ^ 4 := by
        have h1 := mul_le_mul_of_nonneg_left ham3 hK₁_pos.le
        have hkr : K₁ * r₂ = c_ent / 16 := by dsimp [r₂]; field_simp [hK₁_pos.ne']
        have hkd : K₁ / (4 * r₂) = 4 * K₁ ^ 2 / c_ent := by
          dsimp [r₂]; field_simp [hc_pos.ne', hK₁_pos.ne']; ring
        have hkd_mul : K₁ * ((Δ ω) ^ 4 / (4 * r₂)) = (4 * K₁ ^ 2 / c_ent) * (Δ ω) ^ 4 := by
          rw [← hkd]; ring
        rw [mul_add, hkr, hkd_mul] at h1
        exact h1
      have hexp : |X ω - Z ω| * (6 + 12 * (Z ω) ^ 2 + 12 * (X ω - Z ω) ^ 2) =
          (6 + 12 * (Z ω) ^ 2) * |Δ ω| + 12 * (|Δ ω| * (Δ ω) ^ 2) := by dsimp [Δ]; ring
      rw [hexp] at hmvt
      have hdiv1 : (Δ ω) ^ 2 / (4 * r₁) + 12 * (Δ ω) ^ 2 = K₁ * (Δ ω) ^ 2 := by dsimp [K₁]; ring
      have hC2eq : (4 * K₁ ^ 2 / c_ent) * (Δ ω) ^ 4 + 3 * (Δ ω) ^ 4 = C₂ * (Δ ω) ^ 4 := by
        dsimp [C₂]; ring
      linarith
    have hdom : Integrable (fun ω ↦
        r₁ * (6 + 12 * (Z ω) ^ 2) ^ 2 + (c_ent / 16 + C₂ * (Δ ω) ^ 4)) P :=
      (h612_int.const_mul r₁).add ((integrable_const _).add (hΔ4.const_mul C₂))
    rw [← integral_sub hX2log hZ2log]
    have hle := abs_integral_le_integral_abs.trans (integral_mono (hX2log.sub hZ2log).abs hdom hpt)
    dsimp only [Pi.sub_apply] at hle
    rw [integral_add (f := fun ω ↦ r₁ * (6 + 12 * (Z ω) ^ 2) ^ 2)
        (g := fun ω ↦ c_ent / 16 + C₂ * (Δ ω) ^ 4)
        (h612_int.const_mul r₁) ((integrable_const _).add (hΔ4.const_mul C₂)),
      integral_const_mul, h612_eq,
      integral_add (f := fun _ ↦ c_ent / 16) (g := fun ω ↦ C₂ * (Δ ω) ^ 4)
        (integrable_const _) (hΔ4.const_mul C₂),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hle
    have h612_val : r₁ * 612 = c_ent / 16 := by dsimp [r₁]; ring
    have hC2_le : C₂ * ∫ ω, (Δ ω) ^ 4 ∂P ≤ c_ent / 8 :=
      (mul_le_mul_of_nonneg_left (hΔ4_le.trans (min_le_left _ _)) hC₂_pos.le).trans_eq
        (by field_simp [hC₂_pos.ne'])
    linarith
  have hm_sub : |∫ ω, (X ω) ^ 2 ∂P - 1| ≤ ε₁ := by
    let r₃ : ℝ := ε₁ / (4 * K₂)
    have hr₃_pos : 0 < r₃ := by positivity
    have hpt : ∀ ω, |(X ω) ^ 2 - (Z ω) ^ 2| ≤
        (ε₁ / 2) * (Z ω) ^ 2 + (ε₁ / 4 + (K₂ ^ 2 / ε₁) * (Δ ω) ^ 4) := fun ω ↦ by
      have hid : (X ω) ^ 2 - (Z ω) ^ 2 = (Δ ω) ^ 2 + (Z ω) * (2 * Δ ω) := by dsimp [Δ]; ring
      have habs : |(X ω) ^ 2 - (Z ω) ^ 2| ≤ (Δ ω) ^ 2 + |Z ω| * (2 * |Δ ω|) := by
        rw [hid]
        exact (abs_add_le _ _).trans (by
          rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)])
      have ham_z := amgm_bound (by positivity : 0 < ε₁ / 2) |Z ω| (2 * |Δ ω|)
      rw [sq_abs, mul_pow, sq_abs] at ham_z
      have hdz : (2 ^ 2 * (Δ ω) ^ 2) / (4 * (ε₁ / 2)) = (2 / ε₁) * (Δ ω) ^ 2 := by
        field_simp [hε₁_pos.ne']; ring
      rw [hdz] at ham_z
      have ham_d := amgm_bound hr₃_pos 1 ((Δ ω) ^ 2)
      rw [one_pow, mul_one, one_mul, show ((Δ ω) ^ 2) ^ 2 = (Δ ω) ^ 4 by ring] at ham_d
      have hK2_mul : K₂ * (Δ ω) ^ 2 ≤ ε₁ / 4 + (K₂ ^ 2 / ε₁) * (Δ ω) ^ 4 := by
        have h1 := mul_le_mul_of_nonneg_left ham_d hK₂_pos.le
        have hkr : K₂ * r₃ = ε₁ / 4 := by dsimp [r₃]; field_simp [hK₂_pos.ne']
        have hkd : K₂ / (4 * r₃) = K₂ ^ 2 / ε₁ := by
          dsimp [r₃]; field_simp [hε₁_pos.ne', hK₂_pos.ne']
        have hkd_mul : K₂ * ((Δ ω) ^ 4 / (4 * r₃)) = (K₂ ^ 2 / ε₁) * (Δ ω) ^ 4 := by
          rw [← hkd]; ring
        rw [mul_add, hkr, hkd_mul] at h1
        exact h1
      have hlin : (Δ ω) ^ 2 + (2 / ε₁) * (Δ ω) ^ 2 = K₂ * (Δ ω) ^ 2 := by dsimp [K₂]; ring
      linarith
    have hdom : Integrable (fun ω ↦
        (ε₁ / 2) * (Z ω) ^ 2 + (ε₁ / 4 + (K₂ ^ 2 / ε₁) * (Δ ω) ^ 4)) P :=
      (hZ2.const_mul (ε₁ / 2)).add ((integrable_const _).add (hΔ4.const_mul _))
    rw [← hZ2_eq, ← integral_sub hX2 hZ2]
    have hle := abs_integral_le_integral_abs.trans (integral_mono (hX2.sub hZ2).abs hdom hpt)
    dsimp only [Pi.sub_apply] at hle
    rw [integral_add (f := fun ω ↦ (ε₁ / 2) * (Z ω) ^ 2)
        (g := fun ω ↦ ε₁ / 4 + (K₂ ^ 2 / ε₁) * (Δ ω) ^ 4)
        (hZ2.const_mul (ε₁ / 2)) ((integrable_const _).add (hΔ4.const_mul _)),
      integral_const_mul, hZ2_eq, mul_one,
      integral_add (f := fun _ ↦ ε₁ / 4) (g := fun ω ↦ (K₂ ^ 2 / ε₁) * (Δ ω) ^ 4)
        (integrable_const _) (hΔ4.const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hle
    have hK2_le : (K₂ ^ 2 / ε₁) * ∫ ω, (Δ ω) ^ 4 ∂P ≤ ε₁ / 4 :=
      (mul_le_mul_of_nonneg_left (hΔ4_le.trans (min_le_right _ _)) (by positivity)).trans_eq
        (by field_simp [hε₁_pos.ne', hK₂_pos.ne'])
    linarith
  have hpiece2 : |(∫ ω, (X ω) ^ 2 ∂P) * Real.log (∫ ω, (X ω) ^ 2 ∂P)| ≤ c_ent / 8 :=
    (abs_mul_log_le_two_mul_sub_one (hm_sub.trans (min_le_left _ _))).trans
      (by linarith [min_le_right (1 / 2) (c_ent / 16)])
  dsimp only [c_ent] at hent_Z
  have hc_ent_int : c_ent = ∫ ω, (Z ω) ^ 2 * Real.log ((Z ω) ^ 2) ∂P := by
    dsimp only [c_ent]
    rw [← hent_Z, Measure.entropy_def, hZ2_eq, Real.log_one, mul_zero, sub_zero]
  rw [← hent_Z, Measure.entropy_def, Measure.entropy_def, hZ2_eq, Real.log_one, mul_zero, sub_zero]
  have htri : |((∫ ω, (X ω) ^ 2 * Real.log ((X ω) ^ 2) ∂P) -
        (∫ ω, (X ω) ^ 2 ∂P) * Real.log (∫ ω, (X ω) ^ 2 ∂P)) -
      ∫ ω, (Z ω) ^ 2 * Real.log ((Z ω) ^ 2) ∂P| ≤ c_ent / 2 := by
    rw [show ((∫ ω, (X ω) ^ 2 * Real.log ((X ω) ^ 2) ∂P) -
          (∫ ω, (X ω) ^ 2 ∂P) * Real.log (∫ ω, (X ω) ^ 2 ∂P)) -
        ∫ ω, (Z ω) ^ 2 * Real.log ((Z ω) ^ 2) ∂P =
        (∫ ω, (X ω) ^ 2 * Real.log ((X ω) ^ 2) ∂P -
          ∫ ω, (Z ω) ^ 2 * Real.log ((Z ω) ^ 2) ∂P) -
        (∫ ω, (X ω) ^ 2 ∂P) * Real.log (∫ ω, (X ω) ^ 2 ∂P) by ring]
    exact (abs_sub _ _).trans (by linarith)
  linarith [(abs_le.mp htri).1, hc_ent_int]

/-! ### 3. Parameter bounds, OU variance estimates, and `L⁴` SPDE comparison -/

private lemma cylPartialDeriv_proj_zero (z : Fin 1 → ℝ) :
    cylPartialDeriv (fun w : Fin 1 → ℝ ↦ w 0) 0 z = 1 := by
  rw [cylPartialDeriv_apply]
  have hd : HasFDerivAt (fun w : Fin 1 → ℝ ↦ w 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  rw [hd.fderiv]; simp

private lemma cylPartialDeriv_proj_zero_bdd :
    ∃ C, ∀ i z, |cylPartialDeriv (fun w : Fin 1 → ℝ ↦ w 0) i z| ≤ C :=
  ⟨1, fun i z ↦ by rw [Subsingleton.elim i 0, cylPartialDeriv_proj_zero]; norm_num⟩

private lemma isCompactlySupportedSmooth01_zero : IsCompactlySupportedSmooth01 (0 : ℝ → ℝ) :=
  ⟨contDiff_const, by rw [tsupport, Function.support_zero, closure_empty]; exact empty_subset _⟩

private lemma toStateSpaceOfCont_zero (h : Continuous (0 : ℝ → ℝ)) :
    toStateSpaceOfCont (0 : ℝ → ℝ) h = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_toStateSpaceOfCont h,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with y h1 h2
  rw [h1, h2]

private lemma cRenormConst_singleton_pos_and_le {T : ℝ} (hT : 48 ≤ T) :
    Real.sqrt (8 * π) * cHatBoundMax (![1 / 2] : Fin 1 → ℝ) < T ∧
      0 < cRenormConst 1 1 (T ^ 10) ![1 / 2] T ∧
      cRenormConst 1 1 (T ^ 10) ![1 / 2] T ≤ 12 / T ^ 10 := by
  have hT_pos : 0 < T := by linarith
  have hsup : cHatBoundMax (![1 / 2] : Fin 1 → ℝ) = cHatBound (![1 / 2] : Fin 1 → ℝ) 0 := by
    rw [cHatBoundMax_apply]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i; exact le_rfl)
      (Finset.le_sup' (cHatBound (![1 / 2] : Fin 1 → ℝ)) (Finset.mem_univ 0))
  have hcb : Real.sqrt (8 * π) * cHatBound (![1 / 2] : Fin 1 → ℝ) 0 = cSelfConst (1 / 2) := by
    rw [cHatBound_apply]
    have he : Finset.univ.erase (0 : Fin 1) = ∅ := by decide
    simp only [he, Finset.sum_empty, Matrix.cons_val_zero, add_zero, tsub_self, Nat.cast_zero,
      mul_zero]
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hC_eq : Real.sqrt (8 * π) * cHatBoundMax (![1 / 2] : Fin 1 → ℝ) = cSelfConst (1 / 2) := by
    rw [hsup, hcb]
  have hC_pos : 0 < cSelfConst (1 / 2) := cSelfConst_pos (1 / 2)
  have hC_lt24 : cSelfConst (1 / 2) < 24 := by
    rw [cSelfConst_apply]
    have hpi : π < 3.15 := Real.pi_lt_d2
    nlinarith [pi_pos]
  have hfac2_pos : 0 < (T + cSelfConst (1 / 2)) / (T - cSelfConst (1 / 2)) :=
    div_pos (by linarith [hC_pos]) (by linarith)
  have hfac2_le3 : (T + cSelfConst (1 / 2)) / (T - cSelfConst (1 / 2)) ≤ 3 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hγ_ge : (10 : ℝ) ≤ T ^ 10 := by
    have h2 : (2 : ℝ) ^ 10 ≤ T ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
    linarith
  have hγ_pos : 0 < T ^ 10 := by positivity
  let E : ℝ := T - T ^ 10 * T - 1 + 4
  have hE_le : E ≤ -(T ^ 10 * T / 2) := by dsimp [E]; nlinarith
  have hE_neg : E < 0 := by linarith [show 0 < T ^ 10 * T / 2 by positivity]
  have hq_pos : 0 < (Real.exp E - 1) / E :=
    div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hE_neg)) hE_neg
  have hq_le : (Real.exp E - 1) / E ≤ 2 / (T ^ 10 * T) := by
    rw [show (Real.exp E - 1) / E = (1 - Real.exp E) / (-E) by field_simp [hE_neg.ne]; ring]
    have hE_den : T ^ 10 * T / 2 ≤ -E := by linarith
    exact (div_le_div_of_nonneg_right (by linarith [Real.exp_pos E]) (by linarith)).trans
      ((div_le_div_of_nonneg_left zero_le_one (by positivity) hE_den).trans_eq
        (by field_simp [hT_pos.ne', hγ_pos.ne']))
  have hfac1_pos : 0 < 2 * (T * (Real.exp E - 1) / E) := by
    rw [mul_div_assoc]; exact mul_pos two_pos (mul_pos hT_pos hq_pos)
  have hfac1_le : 2 * (T * (Real.exp E - 1) / E) ≤ 4 / T ^ 10 := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_le hT_pos.le)
      zero_le_two).trans_eq (by field_simp [hT_pos.ne', hγ_pos.ne']; ring)
  refine ⟨by rw [hC_eq]; linarith, ?_, ?_⟩
  · rw [cRenormConst_apply, hC_eq]
    simp only [Nat.cast_one, one_pow, mul_one, one_mul, sub_self, Real.rpow_zero]
    exact mul_pos hfac1_pos hfac2_pos
  · rw [cRenormConst_apply, hC_eq]
    simp only [Nat.cast_one, one_pow, mul_one, one_mul, sub_self, Real.rpow_zero]
    exact (mul_le_mul hfac1_le hfac2_le3 hfac2_pos.le (by positivity)).trans_eq (by ring)

private lemma sin_odd_half_sq (j : ℕ) : (sineModeIterDeriv 0 (2 * j) (1 / 2)) ^ 2 = 2 := by
  rw [sineModeIterDeriv_zero, mul_pow, Real.sq_sqrt zero_le_two,
    show (((2 * j : ℕ) : ℝ) + 1) * π * (1 / 2) = (j : ℝ) * π + π / 2 by push_cast; ring,
    Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
  rcases neg_one_pow_eq_or ℝ j with h1 | h1 <;> rw [h1] <;> norm_num

private lemma summable_and_tsum_sineMode_sq_mul_ouModeVar_le {K M γ_lin ρ : ℝ} (hK : 0 < K)
    (hM : M ≠ 0) (hρ : 0 < ρ) (hdamp0 : 0 < ouModeDamping K M γ_lin 0) (s : ℝ≥0) (y : ℝ) :
    Summable (fun k : ℕ ↦
        (sineModeIterDeriv 0 k y) ^ 2 * (ouModeVar K M γ_lin ρ (s : ℝ) k : ℝ)) ∧
      (∑' k : ℕ, (sineModeIterDeriv 0 k y) ^ 2 * (ouModeVar K M γ_lin ρ (s : ℝ) k : ℝ)) ≤
        trQ ρ / ouModeDamping K M γ_lin 0 := by
  have hs_tr : Summable fun k : ℕ ↦ Real.exp (-2 * dirichletEig k * ρ) :=
    (summable_exp_neg_dirichletEig (by positivity : 0 < 2 * ρ)).congr fun k ↦ by congr 1; ring
  have hpt : ∀ k : ℕ,
      (sineModeIterDeriv 0 k y) ^ 2 * (ouModeVar K M γ_lin ρ (s : ℝ) k : ℝ) ≤
        (1 / ouModeDamping K M γ_lin 0) * Real.exp (-2 * dirichletEig k * ρ) := fun k ↦ by
    have hsin_sq : (sineModeIterDeriv 0 k y) ^ 2 ≤ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _)
        (by simpa using abs_sineModeIterDeriv_le 0 k y) 2
      rwa [sq_abs, Real.sq_sqrt zero_le_two] at hsq
    have hd_k := ouModeDamping_pos_of_zero_pos hK hM hdamp0 k
    have hd_ge : ouModeDamping K M γ_lin 0 ≤ ouModeDamping K M γ_lin k := by
      rw [ouModeDamping_apply, ouModeDamping_apply, spdeEigenvalue_apply, spdeEigenvalue_apply]
      have hle : dirichletEig 0 ≤ dirichletEig k := by
        rw [dirichletEig_apply, Nat.cast_zero, zero_add, one_mul]; exact pi_sq_le_dirichletEig k
      linarith [mul_le_mul_of_nonneg_left hle (div_nonneg hK.le (by positivity) : 0 ≤
        K / (4 * M ^ 2))]
    have hv_le : (ouModeVar K M γ_lin ρ (s : ℝ) k : ℝ) ≤
        Real.exp (-2 * dirichletEig k * ρ) / (2 * ouModeDamping K M γ_lin 0) := by
      rw [ouModeVar_apply, coe_ornsteinUhlenbeckVar hd_k s.coe_nonneg, ouModeSigma_apply]
      have hexp_sq : (Real.exp (-dirichletEig k * ρ)) ^ 2 = Real.exp (-2 * dirichletEig k * ρ) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h1m : 1 - Real.exp (-2 * ouModeDamping K M γ_lin k * (s : ℝ)) ≤ 1 := by
        linarith [Real.exp_pos (-2 * ouModeDamping K M γ_lin k * (s : ℝ))]
      rw [hexp_sq]
      exact (mul_le_of_le_one_right (div_nonneg (Real.exp_pos _).le (by positivity)) h1m).trans
        (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith))
    exact (mul_le_mul hsin_sq hv_le (ouModeVar _ _ _ _ _ _).coe_nonneg zero_le_two).trans_eq
      (by field_simp [hdamp0.ne'])
  have hs_lhs := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt (hs_tr.mul_left _)
  refine ⟨hs_lhs, (hs_lhs.tsum_le_tsum hpt (hs_tr.mul_left _)).trans_eq ?_⟩
  rw [tsum_mul_left, trQ_def]; ring

private lemma renormParam_bounds {N : ℕ} (hN : 100 ≤ N) :
    let T : ℝ≥0 := ((64 * N ^ 2 : ℕ) : ℝ≥0)
    let ε_T : ℝ := 1 / (T : ℝ)
    let γ_star : ℝ := (T : ℝ) ^ 10
    (T : ℝ) = 64 * (N : ℝ) ^ 2 ∧ (100 : ℝ) ≤ (T : ℝ) ∧ (0 : ℝ) < (T : ℝ) ∧
      0 < ε_T ∧ ε_T ≤ 1 ∧ (10 : ℝ) ≤ γ_star := by
  intro T ε_T γ_star
  have hT_eq : (T : ℝ) = 64 * (N : ℝ) ^ 2 := by dsimp [T]; push_cast; ring
  have hT_ge : (100 : ℝ) ≤ (T : ℝ) := by
    have : (100 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hε_pos : 0 < ε_T := div_pos one_pos hT_pos
  have hε_le1 : ε_T ≤ 1 := div_le_one_of_le₀ (by linarith) hT_pos.le
  have hγ_ge : (10 : ℝ) ≤ γ_star := by
    have : (2 : ℝ) ^ 10 ≤ (T : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
    linarith
  exact ⟨hT_eq, hT_ge, hT_pos, hε_pos, hε_le1, hγ_ge⟩

private lemma ou_var_bounds_of_N {N : ℕ} (hN : 100 ≤ N) :
    let T : ℝ≥0 := ((64 * N ^ 2 : ℕ) : ℝ≥0)
    let ε_T : ℝ := 1 / (T : ℝ)
    let γ_star : ℝ := (T : ℝ) ^ 10
    let γ_lin : ℝ := γ_star + ε_T - 1
    let v_NN : ℝ≥0 → ℝ → ℝ≥0 := fun s y ↦ NNReal.mk
      (∑' k : ℕ, ((NNReal.mk ((sineModeIterDeriv 0 k y) ^ 2) (sq_nonneg _) *
        ouModeVar ε_T (T : ℝ) γ_lin ε_T (s : ℝ) k : ℝ≥0) : ℝ))
      (tsum_nonneg fun _ ↦ NNReal.coe_nonneg _)
    0 < ouModeDamping ε_T (T : ℝ) γ_lin 0 ∧
      (∀ (s : ℝ≥0) (y : ℝ), (v_NN s y : ℝ) ≤ 1 / (6 * (T : ℝ) ^ 9)) ∧
      ((N : ℝ) * (Real.exp (-2) / 4) / γ_star ≤ (v_NN T (1 / 2) : ℝ) ∧
        0 < (v_NN T (1 / 2) : ℝ)) := by
  intro T ε_T γ_star γ_lin v_NN
  have hP : (T : ℝ) = 64 * (N : ℝ) ^ 2 ∧ (100 : ℝ) ≤ (T : ℝ) ∧ (0 : ℝ) < (T : ℝ) ∧
      0 < ε_T ∧ ε_T ≤ 1 ∧ (10 : ℝ) ≤ γ_star := renormParam_bounds hN
  rcases hP with ⟨hT_eq, hT_ge, hT_pos, hε_pos, hε_le1, hγ_ge⟩
  have hdamp0_ge : γ_star / 2 ≤ ouModeDamping ε_T (T : ℝ) γ_lin 0 := by
    rw [ouModeDamping_apply]; linarith [spdeEigenvalue_nonneg hε_pos.le (T : ℝ) 0, hγ_ge]
  have hdamp0_pos : 0 < ouModeDamping ε_T (T : ℝ) γ_lin 0 := by linarith
  refine ⟨hdamp0_pos, fun s y ↦ ?_, ?_⟩
  · have hsum := (summable_and_tsum_sineMode_sq_mul_ouModeVar_le
      hε_pos hT_pos.ne' hε_pos hdamp0_pos s y).2
    have htr_T : trQ ε_T ≤ (T : ℝ) / 12 :=
      (trQ_le hε_pos).trans_eq (by dsimp [ε_T]; field_simp [hT_pos.ne'])
    have hq_le := (div_le_div_of_nonneg_right htr_T hdamp0_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hdamp0_ge)
    have hrhs_eq : ((T : ℝ) / 12) / (γ_star / 2) = 1 / (6 * (T : ℝ) ^ 9) := by
      dsimp [γ_star]; field_simp [hT_pos.ne']; ring
    simpa [v_NN] using hsum.trans (hq_le.trans_eq hrhs_eq)
  · have hs_v := (summable_and_tsum_sineMode_sq_mul_ouModeVar_le
      hε_pos hT_pos.ne' hε_pos hdamp0_pos T (1 / 2)).1
    let oddSet : Finset ℕ := (Finset.range N).image (fun j ↦ 2 * j)
    have hcard : oddSet.card = N := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
    have hterm_ge : ∀ k ∈ oddSet, (Real.exp (-2) / 4) / γ_star ≤
        (sineModeIterDeriv 0 k (1 / 2)) ^ 2 *
          (ouModeVar ε_T (T : ℝ) γ_lin ε_T (T : ℝ) k : ℝ) := fun k hk ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      have hjN : j < N := Finset.mem_range.mp hj
      rw [sin_odd_half_sq j]
      have heig_le : dirichletEig (2 * j) ≤ (T : ℝ) := by
        rw [dirichletEig_apply]
        have hj_r : ((2 * j : ℕ) : ℝ) + 1 ≤ 2 * (N : ℝ) := by
          exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * N)
        have hlin : (((2 * j : ℕ) : ℝ) + 1) * π ≤ 8 * (N : ℝ) := by
          nlinarith [Real.pi_lt_four, pi_pos]
        linarith [pow_le_pow_left₀ (by positivity) hlin 2]
      have heig_ε : dirichletEig (2 * j) * ε_T ≤ 1 := by
        dsimp [ε_T]; rwa [mul_one_div, div_le_one hT_pos]
      have hspde_le1 : spdeEigenvalue ε_T (T : ℝ) (2 * j) ≤ 1 := by
        rw [spdeEigenvalue_apply]
        have h1 := mul_le_mul_of_nonneg_left heig_le (by positivity : 0 ≤ ε_T / (4 * (T : ℝ) ^ 2))
        have h2 : ε_T / (4 * (T : ℝ) ^ 2) * (T : ℝ) = 1 / (4 * (T : ℝ) ^ 2) := by
          dsimp [ε_T]; field_simp [hT_pos.ne']
        have h3 : 1 / (4 * (T : ℝ) ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
        linarith
      have hd_k := ouModeDamping_pos_of_zero_pos hε_pos hT_pos.ne' hdamp0_pos (2 * j)
      have hd_ge1 : 1 ≤ ouModeDamping ε_T (T : ℝ) γ_lin (2 * j) := by
        rw [ouModeDamping_apply]; linarith [spdeEigenvalue_nonneg hε_pos.le (T : ℝ) (2 * j),
          hγ_ge, hε_le1]
      have hd_le_γ : ouModeDamping ε_T (T : ℝ) γ_lin (2 * j) ≤ γ_star := by
        rw [ouModeDamping_apply]; dsimp [γ_lin]; linarith
      have hexp_sig : Real.exp (-2) ≤ (ouModeSigma ε_T (2 * j)) ^ 2 := by
        rw [ouModeSigma_apply, ← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; nlinarith
      have hexp_damp : 1 / 2 ≤
          1 - Real.exp (-2 * ouModeDamping ε_T (T : ℝ) γ_lin (2 * j) * (T : ℝ)) := by
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        have he2 : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have hm := Real.exp_le_exp.mpr
          (by nlinarith : -2 * ouModeDamping ε_T (T : ℝ) γ_lin (2 * j) * (T : ℝ) ≤ -2)
        linarith
      rw [ouModeVar_apply, coe_ornsteinUhlenbeckVar hd_k T.coe_nonneg]
      have hdiv_ge : Real.exp (-2) / (2 * γ_star) ≤
          (ouModeSigma ε_T (2 * j)) ^ 2 / (2 * ouModeDamping ε_T (T : ℝ) γ_lin (2 * j)) :=
        (div_le_div_of_nonneg_right hexp_sig (by positivity)).trans
          (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
      calc (Real.exp (-2) / 4) / γ_star
          ≤ (Real.exp (-2) / 2) / γ_star :=
            div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by norm_num))
              (by positivity)
        _ = 2 * ((Real.exp (-2) / (2 * γ_star)) * (1 / 2)) := by ring
        _ ≤ 2 * (((ouModeSigma ε_T (2 * j)) ^ 2 /
              (2 * ouModeDamping ε_T (T : ℝ) γ_lin (2 * j))) *
              (1 - Real.exp (-2 * ouModeDamping ε_T (T : ℝ) γ_lin (2 * j) * (T : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hdiv_ge hexp_damp (by norm_num) (by positivity)) zero_le_two
    have hlow : (N : ℝ) * (Real.exp (-2) / 4) / γ_star ≤ (v_NN T (1 / 2) : ℝ) := by
      calc (N : ℝ) * (Real.exp (-2) / 4) / γ_star
          = ∑ _k ∈ oddSet, (Real.exp (-2) / 4) / γ_star := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
        _ ≤ ∑ k ∈ oddSet, (sineModeIterDeriv 0 k (1 / 2)) ^ 2 *
              (ouModeVar ε_T (T : ℝ) γ_lin ε_T (T : ℝ) k : ℝ) := Finset.sum_le_sum hterm_ge
        _ ≤ (v_NN T (1 / 2) : ℝ) := by
            simpa [v_NN] using hs_v.sum_le_tsum oddSet fun _ _ ↦ by positivity
    exact ⟨hlow, lt_of_lt_of_le (by positivity) hlow⟩

private lemma integral_pow_20_spdePointwise_one_zero_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {δ : ℝ} (hδ : 0 < δ) {γ_lin K M ρ : ℝ}
    (hK : 0 < K) (hM : M ≠ 0) (hρ : 0 < ρ) (hdamp0 : 0 < ouModeDamping K M γ_lin 0)
    (s : ℝ≥0) (y : ℝ) {B_v : ℝ} (hv_le : (∑' k : ℕ, (sineModeIterDeriv 0 k y) ^ 2 *
      (ouModeVar K M γ_lin ρ (s : ℝ) k : ℝ)) ≤ B_v) :
    let X₀ : Ω → ℝ := fun ω ↦ spdePointwise 1 δ γ_lin K M ρ 0 B s ω y
    let M₂₀ : ℝ := ∫ r : ℝ, r ^ 20 ∂(gaussianReal 0 1)
    Integrable (fun ω ↦ (X₀ ω) ^ 20) P ∧ ∫ ω, (X₀ ω) ^ 20 ∂P ≤ B_v ^ 10 * M₂₀ := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  intro X₀ M₂₀
  have hlaw := hasLaw_spdePointwise_one_zero hB hδ hK hM hρ s hdamp0 y
  let v_term : ℕ → ℝ≥0 := fun k ↦
    NNReal.mk ((sineModeIterDeriv 0 k y) ^ 2) (sq_nonneg _) * ouModeVar K M γ_lin ρ (s : ℝ) k
  let v_tot : ℝ≥0 := NNReal.mk (∑' k : ℕ, (v_term k : ℝ))
    (tsum_nonneg fun k ↦ (v_term k).coe_nonneg)
  have hM20_nn : 0 ≤ M₂₀ := integral_nonneg fun r ↦ Even.pow_nonneg (by decide) r
  have hp20_v : Integrable (fun r : ℝ ↦ r ^ 20) (gaussianReal 0 v_tot) :=
    ((memLp_id_gaussianReal' 20 (by simp) (μ := (0 : ℝ)) (v := v_tot)).integrable_norm_pow
      (by norm_num)).congr (Eventually.of_forall fun r ↦ by
        dsimp only [id_eq]; rw [Real.norm_eq_abs, (by decide : Even 20).pow_abs])
  refine ⟨hlaw.integrable_fun_comp hp20_v, ?_⟩
  have hscale : (gaussianReal 0 1).map (fun r : ℝ ↦ Real.sqrt (v_tot : ℝ) * r) =
      gaussianReal 0 v_tot := by
    rw [gaussianReal_map_const_mul, mul_zero]; congr 1; apply NNReal.eq
    simp [Real.sq_sqrt v_tot.coe_nonneg]
  have hint_eq : ∫ ω, (X₀ ω) ^ 20 ∂P = (v_tot : ℝ) ^ 10 * M₂₀ := by
    rw [← integral_map hlaw.aemeasurable (continuous_pow 20).aestronglyMeasurable, hlaw.map_eq,
      ← hscale, integral_map (by fun_prop : Continuous fun r : ℝ ↦
        Real.sqrt (v_tot : ℝ) * r).measurable.aemeasurable (continuous_pow 20).aestronglyMeasurable]
    have hfn : (fun r : ℝ ↦ (Real.sqrt (v_tot : ℝ) * r) ^ 20) =
        fun r ↦ (v_tot : ℝ) ^ 10 * r ^ 20 := by
      ext r; rw [mul_pow, show Real.sqrt (v_tot : ℝ) ^ 20 = ((Real.sqrt (v_tot : ℝ)) ^ 2) ^ 10 by
        ring, Real.sq_sqrt v_tot.coe_nonneg]
    rw [hfn, integral_const_mul]
  rw [hint_eq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v_tot.coe_nonneg hv_le 10) hM20_nn

private lemma spdeDriftFun_sub_linear_pow_four_le {T_r γ_star : ℝ} (hT : 2 ≤ T_r) (r : ℝ) :
    let ε_T : ℝ := 1 / T_r
    let γ_lin : ℝ := γ_star + ε_T - 1
    (spdeDriftFun ε_T ε_T γ_star ε_T r - spdeDriftFun 1 ε_T γ_lin ε_T r) ^ 4 ≤
      2 ^ 24 * T_r ^ 4 * r ^ 20 := by
  intro ε_T γ_lin
  have hT_pos : 0 < T_r := by linarith
  have hε_pos : 0 < ε_T := div_pos one_pos hT_pos
  have hε_le1 : ε_T ≤ 1 := (div_le_one_of_le₀ (by linarith) hT_pos.le)
  have hrhs_nn : 0 ≤ (2 : ℝ) ^ 24 * T_r ^ 4 * r ^ 20 :=
    mul_nonneg (by positivity) (Even.pow_nonneg (by decide) r)
  rcases le_or_gt |r| (1 / 2) with hr | hr
  · have hle : |r| ≤ 1 - ε_T := by
      have hε_le2 : ε_T ≤ 1 / 2 := by
        dsimp [ε_T]; exact one_div_le_one_div_of_le (by norm_num) hT
      linarith
    have heq : spdeDriftFun ε_T ε_T γ_star ε_T r - spdeDriftFun 1 ε_T γ_lin ε_T r = 0 := by
      rw [spdeDriftFun_eq_linear_of_abs_le hε_pos hε_pos hε_le1 hle, spdeDriftFun_apply,
        drift_one ε_T γ_lin hε_pos]
      dsimp [γ_lin]; ring
    rw [heq, zero_pow (by norm_num)]; exact hrhs_nn
  · have hlin_eq : spdeDriftFun 1 ε_T γ_lin ε_T r = (2 * ε_T + 1 - γ_star - ε_T) * r := by
      rw [spdeDriftFun_apply, drift_one ε_T γ_lin hε_pos]; dsimp [γ_lin]; ring
    rw [hlin_eq]
    have hbd := abs_spdeDriftFun_sub_linear_le (γ := γ_star) hε_pos hε_le1 hε_pos (K := ε_T) (x :=
      r)
    have hε_inv : ε_T⁻¹ = T_r := by dsimp [ε_T]; rw [one_div, inv_inv]
    rw [hε_inv] at hbd
    have h4 : (spdeDriftFun ε_T ε_T γ_star ε_T r - (2 * ε_T + 1 - γ_star - ε_T) * r) ^ 4 ≤
        16 * T_r ^ 4 * r ^ 4 := by
      rw [← (by decide : Even 4).pow_abs]
      calc |spdeDriftFun ε_T ε_T γ_star ε_T r - (2 * ε_T + 1 - γ_star - ε_T) * r| ^ 4
          ≤ (2 * T_r * |r|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hbd 4
        _ = 16 * T_r ^ 4 * r ^ 4 := by
            rw [mul_pow, mul_pow, (by decide : Even 4).pow_abs]; ring
    have h1_le : (1 : ℝ) ≤ 2 ^ 16 * r ^ 16 := by
      have h2r : 1 ≤ (2 * |r|) ^ 16 := one_le_pow₀ (by linarith)
      rwa [mul_pow, (by decide : Even 16).pow_abs] at h2r
    calc (spdeDriftFun ε_T ε_T γ_star ε_T r - (2 * ε_T + 1 - γ_star - ε_T) * r) ^ 4
        ≤ (16 * T_r ^ 4 * r ^ 4) * (2 ^ 16 * r ^ 16) := by nlinarith [h1_le]
      _ = 2 ^ 20 * T_r ^ 4 * r ^ 20 := by ring
      _ ≤ 2 ^ 24 * T_r ^ 4 * r ^ 20 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
            (Even.pow_nonneg (by decide) r)

private lemma sineSeriesEval_sub_sq_le_agmon {u v : StateSpace}
    (hu : IsSmoothDirichletState u) (hv : IsSmoothDirichletState v)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {α : ℝ} (hα : 0 < α) :
    (sineSeriesEval u x - sineSeriesEval v x) ^ 2 ≤
      α * ‖u - v‖ ^ 2 +
        α⁻¹ * (2 * (∫ y in (0 : ℝ)..1, (deriv (sineSeriesEval u) y) ^ 2) +
          2 * ∫ y in (0 : ℝ)..1, (deriv (sineSeriesEval v) y) ^ 2) := by
  have huv : IsSmoothDirichletState (u - v) := fun m ↦ by
    rw [sineBasis.inSpectralSpace_iff]
    have hu_m := (sineBasis.inSpectralSpace_iff dirichletEig (m : ℝ) u).mp (hu m)
    have hv_m := (sineBasis.inSpectralSpace_iff dirichletEig (m : ℝ) v).mp (hv m)
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _))
      (fun k ↦ ?_) ((hu_m.mul_left 2).add (hv_m.mul_left 2))
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply]
    have hsq : (sineBasis.repr u k - sineBasis.repr v k) ^ 2 ≤
        2 * (sineBasis.repr u k) ^ 2 + 2 * (sineBasis.repr v k) ^ 2 := by
      nlinarith [sq_nonneg (sineBasis.repr u k + sineBasis.repr v k)]
    exact (mul_le_mul_of_nonneg_left hsq
      (Real.rpow_nonneg (dirichletEig_nonneg k) (m : ℝ))).trans_eq (by ring)
  have hw_eq : ∀ z : ℝ, sineSeriesEval (u - v) z = sineSeriesEval u z - sineSeriesEval v z := by
    have hsm : ∀ w : StateSpace, IsSmoothDirichletState w → ∀ z : ℝ,
        Summable fun k : ℕ ↦ sineBasis.repr w k * sineModeIterDeriv 0 k z := fun w hw z ↦ by
      have hs0 := (summable_and_tsum_abs_repr_mul_pow_le 0 (hw 1)).1
      simp only [pow_zero, mul_one] at hs0
      refine Summable.of_norm_bounded (hs0.mul_left (Real.sqrt 2)) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (by simpa using abs_sineModeIterDeriv_le 0 k z)
        (abs_nonneg _)).trans_eq (by ring)
    intro z
    have h_uv := (contDiff_and_iterate_deriv_sineSeriesEval huv).2 0 z
    have h_u := (contDiff_and_iterate_deriv_sineSeriesEval hu).2 0 z
    have h_v := (contDiff_and_iterate_deriv_sineSeriesEval hv).2 0 z
    simp only [Function.iterate_zero, id_eq] at h_uv h_u h_v
    rw [h_uv, h_u, h_v, ← (hsm u hu z).tsum_sub (hsm v hv z)]
    exact tsum_congr fun k ↦ by rw [map_sub, lp.coeFn_sub, Pi.sub_apply, sub_mul]
  have hw_cd : ContDiff ℝ 1 (sineSeriesEval (u - v)) :=
    (contDiff_and_iterate_deriv_sineSeriesEval huv).1.of_le (by exact_mod_cast le_top)
  have hw0 : sineSeriesEval (u - v) 0 = 0 := by
    have h0 := (contDiff_and_iterate_deriv_sineSeriesEval huv).2 0 0
    simp only [Function.iterate_zero, id_eq, sineModeIterDeriv_zero, mul_zero, Real.sin_zero,
      tsum_zero] at h0
    exact h0
  have hagmon := sq_le_two_mul_sqrt_integral_sq_mul_sqrt_integral_deriv_sq hw_cd hw0 hx
  have hnorm_uv : ∫ y in (0 : ℝ)..1, (sineSeriesEval (u - v) y) ^ 2 = ‖u - v‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← real_inner_self_eq_norm_sq, L2.inner_def (u - v) (u - v)]
    refine integral_congr_ae ((sineSeriesEval_ae_eq (huv 1)).mono fun y hy ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]; rw [hy, sq]
  rw [hnorm_uv] at hagmon
  have hDw_le : ∫ y in (0 : ℝ)..1, (deriv (sineSeriesEval (u - v)) y) ^ 2 ≤
      2 * (∫ y in (0 : ℝ)..1, (deriv (sineSeriesEval u) y) ^ 2) +
        2 * ∫ y in (0 : ℝ)..1, (deriv (sineSeriesEval v) y) ^ 2 := by
    have hcd_u : ContDiff ℝ 1 (sineSeriesEval u) :=
      (contDiff_and_iterate_deriv_sineSeriesEval hu).1.of_le (by exact_mod_cast le_top)
    have hcd_v : ContDiff ℝ 1 (sineSeriesEval v) :=
      (contDiff_and_iterate_deriv_sineSeriesEval hv).1.of_le (by exact_mod_cast le_top)
    have hd_sub : ∀ y : ℝ, deriv (sineSeriesEval (u - v)) y =
        deriv (sineSeriesEval u) y - deriv (sineSeriesEval v) y := fun y ↦ by
      rw [show sineSeriesEval (u - v) = fun z ↦ sineSeriesEval u z - sineSeriesEval v z from
        funext hw_eq]
      exact ((hcd_u.differentiable one_ne_zero y).hasDerivAt.sub
        (hcd_v.differentiable one_ne_zero y).hasDerivAt).deriv
    have hiu : IntervalIntegrable (fun y ↦ 2 * (deriv (sineSeriesEval u) y) ^ 2) volume 0 1 :=
      (continuous_const.mul ((hcd_u.continuous_deriv le_rfl).pow 2)).intervalIntegrable 0 1
    have hiv : IntervalIntegrable (fun y ↦ 2 * (deriv (sineSeriesEval v) y) ^ 2) volume 0 1 :=
      (continuous_const.mul ((hcd_v.continuous_deriv le_rfl).pow 2)).intervalIntegrable 0 1
    exact (intervalIntegral.integral_mono_on zero_le_one
      (((hw_cd.continuous_deriv le_rfl).pow 2).intervalIntegrable (μ := volume) 0 1)
      (hiu.add hiv) fun y _ ↦ by
        dsimp only [Pi.pow_apply]
        rw [hd_sub y]
        nlinarith [sq_nonneg (deriv (sineSeriesEval u) y + deriv (sineSeriesEval v) y)]).trans_eq
      (by rw [intervalIntegral.integral_add hiu hiv, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul])
  let B_val : ℝ := ∫ y in (0 : ℝ)..1, (deriv (sineSeriesEval (u - v)) y) ^ 2
  have hB_nn : 0 ≤ B_val := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hyoung : 2 * Real.sqrt (‖u - v‖ ^ 2) * Real.sqrt B_val ≤ α * ‖u - v‖ ^ 2 + α⁻¹ * B_val := by
    have hsq : 0 ≤ (Real.sqrt α * Real.sqrt (‖u - v‖ ^ 2) -
        (Real.sqrt α)⁻¹ * Real.sqrt B_val) ^ 2 := sq_nonneg _
    rw [sub_sq, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hα.le, Real.sq_sqrt (sq_nonneg _),
      Real.sq_sqrt hB_nn] at hsq
    have hmid : 2 * (Real.sqrt α * Real.sqrt (‖u - v‖ ^ 2)) * ((Real.sqrt α)⁻¹ * Real.sqrt B_val) =
        2 * Real.sqrt (‖u - v‖ ^ 2) * Real.sqrt B_val := by
      have hm := mul_inv_cancel₀ (Real.sqrt_pos.mpr hα).ne'
      calc 2 * (Real.sqrt α * Real.sqrt (‖u - v‖ ^ 2)) * ((Real.sqrt α)⁻¹ * Real.sqrt B_val)
          = 2 * (Real.sqrt α * (Real.sqrt α)⁻¹) * Real.sqrt (‖u - v‖ ^ 2) * Real.sqrt B_val := by
            ring
        _ = 2 * Real.sqrt (‖u - v‖ ^ 2) * Real.sqrt B_val := by rw [hm, mul_one]
    rw [hmid] at hsq
    linarith
  rw [← hw_eq x]
  exact (hagmon.trans hyoung).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hDw_le (inv_nonneg.mpr hα.le)))

private lemma aestronglyMeasurable_spdePointwise_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (γ : ℝ) {K M ρ : ℝ} (hK : 0 < K) (hM : M ≠ 0) (hρ : 0 < ρ)
    (t : ℝ≥0) (y : ℝ) :
    AEStronglyMeasurable (fun ω ↦ spdePointwise ε δ γ K M ρ 0 B t ω y) P := by
  have hZ_lp := (memLp_and_integral_norm_sq_spdeMildSol_le_c2 hB hε hε1 hδ γ hK.le M hρ 0 t).1
  let fn_N : ℕ → Ω → ℝ := fun M_cut ω ↦
    ∑ k ∈ Finset.range M_cut,
      sineBasis.repr (spdeMildSol ε δ γ K M ρ 0 B t ω) k * sineModeIterDeriv 0 k y
  have hfn_sm : ∀ M_cut : ℕ, AEStronglyMeasurable (fn_N M_cut) P := fun M_cut ↦
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ by
      have hk : AEStronglyMeasurable
          (fun ω ↦ sineBasis.repr (spdeMildSol ε δ γ K M ρ 0 B t ω) k) P := by
        simpa only [Function.comp_def, sineBasis.repr_apply_apply] using
          (continuous_const.inner continuous_id : Continuous fun v : StateSpace ↦
            ⟪sineBasis k, v⟫_ℝ).comp_aestronglyMeasurable hZ_lp.aestronglyMeasurable
      exact hk.mul_const _
  refine aestronglyMeasurable_of_tendsto_ae atTop hfn_sm ?_
  filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
  have hsm_ω := isSmoothDirichletState_spdeMildSol hε hε1 hδ γ hK hM hρ isSmoothDirichletState_zero
    hω t
  have h0_eval := (contDiff_and_iterate_deriv_sineSeriesEval hsm_ω).2 0 y
  simp only [Function.iterate_zero, id_eq] at h0_eval
  have hs0 := (summable_and_tsum_abs_repr_mul_pow_le 0 (hsm_ω 1)).1
  simp only [pow_zero, mul_one] at hs0
  have hs : Summable fun k : ℕ ↦
      sineBasis.repr (spdeMildSol ε δ γ K M ρ 0 B t ω) k * sineModeIterDeriv 0 k y :=
    Summable.of_norm_bounded (hs0.mul_left (Real.sqrt 2)) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (by simpa using abs_sineModeIterDeriv_le 0 k y)
        (abs_nonneg _)).trans_eq (by ring)
  change Tendsto _ atTop (𝓝 (sineSeriesEval _ y)); rw [h0_eval]; exact hs.hasSum.tendsto_sum_nat

private lemma r1Bound_singleton_le {T_r : ℝ} (hT : 100 ≤ T_r) :
    r1Bound (1 / T_r) (1 / T_r) (0 : ℝ → ℝ) T_r ≤ T_r ^ 6 := by
  have hT_pos : 0 < T_r := by linarith
  have hε_pos : 0 < 1 / T_r := div_pos one_pos hT_pos
  have hq24 : qPartialHalfNormSq (1 / T_r) ≤ 1 / (24 * (1 / T_r) ^ 2) :=
    (qPartialHalfNormSq_le hε_pos).trans
      (one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (1 / T_r)]))
  rw [r1Bound_apply, show (∫ x in (0 : ℝ)..1, (deriv (0 : ℝ → ℝ) x) ^ 2) = 0 by simp]
  have hq_nn : 0 ≤ qPartialHalfNormSq (1 / T_r) := by
    rw [qPartialHalfNormSq_def]
    exact tsum_nonneg fun k ↦ mul_nonneg (dirichletEig_nonneg k) (Real.exp_pos _).le
  have hq_T2 : qPartialHalfNormSq (1 / T_r) ≤ T_r ^ 2 / 24 :=
    hq24.trans_eq (by field_simp [hT_pos.ne'])
  have h8 : 8 * (1 / T_r) ≤ 1 := by rw [mul_one_div, div_le_one hT_pos]; linarith
  have h1 : 8 * (1 / T_r) + 6 * qPartialHalfNormSq (1 / T_r) ≤ T_r ^ 2 / 2 := by
    nlinarith [sq_nonneg T_r]
  have h2 : qPartialHalfNormSq (1 / T_r) * T_r ^ 2 / 2 ≤ T_r ^ 4 / 48 := by nlinarith
  calc 0 ^ 2 + (8 * (1 / T_r) + 6 * qPartialHalfNormSq (1 / T_r)) *
        (0 * T_r + qPartialHalfNormSq (1 / T_r) * T_r ^ 2 / 2)
      = (8 * (1 / T_r) + 6 * qPartialHalfNormSq (1 / T_r)) *
          (qPartialHalfNormSq (1 / T_r) * T_r ^ 2 / 2) := by ring
    _ ≤ (T_r ^ 2 / 2) * (T_r ^ 4 / 48) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = T_r ^ 6 / 96 := by ring
    _ ≤ T_r ^ 6 := by linarith [pow_nonneg hT_pos.le 6]

private lemma spdeDriftOp_sub_linear_sq_int_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {N : ℕ} (hN : 100 ≤ N) (s : ℝ) :
    let T : ℝ≥0 := ((64 * N ^ 2 : ℕ) : ℝ≥0)
    let ε_T : ℝ := 1 / (T : ℝ)
    let γ_star : ℝ := (T : ℝ) ^ 10
    let γ_lin : ℝ := γ_star + ε_T - 1
    let Z_sol : ℝ≥0 → Ω → StateSpace := fun r ω ↦ spdeMildSol 1 ε_T γ_lin ε_T (T : ℝ) ε_T 0 B r ω
    let ΔF : Ω → ℝ := fun ω ↦
      ‖spdeDriftOp ε_T ε_T γ_star ε_T (Z_sol s.toNNReal ω) -
        spdeDriftOp 1 ε_T γ_lin ε_T (Z_sol s.toNNReal ω)‖ ^ 2
    let M₂₀ : ℝ := ∫ r : ℝ, r ^ 20 ∂(gaussianReal 0 1)
    Integrable (fun ω ↦ (ΔF ω) ^ 2) P ∧
      ∫ ω, (ΔF ω) ^ 2 ∂P ≤ 2 ^ 24 * M₂₀ * (T : ℝ) ^ (-86 : ℤ) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  intro T ε_T γ_star γ_lin Z_sol ΔF M₂₀
  have hP : (T : ℝ) = 64 * (N : ℝ) ^ 2 ∧ (100 : ℝ) ≤ (T : ℝ) ∧ (0 : ℝ) < (T : ℝ) ∧
      0 < ε_T ∧ ε_T ≤ 1 ∧ (10 : ℝ) ≤ γ_star := renormParam_bounds hN
  rcases hP with ⟨_, hT_ge, hT_pos, hε_pos, hε_le1, _⟩
  obtain ⟨hdamp0_pos, hv_le_all, _⟩ := ou_var_bounds_of_N hN
  let g_diff : ℝ → ℝ := fun r ↦
    spdeDriftFun ε_T ε_T γ_star ε_T r - spdeDriftFun 1 ε_T γ_lin ε_T r
  have hg_cont : Continuous g_diff := by
    have hfn : g_diff = fun r ↦
        (2 * ε_T * r + drift ε_T ε_T γ_star r) - (2 * ε_T * r + drift 1 ε_T γ_lin r) :=
      funext fun r ↦ by dsimp [g_diff]; rw [spdeDriftFun_apply, spdeDriftFun_apply]
    rw [hfn]
    exact ((continuous_const.mul continuous_id).add
      (contDiff_drift (n := 1) hε_pos.ne' hε_pos).continuous).sub
      ((continuous_const.mul continuous_id).add
        (contDiff_drift (n := 1) one_ne_zero hε_pos).continuous)
  let H_y : ℝ → Ω → ℝ := fun y ω ↦
    (g_diff (spdePointwise 1 ε_T γ_lin ε_T (T : ℝ) ε_T 0 B s.toNNReal ω y)) ^ 4
  have hHy_cont : ∀ᵐ ω ∂P, ContinuousOn (fun y ↦ H_y y ω) (Icc (0 : ℝ) 1) := by
    filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
    have hsm := isSmoothDirichletState_spdeMildSol zero_lt_one le_rfl hε_pos γ_lin hε_pos
      hT_pos.ne' hε_pos isSmoothDirichletState_zero hω s.toNNReal
    exact ((hg_cont.comp (contDiff_and_iterate_deriv_sineSeriesEval hsm).1.continuous).pow
      4).continuousOn
  have hHy_bd : ∀ y ∈ Icc (0 : ℝ) 1,
      Integrable (H_y y) P ∧ ∫ ω, H_y y ω ∂P ≤ 2 ^ 24 * M₂₀ * (T : ℝ) ^ (-86 : ℤ) := fun y _ ↦ by
    have hv_T9 : (∑' k : ℕ, (sineModeIterDeriv 0 k y) ^ 2 *
        (ouModeVar ε_T (T : ℝ) γ_lin ε_T (s.toNNReal : ℝ) k : ℝ)) ≤ (T : ℝ) ^ (-9 : ℤ) := by
      have hv_bd := hv_le_all s.toNNReal y
      simp only [NNReal.coe_mk, NNReal.coe_mul] at hv_bd
      change (∑' k : ℕ, (sineModeIterDeriv 0 k y) ^ 2 *
          (ouModeVar ε_T (T : ℝ) γ_lin ε_T (s.toNNReal : ℝ) k : ℝ)) ≤ 1 / (6 * (T : ℝ) ^ 9)
        at hv_bd
      refine hv_bd.trans ?_
      rw [show (-9 : ℤ) = -((9 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [pow_pos hT_pos 9])
    obtain ⟨h20_int, h20_le⟩ := integral_pow_20_spdePointwise_one_zero_le hB hε_pos hε_pos
      hT_pos.ne' hε_pos hdamp0_pos s.toNNReal y hv_T9
    have hHy_meas : AEStronglyMeasurable (H_y y) P :=
      (hg_cont.pow 4).comp_aestronglyMeasurable (aestronglyMeasurable_spdePointwise_zero hB
        zero_lt_one le_rfl hε_pos γ_lin hε_pos hT_pos.ne' hε_pos s.toNNReal y)
    have hdom_int := h20_int.const_mul (2 ^ 24 * (T : ℝ) ^ 4)
    have hpt : ∀ ω, H_y y ω ≤ (2 ^ 24 * (T : ℝ) ^ 4) *
        (spdePointwise 1 ε_T γ_lin ε_T (T : ℝ) ε_T 0 B s.toNNReal ω y) ^ 20 := fun ω ↦
      spdeDriftFun_sub_linear_pow_four_le (by linarith) _
    have hHy_int : Integrable (H_y y) P :=
      hdom_int.mono' hHy_meas (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg (by decide) _)]; exact hpt ω)
    refine ⟨hHy_int, (integral_mono hHy_int hdom_int hpt).trans ?_⟩
    rw [integral_const_mul]
    have hz : (T : ℝ) ^ 4 * ((T : ℝ) ^ (-9 : ℤ)) ^ 10 = (T : ℝ) ^ (-86 : ℤ) := by
      rw [← zpow_natCast (T : ℝ) 4, ← zpow_natCast ((T : ℝ) ^ (-9 : ℤ)) 10, ← zpow_mul,
        ← zpow_add₀ hT_pos.ne']; norm_num
    exact (mul_le_mul_of_nonneg_left h20_le (by positivity)).trans_eq
      (by linear_combination (2 ^ 24 * M₂₀) * hz)
  obtain ⟨hint_Hy, hbd_Hy⟩ := integral_intervalIntegral_le_of_zero zero_le_one
    (fun _ _ _ ↦ Even.pow_nonneg (by decide) _) hHy_cont hHy_bd
  rw [one_mul] at hbd_Hy
  have hae_le : ∀ᵐ ω ∂P, (ΔF ω) ^ 2 ≤ ∫ y in (0 : ℝ)..1, H_y y ω := by
    filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
    have hsm := isSmoothDirichletState_spdeMildSol zero_lt_one le_rfl hε_pos γ_lin hε_pos
      hT_pos.ne' hε_pos isSmoothDirichletState_zero hω s.toNNReal
    let w_op : StateSpace := spdeDriftOp ε_T ε_T γ_star ε_T (Z_sol s.toNNReal ω) -
      spdeDriftOp 1 ε_T γ_lin ε_T (Z_sol s.toNNReal ω)
    have hnorm_eq : ΔF ω = ∫ y in (0 : ℝ)..1,
        (g_diff (spdePointwise 1 ε_T γ_lin ε_T (T : ℝ) ε_T 0 B s.toNNReal ω y)) ^ 2 := by
      dsimp [ΔF]; change ‖w_op‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq, L2.inner_def w_op w_op,
        intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (spdeDriftOp ε_T ε_T γ_star ε_T (Z_sol s.toNNReal ω))
        (spdeDriftOp 1 ε_T γ_lin ε_T (Z_sol s.toNNReal ω)),
        spdeDriftOp_ae_eq hε_pos hε_le1 hε_pos γ_star ε_T (Z_sol s.toNNReal ω),
        spdeDriftOp_ae_eq zero_lt_one le_rfl hε_pos γ_lin ε_T (Z_sol s.toNNReal ω),
        sineSeriesEval_ae_eq (hsm 1)] with y hsub h1 h2 hsine
      simp only [RCLike.inner_apply, conj_trivial]
      change w_op y * w_op y = _
      rw [hsub, Pi.sub_apply, h1, h2, ← hsine, ← sq]
    have hcs := intervalIntegral_sq_le zero_le_one
      ((hg_cont.comp (contDiff_and_iterate_deriv_sineSeriesEval hsm).1.continuous).pow 2)
    dsimp only [Pi.pow_apply, Function.comp_apply] at hcs
    rw [sub_zero, one_mul, ← hnorm_eq] at hcs
    exact hcs.trans_eq (intervalIntegral.integral_congr fun y _ ↦ by dsimp [H_y]; ring)
  have hZs_lp := (memLp_and_integral_norm_sq_spdeMildSol_le_c2 hB zero_lt_one le_rfl hε_pos
    γ_lin hε_pos.le (T : ℝ) hε_pos 0 s.toNNReal).1
  have hΔF_meas : AEStronglyMeasurable (fun ω ↦ (ΔF ω) ^ 2) P := by
    have hc1 := (continuous_spdeDriftOp ε_T ε_T γ_star ε_T).comp
      ((continuous_const (y := (0 : ℝ≥0))).prodMk continuous_id)
    have hc2 := (continuous_spdeDriftOp 1 ε_T γ_lin ε_T).comp
      ((continuous_const (y := (0 : ℝ≥0))).prodMk continuous_id)
    exact ((((hc1.sub hc2).norm.pow 2).pow 2).comp_aestronglyMeasurable
      hZs_lp.aestronglyMeasurable)
  have hΔF_int : Integrable (fun ω ↦ (ΔF ω) ^ 2) P :=
    hint_Hy.mono' hΔF_meas (hae_le.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω)
  exact ⟨hΔF_int, (integral_mono_ae hΔF_int hint_Hy hae_le).trans hbd_Hy⟩

private lemma spdeMildSol_sub_ou_norm_pow_four_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {N : ℕ} (hN : 100 ≤ N) :
    let T : ℝ≥0 := ((64 * N ^ 2 : ℕ) : ℝ≥0)
    let ε_T : ℝ := 1 / (T : ℝ)
    let γ_star : ℝ := (T : ℝ) ^ 10
    let γ_lin : ℝ := γ_star + ε_T - 1
    let X_sol : Ω → StateSpace := spdeMildSol ε_T ε_T γ_star ε_T (T : ℝ) ε_T 0 B T
    let Z_sol : Ω → StateSpace := spdeMildSol 1 ε_T γ_lin ε_T (T : ℝ) ε_T 0 B T
    let M₂₀ : ℝ := ∫ r : ℝ, r ^ 20 ∂(gaussianReal 0 1)
    Integrable (fun ω ↦ ‖X_sol ω - Z_sol ω‖ ^ 4) P ∧
      ∫ ω, ‖X_sol ω - Z_sol ω‖ ^ 4 ∂P ≤ 2 ^ 24 * M₂₀ * (T : ℝ) ^ (-84 : ℤ) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  intro T ε_T γ_star γ_lin X_sol Z_sol M₂₀
  have hP : (T : ℝ) = 64 * (N : ℝ) ^ 2 ∧ (100 : ℝ) ≤ (T : ℝ) ∧ (0 : ℝ) < (T : ℝ) ∧
      0 < ε_T ∧ ε_T ≤ 1 ∧ (10 : ℝ) ≤ γ_star := renormParam_bounds hN
  rcases hP with ⟨_, _, hT_pos, hε_pos, hε_le1, hγ_ge⟩
  have hc2_X1 : c2Const ε_T γ_star ε_T + 1 ≤ 0 := by rw [c2Const_def]; linarith
  let Z_s : ℝ≥0 → Ω → StateSpace := fun s ω ↦
    spdeMildSol 1 ε_T γ_lin ε_T (T : ℝ) ε_T 0 B s ω
  let ΔF : ℝ → Ω → ℝ := fun s ω ↦
    ‖spdeDriftOp ε_T ε_T γ_star ε_T (Z_s s.toNNReal ω) -
      spdeDriftOp 1 ε_T γ_lin ε_T (Z_s s.toNNReal ω)‖ ^ 2
  have hΔF_cont : ∀ ω, Continuous fun s : ℝ ↦ ΔF s ω := fun ω ↦ by
    have hZc :=
      (isMildSemilinearSolution_spdeMildSol 1 ε_T γ_lin hε_pos.le (T : ℝ) ε_T 0 B ω).continuous
    have hc1 := ((continuous_spdeDriftOp ε_T ε_T γ_star ε_T).comp
      ((continuous_const (y := (0 : ℝ≥0))).prodMk continuous_id)).comp
        (hZc.comp continuous_real_toNNReal)
    have hc2 := ((continuous_spdeDriftOp 1 ε_T γ_lin ε_T).comp
      ((continuous_const (y := (0 : ℝ≥0))).prodMk continuous_id)).comp
        (hZc.comp continuous_real_toNNReal)
    exact (hc1.sub hc2).norm.pow 2
  have hΔF_sq_int : ∀ s ∈ Icc (0 : ℝ) (T : ℝ),
      Integrable (fun ω ↦ (ΔF s ω) ^ 2) P ∧
        ∫ ω, (ΔF s ω) ^ 2 ∂P ≤ 2 ^ 24 * M₂₀ * (T : ℝ) ^ (-86 : ℤ) := fun s _ ↦
    spdeDriftOp_sub_linear_sq_int_le hB hN s
  obtain ⟨hint_S, hbd_S⟩ := integral_intervalIntegral_le_of_zero T.coe_nonneg
    (fun _ _ _ ↦ sq_nonneg _) (Eventually.of_forall fun ω ↦ ((hΔF_cont ω).pow 2).continuousOn)
    hΔF_sq_int
  have hX_sol_lp := (memLp_and_integral_norm_sq_spdeMildSol_le_c2 hB hε_pos hε_le1 hε_pos γ_star
    hε_pos.le (T : ℝ) hε_pos 0 T).1
  have hZ_sol_lp := (memLp_and_integral_norm_sq_spdeMildSol_le_c2 hB zero_lt_one le_rfl hε_pos
    γ_lin hε_pos.le (T : ℝ) hε_pos 0 T).1
  have hXZ_sol_pt : ∀ ω, ‖X_sol ω - Z_sol ω‖ ^ 4 ≤ (T : ℝ) * ∫ s in (0 : ℝ)..(T : ℝ),
      (ΔF s ω) ^ 2 := fun ω ↦ by
    have h1 := norm_spdeMildSol_sub_linear_sq_le hε_pos hε_le1 hε_pos γ_star hε_pos.le (T : ℝ) ε_T
      0 B ω T
    dsimp only at h1
    rw [show γ_star + ε_T - 1 = γ_lin from rfl] at h1
    have h2 : ‖X_sol ω - Z_sol ω‖ ^ 2 ≤ ∫ s in (0 : ℝ)..(T : ℝ), ΔF s ω :=
      h1.trans (intervalIntegral.integral_mono_on T.coe_nonneg
        (((by fun_prop : Continuous fun s : ℝ ↦
          Real.exp ((c2Const ε_T γ_star ε_T + 1) * ((T : ℝ) - s))).mul
          (hΔF_cont ω)).intervalIntegrable 0 (T : ℝ))
        ((hΔF_cont ω).intervalIntegrable 0 (T : ℝ)) fun s hs ↦
          mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg hc2_X1 (sub_nonneg.mpr hs.2))))
    have hsq := pow_le_pow_left₀ (sq_nonneg _) h2 2
    rw [← pow_mul] at hsq
    exact hsq.trans ((intervalIntegral_sq_le T.coe_nonneg (hΔF_cont ω)).trans (by rw [sub_zero]))
  have hXZ_sol_int : Integrable (fun ω ↦ ‖X_sol ω - Z_sol ω‖ ^ 4) P :=
    (hint_S.const_mul (T : ℝ)).mono'
      (((hX_sol_lp.aestronglyMeasurable.sub hZ_sol_lp.aestronglyMeasurable).norm).pow 4)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hXZ_sol_pt ω)
  refine ⟨hXZ_sol_int, (integral_mono hXZ_sol_int (hint_S.const_mul (T : ℝ)) hXZ_sol_pt).trans ?_⟩
  rw [integral_const_mul]
  have hT2_sq : (T : ℝ) * (T : ℝ) = (T : ℝ) ^ (2 : ℤ) := by norm_cast; ring
  have hT2 : (T : ℝ) * ((T : ℝ) * (T : ℝ) ^ (-86 : ℤ)) = (T : ℝ) ^ (-84 : ℤ) := by
    rw [← mul_assoc, hT2_sq, ← zpow_add₀ hT_pos.ne']; norm_num
  exact (mul_le_mul_of_nonneg_left hbd_S hT_pos.le).trans_eq
    (by linear_combination (2 ^ 24 * M₂₀) * hT2)

private lemma spdePointwise_sub_ou_pow_four_div_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {N : ℕ} (hN : 100 ≤ N) :
    let T : ℝ≥0 := ((64 * N ^ 2 : ℕ) : ℝ≥0)
    let ε_T : ℝ := 1 / (T : ℝ)
    let γ_star : ℝ := (T : ℝ) ^ 10
    let γ_lin : ℝ := γ_star + ε_T - 1
    let X_pt : Ω → ℝ := fun ω ↦ spdePointwise ε_T ε_T γ_star ε_T (T : ℝ) ε_T 0 B T ω (1 / 2)
    let Z_pt : Ω → ℝ := fun ω ↦ spdePointwise 1 ε_T γ_lin ε_T (T : ℝ) ε_T 0 B T ω (1 / 2)
    let v_term : ℕ → ℝ≥0 := fun k ↦
      NNReal.mk ((sineModeIterDeriv 0 k (1 / 2)) ^ 2) (sq_nonneg _) *
        ouModeVar ε_T (T : ℝ) γ_lin ε_T (T : ℝ) k
    let v_Z : ℝ≥0 := NNReal.mk (∑' k : ℕ, (v_term k : ℝ))
      (tsum_nonneg fun k ↦ (v_term k).coe_nonneg)
    let M₂₀ : ℝ := ∫ r : ℝ, r ^ 20 ∂(gaussianReal 0 1)
    let C_err : ℝ := (2 ^ 25 * M₂₀ + 32) * 16 * Real.exp 4
    AEStronglyMeasurable X_pt P ∧
      Integrable (fun ω ↦ (X_pt ω) ^ 4) P ∧
      Integrable (fun ω ↦ (X_pt ω - Z_pt ω) ^ 4) P ∧
      HasLaw Z_pt (gaussianReal 0 v_Z) P ∧
      (∫ ω, (X_pt ω - Z_pt ω) ^ 4 ∂P) / (v_Z : ℝ) ^ 2 ≤ C_err * (T : ℝ) ^ (-4 : ℤ) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  intro T ε_T γ_star γ_lin X_pt Z_pt v_term v_Z M₂₀ C_err
  have hM20_nn : 0 ≤ M₂₀ := integral_nonneg fun r ↦ Even.pow_nonneg (by decide) r
  have hP : (T : ℝ) = 64 * (N : ℝ) ^ 2 ∧ (100 : ℝ) ≤ (T : ℝ) ∧ (0 : ℝ) < (T : ℝ) ∧
      0 < ε_T ∧ ε_T ≤ 1 ∧ (10 : ℝ) ≤ γ_star := renormParam_bounds hN
  rcases hP with ⟨_, hT_ge, hT_pos, hε_pos, hε_le1, hγ_ge⟩
  have hc2_X : c2Const ε_T γ_star ε_T ≤ 0 := by rw [c2Const_def]; linarith
  have hc2_Z : c2Const 1 γ_lin ε_T ≤ 0 := by rw [c2Const_def]; dsimp [γ_lin]; linarith
  obtain ⟨hdamp0_pos, _, ⟨hvZ_ge, hvZ_pos⟩⟩ := ou_var_bounds_of_N hN
  change (N : ℝ) * (Real.exp (-2) / 4) / γ_star ≤ (v_Z : ℝ) at hvZ_ge
  change 0 < (v_Z : ℝ) at hvZ_pos
  have hlaw_Z :=
    hasLaw_spdePointwise_one_zero hB hε_pos hε_pos hT_pos.ne' hε_pos T hdamp0_pos (1 / 2)
  change HasLaw Z_pt (gaussianReal 0 v_Z) P at hlaw_Z
  have hX_meas : AEStronglyMeasurable X_pt P :=
    aestronglyMeasurable_spdePointwise_zero hB hε_pos hε_le1 hε_pos γ_star hε_pos hT_pos.ne'
      hε_pos T (1 / 2)
  have hZ_meas : AEStronglyMeasurable Z_pt P := hlaw_Z.aemeasurable.aestronglyMeasurable
  let X_sol : Ω → StateSpace := spdeMildSol ε_T ε_T γ_star ε_T (T : ℝ) ε_T 0 B T
  let Z_sol : Ω → StateSpace := spdeMildSol 1 ε_T γ_lin ε_T (T : ℝ) ε_T 0 B T
  obtain ⟨hXZ_sol_int, hXZ_sol_bd⟩ := spdeMildSol_sub_ou_norm_pow_four_le hB hN
  change Integrable (fun ω ↦ ‖X_sol ω - Z_sol ω‖ ^ 4) P at hXZ_sol_int
  change ∫ ω, ‖X_sol ω - Z_sol ω‖ ^ 4 ∂P ≤ 2 ^ 24 * M₂₀ * (T : ℝ) ^ (-84 : ℤ) at hXZ_sol_bd
  have hr1_bd : r1Bound ε_T ε_T (0 : ℝ → ℝ) (T : ℝ) ≤ (T : ℝ) ^ 6 := r1Bound_singleton_le hT_ge
  have hu0 : IsCompactlySupportedSmooth01 (0 : ℝ → ℝ) := isCompactlySupportedSmooth01_zero
  have hu0_eq := toStateSpaceOfCont_zero hu0.contDiff.continuous
  have hDX := integral_deriv_spdePointwise_sq_and_pow_four_le hB hε_pos hε_le1 hε_pos γ_star
    hε_pos hT_pos.ne' hε_pos hc2_X hu0 T
  have hDZ := integral_deriv_spdePointwise_sq_and_pow_four_le hB zero_lt_one le_rfl hε_pos γ_lin
    hε_pos hT_pos.ne' hε_pos hc2_Z hu0 T
  dsimp only at hDX hDZ
  rw [hu0_eq] at hDX hDZ
  let D_X : Ω → ℝ := fun ω ↦ ∫ y in (0 : ℝ)..1,
    (deriv (spdePointwise ε_T ε_T γ_star ε_T (T : ℝ) ε_T 0 B T ω) y) ^ 2
  let D_Z : Ω → ℝ := fun ω ↦ ∫ y in (0 : ℝ)..1,
    (deriv (spdePointwise 1 ε_T γ_lin ε_T (T : ℝ) ε_T 0 B T ω) y) ^ 2
  have hae_agmon : ∀ᵐ ω ∂P, (X_pt ω - Z_pt ω) ^ 4 ≤
      2 * (T : ℝ) ^ 60 * ‖X_sol ω - Z_sol ω‖ ^ 4 +
        16 * (T : ℝ) ^ (-60 : ℤ) * ((D_X ω) ^ 2 + (D_Z ω) ^ 2) := by
    filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
    have hag := sineSeriesEval_sub_sq_le_agmon
      (isSmoothDirichletState_spdeMildSol hε_pos hε_le1 hε_pos γ_star hε_pos hT_pos.ne' hε_pos
        isSmoothDirichletState_zero hω T)
      (isSmoothDirichletState_spdeMildSol zero_lt_one le_rfl hε_pos γ_lin hε_pos hT_pos.ne' hε_pos
        isSmoothDirichletState_zero hω T)
      (x := 1 / 2) ⟨by norm_num, by norm_num⟩ (by positivity : 0 < (T : ℝ) ^ 30)
    change (X_pt ω - Z_pt ω) ^ 2 ≤ (T : ℝ) ^ 30 * ‖X_sol ω - Z_sol ω‖ ^ 2 +
      ((T : ℝ) ^ 30)⁻¹ * (2 * D_X ω + 2 * D_Z ω) at hag
    have hsq := pow_le_pow_left₀ (sq_nonneg _) hag 2
    have h4 : (X_pt ω - Z_pt ω) ^ 4 ≤
        2 * ((T : ℝ) ^ 30 * ‖X_sol ω - Z_sol ω‖ ^ 2) ^ 2 +
          2 * (((T : ℝ) ^ 30)⁻¹ * (2 * D_X ω + 2 * D_Z ω)) ^ 2 := by
      calc (X_pt ω - Z_pt ω) ^ 4 = ((X_pt ω - Z_pt ω) ^ 2) ^ 2 := by ring
        _ ≤ ((T : ℝ) ^ 30 * ‖X_sol ω - Z_sol ω‖ ^ 2 +
              ((T : ℝ) ^ 30)⁻¹ * (2 * D_X ω + 2 * D_Z ω)) ^ 2 := hsq
        _ ≤ _ := by nlinarith [sq_nonneg ((T : ℝ) ^ 30 * ‖X_sol ω - Z_sol ω‖ ^ 2 -
              ((T : ℝ) ^ 30)⁻¹ * (2 * D_X ω + 2 * D_Z ω))]
    have hinv60 : (((T : ℝ) ^ 30)⁻¹) ^ 2 = (T : ℝ) ^ (-60 : ℤ) := by
      rw [inv_pow, ← pow_mul, show (30 * 2 : ℕ) = 60 from rfl,
        show (-60 : ℤ) = -((60 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    have hD_sq : (2 * D_X ω + 2 * D_Z ω) ^ 2 ≤ 8 * ((D_X ω) ^ 2 + (D_Z ω) ^ 2) := by
      nlinarith [sq_nonneg (D_X ω - D_Z ω)]
    have hmul := mul_le_mul_of_nonneg_left hD_sq (by positivity : 0 ≤ 2 * (T : ℝ) ^ (-60 : ℤ))
    have h4eq : 2 * ((T : ℝ) ^ 30 * ‖X_sol ω - Z_sol ω‖ ^ 2) ^ 2 +
        2 * (((T : ℝ) ^ 30)⁻¹ * (2 * D_X ω + 2 * D_Z ω)) ^ 2 =
        2 * (T : ℝ) ^ 60 * ‖X_sol ω - Z_sol ω‖ ^ 4 +
          2 * (T : ℝ) ^ (-60 : ℤ) * (2 * D_X ω + 2 * D_Z ω) ^ 2 := by
      rw [mul_pow, mul_pow, hinv60]; ring
    linarith
  have hDX_int : Integrable (fun ω ↦ (D_X ω) ^ 2) P := hDX.2.2.1
  have hDZ_int : Integrable (fun ω ↦ (D_Z ω) ^ 2) P := hDZ.2.2.1
  have hrhs_int : Integrable (fun ω ↦ 2 * (T : ℝ) ^ 60 * ‖X_sol ω - Z_sol ω‖ ^ 4 +
      16 * (T : ℝ) ^ (-60 : ℤ) * ((D_X ω) ^ 2 + (D_Z ω) ^ 2)) P :=
    (hXZ_sol_int.const_mul _).add ((hDX_int.add hDZ_int).const_mul _)
  have hdiff4_int : Integrable (fun ω ↦ (X_pt ω - Z_pt ω) ^ 4) P :=
    hrhs_int.mono' ((hX_meas.sub hZ_meas).pow 4) (hae_agmon.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg (by decide) _)]; exact hω)
  have hZ4_int : Integrable (fun ω ↦ (Z_pt ω) ^ 4) P := by
    have hp4 : Integrable (fun r : ℝ ↦ r ^ 4) (gaussianReal 0 v_Z) :=
      ((memLp_id_gaussianReal' 4 (by simp) (μ := (0 : ℝ)) (v := v_Z)).integrable_norm_pow
        (by norm_num)).congr (Eventually.of_forall fun r ↦ by
          dsimp only [id_eq]; rw [Real.norm_eq_abs, (by decide : Even 4).pow_abs])
    exact hlaw_Z.integrable_fun_comp hp4
  have hX4_int : Integrable (fun ω ↦ (X_pt ω) ^ 4) P :=
    ((hZ4_int.add hdiff4_int).const_mul 8).mono' (hX_meas.pow 4) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg (by decide) _)]
      have h2 : (X_pt ω) ^ 2 ≤ 2 * (Z_pt ω) ^ 2 + 2 * (X_pt ω - Z_pt ω) ^ 2 := by
        nlinarith [sq_nonneg (2 * Z_pt ω - X_pt ω)]
      have h4 := pow_le_pow_left₀ (sq_nonneg _) h2 2
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg ((Z_pt ω) ^ 2 - (X_pt ω - Z_pt ω) ^ 2)])
  have hdiff4_bd : ∫ ω, (X_pt ω - Z_pt ω) ^ 4 ∂P ≤ (2 ^ 25 * M₂₀ + 32) * (T : ℝ) ^ (-24 : ℤ) := by
    refine (integral_mono_ae hdiff4_int hrhs_int hae_agmon).trans ?_
    rw [integral_add (f := fun ω ↦ 2 * (T : ℝ) ^ 60 * ‖X_sol ω - Z_sol ω‖ ^ 4)
        (g := fun ω ↦ 16 * (T : ℝ) ^ (-60 : ℤ) * ((D_X ω) ^ 2 + (D_Z ω) ^ 2))
        (hXZ_sol_int.const_mul _) ((hDX_int.add hDZ_int).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_add (f := fun ω ↦ (D_X ω) ^ 2) (g := fun ω ↦ (D_Z ω) ^ 2) hDX_int hDZ_int]
    have ht1 : 2 * (T : ℝ) ^ 60 * ∫ ω, ‖X_sol ω - Z_sol ω‖ ^ 4 ∂P ≤
        2 ^ 25 * M₂₀ * (T : ℝ) ^ (-24 : ℤ) := by
      have hz : (T : ℝ) ^ 60 * (T : ℝ) ^ (-84 : ℤ) = (T : ℝ) ^ (-24 : ℤ) := by
        rw [← zpow_natCast (T : ℝ) 60, ← zpow_add₀ hT_pos.ne']; norm_num
      exact (mul_le_mul_of_nonneg_left hXZ_sol_bd (by positivity)).trans_eq
        (by linear_combination (2 ^ 25 * M₂₀) * hz)
    have ht2 : 16 * (T : ℝ) ^ (-60 : ℤ) * (∫ ω, (D_X ω) ^ 2 ∂P + ∫ ω, (D_Z ω) ^ 2 ∂P) ≤
        32 * (T : ℝ) ^ (-24 : ℤ) := by
      have hD_sum : ∫ ω, (D_X ω) ^ 2 ∂P + ∫ ω, (D_Z ω) ^ 2 ∂P ≤ 2 * (T : ℝ) ^ 6 := by
        have hDX_le : ∫ ω, (D_X ω) ^ 2 ∂P ≤ r1Bound ε_T ε_T (0 : ℝ → ℝ) (T : ℝ) := hDX.2.2.2
        have hDZ_le : ∫ ω, (D_Z ω) ^ 2 ∂P ≤ r1Bound ε_T ε_T (0 : ℝ → ℝ) (T : ℝ) := hDZ.2.2.2
        linarith
      have hz : (T : ℝ) ^ (-60 : ℤ) * (T : ℝ) ^ 6 = (T : ℝ) ^ (-54 : ℤ) := by
        rw [← zpow_natCast (T : ℝ) 6, ← zpow_add₀ hT_pos.ne']; norm_num
      have h54 : (T : ℝ) ^ (-54 : ℤ) ≤ (T : ℝ) ^ (-24 : ℤ) :=
        zpow_le_zpow_right₀ (by linarith) (by norm_num)
      have hm : 16 * (T : ℝ) ^ (-60 : ℤ) * (∫ ω, (D_X ω) ^ 2 ∂P + ∫ ω, (D_Z ω) ^ 2 ∂P) ≤
          32 * (T : ℝ) ^ (-54 : ℤ) :=
        (mul_le_mul_of_nonneg_left hD_sum (by positivity)).trans_eq
          (by linear_combination 32 * hz)
      linarith
    linarith
  have hv_sq_ge : (Real.exp (-4) / 16) * (T : ℝ) ^ (-20 : ℤ) ≤ (v_Z : ℝ) ^ 2 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hv_1 : (Real.exp (-2) / 4) * (T : ℝ) ^ (-10 : ℤ) ≤ (v_Z : ℝ) := by
      have h1 : (Real.exp (-2) / 4) / γ_star ≤ (N : ℝ) * (Real.exp (-2) / 4) / γ_star :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hN1) (by positivity)
      refine le_of_eq_of_le ?_ (h1.trans hvZ_ge)
      dsimp [γ_star]
      rw [show (-10 : ℤ) = -((10 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    have hsq := pow_le_pow_left₀ (by positivity) hv_1 2
    have hexp_sq : (Real.exp (-2)) ^ 2 = Real.exp (-4) := by rw [← Real.exp_nat_mul]; norm_num
    have hzpow : ((T : ℝ) ^ (-10 : ℤ)) ^ 2 = (T : ℝ) ^ (-20 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    rw [mul_pow, div_pow, hexp_sq, hzpow] at hsq
    linarith
  refine ⟨hX_meas, hX4_int, hdiff4_int, hlaw_Z, ?_⟩
  have hdiv := (div_le_div_of_nonneg_right hdiff4_bd (sq_nonneg (v_Z : ℝ))).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hv_sq_ge)
  refine hdiv.trans_eq ?_
  have hexp4 : Real.exp (-4) ≠ 0 := (Real.exp_pos _).ne'
  have hT20 : (T : ℝ) ^ (-20 : ℤ) ≠ 0 := zpow_ne_zero _ hT_pos.ne'
  have hzpow : (T : ℝ) ^ (-24 : ℤ) / (T : ℝ) ^ (-20 : ℤ) = (T : ℝ) ^ (-4 : ℤ) := by
    rw [← zpow_sub₀ hT_pos.ne']; norm_num
  calc ((2 ^ 25 * M₂₀ + 32) * (T : ℝ) ^ (-24 : ℤ)) /
        ((Real.exp (-4) / 16) * (T : ℝ) ^ (-20 : ℤ))
      = ((2 ^ 25 * M₂₀ + 32) * 16 * (Real.exp (-4))⁻¹) *
          ((T : ℝ) ^ (-24 : ℤ) / (T : ℝ) ^ (-20 : ℤ)) := by field_simp [hexp4, hT20]
    _ = C_err * (T : ℝ) ^ (-4 : ℤ) := by dsimp [C_err]; rw [hzpow, Real.exp_neg, inv_inv]

/-! ### 4. Main large-`T`, large-`M`, positive-`C(T)` refutation of Theorem 4.9 -/

/-- **Large-`T`, large-`M`, positive-`C(T)` refutation of Theorem 4.9 (`\label{thm:4.8}`,
`tex:1247-1266`)**: under all standing §2.1 hypotheses, even restricted to
arbitrarily large time horizon `T ≥ T₀`, arbitrarily large spatial half-width `M ≥ M₀`,
`√(8π) max_i \hat{C}_{x_i} < T`, and `0 < C(T)`, the renormalized log-Sobolev inequality fails. -/
theorem not_thm_4_8_renormalized_lsi_large_T :
    ¬ (∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (B : ℕ → ℝ≥0 → Ω → ℝ),
        @IsNormalCylindricalBrownian Ω ℕ mΩ ℱ B P →
        ∃ (T₀ : ℝ≥0) (M₀ : ℝ), ∀ (n : ℕ) [NeZero n] (κ γ_star M : ℝ) (T : ℝ≥0)
          (u : ℝ → ℝ) (hu : IsCompactlySupportedSmooth01 u) (x : Fin n → ℝ),
          0 < κ → 1 < γ_star → T₀ ≤ T → M₀ ≤ M →
          Real.sqrt (8 * π) * cHatBoundMax x < (T : ℝ) →
          0 < cRenormConst n κ γ_star x (T : ℝ) →
          IsModelRegime (1 / (T : ℝ)) (1 / (T : ℝ)) ((n : ℝ) ^ 2 * γ_star)
            ((T : ℝ) ^ (-κ)) M (1 / (T : ℝ)) (T : ℝ) →
          c2Const (1 / (T : ℝ)) ((n : ℝ) ^ 2 * γ_star) ((T : ℝ) ^ (-κ)) ≤ 0 →
          1 - (n : ℝ) ^ 2 * γ_star - 1 / (T : ℝ) + 4 * (T : ℝ) ^ (-κ) < 0 →
          (∀ i, x i ∈ Ioo (0 : ℝ) 1) →
          Function.Injective x →
          0 < cHat (1 / (T : ℝ)) x →
          ∀ (f : (Fin n → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
            (∃ C, ∀ i z, |cylPartialDeriv f i z| ≤ C) →
            let X : Ω → Fin n → ℝ := fun ω i ↦ spdePointwise
              (1 / (T : ℝ)) (1 / (T : ℝ)) ((n : ℝ) ^ 2 * γ_star) ((T : ℝ) ^ (-κ)) M
              (1 / (T : ℝ)) (toStateSpaceOfCont u hu.contDiff.continuous) B T ω (x i)
            P.entropy (fun ω ↦ (f (X ω)) ^ 2) ≤
              cRenormConst n κ γ_star x (T : ℝ) *
                ∑ j : Fin n, ∫ ω, |cylPartialDeriv f j (X ω)| ^ 2 ∂P) := by
  intro hall
  obtain ⟨Ω, mΩ, _, P, ℱ, B, hB⟩ := exists_isNormalCylindricalBrownian ℕ
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨T₀, M₀, hT₀M₀⟩ := hall Ω mΩ P ℱ B hB
  obtain ⟨δ_max, hδ_pos, h_ent_pert⟩ := exists_entropy_sq_ge_half_of_sub_pow_four_le
  let c_ent : ℝ := (gaussianReal 0 1).entropy (fun z : ℝ ↦ z ^ 2)
  have hc_ent_pos : 0 < c_ent := entropy_sq_gaussianReal_one_pos'
  let M₂₀ : ℝ := ∫ r : ℝ, r ^ 20 ∂(gaussianReal 0 1)
  let C_err : ℝ := (2 ^ 25 * M₂₀ + 32) * 16 * Real.exp 4
  have hC_err_pos : 0 < C_err := by
    have hM20_nn : 0 ≤ M₂₀ := integral_nonneg fun r ↦ Even.pow_nonneg (by decide) r
    dsimp [C_err]; positivity
  let R_need : ℝ := max (max 100 (max (T₀ : ℝ) M₀))
    (max (C_err / δ_max) (12 / ((Real.exp (-2) / 4) * (c_ent / 2))))
  let N : ℕ := Nat.ceil R_need + 1
  have hN_gt : R_need < (N : ℝ) := by dsimp [N]; push_cast; linarith [Nat.le_ceil R_need]
  have hN100 : 100 ≤ N := by
    exact_mod_cast (lt_of_le_of_lt (le_max_of_le_left (le_max_left _ _)) hN_gt).le
  let T : ℝ≥0 := ((64 * N ^ 2 : ℕ) : ℝ≥0)
  have hT_eq : (T : ℝ) = 64 * (N : ℝ) ^ 2 := by dsimp [T]; push_cast; ring
  have hT_ge100 : (100 : ℝ) ≤ (T : ℝ) := by
    have : (100 : ℝ) ≤ N := by exact_mod_cast hN100
    nlinarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hN_le_T : (N : ℝ) ≤ (T : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith
  have hT₀_le : T₀ ≤ T := NNReal.coe_le_coe.mp
    (by linarith [(le_max_of_le_left (le_max_of_le_right (le_max_left _ _)) : (T₀ : ℝ) ≤ R_need)])
  have hM₀_le : M₀ ≤ (T : ℝ) := by
    linarith [(le_max_of_le_left (le_max_of_le_right (le_max_right _ _)) : M₀ ≤ R_need)]
  let γ_star : ℝ := (T : ℝ) ^ 10
  have hγ_ge10 : (10 : ℝ) ≤ γ_star := by
    have : (2 : ℝ) ^ 10 ≤ γ_star := pow_le_pow_left₀ (by norm_num) (by linarith) 10
    linarith
  have hγ_gt1 : 1 < γ_star := by linarith
  have hT_pow1 : (T : ℝ) ^ (-(1 : ℝ)) = 1 / (T : ℝ) := by rw [Real.rpow_neg_one, one_div]
  obtain ⟨hChat_lt, hCren_pos, hCren_le⟩ :=
    cRenormConst_singleton_pos_and_le (T := (T : ℝ)) (by linarith)
  have hu0 : IsCompactlySupportedSmooth01 (0 : ℝ → ℝ) := isCompactlySupportedSmooth01_zero
  have hu0_eq := toStateSpaceOfCont_zero hu0.contDiff.continuous
  let f : (Fin 1 → ℝ) → ℝ := fun z ↦ z 0
  have hineq := hT₀M₀ 1 1 γ_star (T : ℝ) T 0 hu0 ![1 / 2]
    one_pos hγ_gt1 hT₀_le hM₀_le hChat_lt hCren_pos
    (by rw [isModelRegime_iff, hT_pow1]; exact ⟨div_pos one_pos hT_pos,
          div_le_one_of_le₀ (by linarith) hT_pos.le, div_pos one_pos hT_pos,
          by simp only [Nat.cast_one, one_pow, one_mul]; exact hγ_gt1,
          div_pos one_pos hT_pos, hT_pos, div_pos one_pos hT_pos, hT_pos⟩)
    (by rw [c2Const_def, hT_pow1]; simp only [Nat.cast_one, one_pow, one_mul]
        have : 1 / (T : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith [hγ_ge10])
    (by rw [hT_pow1]; simp only [Nat.cast_one, one_pow, one_mul]
        have : 1 / (T : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith [hγ_ge10])
    (fun i ↦ by fin_cases i; norm_num)
    (fun i j _ ↦ by fin_cases i; fin_cases j; rfl)
    (by rw [cHat_singleton_eq]; exact kKernel_half_pos (div_pos one_pos hT_pos))
    f (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff
    cylPartialDeriv_proj_zero_bdd
  dsimp only at hineq
  have hderiv1 : ∀ z, cylPartialDeriv f 0 z = 1 := cylPartialDeriv_proj_zero
  simp only [Fin.sum_univ_one, hderiv1, abs_one, one_pow, integral_const, probReal_univ,
    smul_eq_mul, mul_one, Nat.cast_one, one_mul] at hineq
  let ε_T : ℝ := 1 / (T : ℝ)
  let X_pt : Ω → ℝ := fun ω ↦ spdePointwise ε_T ε_T γ_star ε_T (T : ℝ) ε_T 0 B T ω (1 / 2)
  have hent_eq : P.entropy (fun ω ↦ (f fun i ↦ spdePointwise (1 / (T : ℝ)) (1 / (T : ℝ)) γ_star
      ((T : ℝ) ^ (-(1 : ℝ))) (T : ℝ) (1 / (T : ℝ)) (toStateSpaceOfCont 0 hu0.contDiff.continuous)
      B T ω ((![1 / 2] : Fin 1 → ℝ) i)) ^ 2) = P.entropy (fun ω ↦ (X_pt ω) ^ 2) := by
    congr 1; ext ω; dsimp [f, X_pt, ε_T]; rw [hu0_eq, hT_pow1]
  rw [hent_eq] at hineq
  have hlsi_ub : P.entropy (fun ω ↦ (X_pt ω) ^ 2) ≤ 12 / γ_star := hineq.trans hCren_le
  obtain ⟨_, _, ⟨hvZ_ge, hvZ_pos⟩⟩ := ou_var_bounds_of_N hN100
  obtain ⟨hX_meas, hX4, _, hlaw_Z, hratio_le⟩ := spdePointwise_sub_ou_pow_four_div_sq_le hB hN100
  dsimp only at hlaw_Z hratio_le
  let v_term : ℕ → ℝ≥0 := fun k ↦
    NNReal.mk ((sineModeIterDeriv 0 k (1 / 2)) ^ 2) (sq_nonneg _) *
      ouModeVar ε_T (T : ℝ) (γ_star + ε_T - 1) ε_T (T : ℝ) k
  let v_Z : ℝ≥0 := NNReal.mk (∑' k : ℕ, (v_term k : ℝ))
    (tsum_nonneg fun k ↦ (v_term k).coe_nonneg)
  let Z_pt : Ω → ℝ := fun ω ↦
    spdePointwise 1 ε_T (γ_star + ε_T - 1) ε_T (T : ℝ) ε_T 0 B T ω (1 / 2)
  change (N : ℝ) * (Real.exp (-2) / 4) / γ_star ≤ (v_Z : ℝ) at hvZ_ge
  change 0 < (v_Z : ℝ) at hvZ_pos
  change AEStronglyMeasurable X_pt P at hX_meas
  change Integrable (fun ω ↦ (X_pt ω) ^ 4) P at hX4
  change HasLaw Z_pt (gaussianReal 0 v_Z) P at hlaw_Z
  change (∫ ω, (X_pt ω - Z_pt ω) ^ 4 ∂P) / (v_Z : ℝ) ^ 2 ≤ C_err * (T : ℝ) ^ (-4 : ℤ) at hratio_le
  let s : ℝ := Real.sqrt (v_Z : ℝ)
  let Xnorm : Ω → ℝ := fun ω ↦ X_pt ω / s
  let Znorm : Ω → ℝ := fun ω ↦ Z_pt ω / s
  have hZnorm_law : HasLaw Znorm (gaussianReal 0 1) P := by
    have hdiv := gaussianReal_div_const hlaw_Z s
    change HasLaw Znorm (gaussianReal (0 / s) (v_Z / NNReal.mk (s ^ 2) (sq_nonneg s))) P at hdiv
    have h0 : (0 : ℝ) / s = 0 := zero_div s
    have hv_s : ((NNReal.mk (s ^ 2) (sq_nonneg s) : ℝ≥0) : ℝ) = (v_Z : ℝ) := by
      rw [NNReal.coe_mk]; exact Real.sq_sqrt hvZ_pos.le
    have hv_eq : v_Z / NNReal.mk (s ^ 2) (sq_nonneg s) = 1 := by
      apply NNReal.eq; rw [NNReal.coe_div, hv_s, div_self hvZ_pos.ne', NNReal.coe_one]
    rw [h0, hv_eq] at hdiv
    exact hdiv
  have hXnorm_meas : AEStronglyMeasurable Xnorm P :=
    (continuous_id.div_const s).comp_aestronglyMeasurable hX_meas
  have hXnorm4 : Integrable (fun ω ↦ (Xnorm ω) ^ 4) P := by
    have hfn : (fun ω ↦ (Xnorm ω) ^ 4) = fun ω ↦ (s ^ 4)⁻¹ * (X_pt ω) ^ 4 := by
      ext ω; dsimp [Xnorm]; rw [div_pow, div_eq_mul_inv, mul_comm]
    rw [hfn]; exact hX4.const_mul _
  have hΔnorm4_le : ∫ ω, (Xnorm ω - Znorm ω) ^ 4 ∂P ≤ δ_max := by
    have hfn : (fun ω ↦ (Xnorm ω - Znorm ω) ^ 4) =
        fun ω ↦ ((v_Z : ℝ) ^ 2)⁻¹ * (X_pt ω - Z_pt ω) ^ 4 := by
      ext ω; dsimp [Xnorm, Znorm, s]
      rw [← sub_div, div_pow, show (Real.sqrt (v_Z : ℝ)) ^ 4 =
        ((Real.sqrt (v_Z : ℝ)) ^ 2) ^ 2 by ring, Real.sq_sqrt hvZ_pos.le, div_eq_mul_inv,
        mul_comm]
    rw [hfn, integral_const_mul, mul_comm, ← div_eq_mul_inv]
    have hT4_le : (T : ℝ) ^ (-4 : ℤ) ≤ 1 / (N : ℝ) := by
      have hN_le4 : (N : ℝ) ≤ (T : ℝ) ^ 4 := by
        have := le_self_pow₀ (by linarith : (1 : ℝ) ≤ (T : ℝ)) (by norm_num : 4 ≠ 0)
        linarith
      rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) hN_le4
    have hCN_le : C_err * (1 / (N : ℝ)) ≤ δ_max := by
      have h1 : C_err / δ_max < (N : ℝ) :=
        lt_of_le_of_lt (le_max_of_le_right (le_max_left _ _)) hN_gt
      have h2 := (div_lt_iff₀ hδ_pos).mp h1
      rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < N)]; linarith
    exact hratio_le.trans ((mul_le_mul_of_nonneg_left hT4_le hC_err_pos.le).trans hCN_le)
  have hent_Xnorm_ge := h_ent_pert hZnorm_law hXnorm_meas hXnorm4 hΔnorm4_le
  obtain ⟨hXnorm2, hXnorm2log⟩ := integrable_sq_and_sq_mul_log_of_pow_four hXnorm_meas hXnorm4
  have hscale_ent : P.entropy (fun ω ↦ (X_pt ω) ^ 2) =
      (v_Z : ℝ) * P.entropy (fun ω ↦ (Xnorm ω) ^ 2) := by
    have hfn : (fun ω ↦ (X_pt ω) ^ 2) = fun ω ↦ (v_Z : ℝ) * (Xnorm ω) ^ 2 := by
      ext ω; dsimp [Xnorm, s]; rw [div_pow, Real.sq_sqrt hvZ_pos.le, mul_div_cancel₀ _ hvZ_pos.ne']
    rw [hfn, Measure.entropy_const_mul hvZ_pos.le hXnorm2 hXnorm2log]
  have hN_ent_gt : 12 < (N : ℝ) * (Real.exp (-2) / 4) * (c_ent / 2) := by
    have hc_pos_prod : 0 < (Real.exp (-2) / 4) * (c_ent / 2) :=
      mul_pos (by positivity) (half_pos hc_ent_pos)
    have h1 : 12 / ((Real.exp (-2) / 4) * (c_ent / 2)) < (N : ℝ) :=
      lt_of_le_of_lt (le_max_of_le_right (le_max_right _ _)) hN_gt
    linarith [(div_lt_iff₀ hc_pos_prod).mp h1]
  have hent_lb : 12 / γ_star < P.entropy (fun ω ↦ (X_pt ω) ^ 2) := by
    rw [hscale_ent]
    have h1 : 12 / γ_star < ((N : ℝ) * (Real.exp (-2) / 4) / γ_star) * (c_ent / 2) := by
      rw [div_mul_eq_mul_div]; exact div_lt_div_of_pos_right hN_ent_gt (by positivity)
    exact h1.trans_le (mul_le_mul hvZ_ge hent_Xnorm_ge (by positivity) hvZ_pos.le)
  linarith

end

end Papers.arxiv_2510_01950
