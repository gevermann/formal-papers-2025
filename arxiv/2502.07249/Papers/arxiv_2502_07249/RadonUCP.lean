module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divyansh Agrawal, Nisha Singhal, "𝑑-plane
   transform: Unique and non-unique continuation", arXiv:2502.07249,
   https://arxiv.org/abs/2502.07249, DOI: https://doi.org/10.1090/proc/17262. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.SphericalHarmonicSlice
public import Papers.arxiv_2502_07249.OddDimension

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Even-Dimensional Radon Transform UCP via Spherical Harmonics and Gegenbauer Polynomials

Formalizes Lemma 4.3 and the independent spherical-harmonic proof of
Theorem 2.7 (`\label{ucp-rad}`, Subsection 4.2) from Divyansh Agrawal and Nisha Singhal,
*d-plane transform: unique and non-unique continuation* (`arXiv:2502.07249`), under standard Lean
axioms.

## Main Results

* `eqOn_Ioo_zero_of_integral_one_sub_div_sq_rpow_eq_zero` and
  `eq_zero_of_integral_one_sub_div_sq_rpow_eq_zero`: Lemma 4.3, showing that a
  smooth function compactly supported in `(a, b) ⊂ (0, ∞)` whose integral against
  `(1 - s^2 / r^2)^((2k - 1)/2)` vanishes for all `s ∈ [0, a)` must vanish identically.
* `eq_zero_of_radonTransform_eqOn_open_of_even_via_sphericalHarmonics`: Theorem 2.7, proved for
  even `n ≥ 2` by reducing to the unit ball, expanding into
  spherical harmonics via Natterer's slice formula
  (`integral_radonTransform_mul_sphericalHarmonic`), rewriting normalized Gegenbauer polynomials
  via the unified Rodrigues identity (`exists_rodrigues_normalizedGegenbauerPoly`), integrating by
  parts `l` times on `[1, R]`, and applying Lemma 4.3 together with radial integration from `R` and
  spherical harmonic completeness (`eq_zero_of_forall_sphericalRadialCoeff_eq_zero`).
* `intended_domain_nonvacuity_and_nontrivial_slice`: Verifies joint intended-domain non-vacuity of
  the main odd-`d` and even-`n` unique continuation theorems and constructs a nontrivial radial
  bump function with nonvanishing `l = 0` spherical harmonic coefficient.
-/

public section

namespace Papers.arxiv_2502_07249

open MeasureTheory InnerProductSpace Module Filter Topology
open scoped BigOperators ContDiff ENNReal Polynomial

section DensityLemma

private lemma one_sub_div_sq_mem_Icc {a b s₀ δ s r : ℝ} (ha : 0 < a) (hδ1 : δ ≤ s₀ / 2)
    (hs₀ : s₀ ∈ Set.Ioo 0 a) (hsa : s₀ + δ < a) (hs : s ∈ Metric.ball s₀ δ)
    (hr : r ∈ Set.Ioc a b) :
    1 - s ^ 2 / r ^ 2 ∈ Set.Icc (1 - (s₀ + δ) ^ 2 / a ^ 2) 1 ∧
      0 < 1 - (s₀ + δ) ^ 2 / a ^ 2 := by
  have hs_abs : |s - s₀| < δ := by simpa [Real.dist_eq] using hs
  have hs_pos : 0 < s := by linarith [(abs_lt.mp hs_abs).1, hs₀.1]
  have hs_lt : s < s₀ + δ := by linarith [(abs_lt.mp hs_abs).2]
  have hr_pos : 0 < r := lt_trans ha hr.1
  have hsq1 : s ^ 2 ≤ (s₀ + δ) ^ 2 := by nlinarith
  have hsq2 : (s₀ + δ) ^ 2 < a ^ 2 := by nlinarith [hs₀.1]
  have hsq3 : a ^ 2 ≤ r ^ 2 := by nlinarith [hr.1]
  have hdiv1 : s ^ 2 / r ^ 2 ≤ (s₀ + δ) ^ 2 / a ^ 2 := by
    calc
      s ^ 2 / r ^ 2 ≤ (s₀ + δ) ^ 2 / r ^ 2 := div_le_div_of_nonneg_right hsq1 (sq_nonneg r)
      _ ≤ (s₀ + δ) ^ 2 / a ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha) hsq3
  have hc_pos : 0 < 1 - (s₀ + δ) ^ 2 / a ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos ha)]
    exact hsq2
  exact ⟨⟨by linarith, sub_le_self 1 (div_nonneg (sq_nonneg s) (sq_nonneg r))⟩, hc_pos⟩

private lemma hasDerivAt_integral_one_sub_div_sq_rpow {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (α : ℝ) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b)) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo 0 a) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ r in a..b, g r * (1 - s ^ 2 / r ^ 2) ^ α)
      ((-2 * α * s₀) * ∫ r in a..b, (g r / r ^ 2) * (1 - s₀ ^ 2 / r ^ 2) ^ (α - 1)) s₀ := by
  let δ : ℝ := min (s₀ / 2) ((a - s₀) / 2)
  have hδ : 0 < δ := lt_min (half_pos hs₀.1) (half_pos (sub_pos.mpr hs₀.2))
  have hδ1 : δ ≤ s₀ / 2 := min_le_left _ _
  have hsa : s₀ + δ < a := by linarith [min_le_right (s₀ / 2) ((a - s₀) / 2), hs₀.2]
  let c₀ : ℝ := 1 - (s₀ + δ) ^ 2 / a ^ 2
  have hc₀_pos : 0 < c₀ :=
    (one_sub_div_sq_mem_Icc ha hδ1 hs₀ hsa (Metric.mem_ball_self hδ) ⟨hab, le_rfl⟩).2
  obtain ⟨Mg₀, hMg₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let Mg : ℝ := max Mg₀ 0
  have hMg : 0 ≤ Mg := le_max_right _ _
  have hpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ (α - 1)) (Set.Icc c₀ 1) :=
    ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (lt_of_lt_of_le hc₀_pos ht.1).ne'
  obtain ⟨Mp₀, hMp₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hpow_cont
  let Mp : ℝ := max Mp₀ 0
  have hMp : 0 ≤ Mp := le_max_right _ _
  let C : ℝ := (2 * |α| * a) * (Mg / a ^ 2) * Mp
  let F : ℝ → ℝ → ℝ := fun s r ↦ g r * (1 - s ^ 2 / r ^ 2) ^ α
  let F' : ℝ → ℝ → ℝ := fun s r ↦ (-2 * α * s) * ((g r / r ^ 2) * (1 - s ^ 2 / r ^ 2) ^ (α - 1))
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hg_ioc : ContinuousOn g (Set.Ioc a b) := hg.mono Set.Ioc_subset_Icc_self
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) μ := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
    have hcont : ContinuousOn (F s) (Set.Ioc a b) := by
      refine hg_ioc.mul (ContinuousOn.rpow_const ?_ fun r hr ↦ Or.inl ?_)
      · exact continuousOn_const.sub (continuousOn_const.div (by fun_prop)
          fun r hr ↦ pow_ne_zero 2 (lt_trans ha hr.1).ne')
      · have hm := (one_sub_div_sq_mem_Icc ha hδ1 hs₀ hsa hs hr).1
        exact (lt_of_lt_of_le hc₀_pos hm.1).ne'
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable (F s₀) μ := by
    have hcont : ContinuousOn (F s₀) (Set.Icc a b) := by
      refine hg.mul (ContinuousOn.rpow_const ?_ fun r hr ↦ Or.inl ?_)
      · exact continuousOn_const.sub (continuousOn_const.div (by fun_prop)
          fun r hr ↦ pow_ne_zero 2 (lt_of_lt_of_le ha hr.1).ne')
      · have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
        have hsq : s₀ ^ 2 < r ^ 2 := by nlinarith [hs₀.1, hs₀.2, hr.1]
        have : s₀ ^ 2 / r ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hr_pos)).mpr hsq
        linarith
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ := by
    have hcont : ContinuousOn (F' s₀) (Set.Ioc a b) := by
      refine continuousOn_const.mul ((hg_ioc.div (by fun_prop)
        fun r hr ↦ pow_ne_zero 2 (lt_trans ha hr.1).ne').mul
        (ContinuousOn.rpow_const ?_ fun r hr ↦ Or.inl ?_))
      · exact continuousOn_const.sub (continuousOn_const.div (by fun_prop)
          fun r hr ↦ pow_ne_zero 2 (lt_trans ha hr.1).ne')
      · have hm := (one_sub_div_sq_mem_Icc ha hδ1 hs₀ hsa (Metric.mem_ball_self hδ) hr).1
        exact (lt_of_lt_of_le hc₀_pos hm.1).ne'
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ r ∂μ, ∀ s ∈ Metric.ball s₀ δ, ‖F' s r‖ ≤ C := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr s hs ↦ ?_
    have hm := (one_sub_div_sq_mem_Icc ha hδ1 hs₀ hsa hs hr).1
    have hs_abs : |s - s₀| < δ := by simpa [Real.dist_eq] using hs
    have hs_pos : 0 < s := by linarith [(abs_lt.mp hs_abs).1, hs₀.1]
    have hs_lt_a : s < a := by linarith [(abs_lt.mp hs_abs).2, hsa]
    have hr_pos : 0 < r := lt_trans ha hr.1
    have hg_le : |g r| ≤ Mg :=
      (by simpa [Real.norm_eq_abs] using hMg₀ r ⟨hr.1.le, hr.2⟩ : |g r| ≤ Mg₀).trans
        (le_max_left _ _)
    have hp_le : |(1 - s ^ 2 / r ^ 2) ^ (α - 1)| ≤ Mp :=
      (by simpa [Real.norm_eq_abs] using hMp₀ _ hm : |(1 - s ^ 2 / r ^ 2) ^ (α - 1)| ≤ Mp₀).trans
        (le_max_left _ _)
    have hr2_le : |g r| / r ^ 2 ≤ Mg / a ^ 2 := by
      calc
        |g r| / r ^ 2 ≤ Mg / r ^ 2 := div_le_div_of_nonneg_right hg_le (sq_nonneg r)
        _ ≤ Mg / a ^ 2 := div_le_div_of_nonneg_left hMg (sq_pos_of_pos ha) (by nlinarith [hr.1])
    dsimp only [F', C]
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2),
      abs_of_pos hs_pos, abs_of_pos (sq_pos_of_pos hr_pos)]
    have h1 : 2 * |α| * s ≤ 2 * |α| * a := by gcongr
    have h2 : |g r| / r ^ 2 * |(1 - s ^ 2 / r ^ 2) ^ (α - 1)| ≤ (Mg / a ^ 2) * Mp :=
      mul_le_mul hr2_le hp_le (abs_nonneg _) (by positivity)
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)
  have h_diff : ∀ᵐ r ∂μ, ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (fun t ↦ F t r) (F' s r) s := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr s hs ↦ ?_
    have hm := (one_sub_div_sq_mem_Icc ha hδ1 hs₀ hsa hs hr).1
    have hbase_pos : 0 < 1 - s ^ 2 / r ^ 2 := lt_of_lt_of_le hc₀_pos hm.1
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / r ^ 2) (-2 * s / r ^ 2) s := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / r ^ 2) (2 * s / r ^ 2) s := by
        simpa using ((hasDerivAt_id s).pow 2).div_const (r ^ 2)
      exact (hd1.const_sub 1).congr_deriv (by ring)
    have hpow := (hinner.rpow_const (p := α) (Or.inl hbase_pos.ne')).const_mul (g r)
    refine hpow.congr_deriv ?_
    dsimp only [F']
    ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ hδ) hF_meas hF_int hF'_meas h_bound
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) h_diff
  have heq_fun : (fun s : ℝ ↦ ∫ r in a..b, F s r) = fun s : ℝ ↦ ∫ r, F s r ∂μ := by
    ext s
    rw [intervalIntegral.integral_of_le hab.le]
  rw [heq_fun, intervalIntegral.integral_of_le hab.le, ← integral_const_mul]
  exact hmain.2

private lemma continuousAt_zero_integral_one_sub_div_sq_rpow {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (β : ℝ) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b)) :
    ContinuousAt (fun s : ℝ ↦ ∫ r in a..b, g r * (1 - s ^ 2 / r ^ 2) ^ β) 0 := by
  obtain ⟨Mg₀, hMg₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let Mg : ℝ := max Mg₀ 0
  have hMg : 0 ≤ Mg := le_max_right _ _
  have hpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ β) (Set.Icc (3 / 4 : ℝ) 1) :=
    ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (by linarith [ht.1])
  obtain ⟨Mp₀, hMp₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hpow_cont
  let Mp : ℝ := max Mp₀ 0
  have hMp : 0 ≤ Mp := le_max_right _ _
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have heq : (fun s : ℝ ↦ ∫ r in a..b, g r * (1 - s ^ 2 / r ^ 2) ^ β) =
      fun s : ℝ ↦ ∫ r, g r * (1 - s ^ 2 / r ^ 2) ^ β ∂μ := by
    ext s
    rw [intervalIntegral.integral_of_le hab.le]
  rw [heq]
  refine (continuousOn_of_dominated (bound := fun _ ↦ Mg * Mp)
    (s := Metric.ball (0 : ℝ) (a / 2)) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_).continuousAt
    (Metric.ball_mem_nhds 0 (half_pos ha))
  · have hs_abs : |s| < a / 2 := by simpa [Real.dist_eq] using hs
    have hcont : ContinuousOn (fun r : ℝ ↦ g r * (1 - s ^ 2 / r ^ 2) ^ β) (Set.Ioc a b) := by
      refine (hg.mono Set.Ioc_subset_Icc_self).mul
        (ContinuousOn.rpow_const ?_ fun r hr ↦ Or.inl ?_)
      · exact continuousOn_const.sub (continuousOn_const.div (by fun_prop)
          fun r hr ↦ pow_ne_zero 2 (lt_trans ha hr.1).ne')
      · have hr_pos : 0 < r := lt_trans ha hr.1
        have hsq : s ^ 2 < r ^ 2 := by rw [← sq_abs s]; nlinarith [abs_nonneg s, hr.1]
        have : s ^ 2 / r ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hr_pos)).mpr hsq
        linarith
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ ?_
    have hs_abs : |s| < a / 2 := by simpa [Real.dist_eq] using hs
    have hr_pos : 0 < r := lt_trans ha hr.1
    have hsq : s ^ 2 ≤ (a / 2) ^ 2 := by rw [← sq_abs s]; nlinarith [abs_nonneg s]
    have hdiv : s ^ 2 / r ^ 2 ≤ 1 / 4 := by
      calc
        s ^ 2 / r ^ 2 ≤ (a / 2) ^ 2 / r ^ 2 := div_le_div_of_nonneg_right hsq (sq_nonneg r)
        _ ≤ (a / 2) ^ 2 / a ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha) (by nlinarith [hr.1])
        _ = 1 / 4 := by field_simp [ha.ne']; ring
    have hmem_Icc : 1 - s ^ 2 / r ^ 2 ∈ Set.Icc (3 / 4 : ℝ) 1 :=
      ⟨by linarith, sub_le_self 1 (div_nonneg (sq_nonneg s) (sq_nonneg r))⟩
    have hg_le : |g r| ≤ Mg := by
      have hb := hMg₀ r ⟨hr.1.le, hr.2⟩
      rw [Real.norm_eq_abs] at hb
      exact hb.trans (le_max_left _ _)
    have hp_le : |(1 - s ^ 2 / r ^ 2) ^ β| ≤ Mp :=
      (by simpa [Real.norm_eq_abs] using hMp₀ _ hmem_Icc :
        |(1 - s ^ 2 / r ^ 2) ^ β| ≤ Mp₀).trans (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hg_le hp_le (abs_nonneg _) hMg
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ ?_
    have hr_pos : 0 < r := lt_trans ha hr.1
    refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun s hs ↦ Or.inl ?_)
    · exact continuousOn_const.sub (continuousOn_id.pow 2 |>.div_const (r ^ 2))
    · have hs_abs : |s| < a / 2 := by simpa [Real.dist_eq] using hs
      have hsq : s ^ 2 < r ^ 2 := by rw [← sq_abs s]; nlinarith [abs_nonneg s, hr.1]
      have : s ^ 2 / r ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hr_pos)).mpr hsq
      linarith

private lemma integral_div_pow_mul_one_sub_div_sq_eq_zero_of_k_zero {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    ∀ (k : ℕ) {g : ℝ → ℝ}, ContinuousOn g (Set.Icc a b) →
      (∀ s ∈ Set.Ioo (0 : ℝ) a,
        ∫ r in a..b, g r * (1 - s ^ 2 / r ^ 2) ^ (((2 * (k : ℝ) - 1) / 2)) = 0) →
      ∀ s ∈ Set.Ioo (0 : ℝ) a,
        ∫ r in a..b, (g r / r ^ (2 * k)) * (1 - s ^ 2 / r ^ 2) ^ (-(1 : ℝ) / 2) = 0
  | 0, g, _, hint, s, hs => by
    simpa [pow_zero, div_one] using hint s hs
  | k + 1, g, hg, hint, s, hs => by
    have hstep : ∀ s₀ ∈ Set.Ioo (0 : ℝ) a,
        ∫ r in a..b, (g r / r ^ 2) * (1 - s₀ ^ 2 / r ^ 2) ^ (((2 * (k : ℝ) - 1) / 2)) = 0 := by
      intro s₀ hs₀
      have hev : (fun t : ℝ ↦ ∫ r in a..b, g r *
          (1 - t ^ 2 / r ^ 2) ^ (((2 * ((k + 1 : ℕ) : ℝ) - 1) / 2))) =ᶠ[𝓝 s₀]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs₀] with t ht
        exact hint t ht
      have hd := hasDerivAt_integral_one_sub_div_sq_rpow ha hab
        (((2 * ((k + 1 : ℕ) : ℝ) - 1) / 2)) hg hs₀
      have h0 : ((-2 * ((2 * ((k + 1 : ℕ) : ℝ) - 1) / 2) * s₀) *
          ∫ r in a..b, (g r / r ^ 2) *
            (1 - s₀ ^ 2 / r ^ 2) ^ (((2 * ((k + 1 : ℕ) : ℝ) - 1) / 2) - 1)) = 0 := by
        rw [← hd.deriv, hev.deriv_eq, deriv_const]
      have hexp : ((2 * ((k + 1 : ℕ) : ℝ) - 1) / 2) - 1 = (2 * (k : ℝ) - 1) / 2 := by
        push_cast; ring
      rw [hexp] at h0
      have hc_ne : -2 * ((2 * ((k + 1 : ℕ) : ℝ) - 1) / 2) * s₀ ≠ 0 := by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        push_cast
        nlinarith [hs₀.1]
      exact (mul_eq_zero.mp h0).resolve_left hc_ne
    have hg_div_cont : ContinuousOn (fun r : ℝ ↦ g r / r ^ 2) (Set.Icc a b) :=
      hg.div (by fun_prop) fun r hr ↦ pow_ne_zero 2 (lt_of_lt_of_le ha hr.1).ne'
    have hih :=
      integral_div_pow_mul_one_sub_div_sq_eq_zero_of_k_zero ha hab k hg_div_cont hstep s hs
    refine (Eq.trans ?_ hih)
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [div_div, ← pow_add, show 2 + 2 * k = 2 * (k + 1) by omega]

private lemma integral_div_pow_mul_one_sub_div_sq_neg_half_eq_zero {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b))
    (hint0 : ∀ s ∈ Set.Ioo (0 : ℝ) a,
      ∫ r in a..b, g r * (1 - s ^ 2 / r ^ 2) ^ (-(1 : ℝ) / 2) = 0) :
    ∀ (m : ℕ) (s : ℝ), s ∈ Set.Ioo (0 : ℝ) a →
      ∫ r in a..b, (g r / r ^ (2 * m)) * (1 - s ^ 2 / r ^ 2) ^ (-(1 : ℝ) / 2 - m) = 0
  | 0, s, hs => by
    simpa [pow_zero, div_one, Nat.cast_zero, sub_zero] using hint0 s hs
  | m + 1, s, hs => by
    have hgm_cont : ContinuousOn (fun r : ℝ ↦ g r / r ^ (2 * m)) (Set.Icc a b) :=
      hg.div (by fun_prop) fun r hr ↦ pow_ne_zero _ (lt_of_lt_of_le ha hr.1).ne'
    have hev : (fun t : ℝ ↦ ∫ r in a..b, (g r / r ^ (2 * m)) *
        (1 - t ^ 2 / r ^ 2) ^ (-(1 : ℝ) / 2 - m)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      exact integral_div_pow_mul_one_sub_div_sq_neg_half_eq_zero ha hab hg hint0 m t ht
    have hd := hasDerivAt_integral_one_sub_div_sq_rpow ha hab (-(1 : ℝ) / 2 - m) hgm_cont hs
    have h0 : ((-2 * (-(1 : ℝ) / 2 - m) * s) *
        ∫ r in a..b, ((g r / r ^ (2 * m)) / r ^ 2) *
          (1 - s ^ 2 / r ^ 2) ^ (-(1 : ℝ) / 2 - m - 1)) = 0 := by
      rw [← hd.deriv, hev.deriv_eq, deriv_const]
    have hc_ne : -2 * (-(1 : ℝ) / 2 - m) * s ≠ 0 := by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [hs.1]
    have h1 := (mul_eq_zero.mp h0).resolve_left hc_ne
    refine (Eq.trans ?_ h1)
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [div_div, ← pow_add, show 2 * m + 2 = 2 * (m + 1) by omega]
    congr 2
    push_cast
    ring

private lemma integral_mul_inv_sq_pow_eq_zero {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b))
    (hint0 : ∀ s ∈ Set.Ioo (0 : ℝ) a,
      ∫ r in a..b, g r * (1 - s ^ 2 / r ^ 2) ^ (-(1 : ℝ) / 2) = 0) (m : ℕ) :
    ∫ r in a..b, g r * ((r⁻¹ ^ 2) ^ m) = 0 := by
  let α : ℝ := -(1 : ℝ) / 2 - m
  let J : ℝ → ℝ := fun s ↦ ∫ r in a..b, (g r / r ^ (2 * m)) * (1 - s ^ 2 / r ^ 2) ^ α
  have hgm_cont : ContinuousOn (fun r : ℝ ↦ g r / r ^ (2 * m)) (Set.Icc a b) :=
    hg.div (by fun_prop) fun r hr ↦ pow_ne_zero _ (lt_of_lt_of_le ha hr.1).ne'
  have hJ_cont : ContinuousAt J 0 :=
    continuousAt_zero_integral_one_sub_div_sq_rpow ha hab α hgm_cont
  have hJ0 : J 0 = 0 := by
    have hlim : Tendsto J (𝓝[>] 0) (𝓝 (J 0)) := hJ_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hev : J =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT ha] with s hs
      exact integral_div_pow_mul_one_sub_div_sq_neg_half_eq_zero ha hab hg hint0 m s hs
    rw [tendsto_congr' hev] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hJ0_eq : J 0 = ∫ r in a..b, g r * ((r⁻¹ ^ 2) ^ m) := by
    dsimp only [J]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp [div_eq_mul_inv, inv_pow, ← pow_mul]
  rw [← hJ0_eq, hJ0]

private noncomputable def polyInvSqToIccAlgHom {a b : ℝ} (ha : 0 < a) :
    ℝ[X] →ₐ[ℝ] C(Set.Icc a b, ℝ) where
  toFun P := ⟨fun r : Set.Icc a b ↦ P.eval ((r.1)⁻¹ ^ 2), by
    have hinv : Continuous (fun r : Set.Icc a b ↦ (r.1)⁻¹) :=
      continuous_subtype_val.inv₀ fun r ↦ (lt_of_lt_of_le ha r.2.1).ne'
    exact P.continuous.comp (hinv.pow 2)⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  commutes' _ := by ext; simp

private lemma eqOn_Icc_zero_of_integral_mul_poly_inv_sq_eq_zero {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b))
    (horth : ∀ P : ℝ[X], ∫ r in a..b, g r * P.eval (r⁻¹ ^ 2) = 0) :
    ∀ r ∈ Set.Icc a b, g r = 0 := by
  let K : Set ℝ := Set.Icc a b
  have hK_cpt : IsCompact K := isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  let A : Subalgebra ℝ C(K, ℝ) := (polyInvSqToIccAlgHom ha (b := b)).range
  have hsep : A.SeparatesPoints := by
    intro r₁ r₂ hr12
    have hr_ne : r₁.1 ≠ r₂.1 := Subtype.coe_ne_coe.mpr hr12
    have hr1_pos : 0 < r₁.1 := lt_of_lt_of_le ha r₁.2.1
    have hr2_pos : 0 < r₂.1 := lt_of_lt_of_le ha r₂.2.1
    refine ⟨⇑(polyInvSqToIccAlgHom ha (b := b) Polynomial.X),
      ⟨polyInvSqToIccAlgHom ha (b := b) Polynomial.X,
        AlgHom.mem_range_self _ Polynomial.X, rfl⟩, ?_⟩
    simp only [polyInvSqToIccAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, ContinuousMap.coe_mk, Polynomial.eval_X]
    intro heq
    have hsq_eq : r₁.1 ^ 2 = r₂.1 ^ 2 :=
      inv_injective (by simpa [inv_pow] using heq)
    exact hr_ne (by nlinarith)
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let gC : C(K, ℝ) := ⟨fun r : K ↦ g r.1, hg.domRestrict⟩
  have hgC_mem : gC ∈ A.topologicalClosure := by
    rw [hdense]
    trivial
  have hL2_zero : ∫ r in K, g r * g r = 0 := by
    have hnonneg : 0 ≤ ∫ r in K, g r * g r :=
      setIntegral_nonneg measurableSet_Icc fun r _ ↦ mul_self_nonneg (g r)
    have hle : ∀ ε : ℝ, 0 < ε → ∫ r in K, g r * g r ≤ ε := by
      intro ε hε
      let C₁ : ℝ := ∫ r in K, |g r|
      have hC₁_nonneg : 0 ≤ C₁ :=
        setIntegral_nonneg measurableSet_Icc fun r _ ↦ abs_nonneg (g r)
      let δ : ℝ := ε / (C₁ + 1)
      have hδ : 0 < δ := div_pos hε (by linarith)
      obtain ⟨q, hqA, hdist⟩ := Metric.mem_closure_iff.mp hgC_mem δ hδ
      rcases hqA with ⟨P, rfl⟩
      have hclose : ∀ r ∈ K, |g r - P.eval (r⁻¹ ^ 2)| ≤ δ := by
        intro r hr
        have h1 := ContinuousMap.norm_coe_le_norm (gC - polyInvSqToIccAlgHom ha (b := b) P) ⟨r, hr⟩
        rw [dist_eq_norm] at hdist
        exact h1.trans hdist.le
      have hpoly_cont : ContinuousOn (fun r : ℝ ↦ P.eval (r⁻¹ ^ 2)) K :=
        P.continuous.comp_continuousOn
          ((continuousOn_id.inv₀ fun r (hr : r ∈ K) ↦ (lt_of_lt_of_le ha hr.1).ne').pow 2)
      have hint_g2 : IntegrableOn (fun r ↦ g r * g r) K volume :=
        (hg.mul hg).integrableOn_compact hK_cpt
      have hint_gP : IntegrableOn (fun r ↦ g r * P.eval (r⁻¹ ^ 2)) K volume :=
        (hg.mul hpoly_cont).integrableOn_compact hK_cpt
      have hint_diff : IntegrableOn (fun r ↦ g r * (g r - P.eval (r⁻¹ ^ 2))) K volume := by
        have hfun : (fun r ↦ g r * (g r - P.eval (r⁻¹ ^ 2))) =
            (fun r ↦ g r * g r) - fun r ↦ g r * P.eval (r⁻¹ ^ 2) := by
          ext r; simp only [Pi.sub_apply]; ring
        rw [hfun]
        exact hint_g2.sub hint_gP
      have hint_abs : IntegrableOn (fun r ↦ |g r| * δ) K volume :=
        (hg.abs.integrableOn_compact hK_cpt).mul_const δ
      have horth_Icc : ∫ r in K, g r * P.eval (r⁻¹ ^ 2) = 0 := by
        have h0 := horth P
        rw [intervalIntegral.integral_of_le hab.le, setIntegral_congr_set Ioc_ae_eq_Icc] at h0
        exact h0
      have heq_sub : ∫ r in K, g r * g r = ∫ r in K, g r * (g r - P.eval (r⁻¹ ^ 2)) := by
        have hfun : (fun r ↦ g r * g r) =
            fun r ↦ g r * (g r - P.eval (r⁻¹ ^ 2)) + g r * P.eval (r⁻¹ ^ 2) := by
          ext r; ring
        rw [hfun, integral_add hint_diff hint_gP, horth_Icc, add_zero]
      rw [heq_sub]
      calc
        ∫ r in K, g r * (g r - P.eval (r⁻¹ ^ 2))
          ≤ ∫ r in K, |g r| * δ := by
            refine setIntegral_mono_on hint_diff hint_abs measurableSet_Icc fun r hr ↦ ?_
            calc
              g r * (g r - P.eval (r⁻¹ ^ 2))
                ≤ |g r * (g r - P.eval (r⁻¹ ^ 2))| := le_abs_self _
              _ = |g r| * |g r - P.eval (r⁻¹ ^ 2)| := abs_mul _ _
              _ ≤ |g r| * δ := mul_le_mul_of_nonneg_left (hclose r hr) (abs_nonneg _)
        _ = C₁ * δ := by rw [integral_mul_const]
        _ ≤ ε := by
            dsimp only [δ]; rw [mul_div_assoc']
            exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    have hle_zero : ∫ r in K, g r * g r ≤ 0 :=
      le_of_forall_pos_le_add fun ε hε ↦ by rw [zero_add]; exact hle ε hε
    linarith
  have hsq_cont : ContinuousOn (fun r ↦ g r * g r) K := hg.mul hg
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc] at hL2_zero
  have hae : ∀ᵐ r ∂(volume.restrict (Set.Ioc a b)), g r * g r = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun r ↦ mul_self_nonneg (g r))
      ((hsq_cont.integrableOn_compact hK_cpt).mono_set Set.Ioc_subset_Icc_self)).mp hL2_zero
  have hioo_zero : ∀ r ∈ Set.Ioo a b, g r * g r = 0 := by
    intro y hy
    by_contra hne_y
    have hpos_y : 0 < g y * g y := lt_of_le_of_ne (mul_self_nonneg (g y)) (Ne.symm hne_y)
    have hcont_ioo : ContinuousOn (fun r ↦ g r * g r) (Set.Ioo a b) :=
      hsq_cont.mono Set.Ioo_subset_Icc_self
    have hnhd_pos : ∀ᶠ r in nhds y, 0 < g r * g r :=
      ((hcont_ioo y hy).continuousAt (isOpen_Ioo.mem_nhds hy)).eventually (Ioi_mem_nhds hpos_y)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem hnhd_pos (isOpen_Ioo.mem_nhds hy))
    have hae_ioo : ∀ᵐ r ∂(volume.restrict (Set.Ioo a b)), g r * g r = 0 :=
      ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hae
    have hae_d : ∀ᵐ r ∂(volume.restrict (Metric.ball y δ)), g r * g r = 0 :=
      ae_restrict_of_ae_restrict_of_subset (fun r hr ↦ (hδ_sub hr).2) hae_ioo
    rw [ae_restrict_iff' measurableSet_ball, ae_iff] at hae_d
    have hset_eq : {r | ¬(r ∈ Metric.ball y δ → g r * g r = 0)} = Metric.ball y δ := by
      ext r; simp only [Set.mem_ofPred_eq, not_imp, and_iff_left_iff_imp]
      exact fun hr ↦ ((hδ_sub hr).1).ne'
    rw [hset_eq] at hae_d
    exact (Metric.measure_ball_pos volume y hδ_pos).ne' hae_d
  intro r hr
  have hmem_clos : r ∈ closure (Set.Ioo a b) := by
    rw [closure_Ioo hab.ne]; exact hr
  rw [mem_closure_iff_seq_limit] at hmem_clos
  obtain ⟨u, hu_ioo, hu_tendsto⟩ := hmem_clos
  have hlim : Tendsto (fun m ↦ g (u m) * g (u m)) atTop (𝓝 (g r * g r)) :=
    (hsq_cont r hr).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tendsto
        (Filter.Eventually.of_forall fun m ↦ Set.Ioo_subset_Icc_self (hu_ioo m)))
  have hzero_seq : (fun m ↦ g (u m) * g (u m)) = fun _ ↦ (0 : ℝ) :=
    funext fun m ↦ hioo_zero (u m) (hu_ioo m)
  rw [hzero_seq] at hlim
  exact mul_self_eq_zero.mp (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- **Lemma 4.3 (`\label{density}`, interior vanishing)**: Let `0 < a < b` and `f ∈ C^∞(ℝ)` be
such that for some `k : ℕ`, `∫ r in a..b, f r * (1 - s^2 / r^2)^((2k - 1)/2) = 0` for all
`s ∈ [0, a)`. Then `f` vanishes identically on `(a, b)`. -/
theorem eqOn_Ioo_zero_of_integral_one_sub_div_sq_rpow_eq_zero
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℕ)
    {f : ℝ → ℝ} (hf_smooth : ContDiff ℝ ∞ f)
    (hint : ∀ s ∈ Set.Ico (0 : ℝ) a,
      ∫ r in a..b, f r * (1 - s ^ 2 / r ^ 2) ^ (((2 * (k : ℝ) - 1) / 2)) = 0) :
    ∀ r ∈ Set.Ioo a b, f r = 0 := by
  have hint0 : ∀ s ∈ Set.Ioo (0 : ℝ) a,
      ∫ r in a..b, (f r / r ^ (2 * k)) * (1 - s ^ 2 / r ^ 2) ^ (-(1 : ℝ) / 2) = 0 :=
    integral_div_pow_mul_one_sub_div_sq_eq_zero_of_k_zero ha hab k
      hf_smooth.continuous.continuousOn (fun s hs ↦ hint s ⟨hs.1.le, hs.2⟩)
  have hfk_cont : ContinuousOn (fun r : ℝ ↦ f r / r ^ (2 * k)) (Set.Icc a b) :=
    hf_smooth.continuous.continuousOn.div (by fun_prop)
      fun r hr ↦ pow_ne_zero _ (lt_of_lt_of_le ha hr.1).ne'
  have hmono : ∀ m : ℕ, ∫ r in a..b, (f r / r ^ (2 * k)) * ((r⁻¹ ^ 2) ^ m) = 0 :=
    integral_mul_inv_sq_pow_eq_zero ha hab hfk_cont hint0
  have hpoly : ∀ P : ℝ[X], ∫ r in a..b, (f r / r ^ (2 * k)) * P.eval (r⁻¹ ^ 2) = 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq =>
      have hp_cont : ContinuousOn (fun r : ℝ ↦ p.eval (r⁻¹ ^ 2)) (Set.Icc a b) :=
        p.continuous.comp_continuousOn
          ((continuousOn_id.inv₀ fun r (hr : r ∈ Set.Icc a b) ↦
            (lt_of_lt_of_le ha hr.1).ne').pow 2)
      have hq_cont : ContinuousOn (fun r : ℝ ↦ q.eval (r⁻¹ ^ 2)) (Set.Icc a b) :=
        q.continuous.comp_continuousOn
          ((continuousOn_id.inv₀ fun r (hr : r ∈ Set.Icc a b) ↦
            (lt_of_lt_of_le ha hr.1).ne').pow 2)
      have hip : IntervalIntegrable (fun r : ℝ ↦ f r / r ^ (2 * k) * p.eval (r⁻¹ ^ 2)) volume a b :=
        (hfk_cont.mul hp_cont).intervalIntegrable_of_Icc hab.le
      have hiq : IntervalIntegrable (fun r : ℝ ↦ f r / r ^ (2 * k) * q.eval (r⁻¹ ^ 2)) volume a b :=
        (hfk_cont.mul hq_cont).intervalIntegrable_of_Icc hab.le
      simp only [Polynomial.eval_add, mul_add]
      rw [intervalIntegral.integral_add hip hiq, ihp, ihq, add_zero]
    | monomial m c =>
      simp only [Polynomial.eval_monomial]
      have hrew : (fun r : ℝ ↦ (f r / r ^ (2 * k)) * (c * (r⁻¹ ^ 2) ^ m)) =
          fun r ↦ c * ((f r / r ^ (2 * k)) * ((r⁻¹ ^ 2) ^ m)) := by ext r; ring
      rw [hrew, intervalIntegral.integral_const_mul, hmono m, mul_zero]
  have hfk_zero := eqOn_Icc_zero_of_integral_mul_poly_inv_sq_eq_zero ha hab hfk_cont hpoly
  intro r hr
  have h0 := hfk_zero r (Set.Ioo_subset_Icc_self hr)
  exact (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero _ (lt_trans ha hr.1).ne')

/-- **Corollary of Lemma 4.3**: Under the hypotheses of
`eqOn_Ioo_zero_of_integral_one_sub_div_sq_rpow_eq_zero`, `f` vanishes identically on `ℝ`. -/
theorem eq_zero_of_integral_one_sub_div_sq_rpow_eq_zero
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℕ)
    {f : ℝ → ℝ} (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : tsupport f ⊆ Set.Ioo a b)
    (hint : ∀ s ∈ Set.Ico (0 : ℝ) a,
      ∫ r in a..b, f r * (1 - s ^ 2 / r ^ 2) ^ (((2 * (k : ℝ) - 1) / 2)) = 0) :
    f = 0 := by
  ext r
  by_cases hr : r ∈ Set.Ioo a b
  · exact eqOn_Ioo_zero_of_integral_one_sub_div_sq_rpow_eq_zero ha hab k hf_smooth hint r hr
  · exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hr (hf_supp hmem)

end DensityLemma

section EvenDimensionSphericalHarmonicUCP

private lemma contDiff_iteratedDeriv_comp_smul {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∀ m : ℕ, ContDiff ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ iteratedDeriv m (fun t : ℝ ↦ g (t • p.2)) p.1)
  | 0 => by
    have h0 : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        iteratedDeriv 0 (fun t : ℝ ↦ g (t • p.2)) p.1) =
        fun p ↦ g (p.1 • p.2) := by
      ext p; simp [iteratedDeriv_zero]
    rw [h0]
    exact hg.comp (contDiff_fst.smul contDiff_snd)
  | m + 1 => by
    let Φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun p ↦ iteratedDeriv m (fun t : ℝ ↦ g (t • p.2)) p.1
    have hΦ : ContDiff ℝ ∞ Φ := contDiff_iteratedDeriv_comp_smul hg m
    have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        iteratedDeriv (m + 1) (fun t : ℝ ↦ g (t • p.2)) p.1) =
        fun p ↦ fderiv ℝ Φ p ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) := by
      ext p
      rw [iteratedDeriv_succ]
      have hline : HasDerivAt (fun t : ℝ ↦ ((t : ℝ), p.2))
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hd := ((hΦ.differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt p.1 hline
      exact hd.deriv
    rw [heq]
    exact (hΦ.fderiv_right (by simp)).clm_apply contDiff_const

private lemma hasDerivAt_integral_toSphere {n : ℕ}
    {F F' : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hF_cont : Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      F p.1 p.2))
    (hF'_cont : Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      F' p.1 p.2))
    (hdiff : ∀ r θ, HasDerivAt (fun t ↦ F t θ) (F' r θ) r) (r₀ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∫ θ, F r θ ∂Measure.toSphere volume)
      (∫ θ, F' r₀ θ ∂Measure.toSphere volume) r₀ := by
  let μ := Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))
  obtain ⟨B₀, hB₀⟩ := ((isCompact_closedBall r₀ 1).prod isCompact_univ).exists_bound_of_continuousOn
    hF'_cont.continuousOn
  let B : ℝ := max B₀ 0
  have hF_meas : ∀ᶠ r in 𝓝 r₀, AEStronglyMeasurable (F r) μ :=
    Filter.Eventually.of_forall fun r ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hF_int : Integrable (F r₀) μ :=
    (hF_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable (F' r₀) μ :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ θ ∂μ, ∀ r ∈ Metric.ball r₀ 1, ‖F' r θ‖ ≤ B :=
    ae_of_all _ fun θ r hr ↦
      (hB₀ (r, θ) ⟨Metric.ball_subset_closedBall hr, Set.mem_univ _⟩).trans (le_max_left _ _)
  have h_diff : ∀ᵐ θ ∂μ, ∀ r ∈ Metric.ball r₀ 1, HasDerivAt (fun t ↦ F t θ) (F' r θ) r :=
    ae_of_all _ fun θ r _ ↦ hdiff r θ
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds r₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound (integrable_const B) h_diff).2

private lemma continuous_iteratedDeriv_comp_smul_sphere {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      iteratedDeriv m (fun t : ℝ ↦ g (t • p.2.1)) p.1) :=
  (contDiff_iteratedDeriv_comp_smul hg m).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

private lemma contDiff_iteratedDeriv_comp_smul_const {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) (m : ℕ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ∞ (fun r : ℝ ↦ iteratedDeriv m (fun t : ℝ ↦ g (t • v)) r) :=
  (contDiff_iteratedDeriv_comp_smul hg m).comp (contDiff_id.prodMk contDiff_const)

private lemma hasDerivAt_iteratedDeriv_sphericalRadialCoeff {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g)
    (Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    ∀ (m : ℕ) (r₀ : ℝ),
      iteratedDeriv m (MeasureTheory.sphericalRadialCoeff g Y) r₀ =
        (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          iteratedDeriv m (fun t : ℝ ↦ g (t • θ.1)) r₀ * Y θ ∂Measure.toSphere volume) ∧
      HasDerivAt (iteratedDeriv m (MeasureTheory.sphericalRadialCoeff g Y))
        (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          iteratedDeriv (m + 1) (fun t : ℝ ↦ g (t • θ.1)) r₀ * Y θ ∂Measure.toSphere volume) r₀
  | 0, r₀ => by
    have h0 : iteratedDeriv 0 (MeasureTheory.sphericalRadialCoeff g Y) =
        fun r : ℝ ↦ ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          iteratedDeriv 0 (fun t : ℝ ↦ g (t • θ.1)) r * Y θ ∂Measure.toSphere volume := by
      ext r
      rw [iteratedDeriv_zero, MeasureTheory.sphericalRadialCoeff_apply]
      simp only [iteratedDeriv_zero]
    refine ⟨congrFun h0 r₀, ?_⟩
    rw [h0]
    have hc0 : Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        iteratedDeriv 0 (fun t : ℝ ↦ g (t • p.2.1)) p.1 * Y p.2) :=
      (continuous_iteratedDeriv_comp_smul_sphere hg 0).mul (Y.continuous.comp continuous_snd)
    have hc1 : Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        iteratedDeriv 1 (fun t : ℝ ↦ g (t • p.2.1)) p.1 * Y p.2) :=
      (continuous_iteratedDeriv_comp_smul_sphere hg 1).mul (Y.continuous.comp continuous_snd)
    refine hasDerivAt_integral_toSphere
      (F := fun r θ ↦ iteratedDeriv 0 (fun t : ℝ ↦ g (t • θ.1)) r * Y θ)
      (F' := fun r θ ↦ iteratedDeriv 1 (fun t : ℝ ↦ g (t • θ.1)) r * Y θ)
      hc0 hc1 (fun r θ ↦ ?_) r₀
    have hd0 : HasDerivAt (fun t : ℝ ↦ g (t • θ.1))
        (iteratedDeriv 1 (fun t : ℝ ↦ g (t • θ.1)) r) r := by
      rw [iteratedDeriv_one]
      exact ((hg.comp (contDiff_id.smul contDiff_const)).differentiable (by simp) r).hasDerivAt
    simpa only [iteratedDeriv_zero] using hd0.mul_const (Y θ)
  | m + 1, r₀ => by
    have hm1_fun : iteratedDeriv (m + 1) (MeasureTheory.sphericalRadialCoeff g Y) =
        fun r : ℝ ↦ ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          iteratedDeriv (m + 1) (fun t : ℝ ↦ g (t • θ.1)) r * Y θ ∂Measure.toSphere volume := by
      ext r
      rw [iteratedDeriv_succ, (hasDerivAt_iteratedDeriv_sphericalRadialCoeff hg Y m r).2.deriv]
    refine ⟨congrFun hm1_fun r₀, ?_⟩
    rw [hm1_fun]
    have hc1 : Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        iteratedDeriv (m + 1) (fun t : ℝ ↦ g (t • p.2.1)) p.1 * Y p.2) :=
      (continuous_iteratedDeriv_comp_smul_sphere hg (m + 1)).mul
        (Y.continuous.comp continuous_snd)
    have hc2 : Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        iteratedDeriv (m + 2) (fun t : ℝ ↦ g (t • p.2.1)) p.1 * Y p.2) :=
      (continuous_iteratedDeriv_comp_smul_sphere hg (m + 2)).mul
        (Y.continuous.comp continuous_snd)
    refine hasDerivAt_integral_toSphere
      (F := fun r θ ↦ iteratedDeriv (m + 1) (fun t : ℝ ↦ g (t • θ.1)) r * Y θ)
      (F' := fun r θ ↦ iteratedDeriv (m + 2) (fun t : ℝ ↦ g (t • θ.1)) r * Y θ)
      hc1 hc2 (fun r θ ↦ ?_) r₀
    have hd_smooth :
        ContDiff ℝ ∞ (fun t : ℝ ↦ deriv (iteratedDeriv m (fun s : ℝ ↦ g (s • θ.1))) t) := by
      have htmp : ContDiff ℝ ∞ (iteratedDeriv (m + 1) (fun s : ℝ ↦ g (s • θ.1))) :=
        contDiff_iteratedDeriv_comp_smul_const hg (m + 1) θ.1
      simpa only [iteratedDeriv_succ] using htmp
    have hd0 : HasDerivAt (fun t : ℝ ↦ deriv (iteratedDeriv m (fun s : ℝ ↦ g (s • θ.1))) t)
        (iteratedDeriv (m + 2) (fun t : ℝ ↦ g (t • θ.1)) r) r := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      exact (hd_smooth.differentiable (by simp) r).hasDerivAt
    simpa only [iteratedDeriv_succ] using hd0.mul_const (Y θ)

private lemma contDiff_sphericalRadialCoeff {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g)
    (Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    ContDiff ℝ ∞ (MeasureTheory.sphericalRadialCoeff g Y) :=
  contDiff_of_differentiable_iteratedDeriv fun m _ r ↦
    (hasDerivAt_iteratedDeriv_sphericalRadialCoeff hg Y m r).2.differentiableAt

private lemma eqOn_closedBall_zero_of_eqOn_ball_zero {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g)
    (hg_ball : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, g z = 0) :
    ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g z = 0 := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rcases lt_or_eq_of_le hz with hlt | heq1
  · exact hg_ball z (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
  · let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (1 - ((k : ℝ) + 2)⁻¹) • z
    have hu_ball : ∀ k : ℕ, u k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      intro k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk_inv_pos : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr hk_pos
      have hk_inv_lt : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [u]
      rw [norm_smul, heq1, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    have hu_lim : Tendsto u atTop (𝓝 z) := by
      have hsc : Tendsto (fun k : ℕ ↦ 1 - ((k : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa [u] using hsc.smul_const z
    have hgu_lim : Tendsto (fun k : ℕ ↦ g (u k)) atTop (𝓝 (g z)) :=
      (hg_cont.tendsto z).comp hu_lim
    have hgu_zero : (fun k : ℕ ↦ g (u k)) = fun _ ↦ (0 : ℝ) :=
      funext fun k ↦ hg_ball (u k) (hu_ball k)
    rw [hgu_zero] at hgu_lim
    exact tendsto_nhds_unique hgu_lim tendsto_const_nhds

private lemma sphericalRadialCoeff_eq_zero_of_abs_le_one {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g)
    (hg_ball : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, g z = 0)
    (Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) {r : ℝ} (hr : |r| ≤ 1) :
    MeasureTheory.sphericalRadialCoeff g Y r = 0 := by
  have hg_cb := eqOn_closedBall_zero_of_eqOn_ball_zero hg_cont hg_ball
  rw [MeasureTheory.sphericalRadialCoeff_apply]
  refine integral_eq_zero_of_ae (ae_of_all _ fun θ ↦ ?_)
  have hmem : r • θ.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
      Real.norm_eq_abs]
    exact hr
  dsimp only [Pi.zero_apply]
  rw [hg_cb _ hmem, zero_mul]

private lemma sphericalRadialCoeff_eq_zero_of_ge {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {R : ℝ} (hR_pos : 0 < R)
    (hsupp : ∀ z : EuclideanSpace ℝ (Fin n), R ≤ ‖z‖ → g z = 0)
    (Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) {r : ℝ} (hr : R ≤ r) :
    MeasureTheory.sphericalRadialCoeff g Y r = 0 := by
  rw [MeasureTheory.sphericalRadialCoeff_apply]
  refine integral_eq_zero_of_ae (ae_of_all _ fun θ ↦ ?_)
  have hnorm : R ≤ ‖r • θ.1‖ := by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le hR_pos hr)]
    exact hr
  dsimp only [Pi.zero_apply]
  rw [hsupp _ hnorm, zero_mul]

private noncomputable def negSqMulDeriv (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  -r ^ 2 * deriv u r

private noncomputable def sqMulDeriv (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ 2 * deriv u r

private lemma eventuallyEq_iterate_negSqMulDeriv :
    ∀ (l : ℕ) {u₁ u₂ : ℝ → ℝ} {r : ℝ},
      u₁ =ᶠ[𝓝 r] u₂ → (negSqMulDeriv^[l]) u₁ =ᶠ[𝓝 r] (negSqMulDeriv^[l]) u₂
  | 0, _, _, _, hev => hev
  | l + 1, u₁, u₂, r, hev => by
    simp only [Function.iterate_succ_apply]
    refine eventuallyEq_iterate_negSqMulDeriv l ?_
    obtain ⟨U, hU_nhds, hU_eq⟩ := eventuallyEq_iff_exists_mem.mp hev
    obtain ⟨V, hV_sub, hV_open, hrV⟩ := mem_nhds_iff.mp hU_nhds
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hrV, fun t ht ↦ ?_⟩
    have ht_eq : u₁ =ᶠ[𝓝 t] u₂ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds ht, fun x hx ↦ hU_eq (hV_sub hx)⟩
    simp only [negSqMulDeriv, ht_eq.deriv_eq]

private lemma iterate_negSqMulDeriv_const_mul (c : ℝ) :
    ∀ (l : ℕ) {w : ℝ → ℝ} {r : ℝ},
      ContDiffOn ℝ ∞ w (Set.Ioi (1 / 2 : ℝ)) → 1 / 2 < r →
      (negSqMulDeriv^[l]) (fun ρ : ℝ ↦ c * w ρ) r = c * (negSqMulDeriv^[l]) w r
  | 0, _, _, _, _ => rfl
  | l + 1, w, r, hw, hr => by
    simp only [Function.iterate_succ_apply]
    have hstep : negSqMulDeriv (fun ρ : ℝ ↦ c * w ρ) =ᶠ[𝓝 r]
        fun ρ : ℝ ↦ c * negSqMulDeriv w ρ := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with ρ (hρ : 1 / 2 < ρ)
      have hdiff : DifferentiableAt ℝ w ρ :=
        ((hw.differentiableOn (by simp)) ρ hρ).differentiableAt (isOpen_Ioi.mem_nhds hρ)
      dsimp only [negSqMulDeriv]
      rw [deriv_const_mul c hdiff]
      ring
    rw [(eventuallyEq_iterate_negSqMulDeriv l hstep).eq_of_nhds]
    have hdw : ContDiffOn ℝ ∞ (negSqMulDeriv w) (Set.Ioi (1 / 2 : ℝ)) :=
      (contDiff_neg.comp (contDiff_id.pow 2)).contDiffOn.mul
        ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hw).2
    exact iterate_negSqMulDeriv_const_mul c l hdw hr

private lemma iterate_negSqMulDeriv_comp_div :
    ∀ (l : ℕ) {ψ : ℝ → ℝ}, ContDiffOn ℝ ∞ ψ (Set.Ioo (-1 : ℝ) 1) →
      ∀ {s r : ℝ}, s ∈ Set.Ioo (0 : ℝ) (1 / 2) → 1 / 2 < r →
      (negSqMulDeriv^[l]) (fun ρ : ℝ ↦ ψ (s / ρ)) r = s ^ l * (iteratedDeriv l ψ) (s / r)
  | 0, ψ, _, s, r, _, _ => by
    simp [iteratedDeriv_zero]
  | l + 1, ψ, hψ, s, r, hs, hr => by
    simp only [Function.iterate_succ_apply]
    have hstep : negSqMulDeriv (fun ρ : ℝ ↦ ψ (s / ρ)) =ᶠ[𝓝 r]
        fun ρ : ℝ ↦ s * (deriv ψ) (s / ρ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with ρ (hρ : 1 / 2 < ρ)
      have hρ_pos : 0 < ρ := by linarith
      have hsr_mem : s / ρ ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [div_pos hs.1 hρ_pos], (div_lt_one hρ_pos).mpr (by linarith [hs.2])⟩
      have hψ_diff : HasDerivAt ψ (deriv ψ (s / ρ)) (s / ρ) :=
        (((hψ.differentiableOn (by simp)) (s / ρ) hsr_mem).differentiableAt
          (isOpen_Ioo.mem_nhds hsr_mem)).hasDerivAt
      have hdiv_diff : HasDerivAt (fun t : ℝ ↦ s / t) (-s / ρ ^ 2) ρ :=
        ((hasDerivAt_inv hρ_pos.ne').const_mul s).congr_deriv (by ring)
      have hcomp : HasDerivAt (fun t : ℝ ↦ ψ (s / t)) (deriv ψ (s / ρ) * (-s / ρ ^ 2)) ρ :=
        hψ_diff.comp ρ hdiv_diff
      dsimp only [negSqMulDeriv]
      rw [hcomp.deriv]
      field_simp [hρ_pos.ne']
    rw [(eventuallyEq_iterate_negSqMulDeriv l hstep).eq_of_nhds]
    have hdψ : ContDiffOn ℝ ∞ (deriv ψ) (Set.Ioo (-1 : ℝ) 1) :=
      ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp hψ).2
    have hcomp_smooth : ContDiffOn ℝ ∞ (fun ρ : ℝ ↦ deriv ψ (s / ρ)) (Set.Ioi (1 / 2 : ℝ)) := by
      refine hdψ.comp (contDiffOn_const.div contDiffOn_id fun ρ (hρ : 1 / 2 < ρ) ↦ by linarith)
        fun ρ (hρ : 1 / 2 < ρ) ↦ ?_
      have hρ_pos : 0 < ρ := by linarith
      exact ⟨by linarith [div_pos hs.1 hρ_pos], (div_lt_one hρ_pos).mpr (by linarith [hs.2])⟩
    rw [iterate_negSqMulDeriv_const_mul s l hcomp_smooth hr,
      iterate_negSqMulDeriv_comp_div l hdψ hs hr, iteratedDeriv_succ', pow_succ']
    ring

private lemma contDiff_iterate_sqMulDeriv :
    ∀ (l : ℕ) {u : ℝ → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ ((sqMulDeriv^[l]) u)
  | 0, _, hu => hu
  | l + 1, u, hu => by
    simp only [Function.iterate_succ_apply]
    refine contDiff_iterate_sqMulDeriv l ?_
    exact (contDiff_id.pow 2).mul ((contDiff_infty_iff_deriv.mp hu).2)

private lemma iterate_sqMulDeriv_eq_zero_of_le_one_of_ge {R : ℝ} (hR : 1 < R) :
    ∀ (l : ℕ) {u : ℝ → ℝ}, ContDiff ℝ ∞ u →
      (∀ r : ℝ, r ≤ 1 → u r = 0) → (∀ r : ℝ, R ≤ r → u r = 0) →
      (∀ r : ℝ, r ≤ 1 → (sqMulDeriv^[l]) u r = 0) ∧
        (∀ r : ℝ, R ≤ r → (sqMulDeriv^[l]) u r = 0)
  | 0, _, _, hu1, huR => ⟨hu1, huR⟩
  | l + 1, u, hu, hu1, huR => by
    simp only [Function.iterate_succ_apply]
    have hdu_smooth : ContDiff ℝ ∞ (sqMulDeriv u) :=
      (contDiff_id.pow 2).mul ((contDiff_infty_iff_deriv.mp hu).2)
    have hdu1 : ∀ r : ℝ, r ≤ 1 → sqMulDeriv u r = 0 := by
      intro r hr
      dsimp only [sqMulDeriv]
      rcases lt_or_eq_of_le hr with hlt | rfl
      · have hev : u =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hlt] with t ht
          exact hu1 t ht.le
        rw [hev.deriv_eq, deriv_const, mul_zero]
      · have hlim : Tendsto (deriv u) (𝓝[<] 1) (𝓝 (deriv u 1)) :=
          (((contDiff_infty_iff_deriv.mp hu).2.continuous).tendsto 1).mono_left nhdsWithin_le_nhds
        have hev : deriv u =ᶠ[𝓝[<] 1] fun _ ↦ (0 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
          have hev_t : u =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds ht] with x hx
            exact hu1 x hx.le
          rw [hev_t.deriv_eq, deriv_const]
        rw [tendsto_congr' hev] at hlim
        rw [tendsto_nhds_unique hlim tendsto_const_nhds, mul_zero]
    have hduR : ∀ r : ℝ, R ≤ r → sqMulDeriv u r = 0 := by
      intro r hr
      dsimp only [sqMulDeriv]
      rcases lt_or_eq_of_le hr with hlt | rfl
      · have hev : u =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hlt] with t ht
          exact huR t ht.le
        rw [hev.deriv_eq, deriv_const, mul_zero]
      · have hlim : Tendsto (deriv u) (𝓝[>] R) (𝓝 (deriv u R)) :=
          (((contDiff_infty_iff_deriv.mp hu).2.continuous).tendsto R).mono_left nhdsWithin_le_nhds
        have hev : deriv u =ᶠ[𝓝[>] R] fun _ ↦ (0 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : R < t)
          have hev_x : u =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
            filter_upwards [Ioi_mem_nhds ht] with y hy
            exact huR y hy.le
          rw [hev_x.deriv_eq, deriv_const]
        rw [tendsto_congr' hev] at hlim
        rw [tendsto_nhds_unique hlim tendsto_const_nhds, mul_zero]
    exact iterate_sqMulDeriv_eq_zero_of_le_one_of_ge hR l hdu_smooth hdu1 hduR

private lemma integral_mul_negSqMulDeriv_eq {u Φ : ℝ → ℝ} {R : ℝ} (hR : 1 < R)
    (hu : ContDiff ℝ ∞ u) (hu1 : u 1 = 0) (huR : u R = 0)
    (hΦ : ContDiffOn ℝ ∞ Φ (Set.Ioi (1 / 2 : ℝ))) :
    ∫ r in (1 : ℝ)..R, ((r ^ 2)⁻¹ * u r) * negSqMulDeriv Φ r =
      ∫ r in (1 : ℝ)..R, ((r ^ 2)⁻¹ * sqMulDeriv u r) * Φ r := by
  have hdΦ_cont : ContinuousOn (deriv Φ) (Set.Ioi (1 / 2 : ℝ)) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hΦ).2.continuousOn
  have hsub_icc : Set.Icc (1 : ℝ) R ⊆ Set.Ioi (1 / 2 : ℝ) := fun r (hr : 1 ≤ r ∧ r ≤ R) ↦ by
    change 1 / 2 < r; linarith [hr.1]
  have hΦ_icc : ContinuousOn Φ (Set.Icc 1 R) := hΦ.continuousOn.mono hsub_icc
  have hdΦ_icc : ContinuousOn (deriv Φ) (Set.Icc 1 R) := hdΦ_cont.mono hsub_icc
  have hu_icc : ContinuousOn u (Set.Icc 1 R) := hu.continuous.continuousOn
  have hdu_icc : ContinuousOn (deriv u) (Set.Icc 1 R) :=
    (contDiff_infty_iff_deriv.mp hu).2.continuous.continuousOn
  have hinv_icc : ContinuousOn (fun r : ℝ ↦ (r ^ 2)⁻¹) (Set.Icc 1 R) := by
    have hsq_cd : ContDiff ℝ ∞ (fun r : ℝ ↦ r ^ 2) := contDiff_id.pow 2
    exact (ContDiffOn.inv (𝕜 := ℝ) hsq_cd.contDiffOn
      fun r (hr : r ∈ Set.Icc 1 R) ↦ pow_ne_zero 2 (by linarith [hr.1])).continuousOn
  have hd_eq : ∀ r ∈ Set.Icc (1 : ℝ) R,
      deriv (fun ρ : ℝ ↦ u ρ * Φ ρ) r = deriv u r * Φ r + u r * deriv Φ r := by
    intro r hr
    have hΦ_diff : DifferentiableAt ℝ Φ r :=
      (((hΦ.differentiableOn (by simp)) r (hsub_icc hr)).differentiableAt
        (isOpen_Ioi.mem_nhds (hsub_icc hr)))
    exact deriv_mul (hu.differentiable (by simp) r) hΦ_diff
  have hftc : ∫ r in (1 : ℝ)..R, deriv (fun ρ : ℝ ↦ u ρ * Φ ρ) r = 0 := by
    have hdiff_all : ∀ r ∈ Set.uIcc (1 : ℝ) R, DifferentiableAt ℝ (fun ρ : ℝ ↦ u ρ * Φ ρ) r := by
      intro r hr
      rw [Set.uIcc_of_le hR.le] at hr
      have hΦ_diff : DifferentiableAt ℝ Φ r :=
        (((hΦ.differentiableOn (by simp)) r (hsub_icc hr)).differentiableAt
          (isOpen_Ioi.mem_nhds (hsub_icc hr)))
      exact (hu.differentiable (by simp) r).mul hΦ_diff
    have hint_all : IntervalIntegrable (deriv (fun ρ : ℝ ↦ u ρ * Φ ρ)) volume 1 R := by
      have hc : ContinuousOn (fun r : ℝ ↦ deriv u r * Φ r + u r * deriv Φ r) (Set.Icc 1 R) :=
        ContinuousOn.add (ContinuousOn.mul hdu_icc hΦ_icc) (ContinuousOn.mul hu_icc hdΦ_icc)
      exact (hc.congr fun r hr ↦ hd_eq r hr).intervalIntegrable_of_Icc hR.le
    rw [intervalIntegral.integral_deriv_eq_sub hdiff_all hint_all, huR, hu1]
    ring
  have hrew : Set.EqOn (deriv (fun ρ : ℝ ↦ u ρ * Φ ρ))
      (fun r : ℝ ↦ ((r ^ 2)⁻¹ * sqMulDeriv u r) * Φ r - ((r ^ 2)⁻¹ * u r) * negSqMulDeriv Φ r)
      (Set.uIcc 1 R) := by
    intro r hr
    rw [Set.uIcc_of_le hR.le] at hr
    rw [hd_eq r hr]
    have hr0 : r ≠ 0 := by linarith [hr.1]
    dsimp only [sqMulDeriv, negSqMulDeriv]
    field_simp [hr0]
    ring
  have hi1 : IntervalIntegrable (fun r : ℝ ↦ ((r ^ 2)⁻¹ * sqMulDeriv u r) * Φ r) volume 1 R := by
    have hsq : ContinuousOn (fun r : ℝ ↦ r ^ 2) (Set.Icc 1 R) :=
      ContinuousOn.pow (f := fun r : ℝ ↦ r) continuousOn_id 2
    have hc : ContinuousOn (fun r : ℝ ↦ ((r ^ 2)⁻¹ * sqMulDeriv u r) * Φ r) (Set.Icc 1 R) :=
      ContinuousOn.mul (ContinuousOn.mul hinv_icc (ContinuousOn.mul hsq hdu_icc)) hΦ_icc
    exact hc.intervalIntegrable_of_Icc hR.le
  have hi2 : IntervalIntegrable (fun r : ℝ ↦ ((r ^ 2)⁻¹ * u r) * negSqMulDeriv Φ r) volume 1 R := by
    have hneg_sq : ContinuousOn (fun r : ℝ ↦ -r ^ 2) (Set.Icc 1 R) :=
      ContinuousOn.neg (ContinuousOn.pow (f := fun r : ℝ ↦ r) continuousOn_id 2)
    have hc : ContinuousOn (fun r : ℝ ↦ ((r ^ 2)⁻¹ * u r) * negSqMulDeriv Φ r) (Set.Icc 1 R) :=
      ContinuousOn.mul (ContinuousOn.mul hinv_icc hu_icc) (ContinuousOn.mul hneg_sq hdΦ_icc)
    exact hc.intervalIntegrable_of_Icc hR.le
  rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_sub hi1 hi2] at hftc
  linarith

private lemma integral_mul_iterate_negSqMulDeriv_eq {R : ℝ} (hR : 1 < R) :
    ∀ (l : ℕ) {u Φ : ℝ → ℝ}, ContDiff ℝ ∞ u →
      (∀ r : ℝ, r ≤ 1 → u r = 0) → (∀ r : ℝ, R ≤ r → u r = 0) →
      ContDiffOn ℝ ∞ Φ (Set.Ioi (1 / 2 : ℝ)) →
      ∫ r in (1 : ℝ)..R, ((r ^ 2)⁻¹ * u r) * ((negSqMulDeriv^[l]) Φ r) =
        ∫ r in (1 : ℝ)..R, ((r ^ 2)⁻¹ * (sqMulDeriv^[l]) u r) * Φ r
  | 0, _, _, _, _, _, _ => rfl
  | l + 1, u, Φ, hu, hu1, huR, hΦ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
    have hdΦ : ContDiffOn ℝ ∞ (negSqMulDeriv Φ) (Set.Ioi (1 / 2 : ℝ)) :=
      (contDiff_neg.comp (contDiff_id.pow 2)).contDiffOn.mul
        ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hΦ).2
    rw [integral_mul_iterate_negSqMulDeriv_eq hR l hu hu1 huR hdΦ]
    have hlu_smooth : ContDiff ℝ ∞ ((sqMulDeriv^[l]) u) := contDiff_iterate_sqMulDeriv l hu
    have hlu_supp := iterate_sqMulDeriv_eq_zero_of_le_one_of_ge hR l hu hu1 huR
    exact integral_mul_negSqMulDeriv_eq hR hlu_smooth
      (hlu_supp.1 1 le_rfl) (hlu_supp.2 R le_rfl) hΦ

private lemma eqOn_Ioi_zero_of_iterate_sqMulDeriv_eq_zero {R : ℝ} (hR : 1 < R) :
    ∀ (l : ℕ) {w : ℝ → ℝ}, ContDiff ℝ ∞ w →
      (∀ r : ℝ, R ≤ r → w r = 0) → (∀ r : ℝ, 0 < r → (sqMulDeriv^[l]) w r = 0) →
      ∀ r : ℝ, 0 < r → w r = 0
  | 0, _, _, _, hiter, r, hr => hiter r hr
  | l + 1, w, hw, hwR, hiter, r, hr => by
    have hdw_smooth : ContDiff ℝ ∞ (sqMulDeriv w) :=
      (contDiff_id.pow 2).mul ((contDiff_infty_iff_deriv.mp hw).2)
    have hdwR : ∀ t : ℝ, R ≤ t → sqMulDeriv w t = 0 := by
      intro t ht
      dsimp only [sqMulDeriv]
      rcases lt_or_eq_of_le ht with hlt | rfl
      · have hev : w =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hlt] with x hx
          exact hwR x hx.le
        rw [hev.deriv_eq, deriv_const, mul_zero]
      · have hlim : Tendsto (deriv w) (𝓝[>] R) (𝓝 (deriv w R)) :=
          (((contDiff_infty_iff_deriv.mp hw).2.continuous).tendsto R).mono_left nhdsWithin_le_nhds
        have hev : deriv w =ᶠ[𝓝[>] R] fun _ ↦ (0 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with x (hx : R < x)
          have hev_x : w =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hx] with y hy
            exact hwR y hy.le
          rw [hev_x.deriv_eq, deriv_const]
        rw [tendsto_congr' hev] at hlim
        rw [tendsto_nhds_unique hlim tendsto_const_nhds, mul_zero]
    have hdw_zero : ∀ t : ℝ, 0 < t → sqMulDeriv w t = 0 :=
      eqOn_Ioi_zero_of_iterate_sqMulDeriv_eq_zero hR l hdw_smooth hdwR fun t ht ↦ by
        simpa only [Function.iterate_succ_apply] using hiter t ht
    by_cases hrR : R ≤ r
    · exact hwR r hrR
    · push Not at hrR
      have hd_zero : ∀ t ∈ Set.uIcc r R, deriv w t = 0 := by
        intro t ht
        rw [Set.uIcc_of_le hrR.le] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le hr ht.1
        have hsq0 := hdw_zero t ht_pos
        dsimp only [sqMulDeriv] at hsq0
        exact (mul_eq_zero.mp hsq0).resolve_left (pow_ne_zero 2 ht_pos.ne')
      have hftc : ∫ t in r..R, deriv w t = w R - w r :=
        intervalIntegral.integral_deriv_eq_sub
          (fun t _ ↦ hw.differentiable (by simp) t)
          ((contDiff_infty_iff_deriv.mp hw).2.continuous.intervalIntegrable r R)
      have hint0 : ∫ t in r..R, deriv w t = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun t ht ↦ hd_zero t ht),
          intervalIntegral.integral_zero]
      rw [hint0, hwR R le_rfl] at hftc
      linarith

private theorem eq_zero_of_radonTransform_eqOn_unitBall_of_even {n : ℕ}
    (hn : 2 ≤ n) (hn_even : Even n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_smooth : ContDiff ℝ ∞ g) (hg_cpt : HasCompactSupport g)
    (hg_ball : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, g z = 0)
    (hg_rad : ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (s : ℝ),
      |s| < 1 → (MeasureTheory.radonTransform (fun z ↦ (g z : ℂ)) u.1 s).re = 0) :
    g = 0 := by
  obtain ⟨R₀, hR₀_sub⟩ := hg_cpt.isCompact.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 1 + 1
  have hR1 : 1 < R := by dsimp only [R]; linarith [le_max_right R₀ 1]
  have hR_pos : 0 < R := lt_trans zero_lt_one hR1
  have hsuppR : ∀ z : EuclideanSpace ℝ (Fin n), R ≤ ‖z‖ → g z = 0 := by
    intro z hz
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hb := Metric.mem_closedBall.mp (hR₀_sub hmem)
    rw [dist_zero_right] at hb
    dsimp only [R] at hz
    linarith [le_max_left R₀ 1]
  refine MeasureTheory.eq_zero_of_forall_sphericalRadialCoeff_eq_zero hn hg_smooth.continuous ?_
  intro l Y hY
  let F : ℝ → ℝ := MeasureTheory.sphericalRadialCoeff g Y
  have hF_smooth : ContDiff ℝ ∞ F := contDiff_sphericalRadialCoeff hg_smooth Y
  have hF_abs_le_one : ∀ r : ℝ, |r| ≤ 1 → F r = 0 :=
    fun _ hr ↦ sphericalRadialCoeff_eq_zero_of_abs_le_one hg_smooth.continuous hg_ball Y hr
  have hF_ge_R : ∀ r : ℝ, R ≤ r → F r = 0 :=
    fun _ hr ↦ sphericalRadialCoeff_eq_zero_of_ge hR_pos hsuppR Y hr
  have hslice_zero : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∫ r in (1 : ℝ)..R, r ^ (n - 2) * F r *
        (Polynomial.normalizedGegenbauerPoly n l).eval (s / r) *
        (1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2) = 0 := by
    intro s hs
    have hs_abs : |s| < 1 := by rw [abs_of_pos hs.1]; linarith [hs.2]
    have hrad0 : (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (MeasureTheory.radonTransform (fun z ↦ (g z : ℂ)) u.1 s).re * Y u
          ∂Measure.toSphere volume) = 0 := by
      refine integral_eq_zero_of_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only [Pi.zero_apply]
      rw [hg_rad u s hs_abs, zero_mul]
    rw [MeasureTheory.integral_radonTransform_mul_sphericalHarmonic hn l hY
      hg_smooth.continuous hg_cpt s] at hrad0
    have harea_ne : MvPolynomial.sphereSurfaceArea (n - 1) ≠ 0 :=
      (MvPolynomial.sphereSurfaceArea_pos (by omega)).ne'
    have hioi0 : (∫ r in Set.Ioi |s|, r ^ (n - 2) * F r *
        (Polynomial.normalizedGegenbauerPoly n l).eval (s / r) *
        (1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2)) = 0 :=
      (mul_eq_zero.mp hrad0).resolve_left harea_ne
    have hioi_eq : (∫ r in Set.Ioi |s|, r ^ (n - 2) * F r *
        (Polynomial.normalizedGegenbauerPoly n l).eval (s / r) *
        (1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2)) =
        ∫ r in (1 : ℝ)..R, r ^ (n - 2) * F r *
          (Polynomial.normalizedGegenbauerPoly n l).eval (s / r) *
          (1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2) := by
      rw [intervalIntegral.integral_of_le hR1.le,
        ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1
      ext r
      by_cases h1r : r ∈ Set.Ioc (1 : ℝ) R
      · have hsr : r ∈ Set.Ioi |s| := by
          change |s| < r; rw [abs_of_pos hs.1]; linarith [h1r.1, hs.2]
        rw [Set.indicator_of_mem h1r, Set.indicator_of_mem hsr]
      · by_cases hr_le0 : r ≤ 0
        · have hnot_ioi : r ∉ Set.Ioi |s| := fun hmem ↦ by
            change |s| < r at hmem; linarith [abs_pos.mpr hs.1.ne']
          rw [Set.indicator_of_notMem h1r, Set.indicator_of_notMem hnot_ioi]
        · push Not at hr_le0
          have hFr : F r = 0 := by
            by_cases hr1 : r ≤ 1
            · exact hF_abs_le_one r (abs_le.mpr ⟨by linarith, hr1⟩)
            · push Not at hr1
              have hnot_le : ¬r ≤ R := fun hle ↦ h1r ⟨hr1, hle⟩
              push Not at hnot_le
              exact hF_ge_R r hnot_le.le
          simp [Set.indicator, h1r, hFr]
    rw [← hioi_eq, hioi0]
  obtain ⟨K, hK0, hrod⟩ := Polynomial.exists_rodrigues_normalizedGegenbauerPoly hn l
  let α : ℝ := (l : ℝ) + ((n : ℝ) - 3) / 2
  let ψ : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ α
  have hψ_smooth : ContDiffOn ℝ ∞ ψ (Set.Ioo (-1 : ℝ) 1) :=
    ContDiffOn.rpow_const_of_ne ((contDiff_const.sub (contDiff_id.pow 2)).contDiffOn)
      fun t (ht : t ∈ Set.Ioo (-1 : ℝ) 1) ↦ by nlinarith [ht.1, ht.2]
  have hrod_int : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∫ r in (1 : ℝ)..R, r ^ (n - 2) * F r * (iteratedDeriv l ψ) (s / r) = 0 := by
    intro s hs
    have h0 := hslice_zero s hs
    have hcongr : (∫ r in (1 : ℝ)..R, r ^ (n - 2) * F r *
        (Polynomial.normalizedGegenbauerPoly n l).eval (s / r) *
        (1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2)) =
        K * ∫ r in (1 : ℝ)..R, r ^ (n - 2) * F r * (iteratedDeriv l ψ) (s / r) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hR1.le] at hr
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
      have hsr_mem : s / r ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [div_pos hs.1 hr_pos], (div_lt_one hr_pos).mpr (by linarith [hs.2, hr.1])⟩
      have hrod_sr := hrod (s / r) hsr_mem
      rw [div_pow] at hrod_sr
      calc
        r ^ (n - 2) * F r * (Polynomial.normalizedGegenbauerPoly n l).eval (s / r) *
            (1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2)
          = r ^ (n - 2) * F r *
              ((1 - s ^ 2 / r ^ 2) ^ (((n : ℝ) - 3) / 2) *
                (Polynomial.normalizedGegenbauerPoly n l).eval (s / r)) := by ring
        _ = r ^ (n - 2) * F r * (K * (iteratedDeriv l ψ) (s / r)) := by rw [hrod_sr]
        _ = K * (r ^ (n - 2) * F r * (iteratedDeriv l ψ) (s / r)) := by ring
    rw [hcongr] at h0
    exact (mul_eq_zero.mp h0).resolve_left hK0
  let u₀ : ℝ → ℝ := fun r ↦ Real.smoothTransition (4 * r - 2) * r ^ n * F r
  have hu₀_smooth : ContDiff ℝ ∞ u₀ :=
    ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (contDiff_id.pow n)).mul hF_smooth
  have hu₀_le : ∀ r : ℝ, r ≤ 1 → u₀ r = 0 := by
    intro r hr
    dsimp only [u₀]
    by_cases hr_half : r ≤ 1 / 2
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
    · push Not at hr_half
      rw [hF_abs_le_one r (abs_le.mpr ⟨by linarith, hr⟩), mul_zero]
  have hu₀_ge : ∀ r : ℝ, R ≤ r → u₀ r = 0 := fun r hr ↦ by simp [u₀, hF_ge_R r hr]
  let G : ℝ → ℝ := fun r ↦ (r ^ 2)⁻¹ * (sqMulDeriv^[l]) u₀ r
  have hG_int : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∫ r in (1 : ℝ)..R, G r * (1 - s ^ 2 / r ^ 2) ^ α = 0 := by
    intro s hs
    let Φ : ℝ → ℝ := fun ρ ↦ ψ (s / ρ)
    have hΦ_smooth : ContDiffOn ℝ ∞ Φ (Set.Ioi (1 / 2 : ℝ)) := by
      refine hψ_smooth.comp
        (contDiffOn_const.div contDiffOn_id fun ρ (hρ : 1 / 2 < ρ) ↦ by linarith)
        fun ρ (hρ : 1 / 2 < ρ) ↦ ?_
      have hρ_pos : 0 < ρ := by linarith
      exact ⟨by linarith [div_pos hs.1 hρ_pos], (div_lt_one hρ_pos).mpr (by linarith [hs.2])⟩
    have hchain : (∫ r in (1 : ℝ)..R, r ^ (n - 2) * F r * (iteratedDeriv l ψ) (s / r)) =
        (s ^ l)⁻¹ * ∫ r in (1 : ℝ)..R, ((r ^ 2)⁻¹ * u₀ r) * ((negSqMulDeriv^[l]) Φ r) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hR1.le] at hr
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
      have hr_half : 1 / 2 < r := by linarith [hr.1]
      rw [iterate_negSqMulDeriv_comp_div l hψ_smooth hs hr_half]
      have hpow_eq : (r ^ 2)⁻¹ * u₀ r = r ^ (n - 2) * F r := by
        dsimp only [u₀]
        rw [Real.smoothTransition.one_of_one_le (by linarith [hr.1]), one_mul]
        have hn_split : n = 2 + (n - 2) := (Nat.add_sub_of_le hn).symm
        conv_lhs => rw [hn_split, pow_add]
        field_simp [pow_ne_zero 2 hr_pos.ne']
      rw [hpow_eq]
      have hsl_ne : s ^ l ≠ 0 := pow_ne_zero l hs.1.ne'
      calc
        r ^ (n - 2) * F r * (iteratedDeriv l ψ) (s / r)
          = ((s ^ l)⁻¹ * s ^ l) * (r ^ (n - 2) * F r * (iteratedDeriv l ψ) (s / r)) := by
            rw [inv_mul_cancel₀ hsl_ne, one_mul]
        _ = (s ^ l)⁻¹ * (r ^ (n - 2) * F r * (s ^ l * (iteratedDeriv l ψ) (s / r))) := by ring
    have hibp := integral_mul_iterate_negSqMulDeriv_eq hR1 l hu₀_smooth hu₀_le hu₀_ge hΦ_smooth
    have h0 := hrod_int s hs
    rw [hchain, hibp] at h0
    have h1 := (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (pow_ne_zero l hs.1.ne'))
    refine (Eq.trans ?_ h1)
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp only [G, Φ, ψ]
    rw [div_pow]
  have hlu₀_supp := iterate_sqMulDeriv_eq_zero_of_le_one_of_ge hR1 l hu₀_smooth hu₀_le hu₀_ge
  have hG_le : ∀ r : ℝ, r ≤ 1 → G r = 0 := fun r hr ↦ by simp [G, hlu₀_supp.1 r hr]
  have hG_ge : ∀ r : ℝ, R ≤ r → G r = 0 := fun r hr ↦ by simp [G, hlu₀_supp.2 r hr]
  have hG_smooth : ContDiff ℝ ∞ G := by
    refine contDiff_iff_contDiffAt.mpr fun r ↦ ?_
    by_cases hr1 : r < 1
    · have hzero : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (0 : ℝ)) (Set.Iio 1) := contDiffOn_const
      exact (hzero.congr fun t ht ↦ hG_le t ht.le).contDiffAt (isOpen_Iio.mem_nhds hr1)
    · push Not at hr1
      have hioi : ContDiffOn ℝ ∞ G (Set.Ioi (1 / 2 : ℝ)) :=
        ((contDiff_id.pow 2).contDiffOn.inv
          fun t (ht : t ∈ Set.Ioi (1 / 2 : ℝ)) ↦
            pow_ne_zero 2 (by change 1 / 2 < t at ht; dsimp only [id]; linarith)).mul
          (contDiff_iterate_sqMulDeriv l hu₀_smooth).contDiffOn
      exact hioi.contDiffAt (isOpen_Ioi.mem_nhds (by change 1 / 2 < r; linarith))
  obtain ⟨m, rfl⟩ := hn_even
  have hm1 : 1 ≤ m := by omega
  let k : ℕ := l + m - 1
  have hexp_eq : α = (2 * (k : ℝ) - 1) / 2 := by
    dsimp only [α, k]
    have hcast : ((l + m - 1 : ℕ) : ℝ) = (l : ℝ) + (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hcast]
    push_cast
    ring
  have hG_int_ab : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 2),
      ∫ r in (1 / 2 : ℝ)..(R + 1), G r * (1 - s ^ 2 / r ^ 2) ^ (((2 * (k : ℝ) - 1) / 2)) = 0 := by
    have hioo_ab : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ∫ r in (1 / 2 : ℝ)..(R + 1), G r * (1 - s ^ 2 / r ^ 2) ^ (((2 * (k : ℝ) - 1) / 2)) = 0 := by
      intro s hs
      rw [← hexp_eq, intervalIntegral.integral_of_le (by linarith : (1 / 2 : ℝ) ≤ R + 1)]
      have h1R : ∫ r in Set.Ioc (1 : ℝ) R, G r * (1 - s ^ 2 / r ^ 2) ^ α = 0 := by
        rw [← intervalIntegral.integral_of_le hR1.le]
        exact hG_int s hs
      rw [← h1R, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1
      ext r
      by_cases h1r : r ∈ Set.Ioc (1 : ℝ) R
      · have hsr : r ∈ Set.Ioc (1 / 2 : ℝ) (R + 1) := ⟨by linarith [h1r.1], by linarith [h1r.2]⟩
        rw [Set.indicator_of_mem h1r, Set.indicator_of_mem hsr]
      · have hGr0 : G r = 0 := by
          by_cases hr1 : r ≤ 1
          · exact hG_le r hr1
          · push Not at hr1
            have hnot_le : ¬r ≤ R := fun hle ↦ h1r ⟨hr1, hle⟩
            push Not at hnot_le
            exact hG_ge r hnot_le.le
        simp [Set.indicator, h1r, hGr0]
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have hJ_cont := continuousAt_zero_integral_one_sub_div_sq_rpow
        (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (1 / 2 : ℝ) < R + 1)
        (((2 * (k : ℝ) - 1) / 2)) (hG_smooth.continuous.continuousOn)
      have hlim : Tendsto
          (fun t : ℝ ↦ ∫ r in (1 / 2 : ℝ)..(R + 1),
            G r * (1 - t ^ 2 / r ^ 2) ^ (((2 * (k : ℝ) - 1) / 2)))
          (𝓝[>] 0)
          (𝓝 (∫ r in (1 / 2 : ℝ)..(R + 1),
            G r * (1 - (0 : ℝ) ^ 2 / r ^ 2) ^ (((2 * (k : ℝ) - 1) / 2)))) :=
        hJ_cont.tendsto.mono_left nhdsWithin_le_nhds
      have hev : (fun t : ℝ ↦ ∫ r in (1 / 2 : ℝ)..(R + 1),
          G r * (1 - t ^ 2 / r ^ 2) ^ (((2 * (k : ℝ) - 1) / 2))) =ᶠ[𝓝[>] 0]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
        exact hioo_ab t ht
      rw [tendsto_congr' hev] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · exact hioo_ab s ⟨hs_pos, hs.2⟩
  have hG_ioo_zero := eqOn_Ioo_zero_of_integral_one_sub_div_sq_rpow_eq_zero
    (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (1 / 2 : ℝ) < R + 1) k
    hG_smooth hG_int_ab
  have hlu₀_zero : ∀ r : ℝ, 0 < r → (sqMulDeriv^[l]) u₀ r = 0 := by
    intro r hr
    by_cases hr1 : r ≤ 1
    · exact hlu₀_supp.1 r hr1
    · push Not at hr1
      by_cases hrR : R ≤ r
      · exact hlu₀_supp.2 r hrR
      · push Not at hrR
        have hGr0 := hG_ioo_zero r ⟨by linarith, by linarith⟩
        dsimp only [G] at hGr0
        exact (mul_eq_zero.mp hGr0).resolve_left (inv_ne_zero (pow_ne_zero 2 hr.ne'))
  have hu₀_zero := eqOn_Ioi_zero_of_iterate_sqMulDeriv_eq_zero hR1 l hu₀_smooth hu₀_ge hlu₀_zero
  intro r hr
  by_cases hr1 : r ≤ 1
  · exact hF_abs_le_one r (abs_le.mpr ⟨by linarith, hr1⟩)
  · push Not at hr1
    have hu0r := hu₀_zero r hr
    dsimp only [u₀] at hu0r
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul] at hu0r
    exact (mul_eq_zero.mp hu0r).resolve_left (pow_ne_zero (m + m) hr.ne')

private lemma re_radonTransform_comp_add_smul {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (s : ℝ) :
    (MeasureTheory.radonTransform (fun z ↦ (f (x₀ + δ • z) : ℂ)) u.1 s).re =
      |δ⁻¹| ^ (Module.finrank ℝ ↥(MeasureTheory.orthogonalHyperplane u.1)) *
        (MeasureTheory.radonTransform (fun x ↦ (f x : ℂ)) u.1 (⟪x₀, u.1⟫_ℝ + δ * s)).re := by
  have hlhs : (∫ y : ↥(MeasureTheory.orthogonalHyperplane u.1),
      (f (x₀ + δ • (s • u.1 + y.1)) : ℂ)) =
      ((∫ y : ↥(MeasureTheory.orthogonalHyperplane u.1),
        f (x₀ + δ • (s • u.1 + y.1)) : ℝ) : ℂ) :=
    integral_ofReal
  have hrhs : (∫ y : ↥(MeasureTheory.orthogonalHyperplane u.1),
      (f ((⟪x₀, u.1⟫_ℝ + δ * s) • u.1 + y.1) : ℂ)) =
      ((∫ y : ↥(MeasureTheory.orthogonalHyperplane u.1),
        f ((⟪x₀, u.1⟫_ℝ + δ * s) • u.1 + y.1) : ℝ) : ℂ) :=
    integral_ofReal
  rw [MeasureTheory.radonTransform_apply, MeasureTheory.radonTransform_apply,
    hlhs, hrhs, Complex.ofReal_re, Complex.ofReal_re]
  let x₀_perp : ↥(MeasureTheory.orthogonalHyperplane u.1) :=
    ⟨x₀ - ⟪x₀, u.1⟫_ℝ • u.1,
      MeasureTheory.sub_inner_smul_mem_orthogonalHyperplane u.1 (norm_eq_of_mem_sphere u) x₀⟩
  let Φ : ↥(MeasureTheory.orthogonalHyperplane u.1) → ℝ :=
    fun w ↦ f ((⟪x₀, u.1⟫_ℝ + δ * s) • u.1 + w.1)
  have h1 := Measure.integral_comp_smul
    (volume : Measure ↥(MeasureTheory.orthogonalHyperplane u.1)) Φ δ
  have h2 := MeasureTheory.integral_add_left_eq_self (μ := volume)
    (fun y : ↥(MeasureTheory.orthogonalHyperplane u.1) ↦ Φ (δ • y)) (δ⁻¹ • x₀_perp)
  rw [← h2, smul_eq_mul] at h1
  have hcongr : (∫ y : ↥(MeasureTheory.orthogonalHyperplane u.1), f (x₀ + δ • (s • u.1 + y.1))) =
      ∫ y : ↥(MeasureTheory.orthogonalHyperplane u.1), Φ (δ • (δ⁻¹ • x₀_perp + y)) := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [Φ]
    rw [Submodule.coe_smul_of_tower, Submodule.coe_add, Submodule.coe_smul_of_tower]
    congr 1
    have hcoeff : x₀ = ⟪x₀, u.1⟫_ℝ • u.1 + x₀_perp.1 := by
      dsimp only [x₀_perp]; abel
    conv_lhs => rw [hcoeff]
    rw [smul_add, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, add_smul]
    abel
  rw [hcongr, h1]
  simp only [abs_inv, abs_pow, inv_pow]
  rfl

/-- **Theorem 2.7 (`\label{ucp-rad}`, spherical-harmonic proof, Subsection 4.2)**: Let `n ≥ 2` be
an even integer, `U ⊆ ℝ^n` a nonempty open set, and `f ∈ C_c^∞(ℝ^n)`. If `f` vanishes on `U` and
its hyperplane Radon transform vanishes on all hyperplanes intersecting `U`, then `f = 0`. -/
theorem eq_zero_of_radonTransform_eqOn_open_of_even_via_sphericalHarmonics {n : ℕ}
    (hn : 2 ≤ n) (hn_even : Even n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hne : U.Nonempty)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_smooth : ContDiff ℝ ∞ f) (hf_cpt : HasCompactSupport f)
    (hfU : ∀ x ∈ U, f x = 0)
    (hRad : ∀ (u : EuclideanSpace ℝ (Fin n)) (s : ℝ),
      ‖u‖ = 1 → (∃ x ∈ U, ⟪x, u⟫_ℝ = s) →
        MeasureTheory.radonTransform (fun x ↦ (f x : ℂ)) u s = 0) :
    f = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx₀)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ f (x₀ + δ • z)
  have hg_smooth : ContDiff ℝ ∞ g :=
    hf_smooth.comp (contDiff_const.add (contDiff_id.const_smul δ))
  have hg_cpt : HasCompactSupport g := by
    let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
      (Homeomorph.smulOfNeZero δ hδ.ne').trans (Homeomorph.addLeft x₀)
    exact hf_cpt.comp_homeomorph e
  have hg_ball : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, g z = 0 := by
    intro z hz
    refine hfU (x₀ + δ • z) (hδ_sub ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδ.le]
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    nlinarith
  have hg_rad : ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (s : ℝ),
      |s| < 1 → (MeasureTheory.radonTransform (fun z ↦ (g z : ℂ)) u.1 s).re = 0 := by
    intro u s hs
    dsimp only [g]
    rw [re_radonTransform_comp_add_smul x₀ hδ u s]
    let x : EuclideanSpace ℝ (Fin n) := x₀ + (δ * s) • u.1
    have hxU : x ∈ U := by
      refine hδ_sub ?_
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp only [x]
      rw [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs,
        abs_mul, abs_of_pos hδ]
      nlinarith
    have hx_inner : ⟪x, u.1⟫_ℝ = ⟪x₀, u.1⟫_ℝ + δ * s := by
      dsimp only [x]
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u]
      ring
    rw [hRad u.1 (⟪x₀, u.1⟫_ℝ + δ * s) (norm_eq_of_mem_sphere u) ⟨x, hxU, hx_inner⟩,
      Complex.zero_re, mul_zero]
  have hg_zero : g = 0 :=
    eq_zero_of_radonTransform_eqOn_unitBall_of_even hn hn_even hg_smooth hg_cpt hg_ball hg_rad
  ext y
  rw [Pi.zero_apply]
  have hy_eq : f y = g (δ⁻¹ • (y - x₀)) := by
    dsimp only [g]
    rw [smul_inv_smul₀ hδ.ne', add_sub_cancel]
  rw [hy_eq, hg_zero, Pi.zero_apply]

end EvenDimensionSphericalHarmonicUCP

section IntendedDomainNonVacuity

/-- **Intended-domain non-vacuity and nontrivial slice check**:
1. The hypotheses of `eq_zero_of_dPlaneNormal_vanishesToInfiniteOrderAt` are jointly inhabited for
   `n = 3`, `d = 1`, `U = Metric.ball 0 1`, `x₀ = 0`, and `f = 0`.
2. The hypotheses of `eq_zero_of_radonTransform_eqOn_open_of_even_via_sphericalHarmonics` are
   jointly inhabited for `n = 2`, `U = Metric.ball 0 1`, and `f = 0`.
3. There exists a smooth compactly supported radial function `ψ : EuclideanSpace ℝ (Fin 2) → ℝ`
   vanishing on `Metric.ball 0 1` whose degree-`0` spherical harmonic radial coefficient
   `MeasureTheory.sphericalRadialCoeff ψ Y₀ 2` is strictly positive for the constant harmonic
   `Y₀ = 1 ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 2) 0`. -/
theorem intended_domain_nonvacuity_and_nontrivial_slice :
    (∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (x₀ : EuclideanSpace ℝ (Fin 3))
        (f : EuclideanSpace ℝ (Fin 3) → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        (∀ x ∈ U, f x = 0) ∧
        VanishesToInfiniteOrderAt (MeasureTheory.dPlaneNormal (d := 1) f) x₀) ∧
    (∃ (U : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsOpen U ∧ U.Nonempty ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        (∀ x ∈ U, f x = 0) ∧
        ∀ (u : EuclideanSpace ℝ (Fin 2)) (s : ℝ),
          ‖u‖ = 1 → (∃ x ∈ U, ⟪x, u⟫_ℝ = s) →
            MeasureTheory.radonTransform (fun x ↦ (f x : ℂ)) u s = 0) ∧
    (∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
        (Y₀ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)),
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ψ x = 0) ∧
        Y₀ ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 2) 0 ∧
        0 < MeasureTheory.sphericalRadialCoeff ψ Y₀ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Metric.ball 0 1, 0, 0, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one,
      contDiff_const, HasCompactSupport.zero, fun _ _ ↦ rfl, ?_⟩
    have hN0 : MeasureTheory.dPlaneNormal (d := 1) (0 : EuclideanSpace ℝ (Fin 3) → ℝ) = 0 := by
      ext x
      rw [MeasureTheory.dPlaneNormal_eq_integral_riesz (by omega) (by omega)
        continuous_zero HasCompactSupport.zero x]
      simp
    rw [hN0]
    exact VanishesToInfiniteOrderAt.of_eqOn_nhds Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one) fun _ _ ↦ rfl
  · refine ⟨Metric.ball 0 1, 0, Metric.isOpen_ball, ⟨0, Metric.mem_ball_self zero_lt_one⟩,
      contDiff_const, HasCompactSupport.zero, fun _ _ ↦ rfl, fun u s _ _ ↦ ?_⟩
    have h0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x : ℂ)) =
        0 := rfl
    rw [h0, MeasureTheory.radonTransform_zero]
  · obtain ⟨φ, hφ_supp, _, hφ_cd, _, hφ_four⟩ :=
      exists_contDiff_tsupport_subset (s := Set.Ioo (1 : ℝ) 9) (x := (4 : ℝ)) (n := (⊤ : ℕ∞))
        (Ioo_mem_nhds (by norm_num : (1 : ℝ) < 4) (by norm_num : (4 : ℝ) < 9))
    have hφ_zero : ∀ t : ℝ, t ∉ Set.Ioo (1 : ℝ) 9 → φ t = 0 := fun t ht ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (hφ_supp hmem)
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ φ (‖x‖ ^ 2)
    have hψ_smooth : ContDiff ℝ ∞ ψ :=
      (hφ_cd.of_le (by exact_mod_cast le_top)).comp (contDiff_norm_sq ℝ)
    have hψ_cpt : HasCompactSupport ψ := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3) fun x hx ↦ ?_
      rw [Function.mem_support] at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hnot
      push Not at hnot
      refine hx (hφ_zero (‖x‖ ^ 2) fun hmem ↦ ?_)
      have hsq : (3 : ℝ) ^ 2 < ‖x‖ ^ 2 := by nlinarith
      linarith [hmem.2]
    have hψ_ball : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ψ x = 0 := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      refine hφ_zero (‖x‖ ^ 2) fun hmem ↦ ?_
      have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
      linarith [hmem.1]
    let Y₀ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ) :=
      MvPolynomial.sphereEval (1 : MvPolynomial (Fin 2) ℝ)
    have hY₀_mem : Y₀ ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 2) 0 := by
      rw [MvPolynomial.mem_sphericalHarmonicSubmodule_iff]
      refine ⟨1, MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨?_, ?_⟩, rfl⟩
      · simpa using MvPolynomial.isHomogeneous_one (Fin 2) ℝ
      · rw [MvPolynomial.laplacian_apply]
        simp
    refine ⟨ψ, Y₀, hψ_smooth, hψ_cpt, hψ_ball, hY₀_mem, ?_⟩
    rw [MeasureTheory.sphericalRadialCoeff_apply]
    have hcongr : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ψ ((2 : ℝ) • θ.1) * Y₀ θ) = fun _ ↦ (1 : ℝ) := by
      ext θ
      have hnorm_sq : ‖(2 : ℝ) • θ.1‖ ^ 2 = 4 := by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg (by norm_num)]
        norm_num
      have hY0_val : Y₀ θ = 1 := by
        dsimp only [Y₀]
        rw [MvPolynomial.sphereEval_apply, map_one]
      dsimp only [ψ]
      rw [hnorm_sq, hφ_four, hY0_val, mul_one]
    rw [hcongr, integral_const, smul_eq_mul, mul_one,
      MvPolynomial.toSphere_volume_real_univ (by omega : 1 ≤ 2)]
    exact MvPolynomial.sphereSurfaceArea_pos (by omega : 1 ≤ 2)

end IntendedDomainNonVacuity

end Papers.arxiv_2502_07249

end
