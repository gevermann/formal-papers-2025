module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Ebner, Daniel Hlubinka, "A
   goodness-of-fit test for the Zeta distribution with unknown parameter", arXiv:2512.24128,
   https://arxiv.org/abs/2512.24128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24128.AsymptoticEquivalence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Fixed-Center (`s_0`) Lemma 2.1: Drift Expansion, Sharpness, and Counterexample

Formalizes the fixed-center (`s_0`) analysis of Lemma 2.1 (`\label{lem:asy_equiv}`,
`main.tex`, lines 294–398; `README.md#formalization-notes`, §3)
of Bruno Ebner and Daniel Hlubinka, *A goodness-of-fit test for the Zeta distribution with unknown
parameter* (`arXiv:2512.24128v1`), under standard Lean axioms:

* `tendsto_prob_norm_tildeSteinLp_sub_hatSteinLp_of_tendsto_sqrt_mul_sq` &
  `tendsto_prob_norm_empiricalSteinLp_sub_hatSteinLp_of_tendsto_sqrt_mul_sq`:
  `‖\widetilde{Z}_n(·; s_0) - \widehat{Z}_n(·; s_0)‖_{L^2_w} = o_{\mathbb{P}}(1)` and
  `‖Z_n(·; \widehat{s}_n) - \widehat{Z}_n(·; s_0)‖_{L^2_w} = o_{\mathbb{P}}(1)` whenever
  `√n (s_n - s_0)^2 → 0` (including the classical i.i.d. case `s_n = s_0`).
* `tendsto_prob_norm_tildeSteinLp_sub_hatSteinLp_fixed_center_iff`:
  for any integrable, a.e. positive weight `w` on `[0, 1]`, `s_0`-centered Part 2 of Lemma 2.1
  holds **if and only if** `√n (s_n - s_0)^2 → 0`, because the deterministic drift coefficient in
  `L^2_w` is strictly nonzero for every `s_0 > 1`.
* `lemma_asy_equiv_partTwo_fixed_center_counterexample`:
  explicit slow-drift triangular-array counterexample `s_n = 4 + (n + 1)^(-1/5) → 4` (`w = 1`)
  showing that `‖\widetilde{Z}_n(·; 4) - \widehat{Z}_n(·; 4)‖_{L^2_w} → +∞` in probability under
  Section 2.1's standing assumptions `1 < s_n` and `s_n → s_0 > 1`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2512_24128

open RiemannZeta

/-! ### 1. Non-Vanishing `L^2_w` Drift and Fixed-Center Expansion for Part 2 -/

section FixedCenterPartTwo

private lemma abs_sub_le_abs_sub_of_mem_segment_ae {x y u : ℝ} (hu : u ∈ segment ℝ x y) :
    |u - x| ≤ |y - x| := by
  have hu_mem : u ∈ uIcc x y := by rwa [segment_eq_uIcc] at hu
  rw [abs_le]
  rcases le_total x y with hle | hle
  · rw [uIcc_of_le hle] at hu_mem
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩
  · rw [uIcc_of_ge hle] at hu_mem
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    exact ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩

private def scoreCrossExpectedSteinDeriv (s₀ t : ℝ) : ℝ :=
  ∫ x : ℕ, steinKernelDeriv s₀ x t * zetaScore s₀ x ∂zipfMeasure s₀

private lemma scoreCrossExpectedSteinDeriv_eq_tsum {s₀ : ℝ} (hs₀ : 1 < s₀) (t : ℝ) :
    scoreCrossExpectedSteinDeriv s₀ t =
      ((1 - t) / riemannZetaReal s₀) * ∑' k : ℕ,
        if k < 2 then 0
        else t ^ (k - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ * (k : ℝ) ^ (-s₀) *
          Real.log ((k : ℝ) / ((k : ℝ) - 1)) * zetaScore s₀ k := by
  rw [scoreCrossExpectedSteinDeriv, zipfMeasure_eq_sum_dirac hs₀,
    integral_sum_dirac (zipfWeight_ne_top s₀)]
  simp_rw [smul_eq_mul, zipfWeight_toReal hs₀, zipfWeightReal_def, ← riemannZetaReal_def]
  have hterm (k : ℕ) : ((k : ℝ) ^ (-s₀) / riemannZetaReal s₀) *
        (steinKernelDeriv s₀ k t * zetaScore s₀ k) =
      ((1 - t) / riemannZetaReal s₀) *
        (if k < 2 then 0 else t ^ (k - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ * (k : ℝ) ^ (-s₀) *
          Real.log ((k : ℝ) / ((k : ℝ) - 1)) * zetaScore s₀ k) := by
    by_cases hk : k < 2
    · simp only [hk, ↓reduceIte, mul_zero, steinKernelDeriv_def, show ¬ (2 ≤ k) by omega, zero_mul]
    · simp only [hk, ↓reduceIte]; rw [steinKernelDeriv_of_two_le s₀ (by omega : 2 ≤ k) t]
      ring
  simp_rw [hterm, tsum_mul_left]

private lemma abs_scoreCrossExpectedSteinDeriv_le {s₀ : ℝ} (hs₀ : 1 < s₀) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |scoreCrossExpectedSteinDeriv s₀ t| ≤
      (Real.log 2 * 2 ^ max s₀ 0) * ∫ x : ℕ, |zetaScore s₀ x| ∂zipfMeasure s₀ := by
  have _ := isProbabilityMeasure_zipfMeasure hs₀
  rw [scoreCrossExpectedSteinDeriv, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm
    (fun x : ℕ ↦ steinKernelDeriv s₀ x t * zetaScore s₀ x)).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((integrable_zetaScore_zipfMeasure hs₀).norm.const_mul _)
    (Eventually.of_forall fun x ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_steinKernelDeriv_le s₀ x ht) (abs_nonneg _)

private lemma continuousOn_scoreCrossExpectedSteinDeriv {s₀ : ℝ} (hs₀ : 1 < s₀) :
    ContinuousOn (scoreCrossExpectedSteinDeriv s₀) (Set.Icc (0 : ℝ) 1) := by
  have _ := isProbabilityMeasure_zipfMeasure hs₀
  refine continuousOn_of_dominated
    (F := fun t x ↦ steinKernelDeriv s₀ x t * zetaScore s₀ x)
    (bound := fun x ↦ (Real.log 2 * 2 ^ max s₀ 0) * |zetaScore s₀ x|)
    (fun _ _ ↦ Measurable.of_discrete.aestronglyMeasurable)
    (fun _ ht ↦ Eventually.of_forall fun x ↦ by
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_steinKernelDeriv_le s₀ x ht) (abs_nonneg _))
    ((integrable_zetaScore_zipfMeasure hs₀).norm.const_mul _)
    (Eventually.of_forall fun x ↦
      ((continuous_steinKernelDeriv s₀ x).mul continuous_const).continuousOn)

private lemma memLp_scoreCrossExpectedSteinDeriv (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) {s₀ : ℝ} (hs₀ : 1 < s₀) :
    MemLp (scoreCrossExpectedSteinDeriv s₀) 2 (unitIntervalWeightMeasure w) := by
  have _ := isFiniteMeasure_unitIntervalWeightMeasure hw_int
  refine MemLp.of_bound ?_
    ((Real.log 2 * 2 ^ max s₀ 0) * ∫ x : ℕ, |zetaScore s₀ x| ∂zipfMeasure s₀) ?_
  · rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_Icc_unitIntervalWeightMeasure w)]
    exact (continuousOn_scoreCrossExpectedSteinDeriv hs₀).aestronglyMeasurable measurableSet_Icc
  · filter_upwards [ae_mem_Icc_unitIntervalWeightMeasure w] with t ht
    simpa only [Real.norm_eq_abs] using abs_scoreCrossExpectedSteinDeriv_le hs₀ ht

private def scoreCrossExpectedSteinDerivLp (w : ℝ → ℝ)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) {s₀ : ℝ} (hs₀ : 1 < s₀) :
    Lp ℝ 2 (unitIntervalWeightMeasure w) :=
  (memLp_scoreCrossExpectedSteinDeriv w hw_int hs₀).toLp (scoreCrossExpectedSteinDeriv s₀)

private lemma hasDerivAt_zipfWeightReal {u : ℝ} (hu : 1 < u) {x : ℕ} (hx : x ≠ 0) :
    HasDerivAt (fun r ↦ zipfWeightReal r x) (zipfWeightReal u x * zetaScore u x) u := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)
  have hev : (fun r ↦ zipfWeightReal r x) =ᶠ[𝓝 u]
      fun r ↦ (x : ℝ) ^ (-r) / riemannZetaReal r := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one.trans hu)] with r _
    rw [zipfWeightReal_def, ← riemannZetaReal_def]
  have hd_num : HasDerivAt (fun r ↦ (x : ℝ) ^ (-r)) (-Real.log (x : ℝ) * (x : ℝ) ^ (-u)) u :=
    (((hasDerivAt_id u).neg).const_rpow hx_pos).congr_deriv
      (by simp only [Pi.neg_apply, id_eq]; ring)
  have hd_den : HasDerivAt riemannZetaReal (deriv riemannZetaReal u) u := by
    have h := hasDerivAt_riemannZetaReal hu; rwa [← h.deriv] at h
  have hζ_ne : riemannZetaReal u ≠ 0 := (riemannZetaReal_pos hu).ne'
  refine ((hd_num.div hd_den hζ_ne).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [zipfWeightReal_def, ← riemannZetaReal_def, zetaScore_def, negLogDerivZeta_def]
  field_simp [hζ_ne]; ring

private lemma crossExpectedSteinDerivLp_taylor_bounds
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    {s₀ : ℝ} (hs₀ : 1 < s₀) :
    let a := (1 + s₀) / 2
    let b := 2 * s₀
    ∃ K₁ ≥ 0, ∃ K₂ ≥ 0, ∀ r ∈ Set.Icc a b, ∀ (hr : 1 < r),
      ‖crossExpectedSteinDerivLp w hw_int hr s₀ - expectedSteinDerivLp w hw_int s₀‖ ≤
          K₁ * |r - s₀| ∧
        ‖crossExpectedSteinDerivLp w hw_int hr s₀ - expectedSteinDerivLp w hw_int s₀ -
            (r - s₀) • scoreCrossExpectedSteinDerivLp w hw_int hs₀‖ ≤
          K₂ * (r - s₀) ^ 2 := by
  intro a b
  have ha : 1 < a := by dsimp [a]; linarith
  have hs₀_icc : s₀ ∈ Set.Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hI_cont : ContinuousOn zetaFisherInfo (Set.Icc a b) :=
    contDiffOn_zetaFisherInfo.continuousOn.mono fun _ hu ↦ lt_of_lt_of_le ha hu.1
  obtain ⟨MI_raw, hMI_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hI_cont
  let MI : ℝ := max MI_raw 0
  have hMI_nn : 0 ≤ MI := le_max_right _ _
  let μa : ℝ := negLogDerivZeta a
  have hμa_pos : 0 < μa := negLogDerivZeta_pos ha
  let B : ℕ → ℝ := fun x ↦
    if x = 0 then 0 else ((Real.log (x : ℝ) + μa) ^ 2 + MI) * (x : ℝ) ^ (-a)
  have hB_nn (x : ℕ) : 0 ≤ B x := by
    dsimp [B]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (add_nonneg (sq_nonneg _) hMI_nn) (Real.rpow_nonneg (Nat.cast_nonneg x) _)
  have hB_sum : Summable B := by
    have hs0 := (hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal ha 0).summable
    have hs1 := (hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal ha 1).summable
    have hs2 := (hasSum_nat_log_pow_mul_rpow_neg_riemannZetaReal ha 2).summable
    refine (((hs2.add (hs1.mul_left (2 * μa))).add
      (hs0.mul_left (μa ^ 2 + MI)))).congr fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp [B]
    · simp only [B, hx, ↓reduceIte, pow_zero, pow_one, one_mul]; ring
  have hweight_quad (r : ℝ) (hr_icc : r ∈ Set.Icc a b) (x : ℕ) :
      |zipfWeightReal r x - zipfWeightReal s₀ x -
          (zipfWeightReal s₀ x * zetaScore s₀ x) * (r - s₀)| ≤ B x * (r - s₀) ^ 2 := by
    rcases eq_or_ne x 0 with rfl | hx
    · have hr1 : 1 < r := lt_of_lt_of_le ha hr_icc.1
      simp [zipfWeightReal_zero (by linarith : r ≠ 0),
        zipfWeightReal_zero (by linarith : s₀ ≠ 0), B]
    · let gw : ℝ → ℝ := fun u ↦ zipfWeightReal u x
      let gw' : ℝ → ℝ := fun u ↦ zipfWeightReal u x * zetaScore u x
      have hgw'_diff (u : ℝ) (hu : u ∈ segment ℝ s₀ r) : |gw' u - gw' s₀| ≤ B x * |u - s₀| := by
        have hseg : segment ℝ s₀ u ⊆ segment ℝ s₀ r :=
          (convex_segment s₀ r).segment_subset (left_mem_segment ℝ s₀ r) hu
        have hderiv : ∀ v ∈ segment ℝ s₀ u,
            HasDerivWithinAt gw'
              (zipfWeightReal v x * zetaScore v x ^ 2 - zipfWeightReal v x * zetaFisherInfo v)
              (segment ℝ s₀ u) v := fun v hv ↦ by
          have hv_icc : v ∈ Set.Icc a b := (convex_Icc a b).segment_subset hs₀_icc hr_icc (hseg hv)
          have hv1 : 1 < v := lt_of_lt_of_le ha hv_icc.1
          have hd1 := hasDerivAt_zipfWeightReal hv1 hx
          have hd2 : HasDerivAt (fun w ↦ zetaScore w x) (-zetaFisherInfo v) v := by
            simpa [zetaScore_def] using (hasDerivAt_negLogDerivZeta hv1).const_add (-Real.log x)
          exact (hd1.mul hd2).congr_deriv (by ring) |>.hasDerivWithinAt
        have hbound : ∀ v ∈ segment ℝ s₀ u,
            ‖zipfWeightReal v x * zetaScore v x ^ 2 -
              zipfWeightReal v x * zetaFisherInfo v‖ ≤ B x := fun v hv ↦ by
          have hv_icc : v ∈ Set.Icc a b := (convex_Icc a b).segment_subset hs₀_icc hr_icc (hseg hv)
          have hv1 : 1 < v := lt_of_lt_of_le ha hv_icc.1
          have hzw_nn : 0 ≤ zipfWeightReal v x := zipfWeightReal_nonneg hv1 x
          have hzw_le : zipfWeightReal v x ≤ (x : ℝ) ^ (-a) := by
            rw [zipfWeightReal_def, ← riemannZetaReal_def]
            have h1 := (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg x) (-v))
              (one_lt_riemannZetaReal hv1).le)
            exact h1.trans (Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx) (neg_le_neg hv_icc.1))
          have hμ_le : negLogDerivZeta v ≤ μa := by
            rcases eq_or_lt_of_le hv_icc.1 with rfl | hlt
            · exact le_rfl
            · exact (strictAntiOn_negLogDerivZeta ha hv1 hlt).le
          have hsc_le : |zetaScore v x| ≤ Real.log (x : ℝ) + μa := by
            rw [zetaScore_def, abs_le]
            have hlog_nn := Real.log_natCast_nonneg x
            have hμ_pos := negLogDerivZeta_pos hv1
            exact ⟨by linarith, by linarith⟩
          have hsc_sq : zetaScore v x ^ 2 ≤ (Real.log (x : ℝ) + μa) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hsc_le 2
          have hI_le : |zetaFisherInfo v| ≤ MI :=
            (Real.norm_eq_abs _ ▸ hMI_raw v hv_icc).trans (le_max_left _ _)
          rw [Real.norm_eq_abs, show zipfWeightReal v x * zetaScore v x ^ 2 -
            zipfWeightReal v x * zetaFisherInfo v =
            zipfWeightReal v x * (zetaScore v x ^ 2 - zetaFisherInfo v) by ring,
            abs_mul, abs_of_nonneg hzw_nn]
          have hinner : |zetaScore v x ^ 2 - zetaFisherInfo v| ≤
              (Real.log (x : ℝ) + μa) ^ 2 + MI := by
            refine (abs_sub _ _).trans ?_
            rw [abs_of_nonneg (sq_nonneg _)]
            exact add_le_add hsc_sq hI_le
          calc zipfWeightReal v x * |zetaScore v x ^ 2 - zetaFisherInfo v|
              ≤ (x : ℝ) ^ (-a) * ((Real.log (x : ℝ) + μa) ^ 2 + MI) :=
                mul_le_mul hzw_le hinner (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg x) _)
            _ = B x := by simp [B, hx, mul_comm]
        have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
          (convex_segment s₀ u) (left_mem_segment ℝ s₀ u) (right_mem_segment ℝ s₀ u)
        simpa only [Real.norm_eq_abs] using hle
      let φ : ℝ → ℝ := fun u ↦ gw u - gw s₀ - gw' s₀ * (u - s₀)
      have hφ_deriv : ∀ u ∈ segment ℝ s₀ r,
          HasDerivWithinAt φ (gw' u - gw' s₀) (segment ℝ s₀ r) u := fun u hu ↦ by
        have hu_icc : u ∈ Set.Icc a b := (convex_Icc a b).segment_subset hs₀_icc hr_icc hu
        have hu1 : 1 < u := lt_of_lt_of_le ha hu_icc.1
        have h1 := hasDerivAt_zipfWeightReal hu1 hx
        have h2 : HasDerivAt (fun w ↦ gw' s₀ * (w - s₀)) (gw' s₀) u := by
          simpa using ((hasDerivAt_id u).sub_const s₀).const_mul (gw' s₀)
        exact ((h1.sub_const _).sub h2).hasDerivWithinAt
      have hφ_bound : ∀ u ∈ segment ℝ s₀ r, ‖gw' u - gw' s₀‖ ≤ B x * |r - s₀| := fun u hu ↦ by
        rw [Real.norm_eq_abs]
        exact (hgw'_diff u hu).trans
          (mul_le_mul_of_nonneg_left (abs_sub_le_abs_sub_of_mem_segment_ae hu) (hB_nn x))
      have hres := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_bound
        (convex_segment s₀ r) (left_mem_segment ℝ s₀ r) (right_mem_segment ℝ s₀ r)
      have hφ0 : φ s₀ = 0 := by simp [φ]
      rw [hφ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hres
      calc |φ r|
          ≤ (B x * |r - s₀|) * |r - s₀| := hres
        _ = B x * (r - s₀) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  let C_pt : ℝ := (Real.log 2 * 2 ^ max s₀ 0) * ∑' x : ℕ, B x
  have hC_pt_nn : 0 ≤ C_pt :=
    mul_nonneg (mul_nonneg (Real.log_pos one_lt_two).le (Real.rpow_nonneg zero_le_two _))
      (tsum_nonneg hB_nn)
  let ν := unitIntervalWeightMeasure w
  let K₂ : ℝ := √(ν.real Set.univ) * C_pt
  have hK₂_nn : 0 ≤ K₂ := mul_nonneg (Real.sqrt_nonneg _) hC_pt_nn
  let K₁ : ℝ := ‖scoreCrossExpectedSteinDerivLp w hw_int hs₀‖ + K₂ * (b - a)
  have hb_sub_a : 0 ≤ b - a := by linarith [hs₀_icc.1, hs₀_icc.2]
  have hK₁_nn : 0 ≤ K₁ := add_nonneg (norm_nonneg _) (mul_nonneg hK₂_nn hb_sub_a)
  refine ⟨K₁, hK₁_nn, K₂, hK₂_nn, fun r hr_icc hr ↦ ?_⟩
  have hquad_lp :
      ‖crossExpectedSteinDerivLp w hw_int hr s₀ - expectedSteinDerivLp w hw_int s₀ -
          (r - s₀) • scoreCrossExpectedSteinDerivLp w hw_int hs₀‖ ≤ K₂ * (r - s₀) ^ 2 := by
    let f : ℝ → ℝ := fun t ↦
      crossExpectedSteinDeriv r s₀ t - expectedSteinDeriv s₀ t -
        (r - s₀) * scoreCrossExpectedSteinDeriv s₀ t
    have hf_mem : MemLp f 2 ν :=
      ((memLp_crossExpectedSteinDeriv w hw_int hr s₀).sub
        (memLp_expectedSteinDeriv w hw_int s₀)).sub
        ((memLp_scoreCrossExpectedSteinDeriv w hw_int hs₀).const_mul (r - s₀))
    have hlp_eq : crossExpectedSteinDerivLp w hw_int hr s₀ - expectedSteinDerivLp w hw_int s₀ -
          (r - s₀) • scoreCrossExpectedSteinDerivLp w hw_int hs₀ = hf_mem.toLp f := by
      refine Lp.ext ?_
      filter_upwards [
        Lp.coeFn_sub (crossExpectedSteinDerivLp w hw_int hr s₀ - expectedSteinDerivLp w hw_int s₀)
          ((r - s₀) • scoreCrossExpectedSteinDerivLp w hw_int hs₀),
        Lp.coeFn_sub (crossExpectedSteinDerivLp w hw_int hr s₀)
          (expectedSteinDerivLp w hw_int s₀),
        Lp.coeFn_smul (r - s₀) (scoreCrossExpectedSteinDerivLp w hw_int hs₀),
        (memLp_crossExpectedSteinDeriv w hw_int hr s₀).coeFn_toLp,
        coeFn_expectedSteinDerivLp w hw_int s₀,
        (memLp_scoreCrossExpectedSteinDeriv w hw_int hs₀).coeFn_toLp,
        hf_mem.coeFn_toLp] with t ht1 ht2 ht3 ht4 ht5 ht6 ht7
      rw [ht1, Pi.sub_apply, ht2, Pi.sub_apply, ht3, Pi.smul_apply, smul_eq_mul,
        crossExpectedSteinDerivLp_def, scoreCrossExpectedSteinDerivLp, ht4, ht5, ht6, ht7]
    rw [hlp_eq]
    refine (norm_toLp_le_of_bound hw_int hf_mem (mul_nonneg hC_pt_nn (sq_nonneg (r - s₀)))
      fun t ht ↦ ?_).trans_eq (by dsimp [K₂, ν]; ring)
    dsimp only [f]
    have h1 : crossExpectedSteinDeriv r s₀ t =
        ∑' x : ℕ, zipfWeightReal r x * steinKernelDeriv s₀ x t := by
      rw [crossExpectedSteinDeriv_def, zipfMeasure_eq_sum_dirac hr,
        integral_sum_dirac (zipfWeight_ne_top r)]
      simp_rw [smul_eq_mul, zipfWeight_toReal hr]
    have h2 : expectedSteinDeriv s₀ t =
        ∑' x : ℕ, zipfWeightReal s₀ x * steinKernelDeriv s₀ x t := by
      rw [expectedSteinDeriv_def, zipfMeasure_eq_sum_dirac hs₀,
        integral_sum_dirac (zipfWeight_ne_top s₀)]
      simp_rw [smul_eq_mul, zipfWeight_toReal hs₀]
    have h3 : scoreCrossExpectedSteinDeriv s₀ t =
        ∑' x : ℕ, (zipfWeightReal s₀ x * zetaScore s₀ x) * steinKernelDeriv s₀ x t := by
      rw [scoreCrossExpectedSteinDeriv, zipfMeasure_eq_sum_dirac hs₀,
        integral_sum_dirac (zipfWeight_ne_top s₀)]
      simp_rw [smul_eq_mul, zipfWeight_toReal hs₀]
      exact tsum_congr fun x ↦ by ring
    have hs_r : Summable (fun x : ℕ ↦ zipfWeightReal r x * steinKernelDeriv s₀ x t) := by
      have _ := isProbabilityMeasure_zipfMeasure hr
      have hint : Integrable (fun x : ℕ ↦ steinKernelDeriv s₀ x t) (zipfMeasure r) :=
        Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
          (Real.log 2 * 2 ^ max s₀ 0) (Eventually.of_forall fun x ↦ by
            simpa only [Real.norm_eq_abs] using abs_steinKernelDeriv_le s₀ x ht)
      rw [zipfMeasure_eq_sum_dirac hr, integrable_sum_dirac_iff (zipfWeight_ne_top r)] at hint
      exact Summable.of_norm (hint.congr fun x ↦ by
        rw [zipfWeight_toReal hr, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (zipfWeightReal_nonneg hr x)])
    have hs_0 : Summable (fun x : ℕ ↦ zipfWeightReal s₀ x * steinKernelDeriv s₀ x t) := by
      have _ := isProbabilityMeasure_zipfMeasure hs₀
      have hint : Integrable (fun x : ℕ ↦ steinKernelDeriv s₀ x t) (zipfMeasure s₀) :=
        Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
          (Real.log 2 * 2 ^ max s₀ 0) (Eventually.of_forall fun x ↦ by
            simpa only [Real.norm_eq_abs] using abs_steinKernelDeriv_le s₀ x ht)
      rw [zipfMeasure_eq_sum_dirac hs₀, integrable_sum_dirac_iff (zipfWeight_ne_top s₀)] at hint
      exact Summable.of_norm (hint.congr fun x ↦ by
        rw [zipfWeight_toReal hs₀, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (zipfWeightReal_nonneg hs₀ x)])
    have hs_sc : Summable (fun x : ℕ ↦
        (zipfWeightReal s₀ x * zetaScore s₀ x) * steinKernelDeriv s₀ x t) := by
      have hint : Integrable (fun x : ℕ ↦ steinKernelDeriv s₀ x t * zetaScore s₀ x)
          (zipfMeasure s₀) :=
        ((integrable_zetaScore_zipfMeasure hs₀).norm.const_mul
          (Real.log 2 * 2 ^ max s₀ 0)).mono' Measurable.of_discrete.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (abs_steinKernelDeriv_le s₀ x ht) (abs_nonneg _))
      rw [zipfMeasure_eq_sum_dirac hs₀, integrable_sum_dirac_iff (zipfWeight_ne_top s₀)] at hint
      exact Summable.of_norm (hint.congr fun x ↦ by
        rw [zipfWeight_toReal hs₀, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_mul, abs_of_nonneg (zipfWeightReal_nonneg hs₀ x)]
        ring)
    rw [h1, h2, h3, ← tsum_mul_left, ← hs_r.tsum_sub hs_0,
      ← (hs_r.sub hs_0).tsum_sub (hs_sc.mul_left (r - s₀))]
    have hsum_dom : Summable (fun x : ℕ ↦
        (Real.log 2 * 2 ^ max s₀ 0) * (B x * (r - s₀) ^ 2)) :=
      (hB_sum.mul_right ((r - s₀) ^ 2)).mul_left (Real.log 2 * 2 ^ max s₀ 0)
    let term : ℕ → ℝ := fun x ↦
      (zipfWeightReal r x * steinKernelDeriv s₀ x t -
        zipfWeightReal s₀ x * steinKernelDeriv s₀ x t) -
        (r - s₀) * ((zipfWeightReal s₀ x * zetaScore s₀ x) * steinKernelDeriv s₀ x t)
    have hterm_le (x : ℕ) : |term x| ≤
        (Real.log 2 * 2 ^ max s₀ 0) * (B x * (r - s₀) ^ 2) := by
      dsimp only [term]
      rw [show (zipfWeightReal r x * steinKernelDeriv s₀ x t -
            zipfWeightReal s₀ x * steinKernelDeriv s₀ x t) -
          (r - s₀) * ((zipfWeightReal s₀ x * zetaScore s₀ x) * steinKernelDeriv s₀ x t) =
        steinKernelDeriv s₀ x t * (zipfWeightReal r x - zipfWeightReal s₀ x -
          (zipfWeightReal s₀ x * zetaScore s₀ x) * (r - s₀)) by ring, abs_mul]
      exact mul_le_mul (abs_steinKernelDeriv_le s₀ x ht) (hweight_quad r hr_icc x)
        (abs_nonneg _) (mul_nonneg (Real.log_pos one_lt_two).le (Real.rpow_nonneg zero_le_two _))
    have hsum_term : Summable term :=
      Summable.of_norm_bounded hsum_dom fun x ↦ by
        rw [Real.norm_eq_abs]; exact hterm_le x
    calc |∑' x : ℕ, term x|
        = ‖∑' x : ℕ, term x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' x : ℕ, ‖term x‖ := norm_tsum_le_tsum_norm hsum_term.norm
      _ ≤ ∑' x : ℕ, (Real.log 2 * 2 ^ max s₀ 0) * (B x * (r - s₀) ^ 2) :=
          hsum_term.norm.tsum_le_tsum (fun x ↦ by rw [Real.norm_eq_abs]; exact hterm_le x) hsum_dom
      _ = C_pt * (r - s₀) ^ 2 := by
          simp_rw [← mul_assoc]
          rw [tsum_mul_right, tsum_mul_left]
  refine ⟨?_, hquad_lp⟩
  have hsub_ba : |r - s₀| ≤ b - a := by
    rw [abs_le]
    exact ⟨by linarith [hr_icc.1, hs₀_icc.2], by linarith [hr_icc.2, hs₀_icc.1]⟩
  calc ‖crossExpectedSteinDerivLp w hw_int hr s₀ - expectedSteinDerivLp w hw_int s₀‖
      = ‖(crossExpectedSteinDerivLp w hw_int hr s₀ - expectedSteinDerivLp w hw_int s₀ -
          (r - s₀) • scoreCrossExpectedSteinDerivLp w hw_int hs₀) +
          (r - s₀) • scoreCrossExpectedSteinDerivLp w hw_int hs₀‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖crossExpectedSteinDerivLp w hw_int hr s₀ - expectedSteinDerivLp w hw_int s₀ -
          (r - s₀) • scoreCrossExpectedSteinDerivLp w hw_int hs₀‖ +
          ‖(r - s₀) • scoreCrossExpectedSteinDerivLp w hw_int hs₀‖ := norm_add_le _ _
    _ ≤ K₂ * (r - s₀) ^ 2 + |r - s₀| * ‖scoreCrossExpectedSteinDerivLp w hw_int hs₀‖ := by
        rw [norm_smul, Real.norm_eq_abs]; exact add_le_add hquad_lp le_rfl
    _ = (‖scoreCrossExpectedSteinDerivLp w hw_int hs₀‖ + K₂ * |r - s₀|) * |r - s₀| := by
        rw [← sq_abs]; ring
    _ ≤ K₁ * |r - s₀| :=
        mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub_ba hK₂_nn)) (abs_nonneg _)

private lemma coeff_eq_zero_of_tsum_pow_eq_zero {c : ℕ → ℝ} {M : ℝ}
    (hc_bound : ∀ k : ℕ, |c k| ≤ M)
    (hsum_zero : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∑' k : ℕ, c k * t ^ k = 0) :
    ∀ n : ℕ, c n = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_contra hne
    let M' : ℝ := max M 1
    have hM' : 1 ≤ M' := le_max_right M 1
    let t : ℝ := min (1 / 2) (|c n| / (4 * M'))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos (abs_pos.mpr hne) (by linarith))
    have htle : t ≤ 1 / 2 := min_le_left _ _
    have htail_sum : Summable fun m : ℕ ↦ c (n + 1 + m) * t ^ m := by
      refine Summable.of_norm_bounded (summable_geometric_two.mul_left M') fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht0.le]
      simpa [one_div] using mul_le_mul ((hc_bound _).trans (le_max_left M 1))
        (pow_le_pow_left₀ ht0.le htle m) (pow_nonneg ht0.le m) (by positivity)
    have hsum_n : Summable fun k : ℕ ↦ c (n + k) * t ^ k := by
      rw [← summable_nat_add_iff 1]
      exact (htail_sum.mul_right t).congr fun m ↦ by
        rw [show n + (m + 1) = n + 1 + m by omega, pow_succ]; ring
    have hsum_all : Summable fun k : ℕ ↦ c k * t ^ k := by
      rw [← summable_nat_add_iff n]
      exact (hsum_n.mul_left (t ^ n)).congr fun m ↦ by rw [add_comm n m, pow_add]; ring
    have hfull : ∑' k : ℕ, c k * t ^ k = t ^ n * ∑' m : ℕ, c (n + m) * t ^ m := by
      rw [← hsum_all.sum_add_tsum_nat_add n]
      have hpre : ∑ k ∈ Finset.range n, c k * t ^ k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), zero_mul]
      rw [hpre, zero_add, ← tsum_mul_left]
      exact tsum_congr fun m ↦ by rw [add_comm m n, pow_add]; ring
    have htail_zero : ∑' m : ℕ, c (n + m) * t ^ m = 0 := by
      have h0 := hsum_zero t ⟨ht0, htle.trans_lt (by norm_num)⟩
      rw [hfull] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n ht0.ne')
    rw [hsum_n.tsum_eq_zero_add, add_zero, pow_zero, mul_one] at htail_zero
    have hcn_eq : c n = -t * ∑' m : ℕ, c (n + 1 + m) * t ^ m := by
      have hshift : (∑' m : ℕ, c (n + (m + 1)) * t ^ (m + 1)) =
          t * ∑' m : ℕ, c (n + 1 + m) * t ^ m := by
        rw [← tsum_mul_left]
        exact tsum_congr fun m ↦ by rw [show n + (m + 1) = n + 1 + m by omega, pow_succ]; ring
      linarith
    have htail_le : |∑' m : ℕ, c (n + 1 + m) * t ^ m| ≤ 2 * M' := by
      calc |∑' m : ℕ, c (n + 1 + m) * t ^ m|
          = ‖∑' m : ℕ, c (n + 1 + m) * t ^ m‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' m : ℕ, ‖c (n + 1 + m) * t ^ m‖ := norm_tsum_le_tsum_norm htail_sum.norm
        _ ≤ ∑' m : ℕ, M' * (1 / 2 : ℝ) ^ m :=
            htail_sum.norm.tsum_le_tsum (fun m ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht0.le]
              simpa [one_div] using mul_le_mul ((hc_bound _).trans (le_max_left M 1))
                (pow_le_pow_left₀ ht0.le htle m) (pow_nonneg ht0.le m) (by positivity))
              (summable_geometric_two.mul_left M')
        _ = 2 * M' := by rw [tsum_mul_left, tsum_geometric_two]; ring
    have ht_le2 : t ≤ |c n| / (4 * M') := min_le_right _ _
    have h4M_pos : 0 < 4 * M' := by linarith
    have habs_cn : |c n| ≤ |c n| / 2 := by
      calc |c n| = |(-t) * ∑' m : ℕ, c (n + 1 + m) * t ^ m| := by nth_rw 1 [hcn_eq]
        _ = t * |∑' m : ℕ, c (n + 1 + m) * t ^ m| := by
            rw [abs_mul, abs_neg, abs_of_pos ht0]
        _ ≤ (|c n| / (4 * M')) * (2 * M') :=
            mul_le_mul ht_le2 htail_le (abs_nonneg _) (div_nonneg (abs_nonneg _) h4M_pos.le)
        _ = |c n| / 2 := by field_simp [h4M_pos.ne']; ring
    linarith [abs_pos.mpr hne]

private def partTwoDriftLp (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    {s₀ : ℝ} (hs₀ : 1 < s₀) : Lp ℝ 2 (unitIntervalWeightMeasure w) :=
  (-(deriv zetaFisherInfo s₀ / (2 * zetaFisherInfo s₀))) • expectedSteinDerivLp w hw_int s₀ +
    scoreCrossExpectedSteinDerivLp w hw_int hs₀

private lemma norm_partTwoDriftLp_pos {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t) {s₀ : ℝ} (hs₀ : 1 < s₀) :
    0 < ‖partTwoDriftLp w hw_int hs₀‖ := by
  rw [norm_pos_iff]
  intro hzero
  let c₁ : ℝ := -(deriv zetaFisherInfo s₀ / (2 * zetaFisherInfo s₀))
  let f : ℝ → ℝ := fun t ↦ c₁ * expectedSteinDeriv s₀ t + scoreCrossExpectedSteinDeriv s₀ t
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    ((continuousOn_expectedSteinDeriv hs₀).const_mul c₁).add
      (continuousOn_scoreCrossExpectedSteinDeriv hs₀)
  have hf_ae_ν : ∀ᵐ t ∂unitIntervalWeightMeasure w, f t = 0 := by
    have hcoe0 : (partTwoDriftLp w hw_int hs₀ : ℝ → ℝ) =ᵐ[unitIntervalWeightMeasure w] 0 := by
      rw [hzero]; exact Lp.coeFn_zero ℝ 2 (unitIntervalWeightMeasure w)
    filter_upwards [hcoe0,
      Lp.coeFn_add (c₁ • expectedSteinDerivLp w hw_int s₀)
        (scoreCrossExpectedSteinDerivLp w hw_int hs₀),
      Lp.coeFn_smul c₁ (expectedSteinDerivLp w hw_int s₀),
      coeFn_expectedSteinDerivLp w hw_int s₀,
      (memLp_scoreCrossExpectedSteinDeriv w hw_int hs₀).coeFn_toLp] with t ht0 ht1 ht2 ht3 ht4
    have hdrift_eq : partTwoDriftLp w hw_int hs₀ =
        c₁ • expectedSteinDerivLp w hw_int s₀ + scoreCrossExpectedSteinDerivLp w hw_int hs₀ := rfl
    rw [hdrift_eq, ht1, Pi.add_apply, ht2, Pi.smul_apply, smul_eq_mul, ht3,
      scoreCrossExpectedSteinDerivLp, ht4, Pi.zero_apply] at ht0
    exact ht0
  have hf_ae_vol : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), f t = 0 :=
    (ae_unitIntervalWeightMeasure_iff hw_int.aestronglyMeasurable.aemeasurable hw_pos).mp hf_ae_ν
  have hf_zero_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = 0 := by
    intro t₀ ht₀
    by_contra hne
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousWithinAt_iff.mp
      (hf_cont t₀ ⟨ht₀.1.le, ht₀.2.le⟩) |f t₀| (abs_pos.mpr hne)
    set I : Set ℝ := Set.Ioo (max 0 (t₀ - δ / 2)) (min 1 (t₀ + δ / 2))
    have hI_lt : max 0 (t₀ - δ / 2) < min 1 (t₀ + δ / 2) := by
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨zero_lt_one, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
    have hI_sub_Icc : I ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦
      ⟨(le_max_left 0 _).trans ht.1.le, ht.2.le.trans (min_le_left 1 _)⟩
    have hI_sub_ball : I ⊆ Metric.ball t₀ δ := fun t ht ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hlo := (le_max_right 0 (t₀ - δ / 2)).trans_lt ht.1
      have hhi := ht.2.trans_le (min_le_right 1 (t₀ + δ / 2))
      exact ⟨by linarith, by linarith⟩
    have hI_null : (volume.restrict (Set.Icc (0 : ℝ) 1)) I = 0 := by
      refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hf_ae_vol)
      simp only [Set.mem_ofPred_eq]
      intro hft0
      have hd := hball (hI_sub_Icc ht) (hI_sub_ball ht)
      rw [Real.dist_eq, hft0, zero_sub, abs_neg] at hd
      exact lt_irrefl _ hd
    have hI_pos : (0 : ℝ≥0∞) < (volume.restrict (Set.Icc (0 : ℝ) 1)) I := by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hI_sub_Icc,
        Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hI_lt)
    exact hI_pos.ne' hI_null
  let coef : ℕ → ℝ := fun m ↦
    if m = 0 then 0
    else (m : ℝ) ^ (-s₀) * Real.log (((m : ℝ) + 1) / (m : ℝ)) *
      (c₁ + zetaScore s₀ (m + 1))
  have hcoef_bdd : ∀ m : ℕ, |coef m| ≤ Real.log 2 * (|c₁| + negLogDerivZeta s₀ + 1) := by
    intro m
    by_cases hm0 : m = 0
    · simp only [coef, hm0, ↓reduceIte, abs_zero]
      exact mul_nonneg (Real.log_pos one_lt_two).le
        (add_nonneg (add_nonneg (abs_nonneg _) (negLogDerivZeta_pos hs₀).le) zero_le_one)
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hrat_gt1 : 1 < ((m : ℝ) + 1) / (m : ℝ) := (one_lt_div hm_pos).mpr (by linarith)
      have hrat_le2 : ((m : ℝ) + 1) / (m : ℝ) ≤ 2 := (div_le_iff₀ hm_pos).mpr (by linarith)
      have hlog_nn : 0 ≤ Real.log (((m : ℝ) + 1) / (m : ℝ)) := (Real.log_pos hrat_gt1).le
      have hlog_le2 : Real.log (((m : ℝ) + 1) / (m : ℝ)) ≤ Real.log 2 :=
        Real.log_le_log (zero_lt_one.trans hrat_gt1) hrat_le2
      have hrpow_le1 : (m : ℝ) ^ (-s₀) ≤ 1 := by
        calc (m : ℝ) ^ (-s₀) ≤ (m : ℝ) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
          _ = 1 := Real.rpow_zero _
      have hrpow_log_le1 : (m : ℝ) ^ (-s₀) * Real.log ((m + 1 : ℕ) : ℝ) ≤ 1 := by
        have hrpow_inv : (m : ℝ) ^ (-s₀) ≤ (m : ℝ)⁻¹ := by
          calc (m : ℝ) ^ (-s₀) ≤ (m : ℝ) ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
            _ = (m : ℝ)⁻¹ := Real.rpow_neg_one _
        have hlog_le_m : Real.log ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)
          push_cast; linarith
        calc (m : ℝ) ^ (-s₀) * Real.log ((m + 1 : ℕ) : ℝ)
            ≤ (m : ℝ)⁻¹ * (m : ℝ) :=
              mul_le_mul hrpow_inv hlog_le_m (Real.log_natCast_nonneg _) (inv_nonneg.mpr hm_pos.le)
          _ = 1 := inv_mul_cancel₀ hm_pos.ne'
      simp only [coef, hm0, ↓reduceIte, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hm_pos.le _), abs_of_nonneg hlog_nn]
      have hsc_abs : (m : ℝ) ^ (-s₀) * |c₁ + zetaScore s₀ (m + 1)| ≤
          |c₁| + negLogDerivZeta s₀ + 1 := by
        have htri : |c₁ + zetaScore s₀ (m + 1)| ≤
            |c₁| + negLogDerivZeta s₀ + Real.log ((m + 1 : ℕ) : ℝ) := by
          rw [zetaScore_def]
          have h1 := abs_add_le c₁ (-Real.log ((m + 1 : ℕ) : ℝ) + negLogDerivZeta s₀)
          have h2 := abs_add_le (-Real.log ((m + 1 : ℕ) : ℝ)) (negLogDerivZeta s₀)
          rw [abs_neg, abs_of_nonneg (Real.log_natCast_nonneg _),
            abs_of_pos (negLogDerivZeta_pos hs₀)] at h2
          linarith
        calc (m : ℝ) ^ (-s₀) * |c₁ + zetaScore s₀ (m + 1)|
            ≤ (m : ℝ) ^ (-s₀) * (|c₁| + negLogDerivZeta s₀ + Real.log ((m + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg hm_pos.le _)
          _ = (m : ℝ) ^ (-s₀) * (|c₁| + negLogDerivZeta s₀) +
                (m : ℝ) ^ (-s₀) * Real.log ((m + 1 : ℕ) : ℝ) := by ring
          _ ≤ 1 * (|c₁| + negLogDerivZeta s₀) + 1 :=
              add_le_add (mul_le_mul_of_nonneg_right hrpow_le1
                (add_nonneg (abs_nonneg _) (negLogDerivZeta_pos hs₀).le)) hrpow_log_le1
          _ = |c₁| + negLogDerivZeta s₀ + 1 := by ring
      calc (m : ℝ) ^ (-s₀) * Real.log (((m : ℝ) + 1) / (m : ℝ)) * |c₁ + zetaScore s₀ (m + 1)|
          = Real.log (((m : ℝ) + 1) / (m : ℝ)) *
              ((m : ℝ) ^ (-s₀) * |c₁ + zetaScore s₀ (m + 1)|) := by ring
        _ ≤ Real.log 2 * (|c₁| + negLogDerivZeta s₀ + 1) :=
            mul_le_mul hlog_le2 hsc_abs
              (mul_nonneg (Real.rpow_nonneg hm_pos.le _) (abs_nonneg _))
              (Real.log_pos one_lt_two).le
  have hsum_zero : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∑' m : ℕ, coef m * t ^ m = 0 := by
    intro t ht
    have hft := hf_zero_Ioo t ht
    dsimp only [f] at hft
    rw [expectedSteinDeriv_eq_tsum hs₀ t, scoreCrossExpectedSteinDeriv_eq_tsum hs₀ t] at hft
    have hfac_ne : (1 - t) / riemannZetaReal s₀ ≠ 0 :=
      div_ne_zero (sub_pos.mpr ht.2).ne' (riemannZetaReal_pos hs₀).ne'
    have hrew_ft : c₁ * (((1 - t) / riemannZetaReal s₀) * (∑' k : ℕ,
          if k < 2 then (0 : ℝ)
          else t ^ (k - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ * (k : ℝ) ^ (-s₀) *
            Real.log ((k : ℝ) / ((k : ℝ) - 1)))) +
        ((1 - t) / riemannZetaReal s₀) * (∑' k : ℕ,
          if k < 2 then (0 : ℝ)
          else t ^ (k - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ * (k : ℝ) ^ (-s₀) *
            Real.log ((k : ℝ) / ((k : ℝ) - 1)) * zetaScore s₀ k) =
        ((1 - t) / riemannZetaReal s₀) * ∑' m : ℕ, coef m * t ^ m := by
      have hsA : Summable fun m : ℕ ↦
          if m + 1 < 2 then (0 : ℝ)
          else t ^ m * (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)) ^ s₀ *
            ((m + 1 : ℕ) : ℝ) ^ (-s₀) *
            Real.log (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)) := by
        refine Summable.of_norm_bounded
          ((summable_geometric_of_lt_one ht.1.le ht.2).mul_left (Real.log 2)) fun m ↦ ?_
        by_cases hm0 : m = 0
        · subst hm0; simp [(Real.log_pos one_lt_two).le]
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
          have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          have hnot : ¬ (m + 1 < 2) := by omega
          simp only [hnot, ↓reduceIte, Real.norm_eq_abs]
          have hsub_m : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
          have hpow_eq : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ s₀ * ((m + 1 : ℕ) : ℝ) ^ (-s₀) =
              (m : ℝ) ^ (-s₀) := by
            rw [Real.div_rpow (by positivity) hm_pos.le, Real.rpow_neg (by positivity),
              Real.rpow_neg hm_pos.le]
            field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (m + 1 : ℕ)) s₀).ne']
          rw [hsub_m, show t ^ m * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ s₀ * ((m + 1 : ℕ) : ℝ) ^ (-s₀) *
              Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) =
            t ^ m * ((((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ s₀ * ((m + 1 : ℕ) : ℝ) ^ (-s₀)) *
              Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) by ring, hpow_eq]
          have hrat1 : 1 < ((m + 1 : ℕ) : ℝ) / (m : ℝ) :=
            (one_lt_div hm_pos).mpr (by push_cast; linarith)
          have hrat2 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 2 :=
            (div_le_iff₀ hm_pos).mpr (by push_cast; linarith)
          rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le m),
            abs_of_nonneg (Real.rpow_nonneg hm_pos.le _),
            abs_of_nonneg (Real.log_pos hrat1).le]
          have hr1 : (m : ℝ) ^ (-s₀) ≤ 1 :=
            (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)).trans_eq (Real.rpow_zero _)
          have hl2 : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ Real.log 2 :=
            Real.log_le_log (zero_lt_one.trans hrat1) hrat2
          calc t ^ m * (m : ℝ) ^ (-s₀) * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ))
              ≤ t ^ m * 1 * Real.log 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hr1 (pow_nonneg ht.1.le m)) hl2
                  (Real.log_pos hrat1).le (mul_nonneg (pow_nonneg ht.1.le m) zero_le_one)
            _ = Real.log 2 * t ^ m := by ring
      have hsA_full : Summable fun k : ℕ ↦
          if k < 2 then (0 : ℝ)
          else t ^ (k - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ * (k : ℝ) ^ (-s₀) *
            Real.log ((k : ℝ) / ((k : ℝ) - 1)) := by
        rw [← summable_nat_add_iff 1]
        exact hsA.congr fun m ↦ by simp
      have hsC : Summable fun m : ℕ ↦ coef m * t ^ m :=
        Summable.of_norm_bounded
          ((summable_geometric_of_lt_one ht.1.le ht.2).mul_left
            (Real.log 2 * (|c₁| + negLogDerivZeta s₀ + 1))) fun m ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht.1.le]
            exact mul_le_mul_of_nonneg_right (hcoef_bdd m) (pow_nonneg ht.1.le m)
      have hsB_shift : Summable fun m : ℕ ↦
          if m + 1 < 2 then (0 : ℝ)
          else t ^ m * (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)) ^ s₀ *
            ((m + 1 : ℕ) : ℝ) ^ (-s₀) *
            Real.log (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)) * zetaScore s₀ (m + 1) := by
        refine (hsC.sub (hsA.mul_left c₁)).congr fun m ↦ ?_
        by_cases hm0 : m = 0
        · subst hm0; simp [coef]
        · have hm_pos : (0 : ℝ) < (m : ℝ) :=
            Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr hm0)
          have hnot : ¬ (m + 1 < 2) := by omega
          simp only [coef, hm0, hnot, ↓reduceIte]
          have hsub_m : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
          have hadd_m : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
          have hpow_eq : (((m : ℝ) + 1) / (m : ℝ)) ^ s₀ * ((m : ℝ) + 1) ^ (-s₀) =
              (m : ℝ) ^ (-s₀) := by
            rw [Real.div_rpow (by positivity) hm_pos.le, Real.rpow_neg (by positivity),
              Real.rpow_neg hm_pos.le]
            field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1) s₀).ne']
          rw [hsub_m, hadd_m]
          calc (m : ℝ) ^ (-s₀) * Real.log (((m : ℝ) + 1) / (m : ℝ)) *
                (c₁ + zetaScore s₀ (m + 1)) * t ^ m -
              c₁ * (t ^ m * (((m : ℝ) + 1) / (m : ℝ)) ^ s₀ * ((m : ℝ) + 1) ^ (-s₀) *
                Real.log (((m : ℝ) + 1) / (m : ℝ)))
              = (m : ℝ) ^ (-s₀) * Real.log (((m : ℝ) + 1) / (m : ℝ)) *
                  (c₁ + zetaScore s₀ (m + 1)) * t ^ m -
                c₁ * (t ^ m * ((((m : ℝ) + 1) / (m : ℝ)) ^ s₀ * ((m : ℝ) + 1) ^ (-s₀)) *
                  Real.log (((m : ℝ) + 1) / (m : ℝ))) := by ring
            _ = t ^ m * ((((m : ℝ) + 1) / (m : ℝ)) ^ s₀ * ((m : ℝ) + 1) ^ (-s₀)) *
                  Real.log (((m : ℝ) + 1) / (m : ℝ)) * zetaScore s₀ (m + 1) := by
                  rw [hpow_eq]; ring
            _ = t ^ m * (((m : ℝ) + 1) / (m : ℝ)) ^ s₀ * ((m : ℝ) + 1) ^ (-s₀) *
                  Real.log (((m : ℝ) + 1) / (m : ℝ)) * zetaScore s₀ (m + 1) := by ring
      have hsB_full : Summable fun k : ℕ ↦
          if k < 2 then (0 : ℝ)
          else t ^ (k - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ * (k : ℝ) ^ (-s₀) *
            Real.log ((k : ℝ) / ((k : ℝ) - 1)) * zetaScore s₀ k := by
        rw [← summable_nat_add_iff 1]
        exact hsB_shift.congr fun m ↦ by simp
      rw [hsA_full.tsum_eq_zero_add, hsB_full.tsum_eq_zero_add]
      simp only [Nat.ofNat_pos, ↓reduceIte, zero_add, Nat.add_sub_cancel]
      have hcomb : c₁ * (((1 - t) / riemannZetaReal s₀) * (∑' m : ℕ,
            if m + 1 < 2 then (0 : ℝ)
            else t ^ m * (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)) ^ s₀ *
              ((m + 1 : ℕ) : ℝ) ^ (-s₀) *
              Real.log (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)))) +
          ((1 - t) / riemannZetaReal s₀) * (∑' m : ℕ,
            if m + 1 < 2 then (0 : ℝ)
            else t ^ m * (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)) ^ s₀ *
              ((m + 1 : ℕ) : ℝ) ^ (-s₀) *
              Real.log (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)) * zetaScore s₀ (m + 1)) =
          ((1 - t) / riemannZetaReal s₀) *
            (c₁ * (∑' m : ℕ, if m + 1 < 2 then (0 : ℝ)
              else t ^ m * (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)) ^ s₀ *
                ((m + 1 : ℕ) : ℝ) ^ (-s₀) *
                Real.log (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1))) +
             (∑' m : ℕ, if m + 1 < 2 then (0 : ℝ)
              else t ^ m * (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)) ^ s₀ *
                ((m + 1 : ℕ) : ℝ) ^ (-s₀) *
                Real.log (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)) *
                zetaScore s₀ (m + 1))) := by
        ring
      rw [hcomb, ← tsum_mul_left, ← (hsA.mul_left c₁).tsum_add hsB_shift]
      congr 1
      refine tsum_congr fun m ↦ ?_
      by_cases hm0 : m = 0
      · subst hm0; simp [coef]
      · have hm_pos : (0 : ℝ) < (m : ℝ) :=
          Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr hm0)
        have hnot : ¬ (m + 1 < 2) := by omega
        simp only [coef, hm0, hnot, ↓reduceIte]
        have hsub_m : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
        have hadd_m : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
        have hpow_eq : (((m : ℝ) + 1) / (m : ℝ)) ^ s₀ * ((m : ℝ) + 1) ^ (-s₀) =
            (m : ℝ) ^ (-s₀) := by
          rw [Real.div_rpow (by positivity) hm_pos.le, Real.rpow_neg (by positivity),
            Real.rpow_neg hm_pos.le]
          field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1) s₀).ne']
        rw [hsub_m, hadd_m]
        calc c₁ * (t ^ m * (((m : ℝ) + 1) / (m : ℝ)) ^ s₀ * ((m : ℝ) + 1) ^ (-s₀) *
              Real.log (((m : ℝ) + 1) / (m : ℝ))) +
            t ^ m * (((m : ℝ) + 1) / (m : ℝ)) ^ s₀ * ((m : ℝ) + 1) ^ (-s₀) *
              Real.log (((m : ℝ) + 1) / (m : ℝ)) * zetaScore s₀ (m + 1)
            = ((((m : ℝ) + 1) / (m : ℝ)) ^ s₀ * ((m : ℝ) + 1) ^ (-s₀)) *
                Real.log (((m : ℝ) + 1) / (m : ℝ)) * (c₁ + zetaScore s₀ (m + 1)) * t ^ m := by ring
          _ = (m : ℝ) ^ (-s₀) * Real.log (((m : ℝ) + 1) / (m : ℝ)) *
                (c₁ + zetaScore s₀ (m + 1)) * t ^ m := by rw [hpow_eq]
    rw [hrew_ft] at hft
    exact (mul_eq_zero.mp hft).resolve_left hfac_ne
  have hc_all := coeff_eq_zero_of_tsum_pow_eq_zero hcoef_bdd hsum_zero
  have hc1 := hc_all 1
  have hc2 := hc_all 2
  simp only [coef, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_one,
    Real.one_rpow, one_mul, show (1 : ℝ) + 1 = 2 by norm_num, div_one, Nat.reduceAdd,
    Nat.cast_ofNat] at hc1 hc2
  have h1_zero : c₁ + zetaScore s₀ 2 = 0 :=
    (mul_eq_zero.mp hc1).resolve_left (Real.log_pos one_lt_two).ne'
  have hpref2_ne : (2 : ℝ) ^ (-s₀) * Real.log (((2 : ℝ) + 1) / 2) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos zero_lt_two _).ne'
      (Real.log_pos (by norm_num : (1 : ℝ) < (2 + 1) / 2)).ne'
  have h2_zero : c₁ + zetaScore s₀ 3 = 0 := (mul_eq_zero.mp hc2).resolve_left hpref2_ne
  rw [zetaScore_def] at h1_zero h2_zero
  have hlog23 : Real.log (2 : ℝ) = Real.log (3 : ℝ) := by
    push_cast at h1_zero h2_zero; linarith
  exact (Real.log_lt_log zero_lt_two (by norm_num : (2 : ℝ) < 3)).ne hlog23

private lemma bounded_prob_sqrt_mul_sampleMeanSteinKernelDerivLp_sub
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} (hs_gt : ∀ n, 1 < s n) {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) (s₀ : ℝ) :
    ∀ η > 0, ∃ M > 0, ∀ᶠ n in atTop,
      (P n).real {ω | M ≤ √(n : ℝ) *
        ‖sampleMeanSteinKernelDerivLp w hw_int n s₀ (fun j ↦ X n j.1 ω) -
          crossExpectedSteinDerivLp w hw_int (hs_gt n) s₀‖} ≤ η := by
  let Cg : ℝ := max (2 * (√((unitIntervalWeightMeasure w).real Set.univ) *
    (Real.log 2 * 2 ^ max s₀ 0))) 1
  have hCg_pos : 0 < Cg := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  intro η hη
  let M : ℝ := √(Cg ^ 2 / η) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_ge
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hset : {ω | M ≤ √(n : ℝ) *
        ‖sampleMeanSteinKernelDerivLp w hw_int n s₀ (fun j ↦ X n j.1 ω) -
          crossExpectedSteinDerivLp w hw_int (hs_gt n) s₀‖} =
      {ω | M / √(n : ℝ) ≤
        ‖sampleMeanSteinKernelDerivLp w hw_int n s₀ (fun j ↦ X n j.1 ω) -
          crossExpectedSteinDerivLp w hw_int (hs_gt n) s₀‖} := by
    ext ω; simp only [Set.mem_ofPred_eq]; exact (div_le_iff₀' hsqrt_pos).symm
  rw [hset]
  have hcheb := prob_norm_sampleMean_steinKernelDerivLp_sub_ge_le hw_int (hs_gt n) s₀ hn_ge
    (hindep n) (hX_law n) (div_pos hM_pos hsqrt_pos)
  have hden : (n : ℝ) * (M / √(n : ℝ)) ^ 2 = M ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn_pos.le, mul_div_cancel₀ _ hn_pos.ne']
  rw [hden] at hcheb
  have hnum : (2 * (√((unitIntervalWeightMeasure w).real Set.univ) *
      (Real.log 2 * 2 ^ max s₀ 0))) ^ 2 ≤ Cg ^ 2 :=
    pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2
  have hsq : Cg ^ 2 / η ≤ M ^ 2 := by
    calc Cg ^ 2 / η = √(Cg ^ 2 / η) ^ 2 := (Real.sq_sqrt (div_nonneg (sq_nonneg _) hη.le)).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [M]; linarith) 2
  refine hcheb.trans ((div_le_div_of_nonneg_right hnum (sq_nonneg M)).trans ?_)
  rw [div_le_iff₀ (sq_pos_of_pos hM_pos)]
  calc Cg ^ 2 = η * (Cg ^ 2 / η) := by field_simp [hη.ne']
    _ ≤ η * M ^ 2 := mul_le_mul_of_nonneg_left hsq hη.le

private lemma tendsto_prob_tildeSteinLp_sub_hatSteinLp_sub_drift
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    ∀ κ > 0, ∀ ε > 0, Tendsto (fun n ↦ (P n) {ω |
      ε + κ * (√(n : ℝ) * (s n - s₀) ^ 2) ≤
        ‖(tildeSteinLp w hw_int n s₀ (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω) -
            hatSteinLp w hw_int n s₀ (fun j ↦ X n j.1 ω)) -
          (√(n : ℝ) * (s n - s₀) ^ 2) • partTwoDriftLp w hw_int hs₀‖}) atTop (𝓝 0) := by
  let a := (1 + s₀) / 2
  let b := 2 * s₀
  have ha : 1 < a := by dsimp [a]; linarith
  have hs₀_icc : s₀ ∈ Set.Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  obtain ⟨K₁, hK₁_nn, K₂, hK₂_nn, hK_bounds⟩ := crossExpectedSteinDerivLp_taylor_bounds hw_int hs₀
  have hI_pos : 0 < zetaFisherInfo s₀ := zetaFisherInfo_pos hs₀
  have hI_cont : ContinuousOn zetaFisherInfo (Set.Icc a b) :=
    contDiffOn_zetaFisherInfo.continuousOn.mono fun _ hu ↦ lt_of_lt_of_le ha hu.1
  obtain ⟨MI_raw, hMI_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hI_cont
  let MI : ℝ := max MI_raw 1
  have hMI_pos : 0 < MI := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hμ_lip : ∀ r ∈ Set.Icc a b, |negLogDerivZeta r - negLogDerivZeta s₀| ≤ MI * |r - s₀| := by
    intro r hr_icc
    have hderiv : ∀ v ∈ segment ℝ s₀ r,
        HasDerivWithinAt negLogDerivZeta (-zetaFisherInfo v) (segment ℝ s₀ r) v := fun v hv ↦
      (hasDerivAt_negLogDerivZeta (lt_of_lt_of_le ha
        ((convex_Icc a b).segment_subset hs₀_icc hr_icc hv).1)).hasDerivWithinAt
    have hbound : ∀ v ∈ segment ℝ s₀ r, ‖-zetaFisherInfo v‖ ≤ MI := fun v hv ↦ by
      rw [Real.norm_eq_abs, abs_neg]
      exact (Real.norm_eq_abs _ ▸
        hMI_raw v ((convex_Icc a b).segment_subset hs₀_icc hr_icc hv)).trans (le_max_left _ _)
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (convex_segment s₀ r) (left_mem_segment ℝ s₀ r) (right_mem_segment ℝ s₀ r)
    simpa only [Real.norm_eq_abs, abs_sub_comm] using hle
  have hμ_quad : ∃ M_q ≥ 0, ∀ r ∈ Set.Icc a b,
      |negLogDerivZeta r - negLogDerivZeta s₀ + zetaFisherInfo s₀ * (r - s₀)| ≤
        M_q * (r - s₀) ^ 2 := by
    have hI'_cont : ContinuousOn (fun u ↦ -deriv zetaFisherInfo u) (Set.Icc a b) :=
      ((contDiffOn_zetaFisherInfo.deriv_of_isOpen (m := 0) isOpen_Ioi (by simp)).continuousOn.mono
        fun _ (hu : _ ∈ Set.Icc a b) ↦ lt_of_lt_of_le ha hu.1).neg
    obtain ⟨Kq, hKq⟩ := isCompact_Icc.exists_bound_of_continuousOn hI'_cont
    let M_q : ℝ := max Kq 0
    have hMq : 0 ≤ M_q := le_max_right _ _
    refine ⟨M_q, hMq, fun r hr_icc ↦ ?_⟩
    have hf'_diff (u : ℝ) (hu : u ∈ segment ℝ s₀ r) :
        |-zetaFisherInfo u - (-zetaFisherInfo s₀)| ≤ M_q * |u - s₀| := by
      have hseg : segment ℝ s₀ u ⊆ segment ℝ s₀ r :=
        (convex_segment s₀ r).segment_subset (left_mem_segment ℝ s₀ r) hu
      have hderiv : ∀ v ∈ segment ℝ s₀ u,
          HasDerivWithinAt (fun w ↦ -zetaFisherInfo w) (-deriv zetaFisherInfo v)
            (segment ℝ s₀ u) v := fun v hv ↦ by
        have hv1 : 1 < v := lt_of_lt_of_le ha
          ((convex_Icc a b).segment_subset hs₀_icc hr_icc (hseg hv)).1
        have hI := hasDerivAt_zetaFisherInfo hv1
        rw [← hI.deriv] at hI; exact hI.neg.hasDerivWithinAt
      have hbound : ∀ v ∈ segment ℝ s₀ u, ‖-deriv zetaFisherInfo v‖ ≤ M_q := fun v hv ↦ by
        rw [Real.norm_eq_abs]
        exact (Real.norm_eq_abs _ ▸
          hKq v ((convex_Icc a b).segment_subset hs₀_icc hr_icc (hseg hv))).trans (le_max_left _ _)
      have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
        (convex_segment s₀ u) (left_mem_segment ℝ s₀ u) (right_mem_segment ℝ s₀ u)
      simpa only [Real.norm_eq_abs] using hle
    let φ : ℝ → ℝ := fun u ↦ negLogDerivZeta u - negLogDerivZeta s₀ + zetaFisherInfo s₀ * (u - s₀)
    have hφ_deriv : ∀ u ∈ segment ℝ s₀ r,
        HasDerivWithinAt φ (-zetaFisherInfo u - (-zetaFisherInfo s₀)) (segment ℝ s₀ r) u :=
      fun u hu ↦ by
        have hu1 : 1 < u := lt_of_lt_of_le ha
          ((convex_Icc a b).segment_subset hs₀_icc hr_icc hu).1
        have h1 := hasDerivAt_negLogDerivZeta hu1
        have h2 : HasDerivAt (fun w ↦ zetaFisherInfo s₀ * (w - s₀)) (zetaFisherInfo s₀) u := by
          simpa using ((hasDerivAt_id u).sub_const s₀).const_mul (zetaFisherInfo s₀)
        exact ((h1.sub_const _).add h2).congr_deriv (by ring) |>.hasDerivWithinAt
    have hφ_bound : ∀ u ∈ segment ℝ s₀ r,
        ‖-zetaFisherInfo u - (-zetaFisherInfo s₀)‖ ≤ M_q * |r - s₀| := fun u hu ↦ by
      rw [Real.norm_eq_abs]
      exact (hf'_diff u hu).trans
        (mul_le_mul_of_nonneg_left (abs_sub_le_abs_sub_of_mem_segment_ae hu) hMq)
    have hres := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_bound
      (convex_segment s₀ r) (left_mem_segment ℝ s₀ r) (right_mem_segment ℝ s₀ r)
    have hφ0 : φ s₀ = 0 := by simp [φ]
    rw [hφ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hres
    exact hres.trans_eq (by rw [mul_assoc, ← sq, sq_abs])
  obtain ⟨M_q, hMq_nn, hμ_quad_le⟩ := hμ_quad
  let Cg : ℝ := max (√((unitIntervalWeightMeasure w).real Set.univ) *
    (Real.log 2 * 2 ^ max s₀ 0)) 1
  have hCg_pos : 0 < Cg := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c₁ : ℝ := -(deriv zetaFisherInfo s₀ / (2 * zetaFisherInfo s₀))
  have hbah_cen := (bahadur_zetaMLE_centered hs_gt hs_lim hs₀ hindep hX_law).2
  have hscore_bdd := bounded_prob_normalized_zetaScore_sum hs_gt hs_lim hs₀ hindep hX_law
  have hG_bdd := bounded_prob_sampleMeanSteinKernelDerivLp (P := P) hw_int X (fun _ ↦ s₀)
    (Eventually.of_forall fun _ ↦ le_rfl)
  have hG_lln := tendsto_prob_sampleMeanSteinKernelDerivLp_sub hw_int hs_gt hindep hX_law
    (fun _ ↦ s₀) (Eventually.of_forall fun _ ↦ le_rfl)
  have hG_sqrt_bdd := bounded_prob_sqrt_mul_sampleMeanSteinKernelDerivLp_sub hw_int hs_gt
    hindep hX_law s₀
  have hU_bdd : ∀ η > 0, ∃ M > 0, ∀ᶠ n in atTop,
      (P n).real {ω | M ≤ |(zetaFisherInfo s₀)⁻¹ *
        ((√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω))|} ≤ η :=
    bounded_prob_const_mul (inv_pos.mpr hI_pos)
      (Eventually.of_forall fun _ ↦ by rw [abs_of_pos (inv_pos.mpr hI_pos)]) hscore_bdd
  have hp1 := tendsto_prob_mul_of_tendsto_zero_of_bounded
    (fun n ω ↦ |√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) -
      (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)|)
    (fun n ω ↦ ‖sampleMeanSteinKernelDerivLp w hw_int n s₀ (fun j ↦ X n j.1 ω)‖)
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ norm_nonneg _) hbah_cen hG_bdd
  have hp2 := tendsto_prob_mul_of_tendsto_zero_of_bounded
    (fun n _ ↦ |c₁| * (s n - s₀) ^ 2)
    (fun n ω ↦ √(n : ℝ) * ‖sampleMeanSteinKernelDerivLp w hw_int n s₀ (fun j ↦ X n j.1 ω) -
      crossExpectedSteinDerivLp w hw_int (hs_gt n) s₀‖)
    (fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (tendsto_prob_of_eventually_lt _ fun δ hδ ↦ by
      have h0 : Tendsto (fun n ↦ |c₁| * (s n - s₀) ^ 2) atTop (𝓝 0) := by
        simpa using ((hs_lim.sub_const s₀).pow 2).const_mul |c₁|
      filter_upwards [h0.eventually (gt_mem_nhds hδ)] with n hn _; exact hn)
    hG_sqrt_bdd
  have hp3 := tendsto_prob_mul_of_tendsto_zero_of_bounded
    (fun n ω ↦ ‖sampleMeanSteinKernelDerivLp w hw_int n s₀ (fun j ↦ X n j.1 ω) -
      crossExpectedSteinDerivLp w hw_int (hs_gt n) s₀‖)
    (fun n ω ↦ |(zetaFisherInfo s₀)⁻¹ *
      ((√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω))|)
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ abs_nonneg _) hG_lln hU_bdd
  have hp4 := tendsto_prob_mul_of_tendsto_zero_of_bounded
    (fun n _ ↦ K₁ * |s n - s₀|)
    (fun n ω ↦ |(zetaFisherInfo s₀)⁻¹ *
      ((√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω))|)
    (fun _ _ ↦ mul_nonneg hK₁_nn (abs_nonneg _)) (fun _ _ ↦ abs_nonneg _)
    (tendsto_prob_of_eventually_lt _ fun δ hδ ↦ by
      have h0 : Tendsto (fun n ↦ K₁ * |s n - s₀|) atTop (𝓝 0) := by
        simpa using (hs_lim.sub_const s₀).abs.const_mul K₁
      filter_upwards [h0.eventually (gt_mem_nhds hδ)] with n hn _; exact hn)
    hU_bdd
  have hp5 := tendsto_prob_mul_of_tendsto_zero_of_bounded
    (fun n _ ↦ (zetaFisherInfo s₀)⁻¹ * |negLogDerivZeta (s n) - negLogDerivZeta s₀|)
    (fun n ω ↦ √(n : ℝ) * ‖sampleMeanSteinKernelDerivLp w hw_int n s₀ (fun j ↦ X n j.1 ω) -
      crossExpectedSteinDerivLp w hw_int (hs_gt n) s₀‖)
    (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hI_pos.le) (abs_nonneg _))
    (fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (tendsto_prob_of_eventually_lt _ fun δ hδ ↦ by
      have h0 : Tendsto (fun n ↦ (zetaFisherInfo s₀)⁻¹ *
          |negLogDerivZeta (s n) - negLogDerivZeta s₀|) atTop (𝓝 0) := by
        have hy := (contDiffOn_negLogDerivZeta.continuousOn.continuousAt
          (Ioi_mem_nhds hs₀)).tendsto.comp hs_lim
        simpa using (hy.sub_const (negLogDerivZeta s₀)).abs.const_mul (zetaFisherInfo s₀)⁻¹
      filter_upwards [h0.eventually (gt_mem_nhds hδ)] with n hn _; exact hn)
    hG_sqrt_bdd
  have hp_all := tendsto_prob_add_of_tendsto_zero _ _ _
    (tendsto_prob_add_of_tendsto_zero _ _ _
      (tendsto_prob_add_of_tendsto_zero _ _ _ hp1 hp2
        (Eventually.of_forall fun _ _ ↦ le_rfl))
      (tendsto_prob_add_of_tendsto_zero _ _ _ hp3 hp4
        (Eventually.of_forall fun _ _ ↦ le_rfl))
      (Eventually.of_forall fun _ _ ↦ le_rfl))
    hp5 (Eventually.of_forall fun _ _ ↦ le_rfl)
  intro κ hκ ε hε
  let η_peano : ℝ := (κ / 4) * zetaFisherInfo s₀ / Cg
  have hη_peano : 0 < η_peano := div_pos (mul_pos (by positivity) hI_pos) hCg_pos
  have hpeano_ev := hs_lim.eventually (eventually_abs_negLogDerivZeta_sub_taylor_le hs₀ hη_peano)
  have hdet_zero : Tendsto (fun n ↦
      (|c₁| * K₁ + (zetaFisherInfo s₀)⁻¹ * M_q * ‖scoreCrossExpectedSteinDerivLp w hw_int hs₀‖ +
        (zetaFisherInfo s₀)⁻¹ * MI * K₂) * |s n - s₀|) atTop (𝓝 0) := by
    simpa using (hs_lim.sub_const s₀).abs.const_mul _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hp_all ε hε)
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hs_lim.eventually (Metric.ball_mem_nhds s₀ (by positivity : 0 < (s₀ - 1) / 2)),
    hpeano_ev, hdet_zero.eventually (gt_mem_nhds (by positivity : 0 < 3 * κ / 4)),
    eventually_ge_atTop 1] with n hsn_ball hn_peano hn_det hn_ge
  have hsn_icc : s n ∈ Set.Icc a b := by
    rw [Real.dist_eq, abs_lt] at hsn_ball
    exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  obtain ⟨hg_lip, hg_quad⟩ := hK_bounds (s n) hsn_icc (hs_gt n)
  refine measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  let s_hat := zetaMLE n (fun j ↦ X n j.1 ω)
  let Y : Fin n → ℕ := fun j ↦ X n j.1 ω
  let α_n : ℝ := √(n : ℝ) * (s n - s₀) ^ 2
  have hα_nn : 0 ≤ α_n := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  let a₀ := expectedSteinDerivLp w hw_int s₀
  let b₀ := scoreCrossExpectedSteinDerivLp w hw_int hs₀
  let G := sampleMeanSteinKernelDerivLp w hw_int n s₀ Y
  let gbar := crossExpectedSteinDerivLp w hw_int (hs_gt n) s₀
  let R_cen : ℝ := √(n : ℝ) * (s_hat - s n) -
    (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (Y j)
  let D_bah : ℝ := √(n : ℝ) * (s n - s₀ + (zetaFisherInfo s₀)⁻¹ *
    (negLogDerivZeta (s n) - negLogDerivZeta s₀))
  let U_cen : ℝ := (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (Y j)
  let D_score : ℝ := -(zetaFisherInfo s₀)⁻¹ * √(n : ℝ) *
    (negLogDerivZeta (s n) - negLogDerivZeta s₀)
  have hG_le : ‖G‖ ≤ Cg :=
    (norm_sampleMeanSteinKernelDerivLp_le w hw_int hn_ge s₀ Y).trans (le_max_left _ _)
  have hsq_n : (√(n : ℝ))⁻¹ * (n : ℝ) = √(n : ℝ) := by
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_ge)
    nth_rw 2 [← Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  have hscore_sum : ∑ j : Fin n, zetaScore s₀ (Y j) =
      (∑ j : Fin n, zetaScore (s n) (Y j)) -
        (n : ℝ) * (negLogDerivZeta (s n) - negLogDerivZeta s₀) := by
    simp only [zetaScore_def, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]; ring
  have hR_eq : √(n : ℝ) * (s_hat - s₀) -
      (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore s₀ (Y j) = R_cen + D_bah := by
    dsimp only [R_cen, D_bah]; rw [hscore_sum]
    calc √(n : ℝ) * (s_hat - s₀) -
          (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ *
            (∑ j : Fin n, zetaScore (s n) (Y j) -
              (n : ℝ) * (negLogDerivZeta (s n) - negLogDerivZeta s₀))
        = (√(n : ℝ) * (s_hat - s n) -
            (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (Y j)) +
          (√(n : ℝ) * (s n - s₀) + (zetaFisherInfo s₀)⁻¹ * ((√(n : ℝ))⁻¹ * (n : ℝ)) *
            (negLogDerivZeta (s n) - negLogDerivZeta s₀)) := by ring
      _ = _ := by rw [hsq_n]; ring
  have hU_eq : (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore s₀ (Y j) =
      U_cen + D_score := by
    dsimp only [U_cen, D_score]; rw [hscore_sum]
    calc (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ *
          (∑ j : Fin n, zetaScore (s n) (Y j) -
            (n : ℝ) * (negLogDerivZeta (s n) - negLogDerivZeta s₀))
        = (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (Y j) -
            (zetaFisherInfo s₀)⁻¹ * ((√(n : ℝ))⁻¹ * (n : ℝ)) *
              (negLogDerivZeta (s n) - negLogDerivZeta s₀) := by ring
      _ = _ := by rw [hsq_n]; ring
  have hbase_vec : tildeSteinLp w hw_int n s₀ s_hat Y - hatSteinLp w hw_int n s₀ Y =
      (R_cen + D_bah) • G + (U_cen + D_score) • (G - a₀) := by
    have hterm1 : (√(n : ℝ))⁻¹ • ∑ j : Fin n, (s_hat - s₀) • steinKernelDerivLp w hw_int s₀ (Y j) =
        (√(n : ℝ) * (s_hat - s₀)) • G := by
      dsimp only [G]; rw [sampleMeanSteinKernelDerivLp_def, ← Finset.smul_sum, ← mul_smul,
        ← mul_smul]
      congr 1; have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_ge).ne'
      calc (√(n : ℝ))⁻¹ * (s_hat - s₀)
          = ((√(n : ℝ))⁻¹ * (n : ℝ)) * (s_hat - s₀) * (n : ℝ)⁻¹ := by field_simp [hn_ne]
        _ = √(n : ℝ) * (s_hat - s₀) * (n : ℝ)⁻¹ := by rw [hsq_n]
    have hterm2 : (√(n : ℝ))⁻¹ • ∑ j : Fin n,
          ((zetaFisherInfo s₀)⁻¹ * zetaScore s₀ (Y j)) • a₀ =
        ((zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore s₀ (Y j)) • a₀ := by
      rw [← Finset.sum_smul, ← mul_smul]; congr 1; simp_rw [← Finset.mul_sum]; ring
    calc tildeSteinLp w hw_int n s₀ s_hat Y - hatSteinLp w hw_int n s₀ Y
        = (√(n : ℝ))⁻¹ • ∑ j : Fin n, (s_hat - s₀) • steinKernelDerivLp w hw_int s₀ (Y j) -
            (√(n : ℝ))⁻¹ • ∑ j : Fin n, ((zetaFisherInfo s₀)⁻¹ * zetaScore s₀ (Y j)) • a₀ := by
          rw [tildeSteinLp_def, hatSteinLp_def, ← smul_sub, ← Finset.sum_sub_distrib]
          simp only [add_sub_add_left_eq_sub, Finset.sum_sub_distrib, smul_sub]
          rfl
      _ = (√(n : ℝ) * (s_hat - s₀) -
            (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore s₀ (Y j)) • G +
          ((zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore s₀ (Y j)) • (G - a₀) := by
          rw [hterm1, hterm2, sub_smul, smul_sub]; abel
      _ = _ := by rw [hR_eq, hU_eq]
  have h7_eq : (tildeSteinLp w hw_int n s₀ s_hat Y - hatSteinLp w hw_int n s₀ Y) -
      α_n • partTwoDriftLp w hw_int hs₀ =
      (R_cen • G + (D_bah - α_n * c₁) • G + (α_n * c₁) • (G - a₀)) +
        (U_cen • (G - a₀) + D_score • (G - gbar) +
          (D_score - √(n : ℝ) * (s n - s₀)) • ((s n - s₀) • b₀) +
          D_score • (gbar - a₀ - (s n - s₀) • b₀)) := by
    rw [hbase_vec]
    dsimp only [partTwoDriftLp, a₀, b₀, α_n]
    have hα_split : (√(n : ℝ) * (s n - s₀) ^ 2) • b₀ =
        (√(n : ℝ) * (s n - s₀)) • ((s n - s₀) • b₀) := by
      rw [← mul_smul]; congr 1; ring
    rw [smul_add, ← mul_smul, hα_split]
    module
  have hnorm_7 : ‖(tildeSteinLp w hw_int n s₀ s_hat Y - hatSteinLp w hw_int n s₀ Y) -
      α_n • partTwoDriftLp w hw_int hs₀‖ ≤
      (|R_cen| * ‖G‖ + (|c₁| * (s n - s₀) ^ 2) * (√(n : ℝ) * ‖G - gbar‖) +
        (‖G - gbar‖ * |U_cen| + (K₁ * |s n - s₀|) * |U_cen|) +
        ((zetaFisherInfo s₀)⁻¹ * |negLogDerivZeta (s n) - negLogDerivZeta s₀|) *
          (√(n : ℝ) * ‖G - gbar‖)) +
      (|D_bah - α_n * c₁| * Cg + |c₁| * K₁ * |s n - s₀| * α_n +
        |D_score - √(n : ℝ) * (s n - s₀)| * (|s n - s₀| * ‖b₀‖) +
        |D_score| * (K₂ * (s n - s₀) ^ 2)) := by
    rw [h7_eq]
    have ht1 : ‖R_cen • G‖ = |R_cen| * ‖G‖ := by rw [norm_smul, Real.norm_eq_abs]
    have ht2 : ‖(D_bah - α_n * c₁) • G‖ ≤ |D_bah - α_n * c₁| * Cg := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hG_le (abs_nonneg _)
    have ht3 : ‖(α_n * c₁) • (G - a₀)‖ ≤
        (|c₁| * (s n - s₀) ^ 2) * (√(n : ℝ) * ‖G - gbar‖) + |c₁| * K₁ * |s n - s₀| * α_n := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hα_nn]
      have hga : ‖G - a₀‖ ≤ ‖G - gbar‖ + K₁ * |s n - s₀| :=
        (norm_sub_le_norm_sub_add_norm_sub G gbar a₀).trans (add_le_add le_rfl hg_lip)
      calc (α_n * |c₁|) * ‖G - a₀‖
          ≤ (α_n * |c₁|) * (‖G - gbar‖ + K₁ * |s n - s₀|) :=
            mul_le_mul_of_nonneg_left hga (mul_nonneg hα_nn (abs_nonneg _))
        _ = (|c₁| * (s n - s₀) ^ 2) * (√(n : ℝ) * ‖G - gbar‖) +
              |c₁| * K₁ * |s n - s₀| * α_n := by dsimp [α_n]; ring
    have ht4 : ‖U_cen • (G - a₀)‖ ≤ ‖G - gbar‖ * |U_cen| + (K₁ * |s n - s₀|) * |U_cen| := by
      rw [norm_smul, Real.norm_eq_abs]
      have hga : ‖G - a₀‖ ≤ ‖G - gbar‖ + K₁ * |s n - s₀| :=
        (norm_sub_le_norm_sub_add_norm_sub G gbar a₀).trans (add_le_add le_rfl hg_lip)
      calc |U_cen| * ‖G - a₀‖
          ≤ |U_cen| * (‖G - gbar‖ + K₁ * |s n - s₀|) :=
            mul_le_mul_of_nonneg_left hga (abs_nonneg _)
        _ = ‖G - gbar‖ * |U_cen| + (K₁ * |s n - s₀|) * |U_cen| := by ring
    have ht5 : ‖D_score • (G - gbar)‖ =
        ((zetaFisherInfo s₀)⁻¹ * |negLogDerivZeta (s n) - negLogDerivZeta s₀|) *
          (√(n : ℝ) * ‖G - gbar‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      dsimp only [D_score]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hI_pos),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      ring
    have ht6 : ‖(D_score - √(n : ℝ) * (s n - s₀)) • ((s n - s₀) • b₀)‖ =
        |D_score - √(n : ℝ) * (s n - s₀)| * (|s n - s₀| * ‖b₀‖) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have ht7 : ‖D_score • (gbar - a₀ - (s n - s₀) • b₀)‖ ≤
        |D_score| * (K₂ * (s n - s₀) ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hg_quad (abs_nonneg _)
    have htriA := (norm_add_le (R_cen • G + (D_bah - α_n * c₁) • G)
      ((α_n * c₁) • (G - a₀))).trans
      (add_le_add (norm_add_le (R_cen • G) ((D_bah - α_n * c₁) • G)) le_rfl)
    have htriB := (norm_add_le
      (U_cen • (G - a₀) + D_score • (G - gbar) +
        (D_score - √(n : ℝ) * (s n - s₀)) • ((s n - s₀) • b₀))
      (D_score • (gbar - a₀ - (s n - s₀) • b₀))).trans
      (add_le_add ((norm_add_le (U_cen • (G - a₀) + D_score • (G - gbar))
        ((D_score - √(n : ℝ) * (s n - s₀)) • ((s n - s₀) • b₀))).trans
        (add_le_add (norm_add_le (U_cen • (G - a₀)) (D_score • (G - gbar))) le_rfl)) le_rfl)
    have htriAll := (norm_add_le _ _).trans (add_le_add htriA htriB)
    linarith [htriAll, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  have hd_bah_le : |D_bah - α_n * c₁| * Cg ≤ (κ / 4) * α_n := by
    have hrew : D_bah - α_n * c₁ = √(n : ℝ) * ((zetaFisherInfo s₀)⁻¹ *
        (negLogDerivZeta (s n) - negLogDerivZeta s₀ + zetaFisherInfo s₀ * (s n - s₀) +
          (1 / 2 : ℝ) * deriv zetaFisherInfo s₀ * (s n - s₀) ^ 2)) := by
      dsimp only [D_bah, α_n, c₁]; field_simp [hI_pos.ne']; ring
    rw [hrew, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (inv_pos.mpr hI_pos)]
    calc √(n : ℝ) * ((zetaFisherInfo s₀)⁻¹ *
          |negLogDerivZeta (s n) - negLogDerivZeta s₀ + zetaFisherInfo s₀ * (s n - s₀) +
            (1 / 2 : ℝ) * deriv zetaFisherInfo s₀ * (s n - s₀) ^ 2|) * Cg
        ≤ √(n : ℝ) * ((zetaFisherInfo s₀)⁻¹ * (η_peano * (s n - s₀) ^ 2)) * Cg :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hn_peano (inv_nonneg.mpr hI_pos.le))
              (Real.sqrt_nonneg _)) hCg_pos.le
      _ = (κ / 4) * α_n := by dsimp [η_peano, α_n]; field_simp [hI_pos.ne', hCg_pos.ne']
  have hd_sc_diff_le : |D_score - √(n : ℝ) * (s n - s₀)| ≤
      (zetaFisherInfo s₀)⁻¹ * M_q * α_n := by
    have hrew : D_score - √(n : ℝ) * (s n - s₀) = -√(n : ℝ) * ((zetaFisherInfo s₀)⁻¹ *
        (negLogDerivZeta (s n) - negLogDerivZeta s₀ + zetaFisherInfo s₀ * (s n - s₀))) := by
      dsimp only [D_score]; field_simp [hI_pos.ne']; ring
    rw [hrew, abs_mul, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (inv_pos.mpr hI_pos)]
    calc √(n : ℝ) * ((zetaFisherInfo s₀)⁻¹ *
          |negLogDerivZeta (s n) - negLogDerivZeta s₀ + zetaFisherInfo s₀ * (s n - s₀)|)
        ≤ √(n : ℝ) * ((zetaFisherInfo s₀)⁻¹ * (M_q * (s n - s₀) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hμ_quad_le (s n) hsn_icc) (inv_nonneg.mpr hI_pos.le))
            (Real.sqrt_nonneg _)
      _ = (zetaFisherInfo s₀)⁻¹ * M_q * α_n := by dsimp [α_n]; ring
  have hd_sc_abs_le : |D_score| ≤ (zetaFisherInfo s₀)⁻¹ * MI * √(n : ℝ) * |s n - s₀| := by
    dsimp only [D_score]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hI_pos),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc (zetaFisherInfo s₀)⁻¹ * √(n : ℝ) * |negLogDerivZeta (s n) - negLogDerivZeta s₀|
        ≤ (zetaFisherInfo s₀)⁻¹ * √(n : ℝ) * (MI * |s n - s₀|) :=
          mul_le_mul_of_nonneg_left (hμ_lip (s n) hsn_icc)
            (mul_nonneg (inv_nonneg.mpr hI_pos.le) (Real.sqrt_nonneg _))
      _ = (zetaFisherInfo s₀)⁻¹ * MI * √(n : ℝ) * |s n - s₀| := by ring
  have hdet_part_le :
      |D_bah - α_n * c₁| * Cg + |c₁| * K₁ * |s n - s₀| * α_n +
        |D_score - √(n : ℝ) * (s n - s₀)| * (|s n - s₀| * ‖b₀‖) +
        |D_score| * (K₂ * (s n - s₀) ^ 2) ≤ κ * α_n := by
    have hp_b : |D_score - √(n : ℝ) * (s n - s₀)| * (|s n - s₀| * ‖b₀‖) ≤
        ((zetaFisherInfo s₀)⁻¹ * M_q * ‖b₀‖ * |s n - s₀|) * α_n :=
      (mul_le_mul_of_nonneg_right hd_sc_diff_le
        (mul_nonneg (abs_nonneg _) (norm_nonneg _))).trans_eq (by ring)
    have hp_c : |D_score| * (K₂ * (s n - s₀) ^ 2) ≤
        ((zetaFisherInfo s₀)⁻¹ * MI * K₂ * |s n - s₀|) * α_n :=
      (mul_le_mul_of_nonneg_right hd_sc_abs_le
        (mul_nonneg hK₂_nn (sq_nonneg _))).trans_eq (by dsimp [α_n]; ring)
    have hsum3 : (|c₁| * K₁ * |s n - s₀| * α_n) +
          ((zetaFisherInfo s₀)⁻¹ * M_q * ‖b₀‖ * |s n - s₀|) * α_n +
          ((zetaFisherInfo s₀)⁻¹ * MI * K₂ * |s n - s₀|) * α_n ≤ (3 * κ / 4) * α_n := by
      have hfac : (|c₁| * K₁ * |s n - s₀| * α_n) +
            ((zetaFisherInfo s₀)⁻¹ * M_q * ‖b₀‖ * |s n - s₀|) * α_n +
            ((zetaFisherInfo s₀)⁻¹ * MI * K₂ * |s n - s₀|) * α_n =
          ((|c₁| * K₁ + (zetaFisherInfo s₀)⁻¹ * M_q * ‖b₀‖ +
            (zetaFisherInfo s₀)⁻¹ * MI * K₂) * |s n - s₀|) * α_n := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right hn_det.le hα_nn
    linarith [hd_bah_le, hp_b, hp_c, hsum3]
  have hU_abs : |(zetaFisherInfo s₀)⁻¹ * ((√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (Y j))| =
      |U_cen| := by dsimp [U_cen]; rw [mul_assoc]
  rw [hU_abs]
  linarith [hω, hnorm_7, hdet_part_le]

/-- **Lemma 2.1, Part 2 (`s₀`-centered)**:
`‖\widetilde{Z}_n(·; s₀) - \widehat{Z}_n(·; s₀)‖_{L^2_w} = o_{\mathbb{P}}(1)` under
`√n (s_n - s₀)^2 → 0` (in particular when `s_n = s₀`). -/
theorem tendsto_prob_norm_tildeSteinLp_sub_hatSteinLp_of_tendsto_sqrt_mul_sq
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) (hsqrt_sq : Tendsto (fun n : ℕ ↦ √(n : ℝ) * (s n - s₀) ^ 2) atTop (𝓝 0))
    {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤
        ‖tildeSteinLp w hw_int n s₀ (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω) -
          hatSteinLp w hw_int n s₀ (fun j ↦ X n j.1 ω)‖}) atTop (𝓝 0) := by
  have hdr := tendsto_prob_tildeSteinLp_sub_hatSteinLp_sub_drift hw_int hs_gt hs_lim hs₀
    hindep hX_law
  intro ε hε
  have hα_ev : ∀ᶠ n : ℕ in atTop,
      (1 + ‖partTwoDriftLp w hw_int hs₀‖) * (√(n : ℝ) * (s n - s₀) ^ 2) < ε / 2 := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 + ‖partTwoDriftLp w hw_int hs₀‖) *
        (√(n : ℝ) * (s n - s₀) ^ 2)) atTop (𝓝 0) := by
      simpa using hsqrt_sq.const_mul (1 + ‖partTwoDriftLp w hw_int hs₀‖)
    exact h0.eventually (gt_mem_nhds (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hdr 1 zero_lt_one (ε / 2) (half_pos hε))
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hα_ev] with n hn_α
  refine measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  let V := tildeSteinLp w hw_int n s₀ (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω) -
    hatSteinLp w hw_int n s₀ (fun j ↦ X n j.1 ω)
  let α_n := √(n : ℝ) * (s n - s₀) ^ 2
  have htri : ‖V‖ ≤ ‖V - α_n • partTwoDriftLp w hw_int hs₀‖ +
      α_n * ‖partTwoDriftLp w hw_int hs₀‖ := by
    calc ‖V‖ = ‖(V - α_n • partTwoDriftLp w hw_int hs₀) + α_n • partTwoDriftLp w hw_int hs₀‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖V - α_n • partTwoDriftLp w hw_int hs₀‖ + ‖α_n • partTwoDriftLp w hw_int hs₀‖ :=
          norm_add_le _ _
      _ = _ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
            (sq_nonneg _))]
  dsimp only [V, α_n] at htri
  linarith [hω, htri, hn_α]

/-- **Sharpness of `hsqrt_sq` for Lemma 2.1, Part 2 (`s₀`-centered)**:
for any integrable, a.e. positive weight `w` on `[0, 1]` and any triangular array `s_n → s₀ > 1`,
`‖\widetilde{Z}_n(·; s₀) - \widehat{Z}_n(·; s₀)‖_{L^2_w} = o_{\mathbb{P}}(1)` holds **if and only
if** `√n (s_n - s₀)^2 → 0`. -/
theorem tendsto_prob_norm_tildeSteinLp_sub_hatSteinLp_fixed_center_iff
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    (hw_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < w t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    (∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤
        ‖tildeSteinLp w hw_int n s₀ (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω) -
          hatSteinLp w hw_int n s₀ (fun j ↦ X n j.1 ω)‖}) atTop (𝓝 0)) ↔
      Tendsto (fun n : ℕ ↦ √(n : ℝ) * (s n - s₀) ^ 2) atTop (𝓝 0) := by
  refine ⟨fun hfix ↦ ?_, fun hsqrt_sq ↦
    tendsto_prob_norm_tildeSteinLp_sub_hatSteinLp_of_tendsto_sqrt_mul_sq hw_int hs_gt hs_lim hs₀
      hsqrt_sq hindep hX_law⟩
  have hd_pos : 0 < ‖partTwoDriftLp w hw_int hs₀‖ := norm_partTwoDriftLp_pos hw_int hw_pos hs₀
  let κ : ℝ := ‖partTwoDriftLp w hw_int hs₀‖ / 2
  have hκ : 0 < κ := half_pos hd_pos
  have hdr := tendsto_prob_tildeSteinLp_sub_hatSteinLp_sub_drift hw_int hs_gt hs_lim hs₀
    hindep hX_law κ hκ
  rw [Metric.tendsto_nhds]
  intro η hη
  let δ : ℝ := (κ * η) / 2
  have hδ : 0 < δ := half_pos (mul_pos hκ hη)
  have hsum : Tendsto (fun n ↦
      (P n) {ω | δ ≤ ‖tildeSteinLp w hw_int n s₀ (zetaMLE n (fun j ↦ X n j.1 ω))
          (fun j ↦ X n j.1 ω) - hatSteinLp w hw_int n s₀ (fun j ↦ X n j.1 ω)‖} +
      (P n) {ω | δ + κ * (√(n : ℝ) * (s n - s₀) ^ 2) ≤
          ‖(tildeSteinLp w hw_int n s₀ (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω) -
            hatSteinLp w hw_int n s₀ (fun j ↦ X n j.1 ω)) -
            (√(n : ℝ) * (s n - s₀) ^ 2) • partTwoDriftLp w hw_int hs₀‖}) atTop (𝓝 0) := by
    simpa only [add_zero] using (hfix δ hδ).add (hdr δ hδ)
  filter_upwards [hsum.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))] with n hn_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
  by_contra! hge
  have huniv : (Set.univ : Set (Ω n)) ⊆
      {ω | δ ≤ ‖tildeSteinLp w hw_int n s₀ (zetaMLE n (fun j ↦ X n j.1 ω))
          (fun j ↦ X n j.1 ω) - hatSteinLp w hw_int n s₀ (fun j ↦ X n j.1 ω)‖} ∪
      {ω | δ + κ * (√(n : ℝ) * (s n - s₀) ^ 2) ≤
          ‖(tildeSteinLp w hw_int n s₀ (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω) -
            hatSteinLp w hw_int n s₀ (fun j ↦ X n j.1 ω)) -
            (√(n : ℝ) * (s n - s₀) ^ 2) • partTwoDriftLp w hw_int hs₀‖} := by
    intro ω _
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra! hboth
    let V := tildeSteinLp w hw_int n s₀ (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω) -
      hatSteinLp w hw_int n s₀ (fun j ↦ X n j.1 ω)
    let α_n := √(n : ℝ) * (s n - s₀) ^ 2
    have hlo : α_n * ‖partTwoDriftLp w hw_int hs₀‖ ≤
        ‖V‖ + ‖V - α_n • partTwoDriftLp w hw_int hs₀‖ := by
      calc α_n * ‖partTwoDriftLp w hw_int hs₀‖
          = ‖α_n • partTwoDriftLp w hw_int hs₀‖ := by
              rw [norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
        _ = ‖V - (V - α_n • partTwoDriftLp w hw_int hs₀)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖V‖ + ‖V - α_n • partTwoDriftLp w hw_int hs₀‖ := norm_sub_le _ _
    have hκη : κ * η ≤ κ * α_n := mul_le_mul_of_nonneg_left hge hκ.le
    dsimp only [V, α_n, κ, δ] at hboth hlo hκη
    linarith [hboth.1, hboth.2, hlo, hκη]
  have h1 := (measure_mono (μ := P n) huniv).trans (measure_union_le _ _)
  rw [measure_univ] at h1
  exact not_le_of_gt hn_lt h1

/-- **Erratum 3 counterexample (Lemma 2.1, Part 2, `main.tex:294–299`)**:
for `w = 1`, `s₀ = 4`, and `s_n = 4 + (n + 1)^(-1/5)`, the standing triangular-array hypotheses
`1 < s_n` and `s_n → 4 > 1` hold on `Measure.pi (fun _ : Fin n ↦ zipfMeasure (s_n))`, yet
`‖\widetilde{Z}_n(·; 4) - \widehat{Z}_n(·; 4)‖_{L^2_w}` diverges to `+∞` in probability (and
in particular does not converge to `0` in probability). -/
theorem lemma_asy_equiv_partTwo_fixed_center_counterexample :
    have hw1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) volume :=
      integrableOn_const (by simp)
    (∀ n, 1 < slowDriftParam 4 n) ∧
      Tendsto (slowDriftParam 4) atTop (𝓝 (4 : ℝ)) ∧
      (∀ M : ℝ, Tendsto (fun n ↦
        (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)).real
          {x : Fin n → ℕ | M ≤
            ‖tildeSteinLp (fun _ ↦ 1) hw1 n 4 (zetaMLE n x) x -
              hatSteinLp (fun _ ↦ 1) hw1 n 4 x‖}) atTop (𝓝 1)) ∧
      ¬ (∀ ε > 0, Tendsto (fun n ↦
        (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n))
          {x : Fin n → ℕ | ε ≤
            ‖tildeSteinLp (fun _ ↦ 1) hw1 n 4 (zetaMLE n x) x -
              hatSteinLp (fun _ ↦ 1) hw1 n 4 x‖}) atTop (𝓝 0)) := by
  let hw1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) volume :=
    integrableOn_const (by simp)
  have hw1_pos : ∀ᵐ _t ∂volume.restrict (Set.Icc (0 : ℝ) 1), (0 : ℝ) < 1 :=
    Eventually.of_forall fun _ ↦ zero_lt_one
  have hs4 : (1 : ℝ) < 4 := by norm_num
  have hs_gt : ∀ n, 1 < slowDriftParam 4 n := one_lt_slowDriftParam hs4
  have hs_lim : Tendsto (slowDriftParam 4) atTop (𝓝 (4 : ℝ)) := tendsto_slowDriftParam 4
  have : ∀ n, IsProbabilityMeasure
      (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)) := fun n ↦ by
    have := isProbabilityMeasure_zipfMeasure (hs_gt n); infer_instance
  let X : (n : ℕ) → ℕ → (Fin n → ℕ) → ℕ :=
    fun n j x ↦ if hj : j < n then x ⟨j, hj⟩ else 0
  have hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n))
      (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)) :=
    fun n ↦ iIndepFun_restrict_zipfPi (hs_gt n)
  have hlaw : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (slowDriftParam 4 n))
      (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)) :=
    fun n _ hj ↦ hasLaw_eval_zipfPi (hs_gt n) hj
  have heq_app (n : ℕ) (x : Fin n → ℕ) (j : Fin n) : X n j.1 x = x j := by simp [X, j.2]
  have hd_pos : 0 < ‖partTwoDriftLp (fun _ ↦ 1) hw1 hs4‖ :=
    norm_partTwoDriftLp_pos hw1 hw1_pos hs4
  let κ : ℝ := ‖partTwoDriftLp (fun _ ↦ 1) hw1 hs4‖ / 2
  have hκ : 0 < κ := half_pos hd_pos
  have hdr := tendsto_prob_tildeSteinLp_sub_hatSteinLp_sub_drift hw1 hs_gt hs_lim hs4
    hindep hlaw κ hκ 1 zero_lt_one
  refine ⟨hs_gt, hs_lim, fun M ↦ ?_, fun h0 ↦ ?_⟩
  · have hdr_real : Tendsto (fun n ↦
        (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)).real
          {x : Fin n → ℕ | 1 + κ * (√(n : ℝ) * (slowDriftParam 4 n - 4) ^ 2) ≤
            ‖(tildeSteinLp (fun _ ↦ 1) hw1 n 4 (zetaMLE n x) x -
                hatSteinLp (fun _ ↦ 1) hw1 n 4 x) -
              (√(n : ℝ) * (slowDriftParam 4 n - 4) ^ 2) •
                partTwoDriftLp (fun _ ↦ 1) hw1 hs4‖}) atTop (𝓝 0) := by
      have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdr
      exact h.congr fun n ↦ by simp only [Function.comp_apply, Measure.real, heq_app]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdr_real) tendsto_const_nhds
      ?_ (Eventually.of_forall fun _ ↦ measureReal_le_one)
    filter_upwards [(tendsto_sqrt_mul_sub_sq_slowDriftParam 4).eventually_ge_atTop
      ((max M 0 + 1) / κ)] with n hn_div
    let μn := Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)
    let B_ev : Set (Fin n → ℕ) :=
      {x | 1 + κ * (√(n : ℝ) * (slowDriftParam 4 n - 4) ^ 2) ≤
        ‖(tildeSteinLp (fun _ ↦ 1) hw1 n 4 (zetaMLE n x) x -
            hatSteinLp (fun _ ↦ 1) hw1 n 4 x) -
          (√(n : ℝ) * (slowDriftParam 4 n - 4) ^ 2) •
            partTwoDriftLp (fun _ ↦ 1) hw1 hs4‖}
    have hB_meas : MeasurableSet B_ev :=
      measurableSet_le measurable_const (measurable_of_countable _)
    have hcompl : 1 - μn.real B_ev = μn.real B_evᶜ :=
      (probReal_compl_eq_one_sub hB_meas).symm
    change 1 - μn.real B_ev ≤ _
    rw [hcompl]
    refine measureReal_mono fun x hx ↦ ?_
    simp only [B_ev, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
    let V := tildeSteinLp (fun _ ↦ 1) hw1 n 4 (zetaMLE n x) x -
      hatSteinLp (fun _ ↦ 1) hw1 n 4 x
    let α_n := √(n : ℝ) * (slowDriftParam 4 n - 4) ^ 2
    have hlo : α_n * ‖partTwoDriftLp (fun _ ↦ 1) hw1 hs4‖ ≤
        ‖V‖ + ‖V - α_n • partTwoDriftLp (fun _ ↦ 1) hw1 hs4‖ := by
      calc α_n * ‖partTwoDriftLp (fun _ ↦ 1) hw1 hs4‖
          = ‖α_n • partTwoDriftLp (fun _ ↦ 1) hw1 hs4‖ := by
              rw [norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
        _ = ‖V - (V - α_n • partTwoDriftLp (fun _ ↦ 1) hw1 hs4)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖V‖ + ‖V - α_n • partTwoDriftLp (fun _ ↦ 1) hw1 hs4‖ := norm_sub_le _ _
    have hκα : max M 0 + 1 ≤ κ * α_n := (div_le_iff₀' hκ).mp hn_div
    dsimp only [V, α_n, κ] at hx hlo hκα ⊢
    linarith [le_max_left M 0, hx, hlo, hκα]
  · have hiff := (tendsto_prob_norm_tildeSteinLp_sub_hatSteinLp_fixed_center_iff hw1 hw1_pos
      hs_gt hs_lim hs4 hindep hlaw).mp fun ε hε ↦
        (h0 ε hε).congr fun n ↦ by simp only [heq_app]
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_sqrt_mul_sub_sq_slowDriftParam 4) 0 hiff

/-- **Lemma 2.1 (`\label{lem:asy_equiv}`, `s₀`-centered)**:
`‖Z_n(·; \widehat{s}_n) - \widehat{Z}_n(·; s₀)‖_{L^2_w} = o_{\mathbb{P}}(1)` under
`√n (s_n - s₀)^2 → 0`. -/
theorem tendsto_prob_norm_empiricalSteinLp_sub_hatSteinLp_of_tendsto_sqrt_mul_sq
    {w : ℝ → ℝ} (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) (hsqrt_sq : Tendsto (fun n : ℕ ↦ √(n : ℝ) * (s n - s₀) ^ 2) atTop (𝓝 0))
    {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤
        ‖empiricalSteinLp w hw_int n (zetaMLE n (fun j ↦ X n j.1 ω)) (fun j ↦ X n j.1 ω) -
          hatSteinLp w hw_int n s₀ (fun j ↦ X n j.1 ω)‖}) atTop (𝓝 0) :=
  tendsto_prob_add_of_tendsto_zero _ _ _
    (tendsto_prob_norm_empiricalSteinLp_sub_tildeSteinLp_of_tendsto_sqrt_mul_sq hw_int hs_gt
      hs_lim hs₀ hsqrt_sq hindep hX_law)
    (tendsto_prob_norm_tildeSteinLp_sub_hatSteinLp_of_tendsto_sqrt_mul_sq hw_int hs_gt hs_lim hs₀
      hsqrt_sq hindep hX_law)
    (Eventually.of_forall fun _ _ ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _)

end FixedCenterPartTwo

end Papers.arxiv_2512_24128
