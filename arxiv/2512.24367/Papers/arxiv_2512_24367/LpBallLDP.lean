module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Javier Martín
   Goñi, Joscha Prochno, "Limit theorems for the distance between two random points in
   $l_p^n$-balls", arXiv:2512.24367, https://arxiv.org/abs/2512.24367v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24367.Defs
public import Papers.arxiv_2512_24367.LpBallExpEquiv
public import Papers.arxiv_2512_24367.GeneralizedGaussian
public import Papers.arxiv_2512_24367.Preliminaries
public import Papers.arxiv_2512_24367.SchechtmanZinn

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Data.EReal.Operations
import TauCeti.Probability.Distributions.Uniform.Basic

import all Papers.arxiv_2512_24367.Defs

/-!
# Large Deviation Principles for $l_p^n$-Sphere and $l_p^n$-Ball Distances ($p \ge 2$)

Goodness of the rate functions `radialPowerRate`, `lpBoundaryRate5 p`, and `lpBallRate5 p`,
Schechtman–Zinn distributional bridges from the 5D ambient space `lpLDPMeasure5 p`, and the
boundary and solid-ball large deviation principles for normalized distances on $\partial B_p^n$ and
$B_p^n$ for $2 \le p < \infty$ (`20261026_distance.tex`, Theorem `ThmLDPpgeq2`, lines 252–286, and
Section 5.1, lines 1185–1277), together with the $l_p^n$-ball diameter bound.

## Main declarations

- `Papers.arxiv_2512_24367.isGoodRateFunction_radialPowerRate`,
  `Papers.arxiv_2512_24367.hasLDP_radialPower`.
- `Papers.arxiv_2512_24367.isGoodRateFunction_lpBoundaryRate5`,
  `Papers.arxiv_2512_24367.hasLDP_lpSphere_dist`.
- `Papers.arxiv_2512_24367.isGoodRateFunction_lpBallRate5`,
  `Papers.arxiv_2512_24367.hasLDP_lpBall_dist`.
- `Papers.arxiv_2512_24367.normDist_le_two_of_mem_lpBall`.

## Source correspondence

- `20261026_distance.tex` (`arXiv:2512.24367v2`):
  - Section 1.2, Theorem `ThmLDPpgeq2` (lines 252–268) & Section 5.1 (lines 1185–1211):
    `isGoodRateFunction_lpBoundaryRate5`, `hasLDP_lpSphere_dist`.
  - Section 1.2, Theorem `ThmLDPpgeq2` (lines 270–286) & Section 5.1 (lines 1215–1277):
    `isGoodRateFunction_radialPowerRate`, `hasLDP_radialPower`,
    `isGoodRateFunction_lpBallRate5`, `hasLDP_lpBall_dist`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2512_24367

/-! ### 1. Radial Power Rate Goodness and LDP -/

private lemma uniform_rpow_inv_tail (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    unif01 {u : ℝ | u ^ ((n + 1 : ℝ)⁻¹) ≤ x} = ENNReal.ofReal (x ^ (n + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  have hset : {u : ℝ | u ^ ((n + 1 : ℝ)⁻¹) ≤ x} ∩ Set.Ioc 0 1 = Set.Ioc 0 (x ^ (n + 1)) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
    constructor
    · rintro ⟨hle, hu0, _⟩
      refine ⟨hu0, ?_⟩
      calc u = (u ^ ((n + 1 : ℝ)⁻¹)) ^ (n + 1 : ℝ) := by
            rw [← Real.rpow_mul hu0.le, inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
        _ ≤ x ^ (n + 1 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hu0.le _) hle hn_pos.le
        _ = x ^ (n + 1) := by rw [← Real.rpow_natCast x (n + 1)]; push_cast; rfl
    · rintro ⟨hu0, hle⟩
      have hxpow : x ^ (n + 1) ≤ 1 := pow_le_one₀ hx0.le hx1.le
      refine ⟨?_, hu0, hle.trans hxpow⟩
      calc u ^ ((n + 1 : ℝ)⁻¹) ≤ (x ^ (n + 1)) ^ ((n + 1 : ℝ)⁻¹) :=
            Real.rpow_le_rpow hu0.le hle (inv_nonneg.mpr hn_pos.le)
        _ = (x ^ (n + 1 : ℝ)) ^ ((n + 1 : ℝ)⁻¹) := by
            rw [← Real.rpow_natCast x (n + 1)]; push_cast; rfl
        _ = x := by rw [← Real.rpow_mul hx0.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
  rw [hset, Real.volume_Ioc, sub_zero]

private lemma radialPowerRate_sublevel_eq_Icc {α : ℝ≥0∞} (hα : α ≠ ∞) :
    {z : ℝ | radialPowerRate z ≤ α} = Set.Icc (Real.exp (-(α.toReal))) 1 := by
  lift α to ℝ≥0 using hα
  ext z; simp only [radialPowerRate_def, mem_ofPred_eq, mem_Icc]
  split_ifs with hz
  · rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
    refine ⟨fun hlog ↦ ⟨(Real.le_log_iff_exp_le hz.1).mp (by linarith), hz.2⟩,
      fun ⟨hexp, _⟩ ↦ by linarith [(Real.le_log_iff_exp_le hz.1).mpr hexp]⟩
  · simp only [top_le_iff, ENNReal.coe_ne_top, false_iff, not_and]
    exact fun hexp hz1 ↦ hz ⟨(Real.exp_pos _).trans_le hexp, hz1⟩

/-- **Goodness of the radial power rate function $I_U$** (Section 5.1, Proof of Theorem
`ThmLDPpgeq2`, lines 1227–1234): `radialPowerRate` is lower semicontinuous with compact sublevel
sets. -/
theorem isGoodRateFunction_radialPowerRate : IsGoodRateFunction radialPowerRate := by
  have hcomp : ∀ α : ℝ≥0∞, α ≠ ∞ → IsCompact {z : ℝ | radialPowerRate z ≤ α} := fun α hα ↦ by
    rw [radialPowerRate_sublevel_eq_Icc hα]; exact isCompact_Icc
  refine ⟨lowerSemicontinuous_iff_isClosed_preimage.mpr fun α ↦ ?_, hcomp⟩
  by_cases hα : α = ∞
  · simp [hα]
  · exact (hcomp α hα).isClosed

/-- **Large deviation principle for the radial power sequence $U^{1/(n+1)}$** (Section 5.1,
Proof of Theorem `ThmLDPpgeq2`, lines 1227–1234): for $U \sim \mathrm{Unif}(0, 1)$, the sequence
$(U^{1/(n+1)})_{n \ge 0}$ satisfies an LDP on $\mathbb{R}$ with speed $n + 1$ and good rate
function `radialPowerRate`. -/
theorem hasLDP_radialPower :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (TauCeti.Probability.uniformMeasure 0 1).map (fun u : ℝ ↦ u ^ ((n + 1 : ℝ)⁻¹)))
      radialPowerRate := by
  let μ : ℕ → Measure ℝ := fun n ↦ unif01.map (fun u : ℝ ↦ u ^ ((n + 1 : ℝ)⁻¹))
  have hpow_meas (n : ℕ) : Measurable (fun u : ℝ ↦ u ^ ((n + 1 : ℝ)⁻¹)) :=
    measurable_id.pow_const _
  have hIoc (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
      μ n (Set.Ioc 0 x) = ENNReal.ofReal (x ^ (n + 1)) := by
    dsimp only [μ]
    rw [Measure.map_apply (hpow_meas n) measurableSet_Ioc,
      TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
    rcases hx1.eq_or_lt with rfl | hlt
    · have hpos_part :
          ((fun u : ℝ ↦ u ^ ((n + 1 : ℝ)⁻¹)) ⁻¹' Set.Ioc 0 1) ∩ Set.Ioc 0 1 = Set.Ioc 0 1 := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, and_iff_right_iff_imp]
        exact fun hu ↦ ⟨Real.rpow_pos_of_pos hu.1 _, Real.rpow_le_one hu.1.le hu.2 (by positivity)⟩
      rw [hpos_part, Real.volume_Ioc, sub_zero, one_pow, ENNReal.ofReal_one]
    · have hpos_part : ((fun u : ℝ ↦ u ^ ((n + 1 : ℝ)⁻¹)) ⁻¹' Set.Ioc 0 x) ∩ Set.Ioc 0 1 =
          {u : ℝ | u ^ ((n + 1 : ℝ)⁻¹) ≤ x} ∩ Set.Ioc 0 1 := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc]
        exact ⟨fun ⟨⟨_, h2⟩, hu⟩ ↦ ⟨h2, hu⟩,
          fun ⟨h2, hu⟩ ↦ ⟨⟨Real.rpow_pos_of_pos hu.1 _, h2⟩, hu⟩⟩
      have htail := uniform_rpow_inv_tail n hx0 hlt
      rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one,
        one_mul] at htail
      rw [hpos_part, htail]
  have hIoc_sub (n : ℕ) {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) :
      μ n (Set.Ioc a b) = ENNReal.ofReal (b ^ (n + 1) - a ^ (n + 1)) := by
    have hdiff : Set.Ioc a b = Set.Ioc 0 b \ Set.Ioc 0 a := by
      ext x; simp only [Set.mem_Ioc, Set.mem_sdiff, not_and, not_le]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨ha0.trans h1, h2⟩, fun _ ↦ h1⟩, fun ⟨⟨hx0, h2⟩, h3⟩ ↦ ⟨h3 hx0, h2⟩⟩
    rw [hdiff, measure_sdiff (Set.Ioc_subset_Ioc_right hab) measurableSet_Ioc.nullMeasurableSet
      (by rw [hIoc n ha0 (hab.trans hb1)]; exact ENNReal.ofReal_ne_top),
      hIoc n (ha0.trans_le hab) hb1, hIoc n ha0 (hab.trans hb1),
      ENNReal.ofReal_sub _ (pow_nonneg ha0.le _)]
  have hcompl (n : ℕ) : μ n (Set.Ioc 0 1)ᶜ = 0 := by
    dsimp only [μ]
    rw [Measure.map_apply (hpow_meas n) measurableSet_Ioc.compl,
      TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
    exact measure_mono_null (fun u ⟨hnot, hu⟩ ↦ hnot
      ⟨Real.rpow_pos_of_pos hu.1 _, Real.rpow_le_one hu.1.le hu.2 (by positivity)⟩) measure_empty
  have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlog_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
      Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : ℝ) *
        ENNReal.log (ENNReal.ofReal (1 - r ^ (n + 1)))) atTop (𝓝 0) := by
    have hr_pow : Tendsto (fun n : ℕ ↦ r ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)
    have hsub_t : Tendsto (fun n : ℕ ↦ 1 - r ^ (n + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hr_pow
    have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < 1 - r ^ (n + 1) :=
      (tendsto_order.1 hsub_t).1 (1 / 2) (by norm_num) |>.mono fun _ h ↦ by linarith
    refine tendsto_congr' (hev_pos.mono fun n hn ↦ ?_) |>.mpr (EReal.tendsto_coe.mpr
      (by simpa using hinv.mul ((Real.continuousAt_log one_ne_zero).tendsto.comp hsub_t)))
    rw [ENNReal.log_ofReal_of_pos hn, ← EReal.coe_mul]
    congr 2
  refine ⟨isGoodRateFunction_radialPowerRate.lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · have hz_le : ∀ z ∈ G, -((radialPowerRate z : ℝ≥0∞) : EReal) ≤
        liminf (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : ℝ) * ENNReal.log (μ n G)) atTop := by
      intro z hzG
      rcases eq_top_or_lt_top (radialPowerRate z) with htop | hlt
      · simp [htop]
      · have hz_mem : 0 < z ∧ z ≤ 1 := by
          by_contra hnot; simp [radialPowerRate_def, hnot] at hlt
        have hrate_z : radialPowerRate z = ENNReal.ofReal (-Real.log z) := by
          simp [radialPowerRate_def, hz_mem]
        rw [hrate_z]
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hG z hzG
        rcases hz_mem.2.eq_or_lt with rfl | hz1
        · let a : ℝ := max (1 / 2) (1 - r / 2)
          have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
          have ha1 : a < 1 := max_lt (by norm_num) (by linarith)
          have hsub : Set.Ioc a 1 ⊆ G := fun x hx ↦ hball <| by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hx.2])]
            linarith [hx.1, le_max_right (1 / 2 : ℝ) (1 - r / 2)]
          simp only [Real.log_one, neg_zero, ENNReal.ofReal_zero, EReal.coe_ennreal_zero, neg_zero]
          refine (hlog_one_sub ha0.le ha1).liminf_eq.symm.trans_le
            (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_))
          have h1pow : (1 : ℝ) - a ^ (n + 1) = 1 ^ (n + 1) - a ^ (n + 1) := by rw [one_pow]
          rw [h1pow, ← hIoc_sub n ha0 ha1.le le_rfl]
          exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono (μ := μ n) hsub))
            (ereal_inv_add_one_nonneg n)
        · have hcoe_le : ∀ w' : ℝ, w' < Real.log z → ((w' : ℝ) : EReal) ≤
              liminf (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : ℝ) * ENNReal.log (μ n G)) atTop := by
            intro w' hw'_r
            obtain ⟨δ₁, hδ₁, hlog_close⟩ := Metric.continuousAt_iff.mp
              (Real.continuousAt_log hz_mem.1.ne') (Real.log z - w') (sub_pos.mpr hw'_r)
            let a : ℝ := max (z / 2) (z - r / 2)
            let b : ℝ := min ((z + 1) / 2) (min (z + r / 2) (z + δ₁ / 2))
            have ha0 : 0 < a := lt_of_lt_of_le (half_pos hz_mem.1) (le_max_left _ _)
            have haz : a < z := max_lt (half_lt_self hz_mem.1) (by linarith)
            have hzb : z < b := lt_min (by linarith) (lt_min (by linarith) (by linarith))
            have hb1 : b < 1 := (min_le_left _ _).trans_lt (by linarith)
            have hsub : Set.Ioc a b ⊆ G := fun x hx ↦ hball <| by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              exact ⟨by linarith [hx.1, le_max_right (z / 2) (z - r / 2)],
                by linarith [hx.2,
                  (min_le_right ((z + 1) / 2) (min (z + r / 2) (z + δ₁ / 2))).trans
                    (min_le_left (z + r / 2) (z + δ₁ / 2))]⟩
            have hw'_lt_logb : w' < Real.log b := by
              have hld := hlog_close (by
                rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hzb)]
                linarith [(min_le_right ((z + 1) / 2) (min (z + r / 2) (z + δ₁ / 2))).trans
                  (min_le_right (z + r / 2) (z + δ₁ / 2))])
              rw [Real.dist_eq, abs_lt] at hld; linarith
            have hpow_lim : Tendsto (fun n : ℕ ↦ (a / b) ^ (n + 1)) atTop (𝓝 0) :=
              (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha0.le (hz_mem.1.trans hzb).le)
                ((div_lt_one (hz_mem.1.trans hzb)).mpr (haz.trans hzb))).comp
                (tendsto_add_atTop_nat 1)
            have hev_half : ∀ᶠ n : ℕ in atTop, (a / b) ^ (n + 1) < 1 / 2 :=
              (tendsto_order.1 hpow_lim).2 (1 / 2) (by norm_num)
            have hlim : Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : ℝ) *
                ENNReal.log (ENNReal.ofReal (b ^ (n + 1) - a ^ (n + 1)))) atTop
                (𝓝 ((Real.log b : ℝ) : EReal)) := by
              let r₀ : ℝ := a / b
              have hsub_t : Tendsto (fun n : ℕ ↦ 1 - r₀ ^ (n + 1)) atTop (𝓝 1) := by
                simpa using tendsto_const_nhds.sub hpow_lim
              have hreal_lim : Tendsto (fun n : ℕ ↦
                  Real.log b + ((n + 1 : ℝ)⁻¹ : ℝ) * Real.log (1 - r₀ ^ (n + 1))) atTop
                  (𝓝 (Real.log b)) := by
                simpa using (tendsto_const_nhds (x := Real.log b)).add
                  (hinv.mul ((Real.continuousAt_log one_ne_zero).tendsto.comp hsub_t))
              refine (tendsto_congr' (hev_half.mono fun n hn ↦ ?_)).mpr
                (EReal.tendsto_coe.mpr hreal_lim)
              have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              have hb_pos : 0 < b ^ (n + 1) := pow_pos (hz_mem.1.trans hzb) _
              have h1ab : 0 < 1 - r₀ ^ (n + 1) := by dsimp [r₀]; linarith
              have hfac : b ^ (n + 1) - a ^ (n + 1) = b ^ (n + 1) * (1 - r₀ ^ (n + 1)) := by
                dsimp [r₀]; rw [div_pow]; field_simp [hb_pos.ne']
              rw [hfac, ENNReal.log_ofReal_of_pos (mul_pos hb_pos h1ab),
                Real.log_mul hb_pos.ne' h1ab.ne', Real.log_pow, ← EReal.coe_mul]
              congr 1; push_cast; field_simp [hn_pos.ne']
            refine (EReal.coe_le_coe_iff.mpr hw'_lt_logb.le).trans ?_
            refine hlim.liminf_eq.symm.trans_le (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_))
            rw [← hIoc_sub n ha0 (haz.trans hzb).le hb1.le]
            exact mul_le_mul_of_nonneg_left
              (ENNReal.log_monotone (measure_mono (μ := μ n) hsub))
              (ereal_inv_add_one_nonneg n)
          have hnot_bot : ⊥ <
              liminf (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : ℝ) * ENNReal.log (μ n G)) atTop :=
            (EReal.bot_lt_coe (Real.log z - 1)).trans_le (hcoe_le (Real.log z - 1) (by linarith))
          refine le_of_forall_lt fun c hc ↦ ?_
          cases c with
          | bot => exact hnot_bot
          | top => exact absurd hc not_top_lt
          | coe w' =>
            have hw'_lt : w' < Real.log z := by
              rw [EReal.coe_ennreal_ofReal,
                max_eq_left (neg_nonneg.mpr (Real.log_nonpos hz_mem.1.le hz_mem.2)),
                ← EReal.coe_neg, EReal.coe_lt_coe_iff] at hc
              linarith
            exact (EReal.coe_lt_coe_iff.mpr (by linarith : w' < (w' + Real.log z) / 2)).trans_le
              (hcoe_le ((w' + Real.log z) / 2) (by linarith))
    change -(((⨅ x ∈ G, radialPowerRate x : ℝ≥0∞) : EReal)) ≤
      liminf (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : ℝ) * ENNReal.log (μ n G)) atTop
    rw [EReal.neg_le]
    cases hL : liminf (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : ℝ) * ENNReal.log (μ n G)) atTop with
    | bot =>
      have htop : ∀ z ∈ G, radialPowerRate z = ∞ := by
        intro z hz
        have h := hz_le z hz
        rw [hL, le_bot_iff, EReal.neg_eq_bot_iff] at h
        exact EReal.coe_ennreal_eq_top_iff.mp h
      have hinf_top : (⨅ x ∈ G, radialPowerRate x) = ∞ := by
        refine eq_top_iff.mpr (le_iInf₂ fun z hz ↦ ?_)
        rw [htop z hz]
      rw [hinf_top, EReal.coe_ennreal_top, EReal.neg_bot]
    | top =>
      rw [EReal.neg_top]; exact bot_le
    | coe r =>
      have hle_nn : ENNReal.ofReal (-r) ≤ ⨅ x ∈ G, radialPowerRate x := by
        refine le_iInf₂ fun z hz ↦ ?_
        have h := hz_le z hz
        rw [hL, EReal.neg_le, ← EReal.coe_neg] at h
        by_cases hr : 0 ≤ -r
        · refine EReal.coe_ennreal_le_coe_ennreal_iff.mp ?_
          rw [EReal.coe_ennreal_ofReal, max_eq_left hr]
          exact h
        · push Not at hr
          rw [ENNReal.ofReal_of_nonpos hr.le]
          exact bot_le
      rw [← EReal.coe_neg]
      calc ((-r : ℝ) : EReal) ≤ ((ENNReal.ofReal (-r) : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_ofReal]; exact EReal.coe_le_coe_iff.mpr (le_max_left (-r) 0)
        _ ≤ ((⨅ x ∈ G, radialPowerRate x : ℝ≥0∞) : EReal) :=
            EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle_nn
  · by_cases hF_inter : (F ∩ Set.Ioc 0 1).Nonempty
    · by_cases h1F : (1 : ℝ) ∈ F
      · have hinf0 : (⨅ x ∈ F, radialPowerRate x) = 0 :=
          le_antisymm (iInf₂_le_of_le 1 h1F (by simp [radialPowerRate_def])) bot_le
        rw [hinf0, EReal.coe_ennreal_zero, neg_zero]
        exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦
          mul_nonpos_of_nonneg_of_nonpos (ereal_inv_add_one_nonneg n)
            (ENNReal.log_le_zero_iff.mpr prob_le_one))
      · let s : ℝ := sSup (F ∩ Set.Ioc 0 1)
        have hbdd : BddAbove (F ∩ Set.Ioc 0 1) := ⟨1, fun _ hx ↦ hx.2.2⟩
        have hs_mem_F : s ∈ F :=
          hF.closure_eq ▸ closure_mono Set.inter_subset_left (csSup_mem_closure hF_inter hbdd)
        have hs_le1 : s ≤ 1 := csSup_le hF_inter fun _ hx ↦ hx.2.2
        obtain ⟨x₀, hx₀⟩ := hF_inter
        have hs_pos : 0 < s := hx₀.2.1.trans_le (le_csSup hbdd hx₀)
        have hrate_s : radialPowerRate s = ENNReal.ofReal (-Real.log s) := by
          simp [radialPowerRate_def, hs_pos, hs_le1]
        have hmeas (n : ℕ) : μ n F ≤ ENNReal.ofReal (s ^ (n + 1)) := by
          rw [← measure_inter_add_sdiff F measurableSet_Ioc,
            measure_mono_null (fun x (hx : x ∈ F \ Set.Ioc 0 1) ↦ hx.2) (hcompl n),
            add_zero, ← hIoc n hs_pos hs_le1]
          exact measure_mono fun x hx ↦ ⟨hx.2.1, le_csSup hbdd hx⟩
        refine (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)).trans
          (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
            (biInf_le (fun x ↦ radialPowerRate x) hs_mem_F)))
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        refine (mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmeas n))
          (ereal_inv_add_one_nonneg n)).trans_eq ?_
        rw [ENNReal.log_ofReal_of_pos (pow_pos hs_pos _), Real.log_pow, ← EReal.coe_mul,
          hrate_s, EReal.coe_ennreal_ofReal,
          max_eq_left (neg_nonneg.mpr (Real.log_nonpos hs_pos.le hs_le1)), ← EReal.coe_neg]
        congr 1; push_cast; field_simp [hn_pos.ne']
    · have hbot (n : ℕ) : (((n + 1 : ℝ≥0))⁻¹ : ℝ) * ENNReal.log (μ n F) = ⊥ := by
        have hzero : μ n F = 0 := by
          rw [← measure_inter_add_sdiff F measurableSet_Ioc,
            Set.not_nonempty_iff_eq_empty.mp hF_inter, measure_empty,
            measure_mono_null (fun x (hx : x ∈ F \ Set.Ioc 0 1) ↦ hx.2) (hcompl n), add_zero]
        rw [hzero, ENNReal.log_zero]
        exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr (by positivity)))
      exact (limsup_le_of_le (by isBoundedDefault)
        (Eventually.of_forall fun n ↦ (hbot n).le)).trans bot_le

/-! ### 2. Bridging `lpLDPMeasure5` and `genGaussianV2Measure` to `SchechtmanZinn` -/

private def genGaussianV2VecMeasure (p : ℝ) (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi (fun _ : Fin n ↦ genGaussianV2Measure p)).map
    (WithLp.equiv 2 (Fin n → ℝ)).symm

private lemma isProbabilityMeasure_genGaussianV2VecMeasure {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    IsProbabilityMeasure (genGaussianV2VecMeasure p n) := by
  have : ∀ _ : Fin n, IsProbabilityMeasure (genGaussianV2Measure p) :=
    fun _ ↦ isProbabilityMeasure_genGaussianV2Measure hp
  rw [genGaussianV2VecMeasure]
  exact (Measure.isProbabilityMeasure_map_iff
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).aemeasurable).mpr inferInstance

private lemma genGaussianV2VecMeasure_map_smul {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    (genGaussianV2VecMeasure p n).map
        (fun x : EuclideanSpace ℝ (Fin n) ↦ p ^ (1 / p) • x) =
      genGaussianVecMeasure p n := by
  have : ∀ _ : Fin n, IsProbabilityMeasure (genGaussianV2Measure p) :=
    fun _ ↦ isProbabilityMeasure_genGaussianV2Measure hp
  have : ∀ _ : Fin n, IsProbabilityMeasure (genGaussianMeasure p) :=
    fun _ ↦ isProbabilityMeasure_genGaussianMeasure hp
  let c : ℝ := p ^ (1 / p)
  have hm_scale : Measurable (fun (w : Fin n → ℝ) (i : Fin n) ↦ c * w i) :=
    Measurable.of_eval fun i ↦ (measurable_const_mul c).comp (measurable_pi_apply i)
  have hpi_map :
      (Measure.pi (fun _ : Fin n ↦ genGaussianV2Measure p)).map
          (fun (w : Fin n → ℝ) (i : Fin n) ↦ c * w i) =
        Measure.pi (fun _ : Fin n ↦ genGaussianMeasure p) := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hm_scale (MeasurableSet.univ_pi hs)]
    have hpre : (fun (w : Fin n → ℝ) (i : Fin n) ↦ c * w i) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : Fin n ↦ (fun x : ℝ ↦ c * x) ⁻¹' s i) := by
      ext w; simp
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Measure.map_apply (measurable_const_mul c) (hs i), genGaussianV2Measure_map_mul hp]
  let e : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm
  have he : Measurable e := WithLp.measurable_toLp 2 (Fin n → ℝ)
  have hm_smul : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x) :=
    measurable_const_smul c
  have hcomm : (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x) ∘ e =
      e ∘ (fun (w : Fin n → ℝ) (i : Fin n) ↦ c * w i) := by
    ext w i; simp [e]
  rw [genGaussianV2VecMeasure, genGaussianVecMeasure_def, Measure.map_map hm_smul he, hcomm,
    ← Measure.map_map he hm_scale, hpi_map]

private lemma radialProj_smul {p : ℝ} (hp : 1 ≤ p) {n : ℕ} {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) : radialProj p (r • x) = radialProj p x := by
  rw [radialProj_def, radialProj_def, lpNorm_smul hp, abs_of_pos hr, mul_inv, smul_smul,
    mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]

private lemma genGaussianV2VecMeasure_map_radialProj {p : ℝ} (hp : 1 ≤ p) {n : ℕ}
    (hn : 1 ≤ n) :
    (genGaussianV2VecMeasure p n).map (radialProj p) = coneMeasure p n := by
  have hp0 : 0 < p := by linarith
  let c : ℝ := p ^ (1 / p)
  have hc : 0 < c := Real.rpow_pos_of_pos hp0 _
  have hcomp : radialProj p (n := n) =
      radialProj p ∘ (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x) := by
    funext x; exact (radialProj_smul hp hc x).symm
  conv_lhs => rw [hcomp]
  rw [← Measure.map_map (measurable_radialProj p n) (measurable_const_smul c),
    genGaussianV2VecMeasure_map_smul hp n, schechtman_zinn_sphere hp hn]

private lemma unif_prod_genGaussianV2VecMeasure_map_ball {p : ℝ} (hp : 1 ≤ p) {n : ℕ}
    (hn : 1 ≤ n) :
    (unif01.prod (genGaussianV2VecMeasure p n)).map
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (q.1 ^ ((n : ℝ)⁻¹)) • radialProj p q.2) =
      lpBallUniformMeasure p n := by
  have hp0 : 0 < p := by linarith
  have : IsProbabilityMeasure (genGaussianV2VecMeasure p n) :=
    isProbabilityMeasure_genGaussianV2VecMeasure hp n
  have : IsProbabilityMeasure (genGaussianVecMeasure p n) :=
    isProbabilityMeasure_genGaussianVecMeasure hp n
  have : IsProbabilityMeasure unif01 :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  let c : ℝ := p ^ (1 / p)
  have hc : 0 < c := Real.rpow_pos_of_pos hp0 _
  let sz : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ (q.1 ^ ((n : ℝ)⁻¹)) • radialProj p q.2
  have hsz : Measurable sz :=
    (measurable_fst.pow_const _).smul ((measurable_radialProj p n).comp measurable_snd)
  have hcomp : sz = sz ∘ Prod.map id (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x) := by
    funext q; simp [sz, radialProj_smul hp hc]
  change (unif01.prod (genGaussianV2VecMeasure p n)).map sz = lpBallUniformMeasure p n
  rw [hcomp, ← Measure.map_map hsz (measurable_id.prodMap (measurable_const_smul c)),
    ← Measure.map_prod_map _ _ measurable_id (measurable_const_smul c),
    Measure.map_id, genGaussianV2VecMeasure_map_smul hp n]
  exact schechtman_zinn_ball hp hn

private lemma lpLDPMeasure5_indep_blocks {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    (lpLDPMeasure5 p).map
        (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦
          ((ω.1.1, gpV2VecFst n ω), (ω.1.2, gpV2VecSnd n ω))) =
      (unif01.prod (genGaussianV2VecMeasure p (n + 1))).prod
        (unif01.prod (genGaussianV2VecMeasure p (n + 1))) := by
  have hprob_g : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp
  have : IsProbabilityMeasure (lpLDPMeasure5 p) := isProbabilityMeasure_lpLDPMeasure5 hp
  let ι := Option (Fin (n + 1)) × Bool
  let μ_j : ι → Measure ℝ
    | (none, _) => unif01
    | (some _, _) => genGaussianV2Measure p
  have : ∀ j : ι, IsProbabilityMeasure (μ_j j) := fun j ↦ by
    rcases j with ⟨_ | _, _⟩
    · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
    · exact hprob_g
  let ξ : ι → (ℝ × ℝ) × (ℕ → ℝ × ℝ) → ℝ
    | (none, true) => fun ω ↦ ω.1.1
    | (none, false) => fun ω ↦ ω.1.2
    | (some i, true) => fun ω ↦ (ω.2 i.1).1
    | (some i, false) => fun ω ↦ (ω.2 i.1).2
  have hξ_meas (j : ι) : Measurable (ξ j) := by
    rcases j with ⟨_ | i, _ | _⟩ <;> dsimp [ξ]
    · exact measurable_snd.comp measurable_fst
    · exact measurable_fst.comp measurable_fst
    · exact measurable_snd.comp ((measurable_pi_apply i.1).comp measurable_snd)
    · exact measurable_fst.comp ((measurable_pi_apply i.1).comp measurable_snd)
  have hpi_eq : (lpLDPMeasure5 p).map (fun ω (j : ι) ↦ ξ j ω) = Measure.pi μ_j := by
    symm
    refine Measure.pi_eq (μ := μ_j) fun T hT ↦ ?_
    rw [Measure.map_apply (Measurable.of_eval hξ_meas) (MeasurableSet.univ_pi hT)]
    let A : Set (ℝ × ℝ) := T (none, true) ×ˢ T (none, false)
    let B (k : ℕ) : Set (ℝ × ℝ) :=
      if hk : k < n + 1 then T (some ⟨k, hk⟩, true) ×ˢ T (some ⟨k, hk⟩, false) else Set.univ
    have hA_meas : MeasurableSet A := (hT _).prod (hT _)
    have hB_meas (k : ℕ) : MeasurableSet (B k) := by
      dsimp [B]; split_ifs; exacts [(hT _).prod (hT _), MeasurableSet.univ]
    have hpre : (fun ω (j : ι) ↦ ξ j ω) ⁻¹' (Set.univ.pi T) =
        (Prod.fst ⁻¹' A) ∩ (Prod.snd ⁻¹' (Set.pi (Finset.range (n + 1)) B)) := by
      ext ω
      simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_inter_iff,
        Set.mem_prod, A, B]
      refine ⟨fun h ↦ ⟨⟨h (none, true), h (none, false)⟩, fun k hk ↦ ?_⟩, ?_⟩
      · have hk' : k < n + 1 := Finset.mem_range.mp hk
        simp only [hk', ↓reduceDIte]
        exact ⟨h (some ⟨k, hk'⟩, true), h (some ⟨k, hk'⟩, false)⟩
      · rintro ⟨⟨ha1, ha2⟩, hb⟩ ⟨_ | i, _ | _⟩
        · exact ha2
        · exact ha1
        · have hbi := hb i.1 (Finset.mem_range.mpr i.2); simp only [i.2,
          ↓reduceDIte] at hbi; exact hbi.2
        · have hbi := hb i.1 (Finset.mem_range.mpr i.2); simp only [i.2,
          ↓reduceDIte] at hbi; exact hbi.1
    have hind :
        (lpLDPMeasure5 p) (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' (Set.pi (Finset.range (n + 1)) B)) =
        (lpLDPMeasure5 p) (Prod.fst ⁻¹' A) *
          (lpLDPMeasure5 p) (Prod.snd ⁻¹' (Set.pi (Finset.range (n + 1)) B)) := by
      rw [lpLDPMeasure5_def]
      exact (ProbabilityTheory.indepFun_prod measurable_id measurable_id
        (μ := unif01.prod unif01) (ν := gpV2PairSeq p)).measure_inter_preimage_eq_mul _ _
        hA_meas (MeasurableSet.pi (Finset.range (n + 1)).countable_toSet fun k _ ↦ hB_meas k)
    rw [hpre, hind, ← Measure.map_apply measurable_fst hA_meas, lpLDPMeasure5_map_fst hp,
      ← Measure.map_apply measurable_snd
        (MeasurableSet.pi (Finset.range (n + 1)).countable_toSet fun k _ ↦ hB_meas k),
      lpLDPMeasure5_map_snd hp, Measure.prod_prod,
      Measure.infinitePi_pi
        (μ := fun _ : ℕ ↦ (genGaussianV2Measure p).prod (genGaussianV2Measure p))
        fun k _ ↦ hB_meas k]
    have hprod_B :
        (∏ k ∈ Finset.range (n + 1), (genGaussianV2Measure p).prod (genGaussianV2Measure p) (B k)) =
        ∏ i : Fin (n + 1), genGaussianV2Measure p (T (some i, true)) *
          genGaussianV2Measure p (T (some i, false)) := by
      rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp [B]; simp only [i.2, ↓reduceIte, Measure.prod_prod]
    rw [hprod_B, Fintype.prod_prod_type, Fintype.prod_option]
    congr 1
    · exact (Fintype.prod_bool fun y ↦ μ_j (none, y) (T (none, y))).symm
    · exact Finset.prod_congr rfl fun i _ ↦ (Fintype.prod_bool fun y ↦ μ_j (some i, y) (T (some i,
      y))).symm
  have hcoord : iIndepFun (fun (j : ι) (w : ι → ℝ) ↦ w j) (Measure.pi μ_j) :=
    ProbabilityTheory.iIndepFun_pi (μ := μ_j) fun _ ↦ measurable_id.aemeasurable
  let π_g : Measure (Fin (n + 1) → ℝ) := Measure.pi (fun _ : Fin (n + 1) ↦ genGaussianV2Measure p)
  let projBool (b : Bool) (w : ι → ℝ) : ℝ × (Fin (n + 1) → ℝ) :=
    (w (none, b), fun i ↦ w (some i, b))
  have hprojBool_meas (b : Bool) : Measurable (projBool b) :=
    (measurable_pi_apply _).prodMk (Measurable.of_eval fun i ↦ measurable_pi_apply _)
  have hmap_projBool (b : Bool) : (Measure.pi μ_j).map (projBool b) = unif01.prod π_g := by
    let S₀ : Set ι := {(none, b)}
    let S₁ : Set ι := Set.range (fun i : Fin (n + 1) ↦ (some i, b))
    have hdisj : Disjoint S₀ S₁ := Set.disjoint_singleton_left.mpr (by rintro ⟨i, h⟩; cases h)
    have hm0 : Measurable (fun f : S₀ → ℝ ↦ f ⟨(none, b), rfl⟩) :=
      measurable_pi_apply (⟨(none, b), rfl⟩ : S₀)
    have hm1 : Measurable (fun f : S₁ → ℝ ↦ fun i : Fin (n + 1) ↦ f ⟨(some i, b), ⟨i, rfl⟩⟩) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (⟨(some i, b), ⟨i, rfl⟩⟩ : S₁)
    have hind_s := (hcoord.indepFun_set S₀ S₁ hdisj fun j ↦ measurable_pi_apply j).comp hm0 hm1
    have hprod_s := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_apply _).aemeasurable
      (Measurable.of_eval fun i ↦ measurable_pi_apply _).aemeasurable).mp hind_s
    have h1 : (Measure.pi μ_j).map (fun w : ι → ℝ ↦ w (none, b)) = unif01 := by
      simpa [μ_j, measure_univ] using Measure.pi_map_eval (μ := μ_j) (none, b)
    have h2 : (Measure.pi μ_j).map (fun w : ι → ℝ ↦ fun i : Fin (n + 1) ↦ w (some i, b)) = π_g := by
      have hpre := hcoord.precomp (g := fun i : Fin (n + 1) ↦ (some i, b)) fun i j h ↦ by
        injection h with h'; exact Option.some.inj h'
      rw [hpre.map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply _).aemeasurable)]
      congr 1; funext i; simpa [μ_j, measure_univ] using Measure.pi_map_eval (μ := μ_j) (some i, b)
    exact hprod_s.trans (by rw [h1, h2])
  have hdisjT : Disjoint {j : ι | j.2 = true} {j : ι | j.2 = false} :=
    Set.disjoint_left.mpr fun j h1 h2 ↦ by simp_all
  have hmT (b : Bool) : Measurable
      (fun f : {j : ι | j.2 = b} → ℝ ↦ (f ⟨(none, b), rfl⟩, fun i ↦ f ⟨(some i, b), rfl⟩)) :=
    (measurable_pi_apply (⟨(none, b), rfl⟩ : {j : ι | j.2 = b})).prodMk
      (Measurable.of_eval fun i ↦ measurable_pi_apply (⟨(some i, b), rfl⟩ : {j : ι | j.2 = b}))
  have hindT := (hcoord.indepFun_set _ _ hdisjT fun j ↦ measurable_pi_apply j).comp (hmT true)
    (hmT false)
  have hΨ_pi : (Measure.pi μ_j).map (fun w : ι → ℝ ↦ (projBool true w, projBool false w)) =
      (unif01.prod π_g).prod (unif01.prod π_g) := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (hprojBool_meas true).aemeasurable (hprojBool_meas false).aemeasurable).mp hindT,
      hmap_projBool true, hmap_projBool false]
  let e := (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm
  have he : Measurable e := WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)
  let Φ : (ℝ × (Fin (n + 1) → ℝ)) × (ℝ × (Fin (n + 1) → ℝ)) →
      (ℝ × EuclideanSpace ℝ (Fin (n + 1))) × (ℝ × EuclideanSpace ℝ (Fin (n + 1))) :=
    Prod.map (Prod.map id e) (Prod.map id e)
  have hΦ : Measurable Φ := (measurable_id.prodMap he).prodMap (measurable_id.prodMap he)
  have hcomp : (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦
      ((ω.1.1, gpV2VecFst n ω), (ω.1.2, gpV2VecSnd n ω))) =
      Φ ∘ ((fun w : ι → ℝ ↦ (projBool true w, projBool false w)) ∘ (fun ω (j : ι) ↦ ξ j ω)) := by
    ext ω <;> simp [gpV2VecFst_def, gpV2VecSnd_def, Φ, projBool, ξ, e]
  rw [hcomp, ← Measure.map_map hΦ
      ((hprojBool_meas true).prodMk (hprojBool_meas false) |>.comp (Measurable.of_eval hξ_meas)),
    ← Measure.map_map ((hprojBool_meas true).prodMk (hprojBool_meas false))
      (Measurable.of_eval hξ_meas),
    hpi_eq, hΨ_pi]
  dsimp only [Φ]
  rw [← Measure.map_prod_map _ _ (measurable_id.prodMap he) (measurable_id.prodMap he),
    ← Measure.map_prod_map _ _ measurable_id he, Measure.map_id, genGaussianV2VecMeasure]

private lemma lpLDPMeasure5_map_gpV2VecPair {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    (lpLDPMeasure5 p).map (fun ω ↦ (gpV2VecFst n ω, gpV2VecSnd n ω)) =
      (genGaussianV2VecMeasure p (n + 1)).prod (genGaussianV2VecMeasure p (n + 1)) := by
  have : IsProbabilityMeasure (genGaussianV2VecMeasure p (n + 1)) :=
    isProbabilityMeasure_genGaussianV2VecMeasure hp (n + 1)
  have hpair_meas : Measurable (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦
      ((ω.1.1, gpV2VecFst n ω), (ω.1.2, gpV2VecSnd n ω))) :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_gpV2VecFst n)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_gpV2VecSnd n))
  rw [show (fun ω ↦ (gpV2VecFst n ω, gpV2VecSnd n ω)) =
      Prod.map (Prod.snd : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → _) Prod.snd ∘
        (fun ω ↦ ((ω.1.1, gpV2VecFst n ω), (ω.1.2, gpV2VecSnd n ω))) from rfl,
    ← Measure.map_map (measurable_snd.prodMap measurable_snd) hpair_meas,
    lpLDPMeasure5_indep_blocks hp n, ← Measure.map_prod_map _ _ measurable_snd measurable_snd]
  simp [Measure.map_snd_prod]

private lemma lpLDPMeasure5_map_radialProj_pair {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    (lpLDPMeasure5 p).map (fun ω ↦ (radialProj p (gpV2VecFst n ω),
        radialProj p (gpV2VecSnd n ω))) =
      (coneMeasure p (n + 1)).prod (coneMeasure p (n + 1)) := by
  have : IsProbabilityMeasure (genGaussianV2VecMeasure p (n + 1)) :=
    isProbabilityMeasure_genGaussianV2VecMeasure hp (n + 1)
  have hproj_meas := measurable_radialProj p (n + 1)
  rw [show (fun ω ↦ (radialProj p (gpV2VecFst n ω), radialProj p (gpV2VecSnd n ω))) =
      Prod.map (radialProj p) (radialProj p) ∘ (fun ω ↦ (gpV2VecFst n ω, gpV2VecSnd n ω)) from rfl,
    ← Measure.map_map (hproj_meas.prodMap hproj_meas)
      ((measurable_gpV2VecFst n).prodMk (measurable_gpV2VecSnd n)),
    lpLDPMeasure5_map_gpV2VecPair hp n, ← Measure.map_prod_map _ _ hproj_meas hproj_meas,
    genGaussianV2VecMeasure_map_radialProj hp (Nat.succ_pos n)]

private lemma lpLDPMeasure5_map_ball_pair {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    (lpLDPMeasure5 p).map (fun ω ↦
        ((ω.1.1 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (gpV2VecFst n ω),
         (ω.1.2 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (gpV2VecSnd n ω))) =
      (lpBallUniformMeasure p (n + 1)).prod (lpBallUniformMeasure p (n + 1)) := by
  have : IsProbabilityMeasure (genGaussianV2VecMeasure p (n + 1)) :=
    isProbabilityMeasure_genGaussianV2VecMeasure hp (n + 1)
  have : IsProbabilityMeasure unif01 :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  let sz : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun q ↦ (q.1 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p q.2
  have hsz : Measurable sz :=
    (measurable_fst.pow_const _).smul ((measurable_radialProj p (n + 1)).comp measurable_snd)
  have hpair : Measurable (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦
      ((ω.1.1, gpV2VecFst n ω), (ω.1.2, gpV2VecSnd n ω))) :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_gpV2VecFst n)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_gpV2VecSnd n))
  rw [show (fun ω ↦ ((ω.1.1 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (gpV2VecFst n ω),
      (ω.1.2 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (gpV2VecSnd n ω))) = Prod.map sz sz ∘
      (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ ((ω.1.1, gpV2VecFst n ω), (ω.1.2, gpV2VecSnd n ω)))
      from rfl,
    ← Measure.map_map (hsz.prodMap hsz) hpair, lpLDPMeasure5_indep_blocks hp n,
    ← Measure.map_prod_map _ _ hsz hsz]
  dsimp only [sz]
  have hsz_eq := unif_prod_genGaussianV2VecMeasure_map_ball hp (Nat.succ_pos n)
  push_cast at hsz_eq
  rw [hsz_eq]

/-! ### 3. Shared Distance Representation and Subspace Contraction Helpers -/

private lemma lpQuadForm_nonneg {p : ℝ} {v : EuclideanSpace ℝ (Fin 5)} (hv : v ∈ lpEffectiveSet5)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ r ^ 2 * v 0 * (v 3) ^ (-(2 / p)) + s ^ 2 * v 1 * (v 4) ^ (-(2 / p)) -
      2 * r * s * v 2 * (v 3 * v 4) ^ (-(1 / p)) := by
  rcases hv with ⟨hv0, hv1, hv2, hv3, hv4⟩
  let x : ℝ := r * Real.sqrt (v 0) * (v 3) ^ (-(1 / p))
  let y : ℝ := s * Real.sqrt (v 1) * (v 4) ^ (-(1 / p))
  have hx2 : x ^ 2 = r ^ 2 * v 0 * (v 3) ^ (-(2 / p)) := by
    have hrpow : ((v 3) ^ (-(1 / p))) ^ 2 = (v 3) ^ (-(2 / p)) := by
      rw [← Real.rpow_natCast ((v 3) ^ (-(1 / p))) 2, ← Real.rpow_mul hv3.le]
      congr 1; push_cast; ring
    dsimp only [x]; rw [mul_pow, mul_pow, Real.sq_sqrt hv0, hrpow]
  have hy2 : y ^ 2 = s ^ 2 * v 1 * (v 4) ^ (-(2 / p)) := by
    have hrpow : ((v 4) ^ (-(1 / p))) ^ 2 = (v 4) ^ (-(2 / p)) := by
      rw [← Real.rpow_natCast ((v 4) ^ (-(1 / p))) 2, ← Real.rpow_mul hv4.le]
      congr 1; push_cast; ring
    dsimp only [y]; rw [mul_pow, mul_pow, Real.sq_sqrt hv1, hrpow]
  have hxy : x * y = r * s * Real.sqrt (v 0 * v 1) * (v 3 * v 4) ^ (-(1 / p)) := by
    have hmul_rp : (v 3) ^ (-(1 / p)) * (v 4) ^ (-(1 / p)) = (v 3 * v 4) ^ (-(1 / p)) :=
      (Real.mul_rpow hv3.le hv4.le).symm
    dsimp only [x, y]
    rw [show r * Real.sqrt (v 0) * (v 3) ^ (-(1 / p)) *
        (s * Real.sqrt (v 1) * (v 4) ^ (-(1 / p))) =
      r * s * (Real.sqrt (v 0) * Real.sqrt (v 1)) *
        ((v 3) ^ (-(1 / p)) * (v 4) ^ (-(1 / p))) by ring,
      ← Real.sqrt_mul hv0, hmul_rp]
  have hv2_le : v 2 ≤ Real.sqrt (v 0 * v 1) := Real.le_sqrt_of_sq_le hv2
  have hcross : 2 * r * s * v 2 * (v 3 * v 4) ^ (-(1 / p)) ≤ 2 * x * y := by
    rw [show 2 * x * y = 2 * (x * y) by ring, hxy,
      show 2 * (r * s * Real.sqrt (v 0 * v 1) * (v 3 * v 4) ^ (-(1 / p))) =
        2 * r * s * Real.sqrt (v 0 * v 1) * (v 3 * v 4) ^ (-(1 / p)) by ring]
    have hcoeff : 0 ≤ 2 * r * s * (v 3 * v 4) ^ (-(1 / p)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr) hs)
        (Real.rpow_nonneg (mul_pos hv3 hv4).le _)
    have hle := mul_le_mul_of_nonneg_left hv2_le hcoeff
    linarith
  nlinarith [sq_nonneg (x - y)]

private lemma lpSampleMean5_apply (p : ℝ) (n : ℕ) (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) (i : Fin 5) :
    lpSampleMean5 p n ω i =
      (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (lpPairVec5 p (ω.2 k)) i := by
  rw [lpSampleMean5_def, PiLp.smul_apply, smul_eq_mul]
  congr 1
  induction Finset.range (n + 1) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma normDist_scaled_radialProj_eq {p : ℝ} (hp : 0 < p) (n : ℕ)
    {ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)} (h01 : (ω.2 0).1 ≠ 0) (h02 : (ω.2 0).2 ≠ 0)
    {r s : ℝ} (_hr : 0 ≤ r) (_hs : 0 ≤ s) :
    let S := lpSampleMean5 p n ω
    S ∈ lpEffectiveSet5 ∧
      normDist p (n + 1) (r • radialProj p (gpV2VecFst n ω))
          (s • radialProj p (gpV2VecSnd n ω)) =
        Real.sqrt (r ^ 2 * S 0 * (S 3) ^ (-(2 / p)) + s ^ 2 * S 1 * (S 4) ^ (-(2 / p)) -
          2 * r * s * S 2 * (S 3 * S 4) ^ (-(1 / p))) := by
  intro S
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv_pos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hv0 : S 0 = (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), (gpV2VecFst n ω i) ^ 2 := by
    rw [lpSampleMean5_apply, ← Fin.sum_univ_eq_sum_range]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [gpV2VecFst_def, sq_abs]
  have hv1 : S 1 = (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), (gpV2VecSnd n ω i) ^ 2 := by
    rw [lpSampleMean5_apply, ← Fin.sum_univ_eq_sum_range]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [gpV2VecSnd_def, sq_abs]
  have hv2 : S 2 = (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), gpV2VecFst n ω i * gpV2VecSnd n ω i := by
    rw [lpSampleMean5_apply, ← Fin.sum_univ_eq_sum_range]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [gpV2VecFst_def, gpV2VecSnd_def]
  have hv3 : S 3 = (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), |gpV2VecFst n ω i| ^ p := by
    rw [lpSampleMean5_apply, ← Fin.sum_univ_eq_sum_range]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [gpV2VecFst_def]
  have hv4 : S 4 = (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), |gpV2VecSnd n ω i| ^ p := by
    rw [lpSampleMean5_apply, ← Fin.sum_univ_eq_sum_range]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [gpV2VecSnd_def]
  have hS3_pos : 0 < S 3 := hv3 ▸ mul_pos hinv_pos
    ((Real.rpow_pos_of_pos (abs_pos.mpr h01) p).trans_le (by
      simpa [gpV2VecFst_def] using Finset.single_le_sum
        (f := fun i : Fin (n + 1) ↦ |gpV2VecFst n ω i| ^ p)
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ 0)))
  have hS4_pos : 0 < S 4 := hv4 ▸ mul_pos hinv_pos
    ((Real.rpow_pos_of_pos (abs_pos.mpr h02) p).trans_le (by
      simpa [gpV2VecSnd_def] using Finset.single_le_sum
        (f := fun i : Fin (n + 1) ↦ |gpV2VecSnd n ω i| ^ p)
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ 0)))
  have hmem : S ∈ lpEffectiveSet5 := by
    refine ⟨hv0 ▸ mul_nonneg hinv_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      hv1 ▸ mul_nonneg hinv_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ?_, hS3_pos, hS4_pos⟩
    rw [hv0, hv1, hv2, mul_pow, show ((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), gpV2VecFst n ω i ^ 2) *
        ((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), gpV2VecSnd n ω i ^ 2) =
      ((n + 1 : ℝ)⁻¹) ^ 2 * ((∑ i : Fin (n + 1), gpV2VecFst n ω i ^ 2) *
        (∑ i : Fin (n + 1), gpV2VecSnd n ω i ^ 2)) by ring]
    exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)
  refine ⟨hmem, ?_⟩
  have hsum0 : ∑ i : Fin (n + 1), (gpV2VecFst n ω i) ^ 2 = (n + 1 : ℝ) * S 0 := by
    rw [hv0, mul_inv_cancel_left₀ hn_pos.ne']
  have hsum1 : ∑ i : Fin (n + 1), (gpV2VecSnd n ω i) ^ 2 = (n + 1 : ℝ) * S 1 := by
    rw [hv1, mul_inv_cancel_left₀ hn_pos.ne']
  have hsum2 : ∑ i : Fin (n + 1), gpV2VecFst n ω i * gpV2VecSnd n ω i = (n + 1 : ℝ) * S 2 := by
    rw [hv2, mul_inv_cancel_left₀ hn_pos.ne']
  have hinv_n1 : (lpNorm p (gpV2VecFst n ω))⁻¹ =
      (n + 1 : ℝ) ^ (-(1 / p)) * (S 3) ^ (-(1 / p)) := by
    rw [lpNorm_def hp, show ∑ i : Fin (n + 1), |gpV2VecFst n ω i| ^ p = (n + 1 : ℝ) * S 3 by
      rw [hv3, mul_inv_cancel_left₀ hn_pos.ne'], ← Real.rpow_neg_one,
      ← Real.rpow_mul (mul_pos hn_pos hS3_pos).le, mul_neg_one, Real.mul_rpow hn_pos.le hS3_pos.le]
  have hinv_n2 : (lpNorm p (gpV2VecSnd n ω))⁻¹ =
      (n + 1 : ℝ) ^ (-(1 / p)) * (S 4) ^ (-(1 / p)) := by
    rw [lpNorm_def hp, show ∑ i : Fin (n + 1), |gpV2VecSnd n ω i| ^ p = (n + 1 : ℝ) * S 4 by
      rw [hv4, mul_inv_cancel_left₀ hn_pos.ne'], ← Real.rpow_neg_one,
      ← Real.rpow_mul (mul_pos hn_pos hS4_pos).le, mul_neg_one, Real.mul_rpow hn_pos.le hS4_pos.le]
  let a : ℝ := r * (lpNorm p (gpV2VecFst n ω))⁻¹
  let b : ℝ := s * (lpNorm p (gpV2VecSnd n ω))⁻¹
  have hdist_sq :
      (normDist p (n + 1) (r • radialProj p (gpV2VecFst n ω))
          (s • radialProj p (gpV2VecSnd n ω))) ^ 2 =
        r ^ 2 * S 0 * (S 3) ^ (-(2 / p)) + s ^ 2 * S 1 * (S 4) ^ (-(2 / p)) -
          2 * r * s * S 2 * (S 3 * S 4) ^ (-(1 / p)) := by
    have hsmul_eq :
        r • radialProj p (gpV2VecFst n ω) - s • radialProj p (gpV2VecSnd n ω) =
          a • gpV2VecFst n ω - b • gpV2VecSnd n ω := by
      simp only [radialProj_def, smul_smul, a, b]
    have hnorm_sq : ‖a • gpV2VecFst n ω - b • gpV2VecSnd n ω‖ ^ 2 =
        a ^ 2 * ((n + 1 : ℝ) * S 0) + b ^ 2 * ((n + 1 : ℝ) * S 1) -
          2 * a * b * ((n + 1 : ℝ) * S 2) := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hterm (i : Fin (n + 1)) :
          ‖(a • gpV2VecFst n ω - b • gpV2VecSnd n ω) i‖ ^ 2 =
            a ^ 2 * (gpV2VecFst n ω i) ^ 2 + b ^ 2 * (gpV2VecSnd n ω i) ^ 2 -
              2 * a * b * (gpV2VecFst n ω i * gpV2VecSnd n ω i) := by
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hsum0, hsum1, hsum2]
    have hrpow_sq {t : ℝ} (ht : 0 ≤ t) (q : ℝ) : (t ^ q) ^ 2 = t ^ (2 * q) := by
      rw [← Real.rpow_natCast (t ^ q) 2, ← Real.rpow_mul ht]; congr 1; push_cast; ring
    have hexp2 : 2 * -(1 / p) = -(2 / p) := by ring
    have hpre_sq : ((n + 1 : ℝ) ^ (1 / p - 1 / 2)) ^ 2 = (n + 1 : ℝ) ^ (2 / p - 1) := by
      rw [hrpow_sq hn_pos.le]; congr 1; ring
    have ha_sq : a ^ 2 = r ^ 2 * (n + 1 : ℝ) ^ (-(2 / p)) * (S 3) ^ (-(2 / p)) := by
      dsimp only [a]
      rw [hinv_n1, mul_pow, mul_pow, hrpow_sq hn_pos.le, hrpow_sq hS3_pos.le, hexp2]; ring
    have hb_sq : b ^ 2 = s ^ 2 * (n + 1 : ℝ) ^ (-(2 / p)) * (S 4) ^ (-(2 / p)) := by
      dsimp only [b]
      rw [hinv_n2, mul_pow, mul_pow, hrpow_sq hn_pos.le, hrpow_sq hS4_pos.le, hexp2]; ring
    have hpow_cancel :
        (n + 1 : ℝ) ^ (2 / p - 1) * (n + 1 : ℝ) ^ (-(2 / p)) * (n + 1 : ℝ) = 1 := by
      calc (n + 1 : ℝ) ^ (2 / p - 1) * (n + 1 : ℝ) ^ (-(2 / p)) * (n + 1 : ℝ)
          = (n + 1 : ℝ) ^ (2 / p - 1) * (n + 1 : ℝ) ^ (-(2 / p)) *
              (n + 1 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n + 1 : ℝ) ^ (2 / p - 1 + -(2 / p) + 1) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        _ = 1 := by rw [show 2 / p - 1 + -(2 / p) + 1 = (0 : ℝ) by ring, Real.rpow_zero]
    have hpow_cross :
        (n + 1 : ℝ) ^ (2 / p - 1) * ((n + 1 : ℝ) ^ (-(1 / p)) * (n + 1 : ℝ) ^ (-(1 / p))) *
          (n + 1 : ℝ) = 1 := by
      rw [← Real.rpow_add hn_pos, show -(1 / p) + -(1 / p) = -(2 / p) by ring, hpow_cancel]
    have hprod_rp : (S 3) ^ (-(1 / p)) * (S 4) ^ (-(1 / p)) = (S 3 * S 4) ^ (-(1 / p)) :=
      (Real.mul_rpow hS3_pos.le hS4_pos.le).symm
    rw [normDist_def, Nat.cast_add, Nat.cast_one, hsmul_eq, mul_pow, hpre_sq, hnorm_sq]
    have h1 : (n + 1 : ℝ) ^ (2 / p - 1) * (a ^ 2 * ((n + 1 : ℝ) * S 0)) =
        r ^ 2 * S 0 * (S 3) ^ (-(2 / p)) := by
      rw [ha_sq, show (n + 1 : ℝ) ^ (2 / p - 1) *
          (r ^ 2 * (n + 1 : ℝ) ^ (-(2 / p)) * (S 3) ^ (-(2 / p)) * ((n + 1 : ℝ) * S 0)) =
        ((n + 1 : ℝ) ^ (2 / p - 1) * (n + 1 : ℝ) ^ (-(2 / p)) * (n + 1 : ℝ)) *
          (r ^ 2 * S 0 * (S 3) ^ (-(2 / p))) by ring, hpow_cancel, one_mul]
    have h2 : (n + 1 : ℝ) ^ (2 / p - 1) * (b ^ 2 * ((n + 1 : ℝ) * S 1)) =
        s ^ 2 * S 1 * (S 4) ^ (-(2 / p)) := by
      rw [hb_sq, show (n + 1 : ℝ) ^ (2 / p - 1) *
          (s ^ 2 * (n + 1 : ℝ) ^ (-(2 / p)) * (S 4) ^ (-(2 / p)) * ((n + 1 : ℝ) * S 1)) =
        ((n + 1 : ℝ) ^ (2 / p - 1) * (n + 1 : ℝ) ^ (-(2 / p)) * (n + 1 : ℝ)) *
          (s ^ 2 * S 1 * (S 4) ^ (-(2 / p))) by ring, hpow_cancel, one_mul]
    have h3 : (n + 1 : ℝ) ^ (2 / p - 1) * (2 * a * b * ((n + 1 : ℝ) * S 2)) =
        2 * r * s * S 2 * (S 3 * S 4) ^ (-(1 / p)) := by
      dsimp only [a, b]
      rw [hinv_n1, hinv_n2, show (n + 1 : ℝ) ^ (2 / p - 1) *
          (2 * (r * ((n + 1 : ℝ) ^ (-(1 / p)) * (S 3) ^ (-(1 / p)))) *
            (s * ((n + 1 : ℝ) ^ (-(1 / p)) * (S 4) ^ (-(1 / p)))) * ((n + 1 : ℝ) * S 2)) =
        ((n + 1 : ℝ) ^ (2 / p - 1) * ((n + 1 : ℝ) ^ (-(1 / p)) *
          (n + 1 : ℝ) ^ (-(1 / p))) * (n + 1 : ℝ)) *
          (2 * r * s * S 2 * ((S 3) ^ (-(1 / p)) * (S 4) ^ (-(1 / p)))) by ring,
        hpow_cross, one_mul, hprod_rp]
    rw [mul_sub, mul_add, h1, h2, h3]
  have hnd_nonneg : 0 ≤ normDist p (n + 1) (r • radialProj p (gpV2VecFst n ω))
      (s • radialProj p (gpV2VecSnd n ω)) := by
    rw [normDist_def]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (norm_nonneg _)
  rw [← Real.sqrt_sq hnd_nonneg, hdist_sq]

private lemma comap_subtype_map_eq_map_of_ae {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {X : Ω → E} (hX : Measurable X) {D : Set E}
    (hD : MeasurableSet D) {g : D → ℝ} (hg : Measurable g) {Y : Ω → ℝ}
    (hY : Measurable Y)
    (hae : ∀ᵐ ω ∂P, ∃ h : X ω ∈ D, g ⟨X ω, h⟩ = Y ω) :
    ((P.map X).comap Subtype.val).map g = P.map Y := by
  have hEmb : MeasurableEmbedding (Subtype.val : D → E) := MeasurableEmbedding.subtype_coe hD
  ext E' hE'
  rw [Measure.map_apply hg hE', hEmb.comap_apply,
    Measure.map_apply hX (hEmb.measurableSet_image.mpr (hg hE')), Measure.map_apply hY hE']
  let A := X ⁻¹' (Subtype.val '' (g ⁻¹' E'))
  let B := Y ⁻¹' E'
  have hdiff1 : P (A \ B) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hae)
    rintro ω ⟨hA, hB⟩ ⟨hmem, heq⟩
    rcases hA with ⟨v, hvE, hv_eq⟩
    rw [show v = ⟨X ω, hmem⟩ from Subtype.ext hv_eq, mem_preimage, heq] at hvE
    exact hB hvE
  have hdiff2 : P (B \ A) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hae)
    rintro ω ⟨hB, hA⟩ ⟨hmem, heq⟩
    refine hA ⟨⟨X ω, hmem⟩, ?_, rfl⟩
    rw [mem_preimage, heq]; exact hB
  refine le_antisymm ?_ ?_
  · calc P A ≤ P (B ∪ (A \ B)) := measure_mono fun ω hω ↦ (em (ω ∈ B)).imp id (fun hn' ↦ ⟨hω, hn'⟩)
      _ ≤ P B + P (A \ B) := measure_union_le _ _
      _ = P B := by rw [hdiff1, add_zero]
  · calc P B ≤ P (A ∪ (B \ A)) := measure_mono fun ω hω ↦ (em (ω ∈ A)).imp id (fun hn' ↦ ⟨hω, hn'⟩)
      _ ≤ P A + P (B \ A) := measure_union_le _ _
      _ = P A := by rw [hdiff2, add_zero]

private lemma lpLDPMeasure5_ae_coord_ne_zero {p : ℝ} (hp : 1 ≤ p) :
    (∀ᵐ ω ∂(lpLDPMeasure5 p), (ω.2 0).1 ≠ 0) ∧
      (∀ᵐ ω ∂(lpLDPMeasure5 p), (ω.2 0).2 ≠ 0) := by
  have : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp
  have hae (fstCoord : Bool) : ∀ᵐ ω ∂(lpLDPMeasure5 p),
      (if fstCoord then (ω.2 0).1 else (ω.2 0).2) ≠ 0 := by
    let sel : ℝ × ℝ → ℝ := fun q ↦ if fstCoord then q.1 else q.2
    let proj : (ℝ × ℝ) × (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ sel (ω.2 0)
    have hsel : Measurable sel := by cases fstCoord <;> dsimp [sel] <;> fun_prop
    have hproj : Measurable proj := hsel.comp ((measurable_pi_apply 0).comp measurable_snd)
    have hmap : (lpLDPMeasure5 p).map proj = genGaussianV2Measure p := by
      rw [show proj = sel ∘ (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ ω.2 0) from rfl,
        ← Measure.map_map hsel ((measurable_pi_apply 0).comp measurable_snd),
        lpLDPMeasure5_map_coordPair hp 0]
      cases fstCoord <;> simp [sel, Measure.map_fst_prod, Measure.map_snd_prod]
    rw [ae_iff]; push Not
    rw [show {ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) | proj ω = 0} = proj ⁻¹' {0} from rfl,
      ← Measure.map_apply hproj (measurableSet_singleton 0), hmap,
        genGaussianV2Measure_singleton_zero p]
  have h1 := hae true; have h2 := hae false
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  exact ⟨h1, h2⟩

private lemma measurable_normDist (p : ℝ) (n : ℕ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      normDist p (n + 1) q.1 q.2) := by
  simp_rw [normDist_def]
  exact measurable_const.mul (continuous_fst.sub continuous_snd).norm.measurable

/-! ### 4. Boundary Case of Theorem 1.3 (`ThmLDPpgeq2`, Sphere) -/

private def lpBoundaryMap5 (p : ℝ) (v : lpEffectiveSet5) : ℝ :=
  Real.sqrt (v.1 0 * (v.1 3) ^ (-(2 / p)) + v.1 1 * (v.1 4) ^ (-(2 / p)) -
    2 * v.1 2 * (v.1 3 * v.1 4) ^ (-(1 / p)))

private lemma continuous_lpBoundaryMap5 (p : ℝ) : Continuous (lpBoundaryMap5 p) := by
  have hc (i : Fin 5) : Continuous (fun v : lpEffectiveSet5 ↦ v.1 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ) i).comp continuous_subtype_val
  refine Continuous.sqrt (((((hc 0).mul ((hc 3).rpow_const fun v ↦ Or.inl v.2.2.2.2.1.ne')).add
    ((hc 1).mul ((hc 4).rpow_const fun v ↦ Or.inl v.2.2.2.2.2.ne'))).sub
    ((continuous_const.mul (hc 2)).mul
      (((hc 3).mul (hc 4)).rpow_const fun v ↦
        Or.inl (mul_pos v.2.2.2.2.1 v.2.2.2.2.2).ne'))))

private lemma contractedRate_lpBoundaryMap5_eq (p : ℝ) :
    contractedRate (lpBoundaryMap5 p)
        (fun v : lpEffectiveSet5 ↦ ProbabilityTheory.mvCramerRate (lpJointLaw5 p) v.1) =
      lpBoundaryRate5 p := by
  ext z
  have hrate : lpBoundaryRate5 p z =
      if 0 ≤ z then
        ⨅ (v : EuclideanSpace ℝ (Fin 5)) (_ : v ∈ lpEffectiveSet5)
          (_ : v 0 * (v 3) ^ (-(2 / p)) + v 1 * (v 4) ^ (-(2 / p)) -
            2 * v 2 * (v 3 * v 4) ^ (-(1 / p)) = z ^ 2),
          ProbabilityTheory.mvCramerRate (lpJointLaw5 p) v
      else ∞ := rfl
  rw [contractedRate_apply, hrate]
  split_ifs with hz
  · refine le_antisymm ?_ ?_
    · refine le_iInf fun v ↦ le_iInf fun hv ↦ le_iInf fun hvz ↦ ?_
      refine iInf_le_of_le (⟨v, hv⟩ : lpEffectiveSet5) (iInf_le _ ?_)
      simp only [Set.mem_preimage, Set.mem_singleton_iff, lpBoundaryMap5]
      rw [hvz, Real.sqrt_sq hz]
    · refine le_iInf fun v ↦ le_iInf fun hvz ↦ ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hvz
      have hsq : v.1 0 * (v.1 3) ^ (-(2 / p)) + v.1 1 * (v.1 4) ^ (-(2 / p)) -
          2 * v.1 2 * (v.1 3 * v.1 4) ^ (-(1 / p)) = z ^ 2 := by
        have hnn := lpQuadForm_nonneg (p := p) v.2 zero_le_one zero_le_one
        simp only [one_pow, one_mul, mul_one] at hnn
        rw [← hvz, lpBoundaryMap5, Real.sq_sqrt hnn]
      exact iInf_le_of_le v.1 (iInf_le_of_le v.2 (iInf_le _ hsq))
  · refine eq_top_iff.mpr (le_iInf fun v ↦ le_iInf fun hvz ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hvz
    exact absurd (hvz ▸ Real.sqrt_nonneg _) hz

private theorem ldp_lpSphere_dist_and_goodRate {p : ℝ} (hp : 2 ≤ p) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ ((coneMeasure p (n + 1)).prod (coneMeasure p (n + 1))).map
          (fun q ↦ normDist p (n + 1) q.1 q.2))
        (lpBoundaryRate5 p) ∧
      IsGoodRateFunction (lpBoundaryRate5 p) := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨hldp_sub, hgood_sub⟩ := hasLDP_lpJoint5_subspace hp
  have hcontr := ldp_contraction_principle hldp_sub hgood_sub (continuous_lpBoundaryMap5 p)
  rw [contractedRate_lpBoundaryMap5_eq p] at hcontr
  have hproj_pair_meas (n : ℕ) : Measurable (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦
      (radialProj p (gpV2VecFst n ω), radialProj p (gpV2VecSnd n ω))) :=
    ((measurable_radialProj p (n + 1)).comp (measurable_gpV2VecFst n)).prodMk
      ((measurable_radialProj p (n + 1)).comp (measurable_gpV2VecSnd n))
  have hae_sphere (n : ℕ) : ∀ᵐ ω ∂(lpLDPMeasure5 p),
      ∃ h : lpSampleMean5 p n ω ∈ lpEffectiveSet5,
        lpBoundaryMap5 p ⟨lpSampleMean5 p n ω, h⟩ =
          normDist p (n + 1) (radialProj p (gpV2VecFst n ω))
            (radialProj p (gpV2VecSnd n ω)) := by
    obtain ⟨h1, h2⟩ := lpLDPMeasure5_ae_coord_ne_zero hp1
    filter_upwards [h1, h2] with ω h01 h02
    obtain ⟨hmem, heq⟩ := normDist_scaled_radialProj_eq hp0 n h01 h02 zero_le_one zero_le_one
    refine ⟨hmem, ?_⟩
    simp only [one_pow, one_mul, mul_one, lpBoundaryMap5] at heq ⊢
    simpa only [one_smul] using heq.symm
  have hmap_eq : (fun n : ℕ ↦
      (((lpLDPMeasure5 p).map (lpSampleMean5 p n)).comap Subtype.val).map
        (lpBoundaryMap5 p)) =
      (fun n : ℕ ↦ ((coneMeasure p (n + 1)).prod (coneMeasure p (n + 1))).map
        (fun q ↦ normDist p (n + 1) q.1 q.2)) := by
    funext n
    rw [comap_subtype_map_eq_map_of_ae (measurable_lpSampleMean5 p n)
      measurableSet_lpEffectiveSet5 (continuous_lpBoundaryMap5 p).measurable
      ((measurable_normDist p n).comp (hproj_pair_meas n)) (hae_sphere n),
      ← Measure.map_map (measurable_normDist p n) (hproj_pair_meas n),
      lpLDPMeasure5_map_radialProj_pair hp1 n]
  rwa [hmap_eq] at hcontr

/-- **Goodness of the boundary $l_p^n$-sphere distance rate function** (`20261026_distance.tex`,
Theorem `ThmLDPpgeq2`, lines 252–268): `lpBoundaryRate5 p` is lower semicontinuous with compact
sublevel sets for every $p \ge 2$. -/
theorem isGoodRateFunction_lpBoundaryRate5 {p : ℝ} (hp : 2 ≤ p) :
    IsGoodRateFunction (lpBoundaryRate5 p) :=
  (ldp_lpSphere_dist_and_goodRate hp).2

/-- **Boundary case of Theorem 1.3** (`20261026_distance.tex`, Theorem `ThmLDPpgeq2`, lines
257–268, and Section 5.1, lines 1185–1211): for $2 \le p < \infty$, the normalized Euclidean
distances between two independent cone-random points on $\partial B_p^{n+1}$ satisfy an LDP on
$\mathbb{R}$ with speed $n + 1$ and good rate function `lpBoundaryRate5 p`. -/
theorem hasLDP_lpSphere_dist {p : ℝ} (hp : 2 ≤ p) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ ((coneMeasure p (n + 1)).prod (coneMeasure p (n + 1))).map
        (fun q ↦ normDist p (n + 1) q.1 q.2))
      (lpBoundaryRate5 p) :=
  (ldp_lpSphere_dist_and_goodRate hp).1

/-! ### 5. Solid-Ball Case of Theorem 1.3 (`ThmLDPpgeq2`, Ball) -/

private def lpBallDomain5 : Set (EuclideanSpace ℝ (Fin 5) × (ℝ × ℝ)) :=
  {q | q.1 ∈ lpEffectiveSet5 ∧ 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 1}

private lemma measurableSet_lpBallDomain5 : MeasurableSet lpBallDomain5 := by
  have h1 : MeasurableSet {q : EuclideanSpace ℝ (Fin 5) × (ℝ × ℝ) | q.1 ∈ lpEffectiveSet5} :=
    measurable_fst measurableSet_lpEffectiveSet5
  have h2 : MeasurableSet {q : EuclideanSpace ℝ (Fin 5) × (ℝ × ℝ) | 0 ≤ q.2.1 ∧ q.2.1 ≤ 1} :=
    (measurable_fst.comp measurable_snd) measurableSet_Icc
  have h3 : MeasurableSet {q : EuclideanSpace ℝ (Fin 5) × (ℝ × ℝ) | 0 ≤ q.2.2 ∧ q.2.2 ≤ 1} :=
    (measurable_snd.comp measurable_snd) measurableSet_Icc
  have heq : lpBallDomain5 =
      {q : EuclideanSpace ℝ (Fin 5) × (ℝ × ℝ) | q.1 ∈ lpEffectiveSet5} ∩
        ({q | 0 ≤ q.2.1 ∧ q.2.1 ≤ 1} ∩ {q | 0 ≤ q.2.2 ∧ q.2.2 ≤ 1}) := by
    ext q; simp only [lpBallDomain5, mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [heq]; exact h1.inter (h2.inter h3)

private def lpBallMap5 (p : ℝ) (q : lpBallDomain5) : ℝ :=
  Real.sqrt (q.1.2.1 ^ 2 * q.1.1 0 * (q.1.1 3) ^ (-(2 / p)) +
    q.1.2.2 ^ 2 * q.1.1 1 * (q.1.1 4) ^ (-(2 / p)) -
    2 * q.1.2.1 * q.1.2.2 * q.1.1 2 * (q.1.1 3 * q.1.1 4) ^ (-(1 / p)))

private lemma continuous_lpBallMap5 (p : ℝ) : Continuous (lpBallMap5 p) := by
  have hc (i : Fin 5) : Continuous (fun q : lpBallDomain5 ↦ q.1.1 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ) i).comp
      (continuous_fst.comp continuous_subtype_val)
  have hr : Continuous (fun q : lpBallDomain5 ↦ q.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have hs : Continuous (fun q : lpBallDomain5 ↦ q.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  refine Continuous.sqrt ((((((hr.pow 2).mul (hc 0)).mul
    ((hc 3).rpow_const fun q ↦ Or.inl q.2.1.2.2.2.1.ne')).add
    (((hs.pow 2).mul (hc 1)).mul
      ((hc 4).rpow_const fun q ↦ Or.inl q.2.1.2.2.2.2.ne'))).sub
    (((((continuous_const.mul hr).mul hs).mul (hc 2)).mul
      (((hc 3).mul (hc 4)).rpow_const fun q ↦
        Or.inl (mul_pos q.2.1.2.2.2.1 q.2.1.2.2.2.2).ne')))))

private lemma contractedRate_lpBallMap5_eq (p : ℝ) :
    contractedRate (lpBallMap5 p)
        (fun q : lpBallDomain5 ↦
          ProbabilityTheory.mvCramerRate (lpJointLaw5 p) q.1.1 +
            (radialPowerRate q.1.2.1 + radialPowerRate q.1.2.2)) =
      lpBallRate5 p := by
  ext z
  have hrate : lpBallRate5 p z =
      if 0 ≤ z then
        ⨅ (v : EuclideanSpace ℝ (Fin 5)) (_ : v ∈ lpEffectiveSet5)
          (r : ℝ) (_ : 0 < r) (_ : r ≤ 1) (s : ℝ) (_ : 0 < s) (_ : s ≤ 1)
          (_ : r ^ 2 * v 0 * (v 3) ^ (-(2 / p)) + s ^ 2 * v 1 * (v 4) ^ (-(2 / p)) -
            2 * r * s * v 2 * (v 3 * v 4) ^ (-(1 / p)) = z ^ 2),
          ProbabilityTheory.mvCramerRate (lpJointLaw5 p) v +
            ENNReal.ofReal (-Real.log r) + ENNReal.ofReal (-Real.log s)
      else ∞ := rfl
  rw [contractedRate_apply, hrate]
  split_ifs with hz
  · refine le_antisymm ?_ ?_
    · refine le_iInf fun v ↦ le_iInf fun hv ↦ le_iInf fun r ↦ le_iInf fun hr0 ↦
        le_iInf fun hr1 ↦ le_iInf fun s ↦ le_iInf fun hs0 ↦ le_iInf fun hs1 ↦
        le_iInf fun hzv ↦ ?_
      let q : lpBallDomain5 := ⟨(v, (r, s)), ⟨hv, hr0.le, hr1, hs0.le, hs1⟩⟩
      have hmap : q ∈ lpBallMap5 p ⁻¹' {z} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, lpBallMap5, q]
        rw [hzv, Real.sqrt_sq hz]
      refine le_trans (iInf_le_of_le q (iInf_le _ hmap)) ?_
      simp [q, radialPowerRate_def, hr0, hr1, hs0, hs1, add_assoc]
    · refine le_iInf fun q ↦ le_iInf fun hqz ↦ ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hqz
      rcases eq_or_lt_of_le q.2.2.1 with hr0 | hr0
      · simp [radialPowerRate_def, show ¬ (0 < q.1.2.1 ∧ q.1.2.1 ≤ 1) from fun h ↦ by linarith]
      rcases eq_or_lt_of_le q.2.2.2.2.1 with hs0 | hs0
      · simp [radialPowerRate_def, show ¬ (0 < q.1.2.2 ∧ q.1.2.2 ≤ 1) from fun h ↦ by linarith]
      have hsq : q.1.2.1 ^ 2 * q.1.1 0 * (q.1.1 3) ^ (-(2 / p)) +
          q.1.2.2 ^ 2 * q.1.1 1 * (q.1.1 4) ^ (-(2 / p)) -
          2 * q.1.2.1 * q.1.2.2 * q.1.1 2 * (q.1.1 3 * q.1.1 4) ^ (-(1 / p)) = z ^ 2 := by
        have hnn := lpQuadForm_nonneg (p := p) q.2.1 q.2.2.1 q.2.2.2.2.1
        rw [← hqz, lpBallMap5, Real.sq_sqrt hnn]
      refine le_trans (iInf_le_of_le q.1.1 (iInf_le_of_le q.2.1 (iInf_le_of_le q.1.2.1
        (iInf_le_of_le hr0 (iInf_le_of_le q.2.2.2.1 (iInf_le_of_le q.1.2.2
          (iInf_le_of_le hs0 (iInf_le_of_le q.2.2.2.2.2 (iInf_le _ hsq))))))))) ?_
      simp [radialPowerRate_def, hr0, q.2.2.2.1, hs0, q.2.2.2.2.2, add_assoc]
  · refine eq_top_iff.mpr (le_iInf fun q ↦ le_iInf fun hqz ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hqz
    exact absurd (hqz ▸ Real.sqrt_nonneg _) hz

private lemma ldp_lpBall_joint_prod {p : ℝ} (hp : 2 ≤ p) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ (lpLDPMeasure5 p).map (fun ω ↦
          (lpSampleMean5 p n ω, (ω.1.1 ^ ((n + 1 : ℝ)⁻¹), ω.1.2 ^ ((n + 1 : ℝ)⁻¹)))))
        (fun q : EuclideanSpace ℝ (Fin 5) × (ℝ × ℝ) ↦
          ProbabilityTheory.mvCramerRate (lpJointLaw5 p) q.1 +
            (radialPowerRate q.2.1 + radialPowerRate q.2.2)) ∧
      IsGoodRateFunction (fun q : EuclideanSpace ℝ (Fin 5) × (ℝ × ℝ) ↦
        ProbabilityTheory.mvCramerRate (lpJointLaw5 p) q.1 +
          (radialPowerRate q.2.1 + radialPowerRate q.2.2)) := by
  have hp1 : 1 ≤ p := by linarith
  have : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp1
  have : IsProbabilityMeasure (lpLDPMeasure5 p) := isProbabilityMeasure_lpLDPMeasure5 hp1
  have : IsProbabilityMeasure unif01 :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  let π₁ : (ℝ × ℝ) × (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ ω.1.1
  let π₂ : (ℝ × ℝ) × (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ ω.1.2
  have hπ₁ : Measurable π₁ := measurable_fst.comp measurable_fst
  have hπ₂ : Measurable π₂ := measurable_snd.comp measurable_fst
  let powInv (n : ℕ) : ℝ → ℝ := fun u ↦ u ^ ((n + 1 : ℝ)⁻¹)
  have hpow (n : ℕ) : Measurable (powInv n) := measurable_id.pow_const _
  let R₁ (n : ℕ) : (ℝ × ℝ) × (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ powInv n (π₁ ω)
  let R₂ (n : ℕ) : (ℝ × ℝ) × (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ powInv n (π₂ ω)
  have hR₁_meas (n : ℕ) : Measurable (R₁ n) := (hpow n).comp hπ₁
  have hR₂_meas (n : ℕ) : Measurable (R₂ n) := (hpow n).comp hπ₂
  have hR₁_map : (fun n : ℕ ↦ (lpLDPMeasure5 p).map (R₁ n)) =
      (fun n : ℕ ↦ unif01.map (powInv n)) := funext fun n ↦ by
    have hm : (lpLDPMeasure5 p).map π₁ = unif01 := by
      simpa only [↓reduceIte] using lpLDPMeasure5_map_unifCoord hp1 true
    rw [show R₁ n = powInv n ∘ π₁ from rfl, ← Measure.map_map (hpow n) hπ₁, hm]
  have hR₂_map : (fun n : ℕ ↦ (lpLDPMeasure5 p).map (R₂ n)) =
      (fun n : ℕ ↦ unif01.map (powInv n)) := funext fun n ↦ by
    have hm : (lpLDPMeasure5 p).map π₂ = unif01 := by
      simpa only [Bool.false_eq_true, ↓reduceIte] using lpLDPMeasure5_map_unifCoord hp1 false
    rw [show R₂ n = powInv n ∘ π₂ from rfl, ← Measure.map_map (hpow n) hπ₂, hm]
  have hindepR (n : ℕ) : IndepFun (R₁ n) (R₂ n) (lpLDPMeasure5 p) := by
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (hR₁_meas n).aemeasurable
      (hR₂_meas n).aemeasurable]
    rw [show (fun ω ↦ (R₁ n ω, R₂ n ω)) = Prod.map (powInv n) (powInv n) ∘ Prod.fst from rfl,
      ← Measure.map_map ((hpow n).prodMap (hpow n)) measurable_fst, lpLDPMeasure5_map_fst hp1,
      ← Measure.map_prod_map _ _ (hpow n) (hpow n), congr_fun hR₁_map n, congr_fun hR₂_map n]
  obtain ⟨hldpR, hgoodR⟩ := hasLDP_prod_of_indepFun tendsto_inv_add_one_nnreal
    (fun n ↦ (hR₁_meas n).aemeasurable) (fun n ↦ (hR₂_meas n).aemeasurable) hindepR
    (by rw [hR₁_map]; exact hasLDP_radialPower) isGoodRateFunction_radialPowerRate
    (by rw [hR₂_map]; exact hasLDP_radialPower) isGoodRateFunction_radialPowerRate
  have hindepZ (n : ℕ) :
      IndepFun (lpSampleMean5 p n) (fun ω ↦ (R₁ n ω, R₂ n ω)) (lpLDPMeasure5 p) := by
    let f₂ : (ℕ → ℝ × ℝ) → EuclideanSpace ℝ (Fin 5) := fun w ↦
      ((n + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (n + 1), lpPairVec5 p (w k)
    have hf₁ : Measurable (fun q : ℝ × ℝ ↦ (powInv n q.1, powInv n q.2)) :=
      ((hpow n).comp measurable_fst).prodMk ((hpow n).comp measurable_snd)
    have hf₂ : Measurable f₂ :=
      (Finset.measurable_sum (Finset.range (n + 1))
        (f := fun k (w : ℕ → ℝ × ℝ) ↦ lpPairVec5 p (w k))
        fun k _ ↦ (measurable_lpPairVec5 p).comp (measurable_pi_apply k)).const_smul
          ((n + 1 : ℝ)⁻¹)
    rw [show lpSampleMean5 p n = fun ω ↦ f₂ ω.2 from funext fun ω ↦ lpSampleMean5_def p n ω]
    exact (by rw [lpLDPMeasure5_def]; exact ProbabilityTheory.indepFun_prod hf₁ hf₂ :
      IndepFun (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ (powInv n ω.1.1, powInv n ω.1.2))
        (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ f₂ ω.2) (lpLDPMeasure5 p)).symm
  obtain ⟨hldp5, hgood5⟩ := hasLDP_lpJoint5_sampleMean hp
  exact hasLDP_prod_of_indepFun_proper tendsto_inv_add_one_nnreal
    (fun n ↦ (measurable_lpSampleMean5 p n).aemeasurable)
    (fun n ↦ ((hR₁_meas n).prodMk (hR₂_meas n)).aemeasurable)
    hindepZ hldp5 hgood5 hldpR hgoodR

private lemma lpLDPMeasure5_ae_unif_mem_Ioc {p : ℝ} (hp : 1 ≤ p) :
    (∀ᵐ ω ∂(lpLDPMeasure5 p), ω.1.1 ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂(lpLDPMeasure5 p), ω.1.2 ∈ Set.Ioc (0 : ℝ) 1) := by
  have hae (fstCoord : Bool) : ∀ᵐ ω ∂(lpLDPMeasure5 p),
      (if fstCoord then ω.1.1 else ω.1.2) ∈ Set.Ioc (0 : ℝ) 1 := by
    let proj : (ℝ × ℝ) × (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ if fstCoord then ω.1.1 else ω.1.2
    have hproj : Measurable proj := by cases fstCoord <;> dsimp [proj] <;> fun_prop
    rw [ae_iff, show {ω | ¬ proj ω ∈ Set.Ioc (0 : ℝ) 1} = proj ⁻¹' (Set.Ioc (0 : ℝ) 1)ᶜ from rfl,
      ← Measure.map_apply hproj measurableSet_Ioc.compl, lpLDPMeasure5_map_unifCoord hp fstCoord,
      TauCeti.Probability.uniformMeasure_apply, Set.compl_inter_self, measure_empty, mul_zero]
  have h1 := hae true; have h2 := hae false
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  exact ⟨h1, h2⟩

private lemma measurable_lpBallZ (p : ℝ) (n : ℕ) :
    Measurable (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦
      (lpSampleMean5 p n ω, (ω.1.1 ^ ((n + 1 : ℝ)⁻¹), ω.1.2 ^ ((n + 1 : ℝ)⁻¹)))) :=
  (measurable_lpSampleMean5 p n).prodMk
    (((measurable_fst.comp measurable_fst).pow_const _).prodMk
      ((measurable_snd.comp measurable_fst).pow_const _))

private lemma ldp_lpBall_subspace {p : ℝ} (hp : 2 ≤ p) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ ((lpLDPMeasure5 p).map (fun ω ↦
          (lpSampleMean5 p n ω, (ω.1.1 ^ ((n + 1 : ℝ)⁻¹), ω.1.2 ^ ((n + 1 : ℝ)⁻¹))))).comap
            Subtype.val)
        (fun q : lpBallDomain5 ↦
          ProbabilityTheory.mvCramerRate (lpJointLaw5 p) q.1.1 +
            (radialPowerRate q.1.2.1 + radialPowerRate q.1.2.2)) ∧
      IsGoodRateFunction (fun q : lpBallDomain5 ↦
        ProbabilityTheory.mvCramerRate (lpJointLaw5 p) q.1.1 +
          (radialPowerRate q.1.2.1 + radialPowerRate q.1.2.2)) := by
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨hldp_prod, hgood_prod⟩ := ldp_lpBall_joint_prod hp
  have hae_Z (n : ℕ) : ∀ᵐ ω ∂(lpLDPMeasure5 p),
      (lpSampleMean5 p n ω, (ω.1.1 ^ ((n + 1 : ℝ)⁻¹), ω.1.2 ^ ((n + 1 : ℝ)⁻¹))) ∈
        lpBallDomain5 := by
    obtain ⟨hu1, hu2⟩ := lpLDPMeasure5_ae_unif_mem_Ioc hp1
    filter_upwards [ae_mem_lpEffectiveSet5_sampleMean hp n, hu1, hu2] with ω hE h1 h2
    refine ⟨hE, Real.rpow_nonneg h1.1.le _, Real.rpow_le_one h1.1.le h1.2 (by positivity),
      Real.rpow_nonneg h2.1.le _, Real.rpow_le_one h2.1.le h2.2 (by positivity)⟩
  have hμD (n : ℕ) : ((lpLDPMeasure5 p).map (fun ω ↦
      (lpSampleMean5 p n ω, (ω.1.1 ^ ((n + 1 : ℝ)⁻¹), ω.1.2 ^ ((n + 1 : ℝ)⁻¹)))))
      lpBallDomain5ᶜ = 0 := by
    rw [Measure.map_apply (measurable_lpBallZ p n) measurableSet_lpBallDomain5.compl]
    exact ae_iff.mp (hae_Z n)
  have hID : ∀ q ∉ lpBallDomain5,
      ProbabilityTheory.mvCramerRate (lpJointLaw5 p) q.1 +
        (radialPowerRate q.2.1 + radialPowerRate q.2.2) = ∞ := by
    intro q hq
    simp only [lpBallDomain5, mem_ofPred_eq, not_and_or, not_le] at hq
    rcases hq with h1 | h2 | h3 | h4 | h5
    · rw [mvCramerRate_lpJointLaw5_eq_top_of_notMem hp h1, top_add]
    all_goals (simp only [radialPowerRate_def]; split_ifs <;>
      first | simp only [add_top, top_add] | linarith)
  exact hasLDP_subspace_of_eq_top hldp_prod hgood_prod measurableSet_lpBallDomain5 hμD hID

private theorem ldp_lpBall_dist_and_goodRate {p : ℝ} (hp : 2 ≤ p) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ ((lpBallUniformMeasure p (n + 1)).prod (lpBallUniformMeasure p (n + 1))).map
          (fun q ↦ normDist p (n + 1) q.1 q.2))
        (lpBallRate5 p) ∧
      IsGoodRateFunction (lpBallRate5 p) := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨hldp_sub, hgood_sub⟩ := ldp_lpBall_subspace hp
  have hcontr := ldp_contraction_principle hldp_sub hgood_sub (continuous_lpBallMap5 p)
  rw [contractedRate_lpBallMap5_eq p] at hcontr
  have hball_pair_meas (n : ℕ) : Measurable (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦
      ((ω.1.1 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (gpV2VecFst n ω),
       (ω.1.2 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (gpV2VecSnd n ω))) :=
    (((measurable_fst.comp measurable_fst).pow_const _).smul
      ((measurable_radialProj p (n + 1)).comp (measurable_gpV2VecFst n))).prodMk
      (((measurable_snd.comp measurable_fst).pow_const _).smul
        ((measurable_radialProj p (n + 1)).comp (measurable_gpV2VecSnd n)))
  have hae_ball (n : ℕ) : ∀ᵐ ω ∂(lpLDPMeasure5 p),
      ∃ h : (lpSampleMean5 p n ω, (ω.1.1 ^ ((n + 1 : ℝ)⁻¹), ω.1.2 ^ ((n + 1 : ℝ)⁻¹))) ∈
          lpBallDomain5,
        lpBallMap5 p ⟨_, h⟩ =
          normDist p (n + 1) ((ω.1.1 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (gpV2VecFst n ω))
            ((ω.1.2 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (gpV2VecSnd n ω)) := by
    obtain ⟨h1_ioc, h2_ioc⟩ := lpLDPMeasure5_ae_unif_mem_Ioc hp1
    obtain ⟨h1, h2⟩ := lpLDPMeasure5_ae_coord_ne_zero hp1
    filter_upwards [h1, h2, h1_ioc, h2_ioc] with ω h01 h02 hu1 hu2
    have hr0 : 0 ≤ ω.1.1 ^ ((n + 1 : ℝ)⁻¹) := Real.rpow_nonneg hu1.1.le _
    have hs0 : 0 ≤ ω.1.2 ^ ((n + 1 : ℝ)⁻¹) := Real.rpow_nonneg hu2.1.le _
    obtain ⟨hE, heq⟩ := normDist_scaled_radialProj_eq hp0 n h01 h02 hr0 hs0
    exact ⟨⟨hE, hr0, Real.rpow_le_one hu1.1.le hu1.2 (by positivity), hs0,
      Real.rpow_le_one hu2.1.le hu2.2 (by positivity)⟩, heq.symm⟩
  have hmap_eq : (fun n : ℕ ↦
      (((lpLDPMeasure5 p).map (fun ω ↦
        (lpSampleMean5 p n ω, (ω.1.1 ^ ((n + 1 : ℝ)⁻¹), ω.1.2 ^ ((n + 1 : ℝ)⁻¹))))).comap
          Subtype.val).map (lpBallMap5 p)) =
      (fun n : ℕ ↦ ((lpBallUniformMeasure p (n + 1)).prod
        (lpBallUniformMeasure p (n + 1))).map (fun q ↦ normDist p (n + 1) q.1 q.2)) := by
    funext n
    rw [comap_subtype_map_eq_map_of_ae (measurable_lpBallZ p n) measurableSet_lpBallDomain5
      (continuous_lpBallMap5 p).measurable
      ((measurable_normDist p n).comp (hball_pair_meas n)) (hae_ball n),
      ← Measure.map_map (measurable_normDist p n) (hball_pair_meas n),
      lpLDPMeasure5_map_ball_pair hp1 n]
  rwa [hmap_eq] at hcontr

/-- **Goodness of the solid-$l_p^n$-ball distance rate function** (`20261026_distance.tex`,
Theorem `ThmLDPpgeq2`, lines 270–286): `lpBallRate5 p` is lower semicontinuous with compact
sublevel sets for every $p \ge 2$. -/
theorem isGoodRateFunction_lpBallRate5 {p : ℝ} (hp : 2 ≤ p) :
    IsGoodRateFunction (lpBallRate5 p) :=
  (ldp_lpBall_dist_and_goodRate hp).2

/-- **Solid-ball case of Theorem 1.3** (`20261026_distance.tex`, Theorem `ThmLDPpgeq2`, lines
270–286, and Section 5.1, lines 1215–1277): for $2 \le p < \infty$, the normalized Euclidean
distances between two independent uniform points in $B_p^{n+1}$ satisfy an LDP on $\mathbb{R}$ with
speed $n + 1$ and good rate function `lpBallRate5 p`. -/
theorem hasLDP_lpBall_dist {p : ℝ} (hp : 2 ≤ p) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ ((lpBallUniformMeasure p (n + 1)).prod (lpBallUniformMeasure p (n + 1))).map
        (fun q ↦ normDist p (n + 1) q.1 q.2))
      (lpBallRate5 p) :=
  (ldp_lpBall_dist_and_goodRate hp).1

/-! ### 6. Diameter Bound on $B_p^n$ -/

/-- **Diameter bound on $B_p^n$ for $p \ge 2$**: for any $x, y \in B_p^n$ ($n \ge 1$, $p \ge 2$),
the normalized Euclidean distance satisfies $n^{1/p - 1/2} \|x - y\|_2 \le 2$. -/
theorem normDist_le_two_of_mem_lpBall {p : ℝ} (hp : 2 ≤ p) {n : ℕ} (_hn : 1 ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ lpBall p n) (hy : y ∈ lpBall p n) :
    normDist p n x y ≤ 2 := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr _hn
  have hlp_sub : lpNorm p (x - y) ≤ 2 := by
    have hq : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1
    rw [lpNorm_eq_convex, sub_eq_add_neg]
    calc Convex.lpNorm (ENNReal.ofReal p) (x + -y)
        ≤ Convex.lpNorm (ENNReal.ofReal p) x + Convex.lpNorm (ENNReal.ofReal p) (-y) :=
          Convex.lpNorm_add_le hq x (-y)
      _ = lpNorm p x + lpNorm p y := by
          rw [Convex.lpNorm_neg, lpNorm_eq_convex, lpNorm_eq_convex]
      _ ≤ 1 + 1 := add_le_add ((mem_lpBall_iff hp0).mp hx) ((mem_lpBall_iff hp0).mp hy)
      _ = 2 := by norm_num
  have hl2_le : ‖x - y‖ ≤ (n : ℝ) ^ (1 / 2 - 1 / p) * lpNorm p (x - y) := by
    have hcard := Convex.lpNorm_le_card_rpow_mul (by norm_num : (1 : ℝ) ≤ 2) hp (x - y)
    rwa [ENNReal.ofReal_ofNat, Convex.lpNorm_two_eq, ← lpNorm_eq_convex] at hcard
  rw [normDist_def]
  calc (n : ℝ) ^ (1 / p - 1 / 2) * ‖x - y‖
      ≤ (n : ℝ) ^ (1 / p - 1 / 2) * ((n : ℝ) ^ (1 / 2 - 1 / p) * lpNorm p (x - y)) :=
        mul_le_mul_of_nonneg_left hl2_le (Real.rpow_nonneg hn0.le _)
    _ = lpNorm p (x - y) := by
        rw [← mul_assoc, ← Real.rpow_add hn0,
          show 1 / p - 1 / 2 + (1 / 2 - 1 / p) = 0 by ring, Real.rpow_zero, one_mul]
    _ ≤ 2 := hlp_sub

end Papers.arxiv_2512_24367
