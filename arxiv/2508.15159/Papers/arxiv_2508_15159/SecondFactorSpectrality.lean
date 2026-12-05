module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Ramabadran, Johannes van Vliet,
   "Spectrality of Product Sets with a Perturbed Interval Factor", arXiv:2508.15159,
   https://arxiv.org/abs/2508.15159. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralMeasure.ProductSpectrumProjection
public import Papers.arxiv_2508_15159.NearIntervalOverlap

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Analytic Fourier Transform, Zero-Free Region, and Second-Factor Spectrality

Formalization of Section 3.2 (Lemma 3.2 and Proposition 3.3) of Ramabadran and van Vliet (2025),
establishing spectrality of the second factor $F$ when $E \times F$ is spectral and
$E \subseteq [0, 3/2 - \varepsilon]$ is a $\mathbb{Z}$-tiling near-interval of measure $1$:

1. **Analytic Fourier transform (`hatChar`)**: entire extension of $\widehat{\mathbf{1}_E}(z)$
   (`hatChar_analyticOnNhd`) and Jensen's zero-counting bound (`hatChar_jensen_le`).
2. **Low-frequency nonvanishing (`lemma_3_2`)**: if $E \subseteq [0, 3/2 - \varepsilon]$ tiles
   $\mathbb{R}$ by $\mathbb{Z}$, then $\widehat{\mathbf{1}_E}(\xi) \neq 0$ for all
   $\xi \in [-1/2, 1/2]$.
3. **Second-factor spectrality (`prop_3_3`)**: if $E \times F$ is spectral and $E$ tiles
   $\mathbb{R}$ by $\mathbb{Z}$, then $F$ is spectral, proved by combining product spectrum
   projection with Jensen's bound at radius $N = 32$.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_15159

open Filter Function MeasureTheory Set
open scoped ENNReal Pointwise Real FourierTransform Topology

/-! ### 1. Analytic Fourier Transform and Jensen Bound -/

section AnalyticFourier

/-- Complex-analytic Fourier-Laplace extension of the indicator of `E ⊆ ℝ`:
`hatChar E z = ∫ x in E, exp (-2πi z x) dx`. -/
def hatChar (E : Set ℝ) (z : ℂ) : ℂ :=
  ∫ x in E, Complex.exp (-(2 * Real.pi * Complex.I) * (z * (x : ℂ))) ∂volume

/-- Definitional equality for `hatChar`. -/
theorem hatChar_def (E : Set ℝ) (z : ℂ) :
    hatChar E z =
      ∫ x in E, Complex.exp (-(2 * Real.pi * Complex.I) * (z * (x : ℂ))) ∂volume := by
  rfl

/-- Along the real axis, `hatChar E (ξ : ℂ)` agrees with the `L¹` Fourier transform
`𝓕 (E.indicator 1) ξ`. -/
theorem hatChar_ofReal {E : Set ℝ} (hmeas : MeasurableSet E) (ξ : ℝ) :
    hatChar E (ξ : ℂ) = 𝓕 (E.indicator (fun _ ↦ (1 : ℂ))) ξ := by
  rw [hatChar_def, Real.fourier_real_eq_integral_exp_smul]
  have hind : (fun x : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) •
        E.indicator (fun _ ↦ (1 : ℂ)) x) =
      E.indicator (fun x : ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (x : ℂ)))) := by
    ext x
    by_cases hx : x ∈ E
    · simp only [Set.indicator_of_mem hx, smul_eq_mul, mul_one]
      congr 1; push_cast; ring
    · simp [hx]
  rw [hind, integral_indicator hmeas]

/-- Normalization at the origin: if `volume E = 1`, then `hatChar E 0 = 1`. -/
theorem hatChar_zero {E : Set ℝ} (hvol : volume E = 1) : hatChar E 0 = 1 := by
  rw [hatChar_def]
  simp [Measure.real_def, hvol]

/-- Reflection symmetry along the real axis: `hatChar E (-ξ) = star (hatChar E ξ)`. -/
theorem hatChar_neg_ofReal {E : Set ℝ} (ξ : ℝ) :
    hatChar E (-ξ : ℂ) = star (hatChar E (ξ : ℂ)) := by
  rw [hatChar_def, hatChar_def, Complex.star_def, ← integral_conj]
  congr 1
  ext x
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- For bounded measurable `E ⊆ [0, L]`, `hatChar E` is entire (`AnalyticOnNhd ℂ _ Set.univ`). -/
theorem hatChar_analyticOnNhd {E : Set ℝ} {L : ℝ} (hmeas : MeasurableSet E)
    (hsub : E ⊆ Set.Icc 0 L) : AnalyticOnNhd ℂ (hatChar E) Set.univ := by
  have hE_fin : volume E < ⊤ :=
    (measure_mono hsub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hE_fin⟩
  have hdiff : Differentiable ℂ (hatChar E) := by
    intro z₀
    let F : ℂ → ℝ → ℂ := fun z x ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (z * (x : ℂ)))
    let F' : ℂ → ℝ → ℂ := fun z x ↦ (-(2 * Real.pi * Complex.I) * (x : ℂ)) * F z x
    let C : ℝ := (2 * Real.pi * |L|) * Real.exp (2 * Real.pi * (‖z₀‖ + 1) * |L|)
    have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict E) :=
      Filter.Eventually.of_forall fun z ↦
        (by fun_prop : Continuous (F z)).aestronglyMeasurable
    have hF_int : Integrable (F z₀) (volume.restrict E) :=
      (by fun_prop : Continuous (F z₀)).continuousOn.integrableOn_Icc.mono_set hsub
    have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict E) :=
      (by fun_prop : Continuous (F' z₀)).aestronglyMeasurable
    have h_bound : ∀ᵐ x ∂(volume.restrict E), ∀ z ∈ Metric.ball z₀ 1, ‖F' z x‖ ≤ C := by
      filter_upwards [ae_restrict_mem hmeas] with x hx z hz
      have hxI := hsub hx
      have hx_le : |x| ≤ |L| := by
        rw [abs_of_nonneg hxI.1]
        exact hxI.2.trans (le_abs_self L)
      have hz_le : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have h1 : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ ‖z₀‖ + 1 := by linarith
      have hre_le : (-(2 * Real.pi * Complex.I) * (z * (x : ℂ))).re ≤
          2 * Real.pi * (‖z₀‖ + 1) * |L| := by
        have hre_eq : (-(2 * Real.pi * Complex.I) * (z * (x : ℂ))).re =
            2 * Real.pi * z.im * x := by
          simp [Complex.mul_re, Complex.mul_im]
          ring
        rw [hre_eq]
        calc 2 * Real.pi * z.im * x
            ≤ |2 * Real.pi * z.im * x| := le_abs_self _
          _ = (2 * Real.pi) * |z.im| * |x| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ (2 * Real.pi) * ‖z‖ * |x| := by
              gcongr
              exact Complex.abs_im_le_norm z
          _ ≤ 2 * Real.pi * (‖z₀‖ + 1) * |L| := by
              gcongr
      have hF_le : ‖F z x‖ ≤ Real.exp (2 * Real.pi * (‖z₀‖ + 1) * |L|) := by
        dsimp only [F]
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr hre_le
      have hcoeff_le : ‖-(2 * Real.pi * Complex.I) * (x : ℂ)‖ ≤ 2 * Real.pi * |L| := by
        simp only [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
          Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        gcongr
      dsimp only [F', C]
      rw [norm_mul]
      exact mul_le_mul hcoeff_le hF_le (norm_nonneg _) (by positivity)
    have h_diff : ∀ᵐ x ∂(volume.restrict E), ∀ z ∈ Metric.ball z₀ 1,
        HasDerivAt (F · x) (F' z x) z :=
      ae_of_all _ fun x z _ ↦ by
        have h1 : HasDerivAt (fun w : ℂ ↦ w * (x : ℂ)) (x : ℂ) z := by
          simpa using (hasDerivAt_id z).mul_const (x : ℂ)
        have h2 : HasDerivAt (fun w : ℂ ↦ -(2 * Real.pi * Complex.I) * (w * (x : ℂ)))
            (-(2 * Real.pi * Complex.I) * (x : ℂ)) z :=
          h1.const_mul (-(2 * Real.pi * Complex.I))
        simpa [F, F', mul_comm] using h2.cexp
    have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound
      (integrable_const C) h_diff).2
    have hfn : (fun z ↦ ∫ x, F z x ∂(volume.restrict E)) = hatChar E := by
      ext z; rfl
    rw [hfn] at hderiv
    exact hderiv.differentiableAt
  exact hdiff.differentiableOn.analyticOnNhd isOpen_univ

private lemma hatChar_circle_log_norm_le {E : Set ℝ} {L R : ℝ} (hL_nn : 0 ≤ L)
    (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1) (hR : 0 < R)
    (θ : ℝ) :
    Real.log ‖hatChar E (circleMap 0 R θ)‖ ≤
      2 * Real.pi * R * L * max (Real.sin θ) 0 := by
  let z : ℂ := circleMap 0 R θ
  let m : ℝ := 2 * Real.pi * R * L * max (Real.sin θ) 0
  have hm_nn : 0 ≤ m := by positivity
  have hz_im : z.im = R * Real.sin θ := by
    simp [z, circleMap, Complex.exp_mul_I, Complex.sin_ofReal_re]
  have hint_le : ∀ x ∈ E,
      ‖Complex.exp (-(2 * Real.pi * Complex.I) * (z * (x : ℂ)))‖ ≤ Real.exp m := fun x hx ↦ by
    have hxI := hsub hx
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (-(2 * Real.pi * Complex.I) * (z * (x : ℂ))).re =
        2 * Real.pi * R * Real.sin θ * x := by
      simp [Complex.mul_re, Complex.mul_im, hz_im]
      ring
    rw [hre]
    rcases le_total (Real.sin θ) 0 with hsin | hsin
    · have hmax : max (Real.sin θ) 0 = 0 := max_eq_right hsin
      have hprod : 2 * Real.pi * R * Real.sin θ * x ≤ 0 := by
        have h1 : 0 ≤ 2 * Real.pi * R * x := by positivity [hxI.1]
        nlinarith
      simpa [m, hmax] using hprod
    · have hmax : max (Real.sin θ) 0 = Real.sin θ := max_eq_left hsin
      have h1 : 0 ≤ 2 * Real.pi * R * Real.sin θ := by positivity
      calc 2 * Real.pi * R * Real.sin θ * x
          ≤ 2 * Real.pi * R * Real.sin θ * L := mul_le_mul_of_nonneg_left hxI.2 h1
        _ = m := by dsimp only [m]; rw [hmax]; ring
  have hint_fn : IntegrableOn (fun x : ℝ ↦
      Complex.exp (-(2 * Real.pi * Complex.I) * (z * (x : ℂ)))) E volume :=
    (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (-(2 * Real.pi * Complex.I) *
        (z * (x : ℂ)))).continuousOn.integrableOn_Icc.mono_set hsub
  have hE_fin : volume E < ⊤ := by rw [hvol]; exact ENNReal.one_lt_top
  have hnorm_le : ‖hatChar E z‖ ≤ Real.exp m := by
    rw [hatChar_def]
    calc ‖∫ x in E, Complex.exp (-(2 * Real.pi * Complex.I) * (z * (x : ℂ))) ∂volume‖
        ≤ ∫ x in E, ‖Complex.exp (-(2 * Real.pi * Complex.I) * (z * (x : ℂ)))‖ ∂volume :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in E, Real.exp m ∂volume := by
          refine setIntegral_mono_on hint_fn.norm (integrableOn_const hE_fin.ne) hmeas
            fun x hx ↦ hint_le x hx
      _ = Real.exp m := by
          simp [Measure.real_def, hvol]
  by_cases h0 : hatChar E z = 0
  · rw [h0, norm_zero, Real.log_zero]
    exact hm_nn
  · have hpos : 0 < ‖hatChar E z‖ := norm_pos_iff.mpr h0
    exact (Real.log_le_log hpos hnorm_le).trans_eq (Real.log_exp m)

/-- **Jensen's zero-counting bound for `hatChar E`**: if `E ⊆ [0, L]` has measure `1` (`0 ≤ L`)
and `Z` is a finite set of zeros of `hatChar E` in `closedBall 0 R` (`R > 0`), then
`∑ u ∈ Z, log (R / ‖u‖) ≤ 2 * L * R`. -/
theorem hatChar_jensen_le {E : Set ℝ} {L : ℝ} (hL_nn : 0 ≤ L) (hmeas : MeasurableSet E)
    (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1) {R : ℝ} (hR : 0 < R) (Z : Finset ℂ)
    (hZ_mem : ∀ u ∈ Z, u ∈ Metric.closedBall (0 : ℂ) R)
    (hZ_zero : ∀ u ∈ Z, hatChar E u = 0) :
    ∑ u ∈ Z, Real.log (R / ‖u‖) ≤ 2 * L * R := by
  have han : AnalyticOnNhd ℂ (hatChar E) Set.univ := hatChar_analyticOnNhd hmeas hsub
  have han_cb : AnalyticOnNhd ℂ (hatChar E) (Metric.closedBall 0 |R|) :=
    han.mono (Set.subset_univ _)
  have h0_ne : hatChar E 0 ≠ 0 := by simp [hatChar_zero hvol]
  have hjensen := han_cb.circleAverage_log_norm h0_ne
  rw [hatChar_zero hvol, norm_one, Real.log_one, add_zero] at hjensen
  let D := MeromorphicOn.divisor (hatChar E) (Metric.closedBall (0 : ℂ) |R|)
  let g : ℂ → ℝ := fun u ↦ (D u : ℝ) * Real.log (R * ‖0 - u‖⁻¹)
  have hg_nn : ∀ u : ℂ, 0 ≤ g u := fun u ↦ by
    dsimp only [g]
    have hD_nn : 0 ≤ D u := MeromorphicOn.AnalyticOnNhd.divisor_nonneg han_cb u
    by_cases hDu : D u = 0
    · simp [hDu]
    · have hu_mem : u ∈ Metric.closedBall (0 : ℂ) |R| := D.supportWithinDomain hDu
      rw [Metric.mem_closedBall, dist_zero_right, abs_of_pos hR] at hu_mem
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hle1 : 1 ≤ R * ‖0 - u‖⁻¹ := by
          rw [zero_sub, norm_neg, ← div_eq_mul_inv]
          exact (one_le_div hu_pos).mpr hu_mem
        exact mul_nonneg (by exact_mod_cast hD_nn) (Real.log_nonneg hle1)
  have hZ_le : ∀ u ∈ Z, Real.log (R / ‖u‖) ≤ g u := fun u hu ↦ by
    have hu_mem : u ∈ Metric.closedBall (0 : ℂ) |R| := by
      rw [abs_of_pos hR]; exact hZ_mem u hu
    have hu0 : u ≠ 0 := fun heq ↦ h0_ne (heq ▸ hZ_zero u hu)
    have hord0 : analyticOrderAt (hatChar E) 0 ≠ ⊤ := by
      rw [(han 0 (Set.mem_univ 0)).analyticOrderAt_eq_zero.mpr h0_ne]
      exact ENat.zero_ne_top
    have hord_ne_top : analyticOrderAt (hatChar E) u ≠ ⊤ :=
      han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 0)
        (Set.mem_univ u) hord0
    have hord_ne_zero : analyticOrderAt (hatChar E) u ≠ 0 :=
      (han u (Set.mem_univ u)).analyticOrderAt_ne_zero.mpr (hZ_zero u hu)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hord_ne_top
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ hord_ne_zero (by rw [← hk, hk0]; rfl)
    have hD_ge : (1 : ℝ) ≤ (D u : ℝ) := by
      have hD_eq : D u = (ENat.map Nat.cast (analyticOrderAt (hatChar E) u)).untop₀ :=
        MeromorphicOn.AnalyticOnNhd.divisor_apply han_cb hu_mem
      have hmap : ENat.map (Nat.cast : ℕ → ℤ) (analyticOrderAt (hatChar E) u) =
          ((k : ℤ) : WithTop ℤ) := by
        rw [← hk]; rfl
      have h1 : (1 : ℤ) ≤ D u := by
        rw [hD_eq, hmap, WithTop.untop₀_coe]
        exact_mod_cast hk_pos
      exact_mod_cast h1
    have hlog_nn : 0 ≤ Real.log (R * ‖0 - u‖⁻¹) := by
      have hu_norm : ‖u‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hZ_mem u hu
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      apply Real.log_nonneg
      rw [zero_sub, norm_neg, ← div_eq_mul_inv]
      exact (one_le_div hu_pos).mpr hu_norm
    have hlog_eq : Real.log (R / ‖u‖) = Real.log (R * ‖0 - u‖⁻¹) := by
      rw [zero_sub, norm_neg, div_eq_mul_inv]
    rw [hlog_eq]
    calc Real.log (R * ‖0 - u‖⁻¹) = 1 * Real.log (R * ‖0 - u‖⁻¹) := (one_mul _).symm
      _ ≤ g u := mul_le_mul_of_nonneg_right hD_ge hlog_nn
  have hS := D.finiteSupport (isCompact_closedBall 0 |R|)
  let T : Finset ℂ := Z ∪ hS.toFinset
  have hg_supp : g.support ⊆ (T : Set ℂ) := fun u hu ↦ by
    rw [Function.mem_support] at hu
    have hDu : D u ≠ 0 := fun h ↦ hu (by simp [g, h])
    exact Finset.mem_coe.mpr (Finset.mem_union_right Z (hS.mem_toFinset.mpr hDu))
  have hsum_le_finsum : ∑ u ∈ Z, Real.log (R / ‖u‖) ≤ ∑ᶠ u, g u := by
    calc ∑ u ∈ Z, Real.log (R / ‖u‖)
        ≤ ∑ u ∈ Z, g u := Finset.sum_le_sum hZ_le
      _ ≤ ∑ u ∈ T, g u :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun u _ _ ↦ hg_nn u
      _ = ∑ᶠ u, g u := (finsum_eq_sum_of_support_subset g hg_supp).symm
  let B : ℝ → ℝ := fun θ ↦ 2 * Real.pi * R * L * max (Real.sin θ) 0
  have hB_cont : Continuous B := by fun_prop
  have hB_int : IntervalIntegrable B volume 0 (2 * Real.pi) := hB_cont.intervalIntegrable _ _
  have hlog_ci : CircleIntegrable (fun z ↦ Real.log ‖hatChar E z‖) 0 R :=
    (han_cb.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖hatChar E (circleMap 0 R θ)‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), B θ := by
    refine intervalIntegral.integral_mono_on (by positivity) hlog_ci hB_int fun θ _ ↦ ?_
    exact hatChar_circle_log_norm_le hL_nn hmeas hsub hvol hR θ
  have hB_split : (∫ θ in (0 : ℝ)..(2 * Real.pi), B θ) =
      (∫ θ in (0 : ℝ)..Real.pi, B θ) + (∫ θ in Real.pi..(2 * Real.pi), B θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hB_cont.intervalIntegrable 0 Real.pi)
      (hB_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hB_first : ∫ θ in (0 : ℝ)..Real.pi, B θ = 4 * Real.pi * R * L := by
    have hcongr : ∫ θ in (0 : ℝ)..Real.pi, B θ =
        ∫ θ in (0 : ℝ)..Real.pi, (2 * Real.pi * R * L) * Real.sin θ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
      dsimp only [B]
      rw [max_eq_left hsin]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
    ring
  have hB_second : ∫ θ in Real.pi..(2 * Real.pi), B θ = 0 := by
    have hcongr : ∫ θ in Real.pi..(2 * Real.pi), B θ =
        ∫ _ in Real.pi..(2 * Real.pi), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hsin : Real.sin θ ≤ 0 := by
        rw [← neg_neg (Real.sin θ), ← Real.sin_sub_pi, neg_nonpos]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])
      dsimp only [B]
      rw [max_eq_right hsin, mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  have havg_le : Real.circleAverage (fun z ↦ Real.log ‖hatChar E z‖) 0 R ≤ 2 * L * R := by
    rw [Real.circleAverage_def, smul_eq_mul]
    calc (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖hatChar E (circleMap 0 R θ)‖
        ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), B θ :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (2 * Real.pi)⁻¹ * (4 * Real.pi * R * L) := by
          rw [hB_split, hB_first, hB_second, add_zero]
      _ = 2 * L * R := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp
          ring
  exact hsum_le_finsum.trans (hjensen ▸ havg_le)

end AnalyticFourier

/-! ### 2. Low-Frequency Nonvanishing (Lemma 3.2) -/

section Lemma32

private lemma one_le_of_subset_Icc {E : Set ℝ} {L : ℝ}
    (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1) : 1 ≤ L := by
  by_contra hlt
  push Not at hlt
  have hle : volume E ≤ volume (Set.Icc 0 L) := measure_mono hsub
  rw [hvol, Real.volume_Icc, sub_zero] at hle
  exact not_lt_of_ge hle (ENNReal.ofReal_lt_one.mpr hlt)

private lemma indicator_nearInterval_decomp_ae {E : Set ℝ} {L ε : ℝ}
    (hL : L = 3 / 2 - ε) (hε : 0 < ε) (hmeas : MeasurableSet E)
    (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1)
    (htile : IsTranslationalTileByReal E (Set.range (Int.cast : ℤ → ℝ))) :
    let F : Set ℝ := {x ∈ Set.Ioo (0 : ℝ) 1 | x + 1 ∈ E}
    (E.indicator (fun _ ↦ (1 : ℂ))) =ᵐ[volume]
      fun x : ℝ ↦ (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) x -
        F.indicator (fun _ ↦ (1 : ℂ)) x + ((1 : ℝ) +ᵥ F).indicator (fun _ ↦ (1 : ℂ)) x := by
  intro F
  have hpos : 0 < volume E := by rw [hvol]; exact zero_lt_one
  have hfin : volume E < ⊤ := by rw [hvol]; exact ENNReal.one_lt_top
  have hcnt : (Set.range (Int.cast : ℤ → ℝ)).Countable := Set.countable_range _
  have htiles := (isTranslationalTileByReal_iff_tilesAtLevelAEReal hmeas hpos hfin hcnt).mp htile
  rw [tilesAtLevelAEReal_iff] at htiles
  have hnull01 : volume ({(0 : ℝ), 1} : Set ℝ) = 0 :=
    Set.Finite.measure_zero (Set.toFinite _) volume
  have hae01 : ∀ᵐ x ∂volume, x ∉ ({(0 : ℝ), 1} : Set ℝ) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hnull01
  filter_upwards [htiles, hae01] with x ⟨hsumm, hsum⟩ hx01
  have hx0 : x ≠ 0 := fun h ↦ hx01 (by simp [h])
  have hx1 : x ≠ 1 := fun h ↦ hx01 (by simp [h])
  by_cases hx_lo : x < 0
  · have hE : x ∉ E := fun h ↦ by linarith [(hsub h).1]
    have hIoo : x ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ by linarith [h.1]
    have hF : x ∉ F := fun h ↦ hIoo h.1
    have h1F : x ∉ (1 : ℝ) +ᵥ F := by
      simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
      intro h; linarith [h.1.1]
    simp [hE, hIoo, hF, h1F]
  · push Not at hx_lo
    by_cases hx_lt1 : x < 1
    · have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx_lo hx0.symm, hx_lt1⟩
      have h1F : x ∉ (1 : ℝ) +ᵥ F := by
        simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
        intro h; linarith [h.1.1]
      let e : ℤ ≃ Set.range (Int.cast : ℤ → ℝ) :=
        Equiv.ofInjective (Int.cast : ℤ → ℝ) Int.cast_injective
      rw [← e.tsum_eq] at hsum
      have hsupp : ∀ k : ℤ, k ∉ ({-1, 0} : Finset ℤ) →
          E.indicator (1 : ℝ → ℝ) (x - (e k).1) = 0 := fun k hk ↦ by
        apply Set.indicator_of_notMem
        intro hmem
        have hmem' : x - (k : ℝ) ∈ E := by simpa [e] using hmem
        have hI := hsub hmem'
        have hk_le : (k : ℝ) ≤ 0 ∨ 1 ≤ (k : ℝ) := by
          have : k ≤ 0 ∨ 1 ≤ k := by omega
          rcases this with h | h <;> [left; right] <;> exact_mod_cast h
        have hne_m1 : k ≠ -1 := fun h ↦ hk (by simp [h])
        have hne_0 : k ≠ 0 := fun h ↦ hk (by simp [h])
        have hcase : k ≤ -2 ∨ 1 ≤ k := by omega
        rcases hcase with hle | hge
        · have hk2 : (k : ℝ) ≤ -2 := by exact_mod_cast hle
          linarith [hI.2, hxIoo.1]
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
          linarith [hI.1, hxIoo.2]
      have hsum_pair : E.indicator (1 : ℝ → ℝ) (x - ((-1 : ℤ) : ℝ)) +
          E.indicator (1 : ℝ → ℝ) (x - ((0 : ℤ) : ℝ)) = 1 := by
        rw [tsum_eq_sum (s := ({-1, 0} : Finset ℤ)) hsupp,
          Finset.sum_pair (by decide : (-1 : ℤ) ≠ 0)] at hsum
        exact hsum
      have hsum_simpl : E.indicator (1 : ℝ → ℝ) (x + 1) + E.indicator (1 : ℝ → ℝ) x = 1 := by
        simpa [sub_neg_eq_add, sub_zero] using hsum_pair
      by_cases hxE : x ∈ E
      · have hx1E : x + 1 ∉ E := by
          intro h
          simp [hxE, h] at hsum_simpl
        have hxF : x ∉ F := fun h ↦ hx1E h.2
        simp [hxE, hxIoo, hxF, h1F]
      · have hx1E : x + 1 ∈ E := by
          by_contra h
          simp [hxE, h] at hsum_simpl
        have hxF : x ∈ F := ⟨hxIoo, hx1E⟩
        simp [hxE, hxIoo, hxF, h1F]
    · push Not at hx_lt1
      have h1lt : 1 < x := lt_of_le_of_ne hx_lt1 hx1.symm
      have hIoo : x ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ by linarith [h.2]
      have hF : x ∉ F := fun h ↦ hIoo h.1
      by_cases hx_lt2 : x < 2
      · have h1F_iff : x ∈ (1 : ℝ) +ᵥ F ↔ x ∈ E := by
          simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
            F, Set.mem_ofPred_eq, Set.mem_Ioo]
          refine ⟨fun ⟨_, hmem⟩ ↦ by simpa using hmem, fun hxE ↦ ⟨⟨by linarith, by linarith⟩, by
            simpa using hxE⟩⟩
        by_cases hxE : x ∈ E
        · have hx1F : x ∈ (1 : ℝ) +ᵥ F := h1F_iff.mpr hxE
          simp [hxE, hIoo, hF, hx1F]
        · have hx1F : x ∉ (1 : ℝ) +ᵥ F := mt h1F_iff.mp hxE
          simp [hxE, hIoo, hF, hx1F]
      · push Not at hx_lt2
        have hE : x ∉ E := fun h ↦ by linarith [(hsub h).2]
        have h1F : x ∉ (1 : ℝ) +ᵥ F := by
          simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
          intro h; linarith [h.1.2]
        simp [hE, hIoo, hF, h1F]

private lemma fourier_Ioo_zero_one {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) ξ =
      (Complex.exp (-(2 * Real.pi * Complex.I) * (ξ : ℂ)) - 1) *
        (-(2 * Real.pi * Complex.I * (ξ : ℂ))⁻¹) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hind : (fun x : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) •
        (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) x) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun x : ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ)) * (x : ℂ))) := by
    ext x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hx, smul_eq_mul, mul_one]
      congr 1; push_cast; ring
    · simp [hx]
  rw [hind, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hc : -(2 * Real.pi * Complex.I * (ξ : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hξ]
  rw [integral_exp_mul_complex hc]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    div_eq_mul_inv]
  rw [show -(2 * Real.pi * Complex.I * (ξ : ℂ)) = -(2 * Real.pi * Complex.I) * (ξ : ℂ) by ring]
  ring

private lemma fourier_vadd_indicator {F : Set ℝ} (hF : MeasurableSet F) (h : ℝ) (ξ : ℝ) :
    𝓕 ((h +ᵥ F).indicator (fun _ ↦ (1 : ℂ))) ξ =
      Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (h : ℂ))) *
        𝓕 (F.indicator (fun _ ↦ (1 : ℂ))) ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have h1 : (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) •
      (h +ᵥ F).indicator (fun _ ↦ (1 : ℂ)) x ∂volume) =
      ∫ x in h +ᵥ F, Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (x : ℂ))) ∂volume := by
    have hind : (fun x : ℝ ↦ Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) •
        (h +ᵥ F).indicator (fun _ ↦ (1 : ℂ)) x) =
        (h +ᵥ F).indicator (fun x : ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (x : ℂ)))) := by
      ext x
      by_cases hx : x ∈ h +ᵥ F
      · simp only [Set.indicator_of_mem hx, smul_eq_mul, mul_one]
        congr 1; push_cast; ring
      · simp [hx]
    rw [hind, integral_indicator (hF.const_vadd h)]
  have h2 : (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) •
      F.indicator (fun _ ↦ (1 : ℂ)) x ∂volume) =
      ∫ x in F, Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (x : ℂ))) ∂volume := by
    have hind : (fun x : ℝ ↦ Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) •
        F.indicator (fun _ ↦ (1 : ℂ)) x) =
        F.indicator (fun x : ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (x : ℂ)))) := by
      ext x
      by_cases hx : x ∈ F
      · simp only [Set.indicator_of_mem hx, smul_eq_mul, mul_one]
        congr 1; push_cast; ring
      · simp [hx]
    rw [hind, integral_indicator hF]
  rw [h1, h2, ← integral_indicator (hF.const_vadd h), ← integral_indicator hF]
  have hshift : (fun x : ℝ ↦ (h +ᵥ F).indicator
      (fun y : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (y : ℂ)))) x) =
      fun x : ℝ ↦ F.indicator (fun y : ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * ((y + h : ℝ) : ℂ)))) (x - h) := by
    ext x
    by_cases hx : x - h ∈ F
    · have hxv : x ∈ h +ᵥ F := by
        simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hx
      simp [hx, hxv, sub_add_cancel]
    · have hxv : x ∉ h +ᵥ F := by
        simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hx
      simp [hx, hxv]
  rw [hshift, integral_sub_right_eq_self, ← integral_const_mul]
  congr 1
  ext x
  by_cases hx : x ∈ F
  · simp only [Set.indicator_of_mem hx]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  · simp [hx]

/-- **Lemma 3.2**: If $E \subseteq [0, 3/2 - \varepsilon]$ is measurable with measure $1$ and
tiles $\mathbb{R}$ by $\mathbb{Z}$, then $\widehat{\mathbf{1}_E}(\xi) \neq 0$ for all
$-1/2 \le \xi \le 1/2$. -/
theorem lemma_3_2 {E : Set ℝ} {L ε : ℝ} (hL : L = 3 / 2 - ε) (hε : 0 < ε)
    (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1)
    (htile : IsTranslationalTileByReal E (Set.range (Int.cast : ℤ → ℝ)))
    {ξ : ℝ} (hξ0 : -(1 / 2 : ℝ) ≤ ξ) (hξ1 : ξ ≤ 1 / 2) :
    𝓕 (E.indicator (fun _ ↦ (1 : ℂ))) ξ ≠ 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [← hatChar_ofReal hmeas 0]
    simp [hatChar_zero hvol]
  · let F : Set ℝ := {x ∈ Set.Ioo (0 : ℝ) 1 | x + 1 ∈ E}
    have hF_meas : MeasurableSet F :=
      measurableSet_Ioo.inter (hmeas.preimage (measurable_id.add_const 1))
    have hF_sub : F ⊆ Set.Ioc (0 : ℝ) (1 / 2 - ε) := fun x ⟨hx01, hxE⟩ ↦
      ⟨hx01.1, by linarith [(hsub hxE).2]⟩
    have hF_fin : volume F < ⊤ :=
      (measure_mono (Set.sep_subset (Set.Ioo (0 : ℝ) 1) _)).trans_lt
        (by rw [Real.volume_Ioo]; simp)
    have hae := indicator_nearInterval_decomp_ae hL hε hmeas hsub hvol htile
    change E.indicator (fun _ ↦ (1 : ℂ)) =ᵐ[volume]
        ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) -
          F.indicator (fun _ ↦ (1 : ℂ)) + ((1 : ℝ) +ᵥ F).indicator (fun _ ↦ (1 : ℂ))) at hae
    have hcongr := Real.fourier_congr_ae hae ξ
    have hIoo_int : Integrable ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) volume :=
      (integrableOn_const (C := (1 : ℂ))
        (hs := by rw [Real.volume_Ioo]; simp)).integrable_indicator measurableSet_Ioo
    have hF_int : Integrable (F.indicator (fun _ ↦ (1 : ℂ))) volume :=
      (integrableOn_const (C := (1 : ℂ)) (hs := hF_fin.ne)).integrable_indicator hF_meas
    have h1F_int : Integrable (((1 : ℝ) +ᵥ F).indicator (fun _ ↦ (1 : ℂ))) volume :=
      (integrableOn_const (C := (1 : ℂ))
        (hs := by rw [measure_vadd]; exact hF_fin.ne)).integrable_indicator
        (hF_meas.const_vadd (1 : ℝ))
    have hlin : 𝓕 (E.indicator (fun _ ↦ (1 : ℂ))) ξ =
        (Complex.exp (-(2 * Real.pi * Complex.I) * (ξ : ℂ)) - 1) *
          (𝓕 (F.indicator (fun _ ↦ (1 : ℂ))) ξ - (2 * Real.pi * Complex.I * (ξ : ℂ))⁻¹) := by
      rw [hcongr]
      change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) _ _ = _
      rw [VectorFourier.fourierIntegral_add Real.continuous_fourierChar
          (by fun_prop) (hIoo_int.sub hF_int) h1F_int, Pi.add_apply]
      have hsub_ft : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
          ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) -
            F.indicator (fun _ ↦ (1 : ℂ))) ξ =
          𝓕 ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) ξ -
            𝓕 (F.indicator (fun _ ↦ (1 : ℂ))) ξ := by
        rw [sub_eq_add_neg]
        rw [VectorFourier.fourierIntegral_add Real.continuous_fourierChar
          (by fun_prop) hIoo_int hF_int.neg, Pi.add_apply]
        have hneg : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
            (-F.indicator (fun _ ↦ (1 : ℂ))) ξ =
            -𝓕 (F.indicator (fun _ ↦ (1 : ℂ))) ξ := by
          rw [show (-F.indicator (fun _ ↦ (1 : ℂ))) = (-1 : ℂ) • F.indicator (fun _ ↦ (1 : ℂ))
            by ext x; simp]
          rw [VectorFourier.fourierIntegral_const_smul, Pi.smul_apply]
          simp only [neg_smul, one_smul]
          rfl
        rw [hneg]
        change 𝓕 ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) ξ +
          -𝓕 (F.indicator (fun _ ↦ (1 : ℂ))) ξ = _
        ring
      rw [hsub_ft]
      change 𝓕 ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) ξ -
          𝓕 (F.indicator (fun _ ↦ (1 : ℂ))) ξ +
          𝓕 (((1 : ℝ) +ᵥ F).indicator (fun _ ↦ (1 : ℂ))) ξ = _
      rw [fourier_Ioo_zero_one hξ, fourier_vadd_indicator hF_meas 1 ξ]
      simp only [Complex.ofReal_one, mul_one]
      ring
    rw [hlin, mul_ne_zero_iff]
    refine ⟨?_, ?_⟩
    · intro heq
      rw [sub_eq_zero, Complex.exp_eq_one_iff] at heq
      obtain ⟨k, hk⟩ := heq
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hξk : -(ξ : ℂ) = (k : ℂ) := by
        apply mul_right_cancel₀ h2pi
        linear_combination hk
      have hξr : -ξ = (k : ℝ) := by exact_mod_cast hξk
      have hk_int : k = 0 := by
        have hk_lo : (-1 : ℝ) < (k : ℝ) := by linarith
        have hk_hi : (k : ℝ) < 1 := by linarith
        have hk_lo' : -1 < k := by exact_mod_cast hk_lo
        have hk_hi' : k < 1 := by exact_mod_cast hk_hi
        omega
      apply hξ
      linarith [show (k : ℝ) = 0 by exact_mod_cast hk_int]
    · have hinv_re : ((2 * Real.pi * Complex.I * (ξ : ℂ))⁻¹).re = 0 := by
        rw [Complex.inv_re]
        have hre : (2 * Real.pi * Complex.I * (ξ : ℂ)).re = 0 := by
          simp [Complex.mul_re]
        rw [hre, zero_div]
      by_cases hF0 : volume F = 0
      · have hF_ae0 : F.indicator (fun _ ↦ (1 : ℂ)) =ᵐ[volume] 0 := by
          rw [Filter.EventuallyEq, ae_iff]
          refine measure_mono_null (fun x hx ↦ ?_) hF0
          by_contra hxF
          exact hx (by simp [hxF])
        rw [Real.fourier_congr_ae hF_ae0 ξ]
        have h0_ft : 𝓕 (0 : ℝ → ℂ) ξ = 0 := by
          simp [Real.fourier_real_eq]
        rw [h0_ft, zero_sub]
        exact neg_ne_zero.mpr (inv_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero, hξ]))
      · have hF_pos : 0 < volume F := pos_iff_ne_zero.mpr hF0
        have hF_real_pos : 0 < volume.real F := ENNReal.toReal_pos hF0 hF_fin.ne
        have hF_ne : F.Nonempty := by
          by_contra hne
          rw [Set.not_nonempty_iff_eq_empty] at hne
          simp [hne] at hF0
        obtain ⟨x₀, hx₀⟩ := hF_ne
        have hhalf_ge : 0 ≤ 1 / 2 - ε := by linarith [(hF_sub hx₀).1, (hF_sub hx₀).2]
        have hcos_pos : 0 < Real.cos (Real.pi * (1 / 2 - ε)) := by
          apply Real.cos_pos_of_mem_Ioo
          refine ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        have hF_re : (𝓕 (F.indicator (fun _ ↦ (1 : ℂ))) ξ).re =
            ∫ x in F, Real.cos (2 * Real.pi * x * ξ) ∂volume := by
          rw [← hatChar_ofReal hF_meas ξ, hatChar_def]
          have hintF : Integrable (fun x : ℝ ↦
              Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (x : ℂ))))
              (volume.restrict F) :=
            (by fun_prop : Continuous fun x : ℝ ↦
              Complex.exp (-(2 * Real.pi * Complex.I) *
                ((ξ : ℂ) * (x : ℂ)))).continuousOn.integrableOn_Icc
              (a := 0) (b := 1 / 2 - ε) |>.mono_set
              (fun _ h ↦ ⟨(hF_sub h).1.le, (hF_sub h).2⟩)
          rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hintF]
          refine setIntegral_congr_fun hF_meas fun x _ ↦ ?_
          have harg : -(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (x : ℂ)) =
              ((-(2 * Real.pi * x * ξ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [Complex.reCLM_apply, harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
        have hre_pos : 0 < (𝓕 (F.indicator (fun _ ↦ (1 : ℂ))) ξ -
            (2 * Real.pi * Complex.I * (ξ : ℂ))⁻¹).re := by
          rw [Complex.sub_re, hinv_re, sub_zero, hF_re]
          have hcos_int : IntegrableOn (fun x : ℝ ↦ Real.cos (2 * Real.pi * x * ξ)) F volume :=
            (by fun_prop : Continuous fun x : ℝ ↦
              Real.cos (2 * Real.pi * x * ξ)).continuousOn.integrableOn_Icc
              (a := 0) (b := 1 / 2 - ε) |>.mono_set
              (fun _ h ↦ ⟨(hF_sub h).1.le, (hF_sub h).2⟩)
          have hlow_le : ∫ _ in F, Real.cos (Real.pi * (1 / 2 - ε)) ∂volume ≤
              ∫ x in F, Real.cos (2 * Real.pi * x * ξ) ∂volume := by
            refine setIntegral_mono_on (integrableOn_const hF_fin.ne) hcos_int hF_meas ?_
            intro x hx
            have hxI := hF_sub hx
            have habs_le : |2 * Real.pi * x * ξ| ≤ Real.pi * (1 / 2 - ε) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num),
                abs_of_pos Real.pi_pos, abs_of_pos hxI.1]
              have hξ_abs : |ξ| ≤ 1 / 2 := abs_le.mpr ⟨hξ0, hξ1⟩
              calc 2 * Real.pi * x * |ξ|
                  ≤ 2 * Real.pi * (1 / 2 - ε) * (1 / 2) := by gcongr; exact hxI.2
                _ = Real.pi * (1 / 2 - ε) := by ring
            rw [← Real.cos_abs (2 * Real.pi * x * ξ)]
            exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
              (by nlinarith [Real.pi_pos]) habs_le
          have hconst : ∫ _ in F, Real.cos (Real.pi * (1 / 2 - ε)) ∂volume =
              volume.real F * Real.cos (Real.pi * (1 / 2 - ε)) := by
            rw [setIntegral_const, smul_eq_mul]
          linarith [mul_pos hF_real_pos hcos_pos]
        intro heq
        rw [heq, Complex.zero_re] at hre_pos
        exact lt_irrefl 0 hre_pos

end Lemma32

/-! ### 3. Second-Factor Spectrality (Proposition 3.3) -/

section Proposition33

private lemma isSpectralSet_of_hatChar_diff_ne_zero {n : ℕ} {E D₀ : Set ℝ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    (hE_meas : MeasurableSet E) (hE_vol : volume E = 1)
    (hF_meas : MeasurableSet F) (hF_vol : volume F = 1)
    (hD₀_meas : MeasurableSet D₀) (hD₀_vol : volume D₀ = 1)
    (hdiff : ∀ d₁ ∈ D₀, ∀ d₂ ∈ D₀, hatChar E ((d₁ - d₂ : ℝ) : ℂ) ≠ 0)
    (hprod : IsSpectralSet (prodEuclideanSet (finOne '' E) F)) :
    IsSpectralSet F := by
  have hE_fin : volume E < ⊤ := by rw [hE_vol]; exact ENNReal.one_lt_top
  refine isSpectralSet_of_prodEuclideanSet_spectral
    (E := finOne '' E) (D := finOne '' D₀) (F := F)
    (measurableSet_image_finOne_iff.mpr hE_meas)
    ((volume_image_finOne E).trans hE_vol)
    hF_meas hF_vol
    (measurableSet_image_finOne_iff.mpr hD₀_meas)
    ((volume_image_finOne D₀).trans hD₀_vol)
    ?_ hprod
  rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
  rw [← finOne_sub, fourierMeasure_restrict_image_finOne hE_meas hE_fin,
    ← hatChar_ofReal hE_meas]
  exact hdiff d₁ hd₁ d₂ hd₂

private lemma hatChar_int_eq_zero_of_tile {E : Set ℝ}
    (hmeas : MeasurableSet E) (hvol : volume E = 1)
    (htile : IsTranslationalTileByReal E (Set.range (Int.cast : ℤ → ℝ)))
    {k : ℤ} (hk : k ≠ 0) :
    hatChar E ((k : ℝ) : ℂ) = 0 := by
  have hpos : 0 < volume E := by rw [hvol]; exact zero_lt_one
  have hfin : volume E < ⊤ := by rw [hvol]; exact ENNReal.one_lt_top
  have htiles := (isTranslationalTileByReal_iff_tilesAtLevelAEReal hmeas hpos hfin
    (Set.countable_range _)).mp htile
  obtain ⟨_, hpair⟩ := isSpectralPairReal_of_tilesAtLevelAEReal_int hmeas htiles
  rw [← finOne_def] at hpair
  have hE_vol1 : volume (finOne '' E) = 1 := (volume_image_finOne E).trans hvol
  have hspec : IsSpectrumOfReal E (Set.range (Int.cast : ℤ → ℝ)) := by
    rw [isSpectrumOfReal_iff]
    refine ⟨hmeas, hpos, hfin, ?_⟩
    simpa [hE_vol1] using hpair
  have hz := fourier_indicator_eq_zero_of_distinct_mem_spectrum hspec
    (l₁ := (0 : ℝ)) (l₂ := (k : ℝ)) ⟨(0 : ℤ), Int.cast_zero⟩ ⟨k, rfl⟩ (by exact_mod_cast hk.symm)
  rw [sub_zero] at hz
  rwa [hatChar_ofReal hmeas]

private lemma sum_log_div_lower_bound (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) - 1 - Real.log ((N : ℝ) + 1) ≤
      ∑ k ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (k : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hsum_split : ∑ k ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (k : ℝ)) =
      (N : ℝ) * Real.log (N : ℝ) - ∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ) := by
    have hterm : ∀ k ∈ Finset.Icc 1 N,
        Real.log ((N : ℝ) / (k : ℝ)) = Real.log (N : ℝ) - Real.log (k : ℝ) := fun k hk ↦ by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      exact Real.log_div hN_pos.ne' hk_pos.ne'
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hlog_int : ∀ {a b : ℝ}, 0 < a → a ≤ b → IntervalIntegrable Real.log volume a b :=
    fun ha hab ↦ ContinuousOn.intervalIntegrable
      (by rw [Set.uIcc_of_le hab]
          exact Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (lt_of_lt_of_le ha hx.1))
  have hsum_log_le : ∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ) ≤
      ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) - (N : ℝ) := by
    have hterm_le : ∀ k ∈ Finset.Icc 1 N,
        Real.log (k : ℝ) ≤ ∫ x in (k : ℝ)..((k : ℝ) + 1), Real.log x := fun k hk ↦ by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      have hconst : Real.log (k : ℝ) = ∫ _ in (k : ℝ)..((k : ℝ) + 1), Real.log (k : ℝ) := by
        simp [intervalIntegral.integral_const]
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hlog_int hk_pos (by linarith)) fun x hx ↦ ?_
      exact Real.log_le_log hk_pos hx.1
    have hsum_adj : ∑ k ∈ Finset.Icc 1 N, ∫ x in (k : ℝ)..((k : ℝ) + 1), Real.log x =
        ∫ x in (1 : ℝ)..((N : ℝ) + 1), Real.log x := by
      rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.sum_Ico_eq_sum_range,
        Nat.add_sub_cancel]
      have hcongr : ∑ i ∈ Finset.range N,
          ∫ x in ((1 + i : ℕ) : ℝ)..(((1 + i : ℕ) : ℝ) + 1), Real.log x =
          ∑ i ∈ Finset.range N,
            ∫ x in ((i : ℝ) + 1)..(((i + 1 : ℕ) : ℝ) + 1), Real.log x := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : ((1 + i : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
        have h2 : ((1 + i : ℕ) : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [h2, h1]
      rw [hcongr]
      simpa using intervalIntegral.sum_integral_adjacent_intervals
        (a := fun i : ℕ ↦ (i : ℝ) + 1) (f := Real.log)
        (fun i _ ↦ hlog_int (by positivity) (by push_cast; linarith))
    have hint_val : ∫ x in (1 : ℝ)..((N : ℝ) + 1), Real.log x =
        ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) - (N : ℝ) := by
      rw [integral_log, Real.log_one, mul_zero, sub_zero]
      ring
    calc ∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 N, ∫ x in (k : ℝ)..((k : ℝ) + 1), Real.log x :=
          Finset.sum_le_sum hterm_le
      _ = ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) - (N : ℝ) := hsum_adj.trans hint_val
  have hdiff_log : (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log (N : ℝ)) ≤ 1 := by
    rw [← Real.log_div (by positivity) hN_pos.ne']
    have hlog_le : Real.log (((N : ℝ) + 1) / (N : ℝ)) ≤ ((N : ℝ) + 1) / (N : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hrhs : (N : ℝ) * (((N : ℝ) + 1) / (N : ℝ) - 1) = 1 := by
      field_simp
      ring
    calc (N : ℝ) * Real.log (((N : ℝ) + 1) / (N : ℝ))
        ≤ (N : ℝ) * (((N : ℝ) + 1) / (N : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hlog_le hN_pos.le
      _ = 1 := hrhs
  linarith

private lemma log_33_lt_four : Real.log (33 : ℝ) < 4 := by
  have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    exact hsum
  have hexp4 : (33 : ℝ) < Real.exp 4 := by
    have hpow : ((5 / 2 : ℝ) ^ 4) ≤ (Real.exp 1) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hexp1 4
    have heq : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [heq] at hpow
    linarith [show (33 : ℝ) < (5 / 2 : ℝ) ^ 4 by norm_num]
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp4

/-- **Proposition 3.3**: Suppose $E \subseteq [0, 3/2 - \varepsilon]$ is measurable with measure
$1$ and tiles $\mathbb{R}$ by $\mathbb{Z}$, and suppose $F \subseteq \mathbb{R}^n$ is
measurable with measure $1$. If $E \times F$ is spectral, then $F$ is spectral. -/
theorem prop_3_3 {n : ℕ} {E : Set ℝ} {F : Set (EuclideanSpace ℝ (Fin n))}
    {L ε : ℝ} (hL : L = 3 / 2 - ε) (hε : 0 < ε)
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Icc 0 L) (hE_vol : volume E = 1)
    (htile : IsTranslationalTileByReal E (Set.range (Int.cast : ℤ → ℝ)))
    (hF_meas : MeasurableSet F) (hF_vol : volume F = 1)
    (hprod : IsSpectralSet (prodEuclideanSet (finOne '' E) F)) :
    IsSpectralSet F := by
  by_cases hzero : ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, hatChar E (ξ : ℂ) = 0
  · let S₀ : Set ℝ := {ξ : ℝ | 0 < ξ ∧ ξ < 1 ∧ hatChar E (ξ : ℂ) = 0}
    have hS₀_ne : S₀.Nonempty := by
      obtain ⟨ξ, hξ, hξz⟩ := hzero
      exact ⟨ξ, hξ.1, hξ.2, hξz⟩
    have hS₀_lb : ∀ ξ ∈ S₀, 1 / 2 < ξ := fun ξ ⟨h0, h1, hz⟩ ↦ by
      by_contra hle
      push Not at hle
      have hne := lemma_3_2 hL hε hE_meas hE_sub hE_vol htile (by linarith) hle
      rw [← hatChar_ofReal hE_meas ξ] at hne
      exact hne hz
    let t₀ : ℝ := sInf S₀
    have ht₀_ge : 1 / 2 ≤ t₀ := le_csInf hS₀_ne fun ξ hξ ↦ (hS₀_lb ξ hξ).le
    have ht₀_lt : t₀ < 1 := by
      obtain ⟨ξ, hξ⟩ := hS₀_ne
      exact lt_of_le_of_lt (csInf_le ⟨1 / 2, fun x hx ↦ (hS₀_lb x hx).le⟩ hξ) hξ.2.1
    have ht₀_zero : hatChar E (t₀ : ℂ) = 0 := by
      have hcont : Continuous (fun ξ : ℝ ↦ hatChar E (ξ : ℂ)) :=
        (hatChar_analyticOnNhd hE_meas hE_sub).continuousOn.comp_continuous
          Complex.continuous_ofReal fun _ ↦ Set.mem_univ _
      have hmem_cl : t₀ ∈ closure S₀ := by
        rw [Metric.mem_closure_iff]
        intro δ hδ
        obtain ⟨ξ, hξS, hξ_lt⟩ := exists_lt_of_csInf_lt hS₀_ne (by linarith : t₀ < t₀ + δ)
        have hξ_ge : t₀ ≤ ξ := csInf_le ⟨1 / 2, fun x hx ↦ (hS₀_lb x hx).le⟩ hξS
        refine ⟨ξ, hξS, ?_⟩
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hξ_ge)]
        linarith
      have hcl_sub : closure S₀ ⊆ {ξ : ℝ | hatChar E (ξ : ℂ) = 0} :=
        closure_minimal (fun ξ hξ ↦ hξ.2.2) (isClosed_singleton.preimage hcont)
      exact hcl_sub hmem_cl
    have ht₀_gt : 1 / 2 < t₀ := by
      refine lt_of_le_of_ne ht₀_ge fun heq ↦ ?_
      have hne := lemma_3_2 hL hε hE_meas hE_sub hE_vol htile (ξ := 1 / 2)
        (by norm_num) (by norm_num)
      rw [← hatChar_ofReal hE_meas (1 / 2), heq] at hne
      exact hne ht₀_zero
    have hnz_Ioo : ∀ ξ ∈ Set.Ioo (-t₀) t₀, hatChar E (ξ : ℂ) ≠ 0 := by
      intro ξ ⟨hlo, hhi⟩ hz
      rcases lt_trichotomy ξ 0 with hneg | rfl | hpos
      · have hpos' : 0 < -ξ := neg_pos.mpr hneg
        have hlt' : -ξ < 1 := by linarith
        have hz' : hatChar E ((-ξ : ℝ) : ℂ) = 0 := by
          rw [Complex.ofReal_neg, hatChar_neg_ofReal, hz, star_zero]
        have hle' : t₀ ≤ -ξ := csInf_le ⟨1 / 2, fun x hx ↦ (hS₀_lb x hx).le⟩ ⟨hpos', hlt', hz'⟩
        linarith
      · rw [Complex.ofReal_zero, hatChar_zero hE_vol] at hz
        exact one_ne_zero hz
      · have hle' : t₀ ≤ ξ :=
          csInf_le ⟨1 / 2, fun x hx ↦ (hS₀_lb x hx).le⟩ ⟨hpos, by linarith, hz⟩
        linarith
    by_contra hF_not
    have hex_b : ∀ k : ℕ, ∃ b : ℝ, 1 ≤ k →
        (k : ℝ) - 1 < b ∧ b < (k : ℝ) ∧ hatChar E (b : ℂ) = 0 ∧ hatChar E (-b : ℂ) = 0 := by
      intro k
      by_cases hk : 1 ≤ k
      · let Dk : Set ℝ := Set.Ioo (0 : ℝ) t₀ ∪ Set.Ioo ((k : ℝ) - 1 + t₀) (k : ℝ)
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hDk_meas : MeasurableSet Dk := measurableSet_Ioo.union measurableSet_Ioo
        have hDk_disj : Disjoint (Set.Ioo (0 : ℝ) t₀) (Set.Ioo ((k : ℝ) - 1 + t₀) (k : ℝ)) :=
          Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1]
        have hDk_vol : volume Dk = 1 := by
          rw [measure_union hDk_disj measurableSet_Ioo, Real.volume_Ioo,
            Real.volume_Ioo, sub_zero]
          rw [show (k : ℝ) - ((k : ℝ) - 1 + t₀) = 1 - t₀ by ring]
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          norm_num
        have hnot_diff : ¬ ∀ d₁ ∈ Dk, ∀ d₂ ∈ Dk, hatChar E ((d₁ - d₂ : ℝ) : ℂ) ≠ 0 :=
          fun hdiff ↦ hF_not (isSpectralSet_of_hatChar_diff_ne_zero hE_meas hE_vol hF_meas hF_vol
            hDk_meas hDk_vol hdiff hprod)
        push Not at hnot_diff
        obtain ⟨d₁, hd₁, d₂, hd₂, hd_zero⟩ := hnot_diff
        have hpos_mem : ∀ x ∈ Dk, ∀ y ∈ Dk, hatChar E ((x - y : ℝ) : ℂ) = 0 →
            (k : ℝ) - 1 < |x - y| ∧ |x - y| < (k : ℝ) := by
          intro x hx y hy hxy
          rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
          · exact False.elim (hnz_Ioo (x - y) ⟨by linarith [hx1.1, hy1.2],
              by linarith [hx1.2, hy1.1]⟩ hxy)
          · have hlt0 : x - y < 0 := by linarith [hx1.2, hy2.1]
            rw [abs_of_neg hlt0]
            exact ⟨by linarith [hx1.2, hy2.1], by linarith [hx1.1, hy2.2]⟩
          · have hgt0 : 0 < x - y := by linarith [hx2.1, hy1.2]
            rw [abs_of_pos hgt0]
            exact ⟨by linarith [hx2.1, hy1.2], by linarith [hx2.2, hy1.1]⟩
          · exact False.elim (hnz_Ioo (x - y) ⟨by linarith [hx2.1, hy2.2],
              by linarith [hx2.2, hy2.1]⟩ hxy)
        refine ⟨|d₁ - d₂|, fun _ ↦ ⟨(hpos_mem d₁ hd₁ d₂ hd₂ hd_zero).1,
          (hpos_mem d₁ hd₁ d₂ hd₂ hd_zero).2, ?_, ?_⟩⟩
        · rcases le_total 0 (d₁ - d₂) with hnn | hnp
          · simpa [abs_of_nonneg hnn] using hd_zero
          · rw [abs_of_nonpos hnp, Complex.ofReal_neg, hatChar_neg_ofReal, hd_zero, star_zero]
        · rcases le_total 0 (d₁ - d₂) with hnn | hnp
          · rw [abs_of_nonneg hnn, hatChar_neg_ofReal, hd_zero, star_zero]
          · simpa [abs_of_nonpos hnp] using hd_zero
      · exact ⟨0, fun h ↦ absurd h hk⟩
    choose b hb using hex_b
    let N : ℕ := 32
    let I : Finset ℕ := Finset.Icc 1 N
    let S₁ : Finset ℂ := I.image (fun k : ℕ ↦ (k : ℂ))
    let S₂ : Finset ℂ := I.image (fun k : ℕ ↦ -(k : ℂ))
    let S₃ : Finset ℂ := I.image (fun k : ℕ ↦ (b k : ℂ))
    let S₄ : Finset ℂ := I.image (fun k : ℕ ↦ -(b k : ℂ))
    let Z : Finset ℂ := S₁ ∪ S₂ ∪ S₃ ∪ S₄
    have hb_ge1 : ∀ k ∈ I, (k : ℝ) - 1 < b k := fun k hk ↦ (hb k (Finset.mem_Icc.mp hk).1).1
    have hb_lt : ∀ k ∈ I, b k < (k : ℝ) := fun k hk ↦ (hb k (Finset.mem_Icc.mp hk).1).2.1
    have hb_z : ∀ k ∈ I, hatChar E (b k : ℂ) = 0 :=
      fun k hk ↦ (hb k (Finset.mem_Icc.mp hk).1).2.2.1
    have hb_nz : ∀ k ∈ I, hatChar E (-b k : ℂ) = 0 :=
      fun k hk ↦ (hb k (Finset.mem_Icc.mp hk).1).2.2.2
    have hb_pos : ∀ k ∈ I, 0 < b k := fun k hk ↦ by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      linarith [hb_ge1 k hk]
    have hnot_int : ∀ k₁ ∈ I, ∀ k₂ ∈ I, b k₁ ≠ (k₂ : ℝ) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have h1 := hb_ge1 k₁ hk₁
      have h2 := hb_lt k₁ hk₁
      rw [heq] at h1 h2
      have h1' : k₁ < k₂ + 1 := by exact_mod_cast (by linarith : (k₁ : ℝ) < (k₂ : ℝ) + 1)
      have h2' : k₂ < k₁ := by exact_mod_cast h2
      omega
    have hb_inj : Set.InjOn (fun k : ℕ ↦ (b k : ℂ)) (I : Set ℕ) :=
      fun k₁ hk₁ k₂ hk₂ heq ↦ by
        dsimp only at heq
        have heq' : b k₁ = b k₂ := Complex.ofReal_injective heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with h12 | h21
        · have h1 := hb_lt k₁ hk₁
          have h2 := hb_ge1 k₂ hk₂
          have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast (by omega : k₁ + 1 ≤ k₂)
          linarith
        · have h1 := hb_ge1 k₁ hk₁
          have h2 := hb_lt k₂ hk₂
          have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast (by omega : k₂ + 1 ≤ k₁)
          linarith
    have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨k₂, hk₂, hk2⟩ := Finset.mem_image.mp hu2
      have hre := congrArg Complex.re hk2
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      have hk1_pos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk₁).1
      have hk2_pos : (0 : ℝ) < k₂ := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk₂).1
      linarith
    have hd13 : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun u hu1 hu3 ↦ by
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨k₂, hk₂, hk2⟩ := Finset.mem_image.mp hu3
      have hre := congrArg Complex.re hk2
      simp only [Complex.ofReal_re, Complex.natCast_re] at hre
      exact hnot_int k₂ hk₂ k₁ hk₁ hre
    have hd23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun u hu2 hu3 ↦ by
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hu2
      obtain ⟨k₂, hk₂, hk2⟩ := Finset.mem_image.mp hu3
      have hre := congrArg Complex.re hk2
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
      have hk1_pos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk₁).1
      linarith [hb_pos k₂ hk₂]
    have hd14 : Disjoint S₁ S₄ := Finset.disjoint_left.mpr fun u hu1 hu4 ↦ by
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨k₂, hk₂, hk2⟩ := Finset.mem_image.mp hu4
      have hre := congrArg Complex.re hk2
      simp only [Complex.neg_re, Complex.ofReal_re, Complex.natCast_re] at hre
      have hk1_pos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk₁).1
      linarith [hb_pos k₂ hk₂]
    have hd24 : Disjoint S₂ S₄ := Finset.disjoint_left.mpr fun u hu2 hu4 ↦ by
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hu2
      obtain ⟨k₂, hk₂, hk2⟩ := Finset.mem_image.mp hu4
      have hre := congrArg Complex.re hk2
      simp only [Complex.neg_re, Complex.ofReal_re, Complex.natCast_re] at hre
      exact hnot_int k₂ hk₂ k₁ hk₁ (by linarith)
    have hd34 : Disjoint S₃ S₄ := Finset.disjoint_left.mpr fun u hu3 hu4 ↦ by
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hu3
      obtain ⟨k₂, hk₂, hk2⟩ := Finset.mem_image.mp hu4
      have hre := congrArg Complex.re hk2
      simp only [Complex.neg_re, Complex.ofReal_re] at hre
      linarith [hb_pos k₁ hk₁, hb_pos k₂ hk₂]
    have hZ_mem : ∀ u ∈ Z, u ∈ Metric.closedBall (0 : ℂ) (N : ℝ) := fun u hu ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      simp only [Z, Finset.mem_union] at hu
      rcases hu with ((hu | hu) | hu) | hu
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
        have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        simpa [Complex.norm_natCast] using hkN
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
        have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        simpa [norm_neg, Complex.norm_natCast] using hkN
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
        have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hb_pos k hk)]
        exact (hb_lt k hk).le.trans hkN
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
        have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hb_pos k hk)]
        exact (hb_lt k hk).le.trans hkN
    have hZ_zero : ∀ u ∈ Z, hatChar E u = 0 := fun u hu ↦ by
      simp only [Z, Finset.mem_union] at hu
      rcases hu with ((hu | hu) | hu) | hu
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
        have hk0 : (k : ℤ) ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        simpa using hatChar_int_eq_zero_of_tile hE_meas hE_vol htile hk0
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
        have hk0 : (-(k : ℤ)) ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        simpa using hatChar_int_eq_zero_of_tile hE_meas hE_vol htile hk0
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
        exact hb_z k hk
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
        exact hb_nz k hk
    have hL_nn : 0 ≤ L := (one_le_of_subset_Icc hE_sub hE_vol).trans' zero_le_one
    have hjensen := hatChar_jensen_le hL_nn hE_meas hE_sub hE_vol
      (by norm_num : (0 : ℝ) < (N : ℝ)) Z hZ_mem hZ_zero
    have hsum_Z : 4 * ∑ k ∈ I, Real.log ((N : ℝ) / (k : ℝ)) ≤
        ∑ u ∈ Z, Real.log ((N : ℝ) / ‖u‖) := by
      have h12 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
      have h123 : Disjoint (S₁ ∪ S₂ ∪ S₃) S₄ :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩
      have hsum_split : ∑ u ∈ Z, Real.log ((N : ℝ) / ‖u‖) =
          (∑ u ∈ S₁, Real.log ((N : ℝ) / ‖u‖)) +
          (∑ u ∈ S₂, Real.log ((N : ℝ) / ‖u‖)) +
          (∑ u ∈ S₃, Real.log ((N : ℝ) / ‖u‖)) +
          (∑ u ∈ S₄, Real.log ((N : ℝ) / ‖u‖)) := by
        dsimp only [Z]
        rw [Finset.sum_union h123, Finset.sum_union h12, Finset.sum_union hd12]
      have hS₁ : ∑ u ∈ S₁, Real.log ((N : ℝ) / ‖u‖) =
          ∑ k ∈ I, Real.log ((N : ℝ) / (k : ℝ)) := by
        rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ Nat.cast_injective h)]
        exact Finset.sum_congr rfl fun k _ ↦ by simp
      have hS₂ : ∑ u ∈ S₂, Real.log ((N : ℝ) / ‖u‖) =
          ∑ k ∈ I, Real.log ((N : ℝ) / (k : ℝ)) := by
        rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ Nat.cast_injective (neg_inj.mp h))]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [norm_neg]
      have hS₃ : ∑ u ∈ S₃, Real.log ((N : ℝ) / ‖u‖) =
          ∑ k ∈ I, Real.log ((N : ℝ) / b k) := by
        rw [Finset.sum_image hb_inj]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hb_pos k hk)]
      have hS₄ : ∑ u ∈ S₄, Real.log ((N : ℝ) / ‖u‖) =
          ∑ k ∈ I, Real.log ((N : ℝ) / b k) := by
        rw [Finset.sum_image (fun k₁ hk₁ k₂ hk₂ h ↦ hb_inj hk₁ hk₂ (neg_inj.mp h))]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hb_pos k hk)]
      have hb_sum_ge : ∑ k ∈ I, Real.log ((N : ℝ) / (k : ℝ)) ≤
          ∑ k ∈ I, Real.log ((N : ℝ) / b k) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
        have hN_pos : (0 : ℝ) < N := by norm_num [N]
        apply Real.log_le_log (div_pos hN_pos hk_pos)
        exact div_le_div_of_nonneg_left hN_pos.le (hb_pos k hk) (hb_lt k hk).le
      rw [hsum_split, hS₁, hS₂, hS₃, hS₄]
      linarith
    have hlow := sum_log_div_lower_bound N (by norm_num [N])
    have hlog33 := log_33_lt_four
    have h2L : 2 * L * (N : ℝ) ≤ 3 * (N : ℝ) := by
      have hL32 : L ≤ 3 / 2 := by linarith
      nlinarith
    have hcontra : (4 : ℝ) * ((N : ℝ) - 1 - Real.log ((N : ℝ) + 1)) ≤ 3 * (N : ℝ) :=
      (mul_le_mul_of_nonneg_left hlow (by norm_num)).trans (hsum_Z.trans (hjensen.trans h2L))
    norm_num [N] at hcontra
    linarith
  · refine isSpectralSet_of_hatChar_diff_ne_zero hE_meas hE_vol hF_meas hF_vol
      measurableSet_Ioo (by rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]) ?_ hprod
    intro d₁ hd₁ d₂ hd₂ hd_zero
    rcases lt_trichotomy (d₁ - d₂) 0 with hneg | h0 | hpos
    · have hmem : -(d₁ - d₂) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨neg_pos.mpr hneg, by linarith [hd₁.1, hd₂.2]⟩
      apply hzero
      refine ⟨-(d₁ - d₂), hmem, ?_⟩
      rw [Complex.ofReal_neg, hatChar_neg_ofReal, hd_zero, star_zero]
    · rw [h0, Complex.ofReal_zero, hatChar_zero hE_vol] at hd_zero
      norm_num at hd_zero
    · have hmem : d₁ - d₂ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨hpos, by linarith [hd₁.2, hd₂.1]⟩
      exact hzero ⟨d₁ - d₂, hmem, hd_zero⟩

end Proposition33

end Papers.arxiv_2508_15159
