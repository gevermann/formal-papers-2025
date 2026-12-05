module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Evgeniy V. Chizhonkov, "A
   sufficient condition for the existence of smooth solutions of the relativistic cold plasma
   equations on any given time interval", arXiv:2510.16613 (v1),
   https://arxiv.org/abs/2510.16613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16613.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Period Formula, Trajectory Periodicity, and Gaussian Pulse Estimates (`arXiv:2510.16613`)

Section 3.1, 3.2, and 3.3 results from Rozanova & Chizhonkov (2025):

* Equivalence of `plasmaPeriodInt` and `plasmaPeriodTrig`, `C → 2⁺` limit `2π`, derivative,
  and strict monotonicity on `[2, ∞)`.
* Exact `plasmaPeriodTrig C`-periodicity of global characteristic trajectories (`\eqref{char1}`).
* Comments 1–2 on `sufficientConditionExpr` (`\eqref{condn}`).
* Derivative, root equation, exact log formula, and sandwich bounds for `gaussianE0`
  (`\eqref{cd1p}`).
-/

namespace Papers.arxiv_2510_16613

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Real Interval

/-! ### Auxiliary Velocity Derivative and Lipschitz Estimate -/

/-- Exact derivative of the dimensionless relativistic velocity `V(P) = P / √(1 + P²)`. -/
private theorem hasDerivAt_relVel (P : ℝ) : HasDerivAt relVel (plasmaK P) P := by
  have h1 : 0 < 1 + P ^ 2 := by positivity
  have hpoly : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) + x ^ 2) (0 + 2 * P ^ (2 - 1)) P :=
    (hasDerivAt_const P 1).add (hasDerivAt_pow 2 P)
  have hdiv := (hasDerivAt_id P).div (hpoly.sqrt h1.ne') (Real.sqrt_ne_zero'.mpr h1)
  change HasDerivAt (fun x : ℝ ↦ x / Real.sqrt (1 + x ^ 2)) _ P at hdiv
  rw [show (fun x : ℝ ↦ x / Real.sqrt (1 + x ^ 2)) = relVel from
    funext fun x ↦ (relVel_apply x).symm] at hdiv
  refine hdiv.congr_deriv ?_
  rw [plasmaK_apply]; field_simp [(Real.sqrt_pos.mpr h1).ne']
  rw [Real.sq_sqrt h1.le]; simp only [id]; ring

private theorem lipschitzWith_relVel : LipschitzWith 1 relVel :=
  LipschitzWith.of_dist_le_mul fun P₁ P₂ ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hasDerivAt_relVel x).hasDerivWithinAt) (fun x _ ↦ by
        rw [Real.norm_of_nonneg (plasmaK_pos x).le]; exact plasmaK_le_one x)
      convex_univ (mem_univ P₂) (mem_univ P₁)
    simpa [Real.dist_eq, one_mul] using hmvt

/-! ### Section 3.1: Period Integral, Trig Parametrization, Limit & Monotonicity -/

private def trigIntegrand (C φ : ℝ) : ℝ :=
  (1 + (C / 2 - 1) * Real.sin φ ^ 2) / Real.sqrt (2 + (C / 2 - 1) * Real.sin φ ^ 2)

private def trigIntegrandDeriv (C φ : ℝ) : ℝ :=
  Real.sin φ ^ 2 * (3 + (C / 2 - 1) * Real.sin φ ^ 2) /
    (4 * (2 + (C / 2 - 1) * Real.sin φ ^ 2) * Real.sqrt (2 + (C / 2 - 1) * Real.sin φ ^ 2))

private lemma two_le_radicand_trig {C : ℝ} (hC : 2 ≤ C) (φ : ℝ) :
    2 ≤ 2 + (C / 2 - 1) * Real.sin φ ^ 2 := by nlinarith [sq_nonneg (Real.sin φ)]

private lemma continuous_trigIntegrand {C : ℝ} (hC : 2 ≤ C) : Continuous (trigIntegrand C) :=
  Continuous.div (by fun_prop) (Continuous.sqrt (by fun_prop)) fun φ ↦
    (Real.sqrt_pos.mpr (by linarith [two_le_radicand_trig hC φ])).ne'

private lemma continuous_trigIntegrandDeriv {C : ℝ} (hC : 2 ≤ C) :
    Continuous (trigIntegrandDeriv C) :=
  Continuous.div (by fun_prop) (Continuous.mul (by fun_prop) (Continuous.sqrt (by fun_prop)))
    fun φ ↦ mul_ne_zero (by linarith [two_le_radicand_trig hC φ])
      (Real.sqrt_pos.mpr (by linarith [two_le_radicand_trig hC φ])).ne'

private lemma trigIntegrand_nonneg {C : ℝ} (hC : 2 ≤ C) (φ : ℝ) : 0 ≤ trigIntegrand C φ :=
  div_nonneg (by nlinarith [sq_nonneg (Real.sin φ)]) (Real.sqrt_nonneg _)

private lemma trigIntegrand_le {C M : ℝ} (hC : 2 ≤ C) (hCM : C ≤ M) (φ : ℝ) :
    trigIntegrand C φ ≤ (M + 1) / (2 * Real.sqrt 2) := by
  have hden := Real.sqrt_le_sqrt (two_le_radicand_trig hC φ)
  rw [show (M + 1) / (2 * Real.sqrt 2) = ((M + 1) / 2) / Real.sqrt 2 by ring]
  refine div_le_div₀ (by linarith) ?_ (Real.sqrt_pos.mpr (by positivity)) hden
  nlinarith [mul_le_mul_of_nonneg_left (Real.sin_sq_le_one φ) (show 0 ≤ C / 2 - 1 by linarith)]

private lemma hasDerivAt_trigIntegrand {C : ℝ} (hC : 2 < C) (φ : ℝ) :
    HasDerivAt (fun x ↦ trigIntegrand x φ) (trigIntegrandDeriv C φ) C := by
  let s := Real.sin φ ^ 2
  have hg : HasDerivAt (fun x : ℝ ↦ 2 + (x / 2 - 1) * s) (s / 2) C := by
    simpa [one_div, mul_comm, div_eq_mul_inv] using
      ((((hasDerivAt_id C).div_const 2).sub_const 1).mul_const s).const_add 2
  have hnum : HasDerivAt (fun x : ℝ ↦ 1 + (x / 2 - 1) * s) (s / 2) C := by
    simpa [one_div, mul_comm, div_eq_mul_inv] using
      ((((hasDerivAt_id C).div_const 2).sub_const 1).mul_const s).const_add 1
  have hrad : 0 < 2 + (C / 2 - 1) * s := by linarith [two_le_radicand_trig hC.le φ]
  have hdiv := hnum.div (hg.sqrt hrad.ne') (Real.sqrt_pos.mpr hrad).ne'
  change HasDerivAt (fun x ↦ trigIntegrand x φ) _ C at hdiv
  refine hdiv.congr_deriv ?_
  unfold trigIntegrandDeriv; dsimp only [s]
  set r := Real.sqrt (2 + (C / 2 - 1) * Real.sin φ ^ 2)
  have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  have hr2 : r ^ 2 = 2 + (C / 2 - 1) * Real.sin φ ^ 2 := Real.sq_sqrt hrad.le
  have h1 : 1 + (C / 2 - 1) * Real.sin φ ^ 2 = r ^ 2 - 1 := by linarith
  have h2 : 2 + (C / 2 - 1) * Real.sin φ ^ 2 = r ^ 2 := hr2.symm
  have h3 : 3 + (C / 2 - 1) * Real.sin φ ^ 2 = r ^ 2 + 1 := by linarith
  rw [h1, h2, h3]; field_simp [hr0]; ring

/-- Exact period at the harmonic limit `C = 2`: `T(2) = 2π`. -/
theorem plasmaPeriodTrig_two : plasmaPeriodTrig 2 = 2 * Real.pi := by
  rw [plasmaPeriodTrig_def]
  have hconst : (fun φ : ℝ ↦ (1 + (2 / 2 - 1) * Real.sin φ ^ 2) /
      Real.sqrt (2 + (2 / 2 - 1) * Real.sin φ ^ 2)) = fun _ ↦ 1 / Real.sqrt 2 := by
    ext φ; norm_num
  rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne']; norm_num

/-- Continuity of the trigonometric period `plasmaPeriodTrig` on `[2, ∞)`. -/
theorem continuousOn_plasmaPeriodTrig : ContinuousOn plasmaPeriodTrig (Ici 2) := by
  intro C₀ (hC₀ : 2 ≤ C₀)
  have hmem : Ico 2 (C₀ + 1) ∈ 𝓝[Ici 2] C₀ := by
    rw [← Ici_inter_Iio]; exact inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith))
  have hlim : Tendsto (fun C ↦ ∫ φ in (0 : ℝ)..(Real.pi / 2), trigIntegrand C φ)
      (𝓝[Ici 2] C₀) (𝓝 (∫ φ in (0 : ℝ)..(Real.pi / 2), trigIntegrand C₀ φ)) := by
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ (C₀ + 1 + 1) / (2 * Real.sqrt 2)) ?_ ?_ ?_ ?_
    · filter_upwards [hmem] with C hC; exact (continuous_trigIntegrand hC.1).aestronglyMeasurable
    · filter_upwards [hmem] with C hC
      refine Eventually.of_forall fun φ ↦ ?_
      rw [Real.norm_of_nonneg (trigIntegrand_nonneg hC.1 φ)]
      exact trigIntegrand_le hC.1 hC.2.le φ
    · exact integrableOn_const (μ := volume) (s := Ioc 0 (Real.pi / 2)) measure_Ioc_lt_top.ne
    · refine Eventually.of_forall fun φ ↦ ?_
      have hrad : 0 < 2 + (C₀ / 2 - 1) * Real.sin φ ^ 2 :=
        by linarith [two_le_radicand_trig hC₀ φ]
      have hcont : ContinuousAt (fun C ↦ trigIntegrand C φ) C₀ :=
        ContinuousAt.div (by fun_prop) (ContinuousAt.sqrt (by fun_prop))
          (Real.sqrt_pos.mpr hrad).ne'
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq : plasmaPeriodTrig =
      fun C ↦ 4 * Real.sqrt 2 * ∫ φ in (0 : ℝ)..(Real.pi / 2), trigIntegrand C φ :=
    funext fun C ↦ plasmaPeriodTrig_def C
  rw [ContinuousWithinAt, heq]
  exact (tendsto_const_nhds (x := 4 * Real.sqrt 2)).mul hlim

/-- Asymptotic limit `T(C) → 2π` as `C → 2⁺` (Section 3.1). -/
theorem tendsto_plasmaPeriodTrig_two :
    Tendsto plasmaPeriodTrig (𝓝[>] 2) (𝓝 (2 * Real.pi)) := by
  rw [← plasmaPeriodTrig_two]
  exact (continuousOn_plasmaPeriodTrig 2 self_mem_Ici).mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)

/-- Derivative of `plasmaPeriodTrig` for `C > 2`, obtained by differentiating under the integral
sign. -/
theorem hasDerivAt_plasmaPeriodTrig {C : ℝ} (hC : 2 < C) :
    HasDerivAt plasmaPeriodTrig
      (4 * Real.sqrt 2 * ∫ φ in (0 : ℝ)..(Real.pi / 2),
        Real.sin φ ^ 2 * (3 + (C / 2 - 1) * Real.sin φ ^ 2) /
          (4 * (2 + (C / 2 - 1) * Real.sin φ ^ 2) *
            Real.sqrt (2 + (C / 2 - 1) * Real.sin φ ^ 2))) C := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (Real.pi / 2))
  let s : Set ℝ := Ioo ((2 + C) / 2) (C + 1)
  have hs : s ∈ 𝓝 C := Ioo_mem_nhds (by linarith) (by linarith)
  let B : ℝ := (3 + ((C + 1) / 2 - 1)) / (4 * 2 * Real.sqrt 2)
  have hderiv : Integrable (trigIntegrandDeriv C) μ ∧
      HasDerivAt (fun x ↦ ∫ φ, trigIntegrand x φ ∂μ)
        (∫ φ, trigIntegrandDeriv C φ ∂μ) C := by
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := trigIntegrand) (F' := trigIntegrandDeriv) (bound := fun _ ↦ B) hs ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [hs] with x hx
      exact (continuous_trigIntegrand (by linarith [hx.1])).aestronglyMeasurable
    · have hbdd : ∀ φ, ‖trigIntegrand C φ‖ ≤ (C + 1) / (2 * Real.sqrt 2) := fun φ ↦ by
        rw [Real.norm_of_nonneg (trigIntegrand_nonneg hC.le φ)]
        exact trigIntegrand_le hC.le (by linarith) φ
      exact (integrableOn_const (μ := volume) (s := Ioc 0 (Real.pi / 2))
        measure_Ioc_lt_top.ne).mono' (continuous_trigIntegrand hC.le).aestronglyMeasurable
        (Eventually.of_forall hbdd)
    · exact (continuous_trigIntegrandDeriv hC.le).aestronglyMeasurable
    · refine Eventually.of_forall fun φ x hx ↦ ?_
      have hx2 : 2 ≤ x := by linarith [hx.1]
      have hrad2 := two_le_radicand_trig hx2 φ
      have hsqrt2 : Real.sqrt 2 ≤ Real.sqrt (2 + (x / 2 - 1) * Real.sin φ ^ 2) :=
        Real.sqrt_le_sqrt hrad2
      have hnum0 : 0 ≤ Real.sin φ ^ 2 * (3 + (x / 2 - 1) * Real.sin φ ^ 2) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      have hden0 : 0 < 4 * (2 + (x / 2 - 1) * Real.sin φ ^ 2) *
          Real.sqrt (2 + (x / 2 - 1) * Real.sin φ ^ 2) :=
        mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
      unfold trigIntegrandDeriv
      rw [Real.norm_of_nonneg (div_nonneg hnum0 hden0.le)]
      have hsin := Real.sin_sq_le_one φ
      have h1 : (x / 2 - 1) * Real.sin φ ^ 2 ≤ (C + 1) / 2 - 1 := by
        nlinarith [hx.2, mul_le_mul_of_nonneg_left hsin (show 0 ≤ x / 2 - 1 by linarith)]
      have hnum_le : Real.sin φ ^ 2 * (3 + (x / 2 - 1) * Real.sin φ ^ 2) ≤
          3 + ((C + 1) / 2 - 1) :=
        by nlinarith [mul_le_mul_of_nonneg_right hsin (show 0 ≤ 3 + (x / 2 - 1) * Real.sin φ ^ 2
          by linarith)]
      have hden_ge : 4 * 2 * Real.sqrt 2 ≤
          4 * (2 + (x / 2 - 1) * Real.sin φ ^ 2) *
            Real.sqrt (2 + (x / 2 - 1) * Real.sin φ ^ 2) := by gcongr
      exact div_le_div₀ (by linarith [hnum_le, hnum0]) hnum_le (by positivity) hden_ge
    · exact integrableOn_const (μ := volume) (s := Ioc 0 (Real.pi / 2)) measure_Ioc_lt_top.ne
    · refine Eventually.of_forall fun φ x hx ↦ hasDerivAt_trigIntegrand (by linarith [hx.1]) φ
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have heq : (fun x ↦ 4 * Real.sqrt 2 * ∫ φ, trigIntegrand x φ ∂μ) = plasmaPeriodTrig := by
    ext x; simp [plasmaPeriodTrig_def, trigIntegrand, intervalIntegral.integral_of_le hpi, μ]
  have hres := hderiv.2.const_mul (4 * Real.sqrt 2)
  rw [heq] at hres
  simpa [intervalIntegral.integral_of_le hpi, μ, trigIntegrandDeriv] using hres

/-- Strict monotonicity of the characteristic period `plasmaPeriodTrig` on `[2, ∞)`. -/
theorem strictMonoOn_plasmaPeriodTrig : StrictMonoOn plasmaPeriodTrig (Ici 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 2) continuousOn_plasmaPeriodTrig fun C hC ↦ ?_
  rw [interior_Ici, mem_Ioi] at hC
  rw [(hasDerivAt_plasmaPeriodTrig hC).deriv]
  refine mul_pos (by positivity) (intervalIntegral.integral_pos (by positivity)
    (continuous_trigIntegrandDeriv hC.le).continuousOn (fun φ _ ↦ ?_) ?_)
  · have := two_le_radicand_trig hC.le φ
    exact div_nonneg (by nlinarith [sq_nonneg (Real.sin φ)]) (by positivity)
  · refine ⟨Real.pi / 2, right_mem_Icc.mpr (by positivity), ?_⟩
    have : 0 < C / 2 - 1 := by linarith
    rw [Real.sin_pi_div_two]; positivity

private def turnIntegrand (C P : ℝ) : ℝ :=
  1 / Real.sqrt (C - 2 * Real.sqrt (1 + P ^ 2))

private lemma turnIntegrand_intervalIntegrable {C : ℝ} (hC : 2 < C) :
    IntervalIntegrable (turnIntegrand C) volume 0 (plasmaTurnP C) := by
  let Pplus := plasmaTurnP C
  have hC2 : 0 < C ^ 2 - 4 := by nlinarith
  have hP_pos : 0 < Pplus := by dsimp only [Pplus]; rw [plasmaTurnP_apply]; positivity
  have hP_sq : Pplus ^ 2 = (C ^ 2 - 4) / 4 := by
    dsimp only [Pplus]; rw [plasmaTurnP_apply, div_pow, Real.sq_sqrt hC2.le]; ring
  let K : ℝ := Real.sqrt (C / (2 * Pplus))
  have hbound : IntervalIntegrable (fun P ↦ K * (Pplus - P) ^ (-1 / 2 : ℝ)) volume 0 Pplus := by
    have hsub := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := Pplus)
      (r := -1 / 2) (by norm_num)).comp_sub_left Pplus
    rw [sub_zero, sub_self] at hsub
    exact hsub.symm.const_mul K
  have hmeas : Measurable (turnIntegrand C) := by unfold turnIntegrand; fun_prop
  refine hbound.mono_fun' hmeas.aestronglyMeasurable ?_
  change ∀ᵐ P ∂volume.restrict (Ι 0 Pplus), ‖turnIntegrand C P‖ ≤ K * (Pplus - P) ^ (-1 / 2 : ℝ)
  rw [uIoc_of_le hP_pos.le, ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun P hP ↦ ?_
  rw [Real.norm_of_nonneg (by unfold turnIntegrand; positivity)]
  rcases eq_or_lt_of_le hP.2 with rfl | hPlt
  · have hrad0 : C - 2 * Real.sqrt (1 + Pplus ^ 2) = 0 := by
      rw [show 1 + Pplus ^ 2 = (C / 2) ^ 2 by rw [hP_sq]; ring, Real.sqrt_sq (by linarith)]
      ring
    simp [turnIntegrand, hrad0]
  · have hrad_lt : 1 + P ^ 2 < (C / 2) ^ 2 := by nlinarith [hP.1, hP_sq]
    have hsqrt_lt : Real.sqrt (1 + P ^ 2) < C / 2 :=
      Real.sqrt_lt' (by linarith) |>.mpr hrad_lt
    have hdiff_pos : 0 < C - 2 * Real.sqrt (1 + P ^ 2) := by linarith
    have hprod : (C - 2 * Real.sqrt (1 + P ^ 2)) * (C + 2 * Real.sqrt (1 + P ^ 2)) =
        4 * (Pplus ^ 2 - P ^ 2) := by
      have hsq : Real.sqrt (1 + P ^ 2) ^ 2 = 1 + P ^ 2 := Real.sq_sqrt (by positivity)
      linear_combination -4 * hsq - 4 * hP_sq
    have hdiff_ge : (2 * Pplus / C) * (Pplus - P) ≤ C - 2 * Real.sqrt (1 + P ^ 2) := by
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < C + 2 * Real.sqrt (1 + P ^ 2))
      calc (2 * Pplus / C) * (Pplus - P) * (C + 2 * Real.sqrt (1 + P ^ 2))
          ≤ (2 * Pplus / C) * (Pplus - P) * (2 * C) := by gcongr; linarith
        _ = 4 * Pplus * (Pplus - P) := by field_simp [show C ≠ 0 by linarith]; norm_num
        _ ≤ 4 * (Pplus ^ 2 - P ^ 2) := by nlinarith [hP.1, hPlt]
        _ = _ := hprod.symm
    have hsub_pos : 0 < Pplus - P := sub_pos.mpr hPlt
    have hK_eq : K * (Pplus - P) ^ (-1 / 2 : ℝ) =
        1 / Real.sqrt ((2 * Pplus / C) * (Pplus - P)) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hsub_pos.le,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity)]
      dsimp only [K]
      rw [← inv_div (2 * Pplus) C, Real.sqrt_inv]
      ring
    rw [hK_eq]; unfold turnIntegrand
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hdiff_ge)

/-- Equivalence between the singular turning-point period integral `plasmaPeriodInt C` and the
nonsingular trigonometric integral `plasmaPeriodTrig C` for `C > 2` (Section 3.1). -/
theorem plasmaPeriodInt_eq_plasmaPeriodTrig {C : ℝ} (hC : 2 < C) :
    plasmaPeriodInt C = plasmaPeriodTrig C := by
  let a : ℝ := C / 2 - 1
  have ha : 0 < a := by dsimp [a]; linarith
  let Pplus : ℝ := plasmaTurnP C
  have hP_pos : 0 < Pplus := by
    dsimp only [Pplus]; rw [plasmaTurnP_apply]
    have : 0 < C ^ 2 - 4 := by nlinarith
    positivity
  have hint_pos : IntervalIntegrable (turnIntegrand C) volume 0 Pplus :=
    turnIntegrand_intervalIntegrable hC
  have heven : ∀ P : ℝ, turnIntegrand C (-P) = turnIntegrand C P := fun P ↦ by simp [turnIntegrand]
  have hint_neg : IntervalIntegrable (turnIntegrand C) volume (-Pplus) 0 := by
    simpa [heven] using
      ((IntervalIntegrable.iff_comp_neg (a := 0) (b := Pplus)).mp hint_pos).symm
  have hsplit : plasmaPeriodInt C = 4 * ∫ P in (0 : ℝ)..Pplus, turnIntegrand C P := by
    rw [plasmaPeriodInt_def]
    change 2 * ∫ P in (-Pplus)..Pplus, turnIntegrand C P = _
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
    have hleft : ∫ P in (-Pplus)..(0 : ℝ), turnIntegrand C P =
        ∫ P in (0 : ℝ)..Pplus, turnIntegrand C P := by
      simpa [heven] using
        intervalIntegral.integral_comp_neg (a := -Pplus) (b := 0) (f := turnIntegrand C)
    rw [hleft]; ring
  let Pφ : ℝ → ℝ := fun φ ↦ Real.sqrt a * Real.sin φ * Real.sqrt (2 + a * Real.sin φ ^ 2)
  let Pφ' : ℝ → ℝ := fun φ ↦
    2 * Real.sqrt a * Real.cos φ * (1 + a * Real.sin φ ^ 2) / Real.sqrt (2 + a * Real.sin φ ^ 2)
  have hPφ_deriv : ∀ φ : ℝ, HasDerivAt Pφ (Pφ' φ) φ := fun φ ↦ by
    have hsin : HasDerivAt Real.sin (Real.cos φ) φ := Real.hasDerivAt_sin φ
    have hrad : 0 < 2 + a * Real.sin φ ^ 2 := by nlinarith [sq_nonneg (Real.sin φ)]
    have hsin2 : HasDerivAt (fun ψ ↦ 2 + a * Real.sin ψ ^ 2)
        (a * (2 * Real.sin φ * Real.cos φ)) φ := by
      convert ((hsin.pow 2).const_mul a).const_add 2 using 1; ring
    have hmul := (hsin.const_mul (Real.sqrt a)).mul (hsin2.sqrt hrad.ne')
    refine hmul.congr_deriv ?_
    dsimp only [Pφ']
    field_simp [(Real.sqrt_pos.mpr hrad).ne']
    rw [Real.sq_sqrt (by positivity)]; ring
  have hPφ_cont : Continuous Pφ' := by
    refine Continuous.div (by fun_prop) (Continuous.sqrt (by fun_prop)) fun φ ↦ ?_
    exact (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (Real.sin φ)])).ne'
  have htrig_id : ∀ φ ∈ Ico (0 : ℝ) (Real.pi / 2),
      0 < C - 2 * Real.sqrt (1 + Pφ φ ^ 2) ∧
      Real.sqrt (C - 2 * Real.sqrt (1 + Pφ φ ^ 2)) =
        Real.sqrt 2 * Real.sqrt a * Real.cos φ := fun φ hφ ↦ by
    have hcos : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    have hP2 : 1 + Pφ φ ^ 2 = (1 + a * Real.sin φ ^ 2) ^ 2 := by
      dsimp only [Pφ]
      rw [mul_pow, mul_pow, Real.sq_sqrt ha.le,
        Real.sq_sqrt (by nlinarith [sq_nonneg (Real.sin φ)])]
      ring
    have hsqrtP : Real.sqrt (1 + Pφ φ ^ 2) = 1 + a * Real.sin φ ^ 2 := by
      rw [hP2, Real.sqrt_sq (by nlinarith [sq_nonneg (Real.sin φ)])]
    have hdiff : C - 2 * Real.sqrt (1 + Pφ φ ^ 2) = 2 * a * Real.cos φ ^ 2 := by
      rw [hsqrtP]; dsimp only [a]; nlinarith [Real.sin_sq_add_cos_sq φ]
    refine ⟨by rw [hdiff]; positivity, ?_⟩
    rw [hdiff, mul_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_mul ha.le, Real.sqrt_sq hcos.le]
    ring
  have hsub_eq : ∀ b ∈ Ioo (0 : ℝ) (Real.pi / 2),
      ∫ φ in (0 : ℝ)..b, Real.sqrt 2 * trigIntegrand C φ =
        ∫ P in (0 : ℝ)..(Pφ b), turnIntegrand C P := fun b hb ↦ by
    have himg : ContinuousOn (turnIntegrand C) (Pφ '' uIcc 0 b) := by
      refine ContinuousOn.div continuousOn_const (ContinuousOn.sqrt ?_) fun P hP ↦ ?_
      · exact (continuous_const.sub (continuous_const.mul
          (Continuous.sqrt (by fun_prop)))).continuousOn
      · rcases hP with ⟨φ, hφ, rfl⟩
        rw [uIcc_of_le hb.1.le] at hφ
        exact (Real.sqrt_pos.mpr (htrig_id φ ⟨hφ.1, hφ.2.trans_lt hb.2⟩).1).ne'
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := b)
      (f := Pφ) (f' := Pφ') (g := turnIntegrand C)
      (fun φ _ ↦ hPφ_deriv φ) hPφ_cont.continuousOn himg
    have hPφ0 : Pφ 0 = 0 := by simp [Pφ]
    rw [hPφ0] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
    rw [uIcc_of_le hb.1.le] at hφ
    have hcos : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2.trans_lt hb.2⟩
    dsimp only [Function.comp_apply, turnIntegrand, Pφ', trigIntegrand]
    rw [(htrig_id φ ⟨hφ.1, hφ.2.trans_lt hb.2⟩).2,
      show (C / 2 - 1) = a from rfl]
    field_simp [hcos.ne', (Real.sqrt_pos.mpr ha).ne',
      (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne']
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hLHS : Tendsto (fun b ↦ ∫ φ in (0 : ℝ)..b, Real.sqrt 2 * trigIntegrand C φ)
      (𝓝[<] (Real.pi / 2))
      (𝓝 (∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sqrt 2 * trigIntegrand C φ)) :=
    (intervalIntegral.continuous_primitive (a := 0) fun x y ↦
      ((continuous_trigIntegrand hC.le).const_mul (Real.sqrt 2)).intervalIntegrable
        x y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hP_end : Pφ (Real.pi / 2) = Pplus := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp only [Pφ, Pplus]
    rw [Real.sin_pi_div_two, one_pow, mul_one, mul_one, ← Real.sqrt_mul ha.le, plasmaTurnP_apply]
    rw [show a * (2 + a) = (C ^ 2 - 4) / 4 by dsimp [a]; ring, Real.sqrt_div (by nlinarith), h4]
  have hRHS : Tendsto (fun b ↦ ∫ P in (0 : ℝ)..(Pφ b), turnIntegrand C P)
      (𝓝[<] (Real.pi / 2)) (𝓝 (∫ P in (0 : ℝ)..Pplus, turnIntegrand C P)) := by
    have hprim : ContinuousOn (fun u ↦ ∫ P in (0 : ℝ)..u, turnIntegrand C P) (Icc 0 Pplus) := by
      rw [← uIcc_of_le hP_pos.le]
      exact intervalIntegral.continuousOn_primitive_interval' hint_pos left_mem_uIcc
    have hP_tendsto : Tendsto Pφ (𝓝[<] (Real.pi / 2)) (𝓝[Icc 0 Pplus] Pplus) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcontP : Continuous Pφ := by unfold Pφ; fun_prop
        simpa [hP_end] using (hcontP.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2)] with b hb
        have hsin0 : 0 ≤ Real.sin b :=
          Real.sin_nonneg_of_nonneg_of_le_pi hb.1.le (by linarith [hb.2, Real.pi_pos])
        refine ⟨by dsimp only [Pφ]; positivity, ?_⟩
        rw [← hP_end]; dsimp only [Pφ]
        rw [Real.sin_pi_div_two, one_pow, mul_one, mul_one]
        have hsin1 : Real.sin b ≤ 1 := Real.sin_le_one b
        have hsq1 : Real.sin b ^ 2 ≤ 1 := Real.sin_sq_le_one b
        calc Real.sqrt a * Real.sin b * Real.sqrt (2 + a * Real.sin b ^ 2)
            ≤ Real.sqrt a * 1 * Real.sqrt (2 + a * 1) := by gcongr
          _ = Real.sqrt a * Real.sqrt (2 + a) := by rw [mul_one, mul_one]
    exact (hprim Pplus (right_mem_Icc.mpr hP_pos.le)).tendsto.comp hP_tendsto
  have hLHS' : Tendsto (fun b ↦ ∫ P in (0 : ℝ)..(Pφ b), turnIntegrand C P)
      (𝓝[<] (Real.pi / 2))
      (𝓝 (∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sqrt 2 * trigIntegrand C φ)) := by
    refine hLHS.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2)] with b hb
    exact hsub_eq b hb
  rw [hsplit, tendsto_nhds_unique hRHS hLHS', intervalIntegral.integral_const_mul,
    plasmaPeriodTrig_def]
  simp only [trigIntegrand]; ring

/-! ### Section 3.1: Periodicity of Characteristic Trajectories -/

private lemma trig_integral_period {C : ℝ} (hC : 2 ≤ C) (φ₀ : ℝ) :
    ∫ ψ in φ₀..(φ₀ + 2 * Real.pi), Real.sqrt 2 * trigIntegrand C ψ = plasmaPeriodTrig C := by
  let g : ℝ → ℝ := fun ψ ↦ Real.sqrt 2 * trigIntegrand C ψ
  have hg_cont : Continuous g := (continuous_trigIntegrand hC).const_mul (Real.sqrt 2)
  have hg_pi : ∀ ψ, g (ψ + Real.pi) = g ψ := fun ψ ↦ by simp [g, trigIntegrand, Real.sin_add_pi]
  have hg_2pi : ∀ ψ, g (ψ + 2 * Real.pi) = g ψ := fun ψ ↦ by
    rw [show ψ + 2 * Real.pi = (ψ + Real.pi) + Real.pi by ring, hg_pi, hg_pi]
  have hg_symm : ∀ ψ, g (Real.pi - ψ) = g ψ := fun ψ ↦ by simp [g, trigIntegrand, Real.sin_pi_sub]
  let F : ℝ → ℝ := fun x ↦ ∫ ψ in x..(x + 2 * Real.pi), g ψ
  have hF_deriv : ∀ x : ℝ, HasDerivAt F 0 x := fun x ↦ by
    have hF_eq : F = fun y ↦ (∫ ψ in (0 : ℝ)..(y + 2 * Real.pi), g ψ) -
        (∫ ψ in (0 : ℝ)..y, g ψ) := by
      ext y; exact (intervalIntegral.integral_interval_sub_left
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    rw [hF_eq]
    have h1 := ((hg_cont.integral_hasStrictDerivAt 0 (x + 2 * Real.pi)).hasDerivAt).comp x
      ((hasDerivAt_id x).add_const (2 * Real.pi))
    have h2 := (hg_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
    simpa [hg_2pi x, mul_one, sub_self] using h1.fun_sub h2
  have hF_const : F φ₀ = F 0 := is_const_of_deriv_eq_zero
    (fun x ↦ (hF_deriv x).differentiableAt) (fun x ↦ (hF_deriv x).deriv) φ₀ 0
  have hsplit1 : F 0 = (∫ ψ in (0 : ℝ)..Real.pi, g ψ) +
      ∫ ψ in Real.pi..(2 * Real.pi), g ψ := by
    dsimp [F]; rw [zero_add]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have h2nd : ∫ ψ in Real.pi..(2 * Real.pi), g ψ = ∫ ψ in (0 : ℝ)..Real.pi, g ψ := by
    simpa [zero_add, two_mul, hg_pi] using
      (intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := Real.pi)).symm
  have hsplit2 : ∫ ψ in (0 : ℝ)..Real.pi, g ψ =
      (∫ ψ in (0 : ℝ)..(Real.pi / 2), g ψ) + ∫ ψ in (Real.pi / 2)..Real.pi, g ψ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have hsymm_int : ∫ ψ in (Real.pi / 2)..Real.pi, g ψ =
      ∫ ψ in (0 : ℝ)..(Real.pi / 2), g ψ := by
    simpa [hg_symm, sub_zero, sub_half] using
      (intervalIntegral.integral_comp_sub_left g Real.pi (a := 0) (b := Real.pi / 2)).symm
  change F φ₀ = plasmaPeriodTrig C
  rw [hF_const, hsplit1, h2nd, ← two_mul, hsplit2, hsymm_int, ← two_mul, plasmaPeriodTrig_def]
  simp only [g, trigIntegrand, intervalIntegral.integral_const_mul]; ring

private lemma exists_sin_cos_eq {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ φ : ℝ, Real.sin φ = x ∧ Real.cos φ = y := by
  have hx_sq : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  have hsqrt : Real.sqrt (1 - x ^ 2) = |y| := by
    rw [show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  have hx_bd : -1 ≤ x ∧ x ≤ 1 := abs_le.mp (by
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_one]; exact hx_sq)
  by_cases hy : 0 ≤ y
  · refine ⟨Real.arcsin x, Real.sin_arcsin hx_bd.1 hx_bd.2, ?_⟩
    rw [Real.cos_arcsin, hsqrt, abs_of_nonneg hy]
  · have hy' : y < 0 := lt_of_not_ge hy
    refine ⟨Real.pi - Real.arcsin x, ?_, ?_⟩
    · rw [Real.sin_pi_sub, Real.sin_arcsin hx_bd.1 hx_bd.2]
    · rw [Real.cos_pi_sub, Real.cos_arcsin, hsqrt, abs_of_neg hy', neg_neg]

private lemma char_energy_const {P E ρ : ℝ → ℝ} (hsol : IsCharSolOn univ P E ρ) :
    ∀ θ : ℝ, 2 * Real.sqrt (1 + P θ ^ 2) + E θ ^ 2 =
      2 * Real.sqrt (1 + P 0 ^ 2) + E 0 ^ 2 := by
  let H : ℝ → ℝ := fun θ ↦ 2 * Real.sqrt (1 + P θ ^ 2) + E θ ^ 2
  have hH : ∀ θ : ℝ, HasDerivAt H 0 θ := fun θ ↦ by
    obtain ⟨hP, hE, _⟩ := (isCharSolOn_iff.mp hsol) θ (mem_univ θ)
    rw [hasDerivWithinAt_univ] at hP hE
    have h1 : 0 < 1 + P θ ^ 2 := by positivity
    have hP2 : HasDerivAt (fun t ↦ 1 + P t ^ 2) (2 * P θ ^ 1 * (-E θ)) θ :=
      ((hP.pow 2).const_add 1).congr_deriv (by simp)
    refine ((hP2.sqrt h1.ne').const_mul 2 |>.add (hE.pow 2)).congr_deriv ?_
    rw [relVel_apply]; field_simp [(Real.sqrt_pos.mpr h1).ne']; ring
  intro θ
  exact is_const_of_deriv_eq_zero (fun x ↦ (hH x).differentiableAt) (fun x ↦ (hH x).deriv) θ 0

private lemma ode_eq_of_zero {u₁ u₂ : ℝ → ℝ × ℝ} {v : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hv : ∀ t : ℝ, LipschitzWith 1 (v t))
    (hu₁ : ∀ t : ℝ, HasDerivAt u₁ (v t (u₁ t)) t)
    (hu₂ : ∀ t : ℝ, HasDerivAt u₂ (v t (u₂ t)) t) (hu0 : u₁ 0 = u₂ 0) :
    ∀ θ : ℝ, u₁ θ = u₂ θ := by
  have hfwd : ∀ (f g : ℝ → ℝ × ℝ) (w : ℝ → ℝ × ℝ → ℝ × ℝ), (∀ t, LipschitzWith 1 (w t)) →
      (∀ t, HasDerivAt f (w t (f t)) t) → (∀ t, HasDerivAt g (w t (g t)) t) → f 0 = g 0 →
      ∀ t : ℝ, 0 ≤ t → f t = g t := fun f g w hw hf hg h0 t ht ↦ by
    have hdist := dist_le_of_trajectories_ODE (a := 0) (b := t) (δ := 0) hw
      (continuous_iff_continuousAt.mpr fun s ↦ (hf s).continuousAt).continuousOn
      (fun s _ ↦ (hf s).hasDerivWithinAt)
      (continuous_iff_continuousAt.mpr fun s ↦ (hg s).continuousAt).continuousOn
      (fun s _ ↦ (hg s).hasDerivWithinAt) (by simp [h0]) t ⟨ht, le_rfl⟩
    rw [zero_mul] at hdist
    exact dist_le_zero.mp hdist
  intro θ
  rcases le_total 0 θ with hθ | hθ
  · exact hfwd u₁ u₂ v hv hu₁ hu₂ hu0 θ hθ
  · let vr : ℝ → ℝ × ℝ → ℝ × ℝ := fun t u ↦ -(v (-t) u)
    have hvr : ∀ t, LipschitzWith 1 (vr t) := fun t ↦ LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa [vr, dist_neg_neg] using (hv (-t)).dist_le_mul a b
    have hw₁ : ∀ t, HasDerivAt (fun s ↦ u₁ (-s)) (vr t (u₁ (-t))) t := fun t ↦
      ((hu₁ (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp [vr])
    have hw₂ : ∀ t, HasDerivAt (fun s ↦ u₂ (-s)) (vr t (u₂ (-t))) t := fun t ↦
      ((hu₂ (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp [vr])
    simpa using hfwd (fun s ↦ u₁ (-s)) (fun s ↦ u₂ (-s)) vr hvr hw₁ hw₂
      (by simp [hu0]) (-θ) (by linarith)

/-- Exact periodicity of any global characteristic trajectory `(P, E)` solving `IsCharSolOn univ`
with energy `C = 2 √(1 + P(0)²) + E(0)² > 2` (Section 3.1). -/
theorem char_periodic_of_isCharSolOn {P E ρ : ℝ → ℝ}
    (hsol : IsCharSolOn univ P E ρ)
    (hC : 2 < 2 * Real.sqrt (1 + P 0 ^ 2) + E 0 ^ 2) :
    ∀ θ : ℝ,
      P (θ + plasmaPeriodTrig (2 * Real.sqrt (1 + P 0 ^ 2) + E 0 ^ 2)) = P θ ∧
      E (θ + plasmaPeriodTrig (2 * Real.sqrt (1 + P 0 ^ 2) + E 0 ^ 2)) = E θ := by
  let C : ℝ := 2 * Real.sqrt (1 + P 0 ^ 2) + E 0 ^ 2
  let a : ℝ := C / 2 - 1
  have ha : 0 < a := by dsimp [a, C]; linarith
  have hH : ∀ θ : ℝ, 2 * Real.sqrt (1 + P θ ^ 2) + E θ ^ 2 = C := char_energy_const hsol
  have hgamma : ∀ θ : ℝ, 1 ≤ Real.sqrt (1 + P θ ^ 2) := fun θ ↦ by
    simpa [relGamma_apply] using one_le_relGamma (P θ)
  let X : ℝ → ℝ := fun θ ↦ P θ / Real.sqrt (Real.sqrt (1 + P θ ^ 2) + 1)
  let Y : ℝ → ℝ := fun θ ↦ E θ / Real.sqrt 2
  let ω : ℝ → ℝ := fun θ ↦ Real.sqrt (2 + X θ ^ 2) / (Real.sqrt 2 * (1 + X θ ^ 2))
  have hX_sq : ∀ θ : ℝ, X θ ^ 2 = Real.sqrt (1 + P θ ^ 2) - 1 := fun θ ↦ by
    have hu : 0 < Real.sqrt (1 + P θ ^ 2) + 1 := by linarith [hgamma θ]
    have hP2 : P θ ^ 2 = (Real.sqrt (1 + P θ ^ 2) - 1) * (Real.sqrt (1 + P θ ^ 2) + 1) := by
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + P θ ^ 2)]
    dsimp only [X]; rw [div_pow, Real.sq_sqrt hu.le, div_eq_iff hu.ne', ← hP2]
  have hXY_circ : ∀ θ : ℝ, X θ ^ 2 + Y θ ^ 2 = a := fun θ ↦ by
    rw [hX_sq θ]; dsimp only [Y, a]
    rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]; linarith [hH θ]
  have hPE_rec : ∀ θ : ℝ, P θ = X θ * Real.sqrt (2 + X θ ^ 2) ∧ E θ = Real.sqrt 2 * Y θ :=
    fun θ ↦ by
      have hu : 0 < Real.sqrt (1 + P θ ^ 2) + 1 := by linarith [hgamma θ]
      have h2X : 2 + X θ ^ 2 = Real.sqrt (1 + P θ ^ 2) + 1 := by linarith [hX_sq θ]
      refine ⟨?_, ?_⟩
      · dsimp only [X]; rw [h2X]; field_simp [(Real.sqrt_pos.mpr hu).ne']
      · dsimp only [Y]; field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne']
  have hXY_deriv : ∀ θ : ℝ, HasDerivAt X (-Y θ * ω θ) θ ∧ HasDerivAt Y (X θ * ω θ) θ :=
    fun θ ↦ by
      obtain ⟨hP, hE, _⟩ := (isCharSolOn_iff.mp hsol) θ (mem_univ θ)
      rw [hasDerivWithinAt_univ] at hP hE
      have h1P : 0 < 1 + P θ ^ 2 := by positivity
      have hu_pos : 0 < Real.sqrt (1 + P θ ^ 2) + 1 := by linarith [hgamma θ]
      have h2X : 2 + X θ ^ 2 = Real.sqrt (1 + P θ ^ 2) + 1 := by linarith [hX_sq θ]
      have h1X : 1 + X θ ^ 2 = Real.sqrt (1 + P θ ^ 2) := by linarith [hX_sq θ]
      have hP2_deriv : HasDerivAt (fun t ↦ 1 + P t ^ 2) (2 * P θ ^ 1 * (-E θ)) θ :=
        ((hP.pow 2).const_add 1).congr_deriv (by simp)
      have hX_d := hP.div (((hP2_deriv.sqrt h1P.ne').add_const 1).sqrt hu_pos.ne')
        (Real.sqrt_pos.mpr hu_pos).ne'
      refine ⟨hX_d.congr_deriv ?_, (hE.div_const (Real.sqrt 2)).congr_deriv ?_⟩
      · dsimp only [Y, ω]; rw [h2X, h1X]
        field_simp [(Real.sqrt_pos.mpr h1P).ne', (Real.sqrt_pos.mpr hu_pos).ne',
          (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne']
        rw [show Real.sqrt (Real.sqrt (1 + P θ ^ 2) + 1) ^ 4 =
          (Real.sqrt (Real.sqrt (1 + P θ ^ 2) + 1) ^ 2) ^ 2 by ring,
          Real.sq_sqrt hu_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linear_combination -2 * E θ * Real.sq_sqrt h1P.le
      · dsimp only [ω]; rw [h1X, (hPE_rec θ).1, relVel_apply]
        field_simp [(Real.sqrt_pos.mpr h1P).ne',
          (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne']
  have hunit0 : (X 0 / Real.sqrt a) ^ 2 + (-Y 0 / Real.sqrt a) ^ 2 = 1 := by
    rw [div_pow (X 0), div_pow (-Y 0), Real.sq_sqrt ha.le, ← add_div, neg_sq,
      hXY_circ 0, div_self ha.ne']
  obtain ⟨φ₀, hsinφ₀, hcosφ₀⟩ := exists_sin_cos_eq hunit0
  have hω_cont : Continuous ω := by
    have hX_cont : Continuous X := continuous_iff_continuousAt.mpr fun t ↦
      (hXY_deriv t).1.continuousAt
    refine Continuous.div (Continuous.sqrt (by fun_prop)) (by fun_prop) fun t ↦ by positivity
  let φ : ℝ → ℝ := fun θ ↦ φ₀ + ∫ s in (0 : ℝ)..θ, ω s
  have hφ_deriv : ∀ θ : ℝ, HasDerivAt φ (ω θ) θ := fun θ ↦
    ((hω_cont.integral_hasStrictDerivAt 0 θ).hasDerivAt.const_add φ₀).congr_deriv (by simp)
  have hφ0 : φ 0 = φ₀ := by simp [φ]
  have hXY_trig : ∀ θ : ℝ, X θ = Real.sqrt a * Real.sin (φ θ) ∧
      Y θ = -Real.sqrt a * Real.cos (φ θ) := by
    let D : ℝ → ℝ := fun θ ↦
      (X θ - Real.sqrt a * Real.sin (φ θ)) ^ 2 + (Y θ + Real.sqrt a * Real.cos (φ θ)) ^ 2
    have hD_deriv : ∀ θ : ℝ, HasDerivAt D 0 θ := fun θ ↦ by
      have hu := (hXY_deriv θ).1.sub (((Real.hasDerivAt_sin (φ θ)).comp θ
        (hφ_deriv θ)).const_mul (Real.sqrt a))
      have hv := (hXY_deriv θ).2.add (((Real.hasDerivAt_cos (φ θ)).comp θ
        (hφ_deriv θ)).const_mul (Real.sqrt a))
      refine ((hu.pow 2).add (hv.pow 2)).congr_deriv ?_
      dsimp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply]; ring
    have hD0 : D 0 = 0 := by
      have ha_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
      dsimp only [D]; rw [hφ0, hsinφ₀, hcosφ₀]
      have hX0 : X 0 = Real.sqrt a * (X 0 / Real.sqrt a) := by field_simp [ha_ne]
      have hY0 : -Y 0 = Real.sqrt a * (-Y 0 / Real.sqrt a) := by field_simp [ha_ne]
      rw [← hX0, ← hY0]; ring
    intro θ
    have hDθ : D θ = 0 := (is_const_of_deriv_eq_zero (fun t ↦ (hD_deriv t).differentiableAt)
      (fun t ↦ (hD_deriv t).deriv) θ 0).trans hD0
    have ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hDθ
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), by linarith [sq_eq_zero_iff.mp h2]⟩
  have hω_lb : ∀ θ : ℝ, 1 / (1 + a) ≤ ω θ := fun θ ↦ by
    have hX2_le : X θ ^ 2 ≤ a := by linarith [hXY_circ θ, sq_nonneg (Y θ)]
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by positivity)
    calc 1 / (1 + a) = Real.sqrt 2 / (Real.sqrt 2 * (1 + a)) := by field_simp [hs2.ne']
      _ ≤ Real.sqrt (2 + X θ ^ 2) / (Real.sqrt 2 * (1 + X θ ^ 2)) := by
        gcongr; linarith [sq_nonneg (X θ)]
  let θ₁ : ℝ := (1 + a) * (2 * Real.pi)
  have hθ₁_pos : 0 < θ₁ := by positivity
  have hφ_grow : φ₀ + 2 * Real.pi ≤ φ θ₁ := by
    have hdiff := mul_sub_le_image_sub_of_le_deriv (fun t ↦ (hφ_deriv t).differentiableAt)
      (fun t ↦ by rw [(hφ_deriv t).deriv]; exact hω_lb t) hθ₁_pos.le
    rw [hφ0] at hdiff
    have heq : 1 / (1 + a) * (θ₁ - 0) = 2 * Real.pi := by
      dsimp only [θ₁]; field_simp [show 1 + a ≠ 0 by linarith]; ring
    linarith
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt
  obtain ⟨T_per, _, hφ_T⟩ := intermediate_value_Icc hθ₁_pos.le hφ_cont.continuousOn
    ⟨by linarith [hφ0, Real.pi_pos], hφ_grow⟩
  have hT_eq : T_per = plasmaPeriodTrig C := by
    let g : ℝ → ℝ := fun ψ ↦ Real.sqrt 2 * trigIntegrand C ψ
    have hcomp := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := T_per)
      (f := φ) (f' := ω) (g := g) (fun t _ ↦ hφ_deriv t) hω_cont.continuousOn
      ((continuous_trigIntegrand hC.le).const_mul (Real.sqrt 2))
    have hid : ∀ t : ℝ, g (φ t) * ω t = 1 := fun t ↦ by
      have hXt : X t ^ 2 = a * Real.sin (φ t) ^ 2 := by
        rw [(hXY_trig t).1, mul_pow, Real.sq_sqrt ha.le]
      dsimp only [g, trigIntegrand, ω, a]
      rw [show (C / 2 - 1) * Real.sin (φ t) ^ 2 = a * Real.sin (φ t) ^ 2 from rfl, ← hXt]
      field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne',
        (show 1 + X t ^ 2 ≠ 0 by positivity),
        (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 + X t ^ 2)).ne']
    have hleft : ∫ t in (0 : ℝ)..T_per, (g ∘ φ) t * ω t = T_per := by
      simp_rw [Function.comp_apply, hid]; simp
    rw [hleft, hφ0, hφ_T] at hcomp
    simpa [g] using hcomp.trans (trig_integral_period hC.le φ₀)
  have hPE_T : P T_per = P 0 ∧ E T_per = E 0 := by
    have hXT : X T_per = X 0 := by
      rw [(hXY_trig T_per).1, (hXY_trig 0).1, hφ_T, hφ0, Real.sin_add_two_pi]
    have hYT : Y T_per = Y 0 := by
      rw [(hXY_trig T_per).2, (hXY_trig 0).2, hφ_T, hφ0, Real.cos_add_two_pi]
    simp only [(hPE_rec T_per).1, (hPE_rec 0).1, (hPE_rec T_per).2, (hPE_rec 0).2, hXT, hYT,
      and_self]
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ u ↦ (-u.2, relVel u.1)
  have hv_lip : ∀ t : ℝ, LipschitzWith 1 (v t) := fun _ ↦
    LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
      rw [Prod.dist_eq, Prod.dist_eq]; simp only [NNReal.coe_one, one_mul]
      refine max_le (le_trans ?_ (le_max_right _ _)) (le_trans ?_ (le_max_left _ _))
      · dsimp only [v]; rw [Real.dist_eq, neg_sub_neg, abs_sub_comm, Real.dist_eq]
      · dsimp only [v]; simpa [one_mul] using lipschitzWith_relVel.dist_le_mul u₁.1 u₂.1
  let u₁ : ℝ → ℝ × ℝ := fun s ↦ (P s, E s)
  have hu₁ : ∀ t : ℝ, HasDerivAt u₁ (v t (u₁ t)) t := fun t ↦ by
    obtain ⟨hP, hE, _⟩ := (isCharSolOn_iff.mp hsol) t (mem_univ t)
    exact (hasDerivWithinAt_univ.mp hP).prodMk (hasDerivWithinAt_univ.mp hE)
  have hu := ode_eq_of_zero (u₁ := u₁) (u₂ := fun s ↦ u₁ (s + T_per)) hv_lip hu₁
    (fun t ↦ ((hu₁ (t + T_per)).scomp t ((hasDerivAt_id t).add_const T_per)).congr_deriv
      (by simp [v, u₁]))
    (by simp [u₁, hPE_T.1, hPE_T.2])
  intro θ; rw [← hT_eq]
  exact ⟨congrArg Prod.fst (hu θ).symm, congrArg Prod.snd (hu θ).symm⟩

/-! ### Section 3.2: Comments 1 and 2 on `sufficientConditionExpr` -/

/-- Section 3.2 Comment 1: for every `n ≥ 1`, `sufficientConditionExpr n P₀ E₀ ρ > 1/2`
whenever `|P₀ ρ|`, `|E₀ ρ|`, `|P₀' ρ|`, and `|E₀' ρ|` are sufficiently small. -/
theorem comment1_near_equilibrium (n : ℕ) :
    ∃ δ > 0, ∀ (P₀ E₀ : ℝ → ℝ) (ρ : ℝ),
      |P₀ ρ| < δ → |E₀ ρ| < δ → |deriv P₀ ρ| < δ → |deriv E₀ ρ| < δ →
        (1 / 2 : ℝ) < sufficientConditionExpr n P₀ E₀ ρ := by
  let k : ℝ × ℝ → ℝ := fun q ↦ 8 / (2 * Real.sqrt (1 + q.1 ^ 2) + q.2 ^ 2) ^ 3
  let F : ℝ × ℝ × ℝ × ℝ → ℝ := fun x ↦
    k (x.1, x.2.1) ^ (n - 1) * (1 - x.2.2.2) ^ 2 - x.2.2.2 ^ 2 / k (x.1, x.2.1) - x.2.2.1 ^ 2
  have hk0 : k (0, 0) = 1 := by norm_num [k]
  have hF0 : F 0 = 1 := by simp [F, hk0]
  have hk_cont : ContinuousAt k (0, 0) := by
    refine ContinuousAt.div continuousAt_const (ContinuousAt.pow ?_ 3) (by norm_num)
    exact (ContinuousAt.mul continuousAt_const
      (ContinuousAt.sqrt (by fun_prop))).add (by fun_prop)
  have hF_cont : ContinuousAt F 0 := by
    have hk_comp : ContinuousAt (fun x : ℝ × ℝ × ℝ × ℝ ↦ k (x.1, x.2.1)) 0 :=
      ContinuousAt.comp (g := k) (f := fun x : ℝ × ℝ × ℝ × ℝ ↦ (x.1, x.2.1))
        hk_cont (by fun_prop)
    exact (((hk_comp.pow (n - 1)).mul (by fun_prop)).sub
      (ContinuousAt.div (by fun_prop) hk_comp (by simp [hk0]))).sub (by fun_prop)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hF_cont (1 / 2) (by norm_num)
  refine ⟨δ, hδ_pos, fun P₀ E₀ ρ hP hE hp he ↦ ?_⟩
  have hdist : dist (P₀ ρ, E₀ ρ, deriv P₀ ρ, deriv E₀ ρ) 0 < δ := by
    simp only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨hP, hE, hp, he⟩
  have hval := hδ hdist
  rw [hF0, Real.dist_eq, abs_lt] at hval
  have hFeq : F (P₀ ρ, E₀ ρ, deriv P₀ ρ, deriv E₀ ρ) = sufficientConditionExpr n P₀ E₀ ρ := by
    simp [F, k, sufficientConditionExpr_apply, plasmaKMin_apply, plasmaC_apply]
  linarith

/-- Section 3.2 Comment 2: in the non-relativistic limit `K_- = 1`, `sufficientConditionExpr > 0`
reduces to `p₀² + 2 e₀ - 1 < 0`. -/
theorem comment2_nonrel_limit (n : ℕ) (P₀ E₀ : ℝ → ℝ) (ρ : ℝ)
    (hk : plasmaKMin P₀ E₀ ρ = 1) :
    sufficientConditionExpr n P₀ E₀ ρ > 0 ↔
      (deriv P₀ ρ) ^ 2 + 2 * deriv E₀ ρ - 1 < 0 := by
  rw [sufficientConditionExpr_apply, hk, one_pow, div_one]
  constructor <;> intro h <;> linarith

/-! ### Section 3.3: Gaussian Laser Pulse Profile -/

/-- Exact `HasDerivAt` for the Gaussian electric field profile `gaussianE0` (`\eqref{cd1p}`). -/
theorem hasDerivAt_gaussianE0 (aStar ρStar ρ : ℝ) :
    HasDerivAt (gaussianE0 aStar ρStar)
      ((aStar / ρStar) ^ 2 * (1 - 4 * ρ ^ 2 / ρStar ^ 2) *
        Real.exp (-2 * ρ ^ 2 / ρStar ^ 2)) ρ := by
  have hexp_in : HasDerivAt (fun x : ℝ ↦ -2 * x ^ 2 / ρStar ^ 2)
      (-2 * (2 * ρ ^ 1) / ρStar ^ 2) ρ :=
    ((hasDerivAt_pow 2 ρ).const_mul (-2)).div_const (ρStar ^ 2)
  have hmul := ((hasDerivAt_id ρ).const_mul ((aStar / ρStar) ^ 2)).mul hexp_in.exp
  have hfun : ((fun y ↦ (aStar / ρStar) ^ 2 * id y) *
      fun x ↦ Real.exp (-2 * x ^ 2 / ρStar ^ 2)) = gaussianE0 aStar ρStar := by
    ext x; simp [gaussianE0_apply]
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  by_cases hρStar : ρStar = 0
  · simp [hρStar]
  · field_simp [hρStar]; simp only [id]; ring

/-- Exact derivative of the Gaussian electric field profile `gaussianE0` (`\eqref{cd1p}`). -/
theorem deriv_gaussianE0 (aStar ρStar ρ : ℝ) :
    deriv (gaussianE0 aStar ρStar) ρ =
      (aStar / ρStar) ^ 2 * (1 - 4 * ρ ^ 2 / ρStar ^ 2) *
        Real.exp (-2 * ρ ^ 2 / ρStar ^ 2) :=
  (hasDerivAt_gaussianE0 aStar ρStar ρ).deriv

/-- Root characterization for the Gaussian pulse (`P₀ = 0`, `E₀ = gaussianE0 aStar ρStar`) in
Section 3.3: `K_-^n (1 - e₀)² - e₀² = 0 ↔ 1 - e₀ = e₀ (1 + E₀² / 2)^{3n/2}`. -/
theorem gaussian_pulse_root_iff {ρ : ℝ} {n : ℕ}
    {P₀ E₀ : ℝ → ℝ} (hP₀ : P₀ ρ = 0) (he₀ : deriv E₀ ρ ∈ Ioo 0 1) :
    plasmaKMin P₀ E₀ ρ ^ n * (1 - deriv E₀ ρ) ^ 2 - (deriv E₀ ρ) ^ 2 = 0 ↔
      1 - deriv E₀ ρ = deriv E₀ ρ * (1 + E₀ ρ ^ 2 / 2) ^ ((3 * n : ℝ) / 2) := by
  let u : ℝ := 1 + E₀ ρ ^ 2 / 2
  have hu : 0 < u := by dsimp [u]; positivity
  have hK : plasmaKMin P₀ E₀ ρ = (u ^ 3)⁻¹ := by
    rw [plasmaKMin_apply, plasmaC_apply, hP₀]
    have hC : 2 * Real.sqrt (1 + 0 ^ 2) + E₀ ρ ^ 2 = 2 * u := by dsimp [u]; norm_num; ring
    rw [hC, mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num]
    field_simp
  let R : ℝ := u ^ ((3 * n : ℝ) / 2)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hu _
  have hKn : plasmaKMin P₀ E₀ ρ ^ n = (R ^ 2)⁻¹ := by
    rw [hK, inv_pow, ← pow_mul]; congr 1; dsimp only [R]
    rw [← Real.rpow_natCast u (3 * n), ← Real.rpow_natCast (u ^ ((3 * n : ℝ) / 2)) 2,
      ← Real.rpow_mul hu.le]
    congr 1; push_cast; ring
  let e₀ := deriv E₀ ρ
  change plasmaKMin P₀ E₀ ρ ^ n * (1 - e₀) ^ 2 - e₀ ^ 2 = 0 ↔ 1 - e₀ = e₀ * R
  rw [hKn]
  have hsq_eq : (R ^ 2)⁻¹ * (1 - e₀) ^ 2 - e₀ ^ 2 = 0 ↔ (1 - e₀) ^ 2 = (e₀ * R) ^ 2 := by
    rw [sub_eq_zero, inv_mul_eq_iff_eq_mul₀ (pow_pos hR_pos 2).ne']
    constructor <;> intro h <;> linarith [show (e₀ * R) ^ 2 = e₀ ^ 2 * R ^ 2 by ring]
  rw [hsq_eq]
  exact sq_eq_sq₀ (sub_pos.mpr he₀.2).le (mul_pos he₀.1 hR_pos).le

/-- Specialization of `gaussian_pulse_root_iff` to the explicit Gaussian pulse (`\eqref{cd1p}`). -/
theorem gaussianE0_pulse_root_iff {aStar ρStar ρ : ℝ} {n : ℕ}
    (he₀ : deriv (gaussianE0 aStar ρStar) ρ ∈ Ioo 0 1) :
    plasmaKMin (fun _ ↦ 0) (gaussianE0 aStar ρStar) ρ ^ n *
        (1 - deriv (gaussianE0 aStar ρStar) ρ) ^ 2 -
        (deriv (gaussianE0 aStar ρStar) ρ) ^ 2 = 0 ↔
      1 - deriv (gaussianE0 aStar ρStar) ρ =
        deriv (gaussianE0 aStar ρStar) ρ *
          (1 + gaussianE0 aStar ρStar ρ ^ 2 / 2) ^ ((3 * n : ℝ) / 2) :=
  gaussian_pulse_root_iff rfl he₀

private lemma log_one_add_bounds {w : ℝ} (hw : 0 < w) :
    w / (1 + w) ≤ Real.log (1 + w) ∧ Real.log (1 + w) ≤ w := by
  have h1w : 0 < 1 + w := by linarith
  have hfrac : 1 - (1 + w)⁻¹ = w / (1 + w) := by field_simp [h1w.ne']; ring
  exact ⟨by simpa [hfrac] using Real.one_sub_inv_le_log_of_pos h1w,
    by linarith [Real.log_le_sub_one_of_pos h1w]⟩

/-- Exact logarithmic formula for `n` and rigorous asymptotic sandwich bounds around
`(4 / 3) * (1 - 2 e₀) / (E₀² e₀)` for the Gaussian pulse root equation (Section 3.3). -/
theorem gaussian_pulse_n_estimate {n : ℕ} {e₀ E₀ : ℝ}
    (he₀_pos : 0 < e₀) (he₀_lt : e₀ < 1 / 2) (hE₀_sq : 0 < E₀ ^ 2)
    (hroot : 1 - e₀ = e₀ * (1 + E₀ ^ 2 / 2) ^ ((3 * n : ℝ) / 2)) :
    (n : ℝ) = (2 / 3 : ℝ) * Real.log ((1 - e₀) / e₀) / Real.log (1 + E₀ ^ 2 / 2) ∧
    (4 / 3 : ℝ) * (1 - 2 * e₀) / (E₀ ^ 2 * (1 - e₀)) ≤ (n : ℝ) ∧
    (n : ℝ) ≤ (4 / 3 : ℝ) * (1 - 2 * e₀) * (1 + E₀ ^ 2 / 2) / (E₀ ^ 2 * e₀) ∧
    (4 / 3 : ℝ) * (1 - 2 * e₀) / (E₀ ^ 2 * (1 - e₀)) ≤
      (4 / 3 : ℝ) * (1 - 2 * e₀) / (E₀ ^ 2 * e₀) ∧
    (4 / 3 : ℝ) * (1 - 2 * e₀) / (E₀ ^ 2 * e₀) ≤
      (4 / 3 : ℝ) * (1 - 2 * e₀) * (1 + E₀ ^ 2 / 2) / (E₀ ^ 2 * e₀) := by
  have hv_pos : 0 < E₀ ^ 2 / 2 := by linarith
  have h1v_pos : 0 < 1 + E₀ ^ 2 / 2 := by linarith
  have hlog_v_pos : 0 < Real.log (1 + E₀ ^ 2 / 2) := Real.log_pos (by linarith)
  have hdiv : (1 - e₀) / e₀ = (1 + E₀ ^ 2 / 2) ^ ((3 * n : ℝ) / 2) := by
    rw [div_eq_iff he₀_pos.ne']; linarith
  have hn_eq : (n : ℝ) = (2 / 3 : ℝ) * Real.log ((1 - e₀) / e₀) / Real.log (1 + E₀ ^ 2 / 2) := by
    rw [hdiv, Real.log_rpow h1v_pos, show (2 / 3 : ℝ) * (3 * (n : ℝ) / 2 *
      Real.log (1 + E₀ ^ 2 / 2)) = (n : ℝ) * Real.log (1 + E₀ ^ 2 / 2) by ring]
    exact (mul_div_cancel_right₀ (n : ℝ) hlog_v_pos.ne').symm
  let u : ℝ := (1 - 2 * e₀) / e₀
  have hu_pos : 0 < u := div_pos (by linarith) he₀_pos
  have h1u : 1 + u = (1 - e₀) / e₀ := by dsimp only [u]; field_simp [he₀_pos.ne']; ring
  obtain ⟨hlog_u_lb, hlog_u_ub⟩ := log_one_add_bounds hu_pos
  obtain ⟨hlog_v_lb, hlog_v_ub⟩ := log_one_add_bounds hv_pos
  have h1e₀_pos : 0 < 1 - e₀ := by linarith
  have hn_lb : (4 / 3 : ℝ) * (1 - 2 * e₀) / (E₀ ^ 2 * (1 - e₀)) ≤ (n : ℝ) := by
    rw [hn_eq, ← h1u]
    have hnum : u / (1 + u) = (1 - 2 * e₀) / (1 - e₀) := by
      rw [h1u]; dsimp only [u]; field_simp [he₀_pos.ne', h1e₀_pos.ne']
    have h1 : (2 / 3 : ℝ) * (u / (1 + u)) / (E₀ ^ 2 / 2) ≤
        (2 / 3 : ℝ) * Real.log (1 + u) / Real.log (1 + E₀ ^ 2 / 2) :=
      div_le_div₀ (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
        (mul_le_mul_of_nonneg_left hlog_u_lb (by norm_num)) hlog_v_pos hlog_v_ub
    have h2 : (2 / 3 : ℝ) * (u / (1 + u)) / (E₀ ^ 2 / 2) =
        (4 / 3 : ℝ) * (1 - 2 * e₀) / (E₀ ^ 2 * (1 - e₀)) := by
      rw [hnum]; field_simp [hE₀_sq.ne', h1e₀_pos.ne']; ring
    linarith
  have hn_ub : (n : ℝ) ≤ (4 / 3 : ℝ) * (1 - 2 * e₀) * (1 + E₀ ^ 2 / 2) / (E₀ ^ 2 * e₀) := by
    rw [hn_eq, ← h1u]
    have h1 : (2 / 3 : ℝ) * Real.log (1 + u) / Real.log (1 + E₀ ^ 2 / 2) ≤
        (2 / 3 : ℝ) * u / ((E₀ ^ 2 / 2) / (1 + E₀ ^ 2 / 2)) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog_u_ub (by norm_num))
        (div_pos hv_pos h1v_pos) hlog_v_lb
    have h2 : (2 / 3 : ℝ) * u / ((E₀ ^ 2 / 2) / (1 + E₀ ^ 2 / 2)) =
        (4 / 3 : ℝ) * (1 - 2 * e₀) * (1 + E₀ ^ 2 / 2) / (E₀ ^ 2 * e₀) := by
      dsimp only [u]; field_simp [he₀_pos.ne', hE₀_sq.ne', h1v_pos.ne']; ring
    linarith
  refine ⟨hn_eq, hn_lb, hn_ub, ?_, ?_⟩
  · have hpos : 0 ≤ (4 / 3 : ℝ) * (1 - 2 * e₀) := by linarith
    gcongr; linarith
  · have h1 : (4 / 3 : ℝ) * (1 - 2 * e₀) ≤ (4 / 3 : ℝ) * (1 - 2 * e₀) * (1 + E₀ ^ 2 / 2) := by
      nlinarith
    gcongr

end

end

end Papers.arxiv_2510_16613
