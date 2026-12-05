module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialing Han, Yu-Ning Li, "Approximate
   Factor Model with S-vine Copula Structure", arXiv:2508.11619 (v1),
   https://arxiv.org/abs/2508.11619v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11619.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration

/-!
# Analytic, Moment, and Bandwidth Helpers for Non-Vacuity (`arxiv-2508.11619`)

This module provides the compactly supported $C^2$ bump density `rhoBump` and probability measure
`nuBump`, a universal $(1 + \delta)$-log-density moment bound, a fourth-moment bound for sums of
bounded mean-zero independent random variables, and an explicit `Assumption2` + rate-regime witness
used in `NonVacuityK1`, `NonVacuityK2`, and the asymptotic counterexamples.
-/

public section

noncomputable section

open scoped BigOperators Topology Matrix Interval ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2508_11619

/-! ### 1. Compactly Supported `C^2` Bump Density `rhoBump` and Measure `nuBump` -/

private def rhoBumpPoly (x : ℝ) : ℝ :=
  (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3

private def rhoBumpDerivPoly (x : ℝ) : ℝ :=
  -(105 / 16 : ℝ) * x * (1 - x ^ 2) ^ 2

private def rhoBumpDeriv2Poly (x : ℝ) : ℝ :=
  (105 / 16 : ℝ) * (1 - x ^ 2) * (5 * x ^ 2 - 1)

/-- Symmetric compactly supported $C^2$ probability density on `[-1, 1]`. -/
def rhoBump (x : ℝ) : ℝ :=
  if |x| ≤ 1 then rhoBumpPoly x else 0

theorem rhoBump_def (x : ℝ) :
    rhoBump x = if |x| ≤ 1 then (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3 else 0 := (rfl)

@[simp]
lemma rhoBump_apply (x : ℝ) :
    rhoBump x = if |x| ≤ 1 then (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3 else 0 := (rfl)

lemma rhoBump_nonneg (x : ℝ) : 0 ≤ rhoBump x := by
  rw [rhoBump_apply]; split_ifs with hx
  · have h1 : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one x).mpr hx)
    positivity
  · rfl

lemma rhoBump_le (x : ℝ) : rhoBump x ≤ 35 / 32 := by
  rw [rhoBump_apply]; split_ifs with hx
  · have h0 : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one x).mpr hx)
    have hpow : (1 - x ^ 2) ^ 3 ≤ 1 := pow_le_one₀ h0 (sub_le_self 1 (sq_nonneg x))
    nlinarith
  · norm_num

lemma rhoBump_neg (x : ℝ) : rhoBump (-x) = rhoBump x := by simp [rhoBump_apply]

lemma rhoBump_eq_zero_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) : rhoBump x = 0 :=
  rhoBump_apply x ▸ ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hx h).elim

lemma support_rhoBump_subset : Function.support rhoBump ⊆ Set.Icc (-1) 1 := by
  intro x hx; by_contra hnot
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  exact hx (rhoBump_eq_zero_of_one_lt_abs (lt_abs.mpr
    (hnot.elim (fun h ↦ Or.inr (by linarith)) Or.inl)))

private lemma hasDerivAt_ite_abs_le_one {P Q : ℝ → ℝ}
    (hPQ : ∀ t, HasDerivAt P (Q t) t) (hP1 : P 1 = 0) (hPm1 : P (-1) = 0)
    (hQ1 : Q 1 = 0) (hQm1 : Q (-1) = 0) (x : ℝ) :
    HasDerivAt (fun t ↦ if |t| ≤ 1 then P t else 0) (if |x| ≤ 1 then Q x else 0) x := by
  rcases lt_trichotomy |x| 1 with hx | hx | hx
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hx.le).elim]
    exact (hPQ x).congr_of_eventuallyEq <|
      Filter.Eventually.mono ((isOpen_lt continuous_abs continuous_const).mem_nhds hx)
        fun t ht ↦ ite_eq_left_iff.mpr fun hn ↦ (hn ht.le).elim
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hx.le).elim]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hx with rfl | rfl
    · rw [hQ1]; refine hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨?_, ?_⟩
      · have hs := (hPQ 1).tendsto_slope; rw [hQ1] at hs
        refine (hs.mono_left (nhdsLT_le_nhdsNE 1)).congr' ?_
        exact Filter.Eventually.mono (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)) fun t ht ↦ by
          simp [slope, abs_le.mpr ⟨ht.1.le, ht.2.le⟩, hP1]
      · refine tendsto_const_nhds.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ ?_)
        have hn : ¬ |t| ≤ 1 := fun hle ↦ by linarith [(abs_le.mp hle).2, Set.mem_Ioi.mp ht]
        simp [slope, hn, hP1]
    · rw [hQm1]; refine hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨?_, ?_⟩
      · refine tendsto_const_nhds.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ ?_)
        have hn : ¬ |t| ≤ 1 := fun hle ↦ by linarith [(abs_le.mp hle).1, Set.mem_Iio.mp ht]
        simp [slope, hn, hPm1]
      · have hs := (hPQ (-1)).tendsto_slope; rw [hQm1] at hs
        refine (hs.mono_left (nhdsGT_le_nhdsNE (-1))).congr' ?_
        exact Filter.Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)) fun t ht ↦ by
          simp [slope, abs_le.mpr ⟨ht.1.le, ht.2.le⟩, hPm1]
  · rw [ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt hx hle).elim]
    exact (hasDerivAt_const x 0).congr_of_eventuallyEq <|
      Filter.Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds hx)
        fun t ht ↦ ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt ht hle).elim

private lemma continuous_ite_abs_le_one {Q : ℝ → ℝ}
    (hQ : Continuous Q) (hQ1 : Q 1 = 0) (hQm1 : Q (-1) = 0) :
    Continuous (fun x : ℝ ↦ if |x| ≤ 1 then Q x else 0) := by
  refine Continuous.if_le hQ continuous_const continuous_abs continuous_const fun x hx ↦ ?_
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hx with rfl | rfl <;> simp [hQ1, hQm1]

private lemma hasDerivAt_rhoBump (x : ℝ) :
    HasDerivAt rhoBump (if |x| ≤ 1 then rhoBumpDerivPoly x else 0) x :=
  hasDerivAt_ite_abs_le_one (P := rhoBumpPoly) (Q := rhoBumpDerivPoly) (fun t ↦ by
    have hd := (((hasDerivAt_id' t).fun_pow 2 |>.const_sub 1).fun_pow 3).const_mul (35 / 32 : ℝ)
    exact hd.congr_deriv (by simp [rhoBumpDerivPoly]; ring))
    (by norm_num [rhoBumpPoly]) (by norm_num [rhoBumpPoly])
    (by norm_num [rhoBumpDerivPoly]) (by norm_num [rhoBumpDerivPoly]) x

private lemma hasDerivAt_rhoBumpDeriv (x : ℝ) :
    HasDerivAt (fun t ↦ if |t| ≤ 1 then rhoBumpDerivPoly t else 0)
      (if |x| ≤ 1 then rhoBumpDeriv2Poly x else 0) x :=
  hasDerivAt_ite_abs_le_one (P := rhoBumpDerivPoly) (Q := rhoBumpDeriv2Poly) (fun t ↦ by
    have h1 := (hasDerivAt_id' t).const_mul (-(105 / 16 : ℝ))
    have h2 := ((hasDerivAt_id' t).fun_pow 2 |>.const_sub 1).fun_pow 2
    exact (h1.mul h2).congr_deriv (by simp [rhoBumpDeriv2Poly]; ring))
    (by norm_num [rhoBumpDerivPoly]) (by norm_num [rhoBumpDerivPoly])
    (by norm_num [rhoBumpDeriv2Poly]) (by norm_num [rhoBumpDeriv2Poly]) x

private lemma deriv_rhoBump_eq (x : ℝ) :
    deriv rhoBump x = if |x| ≤ 1 then rhoBumpDerivPoly x else 0 :=
  (hasDerivAt_rhoBump x).deriv

lemma abs_deriv_rhoBump_le (x : ℝ) : |deriv rhoBump x| ≤ 105 / 16 := by
  rw [deriv_rhoBump_eq]; split_ifs with hx
  · have h0 : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one x).mpr hx)
    have h1 : (1 - x ^ 2) ^ 2 ≤ 1 := pow_le_one₀ h0 (sub_le_self 1 (sq_nonneg x))
    dsimp [rhoBumpDerivPoly]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 - x ^ 2) ^ 2),
      show |-(105 / 16 : ℝ)| = 105 / 16 from by norm_num]
    nlinarith [abs_nonneg x]
  · norm_num

lemma contDiff_rhoBump : ContDiff ℝ 2 rhoBump := by
  have hd2 : Continuous (fun x : ℝ ↦ if |x| ≤ 1 then rhoBumpDeriv2Poly x else 0) :=
    continuous_ite_abs_le_one
      (by change Continuous fun x : ℝ ↦ (105 / 16 : ℝ) * (1 - x ^ 2) * (5 * x ^ 2 - 1); fun_prop)
      (by norm_num [rhoBumpDeriv2Poly]) (by norm_num [rhoBumpDeriv2Poly])
  have hd1 : ContDiff ℝ 1 (fun t : ℝ ↦ if |t| ≤ 1 then rhoBumpDerivPoly t else 0) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_rhoBumpDeriv x).differentiableAt, ?_⟩
    rwa [show deriv (fun t : ℝ ↦ if |t| ≤ 1 then rhoBumpDerivPoly t else 0) =
        fun x : ℝ ↦ if |x| ≤ 1 then rhoBumpDeriv2Poly x else 0 from
      funext fun x ↦ (hasDerivAt_rhoBumpDeriv x).deriv]
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_rhoBump x).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rwa [show deriv rhoBump = fun t : ℝ ↦ if |t| ≤ 1 then rhoBumpDerivPoly t else 0 from
    funext deriv_rhoBump_eq]

lemma continuous_rhoBump : Continuous rhoBump := contDiff_rhoBump.continuous

private lemma integral_mul_rhoBump_eq_interval (f : ℝ → ℝ) :
    ∫ x : ℝ, f x * rhoBump x = ∫ x in (-1 : ℝ)..1, f x * rhoBump x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
  rcases hx with hx | hx
  · rcases eq_or_lt_of_le hx with rfl | hlt
    · norm_num [rhoBump_apply]
    · rw [rhoBump_eq_zero_of_one_lt_abs (lt_abs.mpr (Or.inr (by linarith))), mul_zero]
  · rw [rhoBump_eq_zero_of_one_lt_abs (lt_abs.mpr (Or.inl hx)), mul_zero]

private lemma integral_poly_mul_rhoBump (P F : ℝ → ℝ) (hP : Continuous P)
    (hF : ∀ x, HasDerivAt F (P x * rhoBumpPoly x) x) :
    ∫ x : ℝ, P x * rhoBump x = F 1 - F (-1) := by
  have hcongr : ∫ x in (-1 : ℝ)..1, P x * rhoBump x = ∫ x in (-1 : ℝ)..1, P x * rhoBumpPoly x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      dsimp only [rhoBumpPoly]
      rw [rhoBump_apply, ite_eq_left_iff.mpr fun hn ↦ (hn (abs_le.mpr hx)).elim]
  have hcont : Continuous (fun x ↦ P x * rhoBumpPoly x) :=
    hP.mul (by change Continuous fun x : ℝ ↦ (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3; fun_prop)
  rw [integral_mul_rhoBump_eq_interval, hcongr]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hF x) (hcont.intervalIntegrable _ _)

lemma integral_rhoBump : ∫ x : ℝ, rhoBump x = 1 := by
  let F : ℝ → ℝ := fun x ↦ (35 / 32 : ℝ) * (x - x ^ 3 + (3 / 5) * x ^ 5 - (1 / 7) * x ^ 7)
  have h := integral_poly_mul_rhoBump (fun _ ↦ 1) F continuous_const fun x ↦
    (((((hasDerivAt_id' x).sub ((hasDerivAt_id' x).fun_pow 3)).add
      (((hasDerivAt_id' x).fun_pow 5).const_mul (3 / 5))).sub
      (((hasDerivAt_id' x).fun_pow 7).const_mul (1 / 7))).const_mul (35 / 32 : ℝ)).congr_deriv
      (by simp [rhoBumpPoly]; ring)
  simpa using h.trans (by norm_num [F])

private lemma integral_id_mul_rhoBump : ∫ x : ℝ, x * rhoBump x = 0 := by
  let F : ℝ → ℝ := fun x ↦
    (35 / 32 : ℝ) * ((1 / 2) * x ^ 2 - (3 / 4) * x ^ 4 + (3 / 6) * x ^ 6 - (1 / 8) * x ^ 8)
  rw [integral_poly_mul_rhoBump (fun x ↦ x) F continuous_id fun x ↦
    ((((((hasDerivAt_id' x).fun_pow 2).const_mul (1 / 2)).sub
      (((hasDerivAt_id' x).fun_pow 4).const_mul (3 / 4))).add
      (((hasDerivAt_id' x).fun_pow 6).const_mul (3 / 6))).sub
      (((hasDerivAt_id' x).fun_pow 8).const_mul (1 / 8)) |>.const_mul (35 / 32 : ℝ)).congr_deriv
      (by simp [rhoBumpPoly]; ring)]
  norm_num [F]

private lemma integral_sq_mul_rhoBump : ∫ x : ℝ, x ^ 2 * rhoBump x = 1 / 9 := by
  let F : ℝ → ℝ := fun x ↦
    (35 / 32 : ℝ) * ((1 / 3) * x ^ 3 - (3 / 5) * x ^ 5 + (3 / 7) * x ^ 7 - (1 / 9) * x ^ 9)
  rw [integral_poly_mul_rhoBump (fun x ↦ x ^ 2) F (continuous_id.pow 2) fun x ↦
    ((((((hasDerivAt_id' x).fun_pow 3).const_mul (1 / 3)).sub
      (((hasDerivAt_id' x).fun_pow 5).const_mul (3 / 5))).add
      (((hasDerivAt_id' x).fun_pow 7).const_mul (3 / 7))).sub
      (((hasDerivAt_id' x).fun_pow 9).const_mul (1 / 9)) |>.const_mul (35 / 32 : ℝ)).congr_deriv
      (by simp [rhoBumpPoly]; ring)]
  norm_num [F]

/-- Probability measure on `ℝ` with Lebesgue density `rhoBump`. -/
def nuBump : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (rhoBump x))

theorem nuBump_def :
    nuBump = volume.withDensity (fun x ↦ ENNReal.ofReal (rhoBump x)) := (rfl)

lemma isProbabilityMeasure_nuBump : IsProbabilityMeasure nuBump := by
  constructor; rw [nuBump, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable rhoBump volume := continuous_rhoBump.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_rhoBump_subset)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall rhoBump_nonneg),
    integral_rhoBump, ENNReal.ofReal_one]

lemma nullSingletonClass_nuBump : NullSingletonClass nuBump :=
  ⟨fun x ↦ (withDensity_absolutelyContinuous volume _) (measure_singleton x)⟩

lemma nuBump_ae_abs_le_one : ∀ᵐ x ∂nuBump, |x| ≤ 1 := by
  rw [ae_iff, show {x : ℝ | ¬ |x| ≤ 1} = {x : ℝ | 1 < |x|} from by ext; simp]
  have hm : MeasurableSet {x : ℝ | 1 < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [nuBump, withDensity_apply _ hm, setLIntegral_congr_fun hm fun x hx ↦ by
    change 1 < |x| at hx
    rw [rhoBump_eq_zero_of_one_lt_abs hx, ENNReal.ofReal_zero], lintegral_zero]

private lemma integral_nuBump {f : ℝ → ℝ} :
    ∫ x, f x ∂nuBump = ∫ x, rhoBump x * f x ∂volume := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (rhoBump x)) :=
    ENNReal.measurable_ofReal.comp continuous_rhoBump.measurable
  rw [nuBump, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (rhoBump_nonneg x)])

lemma integral_id_nuBump : ∫ x, x ∂nuBump = 0 := by
  rw [integral_nuBump]; simpa [mul_comm] using integral_id_mul_rhoBump

lemma integral_sq_nuBump : ∫ x, x ^ 2 ∂nuBump = 1 / 9 := by
  rw [integral_nuBump]; simpa [mul_comm] using integral_sq_mul_rhoBump

lemma nuBump_map_neg : nuBump.map Neg.neg = nuBump := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, nuBump,
    withDensity_apply _ (hs.preimage measurable_neg), withDensity_apply _ hs]
  have hneg := Real.map_volume_mul_left (a := (-1 : ℝ)) (by norm_num)
  have hneg1 : (fun x : ℝ ↦ (-1 : ℝ) * x) = Neg.neg := by ext x; ring
  rw [hneg1, abs_inv, abs_neg, abs_one, inv_one, ENNReal.ofReal_one, one_smul] at hneg
  conv_rhs => rw [← hneg, Measure.restrict_map measurable_neg hs]
  rw [show (fun x ↦ ENNReal.ofReal (rhoBump x)) = ENNReal.ofReal ∘ rhoBump from rfl,
    lintegral_map (ENNReal.measurable_ofReal.comp continuous_rhoBump.measurable) measurable_neg]
  simp only [Function.comp_apply, rhoBump_neg]; rfl

/-! ### 2. Universal Log-Moment Bound and 4th-Moment Bound for Independent Sums -/

lemma mul_abs_log_sq_le_sixteen {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    u * |Real.log u| ^ 2 ≤ 16 := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  rcases le_or_gt 1 u with hu1 | hu1
  · have hlog1 : Real.log u ≤ 1 := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    have hsq : |Real.log u| ^ 2 ≤ 1 := by
      rw [abs_of_nonneg (Real.log_nonneg hu1)]
      exact (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr ⟨by linarith [Real.log_nonneg hu1], hlog1⟩)
    nlinarith
  · let v : ℝ := u⁻¹
    have hv_pos : 0 < v := inv_pos.mpr hu_pos
    have hv1 : 1 < v := (one_lt_inv₀ hu_pos).mpr hu1
    let w : ℝ := Real.sqrt (Real.sqrt v)
    have hw_pos : 0 < w := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hv_pos)
    have hw4 : w ^ 4 = v := by
      dsimp [w]; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
        Real.sq_sqrt (Real.sqrt_nonneg v), Real.sq_sqrt hv_pos.le]
    have hlog_eq : |Real.log u| = 4 * Real.log w := by
      rw [abs_of_neg (Real.log_neg hu_pos hu1), ← Real.log_inv, show u⁻¹ = v from rfl, ← hw4,
        Real.log_pow]; norm_num
    have hlog_b : Real.log w ≤ w := (Real.log_le_sub_one_of_pos hw_pos).trans (by linarith)
    have hsq : |Real.log u| ^ 2 ≤ 16 * w ^ 2 := by have := abs_nonneg (Real.log u); nlinarith
    have hw2_le_v : w ^ 2 ≤ v := by
      dsimp [w]; rw [Real.sq_sqrt (Real.sqrt_nonneg v)]
      exact Real.sqrt_le_iff.mpr ⟨hv_pos.le, le_self_pow₀ hv1.le two_ne_zero⟩
    have huv : u * w ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left hw2_le_v hu0).trans_eq (mul_inv_cancel₀ hu_pos.ne')
    calc u * |Real.log u| ^ 2 ≤ u * (16 * w ^ 2) := mul_le_mul_of_nonneg_left hsq hu0
      _ = 16 * (u * w ^ 2) := by ring
      _ ≤ 16 := by linarith

lemma proj_log_moment_of_density {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} (hZ : Measurable Z) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hg2 : ∀ x, g x ≤ 2)
    {M : ℝ} (hM : 0 ≤ M) (hsupp : ∀ x, M < |x| → g x = 0)
    (hmap : μ.map Z = volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) :
    Integrable (fun ω ↦ |Real.log (g (Z ω))| ^ (1 + (1 : ℝ))) μ ∧
      ∫ ω, |Real.log (g (Z ω))| ^ (1 + (1 : ℝ)) ∂μ ≤ 32 * M := by
  have h11 : (1 + (1 : ℝ)) = (2 : ℕ) := by norm_num
  let f : ℝ → ℝ := fun x ↦ |Real.log (g x)| ^ (1 + (1 : ℝ))
  have hnn : ∀ x, 0 ≤ f x := fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hf_m : Measurable f :=
    (continuous_abs.measurable.comp (Real.measurable_log.comp hg_meas)).pow_const _
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ∂volume ≤
      ENNReal.ofReal (32 * M) := by
    have hpt : ∀ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ≤
        Set.indicator (Set.Icc (-M) M) (fun _ ↦ (16 : ℝ≥0∞)) x := fun x ↦ by
      by_cases hx : x ∈ Set.Icc (-M) M
      · rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (hnn x)]
        have hle : f x * g x ≤ 16 := by
          dsimp [f]; rw [h11, Real.rpow_natCast, mul_comm]
          exact mul_abs_log_sq_le_sixteen (hg0 x) (hg2 x)
        exact (ENNReal.ofReal_le_ofReal hle).trans (by norm_num)
      · have hgt : M < |x| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
          exact lt_abs.mpr (hx.elim (fun h ↦ Or.inr (by linarith)) Or.inl)
        simp [Set.indicator_of_notMem hx, hsupp x hgt]
    calc ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ∂volume
        ≤ ∫⁻ x, Set.indicator (Set.Icc (-M) M) (fun _ ↦ (16 : ℝ≥0∞)) x ∂volume :=
          lintegral_mono hpt
      _ = 16 * volume (Set.Icc (-M) M) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
      _ = ENNReal.ofReal (32 * M) := by
          rw [Real.volume_Icc, show (16 : ℝ≥0∞) = ENNReal.ofReal 16 from by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  have hwd_eq : (fun x : ℝ ↦ ENNReal.ofReal (g x)) = ENNReal.ofReal ∘ g := rfl
  have hint_wd : Integrable f (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
    refine ⟨hf_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, hwd_eq, lintegral_withDensity_eq_lintegral_mul₀'
      (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable hf_m.eNorm.aemeasurable]
    have heq : ∫⁻ a, ((ENNReal.ofReal ∘ g) * fun x ↦ ‖f x‖ₑ) a ∂volume =
        ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ∂volume :=
      lintegral_congr_ae (Filter.Eventually.of_forall fun a ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (hnn a), mul_comm])
    exact heq ▸ hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · change Integrable (f ∘ Z) μ
    rwa [← integrable_map_measure hf_m.aestronglyMeasurable hZ.aemeasurable, hmap]
  · change ∫ ω, f (Z ω) ∂μ ≤ 32 * M
    rw [← integral_map hZ.aemeasurable hf_m.aestronglyMeasurable, hmap]
    have hlhs : ∫⁻ x, ENNReal.ofReal (f x) ∂(volume.withDensity (ENNReal.ofReal ∘ g)) =
        ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ∂volume :=
      (lintegral_withDensity_eq_lintegral_mul₀'
        (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable
        (ENNReal.measurable_ofReal.comp hf_m).aemeasurable).trans <|
        lintegral_congr_ae (Filter.Eventually.of_forall fun a ↦ by simp [mul_comm])
    rw [← ENNReal.toReal_ofReal (integral_nonneg hnn),
      ofReal_integral_eq_lintegral_ofReal hint_wd (Filter.Eventually.of_forall hnn), hwd_eq, hlhs]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

lemma integral_sum_pow_two_and_four_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) (hY_ind : iIndepFun Y μ)
    {B : ℝ} (hB0 : 0 ≤ B) (hY_bound : ∀ i ω, |Y i ω| ≤ B)
    (hY_mean : ∀ i, ∫ ω, Y i ω ∂μ = 0) (N : ℕ) :
    ∫ ω, (∑ i : Fin N, Y i.1 ω) ^ 2 ∂μ ≤ B ^ 2 * (N : ℝ) ∧
      ∫ ω, (∑ i : Fin N, Y i.1 ω) ^ 4 ∂μ ≤ 3 * B ^ 4 * (N : ℝ) ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    let S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, Y i.1 ω
    have hS_m : Measurable S := Finset.measurable_sum _ fun i _ ↦ hY_meas i.1
    have hS_b : ∀ ω, |S ω| ≤ (n : ℝ) * B := fun ω ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ hY_bound i.1 ω).trans_eq (by simp)
    have hS_int (k : ℕ) : Integrable (fun ω ↦ S ω ^ k) μ :=
      (integrable_const (((n : ℝ) * B) ^ k)).mono' (hS_m.pow_const k).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hS_b ω) k)
    have hYi_int (i k : ℕ) : Integrable (fun ω ↦ Y i ω ^ k) μ :=
      (integrable_const (B ^ k)).mono' ((hY_meas i).pow_const k).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hY_bound i ω) k)
    have hSY_ind : S ⟂ᵢ[μ] Y n := by
      have hset := hY_ind.indepFun_finset (Finset.range n) {n} (by simp) hY_meas
      have h1 : Measurable (fun f : ↥(Finset.range n) → ℝ ↦
          ∑ i : Fin n, f ⟨i.1, Finset.mem_range.mpr i.2⟩) :=
        Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _
      simpa [Function.comp_def, S] using hset.comp h1 (measurable_pi_apply ⟨n, by simp⟩)
    have hS_mean : ∫ ω, S ω ∂μ = 0 := by
      dsimp [S]; rw [integral_finsetSum _ fun i _ ↦ by simpa using hYi_int i.1 1]; simp [hY_mean]
    have hSn_eq (ω : Ω) : (∑ i : Fin (n + 1), Y i.1 ω) = S ω + Y n ω := by
      rw [Fin.sum_univ_castSucc]; rfl
    have hY_pow_le (k : ℕ) : ∫ ω, (Y n ω) ^ (2 * k) ∂μ ≤ B ^ (2 * k) :=
      (integral_mono (hYi_int n (2 * k)) (integrable_const (B ^ (2 * k))) fun ω ↦ by
        rw [pow_mul, ← sq_abs (Y n ω), ← pow_mul]
        exact pow_le_pow_left₀ (abs_nonneg _) (hY_bound n ω) (2 * k)).trans_eq (by simp)
    have hpi (k l : ℕ) : Integrable (fun ω ↦ S ω ^ k * Y n ω ^ l) μ :=
      (integrable_const (((n : ℝ) * B) ^ k * B ^ l)).mono'
        ((hS_m.pow_const k).mul ((hY_meas n).pow_const l)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hS_b ω) k)
            (pow_le_pow_left₀ (abs_nonneg _) (hY_bound n ω) l) (by positivity) (by positivity))
    have hpe (k l : ℕ) : ∫ ω, S ω ^ k * Y n ω ^ l ∂μ = (∫ ω, S ω ^ k ∂μ) * ∫ ω, Y n ω ^ l ∂μ :=
      (hSY_ind.comp (measurable_id.pow_const k)
        (measurable_id.pow_const l)).integral_fun_mul_eq_mul_integral
        (hS_m.pow_const k).aestronglyMeasurable ((hY_meas n).pow_const l).aestronglyMeasurable
    have hSY11 : ∫ ω, S ω * Y n ω ∂μ = 0 := by simpa using (hpe 1 1).trans (by simp [hY_mean n])
    have hSY31 : ∫ ω, S ω ^ 3 * Y n ω ∂μ = 0 := by simpa using (hpe 3 1).trans (by simp [hY_mean n])
    have hSY13 : ∫ ω, S ω * Y n ω ^ 3 ∂μ = 0 := by simpa using (hpe 1 3).trans (by simp [hS_mean])
    have hsq_eq : ∫ ω, (S ω + Y n ω) ^ 2 ∂μ = ∫ ω, S ω ^ 2 ∂μ + ∫ ω, Y n ω ^ 2 ∂μ := by
      have hi11 : Integrable (fun ω ↦ 2 * (S ω * Y n ω)) μ := by simpa using (hpi 1 1).const_mul 2
      have hadd1 := integral_add (hS_int 2) (hi11.add (hYi_int n 2))
      have hadd2 := integral_add hi11 (hYi_int n 2)
      simp only [Pi.add_apply] at hadd1 hadd2
      rw [show (fun ω ↦ (S ω + Y n ω) ^ 2) = fun ω ↦ S ω ^ 2 + (2 * (S ω * Y n ω) + Y n ω ^ 2)
          from funext fun _ ↦ by ring]
      rw [hadd1, hadd2, integral_const_mul, hSY11]; simp
    have h4_eq : ∫ ω, (S ω + Y n ω) ^ 4 ∂μ =
        ∫ ω, S ω ^ 4 ∂μ + 6 * ((∫ ω, S ω ^ 2 ∂μ) * ∫ ω, Y n ω ^ 2 ∂μ) + ∫ ω, Y n ω ^ 4 ∂μ := by
      have hi31 : Integrable (fun ω ↦ 4 * (S ω ^ 3 * Y n ω)) μ := by
        simpa using (hpi 3 1).const_mul 4
      have hi22 : Integrable (fun ω ↦ 6 * (S ω ^ 2 * Y n ω ^ 2)) μ := (hpi 2 2).const_mul 6
      have hi13 : Integrable (fun ω ↦ 4 * (S ω * Y n ω ^ 3)) μ := by
        simpa using (hpi 1 3).const_mul 4
      have hadd1 := integral_add (hS_int 4) (hi31.add (hi22.add (hi13.add (hYi_int n 4))))
      have hadd2 := integral_add hi31 (hi22.add (hi13.add (hYi_int n 4)))
      have hadd3 := integral_add hi22 (hi13.add (hYi_int n 4))
      have hadd4 := integral_add hi13 (hYi_int n 4)
      simp only [Pi.add_apply] at hadd1 hadd2 hadd3 hadd4
      rw [show (fun ω ↦ (S ω + Y n ω) ^ 4) = fun ω ↦ S ω ^ 4 + (4 * (S ω ^ 3 * Y n ω) +
          (6 * (S ω ^ 2 * Y n ω ^ 2) + (4 * (S ω * Y n ω ^ 3) + Y n ω ^ 4)))
          from funext fun _ ↦ by ring]
      rw [hadd1, hadd2, hadd3, hadd4, integral_const_mul, integral_const_mul, integral_const_mul,
        hSY31, hSY13, hpe 2 2]
      ring
    refine ⟨?_, ?_⟩
    · simp_rw [hSn_eq, hsq_eq]
      calc ∫ ω, S ω ^ 2 ∂μ + ∫ ω, Y n ω ^ 2 ∂μ ≤ B ^ 2 * (n : ℝ) + B ^ 2 :=
            add_le_add ih.1 (by simpa using hY_pow_le 1)
        _ = B ^ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    · simp_rw [hSn_eq, h4_eq]
      have hS2_nn : 0 ≤ ∫ ω, S ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have h6 : 6 * ((∫ ω, S ω ^ 2 ∂μ) * ∫ ω, Y n ω ^ 2 ∂μ) ≤ 6 * ((B ^ 2 * n) * B ^ 2) := by
        gcongr
        · exact ih.1
        · simpa using hY_pow_le 1
      calc ∫ ω, S ω ^ 4 ∂μ + 6 * ((∫ ω, S ω ^ 2 ∂μ) * ∫ ω, Y n ω ^ 2 ∂μ) + ∫ ω, Y n ω ^ 4 ∂μ
          ≤ 3 * B ^ 4 * (n : ℝ) ^ 2 + 6 * ((B ^ 2 * n) * B ^ 2) + B ^ 4 :=
            add_le_add (add_le_add ih.2 h6) (by simpa using hY_pow_le 2)
        _ ≤ B ^ 4 * (3 * (n : ℝ) ^ 2 + 6 * n + 3) := by linarith [pow_nonneg hB0 4]
        _ = 3 * B ^ 4 * ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring

/-! ### 3. Rate Sequences and `Assumption 2` Witness -/

/-- Canonical sample-length sequence `T_m = (m + 2)^5`. -/
def TSeq (m : ℕ) : ℕ := (m + 2) ^ 5

theorem TSeq_def (m : ℕ) : TSeq m = (m + 2) ^ 5 := (rfl)

/-- Canonical cross-sectional size sequence `N_m = (m + 2)^15`. -/
def NSeq (m : ℕ) : ℕ := (m + 2) ^ 15

theorem NSeq_def (m : ℕ) : NSeq m = (m + 2) ^ 15 := (rfl)

/-- Canonical kernel bandwidth sequence `b_m = T_m^{-1/4}`. -/
def bSeq (m : ℕ) : ℝ := (TSeq m : ℝ) ^ (-(1 / 4 : ℝ))

theorem bSeq_def (m : ℕ) : bSeq m = (TSeq m : ℝ) ^ (-(1 / 4 : ℝ)) := (rfl)

lemma tendsto_TSeq_real : Tendsto (fun m : ℕ ↦ (TSeq m : ℝ)) atTop atTop :=
  ((tendsto_pow_atTop (by omega : 5 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr'
    (Filter.Eventually.of_forall fun m ↦ by dsimp [Function.comp_def, TSeq]; push_cast; rfl)

lemma assumption2_witness : Assumption2 atTop TSeq rhoBump bSeq := by
  refine ⟨contDiff_rhoBump, rhoBump_neg, rhoBump_nonneg, integral_rhoBump,
    support_rhoBump_subset, ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun m ↦ Real.rpow_pos_of_pos (by dsimp [TSeq]; positivity) _
  · exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_TSeq_real
  · have hratio : (fun x : ℝ ↦ (Real.log x) ^ 2 / x ^ (1 / 2 : ℝ)) =ᶠ[atTop]
        fun x : ℝ ↦ (Real.log x / x ^ (1 / 4 : ℝ)) ^ 2 := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hx]; norm_num
    have hlog0 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
    have hlog2 : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (by simpa using hlog0.pow 2 :
        Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / 4 : ℝ)) ^ 2) atTop (𝓝 0)).congr' hratio.symm
    have hpos : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 2 / x ^ (1 / 2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (sq_pos_of_pos (Real.log_pos hx)) (Real.rpow_pos_of_pos (by linarith) _)
    refine ((Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_iff.mpr ⟨hlog2, hpos⟩)).comp tendsto_TSeq_real).congr'
      (Filter.Eventually.of_forall fun m ↦ ?_)
    have hTpos : (0 : ℝ) < (TSeq m : ℝ) := by dsimp [TSeq]; positivity
    simp only [Function.comp_apply, bSeq]
    calc (Real.log (TSeq m : ℝ) ^ 2 / (TSeq m : ℝ) ^ (1 / 2 : ℝ))⁻¹
        = (TSeq m : ℝ) ^ (1 : ℝ) * (TSeq m : ℝ) ^ (-(1 / 2 : ℝ)) /
            (Real.log (TSeq m : ℝ)) ^ 2 := by
          rw [inv_div, ← Real.rpow_add hTpos]; norm_num
      _ = (TSeq m : ℝ) * ((TSeq m : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 /
            (Real.log (TSeq m : ℝ)) ^ 2 := by
          rw [Real.rpow_one, ← Real.rpow_natCast ((TSeq m : ℝ) ^ (-(1 / 4 : ℝ))) 2,
            ← Real.rpow_mul hTpos.le]
          norm_num

lemma rates_isMuchLess :
    IsMuchLess atTop (fun m ↦ (TSeq m : ℝ) ^ (4 / (4 : ℝ) + 1)) (fun m ↦ (NSeq m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (NSeq m : ℝ)) (fun m ↦ Real.exp ((TSeq m : ℝ) ^ (1 / 5 : ℝ))) := by
  rw [isMuchLess_iff, isMuchLess_iff]
  have hbase : Tendsto (fun m : ℕ ↦ (m : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine ⟨⟨Filter.Eventually.of_forall fun m ↦
      ⟨by dsimp [TSeq]; positivity, by dsimp [NSeq]; positivity⟩, ?_⟩,
    ⟨Filter.Eventually.of_forall fun m ↦ ⟨by dsimp [NSeq]; positivity, Real.exp_pos _⟩, ?_⟩⟩
  · have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hbase
    refine (by simpa using h1.pow 5 :
      Tendsto (fun m : ℕ ↦ (((m : ℝ) + 2)⁻¹) ^ 5) atTop (𝓝 0)).congr'
        (Filter.Eventually.of_forall fun m ↦ ?_)
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hT : (TSeq m : ℝ) = ((m : ℝ) + 2) ^ 5 := by push_cast [TSeq]; ring
    have hN : (NSeq m : ℝ) = ((m : ℝ) + 2) ^ 15 := by push_cast [NSeq]; ring
    dsimp only; rw [hT, hN, show (4 / (4 : ℝ) + 1) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    field_simp
  · refine ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 15).comp hbase).congr'
      (Filter.Eventually.of_forall fun m ↦ ?_)
    have hm : (0 : ℝ) ≤ (m : ℝ) + 2 := by positivity
    have hT : (TSeq m : ℝ) = ((m : ℝ) + 2) ^ (5 : ℕ) := by push_cast [TSeq]; ring
    have hN : (NSeq m : ℝ) = ((m : ℝ) + 2) ^ 15 := by push_cast [NSeq]; ring
    dsimp only [Function.comp_apply]
    rw [hT, ← Real.rpow_natCast ((m : ℝ) + 2) 5, ← Real.rpow_mul hm,
      show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 from by norm_num, Real.rpow_one,
      hN, div_eq_mul_inv, ← Real.exp_neg]

end Papers.arxiv_2508_11619
