module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Chen, Jiameng Lyu, Shilin Yuan, Yuan Zhou, "Learning When to Restart: Nonstationary Newsvendor
from Uncensored to Censored Demand", arXiv:2509.18709 (v1), https://arxiv.org/abs/2509.18709.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_18709.GeneralOpt
public import Papers.arxiv_2509_18709.CensoredBase

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Censored Nonstationary Newsvendor: Continuous `IsGlobalMinSep` Witnesses for Raw Algorithm 2

Continuous `10^{-6}`-globally minimally separated two-regime impossibility witnesses (`Witness B`)
for literal Algorithm 2 (`alg2Raw` and censored-feedback `alg2RawCensored`,
`\label{alg:saacensored}`), refuting `\label{thm:censored-nvp-ub-general}` and
`\label{thm:censored-nvp-ub-pl}` in `arXiv:2509.18709v1` (`not_alg2Raw_censored_continuous_minSep`,
`not_alg2RawCensored_continuous_minSep`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_18709

section ContinuousCounterexample

/-- Quadratic ramp primitive `(max (x - a) 0)^2 - (max (x - b) 0)^2` for `C¹` CDFs. -/
def quadRamp (a b x : ℝ) : ℝ := (max (x - a) 0) ^ 2 - (max (x - b) 0) ^ 2

private lemma hasDerivAt_max_sub_sq (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max (t - c) 0) ^ 2) (2 * max (x - c) 0) x := by
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · have hev : (fun t : ℝ ↦ (max (t - c) 0) ^ 2) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      ((eventually_lt_nhds hlt).mono fun t ht ↦ by simp [max_eq_right (sub_nonpos.mpr ht.le)])
    rw [max_eq_right (sub_nonpos.mpr hlt.le), mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [sub_self, max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hnorm : Tendsto (fun t : ℝ ↦ ‖t‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_norm (E := ℝ)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (Eventually.of_forall fun t ↦ ?_) hnorm
    rw [Real.norm_eq_abs, smul_eq_mul, add_sub_cancel_left, sub_self, max_self,
      zero_pow two_ne_zero, sub_zero, abs_mul, abs_inv]
    rcases le_total t 0 with ht | ht
    · simp [max_eq_right ht]
    · rw [max_eq_left ht, abs_of_nonneg (sq_nonneg t), abs_of_nonneg ht]
      rcases eq_or_lt_of_le ht with rfl | hpos
      · simp
      · rw [show t⁻¹ * t ^ 2 = t by field_simp [hpos.ne'], Real.norm_eq_abs, abs_of_nonneg ht]
  · have hev : (fun t : ℝ ↦ (max (t - c) 0) ^ 2) =ᶠ[𝓝 x] fun t ↦ (t - c) ^ 2 :=
      ((eventually_gt_nhds hgt).mono fun t ht ↦ by simp [max_eq_left (sub_nonneg.mpr ht.le)])
    rw [max_eq_left (sub_nonneg.mpr hgt.le)]
    have hd : HasDerivAt (fun t : ℝ ↦ (t - c) ^ 2) (2 * (x - c)) x := by
      simpa using ((hasDerivAt_id' x).sub_const c).fun_pow 2
    exact hd.congr_of_eventuallyEq hev

private lemma hasDerivAt_quadRamp (a b x : ℝ) :
    HasDerivAt (quadRamp a b) (2 * (max (x - a) 0 - max (x - b) 0)) x :=
  ((hasDerivAt_max_sub_sq a x).fun_sub (hasDerivAt_max_sub_sq b x)).congr_deriv (by ring)

private lemma max_sub_sub_max_sub_nonneg {a b x : ℝ} (hab : a ≤ b) :
    0 ≤ max (x - a) 0 - max (x - b) 0 := by
  have : max (x - b) 0 ≤ max (x - a) 0 := max_le_max (sub_le_sub_left hab x) le_rfl
  linarith

private lemma quadRamp_eq_zero_of_le {a b x : ℝ} (hxa : x ≤ a) (hab : a ≤ b) :
    quadRamp a b x = 0 := by
  simp [quadRamp, max_eq_right (sub_nonpos.mpr hxa), max_eq_right (sub_nonpos.mpr (hxa.trans hab))]

private lemma quadRamp_eq_of_ge {a b x : ℝ} (hab : a ≤ b) (hbx : b ≤ x) :
    quadRamp a b x = (b - a) * (2 * x - a - b) := by
  rw [quadRamp, max_eq_left (sub_nonneg.mpr (hab.trans hbx)), max_eq_left (sub_nonneg.mpr hbx)]
  ring

/-- Smooth `C¹` probability distribution on `[0, 1]` with density
`c0 + 2 c1 ((x - a)₊ - (x - b)₊)` used in the continuous impossibility witness. -/
noncomputable def witnessBMeasure (c0 c1 a b : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal
    (if x ∈ Set.Icc (0 : ℝ) 1 then c0 + 2 * c1 * (max (x - a) 0 - max (x - b) 0) else 0)

/-- Probability, `IsGlobalMinSep`, and closed-form CDF specification for `witnessBMeasure`. -/
lemma witnessBMeasure_spec {c0 c1 a b : ℝ} (hc0 : 0 < c0) (hc1 : 0 ≤ c1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hnorm : c0 + c1 * (b - a) * (2 - a - b) = 1) :
    IsProbabilityMeasure (witnessBMeasure c0 c1 a b) ∧
      IsGlobalMinSep c0 1 (witnessBMeasure c0 c1 a b) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1,
        cdf (witnessBMeasure c0 c1 a b) y = c0 * y + c1 * quadRamp a b y := by
  let g : ℝ → ℝ := fun x ↦ c0 + 2 * c1 * (max (x - a) 0 - max (x - b) 0)
  let ρ : ℝ → ℝ := fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then g x else 0
  let F : ℝ → ℝ := fun y ↦ c0 * y + c1 * quadRamp a b y
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (g x) x := fun x ↦
    (((hasDerivAt_id' x).const_mul c0).fun_add
      ((hasDerivAt_quadRamp a b x).const_mul c1)).congr_deriv (by dsimp [g]; ring)
  have hF_cont : Continuous F := by dsimp [F, quadRamp]; fun_prop
  have hρ_nn : ∀ x : ℝ, 0 ≤ ρ x := fun x ↦ by
    dsimp [ρ]; split_ifs with hx
    · have := max_sub_sub_max_sub_nonneg (x := x) hab; dsimp [g]; positivity
    · exact le_rfl
  have hρ_meas : Measurable ρ :=
    Measurable.ite measurableSet_Icc hg_cont.measurable measurable_const
  have hF0 : F 0 = 0 := by simp [F, quadRamp_eq_zero_of_le ha hab]
  have hF1 : F 1 = 1 := by simp [F, quadRamp_eq_of_ge hab hb]; linarith
  have hint_Icc : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∫ x in Set.Ioc (0 : ℝ) y, ρ x = F y := fun y hy ↦ by
    have heq : Set.EqOn ρ g (Set.Ioc 0 y) := fun x hx ↦
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hx.1.le, hx.2.trans hy.2⟩)
    rw [setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le hy.1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x)
        (hg_cont.intervalIntegrable 0 y), hF0, sub_zero]
  have h0 : ∫⁻ x in Set.Iic (0 : ℝ), ENNReal.ofReal (ρ x) = 0 := by
    rw [setLIntegral_congr Iio_ae_eq_Iic.symm,
      setLIntegral_eq_zero_iff' measurableSet_Iio hρ_meas.ennreal_ofReal.aemeasurable]
    exact Eventually.of_forall fun x hx ↦ by simp [ρ, not_le.mpr hx]
  have hint_ble : ∀ {y : ℝ}, y ≤ 1 → IntegrableOn ρ (Set.Ioc 0 y) volume := fun {y} hy1 ↦ by
    have heq : Set.EqOn ρ g (Set.Ioc 0 y) := fun x hx ↦
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hx.1.le, hx.2.trans hy1⟩)
    exact (hg_cont.integrableOn_Ioc).congr_fun heq.symm measurableSet_Ioc
  have htot : ∫⁻ x, ENNReal.ofReal (ρ x) = 1 := by
    have hsplit : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi,
        true_iff]
      rcases lt_or_ge 0 x with hx0 | hx0 <;> rcases lt_or_ge 1 x with hx1 | hx1
      · exact Or.inr hx1
      · exact Or.inl (Or.inr ⟨hx0, hx1⟩)
      · linarith
      · exact Or.inl (Or.inl hx0)
    have h1 : ∫⁻ x in Set.Ioi (1 : ℝ), ENNReal.ofReal (ρ x) = 0 := by
      rw [setLIntegral_eq_zero_iff' measurableSet_Ioi hρ_meas.ennreal_ofReal.aemeasurable]
      exact Eventually.of_forall fun x hx ↦ by simp [ρ, not_le.mpr hx]
    have hmid : ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (ρ x) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_ble le_rfl) (Eventually.of_forall hρ_nn),
        hint_Icc 1 ⟨zero_le_one, le_rfl⟩, hF1, ENNReal.ofReal_one]
    rw [← setLIntegral_univ, hsplit,
      lintegral_union measurableSet_Ioi (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi] at hx1 hx2
        rcases hx1 with hx1 | hx1 <;> linarith),
      lintegral_union measurableSet_Ioc (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Set.mem_Iic, Set.mem_Ioc] at hx1 hx2; linarith),
      h0, hmid, h1, zero_add, add_zero]
  have hprob : IsProbabilityMeasure (witnessBMeasure c0 c1 a b) :=
    ⟨by rw [witnessBMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; exact htot⟩
  have hsupp : (witnessBMeasure c0 c1 a b) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [witnessBMeasure, withDensity_apply _ measurableSet_Icc.compl,
      setLIntegral_eq_zero_iff' measurableSet_Icc.compl hρ_meas.ennreal_ofReal.aemeasurable]
    exact Eventually.of_forall fun x hx ↦ by
      rw [Set.mem_compl_iff] at hx
      change ENNReal.ofReal (if x ∈ Set.Icc (0 : ℝ) 1 then g x else 0) = 0
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hx h), ENNReal.ofReal_zero]
  have hcdf_eq : ∀ y : ℝ, cdf (witnessBMeasure c0 c1 a b) y =
      if y < 0 then 0 else if y ≤ 1 then F y else 1 := fun y ↦ by
    rw [cdf_eq_real, measureReal_def]
    split_ifs with hy0 hy1
    · have hsub : Set.Iic y ⊆ (Set.Icc (0 : ℝ) 1)ᶜ := fun x hx ↦ by
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
        exact Or.inl (lt_of_le_of_lt hx hy0)
      rw [measure_mono_null hsub hsupp, ENNReal.toReal_zero]
    · have hy0_ge : 0 ≤ y := not_lt.mp hy0
      have hsplit : Set.Iic y = Set.Iic 0 ∪ Set.Ioc 0 y := (Set.Iic_union_Ioc_eq_Iic hy0_ge).symm
      rw [witnessBMeasure, withDensity_apply _ measurableSet_Iic, hsplit,
        lintegral_union measurableSet_Ioc (Set.Iic_disjoint_Ioc le_rfl), h0, zero_add,
        ← ofReal_integral_eq_lintegral_ofReal (hint_ble hy1) (Eventually.of_forall hρ_nn),
        hint_Icc y ⟨hy0_ge, hy1⟩, ENNReal.toReal_ofReal]
      have hqnn : 0 ≤ quadRamp a b y := by
        rw [quadRamp]; exact sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right _ _)
          (max_le_max (sub_le_sub_left hab y) le_rfl) 2)
      dsimp [F]; positivity
    · have hcompl : (witnessBMeasure c0 c1 a b) (Set.Iic y)ᶜ = 0 := by
        refine measure_mono_null (fun x hx ↦ ?_) hsupp
        simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hx
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]; exact Or.inr (by linarith)
      rw [(prob_compl_eq_zero_iff measurableSet_Iic).mp hcompl, ENNReal.toReal_one]
  refine ⟨hprob, ⟨hc0, zero_lt_one, hsupp, ?_, fun x hx ↦ ?_⟩, fun y hy ↦ by
    simp [hcdf_eq y, not_lt.mpr hy.1, hy.2, F]⟩
  · have hpiece : (cdf (witnessBMeasure c0 c1 a b) : ℝ → ℝ) =
        fun y ↦ if y ≤ 0 then 0 else if y ≤ 1 then F y else 1 := funext fun y ↦ by
      rw [hcdf_eq y]
      rcases lt_trichotomy y 0 with hlt0 | rfl | hgt0
      · simp [hlt0, hlt0.le]
      · simp [hF0]
      · simp only [not_lt.mpr hgt0.le, ↓reduceIte, not_le.mpr hgt0]
    rw [hpiece]
    have hinner : Continuous (fun y : ℝ ↦ if y ≤ 1 then F y else 1) :=
      Continuous.if_le hF_cont continuous_const continuous_id continuous_const
        fun x hx ↦ by simp [hx, hF1]
    exact Continuous.if_le continuous_const hinner continuous_id continuous_const
      fun x hx ↦ by simp [hx, hF0]
  · have hEqOn : Set.EqOn (cdf (witnessBMeasure c0 c1 a b)) F (Set.Icc 0 1) := fun y hy ↦ by
      simp [hcdf_eq y, not_lt.mpr hy.1, hy.2]
    have hd := (hF_deriv x).hasDerivWithinAt.congr hEqOn (hEqOn hx)
    refine ⟨hd.differentiableWithinAt, ?_⟩
    rw [hd.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
    have := max_sub_sub_max_sub_nonneg (x := x) hab
    dsimp [g]; nlinarith

private lemma log_six_mul_ten_pow_52_bounds :
    121 < Real.log (2 * ((10 : ℝ) ^ (26 : ℕ)) ^ 2 / ((1 : ℝ) / 3)) ∧
      Real.log (2 * ((10 : ℝ) ^ (26 : ℕ)) ^ 2 / ((1 : ℝ) / 3)) < 122 := by
  refine ⟨?_, ?_⟩
  · rw [Real.lt_log_iff_exp_lt (by positivity)]
    have hexp := Real.exp_one_lt_d9
    have hpow : Real.exp 121 < (68 / 25 : ℝ) ^ (121 : ℕ) := by
      rw [show (121 : ℝ) = (121 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ (by linarith) (Real.exp_pos 1).le (by norm_num)
    have hnum : (68 / 25 : ℝ) ^ (121 : ℕ) <
        2 * ((10 : ℝ) ^ (26 : ℕ)) ^ 2 / ((1 : ℝ) / 3) := by norm_num
    linarith
  · rw [Real.log_lt_iff_lt_exp (by positivity)]
    have hexp := Real.exp_one_gt_d9
    have hpow : (271 / 100 : ℝ) ^ (122 : ℕ) < Real.exp 122 := by
      rw [show (122 : ℝ) = (122 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have hnum : 2 * ((10 : ℝ) ^ (26 : ℕ)) ^ 2 / ((1 : ℝ) / 3) <
        (271 / 100 : ℝ) ^ (122 : ℕ) := by norm_num
    linarith

private lemma rat_sqrt_step {t w : ℕ} (t_lo t_hi w_hi sq_t sq_w : ℝ) {B : ℝ}
    (hw : 1 ≤ w) (ht_lo : t_lo ≤ (t : ℝ)) (ht_hi : (t : ℝ) ≤ t_hi) (hw_hi : (w : ℝ) ≤ w_hi)
    (hsq_t : t_hi ≤ sq_t ^ 2) (hsq_w : w_hi ≤ sq_w ^ 2)
    (ht_lo_pos : 0 < t_lo) (hsq_t_pos : 0 < sq_t) (hsq_w_pos : 0 < sq_w)
    (hB : B ≤ (3 : ℝ) / 100 * (1250000 / t_lo))
    (hnum : (3 : ℝ) / 100 * (1250000 / t_lo) ≤ 11 / sq_t + 11 / sq_w) :
    B ≤ Real.sqrt (121 / (t : ℝ)) + Real.sqrt (121 / ((w : ℕ) : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le ht_lo_pos ht_lo
  have hw_pos : (0 : ℝ) < ((w : ℕ) : ℝ) := Nat.cast_pos.mpr hw
  have h11 : Real.sqrt 121 = 11 := by
    rw [show (121 : ℝ) = 11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hst_le : Real.sqrt (t : ℝ) ≤ sq_t := by
    rw [Real.sqrt_le_iff]; exact ⟨hsq_t_pos.le, by linarith⟩
  have hsw_le : Real.sqrt ((w : ℕ) : ℝ) ≤ sq_w := by
    rw [Real.sqrt_le_iff]; exact ⟨hsq_w_pos.le, by linarith⟩
  have h1 : 11 / sq_t ≤ Real.sqrt (121 / (t : ℝ)) := by
    rw [Real.sqrt_div (by norm_num), h11]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr ht_pos) hst_le
  have h2 : 11 / sq_w ≤ Real.sqrt (121 / ((w : ℕ) : ℝ)) := by
    rw [Real.sqrt_div (by norm_num), h11]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hw_pos) hsw_le
  linarith

private lemma rat_sqrt_step_sub {t w : ℕ} (t_lo t_hi w_hi sq_t sq_w : ℝ) {B : ℝ}
    (hw : 1 ≤ w) (ht_lo : t_lo ≤ (t : ℝ)) (ht_hi : (t : ℝ) ≤ t_hi) (hw_hi : (w : ℝ) ≤ w_hi)
    (hsq_t : t_hi ≤ sq_t ^ 2) (hsq_w : w_hi ≤ sq_w ^ 2)
    (ht_lo_pos : 0 < t_lo) (_hw_hi_pos : 0 < w_hi) (hsq_t_pos : 0 < sq_t) (hsq_w_pos : 0 < sq_w)
    (hB : B ≤ (3 : ℝ) / 100 * (1250000 / t_lo - 150000 / w_hi))
    (hnum : (3 : ℝ) / 100 * (1250000 / t_lo - 150000 / w_hi) ≤ 11 / sq_t + 11 / sq_w) :
    B ≤ Real.sqrt (121 / (t : ℝ)) + Real.sqrt (121 / ((w : ℕ) : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le ht_lo_pos ht_lo
  have hw_pos : (0 : ℝ) < ((w : ℕ) : ℝ) := Nat.cast_pos.mpr hw
  have h11 : Real.sqrt 121 = 11 := by
    rw [show (121 : ℝ) = 11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hst_le : Real.sqrt (t : ℝ) ≤ sq_t := by
    rw [Real.sqrt_le_iff]; exact ⟨hsq_t_pos.le, by linarith⟩
  have hsw_le : Real.sqrt ((w : ℕ) : ℝ) ≤ sq_w := by
    rw [Real.sqrt_le_iff]; exact ⟨hsq_w_pos.le, by linarith⟩
  have h1 : 11 / sq_t ≤ Real.sqrt (121 / (t : ℝ)) := by
    rw [Real.sqrt_div (by norm_num), h11]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr ht_pos) hst_le
  have h2 : 11 / sq_w ≤ Real.sqrt (121 / ((w : ℕ) : ℝ)) := by
    rw [Real.sqrt_div (by norm_num), h11]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hw_pos) hsw_le
  linarith

private abbrev witnessBGapBound (m s : ℕ) : ℝ :=
  (3 : ℝ) / 100 * min ((1250000 : ℝ) / (m : ℝ))
    (min (((m - 1250000 + 1 : ℕ) : ℝ) / ((m - s + 1 : ℕ) : ℝ))
      (min (if s ≤ 625000 then (625000 : ℝ) / (m : ℝ) + 1 / (m : ℝ) else 1)
        (if s ≤ 1100000 then (1250000 : ℝ) / (m : ℝ) - (150000 : ℝ) / ((m - s + 1 : ℕ) : ℝ)
          else 1)))

private lemma witnessB_non_detection_bound {t s : ℕ} (ht : 1250000 ≤ t) (hs : s ≤ t) :
    witnessBGapBound t s ≤
      Real.sqrt (121 / (t : ℝ)) + Real.sqrt (121 / ((t - s + 1 : ℕ) : ℝ)) := by
  let u : ℕ := t - 1250000 + 1
  let w : ℕ := t - s + 1
  have hw1 : 1 ≤ w := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
  have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
  have h11 : Real.sqrt 121 = 11 := by
    rw [show (121 : ℝ) = 11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb_le1 : witnessBGapBound t s ≤ (3 : ℝ) / 100 * ((1250000 : ℝ) / (t : ℝ)) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have hb_of_tlo : ∀ {t_lo : ℝ}, 0 < t_lo → t_lo ≤ (t : ℝ) →
      witnessBGapBound t s ≤ (3 : ℝ) / 100 * (1250000 / t_lo) := fun ht_lo_p ht_lo ↦
    hb_le1.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num) ht_lo_p ht_lo) (by norm_num))
  by_cases ht_huge : 3000000 ≤ t
  · have ht_ge3 : (3000000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_huge
    have hw_le_t1 : (w : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast (show w ≤ t + 1 by omega)
    have h1 : (11 : ℝ) / Real.sqrt (t : ℝ) = Real.sqrt (121 / (t : ℝ)) := by
      rw [Real.sqrt_div (by norm_num), h11]
    have hsqt : Real.sqrt (t : ℝ) ^ 2 = (t : ℝ) := Real.sq_sqrt ht_pos.le
    have h2 : (11 : ℝ) / (1001 / 1000 * Real.sqrt (t : ℝ)) ≤ Real.sqrt (121 / (w : ℝ)) := by
      rw [Real.sqrt_div (by norm_num), h11]
      refine div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hw_pos) ?_
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      rw [mul_pow, hsqt]; linarith
    have hst_ge : (1732 : ℝ) ≤ Real.sqrt (t : ℝ) := by
      rw [Real.le_sqrt (by norm_num) ht_pos.le]; linarith
    have hst_pos : 0 < Real.sqrt (t : ℝ) := by linarith
    have hnum : (3 : ℝ) / 100 * 1250000 ≤
        (11 + 11 / ((1001 : ℝ) / 1000)) * Real.sqrt (t : ℝ) := by linarith
    have hdiv : (3 : ℝ) / 100 * ((1250000 : ℝ) / (t : ℝ)) ≤
        11 / Real.sqrt (t : ℝ) + 11 / (1001 / 1000 * Real.sqrt (t : ℝ)) := by
      have : 11 / Real.sqrt (t : ℝ) + 11 / (1001 / 1000 * Real.sqrt (t : ℝ)) =
          ((11 + 11 / ((1001 : ℝ) / 1000)) * Real.sqrt (t : ℝ)) / (t : ℝ) := by
        field_simp [hst_pos.ne', ht_pos.ne']; rw [hsqt]
      rw [this, show (3 : ℝ) / 100 * ((1250000 : ℝ) / (t : ℝ)) =
        ((3 : ℝ) / 100 * 1250000) / (t : ℝ) by ring]
      exact div_le_div_of_nonneg_right hnum ht_pos.le
    dsimp [w] at h2; linarith
  · push Not at ht_huge
    by_cases hu_small : u ≤ 130000
    · by_cases hs_ge : 1250000 ≤ s
      · exact rat_sqrt_step 1250000 1380000 130000 1175 361 hw1 (by exact_mod_cast ht)
          (by exact_mod_cast (show t ≤ 1380000 by omega))
          (by exact_mod_cast (show w ≤ 130000 by omega))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (hb_of_tlo (by norm_num) (by exact_mod_cast ht)) (by norm_num)
      · push Not at hs_ge
        have hu_le_w : (u : ℝ) ≤ (w : ℝ) := by exact_mod_cast (show u ≤ w by omega)
        have hu_le_r : (u : ℝ) ≤ 130000 := by exact_mod_cast hu_small
        have hsu_le : Real.sqrt (u : ℝ) ≤ 361 := by
          rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
        have hsu_w : Real.sqrt (u : ℝ) ≤ Real.sqrt (w : ℝ) := Real.sqrt_le_sqrt hu_le_w
        have hsq_u : Real.sqrt (u : ℝ) * Real.sqrt (u : ℝ) = (u : ℝ) :=
          Real.mul_self_sqrt hu_pos.le
        have hu_bd : (u : ℝ) ≤ 361 * Real.sqrt (w : ℝ) := by
          calc (u : ℝ) = Real.sqrt (u : ℝ) * Real.sqrt (u : ℝ) := hsq_u.symm
            _ ≤ 361 * Real.sqrt (w : ℝ) :=
              mul_le_mul hsu_le hsu_w (Real.sqrt_nonneg _) (by norm_num)
        have hb_r : witnessBGapBound t s ≤ (3 : ℝ) / 100 * ((u : ℝ) / (w : ℝ)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
        have h1 : (3 : ℝ) / 100 * ((u : ℝ) / (w : ℝ)) ≤ Real.sqrt (121 / (w : ℝ)) := by
          rw [Real.sqrt_div (by norm_num), h11,
            show (3 : ℝ) / 100 * ((u : ℝ) / (w : ℝ)) = ((3 / 100) * (u : ℝ)) / (w : ℝ) by ring,
            div_le_div_iff₀ hw_pos (Real.sqrt_pos.mpr hw_pos)]
          have hsqw : Real.sqrt (w : ℝ) * Real.sqrt (w : ℝ) = (w : ℝ) :=
            Real.mul_self_sqrt hw_pos.le
          calc (3 / 100) * (u : ℝ) * Real.sqrt (w : ℝ)
              ≤ (3 / 100) * (361 * Real.sqrt (w : ℝ)) * Real.sqrt (w : ℝ) := by
                have := mul_le_mul_of_nonneg_left hu_bd (by norm_num : (0 : ℝ) ≤ 3 / 100)
                exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
            _ = (1083 / 100) * (Real.sqrt (w : ℝ) * Real.sqrt (w : ℝ)) := by ring
            _ = (1083 / 100) * (w : ℝ) := by rw [hsqw]
            _ ≤ 11 * (w : ℝ) := by linarith
        have h2 : 0 ≤ Real.sqrt (121 / (t : ℝ)) := Real.sqrt_nonneg _
        dsimp [w] at h1; linarith
    · push Not at hu_small
      by_cases hs_625 : s ≤ 625000
      · have hb_625 : witnessBGapBound t s ≤ (3 : ℝ) / 100 * ((625001 : ℝ) / (t : ℝ)) := by
          have h1 : min ((1250000 : ℝ) / (t : ℝ))
              (min (((t - 1250000 + 1 : ℕ) : ℝ) / ((t - s + 1 : ℕ) : ℝ))
                (min (if s ≤ 625000 then (625000 : ℝ) / (t : ℝ) + 1 / (t : ℝ) else 1)
                  (if s ≤ 1100000 then
                    (1250000 : ℝ) / (t : ℝ) - (150000 : ℝ) / ((t - s + 1 : ℕ) : ℝ) else 1))) ≤
              (625001 : ℝ) / (t : ℝ) :=
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq
              (by rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hs_625)]; ring)
          exact mul_le_mul_of_nonneg_left h1 (by norm_num)
        have h625_step : ∀ {t_lo t_hi w_hi sq : ℝ}, t_lo ≤ (t : ℝ) → (t : ℝ) ≤ t_hi →
            (w : ℝ) ≤ w_hi → t_hi ≤ sq ^ 2 → w_hi ≤ sq ^ 2 → 0 < t_lo → 0 < sq →
            (3 : ℝ) / 100 * (625001 / t_lo) ≤ 11 / sq + 11 / sq →
            witnessBGapBound t s ≤
              Real.sqrt (121 / (t : ℝ)) + Real.sqrt (121 / ((t - s + 1 : ℕ) : ℝ)) := by
          intro t_lo t_hi w_hi sq ht_lo ht_hi hw_hi hst hsw ht_lo_p hsq_p hnum
          have hb_lo : witnessBGapBound t s ≤ (3 : ℝ) / 100 * (625001 / t_lo) :=
            hb_625.trans (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by norm_num) ht_lo_p ht_lo) (by norm_num))
          have hst_le : Real.sqrt (t : ℝ) ≤ sq := by
            rw [Real.sqrt_le_iff]; exact ⟨hsq_p.le, by linarith⟩
          have hsw_le : Real.sqrt (w : ℝ) ≤ sq := by
            rw [Real.sqrt_le_iff]; exact ⟨hsq_p.le, by linarith⟩
          have h1 : 11 / sq ≤ Real.sqrt (121 / (t : ℝ)) := by
            rw [Real.sqrt_div (by norm_num), h11]
            exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr ht_pos) hst_le
          have h2 : 11 / sq ≤ Real.sqrt (121 / (w : ℝ)) := by
            rw [Real.sqrt_div (by norm_num), h11]
            exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hw_pos) hsw_le
          dsimp [w] at h2; linarith
        by_cases hu_350 : u ≤ 350000
        · exact h625_step (t_lo := 1380000) (t_hi := 1600000) (w_hi := 1600000) (sq := 1265)
            (by exact_mod_cast (show 1380000 ≤ t by omega))
            (by exact_mod_cast (show t ≤ 1600000 by omega))
            (by exact_mod_cast (show w ≤ 1600000 by omega))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact h625_step (t_lo := 1600000) (t_hi := 3000000) (w_hi := 3000000) (sq := 1733)
            (by exact_mod_cast (show 1600000 ≤ t by omega))
            (by exact_mod_cast (show t ≤ 3000000 by omega))
            (by exact_mod_cast (show w ≤ 3000000 by omega))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · push Not at hs_625
        by_cases hs_1100 : s ≤ 1100000
        · have hb_sub : ∀ {t_lo w_hi : ℝ}, 0 < t_lo → 0 < w_hi → t_lo ≤ (t : ℝ) →
              (w : ℝ) ≤ w_hi →
              witnessBGapBound t s ≤ (3 : ℝ) / 100 * (1250000 / t_lo - 150000 / w_hi) := by
            intro t_lo w_hi ht_lo_p hw_hi_p ht_lo hw_hi
            have h1 : min ((1250000 : ℝ) / (t : ℝ))
                (min (((t - 1250000 + 1 : ℕ) : ℝ) / ((t - s + 1 : ℕ) : ℝ))
                  (min (if s ≤ 625000 then (625000 : ℝ) / (t : ℝ) + 1 / (t : ℝ) else 1)
                    (if s ≤ 1100000 then
                      (1250000 : ℝ) / (t : ℝ) - (150000 : ℝ) / ((t - s + 1 : ℕ) : ℝ) else 1))) ≤
                (1250000 : ℝ) / (t : ℝ) - (150000 : ℝ) / ((t - s + 1 : ℕ) : ℝ) :=
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq
                (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hs_1100))
            have hd1 : (1250000 : ℝ) / (t : ℝ) ≤ 1250000 / t_lo :=
              div_le_div_of_nonneg_left (by norm_num) ht_lo_p ht_lo
            have hd2 : (150000 : ℝ) / w_hi ≤ (150000 : ℝ) / (w : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) hw_pos hw_hi
            have hmul := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3 / 100)
            dsimp only [witnessBGapBound]
            dsimp [w] at hd2; linarith
          have step_sub (a b c : ℕ) (st sw : ℝ) (ho : a ≤ t ∧ t ≤ b ∧ w ≤ c)
              (hn : (0 : ℝ) < a ∧ (0 : ℝ) < c ∧ (b : ℝ) ≤ st ^ 2 ∧ (c : ℝ) ≤ sw ^ 2 ∧
                0 < st ∧ 0 < sw ∧
                (3 : ℝ) / 100 * (1250000 / a - 150000 / c) ≤ 11 / st + 11 / sw) :
              witnessBGapBound t s ≤
                Real.sqrt (121 / (t : ℝ)) + Real.sqrt (121 / ((t - s + 1 : ℕ) : ℝ)) :=
            rat_sqrt_step_sub a b c st sw hw1 (by exact_mod_cast ho.1) (by exact_mod_cast ho.2.1)
              (by exact_mod_cast ho.2.2) hn.2.2.1 hn.2.2.2.1 hn.1 hn.2.1 hn.2.2.2.2.1
              hn.2.2.2.2.2.1 (hb_sub hn.1 hn.2.1 (by exact_mod_cast ho.1)
                (by exact_mod_cast ho.2.2)) hn.2.2.2.2.2.2
          by_cases hu1 : u ≤ 160000
          · exact step_sub 1380000 1410000 785000 1188 887 (by omega) (by norm_num)
          by_cases hu2 : u ≤ 200000
          · exact step_sub 1410000 1450000 825000 1205 909 (by omega) (by norm_num)
          by_cases hu3 : u ≤ 250000
          · exact step_sub 1450000 1500000 875000 1225 936 (by omega) (by norm_num)
          by_cases hu4 : u ≤ 300000
          · exact step_sub 1500000 1550000 925000 1245 962 (by omega) (by norm_num)
          by_cases hu5 : u ≤ 360000
          · exact step_sub 1550000 1610000 985000 1269 993 (by omega) (by norm_num)
          by_cases hu6 : u ≤ 430000
          · exact step_sub 1610000 1680000 1055000 1297 1028 (by omega) (by norm_num)
          by_cases hu7 : u ≤ 520000
          · exact step_sub 1680000 1770000 1145000 1331 1071 (by omega) (by norm_num)
          by_cases hu8 : u ≤ 650000
          · exact step_sub 1770000 1900000 1275000 1379 1130 (by omega) (by norm_num)
          by_cases hu9 : u ≤ 830000
          · exact step_sub 1900000 2080000 1455000 1443 1207 (by omega) (by norm_num)
          by_cases hu10 : u ≤ 1100000
          · exact step_sub 2080000 2350000 1725000 1533 1314 (by omega) (by norm_num)
          by_cases hu11 : u ≤ 1450000
          · exact step_sub 2350000 2700000 2075000 1644 1441 (by omega) (by norm_num)
          exact step_sub 2700000 3000000 2375000 1733 1542 (by omega) (by norm_num)
        · push Not at hs_1100
          have step (a b c : ℕ) (st sw : ℝ) (ho : a ≤ t ∧ t ≤ b ∧ w ≤ c)
              (hn : (0 : ℝ) < a ∧ (b : ℝ) ≤ st ^ 2 ∧ (c : ℝ) ≤ sw ^ 2 ∧ 0 < st ∧ 0 < sw ∧
                (3 : ℝ) / 100 * (1250000 / a) ≤ 11 / st + 11 / sw) :
              witnessBGapBound t s ≤
                Real.sqrt (121 / (t : ℝ)) + Real.sqrt (121 / ((t - s + 1 : ℕ) : ℝ)) :=
            rat_sqrt_step a b c st sw hw1 (by exact_mod_cast ho.1) (by exact_mod_cast ho.2.1)
              (by exact_mod_cast ho.2.2) hn.2.1 hn.2.2.1 hn.1 hn.2.2.2.1 hn.2.2.2.2.1
              (hb_of_tlo hn.1 (by exact_mod_cast ho.1)) hn.2.2.2.2.2
          by_cases hu1 : u ≤ 210000
          · exact step 1380000 1460000 360000 1209 600 (by omega) (by norm_num)
          by_cases hu2 : u ≤ 275000
          · exact step 1460000 1525000 425000 1235 652 (by omega) (by norm_num)
          by_cases hu3 : u ≤ 330000
          · exact step 1525000 1580000 480000 1257 693 (by omega) (by norm_num)
          by_cases hu4 : u ≤ 375000
          · exact step 1580000 1625000 525000 1275 725 (by omega) (by norm_num)
          by_cases hu5 : u ≤ 415000
          · exact step 1625000 1665000 565000 1291 752 (by omega) (by norm_num)
          by_cases hu6 : u ≤ 455000
          · exact step 1665000 1705000 605000 1306 778 (by omega) (by norm_num)
          by_cases hu7 : u ≤ 495000
          · exact step 1705000 1745000 645000 1321 804 (by omega) (by norm_num)
          by_cases hu8 : u ≤ 535000
          · exact step 1745000 1785000 685000 1337 828 (by omega) (by norm_num)
          by_cases hu9 : u ≤ 575000
          · exact step 1785000 1825000 725000 1351 852 (by omega) (by norm_num)
          by_cases hu10 : u ≤ 620000
          · exact step 1825000 1870000 770000 1368 878 (by omega) (by norm_num)
          by_cases hu11 : u ≤ 670000
          · exact step 1870000 1920000 820000 1386 906 (by omega) (by norm_num)
          by_cases hu12 : u ≤ 725000
          · exact step 1920000 1975000 875000 1406 936 (by omega) (by norm_num)
          by_cases hu13 : u ≤ 795000
          · exact step 1975000 2045000 945000 1431 973 (by omega) (by norm_num)
          by_cases hu14 : u ≤ 875000
          · exact step 2045000 2125000 1025000 1458 1013 (by omega) (by norm_num)
          by_cases hu15 : u ≤ 975000
          · exact step 2125000 2225000 1125000 1492 1061 (by omega) (by norm_num)
          by_cases hu16 : u ≤ 1100000
          · exact step 2225000 2350000 1250000 1533 1119 (by omega) (by norm_num)
          by_cases hu17 : u ≤ 1280000
          · exact step 2350000 2530000 1430000 1591 1196 (by omega) (by norm_num)
          by_cases hu18 : u ≤ 1500000
          · exact step 2530000 2750000 1650000 1659 1285 (by omega) (by norm_num)
          exact step 2750000 3000000 1900000 1733 1379 (by omega) (by norm_num)

private lemma witnessB_avgCdf_gap {ν₀ ν₁ : Measure ℝ} {y : ℝ}
    (hcdf_gap : |cdf ν₀ y - cdf ν₁ y| ≤ 3 / 100) {m s : ℕ} (hm_pre : 1250000 ≤ m) (hs_le : s ≤ m) :
    |avgCdfInterval (fun t ↦ if t < 1250000 then ν₀ else ν₁) 0 (m - 1) y -
      avgCdfInterval (fun t ↦ if t < 1250000 then ν₀ else ν₁) s m y| ≤
      witnessBGapBound m s := by
  let G : ℕ → Measure ℝ := fun t ↦ if t < 1250000 then ν₀ else ν₁
  have hc_pre : ∀ a b : ℕ, a ≤ b →
      avgCdfInterval G a b y = cdf ν₁ y +
        (((Finset.Icc a b).filter (fun k ↦ k < 1250000)).card : ℝ) /
          ((b - a + 1 : ℕ) : ℝ) * (cdf ν₀ y - cdf ν₁ y) := fun a b hab ↦ by
    rw [avgCdfInterval_def]
    have hsum : ∑ k ∈ Finset.Icc a b, cdf (G k) y =
        ∑ k ∈ Finset.Icc a b, (cdf ν₁ y + if k < 1250000 then cdf ν₀ y - cdf ν₁ y else 0) :=
      Finset.sum_congr rfl fun k _ ↦ by dsimp [G]; split_ifs <;> ring
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_add, ← mul_assoc,
      show b + 1 - a = b - a + 1 by omega,
      inv_mul_cancel₀ (by positivity : ((b - a + 1 : ℕ) : ℝ) ≠ 0),
      one_mul, div_eq_inv_mul, mul_assoc]
  change |avgCdfInterval G 0 (m - 1) y - avgCdfInterval G s m y| ≤ _
  rw [hc_pre 0 (m - 1) (Nat.zero_le _), hc_pre s m hs_le]
  have hcard1 : ((Finset.Icc 0 (m - 1)).filter (fun k ↦ k < 1250000)).card = 1250000 := by
    rw [show (Finset.Icc 0 (m - 1)).filter (fun k ↦ k < 1250000) = Finset.range 1250000 by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]; omega,
      Finset.card_range]
  rw [hcard1, show m - 1 - 0 + 1 = m by omega]
  set α₁ : ℝ := (1250000 : ℝ) / (m : ℝ)
  set α₂ : ℝ := (((Finset.Icc s m).filter (fun k ↦ k < 1250000)).card : ℝ) /
    ((m - s + 1 : ℕ) : ℝ)
  have hα₁_le1 : α₁ ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hm_pre)
  have hα₂_nn : 0 ≤ α₂ := by positivity
  have hα₂_le : α₂ ≤ α₁ := by
    dsimp [α₁, α₂]
    by_cases hs_ge' : 1250000 ≤ s
    · have hempty_f : (Finset.Icc s m).filter (fun k ↦ k < 1250000) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hempty_f, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
    · push Not at hs_ge'
      have hcard2_eq : ((Finset.Icc s m).filter (fun k ↦ k < 1250000)).card = 1250000 - s := by
        rw [show (Finset.Icc s m).filter (fun k ↦ k < 1250000) = Finset.Ico s 1250000 by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega,
          Nat.card_Ico]
      rw [hcard2_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hs_le' : (s : ℝ) ≤ 1250000 := by exact_mod_cast hs_ge'.le
      have hm_ge' : (1250000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pre
      have hcast1 : ((1250000 - s : ℕ) : ℝ) = 1250000 - (s : ℝ) := Nat.cast_sub hs_ge'.le
      have hcast2 : ((m - s + 1 : ℕ) : ℝ) = (m : ℝ) - (s : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hs_le]; ring
      rw [hcast1, hcast2]; nlinarith
  have hsub_min : α₁ - α₂ ≤
      min α₁ (min (((m - 1250000 + 1 : ℕ) : ℝ) / ((m - s + 1 : ℕ) : ℝ))
        (min (if s ≤ 625000 then (625000 : ℝ) / (m : ℝ) + 1 / (m : ℝ) else 1)
          (if s ≤ 1100000 then (1250000 : ℝ) / (m : ℝ) - (150000 : ℝ) / ((m - s + 1 : ℕ) : ℝ)
            else 1))) := by
    refine le_min (by linarith [hα₂_nn]) (le_min ?_ (le_min ?_ ?_))
    · by_cases hs_ge' : 1250000 ≤ s
      · have hle1 : (1 : ℝ) ≤ ((m - 1250000 + 1 : ℕ) : ℝ) / ((m - s + 1 : ℕ) : ℝ) :=
          (one_le_div (by positivity)).mpr
            (by exact_mod_cast (show m - s + 1 ≤ m - 1250000 + 1 by omega))
        linarith [hα₁_le1, hα₂_nn]
      · push Not at hs_ge'
        have hcard2_eq : ((Finset.Icc s m).filter (fun k ↦ k < 1250000)).card = 1250000 - s := by
          rw [show (Finset.Icc s m).filter (fun k ↦ k < 1250000) = Finset.Ico s 1250000 by
            ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega,
            Nat.card_Ico]
        have hα₂_eq : α₂ = ((1250000 - s : ℕ) : ℝ) / ((m - s + 1 : ℕ) : ℝ) := by
          dsimp [α₂]; rw [hcard2_eq]
        have hden_ne : ((m - s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h1_sub : 1 - α₂ = ((m - 1250000 + 1 : ℕ) : ℝ) / ((m - s + 1 : ℕ) : ℝ) := by
          rw [hα₂_eq, one_sub_div hden_ne]; congr 1
          rw [Nat.cast_add, Nat.cast_sub hs_le, Nat.cast_sub hs_ge'.le,
            Nat.cast_add, Nat.cast_sub hm_pre]; norm_num; ring
        linarith [hα₁_le1]
    · split_ifs with hs625
      · have hcard2_eq : ((Finset.Icc s m).filter (fun k ↦ k < 1250000)).card = 1250000 - s := by
          rw [show (Finset.Icc s m).filter (fun k ↦ k < 1250000) = Finset.Ico s 1250000 by
            ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega,
            Nat.card_Ico]
        rcases Nat.eq_zero_or_pos s with rfl | hs_pos
        · have hα₂_eq : α₂ = (1250000 : ℝ) / ((m : ℝ) + 1) := by
            dsimp [α₂]; rw [hcard2_eq]; push_cast; ring
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hdiff_le : α₁ - α₂ ≤ 1 / (m : ℝ) := by
            rw [hα₂_eq]; dsimp [α₁]
            rw [div_sub_div _ _ hm_pos.ne' (by positivity : (m : ℝ) + 1 ≠ 0),
              div_le_div_iff₀ (by positivity) hm_pos]
            have hm_ge : (1250000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pre
            nlinarith
          have hpos_term : (0 : ℝ) ≤ (625000 : ℝ) / (m : ℝ) := by positivity
          linarith
        · have hα₂_ge : (625000 : ℝ) / (m : ℝ) ≤ α₂ := by
            dsimp [α₂]; rw [hcard2_eq, div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 : (625000 : ℝ) ≤ ((1250000 - s : ℕ) : ℝ) := by exact_mod_cast (by omega)
            have h2 : ((m - s + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega)
            nlinarith
          have hinv_nn : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
          have hhalf : (1250000 : ℝ) / (m : ℝ) = (625000 : ℝ) / (m : ℝ) + (625000 : ℝ) / (m : ℝ) :=
            by ring
          dsimp [α₁] at hα₂_ge ⊢; linarith
      · linarith [hα₁_le1, hα₂_nn]
    · split_ifs with hs1100
      · have hcard2_eq : ((Finset.Icc s m).filter (fun k ↦ k < 1250000)).card = 1250000 - s := by
          rw [show (Finset.Icc s m).filter (fun k ↦ k < 1250000) = Finset.Ico s 1250000 by
            ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega,
            Nat.card_Ico]
        have hα₂_ge : (150000 : ℝ) / ((m - s + 1 : ℕ) : ℝ) ≤ α₂ := by
          dsimp [α₂]; rw [hcard2_eq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 150000 ≤ 1250000 - s))
            (by positivity)
        dsimp [α₁]; linarith
      · linarith [hα₁_le1, hα₂_nn]
  change |(cdf ν₁ y + α₁ * (cdf ν₀ y - cdf ν₁ y)) -
    (cdf ν₁ y + α₂ * (cdf ν₀ y - cdf ν₁ y))| ≤ witnessBGapBound m s
  have hsub_eq : (cdf ν₁ y + α₁ * (cdf ν₀ y - cdf ν₁ y)) -
      (cdf ν₁ y + α₂ * (cdf ν₀ y - cdf ν₁ y)) = (α₁ - α₂) * (cdf ν₀ y - cdf ν₁ y) := by ring
  rw [hsub_eq, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα₂_le)]
  calc (α₁ - α₂) * |cdf ν₀ y - cdf ν₁ y|
      ≤ (α₁ - α₂) * (3 / 100) := mul_le_mul_of_nonneg_left hcdf_gap (sub_nonneg.mpr hα₂_le)
    _ = 3 / 100 * (α₁ - α₂) := mul_comm _ _
    _ ≤ witnessBGapBound m s := mul_le_mul_of_nonneg_left hsub_min (by norm_num)

private lemma alg2ActiveSet_zero_congr_lt {T : ℕ} {xBar h b δ : ℝ} {D₁ D₂ : ℕ → ℝ} {t : ℕ}
    (hD : ∀ j < t, D₁ j = D₂ j) :
    alg2ActiveSet T xBar h b δ D₁ 0 t = alg2ActiveSet T xBar h b δ D₂ 0 t := by
  ext y; simp only [mem_alg2ActiveSet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun k hk ↦ ?_
  have heq : empCdfInterval D₁ 0 k y = empCdfInterval D₂ 0 k y := by
    rw [empCdfInterval_def, empCdfInterval_def]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [hD j ((Finset.mem_Icc.mp hj).2.trans_lt (Finset.mem_Ico.mp hk).2)]
  rw [empGradInterval_newsvendorSubgrad h b D₁ (Nat.zero_le k),
    empGradInterval_newsvendorSubgrad h b D₂ (Nat.zero_le k), heq]

private lemma measurable_empCdfInterval_const {Ω : Type*} [MeasurableSpace Ω]
    {D : ℕ → Ω → ℝ} {s t : ℕ} (hD : ∀ k ≤ t, Measurable (D k)) (c : ℝ) :
    Measurable (fun ω ↦ empCdfInterval (fun k ↦ D k ω) s t c) := by
  rw [show (fun ω ↦ empCdfInterval (fun k ↦ D k ω) s t c) =
      fun ω ↦ ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t,
        (Set.Iic c).indicator (fun _ ↦ (1 : ℝ)) (D k ω) from funext fun ω ↦ by
    rw [empCdfInterval_def]
    exact congrArg (((t - s + 1 : ℕ) : ℝ)⁻¹ * ·)
      (Finset.sum_congr rfl fun k _ ↦ by simp [Set.indicator_apply])]
  exact measurable_const.mul (Finset.measurable_sum _ fun k hk ↦
    (measurable_const.indicator measurableSet_Iic).comp (hD k (Finset.mem_Icc.mp hk).2))

private lemma measurable_empGradInterval_const {Ω : Type*} [MeasurableSpace Ω]
    {h b : ℝ} {D : ℕ → Ω → ℝ} {l k : ℕ} (hlk : l ≤ k) (hD : ∀ j ≤ k, Measurable (D j))
    (c : ℝ) :
    Measurable (fun ω ↦ empGradInterval (newsvendorSubgrad h b) (fun j ↦ D j ω) l k c) := by
  rw [show (fun ω ↦ empGradInterval (newsvendorSubgrad h b) (fun j ↦ D j ω) l k c) =
      fun ω ↦ (h + b) * empCdfInterval (fun j ↦ D j ω) l k c - b from
    funext fun ω ↦ empGradInterval_newsvendorSubgrad h b (fun j ↦ D j ω) hlk c]
  exact (measurable_const.mul (measurable_empCdfInterval_const hD c)).sub measurable_const

private lemma measurable_sSup_alg2ActiveSet {Ω : Type*} [MeasurableSpace Ω]
    {T l m : ℕ} {xBar h b δ : ℝ} (hhb : 0 ≤ h + b)
    {D : ℕ → Ω → ℝ} (hD : ∀ k < m, Measurable (D k)) :
    Measurable (fun ω ↦ sSup (alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l m)) := by
  refine measurable_of_Ioi fun r ↦ ?_
  change MeasurableSet {ω | r < sSup (alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l m)}
  by_cases hr0 : r < 0
  · have huniv : {ω | r < sSup (alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l m)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_cases hne : (alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l m).Nonempty
      · exact hr0.trans_le (sSup_alg2ActiveSet_mem_Icc hne).1
      · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne, Real.sSup_empty]; exact hr0
    rw [huniv]; exact MeasurableSet.univ
  · push Not at hr0
    have heq : {ω | r < sSup (alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l m)} =
        ⋃ q : ℚ, if r < (q : ℝ) then
          {ω | (q : ℝ) ∈ alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l m} else ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; constructor
      · intro hlt
        have hne : (alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l m).Nonempty := by
          by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
          rw [hem, Real.sSup_empty] at hlt; linarith
        obtain ⟨z, hz, hrz⟩ := exists_lt_of_lt_csSup hne hlt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hrz
        refine ⟨q, ?_⟩; rw [ite_eq_left_of_eq_true _ _ (eq_true hq1)]
        exact alg2ActiveSet_downward hhb hz (hr0.trans hq1.le) hq2.le
      · rintro ⟨q, hq⟩; split_ifs at hq with hq1
        · exact hq1.trans_le (le_csSup ⟨xBar, fun _ hy ↦
            (alg2ActiveSet_subset_Icc T xBar h b δ (fun k ↦ D k ω) l m hy).2⟩ hq)
        · exact False.elim (Set.notMem_empty ω hq)
    rw [heq]; refine MeasurableSet.iUnion fun q ↦ ?_; split_ifs with hq1
    · rw [show {ω | (q : ℝ) ∈ alg2ActiveSet T xBar h b δ (fun k ↦ D k ω) l m} =
          {ω | (q : ℝ) ∈ Set.Icc 0 xBar} ∩ ⋂ k ∈ Finset.Ico l m,
            {ω | empGradInterval (newsvendorSubgrad h b) (fun j ↦ D j ω) l k q ≤ 2 * (h + b) *
              Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((k - l + 1 : ℕ) : ℝ))} by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
          mem_alg2ActiveSet_iff]]
      refine MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.biInter
        (Finset.Ico l m).countable_toSet fun k hk ↦ ?_)
      have hk' := Finset.mem_Ico.mp (Finset.mem_coe.mp hk)
      exact measurableSet_le (measurable_empGradInterval_const hk'.1
        (fun j hj ↦ hD j (hj.trans_lt hk'.2)) q) measurable_const
    · exact MeasurableSet.empty

private lemma measure_exists_eq_sSup_alg2ActiveSet_zero_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : ℕ} {xBar h b δ : ℝ} (hhb : 0 ≤ h + b)
    {G : ℕ → Measure ℝ} (hcont : ∀ t < T, Continuous (cdf (G t)))
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ)
    (hmap : ∀ t < T, μ.map (D t) = G t) :
    μ {ω | ∃ k < T, D k ω = sSup (alg2ActiveSet T xBar h b δ (fun j ↦ D j ω) 0 k)} = 0 := by
  have _ : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  rw [show {ω | ∃ k < T, D k ω = sSup (alg2ActiveSet T xBar h b δ (fun j ↦ D j ω) 0 k)} =
      ⋃ k : Fin T, {ω | D k.val ω =
        sSup (alg2ActiveSet T xBar h b δ (fun j ↦ D j ω) 0 k.val)} by
    ext ω; simp [Fin.exists_iff], measure_iUnion_null_iff]
  intro ⟨k, hk⟩
  let A : Finset (Fin T) := {⟨k, hk⟩}
  let B : Finset (Fin T) := Finset.univ.filter fun i : Fin T ↦ i.val < k
  have hind_AB := hindep.indepFun_finset A B
    (by rw [Finset.disjoint_singleton_left]; simp [B]) fun i ↦ hD i.val i.isLt
  let iA : A := ⟨⟨k, hk⟩, Finset.mem_singleton_self _⟩
  let extend : (B → ℝ) → ℕ → ℝ := fun v j ↦
    if hj : j < k then v ⟨⟨j, hj.trans hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩ else 0
  let ψ : (B → ℝ) → ℝ := fun v ↦ sSup (alg2ActiveSet T xBar h b δ (extend v) 0 k)
  have hψ_meas : Measurable ψ := measurable_sSup_alg2ActiveSet hhb (T := T)
    (D := fun j v ↦ extend v j) fun j hj ↦ by
      simp only [extend, hj, ↓reduceDIte]; exact measurable_pi_apply _
  let Y : Ω → ℝ := fun ω ↦ sSup (alg2ActiveSet T xBar h b δ (fun j ↦ D j ω) 0 k)
  have hY_eq : ψ ∘ (fun ω (i : B) ↦ D i.val.val ω) = Y := by
    ext ω; exact congrArg sSup (alg2ActiveSet_zero_congr_lt fun j hj ↦ by simp [extend, hj])
  have hind : IndepFun (D k) Y μ := by
    rw [← show (fun f : A → ℝ ↦ f iA) ∘ (fun ω (i : A) ↦ D i.val.val ω) = D k from rfl, ← hY_eq]
    exact hind_AB.comp (measurable_pi_apply iA) hψ_meas
  have hY_meas : Measurable Y := measurable_sSup_alg2ActiveSet hhb fun j hj ↦ hD j (hj.trans hk)
  let diag : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hdiag_meas : MeasurableSet diag := by
    rw [show diag = (fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' {0} by ext p; simp [diag, sub_eq_zero]]
    exact (measurable_fst.sub measurable_snd) (measurableSet_singleton 0)
  have _ : IsProbabilityMeasure (μ.map (D k)) :=
    (Measure.isProbabilityMeasure_map_iff (hD k hk).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (G k) := by rw [← hmap k hk]; infer_instance
  have hsing : ∀ y : ℝ, (G k) {y} = 0 := fun y ↦
    (Measure.continuousAt_cdf_iff (G k) y).mp (hcont k hk).continuousAt
  calc μ {ω | D k ω = Y ω}
      = μ.map (fun ω ↦ (D k ω, Y ω)) diag :=
        (Measure.map_apply ((hD k hk).prodMk hY_meas) hdiag_meas).symm
    _ = ((μ.map (D k)).prod (μ.map Y)) diag := by
        rw [hind.map_prod_eq_prod_map_map (hD k hk).aemeasurable hY_meas.aemeasurable]
    _ = ∫⁻ y, (μ.map (D k)) ((fun x ↦ (x, y)) ⁻¹' diag) ∂(μ.map Y) :=
        Measure.prod_apply_symm hdiag_meas
    _ = ∫⁻ y, (G k) {y} ∂(μ.map Y) := lintegral_congr fun y ↦ by rw [hmap k hk]; rfl
    _ = 0 := by simp_rw [hsing]; simp

private abbrev witnessBν₀ : Measure ℝ := witnessBMeasure (3 / 50) (94 / 9) (1 / 2) (3 / 5)
private abbrev witnessBν₁ : Measure ℝ :=
  witnessBMeasure (1 / 10 ^ 6) (999999 / 50000) (7 / 10) (4 / 5)
private abbrev witnessBG : ℕ → Measure ℝ :=
  fun t ↦ if t < 1250000 then witnessBν₀ else witnessBν₁
private def witnessBμ (T : ℕ) : Measure (Fin T → ℝ) :=
  Measure.pi (fun i : Fin T ↦ witnessBG i.val)
private def witnessBD (T : ℕ) : ℕ → (Fin T → ℝ) → ℝ :=
  fun t ω ↦ if ht : t < T then ω ⟨t, ht⟩ else 0

private lemma witnessB_dist_spec (T : ℕ) :
    IsProbabilityMeasure witnessBν₀ ∧ IsGlobalMinSep (3 / 50) 1 witnessBν₀ ∧
      cdf witnessBν₀ 0 = 0 ∧ cdf witnessBν₀ (1 / 2) = 3 / 100 ∧
    IsProbabilityMeasure witnessBν₁ ∧ IsGlobalMinSep (1 / 10 ^ 6) 1 witnessBν₁ ∧
      cdf witnessBν₁ 0 = 0 ∧ (∀ y ∈ Set.Icc (0 : ℝ) (7 / 10),
        cdf witnessBν₁ y = (1 / 10 ^ 6) * y) ∧
    IsProbabilityMeasure (witnessBμ T) ∧
      (∀ t < T, IsProbabilityMeasure (witnessBG t) ∧
        IsGlobalMinSep (1 / 10 ^ 6) 1 (witnessBG t)) ∧
      (∀ t < T, Measurable (witnessBD T t) ∧ (witnessBμ T).map (witnessBD T t) = witnessBG t) ∧
      iIndepFun (fun i : Fin T ↦ witnessBD T i.val) (witnessBμ T) := by
  obtain ⟨hprob₀, hsep₀, hcdf₀⟩ := witnessBMeasure_spec (c0 := 3 / 50) (c1 := 94 / 9)
    (a := 1 / 2) (b := 3 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨hprob₁, hsep₁, hcdf₁⟩ := witnessBMeasure_spec (c0 := 1 / 10 ^ 6) (c1 := 999999 / 50000)
    (a := 7 / 10) (b := 4 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hG_spec : ∀ t < T, IsProbabilityMeasure (witnessBG t) ∧
      IsGlobalMinSep (1 / 10 ^ 6) 1 (witnessBG t) := fun t _ ↦ by
    dsimp [witnessBG]; split_ifs
    · refine ⟨hprob₀, ?_⟩; rw [isGlobalMinSep_iff] at hsep₀ ⊢
      exact ⟨by norm_num, hsep₀.2.1, hsep₀.2.2.1, hsep₀.2.2.2.1, fun x hx ↦
        ⟨(hsep₀.2.2.2.2 x hx).1, by have := (hsep₀.2.2.2.2 x hx).2; norm_num at this ⊢; linarith⟩⟩
    · exact ⟨hprob₁, hsep₁⟩
  have _ : ∀ i : Fin T, IsProbabilityMeasure (witnessBG i.val) :=
    fun i ↦ (hG_spec i.val i.isLt).1
  have hD_spec : ∀ t < T, Measurable (witnessBD T t) ∧
      (witnessBμ T).map (witnessBD T t) = witnessBG t := fun t ht ↦ by
    have hproj : witnessBD T t = Function.eval ⟨t, ht⟩ := funext fun ω ↦ by
      simp [witnessBD, ht]
    refine ⟨hproj ▸ measurable_pi_apply _, ?_⟩
    rw [witnessBμ, hproj,
      (measurePreserving_eval (fun i : Fin T ↦ witnessBG i.val) ⟨t, ht⟩).map_eq]
  have hindep : iIndepFun (fun i : Fin T ↦ witnessBD T i.val) (witnessBμ T) := by
    have heval : (fun i : Fin T ↦ witnessBD T i.val) = fun i : Fin T ↦ Function.eval i :=
      funext fun i ↦ funext fun ω ↦ by simp [witnessBD]
    rw [heval, witnessBμ]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  refine ⟨hprob₀, hsep₀, ?_, ?_, hprob₁, hsep₁, ?_, fun y hy ↦ ?_,
      by dsimp [witnessBμ]; infer_instance, hG_spec, hD_spec, hindep⟩
  · rw [hcdf₀ 0 ⟨le_rfl, zero_le_one⟩, quadRamp_eq_zero_of_le (by norm_num) (by norm_num)]; ring
  · rw [hcdf₀ (1 / 2) ⟨by norm_num, by norm_num⟩, quadRamp_eq_zero_of_le le_rfl (by norm_num)]
    norm_num
  · rw [hcdf₁ 0 ⟨le_rfl, zero_le_one⟩, quadRamp_eq_zero_of_le (by norm_num) (by norm_num)]; ring
  · rw [hcdf₁ y ⟨hy.1, hy.2.trans (by norm_num)⟩, quadRamp_eq_zero_of_le hy.2 (by norm_num)]; ring

private lemma witnessB_pathwise_good {T : ℕ} (hT : T = 10 ^ 26) {x₀ x₁ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc 0 1 ∧ IsMinOn (newsvendorCost 4000 1 witnessBν₀) (Set.Icc 0 1) x₀)
    (hx₁ : x₁ ∈ Set.Icc 0 1 ∧ IsMinOn (newsvendorCost 4000 1 witnessBν₁) (Set.Icc 0 1) x₁)
    {d : ℕ → ℝ}
    (hgood : ∀ s t, s ≤ t → t < T → ksSupInterval d witnessBG s t ≤
      Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / ((1 : ℝ) / 3)) / ((t - s + 1 : ℕ) : ℝ))) :
    (∀ t < T, alg2RawEpochStart T 1 4000 1 (1 / 3) d t = 0) ∧
      ((T - 1250000 : ℕ) : ℝ) * ((1 : ℝ) / 10) ≤
        dynamicRegret (fun t x ↦ newsvendorCost 4000 1 (witnessBG t) x)
          (fun t ↦ alg2RawDecision T 1 4000 1 (1 / 3) d t)
          (fun t ↦ if t < 1250000 then x₀ else x₁) T := by
  have hT_ge : 1250000 ≤ T := by rw [hT]; norm_num
  have hT_eq : (T : ℝ) = (10 : ℝ) ^ (26 : ℕ) := by rw [hT]; norm_num
  obtain ⟨_, _, hcdf0_zero, hcdf0_half, _, hsep₁, hcdf1_zero, hcdf1_Icc, _⟩ := witnessB_dist_spec T
  obtain ⟨hL_gt, hL_lt⟩ := log_six_mul_ten_pow_52_bounds
  rw [← hT_eq] at hL_gt hL_lt
  have hzero_mem : ∀ k < T, (0 : ℝ) ∈ alg2ActiveSet T 1 4000 1 (1 / 3) d 0 (k + 1) := by
    intro k hk; rw [mem_alg2ActiveSet_iff]
    refine ⟨⟨le_rfl, zero_le_one⟩, fun j hj ↦ ?_⟩
    have hjk : j < T := (Finset.mem_Ico.mp hj).2.trans_le hk
    have havg0 : avgCdfInterval witnessBG 0 j 0 = 0 := by
      rw [avgCdfInterval_def, Finset.sum_eq_zero fun i _ ↦ by
        dsimp [witnessBG]; split_ifs <;> [exact hcdf0_zero; exact hcdf1_zero], mul_zero]
    have hemp0 := (abs_le.mp ((abs_empCdf_sub_avgCdf_le_ksSupInterval d witnessBG 0 j 0).trans
      (hgood 0 j (Nat.zero_le j) hjk))).2
    rw [empGradInterval_newsvendorSubgrad 4000 1 d (Nat.zero_le j) 0]
    linarith [Real.sqrt_nonneg (Real.log (2 * (T : ℝ) ^ 2 / ((1 : ℝ) / 3)) /
      ((j - 0 + 1 : ℕ) : ℝ))]
  have helim_half : alg2ActiveSet T 1 4000 1 (1 / 3) d 0 1250000 ⊆ Set.Icc 0 (1 / 2) := by
    intro y hy; rw [mem_alg2ActiveSet_iff] at hy; refine ⟨hy.1.1, ?_⟩
    by_contra hgt; push Not at hgt
    have h125 : ((1249999 - 0 + 1 : ℕ) : ℝ) = 1250000 := by norm_num
    have havg_ge : (3 : ℝ) / 100 ≤ avgCdfInterval witnessBG 0 1249999 y := by
      rw [avgCdfInterval_def]
      have hsum_ge : ∑ k ∈ Finset.Icc 0 1249999, cdf (witnessBG k) y ≥
          ∑ _k ∈ Finset.Icc 0 1249999, ((3 : ℝ) / 100) := Finset.sum_le_sum fun k hk ↦ by
        have hk' : k < 1250000 := Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2
        have hGk : witnessBG k = witnessBν₀ :=
          ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hk')
        rw [hGk, ← hcdf0_half]; exact monotone_cdf witnessBν₀ hgt.le
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        show ((1249999 + 1 - 0 : ℕ) : ℝ) = ((1249999 - 0 + 1 : ℕ) : ℝ) by norm_num] at hsum_ge
      have hmul := mul_le_mul_of_nonneg_left hsum_ge
        (by norm_num : (0 : ℝ) ≤ (((1249999 - 0 + 1 : ℕ) : ℝ))⁻¹)
      rwa [← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul] at hmul
    have hks_le := (abs_le.mp ((abs_empCdf_sub_avgCdf_le_ksSupInterval d witnessBG 0
      1249999 y).trans (hgood 0 1249999 (Nat.zero_le _) (by omega)))).1
    rw [h125] at hks_le
    have hsq_lt : Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / ((1 : ℝ) / 3)) / 1250000) <
        99 / 10000 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hk_in := hy.2 1249999 (Finset.mem_Ico.mpr ⟨Nat.zero_le _, by norm_num⟩)
    rw [empGradInterval_newsvendorSubgrad 4000 1 d (Nat.zero_le _) y, h125] at hk_in
    rw [show (4000 : ℝ) + 1 = 4001 by norm_num, show (2 : ℝ) * 4001 = 8002 by norm_num] at hk_in
    linarith
  have hno_restart : ∀ t < T, alg2RawEpochStart T 1 4000 1 (1 / 3) d t = 0 ∧
      (1250000 ≤ t → alg2RawDecision T 1 4000 1 (1 / 3) d t ≤ 1 / 2) := by
    intro t ht; induction t with
    | zero => exact ⟨rfl, fun h ↦ by omega⟩
    | succ m ih =>
      obtain ⟨hlm, _⟩ := ih (Nat.lt_of_succ_lt ht)
      have hact_m : alg2RawActiveSet T 1 4000 1 (1 / 3) d m =
          alg2ActiveSet T 1 4000 1 (1 / 3) d 0 m := by rw [alg2RawActiveSet_eq, hlm]
      have hX'_ne : (alg2ActiveSet T 1 4000 1 (1 / 3) d 0 (m + 1)).Nonempty :=
        ⟨0, hzero_mem m (Nat.lt_of_succ_lt ht)⟩
      have hx_mem : sSup (alg2RawActiveSet T 1 4000 1 (1 / 3) d m) ∈ Set.Icc (0 : ℝ) 1 := by
        rw [hact_m]; exact sSup_alg2ActiveSet_mem_Icc (by
          cases m with
          | zero => exact ⟨0, by simp⟩
          | succ k => exact ⟨0, hzero_mem k (by omega)⟩)
      have hno_ks : ¬ (alg2RawEpochStart T 1 4000 1 (1 / 3) d m < m ∧ ∃ s ∈ Finset.Icc
          (alg2RawEpochStart T 1 4000 1 (1 / 3) d m) m,
          detectThreshold T (1 / 3) (m - alg2RawEpochStart T 1 4000 1 (1 / 3) d m) (m - s + 1) <
            empKsDiffOn d (sSup (alg2RawActiveSet T 1 4000 1 (1 / 3) d m))
              (alg2RawEpochStart T 1 4000 1 (1 / 3) d m) (m - 1) s m) := by
        rw [hlm]; rintro ⟨hm_pos, s, hs, hks⟩
        have hs_le : s ≤ m := (Finset.mem_Icc.mp hs).2
        refine not_le_of_gt hks ((empKsDiffOn_le_iff hx_mem.1).mpr fun y hy ↦ ?_)
        have hdiff : |avgCdfInterval witnessBG 0 (m - 1) y - avgCdfInterval witnessBG s m y| ≤
            Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / ((1 : ℝ) / 3)) / ((m - 1 - 0 + 1 : ℕ) : ℝ)) +
              Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / ((1 : ℝ) / 3)) /
                ((m - s + 1 : ℕ) : ℝ)) := by
          have havg_const : ∀ a b, a ≤ b → b < 1250000 →
              avgCdfInterval witnessBG a b y = cdf witnessBν₀ y := fun a b hab hb ↦ by
            rw [avgCdfInterval_def]
            have hs' : ∑ k ∈ Finset.Icc a b, cdf (witnessBG k) y =
                ∑ _k ∈ Finset.Icc a b, cdf witnessBν₀ y := Finset.sum_congr rfl fun k hk ↦ by
              simp [witnessBG, (Finset.mem_Icc.mp hk).2.trans_lt hb]
            rw [hs', Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
              show b + 1 - a = b - a + 1 by omega, ← mul_assoc,
              inv_mul_cancel₀ (by positivity : ((b - a + 1 : ℕ) : ℝ) ≠ 0), one_mul]
          by_cases hm_pre : m < 1250000
          · rw [havg_const 0 (m - 1) (Nat.zero_le _) (by omega),
              havg_const s m hs_le hm_pre, sub_self, abs_zero]; positivity
          · push Not at hm_pre
            have hy_half : y ≤ 1 / 2 := hy.2.trans (by
              rw [hact_m]; exact csSup_le (by
                cases m with
                | zero => omega
                | succ k => exact ⟨0, hzero_mem k (by omega)⟩)
                fun z hz ↦ (helim_half (alg2ActiveSet_antitone hm_pre hz)).2)
            have hcdf_gap : |cdf witnessBν₀ y - cdf witnessBν₁ y| ≤ 3 / 100 := by
              have h0_nn := cdf_nonneg witnessBν₀ y; have h1_nn := cdf_nonneg witnessBν₁ y
              have h0_le : cdf witnessBν₀ y ≤ 3 / 100 :=
                hcdf0_half ▸ monotone_cdf witnessBν₀ hy_half
              have h1_le : cdf witnessBν₁ y ≤ 3 / 100 := by
                rw [hcdf1_Icc y ⟨hy.1, hy_half.trans (by norm_num)⟩]; linarith [hy.1]
              exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
            have h121_1 : Real.sqrt (121 / (m : ℝ)) ≤ Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 /
                ((1 : ℝ) / 3)) / ((m - 1 - 0 + 1 : ℕ) : ℝ)) := by
              rw [show m - 1 - 0 + 1 = m by omega]
              exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hL_gt.le (by positivity))
            have h121_2 : Real.sqrt (121 / ((m - s + 1 : ℕ) : ℝ)) ≤ Real.sqrt (Real.log
                (2 * (T : ℝ) ^ 2 / ((1 : ℝ) / 3)) / ((m - s + 1 : ℕ) : ℝ)) :=
              Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hL_gt.le (by positivity))
            linarith [witnessB_avgCdf_gap hcdf_gap hm_pre hs_le,
              witnessB_non_detection_bound hm_pre hs_le]
        rw [detectThreshold_def]
        have hg1 := hgood 0 (m - 1) (Nat.zero_le _) (by omega)
        have hg2 := hgood s m hs_le (Nat.lt_of_succ_lt ht)
        rw [show m - 1 - 0 + 1 = m - 0 by omega] at hg1 hdiff
        have htri : |empCdfInterval d 0 (m - 1) y - empCdfInterval d s m y| ≤
            |empCdfInterval d 0 (m - 1) y - avgCdfInterval witnessBG 0 (m - 1) y| +
              (|avgCdfInterval witnessBG 0 (m - 1) y - avgCdfInterval witnessBG s m y| +
                |empCdfInterval d s m y - avgCdfInterval witnessBG s m y|) := by
          rw [abs_sub_comm (empCdfInterval d s m y)]
          exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le _ _ _))
        have hks1 := (abs_empCdf_sub_avgCdf_le_ksSupInterval d witnessBG 0 (m - 1) y).trans hg1
        have hks2 := (abs_empCdf_sub_avgCdf_le_ksSupInterval d witnessBG s m y).trans hg2
        have hsq1_nn := Real.sqrt_nonneg (Real.log (2 * (T : ℝ) ^ 2 / ((1 : ℝ) / 3)) /
          ((m - 0 : ℕ) : ℝ))
        have hsq2_nn := Real.sqrt_nonneg (Real.log (2 * (T : ℝ) ^ 2 / ((1 : ℝ) / 3)) /
          ((m - s + 1 : ℕ) : ℝ))
        linarith
      have hX'_eq : {y ∈ alg2RawActiveSet T 1 4000 1 (1 / 3) d m |
          empGradInterval (newsvendorSubgrad 4000 1) d
            (alg2RawEpochStart T 1 4000 1 (1 / 3) d m) m y ≤
            2 * ((4000 : ℝ) + 1) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / ((1 : ℝ) / 3)) /
              ((m - alg2RawEpochStart T 1 4000 1 (1 / 3) d m + 1 : ℕ) : ℝ))} =
          alg2ActiveSet T 1 4000 1 (1 / 3) d 0 (m + 1) := by
        rw [hact_m, hlm, alg2ActiveSet_succ_of_ge (Nat.zero_le m)]
      have hnot_res : ¬ alg2RawRestartAt T 1 4000 1 (1 / 3) d m := by
        rw [alg2RawRestartAt_iff, hX'_eq]
        rintro (hem | hks)
        · exact hX'_ne.ne_empty hem
        · exact hno_ks hks
      have hstep_l : alg2RawEpochStart T 1 4000 1 (1 / 3) d (m + 1) = 0 := by
        rw [alg2RawEpochStart_succ, ite_eq_right_of_eq_false _ _ (eq_false hnot_res), hlm]
      refine ⟨hstep_l, fun hm1 ↦ ?_⟩
      rw [alg2RawDecision_def, alg2RawActiveSet_eq, hstep_l]
      exact csSup_le ⟨0, hzero_mem m (Nat.lt_of_succ_lt ht)⟩ fun z hz ↦
        (helim_half (alg2ActiveSet_antitone hm1 hz)).2
  refine ⟨fun t ht ↦ (hno_restart t ht).1, ?_⟩
  let xStar : ℕ → ℝ := fun t ↦ if t < 1250000 then x₀ else x₁
  have hgap_step : ∀ t ∈ Finset.Ico 1250000 T, (1 : ℝ) / 10 ≤
      newsvendorCost 4000 1 (witnessBG t) (alg2RawDecision T 1 4000 1 (1 / 3) d t) -
        newsvendorCost 4000 1 (witnessBG t) (xStar t) := fun t ht ↦ by
    have ht1 : 1250000 ≤ t := (Finset.mem_Ico.mp ht).1
    have ht2 : t < T := (Finset.mem_Ico.mp ht).2
    have hGt : witnessBG t = witnessBν₁ :=
      ite_eq_right_iff.mpr fun hlt ↦ False.elim ((not_lt.mpr ht1) hlt)
    have hxt : xStar t = x₁ := ite_eq_right_iff.mpr fun hlt ↦ False.elim ((not_lt.mpr ht1) hlt)
    have hdec_le := (hno_restart t ht2).2 ht1
    have hdec_nn : 0 ≤ alg2RawDecision T 1 4000 1 (1 / 3) d t := by
      rw [alg2RawDecision_def, alg2RawActiveSet_eq, (hno_restart t ht2).1]
      exact le_csSup ⟨1, fun _ hz ↦ (alg2ActiveSet_subset_Icc T 1 4000 1 (1 / 3) d 0 t hz).2⟩
        (by simpa [show t - 1 + 1 = t by omega] using hzero_mem (t - 1) (by omega))
    rw [hGt, hxt]
    have hmin_le : newsvendorCost 4000 1 witnessBν₁ x₁ ≤
        newsvendorCost 4000 1 witnessBν₁ (7 / 10) := hx₁.2 ⟨by norm_num, by norm_num⟩
    have hsub_int : newsvendorCost 4000 1 witnessBν₁ (alg2RawDecision T 1 4000 1 (1 / 3) d t) -
        newsvendorCost 4000 1 witnessBν₁ (7 / 10) =
        ∫ u in (alg2RawDecision T 1 4000 1 (1 / 3) d t)..(7 / 10),
          (-newsvendorGrad 4000 1 witnessBν₁ u) := by
      have h0 := newsvendorCost_sub_eq_integral_grad (h := 4000) (b := 1) hsep₁.2.2.1
        (alg2RawDecision T 1 4000 1 (1 / 3) d t) (7 / 10)
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg] at h0; exact h0
    have hg_cont : Continuous (fun u ↦ -newsvendorGrad 4000 1 witnessBν₁ u) :=
      ((continuous_const.mul hsep₁.2.2.2.1).sub continuous_const).neg
    have hint_ge : (1 : ℝ) / 10 ≤ ∫ u in (alg2RawDecision T 1 4000 1 (1 / 3) d t)..(7 / 10),
        (-newsvendorGrad 4000 1 witnessBν₁ u) := by
      refine le_trans ?_ (intervalIntegral.integral_mono_on (hdec_le.trans (by norm_num))
        (intervalIntegrable_const (c := (1 : ℝ) / 2)) (hg_cont.intervalIntegrable _ _)
        fun u hu ↦ ?_)
      · rw [intervalIntegral.integral_const, smul_eq_mul]; linarith [hdec_le]
      · rw [newsvendorGrad_def, hcdf1_Icc u ⟨hdec_nn.trans hu.1, hu.2⟩]; linarith [hu.2]
    linarith
  rw [dynamicRegret_def, ← Nat.Ico_zero_eq_range,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1250000) hT_ge]
  have hpre_nn : 0 ≤ ∑ t ∈ Finset.Ico 0 1250000,
      (newsvendorCost 4000 1 (witnessBG t) (alg2RawDecision T 1 4000 1 (1 / 3) d t) -
        newsvendorCost 4000 1 (witnessBG t) (xStar t)) := Finset.sum_nonneg fun t ht ↦ by
    have ht0 : t < 1250000 := (Finset.mem_Ico.mp ht).2
    have hGt : witnessBG t = witnessBν₀ := ite_eq_left_iff.mpr fun h ↦ False.elim (h ht0)
    have hxt : xStar t = x₀ := ite_eq_left_iff.mpr fun h ↦ False.elim (h ht0)
    have hdec_mem : alg2RawDecision T 1 4000 1 (1 / 3) d t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [alg2RawDecision_def, alg2RawActiveSet_eq, (hno_restart t (ht0.trans_le hT_ge)).1]
      exact sSup_alg2ActiveSet_mem_Icc (by
        cases t with
        | zero => exact ⟨0, by simp⟩
        | succ k => exact ⟨0, hzero_mem k (by omega)⟩)
    rw [hGt, hxt]; exact sub_nonneg.mpr (hx₀.2 hdec_mem)
  have hpost_ge := (Finset.sum_le_sum hgap_step).trans_eq' (by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm])
  linarith

private lemma witnessB_refute_of_ae_good {T : ℕ} (hT : T = 10 ^ 26)
    (dec : (Fin T → ℝ) → ℕ → ℝ)
    (hagree : ∃ NullSet : Set (Fin T → ℝ), witnessBμ T NullSet = 0 ∧
      ∀ ω ∈ goodEvent T (1 / 3) witnessBG (witnessBD T) \ NullSet,
        ∀ t < T, dec ω t =
          alg2RawDecision T 1 4000 1 (1 / 3) (fun k ↦ witnessBD T k ω) t) :
    IsProbabilityMeasure (witnessBμ T) ∧
      (∀ t < T, IsProbabilityMeasure (witnessBG t) ∧
        IsGlobalMinSep (1 / 10 ^ 6) 1 (witnessBG t)) ∧
      (∀ t < T, Measurable (witnessBD T t) ∧
        (witnessBμ T).map (witnessBD T t) = witnessBG t) ∧
      iIndepFun (fun i : Fin T ↦ witnessBD T i.val) (witnessBμ T) ∧
      ∃ xStar : ℕ → ℝ,
        (∀ t < T, xStar t ∈ Set.Icc 0 1 ∧
          IsMinOn (newsvendorCost 4000 1 (witnessBG t)) (Set.Icc 0 1) (xStar t)) ∧
        ∀ B < ((T - 1250000 : ℕ) : ℝ) * ((1 : ℝ) / 10),
          ¬ ((1 : ℝ) - 1 / 3 ≤ (witnessBμ T).real {ω |
            dynamicRegret (fun t x ↦ newsvendorCost 4000 1 (witnessBG t) x)
              (dec ω) xStar T ≤ B}) := by
  obtain ⟨NullSet, hnull, hagree_on⟩ := hagree
  obtain ⟨_, hsep₀, _, _, _, hsep₁, _, _, hμ_prob, hG_spec, hD_spec, hindep⟩ :=
    witnessB_dist_spec T
  obtain ⟨x₀, hx₀_spec, _⟩ := hsep₀.exists_unique_minimizer
    (by norm_num : (0 : ℝ) ≤ 4000) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
  obtain ⟨x₁, hx₁_spec, _⟩ := hsep₁.exists_unique_minimizer
    (by norm_num : (0 : ℝ) ≤ 4000) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
  let xStar : ℕ → ℝ := fun t ↦ if t < 1250000 then x₀ else x₁
  refine ⟨hμ_prob, hG_spec, hD_spec, hindep, xStar, fun t _ ↦ ?_, ?_⟩
  · dsimp [xStar, witnessBG]; split_ifs <;> [exact hx₀_spec; exact hx₁_spec]
  · let Good := goodEvent T (1 / 3) witnessBG (witnessBD T)
    let reg := fun ω ↦ dynamicRegret (fun t x ↦ newsvendorCost 4000 1 (witnessBG t) x)
      (dec ω) xStar T
    let gap : ℝ := ((T - 1250000 : ℕ) : ℝ) * ((1 : ℝ) / 10)
    let BadGap : Set (Fin T → ℝ) := {ω | reg ω < gap}
    have hgood_prob : (2 : ℝ) / 3 ≤ (witnessBμ T).real Good := by
      have hge := goodEvent_measureReal_ge (by rw [hT]; norm_num : 1 ≤ T)
        (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 : ℝ) / 3 < 1)
        (fun t ht ↦ (hD_spec t ht).1) hindep (fun t ht ↦ (hD_spec t ht).2)
      linarith
    have hdisj : Disjoint (Good \ NullSet) BadGap := Set.disjoint_left.mpr fun ω hω hbad ↦ by
      have hreg_eq : reg ω = dynamicRegret (fun t x ↦ newsvendorCost 4000 1 (witnessBG t) x)
          (fun t ↦ alg2RawDecision T 1 4000 1 (1 / 3) (fun k ↦ witnessBD T k ω) t) xStar T := by
        simp only [reg, dynamicRegret_def]
        exact Finset.sum_congr rfl fun t ht ↦ by rw [hagree_on ω hω t (Finset.mem_range.mp ht)]
      exact not_lt_of_ge (hreg_eq ▸ (witnessB_pathwise_good hT hx₀_spec hx₁_spec
        (mem_goodEvent_iff.mp hω.1)).2) hbad
    have hg_meas := measurableSet_goodEvent (δ := 1 / 3) (fun t ht ↦ (hG_spec t ht).1)
      (fun t ht ↦ (hD_spec t ht).1)
    have hbad_le : (witnessBμ T).real BadGap ≤ 1 / 3 := by
      have hsub : BadGap ⊆ Goodᶜ ∪ NullSet := fun ω hbad ↦ by
        by_cases hg : ω ∈ Good
        · right; by_contra hnot; exact (Set.disjoint_left.mp hdisj) ⟨hg, hnot⟩ hbad
        · left; exact hg
      have hnull_real : (witnessBμ T).real NullSet = 0 := by simp [measureReal_def, hnull]
      calc (witnessBμ T).real BadGap ≤ (witnessBμ T).real (Goodᶜ ∪ NullSet) := measureReal_mono hsub
        _ ≤ (witnessBμ T).real Goodᶜ + (witnessBμ T).real NullSet := measureReal_union_le _ _
        _ = 1 - (witnessBμ T).real Good + 0 := by rw [probReal_compl_eq_one_sub hg_meas, hnull_real]
        _ ≤ 1 / 3 := by linarith
    intro B hB hprob
    change (1 : ℝ) - 1 / 3 ≤ (witnessBμ T).real {ω | reg ω ≤ B} at hprob
    have hle : (witnessBμ T).real {ω | reg ω ≤ B} ≤ (witnessBμ T).real BadGap :=
      measureReal_mono fun _ h ↦ lt_of_le_of_lt h hB
    linarith

private lemma witnessB_five_bounds_lt_gap {T : ℕ} (hT : T = 10 ^ 26) :
    let gap : ℝ := ((T - 1250000 : ℕ) : ℝ) * ((1 : ℝ) / 10)
    let L' := Real.log (2 * (T : ℝ) ^ 2 / ((1 : ℝ) / 3))
    32 * (1 : ℝ) * (4000 + 1) *
        Real.sqrt (((switchCount witnessBG 0 (T - 1) + 1 : ℕ) : ℝ) * (T : ℝ) * L') < gap ∧
      80 * (1 : ℝ) * (4000 + 1) *
        (tvVariation witnessBG 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
        (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L' < gap ∧
      64 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) *
        ((switchCount witnessBG 0 (T - 1) + 1 : ℕ) : ℝ) * L' *
        (1 + Real.log ((T : ℝ) / (max (switchCount witnessBG 0 (T - 1)) 1 : ℕ))) < gap ∧
      128 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) *
        (tvVariation witnessBG 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
        Real.log (T : ℝ) * Real.sqrt L' < gap ∧
      128 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) *
        (tvVariation witnessBG 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
        (1 + Real.log (T : ℝ)) * L' < gap := by
  dsimp only
  have hT_ge : 2000000 ≤ T := by rw [hT]; norm_num
  have hT_eq : (T : ℝ) = (10 : ℝ) ^ (26 : ℕ) := by rw [hT]; norm_num
  obtain ⟨_, _, _, _, _, _, _, _, _, hG_spec, _⟩ := witnessB_dist_spec T
  obtain ⟨hL_gt, hL_lt⟩ := log_six_mul_ten_pow_52_bounds
  rw [← hT_eq] at hL_gt hL_lt
  let S' := switchCount witnessBG 0 (T - 1)
  let V' := tvVariation witnessBG 0 (T - 1)
  let L' := Real.log (2 * (T : ℝ) ^ 2 / ((1 : ℝ) / 3))
  let gap : ℝ := ((T - 1250000 : ℕ) : ℝ) * ((1 : ℝ) / 10)
  have hL'_gt : 121 < L' := hL_gt
  have hL'_lt : L' < 122 := hL_lt
  have hS_le : S' ≤ 1 := by
    dsimp only [S']; rw [switchCount_def]
    have hsub : Finset.Ioc 0 (T - 1) = insert 1250000 ((Finset.Ioc 0 (T - 1)).erase 1250000) :=
      (Finset.insert_erase (Finset.mem_Ioc.mpr ⟨by norm_num, by omega⟩)).symm
    rw [hsub, Finset.sum_insert (Finset.notMem_erase _ _), Finset.sum_eq_zero fun k hk ↦ by
      have hne : k ≠ 1250000 := (Finset.mem_erase.mp hk).1
      have heq : witnessBG k = witnessBG (k - 1) := by
        dsimp [witnessBG]; split_ifs <;> first | rfl | omega
      rw [heq]; simp]
    split_ifs <;> norm_num
  have hV_nn : 0 ≤ V' := tvVariation_nonneg witnessBG 0 (T - 1)
  have hV_le : V' ≤ 1 := by
    dsimp only [V']; rw [tvVariation_def]
    have hsub : Finset.Ioc 0 (T - 1) = insert 1250000 ((Finset.Ioc 0 (T - 1)).erase 1250000) :=
      (Finset.insert_erase (Finset.mem_Ioc.mpr ⟨by norm_num, by omega⟩)).symm
    rw [hsub, Finset.sum_insert (Finset.notMem_erase _ _), Finset.sum_eq_zero fun k hk ↦ by
      have hne : k ≠ 1250000 := (Finset.mem_erase.mp hk).1
      have heq : witnessBG k = witnessBG (k - 1) := by
        dsimp [witnessBG]; split_ifs <;> first | rfl | omega
      rw [heq]; simp, add_zero]
    have : IsProbabilityMeasure (witnessBG 1250000) := (hG_spec 1250000 (by omega)).1
    have : IsProbabilityMeasure (witnessBG (1250000 - 1)) := (hG_spec (1250000 - 1) (by omega)).1
    exact probTvDist_le_one _ _
  have hgap_eq : gap = ((10 : ℝ) ^ (26 : ℕ) - 1250000) * ((1 : ℝ) / 10) := by
    dsimp only [gap]; rw [Nat.cast_sub (by omega), hT_eq]; norm_num
  have hS_real : ((S' + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : S' + 1 ≤ 2)
  have hV13 : V' ^ ((1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hV_nn hV_le (by norm_num)
  have hV23 : V' ^ ((2 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hV_nn hV_le (by norm_num)
  have hT_le_27 : (T : ℝ) ≤ (10 : ℝ) ^ (27 : ℕ) := by rw [hT_eq]; norm_num
  have hT23 : (T : ℝ) ^ ((2 : ℝ) / 3) ≤ (10 : ℝ) ^ (18 : ℕ) := by
    refine (Real.rpow_le_rpow (by positivity) hT_le_27 (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast (10 : ℝ) 27, ← Real.rpow_mul (by norm_num),
      show ((27 : ℕ) : ℝ) * ((2 : ℝ) / 3) = ((18 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hT13 : (T : ℝ) ^ ((1 : ℝ) / 3) ≤ (10 : ℝ) ^ (9 : ℕ) := by
    refine (Real.rpow_le_rpow (by positivity) hT_le_27 (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast (10 : ℝ) 27, ← Real.rpow_mul (by norm_num),
      show ((27 : ℕ) : ℝ) * ((1 : ℝ) / 3) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsqL_le : Real.sqrt L' ≤ 12 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by rw [hT_eq]; norm_num)
  have hlogT_le : Real.log (T : ℝ) ≤ 122 :=
    (Real.log_le_log (by positivity) (by rw [hT_eq]; norm_num :
      (T : ℝ) ≤ 2 * (T : ℝ) ^ 2 / ((1 : ℝ) / 3))).trans hL'_lt.le
  have hmax_ge1 : (1 : ℝ) ≤ ((max S' 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (le_max_right _ _)
  have hlogS_nn : 0 ≤ 1 + Real.log ((T : ℝ) / ((max S' 1 : ℕ) : ℝ)) := by
    have hmax_le : ((max S' 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : max S' 1 ≤ T)
    linarith [Real.log_nonneg ((one_le_div (by positivity)).mpr hmax_le)]
  have hlogS_le : 1 + Real.log ((T : ℝ) / ((max S' 1 : ℕ) : ℝ)) ≤ 123 := by
    have hle : Real.log ((T : ℝ) / ((max S' 1 : ℕ) : ℝ)) ≤ Real.log (T : ℝ) :=
      Real.log_le_log (div_pos (by positivity) (by positivity))
        (div_le_self (by positivity) hmax_ge1)
    exact (add_le_add_right hle 1).trans (by linarith)
  have hbd1 : 32 * (1 : ℝ) * (4000 + 1) *
      Real.sqrt (((S' + 1 : ℕ) : ℝ) * (T : ℝ) * L') < gap := by
    have hsq_lt : Real.sqrt (((S' + 1 : ℕ) : ℝ) * (T : ℝ) * L') < (10 : ℝ) ^ (15 : ℕ) := by
      rw [Real.sqrt_lt' (by positivity)]
      have h1 : ((S' + 1 : ℕ) : ℝ) * (T : ℝ) * L' ≤ 2 * (T : ℝ) * 122 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hS_real (by positivity)) hL'_lt.le
          (by linarith) (by positivity)
      have h2 : 2 * (T : ℝ) * 122 < ((10 : ℝ) ^ (15 : ℕ)) ^ 2 := by rw [hT_eq]; norm_num
      linarith
    have hnum : 32 * (1 : ℝ) * (4000 + 1) * (10 : ℝ) ^ (15 : ℕ) < gap :=
      hgap_eq.symm ▸ (by norm_num)
    linarith [mul_lt_mul_of_pos_left hsq_lt (by norm_num : (0 : ℝ) < 32 * 1 * (4000 + 1))]
  have hbd2 : 80 * (1 : ℝ) * (4000 + 1) * (V' ^ ((1 : ℝ) / 3) + 1) *
      (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L' < gap := by
    have h1 : (V' ^ ((1 : ℝ) / 3) + 1) * (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L' ≤
        2 * (10 : ℝ) ^ (18 : ℕ) * 12 :=
      mul_le_mul (mul_le_mul (by linarith) hT23 (by positivity) (by norm_num)) hsqL_le
        (Real.sqrt_nonneg _) (by positivity)
    have h2 : 80 * (1 : ℝ) * (4000 + 1) * ((V' ^ ((1 : ℝ) / 3) + 1) *
        (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L') ≤ 80 * (1 : ℝ) * (4000 + 1) *
        (2 * (10 : ℝ) ^ (18 : ℕ) * 12) := mul_le_mul_of_nonneg_left h1 (by norm_num)
    have h3 : 80 * (1 : ℝ) * (4000 + 1) * (2 * (10 : ℝ) ^ (18 : ℕ) * 12) < gap :=
      hgap_eq.symm ▸ (by norm_num)
    calc 80 * (1 : ℝ) * (4000 + 1) * (V' ^ ((1 : ℝ) / 3) + 1) * (T : ℝ) ^ ((2 : ℝ) / 3) *
          Real.sqrt L'
      _ = 80 * (1 : ℝ) * (4000 + 1) * ((V' ^ ((1 : ℝ) / 3) + 1) *
          (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L') := by ring
      _ < gap := lt_of_le_of_lt h2 h3
  have hbd3 : 64 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) * ((S' + 1 : ℕ) : ℝ) * L' *
      (1 + Real.log ((T : ℝ) / ((max S' 1 : ℕ) : ℝ))) < gap := by
    have h1 : ((S' + 1 : ℕ) : ℝ) * L' * (1 + Real.log ((T : ℝ) / ((max S' 1 : ℕ) : ℝ))) ≤
        2 * 122 * 123 :=
      mul_le_mul (mul_le_mul hS_real hL'_lt.le (by linarith) (by norm_num)) hlogS_le hlogS_nn
        (by norm_num)
    have h2 : 64 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) * (((S' + 1 : ℕ) : ℝ) * L' *
        (1 + Real.log ((T : ℝ) / ((max S' 1 : ℕ) : ℝ)))) ≤
        64 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) * (2 * 122 * 123) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have h3 : 64 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) * (2 * 122 * 123) < gap :=
      hgap_eq.symm ▸ (by norm_num)
    calc 64 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) * ((S' + 1 : ℕ) : ℝ) * L' *
          (1 + Real.log ((T : ℝ) / ((max S' 1 : ℕ) : ℝ)))
      _ = 64 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) * (((S' + 1 : ℕ) : ℝ) * L' *
          (1 + Real.log ((T : ℝ) / ((max S' 1 : ℕ) : ℝ)))) := by ring
      _ < gap := lt_of_le_of_lt h2 h3
  have hbd5 : 128 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) *
      (V' ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) * (1 + Real.log (T : ℝ)) * L' < gap := by
    have hm := mul_le_mul hV23 hT13 (by positivity) zero_le_one
    have h1 : (V' ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
        ((1 + Real.log (T : ℝ)) * L') ≤ ((10 : ℝ) ^ (9 : ℕ) + 1) * (123 * 122) :=
      mul_le_mul (by linarith) (mul_le_mul (by linarith) hL'_lt.le (by linarith) (by norm_num))
        (by positivity) (by positivity)
    have h2 : 128 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) * ((V' ^ ((2 : ℝ) / 3) *
        (T : ℝ) ^ ((1 : ℝ) / 3) + 1) * ((1 + Real.log (T : ℝ)) * L')) ≤
        128 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) * (((10 : ℝ) ^ (9 : ℕ) + 1) * (123 * 122)) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have h3 : 128 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) *
        (((10 : ℝ) ^ (9 : ℕ) + 1) * (123 * 122)) < gap := hgap_eq.symm ▸ (by norm_num)
    calc 128 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) *
          (V' ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) * (1 + Real.log (T : ℝ)) * L'
      _ = 128 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) * ((V' ^ ((2 : ℝ) / 3) *
          (T : ℝ) ^ ((1 : ℝ) / 3) + 1) * ((1 + Real.log (T : ℝ)) * L')) := by ring
      _ < gap := lt_of_le_of_lt h2 h3
  have hbd4 : 128 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) *
      (V' ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) * Real.log (T : ℝ) * Real.sqrt L' <
      gap := by
    have h1 : Real.log (T : ℝ) * Real.sqrt L' ≤ (1 + Real.log (T : ℝ)) * L' :=
      mul_le_mul (by linarith) (by linarith) (Real.sqrt_nonneg _) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 128 *
      (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) * (V' ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1))
    calc 128 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) * (V' ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) +
          1) * Real.log (T : ℝ) * Real.sqrt L'
      _ = 128 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) * (V' ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) +
          1) * (Real.log (T : ℝ) * Real.sqrt L') := by ring
      _ ≤ 128 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) * (V' ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) +
          1) * ((1 + Real.log (T : ℝ)) * L') := h2
      _ = 128 * (((4000 : ℝ) + 1) / (1 / 10 ^ 6)) * (V' ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) +
          1) * (1 + Real.log (T : ℝ)) * L' := by ring
      _ < gap := hbd5
  exact ⟨hbd1, hbd2, hbd3, hbd4, hbd5⟩

/-- **Counterexample Witness B (continuous `IsGlobalMinSep` demand,
`\label{thm:censored-nvp-ub-general}` and `\label{thm:censored-nvp-ub-pl}`)**: on a two-regime
continuous `10^{-6}`-globally minimally separated demand sequence (`S = 1, V ≤ 1`), literal
Algorithm 2 eliminates `(1/2, 1]` before the regime change at `n₁ = 1,250,000`, never detects the
change on `[0, x_t] ⊆ [0, 1/2]`, and incurs linear regret `≥ (T - n₁) / 10` on `goodEvent`
(probability `≥ 2/3 > δ = 1/3`), individually violating all upper bounds of
`\label{thm:censored-nvp-ub-general}` and `\label{thm:censored-nvp-ub-pl}` (both printed and
log-repaired). -/
theorem not_alg2Raw_censored_continuous_minSep :
    let T := 10 ^ 26
    let h : ℝ := 4000
    let b : ℝ := 1
    let xBar : ℝ := 1
    let α : ℝ := 1 / 10 ^ 6
    let δ : ℝ := 1 / 3
    let ν₀ := witnessBMeasure (3 / 50) (94 / 9) (1 / 2) (3 / 5)
    let ν₁ := witnessBMeasure (1 / 10 ^ 6) (999999 / 50000) (7 / 10) (4 / 5)
    let G : ℕ → Measure ℝ := fun t ↦ if t < 1250000 then ν₀ else ν₁
    let μ : Measure (Fin T → ℝ) := Measure.pi (fun i : Fin T ↦ G i.val)
    let D : ℕ → (Fin T → ℝ) → ℝ := fun t ω ↦ if ht : t < T then ω ⟨t, ht⟩ else 0
    let L := Real.log (2 * (T : ℝ) ^ 2 / δ)
    IsProbabilityMeasure μ ∧
      (∀ t < T, IsProbabilityMeasure (G t) ∧ IsGlobalMinSep α xBar (G t)) ∧
      (∀ t < T, Measurable (D t) ∧ μ.map (D t) = G t) ∧
      iIndepFun (fun i : Fin T ↦ D i.val) μ ∧
      ∃ xStar : ℕ → ℝ,
        (∀ t < T, xStar t ∈ Set.Icc 0 xBar ∧
          IsMinOn (newsvendorCost h b (G t)) (Set.Icc 0 xBar) (xStar t)) ∧
        ¬ (1 - δ ≤ μ.real {ω |
          dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
              (fun t ↦ alg2RawDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T ≤
            32 * xBar * (h + b) *
              Real.sqrt (((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * (T : ℝ) * L)}) ∧
        ¬ (1 - δ ≤ μ.real {ω |
          dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
              (fun t ↦ alg2RawDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T ≤
            80 * xBar * (h + b) * (tvVariation G 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
              (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L}) ∧
        ¬ (1 - δ ≤ μ.real {ω |
          dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
              (fun t ↦ alg2RawDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T ≤
            64 * ((h + b) / α) * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * L *
              (1 + Real.log ((T : ℝ) / (max (switchCount G 0 (T - 1)) 1 : ℕ)))}) ∧
        ¬ (1 - δ ≤ μ.real {ω |
          dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
              (fun t ↦ alg2RawDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T ≤
            128 * ((h + b) / α) * (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) *
              (T : ℝ) ^ ((1 : ℝ) / 3) + 1) * Real.log (T : ℝ) * Real.sqrt L}) ∧
        ¬ (1 - δ ≤ μ.real {ω |
          dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
              (fun t ↦ alg2RawDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T ≤
            128 * ((h + b) / α) * (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) *
              (T : ℝ) ^ ((1 : ℝ) / 3) + 1) * (1 + Real.log (T : ℝ)) * L}) := by
  dsimp only
  set T := 10 ^ 26
  have hT : T = 10 ^ 26 := rfl
  obtain ⟨h1, h2, h3, h4, xStar, hx, href⟩ :=
    witnessB_refute_of_ae_good hT _ ⟨∅, measure_empty, fun _ _ _ _ ↦ rfl⟩
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := witnessB_five_bounds_lt_gap hT
  exact ⟨h1, h2, h3, h4, xStar, hx, href _ hb1, href _ hb2, href _ hb3, href _ hb4, href _ hb5⟩

/-- **Counterexample Witness B (censored-feedback continuous `IsGlobalMinSep` demand,
`\label{thm:censored-nvp-ub-general}` and `\label{thm:censored-nvp-ub-pl}`)**: on the same
two-regime continuous `10^{-6}`-globally minimally separated demand sequence (`S = 1, V ≤ 1`),
censored-feedback literal Algorithm 2 (`alg2RawCensoredDecision` observing `min x (D_k ω)`) almost
surely avoids boundary collisions `D_k ω = alg2RawDecision ... k` on `goodEvent` (since the epoch
start stays `0`), matches `alg2RawDecision` pathwise on `goodEvent \ NullSet`, and violates all
five upper bounds of `\label{thm:censored-nvp-ub-general}` and `\label{thm:censored-nvp-ub-pl}`
(both printed and log-repaired). -/
theorem not_alg2RawCensored_continuous_minSep :
    let T := 10 ^ 26
    let h : ℝ := 4000
    let b : ℝ := 1
    let xBar : ℝ := 1
    let α : ℝ := 1 / 10 ^ 6
    let δ : ℝ := 1 / 3
    let ν₀ := witnessBMeasure (3 / 50) (94 / 9) (1 / 2) (3 / 5)
    let ν₁ := witnessBMeasure (1 / 10 ^ 6) (999999 / 50000) (7 / 10) (4 / 5)
    let G : ℕ → Measure ℝ := fun t ↦ if t < 1250000 then ν₀ else ν₁
    let μ : Measure (Fin T → ℝ) := Measure.pi (fun i : Fin T ↦ G i.val)
    let D : ℕ → (Fin T → ℝ) → ℝ := fun t ω ↦ if ht : t < T then ω ⟨t, ht⟩ else 0
    let L := Real.log (2 * (T : ℝ) ^ 2 / δ)
    IsProbabilityMeasure μ ∧
      (∀ t < T, IsProbabilityMeasure (G t) ∧ IsGlobalMinSep α xBar (G t)) ∧
      (∀ t < T, Measurable (D t) ∧ μ.map (D t) = G t) ∧
      iIndepFun (fun i : Fin T ↦ D i.val) μ ∧
      ∃ xStar : ℕ → ℝ,
        (∀ t < T, xStar t ∈ Set.Icc 0 xBar ∧
          IsMinOn (newsvendorCost h b (G t)) (Set.Icc 0 xBar) (xStar t)) ∧
        ¬ (1 - δ ≤ μ.real {ω |
          dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
              (fun t ↦ alg2RawCensoredDecision T xBar h b δ
                (fun k x ↦ min x (D k ω)) t) xStar T ≤
            32 * xBar * (h + b) *
              Real.sqrt (((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * (T : ℝ) * L)}) ∧
        ¬ (1 - δ ≤ μ.real {ω |
          dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
              (fun t ↦ alg2RawCensoredDecision T xBar h b δ
                (fun k x ↦ min x (D k ω)) t) xStar T ≤
            80 * xBar * (h + b) * (tvVariation G 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
              (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L}) ∧
        ¬ (1 - δ ≤ μ.real {ω |
          dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
              (fun t ↦ alg2RawCensoredDecision T xBar h b δ
                (fun k x ↦ min x (D k ω)) t) xStar T ≤
            64 * ((h + b) / α) * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * L *
              (1 + Real.log ((T : ℝ) / (max (switchCount G 0 (T - 1)) 1 : ℕ)))}) ∧
        ¬ (1 - δ ≤ μ.real {ω |
          dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
              (fun t ↦ alg2RawCensoredDecision T xBar h b δ
                (fun k x ↦ min x (D k ω)) t) xStar T ≤
            128 * ((h + b) / α) * (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) *
              (T : ℝ) ^ ((1 : ℝ) / 3) + 1) * Real.log (T : ℝ) * Real.sqrt L}) ∧
        ¬ (1 - δ ≤ μ.real {ω |
          dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
              (fun t ↦ alg2RawCensoredDecision T xBar h b δ
                (fun k x ↦ min x (D k ω)) t) xStar T ≤
            128 * ((h + b) / α) * (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) *
              (T : ℝ) ^ ((1 : ℝ) / 3) + 1) * (1 + Real.log (T : ℝ)) * L}) := by
  dsimp only
  set T := 10 ^ 26
  have hT : T = 10 ^ 26 := rfl
  obtain ⟨_, hsep₀, _, _, _, hsep₁, _, _, _, hG_spec, hD_spec, hindep⟩ := witnessB_dist_spec T
  obtain ⟨x₀, hx₀_spec, _⟩ := hsep₀.exists_unique_minimizer
    (by norm_num : (0 : ℝ) ≤ 4000) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
  obtain ⟨x₁, hx₁_spec, _⟩ := hsep₁.exists_unique_minimizer
    (by norm_num : (0 : ℝ) ≤ 4000) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
  let NullSet : Set (Fin T → ℝ) := {ω | ∃ k < T, witnessBD T k ω =
    sSup (alg2ActiveSet T 1 4000 1 (1 / 3) (fun j ↦ witnessBD T j ω) 0 k)}
  have hnull : witnessBμ T NullSet = 0 :=
    measure_exists_eq_sSup_alg2ActiveSet_zero_eq_zero (by norm_num)
      (fun t ht ↦ (hG_spec t ht).2.2.2.2.1) (fun t ht ↦ (hD_spec t ht).1)
      hindep (fun t ht ↦ (hD_spec t ht).2)
  obtain ⟨h1, h2, h3, h4, xStar, hx, href⟩ :=
    witnessB_refute_of_ae_good hT _ ⟨NullSet, hnull, fun ω hω t ht ↦ by
      have hno := (witnessB_pathwise_good hT hx₀_spec hx₁_spec (mem_goodEvent_iff.mp hω.1)).1
      refine alg2RawCensoredDecision_eq_alg2Raw_of_ne fun k hk ↦ ?_
      have hkT : k < T := hk.trans ht
      have hdec_eq : alg2RawDecision T 1 4000 1 (1 / 3) (fun j ↦ witnessBD T j ω) k =
          sSup (alg2ActiveSet T 1 4000 1 (1 / 3) (fun j ↦ witnessBD T j ω) 0 k) := by
        rw [alg2RawDecision_def, alg2RawActiveSet_eq, hno k hkT]
      rw [hdec_eq]
      exact fun heq ↦ hω.2 ⟨k, hkT, heq⟩⟩
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := witnessB_five_bounds_lt_gap hT
  exact ⟨h1, h2, h3, h4, xStar, hx, href _ hb1, href _ hb2, href _ hb3, href _ hb4, href _ hb5⟩

end ContinuousCounterexample

end Papers.arxiv_2509_18709

end
