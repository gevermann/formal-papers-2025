module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunyuan Shang, Ziyuan Shi, Mohamed-Slim
   Alouini, "SLIPT for Underwater IoT: System Modeling and Performance Analysis",
   arXiv:2511.09680, https://arxiv.org/abs/2511.09680. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FoxH.Basic
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2511_09680.FoxHBridge
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Cdf

/-!
# Modulation Parameters, Generalized BER Integral, and Laplace--Fox-$H$ Bridge

Formalizes Section III.F (Average Bit-Error Rate, Eqs. (25)--(26) and Table III) of
*SLIPT for Underwater IoT: System Modeling and Performance Analysis* (`arXiv:2511.09680`):

1. **Generalized BER integral (`DefI`, Eq. (26))**: `berIntegral`, the Tonelli bridge
   `berIntegral_cdf_eq_half_expectation_regularizedUpperGamma` connecting `berIntegral (cdf μ)`
   to the upper incomplete Gamma expectation, and the `pB = 1 / 2` specializations
   `regularizedUpperGamma_half_eq_erfc`, `berIntegral_cdf_half_eq_half_expectation_erfc`, and
   `berIntegral_cdf_half_hasLaw_eq` in terms of `TauCeti.Real.erfc`.
2. **Table III modulation schemes and Eq. (25) (`avgBER`)**: `avgBER`, M-PSK (`mpskDelta`,
   `mpskNumTerms`, `mpskQ`, `mpskBER`), M-QAM (`mqamDelta`, `mqamNumTerms`, `mqamQ`, `mqamBER`),
   and OOK (`ookBER`), with parameter positivity lemmas and conditional `erfc` expectation
   representations (`avgBER_cdf_half_eq_sum_erfc`, `mpskBER_cdf_eq`, `mqamBER_cdf_eq`,
   `ookBER_cdf_eq`, and `HasLaw` corollaries).
3. **Laplace--Fox-$H$ bridge for Corollary 3.2**: `berIntegral_foxH_term` and its unit-weight
   Meijer-$G$ specialization `berIntegral_meijerG_unit_term`.

## Source correspondence

* `FSO_HAP_IRS.tex`: Section III.F, Eqs. (27)--(28) (`\label{DefI}`), Table III
  (`\label{tab:my_label}`), and the Laplace integration step in Corollary 4
  (`\label{corollary32}`, Appendix `\label{app:proof_I_gammau}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09680

open MeasureTheory ProbabilityTheory Real Set
open scoped Topology Interval

/-! ### 1. Generalized BER Integral (`DefI`, Eq. (26)) and Tonelli Bridge -/

section GeneralizedBERIntegral

/-- Generalized BER integral `I(pB, qB)` given by
`qB ^ pB / (2 * Γ(pB)) * ∫ γ in (0, ∞), γ ^ (pB - 1) * exp(-qB * γ) * F(γ)`. -/
def berIntegral (F : ℝ → ℝ) (pB qB : ℝ) : ℝ :=
  qB ^ pB / (2 * Real.Gamma pB) *
    ∫ gamma in Ioi (0 : ℝ), gamma ^ (pB - 1) * Real.exp (-qB * gamma) * F gamma

theorem berIntegral_def :
    berIntegral = fun (F : ℝ → ℝ) (pB qB : ℝ) ↦
      qB ^ pB / (2 * Real.Gamma pB) *
        ∫ gamma in Ioi (0 : ℝ), gamma ^ (pB - 1) * Real.exp (-qB * gamma) * F gamma := by
  rfl

@[simp]
theorem berIntegral_apply (F : ℝ → ℝ) (pB qB : ℝ) :
    berIntegral F pB qB =
      qB ^ pB / (2 * Real.Gamma pB) *
        ∫ gamma in Ioi (0 : ℝ), gamma ^ (pB - 1) * Real.exp (-qB * gamma) * F gamma := by
  rfl

/-- **Tonelli bridge for the generalized BER integral**: for any probability measure `μ` supported
on `(0, ∞)` (i.e. `μ (Iic 0) = 0`) and parameters `0 < pB`, `0 < qB`,
`berIntegral (cdf μ) pB qB = (1 / 2) * ∫ x, Real.regularizedUpperGamma pB (qB * x) ∂μ`. -/
theorem berIntegral_cdf_eq_half_expectation_regularizedUpperGamma
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : μ (Iic 0) = 0)
    {pB qB : ℝ} (hpB : 0 < pB) (hqB : 0 < qB) :
    berIntegral (cdf μ) pB qB =
      (1 / 2) * ∫ x, Real.regularizedUpperGamma pB (qB * x) ∂μ := by
  let w : ℝ → ℝ := fun γ ↦ γ ^ (pB - 1) * Real.exp (-(qB * γ))
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}
  let K : ℝ × ℝ → ℝ := fun p ↦ w p.1 * (if 0 < p.2 ∧ p.2 ≤ p.1 then (1 : ℝ) else 0)
  have hw_cont : ContinuousOn w (Ioi 0) := fun γ (hγ : 0 < γ) ↦
    ((continuousAt_rpow_const γ (pB - 1) (Or.inl hγ.ne')).mul
      (continuous_exp.comp
        (continuous_const.mul continuous_id).neg).continuousAt).continuousWithinAt
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Ioi 0)) :=
    hw_cont.aestronglyMeasurable measurableSet_Ioi
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hK_meas : AEStronglyMeasurable K ((volume.restrict (Ioi 0)).prod μ) :=
    hw_meas.comp_fst.mul
      (Measurable.ite hS_meas measurable_const measurable_const).aestronglyMeasurable
  have hw_int : IntegrableOn w (Ioi 0) :=
    Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hpB hqB le_rfl
  have hK_prod : Integrable K ((volume.restrict (Ioi 0)).prod μ) := by
    rw [integrable_prod_iff hK_meas]
    constructor
    · refine Filter.Eventually.of_forall fun γ ↦ ?_
      have hSx_meas : MeasurableSet {x : ℝ | 0 < x ∧ x ≤ γ} :=
        (measurableSet_lt measurable_const measurable_id).inter
          (measurableSet_le measurable_id measurable_const)
      have hx_meas : AEStronglyMeasurable (fun x : ℝ ↦ K (γ, x)) μ :=
        ((Measurable.ite hSx_meas measurable_const measurable_const).const_mul
          (w γ)).aestronglyMeasurable
      refine (integrable_const |w γ|).mono' hx_meas (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [K]
      rw [norm_mul, Real.norm_eq_abs]
      split_ifs
      · simp
      · simp [abs_nonneg]
    · refine hw_int.mono' hK_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
      have hw_nonneg : 0 ≤ w γ := mul_nonneg (Real.rpow_nonneg hγ.le _) (Real.exp_nonneg _)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hle : ∫ x, ‖K (γ, x)‖ ∂μ ≤ ∫ _ : ℝ, w γ ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only [K]
        rw [norm_mul, Real.norm_of_nonneg hw_nonneg]
        split_ifs
        · simp
        · simpa using hw_nonneg
      simpa using hle
  have hcdf_zero : cdf μ 0 = 0 := by
    rw [ProbabilityTheory.cdf_eq_real μ 0, Measure.real_def, hsupp, ENNReal.toReal_zero]
  have hlhs : (∫ γ in Ioi (0 : ℝ), w γ * cdf μ γ) =
      ∫ γ in Ioi (0 : ℝ), ∫ x, K (γ, x) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
    have hind : (fun x : ℝ ↦ if 0 < x ∧ x ≤ γ then (1 : ℝ) else 0) =
        (Ioc 0 γ).indicator 1 := by
      ext x
      simp [Set.indicator_apply]
    have hK_eq : (∫ x, K (γ, x) ∂μ) = w γ * ∫ x, (Ioc 0 γ).indicator 1 x ∂μ := by
      dsimp only [K]
      simp_rw [← hind]
      exact integral_const_mul (w γ) _
    rw [hK_eq, integral_indicator_one measurableSet_Ioc,
      Measure.measureReal_Ioc_eq_cdf_sub μ hγ.le, hcdf_zero, sub_zero]
  have hrhs : (∫ x, (∫ γ in Ioi (0 : ℝ), K (γ, x)) ∂μ) =
      (qB ^ (-pB) * Real.Gamma pB) * ∫ x, Real.regularizedUpperGamma pB (qB * x) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hae_pos : ∀ᵐ x ∂μ, (0 : ℝ) < x := by
      rw [ae_iff, show {a : ℝ | ¬ 0 < a} = Iic 0 by ext a; simp]
      exact hsupp
    filter_upwards [hae_pos] with x (hx : 0 < x)
    have hK_ind : EqOn (fun γ ↦ K (γ, x)) ((Ici x).indicator w) (Ioi 0) := by
      intro γ (hγ : 0 < γ)
      dsimp only [K]
      by_cases hxγ : x ≤ γ
      · simp [hx, hxγ]
      · simp [hxγ]
    rw [setIntegral_congr_fun measurableSet_Ioi hK_ind,
      setIntegral_indicator measurableSet_Ici,
      Set.inter_eq_right.2 (Ici_subset_Ioi.2 hx),
      ← setIntegral_congr_set Ioi_ae_eq_Ici,
      Real.integral_Ioi_rpow_mul_exp_neg_mul pB hqB hx.le,
      Real.regularizedUpperGamma_of_pos_left hpB,
      mul_assoc, mul_div_cancel₀ _ (Real.Gamma_pos_of_pos hpB).ne']
  have hber_eq : (∫ γ in Ioi (0 : ℝ), γ ^ (pB - 1) * Real.exp (-qB * γ) * cdf μ γ) =
      ∫ γ in Ioi (0 : ℝ), w γ * cdf μ γ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
    dsimp only [w]
    rw [neg_mul]
  rw [berIntegral_apply, hber_eq, hlhs, integral_integral_swap hK_prod, hrhs, ← mul_assoc]
  congr 1
  have hG_ne : Real.Gamma pB ≠ 0 := (Real.Gamma_pos_of_pos hpB).ne'
  rw [div_mul_eq_mul_div, mul_left_comm (qB ^ pB), ← mul_assoc, ← Real.rpow_add hqB,
    neg_add_cancel, Real.rpow_zero, one_mul]
  field_simp [hG_ne]

/-- Specialization of `Real.regularizedUpperGamma (1 / 2) y` to `TauCeti.Real.erfc (√y)` for
`0 ≤ y`. -/
theorem regularizedUpperGamma_half_eq_erfc {y : ℝ} (hy : 0 ≤ y) :
    Real.regularizedUpperGamma (1 / 2) y = TauCeti.Real.erfc (Real.sqrt y) := by
  rw [Real.regularizedUpperGamma_eq_one_sub (by norm_num : (0 : ℝ) < 1 / 2),
    TauCeti.Real.erfc_def, TauCeti.Real.erf_eq_regularizedGamma_half_sq (Real.sqrt_nonneg y),
    Real.sq_sqrt hy]

/-- Specialization of `berIntegral_cdf_eq_half_expectation_regularizedUpperGamma` at `pB = 1 / 2`
for coherent M-PSK, M-QAM, and OOK modulation schemes. -/
theorem berIntegral_cdf_half_eq_half_expectation_erfc
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : μ (Iic 0) = 0)
    {qB : ℝ} (hqB : 0 < qB) :
    berIntegral (cdf μ) (1 / 2) qB =
      (1 / 2) * ∫ x, TauCeti.Real.erfc (Real.sqrt (qB * x)) ∂μ := by
  rw [berIntegral_cdf_eq_half_expectation_regularizedUpperGamma hsupp
    (by norm_num : (0 : ℝ) < 1 / 2) hqB]
  congr 1
  refine integral_congr_ae ?_
  have hae_pos : ∀ᵐ x ∂μ, (0 : ℝ) < x := by
    rw [ae_iff, show {a : ℝ | ¬ 0 < a} = Iic 0 by ext a; simp]
    exact hsupp
  filter_upwards [hae_pos] with x (hx : 0 < x)
  exact regularizedUpperGamma_half_eq_erfc (mul_nonneg hqB.le hx.le)

/-- Probabilistic `HasLaw` form of `berIntegral_cdf_half_eq_half_expectation_erfc`: if `X` has law
`μ` under `P` and `μ (Iic 0) = 0`, then
`berIntegral (cdf μ) (1 / 2) qB = (1 / 2) * ∫ ω, TauCeti.Real.erfc (√(qB * X ω)) ∂P`. -/
theorem berIntegral_cdf_half_hasLaw_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hX : HasLaw X μ P)
    (hsupp : μ (Iic 0) = 0) {qB : ℝ} (hqB : 0 < qB) :
    berIntegral (cdf μ) (1 / 2) qB =
      (1 / 2) * ∫ ω, TauCeti.Real.erfc (Real.sqrt (qB * X ω)) ∂P := by
  rw [berIntegral_cdf_half_eq_half_expectation_erfc hsupp hqB]
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ TauCeti.Real.erfc (Real.sqrt (qB * x))) μ :=
    (TauCeti.Real.continuous_erfc.comp
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  rw [← hX.integral_comp hmeas, Function.comp_def]

end GeneralizedBERIntegral

/-! ### 2. Table III Modulation Schemes and Average BER (`avgBER`, Eq. (25)) -/

section TableIIIModulation

/-- Unified average BER formula `\overline{P_e} = \delta_B * \sum_{k=1}^{N_B} I(p_B, q_{B,k})`. -/
def avgBER (deltaB : ℝ) (NB : ℕ) (pB : ℝ) (qB : ℕ → ℝ) (F : ℝ → ℝ) : ℝ :=
  deltaB * ∑ k ∈ Finset.Icc 1 NB, berIntegral F pB (qB k)

theorem avgBER_def :
    avgBER = fun (deltaB : ℝ) (NB : ℕ) (pB : ℝ) (qB : ℕ → ℝ) (F : ℝ → ℝ) ↦
      deltaB * ∑ k ∈ Finset.Icc 1 NB, berIntegral F pB (qB k) := by
  rfl

@[simp]
theorem avgBER_apply (deltaB : ℝ) (NB : ℕ) (pB : ℝ) (qB : ℕ → ℝ) (F : ℝ → ℝ) :
    avgBER deltaB NB pB qB F =
      deltaB * ∑ k ∈ Finset.Icc 1 NB, berIntegral F pB (qB k) := by
  rfl

/-- M-PSK prefactor `\delta_B = 2 / max(\log_2 M, 2)`. -/
def mpskDelta (M : ℕ) : ℝ := 2 / max (Real.logb 2 M) 2

theorem mpskDelta_def : mpskDelta = fun M : ℕ ↦ 2 / max (Real.logb 2 M) 2 := by rfl

@[simp]
theorem mpskDelta_apply (M : ℕ) : mpskDelta M = 2 / max (Real.logb 2 M) 2 := by rfl

theorem mpskDelta_pos (M : ℕ) : 0 < mpskDelta M := by
  rw [mpskDelta_apply]
  exact div_pos two_pos (lt_of_lt_of_le two_pos (le_max_right _ _))

/-- M-PSK summation bound `N_B = max(M / 4, 1)`. -/
def mpskNumTerms (M : ℕ) : ℕ := max (M / 4) 1

theorem mpskNumTerms_def : mpskNumTerms = fun M : ℕ ↦ max (M / 4) 1 := by rfl

@[simp]
theorem mpskNumTerms_apply (M : ℕ) : mpskNumTerms M = max (M / 4) 1 := by rfl

/-- M-PSK rate parameter `q_{B,k} = \sin^2((2k - 1)\pi / M) \log_2 M`. -/
def mpskQ (M k : ℕ) : ℝ :=
  (Real.sin (((2 * (k : ℝ) - 1) * Real.pi) / M)) ^ 2 * Real.logb 2 M

theorem mpskQ_def :
    mpskQ = fun M k : ℕ ↦
      (Real.sin (((2 * (k : ℝ) - 1) * Real.pi) / M)) ^ 2 * Real.logb 2 M := by
  rfl

@[simp]
theorem mpskQ_apply (M k : ℕ) :
    mpskQ M k = (Real.sin (((2 * (k : ℝ) - 1) * Real.pi) / M)) ^ 2 * Real.logb 2 M := by
  rfl

theorem mpskQ_pos {M k : ℕ} (hM : 2 ≤ M) (hk1 : 1 ≤ k) (hk2 : k ≤ mpskNumTerms M) :
    0 < mpskQ M k := by
  rw [mpskQ_apply]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (by omega)
  have hM_gt_one : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have h2k_le_M : 2 * k ≤ M := by
    rw [mpskNumTerms_apply] at hk2
    omega
  have hnum_pos : 0 < 2 * (k : ℝ) - 1 := by
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  have hnum_lt : 2 * (k : ℝ) - 1 < (M : ℝ) := by
    have h2k_real : 2 * (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2k_le_M
    linarith
  have harg_pos : 0 < ((2 * (k : ℝ) - 1) * Real.pi) / M :=
    div_pos (mul_pos hnum_pos Real.pi_pos) hM_pos
  have harg_lt : ((2 * (k : ℝ) - 1) * Real.pi) / M < Real.pi := by
    rw [div_lt_iff₀ hM_pos, mul_comm Real.pi (M : ℝ)]
    exact mul_lt_mul_of_pos_right hnum_lt Real.pi_pos
  have hsin_pos : 0 < Real.sin (((2 * (k : ℝ) - 1) * Real.pi) / M) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  have hlog_pos : 0 < Real.logb 2 M := Real.logb_pos (by norm_num) hM_gt_one
  exact mul_pos (sq_pos_of_pos hsin_pos) hlog_pos

/-- Average BER for M-PSK modulation. -/
def mpskBER (M : ℕ) (F : ℝ → ℝ) : ℝ :=
  avgBER (mpskDelta M) (mpskNumTerms M) (1 / 2) (mpskQ M) F

theorem mpskBER_def :
    mpskBER = fun (M : ℕ) (F : ℝ → ℝ) ↦
      avgBER (mpskDelta M) (mpskNumTerms M) (1 / 2) (mpskQ M) F := by
  rfl

@[simp]
theorem mpskBER_apply (M : ℕ) (F : ℝ → ℝ) :
    mpskBER M F = avgBER (mpskDelta M) (mpskNumTerms M) (1 / 2) (mpskQ M) F := by
  rfl

/-- M-QAM prefactor `\delta_B = (4 / \log_2 M)(1 - 1 / \sqrt{M})`. -/
def mqamDelta (M : ℕ) : ℝ := 4 / Real.logb 2 M * (1 - 1 / Real.sqrt M)

theorem mqamDelta_def :
    mqamDelta = fun M : ℕ ↦ 4 / Real.logb 2 M * (1 - 1 / Real.sqrt M) := by
  rfl

@[simp]
theorem mqamDelta_apply (M : ℕ) :
    mqamDelta M = 4 / Real.logb 2 M * (1 - 1 / Real.sqrt M) := by
  rfl

theorem mqamDelta_pos {M : ℕ} (hM : 2 ≤ M) : 0 < mqamDelta M := by
  rw [mqamDelta_apply]
  have hM_gt_one : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hlog_pos : 0 < Real.logb 2 M := Real.logb_pos (by norm_num) hM_gt_one
  have hsqrt_gt_one : 1 < Real.sqrt M := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hM_gt_one
  have hfac_pos : 0 < 1 - 1 / Real.sqrt M :=
    sub_pos.2 ((div_lt_one (zero_lt_one.trans hsqrt_gt_one)).2 hsqrt_gt_one)
  exact mul_pos (div_pos (by norm_num) hlog_pos) hfac_pos

/-- M-QAM summation bound `N_B = \lfloor \sqrt{M} / 2 \rfloor`. -/
def mqamNumTerms (M : ℕ) : ℕ := Nat.sqrt M / 2

theorem mqamNumTerms_def : mqamNumTerms = fun M : ℕ ↦ Nat.sqrt M / 2 := by rfl

@[simp]
theorem mqamNumTerms_apply (M : ℕ) : mqamNumTerms M = Nat.sqrt M / 2 := by rfl

/-- M-QAM rate parameter `q_{B,k} = 3 (2k - 1)^2 / (2(M - 1)) \log_2 M`. -/
def mqamQ (M k : ℕ) : ℝ :=
  3 * (2 * (k : ℝ) - 1) ^ 2 / (2 * ((M : ℝ) - 1)) * Real.logb 2 M

theorem mqamQ_def :
    mqamQ = fun M k : ℕ ↦
      3 * (2 * (k : ℝ) - 1) ^ 2 / (2 * ((M : ℝ) - 1)) * Real.logb 2 M := by
  rfl

@[simp]
theorem mqamQ_apply (M k : ℕ) :
    mqamQ M k = 3 * (2 * (k : ℝ) - 1) ^ 2 / (2 * ((M : ℝ) - 1)) * Real.logb 2 M := by
  rfl

theorem mqamQ_pos {M k : ℕ} (hM : 2 ≤ M) (hk : 1 ≤ k) : 0 < mqamQ M k := by
  rw [mqamQ_apply]
  have hM_gt_one : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnum_pos : 0 < 3 * (2 * (k : ℝ) - 1) ^ 2 := by
    have : 0 < 2 * (k : ℝ) - 1 := by linarith
    positivity
  have hden_pos : 0 < 2 * ((M : ℝ) - 1) := by linarith
  have hlog_pos : 0 < Real.logb 2 M := Real.logb_pos (by norm_num) hM_gt_one
  exact mul_pos (div_pos hnum_pos hden_pos) hlog_pos

/-- Average BER for M-QAM modulation. -/
def mqamBER (M : ℕ) (F : ℝ → ℝ) : ℝ :=
  avgBER (mqamDelta M) (mqamNumTerms M) (1 / 2) (mqamQ M) F

theorem mqamBER_def :
    mqamBER = fun (M : ℕ) (F : ℝ → ℝ) ↦
      avgBER (mqamDelta M) (mqamNumTerms M) (1 / 2) (mqamQ M) F := by
  rfl

@[simp]
theorem mqamBER_apply (M : ℕ) (F : ℝ → ℝ) :
    mqamBER M F = avgBER (mqamDelta M) (mqamNumTerms M) (1 / 2) (mqamQ M) F := by
  rfl

/-- Average BER for OOK modulation (`\delta_B = 1`, `N_B = 1`, `p_B = 1 / 2`, `q_B = 1 / 2`). -/
def ookBER (F : ℝ → ℝ) : ℝ := avgBER 1 1 (1 / 2) (fun _ ↦ 1 / 2) F

theorem ookBER_def : ookBER = fun F : ℝ → ℝ ↦ avgBER 1 1 (1 / 2) (fun _ ↦ 1 / 2) F := by rfl

@[simp]
theorem ookBER_apply (F : ℝ → ℝ) :
    ookBER F = avgBER 1 1 (1 / 2) (fun _ ↦ 1 / 2) F := by
  rfl

/-- Simplification of OOK average BER to the single generalized BER integral `I(1/2, 1/2)`. -/
theorem ookBER_eq (F : ℝ → ℝ) : ookBER F = berIntegral F (1 / 2) (1 / 2) := by
  rw [ookBER_apply, avgBER_apply, Finset.Icc_self, Finset.sum_singleton, one_mul]

/-- Conditional `erfc` expectation sum for `avgBER` at `pB = 1 / 2` on a probability measure `μ`
supported on `(0, ∞)`. -/
theorem avgBER_cdf_half_eq_sum_erfc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Iic 0) = 0) (deltaB : ℝ) (NB : ℕ) {qB : ℕ → ℝ}
    (hqB : ∀ k ∈ Finset.Icc 1 NB, 0 < qB k) :
    avgBER deltaB NB (1 / 2) qB (cdf μ) =
      (deltaB / 2) * ∑ k ∈ Finset.Icc 1 NB,
        ∫ x, TauCeti.Real.erfc (Real.sqrt (qB k * x)) ∂μ := by
  rw [avgBER_apply]
  have hsum : (∑ k ∈ Finset.Icc 1 NB, berIntegral (cdf μ) (1 / 2) (qB k)) =
      ∑ k ∈ Finset.Icc 1 NB, (1 / 2) * ∫ x, TauCeti.Real.erfc (Real.sqrt (qB k * x)) ∂μ :=
    Finset.sum_congr rfl fun k hk ↦ berIntegral_cdf_half_eq_half_expectation_erfc hsupp (hqB k hk)
  rw [hsum, ← Finset.mul_sum, ← mul_assoc, mul_one_div]

/-- `HasLaw` form of `avgBER_cdf_half_eq_sum_erfc`. -/
theorem avgBER_cdf_half_hasLaw_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hX : HasLaw X μ P)
    (hsupp : μ (Iic 0) = 0) (deltaB : ℝ) (NB : ℕ) {qB : ℕ → ℝ}
    (hqB : ∀ k ∈ Finset.Icc 1 NB, 0 < qB k) :
    avgBER deltaB NB (1 / 2) qB (cdf μ) =
      (deltaB / 2) * ∑ k ∈ Finset.Icc 1 NB,
        ∫ ω, TauCeti.Real.erfc (Real.sqrt (qB k * X ω)) ∂P := by
  rw [avgBER_apply]
  have hsum : (∑ k ∈ Finset.Icc 1 NB, berIntegral (cdf μ) (1 / 2) (qB k)) =
      ∑ k ∈ Finset.Icc 1 NB,
        (1 / 2) * ∫ ω, TauCeti.Real.erfc (Real.sqrt (qB k * X ω)) ∂P :=
    Finset.sum_congr rfl fun k hk ↦ berIntegral_cdf_half_hasLaw_eq hX hsupp (hqB k hk)
  rw [hsum, ← Finset.mul_sum, ← mul_assoc, mul_one_div]

/-- Conditional `erfc` expectation sum for M-PSK (`2 ≤ M`). -/
theorem mpskBER_cdf_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : μ (Iic 0) = 0)
    {M : ℕ} (hM : 2 ≤ M) :
    mpskBER M (cdf μ) =
      (mpskDelta M / 2) * ∑ k ∈ Finset.Icc 1 (mpskNumTerms M),
        ∫ x, TauCeti.Real.erfc (Real.sqrt (mpskQ M k * x)) ∂μ :=
  avgBER_cdf_half_eq_sum_erfc hsupp (mpskDelta M) (mpskNumTerms M) fun _ hk ↦
    mpskQ_pos hM (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2

/-- `HasLaw` conditional `erfc` expectation sum for M-PSK (`2 ≤ M`). -/
theorem mpskBER_cdf_hasLaw_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hX : HasLaw X μ P) (hsupp : μ (Iic 0) = 0)
    {M : ℕ} (hM : 2 ≤ M) :
    mpskBER M (cdf μ) =
      (mpskDelta M / 2) * ∑ k ∈ Finset.Icc 1 (mpskNumTerms M),
        ∫ ω, TauCeti.Real.erfc (Real.sqrt (mpskQ M k * X ω)) ∂P :=
  avgBER_cdf_half_hasLaw_eq hX hsupp (mpskDelta M) (mpskNumTerms M) fun _ hk ↦
    mpskQ_pos hM (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2

/-- Conditional `erfc` expectation sum for M-QAM (`2 ≤ M`). -/
theorem mqamBER_cdf_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : μ (Iic 0) = 0)
    {M : ℕ} (hM : 2 ≤ M) :
    mqamBER M (cdf μ) =
      (mqamDelta M / 2) * ∑ k ∈ Finset.Icc 1 (mqamNumTerms M),
        ∫ x, TauCeti.Real.erfc (Real.sqrt (mqamQ M k * x)) ∂μ :=
  avgBER_cdf_half_eq_sum_erfc hsupp (mqamDelta M) (mqamNumTerms M) fun _ hk ↦
    mqamQ_pos hM (Finset.mem_Icc.1 hk).1

/-- `HasLaw` conditional `erfc` expectation sum for M-QAM (`2 ≤ M`). -/
theorem mqamBER_cdf_hasLaw_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hX : HasLaw X μ P) (hsupp : μ (Iic 0) = 0)
    {M : ℕ} (hM : 2 ≤ M) :
    mqamBER M (cdf μ) =
      (mqamDelta M / 2) * ∑ k ∈ Finset.Icc 1 (mqamNumTerms M),
        ∫ ω, TauCeti.Real.erfc (Real.sqrt (mqamQ M k * X ω)) ∂P :=
  avgBER_cdf_half_hasLaw_eq hX hsupp (mqamDelta M) (mqamNumTerms M) fun _ hk ↦
    mqamQ_pos hM (Finset.mem_Icc.1 hk).1

/-- Conditional `erfc` expectation formula for OOK. -/
theorem ookBER_cdf_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : μ (Iic 0) = 0) :
    ookBER (cdf μ) = (1 / 2) * ∫ x, TauCeti.Real.erfc (Real.sqrt ((1 / 2) * x)) ∂μ := by
  rw [ookBER_eq,
    berIntegral_cdf_half_eq_half_expectation_erfc hsupp (by norm_num : (0 : ℝ) < 1 / 2)]

/-- `HasLaw` conditional `erfc` expectation formula for OOK. -/
theorem ookBER_cdf_hasLaw_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hX : HasLaw X μ P) (hsupp : μ (Iic 0) = 0) :
    ookBER (cdf μ) = (1 / 2) * ∫ ω, TauCeti.Real.erfc (Real.sqrt ((1 / 2) * X ω)) ∂P := by
  rw [ookBER_eq, berIntegral_cdf_half_hasLaw_eq hX hsupp (by norm_num : (0 : ℝ) < 1 / 2)]

end TableIIIModulation

/-! ### 3. Laplace--Fox-$H$ Bridge Lemma for Corollary 3.2 -/

section LaplaceFoxHBridge

/-- **Laplace--Fox-$H$ BER term lemma**: for real-parameter `Complex.foxH` along a valid contour
`IsComplexFoxHStrip p q m n a b κ`, applying `berIntegral · pB qB` to
`γ ↦ (Complex.foxH p q m n a b κ (alpha * γ ^ sigma)).re` produces the augmented `(p + 1, q)`
Fox-$H$ function of order `(m, n + 1)` scaled by `(2 * Real.Gamma pB)⁻¹`. -/
theorem berIntegral_foxH_term {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ}
    (ha : ∀ i, (a i).1.im = 0) (hb : ∀ j, (b j).1.im = 0)
    {κ alpha sigma pB qB : ℝ}
    (hstrip : IsComplexFoxHStrip p q m n a b κ)
    (hα : 0 < alpha) (hσ : 0 < sigma) (hpB : 0 < pB) (hqB : 0 < qB)
    (hw : 0 < pB + sigma * κ) :
    berIntegral (fun γ ↦ (Complex.foxH p q m n a b κ ((alpha * γ ^ sigma : ℝ) : ℂ)).re)
        pB qB =
      (2 * Real.Gamma pB)⁻¹ *
        (Complex.foxH (p + 1) q m (n + 1) (Fin.cons (1 - (pB : ℂ), sigma) a) b κ
          ((alpha * qB ^ (-sigma) : ℝ) : ℂ)).re := by
  have hL := integral_Ioi_exp_neg_mul_complexFoxH (w := (pB : ℂ)) hstrip hqB hα hσ
    (by simpa using hw)
  have hcongr : EqOn
      (fun γ : ℝ ↦ (γ : ℂ) ^ ((pB : ℂ) - 1) * Complex.exp (-(qB : ℂ) * (γ : ℂ)) *
        Complex.foxH p q m n a b κ ((alpha * γ ^ sigma : ℝ) : ℂ))
      (fun γ : ℝ ↦ ((γ ^ (pB - 1) * Real.exp (-qB * γ) *
        (Complex.foxH p q m n a b κ ((alpha * γ ^ sigma : ℝ) : ℂ)).re : ℝ) : ℂ))
      (Ioi 0) := by
    intro γ (hγ : 0 < γ)
    dsimp only
    rw [show (pB : ℂ) - 1 = ((pB - 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hγ.le,
      show -(qB : ℂ) * (γ : ℂ) = ((-qB * γ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    nth_rw 1 [← complexFoxH_re_ofReal ha hb κ (mul_pos hα (Real.rpow_pos_of_pos hγ sigma))]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, Complex.integral_ofReal_set] at hL
  have hL_re := congrArg Complex.re hL
  rw [Complex.ofReal_re] at hL_re
  have hpow_qB : ((qB : ℂ) ^ (-(pB : ℂ))) = ((qB ^ (-pB) : ℝ) : ℂ) := by
    rw [show -(pB : ℂ) = ((-pB : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hqB.le]
  rw [hpow_qB, Complex.re_ofReal_mul] at hL_re
  have hG_ne : Real.Gamma pB ≠ 0 := (Real.Gamma_pos_of_pos hpB).ne'
  have hq_pow : qB ^ pB * qB ^ (-pB) = 1 := by
    rw [← Real.rpow_add hqB, add_neg_cancel, Real.rpow_zero]
  rw [berIntegral_apply, hL_re]
  calc qB ^ pB / (2 * Real.Gamma pB) *
        (qB ^ (-pB) *
          (Complex.foxH (p + 1) q m (n + 1) (Fin.cons (1 - (pB : ℂ), sigma) a) b κ
            ((alpha * qB ^ (-sigma) : ℝ) : ℂ)).re)
      = (qB ^ pB * qB ^ (-pB)) * (2 * Real.Gamma pB)⁻¹ *
          (Complex.foxH (p + 1) q m (n + 1) (Fin.cons (1 - (pB : ℂ), sigma) a) b κ
            ((alpha * qB ^ (-sigma) : ℝ) : ℂ)).re := by
          field_simp [hG_ne]
    _ = (2 * Real.Gamma pB)⁻¹ *
          (Complex.foxH (p + 1) q m (n + 1) (Fin.cons (1 - (pB : ℂ), sigma) a) b κ
            ((alpha * qB ^ (-sigma) : ℝ) : ℂ)).re := by
          rw [hq_pow, one_mul]

private lemma fin_cons_pair_one {p : ℕ} (u : ℂ) (a₀ : Fin p → ℂ) :
    (Fin.cons (u, (1 : ℝ)) (fun i ↦ (a₀ i, (1 : ℝ))) : Fin (p + 1) → ℂ × ℝ) =
      fun i ↦ ((Fin.cons u a₀ : Fin (p + 1) → ℂ) i, (1 : ℝ)) := by
  ext i
  · induction i using Fin.cases <;> rfl
  · induction i using Fin.cases <;> rfl

/-- **Unit-weight Meijer-$G$ BER term specialization**: when `a = fun i ↦ (a₀ i, 1)`,
`b = fun j ↦ (b₀ j, 1)`, and `sigma = 1`, `berIntegral_foxH_term` yields the augmented
`Complex.meijerG (p + 1) q m (n + 1)` evaluated at `alpha / qB`. -/
theorem berIntegral_meijerG_unit_term {p q m n : ℕ}
    {a₀ : Fin p → ℂ} {b₀ : Fin q → ℂ}
    (ha : ∀ i, (a₀ i).im = 0) (hb : ∀ j, (b₀ j).im = 0)
    {κ alpha pB qB : ℝ}
    (hstrip : IsComplexFoxHStrip p q m n (fun i ↦ (a₀ i, 1)) (fun j ↦ (b₀ j, 1)) κ)
    (hα : 0 < alpha) (hpB : 0 < pB) (hqB : 0 < qB) (hw : 0 < pB + κ) :
    berIntegral (fun γ ↦ (Complex.meijerG p q m n a₀ b₀ κ ((alpha * γ : ℝ) : ℂ)).re)
        pB qB =
      (2 * Real.Gamma pB)⁻¹ *
        (Complex.meijerG (p + 1) q m (n + 1) (Fin.cons (1 - (pB : ℂ)) a₀) b₀ κ
          ((alpha / qB : ℝ) : ℂ)).re := by
  have hF := berIntegral_foxH_term
    (a := fun i ↦ (a₀ i, (1 : ℝ))) (b := fun j ↦ (b₀ j, (1 : ℝ)))
    ha hb hstrip hα one_pos hpB hqB (by simpa using hw)
  have harg_lhs : (fun γ : ℝ ↦ (Complex.meijerG p q m n a₀ b₀ κ ((alpha * γ : ℝ) : ℂ)).re) =
      fun γ : ℝ ↦ (Complex.foxH p q m n (fun i ↦ (a₀ i, (1 : ℝ)))
        (fun j ↦ (b₀ j, (1 : ℝ))) κ ((alpha * γ ^ (1 : ℝ) : ℝ) : ℂ)).re := by
    ext γ
    rw [Complex.meijerG_def, Real.rpow_one]
  have harg_rhs : alpha * qB ^ (-(1 : ℝ)) = alpha / qB := by
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  rw [harg_lhs, hF, harg_rhs, Complex.meijerG_def, fin_cons_pair_one]

end LaplaceFoxHBridge

end Papers.arxiv_2511_09680

end
