module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2507_17697.GeneralVariationalLaplaceCounterexampleBounds

import PaperLib.Statistics.Asymptotic.UniformSLLN
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Papers.arxiv_2507_17697.GeneralVariationalLaplace
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Counterexample to Asymptotic Efficiency in General Variational Laplace

This module builds on `GeneralVariationalLaplaceCounterexampleModel`,
`GeneralVariationalLaplaceCounterexampleDerivs`, and
`GeneralVariationalLaplaceCounterexampleBounds` to establish Conditions 3, 4, and 5 of Theorem
`varlaptheorem` and the small-`θ` square-root drift lower bound on `cePsi` for the explicit `C^3`
shrinking-scale counterexample density family `pJoint` (Janis Keck, *Frequentist Asymptotics of
Variational Laplace*, `arXiv:2507.17697`, Section `sec:resultsgeneral`, L1015–1033 and Appendix
A.3.2, L1910–1999).

## Main declarations

* `Papers.arxiv_2507_17697.cePsi`, `Papers.arxiv_2507_17697.hasDerivAt_cePsi_of_ne_zero`,
  `Papers.arxiv_2507_17697.continuous_cePsi`: limiting score expectation `cePsi` under
  `P0_single`, with `cePsi 0 = 0`, odd symmetry `cePsi (-θ) = -cePsi θ`, differentiability away
  from `0`, and global continuity.
* `Papers.arxiv_2507_17697.integral_ceG_le_of_pos_le`,
  `Papers.arxiv_2507_17697.le_integral_ceG_of_neg_ge`,
  `Papers.arxiv_2507_17697.cePsi_le_neg_sqrt_of_pos_le`,
  `Papers.arxiv_2507_17697.sqrt_le_cePsi_of_neg_ge`: small-`θ` square-root drift bounds
  driving super-efficiency and global separation.
* `Papers.arxiv_2507_17697.abs_cePsi_ge_quarter`,
  `Papers.arxiv_2507_17697.wellSeparated_neg_gradient_klDiv_ceModel_vec`: global separation
  `|cePsi θ| ≥ 1 / 4 * |θ|` (Condition 4).
* `Papers.arxiv_2507_17697.integrable_log_pJoint_P0_single`,
  `Papers.arxiv_2507_17697.toReal_klDiv_ceModel_eq`,
  `Papers.arxiv_2507_17697.hasDerivAt_toReal_klDiv_ceModel`,
  `Papers.arxiv_2507_17697.hasGradientAt_toReal_klDiv_ceModel_vec`,
  `Papers.arxiv_2507_17697.neg_gradient_klDiv_ceModel_vec`: exact KL-gradient / score
  expectation identity `-∇ D_KL = ![cePsi]` (Condition 5).
* `Papers.arxiv_2507_17697.iid_proj_P0_inf`,
  `Papers.arxiv_2507_17697.tendsto_uniform_ceScore_sub_cePsi`,
  `Papers.arxiv_2507_17697.tendsto_uniform_ceScore_sub_klDiv_vec`: global uniform convergence of
  the empirical score on `Set.univ` (Condition 3).

The companion module `Papers.arxiv_2507_17697.GeneralVariationalLaplaceCounterexampleDisproof`
constructs the measurable global VL/MAP maximizer `μ_ce` and proves the Note 3 disproof.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_17697

/-! ### 1. Limiting Score `cePsi`, Continuity, and Small-`θ` Square-Root Drift -/

/-- Limiting score function `cePsi θ = E_{P₀}[ceScore θ] = -θ + ∫ y, ceG θ y ∂N(0, 1)`. -/
noncomputable def cePsi (θ : ℝ) : ℝ := -θ + ∫ y : ℝ, ceG θ y ∂gaussianReal 0 1

/-- Unfolding lemma for `cePsi`. -/
theorem cePsi_def (θ : ℝ) : cePsi θ = -θ + ∫ y : ℝ, ceG θ y ∂gaussianReal 0 1 := by rfl

/-- At `θ = 0`, `cePsi 0 = 0`. -/
@[simp] theorem cePsi_zero : cePsi 0 = 0 := by simp [cePsi_def]

/-- Antisymmetry of `cePsi`: `cePsi (-θ) = -cePsi θ`. -/
theorem cePsi_neg (θ : ℝ) : cePsi (-θ) = -cePsi θ := by
  have h : (fun y : ℝ ↦ ceG (-θ) y) = fun y ↦ -ceG θ y := funext fun y ↦ ceG_neg θ y
  rw [cePsi_def, h, integral_neg, cePsi_def]
  ring

/-- Expectation of `ceScore θ` under `P0_single` equals `cePsi θ`. -/
theorem integral_ceScore_P0_single (θ : ℝ) : ∫ yz : ℝ × ℝ, ceScore θ yz ∂P0_single = cePsi θ := by
  have hid : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hz_int : Integrable (fun z : ℝ ↦ z - θ) (gaussianReal 0 1) := hid.sub (integrable_const θ)
  have h1 : Integrable (fun yz : ℝ × ℝ ↦ yz.2 - θ) P0_single := by
    rw [P0_single_def]; exact measurePreserving_snd.integrable_comp_of_integrable hz_int
  have h2 : Integrable (fun yz : ℝ × ℝ ↦ ceG θ yz.1) P0_single := by
    rw [P0_single_def]
    exact measurePreserving_fst.integrable_comp_of_integrable (integrable_ceG θ)
  simp_rw [ceScore_eq_add_ceG θ]
  rw [integral_add h1 h2, P0_single_def,
    integral_prod_symm (fun yz : ℝ × ℝ ↦ yz.2 - θ) (by rwa [← P0_single_def]),
    integral_prod (fun yz : ℝ × ℝ ↦ ceG θ yz.1) (by rwa [← P0_single_def])]
  simp only [integral_const, probReal_univ, one_smul]
  rw [integral_sub hid (integrable_const θ), integral_id_gaussianReal, integral_const,
    probReal_univ, one_smul, zero_sub, cePsi_def]

/-- Differentiability of `cePsi` away from `0` with `cePsi' θ = -1 + ∫ ceDG θ ∂N(0, 1)`. -/
theorem hasDerivAt_cePsi_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt cePsi (-1 + ∫ y : ℝ, ceDG θ y ∂gaussianReal 0 1) θ := by
  have hpos : 0 < |θ| / 2 := half_pos (abs_pos.mpr hθ)
  have hdom : ∀ y : ℝ, ∀ t ∈ Metric.ball θ (|θ| / 2), ‖ceDG t y‖ ≤ 480 / θ ^ 2 := by
    intro y t ht
    have hdist : |t - θ| < |θ| / 2 := by simpa [Real.dist_eq] using ht
    have h_abs_ge : |θ| / 2 ≤ |t| := by
      have htri := (abs_sub_abs_le_abs_sub θ t).trans_eq (abs_sub_comm θ t)
      linarith
    have ht_ne : t ≠ 0 := by
      intro ht0
      rw [ht0, abs_zero] at h_abs_ge
      linarith
    have hsq : θ ^ 2 / 4 ≤ t ^ 2 := by
      have hpow := pow_le_pow_left₀ hpos.le h_abs_ge 2
      rw [div_pow, sq_abs, sq_abs] at hpow
      linarith
    have hinv : (t ^ 2)⁻¹ ≤ 4 / θ ^ 2 := by
      have h1 : (t ^ 2)⁻¹ ≤ (θ ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) hsq
      have h2 : (θ ^ 2 / 4)⁻¹ = 4 / θ ^ 2 := by field_simp [hθ]
      linarith
    rw [Real.norm_eq_abs]
    calc |ceDG t y| ≤ 120 * (t ^ 2)⁻¹ := abs_ceDG_le_inv_sq ht_ne y
      _ ≤ 120 * (4 / θ ^ 2) := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 480 / θ ^ 2 := by ring
  have h_int : HasDerivAt (fun θ' ↦ ∫ y : ℝ, ceG θ' y ∂gaussianReal 0 1)
      (∫ y : ℝ, ceDG θ y ∂gaussianReal 0 1) θ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds θ hpos)
      (Eventually.of_forall fun t ↦ (measurable_ceG t).aestronglyMeasurable) (integrable_ceG θ)
      (measurable_ceDG θ).aestronglyMeasurable (Eventually.of_forall hdom)
      (integrable_const (480 / θ ^ 2)) (Eventually.of_forall fun y t _ ↦ hasDerivAt_ceG t y)).2
  rw [show cePsi = fun θ' ↦ -θ' + ∫ y : ℝ, ceG θ' y ∂gaussianReal 0 1 from funext cePsi_def]
  exact (hasDerivAt_id' θ).neg.add h_int

/-- `cePsi` is continuous everywhere on `ℝ`. -/
theorem continuous_cePsi : Continuous cePsi := by
  rw [continuous_iff_continuousAt]
  intro θ
  rcases eq_or_ne θ 0 with rfl | hθ
  · have h_int : Tendsto (fun t : ℝ ↦ ∫ y : ℝ, ceG t y ∂gaussianReal 0 1) (𝓝 (0 : ℝ))
        (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂gaussianReal 0 1)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ 4 * ceEnvY y)
        (Eventually.of_forall fun t ↦ (measurable_ceG t).aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]; exact abs_ceG_le_four_ceEnvY t y)
        (integrable_ceEnvY_gaussianReal.const_mul 4) (ae_of_all _ fun y ↦ ?_)
      have hev : (fun t : ℝ ↦ ceG t y) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(qY_eventuallyEq_near_zero y).deriv] with t ht
        rw [ceG_def, ht, deriv_const, zero_div]
      exact tendsto_const_nhds.congr' hev.symm
    rw [integral_zero] at h_int
    have hsum : Tendsto cePsi (𝓝 (0 : ℝ)) (𝓝 (-0 + 0)) := by
      rw [show cePsi = fun t ↦ -t + ∫ y : ℝ, ceG t y ∂gaussianReal 0 1 from funext cePsi_def]
      exact (continuous_neg.continuousAt.tendsto).add h_int
    rw [ContinuousAt, cePsi_zero]
    simpa using hsum
  · exact (hasDerivAt_cePsi_of_ne_zero hθ).continuousAt

private lemma one_third_le_gaussianPDFReal_zero : (1 / 3 : ℝ) ≤ gaussianPDFReal 0 1 0 := by
  rw [gaussianPDFReal_def]; dsimp only
  have hpi : 2 * Real.pi * (1 : ℝ≥0) ≤ 3 ^ 2 := by
    rw [NNReal.coe_one, mul_one]; linarith [Real.pi_lt_four]
  have hsqrt : √(2 * Real.pi * (1 : ℝ≥0)) ≤ 3 := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] using Real.sqrt_le_sqrt hpi
  have hsqrt_pos : 0 < √(2 * Real.pi * (1 : ℝ≥0)) := by positivity
  have hinv : (1 / 3 : ℝ) ≤ (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ := by
    rw [one_div]; exact inv_anti₀ hsqrt_pos hsqrt
  simpa using hinv

private lemma gaussianPDFReal_zero_le_half : gaussianPDFReal 0 1 0 ≤ 1 / 2 := by
  rw [gaussianPDFReal_def]; dsimp only
  have hpi : (2 : ℝ) ^ 2 ≤ 2 * Real.pi * (1 : ℝ≥0) := by
    rw [NNReal.coe_one, mul_one]; linarith [Real.two_le_pi]
  have hsqrt : 2 ≤ √(2 * Real.pi * (1 : ℝ≥0)) := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using Real.sqrt_le_sqrt hpi
  have hinv : (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsqrt
  simpa using hinv

private lemma quarter_le_phi0_add_ceEps_mul {t : ℝ} (ht : |t| ≤ 4) :
    1 / 4 ≤ gaussianPDFReal 0 1 0 + ceEps * t := by
  have h0 := one_third_le_gaussianPDFReal_zero
  have h1 : -4 ≤ t := (abs_le.mp ht).1
  rw [ceEps_def]; linarith

private lemma phi0_add_ceEps_mul_le_one {t : ℝ} (ht : |t| ≤ 4) :
    gaussianPDFReal 0 1 0 + ceEps * t ≤ 1 := by
  have h0 := gaussianPDFReal_zero_le_half
  have h1 : t ≤ 4 := (abs_le.mp ht).2
  rw [ceEps_def]; linarith

private noncomputable def H (b : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..b, t / (gaussianPDFReal 0 1 0 + ceEps * t)

private lemma continuousOn_H_integrand :
    ContinuousOn (fun t : ℝ ↦ t / (gaussianPDFReal 0 1 0 + ceEps * t)) (Set.Icc (-4) 4) := by
  refine continuousOn_id.div
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun t ht ↦ ?_
  have ht_abs : |t| ≤ 4 := abs_le.mpr ht
  linarith [quarter_le_phi0_add_ceEps_mul ht_abs]

private lemma intervalIntegrable_H_integrand {a b : ℝ} (ha : |a| ≤ 4) (hb : |b| ≤ 4) :
    IntervalIntegrable (fun t : ℝ ↦ t / (gaussianPDFReal 0 1 0 + ceEps * t)) volume a b := by
  refine (continuousOn_H_integrand.mono fun t ht ↦ ?_).intervalIntegrable
  rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact ⟨by linarith [(abs_le.mp ha).1, (abs_le.mp hb).1],
      by linarith [(abs_le.mp ha).2, (abs_le.mp hb).2]⟩

private lemma hasDerivAt_H {b : ℝ} (hb : |b| ≤ 3) :
    HasDerivAt H (b / (gaussianPDFReal 0 1 0 + ceEps * b)) b := by
  have hb4 : |b| ≤ 4 := by linarith
  have hb_in : b ∈ Set.Ioo (-4 : ℝ) 4 :=
    ⟨by linarith [(abs_le.mp hb).1], by linarith [(abs_le.mp hb).2]⟩
  refine intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_H_integrand (by norm_num) hb4) ?_ ?_
  · exact (measurable_id.div (measurable_const.add
      (measurable_const.mul measurable_id))).stronglyMeasurable.stronglyMeasurableAtFilter
  · exact continuousOn_H_integrand.continuousAt (Icc_mem_nhds hb_in.1 hb_in.2)

private lemma sq_div_two_le_H {b : ℝ} (hb : |b| ≤ 3) : b ^ 2 / 2 ≤ H b := by
  rcases le_or_gt 0 b with hb0 | hb0
  · have hid : ∫ t in (0 : ℝ)..b, t = b ^ 2 / 2 := by simp
    rw [← hid, H]
    refine intervalIntegral.integral_mono_on hb0 (continuous_id.intervalIntegrable 0 b)
      (intervalIntegrable_H_integrand (by norm_num) (by linarith)) fun t ht ↦ ?_
    have ht_abs : |t| ≤ 4 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2, (abs_le.mp hb).2]⟩
    have hden_pos : 0 < gaussianPDFReal 0 1 0 + ceEps * t := by
      linarith [quarter_le_phi0_add_ceEps_mul ht_abs]
    have hden_le := phi0_add_ceEps_mul_le_one ht_abs
    exact (le_div_iff₀ hden_pos).mpr (mul_le_of_le_one_right ht.1 hden_le)
  · have hid : ∫ t in b..(0 : ℝ), t = -(b ^ 2 / 2) := by simp; ring
    have hle : ∫ t in b..(0 : ℝ), t / (gaussianPDFReal 0 1 0 + ceEps * t) ≤
        ∫ t in b..(0 : ℝ), t := by
      refine intervalIntegral.integral_mono_on hb0.le
        (intervalIntegrable_H_integrand (by linarith) (by norm_num))
        (continuous_id.intervalIntegrable b 0) fun t ht ↦ ?_
      have ht_abs : |t| ≤ 4 :=
        abs_le.mpr ⟨by linarith [ht.1, (abs_le.mp hb).1], by linarith [ht.2]⟩
      have hden_pos : 0 < gaussianPDFReal 0 1 0 + ceEps * t := by
        linarith [quarter_le_phi0_add_ceEps_mul ht_abs]
      have hden_le := phi0_add_ceEps_mul_le_one ht_abs
      refine (div_le_iff₀ hden_pos).mpr ?_
      have hnonneg : 0 ≤ t * (gaussianPDFReal 0 1 0 + ceEps * t - 1) :=
        mul_nonneg_of_nonpos_of_nonpos ht.2 (sub_nonpos.mpr hden_le)
      linarith
    rw [hid] at hle
    rw [H, intervalIntegral.integral_symm]
    linarith

private lemma integral_ceBump_mul_deriv_div_phi0_le :
    ∫ u in (1 : ℝ)..3, u * ceBump u * deriv ceBump u /
      (gaussianPDFReal 0 1 0 + ceEps * ceBump u) ≤ -1 := by
  let g : ℝ → ℝ := fun u ↦ H (ceBump u)
  let k : ℝ → ℝ := fun u ↦
    u * ceBump u * deriv ceBump u / (gaussianPDFReal 0 1 0 + ceEps * ceBump u)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g
      (ceBump u / (gaussianPDFReal 0 1 0 + ceEps * ceBump u) * deriv ceBump u) u :=
    fun u ↦ (hasDerivAt_H (abs_ceBump_le u)).comp u (hasDerivAt_ceBump u)
  have hg_cont : Continuous g :=
    Differentiable.continuous fun u ↦ (hg_deriv u).differentiableAt
  have hk_cont : Continuous k := by
    refine (((continuous_id.mul contDiff_ceBump.continuous).mul
      (contDiff_ceBump.continuous_deriv (by norm_num))).div
      (continuous_const.add (continuous_const.mul contDiff_ceBump.continuous))) fun u ↦ ?_
    change gaussianPDFReal 0 1 0 + ceEps * ceBump u ≠ 0
    have h4 : |ceBump u| ≤ 4 := (abs_ceBump_le u).trans (by norm_num)
    linarith [quarter_le_phi0_add_ceEps_mul h4]
  have hprod : ∀ u ∈ Set.uIcc (1 : ℝ) 3, HasDerivAt (fun x : ℝ ↦ x * g x) (g u + k u) u :=
    fun u _ ↦ ((hasDerivAt_id' u).mul (hg_deriv u)).congr_deriv (by dsimp [k]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod
    ((hg_cont.intervalIntegrable 1 3).add (hk_cont.intervalIntegrable 1 3))
  rw [intervalIntegral.integral_add (hg_cont.intervalIntegrable 1 3)
      (hk_cont.intervalIntegrable 1 3)] at hftc
  have hg1 : g 1 = 0 := by simp [g, H, ceBump_of_notMem_Ioo]
  have hg3 : g 3 = 0 := by simp [g, H, ceBump_of_notMem_Ioo]
  rw [hg1, hg3, mul_zero, mul_zero, sub_self] at hftc
  have hk_eq : ∫ u in (1 : ℝ)..3, k u = - ∫ u in (1 : ℝ)..3, g u := by linarith
  have h_sq_le : (1 : ℝ) ≤ ∫ u in (1 : ℝ)..3, g u := by
    have hmono : ∫ u in (1 : ℝ)..3, 2⁻¹ * ceBump u ^ 2 ≤ ∫ u in (1 : ℝ)..3, g u := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (((contDiff_ceBump.continuous.pow 2).const_mul 2⁻¹).intervalIntegrable 1 3)
        (hg_cont.intervalIntegrable 1 3) fun u _ ↦ ?_
      have h2 := sq_div_two_le_H (abs_ceBump_le u)
      dsimp [g]; linarith
    have hsupp : Function.support (fun u : ℝ ↦ ceBump u ^ 2) ⊆ Set.Ioc 1 3 := fun u hu ↦ by
      by_contra hnot
      exact hu (by simp [ceBump_of_notMem_Ioo fun h' ↦ hnot ⟨h'.1, h'.2.le⟩])
    have hsq2 : 2 ≤ ∫ u in (1 : ℝ)..3, ceBump u ^ 2 := by
      rw [intervalIntegral.integral_eq_integral_of_support_subset hsupp]
      exact integral_sq_ceBump_ge_two
    rw [intervalIntegral.integral_const_mul] at hmono
    linarith
  dsimp [k] at hk_eq
  linarith

private lemma integral_ceG_eq_integral_ratio_sub_one_mul (θ : ℝ) :
    ∫ y : ℝ, ceG θ y ∂gaussianReal 0 1 =
      ∫ y : ℝ, (gaussianPDFReal 0 1 y / qY θ y - 1) * ceDerivQ θ y := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hfun : (fun y : ℝ ↦ gaussianPDFReal 0 1 y • ceG θ y) =
      fun y ↦ (gaussianPDFReal 0 1 y / qY θ y - 1) * ceDerivQ θ y + ceDerivQ θ y := by
    ext y; rw [smul_eq_mul, ceG_eq]; ring
  have hint1 : Integrable (fun y : ℝ ↦ gaussianPDFReal 0 1 y * ceG θ y) volume := by
    have h := integrable_ceG θ
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h
    simpa [toReal_gaussianPDF, mul_comm] using h
  have hint2 :
      Integrable (fun y : ℝ ↦ (gaussianPDFReal 0 1 y / qY θ y - 1) * ceDerivQ θ y) volume := by
    rw [show (fun y : ℝ ↦ (gaussianPDFReal 0 1 y / qY θ y - 1) * ceDerivQ θ y) =
        fun y ↦ gaussianPDFReal 0 1 y * ceG θ y - ceDerivQ θ y from
      funext fun y ↦ by rw [ceG_eq]; ring]
    exact hint1.sub (integrable_ceDerivQ θ)
  rw [hfun, integral_add hint2 (integrable_ceDerivQ θ), integral_ceDerivQ_eq_zero θ, add_zero]

private lemma integral_ceG_eq_scale_integral {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 20000) :
    ∫ y : ℝ, ceG θ y ∂gaussianReal 0 1 =
      (3 / 2) * ceEps ^ 2 * √θ *
        ∫ u in (1 : ℝ)..3, u * ceBump u * deriv ceBump u /
          (gaussianPDFReal 0 1 (ceScale θ * u) + ceEps * ceBump u) := by
  have hθ_abs : |θ| ≤ 1 / 20000 := abs_le.mpr ⟨by linarith, hθ1⟩
  have hchi : cutoffChi θ = 1 := cutoffChi_eq_one_of_abs_le hθ_abs
  have hs_pos : 0 < ceScale θ := ceScale_pos hθ0.ne'
  let f : ℝ → ℝ := fun u ↦ u * ceBump u * deriv ceBump u /
    (gaussianPDFReal 0 1 (ceScale θ * u) + ceEps * ceBump u)
  have hfun : (fun y : ℝ ↦ (gaussianPDFReal 0 1 y / qY θ y - 1) * ceDerivQ θ y) =
      fun y ↦ ((3 / 2) * ceEps ^ 2 * θ⁻¹) * f (y / ceScale θ) := by
    ext y
    have hy_eq : ceScale θ * (y / ceScale θ) = y := mul_div_cancel₀ y hs_pos.ne'
    have hq_eq : qY θ y = gaussianPDFReal 0 1 y + ceEps * ceBump (y / ceScale θ) := by
      rw [qY_def, hchi, mul_one]
    have hq_ne : gaussianPDFReal 0 1 y + ceEps * ceBump (y / ceScale θ) ≠ 0 :=
      hq_eq ▸ (qY_pos θ y).ne'
    rw [ceDerivQ_eq_of_abs_le hθ_abs y, hq_eq]
    dsimp [f]
    rw [hy_eq]
    field_simp [hq_ne]
    ring
  rw [integral_ceG_eq_integral_ratio_sub_one_mul θ, hfun, integral_const_mul,
    Measure.integral_comp_div f (ceScale θ), abs_of_pos hs_pos, smul_eq_mul]
  have hscale_sqrt : θ⁻¹ * ceScale θ = √θ := by
    rw [ceScale_eq_rpow_abs, abs_of_pos hθ0, ← Real.rpow_neg_one θ, ← Real.rpow_add hθ0,
      show (-1 : ℝ) + 3 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hsupp : Function.support f ⊆ Set.Ioc 1 3 := fun u hu ↦ by
    by_contra hnot
    exact hu (by simp [f, ceBump_of_notMem_Ioo fun h' ↦ hnot ⟨h'.1, h'.2.le⟩])
  rw [← mul_assoc, mul_assoc ((3 / 2) * ceEps ^ 2) θ⁻¹ (ceScale θ), hscale_sqrt,
    ← intervalIntegral.integral_eq_integral_of_support_subset hsupp]

private lemma abs_gaussianPDFReal_sub_zero_le (x : ℝ) :
    |gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 0| ≤ x ^ 2 / 2 := by
  have hdef : ∀ t : ℝ, gaussianPDFReal 0 1 t =
      (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-t ^ 2 / 2) := fun t ↦ by
    rw [congrFun (gaussianPDFReal_def 0 1) t]; simp
  rw [hdef x, hdef 0, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
    ← mul_sub_one, abs_mul]
  have hinv_nn : 0 ≤ (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ := by positivity
  have hinv_le : |(√(2 * Real.pi * (1 : ℝ≥0)))⁻¹| ≤ 1 := by
    rw [abs_of_nonneg hinv_nn]
    have hsqrt : 1 ≤ √(2 * Real.pi * (1 : ℝ≥0)) := by
      rw [NNReal.coe_one, mul_one, Real.le_sqrt zero_le_one (by positivity)]
      linarith [Real.two_le_pi]
    exact inv_le_one_of_one_le₀ hsqrt
  have hexp_le : Real.exp (-x ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])
  have hexp_ge : 1 - x ^ 2 / 2 ≤ Real.exp (-x ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (-x ^ 2 / 2)]
  have hsub : |Real.exp (-x ^ 2 / 2) - 1| ≤ x ^ 2 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc |(√(2 * Real.pi * (1 : ℝ≥0)))⁻¹| * |Real.exp (-x ^ 2 / 2) - 1|
      ≤ 1 * (x ^ 2 / 2) := mul_le_mul hinv_le hsub (abs_nonneg _) zero_le_one
    _ = x ^ 2 / 2 := one_mul _

/-- Small-`θ` negative square-root drift of `ceG` for `0 < θ ≤ 1 / 20000`. -/
theorem integral_ceG_le_of_pos_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 20000) :
    ∫ y : ℝ, ceG θ y ∂gaussianReal 0 1 ≤ -(3 / 4000000 : ℝ) * √θ := by
  set s := ceScale θ
  have hs_pos : 0 < s := ceScale_pos hθ0.ne'
  have hs_le : s ≤ 1 / 20000 := by
    have h1 : |θ| ≤ 1 := by rw [abs_of_pos hθ0]; linarith
    exact (ceScale_le_abs_of_abs_le_one h1).trans (by rw [abs_of_pos hθ0]; exact hθ1)
  let f1 : ℝ → ℝ := fun u ↦
    u * ceBump u * deriv ceBump u / (gaussianPDFReal 0 1 (s * u) + ceEps * ceBump u)
  let f0 : ℝ → ℝ := fun u ↦
    u * ceBump u * deriv ceBump u / (gaussianPDFReal 0 1 0 + ceEps * ceBump u)
  have hden0 : ∀ u : ℝ, 1 / 4 ≤ gaussianPDFReal 0 1 0 + ceEps * ceBump u := fun u ↦
    quarter_le_phi0_add_ceEps_mul ((abs_ceBump_le u).trans (by norm_num))
  have hden1 : ∀ u ∈ Set.Icc (1 : ℝ) 3, 1 / 4 ≤ gaussianPDFReal 0 1 (s * u) + ceEps * ceBump u :=
    fun u hu ↦ by
      have hsu : 0 ≤ s * u := mul_nonneg hs_pos.le (by linarith [hu.1])
      have hsu_le : s * u ≤ 3 / 20000 := by nlinarith [hu.2]
      have hdiff := (abs_le.mp (abs_gaussianPDFReal_sub_zero_le (s * u))).1
      have hsq : (s * u) ^ 2 / 2 ≤ (3 / 20000 : ℝ) ^ 2 / 2 := by nlinarith
      have hphi0 := one_third_le_gaussianPDFReal_zero
      have hb := (abs_le.mp (abs_ceBump_le u)).1
      rw [ceEps_def]; linarith
  have hf0_cont : ContinuousOn f0 (Set.Icc 1 3) := by
    refine (((continuous_id.mul contDiff_ceBump.continuous).mul
      (contDiff_ceBump.continuous_deriv (by norm_num))).continuousOn.div
      (continuous_const.add (continuous_const.mul contDiff_ceBump.continuous)).continuousOn)
      fun u _ ↦ by change gaussianPDFReal 0 1 0 + ceEps * ceBump u ≠ 0; linarith [hden0 u]
  have hf1_cont : ContinuousOn f1 (Set.Icc 1 3) := by
    have hphi : Continuous (fun u : ℝ ↦ gaussianPDFReal 0 1 (s * u)) := by
      have heq : (fun u : ℝ ↦ gaussianPDFReal 0 1 (s * u)) = fun u ↦
          (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(s * u - 0) ^ 2 / (2 * (1 : ℝ≥0))) :=
        funext fun u ↦ congrFun (gaussianPDFReal_def 0 1) (s * u)
      rw [heq]; fun_prop
    refine (((continuous_id.mul contDiff_ceBump.continuous).mul
      (contDiff_ceBump.continuous_deriv (by norm_num))).continuousOn.div
      (hphi.add (continuous_const.mul contDiff_ceBump.continuous)).continuousOn)
      fun u hu ↦ by
        change gaussianPDFReal 0 1 (s * u) + ceEps * ceBump u ≠ 0; linarith [hden1 u hu]
  have hdiff_le : ∀ u ∈ Set.Icc (1 : ℝ) 3, f1 u - f0 u ≤ 1 / 200 := fun u hu ↦ by
    have hd0 : 0 < gaussianPDFReal 0 1 0 + ceEps * ceBump u := by linarith [hden0 u]
    have hd1 : 0 < gaussianPDFReal 0 1 (s * u) + ceEps * ceBump u := by linarith [hden1 u hu]
    have heq : f1 u - f0 u =
        (u * ceBump u * deriv ceBump u) *
          (gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 (s * u)) /
          ((gaussianPDFReal 0 1 (s * u) + ceEps * ceBump u) *
            (gaussianPDFReal 0 1 0 + ceEps * ceBump u)) := by
      dsimp [f1, f0]
      rw [div_sub_div _ _ hd1.ne' hd0.ne']
      congr 1; ring
    have hnum : |u * ceBump u * deriv ceBump u| ≤ 360 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hu.1] : 0 ≤ u)]
      have hb := abs_ceBump_le u
      have hdb := abs_deriv_ceBump_le u
      calc u * |ceBump u| * |deriv ceBump u| ≤ 3 * 3 * 40 := by gcongr; exact hu.2
        _ = 360 := by norm_num
    have hsu_le : s * u ≤ 3 / 20000 := by nlinarith [hu.2]
    have hsu_nn : 0 ≤ s * u := mul_nonneg hs_pos.le (by linarith [hu.1])
    have hphi_diff : |gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 (s * u)| ≤
        (3 / 20000 : ℝ) ^ 2 / 2 := by
      rw [abs_sub_comm]
      exact (abs_gaussianPDFReal_sub_zero_le (s * u)).trans (by nlinarith)
    have hden_prod : (1 / 16 : ℝ) ≤ (gaussianPDFReal 0 1 (s * u) + ceEps * ceBump u) *
        (gaussianPDFReal 0 1 0 + ceEps * ceBump u) := by
      nlinarith [hden0 u, hden1 u hu]
    refine (le_abs_self (f1 u - f0 u)).trans ?_
    rw [heq, abs_div, abs_mul, abs_of_pos (mul_pos hd1 hd0)]
    calc |u * ceBump u * deriv ceBump u| *
          |gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 (s * u)| /
          ((gaussianPDFReal 0 1 (s * u) + ceEps * ceBump u) *
            (gaussianPDFReal 0 1 0 + ceEps * ceBump u))
        ≤ 360 * ((3 / 20000 : ℝ) ^ 2 / 2) / (1 / 16) :=
          div_le_div₀ (by positivity) (mul_le_mul hnum hphi_diff (abs_nonneg _) (by positivity))
            (by norm_num) hden_prod
      _ ≤ 1 / 200 := by norm_num
  have hIcc : Set.uIcc (1 : ℝ) 3 ⊆ Set.Icc 1 3 := (Set.uIcc_of_le (by norm_num)).le
  have hint_diff : ∫ u in (1 : ℝ)..3, (f1 u - f0 u) ≤ 1 / 100 := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 3)
      ((hf1_cont.sub hf0_cont).mono hIcc).intervalIntegrable
      (continuous_const.intervalIntegrable (μ := volume) 1 3) hdiff_le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    dsimp only [Pi.sub_apply] at hmono
    linarith
  have hsub_int : ∫ u in (1 : ℝ)..3, (f1 u - f0 u) =
      (∫ u in (1 : ℝ)..3, f1 u) - ∫ u in (1 : ℝ)..3, f0 u :=
    intervalIntegral.integral_sub (hf1_cont.mono hIcc).intervalIntegrable
      (hf0_cont.mono hIcc).intervalIntegrable
  have hf1_le : ∫ u in (1 : ℝ)..3, f1 u ≤ -1 / 2 := by
    have hf0_le : ∫ u in (1 : ℝ)..3, f0 u ≤ -1 := integral_ceBump_mul_deriv_div_phi0_le
    linarith
  rw [integral_ceG_eq_scale_integral hθ0 hθ1]
  have hfac_nn : 0 ≤ (3 / 2 : ℝ) * ceEps ^ 2 * √θ := by positivity
  calc (3 / 2 : ℝ) * ceEps ^ 2 * √θ * ∫ u in (1 : ℝ)..3, f1 u
      ≤ (3 / 2 : ℝ) * ceEps ^ 2 * √θ * (-1 / 2) :=
        mul_le_mul_of_nonneg_left hf1_le hfac_nn
    _ = -(3 / 4000000 : ℝ) * √θ := by rw [ceEps_def]; ring

/-- Small-`θ` positive square-root drift of `ceG` for `-1 / 20000 ≤ θ < 0`. -/
theorem le_integral_ceG_of_neg_ge {θ : ℝ} (hθ0 : θ < 0) (hθ1 : -1 / 20000 ≤ θ) :
    (3 / 4000000 : ℝ) * √(-θ) ≤ ∫ y : ℝ, ceG θ y ∂gaussianReal 0 1 := by
  have hneg := integral_ceG_le_of_pos_le (neg_pos.mpr hθ0) (by linarith)
  have hfun : (fun y : ℝ ↦ ceG θ y) = fun y ↦ -ceG (-θ) y := by
    ext y; rw [← ceG_neg (-θ) y, neg_neg]
  rw [hfun, integral_neg]
  linarith

/-- Small-`θ` upper bound `cePsi θ ≤ -θ - (3 / 4000000) * √θ` on `(0, 1 / 20000]`. -/
theorem cePsi_le_neg_sqrt_of_pos_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 20000) :
    cePsi θ ≤ -θ - (3 / 4000000 : ℝ) * √θ := by
  rw [cePsi_def]
  linarith [integral_ceG_le_of_pos_le hθ0 hθ1]

/-- Small-`θ` lower bound `(3 / 4000000) * √(-θ) - θ ≤ cePsi θ` on `[-1 / 20000, 0)`. -/
theorem sqrt_le_cePsi_of_neg_ge {θ : ℝ} (hθ0 : θ < 0) (hθ1 : -1 / 20000 ≤ θ) :
    (3 / 4000000 : ℝ) * √(-θ) - θ ≤ cePsi θ := by
  rw [cePsi_def]
  linarith [le_integral_ceG_of_neg_ge hθ0 hθ1]

private lemma abs_integral_ceG_le_of_abs_lt {θ : ℝ} (hθ0 : θ ≠ 0) (hθ1 : |θ| < 1 / 10000) :
    |∫ y : ℝ, ceG θ y ∂gaussianReal 0 1| ≤ (1 / 200 : ℝ) * √|θ| := by
  set s := ceScale θ
  have hs_pos : 0 < s := ceScale_pos hθ0
  let C : ℝ := (3 / 1250 : ℝ) * |θ|⁻¹
  let g : ℝ → ℝ := Set.indicator (Set.Ioc s (3 * s)) (fun _ ↦ C)
  have hC_nn : 0 ≤ C := by positivity
  have hg_int : Integrable g volume :=
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
      |>.integrable_indicator measurableSet_Ioc
  have hle : ∀ y : ℝ, |(gaussianPDFReal 0 1 y / qY θ y - 1) * ceDerivQ θ y| ≤ g y := fun y ↦ by
    by_cases hu : y / s ∈ Set.Ioo 1 3
    · have hy1 : s < y := by simpa using (lt_div_iff₀ hs_pos).mp hu.1
      have hy3 : y < 3 * s := (div_lt_iff₀ hs_pos).mp hu.2
      have hy_mem : y ∈ Set.Ioc s (3 * s) := ⟨hy1, hy3.le⟩
      rw [show g y = C from Set.indicator_of_mem hy_mem _]
      have hratio_eq : gaussianPDFReal 0 1 y / qY θ y - 1 =
          -(ceEps * cutoffChi θ * ceBump (y / s)) / qY θ y := by
        have hq := qY_def θ y
        have hqp := (qY_pos θ y).ne'
        field_simp [hqp]
        linarith
      have hnum : |ceEps * cutoffChi θ * ceBump (y / s)| ≤ 3 / 1000 := by
        rw [abs_mul, abs_mul, abs_of_nonneg ceEps_nonneg, ceEps_def]
        have h1 := abs_cutoffChi_le_one θ
        have h2 := abs_ceBump_le (y / s)
        calc 1 / 1000 * |cutoffChi θ| * |ceBump (y / s)| ≤ 1 / 1000 * 1 * 3 := by gcongr
          _ = 3 / 1000 := by norm_num
      have hq := quarter_le_qY_of_abs_lt hθ1 hu
      have hratio : |gaussianPDFReal 0 1 y / qY θ y - 1| ≤ 3 / 250 := by
        rw [hratio_eq, abs_div, abs_neg, abs_of_pos (qY_pos θ y)]
        calc |ceEps * cutoffChi θ * ceBump (y / s)| / qY θ y
            ≤ (3 / 1000) / (1 / 4) := div_le_div₀ (by positivity) hnum (by norm_num) hq
          _ = 3 / 250 := by norm_num
      have hdq := abs_ceDerivQ_le_inv_abs hθ0 y
      rw [abs_mul]
      calc |gaussianPDFReal 0 1 y / qY θ y - 1| * |ceDerivQ θ y|
          ≤ (3 / 250) * ((1 / 5) * |θ|⁻¹) :=
            mul_le_mul hratio hdq (abs_nonneg _) (by positivity)
        _ = C := by dsimp [C]; ring
    · rw [ceDerivQ_eq_zero_of_notMem_Ioo hu, mul_zero, abs_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ hC_nn) y
  have hint_g : ∫ y : ℝ, g y = (3 / 625 : ℝ) * √|θ| := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real,
      Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    have hθ_pos : 0 < |θ| := abs_pos.mpr hθ0
    have hs_inv : s * |θ|⁻¹ = √|θ| := by
      dsimp [s]
      rw [ceScale_eq_rpow_abs, ← Real.rpow_neg_one |θ|, ← Real.rpow_add hθ_pos,
        show (3 / 2 : ℝ) + -1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    calc (3 * s - s) * C = (6 / 1250 : ℝ) * (s * |θ|⁻¹) := by dsimp [C]; ring
      _ = (3 / 625 : ℝ) * √|θ| := by rw [hs_inv]; ring
  rw [integral_ceG_eq_integral_ratio_sub_one_mul θ]
  refine (abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hg_int
      (Eventually.of_forall hle))).trans ?_
  rw [hint_g]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

/-- **Global separation (Condition 4 of `varlaptheorem`)**: `|cePsi θ| ≥ 1 / 4 * |θ|` on `ℝ`. -/
theorem abs_cePsi_ge_quarter (θ : ℝ) : (1 / 4 : ℝ) * |θ| ≤ |cePsi θ| := by
  by_cases hhi : 1 / 10000 ≤ |θ|
  · have hcePsi : cePsi θ = -θ := by
      simp [cePsi_def, ceG_eq_zero_of_le_abs hhi]
    rw [hcePsi, abs_neg]; linarith [abs_nonneg θ]
  · push Not at hhi
    by_cases hlo : |θ| < 1 / 20000
    · rcases lt_trichotomy θ 0 with hneg | rfl | hpos
      · have hge : -θ ≤ cePsi θ := by
          have h1 := sqrt_le_cePsi_of_neg_ge hneg
            (by linarith [(abs_lt.mp hlo).1])
          have hnn : 0 ≤ (3 / 4000000 : ℝ) * √(-θ) := by positivity
          linarith
        rw [abs_of_neg hneg]
        calc (1 / 4 : ℝ) * (-θ) ≤ -θ := by linarith
          _ ≤ cePsi θ := hge
          _ ≤ |cePsi θ| := le_abs_self _
      · simp
      · have hle : cePsi θ ≤ -θ := by
          have h1 := cePsi_le_neg_sqrt_of_pos_le hpos (by linarith [abs_of_pos hpos])
          have hnn : 0 ≤ (3 / 4000000 : ℝ) * √θ := by positivity
          linarith
        rw [abs_of_pos hpos]
        calc (1 / 4 : ℝ) * θ ≤ θ := by linarith
          _ ≤ -cePsi θ := by linarith
          _ ≤ |cePsi θ| := neg_le_abs _
    · push Not at hlo
      have hne : θ ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hlo; norm_num at hlo
      have hsqrt_le : √|θ| ≤ 142 * |θ| := by
        have hsq : |θ| ≤ (142 * |θ|) ^ 2 := by
          have h1 : (1 : ℝ) ≤ 20164 * |θ| := by linarith
          have h2 : |θ| * 1 ≤ |θ| * (20164 * |θ|) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          linarith
        simpa [Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 142) (abs_nonneg _))] using
          Real.sqrt_le_sqrt hsq
      have hG_bd : |∫ y : ℝ, ceG θ y ∂gaussianReal 0 1| ≤ (71 / 100 : ℝ) * |θ| := by
        calc |∫ y : ℝ, ceG θ y ∂gaussianReal 0 1| ≤ (1 / 200 : ℝ) * √|θ| :=
              abs_integral_ceG_le_of_abs_lt hne hhi
          _ ≤ (1 / 200 : ℝ) * (142 * |θ|) :=
              mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
          _ = (71 / 100 : ℝ) * |θ| := by ring
      have htri := abs_sub_abs_le_abs_sub (-θ) (-(∫ y : ℝ, ceG θ y ∂gaussianReal 0 1))
      rw [abs_neg, abs_neg, sub_neg_eq_add, ← cePsi_def] at htri
      linarith

/-! ### 2. KL Divergence Gradient Identity (Condition 5) and Separation on `ℝ¹` -/

/-- Integrability of `Real.log (pJoint θ yz)` under `ceModel 0 = P0_single` for every `θ ∈ ℝ`. -/
theorem integrable_log_pJoint_P0_single (θ : ℝ) :
    Integrable (fun yz : ℝ × ℝ ↦ Real.log (pJoint θ yz)) P0_single := by
  have hlogz : Integrable (fun z : ℝ ↦ Real.log (gaussianPDFReal θ 1 z)) (gaussianReal 0 1) := by
    rw [show (fun z : ℝ ↦ Real.log (gaussianPDFReal θ 1 z)) =
        fun z : ℝ ↦ -2⁻¹ * Real.log (2 * Real.pi) - 2⁻¹ * (z - θ) ^ 2 from funext fun z ↦ by
      rw [gaussianPDFReal_def, Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
      simp only [NNReal.coe_one, mul_one]; ring]
    exact (integrable_const _).sub
      (((memLp_id_gaussianReal 2).sub (memLp_const θ)).integrable_sq.const_mul _)
  have hlogy : Integrable (fun y : ℝ ↦ Real.log (qY θ y)) (gaussianReal 0 1) := by
    have hlog0 :
        Integrable (fun y : ℝ ↦ Real.log (gaussianPDFReal 0 1 y)) (gaussianReal 0 1) := by
      rw [show (fun y : ℝ ↦ Real.log (gaussianPDFReal 0 1 y)) =
          fun y : ℝ ↦ -2⁻¹ * Real.log (2 * Real.pi) - 2⁻¹ * y ^ 2 from funext fun y ↦ by
        rw [gaussianPDFReal_def, Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
        simp only [sub_zero, NNReal.coe_one, mul_one]; ring]
      exact (integrable_const _).sub ((memLp_id_gaussianReal 2).integrable_sq.const_mul _)
    have hlog_half : Integrable (fun y : ℝ ↦ Real.log (2⁻¹ * gaussianPDFReal 0 1 y))
        (gaussianReal 0 1) := by
      rw [show (fun y : ℝ ↦ Real.log (2⁻¹ * gaussianPDFReal 0 1 y)) =
          fun y ↦ Real.log 2⁻¹ + Real.log (gaussianPDFReal 0 1 y) from
        funext fun y ↦ Real.log_mul (by norm_num) (gaussianPDFReal_pos 0 1 y one_ne_zero).ne']
      exact (integrable_const _).add hlog0
    refine ((integrable_const (|Real.log 4|)).add hlog_half.abs).mono'
      (Real.measurable_log.comp (measurable_qY θ)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hlo : Real.log (2⁻¹ * gaussianPDFReal 0 1 y) ≤ Real.log (qY θ y) :=
      Real.log_le_log (mul_pos (by norm_num) (gaussianPDFReal_pos 0 1 y one_ne_zero))
        (half_gaussianPDFReal_le_qY θ y)
    have hhi : Real.log (qY θ y) ≤ Real.log 4 :=
      Real.log_le_log (qY_pos θ y) (qY_le_four θ y)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log (2⁻¹ * gaussianPDFReal 0 1 y)),
        abs_nonneg (Real.log 4)],
      by linarith [le_abs_self (Real.log 4),
        abs_nonneg (Real.log (2⁻¹ * gaussianPDFReal 0 1 y))]⟩
  rw [show (fun yz : ℝ × ℝ ↦ Real.log (pJoint θ yz)) =
      fun yz : ℝ × ℝ ↦ Real.log (gaussianPDFReal θ 1 yz.2) + Real.log (qY θ yz.1) from
    funext fun yz ↦ by
      rw [pJoint_def, Real.log_mul (gaussianPDFReal_pos θ 1 yz.2 one_ne_zero).ne'
        (qY_pos θ yz.1).ne'], P0_single_def]
  exact (measurePreserving_snd.integrable_comp_of_integrable hlogz).add
    (measurePreserving_fst.integrable_comp_of_integrable hlogy)

/-- Exact KL-divergence formula `(klDiv (ceModel 0) (ceModel θ)).toReal` globally on `ℝ`. -/
theorem toReal_klDiv_ceModel_eq (θ : ℝ) :
    (klDiv (ceModel 0) (ceModel θ)).toReal =
      (∫ yz : ℝ × ℝ, Real.log (pJoint 0 yz) ∂P0_single) -
        ∫ yz : ℝ × ℝ, Real.log (pJoint θ yz) ∂P0_single := by
  have hprob : ∀ θ',
      IsProbabilityMeasure (volume.withDensity fun yz ↦ ENNReal.ofReal (pJoint θ' yz)) :=
    fun θ' ↦ by rw [← ceModel_def θ']; exact instIsProbabilityMeasureCeModel θ'
  have h0 : Integrable (fun yz : ℝ × ℝ ↦ Real.log (pJoint 0 yz))
      (volume.withDensity fun yz ↦ ENNReal.ofReal (pJoint 0 yz)) := by
    simpa only [← ceModel_def, ceModel_zero_eq_P0_single] using integrable_log_pJoint_P0_single 0
  have hθ : Integrable (fun yz : ℝ × ℝ ↦ Real.log (pJoint θ yz))
      (volume.withDensity fun yz ↦ ENNReal.ofReal (pJoint 0 yz)) := by
    simpa only [← ceModel_def, ceModel_zero_eq_P0_single] using integrable_log_pJoint_P0_single θ
  have heq := toReal_klDiv_withDensity_eq_sub_integral (ν := (volume : Measure (ℝ × ℝ)))
    (p := fun yz θ' ↦ pJoint θ' yz) (θ₀ := 0) (θ := θ) measurable_pJoint pJoint_pos hprob
    h0 hθ
  simpa only [← ceModel_def, ceModel_zero_eq_P0_single] using heq

/-- Parametric differentiation under the expectation (scalar Condition 5):
`(d/dθ) ∫ log pJoint θ ∂P0_single = ∫ ceScore θ ∂P0_single = cePsi θ`. -/
theorem hasDerivAt_integral_log_pJoint_P0_single (θ : ℝ) :
    HasDerivAt (fun θ' ↦ ∫ yz : ℝ × ℝ, Real.log (pJoint θ' yz) ∂P0_single) (cePsi θ) θ := by
  rw [← integral_ceScore_P0_single θ]
  let bound : ℝ × ℝ → ℝ := fun yz ↦ |yz.2| + (|θ| + 1) + 4 * ceEnvY yz.1
  have hbound_int : Integrable bound P0_single := by
    rw [P0_single_def]
    have h1 := (measurePreserving_snd (μ := gaussianReal 0 1)
      (ν := gaussianReal 0 1)).integrable_comp_of_integrable
        ((memLp_id_gaussianReal 1).integrable le_rfl :
          Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1)).abs
    have h3 := (measurePreserving_fst (μ := gaussianReal 0 1)
      (ν := gaussianReal 0 1)).integrable_comp_of_integrable
        (integrable_ceEnvY_gaussianReal.const_mul 4)
    exact (h1.add (integrable_const (|θ| + 1))).add h3
  have hdom : ∀ yz : ℝ × ℝ, ∀ t ∈ Metric.ball θ 1, ‖ceScore t yz‖ ≤ bound yz := fun yz t ht ↦ by
    have hdist : |t - θ| < 1 := by simpa [Real.dist_eq] using ht
    have ht_le : |t| ≤ |θ| + 1 := by
      have h := abs_add_le (t - θ) θ; rw [sub_add_cancel] at h; linarith
    rw [Real.norm_eq_abs, ceScore_eq_add_ceG]
    exact (abs_add_le _ _).trans (add_le_add (by linarith [abs_sub yz.2 t])
      (abs_ceG_le_four_ceEnvY t yz.1))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds θ zero_lt_one)
    (Eventually.of_forall fun t ↦
      (Real.measurable_log.comp (measurable_pJoint t)).aestronglyMeasurable)
    (integrable_log_pJoint_P0_single θ) (measurable_ceScore θ).aestronglyMeasurable
    (Eventually.of_forall hdom) hbound_int
    (Eventually.of_forall fun yz t _ ↦ hasDerivAt_log_pJoint t yz)).2

/-- Derivative of `(klDiv (ceModel 0) (ceModel θ)).toReal` equals `-cePsi θ`. -/
theorem hasDerivAt_toReal_klDiv_ceModel (θ : ℝ) :
    HasDerivAt (fun θ' ↦ (klDiv (ceModel 0) (ceModel θ')).toReal) (-cePsi θ) θ := by
  rw [show (fun θ' ↦ (klDiv (ceModel 0) (ceModel θ')).toReal) =
      fun θ' ↦ (∫ yz : ℝ × ℝ, Real.log (pJoint 0 yz) ∂P0_single) -
        ∫ yz : ℝ × ℝ, Real.log (pJoint θ' yz) ∂P0_single from funext toReal_klDiv_ceModel_eq]
  exact ((hasDerivAt_const θ _).fun_sub (hasDerivAt_integral_log_pJoint_P0_single θ)).congr_deriv
    (by ring)

/-- Vector-space KL gradient on `EuclideanSpace ℝ (Fin 1)` (Condition 5):
`-gradient (fun θ' ↦ (klDiv (ceModel 0) (ceModel (θ' 0))).toReal) θ = ![cePsi (θ 0)]`. -/
theorem hasGradientAt_toReal_klDiv_ceModel_vec (θ : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
      (klDiv (ceModel 0) (ceModel (θ' 0))).toReal) (WithLp.toLp 2 ![-cePsi (θ 0)]) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasDerivAt_toReal_klDiv_ceModel (θ 0)).hasFDerivAt.comp θ
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_fderiv ?_
  ext h; simp [PiLp.inner_apply]

/-- Exact evaluation `-∇ D_KL(ceModel 0 ‖ ceModel (θ 0)) = WithLp.toLp 2 ![cePsi (θ 0)]`. -/
theorem neg_gradient_klDiv_ceModel_vec (θ : EuclideanSpace ℝ (Fin 1)) :
    -gradient (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
        (klDiv (ceModel 0) (ceModel (θ' 0))).toReal) θ =
      WithLp.toLp 2 ![cePsi (θ 0)] := by
  rw [(hasGradientAt_toReal_klDiv_ceModel_vec θ).gradient]; ext i; fin_cases i; simp

/-- Condition 4 on `EuclideanSpace ℝ (Fin 1)` globally on `Set.univ`. -/
theorem wellSeparated_neg_gradient_klDiv_ceModel_vec :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ θ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))), ε ≤ ‖θ - 0‖ →
        δ ≤ ‖-gradient (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
          (klDiv (ceModel 0) (ceModel (θ' 0))).toReal) θ‖ := by
  intro ε hε; refine ⟨1 / 4 * ε, by positivity, fun θ _ hnorm ↦ ?_⟩
  rw [neg_gradient_klDiv_ceModel_vec]
  have hnorm_eq :
      ‖(WithLp.toLp 2 ![cePsi (θ 0)] : EuclideanSpace ℝ (Fin 1))‖ = |cePsi (θ 0)| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hθ_eq : ‖θ - 0‖ = |θ 0| := by
    rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  rw [hnorm_eq]; rw [hθ_eq] at hnorm
  exact (mul_le_mul_of_nonneg_left hnorm (by norm_num)).trans (abs_cePsi_ge_quarter (θ 0))

/-! ### 3. Global Uniform Score Convergence on `Set.univ` (Condition 3) -/

private lemma tendsto_measureReal_eq_zero_of_ae_notMem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {B : ℕ → Set Ω} (hB_meas : ∀ n, MeasurableSet (B n))
    (hB_ae : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ B n) :
    Tendsto (fun n ↦ P.real (B n)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n ↦ ∫ ω, Set.indicator (B n) (fun _ ↦ (1 : ℝ)) ω ∂P)
      atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ aestronglyMeasurable_const.indicator (hB_meas n)) (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ B n <;> simp [hω]) ?_
    filter_upwards [hB_ae] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun n hn ↦ by simp [hn])
  simp only [integral_zero] at hlim
  exact hlim.congr fun n ↦ by
    rw [integral_indicator (hB_meas n), setIntegral_const, smul_eq_mul, mul_one]

/-- Helper packaging i.i.d. pairwise independence, identical distribution, and single-step law
for measurable pushforwards of coordinate evaluations under `P0_inf`. -/
theorem iid_proj_P0_inf {α : Type*} [MeasurableSpace α] {f : ℝ × ℝ → α} (hf : Measurable f)
    {μ : Measure α} (hmap : P0_single.map f = μ) :
    Pairwise (fun i j ↦ IndepFun (fun ω : ℕ → ℝ × ℝ ↦ f (ω i)) (fun ω ↦ f (ω j)) P0_inf) ∧
      (∀ k, IdentDistrib (fun ω : ℕ → ℝ × ℝ ↦ f (ω k)) (fun ω ↦ f (ω 0)) P0_inf P0_inf) ∧
      HasLaw (fun ω : ℕ → ℝ × ℝ ↦ f (ω 0)) μ P0_inf := by
  refine ⟨fun i j hij ↦ ?_, fun k ↦ ?_, ⟨(hf.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩⟩
  · rw [P0_inf_def]
    exact ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ P0_single)).comp
      (fun _ ↦ f) (fun _ ↦ hf)).indepFun hij
  · rw [P0_inf_def]; exact (P0_single.identDistrib_eval_infinitePi k 0).comp hf
  · change P0_inf.map (f ∘ fun ω : ℕ → ℝ × ℝ ↦ ω 0) = μ
    rw [← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable
      (measurable_pi_apply 0).aemeasurable, P0_inf_def, Measure.infinitePi_map_eval, hmap]

private lemma measurable_ceEnvY : Measurable ceEnvY := by
  rw [show ceEnvY = fun y : ℝ ↦ gaussianPDFReal 0 1 y +
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun y : ℝ ↦ 200 * y ^ (-(2 / 3 : ℝ))) y from
    funext fun y ↦ by simp [ceEnvY_def, Set.indicator_apply, Set.mem_Ioo]]
  exact (measurable_gaussianPDFReal 0 1).add
    (((measurable_id.pow_const _).const_mul 200).indicator measurableSet_Ioo)

private lemma tendsto_unif_ceG_Icc {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C)
    (hDG : ∀ t ∈ Set.Icc a b, ∀ y : ℝ, |ceDG t y| ≤ C) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℕ → Set (ℕ → ℝ × ℝ),
      Tendsto (fun n ↦ P0_inf.real (B n)) atTop (𝓝 0) ∧
        ∀ n ω, ω ∉ B n → ∀ θ ∈ Set.Icc a b,
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ceG θ (ω i).1 -
            ∫ y : ℝ, ceG θ y ∂gaussianReal 0 1| ≤ η := by
  let Z : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k ω ↦ (ω k).1
  obtain ⟨hZ_indep, hZ_ident, hZ0_law⟩ := iid_proj_P0_inf (μ := gaussianReal 0 1) measurable_fst
    (by rw [P0_single_def, Measure.map_fst_prod]; simp)
  have hf_lip : ∀ y : ℝ, ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b,
      |ceG θ₁ y - ceG θ₂ y| ≤ C * dist θ₁ θ₂ := by
    intro y θ₁ hθ₁ θ₂ hθ₂
    rw [Real.dist_eq]
    rcases lt_trichotomy θ₁ θ₂ with hlt | rfl | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ ceG t y) (fun t ↦ ceDG t y)
        hlt (fun t _ ↦ (hasDerivAt_ceG t y).continuousAt.continuousWithinAt)
        (fun t _ ↦ hasDerivAt_ceG t y)
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
      rw [show ceG θ₁ y - ceG θ₂ y = -(ceDG c y * (θ₂ - θ₁)) by linarith,
        abs_neg, abs_mul, abs_sub_comm θ₁ θ₂]
      exact mul_le_mul_of_nonneg_right
        (hDG c ⟨hθ₁.1.trans hc.1.le, hc.2.le.trans hθ₂.2⟩ y) (abs_nonneg _)
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ ceG t y) (fun t ↦ ceDG t y)
        hgt (fun t _ ↦ (hasDerivAt_ceG t y).continuousAt.continuousWithinAt)
        (fun t _ ↦ hasDerivAt_ceG t y)
      rw [eq_div_iff (sub_pos.mpr hgt).ne'] at hslope
      rw [← hslope, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (hDG c ⟨hθ₂.1.trans hc.1.le, hc.2.le.trans hθ₁.2⟩ y) (abs_nonneg _)
  have huslln := ae_uniform_tendsto_sampleAvgCriterion_of_iid (Θ := Set.Icc a b) isCompact_Icc
    hZ_indep hZ_ident (fun _ ↦ hC) hf_lip (fun θ _ ↦ measurable_ceG θ) measurable_const
    (fun θ _ ↦ hZ0_law.integrable_comp (integrable_ceG θ)) (integrable_const C)
  have huslln' : ∀ᵐ ω ∂P0_inf, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Set.Icc a b,
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ceG θ (ω i).1 -
        ∫ y, ceG θ y ∂gaussianReal 0 1| < ε := by
    filter_upwards [huslln] with ω hω ε hε
    filter_upwards [hω ε hε] with n hn θ hθ
    have hmean : ∫ ω', ceG θ (Z 0 ω') ∂P0_inf = ∫ y, ceG θ y ∂gaussianReal 0 1 := by
      rw [show (∫ ω', ceG θ (Z 0 ω') ∂P0_inf) = ∫ y, ceG θ y ∂(P0_inf.map (Z 0)) from
        (integral_map (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
          (hZ0_law.map_eq.symm ▸ (integrable_ceG θ).aestronglyMeasurable)).symm, hZ0_law.map_eq]
    simpa only [sampleAvgCriterion_def, hmean, Z] using hn θ hθ
  let D : Set ℝ := Set.Icc a b ∩ Set.range ((↑) : ℚ → ℝ)
  have hD_count : D.Countable := (Set.countable_range _).mono Set.inter_subset_right
  have hD_dense : Set.Icc a b ⊆ closure D := fun x hx ↦ by
    rw [Metric.mem_closure_iff]; intro ε hε
    have hx_lo : max a (x - ε / 2) < min b (x + ε / 2) := by
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨hab, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hx_lo
    refine ⟨q, ⟨⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩, q, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [lt_of_lt_of_le hq2 (min_le_right b (x + ε / 2))],
      by linarith [lt_of_le_of_lt (le_max_right a (x - ε / 2)) hq1]⟩
  let B : ℕ → Set (ℕ → ℝ × ℝ) := fun n ↦ ⋃ q ∈ D,
    {ω | η < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ceG q (ω i).1 -
      ∫ y, ceG q y ∂gaussianReal 0 1|}
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦ MeasurableSet.biUnion hD_count fun q _ ↦ by
    refine measurableSet_lt measurable_const (continuous_abs.measurable.comp ?_)
    exact (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (measurable_ceG q).comp (measurable_fst.comp (measurable_pi_apply i)))).sub measurable_const
  have hB_tend : Tendsto (fun n ↦ P0_inf.real (B n)) atTop (𝓝 0) :=
    tendsto_measureReal_eq_zero_of_ae_notMem hB_meas (by
      filter_upwards [huslln'] with ω hω
      filter_upwards [hω η hη] with n hn
      simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt]
      exact fun q hq ↦ (hn q hq.1).le)
  refine ⟨B, hB_tend, fun n ω hωB θ hθ_mem ↦ ?_⟩
  have hcont : Continuous (fun t : ℝ ↦ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ceG t (ω i).1 -
      ∫ y, ceG t y ∂gaussianReal 0 1|) := by
    have hd1 : Differentiable ℝ (fun t : ℝ ↦ ∑ i ∈ Finset.range n, ceG t (ω i).1) :=
      fun t ↦ (HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_ceG t (ω i).1).differentiableAt
    have h2 : Continuous (fun t : ℝ ↦ ∫ y, ceG t y ∂gaussianReal 0 1) := by
      have heq : (fun s : ℝ ↦ cePsi s + s) = fun s ↦ ∫ y, ceG s y ∂gaussianReal 0 1 := by
        ext s; rw [cePsi_def]; ring
      exact heq ▸ (continuous_cePsi.add continuous_id)
    exact ((continuous_const.mul hd1.continuous).sub h2).abs
  have hD_le : ∀ q ∈ D, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ceG q (ω i).1 -
      ∫ y, ceG q y ∂gaussianReal 0 1| ≤ η := fun q hq ↦ by
    by_contra! hgt; exact hωB (Set.mem_biUnion hq hgt)
  exact (IsClosed.closure_subset_iff (isClosed_le hcont continuous_const)).mpr hD_le
    (hD_dense hθ_mem)

/-- **Condition 3 globally on `ℝ` (`Θ = Set.univ`)**:
`sup_{θ ∈ ℝ} |(1/n) ∑_{i < n} ceScore θ (ω i) - cePsi θ| →_P 0`. -/
theorem tendsto_uniform_ceScore_sub_cePsi (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P0_inf.real {ω : ℕ → ℝ × ℝ | ∃ θ : ℝ,
      δ ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ceScore θ (ω i) - cePsi θ|}) atTop (𝓝 0) := by
  let h_seq : ℕ → ℝ → ℝ := fun k y ↦
    Set.indicator (Set.Ioo 0 (3 * ((k + 10001 : ℝ)⁻¹) ^ (3 / 2 : ℝ))) (fun y ↦ 4 * ceEnvY y) y
  have hh_lim : Tendsto (fun k : ℕ ↦ ∫ y : ℝ, h_seq k y ∂gaussianReal 0 1) atTop (𝓝 0) := by
    have hlim_int : Tendsto (fun k : ℕ ↦ ∫ y : ℝ, h_seq k y ∂gaussianReal 0 1) atTop
        (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂gaussianReal 0 1)) := by
      refine tendsto_integral_of_dominated_convergence (fun y ↦ 4 * ceEnvY y)
        (fun k ↦ ((measurable_const.mul measurable_ceEnvY).indicator
          measurableSet_Ioo).aestronglyMeasurable)
        (integrable_ceEnvY_gaussianReal.const_mul 4)
        (fun k ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦
            mul_nonneg (by norm_num) (ceEnvY_nonneg _)) y)]
          exact Set.indicator_le_self' (fun _ _ ↦ mul_nonneg (by norm_num) (ceEnvY_nonneg _)) y)
        (ae_of_all _ fun y ↦ ?_)
      rcases le_or_gt y 0 with hy | hy
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
        have hy_not : y ∉ Set.Ioo 0 (3 * ((k + 10001 : ℝ)⁻¹) ^ (3 / 2 : ℝ)) :=
          fun h ↦ by linarith [h.1]
        exact (Set.indicator_of_notMem hy_not _).symm
      · have hrpow : Tendsto (fun k : ℕ ↦ 3 * ((k + 10001 : ℝ)⁻¹) ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
          have hinv : Tendsto (fun k : ℕ ↦ (k + 10001 : ℝ)⁻¹) atTop (𝓝 0) := by
            simpa only [Function.comp_def] using tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hcont : Continuous (fun r : ℝ ↦ 3 * r ^ (3 / 2 : ℝ)) :=
            continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))
          simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0),
            mul_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.comp hinv
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hrpow.eventually (gt_mem_nhds hy)] with k hk
        have hy_not : y ∉ Set.Ioo 0 (3 * ((k + 10001 : ℝ)⁻¹) ^ (3 / 2 : ℝ)) :=
          fun h ↦ by linarith [h.2]
        exact (Set.indicator_of_notMem hy_not _).symm
    rwa [integral_zero] at hlim_int
  obtain ⟨k, hk⟩ := (hh_lim.eventually (gt_mem_nhds (by positivity : 0 < δ / 8))).exists
  let r : ℝ := ((k : ℝ) + 10001)⁻¹
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 / 10000 := by
    dsimp [r]; rw [one_div]; exact inv_strictAnti₀ (by norm_num) (by linarith)
  let h_r : ℝ → ℝ := h_seq k
  have hh_r_meas : Measurable h_r :=
    (measurable_const.mul measurable_ceEnvY).indicator measurableSet_Ioo
  have hh_r_nn : ∀ y, 0 ≤ h_r y := fun y ↦
    Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (by norm_num) (ceEnvY_nonneg _)) y
  have hh_r_int : Integrable h_r (gaussianReal 0 1) :=
    (integrable_ceEnvY_gaussianReal.const_mul 4).mono' hh_r_meas.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (hh_r_nn y)]
        exact Set.indicator_le_self' (fun _ _ ↦ mul_nonneg (by norm_num) (ceEnvY_nonneg _)) y)
  have hh_r_small : ∫ y : ℝ, h_r y ∂gaussianReal 0 1 < δ / 8 := hk
  have hh_r_int_nn : 0 ≤ ∫ y : ℝ, h_r y ∂gaussianReal 0 1 := integral_nonneg hh_r_nn
  obtain ⟨hZ1_indep, hZ1_ident, hZ10_law⟩ :=
    iid_proj_P0_inf (μ := gaussianReal 0 1) measurable_fst
      (by rw [P0_single_def, Measure.map_fst_prod]; simp)
  let H_r : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ h_r (ω i).1
  have hHr_slln := ProbabilityTheory.strong_law_ae_real H_r
    (hZ10_law.integrable_comp hh_r_int)
    (fun i j hij ↦ (hZ1_indep hij).comp hh_r_meas hh_r_meas)
    (fun i ↦ (hZ1_ident i).comp hh_r_meas)
  have hHr_mean : ∫ ω, H_r 0 ω ∂P0_inf = ∫ y : ℝ, h_r y ∂gaussianReal 0 1 := by
    rw [show (∫ ω, H_r 0 ω ∂P0_inf) = ∫ y, h_r y ∂(P0_inf.map fun ω : ℕ → ℝ × ℝ ↦ (ω 0).1) from
      (integral_map (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
        (hZ10_law.map_eq.symm ▸ hh_r_int.aestronglyMeasurable)).symm, hZ10_law.map_eq]
  let B0 : ℕ → Set (ℕ → ℝ × ℝ) := fun n ↦
    {ω | δ / 2 ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, h_r (ω i).1 +
      ∫ y : ℝ, h_r y ∂gaussianReal 0 1}
  have hB0_meas : ∀ n, MeasurableSet (B0 n) := fun n ↦ by
    refine measurableSet_le measurable_const ?_
    exact (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      hh_r_meas.comp (measurable_fst.comp (measurable_pi_apply i)))).add measurable_const
  have hB0_tend : Tendsto (fun n ↦ P0_inf.real (B0 n)) atTop (𝓝 0) := by
    refine tendsto_measureReal_eq_zero_of_ae_notMem hB0_meas ?_
    filter_upwards [hHr_slln] with ω hω
    rw [hHr_mean] at hω
    have hsum_lim : Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, h_r (ω i).1 + ∫ y : ℝ, h_r y ∂gaussianReal 0 1)
        atTop (𝓝 (2 * ∫ y : ℝ, h_r y ∂gaussianReal 0 1)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, h_r (ω i).1)
          atTop (𝓝 (∫ y : ℝ, h_r y ∂gaussianReal 0 1)) := by
        simpa only [div_eq_inv_mul, H_r] using hω
      simpa only [two_mul] using h1.add tendsto_const_nhds
    filter_upwards [hsum_lim.eventually (gt_mem_nhds (by linarith :
      2 * ∫ y : ℝ, h_r y ∂gaussianReal 0 1 < δ / 2))] with n hn
    simpa [B0] using hn
  have hDG_bd : ∀ t ∈ Set.Icc r (1 / 10000), ∀ y : ℝ, |ceDG t y| ≤ 120 / r ^ 2 :=
    fun t ht y ↦ by
      have ht_ne : t ≠ 0 := by linarith [ht.1]
      have hsq : r ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hr_pos.le ht.1 2
      have hinv : (t ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hr_pos) hsq
      calc |ceDG t y| ≤ 120 * (t ^ 2)⁻¹ := abs_ceDG_le_inv_sq ht_ne y
        _ ≤ 120 * (r ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ = 120 / r ^ 2 := by ring
  have hDG_neg_bd : ∀ t ∈ Set.Icc (-1 / 10000) (-r), ∀ y : ℝ, |ceDG t y| ≤ 120 / r ^ 2 :=
    fun t ht y ↦ by
      have ht_ne : t ≠ 0 := by linarith [ht.2]
      have hsq : r ^ 2 ≤ t ^ 2 := by nlinarith [ht.2]
      have hinv : (t ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hr_pos) hsq
      calc |ceDG t y| ≤ 120 * (t ^ 2)⁻¹ := abs_ceDG_le_inv_sq ht_ne y
        _ ≤ 120 * (r ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ = 120 / r ^ 2 := by ring
  obtain ⟨Bpos, hBpos_tend, hBpos_good⟩ :=
    tendsto_unif_ceG_Icc hr_lt (by positivity) hDG_bd (half_pos hδ)
  obtain ⟨Bneg, hBneg_tend, hBneg_good⟩ :=
    tendsto_unif_ceG_Icc (by linarith : (-1 / 10000 : ℝ) < -r) (by positivity) hDG_neg_bd
      (half_pos hδ)
  let Z2 : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k ω ↦ (ω k).2
  obtain ⟨hZ2_indep, hZ2_ident, hZ20_law⟩ :=
    iid_proj_P0_inf (μ := gaussianReal 0 1) measurable_snd
      (by rw [P0_single_def, Measure.map_snd_prod]; simp)
  have hZ2_slln : ∀ᵐ ω ∂P0_inf,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (ω i).2) atTop (𝓝 0) := by
    have hid : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    have hs := ProbabilityTheory.strong_law_ae_real Z2 (hZ20_law.integrable_comp hid)
      (fun i j hij ↦ hZ2_indep hij) hZ2_ident
    have hm : ∫ ω, Z2 0 ω ∂P0_inf = 0 := by
      rw [show (∫ ω, Z2 0 ω ∂P0_inf) = ∫ z, z ∂(P0_inf.map (Z2 0)) from
        (integral_map (measurable_snd.comp (measurable_pi_apply 0)).aemeasurable
          aestronglyMeasurable_id).symm, hZ20_law.map_eq, integral_id_gaussianReal]
    simpa only [hm, div_eq_inv_mul, Z2] using hs
  have hZ2_op : Tendsto (fun n : ℕ ↦ P0_inf.real
      {ω : ℕ → ℝ × ℝ | δ / 2 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (ω i).2|}) atTop (𝓝 0) := by
    have hop := isLittleOP_sub_const_of_ae_tendsto (P := P0_inf)
      (fun n ↦ (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        measurable_snd.comp (measurable_pi_apply i))).aestronglyMeasurable) hZ2_slln
    simpa only [sub_zero, Real.norm_eq_abs, Function.comp_apply, Pi.mul_apply] using
      hop (δ / 2) (half_pos hδ)
  have hsum_tend : Tendsto (fun n : ℕ ↦
      P0_inf.real {ω | δ / 2 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (ω i).2|} +
        (P0_inf.real (B0 n) + (P0_inf.real (Bpos n) + P0_inf.real (Bneg n)))) atTop (𝓝 0) := by
    simpa only [add_zero] using hZ2_op.add (hB0_tend.add (hBpos_tend.add hBneg_tend))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_tend
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub : {ω : ℕ → ℝ × ℝ | ∃ θ : ℝ,
      δ ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ceScore θ (ω i) - cePsi θ|} ⊆
      {ω | δ / 2 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (ω i).2|} ∪
        (B0 n ∪ (Bpos n ∪ Bneg n)) := by
    rintro ω ⟨θ, hθ⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra! hgood
    obtain ⟨hz_lt, hω0, hωp, hωn⟩ := hgood
    have hscore_eq : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ceScore θ (ω i) - cePsi θ =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (ω i).2 +
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ceG θ (ω i).1 -
            ∫ y, ceG θ y ∂gaussianReal 0 1) := by
      simp_rw [ceScore_eq_add_ceG, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, cePsi_def]
      have hmul : (n : ℝ)⁻¹ * ((n : ℝ) * θ) = θ := by field_simp [hn_pos.ne']
      calc (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (ω i).2 - (n : ℝ) * θ +
              ∑ i ∈ Finset.range n, ceG θ (ω i).1) - (-θ + ∫ y, ceG θ y ∂gaussianReal 0 1)
          = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (ω i).2 - (n : ℝ)⁻¹ * ((n : ℝ) * θ) +
              (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ceG θ (ω i).1 + θ -
              ∫ y, ceG θ y ∂gaussianReal 0 1 := by ring
        _ = _ := by rw [hmul]; ring
    have hg_bd : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ceG θ (ω i).1 -
        ∫ y, ceG θ y ∂gaussianReal 0 1| ≤ δ / 2 := by
      by_cases hhi : 1 / 10000 ≤ |θ|
      · simp only [ceG_eq_zero_of_le_abs hhi, Finset.sum_const_zero, mul_zero, integral_zero,
          sub_zero, abs_zero]
        linarith
      · push Not at hhi
        by_cases hsmall : |θ| < r
        · have hpt : ∀ y : ℝ, |ceG θ y| ≤ h_r y := fun y ↦ by
            by_cases hy : y ∈ Set.Ioo 0 (3 * r ^ (3 / 2 : ℝ))
            · dsimp [h_r, h_seq, r]
              have hy' : y ∈ Set.Ioo 0 (3 * ((k + 10001 : ℝ)⁻¹) ^ (3 / 2 : ℝ)) := hy
              rw [Set.indicator_of_mem hy']
              exact abs_ceG_le_four_ceEnvY θ y
            · rw [ceG_eq_zero_of_notMem_Ioo_scale hr_pos hsmall.le hy, abs_zero]
              exact hh_r_nn y
          have hint_bd : |∫ y : ℝ, ceG θ y ∂gaussianReal 0 1| ≤
              ∫ y : ℝ, h_r y ∂gaussianReal 0 1 :=
            abs_integral_le_integral_abs.trans
              (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hh_r_int
                (Eventually.of_forall hpt))
          have hsum_bd : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ceG θ (ω i).1| ≤
              (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, h_r (ω i).1 := by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
            exact mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hpt _))
              (inv_nonneg.mpr hn_pos.le)
          have hB0_lt : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, h_r (ω i).1 +
              ∫ y : ℝ, h_r y ∂gaussianReal 0 1 < δ / 2 := by
            simpa [B0] using hω0
          exact ((abs_sub _ _).trans (add_le_add hsum_bd hint_bd)).trans hB0_lt.le
        · push Not at hsmall
          rcases le_or_gt 0 θ with h0 | h0
          · have hmem : θ ∈ Set.Icc r (1 / 10000) :=
              ⟨by rwa [abs_of_nonneg h0] at hsmall,
                by linarith [abs_of_nonneg h0]⟩
            exact hBpos_good n ω hωp θ hmem
          · have hmem : θ ∈ Set.Icc (-1 / 10000) (-r) :=
              ⟨by linarith [abs_of_neg h0], by linarith [abs_of_neg h0]⟩
            exact hBneg_good n ω hωn θ hmem
    have htri := (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hz_lt hg_bd)
    rw [← hscore_eq] at htri; linarith
  have h_un1 : P0_inf.real ({ω | δ / 2 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (ω i).2|} ∪
      (B0 n ∪ (Bpos n ∪ Bneg n))) ≤
      P0_inf.real {ω | δ / 2 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (ω i).2|} +
        P0_inf.real (B0 n ∪ (Bpos n ∪ Bneg n)) := measureReal_union_le _ _
  have h_un2 : P0_inf.real (B0 n ∪ (Bpos n ∪ Bneg n)) ≤
      P0_inf.real (B0 n) + P0_inf.real (Bpos n ∪ Bneg n) := measureReal_union_le _ _
  have h_un3 : P0_inf.real (Bpos n ∪ Bneg n) ≤
      P0_inf.real (Bpos n) + P0_inf.real (Bneg n) := measureReal_union_le _ _
  exact (measureReal_mono hsub).trans (by linarith)

/-- **Condition 3 on `EuclideanSpace ℝ (Fin 1)` globally on `Set.univ`**. -/
theorem tendsto_uniform_ceScore_sub_klDiv_vec (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P0_inf.real {ω : ℕ → ℝ × ℝ | ∃ θ ∈ (Set.univ :
        Set (EuclideanSpace ℝ (Fin 1))), δ ≤ ‖(n : ℝ)⁻¹ •
        gradient (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
          ∑ i ∈ Finset.range n, Real.log (pJoint (θ' 0) (ω i))) θ +
        gradient (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
          (klDiv (ceModel 0) (ceModel (θ' 0))).toReal) θ‖}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (tendsto_uniform_ceScore_sub_cePsi δ hδ)
  refine measureReal_mono ?_
  rintro ω ⟨θ, -, hθ⟩; refine ⟨θ 0, ?_⟩
  have hgrad_sum : gradient (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
      ∑ i ∈ Finset.range n, Real.log (pJoint (θ' 0) (ω i))) θ =
      WithLp.toLp 2 ![∑ i ∈ Finset.range n, ceScore (θ 0) (ω i)] := by
    have hhas : HasGradientAt (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
        ∑ i ∈ Finset.range n, Real.log (pJoint (θ' 0) (ω i)))
        (WithLp.toLp 2 ![∑ i ∈ Finset.range n, ceScore (θ 0) (ω i)]) θ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hd_sum : HasDerivAt (fun t : ℝ ↦ ∑ i ∈ Finset.range n, Real.log (pJoint t (ω i)))
          (∑ i ∈ Finset.range n, ceScore (θ 0) (ω i)) (θ 0) :=
        HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_log_pJoint (θ 0) (ω i)
      refine (hd_sum.hasFDerivAt.comp θ
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_fderiv ?_
      ext h; simp [PiLp.inner_apply]
    exact hhas.gradient
  have hkl : gradient (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
      (klDiv (ceModel 0) (ceModel (θ' 0))).toReal) θ = WithLp.toLp 2 ![-cePsi (θ 0)] :=
    (hasGradientAt_toReal_klDiv_ceModel_vec θ).gradient
  rw [hgrad_sum, hkl] at hθ
  have hnorm : ‖(n : ℝ)⁻¹ • (WithLp.toLp 2 ![∑ i ∈ Finset.range n, ceScore (θ 0) (ω i)] :
      EuclideanSpace ℝ (Fin 1)) + WithLp.toLp 2 ![-cePsi (θ 0)]‖ =
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ceScore (θ 0) (ω i) - cePsi (θ 0)| := by
    have heq : (n : ℝ)⁻¹ • (WithLp.toLp 2 ![∑ i ∈ Finset.range n, ceScore (θ 0) (ω i)] :
        EuclideanSpace ℝ (Fin 1)) + WithLp.toLp 2 ![-cePsi (θ 0)] =
        WithLp.toLp 2
          ![(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ceScore (θ 0) (ω i) - cePsi (θ 0)] := by
      ext i; fin_cases i; simp [sub_eq_add_neg]
    rw [heq, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  exact hnorm ▸ hθ

end Papers.arxiv_2507_17697
