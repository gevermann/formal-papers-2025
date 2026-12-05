module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nada Cvetković, Han Cheng Lie, "Upper and
   lower bounds for local Lipschitz stability of Bayesian posteriors", arXiv:2505.23541,
   https://arxiv.org/abs/2505.23541. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import PaperLib.InformationTheory.KullbackLeibler.AbsLogRatio
public import PaperLib.MeasureTheory.OptimalTransport.RubinsteinAttainment
public import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Preliminaries for Posterior Lipschitz Stability (`arXiv:2505.23541`)

Foundational scalar inequalities, Gibbs posterior Radon–Nikodym and log-likelihood ratio identities,
and total variation / Hellinger $L^p$-norm representations for Cvetković–Lie,
*Upper and lower bounds for local Lipschitz stability of Bayesian posteriors* (`arXiv:2505.23541`).

## Main declarations

* Scalar local Lipschitz bounds for `Real.log` and `Real.exp`
  (`\eqref{eq_Lipschitz_continuity_log_function}`,
  `\eqref{eq_Lipschitz_continuity_exp_function}`):
  `abs_log_sub_log_ge_and_le`, `abs_log_sub_log_eq_left_iff`, `abs_log_sub_log_eq_right_iff`,
  `abs_exp_sub_exp_ge_and_le`, `abs_exp_sub_exp_eq_left_iff`, `abs_exp_sub_exp_eq_right_iff`,
  `abs_exp_neg_sub_exp_neg_ge_and_le`.
* Gibbs posterior, evidence, and `L^p`/metric helpers (`\Cref{sec_notation}`):
  `gibbsPartition_pos_of_isProbabilityMeasure`, `integrable_exp_neg_of_isProbabilityMeasure`,
  `aemeasurable_of_isProbabilityMeasure_gibbsPosterior`, `gibbsPartition_pos_of_lt_measure_pos`,
  `neg_log_gibbsPartition_le_integral`, `gibbsPosterior_eq_withDensity`, `gibbsPosterior_ac_prior`,
  `prior_ac_gibbsPosterior`, `rnDeriv_gibbsPosterior_self`, `integral_gibbsPosterior_eq`,
  `llr_gibbsPosterior_gibbsPosterior`, `lpNorm_one_eq_integral_abs`,
  `lpNorm_two_sq_eq_integral_sq`, `lpNorm_two_eq_sqrt_integral_sq`, `lpNorm_top_eq_essSup_abs`,
  `half_tvDist_eq_integral_abs_sub_rnDeriv`, `hellingerDist_gibbsPosterior_eq_lpNorm`,
  `gibbsPosterior_support_eq`.

## Source correspondence

* `main.tex` (`arXiv:2505.23541`): Section 1.2 (`L245–296`).
-/

public section

namespace Papers.arxiv_2505_23541

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Local Lipschitz bounds for `log` and `exp` -/

section ScalarLogExp

private lemma abs_log_sub_log_bounds_of_lt {t s : ℝ} (ht : 0 < t) (hts : t < s) :
    (s - t) / s < |Real.log t - Real.log s| ∧ |Real.log t - Real.log s| < (s - t) / t := by
  have hs : 0 < s := ht.trans hts
  have hst_gt1 : 1 < s / t := (one_lt_div ht).mpr hts
  have hts_lt1 : t / s < 1 := (div_lt_one hs).mpr hts
  have hlog : |Real.log t - Real.log s| = Real.log (s / t) := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Real.log_lt_log ht hts)), Real.log_div hs.ne' ht.ne']
  have hup : Real.log (s / t) < s / t - 1 := by
    exact Real.log_lt_sub_one_of_pos (div_pos hs ht) hst_gt1.ne'
  have hlo : 1 - t / s < Real.log (s / t) := by
    have hinv : Real.log (s / t) = -Real.log (t / s) := by
      rw [← Real.log_inv, inv_div]
    have h1 := Real.log_lt_sub_one_of_pos (div_pos ht hs) hts_lt1.ne
    linarith
  rw [hlog]
  refine ⟨?_, ?_⟩
  · have heq : (s - t) / s = 1 - t / s := by field_simp [hs.ne']
    linarith
  · have heq : (s - t) / t = s / t - 1 := by field_simp [ht.ne']
    linarith

/-- For `s, t > 0`, `1 / (s ⊔ t) * |s - t| ≤ |log t - log s| ≤ 1 / (s ⊓ t) * |s - t|`. -/
theorem abs_log_sub_log_ge_and_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    1 / (s ⊔ t) * |s - t| ≤ |Real.log t - Real.log s| ∧
      |Real.log t - Real.log s| ≤ 1 / (s ⊓ t) * |s - t| := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · obtain ⟨hlo, hup⟩ := abs_log_sub_log_bounds_of_lt hs hst
    have hmax : s ⊔ t = t := max_eq_right hst.le
    have hmin : s ⊓ t = s := min_eq_left hst.le
    have habs : |s - t| = t - s := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hst)]
    rw [hmax, hmin, habs, one_div_mul_eq_div, one_div_mul_eq_div, abs_sub_comm (Real.log t)]
    exact ⟨hlo.le, hup.le⟩
  · simp
  · obtain ⟨hlo, hup⟩ := abs_log_sub_log_bounds_of_lt ht hts
    have hmax : s ⊔ t = s := max_eq_left hts.le
    have hmin : s ⊓ t = t := min_eq_right hts.le
    have habs : |s - t| = s - t := abs_of_pos (sub_pos.mpr hts)
    rw [hmax, hmin, habs, one_div_mul_eq_div, one_div_mul_eq_div]
    exact ⟨hlo.le, hup.le⟩

/-- Equality characterization in the lower local Lipschitz bound for `Real.log`. -/
theorem abs_log_sub_log_eq_left_iff {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    1 / (s ⊔ t) * |s - t| = |Real.log t - Real.log s| ↔ s = t := by
  constructor
  · intro h
    rcases lt_trichotomy s t with hst | heq | hts
    · obtain ⟨hlo, _⟩ := abs_log_sub_log_bounds_of_lt hs hst
      rw [max_eq_right hst.le, abs_sub_comm s t, abs_of_pos (sub_pos.mpr hst),
        one_div_mul_eq_div, abs_sub_comm (Real.log t)] at h
      linarith
    · exact heq
    · obtain ⟨hlo, _⟩ := abs_log_sub_log_bounds_of_lt ht hts
      rw [max_eq_left hts.le, abs_of_pos (sub_pos.mpr hts), one_div_mul_eq_div] at h
      linarith
  · rintro rfl; simp

/-- Equality characterization in the upper local Lipschitz bound for `Real.log`. -/
theorem abs_log_sub_log_eq_right_iff {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    |Real.log t - Real.log s| = 1 / (s ⊓ t) * |s - t| ↔ s = t := by
  constructor
  · intro h
    rcases lt_trichotomy s t with hst | heq | hts
    · obtain ⟨_, hup⟩ := abs_log_sub_log_bounds_of_lt hs hst
      rw [min_eq_left hst.le, abs_sub_comm s t, abs_of_pos (sub_pos.mpr hst),
        one_div_mul_eq_div, abs_sub_comm (Real.log t)] at h
      linarith
    · exact heq
    · obtain ⟨_, hup⟩ := abs_log_sub_log_bounds_of_lt ht hts
      rw [min_eq_right hts.le, abs_of_pos (sub_pos.mpr hts), one_div_mul_eq_div] at h
      linarith
  · rintro rfl; simp

/-- For `x, y : ℝ`,
`(exp x ⊓ exp y) * |x - y| ≤ |exp x - exp y| ≤ (exp x ⊔ exp y) * |x - y|`. -/
theorem abs_exp_sub_exp_ge_and_le (x y : ℝ) :
    (Real.exp x ⊓ Real.exp y) * |x - y| ≤ |Real.exp x - Real.exp y| ∧
      |Real.exp x - Real.exp y| ≤ (Real.exp x ⊔ Real.exp y) * |x - y| := by
  have hlog := abs_log_sub_log_ge_and_le (Real.exp_pos x) (Real.exp_pos y)
  simp only [Real.log_exp, abs_sub_comm y x] at hlog
  have hmax : 0 < Real.exp x ⊔ Real.exp y := lt_of_lt_of_le (Real.exp_pos x) (le_max_left _ _)
  have hmin : 0 < Real.exp x ⊓ Real.exp y := lt_min (Real.exp_pos x) (Real.exp_pos y)
  have h1 : (Real.exp x ⊓ Real.exp y) * |x - y| ≤ |Real.exp x - Real.exp y| := by
    have h2 := mul_le_mul_of_nonneg_left hlog.2 hmin.le
    rwa [← mul_assoc, mul_one_div_cancel hmin.ne', one_mul] at h2
  have h2 : |Real.exp x - Real.exp y| ≤ (Real.exp x ⊔ Real.exp y) * |x - y| := by
    have h3 := mul_le_mul_of_nonneg_left hlog.1 hmax.le
    rwa [← mul_assoc, mul_one_div_cancel hmax.ne', one_mul] at h3
  exact ⟨h1, h2⟩

/-- Negated-argument local Lipschitz bounds for `Real.exp` for unnormalized likelihoods. -/
theorem abs_exp_neg_sub_exp_neg_ge_and_le (x y : ℝ) :
    (Real.exp (-x) ⊓ Real.exp (-y)) * |x - y| ≤ |Real.exp (-x) - Real.exp (-y)| ∧
      |Real.exp (-x) - Real.exp (-y)| ≤ (Real.exp (-x) ⊔ Real.exp (-y)) * |x - y| := by
  have h := abs_exp_sub_exp_ge_and_le (-x) (-y)
  rwa [show |-x - -y| = |x - y| from by rw [← abs_neg]; congr 1; ring] at h

/-- Strict local Lipschitz bounds for `Real.exp` when `x ≠ y`. -/
theorem abs_exp_sub_exp_lt_and_gt_of_ne {x y : ℝ} (hxy : x ≠ y) :
    (Real.exp x ⊓ Real.exp y) * |x - y| < |Real.exp x - Real.exp y| ∧
      |Real.exp x - Real.exp y| < (Real.exp x ⊔ Real.exp y) * |x - y| := by
  have hne : Real.exp x ≠ Real.exp y := fun h ↦ hxy (Real.exp_injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨hlo, hup⟩ := abs_log_sub_log_bounds_of_lt (Real.exp_pos x) hlt
    rw [Real.log_exp, Real.log_exp] at hlo hup
    rw [min_eq_left hlt.le, max_eq_right hlt.le, abs_sub_comm (Real.exp x),
      abs_of_pos (sub_pos.mpr hlt)]
    exact ⟨(lt_div_iff₀' (Real.exp_pos x)).mp hup, (div_lt_iff₀' (Real.exp_pos y)).mp hlo⟩
  · obtain ⟨hlo, hup⟩ := abs_log_sub_log_bounds_of_lt (Real.exp_pos y) hgt
    rw [Real.log_exp, Real.log_exp, abs_sub_comm y x] at hlo hup
    rw [min_eq_right hgt.le, max_eq_left hgt.le, abs_of_pos (sub_pos.mpr hgt)]
    exact ⟨(lt_div_iff₀' (Real.exp_pos y)).mp hup, (div_lt_iff₀' (Real.exp_pos x)).mp hlo⟩

/-- Equality characterization in the lower local Lipschitz bound for `Real.exp`. -/
theorem abs_exp_sub_exp_eq_left_iff (x y : ℝ) :
    (Real.exp x ⊓ Real.exp y) * |x - y| = |Real.exp x - Real.exp y| ↔ x = y := by
  constructor
  · intro h
    by_contra hne
    exact (abs_exp_sub_exp_lt_and_gt_of_ne hne).1.ne h
  · rintro rfl; simp

/-- Equality characterization in the upper local Lipschitz bound for `Real.exp`. -/
theorem abs_exp_sub_exp_eq_right_iff (x y : ℝ) :
    |Real.exp x - Real.exp y| = (Real.exp x ⊔ Real.exp y) * |x - y| ↔ x = y := by
  constructor
  · intro h
    by_contra hne
    exact (abs_exp_sub_exp_lt_and_gt_of_ne hne).2.ne h
  · rintro rfl; simp

end ScalarLogExp

/-! ### Gibbs posterior API, Radon–Nikodym chains, and `L^p`/metric bridges -/

section GibbsCore

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Pointwise unfolding of `gibbsPosterior` into `withDensity` of
`ENNReal.ofReal ∘ gibbsDensity`. -/
theorem gibbsPosterior_eq_withDensity (μ : Measure Θ) (Φ : Θ → ℝ) :
    gibbsPosterior μ Φ = μ.withDensity (fun θ ↦ ENNReal.ofReal (gibbsDensity μ Φ θ)) := by
  rw [gibbsPosterior_def, weightedGibbsPosterior_def]
  congr 1; ext θ
  rw [← gibbsDensity_def]

/-- `gibbsDensity` is strictly positive everywhere whenever `0 < gibbsPartition μ Φ`. -/
theorem gibbsDensity_pos {μ : Measure Θ} {Φ : Θ → ℝ} (hZ : 0 < gibbsPartition μ Φ) (θ : Θ) :
    0 < gibbsDensity μ Φ θ := by
  rw [gibbsDensity_apply]
  exact mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)

/-- `gibbsDensity` is everywhere nonnegative. -/
theorem gibbsDensity_nonneg (μ : Measure Θ) (Φ : Θ → ℝ) (θ : Θ) :
    0 ≤ gibbsDensity μ Φ θ := by
  rw [gibbsDensity_apply]
  refine mul_nonneg (inv_nonneg.mpr ?_) (Real.exp_pos _).le
  rw [gibbsPartition_eq_integral]
  exact integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Whenever `gibbsPosterior μ Φ` is a probability measure, `gibbsPartition μ Φ` is strictly
positive. -/
theorem gibbsPartition_pos_of_isProbabilityMeasure {μ : Measure Θ} {Φ : Θ → ℝ}
    (hΦ_prob : IsProbabilityMeasure (gibbsPosterior μ Φ)) :
    0 < gibbsPartition μ Φ := by
  have hZ_nn : 0 ≤ gibbsPartition μ Φ := by
    rw [gibbsPartition_eq_integral]
    exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine lt_of_le_of_ne hZ_nn fun h0 ↦ ?_
  have huniv : gibbsPosterior μ Φ univ = 1 := hΦ_prob.measure_univ
  rw [gibbsPosterior_apply μ Φ MeasurableSet.univ] at huniv
  simp only [gibbsDensity_apply, ← h0, inv_zero, zero_mul, ENNReal.ofReal_zero,
    lintegral_zero] at huniv
  exact zero_ne_one huniv

/-- Whenever `gibbsPosterior μ Φ` is a probability measure, `exp (-Φ)` is `μ`-integrable. -/
theorem integrable_exp_neg_of_isProbabilityMeasure {μ : Measure Θ} {Φ : Θ → ℝ}
    (hΦ_prob : IsProbabilityMeasure (gibbsPosterior μ Φ)) :
    Integrable (fun θ ↦ Real.exp (-Φ θ)) μ := by
  have hZ := gibbsPartition_pos_of_isProbabilityMeasure hΦ_prob
  by_contra hnot
  rw [gibbsPartition_eq_integral, integral_undef hnot] at hZ
  exact lt_irrefl 0 hZ

/-- Whenever `gibbsPosterior μ Φ` is a probability measure, `Φ` is `μ`-a.e. measurable. -/
theorem aemeasurable_of_isProbabilityMeasure_gibbsPosterior {μ : Measure Θ} {Φ : Θ → ℝ}
    (hΦ_prob : IsProbabilityMeasure (gibbsPosterior μ Φ)) :
    AEMeasurable Φ μ := by
  have hint := integrable_exp_neg_of_isProbabilityMeasure hΦ_prob
  have hmeas : AEMeasurable (fun θ ↦ -Real.log (Real.exp (-Φ θ))) μ :=
    (Real.measurable_log.comp_aemeasurable hint.aestronglyMeasurable.aemeasurable).neg
  exact hmeas.congr (ae_of_all _ fun θ ↦ by simp)

/-- Whenever `gibbsPosterior μ Φ` is a probability measure, `Φ` is `μ`-a.e. strongly measurable. -/
theorem aestronglyMeasurable_of_isProbabilityMeasure_gibbsPosterior {μ : Measure Θ} {Φ : Θ → ℝ}
    (hΦ_prob : IsProbabilityMeasure (gibbsPosterior μ Φ)) :
    AEStronglyMeasurable Φ μ :=
  (aemeasurable_of_isProbabilityMeasure_gibbsPosterior hΦ_prob).aestronglyMeasurable

/-- Whenever `gibbsPosterior μ Φ` is a probability measure, `gibbsDensity μ Φ` is
`μ`-integrable with integral `1`. -/
theorem integrable_gibbsDensity_of_isProbabilityMeasure {μ : Measure Θ} {Φ : Θ → ℝ}
    (hΦ_prob : IsProbabilityMeasure (gibbsPosterior μ Φ)) :
    Integrable (gibbsDensity μ Φ) μ := by
  have hL := integrable_exp_neg_of_isProbabilityMeasure hΦ_prob
  have hEq : gibbsDensity μ Φ = fun θ ↦ (gibbsPartition μ Φ)⁻¹ * Real.exp (-Φ θ) := by
    ext θ; rw [gibbsDensity_apply]
  rw [hEq]
  exact hL.const_mul _

/-- Whenever `gibbsPosterior μ Φ` is a probability measure, `∫ gibbsDensity μ Φ ∂μ = 1`. -/
theorem integral_gibbsDensity_of_isProbabilityMeasure {μ : Measure Θ} {Φ : Θ → ℝ}
    (hΦ_prob : IsProbabilityMeasure (gibbsPosterior μ Φ)) :
    ∫ θ, gibbsDensity μ Φ θ ∂μ = 1 := by
  have hZ := gibbsPartition_pos_of_isProbabilityMeasure hΦ_prob
  have hEq : gibbsDensity μ Φ = fun θ ↦ (gibbsPartition μ Φ)⁻¹ * Real.exp (-Φ θ) := by
    ext θ; rw [gibbsDensity_apply]
  rw [hEq, integral_const_mul, ← gibbsPartition_eq_integral, inv_mul_cancel₀ hZ.ne']

/-- If `μ` is a probability measure and `0 ≤ᵐ[μ] Φ`, then `gibbsPartition μ Φ ≤ 1`. -/
theorem gibbsPartition_le_one_of_nonneg {μ : Measure Θ} [IsProbabilityMeasure μ] {Φ : Θ → ℝ}
    (hnn : 0 ≤ᵐ[μ] Φ) :
    gibbsPartition μ Φ ≤ 1 := by
  rw [gibbsPartition_eq_integral]
  by_cases hL : Integrable (fun θ ↦ Real.exp (-Φ θ)) μ
  · calc ∫ θ, Real.exp (-Φ θ) ∂μ ≤ ∫ _ : Θ, (1 : ℝ) ∂μ := by
          refine integral_mono_ae hL (integrable_const (1 : ℝ)) ?_
          filter_upwards [hnn] with θ hθ
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ)
      _ = 1 := by simp
  · rw [integral_undef hL]; exact zero_le_one

/-- For every `ε : ℝ` with `0 < μ {θ | Φ θ < ε}` and finite `μ` for which `exp (-Φ)` is
`μ`-integrable, `exp (-ε) * μ.real {θ | Φ θ < ε} < gibbsPartition μ Φ`. -/
theorem gibbsPartition_pos_of_lt_measure_pos {μ : Measure Θ} [IsFiniteMeasure μ] {Φ : Θ → ℝ}
    (hL : Integrable (fun θ ↦ Real.exp (-Φ θ)) μ) {ε : ℝ}
    (hpos : 0 < μ {θ | Φ θ < ε}) :
    Real.exp (-ε) * μ.real {θ | Φ θ < ε} < gibbsPartition μ Φ := by
  have hΦ_meas : AEMeasurable Φ μ := by
    have h : AEMeasurable (fun θ ↦ -Real.log (Real.exp (-Φ θ))) μ :=
      (Real.measurable_log.comp_aemeasurable hL.aestronglyMeasurable.aemeasurable).neg
    exact h.congr (ae_of_all _ fun θ ↦ by simp)
  let Φ' : Θ → ℝ := hΦ_meas.mk Φ
  let S : Set Θ := {θ | Φ' θ < ε}
  have hS : MeasurableSet S := measurableSet_lt hΦ_meas.measurable_mk measurable_const
  have hae_set : S =ᵐ[μ] ({θ | Φ θ < ε} : Set Θ) :=
    hΦ_meas.ae_eq_mk.mono fun θ hθ ↦ by
      dsimp only [S, Φ']; simp only [Set.mem_ofPred_eq]; exact iff_of_eq (congrArg (· < ε) hθ.symm)
  have hμS_pos : 0 < μ S := by rwa [measure_congr hae_set]
  have hL' : Integrable (fun θ ↦ Real.exp (-Φ' θ)) μ :=
    hL.congr (hΦ_meas.ae_eq_mk.mono fun θ hθ ↦ by dsimp [Φ']; rw [hθ])
  have hS_int : ∫ θ in S, (Real.exp (-Φ' θ) - Real.exp (-ε)) ∂μ > 0 := by
    have hint_diff : IntegrableOn (fun θ ↦ Real.exp (-Φ' θ) - Real.exp (-ε)) S μ :=
      hL'.integrableOn.sub (integrable_const _).integrableOn
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_diff).mpr ?_
    · filter_upwards [ae_restrict_mem hS] with θ hθ
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg (le_of_lt hθ)))
    · have hsub : S ⊆ Function.support (fun θ ↦ Real.exp (-Φ' θ) - Real.exp (-ε)) :=
        fun θ hθ ↦ sub_ne_zero.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hθ)).ne'
      exact hμS_pos.trans_le (measure_mono (Set.subset_inter hsub Subset.rfl))
  have hS_le : ∫ θ in S, Real.exp (-Φ' θ) ∂μ ≤ gibbsPartition μ Φ := by
    have h_eq : ∫ θ, Real.exp (-Φ θ) ∂μ = ∫ θ, Real.exp (-Φ' θ) ∂μ :=
      integral_congr_ae (hΦ_meas.ae_eq_mk.mono fun θ hθ ↦ by dsimp [Φ']; rw [hθ])
    rw [gibbsPartition_eq_integral, h_eq]
    exact setIntegral_le_integral hL' (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hμS_real : μ.real S = μ.real {θ | Φ θ < ε} := by
    simp only [measureReal_def, measure_congr hae_set]
  rw [integral_sub hL'.integrableOn (integrable_const _).integrableOn,
    setIntegral_const, smul_eq_mul, hμS_real] at hS_int
  linarith

/-- Under `0 < μ {θ | Φ θ < ε}` and `μ`-integrability of `exp (-Φ)` on a finite measure `μ`,
`0 < gibbsPartition μ Φ`. -/
theorem gibbsPartition_pos_of_exists_lt_measure_pos {μ : Measure Θ} [IsFiniteMeasure μ]
    {Φ : Θ → ℝ} (hL : Integrable (fun θ ↦ Real.exp (-Φ θ)) μ) {ε : ℝ}
    (hpos : 0 < μ {θ | Φ θ < ε}) :
    0 < gibbsPartition μ Φ := by
  have hlt := gibbsPartition_pos_of_lt_measure_pos hL hpos
  exact lt_of_le_of_lt (mul_nonneg (Real.exp_pos _).le measureReal_nonneg) hlt

/-- Jensen's inequality for the Gibbs partition function: for a probability measure `μ`, if `Φ`
and `exp (-Φ)` are `μ`-integrable, then `-Real.log (gibbsPartition μ Φ) ≤ ∫ θ, Φ θ ∂μ`. -/
theorem neg_log_gibbsPartition_le_integral {μ : Measure Θ} [IsProbabilityMeasure μ] {Φ : Θ → ℝ}
    (hΦ : Integrable Φ μ) (hL : Integrable (fun θ ↦ Real.exp (-Φ θ)) μ) :
    -Real.log (gibbsPartition μ Φ) ≤ ∫ θ, Φ θ ∂μ := by
  set m : ℝ := ∫ θ, Φ θ ∂μ
  have h_pt : ∀ θ, Real.exp (-m) * (1 - Φ θ + m) ≤ Real.exp (-Φ θ) := fun θ ↦ by
    have h1 := Real.add_one_le_exp (-(Φ θ) + m)
    have h2 : Real.exp (-m) * (1 - Φ θ + m) = Real.exp (-m) * (-(Φ θ) + m + 1) := by ring
    rw [h2]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; ring_nf
  have hint_lin : Integrable (fun θ ↦ Real.exp (-m) * (1 - Φ θ + m)) μ :=
    (((integrable_const (1 : ℝ)).sub hΦ).add (integrable_const m)).const_mul _
  have hmono : ∫ θ, Real.exp (-m) * (1 - Φ θ + m) ∂μ ≤ gibbsPartition μ Φ := by
    rw [gibbsPartition_eq_integral]
    exact integral_mono hint_lin hL h_pt
  have h1sub : ∫ θ, (1 - Φ θ) ∂μ = 1 - m := by
    rw [integral_sub (integrable_const (1 : ℝ)) hΦ, integral_const, probReal_univ, smul_eq_mul,
      mul_one]
  have hadd : ∫ θ, (1 - Φ θ + m) ∂μ = (∫ θ, (1 - Φ θ) ∂μ) + (∫ _ : Θ, m ∂μ) :=
    integral_add ((integrable_const (1 : ℝ)).sub hΦ) (integrable_const m)
  have hlhs : ∫ θ, Real.exp (-m) * (1 - Φ θ + m) ∂μ = Real.exp (-m) := by
    rw [integral_const_mul, hadd, h1sub, integral_const, probReal_univ, smul_eq_mul]
    ring
  rw [hlhs] at hmono
  have hlog := Real.log_le_log (Real.exp_pos (-m)) hmono
  rw [Real.log_exp] at hlog
  linarith

/-- If `gibbsPosterior μ Φ` has positive partition and `0 ≤ᵐ[μ] Φ`, then
`gibbsDensity μ Φ θ ≤ (gibbsPartition μ Φ)⁻¹` holds `μ`-almost everywhere. -/
theorem gibbsDensity_le_inv_gibbsPartition_of_nonneg {μ : Measure Θ} {Φ : Θ → ℝ}
    (hZ : 0 < gibbsPartition μ Φ) (hnn : 0 ≤ᵐ[μ] Φ) :
    ∀ᵐ θ ∂μ, gibbsDensity μ Φ θ ≤ (gibbsPartition μ Φ)⁻¹ := by
  filter_upwards [hnn] with θ hθ
  rw [gibbsDensity_apply]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hZ.le) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ))

/-- Two-sided `μ`-a.e. bounds on `gibbsDensity μ Φ` when `Φ ∈ L^∞_μ` and
`0 < gibbsPartition μ Φ`. -/
theorem gibbsDensity_mem_bounds_of_memLp_top {μ : Measure Θ} {Φ : Θ → ℝ}
    (hZ : 0 < gibbsPartition μ Φ) (hΦ : MemLp Φ ∞ μ) :
    ∀ᵐ θ ∂μ,
      Real.exp (-lpNorm Φ ∞ μ) / gibbsPartition μ Φ ≤ gibbsDensity μ Φ θ ∧
        gibbsDensity μ Φ θ ≤ Real.exp (lpNorm Φ ∞ μ) / gibbsPartition μ Φ := by
  have hae : ∀ᵐ θ ∂μ, |Φ θ| ≤ lpNorm Φ ∞ μ := by
    have h1 := ae_le_lpNorm_exponent_top hΦ
    filter_upwards [h1] with θ hθ
    simpa [Real.norm_eq_abs] using hθ
  filter_upwards [hae] with θ hθ
  obtain ⟨hle1, hle2⟩ := abs_le.mp hθ
  rw [gibbsDensity_apply, div_eq_inv_mul, div_eq_inv_mul]
  exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hle2)) (inv_nonneg.mpr hZ.le),
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (inv_nonneg.mpr hZ.le)⟩

/-- Pointwise formula `Real.log (gibbsDensity μ Φ θ) = -Φ θ - Real.log (gibbsPartition μ Φ)`. -/
theorem log_gibbsDensity_eq {μ : Measure Θ} {Φ : Θ → ℝ} (hZ : 0 < gibbsPartition μ Φ) (θ : Θ) :
    Real.log (gibbsDensity μ Φ θ) = -Φ θ - Real.log (gibbsPartition μ Φ) := by
  rw [gibbsDensity_apply, Real.log_mul (inv_ne_zero hZ.ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_exp]
  ring

/-- The Gibbs posterior is absolutely continuous with respect to the prior. -/
theorem gibbsPosterior_ac_prior (μ : Measure Θ) (Φ : Θ → ℝ) :
    gibbsPosterior μ Φ ≪ μ := by
  rw [gibbsPosterior_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

/-- The prior is absolutely continuous with respect to the Gibbs posterior whenever
`gibbsPosterior μ Φ` is a probability measure. -/
theorem prior_ac_gibbsPosterior {μ : Measure Θ} {Φ : Θ → ℝ}
    (hΦ_prob : IsProbabilityMeasure (gibbsPosterior μ Φ)) :
    μ ≪ gibbsPosterior μ Φ := by
  have hZ := gibbsPartition_pos_of_isProbabilityMeasure hΦ_prob
  have hL := integrable_gibbsDensity_of_isProbabilityMeasure hΦ_prob
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
  rw [gibbsPosterior_eq_withDensity, withDensity_apply _ hs] at hzero
  have hae_s : ∀ᵐ θ ∂(μ.restrict s), ENNReal.ofReal (gibbsDensity μ Φ θ) = 0 :=
    (lintegral_eq_zero_iff' hL.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict).mp hzero
  have hpos_all : ∀ θ, ENNReal.ofReal (gibbsDensity μ Φ θ) ≠ 0 := fun θ ↦
    ENNReal.ofReal_ne_zero_iff.mpr (gibbsDensity_pos hZ θ)
  have hfalse : ∀ᵐ θ ∂(μ.restrict s), False := hae_s.mono fun θ hθ ↦ hpos_all θ hθ
  simpa [ae_iff, Measure.restrict_apply MeasurableSet.univ] using hfalse

/-- Radon–Nikodym derivative of `gibbsPosterior μ Φ` with respect to `μ`. -/
theorem rnDeriv_gibbsPosterior_self {μ : Measure Θ} [SigmaFinite μ] {Φ : Θ → ℝ}
    (hΦ_prob : IsProbabilityMeasure (gibbsPosterior μ Φ)) :
    (gibbsPosterior μ Φ).rnDeriv μ =ᵐ[μ]
      fun θ ↦ ENNReal.ofReal (gibbsDensity μ Φ θ) := by
  rw [gibbsPosterior_eq_withDensity]
  have hmeas : AEMeasurable (fun θ ↦ ENNReal.ofReal (gibbsDensity μ Φ θ)) μ :=
    (integrable_gibbsDensity_of_isProbabilityMeasure hΦ_prob).aestronglyMeasurable.aemeasurable
      |>.ennreal_ofReal
  exact Measure.rnDeriv_withDensity₀ μ hmeas

/-- Real-valued Radon–Nikodym derivative of `gibbsPosterior μ Φ` with respect to `μ`. -/
theorem toReal_rnDeriv_gibbsPosterior_self {μ : Measure Θ} [SigmaFinite μ] {Φ : Θ → ℝ}
    (hΦ_prob : IsProbabilityMeasure (gibbsPosterior μ Φ)) :
    (fun θ ↦ ((gibbsPosterior μ Φ).rnDeriv μ θ).toReal) =ᵐ[μ] gibbsDensity μ Φ := by
  filter_upwards [rnDeriv_gibbsPosterior_self hΦ_prob] with θ hθ
  rw [hθ, ENNReal.toReal_ofReal (gibbsDensity_nonneg μ Φ θ)]

/-- Bochner integrability equivalence against `gibbsPosterior μ Φ`. -/
theorem integrable_gibbsPosterior_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Θ} {Φ : Θ → ℝ} (hΦ_prob : IsProbabilityMeasure (gibbsPosterior μ Φ))
    (f : Θ → F) :
    Integrable f (gibbsPosterior μ Φ) ↔ Integrable (fun θ ↦ gibbsDensity μ Φ θ • f θ) μ := by
  have hd_meas : AEMeasurable (fun θ ↦ ENNReal.ofReal (gibbsDensity μ Φ θ)) μ :=
    (integrable_gibbsDensity_of_isProbabilityMeasure hΦ_prob).aestronglyMeasurable
      |>.aemeasurable.ennreal_ofReal
  have hd_lt : ∀ᵐ θ ∂μ, ENNReal.ofReal (gibbsDensity μ Φ θ) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [gibbsPosterior_eq_withDensity,
    integrable_withDensity_iff_integrable_smul₀' hd_meas hd_lt]
  refine integrable_congr (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gibbsDensity_nonneg μ Φ θ)]

/-- Bochner integral identity against `gibbsPosterior μ Φ`. -/
theorem integral_gibbsPosterior_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Θ} {Φ : Θ → ℝ} (hΦ_prob : IsProbabilityMeasure (gibbsPosterior μ Φ))
    (f : Θ → F) :
    ∫ θ, f θ ∂(gibbsPosterior μ Φ) = ∫ θ, gibbsDensity μ Φ θ • f θ ∂μ := by
  have hd_meas : AEMeasurable (fun θ ↦ ENNReal.ofReal (gibbsDensity μ Φ θ)) μ :=
    (integrable_gibbsDensity_of_isProbabilityMeasure hΦ_prob).aestronglyMeasurable
      |>.aemeasurable.ennreal_ofReal
  have hd_lt : ∀ᵐ θ ∂μ, ENNReal.ofReal (gibbsDensity μ Φ θ) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [gibbsPosterior_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul₀ hd_meas hd_lt]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gibbsDensity_nonneg μ Φ θ)]

/-- Radon–Nikodym derivative of `gibbsPosterior μ Φ` with respect to any `σ`-finite dominating
measure `ν` (`μ ≪ ν`). -/
theorem toReal_rnDeriv_gibbsPosterior_of_ac {μ ν : Measure Θ} [SigmaFinite ν]
    [IsFiniteMeasure μ] {Φ : Θ → ℝ} (hμν : μ ≪ ν)
    (hΦ_prob : IsProbabilityMeasure (gibbsPosterior μ Φ)) :
    (fun θ ↦ ((gibbsPosterior μ Φ).rnDeriv ν θ).toReal) =ᵐ[ν]
      fun θ ↦ gibbsDensity μ Φ θ * (μ.rnDeriv ν θ).toReal := by
  let _ := hΦ_prob
  have hchain := Measure.rnDeriv_mul_rnDeriv (μ := gibbsPosterior μ Φ) (ν := μ) (κ := ν)
    (gibbsPosterior_ac_prior μ Φ)
  have hrn_self := rnDeriv_gibbsPosterior_self (μ := μ) (Φ := Φ) hΦ_prob
  obtain ⟨E, hsub, hE_meas, hE_null⟩ := exists_measurable_superset_of_null hrn_self
  have h_ae_E : ∀ᵐ θ ∂ν, θ ∈ E → μ.rnDeriv ν θ = 0 := by
    rw [← ae_restrict_iff' hE_meas]
    exact (lintegral_eq_zero_iff (μ.measurable_rnDeriv ν)).mp
      (by rw [Measure.setLIntegral_rnDeriv' hμν hE_meas, hE_null])
  filter_upwards [hchain, h_ae_E] with θ hc hE
  rw [← hc, Pi.mul_apply, ENNReal.toReal_mul]
  by_cases hθE : θ ∈ E
  · simp [hE hθE]
  · have h_eq : (gibbsPosterior μ Φ).rnDeriv μ θ = ENNReal.ofReal (gibbsDensity μ Φ θ) :=
      not_not.mp fun hne ↦ hθE (hsub hne)
    rw [h_eq, ENNReal.toReal_ofReal (gibbsDensity_nonneg μ Φ θ)]

/-- Absolute continuity between two Gibbs posteriors under `μ₁ ≪ μ₂`. -/
theorem gibbsPosterior_ac_gibbsPosterior {μ₁ μ₂ : Measure Θ} {Φ₁ Φ₂ : Θ → ℝ}
    (hμ : μ₁ ≪ μ₂) (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ₂)) :
    gibbsPosterior μ₁ Φ₁ ≪ gibbsPosterior μ₂ Φ₂ :=
  ((gibbsPosterior_ac_prior μ₁ Φ₁).trans hμ).trans (prior_ac_gibbsPosterior hΦ₂_prob)

/-- Exact chain-rule identity for `llr (gibbsPosterior μ₁ Φ₁) (gibbsPosterior μ₂ Φ₂)`. -/
theorem llr_gibbsPosterior_gibbsPosterior {μ₁ μ₂ : Measure Θ} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] {Φ₁ Φ₂ : Θ → ℝ} (hμ : μ₁ ≪ μ₂)
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ₁ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ₂)) :
    llr (gibbsPosterior μ₁ Φ₁) (gibbsPosterior μ₂ Φ₂) =ᵐ[gibbsPosterior μ₁ Φ₁]
      fun θ ↦ -Φ₁ θ - Real.log (gibbsPartition μ₁ Φ₁) + llr μ₁ μ₂ θ + Φ₂ θ +
        Real.log (gibbsPartition μ₂ Φ₂) := by
  let _ := hΦ₁_prob
  let _ := hΦ₂_prob
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  have h1 := gibbsPosterior_ac_prior μ₁ Φ₁
  have h2 := prior_ac_gibbsPosterior hΦ₂_prob
  have h12 : gibbsPosterior μ₁ Φ₁ ≪ μ₂ := h1.trans hμ
  have h123 : gibbsPosterior μ₁ Φ₁ ≪ gibbsPosterior μ₂ Φ₂ := h12.trans h2
  have hc1 := TauCeti.llr_add_llr h12 h123
  have hc2 := TauCeti.llr_add_llr h1 h12
  have hllr_self1 : llr (gibbsPosterior μ₁ Φ₁) μ₁ =ᵐ[μ₁]
      fun θ ↦ -Φ₁ θ - Real.log (gibbsPartition μ₁ Φ₁) := by
    filter_upwards [rnDeriv_gibbsPosterior_self hΦ₁_prob] with θ hθ
    rw [llr_def]; dsimp only
    rw [hθ, ENNReal.toReal_ofReal (gibbsDensity_nonneg μ₁ Φ₁ θ), log_gibbsDensity_eq hZ₁ θ]
  have hllr_self2 : llr (gibbsPosterior μ₂ Φ₂) μ₂ =ᵐ[μ₂]
      fun θ ↦ -Φ₂ θ - Real.log (gibbsPartition μ₂ Φ₂) := by
    filter_upwards [rnDeriv_gibbsPosterior_self hΦ₂_prob] with θ hθ
    rw [llr_def]; dsimp only
    rw [hθ, ENNReal.toReal_ofReal (gibbsDensity_nonneg μ₂ Φ₂ θ), log_gibbsDensity_eq hZ₂ θ]
  have hllr_inv2 : llr μ₂ (gibbsPosterior μ₂ Φ₂) =ᵐ[μ₂]
      fun θ ↦ Φ₂ θ + Real.log (gibbsPartition μ₂ Φ₂) := by
    have hc3 := TauCeti.llr_add_llr h2 Measure.AbsolutelyContinuous.rfl
    have hself : llr μ₂ μ₂ =ᵐ[μ₂] 0 := by
      filter_upwards [Measure.rnDeriv_self μ₂] with θ hθ; simp [llr_def, hθ]
    filter_upwards [hc3, hllr_self2, hself] with θ h3 h2eq hs
    have hsum : llr μ₂ (gibbsPosterior μ₂ Φ₂) θ + llr (gibbsPosterior μ₂ Φ₂) μ₂ θ = 0 := by
      simpa only [Pi.add_apply, Pi.zero_apply, hs] using h3
    linarith
  filter_upwards [hc1, hc2, h1.ae_le hllr_self1, h12.ae_le hllr_inv2] with θ h1eq h2eq ha hb
  have e1 : llr (gibbsPosterior μ₁ Φ₁) μ₂ θ + llr μ₂ (gibbsPosterior μ₂ Φ₂) θ =
      llr (gibbsPosterior μ₁ Φ₁) (gibbsPosterior μ₂ Φ₂) θ := h1eq
  have e2 : llr (gibbsPosterior μ₁ Φ₁) μ₁ θ + llr μ₁ μ₂ θ =
      llr (gibbsPosterior μ₁ Φ₁) μ₂ θ := h2eq
  linarith

/-- Support of `gibbsPosterior μ Φ` equals the support of the prior `μ` on any topological space. -/
theorem gibbsPosterior_support_eq [TopologicalSpace Θ] (μ : Measure Θ) {Φ : Θ → ℝ}
    (hΦ_prob : IsProbabilityMeasure (gibbsPosterior μ Φ)) :
    (gibbsPosterior μ Φ).support = μ.support := by
  have h1 := gibbsPosterior_ac_prior μ Φ
  have h2 := prior_ac_gibbsPosterior hΦ_prob
  ext θ
  simp only [Measure.mem_support_iff_forall]
  constructor <;> intro h U hU
  · exact pos_iff_ne_zero.mpr fun h0 ↦ (h U hU).ne' (h1 h0)
  · exact pos_iff_ne_zero.mpr fun h0 ↦ (h U hU).ne' (h2 h0)

end GibbsCore

/-! ### Total variation, Hellinger, and `L^p` norm bridges -/

section MetricAndLpBridges

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Radon–Nikodym `L^1` representation of half the total variation distance:
`(1 / 2 : ℝ) * tvDist μ₁ μ₂ =`
`(1 / 2 : ℝ) * ∫ θ, |(μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal| ∂ν`. -/
theorem half_tvDist_eq_integral_abs_sub_rnDeriv {μ₁ μ₂ ν : Measure Θ} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] [SigmaFinite ν] (h₁ : μ₁ ≪ ν) (h₂ : μ₂ ≪ ν) :
    (1 / 2 : ℝ) * tvDist μ₁ μ₂ =
      (1 / 2 : ℝ) * ∫ θ, |(μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal| ∂ν := by
  congr 1
  set s := {x | μ₁.rnDeriv ν x ≤ μ₂.rnDeriv ν x}
  have hs : MeasurableSet s := measurableSet_le (μ₁.measurable_rnDeriv ν) (μ₂.measurable_rnDeriv ν)
  have h_hahn : IsHahnDecomposition μ₁ μ₂ s := by
    refine ⟨hs, Measure.le_iff.mpr fun t ht ↦ ?_, Measure.le_iff.mpr fun t ht ↦ ?_⟩
    · rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        ← Measure.setLIntegral_rnDeriv' h₁ (ht.inter hs),
        ← Measure.setLIntegral_rnDeriv' h₂ (ht.inter hs)]
      exact setLIntegral_mono (μ₂.measurable_rnDeriv ν) fun x hx ↦ hx.2
    · rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        ← Measure.setLIntegral_rnDeriv' h₂ (ht.inter hs.compl),
        ← Measure.setLIntegral_rnDeriv' h₁ (ht.inter hs.compl)]
      exact setLIntegral_mono (μ₁.measurable_rnDeriv ν) fun x hx ↦ le_of_not_ge hx.2
  have h1_int : Integrable (fun x ↦ (μ₁.rnDeriv ν x).toReal) ν := Measure.integrable_toReal_rnDeriv
  have h2_int : Integrable (fun x ↦ (μ₂.rnDeriv ν x).toReal) ν := Measure.integrable_toReal_rnDeriv
  rw [h_hahn.tvDist_eq, ← Measure.setIntegral_toReal_rnDeriv h₂ s,
    ← Measure.setIntegral_toReal_rnDeriv h₁ s, ← Measure.setIntegral_toReal_rnDeriv h₁ sᶜ,
    ← Measure.setIntegral_toReal_rnDeriv h₂ sᶜ,
    ← integral_sub h2_int.integrableOn h1_int.integrableOn,
    ← integral_sub h1_int.integrableOn h2_int.integrableOn]
  have hs_eq : ∫ x in s, ((μ₂.rnDeriv ν x).toReal - (μ₁.rnDeriv ν x).toReal) ∂ν =
      ∫ x in s, |(μ₁.rnDeriv ν x).toReal - (μ₂.rnDeriv ν x).toReal| ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae (μ₂.rnDeriv_ne_top ν)] with x hxs h2top
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono h2top hxs))]
  have hsc_eq : ∫ x in sᶜ, ((μ₁.rnDeriv ν x).toReal - (μ₂.rnDeriv ν x).toReal) ∂ν =
      ∫ x in sᶜ, |(μ₁.rnDeriv ν x).toReal - (μ₂.rnDeriv ν x).toReal| ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hs.compl,
      ae_restrict_of_ae (μ₁.rnDeriv_ne_top ν)] with x hxsc h1top
    rw [abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono h1top (le_of_not_ge hxsc)))]
  rw [hs_eq, hsc_eq]
  exact integral_add_compl hs (h1_int.sub h2_int).abs

/-- `lpNorm · 1` equals `∫ |f| ∂μ` whenever `f` is `μ`-integrable. -/
theorem lpNorm_one_eq_integral_abs {f : Θ → ℝ} {μ : Measure Θ} (hf : Integrable f μ) :
    lpNorm f 1 μ = ∫ θ, |f θ| ∂μ := by
  rw [lpNorm_one_eq_integral_norm hf.aestronglyMeasurable]
  simp only [Real.norm_eq_abs]

/-- `lpNorm f 2 μ ^ 2 = ∫ (f θ) ^ 2 ∂μ` whenever `MemLp f 2 μ`. -/
theorem lpNorm_two_sq_eq_integral_sq {f : Θ → ℝ} {μ : Measure Θ} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ ^ 2 = ∫ θ, (f θ) ^ 2 ∂μ := by
  have h := lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable
  rw [ENNReal.toReal_ofNat] at h
  have hsq : lpNorm f 2 μ ^ (2 : ℝ) = (∫ θ, ‖f θ‖ ^ (2 : ℝ) ∂μ) := by
    rw [h, ← Real.rpow_mul (by positivity)]
    norm_num
  simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hsq

/-- `lpNorm f 2 μ = √(∫ (f θ) ^ 2 ∂μ)` whenever `MemLp f 2 μ`. -/
theorem lpNorm_two_eq_sqrt_integral_sq {f : Θ → ℝ} {μ : Measure Θ} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ = √(∫ θ, (f θ) ^ 2 ∂μ) := by
  rw [← lpNorm_two_sq_eq_integral_sq hf, Real.sqrt_sq lpNorm_nonneg]

/-- `lpNorm f ∞ μ = essSup (fun θ ↦ |f θ|) μ` whenever `MemLp f ∞ μ`. -/
theorem lpNorm_top_eq_essSup_abs {f : Θ → ℝ} {μ : Measure Θ} (hf : MemLp f ∞ μ) :
    lpNorm f ∞ μ = essSup (fun θ ↦ |f θ|) μ := by
  rw [lpNorm_exponent_top_eq_essSup hf]
  simp only [Real.norm_eq_abs]

/-- Total variation between two Gibbs posteriors on the same prior as `lpNorm` of density
difference. -/
theorem half_tvDist_gibbsPosterior_eq_lpNorm {μ : Measure Θ} [IsFiniteMeasure μ] {Φ₁ Φ₂ : Θ → ℝ}
    (h₁ : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (h₂ : IsProbabilityMeasure (gibbsPosterior μ Φ₂)) :
    (1 / 2 : ℝ) * tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) =
      (1 / 2 : ℝ) * lpNorm (fun θ ↦ gibbsDensity μ Φ₁ θ - gibbsDensity μ Φ₂ θ) 1 μ := by
  let _ := h₁; let _ := h₂
  have hd1 := integrable_gibbsDensity_of_isProbabilityMeasure h₁
  have hd2 := integrable_gibbsDensity_of_isProbabilityMeasure h₂
  have hnorm : lpNorm (fun θ ↦ gibbsDensity μ Φ₁ θ - gibbsDensity μ Φ₂ θ) 1 μ =
      ∫ θ, |gibbsDensity μ Φ₁ θ - gibbsDensity μ Φ₂ θ| ∂μ :=
    lpNorm_one_eq_integral_abs (hd1.sub hd2)
  rw [half_tvDist_eq_integral_abs_sub_rnDeriv (gibbsPosterior_ac_prior μ Φ₁)
      (gibbsPosterior_ac_prior μ Φ₂), hnorm]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [toReal_rnDeriv_gibbsPosterior_self h₁,
    toReal_rnDeriv_gibbsPosterior_self h₂] with θ ha hb
  rw [ha, hb]

/-- Total variation between two Gibbs posteriors with different priors over a common `σ`-finite
dominating measure `ν`. -/
theorem half_tvDist_gibbsPosterior_prior_eq_integral {μ₁ μ₂ ν : Measure Θ} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] [SigmaFinite ν] (h₁ : μ₁ ≪ ν) (h₂ : μ₂ ≪ ν) {Φ : Θ → ℝ}
    (hΦ₁ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ)) :
    (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) =
      (1 / 2 : ℝ) * ∫ θ, |gibbsDensity μ₁ Φ θ * (μ₁.rnDeriv ν θ).toReal -
        gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv ν θ).toReal| ∂ν := by
  let _ := hΦ₁; let _ := hΦ₂
  rw [half_tvDist_eq_integral_abs_sub_rnDeriv ((gibbsPosterior_ac_prior μ₁ Φ).trans h₁)
      ((gibbsPosterior_ac_prior μ₂ Φ).trans h₂)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [toReal_rnDeriv_gibbsPosterior_of_ac h₁ hΦ₁,
    toReal_rnDeriv_gibbsPosterior_of_ac h₂ hΦ₂] with θ ha hb
  rw [ha, hb]

/-- Hellinger distance between two Gibbs posteriors on the same prior as `L²(μ)` norm. -/
theorem hellingerDist_gibbsPosterior_eq_lpNorm {μ : Measure Θ} [IsFiniteMeasure μ] {Φ₁ Φ₂ : Θ → ℝ}
    (h₁ : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (h₂ : IsProbabilityMeasure (gibbsPosterior μ Φ₂)) :
    hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) =
      lpNorm (fun θ ↦ √(gibbsDensity μ Φ₁ θ) - √(gibbsDensity μ Φ₂ θ)) 2 μ := by
  let _ := h₁; let _ := h₂
  have hd1 := integrable_gibbsDensity_of_isProbabilityMeasure h₁
  have hd2 := integrable_gibbsDensity_of_isProbabilityMeasure h₂
  have hsq : hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) =
      √(∫ θ, (√(gibbsDensity μ Φ₁ θ) - √(gibbsDensity μ Φ₂ θ)) ^ 2 ∂μ) := by
    rw [gibbsPosterior_eq_withDensity μ Φ₁, gibbsPosterior_eq_withDensity μ Φ₂,
      hellingerDist_withDensity_ofReal hd1.aestronglyMeasurable.aemeasurable
        hd2.aestronglyMeasurable.aemeasurable
        (ae_of_all _ (gibbsDensity_nonneg μ Φ₁)) (ae_of_all _ (gibbsDensity_nonneg μ Φ₂)),
      densityHellingerSq_def]
    congr 1; ring
  have hmem : MemLp (fun θ ↦ √(gibbsDensity μ Φ₁ θ) - √(gibbsDensity μ Φ₂ θ)) 2 μ := by
    refine (memLp_two_iff_integrable_sq
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hd1.aestronglyMeasurable).sub
        (Real.continuous_sqrt.comp_aestronglyMeasurable hd2.aestronglyMeasurable))).mpr ?_
    refine (hd1.add hd2).mono' ?_ (ae_of_all _ fun θ ↦ ?_)
    · exact ((Real.continuous_sqrt.comp_aestronglyMeasurable hd1.aestronglyMeasurable).sub
        (Real.continuous_sqrt.comp_aestronglyMeasurable hd2.aestronglyMeasurable)).pow 2
    · rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply, Pi.sub_apply, sub_sq,
        Real.sq_sqrt (gibbsDensity_nonneg μ Φ₁ θ), Real.sq_sqrt (gibbsDensity_nonneg μ Φ₂ θ)]
      linarith [mul_nonneg (Real.sqrt_nonneg (gibbsDensity μ Φ₁ θ))
        (Real.sqrt_nonneg (gibbsDensity μ Φ₂ θ))]
  rw [hsq, lpNorm_two_eq_sqrt_integral_sq hmem]

/-- Hellinger distance between `gibbsPosterior μ₁ Φ` and `gibbsPosterior μ₂ Φ` over a common
`σ`-finite dominating measure `ν`. -/
theorem hellingerDist_gibbsPosterior_prior_eq_lpNorm {μ₁ μ₂ ν : Measure Θ} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] [SigmaFinite ν] (h₁ : μ₁ ≪ ν) (h₂ : μ₂ ≪ ν) {Φ : Θ → ℝ}
    (hΦ₁ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ)) :
    hellingerDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) =
      lpNorm (fun θ ↦ √(gibbsDensity μ₁ Φ θ * (μ₁.rnDeriv ν θ).toReal) -
        √(gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv ν θ).toReal)) 2 ν := by
  let _ := hΦ₁; let _ := hΦ₂
  have hsq_eq : hellingerSq (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) =
      ∫ θ, (√(gibbsDensity μ₁ Φ θ * (μ₁.rnDeriv ν θ).toReal) -
        √(gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv ν θ).toReal)) ^ 2 ∂ν := by
    rw [hellingerSq_eq_integral_of_ac ((gibbsPosterior_ac_prior μ₁ Φ).trans h₁)
      ((gibbsPosterior_ac_prior μ₂ Φ).trans h₂)]
    refine integral_congr_ae ?_
    filter_upwards [toReal_rnDeriv_gibbsPosterior_of_ac h₁ hΦ₁,
      toReal_rnDeriv_gibbsPosterior_of_ac h₂ hΦ₂] with θ ha hb
    rw [ha, hb]
  have hr1 : Integrable (fun θ ↦ ((gibbsPosterior μ₁ Φ).rnDeriv ν θ).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have hr2 : Integrable (fun θ ↦ ((gibbsPosterior μ₂ Φ).rnDeriv ν θ).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have hi1 : Integrable (fun θ ↦ gibbsDensity μ₁ Φ θ * (μ₁.rnDeriv ν θ).toReal) ν :=
    hr1.congr (toReal_rnDeriv_gibbsPosterior_of_ac h₁ hΦ₁)
  have hi2 : Integrable (fun θ ↦ gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv ν θ).toReal) ν :=
    hr2.congr (toReal_rnDeriv_gibbsPosterior_of_ac h₂ hΦ₂)
  have hmem : MemLp (fun θ ↦ √(gibbsDensity μ₁ Φ θ * (μ₁.rnDeriv ν θ).toReal) -
      √(gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv ν θ).toReal)) 2 ν := by
    refine (memLp_two_iff_integrable_sq
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hi1.aestronglyMeasurable).sub
        (Real.continuous_sqrt.comp_aestronglyMeasurable hi2.aestronglyMeasurable))).mpr ?_
    refine (hi1.add hi2).mono' ?_ (ae_of_all _ fun θ ↦ ?_)
    · exact ((Real.continuous_sqrt.comp_aestronglyMeasurable hi1.aestronglyMeasurable).sub
        (Real.continuous_sqrt.comp_aestronglyMeasurable hi2.aestronglyMeasurable)).pow 2
    · have hnn1 : 0 ≤ gibbsDensity μ₁ Φ θ * (μ₁.rnDeriv ν θ).toReal :=
        mul_nonneg (gibbsDensity_nonneg μ₁ Φ θ) ENNReal.toReal_nonneg
      have hnn2 : 0 ≤ gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv ν θ).toReal :=
        mul_nonneg (gibbsDensity_nonneg μ₂ Φ θ) ENNReal.toReal_nonneg
      rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply, Pi.sub_apply, sub_sq, Real.sq_sqrt hnn1,
        Real.sq_sqrt hnn2]
      linarith [mul_nonneg (Real.sqrt_nonneg (gibbsDensity μ₁ Φ θ * (μ₁.rnDeriv ν θ).toReal))
        (Real.sqrt_nonneg (gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv ν θ).toReal))]
  rw [hellingerDist_def, hsq_eq, lpNorm_two_eq_sqrt_integral_sq hmem]

/-- When `0 ≤ᵐ[μ] Φ` and `gibbsPosterior μ Φ` is a probability measure, `gibbsPosterior μ Φ`
inherits `TauCeti.HasFiniteMoment p` from `μ`. -/
theorem hasFiniteMoment_gibbsPosterior_of_nonneg [PseudoMetricSpace Θ]
    {μ : Measure Θ} {Φ : Θ → ℝ} {p : ℝ≥0∞} (hμ : TauCeti.HasFiniteMoment p μ)
    (hnn : 0 ≤ᵐ[μ] Φ) (hΦ_prob : IsProbabilityMeasure (gibbsPosterior μ Φ)) :
    TauCeti.HasFiniteMoment p (gibbsPosterior μ Φ) := by
  have hZ := gibbsPartition_pos_of_isProbabilityMeasure hΦ_prob
  obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.1 hμ
  refine TauCeti.hasFiniteMoment_def.2 ⟨x₀, ?_⟩
  have hle : gibbsPosterior μ Φ ≤ ENNReal.ofReal (gibbsPartition μ Φ)⁻¹ • μ := by
    rw [gibbsPosterior_eq_withDensity]
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [withDensity_apply _ hs, smul_apply, smul_eq_mul,
      ← setLIntegral_const s (ENNReal.ofReal (gibbsPartition μ Φ)⁻¹)]
    refine setLIntegral_mono_ae' hs ?_
    filter_upwards [gibbsDensity_le_inv_gibbsPartition_of_nonneg hZ hnn] with θ hθ _
    exact ENNReal.ofReal_le_ofReal hθ
  exact (hx₀.smul_measure ENNReal.ofReal_ne_top).mono_measure hle

end MetricAndLpBridges

end Papers.arxiv_2505_23541
