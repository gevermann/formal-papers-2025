module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hien Duy Nguyen, Mayetri Gupta, Jacob
   Westerhout, TrungTin Nguyen, "On the large-sample limits of some Bayesian model evaluation
   statistics", arXiv:2502.03846, https://arxiv.org/abs/2502.03846. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03846.Defs
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Cdf

/-!
# Continuous-CDF Non-Unique Median Counterexample (`arXiv:2502.03846`)

Formal counterexample, proved under standard Lean axioms, witnessing the median-uniqueness
discrepancy in Appendix B.3 (`L2068–2070`) of
`main.tex` (for the companion non-convex parameter-domain
counterexamples to Proposition 3, see `Papers/arxiv_2502_03846/NonconvexErrata.lean`):

- **Continuous CDF without a unique median in the Laplace model**: A continuous cumulative
  distribution function (`bimodalSymMeasure`, `0.5 Unif[-2, -1] + 0.5 Unif[1, 2]`) with finite
  first moment does not guarantee a unique median or assumption **A3** in the Laplace
  location-scale model. Every `(μ, 3/2)` with `μ ∈ [-1, 1]` maximizes `popLogLik`, refuting
  `∃ θ₀, AssumesA3 ... θ₀` both on `ℝ × ℝ` (`laplaceCounterParamSet`) and on
  `EuclideanSpace ℝ (Fin 2)` (`laplaceCounterBoxEuc`).

## Main declarations

- `Papers.arxiv_2502_03846.bimodalSymMeasure`,
  `Papers.arxiv_2502_03846.continuous_cdf_bimodalSymMeasure`,
  `Papers.arxiv_2502_03846.cdf_bimodalSymMeasure_eq_half`,
  `Papers.arxiv_2502_03846.not_exists_assumesA3_laplaceModelLik`,
  `Papers.arxiv_2502_03846.not_exists_assumesA3_laplaceModelLikEuc`.

## Source correspondence

- `main.tex` (`arXiv:2502.03846`):
  - Appendix B.3 (`L2068–2070`): continuous-CDF median
    uniqueness claim in the Laplace model.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped Topology ENNReal NNReal BigOperators

namespace Papers.arxiv_2502_03846

section ContinuousCDFNonuniqueMedian

/-- Symmetric bimodal probability measure `0.5 Unif[-2, -1] + 0.5 Unif[1, 2]` on `ℝ`. -/
noncomputable def bimodalSymMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) •
    (Measure.restrict volume (Icc (-2 : ℝ) (-1)) + Measure.restrict volume (Icc (1 : ℝ) 2))

lemma bimodalSymMeasure_def :
    bimodalSymMeasure =
      (1 / 2 : ℝ≥0∞) •
        (Measure.restrict volume (Icc (-2 : ℝ) (-1)) +
          Measure.restrict volume (Icc (1 : ℝ) 2)) := by rfl

/-- `bimodalSymMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_bimodalSymMeasure : IsProbabilityMeasure bimodalSymMeasure := by
  refine ⟨?_⟩
  rw [bimodalSymMeasure_def]
  simp only [smul_apply, smul_eq_mul, add_apply, Measure.restrict_apply,
    MeasurableSet.univ, univ_inter, Real.volume_Icc]
  have h1 : ENNReal.ofReal ((-1 : ℝ) - (-2)) = 1 := by norm_num
  have h2 : ENNReal.ofReal ((2 : ℝ) - 1) = 1 := by norm_num
  rw [h1, h2]; norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- `bimodalSymMeasure` has no atoms. -/
theorem nullSingletonClass_bimodalSymMeasure : NullSingletonClass bimodalSymMeasure := by
  refine ⟨fun x ↦ ?_⟩
  rw [bimodalSymMeasure_def]
  simp only [smul_apply, smul_eq_mul, add_apply,
    Measure.restrict_apply (MeasurableSet.singleton x)]
  have hle1 : volume ({x} ∩ Icc (-2 : ℝ) (-1)) ≤ volume ({x} : Set ℝ) :=
    measure_mono inter_subset_left
  have hle2 : volume ({x} ∩ Icc (1 : ℝ) 2) ≤ volume ({x} : Set ℝ) :=
    measure_mono inter_subset_left
  simp only [Real.volume_singleton, nonpos_iff_eq_zero] at hle1 hle2
  rw [hle1, hle2, add_zero, mul_zero]

/-- The cumulative distribution function of `bimodalSymMeasure` is continuous on `ℝ`. -/
theorem continuous_cdf_bimodalSymMeasure :
    Continuous (ProbabilityTheory.cdf bimodalSymMeasure) := by
  have : IsProbabilityMeasure bimodalSymMeasure := isProbabilityMeasure_bimodalSymMeasure
  have : NullSingletonClass bimodalSymMeasure := nullSingletonClass_bimodalSymMeasure
  exact MeasureTheory.Measure.continuous_cdf_of_noAtoms bimodalSymMeasure

/-- On the entire interval `[-1, 1]`, the CDF of `bimodalSymMeasure` equals `1 / 2`. -/
theorem cdf_bimodalSymMeasure_eq_half {μ : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1) :
    ProbabilityTheory.cdf bimodalSymMeasure μ = 1 / 2 := by
  have : IsProbabilityMeasure bimodalSymMeasure := isProbabilityMeasure_bimodalSymMeasure
  rw [cdf_eq_real, Measure.real_def, bimodalSymMeasure_def]
  simp only [smul_apply, smul_eq_mul, add_apply, Measure.restrict_apply measurableSet_Iic]
  have hleft : Iic μ ∩ Icc (-2 : ℝ) (-1) = Icc (-2 : ℝ) (-1) := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_trans h.2 hμ.1, h⟩⟩
  have hright : volume (Iic μ ∩ Icc (1 : ℝ) 2) = 0 := by
    refine measure_mono_null (s := Iic μ ∩ Icc (1 : ℝ) 2) (t := {1}) (fun x hx ↦ ?_)
      Real.volume_singleton
    simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_singleton_iff] at hx ⊢
    linarith [hμ.2]
  rw [hleft, Real.volume_Icc, hright]
  have h1 : ENNReal.ofReal ((-1 : ℝ) - (-2)) = 1 := by norm_num
  rw [h1, add_zero, mul_one]; norm_num

private lemma integral_bimodalSymMeasure_eq {f : ℝ → ℝ}
    (hf1 : IntegrableOn f (Icc (-2 : ℝ) (-1)) volume)
    (hf2 : IntegrableOn f (Icc (1 : ℝ) 2) volume) :
    Integrable f bimodalSymMeasure ∧
      ∫ x, f x ∂bimodalSymMeasure =
        (1 / 2 : ℝ) * ((∫ x in Icc (-2 : ℝ) (-1), f x) + ∫ x in Icc (1 : ℝ) 2, f x) := by
  have hf_add := Integrable.add_measure hf1 hf2
  have hf_int : Integrable f bimodalSymMeasure := by
    rw [bimodalSymMeasure_def]; exact hf_add.smul_measure (by norm_num)
  refine ⟨hf_int, ?_⟩
  rw [bimodalSymMeasure_def, integral_smul_measure, integral_add_measure hf1 hf2]
  simp [smul_eq_mul]

/-- For every `μ : ℝ`, `x ↦ |x - μ|` is integrable with respect to `bimodalSymMeasure`. -/
theorem integrable_abs_sub_bimodalSymMeasure (μ : ℝ) :
    Integrable (fun x ↦ |x - μ|) bimodalSymMeasure := by
  have hcont : Continuous (fun x : ℝ ↦ |x - μ|) := (continuous_id.sub continuous_const).abs
  exact (integral_bimodalSymMeasure_eq hcont.integrableOn_Icc hcont.integrableOn_Icc).1

/-- The identity `id : ℝ → ℝ` is integrable with respect to `bimodalSymMeasure`. -/
theorem integrable_id_bimodalSymMeasure : Integrable (id : ℝ → ℝ) bimodalSymMeasure :=
  (integral_bimodalSymMeasure_eq continuous_id.integrableOn_Icc
    continuous_id.integrableOn_Icc).1

/-- For every `μ ∈ [-1, 1]`, the expected absolute deviation `∫ x, |x - μ| ∂bimodalSymMeasure`
equals the constant `3 / 2`. -/
theorem integral_abs_sub_bimodalSymMeasure_eq_of_mem_Icc {μ : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1) :
    ∫ x, |x - μ| ∂bimodalSymMeasure = (3 : ℝ) / 2 := by
  have hcont : Continuous (fun x : ℝ ↦ |x - μ|) := (continuous_id.sub continuous_const).abs
  have hsplit := (integral_bimodalSymMeasure_eq hcont.integrableOn_Icc hcont.integrableOn_Icc).2
  have h1 : ∫ x in Icc (-2 : ℝ) (-1), |x - μ| = ∫ x in (-2 : ℝ)..(-1 : ℝ), (μ - x) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [abs_of_nonpos (by linarith [hx.2, hμ.1]), neg_sub]
  have h2 : ∫ x in Icc (1 : ℝ) 2, |x - μ| = ∫ x in (1 : ℝ)..(2 : ℝ), (x - μ) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact abs_of_nonneg (by linarith [hx.1, hμ.2])
  have h1_val : ∫ x in (-2 : ℝ)..(-1 : ℝ), (μ - x) = μ + 3 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id'.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    norm_num
  have h2_val : ∫ x in (1 : ℝ)..(2 : ℝ), (x - μ) = 3 / 2 - μ := by
    rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
        intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]
    norm_num
  rw [hsplit, h1, h2, h1_val, h2_val]; ring

/-- For every `μ : ℝ`, `3 / 2 ≤ ∫ x, |x - μ| ∂bimodalSymMeasure`. -/
theorem le_integral_abs_sub_bimodalSymMeasure (μ : ℝ) :
    (3 : ℝ) / 2 ≤ ∫ x, |x - μ| ∂bimodalSymMeasure := by
  have hcont : Continuous (fun x : ℝ ↦ |x - μ|) := (continuous_id.sub continuous_const).abs
  have hsplit := (integral_bimodalSymMeasure_eq hcont.integrableOn_Icc hcont.integrableOn_Icc).2
  have hneg : ∫ x in Icc (-2 : ℝ) (-1), |x - μ| = ∫ x in (1 : ℝ)..(2 : ℝ), |-x - μ| := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    simpa using (intervalIntegral.integral_comp_neg (fun x : ℝ ↦ |x - μ|) (a := 1) (b := 2)).symm
  have hpos : ∫ x in Icc (1 : ℝ) 2, |x - μ| = ∫ x in (1 : ℝ)..(2 : ℝ), |x - μ| := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ |-x - μ|) volume 1 2 :=
    (continuous_neg.sub continuous_const).abs.intervalIntegrable 1 2
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ |x - μ|) volume 1 2 := hcont.intervalIntegrable 1 2
  have hi3 : IntervalIntegrable (fun x : ℝ ↦ 2 * x) volume 1 2 :=
    (continuous_const.mul continuous_id').intervalIntegrable 1 2
  have hmono : ∫ x in (1 : ℝ)..(2 : ℝ), 2 * x ≤
      ∫ x in (1 : ℝ)..(2 : ℝ), (|-x - μ| + |x - μ|) := by
    refine intervalIntegral.integral_mono_on (by norm_num) hi3 (hi1.add hi2) fun x hx ↦ ?_
    have htri : |(-x - μ) - (x - μ)| ≤ |-x - μ| + |x - μ| := abs_sub _ _
    have h2x : |(-x - μ) - (x - μ)| = 2 * x := by
      have hsimp : (-x - μ) - (x - μ) = -(2 * x) := by ring
      rw [hsimp, abs_neg, abs_of_nonneg (by linarith [hx.1])]
    linarith
  have hval : ∫ x in (1 : ℝ)..(2 : ℝ), 2 * x = 3 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
  rw [hsplit, hneg, hpos, ← intervalIntegral.integral_add hi1 hi2]; linarith

/-- Compact Laplace parameter box `[-m, m] × [s⁻¹, s]` in `ℝ × ℝ`. -/
noncomputable def laplaceCounterParamSet (m s : ℝ) : Set (ℝ × ℝ) :=
  Icc (-m) m ×ˢ Icc s⁻¹ s

lemma laplaceCounterParamSet_def (m s : ℝ) :
    laplaceCounterParamSet m s = Icc (-m) m ×ˢ Icc s⁻¹ s := by rfl

@[simp]
lemma mem_laplaceCounterParamSet_iff {m s : ℝ} {θ : ℝ × ℝ} :
    θ ∈ laplaceCounterParamSet m s ↔ θ.1 ∈ Icc (-m) m ∧ θ.2 ∈ Icc s⁻¹ s := by rfl

/-- The compact parameter box `laplaceCounterParamSet m s` is compact. -/
theorem isCompact_laplaceCounterParamSet (m s : ℝ) :
    IsCompact (laplaceCounterParamSet m s) := by
  rw [laplaceCounterParamSet_def]; exact isCompact_Icc.prod isCompact_Icc

/-- Laplace likelihood density `p(x | (μ, γ))` using `TauCeti.Probability.laplacePDFReal`. -/
noncomputable def laplaceModelLik (x : ℝ) (θ : ℝ × ℝ) : ℝ :=
  TauCeti.Probability.laplacePDFReal θ.1 θ.2 x

lemma laplaceModelLik_def :
    laplaceModelLik = fun (x : ℝ) (θ : ℝ × ℝ) ↦
      TauCeti.Probability.laplacePDFReal θ.1 θ.2 x := by rfl

@[simp]
lemma laplaceModelLik_apply (x : ℝ) (θ : ℝ × ℝ) :
    laplaceModelLik x θ = TauCeti.Probability.laplacePDFReal θ.1 θ.2 x := by rfl

/-- Assumption **A1** holds for `laplaceModelLik` on `laplaceCounterParamSet m s` whenever
`1 < s`. -/
theorem assumesA1_laplaceModelLik {m s : ℝ} (hs : 1 < s) :
    AssumesA1 (laplaceCounterParamSet m s) laplaceModelLik := by
  rw [assumesA1_iff, PaperLib.ProbabilityTheory.isCaratheodoryOn_iff]
  have hs_pos : 0 < s⁻¹ := inv_pos.mpr (by linarith)
  refine ⟨⟨fun θ _ ↦ ?_, fun x θ hθ ↦ ?_⟩, fun x θ hθ ↦ ?_⟩
  · simpa only [laplaceModelLik_apply] using
      TauCeti.Probability.measurable_laplacePDFReal θ.1 θ.2
  · rw [mem_laplaceCounterParamSet_iff] at hθ
    have hγ : 0 < θ.2 := lt_of_lt_of_le hs_pos hθ.2.1
    have hcont : ContinuousAt
        (fun τ : ℝ × ℝ ↦ (2 * τ.2)⁻¹ * Real.exp (-|x - τ.1| / τ.2)) θ := by
      refine ContinuousAt.mul ?_ (ContinuousAt.rexp ?_)
      · exact (continuousAt_const.mul continuousAt_snd).inv₀ (by simp; linarith)
      · exact (((continuousAt_const.sub continuousAt_fst).abs).neg).div
          continuousAt_snd (ne_of_gt hγ)
    refine hcont.continuousWithinAt.congr (fun τ hτ ↦ ?_) ?_
    · rw [mem_laplaceCounterParamSet_iff] at hτ
      rw [laplaceModelLik_apply,
        TauCeti.Probability.laplacePDFReal_of_pos (lt_of_lt_of_le hs_pos hτ.2.1) τ.1 x]
    · rw [laplaceModelLik_apply, TauCeti.Probability.laplacePDFReal_of_pos hγ θ.1 x]
  · rw [mem_laplaceCounterParamSet_iff] at hθ
    exact TauCeti.Probability.laplacePDFReal_pos (lt_of_lt_of_le hs_pos hθ.2.1) θ.1 x

private lemma popLogLik_laplaceModelLik_eq {μ γ : ℝ} (hγ : 0 < γ) :
    popLogLik bimodalSymMeasure laplaceModelLik id (μ, γ) =
      -Real.log (2 * γ) - γ⁻¹ * ∫ x, |x - μ| ∂bimodalSymMeasure := by
  have : IsProbabilityMeasure bimodalSymMeasure := isProbabilityMeasure_bimodalSymMeasure
  have hpt : ∀ x : ℝ, Real.log (laplaceModelLik x (μ, γ)) =
      -Real.log (2 * γ) - γ⁻¹ * |x - μ| := by
    intro x
    rw [laplaceModelLik_apply, TauCeti.Probability.laplacePDFReal_of_pos hγ,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
    ring
  rw [popLogLik_apply]; simp_rw [id_eq, hpt]
  have hint := (integrable_abs_sub_bimodalSymMeasure μ).const_mul γ⁻¹
  rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    integral_const_mul]

/-- Every `(μ, 3/2)` with `μ ∈ [-1, 1]` yields the population expected log-likelihood value
`-Real.log 3 - 1` under `bimodalSymMeasure`. -/
theorem popLogLik_laplaceModelLik_eq_of_mem_Icc {μ : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1) :
    popLogLik bimodalSymMeasure laplaceModelLik id (μ, (3 : ℝ) / 2) = -Real.log 3 - 1 := by
  rw [popLogLik_laplaceModelLik_eq (by norm_num),
    integral_abs_sub_bimodalSymMeasure_eq_of_mem_Icc hμ]
  norm_num

/-- Every `θ ∈ laplaceCounterParamSet m s` satisfies `popLogLik ... θ ≤ -Real.log 3 - 1`. -/
theorem popLogLik_laplaceModelLik_le {m s : ℝ} (hs : 1 < s) {θ : ℝ × ℝ}
    (hθ : θ ∈ laplaceCounterParamSet m s) :
    popLogLik bimodalSymMeasure laplaceModelLik id θ ≤ -Real.log 3 - 1 := by
  rcases θ with ⟨μ, γ⟩
  rw [mem_laplaceCounterParamSet_iff] at hθ
  have hγ : 0 < γ := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hθ.2.1
  rw [popLogLik_laplaceModelLik_eq hγ]
  have h2 : γ⁻¹ * ((3 : ℝ) / 2) ≤ γ⁻¹ * ∫ x, |x - μ| ∂bimodalSymMeasure :=
    mul_le_mul_of_nonneg_left (le_integral_abs_sub_bimodalSymMeasure μ) (inv_nonneg.mpr hγ.le)
  have hlog : Real.log (((3 : ℝ) / 2) / γ) ≤ ((3 : ℝ) / 2) / γ - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog_eq : Real.log (((3 : ℝ) / 2) / γ) = Real.log 3 - Real.log (2 * γ) := by
    rw [show ((3 : ℝ) / 2) / γ = 3 / (2 * γ) by ring, Real.log_div (by norm_num) (by positivity)]
  linarith [hlog, hlog_eq, show ((3 : ℝ) / 2) / γ = γ⁻¹ * ((3 : ℝ) / 2) by ring]

/-- Failure of **A3** for the Laplace model on `ℝ × ℝ` under a continuous CDF: for any `1 ≤ m`
and `3 / 2 ≤ s`, every `(μ, 3/2)` with `μ ∈ [-1, 1]` maximizes `popLogLik`, so no unique
maximizer `θ₀` satisfies `AssumesA3`. -/
theorem not_exists_assumesA3_laplaceModelLik {m s : ℝ} (hm : 1 ≤ m) (hs : (3 : ℝ) / 2 ≤ s) :
    ¬ ∃ θ₀, AssumesA3 bimodalSymMeasure (laplaceCounterParamSet m s) laplaceModelLik id θ₀ := by
  rintro ⟨θ₀, hA3⟩
  rw [assumesA3_iff] at hA3
  rcases hA3 with ⟨hθ₀_mem, huniq⟩
  have hs_inv : s⁻¹ ≤ (3 : ℝ) / 2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  let μ₁ : ℝ := if θ₀.1 = 0 then 1 else 0
  have hμ₁_Icc : μ₁ ∈ Icc (-1 : ℝ) 1 := by dsimp [μ₁]; split_ifs <;> norm_num
  have hμ₁_box : (μ₁, (3 : ℝ) / 2) ∈ laplaceCounterParamSet m s := by
    rw [mem_laplaceCounterParamSet_iff]
    exact ⟨⟨by linarith [hμ₁_Icc.1], by linarith [hμ₁_Icc.2]⟩, ⟨hs_inv, hs⟩⟩
  have hne : (μ₁, (3 : ℝ) / 2) ≠ θ₀ := by
    intro heq
    have hfst : μ₁ = θ₀.1 := congrArg Prod.fst heq
    dsimp [μ₁] at hfst
    split_ifs at hfst with hz
    · linarith
    · exact hz hfst.symm
  have hlt := huniq (μ₁, (3 : ℝ) / 2) hμ₁_box hne
  have hle := popLogLik_laplaceModelLik_le (by linarith) hθ₀_mem
  rw [popLogLik_laplaceModelLik_eq_of_mem_Icc hμ₁_Icc] at hlt
  linarith

/-- Compact Laplace parameter box `{θ | θ 0 ∈ [-m, m] ∧ θ 1 ∈ [s⁻¹, s]}` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def laplaceCounterBoxEuc (m s : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | θ 0 ∈ Icc (-m) m ∧ θ 1 ∈ Icc s⁻¹ s}

lemma laplaceCounterBoxEuc_def (m s : ℝ) :
    laplaceCounterBoxEuc m s =
      {θ : EuclideanSpace ℝ (Fin 2) | θ 0 ∈ Icc (-m) m ∧ θ 1 ∈ Icc s⁻¹ s} := by rfl

@[simp]
lemma mem_laplaceCounterBoxEuc_iff {m s : ℝ} {θ : EuclideanSpace ℝ (Fin 2)} :
    θ ∈ laplaceCounterBoxEuc m s ↔ θ 0 ∈ Icc (-m) m ∧ θ 1 ∈ Icc s⁻¹ s := by rfl

/-- Laplace likelihood density `p(x | θ) = laplacePDFReal (θ 0) (θ 1) x` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def laplaceModelLikEuc (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  TauCeti.Probability.laplacePDFReal (θ 0) (θ 1) x

lemma laplaceModelLikEuc_def :
    laplaceModelLikEuc = fun (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) ↦
      TauCeti.Probability.laplacePDFReal (θ 0) (θ 1) x := by rfl

@[simp]
lemma laplaceModelLikEuc_apply (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    laplaceModelLikEuc x θ = TauCeti.Probability.laplacePDFReal (θ 0) (θ 1) x := by rfl

private noncomputable def pairToEuc2 (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2]

private lemma pairToEuc2_zero (p : ℝ × ℝ) : pairToEuc2 p 0 = p.1 := by rfl
private lemma pairToEuc2_one (p : ℝ × ℝ) : pairToEuc2 p 1 = p.2 := by rfl

/-- The Euclidean Laplace parameter box `laplaceCounterBoxEuc m s` is compact. -/
theorem isCompact_laplaceCounterBoxEuc (m s : ℝ) :
    IsCompact (laplaceCounterBoxEuc m s) := by
  have himg : laplaceCounterBoxEuc m s = pairToEuc2 '' laplaceCounterParamSet m s := by
    ext θ; refine ⟨fun h ↦ ⟨(θ 0, θ 1), ?_, ?_⟩, ?_⟩
    · simpa [mem_laplaceCounterBoxEuc_iff] using h
    · ext i; fin_cases i <;> rfl
    · rintro ⟨⟨μ, γ⟩, hp, rfl⟩
      simpa [mem_laplaceCounterBoxEuc_iff, pairToEuc2_zero, pairToEuc2_one] using hp
  have hcont : Continuous pairToEuc2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
  rw [himg]; exact (isCompact_laplaceCounterParamSet m s).image hcont

/-- Assumption **A1** holds for `laplaceModelLikEuc` on `laplaceCounterBoxEuc m s` whenever
`1 < s`. -/
theorem assumesA1_laplaceModelLikEuc {m s : ℝ} (hs : 1 < s) :
    AssumesA1 (laplaceCounterBoxEuc m s) laplaceModelLikEuc := by
  have hA1 := assumesA1_laplaceModelLik (m := m) hs
  rw [assumesA1_iff] at hA1 ⊢
  have hψ : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (θ 0, θ 1)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hmaps : MapsTo (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (θ 0, θ 1))
      (laplaceCounterBoxEuc m s) (laplaceCounterParamSet m s) := fun _ hθ ↦ hθ
  exact ⟨hA1.1.comp_continuousOn_snd hψ.continuousOn hmaps, fun x θ hθ ↦ hA1.2 x (θ 0, θ 1) hθ⟩

/-- Companion failure of **A3** for the Laplace model directly on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_exists_assumesA3_laplaceModelLikEuc {m s : ℝ} (hm : 1 ≤ m) (hs : (3 : ℝ) / 2 ≤ s) :
    ¬ ∃ θ₀, AssumesA3 bimodalSymMeasure (laplaceCounterBoxEuc m s) laplaceModelLikEuc id θ₀ := by
  rintro ⟨θ₀, hA3⟩
  rw [assumesA3_iff] at hA3
  refine not_exists_assumesA3_laplaceModelLik hm hs ⟨(θ₀ 0, θ₀ 1), ?_⟩
  rw [assumesA3_iff]
  refine ⟨hA3.1, fun p hp hpne ↦ ?_⟩
  have hne : pairToEuc2 p ≠ θ₀ := fun heq ↦ hpne <| by
    rcases p with ⟨μ, γ⟩
    exact Prod.ext (congrArg (fun v ↦ v 0) heq) (congrArg (fun v ↦ v 1) heq)
  have hmem : pairToEuc2 p ∈ laplaceCounterBoxEuc m s := by
    simpa [mem_laplaceCounterBoxEuc_iff, pairToEuc2_zero, pairToEuc2_one] using hp
  simpa only [popLogLik_apply, laplaceModelLik_apply, laplaceModelLikEuc_apply,
    pairToEuc2_zero, pairToEuc2_one] using hA3.2 (pairToEuc2 p) hmem hne

end ContinuousCDFNonuniqueMedian

end Papers.arxiv_2502_03846
