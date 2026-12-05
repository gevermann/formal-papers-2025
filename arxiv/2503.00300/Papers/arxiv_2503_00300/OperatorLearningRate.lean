module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Liao, Deanna Needell, Hayden
   Schaeffer, "Cauchy Random Features for Operator Learning in Sobolev Space", arXiv:2503.00300
   (v2), https://arxiv.org/abs/2503.00300. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00300.OperatorLearning
public import Papers.arxiv_2503_00300.EstimationAndGeneralization

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Function-Level `L²` Convergence Rates for Operator Learning

Formalizes the `L²(D)` embedding of `CauchyFeatureSpec`, the unsquared single-function `L²(D)`
convergence rate form of Theorem 3.1, and its Fubini-conditioned random-target
extension needed to compose with Theorem 4.3 (`\label{OL_error}`, Eq. (22)) of Chunyang Liao,
Deanna Needell, and Hayden Schaeffer, *Cauchy Random Features for Operator Learning in Sobolev
Space* (`arXiv:2503.00300v2`). Theorem 4.3 (`\label{OL_error}`, Parts 1 and 2) is proved in
`OperatorLearningRateTheorem.lean`, and its probabilistic non-vacuity witness lives in
`OperatorLearningRateWitness.lean`. All results are proved under standard Lean axioms.

1. **`L²` embedding of `CauchyFeatureSpec`**: `cauchySpecLp` embeds any `f : CauchyFeatureSpec d γ`
   into `Lp ℂ 2 ((volume : Measure (Fin d → ℝ)).restrict D)`, with pointwise norm bound
   `‖f x‖ ≤ rhoNorm d γ f.fourierDensity`, zero-norm collapse, and `L²(D)` difference formula
   `norm_cauchySpecLp_sub_rfRecoveryLp_sq_eq`.
2. **Single-function `L²` convergence rate (`Theorem 3.1` unsquared rate form)**: combines
   Theorem 3.2, Hilbert-space collocation concentration
   (`probReal_sum_norm_sub_bestRFModel_sq_gt_le`), Lemma 3.7, and Gram concentration to limit
   `‖cauchySpecLp f - rfRecoveryLp xs ωs (pointEvalSample xs f)‖` by
   `cauchyRateBound d m (volume.real D) B δ η L_f N h_X` with failure probability at most `3 * δ`
   on the well-conditioned Gram event
   (`probReal_norm_cauchySpecLp_sub_rfRecovery_gt_le_on_good_gram`) and at most `4 * δ`
   on the Lipschitz event (`probReal_norm_cauchySpecLp_sub_rfRecovery_gt_le_on_event`).
3. **Random-target `L²` convergence rate (product-measure conditioning)**: proves the `3 * δ`
   good-Gram and `4 * δ` Lipschitz-event convergence rates for an independent random target
   `v_of (fun k ↦ ωs_x k ω)` using `IndepFun` and Fubini conditioning (`Measure.prod_apply`,
   `probReal_norm_vSpec_sub_rfRecovery_gt_le_on_good_gram`, and
   `probReal_norm_vSpec_sub_rfRecovery_gt_le_on_event`).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2503_00300

/-! ### `L²` embedding of `CauchyFeatureSpec` -/

section CauchyLpEmbedding

private lemma norm_exp_inner_eq_one_rate {d : ℕ} (ω x : Fin d → ℝ) :
    ‖Complex.exp (Complex.I * ∑ j : Fin d, (ω j : ℂ) * (x j : ℂ))‖ = 1 := by
  have hcast : (∑ j : Fin d, (ω j : ℂ) * (x j : ℂ)) = ((∑ j : Fin d, ω j * x j : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.norm_exp_I_mul_ofReal]

/-- Every `f : CauchyFeatureSpec d γ` is continuous on `Fin d → ℝ`. -/
theorem continuous_cauchyFeatureSpec {d : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) :
    Continuous f := by
  have hfn : (f : (Fin d → ℝ) → ℂ) = fun x ↦ ∫ ξ, featureRatio d γ f.fourierDensity ξ *
      Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)) ∂tensorCauchyMeasure d γ :=
    funext f.repr_eq
  rw [hfn]
  refine MeasureTheory.continuous_of_dominated
    (fun x ↦ ((measurable_featureRatio f).mul
      (Continuous.measurable (by fun_prop))).aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun ξ ↦ ?_)
    (integrable_featureRatio f).norm
    (Filter.Eventually.of_forall fun ξ ↦ continuous_const.mul (by fun_prop))
  rw [norm_mul, norm_exp_inner_eq_one_rate, mul_one]

/-- Pointwise bound `‖f x‖ ≤ rhoNorm d γ f.fourierDensity` by Jensen's inequality under the
probability measure `tensorCauchyMeasure d γ`. -/
theorem norm_cauchyFeatureSpec_le {d : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ)
    (x : Fin d → ℝ) :
    ‖f x‖ ≤ rhoNorm d γ f.fourierDensity := by
  let μ : Measure (Fin d → ℝ) := tensorCauchyMeasure d γ
  let α : (Fin d → ℝ) → ℂ := featureRatio d γ f.fourierDensity
  let m : ℝ := ∫ ω, ‖α ω‖ ∂μ
  have hα_int : Integrable (fun ω ↦ ‖α ω‖) μ := (integrable_featureRatio f).norm
  have hm_nonneg : 0 ≤ m := integral_nonneg fun _ ↦ norm_nonneg _
  have hvar_nonneg : 0 ≤ ∫ ω, (‖α ω‖ - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq_exp : ∫ ω, (‖α ω‖ - m) ^ 2 ∂μ = rhoNormSq d γ f.fourierDensity - m ^ 2 := by
    have hfun : (fun ω ↦ (‖α ω‖ - m) ^ 2) =
        fun ω ↦ ‖α ω‖ ^ 2 - 2 * m * ‖α ω‖ + m ^ 2 := funext fun ω ↦ by ring
    have hint1 : Integrable (fun ω ↦ ‖α ω‖ ^ 2 - 2 * m * ‖α ω‖) μ :=
      f.integrable_ratio_sq.sub (hα_int.const_mul (2 * m))
    have hμ_real : μ.real Set.univ = 1 := by simp [Measure.real, measure_univ]
    rw [hfun, integral_add hint1 (integrable_const (m ^ 2)),
      integral_sub f.integrable_ratio_sq (hα_int.const_mul (2 * m)),
      integral_const_mul, integral_const, smul_eq_mul, hμ_real, one_mul]
    change rhoNormSq d γ f.fourierDensity - 2 * m * m + m ^ 2 = _
    ring
  have hm_sq : m ^ 2 ≤ rhoNormSq d γ f.fourierDensity := by linarith
  have hm_le : m ≤ rhoNorm d γ f.fourierDensity := by
    rw [rhoNorm_def]
    exact Real.le_sqrt_of_sq_le hm_sq
  have hpt : ‖f x‖ ≤ m := by
    rw [f.repr_eq x]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [α]
    rw [norm_mul, norm_exp_inner_eq_one_rate, mul_one]
  exact hpt.trans hm_le

/-- Any `f : CauchyFeatureSpec d γ` belongs to `MemLp f 2 (volume.restrict D)` whenever
`volume D ≠ ⊤`. -/
theorem memLp_cauchyFeatureSpec {d : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ)
    {D : Set (Fin d → ℝ)} (hD_fin : volume D ≠ ⊤) :
    MemLp f 2 ((volume : Measure (Fin d → ℝ)).restrict D) := by
  have : IsFiniteMeasure ((volume : Measure (Fin d → ℝ)).restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hD_fin.lt_top⟩
  exact MemLp.of_bound (continuous_cauchyFeatureSpec f).aestronglyMeasurable
    (rhoNorm d γ f.fourierDensity) (Filter.Eventually.of_forall (norm_cauchyFeatureSpec_le f))

/-- Canonical `L²(D)` representative of `f : CauchyFeatureSpec d γ` on any finite-volume domain
`D ⊆ ℝ^d`. -/
noncomputable def cauchySpecLp {d : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ)
    {D : Set (Fin d → ℝ)} (hD_fin : volume D ≠ ⊤) :
    Lp ℂ 2 ((volume : Measure (Fin d → ℝ)).restrict D) :=
  (memLp_cauchyFeatureSpec f hD_fin).toLp f

/-- Almost-everywhere equality between `cauchySpecLp f hD_fin` and `f` on `D`. -/
theorem cauchySpecLp_coeFn {d : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ)
    {D : Set (Fin d → ℝ)} (hD_fin : volume D ≠ ⊤) :
    cauchySpecLp f hD_fin =ᵐ[(volume : Measure (Fin d → ℝ)).restrict D] f :=
  (memLp_cauchyFeatureSpec f hD_fin).coeFn_toLp

/-- If `rhoNormSq d γ f.fourierDensity = 0`, then `f` vanishes identically. -/
theorem cauchyFeatureSpec_eq_zero_of_rhoNormSq_eq_zero {d : ℕ} {γ : ℝ≥0}
    (f : CauchyFeatureSpec d γ) (h0 : rhoNormSq d γ f.fourierDensity = 0) (x : Fin d → ℝ) :
    f x = 0 := by
  have hae : (fun ω ↦ ‖featureRatio d γ f.fourierDensity ω‖ ^ 2) =ᵐ[tensorCauchyMeasure d γ] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) f.integrable_ratio_sq).mp h0
  rw [f.repr_eq x]
  have hae0 : (fun ω ↦ featureRatio d γ f.fourierDensity ω *
      Complex.exp (Complex.I * ∑ j : Fin d, (ω j : ℂ) * (x j : ℂ))) =ᵐ[tensorCauchyMeasure d γ]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [hae] with ω hω
    simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] at hω
    rw [hω, zero_mul]
  rw [integral_congr_ae hae0, integral_zero]

/-- If `rhoNormSq d γ f.fourierDensity = 0`, then `cauchySpecLp f hD_fin = 0`. -/
theorem cauchySpecLp_eq_zero_of_rhoNormSq_eq_zero {d : ℕ} {γ : ℝ≥0}
    (f : CauchyFeatureSpec d γ) {D : Set (Fin d → ℝ)} (hD_fin : volume D ≠ ⊤)
    (h0 : rhoNormSq d γ f.fourierDensity = 0) :
    cauchySpecLp f hD_fin = 0 := by
  ext1
  filter_upwards [cauchySpecLp_coeFn f hD_fin,
    Lp.coeFn_zero ℂ 2 ((volume : Measure (Fin d → ℝ)).restrict D)] with x hx hz
  rw [hx, hz, Pi.zero_apply, cauchyFeatureSpec_eq_zero_of_rhoNormSq_eq_zero f h0 x]

/-- If `rhoNormSq d γ f.fourierDensity = 0`, then `rfRecoveryLp` evaluated on `pointEvalSample xs f`
vanishes. -/
theorem rfRecoveryLp_pointEvalSample_eq_zero_of_rhoNormSq_eq_zero {d m N : ℕ} {γ : ℝ≥0}
    (f : CauchyFeatureSpec d γ) (xs : Fin m → Fin d → ℝ) (ωs : Fin N → Fin d → ℝ)
    {D : Set (Fin d → ℝ)} (hD_fin : volume D ≠ ⊤)
    (h0 : rhoNormSq d γ f.fourierDensity = 0) :
    rfRecoveryLp xs ωs hD_fin (pointEvalSample xs f) = 0 := by
  have hpt : pointEvalSample xs f = 0 := by
    ext j
    simp [pointEvalSample_ofLp_apply, cauchyFeatureSpec_eq_zero_of_rhoNormSq_eq_zero f h0]
  rw [hpt]
  ext1
  filter_upwards [rfRecoveryLp_coeFn xs ωs hD_fin 0,
    Lp.coeFn_zero ℂ 2 ((volume : Measure (Fin d → ℝ)).restrict D)] with x hx hz
  rw [hx, hz, Pi.zero_apply, rfRecovery_apply]
  simp

/-- Squared `L²(D)` distance between `cauchySpecLp f hD_fin` and `rfRecoveryLp xs ωs hD_fin`
evaluated on `pointEvalSample xs f` equals `∫ x in D, ‖f x - trainedRFModel ... x‖²`. -/
theorem norm_cauchySpecLp_sub_rfRecoveryLp_sq_eq {d m N : ℕ} {γ : ℝ≥0}
    (f : CauchyFeatureSpec d γ) (xs : Fin m → Fin d → ℝ) (ωs : Fin N → Fin d → ℝ)
    {D : Set (Fin d → ℝ)} (hD_fin : volume D ≠ ⊤) :
    ‖cauchySpecLp f hD_fin - rfRecoveryLp xs ωs hD_fin (pointEvalSample xs f)‖ ^ 2 =
      ∫ x in D, ‖f x - trainedRFModel ωs
        (minNormInterpolant (randomFeatureMatrix xs ωs) (fun j ↦ f (xs j))) x‖ ^ 2 := by
  let μ : Measure (Fin d → ℝ) := (volume : Measure (Fin d → ℝ)).restrict D
  have h1 : ‖cauchySpecLp f hD_fin - rfRecoveryLp xs ωs hD_fin (pointEvalSample xs f)‖ ^ 2 =
      ∫ x, ‖(cauchySpecLp f hD_fin -
        rfRecoveryLp xs ωs hD_fin (pointEvalSample xs f)) x‖ ^ 2 ∂μ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    change Complex.re
      (∫ x, inner ℂ
        ((cauchySpecLp f hD_fin - rfRecoveryLp xs ωs hD_fin (pointEvalSample xs f)) x)
        ((cauchySpecLp f hD_fin - rfRecoveryLp xs ωs hD_fin (pointEvalSample xs f)) x) ∂μ) = _
    rw [← RCLike.re_to_complex, ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, RCLike.re_to_complex, Complex.mul_re]
    simp only [Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards
    [Lp.coeFn_sub (cauchySpecLp f hD_fin) (rfRecoveryLp xs ωs hD_fin (pointEvalSample xs f)),
     cauchySpecLp_coeFn f hD_fin,
     rfRecoveryLp_coeFn xs ωs hD_fin (pointEvalSample xs f)] with x hsub hf_x hr_x
  rw [Pi.sub_apply] at hsub
  change (cauchySpecLp f hD_fin) x = f x at hf_x
  change (rfRecoveryLp xs ωs hD_fin (pointEvalSample xs f)) x =
    rfRecovery xs ωs (pointEvalSample xs f) x at hr_x
  rw [hsub, hf_x, hr_x]
  rfl

end CauchyLpEmbedding

/-! ### Single-function `L²` convergence rate -/

section SingleFunctionRate

/-- Coefficient of `N⁻¹` in the squared single-function `L²` generalization bound. -/
@[expose] noncomputable def cauchyRateCoeffN (volD B δ : ℝ) : ℝ :=
  192 * volD * B ^ 2 * Real.log (2 / δ) ^ 2

/-- Definitional expansion of `cauchyRateCoeffN`. -/
theorem cauchyRateCoeffN_def (volD B δ : ℝ) :
    cauchyRateCoeffN volD B δ = 192 * volD * B ^ 2 * Real.log (2 / δ) ^ 2 := rfl

/-- Nonnegativity of `cauchyRateCoeffN`. -/
theorem cauchyRateCoeffN_nonneg {volD : ℝ} (hvol : 0 ≤ volD) (B δ : ℝ) :
    0 ≤ cauchyRateCoeffN volD B δ := by
  rw [cauchyRateCoeffN_def]
  positivity

/-- Coefficient of `h_X^2` in the squared single-function `L²` generalization bound. -/
@[expose] noncomputable def cauchyRateCoeffH2 (volD L_f : ℝ) : ℝ :=
  4 * L_f ^ 2 * volD

/-- Definitional expansion of `cauchyRateCoeffH2`. -/
theorem cauchyRateCoeffH2_def (volD L_f : ℝ) :
    cauchyRateCoeffH2 volD L_f = 4 * L_f ^ 2 * volD := rfl

/-- Nonnegativity of `cauchyRateCoeffH2`. -/
theorem cauchyRateCoeffH2_nonneg {volD : ℝ} (hvol : 0 ≤ volD) (L_f : ℝ) :
    0 ≤ cauchyRateCoeffH2 volD L_f := by
  rw [cauchyRateCoeffH2_def]
  positivity

/-- Coefficient of `h_X^d` in the squared single-function `L²` generalization bound. -/
@[expose] noncomputable def cauchyRateCoeffHd (d m : ℕ) (B δ η : ℝ) : ℝ :=
  4 * euclideanUnitBallVol d * (1 + 2 * η) *
    (192 * (m : ℝ) / (1 - 2 * η) * Real.log (2 / δ) ^ 2 + 24 * Real.log (2 / δ)) * B ^ 2

/-- Definitional expansion of `cauchyRateCoeffHd`. -/
theorem cauchyRateCoeffHd_def (d m : ℕ) (B δ η : ℝ) :
    cauchyRateCoeffHd d m B δ η = 4 * euclideanUnitBallVol d * (1 + 2 * η) *
      (192 * (m : ℝ) / (1 - 2 * η) * Real.log (2 / δ) ^ 2 +
        24 * Real.log (2 / δ)) * B ^ 2 :=
  rfl

/-- Nonnegativity of `cauchyRateCoeffHd` under `0 < δ < 1`, `0 ≤ η`, and `2 * η < 1`. -/
theorem cauchyRateCoeffHd_nonneg (d m : ℕ) (B : ℝ) {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 ≤ η) (hη1 : 2 * η < 1) :
    0 ≤ cauchyRateCoeffHd d m B δ η := by
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have h1m2η : 0 < 1 - 2 * η := sub_pos.mpr hη1
  have hball : 0 ≤ euclideanUnitBallVol d := (euclideanUnitBallVol_pos d).le
  rw [cauchyRateCoeffHd_def]
  positivity

/-- Explicit unsquared `L²(D)` convergence rate bound
`√(c_N) * (√N)⁻¹ + √(c_2) * h_X + √(c_d) * h_X^{d/2}`. -/
@[expose] noncomputable def cauchyRateBound (d m : ℕ) (volD B δ η L_f : ℝ) (N : ℕ) (h_X : ℝ) :
    ℝ :=
  Real.sqrt (cauchyRateCoeffN volD B δ) * (Real.sqrt N)⁻¹ +
    Real.sqrt (cauchyRateCoeffH2 volD L_f) * h_X +
    Real.sqrt (cauchyRateCoeffHd d m B δ η) * h_X ^ ((d : ℝ) / 2)

/-- Definitional expansion of `cauchyRateBound`. -/
theorem cauchyRateBound_def (d m : ℕ) (volD B δ η L_f : ℝ) (N : ℕ) (h_X : ℝ) :
    cauchyRateBound d m volD B δ η L_f N h_X =
      Real.sqrt (cauchyRateCoeffN volD B δ) * (Real.sqrt N)⁻¹ +
        Real.sqrt (cauchyRateCoeffH2 volD L_f) * h_X +
        Real.sqrt (cauchyRateCoeffHd d m B δ η) * h_X ^ ((d : ℝ) / 2) := rfl

/-- Nonnegativity of `cauchyRateBound` whenever `0 ≤ h_X`. -/
theorem cauchyRateBound_nonneg (d m : ℕ) (volD B δ η L_f : ℝ) (N : ℕ) {h_X : ℝ}
    (hhX : 0 ≤ h_X) :
    0 ≤ cauchyRateBound d m volD B δ η L_f N h_X := by
  rw [cauchyRateBound_def]
  positivity

private lemma lintegral_norm_sub_trainedRFModel_sq_le_two_mul_rate
    {d N : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) (T : ℝ)
    {D : Set (Fin d → ℝ)} (hD : IsCompact D) (hD_meas : MeasurableSet D)
    (ωs : Fin N → Fin d → ℝ) (c : Fin N → ℂ) :
    (∫ x in D, ‖f x - trainedRFModel ωs c x‖ ^ 2) ≤
      2 * (∫ x in D, ‖f x - bestRFModel d γ f.fourierDensity T N ωs x‖ ^ 2) +
        2 * (∫ x in D,
          ‖bestRFModel d γ f.fourierDensity T N ωs x - trainedRFModel ωs c x‖ ^ 2) := by
  have hf_cont : Continuous f := continuous_cauchyFeatureSpec f
  have h1_int : IntegrableOn (fun x ↦ ‖f x - bestRFModel d γ f.fourierDensity T N ωs x‖ ^ 2) D :=
    ((hf_cont.sub (continuous_bestRFModel d γ f.fourierDensity T N ωs)).norm.pow
      2).continuousOn.integrableOn_compact' hD hD_meas
  have h2_int : IntegrableOn
      (fun x ↦ ‖bestRFModel d γ f.fourierDensity T N ωs x - trainedRFModel ωs c x‖ ^ 2) D :=
    (((continuous_bestRFModel d γ f.fourierDensity T N ωs).sub
      (continuous_trainedRFModel ωs c)).norm.pow 2).continuousOn.integrableOn_compact' hD hD_meas
  have h0_int : IntegrableOn (fun x ↦ ‖f x - trainedRFModel ωs c x‖ ^ 2) D :=
    ((hf_cont.sub (continuous_trainedRFModel ωs c)).norm.pow
      2).continuousOn.integrableOn_compact' hD hD_meas
  have hpt : ∀ x ∈ D, ‖f x - trainedRFModel ωs c x‖ ^ 2 ≤
      2 * ‖f x - bestRFModel d γ f.fourierDensity T N ωs x‖ ^ 2 +
        2 * ‖bestRFModel d γ f.fourierDensity T N ωs x - trainedRFModel ωs c x‖ ^ 2 := by
    intro x _
    have htri : ‖f x - trainedRFModel ωs c x‖ ≤
        ‖f x - bestRFModel d γ f.fourierDensity T N ωs x‖ +
          ‖bestRFModel d γ f.fourierDensity T N ωs x - trainedRFModel ωs c x‖ := by
      have h1 := norm_add_le (f x - bestRFModel d γ f.fourierDensity T N ωs x)
        (bestRFModel d γ f.fourierDensity T N ωs x - trainedRFModel ωs c x)
      simpa only [sub_add_sub_cancel] using h1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖f x - bestRFModel d γ f.fourierDensity T N ωs x‖ -
      ‖bestRFModel d γ f.fourierDensity T N ωs x - trainedRFModel ωs c x‖)]
  have hmono := setIntegral_mono_on h0_int ((h1_int.const_mul 2).add (h2_int.const_mul 2))
    hD_meas hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add (h1_int.const_mul 2) (h2_int.const_mul 2),
    integral_const_mul, integral_const_mul] at hmono
  exact hmono

private lemma lintegral_norm_sub_minNorm_sq_le_of_events
    {d m N : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) {B δ η L_f : ℝ}
    {D : Set (Fin d → ℝ)} (hD : IsCompact D) (hD_meas : MeasurableSet D)
    (hrho_le : rhoNormSq d γ f.fourierDensity ≤ B ^ 2)
    (hm : 0 < m) (hN : 0 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : 2 * η < 1)
    (hL_f : 0 ≤ L_f) (xs : Fin m → Fin d → ℝ) (hxs : ∀ j : Fin m, xs j ∈ D)
    (ωs : Fin N → Fin d → ℝ)
    (h_approx : ∫ x in D, ‖f x - bestRFModel d γ f.fourierDensity
        (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N ωs x‖ ^ 2 ≤
      approxErrBound (rhoNormSq d γ f.fourierDensity)
        (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N δ * volume.real D)
    (h_gram : matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix xs ωs * (randomFeatureMatrix xs ωs).conjTranspose) - 1) ≤ 2 * η)
    (h_decay : ∑ k : Fin N, ‖bestRFCoeff d γ f.fourierDensity
        (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N (ωs k)‖ ^ 2 ≤
      (N : ℝ)⁻¹ * coeffDecayBound (rhoNormSq d γ f.fourierDensity)
        (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N δ)
    (h_colloc : ∑ j : Fin m, ‖f (xs j) - bestRFModel d γ f.fourierDensity
        (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N ωs (xs j)‖ ^ 2 ≤
      (m : ℝ) * approxErrBound (rhoNormSq d γ f.fourierDensity)
        (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N δ)
    (hlip : IsLipschitzOnSet D L_f (fun x ↦
      bestRFModel d γ f.fourierDensity
        (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N ωs x -
      trainedRFModel ωs
        (minNormInterpolant (randomFeatureMatrix xs ωs) (fun j ↦ f (xs j))) x)) :
    (∫ x in D, ‖f x - trainedRFModel ωs
        (minNormInterpolant (randomFeatureMatrix xs ωs) (fun j ↦ f (xs j))) x‖ ^ 2) ≤
      cauchyRateBound d m (volume.real D) B δ η L_f N (fillInDistance D xs) ^ 2 := by
  set rhoSq := rhoNormSq d γ f.fourierDensity
  set T := Real.sqrt rhoSq * Real.sqrt N
  set A := randomFeatureMatrix xs ωs
  set y : Fin m → ℂ := fun j ↦ f (xs j)
  set cSharp := minNormInterpolant A y
  set cStar := bestRFCoeffVec d γ f.fourierDensity T N ωs
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1m2η_pos : 0 < 1 - 2 * η := sub_pos.mpr hη1
  have hrho_nn : 0 ≤ rhoSq := rhoNormSq_nonneg d γ f.fourierDensity
  have hA_sq : matrixL2Norm A ^ 2 ≤ (N : ℝ) * (1 + 2 * η) :=
    matrixL2Norm_sq_le_of_gram_close hη0.le hη1 h_gram
  have hAdag_sq : matrixL2Norm (moorePenroseMatrix A) ^ 2 ≤ ((N : ℝ) * (1 - 2 * η))⁻¹ :=
    matrixL2Norm_moorePenroseMatrix_sq_le hη1 h_gram
  have hproj : matrixL2Norm (moorePenroseMatrix A * A - 1) ^ 2 ≤ 1 := by
    have h1 := matrixL2Norm_moorePenroseMatrix_mul_sub_one_le A
    have h0 := matrixL2Norm_nonneg (moorePenroseMatrix A * A - 1)
    nlinarith
  have hres : euclidVecNormSqℂ (A *ᵥ cStar - y) ≤
      (m : ℝ) * approxErrBound rhoSq T N δ := by
    refine le_trans ?_ h_colloc
    rw [euclidVecNormSqℂ_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Pi.sub_apply, y]
    rw [← bestRFModel_collocation_eq γ f.fourierDensity T xs ωs j, norm_sub_rev]
  have hcstar_sq : euclidVecNormSqℂ cStar ≤ (N : ℝ)⁻¹ * coeffDecayBound rhoSq T N δ := by
    simpa [euclidVecNormSqℂ_def, cStar, bestRFCoeffVec_apply] using h_decay
  have hc_diff : euclidVecNormSqℂ (cStar - cSharp) ≤
      ((N : ℝ) * (1 - 2 * η))⁻¹ * (2 * (m : ℝ) * approxErrBound rhoSq T N δ) +
        (N : ℝ)⁻¹ * (2 * coeffDecayBound rhoSq T N δ) := by
    have hsplit := euclidVecNormSqℂ_sub_minNormInterpolant_le A cStar y
    have hterm1 : 2 * matrixL2Norm (moorePenroseMatrix A) ^ 2 * euclidVecNormSqℂ (A *ᵥ cStar - y) ≤
        ((N : ℝ) * (1 - 2 * η))⁻¹ * (2 * (m : ℝ) * approxErrBound rhoSq T N δ) := by
      have hmul := mul_le_mul hAdag_sq hres (euclidVecNormSqℂ_nonneg _)
        (inv_nonneg.mpr (mul_nonneg hN_pos.le h1m2η_pos.le))
      linarith
    have hterm2 : 2 * matrixL2Norm (moorePenroseMatrix A * A - 1) ^ 2 * euclidVecNormSqℂ cStar ≤
        (N : ℝ)⁻¹ * (2 * coeffDecayBound rhoSq T N δ) := by
      have hmul := mul_le_mul hproj hcstar_sq (euclidVecNormSqℂ_nonneg _) zero_le_one
      linarith
    linarith
  have hAc_mul : matrixL2Norm A ^ 2 * euclidVecNormSqℂ (cStar - cSharp) ≤
      (1 + 2 * η) * (2 * (m : ℝ) / (1 - 2 * η) * approxErrBound rhoSq T N δ +
        2 * coeffDecayBound rhoSq T N δ) := by
    have hmul1 := mul_le_mul hA_sq hc_diff (euclidVecNormSqℂ_nonneg _)
      (mul_nonneg hN_pos.le (by linarith))
    refine hmul1.trans_eq ?_
    field_simp [hN_pos.ne', h1m2η_pos.ne']
  have hL36 := lintegral_norm_bestRFModel_sub_trainedRFModel_sq_le f.fourierDensity T hD hD_meas
    hm xs hxs ωs cSharp hL_f hlip
  have hgeom_nn : 0 ≤ (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d :=
    mul_nonneg (mul_nonneg zero_le_two (euclideanUnitBallVol_pos d).le)
      (pow_nonneg (fillInDistance_nonneg D xs) d)
  have hest : (∫ x in D, ‖bestRFModel d γ f.fourierDensity T N ωs x -
        trainedRFModel ωs cSharp x‖ ^ 2) ≤
      2 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
        (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d * (1 + 2 * η) *
          (2 * (m : ℝ) / (1 - 2 * η) * approxErrBound rhoSq T N δ +
            2 * coeffDecayBound rhoSq T N δ) := by
    have hstep := mul_le_mul_of_nonneg_left hAc_mul hgeom_nn
    linarith
  have htri := lintegral_norm_sub_trainedRFModel_sq_le_two_mul_rate f T hD hD_meas ωs cSharp
  have hsq_raw : (∫ x in D, ‖f x - trainedRFModel ωs cSharp x‖ ^ 2) ≤
      2 * volume.real D * approxErrBound rhoSq T N δ +
        4 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
        2 * (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d * (1 + 2 * η) *
          (2 * (m : ℝ) / (1 - 2 * η) * approxErrBound rhoSq T N δ +
            2 * coeffDecayBound rhoSq T N δ) := by
    linarith
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hI1 : approxErrBound rhoSq T N δ ≤ 96 * B ^ 2 * Real.log (2 / δ) ^ 2 / (N : ℝ) := by
    refine (approxErrBound_sqrt_mul_le hrho_nn hN hδ0 hδ1).2.trans ?_
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrho_le (by positivity))
      (sq_nonneg _)
  have hI1_one : approxErrBound rhoSq T N δ ≤ 96 * B ^ 2 * Real.log (2 / δ) ^ 2 := by
    have h1 : 96 * B ^ 2 * Real.log (2 / δ) ^ 2 / (N : ℝ) ≤
        96 * B ^ 2 * Real.log (2 / δ) ^ 2 / 1 :=
      div_le_div₀ (by positivity) le_rfl zero_lt_one hN_ge1
    simpa only [div_one] using hI1.trans h1
  have hI2 : coeffDecayBound rhoSq T N δ ≤ 12 * Real.log (2 / δ) * B ^ 2 := by
    refine (coeffDecayBound_sqrt_mul_le hrho_nn hN hδ0 hδ1).2.trans ?_
    exact mul_le_mul_of_nonneg_left hrho_le (by positivity)
  have ht1 : 2 * volume.real D * approxErrBound rhoSq T N δ ≤
      cauchyRateCoeffN (volume.real D) B δ / (N : ℝ) := by
    have hm1 := mul_le_mul_of_nonneg_left hI1
      (mul_nonneg zero_le_two (measureReal_nonneg (μ := volume) (s := D)))
    refine hm1.trans_eq ?_
    rw [cauchyRateCoeffN_def]; ring
  have hball : 0 ≤ euclideanUnitBallVol d := (euclideanUnitBallVol_pos d).le
  have hfill : 0 ≤ fillInDistance D xs := fillInDistance_nonneg D xs
  have ht3 : 2 * (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d * (1 + 2 * η) *
      (2 * (m : ℝ) / (1 - 2 * η) * approxErrBound rhoSq T N δ +
        2 * coeffDecayBound rhoSq T N δ) ≤
      cauchyRateCoeffHd d m B δ η * fillInDistance D xs ^ d := by
    have ha : 2 * (m : ℝ) / (1 - 2 * η) * approxErrBound rhoSq T N δ ≤
        (192 * (m : ℝ) / (1 - 2 * η) * Real.log (2 / δ) ^ 2) * B ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hI1_one
        (div_nonneg (mul_nonneg zero_le_two hm_pos_r.le) h1m2η_pos.le)).trans_eq ?_
      ring
    have hb : 2 * coeffDecayBound rhoSq T N δ ≤ (24 * Real.log (2 / δ)) * B ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hI2 zero_le_two).trans_eq ?_
      ring
    have hlin : 2 * (m : ℝ) / (1 - 2 * η) * approxErrBound rhoSq T N δ +
          2 * coeffDecayBound rhoSq T N δ ≤
        (192 * (m : ℝ) / (1 - 2 * η) * Real.log (2 / δ) ^ 2 +
          24 * Real.log (2 / δ)) * B ^ 2 :=
      (add_le_add ha hb).trans_eq (by ring)
    have hm3 := mul_le_mul_of_nonneg_left hlin
      (by positivity : 0 ≤ 2 * (2 * euclideanUnitBallVol d) *
        fillInDistance D xs ^ d * (1 + 2 * η))
    refine hm3.trans_eq ?_
    rw [cauchyRateCoeffHd_def]; ring
  set a : ℝ := Real.sqrt (cauchyRateCoeffN (volume.real D) B δ) * (Real.sqrt N)⁻¹
  set b : ℝ := Real.sqrt (cauchyRateCoeffH2 (volume.real D) L_f) * fillInDistance D xs
  set c : ℝ := Real.sqrt (cauchyRateCoeffHd d m B δ η) * fillInDistance D xs ^ ((d : ℝ) / 2)
  have ha_sq : a ^ 2 = cauchyRateCoeffN (volume.real D) B δ / (N : ℝ) := by
    dsimp only [a]
    rw [mul_pow, inv_pow, Real.sq_sqrt (cauchyRateCoeffN_nonneg measureReal_nonneg B δ),
      Real.sq_sqrt hN_pos.le, div_eq_mul_inv]
  have hb_sq : b ^ 2 = 4 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D := by
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt (cauchyRateCoeffH2_nonneg measureReal_nonneg L_f),
      cauchyRateCoeffH2_def]
    ring
  have hc_sq : c ^ 2 = cauchyRateCoeffHd d m B δ η * fillInDistance D xs ^ d := by
    dsimp only [c]
    rw [mul_pow, Real.sq_sqrt (cauchyRateCoeffHd_nonneg d m B hδ0 hδ1 hη0.le hη1)]
    congr 1
    rw [← Real.rpow_natCast (fillInDistance D xs ^ ((d : ℝ) / 2)) 2,
      ← Real.rpow_mul hfill,
      show ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) by norm_num,
      Real.rpow_natCast]
  have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
  have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hsum_sq : a ^ 2 + b ^ 2 + c ^ 2 ≤ cauchyRateBound d m (volume.real D) B δ η L_f N
      (fillInDistance D xs) ^ 2 := by
    rw [cauchyRateBound_def]
    change a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c) ^ 2
    nlinarith only [mul_nonneg ha_nn hb_nn, mul_nonneg hb_nn hc_nn, mul_nonneg hc_nn ha_nn]
  have hsq_sum : (∫ x in D, ‖f x - trainedRFModel ωs
      (minNormInterpolant (randomFeatureMatrix xs ωs) (fun j ↦ f (xs j))) x‖ ^ 2) ≤
      a ^ 2 + b ^ 2 + c ^ 2 := by
    rw [ha_sq, hb_sq, hc_sq]
    linarith only [hsq_raw, ht1, ht3]
  exact hsq_sum.trans hsum_sq

/-- **Single-function `L²(D)` convergence rate bound conditioned on well-conditioned Gram
matrix.** On the intersection with `‖N⁻¹ A A* - I‖₂ ≤ 2 η` and the Lipschitz event, the failure
probability is at most `3 * δ` without needing `K`, `9 ≤ m`, or sample-size hypotheses. -/
theorem probReal_norm_cauchySpecLp_sub_rfRecovery_gt_le_on_good_gram
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m N : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) {B δ η L_f : ℝ}
    {D : Set (Fin d → ℝ)} (hD : IsCompact D) (hD_meas : MeasurableSet D)
    (hrho_le : rhoNormSq d γ f.fourierDensity ≤ B ^ 2)
    (hm : 0 < m) (hN : 0 < N)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : 2 * η < 1)
    (hL_f : 0 ≤ L_f) (xs : Fin m → Fin d → ℝ) (hxs : ∀ j : Fin m, xs j ∈ D)
    {ωs : Fin N → Ω → Fin d → ℝ}
    (h_indep : iIndepFun ωs P) (h_law : ∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) :
    P.real {ω | cauchyRateBound d m (volume.real D) B δ η L_f N (fillInDistance D xs) <
        ‖cauchySpecLp f hD.measure_lt_top.ne -
          rfRecoveryLp xs (fun k ↦ ωs k ω) hD.measure_lt_top.ne (pointEvalSample xs f)‖ ∧
      matrixL2Norm ((N : ℂ)⁻¹ •
        (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
          (randomFeatureMatrix xs (fun k ↦ ωs k ω)).conjTranspose) - 1) ≤ 2 * η ∧
      IsLipschitzOnSet D L_f (fun x ↦
        bestRFModel d γ f.fourierDensity
          (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N (fun k ↦ ωs k ω) x -
        trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω)) (fun j ↦ f (xs j)))
          x)} ≤
      3 * δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rcases (rhoNormSq_nonneg d γ f.fourierDensity).eq_or_lt with hrho0 | hrho_pos
  · have hempty : {ω | cauchyRateBound d m (volume.real D) B δ η L_f N (fillInDistance D xs) <
        ‖cauchySpecLp f hD.measure_lt_top.ne -
          rfRecoveryLp xs (fun k ↦ ωs k ω) hD.measure_lt_top.ne (pointEvalSample xs f)‖ ∧
        matrixL2Norm ((N : ℂ)⁻¹ •
          (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
            (randomFeatureMatrix xs (fun k ↦ ωs k ω)).conjTranspose) - 1) ≤ 2 * η ∧
        IsLipschitzOnSet D L_f (fun x ↦
          bestRFModel d γ f.fourierDensity
            (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N (fun k ↦ ωs k ω) x -
          trainedRFModel (fun k ↦ ωs k ω)
            (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
              (fun j ↦ f (xs j))) x)} = ∅ := by
      ext ω
      simp only [Set.mem_empty_iff_false, iff_false, not_and, Set.mem_ofPred_eq]
      intro hlt _ _
      rw [cauchySpecLp_eq_zero_of_rhoNormSq_eq_zero f hD.measure_lt_top.ne hrho0.symm,
        rfRecoveryLp_pointEvalSample_eq_zero_of_rhoNormSq_eq_zero f xs _ hD.measure_lt_top.ne
          hrho0.symm,
        sub_zero, norm_zero] at hlt
      exact absurd hlt (not_lt_of_ge (cauchyRateBound_nonneg d m (volume.real D) B δ η L_f N
        (fillInDistance_nonneg D xs)))
    rw [hempty, measureReal_empty]
    positivity
  · have hT : 0 < Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N :=
      mul_pos (Real.sqrt_pos.mpr hrho_pos) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))
    set T := Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N
    set I₁ := approxErrBound (rhoNormSq d γ f.fourierDensity) T N δ
    set I₂ := coeffDecayBound (rhoNormSq d γ f.fourierDensity) T N δ
    let E_approx : Set Ω := {ω | I₁ * volume.real D <
      ∫ x in D, ‖f x - bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x‖ ^ 2}
    let E_decay : Set Ω := {ω | (N : ℝ)⁻¹ * I₂ <
      ∑ k : Fin N, ‖bestRFCoeff d γ f.fourierDensity T N (ωs k ω)‖ ^ 2}
    let E_colloc : Set Ω := {ω | (m : ℝ) * I₁ <
      ∑ j : Fin m, ‖f (xs j) - bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) (xs j)‖ ^ 2}
    have hsub : {ω | cauchyRateBound d m (volume.real D) B δ η L_f N (fillInDistance D xs) <
        ‖cauchySpecLp f hD.measure_lt_top.ne -
          rfRecoveryLp xs (fun k ↦ ωs k ω) hD.measure_lt_top.ne (pointEvalSample xs f)‖ ∧
        matrixL2Norm ((N : ℂ)⁻¹ •
          (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
            (randomFeatureMatrix xs (fun k ↦ ωs k ω)).conjTranspose) - 1) ≤ 2 * η ∧
        IsLipschitzOnSet D L_f (fun x ↦
          bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x -
          trainedRFModel (fun k ↦ ωs k ω)
            (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
              (fun j ↦ f (xs j))) x)} ⊆
        E_approx ∪ (E_decay ∪ E_colloc) := by
      intro ω ⟨hlt, h_gram, hlip_ω⟩
      by_contra hnot
      simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt,
        E_approx, E_decay, E_colloc] at hnot
      rcases hnot with ⟨h_approx, h_decay, h_colloc⟩
      have hdet_sq := lintegral_norm_sub_minNorm_sq_le_of_events f hD hD_meas hrho_le hm hN
        hδ0 hδ1 hη0 hη1 hL_f xs hxs (fun k ↦ ωs k ω) h_approx h_gram h_decay h_colloc hlip_ω
      rw [← norm_cauchySpecLp_sub_rfRecoveryLp_sq_eq f xs (fun k ↦ ωs k ω)
        hD.measure_lt_top.ne] at hdet_sq
      have hbd_nn := cauchyRateBound_nonneg d m (volume.real D) B δ η L_f N
        (fillInDistance_nonneg D xs)
      have hdet := (Real.le_sqrt_of_sq_le hdet_sq).trans_eq (Real.sqrt_sq hbd_nn)
      exact absurd hlt (not_lt_of_ge hdet)
    have hP_approx : P.real E_approx ≤ δ := by
      simpa only [E_approx, I₁, approxErrBound_def] using
        probReal_lintegral_norm_sub_bestRFModel_sq_gt_le f hT hN hδ0 hδ1
          hD.measure_lt_top.ne h_indep h_law
    have hP_decay : P.real E_decay ≤ δ := by
      simpa only [E_decay, I₂, coeffDecayBound_def] using
        probReal_sum_norm_bestRFCoeff_sq_gt_le f hT hN hδ0 hδ1 h_indep h_law
    have hP_colloc : P.real E_colloc ≤ δ := by
      simpa only [E_colloc, I₁, approxErrBound_def] using
        probReal_sum_norm_sub_bestRFModel_sq_gt_le f hT hN hδ0 hδ1 xs h_indep h_law
    have hu1 := measureReal_mono (μ := P) hsub
    have hu2 := measureReal_union_le (μ := P) E_approx (E_decay ∪ E_colloc)
    have hu3 := measureReal_union_le (μ := P) E_decay E_colloc
    linarith

/-- **Single-function `L²(D)` convergence rate bound on the Lipschitz event.**
For `0 < m` and `56 η⁻² m log(2 m / δ) ≤ N`, without requiring `0 < rhoNormSq` or a uniform-in-`ω`
Lipschitz bound, proves that the intersection of the failure event
`{ω | cauchyRateBound ... < ‖cauchySpecLp f - rfRecoveryLp ...‖}` and the Lipschitz event
`{ω | IsLipschitzOnSet D L_f (...)}` has probability at most `4 * δ`. -/
theorem probReal_norm_cauchySpecLp_sub_rfRecovery_gt_le_on_event
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m N : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) {B K δ η L_f : ℝ}
    {D : Set (Fin d → ℝ)} (hD : IsCompact D) (hD_meas : MeasurableSet D)
    (hrho_le : rhoNormSq d γ f.fourierDensity ≤ B ^ 2)
    (hm : 0 < m) (hN : 0 < N) (hK : 0 < K) (hγ : γ ≠ 0)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : 2 * η < 1)
    (hL_f : 0 ≤ L_f) (xs : Fin m → Fin d → ℝ) (hxs : ∀ j : Fin m, xs j ∈ D)
    (hsep : IsSeparatedPoints K xs)
    (hcondN : 56 * η⁻¹ ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ) / δ) ≤ (N : ℝ))
    (hcondγ : K⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ : ℝ))
    {ωs : Fin N → Ω → Fin d → ℝ}
    (h_indep : iIndepFun ωs P) (h_law : ∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) :
    P.real {ω | cauchyRateBound d m (volume.real D) B δ η L_f N (fillInDistance D xs) <
        ‖cauchySpecLp f hD.measure_lt_top.ne -
          rfRecoveryLp xs (fun k ↦ ωs k ω) hD.measure_lt_top.ne (pointEvalSample xs f)‖ ∧
      IsLipschitzOnSet D L_f (fun x ↦
        bestRFModel d γ f.fourierDensity
          (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N (fun k ↦ ωs k ω) x -
        trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω)) (fun j ↦ f (xs j))) x)} ≤
      4 * δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hη_lt1 : η < 1 := by linarith
  let E_good : Set Ω := {ω | cauchyRateBound d m (volume.real D) B δ η L_f N
      (fillInDistance D xs) <
      ‖cauchySpecLp f hD.measure_lt_top.ne -
        rfRecoveryLp xs (fun k ↦ ωs k ω) hD.measure_lt_top.ne (pointEvalSample xs f)‖ ∧
    matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
        (randomFeatureMatrix xs (fun k ↦ ωs k ω)).conjTranspose) - 1) ≤ 2 * η ∧
    IsLipschitzOnSet D L_f (fun x ↦
      bestRFModel d γ f.fourierDensity
        (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N (fun k ↦ ωs k ω) x -
      trainedRFModel (fun k ↦ ωs k ω)
        (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω)) (fun j ↦ f (xs j))) x)}
  let E_gram : Set Ω := {ω | 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
    (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
      (randomFeatureMatrix xs (fun k ↦ ωs k ω)).conjTranspose) - 1)}
  have hsub : {ω | cauchyRateBound d m (volume.real D) B δ η L_f N (fillInDistance D xs) <
      ‖cauchySpecLp f hD.measure_lt_top.ne -
        rfRecoveryLp xs (fun k ↦ ωs k ω) hD.measure_lt_top.ne (pointEvalSample xs f)‖ ∧
      IsLipschitzOnSet D L_f (fun x ↦
        bestRFModel d γ f.fourierDensity
          (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N (fun k ↦ ωs k ω) x -
        trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω)) (fun j ↦ f (xs j))) x)} ⊆
      E_good ∪ E_gram := by
    intro ω ⟨hlt, hlip⟩
    by_cases hgt : 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
        (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
          (randomFeatureMatrix xs (fun k ↦ ωs k ω)).conjTranspose) - 1)
    · exact Or.inr hgt
    · exact Or.inl ⟨hlt, not_lt.mp hgt, hlip⟩
  have hP_good := probReal_norm_cauchySpecLp_sub_rfRecovery_gt_le_on_good_gram f hD hD_meas hrho_le
    hm hN hδ0 hδ1 hη0 hη1 hL_f xs hxs h_indep h_law
  have hP_gram := probReal_randomFeatureGram_sub_one_gt_le_half_of_fiftySix hN hK hγ hδ0 hδ1
    hη0 hη_lt1 hsep hcondN hcondγ h_indep h_law
  have hmono := measureReal_mono (μ := P) hsub
  have hu := measureReal_union_le (μ := P) E_good E_gram
  linarith

end SingleFunctionRate

/-! ### Random-target `L²` convergence rate via product-measure conditioning -/

section RandomTargetRate

private lemma measurable_matrix_inv_complex {m : ℕ} :
    Measurable (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M⁻¹) := by
  have hfn : (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M⁻¹) =
      fun M ↦ Ring.inverse M.det • M.adjugate := funext Matrix.inv_def
  rw [hfn]
  have hdet : Measurable (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M.det) := by
    simp_rw [Matrix.det_apply]
    refine Finset.measurable_sum _ fun σ _ ↦ ?_
    refine Measurable.const_smul (Finset.measurable_prod _ fun i _ ↦ ?_) _
    exact (measurable_pi_apply i).comp (measurable_pi_apply (σ i))
  have hring : Measurable (fun M : Matrix (Fin m) (Fin m) ℂ ↦ Ring.inverse M.det) := by
    rw [Ring.inverse_eq_inv']
    exact measurable_inv.comp hdet
  have hadj : Measurable (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M.adjugate) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    have hcomp : (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M.adjugate i j) =
        fun M ↦ (M.updateRow j (Pi.single i 1)).det := funext fun M ↦ Matrix.adjugate_apply M i j
    rw [hcomp]
    refine hdet.comp (measurable_pi_iff.mpr fun r ↦ ?_)
    by_cases hr : r = j
    · subst hr
      simp only [Matrix.updateRow_self]
      exact measurable_const
    · simp_rw [Matrix.updateRow_ne hr]
      exact measurable_pi_apply r
  exact hring.smul hadj

private lemma measurable_vSpec_integral_eval {d_u d_v N : ℕ} {γ_y : ℝ≥0}
    (v_of : (Fin N → Fin d_u → ℝ) → CauchyFeatureSpec d_v γ_y)
    (hv_fHat_meas : Measurable (Function.uncurry fun ξ ω' ↦ (v_of ξ).fourierDensity ω')) :
    Measurable (fun p : (Fin N → Fin d_u → ℝ) × (Fin d_v → ℝ) ↦ v_of p.1 p.2) := by
  have hfn : (fun p : (Fin N → Fin d_u → ℝ) × (Fin d_v → ℝ) ↦ v_of p.1 p.2) =
      fun p ↦ ∫ ω' : Fin d_v → ℝ,
        featureRatio d_v γ_y (v_of p.1).fourierDensity ω' *
          Complex.exp (Complex.I * ∑ j : Fin d_v, (ω' j : ℂ) * (p.2 j : ℂ))
        ∂tensorCauchyMeasure d_v γ_y :=
    funext fun p ↦ (v_of p.1).repr_eq p.2
  rw [hfn]
  have hjoint : StronglyMeasurable (Function.uncurry
      fun (p : (Fin N → Fin d_u → ℝ) × (Fin d_v → ℝ)) (ω' : Fin d_v → ℝ) ↦
        featureRatio d_v γ_y (v_of p.1).fourierDensity ω' *
          Complex.exp (Complex.I * ∑ j : Fin d_v, (ω' j : ℂ) * (p.2 j : ℂ))) := by
    refine Measurable.stronglyMeasurable ?_
    have hr : Measurable (fun q : ((Fin N → Fin d_u → ℝ) × (Fin d_v → ℝ)) × (Fin d_v → ℝ) ↦
        featureRatio d_v γ_y (v_of q.1.1).fourierDensity q.2) := by
      simp_rw [featureRatio_def]
      refine (hv_fHat_meas.comp (measurable_fst.fst.prodMk measurable_snd)).div ?_
      exact Complex.measurable_ofReal.comp
        ((measurable_tensorCauchyPDFReal d_v γ_y).comp measurable_snd)
    have hexp : Measurable (fun q : ((Fin N → Fin d_u → ℝ) × (Fin d_v → ℝ)) × (Fin d_v → ℝ) ↦
        Complex.exp (Complex.I * ∑ j : Fin d_v, (q.2 j : ℂ) * (q.1.2 j : ℂ))) := by
      refine Complex.continuous_exp.measurable.comp (measurable_const.mul ?_)
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      exact (Complex.measurable_ofReal.comp ((measurable_pi_apply j).comp measurable_snd)).mul
        (Complex.measurable_ofReal.comp ((measurable_pi_apply j).comp measurable_fst.snd))
    exact hr.mul hexp
  exact hjoint.integral_prod_right.measurable

private lemma measurable_vSpec_rhoNormSq {d_u d_v N : ℕ} {γ_y : ℝ≥0}
    (v_of : (Fin N → Fin d_u → ℝ) → CauchyFeatureSpec d_v γ_y)
    (hv_fHat_meas : Measurable (Function.uncurry fun ξ ω' ↦ (v_of ξ).fourierDensity ω')) :
    Measurable (fun ξ : Fin N → Fin d_u → ℝ ↦ rhoNormSq d_v γ_y (v_of ξ).fourierDensity) := by
  have hfn : (fun ξ : Fin N → Fin d_u → ℝ ↦ rhoNormSq d_v γ_y (v_of ξ).fourierDensity) =
      fun ξ ↦ ∫ ω' : Fin d_v → ℝ,
        ‖featureRatio d_v γ_y (v_of ξ).fourierDensity ω'‖ ^ 2 ∂tensorCauchyMeasure d_v γ_y :=
    funext fun ξ ↦ rhoNormSq_def d_v γ_y (v_of ξ).fourierDensity
  rw [hfn]
  have hjoint : StronglyMeasurable (Function.uncurry
      fun (ξ : Fin N → Fin d_u → ℝ) (ω' : Fin d_v → ℝ) ↦
        ‖featureRatio d_v γ_y (v_of ξ).fourierDensity ω'‖ ^ 2) := by
    refine Measurable.stronglyMeasurable ?_
    have hr : Measurable (fun q : (Fin N → Fin d_u → ℝ) × (Fin d_v → ℝ) ↦
        featureRatio d_v γ_y (v_of q.1).fourierDensity q.2) := by
      simp_rw [featureRatio_def]
      refine (hv_fHat_meas.comp (measurable_fst.prodMk measurable_snd)).div ?_
      exact Complex.measurable_ofReal.comp
        ((measurable_tensorCauchyPDFReal d_v γ_y).comp measurable_snd)
    exact hr.norm.pow_const 2
  exact hjoint.integral_prod_right.measurable

private lemma measurable_randomFeatureMatrix {d m N : ℕ} (ys : Fin m → Fin d → ℝ) :
    Measurable (fun ωs : Fin N → Fin d → ℝ ↦ randomFeatureMatrix ys ωs) := by
  refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun k ↦ ?_
  simp_rw [randomFeatureMatrix_apply]
  refine Complex.continuous_exp.measurable.comp (measurable_const.mul ?_)
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact (Complex.measurable_ofReal.comp
    ((measurable_pi_apply i).comp (measurable_pi_apply k))).mul measurable_const

private lemma measurable_minNormInterpolant_eval {d_u d_v m N : ℕ} {γ_y : ℝ≥0}
    (ys : Fin m → Fin d_v → ℝ)
    (v_of : (Fin N → Fin d_u → ℝ) → CauchyFeatureSpec d_v γ_y)
    (hv_fHat_meas : Measurable (Function.uncurry fun ξ ω' ↦ (v_of ξ).fourierDensity ω')) :
    Measurable (fun p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) ↦
      minNormInterpolant (randomFeatureMatrix ys p.2) (fun j ↦ v_of p.1 (ys j))) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  simp_rw [minNormInterpolant_def, moorePenroseMatrix_def, Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hA : Measurable (fun p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) ↦
      randomFeatureMatrix ys p.2) :=
    (measurable_randomFeatureMatrix ys).comp measurable_snd
  have hMP : Measurable (fun p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) ↦
      ((randomFeatureMatrix ys p.2)ᴴ *
        (randomFeatureMatrix ys p.2 * (randomFeatureMatrix ys p.2)ᴴ)⁻¹) k j) := by
    have h_entry : ∀ {p q : ℕ} (r : Fin p) (s : Fin q),
        Measurable (fun M : Matrix (Fin p) (Fin q) ℂ ↦ M r s) :=
      fun r s ↦ (measurable_pi_apply s).comp (measurable_pi_apply r)
    have hconj : Measurable (fun M : Matrix (Fin m) (Fin N) ℂ ↦ Mᴴ) := by
      refine measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_
      exact Complex.continuous_conj.measurable.comp (h_entry b a)
    have hmul : Measurable (fun M : Matrix (Fin m) (Fin N) ℂ ↦ M * Mᴴ) := by
      refine measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_
      simp_rw [Matrix.mul_apply]
      refine Finset.measurable_sum _ fun c _ ↦ ?_
      exact (h_entry a c).mul ((h_entry c b).comp hconj)
    have hprod : Measurable (fun M : Matrix (Fin m) (Fin N) ℂ ↦ Mᴴ * (M * Mᴴ)⁻¹) := by
      refine measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_
      simp_rw [Matrix.mul_apply]
      refine Finset.measurable_sum _ fun c _ ↦ ?_
      exact ((h_entry a c).comp hconj).mul
        ((h_entry c b).comp (measurable_matrix_inv_complex.comp hmul))
    exact ((h_entry k j).comp hprod).comp hA
  have hyj : Measurable (fun p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) ↦
      v_of p.1 (ys j)) :=
    (measurable_vSpec_integral_eval v_of hv_fHat_meas).comp (measurable_fst.prodMk measurable_const)
  exact hMP.mul hyj

private lemma measurable_bestRFModel_eval {d_u d_v N : ℕ} {γ_y : ℝ≥0}
    (v_of : (Fin N → Fin d_u → ℝ) → CauchyFeatureSpec d_v γ_y)
    (hv_fHat_meas : Measurable (Function.uncurry fun ξ ω' ↦ (v_of ξ).fourierDensity ω'))
    (y : Fin d_v → ℝ) :
    Measurable (fun p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) ↦
      bestRFModel d_v γ_y (v_of p.1).fourierDensity
        (Real.sqrt (rhoNormSq d_v γ_y (v_of p.1).fourierDensity) * Real.sqrt N) N p.2 y) := by
  simp_rw [bestRFModel_apply, truncLe_apply]
  refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ?_)
  have hα : Measurable (fun p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) ↦
      featureRatio d_v γ_y (v_of p.1).fourierDensity (p.2 k)) := by
    simp_rw [featureRatio_def]
    have hpk : Measurable (fun p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) ↦
        (p.1, p.2 k)) :=
      measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
    refine (hv_fHat_meas.comp hpk).div ?_
    exact Complex.measurable_ofReal.comp
      ((measurable_tensorCauchyPDFReal d_v γ_y).comp ((measurable_pi_apply k).comp measurable_snd))
  have hT : Measurable (fun p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) ↦
      Real.sqrt (rhoNormSq d_v γ_y (v_of p.1).fourierDensity) * Real.sqrt N) :=
    ((measurable_vSpec_rhoNormSq v_of hv_fHat_meas).comp measurable_fst).sqrt.mul measurable_const
  have htrunc : Measurable (fun p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) ↦
      if ‖featureRatio d_v γ_y (v_of p.1).fourierDensity (p.2 k)‖ ≤
          Real.sqrt (rhoNormSq d_v γ_y (v_of p.1).fourierDensity) * Real.sqrt N then
        featureRatio d_v γ_y (v_of p.1).fourierDensity (p.2 k)
      else 0) :=
    Measurable.ite (measurableSet_le hα.norm hT) hα measurable_const
  have hexp : Measurable (fun p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) ↦
      Complex.exp (Complex.I * ∑ j : Fin d_v, (p.2 k j : ℂ) * (y j : ℂ))) := by
    refine Complex.continuous_exp.measurable.comp (measurable_const.mul ?_)
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    exact (Complex.measurable_ofReal.comp
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp measurable_snd))).mul
      measurable_const
  exact htrunc.mul hexp

private lemma measurable_trainedRFModel_minNorm_eval {d_u d_v m N : ℕ} {γ_y : ℝ≥0}
    (ys : Fin m → Fin d_v → ℝ)
    (v_of : (Fin N → Fin d_u → ℝ) → CauchyFeatureSpec d_v γ_y)
    (hv_fHat_meas : Measurable (Function.uncurry fun ξ ω' ↦ (v_of ξ).fourierDensity ω'))
    (y : Fin d_v → ℝ) :
    Measurable (fun p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) ↦
      trainedRFModel p.2
        (minNormInterpolant (randomFeatureMatrix ys p.2) (fun j ↦ v_of p.1 (ys j))) y) := by
  simp_rw [trainedRFModel_apply]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hc : Measurable (fun p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) ↦
      minNormInterpolant (randomFeatureMatrix ys p.2) (fun j ↦ v_of p.1 (ys j)) k) :=
    (measurable_pi_apply k).comp (measurable_minNormInterpolant_eval ys v_of hv_fHat_meas)
  have hexp : Measurable (fun p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) ↦
      Complex.exp (Complex.I * ∑ j : Fin d_v, (p.2 k j : ℂ) * (y j : ℂ))) := by
    refine Complex.continuous_exp.measurable.comp (measurable_const.mul ?_)
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    exact (Complex.measurable_ofReal.comp
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp measurable_snd))).mul
      measurable_const
  exact hc.mul hexp

private lemma measurable_isLipschitzOnSet_diff {d_u d_v m N : ℕ} {γ_y : ℝ≥0}
    (D_V : Set (Fin d_v → ℝ)) (L_v : ℝ) (ys : Fin m → Fin d_v → ℝ)
    (v_of : (Fin N → Fin d_u → ℝ) → CauchyFeatureSpec d_v γ_y)
    (hv_fHat_meas : Measurable (Function.uncurry fun ξ ω' ↦ (v_of ξ).fourierDensity ω')) :
    MeasurableSet {p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) |
      IsLipschitzOnSet D_V L_v (fun y ↦
        bestRFModel d_v γ_y (v_of p.1).fourierDensity
          (Real.sqrt (rhoNormSq d_v γ_y (v_of p.1).fourierDensity) * Real.sqrt N) N p.2 y -
        trainedRFModel p.2
          (minNormInterpolant (randomFeatureMatrix ys p.2) (fun j ↦ v_of p.1 (ys j))) y)} := by
  rcases D_V.eq_empty_or_nonempty with rfl | _hD_ne
  · have huniv : {p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) |
        IsLipschitzOnSet ∅ L_v (fun y ↦
          bestRFModel d_v γ_y (v_of p.1).fourierDensity
            (Real.sqrt (rhoNormSq d_v γ_y (v_of p.1).fourierDensity) * Real.sqrt N) N p.2 y -
          trainedRFModel p.2
            (minNormInterpolant (randomFeatureMatrix ys p.2) (fun j ↦ v_of p.1 (ys j))) y)} =
        Set.univ := by
      ext p; simp [isLipschitzOnSet_iff]
    rw [huniv]
    exact MeasurableSet.univ
  · obtain ⟨S, hS_count, hS_dense⟩ := TopologicalSpace.exists_countable_dense D_V
    let g : ((Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ)) → (Fin d_v → ℝ) → ℂ :=
      fun p y ↦
        bestRFModel d_v γ_y (v_of p.1).fourierDensity
          (Real.sqrt (rhoNormSq d_v γ_y (v_of p.1).fourierDensity) * Real.sqrt N) N p.2 y -
        trainedRFModel p.2
          (minNormInterpolant (randomFeatureMatrix ys p.2) (fun j ↦ v_of p.1 (ys j))) y
    have hg_cont : ∀ p, Continuous (g p) := fun p ↦
      (continuous_bestRFModel _ _ _ _ _ _).sub (continuous_trainedRFModel _ _)
    have hnorm_cont : Continuous (fun x : Fin d_v → ℝ ↦ L_v * euclidVecNorm x) := by
      have heuc : Continuous (fun x : Fin d_v → ℝ ↦ euclidVecNorm x) := by
        have hfn : (euclidVecNorm : (Fin d_v → ℝ) → ℝ) =
            fun x ↦ Real.sqrt (∑ j : Fin d_v, (x j) ^ 2) := funext fun x ↦ by
          rw [euclidVecNorm_def, euclidVecNormSq_def]
        rw [hfn]; fun_prop
      exact continuous_const.mul heuc
    have hset_eq : {p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) |
          IsLipschitzOnSet D_V L_v (g p)} =
        ⋂ q ∈ (S ×ˢ S : Set (D_V × D_V)),
          {p | ‖g p q.1.1 - g p q.2.1‖ ≤ L_v * euclidVecNorm (q.1.1 - q.2.1)} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_prod, isLipschitzOnSet_iff]
      constructor
      · intro h q _
        exact h q.1.1 q.1.2 q.2.1 q.2.2
      · intro h x₁ hx₁ x₂ hx₂
        have hdense_prod : Dense (S ×ˢ S : Set (D_V × D_V)) := hS_dense.prod hS_dense
        have hmem_cl : ((⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩) : D_V × D_V) ∈
            closure (S ×ˢ S : Set (D_V × D_V)) := by
          rw [hdense_prod.closure_eq]
          exact Set.mem_univ _
        obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hmem_cl
        have hu1 : Filter.Tendsto (fun k ↦ (u k).1.1) Filter.atTop (nhds x₁) :=
          continuous_subtype_val.continuousAt.tendsto.comp
            (continuous_fst.continuousAt.tendsto.comp hu_lim)
        have hu2 : Filter.Tendsto (fun k ↦ (u k).2.1) Filter.atTop (nhds x₂) :=
          continuous_subtype_val.continuousAt.tendsto.comp
            (continuous_snd.continuousAt.tendsto.comp hu_lim)
        have hlhs : Filter.Tendsto (fun k ↦ ‖g p (u k).1.1 - g p (u k).2.1‖)
            Filter.atTop (nhds ‖g p x₁ - g p x₂‖) :=
          (((hg_cont p).continuousAt.tendsto.comp hu1).sub
            ((hg_cont p).continuousAt.tendsto.comp hu2)).norm
        have hrhs : Filter.Tendsto (fun k ↦ L_v * euclidVecNorm ((u k).1.1 - (u k).2.1))
            Filter.atTop (nhds (L_v * euclidVecNorm (x₁ - x₂))) :=
          hnorm_cont.continuousAt.tendsto.comp (hu1.sub hu2)
        exact le_of_tendsto_of_tendsto' hlhs hrhs fun k ↦ h (u k) (hu_mem k)
    rw [hset_eq]
    refine MeasurableSet.biInter (hS_count.prod hS_count) fun q _ ↦ ?_
    have hg1 : Measurable (fun p ↦ g p q.1.1) :=
      (measurable_bestRFModel_eval v_of hv_fHat_meas q.1.1).sub
        (measurable_trainedRFModel_minNorm_eval ys v_of hv_fHat_meas q.1.1)
    have hg2 : Measurable (fun p ↦ g p q.2.1) :=
      (measurable_bestRFModel_eval v_of hv_fHat_meas q.2.1).sub
        (measurable_trainedRFModel_minNorm_eval ys v_of hv_fHat_meas q.2.1)
    exact measurableSet_le (hg1.sub hg2).norm measurable_const

private lemma measurableSet_vSpec_bad_product {d_u d_v m N : ℕ} {γ_y : ℝ≥0}
    (D_V : Set (Fin d_v → ℝ)) (hDv_fin : volume D_V ≠ ⊤)
    (bound L_v : ℝ) (ys : Fin m → Fin d_v → ℝ)
    (v_of : (Fin N → Fin d_u → ℝ) → CauchyFeatureSpec d_v γ_y)
    (hv_fHat_meas : Measurable (Function.uncurry fun ξ ω' ↦ (v_of ξ).fourierDensity ω')) :
    MeasurableSet {p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) |
      bound ^ 2 < ∫ y in D_V, ‖v_of p.1 y - trainedRFModel p.2
          (minNormInterpolant (randomFeatureMatrix ys p.2) (fun j ↦ v_of p.1 (ys j))) y‖ ^ 2 ∧
        IsLipschitzOnSet D_V L_v (fun y ↦
          bestRFModel d_v γ_y (v_of p.1).fourierDensity
            (Real.sqrt (rhoNormSq d_v γ_y (v_of p.1).fourierDensity) * Real.sqrt N) N p.2 y -
          trainedRFModel p.2
            (minNormInterpolant (randomFeatureMatrix ys p.2) (fun j ↦ v_of p.1 (ys j))) y)} := by
  let μ : Measure (Fin d_v → ℝ) := (volume : Measure (Fin d_v → ℝ)).restrict D_V
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hDv_fin.lt_top⟩
  have hjoint : StronglyMeasurable (Function.uncurry
      fun (p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ)) (y : Fin d_v → ℝ) ↦
        ‖v_of p.1 y - trainedRFModel p.2
          (minNormInterpolant (randomFeatureMatrix ys p.2) (fun j ↦ v_of p.1 (ys j))) y‖ ^ 2) := by
    refine Measurable.stronglyMeasurable ?_
    have hv : Measurable (fun q : ((Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ)) × (Fin d_v → ℝ) ↦
        v_of q.1.1 q.2) :=
      (measurable_vSpec_integral_eval v_of hv_fHat_meas).comp
        (measurable_fst.fst.prodMk measurable_snd)
    have htr : Measurable (fun q : ((Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ)) × (Fin d_v → ℝ) ↦
        trainedRFModel q.1.2
          (minNormInterpolant (randomFeatureMatrix ys q.1.2)
            (fun j ↦ v_of q.1.1 (ys j))) q.2) := by
      simp_rw [trainedRFModel_apply]
      refine Finset.measurable_sum _ fun k _ ↦ ?_
      have hc : Measurable
          (fun q : ((Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ)) × (Fin d_v → ℝ) ↦
            minNormInterpolant (randomFeatureMatrix ys q.1.2)
              (fun j ↦ v_of q.1.1 (ys j)) k) :=
        ((measurable_pi_apply k).comp
          (measurable_minNormInterpolant_eval ys v_of hv_fHat_meas)).comp measurable_fst
      have hexp : Measurable
          (fun q : ((Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ)) × (Fin d_v → ℝ) ↦
            Complex.exp (Complex.I * ∑ j : Fin d_v, (q.1.2 k j : ℂ) * (q.2 j : ℂ))) := by
        refine Complex.continuous_exp.measurable.comp (measurable_const.mul ?_)
        refine Finset.measurable_sum _ fun j _ ↦ ?_
        exact (Complex.measurable_ofReal.comp
          ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp measurable_fst.snd))).mul
          (Complex.measurable_ofReal.comp ((measurable_pi_apply j).comp measurable_snd))
      exact hc.mul hexp
    exact (hv.sub htr).norm.pow_const 2
  have hint_meas : Measurable (fun p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) ↦
      ∫ y in D_V, ‖v_of p.1 y - trainedRFModel p.2
        (minNormInterpolant (randomFeatureMatrix ys p.2) (fun j ↦ v_of p.1 (ys j))) y‖ ^ 2) :=
    hjoint.integral_prod_right.measurable
  exact (measurableSet_lt measurable_const hint_meas).inter
    (measurable_isLipschitzOnSet_diff D_V L_v ys v_of hv_fHat_meas)

private lemma continuous_matrixL2Norm_rate {m n : ℕ} :
    Continuous (matrixL2Norm : Matrix (Fin m) (Fin n) ℂ → ℝ) := by
  rw [show (matrixL2Norm : Matrix (Fin m) (Fin n) ℂ → ℝ) =
      fun A ↦ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ from
    funext matrixL2Norm_def]
  let L : Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) :=
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
      map_add' := fun A B ↦ by ext x j; simp
      map_smul' := fun r A ↦ by ext x j; simp }
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional L)

private lemma measurableSet_gram_le_product {d_u d_v m N : ℕ} (η : ℝ)
    (ys : Fin m → Fin d_v → ℝ) :
    MeasurableSet {p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) |
      matrixL2Norm ((N : ℂ)⁻¹ •
        (randomFeatureMatrix ys p.2 * (randomFeatureMatrix ys p.2).conjTranspose) - 1) ≤
        2 * η} := by
  have hmat : Measurable (fun p : (Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ) ↦
      randomFeatureMatrix ys p.2) :=
    (measurable_randomFeatureMatrix ys).comp measurable_snd
  have hprod : Continuous (fun M : Matrix (Fin m) (Fin N) ℂ ↦ M * M.conjTranspose) :=
    continuous_id.matrix_mul continuous_id.matrix_conjTranspose
  have hsub : Continuous (fun M : Matrix (Fin m) (Fin N) ℂ ↦
      (N : ℂ)⁻¹ • (M * M.conjTranspose) - 1) :=
    (hprod.const_smul (N : ℂ)⁻¹).sub continuous_const
  exact measurableSet_le ((continuous_matrixL2Norm_rate.comp hsub).measurable.comp hmat)
    measurable_const

/-- **Random-target `L²(D_V)` convergence rate bound conditioned on well-conditioned Gram matrix.**
Using Fubini conditioning on the good Gram event `‖N⁻¹ A_y A_y* - I_m‖₂ ≤ 2 η`, proves failure
probability at most `3 * δ` without using `K_y`, `9 ≤ m`, or sample-size hypotheses. -/
theorem probReal_norm_vSpec_sub_rfRecovery_gt_le_on_good_gram
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_v m N : ℕ} {γ_y : ℝ≥0}
    (v_of : (Fin N → Fin d_u → ℝ) → CauchyFeatureSpec d_v γ_y)
    (hv_fHat_meas : Measurable (Function.uncurry fun ξ ω' ↦ (v_of ξ).fourierDensity ω'))
    {B_v δ η L_v : ℝ} {D_V : Set (Fin d_v → ℝ)}
    (hD : IsCompact D_V) (hD_meas : MeasurableSet D_V)
    (hv_B : ∀ ξ : Fin N → Fin d_u → ℝ,
      rhoNormSq d_v γ_y (v_of ξ).fourierDensity ≤ B_v ^ 2)
    (hm : 0 < m) (hN : 0 < N)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : 2 * η < 1)
    (hL_v : 0 ≤ L_v) (ys : Fin m → Fin d_v → ℝ) (hys : ∀ j : Fin m, ys j ∈ D_V)
    {ωs_x : Fin N → Ω → Fin d_u → ℝ} {ωs_y : Fin N → Ω → Fin d_v → ℝ}
    (hx_aemeas : AEMeasurable (fun ω k ↦ ωs_x k ω) P)
    (hind_y : iIndepFun ωs_y P)
    (hlaw_y : ∀ k : Fin N, HasLaw (ωs_y k) (tensorCauchyMeasure d_v γ_y) P)
    (h_indep_xy : IndepFun (fun ω k ↦ ωs_x k ω) (fun ω k ↦ ωs_y k ω) P) :
    P.real {ω | cauchyRateBound d_v m (volume.real D_V) B_v δ η L_v N (fillInDistance D_V ys) <
        ‖cauchySpecLp (v_of (fun k ↦ ωs_x k ω)) hD.measure_lt_top.ne -
          rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD.measure_lt_top.ne
            (pointEvalSample ys (v_of (fun k ↦ ωs_x k ω)))‖ ∧
      matrixL2Norm ((N : ℂ)⁻¹ •
        (randomFeatureMatrix ys (fun k ↦ ωs_y k ω) *
          (randomFeatureMatrix ys (fun k ↦ ωs_y k ω)).conjTranspose) - 1) ≤ 2 * η ∧
      IsLipschitzOnSet D_V L_v (fun y ↦
        bestRFModel d_v γ_y (v_of (fun k ↦ ωs_x k ω)).fourierDensity
          (Real.sqrt (rhoNormSq d_v γ_y (v_of (fun k ↦ ωs_x k ω)).fourierDensity) * Real.sqrt N) N
          (fun k ↦ ωs_y k ω) y -
        trainedRFModel (fun k ↦ ωs_y k ω)
          (minNormInterpolant (randomFeatureMatrix ys (fun k ↦ ωs_y k ω))
            (fun j ↦ v_of (fun k ↦ ωs_x k ω) (ys j))) y)} ≤
      3 * δ := by
  have : IsProbabilityMeasure P := hind_y.isProbabilityMeasure
  let X : Ω → (Fin N → Fin d_u → ℝ) := fun ω k ↦ ωs_x k ω
  let Y : Ω → (Fin N → Fin d_v → ℝ) := fun ω k ↦ ωs_y k ω
  have hY_aemeas : AEMeasurable Y P := aemeasurable_pi_iff.mpr fun k ↦ (hlaw_y k).aemeasurable
  let μY : Measure (Fin N → Fin d_v → ℝ) := Measure.pi (fun _ : Fin N ↦ tensorCauchyMeasure d_v γ_y)
  have hmap_Y : Measure.map Y P = μY := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply_of_aemeasurable hY_aemeas (MeasurableSet.univ_pi hs)]
    have hpre : Y ⁻¹' Set.pi Set.univ s = ⋂ k ∈ (Finset.univ : Finset (Fin N)), ωs_y k ⁻¹' s k := by
      ext ω; simp [Y]
    rw [hpre, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_y) Finset.univ fun k _ ↦ hs k]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← (hlaw_y k).map_eq, Measure.map_apply_of_aemeasurable (hlaw_y k).aemeasurable (hs k)]
  have hmap_prod : Measure.map (fun ω ↦ (X ω, Y ω)) P = (Measure.map X P).prod μY := by
    rw [← hmap_Y]
    exact (indepFun_iff_map_prod_eq_prod_map_map hx_aemeas hY_aemeas).mp h_indep_xy
  set bound := cauchyRateBound d_v m (volume.real D_V) B_v δ η L_v N (fillInDistance D_V ys)
  have hbound_nn : 0 ≤ bound :=
    cauchyRateBound_nonneg d_v m (volume.real D_V) B_v δ η L_v N (fillInDistance_nonneg D_V ys)
  let A₀ : Set ((Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ)) :=
    {p | bound ^ 2 < ∫ y in D_V, ‖v_of p.1 y - trainedRFModel p.2
          (minNormInterpolant (randomFeatureMatrix ys p.2) (fun j ↦ v_of p.1 (ys j))) y‖ ^ 2 ∧
        IsLipschitzOnSet D_V L_v (fun y ↦
          bestRFModel d_v γ_y (v_of p.1).fourierDensity
            (Real.sqrt (rhoNormSq d_v γ_y (v_of p.1).fourierDensity) * Real.sqrt N) N p.2 y -
          trainedRFModel p.2
            (minNormInterpolant (randomFeatureMatrix ys p.2) (fun j ↦ v_of p.1 (ys j))) y)}
  let G_le : Set ((Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ)) :=
    {p | matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix ys p.2 * (randomFeatureMatrix ys p.2).conjTranspose) - 1) ≤ 2 * η}
  let A : Set ((Fin N → Fin d_u → ℝ) × (Fin N → Fin d_v → ℝ)) := A₀ ∩ G_le
  have hA_meas : MeasurableSet A :=
    (measurableSet_vSpec_bad_product D_V hD.measure_lt_top.ne bound L_v ys v_of hv_fHat_meas).inter
      (measurableSet_gram_le_product η ys)
  have hE_eq : {ω | bound < ‖cauchySpecLp (v_of (X ω)) hD.measure_lt_top.ne -
        rfRecoveryLp ys (Y ω) hD.measure_lt_top.ne (pointEvalSample ys (v_of (X ω)))‖ ∧
      matrixL2Norm ((N : ℂ)⁻¹ •
        (randomFeatureMatrix ys (Y ω) * (randomFeatureMatrix ys (Y ω)).conjTranspose) - 1) ≤
        2 * η ∧
      IsLipschitzOnSet D_V L_v (fun y ↦
        bestRFModel d_v γ_y (v_of (X ω)).fourierDensity
          (Real.sqrt (rhoNormSq d_v γ_y (v_of (X ω)).fourierDensity) * Real.sqrt N) N (Y ω) y -
        trainedRFModel (Y ω)
          (minNormInterpolant (randomFeatureMatrix ys (Y ω)) (fun j ↦ v_of (X ω) (ys j))) y)} =
      (fun ω ↦ (X ω, Y ω)) ⁻¹' A := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, A, A₀, G_le]
    constructor
    · rintro ⟨hlt, hgr, hlip⟩
      refine ⟨⟨?_, hlip⟩, hgr⟩
      rw [← norm_cauchySpecLp_sub_rfRecoveryLp_sq_eq (v_of (X ω)) ys (Y ω) hD.measure_lt_top.ne]
      exact pow_lt_pow_left₀ hlt hbound_nn two_ne_zero
    · rintro ⟨⟨hlt, hlip⟩, hgr⟩
      refine ⟨?_, hgr, hlip⟩
      rw [← norm_cauchySpecLp_sub_rfRecoveryLp_sq_eq (v_of (X ω)) ys (Y ω)
        hD.measure_lt_top.ne] at hlt
      by_contra hle
      exact absurd (pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp hle) 2) (not_le_of_gt hlt)
  have hXY_aemeas : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hx_aemeas.prodMk hY_aemeas
  have hμX_prob : IsProbabilityMeasure (Measure.map X P) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hx_aemeas MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hμY_prob : IsProbabilityMeasure μY := inferInstance
  have hμY_indep : iIndepFun (fun (k : Fin N) (ξ_y : Fin N → Fin d_v → ℝ) ↦ ξ_y k) μY :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hμY_law : ∀ k : Fin N,
      HasLaw (fun ξ_y : Fin N → Fin d_v → ℝ ↦ ξ_y k) (tensorCauchyMeasure d_v γ_y) μY := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable,
      (measurePreserving_eval (fun _ ↦ tensorCauchyMeasure d_v γ_y) k).map_eq⟩
  have hslice : ∀ ξ : Fin N → Fin d_u → ℝ, μY (Prod.mk ξ ⁻¹' A) ≤ ENNReal.ofReal (3 * δ) := by
    intro ξ
    have hpre_eq : Prod.mk ξ ⁻¹' A =
        {ξ_y : Fin N → Fin d_v → ℝ | bound <
          ‖cauchySpecLp (v_of ξ) hD.measure_lt_top.ne -
            rfRecoveryLp ys ξ_y hD.measure_lt_top.ne (pointEvalSample ys (v_of ξ))‖ ∧
          matrixL2Norm ((N : ℂ)⁻¹ •
            (randomFeatureMatrix ys ξ_y * (randomFeatureMatrix ys ξ_y).conjTranspose) - 1) ≤
            2 * η ∧
          IsLipschitzOnSet D_V L_v (fun y ↦
            bestRFModel d_v γ_y (v_of ξ).fourierDensity
              (Real.sqrt (rhoNormSq d_v γ_y (v_of ξ).fourierDensity) * Real.sqrt N) N ξ_y y -
            trainedRFModel ξ_y
              (minNormInterpolant (randomFeatureMatrix ys ξ_y) (fun j ↦ v_of ξ (ys j))) y)} := by
      ext ξ_y
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, A, A₀, G_le]
      constructor
      · rintro ⟨⟨hlt, hlip⟩, hgr⟩
        refine ⟨?_, hgr, hlip⟩
        rw [← norm_cauchySpecLp_sub_rfRecoveryLp_sq_eq (v_of ξ) ys ξ_y
          hD.measure_lt_top.ne] at hlt
        by_contra hle
        exact absurd (pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp hle) 2) (not_le_of_gt hlt)
      · rintro ⟨hlt, hgr, hlip⟩
        refine ⟨⟨?_, hlip⟩, hgr⟩
        rw [← norm_cauchySpecLp_sub_rfRecoveryLp_sq_eq (v_of ξ) ys ξ_y hD.measure_lt_top.ne]
        exact pow_lt_pow_left₀ hlt hbound_nn two_ne_zero
    have hreal : μY.real (Prod.mk ξ ⁻¹' A) ≤ 3 * δ := by
      rw [hpre_eq]
      exact probReal_norm_cauchySpecLp_sub_rfRecovery_gt_le_on_good_gram (v_of ξ) hD hD_meas
        (hv_B ξ) hm hN hδ0 hδ1 hη0 hη1 hL_v ys hys hμY_indep hμY_law
    rw [← ENNReal.ofReal_toReal (measure_ne_top μY (Prod.mk ξ ⁻¹' A)), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hreal
  have hmeas_prod : ((Measure.map X P).prod μY) A ≤ ENNReal.ofReal (3 * δ) := by
    rw [Measure.prod_apply hA_meas]
    calc
      ∫⁻ ξ, μY (Prod.mk ξ ⁻¹' A) ∂(Measure.map X P)
        ≤ ∫⁻ _, ENNReal.ofReal (3 * δ) ∂(Measure.map X P) := lintegral_mono hslice
      _ = ENNReal.ofReal (3 * δ) := by simp
  change P.real {ω | bound < ‖cauchySpecLp (v_of (X ω)) hD.measure_lt_top.ne -
        rfRecoveryLp ys (Y ω) hD.measure_lt_top.ne (pointEvalSample ys (v_of (X ω)))‖ ∧
      matrixL2Norm ((N : ℂ)⁻¹ •
        (randomFeatureMatrix ys (Y ω) * (randomFeatureMatrix ys (Y ω)).conjTranspose) - 1) ≤
        2 * η ∧
      IsLipschitzOnSet D_V L_v (fun y ↦
        bestRFModel d_v γ_y (v_of (X ω)).fourierDensity
          (Real.sqrt (rhoNormSq d_v γ_y (v_of (X ω)).fourierDensity) * Real.sqrt N) N (Y ω) y -
        trainedRFModel (Y ω)
          (minNormInterpolant (randomFeatureMatrix ys (Y ω)) (fun j ↦ v_of (X ω) (ys j))) y)} ≤
    3 * δ
  rw [hE_eq, Measure.real, ← Measure.map_apply_of_aemeasurable hXY_aemeas hA_meas, hmap_prod]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas_prod

/-- **Random-target `L²(D_V)` convergence rate bound on the Lipschitz event.**
Given `0 < m`, `56 η⁻² m log(2 m / δ) ≤ N`, independent feature families `ωs_x` and `ωs_y`, and a
measurable `ωs_x`-dependent target `v_of (fun k ↦ ωs_x k ω) : CauchyFeatureSpec d_v γ_y` with
`‖v_of ξ‖_ρ ≤ B_v`, the joint error and Lipschitz event has probability at most `4 * δ`. -/
theorem probReal_norm_vSpec_sub_rfRecovery_gt_le_on_event
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_v m N : ℕ} {γ_y : ℝ≥0}
    (v_of : (Fin N → Fin d_u → ℝ) → CauchyFeatureSpec d_v γ_y)
    (hv_fHat_meas : Measurable (Function.uncurry fun ξ ω' ↦ (v_of ξ).fourierDensity ω'))
    {B_v K_y δ η L_v : ℝ} {D_V : Set (Fin d_v → ℝ)}
    (hD : IsCompact D_V) (hD_meas : MeasurableSet D_V)
    (hv_B : ∀ ξ : Fin N → Fin d_u → ℝ,
      rhoNormSq d_v γ_y (v_of ξ).fourierDensity ≤ B_v ^ 2)
    (hm : 0 < m) (hN : 0 < N) (hKy : 0 < K_y) (hγy : γ_y ≠ 0)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : 2 * η < 1)
    (hL_v : 0 ≤ L_v) (ys : Fin m → Fin d_v → ℝ) (hys : ∀ j : Fin m, ys j ∈ D_V)
    (hsep_y : IsSeparatedPoints K_y ys)
    (hcondNy : 56 * η⁻¹ ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ) / δ) ≤ (N : ℝ))
    (hcondγy : K_y⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ_y : ℝ))
    {ωs_x : Fin N → Ω → Fin d_u → ℝ} {ωs_y : Fin N → Ω → Fin d_v → ℝ}
    (hx_aemeas : AEMeasurable (fun ω k ↦ ωs_x k ω) P)
    (hind_y : iIndepFun ωs_y P)
    (hlaw_y : ∀ k : Fin N, HasLaw (ωs_y k) (tensorCauchyMeasure d_v γ_y) P)
    (h_indep_xy : IndepFun (fun ω k ↦ ωs_x k ω) (fun ω k ↦ ωs_y k ω) P) :
    P.real {ω | cauchyRateBound d_v m (volume.real D_V) B_v δ η L_v N (fillInDistance D_V ys) <
        ‖cauchySpecLp (v_of (fun k ↦ ωs_x k ω)) hD.measure_lt_top.ne -
          rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD.measure_lt_top.ne
            (pointEvalSample ys (v_of (fun k ↦ ωs_x k ω)))‖ ∧
      IsLipschitzOnSet D_V L_v (fun y ↦
        bestRFModel d_v γ_y (v_of (fun k ↦ ωs_x k ω)).fourierDensity
          (Real.sqrt (rhoNormSq d_v γ_y (v_of (fun k ↦ ωs_x k ω)).fourierDensity) * Real.sqrt N) N
          (fun k ↦ ωs_y k ω) y -
        trainedRFModel (fun k ↦ ωs_y k ω)
          (minNormInterpolant (randomFeatureMatrix ys (fun k ↦ ωs_y k ω))
            (fun j ↦ v_of (fun k ↦ ωs_x k ω) (ys j))) y)} ≤
      4 * δ := by
  have : IsProbabilityMeasure P := hind_y.isProbabilityMeasure
  have hη_lt1 : η < 1 := by linarith
  let E_good : Set Ω := {ω | cauchyRateBound d_v m (volume.real D_V) B_v δ η L_v N
      (fillInDistance D_V ys) <
      ‖cauchySpecLp (v_of (fun k ↦ ωs_x k ω)) hD.measure_lt_top.ne -
        rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD.measure_lt_top.ne
          (pointEvalSample ys (v_of (fun k ↦ ωs_x k ω)))‖ ∧
    matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix ys (fun k ↦ ωs_y k ω) *
        (randomFeatureMatrix ys (fun k ↦ ωs_y k ω)).conjTranspose) - 1) ≤ 2 * η ∧
    IsLipschitzOnSet D_V L_v (fun y ↦
      bestRFModel d_v γ_y (v_of (fun k ↦ ωs_x k ω)).fourierDensity
        (Real.sqrt (rhoNormSq d_v γ_y (v_of (fun k ↦ ωs_x k ω)).fourierDensity) * Real.sqrt N) N
        (fun k ↦ ωs_y k ω) y -
      trainedRFModel (fun k ↦ ωs_y k ω)
        (minNormInterpolant (randomFeatureMatrix ys (fun k ↦ ωs_y k ω))
          (fun j ↦ v_of (fun k ↦ ωs_x k ω) (ys j))) y)}
  let E_gram : Set Ω := {ω | 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
    (randomFeatureMatrix ys (fun k ↦ ωs_y k ω) *
      (randomFeatureMatrix ys (fun k ↦ ωs_y k ω)).conjTranspose) - 1)}
  have hsub : {ω | cauchyRateBound d_v m (volume.real D_V) B_v δ η L_v N (fillInDistance D_V ys) <
      ‖cauchySpecLp (v_of (fun k ↦ ωs_x k ω)) hD.measure_lt_top.ne -
        rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD.measure_lt_top.ne
          (pointEvalSample ys (v_of (fun k ↦ ωs_x k ω)))‖ ∧
      IsLipschitzOnSet D_V L_v (fun y ↦
        bestRFModel d_v γ_y (v_of (fun k ↦ ωs_x k ω)).fourierDensity
          (Real.sqrt (rhoNormSq d_v γ_y (v_of (fun k ↦ ωs_x k ω)).fourierDensity) * Real.sqrt N) N
          (fun k ↦ ωs_y k ω) y -
        trainedRFModel (fun k ↦ ωs_y k ω)
          (minNormInterpolant (randomFeatureMatrix ys (fun k ↦ ωs_y k ω))
            (fun j ↦ v_of (fun k ↦ ωs_x k ω) (ys j))) y)} ⊆
      E_good ∪ E_gram := by
    intro ω ⟨hlt, hlip⟩
    by_cases hgt : 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
        (randomFeatureMatrix ys (fun k ↦ ωs_y k ω) *
          (randomFeatureMatrix ys (fun k ↦ ωs_y k ω)).conjTranspose) - 1)
    · exact Or.inr hgt
    · exact Or.inl ⟨hlt, not_lt.mp hgt, hlip⟩
  have hP_good := probReal_norm_vSpec_sub_rfRecovery_gt_le_on_good_gram v_of hv_fHat_meas hD
    hD_meas hv_B hm hN hδ0 hδ1 hη0 hη1 hL_v ys hys hx_aemeas hind_y hlaw_y
    h_indep_xy
  have hP_gram := probReal_randomFeatureGram_sub_one_gt_le_half_of_fiftySix hN hKy hγy hδ0
    hδ1 hη0 hη_lt1 hsep_y hcondNy hcondγy hind_y hlaw_y
  have hmono := measureReal_mono (μ := P) hsub
  have hu := measureReal_union_le (μ := P) E_good E_gram
  linarith

end RandomTargetRate

end Papers.arxiv_2503_00300
