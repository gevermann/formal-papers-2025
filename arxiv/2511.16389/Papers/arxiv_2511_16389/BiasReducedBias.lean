module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Birke, Tim Greger, "Bias Reduction
   for nonparametric Estimators applied to functional Data Analysis", arXiv:2511.16389 (v1),
   https://arxiv.org/abs/2511.16389. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16389.GeneralBiasReduction
public import Papers.arxiv_2511_16389.SingleBandwidthSpecializations
public import Papers.arxiv_2511_16389.SingleBandwidthCorollaries

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Second-Order and OLS Bias-Reduced Functional Bias Expansions

Formalizes the second-order single-bandwidth functional bias expansion, the bias-reduction
theorem for general and one-parameter OLS weights (Theorem 3.3, `\label{TheoBias}`), its
specializations to regression, conditional CDF, and conditional density estimation
(Corollary 3.4, `\label{cor:biasred}`), and the two-parameter simultaneous bias-reduced
conditional density expansion (Lemma 3.6, `\label{lemma}`) of Birke and Greger
(`arXiv:2511.16389v1`) in Lean with standard axioms.

## Source correspondence

From `biasreduct_check.2_eingereicht.tex` (`arXiv:2511.16389v1`):
- Theorem 3.3 (`\label{TheoBias}`, lines 399--407, 734--757):
  `bias_functionalKernelEst_secondOrder`, `bias_biasReducedEst`, `bias_biasReducedFunctionalEst`.
- Corollary 3.4 (`\label{cor:biasred}`, lines 409--429):
  `bias_biasReducedRegEst`, `bias_biasReducedCdfEst`, `bias_biasReducedDensEst`.
- Lemma 3.6 (`\label{lemma}`, lines 441--447, 768--787): `bias_biasReducedDensTwoParamEst`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics ENNReal NNReal Matrix

namespace Papers.arxiv_2511_16389

/-! ### 1. Second-Order Single-Bandwidth Functional Bias Expansion -/

section SecondOrderSingleBandwidth

/-- Private second-order Taylor remainder bound for a function $\varphi : \mathbb{R} \to \mathbb{R}$
differentiable on $[0, \delta_1)$ with $\varphi(0) = 0$ and right derivatives
$\varphi'_0, \varphi''_0$
at $0$. -/
private lemma secondOrder_taylor_bound_of_hasDerivWithinAt {φ : ℝ → ℝ} {φ'₀ φ''₀ δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) (hφ0 : φ 0 = 0)
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ico 0 δ₁))
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hφ_deriv2 : HasDerivWithinAt (derivWithin φ (Set.Ici 0)) φ''₀ (Set.Ici 0) 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ,
      |φ s - φ'₀ * s - (1 / 2) * φ''₀ * s ^ 2| ≤ ε * s ^ 2 := by
  have hd0 : derivWithin φ (Set.Ici 0) 0 = φ'₀ :=
    hφ_deriv.derivWithin (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici)
  have hslope2 : Tendsto (slope (derivWithin φ (Set.Ici 0)) 0) (𝓝[Set.Ioi 0] 0) (𝓝 φ''₀) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hφ_deriv2
    have heq : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := Set.ext fun x ↦
      ⟨fun hx ↦ lt_of_le_of_ne hx.1 (Ne.symm hx.2), fun hx ↦ ⟨hx.le, hx.ne'⟩⟩
    rwa [heq] at h1
  intro ε hε
  obtain ⟨δ₂, hδ₂_pos, hδ₂_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope2 ε hε
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂_pos
  refine ⟨δ, hδ_pos, fun s hs ↦ ?_⟩
  let ψ : ℝ → ℝ := fun t ↦ φ t - φ'₀ * t - (1 / 2) * φ''₀ * t ^ 2
  have hψ0 : ψ 0 = 0 := by simp [ψ, hφ0]
  have hsub : Set.Icc (0 : ℝ) s ⊆ Set.Ico 0 δ₁ := fun t ht ↦
    ⟨ht.1, ht.2.trans_lt (hs.2.trans_le (min_le_left _ _))⟩
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 s) :=
    ((hφ_diff.continuousOn.mono hsub).sub (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul (continuousOn_id.pow 2))
  have hψ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) s,
      HasDerivAt ψ (derivWithin φ (Set.Ici 0) t - φ'₀ - φ''₀ * t) t := by
    intro t ht
    have ht_Ico : t ∈ Set.Ico (0 : ℝ) δ₁ := hsub ⟨ht.1.le, ht.2.le⟩
    have hd_at : HasDerivAt φ (deriv φ t) t :=
      ((hφ_diff t ht_Ico).differentiableAt (Ico_mem_nhds ht.1 ht_Ico.2)).hasDerivAt
    have hdw_eq : derivWithin φ (Set.Ici 0) t = deriv φ t :=
      hd_at.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.1.le)
    rw [hdw_eq]
    have hlin : HasDerivAt (fun x : ℝ ↦ φ'₀ * x) (φ'₀ * 1) t :=
      (hasDerivAt_id t).const_mul φ'₀
    have hquad : HasDerivAt (fun x : ℝ ↦ (1 / 2) * φ''₀ * x ^ 2)
        ((1 / 2) * φ''₀ * (2 * t ^ 1 * 1)) t :=
      ((hasDerivAt_id t).pow 2).const_mul ((1 / 2) * φ''₀)
    exact ((hd_at.sub hlin).sub hquad).congr_deriv (by ring)
  have hg_cont : ContinuousOn (fun t : ℝ ↦ t ^ 2) (Set.Icc 0 s) := continuousOn_id.pow 2
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) s, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t :=
    fun t _ ↦ ((hasDerivAt_id t).pow 2).congr_deriv (by simp [mul_comm])
  obtain ⟨c, hc, hcmv⟩ := exists_ratio_hasDerivAt_eq_ratio_slope ψ
    (fun t ↦ derivWithin φ (Set.Ici 0) t - φ'₀ - φ''₀ * t) hs.1 hψ_cont hψ_deriv
    (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ 2 * t) hg_cont hg_deriv
  rw [hψ0, sub_zero, zero_pow two_ne_zero, sub_zero] at hcmv
  have hc_dist : dist c 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact hc.2.trans (hs.2.trans_le (min_le_right _ _))
  have hc_bound := hδ₂_bound hc.1 hc_dist
  rw [Real.dist_eq, slope_def_field, hd0, sub_zero, div_sub' hc.1.ne', abs_div,
    abs_of_pos hc.1, div_lt_iff₀ hc.1, mul_comm c φ''₀] at hc_bound
  have h2c : 0 < 2 * c := mul_pos two_pos hc.1
  have habs_eq : (2 * c) * |ψ s| = s ^ 2 * |derivWithin φ (Set.Ici 0) c - φ'₀ - φ''₀ * c| := by
    rw [← abs_of_pos h2c, ← abs_mul, ← abs_of_nonneg (sq_nonneg s), ← abs_mul,
      mul_comm (2 * c), hcmv]
  have hle : (2 * c) * |ψ s| ≤ (2 * c) * (ε * s ^ 2) := by
    calc (2 * c) * |ψ s|
        = s ^ 2 * |derivWithin φ (Set.Ici 0) c - φ'₀ - φ''₀ * c| := habs_eq
      _ ≤ s ^ 2 * (ε * c) := mul_le_mul_of_nonneg_left hc_bound.le (sq_nonneg s)
      _ = ε * c * s ^ 2 := by ring
      _ ≤ 2 * (ε * c * s ^ 2) := by
          have hc_pos : 0 < c := hc.1
          have : 0 ≤ ε * c * s ^ 2 := by positivity
          linarith
      _ = (2 * c) * (ε * s ^ 2) := by ring
  exact le_of_mul_le_mul_left hle h2c

/-- Private helper deriving `IntegrableOn τ₀ (Set.Icc 0 1) volume` from pointwise convergence
of `smallBallRatio` on `[0, 1]`. -/
private lemma integrableOn_limit_smallBallRatio {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → E} {χ : E}
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) {τ₀ : ℝ → ℝ}
    (hτ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (h n) s) atTop (𝓝 (τ₀ s))) :
    IntegrableOn τ₀ (Set.Icc 0 1) volume := by
  have hmeas : AEStronglyMeasurable τ₀ (volume.restrict (Set.Icc 0 1)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (measurable_smallBallRatio P X₀ χ (hh n).le).aestronglyMeasurable.restrict)
      ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun s hs ↦ hτ s hs))
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine .of_forall fun s hs ↦ ?_
  have hnn : 0 ≤ τ₀ s := ge_of_tendsto' (hτ s hs) fun n ↦ smallBallRatio_nonneg P X₀ χ (h n) s
  have hle : τ₀ s ≤ 1 := le_of_tendsto' (hτ s hs) fun n ↦
    smallBallRatio_le_one P X₀ χ (hh n).le hs.2
  rw [Real.norm_of_nonneg hnn]
  exact hle

/-- Private uniform Lipschitz bound on `kernelMomentZero` and `kernelMomentOne` in $L^1([0, 1])$. -/
private lemma exists_uniform_moment_lip_const {K : ℝ → ℝ} (hK : IsOneSidedKernel K) :
    ∃ C ≥ 0, ∀ {τ₁ τ₂ : ℝ → ℝ},
      IntegrableOn τ₁ (Set.Icc 0 1) volume → IntegrableOn τ₂ (Set.Icc 0 1) volume →
      |kernelMomentOne K τ₁ - kernelMomentOne K τ₂| ≤
          C * ∫ s in Set.Icc (0 : ℝ) 1, |τ₁ s - τ₂ s| ∧
        |kernelMomentZero K τ₁ - kernelMomentZero K τ₂| ≤
          C * ∫ s in Set.Icc (0 : ℝ) 1, |τ₁ s - τ₂ s| := by
  obtain ⟨B, hB0, hB⟩ := hK.deriv_bdd_Ioo
  refine ⟨2 * K 0 + B, by linarith [hK.pos_zero], fun {τ₁ τ₂} hτ₁ hτ₂ ↦ ?_⟩
  have hnull : volume ({0, 1} : Set ℝ) = 0 :=
    measure_union_null (measure_singleton 0) (measure_singleton 1)
  let C := 2 * K 0 + B
  have hbound : ∀ ψ : ℝ → ℝ, Measurable ψ → (∀ s ∈ Set.Ioo (0 : ℝ) 1, |ψ s| ≤ C) →
      |(∫ s in Set.Icc (0 : ℝ) 1, ψ s * τ₁ s) - ∫ s in Set.Icc (0 : ℝ) 1, ψ s * τ₂ s| ≤
        C * ∫ s in Set.Icc (0 : ℝ) 1, |τ₁ s - τ₂ s| := by
    intro ψ hψ hψC
    have hint_mul : ∀ τ : ℝ → ℝ, IntegrableOn τ (Set.Icc 0 1) volume →
        IntegrableOn (fun s ↦ ψ s * τ s) (Set.Icc 0 1) volume := fun τ hτ ↦ by
      refine (hτ.norm.const_mul C).mono' (hψ.aestronglyMeasurable.mul hτ.aestronglyMeasurable) ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs01 hs
      have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hs.1 (fun h ↦ hs01 (by simp [← h])),
          lt_of_le_of_ne hs.2 (fun h ↦ hs01 (by simp [h]))⟩
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hψC s hs_Ioo) (abs_nonneg _)
    rw [← integral_sub (hint_mul τ₁ hτ₁) (hint_mul τ₂ hτ₂)]
    have hae_le : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        |ψ s * τ₁ s - ψ s * τ₂ s| ≤ C * |τ₁ s - τ₂ s| := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs01 hs
      have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hs.1 (fun h ↦ hs01 (by simp [← h])),
          lt_of_le_of_ne hs.2 (fun h ↦ hs01 (by simp [h]))⟩
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (hψC s hs_Ioo) (abs_nonneg _)
    calc |∫ s in Set.Icc (0 : ℝ) 1, (ψ s * τ₁ s - ψ s * τ₂ s)|
        ≤ ∫ s in Set.Icc (0 : ℝ) 1, |ψ s * τ₁ s - ψ s * τ₂ s| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm fun s ↦ ψ s * τ₁ s - ψ s * τ₂ s
      _ ≤ ∫ s in Set.Icc (0 : ℝ) 1, C * |τ₁ s - τ₂ s| :=
          integral_mono_ae ((hint_mul τ₁ hτ₁).sub (hint_mul τ₂ hτ₂)).norm
            ((hτ₁.sub hτ₂).norm.const_mul C) hae_le
      _ = C * ∫ s in Set.Icc (0 : ℝ) 1, |τ₁ s - τ₂ s| := integral_const_mul C _
  refine ⟨?_, ?_⟩
  · rw [kernelMomentOne_apply, kernelMomentOne_apply, sub_sub_sub_cancel_left, abs_sub_comm]
    exact hbound (deriv K) (measurable_deriv K) fun s hs ↦
      (hB s hs).trans (by dsimp [C]; linarith [hK.pos_zero])
  · rw [kernelMomentZero_apply, kernelMomentZero_apply, sub_sub_sub_cancel_left, abs_sub_comm]
    exact hbound (fun s ↦ K s + s * deriv K s)
      (hK.measurable.add (measurable_id.mul (measurable_deriv K))) fun s hs ↦ by
        calc |K s + s * deriv K s|
            ≤ K s + s * |deriv K s| := (abs_add_le _ _).trans <| by
              rw [abs_of_nonneg (hK.nonneg s), abs_mul, abs_of_pos hs.1]
          _ ≤ K 0 + 1 * B := add_le_add (hK.le_zero s)
              (mul_le_mul hs.2.le (hB s hs) (abs_nonneg _) zero_le_one)
          _ ≤ C := by dsimp [C]; linarith [hK.pos_zero]

/-- Private helper proving integrability of `φ(‖X₀ - χ‖) * K(‖X₀ - χ‖/r)` when `|φ t| ≤ M * r`
on `(0, r]`. -/
private lemma integrable_radial_mul_kernel {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → E} (hX₀ : Measurable X₀) {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ_meas : Measurable φ) (χ : E) {r M : ℝ} (hr : 0 < r)
    (hM : 0 ≤ M) (hφ_bdd : ∀ s, 0 < s → s ≤ r → |φ s| ≤ M * r) :
    Integrable (fun ω ↦ φ (‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / r)) P := by
  have hK0 := hK.pos_zero
  have hN : Measurable (fun ω ↦ ‖X₀ ω - χ‖) :=
    (continuous_sub_right χ).norm.measurable.comp hX₀
  have hKω : Measurable (fun ω ↦ K (‖X₀ ω - χ‖ / r)) := hK.measurable.comp (hN.div_const r)
  refine Integrable.of_bound ((hφ_meas.comp hN).mul hKω).aestronglyMeasurable
    (M * r * K 0) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
  by_cases hω : ‖X₀ ω - χ‖ ≤ r
  · have hφ_le : |φ (‖X₀ ω - χ‖)| ≤ M * r := by
      rcases (norm_nonneg (X₀ ω - χ)).eq_or_lt with hs0 | hs_pos
      · rw [← hs0, hφ0, abs_zero]; positivity
      · exact hφ_bdd _ hs_pos hω
    exact mul_le_mul hφ_le (hK.le_zero _) (hK.nonneg _) (by positivity)
  · rw [hK.1 _ (fun hm ↦ hω ((div_le_one hr).mp hm.2)), mul_zero]; positivity

/-- Second-order oracle radial bias expansion helper for functional kernel denominators. -/
theorem oracle_radial_bias_secondOrder_isLittleO {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} (hX₀ : Measurable X₀) {K : ℝ → ℝ}
    (hK : IsOneSidedKernel K) {mΦ : E → ℝ} {χ : E} {h : ℕ → ℝ}
    (hb : BandwidthSmallBallCond P X₀ χ h) {τ₀ : ℝ → ℝ}
    (hτ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (h n) s) atTop (𝓝 (τ₀ s)))
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ mΦ χ φ) {φ'₀ φ''₀ δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) (hφ_diff : DifferentiableOn ℝ φ (Set.Ico 0 δ₁))
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hφ_deriv2 : HasDerivWithinAt (derivWithin φ (Set.Ici 0)) φ''₀ (Set.Ici 0) 0)
    (hτ_rate : (fun n ↦
      φ'₀ * ∫ s in Set.Icc (0 : ℝ) 1, |smallBallRatio P X₀ χ (h n) s - τ₀ s|) =o[atTop] h) :
    (fun n ↦
      (∫ ω, (mΦ (X₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) -
      (φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n +
        (1 / 2) * φ''₀ * (kernelMomentThree K τ₀ / kernelMomentOne K τ₀) * h n ^ 2))
      =o[atTop] (fun n ↦ h n ^ 2) := by
  have hτ_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ τ₀ s := fun s hs ↦
    ge_of_tendsto' (hτ s hs) fun n ↦ smallBallRatio_nonneg P X₀ χ (h n) s
  have hτ_int : IntegrableOn τ₀ (Set.Icc 0 1) volume :=
    integrableOn_limit_smallBallRatio (P := P) (χ := χ) hb.1 hτ
  have hM1_pos : 0 < kernelMomentOne K τ₀ := kernelMomentOne_pos hK hτ_nn
  have hK0_pos : 0 < K 0 := hK.pos_zero
  have hK1_pos : 0 < K 1 := hK.2.2.1
  let num₁ : ℕ → ℝ := fun n ↦
    (∫ ω, (‖X₀ ω - χ‖ / h n) * K (‖X₀ ω - χ‖ / h n) ∂P) / smallBallProb P X₀ χ (h n)
  let num₂ : ℕ → ℝ := fun n ↦
    (∫ ω, (‖X₀ ω - χ‖ / h n) ^ 2 * K (‖X₀ ω - χ‖ / h n) ∂P) / smallBallProb P X₀ χ (h n)
  let den : ℕ → ℝ := fun n ↦
    (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) / smallBallProb P X₀ χ (h n)
  have hquot₂_lim : Tendsto (fun n ↦ num₂ n / den n) atTop
      (𝓝 (kernelMomentThree K τ₀ / kernelMomentOne K τ₀)) :=
    (tendsto_integral_sq_norm_mul_kernel_div_smallBallProb (P := P) (χ := χ) hX₀ hK hb hτ).div
      (tendsto_integral_kernel_div_smallBallProb (P := P) (χ := χ) hX₀ hK hb hτ) hM1_pos.ne'
  obtain ⟨C_mom, hC_mom_nn, hmom_lip⟩ := exists_uniform_moment_lip_const hK
  let C_q : ℝ := C_mom * (kernelMomentOne K τ₀ + |kernelMomentZero K τ₀|) / K 1 ^ 2
  have hCq_nn : 0 ≤ C_q := div_nonneg (mul_nonneg hC_mom_nn (by positivity)) (sq_nonneg _)
  have hquot₁_bound : ∀ᶠ n in atTop,
      |φ'₀ * (num₁ n / den n - kernelMomentZero K τ₀ / kernelMomentOne K τ₀)| ≤
        C_q * (|φ'₀| * ∫ s in Set.Icc (0 : ℝ) 1, |smallBallRatio P X₀ χ (h n) s - τ₀ s|) := by
    filter_upwards [hb.eventually_smallBallProb_pos] with n ⟨_, hL⟩
    have hτn_int : IntegrableOn (smallBallRatio P X₀ χ (h n)) (Set.Icc 0 1) volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        (measurable_smallBallRatio P X₀ χ (hb.1 n).le).aestronglyMeasurable.restrict
        ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun s hs ↦ by
          rw [Real.norm_of_nonneg (smallBallRatio_nonneg _ _ _ _ _)]
          exact smallBallRatio_le_one P X₀ χ (hb.1 n).le hs.2))
    have hnum₁_eq : num₁ n = kernelMomentZero K (smallBallRatio P X₀ χ (h n)) :=
      integral_norm_mul_kernel_div_smallBallProb (P := P) (χ := χ) hX₀ hK (hb.1 n) hL
    have hden_eq : den n = kernelMomentOne K (smallBallRatio P X₀ χ (h n)) :=
      integral_kernel_div_smallBallProb (P := P) (χ := χ) hX₀ hK (hb.1 n) hL
    have hden_ge : K 1 ≤ den n := by
      rw [hden_eq]; exact le_kernelMomentOne hK fun s _ ↦ smallBallRatio_nonneg P X₀ χ (h n) s
    have hden_pos : 0 < den n := hK1_pos.trans_le hden_ge
    obtain ⟨h1, h2⟩ := hmom_lip hτn_int hτ_int
    rw [hnum₁_eq, hden_eq, abs_mul]
    set a₁ := kernelMomentZero K (smallBallRatio P X₀ χ (h n))
    set b₁ := kernelMomentOne K (smallBallRatio P X₀ χ (h n))
    set a₀ := kernelMomentZero K τ₀
    set b₀ := kernelMomentOne K τ₀
    have hb₁_pos : 0 < b₁ := hden_eq ▸ hden_pos
    set I := ∫ s in Set.Icc (0 : ℝ) 1, |smallBallRatio P X₀ χ (h n) s - τ₀ s|
    have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
    have hdiff : a₁ / b₁ - a₀ / b₀ = ((a₁ - a₀) * b₀ - a₀ * (b₁ - b₀)) / (b₁ * b₀) := by
      field_simp [hb₁_pos.ne', hM1_pos.ne']; ring
    have habs_diff : |a₁ / b₁ - a₀ / b₀| ≤ C_q * I := by
      rw [hdiff, abs_div, abs_of_pos (mul_pos hb₁_pos hM1_pos)]
      have hnum_le : |(a₁ - a₀) * b₀ - a₀ * (b₁ - b₀)| ≤ C_mom * (b₀ + |a₀|) * I := by
        calc |(a₁ - a₀) * b₀ - a₀ * (b₁ - b₀)|
            ≤ |(a₁ - a₀) * b₀| + |a₀ * (b₁ - b₀)| := abs_sub _ _
          _ = |a₁ - a₀| * b₀ + |a₀| * |b₁ - b₀| := by rw [abs_mul, abs_mul, abs_of_pos hM1_pos]
          _ ≤ (C_mom * I) * b₀ + |a₀| * (C_mom * I) := add_le_add
              (mul_le_mul_of_nonneg_right h2 hM1_pos.le)
              (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
          _ = C_mom * (b₀ + |a₀|) * I := by ring
      have hden_le : K 1 ^ 2 ≤ b₁ * b₀ := by
        have hb₀_ge : K 1 ≤ b₀ := le_kernelMomentOne hK hτ_nn
        have hb₁_ge : K 1 ≤ b₁ := hden_eq ▸ hden_ge
        nlinarith [hK1_pos]
      have hCq_eq : C_q * I = (C_mom * (b₀ + |a₀|) * I) / K 1 ^ 2 := by
        dsimp only [C_q, a₀, b₀]; ring
      exact (div_le_div₀ (mul_nonneg (mul_nonneg hC_mom_nn (by positivity)) hI_nn)
        hnum_le (sq_pos_of_pos hK1_pos) hden_le).trans_eq hCq_eq.symm
    calc |φ'₀| * |a₁ / b₁ - a₀ / b₀|
        ≤ |φ'₀| * (C_q * I) := mul_le_mul_of_nonneg_left habs_diff (abs_nonneg _)
      _ = C_q * (|φ'₀| * I) := by ring
  have hterm2_o : (fun n ↦ φ'₀ * (num₁ n / den n - kernelMomentZero K τ₀ / kernelMomentOne K τ₀) *
      h n) =o[atTop] (fun n ↦ h n ^ 2) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hrate' := Asymptotics.isLittleO_iff.mp hτ_rate (show 0 < c / (C_q + 1) by positivity)
    filter_upwards [hquot₁_bound, hrate'] with n hqb hrt
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _),
      abs_of_pos (hb.1 n)] at hrt
    rw [abs_mul] at hqb
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hb.1 n),
      abs_of_nonneg (sq_nonneg (h n))]
    calc |φ'₀| * |num₁ n / den n - kernelMomentZero K τ₀ / kernelMomentOne K τ₀| * h n
        ≤ (C_q * (|φ'₀| * ∫ s in Set.Icc (0 : ℝ) 1,
            |smallBallRatio P X₀ χ (h n) s - τ₀ s|)) * h n :=
          mul_le_mul_of_nonneg_right hqb (hb.1 n).le
      _ = C_q * ((|φ'₀| * ∫ s in Set.Icc (0 : ℝ) 1,
            |smallBallRatio P X₀ χ (h n) s - τ₀ s|) * h n) := by ring
      _ ≤ C_q * ((c / (C_q + 1)) * h n * h n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrt (hb.1 n).le) hCq_nn
      _ ≤ c * h n ^ 2 := by
          have h1 : C_q * (c / (C_q + 1)) ≤ c := by
            calc C_q * (c / (C_q + 1)) = c * (C_q / (C_q + 1)) := by ring
              _ ≤ c * 1 := mul_le_mul_of_nonneg_left
                  ((div_le_one (by linarith)).mpr (by linarith)) hc.le
              _ = c := mul_one c
          nlinarith [sq_nonneg (h n)]
  have hterm3_o : (fun n ↦ (1 / 2) * φ''₀ *
      (num₂ n / den n - kernelMomentThree K τ₀ / kernelMomentOne K τ₀) * h n ^ 2) =o[atTop]
      (fun n ↦ h n ^ 2) := by
    have hlim0 : Tendsto (fun n ↦ (1 / 2) * φ''₀ *
        (num₂ n / den n - kernelMomentThree K τ₀ / kernelMomentOne K τ₀)) atTop (𝓝 0) := by
      have hsub := hquot₂_lim.sub
        (tendsto_const_nhds (x := kernelMomentThree K τ₀ / kernelMomentOne K τ₀))
      rw [sub_self] at hsub
      simpa using (tendsto_const_nhds (x := (1 / 2) * φ''₀)).mul hsub
    simpa [mul_one] using (Asymptotics.isLittleO_const_iff (c := (1 : ℝ)) one_ne_zero).mpr hlim0
      |>.mul_isBigO (Asymptotics.isBigO_refl (fun n ↦ h n ^ 2) atTop)
  have htaylor := secondOrder_taylor_bound_of_hasDerivWithinAt hδ₁ hrad.1 hφ_diff hφ_deriv hφ_deriv2
  have hterm1_o : (fun n ↦
      (∫ ω, (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖ - (1 / 2) * φ''₀ * ‖X₀ ω - χ‖ ^ 2) *
        K (‖X₀ ω - χ‖ / h n) ∂P) /
      (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P)) =o[atTop] (fun n ↦ h n ^ 2) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ_pos, hδ_bound⟩ := htaylor c hc
    filter_upwards [hb.eventually_smallBallProb_pos,
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hb.2.1 δ hδ_pos)] with n ⟨_, hL⟩ hh_lt
    have hh : 0 < h n := hb.1 n
    have hh_lt_δ : h n < δ := by
      have hd : dist (h n) 0 < δ := hh_lt
      rwa [Real.dist_eq, sub_zero, abs_of_pos hh] at hd
    have hK_bds := integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK hh
    have hμK_pos : 0 < ∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P := (mul_pos hK1_pos hL).trans_le hK_bds.1
    obtain ⟨hK_int, _, _⟩ := integrable_kernel_moments_omega (P := P) hX₀ hK χ hh
    have hrem_int := integrable_radial_mul_kernel (P := P) hX₀ hK
      (by simp [hrad.1])
      (((hrad.2.1.sub (measurable_id.const_mul φ'₀)).sub
        ((measurable_id.pow_const 2).const_mul ((1 / 2) * φ''₀))))
      χ hh (by positivity : 0 ≤ c * h n) fun s hs_pos hs_le ↦ by
        calc |φ s - φ'₀ * s - 1 / 2 * φ''₀ * s ^ 2|
            ≤ c * s ^ 2 := hδ_bound s ⟨hs_pos, hs_le.trans_lt hh_lt_δ⟩
          _ ≤ (c * h n) * h n := by
              have hsq : s ^ 2 ≤ h n ^ 2 :=
                sq_le_sq.mpr (by rw [abs_of_pos hs_pos, abs_of_pos hh]; exact hs_le)
              calc c * s ^ 2 ≤ c * h n ^ 2 := mul_le_mul_of_nonneg_left hsq hc.le
                _ = (c * h n) * h n := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (h n)), abs_div,
      abs_of_pos hμK_pos, div_le_iff₀ hμK_pos]
    calc |∫ ω, (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖ - (1 / 2) * φ''₀ * ‖X₀ ω - χ‖ ^ 2) *
            K (‖X₀ ω - χ‖ / h n) ∂P|
        ≤ ∫ ω, |(φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖ - (1 / 2) * φ''₀ * ‖X₀ ω - χ‖ ^ 2) *
            K (‖X₀ ω - χ‖ / h n)| ∂P := by
          have hni : ‖∫ ω, (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖ -
                (1 / 2) * φ''₀ * ‖X₀ ω - χ‖ ^ 2) * K (‖X₀ ω - χ‖ / h n) ∂P‖ ≤
              ∫ ω, ‖(φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖ -
                (1 / 2) * φ''₀ * ‖X₀ ω - χ‖ ^ 2) * K (‖X₀ ω - χ‖ / h n)‖ ∂P :=
            norm_integral_le_integral_norm _
          simpa only [Real.norm_eq_abs] using hni
      _ ≤ ∫ ω, (c * h n ^ 2) * K (‖X₀ ω - χ‖ / h n) ∂P := by
          refine integral_mono hrem_int.norm (hK_int.const_mul _) fun ω ↦ ?_
          rw [abs_mul, abs_of_nonneg (hK.nonneg _)]
          by_cases hω : ‖X₀ ω - χ‖ ≤ h n
          · have hle : |φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖ - (1 / 2) * φ''₀ * ‖X₀ ω - χ‖ ^ 2| ≤
                c * h n ^ 2 := by
              rcases (norm_nonneg (X₀ ω - χ)).eq_or_lt with hs0 | hs_pos
              · rw [← hs0, hrad.1]
                simp only [mul_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), abs_zero]
                positivity
              · exact (hδ_bound _ ⟨hs_pos, hω.trans_lt hh_lt_δ⟩).trans
                  (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
                    rw [abs_of_pos hs_pos, abs_of_pos hh]; exact hω)) hc.le)
            exact mul_le_mul_of_nonneg_right hle (hK.nonneg _)
          · rw [hK.1 _ (fun hm ↦ hω ((div_le_one hh).mp hm.2)), mul_zero, mul_zero]
      _ = c * h n ^ 2 * ∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P := integral_const_mul _ _
  obtain ⟨δ₀, hδ₀_pos, hδ₀_bound⟩ := htaylor 1 zero_lt_one
  refine ((hterm1_o.add hterm2_o).add hterm3_o).congr' ?_ EventuallyEq.rfl
  filter_upwards [hb.eventually_smallBallProb_pos,
    eventually_atTop.mpr (Metric.tendsto_atTop.mp hb.2.1 δ₀ hδ₀_pos)] with n ⟨_, hL⟩ hh_lt
  have hh : 0 < h n := hb.1 n
  have hh_lt_δ₀ : h n < δ₀ := by
    have hd : dist (h n) 0 < δ₀ := hh_lt
    rwa [Real.dist_eq, sub_zero, abs_of_pos hh] at hd
  have hK_bds := integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK hh
  have hμK_pos : 0 < ∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P := (mul_pos hK1_pos hL).trans_le hK_bds.1
  have hrad_eq : ∫ ω, (mΦ (X₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P =
      ∫ ω, φ (‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P :=
    (hrad.2.2 K hK.measurable ⟨K 0, fun t ↦ by
      rw [abs_of_nonneg (hK.nonneg t)]; exact hK.le_zero t⟩
      (fun t ht ↦ hK.1 t fun hm ↦ ht.not_ge hm.2) (h n) hh).2
  obtain ⟨_, hNK_int, hN2K_int⟩ := integrable_kernel_moments_omega (P := P) hX₀ hK χ hh
  have hφK_int := integrable_radial_mul_kernel (P := P) hX₀ hK hrad.1 hrad.2.1 χ hh
    (by positivity : 0 ≤ |φ'₀| + (1 / 2) * |φ''₀| * h n + h n) fun s hs_pos hs_le ↦ by
      have hsub := hδ₀_bound s ⟨hs_pos, hs_le.trans_lt hh_lt_δ₀⟩
      have htri := abs_sub_le (φ s) (φ'₀ * s + (1 / 2) * φ''₀ * s ^ 2) 0
      rw [sub_zero, sub_zero, ← sub_sub] at htri
      have hpoly : |φ'₀ * s + (1 / 2) * φ''₀ * s ^ 2| ≤ |φ'₀| * s + (1 / 2) * |φ''₀| * s ^ 2 := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos hs_pos]
        · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (sq_nonneg s)]
      have hsq : s ^ 2 ≤ h n ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hs_pos, abs_of_pos hh]; exact hs_le)
      calc |φ s| ≤ 1 * s ^ 2 + (|φ'₀| * s + (1 / 2) * |φ''₀| * s ^ 2) := by linarith
        _ ≤ h n ^ 2 + (|φ'₀| * h n + (1 / 2) * |φ''₀| * h n ^ 2) := by
            nlinarith [abs_nonneg φ'₀, abs_nonneg φ''₀]
        _ = (|φ'₀| + (1 / 2) * |φ''₀| * h n + h n) * h n := by ring
  let f₁ : Ω → ℝ := fun ω ↦ φ (‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n)
  let f₂ : Ω → ℝ := fun ω ↦ φ'₀ * (‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n))
  let f₃ : Ω → ℝ := fun ω ↦ ((1 / 2) * φ''₀) * (‖X₀ ω - χ‖ ^ 2 * K (‖X₀ ω - χ‖ / h n))
  have hcongr :
      (fun ω ↦ (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖ - (1 / 2) * φ''₀ * ‖X₀ ω - χ‖ ^ 2) *
        K (‖X₀ ω - χ‖ / h n)) = (f₁ - f₂) - f₃ := by
    ext ω; simp only [Pi.sub_apply, f₁, f₂, f₃]; ring
  have hsub_int :
      ∫ ω, (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖ - (1 / 2) * φ''₀ * ‖X₀ ω - χ‖ ^ 2) *
        K (‖X₀ ω - χ‖ / h n) ∂P =
      (∫ ω, φ (‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P) -
        φ'₀ * (∫ ω, ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n) ∂P) -
        (1 / 2) * φ''₀ * ∫ ω, ‖X₀ ω - χ‖ ^ 2 * K (‖X₀ ω - χ‖ / h n) ∂P := by
    rw [hcongr]
    change ∫ ω, (f₁ - f₂) ω - f₃ ω ∂P = _
    rw [integral_sub (hφK_int.sub (hNK_int.const_mul φ'₀)) (hN2K_int.const_mul _)]
    change (∫ ω, f₁ ω - f₂ ω ∂P) - _ = _
    rw [integral_sub hφK_int (hNK_int.const_mul φ'₀), integral_const_mul, integral_const_mul]
  have hnum₁_eq :
      ∫ ω, ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n) ∂P = h n * (num₁ n * smallBallProb P X₀ χ (h n)) := by
    rw [div_mul_cancel₀ _ hL.ne', ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    have hh_ne : h n ≠ 0 := hh.ne'
    field_simp
  have hnum₂_eq :
      ∫ ω, ‖X₀ ω - χ‖ ^ 2 * K (‖X₀ ω - χ‖ / h n) ∂P =
        h n ^ 2 * (num₂ n * smallBallProb P X₀ χ (h n)) := by
    rw [div_mul_cancel₀ _ hL.ne', ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    have hh_ne : h n ≠ 0 := hh.ne'
    field_simp
  have hden_eq : ∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P = den n * smallBallProb P X₀ χ (h n) :=
    (div_mul_cancel₀ _ hL.ne').symm
  have hden_pos : 0 < den n := div_pos hμK_pos hL
  have hden_ne : den n ≠ 0 := hden_pos.ne'
  have hM1_ne : kernelMomentOne K τ₀ ≠ 0 := hM1_pos.ne'
  rw [hrad_eq, hsub_int, hnum₁_eq, hnum₂_eq, hden_eq]
  have hL_ne : smallBallProb P X₀ χ (h n) ≠ 0 := hL.ne'
  field_simp; ring

/-- Private second-order single-bandwidth bias expansion assuming local remainder control on
`{x | ‖x - χ‖ ≤ min δ (h n)}`. -/
private lemma bias_functionalKernelEst_secondOrder_ball {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {Φ : ℕ → ℝ → ℝ}
    (hΦ_meas : ∀ n, Measurable (Φ n)) (hΦ_L2 : ∀ n, MemLp (fun ω ↦ Φ n (Y₀ ω)) 2 P)
    {mΦ : E → ℝ} {R : ℕ → E → ℝ}
    (hcm : ∀ n, IsCondMeanVersion P X₀ (fun ω ↦ Φ n (Y₀ ω)) (fun x ↦ mΦ x + R n x))
    {χ : E} {h ρ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h) (hρ : ∀ n, 0 ≤ ρ n)
    {τ₀ : ℝ → ℝ}
    (hτ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (h n) s) atTop (𝓝 (τ₀ s)))
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ mΦ χ φ) {φ'₀ φ''₀ δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) (hφ_diff : DifferentiableOn ℝ φ (Set.Ico 0 δ₁))
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hφ_deriv2 : HasDerivWithinAt (derivWithin φ (Set.Ici 0)) φ''₀ (Set.Ici 0) 0)
    (hτ_rate : (fun n ↦
      φ'₀ * ∫ s in Set.Icc (0 : ℝ) 1, |smallBallRatio P X₀ χ (h n) s - τ₀ s|) =o[atTop] h)
    (hloc_L2 : ∃ M₂ ≥ 0, ∀ᶠ n in atTop,
      ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ h n}, (Φ n (Y₀ ω) - mΦ χ) ^ 2 ∂P ≤
        M₂ * smallBallProb P X₀ χ (h n))
    (hR_local : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      ∀ x, ‖x - χ‖ ≤ min δ (h n) → |R n x - R n χ| ≤ ε * ρ n) :
    ∃ r_ratio r_h2 r_rem : ℕ → ℝ,
      (∀ n, ∫ ω, (functionalKernelEst K (h n) (Φ n) n X Y χ ω - mΦ χ) ∂P =
        φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n +
          (1 / 2) * φ''₀ * (kernelMomentThree K τ₀ / kernelMomentOne K τ₀) * h n ^ 2 +
          R n χ + r_ratio n + r_h2 n + r_rem n) ∧
      r_ratio =O[atTop] (fun n ↦ ((n : ℝ) * smallBallProb P X₀ χ (h n))⁻¹) ∧
      r_h2 =o[atTop] (fun n ↦ h n ^ 2) ∧
      r_rem =o[atTop] ρ := by
  obtain ⟨hR_int, horacle_dec⟩ := oracle_kernel_decomp (P := P) (X₀ := X₀) (Y₀ := Y₀) hX₀ hK
    hcm hrad hb.1
  let r_h2 : ℕ → ℝ := fun n ↦
    (∫ ω, (mΦ (X₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P) /
      (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) -
    (φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n +
      (1 / 2) * φ''₀ * (kernelMomentThree K τ₀ / kernelMomentOne K τ₀) * h n ^ 2)
  let r_rem : ℕ → ℝ := fun n ↦
    (∫ ω, R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n) ∂P) /
      (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) - R n χ
  let r_ratio : ℕ → ℝ := fun n ↦
    (∫ ω, (functionalKernelEst K (h n) (Φ n) n X Y χ ω - mΦ χ) ∂P) -
      (∫ ω, (Φ n (Y₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P)
  refine ⟨r_ratio, r_h2, r_rem, fun n ↦ ?_,
    bias_sub_oracle_isBigO hX_meas hY_meas hindep hX₀ hY₀ hid hK hΦ_meas hΦ_L2 hb hloc_L2,
    oracle_radial_bias_secondOrder_isLittleO (P := P) (χ := χ) hX₀ hK hb hτ hrad hδ₁ hφ_diff
      hφ_deriv hφ_deriv2 hτ_rate,
    oracle_rem_div_ball_isLittleO (P := P) (χ := χ) hX₀ hK hb hρ hR_int hR_local⟩
  have hr : r_ratio n + (∫ ω, (Φ n (Y₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P) /
      (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) =
      ∫ ω, (functionalKernelEst K (h n) (Φ n) n X Y χ ω - mΦ χ) ∂P := sub_add_cancel _ _
  rw [← hr, horacle_dec n]
  dsimp [r_h2, r_rem]; ring

/-- Second-order single-bandwidth bias expansion for the general functional kernel estimator
under Assumptions $A_0$--$A_4$ and $A_1$ ($\varphi''_{\Phi,\chi}(0)$ exists):
$$\mathbb{E}[\widehat{m}_{\Phi_n, h_n}(\chi) - m_\Phi(\chi)] =
\varphi'_{\Phi,\chi}(0) \frac{M_{0,\chi}}{M_{1,\chi}} h_n +
\frac{1}{2} \varphi''_{\Phi,\chi}(0) \frac{M_{3,\chi}^{\mathrm{corr}}}{M_{1,\chi}} h_n^2 +
R_n(\chi) + O((n L_\chi(h_n))^{-1}) + o(h_n^2).$$ -/
theorem bias_functionalKernelEst_secondOrder {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {Φ : ℕ → ℝ → ℝ}
    (hΦ_meas : ∀ n, Measurable (Φ n)) (hΦ_L2 : ∀ n, MemLp (fun ω ↦ Φ n (Y₀ ω)) 2 P)
    {mΦ : E → ℝ} {R : ℕ → E → ℝ}
    (hcm : ∀ n, IsCondMeanVersion P X₀ (fun ω ↦ Φ n (Y₀ ω)) (fun x ↦ mΦ x + R n x))
    {χ : E} {h ρ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h) (hρ : ∀ n, 0 ≤ ρ n)
    {τ₀ : ℝ → ℝ}
    (hτ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (h n) s) atTop (𝓝 (τ₀ s)))
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ mΦ χ φ) {φ'₀ φ''₀ δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) (hφ_diff : DifferentiableOn ℝ φ (Set.Ico 0 δ₁))
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hφ_deriv2 : HasDerivWithinAt (derivWithin φ (Set.Ici 0)) φ''₀ (Set.Ici 0) 0)
    (hτ_rate : (fun n ↦
      φ'₀ * ∫ s in Set.Icc (0 : ℝ) 1, |smallBallRatio P X₀ χ (h n) s - τ₀ s|) =o[atTop] h)
    (hloc_L2 : ∃ M₂ ≥ 0, ∀ᶠ n in atTop,
      ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ h n}, (Φ n (Y₀ ω) - mΦ χ) ^ 2 ∂P ≤
        M₂ * smallBallProb P X₀ χ (h n))
    (hR_local : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      ∀ x, ‖x - χ‖ ≤ δ → |R n x - R n χ| ≤ ε * ρ n) :
    ∃ r_ratio r_h2 r_rem : ℕ → ℝ,
      (∀ n, ∫ ω, (functionalKernelEst K (h n) (Φ n) n X Y χ ω - mΦ χ) ∂P =
        φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n +
          (1 / 2) * φ''₀ * (kernelMomentThree K τ₀ / kernelMomentOne K τ₀) * h n ^ 2 +
          R n χ + r_ratio n + r_h2 n + r_rem n) ∧
      r_ratio =O[atTop] (fun n ↦ ((n : ℝ) * smallBallProb P X₀ χ (h n))⁻¹) ∧
      r_h2 =o[atTop] (fun n ↦ h n ^ 2) ∧
      r_rem =o[atTop] ρ :=
  bias_functionalKernelEst_secondOrder_ball hX_meas hY_meas hindep hX₀ hY₀ hid hK hΦ_meas hΦ_L2
    hcm hb hρ hτ hrad hδ₁ hφ_diff hφ_deriv hφ_deriv2 hτ_rate hloc_L2
    fun ε hε ↦ let ⟨δ, hδ, hev⟩ := hR_local ε hε
      ⟨δ, hδ, hev.mono fun _ hn x hx ↦ hn x (hx.trans (min_le_left _ _))⟩

end SecondOrderSingleBandwidth

/-! ### 2. Bias-Reduced Functional Estimators (Theorem 3.3 & Corollary 3.4) -/

section BiasReducedEstimators

/-- Private helper propagating `BandwidthSmallBallCond` under multiplication by `c ≥ 1`. -/
private lemma bandwidthSmallBallCond_const_mul {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → E} {χ : E}
    {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) {c : ℝ} (hc : 1 ≤ c) :
    BandwidthSmallBallCond P X₀ χ (fun n ↦ c * h₀ n) := by
  refine ⟨fun n ↦ mul_pos (by linarith) (hb.1 n),
    by simpa using tendsto_const_nhds.mul hb.2.1, hb.2.2.1, ?_⟩
  refine tendsto_atTop_mono (fun n ↦ ?_) hb.2.2.2
  exact mul_le_mul_of_nonneg_left
    (smallBallProb_mono P X₀ χ (le_mul_of_one_le_left (hb.1 n).le hc)) (Nat.cast_nonneg n)

/-- Private helper comparing `((n : ℝ) * smallBallProb P X₀ χ (c * h₀ n))⁻¹` with
`((n : ℝ) * smallBallProb P X₀ χ (h₀ n))⁻¹` for `c ≥ 1`. -/
private lemma isBigO_inv_smallBallProb_const_mul {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → E} {χ : E}
    {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) {c : ℝ} (hc : 1 ≤ c) :
    (fun n : ℕ ↦ ((n : ℝ) * smallBallProb P X₀ χ (c * h₀ n))⁻¹)
      =O[atTop] (fun n : ℕ ↦ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))⁻¹) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [hb.eventually_smallBallProb_pos] with n ⟨hn1, hL⟩
  have hL' : smallBallProb P X₀ χ (h₀ n) ≤ smallBallProb P X₀ χ (c * h₀ n) :=
    smallBallProb_mono P X₀ χ (le_mul_of_one_le_left (hb.1 n).le hc)
  have hpos1 : 0 < (n : ℝ) * smallBallProb P X₀ χ (h₀ n) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) hL
  have hpos2 : 0 < (n : ℝ) * smallBallProb P X₀ χ (c * h₀ n) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (hL.trans_le hL')
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv, abs_of_pos hpos1, abs_of_pos hpos2,
    one_mul]
  exact inv_anti₀ hpos1 (mul_le_mul_of_nonneg_left hL' (Nat.cast_nonneg n))

/-- Private helper showing `(fun n ↦ (c * f n) ^ 2) =O[atTop] (fun n ↦ f n ^ 2)`. -/
private lemma isBigO_const_mul_sq (c : ℝ) (f : ℕ → ℝ) :
    (fun n ↦ (c * f n) ^ 2) =O[atTop] (fun n ↦ f n ^ 2) :=
  Asymptotics.IsBigO.of_bound (c ^ 2) (.of_forall fun n ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg c, sq_nonneg (f n)])

/-- Private helper proving integrability of `functionalKernelEst K h Φ n X Y χ` whenever
`Φ ∘ Y₀` is integrable. -/
private lemma integrable_functionalKernelEst {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    {X₀ : Ω → E} {Y₀ : Ω → ℝ}
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K Φ : ℝ → ℝ} (hK : IsOneSidedKernel K) (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable (fun ω ↦ Φ (Y₀ ω)) P) (h : ℝ) (n : ℕ) (χ : E) :
    Integrable (functionalKernelEst K h Φ n X Y χ) P := by
  have hmeas : Measurable (functionalKernelEst K h Φ n X Y χ) :=
    measurable_functionalKernelEst hK.measurable hΦ_meas h n
      (fun k _ ↦ hX_meas k) (fun k _ ↦ hY_meas k) χ
  have hΦ_int' : Integrable ((Φ ∘ Prod.snd) ∘ fun ω ↦ (X₀ ω, Y₀ ω)) P := hΦ_int
  have hint_k : ∀ k : Fin n, Integrable (fun ω ↦ |Φ (Y k ω)|) P := fun k ↦
    (((hid k).comp (hΦ_meas.comp measurable_snd)).integrable_iff.mpr hΦ_int').norm
  refine (integrable_finsetSum Finset.univ fun k _ ↦ hint_k k).mono'
    hmeas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, functionalKernelEst_eq_ite]
  split_ifs with h0
  · rw [abs_zero]; exact Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  · have hpos : 0 < ∑ k : Fin n, K (‖X k ω - χ‖ / h) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ hK.nonneg _) (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc |∑ k : Fin n, Φ (Y k ω) * K (‖X k ω - χ‖ / h)|
        ≤ ∑ k : Fin n, |Φ (Y k ω) * K (‖X k ω - χ‖ / h)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin n, |Φ (Y k ω)| * K (‖X k ω - χ‖ / h) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hK.nonneg _)]
      _ ≤ ∑ k : Fin n, (∑ j : Fin n, |Φ (Y j ω)|) * K (‖X k ω - χ‖ / h) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun j : Fin n ↦ |Φ (Y j ω)|)
              (fun j _ ↦ abs_nonneg _) (Finset.mem_univ k)) (hK.nonneg _)
      _ = (∑ j : Fin n, |Φ (Y j ω)|) * ∑ k : Fin n, K (‖X k ω - χ‖ / h) :=
          (Finset.mul_sum Finset.univ (fun k : Fin n ↦ K (‖X k ω - χ‖ / h))
            (∑ j : Fin n, |Φ (Y j ω)|)).symm

/-- Private helper distributing `∫ ω, ((∑ i, g i * est i ω) - mχ) ∂P` when `∑ i, g i = 1`. -/
private lemma integral_linComb_est_sub {B : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Fin B → ℝ} (hg_sum : ∑ i : Fin B, g i = 1)
    {est : Fin B → Ω → ℝ} (hint : ∀ i : Fin B, Integrable (est i) P) (mχ : ℝ) :
    ∫ ω, ((∑ i : Fin B, g i * est i ω) - mχ) ∂P =
      ∑ i : Fin B, g i * ∫ ω, (est i ω - mχ) ∂P := by
  let term : Fin B → Ω → ℝ := fun i ω ↦ g i * (est i ω - mχ)
  have hcongr : (fun ω ↦ (∑ i : Fin B, g i * est i ω) - mχ) =
      fun ω ↦ ∑ i : Fin B, term i ω := by
    ext ω
    calc (∑ i : Fin B, g i * est i ω) - mχ
        = (∑ i : Fin B, g i * est i ω) - (∑ i : Fin B, g i) * mχ := by rw [hg_sum, one_mul]
      _ = ∑ i : Fin B, term i ω := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp [term]; ring
  rw [hcongr]
  exact (integral_finsetSum Finset.univ fun i _ ↦
    ((hint i).sub (integrable_const _)).const_mul (g i)).trans
    (Finset.sum_congr rfl fun i _ ↦ integral_const_mul (g i) _)

/-- Bias expansion for general constant-weight linear combinations
$\sum_{i=1}^B g_i \widehat{m}_{\Phi_n, C_i h_0(n)}(\chi)$ with $\sum_{i=1}^B g_i = 1$ and
$\sum_{i=1}^B g_i C_i = 0$ (Theorem 3.3, `\label{TheoBias}`):
$$\mathbb{E}\!\left[\sum_{i=1}^B g_i \widehat{m}_{\Phi_n, C_i h_0(n)}(\chi) - m_\Phi(\chi)\right] =
\frac{1}{2} \left(\sum_{i=1}^B g_i C_i^2\right) \varphi''_{\Phi,\chi}(0)
\frac{M_{3,\chi}^{\mathrm{corr}}}{M_{1,\chi}} h_0(n)^2 + R_n(\chi) +
O((n L_\chi(h_0(n)))^{-1}) + o(h_0(n)^2).$$ -/
theorem bias_biasReducedEst {B : ℕ} {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {Φ : ℕ → ℝ → ℝ}
    (hΦ_meas : ∀ n, Measurable (Φ n)) (hΦ_L2 : ∀ n, MemLp (fun ω ↦ Φ n (Y₀ ω)) 2 P)
    {mΦ : E → ℝ} {R : ℕ → E → ℝ}
    (hcm : ∀ n, IsCondMeanVersion P X₀ (fun ω ↦ Φ n (Y₀ ω)) (fun x ↦ mΦ x + R n x))
    {C g : Fin B → ℝ} (hC_ge : ∀ i : Fin B, 1 ≤ C i)
    (hg_sum : ∑ i : Fin B, g i = 1) (hg_orth : ∑ i : Fin B, g i * C i = 0)
    {χ : E} {h₀ ρ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) (hρ : ∀ n, 0 ≤ ρ n)
    {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s)))
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ mΦ χ φ) {φ'₀ φ''₀ δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) (hφ_diff : DifferentiableOn ℝ φ (Set.Ico 0 δ₁))
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hφ_deriv2 : HasDerivWithinAt (derivWithin φ (Set.Ici 0)) φ''₀ (Set.Ici 0) 0)
    (hτ_rate : ∀ i : Fin B, (fun n ↦
      φ'₀ * ∫ s in Set.Icc (0 : ℝ) 1, |smallBallRatio P X₀ χ (C i * h₀ n) s - τ₀ s|) =o[atTop] h₀)
    (hloc_L2 : ∀ i : Fin B, ∃ M₂ ≥ 0, ∀ᶠ n in atTop,
      ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ C i * h₀ n}, (Φ n (Y₀ ω) - mΦ χ) ^ 2 ∂P ≤
        M₂ * smallBallProb P X₀ χ (C i * h₀ n))
    (hR_local : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      ∀ x, ‖x - χ‖ ≤ δ → |R n x - R n χ| ≤ ε * ρ n) :
    ∃ r_ratio r_h2 r_rem : ℕ → ℝ,
      (∀ n, ∫ ω, ((∑ i : Fin B, g i *
          functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω) - mΦ χ) ∂P =
        (1 / 2) * (∑ i : Fin B, g i * C i ^ 2) * φ''₀ *
          (kernelMomentThree K τ₀ / kernelMomentOne K τ₀) * h₀ n ^ 2 +
          R n χ + r_ratio n + r_h2 n + r_rem n) ∧
      r_ratio =O[atTop] (fun n ↦ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))⁻¹) ∧
      r_h2 =o[atTop] (fun n ↦ h₀ n ^ 2) ∧
      r_rem =o[atTop] ρ := by
  have hexp_i : ∀ i : Fin B, ∃ r_rat r_h r_rm : ℕ → ℝ,
      (∀ n, ∫ ω, (functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω - mΦ χ) ∂P =
        φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * (C i * h₀ n) +
          (1 / 2) * φ''₀ * (kernelMomentThree K τ₀ / kernelMomentOne K τ₀) * (C i * h₀ n) ^ 2 +
          R n χ + r_rat n + r_h n + r_rm n) ∧
      r_rat =O[atTop] (fun n ↦ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))⁻¹) ∧
      r_h =o[atTop] (fun n ↦ h₀ n ^ 2) ∧
      r_rm =o[atTop] ρ := by
    intro i
    have hCi_pos : 0 < C i := by linarith [hC_ge i]
    have hτ_rate_i : (fun n ↦
        φ'₀ * ∫ s in Set.Icc (0 : ℝ) 1, |smallBallRatio P X₀ χ (C i * h₀ n) s - τ₀ s|) =o[atTop]
        (fun n ↦ C i * h₀ n) :=
      (hτ_rate i).trans_isBigO ((Asymptotics.isBigO_refl h₀ atTop).const_mul_right hCi_pos.ne')
    obtain ⟨r_rat, r_h, r_rm, h_eq, h_rat_o, h_h_o, h_rm_o⟩ :=
      bias_functionalKernelEst_secondOrder hX_meas hY_meas hindep hX₀ hY₀ hid hK hΦ_meas hΦ_L2
        hcm (bandwidthSmallBallCond_const_mul hb (hC_ge i)) hρ (hτ i) hrad hδ₁ hφ_diff
        hφ_deriv hφ_deriv2 hτ_rate_i (hloc_L2 i) hR_local
    refine ⟨r_rat, r_h, r_rm, h_eq,
      h_rat_o.trans (isBigO_inv_smallBallProb_const_mul hb (hC_ge i)),
      h_h_o.trans_isBigO (isBigO_const_mul_sq (C i) h₀),
      h_rm_o⟩
  choose r_rat r_h r_rm h_eq h_rat_o h_h_o h_rm_o using hexp_i
  refine ⟨fun n ↦ ∑ i : Fin B, g i * r_rat i n, fun n ↦ ∑ i : Fin B, g i * r_h i n,
    fun n ↦ ∑ i : Fin B, g i * r_rm i n, fun n ↦ ?_,
    Asymptotics.IsBigO.fun_sum fun i _ ↦ (h_rat_o i).const_mul_left (g i),
    Asymptotics.IsLittleO.fun_sum fun i _ ↦ (h_h_o i).const_mul_left (g i),
    Asymptotics.IsLittleO.fun_sum fun i _ ↦ (h_rm_o i).const_mul_left (g i)⟩
  rw [integral_linComb_est_sub hg_sum (fun i ↦ integrable_functionalKernelEst hX_meas hY_meas hid
    hK (hΦ_meas n) ((hΦ_L2 n).integrable (by norm_num)) (C i * h₀ n) n χ) (mΦ χ)]
  simp_rw [h_eq]
  have hsplit : (∑ i : Fin B, g i *
        (φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * (C i * h₀ n) +
          (1 / 2) * φ''₀ * (kernelMomentThree K τ₀ / kernelMomentOne K τ₀) * (C i * h₀ n) ^ 2 +
          R n χ + r_rat i n + r_h i n + r_rm i n)) =
      (φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h₀ n) * (∑ i : Fin B, g i * C i) +
      ((1 / 2) * (∑ i : Fin B, g i * C i ^ 2) * φ''₀ *
        (kernelMomentThree K τ₀ / kernelMomentOne K τ₀) * h₀ n ^ 2) +
      (∑ i : Fin B, g i) * R n χ +
      (∑ i : Fin B, g i * r_rat i n) + (∑ i : Fin B, g i * r_h i n) +
      (∑ i : Fin B, g i * r_rm i n) := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, hg_orth, mul_zero, zero_add, hg_sum, one_mul]

/-- Bias expansion for the one-parameter OLS bias-reduced functional kernel estimator
$\widehat{m}_{\Phi_n, B}(\chi) = \sum_{i=1}^B g_{i,1} \widehat{m}_{\Phi_n, C_i h_0(n)}(\chi)$
(Theorem 3.3, `\label{TheoBias}`):
$$\mathbb{E}[\widehat{m}_{\Phi_n, B}(\chi) - m_\Phi(\chi)] =
S(\chi, \Phi) h_0(n)^2 + R_n(\chi) + O((n L_\chi(h_0(n)))^{-1}) + o(h_0(n)^2),$$
where $S(\chi, \Phi) = \frac{1}{2} \left(\sum_{i=1}^B g_{i,1} C_i^2\right)
\varphi''_{\Phi,\chi}(0) \frac{M_{3,\chi}^{\mathrm{corr}}}{M_{1,\chi}}$. -/
theorem bias_biasReducedFunctionalEst {B : ℕ} (hB : 2 ≤ B) {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {Φ : ℕ → ℝ → ℝ}
    (hΦ_meas : ∀ n, Measurable (Φ n)) (hΦ_L2 : ∀ n, MemLp (fun ω ↦ Φ n (Y₀ ω)) 2 P)
    {mΦ : E → ℝ} {R : ℕ → E → ℝ}
    (hcm : ∀ n, IsCondMeanVersion P X₀ (fun ω ↦ Φ n (Y₀ ω)) (fun x ↦ mΦ x + R n x))
    {C : Fin B → ℝ} (hC_mono : StrictMono C) (hC0 : 1 < C ⟨0, by omega⟩)
    {χ : E} {h₀ ρ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) (hρ : ∀ n, 0 ≤ ρ n)
    {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s)))
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ mΦ χ φ) {φ'₀ φ''₀ δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) (hφ_diff : DifferentiableOn ℝ φ (Set.Ico 0 δ₁))
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hφ_deriv2 : HasDerivWithinAt (derivWithin φ (Set.Ici 0)) φ''₀ (Set.Ici 0) 0)
    (hτ_rate : ∀ i : Fin B, (fun n ↦
      φ'₀ * ∫ s in Set.Icc (0 : ℝ) 1, |smallBallRatio P X₀ χ (C i * h₀ n) s - τ₀ s|) =o[atTop] h₀)
    (hloc_L2 : ∀ i : Fin B, ∃ M₂ ≥ 0, ∀ᶠ n in atTop,
      ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ C i * h₀ n}, (Φ n (Y₀ ω) - mΦ χ) ^ 2 ∂P ≤
        M₂ * smallBallProb P X₀ χ (C i * h₀ n))
    (hR_local : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      ∀ x, ‖x - χ‖ ≤ δ → |R n x - R n χ| ≤ ε * ρ n) :
    ∃ r_ratio r_h2 r_rem : ℕ → ℝ,
      (∀ n, ∫ ω, ((∑ i : Fin B, oneParamWeight C i *
          functionalKernelEst K (C i * h₀ n) (Φ n) n X Y χ ω) - mΦ χ) ∂P =
        ((1 / 2) * (∑ i : Fin B, oneParamWeight C i * C i ^ 2) * φ''₀ *
          (kernelMomentThree K τ₀ / kernelMomentOne K τ₀)) * h₀ n ^ 2 +
          R n χ + r_ratio n + r_h2 n + r_rem n) ∧
      r_ratio =O[atTop] (fun n ↦ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))⁻¹) ∧
      r_h2 =o[atTop] (fun n ↦ h₀ n ^ 2) ∧
      r_rem =o[atTop] ρ := by
  have hne := exists_ne_of_strictMono hB hC_mono
  have : NeZero B := ⟨by omega⟩
  have hC_ge : ∀ i : Fin B, 1 ≤ C i := fun i ↦
    hC0.le.trans (hC_mono.monotone (Fin.zero_le i))
  exact bias_biasReducedEst hX_meas hY_meas hindep hX₀ hY₀ hid hK hΦ_meas hΦ_L2 hcm hC_ge
    (sum_oneParamWeight_eq_one hne) (sum_oneParamWeight_mul_eq_zero hne) hb hρ hτ hrad hδ₁
    hφ_diff hφ_deriv hφ_deriv2 hτ_rate hloc_L2 hR_local

/-- Bias expansion for the one-parameter bias-reduced functional regression estimator
$\widehat{r}_B(\chi)$ (Corollary 3.4(1)):
$$\mathbb{E}[\widehat{r}_B(\chi) - r(\chi)] =
\frac{1}{2} \left(\sum_{i=1}^B g_{i,1} C_i^2\right) \varphi''_{\mathrm{reg},\chi}(0)
\frac{M_{3,\chi}^{\mathrm{corr}}}{M_{1,\chi}} h_0(n)^2 +
O((n L_\chi(h_0(n)))^{-1}) + o(h_0(n)^2).$$ -/
theorem bias_biasReducedRegEst {B : ℕ} (hB : 2 ≤ B) {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) (hY₀_L2 : MemLp Y₀ 2 P)
    {r : E → ℝ} (hcm : IsCondMeanVersion P X₀ Y₀ r)
    {C : Fin B → ℝ} (hC_mono : StrictMono C) (hC0 : 1 < C ⟨0, by omega⟩)
    {χ : E} {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s)))
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ r χ φ) {φ'₀ φ''₀ δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) (hφ_diff : DifferentiableOn ℝ φ (Set.Ico 0 δ₁))
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hφ_deriv2 : HasDerivWithinAt (derivWithin φ (Set.Ici 0)) φ''₀ (Set.Ici 0) 0)
    (hτ_rate : ∀ i : Fin B, (fun n ↦
      φ'₀ * ∫ s in Set.Icc (0 : ℝ) 1, |smallBallRatio P X₀ χ (C i * h₀ n) s - τ₀ s|) =o[atTop] h₀)
    (hloc_L2 : ∀ i : Fin B, ∃ M₂ ≥ 0, ∀ᶠ n in atTop,
      ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ C i * h₀ n}, (Y₀ ω - r χ) ^ 2 ∂P ≤
        M₂ * smallBallProb P X₀ χ (C i * h₀ n)) :
    ∃ r_ratio r_bias : ℕ → ℝ,
      (∀ n, ∫ ω, ((∑ i : Fin B, oneParamWeight C i *
          regKernelEst K (C i * h₀ n) n X Y χ ω) - r χ) ∂P =
        ((1 / 2) * (∑ i : Fin B, oneParamWeight C i * C i ^ 2) * φ''₀ *
          (kernelMomentThree K τ₀ / kernelMomentOne K τ₀)) * h₀ n ^ 2 +
          r_ratio n + r_bias n) ∧
      r_ratio =O[atTop] (fun n ↦ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))⁻¹) ∧
      r_bias =o[atTop] (fun n ↦ h₀ n ^ 2) := by
  have hcm' : ∀ n : ℕ, IsCondMeanVersion P X₀ (fun ω ↦ id (Y₀ ω)) (fun x ↦ r x + 0) :=
    fun _ ↦ by simpa using hcm
  obtain ⟨r_ratio, r_h2, r_rem, hexp, hrat, hh2, hrm⟩ :=
    bias_biasReducedFunctionalEst hB (Φ := fun _ ↦ id) (R := fun _ _ ↦ 0)
      hX_meas hY_meas hindep hX₀ hY₀ hid hK (fun _ ↦ measurable_id) (fun _ ↦ hY₀_L2) hcm'
      hC_mono hC0 hb (fun n ↦ sq_nonneg (h₀ n)) hτ hrad hδ₁ hφ_diff hφ_deriv hφ_deriv2
      hτ_rate hloc_L2 (fun ε hε ↦ ⟨1, zero_lt_one, .of_forall fun n _ _ ↦ by
        simp only [sub_self, abs_zero]; exact mul_nonneg hε.le (sq_nonneg (h₀ n))⟩)
  refine ⟨r_ratio, fun n ↦ r_h2 n + r_rem n, fun n ↦ ?_, hrat, hh2.add hrm⟩
  simp only [regKernelEst_apply]
  exact (hexp n).trans (by ring)

/-- Bias expansion for the one-parameter bias-reduced functional conditional CDF estimator
$\widehat{F}_{Y, B}^{\mathcal{X}}(\chi, y)$ (Corollary 3.4(2)):
$$\mathbb{E}[\widehat{F}_{Y, B}^{\mathcal{X}}(\chi, y) - F_Y^{\mathcal{X}}(\chi, y)] =
\frac{1}{2} \left(\sum_{i=1}^B g_{i,1} C_i^2\right) \varphi''_{\mathrm{cdf},\chi}(0)
\frac{M_{3,\chi}^{\mathrm{corr}}}{M_{1,\chi}} h_0(n)^2 +
O((n L_\chi(h_0(n)))^{-1}) + o(h_0(n)^2).$$ -/
theorem bias_biasReducedCdfEst {B : ℕ} (hB : 2 ≤ B) {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {y : ℝ} {F : E → ℝ}
    (hcm : IsCondMeanVersion P X₀ ((Set.Iic y).indicator 1 ∘ Y₀) F)
    {C : Fin B → ℝ} (hC_mono : StrictMono C) (hC0 : 1 < C ⟨0, by omega⟩)
    {χ : E} {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s)))
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ F χ φ) {φ'₀ φ''₀ δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) (hφ_diff : DifferentiableOn ℝ φ (Set.Ico 0 δ₁))
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hφ_deriv2 : HasDerivWithinAt (derivWithin φ (Set.Ici 0)) φ''₀ (Set.Ici 0) 0)
    (hτ_rate : ∀ i : Fin B, (fun n ↦
      φ'₀ * ∫ s in Set.Icc (0 : ℝ) 1, |smallBallRatio P X₀ χ (C i * h₀ n) s - τ₀ s|) =o[atTop] h₀) :
    ∃ r_ratio r_bias : ℕ → ℝ,
      (∀ n, ∫ ω, ((∑ i : Fin B, oneParamWeight C i *
          cdfKernelEst K (C i * h₀ n) n X Y χ y ω) - F χ) ∂P =
        ((1 / 2) * (∑ i : Fin B, oneParamWeight C i * C i ^ 2) * φ''₀ *
          (kernelMomentThree K τ₀ / kernelMomentOne K τ₀)) * h₀ n ^ 2 +
          r_ratio n + r_bias n) ∧
      r_ratio =O[atTop] (fun n ↦ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))⁻¹) ∧
      r_bias =o[atTop] (fun n ↦ h₀ n ^ 2) := by
  let Φ₀ : ℝ → ℝ := (Set.Iic y).indicator 1
  have hΦ₀_meas : Measurable Φ₀ := measurable_const.indicator measurableSet_Iic
  have hcm' : ∀ n : ℕ, IsCondMeanVersion P X₀ (fun ω ↦ Φ₀ (Y₀ ω)) (fun x ↦ F x + 0) :=
    fun _ ↦ by simpa [Φ₀, Function.comp_def] using hcm
  obtain ⟨r_ratio, r_h2, r_rem, hexp, hrat, hh2, hrm⟩ :=
    bias_biasReducedFunctionalEst hB (Φ := fun _ ↦ Φ₀) (R := fun _ _ ↦ 0)
      hX_meas hY_meas hindep hX₀ hY₀ hid hK (fun _ ↦ hΦ₀_meas)
      (fun _ ↦ cdfIndicator_memLp (P := P) hY₀ y) hcm'
      hC_mono hC0 hb (fun n ↦ sq_nonneg (h₀ n)) hτ hrad hδ₁ hφ_diff hφ_deriv hφ_deriv2
      hτ_rate (fun i ↦ ⟨(1 + |F χ|) ^ 2, sq_nonneg _,
        .of_forall fun n ↦ cdf_loc_L2_bound hX₀ hY₀ y F χ (C i * h₀ n)⟩)
      (fun ε hε ↦ ⟨1, zero_lt_one, .of_forall fun n _ _ ↦ by
        simp only [sub_self, abs_zero]; exact mul_nonneg hε.le (sq_nonneg (h₀ n))⟩)
  refine ⟨r_ratio, fun n ↦ r_h2 n + r_rem n, fun n ↦ ?_, hrat, hh2.add hrm⟩
  simp only [cdfKernelEst_apply]
  exact (hexp n).trans (by ring)

/-- Bias expansion for the one-parameter bias-reduced functional conditional density estimator
$\widehat{f}_{Y, B}^{\mathcal{X}}(\chi, y)$ (Corollary 3.4(3)):
$$\mathbb{E}[\widehat{f}_{Y, B}^{\mathcal{X}}(\chi, y) - f_Y^{\mathcal{X}}(\chi, y)] =
\frac{1}{2} \left(\sum_{i=1}^B g_{i,1} C_i^2\right) \varphi''_{\mathrm{dens},\chi}(0)
\frac{M_{3,\chi}^{\mathrm{corr}}}{M_{1,\chi}} h_0(n)^2 +
\frac{1}{2} \partial_y^2 f_Y^{\mathcal{X}}(\chi, y)
\left(\int v^2 K_0(v)\,\mathrm{d}v\right) b_n^2 +
O((n L_\chi(h_0(n)))^{-1}) + o(h_0(n)^2) + o(b_n^2).$$ -/
theorem bias_biasReducedDensEst {B : ℕ} (hB : 2 ≤ B) {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K K₀ : ℝ → ℝ} (hK : IsOneSidedKernel K) (hK₀ : IsSecondOrderSymmKernel K₀)
    {f : E → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hcd : ProbabilityTheory.IsCondDensity P (MeasurableSpace.comap X₀ inferInstance) Y₀
      (fun ω u ↦ f (X₀ ω) u))
    {χ : E} {y δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hf_smooth : ∀ x ∈ Metric.closedBall χ δ, ContDiffOn ℝ 2 (f x) (Metric.ball y (2 * δ)))
    (hf_d2_bdd : ∀ x ∈ Metric.closedBall χ δ,
      ∀ u ∈ Metric.closedBall y δ, |iteratedDeriv 2 (f x) u| ≤ M)
    (hf_d2_cont : ContinuousAt (fun p : E × ℝ ↦ iteratedDeriv 2 (f p.1) p.2) (χ, y))
    {C : Fin B → ℝ} (hC_mono : StrictMono C) (hC0 : 1 < C ⟨0, by omega⟩)
    {h₀ b : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀)
    (hb₀ : ∀ n, 0 < b n) (hb_lim : Tendsto b atTop (𝓝 0))
    {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s)))
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ (fun x ↦ f x y) χ φ) {φ'₀ φ''₀ δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) (hφ_diff : DifferentiableOn ℝ φ (Set.Ico 0 δ₁))
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hφ_deriv2 : HasDerivWithinAt (derivWithin φ (Set.Ici 0)) φ''₀ (Set.Ici 0) 0)
    (hτ_rate : ∀ i : Fin B, (fun n ↦
      φ'₀ * ∫ s in Set.Icc (0 : ℝ) 1, |smallBallRatio P X₀ χ (C i * h₀ n) s - τ₀ s|) =o[atTop] h₀)
    (hloc_L2 : ∀ i : Fin B, ∃ M₂ ≥ 0, ∀ᶠ n in atTop,
      ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ C i * h₀ n},
        ((b n)⁻¹ * K₀ ((y - Y₀ ω) / b n) - f χ y) ^ 2 ∂P ≤
        M₂ * smallBallProb P X₀ χ (C i * h₀ n)) :
    ∃ r_ratio r_h2 r_b2 : ℕ → ℝ,
      (∀ n, ∫ ω, ((∑ i : Fin B, oneParamWeight C i *
          densKernelEst K K₀ (C i * h₀ n) (b n) n X Y χ y ω) - f χ y) ∂P =
        ((1 / 2) * (∑ i : Fin B, oneParamWeight C i * C i ^ 2) * φ''₀ *
          (kernelMomentThree K τ₀ / kernelMomentOne K τ₀)) * h₀ n ^ 2 +
          (1 / 2) * iteratedDeriv 2 (f χ) y * (∫ v, v ^ 2 * K₀ v) * b n ^ 2 +
          r_ratio n + r_h2 n + r_b2 n) ∧
      r_ratio =O[atTop] (fun n ↦ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))⁻¹) ∧
      r_h2 =o[atTop] (fun n ↦ h₀ n ^ 2) ∧
      r_b2 =o[atTop] (fun n ↦ b n ^ 2) := by
  obtain ⟨R, rem₂, hΦ_meas, hΦ_L2, hcm, hRχ, hrem₂_o, hR_loc', _⟩ :=
    condDensity_secondOrder_setup (P := P) (X₀ := X₀) hY₀ hK₀ hf_meas hcd hδ hM
      hf_smooth hf_d2_bdd hf_d2_cont hb₀ hb_lim
  let Φ : ℕ → ℝ → ℝ := fun n u ↦ (b n)⁻¹ * K₀ ((y - u) / b n)
  obtain ⟨r_ratio, r_h2, r_rem, hexp, hrat, hh2, hrm⟩ :=
    bias_biasReducedFunctionalEst hB (Φ := Φ) (mΦ := fun x ↦ f x y) (R := fun n ↦ R (b n))
      hX_meas hY_meas hindep hX₀ hY₀ hid hK (fun n ↦ hΦ_meas (b n) (hb₀ n))
      (fun n ↦ hΦ_L2 (b n) (hb₀ n)) (fun n ↦ hcm (b n) (hb₀ n)) hC_mono hC0 hb
      (fun n ↦ sq_nonneg (b n)) hτ hrad hδ₁ hφ_diff hφ_deriv hφ_deriv2 hτ_rate hloc_L2 hR_loc'
  refine ⟨r_ratio, r_h2, fun n ↦ rem₂ (b n) + r_rem n, fun n ↦ ?_, hrat, hh2,
    hrem₂_o.add hrm⟩
  simp only [densKernelEst_apply]
  rw [hexp n, hRχ (b n)]
  ring

end BiasReducedEstimators

/-! ### 3. Two-Parameter Bias-Reduced Conditional Density Estimator (Lemma 3.6) -/

section TwoParameterDensityBias

/-- Private helper splitting `r =o[atTop] (a + b)` into `r * (a / (a + b)) =o[atTop] a`. -/
private lemma isLittleO_mul_div_add {r a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (_hb : ∀ n, 0 ≤ b n)
    (hab : ∀ n, 0 < a n + b n) (hr : r =o[atTop] (fun n ↦ a n + b n)) :
    (fun n ↦ r n * (a n / (a n + b n))) =o[atTop] a := by
  rw [Asymptotics.isLittleO_iff] at hr ⊢
  intro c hc
  filter_upwards [hr hc] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hab n)] at hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (div_nonneg (ha n) (hab n).le), abs_of_nonneg (ha n)]
  calc |r n| * (a n / (a n + b n))
      ≤ (c * (a n + b n)) * (a n / (a n + b n)) :=
        mul_le_mul_of_nonneg_right hn (div_nonneg (ha n) (hab n).le)
    _ = c * a n := by have hne : a n + b n ≠ 0 := (hab n).ne'; field_simp

/-- Simultaneous two-parameter bias-reduced conditional density expansion
$\widehat{f}_{Y, B, 2}^{\mathcal{X}}(\chi, y) = \sum_{i=1}^B g_{i,2}
\widehat{f}_{Y, C_i h_0(n), C'_i b_0(n)}^{\mathcal{X}}(\chi, y)$ (Lemma 3.6, `\label{lemma}`):
$$\mathbb{E}[\widehat{f}_{Y, B, 2}^{\mathcal{X}}(\chi, y) - f_Y^{\mathcal{X}}(\chi, y)] =
h_0(n)^2 \frac{1}{2} \varphi''_{\mathrm{dens},\chi}(0)
\frac{M_{3,\chi}^{\mathrm{corr}}}{M_{1,\chi}} \sum_{i=1}^B g_{i,2} C_i^2 +
b_0(n)^4 \frac{1}{24} \partial_y^4 f_Y^{\mathcal{X}}(\chi, y)
\left(\int v^4 K_0(v)\,\mathrm{d}v\right) \sum_{i=1}^B g_{i,2} C_i'^4 +
O((n L_\chi(h_0(n)))^{-1}) + o(h_0(n)^2) + o(b_0(n)^4).$$ -/
theorem bias_biasReducedDensTwoParamEst {B : ℕ} {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K K₀ : ℝ → ℝ} (hK : IsOneSidedKernel K) (hK₀ : IsSecondOrderSymmKernel K₀)
    {f : E → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hcd : ProbabilityTheory.IsCondDensity P (MeasurableSpace.comap X₀ inferInstance) Y₀
      (fun ω u ↦ f (X₀ ω) u))
    {χ : E} {y δ M L₂ : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hL₂ : 0 ≤ L₂)
    (hf_smooth : ∀ x ∈ Metric.closedBall χ δ, ContDiffOn ℝ 4 (f x) (Metric.ball y (2 * δ)))
    (hf_d4_bdd : ∀ x ∈ Metric.closedBall χ δ,
      ∀ u ∈ Metric.closedBall y δ, |iteratedDeriv 4 (f x) u| ≤ M)
    (hf_d4_cont : ContinuousAt (fun p : E × ℝ ↦ iteratedDeriv 4 (f p.1) p.2) (χ, y))
    (hf_d2_lip : ∀ x ∈ Metric.closedBall χ δ,
      |iteratedDeriv 2 (f x) y - iteratedDeriv 2 (f χ) y| ≤ L₂ * ‖x - χ‖)
    {C C' : Fin B → ℝ} (hC_ge : ∀ i : Fin B, 1 ≤ C i) (hC'_pos : ∀ i : Fin B, 0 < C' i)
    (hUnit : IsUnit ((twoParamSqDesignMatrix C C')ᵀ * twoParamSqDesignMatrix C C'))
    {h₀ b₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀)
    (hb₀ : ∀ n, 0 < b₀ n) (hb₀_lim : Tendsto b₀ atTop (𝓝 0))
    (h_hb_o : (fun n ↦ L₂ * (h₀ n * b₀ n ^ 2)) =o[atTop] (fun n ↦ h₀ n ^ 2 + b₀ n ^ 4))
    {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s)))
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ (fun x ↦ f x y) χ φ) {φ'₀ φ''₀ δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) (hφ_diff : DifferentiableOn ℝ φ (Set.Ico 0 δ₁))
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hφ_deriv2 : HasDerivWithinAt (derivWithin φ (Set.Ici 0)) φ''₀ (Set.Ici 0) 0)
    (hτ_rate : ∀ i : Fin B, (fun n ↦
      φ'₀ * ∫ s in Set.Icc (0 : ℝ) 1, |smallBallRatio P X₀ χ (C i * h₀ n) s - τ₀ s|) =o[atTop] h₀)
    (hloc_L2 : ∀ i : Fin B, ∃ M₂ ≥ 0, ∀ᶠ n in atTop,
      ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ C i * h₀ n},
        ((C' i * b₀ n)⁻¹ * K₀ ((y - Y₀ ω) / (C' i * b₀ n)) - f χ y) ^ 2 ∂P ≤
        M₂ * smallBallProb P X₀ χ (C i * h₀ n)) :
    ∃ r_ratio r_h2 r_b4 : ℕ → ℝ,
      (∀ n, ∫ ω, ((∑ i : Fin B, twoParamWeight C C' i *
          densKernelEst K K₀ (C i * h₀ n) (C' i * b₀ n) n X Y χ y ω) - f χ y) ∂P =
        h₀ n ^ 2 * ((1 / 2) * φ''₀ * (kernelMomentThree K τ₀ / kernelMomentOne K τ₀) *
          ∑ i : Fin B, twoParamWeight C C' i * C i ^ 2) +
        b₀ n ^ 4 * ((1 / 24) * iteratedDeriv 4 (f χ) y * (∫ v, v ^ 4 * K₀ v) *
          ∑ i : Fin B, twoParamWeight C C' i * C' i ^ 4) +
        r_ratio n + r_h2 n + r_b4 n) ∧
      r_ratio =O[atTop] (fun n ↦ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))⁻¹) ∧
      r_h2 =o[atTop] (fun n ↦ h₀ n ^ 2) ∧
      r_b4 =o[atTop] (fun n ↦ b₀ n ^ 4) := by
  obtain ⟨hΦ_meas, hΦ_L2, hcm⟩ := condDensity_isCondMeanVersion hY₀ hK₀ hf_meas hcd y
  obtain ⟨rem, h_exp, _, h_loc⟩ := condDensityRemainder_fourthOrder (U := Metric.closedBall χ δ)
    hK₀ hδ hM hf_smooth hf_d4_bdd hf_d4_cont
  let I₂ : ℝ := ∫ v, v ^ 2 * K₀ v
  let I₄ : ℝ := ∫ v, v ^ 4 * K₀ v
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun v ↦ mul_nonneg (sq_nonneg v) (hK₀.2.1 v)
  have hI₄_nn : 0 ≤ I₄ :=
    integral_nonneg fun v ↦ mul_nonneg (Even.pow_nonneg (by decide : Even 4) v) (hK₀.2.1 v)
  let R : ℝ → E → ℝ := fun b x ↦ (∫ u, b⁻¹ * K₀ ((y - u) / b) * f x u) - f x y
  let rem₄ : ℝ → ℝ := fun b ↦
    R b χ - (1 / 2) * iteratedDeriv 2 (f χ) y * I₂ * b ^ 2 -
      (1 / 24) * iteratedDeriv 4 (f χ) y * I₄ * b ^ 4
  have hχ_mem : χ ∈ Metric.closedBall χ δ := Metric.mem_closedBall_self hδ.le
  let ρ : ℕ → ℝ := fun n ↦ h₀ n ^ 2 + b₀ n ^ 4
  have hρ_pos : ∀ n, 0 < ρ n := fun n ↦ add_pos (sq_pos_of_pos (hb.1 n)) (pow_pos (hb₀ n) 4)
  have hexp_i : ∀ i : Fin B, ∃ r_rat r_h r_rm : ℕ → ℝ,
      (∀ n, ∫ ω, (densKernelEst K K₀ (C i * h₀ n) (C' i * b₀ n) n X Y χ y ω - f χ y) ∂P =
        φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * (C i * h₀ n) +
          (1 / 2) * φ''₀ * (kernelMomentThree K τ₀ / kernelMomentOne K τ₀) * (C i * h₀ n) ^ 2 +
          (1 / 2) * iteratedDeriv 2 (f χ) y * I₂ * (C' i * b₀ n) ^ 2 +
          (1 / 24) * iteratedDeriv 4 (f χ) y * I₄ * (C' i * b₀ n) ^ 4 +
          r_rat n + r_h n + r_rm n) ∧
      r_rat =O[atTop] (fun n ↦ ((n : ℝ) * smallBallProb P X₀ χ (h₀ n))⁻¹) ∧
      r_h =o[atTop] (fun n ↦ h₀ n ^ 2) ∧
      r_rm =o[atTop] ρ := by
    intro i
    have hCi_pos : 0 < C i := by linarith [hC_ge i]
    have hb_i : ∀ n, 0 < C' i * b₀ n := fun n ↦ mul_pos (hC'_pos i) (hb₀ n)
    have hb_lim_i : Tendsto (fun n ↦ C' i * b₀ n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hb₀_lim
    have hτ_rate_i : (fun n ↦
        φ'₀ * ∫ s in Set.Icc (0 : ℝ) 1, |smallBallRatio P X₀ χ (C i * h₀ n) s - τ₀ s|) =o[atTop]
        (fun n ↦ C i * h₀ n) :=
      (hτ_rate i).trans_isBigO ((Asymptotics.isBigO_refl h₀ atTop).const_mul_right hCi_pos.ne')
    have hR_loc_i : ∀ ε > 0, ∃ δ₀ > 0, ∀ᶠ n in atTop,
        ∀ x, ‖x - χ‖ ≤ min δ₀ (C i * h₀ n) →
          |R (C' i * b₀ n) x - R (C' i * b₀ n) χ| ≤ ε * ρ n := by
      intro ε hε
      let K_i : ℝ := (1 / 2) * I₂ * C i * C' i ^ 2 + ((1 / 24) * I₄ + 2 * I₄) * C' i ^ 4 + 1
      have hKi_pos : 0 < K_i := by dsimp [K_i]; positivity
      let c : ℝ := ε / K_i
      have hc : 0 < c := div_pos hε hKi_pos
      obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hrem_loc⟩ := h_loc c hc
      obtain ⟨r, hr_pos, hr_cont⟩ := Metric.continuousAt_iff.mp hf_d4_cont c hc
      let δ₀ : ℝ := min δ₁ (r / 2)
      have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos (half_pos hr_pos)
      refine ⟨δ₀, hδ₀_pos, ?_⟩
      have h_hb_i := Asymptotics.isLittleO_iff.mp h_hb_o (show 0 < c by positivity)
      filter_upwards [tendsto_zero_eventually_le hb_i hb_lim_i hδ₀_pos, h_hb_i] with n hbn_le hhb_n
      have hbn_δ₁ : C' i * b₀ n ≤ δ₁ := hbn_le.trans (min_le_left _ _)
      have hbn_δ : C' i * b₀ n ≤ δ := hbn_δ₁.trans hδ₁_le
      have hremχ := hrem_loc χ hχ_mem (by rw [sub_self, norm_zero]; exact hδ₁_pos.le)
        (C' i * b₀ n) (hb_i n) hbn_δ₁
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hL₂ (mul_nonneg (hb.1 n).le (sq_nonneg _))),
        abs_of_pos (hρ_pos n)] at hhb_n
      intro x hx_min
      have hxχ : ‖x - χ‖ ≤ δ₀ := hx_min.trans (min_le_left _ _)
      have hx_h : ‖x - χ‖ ≤ C i * h₀ n := hx_min.trans (min_le_right _ _)
      have hx_mem : x ∈ Metric.closedBall χ δ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hxχ.trans ((min_le_left _ _).trans hδ₁_le)
      have hremx := hrem_loc x hx_mem (hxχ.trans (min_le_left _ _)) (C' i * b₀ n) (hb_i n) hbn_δ₁
      have hd2_diff : |iteratedDeriv 2 (f x) y - iteratedDeriv 2 (f χ) y| ≤ L₂ * (C i * h₀ n) :=
        (hf_d2_lip x hx_mem).trans (mul_le_mul_of_nonneg_left hx_h hL₂)
      have hd4_diff : |iteratedDeriv 4 (f x) y - iteratedDeriv 4 (f χ) y| ≤ c := by
        have hdist : dist (x, y) (χ, y) < r := by
          rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_self]
          exact ⟨hxχ.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_pos)), hr_pos⟩
        have h1 := hr_cont hdist
        rw [Real.dist_eq] at h1
        exact h1.le
      dsimp [R]
      rw [h_exp x hx_mem (C' i * b₀ n) (hb_i n) hbn_δ,
        h_exp χ hχ_mem (C' i * b₀ n) (hb_i n) hbn_δ]
      have hdiff_eq :
          ((1 / 2) * iteratedDeriv 2 (f x) y * I₂ * (C' i * b₀ n) ^ 2 +
            (1 / 24) * iteratedDeriv 4 (f x) y * I₄ * (C' i * b₀ n) ^ 4 +
            rem x (C' i * b₀ n)) -
          ((1 / 2) * iteratedDeriv 2 (f χ) y * I₂ * (C' i * b₀ n) ^ 2 +
            (1 / 24) * iteratedDeriv 4 (f χ) y * I₄ * (C' i * b₀ n) ^ 4 +
            rem χ (C' i * b₀ n)) =
          ((1 / 2) * (iteratedDeriv 2 (f x) y - iteratedDeriv 2 (f χ) y) * I₂ *
              (C' i * b₀ n) ^ 2 +
            (1 / 24) * (iteratedDeriv 4 (f x) y - iteratedDeriv 4 (f χ) y) * I₄ *
              (C' i * b₀ n) ^ 4 +
            rem x (C' i * b₀ n)) - rem χ (C' i * b₀ n) := by ring
      rw [hdiff_eq]
      have h1 : |(1 / 2) * (iteratedDeriv 2 (f x) y - iteratedDeriv 2 (f χ) y) * I₂ *
            (C' i * b₀ n) ^ 2| ≤ ((1 / 2) * I₂ * C i * C' i ^ 2) * (c * ρ n) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg hI₂_nn, abs_of_nonneg (sq_nonneg (C' i * b₀ n))]
        calc (1 / 2) * |iteratedDeriv 2 (f x) y - iteratedDeriv 2 (f χ) y| * I₂ *
              (C' i * b₀ n) ^ 2
            ≤ (1 / 2) * (L₂ * (C i * h₀ n)) * I₂ * (C' i * b₀ n) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hd2_diff (by norm_num)) hI₂_nn)
                (sq_nonneg (C' i * b₀ n))
          _ = ((1 / 2) * I₂ * C i * C' i ^ 2) * (L₂ * (h₀ n * b₀ n ^ 2)) := by ring
          _ ≤ ((1 / 2) * I₂ * C i * C' i ^ 2) * (c * ρ n) :=
              mul_le_mul_of_nonneg_left hhb_n (by positivity)
      have h2 : |(1 / 24) * (iteratedDeriv 4 (f x) y - iteratedDeriv 4 (f χ) y) * I₄ *
            (C' i * b₀ n) ^ 4| ≤ ((1 / 24) * I₄ * C' i ^ 4) * (c * ρ n) := by
        have hCb_nn : 0 ≤ C' i * b₀ n := mul_nonneg (hC'_pos i).le (hb₀ n).le
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 24),
          abs_of_nonneg hI₄_nn, abs_of_nonneg (pow_nonneg hCb_nn 4)]
        calc (1 / 24) * |iteratedDeriv 4 (f x) y - iteratedDeriv 4 (f χ) y| * I₄ *
              (C' i * b₀ n) ^ 4
            ≤ (1 / 24) * c * I₄ * (C' i * b₀ n) ^ 4 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hd4_diff (by norm_num)) hI₄_nn) (pow_nonneg hCb_nn 4)
          _ = ((1 / 24) * I₄ * C' i ^ 4) * (c * b₀ n ^ 4) := by ring
          _ ≤ ((1 / 24) * I₄ * C' i ^ 4) * (c * ρ n) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (by dsimp [ρ]; linarith [sq_nonneg (h₀ n)]) hc.le)
                (by positivity)
      have hb4_le : b₀ n ^ 4 ≤ ρ n := by dsimp [ρ]; linarith [sq_nonneg (h₀ n)]
      have hrem_b : (c * I₄) * (C' i * b₀ n) ^ 4 ≤ (I₄ * C' i ^ 4) * (c * ρ n) := by
        calc (c * I₄) * (C' i * b₀ n) ^ 4
            = (I₄ * C' i ^ 4) * (c * b₀ n ^ 4) := by ring
          _ ≤ (I₄ * C' i ^ 4) * (c * ρ n) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb4_le hc.le) (by positivity)
      refine ((abs_sub _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
      calc _ ≤ ((1 / 2) * I₂ * C i * C' i ^ 2) * (c * ρ n) +
              ((1 / 24) * I₄ * C' i ^ 4) * (c * ρ n) +
              (I₄ * C' i ^ 4) * (c * ρ n) + (I₄ * C' i ^ 4) * (c * ρ n) :=
            add_le_add (add_le_add (add_le_add h1 h2) (hremx.trans hrem_b)) (hremχ.trans hrem_b)
        _ ≤ K_i * (c * ρ n) := by dsimp [K_i]; nlinarith [mul_pos hc (hρ_pos n)]
        _ = ε * ρ n := by
            have hKi_ne : K_i ≠ 0 := hKi_pos.ne'
            dsimp [c]; field_simp
    obtain ⟨r_rat, r_h, r_rm0, h_eq0, h_rat_o, h_h_o, h_rm0_o⟩ :=
      bias_functionalKernelEst_secondOrder_ball hX_meas hY_meas hindep hX₀ hY₀ hid hK
        (fun n ↦ hΦ_meas (C' i * b₀ n) (hb_i n)) (fun n ↦ hΦ_L2 (C' i * b₀ n) (hb_i n))
        (fun n ↦ hcm (C' i * b₀ n) (hb_i n)) (bandwidthSmallBallCond_const_mul hb (hC_ge i))
        (fun n ↦ (hρ_pos n).le) (hτ i) hrad hδ₁ hφ_diff hφ_deriv hφ_deriv2 hτ_rate_i
        (hloc_L2 i) hR_loc_i
    have hrem4_o : (fun n ↦ rem₄ (C' i * b₀ n)) =o[atTop] ρ := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      let c' : ℝ := c / (I₄ * C' i ^ 4 + 1)
      have hc' : 0 < c' := div_pos hc (by positivity)
      obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hrem_loc⟩ := h_loc c' hc'
      filter_upwards [tendsto_zero_eventually_le hb_i hb_lim_i hδ₁_pos] with n hbn_le
      have hbn_δ : C' i * b₀ n ≤ δ := hbn_le.trans hδ₁_le
      have hrem4_eq : rem₄ (C' i * b₀ n) = rem χ (C' i * b₀ n) := by
        dsimp [rem₄, R, I₂, I₄]; rw [h_exp χ hχ_mem (C' i * b₀ n) (hb_i n) hbn_δ]; ring
      have hremχ := hrem_loc χ hχ_mem (by rw [sub_self, norm_zero]; exact hδ₁_pos.le)
        (C' i * b₀ n) (hb_i n) hbn_le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hρ_pos n), hrem4_eq]
      have hb4_le : b₀ n ^ 4 ≤ ρ n := by dsimp [ρ]; linarith [sq_nonneg (h₀ n)]
      calc |rem χ (C' i * b₀ n)|
          ≤ c' * I₄ * (C' i * b₀ n) ^ 4 := hremχ
        _ = (I₄ * C' i ^ 4) * c' * b₀ n ^ 4 := by ring
        _ ≤ (I₄ * C' i ^ 4 + 1) * c' * ρ n :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hc'.le) hb4_le
              (pow_nonneg (hb₀ n).le 4) (by positivity)
        _ = c * ρ n := by
            have hden_ne : I₄ * C' i ^ 4 + 1 ≠ 0 := by positivity
            dsimp [c']; field_simp
    refine ⟨r_rat, r_h, fun n ↦ rem₄ (C' i * b₀ n) + r_rm0 n, fun n ↦ ?_,
      h_rat_o.trans (isBigO_inv_smallBallProb_const_mul hb (hC_ge i)),
      h_h_o.trans_isBigO (isBigO_const_mul_sq (C i) h₀),
      hrem4_o.add h_rm0_o⟩
    simpa only [densKernelEst_apply] using (h_eq0 n).trans (by dsimp [rem₄, R, I₂, I₄]; ring)
  choose r_rat r_h r_rm h_eq h_rat_o h_h_o h_rm_o using hexp_i
  let g := twoParamWeight C C'
  have hg_sum : ∑ i : Fin B, g i = 1 := sum_twoParamWeight_eq_one hUnit
  have hg_h : ∑ i : Fin B, g i * C i = 0 := sum_twoParamWeight_mul_fst_eq_zero hUnit
  have hg_b2 : ∑ i : Fin B, g i * C' i ^ 2 = 0 := sum_twoParamWeight_mul_snd_sq_eq_zero hUnit
  let r_rm_tot : ℕ → ℝ := fun n ↦ ∑ i : Fin B, g i * r_rm i n
  have hrm_tot_o : r_rm_tot =o[atTop] ρ :=
    Asymptotics.IsLittleO.fun_sum fun i _ ↦ (h_rm_o i).const_mul_left (g i)
  let r_h2 : ℕ → ℝ := fun n ↦ (∑ i : Fin B, g i * r_h i n) + r_rm_tot n * (h₀ n ^ 2 / ρ n)
  let r_b4 : ℕ → ℝ := fun n ↦ r_rm_tot n * (b₀ n ^ 4 / ρ n)
  have hh2_split_o : (fun n ↦ r_rm_tot n * (h₀ n ^ 2 / ρ n)) =o[atTop] (fun n ↦ h₀ n ^ 2) :=
    isLittleO_mul_div_add (fun n ↦ sq_nonneg (h₀ n)) (fun n ↦ pow_nonneg (hb₀ n).le 4)
      hρ_pos hrm_tot_o
  have hb4_split_o : r_b4 =o[atTop] (fun n ↦ b₀ n ^ 4) := by
    have h1 := isLittleO_mul_div_add (fun n ↦ pow_nonneg (hb₀ n).le 4) (fun n ↦ sq_nonneg (h₀ n))
      (fun n ↦ by dsimp [ρ] at hρ_pos; linarith [hρ_pos n])
      (hrm_tot_o.congr' EventuallyEq.rfl (.of_forall fun n ↦ by dsimp [ρ]; ring))
    exact h1.congr' (.of_forall fun n ↦ by dsimp [r_b4, ρ]; ring) EventuallyEq.rfl
  refine ⟨fun n ↦ ∑ i : Fin B, g i * r_rat i n, r_h2, r_b4, fun n ↦ ?_,
    Asymptotics.IsBigO.fun_sum fun i _ ↦ (h_rat_o i).const_mul_left (g i),
    (Asymptotics.IsLittleO.fun_sum fun i _ ↦ (h_h_o i).const_mul_left (g i)).add hh2_split_o,
    hb4_split_o⟩
  rw [integral_linComb_est_sub hg_sum (fun i ↦
    (integrable_functionalKernelEst hX_meas hY_meas hid
      hK (hΦ_meas (C' i * b₀ n) (mul_pos (hC'_pos i) (hb₀ n)))
      ((hΦ_L2 (C' i * b₀ n) (mul_pos (hC'_pos i) (hb₀ n))).integrable (by norm_num))
      (C i * h₀ n) n χ).congr
      (.of_forall fun ω ↦ (densKernelEst_apply _ _ _ _ _ _ _ _ _ _).symm)) (f χ y)]
  simp_rw [h_eq]
  have hsplit : (∑ i : Fin B, g i *
        (φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * (C i * h₀ n) +
          (1 / 2) * φ''₀ * (kernelMomentThree K τ₀ / kernelMomentOne K τ₀) * (C i * h₀ n) ^ 2 +
          (1 / 2) * iteratedDeriv 2 (f χ) y * I₂ * (C' i * b₀ n) ^ 2 +
          (1 / 24) * iteratedDeriv 4 (f χ) y * I₄ * (C' i * b₀ n) ^ 4 +
          r_rat i n + r_h i n + r_rm i n)) =
      (φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h₀ n) * (∑ i : Fin B, g i * C i) +
      h₀ n ^ 2 * ((1 / 2) * φ''₀ * (kernelMomentThree K τ₀ / kernelMomentOne K τ₀) *
        ∑ i : Fin B, g i * C i ^ 2) +
      ((1 / 2) * iteratedDeriv 2 (f χ) y * I₂ * b₀ n ^ 2) * (∑ i : Fin B, g i * C' i ^ 2) +
      b₀ n ^ 4 * ((1 / 24) * iteratedDeriv 4 (f χ) y * I₄ *
        ∑ i : Fin B, g i * C' i ^ 4) +
      (∑ i : Fin B, g i * r_rat i n) + (∑ i : Fin B, g i * r_h i n) + r_rm_tot n := by
    dsimp only [r_rm_tot]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hrm_split : r_rm_tot n = r_rm_tot n * (h₀ n ^ 2 / ρ n) + r_rm_tot n * (b₀ n ^ 4 / ρ n) := by
    have hρ_ne : ρ n ≠ 0 := (hρ_pos n).ne'
    dsimp [ρ] at hρ_ne ⊢
    field_simp
  rw [hsplit, hg_h, hg_b2, mul_zero, mul_zero, zero_add, add_zero, hrm_split]
  dsimp [g, r_h2, r_b4, I₄]
  ring

end TwoParameterDensityBias

end Papers.arxiv_2511_16389
