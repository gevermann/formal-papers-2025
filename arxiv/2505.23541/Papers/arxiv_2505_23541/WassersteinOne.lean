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

public import Papers.arxiv_2505_23541.AppendixA
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Support

/-!
# Bounds in the 1-Wasserstein Metric (`arXiv:2505.23541`, Section 6)

Support-diameter finite-moment bounds, upper and lower 1-Wasserstein stability bounds for Gibbs
posteriors under misfit perturbations (`\Cref{proposition_W1_bounds_misfit_perturbations}`),
upper and lower 1-Wasserstein stability bounds under prior perturbations
(`\Cref{proposition_W1_upper_bound_prior_perturbations}`,
`\Cref{proposition_W1_lower_bound_prior_perturbations}`), Sprungk prefactor comparison
(`L1034–1041`), and two-sided local bi-Lipschitz corollaries on evidence level sets.

## Main declarations

* `hasFiniteMoment_of_isBounded_support`, `integral_dist_rpow_le_diam_support`: bounded support
  yields finite moments of every order and bounds $p$-moments by the support diameter.
* `wassersteinEDist_one_gibbsPosterior_le`,
  `wassersteinEDist_one_gibbsPosterior_upper_eq_of_ae_eq`,
  `wassersteinEDist_one_gibbsPosterior_upper_lt_of_ae_sub_const`,
  `wassersteinEDist_one_gibbsPosterior_le_lpNorm_sub`,
  `lipschitzWith_one_le_wassersteinEDist_one_gibbsPosterior_le`: misfit-perturbation upper bounds,
  sharpness/strictness cases, and $L^1$ misfit comparison
  (`\Cref{sectionW1bounds_misfit_perturbations}`).
* `wassersteinEDist_one_gibbsPosterior_eq_sSup_and_exists`,
  `le_wassersteinEDist_one_gibbsPosterior_of_gibbsPartition_eq`,
  `le_wassersteinEDist_one_gibbsPosterior_of_memLp_top`,
  `wassersteinEDist_one_gibbsPosterior_two_sided_of_gibbsPartition_eq`: Kantorovich–Rubinstein
  misfit duality, attainment, $L^2$ lower bounds, and two-sided evidence-level-set comparison.
* `abs_gibbsPartition_sub_le_lipOnNorm_mul_wassersteinEDist_one`,
  `exists_lipschitzWith_one_gibbsPosterior_prior_eq`,
  `wassersteinEDist_one_gibbsPosterior_prior_eq_of_lipOnENorm_eq_zero`,
  `wassersteinEDist_one_gibbsPosterior_prior_le`, `sprungk_prefactor_le_of_diam_le`:
  prior-perturbation evidence Lipschitz bound, attainment, zero-Lipschitz case, general
  bounded-support upper bound, and comparison with Sprungk's prefactor.
* `exists_lipschitzWith_one_wassersteinEDist_one_prior_eq`,
  `wassersteinEDist_one_gibbsPosterior_prior_two_sided_of_gibbsPartition_eq`: prior-perturbation
  lower bound and two-sided local bi-Lipschitz corollary on evidence level sets. Note that
  `wassersteinEDist_one_gibbsPosterior_prior_le` proves
  `\Cref{proposition_W1_upper_bound_prior_perturbations}` (`L1002`) without needing
  $0 < \lVert f_{\mathrm{opt}} e^{-\Phi} \rVert_{\mathrm{Lip}} < \infty$, by normalizing the
  maximizer at a point in $\supp(\mu_1 + \mu_2)$.

## Source correspondence

* `main.tex` (`arXiv:2505.23541`): Section 6 (`L870–1083`),
  Appendix F (`L1916–2201`).
-/

public section

namespace Papers.arxiv_2505_23541

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Support-diameter finite-moment bounds -/

section SupportDiameterMoments

variable {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
  [SecondCountableTopology Θ]

omit [OpensMeasurableSpace Θ] in
private lemma ae_mem_support (μ : Measure Θ) : ∀ᵐ θ ∂μ, θ ∈ μ.support :=
  ae_iff.mpr μ.support_mem_ae

omit [OpensMeasurableSpace Θ] in
private lemma exists_mem_support (μ : Measure Θ) [NeZero μ] : ∃ x₀ : Θ, x₀ ∈ μ.support :=
  (ae_mem_support μ).exists

/-- A probability measure with bounded support has finite `p`-moment for every `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_of_isBounded_support {μ : Measure Θ} [IsProbabilityMeasure μ]
    (hbdd : Bornology.IsBounded μ.support) (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p μ := by
  obtain ⟨x₀, _⟩ := exists_mem_support μ
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hbdd (ae_mem_support μ)

/-- For a probability measure with bounded support, every `p`-moment (`1 ≤ p < ∞`) about a point in
its support is bounded by the `p`-th power of the support diameter. -/
theorem integral_dist_rpow_le_diam_support {μ : Measure Θ} [IsProbabilityMeasure μ]
    (hbdd : Bornology.IsBounded μ.support) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {x₀ : Θ} (hx₀ : x₀ ∈ μ.support) :
    ∫ θ, dist θ x₀ ^ p.toReal ∂μ ≤ Metric.diam μ.support ^ p.toReal ∧
      (∫ θ, dist θ x₀ ^ p.toReal ∂μ) ^ (1 / p.toReal) ≤ Metric.diam μ.support := by
  have hmom := hasFiniteMoment_of_isBounded_support hbdd p
  have hp_pos : 0 < p.toReal :=
    lt_of_lt_of_le zero_lt_one ((ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp1)
  have hint : Integrable (fun θ ↦ dist θ x₀ ^ p.toReal) μ :=
    integrable_dist_rpow_of_hasFiniteMoment hmom hp_pos.le le_rfl x₀
  have hle : ∫ θ, dist θ x₀ ^ p.toReal ∂μ ≤ Metric.diam μ.support ^ p.toReal := by
    calc ∫ θ, dist θ x₀ ^ p.toReal ∂μ
        ≤ ∫ _ : Θ, Metric.diam μ.support ^ p.toReal ∂μ := by
          refine integral_mono_ae hint (integrable_const _) ?_
          filter_upwards [ae_mem_support μ] with θ hθ
          exact Real.rpow_le_rpow dist_nonneg (Metric.dist_le_diam_of_mem hbdd hθ hx₀) hp_pos.le
      _ = Metric.diam μ.support ^ p.toReal := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨hle, ?_⟩
  calc (∫ θ, dist θ x₀ ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (Metric.diam μ.support ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg _) hle
          (div_nonneg zero_le_one hp_pos.le)
    _ = Metric.diam μ.support := by
        rw [← Real.rpow_mul Metric.diam_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

end SupportDiameterMoments

/-! ### Shared helpers for 1-Wasserstein posterior identities and support bounds -/

section Helpers

variable {Θ : Type*}

private lemma ae_nonneg_of_essInf_eq_zero [MeasurableSpace Θ] {μ : Measure Θ} {Φ : Θ → ℝ}
    (hnn : 0 ≤ᵐ[μ] Φ) (hess : essInf Φ μ = 0) : 0 ≤ᵐ[μ] Φ := by
  have hbdd : IsBoundedUnder (· ≥ ·) (ae μ) Φ := ⟨(0 : ℝ), hnn⟩
  exact (ae_essInf_le hbdd).mono fun θ (hθ : essInf Φ μ ≤ Φ θ) ↦ by
    change (0 : ℝ) ≤ Φ θ
    rwa [hess] at hθ

private lemma integrable_mul_exp_neg_of_integrable_gibbsPosterior [MeasurableSpace Θ]
    {μ : Measure Θ} {Φ : Θ → ℝ} (hprob : IsProbabilityMeasure (gibbsPosterior μ Φ))
    {f : Θ → ℝ} (hf : Integrable f (gibbsPosterior μ Φ)) :
    Integrable (fun θ ↦ f θ * Real.exp (-Φ θ)) μ ∧
      ∫ θ, f θ ∂(gibbsPosterior μ Φ) =
        (gibbsPartition μ Φ)⁻¹ * ∫ θ, f θ * Real.exp (-Φ θ) ∂μ := by
  have hZ := gibbsPartition_pos_of_isProbabilityMeasure hprob
  have hdens : Integrable (fun θ ↦ gibbsDensity μ Φ θ * f θ) μ := by
    simpa only [smul_eq_mul] using (integrable_gibbsPosterior_iff hprob f).mp hf
  have hexp : Integrable (fun θ ↦ f θ * Real.exp (-Φ θ)) μ := by
    refine (hdens.const_mul (gibbsPartition μ Φ)).congr (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    rw [gibbsDensity_apply]
    field_simp [hZ.ne']
  refine ⟨hexp, ?_⟩
  rw [integral_gibbsPosterior_eq hprob f]
  have heq : (fun θ ↦ gibbsDensity μ Φ θ • f θ) =
      fun θ ↦ (gibbsPartition μ Φ)⁻¹ * (f θ * Real.exp (-Φ θ)) := by
    ext θ; rw [gibbsDensity_apply, smul_eq_mul]; ring
  rw [heq, integral_const_mul]

private lemma integral_sub_gibbsPosterior_misfit_eq [MeasurableSpace Θ] {μ : Measure Θ}
    {Φ₁ Φ₂ : Θ → ℝ} (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hprob₂ : IsProbabilityMeasure (gibbsPosterior μ Φ₂)) {f : Θ → ℝ}
    (hf₁ : Integrable f (gibbsPosterior μ Φ₁)) (hf₂ : Integrable f (gibbsPosterior μ Φ₂)) :
    ∫ θ, f θ ∂(gibbsPosterior μ Φ₁) - ∫ θ, f θ ∂(gibbsPosterior μ Φ₂) =
      (gibbsPartition μ Φ₁)⁻¹ *
        (∫ θ, f θ * (Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) ∂μ +
          (∫ θ, f θ ∂(gibbsPosterior μ Φ₂)) *
            (gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁)) := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hprob₁
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hprob₂
  obtain ⟨hi₁, eq₁⟩ := integrable_mul_exp_neg_of_integrable_gibbsPosterior hprob₁ hf₁
  obtain ⟨hi₂, eq₂⟩ := integrable_mul_exp_neg_of_integrable_gibbsPosterior hprob₂ hf₂
  have hdiff : ∫ θ, f θ * (Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) ∂μ =
      ∫ θ, f θ * Real.exp (-Φ₁ θ) ∂μ - ∫ θ, f θ * Real.exp (-Φ₂ θ) ∂μ := by
    rw [← integral_sub hi₁ hi₂]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ by dsimp only; ring)
  rw [eq₁, eq₂, hdiff]
  field_simp [hZ₁.ne', hZ₂.ne']
  ring

private lemma integral_sub_gibbsPosterior_prior_eq [MeasurableSpace Θ] {μ₁ μ₂ : Measure Θ}
    {Φ : Θ → ℝ} (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hprob₂ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ)) {f : Θ → ℝ}
    (hf₁ : Integrable f (gibbsPosterior μ₁ Φ)) (hf₂ : Integrable f (gibbsPosterior μ₂ Φ)) :
    ∫ θ, f θ ∂(gibbsPosterior μ₁ Φ) - ∫ θ, f θ ∂(gibbsPosterior μ₂ Φ) =
      (gibbsPartition μ₁ Φ)⁻¹ *
        (∫ θ, f θ * Real.exp (-Φ θ) ∂μ₁ - ∫ θ, f θ * Real.exp (-Φ θ) ∂μ₂ +
          (∫ θ, f θ ∂(gibbsPosterior μ₂ Φ)) *
            (gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ)) := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hprob₁
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hprob₂
  obtain ⟨_, eq₁⟩ := integrable_mul_exp_neg_of_integrable_gibbsPosterior hprob₁ hf₁
  obtain ⟨_, eq₂⟩ := integrable_mul_exp_neg_of_integrable_gibbsPosterior hprob₂ hf₂
  rw [eq₁, eq₂]
  field_simp [hZ₁.ne', hZ₂.ne']
  ring

private lemma integral_mul_exp_gibbsPosterior [MeasurableSpace Θ] {μ : Measure Θ} {Φ : Θ → ℝ}
    (hprob : IsProbabilityMeasure (gibbsPosterior μ Φ)) (g : Θ → ℝ) :
    ∫ θ, g θ * Real.exp (Φ θ) ∂(gibbsPosterior μ Φ) =
      (gibbsPartition μ Φ)⁻¹ * ∫ θ, g θ ∂μ := by
  rw [integral_gibbsPosterior_eq hprob]
  have heq : (fun θ ↦ gibbsDensity μ Φ θ • (g θ * Real.exp (Φ θ))) =
      fun θ ↦ (gibbsPartition μ Φ)⁻¹ * g θ := by
    ext θ
    rw [gibbsDensity_apply, smul_eq_mul]
    calc (gibbsPartition μ Φ)⁻¹ * Real.exp (-Φ θ) * (g θ * Real.exp (Φ θ))
        = (gibbsPartition μ Φ)⁻¹ * g θ * (Real.exp (-Φ θ) * Real.exp (Φ θ)) := by ring
      _ = (gibbsPartition μ Φ)⁻¹ * g θ := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [heq, integral_const_mul]

private lemma abs_le_diam_of_lipschitzWith_one_apply_zero [PseudoMetricSpace Θ] {s : Set Θ}
    (hbdd : Bornology.IsBounded s) {x₀ : Θ} (hx₀ : x₀ ∈ s) {f : Θ → ℝ} (hf : LipschitzWith 1 f)
    (hf0 : f x₀ = 0) {x : Θ} (hx : x ∈ s) :
    |f x| ≤ Metric.diam s := by
  have h := hf.dist_le_mul x x₀
  rw [Real.dist_eq, hf0, sub_zero, NNReal.coe_one, one_mul] at h
  exact h.trans (Metric.dist_le_diam_of_mem hbdd hx hx₀)

private lemma gibbsPosterior_add_support_eq [TopologicalSpace Θ] [MeasurableSpace Θ]
    {μ₁ μ₂ : Measure Θ} {Φ₁ Φ₂ : Θ → ℝ}
    (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ₁))
    (hprob₂ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ₂)) :
    (gibbsPosterior μ₁ Φ₁ + gibbsPosterior μ₂ Φ₂).support = (μ₁ + μ₂).support := by
  rw [Measure.support_add, Measure.support_add, gibbsPosterior_support_eq μ₁ hprob₁,
    gibbsPosterior_support_eq μ₂ hprob₂]

private lemma exp_neg_le_one_on_support_of_continuousOn [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] [SecondCountableTopology Θ] {μ : Measure Θ} {Φ : Θ → ℝ}
    (hcont : ContinuousOn (fun θ ↦ Real.exp (-Φ θ)) μ.support) (hnn : 0 ≤ᵐ[μ] Φ) :
    ∀ θ ∈ μ.support, Real.exp (-Φ θ) ≤ 1 := by
  intro θ hθ
  by_contra hlt
  push Not at hlt
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousOn_iff.mp hcont θ hθ ((Real.exp (-Φ θ) - 1) / 2) (by linarith)
  have hball_pos : 0 < μ (Metric.ball θ δ) :=
    (Measure.mem_support_iff_forall θ).mp hθ (Metric.ball θ δ)
      (Metric.ball_mem_nhds θ hδ_pos)
  have hne : μ.restrict (Metric.ball θ δ) ≠ 0 := fun h0 ↦
    hball_pos.ne' (by
      have hu : (μ.restrict (Metric.ball θ δ)) univ = 0 := by rw [h0]; rfl
      rwa [Measure.restrict_apply MeasurableSet.univ, univ_inter] at hu)
  have : (ae (μ.restrict (Metric.ball θ δ))).NeBot := ae_neBot.mpr hne
  have hae : ∀ᵐ y ∂(μ.restrict (Metric.ball θ δ)),
      y ∈ Metric.ball θ δ ∧ y ∈ μ.support ∧ 0 ≤ Φ y :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).and
      ((ae_restrict_of_ae (ae_mem_support μ)).and (ae_restrict_of_ae hnn))
  obtain ⟨y, hy_ball, hy_supp, hy_nn⟩ := hae.exists
  have hdist := hδ y hy_supp (Metric.mem_ball.mp hy_ball)
  rw [Real.dist_eq, abs_lt] at hdist
  have hexp_le : Real.exp (-Φ y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy_nn)
  linarith

private lemma le_div_max_of_le_inv_mul {x Z₁ Z₂ C : ℝ}
    (h1 : x ≤ Z₁⁻¹ * C) (h2 : x ≤ Z₂⁻¹ * C) :
    x ≤ C / (Z₁ ⊔ Z₂) := by
  rw [div_eq_inv_mul]
  rcases le_total Z₁ Z₂ with hle | hle
  · rwa [max_eq_right hle]
  · rwa [max_eq_left hle]

private lemma memLp_two_exp_neg_sub [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] [SecondCountableTopology Θ] {μ : Measure Θ} {Φ₁ Φ₂ : Θ → ℝ}
    (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hprob₂ : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hmom₁ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ Φ₁))
    (hmom₂ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ Φ₂))
    (hlip_ne : lipOnENorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) μ.support ≠ ∞) :
    MemLp (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 2 μ := by
  let _ : IsProbabilityMeasure (gibbsPosterior μ Φ₁) := hprob₁
  let _ : IsProbabilityMeasure (gibbsPosterior μ Φ₂) := hprob₂
  have hg₁ : Integrable (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) (gibbsPosterior μ Φ₁) :=
    integrable_of_lipOnENorm_support_ne_top hmom₁ (gibbsPosterior_support_eq μ hprob₁ ▸ hlip_ne)
  have hg₂ : Integrable (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) (gibbsPosterior μ Φ₂) :=
    integrable_of_lipOnENorm_support_ne_top hmom₂ (gibbsPosterior_support_eq μ hprob₂ ▸ hlip_ne)
  have h1 := (integrable_mul_exp_neg_of_integrable_gibbsPosterior hprob₁ hg₁).1
  have h2 := (integrable_mul_exp_neg_of_integrable_gibbsPosterior hprob₂ hg₂).1
  have hsq : Integrable (fun θ ↦ (Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) ^ 2) μ :=
    (h1.sub h2).congr (ae_of_all _ fun θ ↦ by dsimp only [Pi.sub_apply]; ring)
  have hΦ₁_m := aestronglyMeasurable_of_isProbabilityMeasure_gibbsPosterior hprob₁
  have hΦ₂_m := aestronglyMeasurable_of_isProbabilityMeasure_gibbsPosterior hprob₂
  exact (memLp_two_iff_integrable_sq
    ((Real.continuous_exp.comp_aestronglyMeasurable hΦ₁_m.neg).sub
      (Real.continuous_exp.comp_aestronglyMeasurable hΦ₂_m.neg))).mpr hsq

end Helpers

/-! ### Misfit perturbations in 1-Wasserstein metric -/

section MisfitPerturbations

variable {Θ : Type*} [PseudoMetricSpace Θ] [PolishSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

private lemma wassersteinEDist_one_gibbsPosterior_le_single {μ : Measure Θ} [IsProbabilityMeasure μ]
    {Φ₁ Φ₂ : Θ → ℝ} (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hprob₂ : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hmom₁ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ Φ₁))
    (hmom₂ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ Φ₂))
    (hbdd : Bornology.IsBounded μ.support) :
    (TauCeti.wassersteinEDist 1 (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal ≤
      (gibbsPartition μ Φ₁)⁻¹ * (Metric.diam μ.support *
        (lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ +
          |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂|)) := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hprob₁
  have hL₁ := integrable_exp_neg_of_isProbabilityMeasure hprob₁
  have hL₂ := integrable_exp_neg_of_isProbabilityMeasure hprob₂
  let _ : IsProbabilityMeasure (gibbsPosterior μ Φ₁) := hprob₁
  let _ : IsProbabilityMeasure (gibbsPosterior μ Φ₂) := hprob₂
  obtain ⟨x₀, hx₀⟩ := exists_mem_support μ
  obtain ⟨f, hf, hf0, heq⟩ :=
    exists_lipschitzWith_one_apply_eq_zero_integral_sub_eq_wassersteinEDist_one hmom₁ hmom₂ x₀
  have hbd_μ : ∀ᵐ θ ∂μ, |f θ| ≤ Metric.diam μ.support :=
    (ae_mem_support μ).mono fun θ hθ ↦
      abs_le_diam_of_lipschitzWith_one_apply_zero hbdd hx₀ hf hf0 hθ
  have hbd_p2 : ∀ᵐ θ ∂(gibbsPosterior μ Φ₂), |f θ| ≤ Metric.diam μ.support :=
    (gibbsPosterior_support_eq μ hprob₂ ▸ ae_mem_support (gibbsPosterior μ Φ₂)).mono fun θ hθ ↦
      abs_le_diam_of_lipschitzWith_one_apply_zero hbdd hx₀ hf hf0 hθ
  have hf_int : Integrable (fun θ ↦ f θ * (Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ))) μ :=
    ((integrable_mul_exp_neg_of_integrable_gibbsPosterior hprob₁
        (hmom₁.integrable_of_lipschitzWith hf)).1.sub
      (integrable_mul_exp_neg_of_integrable_gibbsPosterior hprob₂
        (hmom₂.integrable_of_lipschitzWith hf)).1).congr
      (ae_of_all _ fun θ ↦ by dsimp only [Pi.sub_apply]; ring)
  have hL_sub : Integrable (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) μ := hL₁.sub hL₂
  have hterm1 : |∫ θ, f θ * (Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) ∂μ| ≤
      Metric.diam μ.support * lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ := by
    rw [lpNorm_one_eq_integral_abs hL_sub, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans
      (integral_mono_ae hf_int.abs (hL_sub.abs.const_mul _) (hbd_μ.mono fun θ hθ ↦ ?_))
    dsimp only
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hθ (abs_nonneg _)
  have hterm2 : |∫ θ, f θ ∂(gibbsPosterior μ Φ₂)| ≤ Metric.diam μ.support := by
    calc |∫ θ, f θ ∂(gibbsPosterior μ Φ₂)|
        ≤ ∫ θ, |f θ| ∂(gibbsPosterior μ Φ₂) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Θ, Metric.diam μ.support ∂(gibbsPosterior μ Φ₂) :=
          integral_mono_ae (hmom₂.integrable_of_lipschitzWith hf).abs (integrable_const _) hbd_p2
      _ = Metric.diam μ.support := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [← heq, integral_sub_gibbsPosterior_misfit_eq hprob₁ hprob₂
    (hmom₁.integrable_of_lipschitzWith hf) (hmom₂.integrable_of_lipschitzWith hf)]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_add_le _ _).trans_eq (by
    rw [abs_mul, abs_sub_comm (gibbsPartition μ Φ₂)]))) (inv_nonneg.mpr hZ₁.le)).trans ?_
  calc (gibbsPartition μ Φ₁)⁻¹ *
        (|∫ θ, f θ * (Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) ∂μ| +
          |∫ θ, f θ ∂(gibbsPosterior μ Φ₂)| * |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂|)
      ≤ (gibbsPartition μ Φ₁)⁻¹ *
          (Metric.diam μ.support * lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ +
            Metric.diam μ.support * |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂|) := by gcongr
    _ = (gibbsPartition μ Φ₁)⁻¹ * (Metric.diam μ.support *
          (lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ +
            |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂|)) := by ring

/-- Upper bound on the 1-Wasserstein distance between Gibbs posteriors under misfit
perturbations for bounded-support priors. -/
theorem wassersteinEDist_one_gibbsPosterior_le {μ : Measure Θ} [IsProbabilityMeasure μ]
    {Φ₁ Φ₂ : Θ → ℝ} (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hprob₂ : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hmom₁ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ Φ₁))
    (hmom₂ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ Φ₂))
    (hbdd : Bornology.IsBounded μ.support) :
    (TauCeti.wassersteinEDist 1 (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal ≤
      Metric.diam μ.support / (gibbsPartition μ Φ₁ ⊔ gibbsPartition μ Φ₂) *
        (lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ +
          |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂|) := by
  have h1 := wassersteinEDist_one_gibbsPosterior_le_single hprob₁ hprob₂ hmom₁ hmom₂ hbdd
  have h2 := wassersteinEDist_one_gibbsPosterior_le_single hprob₂ hprob₁ hmom₂ hmom₁ hbdd
  rw [TauCeti.wassersteinEDist_comm measurable_edist] at h2
  have hlp_comm : lpNorm (fun θ ↦ Real.exp (-Φ₂ θ) - Real.exp (-Φ₁ θ)) 1 μ =
      lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ := by
    have heq : (fun θ ↦ Real.exp (-Φ₂ θ) - Real.exp (-Φ₁ θ)) =
        -(fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) := by
      ext θ; simp only [Pi.neg_apply]; ring
    rw [heq, lpNorm_neg]
  rw [hlp_comm, abs_sub_comm (gibbsPartition μ Φ₂)] at h2
  exact (le_div_max_of_le_inv_mul h1 h2).trans_eq (by ring)

/-- Equality holds in the misfit-perturbation 1-Wasserstein upper bound whenever `Φ₁ =ᵐ[μ] Φ₂`. -/
theorem wassersteinEDist_one_gibbsPosterior_upper_eq_of_ae_eq {μ : Measure Θ}
    {Φ₁ Φ₂ : Θ → ℝ}
    (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hae : Φ₁ =ᵐ[μ] Φ₂) :
    (TauCeti.wassersteinEDist 1 (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal =
      Metric.diam μ.support / (gibbsPartition μ Φ₁ ⊔ gibbsPartition μ Φ₂) *
        (lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ +
          |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂|) := by
  let _ : IsProbabilityMeasure (gibbsPosterior μ Φ₁) := hprob₁
  have hZ_eq : gibbsPartition μ Φ₁ = gibbsPartition μ Φ₂ := by
    rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral]
    exact integral_congr_ae (hae.mono fun θ hθ ↦ by dsimp only; rw [hθ])
  have hpost_eq : gibbsPosterior μ Φ₁ = gibbsPosterior μ Φ₂ := by
    rw [gibbsPosterior_eq_withDensity, gibbsPosterior_eq_withDensity]
    refine withDensity_congr_ae (hae.mono fun θ hθ ↦ ?_)
    dsimp only
    rw [gibbsDensity_apply, gibbsDensity_apply, hZ_eq, hθ]
  have hlp0 : lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ = 0 := by
    rw [← toReal_eLpNorm,
      eLpNorm_congr_ae (hae.mono fun θ hθ ↦
        show Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ) = 0 by rw [hθ, sub_self]),
      toReal_eLpNorm, lpNorm_fun_zero]
  rw [hpost_eq, TauCeti.wassersteinEDist_self, ENNReal.toReal_zero, hZ_eq, hlp0, sub_self,
    abs_zero, add_zero, mul_zero]

/-- When the prior support has positive diameter and `Φ₁ - Φ₂` is a nonzero `μ`-a.e. constant, the
misfit-perturbation 1-Wasserstein upper bound is strict. -/
theorem wassersteinEDist_one_gibbsPosterior_upper_lt_of_ae_sub_const {μ : Measure Θ}
    {Φ₁ Φ₂ : Θ → ℝ}
    (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hprob₂ : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hdiam : 0 < Metric.diam μ.support) {c : ℝ} (hc : c ≠ 0)
    (hconst : (fun θ ↦ Φ₁ θ - Φ₂ θ) =ᵐ[μ] fun _ ↦ c) :
    (TauCeti.wassersteinEDist 1 (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal <
      Metric.diam μ.support / (gibbsPartition μ Φ₁ ⊔ gibbsPartition μ Φ₂) *
        (lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ +
          |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂|) := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hprob₁
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hprob₂
  have hZ_rel : gibbsPartition μ Φ₁ = Real.exp (-c) * gibbsPartition μ Φ₂ := by
    rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral, ← integral_const_mul]
    refine integral_congr_ae (hconst.mono fun θ hθ ↦ ?_)
    dsimp only at hθ ⊢
    rw [← Real.exp_add, show -c + -Φ₂ θ = -Φ₁ θ by linarith]
  have hpost_eq : gibbsPosterior μ Φ₁ = gibbsPosterior μ Φ₂ := by
    rw [gibbsPosterior_eq_withDensity, gibbsPosterior_eq_withDensity]
    refine withDensity_congr_ae (hconst.mono fun θ hθ ↦ ?_)
    dsimp only at hθ ⊢
    rw [gibbsDensity_apply, gibbsDensity_apply, hZ_rel, mul_inv,
      show Φ₁ θ = Φ₂ θ + c by linarith, neg_add, Real.exp_add]
    congr 1
    field_simp [Real.exp_ne_zero c, hZ₂.ne']
  have hlhs :
      (TauCeti.wassersteinEDist 1 (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal = 0 := by
    let _ : IsProbabilityMeasure (gibbsPosterior μ Φ₁) := hprob₁
    rw [hpost_eq, TauCeti.wassersteinEDist_self, ENNReal.toReal_zero]
  have hZdiff_pos : 0 < |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂| := by
    rw [hZ_rel, show Real.exp (-c) * gibbsPartition μ Φ₂ - gibbsPartition μ Φ₂ =
      (Real.exp (-c) - 1) * gibbsPartition μ Φ₂ by ring, abs_mul, abs_of_pos hZ₂]
    refine mul_pos (abs_pos.mpr (sub_ne_zero.mpr fun h1 ↦ ?_)) hZ₂
    exact hc (neg_eq_zero.mp (Real.exp_injective (by simpa only [Real.exp_zero] using h1)))
  rw [hlhs]
  exact mul_pos (div_pos hdiam (lt_of_lt_of_le hZ₁ (le_max_left _ _)))
    (add_pos_of_nonneg_of_pos lpNorm_nonneg hZdiff_pos)

/-- $L^1_\mu$ misfit-difference upper bounds for the 1-Wasserstein distance between Gibbs
posteriors when the normalized nonnegative misfits are $\mu$-integrable. -/
theorem wassersteinEDist_one_gibbsPosterior_le_lpNorm_sub {μ : Measure Θ} [IsProbabilityMeasure μ]
    {Φ₁ Φ₂ : Θ → ℝ} (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hprob₂ : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hmom₁ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ Φ₁))
    (hmom₂ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ Φ₂))
    (hbdd : Bornology.IsBounded μ.support)
    (hnn₁ : 0 ≤ᵐ[μ] Φ₁) (hnn₂ : 0 ≤ᵐ[μ] Φ₂)
    (hess₁ : essInf Φ₁ μ = 0) (hess₂ : essInf Φ₂ μ = 0)
    (hint₁ : Integrable Φ₁ μ) (hint₂ : Integrable Φ₂ μ) :
    (TauCeti.wassersteinEDist 1 (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal ≤
        Metric.diam μ.support / (gibbsPartition μ Φ₁ ⊔ gibbsPartition μ Φ₂) *
          (lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ + |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂|) ∧
      Metric.diam μ.support / (gibbsPartition μ Φ₁ ⊔ gibbsPartition μ Φ₂) *
          (lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ + |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂|) ≤
        2 * Metric.diam μ.support / (gibbsPartition μ Φ₁ ⊔ gibbsPartition μ Φ₂) *
          lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ := by
  have hΦ₁_ae : 0 ≤ᵐ[μ] Φ₁ := ae_nonneg_of_essInf_eq_zero hnn₁ hess₁
  have hΦ₂_ae : 0 ≤ᵐ[μ] Φ₂ := ae_nonneg_of_essInf_eq_zero hnn₂ hess₂
  have hL₁ := integrable_exp_neg_of_isProbabilityMeasure hprob₁
  have hL₂ := integrable_exp_neg_of_isProbabilityMeasure hprob₂
  have hL_sub : Integrable (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) μ := hL₁.sub hL₂
  have hΦ_sub : Integrable (fun θ ↦ Φ₁ θ - Φ₂ θ) μ := hint₁.sub hint₂
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hprob₁
  have hlp_le : lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ ≤
      lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ := by
    rw [lpNorm_one_eq_integral_abs hL_sub, lpNorm_one_eq_integral_abs hΦ_sub]
    refine integral_mono_ae hL_sub.abs hΦ_sub.abs ?_
    filter_upwards [hΦ₁_ae, hΦ₂_ae] with θ h1 h2
    have hbd := (abs_exp_neg_sub_exp_neg_ge_and_le (Φ₁ θ) (Φ₂ θ)).2
    have hmax : Real.exp (-Φ₁ θ) ⊔ Real.exp (-Φ₂ θ) ≤ 1 :=
      max_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h1))
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h2))
    exact hbd.trans (mul_le_of_le_one_left (abs_nonneg _) hmax)
  have hZdiff_le : |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂| ≤
      lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ := by
    refine (abs_gibbsPartition_sub_le_integral_abs_exp_neg_sub hL₁ hL₂).trans ?_
    rwa [← lpNorm_one_eq_integral_abs hL_sub]
  have hbase := wassersteinEDist_one_gibbsPosterior_le hprob₁ hprob₂ hmom₁ hmom₂ hbdd
  have hpref : 0 ≤ Metric.diam μ.support / (gibbsPartition μ Φ₁ ⊔ gibbsPartition μ Φ₂) :=
    div_nonneg Metric.diam_nonneg (le_trans hZ₁.le (le_max_left _ _))
  refine ⟨hbase.trans (mul_le_mul_of_nonneg_left (add_le_add hlp_le le_rfl) hpref), ?_⟩
  calc Metric.diam μ.support / (gibbsPartition μ Φ₁ ⊔ gibbsPartition μ Φ₂) *
        (lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ + |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂|)
      ≤ Metric.diam μ.support / (gibbsPartition μ Φ₁ ⊔ gibbsPartition μ Φ₂) *
          (lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ + lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hZdiff_le) hpref
    _ = 2 * Metric.diam μ.support / (gibbsPartition μ Φ₁ ⊔ gibbsPartition μ Φ₂) *
          lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ := by ring

/-- Two-sided comparison of any 1-Lipschitz dual test integral against the 1-Wasserstein distance
and its $L^1_\mu$ misfit upper bound. -/
theorem lipschitzWith_one_le_wassersteinEDist_one_gibbsPosterior_le {μ : Measure Θ}
    [IsProbabilityMeasure μ] {Φ₁ Φ₂ : Θ → ℝ}
    (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hprob₂ : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hmom₁ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ Φ₁))
    (hmom₂ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ Φ₂))
    (hbdd : Bornology.IsBounded μ.support)
    (hnn₁ : 0 ≤ᵐ[μ] Φ₁) (hnn₂ : 0 ≤ᵐ[μ] Φ₂)
    (hess₁ : essInf Φ₁ μ = 0) (hess₂ : essInf Φ₂ μ = 0)
    (hint₁ : Integrable Φ₁ μ) (hint₂ : Integrable Φ₂ μ)
    {f : Θ → ℝ} (hf : LipschitzWith 1 f) :
    (gibbsPartition μ Φ₁)⁻¹ *
        |∫ θ, f θ * (Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) ∂μ +
          (∫ θ, f θ ∂(gibbsPosterior μ Φ₂)) * (gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁)| ≤
        (TauCeti.wassersteinEDist 1 (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal ∧
      (TauCeti.wassersteinEDist 1 (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal ≤
        Metric.diam μ.support / (gibbsPartition μ Φ₁ ⊔ gibbsPartition μ Φ₂) *
          (lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ + |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂|) := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hprob₁
  let _ : IsProbabilityMeasure (gibbsPosterior μ Φ₁) := hprob₁
  let _ : IsProbabilityMeasure (gibbsPosterior μ Φ₂) := hprob₂
  have hlo : (gibbsPartition μ Φ₁)⁻¹ *
      |∫ θ, f θ * (Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) ∂μ +
        (∫ θ, f θ ∂(gibbsPosterior μ Φ₂)) * (gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁)| ≤
      (TauCeti.wassersteinEDist 1 (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal := by
    rw [← abs_of_pos (inv_pos.mpr hZ₁), ← abs_mul,
      ← integral_sub_gibbsPosterior_misfit_eq hprob₁ hprob₂
        (hmom₁.integrable_of_lipschitzWith hf) (hmom₂.integrable_of_lipschitzWith hf)]
    exact (isGreatest_abs_integral_sub_integral_lipschitzWith_one hmom₁ hmom₂).2 ⟨f, hf, rfl⟩
  exact ⟨hlo, (wassersteinEDist_one_gibbsPosterior_le_lpNorm_sub hprob₁ hprob₂ hmom₁ hmom₂
    hbdd hnn₁ hnn₂ hess₁ hess₂ hint₁ hint₂).1⟩

/-- Exact Kantorovich–Rubinstein duality formula and attainment for the 1-Wasserstein distance
between Gibbs posteriors under misfit perturbations. -/
theorem wassersteinEDist_one_gibbsPosterior_eq_sSup_and_exists {μ : Measure Θ}
    {Φ₁ Φ₂ : Θ → ℝ} (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hprob₂ : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hmom₁ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ Φ₁))
    (hmom₂ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ Φ₂)) :
    (TauCeti.wassersteinEDist 1 (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal =
        (gibbsPartition μ Φ₁)⁻¹ *
          sSup {r : ℝ | ∃ f : Θ → ℝ, LipschitzWith 1 f ∧
            |∫ θ, f θ * (Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) ∂μ +
              (∫ θ, f θ ∂(gibbsPosterior μ Φ₂)) *
                (gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁)| = r} ∧
      ∃ f : Θ → ℝ, LipschitzWith 1 f ∧
        (TauCeti.wassersteinEDist 1 (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal =
          (gibbsPartition μ Φ₁)⁻¹ *
            |∫ θ, f θ * (Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) ∂μ +
              (∫ θ, f θ ∂(gibbsPosterior μ Φ₂)) *
                (gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁)| := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hprob₁
  let _ : IsProbabilityMeasure (gibbsPosterior μ Φ₁) := hprob₁
  let _ : IsProbabilityMeasure (gibbsPosterior μ Φ₂) := hprob₂
  have heq_abs : ∀ f : Θ → ℝ, LipschitzWith 1 f →
      |∫ θ, f θ ∂(gibbsPosterior μ Φ₁) - ∫ θ, f θ ∂(gibbsPosterior μ Φ₂)| =
        (gibbsPartition μ Φ₁)⁻¹ *
          |∫ θ, f θ * (Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) ∂μ +
            (∫ θ, f θ ∂(gibbsPosterior μ Φ₂)) *
              (gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁)| := fun f hf ↦ by
    rw [integral_sub_gibbsPosterior_misfit_eq hprob₁ hprob₂
      (hmom₁.integrable_of_lipschitzWith hf) (hmom₂.integrable_of_lipschitzWith hf),
      abs_mul, abs_of_pos (inv_pos.mpr hZ₁)]
  obtain ⟨f_opt, hf_opt, hopt⟩ :=
    exists_lipschitzWith_one_abs_integral_sub_eq_wassersteinEDist_one hmom₁ hmom₂
  have hopt_eq : (TauCeti.wassersteinEDist 1 (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal =
      (gibbsPartition μ Φ₁)⁻¹ *
        |∫ θ, f_opt θ * (Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) ∂μ +
          (∫ θ, f_opt θ ∂(gibbsPosterior μ Φ₂)) *
            (gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁)| :=
    hopt.symm.trans (heq_abs f_opt hf_opt)
  have hgreat : IsGreatest {r : ℝ | ∃ f : Θ → ℝ, LipschitzWith 1 f ∧
      |∫ θ, f θ * (Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) ∂μ +
        (∫ θ, f θ ∂(gibbsPosterior μ Φ₂)) *
          (gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁)| = r}
      (gibbsPartition μ Φ₁ *
        (TauCeti.wassersteinEDist 1 (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal) := by
    refine ⟨⟨f_opt, hf_opt, by rw [hopt_eq, ← mul_assoc, mul_inv_cancel₀ hZ₁.ne', one_mul]⟩, ?_⟩
    rintro r ⟨f, hf, rfl⟩
    have hle := (isGreatest_abs_integral_sub_integral_lipschitzWith_one hmom₁ hmom₂).2 ⟨f, hf, rfl⟩
    rw [heq_abs f hf] at hle
    exact (inv_mul_le_iff₀ hZ₁).mp hle
  have hsSup : (gibbsPartition μ Φ₁)⁻¹ * sSup {r : ℝ | ∃ f : Θ → ℝ, LipschitzWith 1 f ∧
      |∫ θ, f θ * (Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) ∂μ +
        (∫ θ, f θ ∂(gibbsPosterior μ Φ₂)) *
          (gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁)| = r} =
      (TauCeti.wassersteinEDist 1 (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal := by
    rw [hgreat.csSup_eq, ← mul_assoc, inv_mul_cancel₀ hZ₁.ne', one_mul]
  exact ⟨hsSup.symm, f_opt, hf_opt, hopt_eq⟩

/-- Lower bound in $L^2_\mu$ on the 1-Wasserstein distance between equal-evidence Gibbs
posteriors under Lipschitz unnormalized likelihood differences. -/
theorem le_wassersteinEDist_one_gibbsPosterior_of_gibbsPartition_eq {μ : Measure Θ}
    {Φ₁ Φ₂ : Θ → ℝ} (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hprob₂ : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hmom₁ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ Φ₁))
    (hmom₂ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ Φ₂))
    (hZeq : gibbsPartition μ Φ₁ = gibbsPartition μ Φ₂)
    (hlip_ne : lipOnENorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) μ.support ≠ ∞)
    (hlip_pos : 0 < lipOnNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) μ.support) :
    (gibbsPartition μ Φ₁)⁻¹ *
        (lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 2 μ ^ 2 /
          lipOnNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) μ.support) ≤
      (TauCeti.wassersteinEDist 1 (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hprob₁
  let _ : IsProbabilityMeasure (gibbsPosterior μ Φ₁) := hprob₁
  let _ : IsProbabilityMeasure (gibbsPosterior μ Φ₂) := hprob₂
  let g : Θ → ℝ := fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)
  have hsupp_add : (gibbsPosterior μ Φ₁ + gibbsPosterior μ Φ₂).support = μ.support :=
    (gibbsPosterior_add_support_eq hprob₁ hprob₂).trans (by rw [Measure.support_add, union_self])
  have hg₁ : Integrable g (gibbsPosterior μ Φ₁) :=
    integrable_of_lipOnENorm_support_ne_top hmom₁ (gibbsPosterior_support_eq μ hprob₁ ▸ hlip_ne)
  have hg₂ : Integrable g (gibbsPosterior μ Φ₂) :=
    integrable_of_lipOnENorm_support_ne_top hmom₂ (gibbsPosterior_support_eq μ hprob₂ ▸ hlip_ne)
  have hg_mem := memLp_two_exp_neg_sub hprob₁ hprob₂ hmom₁ hmom₂ hlip_ne
  have hid : ∫ θ, g θ ∂(gibbsPosterior μ Φ₁) - ∫ θ, g θ ∂(gibbsPosterior μ Φ₂) =
      (gibbsPartition μ Φ₁)⁻¹ * lpNorm g 2 μ ^ 2 := by
    rw [integral_sub_gibbsPosterior_misfit_eq hprob₁ hprob₂ hg₁ hg₂, hZeq, sub_self, mul_zero,
      add_zero, lpNorm_two_sq_eq_integral_sq hg_mem]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun θ ↦ by dsimp only [g]; ring)
  have hkr := abs_integral_sub_integral_le_lipOnNorm_support_mul_wassersteinEDist_one
    hmom₁ hmom₂ (g := g) (hsupp_add ▸ hlip_ne)
  rw [hsupp_add, hid, abs_mul, abs_of_pos (inv_pos.mpr hZ₁),
    abs_of_nonneg (sq_nonneg _)] at hkr
  rw [mul_div_assoc', div_le_iff₀ hlip_pos, mul_comm _ (lipOnNorm g μ.support)]
  exact hkr

/-- Lower bound in $L^2_\mu$ on the 1-Wasserstein distance in terms of `lpNorm (Φ₁ - Φ₂) 2 μ ^ 2`
when the misfits lie in $L^\infty_\mu$ and preserve evidence. -/
theorem le_wassersteinEDist_one_gibbsPosterior_of_memLp_top {μ : Measure Θ}
    [IsProbabilityMeasure μ] {Φ₁ Φ₂ : Θ → ℝ}
    (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hprob₂ : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hmom₁ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ Φ₁))
    (hmom₂ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ Φ₂))
    (hZeq : gibbsPartition μ Φ₁ = gibbsPartition μ Φ₂)
    (hlip_ne : lipOnENorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) μ.support ≠ ∞)
    (hlip_pos : 0 < lipOnNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) μ.support)
    (hΦ₁_top : MemLp Φ₁ ∞ μ) (hΦ₂_top : MemLp Φ₂ ∞ μ) :
    (Real.exp (-2 * lpNorm Φ₁ ∞ μ) ⊓ Real.exp (-2 * lpNorm Φ₂ ∞ μ)) / gibbsPartition μ Φ₁ *
        (lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 2 μ ^ 2 /
          lipOnNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) μ.support) ≤
      (TauCeti.wassersteinEDist 1 (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hprob₁
  have hdiff_2 : MemLp (fun θ ↦ Φ₁ θ - Φ₂ θ) 2 μ := (hΦ₁_top.sub hΦ₂_top).mono_exponent le_top
  have hexp_2 := memLp_two_exp_neg_sub hprob₁ hprob₂ hmom₁ hmom₂ hlip_ne
  have hae₁ : ∀ᵐ θ ∂μ, Φ₁ θ ≤ lpNorm Φ₁ ∞ μ :=
    (ae_le_lpNorm_exponent_top hΦ₁_top).mono fun θ hθ ↦
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hθ)
  have hae₂ : ∀ᵐ θ ∂μ, Φ₂ θ ≤ lpNorm Φ₂ ∞ μ :=
    (ae_le_lpNorm_exponent_top hΦ₂_top).mono fun θ hθ ↦
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hθ)
  have hsq_le : (Real.exp (-2 * lpNorm Φ₁ ∞ μ) ⊓ Real.exp (-2 * lpNorm Φ₂ ∞ μ)) *
      lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 2 μ ^ 2 ≤
      lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 2 μ ^ 2 := by
    rw [lpNorm_two_sq_eq_integral_sq hdiff_2, lpNorm_two_sq_eq_integral_sq hexp_2,
      ← integral_const_mul]
    refine integral_mono_ae (((memLp_two_iff_integrable_sq hdiff_2.aestronglyMeasurable).mp
      hdiff_2).const_mul _) ((memLp_two_iff_integrable_sq hexp_2.aestronglyMeasurable).mp hexp_2)
      ?_
    filter_upwards [hae₁, hae₂] with θ h1 h2
    have hpt : (Real.exp (-lpNorm Φ₁ ∞ μ) ⊓ Real.exp (-lpNorm Φ₂ ∞ μ)) * |Φ₁ θ - Φ₂ θ| ≤
        |Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)| := by
      have hmin : Real.exp (-lpNorm Φ₁ ∞ μ) ⊓ Real.exp (-lpNorm Φ₂ ∞ μ) ≤
          Real.exp (-Φ₁ θ) ⊓ Real.exp (-Φ₂ θ) :=
        min_le_min (Real.exp_le_exp.mpr (neg_le_neg h1)) (Real.exp_le_exp.mpr (neg_le_neg h2))
      exact (mul_le_mul_of_nonneg_right hmin (abs_nonneg _)).trans
        (abs_exp_neg_sub_exp_neg_ge_and_le (Φ₁ θ) (Φ₂ θ)).1
    have hsq := pow_le_pow_left₀ (mul_nonneg (le_min (Real.exp_pos _).le (Real.exp_pos _).le)
      (abs_nonneg _)) hpt 2
    rw [mul_pow, sq_abs, sq_abs] at hsq
    have hmin_sq : (Real.exp (-lpNorm Φ₁ ∞ μ) ⊓ Real.exp (-lpNorm Φ₂ ∞ μ)) ^ 2 =
        Real.exp (-2 * lpNorm Φ₁ ∞ μ) ⊓ Real.exp (-2 * lpNorm Φ₂ ∞ μ) := by
      have e1 : Real.exp (-lpNorm Φ₁ ∞ μ) ^ 2 = Real.exp (-2 * lpNorm Φ₁ ∞ μ) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (-lpNorm Φ₂ ∞ μ) ^ 2 = Real.exp (-2 * lpNorm Φ₂ ∞ μ) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rcases le_total (Real.exp (-lpNorm Φ₁ ∞ μ)) (Real.exp (-lpNorm Φ₂ ∞ μ)) with hle | hle
      · rw [min_eq_left hle, e1, min_eq_left]
        rw [← e1, ← e2]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hle 2
      · rw [min_eq_right hle, e2, min_eq_right]
        rw [← e1, ← e2]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hle 2
    rwa [hmin_sq] at hsq
  have hbase := le_wassersteinEDist_one_gibbsPosterior_of_gibbsPartition_eq hprob₁ hprob₂
    hmom₁ hmom₂ hZeq hlip_ne hlip_pos
  calc (Real.exp (-2 * lpNorm Φ₁ ∞ μ) ⊓ Real.exp (-2 * lpNorm Φ₂ ∞ μ)) / gibbsPartition μ Φ₁ *
        (lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 2 μ ^ 2 /
          lipOnNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) μ.support)
      = (gibbsPartition μ Φ₁)⁻¹ *
          ((Real.exp (-2 * lpNorm Φ₁ ∞ μ) ⊓ Real.exp (-2 * lpNorm Φ₂ ∞ μ)) *
            lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 2 μ ^ 2 /
            lipOnNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) μ.support) := by ring
    _ ≤ (gibbsPartition μ Φ₁)⁻¹ *
          (lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 2 μ ^ 2 /
            lipOnNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) μ.support) := by
        gcongr
    _ ≤ (TauCeti.wassersteinEDist 1 (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal := hbase

/-- Two-sided 1-Wasserstein stability comparison under misfit perturbations on an evidence
level set for bounded-support priors and $L^\infty_\mu$ normalized nonnegative misfits. -/
theorem wassersteinEDist_one_gibbsPosterior_two_sided_of_gibbsPartition_eq {μ : Measure Θ}
    [IsProbabilityMeasure μ] {Φ₁ Φ₂ : Θ → ℝ}
    (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hprob₂ : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hmom₁ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ Φ₁))
    (hmom₂ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ Φ₂))
    (hbdd : Bornology.IsBounded μ.support)
    (hnn₁ : 0 ≤ᵐ[μ] Φ₁) (hnn₂ : 0 ≤ᵐ[μ] Φ₂)
    (hess₁ : essInf Φ₁ μ = 0) (hess₂ : essInf Φ₂ μ = 0)
    (hΦ₁_top : MemLp Φ₁ ∞ μ) (hΦ₂_top : MemLp Φ₂ ∞ μ)
    (hZeq : gibbsPartition μ Φ₁ = gibbsPartition μ Φ₂)
    (hlip_ne : lipOnENorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) μ.support ≠ ∞)
    (hlip_pos : 0 < lipOnNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) μ.support) :
    (Real.exp (-2 * lpNorm Φ₁ ∞ μ) ⊓ Real.exp (-2 * lpNorm Φ₂ ∞ μ)) / gibbsPartition μ Φ₁ *
        (lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 2 μ ^ 2 /
          lipOnNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) μ.support) ≤
        (TauCeti.wassersteinEDist 1 (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal ∧
      (TauCeti.wassersteinEDist 1 (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal ≤
        Metric.diam μ.support / (gibbsPartition μ Φ₁ ⊔ gibbsPartition μ Φ₂) *
          lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ := by
  have hint₁ : Integrable Φ₁ μ := memLp_one_iff_integrable.mp (hΦ₁_top.mono_exponent le_top)
  have hint₂ : Integrable Φ₂ μ := memLp_one_iff_integrable.mp (hΦ₂_top.mono_exponent le_top)
  have hlo := le_wassersteinEDist_one_gibbsPosterior_of_memLp_top hprob₁ hprob₂ hmom₁ hmom₂ hZeq
    hlip_ne hlip_pos hΦ₁_top hΦ₂_top
  have hhi := (wassersteinEDist_one_gibbsPosterior_le_lpNorm_sub hprob₁ hprob₂ hmom₁ hmom₂ hbdd
    hnn₁ hnn₂ hess₁ hess₂ hint₁ hint₂).1
  rw [show |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂| = 0 from by rw [hZeq, sub_self, abs_zero],
    add_zero] at hhi
  exact ⟨hlo, hhi⟩

end MisfitPerturbations

/-! ### Prior perturbations in 1-Wasserstein metric -/

section PriorPerturbations

variable {Θ : Type*} [PseudoMetricSpace Θ] [PolishSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

/-- Lipschitz bound on the Gibbs evidence constant under 1-Wasserstein perturbations of the prior.
-/
theorem abs_gibbsPartition_sub_le_lipOnNorm_mul_wassersteinEDist_one {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : TauCeti.HasFiniteMoment 1 μ₁) (hμ₂ : TauCeti.HasFiniteMoment 1 μ₂)
    {Φ : Θ → ℝ} (hexp : lipOnENorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support ≠ ∞) :
    |gibbsPartition μ₁ Φ - gibbsPartition μ₂ Φ| ≤
      lipOnNorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support *
        (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal := by
  rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral]
  exact abs_integral_sub_integral_le_lipOnNorm_support_mul_wassersteinEDist_one hμ₁ hμ₂ hexp

/-- Attainment of the 1-Wasserstein distance between Gibbs posteriors with perturbed priors by a
1-Lipschitz dual test function. -/
theorem exists_lipschitzWith_one_gibbsPosterior_prior_eq {μ₁ μ₂ : Measure Θ} {Φ : Θ → ℝ}
    (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hprob₂ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hmom₁ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ₁ Φ))
    (hmom₂ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ₂ Φ)) :
    ∃ f_opt : Θ → ℝ, LipschitzWith 1 f_opt ∧
      (TauCeti.wassersteinEDist 1 (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)).toReal =
        |∫ θ, f_opt θ ∂(gibbsPosterior μ₁ Φ) - ∫ θ, f_opt θ ∂(gibbsPosterior μ₂ Φ)| := by
  let _ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ) := hprob₁
  let _ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ) := hprob₂
  obtain ⟨f, hf, heq⟩ :=
    exists_lipschitzWith_one_abs_integral_sub_eq_wassersteinEDist_one hmom₁ hmom₂
  exact ⟨f, hf, heq.symm⟩

/-- Exact formula and evidence-Lipschitz bound in the degenerate case where `f_opt * exp (-Φ)` is
constant on `(μ₁ + μ₂).support`. -/
theorem wassersteinEDist_one_gibbsPosterior_prior_eq_of_lipOnENorm_eq_zero {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : TauCeti.HasFiniteMoment 1 μ₁) (hμ₂ : TauCeti.HasFiniteMoment 1 μ₂)
    {Φ : Θ → ℝ} (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hprob₂ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hmom₁ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ₁ Φ))
    (hmom₂ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ₂ Φ))
    (hexp : lipOnENorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support ≠ ∞)
    {f_opt : Θ → ℝ} (hf_opt : LipschitzWith 1 f_opt)
    (hopt : (TauCeti.wassersteinEDist 1 (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)).toReal =
      |∫ θ, f_opt θ ∂(gibbsPosterior μ₁ Φ) - ∫ θ, f_opt θ ∂(gibbsPosterior μ₂ Φ)|)
    (hzero : lipOnENorm (fun θ ↦ f_opt θ * Real.exp (-Φ θ)) (μ₁ + μ₂).support = 0) :
    ∃ lam : ℝ,
      (∀ θ ∈ (μ₁ + μ₂).support, f_opt θ = lam * Real.exp (Φ θ)) ∧
      (TauCeti.wassersteinEDist 1 (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)).toReal =
        |lam| * |gibbsPartition μ₁ Φ - gibbsPartition μ₂ Φ| /
          (gibbsPartition μ₁ Φ * gibbsPartition μ₂ Φ) ∧
      |lam| * |gibbsPartition μ₁ Φ - gibbsPartition μ₂ Φ| /
          (gibbsPartition μ₁ Φ * gibbsPartition μ₂ Φ) ≤
        |lam| * lipOnNorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support /
            (gibbsPartition μ₁ Φ * gibbsPartition μ₂ Φ) *
          (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hprob₁
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hprob₂
  let _ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ) := hprob₁
  let _ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ) := hprob₂
  obtain ⟨x₀, hx₀⟩ := exists_mem_support μ₁
  have hx₀_add : x₀ ∈ (μ₁ + μ₂).support := by rw [Measure.support_add]; exact subset_union_left hx₀
  have hconst := (lipOnENorm_eq_zero_iff (fun θ ↦ f_opt θ * Real.exp (-Φ θ))
    (μ₁ + μ₂).support).mp hzero
  refine ⟨f_opt x₀ * Real.exp (-Φ x₀), fun θ hθ ↦ ?_, ?_, ?_⟩
  · calc f_opt θ = f_opt θ * Real.exp (-Φ θ) * Real.exp (Φ θ) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = (f_opt x₀ * Real.exp (-Φ x₀)) * Real.exp (Φ θ) := by rw [hconst θ hθ x₀ hx₀_add]
  · obtain ⟨_, eq₁⟩ := integrable_mul_exp_neg_of_integrable_gibbsPosterior hprob₁
      (hmom₁.integrable_of_lipschitzWith hf_opt)
    obtain ⟨_, eq₂⟩ := integrable_mul_exp_neg_of_integrable_gibbsPosterior hprob₂
      (hmom₂.integrable_of_lipschitzWith hf_opt)
    have hae₁ : (fun θ ↦ f_opt θ * Real.exp (-Φ θ)) =ᵐ[μ₁] fun _ ↦ f_opt x₀ * Real.exp (-Φ x₀) :=
      (ae_mem_support μ₁).mono fun θ hθ ↦
        hconst θ (by rw [Measure.support_add]; exact subset_union_left hθ) x₀ hx₀_add
    have hae₂ : (fun θ ↦ f_opt θ * Real.exp (-Φ θ)) =ᵐ[μ₂] fun _ ↦ f_opt x₀ * Real.exp (-Φ x₀) :=
      (ae_mem_support μ₂).mono fun θ hθ ↦
        hconst θ (by rw [Measure.support_add]; exact subset_union_right hθ) x₀ hx₀_add
    have hi₁ : ∫ θ, f_opt θ * Real.exp (-Φ θ) ∂μ₁ = f_opt x₀ * Real.exp (-Φ x₀) := by
      rw [integral_congr_ae hae₁, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hi₂ : ∫ θ, f_opt θ * Real.exp (-Φ θ) ∂μ₂ = f_opt x₀ * Real.exp (-Φ x₀) := by
      rw [integral_congr_ae hae₂, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hopt, eq₁, eq₂, hi₁, hi₂]
    have halg : (gibbsPartition μ₁ Φ)⁻¹ * (f_opt x₀ * Real.exp (-Φ x₀)) -
        (gibbsPartition μ₂ Φ)⁻¹ * (f_opt x₀ * Real.exp (-Φ x₀)) =
        (f_opt x₀ * Real.exp (-Φ x₀)) *
          ((gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ) /
            (gibbsPartition μ₁ Φ * gibbsPartition μ₂ Φ)) := by
      field_simp [hZ₁.ne', hZ₂.ne']
    rw [halg, abs_mul, abs_div, abs_sub_comm (gibbsPartition μ₂ Φ),
      abs_of_pos (mul_pos hZ₁ hZ₂), mul_div_assoc']
  · have hZ_le := abs_gibbsPartition_sub_le_lipOnNorm_mul_wassersteinEDist_one hμ₁ hμ₂ hexp
    have hcoeff : 0 ≤ |f_opt x₀ * Real.exp (-Φ x₀)| / (gibbsPartition μ₁ Φ * gibbsPartition μ₂ Φ) :=
      div_nonneg (abs_nonneg _) (mul_pos hZ₁ hZ₂).le
    calc |f_opt x₀ * Real.exp (-Φ x₀)| * |gibbsPartition μ₁ Φ - gibbsPartition μ₂ Φ| /
          (gibbsPartition μ₁ Φ * gibbsPartition μ₂ Φ)
        = |f_opt x₀ * Real.exp (-Φ x₀)| / (gibbsPartition μ₁ Φ * gibbsPartition μ₂ Φ) *
            |gibbsPartition μ₁ Φ - gibbsPartition μ₂ Φ| := by ring
      _ ≤ |f_opt x₀ * Real.exp (-Φ x₀)| / (gibbsPartition μ₁ Φ * gibbsPartition μ₂ Φ) *
            (lipOnNorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support *
              (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal) :=
          mul_le_mul_of_nonneg_left hZ_le hcoeff
      _ = |f_opt x₀ * Real.exp (-Φ x₀)| * lipOnNorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support /
            (gibbsPartition μ₁ Φ * gibbsPartition μ₂ Φ) *
            (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal := by ring

private lemma wassersteinEDist_one_gibbsPosterior_prior_le_single {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : TauCeti.HasFiniteMoment 1 μ₁) (hμ₂ : TauCeti.HasFiniteMoment 1 μ₂)
    {Φ : Θ → ℝ} (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hprob₂ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hmom₁ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ₁ Φ))
    (hmom₂ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ₂ Φ))
    (hexp : lipOnENorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support ≠ ∞)
    (hbdd : Bornology.IsBounded (μ₁ + μ₂).support)
    (hexp_le : ∀ θ ∈ (μ₁ + μ₂).support, Real.exp (-Φ θ) ≤ 1) :
    (TauCeti.wassersteinEDist 1 (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)).toReal ≤
      (gibbsPartition μ₁ Φ)⁻¹ *
        ((1 + lipOnNorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support *
            Metric.diam (μ₁ + μ₂).support) *
          (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal +
          |gibbsPartition μ₁ Φ - gibbsPartition μ₂ Φ| * Metric.diam (μ₁ + μ₂).support) := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hprob₁
  let _ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ) := hprob₁
  let _ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ) := hprob₂
  obtain ⟨x₀, hx₀⟩ := exists_mem_support μ₁
  have hx₀_add : x₀ ∈ (μ₁ + μ₂).support := by rw [Measure.support_add]; exact subset_union_left hx₀
  obtain ⟨g, hg_lip, hg0, heq⟩ :=
    exists_lipschitzWith_one_apply_eq_zero_integral_sub_eq_wassersteinEDist_one hmom₁ hmom₂ x₀
  have hg_bd : ∀ θ ∈ (μ₁ + μ₂).support, |g θ| ≤ Metric.diam (μ₁ + μ₂).support := fun θ hθ ↦
    abs_le_diam_of_lipschitzWith_one_apply_zero hbdd hx₀_add hg_lip hg0 hθ
  have hg_lip_enorm : lipOnENorm g (μ₁ + μ₂).support ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (lipOnENorm_le_iff.mpr hg_lip.lipschitzOnWith)
  have hg_lip_le : lipOnNorm g (μ₁ + μ₂).support ≤ 1 :=
    (lipOnNorm_le_iff hg_lip_enorm).mpr hg_lip.lipschitzOnWith
  have hexp_bd : ∀ θ ∈ (μ₁ + μ₂).support, |Real.exp (-Φ θ)| ≤ 1 := fun θ hθ ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact hexp_le θ hθ
  have hprod_ne : lipOnENorm (fun θ ↦ g θ * Real.exp (-Φ θ)) (μ₁ + μ₂).support ≠ ∞ :=
    lipOnENorm_mul_ne_top hg_lip_enorm hexp hg_bd hexp_bd
  have hprod_lip : lipOnNorm (fun θ ↦ g θ * Real.exp (-Φ θ)) (μ₁ + μ₂).support ≤
      1 + lipOnNorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support *
        Metric.diam (μ₁ + μ₂).support := by
    have hmul := lipOnNorm_mul_le hg_lip_enorm hexp hg_bd hexp_bd
    linarith [mul_le_mul_of_nonneg_left hg_lip_le zero_le_one]
  have hterm1 : |∫ θ, g θ * Real.exp (-Φ θ) ∂μ₁ - ∫ θ, g θ * Real.exp (-Φ θ) ∂μ₂| ≤
      (1 + lipOnNorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support *
          Metric.diam (μ₁ + μ₂).support) *
        (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal :=
    (abs_integral_sub_integral_le_lipOnNorm_support_mul_wassersteinEDist_one
      hμ₁ hμ₂ hprod_ne).trans (mul_le_mul_of_nonneg_right hprod_lip ENNReal.toReal_nonneg)
  have hterm2 : |∫ θ, g θ ∂(gibbsPosterior μ₂ Φ)| ≤ Metric.diam (μ₁ + μ₂).support := by
    have hae2 : ∀ᵐ θ ∂(gibbsPosterior μ₂ Φ), |g θ| ≤ Metric.diam (μ₁ + μ₂).support :=
      (gibbsPosterior_support_eq μ₂ hprob₂ ▸ ae_mem_support (gibbsPosterior μ₂ Φ)).mono fun θ hθ ↦
        hg_bd θ (by rw [Measure.support_add]; exact subset_union_right hθ)
    calc |∫ θ, g θ ∂(gibbsPosterior μ₂ Φ)|
        ≤ ∫ θ, |g θ| ∂(gibbsPosterior μ₂ Φ) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Θ, Metric.diam (μ₁ + μ₂).support ∂(gibbsPosterior μ₂ Φ) :=
          integral_mono_ae (hmom₂.integrable_of_lipschitzWith hg_lip).abs (integrable_const _) hae2
      _ = Metric.diam (μ₁ + μ₂).support := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [← heq, integral_sub_gibbsPosterior_prior_eq hprob₁ hprob₂
    (hmom₁.integrable_of_lipschitzWith hg_lip) (hmom₂.integrable_of_lipschitzWith hg_lip)]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_add_le _ _).trans_eq (by
    rw [abs_mul, abs_sub_comm (gibbsPartition μ₂ Φ)]))) (inv_nonneg.mpr hZ₁.le)).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add hterm1 ?_) (inv_nonneg.mpr hZ₁.le)
  calc |∫ θ, g θ ∂(gibbsPosterior μ₂ Φ)| * |gibbsPartition μ₁ Φ - gibbsPartition μ₂ Φ|
      ≤ Metric.diam (μ₁ + μ₂).support * |gibbsPartition μ₁ Φ - gibbsPartition μ₂ Φ| :=
        mul_le_mul_of_nonneg_right hterm2 (abs_nonneg _)
    _ = |gibbsPartition μ₁ Φ - gibbsPartition μ₂ Φ| * Metric.diam (μ₁ + μ₂).support := by ring

/-- Bounded-support 1-Wasserstein upper bounds for Gibbs posteriors under prior perturbations. -/
theorem wassersteinEDist_one_gibbsPosterior_prior_le {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : TauCeti.HasFiniteMoment 1 μ₁) (hμ₂ : TauCeti.HasFiniteMoment 1 μ₂)
    {Φ : Θ → ℝ} (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hprob₂ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hmom₁ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ₁ Φ))
    (hmom₂ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ₂ Φ))
    (hexp : lipOnENorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support ≠ ∞)
    (hbdd : Bornology.IsBounded (μ₁ + μ₂).support)
    (hnn₁ : 0 ≤ᵐ[μ₁] Φ) (hnn₂ : 0 ≤ᵐ[μ₂] Φ)
    (hess₁ : essInf Φ μ₁ = 0) (hess₂ : essInf Φ μ₂ = 0) :
    (TauCeti.wassersteinEDist 1 (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)).toReal ≤
        (1 + lipOnNorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support *
            Metric.diam (μ₁ + μ₂).support) /
          (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ) *
          (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal +
        |gibbsPartition μ₁ Φ - gibbsPartition μ₂ Φ| /
          (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ) *
          Metric.diam (μ₁ + μ₂).support ∧
      (1 + lipOnNorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support *
            Metric.diam (μ₁ + μ₂).support) /
          (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ) *
          (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal +
        |gibbsPartition μ₁ Φ - gibbsPartition μ₂ Φ| /
          (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ) *
          Metric.diam (μ₁ + μ₂).support ≤
        (1 + 2 * lipOnNorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support *
            Metric.diam (μ₁ + μ₂).support) *
          ((TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal /
            (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ)) := by
  have hΦ_add : 0 ≤ᵐ[μ₁ + μ₂] Φ := ae_add_measure_iff.mpr
    ⟨ae_nonneg_of_essInf_eq_zero hnn₁ hess₁, ae_nonneg_of_essInf_eq_zero hnn₂ hess₂⟩
  have hexp_le : ∀ θ ∈ (μ₁ + μ₂).support, Real.exp (-Φ θ) ≤ 1 :=
    exp_neg_le_one_on_support_of_continuousOn
      (lipschitzOnWith_toNNReal_lipOnENorm hexp).continuousOn hΦ_add
  have h1 := wassersteinEDist_one_gibbsPosterior_prior_le_single hμ₁ hμ₂ hprob₁ hprob₂ hmom₁ hmom₂
    hexp hbdd hexp_le
  have h2 := wassersteinEDist_one_gibbsPosterior_prior_le_single hμ₂ hμ₁ hprob₂ hprob₁ hmom₂ hmom₁
    (add_comm μ₂ μ₁ ▸ hexp) (add_comm μ₂ μ₁ ▸ hbdd) (fun θ hθ ↦ hexp_le θ (add_comm μ₁ μ₂ ▸ hθ))
  rw [TauCeti.wassersteinEDist_comm measurable_edist (μ := gibbsPosterior μ₂ Φ), add_comm μ₂ μ₁,
    TauCeti.wassersteinEDist_comm measurable_edist (μ := μ₂),
    abs_sub_comm (gibbsPartition μ₂ Φ)] at h2
  have hfirst : (TauCeti.wassersteinEDist 1 (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)).toReal ≤
      (1 + lipOnNorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support *
          Metric.diam (μ₁ + μ₂).support) /
        (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ) *
        (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal +
      |gibbsPartition μ₁ Φ - gibbsPartition μ₂ Φ| /
        (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ) *
        Metric.diam (μ₁ + μ₂).support :=
    (le_div_max_of_le_inv_mul h1 h2).trans_eq (by ring)
  refine ⟨hfirst, ?_⟩
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hprob₁
  have hZ_max_pos : 0 < gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ :=
    lt_of_lt_of_le hZ₁ (le_max_left _ _)
  have hZ_le := abs_gibbsPartition_sub_le_lipOnNorm_mul_wassersteinEDist_one hμ₁ hμ₂ hexp
  have hstep : |gibbsPartition μ₁ Φ - gibbsPartition μ₂ Φ| /
        (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ) *
        Metric.diam (μ₁ + μ₂).support ≤
      (lipOnNorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support *
          (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal) /
        (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ) *
        Metric.diam (μ₁ + μ₂).support := by
    have hcoeff : 0 ≤ Metric.diam (μ₁ + μ₂).support / (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ) :=
      div_nonneg Metric.diam_nonneg hZ_max_pos.le
    calc |gibbsPartition μ₁ Φ - gibbsPartition μ₂ Φ| /
          (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ) *
          Metric.diam (μ₁ + μ₂).support
        = Metric.diam (μ₁ + μ₂).support / (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ) *
            |gibbsPartition μ₁ Φ - gibbsPartition μ₂ Φ| := by ring
      _ ≤ Metric.diam (μ₁ + μ₂).support / (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ) *
            (lipOnNorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support *
              (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal) :=
          mul_le_mul_of_nonneg_left hZ_le hcoeff
      _ = (lipOnNorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support *
            (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal) /
            (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ) *
            Metric.diam (μ₁ + μ₂).support := by ring
  calc (1 + lipOnNorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support *
          Metric.diam (μ₁ + μ₂).support) /
        (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ) *
        (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal +
      |gibbsPartition μ₁ Φ - gibbsPartition μ₂ Φ| /
        (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ) *
        Metric.diam (μ₁ + μ₂).support
      ≤ (1 + lipOnNorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support *
            Metric.diam (μ₁ + μ₂).support) /
          (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ) *
          (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal +
        (lipOnNorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support *
            (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal) /
          (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ) *
          Metric.diam (μ₁ + μ₂).support := add_le_add le_rfl hstep
    _ = (1 + 2 * lipOnNorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support *
          Metric.diam (μ₁ + μ₂).support) *
        ((TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal /
          (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ)) := by ring

/-- Sufficient condition under which the bounded-support prior-perturbation prefactor improves on
Sprungk's sequential prefactor. -/
theorem sprungk_prefactor_le_of_diam_le (L D m₁ Z₁ Z₂ : ℝ)
    (hL : 0 ≤ L) (hD_nn : 0 ≤ D) (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂)
    (hD : D ≤ (1 + L * D) * (m₁ / Z₁)) :
    (1 + 2 * L * D) / (Z₁ ⊔ Z₂) ≤ (1 + L * D) / Z₂ * (1 + L * m₁ / Z₁) := by
  have hLD : L * D ≤ (1 + L * D) * (L * m₁ / Z₁) :=
    (mul_le_mul_of_nonneg_left hD hL).trans_eq (by ring)
  have hnum : 1 + 2 * L * D ≤ (1 + L * D) * (1 + L * m₁ / Z₁) := by linarith
  have hnum_nn : 0 ≤ 1 + 2 * L * D := by positivity
  have hZmax : Z₂ ≤ Z₁ ⊔ Z₂ := le_max_right Z₁ Z₂
  have hZmax_pos : 0 < Z₁ ⊔ Z₂ := lt_of_lt_of_le hZ₁ (le_max_left Z₁ Z₂)
  calc (1 + 2 * L * D) / (Z₁ ⊔ Z₂)
      ≤ (1 + 2 * L * D) / Z₂ := div_le_div_of_nonneg_left hnum_nn hZ₂ hZmax
    _ ≤ ((1 + L * D) * (1 + L * m₁ / Z₁)) / Z₂ := div_le_div_of_nonneg_right hnum hZ₂.le
    _ = (1 + L * D) / Z₂ * (1 + L * m₁ / Z₁) := by ring

/-- Dual representation and lower bound for the 1-Wasserstein distance between priors in terms of
the corresponding Gibbs posteriors. -/
theorem exists_lipschitzWith_one_wassersteinEDist_one_prior_eq {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : TauCeti.HasFiniteMoment 1 μ₁) (hμ₂ : TauCeti.HasFiniteMoment 1 μ₂)
    {Φ : Θ → ℝ} (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hprob₂ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hmom₁ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ₁ Φ))
    (hmom₂ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ₂ Φ)) :
    ∃ g_opt : Θ → ℝ, LipschitzWith 1 g_opt ∧
      (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal =
        gibbsPartition μ₁ Φ *
          |∫ θ, g_opt θ * Real.exp (Φ θ) ∂(gibbsPosterior μ₁ Φ) -
            ∫ θ, g_opt θ * Real.exp (Φ θ) ∂(gibbsPosterior μ₂ Φ) +
            (∫ θ, g_opt θ ∂μ₂) * ((gibbsPartition μ₂ Φ)⁻¹ - (gibbsPartition μ₁ Φ)⁻¹)| ∧
      (gibbsPartition μ₁ Φ = gibbsPartition μ₂ Φ →
        lipOnENorm (fun θ ↦ g_opt θ * Real.exp (Φ θ)) (μ₁ + μ₂).support ≠ ∞ →
        (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal ≤
          gibbsPartition μ₁ Φ *
            lipOnNorm (fun θ ↦ g_opt θ * Real.exp (Φ θ)) (μ₁ + μ₂).support *
            (TauCeti.wassersteinEDist 1 (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)).toReal) ∧
      (gibbsPartition μ₁ Φ = gibbsPartition μ₂ Φ →
        lipOnENorm (fun θ ↦ g_opt θ * Real.exp (Φ θ)) (μ₁ + μ₂).support = 0 →
        (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal =
          gibbsPartition μ₁ Φ *
            lipOnNorm (fun θ ↦ g_opt θ * Real.exp (Φ θ)) (μ₁ + μ₂).support *
            (TauCeti.wassersteinEDist 1 (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)).toReal) := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hprob₁
  let _ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ) := hprob₁
  let _ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ) := hprob₂
  obtain ⟨g_opt, hg_lip, hg_eq⟩ :=
    exists_lipschitzWith_one_abs_integral_sub_eq_wassersteinEDist_one hμ₁ hμ₂
  have hid : (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal =
      gibbsPartition μ₁ Φ *
        |∫ θ, g_opt θ * Real.exp (Φ θ) ∂(gibbsPosterior μ₁ Φ) -
          ∫ θ, g_opt θ * Real.exp (Φ θ) ∂(gibbsPosterior μ₂ Φ) +
          (∫ θ, g_opt θ ∂μ₂) * ((gibbsPartition μ₂ Φ)⁻¹ - (gibbsPartition μ₁ Φ)⁻¹)| := by
    calc (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal
        = |∫ θ, g_opt θ ∂μ₁ - ∫ θ, g_opt θ ∂μ₂| := hg_eq.symm
      _ = |gibbsPartition μ₁ Φ *
            (∫ θ, g_opt θ * Real.exp (Φ θ) ∂(gibbsPosterior μ₁ Φ) -
              ∫ θ, g_opt θ * Real.exp (Φ θ) ∂(gibbsPosterior μ₂ Φ) +
              (∫ θ, g_opt θ ∂μ₂) * ((gibbsPartition μ₂ Φ)⁻¹ - (gibbsPartition μ₁ Φ)⁻¹))| := by
          congr 1
          rw [integral_mul_exp_gibbsPosterior hprob₁, integral_mul_exp_gibbsPosterior hprob₂]
          field_simp [hZ₁.ne']
          ring
      _ = gibbsPartition μ₁ Φ *
            |∫ θ, g_opt θ * Real.exp (Φ θ) ∂(gibbsPosterior μ₁ Φ) -
              ∫ θ, g_opt θ * Real.exp (Φ θ) ∂(gibbsPosterior μ₂ Φ) +
              (∫ θ, g_opt θ ∂μ₂) * ((gibbsPartition μ₂ Φ)⁻¹ - (gibbsPartition μ₁ Φ)⁻¹)| := by
          rw [abs_mul, abs_of_pos hZ₁]
  have hle_eqZ : gibbsPartition μ₁ Φ = gibbsPartition μ₂ Φ →
      lipOnENorm (fun θ ↦ g_opt θ * Real.exp (Φ θ)) (μ₁ + μ₂).support ≠ ∞ →
      (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal ≤
        gibbsPartition μ₁ Φ *
          lipOnNorm (fun θ ↦ g_opt θ * Real.exp (Φ θ)) (μ₁ + μ₂).support *
          (TauCeti.wassersteinEDist 1 (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)).toReal := by
    intro hZeq hlip_ne
    have hkr := abs_integral_sub_integral_le_lipOnNorm_support_mul_wassersteinEDist_one
      hmom₁ hmom₂ (g := fun θ ↦ g_opt θ * Real.exp (Φ θ))
      (gibbsPosterior_add_support_eq hprob₁ hprob₂ ▸ hlip_ne)
    rw [gibbsPosterior_add_support_eq hprob₁ hprob₂] at hkr
    have hid' : (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal = gibbsPartition μ₁ Φ *
        |∫ θ, g_opt θ * Real.exp (Φ θ) ∂(gibbsPosterior μ₁ Φ) -
          ∫ θ, g_opt θ * Real.exp (Φ θ) ∂(gibbsPosterior μ₂ Φ)| := by
      rw [hid, ← hZeq, sub_self, mul_zero, add_zero]
    rw [hid', mul_assoc]
    exact mul_le_mul_of_nonneg_left hkr hZ₁.le
  refine ⟨g_opt, hg_lip, hid, hle_eqZ, fun hZeq hzero ↦ ?_⟩
  have hle := hle_eqZ hZeq (by simp [hzero])
  have hzero_real : lipOnNorm (fun θ ↦ g_opt θ * Real.exp (Φ θ)) (μ₁ + μ₂).support = 0 := by
    rw [lipOnNorm_def, hzero, ENNReal.toReal_zero]
  rw [hzero_real, mul_zero, zero_mul] at hle ⊢
  exact le_antisymm hle ENNReal.toReal_nonneg

/-- Two-sided local bi-Lipschitz 1-Wasserstein comparison for the prior-to-posterior map on
bounded-support evidence level sets, with a 1-Lipschitz Kantorovich–Rubinstein maximizer `g_opt`
attaining `W₁(μ₁, μ₂)`. -/
theorem wassersteinEDist_one_gibbsPosterior_prior_two_sided_of_gibbsPartition_eq
    {μ₁ μ₂ : Measure Θ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : TauCeti.HasFiniteMoment 1 μ₁) (hμ₂ : TauCeti.HasFiniteMoment 1 μ₂)
    {Φ : Θ → ℝ} (hprob₁ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hprob₂ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hmom₁ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ₁ Φ))
    (hmom₂ : TauCeti.HasFiniteMoment 1 (gibbsPosterior μ₂ Φ))
    (hexp : lipOnENorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support ≠ ∞)
    (hbdd : Bornology.IsBounded (μ₁ + μ₂).support)
    (hnn₁ : 0 ≤ᵐ[μ₁] Φ) (hnn₂ : 0 ≤ᵐ[μ₂] Φ)
    (hess₁ : essInf Φ μ₁ = 0) (hess₂ : essInf Φ μ₂ = 0)
    (hZeq : gibbsPartition μ₁ Φ = gibbsPartition μ₂ Φ) :
    ∃ g_opt : Θ → ℝ, LipschitzWith 1 g_opt ∧
      (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal = |∫ θ, g_opt θ ∂μ₁ - ∫ θ, g_opt θ ∂μ₂| ∧
      (0 < lipOnNorm (fun θ ↦ g_opt θ * Real.exp (Φ θ)) (μ₁ + μ₂).support →
        (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal /
            (gibbsPartition μ₁ Φ *
              lipOnNorm (fun θ ↦ g_opt θ * Real.exp (Φ θ)) (μ₁ + μ₂).support) ≤
          (TauCeti.wassersteinEDist 1 (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)).toReal) ∧
      (TauCeti.wassersteinEDist 1 (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)).toReal ≤
        (1 + lipOnNorm (fun θ ↦ Real.exp (-Φ θ)) (μ₁ + μ₂).support *
            Metric.diam (μ₁ + μ₂).support) /
          gibbsPartition μ₁ Φ * (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hprob₁
  obtain ⟨g_opt, hg_lip, hid, hle_eqZ, _⟩ :=
    exists_lipschitzWith_one_wassersteinEDist_one_prior_eq hμ₁ hμ₂ hprob₁ hprob₂ hmom₁ hmom₂
  have hid_kr : (TauCeti.wassersteinEDist 1 μ₁ μ₂).toReal =
      |∫ θ, g_opt θ ∂μ₁ - ∫ θ, g_opt θ ∂μ₂| := by
    rw [hid, integral_mul_exp_gibbsPosterior hprob₁, integral_mul_exp_gibbsPosterior hprob₂]
    calc gibbsPartition μ₁ Φ *
          |(gibbsPartition μ₁ Φ)⁻¹ * ∫ θ, g_opt θ ∂μ₁ -
            (gibbsPartition μ₂ Φ)⁻¹ * ∫ θ, g_opt θ ∂μ₂ +
            (∫ θ, g_opt θ ∂μ₂) * ((gibbsPartition μ₂ Φ)⁻¹ - (gibbsPartition μ₁ Φ)⁻¹)|
        = |gibbsPartition μ₁ Φ| *
            |(gibbsPartition μ₁ Φ)⁻¹ * (∫ θ, g_opt θ ∂μ₁ - ∫ θ, g_opt θ ∂μ₂)| := by
          rw [abs_of_pos hZ₁]; congr 2; ring
      _ = |gibbsPartition μ₁ Φ *
            ((gibbsPartition μ₁ Φ)⁻¹ * (∫ θ, g_opt θ ∂μ₁ - ∫ θ, g_opt θ ∂μ₂))| :=
          (abs_mul _ _).symm
      _ = |∫ θ, g_opt θ ∂μ₁ - ∫ θ, g_opt θ ∂μ₂| := by
          rw [← mul_assoc, mul_inv_cancel₀ hZ₁.ne', one_mul]
  have hup := (wassersteinEDist_one_gibbsPosterior_prior_le hμ₁ hμ₂ hprob₁ hprob₂ hmom₁ hmom₂
    hexp hbdd hnn₁ hnn₂ hess₁ hess₂).1
  rw [hZeq, max_self, sub_self, abs_zero, zero_div, zero_mul, add_zero, ← hZeq] at hup
  refine ⟨g_opt, hg_lip, hid_kr, fun hpos ↦ ?_, hup⟩
  have hne_top : lipOnENorm (fun θ ↦ g_opt θ * Real.exp (Φ θ)) (μ₁ + μ₂).support ≠ ∞ := by
    intro htop
    rw [lipOnNorm_def, htop, ENNReal.toReal_top] at hpos
    exact lt_irrefl 0 hpos
  have hden_pos : 0 < gibbsPartition μ₁ Φ *
      lipOnNorm (fun θ ↦ g_opt θ * Real.exp (Φ θ)) (μ₁ + μ₂).support := mul_pos hZ₁ hpos
  exact (div_le_iff₀' hden_pos).mpr (hle_eqZ hZeq hne_top)

end PriorPerturbations

end Papers.arxiv_2505_23541
