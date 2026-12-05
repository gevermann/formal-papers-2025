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
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Section 3: Bounds in the Total Variation Metric (`arXiv:2505.23541`)

Formalization of Section 3 (`\Cref{sectionTVbounds}`) and Appendix C
(`\Cref{section_TVbounds_proofs}`) of Cvetković–Lie, *Upper and lower bounds for local Lipschitz
stability of Bayesian posteriors* (`arXiv:2505.23541`).

## Main declarations

* Translated uniform measure example (`\Cref{example_translated_uniform_measure}`):
  `example_translated_uniform_measure`.
* Misfit perturbations via local Lipschitz continuity and nonnegativity reduction
  (`\Cref{proposition_TV_bounds_misfit_perturbations_via_Lipschitz_continuity}`,
  `\Cref{remark_nonnegativity_hypothesis}`, level-set corollary):
  `tvDist_gibbsPosterior_le_of_nonneg_integrable`, `tvDist_gibbsPosterior_ge_of_memLp_top`,
  `tvDist_gibbsPosterior_eq_zero_iff`, `tvDist_gibbsPosterior_eq_bounds_of_sub_ae_const`,
  `tvDist_gibbsPosterior_level_set_biLipschitz`, `essInf_sub_essInf_eq_zero`,
  `remark_nonnegativity_hypothesis`.
* Misfit perturbations via triangle inequality
  (`\Cref{proposition_TV_bounds_misfit_perturbations_via_triangle_inequality}`,
  `\Cref{remark_L1_norm_unnormalised_likelihoods_and_absolute_difference_normalisation_constants}`):
  `tvDist_gibbsPosterior_le_triangle`, `lpNorm_exp_neg_sub_le_lpNorm_of_nonneg`,
  `lpNorm_exp_neg_sub_le_lpNorm_of_essInf_eq_zero`, `tvDist_gibbsPosterior_gt_piecewise`,
  `tvDist_gibbsPosterior_ge_piecewise`, `abs_gibbsPartition_sub_ge_of_ae_ordered`.
* Prior perturbations via triangle inequality and local Lipschitz continuity
  (`\Cref{proposition_TV_bounds_prior_perturbation_via_triangle_inequality}`,
  `\Cref{remark_TV_bounds_noninjectivity_prior_based_maps}`,
  `\Cref{proposition_TV_bounds_prior_perturbations_via_Lipschitz_continuity}`,
  prior level-set corollary):
  `essInf_add_measure_eq_zero_of_nonneg`, `tvDist_gibbsPosterior_prior_le_of_nonneg`,
  `tvDist_gibbsPosterior_prior_le_of_essInf_eq_zero`,
  `tvDist_gibbsPosterior_prior_ge_of_memLp_top`,
  `tvDist_gibbsPosterior_prior_eq_bounds_of_tvDist_eq_zero`,
  `abs_gibbsPartition_prior_sub_eq_tvDist_iff`, `tvDist_eq_of_gibbsPosterior_eq`,
  `tvDist_gibbsPosterior_prior_le_lip_of_nonneg`,
  `tvDist_gibbsPosterior_prior_le_lip_of_essInf_eq_zero`,
  `tvDist_gibbsPosterior_prior_ge_lip_of_memLp_top`,
  `tvDist_gibbsPosterior_prior_level_set_biLipschitz`.

## Source correspondence

* `main.tex` (`arXiv:2505.23541`): Section 3 (`L429–643`) and
  Appendix C (`L1398–1623`).

## Formalization notes

* `L625` and `L1618` wrote `‖(dμ₂/dμ₁)⁻¹‖_{L^∞(μ₁)}` instead of its reciprocal
  `(‖(dμ₂/dμ₁)⁻¹‖_{L^∞(μ₁)})⁻¹`; we formalize the repaired lower bound with
  `(lpNorm (fun θ ↦ ((μ₂.rnDeriv μ₁ θ).toReal)⁻¹) ∞ μ₁)⁻¹`.
* `L603` stated both directions of `equality ↔ d_TV(μ₁, μ₂) = 0`; the converse fails for `Φ ≡ 0`
  (formalized in `Errata.lean`), while `d_TV(μ₁, μ₂) = 0 →` equality holds in both bounds and
  `|Z₂ - Z₁| = tvDist μ₁ μ₂ ↔ tvDist μ₁ μ₂ = 0`.
* `L572–574` and `L638–640` omitted `0 ≤ᵐ Φᵢ` / `0 ≤ᵐ Φ` in the `1 / Z₁` upper bounds on evidence
  level sets (formalized in `Errata.lean`); we include those nonnegativity hypotheses explicitly.
-/

public section

namespace Papers.arxiv_2505_23541

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section PrivateHelpers

variable {Θ : Type*} [MeasurableSpace Θ]

private lemma ae_isCoboundedUnder_ge {μ : Measure Θ} (hμ : μ ≠ 0) (f : Θ → ℝ) :
    IsCoboundedUnder (· ≥ ·) (ae μ) f := by
  by_contra h
  simp only [IsCoboundedUnder, IsCobounded, eventually_map, not_exists, not_forall, not_le] at h
  have hall : ∀ n : ℤ, ∀ᵐ θ ∂μ, (n : ℝ) ≤ f θ := fun n ↦ by
    obtain ⟨a, ha, hna⟩ := h (n : ℝ)
    exact ha.mono fun θ hθ ↦ hna.le.trans hθ
  have hfalse : ∀ᵐ θ ∂μ, False := (ae_all_iff.mpr hall).mono fun θ hθ ↦ by
    obtain ⟨n, hn⟩ := exists_int_gt (f θ); exact (hθ n).not_gt hn
  have : (ae μ).NeBot := ae_neBot.mpr hμ
  exact hfalse.exists.choose_spec

private lemma integrable_of_memLp_top {μ : Measure Θ} [IsFiniteMeasure μ] {f : Θ → ℝ}
    (hf : MemLp f ∞ μ) : Integrable f μ :=
  memLp_one_iff_integrable.mp (hf.mono_exponent le_top)

private lemma abs_sub_integral_abs_le {μ : Measure Θ} {f g : Θ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    |(∫ θ, |f θ| ∂μ) - ∫ θ, |g θ| ∂μ| ≤ ∫ θ, |f θ + g θ| ∂μ := by
  rw [abs_sub_le_iff]
  have ha : Integrable (fun θ ↦ |f θ + g θ|) μ := (hf.add hg).abs
  have h12 : Integrable (fun θ ↦ |f θ + g θ| + |g θ|) μ := ha.add hg.abs
  have h11 : Integrable (fun θ ↦ |f θ + g θ| + |f θ|) μ := ha.add hf.abs
  refine ⟨?_, ?_⟩
  · have h := integral_mono_ae hf.abs h12
      (ae_of_all _ fun θ ↦ by simpa using abs_sub_le (f θ) (-g θ) 0)
    rw [integral_add ha hg.abs] at h; linarith
  · have h := integral_mono_ae hg.abs h11
      (ae_of_all _ fun θ ↦ by simpa [abs_neg] using abs_add_le (f θ + g θ) (-f θ))
    rw [integral_add ha hf.abs] at h; linarith

private lemma isProbabilityMeasure_volume_Icc_shift (a : ℝ) :
    IsProbabilityMeasure (volume.restrict (Icc a (1 + a))) := ⟨by
  rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

private lemma rnDeriv_volume_Icc_shift (a : ℝ) :
    (fun x ↦ ((volume.restrict (Icc a (1 + a))).rnDeriv volume x).toReal) =ᵐ[volume]
      (Icc a (1 + a)).indicator (fun _ ↦ (1 : ℝ)) := by
  filter_upwards [Measure.rnDeriv_restrict_self volume measurableSet_Icc] with x hx
  rw [hx]; by_cases h : x ∈ Icc a (1 + a) <;> simp [h]

end PrivateHelpers

/-! ### Translated uniform measure example (`Example 3.1`) -/

section TranslatedUniformExample

private lemma not_ac_of_disjoint_interval {A B S : Set ℝ} (hSm : MeasurableSet S)
    (hS_sub : S ⊆ A) (hS_disj : Disjoint S B) (hS_pos : 0 < volume S) :
    ¬ (volume.restrict A ≪ volume.restrict B) := fun hac ↦ hS_pos.ne' <| by
  have h0 : volume.restrict A S = 0 := hac (by
    rw [Measure.restrict_apply hSm, Set.disjoint_iff_inter_eq_empty.mp hS_disj, measure_empty])
  rwa [Measure.restrict_apply hSm, Set.inter_eq_left.mpr hS_sub] at h0

/-- Translated uniform distributions `μ = volume|_{[0, 1]}` and `μτ τ = volume|_{[τ, 1 + τ]}`
for `τ ∈ (-1, 1)` are probability measures that fail to be mutually absolutely continuous when
`τ ≠ 0`, yet satisfy `(1 / 2) * tvDist μ (μτ τ) = |τ| → 0` as `τ → 0`. -/
theorem example_translated_uniform_measure :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let μτ : ℝ → Measure ℝ := fun τ ↦ volume.restrict (Icc τ (1 + τ))
    IsProbabilityMeasure μ ∧
      (∀ τ ∈ Ioo (-1 : ℝ) 1, IsProbabilityMeasure (μτ τ)) ∧
      (∀ τ ∈ Ioo (-1 : ℝ) 1, τ ≠ 0 → ¬ (μ ≪ μτ τ) ∧ ¬ (μτ τ ≪ μ)) ∧
      (∀ τ ∈ Ioo (-1 : ℝ) 1, (1 / 2 : ℝ) * tvDist μ (μτ τ) = |τ|) ∧
      Tendsto (fun τ ↦ (1 / 2 : ℝ) * tvDist μ (μτ τ)) (𝓝 0) (𝓝 0) := by
  intro μ μτ
  have hμ_prob : IsProbabilityMeasure μ := by
    simpa [μ] using isProbabilityMeasure_volume_Icc_shift (0 : ℝ)
  have hμτ_prob : ∀ τ ∈ Ioo (-1 : ℝ) 1, IsProbabilityMeasure (μτ τ) :=
    fun τ _ ↦ isProbabilityMeasure_volume_Icc_shift τ
  have hnot_ac : ∀ τ ∈ Ioo (-1 : ℝ) 1, τ ≠ 0 → ¬ (μ ≪ μτ τ) ∧ ¬ (μτ τ ≪ μ) := by
    intro τ hτ hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact ⟨not_ac_of_disjoint_interval (S := Ioc (1 + τ) 1) measurableSet_Ioc
          (fun _ hx ↦ ⟨by linarith [hτ.1, hx.1], hx.2⟩)
          (Set.disjoint_left.mpr fun _ a b ↦ by linarith [a.1, b.2])
          (by rw [Real.volume_Ioc, ENNReal.ofReal_pos]; linarith),
        not_ac_of_disjoint_interval (S := Ico τ 0) measurableSet_Ico
          (fun _ hx ↦ ⟨hx.1, by linarith [hτ.1, hx.2]⟩)
          (Set.disjoint_left.mpr fun _ a b ↦ by linarith [a.2, b.1])
          (by rw [Real.volume_Ico, ENNReal.ofReal_pos]; linarith)⟩
    · exact ⟨not_ac_of_disjoint_interval (S := Ico 0 τ) measurableSet_Ico
          (fun _ hx ↦ ⟨hx.1, by linarith [hτ.2, hx.2]⟩)
          (Set.disjoint_left.mpr fun _ a b ↦ by linarith [a.2, b.1])
          (by rw [Real.volume_Ico, ENNReal.ofReal_pos]; linarith),
        not_ac_of_disjoint_interval (S := Ioc 1 (1 + τ)) measurableSet_Ioc
          (fun _ hx ↦ ⟨by linarith [hτ.2, hx.1], hx.2⟩)
          (Set.disjoint_left.mpr fun _ a b ↦ by linarith [a.1, b.2])
          (by rw [Real.volume_Ioc, ENNReal.ofReal_pos]; linarith)⟩
  have htv : ∀ τ ∈ Ioo (-1 : ℝ) 1, (1 / 2 : ℝ) * tvDist μ (μτ τ) = |τ| := by
    intro τ hτ
    let _ := hμ_prob; let _ := hμτ_prob τ hτ
    rw [half_tvDist_eq_integral_abs_sub_rnDeriv (ν := volume)
      Measure.restrict_le_self.absolutelyContinuous Measure.restrict_le_self.absolutelyContinuous]
    have hae : (fun x ↦ |(μ.rnDeriv volume x).toReal - ((μτ τ).rnDeriv volume x).toReal|)
        =ᵐ[volume] fun x ↦ |(Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x -
          (Icc τ (1 + τ)).indicator (fun _ ↦ (1 : ℝ)) x| := by
      filter_upwards [rnDeriv_volume_Icc_shift (0 : ℝ), rnDeriv_volume_Icc_shift τ] with x h1 h2
      rw [show (μ.rnDeriv volume x).toReal = (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x by
          simpa [μ] using h1, h2]
    rw [integral_congr_ae hae]
    rcases le_total 0 τ with h0 | h0
    · have heq : (fun x ↦ |(Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x -
          (Icc τ (1 + τ)).indicator (fun _ ↦ (1 : ℝ)) x|) =
          fun x ↦ (Ico 0 τ).indicator (fun _ ↦ (1 : ℝ)) x +
            (Ioc 1 (1 + τ)).indicator (fun _ ↦ (1 : ℝ)) x := funext fun x ↦ by
        by_cases h1 : x ∈ Icc (0 : ℝ) 1 <;> by_cases h2 : x ∈ Icc τ (1 + τ)
        · simp [h1, h2, not_lt.mpr h2.1, not_lt.mpr h1.2]
        · have hx : x ∈ Ico 0 τ := ⟨h1.1, lt_of_not_ge fun h ↦ h2 ⟨h, by linarith [h1.2]⟩⟩
          have hx' : x ∉ Ioc 1 (1 + τ) := fun h ↦ h1.2.not_gt h.1
          simp [h1, h2, hx, hx']
        · have hx : x ∈ Ioc 1 (1 + τ) :=
            ⟨lt_of_not_ge fun h ↦ h1 ⟨by linarith [h2.1], h⟩, h2.2⟩
          have hx' : x ∉ Ico 0 τ := fun h ↦ h2.1.not_gt h.2
          simp [h1, h2, hx, hx']
        · have h1' : x ∉ Ico 0 τ := fun h ↦ h1 ⟨h.1, by linarith [h.2, hτ.2]⟩
          have h2' : x ∉ Ioc 1 (1 + τ) := fun h ↦ h2 ⟨by linarith [hτ.2, h.1], h.2⟩
          simp [h1, h2, h1', h2']
      have hi1 : Integrable ((Ico 0 τ).indicator (fun _ ↦ (1 : ℝ))) volume := (integrableOn_const
        (C := (1 : ℝ)) (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne))
        |>.integrable_indicator measurableSet_Ico
      have hi2 : Integrable ((Ioc 1 (1 + τ)).indicator (fun _ ↦ (1 : ℝ))) volume :=
        (integrableOn_const (C := (1 : ℝ)) (hs := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
          |>.integrable_indicator measurableSet_Ioc
      rw [heq, integral_add hi1 hi2, integral_indicator measurableSet_Ico,
        integral_indicator measurableSet_Ioc, setIntegral_const, setIntegral_const, smul_eq_mul,
        smul_eq_mul, mul_one, mul_one, measureReal_def, measureReal_def, Real.volume_Ico,
        Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
        abs_of_nonneg h0]; ring
    · have heq : (fun x ↦ |(Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x -
          (Icc τ (1 + τ)).indicator (fun _ ↦ (1 : ℝ)) x|) =
          fun x ↦ (Ioc (1 + τ) 1).indicator (fun _ ↦ (1 : ℝ)) x +
            (Ico τ 0).indicator (fun _ ↦ (1 : ℝ)) x := funext fun x ↦ by
        by_cases h1 : x ∈ Icc (0 : ℝ) 1 <;> by_cases h2 : x ∈ Icc τ (1 + τ)
        · simp [h1, h2, not_lt.mpr h2.2, not_lt.mpr h1.1]
        · have hx : x ∈ Ioc (1 + τ) 1 := ⟨lt_of_not_ge fun h ↦ h2 ⟨by linarith [h1.1], h⟩, h1.2⟩
          have hx' : x ∉ Ico τ 0 := fun h ↦ h1.1.not_gt h.2
          simp [h1, h2, hx, hx']
        · have hx : x ∈ Ico τ 0 := ⟨h2.1, lt_of_not_ge fun h ↦ h1 ⟨h, by linarith [h2.2]⟩⟩
          have hx' : x ∉ Ioc (1 + τ) 1 := fun h ↦ h2.2.not_gt h.1
          simp [h1, h2, hx, hx']
        · have h1' : x ∉ Ioc (1 + τ) 1 := fun h ↦ h1 ⟨by linarith [hτ.1, h.1], h.2⟩
          have h2' : x ∉ Ico τ 0 := fun h ↦ h2 ⟨h.1, by linarith [hτ.1, h.2]⟩
          simp [h1, h2, h1', h2']
      have hi1 : Integrable ((Ioc (1 + τ) 1).indicator (fun _ ↦ (1 : ℝ))) volume :=
        (integrableOn_const (C := (1 : ℝ)) (hs := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
          |>.integrable_indicator measurableSet_Ioc
      have hi2 : Integrable ((Ico τ 0).indicator (fun _ ↦ (1 : ℝ))) volume := (integrableOn_const
        (C := (1 : ℝ)) (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne))
        |>.integrable_indicator measurableSet_Ico
      rw [heq, integral_add hi1 hi2, integral_indicator measurableSet_Ioc,
        integral_indicator measurableSet_Ico, setIntegral_const, setIntegral_const, smul_eq_mul,
        smul_eq_mul, mul_one, mul_one, measureReal_def, measureReal_def, Real.volume_Ioc,
        Real.volume_Ico, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
        abs_of_nonpos h0]; ring
  exact ⟨hμ_prob, hμτ_prob, hnot_ac, htv, Tendsto.congr'
    (Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1)) fun τ hτ ↦ (htv τ hτ).symm)
    (by simpa using continuous_abs.tendsto (0 : ℝ))⟩

end TranslatedUniformExample

/-! ### Total variation bounds for misfit perturbations (`Section 3.1`) -/

section MisfitPerturbationTV

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Local-Lipschitz upper bound for total variation distance between Gibbs posteriors under
nonnegative `L^1(μ)` misfits. -/
theorem tvDist_gibbsPosterior_le_of_nonneg_integrable {μ : Measure Θ} [IsFiniteMeasure μ]
    {Φ₁ Φ₂ : Θ → ℝ} (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂)) (hΦ₁_nn : 0 ≤ᵐ[μ] Φ₁)
    (hΦ₂_nn : 0 ≤ᵐ[μ] Φ₂) (hΦ₁_int : Integrable Φ₁ μ) (hΦ₂_int : Integrable Φ₂ μ) :
    (1 / 2 : ℝ) * tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ≤
      (1 / 2 : ℝ) * (gibbsPartition μ Φ₁ ⊓ gibbsPartition μ Φ₂)⁻¹ *
        lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ +
          Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)) 1 μ := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  have hd_diff : Integrable (fun θ ↦ gibbsDensity μ Φ₁ θ - gibbsDensity μ Φ₂ θ) μ :=
    (integrable_gibbsDensity_of_isProbabilityMeasure hΦ₁_prob).sub
      (integrable_gibbsDensity_of_isProbabilityMeasure hΦ₂_prob)
  have hint_log : Integrable (fun θ ↦ Φ₁ θ - Φ₂ θ +
      Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)) μ :=
    (hΦ₁_int.sub hΦ₂_int).add (integrable_const _)
  rw [half_tvDist_gibbsPosterior_eq_lpNorm hΦ₁_prob hΦ₂_prob,
    lpNorm_one_eq_integral_abs hd_diff, lpNorm_one_eq_integral_abs hint_log, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_const_mul]
  refine integral_mono_ae hd_diff.abs (hint_log.abs.const_mul _) ?_
  filter_upwards [gibbsDensity_le_inv_gibbsPartition_of_nonneg hZ₁ hΦ₁_nn,
    gibbsDensity_le_inv_gibbsPartition_of_nonneg hZ₂ hΦ₂_nn] with θ h1 h2
  have he := (abs_exp_sub_exp_ge_and_le (Real.log (gibbsDensity μ Φ₁ θ))
    (Real.log (gibbsDensity μ Φ₂ θ))).2
  rw [Real.exp_log (gibbsDensity_pos hZ₁ θ), Real.exp_log (gibbsDensity_pos hZ₂ θ),
    log_gibbsDensity_eq hZ₁, log_gibbsDensity_eq hZ₂] at he
  rw [show |(-Φ₁ θ - Real.log (gibbsPartition μ Φ₁)) -
      (-Φ₂ θ - Real.log (gibbsPartition μ Φ₂))| =
      |Φ₁ θ - Φ₂ θ + Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)| from by
    rw [Real.log_div hZ₁.ne' hZ₂.ne', ← abs_neg]; congr 1; ring] at he
  exact he.trans (mul_le_mul_of_nonneg_right (sup_le
    (h1.trans (inv_anti₀ (lt_min hZ₁ hZ₂) (min_le_left _ _)))
    (h2.trans (inv_anti₀ (lt_min hZ₁ hZ₂) (min_le_right _ _)))) (abs_nonneg _))

/-- Local-Lipschitz lower bound for total variation distance between Gibbs posteriors under
`L^∞(μ)` misfits. -/
theorem tvDist_gibbsPosterior_ge_of_memLp_top {μ : Measure Θ} [IsFiniteMeasure μ] {Φ₁ Φ₂ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hΦ₁ : MemLp Φ₁ ∞ μ) (hΦ₂ : MemLp Φ₂ ∞ μ) :
    (1 / 2 : ℝ) * ((Real.exp (-lpNorm Φ₁ ∞ μ) / gibbsPartition μ Φ₁) ⊓
        (Real.exp (-lpNorm Φ₂ ∞ μ) / gibbsPartition μ Φ₂)) *
        lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ +
          Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)) 1 μ ≤
      (1 / 2 : ℝ) * tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  have hd_diff : Integrable (fun θ ↦ gibbsDensity μ Φ₁ θ - gibbsDensity μ Φ₂ θ) μ :=
    (integrable_gibbsDensity_of_isProbabilityMeasure hΦ₁_prob).sub
      (integrable_gibbsDensity_of_isProbabilityMeasure hΦ₂_prob)
  have hint_log : Integrable (fun θ ↦ Φ₁ θ - Φ₂ θ +
      Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)) μ :=
    ((integrable_of_memLp_top hΦ₁).sub (integrable_of_memLp_top hΦ₂)).add (integrable_const _)
  rw [half_tvDist_gibbsPosterior_eq_lpNorm hΦ₁_prob hΦ₂_prob,
    lpNorm_one_eq_integral_abs hd_diff, lpNorm_one_eq_integral_abs hint_log,
    mul_assoc, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae (hint_log.abs.const_mul _) hd_diff.abs ?_)
    (by positivity)
  filter_upwards [gibbsDensity_mem_bounds_of_memLp_top hZ₁ hΦ₁,
    gibbsDensity_mem_bounds_of_memLp_top hZ₂ hΦ₂] with θ ⟨h1, _⟩ ⟨h2, _⟩
  have he := (abs_exp_sub_exp_ge_and_le (Real.log (gibbsDensity μ Φ₁ θ))
    (Real.log (gibbsDensity μ Φ₂ θ))).1
  rw [Real.exp_log (gibbsDensity_pos hZ₁ θ), Real.exp_log (gibbsDensity_pos hZ₂ θ),
    log_gibbsDensity_eq hZ₁, log_gibbsDensity_eq hZ₂] at he
  rw [show |(-Φ₁ θ - Real.log (gibbsPartition μ Φ₁)) -
      (-Φ₂ θ - Real.log (gibbsPartition μ Φ₂))| =
      |Φ₁ θ - Φ₂ θ + Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)| from by
    rw [Real.log_div hZ₁.ne' hZ₂.ne', ← abs_neg]; congr 1; ring] at he
  exact (mul_le_mul_of_nonneg_right (min_le_min h1 h2) (abs_nonneg _)).trans he

/-- Total variation distance between `gibbsPosterior μ Φ₁` and `gibbsPosterior μ Φ₂` vanishes
if and only if `Φ₁ - Φ₂` is `μ`-almost everywhere constant. -/
theorem tvDist_gibbsPosterior_eq_zero_iff {μ : Measure Θ} [IsFiniteMeasure μ] {Φ₁ Φ₂ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂)) :
    tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) = 0 ↔
      ∃ c : ℝ, (fun θ ↦ Φ₁ θ - Φ₂ θ) =ᵐ[μ] fun _ ↦ c := by
  let _ := hΦ₁_prob; let _ := hΦ₂_prob
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  rw [tvDist_eq_zero_iff]
  constructor
  · intro heq
    have hd_ae : gibbsDensity μ Φ₁ =ᵐ[μ] gibbsDensity μ Φ₂ := by
      filter_upwards [toReal_rnDeriv_gibbsPosterior_self hΦ₁_prob,
        toReal_rnDeriv_gibbsPosterior_self hΦ₂_prob] with θ h1 h2; rw [← h1, ← h2, heq]
    refine ⟨Real.log (gibbsPartition μ Φ₂) - Real.log (gibbsPartition μ Φ₁), ?_⟩
    filter_upwards [hd_ae] with θ hθ
    have hlog := congrArg Real.log hθ
    rw [log_gibbsDensity_eq hZ₁, log_gibbsDensity_eq hZ₂] at hlog
    change Φ₁ θ - Φ₂ θ = _; linarith
  · rintro ⟨c, hc⟩
    have hZ_eq : gibbsPartition μ Φ₁ = Real.exp (-c) * gibbsPartition μ Φ₂ := by
      have hae : (fun θ ↦ Real.exp (-Φ₁ θ)) =ᵐ[μ] fun θ ↦ Real.exp (-c) * Real.exp (-Φ₂ θ) :=
        hc.mono fun θ hθ ↦ by
          have h1 : -Φ₁ θ = -c + -Φ₂ θ := by linarith [show Φ₁ θ - Φ₂ θ = c from hθ]
          change Real.exp (-Φ₁ θ) = Real.exp (-c) * Real.exp (-Φ₂ θ); rw [h1, Real.exp_add]
      rw [gibbsPartition_eq_integral, integral_congr_ae hae, integral_const_mul,
        ← gibbsPartition_eq_integral]
    have hd_ae : gibbsDensity μ Φ₁ =ᵐ[μ] gibbsDensity μ Φ₂ := hc.mono fun θ hθ ↦ by
      have h1 : -Φ₁ θ = -c + -Φ₂ θ := by linarith [show Φ₁ θ - Φ₂ θ = c from hθ]
      rw [gibbsDensity_apply, gibbsDensity_apply, hZ_eq, h1, Real.exp_add]
      field_simp [Real.exp_ne_zero _, hZ₂.ne']
    rw [gibbsPosterior_eq_withDensity, gibbsPosterior_eq_withDensity]
    exact withDensity_congr_ae (hd_ae.mono fun θ hθ ↦ congrArg ENNReal.ofReal hθ)

/-- Equality holds in both total-variation Lipschitz bounds whenever `Φ₁ - Φ₂` is `μ`-a.e.
constant. -/
theorem tvDist_gibbsPosterior_eq_bounds_of_sub_ae_const {μ : Measure Θ} [IsFiniteMeasure μ]
    {Φ₁ Φ₂ : Θ → ℝ} (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hconst : ∃ c : ℝ, (fun θ ↦ Φ₁ θ - Φ₂ θ) =ᵐ[μ] fun _ ↦ c) :
    (1 / 2 : ℝ) * tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) =
        (1 / 2 : ℝ) * (gibbsPartition μ Φ₁ ⊓ gibbsPartition μ Φ₂)⁻¹ *
          lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ +
            Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)) 1 μ ∧
      (1 / 2 : ℝ) * tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) =
        (1 / 2 : ℝ) * ((Real.exp (-lpNorm Φ₁ ∞ μ) / gibbsPartition μ Φ₁) ⊓
            (Real.exp (-lpNorm Φ₂ ∞ μ) / gibbsPartition μ Φ₂)) *
          lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ +
            Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)) 1 μ := by
  have htv0 : (1 / 2 : ℝ) * tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) = 0 := by
    rw [(tvDist_gibbsPosterior_eq_zero_iff hΦ₁_prob hΦ₂_prob).mpr hconst, mul_zero]
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  obtain ⟨c, hc⟩ := hconst
  have hZ_eq : gibbsPartition μ Φ₁ = Real.exp (-c) * gibbsPartition μ Φ₂ := by
    have hae : (fun θ ↦ Real.exp (-Φ₁ θ)) =ᵐ[μ] fun θ ↦ Real.exp (-c) * Real.exp (-Φ₂ θ) :=
      hc.mono fun θ hθ ↦ by
        have h1 : -Φ₁ θ = -c + -Φ₂ θ := by linarith [show Φ₁ θ - Φ₂ θ = c from hθ]
        change Real.exp (-Φ₁ θ) = Real.exp (-c) * Real.exp (-Φ₂ θ); rw [h1, Real.exp_add]
    rw [gibbsPartition_eq_integral, integral_congr_ae hae, integral_const_mul,
      ← gibbsPartition_eq_integral]
  have hlog : Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂) = -c := by
    rw [Real.log_div hZ₁.ne' hZ₂.ne', hZ_eq, Real.log_mul (Real.exp_ne_zero _) hZ₂.ne',
      Real.log_exp]; ring
  have h_ae0 : (fun θ ↦ Φ₁ θ - Φ₂ θ +
      Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
    hc.mono fun θ hθ ↦ by change Φ₁ θ - Φ₂ θ + _ = 0; rw [show Φ₁ θ - Φ₂ θ = c from hθ, hlog]; ring
  have hnorm0 : lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ +
      Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)) 1 μ = 0 := by
    rw [← toReal_eLpNorm, eLpNorm_congr_ae h_ae0, ← Pi.zero_def, eLpNorm_zero, ENNReal.toReal_zero]
  rw [htv0, hnorm0, mul_zero, mul_zero]; exact ⟨rfl, rfl⟩

/-- Local bi-Lipschitz equivalence on the evidence level set
`gibbsPartition μ Φ₁ = gibbsPartition μ Φ₂` for nonnegative `L^∞(μ)` misfits. -/
theorem tvDist_gibbsPosterior_level_set_biLipschitz {μ : Measure Θ} [IsFiniteMeasure μ]
    {Φ₁ Φ₂ : Θ → ℝ} (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hΦ₁_nn : 0 ≤ᵐ[μ] Φ₁) (hΦ₂_nn : 0 ≤ᵐ[μ] Φ₂)
    (hΦ₁ : MemLp Φ₁ ∞ μ) (hΦ₂ : MemLp Φ₂ ∞ μ)
    (hZ_eq : gibbsPartition μ Φ₁ = gibbsPartition μ Φ₂) :
    ((Real.exp (-lpNorm Φ₁ ∞ μ) ⊓ Real.exp (-lpNorm Φ₂ ∞ μ)) / gibbsPartition μ Φ₁) *
        lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ ≤
      tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ∧
    tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ≤
      (gibbsPartition μ Φ₁)⁻¹ * lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  have hlo := tvDist_gibbsPosterior_ge_of_memLp_top hΦ₁_prob hΦ₂_prob hΦ₁ hΦ₂
  have hup := tvDist_gibbsPosterior_le_of_nonneg_integrable hΦ₁_prob hΦ₂_prob hΦ₁_nn hΦ₂_nn
    (integrable_of_memLp_top hΦ₁) (integrable_of_memLp_top hΦ₂)
  rw [hZ_eq, div_self hZ₂.ne', Real.log_one] at hlo hup
  rw [min_self] at hup
  simp only [add_zero] at hlo hup
  rw [min_div_div_right hZ₂.le, ← hZ_eq] at hlo
  rw [← hZ_eq] at hup
  exact ⟨by linarith, by linarith⟩

/-- Subtracting `essInf Φ μ` from a `μ`-a.e. lower-bounded potential yields a `μ`-a.e. nonnegative
potential with `essInf` equal to `0`. -/
theorem essInf_sub_essInf_eq_zero {μ : Measure Θ} [NeZero μ] {Φ : Θ → ℝ}
    (hbdd : IsBoundedUnder (· ≥ ·) (ae μ) Φ) :
    (0 ≤ᵐ[μ] fun θ ↦ Φ θ - essInf Φ μ) ∧ essInf (fun θ ↦ Φ θ - essInf Φ μ) μ = 0 := by
  have hnn : 0 ≤ᵐ[μ] fun θ ↦ Φ θ - essInf Φ μ :=
    (ae_essInf_le hbdd).mono fun θ hθ ↦ sub_nonneg.mpr hθ
  have h1 : 0 ≤ essInf (fun θ ↦ Φ θ - essInf Φ μ) μ := by
    have hle := le_essInf_add hbdd
      (isBoundedUnder_const : IsBoundedUnder (· ≥ ·) (ae μ) (fun _ ↦ -essInf Φ μ))
    rw [essInf_const' (-essInf Φ μ), add_neg_cancel] at hle
    simpa only [sub_eq_add_neg] using hle
  have h2 : essInf (fun θ ↦ Φ θ - essInf Φ μ) μ ≤ 0 := by
    have hle := le_essInf_add ⟨0, hnn⟩
      (isBoundedUnder_const : IsBoundedUnder (· ≥ ·) (ae μ) (fun _ ↦ essInf Φ μ))
    rw [essInf_const' (essInf Φ μ)] at hle
    have hle' : essInf (fun θ ↦ Φ θ - essInf Φ μ) μ + essInf Φ μ ≤ essInf Φ μ := by
      simpa only [sub_add_cancel] using hle
    linarith
  exact ⟨hnn, le_antisymm h2 h1⟩

/-- Shifting a `μ`-a.e. lower-bounded misfit `Φ` to `Ψ θ = Φ θ - essInf Φ μ` preserves the
log-density and Gibbs posterior while making `Ψ` nonnegative with `essInf Ψ μ = 0`. -/
theorem remark_nonnegativity_hypothesis {μ : Measure Θ} [IsProbabilityMeasure μ] {Φ : Θ → ℝ}
    (hΦ_prob : IsProbabilityMeasure (gibbsPosterior μ Φ))
    (hbdd : IsBoundedUnder (· ≥ ·) (ae μ) Φ) :
    let Ψ : Θ → ℝ := fun θ ↦ Φ θ - essInf Φ μ
    (0 ≤ᵐ[μ] Ψ) ∧ essInf Ψ μ = 0 ∧ IsProbabilityMeasure (gibbsPosterior μ Ψ) ∧
      gibbsPosterior μ Ψ = gibbsPosterior μ Φ ∧
      (∀ θ, Real.log (gibbsDensity μ Ψ θ) = Real.log (gibbsDensity μ Φ θ)) := by
  intro Ψ
  obtain ⟨hnn, hess⟩ := essInf_sub_essInf_eq_zero hbdd
  have hpost : gibbsPosterior μ Ψ = gibbsPosterior μ Φ := by
    change gibbsPosterior μ (fun θ ↦ Φ θ + (-essInf Φ μ)) = gibbsPosterior μ Φ
    rw [gibbsPosterior_def, weightedGibbsPosterior_add_const, ← gibbsPosterior_def]
  have hZ := gibbsPartition_pos_of_isProbabilityMeasure hΦ_prob
  have hZΨ : 0 < gibbsPartition μ Ψ := by
    change 0 < gibbsPartition μ (fun θ ↦ Φ θ + (-essInf Φ μ))
    rw [gibbsPartition_def, weightedGibbsPartition_add_const, ← gibbsPartition_def]
    exact mul_pos (Real.exp_pos _) hZ
  have hlog : ∀ θ, Real.log (gibbsDensity μ Ψ θ) = Real.log (gibbsDensity μ Φ θ) := fun θ ↦ by
    rw [log_gibbsDensity_eq hZΨ, log_gibbsDensity_eq hZ]
    change -(Φ θ + -essInf Φ μ) - Real.log (gibbsPartition μ (fun θ ↦ Φ θ + -essInf Φ μ)) = _
    rw [gibbsPartition_def, weightedGibbsPartition_add_const, ← gibbsPartition_def,
      Real.log_mul (Real.exp_ne_zero _) hZ.ne', Real.log_exp]; ring
  exact ⟨hnn, hess, hpost ▸ hΦ_prob, hpost, hlog⟩

/-- General triangle-inequality bounds for total variation and evidence under misfit perturbations,
together with equality and strictness characterizations. -/
theorem tvDist_gibbsPosterior_le_triangle {μ : Measure Θ} [IsFiniteMeasure μ] {Φ₁ Φ₂ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂)) :
    |gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁| ≤
        lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ ∧
      (1 / 2 : ℝ) * tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ≤
        (1 / 2 : ℝ) * (gibbsPartition μ Φ₁ ⊔ gibbsPartition μ Φ₂)⁻¹ *
          (lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ +
            |gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁|) ∧
      (1 / 2 : ℝ) * (gibbsPartition μ Φ₁ ⊓ gibbsPartition μ Φ₂)⁻¹ *
          |lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ -
            abs (gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁)| ≤
        (1 / 2 : ℝ) * tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ∧
      (|gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁| =
          lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ ↔
        (Φ₂ ≤ᵐ[μ] Φ₁) ∨ (Φ₁ ≤ᵐ[μ] Φ₂)) ∧
      (Φ₁ =ᵐ[μ] Φ₂ →
        (1 / 2 : ℝ) * tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) =
          (1 / 2 : ℝ) * (gibbsPartition μ Φ₁ ⊔ gibbsPartition μ Φ₂)⁻¹ *
            (lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ +
              |gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁|)) := by
  have hL₁ := integrable_exp_neg_of_isProbabilityMeasure hΦ₁_prob
  have hL₂ := integrable_exp_neg_of_isProbabilityMeasure hΦ₂_prob
  have hΦ₁m := aemeasurable_of_isProbabilityMeasure_gibbsPosterior hΦ₁_prob
  have hΦ₂m := aemeasurable_of_isProbabilityMeasure_gibbsPosterior hΦ₂_prob
  have hL_diff : Integrable (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) μ := hL₁.sub hL₂
  have h_e1 : lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ =
      ∫ θ, |Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)| ∂μ := lpNorm_one_eq_integral_abs hL_diff
  have hZ_le : |gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁| ≤
      lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ := by
    rw [abs_sub_comm, h_e1]; exact abs_gibbsPartition_sub_le_integral_abs_exp_neg_sub hL₁ hL₂
  have h_one : ∀ {Ψ₁ Ψ₂ : Θ → ℝ}, IsProbabilityMeasure (gibbsPosterior μ Ψ₁) →
      IsProbabilityMeasure (gibbsPosterior μ Ψ₂) →
      (gibbsPartition μ Ψ₁)⁻¹ * |lpNorm (fun θ ↦ Real.exp (-Ψ₁ θ) - Real.exp (-Ψ₂ θ)) 1 μ -
          abs (gibbsPartition μ Ψ₂ - gibbsPartition μ Ψ₁)| ≤
        tvDist (gibbsPosterior μ Ψ₁) (gibbsPosterior μ Ψ₂) ∧
      tvDist (gibbsPosterior μ Ψ₁) (gibbsPosterior μ Ψ₂) ≤
        (gibbsPartition μ Ψ₁)⁻¹ * (lpNorm (fun θ ↦ Real.exp (-Ψ₁ θ) - Real.exp (-Ψ₂ θ)) 1 μ +
          |gibbsPartition μ Ψ₂ - gibbsPartition μ Ψ₁|) := by
    intro Ψ₁ Ψ₂ hp₁ hp₂
    have hZp₁ := gibbsPartition_pos_of_isProbabilityMeasure hp₁
    have hZp₂ := gibbsPartition_pos_of_isProbabilityMeasure hp₂
    have hint_diff : Integrable (fun θ ↦ Real.exp (-Ψ₁ θ) - Real.exp (-Ψ₂ θ)) μ :=
      (integrable_exp_neg_of_isProbabilityMeasure hp₁).sub
        (integrable_exp_neg_of_isProbabilityMeasure hp₂)
    have hdp₂ := integrable_gibbsDensity_of_isProbabilityMeasure hp₂
    have hdp_diff : Integrable (fun θ ↦ gibbsDensity μ Ψ₁ θ - gibbsDensity μ Ψ₂ θ) μ :=
      (integrable_gibbsDensity_of_isProbabilityMeasure hp₁).sub hdp₂
    have hint_rem : Integrable (fun θ ↦
        gibbsDensity μ Ψ₂ θ * (gibbsPartition μ Ψ₂ - gibbsPartition μ Ψ₁)) μ := hdp₂.mul_const _
    have hid : lpNorm (fun θ ↦ gibbsDensity μ Ψ₁ θ - gibbsDensity μ Ψ₂ θ) 1 μ =
        (gibbsPartition μ Ψ₁)⁻¹ * ∫ θ, |(Real.exp (-Ψ₁ θ) - Real.exp (-Ψ₂ θ)) +
          gibbsDensity μ Ψ₂ θ * (gibbsPartition μ Ψ₂ - gibbsPartition μ Ψ₁)| ∂μ := by
      rw [lpNorm_one_eq_integral_abs hdp_diff, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      change |gibbsDensity μ Ψ₁ θ - gibbsDensity μ Ψ₂ θ| = (gibbsPartition μ Ψ₁)⁻¹ *
        |(Real.exp (-Ψ₁ θ) - Real.exp (-Ψ₂ θ)) +
          gibbsDensity μ Ψ₂ θ * (gibbsPartition μ Ψ₂ - gibbsPartition μ Ψ₁)|
      rw [← abs_of_pos (inv_pos.mpr hZp₁), ← abs_mul, gibbsDensity_apply, gibbsDensity_apply]
      congr 1; field_simp [hZp₁.ne', hZp₂.ne']; ring
    have hnorm_rem : ∫ θ, |gibbsDensity μ Ψ₂ θ * (gibbsPartition μ Ψ₂ - gibbsPartition μ Ψ₁)| ∂μ =
        |gibbsPartition μ Ψ₂ - gibbsPartition μ Ψ₁| := by
      simp_rw [abs_mul, abs_of_nonneg (gibbsDensity_nonneg μ Ψ₂ _)]
      rw [integral_mul_const, integral_gibbsDensity_of_isProbabilityMeasure hp₂, one_mul]
    have htv_eq : tvDist (gibbsPosterior μ Ψ₁) (gibbsPosterior μ Ψ₂) =
        lpNorm (fun θ ↦ gibbsDensity μ Ψ₁ θ - gibbsDensity μ Ψ₂ θ) 1 μ := by
      have h := half_tvDist_gibbsPosterior_eq_lpNorm hp₁ hp₂; linarith
    rw [htv_eq, hid, lpNorm_one_eq_integral_abs hint_diff]
    refine ⟨mul_le_mul_of_nonneg_left (hnorm_rem ▸ abs_sub_integral_abs_le hint_diff hint_rem)
        (inv_nonneg.mpr hZp₁.le),
      mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hZp₁.le)⟩
    rw [← hnorm_rem, ← integral_add hint_diff.abs hint_rem.abs]
    exact integral_mono_ae (hint_diff.add hint_rem).abs (hint_diff.abs.add hint_rem.abs)
      (ae_of_all _ fun θ ↦ abs_add_le _ _)
  obtain ⟨hlo1, hup1⟩ := h_one hΦ₁_prob hΦ₂_prob
  obtain ⟨hlo2, hup2⟩ := h_one hΦ₂_prob hΦ₁_prob
  have hsym_n : lpNorm (fun θ ↦ Real.exp (-Φ₂ θ) - Real.exp (-Φ₁ θ)) 1 μ =
      lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ := by
    have hL21 : Integrable (fun θ ↦ Real.exp (-Φ₂ θ) - Real.exp (-Φ₁ θ)) μ := hL₂.sub hL₁
    rw [lpNorm_one_eq_integral_abs hL21, h_e1]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ abs_sub_comm _ _)
  rw [tvDist_comm, hsym_n, abs_sub_comm (gibbsPartition μ Φ₁)] at hlo2 hup2
  have hup : (1 / 2 : ℝ) * tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ≤
      (1 / 2 : ℝ) * (gibbsPartition μ Φ₁ ⊔ gibbsPartition μ Φ₂)⁻¹ *
        (lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ +
          |gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁|) := by
    rcases le_total (gibbsPartition μ Φ₁) (gibbsPartition μ Φ₂) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hlo : (1 / 2 : ℝ) * (gibbsPartition μ Φ₁ ⊓ gibbsPartition μ Φ₂)⁻¹ *
        |lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ -
          abs (gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁)| ≤
      (1 / 2 : ℝ) * tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) := by
    rcases le_total (gibbsPartition μ Φ₁) (gibbsPartition μ Φ₂) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have heq_iff : |gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁| =
      lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ ↔
      (Φ₂ ≤ᵐ[μ] Φ₁) ∨ (Φ₁ ≤ᵐ[μ] Φ₂) := by
    have hpos_iff : ∀ {f : Θ → ℝ},
        (0 < μ.real {θ | 0 < f θ} ↔ ¬ (f ≤ᵐ[μ] 0)) := fun {f} ↦ by
      rw [measureReal_def, ENNReal.toReal_pos_iff, and_iff_left (measure_lt_top _ _),
        pos_iff_ne_zero]
      exact ⟨fun hne hle ↦ hne (measure_mono_null (fun θ (h : 0 < f θ) ↦ not_le.mpr h)
        (ae_iff.mp hle)),
        fun hnot hz ↦ hnot (ae_iff.mpr (by simpa only [not_le, Pi.zero_apply] using hz))⟩
    have hlt := abs_gibbsPartition_sub_lt_integral_iff hL₁ hL₂ hΦ₁m hΦ₂m
    have h1 := hpos_iff (f := Φ₁ - Φ₂); have h2 := hpos_iff (f := Φ₂ - Φ₁)
    rw [show {θ | (0 : ℝ) < (Φ₁ - Φ₂) θ} = {θ | 0 < Φ₁ θ - Φ₂ θ} from rfl] at h1
    rw [show {θ | (0 : ℝ) < (Φ₂ - Φ₁) θ} = {θ | Φ₁ θ - Φ₂ θ < 0} from by
      ext θ; simp only [mem_ofPred_eq, Pi.sub_apply, sub_pos, sub_lt_zero]] at h2
    have hle1 : ((Φ₁ - Φ₂) ≤ᵐ[μ] 0) ↔ Φ₁ ≤ᵐ[μ] Φ₂ :=
      ⟨fun h ↦ h.mono fun _ hθ ↦ sub_nonpos.mp hθ, fun h ↦ h.mono fun _ hθ ↦ sub_nonpos.mpr hθ⟩
    have hle2 : ((Φ₂ - Φ₁) ≤ᵐ[μ] 0) ↔ Φ₂ ≤ᵐ[μ] Φ₁ :=
      ⟨fun h ↦ h.mono fun _ hθ ↦ sub_nonpos.mp hθ, fun h ↦ h.mono fun _ hθ ↦ sub_nonpos.mpr hθ⟩
    rw [← h_e1, abs_sub_comm (gibbsPartition μ Φ₁), lt_iff_le_and_ne, and_iff_right hZ_le,
      h1, h2, hle1, hle2, ← not_or, ne_eq, not_iff_not] at hlt
    rw [hlt, or_comm]
  have heq_ae : Φ₁ =ᵐ[μ] Φ₂ →
      (1 / 2 : ℝ) * tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) =
        (1 / 2 : ℝ) * (gibbsPartition μ Φ₁ ⊔ gibbsPartition μ Φ₂)⁻¹ *
          (lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ +
            |gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁|) := fun hae ↦ by
    have h0 := (tvDist_gibbsPosterior_eq_zero_iff hΦ₁_prob hΦ₂_prob).mpr
      ⟨0, hae.mono fun θ hθ ↦ by change Φ₁ θ - Φ₂ θ = 0; linarith⟩
    have hZeq : gibbsPartition μ Φ₁ = gibbsPartition μ Φ₂ := by
      rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral]
      exact integral_congr_ae (hae.mono fun θ hθ ↦ by change Real.exp (-Φ₁ θ) = _; rw [hθ])
    have he0 : lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ = 0 := by
      rw [h_e1]; exact (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
        hL_diff.abs).mpr (hae.mono fun θ hθ ↦ by
          change |Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)| = 0; rw [hθ, sub_self, abs_zero])
    simp [h0, hZeq, he0]
  exact ⟨hZ_le, hup, hlo, heq_iff, heq_ae⟩

/-- For `0 ≤ᵐ[μ] Φᵢ` and `Integrable (Φ₁ - Φ₂) μ`, `‖exp(-Φ₁) - exp(-Φ₂)‖_{L¹} ≤ ‖Φ₁ - Φ₂‖_{L¹}`
and `|Z₂ - Z₁| ≤ ‖Φ₁ - Φ₂‖_{L¹}`, with equality when `Φ₁ =ᵐ[μ] Φ₂`. -/
theorem lpNorm_exp_neg_sub_le_lpNorm_of_nonneg {μ : Measure Θ} [IsFiniteMeasure μ] {Φ₁ Φ₂ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hΦ₁_nn : 0 ≤ᵐ[μ] Φ₁) (hΦ₂_nn : 0 ≤ᵐ[μ] Φ₂)
    (hdiff : Integrable (fun θ ↦ Φ₁ θ - Φ₂ θ) μ) :
    lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ ≤
        lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ ∧
      |gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁| ≤ lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ ∧
      (Φ₁ =ᵐ[μ] Φ₂ →
        lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ =
          lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ ∧
        |gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁| = lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ) := by
  have hL_diff : Integrable (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) μ :=
    (integrable_exp_neg_of_isProbabilityMeasure hΦ₁_prob).sub
      (integrable_exp_neg_of_isProbabilityMeasure hΦ₂_prob)
  have h1 : lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ ≤
      lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ := by
    rw [lpNorm_one_eq_integral_abs hL_diff, lpNorm_one_eq_integral_abs hdiff]
    refine integral_mono_ae hL_diff.abs hdiff.abs ?_
    filter_upwards [hΦ₁_nn, hΦ₂_nn] with θ h1 h2
    exact (abs_exp_neg_sub_exp_neg_ge_and_le (Φ₁ θ) (Φ₂ θ)).2.trans
      (mul_le_of_le_one_left (abs_nonneg _) (max_le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h1))
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h2))))
  have h2 := (tvDist_gibbsPosterior_le_triangle hΦ₁_prob hΦ₂_prob).1.trans h1
  refine ⟨h1, h2, fun hae ↦ ?_⟩
  have h0d : lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ = 0 := by
    rw [← toReal_eLpNorm, eLpNorm_congr_ae (hae.mono fun θ hθ ↦ by rw [hθ, sub_self]),
      ← Pi.zero_def, eLpNorm_zero, ENNReal.toReal_zero]
  exact ⟨(le_antisymm (h1.trans_eq h0d) lpNorm_nonneg).trans h0d.symm,
    (le_antisymm (h2.trans_eq h0d) (abs_nonneg _)).trans h0d.symm⟩

/-- Variant of `lpNorm_exp_neg_sub_le_lpNorm_of_nonneg` stated directly in terms of
`essInf Φᵢ μ = 0`. -/
theorem lpNorm_exp_neg_sub_le_lpNorm_of_essInf_eq_zero {μ : Measure Θ}
    [IsFiniteMeasure μ] {Φ₁ Φ₂ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (h1_bdd : IsBoundedUnder (· ≥ ·) (ae μ) Φ₁) (h2_bdd : IsBoundedUnder (· ≥ ·) (ae μ) Φ₂)
    (h1_ess : essInf Φ₁ μ = 0) (h2_ess : essInf Φ₂ μ = 0)
    (hdiff : Integrable (fun θ ↦ Φ₁ θ - Φ₂ θ) μ) :
    lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ ≤
        lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ ∧
      |gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁| ≤ lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ ∧
      (Φ₁ =ᵐ[μ] Φ₂ →
        lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ =
          lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ ∧
        |gibbsPartition μ Φ₂ - gibbsPartition μ Φ₁| = lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ) :=
  lpNorm_exp_neg_sub_le_lpNorm_of_nonneg hΦ₁_prob hΦ₂_prob
    ((ae_essInf_le h1_bdd).mono fun _ h ↦ by change 0 ≤ Φ₁ _; linarith)
    ((ae_essInf_le h2_bdd).mono fun _ h ↦ by change 0 ≤ Φ₂ _; linarith) hdiff

private lemma setIntegral_exp_neg_sub_strict_of_pos {μ : Measure Θ} {Φ₁ Φ₂ : Θ → ℝ}
    (hL₁ : Integrable (fun θ ↦ Real.exp (-Φ₁ θ)) μ)
    (hL₂ : Integrable (fun θ ↦ Real.exp (-Φ₂ θ)) μ)
    (hdiff : Integrable (fun θ ↦ Φ₁ θ - Φ₂ θ) μ)
    {S : Set Θ} (hSpos : 0 < μ S) (hne : ∀ᵐ θ ∂μ.restrict S, Φ₁ θ ≠ Φ₂ θ) {c : ℝ}
    (hcb : ∀ᵐ θ ∂μ.restrict S,
      c * |Φ₁ θ - Φ₂ θ| ≤ (Real.exp (-Φ₁ θ) ⊓ Real.exp (-Φ₂ θ)) * |Φ₁ θ - Φ₂ θ|) :
    c * ∫ θ in S, |Φ₁ θ - Φ₂ θ| ∂μ <
      ∫ θ in S, |Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)| ∂μ := by
  have hint_e : Integrable (fun θ ↦ |Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)|) μ := (hL₁.sub hL₂).abs
  rw [← integral_const_mul, ← sub_pos,
    ← integral_sub hint_e.integrableOn (hdiff.abs.const_mul c).integrableOn]
  refine (integral_pos_iff_support_of_nonneg_ae ?_
    (hint_e.integrableOn.sub (hdiff.abs.const_mul c).integrableOn)).mpr ?_
  · filter_upwards [hcb] with θ hθ
    exact sub_nonneg.mpr (hθ.trans (abs_exp_neg_sub_exp_neg_ge_and_le (Φ₁ θ) (Φ₂ θ)).1)
  · have hae_sup : Function.support ((fun θ ↦ |Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)|) -
        fun θ ↦ c * |Φ₁ θ - Φ₂ θ|) =ᵐ[μ.restrict S] univ := by
      refine ae_eq_univ.mpr ?_
      filter_upwards [hne, hcb] with θ hθ_ne hθ_c
      have hlt := (abs_exp_sub_exp_lt_and_gt_of_ne (neg_inj.ne.mpr hθ_ne)).1
      rw [show |-Φ₁ θ - -Φ₂ θ| = |Φ₁ θ - Φ₂ θ| from by rw [← abs_neg]; congr 1; ring] at hlt
      exact ne_of_gt (sub_pos.mpr (hθ_c.trans_lt hlt))
    rw [measure_congr hae_sup, Measure.restrict_apply_univ]; exact hSpos

private lemma tvDist_gibbsPosterior_gt_of_lt {μ : Measure Θ} [IsFiniteMeasure μ] {Ψ₁ Ψ₂ : Θ → ℝ}
    (hp₁ : IsProbabilityMeasure (gibbsPosterior μ Ψ₁))
    (hp₂ : IsProbabilityMeasure (gibbsPosterior μ Ψ₂))
    (hΨ₁ : MemLp Ψ₁ ∞ μ) (hΨ₂ : MemLp Ψ₂ ∞ μ)
    (hZlt : gibbsPartition μ Ψ₂ < gibbsPartition μ Ψ₁) (hpos : 0 < μ {θ | Ψ₂ θ < Ψ₁ θ}) :
    Real.exp (-lpNorm Ψ₁ ∞ μ) * (gibbsPartition μ Ψ₂)⁻¹ *
        ∫ θ in {θ | Ψ₂ θ < Ψ₁ θ}, |Ψ₁ θ - Ψ₂ θ| ∂μ <
      (1 / 2 : ℝ) * tvDist (gibbsPosterior μ Ψ₁) (gibbsPosterior μ Ψ₂) := by
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hp₂
  have hL₁ := integrable_exp_neg_of_isProbabilityMeasure hp₁
  have hL₂ := integrable_exp_neg_of_isProbabilityMeasure hp₂
  have hm₁ := aemeasurable_of_isProbabilityMeasure_gibbsPosterior hp₁
  have hm₂ := aemeasurable_of_isProbabilityMeasure_gibbsPosterior hp₂
  have hS_gt : NullMeasurableSet {θ | Ψ₂ θ < Ψ₁ θ} μ :=
    (measurableSet_lt hm₂.measurable_mk hm₁.measurable_mk).nullMeasurableSet.congr
      (by filter_upwards [hm₁.ae_eq_mk, hm₂.ae_eq_mk] with θ h1 h2; simp [h1, h2])
  have hlt_sub := setIntegral_exp_neg_sub_strict_of_pos hL₁ hL₂
    ((integrable_of_memLp_top hΨ₁).sub (integrable_of_memLp_top hΨ₂)) hpos
    ((ae_restrict_mem₀ hS_gt).mono fun _ (h : Ψ₂ _ < Ψ₁ _) ↦ h.ne')
    (c := Real.exp (-lpNorm Ψ₁ ∞ μ)) (by
      filter_upwards [ae_restrict_of_ae (ae_le_lpNorm_exponent_top hΨ₁),
        ae_restrict_mem₀ hS_gt] with θ h1 (hθ : Ψ₂ θ < Ψ₁ θ)
      have hmin : Real.exp (-Ψ₁ θ) ⊓ Real.exp (-Ψ₂ θ) = Real.exp (-Ψ₁ θ) :=
        min_eq_left (Real.exp_le_exp.mpr (neg_le_neg hθ.le))
      rw [hmin]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by linarith [(abs_le.mp (by simpa [Real.norm_eq_abs] using h1)).2])) (abs_nonneg _))
  have hhalf := half_integral_abs_exp_neg_sub_sub_abs_gibbsPartition_eq hL₁ hL₂ hm₁ hm₂ hZlt.ne'
  simp only [hZlt, ↓reduceIte] at hhalf
  have htri := tvDist_gibbsPosterior_le_triangle hp₁ hp₂
  have hlo := htri.2.2.1
  have hL12 : Integrable (fun θ ↦ Real.exp (-Ψ₁ θ) - Real.exp (-Ψ₂ θ)) μ := hL₁.sub hL₂
  rw [min_eq_right hZlt.le, abs_of_nonneg (sub_nonneg.mpr htri.1), lpNorm_one_eq_integral_abs hL12,
    abs_sub_comm (gibbsPartition μ Ψ₂),
    show (1 / 2 : ℝ) * (gibbsPartition μ Ψ₂)⁻¹ *
        ((∫ θ, |Real.exp (-Ψ₁ θ) - Real.exp (-Ψ₂ θ)| ∂μ) -
          |gibbsPartition μ Ψ₁ - gibbsPartition μ Ψ₂|) =
      (gibbsPartition μ Ψ₂)⁻¹ * (((∫ θ, |Real.exp (-Ψ₁ θ) - Real.exp (-Ψ₂ θ)| ∂μ) -
        |gibbsPartition μ Ψ₁ - gibbsPartition μ Ψ₂|) / 2) from by ring, hhalf] at hlo
  have hmul := mul_lt_mul_of_pos_left hlt_sub (inv_pos.mpr hZ₂)
  rw [mul_left_comm, ← mul_assoc] at hmul; exact hmul.trans_le hlo

/-- Strict 3-case piecewise triangle-inequality lower bound when `Φ₁, Φ₂ ∈ L^∞(μ)` and both
`{Φ₂ < Φ₁}` and `{Φ₁ < Φ₂}` have positive `μ`-measure. -/
theorem tvDist_gibbsPosterior_gt_piecewise {μ : Measure Θ} [IsFiniteMeasure μ] {Φ₁ Φ₂ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hΦ₁ : MemLp Φ₁ ∞ μ) (hΦ₂ : MemLp Φ₂ ∞ μ)
    (hpos_gt : 0 < μ {θ | Φ₂ θ < Φ₁ θ}) (hpos_lt : 0 < μ {θ | Φ₁ θ < Φ₂ θ}) :
    (if gibbsPartition μ Φ₁ = gibbsPartition μ Φ₂ then
        (1 / 2 : ℝ) * ((Real.exp (-lpNorm Φ₁ ∞ μ) ⊓ Real.exp (-lpNorm Φ₂ ∞ μ)) /
          (gibbsPartition μ Φ₁ ⊓ gibbsPartition μ Φ₂)) * lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ
      else if gibbsPartition μ Φ₂ < gibbsPartition μ Φ₁ then
        Real.exp (-lpNorm Φ₁ ∞ μ) * (gibbsPartition μ Φ₂)⁻¹ *
          ∫ θ in {θ | Φ₂ θ < Φ₁ θ}, |Φ₁ θ - Φ₂ θ| ∂μ
      else
        Real.exp (-lpNorm Φ₂ ∞ μ) * (gibbsPartition μ Φ₁)⁻¹ *
          ∫ θ in {θ | Φ₁ θ < Φ₂ θ}, |Φ₁ θ - Φ₂ θ| ∂μ) <
      (1 / 2 : ℝ) * tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) := by
  split_ifs with hZeq hZgt
  · have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
    have hL₁ := integrable_exp_neg_of_isProbabilityMeasure hΦ₁_prob
    have hL₂ := integrable_exp_neg_of_isProbabilityMeasure hΦ₂_prob
    have hm₁ := aemeasurable_of_isProbabilityMeasure_gibbsPosterior hΦ₁_prob
    have hm₂ := aemeasurable_of_isProbabilityMeasure_gibbsPosterior hΦ₂_prob
    have hdiff : Integrable (fun θ ↦ Φ₁ θ - Φ₂ θ) μ :=
      (integrable_of_memLp_top hΦ₁).sub (integrable_of_memLp_top hΦ₂)
    have hLdiff : Integrable (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) μ := hL₁.sub hL₂
    have hS_gt : NullMeasurableSet {θ | Φ₂ θ < Φ₁ θ} μ :=
      (measurableSet_lt hm₂.measurable_mk hm₁.measurable_mk).nullMeasurableSet.congr
        (by filter_upwards [hm₁.ae_eq_mk, hm₂.ae_eq_mk] with θ h1 h2; simp [h1, h2])
    have h_bd : ∀ᵐ θ ∂μ, (Real.exp (-lpNorm Φ₁ ∞ μ) ⊓ Real.exp (-lpNorm Φ₂ ∞ μ)) *
        |Φ₁ θ - Φ₂ θ| ≤ (Real.exp (-Φ₁ θ) ⊓ Real.exp (-Φ₂ θ)) * |Φ₁ θ - Φ₂ θ| := by
      filter_upwards [ae_le_lpNorm_exponent_top hΦ₁, ae_le_lpNorm_exponent_top hΦ₂] with θ h1 h2
      exact mul_le_mul_of_nonneg_right (min_le_min
        (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (by simpa [Real.norm_eq_abs] using h1)).2]))
        (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (by simpa [Real.norm_eq_abs] using h2)).2])))
        (abs_nonneg _)
    have hlt_sub := setIntegral_exp_neg_sub_strict_of_pos hL₁ hL₂ hdiff hpos_gt
      ((ae_restrict_mem₀ hS_gt).mono fun _ (h : Φ₂ _ < Φ₁ _) ↦ h.ne')
      (ae_restrict_of_ae h_bd)
    have hge_compl : (Real.exp (-lpNorm Φ₁ ∞ μ) ⊓ Real.exp (-lpNorm Φ₂ ∞ μ)) *
        ∫ θ in ({θ | Φ₂ θ < Φ₁ θ})ᶜ, |Φ₁ θ - Φ₂ θ| ∂μ ≤
        ∫ θ in ({θ | Φ₂ θ < Φ₁ θ})ᶜ, |Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)| ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_ae_restrict (hdiff.abs.const_mul _).integrableOn
        hLdiff.abs.integrableOn (ae_restrict_of_ae (h_bd.mono fun θ hθ ↦
          hθ.trans (abs_exp_neg_sub_exp_neg_ge_and_le (Φ₁ θ) (Φ₂ θ)).1))
    have hlt_full : (Real.exp (-lpNorm Φ₁ ∞ μ) ⊓ Real.exp (-lpNorm Φ₂ ∞ μ)) *
        lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ <
        lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ := by
      rw [lpNorm_one_eq_integral_abs hdiff, lpNorm_one_eq_integral_abs hLdiff,
        ← integral_add_compl₀ hS_gt hLdiff.abs, ← integral_add_compl₀ hS_gt hdiff.abs, mul_add]
      linarith
    have hlo := (tvDist_gibbsPosterior_le_triangle hΦ₁_prob hΦ₂_prob).2.2.1
    rw [hZeq, sub_self, abs_zero, sub_zero, abs_of_nonneg lpNorm_nonneg, min_self] at hlo
    have hlt2 := mul_lt_mul_of_pos_left hlt_full
      (by positivity : 0 < (1 / 2 : ℝ) * (gibbsPartition μ Φ₂)⁻¹)
    calc (1 / 2 : ℝ) * ((Real.exp (-lpNorm Φ₁ ∞ μ) ⊓ Real.exp (-lpNorm Φ₂ ∞ μ)) /
            (gibbsPartition μ Φ₁ ⊓ gibbsPartition μ Φ₂)) * lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ
        = (1 / 2 : ℝ) * (gibbsPartition μ Φ₂)⁻¹ *
            ((Real.exp (-lpNorm Φ₁ ∞ μ) ⊓ Real.exp (-lpNorm Φ₂ ∞ μ)) *
              lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ) := by rw [hZeq, min_self]; ring
      _ < (1 / 2 : ℝ) * tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) := hlt2.trans_le hlo
  · exact tvDist_gibbsPosterior_gt_of_lt hΦ₁_prob hΦ₂_prob hΦ₁ hΦ₂ hZgt hpos_gt
  · rw [tvDist_comm]
    simpa [abs_sub_comm] using tvDist_gibbsPosterior_gt_of_lt hΦ₂_prob hΦ₁_prob hΦ₂ hΦ₁
      (lt_of_le_of_ne (le_of_not_gt hZgt) hZeq) hpos_lt

/-- Piecewise triangle-inequality lower bound when `Φ₁, Φ₂ ∈ L^∞(μ)` (the `Z₁ = Z₂` branch holds
without requiring `Φ₂ ≤ᵐ[μ] Φ₁ ∨ Φ₁ ≤ᵐ[μ] Φ₂`). -/
theorem tvDist_gibbsPosterior_ge_piecewise {μ : Measure Θ} [IsFiniteMeasure μ] {Φ₁ Φ₂ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hΦ₁ : MemLp Φ₁ ∞ μ) (hΦ₂ : MemLp Φ₂ ∞ μ) :
    (if gibbsPartition μ Φ₁ = gibbsPartition μ Φ₂ then
        (1 / 2 : ℝ) * ((Real.exp (-lpNorm Φ₁ ∞ μ) ⊓ Real.exp (-lpNorm Φ₂ ∞ μ)) /
          (gibbsPartition μ Φ₁ ⊓ gibbsPartition μ Φ₂)) * lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ
      else 0) ≤
      (1 / 2 : ℝ) * tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) := by
  split_ifs with hZeq
  · have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
    have hlo := tvDist_gibbsPosterior_ge_of_memLp_top hΦ₁_prob hΦ₂_prob hΦ₁ hΦ₂
    rw [hZeq, div_self hZ₂.ne', Real.log_one] at hlo
    simp only [add_zero] at hlo
    rw [hZeq, min_self, ← min_div_div_right hZ₂.le]
    exact hlo
  · exact mul_nonneg (by positivity) tvDist_nonneg

/-- When `Φ₁, Φ₂ ∈ L^∞(μ)` and `Φ₁ - Φ₂` does not change sign `μ`-a.e.,
`|Z₁ - Z₂| = ‖e^{-Φ₁} - e^{-Φ₂}‖_{L¹(μ)} ≥ (exp(-‖Φ₁‖_{L^∞}) ⊓ exp(-‖Φ₂‖_{L^∞})) * ‖Φ₁ - Φ₂‖_{L¹}`.
-/
theorem abs_gibbsPartition_sub_ge_of_ae_ordered {μ : Measure Θ} [IsFiniteMeasure μ] {Φ₁ Φ₂ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hΦ₁ : MemLp Φ₁ ∞ μ) (hΦ₂ : MemLp Φ₂ ∞ μ)
    (hnosign : (Φ₂ ≤ᵐ[μ] Φ₁) ∨ (Φ₁ ≤ᵐ[μ] Φ₂)) :
    |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂| =
        lpNorm (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) 1 μ ∧
      (Real.exp (-lpNorm Φ₁ ∞ μ) ⊓ Real.exp (-lpNorm Φ₂ ∞ μ)) *
          lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ ≤
        |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂| := by
  have heq := ((tvDist_gibbsPosterior_le_triangle hΦ₁_prob hΦ₂_prob).2.2.2.1).mpr hnosign
  rw [abs_sub_comm] at heq
  refine ⟨heq, heq ▸ ?_⟩
  have hL_diff : Integrable (fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)) μ :=
    (integrable_exp_neg_of_isProbabilityMeasure hΦ₁_prob).sub
      (integrable_exp_neg_of_isProbabilityMeasure hΦ₂_prob)
  have h_diff : Integrable (fun θ ↦ Φ₁ θ - Φ₂ θ) μ :=
    (integrable_of_memLp_top hΦ₁).sub (integrable_of_memLp_top hΦ₂)
  rw [lpNorm_one_eq_integral_abs h_diff, lpNorm_one_eq_integral_abs hL_diff, ← integral_const_mul]
  refine integral_mono_ae (h_diff.abs.const_mul _) hL_diff.abs ?_
  filter_upwards [ae_le_lpNorm_exponent_top hΦ₁, ae_le_lpNorm_exponent_top hΦ₂] with θ h1 h2
  have h1' : Φ₁ θ ≤ lpNorm Φ₁ ∞ μ := (abs_le.mp (by simpa [Real.norm_eq_abs] using h1)).2
  have h2' : Φ₂ θ ≤ lpNorm Φ₂ ∞ μ := (abs_le.mp (by simpa [Real.norm_eq_abs] using h2)).2
  exact (mul_le_mul_of_nonneg_right (min_le_min (Real.exp_le_exp.mpr (neg_le_neg h1'))
    (Real.exp_le_exp.mpr (neg_le_neg h2'))) (abs_nonneg _)).trans
    (abs_exp_neg_sub_exp_neg_ge_and_le (Φ₁ θ) (Φ₂ θ)).1

end MisfitPerturbationTV

/-! ### Total variation bounds for prior perturbations (`Section 3.2`) -/

section PriorPerturbationTV

variable {Θ : Type*} [MeasurableSpace Θ]

/-- One-sided `(gibbsPartition μ₁ Φ)⁻¹` triangle bounds against the common dominating measure
`ν = μ₁ + μ₂`. -/
private lemma half_tvDist_gibbsPosterior_prior_decomp {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ)) :
    let ν := μ₁ + μ₂
    let r₁ := fun θ ↦ (μ₁.rnDeriv ν θ).toReal
    let r₂ := fun θ ↦ (μ₂.rnDeriv ν θ).toReal
    (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ≤
        (gibbsPartition μ₁ Φ)⁻¹ *
          ((1 / 2 : ℝ) * ∫ θ, Real.exp (-Φ θ) * |r₁ θ - r₂ θ| ∂ν +
            |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| / 2) ∧
      ∀ {c : ℝ}, 0 ≤ c → (∀ᵐ θ ∂ν, c ≤ Real.exp (-Φ θ)) →
        (c / gibbsPartition μ₁ Φ) *
            |(1 / 2 : ℝ) * tvDist μ₁ μ₂ -
              abs ((gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ) / (2 * gibbsPartition μ₂ Φ))| ≤
          (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) := by
  let _ := hΦ₁_prob; let _ := hΦ₂_prob
  intro ν r₁ r₂
  have h₁ : μ₁ ≪ ν := Measure.AbsolutelyContinuous.rfl.add_right μ₂
  have h₂ : μ₂ ≪ ν := Measure.AbsolutelyContinuous.rfl.add_right' μ₁
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  have hL₁ := integrable_exp_neg_of_isProbabilityMeasure hΦ₁_prob
  have hL₂ := integrable_exp_neg_of_isProbabilityMeasure hΦ₂_prob
  have hr₁_int : Integrable r₁ ν := Measure.integrable_toReal_rnDeriv
  have hr₂_int : Integrable r₂ ν := Measure.integrable_toReal_rnDeriv
  have hd₁_int : Integrable (fun θ ↦ gibbsDensity μ₁ Φ θ * r₁ θ) ν :=
    Measure.integrable_toReal_rnDeriv.congr (toReal_rnDeriv_gibbsPosterior_of_ac h₁ hΦ₁_prob)
  have hd₂_int : Integrable (fun θ ↦ gibbsDensity μ₂ Φ θ * r₂ θ) ν :=
    Measure.integrable_toReal_rnDeriv.congr (toReal_rnDeriv_gibbsPosterior_of_ac h₂ hΦ₂_prob)
  have hd₂_one : ∫ θ, gibbsDensity μ₂ Φ θ * r₂ θ ∂ν = 1 := by
    rw [← integral_congr_ae (toReal_rnDeriv_gibbsPosterior_of_ac h₂ hΦ₂_prob),
      Measure.integral_toReal_rnDeriv ((gibbsPosterior_ac_prior μ₂ Φ).trans h₂), probReal_univ]
  have hid : ∀ θ, gibbsDensity μ₁ Φ θ * r₁ θ - gibbsDensity μ₂ Φ θ * r₂ θ =
      (gibbsPartition μ₁ Φ)⁻¹ * (Real.exp (-Φ θ) * ((r₁ θ - r₂ θ) +
        (gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ) / gibbsPartition μ₂ Φ * r₂ θ)) := fun θ ↦ by
    rw [gibbsDensity_apply, gibbsDensity_apply]; field_simp [hZ₁.ne', hZ₂.ne']; ring
  have h_e_int : Integrable (fun θ ↦ Real.exp (-Φ θ) * |r₁ θ - r₂ θ|) ν := by
    refine ((hd₁_int.const_mul (gibbsPartition μ₁ Φ)).add
        (hd₂_int.const_mul (gibbsPartition μ₂ Φ))).mono'
      ((hL₁.aestronglyMeasurable.add_measure hL₂.aestronglyMeasurable).mul
        (hr₁_int.sub hr₂_int).abs.aestronglyMeasurable) (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)), Pi.add_apply,
      gibbsDensity_apply, gibbsDensity_apply]
    have h1 : Real.exp (-Φ θ) * r₁ θ = gibbsPartition μ₁ Φ *
        ((gibbsPartition μ₁ Φ)⁻¹ * Real.exp (-Φ θ) * r₁ θ) := by field_simp [hZ₁.ne']
    have h2 : Real.exp (-Φ θ) * r₂ θ = gibbsPartition μ₂ Φ *
        ((gibbsPartition μ₂ Φ)⁻¹ * Real.exp (-Φ θ) * r₂ θ) := by field_simp [hZ₂.ne']
    rw [← h1, ← h2]
    exact (mul_le_mul_of_nonneg_left (abs_sub_le (r₁ θ) 0 (r₂ θ) |>.trans_eq (by
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg ENNReal.toReal_nonneg])) (Real.exp_pos _).le).trans_eq (mul_add _ _ _)
  have htv_p := half_tvDist_gibbsPosterior_prior_eq_integral h₁ h₂ hΦ₁_prob hΦ₂_prob
  constructor
  · have htri : ∫ θ, |gibbsDensity μ₁ Φ θ * r₁ θ - gibbsDensity μ₂ Φ θ * r₂ θ| ∂ν ≤
        (gibbsPartition μ₁ Φ)⁻¹ * ((∫ θ, Real.exp (-Φ θ) * |r₁ θ - r₂ θ| ∂ν) +
          |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ|) := by
      have h_rhs_int : Integrable (fun θ ↦ (gibbsPartition μ₁ Φ)⁻¹ *
          (Real.exp (-Φ θ) * |r₁ θ - r₂ θ| +
            |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| * (gibbsDensity μ₂ Φ θ * r₂ θ))) ν :=
        (h_e_int.add (hd₂_int.const_mul _)).const_mul _
      have hd_diff : Integrable (fun θ ↦ gibbsDensity μ₁ Φ θ * r₁ θ -
          gibbsDensity μ₂ Φ θ * r₂ θ) ν := hd₁_int.sub hd₂_int
      calc ∫ θ, |gibbsDensity μ₁ Φ θ * r₁ θ - gibbsDensity μ₂ Φ θ * r₂ θ| ∂ν
          ≤ ∫ θ, (gibbsPartition μ₁ Φ)⁻¹ * (Real.exp (-Φ θ) * |r₁ θ - r₂ θ| +
              |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| * (gibbsDensity μ₂ Φ θ * r₂ θ)) ∂ν := by
            refine integral_mono_ae hd_diff.abs h_rhs_int (ae_of_all _ fun θ ↦ ?_)
            change |gibbsDensity μ₁ Φ θ * r₁ θ - gibbsDensity μ₂ Φ θ * r₂ θ| ≤ _
            rw [hid, abs_mul, abs_of_pos (inv_pos.mpr hZ₁)]
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hZ₁.le)
            rw [mul_add, ← mul_assoc]
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
              abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ r₂ θ), abs_div, abs_of_pos hZ₂,
              gibbsDensity_apply]; ring
        _ = (gibbsPartition μ₁ Φ)⁻¹ * ((∫ θ, Real.exp (-Φ θ) * |r₁ θ - r₂ θ| ∂ν) +
              |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ|) := by
            rw [integral_const_mul, integral_add h_e_int (hd₂_int.const_mul _),
              integral_const_mul, hd₂_one, mul_one]
    linarith
  · intro c hc0 hcae
    have hr₂_one : ∫ θ, r₂ θ ∂ν = 1 := by rw [Measure.integral_toReal_rnDeriv h₂, probReal_univ]
    have hrem : ∫ θ, |(gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ) /
        gibbsPartition μ₂ Φ * r₂ θ| ∂ν =
        |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| / gibbsPartition μ₂ Φ := by
      have hr₂_nn : ∀ θ, 0 ≤ r₂ θ := fun _ ↦ ENNReal.toReal_nonneg
      simp_rw [abs_mul, abs_of_nonneg (hr₂_nn _)]
      rw [integral_const_mul, hr₂_one, mul_one, abs_div, abs_of_pos hZ₂]
    have hrev := abs_sub_integral_abs_le
      (f := fun θ ↦ r₁ θ - r₂ θ)
      (g := fun θ ↦ (gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ) / gibbsPartition μ₂ Φ * r₂ θ)
      (hr₁_int.sub hr₂_int) (hr₂_int.const_mul _)
    rw [hrem] at hrev
    have htv_m : ∫ θ, |r₁ θ - r₂ θ| ∂ν = tvDist μ₁ μ₂ := by
      have h := half_tvDist_eq_integral_abs_sub_rnDeriv h₁ h₂; linarith
    rw [htv_m] at hrev
    have h_low : (c / gibbsPartition μ₁ Φ) *
        |tvDist μ₁ μ₂ - |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| / gibbsPartition μ₂ Φ| ≤
        ∫ θ, |gibbsDensity μ₁ Φ θ * r₁ θ - gibbsDensity μ₂ Φ θ * r₂ θ| ∂ν := by
      refine (mul_le_mul_of_nonneg_left hrev (div_nonneg hc0 hZ₁.le)).trans ?_
      rw [div_eq_mul_inv, mul_comm c _, ← integral_const_mul]
      refine integral_mono_ae (((hr₁_int.sub hr₂_int).add (hr₂_int.const_mul _)).abs.const_mul _)
        (hd₁_int.sub hd₂_int).abs ?_
      filter_upwards [hcae] with θ hθ
      rw [hid, abs_mul, abs_of_pos (inv_pos.mpr hZ₁), abs_mul, abs_of_pos (Real.exp_pos _),
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθ (abs_nonneg _))
        (inv_nonneg.mpr hZ₁.le)
    rw [htv_p]
    have h2 : |(1 / 2 : ℝ) * tvDist μ₁ μ₂ -
        abs ((gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ) / (2 * gibbsPartition μ₂ Φ))| =
        (1 / 2 : ℝ) * |tvDist μ₁ μ₂ -
          |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| / gibbsPartition μ₂ Φ| := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * gibbsPartition μ₂ Φ),
        show (1 / 2 : ℝ) * tvDist μ₁ μ₂ -
            |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| / (2 * gibbsPartition μ₂ Φ) =
          (1 / 2 : ℝ) * (tvDist μ₁ μ₂ -
            |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| / gibbsPartition μ₂ Φ) from by ring,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    rw [h2]; linarith

/-- Under `0 ≤ᵐ[μ₁] Φ`, `0 ≤ᵐ[μ₂] Φ`, and `essInf Φ μ₁ = 0 ∨ essInf Φ μ₂ = 0`, we have
`essInf Φ (μ₁ + μ₂) = 0`. -/
theorem essInf_add_measure_eq_zero_of_nonneg {μ₁ μ₂ : Measure Θ} [NeZero μ₁] [NeZero μ₂]
    {Φ : Θ → ℝ} (h1 : 0 ≤ᵐ[μ₁] Φ) (h2 : 0 ≤ᵐ[μ₂] Φ)
    (hess : essInf Φ μ₁ = 0 ∨ essInf Φ μ₂ = 0) :
    essInf Φ (μ₁ + μ₂) = 0 := by
  have hsum_ne : μ₁ + μ₂ ≠ 0 := fun h0 ↦ NeZero.ne μ₁ (Measure.measure_univ_eq_zero.mp
    ((add_eq_zero.mp (by rw [← add_apply, h0]; rfl)).1))
  have h0_le : 0 ≤ essInf Φ (μ₁ + μ₂) := le_essInf_of_ae_le 0 (ae_add_measure_iff.mpr ⟨h1, h2⟩)
    (ae_isCoboundedUnder_ge hsum_ne Φ)
  have h_le0 : essInf Φ (μ₁ + μ₂) ≤ 0 := by
    rw [essInf_add_measure_eq ⟨0, h1⟩ ⟨0, h2⟩]
    rcases hess with h | h
    · exact (min_le_left _ _).trans_eq h
    · exact (min_le_right _ _).trans_eq h
  exact le_antisymm h_le0 h0_le

/-- Triangle-inequality upper bounds for total variation distance and evidence under prior
perturbations when `0 ≤ᵐ[μ₁] Φ` and `0 ≤ᵐ[μ₂] Φ`. -/
theorem tvDist_gibbsPosterior_prior_le_of_nonneg {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hnn₁ : 0 ≤ᵐ[μ₁] Φ) (hnn₂ : 0 ≤ᵐ[μ₂] Φ) :
    (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ≤
        (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ)⁻¹ *
          ((1 / 2 : ℝ) * tvDist μ₁ μ₂ + |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| / 2) ∧
      |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| ≤ tvDist μ₁ μ₂ := by
  have h₁ : μ₁ ≪ μ₁ + μ₂ := Measure.AbsolutelyContinuous.rfl.add_right μ₂
  have h₂ : μ₂ ≪ μ₁ + μ₂ := Measure.AbsolutelyContinuous.rfl.add_right' μ₁
  have hL₁ := integrable_exp_neg_of_isProbabilityMeasure hΦ₁_prob
  have hL₂ := integrable_exp_neg_of_isProbabilityMeasure hΦ₂_prob
  have hexp1 : ∀ᵐ θ ∂(μ₁ + μ₂), Real.exp (-Φ θ) ≤ 1 :=
    (ae_add_measure_iff.mpr ⟨hnn₁, hnn₂⟩).mono fun _ hθ ↦
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ)
  have h_one : ∀ {ν₁ ν₂ : Measure Θ} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂],
      IsProbabilityMeasure (gibbsPosterior ν₁ Φ) → IsProbabilityMeasure (gibbsPosterior ν₂ Φ) →
      0 ≤ᵐ[ν₁] Φ → 0 ≤ᵐ[ν₂] Φ →
      (1 / 2 : ℝ) * tvDist (gibbsPosterior ν₁ Φ) (gibbsPosterior ν₂ Φ) ≤
        (gibbsPartition ν₁ Φ)⁻¹ *
          ((1 / 2 : ℝ) * tvDist ν₁ ν₂ + |gibbsPartition ν₂ Φ - gibbsPartition ν₁ Φ| / 2) := by
    intro ν₁ ν₂ _ _ hp₁ hp₂ ha₁ ha₂
    have ha₁2 : ∀ᵐ θ ∂(ν₁ + ν₂), Real.exp (-Φ θ) ≤ 1 :=
      (ae_add_measure_iff.mpr ⟨ha₁, ha₂⟩).mono fun _ h ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)
    have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hp₁
    have hd := (half_tvDist_gibbsPosterior_prior_decomp hp₁ hp₂).1
    have hr_int : Integrable (fun θ ↦ |((ν₁.rnDeriv (ν₁ + ν₂) θ).toReal) -
        ((ν₂.rnDeriv (ν₁ + ν₂) θ).toReal)|) (ν₁ + ν₂) :=
      (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).abs
    have hle : ∫ θ, Real.exp (-Φ θ) * |((ν₁.rnDeriv (ν₁ + ν₂) θ).toReal) -
        ((ν₂.rnDeriv (ν₁ + ν₂) θ).toReal)| ∂(ν₁ + ν₂) ≤ tvDist ν₁ ν₂ := by
      have htv := half_tvDist_eq_integral_abs_sub_rnDeriv
        (Measure.AbsolutelyContinuous.rfl.add_right ν₂)
        (Measure.AbsolutelyContinuous.rfl.add_right' ν₁)
      have h_int_le : ∫ θ, Real.exp (-Φ θ) * |((ν₁.rnDeriv (ν₁ + ν₂) θ).toReal) -
          ((ν₂.rnDeriv (ν₁ + ν₂) θ).toReal)| ∂(ν₁ + ν₂) ≤
          ∫ θ, |((ν₁.rnDeriv (ν₁ + ν₂) θ).toReal) -
            ((ν₂.rnDeriv (ν₁ + ν₂) θ).toReal)| ∂(ν₁ + ν₂) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le
          (abs_nonneg _)) hr_int (ha₁2.mono fun θ hθ ↦ mul_le_of_le_one_left (abs_nonneg _) hθ)
      linarith
    exact hd.trans (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hZ₁.le))
  have hup1 := h_one hΦ₁_prob hΦ₂_prob hnn₁ hnn₂
  have hup2 := h_one hΦ₂_prob hΦ₁_prob hnn₂ hnn₁
  rw [tvDist_comm (gibbsPosterior μ₂ Φ), tvDist_comm μ₂ μ₁,
    abs_sub_comm (gibbsPartition μ₁ Φ)] at hup2
  have hup : (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ≤
      (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ)⁻¹ *
        ((1 / 2 : ℝ) * tvDist μ₁ μ₂ + |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| / 2) := by
    rcases le_total (gibbsPartition μ₁ Φ) (gibbsPartition μ₂ Φ) with h | h
    · rw [max_eq_right h]; exact hup2
    · rw [max_eq_left h]; exact hup1
  have hZ_diff : |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| ≤ tvDist μ₁ μ₂ := by
    have h1 := abs_gibbsPartition_sub_le_integral_exp_neg_mul_abs_rnDeriv_sub h₁ h₂ hL₁ hL₂
    have hr_int : Integrable (fun θ ↦ |((μ₂.rnDeriv (μ₁ + μ₂) θ).toReal) -
        ((μ₁.rnDeriv (μ₁ + μ₂) θ).toReal)|) (μ₁ + μ₂) :=
      (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).abs
    have h2 : ∫ θ, Real.exp (-Φ θ) * |((μ₂.rnDeriv (μ₁ + μ₂) θ).toReal) -
        ((μ₁.rnDeriv (μ₁ + μ₂) θ).toReal)| ∂(μ₁ + μ₂) ≤
        ∫ θ, |((μ₂.rnDeriv (μ₁ + μ₂) θ).toReal) - ((μ₁.rnDeriv (μ₁ + μ₂) θ).toReal)| ∂(μ₁ + μ₂) :=
      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
        hr_int (hexp1.mono fun θ hθ ↦ mul_le_of_le_one_left (abs_nonneg _) hθ)
    have h3 : ∫ θ, |((μ₂.rnDeriv (μ₁ + μ₂) θ).toReal) -
        ((μ₁.rnDeriv (μ₁ + μ₂) θ).toReal)| ∂(μ₁ + μ₂) = tvDist μ₁ μ₂ := by
      have htv := half_tvDist_eq_integral_abs_sub_rnDeriv h₁ h₂
      rw [integral_congr_ae (ae_of_all _ fun θ ↦ abs_sub_comm _ _)] at htv; linarith
    exact h1.trans (h2.trans_eq h3)
  exact ⟨hup, hZ_diff⟩

/-- Prior triangle-inequality upper bounds under `essInf Φ μ₁ = 0 ∨ essInf Φ μ₂ = 0` via
`essInf_add_measure_eq_zero_of_nonneg`. -/
theorem tvDist_gibbsPosterior_prior_le_of_essInf_eq_zero {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hnn₁ : 0 ≤ᵐ[μ₁] Φ) (hnn₂ : 0 ≤ᵐ[μ₂] Φ)
    (hess : essInf Φ μ₁ = 0 ∨ essInf Φ μ₂ = 0) :
    essInf Φ (μ₁ + μ₂) = 0 ∧
      (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ≤
        (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ)⁻¹ *
          ((1 / 2 : ℝ) * tvDist μ₁ μ₂ + |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| / 2) ∧
      |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| ≤ tvDist μ₁ μ₂ :=
  ⟨essInf_add_measure_eq_zero_of_nonneg hnn₁ hnn₂ hess,
    tvDist_gibbsPosterior_prior_le_of_nonneg hΦ₁_prob hΦ₂_prob hnn₁ hnn₂⟩

/-- Triangle-inequality lower bound for total variation distance under prior perturbations when
`Φ ∈ L^∞(μ₁)` and `Φ ∈ L^∞(μ₂)`. -/
theorem tvDist_gibbsPosterior_prior_ge_of_memLp_top {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hΦ₁ : MemLp Φ ∞ μ₁) (hΦ₂ : MemLp Φ ∞ μ₂) :
    ((Real.exp (-lpNorm Φ ∞ μ₁) ⊓ Real.exp (-lpNorm Φ ∞ μ₂)) / gibbsPartition μ₁ Φ) *
        |(1 / 2 : ℝ) * tvDist μ₁ μ₂ -
          abs ((gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ) / (2 * gibbsPartition μ₂ Φ))| ≤
      (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) := by
  have hmem := (lpNorm_top_add_measure_eq hΦ₁ hΦ₂).1
  have hnorm := (lpNorm_top_add_measure_eq hΦ₁ hΦ₂).2
  refine (half_tvDist_gibbsPosterior_prior_decomp hΦ₁_prob hΦ₂_prob).2
    (c := Real.exp (-lpNorm Φ ∞ μ₁) ⊓ Real.exp (-lpNorm Φ ∞ μ₂)) (by positivity) ?_
  filter_upwards [ae_le_lpNorm_exponent_top hmem] with θ hθ
  rw [hnorm] at hθ
  have hbd : Φ θ ≤ lpNorm Φ ∞ μ₁ ⊔ lpNorm Φ ∞ μ₂ :=
    (abs_le.mp (by simpa [Real.norm_eq_abs] using hθ)).2
  rw [min_le_iff]
  rcases le_max_iff.mp hbd with h | h
  · left; exact Real.exp_le_exp.mpr (neg_le_neg h)
  · right; exact Real.exp_le_exp.mpr (neg_le_neg h)

/-- When `tvDist μ₁ μ₂ = 0`, equality holds in both the upper and lower prior triangle-inequality
bounds (the converse fails for `Φ ≡ 0`). -/
theorem tvDist_gibbsPosterior_prior_eq_bounds_of_tvDist_eq_zero {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (htv : tvDist μ₁ μ₂ = 0) :
    (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) =
        (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ)⁻¹ *
          ((1 / 2 : ℝ) * tvDist μ₁ μ₂ + |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| / 2) ∧
      ((Real.exp (-lpNorm Φ ∞ μ₁) ⊓ Real.exp (-lpNorm Φ ∞ μ₂)) / gibbsPartition μ₁ Φ) *
          |(1 / 2 : ℝ) * tvDist μ₁ μ₂ -
            abs ((gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ) / (2 * gibbsPartition μ₂ Φ))| =
        (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) := by
  have hμ : μ₁ = μ₂ := tvDist_eq_zero_iff.mp htv
  subst hμ
  simp

/-- Exact equality characterization for the evidence bound under prior perturbations:
`|Z_{Φ, μ₂} - Z_{Φ, μ₁}| = tvDist μ₁ μ₂ ↔ tvDist μ₁ μ₂ = 0` whenever `0 ≤ᵐ[μ₁] Φ` and `0 ≤ᵐ[μ₂] Φ`.
-/
theorem abs_gibbsPartition_prior_sub_eq_tvDist_iff {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hnn₁ : 0 ≤ᵐ[μ₁] Φ) (hnn₂ : 0 ≤ᵐ[μ₂] Φ) :
    |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| = tvDist μ₁ μ₂ ↔ tvDist μ₁ μ₂ = 0 := by
  refine ⟨fun heq ↦ ?_, fun h0 ↦ by have h := tvDist_eq_zero_iff.mp h0; subst h; simp⟩
  have h₁ : μ₁ ≪ μ₁ + μ₂ := Measure.AbsolutelyContinuous.rfl.add_right μ₂
  have h₂ : μ₂ ≪ μ₁ + μ₂ := Measure.AbsolutelyContinuous.rfl.add_right' μ₁
  have hL₁ := integrable_exp_neg_of_isProbabilityMeasure hΦ₁_prob
  have hL₂ := integrable_exp_neg_of_isProbabilityMeasure hΦ₂_prob
  by_contra hne
  have hpos : 0 < tvDist μ₁ μ₂ := lt_of_le_of_ne tvDist_nonneg (Ne.symm hne)
  have hstrict := (abs_gibbsPartition_sub_lt_integral_exp_neg_iff h₁ h₂ hL₁ hL₂).mpr hpos
  have hexp1 : ∀ᵐ θ ∂(μ₁ + μ₂), Real.exp (-Φ θ) ≤ 1 :=
    (ae_add_measure_iff.mpr ⟨hnn₁, hnn₂⟩).mono fun _ h ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)
  have hr_int : Integrable (fun θ ↦ |((μ₂.rnDeriv (μ₁ + μ₂) θ).toReal) -
      ((μ₁.rnDeriv (μ₁ + μ₂) θ).toReal)|) (μ₁ + μ₂) :=
    (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).abs
  have hle : ∫ θ, Real.exp (-Φ θ) * |((μ₂.rnDeriv (μ₁ + μ₂) θ).toReal) -
      ((μ₁.rnDeriv (μ₁ + μ₂) θ).toReal)| ∂(μ₁ + μ₂) ≤ tvDist μ₁ μ₂ := by
    have h2 : ∫ θ, Real.exp (-Φ θ) * |((μ₂.rnDeriv (μ₁ + μ₂) θ).toReal) -
        ((μ₁.rnDeriv (μ₁ + μ₂) θ).toReal)| ∂(μ₁ + μ₂) ≤
        ∫ θ, |((μ₂.rnDeriv (μ₁ + μ₂) θ).toReal) - ((μ₁.rnDeriv (μ₁ + μ₂) θ).toReal)| ∂(μ₁ + μ₂) :=
      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
        hr_int (hexp1.mono fun _ h ↦ mul_le_of_le_one_left (abs_nonneg _) h)
    have htv := half_tvDist_eq_integral_abs_sub_rnDeriv h₁ h₂
    rw [integral_congr_ae (ae_of_all _ fun θ ↦ abs_sub_comm _ _)] at htv; linarith
  exact (hstrict.trans_le hle).ne heq

/-- If `Φ ∈ L^∞(μ₁) ∩ L^∞(μ₂)` and `gibbsPosterior μ₁ Φ = gibbsPosterior μ₂ Φ`, then
`(1 / 2) * tvDist μ₁ μ₂ = |Z_{Φ, μ₂} - Z_{Φ, μ₁}| / (2 * Z_{Φ, μ₂})`. -/
theorem tvDist_eq_of_gibbsPosterior_eq {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hΦ₁ : MemLp Φ ∞ μ₁) (hΦ₂ : MemLp Φ ∞ μ₂)
    (heq : gibbsPosterior μ₁ Φ = gibbsPosterior μ₂ Φ) :
    (1 / 2 : ℝ) * tvDist μ₁ μ₂ =
      |(gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ) / (2 * gibbsPartition μ₂ Φ)| := by
  have hlo := tvDist_gibbsPosterior_prior_ge_of_memLp_top hΦ₁_prob hΦ₂_prob hΦ₁ hΦ₂
  rw [heq, tvDist_self, mul_zero] at hlo
  have hpos : 0 < (Real.exp (-lpNorm Φ ∞ μ₁) ⊓ Real.exp (-lpNorm Φ ∞ μ₂)) /
      gibbsPartition μ₁ Φ :=
    div_pos (lt_min (Real.exp_pos _) (Real.exp_pos _))
      (gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob)
  have h0 : |(1 / 2 : ℝ) * tvDist μ₁ μ₂ -
      abs ((gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ) / (2 * gibbsPartition μ₂ Φ))| ≤ 0 :=
    nonpos_of_mul_nonpos_right hlo hpos
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

private lemma rnDeriv_bounds_facts {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (hμ : μ₂ ≪ μ₁) {c C : ℝ} (hc : 0 < c)
    (hrn : ∀ᵐ θ ∂μ₁, c ≤ (μ₂.rnDeriv μ₁ θ).toReal ∧ (μ₂.rnDeriv μ₁ θ).toReal ≤ C) :
    let r : Θ → ℝ := fun θ ↦ (μ₂.rnDeriv μ₁ θ).toReal
    μ₁ ≪ μ₂ ∧ MemLp r ∞ μ₁ ∧ 1 ≤ lpNorm r ∞ μ₁ ∧
      MemLp (fun θ ↦ (r θ)⁻¹) ∞ μ₁ ∧ 1 ≤ lpNorm (fun θ ↦ (r θ)⁻¹) ∞ μ₁ ∧
      MemLp (fun θ ↦ Real.log (r θ)) ∞ μ₁ := by
  intro r
  have hm : Measurable r := (μ₂.measurable_rnDeriv μ₁).ennreal_toReal
  have hac : μ₁ ≪ μ₂ := Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ by
    have hint : ∫ θ in s, r θ ∂μ₁ = 0 := by
      rw [Measure.setIntegral_toReal_rnDeriv hμ s, measureReal_def, h0, ENNReal.toReal_zero]
    have hle : c * μ₁.real s ≤ ∫ θ in s, r θ ∂μ₁ := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_ae_restrict (integrable_const c).integrableOn
        Measure.integrable_toReal_rnDeriv.integrableOn
        (ae_restrict_of_ae (hrn.mono fun _ h ↦ h.1))
    have h0r : μ₁.real s = 0 := le_antisymm (by nlinarith) measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top μ₁ s)).mp h0r
  have hmem_r : MemLp r ∞ μ₁ := memLp_top_of_bound hm.aestronglyMeasurable C
    (hrn.mono fun _ h ↦ by
      rw [Real.norm_of_nonneg (hc.le.trans h.1)]; exact h.2)
  have hr_one : ∫ θ, r θ ∂μ₁ = 1 := by rw [Measure.integral_toReal_rnDeriv hμ, probReal_univ]
  have h1_r : 1 ≤ lpNorm r ∞ μ₁ := by
    have hr_int : Integrable r μ₁ := Measure.integrable_toReal_rnDeriv
    have h := integral_mono_ae hr_int (integrable_const (lpNorm r ∞ μ₁))
      ((ae_le_lpNorm_exponent_top hmem_r).mono fun θ hθ ↦ by
        simpa [r, Real.norm_of_nonneg ENNReal.toReal_nonneg] using hθ)
    simpa [hr_one, probReal_univ] using h
  have hmem_inv : MemLp (fun θ ↦ (r θ)⁻¹) ∞ μ₁ := memLp_top_of_bound hm.inv.aestronglyMeasurable
    c⁻¹ (hrn.mono fun _ h ↦ by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hc.le.trans h.1))]
      exact inv_anti₀ hc h.1)
  have h1_inv : 1 ≤ lpNorm (fun θ ↦ (r θ)⁻¹) ∞ μ₁ := by
    have hle : (fun _ : Θ ↦ (1 : ℝ)) ≤ᵐ[μ₁] fun θ ↦ lpNorm (fun θ ↦ (r θ)⁻¹) ∞ μ₁ * r θ := by
      filter_upwards [hrn, ae_le_lpNorm_exponent_top hmem_inv] with θ ⟨hcθ, _⟩ hθ
      have hrp : 0 < r θ := hc.trans_le hcθ
      have h1 : (r θ)⁻¹ ≤ lpNorm (fun θ ↦ (r θ)⁻¹) ∞ μ₁ := by
        simpa [Real.norm_eq_abs, abs_of_pos hrp] using hθ
      calc (1 : ℝ) = (r θ)⁻¹ * r θ := (inv_mul_cancel₀ hrp.ne').symm
        _ ≤ lpNorm (fun θ ↦ (r θ)⁻¹) ∞ μ₁ * r θ := mul_le_mul_of_nonneg_right h1 hrp.le
    have hi := integral_mono_ae (integrable_const (1 : ℝ))
      (Measure.integrable_toReal_rnDeriv.const_mul _) hle
    rw [integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul, hr_one,
      mul_one] at hi
    exact hi
  have hmem_log : MemLp (fun θ ↦ Real.log (r θ)) ∞ μ₁ :=
    memLp_top_of_bound (Real.measurable_log.comp hm).aestronglyMeasurable
      (|Real.log c| ⊔ |Real.log C|) (hrn.mono fun θ ⟨h1, h2⟩ ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨(neg_le_neg (le_max_left _ _)).trans (neg_abs_le _ |>.trans
            (Real.log_le_log hc h1)),
          (Real.log_le_log (hc.trans_le h1) h2).trans
            ((le_abs_self _).trans (le_max_right _ _))⟩)
  exact ⟨hac, hmem_r, h1_r, hmem_inv, h1_inv, hmem_log⟩

/-- Local-Lipschitz upper bounds for total variation distance and log-evidence under two-sided
Radon–Nikodym density bounds and `0 ≤ᵐ[μ₁] Φ`. -/
theorem tvDist_gibbsPosterior_prior_le_lip_of_nonneg {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hμ : μ₂ ≪ μ₁) {c C : ℝ} (hc : 0 < c)
    (hrn : ∀ᵐ θ ∂μ₁, c ≤ (μ₂.rnDeriv μ₁ θ).toReal ∧ (μ₂.rnDeriv μ₁ θ).toReal ≤ C)
    (hnn : 0 ≤ᵐ[μ₁] Φ) :
    (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ≤
        (1 / 2 : ℝ) * (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ)⁻¹ *
          lpNorm (fun θ ↦ (μ₂.rnDeriv μ₁ θ).toReal) ∞ μ₁ *
          lpNorm (fun θ ↦ Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ) -
            Real.log (μ₂.rnDeriv μ₁ θ).toReal) 1 μ₁ ∧
      |Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ)| ≤
        (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ)⁻¹ * tvDist μ₁ μ₂ := by
  obtain ⟨_, hmem_r, h1_r, _, _, hmem_log⟩ := rnDeriv_bounds_facts hμ hc hrn
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  have hd₁_int : Integrable (gibbsDensity μ₁ Φ) μ₁ :=
    integrable_gibbsDensity_of_isProbabilityMeasure hΦ₁_prob
  have hd₂r_int : Integrable (fun θ ↦ gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv μ₁ θ).toReal) μ₁ :=
    Measure.integrable_toReal_rnDeriv.congr (toReal_rnDeriv_gibbsPosterior_of_ac hμ hΦ₂_prob)
  have hlog_int : Integrable (fun θ ↦ Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ) -
      Real.log (μ₂.rnDeriv μ₁ θ).toReal) μ₁ :=
    (integrable_const _).sub (integrable_of_memLp_top hmem_log)
  have htv_eq : (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) =
      (1 / 2 : ℝ) * ∫ θ, |gibbsDensity μ₁ Φ θ -
        gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv μ₁ θ).toReal| ∂μ₁ := by
    rw [half_tvDist_gibbsPosterior_prior_eq_integral Measure.AbsolutelyContinuous.rfl hμ
      hΦ₁_prob hΦ₂_prob]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [μ₁.rnDeriv_self] with θ hθ
    rw [hθ, ENNReal.toReal_one, mul_one]
  have hbd : ∫ θ, |gibbsDensity μ₁ Φ θ - gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv μ₁ θ).toReal| ∂μ₁ ≤
      (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ)⁻¹ *
        lpNorm (fun θ ↦ (μ₂.rnDeriv μ₁ θ).toReal) ∞ μ₁ *
        ∫ θ, |Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ) -
          Real.log (μ₂.rnDeriv μ₁ θ).toReal| ∂μ₁ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hd₁_int.sub hd₂r_int).abs (hlog_int.abs.const_mul _) ?_
    filter_upwards [hnn, hrn, ae_le_lpNorm_exponent_top hmem_r] with θ hθ_nn ⟨hcθ, _⟩ hθ_r
    have hr_pos : 0 < (μ₂.rnDeriv μ₁ θ).toReal := hc.trans_le hcθ
    have h2_pos : 0 < gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv μ₁ θ).toReal :=
      mul_pos (gibbsDensity_pos hZ₂ θ) hr_pos
    have he := (abs_exp_sub_exp_ge_and_le (Real.log (gibbsDensity μ₁ Φ θ))
      (Real.log (gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv μ₁ θ).toReal))).2
    rw [Real.exp_log (gibbsDensity_pos hZ₁ θ), Real.exp_log h2_pos,
      Real.log_mul (gibbsDensity_pos hZ₂ θ).ne' hr_pos.ne', log_gibbsDensity_eq hZ₁,
      log_gibbsDensity_eq hZ₂] at he
    rw [show (-Φ θ - Real.log (gibbsPartition μ₁ Φ)) -
        (-Φ θ - Real.log (gibbsPartition μ₂ Φ) + Real.log (μ₂.rnDeriv μ₁ θ).toReal) =
        Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ) -
          Real.log (μ₂.rnDeriv μ₁ θ).toReal from by
      rw [Real.log_div hZ₂.ne' hZ₁.ne']; ring] at he
    have hexp_le1 : Real.exp (-Φ θ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ_nn)
    have hmax : gibbsDensity μ₁ Φ θ ⊔ (gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv μ₁ θ).toReal) ≤
        (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ)⁻¹ *
          lpNorm (fun θ ↦ (μ₂.rnDeriv μ₁ θ).toReal) ∞ μ₁ := by
      have hr_bd : (μ₂.rnDeriv μ₁ θ).toReal ≤ lpNorm (fun θ ↦ (μ₂.rnDeriv μ₁ θ).toReal) ∞ μ₁ :=
        by simpa [Real.norm_of_nonneg hr_pos.le] using hθ_r
      rw [sup_le_iff]
      refine ⟨?_, ?_⟩
      · calc gibbsDensity μ₁ Φ θ ≤ (gibbsPartition μ₁ Φ)⁻¹ := by
              rw [gibbsDensity_apply]; exact mul_le_of_le_one_right (inv_nonneg.mpr hZ₁.le) hexp_le1
          _ ≤ (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ)⁻¹ :=
              inv_anti₀ (lt_min hZ₁ hZ₂) (min_le_left _ _)
          _ ≤ (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ)⁻¹ *
              lpNorm (fun θ ↦ (μ₂.rnDeriv μ₁ θ).toReal) ∞ μ₁ :=
              le_mul_of_one_le_right (inv_nonneg.mpr (le_min hZ₁.le hZ₂.le)) h1_r
      · calc gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv μ₁ θ).toReal
            ≤ (gibbsPartition μ₂ Φ)⁻¹ * lpNorm (fun θ ↦ (μ₂.rnDeriv μ₁ θ).toReal) ∞ μ₁ := by
              rw [gibbsDensity_apply]
              exact mul_le_mul (mul_le_of_le_one_right (inv_nonneg.mpr hZ₂.le) hexp_le1)
                hr_bd hr_pos.le (inv_nonneg.mpr hZ₂.le)
          _ ≤ (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ)⁻¹ *
              lpNorm (fun θ ↦ (μ₂.rnDeriv μ₁ θ).toReal) ∞ μ₁ :=
              mul_le_mul_of_nonneg_right (inv_anti₀ (lt_min hZ₁ hZ₂) (min_le_right _ _))
                lpNorm_nonneg
    exact he.trans (mul_le_mul_of_nonneg_right hmax (abs_nonneg _))
  refine ⟨?_, ?_⟩
  · rw [htv_eq, lpNorm_one_eq_integral_abs hlog_int]
    linarith
  · rw [Real.log_div hZ₂.ne' hZ₁.ne']
    have hlog_le := (abs_log_sub_log_ge_and_le hZ₁ hZ₂).2
    have hZ_le := (tvDist_gibbsPosterior_prior_le_of_nonneg hΦ₁_prob hΦ₂_prob hnn
      (hμ.ae_le hnn)).2
    rw [abs_sub_comm] at hZ_le
    rw [one_div] at hlog_le
    exact hlog_le.trans (mul_le_mul_of_nonneg_left hZ_le (inv_nonneg.mpr (le_min hZ₁.le hZ₂.le)))

/-- Local-Lipschitz upper bounds under two-sided Radon–Nikodym density bounds,
`IsBoundedUnder (· ≥ ·) (ae μ₁) Φ`, and `essInf Φ μ₁ = 0`. -/
theorem tvDist_gibbsPosterior_prior_le_lip_of_essInf_eq_zero {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hμ : μ₂ ≪ μ₁) {c C : ℝ} (hc : 0 < c)
    (hrn : ∀ᵐ θ ∂μ₁, c ≤ (μ₂.rnDeriv μ₁ θ).toReal ∧ (μ₂.rnDeriv μ₁ θ).toReal ≤ C)
    (hbdd : IsBoundedUnder (· ≥ ·) (ae μ₁) Φ) (hess : essInf Φ μ₁ = 0) :
    (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ≤
        (1 / 2 : ℝ) * (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ)⁻¹ *
          lpNorm (fun θ ↦ (μ₂.rnDeriv μ₁ θ).toReal) ∞ μ₁ *
          lpNorm (fun θ ↦ Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ) -
            Real.log (μ₂.rnDeriv μ₁ θ).toReal) 1 μ₁ ∧
      |Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ)| ≤
        (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ)⁻¹ * tvDist μ₁ μ₂ :=
  tvDist_gibbsPosterior_prior_le_lip_of_nonneg hΦ₁_prob hΦ₂_prob hμ hc hrn
    ((ae_essInf_le hbdd).mono fun _ h ↦ by change 0 ≤ Φ _; linarith)

/-- Local-Lipschitz lower bound under two-sided Radon–Nikodym density bounds and `Φ ∈ L^∞(μ₁)`,
with the reciprocal prefactor `(lpNorm (fun θ ↦ ((μ₂.rnDeriv μ₁ θ).toReal)⁻¹) ∞ μ₁)⁻¹`. -/
theorem tvDist_gibbsPosterior_prior_ge_lip_of_memLp_top {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hμ : μ₂ ≪ μ₁) {c C : ℝ} (hc : 0 < c)
    (hrn : ∀ᵐ θ ∂μ₁, c ≤ (μ₂.rnDeriv μ₁ θ).toReal ∧ (μ₂.rnDeriv μ₁ θ).toReal ≤ C)
    (hΦ : MemLp Φ ∞ μ₁) :
    (1 / 2 : ℝ) * (Real.exp (-lpNorm Φ ∞ μ₁) / (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ)) *
        (lpNorm (fun θ ↦ ((μ₂.rnDeriv μ₁ θ).toReal)⁻¹) ∞ μ₁)⁻¹ *
        lpNorm (fun θ ↦ Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ) -
          Real.log (μ₂.rnDeriv μ₁ θ).toReal) 1 μ₁ ≤
      (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) := by
  obtain ⟨_, _, _, hmem_inv, h1_inv, hmem_log⟩ := rnDeriv_bounds_facts hμ hc hrn
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  have hd₁_int : Integrable (gibbsDensity μ₁ Φ) μ₁ :=
    integrable_gibbsDensity_of_isProbabilityMeasure hΦ₁_prob
  have hd₂r_int : Integrable (fun θ ↦ gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv μ₁ θ).toReal) μ₁ :=
    Measure.integrable_toReal_rnDeriv.congr (toReal_rnDeriv_gibbsPosterior_of_ac hμ hΦ₂_prob)
  have hlog_int : Integrable (fun θ ↦ Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ) -
      Real.log (μ₂.rnDeriv μ₁ θ).toReal) μ₁ :=
    (integrable_const _).sub (integrable_of_memLp_top hmem_log)
  have htv_eq : (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) =
      (1 / 2 : ℝ) * ∫ θ, |gibbsDensity μ₁ Φ θ -
        gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv μ₁ θ).toReal| ∂μ₁ := by
    rw [half_tvDist_gibbsPosterior_prior_eq_integral Measure.AbsolutelyContinuous.rfl hμ
      hΦ₁_prob hΦ₂_prob]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [μ₁.rnDeriv_self] with θ hθ
    rw [hθ, ENNReal.toReal_one, mul_one]
  set inv_M := (lpNorm (fun θ ↦ ((μ₂.rnDeriv μ₁ θ).toReal)⁻¹) ∞ μ₁)⁻¹
  have hinv_M_pos : 0 < inv_M := inv_pos.mpr (zero_lt_one.trans_le h1_inv)
  have hinv_M_le1 : inv_M ≤ 1 := inv_le_one_of_one_le₀ h1_inv
  have hbd : (Real.exp (-lpNorm Φ ∞ μ₁) / (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ)) * inv_M *
      ∫ θ, |Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ) -
        Real.log (μ₂.rnDeriv μ₁ θ).toReal| ∂μ₁ ≤
      ∫ θ, |gibbsDensity μ₁ Φ θ - gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv μ₁ θ).toReal| ∂μ₁ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hlog_int.abs.const_mul _) (hd₁_int.sub hd₂r_int).abs ?_
    filter_upwards [ae_le_lpNorm_exponent_top hΦ, hrn,
      ae_le_lpNorm_exponent_top hmem_inv] with θ hθ_Φ ⟨hcθ, _⟩ hθ_inv
    have hr_pos : 0 < (μ₂.rnDeriv μ₁ θ).toReal := hc.trans_le hcθ
    have h2_pos : 0 < gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv μ₁ θ).toReal :=
      mul_pos (gibbsDensity_pos hZ₂ θ) hr_pos
    have he := (abs_exp_sub_exp_ge_and_le (Real.log (gibbsDensity μ₁ Φ θ))
      (Real.log (gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv μ₁ θ).toReal))).1
    rw [Real.exp_log (gibbsDensity_pos hZ₁ θ), Real.exp_log h2_pos,
      Real.log_mul (gibbsDensity_pos hZ₂ θ).ne' hr_pos.ne', log_gibbsDensity_eq hZ₁,
      log_gibbsDensity_eq hZ₂] at he
    rw [show (-Φ θ - Real.log (gibbsPartition μ₁ Φ)) -
        (-Φ θ - Real.log (gibbsPartition μ₂ Φ) + Real.log (μ₂.rnDeriv μ₁ θ).toReal) =
        Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ) -
          Real.log (μ₂.rnDeriv μ₁ θ).toReal from by
      rw [Real.log_div hZ₂.ne' hZ₁.ne']; ring] at he
    have hexp_ge : Real.exp (-lpNorm Φ ∞ μ₁) ≤ Real.exp (-Φ θ) :=
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp (by simpa [Real.norm_eq_abs] using hθ_Φ)).2])
    have hinv_le_r : inv_M ≤ (μ₂.rnDeriv μ₁ θ).toReal := by
      have h1 : ((μ₂.rnDeriv μ₁ θ).toReal)⁻¹ ≤ lpNorm (fun θ ↦ ((μ₂.rnDeriv μ₁ θ).toReal)⁻¹) ∞ μ₁ :=
        by simpa [Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)] using hθ_inv
      exact inv_le_of_inv_le₀ hr_pos h1
    have hmin : (Real.exp (-lpNorm Φ ∞ μ₁) / (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ)) * inv_M ≤
        gibbsDensity μ₁ Φ θ ⊓ (gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv μ₁ θ).toReal) := by
      rw [le_inf_iff]
      refine ⟨?_, ?_⟩
      · calc Real.exp (-lpNorm Φ ∞ μ₁) / (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ) * inv_M
            ≤ Real.exp (-lpNorm Φ ∞ μ₁) / gibbsPartition μ₁ Φ * 1 := by
              refine mul_le_mul
                (div_le_div_of_nonneg_left (Real.exp_pos _).le hZ₁ (le_max_left _ _))
                hinv_M_le1 hinv_M_pos.le (by positivity)
          _ ≤ gibbsDensity μ₁ Φ θ := by
              rw [mul_one, gibbsDensity_apply, div_eq_inv_mul]
              exact mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr hZ₁.le)
      · calc Real.exp (-lpNorm Φ ∞ μ₁) / (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ) * inv_M
            ≤ Real.exp (-lpNorm Φ ∞ μ₁) / gibbsPartition μ₂ Φ * (μ₂.rnDeriv μ₁ θ).toReal := by
              refine mul_le_mul
                (div_le_div_of_nonneg_left (Real.exp_pos _).le hZ₂ (le_max_right _ _))
                hinv_le_r hinv_M_pos.le (by positivity)
          _ ≤ gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv μ₁ θ).toReal := by
              rw [gibbsDensity_apply, div_eq_inv_mul]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge
                (inv_nonneg.mpr hZ₂.le)) hr_pos.le
    exact (mul_le_mul_of_nonneg_right hmin (abs_nonneg _)).trans he
  rw [htv_eq, lpNorm_one_eq_integral_abs hlog_int, mul_assoc (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hbd (by positivity)

/-- Prior level-set local bi-Lipschitz equivalence: when `Φ ∈ L^∞(μ₁) ∩ L^∞(μ₂)` is nonnegative
(`0 ≤ᵐ[μᵢ] Φ`) and `gibbsPartition μ₁ Φ = gibbsPartition μ₂ Φ`, total variation distance between the
posteriors is equivalent to `tvDist μ₁ μ₂`. -/
theorem tvDist_gibbsPosterior_prior_level_set_biLipschitz {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hnn₁ : 0 ≤ᵐ[μ₁] Φ) (hnn₂ : 0 ≤ᵐ[μ₂] Φ)
    (hΦ₁ : MemLp Φ ∞ μ₁) (hΦ₂ : MemLp Φ ∞ μ₂)
    (hZ_eq : gibbsPartition μ₁ Φ = gibbsPartition μ₂ Φ) :
    ((Real.exp (-lpNorm Φ ∞ μ₁) ⊓ Real.exp (-lpNorm Φ ∞ μ₂)) / gibbsPartition μ₁ Φ) *
        ((1 / 2 : ℝ) * tvDist μ₁ μ₂) ≤
      (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ∧
    (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ≤
      (gibbsPartition μ₁ Φ)⁻¹ * ((1 / 2 : ℝ) * tvDist μ₁ μ₂) := by
  have hlo := tvDist_gibbsPosterior_prior_ge_of_memLp_top hΦ₁_prob hΦ₂_prob hΦ₁ hΦ₂
  have hup := (tvDist_gibbsPosterior_prior_le_of_nonneg hΦ₁_prob hΦ₂_prob hnn₁ hnn₂).1
  simp only [hZ_eq, sub_self, zero_div, abs_zero, sub_zero,
    abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) tvDist_nonneg),
    max_self, add_zero] at hlo hup
  rw [← hZ_eq] at hlo hup
  exact ⟨hlo, hup⟩

end PriorPerturbationTV

end Papers.arxiv_2505_23541
