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
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Section 4: Bounds in the Hellinger Metric (`arXiv:2505.23541`)

Formalization of Section 4 (`\Cref{sectionHellingerbounds}`) and Appendix D
(`\Cref{section_Hellingerbounds_proofs}`) of Cvetković–Lie, *Upper and lower bounds for local
Lipschitz stability of Bayesian posteriors* (`arXiv:2505.23541`): Le Cam Hellinger–total-variation
comparisons, Lipschitz-continuity and triangle-inequality bounds for misfit perturbations,
triangle-inequality bounds for prior perturbations, Sprungk's Hellinger stability bounds, and local
bi-Lipschitz continuity on evidence level sets.

## Main declarations

* Le Cam Hellinger–total-variation bounds (`L655–661`):
  `half_sq_hellingerDist_le_half_tvDist`, `half_tvDist_le_hellingerDist`,
  `hellingerDist_lt_sqrt_two_of_half_tvDist_lt_one`.
* Misfit perturbations via local Lipschitz continuity
  (`\Cref{proposition_Hellinger_bounds_misfit_perturbations_via_Lipschitz_continuity}`):
  `hellingerDist_gibbsPosterior_le_of_nonneg`,
  `hellingerDist_gibbsPosterior_eq_upper_iff_of_nonneg`,
  `hellingerDist_gibbsPosterior_ge_of_memLp_top`,
  `hellingerDist_gibbsPosterior_eq_lower_iff_of_memLp_top`,
  `hellingerDist_gibbsPosterior_level_set_biLipschitz`.
* Misfit perturbations via triangle inequality
  (`\Cref{proposition_Hellinger_upper_bound_misfit_perturbations_via_triangle_inequality}` and
  `\cite[Theorem 5]{Sprungk2020}`):
  `hellingerDist_gibbsPosterior_le_triangle`, `hellingerDist_gibbsPosterior_eq_triangle_iff`,
  `abs_sqrt_gibbsPartition_sub_le_lpNorm_exp_neg_half`,
  `abs_sqrt_gibbsPartition_sub_eq_lpNorm_iff`,
  `hellingerDist_gibbsPosterior_le_two_mul_lpNorm_exp_neg_half`,
  `hellingerDist_gibbsPosterior_eq_two_mul_lpNorm_exp_neg_half_iff`,
  `hellingerDist_gibbsPosterior_le_min_lpNorm_one_two`, `hellingerDist_gibbsPosterior_le_sprungk`.
* Prior perturbations via triangle inequality
  (`\Cref{proposition_Hellinger_bounds_prior_perturbation_via_triangle_inequality}` and
  `\cite[Theorem 7]{Sprungk2020}`):
  `hellingerDist_gibbsPosterior_prior_le`, `abs_sqrt_gibbsPartition_prior_sub_le_hellingerDist`,
  `abs_sqrt_gibbsPartition_prior_sub_eq_hellingerDist_iff`,
  `hellingerDist_gibbsPosterior_prior_ge`, `hellingerDist_gibbsPosterior_prior_le_sprungk`,
  `hellingerDist_gibbsPosterior_prior_level_set_biLipschitz`.

## Source correspondence

* `main.tex` (`arXiv:2505.23541`): Section 4 (`L644–766`) and
  Appendix D (`L1626–1825`).

## Formalization notes

* `L657` omitted the `1 / 2` factor on the Hellinger term under the `[0, 1]`-normalized total
  variation convention (`(1 / 2) * tvDist`); the repaired bounds are
  `(1 / 2) * hellingerDist μ₁ μ₂ ^ 2 ≤ (1 / 2) * tvDist μ₁ μ₂ ≤ hellingerDist μ₁ μ₂`.
* `L660` stated `d_H < 1` instead of `d_H < √2` when `(1 / 2) * tvDist μ₁ μ₂ < 1`.
* `L678`, `L685`, and `L688` wrote `+ log (Z_{Φ₂,μ} / Z_{Φ₁,μ})` instead of
  `+ log (Z_{Φ₁,μ} / Z_{Φ₂,μ})`, invalidating the lower bound (`L685`) and the `L688` equality
  iff characterization for both bounds (`L678`, `L685`).
* `L698` characterized equality in the first triangle bound as `Φ₁ = Φ₂` a.e.; the actual
  necessary and sufficient condition is `Z_{Φ₁,μ} = Z_{Φ₂,μ}`.
* `L730` (applied to the posterior upper bound `L726`; the auxiliary inequality `L729` holds) and
  `L737` (applied to `L735`) stated both directions of `equality ↔ μ₁ = μ₂`; for `Φ ≡ 0` and
  `μ₁ ≠ μ₂`, both posterior bounds hold with equality.
* `L756–758` and `L761–763` omitted nonnegativity on the misfits (`0 ≤ᵐ Φᵢ` / `0 ≤ᵐ Φ`).
-/

public section

namespace Papers.arxiv_2505_23541

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section PrivateHelpers

variable {Θ : Type*} [MeasurableSpace Θ]

private lemma exp_neg_half_sq (x : ℝ) : Real.exp (-x / 2) ^ 2 = Real.exp (-x) := by
  rw [sq, ← Real.exp_add]; congr 1; ring

private lemma sqrt_exp_neg (x : ℝ) : √(Real.exp (-x)) = Real.exp (-x / 2) := by
  rw [← Real.sqrt_sq (Real.exp_nonneg (-x / 2)), exp_neg_half_sq]

private lemma sqrt_gibbsDensity_eq {μ : Measure Θ} {Φ : Θ → ℝ}
    (hZ : 0 < gibbsPartition μ Φ) (θ : Θ) :
    √(gibbsDensity μ Φ θ) = (√(gibbsPartition μ Φ))⁻¹ * Real.exp (-Φ θ / 2) := by
  rw [gibbsDensity_apply, Real.sqrt_mul (inv_nonneg.mpr hZ.le), Real.sqrt_inv, sqrt_exp_neg]

private lemma exp_half_log_gibbsDensity {μ : Measure Θ} {Φ : Θ → ℝ}
    (hZ : 0 < gibbsPartition μ Φ) (θ : Θ) :
    Real.exp (Real.log (gibbsDensity μ Φ θ) / 2) = √(gibbsDensity μ Φ θ) := by
  rw [← Real.sqrt_sq (Real.exp_nonneg _), sq, ← Real.exp_add, add_halves,
    Real.exp_log (gibbsDensity_pos hZ θ)]

private lemma ae_memLp_exp_neg_half {μ : Measure Θ} {Φ : Θ → ℝ}
    (hprob : IsProbabilityMeasure (gibbsPosterior μ Φ)) :
    MemLp (fun θ ↦ Real.exp (-Φ θ / 2)) 2 μ := by
  have hL := integrable_exp_neg_of_isProbabilityMeasure hprob
  have hmeas : AEStronglyMeasurable (fun θ ↦ Real.exp (-Φ θ / 2)) μ :=
    Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (-x / 2)) (by fun_prop)
      (aestronglyMeasurable_of_isProbabilityMeasure_gibbsPosterior hprob)
  exact (memLp_two_iff_integrable_sq hmeas).mpr
    (hL.congr (ae_of_all _ fun θ ↦ (exp_neg_half_sq (Φ θ)).symm))

private lemma memLp_sqrt_gibbsDensity_sub {μ : Measure Θ} {Φ₁ Φ₂ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂)) :
    MemLp (fun θ ↦ √(gibbsDensity μ Φ₁ θ) - √(gibbsDensity μ Φ₂ θ)) 2 μ := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  have he1 : MemLp (fun θ ↦ (√(gibbsPartition μ Φ₁))⁻¹ * Real.exp (-Φ₁ θ / 2)) 2 μ :=
    (ae_memLp_exp_neg_half hΦ₁_prob).const_mul (√(gibbsPartition μ Φ₁))⁻¹
  have he2 : MemLp (fun θ ↦ (√(gibbsPartition μ Φ₂))⁻¹ * Real.exp (-Φ₂ θ / 2)) 2 μ :=
    (ae_memLp_exp_neg_half hΦ₂_prob).const_mul (√(gibbsPartition μ Φ₂))⁻¹
  exact (he1.sub he2).ae_eq (ae_of_all _ fun θ ↦ by
    simp only [Pi.sub_apply, sqrt_gibbsDensity_eq hZ₁ θ, sqrt_gibbsDensity_eq hZ₂ θ])

private lemma integral_exp_neg_half_sq {μ : Measure Θ} {Φ : Θ → ℝ} :
    ∫ θ, Real.exp (-Φ θ / 2) ^ 2 ∂μ = gibbsPartition μ Φ := by
  rw [gibbsPartition_eq_integral]
  exact integral_congr_ae (ae_of_all _ fun θ ↦ exp_neg_half_sq (Φ θ))

private lemma lpNorm_two_mono_ae {μ : Measure Θ} {f g : Θ → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hle : ∀ᵐ θ ∂μ, |f θ| ≤ |g θ|) :
    lpNorm f 2 μ ≤ lpNorm g 2 μ := by
  rw [lpNorm_two_eq_sqrt_integral_sq hf, lpNorm_two_eq_sqrt_integral_sq hg]
  refine Real.sqrt_le_sqrt (integral_mono_ae hf.integrable_sq hg.integrable_sq ?_)
  filter_upwards [hle] with θ hθ
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hθ 2

private lemma integral_lt_of_ae_le_of_pos {μ : Measure Θ} {f g : Θ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hle : f ≤ᵐ[μ] g)
    (hpos : 0 < μ {θ | f θ < g θ}) :
    ∫ θ, f θ ∂μ < ∫ θ, g θ ∂μ := by
  rw [← sub_pos, ← integral_sub hg hf]
  refine (integral_pos_iff_support_of_nonneg_ae (hle.mono fun _ h ↦ sub_nonneg.mpr h)
    (hg.sub hf)).mpr ?_
  exact hpos.trans_le (measure_mono fun _ hx ↦ sub_ne_zero.mpr (ne_of_gt hx))

private lemma lpNorm_two_lt_of_ae_abs_le_of_lt {μ : Measure Θ} {f g : Θ → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hle : ∀ᵐ θ ∂μ, |f θ| ≤ |g θ|) (hlt : 0 < μ {θ | |f θ| < |g θ|}) :
    lpNorm f 2 μ < lpNorm g 2 μ := by
  rw [lpNorm_two_eq_sqrt_integral_sq hf, lpNorm_two_eq_sqrt_integral_sq hg]
  refine Real.sqrt_lt_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_lt_of_ae_le_of_pos hf.integrable_sq hg.integrable_sq ?_ ?_)
  · exact hle.mono fun _ h ↦ by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  · refine hlt.trans_le (measure_mono fun θ (h : |f θ| < |g θ|) ↦ ?_)
    have hpow : |f θ| ^ 2 < |g θ| ^ 2 := pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
    simpa only [mem_ofPred_eq, sq_abs] using hpow

private lemma pos_measure_of_ae_imp {μ : Measure Θ} {g : Θ → ℝ} {P Q : Θ → Prop}
    (hnot0 : ¬ g =ᵐ[μ] 0) (hP : ∀ᵐ θ ∂μ, P θ) (himp : ∀ᵐ θ ∂μ, g θ ≠ 0 → P θ → Q θ) :
    0 < μ {θ | Q θ} := by
  have hpos_g : 0 < μ {θ | g θ ≠ 0} := by
    rw [Filter.EventuallyEq, ae_iff] at hnot0
    exact pos_iff_ne_zero.mpr hnot0
  have hbad : μ {θ | g θ ≠ 0 ∧ ¬ Q θ} = 0 := by
    rw [show {θ | g θ ≠ 0 ∧ ¬ Q θ} = {θ | ¬ (g θ ≠ 0 → Q θ)} by ext; simp, ← ae_iff]
    filter_upwards [hP, himp] with θ hp hi hg0
    exact hi hg0 hp
  by_contra hle
  have h0 : μ {θ | Q θ} = 0 := le_antisymm (not_lt.mp hle) bot_le
  have hsub : {θ | g θ ≠ 0} ⊆ {θ | Q θ} ∪ {θ | g θ ≠ 0 ∧ ¬ Q θ} := fun θ hg0 ↦ by
    by_cases hq : Q θ
    · exact Or.inl hq
    · exact Or.inr ⟨hg0, hq⟩
  exact hpos_g.ne' (measure_mono_null hsub (measure_union_null h0 hbad))

private lemma lpNorm_two_const_mul {μ : Measure Θ} (c : ℝ) (f : Θ → ℝ) :
    lpNorm (fun θ ↦ c * f θ) 2 μ = |c| * lpNorm f 2 μ := by
  change lpNorm (c • f) 2 μ = |c| * lpNorm f 2 μ
  rw [lpNorm_const_smul]; rfl

private lemma lpNorm_two_add_le {μ : Measure Θ} {f g : Θ → ℝ} (hf : MemLp f 2 μ) :
    lpNorm (fun θ ↦ f θ + g θ) 2 μ ≤ lpNorm f 2 μ + lpNorm g 2 μ :=
  lpNorm_add_le hf (by norm_num)

private lemma lpNorm_two_sub_comm {μ : Measure Θ} (f g : Θ → ℝ) :
    lpNorm (fun θ ↦ f θ - g θ) 2 μ = lpNorm (fun θ ↦ g θ - f θ) 2 μ := by
  change lpNorm (f - g) 2 μ = lpNorm (g - f) 2 μ
  exact lpNorm_sub_comm f g 2 μ

private lemma lpNorm_two_abs_sub_le_add {μ : Measure Θ} {f g : Θ → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |lpNorm f 2 μ - lpNorm g 2 μ| ≤ lpNorm (fun θ ↦ f θ + g θ) 2 μ := by
  have h1 : lpNorm f 2 μ ≤ lpNorm (fun θ ↦ f θ + g θ) 2 μ + lpNorm g 2 μ :=
    lpNorm_le_add_lpNorm_add hg (by norm_num)
  have h2 : lpNorm g 2 μ ≤ lpNorm (fun θ ↦ f θ + g θ) 2 μ + lpNorm f 2 μ := by
    have hcomm : (fun θ ↦ f θ + g θ) = fun θ ↦ g θ + f θ := funext fun _ ↦ add_comm _ _
    rw [hcomm]
    exact lpNorm_le_add_lpNorm_add hf (by norm_num)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma integral_sq_add_sub_two_mul {μ : Measure Θ} {f g : Θ → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (s : ℝ) :
    ∫ θ, (f θ + s * g θ) ^ 2 ∂μ =
      ∫ θ, f θ ^ 2 ∂μ + s ^ 2 * ∫ θ, g θ ^ 2 ∂μ + 2 * s * ∫ θ, f θ * g θ ∂μ := by
  have hi1 : Integrable (fun θ ↦ f θ ^ 2) μ := hf.integrable_sq
  have hi2 : Integrable (fun θ ↦ s ^ 2 * g θ ^ 2) μ := hg.integrable_sq.const_mul (s ^ 2)
  have hi12 : Integrable (fun θ ↦ f θ ^ 2 + s ^ 2 * g θ ^ 2) μ := hi1.add hi2
  have hi3 : Integrable (fun θ ↦ 2 * s * (f θ * g θ)) μ := (hf.integrable_mul hg).const_mul (2 * s)
  have heq : (fun θ ↦ (f θ + s * g θ) ^ 2) =
      fun θ ↦ (f θ ^ 2 + s ^ 2 * g θ ^ 2) + 2 * s * (f θ * g θ) := funext fun _ ↦ by ring
  rw [heq, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
    integral_const_mul]

private lemma integral_mul_eq_sqrt_mul_sqrt_iff {μ : Measure Θ} {f g : Θ → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ θ, f θ * g θ ∂μ = √(∫ θ, f θ ^ 2 ∂μ) * √(∫ θ, g θ ^ 2 ∂μ) ↔
      (fun θ ↦ √(∫ x, g x ^ 2 ∂μ) * f θ) =ᵐ[μ] fun θ ↦ √(∫ x, f x ^ 2 ∂μ) * g θ := by
  set A := ∫ θ, f θ ^ 2 ∂μ
  set B := ∫ θ, g θ ^ 2 ∂μ
  set C := ∫ θ, f θ * g θ ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hf2 : Integrable (fun θ ↦ f θ ^ 2) μ := hf.integrable_sq
  have hg2 : Integrable (fun θ ↦ g θ ^ 2) μ := hg.integrable_sq
  have hfg : Integrable (fun θ ↦ f θ * g θ) μ := hf.integrable_mul hg
  constructor
  · intro hC
    have hi1 : Integrable (fun θ ↦ B * f θ ^ 2) μ := hf2.const_mul B
    have hi2 : Integrable (fun θ ↦ 2 * (√A * √B) * (f θ * g θ)) μ := hfg.const_mul _
    have hi12 : Integrable (fun θ ↦ B * f θ ^ 2 - 2 * (√A * √B) * (f θ * g θ)) μ := hi1.sub hi2
    have hi3 : Integrable (fun θ ↦ A * g θ ^ 2) μ := hg2.const_mul A
    have hdiff_eq : (fun θ ↦ (√B * f θ - √A * g θ) ^ 2) =
        fun θ ↦ (B * f θ ^ 2 - 2 * (√A * √B) * (f θ * g θ)) + A * g θ ^ 2 := by
      ext θ; ring_nf; rw [Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
    have hdiff_int : Integrable (fun θ ↦ (√B * f θ - √A * g θ) ^ 2) μ := by
      rw [hdiff_eq]; exact hi12.add hi3
    have hzero : ∫ θ, (√B * f θ - √A * g θ) ^ 2 ∂μ = 0 := by
      rw [hdiff_eq, integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul,
        integral_const_mul, integral_const_mul]
      change B * A - 2 * (√A * √B) * C + A * B = 0
      rw [hC]; nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]
    have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      hdiff_int).mp hzero
    filter_upwards [hae] with θ hθ
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hθ)
  · intro hae
    rcases hB.eq_or_lt with hB0 | hB_pos
    · have hg0 : (fun θ ↦ g θ ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hg2).mp hB0.symm
      have hg_ae : g =ᵐ[μ] fun _ ↦ (0 : ℝ) := hg0.mono fun θ hθ ↦ sq_eq_zero_iff.mp hθ
      have hfg0 : (fun θ ↦ f θ * g θ) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        hg_ae.mono fun θ hθ ↦ by dsimp only at hθ ⊢; simp [hθ]
      change C = √A * √B
      rw [← hB0, Real.sqrt_zero, mul_zero]
      dsimp [C]; rw [integral_congr_ae hfg0, integral_zero]
    · have hsqrtB : 0 < √B := Real.sqrt_pos.mpr hB_pos
      have hf_eq : f =ᵐ[μ] fun θ ↦ (√A / √B) * g θ := by
        filter_upwards [hae] with θ hθ
        have : √B * f θ = √A * g θ := hθ
        field_simp [hsqrtB.ne'] at this ⊢; linarith
      have hfg_eq : (fun θ ↦ f θ * g θ) =ᵐ[μ] fun θ ↦ (√A / √B) * g θ ^ 2 :=
        hf_eq.mono fun θ hθ ↦ by dsimp only; rw [hθ]; ring
      change C = √A * √B
      dsimp [C]; rw [integral_congr_ae hfg_eq, integral_const_mul]
      calc (√A / √B) * B = (√A / √B) * (√B * √B) := by rw [Real.mul_self_sqrt hB]
        _ = √A * √B := by field_simp [hsqrtB.ne']

private lemma gibbsPartition_sub_const_mul {μ : Measure Θ} {Φ₁ Φ₂ : Θ → ℝ} {c : ℝ}
    (hae : (fun θ ↦ Φ₁ θ - Φ₂ θ) =ᵐ[μ] fun _ ↦ c) :
    gibbsPartition μ Φ₁ = Real.exp (-c) * gibbsPartition μ Φ₂ := by
  rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral, ← integral_const_mul]
  refine integral_congr_ae (hae.mono fun θ hθ ↦ ?_)
  have hΦ₁ : Φ₁ θ = Φ₂ θ + c := by linarith
  dsimp only; rw [hΦ₁, neg_add, Real.exp_add]; ring

private lemma gibbsPosterior_eq_of_sub_const {μ : Measure Θ} {Φ₁ Φ₂ : Θ → ℝ} {c : ℝ}
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hae : (fun θ ↦ Φ₁ θ - Φ₂ θ) =ᵐ[μ] fun _ ↦ c) :
    gibbsPosterior μ Φ₁ = gibbsPosterior μ Φ₂ := by
  rw [gibbsPosterior_eq_withDensity, gibbsPosterior_eq_withDensity]
  refine withDensity_congr_ae ?_
  have hZ_eq := gibbsPartition_sub_const_mul hae
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  filter_upwards [hae] with θ hθ
  have hΦ₁ : Φ₁ θ = Φ₂ θ + c := by linarith
  simp only [gibbsDensity_apply, hZ_eq, hΦ₁, neg_add, Real.exp_add]
  have hexp : Real.exp (-c) ≠ 0 := Real.exp_ne_zero _
  congr 1; field_simp [hexp, hZ₂.ne']

end PrivateHelpers

/-! ### Le Cam Hellinger–total-variation inequalities -/

section LeCamBounds

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Le Cam lower total-variation bound:
`(1 / 2) * hellingerDist μ₁ μ₂ ^ 2 ≤ (1 / 2) * tvDist μ₁ μ₂`. -/
theorem half_sq_hellingerDist_le_half_tvDist {μ₁ μ₂ : Measure Θ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    (1 / 2 : ℝ) * hellingerDist μ₁ μ₂ ^ 2 ≤ (1 / 2 : ℝ) * tvDist μ₁ μ₂ := by
  rw [sq_hellingerDist]
  exact mul_le_mul_of_nonneg_left (hellingerSq_le_tvDist μ₁ μ₂) (by norm_num)

/-- Le Cam upper total-variation bound:
`(1 / 2) * tvDist μ₁ μ₂ ≤ hellingerDist μ₁ μ₂`. -/
theorem half_tvDist_le_hellingerDist {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    (1 / 2 : ℝ) * tvDist μ₁ μ₂ ≤ hellingerDist μ₁ μ₂ := by
  have hsq : tvDist μ₁ μ₂ ^ 2 ≤ (2 * hellingerDist μ₁ μ₂) ^ 2 := by
    have h := tvDist_sq_le_hellingerSq_mul_four_sub μ₁ μ₂
    have hnn := hellingerSq_nonneg μ₁ μ₂
    calc tvDist μ₁ μ₂ ^ 2
        ≤ hellingerSq μ₁ μ₂ * (4 - hellingerSq μ₁ μ₂) := h
      _ ≤ hellingerSq μ₁ μ₂ * 4 := mul_le_mul_of_nonneg_left (by linarith) hnn
      _ = (2 * hellingerDist μ₁ μ₂) ^ 2 := by rw [mul_pow, sq_hellingerDist]; ring
  have hle : tvDist μ₁ μ₂ ≤ 2 * hellingerDist μ₁ μ₂ :=
    le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (hellingerDist_nonneg _ _))
  linarith

/-- If `(1 / 2) * tvDist μ₁ μ₂ < 1` for finite measures `μ₁` and `μ₂`, then
`hellingerDist μ₁ μ₂ < √2`. -/
theorem hellingerDist_lt_sqrt_two_of_half_tvDist_lt_one {μ₁ μ₂ : Measure Θ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (htv : (1 / 2 : ℝ) * tvDist μ₁ μ₂ < 1) :
    hellingerDist μ₁ μ₂ < √2 := by
  have hsq : hellingerDist μ₁ μ₂ ^ 2 < 2 := by
    linarith [half_sq_hellingerDist_le_half_tvDist (μ₁ := μ₁) (μ₂ := μ₂)]
  rw [← Real.sqrt_sq (hellingerDist_nonneg μ₁ μ₂)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

end LeCamBounds

/-! ### Misfit perturbations via local Lipschitz continuity -/

section MisfitLipschitz

variable {Θ : Type*} [MeasurableSpace Θ]

private lemma log_gibbsDensity_sub_eq {μ : Measure Θ} {Φ₁ Φ₂ : Θ → ℝ}
    (hZ₁ : 0 < gibbsPartition μ Φ₁) (hZ₂ : 0 < gibbsPartition μ Φ₂) (θ : Θ) :
    Real.log (gibbsDensity μ Φ₁ θ) - Real.log (gibbsDensity μ Φ₂ θ) =
      -(Φ₁ θ - Φ₂ θ + Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)) := by
  rw [log_gibbsDensity_eq hZ₁ θ, log_gibbsDensity_eq hZ₂ θ, Real.log_div hZ₁.ne' hZ₂.ne']; ring

private lemma sub_ae_const_iff_log_ratio_ae_zero {μ : Measure Θ}
    {Φ₁ Φ₂ : Θ → ℝ} (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂)) :
    (∃ c : ℝ, (fun θ ↦ Φ₁ θ - Φ₂ θ) =ᵐ[μ] fun _ ↦ c) ↔
      (fun θ ↦ Φ₁ θ - Φ₂ θ + Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)) =ᵐ[μ] 0 := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  constructor
  · rintro ⟨c, hc⟩
    have hZ_eq := gibbsPartition_sub_const_mul hc
    have hlog : Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂) = -c := by
      rw [hZ_eq, mul_div_cancel_right₀ _ hZ₂.ne', Real.log_exp]
    filter_upwards [hc] with θ hθ
    dsimp only [Pi.zero_apply] at hθ ⊢
    rw [hθ, hlog]; ring
  · intro h0
    refine ⟨-Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂), ?_⟩
    filter_upwards [h0] with θ hθ
    dsimp only [Pi.zero_apply] at hθ
    linarith

private lemma sqrt_gibbsDensity_le_max_inv {μ : Measure Θ} {Φ₁ Φ₂ : Θ → ℝ}
    (hZ₁ : 0 < gibbsPartition μ Φ₁) (hZ₂ : 0 < gibbsPartition μ Φ₂)
    {θ : Θ} (hθ₁ : 0 ≤ Φ₁ θ) (hθ₂ : 0 ≤ Φ₂ θ) :
    √(gibbsDensity μ Φ₁ θ) ⊔ √(gibbsDensity μ Φ₂ θ) ≤
      (√(gibbsPartition μ Φ₁) ⊓ √(gibbsPartition μ Φ₂))⁻¹ := by
  have hs1 : 0 < √(gibbsPartition μ Φ₁) := Real.sqrt_pos.mpr hZ₁
  have hs2 : 0 < √(gibbsPartition μ Φ₂) := Real.sqrt_pos.mpr hZ₂
  refine max_le ?_ ?_
  · rw [sqrt_gibbsDensity_eq hZ₁ θ]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr hs1.le)
      (Real.exp_le_one_iff.mpr (by linarith))).trans (inv_anti₀ (lt_min hs1 hs2) (min_le_left _ _))
  · rw [sqrt_gibbsDensity_eq hZ₂ θ]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr hs2.le)
      (Real.exp_le_one_iff.mpr (by linarith))).trans (inv_anti₀ (lt_min hs1 hs2) (min_le_right _ _))

private lemma exp_neg_half_lpNorm_le_sqrt_gibbsDensity {μ : Measure Θ} {Φ : Θ → ℝ}
    {θ : Θ} (hlo : Real.exp (-lpNorm Φ ∞ μ) / gibbsPartition μ Φ ≤ gibbsDensity μ Φ θ) :
    Real.exp (-(1 / 2 : ℝ) * lpNorm Φ ∞ μ) / √(gibbsPartition μ Φ) ≤ √(gibbsDensity μ Φ θ) := by
  have hr := Real.sqrt_le_sqrt hlo
  rwa [Real.sqrt_div (Real.exp_nonneg _), sqrt_exp_neg,
    show -lpNorm Φ ∞ μ / 2 = -(1 / 2 : ℝ) * lpNorm Φ ∞ μ by ring] at hr

private lemma pt_sqrt_gibbsDensity_bounds {μ : Measure Θ} {Φ₁ Φ₂ : Θ → ℝ}
    (hZ₁ : 0 < gibbsPartition μ Φ₁) (hZ₂ : 0 < gibbsPartition μ Φ₂) (θ : Θ) :
    (√(gibbsDensity μ Φ₁ θ) ⊓ √(gibbsDensity μ Φ₂ θ)) *
        (|Φ₁ θ - Φ₂ θ + Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)| / 2) ≤
      |√(gibbsDensity μ Φ₁ θ) - √(gibbsDensity μ Φ₂ θ)| ∧
    |√(gibbsDensity μ Φ₁ θ) - √(gibbsDensity μ Φ₂ θ)| ≤
      (√(gibbsDensity μ Φ₁ θ) ⊔ √(gibbsDensity μ Φ₂ θ)) *
        (|Φ₁ θ - Φ₂ θ + Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)| / 2) := by
  have hpt := abs_exp_sub_exp_ge_and_le (Real.log (gibbsDensity μ Φ₁ θ) / 2)
    (Real.log (gibbsDensity μ Φ₂ θ) / 2)
  rwa [exp_half_log_gibbsDensity hZ₁, exp_half_log_gibbsDensity hZ₂, ← sub_div,
    log_gibbsDensity_sub_eq hZ₁ hZ₂ θ, abs_div, abs_two, abs_neg] at hpt

private lemma pt_sqrt_gibbsDensity_strict {μ : Measure Θ} {Φ₁ Φ₂ : Θ → ℝ}
    (hZ₁ : 0 < gibbsPartition μ Φ₁) (hZ₂ : 0 < gibbsPartition μ Φ₂) {θ : Θ}
    (hg0 : Φ₁ θ - Φ₂ θ + Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂) ≠ 0) :
    (√(gibbsDensity μ Φ₁ θ) ⊓ √(gibbsDensity μ Φ₂ θ)) *
        (|Φ₁ θ - Φ₂ θ + Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)| / 2) <
      |√(gibbsDensity μ Φ₁ θ) - √(gibbsDensity μ Φ₂ θ)| ∧
    |√(gibbsDensity μ Φ₁ θ) - √(gibbsDensity μ Φ₂ θ)| <
      (√(gibbsDensity μ Φ₁ θ) ⊔ √(gibbsDensity μ Φ₂ θ)) *
        (|Φ₁ θ - Φ₂ θ + Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)| / 2) := by
  have hne : Real.log (gibbsDensity μ Φ₁ θ) / 2 ≠ Real.log (gibbsDensity μ Φ₂ θ) / 2 := by
    intro h
    have h1 : Real.log (gibbsDensity μ Φ₁ θ) - Real.log (gibbsDensity μ Φ₂ θ) = 0 := by linarith
    rw [log_gibbsDensity_sub_eq hZ₁ hZ₂ θ] at h1
    exact hg0 (by linarith)
  have hpt := abs_exp_sub_exp_lt_and_gt_of_ne hne
  rwa [exp_half_log_gibbsDensity hZ₁, exp_half_log_gibbsDensity hZ₂, ← sub_div,
    log_gibbsDensity_sub_eq hZ₁ hZ₂ θ, abs_div, abs_two, abs_neg] at hpt

/-- Upper bound for Hellinger distance under misfit perturbations via local Lipschitz continuity
of the exponential function. -/
theorem hellingerDist_gibbsPosterior_le_of_nonneg {μ : Measure Θ} [IsProbabilityMeasure μ]
    {Φ₁ Φ₂ : Θ → ℝ} (hΦ₁_2 : MemLp Φ₁ 2 μ) (hΦ₂_2 : MemLp Φ₂ 2 μ)
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hnn₁ : 0 ≤ᵐ[μ] Φ₁) (hnn₂ : 0 ≤ᵐ[μ] Φ₂) :
    hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ≤
      (1 / 2 : ℝ) * (√(gibbsPartition μ Φ₁) ⊓ √(gibbsPartition μ Φ₂))⁻¹ *
        lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ + Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂))
          2 μ := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  set C := (1 / 2 : ℝ) * (√(gibbsPartition μ Φ₁) ⊓ √(gibbsPartition μ Φ₂))⁻¹
  let g : Θ → ℝ := fun θ ↦ Φ₁ θ - Φ₂ θ + Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)
  have hg_mem : MemLp g 2 μ := (hΦ₁_2.sub hΦ₂_2).add (memLp_const _)
  have hC_nn : 0 ≤ C := by positivity
  rw [hellingerDist_gibbsPosterior_eq_lpNorm hΦ₁_prob hΦ₂_prob, ← abs_of_nonneg hC_nn,
    ← lpNorm_two_const_mul C g]
  refine lpNorm_two_mono_ae (memLp_sqrt_gibbsDensity_sub hΦ₁_prob hΦ₂_prob) (hg_mem.const_mul C) ?_
  filter_upwards [hnn₁, hnn₂] with θ hθ₁ hθ₂
  calc |√(gibbsDensity μ Φ₁ θ) - √(gibbsDensity μ Φ₂ θ)|
      ≤ (√(gibbsDensity μ Φ₁ θ) ⊔ √(gibbsDensity μ Φ₂ θ)) * (|g θ| / 2) :=
        (pt_sqrt_gibbsDensity_bounds hZ₁ hZ₂ θ).2
    _ ≤ (√(gibbsPartition μ Φ₁) ⊓ √(gibbsPartition μ Φ₂))⁻¹ * (|g θ| / 2) :=
        mul_le_mul_of_nonneg_right (sqrt_gibbsDensity_le_max_inv hZ₁ hZ₂ hθ₁ hθ₂) (by positivity)
    _ = |C * g θ| := by rw [abs_mul, abs_of_nonneg hC_nn]; dsimp [C]; ring

/-- Equality characterization in `hellingerDist_gibbsPosterior_le_of_nonneg`. -/
theorem hellingerDist_gibbsPosterior_eq_upper_iff_of_nonneg {μ : Measure Θ}
    [IsProbabilityMeasure μ] {Φ₁ Φ₂ : Θ → ℝ} (hΦ₁_2 : MemLp Φ₁ 2 μ) (hΦ₂_2 : MemLp Φ₂ 2 μ)
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hnn₁ : 0 ≤ᵐ[μ] Φ₁) (hnn₂ : 0 ≤ᵐ[μ] Φ₂) :
    hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) =
        (1 / 2 : ℝ) * (√(gibbsPartition μ Φ₁) ⊓ √(gibbsPartition μ Φ₂))⁻¹ *
          lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ + Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂))
            2 μ ↔
      ∃ c : ℝ, (fun θ ↦ Φ₁ θ - Φ₂ θ) =ᵐ[μ] fun _ ↦ c := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  set C := (1 / 2 : ℝ) * (√(gibbsPartition μ Φ₁) ⊓ √(gibbsPartition μ Φ₂))⁻¹
  let g : Θ → ℝ := fun θ ↦ Φ₁ θ - Φ₂ θ + Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)
  have hg_mem : MemLp g 2 μ := (hΦ₁_2.sub hΦ₂_2).add (memLp_const _)
  have hC_nn : 0 ≤ C := by positivity
  constructor
  · intro heq
    by_contra hnot
    have hnot0 : ¬ g =ᵐ[μ] 0 :=
      mt (sub_ae_const_iff_log_ratio_ae_zero hΦ₁_prob hΦ₂_prob).mpr hnot
    let lhsFn : Θ → ℝ := fun θ ↦ √(gibbsDensity μ Φ₁ θ) - √(gibbsDensity μ Φ₂ θ)
    have hle_ae : ∀ᵐ θ ∂μ, |lhsFn θ| ≤ |C * g θ| := by
      filter_upwards [hnn₁, hnn₂] with θ hθ₁ hθ₂
      calc |lhsFn θ| ≤ (√(gibbsDensity μ Φ₁ θ) ⊔ √(gibbsDensity μ Φ₂ θ)) * (|g θ| / 2) :=
            (pt_sqrt_gibbsDensity_bounds hZ₁ hZ₂ θ).2
        _ ≤ (√(gibbsPartition μ Φ₁) ⊓ √(gibbsPartition μ Φ₂))⁻¹ * (|g θ| / 2) :=
            mul_le_mul_of_nonneg_right
              (sqrt_gibbsDensity_le_max_inv hZ₁ hZ₂ hθ₁ hθ₂) (by positivity)
        _ = |C * g θ| := by rw [abs_mul, abs_of_nonneg hC_nn]; dsimp [C]; ring
    have hlt_set : 0 < μ {θ | |lhsFn θ| < |C * g θ|} := by
      refine pos_measure_of_ae_imp hnot0 (hnn₁.and hnn₂) ?_
      filter_upwards with θ hg0 ⟨hθ₁, hθ₂⟩
      calc |lhsFn θ| < (√(gibbsDensity μ Φ₁ θ) ⊔ √(gibbsDensity μ Φ₂ θ)) * (|g θ| / 2) :=
            (pt_sqrt_gibbsDensity_strict hZ₁ hZ₂ hg0).2
        _ ≤ (√(gibbsPartition μ Φ₁) ⊓ √(gibbsPartition μ Φ₂))⁻¹ * (|g θ| / 2) :=
            mul_le_mul_of_nonneg_right
              (sqrt_gibbsDensity_le_max_inv hZ₁ hZ₂ hθ₁ hθ₂) (by positivity)
        _ = |C * g θ| := by rw [abs_mul, abs_of_nonneg hC_nn]; dsimp [C]; ring
    have hlt := lpNorm_two_lt_of_ae_abs_le_of_lt (memLp_sqrt_gibbsDensity_sub hΦ₁_prob hΦ₂_prob)
      (hg_mem.const_mul C) hle_ae hlt_set
    rw [hellingerDist_gibbsPosterior_eq_lpNorm hΦ₁_prob hΦ₂_prob] at heq
    change _ = C * lpNorm g 2 μ at heq
    rw [← abs_of_nonneg hC_nn, ← lpNorm_two_const_mul C g] at heq
    exact hlt.ne heq
  · intro hc
    have hrhs : C * lpNorm g 2 μ = 0 := by
      rw [(lpNorm_eq_zero hg_mem (by norm_num)).mpr
        ((sub_ae_const_iff_log_ratio_ae_zero hΦ₁_prob hΦ₂_prob).mp hc), mul_zero]
    rw [hellingerDist_eq_zero_iff.mpr (gibbsPosterior_eq_of_sub_const hΦ₂_prob hc.choose_spec),
      hrhs]

/-- Lower bound for Hellinger distance under misfit perturbations via local Lipschitz continuity
of the exponential function. -/
theorem hellingerDist_gibbsPosterior_ge_of_memLp_top {μ : Measure Θ} [IsProbabilityMeasure μ]
    {Φ₁ Φ₂ : Θ → ℝ} (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hΦ₁_inf : MemLp Φ₁ ∞ μ) (hΦ₂_inf : MemLp Φ₂ ∞ μ) :
    (1 / 2 : ℝ) * (Real.exp (-(1 / 2 : ℝ) * lpNorm Φ₁ ∞ μ) / √(gibbsPartition μ Φ₁) ⊓
        Real.exp (-(1 / 2 : ℝ) * lpNorm Φ₂ ∞ μ) / √(gibbsPartition μ Φ₂)) *
        lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ + Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂))
          2 μ ≤
      hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  set C := (1 / 2 : ℝ) * (Real.exp (-(1 / 2 : ℝ) * lpNorm Φ₁ ∞ μ) / √(gibbsPartition μ Φ₁) ⊓
    Real.exp (-(1 / 2 : ℝ) * lpNorm Φ₂ ∞ μ) / √(gibbsPartition μ Φ₂))
  let g : Θ → ℝ := fun θ ↦ Φ₁ θ - Φ₂ θ + Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)
  have hg_mem : MemLp g 2 μ :=
    ((hΦ₁_inf.mono_exponent le_top).sub (hΦ₂_inf.mono_exponent le_top)).add (memLp_const _)
  have hC_nn : 0 ≤ C := by positivity
  rw [hellingerDist_gibbsPosterior_eq_lpNorm hΦ₁_prob hΦ₂_prob, ← abs_of_nonneg hC_nn,
    ← lpNorm_two_const_mul C g]
  refine lpNorm_two_mono_ae (hg_mem.const_mul C) (memLp_sqrt_gibbsDensity_sub hΦ₁_prob hΦ₂_prob) ?_
  filter_upwards [gibbsDensity_mem_bounds_of_memLp_top hZ₁ hΦ₁_inf,
    gibbsDensity_mem_bounds_of_memLp_top hZ₂ hΦ₂_inf] with θ h1 h2
  have hmin := min_le_min (exp_neg_half_lpNorm_le_sqrt_gibbsDensity h1.1)
    (exp_neg_half_lpNorm_le_sqrt_gibbsDensity h2.1)
  calc |C * g θ|
      = (Real.exp (-(1 / 2 : ℝ) * lpNorm Φ₁ ∞ μ) / √(gibbsPartition μ Φ₁) ⊓
          Real.exp (-(1 / 2 : ℝ) * lpNorm Φ₂ ∞ μ) / √(gibbsPartition μ Φ₂)) * (|g θ| / 2) := by
        rw [abs_mul, abs_of_nonneg hC_nn]; dsimp [C]; ring
    _ ≤ (√(gibbsDensity μ Φ₁ θ) ⊓ √(gibbsDensity μ Φ₂ θ)) * (|g θ| / 2) :=
        mul_le_mul_of_nonneg_right hmin (by positivity)
    _ ≤ |√(gibbsDensity μ Φ₁ θ) - √(gibbsDensity μ Φ₂ θ)| :=
        (pt_sqrt_gibbsDensity_bounds hZ₁ hZ₂ θ).1

/-- Equality characterization in `hellingerDist_gibbsPosterior_ge_of_memLp_top`. -/
theorem hellingerDist_gibbsPosterior_eq_lower_iff_of_memLp_top {μ : Measure Θ}
    [IsProbabilityMeasure μ] {Φ₁ Φ₂ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hΦ₁_inf : MemLp Φ₁ ∞ μ) (hΦ₂_inf : MemLp Φ₂ ∞ μ) :
    (1 / 2 : ℝ) * (Real.exp (-(1 / 2 : ℝ) * lpNorm Φ₁ ∞ μ) / √(gibbsPartition μ Φ₁) ⊓
        Real.exp (-(1 / 2 : ℝ) * lpNorm Φ₂ ∞ μ) / √(gibbsPartition μ Φ₂)) *
        lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ + Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂))
          2 μ =
        hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ↔
      ∃ c : ℝ, (fun θ ↦ Φ₁ θ - Φ₂ θ) =ᵐ[μ] fun _ ↦ c := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  set C := (1 / 2 : ℝ) * (Real.exp (-(1 / 2 : ℝ) * lpNorm Φ₁ ∞ μ) / √(gibbsPartition μ Φ₁) ⊓
    Real.exp (-(1 / 2 : ℝ) * lpNorm Φ₂ ∞ μ) / √(gibbsPartition μ Φ₂))
  let g : Θ → ℝ := fun θ ↦ Φ₁ θ - Φ₂ θ + Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂)
  have hg_mem : MemLp g 2 μ :=
    ((hΦ₁_inf.mono_exponent le_top).sub (hΦ₂_inf.mono_exponent le_top)).add (memLp_const _)
  have hC_nn : 0 ≤ C := by positivity
  constructor
  · intro heq
    by_contra hnot
    have hnot0 : ¬ g =ᵐ[μ] 0 :=
      mt (sub_ae_const_iff_log_ratio_ae_zero hΦ₁_prob hΦ₂_prob).mpr hnot
    let rhsFn : Θ → ℝ := fun θ ↦ √(gibbsDensity μ Φ₁ θ) - √(gibbsDensity μ Φ₂ θ)
    have hbd1 := gibbsDensity_mem_bounds_of_memLp_top hZ₁ hΦ₁_inf
    have hbd2 := gibbsDensity_mem_bounds_of_memLp_top hZ₂ hΦ₂_inf
    have hC_step (θ : Θ) (h1 : Real.exp (-lpNorm Φ₁ ∞ μ) / gibbsPartition μ Φ₁ ≤
        gibbsDensity μ Φ₁ θ)
        (h2 : Real.exp (-lpNorm Φ₂ ∞ μ) / gibbsPartition μ Φ₂ ≤ gibbsDensity μ Φ₂ θ) :
        |C * g θ| ≤ (√(gibbsDensity μ Φ₁ θ) ⊓ √(gibbsDensity μ Φ₂ θ)) * (|g θ| / 2) := by
      have hmin := min_le_min (exp_neg_half_lpNorm_le_sqrt_gibbsDensity h1)
        (exp_neg_half_lpNorm_le_sqrt_gibbsDensity h2)
      calc |C * g θ|
          = (Real.exp (-(1 / 2 : ℝ) * lpNorm Φ₁ ∞ μ) / √(gibbsPartition μ Φ₁) ⊓
              Real.exp (-(1 / 2 : ℝ) * lpNorm Φ₂ ∞ μ) / √(gibbsPartition μ Φ₂)) *
              (|g θ| / 2) := by rw [abs_mul, abs_of_nonneg hC_nn]; dsimp [C]; ring
        _ ≤ (√(gibbsDensity μ Φ₁ θ) ⊓ √(gibbsDensity μ Φ₂ θ)) * (|g θ| / 2) :=
            mul_le_mul_of_nonneg_right hmin (by positivity)
    have hle_ae : ∀ᵐ θ ∂μ, |C * g θ| ≤ |rhsFn θ| := by
      filter_upwards [hbd1, hbd2] with θ h1 h2
      exact (hC_step θ h1.1 h2.1).trans (pt_sqrt_gibbsDensity_bounds hZ₁ hZ₂ θ).1
    have hlt_set : 0 < μ {θ | |C * g θ| < |rhsFn θ|} := by
      refine pos_measure_of_ae_imp hnot0 (hbd1.and hbd2) ?_
      filter_upwards with θ hg0 ⟨h1, h2⟩
      exact (hC_step θ h1.1 h2.1).trans_lt (pt_sqrt_gibbsDensity_strict hZ₁ hZ₂ hg0).1
    have hlt := lpNorm_two_lt_of_ae_abs_le_of_lt (hg_mem.const_mul C)
      (memLp_sqrt_gibbsDensity_sub hΦ₁_prob hΦ₂_prob) hle_ae hlt_set
    rw [hellingerDist_gibbsPosterior_eq_lpNorm hΦ₁_prob hΦ₂_prob] at heq
    change C * lpNorm g 2 μ = _ at heq
    rw [← abs_of_nonneg hC_nn, ← lpNorm_two_const_mul C g] at heq
    exact hlt.ne heq
  · intro hc
    have hlhs : C * lpNorm g 2 μ = 0 := by
      rw [(lpNorm_eq_zero hg_mem (by norm_num)).mpr
        ((sub_ae_const_iff_log_ratio_ae_zero hΦ₁_prob hΦ₂_prob).mp hc), mul_zero]
    rw [hlhs,
      hellingerDist_eq_zero_iff.mpr (gibbsPosterior_eq_of_sub_const hΦ₂_prob hc.choose_spec)]

/-- Local bi-Lipschitz equivalence for the misfit-to-posterior map on any evidence level set
`{Φ | gibbsPartition μ Φ = c}` for nonnegative `L^∞` misfits. -/
theorem hellingerDist_gibbsPosterior_level_set_biLipschitz {μ : Measure Θ} [IsProbabilityMeasure μ]
    {Φ₁ Φ₂ : Θ → ℝ} (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hΦ₁_inf : MemLp Φ₁ ∞ μ) (hΦ₂_inf : MemLp Φ₂ ∞ μ)
    (hnn₁ : 0 ≤ᵐ[μ] Φ₁) (hnn₂ : 0 ≤ᵐ[μ] Φ₂)
    (hZ : gibbsPartition μ Φ₁ = gibbsPartition μ Φ₂) :
    (Real.exp (-(1 / 2 : ℝ) * lpNorm Φ₁ ∞ μ) ⊓ Real.exp (-(1 / 2 : ℝ) * lpNorm Φ₂ ∞ μ)) /
        √(gibbsPartition μ Φ₁) * lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 2 μ ≤
        2 * hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ∧
      2 * hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ≤
        (√(gibbsPartition μ Φ₁))⁻¹ * lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 2 μ := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hlog : Real.log (gibbsPartition μ Φ₁ / gibbsPartition μ Φ₂) = 0 := by
    rw [hZ, div_self (by rw [← hZ]; exact hZ₁.ne'), Real.log_one]
  have hlo := hellingerDist_gibbsPosterior_ge_of_memLp_top hΦ₁_prob hΦ₂_prob hΦ₁_inf hΦ₂_inf
  have hup := hellingerDist_gibbsPosterior_le_of_nonneg (hΦ₁_inf.mono_exponent le_top)
    (hΦ₂_inf.mono_exponent le_top) hΦ₁_prob hΦ₂_prob hnn₁ hnn₂
  simp only [hlog, add_zero] at hlo hup
  rw [← hZ, min_self] at hup
  rw [← hZ, min_div_div_right (Real.sqrt_nonneg _)] at hlo
  constructor <;> linarith

end MisfitLipschitz

/-! ### Misfit perturbations via triangle inequality -/

section MisfitTriangle

variable {Θ : Type*} [MeasurableSpace Θ]

private lemma lpNorm_unit_sqrt_gibbsDensity {μ : Measure Θ} {Φ : Θ → ℝ}
    (hprob : IsProbabilityMeasure (gibbsPosterior μ Φ)) :
    lpNorm (fun θ ↦ (√(gibbsPartition μ Φ))⁻¹ * Real.exp (-Φ θ / 2)) 2 μ = 1 := by
  have hZ := gibbsPartition_pos_of_isProbabilityMeasure hprob
  rw [lpNorm_two_eq_sqrt_integral_sq ((ae_memLp_exp_neg_half hprob).const_mul _)]
  have heq : (fun θ ↦ ((√(gibbsPartition μ Φ))⁻¹ * Real.exp (-Φ θ / 2)) ^ 2) =
      fun θ ↦ (gibbsPartition μ Φ)⁻¹ * Real.exp (-Φ θ / 2) ^ 2 := by
    ext θ; rw [mul_pow, inv_pow, Real.sq_sqrt hZ.le]
  rw [heq, integral_const_mul, integral_exp_neg_half_sq, inv_mul_cancel₀ hZ.ne', Real.sqrt_one]

private lemma hellingerDist_gibbsPosterior_le_single {μ : Measure Θ} [IsProbabilityMeasure μ]
    {Φ₁ Φ₂ : Θ → ℝ} (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂)) :
    hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ≤
      (√(gibbsPartition μ Φ₁))⁻¹ *
        (lpNorm (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ +
          |√(gibbsPartition μ Φ₂) - √(gibbsPartition μ Φ₁)|) := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  have hg1 := ae_memLp_exp_neg_half hΦ₁_prob
  have hg2 := ae_memLp_exp_neg_half hΦ₂_prob
  let u : Θ → ℝ :=
    fun θ ↦ (√(gibbsPartition μ Φ₁))⁻¹ * (Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2))
  let v : Θ → ℝ := fun θ ↦ ((√(gibbsPartition μ Φ₂) - √(gibbsPartition μ Φ₁)) /
    √(gibbsPartition μ Φ₁)) * ((√(gibbsPartition μ Φ₂))⁻¹ * Real.exp (-Φ₂ θ / 2))
  have hu_mem : MemLp u 2 μ := (hg1.sub hg2).const_mul _
  have h_decomp : (fun θ ↦ √(gibbsDensity μ Φ₁ θ) - √(gibbsDensity μ Φ₂ θ)) =
      fun θ ↦ u θ + v θ := by
    ext θ
    simp only [u, v, sqrt_gibbsDensity_eq hZ₁, sqrt_gibbsDensity_eq hZ₂]
    have hs1 : √(gibbsPartition μ Φ₁) ≠ 0 := (Real.sqrt_pos.mpr hZ₁).ne'
    have hs2 : √(gibbsPartition μ Φ₂) ≠ 0 := (Real.sqrt_pos.mpr hZ₂).ne'
    field_simp [hs1, hs2]; ring
  rw [hellingerDist_gibbsPosterior_eq_lpNorm hΦ₁_prob hΦ₂_prob, h_decomp]
  refine (lpNorm_two_add_le hu_mem).trans_eq ?_
  rw [lpNorm_two_const_mul (√(gibbsPartition μ Φ₁))⁻¹,
    lpNorm_two_const_mul ((√(gibbsPartition μ Φ₂) - √(gibbsPartition μ Φ₁)) /
      √(gibbsPartition μ Φ₁)),
    lpNorm_unit_sqrt_gibbsDensity hΦ₂_prob, mul_one, abs_div,
    abs_of_pos (Real.sqrt_pos.mpr hZ₁), abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hZ₁))]
  ring

/-- Triangle-inequality upper bound for Hellinger distance under misfit perturbations. -/
theorem hellingerDist_gibbsPosterior_le_triangle {μ : Measure Θ} [IsProbabilityMeasure μ]
    {Φ₁ Φ₂ : Θ → ℝ} (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂)) :
    hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ≤
      (√(gibbsPartition μ Φ₁) ⊔ √(gibbsPartition μ Φ₂))⁻¹ *
        (lpNorm (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ +
          |√(gibbsPartition μ Φ₂) - √(gibbsPartition μ Φ₁)|) := by
  have h1 := hellingerDist_gibbsPosterior_le_single hΦ₁_prob hΦ₂_prob
  have h2 := hellingerDist_gibbsPosterior_le_single hΦ₂_prob hΦ₁_prob
  rw [hellingerDist_comm, lpNorm_two_sub_comm (fun θ ↦ Real.exp (-Φ₂ θ / 2)) _,
    abs_sub_comm (√(gibbsPartition μ Φ₁)) _] at h2
  rcases le_total (√(gibbsPartition μ Φ₁)) (√(gibbsPartition μ Φ₂)) with hle | hge
  · rwa [max_eq_right hle]
  · rwa [max_eq_left hge]

private lemma hellingerDist_triangle_eq_strict_false {μ : Measure Θ} [IsFiniteMeasure μ]
    {Ψ₁ Ψ₂ : Θ → ℝ} (hΨ₁ : IsProbabilityMeasure (gibbsPosterior μ Ψ₁))
    (hΨ₂ : IsProbabilityMeasure (gibbsPosterior μ Ψ₂))
    (hlt : gibbsPartition μ Ψ₁ < gibbsPartition μ Ψ₂)
    (heq' : hellingerDist (gibbsPosterior μ Ψ₁) (gibbsPosterior μ Ψ₂) =
      (√(gibbsPartition μ Ψ₂))⁻¹ *
        (lpNorm (fun θ ↦ Real.exp (-Ψ₁ θ / 2) - Real.exp (-Ψ₂ θ / 2)) 2 μ +
          |√(gibbsPartition μ Ψ₂) - √(gibbsPartition μ Ψ₁)|)) : False := by
  have hp1 := gibbsPartition_pos_of_isProbabilityMeasure hΨ₁
  have hp2 := gibbsPartition_pos_of_isProbabilityMeasure hΨ₂
  have hk1 := ae_memLp_exp_neg_half hΨ₁
  have hk2 := ae_memLp_exp_neg_half hΨ₂
  let u : Θ → ℝ :=
    fun θ ↦ (√(gibbsPartition μ Ψ₂))⁻¹ * (Real.exp (-Ψ₁ θ / 2) - Real.exp (-Ψ₂ θ / 2))
  let v : Θ → ℝ := fun θ ↦ ((√(gibbsPartition μ Ψ₂) - √(gibbsPartition μ Ψ₁)) /
    √(gibbsPartition μ Ψ₂)) * ((√(gibbsPartition μ Ψ₁))⁻¹ * Real.exp (-Ψ₁ θ / 2))
  have hu_mem : MemLp u 2 μ := (hk1.sub hk2).const_mul _
  have hv_mem : MemLp v 2 μ := (hk1.const_mul _).const_mul _
  have huv : MemLp (fun θ ↦ u θ + v θ) 2 μ := hu_mem.add hv_mem
  have h_decomp : (fun θ ↦ √(gibbsDensity μ Ψ₁ θ) - √(gibbsDensity μ Ψ₂ θ)) =
      fun θ ↦ u θ + v θ := by
    ext θ
    simp only [u, v, sqrt_gibbsDensity_eq hp1, sqrt_gibbsDensity_eq hp2]
    have hs1 : √(gibbsPartition μ Ψ₁) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
    have hs2 : √(gibbsPartition μ Ψ₂) ≠ 0 := (Real.sqrt_pos.mpr hp2).ne'
    field_simp [hs1, hs2]; ring
  have hsqrt_lt : √(gibbsPartition μ Ψ₁) < √(gibbsPartition μ Ψ₂) := Real.sqrt_lt_sqrt hp1.le hlt
  have hnorm_v : lpNorm v 2 μ =
      (√(gibbsPartition μ Ψ₂) - √(gibbsPartition μ Ψ₁)) / √(gibbsPartition μ Ψ₂) := by
    dsimp [v]
    rw [lpNorm_two_const_mul, lpNorm_unit_sqrt_gibbsDensity hΨ₁, mul_one,
      abs_of_pos (div_pos (sub_pos.mpr hsqrt_lt) (Real.sqrt_pos.mpr hp2))]
  have hnorm_u : lpNorm u 2 μ = (√(gibbsPartition μ Ψ₂))⁻¹ *
      lpNorm (fun θ ↦ Real.exp (-Ψ₁ θ / 2) - Real.exp (-Ψ₂ θ / 2)) 2 μ := by
    dsimp [u]; rw [lpNorm_two_const_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hp2))]
  have hsum_norm : lpNorm (fun θ ↦ u θ + v θ) 2 μ = lpNorm u 2 μ + lpNorm v 2 μ := by
    rw [← h_decomp, ← hellingerDist_gibbsPosterior_eq_lpNorm hΨ₁ hΨ₂, heq', hnorm_u, hnorm_v,
      abs_of_pos (sub_pos.mpr hsqrt_lt), mul_add, div_eq_inv_mul]
  have hsq_eq : lpNorm (fun θ ↦ u θ + v θ) 2 μ ^ 2 = (lpNorm u 2 μ + lpNorm v 2 μ) ^ 2 :=
    congrArg (· ^ 2) hsum_norm
  rw [lpNorm_two_sq_eq_integral_sq huv,
    show (fun θ ↦ (u θ + v θ) ^ 2) = fun θ ↦ (u θ + 1 * v θ) ^ 2 from funext fun _ ↦ by ring,
    integral_sq_add_sub_two_mul hu_mem hv_mem 1, one_pow, one_mul, mul_one,
    ← lpNorm_two_sq_eq_integral_sq hu_mem, ← lpNorm_two_sq_eq_integral_sq hv_mem, add_sq]
    at hsq_eq
  have hcs : ∫ θ, u θ * v θ ∂μ = √(∫ θ, u θ ^ 2 ∂μ) * √(∫ θ, v θ ^ 2 ∂μ) := by
    rw [← lpNorm_two_eq_sqrt_integral_sq hu_mem, ← lpNorm_two_eq_sqrt_integral_sq hv_mem]; linarith
  have hae := (integral_mul_eq_sqrt_mul_sqrt_iff hu_mem hv_mem).mp hcs
  have hprop : ∃ c : ℝ, (fun θ ↦ Real.exp (-Ψ₂ θ / 2)) =ᵐ[μ] fun θ ↦ c * Real.exp (-Ψ₁ θ / 2) := by
    refine ⟨1 - √(gibbsPartition μ Ψ₂) * lpNorm u 2 μ / √(gibbsPartition μ Ψ₁), ?_⟩
    filter_upwards [hae] with θ hθ
    have h1 : lpNorm v 2 μ * u θ = lpNorm u 2 μ * v θ := by
      simpa [← lpNorm_two_eq_sqrt_integral_sq hu_mem, ← lpNorm_two_eq_sqrt_integral_sq hv_mem]
        using hθ
    have hv_pos : 0 < (√(gibbsPartition μ Ψ₂) - √(gibbsPartition μ Ψ₁)) /
        √(gibbsPartition μ Ψ₂) := div_pos (sub_pos.mpr hsqrt_lt) (Real.sqrt_pos.mpr hp2)
    dsimp [u, v] at h1; rw [hnorm_v] at h1
    have h2 : (√(gibbsPartition μ Ψ₂))⁻¹ * (Real.exp (-Ψ₁ θ / 2) - Real.exp (-Ψ₂ θ / 2)) =
        lpNorm u 2 μ * ((√(gibbsPartition μ Ψ₁))⁻¹ * Real.exp (-Ψ₁ θ / 2)) :=
      mul_left_cancel₀ hv_pos.ne' (by linarith)
    have hs2 : √(gibbsPartition μ Ψ₂) ≠ 0 := (Real.sqrt_pos.mpr hp2).ne'
    have hs1 : √(gibbsPartition μ Ψ₁) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
    field_simp [hs1, hs2] at h2 ⊢; linarith
  rcases hprop with ⟨c, hc⟩
  have hZ2_eq : gibbsPartition μ Ψ₂ = c ^ 2 * gibbsPartition μ Ψ₁ := by
    rw [← integral_exp_neg_half_sq (Φ := Ψ₂), ← integral_exp_neg_half_sq (Φ := Ψ₁),
      ← integral_const_mul]
    exact integral_congr_ae (hc.mono fun θ hθ ↦ by dsimp only at hθ ⊢; rw [hθ]; ring)
  have hc_pos : 0 < c := by
    rcases le_or_gt c 0 with hc_le | hc_pos
    · have hfalse : (fun θ ↦ Real.exp (-Ψ₁ θ / 2) ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        hc.mono fun θ hθ ↦ by
          dsimp only at hθ
          linarith [Real.exp_pos (-Ψ₂ θ / 2),
            mul_nonpos_of_nonpos_of_nonneg hc_le (Real.exp_pos (-Ψ₁ θ / 2)).le]
      exact absurd (by
        rw [← integral_exp_neg_half_sq (Φ := Ψ₁), integral_congr_ae hfalse, integral_zero]) hp1.ne'
    · exact hc_pos
  have hsqrt_c : √(gibbsPartition μ Ψ₂) = c * √(gibbsPartition μ Ψ₁) := by
    rw [hZ2_eq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le]
  have hdH0 : hellingerDist (gibbsPosterior μ Ψ₁) (gibbsPosterior μ Ψ₂) = 0 := by
    rw [hellingerDist_gibbsPosterior_eq_lpNorm hΨ₁ hΨ₂,
      lpNorm_eq_zero (memLp_sqrt_gibbsDensity_sub hΨ₁ hΨ₂) (by norm_num)]
    filter_upwards [hc] with θ hθ
    simp only [Pi.zero_apply, sqrt_gibbsDensity_eq hp1, sqrt_gibbsDensity_eq hp2, hθ, hsqrt_c]
    field_simp [hc_pos.ne', (Real.sqrt_pos.mpr hp1).ne']; ring
  rw [hdH0] at heq'
  have hrhs_pos : 0 < (√(gibbsPartition μ Ψ₂))⁻¹ *
      (lpNorm (fun θ ↦ Real.exp (-Ψ₁ θ / 2) - Real.exp (-Ψ₂ θ / 2)) 2 μ +
        |√(gibbsPartition μ Ψ₂) - √(gibbsPartition μ Ψ₁)|) :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hp2))
      (add_pos_of_nonneg_of_pos lpNorm_nonneg (abs_pos.mpr (sub_ne_zero.mpr hsqrt_lt.ne')))
  exact hrhs_pos.ne heq'

/-- Equality holds in `hellingerDist_gibbsPosterior_le_triangle` if and only if
`gibbsPartition μ Φ₁ = gibbsPartition μ Φ₂`. -/
theorem hellingerDist_gibbsPosterior_eq_triangle_iff {μ : Measure Θ} [IsProbabilityMeasure μ]
    {Φ₁ Φ₂ : Θ → ℝ} (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂)) :
    hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) =
        (√(gibbsPartition μ Φ₁) ⊔ √(gibbsPartition μ Φ₂))⁻¹ *
          (lpNorm (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ +
            |√(gibbsPartition μ Φ₂) - √(gibbsPartition μ Φ₁)|) ↔
      gibbsPartition μ Φ₁ = gibbsPartition μ Φ₂ := by
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right (Real.sqrt_le_sqrt hlt.le)] at heq
      exact hellingerDist_triangle_eq_strict_false hΦ₁_prob hΦ₂_prob hlt heq
    · rw [max_eq_left (Real.sqrt_le_sqrt hgt.le), hellingerDist_comm,
        lpNorm_two_sub_comm (fun θ ↦ Real.exp (-Φ₁ θ / 2)) _,
        abs_sub_comm (√(gibbsPartition μ Φ₂)) _] at heq
      exact hellingerDist_triangle_eq_strict_false hΦ₂_prob hΦ₁_prob hgt heq
  · intro hZeq
    rw [hZeq, sub_self, abs_zero, add_zero, max_self,
      hellingerDist_gibbsPosterior_eq_lpNorm hΦ₁_prob hΦ₂_prob,
      ← abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (gibbsPartition μ Φ₂))),
      ← lpNorm_two_const_mul]
    congr 1; ext θ
    rw [sqrt_gibbsDensity_eq (hZeq ▸ hZ₂) θ, sqrt_gibbsDensity_eq hZ₂ θ, hZeq]; ring

private lemma lpNorm_exp_neg_half_sub_sq {μ : Measure Θ} {Φ₁ Φ₂ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂)) :
    lpNorm (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ ^ 2 =
      gibbsPartition μ Φ₁ + gibbsPartition μ Φ₂ -
        2 * ∫ θ, Real.exp (-Φ₁ θ / 2) * Real.exp (-Φ₂ θ / 2) ∂μ := by
  have hg1 := ae_memLp_exp_neg_half hΦ₁_prob
  have hg2 := ae_memLp_exp_neg_half hΦ₂_prob
  have hdiff : MemLp (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ := hg1.sub hg2
  rw [lpNorm_two_sq_eq_integral_sq hdiff,
    show (fun θ ↦ (Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) ^ 2) =
      fun θ ↦ (Real.exp (-Φ₁ θ / 2) + (-1) * Real.exp (-Φ₂ θ / 2)) ^ 2 from
        funext fun _ ↦ by ring,
    integral_sq_add_sub_two_mul hg1 hg2 (-1), integral_exp_neg_half_sq, integral_exp_neg_half_sq]
  ring

/-- Cauchy–Schwarz bound on `|√Z_{Φ₂, μ} - √Z_{Φ₁, μ}|` by
`‖exp (-Φ₁ / 2) - exp (-Φ₂ / 2)‖_{L²_μ}`. -/
theorem abs_sqrt_gibbsPartition_sub_le_lpNorm_exp_neg_half {μ : Measure Θ}
    {Φ₁ Φ₂ : Θ → ℝ} (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂)) :
    |√(gibbsPartition μ Φ₂) - √(gibbsPartition μ Φ₁)| ≤
      lpNorm (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (ae_memLp_exp_neg_half hΦ₁_prob) (ae_memLp_exp_neg_half hΦ₂_prob)
  rw [integral_exp_neg_half_sq, integral_exp_neg_half_sq] at hcs
  have hmul : ∫ θ, Real.exp (-Φ₁ θ / 2) * Real.exp (-Φ₂ θ / 2) ∂μ ≤
      √(gibbsPartition μ Φ₁) * √(gibbsPartition μ Φ₂) := by
    rw [← Real.sqrt_mul hZ₁.le]; exact Real.le_sqrt_of_sq_le hcs
  have hsq : |√(gibbsPartition μ Φ₂) - √(gibbsPartition μ Φ₁)| ^ 2 ≤
      lpNorm (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ ^ 2 := by
    rw [sq_abs, lpNorm_exp_neg_half_sub_sq hΦ₁_prob hΦ₂_prob, sub_sq,
      Real.sq_sqrt hZ₂.le, Real.sq_sqrt hZ₁.le]
    linarith
  exact le_of_sq_le_sq hsq lpNorm_nonneg

/-- Equality holds in `abs_sqrt_gibbsPartition_sub_le_lpNorm_exp_neg_half` if and only if
`Φ₁ - Φ₂` is `μ`-almost everywhere constant. -/
theorem abs_sqrt_gibbsPartition_sub_eq_lpNorm_iff {μ : Measure Θ}
    {Φ₁ Φ₂ : Θ → ℝ} (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂)) :
    |√(gibbsPartition μ Φ₂) - √(gibbsPartition μ Φ₁)| =
        lpNorm (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ ↔
      ∃ c : ℝ, (fun θ ↦ Φ₁ θ - Φ₂ θ) =ᵐ[μ] fun _ ↦ c := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  have hg1 := ae_memLp_exp_neg_half hΦ₁_prob
  have hg2 := ae_memLp_exp_neg_half hΦ₂_prob
  have hsq_iff : |√(gibbsPartition μ Φ₂) - √(gibbsPartition μ Φ₁)| =
        lpNorm (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ ↔
      ∫ θ, Real.exp (-Φ₁ θ / 2) * Real.exp (-Φ₂ θ / 2) ∂μ =
        √(∫ θ, Real.exp (-Φ₁ θ / 2) ^ 2 ∂μ) * √(∫ θ, Real.exp (-Φ₂ θ / 2) ^ 2 ∂μ) := by
    rw [← sq_eq_sq₀ (abs_nonneg _) lpNorm_nonneg, sq_abs,
      lpNorm_exp_neg_half_sub_sq hΦ₁_prob hΦ₂_prob, integral_exp_neg_half_sq,
      integral_exp_neg_half_sq, sub_sq, Real.sq_sqrt hZ₂.le, Real.sq_sqrt hZ₁.le]
    constructor <;> intro h <;> linarith
  rw [hsq_iff, integral_mul_eq_sqrt_mul_sqrt_iff hg1 hg2, integral_exp_neg_half_sq,
    integral_exp_neg_half_sq]
  constructor
  · intro hae
    refine ⟨Real.log (gibbsPartition μ Φ₂ / gibbsPartition μ Φ₁), ?_⟩
    filter_upwards [hae] with θ hθ
    have hlog := congrArg Real.log hθ
    rw [Real.log_mul (Real.sqrt_pos.mpr hZ₂).ne' (Real.exp_ne_zero _),
      Real.log_mul (Real.sqrt_pos.mpr hZ₁).ne' (Real.exp_ne_zero _),
      Real.log_exp, Real.log_exp, Real.log_sqrt hZ₁.le, Real.log_sqrt hZ₂.le] at hlog
    rw [Real.log_div hZ₂.ne' hZ₁.ne']
    linarith
  · rintro ⟨c, hc⟩
    have hZ_eq := gibbsPartition_sub_const_mul hc
    filter_upwards [hc] with θ hθ
    have hΦ₁ : Φ₁ θ = Φ₂ θ + c := by linarith
    simp only [hZ_eq, Real.sqrt_mul (Real.exp_nonneg _), hΦ₁, neg_add, div_eq_mul_inv, add_mul,
      Real.exp_add, sqrt_exp_neg]; ring

/-- Simplified triangle-inequality upper bound on Hellinger distance for misfit perturbations:
`hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ≤`
`2 * ‖exp (-Φ₁ / 2) - exp (-Φ₂ / 2)‖_{L²_μ} / (√Z_{Φ₁, μ} ⊔ √Z_{Φ₂, μ})`. -/
theorem hellingerDist_gibbsPosterior_le_two_mul_lpNorm_exp_neg_half {μ : Measure Θ}
    [IsProbabilityMeasure μ] {Φ₁ Φ₂ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂)) :
    hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ≤
      2 * lpNorm (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ /
        (√(gibbsPartition μ Φ₁) ⊔ √(gibbsPartition μ Φ₂)) := by
  have h1 := hellingerDist_gibbsPosterior_le_triangle hΦ₁_prob hΦ₂_prob
  have h2 := abs_sqrt_gibbsPartition_sub_le_lpNorm_exp_neg_half hΦ₁_prob hΦ₂_prob
  have hinv : 0 ≤ (√(gibbsPartition μ Φ₁) ⊔ √(gibbsPartition μ Φ₂))⁻¹ := by positivity
  calc hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)
      ≤ (√(gibbsPartition μ Φ₁) ⊔ √(gibbsPartition μ Φ₂))⁻¹ *
          (lpNorm (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ +
            lpNorm (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ) :=
        h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hinv)
    _ = 2 * lpNorm (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ /
          (√(gibbsPartition μ Φ₁) ⊔ √(gibbsPartition μ Φ₂)) := by ring

/-- Equality holds in `hellingerDist_gibbsPosterior_le_two_mul_lpNorm_exp_neg_half` if and only
if `Φ₁ =ᵐ[μ] Φ₂`. -/
theorem hellingerDist_gibbsPosterior_eq_two_mul_lpNorm_exp_neg_half_iff {μ : Measure Θ}
    [IsProbabilityMeasure μ] {Φ₁ Φ₂ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂)) :
    hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) =
        2 * lpNorm (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ /
          (√(gibbsPartition μ Φ₁) ⊔ √(gibbsPartition μ Φ₂)) ↔
      Φ₁ =ᵐ[μ] Φ₂ := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  set L := lpNorm (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ
  set S := √(gibbsPartition μ Φ₁) ⊔ √(gibbsPartition μ Φ₂)
  set D := |√(gibbsPartition μ Φ₂) - √(gibbsPartition μ Φ₁)|
  have hinv_pos : 0 < S⁻¹ := inv_pos.mpr (lt_of_lt_of_le (Real.sqrt_pos.mpr hZ₁) (le_max_left _ _))
  constructor
  · intro heq
    have h1 := hellingerDist_gibbsPosterior_le_triangle hΦ₁_prob hΦ₂_prob
    have h2 := abs_sqrt_gibbsPartition_sub_le_lpNorm_exp_neg_half hΦ₁_prob hΦ₂_prob
    have h2S : 2 * L / S = S⁻¹ * (L + L) := by ring
    have hub : S⁻¹ * (L + D) ≤ 2 * L / S := by
      rw [h2S]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hinv_pos.le
    have h1_eq : hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) = S⁻¹ * (L + D) :=
      le_antisymm h1 (by linarith)
    have h2_eq : D = L :=
      add_left_cancel
        (mul_left_cancel₀ hinv_pos.ne' (by linarith : S⁻¹ * (L + D) = S⁻¹ * (L + L)))
    have hZ_eq := (hellingerDist_gibbsPosterior_eq_triangle_iff hΦ₁_prob hΦ₂_prob).mp h1_eq
    obtain ⟨c, hc⟩ := (abs_sqrt_gibbsPartition_sub_eq_lpNorm_iff hΦ₁_prob hΦ₂_prob).mp h2_eq
    have hZ_mul := gibbsPartition_sub_const_mul hc
    rw [← hZ_eq] at hZ_mul
    have hexp_eq : Real.exp (-c) = 1 := (mul_eq_right₀ hZ₁.ne').mp hZ_mul.symm
    have hneg_c : -c = 0 := by
      have := congrArg Real.log hexp_eq; rwa [Real.log_exp, Real.log_one] at this
    filter_upwards [hc] with θ hθ; linarith
  · intro hae
    have hg_eq : (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      hae.mono fun θ hθ ↦ by dsimp only; simp [hθ]
    have hsub0 : (fun θ ↦ Φ₁ θ - Φ₂ θ) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      hae.mono fun θ (hθ : Φ₁ θ = Φ₂ θ) ↦ sub_eq_zero.mpr hθ
    have hpost_eq : gibbsPosterior μ Φ₁ = gibbsPosterior μ Φ₂ :=
      gibbsPosterior_eq_of_sub_const hΦ₂_prob hsub0
    have hdiff : MemLp (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ :=
      (ae_memLp_exp_neg_half hΦ₁_prob).sub (ae_memLp_exp_neg_half hΦ₂_prob)
    have hL0 : L = 0 := (lpNorm_eq_zero hdiff (by norm_num)).mpr hg_eq
    rw [hpost_eq, hellingerDist_self, hL0, mul_zero, zero_div]

/-- Hellinger misfit-perturbation upper bound in terms of `2 √‖Φ₁ - Φ₂‖₁ ⊓ ‖Φ₁ - Φ₂‖₂`. -/
theorem hellingerDist_gibbsPosterior_le_min_lpNorm_one_two {μ : Measure Θ}
    [IsProbabilityMeasure μ] {Φ₁ Φ₂ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hΦ₁_2 : MemLp Φ₁ 2 μ) (hΦ₂_2 : MemLp Φ₂ 2 μ)
    (hnn₁ : 0 ≤ᵐ[μ] Φ₁) (hnn₂ : 0 ≤ᵐ[μ] Φ₂) :
    hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ≤
      (2 * √(lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ) ⊓ lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 2 μ) /
        (√(gibbsPartition μ Φ₁) ⊔ √(gibbsPartition μ Φ₂)) := by
  have hg1 := ae_memLp_exp_neg_half hΦ₁_prob
  have hg2 := ae_memLp_exp_neg_half hΦ₂_prob
  have hdiff_exp : MemLp (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ :=
    hg1.sub hg2
  have hdiff2 : MemLp (fun θ ↦ Φ₁ θ - Φ₂ θ) 2 μ := hΦ₁_2.sub hΦ₂_2
  have hdiff1 : Integrable (fun θ ↦ Φ₁ θ - Φ₂ θ) μ :=
    (hdiff2.mono_exponent (by norm_num)).integrable le_rfl
  have h_l2 : lpNorm (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ ≤
      (1 / 2 : ℝ) * lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 2 μ := by
    rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), ← lpNorm_two_const_mul]
    refine lpNorm_two_mono_ae hdiff_exp (hdiff2.const_mul (1 / 2 : ℝ)) ?_
    filter_upwards [hnn₁, hnn₂] with θ hθ₁ hθ₂
    dsimp only [Pi.zero_apply] at hθ₁ hθ₂
    have hpt := (abs_exp_neg_sub_exp_neg_ge_and_le (Φ₁ θ / 2) (Φ₂ θ / 2)).2
    rw [show -(Φ₁ θ / 2) = -Φ₁ θ / 2 by ring, show -(Φ₂ θ / 2) = -Φ₂ θ / 2 by ring, ← sub_div,
      abs_div, abs_two] at hpt
    have hmax : Real.exp (-Φ₁ θ / 2) ⊔ Real.exp (-Φ₂ θ / 2) ≤ 1 :=
      max_le (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_le_one_iff.mpr (by linarith))
    calc |Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)|
        ≤ (Real.exp (-Φ₁ θ / 2) ⊔ Real.exp (-Φ₂ θ / 2)) * (|Φ₁ θ - Φ₂ θ| / 2) := hpt
      _ ≤ 1 * (|Φ₁ θ - Φ₂ θ| / 2) := mul_le_mul_of_nonneg_right hmax (by positivity)
      _ = |(1 / 2 : ℝ) * (Φ₁ θ - Φ₂ θ)| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
  have h_l1 : lpNorm (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ ≤
      √(lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ) := by
    rw [lpNorm_two_eq_sqrt_integral_sq hdiff_exp, lpNorm_one_eq_integral_abs hdiff1]
    refine Real.sqrt_le_sqrt (integral_mono_ae hdiff_exp.integrable_sq hdiff1.abs ?_)
    filter_upwards [hnn₁, hnn₂] with θ hθ₁ hθ₂
    dsimp only [Pi.zero_apply] at hθ₁ hθ₂
    have hsqrt_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (√a - √b) ^ 2 ≤ |a - b| := by
      have hd : |√a - √b| ≤ √a + √b :=
        abs_sub_le_iff.mpr ⟨by linarith [Real.sqrt_nonneg b], by linarith [Real.sqrt_nonneg a]⟩
      calc (√a - √b) ^ 2 = |√a - √b| * |√a - √b| := by rw [← sq_abs, sq]
        _ ≤ (√a + √b) * |√a - √b| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
        _ = |(√a + √b) * (√a - √b)| := by
          rw [abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
        _ = |a - b| := by congr 1; nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
    have h1 := hsqrt_le (Real.exp (-Φ₁ θ)) (Real.exp (-Φ₂ θ))
      (Real.exp_pos _).le (Real.exp_pos _).le
    rw [sqrt_exp_neg, sqrt_exp_neg] at h1
    have h2 := (abs_exp_neg_sub_exp_neg_ge_and_le (Φ₁ θ) (Φ₂ θ)).2
    have hmax : Real.exp (-Φ₁ θ) ⊔ Real.exp (-Φ₂ θ) ≤ 1 :=
      max_le (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_le_one_iff.mpr (by linarith))
    exact h1.trans (h2.trans (mul_le_of_le_one_left (abs_nonneg _) hmax))
  have hcomb : 2 * lpNorm (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ ≤
      2 * √(lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ) ⊓ lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 2 μ :=
    le_min (mul_le_mul_of_nonneg_left h_l1 (by norm_num)) (by linarith)
  exact (hellingerDist_gibbsPosterior_le_two_mul_lpNorm_exp_neg_half hΦ₁_prob hΦ₂_prob).trans
    (div_le_div_of_nonneg_right hcomb (by positivity))

/-- Sprungk's Hellinger misfit stability bound:
`hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ≤`
`(gibbsPartition μ Φ₁ ⊓ gibbsPartition μ Φ₂)⁻¹ * lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 2 μ`. -/
theorem hellingerDist_gibbsPosterior_le_sprungk {μ : Measure Θ} [IsProbabilityMeasure μ]
    {Φ₁ Φ₂ : Θ → ℝ} (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hΦ₁_2 : MemLp Φ₁ 2 μ) (hΦ₂_2 : MemLp Φ₂ 2 μ)
    (hnn₁ : 0 ≤ᵐ[μ] Φ₁) (hnn₂ : 0 ≤ᵐ[μ] Φ₂) :
    hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ≤
      (gibbsPartition μ Φ₁ ⊓ gibbsPartition μ Φ₂)⁻¹ *
        lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 2 μ := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  have hle_sqrt : gibbsPartition μ Φ₁ ⊓ gibbsPartition μ Φ₂ ≤
      √(gibbsPartition μ Φ₁) ⊔ √(gibbsPartition μ Φ₂) := by
    have h1 : gibbsPartition μ Φ₁ ≤ √(gibbsPartition μ Φ₁) := by
      rw [Real.le_sqrt hZ₁.le hZ₁.le]; nlinarith [gibbsPartition_le_one_of_nonneg hnn₁]
    exact (min_le_left _ _).trans (h1.trans le_sup_left)
  have hinv := inv_anti₀ (lt_min hZ₁ hZ₂) hle_sqrt
  refine (hellingerDist_gibbsPosterior_le_min_lpNorm_one_two hΦ₁_prob hΦ₂_prob
    hΦ₁_2 hΦ₂_2 hnn₁ hnn₂).trans ?_
  rw [div_eq_mul_inv, mul_comm]
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
    (mul_le_mul_of_nonneg_right hinv lpNorm_nonneg)

end MisfitTriangle

/-! ### Prior perturbations via triangle inequality -/

section PriorTriangle

variable {Θ : Type*} [MeasurableSpace Θ]

private lemma memLp_sqrt_rnDeriv {μ ν : Measure Θ} [IsFiniteMeasure μ] :
    MemLp (fun θ ↦ √((μ.rnDeriv ν θ).toReal)) 2 ν := by
  have h1 : Integrable (fun θ ↦ (μ.rnDeriv ν θ).toReal) ν := Measure.integrable_toReal_rnDeriv
  exact (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable h1.aestronglyMeasurable)).mpr
    (h1.congr (ae_of_all _ fun _ ↦ (Real.sq_sqrt ENNReal.toReal_nonneg).symm))

private lemma hellingerDist_eq_lpNorm_sum {μ₁ μ₂ : Measure Θ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    hellingerDist μ₁ μ₂ =
      lpNorm (fun θ ↦ √((μ₁.rnDeriv (μ₁ + μ₂) θ).toReal) -
        √((μ₂.rnDeriv (μ₁ + μ₂) θ).toReal)) 2 (μ₁ + μ₂) := by
  have hm : MemLp (fun θ ↦ √((μ₁.rnDeriv (μ₁ + μ₂) θ).toReal) -
      √((μ₂.rnDeriv (μ₁ + μ₂) θ).toReal)) 2 (μ₁ + μ₂) :=
    memLp_sqrt_rnDeriv.sub memLp_sqrt_rnDeriv
  rw [hellingerDist_def, hellingerSq_def, lpNorm_two_eq_sqrt_integral_sq hm]

private lemma memLp_sqrt_gibbsDensity_mul_rnDeriv {μ ν : Measure Θ}
    [IsFiniteMeasure μ] [SigmaFinite ν] {Φ : Θ → ℝ}
    (hμν : μ ≪ ν) (hΦ_prob : IsProbabilityMeasure (gibbsPosterior μ Φ)) :
    MemLp (fun θ ↦ √(gibbsDensity μ Φ θ * (μ.rnDeriv ν θ).toReal)) 2 ν ∧
      lpNorm (fun θ ↦ √(gibbsDensity μ Φ θ * (μ.rnDeriv ν θ).toReal)) 2 ν = 1 := by
  have hr : Integrable (fun θ ↦ ((gibbsPosterior μ Φ).rnDeriv ν θ).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have hi : Integrable (fun θ ↦ gibbsDensity μ Φ θ * (μ.rnDeriv ν θ).toReal) ν :=
    hr.congr (toReal_rnDeriv_gibbsPosterior_of_ac hμν hΦ_prob)
  have hmem : MemLp (fun θ ↦ √(gibbsDensity μ Φ θ * (μ.rnDeriv ν θ).toReal)) 2 ν :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)).mpr
      (hi.congr (ae_of_all _ fun θ ↦ (Real.sq_sqrt
        (mul_nonneg (gibbsDensity_nonneg μ Φ θ) ENNReal.toReal_nonneg)).symm))
  refine ⟨hmem, ?_⟩
  rw [lpNorm_two_eq_sqrt_integral_sq hmem]
  have hsq : ∫ θ, √(gibbsDensity μ Φ θ * (μ.rnDeriv ν θ).toReal) ^ 2 ∂ν = 1 := by
    have h1 : ∫ θ, √(gibbsDensity μ Φ θ * (μ.rnDeriv ν θ).toReal) ^ 2 ∂ν =
        ∫ θ, (μ.rnDeriv ν θ).toReal * gibbsDensity μ Φ θ ∂ν :=
      integral_congr_ae (ae_of_all _ fun θ ↦ by
        dsimp only
        rw [Real.sq_sqrt (mul_nonneg (gibbsDensity_nonneg μ Φ θ) ENNReal.toReal_nonneg), mul_comm])
    rw [h1, integral_toReal_rnDeriv_mul hμν, integral_gibbsDensity_of_isProbabilityMeasure hΦ_prob]
  rw [hsq, Real.sqrt_one]

private lemma sqrt_gibbsDensity_mul_rnDeriv_eq {μ ν : Measure Θ} {Φ : Θ → ℝ}
    (hZ : 0 < gibbsPartition μ Φ) (θ : Θ) :
    √(gibbsDensity μ Φ θ * (μ.rnDeriv ν θ).toReal) =
      (Real.exp (-Φ θ / 2) / √(gibbsPartition μ Φ)) * √((μ.rnDeriv ν θ).toReal) := by
  rw [Real.sqrt_mul (gibbsDensity_nonneg μ Φ θ), sqrt_gibbsDensity_eq hZ θ, inv_mul_eq_div]

private lemma hellingerDist_gibbsPosterior_prior_le_single {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hnn₁ : 0 ≤ᵐ[μ₁] Φ) (hnn₂ : 0 ≤ᵐ[μ₂] Φ) :
    hellingerDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ≤
      (hellingerDist μ₁ μ₂ + |√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)|) /
        √(gibbsPartition μ₁ Φ) := by
  set ν := μ₁ + μ₂
  have hμ₁ν : μ₁ ≪ ν := Measure.AbsolutelyContinuous.rfl.add_right μ₂
  have hμ₂ν : μ₂ ≪ ν := Measure.AbsolutelyContinuous.rfl.add_right' μ₁
  have hnn_ν : 0 ≤ᵐ[ν] Φ := ae_add_measure_iff.mpr ⟨hnn₁, hnn₂⟩
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  have hr1 : MemLp (fun θ ↦ √((μ₁.rnDeriv ν θ).toReal)) 2 ν := memLp_sqrt_rnDeriv
  have hr2 : MemLp (fun θ ↦ √((μ₂.rnDeriv ν θ).toReal)) 2 ν := memLp_sqrt_rnDeriv
  have hr_diff : MemLp (fun θ ↦ √((μ₁.rnDeriv ν θ).toReal) - √((μ₂.rnDeriv ν θ).toReal)) 2 ν :=
    hr1.sub hr2
  have hr_rhs : MemLp (fun θ ↦ (√(gibbsPartition μ₁ Φ))⁻¹ *
      (√((μ₁.rnDeriv ν θ).toReal) - √((μ₂.rnDeriv ν θ).toReal))) 2 ν :=
    hr_diff.const_mul _
  have hmeas_Φ : AEStronglyMeasurable (fun θ ↦ Real.exp (-Φ θ / 2)) ν :=
    Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (-x / 2)) (by fun_prop)
      ((aestronglyMeasurable_of_isProbabilityMeasure_gibbsPosterior hΦ₁_prob).add_measure
        (aestronglyMeasurable_of_isProbabilityMeasure_gibbsPosterior hΦ₂_prob))
  let u : Θ → ℝ := fun θ ↦ (Real.exp (-Φ θ / 2) / √(gibbsPartition μ₁ Φ)) *
    (√((μ₁.rnDeriv ν θ).toReal) - √((μ₂.rnDeriv ν θ).toReal))
  let v : Θ → ℝ := fun θ ↦ ((√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)) /
    √(gibbsPartition μ₁ Φ)) * √(gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv ν θ).toReal)
  have hq2 := memLp_sqrt_gibbsDensity_mul_rnDeriv (ν := ν) hμ₂ν hΦ₂_prob
  have hu_mem : MemLp u 2 ν := by
    have hsm : AEStronglyMeasurable u ν :=
      ((hmeas_Φ.mul_const (√(gibbsPartition μ₁ Φ))⁻¹).mul
        hr_diff.aestronglyMeasurable).congr (ae_of_all _ fun θ ↦ by
          simp only [u, Pi.mul_apply, div_eq_mul_inv])
    refine hr_rhs.mono hsm ?_
    filter_upwards [hnn_ν] with θ hθ
    dsimp only [Pi.zero_apply] at hθ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hZ₁)),
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hZ₁)), div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by linarith))) (by positivity)
  have h_decomp : (fun θ ↦ √(gibbsDensity μ₁ Φ θ * (μ₁.rnDeriv ν θ).toReal) -
        √(gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv ν θ).toReal)) = fun θ ↦ u θ + v θ := by
    ext θ
    simp only [u, v, sqrt_gibbsDensity_mul_rnDeriv_eq hZ₁, sqrt_gibbsDensity_mul_rnDeriv_eq hZ₂]
    have hs1 : √(gibbsPartition μ₁ Φ) ≠ 0 := (Real.sqrt_pos.mpr hZ₁).ne'
    have hs2 : √(gibbsPartition μ₂ Φ) ≠ 0 := (Real.sqrt_pos.mpr hZ₂).ne'
    field_simp [hs1, hs2]; ring
  rw [hellingerDist_gibbsPosterior_prior_eq_lpNorm hμ₁ν hμ₂ν hΦ₁_prob hΦ₂_prob, h_decomp]
  have htri : lpNorm (fun θ ↦ u θ + v θ) 2 ν ≤ lpNorm u 2 ν + lpNorm v 2 ν :=
    lpNorm_two_add_le hu_mem
  have hu_le : lpNorm u 2 ν ≤ hellingerDist μ₁ μ₂ / √(gibbsPartition μ₁ Φ) := by
    rw [hellingerDist_eq_lpNorm_sum, div_eq_inv_mul,
      ← abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hZ₁)), ← lpNorm_two_const_mul]
    refine lpNorm_two_mono_ae hu_mem hr_rhs ?_
    filter_upwards [hnn_ν] with θ hθ
    dsimp only [Pi.zero_apply] at hθ
    rw [abs_mul, abs_mul, abs_of_pos (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hZ₁)),
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hZ₁)), div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by linarith))) (by positivity)
  have hv_eq : lpNorm v 2 ν =
      |√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)| / √(gibbsPartition μ₁ Φ) := by
    dsimp [v]; rw [lpNorm_two_const_mul, hq2.2, mul_one, abs_div,
      abs_of_pos (Real.sqrt_pos.mpr hZ₁)]
  calc lpNorm (fun θ ↦ u θ + v θ) 2 ν
      ≤ lpNorm u 2 ν + lpNorm v 2 ν := htri
    _ ≤ hellingerDist μ₁ μ₂ / √(gibbsPartition μ₁ Φ) +
          |√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)| / √(gibbsPartition μ₁ Φ) := by
        rw [hv_eq]; exact add_le_add hu_le le_rfl
    _ = (hellingerDist μ₁ μ₂ + |√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)|) /
          √(gibbsPartition μ₁ Φ) := by ring

/-- Triangle-inequality upper bound for Hellinger distance under prior perturbations, together with
equality when `μ₁ = μ₂`. -/
theorem hellingerDist_gibbsPosterior_prior_le {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hnn₁ : 0 ≤ᵐ[μ₁] Φ) (hnn₂ : 0 ≤ᵐ[μ₂] Φ) :
    hellingerDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ≤
        (hellingerDist μ₁ μ₂ + |√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)|) /
          (√(gibbsPartition μ₁ Φ) ⊔ √(gibbsPartition μ₂ Φ)) ∧
      (μ₁ = μ₂ →
        hellingerDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) =
          (hellingerDist μ₁ μ₂ + |√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)|) /
            (√(gibbsPartition μ₁ Φ) ⊔ √(gibbsPartition μ₂ Φ))) := by
  refine ⟨?_, ?_⟩
  · have h1 := hellingerDist_gibbsPosterior_prior_le_single hΦ₁_prob hΦ₂_prob hnn₁ hnn₂
    have h2 := hellingerDist_gibbsPosterior_prior_le_single hΦ₂_prob hΦ₁_prob hnn₂ hnn₁
    rw [hellingerDist_comm (gibbsPosterior μ₂ Φ), hellingerDist_comm μ₂ μ₁,
      abs_sub_comm (√(gibbsPartition μ₁ Φ))] at h2
    rcases le_total (√(gibbsPartition μ₁ Φ)) (√(gibbsPartition μ₂ Φ)) with hle | hge
    · rwa [max_eq_right hle]
    · rwa [max_eq_left hge]
  · rintro rfl; simp

private lemma prior_cs_identity {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hnn₁ : 0 ≤ᵐ[μ₁] Φ) (hnn₂ : 0 ≤ᵐ[μ₂] Φ) :
    let ν := μ₁ + μ₂
    let f : Θ → ℝ := fun θ ↦ Real.exp (-Φ θ / 2) * √((μ₁.rnDeriv ν θ).toReal)
    let g : Θ → ℝ := fun θ ↦ Real.exp (-Φ θ / 2) * √((μ₂.rnDeriv ν θ).toReal)
    MemLp f 2 ν ∧ MemLp g 2 ν ∧
      ∫ θ, f θ ^ 2 ∂ν = gibbsPartition μ₁ Φ ∧
      ∫ θ, g θ ^ 2 ∂ν = gibbsPartition μ₂ Φ ∧
      ∫ θ, (g θ - f θ) ^ 2 ∂ν =
        gibbsPartition μ₂ Φ + gibbsPartition μ₁ Φ - 2 * ∫ θ, f θ * g θ ∂ν ∧
      ∫ θ, (g θ - f θ) ^ 2 ∂ν ≤ hellingerSq μ₁ μ₂ := by
  set ν := μ₁ + μ₂
  have hμ₁ν : μ₁ ≪ ν := Measure.AbsolutelyContinuous.rfl.add_right μ₂
  have hμ₂ν : μ₂ ≪ ν := Measure.AbsolutelyContinuous.rfl.add_right' μ₁
  have hnn_ν : 0 ≤ᵐ[ν] Φ := ae_add_measure_iff.mpr ⟨hnn₁, hnn₂⟩
  have hL₁ := integrable_exp_neg_of_isProbabilityMeasure hΦ₁_prob
  have hL₂ := integrable_exp_neg_of_isProbabilityMeasure hΦ₂_prob
  have hmeas_Φ : AEStronglyMeasurable (fun θ ↦ Real.exp (-Φ θ / 2)) ν :=
    Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (-x / 2)) (by fun_prop)
      ((aestronglyMeasurable_of_isProbabilityMeasure_gibbsPosterior hΦ₁_prob).add_measure
        (aestronglyMeasurable_of_isProbabilityMeasure_gibbsPosterior hΦ₂_prob))
  have mk_mem (μ : Measure Θ) [IsProbabilityMeasure μ] (hμν : μ ≪ ν)
      (hL : Integrable (fun θ ↦ Real.exp (-Φ θ)) μ) :
      MemLp (fun θ ↦ Real.exp (-Φ θ / 2) * √((μ.rnDeriv ν θ).toReal)) 2 ν ∧
        ∫ θ, (Real.exp (-Φ θ / 2) * √((μ.rnDeriv ν θ).toReal)) ^ 2 ∂ν = gibbsPartition μ Φ := by
    have hi : Integrable (fun θ ↦ Real.exp (-Φ θ) * (μ.rnDeriv ν θ).toReal) ν :=
      ((integrable_toReal_rnDeriv_mul_iff hμν).mpr hL).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
    have hsm : AEStronglyMeasurable
        (fun θ ↦ Real.exp (-Φ θ / 2) * √((μ.rnDeriv ν θ).toReal)) ν :=
      (hmeas_Φ.mul (Real.continuous_sqrt.comp_aestronglyMeasurable
        (Measure.integrable_toReal_rnDeriv (μ := μ)).aestronglyMeasurable)).congr
        (ae_of_all _ fun θ ↦ by rw [Pi.mul_apply])
    have hm : MemLp (fun θ ↦ Real.exp (-Φ θ / 2) * √((μ.rnDeriv ν θ).toReal)) 2 ν :=
      (memLp_two_iff_integrable_sq hsm).mpr (hi.congr (ae_of_all _ fun θ ↦ by
        dsimp only; rw [mul_pow, exp_neg_half_sq, Real.sq_sqrt ENNReal.toReal_nonneg]))
    refine ⟨hm, ?_⟩
    have h1 : (fun θ ↦ (Real.exp (-Φ θ / 2) * √((μ.rnDeriv ν θ).toReal)) ^ 2) =
        fun θ ↦ (μ.rnDeriv ν θ).toReal * Real.exp (-Φ θ) := funext fun _ ↦ by
      rw [mul_pow, exp_neg_half_sq, Real.sq_sqrt ENNReal.toReal_nonneg, mul_comm]
    rw [h1, integral_toReal_rnDeriv_mul hμν, ← gibbsPartition_eq_integral]
  obtain ⟨hf_mem, hf_sq⟩ := mk_mem μ₁ hμ₁ν hL₁
  obtain ⟨hg_mem, hg_sq⟩ := mk_mem μ₂ hμ₂ν hL₂
  let f : Θ → ℝ := fun θ ↦ Real.exp (-Φ θ / 2) * √((μ₁.rnDeriv ν θ).toReal)
  let g : Θ → ℝ := fun θ ↦ Real.exp (-Φ θ / 2) * √((μ₂.rnDeriv ν θ).toReal)
  have hexpand : ∫ θ, (g θ - f θ) ^ 2 ∂ν =
      gibbsPartition μ₂ Φ + gibbsPartition μ₁ Φ - 2 * ∫ θ, f θ * g θ ∂ν := by
    have heq : (fun θ ↦ (g θ - f θ) ^ 2) = fun θ ↦ (g θ + (-1) * f θ) ^ 2 :=
      funext fun _ ↦ by ring
    rw [heq, integral_sq_add_sub_two_mul hg_mem hf_mem (-1), hg_sq, hf_sq]
    have hcomm : ∫ θ, g θ * f θ ∂ν = ∫ θ, f θ * g θ ∂ν :=
      integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
    rw [hcomm]; ring
  have hfg_diff : ∫ θ, (g θ - f θ) ^ 2 ∂ν ≤ hellingerSq μ₁ μ₂ := by
    have hr1 : MemLp (fun θ ↦ √((μ₁.rnDeriv ν θ).toReal)) 2 ν := memLp_sqrt_rnDeriv
    have hr2 : MemLp (fun θ ↦ √((μ₂.rnDeriv ν θ).toReal)) 2 ν := memLp_sqrt_rnDeriv
    rw [hellingerSq_def]
    refine integral_mono_ae (hg_mem.sub hf_mem).integrable_sq (hr1.sub hr2).integrable_sq ?_
    filter_upwards [hnn_ν] with θ hθ
    dsimp only [Pi.zero_apply] at hθ
    have h3 : (g θ - f θ) ^ 2 = Real.exp (-Φ θ) *
        (√((μ₁.rnDeriv ν θ).toReal) - √((μ₂.rnDeriv ν θ).toReal)) ^ 2 := by
      dsimp [f, g]; rw [← mul_sub, mul_pow, exp_neg_half_sq]; ring
    rw [h3]
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  exact ⟨hf_mem, hg_mem, hf_sq, hg_sq, hexpand, hfg_diff⟩

/-- Cauchy–Schwarz bound `|√Z_{Φ, μ₂} - √Z_{Φ, μ₁}| ≤ hellingerDist μ₁ μ₂`. -/
theorem abs_sqrt_gibbsPartition_prior_sub_le_hellingerDist {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hnn₁ : 0 ≤ᵐ[μ₁] Φ) (hnn₂ : 0 ≤ᵐ[μ₂] Φ) :
    |√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)| ≤ hellingerDist μ₁ μ₂ := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  obtain ⟨hf_mem, hg_mem, hf_sq, hg_sq, hexpand, hfg_diff⟩ :=
    prior_cs_identity hΦ₁_prob hΦ₂_prob hnn₁ hnn₂
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_mem hg_mem
  rw [hf_sq, hg_sq] at hcs
  have hmul : ∫ θ, (Real.exp (-Φ θ / 2) * √((μ₁.rnDeriv (μ₁ + μ₂) θ).toReal)) *
      (Real.exp (-Φ θ / 2) * √((μ₂.rnDeriv (μ₁ + μ₂) θ).toReal)) ∂(μ₁ + μ₂) ≤
      √(gibbsPartition μ₁ Φ) * √(gibbsPartition μ₂ Φ) := by
    rw [← Real.sqrt_mul hZ₁.le]; exact Real.le_sqrt_of_sq_le hcs
  have hsq : |√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)| ^ 2 ≤ hellingerDist μ₁ μ₂ ^ 2 := by
    rw [sq_abs, sq_hellingerDist, sub_sq, Real.sq_sqrt hZ₂.le, Real.sq_sqrt hZ₁.le]
    linarith
  exact le_of_sq_le_sq hsq (hellingerDist_nonneg _ _)

/-- Equality holds in `abs_sqrt_gibbsPartition_prior_sub_le_hellingerDist` if and only if
`μ₁ = μ₂`. -/
theorem abs_sqrt_gibbsPartition_prior_sub_eq_hellingerDist_iff {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hnn₁ : 0 ≤ᵐ[μ₁] Φ) (hnn₂ : 0 ≤ᵐ[μ₂] Φ) :
    |√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)| = hellingerDist μ₁ μ₂ ↔ μ₁ = μ₂ := by
  constructor
  · intro heq
    have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
    have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
    obtain ⟨hf_mem, hg_mem, hf_sq, hg_sq, hexpand, hfg_diff⟩ :=
      prior_cs_identity hΦ₁_prob hΦ₂_prob hnn₁ hnn₂
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_mem hg_mem
    rw [hf_sq, hg_sq] at hcs
    have hmul := Real.le_sqrt_of_sq_le hcs
    rw [Real.sqrt_mul hZ₁.le] at hmul
    have hsq_eq : (√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)) ^ 2 = hellingerSq μ₁ μ₂ := by
      rw [← sq_abs, ← sq_hellingerDist, heq]
    have hcs_eq : ∫ θ, (Real.exp (-Φ θ / 2) * √((μ₁.rnDeriv (μ₁ + μ₂) θ).toReal)) *
        (Real.exp (-Φ θ / 2) * √((μ₂.rnDeriv (μ₁ + μ₂) θ).toReal)) ∂(μ₁ + μ₂) =
        √(∫ θ, (Real.exp (-Φ θ / 2) * √((μ₁.rnDeriv (μ₁ + μ₂) θ).toReal)) ^ 2 ∂(μ₁ + μ₂)) *
          √(∫ θ, (Real.exp (-Φ θ / 2) * √((μ₂.rnDeriv (μ₁ + μ₂) θ).toReal)) ^ 2 ∂(μ₁ + μ₂)) := by
      rw [hf_sq, hg_sq]; rw [sub_sq, Real.sq_sqrt hZ₂.le, Real.sq_sqrt hZ₁.le] at hsq_eq; linarith
    have hae := (integral_mul_eq_sqrt_mul_sqrt_iff hf_mem hg_mem).mp hcs_eq
    rw [hf_sq, hg_sq] at hae
    have hae_rn : (fun θ ↦ gibbsPartition μ₂ Φ * (μ₁.rnDeriv (μ₁ + μ₂) θ).toReal) =ᵐ[μ₁ + μ₂]
        fun θ ↦ gibbsPartition μ₁ Φ * (μ₂.rnDeriv (μ₁ + μ₂) θ).toReal := by
      filter_upwards [hae] with θ hθ
      have h1 : √(gibbsPartition μ₂ Φ) * √((μ₁.rnDeriv (μ₁ + μ₂) θ).toReal) =
          √(gibbsPartition μ₁ Φ) * √((μ₂.rnDeriv (μ₁ + μ₂) θ).toReal) :=
        mul_left_cancel₀ (Real.exp_pos (-Φ θ / 2)).ne' (by linarith)
      have h2 := congrArg (· ^ 2) h1
      rwa [mul_pow, mul_pow, Real.sq_sqrt hZ₂.le, Real.sq_sqrt hZ₁.le,
        Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg] at h2
    have hZ_eq : gibbsPartition μ₂ Φ = gibbsPartition μ₁ Φ := by
      have hint := integral_congr_ae hae_rn
      rwa [integral_const_mul, integral_const_mul,
        Measure.integral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right μ₂),
        Measure.integral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right' μ₁),
        probReal_univ, probReal_univ, mul_one, mul_one] at hint
    exact hellingerSq_eq_zero_iff.mp (by rw [← hsq_eq, hZ_eq, sub_self, sq_eq_zero_iff])
  · rintro rfl; simp

/-- Lower bound for Hellinger distance under prior perturbations for bounded misfits, together with
equality when `μ₁ = μ₂`. -/
theorem hellingerDist_gibbsPosterior_prior_ge {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hΦ₁_inf : MemLp Φ ∞ μ₁) (hΦ₂_inf : MemLp Φ ∞ μ₂) :
    (Real.exp (-(1 / 2 : ℝ) * lpNorm Φ ∞ μ₁) ⊓ Real.exp (-(1 / 2 : ℝ) * lpNorm Φ ∞ μ₂)) /
        √(gibbsPartition μ₁ Φ) *
        |hellingerDist μ₁ μ₂ -
          |√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)| / √(gibbsPartition μ₂ Φ)| ≤
        hellingerDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ∧
      (μ₁ = μ₂ →
        (Real.exp (-(1 / 2 : ℝ) * lpNorm Φ ∞ μ₁) ⊓ Real.exp (-(1 / 2 : ℝ) * lpNorm Φ ∞ μ₂)) /
            √(gibbsPartition μ₁ Φ) *
            |hellingerDist μ₁ μ₂ -
              |√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)| / √(gibbsPartition μ₂ Φ)| =
          hellingerDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)) := by
  refine ⟨?_, ?_⟩
  · set ν := μ₁ + μ₂
    have hμ₁ν : μ₁ ≪ ν := Measure.AbsolutelyContinuous.rfl.add_right μ₂
    have hμ₂ν : μ₂ ≪ ν := Measure.AbsolutelyContinuous.rfl.add_right' μ₁
    have hΦ_inf := lpNorm_top_add_measure_eq hΦ₁_inf hΦ₂_inf
    have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
    have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
    have hr1 : MemLp (fun θ ↦ √((μ₁.rnDeriv ν θ).toReal)) 2 ν := memLp_sqrt_rnDeriv
    have hr2 : MemLp (fun θ ↦ √((μ₂.rnDeriv ν θ).toReal)) 2 ν := memLp_sqrt_rnDeriv
    have hr2_unit : lpNorm (fun θ ↦ √((μ₂.rnDeriv ν θ).toReal)) 2 ν = 1 := by
      rw [lpNorm_two_eq_sqrt_integral_sq hr2]
      have h1 : ∫ θ, √((μ₂.rnDeriv ν θ).toReal) ^ 2 ∂ν = ∫ θ, (μ₂.rnDeriv ν θ).toReal ∂ν :=
        integral_congr_ae (ae_of_all _ fun _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg)
      rw [h1, Measure.integral_toReal_rnDeriv hμ₂ν, probReal_univ, Real.sqrt_one]
    let w : Θ → ℝ := fun θ ↦
      (√((μ₁.rnDeriv ν θ).toReal) - √((μ₂.rnDeriv ν θ).toReal)) +
        ((√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)) / √(gibbsPartition μ₂ Φ)) *
          √((μ₂.rnDeriv ν θ).toReal)
    have hw_mem : MemLp w 2 ν := (hr1.sub hr2).add (hr2.const_mul _)
    set c := (Real.exp (-(1 / 2 : ℝ) * lpNorm Φ ∞ μ₁) ⊓
      Real.exp (-(1 / 2 : ℝ) * lpNorm Φ ∞ μ₂)) / √(gibbsPartition μ₁ Φ)
    have hc_eq : c = Real.exp (-(1 / 2 : ℝ) * lpNorm Φ ∞ ν) / √(gibbsPartition μ₁ Φ) := by
      dsimp [c]; rw [hΦ_inf.2]
      rcases le_total (lpNorm Φ ∞ μ₁) (lpNorm Φ ∞ μ₂) with h | h
      · rw [max_eq_right h, min_eq_right (Real.exp_le_exp.mpr (by linarith))]
      · rw [max_eq_left h, min_eq_left (Real.exp_le_exp.mpr (by linarith))]
    have hc_nn : 0 ≤ c := by positivity
    have hrev : |hellingerDist μ₁ μ₂ - |√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)| /
        √(gibbsPartition μ₂ Φ)| ≤ lpNorm w 2 ν := by
      have h := lpNorm_two_abs_sub_le_add (hr1.sub hr2)
        (hr2.const_mul ((√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)) / √(gibbsPartition μ₂ Φ)))
      change |lpNorm (fun θ ↦ √((μ₁.rnDeriv ν θ).toReal) - √((μ₂.rnDeriv ν θ).toReal)) 2 ν -
          lpNorm (fun θ ↦ ((√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)) /
            √(gibbsPartition μ₂ Φ)) * √((μ₂.rnDeriv ν θ).toReal)) 2 ν| ≤ lpNorm w 2 ν at h
      rwa [← hellingerDist_eq_lpNorm_sum, lpNorm_two_const_mul, hr2_unit, mul_one, abs_div,
        abs_of_pos (Real.sqrt_pos.mpr hZ₂)] at h
    have hq1 := memLp_sqrt_gibbsDensity_mul_rnDeriv (ν := ν) hμ₁ν hΦ₁_prob
    have hq2 := memLp_sqrt_gibbsDensity_mul_rnDeriv (ν := ν) hμ₂ν hΦ₂_prob
    have h_decomp : (fun θ ↦ √(gibbsDensity μ₁ Φ θ * (μ₁.rnDeriv ν θ).toReal) -
          √(gibbsDensity μ₂ Φ θ * (μ₂.rnDeriv ν θ).toReal)) =
        fun θ ↦ (Real.exp (-Φ θ / 2) / √(gibbsPartition μ₁ Φ)) * w θ := by
      ext θ
      simp only [sqrt_gibbsDensity_mul_rnDeriv_eq hZ₁, sqrt_gibbsDensity_mul_rnDeriv_eq hZ₂, w]
      have hs1 : √(gibbsPartition μ₁ Φ) ≠ 0 := (Real.sqrt_pos.mpr hZ₁).ne'
      have hs2 : √(gibbsPartition μ₂ Φ) ≠ 0 := (Real.sqrt_pos.mpr hZ₂).ne'
      field_simp [hs1, hs2]; ring
    have hle_lp : c * lpNorm w 2 ν ≤
        hellingerDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) := by
      rw [hellingerDist_gibbsPosterior_prior_eq_lpNorm hμ₁ν hμ₂ν hΦ₁_prob hΦ₂_prob,
        ← abs_of_nonneg hc_nn, ← lpNorm_two_const_mul c w]
      refine lpNorm_two_mono_ae (hw_mem.const_mul c) (hq1.1.sub hq2.1) ?_
      filter_upwards [ae_le_lpNorm_exponent_top hΦ_inf.1] with θ hθ
      rw [Real.norm_eq_abs] at hθ
      have hexp_le : Real.exp (-(1 / 2 : ℝ) * lpNorm Φ ∞ ν) ≤ Real.exp (-Φ θ / 2) :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp hθ).2])
      rw [congrFun h_decomp θ, abs_mul, abs_mul, abs_of_nonneg hc_nn,
        abs_of_pos (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hZ₁)), hc_eq]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hexp_le (Real.sqrt_nonneg _)) (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left hrev hc_nn).trans hle_lp
  · rintro rfl; simp

/-- Sprungk's Hellinger prior stability bounds:
`hellingerDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ≤`
`2 / (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ) * hellingerDist μ₁ μ₂` and
`|gibbsPartition μ₁ Φ - gibbsPartition μ₂ Φ| ≤ 2 * hellingerDist μ₁ μ₂`. -/
theorem hellingerDist_gibbsPosterior_prior_le_sprungk {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hnn₁ : 0 ≤ᵐ[μ₁] Φ) (hnn₂ : 0 ≤ᵐ[μ₂] Φ) :
    hellingerDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ≤
        2 / (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ) * hellingerDist μ₁ μ₂ ∧
      |gibbsPartition μ₁ Φ - gibbsPartition μ₂ Φ| ≤ 2 * hellingerDist μ₁ μ₂ := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  have hsqrt_le1 : √(gibbsPartition μ₁ Φ) ≤ 1 :=
    Real.sqrt_le_one.mpr (gibbsPartition_le_one_of_nonneg hnn₁)
  have hsqrt_le2 : √(gibbsPartition μ₂ Φ) ≤ 1 :=
    Real.sqrt_le_one.mpr (gibbsPartition_le_one_of_nonneg hnn₂)
  have hpart := abs_sqrt_gibbsPartition_prior_sub_le_hellingerDist hΦ₁_prob hΦ₂_prob hnn₁ hnn₂
  refine ⟨?_, ?_⟩
  · have h1 := (hellingerDist_gibbsPosterior_prior_le hΦ₁_prob hΦ₂_prob hnn₁ hnn₂).1
    have hle_sqrt : gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ ≤
        √(gibbsPartition μ₁ Φ) ⊔ √(gibbsPartition μ₂ Φ) := by
      have s1 : gibbsPartition μ₁ Φ ≤ √(gibbsPartition μ₁ Φ) := by
        rw [Real.le_sqrt hZ₁.le hZ₁.le]; nlinarith [gibbsPartition_le_one_of_nonneg hnn₁]
      exact (min_le_left _ _).trans (s1.trans le_sup_left)
    have hinv := inv_anti₀ (lt_min hZ₁ hZ₂) hle_sqrt
    calc hellingerDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)
        ≤ (hellingerDist μ₁ μ₂ + hellingerDist μ₁ μ₂) /
            (√(gibbsPartition μ₁ Φ) ⊔ √(gibbsPartition μ₂ Φ)) :=
          h1.trans (div_le_div_of_nonneg_right (add_le_add le_rfl hpart) (by positivity))
      _ = 2 * hellingerDist μ₁ μ₂ * (√(gibbsPartition μ₁ Φ) ⊔ √(gibbsPartition μ₂ Φ))⁻¹ := by
          rw [div_eq_mul_inv]; ring
      _ ≤ 2 * hellingerDist μ₁ μ₂ * (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (mul_nonneg (by norm_num) (hellingerDist_nonneg _ _))
      _ = 2 / (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ) * hellingerDist μ₁ μ₂ := by ring
  · have hfac : |gibbsPartition μ₁ Φ - gibbsPartition μ₂ Φ| =
        |√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)| *
          (√(gibbsPartition μ₁ Φ) + √(gibbsPartition μ₂ Φ)) := by
      rw [abs_sub_comm (gibbsPartition μ₁ Φ),
        ← abs_of_pos (add_pos (Real.sqrt_pos.mpr hZ₁) (Real.sqrt_pos.mpr hZ₂)), ← abs_mul]
      congr 1; nlinarith [Real.sq_sqrt hZ₁.le, Real.sq_sqrt hZ₂.le]
    rw [hfac]
    exact (mul_le_mul hpart (by linarith) (by positivity) (hellingerDist_nonneg _ _)).trans_eq
      (mul_comm _ _)

/-- Local bi-Lipschitz equivalence for the prior-to-posterior map on any evidence level set
`{μ | gibbsPartition μ Φ = c}` for nonnegative `L^∞` misfits. -/
theorem hellingerDist_gibbsPosterior_prior_level_set_biLipschitz {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hΦ₁_inf : MemLp Φ ∞ μ₁) (hΦ₂_inf : MemLp Φ ∞ μ₂)
    (hnn₁ : 0 ≤ᵐ[μ₁] Φ) (hnn₂ : 0 ≤ᵐ[μ₂] Φ)
    (hZ : gibbsPartition μ₁ Φ = gibbsPartition μ₂ Φ) :
    (Real.exp (-(1 / 2 : ℝ) * lpNorm Φ ∞ μ₁) ⊓ Real.exp (-(1 / 2 : ℝ) * lpNorm Φ ∞ μ₂)) /
        √(gibbsPartition μ₁ Φ) * hellingerDist μ₁ μ₂ ≤
        hellingerDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ∧
      hellingerDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ≤
        hellingerDist μ₁ μ₂ / √(gibbsPartition μ₁ Φ) := by
  have hlo := (hellingerDist_gibbsPosterior_prior_ge hΦ₁_prob hΦ₂_prob hΦ₁_inf hΦ₂_inf).1
  have hup := (hellingerDist_gibbsPosterior_prior_le hΦ₁_prob hΦ₂_prob hnn₁ hnn₂).1
  rw [← hZ, sub_self, abs_zero, add_zero, max_self] at hup
  rw [← hZ, sub_self, abs_zero, zero_div, sub_zero, abs_of_nonneg (hellingerDist_nonneg _ _)] at hlo
  exact ⟨hlo, hup⟩

end PriorTriangle

end Papers.arxiv_2505_23541
