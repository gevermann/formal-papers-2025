module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyali Chakraborty, Dorin Ervin Dutkay,
   "Some Plancherel identities for unbounded subsets of $\mathbb R$ in duality",
   arXiv:2510.23754, https://arxiv.org/abs/2510.23754. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23754.Defs

import Mathlib.MeasureTheory.Covering.OneDim
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Converse Tiling Theorem for Spectral Pairs in $\mathbb{R}$

Proof of the converse direction of Theorem 1.8 in Chakraborty and Dutkay, *Some Plancherel
identities for unbounded subsets of $\mathbb R$ in duality* (`arXiv:2510.23754v2`, 2025,
revised `2026-03-04`): if an open set $\Omega \subseteq \mathbb{R}$ admits the dual band spectral
pair measure $\mu = p \mathrm{Leb}_{[-1/(2p), 1/(2p)] + \mathbb{Z}}$ ($p \ge 2$), then $\Omega$
tiles $\mathbb{R}$ by $\{0, 1, \dots, p - 1\}$.

## Main declarations

* `Papers.arxiv_2510_23754.prop_2_11`, `Papers.arxiv_2510_23754.prop_2_11_lp`
* `Papers.arxiv_2510_23754.prop_2_12`
* `Papers.arxiv_2510_23754.eq_2_7`
* `Papers.arxiv_2510_23754.lemma_2_13_i`, `Papers.arxiv_2510_23754.lemma_2_13_ii`
* `Papers.arxiv_2510_23754.lemma_2_14_i`, `Papers.arxiv_2510_23754.lemma_2_14_ii`,
  `Papers.arxiv_2510_23754.lemma_2_14_iii`
* `Papers.arxiv_2510_23754.ae_eq_of_subset_of_hasSpectralPairMeasure`
* `Papers.arxiv_2510_23754.ae_eq_periodCompletion_of_hasSpectralPairMeasure`
* `Papers.arxiv_2510_23754.tilesSpaceBy_digitSet_of_periodCompletion`

## Source correspondence

* `Unbounded_revised_version.tex` (`arXiv:2510.23754v2`, 2025, revised `2026-03-04`):
  * `\label{pr4}`: `prop_2_11`, `prop_2_11_lp`
  * `\label{pr5}`: `prop_2_12`
  * `\label{eq5.1}`: `eq_2_7`
  * `\label{lem6}`: `lemma_2_13_i`, `lemma_2_13_ii`
  * `\label{lem7}`: `lemma_2_14_i`, `lemma_2_14_ii`, `lemma_2_14_iii`
  * `\label{lem8}`: `ae_eq_of_subset_of_hasSpectralPairMeasure`,
    `ae_eq_periodCompletion_of_hasSpectralPairMeasure`,
    `tilesSpaceBy_digitSet_of_periodCompletion` (proved up to Lebesgue measure zero as
    $\Omega =^{\mathrm{a.e.}} \tilde{\Omega}$, which suffices to deduce
    `TilesSpaceBy Ω (digitSet p)`)
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2510_23754

/-! ### 1. $(1/p)$-periodicity of periodized Fourier products (Proposition 2.11) -/

section Prop211

private def dualBaseIcc (p : ℕ) : Set ℝ := Set.Icc (-(1 / (2 * (p : ℝ)))) (1 / (2 * (p : ℝ)))
private def dualBaseIco (p : ℕ) : Set ℝ := Set.Ico (-(1 / (2 * (p : ℝ)))) (1 / (2 * (p : ℝ)))

private lemma mem_vadd_iff {c x : ℝ} {S : Set ℝ} : x ∈ c +ᵥ S ↔ x - c ∈ S := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]

private lemma pairwiseDisjoint_dualBaseIcc {p : ℕ} (hp : 2 ≤ p) :
    Pairwise (Disjoint on fun k : ℤ ↦ (k : ℝ) +ᵥ dualBaseIcc p) := by
  intro k₁ k₂ hne
  change Disjoint ((k₁ : ℝ) +ᵥ dualBaseIcc p) ((k₂ : ℝ) +ᵥ dualBaseIcc p)
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  rw [mem_vadd_iff] at hx₁ hx₂; simp only [dualBaseIcc, Set.mem_Icc] at hx₁ hx₂
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hhalf : 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ)) = 1 / (p : ℝ) := by field_simp; ring
  have hlt1 : |(k₁ : ℝ) - (k₂ : ℝ)| < 1 :=
    lt_of_le_of_lt (abs_le.mpr ⟨by linarith, by linarith⟩)
      ((div_lt_one hp_pos).mpr (by exact_mod_cast (by omega : 1 < p)))
  have hk_eq : (k₁ : ℝ) = (k₂ : ℝ) := by
    by_contra hne'
    have hge1 : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
      rw [show (k₁ : ℝ) - (k₂ : ℝ) = ((k₁ - k₂ : ℤ) : ℝ) by push_cast; ring, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hne' (congrArg Int.cast h))
    linarith
  exact hne (Int.cast_injective hk_eq)

private lemma integral_iUnion_vadd_eq_tsum {I : Set ℝ} (hI : MeasurableSet I)
    {c : ℤ → ℝ} (hdisj : Pairwise (Disjoint on fun k : ℤ ↦ c k +ᵥ I))
    {G : ℝ → ℂ} (hG : IntegrableOn G (⋃ k : ℤ, c k +ᵥ I) volume) :
    (∀ k : ℤ, Integrable (fun t ↦ G (t + c k)) (volume.restrict I)) ∧
      (Summable fun k : ℤ ↦ ∫ t in I, ‖G (t + c k)‖ ∂volume) ∧
      ∫ t in ⋃ k : ℤ, c k +ᵥ I, G t ∂volume = ∑' k : ℤ, ∫ t in I, G (t + c k) ∂volume := by
  have hm_k : ∀ k : ℤ, MeasurableSet (c k +ᵥ I) := fun _ ↦ hI.const_vadd _
  have hmp_k : ∀ k : ℤ,
      MeasurePreserving (fun t : ℝ ↦ t + c k) (volume.restrict I) (volume.restrict (c k +ᵥ I)) :=
    fun k ↦ by
      have h0 := (measurePreserving_add_right volume (c k)).restrict_preimage (hm_k k)
      have hpre : (fun t : ℝ ↦ t + c k) ⁻¹' (c k +ᵥ I) = I := by
        ext t; simp only [Set.mem_preimage, mem_vadd_iff, add_sub_cancel_right]
      rwa [hpre] at h0
  have hint_k : ∀ k : ℤ, Integrable (fun t ↦ G (t + c k)) (volume.restrict I) := fun k ↦
    ((hmp_k k).integrable_comp_emb (measurableEmbedding_addRight (c k))).mpr
      (hG.mono_set (Set.subset_iUnion (fun m : ℤ ↦ c m +ᵥ I) k))
  have hsum : Summable fun k : ℤ ↦ ∫ t in I, ‖G (t + c k)‖ ∂volume := by
    have hfin : (∑' k : ℤ, ENNReal.ofReal (∫ t in I, ‖G (t + c k)‖ ∂volume)) < ⊤ := by
      have hterm : (fun k : ℤ ↦ ENNReal.ofReal (∫ t in I, ‖G (t + c k)‖ ∂volume)) =
          fun k : ℤ ↦ ∫⁻ t in c k +ᵥ I, ‖G t‖ₑ ∂volume := funext fun k ↦ by
        rw [ofReal_integral_norm_eq_lintegral_eNorm (hint_k k)]
        exact (hmp_k k).lintegral_comp_emb (measurableEmbedding_addRight _) (fun t ↦ ‖G t‖ₑ)
      rw [hterm, ← lintegral_iUnion hm_k hdisj]; exact hG.2
    refine summable_of_sum_le
      (c := (∑' k : ℤ, ENNReal.ofReal (∫ t in I, ‖G (t + c k)‖ ∂volume)).toReal)
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun s ↦ ?_
    have hle : ENNReal.ofReal (∑ k ∈ s, ∫ t in I, ‖G (t + c k)‖ ∂volume) ≤
        ∑' k : ℤ, ENNReal.ofReal (∫ t in I, ‖G (t + c k)‖ ∂volume) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _]
      exact sum_le_tsum s
    simpa [ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)] using
      ENNReal.toReal_mono hfin.ne hle
  refine ⟨hint_k, hsum, ?_⟩
  rw [integral_iUnion hm_k hdisj hG]
  exact tsum_congr fun k ↦ ((hmp_k k).integral_comp (measurableEmbedding_addRight _) G).symm

private lemma fourier_indicator_mul_expChar1D (Ω : Set ℝ) (f : ℝ → ℂ) (a t : ℝ) :
    𝓕 (Ω.indicator (fun x ↦ expChar1D a x * f x)) t = 𝓕 (Ω.indicator f) (t - a) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Ω
  · simp only [Set.indicator_of_mem hx, smul_eq_mul, expChar1D_def, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · simp [hx]

private lemma integrableOn_mul_expChar1D {Ω : Set ℝ} {f : ℝ → ℂ}
    (hf₁ : IntegrableOn f Ω volume) (a : ℝ) :
    IntegrableOn (fun x ↦ expChar1D a x * f x) Ω volume :=
  hf₁.norm.mono' ((continuous_expChar1D a).aestronglyMeasurable.mul hf₁.1)
    (ae_of_all _ fun x ↦ by simp)

private lemma memLp_mul_expChar1D {Ω : Set ℝ} {f : ℝ → ℂ}
    (hf₂ : MemLp f 2 (volume.restrict Ω)) (a : ℝ) :
    MemLp (fun x ↦ expChar1D a x * f x) 2 (volume.restrict Ω) :=
  hf₂.norm.mono' ((continuous_expChar1D a).aestronglyMeasurable.mul hf₂.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by simp)

private lemma spectralPair_inner_fourier_shift {Ω : Set ℝ} {p : ℕ}
    (hspec : HasSpectralPairMeasure Ω (dualBandMeasure p))
    {f g : ℝ → ℂ} (hf₁ : IntegrableOn f Ω volume) (hf₂ : MemLp f 2 (volume.restrict Ω))
    (hg₁ : IntegrableOn g Ω volume) (hg₂ : MemLp g 2 (volume.restrict Ω)) (a : ℝ) :
    ∫ t, 𝓕 (Ω.indicator f) (t - a) * star (𝓕 (Ω.indicator g) (t - a)) ∂dualBandMeasure p =
      ∫ x in Ω, f x * star (g x) ∂volume := by
  let fa : ℝ → ℂ := fun x ↦ expChar1D a x * f x
  let ga : ℝ → ℂ := fun x ↦ expChar1D a x * g x
  have hfa₁ := integrableOn_mul_expChar1D hf₁ a; have hga₁ := integrableOn_mul_expChar1D hg₁ a
  have hfa₂ := memLp_mul_expChar1D hf₂ a; have hga₂ := memLp_mul_expChar1D hg₂ a
  let U := spectralPairFourierEquiv hspec
  have hinner : ⟪U (hga₂.toLp ga), U (hfa₂.toLp fa)⟫_ℂ = ⟪hga₂.toLp ga, hfa₂.toLp fa⟫_ℂ :=
    U.inner_map_map _ _
  rw [L2.inner_def, L2.inner_def] at hinner
  have hlhs : ∫ t, ⟪(U (hga₂.toLp ga) : ℝ → ℂ) t, (U (hfa₂.toLp fa) : ℝ → ℂ) t⟫_ℂ
      ∂dualBandMeasure p =
      ∫ t, 𝓕 (Ω.indicator f) (t - a) * star (𝓕 (Ω.indicator g) (t - a)) ∂dualBandMeasure p := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_spectralPairFourierEquiv_of_integrableOn hspec hga₁ hga₂,
      coeFn_spectralPairFourierEquiv_of_integrableOn hspec hfa₁ hfa₂] with t hgt hft
    rw [hgt, hft, fourier_indicator_mul_expChar1D Ω g a t, fourier_indicator_mul_expChar1D Ω f a t,
      RCLike.inner_apply, ← Complex.star_def, mul_comm]
  have hrhs : ∫ x in Ω, ⟪(hga₂.toLp ga : ℝ → ℂ) x, (hfa₂.toLp fa : ℝ → ℂ) x⟫_ℂ ∂volume =
      ∫ x in Ω, f x * star (g x) ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hga₂.coeFn_toLp, hfa₂.coeFn_toLp] with x hgx hfx
    rw [hgx, hfx, RCLike.inner_apply, ← Complex.star_def, star_mul]
    have hunit : star (expChar1D a x) * expChar1D a x = 1 := by
      rw [star_expChar1D, ← expChar1D_add_left, neg_add_cancel, expChar1D_zero_left]
    linear_combination (f x * star (g x)) * hunit
  exact hlhs.symm.trans (hinner.trans hrhs)

private lemma integrable_fourier_mul_star_shift {Ω : Set ℝ} {p : ℕ}
    (hspec : HasSpectralPairMeasure Ω (dualBandMeasure p))
    {f g : ℝ → ℂ} (hf₁ : IntegrableOn f Ω volume) (hf₂ : MemLp f 2 (volume.restrict Ω))
    (hg₁ : IntegrableOn g Ω volume) (hg₂ : MemLp g 2 (volume.restrict Ω)) (a : ℝ) :
    Integrable (fun t ↦ 𝓕 (Ω.indicator f) (t - a) * star (𝓕 (Ω.indicator g) (t - a)))
      (dualBandMeasure p) := by
  have hm1 := hspec.memLp_fourier (integrableOn_mul_expChar1D hf₁ a) (memLp_mul_expChar1D hf₂ a)
  have hm2 := hspec.memLp_fourier (integrableOn_mul_expChar1D hg₁ a) (memLp_mul_expChar1D hg₂ a)
  have heq : (fun t ↦ 𝓕 (Ω.indicator f) (t - a) * star (𝓕 (Ω.indicator g) (t - a))) =
      fun t ↦ 𝓕 (Ω.indicator (fun x ↦ expChar1D a x * f x)) t *
        star (𝓕 (Ω.indicator (fun x ↦ expChar1D a x * g x)) t) := funext fun t ↦ by
    rw [fourier_indicator_mul_expChar1D Ω f a t, fourier_indicator_mul_expChar1D Ω g a t]
  rw [heq]; exact hm1.integrable_mul hm2.star

private lemma dualBand_integral_eq_setIntegral_periodize {p : ℕ} (hp : 2 ≤ p)
    {F : ℝ → ℂ} (hF : Integrable F (dualBandMeasure p)) :
    (∫ t, F t ∂dualBandMeasure p = (p : ℂ) * ∫ t in dualBaseIcc p, periodizeFun F t ∂volume) ∧
      IntegrableOn (periodizeFun F) (dualBaseIcc p) volume := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hF_band : IntegrableOn F (⋃ k : ℤ, (k : ℝ) +ᵥ dualBaseIcc p) volume := by
    rw [dualBandMeasure_def, integrable_smul_measure (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top] at hF
    rwa [dualBandSet_def] at hF
  obtain ⟨hint_k, hsum_norm, hfold⟩ := integral_iUnion_vadd_eq_tsum measurableSet_Icc
    (pairwiseDisjoint_dualBaseIcc hp) hF_band
  have hint_band : ∫ t in dualBandSet p, F t ∂volume =
      ∫ t in dualBaseIcc p, periodizeFun F t ∂volume := by
    rw [dualBandSet_def, hfold, integral_tsum_of_summable_integral_norm hint_k hsum_norm]
    simp only [periodizeFun_def, dualBaseIcc]
  have hfin : (∑' k : ℤ, ENNReal.ofReal (∫ t in dualBaseIcc p, ‖F (t + (k : ℝ))‖ ∂volume)) < ⊤ := by
    dsimp only [dualBaseIcc]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_norm]
    exact ENNReal.ofReal_lt_top
  have hlint_sum : (∫⁻ t in dualBaseIcc p, ∑' k : ℤ, ‖F (t + (k : ℝ))‖ₑ ∂volume) < ⊤ := by
    calc ∫⁻ t in dualBaseIcc p, ∑' k : ℤ, ‖F (t + (k : ℝ))‖ₑ ∂volume
        = ∑' k : ℤ, ∫⁻ t in dualBaseIcc p, ‖F (t + (k : ℝ))‖ₑ ∂volume :=
          lintegral_tsum fun k ↦ (hint_k k).1.eNorm
      _ = ∑' k : ℤ, ENNReal.ofReal (∫ t in dualBaseIcc p, ‖F (t + (k : ℝ))‖ ∂volume) :=
          tsum_congr fun k ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hint_k k)).symm
      _ < ⊤ := hfin
  refine ⟨?_, ?_, ?_⟩
  · rw [dualBandMeasure_def, integral_smul_measure, Complex.real_smul,
      ENNReal.toReal_ofReal hp_pos.le, hint_band, Complex.ofReal_natCast]
  · have hsum_ae : ∀ᵐ t ∂volume.restrict (dualBaseIcc p), Summable fun k : ℤ ↦ F (t + (k : ℝ)) := by
      filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k ↦ (hint_k k).1.eNorm)
        hlint_sum.ne] with t ht
      refine Summable.of_norm (summable_of_sum_le
        (c := (∑' k : ℤ, ‖F (t + (k : ℝ))‖ₑ).toReal) (fun _ ↦ norm_nonneg _) fun s ↦ ?_)
      have hle : ENNReal.ofReal (∑ k ∈ s, ‖F (t + (k : ℝ))‖) ≤ ∑' k : ℤ, ‖F (t + (k : ℝ))‖ₑ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        simp only [ofReal_norm]; exact sum_le_tsum s
      simpa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] using
        ENNReal.toReal_mono ht.ne hle
    have haes : AEStronglyMeasurable (fun t ↦ ∑' k : ℤ, F (t + (k : ℝ)))
        (volume.restrict (dualBaseIcc p)) :=
      aestronglyMeasurable_of_tendsto_ae (u := Filter.atTop)
        (fun s : Finset ℤ ↦ Finset.aestronglyMeasurable_fun_sum s fun k _ ↦ (hint_k k).1)
        (by filter_upwards [hsum_ae] with t ht; exact ht.hasSum)
    exact haes.congr (ae_of_all _ fun t ↦ (periodizeFun_def F t).symm)
  · calc ∫⁻ t in dualBaseIcc p, ‖periodizeFun F t‖ₑ ∂volume
        ≤ ∫⁻ t in dualBaseIcc p, ∑' k : ℤ, ‖F (t + (k : ℝ))‖ₑ ∂volume :=
          setLIntegral_mono' measurableSet_Icc fun t _ ↦ by
            rw [periodizeFun_def]; exact eNorm_tsum_le_tsum_eNorm
      _ < ⊤ := hlint_sum

private lemma periodizeFun_ae_periodic_of_shift_integral {p : ℕ} (hp : 2 ≤ p)
    (F : ℝ → ℂ) (C : ℂ)
    (hint : ∀ a : ℝ, Integrable (fun t ↦ F (t - a)) (dualBandMeasure p))
    (hval : ∀ a : ℝ, ∫ t, F (t - a) ∂dualBandMeasure p = C) :
    (fun t ↦ periodizeFun F (t + 1 / (p : ℝ))) =ᵐ[volume] periodizeFun F := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
  let h : ℝ → ℂ := periodizeFun F
  let C' : ℂ := (p : ℂ)⁻¹ * C
  have hshift_int : ∀ a : ℝ,
      (∫ u in Set.Icc (-(1 / (2 * (p : ℝ))) - a) (1 / (2 * (p : ℝ)) - a), h u ∂volume = C') ∧
        IntegrableOn h (Set.Icc (-(1 / (2 * (p : ℝ))) - a) (1 / (2 * (p : ℝ)) - a)) volume := by
    intro a
    obtain ⟨hfold, hint_a⟩ := dualBand_integral_eq_setIntegral_periodize hp (hint a)
    have hconst := (hval a).symm.trans hfold
    have hper_eq : periodizeFun (fun t ↦ F (t - a)) = fun t ↦ h (t - a) := funext fun t ↦ by
      simp only [h, periodizeFun_def]; congr 1 with k; ring_nf
    rw [hper_eq] at hconst hint_a
    have hmp : MeasurePreserving (fun t : ℝ ↦ t - a) (volume.restrict (dualBaseIcc p))
        (volume.restrict (Set.Icc (-(1 / (2 * (p : ℝ))) - a) (1 / (2 * (p : ℝ)) - a))) := by
      have h0 := (measurePreserving_sub_right volume a).restrict_preimage
        (s := Set.Icc (-(1 / (2 * (p : ℝ))) - a) (1 / (2 * (p : ℝ)) - a)) measurableSet_Icc
      have hpre : (fun t : ℝ ↦ t - a) ⁻¹'
          Set.Icc (-(1 / (2 * (p : ℝ))) - a) (1 / (2 * (p : ℝ)) - a) = dualBaseIcc p := by
        ext t; simp only [Set.mem_preimage, Set.mem_Icc, dualBaseIcc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      rwa [hpre] at h0
    have heq_c : ∫ t in dualBaseIcc p, h (t - a) ∂volume = C' := by
      apply mul_left_cancel₀ hp_ne; dsimp only [C']
      rw [← hconst, ← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul]
    exact ⟨(hmp.integral_comp (measurableEmbedding_subRight a) h).symm.trans heq_c,
      (hmp.integrable_comp_emb (measurableEmbedding_subRight a)).mp hint_a⟩
  have hh_loc : LocallyIntegrable h volume := fun x ↦ by
    let r : ℝ := 1 / (2 * (p : ℝ)); have hr_pos : 0 < r := by positivity
    refine ⟨Set.Ioo (x - r) (x + r), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    exact (hshift_int (-x)).2.mono_set fun y hy ↦ by
      simp only [Set.mem_Ioo, Set.mem_Icc, r] at hy ⊢; exact ⟨by linarith, by linarith⟩
  have hhalf : 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ)) = 1 / (p : ℝ) := by field_simp; ring
  have havg_eq : ∀ b ε : ℝ, 0 < ε → ε < 1 / (p : ℝ) →
      (⨍ u in Set.Icc (b + 1 / (p : ℝ)) (b + 1 / (p : ℝ) + ε), h u ∂volume) =
        ⨍ u in Set.Icc b (b + ε), h u ∂volume := by
    intro b ε hε_pos hε_lt
    obtain ⟨hc₁, _⟩ := hshift_int (-(1 / (2 * (p : ℝ))) - b - ε)
    obtain ⟨hc₂, _⟩ := hshift_int (-(1 / (2 * (p : ℝ))) - b)
    have hI₁ : Set.Icc (-(1 / (2 * (p : ℝ))) - (-(1 / (2 * (p : ℝ))) - b - ε))
        (1 / (2 * (p : ℝ)) - (-(1 / (2 * (p : ℝ))) - b - ε)) =
        Set.Icc (b + ε) (b + 1 / (p : ℝ) + ε) := by
      ext u; simp only [Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hI₂ : Set.Icc (-(1 / (2 * (p : ℝ))) - (-(1 / (2 * (p : ℝ))) - b))
        (1 / (2 * (p : ℝ)) - (-(1 / (2 * (p : ℝ))) - b)) =
        Set.Icc b (b + 1 / (p : ℝ)) := by
      ext u; simp only [Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [hI₁, ← Measure.restrict_congr_set Ico_ae_eq_Icc] at hc₁
    rw [hI₂, ← Measure.restrict_congr_set Ico_ae_eq_Icc] at hc₂
    have hint_Ico : ∀ u v : ℝ, IntegrableOn h (Set.Ico u v) volume := fun u v ↦ by
      rw [IntegrableOn, Measure.restrict_congr_set Ico_ae_eq_Icc]
      exact hh_loc.integrableOn_isCompact isCompact_Icc
    rw [← Set.Ico_union_Ico_eq_Ico (b := b + 1 / (p : ℝ)) (by linarith) (by linarith),
      setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico
        (hint_Ico _ _) (hint_Ico _ _)] at hc₁
    rw [← Set.Ico_union_Ico_eq_Ico (b := b + ε) (by linarith) (by linarith),
      setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico
        (hint_Ico _ _) (hint_Ico _ _)] at hc₂
    have hint_eq : ∫ u in Set.Icc (b + 1 / (p : ℝ)) (b + 1 / (p : ℝ) + ε), h u ∂volume =
        ∫ u in Set.Icc b (b + ε), h u ∂volume := by
      rw [← Measure.restrict_congr_set Ico_ae_eq_Icc, ← Measure.restrict_congr_set Ico_ae_eq_Icc]
      have hsub := congrArg₂ (· - ·) hc₁ hc₂; linear_combination hsub
    simp only [setAverage_eq, Measure.real_def, Real.volume_Icc,
      show b + 1 / (p : ℝ) + ε - (b + 1 / (p : ℝ)) = ε by ring,
      show b + ε - b = ε by ring, hint_eq]
  have hdiff_ae : ∀ᵐ x ∂volume,
      Tendsto (fun ε : ℝ ↦ ⨍ u in Set.Icc x (x + ε), h u ∂volume) (𝓝[>] 0) (𝓝 (h x)) := by
    filter_upwards
      [(IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average
        hh_loc] with x hx
    have h0 : Tendsto (fun ε : ℝ ↦ x + ε) (𝓝 0) (𝓝 x) := by
      simpa using (continuous_id.const_add x).tendsto (0 : ℝ)
    have hadd : Tendsto (fun ε : ℝ ↦ x + ε) (𝓝[>] 0) (𝓝[>] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h0.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ by simpa using hε)
    exact (hx.comp (Real.tendsto_Icc_vitaliFamily_right x)).comp hadd
  filter_upwards [hdiff_ae,
    (measurePreserving_add_right volume (1 / (p : ℝ))).quasiMeasurePreserving.ae hdiff_ae] with
    b hb hb_shift
  have hev : (fun ε : ℝ ↦ ⨍ u in Set.Icc (b + 1 / (p : ℝ)) (b + 1 / (p : ℝ) + ε), h u ∂volume) =ᶠ[
      𝓝[>] 0] fun ε : ℝ ↦ ⨍ u in Set.Icc b (b + ε), h u ∂volume := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (p : ℝ))] with ε hε
    exact havg_eq b ε hε.1 hε.2
  exact tendsto_nhds_unique (hb_shift.congr' hev) hb

/-- **Proposition 2.11** (`\label{pr4}`): if `Ω` and `dualBandMeasure p` (`p ≥ 2`) form a
spectral pair, then for any `f, g ∈ L¹(Ω) ∩ L²(Ω)`, the `1`-periodization
`Per(𝓕(1_Ω f) · conj(𝓕(1_Ω g)))` is almost everywhere `(1/p)`-periodic on `ℝ`. -/
theorem prop_2_11 {Ω : Set ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hspec : HasSpectralPairMeasure Ω (dualBandMeasure p))
    {f g : ℝ → ℂ} (hf₁ : IntegrableOn f Ω volume) (hf₂ : MemLp f 2 (volume.restrict Ω))
    (hg₁ : IntegrableOn g Ω volume) (hg₂ : MemLp g 2 (volume.restrict Ω)) :
    (fun t ↦ periodizeFun (fun u ↦ 𝓕 (Ω.indicator f) u * star (𝓕 (Ω.indicator g) u))
      (t + 1 / (p : ℝ))) =ᵐ[volume]
      periodizeFun (fun u ↦ 𝓕 (Ω.indicator f) u * star (𝓕 (Ω.indicator g) u)) :=
  periodizeFun_ae_periodic_of_shift_integral hp
    (fun u ↦ 𝓕 (Ω.indicator f) u * star (𝓕 (Ω.indicator g) u))
    (∫ x in Ω, f x * star (g x) ∂volume)
    (integrable_fourier_mul_star_shift hspec hf₁ hf₂ hg₁ hg₂)
    (spectralPair_inner_fourier_shift hspec hf₁ hf₂ hg₁ hg₂)

private lemma tendsto_truncate_lp {Ω : Set ℝ} (u : Lp ℂ 2 (volume.restrict Ω)) :
    ∃ (un : ℕ → ℝ → ℂ) (_ : ∀ N : ℕ, IntegrableOn (un N) Ω volume)
      (hun_mem : ∀ N : ℕ, MemLp (un N) 2 (volume.restrict Ω)),
      Tendsto (fun N : ℕ ↦ (hun_mem N).toLp (un N)) atTop (𝓝 u) := by
  let u₀ : ℝ → ℂ := u
  have hu₂ : MemLp u₀ 2 (volume.restrict Ω) := Lp.memLp u
  let un : ℕ → ℝ → ℂ := fun N ↦ (Metric.closedBall (0 : ℝ) ((N : ℝ) + 1)).indicator u₀
  have hun_int : ∀ N : ℕ, IntegrableOn (un N) Ω volume := fun N ↦ by
    have hfin : Fact (volume.restrict Ω (Metric.closedBall (0 : ℝ) ((N : ℝ) + 1)) < ⊤) :=
      ⟨(Measure.restrict_apply_le _ _).trans_lt measure_closedBall_lt_top⟩
    exact (integrable_indicator_iff measurableSet_closedBall).mpr
      ((hu₂.restrict (Metric.closedBall (0 : ℝ) ((N : ℝ) + 1))).integrable one_le_two)
  have hun_mem : ∀ N : ℕ, MemLp (un N) 2 (volume.restrict Ω) := fun N ↦
    MemLp.indicator measurableSet_closedBall.nullMeasurableSet hu₂
  refine ⟨un, hun_int, hun_mem, ?_⟩
  have hu_eq : hu₂.toLp u₀ = u := Lp.ext hu₂.coeFn_toLp
  rw [← hu_eq, Metric.tendsto_atTop]
  intro ε hε
  have htend0 : Tendsto (fun N : ℕ ↦ ∫ x in Ω, ‖u₀ x - un N x‖ ^ 2 ∂volume)
      atTop (𝓝 (∫ _ in Ω, (0 : ℝ) ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖u₀ x‖ ^ 2)
      (fun N ↦ ((continuous_pow 2).comp_aestronglyMeasurable
        (continuous_norm.comp_aestronglyMeasurable (hu₂.aestronglyMeasurable.sub
          (hun_mem N).aestronglyMeasurable))))
      (hu₂.integrable_norm_pow two_ne_zero)
      (fun N ↦ ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ Metric.closedBall (0 : ℝ) ((N : ℝ) + 1) <;> simp [un, hx])
      (ae_of_all _ fun x ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.mem_atTop (Nat.ceil ‖x‖)] with N hN
        have hx : x ∈ Metric.closedBall (0 : ℝ) ((N : ℝ) + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (Nat.le_ceil ‖x‖).trans (by exact_mod_cast (by omega : Nat.ceil ‖x‖ ≤ N + 1))
        simp [un, hx])
  rw [integral_zero] at htend0
  obtain ⟨N₀, hN₀⟩ := ((tendsto_order.mp htend0).2 (ε ^ 2) (sq_pos_of_pos hε)).exists
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hmono : (∫ x in Ω, ‖u₀ x - un N x‖ ^ 2 ∂volume) ≤
      ∫ x in Ω, ‖u₀ x - un N₀ x‖ ^ 2 ∂volume := by
    refine integral_mono ((hu₂.sub (hun_mem N)).integrable_norm_pow two_ne_zero)
      ((hu₂.sub (hun_mem N₀)).integrable_norm_pow two_ne_zero) fun x ↦ ?_
    by_cases hx₀ : x ∈ Metric.closedBall (0 : ℝ) ((N₀ : ℝ) + 1)
    · have hxN : x ∈ Metric.closedBall (0 : ℝ) ((N : ℝ) + 1) :=
        Metric.closedBall_subset_closedBall (by exact_mod_cast (by omega : N₀ + 1 ≤ N + 1)) hx₀
      simp [un, hx₀, hxN]
    · by_cases hxN : x ∈ Metric.closedBall (0 : ℝ) ((N : ℝ) + 1) <;> simp [un, hx₀, hxN]
  have hdist_sq : dist ((hun_mem N).toLp (un N)) (hu₂.toLp u₀) ^ 2 =
      ∫ x in Ω, ‖u₀ x - un N x‖ ^ 2 ∂volume := by
    rw [dist_comm, dist_eq_norm, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    change Complex.reCLM (∫ x in Ω, ⟪((hu₂.toLp u₀ - (hun_mem N).toLp (un N) :
      Lp ℂ 2 (volume.restrict Ω)) : ℝ → ℂ) x, _⟫_ℂ) = _
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hu₂.toLp u₀) ((hun_mem N).toLp (un N)),
      hu₂.coeFn_toLp, (hun_mem N).coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3, Complex.reCLM_apply, RCLike.inner_apply,
      RCLike.mul_conj]; norm_cast
  nlinarith [dist_nonneg (x := (hun_mem N).toLp (un N)) (y := hu₂.toLp u₀)]

private lemma coeFn_fourier_extendZeroLp_toLp {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    {u : ℝ → ℂ} (hu₁ : IntegrableOn u Ω volume) (hu₂ : MemLp u 2 (volume.restrict Ω)) :
    (𝓕 (extendZeroLp hΩ (hu₂.toLp u)) : Lp ℂ 2 volume) =ᵐ[volume] 𝓕 (Ω.indicator u) := by
  have hu_ind1 : Integrable (Ω.indicator u) volume := (integrable_indicator_iff hΩ).mpr hu₁
  have hu_ind2 : MemLp (Ω.indicator u) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hu₂
  have hext : extendZeroLp hΩ (hu₂.toLp u) = hu_ind2.toLp (Ω.indicator u) := by
    apply Lp.ext
    refine (coeFn_extendZeroLp hΩ (hu₂.toLp u)).trans ?_
    have h1 : Ω.indicator ((hu₂.toLp u : ℝ → ℂ)) =ᵐ[volume] Ω.indicator u := by
      rw [Filter.EventuallyEq, ae_iff]
      have hsub : {x : ℝ | ¬ Ω.indicator ((hu₂.toLp u : ℝ → ℂ)) x = Ω.indicator u x} =
          {x : ℝ | ¬ (hu₂.toLp u : ℝ → ℂ) x = u x} ∩ Ω := by
        ext x; by_cases hx : x ∈ Ω <;> simp [hx]
      rw [hsub, ← Measure.restrict_apply' hΩ]; exact ae_iff.mp hu₂.coeFn_toLp
    exact h1.trans hu_ind2.coeFn_toLp.symm
  rw [hext]
  exact hu_ind1.coeFn_fourier_toLp hu_ind2

private lemma integrable_fourier_extendZeroLp_mul_star_shift {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    (p : ℕ) (f g : Lp ℂ 2 (volume.restrict Ω)) (a : ℝ) :
    Integrable
      (fun t ↦ (𝓕 (extendZeroLp hΩ f) : Lp ℂ 2 volume) (t - a) *
        star ((𝓕 (extendZeroLp hΩ g) : Lp ℂ 2 volume) (t - a)))
      (dualBandMeasure p) := by
  have hfa : MemLp (fun t ↦ (𝓕 (extendZeroLp hΩ f) : Lp ℂ 2 volume) (t - a)) 2 volume := by
    simpa [Function.comp_def] using
      (Lp.memLp (𝓕 (extendZeroLp hΩ f))).comp_measurePreserving
        (measurePreserving_sub_right volume a)
  have hga : MemLp (fun t ↦ (𝓕 (extendZeroLp hΩ g) : Lp ℂ 2 volume) (t - a)) 2 volume := by
    simpa [Function.comp_def] using
      (Lp.memLp (𝓕 (extendZeroLp hΩ g))).comp_measurePreserving
        (measurePreserving_sub_right volume a)
  have hfa_band : MemLp (fun t ↦ (𝓕 (extendZeroLp hΩ f) : Lp ℂ 2 volume) (t - a)) 2
      (dualBandMeasure p) :=
    (hfa.smul_measure ENNReal.ofReal_ne_top).mono_measure (dualBandMeasure_le_smul_volume p)
  have hga_band : MemLp (fun t ↦ (𝓕 (extendZeroLp hΩ g) : Lp ℂ 2 volume) (t - a)) 2
      (dualBandMeasure p) :=
    (hga.smul_measure ENNReal.ofReal_ne_top).mono_measure (dualBandMeasure_le_smul_volume p)
  exact hfa_band.integrable_mul hga_band.star

private lemma spectralPair_inner_fourier_extendZeroLp_shift {Ω : Set ℝ} {p : ℕ}
    (hspec : HasSpectralPairMeasure Ω (dualBandMeasure p))
    (f g : Lp ℂ 2 (volume.restrict Ω)) (a : ℝ) :
    ∫ t, (𝓕 (extendZeroLp hspec.measurableSet f) : Lp ℂ 2 volume) (t - a) *
      star ((𝓕 (extendZeroLp hspec.measurableSet g) : Lp ℂ 2 volume) (t - a)) ∂dualBandMeasure p =
      ∫ x in Ω, (f : ℝ → ℂ) x * star ((g : ℝ → ℂ) x) ∂volume := by
  let hΩ := hspec.measurableSet
  obtain ⟨fn, hfn_int, hfn_mem, hfn_tend⟩ := tendsto_truncate_lp f
  obtain ⟨gn, hgn_int, hgn_mem, hgn_tend⟩ := tendsto_truncate_lp g
  let R : Lp ℂ 2 volume →L[ℝ] Lp ℂ 2 (dualBandMeasure p) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (dualBandMeasure_le_smul_volume p)
  let shift_a (H : Lp ℂ 2 volume) : Lp ℂ 2 volume :=
    ((Lp.memLp H).comp_measurePreserving (measurePreserving_sub_right volume a)).toLp
      (fun t ↦ (H : ℝ → ℂ) (t - a))
  have hshift_isom : Isometry shift_a := by
    refine isometry_iff_dist_eq.mpr fun H₁ H₂ ↦ ?_
    have hsq : dist (shift_a H₁) (shift_a H₂) ^ 2 = dist H₁ H₂ ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, L2.inner_def]
      change Complex.reCLM (∫ t, ⟪((shift_a H₁ - shift_a H₂ : Lp ℂ 2 volume) : ℝ → ℂ) t,
        ((shift_a H₁ - shift_a H₂ : Lp ℂ 2 volume) : ℝ → ℂ) t⟫_ℂ) =
        Complex.reCLM (∫ t, ⟪((H₁ - H₂ : Lp ℂ 2 volume) : ℝ → ℂ) t,
          ((H₁ - H₂ : Lp ℂ 2 volume) : ℝ → ℂ) t⟫_ℂ)
      congr 1
      have hsub_ae : ((shift_a H₁ - shift_a H₂ : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
          fun t ↦ ((H₁ - H₂ : Lp ℂ 2 volume) : ℝ → ℂ) (t - a) := by
        have hH1 : (shift_a H₁ : ℝ → ℂ) =ᵐ[volume] fun t ↦ (H₁ : ℝ → ℂ) (t - a) :=
          ((Lp.memLp H₁).comp_measurePreserving
            (measurePreserving_sub_right volume a)).coeFn_toLp
        have hH2 : (shift_a H₂ : ℝ → ℂ) =ᵐ[volume] fun t ↦ (H₂ : ℝ → ℂ) (t - a) :=
          ((Lp.memLp H₂).comp_measurePreserving
            (measurePreserving_sub_right volume a)).coeFn_toLp
        have hsub := (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae
          (Lp.coeFn_sub H₁ H₂)
        filter_upwards [Lp.coeFn_sub (shift_a H₁) (shift_a H₂), hH1, hH2, hsub] with t ht h1 h2 hs
        rw [ht, Pi.sub_apply, h1, h2, hs, Pi.sub_apply]
      have hcongr : ∫ t, ⟪((shift_a H₁ - shift_a H₂ : Lp ℂ 2 volume) : ℝ → ℂ) t,
          ((shift_a H₁ - shift_a H₂ : Lp ℂ 2 volume) : ℝ → ℂ) t⟫_ℂ =
          ∫ t, ⟪((H₁ - H₂ : Lp ℂ 2 volume) : ℝ → ℂ) (t - a),
            ((H₁ - H₂ : Lp ℂ 2 volume) : ℝ → ℂ) (t - a)⟫_ℂ := by
        refine integral_congr_ae ?_
        filter_upwards [hsub_ae] with t ht; rw [ht]
      rw [hcongr]
      exact (measurePreserving_sub_right volume a).integral_comp
        (measurableEmbedding_subRight a)
        (fun t ↦ ⟪((H₁ - H₂ : Lp ℂ 2 volume) : ℝ → ℂ) t,
          ((H₁ - H₂ : Lp ℂ 2 volume) : ℝ → ℂ) t⟫_ℂ)
    nlinarith [dist_nonneg (x := shift_a H₁) (y := shift_a H₂), dist_nonneg (x := H₁) (y := H₂)]
  let S : Lp ℂ 2 (volume.restrict Ω) → Lp ℂ 2 (dualBandMeasure p) :=
    R ∘ shift_a ∘ ⇑(Lp.fourierTransformₗᵢ ℝ ℂ) ∘ ⇑(extendZeroLp hΩ)
  have hS_cont : Continuous S :=
    R.continuous.comp (hshift_isom.continuous.comp
      ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp (extendZeroLp hΩ).continuous))
  have hac : dualBandMeasure p ≪ volume := Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦
    le_zero_iff.mp ((dualBandMeasure_le_smul_volume p s).trans (by simp [hs0]))
  have hS_ae : ∀ u : Lp ℂ 2 (volume.restrict Ω),
      (S u : ℝ → ℂ) =ᵐ[dualBandMeasure p]
        fun t ↦ (𝓕 (extendZeroLp hΩ u) : Lp ℂ 2 volume) (t - a) := fun u ↦ by
    let H : Lp ℂ 2 volume := 𝓕 (extendZeroLp hΩ u)
    have hR : (S u : ℝ → ℂ) =ᵐ[dualBandMeasure p] (shift_a H : ℝ → ℂ) :=
      Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
        (dualBandMeasure_le_smul_volume p) (shift_a H)
    have hsh : (shift_a H : ℝ → ℂ) =ᵐ[volume] fun t ↦ (H : ℝ → ℂ) (t - a) :=
      ((Lp.memLp H).comp_measurePreserving
        (measurePreserving_sub_right volume a)).coeFn_toLp
    exact hR.trans (ae_iff.mpr (hac (ae_iff.mp hsh)))
  have hS_toLp_ae : ∀ {u : ℝ → ℂ} (hu₁ : IntegrableOn u Ω volume)
      (hu₂ : MemLp u 2 (volume.restrict Ω)),
      (S (hu₂.toLp u) : ℝ → ℂ) =ᵐ[dualBandMeasure p]
        fun t ↦ 𝓕 (Ω.indicator u) (t - a) := fun {u} hu₁ hu₂ ↦ by
    have hfour := (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae
      (coeFn_fourier_extendZeroLp_toLp hΩ hu₁ hu₂)
    exact (hS_ae (hu₂.toLp u)).trans (ae_iff.mpr (hac (ae_iff.mp hfour)))
  have hlim_L : Tendsto (fun N : ℕ ↦ ⟪S ((hgn_mem N).toLp (gn N)), S ((hfn_mem N).toLp (fn N))⟫_ℂ)
      atTop (𝓝 ⟪S g, S f⟫_ℂ) :=
    (hS_cont.continuousAt.tendsto.comp hgn_tend).inner (hS_cont.continuousAt.tendsto.comp hfn_tend)
  have hlim_R : Tendsto (fun N : ℕ ↦ ⟪(hgn_mem N).toLp (gn N), (hfn_mem N).toLp (fn N)⟫_ℂ)
      atTop (𝓝 ⟪g, f⟫_ℂ) :=
    hgn_tend.inner hfn_tend
  have hlim_eq : Tendsto (fun N : ℕ ↦ ⟪S ((hgn_mem N).toLp (gn N)), S ((hfn_mem N).toLp (fn N))⟫_ℂ)
      atTop (𝓝 ⟪g, f⟫_ℂ) :=
    hlim_R.congr fun N ↦ by
      rw [L2.inner_def, L2.inner_def]
      have hlhs : ∫ t, ⟪(S ((hgn_mem N).toLp (gn N)) : ℝ → ℂ) t,
          (S ((hfn_mem N).toLp (fn N)) : ℝ → ℂ) t⟫_ℂ ∂dualBandMeasure p =
          ∫ t, 𝓕 (Ω.indicator (fn N)) (t - a) *
            star (𝓕 (Ω.indicator (gn N)) (t - a)) ∂dualBandMeasure p := by
        refine integral_congr_ae ?_
        filter_upwards [hS_toLp_ae (hgn_int N) (hgn_mem N),
          hS_toLp_ae (hfn_int N) (hfn_mem N)] with t hgt hft
        rw [hgt, hft, RCLike.inner_apply, ← Complex.star_def, mul_comm]
      have hrhs : ∫ x in Ω, ⟪((hgn_mem N).toLp (gn N) : ℝ → ℂ) x,
          ((hfn_mem N).toLp (fn N) : ℝ → ℂ) x⟫_ℂ ∂volume =
          ∫ x in Ω, fn N x * star (gn N x) ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [(hgn_mem N).coeFn_toLp, (hfn_mem N).coeFn_toLp] with x hgx hfx
        rw [hgx, hfx, RCLike.inner_apply, ← Complex.star_def, mul_comm]
      rw [hlhs, hrhs]
      exact (spectralPair_inner_fourier_shift hspec (hfn_int N) (hfn_mem N)
        (hgn_int N) (hgn_mem N) a).symm
  have hinner_eq : ⟪S g, S f⟫_ℂ = ⟪g, f⟫_ℂ := tendsto_nhds_unique hlim_L hlim_eq
  rw [L2.inner_def, L2.inner_def] at hinner_eq
  have hlhs_f : ∫ t, ⟪(S g : ℝ → ℂ) t, (S f : ℝ → ℂ) t⟫_ℂ ∂dualBandMeasure p =
      ∫ t, (𝓕 (extendZeroLp hΩ f) : Lp ℂ 2 volume) (t - a) *
        star ((𝓕 (extendZeroLp hΩ g) : Lp ℂ 2 volume) (t - a)) ∂dualBandMeasure p := by
    refine integral_congr_ae ?_
    filter_upwards [hS_ae g, hS_ae f] with t hgt hft
    rw [hgt, hft, RCLike.inner_apply, ← Complex.star_def, mul_comm]
  have hrhs_f : ∫ x in Ω, ⟪(g : ℝ → ℂ) x, (f : ℝ → ℂ) x⟫_ℂ ∂volume =
      ∫ x in Ω, (f : ℝ → ℂ) x * star ((g : ℝ → ℂ) x) ∂volume := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, ← Complex.star_def, mul_comm]
  exact hlhs_f.symm.trans (hinner_eq.trans hrhs_f)

/-- **Proposition 2.11 (`L²` Plancherel version)** (`\label{pr4}`): if `Ω` and
`dualBandMeasure p` (`p ≥ 2`) form a spectral pair, then for all
`f, g : Lp ℂ 2 (volume.restrict Ω)`, the `1`-periodization
`Per(𝓕(extendZeroLp f) · conj(𝓕(extendZeroLp g)))` is almost everywhere `(1/p)`-periodic on `ℝ`. -/
theorem prop_2_11_lp {Ω : Set ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hspec : HasSpectralPairMeasure Ω (dualBandMeasure p))
    (f g : Lp ℂ 2 (volume.restrict Ω)) :
    (fun t ↦ periodizeFun
      (fun u ↦ (𝓕 (extendZeroLp hspec.measurableSet f) : Lp ℂ 2 volume) u *
        star ((𝓕 (extendZeroLp hspec.measurableSet g) : Lp ℂ 2 volume) u))
      (t + 1 / (p : ℝ))) =ᵐ[volume]
      periodizeFun
        (fun u ↦ (𝓕 (extendZeroLp hspec.measurableSet f) : Lp ℂ 2 volume) u *
          star ((𝓕 (extendZeroLp hspec.measurableSet g) : Lp ℂ 2 volume) u)) :=
  periodizeFun_ae_periodic_of_shift_integral hp
    (fun u ↦ (𝓕 (extendZeroLp hspec.measurableSet f) : Lp ℂ 2 volume) u *
      star ((𝓕 (extendZeroLp hspec.measurableSet g) : Lp ℂ 2 volume) u))
    (∫ x in Ω, (f : ℝ → ℂ) x * star ((g : ℝ → ℂ) x) ∂volume)
    (integrable_fourier_extendZeroLp_mul_star_shift hspec.measurableSet p f g)
    (spectralPair_inner_fourier_extendZeroLp_shift hspec f g)

end Prop211

/-! ### 2. Almost-disjointness of non-lattice integer shifts (Proposition 2.12) -/

section Prop212

private lemma fourier_translateFun_int (j : ℤ) (g : ℝ → ℂ) (t : ℝ) :
    𝓕 (translateFun (j : ℝ) g) t = star (expChar1D (j : ℝ) t) * 𝓕 g t := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_add_right_eq_self _ (j : ℝ), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  rw [star_expChar1D, expChar1D_def]
  simp only [translateFun_apply, add_sub_cancel_right, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma plancherel_inner_translateFun_int {Ω : Set ℝ} (hΩ : MeasurableSet Ω) (j : ℤ)
    {f g : ℝ → ℂ} (hf₁ : IntegrableOn f Ω volume) (hf₂ : MemLp f 2 (volume.restrict Ω))
    (hg₁ : IntegrableOn g Ω volume) (hg₂ : MemLp g 2 (volume.restrict Ω)) :
    ∫ x, ⟪translateFun (j : ℝ) (Ω.indicator g) x, Ω.indicator f x⟫_ℂ ∂volume =
      ∫ t, expChar1D (j : ℝ) t * (𝓕 (Ω.indicator f) t * star (𝓕 (Ω.indicator g) t)) ∂volume := by
  let huniv := hasSpectralPairMeasure_univ (E := ℝ)
  have hf₀_int : Integrable (Ω.indicator f) volume := (integrable_indicator_iff hΩ).mpr hf₁
  have hg₀_int : Integrable (Ω.indicator g) volume := (integrable_indicator_iff hΩ).mpr hg₁
  have hf₀_mem : MemLp (Ω.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hf₂
  have hg₀_mem : MemLp (Ω.indicator g) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hg₂
  have hTg_eq : translateFun (j : ℝ) (Ω.indicator g) = fun x ↦ Ω.indicator g (x - (j : ℝ)) :=
    funext fun x ↦ translateFun_def _ _ x
  have hTg_int : Integrable (translateFun (j : ℝ) (Ω.indicator g)) volume := by
    rw [hTg_eq]; exact hg₀_int.comp_sub_right (j : ℝ)
  have hTg_mem : MemLp (translateFun (j : ℝ) (Ω.indicator g)) 2 volume := by
    rw [hTg_eq]; exact hg₀_mem.comp_measurePreserving (measurePreserving_sub_right volume (j : ℝ))
  let U := spectralPairFourierEquiv huniv
  have hTg_u2 : MemLp (translateFun (j : ℝ) (Ω.indicator g)) 2 (volume.restrict Set.univ) := by
    rwa [Measure.restrict_univ]
  have hf₀_u2 : MemLp (Ω.indicator f) 2 (volume.restrict Set.univ) := by rwa [Measure.restrict_univ]
  have hpl := U.inner_map_map (hTg_u2.toLp _) (hf₀_u2.toLp _)
  rw [L2.inner_def, L2.inner_def] at hpl
  have hTg_four := coeFn_spectralPairFourierEquiv_of_integrableOn huniv
    (by rwa [integrableOn_univ]) hTg_u2
  have hf₀_four := coeFn_spectralPairFourierEquiv_of_integrableOn huniv
    (by rwa [integrableOn_univ]) hf₀_u2
  rw [Set.indicator_univ] at hTg_four
  rw [Set.indicator_univ] at hf₀_four
  have hlhs : ∫ t, ⟪(U (hTg_u2.toLp _) : ℝ → ℂ) t, (U (hf₀_u2.toLp _) : ℝ → ℂ) t⟫_ℂ ∂volume =
      ∫ t, expChar1D (j : ℝ) t * (𝓕 (Ω.indicator f) t * star (𝓕 (Ω.indicator g) t)) ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hTg_four, hf₀_four] with t hgt hft
    rw [hgt, hft, fourier_translateFun_int, RCLike.inner_apply, ← Complex.star_def,
      star_mul, star_star]
    ring
  have hrhs : ∫ x in Set.univ, ⟪(hTg_u2.toLp _ : ℝ → ℂ) x, (hf₀_u2.toLp _ : ℝ → ℂ) x⟫_ℂ ∂volume =
      ∫ x in Set.univ, ⟪translateFun (j : ℝ) (Ω.indicator g) x, Ω.indicator f x⟫_ℂ ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hTg_u2.coeFn_toLp, hf₀_u2.coeFn_toLp] with x hgx hfx; rw [hgx, hfx]
  have heq_univ := hrhs.symm.trans (hpl.symm.trans hlhs)
  rwa [Measure.restrict_univ] at heq_univ

private lemma pairwiseDisjoint_scaled_dualBaseIco {p : ℕ} (hp : 2 ≤ p) :
    Pairwise (Disjoint on fun l : ℤ ↦ ((l : ℝ) / (p : ℝ)) +ᵥ dualBaseIco p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  intro l₁ l₂ hne
  change Disjoint (((l₁ : ℝ) / (p : ℝ)) +ᵥ dualBaseIco p) (((l₂ : ℝ) / (p : ℝ)) +ᵥ dualBaseIco p)
  rw [Set.disjoint_left]; intro t ht₁ ht₂
  rw [mem_vadd_iff] at ht₁ ht₂; simp only [dualBaseIco, Set.mem_Ico] at ht₁ ht₂
  have hhalf : 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ)) = 1 / (p : ℝ) := by field_simp; ring
  have hlt1 : (l₁ : ℝ) / (p : ℝ) - (l₂ : ℝ) / (p : ℝ) < 1 / (p : ℝ) := by linarith
  have hlt2 : (l₂ : ℝ) / (p : ℝ) - (l₁ : ℝ) / (p : ℝ) < 1 / (p : ℝ) := by linarith
  rw [← sub_div, div_lt_div_iff_of_pos_right hp_pos] at hlt1 hlt2
  have hl_eq : (l₁ : ℝ) = (l₂ : ℝ) := by
    by_contra hne'
    have hge1 : (1 : ℝ) ≤ |(l₁ : ℝ) - (l₂ : ℝ)| := by
      rw [show (l₁ : ℝ) - (l₂ : ℝ) = ((l₁ - l₂ : ℤ) : ℝ) by push_cast; ring, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hne' (congrArg Int.cast h))
    rcases abs_cases ((l₁ : ℝ) - (l₂ : ℝ)) with ⟨_, hpos⟩ | ⟨_, hneg⟩ <;> linarith
  exact hne (Int.cast_injective hl_eq)

private lemma iUnion_scaled_dualBaseIco {p : ℕ} (hp : 2 ≤ p) :
    (⋃ l : ℤ, ((l : ℝ) / (p : ℝ)) +ᵥ dualBaseIco p) = Set.univ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  ext t
  simp only [Set.mem_iUnion, mem_vadd_iff, dualBaseIco, Set.mem_Ico, Set.mem_univ, iff_true]
  have h1 : (⌊t * (p : ℝ) + 1 / 2⌋ : ℝ) ≤ t * (p : ℝ) + 1 / 2 := Int.floor_le _
  have h2 : t * (p : ℝ) + 1 / 2 < (⌊t * (p : ℝ) + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨⌊t * (p : ℝ) + 1 / 2⌋, ?_, ?_⟩
  · have hdiv := div_le_div_of_nonneg_right
      (show -1 / 2 ≤ t * (p : ℝ) - (⌊t * (p : ℝ) + 1 / 2⌋ : ℝ) by linarith) hp_pos.le
    convert hdiv using 1 <;> field_simp
  · have hdiv := div_lt_div_of_pos_right
      (show t * (p : ℝ) - (⌊t * (p : ℝ) + 1 / 2⌋ : ℝ) < 1 / 2 by linarith) hp_pos
    convert hdiv using 1 <;> field_simp

private def intModEquiv (p : ℕ) [NeZero p] : Fin p × ℤ ≃ ℤ where
  toFun im := im.2 * (p : ℤ) + (im.1 : ℤ)
  invFun l := (⟨(l % (p : ℤ)).toNat, by
      have hp0 : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (NeZero.pos p)
      have := Int.emod_nonneg l hp0.ne'; have := Int.emod_lt_of_pos l hp0; omega⟩, l / (p : ℤ))
  left_inv im := by
    have hp0 : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (NeZero.pos p)
    ext
    · dsimp only; rw [mul_comm, Int.mul_add_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (Nat.cast_lt.mpr im.1.2), Int.toNat_natCast]
    · dsimp only; rw [mul_comm, Int.mul_add_ediv_left _ _ hp0.ne',
        Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Nat.cast_lt.mpr im.1.2), add_zero]
  right_inv l := by
    have hp0 : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (NeZero.pos p)
    dsimp only
    rw [Int.ofNat_toNat, max_eq_left (Int.emod_nonneg l hp0.ne'), mul_comm, Int.mul_ediv_add_emod]

private lemma sum_expChar1D_div_eq_zero {p : ℕ} (hp : 2 ≤ p) {j : ℤ} (hj : ¬ ((p : ℤ) ∣ j)) :
    ∑ i : Fin p, expChar1D (j : ℝ) ((i : ℝ) / (p : ℝ)) = 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
  let ζ : ℂ := Complex.exp ((2 * Real.pi * Complex.I) * (j : ℂ) / (p : ℂ))
  have hterm : ∀ i : Fin p, expChar1D (j : ℝ) ((i : ℝ) / (p : ℝ)) = ζ ^ (i : ℕ) := fun i ↦ by
    rw [expChar1D_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  have hgeom := geom_sum_mul ζ p
  have hζp : ζ ^ p = 1 := by
    rw [← Complex.exp_nat_mul, show (p : ℂ) * ((2 * Real.pi * Complex.I) * (j : ℂ) / (p : ℂ)) =
      (j : ℤ) * (2 * Real.pi * Complex.I) by field_simp]
    exact Complex.exp_int_mul_two_pi_mul_I j
  have hζ_ne : ζ ≠ 1 := by
    rintro h1; obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hdiv : (j : ℂ) / (p : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ h2pi
      calc (2 * Real.pi * Complex.I) * ((j : ℂ) / (p : ℂ))
          = (2 * Real.pi * Complex.I) * (j : ℂ) / (p : ℂ) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
    have hjn : (j : ℂ) = ((n * (p : ℤ) : ℤ) : ℂ) := by push_cast; rw [← hdiv]; field_simp
    exact hj ⟨n, by have := Int.cast_injective (α := ℂ) hjn; linarith⟩
  rw [hζp, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

private lemma prop_2_12_orth {Ω : Set ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hspec : HasSpectralPairMeasure Ω (dualBandMeasure p))
    {j : ℤ} (hj : ¬ ((p : ℤ) ∣ j))
    {f g : ℝ → ℂ} (hf₁ : IntegrableOn f Ω volume) (hf₂ : MemLp f 2 (volume.restrict Ω))
    (hg₁ : IntegrableOn g Ω volume) (hg₂ : MemLp g 2 (volume.restrict Ω)) :
    ∫ x, ⟪translateFun (j : ℝ) (Ω.indicator g) x, Ω.indicator f x⟫_ℂ ∂volume = 0 := by
  have : NeZero p := ⟨by omega⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  rw [plancherel_inner_translateFun_int hspec.measurableSet j hf₁ hf₂ hg₁ hg₂]
  let F : ℝ → ℂ := fun t ↦ 𝓕 (Ω.indicator f) t * star (𝓕 (Ω.indicator g) t)
  let G : ℝ → ℂ := fun t ↦ expChar1D (j : ℝ) t * F t
  let huniv := hasSpectralPairMeasure_univ (E := ℝ)
  have hf₀_int : Integrable (Ω.indicator f) volume :=
    (integrable_indicator_iff hspec.measurableSet).mpr hf₁
  have hg₀_int : Integrable (Ω.indicator g) volume :=
    (integrable_indicator_iff hspec.measurableSet).mpr hg₁
  have hf₀_mem : MemLp (Ω.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hspec.measurableSet.nullMeasurableSet).mpr hf₂
  have hg₀_mem : MemLp (Ω.indicator g) 2 volume :=
    (memLp_indicator_iff_restrict hspec.measurableSet.nullMeasurableSet).mpr hg₂
  have hFf_mem : MemLp (𝓕 (Ω.indicator f)) 2 volume := by
    have hm := huniv.memLp_fourier hf₀_int.integrableOn
      (by rwa [Measure.restrict_univ])
    rwa [Set.indicator_univ] at hm
  have hFg_mem : MemLp (𝓕 (Ω.indicator g)) 2 volume := by
    have hm := huniv.memLp_fourier hg₀_int.integrableOn
      (by rwa [Measure.restrict_univ])
    rwa [Set.indicator_univ] at hm
  have hF_int : Integrable F volume := hFf_mem.integrable_mul hFg_mem.star
  have hG_int : Integrable G volume :=
    hF_int.norm.mono' ((continuous_expChar1D (j : ℝ)).aestronglyMeasurable.mul hF_int.1)
      (ae_of_all _ fun t ↦ by simp [G])
  obtain ⟨hint_l, hsum_l, hfold_l'⟩ := integral_iUnion_vadd_eq_tsum measurableSet_Ico
    (pairwiseDisjoint_scaled_dualBaseIco hp) hG_int.integrableOn
  have hfold_l : ∫ t, G t ∂volume =
      ∑' l : ℤ, ∫ t in dualBaseIco p, G (t + (l : ℝ) / (p : ℝ)) ∂volume := by
    have huniv_eq : (⋃ l : ℤ, ((l : ℝ) / (p : ℝ)) +ᵥ dualBaseIco p) = Set.univ :=
      iUnion_scaled_dualBaseIco hp
    nth_rw 1 [← Measure.restrict_univ (μ := volume), ← huniv_eq]; exact hfold_l'
  have hprod_sum : Summable fun im : Fin p × ℤ ↦
      ∫ t in dualBaseIco p, G (t + ((intModEquiv p im : ℤ) : ℝ) / (p : ℝ)) ∂volume :=
    Summable.of_norm_bounded (hsum_l.comp_injective (intModEquiv p).injective) fun _ ↦
      norm_integral_le_integral_norm _
  rw [hfold_l, ← (intModEquiv p).tsum_eq, hprod_sum.tsum_prod' (fun i ↦
    Summable.of_norm_bounded ((hsum_l.comp_injective (intModEquiv p).injective).prod_factor i)
      fun _ ↦ norm_integral_le_integral_norm _), tsum_fintype]
  have hper_i : ∀ i : Fin p,
      (fun t : ℝ ↦ periodizeFun F (t + (i : ℝ) / (p : ℝ))) =ᵐ[volume] periodizeFun F := by
    intro i; obtain ⟨n, hn⟩ := i
    induction n with
    | zero => simp [EventuallyEq]
    | succ n ih =>
      have hpull :
          (fun t : ℝ ↦ periodizeFun F ((t + (n : ℝ) / (p : ℝ)) + 1 / (p : ℝ))) =ᵐ[volume]
            fun t : ℝ ↦ periodizeFun F (t + (n : ℝ) / (p : ℝ)) :=
        (measurePreserving_add_right volume ((n : ℝ) / (p : ℝ))).quasiMeasurePreserving.ae
          (prop_2_11 hp hspec hf₁ hf₂ hg₁ hg₂)
      have hstep : (fun t : ℝ ↦ periodizeFun F (t + ((n + 1 : ℕ) : ℝ) / (p : ℝ))) =
          fun t : ℝ ↦ periodizeFun F ((t + (n : ℝ) / (p : ℝ)) + 1 / (p : ℝ)) := funext fun t ↦ by
        congr 1; push_cast; ring
      simpa only [hstep] using hpull.trans (ih (Nat.lt_of_succ_lt hn))
  have hpiece : ∀ i : Fin p,
      (∑' m : ℤ, ∫ t in dualBaseIco p,
        G (t + ((intModEquiv p (i, m) : ℤ) : ℝ) / (p : ℝ)) ∂volume) =
        expChar1D (j : ℝ) ((i : ℝ) / (p : ℝ)) *
          ∫ t in dualBaseIco p, periodizeFun F t * expChar1D (j : ℝ) t ∂volume := by
    intro i
    change (∑' m : ℤ, ∫ t in Set.Ico (-(1 / (2 * (p : ℝ)))) (1 / (2 * (p : ℝ))),
      G (t + ((intModEquiv p (i, m) : ℤ) : ℝ) / (p : ℝ)) ∂volume) = _
    rw [integral_tsum_of_summable_integral_norm (fun m ↦ hint_l (intModEquiv p (i, m)))
      ((hsum_l.comp_injective (intModEquiv p).injective).prod_factor i)]
    have hsum_m : (fun t ↦ ∑' m : ℤ, G (t + ((intModEquiv p (i, m) : ℤ) : ℝ) / (p : ℝ))) =
        fun t ↦ expChar1D (j : ℝ) ((i : ℝ) / (p : ℝ)) *
          (periodizeFun F (t + (i : ℝ) / (p : ℝ)) * expChar1D (j : ℝ) t) := funext fun t ↦ by
      have harg : ∀ m : ℤ, t + ((intModEquiv p (i, m) : ℤ) : ℝ) / (p : ℝ) =
          (t + (i : ℝ) / (p : ℝ)) + (m : ℝ) := fun m ↦ by
        have hcoe : (intModEquiv p (i, m) : ℤ) = m * (p : ℤ) + (i : ℤ) := rfl
        rw [hcoe]; push_cast; field_simp; ring
      have hexp : ∀ m : ℤ, expChar1D (j : ℝ) (t + ((intModEquiv p (i, m) : ℤ) : ℝ) / (p : ℝ)) =
          expChar1D (j : ℝ) ((i : ℝ) / (p : ℝ)) * expChar1D (j : ℝ) t := fun m ↦ by
        rw [harg m, expChar1D_add_right, expChar1D_add_right, show expChar1D (j : ℝ) (m : ℝ) = 1 by
          rw [expChar1D_def, show 2 * (Real.pi : ℂ) * Complex.I * ((j : ℝ) : ℂ) * ((m : ℝ) : ℂ) =
            ((j * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
              simp only [Complex.ofReal_intCast, Int.cast_mul]; ring]
          exact Complex.exp_int_mul_two_pi_mul_I (j * m)]
        ring
      simp only [G]; simp_rw [hexp, harg, ← mul_assoc]; rw [tsum_mul_left]
      simp only [periodizeFun_def]; ring
    rw [hsum_m, integral_const_mul]; congr 1
    exact integral_congr_ae (by filter_upwards [ae_restrict_of_ae (hper_i i)] with t ht; rw [ht])
  simp_rw [hpiece, ← Finset.sum_mul, sum_expChar1D_div_eq_zero hp hj, zero_mul]

/-- **Proposition 2.12** (`\label{pr5}`): if `Ω` and `dualBandMeasure p` (`p ≥ 2`) form a
spectral pair, then `Ω ∩ (Ω + j)` has Lebesgue measure zero for every integer `j` not divisible
by `p`. -/
theorem prop_2_12 {Ω : Set ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hspec : HasSpectralPairMeasure Ω (dualBandMeasure p))
    (j : ℤ) (hj : ¬ ((p : ℤ) ∣ j)) :
    volume (Ω ∩ ((j : ℝ) +ᵥ Ω)) = 0 := by
  let S : Set ℝ := Ω ∩ ((j : ℝ) +ᵥ Ω)
  have hS_meas : MeasurableSet S := hspec.measurableSet.inter (hspec.measurableSet.const_vadd _)
  have hS_union : S = ⋃ N : ℕ, S ∩ Set.Icc (-(N : ℝ)) (N : ℝ) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun hx ↦ ⟨⌈|x|⌉₊, hx, by linarith [neg_abs_le x, Nat.le_ceil |x|],
      (le_abs_self x).trans (Nat.le_ceil |x|)⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  change volume S = 0; rw [hS_union, measure_iUnion_null_iff]; intro N
  let E : Set ℝ := S ∩ Set.Icc (-(N : ℝ)) (N : ℝ)
  have hE_meas : MeasurableSet E := hS_meas.inter measurableSet_Icc
  have hE_fin : volume E < ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt isCompact_Icc.measure_lt_top
  have hE_sub : E ⊆ Ω := Set.inter_subset_left.trans Set.inter_subset_left
  have hEj_sub : (-(j : ℝ)) +ᵥ E ⊆ Ω := fun x hx ↦ by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg] at hx
    have hxS : (j : ℝ) +ᵥ x ∈ (j : ℝ) +ᵥ Ω :=
      (Set.inter_subset_left.trans Set.inter_subset_right) hx
    rwa [Set.vadd_mem_vadd_set_iff] at hxS
  let f : ℝ → ℂ := E.indicator 1; let g : ℝ → ℂ := ((-(j : ℝ)) +ᵥ E).indicator 1
  have : Fact (volume E < ⊤) := ⟨hE_fin⟩
  have hfin' : volume ((-(j : ℝ)) +ᵥ E) < ⊤ := by rwa [measure_vadd]
  have : Fact (volume ((-(j : ℝ)) +ᵥ E) < ⊤) := ⟨hfin'⟩
  have horth : ∫ x, ⟪translateFun (j : ℝ) (Ω.indicator g) x, Ω.indicator f x⟫_ℂ ∂volume = 0 :=
    prop_2_12_orth hp hspec hj
      ((integrable_indicator_iff hE_meas).mpr (integrableOn_const hE_fin.ne)).integrableOn
      (((memLp_indicator_iff_restrict hE_meas.nullMeasurableSet).mpr
        (memLp_const (1 : ℂ))).restrict Ω)
      ((integrable_indicator_iff (hE_meas.const_vadd _)).mpr
        (integrableOn_const hfin'.ne)).integrableOn
      (((memLp_indicator_iff_restrict (hE_meas.const_vadd _).nullMeasurableSet).mpr
        (memLp_const (1 : ℂ))).restrict Ω)
  have hΩf : Ω.indicator f = E.indicator 1 := by
    ext x; by_cases hx : x ∈ E
    · simp [f, hx, hE_sub hx]
    · simp [f, hx]
  have hΩg : Ω.indicator g = ((-(j : ℝ)) +ᵥ E).indicator 1 := by
    ext x; by_cases hx : x ∈ (-(j : ℝ)) +ᵥ E
    · simp [g, hx, hEj_sub hx]
    · simp [g, hx]
  rw [hΩf, hΩg, translateFun_indicator, vadd_neg_vadd] at horth
  have hval : ∫ x, ⟪E.indicator (1 : ℝ → ℂ) x, E.indicator (1 : ℝ → ℂ) x⟫_ℂ ∂volume =
      (volume.real E : ℂ) := by
    have hcongr : (fun x ↦ ⟪E.indicator (1 : ℝ → ℂ) x, E.indicator (1 : ℝ → ℂ) x⟫_ℂ) =
        E.indicator (fun _ : ℝ ↦ (1 : ℂ)) := funext fun x ↦ by by_cases hx : x ∈ E <;> simp [hx]
    rw [hcongr, integral_indicator hE_meas, setIntegral_const, Complex.real_smul, mul_one]
  rw [hval, Complex.ofReal_eq_zero, Measure.real_def, ENNReal.toReal_eq_zero_iff] at horth
  exact horth.resolve_right hE_fin.ne

end Prop212

/-! ### 3. Disjointness of mod-`p` shifts and periodic hull decomposition (Eq. (2.7), Lemma 2.13) -/

section HullAndSlice

private lemma int_mul_vadd_periodShiftUnion (Ω : Set ℝ) (p : ℕ) (k : ℤ) :
    ((k : ℝ) * (p : ℝ)) +ᵥ periodShiftUnion Ω p = periodShiftUnion Ω p := by
  ext x; simp only [mem_vadd_iff, mem_periodShiftUnion_iff]
  exact ⟨fun ⟨m, y, hy, hmy⟩ ↦ ⟨k + m, y, hy, by push_cast; linarith⟩,
    fun ⟨m, y, hy, hmy⟩ ↦ ⟨m - k, y, hy, by push_cast; linarith⟩⟩

/-- **Equation (2.7)** (`\label{eq5.1}`): when `Ω` is open and `(Ω, dualBandMeasure p)` (`p ≥ 2`)
is a spectral pair, the `p` translates `{(j : ℝ) +ᵥ periodShiftUnion Ω p : j ∈ Finset.range p}` are
pairwise disjoint. -/
theorem eq_2_7 {Ω : Set ℝ} {p : ℕ} (hopen : IsOpen Ω) (hp : 2 ≤ p)
    (hspec : HasSpectralPairMeasure Ω (dualBandMeasure p)) :
    (Finset.range p : Set ℕ).PairwiseDisjoint
      fun j : ℕ ↦ (j : ℝ) +ᵥ periodShiftUnion Ω p := by
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
  change Disjoint ((j₁ : ℝ) +ᵥ periodShiftUnion Ω p) ((j₂ : ℝ) +ᵥ periodShiftUnion Ω p)
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  rw [mem_vadd_iff, mem_periodShiftUnion_iff] at hx₁ hx₂
  obtain ⟨k₁, y₁, hy₁, h₁⟩ := hx₁; obtain ⟨k₂, y₂, hy₂, h₂⟩ := hx₂
  let j : ℤ := (k₁ - k₂) * (p : ℤ) + ((j₁ : ℤ) - (j₂ : ℤ))
  have hj_ndvd : ¬ ((p : ℤ) ∣ j) := by
    rintro ⟨q, hq⟩
    have hdiff : (j₁ : ℤ) - (j₂ : ℤ) = (p : ℤ) * (q - (k₁ - k₂)) := by
      dsimp only [j] at hq; linarith
    have hq0 : q - (k₁ - k₂) = 0 := by
      by_contra hq_ne
      rcases lt_trichotomy (q - (k₁ - k₂)) 0 with hneg | heq0 | hpos
      · have := mul_le_mul_of_nonneg_left
          (show q - (k₁ - k₂) ≤ -1 by omega) (show (0 : ℤ) ≤ p by omega)
        omega
      · exact hq_ne heq0
      · have := mul_le_mul_of_nonneg_left
          (show 1 ≤ q - (k₁ - k₂) by omega) (show (0 : ℤ) ≤ p by omega)
        omega
    rw [sub_eq_zero.mp hq0, sub_self, mul_zero] at hdiff
    exact hne (Int.ofNat_inj.mp (sub_eq_zero.mp hdiff))
  have hy₂_mem : y₂ ∈ Ω ∩ ((j : ℝ) +ᵥ Ω) := by
    refine ⟨hy₂, ?_⟩; rw [mem_vadd_iff]
    have heq : y₂ - (j : ℝ) = y₁ := by dsimp only [j]; push_cast; linarith
    rwa [heq]
  exact ((hopen.inter (hopen.vadd (j : ℝ))).measure_pos volume ⟨y₂, hy₂_mem⟩).ne'
    (prop_2_12 hp hspec j hj_ndvd)

/-- **Lemma 2.13(i)** (`\label{lem6}`): the integer translates `{(k : ℝ) +ᵥ Ω₀' : k ∈ ℤ}` of the
fundamental slice `Ω₀' = periodSlice (periodShiftUnion Ω p) p` are pairwise disjoint. -/
theorem lemma_2_13_i {Ω : Set ℝ} {p : ℕ} (hopen : IsOpen Ω) (hp : 2 ≤ p)
    (hspec : HasSpectralPairMeasure Ω (dualBandMeasure p)) :
    Pairwise (Disjoint on fun k : ℤ ↦ (k : ℝ) +ᵥ periodSlice (periodShiftUnion Ω p) p) := by
  have hp0 : (0 : ℤ) < (p : ℤ) := by omega
  intro k₁ k₂ hne
  change Disjoint ((k₁ : ℝ) +ᵥ periodSlice (periodShiftUnion Ω p) p)
    ((k₂ : ℝ) +ᵥ periodSlice (periodShiftUnion Ω p) p)
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  rw [mem_vadd_iff, mem_periodSlice_iff] at hx₁ hx₂
  let j₁ : ℕ := (k₁ % (p : ℤ)).toNat; let j₂ : ℕ := (k₂ % (p : ℤ)).toNat
  have hj₁_lt : j₁ < p := by
    have := Int.emod_nonneg k₁ hp0.ne'; have := Int.emod_lt_of_pos k₁ hp0; omega
  have hj₂_lt : j₂ < p := by
    have := Int.emod_nonneg k₂ hp0.ne'; have := Int.emod_lt_of_pos k₂ hp0; omega
  have hk₁_dec : (k₁ : ℝ) = ((k₁ / (p : ℤ) : ℤ) : ℝ) * (p : ℝ) + (j₁ : ℝ) := by
    have h1 : (j₁ : ℝ) = ((k₁ % (p : ℤ) : ℤ) : ℝ) :=
      congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg (Int.emod_nonneg k₁ hp0.ne'))
    have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.mul_ediv_add_emod k₁ (p : ℤ))
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at h2; linarith
  have hk₂_dec : (k₂ : ℝ) = ((k₂ / (p : ℤ) : ℤ) : ℝ) * (p : ℝ) + (j₂ : ℝ) := by
    have h1 : (j₂ : ℝ) = ((k₂ % (p : ℤ) : ℤ) : ℝ) :=
      congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg (Int.emod_nonneg k₂ hp0.ne'))
    have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.mul_ediv_add_emod k₂ (p : ℤ))
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at h2; linarith
  by_cases hj_eq : j₁ = j₂
  · have hl_ne : k₁ / (p : ℤ) ≠ k₂ / (p : ℤ) := by
      intro hl_eq; apply hne
      have hm_eq : k₁ % (p : ℤ) = k₂ % (p : ℤ) := by
        have h1 := Int.toNat_of_nonneg (Int.emod_nonneg k₁ hp0.ne')
        have h2 := Int.toNat_of_nonneg (Int.emod_nonneg k₂ hp0.ne')
        have h3 : ((j₁ : ℕ) : ℤ) = ((j₂ : ℕ) : ℤ) := congrArg Nat.cast hj_eq
        dsimp only [j₁, j₂] at h3; linarith
      rw [← Int.mul_ediv_add_emod k₁ (p : ℤ), ← Int.mul_ediv_add_emod k₂ (p : ℤ), hl_eq, hm_eq]
    have hj_cast : (j₁ : ℝ) = (j₂ : ℝ) := congrArg Nat.cast hj_eq
    rcases lt_trichotomy (k₁ / (p : ℤ)) (k₂ / (p : ℤ)) with hlt | heq | hgt
    · have : ((k₁ / (p : ℤ) : ℤ) : ℝ) + 1 ≤ ((k₂ / (p : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast (show (k₁ / (p : ℤ)) + 1 ≤ k₂ / (p : ℤ) by omega)
      nlinarith [hx₁.2.2, hx₂.2.1, hk₁_dec, hk₂_dec]
    · exact hl_ne heq
    · have : ((k₂ / (p : ℤ) : ℤ) : ℝ) + 1 ≤ ((k₁ / (p : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast (show (k₂ / (p : ℤ)) + 1 ≤ k₁ / (p : ℤ) by omega)
      nlinarith [hx₁.2.1, hx₂.2.2, hk₁_dec, hk₂_dec]
  · have hmem₁ : x ∈ (j₁ : ℝ) +ᵥ periodShiftUnion Ω p := by
      rw [mem_vadd_iff, ← int_mul_vadd_periodShiftUnion Ω p (k₁ / (p : ℤ)), mem_vadd_iff]
      convert hx₁.1 using 1; linarith
    have hmem₂ : x ∈ (j₂ : ℝ) +ᵥ periodShiftUnion Ω p := by
      rw [mem_vadd_iff, ← int_mul_vadd_periodShiftUnion Ω p (k₂ / (p : ℤ)), mem_vadd_iff]
      convert hx₂.1 using 1; linarith
    exact Set.disjoint_left.mp
      (eq_2_7 hopen hp hspec (Finset.mem_coe.mpr (Finset.mem_range.mpr hj₁_lt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hj₂_lt)) hj_eq) hmem₁ hmem₂

/-- **Lemma 2.13(ii)** (`\label{lem6}`):
`periodShiftUnion Ω p = (periodSlice (periodShiftUnion Ω p) p) + pℤ`. -/
theorem lemma_2_13_ii (Ω : Set ℝ) {p : ℕ} (hp : 0 < p) :
    periodShiftUnion Ω p =
      ⋃ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ periodSlice (periodShiftUnion Ω p) p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  ext x; simp only [Set.mem_iUnion, mem_vadd_iff, mem_periodSlice_iff]
  refine ⟨fun hx ↦ ⟨⌊x / (p : ℝ)⌋, ?_, ?_, ?_⟩, fun ⟨k, hxk, _⟩ ↦ ?_⟩
  · rw [← int_mul_vadd_periodShiftUnion Ω p ⌊x / (p : ℝ)⌋, mem_vadd_iff] at hx; exact hx
  · linarith [(le_div_iff₀ hp_pos).mp (Int.floor_le (x / (p : ℝ)))]
  · linarith [(div_lt_iff₀ hp_pos).mp (Int.lt_floor_add_one (x / (p : ℝ)))]
  · rw [← int_mul_vadd_periodShiftUnion Ω p k]; exact mem_vadd_iff.mpr hxk

end HullAndSlice

/-! ### 4. Completed tiling set and Hilbert-space orthogonality (Lemmas 2.14–2.15) -/

section PeriodCompletionTiling

private lemma measurableSet_periodCompletionResidue {Ω : Set ℝ} (hopen : IsOpen Ω) (p : ℕ) :
    MeasurableSet (periodCompletionResidue Ω p) := by
  have hΩ₀' := measurableSet_periodSlice (isOpen_periodShiftUnion hopen p).measurableSet p
  rw [periodCompletionResidue_def]
  exact measurableSet_Ico.diff
    ((MeasurableSet.iUnion fun _ ↦ hΩ₀'.const_vadd _).inter measurableSet_Ico)

private lemma measurableSet_periodCompletion {Ω : Set ℝ} (hopen : IsOpen Ω) (p : ℕ) :
    MeasurableSet (periodCompletion Ω p) := by
  have hΩ₀' := measurableSet_periodSlice (isOpen_periodShiftUnion hopen p).measurableSet p
  rw [periodCompletion_def]
  exact MeasurableSet.iUnion fun _ ↦
    (hΩ₀'.union (measurableSet_periodCompletionResidue hopen p)).const_vadd _

private lemma disjoint_shift_slice_union_residue {Ω : Set ℝ} {p : ℕ} (hopen : IsOpen Ω) (hp : 2 ≤ p)
    (hspec : HasSpectralPairMeasure Ω (dualBandMeasure p)) {m₁ m₂ : ℤ} (hm_ne : m₁ ≠ m₂) :
    Disjoint
      ((m₁ : ℝ) +ᵥ (periodSlice (periodShiftUnion Ω p) p ∪ periodCompletionResidue Ω p))
      ((m₂ : ℝ) +ᵥ (periodSlice (periodShiftUnion Ω p) p ∪ periodCompletionResidue Ω p)) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  rw [mem_vadd_iff, Set.mem_union] at hx₁ hx₂
  rcases hx₁ with hx₁ | hx₁ <;> rcases hx₂ with hx₂ | hx₂
  · exact Set.disjoint_left.mp (lemma_2_13_i hopen hp hspec hm_ne)
      (mem_vadd_iff.mpr hx₁) (mem_vadd_iff.mpr hx₂)
  · rw [periodCompletionResidue_def, Set.mem_sdiff] at hx₂
    exact hx₂.2 ⟨Set.mem_iUnion.mpr
      ⟨m₁ - m₂, mem_vadd_iff.mpr (by convert hx₁ using 1; push_cast; ring)⟩, hx₂.1⟩
  · rw [periodCompletionResidue_def, Set.mem_sdiff] at hx₁
    exact hx₁.2 ⟨Set.mem_iUnion.mpr
      ⟨m₂ - m₁, mem_vadd_iff.mpr (by convert hx₂ using 1; push_cast; ring)⟩, hx₁.1⟩
  · rw [periodCompletionResidue_def, Set.mem_sdiff, Set.mem_Ico] at hx₁ hx₂
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast (show m₁ + 1 ≤ m₂ by omega)
      linarith [hx₁.1.2, hx₂.1.1]
    · exact hm_ne rfl
    · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast (show m₂ + 1 ≤ m₁ by omega)
      linarith [hx₂.1.2, hx₁.1.1]

private lemma iUnion_int_shift_slice_union_residue (Ω : Set ℝ) (p : ℕ) :
    (⋃ m : ℤ, (m : ℝ) +ᵥ (periodSlice (periodShiftUnion Ω p) p ∪ periodCompletionResidue Ω p)) =
      Set.univ := by
  ext x; simp only [Set.mem_iUnion, mem_vadd_iff, Set.mem_union, Set.mem_univ, iff_true]
  let k : ℤ := ⌊x⌋
  have hk_mem : x - (k : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩
  by_cases hcov : x - (k : ℝ) ∈ ⋃ m : ℤ, (m : ℝ) +ᵥ periodSlice (periodShiftUnion Ω p) p
  · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hcov; rw [mem_vadd_iff] at hm
    exact ⟨k + m, Or.inl (by convert hm using 1; push_cast; ring)⟩
  · refine ⟨k, Or.inr ?_⟩
    rw [periodCompletionResidue_def, Set.mem_sdiff, Set.mem_inter_iff]
    exact ⟨hk_mem, fun h ↦ hcov h.1⟩

/-- **Lemma 2.14(i)** (`\label{lem7}`): `Ω₀' ∪ R` tiles `ℝ` by `ℤ`. -/
theorem lemma_2_14_i {Ω : Set ℝ} {p : ℕ} (hopen : IsOpen Ω) (hp : 2 ≤ p)
    (hspec : HasSpectralPairMeasure Ω (dualBandMeasure p)) :
    TilesSpaceBy (periodSlice (periodShiftUnion Ω p) p ∪ periodCompletionResidue Ω p)
      (Set.range (Int.cast : ℤ → ℝ)) := by
  have hΩ₀' := measurableSet_periodSlice (isOpen_periodShiftUnion hopen p).measurableSet p
  refine ⟨hΩ₀'.union (measurableSet_periodCompletionResidue hopen p), MeasurableSet.univ,
    Set.countable_range _, ?_, ?_⟩
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
    rw [(disjoint_shift_slice_union_residue hopen hp hspec
      fun h ↦ hne (congrArg Int.cast h)).inter_eq, measure_empty]
  · have hcov : (⋃ s ∈ Set.range (Int.cast : ℤ → ℝ),
        s +ᵥ (periodSlice (periodShiftUnion Ω p) p ∪ periodCompletionResidue Ω p)) = Set.univ := by
      rw [Set.biUnion_range, iUnion_int_shift_slice_union_residue]
    rw [hcov]

/-- **Lemma 2.14(ii)** (`\label{lem7}`): `Ω̃ = periodCompletion Ω p` tiles `ℝ` by `digitSet p`, is
invariant under `pℤ`-translations, and satisfies `periodSlice Ω̃ p = Ω₀' ∪ R`. -/
theorem lemma_2_14_ii {Ω : Set ℝ} {p : ℕ} (hopen : IsOpen Ω) (hp : 2 ≤ p)
    (hspec : HasSpectralPairMeasure Ω (dualBandMeasure p)) :
    TilesSpaceBy (periodCompletion Ω p) (digitSet p) ∧
      (∀ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ periodCompletion Ω p = periodCompletion Ω p) ∧
      periodSlice (periodCompletion Ω p) p =
        periodSlice (periodShiftUnion Ω p) p ∪ periodCompletionResidue Ω p := by
  have hp0 : (0 : ℤ) < (p : ℤ) := by omega
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hinv : ∀ k : ℤ,
      ((k : ℝ) * (p : ℝ)) +ᵥ periodCompletion Ω p = periodCompletion Ω p := fun k ↦ by
    ext x; simp only [periodCompletion_def, mem_vadd_iff, Set.mem_iUnion]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨k + m, by convert hm using 1; push_cast; ring⟩,
      fun ⟨m, hm⟩ ↦ ⟨m - k, by convert hm using 1; push_cast; ring⟩⟩
  have hslice : periodSlice (periodCompletion Ω p) p =
      periodSlice (periodShiftUnion Ω p) p ∪ periodCompletionResidue Ω p := by
    ext x; simp only [periodSlice_def, periodCompletion_def, Set.mem_inter_iff, Set.mem_iUnion,
      mem_vadd_iff]
    refine ⟨fun ⟨⟨k, hxk⟩, hxI⟩ ↦ ?_, fun hx ↦ ⟨⟨0, by simpa using hx⟩, ?_⟩⟩
    · have hyI : x - (k : ℝ) * (p : ℝ) ∈ Set.Ico (0 : ℝ) (p : ℝ) := by
        rcases hxk with hy | hy
        · exact hy.2
        · rw [periodCompletionResidue_def, Set.mem_sdiff, Set.mem_Ico] at hy
          exact ⟨hy.1.1, hy.1.2.trans_le hp_ge1⟩
      have hk0 : k = 0 := by
        by_contra hkne
        rcases lt_trichotomy k 0 with hneg | rfl | hpos
        · have : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast (show k + 1 ≤ 0 by omega)
          nlinarith [hxI.1, hyI.2]
        · exact hkne rfl
        · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          nlinarith [hxI.2, hyI.1]
      subst hk0; simpa using hxk
    · rcases hx with hy | hy
      · exact hy.2
      · rw [periodCompletionResidue_def, Set.mem_sdiff, Set.mem_Ico] at hy
        exact ⟨hy.1.1, hy.1.2.trans_le hp_ge1⟩
  refine ⟨⟨measurableSet_periodCompletion hopen p, MeasurableSet.univ,
    countable_digitSet p, ?_, ?_⟩, hinv, hslice⟩
  · intro d₁ hd₁ d₂ hd₂ hne
    obtain ⟨j₁, hj₁, rfl⟩ := mem_digitSet_iff.mp hd₁
    obtain ⟨j₂, hj₂, rfl⟩ := mem_digitSet_iff.mp hd₂
    have hj_ne : j₁ ≠ j₂ := fun h ↦ hne (congrArg Nat.cast h)
    have hdisj :
        Disjoint ((j₁ : ℝ) +ᵥ periodCompletion Ω p) ((j₂ : ℝ) +ᵥ periodCompletion Ω p) := by
      rw [Set.disjoint_left]; intro x hx₁ hx₂
      rw [mem_vadd_iff, periodCompletion_def, Set.mem_iUnion] at hx₁ hx₂
      obtain ⟨k₁, hk₁⟩ := hx₁; obtain ⟨k₂, hk₂⟩ := hx₂
      rw [mem_vadd_iff] at hk₁ hk₂
      let m₁ : ℤ := k₁ * (p : ℤ) + (j₁ : ℤ); let m₂ : ℤ := k₂ * (p : ℤ) + (j₂ : ℤ)
      have hm_ne : m₁ ≠ m₂ := by
        intro heq; dsimp only [m₁, m₂] at heq
        rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
        · have : k₁ + 1 ≤ k₂ := by omega
          nlinarith [show (0 : ℤ) ≤ (j₁ : ℤ) by omega, show (j₂ : ℤ) < (p : ℤ) by omega]
        · omega
        · have : k₂ + 1 ≤ k₁ := by omega
          nlinarith [show (0 : ℤ) ≤ (j₂ : ℤ) by omega, show (j₁ : ℤ) < (p : ℤ) by omega]
      have hmem₁ : x ∈ (m₁ : ℝ) +ᵥ
          (periodSlice (periodShiftUnion Ω p) p ∪ periodCompletionResidue Ω p) :=
        mem_vadd_iff.mpr (by convert hk₁ using 1; dsimp only [m₁]; push_cast; ring)
      have hmem₂ : x ∈ (m₂ : ℝ) +ᵥ
          (periodSlice (periodShiftUnion Ω p) p ∪ periodCompletionResidue Ω p) :=
        mem_vadd_iff.mpr (by convert hk₂ using 1; dsimp only [m₂]; push_cast; ring)
      exact Set.disjoint_left.mp
        (disjoint_shift_slice_union_residue hopen hp hspec hm_ne) hmem₁ hmem₂
    rw [hdisj.inter_eq, measure_empty]
  · have hcov : (⋃ t ∈ digitSet p, t +ᵥ periodCompletion Ω p) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, mem_digitSet_iff, exists_prop, exists_exists_and_eq_and,
        mem_vadd_iff, periodCompletion_def, Set.mem_univ, iff_true]
      have hx_Z : x ∈ ⋃ m : ℤ,
          (m : ℝ) +ᵥ (periodSlice (periodShiftUnion Ω p) p ∪ periodCompletionResidue Ω p) := by
        rw [iUnion_int_shift_slice_union_residue]; trivial
      simp only [Set.mem_iUnion, mem_vadd_iff] at hx_Z
      obtain ⟨m', hm'⟩ := hx_Z
      let j : ℕ := (m' % (p : ℤ)).toNat
      have hj_lt : j < p := by
        have := Int.emod_nonneg m' hp0.ne'; have := Int.emod_lt_of_pos m' hp0; omega
      refine ⟨j, hj_lt, m' / (p : ℤ), ?_⟩
      convert hm' using 1
      have h1 : (j : ℝ) = ((m' % (p : ℤ) : ℤ) : ℝ) :=
        congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg (Int.emod_nonneg m' hp0.ne'))
      have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.mul_ediv_add_emod m' (p : ℤ))
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at h2; linarith
    rw [hcov]

/-- **Lemma 2.14(iii)** (`\label{lem7}`): `Ω ⊆ periodCompletion Ω p` for every `p > 0`. -/
theorem lemma_2_14_iii (Ω : Set ℝ) {p : ℕ} (hp : 0 < p) :
    Ω ⊆ periodCompletion Ω p := by
  intro x hx
  have hx' : x ∈ periodShiftUnion Ω p := subset_periodShiftUnion Ω p hx
  rw [lemma_2_13_ii Ω hp] at hx'
  obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx'
  rw [periodCompletion_def]
  exact Set.mem_iUnion.mpr ⟨k, Set.vadd_set_mono Set.subset_union_left hxk⟩

/-- **Hilbert-space orthogonality step of Lemma 2.15** (`\label{lem8}`): if `Ω ⊆ Ω'` are measurable
subsets of `ℝ^d` admitting the same spectral pair measure `μ`, then `Ω =ᵐ[volume] Ω'`. -/
theorem ae_eq_of_subset_of_hasSpectralPairMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω Ω' : Set E} {μ : Measure E} (hsub : Ω ⊆ Ω')
    (hΩ : HasSpectralPairMeasure Ω μ) (hΩ' : HasSpectralPairMeasure Ω' μ) :
    Ω =ᵐ[volume] Ω' := by
  let D : Set E := Ω' \ Ω
  have hD_meas : MeasurableSet D := hΩ'.measurableSet.diff hΩ.measurableSet
  suffices hD_null : volume D = 0 by
    refine ae_eq_set.mpr ⟨?_, hD_null⟩; rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  have hD_union : D = ⋃ n : ℕ, D ∩ Metric.closedBall (0 : E) n := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun hx ↦ ⟨⌈‖x‖⌉₊, hx, Nat.le_ceil ‖x‖⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hD_union, measure_iUnion_null_iff]; intro n
  let S : Set E := D ∩ Metric.closedBall (0 : E) n
  have hS_meas : MeasurableSet S := hD_meas.inter measurableSet_closedBall
  have hS_fin : volume S < ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt (isCompact_closedBall (0 : E) n).measure_lt_top
  have : Fact (volume S < ⊤) := ⟨hS_fin⟩
  have hS_sub_Ω' : S ⊆ Ω' := Set.inter_subset_left.trans Set.sdiff_subset
  have hS_disj_Ω : Disjoint S Ω := Set.disjoint_left.mpr fun _ hxS hxΩ ↦ hxS.1.2 hxΩ
  let g : E → ℂ := S.indicator 1
  have hg₁ : IntegrableOn g Ω' volume :=
    ((integrable_indicator_iff hS_meas).mpr (integrableOn_const hS_fin.ne)).integrableOn
  have hg₂ : MemLp g 2 (volume.restrict Ω') :=
    ((memLp_indicator_iff_restrict hS_meas.nullMeasurableSet).mpr
      (memLp_const (1 : ℂ))).restrict Ω'
  let U' := spectralPairFourierEquiv hΩ'
  let gLp : Lp ℂ 2 (volume.restrict Ω') := hg₂.toLp g
  have horth_dense : ∀ w ∈ {w : Lp ℂ 2 μ | ∃ f : E → ℂ, IntegrableOn f Ω volume ∧
      MemLp f 2 (volume.restrict Ω) ∧ (w : E → ℂ) =ᵐ[μ] 𝓕 (Ω.indicator f)},
      ⟪w, U' gLp⟫_ℂ = 0 := by
    rintro w ⟨f, hf₁, hf₂, hw_ae⟩
    let f' : E → ℂ := Ω.indicator f
    have hf'₁ : IntegrableOn f' Ω' volume :=
      ((integrable_indicator_iff hΩ.measurableSet).mpr hf₁).integrableOn
    have hf'₂ : MemLp f' 2 (volume.restrict Ω') :=
      ((memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hf₂).restrict Ω'
    have hΩ'f' : Ω'.indicator f' = Ω.indicator f := by
      ext x; by_cases hxΩ : x ∈ Ω
      · simp [f', hxΩ, hsub hxΩ]
      · simp [f', hxΩ]
    have hw_eq : w = U' (hf'₂.toLp f') := Lp.ext (hw_ae.trans (by
      rw [← hΩ'f']; exact (coeFn_spectralPairFourierEquiv_of_integrableOn hΩ' hf'₁ hf'₂).symm))
    rw [hw_eq, U'.inner_map_map, L2.inner_def]
    have hzero : ∫ x in Ω', ⟪(hf'₂.toLp f' : E → ℂ) x, (gLp : E → ℂ) x⟫_ℂ ∂volume =
        ∫ _ in Ω', (0 : ℂ) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hf'₂.coeFn_toLp, hg₂.coeFn_toLp] with x hfx hgx
      rw [hfx, hgx]
      by_cases hxΩ : x ∈ Ω
      · have hxS : x ∉ S := fun hxS ↦ Set.disjoint_left.mp hS_disj_Ω hxS hxΩ
        simp [g, Set.indicator_of_notMem hxS]
      · simp [f', Set.indicator_of_notMem hxΩ]
    rw [hzero, integral_zero]
  have horth_all : ∀ w : Lp ℂ 2 μ, ⟪w, U' gLp⟫_ℂ = 0 := fun w ↦
    closure_minimal (fun w hw ↦ horth_dense w hw)
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) (hΩ.dense w)
  have hUg0 : U' gLp = 0 := by have h0 := horth_all (U' gLp); rwa [inner_self_eq_zero] at h0
  have hgLp0 : gLp = 0 := U'.injective (by simpa using hUg0)
  have hnorm0 : ‖gLp‖ ^ 2 = 0 := by simp [hgLp0]
  have hnorm_eq : ‖gLp‖ ^ 2 = volume.real S := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    change Complex.reCLM (∫ x in Ω', ⟪(gLp : E → ℂ) x, (gLp : E → ℂ) x⟫_ℂ ∂volume) = _
    have hint : ∫ x in Ω', ⟪(gLp : E → ℂ) x, (gLp : E → ℂ) x⟫_ℂ ∂volume = (volume.real S : ℂ) := by
      have h1 : ∫ x in Ω', ⟪(gLp : E → ℂ) x, (gLp : E → ℂ) x⟫_ℂ ∂volume =
          ∫ x in Ω', S.indicator (fun _ : E ↦ (1 : ℂ)) x ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hg₂.coeFn_toLp] with x hgx
        rw [hgx]; by_cases hx : x ∈ S <;> simp [g, hx]
      rw [h1, setIntegral_indicator hS_meas, Set.inter_eq_right.mpr hS_sub_Ω',
        setIntegral_const, Complex.real_smul, mul_one]
    rw [hint, Complex.reCLM_apply, Complex.ofReal_re]
  rw [hnorm_eq, Measure.real_def, ENNReal.toReal_eq_zero_iff] at hnorm0
  exact hnorm0.resolve_right hS_fin.ne

/-- **Lemma 2.15** (`\label{lem8}`, a.e. equality): when `Ω` and `periodCompletion Ω p` both form a
spectral pair with `dualBandMeasure p` (`p ≥ 2`), `Ω =ᵐ[volume] periodCompletion Ω p`. -/
theorem ae_eq_periodCompletion_of_hasSpectralPairMeasure {Ω : Set ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hspec : HasSpectralPairMeasure Ω (dualBandMeasure p))
    (hspec_tilde : HasSpectralPairMeasure (periodCompletion Ω p) (dualBandMeasure p)) :
    Ω =ᵐ[volume] periodCompletion Ω p :=
  ae_eq_of_subset_of_hasSpectralPairMeasure
    (lemma_2_14_iii Ω (by omega : 0 < p)) hspec hspec_tilde

/-- **Lemma 2.15** (`\label{lem8}`, tiling conclusion): if `Ω` is open and both `Ω` and
`periodCompletion Ω p` form a spectral pair with `dualBandMeasure p` (`p ≥ 2`), then `Ω` tiles `ℝ`
by `digitSet p`. -/
theorem tilesSpaceBy_digitSet_of_periodCompletion {Ω : Set ℝ} {p : ℕ}
    (hopen : IsOpen Ω) (hp : 2 ≤ p)
    (hspec : HasSpectralPairMeasure Ω (dualBandMeasure p))
    (hspec_tilde : HasSpectralPairMeasure (periodCompletion Ω p) (dualBandMeasure p)) :
    TilesSpaceBy Ω (digitSet p) :=
  (lemma_2_14_ii hopen hp hspec).1.congr_ae hspec.measurableSet
    (ae_eq_periodCompletion_of_hasSpectralPairMeasure hp hspec hspec_tilde).symm

end PeriodCompletionTiling

end Papers.arxiv_2510_23754
