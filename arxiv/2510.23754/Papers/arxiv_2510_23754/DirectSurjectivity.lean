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

public import Papers.arxiv_2510_23754.DirectPlancherel

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# Distributional Fourier Series and Surjectivity (Lemma 2.10 & Proposition 2.9)

Formalization of Lemma 2.10 and Proposition 2.9 in Chakraborty and Dutkay, *Some Plancherel
identities for unbounded subsets of $\mathbb R$ in duality* (`arXiv:2510.23754v2`, 2025,
revised `2026-03-04`), proved under standard Lean axioms:

* **Lemma 2.10** (`lemma_2_10`): distributional frequency-shifted Fourier series for periodic
  locally $L^2$ functions.
* **Proposition 2.9** (`fourier_indicator_periodSlice_int`, `prop_2_9_measurable`, `prop_2_9`,
  `hasSpectralPairMeasure_of_measurable_periodic_tile`,
  `hasSpectralPairMeasure_of_tilesSpaceBy_digitSet`, `directFourierEquiv`): surjectivity of the
  restricted Fourier transform onto $L^2([-1/(2p), 1/(2p)] + \mathbb{Z}, p\,dx)$ and the full
  direct spectral pair conclusion $(\Omega, p\,\mathrm{Leb}_{[-1/(2p), 1/(2p)] + \mathbb{Z}})$.

## Main declarations

* `Papers.arxiv_2510_23754.lemma_2_10`
* `Papers.arxiv_2510_23754.fourier_indicator_periodSlice_int`
* `Papers.arxiv_2510_23754.prop_2_9_measurable`
* `Papers.arxiv_2510_23754.prop_2_9`
* `Papers.arxiv_2510_23754.hasSpectralPairMeasure_of_measurable_periodic_tile`
* `Papers.arxiv_2510_23754.hasSpectralPairMeasure_of_tilesSpaceBy_digitSet`
* `Papers.arxiv_2510_23754.directFourierEquiv`

## Source correspondence

* `Unbounded_revised_version.tex` (`arXiv:2510.23754v2`, 2025, revised `2026-03-04`):
  * `\label{lem3,eql3.1}`: `lemma_2_10`
  * `\label{eq3.1}`, `\label{eq3.2}`, `\label{pr3}`:
    `fourier_indicator_periodSlice_int`, `prop_2_9_measurable`, `prop_2_9`,
    `hasSpectralPairMeasure_of_measurable_periodic_tile`,
    `hasSpectralPairMeasure_of_tilesSpaceBy_digitSet`, `directFourierEquiv`
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace Pointwise
  SchwartzMap Topology

namespace Papers.arxiv_2510_23754

/-! ### 1. Lemma 2.10 and Surjectivity (Proposition 2.9) -/

section DirectSurjectivity

/-- **Lemma 2.10** (`\label{lem3,eql3.1}`): for an a.e. `p`-periodic function `h̃ : ℝ → ℂ` (`p > 0`)
locally square-integrable on `[0, p]`, the distributional Fourier transform of `h̃` evaluates on
every Schwartz function `φ : 𝓢(ℝ, ℂ)` to
`(1 / p) * ∑' k : ℤ, 𝓕 ((Icc 0 p).indicator h̃) (k / p) * φ (k / p)`. -/
theorem lemma_2_10 {p : ℝ} (hp : 0 < p) {h : ℝ → ℂ}
    (hae : (fun x ↦ h (x + p)) =ᵐ[volume] h)
    (hmem : MemLp h 2 (volume.restrict (Set.Icc 0 p))) (φ : 𝓢(ℝ, ℂ)) :
    (𝓕 (periodicTemperedDist hp hae hmem)) φ =
      (1 / (p : ℂ)) * ∑' k : ℤ,
        𝓕 ((Set.Icc 0 p).indicator h) ((k : ℝ) / p) * φ ((k : ℝ) / p) :=
  fourier_periodicTemperedDist_apply hp hae hmem φ

private lemma mem_vadd_iff {c x : ℝ} {S : Set ℝ} : x ∈ c +ᵥ S ↔ x - c ∈ S := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]

private lemma indicator_ae_periodic_of_vadd_ae_eq {Ω : Set ℝ} {p : ℕ}
    (hper : ((1 : ℤ) : ℝ) * (p : ℝ) +ᵥ Ω =ᵐ[volume] Ω) :
    (fun x : ℝ ↦ Ω.indicator (1 : ℝ → ℂ) (x + (p : ℝ))) =ᵐ[volume]
      Ω.indicator (1 : ℝ → ℂ) := by
  simp only [Int.cast_one, one_mul] at hper
  have hneg : Ω =ᵐ[volume] (-(p : ℝ)) +ᵥ Ω := by
    have h0 := ae_eq_set.mp hper
    rw [ae_eq_set]
    have hs1 : Ω \ ((-(p : ℝ)) +ᵥ Ω) = (-(p : ℝ)) +ᵥ (((p : ℝ) +ᵥ Ω) \ Ω) := by
      ext x; simp only [Set.mem_sdiff, mem_vadd_iff, sub_neg_eq_add, add_sub_cancel_right]
    have hs2 : ((-(p : ℝ)) +ᵥ Ω) \ Ω = (-(p : ℝ)) +ᵥ (Ω \ ((p : ℝ) +ᵥ Ω)) := by
      ext x; simp only [Set.mem_sdiff, mem_vadd_iff, sub_neg_eq_add, add_sub_cancel_right]
    rw [hs1, hs2, measure_vadd, measure_vadd]
    exact ⟨h0.1, h0.2⟩
  have h0 := ae_eq_set.mp hneg
  refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) (measure_union_null h0.1 h0.2))
  simp only [Set.mem_ofPred_eq] at hx
  by_cases hxp : x + (p : ℝ) ∈ Ω
  · by_cases hxΩ : x ∈ Ω
    · exfalso; apply hx; simp [hxp, hxΩ]
    · exact Or.inr ⟨mem_vadd_iff.mpr (by simpa [sub_neg_eq_add] using hxp), hxΩ⟩
  · by_cases hxΩ : x ∈ Ω
    · exact Or.inl ⟨hxΩ, fun hmem ↦ hxp (by
        have h1 := mem_vadd_iff.mp hmem; simpa [sub_neg_eq_add] using h1)⟩
    · exfalso; apply hx; simp [hxp, hxΩ]

private lemma memLp_indicator_Icc_period {Ω : Set ℝ} (hΩ : MeasurableSet Ω) (p : ℕ) :
    MemLp (Ω.indicator (1 : ℝ → ℂ)) 2 (volume.restrict (Set.Icc 0 (p : ℝ))) := by
  have : Fact (volume (Set.Icc (0 : ℝ) (p : ℝ)) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  exact MemLp.of_bound ((measurable_const.indicator hΩ).aestronglyMeasurable) 1
    (ae_of_all _ fun x ↦ by by_cases hx : x ∈ Ω <;> simp [hx])

private lemma fourier_indicator_periodSlice_int_of_measurable {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    (p : ℕ) (hslice : TilesSpaceBy (periodSlice Ω p) (Set.range (Int.cast : ℤ → ℝ))) (l : ℤ) :
    𝓕 ((periodSlice Ω p).indicator (1 : ℝ → ℂ)) (l : ℝ) = if l = 0 then 1 else 0 := by
  have hvol : volume (periodSlice Ω p) = 1 := volume_eq_one_of_tilesSpaceBy_int hslice
  let Ω₀ := periodSlice Ω p
  have hΩ₀_meas : MeasurableSet Ω₀ := measurableSet_periodSlice hΩ p
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hpart : ∀ m : ℤ,
      ∫ x in Set.Ico (m : ℝ) ((m : ℝ) + 1),
        Complex.exp (↑(-2 * Real.pi * x * (l : ℝ)) * Complex.I) •
          Ω₀.indicator (1 : ℝ → ℂ) x ∂volume =
      ∫ y in Set.Ico (0 : ℝ) 1,
        Complex.exp (↑(-2 * Real.pi * y * (l : ℝ)) * Complex.I) *
          Ω₀.indicator (1 : ℝ → ℂ) (y + (m : ℝ)) ∂volume := fun m ↦ by
    have hpre : (fun y : ℝ ↦ y + (m : ℝ)) ⁻¹' Set.Ico (m : ℝ) ((m : ℝ) + 1) = Set.Ico 0 1 := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hmp : MeasurePreserving (fun y : ℝ ↦ y + (m : ℝ))
        (volume.restrict (Set.Ico 0 1)) (volume.restrict (Set.Ico (m : ℝ) ((m : ℝ) + 1))) := by
      have h0 := (measurePreserving_add_right volume (m : ℝ)).restrict_preimage
        (s := Set.Ico (m : ℝ) ((m : ℝ) + 1)) measurableSet_Ico
      rwa [hpre] at h0
    rw [← hmp.integral_comp (MeasurableEquiv.addRight (m : ℝ)).measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [smul_eq_mul]
    have hexp : Complex.exp (↑(-2 * Real.pi * (y + (m : ℝ)) * (l : ℝ)) * Complex.I) =
        Complex.exp (↑(-2 * Real.pi * y * (l : ℝ)) * Complex.I) := by
      have hml : (↑(-2 * Real.pi * (y + (m : ℝ)) * (l : ℝ)) * Complex.I : ℂ) =
          ↑(-2 * Real.pi * y * (l : ℝ)) * Complex.I +
            ((-m * l : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [hml, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-m * l), mul_one]
    rw [hexp]
  have hint_all : Integrable (fun x : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * x * (l : ℝ)) * Complex.I) •
        Ω₀.indicator (1 : ℝ → ℂ) x) volume :=
    ((integrableOn_const (C := (1 : ℝ))
      (hs := by rw [hvol]; exact ENNReal.one_ne_top)).integrable_indicator hΩ₀_meas).mono'
      (((Continuous.measurable (by fun_prop)).mul
        (measurable_const.indicator hΩ₀_meas)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        by_cases hx : x ∈ Ω₀ <;> simp [hx])
  have hdisj_Ico : Pairwise (Disjoint on fun m : ℤ ↦ Set.Ico (m : ℝ) ((m : ℝ) + 1)) := by
    intro m₁ m₂ hne; refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
      linarith [hx₁.2, hx₂.1]
    · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt
      linarith [hx₂.2, hx₁.1]
  have hiU_Ico : (⋃ m : ℤ, Set.Ico (m : ℝ) ((m : ℝ) + 1)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
    exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
  rw [← Measure.restrict_univ (μ := volume), ← hiU_Ico,
    integral_iUnion (fun _ ↦ measurableSet_Ico) hdisj_Ico hint_all.integrableOn]
  simp_rw [hpart]
  let f : ℤ → ℝ → ℂ := fun m y ↦
    Complex.exp (↑(-2 * Real.pi * y * (l : ℝ)) * Complex.I) * Ω₀.indicator (1 : ℝ → ℂ) (y + (m : ℝ))
  have hint_m : ∀ m : ℤ, Integrable (f m) (volume.restrict (Set.Ico 0 1)) := fun m ↦
    ((integrableOn_const (C := (1 : ℝ))
      (hs := by rw [hvol]; exact ENNReal.one_ne_top)).integrable_indicator
      hΩ₀_meas |>.comp_add_right (m : ℝ)).integrableOn.mono'
      (((Continuous.measurable (by fun_prop)).mul
        ((measurable_const.indicator hΩ₀_meas).comp
          (measurable_add_const _))).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        simp only [f, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        by_cases hy : y + (m : ℝ) ∈ Ω₀ <;> simp [hy])
  have hsum_norm : Summable fun m : ℤ ↦ ∫ y in Set.Ico 0 1, ‖f m y‖ := by
    have hnorm_m : ∀ m : ℤ, ∫ y in Set.Ico 0 1, ‖f m y‖ =
        (volume (Ω₀ ∩ Set.Ico (m : ℝ) ((m : ℝ) + 1))).toReal := fun m ↦ by
      have hind : (fun y : ℝ ↦ ‖f m y‖) =
          ((fun y : ℝ ↦ y + (m : ℝ)) ⁻¹' Ω₀).indicator (fun _ ↦ (1 : ℝ)) := funext fun y ↦ by
        simp only [f, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        by_cases hy : y + (m : ℝ) ∈ Ω₀ <;> simp [hy]
      have hpre : ((fun y : ℝ ↦ y + (m : ℝ)) ⁻¹' Ω₀) ∩ Set.Ico 0 1 =
          (fun y : ℝ ↦ y + (m : ℝ)) ⁻¹' (Ω₀ ∩ Set.Ico (m : ℝ) ((m : ℝ) + 1)) := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
      have hmeas_pre := hΩ₀_meas.preimage (measurable_add_const (m : ℝ))
      rw [hind, integral_indicator_const (1 : ℝ) hmeas_pre, Measure.real_def,
        Measure.restrict_apply hmeas_pre, smul_eq_mul, mul_one, hpre,
        ← (measurePreserving_add_right volume (m : ℝ)).measure_preimage
          ((hΩ₀_meas.inter measurableSet_Ico).nullMeasurableSet)]
    simp_rw [hnorm_m]
    have hdisj_m : Pairwise (Disjoint on fun m : ℤ ↦ Ω₀ ∩ Set.Ico (m : ℝ) ((m : ℝ) + 1)) :=
      fun _ _ h ↦ (hdisj_Ico h).mono Set.inter_subset_right Set.inter_subset_right
    exact ENNReal.summable_toReal (by
      rw [← measure_iUnion hdisj_m fun _ ↦ hΩ₀_meas.inter measurableSet_Ico,
        ← Set.inter_iUnion, hiU_Ico, Set.inter_univ, hvol]; exact ENNReal.one_ne_top)
  rw [integral_tsum_of_summable_integral_norm hint_m hsum_norm]
  have hae_sum : ∀ᵐ y ∂volume.restrict (Set.Ico 0 1),
      (∑' m : ℤ, f m y) = Complex.exp (↑(-2 * Real.pi * y * (l : ℝ)) * Complex.I) := by
    have hbad : volume ((Set.Ico 0 1 \ ⋃ s ∈ Set.range (Int.cast : ℤ → ℝ), s +ᵥ Ω₀) ∪
        ⋃ q : ℤ × ℤ, if q.1 = q.2 then ∅
          else (((-q.1 : ℤ) : ℝ) +ᵥ Ω₀) ∩ (((-q.2 : ℤ) : ℝ) +ᵥ Ω₀)) = 0 :=
      measure_union_null (measure_mono_null (Set.sdiff_subset_sdiff_left (Set.subset_univ _))
        hslice.volume_univ_sdiff) (measure_iUnion_null fun q : ℤ × ℤ ↦ by
          split_ifs with heq
          · simp
          · exact hslice.aedisjoint ⟨-q.1, rfl⟩ ⟨-q.2, rfl⟩
              (Int.cast_injective.ne_iff.mpr (neg_injective.ne_iff.mpr heq)))
    rw [ae_restrict_iff' measurableSet_Ico]
    refine ae_iff.mpr (measure_mono_null (fun y hy ↦ ?_) hbad)
    simp only [Set.mem_ofPred_eq, Classical.not_imp] at hy; obtain ⟨hy01, hneq⟩ := hy
    by_cases hcov : y ∈ ⋃ s ∈ Set.range (Int.cast : ℤ → ℝ), s +ᵥ Ω₀
    · obtain ⟨s, ⟨n, rfl⟩, hyn⟩ := Set.mem_iUnion₂.mp hcov
      obtain ⟨z, hzΩ₀, hzy⟩ := Set.mem_vadd_set.mp hyn; simp only [vadd_eq_add] at hzy
      have hm₀ : y + ((-n : ℤ) : ℝ) ∈ Ω₀ := by push_cast; convert hzΩ₀ using 1; linarith
      by_cases huniq : ∀ m : ℤ, y + (m : ℝ) ∈ Ω₀ → m = -n
      · exfalso; apply hneq
        rw [tsum_eq_single (-n) fun m hm ↦ by
          have : y + (m : ℝ) ∉ Ω₀ := fun hmem ↦ hm (huniq m hmem); simp [f, this]]
        simp only [f, Set.indicator_of_mem hm₀, Pi.one_apply, mul_one]
      · push Not at huniq; obtain ⟨m₁, hm₁, hm₁_ne⟩ := huniq
        refine Or.inr (Set.mem_iUnion.mpr ⟨(-n, m₁), ?_⟩)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hm₁_ne))]
        exact ⟨Set.mem_vadd_set.mpr ⟨y + ((-n : ℤ) : ℝ), hm₀,
            by simp only [vadd_eq_add, Int.cast_neg]; ring⟩,
          Set.mem_vadd_set.mpr ⟨y + (m₁ : ℝ), hm₁, by simp only [vadd_eq_add, Int.cast_neg]; ring⟩⟩
    · exact Or.inl ⟨hy01, hcov⟩
  rw [integral_congr_ae hae_sum, Measure.restrict_congr_set Ico_ae_eq_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hl : l = 0
  · subst hl; simp
  · simp only [hl, ↓reduceIte]
    let c : ℂ := ↑(-2 * Real.pi * (l : ℝ)) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (Int.cast_ne_zero.mpr hl)))
      Complex.I_ne_zero
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (↑(-2 * Real.pi * x * (l : ℝ)) * Complex.I)) x := by
      intro x _
      have hd : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (x : ℂ)) * (c * (1 : ℂ))) x :=
        (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x
          ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c)
      convert hd.div_const c using 1
      dsimp only [c]; push_cast; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have heq1 : c * ((1 : ℝ) : ℂ) = (-l : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp only [c]; push_cast; ring
    rw [heq1, Complex.exp_int_mul_two_pi_mul_I]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

/-- **Equation (2.4)** (`\label{eq3.1}`): for `Ω₀ = periodSlice Ω p` tiling `ℝ` by `ℤ`,
`𝓕 ((periodSlice Ω p).indicator 1) l` equals `1` if `l = 0` and `0` for all `l : ℤ` with `l ≠ 0`. -/
theorem fourier_indicator_periodSlice_int {Ω : Set ℝ} (hopen : IsOpen Ω) {p : ℕ} (hp : 2 ≤ p)
    (htile : TilesSpaceBy Ω (digitSet p)) (l : ℤ) :
    𝓕 ((periodSlice Ω p).indicator (1 : ℝ → ℂ)) (l : ℝ) = if l = 0 then 1 else 0 :=
  fourier_indicator_periodSlice_int_of_measurable hopen.measurableSet p
    (prop_2_5_iii_tiles hopen hp htile) l

private lemma fourier_indicator_Icc_period_eq_periodSlice (Ω : Set ℝ) (p : ℕ) (ξ : ℝ) :
    𝓕 ((Set.Icc 0 (p : ℝ)).indicator (Ω.indicator (1 : ℝ → ℂ))) ξ =
      𝓕 ((periodSlice Ω p).indicator (1 : ℝ → ℂ)) ξ := by
  rw [← fourier_indicator_Ico_eq_fourier_indicator_Icc]
  refine congrArg (fun g : ℝ → ℂ ↦ 𝓕 g ξ) (funext fun x ↦ ?_)
  simp only [periodSlice_def]
  by_cases hxI : x ∈ Set.Ico (0 : ℝ) (p : ℝ) <;> by_cases hxΩ : x ∈ Ω <;> simp [hxI, hxΩ]

private lemma exists_smooth_preimage_on_single_band {Ω : Set ℝ} (hΩ : MeasurableSet Ω) {p : ℕ}
    (hp : 2 ≤ p) (hper : ((1 : ℤ) : ℝ) * (p : ℝ) +ᵥ Ω =ᵐ[volume] Ω)
    (hslice : TilesSpaceBy (periodSlice Ω p) (Set.range (Int.cast : ℤ → ℝ)))
    (k₀ : ℤ) {g : ℝ → ℂ} (hg_diff : ContDiff ℝ (⊤ : ℕ∞) g) (hg_comp : HasCompactSupport g)
    (hg_supp : tsupport g ⊆ (k₀ : ℝ) +ᵥ dualBaseIoo p) :
    ∃ f : ℝ → ℂ, IntegrableOn f Ω volume ∧ MemLp f 2 (volume.restrict Ω) ∧
      ∀ t ∈ dualBandSet p, 𝓕 (Ω.indicator f) t = g t := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
  let G : 𝓢(ℝ, ℂ) := hg_comp.toSchwartzMap hg_diff
  let Φ : 𝓢(ℝ, ℂ) := 𝓕⁻ G
  let f : ℝ → ℂ := fun x ↦ (p : ℂ) * Φ x
  have hae_per := indicator_ae_periodic_of_vadd_ae_eq hper
  have hmem_Icc := memLp_indicator_Icc_period hΩ p
  have hf_int_all : Integrable (fun x : ℝ ↦ Ω.indicator (1 : ℝ → ℂ) x * (𝓕⁻ G) x) volume :=
    integrable_mul_fourierInv_schwartz hp_pos hae_per hmem_Icc G
  have hf_mem_all : MemLp (fun x : ℝ ↦ Ω.indicator (1 : ℝ → ℂ) x * (𝓕⁻ G) x) 2 volume :=
    memLp_two_mul_fourierInv_schwartz hp_pos hae_per hmem_Icc G
  have hΩf_eq : Ω.indicator f = fun x ↦ (p : ℂ) * (Ω.indicator (1 : ℝ → ℂ) x * (𝓕⁻ G) x) := by
    ext x; by_cases hx : x ∈ Ω <;> simp [f, Φ, hx]
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [← integrable_indicator_iff hΩ, hΩf_eq]
    exact hf_int_all.const_mul (p : ℂ)
  · rw [← memLp_indicator_iff_restrict hΩ.nullMeasurableSet, hΩf_eq]
    exact hf_mem_all.const_mul (p : ℂ)
  · intro t ht
    rw [hΩf_eq]
    have hfour_smul : 𝓕 (fun x ↦ (p : ℂ) * (Ω.indicator (1 : ℝ → ℂ) x * (𝓕⁻ G) x)) t =
        (p : ℂ) * 𝓕 (fun x ↦ Ω.indicator (1 : ℝ → ℂ) x * (𝓕⁻ G) x) t := by
      rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); simp only [smul_eq_mul]; ring
    rw [hfour_smul, fourier_mul_fourierInv_schwartz_apply hp_pos hae_per hmem_Icc G t]
    simp_rw [fourier_indicator_Icc_period_eq_periodSlice Ω p]
    rw [dualBandSet_def, Set.mem_iUnion] at ht
    obtain ⟨m₀, htm₀⟩ := ht; rw [mem_vadd_iff, Set.mem_Icc] at htm₀
    have h2p : 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ)) = 1 / (p : ℝ) := by ring
    let l₀ : ℤ := m₀ - k₀
    have htsum : (∑' k : ℤ, 𝓕 ((periodSlice Ω p).indicator (1 : ℝ → ℂ)) ((k : ℝ) / (p : ℝ)) *
        G (t - (k : ℝ) / (p : ℝ))) = g t := by
      rw [tsum_eq_single ((p : ℤ) * l₀)]
      · have hdiv : (((p : ℤ) * l₀ : ℤ) : ℝ) / (p : ℝ) = (l₀ : ℝ) := by
          push_cast; field_simp
        rw [hdiv, fourier_indicator_periodSlice_int_of_measurable hΩ p hslice l₀]
        by_cases hl0 : l₀ = 0
        · simp [hl0, G, hg_comp.toSchwartzMap_toFun]
        · have hg0 : g t = 0 := by
            by_contra hg_ne
            have hmem_supp := hg_supp (subset_tsupport g hg_ne)
            rw [mem_vadd_iff, dualBaseIoo_def, Set.mem_Ioo] at hmem_supp
            have hlt1 : (m₀ : ℝ) - (k₀ : ℝ) < 1 / (p : ℝ) := by linarith
            have hlt2 : -(1 / (p : ℝ)) < (m₀ : ℝ) - (k₀ : ℝ) := by linarith
            have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
            have h1p : 1 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr hp_ge1
            have hint1 : m₀ - k₀ < 1 := by exact_mod_cast (show (m₀ : ℝ) - (k₀ : ℝ) < 1 by linarith)
            have hint2 : -1 < m₀ - k₀ := by
              exact_mod_cast (show (-1 : ℝ) < (m₀ : ℝ) - (k₀ : ℝ) by linarith)
            apply hl0; dsimp only [l₀]; omega
          simp [hl0, hg0]
      · intro k hk
        by_cases hGk : G (t - (k : ℝ) / (p : ℝ)) = 0
        · rw [hGk, mul_zero]
        · exfalso; apply hk
          have hg_ne : g (t - (k : ℝ) / (p : ℝ)) ≠ 0 := by
            simpa [G, hg_comp.toSchwartzMap_toFun] using hGk
          have hmem_supp := hg_supp (subset_tsupport g hg_ne)
          rw [mem_vadd_iff, dualBaseIoo_def, Set.mem_Ioo] at hmem_supp
          have hdiff_lt : ((m₀ - k₀ : ℤ) : ℝ) - (k : ℝ) / (p : ℝ) < 1 / (p : ℝ) := by
            push_cast; linarith
          have hdiff_gt : -(1 / (p : ℝ)) < ((m₀ - k₀ : ℤ) : ℝ) - (k : ℝ) / (p : ℝ) := by
            push_cast; linarith
          have hcast_eq : (((p : ℤ) * (m₀ - k₀) - k : ℤ) : ℝ) / (p : ℝ) =
              ((m₀ - k₀ : ℤ) : ℝ) - (k : ℝ) / (p : ℝ) := by push_cast; field_simp
          have hmul1 : ((p : ℤ) * (m₀ - k₀) - k : ℤ) < 1 := by
            have h1 := (div_lt_iff₀ hp_pos).mp (hcast_eq.symm ▸ hdiff_lt)
            have h2 : (1 : ℝ) / (p : ℝ) * (p : ℝ) = 1 := one_div_mul_cancel hp_pos.ne'
            exact_mod_cast (by linarith : (((p : ℤ) * (m₀ - k₀) - k : ℤ) : ℝ) < 1)
          have hmul2 : (-1 : ℤ) < (p : ℤ) * (m₀ - k₀) - k := by
            have h1 := (lt_div_iff₀ hp_pos).mp (hcast_eq.symm ▸ hdiff_gt)
            have h2 : -(1 / (p : ℝ)) * (p : ℝ) = -1 := by field_simp
            exact_mod_cast (by linarith : (-1 : ℝ) < (((p : ℤ) * (m₀ - k₀) - k : ℤ) : ℝ))
          dsimp only [l₀]; omega
    rw [htsum]
    simp [hp_ne]

private lemma coeFn_finset_sum_memLp {μ : Measure ℝ} (s : Finset ℤ) {gk : ℤ → ℝ → ℂ}
    (hgk_mem : ∀ k : ℤ, MemLp (gk k) 2 μ) :
    (((∑ k ∈ s, (hgk_mem k).toLp (gk k)) : Lp ℂ 2 μ) : ℝ → ℂ) =ᵐ[μ]
      fun x ↦ ∑ k ∈ s, gk k x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)] with x hx
    exact hx
  | @insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add ((hgk_mem a).toLp (gk a)) (∑ k ∈ s', (hgk_mem k).toLp (gk k)),
      (hgk_mem a).coeFn_toLp, ih] with x hx1 hx2 hx3
    rw [hx1, Pi.add_apply, hx2, hx3]

/-- **Proposition 2.9 (measurable `pℤ`-periodic tile case)** (`\label{pr3}`): if `Ω ⊆ ℝ` is
measurable, `pℤ`-invariant a.e., and its slice `Ω ∩ [0, p)` tiles `ℝ` by `ℤ` (`2 ≤ p`), then
the image of `L¹(Ω) ∩ L²(Ω)` under `f ↦ 𝓕 (Ω.indicator f)` is dense in
`Lp ℂ 2 (dualBandMeasure p)`. -/
theorem prop_2_9_measurable {Ω : Set ℝ} (hΩ : MeasurableSet Ω) {p : ℕ} (hp : 2 ≤ p)
    (hper : ((1 : ℤ) : ℝ) * (p : ℝ) +ᵥ Ω =ᵐ[volume] Ω)
    (hslice : TilesSpaceBy (periodSlice Ω p) (Set.range (Int.cast : ℤ → ℝ))) :
    Dense {g : Lp ℂ 2 (dualBandMeasure p) | ∃ f : ℝ → ℂ, IntegrableOn f Ω volume ∧
      MemLp f 2 (volume.restrict Ω) ∧ (g : ℝ → ℂ) =ᵐ[dualBandMeasure p] 𝓕 (Ω.indicator f)} := by
  let M : Submodule ℂ (Lp ℂ 2 (dualBandMeasure p)) :=
    { carrier := {g | ∃ f : ℝ → ℂ, IntegrableOn f Ω volume ∧
        MemLp f 2 (volume.restrict Ω) ∧ (g : ℝ → ℂ) =ᵐ[dualBandMeasure p] 𝓕 (Ω.indicator f)}
      zero_mem' := ⟨0, integrableOn_zero, MemLp.zero, by
        have h0 : 𝓕 (Ω.indicator (0 : ℝ → ℂ)) = 0 := by ext ξ; simp [Real.fourier_eq']
        rw [h0]; exact Lp.coeFn_zero _ _ _⟩
      add_mem' := by
        rintro g₁ g₂ ⟨f₁, hf₁1, hf₁2, hae₁⟩ ⟨f₂, hf₂1, hf₂2, hae₂⟩
        refine ⟨f₁ + f₂, hf₁1.add hf₂1, hf₁2.add hf₂2, ?_⟩
        have hfour_add : 𝓕 (Ω.indicator (f₁ + f₂)) =
            𝓕 (Ω.indicator f₁) + 𝓕 (Ω.indicator f₂) := by
          have h1 : Integrable (Ω.indicator f₁) volume :=
            (integrable_indicator_iff hΩ).mpr hf₁1
          have h2 : Integrable (Ω.indicator f₂) volume :=
            (integrable_indicator_iff hΩ).mpr hf₂1
          have hind_eq : Ω.indicator (f₁ + f₂) = Ω.indicator f₁ + Ω.indicator f₂ := by
            ext x; by_cases hx : x ∈ Ω <;> simp [hx]
          rw [hind_eq]
          exact VectorFourier.fourierIntegral_add Real.continuous_fourierChar
            (innerSL ℝ).continuous₂ h1 h2
        rw [hfour_add]
        filter_upwards [Lp.coeFn_add g₁ g₂, hae₁, hae₂] with t ht h1 h2
        rw [ht, Pi.add_apply, Pi.add_apply, h1, h2]
      smul_mem' := by
        rintro c g ⟨f, hf1, hf2, hae⟩
        refine ⟨c • f, hf1.smul c, hf2.const_smul c, ?_⟩
        have hfour_smul : 𝓕 (Ω.indicator (c • f)) = c • 𝓕 (Ω.indicator f) := by
          ext ξ; simp only [Real.fourier_eq', Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          by_cases hx : x ∈ Ω <;> simp [hx]; ring
        rw [hfour_smul]
        filter_upwards [Lp.coeFn_smul c g, hae] with t ht h1
        rw [ht, Pi.smul_apply, Pi.smul_apply, h1] }
  suffices htop : M.topologicalClosure = ⊤ by
    intro g; change g ∈ closure (M : Set (Lp ℂ 2 (dualBandMeasure p)))
    rw [← Submodule.topologicalClosure_coe, htop]; trivial
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro w hw
  have hopen_U : IsOpen (dualOpenUnion p) := by
    rw [dualOpenUnion_def]
    exact isOpen_iUnion fun _ ↦ by rw [dualBaseIoo_def]; exact isOpen_Ioo.vadd _
  have hmeas_U : MeasurableSet (dualOpenUnion p) := hopen_U.measurableSet
  have hloc' : LocallyIntegrableOn (w : ℝ → ℂ) (dualOpenUnion p) volume := by
    have hw_mem :
        MemLp (w : ℝ → ℂ) 2 (ENNReal.ofReal (p : ℝ) • volume.restrict (dualOpenUnion p)) :=
      dualBandMeasure_eq_restrict_dualOpenUnion p ▸ Lp.memLp w
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hinv_ne : (ENNReal.ofReal (p : ℝ))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp_pos).ne'
    have heq_meas : (ENNReal.ofReal (p : ℝ))⁻¹ •
        (ENNReal.ofReal (p : ℝ) • volume.restrict (dualOpenUnion p)) =
        volume.restrict (dualOpenUnion p) := by
      rw [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top, one_smul]
    have hw_vol : MemLp (w : ℝ → ℂ) 2 (volume.restrict (dualOpenUnion p)) :=
      heq_meas ▸ hw_mem.smul_measure hinv_ne
    intro x hx
    obtain ⟨s, hs_nhds, hs_int⟩ := hw_vol.locallyIntegrable one_le_two x
    refine ⟨s ∩ dualOpenUnion p,
      nhdsWithin_le_nhds (Filter.inter_mem hs_nhds (hopen_U.mem_nhds hx)), ?_⟩
    rwa [IntegrableOn, Measure.restrict_restrict' hmeas_U] at hs_int
  have hae_band_mem : ∀ᵐ t ∂dualBandMeasure p, t ∈ dualBandSet p := by
    rw [ae_iff, dualBandMeasure_def, smul_apply, smul_eq_mul, mul_eq_zero]
    right
    rw [Measure.restrict_apply' (measurableSet_dualBandSet p)]
    change volume ((dualBandSet p)ᶜ ∩ dualBandSet p) = 0
    rw [Set.compl_inter_self, measure_empty]
  have hae : ∀ᵐ x ∂volume, x ∈ dualOpenUnion p → (w : ℝ → ℂ) x = 0 := by
    refine hopen_U.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc'
      fun ψ hψ_diff hψ_comp hψ_supp ↦ ?_
    let g : ℝ → ℂ := fun x ↦ (ψ x : ℂ)
    have hg_diff : ContDiff ℝ (⊤ : ℕ∞) g := Complex.ofRealCLM.contDiff.comp hψ_diff
    have hg_comp : HasCompactSupport g := hψ_comp.comp_left Complex.ofReal_zero
    have hg_supp : tsupport g ⊆ dualOpenUnion p :=
      (tsupport_comp_subset Complex.ofReal_zero ψ).trans hψ_supp
    have hg_mem : MemLp g 2 (dualBandMeasure p) :=
      ((hg_diff.continuous.memLp_of_hasCompactSupport hg_comp).smul_measure
        ENNReal.ofReal_ne_top).mono_measure (dualBandMeasure_le_smul_volume p)
    have hg_in_M : hg_mem.toLp g ∈ M := by
      obtain ⟨s, hs⟩ := hg_comp.isCompact.elim_finite_subcover
        (fun k : ℤ ↦ (k : ℝ) +ᵥ dualBaseIoo p)
        (fun _ ↦ by rw [dualBaseIoo_def]; exact isOpen_Ioo.vadd _)
        (fun x hx ↦ by rw [← dualOpenUnion_def]; exact hg_supp hx)
      let gk : ℤ → ℝ → ℂ := fun k ↦ ((k : ℝ) +ᵥ dualBaseIcc p).indicator g
      have hgk_diff : ∀ k : ℤ, ContDiff ℝ (⊤ : ℕ∞) (gk k) := fun k ↦ by
        rw [contDiff_iff_contDiffAt]; intro x
        by_cases hx_ts : x ∈ tsupport g
        · by_cases hxk : x ∈ (k : ℝ) +ᵥ dualBaseIcc p
          · have hnhds : (k : ℝ) +ᵥ dualBaseIoo p ∈ 𝓝 x := by
              obtain ⟨k₁, _, hxk₁⟩ := Set.mem_iUnion₂.mp (hs hx_ts)
              have hxk₁_cc : x ∈ (k₁ : ℝ) +ᵥ dualBaseIcc p := by
                rw [dualBaseIcc_def]; rw [dualBaseIoo_def] at hxk₁
                exact Set.vadd_set_mono Set.Ioo_subset_Icc_self hxk₁
              have hk_eq : k = k₁ := by
                by_contra hne
                exact Set.disjoint_left.mp (pairwiseDisjoint_dualBaseIcc hp hne) hxk hxk₁_cc
              subst hk_eq; rw [dualBaseIoo_def] at hxk₁ ⊢
              exact (isOpen_Ioo.vadd _).mem_nhds hxk₁
            exact (hg_diff.contDiffAt).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds
              fun y hy ↦ Set.indicator_of_mem (by
                rw [dualBaseIcc_def]; rw [dualBaseIoo_def] at hy
                exact Set.vadd_set_mono Set.Ioo_subset_Icc_self hy) g)
          · have hnhds : ((k : ℝ) +ᵥ dualBaseIcc p)ᶜ ∈ 𝓝 x := by
              rw [dualBaseIcc_def] at hxk ⊢; exact (isClosed_Icc.vadd _).isOpen_compl.mem_nhds hxk
            exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds
              fun y hy ↦ Set.indicator_of_notMem hy g)
        · have hnhds : (tsupport g)ᶜ ∈ 𝓝 x :=
            (isClosed_tsupport g).isOpen_compl.mem_nhds hx_ts
          exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem hnhds fun y hy ↦ by
              simp [gk, image_eq_zero_of_notMem_tsupport hy])
      have hgk_comp : ∀ k : ℤ, HasCompactSupport (gk k) := fun k ↦
        hg_comp.mono' fun _ hx ↦ by
          dsimp only [gk] at hx; rw [Set.support_indicator] at hx; exact subset_tsupport g hx.2
      have hgk_mem : ∀ k : ℤ, MemLp (gk k) 2 (dualBandMeasure p) := fun k ↦
        (((hgk_diff k).continuous.memLp_of_hasCompactSupport (hgk_comp k)).smul_measure
          ENNReal.ofReal_ne_top).mono_measure (dualBandMeasure_le_smul_volume p)
      have hgk_in_M : ∀ k ∈ s, (hgk_mem k).toLp (gk k) ∈ M := fun k _ ↦ by
        have hgk_supp : tsupport (gk k) ⊆ (k : ℝ) +ᵥ dualBaseIoo p := by
          have hclosed_k : IsClosed ((k : ℝ) +ᵥ dualBaseIcc p) := by
            rw [dualBaseIcc_def]; exact isClosed_Icc.vadd _
          have hsub1 : tsupport (gk k) ⊆ ((k : ℝ) +ᵥ dualBaseIcc p) ∩ tsupport g :=
            closure_minimal (fun x hx ↦ by
              have hne : gk k x ≠ 0 := hx
              by_cases hxk : x ∈ (k : ℝ) +ᵥ dualBaseIcc p
              · dsimp only [gk] at hne; rw [Set.indicator_of_mem hxk] at hne
                exact ⟨hxk, subset_tsupport g hne⟩
              · dsimp only [gk] at hne; rw [Set.indicator_of_notMem hxk] at hne
                exact absurd rfl hne)
              (hclosed_k.inter (isClosed_tsupport g))
          intro x hx
          obtain ⟨hxk, hxts⟩ := hsub1 hx
          obtain ⟨k₁, _, hxk₁⟩ := Set.mem_iUnion₂.mp (hs hxts)
          have hxk₁_cc : x ∈ (k₁ : ℝ) +ᵥ dualBaseIcc p := by
            rw [dualBaseIcc_def]; rw [dualBaseIoo_def] at hxk₁
            exact Set.vadd_set_mono Set.Ioo_subset_Icc_self hxk₁
          have hk_eq : k = k₁ := by
            by_contra hne
            exact Set.disjoint_left.mp (pairwiseDisjoint_dualBaseIcc hp hne) hxk hxk₁_cc
          subst hk_eq; exact hxk₁
        obtain ⟨fk, hfk₁, hfk₂, hfk_four⟩ :=
          exists_smooth_preimage_on_single_band hΩ hp hper hslice k
            (hgk_diff k) (hgk_comp k) hgk_supp
        refine ⟨fk, hfk₁, hfk₂, ?_⟩
        filter_upwards [(hgk_mem k).coeFn_toLp, hae_band_mem] with t ht htB
        rw [ht, (hfk_four t htB).symm]
      have hg_decomp : g = ∑ k ∈ s, gk k := by
        ext x; simp only [Finset.sum_apply]
        by_cases hx : x ∈ tsupport g
        · obtain ⟨k₀, hk₀, hxk₀⟩ := Set.mem_iUnion₂.mp (hs hx)
          have hxk₀_cc : x ∈ (k₀ : ℝ) +ᵥ dualBaseIcc p := by
            rw [dualBaseIcc_def]; rw [dualBaseIoo_def] at hxk₀
            exact Set.vadd_set_mono Set.Ioo_subset_Icc_self hxk₀
          rw [Finset.sum_eq_single k₀]
          · simp [gk, Set.indicator_of_mem hxk₀_cc]
          · intro k _ hkne
            have hdisj : Disjoint ((k : ℝ) +ᵥ dualBaseIcc p) ((k₀ : ℝ) +ᵥ dualBaseIcc p) :=
              pairwiseDisjoint_dualBaseIcc hp hkne
            simp [gk, Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hxk₀_cc)]
          · intro hk₀_not; exact absurd hk₀ hk₀_not
        · have hgx0 : g x = 0 := image_eq_zero_of_notMem_tsupport hx
          rw [hgx0, Eq.comm]; refine Finset.sum_eq_zero fun k _ ↦ by simp [gk, hgx0]
      have hgLp_eq : hg_mem.toLp g = ∑ k ∈ s, (hgk_mem k).toLp (gk k) := by
        apply Lp.ext
        filter_upwards [hg_mem.coeFn_toLp, coeFn_finset_sum_memLp s hgk_mem] with x hx1 hx2
        rw [hx1, hx2, hg_decomp, Finset.sum_apply]
      rw [hgLp_eq]; exact M.sum_mem hgk_in_M
    have hinner0 : ⟪hg_mem.toLp g, w⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hw (hg_mem.toLp g) hg_in_M
    rw [L2.inner_def] at hinner0
    let φ : ℝ → ℂ := fun x ↦ ⟪(hg_mem.toLp g : ℝ → ℂ) x, (w : ℝ → ℂ) x⟫_ℂ
    change ∫ x, φ x ∂(dualBandMeasure p) = 0 at hinner0
    rw [dualBandMeasure_eq_restrict_dualOpenUnion p, integral_smul_measure,
      Complex.real_smul, ENNReal.toReal_ofReal (by positivity)] at hinner0
    have hp_ne : ((p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hinner1 : ∫ x in dualOpenUnion p, ⟪(hg_mem.toLp g : ℝ → ℂ) x, (w : ℝ → ℂ) x⟫_ℂ ∂volume =
        0 := (mul_eq_zero.mp hinner0).resolve_left hp_ne
    have hrestr : ∫ x in dualOpenUnion p, ⟪(hg_mem.toLp g : ℝ → ℂ) x, (w : ℝ → ℂ) x⟫_ℂ ∂volume =
        ∫ x in dualOpenUnion p, ψ x • (w : ℝ → ℂ) x ∂volume := by
      refine integral_congr_ae ?_
      have hac' : volume.restrict (dualOpenUnion p) ≪ dualBandMeasure p := by
        rw [dualBandMeasure_eq_restrict_dualOpenUnion p]
        exact Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by
          rw [smul_apply, smul_eq_mul, mul_eq_zero] at hs0
          exact hs0.resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      filter_upwards [ae_iff.mpr (hac' (ae_iff.mp hg_mem.coeFn_toLp))] with x hx
      rw [hx, RCLike.inner_apply, mul_comm]
      change starRingEnd ℂ (ψ x : ℂ) * (w : ℝ → ℂ) x = ψ x • (w : ℝ → ℂ) x
      rw [Complex.conj_ofReal, Complex.real_smul]
    rw [hrestr, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hc ↦ hxU (hψ_supp hc), zero_smul]] at hinner1
    exact hinner1
  apply Lp.ext
  have hae_band : (w : ℝ → ℂ) =ᵐ[dualBandMeasure p] 0 := by
    let ψw : ℝ → ℂ := (w : ℝ → ℂ)
    change ∀ᵐ x ∂(dualBandMeasure p), ψw x = 0
    rw [ae_iff, dualBandMeasure_eq_restrict_dualOpenUnion p, smul_apply, smul_eq_mul, mul_eq_zero]
    right
    rw [← ae_iff, ae_restrict_iff' hmeas_U]
    exact hae
  exact hae_band.trans (Lp.coeFn_zero ℂ 2 (dualBandMeasure p)).symm

/-- **Proposition 2.9** (`\label{pr3}`): if `Ω ⊆ ℝ` is open and tiles `ℝ` by `{0, 1, ..., p - 1}`
(`2 ≤ p`), then the image of `L¹(Ω) ∩ L²(Ω)` under `f ↦ 𝓕 (Ω.indicator f)` is dense in
`Lp ℂ 2 (dualBandMeasure p)`. -/
theorem prop_2_9 {Ω : Set ℝ} (hopen : IsOpen Ω) {p : ℕ} (hp : 2 ≤ p)
    (htile : TilesSpaceBy Ω (digitSet p)) :
    Dense {g : Lp ℂ 2 (dualBandMeasure p) | ∃ f : ℝ → ℂ, IntegrableOn f Ω volume ∧
      MemLp f 2 (volume.restrict Ω) ∧ (g : ℝ → ℂ) =ᵐ[dualBandMeasure p] 𝓕 (Ω.indicator f)} :=
  prop_2_9_measurable hopen.measurableSet hp (prop_2_5_i hopen hp htile 1)
    (prop_2_5_iii_tiles hopen hp htile)

/-- **Direct implication of Theorem 1.8 (measurable periodic tile case)**: if `Ω ⊆ ℝ` is
measurable, `pℤ`-invariant a.e., and its slice `Ω ∩ [0, p)` tiles `ℝ` by `ℤ` (`2 ≤ p`), then
`(Ω, dualBandMeasure p)` is a spectral pair on `ℝ`. -/
theorem hasSpectralPairMeasure_of_measurable_periodic_tile {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    {p : ℕ} (hp : 2 ≤ p) (hper : ∀ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ Ω =ᵐ[volume] Ω)
    (hslice : TilesSpaceBy (periodSlice Ω p) (Set.range (Int.cast : ℤ → ℝ))) :
    HasSpectralPairMeasure Ω (dualBandMeasure p) :=
  ⟨hΩ, inferInstance,
    fun _ hf₁ hf₂ ↦ prop_2_8_measurable hΩ hp hper hslice hf₁ hf₂,
    prop_2_9_measurable hΩ hp (hper 1) hslice⟩

/-- **Direct implication of Theorem 1.8**: if `Ω ⊆ ℝ` is open and tiles `ℝ` by
`{0, 1, ..., p - 1}` (`2 ≤ p`), then `(Ω, dualBandMeasure p)` is a spectral pair on `ℝ`. -/
theorem hasSpectralPairMeasure_of_tilesSpaceBy_digitSet {Ω : Set ℝ} (hopen : IsOpen Ω)
    {p : ℕ} (hp : 2 ≤ p) (htile : TilesSpaceBy Ω (digitSet p)) :
    HasSpectralPairMeasure Ω (dualBandMeasure p) :=
  ⟨hopen.measurableSet, inferInstance,
    fun _ hf₁ hf₂ ↦ prop_2_8 hopen hp htile hf₁ hf₂,
    prop_2_9 hopen hp htile⟩

/-- The canonical unitary Fourier equivalence
`Lp ℂ 2 (volume.restrict Ω) ≃ₗᵢ[ℂ] Lp ℂ 2 (dualBandMeasure p)` for an open set `Ω ⊆ ℝ` tiling
`ℝ` by `{0, 1, ..., p - 1}` (`2 ≤ p`). -/
def directFourierEquiv {Ω : Set ℝ} (hopen : IsOpen Ω) {p : ℕ} (hp : 2 ≤ p)
    (htile : TilesSpaceBy Ω (digitSet p)) :
    Lp ℂ 2 (volume.restrict Ω) ≃ₗᵢ[ℂ] Lp ℂ 2 (dualBandMeasure p) :=
  spectralPairFourierEquiv (hasSpectralPairMeasure_of_tilesSpaceBy_digitSet hopen hp htile)

end DirectSurjectivity

end Papers.arxiv_2510_23754
