module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexsandro A. Ferreira, Gauss M. Cordeiro,
   "The modified odd Burr XII-G family of distributions: Properties and Applications",
   arXiv:2510.17567 (v1), https://arxiv.org/abs/2510.17567. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Statistics.Survival.HazardAging
public import Papers.arxiv_2510_17567.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Distributional Properties of the MOBXII-G Family

This module proves the fundamental distributional, analytical, survival, and hazard-rate
properties of the $\text{MOBXII-G}(\tau, \lambda)$ family from Section 1 of Ferreira and Cordeiro
(`arXiv:2510.17567v1`):

* `mobxiiOuterLink`: the outer generator map $H_{\tau, \lambda} : \mathbb{R} \to [0, 1]$,
  $H_{\tau, \lambda}(u) = 1 - (1 + W(u)^\tau)^{-\lambda}$ on $(0, 1)$, extended continuously by
  $0$ on $(-\infty, 0]$ and $1$ on $[1, \infty)$;
* `isCdf_mobxiiCdf`, `mobxiiMeasure`: proof that `mobxiiCdf G τ lam` satisfies
  `ProbabilityTheory.IsCdf` whenever `IsCdf G` and $\tau, \lambda > 0$, inducing a canonical
  Lebesgue–Stieltjes probability measure on $\mathbb{R}$;
* `hasDerivAt_mobxiiCdf`: differentiation of the MOBXII-G CDF yielding the exact MOBXII-G density;
* `survivalFun_mobxiiMeasure`, `hazardRate_mobxiiMeasure`,
  `mobxiiPdf_div_one_sub_mobxiiCdf_eq_mobxiiHrf`: bridges to `ProbabilityTheory.survivalFun` and
  `ProbabilityTheory.hazardRate`, and verification of $h(x) = f(x) / (1 - F(x))$;
* `mobxiiCdf_one_eq_mollCdf`, `mobxiiPdf_one_eq_mollPdf`: reduction to the modified odd
  log-logistic-G ($\text{MOLL-G}$) family at $\lambda = 1$.

## Main declarations

* `mobxiiOuterLink`, `strictMonoOn_mobxiiOuterLink_Icc`, `continuous_mobxiiOuterLink`: outer
  generator link properties.
* `isCdf_mobxiiCdf`, `mobxiiMeasure`, `cdf_mobxiiMeasure`: CDF validity and Borel probability
  measure.
* `hasDerivAt_mobxiiCdf`, `mobxiiPdf_nonneg`, `mobxiiPdf_pos`: CDF derivative and PDF positivity.
* `survivalFun_mobxiiMeasure`, `hazardRate_mobxiiMeasure`,
  `mobxiiPdf_div_one_sub_mobxiiCdf_eq_mobxiiHrf`: survival and hazard-rate identities.
* `mobxiiCdf_one_eq_mollCdf`, `mobxiiPdf_one_eq_mollPdf`: MOLL-G reduction at $\lambda = 1$.

## Source correspondence

* Section 1, Equation 2 (lines 72–74) in
  `artigo_MOBXII-G.tex`: `isCdf_mobxiiCdf`, `mobxiiMeasure`,
  `cdf_mobxiiMeasure`.
* Section 1, Equation 3 (lines 76–78) in
  `artigo_MOBXII-G.tex`: `hasDerivAt_mobxiiCdf`,
  `mobxiiPdf_nonneg`, `mobxiiPdf_pos`.
* Section 1, Equation 4 (lines 81–83) in
  `artigo_MOBXII-G.tex`: `survivalFun_mobxiiMeasure`,
  `hazardRate_mobxiiMeasure`, `mobxiiPdf_div_one_sub_mobxiiCdf_eq_mobxiiHrf`.
* Section 1 (line 85) in `artigo_MOBXII-G.tex`:
  `mobxiiCdf_one_eq_mollCdf`, `mobxiiPdf_one_eq_mollPdf`.

-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2510_17567

/-! ### Outer generator map $H_{\tau, \lambda}(u)$ -/

/-- The outer generator map $H_{\tau, \lambda} : \mathbb{R} \to [0, 1]$ sending $u \in (0, 1)$ to
$1 - (1 + W(u)^\tau)^{-\lambda}$, $u \le 0$ to $0$, and $u \ge 1$ to $1$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiOuterLink (τ lam u : ℝ) : ℝ :=
  if u ≤ 0 then 0
  else if 1 ≤ u then 1
  else 1 - (1 + (mobxiiLink u) ^ τ) ^ (-lam)

/-- Factorization `mobxiiCdf G τ lam x = mobxiiOuterLink τ lam (G x)`. -/
theorem mobxiiCdf_eq_mobxiiOuterLink (G : ℝ → ℝ) (τ lam x : ℝ) :
    mobxiiCdf G τ lam x = mobxiiOuterLink τ lam (G x) := by
  rw [mobxiiCdf_apply]
  simp only [mobxiiOuterLink]

/-- Evaluation of `mobxiiOuterLink` for $u \le 0$. -/
@[simp]
theorem mobxiiOuterLink_of_le_zero {u : ℝ} (hu : u ≤ 0) (τ lam : ℝ) :
    mobxiiOuterLink τ lam u = 0 := by
  simp only [mobxiiOuterLink, hu, ↓reduceIte]

/-- Evaluation of `mobxiiOuterLink` for $1 \le u$. -/
@[simp]
theorem mobxiiOuterLink_of_one_le {u : ℝ} (hu : 1 ≤ u) (τ lam : ℝ) :
    mobxiiOuterLink τ lam u = 1 := by
  simp only [mobxiiOuterLink, not_le.mpr (by linarith : 0 < u), hu, ↓reduceIte]

/-- Evaluation of `mobxiiOuterLink` for $u \in (0, 1)$. -/
theorem mobxiiOuterLink_of_mem_Ioo {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) (τ lam : ℝ) :
    mobxiiOuterLink τ lam u = 1 - (1 + (mobxiiLink u) ^ τ) ^ (-lam) := by
  simp only [mobxiiOuterLink, not_le.mpr hu₀, not_le.mpr hu₁, ↓reduceIte]

/-- For $u \in (0, 1)$ and $\lambda > 0$, $0 < H_{\tau, \lambda}(u) < 1$. -/
theorem mobxiiOuterLink_mem_Ioo {τ lam u : ℝ} (hlam : 0 < lam)
    (hu₀ : 0 < u) (hu₁ : u < 1) :
    mobxiiOuterLink τ lam u ∈ Set.Ioo 0 1 := by
  rw [mobxiiOuterLink_of_mem_Ioo hu₀ hu₁]
  have hw : 0 < mobxiiLink u := mobxiiLink_pos hu₀ hu₁
  have hbase : 1 < 1 + (mobxiiLink u) ^ τ := by linarith [Real.rpow_pos_of_pos hw τ]
  have hpow_pos : 0 < (1 + (mobxiiLink u) ^ τ) ^ (-lam) :=
    Real.rpow_pos_of_pos (by linarith) (-lam)
  have hpow_lt : (1 + (mobxiiLink u) ^ τ) ^ (-lam) < 1 := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hbase hlam)
  exact ⟨by linarith, by linarith⟩

/-- Strict monotonicity of `mobxiiOuterLink τ lam` on `[0, 1]`. -/
theorem strictMonoOn_mobxiiOuterLink_Icc {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    StrictMonoOn (mobxiiOuterLink τ lam) (Set.Icc 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  rcases eq_or_lt_of_le hu₁.1 with rfl | hu₁_pos
  · rw [mobxiiOuterLink_of_le_zero le_rfl]
    rcases eq_or_lt_of_le hu₂.2 with rfl | hu₂_lt
    · rw [mobxiiOuterLink_of_one_le le_rfl]; exact zero_lt_one
    · exact (mobxiiOuterLink_mem_Ioo hlam hlt hu₂_lt).1
  · rcases eq_or_lt_of_le hu₂.2 with rfl | hu₂_lt
    · rw [mobxiiOuterLink_of_one_le le_rfl]
      exact (mobxiiOuterLink_mem_Ioo hlam hu₁_pos hlt).2
    · rw [mobxiiOuterLink_of_mem_Ioo hu₁_pos (hlt.trans hu₂_lt),
        mobxiiOuterLink_of_mem_Ioo (hu₁_pos.trans hlt) hu₂_lt]
      have hw_lt : mobxiiLink u₁ < mobxiiLink u₂ :=
        mobxiiLink_lt_mobxiiLink (by linarith) hu₂_lt hlt
      have hw₁_pos : 0 < mobxiiLink u₁ := mobxiiLink_pos hu₁_pos (hlt.trans hu₂_lt)
      have hwt_lt : (mobxiiLink u₁) ^ τ < (mobxiiLink u₂) ^ τ :=
        Real.rpow_lt_rpow hw₁_pos.le hw_lt hτ
      have hb₁ : 0 < 1 + (mobxiiLink u₁) ^ τ := by
        linarith [Real.rpow_pos_of_pos hw₁_pos τ]
      have hpow_lt : (1 + (mobxiiLink u₂) ^ τ) ^ (-lam) < (1 + (mobxiiLink u₁) ^ τ) ^ (-lam) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg hb₁.le]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos hb₁ lam)
          (Real.rpow_lt_rpow hb₁.le (by linarith) hlam)
      linarith

/-- Global monotonicity of `mobxiiOuterLink τ lam` on `ℝ`. -/
theorem monotone_mobxiiOuterLink {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    Monotone (mobxiiOuterLink τ lam) := by
  intro u₁ u₂ hle
  by_cases hu₂_le : u₂ ≤ 0
  · rw [mobxiiOuterLink_of_le_zero (hle.trans hu₂_le), mobxiiOuterLink_of_le_zero hu₂_le]
  · push Not at hu₂_le
    by_cases hu₁_le : u₁ ≤ 0
    · rw [mobxiiOuterLink_of_le_zero hu₁_le]
      by_cases hu₂_ge : 1 ≤ u₂
      · rw [mobxiiOuterLink_of_one_le hu₂_ge]; exact zero_le_one
      · push Not at hu₂_ge
        exact (mobxiiOuterLink_mem_Ioo hlam hu₂_le hu₂_ge).1.le
    · push Not at hu₁_le
      by_cases hu₁_ge : 1 ≤ u₁
      · rw [mobxiiOuterLink_of_one_le hu₁_ge, mobxiiOuterLink_of_one_le (hu₁_ge.trans hle)]
      · push Not at hu₁_ge
        by_cases hu₂_ge : 1 ≤ u₂
        · rw [mobxiiOuterLink_of_one_le hu₂_ge]
          exact (mobxiiOuterLink_mem_Ioo hlam hu₁_le hu₁_ge).2.le
        · push Not at hu₂_ge
          exact (strictMonoOn_mobxiiOuterLink_Icc hτ hlam).monotoneOn
            ⟨hu₁_le.le, hu₁_ge.le⟩ ⟨hu₂_le.le, hu₂_ge.le⟩ hle

/-- Global continuity of `mobxiiOuterLink τ lam` on `ℝ` for $\tau, \lambda > 0$. -/
theorem continuous_mobxiiOuterLink {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    Continuous (mobxiiOuterLink τ lam) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · have hev : mobxiiOuterLink τ lam =ᶠ[nhds u] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hu_neg) fun t ht ↦
        mobxiiOuterLink_of_le_zero (le_of_lt ht) τ lam
    exact continuousAt_const.congr hev.symm
  · rw [continuousAt_iff_continuous_left'_right']
    constructor
    · have hev : mobxiiOuterLink τ lam =ᶠ[nhdsWithin 0 (Set.Iio 0)] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
          mobxiiOuterLink_of_le_zero (le_of_lt ht) τ lam
      simpa [mobxiiOuterLink_of_le_zero le_rfl] using
        (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq hev
          (mobxiiOuterLink_of_le_zero le_rfl τ lam)
    · have hev : mobxiiOuterLink τ lam =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          fun t ↦ 1 - (1 + (mobxiiLink t) ^ τ) ^ (-lam) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        exact mobxiiOuterLink_of_mem_Ioo ht.1 ht.2 τ lam
      have hlink0 : Tendsto mobxiiLink (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : ContinuousWithinAt mobxiiLink (Set.Ioo (-2) 1) 0 :=
          continuousOn_mobxiiLink_Ioo 0 ⟨by norm_num, zero_lt_one⟩
        have hmem : Set.Ioo (-2 : ℝ) 1 ∈ nhds (0 : ℝ) :=
          Ioo_mem_nhds (by norm_num) zero_lt_one
        simpa using hc.tendsto.mono_left (nhdsWithin_le_of_mem (mem_nhdsWithin_of_mem_nhds hmem))
      have hpow0 : Tendsto (fun t ↦ (mobxiiLink t) ^ τ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : ContinuousAt (fun x : ℝ ↦ x ^ τ) 0 :=
          (Real.continuous_rpow_const hτ.le).continuousAt
        have hct : Tendsto (fun x : ℝ ↦ x ^ τ) (nhds 0) (nhds 0) := by
          simpa [Real.zero_rpow hτ.ne'] using hc.tendsto
        exact hct.comp hlink0
      have hinner : Tendsto (fun t ↦ 1 + (mobxiiLink t) ^ τ)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa using tendsto_const_nhds.add hpow0
      have houter : Tendsto (fun t ↦ 1 - (1 + (mobxiiLink t) ^ τ) ^ (-lam))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hrp : Tendsto (fun s : ℝ ↦ s ^ (-lam)) (nhds 1) (nhds 1) := by
          simpa using (continuousAt_id.rpow_const (Or.inl one_ne_zero)).tendsto
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hrp.comp hinner)
      rw [ContinuousWithinAt, mobxiiOuterLink_of_le_zero le_rfl]
      exact houter.congr' hev.symm
  · rcases lt_trichotomy u 1 with hu_lt1 | rfl | hu_gt1
    · have hev : mobxiiOuterLink τ lam =ᶠ[nhds u]
          fun t ↦ 1 - (1 + (mobxiiLink t) ^ τ) ^ (-lam) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hu_pos hu_lt1) fun t ht ↦
          mobxiiOuterLink_of_mem_Ioo ht.1 ht.2 τ lam
      have hc_link : ContinuousAt mobxiiLink u :=
        (continuousOn_mobxiiLink_Ioo u ⟨by linarith, hu_lt1⟩).continuousAt
          (Ioo_mem_nhds (by linarith) hu_lt1)
      have hc_pow : ContinuousAt (fun t ↦ (mobxiiLink t) ^ τ) u :=
        (Real.continuous_rpow_const hτ.le).continuousAt.comp hc_link
      have hbase_ne : 1 + (mobxiiLink u) ^ τ ≠ 0 := by
        linarith [Real.rpow_pos_of_pos (mobxiiLink_pos hu_pos hu_lt1) τ]
      have hc_base : ContinuousAt (fun t ↦ 1 + (mobxiiLink t) ^ τ) u := hc_pow.const_add 1
      have hrp : ContinuousAt (fun s : ℝ ↦ s ^ (-lam)) (1 + (mobxiiLink u) ^ τ) :=
        continuousAt_id.rpow_const (Or.inl hbase_ne)
      have hc_out : ContinuousAt (fun t ↦ 1 - (1 + (mobxiiLink t) ^ τ) ^ (-lam)) u :=
        continuousAt_const.sub (ContinuousAt.comp (g := fun s : ℝ ↦ s ^ (-lam)) hrp hc_base)
      exact hc_out.congr hev.symm
    · rw [continuousAt_iff_continuous_left'_right']
      constructor
      · have hev : mobxiiOuterLink τ lam =ᶠ[nhdsWithin 1 (Set.Iio 1)]
            fun t ↦ 1 - (1 + (mobxiiLink t) ^ τ) ^ (-lam) := by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
          exact mobxiiOuterLink_of_mem_Ioo ht.1 ht.2 τ lam
        have hden : Tendsto (fun t : ℝ ↦ 2 - t * (1 + t)) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
          have hc : ContinuousAt (fun t : ℝ ↦ 2 - t * (1 + t)) 1 := by fun_prop
          have hc0 : Tendsto (fun t : ℝ ↦ 2 - t * (1 + t)) (nhds 1) (nhds 0) := by
            convert hc.tendsto using 2
            norm_num
          exact hc0.mono_left nhdsWithin_le_nhds
        have hden_pos : ∀ᶠ t : ℝ in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)), 0 < 2 - t * (1 + t) := by
          have hmem : Set.Ioo (-2 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)) :=
            Ioo_mem_nhdsLT (by norm_num)
          filter_upwards [hmem] with t ht
          exact two_sub_mul_one_add_pos ht.1 ht.2
        have hden_gt : Tendsto (fun t : ℝ ↦ 2 - t * (1 + t))
            (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden hden_pos
        have hinv : Tendsto (fun t : ℝ ↦ (2 - t * (1 + t))⁻¹)
            (nhdsWithin 1 (Set.Iio 1)) atTop :=
          tendsto_inv_nhdsGT_zero.comp hden_gt
        have hnum : Tendsto (fun t : ℝ ↦ 2 * t) (nhdsWithin 1 (Set.Iio 1)) (nhds 2) := by
          have hc : ContinuousAt (fun t : ℝ ↦ 2 * t) 1 := by fun_prop
          have hc2 : Tendsto (fun t : ℝ ↦ 2 * t) (nhds 1) (nhds 2) := by
            convert hc.tendsto using 2
            norm_num
          exact hc2.mono_left nhdsWithin_le_nhds
        have hlink_top : Tendsto mobxiiLink (nhdsWithin 1 (Set.Iio 1)) atTop := by
          have hmul : Tendsto (fun t : ℝ ↦ (2 * t) * (2 - t * (1 + t))⁻¹)
              (nhdsWithin 1 (Set.Iio 1)) atTop :=
            Filter.Tendsto.pos_mul_atTop zero_lt_two hnum hinv
          simpa [funext mobxiiLink_def, div_eq_mul_inv] using hmul
        have hwt_top : Tendsto (fun t ↦ (mobxiiLink t) ^ τ) (nhdsWithin 1 (Set.Iio 1)) atTop :=
          (tendsto_rpow_atTop hτ).comp hlink_top
        have hb_top : Tendsto (fun t ↦ 1 + (mobxiiLink t) ^ τ)
            (nhdsWithin 1 (Set.Iio 1)) atTop :=
          (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id).comp hwt_top
        have hpow_zero : Tendsto (fun t ↦ (1 + (mobxiiLink t) ^ τ) ^ (-lam))
            (nhdsWithin 1 (Set.Iio 1)) (nhds 0) :=
          (tendsto_rpow_neg_atTop hlam).comp hb_top
        have hlim : Tendsto (fun t ↦ 1 - (1 + (mobxiiLink t) ^ τ) ^ (-lam))
            (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow_zero
        rw [ContinuousWithinAt, mobxiiOuterLink_of_one_le le_rfl]
        exact hlim.congr' hev.symm
      · have hev : mobxiiOuterLink τ lam =ᶠ[nhdsWithin 1 (Set.Ioi 1)] fun _ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
            mobxiiOuterLink_of_one_le (le_of_lt ht) τ lam
        simpa [mobxiiOuterLink_of_one_le le_rfl] using
          (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq hev
            (mobxiiOuterLink_of_one_le le_rfl τ lam)
    · have hev : mobxiiOuterLink τ lam =ᶠ[nhds u] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hu_gt1) fun t ht ↦
          mobxiiOuterLink_of_one_le (le_of_lt ht) τ lam
      exact continuousAt_const.congr hev.symm

/-! ### `ProbabilityTheory.IsCdf` and induced probability measure -/

/-- **Validity of the MOBXII-G CDF**: For any baseline cumulative distribution function `G`
(`ProbabilityTheory.IsCdf G`) and positive shape parameters $\tau, \lambda > 0$,
`mobxiiCdf G τ lam` is a valid cumulative distribution function on $\mathbb{R}$. -/
theorem isCdf_mobxiiCdf {G : ℝ → ℝ} (hG : IsCdf G) {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    IsCdf (mobxiiCdf G τ lam) := by
  have hfun : mobxiiCdf G τ lam = mobxiiOuterLink τ lam ∘ G :=
    funext (mobxiiCdf_eq_mobxiiOuterLink G τ lam)
  rw [hfun]
  exact
    { monotone := (monotone_mobxiiOuterLink hτ hlam).comp hG.monotone
      continuousWithinAt_Ici := fun x ↦
        (continuous_mobxiiOuterLink hτ hlam).continuousAt.comp_continuousWithinAt
          (hG.continuousWithinAt_Ici x)
      tendsto_atBot := by
        have h0 : mobxiiOuterLink τ lam 0 = 0 := mobxiiOuterLink_of_le_zero le_rfl τ lam
        rw [← h0]
        exact (continuous_mobxiiOuterLink hτ hlam).continuousAt.tendsto.comp hG.tendsto_atBot
      tendsto_atTop := by
        have h1 : mobxiiOuterLink τ lam 1 = 1 := mobxiiOuterLink_of_one_le le_rfl τ lam
        rw [← h1]
        exact (continuous_mobxiiOuterLink hτ hlam).continuousAt.tendsto.comp hG.tendsto_atTop }

/-- Canonical Lebesgue–Stieltjes Borel probability measure on $\mathbb{R}$ induced by the
$\text{MOBXII-G}(\tau, \lambda)$ CDF. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiMeasure {G : ℝ → ℝ} (hG : IsCdf G) {τ lam : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) : Measure ℝ :=
  (isCdf_mobxiiCdf hG hτ hlam).toStieltjesFunction.measure

/-- `mobxiiMeasure` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureMobxiiMeasure {G : ℝ → ℝ} (hG : IsCdf G) {τ lam : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) : IsProbabilityMeasure (mobxiiMeasure hG hτ hlam) :=
  (isCdf_mobxiiCdf hG hτ hlam).isProbabilityMeasure_measure

/-- Evaluating `ProbabilityTheory.cdf` on `mobxiiMeasure` recovers `mobxiiCdf`. -/
@[simp]
theorem cdf_mobxiiMeasure {G : ℝ → ℝ} (hG : IsCdf G) {τ lam : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) (x : ℝ) :
    cdf (mobxiiMeasure hG hτ hlam) x = mobxiiCdf G τ lam x :=
  congrFun (isCdf_mobxiiCdf hG hτ hlam).cdf_measure x

/-- Evaluating `ProbabilityTheory.survivalFun` on `mobxiiMeasure` recovers `mobxiiSurvival`. -/
@[simp]
theorem survivalFun_mobxiiMeasure {G : ℝ → ℝ} (hG : IsCdf G) {τ lam : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) (x : ℝ) :
    survivalFun (mobxiiMeasure hG hτ hlam) x = mobxiiSurvival G τ lam x := by
  rw [survivalFun_def, cdf_mobxiiMeasure, mobxiiSurvival_apply]

/-! ### Derivative of MOBXII-G CDF (PDF), Hazard Rate, and MOLL-G Special Case -/

/-- Whenever $0 < G(x) < 1$ and $G$ has derivative $g(x)$ at $x$, `mobxiiCdf G τ lam` has
derivative `mobxiiPdf G g τ lam x` at $x$. -/
theorem hasDerivAt_mobxiiCdf {G g : ℝ → ℝ} {x τ lam : ℝ}
    (hGx₀ : 0 < G x) (hGx₁ : G x < 1) (hg : HasDerivAt G (g x) x) :
    HasDerivAt (mobxiiCdf G τ lam) (mobxiiPdf G g τ lam x) x := by
  have hw_pos : 0 < mobxiiLink (G x) := mobxiiLink_pos hGx₀ hGx₁
  have hden_pos : 0 < 2 - G x * (1 + G x) := two_sub_mul_one_add_pos (by linarith) hGx₁
  have hW : HasDerivAt (fun t ↦ mobxiiLink (G t))
      ((2 * (2 + G x ^ 2) / (2 - G x * (1 + G x)) ^ 2) * g x) x :=
    (hasDerivAt_mobxiiLink (by linarith) hGx₁).comp x hg
  have hWτ : HasDerivAt (fun t ↦ (mobxiiLink (G t)) ^ τ)
      ((2 * (2 + G x ^ 2) / (2 - G x * (1 + G x)) ^ 2) * g x *
        τ * (mobxiiLink (G x)) ^ (τ - 1)) x :=
    hW.rpow_const (Or.inl hw_pos.ne')
  have h1Wτ : HasDerivAt (fun t ↦ 1 + (mobxiiLink (G t)) ^ τ)
      ((2 * (2 + G x ^ 2) / (2 - G x * (1 + G x)) ^ 2) * g x *
        τ * (mobxiiLink (G x)) ^ (τ - 1)) x :=
    hWτ.const_add 1
  have hbase_pos : 0 < 1 + (mobxiiLink (G x)) ^ τ := by
    linarith [Real.rpow_pos_of_pos hw_pos τ]
  have hpow : HasDerivAt (fun t ↦ (1 + (mobxiiLink (G t)) ^ τ) ^ (-lam))
      (((2 * (2 + G x ^ 2) / (2 - G x * (1 + G x)) ^ 2) * g x *
        τ * (mobxiiLink (G x)) ^ (τ - 1)) * (-lam) *
        (1 + (mobxiiLink (G x)) ^ τ) ^ (-lam - 1)) x :=
    h1Wτ.rpow_const (Or.inl hbase_pos.ne')
  have houter : HasDerivAt (fun t ↦ 1 - (1 + (mobxiiLink (G t)) ^ τ) ^ (-lam))
      (-(((2 * (2 + G x ^ 2) / (2 - G x * (1 + G x)) ^ 2) * g x *
        τ * (mobxiiLink (G x)) ^ (τ - 1)) * (-lam) *
        (1 + (mobxiiLink (G x)) ^ τ) ^ (-lam - 1))) x :=
    hpow.const_sub 1
  have hev : mobxiiCdf G τ lam =ᶠ[nhds x]
      fun t ↦ 1 - (1 + (mobxiiLink (G t)) ^ τ) ^ (-lam) := by
    have hcont : ContinuousAt G x := hg.continuousAt
    have hmem : ∀ᶠ t in nhds x, G t ∈ Set.Ioo 0 1 :=
      hcont.preimage_mem_nhds (Ioo_mem_nhds hGx₀ hGx₁)
    filter_upwards [hmem] with t ht
    rw [mobxiiCdf_of_mem_Ioo ht.1 ht.2, mobxiiLink_def]
  have hderiv_eq :
      -(((2 * (2 + G x ^ 2) / (2 - G x * (1 + G x)) ^ 2) * g x *
        τ * (mobxiiLink (G x)) ^ (τ - 1)) * (-lam) *
        (1 + (mobxiiLink (G x)) ^ τ) ^ (-lam - 1)) =
        mobxiiPdf G g τ lam x := by
    rw [mobxiiPdf_of_mem_Ioo hGx₀ hGx₁, mobxiiLink_def]
    have hexp : -lam - 1 = -(lam + 1) := by ring
    rw [hexp, Real.div_rpow (by linarith) hden_pos.le,
      Real.mul_rpow (by norm_num) hGx₀.le]
    have hden_pow : (2 - G x * (1 + G x)) ^ (τ - 1) * (2 - G x * (1 + G x)) ^ 2 =
        (2 - G x * (1 + G x)) ^ (τ + 1) := by
      rw [← Real.rpow_natCast (2 - G x * (1 + G x)) 2, ← Real.rpow_add hden_pos]
      ring_nf
    have hden2_ne : (2 - G x * (1 + G x)) ^ 2 ≠ 0 := (pow_pos hden_pos 2).ne'
    have hdenτ1_ne : (2 - G x * (1 + G x)) ^ (τ - 1) ≠ 0 :=
      (Real.rpow_pos_of_pos hden_pos _).ne'
    calc
      -(((2 * (2 + G x ^ 2) / (2 - G x * (1 + G x)) ^ 2) * g x *
          τ * (2 ^ (τ - 1) * G x ^ (τ - 1) / (2 - G x * (1 + G x)) ^ (τ - 1))) * (-lam) *
          (1 + (2 * G x / (2 - G x * (1 + G x))) ^ τ) ^ (-(lam + 1)))
        = (2 ^ (τ - 1) * 2 * τ * lam * g x * (2 + G x ^ 2) * G x ^ (τ - 1) /
            ((2 - G x * (1 + G x)) ^ (τ - 1) * (2 - G x * (1 + G x)) ^ 2)) *
            (1 + (2 * G x / (2 - G x * (1 + G x))) ^ τ) ^ (-(lam + 1)) := by
          field_simp [hden2_ne, hdenτ1_ne]
      _ = (2 ^ τ * τ * lam * g x * (2 + G x ^ 2) * G x ^ (τ - 1) /
            (2 - G x * (1 + G x)) ^ (τ + 1)) *
            (1 + (2 * G x / (2 - G x * (1 + G x))) ^ τ) ^ (-(lam + 1)) := by
          have h2pow : (2 : ℝ) ^ (τ - 1) * 2 = 2 ^ τ := by
            conv_lhs => rhs; rw [← Real.rpow_one (2 : ℝ)]
            rw [← Real.rpow_add zero_lt_two]
            ring_nf
          rw [h2pow, hden_pow]
  exact (hderiv_eq ▸ houter).congr_of_eventuallyEq hev

/-- Nonnegativity of `mobxiiPdf` when $g(x) \ge 0$ and $\tau, \lambda > 0$. -/
theorem mobxiiPdf_nonneg {G g : ℝ → ℝ} {x τ lam : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) (hg : 0 ≤ g x) :
    0 ≤ mobxiiPdf G g τ lam x := by
  by_cases hx : 0 < G x ∧ G x < 1
  · rw [mobxiiPdf_of_mem_Ioo hx.1 hx.2]
    have hden : 0 < 2 - G x * (1 + G x) := two_sub_mul_one_add_pos (by linarith [hx.1]) hx.2
    have hw : 0 < 2 * G x / (2 - G x * (1 + G x)) := div_pos (by linarith [hx.1]) hden
    refine mul_nonneg (div_nonneg ?_ (Real.rpow_nonneg hden.le _))
      (Real.rpow_nonneg (by linarith [Real.rpow_nonneg hw.le τ]) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg zero_le_two _) hτ.le) hlam.le) hg) (by nlinarith [hx.1]))
      (Real.rpow_nonneg hx.1.le _)
  · rw [mobxiiPdf_of_not_mem_Ioo hx]

/-- Strict positivity of `mobxiiPdf` on the interior support $0 < G(x) < 1$ when $g(x) > 0$. -/
theorem mobxiiPdf_pos {G g : ℝ → ℝ} {x τ lam : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) (hGx₀ : 0 < G x) (hGx₁ : G x < 1) (hg : 0 < g x) :
    0 < mobxiiPdf G g τ lam x := by
  rw [mobxiiPdf_of_mem_Ioo hGx₀ hGx₁]
  have hden : 0 < 2 - G x * (1 + G x) := two_sub_mul_one_add_pos (by linarith) hGx₁
  have hw : 0 < 2 * G x / (2 - G x * (1 + G x)) := div_pos (by linarith) hden
  refine mul_pos (div_pos ?_ (Real.rpow_pos_of_pos hden _))
    (Real.rpow_pos_of_pos (by linarith [Real.rpow_pos_of_pos hw τ]) _)
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
    (Real.rpow_pos_of_pos zero_lt_two _) hτ) hlam) hg) (by nlinarith))
    (Real.rpow_pos_of_pos hGx₀ _)

/-- Hazard rate ratio identity: on $0 < G(x) < 1$, $h(x) = \frac{f(x)}{1 - F(x)}$. -/
theorem mobxiiPdf_div_one_sub_mobxiiCdf_eq_mobxiiHrf {G g : ℝ → ℝ} {x τ lam : ℝ}
    (hGx₀ : 0 < G x) (hGx₁ : G x < 1) :
    mobxiiPdf G g τ lam x / (1 - mobxiiCdf G τ lam x) = mobxiiHrf G g τ lam x := by
  rw [mobxiiPdf_of_mem_Ioo hGx₀ hGx₁, mobxiiCdf_of_mem_Ioo hGx₀ hGx₁,
    mobxiiHrf_of_mem_Ioo hGx₀ hGx₁]
  have hden : 0 < 2 - G x * (1 + G x) := two_sub_mul_one_add_pos (by linarith) hGx₁
  have hw : 0 < 2 * G x / (2 - G x * (1 + G x)) := div_pos (by linarith) hden
  have hb : 0 < 1 + (2 * G x / (2 - G x * (1 + G x))) ^ τ := by
    linarith [Real.rpow_pos_of_pos hw τ]
  have hsub : 1 - (1 - (1 + (2 * G x / (2 - G x * (1 + G x))) ^ τ) ^ (-lam)) =
      (1 + (2 * G x / (2 - G x * (1 + G x))) ^ τ) ^ (-lam) := by ring
  rw [hsub, mul_div_assoc, ← Real.rpow_sub hb]
  congr 2
  ring

/-- Canonical `ProbabilityTheory.hazardRate` evaluation for `mobxiiMeasure` at any interior
point $0 < G(x) < 1$ where $G$ has derivative $g(x)$. -/
theorem hazardRate_mobxiiMeasure {G g : ℝ → ℝ} (hG : IsCdf G) {τ lam x : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) (hGx₀ : 0 < G x) (hGx₁ : G x < 1)
    (hg : HasDerivAt G (g x) x) :
    hazardRate (mobxiiMeasure hG hτ hlam) x = mobxiiHrf G g τ lam x := by
  have hcdf_eq : cdf (mobxiiMeasure hG hτ hlam) = mobxiiCdf G τ lam :=
    funext (cdf_mobxiiMeasure hG hτ hlam)
  have hd : HasDerivAt (cdf (mobxiiMeasure hG hτ hlam)) (mobxiiPdf G g τ lam x) x := by
    rw [hcdf_eq]
    exact hasDerivAt_mobxiiCdf hGx₀ hGx₁ hg
  have hS_pos : 0 < survivalFun (mobxiiMeasure hG hτ hlam) x := by
    rw [survivalFun_def, cdf_mobxiiMeasure, mobxiiCdf_eq_mobxiiOuterLink]
    linarith [(mobxiiOuterLink_mem_Ioo (τ := τ) hlam hGx₀ hGx₁).2]
  rw [hazardRate_eq_div_of_hasDerivAt hd hS_pos, survivalFun_def, cdf_mobxiiMeasure]
  exact mobxiiPdf_div_one_sub_mobxiiCdf_eq_mobxiiHrf hGx₀ hGx₁

/-- Setting $\lambda = 1$ in `mobxiiCdf` yields the modified odd log-logistic-G CDF `mollCdf`. -/
theorem mobxiiCdf_one_eq_mollCdf (G : ℝ → ℝ) (τ x : ℝ) :
    mobxiiCdf G τ 1 x = mollCdf G τ x := by
  by_cases h0 : G x ≤ 0
  · rw [mobxiiCdf_of_le_zero h0, mollCdf_of_le_zero h0]
  · push Not at h0
    by_cases h1 : 1 ≤ G x
    · rw [mobxiiCdf_of_one_le h1, mollCdf_of_one_le h1]
    · push Not at h1
      rw [mobxiiCdf_of_mem_Ioo h0 h1, mollCdf_of_mem_Ioo h0 h1]
      have hden : 0 < 2 - G x * (1 + G x) := two_sub_mul_one_add_pos (by linarith) h1
      have hnum_pos : 0 < (2 * G x) ^ τ := Real.rpow_pos_of_pos (by linarith) τ
      have hden_pos : 0 < (2 - G x * (1 + G x)) ^ τ := Real.rpow_pos_of_pos hden τ
      rw [Real.rpow_neg_one, Real.div_rpow (by linarith) hden.le]
      field_simp [hden_pos.ne', (add_pos hden_pos hnum_pos).ne']
      ring

/-- Setting $\lambda = 1$ in `mobxiiPdf` yields the modified odd log-logistic-G PDF `mollPdf`. -/
theorem mobxiiPdf_one_eq_mollPdf (G g : ℝ → ℝ) (τ x : ℝ) :
    mobxiiPdf G g τ 1 x = mollPdf G g τ x := by
  by_cases hx : 0 < G x ∧ G x < 1
  · rw [mobxiiPdf_of_mem_Ioo hx.1 hx.2, mollPdf_of_mem_Ioo hx.1 hx.2]
    have hden : 0 < 2 - G x * (1 + G x) := two_sub_mul_one_add_pos (by linarith [hx.1]) hx.2
    have hnum_pos : 0 < (2 * G x) ^ τ := Real.rpow_pos_of_pos (by linarith [hx.1]) τ
    have hden_pos : 0 < (2 - G x * (1 + G x)) ^ τ := Real.rpow_pos_of_pos hden τ
    have hb_pos : 0 < 1 + (2 * G x / (2 - G x * (1 + G x))) ^ τ := by
      have hnonneg : 0 ≤ (2 * G x / (2 - G x * (1 + G x))) ^ τ :=
        Real.rpow_nonneg (div_nonneg (by linarith [hx.1]) hden.le) τ
      linarith
    have hexp : -(1 + 1 : ℝ) = (-2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hb_pos.le, Real.rpow_two,
      Real.div_rpow (by linarith [hx.1]) hden.le]
    have hden_pow : (2 - G x * (1 + G x)) ^ (τ + 1) * (2 - G x * (1 + G x)) ^ (τ - 1) =
        ((2 - G x * (1 + G x)) ^ τ) ^ 2 := by
      rw [← Real.rpow_add hden, ← Real.rpow_natCast ((2 - G x * (1 + G x)) ^ τ) 2,
        ← Real.rpow_mul hden.le]
      congr 1
      ring
    have hdenτ_ne : (2 - G x * (1 + G x)) ^ τ ≠ 0 := hden_pos.ne'
    have hdenτ1_ne : (2 - G x * (1 + G x)) ^ (τ + 1) ≠ 0 :=
      (Real.rpow_pos_of_pos hden _).ne'
    have hsum_ne : (2 * G x) ^ τ + (2 - G x * (1 + G x)) ^ τ ≠ 0 :=
      (add_pos hnum_pos hden_pos).ne'
    calc
      (2 ^ τ * τ * 1 * g x * (2 + G x ^ 2) * G x ^ (τ - 1) /
          (2 - G x * (1 + G x)) ^ (τ + 1)) *
          ((1 + (2 * G x) ^ τ / (2 - G x * (1 + G x)) ^ τ) ^ 2)⁻¹
        = 2 ^ τ * τ * g x * (2 + G x ^ 2) * G x ^ (τ - 1) *
            ((2 - G x * (1 + G x)) ^ τ) ^ 2 /
            ((2 - G x * (1 + G x)) ^ (τ + 1) *
              ((2 * G x) ^ τ + (2 - G x * (1 + G x)) ^ τ) ^ 2) := by
          field_simp [hdenτ_ne, hdenτ1_ne, hsum_ne]
          ring
      _ = 2 ^ τ * τ * g x * (2 + G x ^ 2) * G x ^ (τ - 1) *
            ((2 - G x * (1 + G x)) ^ (τ + 1) * (2 - G x * (1 + G x)) ^ (τ - 1)) /
            ((2 - G x * (1 + G x)) ^ (τ + 1) *
              ((2 * G x) ^ τ + (2 - G x * (1 + G x)) ^ τ) ^ 2) := by
          rw [hden_pow]
      _ = 2 ^ τ * τ * g x * (2 + G x ^ 2) * G x ^ (τ - 1) *
            (2 - G x * (1 + G x)) ^ (τ - 1) /
            ((2 * G x) ^ τ + (2 - G x * (1 + G x)) ^ τ) ^ 2 := by
          field_simp [hdenτ1_ne, hsum_ne]
  · rw [mobxiiPdf_of_not_mem_Ioo hx, mollPdf_of_not_mem_Ioo hx]

end Papers.arxiv_2510_17567
