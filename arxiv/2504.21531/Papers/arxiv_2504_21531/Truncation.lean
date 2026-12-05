module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrabet Becher, Maher Boudabra, Fathi
   Haggui, "A Numerical scheme to approximate the solution of the planar Skorokhod embedding
   problem", arXiv:2504.21531, https://arxiv.org/abs/2504.21531. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2504_21531.QuantileConvergence
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Exponential.Quantile

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Truncation of Unbounded Distributions and the Exponential Example

This module formalizes the symmetric truncation convergence theorem and the truncated exponential
example from Section 1 of Becher, Boudabra, and Haggui (`arXiv:2504.21531`):

* **Proposition 11** (`truncationMap`, `truncatedMeasure`, `cdf_truncatedMeasure_of_lt_zero`,
  `cdf_truncatedMeasure_of_nonneg`, `quantile_truncatedMeasure`,
  `weaklyConvergesTo_truncatedMeasure`, `abs_quantile_truncatedMeasure_le`,
  `tendsto_integral_abs_quantile_sub_truncatedMeasure`,
  `tendsto_integral_abs_quantile_sub_truncatedMeasure_of_memLp`): for any probability measure `μ`
  on `ℝ`, the truncated measures `μ_n = μ.map (fun x ↦ if |x| ≤ n then x else 0)` have closed-form
  CDF and 3-piece quantile function, converge weakly to `μ`, and whenever `μ` has finite first
  moment (in particular, finite `p`-th moment for some `p > 1`), their quantiles `q_n` converge to
  `q` in `L¹(0, 1)`.
* **Example 12** (`truncExpMeasure`, `truncExpMeasure_eq_add`, `cdf_truncExpMeasure`,
  `truncExpQuantile`, `quantile_truncExpMeasure`,
  `tendsto_integral_abs_quantile_sub_truncExpMeasure`): exact measure decomposition
  `μ_n = e^{-n} δ_0 + (expMeasure 1).restrict (Ioc 0 n)`, exact CDF, exact quantile
  `q_n(u) = -log(1 - u + e^{-n}) 1_{e^{-n} < u}`, and `L¹(0, 1)` convergence to
  `(expMeasure 1).quantile`, together with `paperTruncExpQuantile` and
  `unbounded_paperTruncExpQuantile` verifying that omitting the `+ e^{-n}` shift yields an
  unbounded function on `(0, 1)`.

## Main declarations

* `Papers.«arxiv-2504.21531».truncationMap`
* `Papers.«arxiv-2504.21531».truncatedMeasure`
* `Papers.«arxiv-2504.21531».cdf_truncatedMeasure_of_lt_zero`
* `Papers.«arxiv-2504.21531».cdf_truncatedMeasure_of_nonneg`
* `Papers.«arxiv-2504.21531».quantile_truncatedMeasure`
* `Papers.«arxiv-2504.21531».weaklyConvergesTo_truncatedMeasure`
* `Papers.«arxiv-2504.21531».tendsto_integral_abs_quantile_sub_truncatedMeasure`
* `Papers.«arxiv-2504.21531».tendsto_integral_abs_quantile_sub_truncatedMeasure_of_memLp`
* `Papers.«arxiv-2504.21531».truncExpMeasure`
* `Papers.«arxiv-2504.21531».truncExpMeasure_eq_add`
* `Papers.«arxiv-2504.21531».cdf_truncExpMeasure`
* `Papers.«arxiv-2504.21531».quantile_truncExpMeasure`
* `Papers.«arxiv-2504.21531».tendsto_integral_abs_quantile_sub_truncExpMeasure`
* `Papers.«arxiv-2504.21531».unbounded_paperTruncExpQuantile`

## Source correspondence

Corresponds to `NumericalApproach.tex` (`arXiv:2504.21531`,
Section 1):
* Proposition 11 (`truncationMap`, `truncatedMeasure`, `cdf_truncatedMeasure_of_lt_zero`,
  `cdf_truncatedMeasure_of_nonneg`, `quantile_truncatedMeasure`,
  `weaklyConvergesTo_truncatedMeasure`, `tendsto_integral_abs_quantile_sub_truncatedMeasure`,
  `tendsto_integral_abs_quantile_sub_truncatedMeasure_of_memLp`)
* Example 12 (`truncExpMeasure`, `truncExpMeasure_eq_add`, `cdf_truncExpMeasure`,
  `truncExpQuantile`, `quantile_truncExpMeasure`,
  `tendsto_integral_abs_quantile_sub_truncExpMeasure`, `paperTruncExpQuantile`,
  `unbounded_paperTruncExpQuantile`)

## Formalization notes

In Example 12 (`NumericalApproach.tex`, Section 1), the displayed quantile formula
`q_n(u) = -ln(1 - u) 1_{e^{-n} ≤ u}` omits the `+ e^{-n}` shift inside the logarithm required by
the 3-piece formula of Proposition 11; the exact quantile is
`q_n(u) = -ln(1 - u + e^{-n}) 1_{e^{-n} < u}` (`quantile_truncExpMeasure`), whereas the printed
formula is unbounded on `(0, 1)` (`unbounded_paperTruncExpQuantile`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_21531

/-! ### Proposition 11: Symmetric truncation `X_n = X 1_{|X| ≤ n}` -/

/-- The symmetric truncation map `x ↦ x 1_{|x| ≤ n}` on `ℝ`. -/
def truncationMap (n : ℕ) (x : ℝ) : ℝ :=
  if |x| ≤ (n : ℝ) then x else 0

/-- Unfolding lemma for `truncationMap`. -/
lemma truncationMap_def (n : ℕ) (x : ℝ) :
    truncationMap n x = if |x| ≤ (n : ℝ) then x else 0 :=
  rfl

/-- Measurability of `truncationMap n`. -/
lemma measurable_truncationMap (n : ℕ) : Measurable (truncationMap n) :=
  measurable_id.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const

/-- The truncated probability measure `μ_n` corresponding to `X_n = X 1_{|X| ≤ n}`
(`arXiv:2504.21531`, Section 1, Proposition 11). -/
def truncatedMeasure (μ : Measure ℝ) (n : ℕ) : Measure ℝ :=
  μ.map (truncationMap n)

/-- Unfolding lemma for `truncatedMeasure`. -/
lemma truncatedMeasure_def (μ : Measure ℝ) (n : ℕ) :
    truncatedMeasure μ n = μ.map (truncationMap n) :=
  rfl

/-- The truncated measure of a probability measure is a probability measure. -/
instance isProbabilityMeasure_truncatedMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (truncatedMeasure μ n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_truncationMap n).aemeasurable).mpr inferInstance

/-- Closed-form CDF of `truncatedMeasure μ n` for `x < 0` (`arXiv:2504.21531`, Proposition 11). -/
lemma cdf_truncatedMeasure_of_lt_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    {x : ℝ} (hx : x < 0) :
    cdf (truncatedMeasure μ n) x =
      if -(n : ℝ) ≤ x then cdf μ x - μ.real (Iio (-(n : ℝ))) else 0 := by
  rw [cdf_eq_real, truncatedMeasure_def, measureReal_def,
    Measure.map_apply (measurable_truncationMap n) measurableSet_Iic]
  have hpre : truncationMap n ⁻¹' Iic x =
      if -(n : ℝ) ≤ x then Icc (-(n : ℝ)) x else ∅ := by
    ext y
    by_cases hnx : -(n : ℝ) ≤ x
    · simp only [hnx, ↓reduceIte, mem_preimage, truncationMap_def, mem_Iic, mem_Icc, abs_le]
      constructor
      · intro hy
        split_ifs at hy with habs
        · exact ⟨habs.1, hy⟩
        · linarith
      · rintro ⟨h1, h2⟩
        have habs : -(n : ℝ) ≤ y ∧ y ≤ (n : ℝ) := ⟨h1, by linarith⟩
        simp only [habs, and_self, ↓reduceIte]
        exact h2
    · simp only [hnx, ↓reduceIte, mem_preimage, truncationMap_def, mem_Iic,
        mem_empty_iff_false, iff_false, abs_le]
      intro hy
      split_ifs at hy with habs <;> linarith
  rw [hpre]
  split_ifs with hnx
  · have hdecomp : Iic x = Iio (-(n : ℝ)) ∪ Icc (-(n : ℝ)) x :=
      (Iio_union_Icc_eq_Iic (by linarith)).symm
    have hdisj : Disjoint (Iio (-(n : ℝ))) (Icc (-(n : ℝ)) x) := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      linarith [mem_Iio.mp hy1, (mem_Icc.mp hy2).1]
    have hmeas : μ (Iic x) = μ (Iio (-(n : ℝ))) + μ (Icc (-(n : ℝ)) x) := by
      rw [hdecomp, measure_union hdisj measurableSet_Icc]
    have hreal : (μ (Iic x)).toReal =
        (μ (Iio (-(n : ℝ)))).toReal + (μ (Icc (-(n : ℝ)) x)).toReal := by
      rw [hmeas, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    rw [cdf_eq_real, measureReal_def, measureReal_def, hreal]
    ring
  · simp

/-- Closed-form CDF of `truncatedMeasure μ n` for `0 ≤ x` (`arXiv:2504.21531`, Proposition 11). -/
lemma cdf_truncatedMeasure_of_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    cdf (truncatedMeasure μ n) x =
      if x ≤ (n : ℝ) then cdf μ x + μ.real (Ioi (n : ℝ)) else 1 := by
  rw [cdf_eq_real, truncatedMeasure_def, measureReal_def,
    Measure.map_apply (measurable_truncationMap n) measurableSet_Iic]
  split_ifs with hxn
  · have hpre : truncationMap n ⁻¹' Iic x = Iic x ∪ Ioi (n : ℝ) := by
      ext y
      simp only [mem_preimage, truncationMap_def, mem_Iic, mem_union, mem_Ioi, abs_le]
      constructor
      · intro hy
        split_ifs at hy with habs
        · exact Or.inl hy
        · by_cases hyn : (n : ℝ) < y
          · exact Or.inr hyn
          · push Not at hyn
            have hny : y < -(n : ℝ) := by
              by_contra hge
              exact habs ⟨not_lt.mp hge, hyn⟩
            exact Or.inl (by linarith)
      · rintro (hyx | hyn)
        · split_ifs with habs
          · exact hyx
          · exact hx
        · have hnot : ¬ (-(n : ℝ) ≤ y ∧ y ≤ (n : ℝ)) := fun habs ↦ hyn.not_ge habs.2
          simp only [hnot, ↓reduceIte]
          exact hx
    have hdisj : Disjoint (Iic x) (Ioi (n : ℝ)) := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      linarith [mem_Iic.mp hy1, mem_Ioi.mp hy2]
    rw [hpre, measure_union hdisj measurableSet_Ioi,
      ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), cdf_eq_real, measureReal_def,
      measureReal_def]
  · have hpre : truncationMap n ⁻¹' Iic x = univ := by
      ext y
      simp only [mem_preimage, truncationMap_def, mem_Iic, mem_univ, iff_true, abs_le]
      split_ifs with habs
      · linarith [habs.2]
      · exact hx
    rw [hpre, measure_univ, ENNReal.toReal_one]

/-- Exact 3-piece quantile formula for `truncatedMeasure μ n` on `(0, 1)` (`arXiv:2504.21531`,
Proposition 11): setting `a = μ.real (Iio (-n))` and `b = μ.real (Ioi n) = 1 - cdf μ n`,
`q_n(u) = q(u + a)` for `u ≤ μ.real (Iio 0) - a`, `q_n(u) = 0` for
`μ.real (Iio 0) - a < u ≤ cdf μ 0 + b`, and `q_n(u) = q(u - b)` for `cdf μ 0 + b < u`. -/
theorem quantile_truncatedMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (truncatedMeasure μ n).quantile u =
      if u ≤ μ.real (Iio 0) - μ.real (Iio (-(n : ℝ))) then
        μ.quantile (u + μ.real (Iio (-(n : ℝ))))
      else if u ≤ cdf μ 0 + μ.real (Ioi (n : ℝ)) then
        0
      else
        μ.quantile (u - μ.real (Ioi (n : ℝ))) := by
  set a : ℝ := μ.real (Iio (-(n : ℝ)))
  set b : ℝ := μ.real (Ioi (n : ℝ))
  have ha0 : 0 ≤ a := measureReal_nonneg
  have hb0 : 0 ≤ b := measureReal_nonneg
  split_ifs with h1 h2
  · refine Measure.quantile_eq_of_le_cdf_iff (truncatedMeasure μ n) μ fun x ↦ ?_
    rcases lt_or_ge x 0 with hx | hx
    · rw [cdf_truncatedMeasure_of_lt_zero μ n hx]
      split_ifs with hnx
      · constructor <;> intro h <;> linarith
      · push Not at hnx
        have hle : cdf μ x ≤ a := by
          rw [cdf_eq_real]
          exact measureReal_mono (Iic_subset_Iio.mpr hnx)
        constructor <;> intro h <;> linarith [hu.1]
    · rw [cdf_truncatedMeasure_of_nonneg μ n hx]
      have hle : μ.real (Iio 0) ≤ cdf μ x := by
        rw [cdf_eq_real]
        exact measureReal_mono (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr hx))
      split_ifs <;> constructor <;> intro _ <;> linarith [hu.2]
  · push Not at h1
    refine le_antisymm ?_ ?_
    · rw [Measure.quantile_le_iff _ hu.1 hu.2, cdf_truncatedMeasure_of_nonneg μ n le_rfl]
      simp only [Nat.cast_nonneg, ↓reduceIte]
      exact h2
    · by_contra hlt
      push Not at hlt
      have hle := (truncatedMeasure μ n).le_cdf_quantile hu.2
      rw [cdf_truncatedMeasure_of_lt_zero μ n hlt] at hle
      split_ifs at hle with hnx
      · have hmono : cdf μ ((truncatedMeasure μ n).quantile u) ≤ μ.real (Iio 0) := by
          rw [cdf_eq_real]
          exact measureReal_mono (Iic_subset_Iio.mpr hlt)
        linarith
      · linarith [hu.1]
  · push Not at h2
    refine Measure.quantile_eq_of_le_cdf_iff (truncatedMeasure μ n) μ fun x ↦ ?_
    rcases lt_or_ge x 0 with hx | hx
    · rw [cdf_truncatedMeasure_of_lt_zero μ n hx]
      have hle0 : cdf μ x ≤ cdf μ 0 := monotone_cdf μ hx.le
      split_ifs <;> constructor <;> intro h <;> linarith [hu.1]
    · rw [cdf_truncatedMeasure_of_nonneg μ n hx]
      split_ifs with hxn
      · constructor <;> intro h <;> linarith
      · push Not at hxn
        have hb_eq : b = 1 - cdf μ (n : ℝ) := Measure.measureReal_Ioi_eq_one_sub_cdf μ (n : ℝ)
        have hmono : cdf μ (n : ℝ) ≤ cdf μ x := monotone_cdf μ hxn.le
        constructor <;> intro _ <;> linarith [hu.2]

/-- **Proposition 11 (weak convergence)** (`arXiv:2504.21531`, Section 1): for any probability
measure `μ` on `ℝ`, the truncated measures `μ_n` converge weakly to `μ`. -/
theorem weaklyConvergesTo_truncatedMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    WeaklyConvergesTo (truncatedMeasure μ) μ := by
  intro x _
  obtain ⟨N, hN⟩ := exists_nat_gt |x|
  rcases lt_or_ge x 0 with hx | hx
  · have hnx : ∀ n ≥ N, -(n : ℝ) ≤ x := by
      intro n hn
      have hn' : |x| < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
      linarith [(abs_lt.mp hn').1]
    have htail : Tendsto (fun n : ℕ ↦ μ.real (Iio (-(n : ℝ)))) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun n : ℕ ↦ cdf μ (-(n : ℝ))) atTop (𝓝 0) :=
        (tendsto_cdf_atBot μ).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcomp
        (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
      rw [cdf_eq_real]
      exact measureReal_mono Iio_subset_Iic_self
    have hlim : Tendsto (fun n : ℕ ↦ cdf μ x - μ.real (Iio (-(n : ℝ)))) atTop (𝓝 (cdf μ x)) := by
      simpa using tendsto_const_nhds.sub htail
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [cdf_truncatedMeasure_of_lt_zero μ n hx]
    simp only [hnx n hn, ↓reduceIte]
  · have hxn : ∀ n ≥ N, x ≤ (n : ℝ) := by
      intro n hn
      have hn' : |x| < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
      linarith [(abs_lt.mp hn').2]
    have htail : Tendsto (fun n : ℕ ↦ μ.real (Ioi (n : ℝ))) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - cdf μ (n : ℝ)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_cdf_atTop μ).comp tendsto_natCast_atTop_atTop)
      refine hlim.congr fun n ↦ ?_
      exact (Measure.measureReal_Ioi_eq_one_sub_cdf μ (n : ℝ)).symm
    have hlim : Tendsto (fun n : ℕ ↦ cdf μ x + μ.real (Ioi (n : ℝ))) atTop (𝓝 (cdf μ x)) := by
      simpa using tendsto_const_nhds.add htail
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [cdf_truncatedMeasure_of_nonneg μ n hx]
    simp only [hxn n hn, ↓reduceIte]

/-- Every truncated quantile satisfies `|q_n(u)| ≤ |q(u)|` pointwise on `(0, 1)`. -/
lemma abs_quantile_truncatedMeasure_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    |(truncatedMeasure μ n).quantile u| ≤ |μ.quantile u| := by
  set q := μ.quantile u
  set qn := (truncatedMeasure μ n).quantile u
  rcases le_or_gt 0 q with hq | hq
  · have hcdf : cdf μ q ≤ cdf (truncatedMeasure μ n) q := by
      rw [cdf_truncatedMeasure_of_nonneg μ n hq]
      split_ifs
      · linarith [measureReal_nonneg (μ := μ) (s := Ioi (n : ℝ))]
      · exact cdf_le_one μ q
    have hupper : qn ≤ q :=
      (Measure.quantile_le_iff _ hu.1 hu.2).mpr ((μ.le_cdf_quantile hu.2).trans hcdf)
    have hlower : 0 ≤ qn := by
      by_contra hlt
      push Not at hlt
      have hle := (truncatedMeasure μ n).le_cdf_quantile hu.2
      rw [cdf_truncatedMeasure_of_lt_zero μ n hlt] at hle
      split_ifs at hle with hnx
      · have hlt_u : cdf μ qn < u :=
          (Measure.lt_quantile_iff μ hu.1 hu.2).mp (hlt.trans_le hq)
        linarith [measureReal_nonneg (μ := μ) (s := Iio (-(n : ℝ)))]
      · linarith [hu.1]
    rw [abs_of_nonneg hlower, abs_of_nonneg hq]
    exact hupper
  · have hlower : q ≤ qn := by
      by_contra hlt
      push Not at hlt
      have hle := (truncatedMeasure μ n).le_cdf_quantile hu.2
      rw [cdf_truncatedMeasure_of_lt_zero μ n (hlt.trans hq)] at hle
      split_ifs at hle with hnx
      · have hlt_u : cdf μ qn < u := (Measure.lt_quantile_iff μ hu.1 hu.2).mp hlt
        linarith [measureReal_nonneg (μ := μ) (s := Iio (-(n : ℝ)))]
      · linarith [hu.1]
    have hupper : qn ≤ 0 := by
      rw [Measure.quantile_le_iff _ hu.1 hu.2, cdf_truncatedMeasure_of_nonneg μ n le_rfl]
      simp only [Nat.cast_nonneg, ↓reduceIte]
      have h1 : u ≤ cdf μ q := μ.le_cdf_quantile hu.2
      have h2 : cdf μ q ≤ cdf μ 0 := monotone_cdf μ hq.le
      linarith [measureReal_nonneg (μ := μ) (s := Ioi (n : ℝ))]
    rw [abs_of_nonpos hupper, abs_of_neg hq]
    linarith

/-- **Proposition 11 (`L¹` quantile convergence)** (`arXiv:2504.21531`, Section 1): whenever `μ`
has an integrable quantile function on `(0, 1)`, the truncated quantiles `q_n` converge to `q` in
`L¹(0, 1)`. -/
theorem tendsto_integral_abs_quantile_sub_truncatedMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hq : IntegrableOn μ.quantile (Ioo (0 : ℝ) 1)) :
    Tendsto (fun n ↦ ∫ u in Ioo (0 : ℝ) 1, |(truncatedMeasure μ n).quantile u - μ.quantile u|)
      atTop (𝓝 0) := by
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hae := tendsto_quantile_ae_of_weaklyConvergesTo (truncatedMeasure μ) μ
    (weaklyConvergesTo_truncatedMeasure μ)
  have hmeas : ∀ n : ℕ,
      AEStronglyMeasurable (fun u ↦ |(truncatedMeasure μ n).quantile u - μ.quantile u|) ν :=
    fun n ↦ ((Measure.measurable_quantile (truncatedMeasure μ n)).sub
      (Measure.measurable_quantile μ)).norm.aestronglyMeasurable
  have hdom : ∀ n : ℕ, ∀ᵐ u ∂ν,
      ‖|(truncatedMeasure μ n).quantile u - μ.quantile u|‖ ≤ 2 * |μ.quantile u| := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := abs_sub ((truncatedMeasure μ n).quantile u) (μ.quantile u)
    have h2 := abs_quantile_truncatedMeasure_le μ n hu
    linarith
  have hbound : Integrable (fun u ↦ 2 * |μ.quantile u|) ν := hq.abs.const_mul 2
  have hae_lim : ∀ᵐ u ∂ν,
      Tendsto (fun n ↦ |(truncatedMeasure μ n).quantile u - μ.quantile u|) atTop (𝓝 0) := by
    filter_upwards [hae] with u hu
    have hsub : Tendsto (fun n ↦ (truncatedMeasure μ n).quantile u - μ.quantile u)
        atTop (𝓝 (μ.quantile u - μ.quantile u)) := hu.sub tendsto_const_nhds
    rw [sub_self] at hsub
    simpa [abs_zero] using hsub.abs
  simpa using tendsto_integral_of_dominated_convergence (fun u ↦ 2 * |μ.quantile u|)
    hmeas hbound hdom hae_lim

/-- **Proposition 11 (`L^p` moment form)** (`arXiv:2504.21531`, Section 1): if `μ` is a probability
measure with finite `p`-th moment for some `p > 1`, then `q_n → q` in `L¹(0, 1)`. -/
theorem tendsto_integral_abs_quantile_sub_truncatedMeasure_of_memLp
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 < p)
    (hmem : MemLp id (ENNReal.ofReal p) μ) :
    Tendsto (fun n ↦ ∫ u in Ioo (0 : ℝ) 1, |(truncatedMeasure μ n).quantile u - μ.quantile u|)
      atTop (𝓝 0) := by
  have hint_id : Integrable id μ :=
    hmem.integrable (ENNReal.one_le_ofReal.mpr hp.le)
  have hq : IntegrableOn μ.quantile (Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff μ).mpr hint_id
  exact tendsto_integral_abs_quantile_sub_truncatedMeasure μ hq

/-! ### Example 12: Truncated unit exponential law and quantile erratum -/

/-- The truncated unit exponential probability measure `μ_n` from Example 12 of `arXiv:2504.21531`.
-/
def truncExpMeasure (n : ℕ) : Measure ℝ :=
  truncatedMeasure (expMeasure 1) n

/-- Unfolding lemma for `truncExpMeasure`. -/
lemma truncExpMeasure_def (n : ℕ) :
    truncExpMeasure n = truncatedMeasure (expMeasure 1) n :=
  rfl

/-- `truncExpMeasure n` is a probability measure. -/
instance isProbabilityMeasure_truncExpMeasure (n : ℕ) :
    IsProbabilityMeasure (truncExpMeasure n) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact isProbabilityMeasure_truncatedMeasure (expMeasure 1) n

private lemma expMeasure_one_Iic_zero : expMeasure 1 (Iic (0 : ℝ)) = 0 := by
  have hae : ∀ᵐ x ∂(expMeasure 1), 0 < x := ae_pos_expMeasure 1
  rw [ae_iff] at hae
  have hset : Iic (0 : ℝ) = {x : ℝ | ¬ 0 < x} := by
    ext x
    simp
  rw [hset]
  exact hae

/-- Exact measure decomposition of `truncExpMeasure n` (`arXiv:2504.21531`, Example 12):
`μ_n = e^{-n} δ_0 + (expMeasure 1).restrict (Ioc 0 n)`. -/
theorem truncExpMeasure_eq_add (n : ℕ) :
    truncExpMeasure n =
      ENNReal.ofReal (Real.exp (-(n : ℝ))) • Measure.dirac 0 +
        (expMeasure 1).restrict (Ioc 0 (n : ℝ)) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [truncExpMeasure_def, truncatedMeasure_def,
    Measure.map_apply (measurable_truncationMap n) hs,
    add_apply, smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  have hsplit_univ : truncationMap n ⁻¹' s =
      (truncationMap n ⁻¹' s ∩ Iic 0) ∪
        ((truncationMap n ⁻¹' s ∩ Ioc 0 (n : ℝ)) ∪ (truncationMap n ⁻¹' s ∩ Ioi (n : ℝ))) := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ioc, mem_Ioi]
    constructor
    · intro hx
      rcases le_or_gt x 0 with h0 | h0
      · exact Or.inl ⟨hx, h0⟩
      · rcases le_or_gt x (n : ℝ) with hn | hn
        · exact Or.inr (Or.inl ⟨hx, h0, hn⟩)
        · exact Or.inr (Or.inr ⟨hx, hn⟩)
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hmeas_pre : MeasurableSet (truncationMap n ⁻¹' s) := measurable_truncationMap n hs
  have hdisj1 : Disjoint (truncationMap n ⁻¹' s ∩ Iic 0)
      ((truncationMap n ⁻¹' s ∩ Ioc 0 (n : ℝ)) ∪ (truncationMap n ⁻¹' s ∩ Ioi (n : ℝ))) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hx0⟩ (⟨_, hx1, _⟩ | ⟨_, hxn⟩)
    · linarith [mem_Iic.mp hx0]
    · linarith [mem_Iic.mp hx0, mem_Ioi.mp hxn, Nat.cast_nonneg (α := ℝ) n]
  have hdisj2 : Disjoint (truncationMap n ⁻¹' s ∩ Ioc 0 (n : ℝ))
      (truncationMap n ⁻¹' s ∩ Ioi (n : ℝ)) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, _, hx1⟩ ⟨_, hx2⟩
    linarith [mem_Ioi.mp hx2]
  have hnull : expMeasure 1 (truncationMap n ⁻¹' s ∩ Iic 0) = 0 :=
    measure_mono_null inter_subset_right expMeasure_one_Iic_zero
  have hmid : truncationMap n ⁻¹' s ∩ Ioc 0 (n : ℝ) = s ∩ Ioc 0 (n : ℝ) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, truncationMap_def]
    refine and_congr_left fun hx ↦ ?_
    have habs : |x| ≤ (n : ℝ) := by rw [abs_of_pos hx.1]; exact hx.2
    simp only [habs, ↓reduceIte]
  rw [hsplit_univ, measure_union hdisj1
      ((hmeas_pre.inter measurableSet_Ioc).union (hmeas_pre.inter measurableSet_Ioi)),
    measure_union hdisj2 (hmeas_pre.inter measurableSet_Ioi), hnull, zero_add, hmid, add_comm]
  congr 1
  rw [Measure.dirac_apply' _ hs]
  by_cases h0s : 0 ∈ s
  · have htail : truncationMap n ⁻¹' s ∩ Ioi (n : ℝ) = Ioi (n : ℝ) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, truncationMap_def, and_iff_right_iff_imp]
      intro hxn
      have hnot : ¬ |x| ≤ (n : ℝ) := by
        rw [abs_of_pos ((Nat.cast_nonneg n).trans_lt hxn)]
        exact not_le.mpr hxn
      simp only [hnot, ↓reduceIte]
      exact h0s
    rw [htail, indicator_of_mem h0s, Pi.one_apply, mul_one,
      measure_Ioi_expMeasure zero_lt_one (n : ℝ)]
    simp [Nat.cast_nonneg]
  · have htail : truncationMap n ⁻¹' s ∩ Ioi (n : ℝ) = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, truncationMap_def,
        mem_empty_iff_false, iff_false, not_and]
      intro hx hxn
      have hnot : ¬ |x| ≤ (n : ℝ) := by
        rw [abs_of_pos ((Nat.cast_nonneg n).trans_lt hxn)]
        exact not_le.mpr hxn
      simp only [hnot, ↓reduceIte] at hx
      exact h0s hx
    rw [htail, measure_empty, indicator_of_notMem h0s, mul_zero]

/-- Exact CDF of the truncated unit exponential measure `μ_n` (`arXiv:2504.21531`, Example 12). -/
theorem cdf_truncExpMeasure (n : ℕ) (x : ℝ) :
    cdf (truncExpMeasure n) x =
      if x < 0 then 0 else if x < (n : ℝ) then 1 - Real.exp (-x) + Real.exp (-(n : ℝ)) else 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [truncExpMeasure_def]
  rcases lt_or_ge x 0 with hx | hx
  · simp only [hx, ↓reduceIte]
    rw [cdf_truncatedMeasure_of_lt_zero (expMeasure 1) n hx]
    split_ifs with hnx
    · rw [cdf_expMeasure_eq zero_lt_one x]
      have hnot : ¬ (0 : ℝ) ≤ x := not_le.mpr hx
      simp only [hnot, ↓reduceIte, zero_sub]
      have hnull : expMeasure 1 (Iio (-(n : ℝ))) = 0 :=
        measure_mono_null
          (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))))
          expMeasure_one_Iic_zero
      simp [measureReal_def, hnull]
    · rfl
  · have hnot : ¬ x < 0 := not_lt.mpr hx
    simp only [hnot, ↓reduceIte]
    rw [cdf_truncatedMeasure_of_nonneg (expMeasure 1) n hx]
    rcases lt_or_ge x (n : ℝ) with hxn | hxn
    · simp only [hxn, hxn.le, ↓reduceIte, cdf_expMeasure_eq zero_lt_one x, hx,
        measureReal_Ioi_expMeasure zero_lt_one (n : ℝ), Nat.cast_nonneg, one_mul]
    · have hnot' : ¬ x < (n : ℝ) := not_lt.mpr hxn
      simp only [hnot', ↓reduceIte]
      rcases eq_or_lt_of_le hxn with rfl | hgt
      · simp only [le_rfl, ↓reduceIte, cdf_expMeasure_eq zero_lt_one (n : ℝ), Nat.cast_nonneg,
          measureReal_Ioi_expMeasure zero_lt_one (n : ℝ), one_mul]
        ring
      · have hnot'' : ¬ x ≤ (n : ℝ) := not_le.mpr hgt
        simp only [hnot'', ↓reduceIte]

/-- Exact quantile function of the truncated unit exponential measure `μ_n`
(`arXiv:2504.21531`, Example 12): `q_n(u) = 0` for `u ≤ e^{-n}` and
`-log(1 - u + e^{-n})` for `e^{-n} < u < 1`. -/
def truncExpQuantile (n : ℕ) (u : ℝ) : ℝ :=
  if u ≤ Real.exp (-(n : ℝ)) then 0 else -Real.log (1 - u + Real.exp (-(n : ℝ)))

/-- Unfolding lemma for `truncExpQuantile`. -/
lemma truncExpQuantile_def (n : ℕ) (u : ℝ) :
    truncExpQuantile n u =
      if u ≤ Real.exp (-(n : ℝ)) then 0 else -Real.log (1 - u + Real.exp (-(n : ℝ))) :=
  rfl

/-- Exact quantile evaluation for `truncExpMeasure n` on `(0, 1)`, derived from
`quantile_truncatedMeasure` (`arXiv:2504.21531`, Example 12). -/
theorem quantile_truncExpMeasure (n : ℕ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (truncExpMeasure n).quantile u = truncExpQuantile n u := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [truncExpMeasure_def, quantile_truncatedMeasure (expMeasure 1) n hu, truncExpQuantile_def]
  have hIio0 : (expMeasure 1).real (Iio (0 : ℝ)) = 0 := by
    rw [measureReal_def, measure_mono_null Iio_subset_Iic_self expMeasure_one_Iic_zero]
    simp
  have hIion : (expMeasure 1).real (Iio (-(n : ℝ))) = 0 := by
    rw [measureReal_def,
      measure_mono_null
        (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))))
        expMeasure_one_Iic_zero]
    simp
  have hcdf0 : cdf (expMeasure 1) 0 = 0 := by
    simp [cdf_expMeasure_eq zero_lt_one]
  have hIoin : (expMeasure 1).real (Ioi (n : ℝ)) = Real.exp (-(n : ℝ)) := by
    simp [measureReal_Ioi_expMeasure zero_lt_one (n : ℝ), Nat.cast_nonneg]
  rw [hIio0, hIion, hcdf0, hIoin, sub_zero, zero_add]
  have hnot0 : ¬ u ≤ 0 := not_le.mpr hu.1
  simp only [hnot0, ↓reduceIte]
  split_ifs with hun
  · rfl
  · push Not at hun
    have hmem : u - Real.exp (-(n : ℝ)) ∈ Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.mpr hun, by linarith [hu.2, Real.exp_pos (-(n : ℝ))]⟩
    rw [quantile_expMeasure zero_lt_one hmem, div_one]
    congr 2
    ring

/-- `L¹(0, 1)` convergence of the truncated exponential quantiles to `(expMeasure 1).quantile`
(`arXiv:2504.21531`, Example 12). -/
theorem tendsto_integral_abs_quantile_sub_truncExpMeasure :
    Tendsto (fun n ↦ ∫ u in Ioo (0 : ℝ) 1,
        |(truncExpMeasure n).quantile u - (expMeasure 1).quantile u|)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact tendsto_integral_abs_quantile_sub_truncatedMeasure_of_memLp (expMeasure 1) (p := 2)
    one_lt_two (by simpa using memLp_id_expMeasure zero_lt_one)

/-- The quantile formula printed in Example 12 of `arXiv:2504.21531`, which omits the `+ e^{-n}`
shift inside `-ln(1 - u + e^{-n})`. -/
def paperTruncExpQuantile (n : ℕ) (u : ℝ) : ℝ :=
  if Real.exp (-(n : ℝ)) ≤ u then -Real.log (1 - u) else 0

/-- Unfolding lemma for `paperTruncExpQuantile`. -/
lemma paperTruncExpQuantile_def (n : ℕ) (u : ℝ) :
    paperTruncExpQuantile n u = if Real.exp (-(n : ℝ)) ≤ u then -Real.log (1 - u) else 0 :=
  rfl

/-- Erratum verification for Example 12: for every `n ≥ 1`, `paperTruncExpQuantile n` is unbounded
above on `(0, 1)` as `u → 1⁻`, whereas `truncExpMeasure n` is supported on `[0, n]`. -/
theorem unbounded_paperTruncExpQuantile {n : ℕ} (hn : 1 ≤ n) (M : ℝ) :
    ∃ u ∈ Ioo (0 : ℝ) 1, M < paperTruncExpQuantile n u := by
  have hexp1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let δ : ℝ := min (Real.exp (-(max M 1 + 1))) ((1 - Real.exp (-1 : ℝ)) / 2)
  have hδ0 : 0 < δ := lt_min (Real.exp_pos _) (by linarith)
  have hδhalf : δ ≤ (1 - Real.exp (-1 : ℝ)) / 2 := min_le_right _ _
  have hδ1 : δ < 1 := by linarith [Real.exp_pos (-1 : ℝ)]
  have hexpn : Real.exp (-(n : ℝ)) ≤ Real.exp (-1 : ℝ) := by
    apply Real.exp_le_exp.mpr
    have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hcond : Real.exp (-(n : ℝ)) ≤ 1 - δ := by linarith [Real.exp_pos (-1 : ℝ)]
  refine ⟨1 - δ, ⟨by linarith, by linarith⟩, ?_⟩
  rw [paperTruncExpQuantile_def]
  simp only [hcond, ↓reduceIte, sub_sub_cancel]
  have hlog_le : Real.log δ ≤ -(max M 1 + 1) := by
    have h1 := Real.log_le_log hδ0
      (min_le_left (Real.exp (-(max M 1 + 1))) ((1 - Real.exp (-1 : ℝ)) / 2))
    rwa [Real.log_exp] at h1
  linarith [le_max_left M 1]

end Papers.arxiv_2504_21531
