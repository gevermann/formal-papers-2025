module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan R. Pearse, Howard Bondell,
   "Power-divergence copulas: A new class of Archimedean copulas, with an insurance
   application", arXiv:2510.06177 (v1), https://arxiv.org/abs/2510.06177. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06177.ConditionalKernel
public import Papers.arxiv_2510_06177.OrderLimits
public import PaperLib.Statistics.Dependence.Copula.Basic
public import PaperLib.Probability.Copula.Measure
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Kendall Function, Absolute Continuity, and Lebesgue Decomposition of PD Copulas

This module formalizes Section 3.4 of Pearse and Bondell (arXiv:2510.06177v1), establishing:

1. **Kendall function** `pdKendallFun` (Equation (11)): closed-form expression across all
   $\lambda \in \mathbb{R}$, representation $K_\lambda(s) = s - \phi_\lambda(s) / \phi_\lambda'(s)$
   on $(0, 1)$, range bounds $K_\lambda(s) \in (s, 1)$, and right/left boundary limits at $0^+$ and
   $1^-$.
2. **Sublevel C-measure identity**: the `(pdCopula lam).measure`-probability of the sublevel set
   $\{(u_1, u_2) \in \mathbb{R}^2 \mid C_\lambda(u_1, u_2) \le s\}$ equals `pdKendallFun lam s` for
   all $s \in [0, 1]$, yielding `IsUnitCdf (pdKendallFun lam)` and the zero-set C-measure
   $\lambda / (\lambda + 1)$ for $\lambda > 0$.
3. **Theorem 3.2 (`thm_absolutely_continuous`) and Lebesgue decomposition**: exact decomposition
   `(pdCopula lam).measure = pdACMeasure lam + pdSingularMeasure lam` into the density measure
   `pdACMeasure lam` of `pdCopulaDensity lam` and the singular measure `pdSingularMeasure lam`
   supported on `pdZeroCurve lam`. For $\lambda \le 0$, `(pdCopula lam).measure ≪ volume` with
   density `pdCopulaDensity lam` integrating to $1$; for $\lambda > 0$, `(pdCopula lam).measure` is
   not absolutely continuous, its singular part with respect to `volume` is supported on
   `pdZeroCurve lam` with total mass $\lambda / (\lambda + 1) \in (0, 1)$, and `pdCopulaDensity lam`
   integrates to $1 / (\lambda + 1)$.

## Main declarations

* `Papers.arxiv_2510_06177.pdKendallFun`, `Papers.arxiv_2510_06177.pdKendallFun_eq_sub_div`,
  `Papers.arxiv_2510_06177.tendsto_pdKendallFun_nhdsGT_zero`,
  `Papers.arxiv_2510_06177.tendsto_pdKendallFun_nhdsLT_one`,
  `Papers.arxiv_2510_06177.isUnitCdf_pdKendallFun`:
  Kendall function of `pdCopula lam`, generator-ratio form, boundary limits, and CDF property.
* `Papers.arxiv_2510_06177.measureReal_cdf_le_eq_pdKendallFun`,
  `Papers.arxiv_2510_06177.measureReal_cdf_eq_zero`:
  sublevel C-measure identity and zero-set C-measure evaluation.
* `Papers.arxiv_2510_06177.pdACMeasure`, `Papers.arxiv_2510_06177.pdZeroCurveY`,
  `Papers.arxiv_2510_06177.pdSingularMeasure`,
  `Papers.arxiv_2510_06177.pdCopula_measure_eq_add`,
  `Papers.arxiv_2510_06177.pdCopula_measure_absolutelyContinuous`,
  `Papers.arxiv_2510_06177.pdCopula_measure_singularPart`,
  `Papers.arxiv_2510_06177.withDensity_pdCopula_measure_rnDeriv`,
  `Papers.arxiv_2510_06177.integral_pdCopulaDensity_pos`,
  `Papers.arxiv_2510_06177.thm_absolutely_continuous`:
  explicit Lebesgue decomposition, Theorem 3.2, and density normalization integrals.

## Source correspondence

* Section 3.4 (`\label{sec:pd_copula_density}`, Equation (11), `\label{thm:absolutely_continuous}`)
  in `PearseBondell_ArchCopula_Arxiv.tex` (`arXiv:2510.06177v1`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2510_06177

/-! ### 1. Kendall Function `pdKendallFun` and Boundary Limits (Equation (11)) -/

/-- The Kendall distribution function $K_\lambda(s)$ of the bivariate power-divergence copula
$C_\lambda$, extended to $\mathbb{R}$ by $0$ on $(-\infty, 0)$, $1$ on $[1, \infty)$, and its
right-hand limit $\max(\lambda / (\lambda + 1), 0)$ at $0$. -/
def pdKendallFun (lam s : ℝ) : ℝ :=
  if s < 0 then 0
  else if 1 ≤ s then 1
  else if s = 0 then (if 0 < lam then lam / (lam + 1) else 0)
  else if lam = 0 then (s - 1) / Real.log s
  else if lam = -1 then s * Real.log s / (s - 1)
  else (lam / (lam + 1)) * ((s ^ (lam + 1) - 1) / (s ^ lam - 1))

/-- Definitional unfolding of `pdKendallFun`. -/
theorem pdKendallFun_def (lam s : ℝ) :
    pdKendallFun lam s =
      if s < 0 then 0 else if 1 ≤ s then 1
      else if s = 0 then (if 0 < lam then lam / (lam + 1) else 0)
      else if lam = 0 then (s - 1) / Real.log s
      else if lam = -1 then s * Real.log s / (s - 1)
      else (lam / (lam + 1)) * ((s ^ (lam + 1) - 1) / (s ^ lam - 1)) := (rfl)

/-- Value of `pdKendallFun` for $s < 0$. -/
theorem pdKendallFun_of_neg {lam s : ℝ} (hs : s < 0) : pdKendallFun lam s = 0 := by
  simp [pdKendallFun_def, hs]

/-- Value of `pdKendallFun` for $1 \le s$. -/
theorem pdKendallFun_of_one_le {lam s : ℝ} (hs : 1 ≤ s) : pdKendallFun lam s = 1 := by
  simp [pdKendallFun_def, not_lt.mpr (zero_le_one.trans hs), hs]

/-- Right-continuous value of `pdKendallFun` at $s = 0$. -/
theorem pdKendallFun_zero_arg (lam : ℝ) :
    pdKendallFun lam 0 = if 0 < lam then lam / (lam + 1) else 0 := by
  simp [pdKendallFun_def]

/-- Evaluation of `pdKendallFun` on $(0, 1)$ when $\lambda = 0$. -/
theorem pdKendallFun_zero_param {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    pdKendallFun 0 s = (s - 1) / Real.log s := by
  simp [pdKendallFun_def, not_lt.mpr hs.1.le, not_le.mpr hs.2, hs.1.ne']

/-- Evaluation of `pdKendallFun` on $(0, 1)$ when $\lambda = -1$. -/
theorem pdKendallFun_neg_one_param {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    pdKendallFun (-1) s = s * Real.log s / (s - 1) := by
  simp [pdKendallFun_def, not_lt.mpr hs.1.le, not_le.mpr hs.2, hs.1.ne']

/-- Evaluation of `pdKendallFun` on $(0, 1)$ when $\lambda \notin \{-1, 0\}$. -/
theorem pdKendallFun_of_ne {lam s : ℝ} (h0 : lam ≠ 0) (h1 : lam ≠ -1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    pdKendallFun lam s = (lam / (lam + 1)) * ((s ^ (lam + 1) - 1) / (s ^ lam - 1)) := by
  simp [pdKendallFun_def, not_lt.mpr hs.1.le, not_le.mpr hs.2, hs.1.ne', h0, h1]

/-- Generator-ratio identity $K_\lambda(s) = s - \phi_\lambda(s) / \phi_\lambda'(s)$ for all
$\lambda \in \mathbb{R}$ and $s \in (0, 1)$. -/
theorem pdKendallFun_eq_sub_div (lam : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    pdKendallFun lam s = s - pdGen lam s / pdGenDeriv lam s := by
  have hds_ne : pdGenDeriv lam s ≠ 0 := (pdGenDeriv_neg_of_mem_Ioo lam hs).ne
  by_cases h0 : lam = 0
  · subst h0; rw [pdKendallFun_zero_param hs, pdGen_zero_param, pdGenDeriv_zero_param]
    rw [pdGenDeriv_zero_param] at hds_ne; field_simp [hds_ne]; ring
  · by_cases h1 : lam = -1
    · subst h1; rw [pdKendallFun_neg_one_param hs, pdGen_neg_one_param, pdGenDeriv_neg_one_param]
      rw [pdGenDeriv_neg_one_param] at hds_ne
      field_simp [hs.1.ne', sub_ne_zero.mpr hs.2.ne, hds_ne]; ring
    · rw [pdKendallFun_of_ne h0 h1 hs, pdGen_of_ne h0 h1, pdGenDeriv_of_ne h0 h1]
      rw [pdGenDeriv_of_ne h0 h1] at hds_ne
      have h1' : lam + 1 ≠ 0 := fun h ↦ h1 (eq_neg_of_add_eq_zero_left h)
      have hpow_ne : s ^ lam - 1 ≠ 0 := fun h ↦ hds_ne (by simp [h])
      rw [Real.rpow_add hs.1, Real.rpow_one]; field_simp [h0, h1', hpow_ne]; ring

/-- Strict interior inclusion `pdKendallFun lam s ∈ Set.Ioo s 1` for $s \in (0, 1)$. -/
theorem pdKendallFun_mem_Ioo_of_mem_Ioo (lam : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    pdKendallFun lam s ∈ Set.Ioo s 1 := by
  rw [pdKendallFun_eq_sub_div lam hs]
  have hgen_pos : 0 < pdGen lam s := pdGen_pos_of_mem_Ioo hs
  have hds_neg : pdGenDeriv lam s < 0 := pdGenDeriv_neg_of_mem_Ioo lam hs
  have hdiv_neg : pdGen lam s / pdGenDeriv lam s < 0 := div_neg_of_pos_of_neg hgen_pos hds_neg
  refine ⟨by linarith, ?_⟩
  have hcont : ContinuousOn (pdGen lam) (Set.Icc s 1) :=
    fun x hx ↦ (hasDerivAt_pdGen lam (hs.1.trans_le hx.1)).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo s 1, HasDerivAt (pdGen lam) (pdGenDeriv lam x) x :=
    fun x hx ↦ hasDerivAt_pdGen lam (hs.1.trans hx.1)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (pdGen lam) (pdGenDeriv lam)
    hs.2 hcont hderiv
  rw [pdGen_one] at hξ_eq
  have hmono : pdGenDeriv lam s < pdGenDeriv lam ξ :=
    strictMonoOn_pdGenDeriv_Ioi lam hs.1 (hs.1.trans hξ_mem.1) hξ_mem.1
  have hs_sub_pos : 0 < 1 - s := sub_pos.mpr hs.2
  have hmul : (s - 1) * pdGenDeriv lam s > pdGen lam s := by
    calc (s - 1) * pdGenDeriv lam s = -((1 - s) * pdGenDeriv lam s) := by ring
      _ > -((1 - s) * pdGenDeriv lam ξ) := neg_lt_neg (mul_lt_mul_of_pos_left hmono hs_sub_pos)
      _ = -((1 - s) * ((0 - pdGen lam s) / (1 - s))) := by rw [hξ_eq]
      _ = pdGen lam s := by rw [mul_div_cancel₀ _ hs_sub_pos.ne']; ring
  have hdiv_lt : s - 1 < pdGen lam s / pdGenDeriv lam s := (lt_div_iff_of_neg hds_neg).mpr hmul
  linarith

/-- Half-open inclusion `pdKendallFun lam s ∈ Set.Ioc s 1` for $s \in (0, 1)$. -/
theorem pdKendallFun_mem_Ioc_of_mem_Ioo (lam : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    pdKendallFun lam s ∈ Set.Ioc s 1 :=
  Ioo_subset_Ioc_self (pdKendallFun_mem_Ioo_of_mem_Ioo lam hs)

/-- Unit-interval range bound `pdKendallFun lam s ∈ [0, 1]` for all $\lambda, s \in \mathbb{R}$. -/
theorem pdKendallFun_mem_Icc (lam s : ℝ) : pdKendallFun lam s ∈ Set.Icc (0 : ℝ) 1 := by
  rcases lt_or_ge s 0 with hs0 | hs0
  · rw [pdKendallFun_of_neg hs0]; exact ⟨le_rfl, zero_le_one⟩
  · rcases le_or_gt 1 s with hs1 | hs1
    · rw [pdKendallFun_of_one_le hs1]; exact ⟨zero_le_one, le_rfl⟩
    · rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · rw [pdKendallFun_zero_arg]
        split_ifs with hlam
        · exact ⟨(div_pos hlam (by linarith)).le, (div_le_one (by linarith)).mpr (by linarith)⟩
        · exact ⟨le_rfl, zero_le_one⟩
      · have hmem := pdKendallFun_mem_Ioo_of_mem_Ioo lam ⟨hs_pos, hs1⟩
        exact ⟨(hs_pos.trans hmem.1).le, hmem.2.le⟩

/-- Right-hand limit of `pdKendallFun lam` at $0^+$ equals `pdKendallFun lam 0`, handling all five
parameter regimes $\lambda > 0$, $\lambda = 0$, $-1 < \lambda < 0$, $\lambda = -1$, and
$\lambda < -1$. -/
theorem tendsto_pdKendallFun_nhdsGT_zero (lam : ℝ) :
    Tendsto (pdKendallFun lam) (𝓝[>] 0) (𝓝 (pdKendallFun lam 0)) := by
  have hrpow0 : ∀ {p : ℝ}, 0 < p → Tendsto (fun s : ℝ ↦ s ^ p) (𝓝[>] 0) (𝓝 0) := fun {p} hp ↦ by
    have hca : ContinuousAt (fun s : ℝ ↦ s ^ p) 0 := continuousAt_id.rpow_const (Or.inr hp.le)
    simpa [Real.zero_rpow hp.ne'] using hca.tendsto.mono_left nhdsWithin_le_nhds
  have hid0 : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
    (continuousAt_id (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hsub1 : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa using hid0.sub_const (1 : ℝ)
  rw [pdKendallFun_zero_arg]
  rcases lt_trichotomy lam 0 with hlam_neg | rfl | hlam_pos
  · rw [ite_eq_right hlam_neg.not_gt]
    rcases lt_trichotomy lam (-1) with hlt | rfl | hgt
    · have hpow := hrpow0 (by linarith : 0 < -lam)
      have hdiv := Tendsto.div (hid0.sub hpow) (tendsto_const_nhds.sub hpow)
        (by norm_num : (1 : ℝ) - 0 ≠ 0)
      have hcmul : Tendsto (fun s : ℝ ↦ (lam / (lam + 1)) * ((s - s ^ (-lam)) / (1 - s ^ (-lam))))
          (𝓝[>] 0) (𝓝 0) := by simpa using hdiv.const_mul (lam / (lam + 1))
      refine hcmul.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      rw [pdKendallFun_of_ne hlam_neg.ne hlt.ne hs]
      have hpos : 0 < s ^ (-lam) := Real.rpow_pos_of_pos hs.1 (-lam)
      have hmul1 : s ^ (-lam) * s ^ (lam + 1) = s := by
        rw [← Real.rpow_add hs.1, show -lam + (lam + 1) = 1 by ring, Real.rpow_one]
      have hmul2 : s ^ (-lam) * s ^ lam = 1 := by
        rw [← Real.rpow_add hs.1, neg_add_cancel, Real.rpow_zero]
      calc (lam / (lam + 1)) * ((s - s ^ (-lam)) / (1 - s ^ (-lam)))
          = (lam / (lam + 1)) *
              ((s ^ (-lam) * (s ^ (lam + 1) - 1)) / (s ^ (-lam) * (s ^ lam - 1))) := by
            congr 2 <;> [rw [mul_sub, hmul1, mul_one]; rw [mul_sub, hmul2, mul_one]]
        _ = (lam / (lam + 1)) * ((s ^ (lam + 1) - 1) / (s ^ lam - 1)) := by
            rw [mul_div_mul_left _ _ hpos.ne']
    · have hnum : Tendsto (fun s : ℝ ↦ s * Real.log s) (𝓝[>] 0) (𝓝 0) := by
        simpa [mul_comm, Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
      have hq := Tendsto.div hnum hsub1 (by norm_num : (-1 : ℝ) ≠ 0)
      rw [zero_div] at hq
      refine hq.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      exact (pdKendallFun_neg_one_param hs).symm
    · have hnum : Tendsto (fun s : ℝ ↦ s ^ (lam + 1) - 1) (𝓝[>] 0) (𝓝 (-1)) := by
        simpa using (hrpow0 (by linarith : 0 < lam + 1)).sub_const (1 : ℝ)
      have hden_inv : Tendsto (fun s : ℝ ↦ (s ^ lam - 1)⁻¹) (𝓝[>] 0) (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_rpow_neg_nhdsGT_zero hlam_neg).atTop_add tendsto_const_nhds)
      have hq : Tendsto (fun s : ℝ ↦ (lam / (lam + 1)) * ((s ^ (lam + 1) - 1) * (s ^ lam - 1)⁻¹))
          (𝓝[>] 0) (𝓝 0) := by simpa using (hnum.mul hden_inv).const_mul (lam / (lam + 1))
      refine hq.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      rw [pdKendallFun_of_ne hlam_neg.ne hgt.ne' hs]; ring
  · simp only [lt_irrefl, ↓reduceIte]
    have hden_inv : Tendsto (fun s : ℝ ↦ (Real.log s)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
    have hq : Tendsto (fun s : ℝ ↦ (s - 1) * (Real.log s)⁻¹) (𝓝[>] 0) (𝓝 0) := by
      simpa using hsub1.mul hden_inv
    refine hq.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    rw [pdKendallFun_zero_param hs, div_eq_mul_inv]
  · rw [ite_eq_left hlam_pos]
    have hq : Tendsto (fun s : ℝ ↦ (lam / (lam + 1)) * ((s ^ (lam + 1) - 1) / (s ^ lam - 1)))
        (𝓝[>] 0) (𝓝 (lam / (lam + 1))) := by
      simpa using (Tendsto.div ((hrpow0 (by linarith : 0 < lam + 1)).sub_const (1 : ℝ))
        ((hrpow0 hlam_pos).sub_const (1 : ℝ)) (by norm_num)).const_mul (lam / (lam + 1))
    refine hq.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    exact (pdKendallFun_of_ne hlam_pos.ne' (by linarith) hs).symm

/-- Left-hand limit of `pdKendallFun lam` at $1^-$ equals $1$ for every $\lambda \in \mathbb{R}$,
proved via derivative slopes at $s = 1$. -/
theorem tendsto_pdKendallFun_nhdsLT_one (lam : ℝ) :
    Tendsto (pdKendallFun lam) (𝓝[<] 1) (𝓝 1) := by
  have hsub : Set.Iio (1 : ℝ) ⊆ ({(1 : ℝ)}ᶜ : Set ℝ) := fun _ hx ↦ ne_of_lt hx
  have h1 : Tendsto (slope (pdGen lam) 1) (𝓝[<] 1) (𝓝 0) := by
    simpa only [pdGenDeriv_one] using
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_pdGen lam zero_lt_one)).mono_left
        (nhdsWithin_mono (1 : ℝ) hsub)
  have h2 : Tendsto (slope (pdGenDeriv lam) 1) (𝓝[<] 1) (𝓝 1) := by
    simpa only [pdGenSecondDeriv_one] using
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_pdGenDeriv lam zero_lt_one)).mono_left
        (nhdsWithin_mono (1 : ℝ) hsub)
  have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun s : ℝ ↦ s - slope (pdGen lam) 1 s / slope (pdGenDeriv lam) 1 s)
      (𝓝[<] 1) (𝓝 1) := by simpa using hid.sub (Tendsto.div h1 h2 one_ne_zero)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
  rw [pdKendallFun_eq_sub_div lam hs]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs.2.ne
  rw [slope_def_field, slope_def_field, pdGen_one, pdGenDeriv_one, sub_zero, sub_zero,
    div_div_div_cancel_right₀ hs1]

/-- Borel measurability of `pdKendallFun lam` for every $\lambda \in \mathbb{R}$. -/
theorem measurable_pdKendallFun (lam : ℝ) : Measurable (pdKendallFun lam) := by
  rw [funext (pdKendallFun_def lam)]
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
      (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_))
  by_cases h0 : lam = 0
  · subst h0; simp only [↓reduceIte]
    exact (measurable_id.sub measurable_const).div Real.measurable_log
  · by_cases h1 : lam = -1
    · subst h1; simp only [show (-1 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
      exact (measurable_id.mul Real.measurable_log).div (measurable_id.sub measurable_const)
    · simp only [h0, h1, ↓reduceIte]
      exact measurable_const.mul
        (((measurable_id.pow_const (lam + 1)).sub measurable_const).div
          ((measurable_id.pow_const lam).sub measurable_const))

/-! ### 2. Sublevel C-Measure Identity -/

private theorem pdGen_lt_pdGenZero_of_pos {lam u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    (pdGen lam u : EReal) < pdGenZero lam := by
  rcases lt_or_ge (-1) lam with hlam | hlam
  · rw [pdGenZero_of_lt hlam, EReal.coe_lt_coe_iff, ← pdGen_zero_eq hlam]
    exact strictAntiOn_pdGen_Icc hlam ⟨le_rfl, zero_le_one⟩ ⟨hu.le, hu1⟩ hu
  · rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _

private theorem pdCondCdf_of_mem_Ioo_lt_aux {lam u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : (pdGen lam u + pdGen lam v : EReal) < pdGenZero lam) :
    pdCondCdf lam u v =
      pdGenDeriv lam u / pdGenDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam v)) := by
  simp [pdCondCdf_def, not_lt.mpr hv.1.le, not_le.mpr hv.2, not_le.mpr hu.1,
    not_le.mpr hu.2, hv.1.ne', not_lt.mpr hlt.le, hlt.ne]

private theorem pdPseudoInv_sub_spec {lam s u₁ : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) (hsu : s < u₁) :
    pdPseudoInv lam (pdGen lam s - pdGen lam u₁) ∈ Set.Ioo (0 : ℝ) 1 ∧
      pdGen lam u₁ + pdGen lam (pdPseudoInv lam (pdGen lam s - pdGen lam u₁)) = pdGen lam s := by
  have hpos : 0 < pdGen lam s - pdGen lam u₁ :=
    sub_pos.mpr (strictAntiOn_pdGen_Ioc lam ⟨hs.1, hs.2.le⟩ ⟨hu₁.1, hu₁.2.le⟩ hsu)
  have hlt : ((pdGen lam s - pdGen lam u₁ : ℝ) : EReal) < pdGenZero lam := by
    have hs_lt := pdGen_lt_pdGenZero_of_pos (lam := lam) hs.1 hs.2.le
    rcases lt_or_ge (-1) lam with hlam | hlam
    · rw [pdGenZero_of_lt hlam, EReal.coe_lt_coe_iff] at hs_lt ⊢
      linarith [pdGen_pos_of_mem_Ioo (lam := lam) hu₁]
    · rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _
  refine ⟨pdPseudoInv_mem_Ioo hpos hlt, ?_⟩
  rw [pdGen_pdPseudoInv hpos.le hlt]; ring

private theorem pdCopula_cdf_le_iff_le_pseudoInv {lam s u₁ v : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) (hsu : s < u₁)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (pdCopula lam).cdf u₁ v ≤ s ↔ v ≤ pdPseudoInv lam (pdGen lam s - pdGen lam u₁) := by
  set v_s : ℝ := pdPseudoInv lam (pdGen lam s - pdGen lam u₁)
  obtain ⟨hvs_mem, hvs_gen⟩ := pdPseudoInv_sub_spec hs hu₁ hsu
  rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
  · simp only [(pdCopula lam).cdf_of_nonpos_right u₁ le_rfl]
    exact ⟨fun _ ↦ hvs_mem.1.le, fun _ ↦ hs.1.le⟩
  · have ht_pos : 0 < pdGen lam u₁ + pdGen lam v :=
      add_pos_of_pos_of_nonneg (pdGen_pos_of_mem_Ioo hu₁) (pdGen_nonneg lam hv_pos)
    have hlhs : (pdCopula lam).cdf u₁ v = pdPseudoInv lam (pdGen lam u₁ + pdGen lam v) := by
      rw [(pdCopula lam).cdf_of_mem_Icc ⟨hu₁.1.le, hu₁.2.le⟩ hv,
        pdCopula_apply_of_pos lam hu₁.1 hv_pos]
    have hrhs : s = pdPseudoInv lam (pdGen lam s) := (pdPseudoInv_pdGen ⟨hs.1, hs.2.le⟩).symm
    constructor
    · intro hle; rw [hlhs, hrhs] at hle; by_contra hgt; push Not at hgt
      have hv_lt_gen := strictAntiOn_pdGen_Ioc lam ⟨hvs_mem.1, hvs_mem.2.le⟩ ⟨hv_pos, hv.2⟩ hgt
      have ht_lt_s : pdGen lam u₁ + pdGen lam v < pdGen lam s := by linarith
      have hs_lt_e := pdGen_lt_pdGenZero_of_pos (lam := lam) hs.1 hs.2.le
      have ht_lt_e := (EReal.coe_lt_coe_iff.mpr ht_lt_s).trans hs_lt_e
      linarith [strictAntiOn_pdPseudoInv lam ⟨ht_pos.le, ht_lt_e.le⟩
        ⟨(pdGen_pos_of_mem_Ioo hs).le, hs_lt_e.le⟩ ht_lt_s]
    · intro hv_le; rw [hlhs, hrhs]
      have hanti := (strictAntiOn_pdGen_Ioc lam).antitoneOn
        ⟨hv_pos, hv.2⟩ ⟨hvs_mem.1, hvs_mem.2.le⟩ hv_le
      exact antitoneOn_pdPseudoInv lam (pdGen_pos_of_mem_Ioo hs).le ht_pos.le (by linarith)

private theorem measure_cdf_le_of_mem_Ioo (lam : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (pdCopula lam).measure {p : ℝ × ℝ | (pdCopula lam).cdf p.1 p.2 ≤ s} =
      ENNReal.ofReal (pdKendallFun lam s) := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, simBivariatePD lam p.1 p.2)
  have hΦ_meas : Measurable Φ := measurable_fst.prodMk (measurable_simBivariatePD lam)
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | (pdCopula lam).cdf p.1 p.2 ≤ s}
  have hE_meas : MeasurableSet E :=
    (isClosed_le (pdCopula lam).continuous_uncurry_cdf continuous_const).measurableSet
  rw [← map_simBivariatePD_eq_pdCopula_measure lam, Measure.map_apply hΦ_meas hE_meas,
    Measure.prod_apply (hE_meas.preimage hΦ_meas)]
  have hsec : (fun u₁ ↦ unitUniformMeasure (Prod.mk u₁ ⁻¹' (Φ ⁻¹' E))) =ᵐ[unitUniformMeasure]
      fun u₁ ↦ if u₁ ≤ s then (1 : ℝ≥0∞)
        else ENNReal.ofReal (pdGenDeriv lam u₁ / pdGenDeriv lam s) := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u₁ hu₁
    by_cases hus : u₁ ≤ s
    · rw [ite_eq_left hus]
      have hae_t : (Prod.mk u₁ ⁻¹' (Φ ⁻¹' E)) =ᵐ[unitUniformMeasure] Set.univ := by
        filter_upwards [ae_mem_Ioo_unitUniformMeasure] with t ht
        refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        simp only [mem_preimage, Φ, E, Set.mem_ofPred_eq, simBivariatePD_eq_unitQuantile lam hu₁ ht]
        set q := unitQuantile (pdCondCdf lam u₁) t
        rw [(pdCopula lam).cdf_of_mem_Icc ⟨hu₁.1.le, hu₁.2.le⟩
          (unitQuantile_mem_Icc (isUnitCdf_pdCondCdf lam u₁) t)]
        exact ((pdCopula lam).le_left ⟨u₁, hu₁.1.le, hu₁.2.le⟩
          ⟨q, unitQuantile_mem_Icc (isUnitCdf_pdCondCdf lam u₁) t⟩).trans hus
      rw [measure_congr hae_t, measure_univ]
    · rw [ite_eq_right hus]
      have hsu : s < u₁ := lt_of_not_ge hus
      set v_s : ℝ := pdPseudoInv lam (pdGen lam s - pdGen lam u₁)
      obtain ⟨hvs_mem, hvs_gen⟩ := pdPseudoInv_sub_spec hs hu₁ hsu
      have hlt_e : (pdGen lam u₁ + pdGen lam v_s : EReal) < pdGenZero lam := by
        rw [← EReal.coe_add, hvs_gen]; exact pdGen_lt_pdGenZero_of_pos hs.1 hs.2.le
      have hcond_eq : pdCondCdf lam u₁ v_s = pdGenDeriv lam u₁ / pdGenDeriv lam s := by
        rw [pdCondCdf_of_mem_Ioo_lt_aux hu₁ hvs_mem hlt_e, hvs_gen,
          pdPseudoInv_pdGen ⟨hs.1, hs.2.le⟩]
      have hdu := pdGenDeriv_neg_of_mem_Ioo lam hu₁
      have hds := pdGenDeriv_neg_of_mem_Ioo lam hs
      have hratio_mem : pdGenDeriv lam u₁ / pdGenDeriv lam s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(div_pos_of_neg_of_neg hdu hds).le,
          (div_le_one_of_neg hds).mpr (strictMonoOn_pdGenDeriv_Ioi lam hs.1 hu₁.1 hsu).le⟩
      have hae_t : (Prod.mk u₁ ⁻¹' (Φ ⁻¹' E)) =ᵐ[unitUniformMeasure]
          Set.Iic (pdGenDeriv lam u₁ / pdGenDeriv lam s) := by
        filter_upwards [ae_mem_Ioo_unitUniformMeasure] with t ht
        simp only [mem_preimage, Φ, E, Set.mem_ofPred_eq, mem_Iic,
          simBivariatePD_eq_unitQuantile lam hu₁ ht]
        rw [pdCopula_cdf_le_iff_le_pseudoInv hs hu₁ hsu
          (unitQuantile_mem_Icc (isUnitCdf_pdCondCdf lam u₁) t)]
        exact (unitQuantile_le_iff_of_real (isUnitCdf_pdCondCdf lam u₁) ht.1 ht.2.le v_s).trans
          (by rw [hcond_eq])
      rw [measure_congr hae_t, ← ofReal_measureReal,
        measureReal_Iic_unitUniformMeasure_of_mem_Icc hratio_mem]
  let g : ℝ → ℝ := fun u₁ ↦ if u₁ ≤ s then 1 else pdGenDeriv lam u₁ / pdGenDeriv lam s
  have hofReal : (fun u₁ ↦ if u₁ ≤ s then (1 : ℝ≥0∞)
      else ENNReal.ofReal (pdGenDeriv lam u₁ / pdGenDeriv lam s)) =ᵐ[unitUniformMeasure]
      fun u₁ ↦ ENNReal.ofReal (g u₁) :=
    Eventually.of_forall fun u₁ ↦ by dsimp [g]; split_ifs <;> simp
  have hg_cont_Icc : ContinuousOn (fun u₁ ↦ pdGenDeriv lam u₁ / pdGenDeriv lam s) (Set.Icc s 1) :=
    fun u₁ hu₁ ↦ ((hasDerivAt_pdGenDeriv lam (hs.1.trans_le hu₁.1)).continuousAt.div_const
      (pdGenDeriv lam s)).continuousWithinAt
  have hg_meas : Measurable g := by
    have hpd : Measurable (pdGenDeriv lam) := by
      by_cases h0 : lam = 0
      · subst h0; rw [funext pdGenDeriv_zero_param]; exact Real.measurable_log
      · by_cases h1 : lam = -1
        · subst h1; rw [funext pdGenDeriv_neg_one_param]
          exact measurable_const.sub measurable_id.inv
        · rw [funext (pdGenDeriv_of_ne h0 h1)]
          exact ((measurable_id.pow_const lam).sub measurable_const).div_const lam
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      (hpd.div_const _)
  have hg_int : Integrable g unitUniformMeasure := by
    rw [unitUniformMeasure_eq_Ioo]
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u₁ hu₁
    rw [Real.norm_eq_abs]; dsimp [g]; split_ifs with hus
    · norm_num
    · have hds := pdGenDeriv_neg_of_mem_Ioo lam hs
      rw [abs_of_nonneg (div_pos_of_neg_of_neg (pdGenDeriv_neg_of_mem_Ioo lam hu₁) hds).le]
      exact (div_le_one_of_neg hds).mpr
        (strictMonoOn_pdGenDeriv_Ioi lam hs.1 hu₁.1 (lt_of_not_ge hus)).le
  have hg_nn : ∀ᵐ u₁ ∂unitUniformMeasure, 0 ≤ g u₁ := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u₁ hu₁
    dsimp [g]; split_ifs
    · exact zero_le_one
    · exact (div_pos_of_neg_of_neg (pdGenDeriv_neg_of_mem_Ioo lam hu₁)
        (pdGenDeriv_neg_of_mem_Ioo lam hs)).le
  rw [lintegral_congr_ae hsec, lintegral_congr_ae hofReal,
    ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, integral_unitUniformMeasure]
  have heq1 : EqOn g (fun _ ↦ (1 : ℝ)) (Set.uIcc 0 s) := fun x hx ↦ by
    rw [uIcc_of_le hs.1.le] at hx; simp [g, hx.2]
  have heq2 : EqOn g (fun u₁ ↦ pdGenDeriv lam u₁ / pdGenDeriv lam s) (Set.uIcc s 1) := fun x hx ↦ by
    rw [uIcc_of_le hs.2.le] at hx; dsimp [g]; split_ifs with hxs
    · rw [le_antisymm hxs hx.1, div_self (pdGenDeriv_neg_of_mem_Ioo lam hs).ne]
    · rfl
  have hg_on : IntegrableOn g (Set.Icc (0 : ℝ) 1) := by rwa [IntegrableOn, ← unitUniformMeasure_def]
  have hint1 : IntervalIntegrable g volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).mpr
      (hg_on.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2.le)))
  have hint2 : IntervalIntegrable g volume s 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le).mpr
      (hg_on.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1.le)))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_congr heq1, intervalIntegral.integral_congr heq2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u₁ ↦ pdGen lam u₁ / pdGenDeriv lam s)
      (fun x hx ↦ (hasDerivAt_pdGen lam (hs.1.trans_le (uIcc_of_le hs.2.le ▸ hx).1)).div_const _)
      (hg_cont_Icc.intervalIntegrable_of_Icc hs.2.le),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    pdGen_one, zero_div, zero_sub, pdKendallFun_eq_sub_div lam hs, sub_eq_add_neg]

/-- Sublevel C-measure identity: for every $\lambda \in \mathbb{R}$ and $s \in [0, 1]$, the
`(pdCopula lam).measure`-probability that $C_\lambda(u_1, u_2) \le s$ equals `pdKendallFun lam s`.
-/
theorem measureReal_cdf_le_eq_pdKendallFun (lam : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ((pdCopula lam).measure).real {p : ℝ × ℝ | (pdCopula lam).cdf p.1 p.2 ≤ s} =
      pdKendallFun lam s := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · let μ : Measure (ℝ × ℝ) := (pdCopula lam).measure
    let E : ℕ → Set (ℝ × ℝ) := fun n ↦ {p : ℝ × ℝ | (pdCopula lam).cdf p.1 p.2 ≤ 1 / ((n : ℝ) + 2)}
    have hE_meas : ∀ n, NullMeasurableSet (E n) μ := fun n ↦
      (isClosed_le (pdCopula lam).continuous_uncurry_cdf
        continuous_const).measurableSet.nullMeasurableSet
    have hE_anti : Antitone E := fun m n hmn p hp ↦
      le_trans hp (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 2)
        (by exact_mod_cast Nat.add_le_add_right hmn 2))
    have h0_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hE_inter : (⋂ n, E n) = {p : ℝ × ℝ | (pdCopula lam).cdf p.1 p.2 ≤ 0} := by
      ext p; simp only [mem_iInter, E, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ge_of_tendsto' h0_lim h, fun h n ↦ le_trans h (by positivity)⟩
    have hm_lim := tendsto_measure_iInter_atTop hE_meas hE_anti ⟨0, measure_ne_top μ _⟩
    rw [hE_inter] at hm_lim
    have hm_real : Tendsto (fun n ↦ μ.real (E n)) atTop
        (𝓝 (μ.real {p : ℝ × ℝ | (pdCopula lam).cdf p.1 p.2 ≤ 0})) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hm_lim
    have hsn_mem : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦
      ⟨by positivity, (div_lt_one (by positivity)).mpr
        (by linarith [show (0 : ℝ) ≤ n by positivity])⟩
    have hEq : (fun n : ℕ ↦ μ.real (E n)) = fun n : ℕ ↦ pdKendallFun lam (1 / ((n : ℝ) + 2)) := by
      ext n; rw [measureReal_def, measure_cdf_le_of_mem_Ioo lam (hsn_mem n),
        ENNReal.toReal_ofReal (pdKendallFun_mem_Icc lam _).1]
    have hsn_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0_lim
        (Eventually.of_forall fun n ↦ (hsn_mem n).1)
    rw [hEq] at hm_real
    exact tendsto_nhds_unique hm_real ((tendsto_pdKendallFun_nhdsGT_zero lam).comp hsn_tend)
  · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · rw [pdKendallFun_of_one_le le_rfl]
      have huniv : {p : ℝ × ℝ | (pdCopula lam).cdf p.1 p.2 ≤ 1} = Set.univ :=
        Set.eq_univ_of_forall fun p ↦ by
          rw [Set.mem_ofPred_eq, Copula.cdf_def]; exact (pdCopula lam).le_one _ _
      rw [huniv, probReal_univ]
    · rw [measureReal_def, measure_cdf_le_of_mem_Ioo lam ⟨hs_pos, hs_lt⟩,
        ENNReal.toReal_ofReal (pdKendallFun_mem_Icc lam s).1]

/-- The C-measure of the zero-level set
$\{(u_1, u_2) \in \mathbb{R}^2 \mid C_\lambda(u_1, u_2) = 0\}$ equals $\lambda / (\lambda + 1)$
for $\lambda > 0$ and $0$ for $\lambda \le 0$. -/
theorem measureReal_cdf_eq_zero (lam : ℝ) :
    ((pdCopula lam).measure).real {p : ℝ × ℝ | (pdCopula lam).cdf p.1 p.2 = 0} =
      if 0 < lam then lam / (lam + 1) else 0 := by
  have heq : {p : ℝ × ℝ | (pdCopula lam).cdf p.1 p.2 = 0} =
      {p : ℝ × ℝ | (pdCopula lam).cdf p.1 p.2 ≤ 0} := by
    ext p; simp only [Set.mem_ofPred_eq]
    exact ⟨le_of_eq, fun h ↦ le_antisymm h
      (by rw [Copula.cdf_def]; exact (pdCopula lam).nonneg _ _)⟩
  rw [heq, measureReal_cdf_le_eq_pdKendallFun lam ⟨le_rfl, zero_le_one⟩, pdKendallFun_zero_arg]

/-- The Kendall function `pdKendallFun lam` is a unit-interval cumulative distribution function
(`IsUnitCdf`) for every $\lambda \in \mathbb{R}$. -/
theorem isUnitCdf_pdKendallFun (lam : ℝ) : IsUnitCdf (pdKendallFun lam) := by
  have hmono_Icc : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
      pdKendallFun lam a ≤ pdKendallFun lam b := fun ha hb hab ↦ by
    rw [← measureReal_cdf_le_eq_pdKendallFun lam ha, ← measureReal_cdf_le_eq_pdKendallFun lam hb]
    exact measureReal_mono fun p hp ↦ le_trans hp hab
  rw [isUnitCdf_iff]
  refine ⟨fun a b hab ↦ ?_, fun s ↦ ?_, fun _ hs ↦ pdKendallFun_of_neg hs,
    fun _ hs ↦ pdKendallFun_of_one_le hs⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · rw [pdKendallFun_of_neg ha0]; exact (pdKendallFun_mem_Icc lam b).1
    · rcases le_or_gt 1 b with hb1 | hb1
      · rw [pdKendallFun_of_one_le hb1]; exact (pdKendallFun_mem_Icc lam a).2
      · exact hmono_Icc ⟨ha0, hab.trans hb1.le⟩ ⟨ha0.trans hab, hb1.le⟩ hab
  · rcases lt_or_ge s 0 with hs0 | hs0
    · exact (continuousAt_const.congr (Filter.eventually_of_mem (Iio_mem_nhds hs0)
        fun y hy ↦ (pdKendallFun_of_neg hy).symm)).continuousWithinAt
    · rcases le_or_gt 1 s with hs1 | hs1
      · exact continuousWithinAt_const.congr
          (fun y hy ↦ pdKendallFun_of_one_le (hs1.trans hy)) (pdKendallFun_of_one_le hs1)
      · rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · rw [← continuousWithinAt_Ioi_iff_Ici]
          exact tendsto_pdKendallFun_nhdsGT_zero lam
        · have hs_mem : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs_pos, hs1⟩
          have hcont : ContinuousAt (fun x : ℝ ↦ x - pdGen lam x / pdGenDeriv lam x) s :=
            continuousAt_id.sub ((hasDerivAt_pdGen lam hs_pos).continuousAt.div
              (hasDerivAt_pdGenDeriv lam hs_pos).continuousAt
              (pdGenDeriv_neg_of_mem_Ioo lam hs_mem).ne)
          have hev : (fun x : ℝ ↦ x - pdGen lam x / pdGenDeriv lam x) =ᶠ[𝓝 s]
              pdKendallFun lam := by
            filter_upwards [Ioo_mem_nhds hs_pos hs1] with x hx
            exact (pdKendallFun_eq_sub_div lam hx).symm
          exact (hcont.congr hev).continuousWithinAt

/-! ### 3. Measure Decomposition and Theorem 3.2 (`thm_absolutely_continuous`) -/

/-- The absolutely continuous measure component on $\mathbb{R}^2$ with Lebesgue density
`pdCopulaDensity lam`. -/
def pdACMeasure (lam : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (pdCopulaDensity lam p.1 p.2)

/-- Definitional unfolding of `pdACMeasure`. -/
theorem pdACMeasure_def (lam : ℝ) :
    pdACMeasure lam =
      volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (pdCopulaDensity lam p.1 p.2) := (rfl)

/-- Implicit curve parameterization
$v_0(u) = \phi_\lambda^{[-1]}(1 / (\lambda + 1) - \phi_\lambda(u))$ of the zero curve
$\phi_\lambda(u) + \phi_\lambda(v) = 1 / (\lambda + 1)$ for $\lambda > -1$. -/
def pdZeroCurveY (lam u : ℝ) : ℝ :=
  pdPseudoInv lam (1 / (lam + 1) - pdGen lam u)

/-- Definitional unfolding of `pdZeroCurveY`. -/
theorem pdZeroCurveY_def (lam u : ℝ) :
    pdZeroCurveY lam u = pdPseudoInv lam (1 / (lam + 1) - pdGen lam u) := (rfl)

/-- The singular measure component of `(pdCopula lam).measure` with respect to planar Lebesgue
measure: pushforward of `(1 - u^\lambda) du` on $(0, 1)$ along the zero-curve graph
$u \mapsto (u, \mathrm{pdZeroCurveY}\ \lambda\ u)$ when $\lambda > 0$, and $0$ when
$\lambda \le 0$. -/
def pdSingularMeasure (lam : ℝ) : Measure (ℝ × ℝ) :=
  if 0 < lam then
    ((volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun u ↦
      ENNReal.ofReal (1 - u ^ lam)).map fun u ↦ (u, pdZeroCurveY lam u)
  else 0

/-- Definitional unfolding of `pdSingularMeasure`. -/
theorem pdSingularMeasure_def (lam : ℝ) :
    pdSingularMeasure lam =
      if 0 < lam then
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun u ↦
          ENNReal.ofReal (1 - u ^ lam)).map fun u ↦ (u, pdZeroCurveY lam u)
      else 0 := (rfl)

private theorem measurable_pdGen_aux (lam : ℝ) : Measurable (pdGen lam) := by
  by_cases h0 : lam = 0
  · subst h0; rw [show pdGen 0 = fun x : ℝ ↦ 1 - x + x * Real.log x from funext pdGen_zero_param]
    exact (measurable_const.sub measurable_id).add (measurable_id.mul Real.measurable_log)
  · by_cases h1 : lam = -1
    · subst h1
      rw [show pdGen (-1) = fun x : ℝ ↦ x - 1 - Real.log x from funext pdGen_neg_one_param]
      exact (measurable_id.sub measurable_const).sub Real.measurable_log
    · rw [show pdGen lam = fun x : ℝ ↦ (x ^ (lam + 1) - x + lam * (1 - x)) / (lam * (lam + 1))
        from funext (pdGen_of_ne h0 h1)]
      exact (((measurable_id.pow_const (lam + 1)).sub measurable_id).add
        (measurable_const.mul (measurable_const.sub measurable_id))).div_const _

private theorem measurable_pdPseudoInv_aux (lam : ℝ) : Measurable (pdPseudoInv lam) := by
  have hneg : ∀ t < 0, pdPseudoInv lam t = 0 := fun t ht ↦ by
    rcases lt_or_ge (-1) lam with hlam | hlam
    · have hemp : {u ∈ Set.Icc (0 : ℝ) 1 | pdGen lam u ≤ t} = ∅ :=
        Set.eq_empty_of_forall_notMem fun u ⟨hu, hut⟩ ↦ by
          have ha := (strictAntiOn_pdGen_Icc hlam).antitoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2
          rw [pdGen_one] at ha; linarith
      rw [pdPseudoInv_def, ite_eq_left hlam, archimedeanPseudoInv_def, hemp, Real.sInf_empty]
    · have hemp : {u ∈ Set.Ioc (0 : ℝ) 1 | pdGen lam u ≤ t} = ∅ :=
        Set.eq_empty_of_forall_notMem fun u ⟨hu, hut⟩ ↦ by linarith [pdGen_nonneg lam hu.1]
      rw [pdPseudoInv_def, ite_eq_right (not_lt.mpr hlam), hemp, Real.sInf_empty]
  let g : ℝ → ℝ := fun t ↦ pdPseudoInv lam (max t 0)
  have hg_anti : Antitone g := fun t₁ t₂ h12 ↦
    antitoneOn_pdPseudoInv lam (le_max_right t₁ 0) (le_max_right t₂ 0) (max_le_max h12 le_rfl)
  have heq : pdPseudoInv lam = fun t ↦ if 0 ≤ t then g t else 0 := by
    ext t; split_ifs with ht
    · simp [g, max_eq_left ht]
    · exact hneg t (lt_of_not_ge ht)
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    hg_anti.measurable measurable_const

private theorem measurable_pdZeroCurveY (lam : ℝ) : Measurable (pdZeroCurveY lam) := by
  rw [funext (pdZeroCurveY_def lam)]
  exact (measurable_pdPseudoInv_aux lam).comp (measurable_const.sub (measurable_pdGen_aux lam))

private theorem measurable_pdCopulaDensity (lam : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ pdCopulaDensity lam p.1 p.2) := by
  have hc : Measurable (fun p : ℝ × ℝ ↦ pdPseudoInv lam (pdGen lam p.1 + pdGen lam p.2)) :=
    (measurable_pdPseudoInv_aux lam).comp
      (((measurable_pdGen_aux lam).comp measurable_fst).add
        ((measurable_pdGen_aux lam).comp measurable_snd))
  let body : ℝ × ℝ → ℝ := fun p ↦
    let c := pdPseudoInv lam (pdGen lam p.1 + pdGen lam p.2)
    if lam = 0 then -(Real.log p.1 * Real.log p.2) / (c * (Real.log c) ^ 3)
    else if lam = -1 then -((1 - p.1⁻¹) * (1 - p.2⁻¹)) / (c ^ 2 * (1 - c⁻¹) ^ 3)
    else -(lam * c ^ (lam - 1) * (p.1 ^ lam - 1) * (p.2 ^ lam - 1)) / (c ^ lam - 1) ^ 3
  have hbody : Measurable body := by
    by_cases h0 : lam = 0
    · subst h0; simp only [body, ↓reduceIte]
      exact (((Real.measurable_log.comp measurable_fst).mul
        (Real.measurable_log.comp measurable_snd)).neg).div
        (hc.mul ((Real.measurable_log.comp hc).pow_const 3))
    · by_cases h1 : lam = -1
      · subst h1; simp only [body, show (-1 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
        exact (((measurable_const.sub measurable_fst.inv).mul
          (measurable_const.sub measurable_snd.inv)).neg).div
          ((hc.pow_const 2).mul ((measurable_const.sub hc.inv).pow_const 3))
      · simp only [body, h0, h1, ↓reduceIte]
        exact ((((measurable_const.mul (hc.pow_const (lam - 1))).mul
          ((measurable_fst.pow_const lam).sub measurable_const)).mul
          ((measurable_snd.pow_const lam).sub measurable_const)).neg).div
          (((hc.pow_const lam).sub measurable_const).pow_const 3)
  have hdom : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      (pdGen lam p.1 + pdGen lam p.2 : EReal) < pdGenZero lam} := by
    rcases lt_or_ge (-1) lam with hlam | hlam
    · have heq : {p : ℝ × ℝ | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
          (pdGen lam p.1 + pdGen lam p.2 : EReal) < pdGenZero lam} =
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ∩
            {p : ℝ × ℝ | pdGen lam p.1 + pdGen lam p.2 < 1 / (lam + 1)} := by
        ext p; simp only [mem_inter_iff, mem_prod, Set.mem_ofPred_eq, pdGenZero_of_lt hlam,
          ← EReal.coe_add, EReal.coe_lt_coe_iff]; tauto
      rw [heq]
      exact (measurableSet_Ioo.prod measurableSet_Ioo).inter
        (measurableSet_lt (((measurable_pdGen_aux lam).comp measurable_fst).add
          ((measurable_pdGen_aux lam).comp measurable_snd)) measurable_const)
    · have heq : {p : ℝ × ℝ | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
          (pdGen lam p.1 + pdGen lam p.2 : EReal) < pdGenZero lam} =
          Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
        ext p; simp only [mem_prod, Set.mem_ofPred_eq, pdGenZero_of_le hlam]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, EReal.coe_lt_top _⟩⟩
      rw [heq]; exact measurableSet_Ioo.prod measurableSet_Ioo
  rw [show (fun p : ℝ × ℝ ↦ pdCopulaDensity lam p.1 p.2) = fun p ↦
      if p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
          (pdGen lam p.1 + pdGen lam p.2 : EReal) < pdGenZero lam then body p else 0 from
      funext fun p ↦ pdCopulaDensity_def lam p.1 p.2]
  exact Measurable.ite hdom hbody measurable_const

private theorem measurableSet_pdZeroCurve (lam : ℝ) : MeasurableSet (pdZeroCurve lam) := by
  have heq : pdZeroCurve lam = (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩
      if -1 < lam then {p : ℝ × ℝ | pdGen lam p.1 + pdGen lam p.2 = 1 / (lam + 1)}
      else {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} := by
    ext p; simp only [pdZeroCurve_def, mem_inter_iff, mem_prod, Set.mem_ofPred_eq]
    split_ifs <;> tauto
  rw [heq]
  refine (measurableSet_Icc.prod measurableSet_Icc).inter ?_
  split_ifs
  · exact measurableSet_eq_fun (((measurable_pdGen_aux lam).comp measurable_fst).add
      ((measurable_pdGen_aux lam).comp measurable_snd)) measurable_const
  · exact (measurableSet_eq_fun measurable_fst measurable_const).union
      (measurableSet_eq_fun measurable_snd measurable_const)

private theorem hasDerivAt_pdCondCdf_right (lam : ℝ) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : (pdGen lam u + pdGen lam v : EReal) < pdGenZero lam) :
    HasDerivAt (pdCondCdf lam u) (pdCopulaDensity lam u v) v := by
  rw [pdCopulaDensity_eq_neg_div lam hu hv hlt]
  set t : ℝ := pdGen lam u + pdGen lam v
  have ht_pos : 0 < t := add_pos (pdGen_pos_of_mem_Ioo hu) (pdGen_pos_of_mem_Ioo hv)
  set c : ℝ := pdPseudoInv lam t
  have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := pdPseudoInv_mem_Ioo ht_pos hlt
  have hderiv_c_ne : pdGenDeriv lam c ≠ 0 := (pdGenDeriv_neg_of_mem_Ioo lam hc_mem).ne
  have hg : HasDerivAt (fun y ↦ pdGen lam u + pdGen lam y) (pdGenDeriv lam v) v := by
    simpa using (hasDerivAt_pdGen lam hv.1).const_add (pdGen lam u)
  have hc_deriv : HasDerivAt (fun y ↦ pdPseudoInv lam (pdGen lam u + pdGen lam y))
      ((pdGenDeriv lam c)⁻¹ * pdGenDeriv lam v) v :=
    (hasDerivAt_pdPseudoInv_of_lt ht_pos hlt).comp v hg
  have hd_deriv : HasDerivAt (fun y ↦ pdGenDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam y)))
      (pdGenSecondDeriv lam c * ((pdGenDeriv lam c)⁻¹ * pdGenDeriv lam v)) v :=
    (hasDerivAt_pdGenDeriv lam hc_mem.1).comp v hc_deriv
  have hquot : HasDerivAt
      (fun y ↦ pdGenDeriv lam u / pdGenDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam y)))
      (-(pdGenSecondDeriv lam c * pdGenDeriv lam u * pdGenDeriv lam v) /
        (pdGenDeriv lam c) ^ 3) v := by
    have hdiv := (hasDerivAt_const v (pdGenDeriv lam u)).div hd_deriv hderiv_c_ne
    have hc_eq : pdPseudoInv lam (pdGen lam u + pdGen lam v) = c := rfl
    rw [hc_eq] at hdiv
    convert hdiv using 1; field_simp [hderiv_c_ne]; ring
  refine hquot.congr_of_eventuallyEq ?_
  filter_upwards [eventually_pdGen_add_lt_pdGenZero lam u hv hlt] with y ⟨hy, hlt_y⟩
  exact pdCondCdf_of_mem_Ioo_lt_aux hu hy hlt_y

private theorem continuousAt_pdGenSecondDeriv (lam : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (pdGenSecondDeriv lam) x := by
  by_cases h0 : lam = 0
  · subst h0; rw [funext pdGenSecondDeriv_zero_param]; exact continuousAt_inv₀ hx.ne'
  · by_cases h1 : lam = -1
    · subst h1; rw [funext pdGenSecondDeriv_neg_one_param]; exact (continuousAt_inv₀ hx.ne').pow 2
    · rw [funext (pdGenSecondDeriv_of_ne h0 h1)]; exact continuousAt_id.rpow_const (Or.inl hx.ne')

private theorem continuousAt_pdCopulaDensity_right (lam : ℝ) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : (pdGen lam u + pdGen lam v : EReal) < pdGenZero lam) :
    ContinuousAt (pdCopulaDensity lam u) v := by
  set t : ℝ := pdGen lam u + pdGen lam v
  have ht_pos : 0 < t := add_pos (pdGen_pos_of_mem_Ioo hu) (pdGen_pos_of_mem_Ioo hv)
  set c : ℝ := pdPseudoInv lam t
  have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := pdPseudoInv_mem_Ioo ht_pos hlt
  have hcont_t : ContinuousAt (fun y ↦ pdGen lam u + pdGen lam y) v :=
    (hasDerivAt_pdGen lam hv.1).continuousAt.const_add _
  have hcont_pinv : ContinuousAt (pdPseudoInv lam) t :=
    (continuousOn_pdPseudoInv lam).continuousAt
      (Filter.mem_of_superset (Ioi_mem_nhds ht_pos) Ioi_subset_Ici_self)
  have hcont_c : ContinuousAt (fun y ↦ pdPseudoInv lam (pdGen lam u + pdGen lam y)) v :=
    ContinuousAt.comp (g := pdPseudoInv lam) hcont_pinv hcont_t
  have hcont_d2 : ContinuousAt (fun y ↦ pdGenSecondDeriv lam (pdPseudoInv lam (pdGen lam u +
      pdGen lam y))) v :=
    ContinuousAt.comp (g := pdGenSecondDeriv lam) (continuousAt_pdGenSecondDeriv lam hc_mem.1)
      hcont_c
  have hcont_d1 : ContinuousAt (pdGenDeriv lam) v := (hasDerivAt_pdGenDeriv lam hv.1).continuousAt
  have hcont_dc : ContinuousAt (fun y ↦ pdGenDeriv lam (pdPseudoInv lam (pdGen lam u +
      pdGen lam y))) v :=
    ContinuousAt.comp (g := pdGenDeriv lam) (hasDerivAt_pdGenDeriv lam hc_mem.1).continuousAt
      hcont_c
  have hcont_q : ContinuousAt (fun y ↦
      -(pdGenSecondDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam y)) *
        pdGenDeriv lam u * pdGenDeriv lam y) /
      (pdGenDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam y))) ^ 3) v :=
    ((hcont_d2.mul continuousAt_const).mul hcont_d1).neg.div (hcont_dc.pow 3)
      (pow_ne_zero 3 (pdGenDeriv_neg_of_mem_Ioo lam hc_mem).ne)
  refine hcont_q.congr ?_
  filter_upwards [eventually_pdGen_add_lt_pdGenZero lam u hv hlt] with y ⟨hy, hlt_y⟩
  exact (pdCopulaDensity_eq_neg_div lam hu hy hlt_y).symm

private theorem tendsto_pdCondCdf_nhdsLT_one (lam : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (pdCondCdf lam u) (𝓝[<] 1) (𝓝 1) := by
  have hu_pos : 0 < pdGen lam u := pdGen_pos_of_mem_Ioo hu
  have hu_lt : (pdGen lam u : EReal) < pdGenZero lam := pdGen_lt_pdGenZero_of_pos hu.1 hu.2.le
  have hcont_t : Tendsto (fun y ↦ pdGen lam u + pdGen lam y) (𝓝[<] 1) (𝓝 (pdGen lam u)) := by
    have h1 : Tendsto (pdGen lam) (𝓝[<] 1) (𝓝 (pdGen lam 1)) :=
      (hasDerivAt_pdGen lam zero_lt_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [pdGen_one] using h1.const_add (pdGen lam u)
  have hev_lt : ∀ᶠ y in 𝓝[<] 1, y ∈ Set.Ioo (0 : ℝ) 1 ∧
      (pdGen lam u + pdGen lam y : EReal) < pdGenZero lam := by
    have hIoo := Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)
    rcases lt_or_ge (-1) lam with hlam | hlam
    · rw [pdGenZero_of_lt hlam, EReal.coe_lt_coe_iff] at hu_lt
      filter_upwards [hIoo, hcont_t.eventually (gt_mem_nhds hu_lt)] with y hy hy_lt
      exact ⟨hy, by rw [pdGenZero_of_lt hlam, ← EReal.coe_add, EReal.coe_lt_coe_iff]; exact hy_lt⟩
    · filter_upwards [hIoo] with y hy
      exact ⟨hy, by rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _⟩
  have hcont_c : ContinuousAt (pdPseudoInv lam) (pdGen lam u) :=
    (continuousOn_pdPseudoInv lam).continuousAt
      (Filter.mem_of_superset (Ioi_mem_nhds hu_pos) Ioi_subset_Ici_self)
  have hlim_c : Tendsto (fun y ↦ pdPseudoInv lam (pdGen lam u + pdGen lam y)) (𝓝[<] 1) (𝓝 u) := by
    have hc := hcont_c.tendsto.comp hcont_t
    rwa [pdPseudoInv_pdGen ⟨hu.1, hu.2.le⟩] at hc
  have hlim_d : Tendsto (fun y ↦ pdGenDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam y)))
      (𝓝[<] 1) (𝓝 (pdGenDeriv lam u)) :=
    (hasDerivAt_pdGenDeriv lam hu.1).continuousAt.tendsto.comp hlim_c
  have hlim_q : Tendsto
      (fun y ↦ pdGenDeriv lam u / pdGenDeriv lam (pdPseudoInv lam (pdGen lam u + pdGen lam y)))
      (𝓝[<] 1) (𝓝 1) := by
    have hq := Tendsto.div (tendsto_const_nhds (x := pdGenDeriv lam u)) hlim_d
      (pdGenDeriv_neg_of_mem_Ioo lam hu).ne
    rwa [div_self (pdGenDeriv_neg_of_mem_Ioo lam hu).ne] at hq
  refine hlim_q.congr' ?_
  filter_upwards [hev_lt] with y ⟨hy, hlt_y⟩
  exact (pdCondCdf_of_mem_Ioo_lt_aux hu hy hlt_y).symm

private theorem pdZeroCurveY_spec {lam u : ℝ} (hlam : -1 < lam) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    pdZeroCurveY lam u ∈ Set.Ioo (0 : ℝ) 1 ∧
      pdGen lam u + pdGen lam (pdZeroCurveY lam u) = 1 / (lam + 1) := by
  have hpos : 0 < 1 / (lam + 1) - pdGen lam u := by
    have h1 := strictAntiOn_pdGen_Icc hlam ⟨le_rfl, zero_le_one⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
    rw [pdGen_zero_eq hlam] at h1; linarith
  have hlt : ((1 / (lam + 1) - pdGen lam u : ℝ) : EReal) < pdGenZero lam := by
    rw [pdGenZero_of_lt hlam, EReal.coe_lt_coe_iff]
    linarith [pdGen_pos_of_mem_Ioo (lam := lam) hu]
  refine ⟨pdPseudoInv_mem_Ioo hpos hlt, ?_⟩
  rw [pdZeroCurveY_def, pdGen_pdPseudoInv hpos.le hlt]; ring

private theorem one_div_le_pdGen_add_of_le {lam u v : ℝ} (hlam : -1 < lam)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv0 : 0 < v) (hv : v ≤ pdZeroCurveY lam u) :
    1 / (lam + 1) ≤ pdGen lam u + pdGen lam v := by
  obtain ⟨hm, hgen⟩ := pdZeroCurveY_spec hlam hu
  have hanti := (strictAntiOn_pdGen_Ioc lam).antitoneOn ⟨hv0, hv.trans hm.2.le⟩ ⟨hm.1, hm.2.le⟩ hv
  linarith

private theorem one_div_lt_pdGen_add_of_lt {lam u v : ℝ} (hlam : -1 < lam)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv0 : 0 < v) (hv : v < pdZeroCurveY lam u) :
    1 / (lam + 1) < pdGen lam u + pdGen lam v := by
  obtain ⟨hm, hgen⟩ := pdZeroCurveY_spec hlam hu
  have hanti := strictAntiOn_pdGen_Ioc lam ⟨hv0, hv.le.trans hm.2.le⟩ ⟨hm.1, hm.2.le⟩ hv
  linarith

private noncomputable def pdLowerThresh (lam u : ℝ) : ℝ :=
  if -1 < lam then pdZeroCurveY lam u else 0

private theorem pdLowerThresh_mem_Ico {lam u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    pdLowerThresh lam u ∈ Set.Ico (0 : ℝ) 1 := by
  dsimp [pdLowerThresh]; split_ifs with hlam
  · exact ⟨(pdZeroCurveY_spec hlam hu).1.1.le, (pdZeroCurveY_spec hlam hu).1.2⟩
  · exact ⟨le_rfl, zero_lt_one⟩

private theorem pdGen_add_lt_of_gt_pdLowerThresh {lam u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (pdLowerThresh lam u) 1) :
    v ∈ Set.Ioo (0 : ℝ) 1 ∧ (pdGen lam u + pdGen lam v : EReal) < pdGenZero lam := by
  have hmem : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨(pdLowerThresh_mem_Ico hu).1.trans_lt hv.1, hv.2⟩
  refine ⟨hmem, ?_⟩
  rcases lt_or_ge (-1) lam with hlam | hlam
  · obtain ⟨ha0_mem, ha0_gen⟩ := pdZeroCurveY_spec hlam hu
    have hv_gt : pdZeroCurveY lam u < v := by simpa [pdLowerThresh, hlam] using hv.1
    have hanti := strictAntiOn_pdGen_Ioc lam ⟨ha0_mem.1, ha0_mem.2.le⟩ ⟨hmem.1, hmem.2.le⟩ hv_gt
    rw [pdGenZero_of_lt hlam, ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
  · rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _

private theorem pdCopulaDensity_eq_zero_of_le_pdLowerThresh {lam u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ≤ pdLowerThresh lam u) :
    pdCopulaDensity lam u v = 0 := by
  rcases le_or_gt v 0 with hv0 | hv0
  · simp [pdCopulaDensity_def, hv0]
  · have hlam : -1 < lam := by
      by_contra hle; push Not at hle
      have h0 : pdLowerThresh lam u = 0 := ite_eq_right (not_lt.mpr hle)
      linarith
    have hge := one_div_le_pdGen_add_of_le hlam hu hv0 (by simpa [pdLowerThresh, hlam] using hv)
    have hnot : ¬ ((pdGen lam u + pdGen lam v : EReal) < pdGenZero lam) := by
      rw [pdGenZero_of_lt hlam, ← EReal.coe_add, EReal.coe_lt_coe_iff, not_lt]; exact hge
    simp [pdCopulaDensity_def, hnot]

private theorem pdCondCdf_pdLowerThresh (lam : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    pdCondCdf lam u (pdLowerThresh lam u) = if 0 < lam then 1 - u ^ lam else 0 := by
  dsimp [pdLowerThresh]; by_cases hlam : -1 < lam
  · obtain ⟨hv_mem, hv_gen⟩ := pdZeroCurveY_spec hlam hu
    have heq_e : (pdGen lam u + pdGen lam (pdZeroCurveY lam u) : EReal) = pdGenZero lam := by
      rw [pdGenZero_of_lt hlam, ← EReal.coe_add, EReal.coe_eq_coe_iff]; exact hv_gen
    simp [hlam, pdCondCdf_def, not_lt.mpr hv_mem.1.le, not_le.mpr hv_mem.2, not_le.mpr hu.1,
      not_le.mpr hu.2, hv_mem.1.ne', heq_e]
  · simp [hlam, show ¬ (0 : ℝ) < lam by linarith, pdCondCdf_def, not_le.mpr hu.1, not_le.mpr hu.2]

private theorem lintegral_pdCopulaDensity_Ioo (lam : ℝ) {u y : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioc (pdLowerThresh lam u) 1) :
    ∫⁻ v in Set.Ioo (pdLowerThresh lam u) y, ENNReal.ofReal (pdCopulaDensity lam u v) ∂volume =
      ENNReal.ofReal (pdCondCdf lam u y - pdCondCdf lam u (pdLowerThresh lam u)) := by
  set a₀ : ℝ := pdLowerThresh lam u
  have hy_sub : 0 < y - a₀ := sub_pos.mpr hy.1
  let a : ℕ → ℝ := fun n ↦ a₀ + (y - a₀) / ((n : ℝ) + 3)
  let b : ℕ → ℝ := fun n ↦ y - (y - a₀) / ((n : ℝ) + 3)
  have hstep_pos : ∀ n : ℕ, 0 < (y - a₀) / ((n : ℝ) + 3) := fun n ↦ by positivity
  have hab : ∀ n : ℕ, a n < b n := fun n ↦ by
    dsimp [a, b]
    linarith [div_le_div_of_nonneg_left hy_sub.le (by norm_num : (0 : ℝ) < 3)
      (by linarith [show (0 : ℝ) ≤ n by positivity] : (3 : ℝ) ≤ (n : ℝ) + 3)]
  have ha_gt : ∀ n : ℕ, a₀ < a n := fun n ↦ by dsimp [a]; linarith [hstep_pos n]
  have hb_lt : ∀ n : ℕ, b n < y := fun n ↦ by dsimp [b]; linarith [hstep_pos n]
  have hdiv_anti : Antitone (fun n : ℕ ↦ (y - a₀) / ((n : ℝ) + 3)) := fun m n hmn ↦
    div_le_div_of_nonneg_left hy_sub.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 3)
  have hanti_a : Antitone a := fun m n hmn ↦ by dsimp [a]; linarith [hdiv_anti hmn]
  have hmono_b : Monotone b := fun m n hmn ↦ by dsimp [b]; linarith [hdiv_anti hmn]
  have hsub_int : ∀ n : ℕ,
      ∫⁻ v in Set.Ioc (a n) (b n), ENNReal.ofReal (pdCopulaDensity lam u v) ∂volume =
        ENNReal.ofReal (pdCondCdf lam u (b n) - pdCondCdf lam u (a n)) := fun n ↦ by
    have hsub_Ioo : Set.Icc (a n) (b n) ⊆ Set.Ioo a₀ 1 := fun v hv ↦
      ⟨(ha_gt n).trans_le hv.1, hv.2.trans_lt ((hb_lt n).trans_le hy.2)⟩
    have hcont : ContinuousOn (pdCopulaDensity lam u) (Set.Icc (a n) (b n)) := fun v hv ↦
      have ⟨hv_mem, hv_lt⟩ := pdGen_add_lt_of_gt_pdLowerThresh hu (hsub_Ioo hv)
      (continuousAt_pdCopulaDensity_right lam hu hv_mem hv_lt).continuousWithinAt
    have hderiv : ∀ v ∈ Set.uIcc (a n) (b n),
        HasDerivAt (pdCondCdf lam u) (pdCopulaDensity lam u v) v := fun v hv ↦ by
      rw [uIcc_of_le (hab n).le] at hv
      have ⟨hv_mem, hv_lt⟩ := pdGen_add_lt_of_gt_pdLowerThresh hu (hsub_Ioo hv)
      exact hasDerivAt_pdCondCdf_right lam hu hv_mem hv_lt
    have hint : IntervalIntegrable (pdCopulaDensity lam u) volume (a n) (b n) :=
      hcont.intervalIntegrable_of_Icc (hab n).le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_of_le (hab n).le] at hftc
    rw [← hftc, ofReal_integral_eq_lintegral_ofReal hint.1
      (Eventually.of_forall fun v ↦ pdCopulaDensity_nonneg lam u v)]
  let F : ℕ → ℝ → ℝ≥0∞ := fun n ↦
    (Set.Ioc (a n) (b n)).indicator fun v ↦ ENNReal.ofReal (pdCopulaDensity lam u v)
  have hF_meas : ∀ n, Measurable (F n) := fun n ↦
    (ENNReal.measurable_ofReal.comp ((measurable_pdCopulaDensity lam).comp
      (measurable_const.prodMk measurable_id))).indicator measurableSet_Ioc
  have hF_mono : Monotone F := fun m n hmn v ↦ by
    dsimp [F]; by_cases hv : v ∈ Set.Ioc (a m) (b m)
    · simp [hv, (⟨(hanti_a hmn).trans_lt hv.1, hv.2.trans (hmono_b hmn)⟩ : v ∈ Set.Ioc (a n) (b n))]
    · simp [hv]
  have ha_tend0 : Tendsto (fun n : ℕ ↦ (y - a₀) / ((n : ℝ) + 3)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := y - a₀)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ha_tend : Tendsto a atTop (𝓝[>] a₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [a] using tendsto_const_nhds.add ha_tend0) (Eventually.of_forall ha_gt)
  have hb_tend : Tendsto b atTop (𝓝[<] y) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [b] using tendsto_const_nhds.sub ha_tend0) (Eventually.of_forall hb_lt)
  have hF_sup : ⨆ n, F n =
      (Set.Ioo a₀ y).indicator fun v ↦ ENNReal.ofReal (pdCopulaDensity lam u v) := by
    ext v; rw [iSup_apply]
    by_cases hv : v ∈ Set.Ioo a₀ y
    · obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp
        (ha_tend.eventually (nhdsWithin_le_nhds (gt_mem_nhds hv.1)))
      obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp
        (hb_tend.eventually (nhdsWithin_le_nhds (lt_mem_nhds hv.2)))
      have hv_mem : v ∈ Set.Ioc (a (max n₁ n₂)) (b (max n₁ n₂)) :=
        ⟨hn₁ _ (le_max_left _ _), (hn₂ _ (le_max_right _ _)).le⟩
      rw [Set.indicator_of_mem hv]
      exact le_antisymm (iSup_le fun n ↦ Set.indicator_le_self _ _ v)
        ((le_iSup (fun n ↦ F n v) (max n₁ n₂)).trans_eq' (by simp [F, hv_mem]))
    · have h0 : ∀ n, F n v = 0 := fun n ↦ Set.indicator_of_notMem
        (fun (hm : v ∈ Set.Ioc (a n) (b n)) ↦
          hv ⟨(ha_gt n).trans_le hm.1.le, hm.2.trans_lt (hb_lt n)⟩) _
      simp [Set.indicator_of_notMem hv, h0]
  have hsup_int := lintegral_iSup' (μ := volume) (fun n ↦ (hF_meas n).aemeasurable)
    (Eventually.of_forall fun v m n hmn ↦ hF_mono hmn v)
  have hsup_eq : (∫⁻ v : ℝ, ⨆ n, F n v ∂volume) =
      ∫⁻ v in Set.Ioo a₀ y, ENNReal.ofReal (pdCopulaDensity lam u v) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioo]
    exact lintegral_congr fun v ↦ by rw [← iSup_apply, hF_sup]
  rw [hsup_eq, iSup_congr fun n ↦ lintegral_indicator measurableSet_Ioc _] at hsup_int
  have hlim_lhs : Tendsto
      (fun n ↦ ∫⁻ v in Set.Ioc (a n) (b n), ENNReal.ofReal (pdCopulaDensity lam u v) ∂volume)
      atTop (𝓝 (∫⁻ v in Set.Ioo a₀ y, ENNReal.ofReal (pdCopulaDensity lam u v) ∂volume)) := by
    rw [hsup_int]
    refine tendsto_atTop_iSup fun m n hmn ↦ ?_
    simp_rw [← lintegral_indicator measurableSet_Ioc]; exact lintegral_mono (hF_mono hmn)
  have hlim_a : Tendsto (fun n ↦ pdCondCdf lam u (a n)) atTop (𝓝 (pdCondCdf lam u a₀)) :=
    ((pdCondCdf_continuousWithinAt_right lam u a₀).tendsto.mono_left
      (nhdsWithin_mono a₀ Ioi_subset_Ici_self)).comp ha_tend
  have hlim_b : Tendsto (fun n ↦ pdCondCdf lam u (b n)) atTop (𝓝 (pdCondCdf lam u y)) := by
    rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · rw [(isUnitCdf_pdCondCdf lam u).eq_one_of_one_le le_rfl]
      exact (tendsto_pdCondCdf_nhdsLT_one lam hu).comp hb_tend
    · obtain ⟨hy_mem, hy_lt⟩ := pdGen_add_lt_of_gt_pdLowerThresh hu ⟨hy.1, hy1⟩
      exact (hasDerivAt_pdCondCdf_right lam hu hy_mem hy_lt).continuousAt.tendsto.comp
        (hb_tend.mono_right nhdsWithin_le_nhds)
  have hlim_rhs : Tendsto (fun n ↦ ENNReal.ofReal (pdCondCdf lam u (b n) - pdCondCdf lam u (a n)))
      atTop (𝓝 (ENNReal.ofReal (pdCondCdf lam u y - pdCondCdf lam u a₀))) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto).comp (hlim_b.sub hlim_a)
  simp_rw [hsub_int] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private theorem pdCondCdf_eq_zero_of_le_pdLowerThresh {lam u y : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hy : y ≤ pdLowerThresh lam u) (hlam : lam ≤ 0) :
    pdCondCdf lam u y = 0 := by
  rcases lt_or_ge y 0 with hy0 | hy0
  · exact (isUnitCdf_pdCondCdf lam u).eq_zero_of_lt_zero hy0
  · rcases eq_or_lt_of_le hy0 with rfl | hy_pos
    · simp [pdCondCdf_def, not_le.mpr hu.1, not_le.mpr hu.2]
    · have hlt1 : -1 < lam := by
        by_contra hle; push Not at hle
        have h0 : pdLowerThresh lam u = 0 := ite_eq_right (not_lt.mpr hle)
        linarith
      have hy_lt1 : y < 1 := hy.trans_lt (pdLowerThresh_mem_Ico hu).2
      have hge := one_div_le_pdGen_add_of_le hlt1 hu hy_pos
        (by simpa [pdLowerThresh, hlt1] using hy)
      have hle_sum : pdGenZero lam ≤ (pdGen lam u + pdGen lam y : EReal) := by
        rw [pdGenZero_of_lt hlt1, ← EReal.coe_add, EReal.coe_le_coe_iff]; exact hge
      rcases lt_or_eq_of_le hle_sum with hgt | heq
      · simp [pdCondCdf_def, not_lt.mpr hy_pos.le, not_le.mpr hy_lt1, not_le.mpr hu.1,
          not_le.mpr hu.2, hy_pos.ne', hgt]
      · simp [pdCondCdf_def, not_lt.mpr hy_pos.le, not_le.mpr hy_lt1, not_le.mpr hu.1,
          not_le.mpr hu.2, hy_pos.ne', ← heq, hlam.not_gt]

private theorem pdCondCdf_eq_zero_of_lt_zeroCurveY {lam u y : ℝ} (hlam : 0 < lam)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hy : y < pdZeroCurveY lam u) :
    pdCondCdf lam u y = 0 := by
  have hlt1 : (-1 : ℝ) < lam := by linarith
  rcases lt_or_ge y 0 with hy0 | hy0
  · exact (isUnitCdf_pdCondCdf lam u).eq_zero_of_lt_zero hy0
  · rcases eq_or_lt_of_le hy0 with rfl | hy_pos
    · simp [pdCondCdf_def, not_le.mpr hu.1, not_le.mpr hu.2]
    · have hy_lt1 : y < 1 := hy.trans (pdZeroCurveY_spec hlt1 hu).1.2
      have hlt_add := one_div_lt_pdGen_add_of_lt hlt1 hu hy_pos hy
      have hgt : pdGenZero lam < (pdGen lam u + pdGen lam y : EReal) := by
        rw [pdGenZero_of_lt hlt1, ← EReal.coe_add, EReal.coe_lt_coe_iff]; exact hlt_add
      simp [pdCondCdf_def, not_lt.mpr hy_pos.le, not_le.mpr hy_lt1, not_le.mpr hu.1,
        not_le.mpr hu.2, hy_pos.ne', hgt]

private theorem lintegral_pdCopulaDensity_Iic (lam : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (y : ℝ) :
    ∫⁻ v in Set.Iic y, ENNReal.ofReal (pdCopulaDensity lam u v) ∂volume =
      if 0 < lam then
        ENNReal.ofReal (if pdZeroCurveY lam u ≤ y then pdCondCdf lam u y - (1 - u ^ lam) else 0)
      else ENNReal.ofReal (pdCondCdf lam u y) := by
  by_cases hy : y ≤ pdLowerThresh lam u
  · have hzero : ∫⁻ v in Set.Iic y, ENNReal.ofReal (pdCopulaDensity lam u v) ∂volume = 0 :=
      setLIntegral_eq_zero measurableSet_Iic fun v (hv : v ≤ y) ↦ by
        simp [pdCopulaDensity_eq_zero_of_le_pdLowerThresh hu (hv.trans hy)]
    rw [hzero]
    by_cases hlam : 0 < lam
    · have ha0 : pdLowerThresh lam u = pdZeroCurveY lam u := ite_eq_left (by linarith)
      rw [ha0] at hy; simp only [hlam, ↓reduceIte]
      by_cases hy_ge : pdZeroCurveY lam u ≤ y
      · have heq : y = pdZeroCurveY lam u := le_antisymm hy hy_ge
        rw [ite_eq_left hy_ge, heq, ← ha0, pdCondCdf_pdLowerThresh lam hu, ite_eq_left hlam,
          sub_self, ENNReal.ofReal_zero]
      · simp [hy_ge]
    · simp [hlam, pdCondCdf_eq_zero_of_le_pdLowerThresh hu hy (not_lt.mp hlam)]
  · push Not at hy
    let y' : ℝ := min y 1
    have hy' : y' ∈ Set.Ioc (pdLowerThresh lam u) 1 :=
      ⟨lt_min hy (pdLowerThresh_mem_Ico hu).2, min_le_right _ _⟩
    have hae : (Set.Iic y).indicator (fun v ↦ ENNReal.ofReal (pdCopulaDensity lam u v)) =ᵐ[volume]
        (Set.Ioo (pdLowerThresh lam u) y').indicator
          (fun v ↦ ENNReal.ofReal (pdCopulaDensity lam u v)) := by
      filter_upwards [ae_iff.mpr (by simp : volume {v : ℝ | ¬ v ≠ y'} = 0)] with v hv
      by_cases hv_le : v ≤ y
      · rw [Set.indicator_of_mem hv_le]
        by_cases hva : v ≤ pdLowerThresh lam u
        · rw [Set.indicator_of_notMem (fun (hm : v ∈ Set.Ioo (pdLowerThresh lam u) y') ↦
            hva.not_gt hm.1), pdCopulaDensity_eq_zero_of_le_pdLowerThresh hu hva,
            ENNReal.ofReal_zero]
        · push Not at hva
          by_cases hv1 : 1 ≤ v
          · rw [Set.indicator_of_notMem (fun (hm : v ∈ Set.Ioo (pdLowerThresh lam u) y') ↦
              (hm.2.trans_le (min_le_right y 1)).not_ge hv1)]
            simp [pdCopulaDensity_def, not_lt.mpr hv1]
          · push Not at hv1
            have hvy' : v < y' := lt_of_le_of_ne (le_min hv_le hv1.le) hv
            rw [Set.indicator_of_mem (⟨hva, hvy'⟩ : v ∈ Set.Ioo (pdLowerThresh lam u) y')]
      · rw [Set.indicator_of_notMem hv_le,
          Set.indicator_of_notMem fun (hm : v ∈ Set.Ioo (pdLowerThresh lam u) y') ↦
            hv_le (hm.2.le.trans (min_le_left y 1))]
    rw [← lintegral_indicator measurableSet_Iic, lintegral_congr_ae hae,
      lintegral_indicator measurableSet_Ioo, lintegral_pdCopulaDensity_Ioo lam hu hy',
      pdCondCdf_pdLowerThresh lam hu]
    have hcdf_eq : pdCondCdf lam u y' = pdCondCdf lam u y := by
      rcases le_total y 1 with hy1 | hy1
      · dsimp [y']; rw [min_eq_left hy1]
      · dsimp [y']; rw [min_eq_right hy1, (isUnitCdf_pdCondCdf lam u).eq_one_of_one_le le_rfl,
          (isUnitCdf_pdCondCdf lam u).eq_one_of_one_le hy1]
    rw [hcdf_eq]
    by_cases hlam : 0 < lam
    · have ha0 : pdLowerThresh lam u = pdZeroCurveY lam u := ite_eq_left (by linarith)
      simp [hlam, ha0 ▸ hy.le]
    · simp [hlam]

private theorem lintegral_pdCopulaDensity_univ (lam : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ v : ℝ, ENNReal.ofReal (pdCopulaDensity lam u v) ∂volume =
      ENNReal.ofReal (if 0 < lam then u ^ lam else 1) := by
  have hae : (fun v ↦ ENNReal.ofReal (pdCopulaDensity lam u v)) =ᵐ[volume]
      (Set.Iic (1 : ℝ)).indicator (fun v ↦ ENNReal.ofReal (pdCopulaDensity lam u v)) := by
    filter_upwards with v
    by_cases hv : v ≤ 1
    · rw [Set.indicator_of_mem hv]
    · rw [Set.indicator_of_notMem hv]; simp [pdCopulaDensity_def, not_lt.mpr (not_le.mp hv).le]
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Iic,
    lintegral_pdCopulaDensity_Iic lam hu 1, (isUnitCdf_pdCondCdf lam u).eq_one_of_one_le le_rfl]
  by_cases hlam : 0 < lam
  · simp [hlam, (pdZeroCurveY_spec (by linarith) hu).1.2.le]
  · simp [hlam]

private theorem integral_rpow_unit {lam : ℝ} (hlam : 0 < lam) :
    ∫ u in (0 : ℝ)..1, u ^ lam = 1 / (lam + 1) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ lam) (Set.Icc 0 1) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hlam.le
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x ^ (lam + 1) / (lam + 1)) (u ^ lam) u := fun u _ ↦ by
    have hd := Real.hasDerivAt_rpow_const (x := u) (p := lam + 1) (Or.inr (by linarith))
    convert hd.div_const (lam + 1) using 1
    have h1 : lam + 1 ≠ 0 := by linarith
    rw [add_sub_cancel_right]; field_simp [h1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc zero_le_one),
    Real.one_rpow, Real.zero_rpow (by linarith : lam + 1 ≠ 0), zero_div, sub_zero]

/-- Total mass of `pdACMeasure lam`: $1 / (\lambda + 1)$ when $\lambda > 0$ and $1$ when
$\lambda \le 0$. -/
theorem pdACMeasure_univ (lam : ℝ) :
    pdACMeasure lam Set.univ = ENNReal.ofReal (if 0 < lam then 1 / (lam + 1) else 1) := by
  rw [pdACMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    Measure.volume_eq_prod,
    lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (pdCopulaDensity lam p.1 p.2))
      (ENNReal.measurable_ofReal.comp (measurable_pdCopulaDensity lam)).aemeasurable]
  have houter : (fun u : ℝ ↦ ∫⁻ v : ℝ, ENNReal.ofReal (pdCopulaDensity lam u v) ∂volume) =
      (Set.Ioo (0 : ℝ) 1).indicator
        (fun u : ℝ ↦ ENNReal.ofReal (if 0 < lam then u ^ lam else 1)) := by
    ext u; by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu, lintegral_pdCopulaDensity_univ lam hu]
    · rw [Set.indicator_of_notMem hu, ← setLIntegral_univ,
        setLIntegral_eq_zero MeasurableSet.univ fun v _ ↦ by simp [pdCopulaDensity_def, hu]]
  rw [houter, lintegral_indicator measurableSet_Ioo]
  by_cases hlam : 0 < lam
  · simp only [hlam, ↓reduceIte]; rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hint : IntegrableOn (fun u : ℝ ↦ u ^ lam) (Set.Ioc 0 1) :=
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hlam.le).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hnn : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), 0 ≤ u ^ lam := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact Real.rpow_nonneg hu.1.le lam
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le
      zero_le_one, integral_rpow_unit hlam]
  · simp only [hlam, ↓reduceIte, ENNReal.ofReal_one, setLIntegral_one, Real.volume_Ioo, sub_zero]

/-- Total mass of `pdSingularMeasure lam`: $\lambda / (\lambda + 1)$ when $\lambda > 0$ and $0$
when $\lambda \le 0$. -/
theorem pdSingularMeasure_univ (lam : ℝ) :
    pdSingularMeasure lam Set.univ = ENNReal.ofReal (if 0 < lam then lam / (lam + 1) else 0) := by
  rw [pdSingularMeasure_def]
  split_ifs with hlam
  · have hγ : Measurable (fun u : ℝ ↦ (u, pdZeroCurveY lam u)) :=
      measurable_id.prodMk (measurable_pdZeroCurveY lam)
    rw [Measure.map_apply hγ MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hpow_int : IntervalIntegrable (fun u : ℝ ↦ u ^ lam) volume 0 1 :=
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hlam.le).intervalIntegrable_of_Icc zero_le_one
    have hint : IntegrableOn (fun u : ℝ ↦ 1 - u ^ lam) (Set.Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_const.sub hpow_int)
    have hnn : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), 0 ≤ 1 - u ^ lam := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact sub_nonneg.mpr (Real.rpow_le_one hu.1.le hu.2 hlam.le)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le
      zero_le_one, intervalIntegral.integral_sub intervalIntegrable_const hpow_int,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, integral_rpow_unit hlam]
    have halg : 1 - 1 / (lam + 1) = lam / (lam + 1) := by
      have h1 : lam + 1 ≠ 0 := by linarith
      field_simp [h1]; ring
    rw [halg]
  · simp

private theorem isProbabilityMeasure_pdAC_add_singular (lam : ℝ) :
    IsProbabilityMeasure (pdACMeasure lam + pdSingularMeasure lam) := by
  refine ⟨?_⟩
  rw [add_apply, pdACMeasure_univ, pdSingularMeasure_univ]
  by_cases hlam : 0 < lam
  · simp only [hlam, ↓reduceIte]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum : 1 / (lam + 1) + lam / (lam + 1) = 1 := by
      have hne : lam + 1 ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [hsum, ENNReal.ofReal_one]
  · simp [hlam]

/-- Exact Lebesgue-decomposition equality for the bivariate power-divergence copula measure:
`(pdCopula lam).measure = pdACMeasure lam + pdSingularMeasure lam` for all
$\lambda \in \mathbb{R}$. -/
theorem pdCopula_measure_eq_add (lam : ℝ) :
    (pdCopula lam).measure = pdACMeasure lam + pdSingularMeasure lam := by
  have hprob : IsProbabilityMeasure (pdACMeasure lam + pdSingularMeasure lam) :=
    isProbabilityMeasure_pdAC_add_singular lam
  symm; rw [Copula.eq_measure_iff_jointCdf]
  intro x y; rw [jointCdf_def, measureReal_def, add_apply]
  let A : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ Set.Iic x
  have hA_meas : MeasurableSet A := measurableSet_Ioo.inter measurableSet_Iic
  have hAC : pdACMeasure lam (Set.Iic x ×ˢ Set.Iic y) =
      ∫⁻ u in A, ∫⁻ v in Set.Iic y, ENNReal.ofReal (pdCopulaDensity lam u v) ∂volume ∂volume := by
    rw [pdACMeasure_def, withDensity_apply _ (measurableSet_Iic.prod measurableSet_Iic),
      Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (pdCopulaDensity lam p.1 p.2))
        (ENNReal.measurable_ofReal.comp (measurable_pdCopulaDensity lam)).aemeasurable,
      ← lintegral_indicator measurableSet_Iic, ← lintegral_indicator hA_meas]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · simp only [Set.indicator, A, mem_inter_iff, mem_Iic, hu, true_and]
    · have h0 : ∫⁻ v in Set.Iic y, ENNReal.ofReal (pdCopulaDensity lam u v) ∂volume = 0 :=
        setLIntegral_eq_zero measurableSet_Iic fun v _ ↦ by simp [pdCopulaDensity_def, hu]
      simp [Set.indicator, A, hu, h0]
  have hsum : pdACMeasure lam (Set.Iic x ×ˢ Set.Iic y) +
      pdSingularMeasure lam (Set.Iic x ×ˢ Set.Iic y) =
      ∫⁻ u in A, ENNReal.ofReal (pdCondCdf lam u y) ∂volume := by
    rw [hAC]
    by_cases hlam : 0 < lam
    · have hAC' : (∫⁻ u in A, ∫⁻ v in Set.Iic y,
          ENNReal.ofReal (pdCopulaDensity lam u v) ∂volume ∂volume) =
          ∫⁻ u in A, ENNReal.ofReal (if pdZeroCurveY lam u ≤ y
            then pdCondCdf lam u y - (1 - u ^ lam) else 0) ∂volume :=
        setLIntegral_congr_fun hA_meas fun u hu ↦ by
          rw [lintegral_pdCopulaDensity_Iic lam hu.1 y, ite_eq_left hlam]
      let γ : ℝ → ℝ × ℝ := fun u ↦ (u, pdZeroCurveY lam u)
      have hγ : Measurable γ := measurable_id.prodMk (measurable_pdZeroCurveY lam)
      let B : Set ℝ := {u : ℝ | pdZeroCurveY lam u ≤ y}
      have hB_meas : MeasurableSet B :=
        measurableSet_le (measurable_pdZeroCurveY lam) measurable_const
      have hpre_meas : MeasurableSet (γ ⁻¹' (Set.Iic x ×ˢ Set.Iic y)) :=
        (measurableSet_Iic.prod measurableSet_Iic).preimage hγ
      have hS : pdSingularMeasure lam (Set.Iic x ×ˢ Set.Iic y) =
          ∫⁻ u in A, (if pdZeroCurveY lam u ≤ y then ENNReal.ofReal (1 - u ^ lam) else 0)
            ∂volume := by
        rw [pdSingularMeasure_def, ite_eq_left hlam,
          Measure.map_apply hγ (measurableSet_Iic.prod measurableSet_Iic),
          withDensity_apply _ hpre_meas, Measure.restrict_restrict hpre_meas]
        have hinter : γ ⁻¹' (Set.Iic x ×ˢ Set.Iic y) ∩ Set.Ioo (0 : ℝ) 1 = B ∩ A := by
          ext u; simp [γ, B, A]; tauto
        rw [hinter, ← Measure.restrict_restrict hB_meas, ← lintegral_indicator hB_meas]
        exact setLIntegral_congr_fun hA_meas fun u _ ↦ rfl
      have hmeas_ac : Measurable (fun u : ℝ ↦ ENNReal.ofReal (if pdZeroCurveY lam u ≤ y
          then pdCondCdf lam u y - (1 - u ^ lam) else 0)) :=
        ENNReal.measurable_ofReal.comp (Measurable.ite hB_meas
          ((measurable_pdCondCdf_left lam y).sub
            (measurable_const.sub (measurable_id.pow_const lam))) measurable_const)
      rw [hAC', hS, ← lintegral_add_left hmeas_ac]
      refine setLIntegral_congr_fun hA_meas fun u hu ↦ ?_
      by_cases hy : pdZeroCurveY lam u ≤ y
      · rw [ite_eq_left hy, ite_eq_left hy]
        have h1 : pdCondCdf lam u (pdZeroCurveY lam u) = 1 - u ^ lam := by
          simpa [pdLowerThresh, show (-1 : ℝ) < lam by linarith, hlam] using
            pdCondCdf_pdLowerThresh lam hu.1
        have hnn1 : 0 ≤ pdCondCdf lam u y - (1 - u ^ lam) :=
          sub_nonneg.mpr (h1 ▸ pdCondCdf_monotone_right lam u hy)
        have hnn2 : 0 ≤ 1 - u ^ lam := sub_nonneg.mpr (Real.rpow_le_one hu.1.1.le hu.1.2.le hlam.le)
        rw [← ENNReal.ofReal_add hnn1 hnn2, sub_add_cancel]
      · rw [ite_eq_right hy, ite_eq_right hy, add_zero, ENNReal.ofReal_zero,
          pdCondCdf_eq_zero_of_lt_zeroCurveY hlam hu.1 (lt_of_not_ge hy), ENNReal.ofReal_zero]
    · have hS0 : pdSingularMeasure lam (Set.Iic x ×ˢ Set.Iic y) = 0 := by
        rw [pdSingularMeasure_def, ite_eq_right hlam]; rfl
      rw [hS0, add_zero]
      exact setLIntegral_congr_fun hA_meas fun u hu ↦ by
        rw [lintegral_pdCopulaDensity_Iic lam hu.1 y, ite_eq_right hlam]
  rw [hsum]
  rcases le_or_gt x 0 with hx0 | hx0
  · have hA_emp : A = ∅ := Set.eq_empty_of_forall_notMem fun u hu ↦
      (hu.1.1.trans_le (hu.2.trans hx0)).false
    rw [hA_emp, setLIntegral_empty, ENNReal.toReal_zero, (pdCopula lam).cdf_of_nonpos_left hx0]
  · let x' : ℝ := min x 1
    have hx' : x' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min hx0.le zero_le_one, min_le_right x 1⟩
    have hA_ae : A =ᵐ[volume] Set.Ioc (0 : ℝ) x' := by
      rcases lt_or_ge x 1 with hx1 | hx1
      · have heq : A = Set.Ioc (0 : ℝ) x' := by
          ext u; simp only [A, x', min_eq_left hx1.le, mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
          exact ⟨fun ⟨⟨h0, _⟩, hx⟩ ↦ ⟨h0, hx⟩, fun ⟨h0, hx⟩ ↦ ⟨⟨h0, hx.trans_lt hx1⟩, hx⟩⟩
        rw [heq]
      · have heq : A = Set.Ioo (0 : ℝ) 1 := by
          ext u; simp only [A, mem_inter_iff, mem_Ioo, mem_Iic]
          exact ⟨And.left, fun hu ↦ ⟨hu, hu.2.le.trans hx1⟩⟩
        rw [heq, show x' = 1 from min_eq_right hx1]; exact Ioo_ae_eq_Ioc
    rw [Measure.restrict_congr_set hA_ae]
    have hint : IntegrableOn (fun u ↦ pdCondCdf lam u y) (Set.Ioc 0 x') :=
      IntegrableOn.of_bound measure_Ioc_lt_top
        (measurable_pdCondCdf_left lam y).aestronglyMeasurable 1 (Eventually.of_forall fun u ↦ by
          have hm := pdCondCdf_mem_Icc lam u y
          rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2)
    have hnn : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) x')), 0 ≤ pdCondCdf lam u y :=
      Eventually.of_forall fun u ↦ (pdCondCdf_mem_Icc lam u y).1
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ENNReal.toReal_ofReal (integral_nonneg fun u ↦ (pdCondCdf_mem_Icc lam u y).1),
      ← intervalIntegral.integral_of_le hx'.1,
      (isCopulaKernel_pdCondCdf lam).integral_eq_of_real hx' y,
      (pdCopula lam).cdf_def, (pdCopula lam).cdf_def]
    congr 1; ext
    simp only [Set.coe_projIcc, x', min_comm 1 x, min_comm 1 (min x 1), min_assoc, min_self]

/-- `pdACMeasure lam` is absolutely continuous with respect to planar Lebesgue measure `volume`.
-/
theorem pdACMeasure_absolutelyContinuous (lam : ℝ) : pdACMeasure lam ≪ volume :=
  pdACMeasure_def lam ▸ withDensity_absolutelyContinuous volume _

/-- `pdSingularMeasure lam` assigns measure zero to the complement of `pdZeroCurve lam`. -/
theorem pdSingularMeasure_compl_pdZeroCurve (lam : ℝ) :
    pdSingularMeasure lam (pdZeroCurve lam)ᶜ = 0 := by
  rw [pdSingularMeasure_def]
  split_ifs with hlam
  · let γ : ℝ → ℝ × ℝ := fun u ↦ (u, pdZeroCurveY lam u)
    have hγ : Measurable γ := measurable_id.prodMk (measurable_pdZeroCurveY lam)
    have hsub : γ ⁻¹' (pdZeroCurve lam)ᶜ ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun u ⟨hcomp, hu⟩ ↦ hcomp ?_
      obtain ⟨hy_mem, hgen⟩ := pdZeroCurveY_spec (by linarith : (-1 : ℝ) < lam) hu
      rw [pdZeroCurve_def, Set.mem_ofPred_eq]
      exact ⟨⟨hu.1.le, hu.2.le⟩, ⟨hy_mem.1.le, hy_mem.2.le⟩, by
        simpa [ite_eq_left (by linarith : (-1 : ℝ) < lam), γ] using hgen⟩
    rw [Measure.map_apply hγ (measurableSet_pdZeroCurve lam).compl,
      withDensity_apply _ ((measurableSet_pdZeroCurve lam).compl.preimage hγ),
      Measure.restrict_restrict ((measurableSet_pdZeroCurve lam).compl.preimage hγ),
      hsub, setLIntegral_empty]
  · rfl

/-- The zero curve `pdZeroCurve lam` has planar Lebesgue measure zero for every
$\lambda \in \mathbb{R}$. -/
theorem volume_pdZeroCurve (lam : ℝ) : volume (pdZeroCurve lam) = 0 := by
  rcases le_or_gt lam (-1) with hlam | hlam
  · exact measure_mono_null (pdZeroCurve_subset_copulaZeroSet lam)
      (volume_copulaZeroSet_pdCopula_of_le hlam)
  · rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_pdZeroCurve lam)]
    have hfiber : ∀ u : ℝ, volume (Prod.mk u ⁻¹' pdZeroCurve lam) = 0 := fun u ↦ by
      have hsub : (Prod.mk u ⁻¹' pdZeroCurve lam).Subsingleton := fun v₁ hv₁_mem v₂ hv₂_mem ↦ by
        rw [mem_preimage, pdZeroCurve_def, Set.mem_ofPred_eq] at hv₁_mem hv₂_mem
        rcases hv₁_mem with ⟨_, hv₁, hc₁⟩; rcases hv₂_mem with ⟨_, hv₂, hc₂⟩
        simp only [ite_eq_left hlam] at hc₁ hc₂
        exact (strictAntiOn_pdGen_Icc hlam).injOn hv₁ hv₂ (by linarith)
      exact hsub.measure_zero volume
    simp [hfiber]

/-- `pdSingularMeasure lam` is mutually singular with respect to planar Lebesgue measure `volume`.
-/
theorem pdSingularMeasure_mutuallySingular (lam : ℝ) : pdSingularMeasure lam ⟂ₘ volume :=
  ⟨(pdZeroCurve lam)ᶜ, (measurableSet_pdZeroCurve lam).compl,
    pdSingularMeasure_compl_pdZeroCurve lam, by simpa using volume_pdZeroCurve lam⟩

/-- When $\lambda \le 0$, `(pdCopula lam).measure` equals `volume` with density
`pdCopulaDensity lam`. -/
theorem pdCopula_measure_withDensity_of_le {lam : ℝ} (hlam : lam ≤ 0) :
    (pdCopula lam).measure =
      volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (pdCopulaDensity lam p.1 p.2) := by
  rw [pdCopula_measure_eq_add, pdSingularMeasure_def, ite_eq_right hlam.not_gt, add_zero,
    pdACMeasure_def]

/-- When $\lambda \le 0$, `(pdCopula lam).measure` is absolutely continuous with respect to
planar Lebesgue measure `volume`. -/
theorem pdCopula_measure_absolutelyContinuous {lam : ℝ} (hlam : lam ≤ 0) :
    (pdCopula lam).measure ≪ volume :=
  pdCopula_measure_withDensity_of_le hlam ▸ withDensity_absolutelyContinuous volume _

/-- Exact Lebesgue singular part of `(pdCopula lam).measure` with respect to `volume`:
`(pdCopula lam).measure.singularPart volume = pdSingularMeasure lam`. -/
theorem pdCopula_measure_singularPart (lam : ℝ) :
    (pdCopula lam).measure.singularPart volume = pdSingularMeasure lam :=
  (Measure.eq_singularPart (ENNReal.measurable_ofReal.comp (measurable_pdCopulaDensity lam))
    (pdSingularMeasure_mutuallySingular lam)
    ((pdCopula_measure_eq_add lam).trans (add_comm _ _))).symm

/-- Exact absolutely continuous part of `(pdCopula lam).measure` with respect to `volume`:
`volume.withDensity ((pdCopula lam).measure.rnDeriv volume) = pdACMeasure lam`. -/
theorem withDensity_pdCopula_measure_rnDeriv (lam : ℝ) :
    volume.withDensity ((pdCopula lam).measure.rnDeriv volume) = pdACMeasure lam :=
  (Measure.eq_withDensity_rnDeriv (ENNReal.measurable_ofReal.comp (measurable_pdCopulaDensity lam))
    (pdSingularMeasure_mutuallySingular lam)
    ((pdCopula_measure_eq_add lam).trans (add_comm _ _))).symm

/-- Almost-everywhere identification of `(pdCopula lam).measure.rnDeriv volume` with
`fun p ↦ ENNReal.ofReal (pdCopulaDensity lam p.1 p.2)`. -/
theorem pdCopula_measure_rnDeriv_ae_eq (lam : ℝ) :
    (pdCopula lam).measure.rnDeriv volume =ᵐ[volume]
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (pdCopulaDensity lam p.1 p.2) :=
  (Measure.eq_rnDeriv (ENNReal.measurable_ofReal.comp (measurable_pdCopulaDensity lam))
    (pdSingularMeasure_mutuallySingular lam)
    ((pdCopula_measure_eq_add lam).trans (add_comm _ _))).symm

/-- The singular part of `(pdCopula lam).measure` vanishes off `pdZeroCurve lam`. -/
theorem pdCopula_measure_singularPart_compl_pdZeroCurve (lam : ℝ) :
    ((pdCopula lam).measure.singularPart volume) (pdZeroCurve lam)ᶜ = 0 :=
  pdCopula_measure_singularPart lam ▸ pdSingularMeasure_compl_pdZeroCurve lam

/-- For $\lambda > 0$, the total C-measure of the singular part equals $\lambda / (\lambda + 1)$. -/
theorem pdCopula_measure_singularPart_univ_pos {lam : ℝ} (hlam : 0 < lam) :
    ((pdCopula lam).measure.singularPart volume).real Set.univ = lam / (lam + 1) := by
  rw [pdCopula_measure_singularPart, measureReal_def, pdSingularMeasure_univ, ite_eq_left hlam,
    ENNReal.toReal_ofReal (by positivity)]

/-- For $\lambda > 0$, the singular-part C-measure $\lambda / (\lambda + 1)$ lies in $(0, 1)$. -/
theorem pdCopula_measure_singularPart_univ_mem_Ioo {lam : ℝ} (hlam : 0 < lam) :
    ((pdCopula lam).measure.singularPart volume).real Set.univ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [pdCopula_measure_singularPart_univ_pos hlam]
  exact ⟨div_pos hlam (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- For $\lambda > 0$, `(pdCopula lam).measure` assigns C-measure $\lambda / (\lambda + 1)$ to
`pdZeroCurve lam`. -/
theorem pdCopula_measureReal_pdZeroCurve_pos {lam : ℝ} (hlam : 0 < lam) :
    ((pdCopula lam).measure).real (pdZeroCurve lam) = lam / (lam + 1) := by
  rw [pdCopula_measure_eq_add, measureReal_def, add_apply]
  have h1 : pdACMeasure lam (pdZeroCurve lam) = 0 :=
    pdACMeasure_absolutelyContinuous lam (volume_pdZeroCurve lam)
  have h2 : pdSingularMeasure lam (pdZeroCurve lam) = pdSingularMeasure lam Set.univ := by
    rw [← add_zero (pdSingularMeasure lam (pdZeroCurve lam)),
      ← pdSingularMeasure_compl_pdZeroCurve lam]
    exact measure_add_measure_compl (measurableSet_pdZeroCurve lam)
  rw [h1, zero_add, h2, pdSingularMeasure_univ, ite_eq_left hlam,
    ENNReal.toReal_ofReal (by positivity)]

/-- When $\lambda > 0$, `(pdCopula lam).measure` is not absolutely continuous with respect to
`volume`. -/
theorem not_pdCopula_measure_absolutelyContinuous {lam : ℝ} (hlam : 0 < lam) :
    ¬ ((pdCopula lam).measure ≪ volume) := fun hac ↦ by
  have hpos := (pdCopula_measure_singularPart_univ_mem_Ioo hlam).1
  rw [Measure.singularPart_eq_zero_of_ac hac] at hpos; simp at hpos

/-- Planar Lebesgue integrability of `pdCopulaDensity lam` for every $\lambda \in \mathbb{R}$. -/
theorem integrable_pdCopulaDensity (lam : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ pdCopulaDensity lam p.1 p.2) volume := by
  refine ⟨(measurable_pdCopulaDensity lam).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (f := fun p : ℝ × ℝ ↦ pdCopulaDensity lam p.1 p.2)
    (Eventually.of_forall fun p ↦ pdCopulaDensity_nonneg lam p.1 p.2), ← setLIntegral_univ,
    ← withDensity_apply _ MeasurableSet.univ, ← pdACMeasure_def, pdACMeasure_univ]
  exact ENNReal.ofReal_lt_top

/-- Total planar Lebesgue integral of `pdCopulaDensity lam`: $1 / (\lambda + 1)$ for $\lambda > 0$
and $1$ for $\lambda \le 0$. -/
theorem integral_pdCopulaDensity_eq (lam : ℝ) :
    ∫ p : ℝ × ℝ, pdCopulaDensity lam p.1 p.2 = if 0 < lam then 1 / (lam + 1) else 1 := by
  have hof : ENNReal.ofReal (∫ p : ℝ × ℝ, pdCopulaDensity lam p.1 p.2) =
      ENNReal.ofReal (if 0 < lam then 1 / (lam + 1) else 1) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_pdCopulaDensity lam)
      (Eventually.of_forall fun p ↦ pdCopulaDensity_nonneg lam p.1 p.2), ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, ← pdACMeasure_def, pdACMeasure_univ]
  have hlhs : 0 ≤ ∫ p : ℝ × ℝ, pdCopulaDensity lam p.1 p.2 :=
    integral_nonneg fun p : ℝ × ℝ ↦ pdCopulaDensity_nonneg lam p.1 p.2
  have hrhs : 0 ≤ if 0 < lam then 1 / (lam + 1) else (1 : ℝ) := by split_ifs <;> positivity
  exact (ENNReal.ofReal_eq_ofReal_iff hlhs hrhs).mp hof

/-- For $\lambda > 0$, `pdCopulaDensity lam` integrates over $\mathbb{R}^2$ to
$1 / (\lambda + 1)$. -/
theorem integral_pdCopulaDensity_pos {lam : ℝ} (hlam : 0 < lam) :
    ∫ p : ℝ × ℝ, pdCopulaDensity lam p.1 p.2 = 1 / (lam + 1) := by
  rw [integral_pdCopulaDensity_eq, ite_eq_left hlam]

/-- For $\lambda \le 0$, `pdCopulaDensity lam` integrates over $\mathbb{R}^2$ to $1$. -/
theorem integral_pdCopulaDensity_of_le {lam : ℝ} (hlam : lam ≤ 0) :
    ∫ p : ℝ × ℝ, pdCopulaDensity lam p.1 p.2 = 1 := by
  rw [integral_pdCopulaDensity_eq, ite_eq_right hlam.not_gt]

/-- For $\lambda \le 0$, `(pdCopula lam).measure` is absolutely continuous with respect to `volume`
with density `pdCopulaDensity lam` integrating to $1$; for $\lambda > 0$, `(pdCopula lam).measure`
is not absolutely continuous with respect to `volume`, its singular part is supported on
`pdZeroCurve lam` with total C-measure $\lambda / (\lambda + 1) \in (0, 1)$, and
`pdCopulaDensity lam` integrates to $1 / (\lambda + 1)$. -/
theorem thm_absolutely_continuous :
    (∀ lam ≤ (0 : ℝ),
      (pdCopula lam).measure ≪ volume ∧
      (pdCopula lam).measure =
        volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (pdCopulaDensity lam p.1 p.2)) ∧
      ∫ p : ℝ × ℝ, pdCopulaDensity lam p.1 p.2 = 1) ∧
    (∀ lam : ℝ, 0 < lam →
      ¬ ((pdCopula lam).measure ≪ volume) ∧
      ((pdCopula lam).measure.singularPart volume) (pdZeroCurve lam)ᶜ = 0 ∧
      ((pdCopula lam).measure.singularPart volume).real Set.univ = lam / (lam + 1) ∧
      ((pdCopula lam).measure.singularPart volume).real Set.univ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∫ p : ℝ × ℝ, pdCopulaDensity lam p.1 p.2 = 1 / (lam + 1)) :=
  ⟨fun _ hlam ↦ ⟨pdCopula_measure_absolutelyContinuous hlam,
      pdCopula_measure_withDensity_of_le hlam, integral_pdCopulaDensity_of_le hlam⟩,
   fun _ hlam ↦ ⟨not_pdCopula_measure_absolutelyContinuous hlam,
      pdCopula_measure_singularPart_compl_pdZeroCurve _,
      pdCopula_measure_singularPart_univ_pos hlam,
      pdCopula_measure_singularPart_univ_mem_Ioo hlam,
      integral_pdCopulaDensity_pos hlam⟩⟩

end Papers.arxiv_2510_06177
