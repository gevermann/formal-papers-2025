module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subarna Bhattacharjee, Aninda Kumar Nanda,
   Subhashree Patra, "Use of copula functions in error assessment due to deviation from
   dependence assumption", arXiv:2503.21286v1, https://arxiv.org/abs/2503.21286. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21286.Foundations

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Independence and Farlie–Gumbel–Morgenstern Copula Families (Sections 3.1–3.2)

This module formalizes Sections 3.1–3.2 of `arXiv:2503.21286` (compiled lines 228–260), proving
stochastic ordering comparisons (`≤_rhr`, `≤_hr`, `≤_mrl`, `≤_st`) and sharp odd-dimension and
bivariate hazard-rate scopes for the independence copula `C_1` and the Farlie–Gumbel–Morgenstern
(FGM) copula `C_2`:

- **Section 3.1 (`C_1`, Independence)**: equality of dependent and independent system laws, unit
  ratios, and vanishing survival relative errors.
- **Section 3.2 (`C_2`, Farlie–Gumbel–Morgenstern)**: `d`-dimensional parallel RHR/ST ordering,
  even- and repaired odd-dimension series HR/MRL/ST ordering (with a `d = 3, θ = 1` odd-dimension
  witness), `C_2 / Ĉ_2` monotonicity for even `d`, and repaired `HazardRateLe M.seriesLaw
  M.parallelLaw` (`d = 2` nonpositive `θ` for arbitrary marginals and `d = 2` identical marginals
  for all `θ ∈ [-1, 1]`).

## Main declarations

- `Papers.«arxiv-2503.21286».indep_parallelLaw_eq`,
  `Papers.«arxiv-2503.21286».indep_seriesLaw_eq`,
  `Papers.«arxiv-2503.21286».indep_parallelCopulaRatio_eq_one`,
  `Papers.«arxiv-2503.21286».indep_seriesSurvivalCopulaRatio_eq_one`,
  `Papers.«arxiv-2503.21286».indep_seriesSurvivalRelError_eq_zero`,
  `Papers.«arxiv-2503.21286».indep_parallelSurvivalRelError_eq_zero`.
- `Papers.«arxiv-2503.21286».fgm_parallelCopulaRatio_antitoneOn`,
  `Papers.«arxiv-2503.21286».fgm_parallelCopulaRatio_monotoneOn`,
  `Papers.«arxiv-2503.21286».theorem_3_1_i_nonneg`,
  `Papers.«arxiv-2503.21286».theorem_3_1_i_nonpos`,
  `Papers.«arxiv-2503.21286».fgm_seriesSurvivalCopulaRatio_monotoneOn_of_even`,
  `Papers.«arxiv-2503.21286».fgm_seriesSurvivalCopulaRatio_antitoneOn_of_even`,
  `Papers.«arxiv-2503.21286».theorem_3_1_ii_even_nonneg`,
  `Papers.«arxiv-2503.21286».theorem_3_1_ii_even_nonpos`,
  `Papers.«arxiv-2503.21286».fgm_seriesSurvivalCopulaRatio_antitoneOn_of_odd`,
  `Papers.«arxiv-2503.21286».fgm_seriesSurvivalCopulaRatio_monotoneOn_of_odd`,
  `Papers.«arxiv-2503.21286».theorem_3_1_ii_odd_nonneg`,
  `Papers.«arxiv-2503.21286».theorem_3_1_ii_odd_nonpos`,
  `Papers.«arxiv-2503.21286».fgm_copula_div_survival_monotoneOn_of_even`,
  `Papers.«arxiv-2503.21286».theorem_3_2_fgm_biv_nonpos_hr`,
  `Papers.«arxiv-2503.21286».theorem_3_2_fgm_biv_identical_hr`,
  `Papers.«arxiv-2503.21286».fgm_three_seriesSurvivalCopulaRatio_not_monotoneOn`.

## Source correspondence

- Section 3.1 (`main.tex` lines 228–229): `indep_parallelLaw_eq`–
  `indep_parallelSurvivalRelError_eq_zero`.
- Section 3.2 (`\label{fgm}`, Theorems 3.1–3.2): `theorem_3_1_i_nonneg`, `theorem_3_1_i_nonpos`,
  `theorem_3_1_ii_even_nonneg`, `theorem_3_1_ii_even_nonpos`, `theorem_3_1_ii_odd_nonneg`,
  `theorem_3_1_ii_odd_nonpos`, `fgm_copula_div_survival_monotoneOn_of_even`,
  `theorem_3_2_fgm_biv_nonpos_hr`, `theorem_3_2_fgm_biv_identical_hr`,
  `fgm_three_seriesSurvivalCopulaRatio_not_monotoneOn`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2503_21286

/-! ### 0. Shared Product and Hazard-Rate Ratio Helpers -/

section Helpers

private lemma prod_cdf_monotone {d : ℕ} [NeZero d] (M : DependentComponentModel d) :
    Monotone (fun t : ℝ ↦ ∏ i : Fin d, cdf (M.marginal i) t) := fun _ _ hst ↦
  Finset.prod_le_prod₀ (fun i _ ↦ cdf_nonneg (M.marginal i) _)
    fun i _ ↦ monotone_cdf (M.marginal i) hst

private lemma prod_survivalFun_antitone {d : ℕ} [NeZero d] (M : DependentComponentModel d) :
    Antitone (fun t : ℝ ↦ ∏ i : Fin d, survivalFun (M.marginal i) t) := fun _ _ hst ↦
  Finset.prod_le_prod₀ (fun i _ ↦ survivalFun_nonneg (M.marginal i) _)
    fun i _ ↦ antitone_survivalFun (M.marginal i) hst

private lemma prod_one_sub_cdf_antitone {d : ℕ} [NeZero d] (M : DependentComponentModel d) :
    Antitone (fun t : ℝ ↦ ∏ i : Fin d, (1 - cdf (M.marginal i) t)) := by
  simpa only [survivalFun_def] using prod_survivalFun_antitone M

private lemma prod_cdf_mem_Icc {d : ℕ} [NeZero d] (M : DependentComponentModel d) (t : ℝ) :
    (∏ i : Fin d, cdf (M.marginal i) t) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i _ ↦ cdf_nonneg (M.marginal i) t,
   Finset.prod_le_one₀ (fun i _ ↦ cdf_nonneg (M.marginal i) t)
     fun i _ ↦ cdf_le_one (M.marginal i) t⟩

private lemma prod_survivalFun_mem_Icc {d : ℕ} [NeZero d] (M : DependentComponentModel d) (t : ℝ) :
    (∏ i : Fin d, survivalFun (M.marginal i) t) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i _ ↦ survivalFun_nonneg (M.marginal i) t,
   Finset.prod_le_one₀ (fun i _ ↦ survivalFun_nonneg (M.marginal i) t)
     fun i _ ↦ survivalFun_le_one (M.marginal i) t⟩

private lemma hazardRateLe_series_parallel_of_monotoneOn_div {d : ℕ} [NeZero d]
    (M : DependentComponentModel d)
    (hmono : MonotoneOn (fun t : ℝ ↦ survivalFun M.parallelLaw t / survivalFun M.seriesLaw t)
      {t : ℝ | 0 ≤ t ∧ 0 < survivalFun M.seriesLaw t}) :
    HazardRateLe M.seriesLaw M.parallelLaw := by
  rw [hazardRateLe_iff]
  intro s t hs hst
  rcases (survivalFun_nonneg M.seriesLaw t).eq_or_lt with ht0 | ht_pos
  · rw [← ht0, zero_mul]
    exact mul_nonneg (survivalFun_nonneg M.seriesLaw s) (survivalFun_nonneg M.parallelLaw t)
  · have hs_pos : 0 < survivalFun M.seriesLaw s :=
      ht_pos.trans_le (antitone_survivalFun M.seriesLaw hst)
    have hdiv := hmono ⟨hs, hs_pos⟩ ⟨hs.trans hst, ht_pos⟩ hst
    rw [div_le_div_iff₀ hs_pos ht_pos] at hdiv
    linarith

end Helpers

/-! ### 1. Section 3.1: Independent Copula (`C_1`) -/

section IndependentCopula

variable {d : ℕ} [NeZero d] (M : DependentComponentModel d)

private lemma eq_of_forall_cdf_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ t : ℝ, cdf μ t = cdf ν t) : μ = ν := by
  refine Measure.ext_of_Iic μ ν fun t ↦ ?_
  have hr : μ.real (Set.Iic t) = ν.real (Set.Iic t) := by
    rw [← cdf_eq_real, ← cdf_eq_real, h t]
  rw [← ofReal_measureReal, ← ofReal_measureReal, hr]

/-- Under the independence copula `C_1`, the dependent parallel system law coincides with the
independent parallel system law. -/
theorem indep_parallelLaw_eq (hc : M.copula = MultivariateCopula.indep d) :
    M.parallelLaw = M.parallelIndepLaw := by
  refine eq_of_forall_cdf_eq fun t ↦ ?_
  rw [M.cdf_parallelLaw, M.cdf_parallelIndepLaw, hc, MultivariateCopula.indep_apply]
  simp only [coe_cdfUnit]

/-- Under the independence copula `C_1`, the dependent series system law coincides with the
independent series system law. -/
theorem indep_seriesLaw_eq (hc : M.copula = MultivariateCopula.indep d) :
    M.seriesLaw = M.seriesIndepLaw := by
  refine eq_of_forall_cdf_eq fun t ↦ ?_
  rw [M.cdf_seriesLaw, M.cdf_seriesIndepLaw, hc, MultivariateCopula.survival_indep,
    MultivariateCopula.indep_apply]
  simp only [M.coe_symm_cdfUnit]

/-- Under the independence copula `C_1`, the parallel copula ratio equals `1` wherever the
independent parallel CDF is positive. -/
theorem indep_parallelCopulaRatio_eq_one (hc : M.copula = MultivariateCopula.indep d)
    {t : ℝ} (hpos : 0 < ∏ i : Fin d, cdf (M.marginal i) t) :
    M.parallelCopulaRatio t = 1 := by
  rw [M.parallelCopulaRatio_def, hc, MultivariateCopula.indep_apply]
  simp only [coe_cdfUnit]
  exact div_self hpos.ne'

/-- Under the independence copula `C_1`, the series survival copula ratio equals `1` wherever the
independent series survival function is positive. -/
theorem indep_seriesSurvivalCopulaRatio_eq_one (hc : M.copula = MultivariateCopula.indep d)
    {t : ℝ} (hpos : 0 < ∏ i : Fin d, survivalFun (M.marginal i) t) :
    M.seriesSurvivalCopulaRatio t = 1 := by
  rw [M.seriesSurvivalCopulaRatio_def, hc, MultivariateCopula.survival_indep]
  simp only [MultivariateCopula.indep_apply, M.coe_symm_cdfUnit]
  exact div_self hpos.ne'

/-- Under the independence copula `C_1`, the series survival relative error vanishes everywhere. -/
theorem indep_seriesSurvivalRelError_eq_zero (hc : M.copula = MultivariateCopula.indep d)
    (t : ℝ) : M.seriesSurvivalRelError t = 0 := by
  rw [M.seriesSurvivalRelError_eq_copula, hc, MultivariateCopula.survival_indep,
    MultivariateCopula.indep_apply]
  simp only [M.coe_symm_cdfUnit, sub_self, zero_div]

/-- Under the independence copula `C_1`, the parallel survival relative error vanishes everywhere.
-/
theorem indep_parallelSurvivalRelError_eq_zero (hc : M.copula = MultivariateCopula.indep d)
    (t : ℝ) : M.parallelSurvivalRelError t = 0 := by
  rw [M.parallelSurvivalRelError_eq_copula, hc, MultivariateCopula.indep_apply]
  simp [coe_cdfUnit]

end IndependentCopula

/-! ### 2. Section 3.2: Farlie–Gumbel–Morgenstern Copula (`C_2`) -/

section FGMCopula

variable {d : ℕ} [d.AtLeastTwo] (M : DependentComponentModel d)

private lemma fgm_parallelCopulaRatio_eq {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hc : M.copula = MultivariateCopula.fgm θ hθ)
    {t : ℝ} (ht : 0 < ∏ i : Fin d, cdf (M.marginal i) t) :
    M.parallelCopulaRatio t = 1 + θ * ∏ i : Fin d, (1 - cdf (M.marginal i) t) := by
  rw [M.parallelCopulaRatio_def, hc, MultivariateCopula.fgm_apply]
  simp only [coe_cdfUnit]
  rw [mul_div_cancel_left₀ _ ht.ne']

/-- For the `d`-dimensional FGM copula (`d ≥ 2`) with parameter `θ ≥ 0`, the parallel copula ratio
`C_2(u(t)) / ∏ u_i(t)` is nonincreasing on `{t ≥ 0 | 0 < ∏ u_i(t)}`. -/
theorem fgm_parallelCopulaRatio_antitoneOn {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hθ0 : 0 ≤ θ)
    (hc : M.copula = MultivariateCopula.fgm θ hθ) :
    AntitoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} := by
  intro s hs t ht hst
  rw [fgm_parallelCopulaRatio_eq M hθ hc hs.2, fgm_parallelCopulaRatio_eq M hθ hc ht.2]
  have hanti := prod_one_sub_cdf_antitone M hst
  linarith [mul_le_mul_of_nonneg_left hanti hθ0]

/-- For the `d`-dimensional FGM copula (`d ≥ 2`) with parameter `θ ≤ 0`, the parallel copula ratio
`C_2(u(t)) / ∏ u_i(t)` is nondecreasing on `{t ≥ 0 | 0 < ∏ u_i(t)}`. -/
theorem fgm_parallelCopulaRatio_monotoneOn {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hθ0 : θ ≤ 0)
    (hc : M.copula = MultivariateCopula.fgm θ hθ) :
    MonotoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} := by
  intro s hs t ht hst
  rw [fgm_parallelCopulaRatio_eq M hθ hc hs.2, fgm_parallelCopulaRatio_eq M hθ hc ht.2]
  have hanti := prod_one_sub_cdf_antitone M hst
  linarith [mul_le_mul_of_nonpos_left hanti hθ0]

/-- Parallel system RHR and usual stochastic comparisons for the `d`-dimensional FGM copula
(`d ≥ 2`) when `θ ≥ 0`: `T_P^D ≤_rhr T_P^I` and `T_P^D ≤_st T_P^I`. -/
theorem theorem_3_1_i_nonneg {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hθ0 : 0 ≤ θ)
    (hc : M.copula = MultivariateCopula.fgm θ hθ) :
    RevHazardRateLe M.parallelLaw M.parallelIndepLaw ∧
      StochOrderLe M.parallelLaw M.parallelIndepLaw :=
  theorem_2_2_parallel_rhr_decr M (fgm_parallelCopulaRatio_antitoneOn M hθ hθ0 hc)

/-- Parallel system RHR and usual stochastic comparisons for the `d`-dimensional FGM copula
(`d ≥ 2`) when `θ ≤ 0`: `T_P^I ≤_rhr T_P^D` and `T_P^I ≤_st T_P^D`. -/
theorem theorem_3_1_i_nonpos {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hθ0 : θ ≤ 0)
    (hc : M.copula = MultivariateCopula.fgm θ hθ) :
    RevHazardRateLe M.parallelIndepLaw M.parallelLaw ∧
      StochOrderLe M.parallelIndepLaw M.parallelLaw :=
  theorem_2_2_parallel_rhr_incr M (fgm_parallelCopulaRatio_monotoneOn M hθ hθ0 hc)

private lemma fgm_seriesSurvivalCopulaRatio_eq {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hc : M.copula = MultivariateCopula.fgm θ hθ)
    {t : ℝ} (ht : 0 < ∏ i : Fin d, survivalFun (M.marginal i) t) :
    M.seriesSurvivalCopulaRatio t =
      1 + (-1 : ℝ) ^ d * θ * ∏ i : Fin d, cdf (M.marginal i) t := by
  rw [M.seriesSurvivalCopulaRatio_def, hc, MultivariateCopula.survival_fgm,
    MultivariateCopula.fgm_apply]
  have h1 : (∏ i : Fin d, ((unitInterval.symm (cdfUnit (M.marginal i) t) : unitInterval) : ℝ)) =
      ∏ i : Fin d, survivalFun (M.marginal i) t :=
    Finset.prod_congr rfl fun i _ ↦ M.coe_symm_cdfUnit i t
  have h2 : (∏ i : Fin d,
      (1 - ((unitInterval.symm (cdfUnit (M.marginal i) t) : unitInterval) : ℝ))) =
      ∏ i : Fin d, cdf (M.marginal i) t :=
    Finset.prod_congr rfl fun i _ ↦ by rw [M.coe_symm_cdfUnit, survivalFun_def]; ring
  rw [h1, h2, mul_div_cancel_left₀ _ ht.ne']

/-- For even `d ≥ 2` and `θ ≥ 0`, the FGM series survival copula ratio is nondecreasing on
`{t ≥ 0 | 0 < ∏ û_i(t)}`. -/
theorem fgm_seriesSurvivalCopulaRatio_monotoneOn_of_even (hd : Even d)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hθ0 : 0 ≤ θ)
    (hc : M.copula = MultivariateCopula.fgm θ hθ) :
    MonotoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} := by
  intro s hs t ht hst
  rw [fgm_seriesSurvivalCopulaRatio_eq M hθ hc hs.2,
    fgm_seriesSurvivalCopulaRatio_eq M hθ hc ht.2, hd.neg_one_pow, one_mul]
  linarith [mul_le_mul_of_nonneg_left (prod_cdf_monotone M hst) hθ0]

/-- For even `d ≥ 2` and `θ ≤ 0`, the FGM series survival copula ratio is nonincreasing on
`{t ≥ 0 | 0 < ∏ û_i(t)}`. -/
theorem fgm_seriesSurvivalCopulaRatio_antitoneOn_of_even (hd : Even d)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hθ0 : θ ≤ 0)
    (hc : M.copula = MultivariateCopula.fgm θ hθ) :
    AntitoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} := by
  intro s hs t ht hst
  rw [fgm_seriesSurvivalCopulaRatio_eq M hθ hc hs.2,
    fgm_seriesSurvivalCopulaRatio_eq M hθ hc ht.2, hd.neg_one_pow, one_mul]
  linarith [mul_le_mul_of_nonpos_left (prod_cdf_monotone M hst) hθ0]

/-- Series system HR, ST, and MRL comparisons for the FGM copula in even dimensions `d ≥ 2` when
`θ ≥ 0`: `T_S^I ≤_hr T_S^D` (with implied ST and MRL bounds). -/
theorem theorem_3_1_ii_even_nonneg (hd : Even d) {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hθ0 : 0 ≤ θ) (hc : M.copula = MultivariateCopula.fgm θ hθ) :
    HazardRateLe M.seriesIndepLaw M.seriesLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesIndepLaw M.seriesLaw) ∧
      (Integrable id M.seriesIndepLaw → Integrable id M.seriesLaw →
        0 < survivalFun M.seriesLaw 0 → MrlOrderLe M.seriesIndepLaw M.seriesLaw) :=
  theorem_2_3_series_hr_incr M (fgm_seriesSurvivalCopulaRatio_monotoneOn_of_even M hd hθ hθ0 hc)

/-- Series system HR, ST, and MRL comparisons for the FGM copula in even dimensions `d ≥ 2` when
`θ ≤ 0`: `T_S^D ≤_hr T_S^I` (with implied ST and MRL bounds). -/
theorem theorem_3_1_ii_even_nonpos (hd : Even d) {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hθ0 : θ ≤ 0) (hc : M.copula = MultivariateCopula.fgm θ hθ) :
    HazardRateLe M.seriesLaw M.seriesIndepLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesLaw M.seriesIndepLaw) ∧
      (Integrable id M.seriesLaw → Integrable id M.seriesIndepLaw →
        0 < survivalFun M.seriesIndepLaw 0 → MrlOrderLe M.seriesLaw M.seriesIndepLaw) :=
  theorem_2_3_series_hr_decr M (fgm_seriesSurvivalCopulaRatio_antitoneOn_of_even M hd hθ hθ0 hc)

/-- Repaired odd-dimension (`Odd d`) FGM series survival copula ratio for `θ ≥ 0`: because
`(-1)^d * θ = -θ ≤ 0`, the ratio is nonincreasing on `{t ≥ 0 | 0 < ∏ û_i(t)}`. -/
theorem fgm_seriesSurvivalCopulaRatio_antitoneOn_of_odd (hd : Odd d)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hθ0 : 0 ≤ θ)
    (hc : M.copula = MultivariateCopula.fgm θ hθ) :
    AntitoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} := by
  intro s hs t ht hst
  rw [fgm_seriesSurvivalCopulaRatio_eq M hθ hc hs.2,
    fgm_seriesSurvivalCopulaRatio_eq M hθ hc ht.2, hd.neg_one_pow]
  have hmono := prod_cdf_monotone M hst
  nlinarith

/-- Repaired odd-dimension (`Odd d`) FGM series survival copula ratio for `θ ≤ 0`: because
`(-1)^d * θ = -θ ≥ 0`, the ratio is nondecreasing on `{t ≥ 0 | 0 < ∏ û_i(t)}`. -/
theorem fgm_seriesSurvivalCopulaRatio_monotoneOn_of_odd (hd : Odd d)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hθ0 : θ ≤ 0)
    (hc : M.copula = MultivariateCopula.fgm θ hθ) :
    MonotoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} := by
  intro s hs t ht hst
  rw [fgm_seriesSurvivalCopulaRatio_eq M hθ hc hs.2,
    fgm_seriesSurvivalCopulaRatio_eq M hθ hc ht.2, hd.neg_one_pow]
  have hmono := prod_cdf_monotone M hst
  nlinarith

/-- Repaired odd-dimension series system comparisons for the FGM copula when `θ ≥ 0`:
`T_S^D ≤_hr T_S^I` (reversing the even-dimension sign). -/
theorem theorem_3_1_ii_odd_nonneg (hd : Odd d) {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hθ0 : 0 ≤ θ) (hc : M.copula = MultivariateCopula.fgm θ hθ) :
    HazardRateLe M.seriesLaw M.seriesIndepLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesLaw M.seriesIndepLaw) ∧
      (Integrable id M.seriesLaw → Integrable id M.seriesIndepLaw →
        0 < survivalFun M.seriesIndepLaw 0 → MrlOrderLe M.seriesLaw M.seriesIndepLaw) :=
  theorem_2_3_series_hr_decr M (fgm_seriesSurvivalCopulaRatio_antitoneOn_of_odd M hd hθ hθ0 hc)

/-- Repaired odd-dimension series system comparisons for the FGM copula when `θ ≤ 0`:
`T_S^I ≤_hr T_S^D` (reversing the even-dimension sign). -/
theorem theorem_3_1_ii_odd_nonpos (hd : Odd d) {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hθ0 : θ ≤ 0) (hc : M.copula = MultivariateCopula.fgm θ hθ) :
    HazardRateLe M.seriesIndepLaw M.seriesLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesIndepLaw M.seriesLaw) ∧
      (Integrable id M.seriesIndepLaw → Integrable id M.seriesLaw →
        0 < survivalFun M.seriesLaw 0 → MrlOrderLe M.seriesIndepLaw M.seriesLaw) :=
  theorem_2_3_series_hr_incr M (fgm_seriesSurvivalCopulaRatio_monotoneOn_of_odd M hd hθ hθ0 hc)

/-- For even `d ≥ 2` and any `θ ∈ [-1, 1]`, the ratio `C_2(u(t)) / Ĉ_2(1 - u(t))` is nondecreasing
on `{t ≥ 0 | 0 < survivalFun M.seriesLaw t}`. -/
theorem fgm_copula_div_survival_monotoneOn_of_even (hd : Even d)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hc : M.copula = MultivariateCopula.fgm θ hθ) :
    MonotoneOn
      (fun t : ℝ ↦
        M.copula (fun i ↦ cdfUnit (M.marginal i) t) /
          M.copula.survival (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) t)))
      {t : ℝ | 0 ≤ t ∧ 0 < survivalFun M.seriesLaw t} := by
  have hS_pos : ∀ {t : ℝ}, 0 < survivalFun M.seriesLaw t →
      0 < ∏ i : Fin d, survivalFun (M.marginal i) t := fun {t} ht ↦ by
    rw [M.survivalFun_seriesLaw, hc, MultivariateCopula.survival_fgm,
      MultivariateCopula.fgm_apply, hd.neg_one_pow, one_mul] at ht
    have h1 : (∏ i : Fin d, ((unitInterval.symm (cdfUnit (M.marginal i) t) : unitInterval) : ℝ)) =
        ∏ i : Fin d, survivalFun (M.marginal i) t :=
      Finset.prod_congr rfl fun i _ ↦ M.coe_symm_cdfUnit i t
    rw [h1] at ht
    have h2_nn : 0 ≤ 1 + θ * ∏ i : Fin d, (1 -
        ((unitInterval.symm (cdfUnit (M.marginal i) t) : unitInterval) : ℝ)) := by
      have hp := prod_cdf_mem_Icc M t
      have hpeq : (∏ i : Fin d, (1 -
          ((unitInterval.symm (cdfUnit (M.marginal i) t) : unitInterval) : ℝ))) =
          ∏ i : Fin d, cdf (M.marginal i) t :=
        Finset.prod_congr rfl fun i _ ↦ by rw [M.coe_symm_cdfUnit, survivalFun_def]; ring
      rw [hpeq]
      nlinarith [hθ.1, hθ.2, hp.1, hp.2]
    exact pos_of_mul_pos_left ht h2_nn
  have heval : ∀ {t : ℝ}, 0 < survivalFun M.seriesLaw t →
      M.copula (fun i ↦ cdfUnit (M.marginal i) t) /
          M.copula.survival (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) t)) =
        ((∏ i : Fin d, cdf (M.marginal i) t) *
            (1 + θ * ∏ i : Fin d, survivalFun (M.marginal i) t)) /
          ((∏ i : Fin d, survivalFun (M.marginal i) t) *
            (1 + θ * ∏ i : Fin d, cdf (M.marginal i) t)) := fun {t} ht ↦ by
    rw [hc, MultivariateCopula.fgm_apply, MultivariateCopula.survival_fgm,
      MultivariateCopula.fgm_apply, hd.neg_one_pow, one_mul]
    have hu_prod : (∏ i : Fin d, (cdfUnit (M.marginal i) t : ℝ)) =
        ∏ i : Fin d, cdf (M.marginal i) t :=
      Finset.prod_congr rfl fun i _ ↦ coe_cdfUnit (M.marginal i) t
    have hc_prod : (∏ i : Fin d, (1 - (cdfUnit (M.marginal i) t : ℝ))) =
        ∏ i : Fin d, survivalFun (M.marginal i) t :=
      Finset.prod_congr rfl fun i _ ↦ by rw [coe_cdfUnit, survivalFun_def]
    have hs_prod : (∏ i : Fin d,
        ((unitInterval.symm (cdfUnit (M.marginal i) t) : unitInterval) : ℝ)) =
        ∏ i : Fin d, survivalFun (M.marginal i) t :=
      Finset.prod_congr rfl fun i _ ↦ M.coe_symm_cdfUnit i t
    have h1s_prod : (∏ i : Fin d, (1 -
        ((unitInterval.symm (cdfUnit (M.marginal i) t) : unitInterval) : ℝ))) =
        ∏ i : Fin d, cdf (M.marginal i) t :=
      Finset.prod_congr rfl fun i _ ↦ by rw [M.coe_symm_cdfUnit, survivalFun_def]; ring
    rw [hu_prod, hc_prod, hs_prod, h1s_prod]
  intro s hs t ht hst
  dsimp only
  rw [heval hs.2, heval ht.2]
  set U₁ := ∏ i : Fin d, cdf (M.marginal i) s
  set U₂ := ∏ i : Fin d, cdf (M.marginal i) t
  set V₁ := ∏ i : Fin d, survivalFun (M.marginal i) s
  set V₂ := ∏ i : Fin d, survivalFun (M.marginal i) t
  have hU₁ : U₁ ∈ Set.Icc 0 1 := prod_cdf_mem_Icc M s
  have hU₂ : U₂ ∈ Set.Icc 0 1 := prod_cdf_mem_Icc M t
  have hV₁_pos : 0 < V₁ := hS_pos hs.2
  have hV₂_pos : 0 < V₂ := hS_pos ht.2
  have hV₁_le : V₁ ≤ 1 := (prod_survivalFun_mem_Icc M s).2
  have hV₂_le : V₂ ≤ 1 := (prod_survivalFun_mem_Icc M t).2
  have hU_le : U₁ ≤ U₂ := prod_cdf_monotone M hst
  have hV_le : V₂ ≤ V₁ := prod_survivalFun_antitone M hst
  have hU₂_lt1 : U₂ < 1 := by
    have hi : ∀ i : Fin d, 0 < survivalFun (M.marginal i) t := fun i ↦ by
      by_contra hle
      have h0 : survivalFun (M.marginal i) t = 0 :=
        le_antisymm (not_lt.mp hle) (survivalFun_nonneg _ _)
      have hprod0 : V₂ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
      linarith
    have hlt1 : ∀ i : Fin d, cdf (M.marginal i) t < 1 := fun i ↦ by
      have := hi i; rw [survivalFun_def] at this; linarith
    have hprod_lt1 : ∀ (S : Finset (Fin d)), S.Nonempty →
        (∀ i ∈ S, cdf (M.marginal i) t < 1) →
        ∏ i ∈ S, cdf (M.marginal i) t < 1 := fun S hS hlt ↦ by
      induction S using Finset.induction_on with
      | empty => exact absurd hS Finset.not_nonempty_empty
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha]
        rcases T.eq_empty_or_nonempty with rfl | hT
        · simpa using hlt a (Finset.mem_insert_self a ∅)
        · have ih' := ih hT fun i hi ↦ hlt i (Finset.mem_insert_of_mem hi)
          have ha_lt := hlt a (Finset.mem_insert_self a T)
          have ha_nn : 0 ≤ cdf (M.marginal a) t := cdf_nonneg _ _
          have hT_nn : 0 ≤ ∏ i ∈ T, cdf (M.marginal i) t :=
            Finset.prod_nonneg fun i _ ↦ cdf_nonneg _ _
          nlinarith
    exact hprod_lt1 Finset.univ Finset.univ_nonempty fun i _ ↦ hlt1 i
  have hU₁_lt1 : U₁ < 1 := hU_le.trans_lt hU₂_lt1
  have hden₂ : 0 < V₂ * (1 + θ * U₂) := mul_pos hV₂_pos (by nlinarith [hθ.1, hU₂.1])
  rcases hU₁.1.eq_or_lt with hU₁0 | hU₁_pos
  · rw [← hU₁0, zero_mul, zero_div]
    exact div_nonneg (mul_nonneg hU₂.1 (by nlinarith [hθ.1, hV₂_le])) hden₂.le
  · have hU₂_pos : 0 < U₂ := hU₁_pos.trans_le hU_le
    have hid (U V : ℝ) (hU0 : U ≠ 0) (hV0 : V ≠ 0) :
        U * (1 + θ * V) / (V * (1 + θ * U)) = (θ + 1 / V) / (θ + 1 / U) := by
      field_simp [hU0, hV0]; ring
    rw [hid U₁ V₁ hU₁_pos.ne' hV₁_pos.ne', hid U₂ V₂ hU₂_pos.ne' hV₂_pos.ne']
    have hnum_le : θ + 1 / V₁ ≤ θ + 1 / V₂ := by
      linarith [one_div_le_one_div_of_le hV₂_pos hV_le]
    have hden_le : θ + 1 / U₂ ≤ θ + 1 / U₁ := by
      linarith [one_div_le_one_div_of_le hU₁_pos hU_le]
    have hnum_nn : 0 ≤ θ + 1 / V₁ := by
      have : 1 ≤ 1 / V₁ := (one_le_div hV₁_pos).mpr hV₁_le
      linarith [hθ.1]
    have hden1_pos : 0 < θ + 1 / U₁ := by
      have : 1 < 1 / U₁ := (one_lt_div hU₁_pos).mpr hU₁_lt1
      linarith [hθ.1]
    have hden2_pos : 0 < θ + 1 / U₂ := by
      have : 1 < 1 / U₂ := (one_lt_div hU₂_pos).mpr hU₂_lt1
      linarith [hθ.1]
    exact (div_le_div_of_nonneg_right hnum_le hden1_pos.le).trans
      (div_le_div_of_nonneg_left (hnum_nn.trans hnum_le) hden2_pos hden_le)

/-- Repaired bivariate FGM parallel-versus-series hazard-rate ordering (`T_P^D ≥_hr T_S^D`)
for arbitrary component marginals when `θ ∈ [-1, 0]`. -/
theorem theorem_3_2_fgm_biv_nonpos_hr (M : DependentComponentModel 2)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hθ0 : θ ≤ 0)
    (hc : M.copula = MultivariateCopula.fgm θ hθ) :
    HazardRateLe M.seriesLaw M.parallelLaw := by
  refine hazardRateLe_series_parallel_of_monotoneOn_div M ?_
  have hS_pos : ∀ {t : ℝ}, 0 < survivalFun M.seriesLaw t →
      (cdf (M.marginal 0) t < 1 ∧ cdf (M.marginal 1) t < 1) := fun {t} ht ↦ by
    rw [M.survivalFun_seriesLaw, hc, MultivariateCopula.survival_fgm,
      MultivariateCopula.fgm_apply] at ht
    have h1 : 0 ≤ 1 + (-1 : ℝ) ^ 2 * θ * ∏ i : Fin 2, (1 -
        ((unitInterval.symm (cdfUnit (M.marginal i) t) : unitInterval) : ℝ)) := by
      have hpeq : (∏ i : Fin 2, (1 -
          ((unitInterval.symm (cdfUnit (M.marginal i) t) : unitInterval) : ℝ))) =
          ∏ i : Fin 2, cdf (M.marginal i) t :=
        Finset.prod_congr rfl fun i _ ↦ by rw [M.coe_symm_cdfUnit, survivalFun_def]; ring
      have hp := prod_cdf_mem_Icc M t
      rw [hpeq]
      nlinarith [hθ.1, hθ.2, hp.1, hp.2]
    have hprod_pos := pos_of_mul_pos_left ht h1
    rw [Fin.prod_univ_two, M.coe_symm_cdfUnit, M.coe_symm_cdfUnit,
      survivalFun_def, survivalFun_def] at hprod_pos
    have h0_nn : 0 ≤ 1 - cdf (M.marginal 0) t := by linarith [cdf_le_one (M.marginal 0) t]
    have h1_nn : 0 ≤ 1 - cdf (M.marginal 1) t := by linarith [cdf_le_one (M.marginal 1) t]
    exact ⟨by linarith [pos_of_mul_pos_left hprod_pos h1_nn],
      by linarith [pos_of_mul_pos_right hprod_pos h0_nn]⟩
  have hR_eq : ∀ {t : ℝ}, 0 < survivalFun M.seriesLaw t →
      survivalFun M.parallelLaw t / survivalFun M.seriesLaw t =
        (1 / (1 - cdf (M.marginal 0) t) + 1 / (1 - cdf (M.marginal 1) t)) /
          (1 + θ * cdf (M.marginal 0) t * cdf (M.marginal 1) t) - 1 := fun {t} ht ↦ by
    obtain ⟨hu, hv⟩ := hS_pos ht
    have hu_pos : 0 < 1 - cdf (M.marginal 0) t := sub_pos.mpr hu
    have hv_pos : 0 < 1 - cdf (M.marginal 1) t := sub_pos.mpr hv
    have hpar : survivalFun M.parallelLaw t =
        1 - cdf (M.marginal 0) t * cdf (M.marginal 1) t *
          (1 + θ * (1 - cdf (M.marginal 0) t) * (1 - cdf (M.marginal 1) t)) := by
      rw [M.survivalFun_parallelLaw, hc, MultivariateCopula.fgm_apply]
      simp only [Fin.prod_univ_two, coe_cdfUnit]
      ring
    have hser : survivalFun M.seriesLaw t =
        (1 - cdf (M.marginal 0) t) * (1 - cdf (M.marginal 1) t) *
          (1 + θ * cdf (M.marginal 0) t * cdf (M.marginal 1) t) := by
      rw [M.survivalFun_seriesLaw, hc, MultivariateCopula.survival_fgm,
        MultivariateCopula.fgm_apply]
      simp only [Fin.prod_univ_two, M.coe_symm_cdfUnit, neg_one_pow_two, one_mul]
      rw [survivalFun_def, survivalFun_def]
      ring
    have hser_pos : 0 < (1 - cdf (M.marginal 0) t) * (1 - cdf (M.marginal 1) t) *
        (1 + θ * cdf (M.marginal 0) t * cdf (M.marginal 1) t) := hser ▸ ht
    have hden_pos : 0 < 1 + θ * cdf (M.marginal 0) t * cdf (M.marginal 1) t :=
      pos_of_mul_pos_right hser_pos (mul_pos hu_pos hv_pos).le
    rw [hpar, hser, eq_sub_iff_add_eq, div_add_one hser_pos.ne',
      div_add_div _ _ hu_pos.ne' hv_pos.ne', div_div,
      div_eq_div_iff hser_pos.ne' (mul_pos (mul_pos hu_pos hv_pos) hden_pos).ne']
    ring
  intro s hs t ht hst
  dsimp only
  rw [hR_eq hs.2, hR_eq ht.2]
  obtain ⟨hu₁, hv₁⟩ := hS_pos hs.2
  obtain ⟨hu₂, hv₂⟩ := hS_pos ht.2
  have hu_le : cdf (M.marginal 0) s ≤ cdf (M.marginal 0) t := monotone_cdf (M.marginal 0) hst
  have hv_le : cdf (M.marginal 1) s ≤ cdf (M.marginal 1) t := monotone_cdf (M.marginal 1) hst
  have hnum_le :
      1 / (1 - cdf (M.marginal 0) s) + 1 / (1 - cdf (M.marginal 1) s) ≤
        1 / (1 - cdf (M.marginal 0) t) + 1 / (1 - cdf (M.marginal 1) t) :=
    add_le_add (one_div_le_one_div_of_le (sub_pos.mpr hu₂) (sub_le_sub_left hu_le 1))
      (one_div_le_one_div_of_le (sub_pos.mpr hv₂) (sub_le_sub_left hv_le 1))
  have hnum_nn : 0 ≤ 1 / (1 - cdf (M.marginal 0) s) + 1 / (1 - cdf (M.marginal 1) s) :=
    add_nonneg (one_div_nonneg.mpr (sub_pos.mpr hu₁).le) (one_div_nonneg.mpr (sub_pos.mpr hv₁).le)
  have hden_le :
      1 + θ * cdf (M.marginal 0) t * cdf (M.marginal 1) t ≤
        1 + θ * cdf (M.marginal 0) s * cdf (M.marginal 1) s := by
    have hprod : cdf (M.marginal 0) s * cdf (M.marginal 1) s ≤
        cdf (M.marginal 0) t * cdf (M.marginal 1) t :=
      mul_le_mul hu_le hv_le (cdf_nonneg _ _) (cdf_nonneg _ _)
    nlinarith [hθ0]
  have hden1_pos : 0 < 1 + θ * cdf (M.marginal 0) s * cdf (M.marginal 1) s := by
    have h0_nn := cdf_nonneg (M.marginal 0) s
    have h1_nn := cdf_nonneg (M.marginal 1) s
    have h1_le := cdf_le_one (M.marginal 1) s
    have hprod_lt : cdf (M.marginal 0) s * cdf (M.marginal 1) s < 1 := by nlinarith
    have hmul : (-1 : ℝ) * (cdf (M.marginal 0) s * cdf (M.marginal 1) s) ≤
        θ * (cdf (M.marginal 0) s * cdf (M.marginal 1) s) :=
      mul_le_mul_of_nonneg_right hθ.1 (mul_nonneg h0_nn h1_nn)
    linarith
  have hden2_pos : 0 < 1 + θ * cdf (M.marginal 0) t * cdf (M.marginal 1) t := by
    have h0_nn := cdf_nonneg (M.marginal 0) t
    have h1_nn := cdf_nonneg (M.marginal 1) t
    have h1_le := cdf_le_one (M.marginal 1) t
    have hprod_lt : cdf (M.marginal 0) t * cdf (M.marginal 1) t < 1 := by nlinarith
    have hmul : (-1 : ℝ) * (cdf (M.marginal 0) t * cdf (M.marginal 1) t) ≤
        θ * (cdf (M.marginal 0) t * cdf (M.marginal 1) t) :=
      mul_le_mul_of_nonneg_right hθ.1 (mul_nonneg h0_nn h1_nn)
    linarith
  exact sub_le_sub_right
    ((div_le_div_of_nonneg_right hnum_le hden1_pos.le).trans
      (div_le_div_of_nonneg_left (hnum_nn.trans hnum_le) hden2_pos hden_le)) 1

/-- Repaired bivariate FGM parallel-versus-series hazard-rate ordering (`T_P^D ≥_hr T_S^D`)
for identical component marginals across the entire parameter range `θ ∈ [-1, 1]`. -/
theorem theorem_3_2_fgm_biv_identical_hr (M : DependentComponentModel 2)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hc : M.copula = MultivariateCopula.fgm θ hθ)
    {μ : Measure ℝ} (hm0 : M.marginal 0 = μ) (hm1 : M.marginal 1 = μ) :
    HazardRateLe M.seriesLaw M.parallelLaw := by
  refine hazardRateLe_series_parallel_of_monotoneOn_div M ?_
  have hS_lt1 : ∀ {t : ℝ}, 0 < survivalFun M.seriesLaw t → cdf μ t < 1 := fun {t} ht ↦ by
    have hprod_eq : survivalFun M.seriesLaw t =
        (1 - cdf μ t) ^ 2 * (1 + θ * (cdf μ t) ^ 2) := by
      rw [M.survivalFun_seriesLaw, hc, MultivariateCopula.survival_fgm,
        MultivariateCopula.fgm_apply]
      simp only [Fin.prod_univ_two, M.coe_symm_cdfUnit, neg_one_pow_two, one_mul, hm0, hm1,
        survivalFun_def]
      ring
    by_contra hge
    have hle1 : cdf μ t ≤ 1 := by
      rw [← hm0]; exact cdf_le_one (M.marginal 0) t
    have heq1 : cdf μ t = 1 := le_antisymm hle1 (not_lt.mp hge)
    rw [heq1, sub_self, zero_pow two_ne_zero, zero_mul] at hprod_eq
    linarith [ht]
  have hR_eq : ∀ {t : ℝ}, 0 < survivalFun M.seriesLaw t →
      survivalFun M.parallelLaw t / survivalFun M.seriesLaw t =
        2 / ((1 - cdf μ t) * (1 + θ * (cdf μ t) ^ 2)) - 1 := fun {t} ht ↦ by
    have hu : cdf μ t < 1 := hS_lt1 ht
    have hu_pos : 0 < 1 - cdf μ t := sub_pos.mpr hu
    have hu_nn : 0 ≤ cdf μ t := by rw [← hm0]; exact cdf_nonneg (M.marginal 0) t
    have hpar : survivalFun M.parallelLaw t =
        1 - (cdf μ t) ^ 2 * (1 + θ * (1 - cdf μ t) ^ 2) := by
      rw [M.survivalFun_parallelLaw, hc, MultivariateCopula.fgm_apply]
      simp only [Fin.prod_univ_two, coe_cdfUnit, hm0, hm1]
      ring
    have hser : survivalFun M.seriesLaw t =
        (1 - cdf μ t) ^ 2 * (1 + θ * (cdf μ t) ^ 2) := by
      rw [M.survivalFun_seriesLaw, hc, MultivariateCopula.survival_fgm,
        MultivariateCopula.fgm_apply]
      simp only [Fin.prod_univ_two, M.coe_symm_cdfUnit, neg_one_pow_two, one_mul, hm0, hm1,
        survivalFun_def]
      ring
    have hden_pos : 0 < (1 - cdf μ t) * (1 + θ * (cdf μ t) ^ 2) := by
      have hsq_lt : (cdf μ t) ^ 2 < 1 := by nlinarith
      exact mul_pos hu_pos (by nlinarith [hθ.1])
    have hser_pos : 0 < (1 - cdf μ t) ^ 2 * (1 + θ * (cdf μ t) ^ 2) := hser ▸ ht
    rw [hpar, hser, eq_sub_iff_add_eq, div_add_one hser_pos.ne',
      div_eq_div_iff hser_pos.ne' hden_pos.ne']
    ring
  intro s hs t ht hst
  dsimp only
  rw [hR_eq hs.2, hR_eq ht.2]
  have hs_lt : cdf μ s < 1 := hS_lt1 hs.2
  have ht_lt : cdf μ t < 1 := hS_lt1 ht.2
  have hs_nn : 0 ≤ cdf μ s := by rw [← hm0]; exact cdf_nonneg (M.marginal 0) s
  have ht_nn : 0 ≤ cdf μ t := by rw [← hm0]; exact cdf_nonneg (M.marginal 0) t
  have hst_cdf : cdf μ s ≤ cdf μ t := by rw [← hm0]; exact monotone_cdf (M.marginal 0) hst
  set u := cdf μ s
  set w := cdf μ t
  have hden2_pos : 0 < (1 - w) * (1 + θ * w ^ 2) :=
    mul_pos (sub_pos.mpr ht_lt) (by nlinarith [hθ.1, ht_nn])
  have hp_le : u + w - (u ^ 2 + u * w + w ^ 2) ≤ 1 / 3 := by
    have hsq : 0 ≤ (3 / 4 : ℝ) * (u - w) ^ 2 + (1 / 4 : ℝ) * (3 * u + 3 * w - 2) ^ 2 := by
      positivity
    linarith
  have hp_ge : -1 ≤ u + w - (u ^ 2 + u * w + w ^ 2) := by
    have h1 : 0 ≤ (1 - u * w) + u * (1 - u) + w * (1 - w) := by
      nlinarith [hs_lt, ht_lt, hs_nn, ht_nn]
    linarith
  have hfac_nn : 0 ≤ 1 - θ * (u + w - (u ^ 2 + u * w + w ^ 2)) := by
    nlinarith [hθ.1, hθ.2, hp_le, hp_ge]
  have hden_le : (1 - w) * (1 + θ * w ^ 2) ≤ (1 - u) * (1 + θ * u ^ 2) := by
    have hid : (1 - u) * (1 + θ * u ^ 2) - (1 - w) * (1 + θ * w ^ 2) =
        (w - u) * (1 - θ * (u + w - (u ^ 2 + u * w + w ^ 2))) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hst_cdf) hfac_nn]
  exact sub_le_sub_right (div_le_div_of_nonneg_left (by norm_num) hden2_pos hden_le) 1

/-- Odd-dimension FGM counterexample (`d = 3, θ = 1`): `seriesSurvivalCopulaRatio` is strictly
decreasing on `[0, ∞)` and fails monotonicity, witnessing the sign reversal for odd `d`. -/
theorem fgm_three_seriesSurvivalCopulaRatio_not_monotoneOn :
    ∃ M : DependentComponentModel 3,
      M.copula = MultivariateCopula.fgm (1 : ℝ) ⟨by norm_num, by norm_num⟩ ∧
      ¬ MonotoneOn M.seriesSurvivalCopulaRatio
          {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 3, survivalFun (M.marginal i) t} := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hIio0 : expMeasure (1 : ℝ) (Set.Iio 0) = 0 := by
    refine measure_mono_null Set.Iio_subset_Iic_self ?_
    rw [← measureReal_eq_zero_iff]
    have h0 := survivalFun_expMeasure_of_nonneg one_pos (le_rfl : (0 : ℝ) ≤ 0)
    rw [survivalFun_def, cdf_eq_real, mul_zero, Real.exp_zero] at h0
    linarith
  let M : DependentComponentModel 3 :=
    { marginal := fun _ ↦ expMeasure 1
      isProbability := fun _ ↦ inferInstance
      nonneg_support := fun _ ↦ hIio0
      copula := MultivariateCopula.fgm (1 : ℝ) ⟨by norm_num, by norm_num⟩ }
  refine ⟨M, rfl, fun hmono ↦ ?_⟩
  have hS_pos : ∀ t ≥ (0 : ℝ), 0 < ∏ i : Fin 3, survivalFun (M.marginal i) t := fun t ht ↦ by
    simp only [M, Finset.prod_const, Finset.card_fin]
    rw [survivalFun_expMeasure_of_nonneg one_pos ht]
    positivity
  have hle := hmono ⟨le_rfl, hS_pos 0 le_rfl⟩ ⟨zero_le_one, hS_pos 1 zero_le_one⟩ zero_le_one
  rw [fgm_seriesSurvivalCopulaRatio_eq M ⟨by norm_num, by norm_num⟩ rfl (hS_pos 0 le_rfl),
    fgm_seriesSurvivalCopulaRatio_eq M ⟨by norm_num, by norm_num⟩ rfl (hS_pos 1 zero_le_one)] at hle
  have h0 : (∏ i : Fin 3, cdf (M.marginal i) 0) = 0 := by
    simp only [M, Finset.prod_const, Finset.card_fin]
    have hs := survivalFun_expMeasure_of_nonneg one_pos (le_rfl : (0 : ℝ) ≤ 0)
    rw [survivalFun_def, mul_zero, Real.exp_zero] at hs
    have hcdf0 : cdf (expMeasure (1 : ℝ)) 0 = 0 := by linarith
    rw [hcdf0]; norm_num
  have h1 : 0 < ∏ i : Fin 3, cdf (M.marginal i) 1 := by
    simp only [M, Finset.prod_const, Finset.card_fin]
    have hs := survivalFun_expMeasure_of_nonneg one_pos (zero_le_one : (0 : ℝ) ≤ 1)
    rw [survivalFun_def] at hs
    have hlt1 : Real.exp (-(1 : ℝ) * 1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact pow_pos (by linarith) 3
  have hpow : (-1 : ℝ) ^ 3 = -1 := by norm_num
  rw [h0, hpow] at hle
  linarith

end FGMCopula

end Papers.arxiv_2503_21286
