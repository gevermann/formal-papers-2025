module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Adwan and Nicola Sottocornola,
   "A Characterization of a Subclass of Separate Ratio-Type Copulas", arXiv:2505.14058 (v1),
   https://arxiv.org/abs/2505.14058. Original paper copyright (c) 2025 Ziad Adwan and Nicola
   Sottocornola, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14058.Benchmarks
public import Papers.arxiv_2505_14058.ConcaveCharacterization

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Closed-Form Separate Ratio-Type Copula Parameter Intervals for Smooth Benchmark Families

This module instantiates the concave separate ratio-type copula characterization
`Papers.arxiv_2505_14058.isCopula_separateRatioFun_iff` together with the explicit extremum
formulas `Papers.arxiv_2505_14058.separateRatioAlphaMin_eq_neg_mul_deriv_one`,
`Papers.arxiv_2505_14058.separateRatioAlphaMax_eq_boundaryMax_of_B4`, and
`Papers.arxiv_2505_14058.separateRatioBoundaryMax_eq_max_neg_deriv_one` across all eight smooth
bivariate benchmark generator pairs (as well as the asymmetric power-generator pair), deriving
explicit closed-form parameter intervals for
`ProbabilityTheory.IsCopula (separateRatioFun θ f g)` — notably including parameter regimes where
the sufficient product bound $f(u) g(v) \le 1 - u v$ (`A3`) fails.

## Main declarations

* `Papers.arxiv_2505_14058.isCopula_separateRatioFun_iff_neg_derivWithin_one`: closed-form
  interval characterization
  `IsCopula (separateRatioFun θ f g) ↔ θ ∈ [-1 / (a * b), 1 / max a b]` in terms of
  $a = -f'(1)$ and $b = -g'(1)$ for concave generators satisfying `B1–B4`.
* `Papers.arxiv_2505_14058.isCopula_separateRatioFun_powerBenchGen_pair_iff`: closed-form
  `IsCopula` interval `Set.Icc (-1 / (n * m)) (1 / n)` for the asymmetric power pair
  `(powerBenchGen n, powerBenchGen m)` (`1 ≤ m ≤ n`).
* `Papers.arxiv_2505_14058.isCopula_separateRatioFun_powerBenchGen_iff`: closed-form `IsCopula`
  interval `Set.Icc (-1 / n ^ 2) (1 / n)` for `(powerBenchGen n, powerBenchGen n)` (`1 ≤ n`,
  including `2 < n` where `A3` fails).
* `Papers.arxiv_2505_14058.isCopula_separateRatioFun_logBenchGen_iff`: closed-form `IsCopula`
  interval `Set.Icc (-(Real.log b / (b - 1)) ^ 2) (Real.log b / (b - 1))` for
  `(logBenchGen b, logBenchGen b)` (`1 < b`, including large `b` where `A3` fails).
* `Papers.arxiv_2505_14058.isCopula_separateRatioFun_cosBenchGen_iff`: closed-form `IsCopula`
  interval `Set.Icc (-4 / Real.pi ^ 2) (2 / Real.pi)` for `(cosBenchGen, cosBenchGen)`.
* `Papers.arxiv_2505_14058.isCopula_separateRatioFun_affine_logBenchGen_iff`: closed-form
  `IsCopula` interval `Set.Icc (-(Real.log b / (b - 1))) (Real.log b / (b - 1))` for
  `(affineBenchGen, logBenchGen b)` (`1 < b`).
* `Papers.arxiv_2505_14058.isCopula_separateRatioFun_cos_affineBenchGen_iff`: closed-form
  `IsCopula` interval `Set.Icc (-2 / Real.pi) (2 / Real.pi)` for `(cosBenchGen, affineBenchGen)`.
* `Papers.arxiv_2505_14058.isCopula_separateRatioFun_log_cosBenchGen_iff`: closed-form `IsCopula`
  interval
  `Set.Icc (-2 * Real.log b / ((b - 1) * Real.pi)) (1 / max ((b - 1) / Real.log b) (Real.pi / 2))`
  for `(logBenchGen b, cosBenchGen)` (`1 < b`).
* `Papers.arxiv_2505_14058.isCopula_separateRatioFun_expProdBenchGen_iff`: closed-form `IsCopula`
  interval `Set.Icc (-Real.exp (-2 * c)) (Real.exp (-c))` for
  `(expProdBenchGen c, expProdBenchGen c)` (`0 ≤ c ≤ 1`).
* `Papers.arxiv_2505_14058.isCopula_separateRatioFun_expRatioBenchGen_iff`: closed-form `IsCopula`
  interval
  `Set.Icc (-((Real.exp a - 1) / (a * Real.exp a)) ^ 2) ((Real.exp a - 1) / (a * Real.exp a))`
  for `(expRatioBenchGen a, expRatioBenchGen a)` (`0 < a`, including `a > 37 / 10` where `A3`
  fails).

## Source correspondence

* Section 5 (`\label{eq_al2}`, `lines 518, 540`) and Section 7 (`\label{th5}`,
  `lines 703–724` of `2025.A_characterization....tex` in `arXiv:2505.14058v1`):
  `Papers.arxiv_2505_14058.isCopula_separateRatioFun_iff_neg_derivWithin_one`.
* Section 6 (`\label{ex2}`, `lines 664–680`): asymmetric power pair $1 - u^n, 1 - v^m$
  (`1 ≤ m ≤ n`), instantiated in
  `Papers.arxiv_2505_14058.isCopula_separateRatioFun_powerBenchGen_pair_iff`.
* Section 7 (`lines 790–791`) and Appendix Table 1 (`\label{table1}`,
  `lines 817–836`): concrete instantiations of `\label{th5}` across all eight smooth benchmark
  pairs (Rows 1–8), including the regimes $2 < n$, $b > 41$, and $a > 3.7$ where `B1–B4` hold while
  `A3` fails:
  - Row 1 (`lines 817–818`):
    `Papers.arxiv_2505_14058.isCopula_separateRatioFun_powerBenchGen_iff`.
  - Row 2 (`line 821`): `Papers.arxiv_2505_14058.isCopula_separateRatioFun_logBenchGen_iff`.
  - Row 3 (`line 824`): `Papers.arxiv_2505_14058.isCopula_separateRatioFun_cosBenchGen_iff`.
  - Row 4 (`lines 826–827`):
    `Papers.arxiv_2505_14058.isCopula_separateRatioFun_affine_logBenchGen_iff`.
  - Row 5 (`line 829`):
    `Papers.arxiv_2505_14058.isCopula_separateRatioFun_cos_affineBenchGen_iff`.
  - Row 6 (`line 831`): `Papers.arxiv_2505_14058.isCopula_separateRatioFun_log_cosBenchGen_iff`.
  - Row 7 (`line 833`): `Papers.arxiv_2505_14058.isCopula_separateRatioFun_expProdBenchGen_iff`.
  - Row 8 (`lines 835–836`):
    `Papers.arxiv_2505_14058.isCopula_separateRatioFun_expRatioBenchGen_iff`.

## Formalization Notes

None for the `B1–B4` copula parameter-interval characterizations (all eight smooth benchmark pairs
satisfy `B1–B4` across their full stated parameter domains; see `Papers.arxiv-2505.14058.Benchmarks`
for the `A3` statement discrepancies in Appendix Table 1).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_14058

open ProbabilityTheory

/-- **Closed-form endpoint-derivative characterization of separate ratio-type copulas**: if `f, g`
are strictly decreasing concave $C^1$ generators on `Set.Icc 0 1` satisfying `f 0 = g 0 = 1`,
`f 1 = g 1 = 0`, and
`separateRatioH f g u v ≤ max (-derivWithin f (Set.Icc 0 1) 1) (-derivWithin g (Set.Icc 0 1) 1) + 1`
on `unitInterval × unitInterval`, then `separateRatioFun θ f g` is a bivariate copula if and only if
`θ ∈ [-1 / ((-derivWithin f (Set.Icc 0 1) 1) * (-derivWithin g (Set.Icc 0 1) 1)),
      1 / max (-derivWithin f (Set.Icc 0 1) 1) (-derivWithin g (Set.Icc 0 1) 1)]`. -/
theorem isCopula_separateRatioFun_iff_neg_derivWithin_one {θ : ℝ} {f g : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : StrictAntiOn f (Set.Icc 0 1))
    (hg_anti : StrictAntiOn g (Set.Icc 0 1))
    (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f)
    (hg_conc : ConcaveOn ℝ (Set.Icc 0 1) g)
    (hB4 : ∀ u v : unitInterval,
      separateRatioH f g u v ≤
        max (-derivWithin f (Set.Icc 0 1) 1) (-derivWithin g (Set.Icc 0 1) 1) + 1) :
    IsCopula (separateRatioFun θ f g) ↔
      θ ∈ Set.Icc
        (-1 / ((-derivWithin f (Set.Icc 0 1) 1) * (-derivWithin g (Set.Icc 0 1) 1)))
        (1 / max (-derivWithin f (Set.Icc 0 1) 1) (-derivWithin g (Set.Icc 0 1) 1)) := by
  rw [isCopula_separateRatioFun_iff hf_reg hg_reg hf0 hg0 hf1 hg1 hf_anti hg_anti hf_conc hg_conc
      hB4,
    separateRatioAlphaMin_eq_neg_mul_deriv_one hf_reg hg_reg hf1 hg1
      hf_anti.antitoneOn hg_anti.antitoneOn hf_conc hg_conc,
    separateRatioAlphaMax_eq_boundaryMax_of_B4 hf_reg hg_reg hf0 hg0 hf1 hg1
      hf_anti.antitoneOn hg_anti.antitoneOn hf_conc hg_conc hB4,
    separateRatioBoundaryMax_eq_max_neg_deriv_one hf_reg hg_reg hf0 hg0 hf1 hg1
      hf_anti.antitoneOn hg_anti.antitoneOn hf_conc hg_conc,
    div_neg, neg_div]

/-- For `1 ≤ m` and `m ≤ n`, `separateRatioFun θ (powerBenchGen n) (powerBenchGen m)` is a
bivariate copula if and only if `θ ∈ Set.Icc (-1 / (n * m)) (1 / n)`. -/
theorem isCopula_separateRatioFun_powerBenchGen_pair_iff {θ m n : ℝ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    IsCopula (separateRatioFun θ (powerBenchGen n) (powerBenchGen m)) ↔
      θ ∈ Set.Icc (-1 / (n * m)) (1 / n) := by
  have hn : 1 ≤ n := hm.trans hmn
  have hB4 : ∀ u v : unitInterval,
      separateRatioH (powerBenchGen n) (powerBenchGen m) u v ≤
        max (-derivWithin (powerBenchGen n) (Set.Icc 0 1) 1)
          (-derivWithin (powerBenchGen m) (Set.Icc 0 1) 1) + 1 := fun u v ↦ by
    rw [neg_derivWithin_powerBenchGen_one hn, neg_derivWithin_powerBenchGen_one hm,
      max_eq_left hmn, funext (powerBenchGen_def n), funext (powerBenchGen_def m)]
    exact separateRatioH_one_sub_rpow_le hm hmn u v
  rw [isCopula_separateRatioFun_iff_neg_derivWithin_one
      (contDiffOn_powerBenchGen hn) (contDiffOn_powerBenchGen hm)
      (powerBenchGen_zero hn) (powerBenchGen_zero hm)
      (powerBenchGen_one n) (powerBenchGen_one m)
      (strictAntiOn_powerBenchGen hn) (strictAntiOn_powerBenchGen hm)
      (concaveOn_powerBenchGen hn) (concaveOn_powerBenchGen hm) hB4,
    neg_derivWithin_powerBenchGen_one hn, neg_derivWithin_powerBenchGen_one hm, max_eq_left hmn]

/-- For every `1 ≤ n` (including `2 < n`), `separateRatioFun θ (powerBenchGen n) (powerBenchGen n)`
is a bivariate copula if and only if `θ ∈ Set.Icc (-1 / n ^ 2) (1 / n)`. -/
theorem isCopula_separateRatioFun_powerBenchGen_iff {θ n : ℝ} (hn : 1 ≤ n) :
    IsCopula (separateRatioFun θ (powerBenchGen n) (powerBenchGen n)) ↔
      θ ∈ Set.Icc (-1 / n ^ 2) (1 / n) := by
  rw [isCopula_separateRatioFun_powerBenchGen_pair_iff hn le_rfl, sq]

/-- For every `1 < b`, `separateRatioFun θ (logBenchGen b) (logBenchGen b)` is a bivariate copula
if and only if `θ ∈ Set.Icc (-(Real.log b / (b - 1)) ^ 2) (Real.log b / (b - 1))`. -/
theorem isCopula_separateRatioFun_logBenchGen_iff {θ b : ℝ} (hb : 1 < b) :
    IsCopula (separateRatioFun θ (logBenchGen b) (logBenchGen b)) ↔
      θ ∈ Set.Icc (-(Real.log b / (b - 1)) ^ 2) (Real.log b / (b - 1)) := by
  have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb.ne'
  have hlog : Real.log b ≠ 0 := (Real.log_pos hb).ne'
  rw [isCopula_separateRatioFun_iff_neg_derivWithin_one
      (contDiffOn_logBenchGen hb) (contDiffOn_logBenchGen hb)
      (logBenchGen_zero hb) (logBenchGen_zero hb)
      (logBenchGen_one b) (logBenchGen_one b)
      (strictAntiOn_logBenchGen hb) (strictAntiOn_logBenchGen hb)
      (concaveOn_logBenchGen hb) (concaveOn_logBenchGen hb)
      (logBenchGen_B4 hb),
    neg_derivWithin_logBenchGen_one hb, max_self, one_div_div]
  rw [show -1 / ((b - 1) / Real.log b * ((b - 1) / Real.log b)) =
      -(Real.log b / (b - 1)) ^ 2 by field_simp [hb1, hlog]]

/-- `separateRatioFun θ cosBenchGen cosBenchGen` is a bivariate copula if and only if
`θ ∈ Set.Icc (-4 / Real.pi ^ 2) (2 / Real.pi)`. -/
theorem isCopula_separateRatioFun_cosBenchGen_iff {θ : ℝ} :
    IsCopula (separateRatioFun θ cosBenchGen cosBenchGen) ↔
      θ ∈ Set.Icc (-4 / Real.pi ^ 2) (2 / Real.pi) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [isCopula_separateRatioFun_iff_neg_derivWithin_one
      contDiffOn_cosBenchGen contDiffOn_cosBenchGen
      cosBenchGen_zero cosBenchGen_zero cosBenchGen_one cosBenchGen_one
      strictAntiOn_cosBenchGen strictAntiOn_cosBenchGen
      concaveOn_cosBenchGen concaveOn_cosBenchGen cosBenchGen_B4,
    neg_derivWithin_cosBenchGen_one, max_self, one_div_div]
  rw [show -1 / (Real.pi / 2 * (Real.pi / 2)) = -4 / Real.pi ^ 2 by field_simp [hpi]; ring]

/-- For every `1 < b`, `separateRatioFun θ affineBenchGen (logBenchGen b)` is a bivariate copula if
and only if `θ ∈ Set.Icc (-(Real.log b / (b - 1))) (Real.log b / (b - 1))`. -/
theorem isCopula_separateRatioFun_affine_logBenchGen_iff {θ b : ℝ} (hb : 1 < b) :
    IsCopula (separateRatioFun θ affineBenchGen (logBenchGen b)) ↔
      θ ∈ Set.Icc (-(Real.log b / (b - 1))) (Real.log b / (b - 1)) := by
  have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb.ne'
  have hlog : Real.log b ≠ 0 := (Real.log_pos hb).ne'
  have hge : 1 ≤ (b - 1) / Real.log b := by
    rw [← neg_derivWithin_logBenchGen_one hb]
    exact one_le_neg_derivWithin_one_of_concaveOn (contDiffOn_logBenchGen hb)
      (logBenchGen_zero hb) (logBenchGen_one b) (concaveOn_logBenchGen hb)
  rw [isCopula_separateRatioFun_iff_neg_derivWithin_one
      contDiffOn_affineBenchGen (contDiffOn_logBenchGen hb)
      affineBenchGen_zero (logBenchGen_zero hb)
      affineBenchGen_one (logBenchGen_one b)
      strictAntiOn_affineBenchGen (strictAntiOn_logBenchGen hb)
      concaveOn_affineBenchGen (concaveOn_logBenchGen hb)
      (affineBenchGen_logBenchGen_B4 hb),
    neg_derivWithin_affineBenchGen_one, neg_derivWithin_logBenchGen_one hb, max_eq_right hge,
    one_mul, one_div_div]
  rw [show -1 / ((b - 1) / Real.log b) = -(Real.log b / (b - 1)) by field_simp [hb1, hlog]]

/-- `separateRatioFun θ cosBenchGen affineBenchGen` is a bivariate copula if and only if
`θ ∈ Set.Icc (-2 / Real.pi) (2 / Real.pi)`. -/
theorem isCopula_separateRatioFun_cos_affineBenchGen_iff {θ : ℝ} :
    IsCopula (separateRatioFun θ cosBenchGen affineBenchGen) ↔
      θ ∈ Set.Icc (-2 / Real.pi) (2 / Real.pi) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hge : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  rw [isCopula_separateRatioFun_iff_neg_derivWithin_one
      contDiffOn_cosBenchGen contDiffOn_affineBenchGen
      cosBenchGen_zero affineBenchGen_zero cosBenchGen_one affineBenchGen_one
      strictAntiOn_cosBenchGen strictAntiOn_affineBenchGen
      concaveOn_cosBenchGen concaveOn_affineBenchGen cosBenchGen_affineBenchGen_B4,
    neg_derivWithin_cosBenchGen_one, neg_derivWithin_affineBenchGen_one, max_eq_left hge,
    mul_one, one_div_div]
  rw [show -1 / (Real.pi / 2) = -2 / Real.pi by field_simp [hpi]]

/-- For every `1 < b`, `separateRatioFun θ (logBenchGen b) cosBenchGen` is a bivariate copula if
and only if `θ` lies in
`Set.Icc (-2 * Real.log b / ((b - 1) * Real.pi)) (1 / max ((b - 1) / Real.log b) (Real.pi / 2))`. -/
theorem isCopula_separateRatioFun_log_cosBenchGen_iff {θ b : ℝ} (hb : 1 < b) :
    IsCopula (separateRatioFun θ (logBenchGen b) cosBenchGen) ↔
      θ ∈ Set.Icc (-2 * Real.log b / ((b - 1) * Real.pi))
        (1 / max ((b - 1) / Real.log b) (Real.pi / 2)) := by
  have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb.ne'
  have hlog : Real.log b ≠ 0 := (Real.log_pos hb).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [isCopula_separateRatioFun_iff_neg_derivWithin_one
      (contDiffOn_logBenchGen hb) contDiffOn_cosBenchGen
      (logBenchGen_zero hb) cosBenchGen_zero
      (logBenchGen_one b) cosBenchGen_one
      (strictAntiOn_logBenchGen hb) strictAntiOn_cosBenchGen
      (concaveOn_logBenchGen hb) concaveOn_cosBenchGen
      (logBenchGen_cosBenchGen_B4 hb),
    neg_derivWithin_logBenchGen_one hb, neg_derivWithin_cosBenchGen_one]
  rw [show -1 / ((b - 1) / Real.log b * (Real.pi / 2)) =
      -2 * Real.log b / ((b - 1) * Real.pi) by field_simp [hb1, hlog, hpi]]

/-- For `0 ≤ c` and `c ≤ 1`, `separateRatioFun θ (expProdBenchGen c) (expProdBenchGen c)` is a
bivariate copula if and only if `θ ∈ Set.Icc (-Real.exp (-2 * c)) (Real.exp (-c))`. -/
theorem isCopula_separateRatioFun_expProdBenchGen_iff {θ c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    IsCopula (separateRatioFun θ (expProdBenchGen c) (expProdBenchGen c)) ↔
      θ ∈ Set.Icc (-Real.exp (-2 * c)) (Real.exp (-c)) := by
  rw [isCopula_separateRatioFun_iff_neg_derivWithin_one
      (contDiffOn_expProdBenchGen c) (contDiffOn_expProdBenchGen c)
      (expProdBenchGen_zero c) (expProdBenchGen_zero c)
      (expProdBenchGen_one c) (expProdBenchGen_one c)
      (strictAntiOn_expProdBenchGen hc₁) (strictAntiOn_expProdBenchGen hc₁)
      (concaveOn_expProdBenchGen hc₀ hc₁) (concaveOn_expProdBenchGen hc₀ hc₁)
      (expProdBenchGen_B4 hc₀ hc₁),
    neg_derivWithin_expProdBenchGen_one, max_self, ← Real.exp_add, ← two_mul,
    one_div, ← Real.exp_neg, neg_div, one_div, ← Real.exp_neg, neg_mul]

/-- For every `0 < a` (including `a > 37 / 10`),
`separateRatioFun θ (expRatioBenchGen a) (expRatioBenchGen a)` is a bivariate copula if and only if
`θ ∈ Set.Icc (-((Real.exp a - 1) / (a * Real.exp a)) ^ 2) ((Real.exp a - 1) / (a * Real.exp a))`. -/
theorem isCopula_separateRatioFun_expRatioBenchGen_iff {θ a : ℝ} (ha : 0 < a) :
    IsCopula (separateRatioFun θ (expRatioBenchGen a) (expRatioBenchGen a)) ↔
      θ ∈ Set.Icc (-((Real.exp a - 1) / (a * Real.exp a)) ^ 2)
        ((Real.exp a - 1) / (a * Real.exp a)) := by
  have hden : Real.exp a - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr ha).ne'
  have ha_ne : a ≠ 0 := ha.ne'
  have hexp : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
  rw [isCopula_separateRatioFun_iff_neg_derivWithin_one
      (contDiffOn_expRatioBenchGen a) (contDiffOn_expRatioBenchGen a)
      (expRatioBenchGen_zero ha) (expRatioBenchGen_zero ha)
      (expRatioBenchGen_one a) (expRatioBenchGen_one a)
      (strictAntiOn_expRatioBenchGen ha) (strictAntiOn_expRatioBenchGen ha)
      (concaveOn_expRatioBenchGen ha) (concaveOn_expRatioBenchGen ha)
      (expRatioBenchGen_B4 ha),
    neg_derivWithin_expRatioBenchGen_one ha, max_self, one_div_div]
  rw [show -1 / (a * Real.exp a / (Real.exp a - 1) * (a * Real.exp a / (Real.exp a - 1))) =
      -((Real.exp a - 1) / (a * Real.exp a)) ^ 2 by field_simp [hden, ha_ne, hexp]]

end Papers.arxiv_2505_14058
