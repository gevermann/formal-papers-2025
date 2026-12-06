module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul N. Patrone, Anthony J. Kearsley,
   "Inequalities for Optimization of Classification Algorithms: A Perspective Motivated by
   Diagnostic Testing", arXiv:2508.01065 (v1), https://arxiv.org/abs/2508.01065. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2508_01065.Defs
public import Papers.arxiv_2508_01065.SpectralAndErrorBounds
public import Papers.arxiv_2508_01065.WaterLeveling
public import Papers.arxiv_2508_01065.WaterLevelingExistence
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Order.IntermediateValue

/-!
# Concrete Distribution Examples from Sections 4 and 5.1

This module formalizes the worked distribution examples from Sections 4 and 5.1 of Patrone and
Kearsley (`arXiv:2508.01065v1`):
- **Weibull example (Section 4, Figure 2)**: Two Weibull densities `f(x) = 2x exp(-x^2)` and
  `g(x) = (x/2) exp(-(x/2)^2)` on `[0, ∞)`, bridged to `TauCeti.Probability.weibullPDFReal`,
  strict monotonicity of `log(g/f)`, and existence and uniqueness of the optimal balanced
  water-leveling threshold `tStar > 0`.
- **Two-dimensional Gaussian example (Section 4, Eqs. 38a–38b, Figure 3)**: Two bivariate normal
  densities, the exact parabolic decision regions and null boundary, and existence of an optimal
  balanced water-leveling partition.
- **Example 1: Partially disjoint uniform distributions (Section 5.1, Eqs. 39–41, Figure 4)**:
  Exact confusion matrix entries, optimality `ρ_max = 1 / 5` over all measurable partitions,
  an alternative constant-diagonal optimal partition illustrating Lemma 3, and a non-vacuous
  three-class witness for Lemma 4.

## Main declarations

- `Papers.«arxiv-2508.01065».weibullF`, `Papers.«arxiv-2508.01065».weibullG`,
  `Papers.«arxiv-2508.01065».weibullF_eq_weibullPDFReal`,
  `Papers.«arxiv-2508.01065».weibullG_eq_weibullPDFReal`,
  `Papers.«arxiv-2508.01065».weibull_log_ratio_strictMonoOn`,
  `Papers.«arxiv-2508.01065».exists_weibull_waterLevel_optimal`,
  `Papers.«arxiv-2508.01065».existsUnique_weibull_waterLevel_threshold`:
  Weibull example (Section 4).
- `Papers.«arxiv-2508.01065».gaussian2DF`, `Papers.«arxiv-2508.01065».gaussian2DG`,
  `Papers.«arxiv-2508.01065».gaussian2D_boundary_iff`,
  `Papers.«arxiv-2508.01065».gaussian2D_gt_iff`,
  `Papers.«arxiv-2508.01065».gaussian2D_lt_iff`,
  `Papers.«arxiv-2508.01065».gaussian2D_boundary_measure_zero`,
  `Papers.«arxiv-2508.01065».exists_gaussian2D_waterLevel_optimal`: 2D Gaussian example
  (Eqs. 38a–38b).
- `Papers.«arxiv-2508.01065».unif3PDF`, `Papers.«arxiv-2508.01065».unif3OptPartition`,
  `Papers.«arxiv-2508.01065».confusionMatrix_unif3OptPartition`,
  `Papers.«arxiv-2508.01065».one_fifth_le_maxGershgorinRadius_unif3`,
  `Papers.«arxiv-2508.01065».unif3ConstDiagPartition`: Example 1 (Eqs. 39–41).
- `Papers.«arxiv-2508.01065».lemma4_threeClass_nonvacuous_witness`: Three-class Lemma 4 witness.

## Source correspondence

- `sec:minrho`, Figure 2 (`Assay_Inequalities_7_02.tex`, lines 445–450): `weibullF`, `weibullG`,
  `weibullF_eq_weibullPDFReal`, `weibullG_eq_weibullPDFReal`, `weibull_log_ratio_strictMonoOn`,
  `isCondPDF_weibullF`, `isCondPDF_weibullG`, `exists_weibull_waterLevel_optimal`,
  `existsUnique_weibull_waterLevel_threshold`.
- Eqs. (38a)–(38b) (lines 456–463) and Figure 3:
  `gaussian2DF`, `gaussian2DG`, `isCondPDF_gaussian2DF`, `isCondPDF_gaussian2DG`,
  `gaussian2D_boundary_iff`, `gaussian2D_gt_iff`, `gaussian2D_lt_iff`,
  `gaussian2D_boundary_measure_zero`, `exists_gaussian2D_waterLevel_optimal`.
- `sec:discussion`, Example 1, Eqs. (39)–(41) (lines 480–508) and Figure 4: `unitUniform`,
  `unif3PDF`, `unif3OptPartition`, `confusionMatrix_unif3OptPartition`,
  `one_fifth_le_maxGershgorinRadius_unif3`, `unif3ConstDiagPartition`.
- `sec:discussion`, Lemma 4 (lines 569–608):
  `lemma4_threeClass_nonvacuous_witness`.
-/

public section

open Filter Function Matrix MeasureTheory Set Topology

namespace Papers.arxiv_2508_01065

/-! ### Section 4, Figure 2: Weibull Distributions -/

/-- First Weibull PDF `f(x) = 2x exp(-x^2)` on `[0, ∞)` (Section 4, line 447). -/
@[nolint defsWithUnderscore]
noncomputable def weibullF (x : ℝ) : ℝ :=
  if 0 ≤ x then 2 * x * Real.exp (-x ^ 2) else 0

/-- Unfolding lemma for `weibullF`. -/
lemma weibullF_def :
    weibullF = fun x ↦ if 0 ≤ x then 2 * x * Real.exp (-x ^ 2) else 0 := by
  unfold weibullF; rfl

/-- Pointwise evaluation of `weibullF`. -/
@[simp]
lemma weibullF_apply (x : ℝ) :
    weibullF x = if 0 ≤ x then 2 * x * Real.exp (-x ^ 2) else 0 := by
  unfold weibullF; rfl

/-- Second Weibull PDF `g(x) = (x / 2) exp(-(x / 2)^2)` on `[0, ∞)` (Section 4, line 448). -/
@[nolint defsWithUnderscore]
noncomputable def weibullG (x : ℝ) : ℝ :=
  if 0 ≤ x then (x / 2) * Real.exp (-(x / 2) ^ 2) else 0

/-- Unfolding lemma for `weibullG`. -/
lemma weibullG_def :
    weibullG = fun x ↦ if 0 ≤ x then (x / 2) * Real.exp (-(x / 2) ^ 2) else 0 := by
  unfold weibullG; rfl

/-- Pointwise evaluation of `weibullG`. -/
@[simp]
lemma weibullG_apply (x : ℝ) :
    weibullG x = if 0 ≤ x then (x / 2) * Real.exp (-(x / 2) ^ 2) else 0 := by
  unfold weibullG; rfl

private lemma hasDerivAt_neg_exp_neg_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2)) (2 * x * Real.exp (-x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-(2 * x)) x :=
    (((hasDerivAt_id x).pow 2).neg).congr_deriv (by simp)
  exact (((Real.hasDerivAt_exp _).comp x h1).neg).congr_deriv (by ring)

private lemma hasDerivAt_neg_exp_neg_half_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.exp (-(t / 2) ^ 2))
      ((x / 2) * Real.exp (-(x / 2) ^ 2)) x := by
  have h0 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t / 2) ^ 2) (-(x / 2)) x :=
    ((h0.pow 2).neg).congr_deriv (by simp; ring)
  exact (((Real.hasDerivAt_exp _).comp x h1).neg).congr_deriv (by ring)

private lemma tendsto_neg_exp_neg_sq_atTop :
    Tendsto (fun x : ℝ ↦ -Real.exp (-x ^ 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ -x ^ 2) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  simpa using (Real.tendsto_exp_atBot.comp hsq).neg

private lemma tendsto_neg_exp_neg_half_sq_atTop :
    Tendsto (fun x : ℝ ↦ -Real.exp (-(x / 2) ^ 2)) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun x : ℝ ↦ x / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hsq : Tendsto (fun x : ℝ ↦ -(x / 2) ^ 2) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hhalf)
  simpa using (Real.tendsto_exp_atBot.comp hsq).neg

/-- `weibullF` is a valid conditional PDF on `ℝ` with respect to Lebesgue measure. -/
theorem isCondPDF_weibullF : IsCondPDF volume weibullF := by
  rw [isCondPDF_iff]
  have heq : weibullF = Set.indicator (Set.Ici 0) (fun x ↦ 2 * x * Real.exp (-x ^ 2)) := by
    ext x; simp [weibullF_apply, Set.indicator_apply]
  refine ⟨?_, fun x ↦ by rw [weibullF_apply]; split_ifs <;> positivity, ?_⟩
  · rw [heq]
    exact (by fun_prop : Measurable fun x : ℝ ↦ 2 * x * Real.exp (-x ^ 2)).indicator
      measurableSet_Ici
  · rw [heq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ ↦ hasDerivAt_neg_exp_neg_sq x)
        (fun x hx ↦ by have : 0 ≤ x := le_of_lt hx; positivity) tendsto_neg_exp_neg_sq_atTop]
    norm_num

/-- `weibullG` is a valid conditional PDF on `ℝ` with respect to Lebesgue measure. -/
theorem isCondPDF_weibullG : IsCondPDF volume weibullG := by
  rw [isCondPDF_iff]
  have heq : weibullG =
      Set.indicator (Set.Ici 0) (fun x ↦ (x / 2) * Real.exp (-(x / 2) ^ 2)) := by
    ext x; simp [weibullG_apply, Set.indicator_apply]
  refine ⟨?_, fun x ↦ by rw [weibullG_apply]; split_ifs <;> positivity, ?_⟩
  · rw [heq]
    exact (by fun_prop : Measurable fun x : ℝ ↦ (x / 2) * Real.exp (-(x / 2) ^ 2)).indicator
      measurableSet_Ici
  · rw [heq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ ↦ hasDerivAt_neg_exp_neg_half_sq x)
        (fun x hx ↦ by have : 0 ≤ x := le_of_lt hx; positivity) tendsto_neg_exp_neg_half_sq_atTop]
    norm_num

private lemma weibull_strictSet₁_eq {a : ℝ} (ha : 0 < a) :
    binaryStrictSet₁ weibullF weibullG (4 * Real.exp (-3 * a ^ 2 / 4)) = Set.Ioo 0 a := by
  ext x
  rw [mem_binaryStrictSet₁_iff, weibullF_apply, weibullG_apply, Set.mem_Ioo]
  by_cases hx0 : 0 ≤ x
  · simp only [hx0, ↓reduceIte]
    by_cases hxeq : x = 0
    · subst hxeq; simp
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxeq)
      have hexp : 4 * Real.exp (-3 * a ^ 2 / 4) * ((x / 2) * Real.exp (-(x / 2) ^ 2)) =
          2 * x * Real.exp (-3 * a ^ 2 / 4 - (x / 2) ^ 2) := by
        rw [show -3 * a ^ 2 / 4 - (x / 2) ^ 2 = -3 * a ^ 2 / 4 + -(x / 2) ^ 2 by ring,
          Real.exp_add]; ring
      rw [hexp, mul_lt_mul_iff_right₀ (by positivity), Real.exp_lt_exp]
      exact ⟨fun h ↦ ⟨hxpos, by nlinarith⟩, fun ⟨_, hxa⟩ ↦ by nlinarith⟩
  · simp only [hx0, ↓reduceIte, mul_zero, lt_self_iff_false, false_iff, not_and]
    exact fun hp ↦ False.elim (hx0 hp.le)

private lemma weibull_strictSet₂_eq {a : ℝ} (ha : 0 < a) :
    binaryStrictSet₂ weibullF weibullG (4 * Real.exp (-3 * a ^ 2 / 4)) = Set.Ioi a := by
  ext x
  rw [mem_binaryStrictSet₂_iff, weibullF_apply, weibullG_apply, Set.mem_Ioi]
  by_cases hx0 : 0 ≤ x
  · simp only [hx0, ↓reduceIte]
    by_cases hxeq : x = 0
    · subst hxeq; simp [ha.not_gt]
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxeq)
      have hexp : 4 * Real.exp (-3 * a ^ 2 / 4) * ((x / 2) * Real.exp (-(x / 2) ^ 2)) =
          2 * x * Real.exp (-3 * a ^ 2 / 4 - (x / 2) ^ 2) := by
        rw [show -3 * a ^ 2 / 4 - (x / 2) ^ 2 = -3 * a ^ 2 / 4 + -(x / 2) ^ 2 by ring,
          Real.exp_add]; ring
      rw [hexp, mul_lt_mul_iff_right₀ (by positivity), Real.exp_lt_exp]
      exact ⟨fun h ↦ by nlinarith, fun hax ↦ by nlinarith⟩
  · simp only [hx0, ↓reduceIte, mul_zero, lt_self_iff_false, false_iff]
    exact fun hax ↦ hx0 (le_trans ha.le hax.le)

private lemma weibull_boundarySet_eq {a : ℝ} (ha : 0 < a) :
    binaryBoundarySet weibullF weibullG (4 * Real.exp (-3 * a ^ 2 / 4)) = Set.Iic 0 ∪ {a} := by
  ext x
  rw [mem_binaryBoundarySet_iff, Set.mem_union, Set.mem_Iic, Set.mem_singleton_iff]
  have h1 := Set.ext_iff.mp (weibull_strictSet₁_eq ha) x
  have h2 := Set.ext_iff.mp (weibull_strictSet₂_eq ha) x
  rw [mem_binaryStrictSet₁_iff, Set.mem_Ioo] at h1
  rw [mem_binaryStrictSet₂_iff, Set.mem_Ioi] at h2
  constructor
  · intro heq
    rw [heq] at h1 h2
    simp only [lt_self_iff_false, false_iff] at h1 h2
    by_cases hx0 : x ≤ 0
    · exact Or.inl hx0
    · push Not at hx0
      refine Or.inr (le_antisymm (not_lt.mp fun hlt ↦ h2 hlt)
        (not_lt.mp fun hlt ↦ h1 ⟨hx0, hlt⟩))
  · intro hx
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := h2.mp hlt; rcases hx with hx0 | rfl <;> linarith
    · have := h1.mp hgt; rcases hx with hx0 | rfl <;> linarith

private lemma weibull_binaryMass₁_eq {a : ℝ} (ha : 0 < a) :
    binaryMass₁ volume weibullF weibullG (4 * Real.exp (-3 * a ^ 2 / 4)) =
      1 - Real.exp (-a ^ 2) := by
  rw [binaryMass₁_def, weibull_strictSet₁_eq ha, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ha.le]
  have hcongr : EqOn weibullF (fun x ↦ 2 * x * Real.exp (-x ^ 2)) (Set.uIcc 0 a) := by
    intro x hx; rw [Set.uIcc_of_le ha.le] at hx; simp [weibullF_apply, hx.1]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_neg_exp_neg_sq x)
      ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x * Real.exp (-x ^ 2)).intervalIntegrable 0 a)]
  norm_num; ring

private lemma weibull_binaryMass₂_eq {a : ℝ} (ha : 0 < a) :
    binaryMass₂ volume weibullF weibullG (4 * Real.exp (-3 * a ^ 2 / 4)) =
      Real.exp (-(a / 2) ^ 2) := by
  rw [binaryMass₂_def, weibull_strictSet₂_eq ha]
  have hcongr : EqOn weibullG (fun x ↦ (x / 2) * Real.exp (-(x / 2) ^ 2)) (Set.Ioi a) := by
    intro x hx; simp [weibullG_apply, le_trans ha.le (le_of_lt hx)]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ ↦ hasDerivAt_neg_exp_neg_half_sq x)
      (fun x hx ↦ by have : 0 ≤ x := le_trans ha.le (le_of_lt hx); positivity)
      tendsto_neg_exp_neg_half_sq_atTop]
  ring

/-- **Weibull Example (Section 4, Figure 2)**: For the Weibull densities `weibullF` and `weibullG`,
there exists a positive threshold `tStar` (corresponding to `u^4 + u = 1` with `u = exp(-a^2/4)`)
and a measurable boundary partition `(B₁, B₂)` such that `Δ(tStar) = 0`, both boundary masses
vanish, and the induced partition is symmetric and minimizes `maxGershgorinRadius`. -/
theorem exists_weibull_waterLevel_optimal :
    ∃ (tStar : ℝ) (B₁ B₂ : Set ℝ),
      0 < tStar ∧
      MeasurableSet B₁ ∧ MeasurableSet B₂ ∧
      Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = binaryBoundarySet weibullF weibullG tStar ∧
      binaryMassDiff volume weibullF weibullG tStar = 0 ∧
      binaryBoundaryMass₁ volume weibullF B₁ = 0 ∧
      binaryBoundaryMass₂ volume weibullG B₂ = 0 ∧
      let UStar := binaryPartition weibullF weibullG tStar B₁ B₂
      let p : Fin 2 → ℝ → ℝ := ![weibullF, weibullG]
      (confusionMatrix volume p UStar).IsSymm ∧
        ∀ U' : Fin 2 → Set ℝ, IsMeasurablePartition U' →
          maxGershgorinRadius (confusionMatrix volume p UStar) ≤
            maxGershgorinRadius (confusionMatrix volume p U') := by
  obtain ⟨u, huIcc, hu_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    (by fun_prop : Continuous fun u : ℝ ↦ u ^ 4 + u).continuousOn
    (by norm_num : (1 : ℝ) ∈ Set.Icc ((0 : ℝ) ^ 4 + 0) ((1 : ℝ) ^ 4 + 1))
  have hu_pos : 0 < u := by
    by_contra hle; have hu0 : u = 0 := le_antisymm (not_lt.mp hle) huIcc.1
    rw [hu0] at hu_eq; norm_num at hu_eq
  have hu_lt_one : u < 1 := by
    by_contra hge; have hu1 : u = 1 := le_antisymm huIcc.2 (not_lt.mp hge)
    rw [hu1] at hu_eq; norm_num at hu_eq
  have hlog_neg : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu_pos hu_lt_one)
  let a : ℝ := 2 * Real.sqrt (-Real.log u)
  have ha_pos : 0 < a := mul_pos two_pos (Real.sqrt_pos.mpr hlog_neg)
  have ha_sq : a ^ 2 = -4 * Real.log u := by
    dsimp [a]; rw [mul_pow, Real.sq_sqrt hlog_neg.le]; ring
  have hexp_quarter : Real.exp (-(a / 2) ^ 2) = u := by
    rw [show -(a / 2) ^ 2 = Real.log u by linarith, Real.exp_log hu_pos]
  have hexp_full : Real.exp (-a ^ 2) = u ^ 4 := by
    rw [show -a ^ 2 = (4 : ℝ) * Real.log u by linarith, ← Real.log_rpow hu_pos 4,
      Real.exp_log (Real.rpow_pos_of_pos hu_pos 4)]
    norm_cast
  let tStar : ℝ := 4 * Real.exp (-3 * a ^ 2 / 4)
  have htStar_pos : 0 < tStar := by dsimp [tStar]; positivity
  let B₁ : Set ℝ := Set.Iic 0
  let B₂ : Set ℝ := {a}
  have hdisj : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rw [Set.mem_Iic] at hx1; rw [Set.mem_singleton_iff] at hx2; linarith
  have hdiff0 : binaryMassDiff volume weibullF weibullG tStar = 0 := by
    rw [binaryMassDiff_def, weibull_binaryMass₁_eq ha_pos, weibull_binaryMass₂_eq ha_pos,
      hexp_full, hexp_quarter]
    linarith
  have hb₁_zero : binaryBoundaryMass₁ volume weibullF B₁ = 0 := by
    rw [binaryBoundaryMass₁_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [Set.mem_Iic] at hx
    by_cases h0 : x = 0
    · subst h0; simp [weibullF_apply]
    · simp [weibullF_apply, not_le.mpr (lt_of_le_of_ne hx h0)]
  have hb₂_zero : binaryBoundaryMass₂ volume weibullG B₂ = 0 := by
    rw [binaryBoundaryMass₂_def]
    exact IsCondPDF.setIntegral_eq_zero_of_measure_zero weibullG (measure_singleton a)
  have hbal : binaryMass₁ volume weibullF weibullG tStar + binaryBoundaryMass₁ volume weibullF B₁ =
      binaryMass₂ volume weibullF weibullG tStar + binaryBoundaryMass₂ volume weibullG B₂ := by
    rw [binaryMassDiff_def] at hdiff0; linarith
  exact ⟨tStar, B₁, B₂, htStar_pos, measurableSet_Iic, measurableSet_singleton a, hdisj,
    (weibull_boundarySet_eq ha_pos).symm, hdiff0, hb₁_zero, hb₂_zero,
    waterLeveling_minimizes_maxGershgorinRadius isCondPDF_weibullF isCondPDF_weibullG
      htStar_pos measurableSet_Iic (measurableSet_singleton a) hdisj
      (weibull_boundarySet_eq ha_pos).symm hbal⟩

/-- `weibullF` coincides with the canonical Weibull PDF of shape `2` and scale `1`. -/
theorem weibullF_eq_weibullPDFReal :
    weibullF = TauCeti.Probability.weibullPDFReal 2 1 := by
  ext x
  rw [weibullF_apply]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [hx.not_ge, ↓reduceIte]
    exact (TauCeti.Probability.weibullPDFReal_of_nonpos hx.le 2 1).symm
  · simp only [le_rfl, ↓reduceIte, mul_zero, zero_mul]
    exact (TauCeti.Probability.weibullPDFReal_of_nonpos le_rfl 2 1).symm
  · simp only [hx.le, ↓reduceIte]
    rw [TauCeti.Probability.weibullPDFReal_of_pos (by norm_num) (by norm_num) hx,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      show (x / 1 : ℝ) ^ (2 : ℝ) = x ^ 2 by rw [div_one]; norm_cast]
    ring_nf

/-- `weibullG` coincides with the canonical Weibull PDF of shape `2` and scale `2`. -/
theorem weibullG_eq_weibullPDFReal :
    weibullG = TauCeti.Probability.weibullPDFReal 2 2 := by
  ext x
  rw [weibullG_apply]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [hx.not_ge, ↓reduceIte]
    exact (TauCeti.Probability.weibullPDFReal_of_nonpos hx.le 2 2).symm
  · simp only [le_rfl, ↓reduceIte, zero_div, zero_mul]
    exact (TauCeti.Probability.weibullPDFReal_of_nonpos le_rfl 2 2).symm
  · simp only [hx.le, ↓reduceIte]
    rw [TauCeti.Probability.weibullPDFReal_of_pos (by norm_num) (by norm_num) hx,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      show (x / 2 : ℝ) ^ (2 : ℝ) = (x / 2) ^ 2 by norm_cast]
    ring_nf

private lemma weibull_log_ratio_eq {x : ℝ} (hx : 0 < x) :
    Real.log (weibullG x / weibullF x) = Real.log (1 / 4) + 3 * x ^ 2 / 4 := by
  rw [weibullF_apply, weibullG_apply]
  simp only [hx.le, ↓reduceIte]
  have hratio : ((x / 2) * Real.exp (-(x / 2) ^ 2)) / (2 * x * Real.exp (-x ^ 2)) =
      (1 / 4 : ℝ) * Real.exp (3 * x ^ 2 / 4) := by
    rw [show (3 * x ^ 2 / 4 : ℝ) = -(x / 2) ^ 2 - (-x ^ 2) by ring, Real.exp_sub]
    field_simp [hx.ne']
    ring
  rw [hratio, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]

/-- The log-likelihood ratio `log (weibullG x / weibullF x)` is strictly increasing on `(0, ∞)`
(Section 4, Figure 2 bottom-left). -/
theorem weibull_log_ratio_strictMonoOn :
    StrictMonoOn (fun x ↦ Real.log (weibullG x / weibullF x)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [weibull_log_ratio_eq (Set.mem_Ioi.mp hx), weibull_log_ratio_eq (Set.mem_Ioi.mp hy)]
  have hsq : x ^ 2 < y ^ 2 := by nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]
  linarith

private lemma weibull_binaryMassDiff_of_four_le {t : ℝ} (ht : 4 ≤ t) :
    binaryMassDiff volume weibullF weibullG t = -1 := by
  have hcmp : ∀ x : ℝ, 0 < x → weibullF x < t * weibullG x := fun x hx ↦ by
    rw [weibullF_apply, weibullG_apply]
    simp only [hx.le, ↓reduceIte]
    have hexp : Real.exp (-x ^ 2) < Real.exp (-(x / 2) ^ 2) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hcoeff : 2 * x ≤ t * (x / 2) := by nlinarith
    calc
      2 * x * Real.exp (-x ^ 2) < 2 * x * Real.exp (-(x / 2) ^ 2) :=
        mul_lt_mul_of_pos_left hexp (by positivity)
      _ ≤ t * (x / 2) * Real.exp (-(x / 2) ^ 2) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
      _ = t * ((x / 2) * Real.exp (-(x / 2) ^ 2)) := by ring
  have hs1 : binaryStrictSet₁ weibullF weibullG t = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    rw [mem_binaryStrictSet₁_iff] at hx
    rcases le_or_gt x 0 with hx0 | hx0
    · by_cases hxeq : x = 0
      · subst hxeq; simp [weibullF_apply, weibullG_apply] at hx
      · simp [weibullF_apply, weibullG_apply, not_le.mpr (lt_of_le_of_ne hx0 hxeq)] at hx
    · exact (hcmp x hx0).not_gt hx
  have hs2 : binaryStrictSet₂ weibullF weibullG t = Set.Ioi 0 := by
    ext x
    rw [mem_binaryStrictSet₂_iff, Set.mem_Ioi]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hcmp x hx⟩
    by_contra hle; push Not at hle
    by_cases hxeq : x = 0
    · subst hxeq; simp [weibullF_apply, weibullG_apply] at hx
    · simp [weibullF_apply, weibullG_apply, not_le.mpr (lt_of_le_of_ne hle hxeq)] at hx
  have hm1 : binaryMass₁ volume weibullF weibullG t = 0 := by
    rw [binaryMass₁_def, hs1, setIntegral_empty]
  have hm2 : binaryMass₂ volume weibullF weibullG t = 1 := by
    rw [binaryMass₂_def, hs2]
    have hcomp : ∫ x in (Set.Ioi (0 : ℝ))ᶜ, weibullG x = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [Set.mem_compl_iff, Set.mem_Ioi, not_lt] at hx
      by_cases hxeq : x = 0
      · subst hxeq; simp [weibullG_apply]
      · simp [weibullG_apply, not_le.mpr (lt_of_le_of_ne hx hxeq)]
    linarith [integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) isCondPDF_weibullG.integrable,
      isCondPDF_weibullG.integral_eq_one]
  rw [binaryMassDiff_def, hm1, hm2]; norm_num

private lemma weibull_binaryMassDiff_strictAntiOn :
    StrictAntiOn (binaryMassDiff volume weibullF weibullG) (Set.Ioo 0 4) := by
  let a : ℝ → ℝ := fun t ↦ 2 * Real.sqrt (-Real.log (t / 4) / 3)
  have ha_pos : ∀ {t : ℝ}, t ∈ Set.Ioo 0 4 → 0 < a t := fun {t} ht ↦ by
    have hlog : Real.log (t / 4) < 0 := Real.log_neg (by linarith [ht.1]) (by linarith [ht.2])
    exact mul_pos two_pos (Real.sqrt_pos.mpr (by linarith))
  have ha_eq : ∀ {t : ℝ}, t ∈ Set.Ioo 0 4 → t = 4 * Real.exp (-3 * (a t) ^ 2 / 4) :=
    fun {t} ht ↦ by
      have hlog : Real.log (t / 4) < 0 := Real.log_neg (by linarith [ht.1]) (by linarith [ht.2])
      have hsq : (a t) ^ 2 = 4 * (-Real.log (t / 4) / 3) := by
        dsimp [a]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      rw [show -3 * (a t) ^ 2 / 4 = Real.log (t / 4) by linarith,
        Real.exp_log (by linarith [ht.1])]
      ring
  intro t₁ ht₁ t₂ ht₂ hlt
  have hlog_lt : Real.log (t₁ / 4) < Real.log (t₂ / 4) :=
    Real.log_lt_log (by linarith [ht₁.1]) (by linarith)
  have hlog2 : Real.log (t₂ / 4) < 0 := Real.log_neg (by linarith [ht₂.1]) (by linarith [ht₂.2])
  have ha_lt : a t₂ < a t₁ := by
    dsimp [a]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by linarith) (by linarith)) two_pos
  have ha1 := ha_pos ht₁
  have ha2 := ha_pos ht₂
  have hdiff1 : binaryMassDiff volume weibullF weibullG t₁ =
      1 - Real.exp (-(a t₁) ^ 2) - Real.exp (-(a t₁ / 2) ^ 2) := by
    conv_lhs => rw [ha_eq ht₁]
    rw [binaryMassDiff_def, weibull_binaryMass₁_eq ha1, weibull_binaryMass₂_eq ha1]
  have hdiff2 : binaryMassDiff volume weibullF weibullG t₂ =
      1 - Real.exp (-(a t₂) ^ 2) - Real.exp (-(a t₂ / 2) ^ 2) := by
    conv_lhs => rw [ha_eq ht₂]
    rw [binaryMassDiff_def, weibull_binaryMass₁_eq ha2, weibull_binaryMass₂_eq ha2]
  have hexp1 : Real.exp (-(a t₁) ^ 2) < Real.exp (-(a t₂) ^ 2) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hexp2 : Real.exp (-(a t₁ / 2) ^ 2) < Real.exp (-(a t₂ / 2) ^ 2) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith

/-- There exists a unique positive water-leveling threshold `tStar > 0` satisfying
`binaryMassDiff volume weibullF weibullG tStar = 0` (Section 4, Figure 2). -/
theorem existsUnique_weibull_waterLevel_threshold :
    ∃! tStar : ℝ, 0 < tStar ∧ binaryMassDiff volume weibullF weibullG tStar = 0 := by
  obtain ⟨tStar, _, _, htStar_pos, _, _, _, _, hdiff0, _⟩ := exists_weibull_waterLevel_optimal
  refine ⟨tStar, ⟨htStar_pos, hdiff0⟩, fun t ⟨ht_pos, ht_diff⟩ ↦ ?_⟩
  have hlt4 : ∀ {s : ℝ}, 0 < s → binaryMassDiff volume weibullF weibullG s = 0 → s < 4 := by
    intro s _ hs_diff
    by_contra hge
    push Not at hge
    rw [weibull_binaryMassDiff_of_four_le hge] at hs_diff
    norm_num at hs_diff
  have ht_mem : t ∈ Set.Ioo 0 4 := ⟨ht_pos, hlt4 ht_pos ht_diff⟩
  have htStar_mem : tStar ∈ Set.Ioo 0 4 := ⟨htStar_pos, hlt4 htStar_pos hdiff0⟩
  rcases lt_trichotomy t tStar with hlt | rfl | hgt
  · have := weibull_binaryMassDiff_strictAntiOn ht_mem htStar_mem hlt; linarith
  · rfl
  · have := weibull_binaryMassDiff_strictAntiOn htStar_mem ht_mem hgt; linarith

/-! ### Section 4, Eqs. (38a)–(38b), Figure 3: Bivariate Gaussian Distributions -/

/-- First bivariate Gaussian PDF `f(x, y) = (2π)⁻¹ exp(-x^2 / 2 - y^2 / 2)` (Eq. 38a). -/
@[nolint defsWithUnderscore]
noncomputable def gaussian2DF (p : ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * Real.exp (-p.1 ^ 2 / 2 - p.2 ^ 2 / 2)

/-- Unfolding lemma for `gaussian2DF`. -/
lemma gaussian2DF_def :
    gaussian2DF = fun p : ℝ × ℝ ↦ (1 / (2 * Real.pi)) * Real.exp (-p.1 ^ 2 / 2 - p.2 ^ 2 / 2) := by
  unfold gaussian2DF; rfl

/-- Pointwise evaluation of `gaussian2DF`. -/
@[simp]
lemma gaussian2DF_apply (p : ℝ × ℝ) :
    gaussian2DF p = (1 / (2 * Real.pi)) * Real.exp (-p.1 ^ 2 / 2 - p.2 ^ 2 / 2) := by
  unfold gaussian2DF; rfl

/-- Second bivariate Gaussian PDF `g(x, y) = (4π)⁻¹ exp(-x^2 / 8 - (y - 2)^2 / 2)` (Eq. 38b). -/
@[nolint defsWithUnderscore]
noncomputable def gaussian2DG (p : ℝ × ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * Real.exp (-p.1 ^ 2 / 8 - (p.2 - 2) ^ 2 / 2)

/-- Unfolding lemma for `gaussian2DG`. -/
lemma gaussian2DG_def :
    gaussian2DG = fun p : ℝ × ℝ ↦
      (1 / (4 * Real.pi)) * Real.exp (-p.1 ^ 2 / 8 - (p.2 - 2) ^ 2 / 2) := by
  unfold gaussian2DG; rfl

/-- Pointwise evaluation of `gaussian2DG`. -/
@[simp]
lemma gaussian2DG_apply (p : ℝ × ℝ) :
    gaussian2DG p = (1 / (4 * Real.pi)) * Real.exp (-p.1 ^ 2 / 8 - (p.2 - 2) ^ 2 / 2) := by
  unfold gaussian2DG; rfl

private lemma integral_std_gaussian_1d :
    ∫ x : ℝ, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) = 1 := by
  rw [integral_const_mul, integral_gaussian (1 / 2 : ℝ),
    show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  exact one_div_mul_cancel (Real.sqrt_ne_zero'.mpr (by positivity))

private lemma integral_var4_gaussian_1d :
    ∫ x : ℝ, (1 / Real.sqrt (8 * Real.pi)) * Real.exp (-(1 / 8 : ℝ) * x ^ 2) = 1 := by
  rw [integral_const_mul, integral_gaussian (1 / 8 : ℝ),
    show Real.pi / (1 / 8 : ℝ) = 8 * Real.pi by ring]
  exact one_div_mul_cancel (Real.sqrt_ne_zero'.mpr (by positivity))

/-- `gaussian2DF` is a valid conditional PDF on `ℝ × ℝ` with respect to Lebesgue measure. -/
theorem isCondPDF_gaussian2DF : IsCondPDF volume gaussian2DF := by
  rw [isCondPDF_iff]
  refine ⟨by rw [gaussian2DF_def]; fun_prop, fun p ↦ by rw [gaussian2DF_apply]; positivity, ?_⟩
  let fx : ℝ → ℝ := fun x ↦ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
  have hprod : gaussian2DF = fun p : ℝ × ℝ ↦ fx p.1 * fx p.2 := by
    ext p; dsimp [fx]; rw [gaussian2DF_apply]
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    calc
      (1 / (2 * Real.pi)) * Real.exp (-p.1 ^ 2 / 2 - p.2 ^ 2 / 2)
        = (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))) *
            (Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2)) := by
              rw [hsq, ← Real.exp_add]; congr 2; ring
      _ = fx p.1 * fx p.2 := by dsimp [fx]; ring
  rw [hprod, Measure.volume_eq_prod, integral_prod_mul, integral_std_gaussian_1d, one_mul]

/-- `gaussian2DG` is a valid conditional PDF on `ℝ × ℝ` with respect to Lebesgue measure. -/
theorem isCondPDF_gaussian2DG : IsCondPDF volume gaussian2DG := by
  rw [isCondPDF_iff]
  refine ⟨by rw [gaussian2DG_def]; fun_prop, fun p ↦ by rw [gaussian2DG_apply]; positivity, ?_⟩
  let fx : ℝ → ℝ := fun x ↦ (1 / Real.sqrt (8 * Real.pi)) * Real.exp (-(1 / 8 : ℝ) * x ^ 2)
  let fy : ℝ → ℝ := fun y ↦
    (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * (y - 2) ^ 2)
  have hprod : gaussian2DG = fun p : ℝ × ℝ ↦ fx p.1 * fy p.2 := by
    ext p; dsimp [fx, fy]; rw [gaussian2DG_apply]
    have hsq : Real.sqrt (8 * Real.pi) * Real.sqrt (2 * Real.pi) = 4 * Real.pi := by
      rw [← Real.sqrt_mul (by positivity),
        show 8 * Real.pi * (2 * Real.pi) = (4 * Real.pi) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    calc
      (1 / (4 * Real.pi)) * Real.exp (-p.1 ^ 2 / 8 - (p.2 - 2) ^ 2 / 2)
        = (1 / (Real.sqrt (8 * Real.pi) * Real.sqrt (2 * Real.pi))) *
            (Real.exp (-(1 / 8 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 2 : ℝ) * (p.2 - 2) ^ 2)) := by
              rw [hsq, ← Real.exp_add]; congr 2; ring
      _ = fx p.1 * fy p.2 := by dsimp [fx, fy]; ring
  have hfy : ∫ y : ℝ, fy y = 1 := by
    rw [integral_sub_right_eq_self
      (fun y : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) 2,
      integral_std_gaussian_1d]
  rw [hprod, Measure.volume_eq_prod, integral_prod_mul, integral_var4_gaussian_1d, hfy, mul_one]

/-- **2D Gaussian Parabolic Boundary (Section 4, Eqs. 38a–38b, Figure 3)**: For any positive
likelihood-ratio threshold `t > 0`, the boundary `{p | gaussian2DF p = t * gaussian2DG p}` is the
downward-opening parabola `y = -(3 / 16) * x^2 + 1 - (1 / 2) * log (t / 2)`. -/
theorem gaussian2D_boundary_iff {t x y : ℝ} (ht : 0 < t) :
    gaussian2DF (x, y) = t * gaussian2DG (x, y) ↔
      y = -(3 / 16 : ℝ) * x ^ 2 + 1 - (1 / 2 : ℝ) * Real.log (t / 2) := by
  have hf_pos : 0 < gaussian2DF (x, y) := by rw [gaussian2DF_apply]; positivity
  have hg_pos : 0 < gaussian2DG (x, y) := by rw [gaussian2DG_apply]; positivity
  have hlog_iff : gaussian2DF (x, y) = t * gaussian2DG (x, y) ↔
      Real.log (gaussian2DF (x, y)) = Real.log (t * gaussian2DG (x, y)) :=
    ⟨fun h ↦ by rw [h], fun h ↦ Real.log_injOn_pos hf_pos (mul_pos ht hg_pos) h⟩
  have hlog4 : Real.log (4 * Real.pi) = Real.log 2 + (Real.log 2 + Real.log Real.pi) := by
    rw [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring,
      Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by norm_num) Real.pi_pos.ne']
  rw [hlog_iff, gaussian2DF_apply, gaussian2DG_apply,
    Real.log_mul (by positivity) (by positivity), Real.log_mul ht.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_exp,
    Real.log_div one_ne_zero (by positivity), Real.log_one,
    Real.log_div one_ne_zero (by positivity), Real.log_one,
    Real.log_div ht.ne' (by norm_num), hlog4,
    Real.log_mul (by norm_num) Real.pi_pos.ne']
  dsimp only
  have hquad : -x ^ 2 / 2 - y ^ 2 / 2 - (-x ^ 2 / 8 - (y - 2) ^ 2 / 2) =
      -3 * x ^ 2 / 8 - 2 * y + 2 := by ring
  constructor
  · intro h
    have hdiff : (-x ^ 2 / 2 - y ^ 2 / 2) - (-x ^ 2 / 8 - (y - 2) ^ 2 / 2) =
        Real.log t - Real.log 2 := by linarith
    rw [hquad] at hdiff
    linarith
  · intro hy
    have h1 : (-x ^ 2 / 2 - y ^ 2 / 2) - (-x ^ 2 / 8 - (y - 2) ^ 2 / 2) =
        Real.log t - Real.log 2 := by rw [hquad, hy]; ring
    linarith

private lemma gaussian2D_log_sub {t x y : ℝ} (ht : 0 < t) :
    Real.log (gaussian2DF (x, y)) - Real.log (t * gaussian2DG (x, y)) =
      2 * (-(3 / 16 : ℝ) * x ^ 2 + 1 - (1 / 2 : ℝ) * Real.log (t / 2) - y) := by
  have hlog4 : Real.log (4 * Real.pi) = Real.log 2 + (Real.log 2 + Real.log Real.pi) := by
    rw [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring,
      Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by norm_num) Real.pi_pos.ne']
  rw [gaussian2DF_apply, gaussian2DG_apply,
    Real.log_mul (by positivity) (by positivity), Real.log_mul ht.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_exp,
    Real.log_div one_ne_zero (by positivity), Real.log_one,
    Real.log_div one_ne_zero (by positivity), Real.log_one,
    Real.log_div ht.ne' (by norm_num), hlog4,
    Real.log_mul (by norm_num) Real.pi_pos.ne']
  dsimp only
  ring

/-- Strict class-1 decision region for the 2D Gaussian example (Section 4, Eqs. 38a–38b, Fig. 3):
`t * gaussian2DG (x, y) < gaussian2DF (x, y)` iff `(x, y)` lies strictly below the parabola. -/
theorem gaussian2D_gt_iff {t x y : ℝ} (ht : 0 < t) :
    t * gaussian2DG (x, y) < gaussian2DF (x, y) ↔
      y < -(3 / 16 : ℝ) * x ^ 2 + 1 - (1 / 2 : ℝ) * Real.log (t / 2) := by
  have hf_pos : 0 < gaussian2DF (x, y) := by rw [gaussian2DF_apply]; positivity
  have hg_pos : 0 < gaussian2DG (x, y) := by rw [gaussian2DG_apply]; positivity
  rw [← Real.log_lt_log_iff (mul_pos ht hg_pos) hf_pos, ← sub_pos, gaussian2D_log_sub ht]
  constructor <;> intro h <;> linarith

/-- Strict class-2 decision region for the 2D Gaussian example (Section 4, Eqs. 38a–38b, Fig. 3):
`gaussian2DF (x, y) < t * gaussian2DG (x, y)` iff `(x, y)` lies strictly above the parabola. -/
theorem gaussian2D_lt_iff {t x y : ℝ} (ht : 0 < t) :
    gaussian2DF (x, y) < t * gaussian2DG (x, y) ↔
      -(3 / 16 : ℝ) * x ^ 2 + 1 - (1 / 2 : ℝ) * Real.log (t / 2) < y := by
  have hf_pos : 0 < gaussian2DF (x, y) := by rw [gaussian2DF_apply]; positivity
  have hg_pos : 0 < gaussian2DG (x, y) := by rw [gaussian2DG_apply]; positivity
  rw [← Real.log_lt_log_iff hf_pos (mul_pos ht hg_pos), ← sub_neg, gaussian2D_log_sub ht]
  constructor <;> intro h <;> linarith

/-- The parabolic decision boundary `{p | gaussian2DF p = t * gaussian2DG p}` has Lebesgue
measure zero in `ℝ × ℝ` for every `t > 0`. -/
theorem gaussian2D_boundary_measure_zero {t : ℝ} (ht : 0 < t) :
    volume (binaryBoundarySet gaussian2DF gaussian2DG t) = 0 := by
  have hmeas : MeasurableSet (binaryBoundarySet gaussian2DF gaussian2DG t) := by
    rw [binaryBoundarySet_def]
    exact measurableSet_eq_fun isCondPDF_gaussian2DF.measurable
      (measurable_const.mul isCondPDF_gaussian2DG.measurable)
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' binaryBoundarySet gaussian2DF gaussian2DG t) = 0 :=
    fun x ↦ by
      have hpre : Prod.mk x ⁻¹' binaryBoundarySet gaussian2DF gaussian2DG t =
          {-(3 / 16 : ℝ) * x ^ 2 + 1 - (1 / 2 : ℝ) * Real.log (t / 2)} := by
        ext y
        simp only [Set.mem_preimage, mem_binaryBoundarySet_iff, gaussian2D_boundary_iff ht,
          Set.mem_singleton_iff]
      rw [hpre, Real.volume_singleton]
  simp [hslice]

private lemma isAtomless_volume_prod : IsAtomless (volume : Measure (ℝ × ℝ)) := by
  have hnull : NullSingletonClass (volume : Measure (ℝ × ℝ)) := ⟨fun p ↦ by
    rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_singleton p)]
    have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' ({p} : Set (ℝ × ℝ))) = 0 := fun x ↦ by
      by_cases hx : x = p.1
      · subst hx
        have hpre : Prod.mk p.1 ⁻¹' ({p} : Set (ℝ × ℝ)) = {p.2} := by
          ext y; simp [Prod.ext_iff]
        rw [hpre, Real.volume_singleton]
      · have hpre : Prod.mk x ⁻¹' ({p} : Set (ℝ × ℝ)) = ∅ := by
          ext y; simp [Prod.ext_iff, hx]
        rw [hpre, measure_empty]
    simp [hslice]⟩
  exact isAtomless_iff_nullSingletonClass.mpr hnull

/-- **2D Gaussian Water-Leveling Optimality (Section 4, Eqs. 38a–38b, Figure 3)**: There exist
`tStar > 0` and a measurable boundary split `(B₁, B₂)` such that `Δ(tStar) = 0`, both boundary
masses vanish, and the induced partition is symmetric and minimizes `maxGershgorinRadius`. -/
theorem exists_gaussian2D_waterLevel_optimal :
    ∃ (tStar : ℝ) (B₁ B₂ : Set (ℝ × ℝ)),
      0 < tStar ∧
      MeasurableSet B₁ ∧ MeasurableSet B₂ ∧
      Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = binaryBoundarySet gaussian2DF gaussian2DG tStar ∧
      binaryMassDiff volume gaussian2DF gaussian2DG tStar = 0 ∧
      binaryBoundaryMass₁ volume gaussian2DF B₁ = 0 ∧
      binaryBoundaryMass₂ volume gaussian2DG B₂ = 0 ∧
      let UStar := binaryPartition gaussian2DF gaussian2DG tStar B₁ B₂
      let p : Fin 2 → (ℝ × ℝ) → ℝ := ![gaussian2DF, gaussian2DG]
      (confusionMatrix volume p UStar).IsSymm ∧
        ∀ U' : Fin 2 → Set (ℝ × ℝ), IsMeasurablePartition U' →
          maxGershgorinRadius (confusionMatrix volume p UStar) ≤
            maxGershgorinRadius (confusionMatrix volume p U') := by
  have _inst : IsAtomless (volume : Measure (ℝ × ℝ)) := isAtomless_volume_prod
  obtain ⟨tStar, B₁, B₂, htStar_pos, hB₁, hB₂, hdisj, hcov, hbal, hsymm, hopt⟩ :=
    exists_binary_waterLevel_optimal isCondPDF_gaussian2DF isCondPDF_gaussian2DG
  have hzero : volume (binaryBoundarySet gaussian2DF gaussian2DG tStar) = 0 :=
    gaussian2D_boundary_measure_zero htStar_pos
  have hB₁_zero : volume B₁ = 0 := measure_mono_null (hcov ▸ subset_union_left) hzero
  have hB₂_zero : volume B₂ = 0 := measure_mono_null (hcov ▸ subset_union_right) hzero
  have hb₁ : binaryBoundaryMass₁ volume gaussian2DF B₁ = 0 := by
    rw [binaryBoundaryMass₁_def]
    exact IsCondPDF.setIntegral_eq_zero_of_measure_zero gaussian2DF hB₁_zero
  have hb₂ : binaryBoundaryMass₂ volume gaussian2DG B₂ = 0 := by
    rw [binaryBoundaryMass₂_def]
    exact IsCondPDF.setIntegral_eq_zero_of_measure_zero gaussian2DG hB₂_zero
  have hdiff0 : binaryMassDiff volume gaussian2DF gaussian2DG tStar = 0 := by
    rw [binaryMassDiff_def]; linarith
  exact ⟨tStar, B₁, B₂, htStar_pos, hB₁, hB₂, hdisj, hcov, hdiff0, hb₁, hb₂, hsymm, hopt⟩

/-! ### Section 5.1, Example 1: Partially Disjoint Uniform Distributions -/

/-- Unit-width uniform density `u(x; y)` centered at `y` (Eq. 39). -/
@[nolint defsWithUnderscore]
noncomputable def unitUniform (y x : ℝ) : ℝ :=
  if y - 1 / 2 ≤ x ∧ x ≤ y + 1 / 2 then 1 else 0

/-- Unfolding lemma for `unitUniform`. -/
lemma unitUniform_def (y : ℝ) :
    unitUniform y = fun x ↦ if y - 1 / 2 ≤ x ∧ x ≤ y + 1 / 2 then 1 else 0 := by
  unfold unitUniform; rfl

/-- Pointwise evaluation of `unitUniform`. -/
@[simp]
lemma unitUniform_apply (y x : ℝ) :
    unitUniform y x = if y - 1 / 2 ≤ x ∧ x ≤ y + 1 / 2 then 1 else 0 := by
  unfold unitUniform; rfl

private lemma unitUniform_eq_indicator (y : ℝ) :
    unitUniform y = (Set.Icc (y - 1 / 2) (y + 1 / 2)).indicator (fun _ ↦ (1 : ℝ)) := by
  ext x; simp [unitUniform_apply, Set.indicator_apply]

private lemma setIntegral_unitUniform (y : ℝ) (D : Set ℝ) :
    ∫ x in D, unitUniform y x = volume.real (D ∩ Set.Icc (y - 1 / 2) (y + 1 / 2)) := by
  rw [unitUniform_eq_indicator, setIntegral_indicator measurableSet_Icc,
    setIntegral_const, smul_eq_mul, mul_one]

private lemma inter_Iic_Icc (a b c : ℝ) :
    Set.Iic b ∩ Set.Icc a c = Set.Icc a (min b c) := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

private lemma inter_Ioc_Icc_of_le_left {a b c d : ℝ} (hc : c ≤ a) :
    Set.Ioc a b ∩ Set.Icc c d = Set.Ioc a (min b d) := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, le_min_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, _, h4⟩ ↦ ⟨h1, h2, h4⟩,
    fun ⟨h1, h2, h4⟩ ↦ ⟨⟨h1, h2⟩, hc.trans h1.le, h4⟩⟩

private lemma inter_Ioc_Icc_of_le {a b c d : ℝ} (ha : a < c) :
    Set.Ioc a b ∩ Set.Icc c d = Set.Icc c (min b d) := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, le_min_iff]
  exact ⟨fun ⟨⟨_, h2⟩, h3, h4⟩ ↦ ⟨h3, h2, h4⟩,
    fun ⟨h3, h2, h4⟩ ↦ ⟨⟨ha.trans_le h3, h2⟩, h3, h4⟩⟩

private lemma inter_Ioi_Icc_of_lt {a c d : ℝ} (hc : c < a) :
    Set.Ioi a ∩ Set.Icc c d = Set.Ioc a d := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, (hc.trans h1).le, h3⟩⟩

private lemma inter_Ioi_Icc_empty {a c d : ℝ} (hd : d ≤ a) :
    Set.Ioi a ∩ Set.Icc c d = ∅ := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro h1 h2; linarith

private lemma inter_Iic_Icc_singleton {b c : ℝ} (hbc : b ≤ c) :
    Set.Iic b ∩ Set.Icc b c = {b} := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ le_antisymm h1 h2, fun h ↦ by subst h; exact ⟨le_rfl, le_rfl, hbc⟩⟩

/-- `unitUniform y` is a valid conditional PDF on `ℝ` with respect to Lebesgue measure. -/
theorem isCondPDF_unitUniform (y : ℝ) : IsCondPDF volume (unitUniform y) := by
  rw [isCondPDF_iff]
  refine ⟨by rw [unitUniform_eq_indicator]; exact measurable_const.indicator measurableSet_Icc,
    fun x ↦ by rw [unitUniform_apply]; split_ifs <;> norm_num, ?_⟩
  rw [unitUniform_eq_indicator, integral_indicator measurableSet_Icc, setIntegral_const,
    smul_eq_mul, mul_one, Real.volume_real_Icc, max_eq_left (by linarith)]
  ring

/-- Three partially disjoint unit-width uniform densities `p₁, p₂, p₃` (Eq. 40). -/
@[nolint defsWithUnderscore]
noncomputable def unif3PDF : Fin 3 → ℝ → ℝ :=
  ![unitUniform (1 / 2), unitUniform (7 / 5), unitUniform 2]

/-- Each density in `unif3PDF` is a conditional PDF. -/
theorem isCondPDF_unif3PDF (k : Fin 3) : IsCondPDF volume (unif3PDF k) := by
  fin_cases k <;> exact isCondPDF_unitUniform _

/-- Optimal threshold partition `U*` with cutoffs `x_{1,2} = 9 / 10` and `x_{2,3} = 17 / 10`
(Section 5.1, line 499). -/
@[nolint defsWithUnderscore]
noncomputable def unif3OptPartition : Fin 3 → Set ℝ :=
  ![Set.Iic (9 / 10), Set.Ioc (9 / 10) (17 / 10), Set.Ioi (17 / 10)]

/-- `unif3OptPartition` is a measurable partition of `ℝ`. -/
theorem isMeasurablePartition_unif3OptPartition : IsMeasurablePartition unif3OptPartition := by
  rw [isMeasurablePartition_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro j; fin_cases j
    · exact measurableSet_Iic
    · exact measurableSet_Ioc
    · exact measurableSet_Ioi
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [ne_eq, Fin.reduceFinMk, Fin.isValue, not_true_eq_false, Function.onFun,
        unif3OptPartition, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij ⊢
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Set.mem_Iic, Set.mem_Ioc] at h1 h2; linarith
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Set.mem_Iic, Set.mem_Ioi] at h1 h2; linarith
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Set.mem_Iic, Set.mem_Ioc] at h1 h2; linarith
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Set.mem_Ioc, Set.mem_Ioi] at h1 h2; linarith
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Set.mem_Iic, Set.mem_Ioi] at h1 h2; linarith
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Set.mem_Ioc, Set.mem_Ioi] at h1 h2; linarith
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases h1 : x ≤ 9 / 10
    · exact ⟨0, h1⟩
    · push Not at h1
      by_cases h2 : x ≤ 17 / 10
      · exact ⟨1, h1, h2⟩
      · push Not at h2
        exact ⟨2, h2⟩

/-- **Example 1 Confusion Matrix (Section 5.1, Eq. 41)**: Evaluating `confusionMatrix` on `unif3PDF`
and `unif3OptPartition` yields the exact matrix from Eq. (41). -/
theorem confusionMatrix_unif3OptPartition :
    confusionMatrix volume unif3PDF unif3OptPartition =
      Matrix.of ![![9 / 10, 0, 0], ![1 / 10, 4 / 5, 1 / 5], ![0, 1 / 5, 4 / 5]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [confusionMatrix_apply, Matrix.of_apply]
  · change (∫ r in Set.Iic (9 / 10), unitUniform (1 / 2) r) = 9 / 10
    rw [setIntegral_unitUniform, inter_Iic_Icc, Real.volume_real_Icc]; norm_num
  · change (∫ r in Set.Iic (9 / 10), unitUniform (7 / 5) r) = 0
    rw [setIntegral_unitUniform, show (7 / 5 : ℝ) - 1 / 2 = 9 / 10 by norm_num,
      inter_Iic_Icc_singleton (by norm_num)]
    simp [Measure.real]
  · change (∫ r in Set.Iic (9 / 10), unitUniform 2 r) = 0
    rw [setIntegral_unitUniform, inter_Iic_Icc, Real.volume_real_Icc]; norm_num
  · change (∫ r in Set.Ioc (9 / 10) (17 / 10), unitUniform (1 / 2) r) = 1 / 10
    rw [setIntegral_unitUniform, inter_Ioc_Icc_of_le_left (by norm_num), Real.volume_real_Ioc]
    norm_num
  · change (∫ r in Set.Ioc (9 / 10) (17 / 10), unitUniform (7 / 5) r) = 4 / 5
    rw [setIntegral_unitUniform, inter_Ioc_Icc_of_le_left (by norm_num), Real.volume_real_Ioc]
    norm_num
  · change (∫ r in Set.Ioc (9 / 10) (17 / 10), unitUniform 2 r) = 1 / 5
    rw [setIntegral_unitUniform, inter_Ioc_Icc_of_le (by norm_num), Real.volume_real_Icc]; norm_num
  · change (∫ r in Set.Ioi (17 / 10), unitUniform (1 / 2) r) = 0
    rw [setIntegral_unitUniform, inter_Ioi_Icc_empty (by norm_num)]; simp
  · change (∫ r in Set.Ioi (17 / 10), unitUniform (7 / 5) r) = 1 / 5
    rw [setIntegral_unitUniform, inter_Ioi_Icc_of_lt (by norm_num), Real.volume_real_Ioc]; norm_num
  · change (∫ r in Set.Ioi (17 / 10), unitUniform 2 r) = 4 / 5
    rw [setIntegral_unitUniform, inter_Ioi_Icc_of_lt (by norm_num), Real.volume_real_Ioc]; norm_num

/-- `unif3OptPartition` achieves `maxGershgorinRadius = 1 / 5`. -/
theorem maxGershgorinRadius_unif3OptPartition :
    maxGershgorinRadius (confusionMatrix volume unif3PDF unif3OptPartition) = 1 / 5 := by
  rw [confusionMatrix_unif3OptPartition]
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![9 / 10, 0, 0], ![1 / 10, 4 / 5, 1 / 5], ![0, 1 / 5, 4 / 5]]
  change maxGershgorinRadius M = 1 / 5
  apply le_antisymm
  · rw [maxGershgorinRadius_le_iff]
    intro j; fin_cases j <;> simp [M, gershgorinColRadius_apply] <;> norm_num
  · have h1 := gershgorinColRadius_le_maxGershgorinRadius M 1
    rw [gershgorinColRadius_apply] at h1
    norm_num [M] at h1; exact h1

/-- **Global Optimality in Example 1 (Section 5.1, line 506)**: For every measurable partition `U'`
of `ℝ`, `1 / 5 ≤ maxGershgorinRadius (confusionMatrix volume unif3PDF U')`. -/
theorem one_fifth_le_maxGershgorinRadius_unif3 {U' : Fin 3 → Set ℝ}
    (hU' : IsMeasurablePartition U') :
    1 / 5 ≤ maxGershgorinRadius (confusionMatrix volume unif3PDF U') := by
  let P' := confusionMatrix volume unif3PDF U'
  let m : ℝ → ℝ := fun x ↦ max (unif3PDF 1 x) (unif3PDF 2 x)
  have hm_eq : m = (Set.Icc (9 / 10 : ℝ) (5 / 2)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    have hu1 : unif3PDF 1 x = unitUniform (7 / 5) x := rfl
    have hu2 : unif3PDF 2 x = unitUniform 2 x := rfl
    dsimp [m]
    rw [hu1, hu2, unitUniform_apply, unitUniform_apply, Set.indicator_apply]
    by_cases h1 : 7 / 5 - 1 / 2 ≤ x ∧ x ≤ 7 / 5 + 1 / 2
    · have h3 : x ∈ Set.Icc (9 / 10 : ℝ) (5 / 2) := ⟨by linarith [h1.1], by linarith [h1.2]⟩
      by_cases h2 : 2 - 1 / 2 ≤ x ∧ x ≤ 2 + 1 / 2
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h h3))]; norm_num
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h h3))]; norm_num
    · by_cases h2 : 2 - 1 / 2 ≤ x ∧ x ≤ 2 + 1 / 2
      · have h3 : x ∈ Set.Icc (9 / 10 : ℝ) (5 / 2) := ⟨by linarith [h2.1], by linarith [h2.2]⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h h3))]; norm_num
      · have h3 : x ∉ Set.Icc (9 / 10 : ℝ) (5 / 2) := fun ⟨ha, hb⟩ ↦ by
          by_cases hmid : x ≤ 19 / 10
          · exact h1 ⟨by linarith, by linarith⟩
          · exact h2 ⟨by linarith, by linarith⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (h3 h))]; norm_num
  have hm_int : Integrable m volume := by
    rw [hm_eq]; exact continuousOn_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hm_val : ∫ x, m x = 8 / 5 := by
    rw [hm_eq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc]
    norm_num
  have h1_le : P' 1 1 ≤ ∫ x in U' 1, m x := by
    simp only [P', confusionMatrix_apply]
    exact setIntegral_mono_on ((isCondPDF_unif3PDF 1).integrableOn _) hm_int.integrableOn
      (hU'.measurableSet 1) fun x _ ↦ le_max_left _ _
  have h2_le : P' 2 2 ≤ ∫ x in U' 2, m x := by
    simp only [P', confusionMatrix_apply]
    exact setIntegral_mono_on ((isCondPDF_unif3PDF 2).integrableOn _) hm_int.integrableOn
      (hU'.measurableSet 2) fun x _ ↦ le_max_right _ _
  have hunion_int : (∫ x in U' 1, m x) + (∫ x in U' 2, m x) = ∫ x in U' 1 ∪ U' 2, m x :=
    (setIntegral_union (hU'.pairwise_disjoint (by decide : (1 : Fin 3) ≠ 2))
      (hU'.measurableSet 2) hm_int.integrableOn hm_int.integrableOn).symm
  have hsum_le : P' 1 1 + P' 2 2 ≤ 8 / 5 := by
    calc
      P' 1 1 + P' 2 2 ≤ ∫ x in U' 1 ∪ U' 2, m x := by linarith
      _ ≤ ∫ x, m x := setIntegral_le_integral hm_int
          (ae_of_all _ fun x ↦ le_max_of_le_left ((isCondPDF_unif3PDF 1).nonneg x))
      _ = 8 / 5 := hm_val
  have h1_rad := gershgorinColRadius_le_maxGershgorinRadius P' 1
  have h2_rad := gershgorinColRadius_le_maxGershgorinRadius P' 2
  simp only [gershgorinColRadius_apply] at h1_rad h2_rad
  linarith

/-- Alternative optimal partition with cutoff `x_{1,2} = 4 / 5` giving constant diagonal entries
`4 / 5` and the same optimal `maxGershgorinRadius = 1 / 5` (Section 5.1, line 507; Lemma 3). -/
@[nolint defsWithUnderscore]
noncomputable def unif3ConstDiagPartition : Fin 3 → Set ℝ :=
  ![Set.Iic (4 / 5), Set.Ioc (4 / 5) (17 / 10), Set.Ioi (17 / 10)]

/-- `unif3ConstDiagPartition` is a measurable partition of `ℝ`. -/
theorem isMeasurablePartition_unif3ConstDiagPartition :
    IsMeasurablePartition unif3ConstDiagPartition := by
  rw [isMeasurablePartition_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro j; fin_cases j
    · exact measurableSet_Iic
    · exact measurableSet_Ioc
    · exact measurableSet_Ioi
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [ne_eq, Fin.reduceFinMk, Fin.isValue, not_true_eq_false, Function.onFun,
        unif3ConstDiagPartition, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hij ⊢
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Set.mem_Iic, Set.mem_Ioc] at h1 h2; linarith
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Set.mem_Iic, Set.mem_Ioi] at h1 h2; linarith
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Set.mem_Iic, Set.mem_Ioc] at h1 h2; linarith
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Set.mem_Ioc, Set.mem_Ioi] at h1 h2; linarith
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Set.mem_Iic, Set.mem_Ioi] at h1 h2; linarith
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Set.mem_Ioc, Set.mem_Ioi] at h1 h2; linarith
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases h1 : x ≤ 4 / 5
    · exact ⟨0, h1⟩
    · push Not at h1
      by_cases h2 : x ≤ 17 / 10
      · exact ⟨1, h1, h2⟩
      · push Not at h2
        exact ⟨2, h2⟩

/-- `unif3ConstDiagPartition` produces constant diagonal entries equal to `4 / 5` and achieves the
optimal `maxGershgorinRadius = 1 / 5`. -/
theorem unif3ConstDiagPartition_diag_and_radius :
    (∀ j k : Fin 3,
      confusionMatrix volume unif3PDF unif3ConstDiagPartition j j = 4 / 5 ∧
      confusionMatrix volume unif3PDF unif3ConstDiagPartition j j =
        confusionMatrix volume unif3PDF unif3ConstDiagPartition k k) ∧
      maxGershgorinRadius (confusionMatrix volume unif3PDF unif3ConstDiagPartition) = 1 / 5 := by
  have hdiag : ∀ j : Fin 3,
      confusionMatrix volume unif3PDF unif3ConstDiagPartition j j = 4 / 5 := by
    intro j
    fin_cases j <;> simp only [confusionMatrix_apply]
    · change (∫ r in Set.Iic (4 / 5), unitUniform (1 / 2) r) = 4 / 5
      rw [setIntegral_unitUniform, inter_Iic_Icc, Real.volume_real_Icc]; norm_num
    · change (∫ r in Set.Ioc (4 / 5) (17 / 10), unitUniform (7 / 5) r) = 4 / 5
      rw [setIntegral_unitUniform, inter_Ioc_Icc_of_le (by norm_num), Real.volume_real_Icc]
      norm_num
    · change (∫ r in Set.Ioi (17 / 10), unitUniform 2 r) = 4 / 5
      rw [setIntegral_unitUniform, inter_Ioi_Icc_of_lt (by norm_num), Real.volume_real_Ioc]
      norm_num
  refine ⟨fun j k ↦ ⟨hdiag j, (hdiag j).trans (hdiag k).symm⟩, ?_⟩
  apply le_antisymm
  · rw [maxGershgorinRadius_le_iff]
    intro j; rw [gershgorinColRadius_apply, hdiag j]; norm_num
  · have h0 := gershgorinColRadius_le_maxGershgorinRadius
      (confusionMatrix volume unif3PDF unif3ConstDiagPartition) 0
    rw [gershgorinColRadius_apply, hdiag 0] at h0; linarith

/-! ### Section 5.1, Lemma 4: Non-Vacuous Three-Class Witness -/

private noncomputable def threeStepPDF (w₀ w₁ w₂ : ℝ) (x : ℝ) : ℝ :=
  (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ w₀) x +
    (Set.Ico (1 : ℝ) 2).indicator (fun _ ↦ w₁) x +
    (Set.Ico (2 : ℝ) 3).indicator (fun _ ↦ w₂) x

private lemma integrable_indicator_Ico_const (a b c : ℝ) :
    Integrable (fun x : ℝ ↦ (Set.Ico a b).indicator (fun _ ↦ c) x) volume :=
  (continuousOn_const.integrableOn_Icc.mono_set
    Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico

private lemma integral_indicator_Ico_unit {a b c : ℝ} (hba : b - a = 1) :
    ∫ x : ℝ, (Set.Ico a b).indicator (fun _ ↦ c) x = c := by
  rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ico, hba, max_eq_left zero_le_one, one_mul]

private lemma isCondPDF_threeStepPDF {w₀ w₁ w₂ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hsum : w₀ + w₁ + w₂ = 1) :
    IsCondPDF volume (threeStepPDF w₀ w₁ w₂) := by
  rw [isCondPDF_iff]
  have hm0 : Measurable ((Set.Ico (0 : ℝ) 1).indicator fun _ ↦ w₀) :=
    measurable_const.indicator measurableSet_Ico
  have hm1 : Measurable ((Set.Ico (1 : ℝ) 2).indicator fun _ ↦ w₁) :=
    measurable_const.indicator measurableSet_Ico
  have hm2 : Measurable ((Set.Ico (2 : ℝ) 3).indicator fun _ ↦ w₂) :=
    measurable_const.indicator measurableSet_Ico
  refine ⟨(hm0.add hm1).add hm2, fun x ↦ ?_, ?_⟩
  · dsimp [threeStepPDF]
    exact add_nonneg (add_nonneg (Set.indicator_nonneg (fun _ _ ↦ hw₀) x)
      (Set.indicator_nonneg (fun _ _ ↦ hw₁) x)) (Set.indicator_nonneg (fun _ _ ↦ hw₂) x)
  · have hi0 := integrable_indicator_Ico_const 0 1 w₀
    have hi1 := integrable_indicator_Ico_const 1 2 w₁
    have hi2 := integrable_indicator_Ico_const 2 3 w₂
    have hi01 : Integrable (fun x : ℝ ↦ (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ w₀) x +
        (Set.Ico (1 : ℝ) 2).indicator (fun _ ↦ w₁) x) volume := hi0.add hi1
    dsimp [threeStepPDF]
    rw [integral_add hi01 hi2, integral_add hi0 hi1,
      integral_indicator_Ico_unit (by norm_num), integral_indicator_Ico_unit (by norm_num),
      integral_indicator_Ico_unit (by norm_num), hsum]

private lemma threeStepPDF_eq_on_Ico01 {w₀ w₁ w₂ x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    threeStepPDF w₀ w₁ w₂ x = w₀ := by
  have hx1 : x ∉ Set.Ico (1 : ℝ) 2 := fun h ↦ by linarith [hx.2, h.1]
  have hx2 : x ∉ Set.Ico (2 : ℝ) 3 := fun h ↦ by linarith [hx.2, h.1]
  simp [threeStepPDF, hx, hx1, hx2]

private lemma threeStepPDF_eq_on_Ico12 {w₀ w₁ w₂ x : ℝ} (hx : x ∈ Set.Ico 1 2) :
    threeStepPDF w₀ w₁ w₂ x = w₁ := by
  have hx0 : x ∉ Set.Ico (0 : ℝ) 1 := fun h ↦ by linarith [hx.1, h.2]
  have hx2 : x ∉ Set.Ico (2 : ℝ) 3 := fun h ↦ by linarith [hx.2, h.1]
  simp [threeStepPDF, hx, hx0, hx2]

private lemma threeStepPDF_eq_on_Ico23 {w₀ w₁ w₂ x : ℝ} (hx : x ∈ Set.Ico 2 3) :
    threeStepPDF w₀ w₁ w₂ x = w₂ := by
  have hx0 : x ∉ Set.Ico (0 : ℝ) 1 := fun h ↦ by linarith [hx.1, h.2]
  have hx1 : x ∉ Set.Ico (1 : ℝ) 2 := fun h ↦ by linarith [hx.1, h.2]
  simp [threeStepPDF, hx, hx0, hx1]

private lemma threeStepPDF_eq_zero_of_notMem {w₀ w₁ w₂ x : ℝ} (hx : x ∉ Set.Ico 0 3) :
    threeStepPDF w₀ w₁ w₂ x = 0 := by
  have hx0 : x ∉ Set.Ico (0 : ℝ) 1 := fun h ↦ hx ⟨h.1, by linarith [h.2]⟩
  have hx1 : x ∉ Set.Ico (1 : ℝ) 2 := fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
  have hx2 : x ∉ Set.Ico (2 : ℝ) 3 := fun h ↦ hx ⟨by linarith [h.1], h.2⟩
  simp [threeStepPDF, hx0, hx1, hx2]

/-- **Non-vacuous `c = 3` Lemma 4 witness (Section 5.1, Lemma 4)**: Equal-prevalence piecewise
constant densities on `[0, 3)` satisfy all hypotheses of
`multiclass_equal_diag_bayesStrict_minimizes_maxGershgorinRadius` with equal diagonal entries
`4 / 5` and strict nontriviality `0 < maxGershgorinRadius P* < 1 / 2`. -/
theorem lemma4_threeClass_nonvacuous_witness :
    ∃ (q : Fin 3 → ℝ) (p : Fin 3 → ℝ → ℝ) (j₀ : Fin 3),
      IsPrevalence q ∧
      (∀ k, IsCondPDF volume (p k)) ∧
      (∀ k, ∫ r in (⋃ j, bayesStrictDomain q p j)ᶜ, p k r = 0) ∧
      (∀ j k, ∫ r in bayesStrictDomain q p j, p j r =
        ∫ r in bayesStrictDomain q p k, p k r) ∧
      let N : Set ℝ := (⋃ j, bayesStrictDomain q p j)ᶜ
      let UStar : Fin 3 → Set ℝ := fun j ↦ {r | r ∈ bayesStrictDomain q p j ∨ (j = j₀ ∧ r ∈ N)}
      IsMeasurablePartition UStar ∧
        (∀ j k, confusionMatrix volume p UStar j j = confusionMatrix volume p UStar k k) ∧
        (∀ U' : Fin 3 → Set ℝ, IsMeasurablePartition U' →
          maxGershgorinRadius (confusionMatrix volume p UStar) ≤
            maxGershgorinRadius (confusionMatrix volume p U')) ∧
        0 < maxGershgorinRadius (confusionMatrix volume p UStar) ∧
        maxGershgorinRadius (confusionMatrix volume p UStar) < 1 / 2 := by
  let q : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
  let p : Fin 3 → ℝ → ℝ :=
    ![threeStepPDF (4 / 5) (1 / 5) 0,
      threeStepPDF (1 / 10) (4 / 5) (1 / 10),
      threeStepPDF 0 (1 / 5) (4 / 5)]
  have hq : IsPrevalence q := by
    rw [isPrevalence_iff]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [q], ?_⟩
    simp only [q, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hp : ∀ k, IsCondPDF volume (p k) := fun k ↦ by
    fin_cases k
    · exact isCondPDF_threeStepPDF (by norm_num) (by norm_num) le_rfl (by norm_num)
    · exact isCondPDF_threeStepPDF (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact isCondPDF_threeStepPDF le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hq_val : ∀ k : Fin 3, q k = 1 / 3 := fun k ↦ by fin_cases k <;> rfl
  have hp0 : p 0 = threeStepPDF (4 / 5) (1 / 5) 0 := rfl
  have hp1 : p 1 = threeStepPDF (1 / 10) (4 / 5) (1 / 10) := rfl
  have hp2 : p 2 = threeStepPDF 0 (1 / 5) (4 / 5) := rfl
  have hdom0 : bayesStrictDomain q p 0 = Set.Ico 0 1 := by
    ext x
    rw [mem_bayesStrictDomain_iff]
    constructor
    · intro h
      by_contra hx
      rcases le_or_gt 0 x with hx0 | hx0
      · by_cases hx1 : x < 1
        · exact hx ⟨hx0, hx1⟩
        · push Not at hx1
          by_cases hx2 : x < 2
          · have hlt := h 1 (by decide)
            simp only [hq_val, hp0, hp1, threeStepPDF_eq_on_Ico12 ⟨hx1, hx2⟩] at hlt
            linarith
          · push Not at hx2
            by_cases hx3 : x < 3
            · have hlt := h 2 (by decide)
              simp only [hq_val, hp0, hp2, threeStepPDF_eq_on_Ico23 ⟨hx2, hx3⟩] at hlt
              linarith
            · push Not at hx3
              have hnout : x ∉ Set.Ico (0 : ℝ) 3 := fun hm ↦ by linarith [hm.2]
              have hlt := h 1 (by decide)
              simp only [hq_val, hp0, hp1, threeStepPDF_eq_zero_of_notMem hnout] at hlt
              linarith
      · have hnout : x ∉ Set.Ico (0 : ℝ) 3 := fun hm ↦ by linarith [hm.1]
        have hlt := h 1 (by decide)
        simp only [hq_val, hp0, hp1, threeStepPDF_eq_zero_of_notMem hnout] at hlt
        linarith
    · intro hx j hj
      fin_cases j
      · exact absurd rfl hj
      · change q 1 * p 1 x < q 0 * p 0 x
        simp only [hq_val, hp0, hp1, threeStepPDF_eq_on_Ico01 hx]; norm_num
      · change q 2 * p 2 x < q 0 * p 0 x
        simp only [hq_val, hp0, hp2, threeStepPDF_eq_on_Ico01 hx]; norm_num
  have hdom1 : bayesStrictDomain q p 1 = Set.Ico 1 2 := by
    ext x
    rw [mem_bayesStrictDomain_iff]
    constructor
    · intro h
      by_contra hx
      rcases le_or_gt 1 x with hx1 | hx1
      · by_cases hx2 : x < 2
        · exact hx ⟨hx1, hx2⟩
        · push Not at hx2
          by_cases hx3 : x < 3
          · have hlt := h 2 (by decide)
            simp only [hq_val, hp1, hp2, threeStepPDF_eq_on_Ico23 ⟨hx2, hx3⟩] at hlt
            linarith
          · push Not at hx3
            have hnout : x ∉ Set.Ico (0 : ℝ) 3 := fun hm ↦ by linarith [hm.2]
            have hlt := h 0 (by decide)
            simp only [hq_val, hp0, hp1, threeStepPDF_eq_zero_of_notMem hnout] at hlt
            linarith
      · by_cases hx0 : 0 ≤ x
        · have hlt := h 0 (by decide)
          simp only [hq_val, hp0, hp1, threeStepPDF_eq_on_Ico01 ⟨hx0, hx1⟩] at hlt
          linarith
        · have hnout : x ∉ Set.Ico (0 : ℝ) 3 := fun hm ↦ by linarith [hm.1]
          have hlt := h 0 (by decide)
          simp only [hq_val, hp0, hp1, threeStepPDF_eq_zero_of_notMem hnout] at hlt
          linarith
    · intro hx j hj
      fin_cases j
      · change q 0 * p 0 x < q 1 * p 1 x
        simp only [hq_val, hp0, hp1, threeStepPDF_eq_on_Ico12 hx]; norm_num
      · exact absurd rfl hj
      · change q 2 * p 2 x < q 1 * p 1 x
        simp only [hq_val, hp1, hp2, threeStepPDF_eq_on_Ico12 hx]; norm_num
  have hdom2 : bayesStrictDomain q p 2 = Set.Ico 2 3 := by
    ext x
    rw [mem_bayesStrictDomain_iff]
    constructor
    · intro h
      by_contra hx
      rcases le_or_gt 2 x with hx2 | hx2
      · by_cases hx3 : x < 3
        · exact hx ⟨hx2, hx3⟩
        · push Not at hx3
          have hnout : x ∉ Set.Ico (0 : ℝ) 3 := fun hm ↦ by linarith [hm.2]
          have hlt := h 1 (by decide)
          simp only [hq_val, hp1, hp2, threeStepPDF_eq_zero_of_notMem hnout] at hlt
          linarith
      · by_cases hx1 : 1 ≤ x
        · have hlt := h 1 (by decide)
          simp only [hq_val, hp1, hp2, threeStepPDF_eq_on_Ico12 ⟨hx1, hx2⟩] at hlt
          linarith
        · by_cases hx0 : 0 ≤ x
          · have hlt := h 0 (by decide)
            simp only [hq_val, hp0, hp2, threeStepPDF_eq_on_Ico01 ⟨hx0, by linarith⟩] at hlt
            linarith
          · have hnout : x ∉ Set.Ico (0 : ℝ) 3 := fun hm ↦ by linarith [hm.1]
            have hlt := h 1 (by decide)
            simp only [hq_val, hp1, hp2, threeStepPDF_eq_zero_of_notMem hnout] at hlt
            linarith
    · intro hx j hj
      fin_cases j
      · change q 0 * p 0 x < q 2 * p 2 x
        simp only [hq_val, hp0, hp2, threeStepPDF_eq_on_Ico23 hx]; norm_num
      · change q 1 * p 1 x < q 2 * p 2 x
        simp only [hq_val, hp1, hp2, threeStepPDF_eq_on_Ico23 hx]; norm_num
      · exact absurd rfl hj
  have hunion : (⋃ j, bayesStrictDomain q p j) = Set.Ico 0 3 := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      fin_cases j
      · change x ∈ bayesStrictDomain q p 0 at hj; rw [hdom0] at hj; exact ⟨hj.1, by linarith [hj.2]⟩
      · change x ∈ bayesStrictDomain q p 1 at hj
        rw [hdom1] at hj; exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
      · change x ∈ bayesStrictDomain q p 2 at hj; rw [hdom2] at hj; exact ⟨by linarith [hj.1], hj.2⟩
    · intro ⟨h0, h3⟩
      by_cases hx1 : x < 1
      · exact ⟨0, hdom0 ▸ ⟨h0, hx1⟩⟩
      · push Not at hx1
        by_cases hx2 : x < 2
        · exact ⟨1, hdom1 ▸ ⟨hx1, hx2⟩⟩
        · push Not at hx2
          exact ⟨2, hdom2 ▸ ⟨hx2, h3⟩⟩
  have hnull : ∀ k, ∫ r in (⋃ j, bayesStrictDomain q p j)ᶜ, p k r = 0 := fun k ↦ by
    rw [hunion]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [Set.mem_compl_iff] at hx
    fin_cases k <;> exact threeStepPDF_eq_zero_of_notMem hx
  have hdiag_val : ∀ k : Fin 3, ∫ r in bayesStrictDomain q p k, p k r = 4 / 5 := fun k ↦ by
    fin_cases k
    · change ∫ r in bayesStrictDomain q p 0, p 0 r = 4 / 5
      rw [hdom0]
      have hc : Set.EqOn (p 0) (fun _ ↦ (4 / 5 : ℝ)) (Set.Ico 0 1) := fun x hx ↦ by
        rw [hp0]; exact threeStepPDF_eq_on_Ico01 hx
      rw [setIntegral_congr_fun measurableSet_Ico hc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ico]; norm_num
    · change ∫ r in bayesStrictDomain q p 1, p 1 r = 4 / 5
      rw [hdom1]
      have hc : Set.EqOn (p 1) (fun _ ↦ (4 / 5 : ℝ)) (Set.Ico 1 2) := fun x hx ↦ by
        rw [hp1]; exact threeStepPDF_eq_on_Ico12 hx
      rw [setIntegral_congr_fun measurableSet_Ico hc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ico]; norm_num
    · change ∫ r in bayesStrictDomain q p 2, p 2 r = 4 / 5
      rw [hdom2]
      have hc : Set.EqOn (p 2) (fun _ ↦ (4 / 5 : ℝ)) (Set.Ico 2 3) := fun x hx ↦ by
        rw [hp2]; exact threeStepPDF_eq_on_Ico23 hx
      rw [setIntegral_congr_fun measurableSet_Ico hc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ico]; norm_num
  have hdiag : ∀ j k, ∫ r in bayesStrictDomain q p j, p j r =
      ∫ r in bayesStrictDomain q p k, p k r := fun j k ↦ (hdiag_val j).trans (hdiag_val k).symm
  obtain ⟨hpart, hcm_diag, hopt⟩ :=
    multiclass_equal_diag_bayesStrict_minimizes_maxGershgorinRadius hq hp hnull hdiag 0
  let N : Set ℝ := (⋃ j, bayesStrictDomain q p j)ᶜ
  let UStar : Fin 3 → Set ℝ := fun j ↦ {r | r ∈ bayesStrictDomain q p j ∨ (j = 0 ∧ r ∈ N)}
  have hcm_zero : confusionMatrix volume p UStar 0 0 = 4 / 5 := by
    simp only [confusionMatrix_apply]
    have hU0 : UStar 0 = bayesStrictDomain q p 0 ∪ N := by ext r; simp [UStar]
    have hdisj0 : Disjoint (bayesStrictDomain q p 0) N :=
      Set.disjoint_left.mpr fun r hr hN ↦ hN (Set.mem_iUnion.mpr ⟨0, hr⟩)
    have hNmeas : MeasurableSet N := by
      rw [show N = (Set.Ico (0 : ℝ) 3)ᶜ by exact congrArg compl hunion]
      exact measurableSet_Ico.compl
    rw [hU0, setIntegral_union hdisj0 hNmeas ((hp 0).integrableOn _) ((hp 0).integrableOn _),
      hnull 0, add_zero, hdiag_val 0]
  have hrad : maxGershgorinRadius (confusionMatrix volume p UStar) = 1 / 5 := by
    apply le_antisymm
    · rw [maxGershgorinRadius_le_iff]
      intro j
      rw [gershgorinColRadius_apply, hcm_diag j 0, hcm_zero]
      norm_num
    · have h0 := gershgorinColRadius_le_maxGershgorinRadius (confusionMatrix volume p UStar) 0
      rw [gershgorinColRadius_apply, hcm_zero] at h0
      linarith
  refine ⟨q, p, 0, hq, hp, hnull, hdiag, hpart, hcm_diag, hopt, ?_, ?_⟩ <;>
    rw [hrad] <;> norm_num

end Papers.arxiv_2508_01065
