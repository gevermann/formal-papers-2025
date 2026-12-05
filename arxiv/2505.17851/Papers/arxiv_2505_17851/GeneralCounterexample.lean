module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanglei Song, Berkan Dulek, Sinan Gezici,
   "Optimal Decision Rules for Composite Binary Hypothesis Testing under Neyman-Pearson
   Framework", arXiv:2505.17851, https://arxiv.org/abs/2505.17851. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Papers.arxiv_2505_17851.Defs
public import Papers.arxiv_2505_17851.ExponentialFamily
public import Papers.arxiv_2505_17851.StructuralResults

import PaperLib.Analysis.Analytic.ZeroSet
import PaperLib.Analysis.SpecialFunctions.Wright
import PaperLib.Statistics.Sufficiency.GaussianCompleteness
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Counterexamples to Lemma 11, Theorem 3, and Corollary 4 on Compact Intervals

Compiling counterexamples under standard Lean axioms pinpointing the weak-$*$ total-variation
collapse in Lemma 11 (`arXiv:2505.17851v1`, line 994) and refuting
Lemma 11, Theorem 3, and Corollary 4 at `p ≡ 1/2` in the unit-variance Gaussian location model
on `[-1, 1]`.

## Source correspondence

Corresponds to `arXiv_SongDulekGezici.tex` (`arXiv:2505.17851v1`):
- `\label{lemma:C_support}` (line 994) — `collapsePoint`, `collapseRadonMeasure`,
  `norm_collapseRadonMeasure`, `collapseRadonMeasure_parts_norm_and_weakStar`,
  `tendsto_collapseRadonMeasure_weakStar`, `weakStar_limit_collapseRadonMeasure_unique`,
  `not_isSupportPointSignedMeasure_half_unitGaussian`
- `\label{thrm:general_case}` — `not_exists_genBayesRule_half_unitGaussian`
- `\label{cor:general_case}`, `\label{def:zero_prob}` —
  `volume_genBayesBoundary_unitGaussian_eq_zero`, `not_exists_detGenBayesRule_half_unitGaussian`

## Formalization Notes

In `arXiv:2505.17851v1` Section III.B and Appendix B (`\label{lemma:C_support}`, line 994),
applying Prohorov and Portmanteau separately to `ν_n⁺` and `ν_n⁻` does not prevent weak-$*$
cancellation (`tendsto_collapseRadonMeasure_weakStar`), and Lemma 11, Theorem 3, and Corollary 4
all fail at `p ≡ 1/2` on `[-1, 1]` (`not_isSupportPointSignedMeasure_half_unitGaussian`,
`not_exists_genBayesRule_half_unitGaussian`, `not_exists_detGenBayesRule_half_unitGaussian`).
-/

public section

namespace Papers.arxiv_2505_17851

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Nat

/-! ### 1. Weak-* Limit Total-Variation Collapse on `[0, 1]` -/

/-- The sequence point `1 / (n + 1)` inside `[0, 1]`. -/
noncomputable def collapsePoint (n : ℕ) : Icc (0 : ℝ) 1 :=
  ⟨1 / ((n : ℝ) + 1), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

/-- Unapplied definitional equality for `collapsePoint`. -/
theorem collapsePoint_def :
    collapsePoint = fun n : ℕ ↦
      (⟨1 / ((n : ℝ) + 1), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩ :
        Icc (0 : ℝ) 1) := (rfl)

/-- Real coercion of `collapsePoint n`. -/
@[simp, grind =] theorem collapsePoint_coe (n : ℕ) :
    (collapsePoint n : ℝ) = 1 / ((n : ℝ) + 1) := (rfl)

/-- The unit-variation signed Radon measure `(1 / 2) • (δ_{1 / (n + 1)} - δ_0)` on `[0, 1]`. -/
noncomputable def collapseRadonMeasure (n : ℕ) : RadonSignedMeasure (Icc (0 : ℝ) 1) :=
  (1 / 2 : ℝ) • RadonSignedMeasure.dirac (collapsePoint n) -
    (1 / 2 : ℝ) • RadonSignedMeasure.dirac ⟨0, left_mem_Icc.mpr zero_le_one⟩

/-- Unapplied definitional equality for `collapseRadonMeasure`. -/
theorem collapseRadonMeasure_def :
    collapseRadonMeasure = fun n : ℕ ↦
      (1 / 2 : ℝ) • RadonSignedMeasure.dirac (collapsePoint n) -
        (1 / 2 : ℝ) • RadonSignedMeasure.dirac ⟨0, left_mem_Icc.mpr zero_le_one⟩ := (rfl)

/-- Evaluation of `collapseRadonMeasure`. -/
@[simp, grind =] theorem collapseRadonMeasure_apply (n : ℕ) :
    collapseRadonMeasure n =
      (1 / 2 : ℝ) • RadonSignedMeasure.dirac (collapsePoint n) -
        (1 / 2 : ℝ) • RadonSignedMeasure.dirac ⟨0, left_mem_Icc.mpr zero_le_one⟩ := (rfl)

private lemma collapsePoint_ne_zero (n : ℕ) :
    collapsePoint n ≠ ⟨0, left_mem_Icc.mpr zero_le_one⟩ := fun h ↦ by
  have hcoe := congrArg Subtype.val h
  simp only [collapsePoint_coe] at hcoe
  exact absurd hcoe (by positivity)

private lemma collapseRadonMeasure_jordan (n : ℕ) :
    (collapseRadonMeasure n).toSignedMeasure.toJordanDecomposition.posPart =
      ((1 / 2 : ℝ≥0) • Measure.dirac (collapsePoint n)) ∧
    (collapseRadonMeasure n).toSignedMeasure.toJordanDecomposition.negPart =
      ((1 / 2 : ℝ≥0) • Measure.dirac ⟨0, left_mem_Icc.mpr zero_le_one⟩) := by
  let x₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let μPos : Measure (Icc (0 : ℝ) 1) := (1 / 2 : ℝ≥0) • Measure.dirac (collapsePoint n)
  let μNeg : Measure (Icc (0 : ℝ) 1) := (1 / 2 : ℝ≥0) • Measure.dirac x₀
  have hsing : μPos ⟂ₘ μNeg := by
    refine ⟨{collapsePoint n}ᶜ, (measurableSet_singleton _).compl, by simp [μPos], ?_⟩
    rw [compl_compl, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (fun h ↦ collapsePoint_ne_zero n
        (Set.mem_singleton_iff.mp h).symm), smul_zero]
  have heq : (collapseRadonMeasure n).toSignedMeasure =
      (⟨μPos, μNeg, hsing⟩ : JordanDecomposition (Icc (0 : ℝ) 1)).toSignedMeasure := by
    ext s hs
    simp only [collapseRadonMeasure_apply, RadonSignedMeasure.toSignedMeasure_sub,
      RadonSignedMeasure.toSignedMeasure_smul, RadonSignedMeasure.dirac_def,
      RadonSignedMeasure.ofMeasure_def, RadonSignedMeasure.toSignedMeasure_ofSignedMeasure]
    rw [_root_.sub_apply, _root_.smul_apply, _root_.smul_apply,
      Measure.toSignedMeasure_apply_measurable hs, Measure.toSignedMeasure_apply_measurable hs,
      JordanDecomposition.toSignedMeasure, _root_.sub_apply,
      Measure.toSignedMeasure_apply_measurable hs, Measure.toSignedMeasure_apply_measurable hs]
    simp [μPos, μNeg, x₀, measureReal_nnreal_smul_apply, smul_eq_mul]
  rw [SignedMeasure.toJordanDecomposition_eq heq]; exact ⟨rfl, rfl⟩

/-- Every `collapseRadonMeasure n` has total-variation norm equal to `1`. -/
theorem norm_collapseRadonMeasure (n : ℕ) : ‖collapseRadonMeasure n‖ = 1 := by
  obtain ⟨hpos, hneg⟩ := collapseRadonMeasure_jordan n
  rw [RadonSignedMeasure.norm_def, SignedMeasure.radonNorm_def, SignedMeasure.totalVariation,
    measureReal_add_apply, hpos, hneg, measureReal_nnreal_smul_apply,
    measureReal_nnreal_smul_apply]
  simp [measureReal_def]; norm_num

/-- Both the positive and negative Jordan parts of `collapseRadonMeasure n` have norm `1 / 2` and
individually converge weakly-$*$ to `(1 / 2) • δ_0`. -/
theorem collapseRadonMeasure_parts_norm_and_weakStar (h : C(Icc (0 : ℝ) 1, ℝ)) :
    (∀ n : ℕ, ‖(collapseRadonMeasure n).posPart‖ = 1 / 2 ∧
      ‖(collapseRadonMeasure n).negPart‖ = 1 / 2) ∧
    Tendsto (fun n ↦ (collapseRadonMeasure n).posPart.toContinuousMapDual h) atTop
      (𝓝 (((1 / 2 : ℝ) • RadonSignedMeasure.dirac ⟨0, left_mem_Icc.mpr zero_le_one⟩
        ).toContinuousMapDual h)) ∧
    ∀ n : ℕ, (collapseRadonMeasure n).negPart.toContinuousMapDual h =
      ((1 / 2 : ℝ) • RadonSignedMeasure.dirac ⟨0, left_mem_Icc.mpr zero_le_one⟩
        ).toContinuousMapDual h := by
  let x₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  refine ⟨fun n ↦ ?_, ?_, fun n ↦ ?_⟩
  · obtain ⟨hpos, hneg⟩ := collapseRadonMeasure_jordan n
    rw [RadonSignedMeasure.posPart_def, RadonSignedMeasure.negPart_def,
      RadonSignedMeasure.norm_ofMeasure, RadonSignedMeasure.norm_ofMeasure, hpos, hneg,
      measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]; simp [measureReal_def]
  · have hpt : Tendsto collapsePoint atTop (𝓝 x₀) := by
      rw [tendsto_subtype_rng]; simpa [collapsePoint_coe, x₀] using
        (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) _ _)
    have hfun : (fun n ↦ (collapseRadonMeasure n).posPart.toContinuousMapDual h) =
        fun n ↦ (1 / 2 : ℝ) * h (collapsePoint n) := by
      ext n; obtain ⟨hpos, _⟩ := collapseRadonMeasure_jordan n
      rw [RadonSignedMeasure.posPart_def, RadonSignedMeasure.toContinuousMapDual_ofMeasure, hpos,
        integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul]; norm_num
    rw [hfun, show (((1 / 2 : ℝ) • RadonSignedMeasure.dirac x₀).toContinuousMapDual h) =
      (1 / 2 : ℝ) * h x₀ by simp [map_smul, RadonSignedMeasure.toContinuousMapDual_dirac,
      smul_eq_mul]]
    exact tendsto_const_nhds.mul (h.continuous.continuousAt.tendsto.comp hpt)
  · obtain ⟨_, hneg⟩ := collapseRadonMeasure_jordan n
    rw [RadonSignedMeasure.negPart_def, RadonSignedMeasure.toContinuousMapDual_ofMeasure, hneg,
      integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul]
    simp [map_smul, RadonSignedMeasure.toContinuousMapDual_dirac, smul_eq_mul]

/-- `collapseRadonMeasure n` converges weakly-$*$ to `0` on `C([0, 1], ℝ)`. -/
theorem tendsto_collapseRadonMeasure_weakStar (h : C(Icc (0 : ℝ) 1, ℝ)) :
    Tendsto (fun n ↦ (collapseRadonMeasure n).toContinuousMapDual h) atTop (𝓝 0) := by
  let x₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hparts := collapseRadonMeasure_parts_norm_and_weakStar h
  have hsub : (fun n ↦ (collapseRadonMeasure n).toContinuousMapDual h) =
      fun n ↦ (collapseRadonMeasure n).posPart.toContinuousMapDual h -
        ((1 / 2 : ℝ) • RadonSignedMeasure.dirac x₀).toContinuousMapDual h := by
    ext n; conv_lhs => rw [← (collapseRadonMeasure n).posPart_sub_negPart]
    rw [map_sub, sub_apply, hparts.2.2 n]
  rw [hsub]
  conv_rhs => rw [← sub_self (((1 / 2 : ℝ) • RadonSignedMeasure.dirac x₀).toContinuousMapDual h)]
  exact hparts.2.1.sub tendsto_const_nhds

/-- Any weak-$*$ limit of `collapseRadonMeasure n` is necessarily `0`, hence has total-variation
norm `0 ≠ 1`. -/
theorem weakStar_limit_collapseRadonMeasure_unique (νInf : RadonSignedMeasure (Icc (0 : ℝ) 1))
    (hlim : ∀ h : C(Icc (0 : ℝ) 1, ℝ),
      Tendsto (fun n ↦ (collapseRadonMeasure n).toContinuousMapDual h) atTop
        (𝓝 (νInf.toContinuousMapDual h))) :
    νInf = 0 ∧ ‖νInf‖ = 0 := by
  have hdual : νInf.toContinuousMapDual = 0 := by
    ext h; exact tendsto_nhds_unique (hlim h) (tendsto_collapseRadonMeasure_weakStar h)
  have h0 : νInf = 0 := RadonSignedMeasure.toContinuousMapDual.injective (by rw [hdual, map_zero])
  exact ⟨h0, by rw [h0, norm_zero]⟩

/-! ### 2. Standing Hypotheses and Failure of Lemma 11 on `[-1, 1]` -/

/-- The unit-variance Gaussian location family on `[-1, 1]` satisfies `IsDensityFamily`. -/
theorem isDensityFamily_unitGaussian :
    IsDensityFamily volume (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ) := by
  have hf := isDensityFamily_gaussianLocationDensity zero_lt_one
  rw [isDensityFamily_iff]
  exact ⟨hf.measurable_uncurry.comp (measurable_subtype_coe.prodMap measurable_id),
    fun θ y ↦ hf.nonneg θ y, fun θ ↦ hf.integral_eq_one θ⟩

/-- The unit-variance Gaussian location family on `[-1, 1]` satisfies
`HasTVContinuousMutuallyAbsCont`. -/
theorem hasTVContinuousMutuallyAbsCont_unitGaussian :
    HasTVContinuousMutuallyAbsCont volume
      (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ) := by
  let h₀ : ℝ → ℝ := fun z ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)
  have hh_pos : volume {y : ℝ | 0 < h₀ y} ≠ 0 := by
    rw [eq_univ_of_forall (fun y ↦ by dsimp [h₀]; positivity : ∀ y, y ∈ {y | 0 < h₀ y}),
      Real.volume_univ]; exact ENNReal.top_ne_zero
  have hdom : Icc (-1 : ℝ) 1 ⊆ expFamilyDomain volume h₀ id := by
    have hdom' := expFamilyDomain_gaussian_eq_univ zero_lt_one
    rw [show gaussianBaseMeasureDensity 1 = h₀ from funext fun z ↦ by
        simp [gaussianBaseMeasureDensity_apply, h₀],
      show gaussianSuffStat 1 = (id : ℝ → ℝ) from funext fun z ↦ by
        simp [gaussianSuffStat_apply]] at hdom'
    rw [hdom']; exact subset_univ _
  have hcont := hasTVContinuousMutuallyAbsCont_expFamilyDensity
    (fun y ↦ by dsimp [h₀]; positivity) hh_pos isCompact_Icc hdom
  rwa [show (fun θ : Icc (-1 : ℝ) 1 ↦ expFamilyDensity volume h₀ id θ) =
      fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ from
    funext fun θ ↦ funext fun y ↦ (gaussianLocationDensity_one_eq_expFamilyDensity_id θ y).symm]
    at hcont

/-- Convexity of `powerSetContinuous` for the unit-variance Gaussian location model on `[-1, 1]`.
-/
theorem convex_powerSetContinuous_unitGaussian :
    Convex ℝ (powerSetContinuous volume
      (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ)) :=
  isDensityFamily_unitGaussian.convex_powerSetContinuous

/-- Compactness of `powerSetContinuous` for the unit-variance Gaussian location model on
`[-1, 1]`. -/
theorem isCompact_powerSetContinuous_unitGaussian :
    IsCompact (powerSetContinuous volume
      (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ)) :=
  isDensityFamily_unitGaussian.isCompact_powerSetContinuous
    hasTVContinuousMutuallyAbsCont_unitGaussian

/-- Closedness of `powerSetContinuous` for the unit-variance Gaussian location model on `[-1, 1]`.
-/
theorem isClosed_powerSetContinuous_unitGaussian :
    IsClosed (powerSetContinuous volume
      (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ)) :=
  isDensityFamily_unitGaussian.isClosed_powerSetContinuous
    hasTVContinuousMutuallyAbsCont_unitGaussian

private lemma differentiableAt_powerFun_unitGaussian_zero {δ : ℝ → ℝ} (hδ : IsRandomizedTest δ) :
    DifferentiableAt ℝ
      (fun t : ℝ ↦ powerFun volume (gaussianLocationDensity 1) δ t) 0 := by
  let G : ℝ → ℝ → ℝ := fun t y ↦ δ y * gaussianLocationDensity 1 t y
  let G' : ℝ → ℝ → ℝ := fun t y ↦
    δ y * ((√(2 * Real.pi))⁻¹ * (y - t) * Real.exp (-(y - t) ^ 2 / 2))
  let F : ℝ → ℝ := fun y ↦
    (√(2 * Real.pi))⁻¹ * Real.exp (1 / 8) * (8 * Real.exp (-(1 / 8 : ℝ) * y ^ 2))
  have h_bound : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 2), ‖G' t y‖ ≤ F y :=
    Filter.Eventually.of_forall fun y t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      have hyt : |y - t| ≤ 8 * Real.exp (y ^ 2 / 8) := ((abs_sub y t).trans (by linarith)).trans
        ((show |y| + 1 / 2 ≤ 8 * (y ^ 2 / 8 + 1) by
          nlinarith [sq_nonneg (|y| - 1 / 2), sq_abs y]).trans
          (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by norm_num)))
      have hexp : Real.exp (-(y - t) ^ 2 / 2) ≤ Real.exp (1 / 8) * Real.exp (-y ^ 2 / 4) :=
        (Real.exp_add _ _).symm ▸ Real.exp_le_exp.mpr
          (by nlinarith [ht.le, abs_nonneg t, sq_abs t, sq_nonneg (y - 2 * t)])
      have hprod := mul_le_mul hyt hexp (Real.exp_pos _).le (by positivity)
      rw [show 8 * Real.exp (y ^ 2 / 8) * (Real.exp (1 / 8) * Real.exp (-y ^ 2 / 4)) =
          Real.exp (1 / 8) * (8 * (Real.exp (y ^ 2 / 8) * Real.exp (-y ^ 2 / 4))) by ring,
        ← Real.exp_add, show y ^ 2 / 8 + -y ^ 2 / 4 = -(1 / 8 : ℝ) * y ^ 2 by ring] at hprod
      dsimp only [G', F]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (hδ.nonneg y), abs_of_nonneg (by positivity : 0 ≤ (√(2 * Real.pi))⁻¹),
        abs_of_nonneg (Real.exp_pos _).le, mul_assoc (√(2 * Real.pi))⁻¹]
      exact ((mul_le_mul_of_nonneg_right (hδ.le_one y) (by positivity)).trans_eq (one_mul _)).trans
        ((mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring))
  have h_deriv : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 2),
      HasDerivAt (fun s ↦ G s y) (G' t y) t := Filter.Eventually.of_forall fun y t _ ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ -(y - s) ^ 2 / 2) (y - t) t :=
      (((((hasDerivAt_id t).const_sub y).fun_pow 2).fun_neg).div_const 2).congr_deriv (by simp)
    rw [show (fun s ↦ G s y) = fun s ↦ δ y * ((√(2 * Real.pi))⁻¹ * Real.exp (-(y - s) ^ 2 / 2))
      from funext fun s ↦ by simp [G, gaussianLocationDensity_apply]]
    exact ((hsq.exp.const_mul (√(2 * Real.pi))⁻¹).const_mul (δ y)).congr_deriv
      (by dsimp only [G']; ring)
  simpa [powerFun_apply, G] using (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
    (Filter.Eventually.of_forall fun t ↦ (hδ.measurable.mul
      ((isDensityFamily_gaussianLocationDensity zero_lt_one).measurable t)).aestronglyMeasurable)
    ((isDensityFamily_gaussianLocationDensity zero_lt_one).integrable_mul_of_isRandomizedTest
      hδ 0)
    (hδ.measurable.mul (by fun_prop : Measurable fun y : ℝ ↦
      (√(2 * Real.pi))⁻¹ * (y - 0) * Real.exp (-(y - 0) ^ 2 / 2))).aestronglyMeasurable
    h_bound
    (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul 8).const_mul _)
    h_deriv).2.differentiableAt

/-- Empty interior of `powerSetContinuous` for the unit-variance Gaussian location model on
`[-1, 1]`. -/
theorem interior_powerSetContinuous_unitGaussian_eq_empty :
    interior (powerSetContinuous volume
      (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ)) = ∅ := by
  classical
  rw [eq_empty_iff_forall_notMem]; intro p hp_int
  let extVal : C(Icc (-1 : ℝ) 1, ℝ) → ℝ → ℝ := fun q t ↦
    if h : t ∈ Icc (-1 : ℝ) 1 then q ⟨t, h⟩ else 0
  have h_diff : ∀ q ∈ powerSetContinuous volume
      (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ),
      DifferentiableAt ℝ (extVal q) 0 := fun q hq ↦ by
    obtain ⟨δ, hδ, hq_eq⟩ := mem_powerSetContinuous_iff.mp hq
    refine (differentiableAt_powerFun_unitGaussian_zero hδ).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
    dsimp only [extVal]; split_ifs with hmem
    · rw [congrFun hq_eq ⟨t, hmem⟩, powerFun_apply, powerFun_apply]
    · exact absurd ⟨ht.1.le, ht.2.le⟩ hmem
  let g : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun θ ↦ |(θ : ℝ)|, continuous_abs.comp continuous_subtype_val⟩
  have hcont_ray : ContinuousAt (fun t : ℝ ↦ p + t • g) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hnhds : powerSetContinuous volume
      (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ) ∈ 𝓝 (p + (0 : ℝ) • g) := by
    simpa using mem_interior_iff_mem_nhds.mp hp_int
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp (hcont_ray.preimage_mem_nhds hnhds)
  let ε : ℝ := δ₀ / 2
  have hε_pos : 0 < ε := half_pos hδ₀_pos
  have hpe_mem : p + ε • g ∈
      powerSetContinuous volume (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ) :=
    hδ₀_sub (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε_pos.le]
      exact half_lt_self hδ₀_pos)
  have hd_g : DifferentiableAt ℝ (extVal g) 0 := by
    refine (((h_diff _ hpe_mem).sub (h_diff _ (interior_subset hp_int))).div_const ε
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [extVal, Pi.sub_apply]; by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · simp only [ht, ↓reduceDIte, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      field_simp [hε_pos.ne']; ring
    · simp [ht]
  exact not_differentiableAt_abs_zero (hd_g.congr_of_eventuallyEq (by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
    dsimp only [extVal]; split_ifs with hmem <;> [rfl; exact absurd ⟨ht.1.le, ht.2.le⟩ hmem]))

/-- The constant power function `p ≡ 1 / 2` belongs to `powerSetContinuous` for the unit-variance
Gaussian location model on `[-1, 1]`. -/
theorem halfPowerMap_mem_powerSetContinuous_unitGaussian :
    ContinuousMap.const (Icc (-1 : ℝ) 1) (1 / 2 : ℝ) ∈
      powerSetContinuous volume (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ) := by
  refine mem_powerSetContinuous_iff.mpr
    ⟨constDecisionRule (1 / 2), isRandomizedTest_constDecisionRule (by constructor <;> norm_num),
      funext fun θ ↦ ?_⟩
  rw [ContinuousMap.const_apply, isDensityFamily_unitGaussian.powerFun_constDecisionRule]

private lemma gaussianLocationDensity_one_factor (θ y : ℝ) :
    gaussianLocationDensity 1 θ y =
      ((√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)) * Real.exp (y * θ - θ ^ 2 / 2) := by
  simp only [gaussianLocationDensity_apply, mul_one, one_pow, mul_assoc, ← Real.exp_add]
  congr 2; ring

private noncomputable def gaussMoment (ρ : Measure (Icc (-1 : ℝ) 1)) (n : ℕ) : ℝ :=
  ∫ θ : Icc (-1 : ℝ) 1, (θ : ℝ) ^ n * Real.exp (-(θ : ℝ) ^ 2 / 2) ∂ρ

private lemma integrable_mul_gauss {g : Icc (-1 : ℝ) 1 → ℝ} (hg : Continuous g)
    (ρ : Measure (Icc (-1 : ℝ) 1)) [IsFiniteMeasure ρ] :
    Integrable (fun θ ↦ g θ * Real.exp (-(θ : ℝ) ^ 2 / 2)) ρ :=
  integrableOn_univ.mp ((hg.mul (Real.continuous_exp.comp
    ((continuous_subtype_val.pow 2).neg.div_const 2))).continuousOn.integrableOn_compact
    isCompact_univ)

private lemma abs_pow_mul_gauss_le_one (n : ℕ) (θ : Icc (-1 : ℝ) 1) :
    |(θ : ℝ) ^ n * Real.exp (-(θ : ℝ) ^ 2 / 2)| ≤ 1 := by
  rw [abs_mul, abs_pow, abs_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (abs_le.mpr θ.2))
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (θ : ℝ)]))
    (Real.exp_pos _).le zero_le_one).trans_eq (mul_one _)

private lemma abs_gaussMoment_le (ρ : Measure (Icc (-1 : ℝ) 1)) [IsFiniteMeasure ρ] (n : ℕ) :
    |gaussMoment ρ n| ≤ ρ.real univ := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono
    (integrable_mul_gauss (g := fun θ ↦ (θ : ℝ) ^ n) (continuous_subtype_val.pow n) ρ).norm
    (integrable_const 1) fun θ ↦ by simpa [Real.norm_eq_abs] using abs_pow_mul_gauss_le_one n θ
    ).trans_eq (by simp))

private lemma integral_exp_sub_sq_hasSum (ρ : Measure (Icc (-1 : ℝ) 1)) [IsFiniteMeasure ρ]
    (y : ℝ) :
    HasSum (fun n : ℕ ↦ (gaussMoment ρ n / (n ! : ℝ)) * y ^ n)
      (∫ θ : Icc (-1 : ℝ) 1, Real.exp (y * (θ : ℝ) - (θ : ℝ) ^ 2 / 2) ∂ρ) := by
  let u : ℕ → Icc (-1 : ℝ) 1 → ℝ := fun n θ ↦
    (y ^ n / (n ! : ℝ)) * ((θ : ℝ) ^ n * Real.exp (-(θ : ℝ) ^ 2 / 2))
  have hu_int : ∀ n : ℕ, Integrable (u n) ρ := fun n ↦
    (integrable_mul_gauss (g := fun θ ↦ (θ : ℝ) ^ n)
      (continuous_subtype_val.pow n) ρ).const_mul _
  have hu_sum : Summable fun n : ℕ ↦ ∫ θ : Icc (-1 : ℝ) 1, ‖u n θ‖ ∂ρ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦
      (integral_mono (hu_int n).norm (integrable_const _) fun θ ↦ by
        dsimp only [u]
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n ! : ℝ))]
        exact mul_le_of_le_one_right (by positivity) (abs_pow_mul_gauss_le_one n θ)).trans_eq
        (by rw [integral_const, smul_eq_mul, mul_comm]))
      ((Real.summable_pow_div_factorial |y|).mul_right (ρ.real univ))
  have hsumm : Summable fun n : ℕ ↦ (gaussMoment ρ n / (n ! : ℝ)) * y ^ n :=
    Summable.of_norm (((Real.summable_pow_div_factorial |y|).mul_right (ρ.real univ)
      ).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n ! : ℝ))]
        exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (abs_gaussMoment_le ρ n) (by positivity)) (by positivity)).trans_eq (by ring))
  have heq : (∫ θ : Icc (-1 : ℝ) 1, Real.exp (y * (θ : ℝ) - (θ : ℝ) ^ 2 / 2) ∂ρ) =
      ∑' n : ℕ, (gaussMoment ρ n / (n ! : ℝ)) * y ^ n := by
    have hts : (fun θ : Icc (-1 : ℝ) 1 ↦ Real.exp (y * (θ : ℝ) - (θ : ℝ) ^ 2 / 2)) =
        fun θ : Icc (-1 : ℝ) 1 ↦ ∑' n : ℕ, u n θ := by
      ext θ; conv_lhs => rw [sub_eq_add_neg, Real.exp_add]; arg 1; rw [Real.exp_eq_exp_ℝ,
        NormedSpace.exp_eq_tsum_div]
      rw [← tsum_mul_right]
      exact tsum_congr fun n ↦ by dsimp only [u]; rw [mul_pow, neg_div]; ring
    rw [hts, ← integral_tsum_of_summable_integral_norm hu_int hu_sum]
    exact tsum_congr fun n ↦ by dsimp only [u, gaussMoment]; rw [integral_const_mul]; ring
  rw [heq]; exact hsumm.hasSum

private lemma gaussian_diff_powerSeries (πPos πNeg : Measure (Icc (-1 : ℝ) 1))
    [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg] (c : ℝ) :
    let G : ℝ → ℝ := fun y ↦
      ∫ θ : Icc (-1 : ℝ) 1, Real.exp (y * (θ : ℝ) - (θ : ℝ) ^ 2 / 2) ∂πPos -
        c * ∫ θ : Icc (-1 : ℝ) 1, Real.exp (y * (θ : ℝ) - (θ : ℝ) ^ 2 / 2) ∂πNeg
    let b : ℕ → ℝ := fun n ↦ (gaussMoment πPos n - c * gaussMoment πNeg n) / (n ! : ℝ)
    (∀ y : ℝ, G y = ∑' n : ℕ, b n * y ^ n) ∧
      (∀ R : ℝ, 0 ≤ R → Summable fun n : ℕ ↦ |b n| * R ^ n) := by
  intro G b
  refine ⟨fun y ↦ ?_, fun R _ ↦ Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((Real.summable_pow_div_factorial R).mul_right (πPos.real univ + |c| * πNeg.real univ))⟩
  · have hsub := ((integral_exp_sub_sq_hasSum πPos y).sub
      ((integral_exp_sub_sq_hasSum πNeg y).mul_left c)).tsum_eq
    dsimp only [G, b]; rw [← hsub]; exact tsum_congr fun n ↦ by ring
  · have hnum : |gaussMoment πPos n - c * gaussMoment πNeg n| ≤
        πPos.real univ + |c| * πNeg.real univ :=
      (abs_sub _ _).trans (by
        rw [abs_mul]
        exact add_le_add (abs_gaussMoment_le πPos n)
          (mul_le_mul_of_nonneg_left (abs_gaussMoment_le πNeg n) (abs_nonneg _)))
    have hb_le : |b n| ≤ (πPos.real univ + |c| * πNeg.real univ) / (n ! : ℝ) := by
      dsimp only [b]; rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n ! : ℝ))]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    exact (mul_le_mul_of_nonneg_right hb_le (by positivity)).trans_eq (by ring)

private lemma exists_ne_zero_gaussian_diff
    (πPos πNeg : Measure (Icc (-1 : ℝ) 1))
    [IsProbabilityMeasure πPos] [IsProbabilityMeasure πNeg]
    (hsing : πPos ⟂ₘ πNeg) (c : ℝ) :
    ∃ y : ℝ,
      ∫ θ : Icc (-1 : ℝ) 1, Real.exp (y * (θ : ℝ) - (θ : ℝ) ^ 2 / 2) ∂πPos -
        c * ∫ θ : Icc (-1 : ℝ) 1, Real.exp (y * (θ : ℝ) - (θ : ℝ) ^ 2 / 2) ∂πNeg ≠ 0 := by
  by_contra hnot; push Not at hnot
  obtain ⟨hG_eq, hG_sum⟩ := gaussian_diff_powerSeries πPos πNeg c
  have hmom : ∀ n : ℕ, gaussMoment πPos n = c * gaussMoment πNeg n := fun n ↦ by
    have hderiv := Real.iteratedDeriv_of_summable_norm_pow hG_eq hG_sum n 0
    have hid0 : iteratedDeriv n (fun y : ℝ ↦
        ∫ θ : Icc (-1 : ℝ) 1, Real.exp (y * (θ : ℝ) - (θ : ℝ) ^ 2 / 2) ∂πPos -
          c * ∫ θ : Icc (-1 : ℝ) 1, Real.exp (y * (θ : ℝ) - (θ : ℝ) ^ 2 / 2) ∂πNeg) 0 = 0 := by
      rw [show (fun y : ℝ ↦ _) = 0 from funext hnot]; simp
    rw [hid0, tsum_eq_single 0 (fun j hj ↦ by simp [hj])] at hderiv
    simp only [zero_add, Nat.descFactorial_self, pow_zero, mul_one] at hderiv
    rw [mul_div_cancel₀ _ (by positivity)] at hderiv; exact sub_eq_zero.mp hderiv.symm
  let I (ρ : Measure (Icc (-1 : ℝ) 1)) (h : C(Icc (-1 : ℝ) 1, ℝ)) : ℝ :=
    ∫ θ : Icc (-1 : ℝ) 1, h θ * Real.exp (-(θ : ℝ) ^ 2 / 2) ∂ρ
  have hpoly : ∀ P : Polynomial ℝ,
      I πPos (P.toContinuousMapOn (Icc (-1 : ℝ) 1)) =
        c * I πNeg (P.toContinuousMapOn (Icc (-1 : ℝ) 1)) := fun P ↦ by
    have hsum_int : ∀ (ρ : Measure (Icc (-1 : ℝ) 1)) [IsFiniteMeasure ρ],
        I ρ (P.toContinuousMapOn (Icc (-1 : ℝ) 1)) =
          ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n * gaussMoment ρ n := fun ρ _ ↦ by
      have heq : (fun θ : Icc (-1 : ℝ) 1 ↦
            P.toContinuousMapOn (Icc (-1 : ℝ) 1) θ * Real.exp (-(θ : ℝ) ^ 2 / 2)) =
          fun θ : Icc (-1 : ℝ) 1 ↦ ∑ n ∈ Finset.range (P.natDegree + 1),
            P.coeff n * ((θ : ℝ) ^ n * Real.exp (-(θ : ℝ) ^ 2 / 2)) := by
        ext θ; simp [Polynomial.toContinuousMapOn_apply, Polynomial.eval_eq_sum_range,
          Finset.sum_mul, mul_assoc]
      dsimp only [I]; rw [heq]
      exact (integral_finsetSum _ fun n _ ↦ (integrable_mul_gauss (g := fun θ ↦ (θ : ℝ) ^ n)
        (continuous_subtype_val.pow n) ρ).const_mul _).trans
        (Finset.sum_congr rfl fun n _ ↦ integral_const_mul _ _)
    rw [hsum_int πPos, hsum_int πNeg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hmom n]; ring
  have hdiff_le : ∀ (ρ : Measure (Icc (-1 : ℝ) 1)) [IsProbabilityMeasure ρ]
      (h₁ h₂ : C(Icc (-1 : ℝ) 1, ℝ)), |I ρ h₁ - I ρ h₂| ≤ ‖h₁ - h₂‖ := fun ρ _ h₁ h₂ ↦ by
    dsimp only [I]
    rw [← integral_sub (integrable_mul_gauss h₁.continuous ρ)
      (integrable_mul_gauss h₂.continuous ρ), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      ((integrable_mul_gauss h₁.continuous ρ).sub (integrable_mul_gauss h₂.continuous ρ)).norm
      (integrable_const ‖h₁ - h₂‖) fun θ ↦ ?_).trans_eq (by simp))
    rw [Real.norm_eq_abs, Pi.sub_apply, ← sub_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul (ContinuousMap.norm_coe_le_norm (h₁ - h₂) θ)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (θ : ℝ)]))
      (Real.exp_pos _).le (norm_nonneg _)).trans_eq (mul_one _)
  have hI_eq : ∀ h : C(Icc (-1 : ℝ) 1, ℝ), I πPos h = c * I πNeg h := fun h ↦ by
    by_contra hne
    obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap (-1) 1 h _
      (div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by positivity : (0 : ℝ) < 1 + |c|))
    let q := P.toContinuousMapOn (Icc (-1 : ℝ) 1)
    have hle : |I πPos h - c * I πNeg h| ≤ (1 + |c|) * ‖q - h‖ := by
      rw [show I πPos h - c * I πNeg h = -(I πPos q - I πPos h) + c * (I πNeg q - I πNeg h) by
        have hp := hpoly P; dsimp only [q] at hp ⊢; linarith]
      refine (abs_add_le _ _).trans ?_; rw [abs_neg, abs_mul]
      exact (add_le_add (hdiff_le πPos q h) (mul_le_mul_of_nonneg_left (hdiff_le πNeg q h)
        (abs_nonneg _))).trans_eq (by ring)
    exact lt_irrefl _ (hle.trans_lt ((mul_lt_mul_of_pos_left hP (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))))
  have h_int_eq_c : ∀ u : C(Icc (-1 : ℝ) 1, ℝ),
      ∫ θ : Icc (-1 : ℝ) 1, u θ ∂πPos = c * ∫ θ : Icc (-1 : ℝ) 1, u θ ∂πNeg := fun u ↦ by
    let h : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun θ ↦ u θ * Real.exp ((θ : ℝ) ^ 2 / 2),
      u.continuous.mul (Real.continuous_exp.comp ((continuous_subtype_val.pow 2).div_const 2))⟩
    have hcancel : ∀ θ : Icc (-1 : ℝ) 1, h θ * Real.exp (-(θ : ℝ) ^ 2 / 2) = u θ := fun θ ↦ by
      dsimp only [h, ContinuousMap.coe_mk]
      rw [mul_assoc, ← Real.exp_add, show (θ : ℝ) ^ 2 / 2 + -(θ : ℝ) ^ 2 / 2 = 0 by ring,
        Real.exp_zero, mul_one]
    simpa only [I, hcancel] using hI_eq h
  have hc1 : c = 1 := by simpa using (h_int_eq_c 1).symm
  have hrad_eq : RadonSignedMeasure.ofMeasure πPos = RadonSignedMeasure.ofMeasure πNeg :=
    RadonSignedMeasure.toContinuousMapDual.injective (by
      ext u; rw [RadonSignedMeasure.toContinuousMapDual_ofMeasure,
        RadonSignedMeasure.toContinuousMapDual_ofMeasure, h_int_eq_c u, hc1, one_mul])
  have hmeas_eq : πPos = πNeg := by
    ext s hs
    have hr := congrArg (fun ν : RadonSignedMeasure (Icc (-1 : ℝ) 1) ↦ ν s) hrad_eq
    rw [RadonSignedMeasure.ofMeasure_apply hs, RadonSignedMeasure.ofMeasure_apply hs] at hr
    rw [← ENNReal.ofReal_toReal (measure_ne_top πPos s),
      ← ENNReal.ofReal_toReal (measure_ne_top πNeg s), ← measureReal_def, ← measureReal_def, hr]
  rw [hmeas_eq, Measure.MutuallySingular.self_iff] at hsing
  exact IsProbabilityMeasure.ne_zero πNeg hsing

/-- Failure of Lemma 11 (`arXiv:2505.17851v1`): in the unit-variance
Gaussian location model on `[-1, 1]`, `p ≡ 1 / 2` lies in `powerSetContinuous` yet is not a
signed-measure support point. -/
theorem not_isSupportPointSignedMeasure_half_unitGaussian :
    ¬ IsSupportPointSignedMeasure
      (powerSetContinuous volume (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ))
      (ContinuousMap.const (Icc (-1 : ℝ) 1) (1 / 2 : ℝ)) := by
  intro hsup
  let f : Icc (-1 : ℝ) 1 → ℝ → ℝ := fun θ ↦ gaussianLocationDensity 1 θ
  have hf := isDensityFamily_unitGaussian
  obtain ⟨_, ν, hν_ne, hν_max⟩ := isSupportPointSignedMeasure_iff.mp hsup
  let νPos := ν.toJordanDecomposition.posPart
  let νNeg := ν.toJordanDecomposition.negPart
  have hle0 := hν_max (ContinuousMap.const (Icc (-1 : ℝ) 1) (0 : ℝ))
    (mem_powerSetContinuous_iff.mpr ⟨alwaysAcceptRule, isRandomizedTest_alwaysAcceptRule,
      funext fun θ ↦ by rw [ContinuousMap.const_apply, powerFun_alwaysAcceptRule]⟩)
  have hle1 := hν_max (ContinuousMap.const (Icc (-1 : ℝ) 1) (1 : ℝ))
    (mem_powerSetContinuous_iff.mpr ⟨alwaysRejectRule, isRandomizedTest_alwaysRejectRule,
      funext fun θ ↦ by rw [ContinuousMap.const_apply, hf.powerFun_alwaysRejectRule θ]⟩)
  simp only [ContinuousMap.const_apply, integral_const, smul_eq_mul, mul_zero, sub_self,
    mul_one] at hle0 hle1
  have hmass_eq : νPos.real univ = νNeg.real univ := by linarith
  have hpos_ne : νPos ≠ 0 := fun h0 ↦ by
    have hneg0 : νNeg = 0 := Measure.measure_univ_eq_zero.mp (by
      rw [← ENNReal.ofReal_toReal (measure_ne_top νNeg univ), ← measureReal_def, ← hmass_eq, h0]
      simp)
    apply hν_ne; ext s hs
    rw [_root_.zero_apply, ν.apply_eq_posPart_real_sub_negPart_real hs]
    change νPos.real s - νNeg.real s = 0; simp [h0, hneg0]
  have hneg_ne : νNeg ≠ 0 := fun h0 ↦ hpos_ne (Measure.measure_univ_eq_zero.mp (by
    rw [← ENNReal.ofReal_toReal (measure_ne_top νPos univ), ← measureReal_def, hmass_eq, h0]
    simp))
  have hopt : ∀ δ', IsRandomizedTest δ' →
      ∫ θ, powerFun volume f δ' θ ∂νPos - ∫ θ, powerFun volume f δ' θ ∂νNeg ≤
        ∫ θ, powerFun volume f (constDecisionRule (1 / 2)) θ ∂νPos -
          ∫ θ, powerFun volume f (constDecisionRule (1 / 2)) θ ∂νNeg := fun δ' hδ' ↦ by
    let q : C(Icc (-1 : ℝ) 1, ℝ) := ⟨powerFun volume f δ',
      hf.continuous_powerFun hasTVContinuousMutuallyAbsCont_unitGaussian hδ'⟩
    have hq := hν_max q (mem_powerSetContinuous_iff.mpr ⟨δ', hδ', rfl⟩)
    simp only [q, ContinuousMap.coe_mk, ContinuousMap.const_apply] at hq
    have hpow_half : ∀ θ, powerFun volume f (constDecisionRule (1 / 2)) θ = 1 / 2 :=
      fun θ ↦ hf.powerFun_constDecisionRule (1 / 2) θ
    rw [show (fun θ ↦ powerFun volume (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ)
        (constDecisionRule (1 / 2)) θ) = fun _ ↦ (1 / 2 : ℝ) from funext hpow_half]
    simpa only [f, νPos, νNeg] using hq
  obtain ⟨γ, _, h_ae⟩ := (isOptimal_signedMeasure_iff_ae_eq_genBayesRule hf ν hpos_ne hneg_ne
    (isRandomizedTest_constDecisionRule (by constructor <;> norm_num))).mp hopt
  let πPos : Measure (Icc (-1 : ℝ) 1) := (νPos univ)⁻¹ • νPos
  let πNeg : Measure (Icc (-1 : ℝ) 1) := (νNeg univ)⁻¹ • νNeg
  have : IsProbabilityMeasure πPos := isProbabilityMeasure_smul_inv_univ νPos hpos_ne
  have : IsProbabilityMeasure πNeg := isProbabilityMeasure_smul_inv_univ νNeg hneg_ne
  have hc1 : νNeg.real univ / νPos.real univ = 1 := by
    have hpos_pos : 0 < νPos.real univ :=
      ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hpos_ne).ne' (measure_lt_top _ _).ne
    rw [hmass_eq, div_self (hmass_eq ▸ hpos_pos).ne']
  rw [hc1] at h_ae
  have h_ae_eq : ∀ᵐ y ∂volume, ∫ θ, f θ y ∂πPos = ∫ θ, f θ y ∂πNeg := by
    filter_upwards [h_ae] with y hy
    simp only [constDecisionRule_apply, genBayesRule_apply, one_mul] at hy
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_right hlt.not_gt, ite_eq_right hne] at hy; norm_num at hy
    · rw [ite_eq_left hgt] at hy; norm_num at hy
  have hcont_int : ∀ (ρ : Measure (Icc (-1 : ℝ) 1)) [IsFiniteMeasure ρ],
      Continuous (fun y : ℝ ↦ ∫ θ : Icc (-1 : ℝ) 1, f θ y ∂ρ) := fun ρ _ ↦
    continuous_iff_continuousAt.mpr fun _ ↦
      continuousAt_of_dominated (bound := fun _ ↦ (√(2 * Real.pi))⁻¹)
        (Filter.Eventually.of_forall fun y ↦ by
          simp only [f, gaussianLocationDensity_apply, mul_one, one_pow]; fun_prop)
        (Filter.Eventually.of_forall fun y ↦ Filter.Eventually.of_forall fun θ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg θ y)]
          simp only [gaussianLocationDensity_apply, mul_one, one_pow]
          simpa using mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y - (θ : ℝ))])) (by positivity))
        (integrable_const _) (Filter.Eventually.of_forall fun θ ↦ by
          simp only [f, gaussianLocationDensity_apply, mul_one, one_pow]; fun_prop)
  obtain ⟨y₀, hy₀⟩ :=
    exists_ne_zero_gaussian_diff πPos πNeg (mutuallySingular_jordanDecomposition_norm ν) 1
  have hy_eq := congrFun ((hcont_int πPos).ae_eq_iff_eq volume (hcont_int πNeg) |>.mp h_ae_eq) y₀
  have hfac : ∀ ρ : Measure (Icc (-1 : ℝ) 1),
      ∫ θ : Icc (-1 : ℝ) 1, f θ y₀ ∂ρ = ((√(2 * Real.pi))⁻¹ * Real.exp (-y₀ ^ 2 / 2)) *
        ∫ θ : Icc (-1 : ℝ) 1, Real.exp (y₀ * (θ : ℝ) - (θ : ℝ) ^ 2 / 2) ∂ρ := fun ρ ↦ by
    simp only [f, gaussianLocationDensity_one_factor, integral_const_mul]
  rw [hfac πPos, hfac πNeg] at hy_eq
  exact hy₀ (by rw [one_mul, sub_eq_zero]; exact mul_left_cancel₀ (by positivity) hy_eq)

/-! ### 3. Zero-Measure Boundary and Failure of Theorem 3 and Corollary 4 -/

/-- Zero-probability boundary condition for the unit-variance Gaussian
location model on `[-1, 1]` under any mutually singular probability priors `πPos ⟂ₘ πNeg`. -/
theorem volume_genBayesBoundary_unitGaussian_eq_zero
    (πPos πNeg : Measure (Icc (-1 : ℝ) 1))
    [IsProbabilityMeasure πPos] [IsProbabilityMeasure πNeg]
    (hsing : πPos ⟂ₘ πNeg) (c : ℝ) :
    volume (genBayesBoundary (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ)
      πPos πNeg c) = 0 := by
  let G : ℝ → ℝ := fun y ↦
    ∫ θ : Icc (-1 : ℝ) 1, Real.exp (y * (θ : ℝ) - (θ : ℝ) ^ 2 / 2) ∂πPos -
      c * ∫ θ : Icc (-1 : ℝ) 1, Real.exp (y * (θ : ℝ) - (θ : ℝ) ^ 2 / 2) ∂πNeg
  have hset : genBayesBoundary (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ)
      πPos πNeg c = {y ∈ (univ : Set ℝ) | G y = 0} := by
    ext y; simp only [mem_genBayesBoundary_iff, mem_univ, true_and,
      gaussianLocationDensity_one_factor, integral_const_mul]
    have hpref : (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) ≠ 0 := by positivity
    dsimp only [G]; constructor
    · intro h
      rw [mul_left_comm c, ← sub_eq_zero, ← mul_sub, mul_eq_zero, or_iff_right hpref] at h
      exact h
    · intro h; rw [sub_eq_zero.mp h, mul_left_comm]
  rw [hset]
  obtain ⟨hG_eq, hG_sum⟩ := gaussian_diff_powerSeries πPos πNeg c
  obtain ⟨y₀, hy₀⟩ := exists_ne_zero_gaussian_diff πPos πNeg hsing c
  exact (Real.analyticOnNhd_of_summable_norm_pow hG_eq hG_sum).measure_setOf_eq_zero
    isPreconnected_univ ⟨y₀, mem_univ _, hy₀⟩

/-- Failure of Theorem 3: in the unit-variance Gaussian location
model on `[-1, 1]`, `p ≡ 1 / 2` cannot be realized by any generalized Bayes rule with mutually
singular probability priors `πPos ⟂ₘ πNeg`. -/
theorem not_exists_genBayesRule_half_unitGaussian :
    ¬ ∃ (πPos πNeg : Measure (Icc (-1 : ℝ) 1)) (c : ℝ) (γ : ℝ → ℝ),
      IsProbabilityMeasure πPos ∧ IsProbabilityMeasure πNeg ∧ πPos ⟂ₘ πNeg ∧
        0 ≤ c ∧ IsRandomizedTest γ ∧
        powerFun volume (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ)
          (genBayesRule (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ)
            πPos πNeg c γ) =
          (ContinuousMap.const (Icc (-1 : ℝ) 1) (1 / 2 : ℝ) : Icc (-1 : ℝ) 1 → ℝ) := by
  rintro ⟨πPos, πNeg, c, γ, hπPos, hπNeg, hsing, _, hγ, hpow⟩
  let f : Icc (-1 : ℝ) 1 → ℝ → ℝ := fun θ ↦ gaussianLocationDensity 1 θ
  let δStar : ℝ → ℝ := genBayesRule f πPos πNeg c γ
  have hf := isDensityFamily_unitGaussian
  have hδStar : IsRandomizedTest δStar := hf.isRandomizedTest_genBayesRule πPos πNeg c hγ
  have h_ae_det : ∀ᵐ y ∂volume, δStar y = 0 ∨ δStar y = 1 := by
    rw [ae_iff]; refine measure_mono_null (fun y hy ↦ ?_)
      (volume_genBayesBoundary_unitGaussian_eq_zero πPos πNeg hsing c)
    by_contra hnot; rw [Set.mem_ofPred_eq] at hy; rw [mem_genBayesBoundary_iff] at hnot
    change ∫ θ, f θ y ∂πPos ≠ c * ∫ θ, f θ y ∂πNeg at hnot; apply hy
    by_cases hlt : c * ∫ θ, f θ y ∂πNeg < ∫ θ, f θ y ∂πPos
    · simp [δStar, genBayesRule_apply, hlt]
    · simp [δStar, genBayesRule_apply, hlt, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  let w : ℝ → ℝ := fun y ↦ (δStar y - 1 / 2) * Real.exp (-y ^ 2 / 2)
  have hw_meas : AEStronglyMeasurable w volume :=
    ((hδStar.measurable.sub measurable_const).mul (Real.continuous_exp.measurable.comp
      ((measurable_id.pow_const 2).neg.div_const 2))).aestronglyMeasurable
  have hw_int : ∀ t ∈ Ioo (-1 : ℝ) 1, Integrable (fun y ↦ w y * Real.exp (t * y)) volume := by
    intro t _
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      ((1 / 2 : ℝ) * Real.exp (t ^ 2))).mono' (hw_meas.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hδ_abs : |δStar y - 1 / 2| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [hδStar.nonneg y], by linarith [hδStar.le_one y]⟩
    have hexp_le : Real.exp (-y ^ 2 / 2) * Real.exp (t * y) ≤
        Real.exp (t ^ 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (y / 2 - t)])
    rw [Real.norm_eq_abs]; dsimp only [w]
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (Real.exp_pos _).le,
      mul_assoc |δStar y - 1 / 2|]
    exact (mul_le_mul hδ_abs hexp_le (by positivity) (by norm_num)).trans_eq (by ring)
  have hw_zero : ∀ t ∈ Ioo (-1 : ℝ) 1, ∫ y, w y * Real.exp (t * y) ∂volume = 0 := by
    intro t ht; let θ : Icc (-1 : ℝ) 1 := ⟨t, Ioo_subset_Icc_self ht⟩
    have hsub : ∫ y, (δStar y - 1 / 2) * f θ y ∂volume = 0 := by
      have h1 : ∫ y, δStar y * f θ y ∂volume = 1 / 2 := by
        rw [← powerFun_apply volume f δStar θ]
        exact (congrFun hpow θ).trans (ContinuousMap.const_apply (1 / 2 : ℝ) θ)
      have h2 : ∫ y, (1 / 2 : ℝ) * f θ y ∂volume = 1 / 2 := by
        simpa only [powerFun_apply, constDecisionRule_apply] using
          hf.powerFun_constDecisionRule (1 / 2) θ
      have h_half := isRandomizedTest_constDecisionRule (Y := ℝ) (c := 1 / 2)
        (by constructor <;> norm_num)
      rw [show (fun y ↦ (δStar y - 1 / 2) * f θ y) = fun y ↦ δStar y * f θ y - (1 / 2 : ℝ) * f θ y
        from funext fun y ↦ by ring,
        integral_sub (hf.integrable_mul_of_isRandomizedTest hδStar θ)
          (by simpa only [constDecisionRule_apply] using
            hf.integrable_mul_of_isRandomizedTest h_half θ), h1, h2, sub_self]
    have hfac : (fun y ↦ (δStar y - 1 / 2) * f θ y) =
        fun y ↦ ((√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) * (w y * Real.exp (t * y)) := by
      ext y; dsimp only [f, θ, w]; rw [gaussianLocationDensity_apply]
      have hexp : Real.exp (-(y - t) ^ 2 / 2) =
          Real.exp (-t ^ 2 / 2) * (Real.exp (-y ^ 2 / 2) * Real.exp (t * y)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      simp only [one_pow, mul_one]; rw [hexp]; ring
    rw [hfac, integral_const_mul] at hsub
    exact mul_eq_zero.mp hsub |>.resolve_left (by positivity)
  have hae_false : ∀ᵐ y ∂(volume : Measure ℝ), False := by
    filter_upwards [ae_eq_zero_of_integral_exp_mul_eq_zero hw_meas (by norm_num : (-1 : ℝ) < 1)
      hw_int hw_zero, h_ae_det] with y hy_w hy_det
    have hy_half : δStar y = 1 / 2 := by
      dsimp only [w] at hy_w
      linarith [mul_eq_zero.mp hy_w |>.resolve_right (Real.exp_pos _).ne']
    rcases hy_det with hy0 | hy1 <;> linarith
  have hvol0 : (volume : Measure ℝ) univ = 0 := by
    simp [ae_iff] at hae_false
  rw [Real.volume_univ] at hvol0; exact ENNReal.top_ne_zero hvol0

/-- Failure of Corollary 4: `p ≡ 1 / 2` in the unit-variance Gaussian
location model on `[-1, 1]` cannot be realized by any deterministic generalized Bayes rule with
mutually singular probability priors `πPos ⟂ₘ πNeg`. -/
theorem not_exists_detGenBayesRule_half_unitGaussian :
    ¬ ∃ (πPos πNeg : Measure (Icc (-1 : ℝ) 1)) (c : ℝ),
      IsProbabilityMeasure πPos ∧ IsProbabilityMeasure πNeg ∧ πPos ⟂ₘ πNeg ∧ 0 ≤ c ∧
        powerFun volume (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ)
          (genBayesRule (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ)
            πPos πNeg c alwaysRejectRule) =
          (ContinuousMap.const (Icc (-1 : ℝ) 1) (1 / 2 : ℝ) : Icc (-1 : ℝ) 1 → ℝ) := by
  rintro ⟨πPos, πNeg, c, hπPos, hπNeg, hsing, hc, hpow⟩
  exact not_exists_genBayesRule_half_unitGaussian
    ⟨πPos, πNeg, c, alwaysRejectRule, hπPos, hπNeg, hsing, hc,
      isRandomizedTest_alwaysRejectRule, hpow⟩

end Papers.arxiv_2505_17851
