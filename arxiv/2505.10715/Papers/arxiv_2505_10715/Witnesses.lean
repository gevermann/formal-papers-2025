module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Enrique Aguilar, Paul-Christian
   Bürkner, "Dependency-Aware Shrinkage Priors for High Dimensional Regression",
   arXiv:2505.10715 (v1), https://arxiv.org/abs/2505.10715. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10715.CorrelationAndConsistency

import Mathlib.MeasureTheory.Constructions.Pi
import PaperLib.Statistics.Nonparametric.PartitionHistogram.Rosenthal
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Intended-Domain Non-Vacuity Witnesses and Compiling Source-Errata Counterexamples

Concrete non-degenerate intended-domain witnesses and compiling counterexamples for
Javier Enrique Aguilar and Paul-Christian Bürkner,
*Dependency-Aware Shrinkage Priors for High Dimensional Regression* (`arXiv:2505.10715v1`).

## Main declarations

* `dasp_fin2_intended_domain_witness`: concrete non-isotropic, non-equal-scale `2 × 2` regression
  witness (`ρ = 1/2`, `lam = ![1, 2]`, `X = 1`) simultaneously inhabiting and verifying the
  conjugate posterior, non-zero KL divergence, interior effective parameters, bivariate closed-form
  posterior mean, two-sided spectral norm bounds, and positive-definite `precisionCorr`, `ar1Corr`,
  `ma1Corr`, and `ma2SingleParamCorr`.
* `rademacherVecMeasure`, `rademacherSampleMeasure`, `dasp_ledoitWolf_consistency_high_dim_witness`:
  sequence-level high-dimensional (`p_n = 2(n+1) > k_n = n+1 → ∞`, aspect ratio `p_n / k_n = 2`,
  strictly positive-definite population covariance `Σ_n = I_{p_n}`) product-Rademacher design model
  jointly satisfying every hypothesis of `dasp_ledoitWolf_consistency` and
  `dasp_ledoitWolf_consistency_risk` and concluding both quadratic-mean convergence and asymptotic
  oracle risk equivalence.
* `posDef_ma2SingleParamCorr_half`: proves positive definiteness of `ma2SingleParamCorr p (1 / 2)`
  across all dimensions `p` via the spectral polynomial criterion
  `posDef_ma2SingleParamCorr_of_quad_pos`.
* `klDiv_daspPrior_erratum_factor_half_counterexample`,
  `daspPosteriorMean_fin2_erratum_exponent_counterexample`,
  `precisionCorr_unsquared_erratum_counterexample`,
  `ma1Corr_fin3_zero_entry_inv_ne_zero`,
  `daspPrecision_one_sub_erratum_counterexample`,
  `not_posDef_ledoitWolfEstimate_zero`,
  `not_posDef_ledoitWolfEstimate_rankOne_equal_rows`: machine-checked counterexamples witnessing
  the compiled TeX discrepancies documented in `README.md#formalization-notes` (Items 1, 2, 3, 5,
  and 7; Item 6 is witnessed by `not_posDef_ma1Corr_fin3_three_quarters`,
  `not_posDef_ma2Corr_fin3_three_quarters_zero`, and
  `not_posDef_ma2SingleParamCorr_fin3_four_fifths` in `CorrelationAndConsistency.lean`).

## Source correspondence

* Supports all headline theorems across `Defs.lean`, `Posterior.lean`, `SpectralBounds.lean`,
  `DivergenceAndShrinkage.lean`, and `CorrelationAndConsistency.lean`, as well as
  `README.md#formalization-notes`
  Items 1, 2, 3, 5, 6, and 7.

## Formalization Notes

* See `README.md#formalization-notes` Items 1, 2, 3, 5, and 7 for the exact compiled TeX equations
  and prose claims refuted by the counterexample lemmas below.
-/

public section

namespace Papers.arxiv_2505_10715

open Filter InformationTheory MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Finite-Dimensional Intended-Domain Non-Vacuity Witness -/

section Fin2Witness

/-- **Joint intended-domain non-vacuity witness (`Fin 2`, `ρ = 1 / 2`, `lam = ![1, 2]`, `X = 1`)**:
verifies simultaneously on a concrete non-isotropic, non-equal-scale `2 × 2` regression model that:
1. `Ω = Matrix.equicorr (Fin 2) (1 / 2)` and `daspCov 1 1 ![1, 2] Ω` are strictly positive definite,
   with `Ω ≠ 1`;
2. the KL divergence `(klDiv (daspPrior 1 1 ![1, 2] 1) (daspPrior 1 1 ![1, 2] Ω)).toReal` equals
   `(1 / 2) * Real.log (3 / 4) + 1 / 3`;
3. the effective number of parameters equals `11 / 9 ∈ (0, 2)`;
4. for `y = ![3, 6]`, the exact bivariate posterior mean equals `![2, 5]`;
5. the posterior precision inverse difference `‖(Q_Ω)⁻¹ - (Q_I)⁻¹‖` is strictly positive;
6. `precisionCorr (Ω⁻¹)`, `ar1Corr 2 (1 / 2)`, `ma1Corr 2 (1 / 2)`, and
   `ma2SingleParamCorr 3 (1 / 4)` are all strictly positive definite. -/
theorem dasp_fin2_intended_domain_witness :
    let lam : Fin 2 → ℝ := ![1, 2]
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.equicorr (Fin 2) (1 / 2)
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y : Fin 2 → ℝ := ![3, 6]
    Ω.PosDef ∧
      (daspCov 1 1 lam Ω).PosDef ∧
      Ω ≠ 1 ∧
      (klDiv (daspPrior 1 1 lam 1) (daspPrior 1 1 lam Ω)).toReal =
        (1 / 2) * Real.log (3 / 4) + 1 / 3 ∧
      daspEffectiveParams X 1 lam Ω = 11 / 9 ∧
      daspPosteriorMean X y 1 lam Ω 0 = 2 ∧
      daspPosteriorMean X y 1 lam Ω 1 = 5 ∧
      0 < ‖(daspPrecision X 1 lam Ω)⁻¹ - (daspPrecision X 1 lam 1)⁻¹‖ ∧
      (precisionCorr Ω⁻¹).PosDef ∧
      (ar1Corr 2 (1 / 2)).PosDef ∧
      (ma1Corr 2 (1 / 2)).PosDef ∧
      (ma2SingleParamCorr 3 (1 / 4)).PosDef := by
  intro lam Ω X y
  have hlam : ∀ i : Fin 2, lam i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hlam_pos : ∀ i : Fin 2, 0 < lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hρ : (1 / 2 : ℝ) ∈ Set.Ioo (-1) 1 := by norm_num
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  have hρ' : (1 / 2 : ℝ) ∈ Set.Ioo (-1 / ((Fintype.card (Fin 2) : ℝ) - 1)) 1 := by
    rw [Fintype.card_fin]; norm_num
  have hΩ_pd : Ω.PosDef := Matrix.posDef_equicorr_of_mem_Ioo hcard hρ'
  have hCov_pd : (daspCov 1 1 lam Ω).PosDef := posDef_daspCov one_ne_zero one_ne_zero hlam hΩ_pd
  have hΩ_ne_one : Ω ≠ 1 := by
    intro h
    have h01 : Ω 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := congrFun (congrFun h 0) 1
    simp only [Ω, Matrix.equicorr_apply, Fin.isValue, Fin.zero_ne_one, ↓reduceIte,
      Matrix.one_apply] at h01
    norm_num at h01
  have hkl : (klDiv (daspPrior 1 1 lam 1) (daspPrior 1 1 lam Ω)).toReal =
      (1 / 2) * Real.log (3 / 4) + 1 / 3 := by
    rw [toReal_klDiv_daspPrior_one_equicorr_fin_two one_ne_zero one_ne_zero hlam hρ]
    norm_num
  have hm0 : daspPosteriorMean X y 1 lam Ω 0 = 2 := by
    rw [daspPosteriorMean_fin2_equicorr_zero (hlam 0) (hlam 1) hρ y]
    norm_num [lam, y]
  have hm1 : daspPosteriorMean X y 1 lam Ω 1 = 5 := by
    rw [daspPosteriorMean_fin2_equicorr_one (hlam 0) (hlam 1) hρ y]
    norm_num [lam, y]
  have heff : daspEffectiveParams X 1 lam Ω = 11 / 9 := by
    rw [daspEffectiveParams_def]
    have hX1 : Xᵀ * X = 1 := by simp [X]
    rw [hX1, Matrix.mul_one, Matrix.trace, Fin.sum_univ_two]
    have hd0 : (daspPrecision X 1 lam Ω)⁻¹ 0 0 =
        daspPosteriorMean X ![1, 0] 1 lam Ω 0 := by
      simp [daspPosteriorMean_def, X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hd1 : (daspPrecision X 1 lam Ω)⁻¹ 1 1 =
        daspPosteriorMean X ![0, 1] 1 lam Ω 1 := by
      simp [daspPosteriorMean_def, X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.diag, hd0, hd1]
    rw [daspPosteriorMean_fin2_equicorr_zero (hlam 0) (hlam 1) hρ ![1, 0],
      daspPosteriorMean_fin2_equicorr_one (hlam 0) (hlam 1) hρ ![0, 1]]
    norm_num [lam]
  have hdiff_pos : 0 < ‖(daspPrecision X 1 lam Ω)⁻¹ - (daspPrecision X 1 lam 1)⁻¹‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hΩ1 :=
      (dasp_inv_precision_sub_norm_eq_zero_iff X hlam_pos hΩ_pd).mp (by rw [h0, norm_zero])
    exact hΩ_ne_one hΩ1
  have hprec_pd : (precisionCorr Ω⁻¹).PosDef := posDef_precisionCorr hΩ_pd.inv
  have har1_pd : (ar1Corr 2 (1 / 2)).PosDef := posDef_ar1Corr 2 (by norm_num)
  have hma1_pd : (ma1Corr 2 (1 / 2)).PosDef := by
    refine posDef_ma1Corr 2 fun _ ↦ ?_
    have hcos : Real.cos (Real.pi / ((2 : ℕ) + 1 : ℝ)) = 1 / 2 := by
      rw [show ((2 : ℕ) + 1 : ℝ) = 3 by norm_num]; exact Real.cos_pi_div_three
    rw [hcos]; norm_num
  have hma2_pd : (ma2SingleParamCorr 3 (1 / 4)).PosDef :=
    posDef_ma2SingleParamCorr_of_abs_add_lt_half 3 (by norm_num)
  exact ⟨hΩ_pd, hCov_pd, hΩ_ne_one, hkl, heff, hm0, hm1, hdiff_pos, hprec_pd, har1_pd, hma1_pd,
    hma2_pd⟩

end Fin2Witness

/-! ### 2. High-Dimensional (`p_n > k_n → ∞`) Sequence Witness for Ledoit–Wolf Consistency -/

section HighDimConsistencyWitness

open PaperLib.ProbabilityTheory

/-- Product of `p` independent Rademacher (`±1`) laws on `Fin p → ℝ`. -/
noncomputable def rademacherVecMeasure (p : ℕ) : Measure (Fin p → ℝ) :=
  Measure.pi fun _ : Fin p ↦ rademacherMeasure

instance instIsProbabilityMeasureRademacherVec (p : ℕ) :
    IsProbabilityMeasure (rademacherVecMeasure p) := by
  dsimp only [rademacherVecMeasure]; infer_instance

/-- Joint law of `k` independent `p`-dimensional Rademacher sample vectors on
`Fin k → Fin p → ℝ`. -/
noncomputable def rademacherSampleMeasure (k p : ℕ) : Measure (Fin k → Fin p → ℝ) :=
  Measure.pi fun _ : Fin k ↦ rademacherVecMeasure p

instance instIsProbabilityMeasureRademacherSample (k p : ℕ) :
    IsProbabilityMeasure (rademacherSampleMeasure k p) := by
  dsimp only [rademacherSampleMeasure]; infer_instance

private lemma integral_map_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Measurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]

private lemma ae_sq_eq_one_rademacherMeasure :
    ∀ᵐ x ∂rademacherMeasure, x ^ 2 = 1 := by
  filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (μ := rademacherMeasure) (ε := id) Measure.map_id] with x hx
  rcases hx with h1 | hm1
  · change x = 1 at h1; rw [h1]; norm_num
  · change x = -1 at hm1; rw [hm1]; norm_num

private lemma ae_coord_sq_eq_one_rademacherVec (p : ℕ) :
    ∀ᵐ v ∂rademacherVecMeasure p, ∀ i : Fin p, (v i) ^ 2 = 1 := by
  rw [ae_all_iff]
  intro i
  have hmp : MeasurePreserving (Function.eval i) (rademacherVecMeasure p) rademacherMeasure :=
    measurePreserving_eval _ i
  have hset : MeasurableSet {x : ℝ | x ^ 2 = 1} :=
    measurableSet_eq_fun (continuous_pow 2).measurable measurable_const
  have hae := ae_sq_eq_one_rademacherMeasure
  rw [← hmp.map_eq] at hae
  exact (ae_map_iff (measurable_pi_apply i).aemeasurable hset).mp hae

private lemma norm_sq_rademacherVec_ae (k p : ℕ) (j : Fin k) :
    ∀ᵐ ω ∂rademacherSampleMeasure k p,
      ‖WithLp.toLp 2 (ω j)‖ ^ 2 = (p : ℝ) := by
  have hmp : MeasurePreserving (Function.eval j) (rademacherSampleMeasure k p)
      (rademacherVecMeasure p) :=
    measurePreserving_eval _ j
  let S : Set (Fin p → ℝ) := ⋂ i : Fin p, {v : Fin p → ℝ | (v i) ^ 2 = 1}
  have hset : MeasurableSet S :=
    MeasurableSet.iInter fun i ↦
      measurableSet_eq_fun ((continuous_pow 2).measurable.comp (continuous_apply i).measurable)
        measurable_const
  have hae_v : ∀ᵐ v ∂rademacherVecMeasure p, v ∈ S := by
    filter_upwards [ae_coord_sq_eq_one_rademacherVec p] with v hv
    exact Set.mem_iInter.mpr hv
  rw [← hmp.map_eq] at hae_v
  filter_upwards [(ae_map_iff (measurable_pi_apply j).aemeasurable hset).mp hae_v] with ω hω
  have hcoord : ∀ i : Fin p, (ω j i) ^ 2 = 1 := fun i ↦ Set.mem_iInter.mp hω i
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin p, ‖(WithLp.toLp 2 (ω j)).ofLp i‖ ^ 2
      = ∑ i : Fin p, (ω j i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          change ‖ω j i‖ ^ 2 = (ω j i) ^ 2
          rw [Real.norm_eq_abs, sq_abs]
    _ = ∑ _i : Fin p, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ hcoord i
    _ = (p : ℝ) := by simp

private lemma cov_rademacherVec (p : ℕ) (i₁ i₂ : Fin p) :
    ∫ v, v i₁ * v i₂ ∂rademacherVecMeasure p = (1 : Matrix (Fin p) (Fin p) ℝ) i₁ i₂ := by
  by_cases h : i₁ = i₂
  · subst h
    have hmp : MeasurePreserving (Function.eval i₁) (rademacherVecMeasure p) rademacherMeasure :=
      measurePreserving_eval _ i₁
    have hint := integral_map_measurePreserving (g := fun x : ℝ ↦ x ^ 2) hmp
      (continuous_pow 2).measurable
    simpa [sq] using hint.trans (by simp [integral_pow_rademacherMeasure 2])
  · have hindep : IndepFun (fun v : Fin p → ℝ ↦ v i₁) (fun v : Fin p → ℝ ↦ v i₂)
        (rademacherVecMeasure p) := by
      have hi : iIndepFun (fun (i : Fin p) (v : Fin p → ℝ) ↦ v i) (rademacherVecMeasure p) :=
        iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
      exact hi.indepFun h
    have hm1 : MeasurePreserving (Function.eval i₁) (rademacherVecMeasure p) rademacherMeasure :=
      measurePreserving_eval _ i₁
    have hm2 : MeasurePreserving (Function.eval i₂) (rademacherVecMeasure p) rademacherMeasure :=
      measurePreserving_eval _ i₂
    have hmul := hindep.integral_mul_eq_mul_integral
      (measurable_pi_apply i₁).aestronglyMeasurable
      (measurable_pi_apply i₂).aestronglyMeasurable
    change (∫ v : Fin p → ℝ, v i₁ * v i₂ ∂rademacherVecMeasure p) =
      (∫ v : Fin p → ℝ, v i₁ ∂rademacherVecMeasure p) *
        (∫ v : Fin p → ℝ, v i₂ ∂rademacherVecMeasure p) at hmul
    have hi1 : ∫ v : Fin p → ℝ, v i₁ ∂rademacherVecMeasure p = 0 :=
      (integral_map_measurePreserving (g := fun x : ℝ ↦ x) hm1 measurable_id).trans
        integral_id_rademacherMeasure
    rw [hmul, hi1, zero_mul, Matrix.one_apply_ne h]

private lemma inner_fourth_moment_rademacherVec_prod (p : ℕ) :
    ∫ pair : (Fin p → ℝ) × (Fin p → ℝ),
        (∑ i : Fin p, pair.1 i * pair.2 i) ^ 4 ∂
          ((rademacherVecMeasure p).prod (rademacherVecMeasure p)) ≤
      (2 * rosenthalEvenConst 2) * (p : ℝ) ^ 2 := by
  let μ := rademacherVecMeasure p
  let P2 := μ.prod μ
  let Q : Measure (Fin p → ℝ × ℝ) :=
    Measure.pi fun _ : Fin p ↦ rademacherMeasure.prod rademacherMeasure
  let Z : Fin p → (Fin p → ℝ × ℝ) → ℝ := fun i w ↦ (w i).1 * (w i).2
  have hZ_indep : iIndepFun Z Q :=
    iIndepFun_pi fun _ ↦ (measurable_fst.mul measurable_snd).aemeasurable
  have hprod_moment : ∀ k : ℕ,
      ∫ z : ℝ × ℝ, (z.1 * z.2) ^ k ∂(rademacherMeasure.prod rademacherMeasure) =
        if Even k then 1 else 0 := fun k ↦ by
    simp_rw [mul_pow]
    rw [integral_prod_mul (f := fun x : ℝ ↦ x ^ k) (g := fun y : ℝ ↦ y ^ k),
      integral_pow_rademacherMeasure k]
    split_ifs <;> ring
  have hZ_int1 : ∀ i ∈ (Finset.univ : Finset (Fin p)), Integrable (Z i) Q := fun i _ ↦ by
    have hmp : MeasurePreserving (Function.eval i) Q (rademacherMeasure.prod rademacherMeasure) :=
      measurePreserving_eval _ i
    have hint_base : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2)
        (rademacherMeasure.prod rademacherMeasure) :=
      (integrable_rademacherMeasure id).mul_prod (integrable_rademacherMeasure id)
    exact hmp.integrable_comp_of_integrable hint_base
  have hZ_int4 : ∀ i ∈ (Finset.univ : Finset (Fin p)),
      Integrable (fun w ↦ (Z i w) ^ (2 * 2)) Q := fun i _ ↦ by
    have hmp : MeasurePreserving (Function.eval i) Q (rademacherMeasure.prod rademacherMeasure) :=
      measurePreserving_eval _ i
    have hint_base : Integrable (fun z : ℝ × ℝ ↦ (z.1 * z.2) ^ 4)
        (rademacherMeasure.prod rademacherMeasure) := by
      simp_rw [mul_pow]
      exact (integrable_pow_rademacherMeasure 4).mul_prod (integrable_pow_rademacherMeasure 4)
    exact hmp.integrable_comp_of_integrable hint_base
  have hZ_zero : ∀ i ∈ (Finset.univ : Finset (Fin p)), ∫ w, Z i w ∂Q = 0 := fun i _ ↦ by
    have hmp : MeasurePreserving (Function.eval i) Q (rademacherMeasure.prod rademacherMeasure) :=
      measurePreserving_eval _ i
    have hc := integral_map_measurePreserving (g := fun z : ℝ × ℝ ↦ z.1 * z.2) hmp
      (measurable_fst.mul measurable_snd)
    have h1 : ∫ z : ℝ × ℝ, z.1 * z.2 ∂(rademacherMeasure.prod rademacherMeasure) = 0 := by
      simpa using hprod_moment 1
    exact hc.trans h1
  have hZ_m2 : ∀ i : Fin p, ∫ w, (Z i w) ^ 2 ∂Q = 1 := fun i ↦ by
    have hmp : MeasurePreserving (Function.eval i) Q (rademacherMeasure.prod rademacherMeasure) :=
      measurePreserving_eval _ i
    have hc := integral_map_measurePreserving (g := fun z : ℝ × ℝ ↦ (z.1 * z.2) ^ 2) hmp
      ((continuous_pow 2).measurable.comp (measurable_fst.mul measurable_snd))
    have h2 : ∫ z : ℝ × ℝ, (z.1 * z.2) ^ 2 ∂(rademacherMeasure.prod rademacherMeasure) = 1 := by
      simpa using hprod_moment 2
    exact hc.trans h2
  have hZ_m4 : ∀ i : Fin p, ∫ w, (Z i w) ^ 4 ∂Q = 1 := fun i ↦ by
    have hmp : MeasurePreserving (Function.eval i) Q (rademacherMeasure.prod rademacherMeasure) :=
      measurePreserving_eval _ i
    have hc := integral_map_measurePreserving (g := fun z : ℝ × ℝ ↦ (z.1 * z.2) ^ 4) hmp
      ((continuous_pow 4).measurable.comp (measurable_fst.mul measurable_snd))
    have h4 : ∫ z : ℝ × ℝ, (z.1 * z.2) ^ 4 ∂(rademacherMeasure.prod rademacherMeasure) = 1 := by
      simpa [show Even 4 by decide] using hprod_moment 4
    exact hc.trans h4
  have hros := integral_sum_pow_two_mul_le hZ_indep (m := 2) (by omega) Finset.univ
    hZ_int1 hZ_int4 hZ_zero
  have hmp_equiv : MeasurePreserving
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin p)) Q P2 := by
    dsimp only [Q, P2, μ, rademacherVecMeasure]
    exact measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin p)
      (fun _ : Fin p ↦ rademacherMeasure) (fun _ : Fin p ↦ rademacherMeasure)
  have hint_eq : (∫ pair : (Fin p → ℝ) × (Fin p → ℝ),
        (∑ i : Fin p, pair.1 i * pair.2 i) ^ 4 ∂P2) =
      ∫ w, (∑ i ∈ (Finset.univ : Finset (Fin p)), Z i w) ^ (2 * 2) ∂Q := by
    rw [← hmp_equiv.integral_comp' (g := fun pair : (Fin p → ℝ) × (Fin p → ℝ) ↦
      (∑ i : Fin p, pair.1 i * pair.2 i) ^ 4)]
    rfl
  rw [hint_eq]
  have hsum2 : (∑ i ∈ (Finset.univ : Finset (Fin p)), ∫ ω, Z i ω ^ 2 ∂Q) = (p : ℝ) := by
    simp [hZ_m2]
  have hsum4 : (∑ i ∈ (Finset.univ : Finset (Fin p)), ∫ ω, Z i ω ^ (2 * 2) ∂Q) = (p : ℝ) := by
    have h4eq : ∀ i : Fin p, ∫ ω, Z i ω ^ (2 * 2) ∂Q = 1 := hZ_m4
    simp [h4eq]
  have hc_nn : 0 ≤ rosenthalEvenConst 2 := by
    rw [rosenthalEvenConst_def]; positivity
  have hros' : ∫ ω, (∑ i ∈ (Finset.univ : Finset (Fin p)), Z i ω) ^ (2 * 2) ∂Q ≤
      rosenthalEvenConst 2 * ((p : ℝ) ^ 2 + (p : ℝ)) := by
    calc ∫ ω, (∑ i ∈ (Finset.univ : Finset (Fin p)), Z i ω) ^ (2 * 2) ∂Q
        ≤ rosenthalEvenConst 2 *
            ((∑ i ∈ (Finset.univ : Finset (Fin p)), ∫ ω, Z i ω ^ 2 ∂Q) ^ 2 +
              ∑ i ∈ (Finset.univ : Finset (Fin p)), ∫ ω, Z i ω ^ (2 * 2) ∂Q) := hros
      _ = rosenthalEvenConst 2 * ((p : ℝ) ^ 2 + (p : ℝ)) := by rw [hsum2, hsum4]
  have hp_le_sq : (p : ℝ) ≤ (p : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      nlinarith
  nlinarith [hros', hc_nn, hp_le_sq]

/-- Sample vector observation map `X n j ω = toLp 2 (ω j)` for the high-dimensional Rademacher
design sequence `p_n = 2(n + 1) > k_n = n + 1`. -/
noncomputable def highDimRademacherObs (n : ℕ) (j : Fin (n + 1))
    (ω : Fin (n + 1) → Fin (2 * (n + 1)) → ℝ) : EuclideanSpace ℝ (Fin (2 * (n + 1))) :=
  WithLp.toLp 2 (ω j)

/-- Sample second-moment matrix for the high-dimensional Rademacher design sequence. -/
noncomputable def highDimRademacherSampleCov (n : ℕ)
    (ω : Fin (n + 1) → Fin (2 * (n + 1)) → ℝ) :
    Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) ℝ :=
  TauCeti.sampleSecondMoment fun j i ↦ (highDimRademacherObs n j ω) i

/-- Population linear-shrinkage oracle for the high-dimensional Rademacher design sequence. -/
noncomputable def highDimRademacherOracle (n : ℕ)
    (ω : Fin (n + 1) → Fin (2 * (n + 1)) → ℝ) :
    Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) ℝ :=
  let P := rademacherSampleMeasure (n + 1) (2 * (n + 1))
  let Sig : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) ℝ := 1
  let S := highDimRademacherSampleCov n
  if ledoitWolfDeltaSq P S Sig = 0 then ledoitWolfMu Sig • 1
  else ledoitWolfOracle
    ((ledoitWolfBetaSq P S Sig / ledoitWolfDeltaSq P S Sig) * ledoitWolfMu Sig)
    (ledoitWolfAlphaSq Sig / ledoitWolfDeltaSq P S Sig) (S ω)

/-- **High-dimensional (`p_n = 2(n + 1) > k_n = n + 1 → ∞`) intended-domain sequence witness**:
verifies on an explicit sequence of genuine high-dimensional (`p_n > k_n`) product-Rademacher design
distributions with strictly positive-definite population covariance `Σ_n = I_{p_n}` that every
hypothesis of `dasp_ledoitWolf_consistency` and `dasp_ledoitWolf_consistency_risk` holds (`C = 2`,
`C_8 = 1`, `C_Σ = 1`), and concludes quadratic-mean consistency of `S_n*` and asymptotic oracle
quadratic-risk equivalence. -/
theorem dasp_ledoitWolf_consistency_high_dim_witness :
    (∀ n : ℕ, Fintype.card (Fin (n + 1)) < Fintype.card (Fin (2 * (n + 1)))) ∧
      (∀ n : ℕ, (1 : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) ℝ).PosDef) ∧
      Tendsto (fun n ↦ ∫ ω, Matrix.scaledFrobeniusNormSq
          (ledoitWolfEstimate (highDimRademacherSampleCov n ω)
            (fun j ↦ highDimRademacherObs n j ω) - highDimRademacherOracle n ω) ∂
          (rademacherSampleMeasure (n + 1) (2 * (n + 1))))
        atTop (nhds 0) ∧
      Tendsto (fun n ↦
        |∫ ω, Matrix.scaledFrobeniusNormSq
            (ledoitWolfEstimate (highDimRademacherSampleCov n ω)
              (fun j ↦ highDimRademacherObs n j ω) - 1) ∂
            (rademacherSampleMeasure (n + 1) (2 * (n + 1))) -
          ∫ ω, Matrix.scaledFrobeniusNormSq (highDimRademacherOracle n ω - 1) ∂
            (rademacherSampleMeasure (n + 1) (2 * (n + 1)))|)
        atTop (nhds 0) := by
  let κ : ℕ → Type := fun n ↦ Fin (n + 1)
  let ι : ℕ → Type := fun n ↦ Fin (2 * (n + 1))
  let Ω_prob : ℕ → Type := fun n ↦ κ n → ι n → ℝ
  let P : ∀ n, Measure (Ω_prob n) := fun n ↦ rademacherSampleMeasure (n + 1) (2 * (n + 1))
  let X : ∀ n, κ n → Ω_prob n → EuclideanSpace ℝ (ι n) := highDimRademacherObs
  let Sig : ∀ n, Matrix (ι n) (ι n) ℝ := fun _ ↦ 1
  have hCp_nn : 0 ≤ 2 * rosenthalEvenConst 2 := by
    rw [rosenthalEvenConst_def]; positivity
  have hdim_gt : ∀ n : ℕ, Fintype.card (Fin (n + 1)) < Fintype.card (Fin (2 * (n + 1))) :=
    fun n ↦ by simp only [Fintype.card_fin]; omega
  have hSig_pd : ∀ n : ℕ, (1 : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) ℝ).PosDef :=
    fun _ ↦ Matrix.PosDef.one
  have hX_meas : ∀ n j, Measurable (X n j) := fun n j ↦
    (MeasurableEquiv.toLp 2 (ι n → ℝ)).measurable.comp (measurable_pi_apply j)
  have hX_indep : ∀ n, iIndepFun (X n) (P n) := fun n ↦
    iIndepFun_pi fun _ ↦ (MeasurableEquiv.toLp 2 (ι n → ℝ)).measurable.aemeasurable
  have hX_mem : ∀ n j, MemLp (fun ω ↦ ‖X n j ω‖ ^ 2) 4 (P n) := fun n j ↦ by
    have hae : (fun _ : Ω_prob n ↦ ((2 * (n + 1) : ℕ) : ℝ)) =ᵐ[P n] fun ω ↦ ‖X n j ω‖ ^ 2 :=
      Filter.EventuallyEq.symm (norm_sq_rademacherVec_ae (n + 1) (2 * (n + 1)) j)
    exact (memLp_const ((2 * (n + 1) : ℕ) : ℝ)).ae_eq hae
  have hX_cov : ∀ n j (i₁ i₂ : ι n), ∫ ω, X n j ω i₁ * X n j ω i₂ ∂(P n) = Sig n i₁ i₂ := by
    intro n j i₁ i₂
    have hmp : MeasurePreserving (Function.eval j) (P n) (rademacherVecMeasure (2 * (n + 1))) :=
      measurePreserving_eval _ j
    have hcomp := integral_map_measurePreserving (g := fun v : ι n → ℝ ↦ v i₁ * v i₂) hmp
      ((continuous_apply i₁).mul (continuous_apply i₂)).measurable
    simpa [X, highDimRademacherObs, Sig] using hcomp.trans (cov_rademacherVec (2 * (n + 1)) i₁ i₂)
  have hratio : ∀ n, (Fintype.card (ι n) : ℝ) / (Fintype.card (κ n) : ℝ) ≤ (2 : ℝ) := fun n ↦ by
    simp only [κ, ι, Fintype.card_fin]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ 2 hpos.ne']
  have hM8 : ∀ n j, ∫ ω, (‖X n j ω‖ ^ 2 / (Fintype.card (ι n) : ℝ)) ^ 4 ∂(P n) ≤ (1 : ℝ) := by
    intro n j
    have hae : ∀ᵐ ω ∂(P n), (‖X n j ω‖ ^ 2 / (Fintype.card (ι n) : ℝ)) ^ 4 = 1 := by
      filter_upwards [norm_sq_rademacherVec_ae (n + 1) (2 * (n + 1)) j] with ω hω
      have hcard_eq : (Fintype.card (ι n) : ℝ) = ((2 * (n + 1) : ℕ) : ℝ) := by simp [ι]
      rw [show ‖X n j ω‖ ^ 2 = ((2 * (n + 1) : ℕ) : ℝ) from hω, hcard_eq,
        div_self (by positivity), one_pow]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hSig_norm : ∀ n, ‖Sig n‖ ≤ (1 : ℝ) := fun n ↦ by
    dsimp only [Sig]
    rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (ι n) (ι n) ℝ)]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hv : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (ι n) (ι n) ℝ) v = v := by
      ext i
      have hmul : ((1 : Matrix (ι n) (ι n) ℝ).toEuclideanLin v).ofLp =
          (1 : Matrix (ι n) (ι n) ℝ) *ᵥ v.ofLp := by
        simpa only [Matrix.toLin'_apply] using
          Matrix.ofLp_toLpLin (p := 2) (q := 2) (1 : Matrix (ι n) (ι n) ℝ) v
      change ((1 : Matrix (ι n) (ι n) ℝ).toEuclideanLin v).ofLp i = v.ofLp i
      rw [hmul, Matrix.one_mulVec]
    rw [hv, one_mul]
  have hPair : ∀ n (a b : κ n), a ≠ b →
      ∫ ω, (⟪X n a ω, X n b ω⟫_ℝ ^ 2 / (Fintype.card (ι n) : ℝ)) ^ 2 ∂(P n) ≤
        (2 * rosenthalEvenConst 2) * (Fintype.card (ι n) : ℝ) := by
    intro n a b hab
    let p := 2 * (n + 1)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hcard_ι : (Fintype.card (ι n) : ℝ) = (p : ℝ) := by simp [ι, p]
    rw [hcard_ι]
    have hmp_pair : MeasurePreserving (fun ω : Ω_prob n ↦ (ω a, ω b)) (P n)
        ((rademacherVecMeasure p).prod (rademacherVecMeasure p)) :=
      TauCeti.measurePreserving_eval_pair _ hab
    have hrew : ∀ ω : Ω_prob n,
        (⟪X n a ω, X n b ω⟫_ℝ ^ 2 / (p : ℝ)) ^ 2 =
          (p : ℝ)⁻¹ ^ 2 * (∑ i : Fin p, ω a i * ω b i) ^ 4 := fun ω ↦ by
      have hinner : ⟪X n a ω, X n b ω⟫_ℝ = ∑ i : Fin p, ω a i * ω b i := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ω b i * ω a i = ω a i * ω b i
        ring
      rw [hinner, div_pow, ← pow_mul]
      ring
    simp_rw [hrew]
    rw [integral_const_mul]
    let g_pair : (Fin p → ℝ) × (Fin p → ℝ) → ℝ := fun pair ↦ (∑ i : Fin p, pair.1 i * pair.2 i) ^ 4
    have hg_meas : Measurable g_pair := by
      dsimp only [g_pair]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        ((continuous_apply i).measurable.comp measurable_fst).mul
          ((continuous_apply i).measurable.comp measurable_snd)).pow_const 4
    have hint_pair : (∫ ω : Ω_prob n, (∑ i : Fin p, ω a i * ω b i) ^ 4 ∂(P n)) =
        ∫ pair : (Fin p → ℝ) × (Fin p → ℝ),
          (∑ i : Fin p, pair.1 i * pair.2 i) ^ 4 ∂
            ((rademacherVecMeasure p).prod (rademacherVecMeasure p)) :=
      integral_map_measurePreserving (g := g_pair) hmp_pair hg_meas
    rw [hint_pair]
    have h4 := inner_fourth_moment_rademacherVec_prod p
    calc (p : ℝ)⁻¹ ^ 2 *
          ∫ pair : (Fin p → ℝ) × (Fin p → ℝ),
            (∑ i : Fin p, pair.1 i * pair.2 i) ^ 4 ∂
              ((rademacherVecMeasure p).prod (rademacherVecMeasure p))
        ≤ (p : ℝ)⁻¹ ^ 2 * ((2 * rosenthalEvenConst 2) * (p : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ = 2 * rosenthalEvenConst 2 := by field_simp [hp_pos.ne']
      _ ≤ (2 * rosenthalEvenConst 2) * (p : ℝ) := by
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
            have : 1 ≤ p := by omega
            exact_mod_cast this
          nlinarith [hCp_nn, hp1]
  have hn_top : Tendsto (fun n ↦ (Fintype.card (κ n) : ℝ)) atTop atTop := by
    simp only [κ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hcons := dasp_ledoitWolf_consistency P X Sig hX_meas hX_indep hX_mem hX_cov
    hCp_nn hratio hM8 hSig_norm hPair hn_top
  have hrisk := dasp_ledoitWolf_consistency_risk P X Sig hX_meas hX_indep hX_mem hX_cov
    hCp_nn hratio hM8 hSig_norm hPair hn_top
  exact ⟨hdim_gt, hSig_pd, hcons.2.2.2.2.2, hrisk⟩

end HighDimConsistencyWitness

/-! ### 3. Compiling Counterexamples for Source Discrepancies -/

section SourceErrataCounterexamples

/-- **Unscaled KL divergence counterexample**:
at `p = 2` and `ρ = 1 / 2`, the true KL divergence
`(klDiv (daspPrior 1 1 ![1, 1] 1) (daspPrior 1 1 ![1, 1] (Matrix.equicorr (Fin 2) (1/2)))).toReal`
is strictly positive (`(1/2) log(3/4) + 1/3`) and strictly unequal to the unhalved expression
`(Ω⁻¹).trace + log(Ω.det) - 2`. -/
theorem klDiv_daspPrior_erratum_factor_half_counterexample :
    let Ω := Matrix.equicorr (Fin 2) (1 / 2)
    (klDiv (daspPrior 1 1 ![1, 1] 1) (daspPrior 1 1 ![1, 1] Ω)).toReal ≠
      (Ω⁻¹).trace + Real.log Ω.det - 2 := by
  intro Ω hbad
  have hlam : ∀ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  have hρ' : (1 / 2 : ℝ) ∈ Set.Ioo (-1 / ((Fintype.card (Fin 2) : ℝ) - 1)) 1 := by
    rw [Fintype.card_fin]; norm_num
  have hΩ_pd : Ω.PosDef := Matrix.posDef_equicorr_of_mem_Ioo hcard hρ'
  have htrue := toReal_klDiv_daspPrior_one_left (σ := 1) (τ := 1) (lam := ![1, 1])
    one_ne_zero one_ne_zero hlam hΩ_pd
  rw [Fintype.card_fin] at htrue
  have hzero : (klDiv (daspPrior 1 1 ![1, 1] 1) (daspPrior 1 1 ![1, 1] Ω)).toReal = 0 := by
    linarith [htrue, hbad]
  have heq := toReal_klDiv_daspPrior_one_equicorr_fin_two (σ := 1) (τ := 1) (lam := ![1, 1])
    one_ne_zero one_ne_zero hlam (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (-1) 1)
  rw [hzero] at heq
  have hlog_gt : -(1 / 3 : ℝ) ≤ Real.log (3 / 4) := by
    have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    have hinv : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
      rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  norm_num at heq
  linarith

/-- **Unsquared bivariate posterior mean numerator counterexample**:
at `lam = ![1, 1]`, `ρ = -1 / 2`, and `b_hat = ![1, 0]`, the true posterior mean coordinate `0`
equals `7 / 15`, whereas replacing `1 - ρ ^ 2` by `1 - ρ` in the numerator gives `2 / 3 ≠ 7 / 15`.
-/
theorem daspPosteriorMean_fin2_erratum_exponent_counterexample :
    let lam : Fin 2 → ℝ := ![1, 1]
    let ρ : ℝ := -(1 / 2)
    let b_hat : Fin 2 → ℝ := ![1, 0]
    daspPosteriorMean (1 : Matrix (Fin 2) (Fin 2) ℝ) b_hat 1 lam (Matrix.equicorr (Fin 2) ρ) 0 =
        7 / 15 ∧
      (lam 0 ^ 2 * (1 + lam 1 ^ 2 * (1 - ρ)) * b_hat 0 + ρ * lam 0 * lam 1 * b_hat 1) /
          ((1 + lam 0 ^ 2) * (1 + lam 1 ^ 2) - ρ ^ 2 * lam 0 ^ 2 * lam 1 ^ 2) = 2 / 3 ∧
      daspPosteriorMean (1 : Matrix (Fin 2) (Fin 2) ℝ) b_hat 1 lam (Matrix.equicorr (Fin 2) ρ) 0 ≠
        (lam 0 ^ 2 * (1 + lam 1 ^ 2 * (1 - ρ)) * b_hat 0 + ρ * lam 0 * lam 1 * b_hat 1) /
          ((1 + lam 0 ^ 2) * (1 + lam 1 ^ 2) - ρ ^ 2 * lam 0 ^ 2 * lam 1 ^ 2) := by
  intro lam ρ b_hat
  have hm := daspPosteriorMean_fin2_equicorr_zero (lam := lam)
    (by norm_num [lam]) (by norm_num [lam]) (by norm_num [ρ] : ρ ∈ Set.Ioo (-1) 1) b_hat
  rw [hm]
  norm_num [lam, ρ, b_hat]

/-- **Scale-invariance failure of unsquared diagonal division**:
for `Θ = ![![2, 1], ![1, 2]]`, dividing off-diagonal entries by the unsquared product
`Θ 0 0 * Θ 1 1` fails positive scalar invariance (`1 / 4 ≠ 1 / 8`), whereas `precisionCorr` is
scale-invariant. -/
theorem precisionCorr_unsquared_erratum_counterexample :
    let Θ : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 2]]
    Θ 0 1 / (Θ 0 0 * Θ 1 1) ≠ (2 * Θ 0 1) / ((2 * Θ 0 0) * (2 * Θ 1 1)) := by
  intro Θ
  norm_num [Θ]

/-- **Separation of marginal and conditional independence under `daspPrior`**:
for `Ω = ma1Corr 3 (1 / 2)` on `Fin 3`, `Ω` is positive definite with `Ω 0 2 = 0` (so `b 0` and
`b 2` are marginally independent under `daspPrior`), yet `(Ω⁻¹) 0 2 = 1 / 2 ≠ 0` (so `b 0` and
`b 2` are not conditionally independent given `b 1` under `daspPrior`). -/
theorem ma1Corr_fin3_zero_entry_inv_ne_zero :
    let Ω := ma1Corr 3 (1 / 2 : ℝ)
    Ω.PosDef ∧
      Ω 0 2 = 0 ∧
      Ω⁻¹ 0 2 = 1 / 2 ∧
      ¬ CondIndepFun (MeasurableSpace.comap (restCoords (0 : Fin 3) 2) inferInstance)
          (measurable_restCoords (0 : Fin 3) 2).comap_le
          (fun b : EuclideanSpace ℝ (Fin 3) ↦ b 0)
          (fun b : EuclideanSpace ℝ (Fin 3) ↦ b 2)
          (daspPrior 1 1 (fun _ : Fin 3 ↦ 1) Ω) := by
  intro Ω
  have hpd : Ω.PosDef := by
    refine posDef_ma1Corr 3 fun _ ↦ ?_
    have hcos : Real.cos (Real.pi / ((3 : ℕ) + 1 : ℝ)) = √2 / 2 := by
      rw [show ((3 : ℕ) + 1 : ℝ) = 4 by norm_num]; exact Real.cos_pi_div_four
    rw [hcos]
    have hsq : (√2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      calc (√2 / 2) ^ 2 = (√2) ^ 2 / 4 := by ring
        _ = 2 / 4 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 1 / 2 := by norm_num
    rw [hsq]; norm_num
  have h02 : Ω 0 2 = 0 := by simp [Ω, ma1Corr_apply]
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![3 / 2, -1, 1 / 2], ![-1, 2, -1], ![1 / 2, -1, 3 / 2]]
  have hΩ_inv : Ω⁻¹ = M := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    have hn1 : (-1 : ℤ).natAbs = 1 := rfl
    have hn2 : (-2 : ℤ).natAbs = 2 := rfl
    fin_cases i <;> fin_cases j <;>
      · dsimp only [Ω, M]
        simp only [ma1Corr_apply, Matrix.one_apply, Fin.isValue]
        norm_num [hn1, hn2]
  have hinv02 : Ω⁻¹ 0 2 = 1 / 2 := by rw [hΩ_inv]; norm_num [M]
  have hnot_ci : ¬ CondIndepFun (MeasurableSpace.comap (restCoords (0 : Fin 3) 2) inferInstance)
      (measurable_restCoords (0 : Fin 3) 2).comap_le
      (fun b : EuclideanSpace ℝ (Fin 3) ↦ b 0)
      (fun b : EuclideanSpace ℝ (Fin 3) ↦ b 2)
      (daspPrior 1 1 (fun _ : Fin 3 ↦ 1) Ω) := by
    rw [condIndepFun_eval_daspPrior_iff one_ne_zero one_ne_zero (fun _ ↦ one_ne_zero) hpd
      (by decide : (0 : Fin 3) ≠ 2), hinv02]
    norm_num
  exact ⟨hpd, h02, hinv02, hnot_ci⟩

/-- **Unsigned precision-difference counterexample**:
at `X = 1`, `lam = ![1, 1]`, and `Ω = Matrix.equicorr (Fin 2) (1 / 2)`,
`daspPrecision X 1 lam 1 - daspPrecision X 1 lam Ω ≠
  (daspScaleMatrix lam)⁻¹ * (Ω⁻¹ - 1) * (daspScaleMatrix lam)⁻¹`. -/
theorem daspPrecision_one_sub_erratum_counterexample :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let lam : Fin 2 → ℝ := ![1, 1]
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.equicorr (Fin 2) (1 / 2)
    daspPrecision X 1 lam 1 - daspPrecision X 1 lam Ω ≠
      (daspScaleMatrix lam)⁻¹ * (Ω⁻¹ - 1) * (daspScaleMatrix lam)⁻¹ := by
  intro X lam Ω hbad
  have htrue := daspPrecision_one_sub_eq_neg X lam Ω
  have hzero : (daspScaleMatrix lam)⁻¹ * (Ω⁻¹ - 1) * (daspScaleMatrix lam)⁻¹ = 0 := by
    ext i j
    have h1 := congrFun (congrFun htrue i) j
    have h2 := congrFun (congrFun hbad i) j
    simp only [Matrix.neg_apply, Matrix.zero_apply] at h1 ⊢
    linarith
  have hlam : ∀ i : Fin 2, lam i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [lam]
  have h1m : 1 - (1 / 2 : ℝ) ≠ 0 := by norm_num
  have h1p : 1 + ((Fintype.card (Fin 2) : ℝ) - 1) * (1 / 2 : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]; norm_num
  have h01 := congrFun (congrFun hzero 0) 1
  rw [inv_daspScaleMatrix hlam] at h01
  simp only [Ω, Matrix.inv_equicorr h1m h1p, Fintype.card_fin, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.zero_apply, smul_eq_mul, Fin.isValue, Fin.zero_ne_one, ↓reduceIte] at h01
  norm_num [lam] at h01

/-- **Global `MA(2)` spectral witness at `ρ = 1 / 2`**:
for every dimension `p`, `ma2SingleParamCorr p (1 / 2)` (used in the paper's simulation study) is
strictly positive definite, even though `|1 / 2| + |(1 - 1 / 2) * (1 / 2)| = 3 / 4 ≥ 1 / 2`
exceeds the diagonal-dominance threshold. -/
theorem posDef_ma2SingleParamCorr_half (p : ℕ) :
    (ma2SingleParamCorr p (1 / 2 : ℝ)).PosDef := by
  refine posDef_ma2SingleParamCorr_of_quad_pos p fun t _ ↦ ?_
  nlinarith [sq_nonneg (t + 1 / 2)]

/-- **Ledoit–Wolf zero-trace counterexample**:
when `S = 0` (`ledoitWolfSampleMeanEig S = 0`), `ledoitWolfEstimate S X = 0` is NOT positive
definite, showing the guard `0 < ledoitWolfSampleMeanEig S` in
`posDef_precisionCorr_ledoitWolfEstimate` is necessary against the prose claim
(`content/02_methods.tex`, line 368) that `S*` is always positive definite. -/
theorem not_posDef_ledoitWolfEstimate_zero :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 0
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    ledoitWolfSampleMeanEig S = 0 ∧ ¬ (ledoitWolfEstimate S X).PosDef := by
  intro S X
  have hm : ledoitWolfSampleMeanEig S = 0 := by
    simp [S, ledoitWolfSampleMeanEig_def]
  have hest : ledoitWolfEstimate S X = 0 := by
    simp [ledoitWolfEstimate_def, S, hm]
  refine ⟨hm, fun hpd ↦ ?_⟩
  rw [hest] at hpd
  have h00 : (0 : ℝ) < (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := hpd.diag_pos
  norm_num at h00

/-- **Ledoit–Wolf zero-weight counterexample**:
for identical nonzero observations `X 0 = X 1 = (1, 0)` on `Fin 2`, `S = TauCeti.sampleSecondMoment`
is rank-1 with `0 < ledoitWolfSampleMeanEig S` and `0 < ledoitWolfSampleDSq S`, yet
`ledoitWolfShrinkageWeight S X = 0` and `ledoitWolfEstimate S X = S` is NOT positive definite,
showing the guard `0 < ledoitWolfShrinkageWeight S X` is necessary. -/
theorem not_posDef_ledoitWolfEstimate_rankOne_equal_rows :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let S : Matrix (Fin 2) (Fin 2) ℝ := TauCeti.sampleSecondMoment fun k i ↦ X k i
    S.PosSemidef ∧
      0 < ledoitWolfSampleMeanEig S ∧
      0 < ledoitWolfSampleDSq S ∧
      ledoitWolfShrinkageWeight S X = 0 ∧
      ¬ (ledoitWolfEstimate S X).PosDef := by
  intro X S
  have hS_psd : S.PosSemidef := TauCeti.posSemidef_sampleSecondMoment _
  have hS_eq : S = ![![1, 0], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum, X]
  have hm : ledoitWolfSampleMeanEig S = 1 / 2 := by
    rw [ledoitWolfSampleMeanEig_def, hS_eq]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Fintype.card_fin]
    norm_num
  have hd : ledoitWolfSampleDSq S = 1 / 4 := by
    let D : Matrix (Fin 2) (Fin 2) ℝ := ![![1 / 2, 0], ![0, -(1 / 2)]]
    have hmat : S - (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = D := by
      ext i j
      rw [Matrix.sub_apply, Matrix.smul_apply, hS_eq]
      fin_cases i <;> fin_cases j <;> simp [D]
      norm_num
    rw [ledoitWolfSampleDSq_def, hm, hmat, Matrix.scaledFrobeniusNormSq_def]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.transpose_apply, Fintype.card_fin]
    norm_num [D]
  have hbbar : ledoitWolfSampleBBarSq S X = 0 := by
    rw [ledoitWolfSampleBBarSq_def]
    have hdiff : ∀ k : Fin 2, Matrix.vecMulVec (X k).ofLp (X k).ofLp - S = 0 := fun k ↦ by
      ext i j
      rw [Matrix.sub_apply, Matrix.vecMulVec_apply, hS_eq]
      fin_cases i <;> fin_cases j <;> simp [X]
    simp [hdiff, Matrix.scaledFrobeniusNormSq_def]
  have hw : ledoitWolfShrinkageWeight S X = 0 := by
    rw [ledoitWolfShrinkageWeight_def, ledoitWolfSampleBSq_def, hbbar, hd]
    norm_num
  have hest : ledoitWolfEstimate S X = S := by
    rw [ledoitWolfEstimate_def, hw, zero_mul, zero_smul, zero_add, sub_zero, one_smul]
  refine ⟨hS_psd, by rw [hm]; norm_num, by rw [hd]; norm_num, hw, fun hpd ↦ ?_⟩
  rw [hest, hS_eq] at hpd
  have h11 : (0 : ℝ) < (![![(1 : ℝ), 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := hpd.diag_pos
  norm_num at h11

end SourceErrataCounterexamples

end Papers.arxiv_2505_10715
