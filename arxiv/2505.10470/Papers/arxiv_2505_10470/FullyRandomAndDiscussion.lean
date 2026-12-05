module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olov Schavemaker, "Separating balls with
   partly random hyperplanes with a view to partly random neural networks", arXiv:2505.10470,
   https://arxiv.org/abs/2505.10470. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2505_10470.Setting
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import PaperLib.Geometry.Sphere.CapVolume
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Papers.arxiv_2505_10470.RandomBiases
import Papers.arxiv_2505_10470.RandomWeights
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Fully Random Hyperplanes, Asymptotics, and RVFL Tessellations

This module formalizes Sections 5 and 6 of Olov Schavemaker,
*"Separating balls with partly random hyperplanes with a view to partly random neural networks"*
(`arXiv:2505.10470`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2505.10470».prob_bias_separates_given_weight_eq`,
  `Papers.«arxiv-2505.10470».prob_bias_separates_given_weight_le`: exact conditional separation
  probability `(‖c - x‖ / (2 * k)) * max (|⟪w, ‖x - c‖⁻¹ • (x - c)⟫_ℝ| - (p + r) / (p + r + δ)) 0`
  given a unit weight vector `w`, together with its uniform upper bound `δ / (2 * k)`.
- `Papers.«arxiv-2505.10470».prob_fully_random_separates_eq`,
  `Papers.«arxiv-2505.10470».prob_hasLaw_joint_separates_eq`,
  `Papers.«arxiv-2505.10470».prob_hasLaw_indep_separates_eq`: exact separation probability for
  independent uniform weight and uniform bias hyperplanes `H[w; b]`, in product-measure,
  joint-law, and independent random-variable forms.
- `Papers.«arxiv-2505.10470».regularizedIncompleteBeta_cos_sq_mul_sin_le`,
  `Papers.«arxiv-2505.10470».regularizedIncompleteBeta_coneParamQ_bounds`,
  `Papers.«arxiv-2505.10470».fullyRandomFormula_mem_Icc`,
  `Papers.«arxiv-2505.10470».prob_fully_random_separates_mem_Icc`: two-sided beta-integral bounds
  confirming that the fully random separation probability formula lies in `[0, 1]`.
- `Papers.«arxiv-2505.10470».prob_fully_random_le_chain`,
  `Papers.«arxiv-2505.10470».prob_fully_random_le_random_weights`: comparison showing that fully
  random separation probability is bounded above by the random-weight separation probability.
- `Papers.«arxiv-2505.10470».leading_term_lt_gamma_ratio`,
  `Papers.«arxiv-2505.10470».gamma_ratio_bounds`,
  `Papers.«arxiv-2505.10470».gamma_ratio_isEquivalent`,
  `Papers.«arxiv-2505.10470».prob_fully_random_separates_lt_gautschi`,
  `Papers.«arxiv-2505.10470».prob_fully_random_separates_le_gautschi`,
  `Papers.«arxiv-2505.10470».prob_fully_random_separates_isBigO`: Gamma-ratio identity, two-sided
  Gautschi bounds, `√(2 / (n * π))` asymptotic equivalence, and uniform `O(1 / √n)` dimensional
  decay of the fully random separation probability.
- `Papers.«arxiv-2505.10470».tendsto_random_weights_prob_one`,
  `Papers.«arxiv-2505.10470».tendsto_random_weights_prob_one_nhds`,
  `Papers.«arxiv-2505.10470».tendsto_random_weights_prob_one_eps`,
  `Papers.«arxiv-2505.10470».exists_delta_random_weights_prob_gt`: convergence to `1` of the
  random-weight separation probability as `(p + r) / (p + r + δ) → 0`.
- `Papers.«arxiv-2505.10470».prob_fully_random_le_random_biases_chain`,
  `Papers.«arxiv-2505.10470».prob_fully_random_le_random_biases`,
  `Papers.«arxiv-2505.10470».not_isBigO_const_one_div_sqrt`: comparison with random biases and
  proof that positive constants such as `δ / (2 * k)` are not `O(1 / √n)`.
- `Papers.«arxiv-2505.10470».rvflFeature`, `Papers.«arxiv-2505.10470».rvflNetwork`,
  `Papers.«arxiv-2505.10470».sameTessellationCell`,
  `Papers.«arxiv-2505.10470».rvflFeature_same_orthant`,
  `Papers.«arxiv-2505.10470».reluActivation`, `Papers.«arxiv-2505.10470».hardtanhActivation`:
  RVFL neural networks and orthant invariance of hidden feature maps on hyperplane tessellation
  cells.
- `Papers.«arxiv-2505.10470».witnessCenter₁`, `Papers.«arxiv-2505.10470».witnessCenter₂`,
  `Papers.«arxiv-2505.10470».witness_standing_assumptions`,
  `Papers.«arxiv-2505.10470».witness_separates`: concrete 3-dimensional joint non-vacuity
  witness for all standing assumptions and explicit ball separation.

## Source correspondence

Formalized from `sampta2025arxiv.tex`, Sections 5–6:
- Section 5 (`\label{sec:fully_random}`): `prob_bias_separates_given_weight_eq`,
  `prob_bias_separates_given_weight_le`,
  `prob_fully_random_separates_eq` (`\label{thm:fully_random}`),
  `prob_hasLaw_joint_separates_eq`, `prob_hasLaw_indep_separates_eq`,
  `regularizedIncompleteBeta_cos_sq_mul_sin_le`, `regularizedIncompleteBeta_coneParamQ_bounds`,
  `fullyRandomFormula_mem_Icc`, `prob_fully_random_separates_mem_Icc`.
- Section 6 (`\label{sec:discussion}`): `prob_fully_random_le_chain`,
  `prob_fully_random_le_random_weights`, `leading_term_lt_gamma_ratio`, `gamma_ratio_bounds`,
  `gamma_ratio_isEquivalent`, `prob_fully_random_separates_le_gautschi`,
  `prob_fully_random_separates_isBigO`, `tendsto_random_weights_prob_one`,
  `prob_fully_random_le_random_biases_chain`, `not_isBigO_const_one_div_sqrt`, `rvflFeature`,
  `rvflNetwork` (`\eqref{eq:rvfl}`), `sameTessellationCell`, `rvflFeature_same_orthant`.

## Formalization notes

- In Section 6 (`sampta2025arxiv.tex`, lines 389–392), the RVFL feature vector is defined with
  pre-activations `(w_j \mid x) + b_j`, whereas Section 2 (line 128) defines `\H[w; b]` as the zero
  locus of `u \mapsto (w \mid u) - b`. Thus the zero locus of `x \mapsto (w_j \mid x) + b_j` is
  `\H[w_j; -b_j]` rather than `\H[w_j; b_j]`. We formalize `sameTessellationCell w c` for
  `hyperplane (w j) (c j)`, prove `rvflFeature_same_orthant` for `sameTessellationCell w (-b)`,
  and record `rvflFeature_relu_pos_bias_tessellation_counterexample` for `+b`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2505_10470

/-! ### 1. Section 5: Conditional Bias Probability and Fully Random Theorem -/

section FullyRandom

private lemma biasMeasure_real_Icc_of_le {k u v : ℝ}
    (hk : 0 < k) (huv : u ≤ v) (hku : -k ≤ u) (hvk : v ≤ k) :
    (biasMeasure k).real (Set.Icc u v) = (v - u) / (2 * k) := by
  rw [Measure.real, biasMeasure_eq_cond_Icc, ProbabilityTheory.cond_apply measurableSet_Icc,
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc hku hvk), Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma prob_bias_separates_given_weight_of_lt {n : ℕ}
    {w c x : EuclideanSpace ℝ (Fin n)} {r p k : ℝ}
    (hw : ‖w‖ = 1) (hr : 0 < r) (hp : 0 < p) (hk_pos : 0 < k)
    (hk : max ‖c‖ ‖x‖ ≤ k) (hlt : ⟪w, c⟫_ℝ < ⟪w, x⟫_ℝ)
    (hpr : p + r ≤ ⟪w, x⟫_ℝ - ⟪w, c⟫_ℝ) :
    (biasMeasure k).real {b : ℝ | Separates w b c r x p} =
      (⟪w, x⟫_ℝ - ⟪w, c⟫_ℝ - (p + r)) / (2 * k) := by
  set u : ℝ := ⟪w, c⟫_ℝ + r
  set v : ℝ := ⟪w, x⟫_ℝ - p
  have huv : u ≤ v := by linarith
  have hset : {b : ℝ | Separates w b c r x p} = Set.Icc u v :=
    Set.ext fun b ↦ separates_iff_mem_Icc_of_lt hw hr hp hlt
  have hu_mem : u ∈ Set.Icc (-k) k :=
    mem_Icc_of_separates hw hr hp hk (hset.ge (Set.left_mem_Icc.mpr huv))
  have hv_mem : v ∈ Set.Icc (-k) k :=
    mem_Icc_of_separates hw hr hp hk (hset.ge (Set.right_mem_Icc.mpr huv))
  rw [hset, biasMeasure_real_Icc_of_le hk_pos huv hu_mem.1 hv_mem.2]
  ring

/-- Conditional on a fixed unit weight vector `w`, the uniform bias probability that `H[w; b]`
separates `Metric.ball c r` and `Metric.ball x p` equals
`(‖c - x‖ / (2 * k)) * max (|⟪w, ‖x - c‖⁻¹ • (x - c)⟫_ℝ| - (p + r) / (p + r + δ)) 0`. -/
theorem prob_bias_separates_given_weight_eq {n : ℕ}
    {w c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) (hw : ‖w‖ = 1) :
    (biasMeasure k).real {b : ℝ | Separates w b c r x p} =
      (‖c - x‖ / (2 * k)) *
        max (|⟪w, ‖x - c‖⁻¹ • (x - c)⟫_ℝ| - (p + r) / (p + r + δ)) 0 := by
  have hden : 0 < p + r + δ := by linarith
  have hk_pos : 0 < k := (pos_of_norm_sub_eq hr hp hδ hcx hk).2.1
  have hxc_norm : ‖x - c‖ = p + r + δ := by rw [norm_sub_rev, hcx]
  set ω₀ : EuclideanSpace ℝ (Fin n) := ‖x - c‖⁻¹ • (x - c)
  have hinner_eq : ⟪w, x - c⟫_ℝ = (p + r + δ) * ⟪w, ω₀⟫_ℝ := by
    rw [real_inner_smul_right, hxc_norm]
    field_simp
  have habs_eq : |⟪w, x - c⟫_ℝ| = (p + r + δ) * |⟪w, ω₀⟫_ℝ| := by
    rw [hinner_eq, abs_mul, abs_of_pos hden]
  by_cases hcase : p + r ≤ |⟪w, x - c⟫_ℝ|
  · have hratio : (p + r) / (p + r + δ) ≤ |⟪w, ω₀⟫_ℝ| :=
      (div_le_iff₀' hden).mpr (by linarith [habs_eq])
    have hrhs :
        (‖c - x‖ / (2 * k)) * max (|⟪w, ω₀⟫_ℝ| - (p + r) / (p + r + δ)) 0 =
          (|⟪w, x - c⟫_ℝ| - (p + r)) / (2 * k) := by
      rw [max_eq_left (sub_nonneg.mpr hratio), hcx, habs_eq]
      field_simp
    rw [hrhs, inner_sub_right]
    rcases lt_or_ge ⟪w, c⟫_ℝ ⟪w, x⟫_ℝ with hlt | hge
    · have habs_pos : |⟪w, x⟫_ℝ - ⟪w, c⟫_ℝ| = ⟪w, x⟫_ℝ - ⟪w, c⟫_ℝ :=
        abs_of_pos (sub_pos.mpr hlt)
      rw [inner_sub_right, habs_pos] at hcase
      rw [habs_pos]
      exact prob_bias_separates_given_weight_of_lt hw hr hp hk_pos hk hlt hcase
    · have hlt : ⟪w, x⟫_ℝ < ⟪w, c⟫_ℝ := by
        rw [inner_sub_right] at hcase
        rcases eq_or_lt_of_le hge with heq | hgt
        · rw [heq, sub_self, abs_zero] at hcase
          linarith
        · exact hgt
      have habs_neg : |⟪w, x⟫_ℝ - ⟪w, c⟫_ℝ| = ⟪w, c⟫_ℝ - ⟪w, x⟫_ℝ :=
        (abs_of_neg (sub_neg.mpr hlt)).trans (neg_sub _ _)
      rw [inner_sub_right, habs_neg] at hcase
      have hcomm : {b : ℝ | Separates w b c r x p} = {b : ℝ | Separates w b x p c r} :=
        Set.ext fun b ↦ separates_comm w b c r x p
      have hk' : max ‖x‖ ‖c‖ ≤ k := by rwa [max_comm]
      have hpr' : r + p ≤ ⟪w, c⟫_ℝ - ⟪w, x⟫_ℝ := by linarith
      rw [habs_neg, hcomm, prob_bias_separates_given_weight_of_lt hw hp hr hk_pos hk' hlt hpr']
      ring
  · push Not at hcase
    have hratio : |⟪w, ω₀⟫_ℝ| < (p + r) / (p + r + δ) :=
      (lt_div_iff₀' hden).mpr (by linarith [habs_eq])
    have hset : {b : ℝ | Separates w b c r x p} = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hb
      exact hcase.not_ge ((exists_separates_iff_abs_inner_ge hw hr hp).mp ⟨b, hb⟩)
    rw [hset, measureReal_empty, max_eq_right (sub_nonpos.mpr hratio.le), mul_zero]

/-- Conditional on any unit weight vector `w`, the uniform bias separation probability is bounded
above by `δ / (2 * k)`. -/
theorem prob_bias_separates_given_weight_le {n : ℕ}
    {w c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) (hw : ‖w‖ = 1) :
    (biasMeasure k).real {b : ℝ | Separates w b c r x p} ≤ δ / (2 * k) := by
  have hden : 0 < p + r + δ := by linarith
  have hk_pos : 0 < k := (pos_of_norm_sub_eq hr hp hδ hcx hk).2.1
  have hxc_norm : ‖x - c‖ = p + r + δ := by rw [norm_sub_rev, hcx]
  have hω₀ : ‖‖x - c‖⁻¹ • (x - c)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hxc_norm,
      inv_mul_cancel₀ hden.ne']
  have hcs : |⟪w, ‖x - c‖⁻¹ • (x - c)⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm w _).trans (by rw [hw, hω₀, mul_one])
  have hsub : |⟪w, ‖x - c‖⁻¹ • (x - c)⟫_ℝ| - (p + r) / (p + r + δ) ≤ δ / (p + r + δ) := by
    have hone : (1 : ℝ) - (p + r) / (p + r + δ) = δ / (p + r + δ) := by
      field_simp
      ring
    linarith
  have hmax :
      max (|⟪w, ‖x - c‖⁻¹ • (x - c)⟫_ℝ| - (p + r) / (p + r + δ)) 0 ≤ δ / (p + r + δ) :=
    max_le hsub (by positivity)
  rw [prob_bias_separates_given_weight_eq hr hp hδ hcx hk hw]
  calc (‖c - x‖ / (2 * k)) *
        max (|⟪w, ‖x - c‖⁻¹ • (x - c)⟫_ℝ| - (p + r) / (p + r + δ)) 0
      ≤ (‖c - x‖ / (2 * k)) * (δ / (p + r + δ)) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = δ / (2 * k) := by
        rw [hcx]
        field_simp

private lemma measurableSet_separates_prod {n : ℕ}
    {c x : EuclideanSpace ℝ (Fin n)} {r p : ℝ} (hr : 0 < r) (hp : 0 < p) :
    MeasurableSet
      {p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
        Separates p_wb.1.1 p_wb.2 c r x p} := by
  have hset :
      {p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
        Separates p_wb.1.1 p_wb.2 c r x p} =
        ({p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
            ⟪p_wb.1.1, c⟫_ℝ + r ≤ p_wb.2} ∩
          {p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
            p_wb.2 ≤ ⟪p_wb.1.1, x⟫_ℝ - p}) ∪
        ({p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
            ⟪p_wb.1.1, x⟫_ℝ + p ≤ p_wb.2} ∩
          {p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
            p_wb.2 ≤ ⟪p_wb.1.1, c⟫_ℝ - r}) := by
    ext ⟨w, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
    exact separates_iff_mem_Icc_of_norm_eq_one (mem_sphere_zero_iff_norm.mp w.2) hr hp
  have hw_cont : Continuous
      (fun p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦ p_wb.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hc_meas : Measurable
      (fun p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦ ⟪p_wb.1.1, c⟫_ℝ + r) :=
    ((hw_cont.inner continuous_const).add continuous_const).measurable
  have hx_meas : Measurable
      (fun p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦ ⟪p_wb.1.1, x⟫_ℝ - p) :=
    ((hw_cont.inner continuous_const).sub continuous_const).measurable
  have hx_add_meas : Measurable
      (fun p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦ ⟪p_wb.1.1, x⟫_ℝ + p) :=
    ((hw_cont.inner continuous_const).add continuous_const).measurable
  have hc_sub_meas : Measurable
      (fun p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦ ⟪p_wb.1.1, c⟫_ℝ - r) :=
    ((hw_cont.inner continuous_const).sub continuous_const).measurable
  have hb_meas : Measurable
      (fun p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦ p_wb.2) :=
    continuous_snd.measurable
  rw [hset]
  exact ((measurableSet_le hc_meas hb_meas).inter (measurableSet_le hb_meas hx_meas)).union
    ((measurableSet_le hx_add_meas hb_meas).inter (measurableSet_le hb_meas hc_sub_meas))

/-- Fubini / tower identity expressing the joint separation probability as the expectation over
`weightMeasure n` of the conditional separation probability under `biasMeasure k`. -/
theorem prob_fully_random_eq_integral_bias {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hk : 0 < k) :
    (jointMeasure n k).real
        {p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
          Separates p_wb.1.1 p_wb.2 c r x p} =
      ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (biasMeasure k).real {b : ℝ | Separates w.1 b c r x p} ∂(weightMeasure n) := by
  let _ : IsProbabilityMeasure (weightMeasure n) := isProbabilityMeasure_weightMeasure hn
  let _ : IsProbabilityMeasure (biasMeasure k) := isProbabilityMeasure_biasMeasure hk
  let _ : IsProbabilityMeasure (jointMeasure n k) := isProbabilityMeasure_jointMeasure hn hk
  let PWB := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ
  let S : Set PWB := {p_wb | Separates p_wb.1.1 p_wb.2 c r x p}
  have hS : MeasurableSet S := measurableSet_separates_prod hr hp
  have hint : Integrable (S.indicator (fun _ : PWB ↦ (1 : ℝ))) (jointMeasure n k) :=
    (integrable_indicator_iff hS).mpr (integrableOn_const (measure_ne_top _ _))
  rw [← integral_indicator_one hS, jointMeasure_def]
  change (∫ x : PWB, S.indicator (fun _ : PWB ↦ (1 : ℝ)) x
    ∂(weightMeasure n).prod (biasMeasure k)) = _
  rw [integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  have hSw : MeasurableSet {b : ℝ | Separates w.1 b c r x p} :=
    hS.preimage measurable_prodMk_left
  have hind : (fun b : ℝ ↦ S.indicator (fun _ : PWB ↦ (1 : ℝ)) (w, b)) =
      ({b : ℝ | Separates w.1 b c r x p}).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
    ext b
    by_cases hb : Separates w.1 b c r x p <;> simp [S, hb]
  dsimp only
  rw [hind]
  exact integral_indicator_one hSw

private lemma integral_comp_inner_uniformSphere {n : ℕ} (hn : 2 ≤ n)
    {ω₀ : EuclideanSpace ℝ (Fin n)} (hω₀ : ‖ω₀‖ = 1)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g ⟪w.1, ω₀⟫_ℝ ∂(weightMeasure n) =
      (ProbabilityTheory.beta (((n : ℝ) - 1) / 2) (1 / 2))⁻¹ *
        ∫ z in Set.Ioo (-1 : ℝ) 1, g z * (1 - z ^ 2) ^ (((n : ℝ) - 1) / 2 - 1) := by
  let a : ℝ := ((n : ℝ) - 1) / 2
  have ha : 0 < a := by
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hn)
    exact div_pos (sub_pos.mpr hn1) two_pos
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn
  have hmap : (weightMeasure n).map (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ⟪ω₀, w.1⟫_ℝ) =
      (betaMeasure a a).map (fun x : ℝ ↦ -1 + 2 * x) := by
    rw [weightMeasure_def, TauCeti.Probability.map_inner_uniformSphereMeasure hd ω₀]
    simp [a, hω₀]
  have hinner_comm : (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g ⟪w.1, ω₀⟫_ℝ) =
      fun w ↦ g ⟪ω₀, w.1⟫_ℝ :=
    funext fun w ↦ by rw [real_inner_comm]
  have hmeas_inner : Measurable
      (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ⟪ω₀, w.1⟫_ℝ) :=
    (continuous_const.inner continuous_subtype_val).measurable
  let ρ : ℝ → ℝ :=
    (Set.Ioo (-1 : ℝ) 1).indicator fun z ↦ (1 - z ^ 2) ^ (a - 1) / ProbabilityTheory.beta (1 / 2) a
  have hdens : (betaMeasure a a).map (fun x : ℝ ↦ -1 + 2 * x) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z)) := by
    rw [TauCeti.Probability.betaMeasure_map_centered_eq_withDensity a]
    congr 1
    ext z
    by_cases hz : z ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [ρ, hz]
  have hρ_meas : AEMeasurable ρ volume :=
    (Measurable.indicator (by fun_prop) measurableSet_Ioo).aemeasurable
  have hρ_nn : (0 : ℝ → ℝ) ≤ᵐ[volume] ρ := Filter.Eventually.of_forall fun z ↦ by
    by_cases hz : z ∈ Set.Ioo (-1 : ℝ) 1
    · simp only [ρ, Set.indicator_of_mem hz, Pi.zero_apply]
      exact div_nonneg (Real.rpow_nonneg (by nlinarith [hz.1, hz.2]) _)
        (beta_pos (by norm_num) ha).le
    · simp [ρ, hz]
  rw [hinner_comm, ← integral_map hmeas_inner.aemeasurable hg.aestronglyMeasurable, hmap, hdens,
    TauCeti.Probability.integral_withDensity_ofReal hρ_meas hρ_nn]
  have hcongr : (fun z : ℝ ↦ ρ z • g z) =
      (Set.Ioo (-1 : ℝ) 1).indicator
        (fun z : ℝ ↦ (ProbabilityTheory.beta a (1 / 2))⁻¹ * (g z * (1 - z ^ 2) ^ (a - 1))) := by
    ext z
    by_cases hz : z ∈ Set.Ioo (-1 : ℝ) 1
    · simp only [ρ, Set.indicator_of_mem hz, smul_eq_mul, beta_comm (1 / 2) a]
      ring
    · simp [ρ, hz]
  rw [hcongr, integral_indicator measurableSet_Ioo, integral_const_mul]

private lemma integral_Ioo_max_abs_sub_mul_one_sub_sq {a s₀ Q : ℝ}
    (ha : 0 < a) (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) (hQ : Q = 1 - s₀ ^ 2) :
    (∫ z in Set.Ioo (-1 : ℝ) 1, max (|z| - s₀) 0 * (1 - z ^ 2) ^ (a - 1)) =
      Q ^ a / a -
        s₀ * (ProbabilityTheory.beta a (1 / 2) *
          TauCeti.regularizedIncompleteBeta a (1 / 2) Q) := by
  have hQ0 : 0 < Q := by rw [hQ]; nlinarith
  have hQ1 : Q < 1 := by rw [hQ]; nlinarith [sq_pos_of_pos hs₀0]
  let h : ℝ → ℝ := fun z ↦ max (|z| - s₀) 0 * (1 - z ^ 2) ^ (a - 1)
  have hInt_base : IntervalIntegrable (fun z : ℝ ↦ (1 - z ^ 2) ^ (a - 1)) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).2
      (TauCeti.integrableOn_Ioo_one_sub_sq_rpow ha)
  have hInt_h : IntervalIntegrable h volume (-1) 1 :=
    (hInt_base.mul_continuousOn (by fun_prop)).congr (fun z _ ↦ mul_comm _ _)
  have h0_mem : (0 : ℝ) ∈ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact ⟨by norm_num, zero_le_one⟩
  have hs₀_mem : s₀ ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact ⟨hs₀0.le, hs₀1.le⟩
  have hInt_neg : IntervalIntegrable h volume (-1) 0 :=
    hInt_h.mono_set (uIcc_subset_uIcc left_mem_uIcc h0_mem)
  have hInt_pos : IntervalIntegrable h volume 0 1 :=
    hInt_h.mono_set (uIcc_subset_uIcc h0_mem right_mem_uIcc)
  have hsym : (∫ z in (-1 : ℝ)..0, h z) = ∫ z in (0 : ℝ)..1, h z := by
    have hcomp := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) h).symm
    have heven : (fun z : ℝ ↦ h (-z)) = h := funext fun z ↦ by simp [h, abs_neg]
    simpa only [neg_zero, heven] using hcomp
  have hsplit_neg_pos : (∫ z in (-1 : ℝ)..1, h z) = 2 * ∫ z in (0 : ℝ)..1, h z := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hInt_neg hInt_pos, hsym]
    ring
  have hzero_0s : (∫ z in (0 : ℝ)..s₀, h z) = 0 := by
    trans (∫ _ in (0 : ℝ)..s₀, (0 : ℝ))
    · refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [uIcc_of_le hs₀0.le] at hz
      simp [h, abs_of_nonneg hz.1, max_eq_right (sub_nonpos.mpr hz.2)]
    · exact intervalIntegral.integral_zero
  have hsplit_01 : (∫ z in (0 : ℝ)..1, h z) =
      ∫ z in s₀..1, (z - s₀) * (1 - z ^ 2) ^ (a - 1) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hInt_pos.mono_set (uIcc_subset_uIcc left_mem_uIcc hs₀_mem))
      (hInt_pos.mono_set (uIcc_subset_uIcc hs₀_mem right_mem_uIcc)), hzero_0s, zero_add]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le hs₀1.le] at hz
    simp [h, abs_of_nonneg (hs₀0.le.trans hz.1), max_eq_left (sub_nonneg.mpr hz.1)]
  have hInt_base_s1 : IntervalIntegrable (fun z : ℝ ↦ (1 - z ^ 2) ^ (a - 1)) volume s₀ 1 :=
    hInt_base.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact ⟨by linarith, hs₀1.le⟩)
      right_mem_uIcc)
  have hInt_z_s1 : IntervalIntegrable (fun z : ℝ ↦ z * (1 - z ^ 2) ^ (a - 1)) volume s₀ 1 :=
    (hInt_base_s1.mul_continuousOn continuousOn_id).congr (fun z _ ↦ mul_comm _ _)
  have hsub_s1 : (∫ z in s₀..1, (z - s₀) * (1 - z ^ 2) ^ (a - 1)) =
      (∫ z in s₀..1, z * (1 - z ^ 2) ^ (a - 1)) -
        s₀ * ∫ z in s₀..1, (1 - z ^ 2) ^ (a - 1) := by
    have hfun : (fun z : ℝ ↦ (z - s₀) * (1 - z ^ 2) ^ (a - 1)) =
        fun z ↦ z * (1 - z ^ 2) ^ (a - 1) - s₀ * (1 - z ^ 2) ^ (a - 1) :=
      funext fun z ↦ by ring
    rw [hfun, intervalIntegral.integral_sub hInt_z_s1 (hInt_base_s1.const_mul s₀),
      intervalIntegral.integral_const_mul]
  have hftc : (∫ z in s₀..1, z * (1 - z ^ 2) ^ (a - 1)) = Q ^ a / (2 * a) := by
    let F : ℝ → ℝ := fun z ↦ -(1 - z ^ 2) ^ a / (2 * a)
    have hcontF : ContinuousOn F (Icc s₀ 1) :=
      (((continuous_const.sub (continuous_pow 2)).rpow_const
        fun _ ↦ Or.inr ha.le).neg.div_const (2 * a)).continuousOn
    have hderivF : ∀ z ∈ Ioo s₀ 1,
        HasDerivWithinAt F (z * (1 - z ^ 2) ^ (a - 1)) (Ioi z) z := by
      intro z hz
      have hpos : 0 < 1 - z ^ 2 := by nlinarith [hs₀0.trans hz.1, hz.2]
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * z) z := by
        simpa using ((hasDerivAt_pow 2 z).const_sub (1 : ℝ)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ a)
          ((-2 * z) * a * (1 - z ^ 2) ^ (a - 1)) z :=
        h1.rpow_const (Or.inl hpos.ne')
      have h3 : HasDerivAt F (-((-2 * z) * a * (1 - z ^ 2) ^ (a - 1)) / (2 * a)) z :=
        h2.neg.div_const (2 * a)
      exact (h3.congr_deriv (by field_simp)).hasDerivWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs₀1.le hcontF hderivF hInt_z_s1]
    have hF1 : F 1 = 0 := by simp [F, Real.zero_rpow ha.ne']
    have hFs₀ : F s₀ = -Q ^ a / (2 * a) := by simp [F, hQ]
    rw [hF1, hFs₀]
    ring
  have hcov : 2 * (∫ z in s₀..1, (1 - z ^ 2) ^ (a - 1)) =
      ProbabilityTheory.beta a (1 / 2) * TauCeti.regularizedIncompleteBeta a (1 / 2) Q := by
    have himg : (fun z : ℝ ↦ 1 - z ^ 2) '' Ioo s₀ 1 = Ioo 0 Q := by
      ext t
      simp only [Set.mem_image, Set.mem_Ioo]
      refine ⟨?_, ?_⟩
      · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
        rw [hQ]
        exact ⟨by nlinarith [hs₀0.trans hz1, hz2], by nlinarith [hs₀0.trans hz1, hz2]⟩
      · rintro ⟨ht0, htQ⟩
        refine ⟨Real.sqrt (1 - t), ⟨?_, (Real.sqrt_lt' zero_lt_one).mpr (by linarith)⟩, ?_⟩
        · rw [← Real.sqrt_sq hs₀0.le]
          exact Real.sqrt_lt_sqrt (sq_nonneg s₀) (by linarith [hQ])
        · rw [Real.sq_sqrt (by linarith)]
          ring
    have hinj : InjOn (fun z : ℝ ↦ 1 - z ^ 2) (Ioo s₀ 1) := by
      intro z₁ hz₁ z₂ hz₂ heq
      exact (sq_eq_sq₀ (hs₀0.trans hz₁.1).le (hs₀0.trans hz₂.1).le).mp (by linarith)
    have hderiv : ∀ z ∈ Ioo s₀ 1,
        HasDerivWithinAt (fun z : ℝ ↦ 1 - z ^ 2) (-2 * z) (Ioo s₀ 1) z := fun z _ ↦
      (((hasDerivAt_pow 2 z).const_sub (1 : ℝ)).congr_deriv (by ring)).hasDerivWithinAt
    have hint_eq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
      (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1))
    rw [himg] at hint_eq
    have hcongr : ∀ z ∈ Ioo s₀ 1,
        |-2 * z| • ((1 - z ^ 2) ^ (a - 1) * (1 - (1 - z ^ 2)) ^ ((1 / 2 : ℝ) - 1)) =
          2 * (1 - z ^ 2) ^ (a - 1) := by
      intro z hz
      have hz0 : 0 < z := hs₀0.trans hz.1
      have hsub : (1 : ℝ) - (1 - z ^ 2) = z ^ 2 := by ring
      have hrpow : (z ^ 2) ^ ((1 / 2 : ℝ) - 1) = z⁻¹ := by
        rw [← Real.rpow_natCast z 2, ← Real.rpow_mul hz0.le]
        norm_num
        exact Real.rpow_neg_one z
      rw [smul_eq_mul, abs_of_neg (by linarith), hsub, hrpow]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul] at hint_eq
    rw [intervalIntegral.integral_of_le hs₀1.le, integral_Ioc_eq_integral_Ioo, ← hint_eq,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hQ0.le,
      TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha (by norm_num) ⟨hQ0.le, hQ1.le⟩]
    have hbeta_ne : ProbabilityTheory.beta a (1 / 2) ≠ 0 := (beta_pos ha (by norm_num)).ne'
    field_simp
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    hsplit_neg_pos, hsplit_01, hsub_s1, hftc]
  linear_combination -s₀ * hcov

/-- Exact separation probability for independent uniformly distributed unit weight `w` and bounded
bias `b ∈ [-k, k]`. -/
theorem prob_fully_random_separates_eq {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    (jointMeasure n k).real
        {p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
          Separates p_wb.1.1 p_wb.2 c r x p} =
      (‖c - x‖ / (2 * k)) *
        (coneParamQ r p δ ^ ((n - 1 : ℝ) / 2) /
            (((n - 1 : ℝ) / 2) * ProbabilityTheory.beta ((n - 1 : ℝ) / 2) (1 / 2)) -
          ((p + r) / (p + r + δ)) *
            TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2)
              (coneParamQ r p δ)) := by
  have hden : 0 < p + r + δ := by linarith
  have hk_pos : 0 < k := (pos_of_norm_sub_eq hr hp hδ hcx hk).2.1
  have hxc_norm : ‖x - c‖ = p + r + δ := by rw [norm_sub_rev, hcx]
  let ω₀ : EuclideanSpace ℝ (Fin n) := ‖x - c‖⁻¹ • (x - c)
  have hω₀ : ‖ω₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hxc_norm,
      inv_mul_cancel₀ hden.ne']
  let s₀ : ℝ := (p + r) / (p + r + δ)
  have hs₀0 : 0 < s₀ := by positivity
  have hs₀1 : s₀ < 1 := (div_lt_one hden).mpr (by linarith)
  have ha : 0 < ((n : ℝ) - 1) / 2 := by
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hn)
    exact div_pos (sub_pos.mpr hn1) two_pos
  rw [prob_fully_random_eq_integral_bias hn hr hp hk_pos]
  have hcongr :
      (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (biasMeasure k).real {b : ℝ | Separates w.1 b c r x p}) =
      fun w ↦ (‖c - x‖ / (2 * k)) * max (|⟪w.1, ω₀⟫_ℝ| - s₀) 0 :=
    funext fun w ↦
      prob_bias_separates_given_weight_eq hr hp hδ hcx hk (mem_sphere_zero_iff_norm.mp w.2)
  rw [hcongr, integral_const_mul,
    integral_comp_inner_uniformSphere hn hω₀ (g := fun z : ℝ ↦ max (|z| - s₀) 0) (by fun_prop),
    integral_Ioo_max_abs_sub_mul_one_sub_sq ha hs₀0 hs₀1 (coneParamQ_def r p δ)]
  have hbeta_ne : ProbabilityTheory.beta (((n : ℝ) - 1) / 2) (1 / 2) ≠ 0 :=
    (beta_pos ha (by norm_num)).ne'
  dsimp [s₀]
  congr 1
  field_simp

/-- Random-variable formulation of the fully random separation probability for any joint pair
`wb` with law `jointMeasure n k`. -/
theorem prob_hasLaw_joint_separates_eq {n : ℕ} (hn : 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ}
    {wb : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ}
    (hwb : HasLaw wb (jointMeasure n k) P)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    P.real {ω : Ω | Separates (wb ω).1.1 (wb ω).2 c r x p} =
      (‖c - x‖ / (2 * k)) *
        (coneParamQ r p δ ^ ((n - 1 : ℝ) / 2) /
            (((n - 1 : ℝ) / 2) * ProbabilityTheory.beta ((n - 1 : ℝ) / 2) (1 / 2)) -
          ((p + r) / (p + r + δ)) *
            TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2)
              (coneParamQ r p δ)) := by
  have hS : MeasurableSet
      {p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
        Separates p_wb.1.1 p_wb.2 c r x p} :=
    measurableSet_separates_prod hr hp
  rw [hwb.measureReal_eq hS, prob_fully_random_separates_eq hn hr hp hδ hcx hk]

/-- Random-variable formulation of the fully random separation probability for independent random
variables `w` with law `weightMeasure n` and `b` with law `biasMeasure k`. -/
theorem prob_hasLaw_indep_separates_eq {n : ℕ} (hn : 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {b : Ω → ℝ} {k : ℝ}
    (hw : HasLaw w (weightMeasure n) P) (hb : HasLaw b (biasMeasure k) P)
    (hindep : ProbabilityTheory.IndepFun w b P)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    P.real {ω : Ω | Separates (w ω).1 (b ω) c r x p} =
      (‖c - x‖ / (2 * k)) *
        (coneParamQ r p δ ^ ((n - 1 : ℝ) / 2) /
            (((n - 1 : ℝ) / 2) * ProbabilityTheory.beta ((n - 1 : ℝ) / 2) (1 / 2)) -
          ((p + r) / (p + r + δ)) *
            TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2)
              (coneParamQ r p δ)) := by
  let _ : IsProbabilityMeasure (weightMeasure n) := isProbabilityMeasure_weightMeasure hn
  let _ : IsProbabilityMeasure P := ⟨by
    rw [← Set.preimage_univ (f := w),
      ← Measure.map_apply_of_aemeasurable hw.aemeasurable MeasurableSet.univ,
      hw.map_eq, measure_univ]⟩
  have hwb_meas : AEMeasurable (fun ω : Ω ↦ (w ω, b ω)) P :=
    hw.aemeasurable.prodMk hb.aemeasurable
  have hwb_map : P.map (fun ω : Ω ↦ (w ω, b ω)) = jointMeasure n k := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hw.aemeasurable hb.aemeasurable).mp
      hindep, hw.map_eq, hb.map_eq, jointMeasure_def]
  exact prob_hasLaw_joint_separates_eq hn ⟨hwb_meas, hwb_map⟩ hr hp hδ hcx hk

/-- Two-sided integral inequality bounding `I_{cos² α}((n - 1)/2, 1/2)` above and below by
multiples of `cos^{n - 1} α / (((n - 1)/2) * B((n - 1)/2, 1/2))` for `α ∈ (0, π / 2)`. -/
theorem regularizedIncompleteBeta_cos_sq_mul_sin_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (Real.cos α ^ 2) *
        Real.sin α ≤
      Real.cos α ^ (n - 1) /
        (((n - 1 : ℝ) / 2) * ProbabilityTheory.beta ((n - 1 : ℝ) / 2) (1 / 2)) ∧
    Real.cos α ^ (n - 1) /
        (((n - 1 : ℝ) / 2) * ProbabilityTheory.beta ((n - 1 : ℝ) / 2) (1 / 2)) ≤
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (Real.cos α ^ 2) := by
  let a : ℝ := ((n : ℝ) - 1) / 2
  have ha : 0 < a := by
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hn)
    exact div_pos (sub_pos.mpr hn1) two_pos
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  let κ : ℝ := Real.cos α ^ 2
  have hκ0 : 0 ≤ κ := sq_nonneg _
  have hκ1 : κ ≤ 1 := Real.cos_sq_le_one α
  have hκ_eq : κ = 1 - Real.sin α ^ 2 := Real.cos_sq' α
  have hInt1 : IntervalIntegrable (fun s : ℝ ↦ s ^ (a - 1)) volume 0 κ :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < a - 1)
  have hInt2 : IntervalIntegrable (fun s : ℝ ↦ s ^ (a - 1) * (1 - s) ^ ((1 / 2 : ℝ) - 1))
      volume 0 κ :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha (by norm_num) ⟨le_rfl, zero_le_one⟩
      ⟨hκ0, hκ1⟩
  have hmono12 : (∫ s in (0 : ℝ)..κ, s ^ (a - 1)) ≤
      ∫ s in (0 : ℝ)..κ, s ^ (a - 1) * (1 - s) ^ ((1 / 2 : ℝ) - 1) := by
    refine intervalIntegral.integral_mono_on hκ0 hInt1 hInt2 fun s hs ↦ ?_
    have h1s_pos : 0 < 1 - s := by
      have : s ≤ 1 - Real.sin α ^ 2 := hκ_eq ▸ hs.2
      nlinarith [sq_pos_of_pos hsin_pos]
    have hrpow_ge : 1 ≤ (1 - s) ^ ((1 / 2 : ℝ) - 1) := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1s_pos.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos h1s_pos _)).mpr
        (Real.rpow_le_one h1s_pos.le (by linarith [hs.1]) (by norm_num))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow_ge (Real.rpow_nonneg hs.1 _)
  have hmono23 : (∫ s in (0 : ℝ)..κ, s ^ (a - 1) * (1 - s) ^ ((1 / 2 : ℝ) - 1)) ≤
      (Real.sin α)⁻¹ * ∫ s in (0 : ℝ)..κ, s ^ (a - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hκ0 hInt2 (hInt1.const_mul _) fun s hs ↦ ?_
    have h1s_ge : Real.sin α ^ 2 ≤ 1 - s := by
      have : s ≤ 1 - Real.sin α ^ 2 := hκ_eq ▸ hs.2
      linarith
    have hrpow_le : (1 - s) ^ ((1 / 2 : ℝ) - 1) ≤ (Real.sin α)⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg (by linarith [sq_pos_of_pos hsin_pos])]
      have hsqrt : Real.sin α ≤ (1 - s) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hsin_pos.le]
        exact Real.sqrt_le_sqrt h1s_ge
      exact inv_anti₀ hsin_pos hsqrt
    rw [mul_comm (Real.sin α)⁻¹]
    exact mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hs.1 _)
  have hint_pow : (∫ s in (0 : ℝ)..κ, s ^ (a - 1)) = Real.cos α ^ (n - 1) / a := by
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < a - 1)), sub_add_cancel,
      Real.zero_rpow ha.ne', sub_zero]
    congr 1
    dsimp [κ, a]
    rw [← Real.rpow_natCast (Real.cos α) 2, ← Real.rpow_mul hcos_pos.le,
      ← Real.rpow_natCast (Real.cos α) (n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    congr 1
    ring
  have hint_beta : (∫ s in (0 : ℝ)..κ, s ^ (a - 1) * (1 - s) ^ ((1 / 2 : ℝ) - 1)) =
      ProbabilityTheory.beta a (1 / 2) * TauCeti.regularizedIncompleteBeta a (1 / 2) κ := by
    rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha (by norm_num) ⟨hκ0, hκ1⟩]
    have hbeta_ne : ProbabilityTheory.beta a (1 / 2) ≠ 0 := (beta_pos ha (by norm_num)).ne'
    field_simp
  rw [hint_pow, hint_beta] at hmono12 hmono23
  have hbeta_pos : 0 < ProbabilityTheory.beta a (1 / 2) := beta_pos ha (by norm_num)
  refine ⟨?_, ?_⟩
  · have h1 : TauCeti.regularizedIncompleteBeta a (1 / 2) κ ≤
        (Real.sin α)⁻¹ * (Real.cos α ^ (n - 1) / a) / ProbabilityTheory.beta a (1 / 2) :=
      (le_div_iff₀' hbeta_pos).mpr hmono23
    calc TauCeti.regularizedIncompleteBeta a (1 / 2) κ * Real.sin α
        ≤ ((Real.sin α)⁻¹ * (Real.cos α ^ (n - 1) / a) / ProbabilityTheory.beta a (1 / 2)) *
            Real.sin α := mul_le_mul_of_nonneg_right h1 hsin_pos.le
      _ = Real.cos α ^ (n - 1) / (a * ProbabilityTheory.beta a (1 / 2)) := by field_simp
  · dsimp [a, κ] at hmono12
    rw [div_mul_eq_div_div, div_le_iff₀ hbeta_pos]
    linarith [hmono12]

/-- Specialization of `regularizedIncompleteBeta_cos_sq_mul_sin_le` to `coneParamQ r p δ`. -/
theorem regularizedIncompleteBeta_coneParamQ_bounds {n : ℕ} (hn : 2 ≤ n)
    {r p δ : ℝ} (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) :
    TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) *
        ((p + r) / (p + r + δ)) ≤
      coneParamQ r p δ ^ ((n - 1 : ℝ) / 2) /
        (((n - 1 : ℝ) / 2) * ProbabilityTheory.beta ((n - 1 : ℝ) / 2) (1 / 2)) ∧
    coneParamQ r p δ ^ ((n - 1 : ℝ) / 2) /
        (((n - 1 : ℝ) / 2) * ProbabilityTheory.beta ((n - 1 : ℝ) / 2) (1 / 2)) ≤
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) := by
  have hden : 0 < p + r + δ := by linarith
  have hs0 : 0 < (p + r) / (p + r + δ) := by positivity
  have hs1 : (p + r) / (p + r + δ) < 1 := (div_lt_one hden).mpr (by linarith)
  set α : ℝ := Real.arcsin ((p + r) / (p + r + δ))
  have hα : α ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arcsin_pos.mpr hs0, Real.arcsin_lt_pi_div_two.mpr hs1⟩
  have hsin : Real.sin α = (p + r) / (p + r + δ) :=
    Real.sin_arcsin (by linarith) hs1.le
  have hcos_sq : Real.cos α ^ 2 = coneParamQ r p δ := cos_sq_arcsin_eq_coneParamQ hr hp hδ
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hcos_pow : Real.cos α ^ (n - 1) = coneParamQ r p δ ^ ((n - 1 : ℝ) / 2) := by
    rw [← hcos_sq, ← Real.rpow_natCast (Real.cos α) 2, ← Real.rpow_mul hcos_pos.le,
      ← Real.rpow_natCast (Real.cos α) (n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    congr 1
    ring
  have hbounds := regularizedIncompleteBeta_cos_sq_mul_sin_le hn hα
  rwa [hsin, hcos_sq, hcos_pow] at hbounds

private lemma fullyRandom_inner_bounds {n : ℕ} (hn : 2 ≤ n)
    {r p δ : ℝ} (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) :
    0 ≤ coneParamQ r p δ ^ ((n - 1 : ℝ) / 2) /
          (((n - 1 : ℝ) / 2) * ProbabilityTheory.beta ((n - 1 : ℝ) / 2) (1 / 2)) -
        ((p + r) / (p + r + δ)) *
          TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) ∧
    coneParamQ r p δ ^ ((n - 1 : ℝ) / 2) /
          (((n - 1 : ℝ) / 2) * ProbabilityTheory.beta ((n - 1 : ℝ) / 2) (1 / 2)) -
        ((p + r) / (p + r + δ)) *
          TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) ≤
      coneParamQ r p δ ^ ((n - 1 : ℝ) / 2) /
        (((n - 1 : ℝ) / 2) * ProbabilityTheory.beta ((n - 1 : ℝ) / 2) (1 / 2)) := by
  obtain ⟨hlow, _⟩ := regularizedIncompleteBeta_coneParamQ_bounds hn hr hp hδ
  have hsub_nn : 0 ≤ ((p + r) / (p + r + δ)) *
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) :=
    mul_nonneg (by positivity) (TauCeti.regularizedIncompleteBeta_nonneg _ _ _)
  have hcomm := mul_comm ((p + r) / (p + r + δ))
    (TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ))
  exact ⟨by linarith, by linarith⟩

/-- The closed-form expression for the fully random separation probability lies in `[0, 1]`. -/
theorem fullyRandomFormula_mem_Icc {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    (‖c - x‖ / (2 * k)) *
        (coneParamQ r p δ ^ ((n - 1 : ℝ) / 2) /
            (((n - 1 : ℝ) / 2) * ProbabilityTheory.beta ((n - 1 : ℝ) / 2) (1 / 2)) -
          ((p + r) / (p + r + δ)) *
            TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2)
              (coneParamQ r p δ)) ∈
      Set.Icc (0 : ℝ) 1 := by
  obtain ⟨_, hk_pos, hcx_le⟩ := pos_of_norm_sub_eq hr hp hδ hcx hk
  obtain ⟨hdiff_nn, hdiff_le⟩ := fullyRandom_inner_bounds hn hr hp hδ
  obtain ⟨_, hhigh⟩ := regularizedIncompleteBeta_coneParamQ_bounds hn hr hp hδ
  have hscale_le : ‖c - x‖ / (2 * k) ≤ 1 := (div_le_one (by positivity)).mpr hcx_le
  refine ⟨mul_nonneg (by positivity) hdiff_nn, ?_⟩
  calc (‖c - x‖ / (2 * k)) * _
      ≤ 1 * _ := mul_le_mul_of_nonneg_right hscale_le hdiff_nn
    _ ≤ _ := (one_mul _).trans_le (hdiff_le.trans (hhigh.trans
          (TauCeti.regularizedIncompleteBeta_le_one _ _ _)))

/-- The joint separation probability lies in `[0, 1]`. -/
theorem prob_fully_random_separates_mem_Icc {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    (jointMeasure n k).real
        {p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
          Separates p_wb.1.1 p_wb.2 c r x p} ∈
      Set.Icc (0 : ℝ) 1 := by
  rw [prob_fully_random_separates_eq hn hr hp hδ hcx hk]
  exact fullyRandomFormula_mem_Icc hn hr hp hδ hcx hk

end FullyRandom

/-! ### 2. Section 6: Comparisons, Asymptotics, and RVFL Tessellations -/

section Discussion

/-- Three-step inequality chain comparing the fully random separation formula with the
random-weight separation probability `I_Q((n - 1)/2, 1/2)`. -/
theorem prob_fully_random_le_chain {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    (‖c - x‖ / (2 * k)) *
        (coneParamQ r p δ ^ ((n - 1 : ℝ) / 2) /
            (((n - 1 : ℝ) / 2) * ProbabilityTheory.beta ((n - 1 : ℝ) / 2) (1 / 2)) -
          ((p + r) / (p + r + δ)) *
            TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2)
              (coneParamQ r p δ)) ≤
      coneParamQ r p δ ^ ((n - 1 : ℝ) / 2) /
          (((n - 1 : ℝ) / 2) * ProbabilityTheory.beta ((n - 1 : ℝ) / 2) (1 / 2)) -
        ((p + r) / (p + r + δ)) *
          TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) ∧
    coneParamQ r p δ ^ ((n - 1 : ℝ) / 2) /
        (((n - 1 : ℝ) / 2) * ProbabilityTheory.beta ((n - 1 : ℝ) / 2) (1 / 2)) -
      ((p + r) / (p + r + δ)) *
        TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) ≤
      coneParamQ r p δ ^ ((n - 1 : ℝ) / 2) /
        (((n - 1 : ℝ) / 2) * ProbabilityTheory.beta ((n - 1 : ℝ) / 2) (1 / 2)) ∧
    coneParamQ r p δ ^ ((n - 1 : ℝ) / 2) /
        (((n - 1 : ℝ) / 2) * ProbabilityTheory.beta ((n - 1 : ℝ) / 2) (1 / 2)) ≤
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) := by
  obtain ⟨_, hk_pos, hcx_le⟩ := pos_of_norm_sub_eq hr hp hδ hcx hk
  obtain ⟨hdiff_nn, hdiff_le⟩ := fullyRandom_inner_bounds hn hr hp hδ
  obtain ⟨_, hhigh⟩ := regularizedIncompleteBeta_coneParamQ_bounds hn hr hp hδ
  have hscale_le : ‖c - x‖ / (2 * k) ≤ 1 := (div_le_one (by positivity)).mpr hcx_le
  exact ⟨(mul_le_mul_of_nonneg_right hscale_le hdiff_nn).trans_eq (one_mul _),
    hdiff_le, hhigh⟩

/-- The fully random separation probability is bounded above by the random-weight separation
probability (with bounded bias `b ∈ Set.Icc (-k) k`). -/
theorem prob_fully_random_le_random_weights {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    (jointMeasure n k).real
        {p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
          Separates p_wb.1.1 p_wb.2 c r x p} ≤
      (weightMeasure n).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          ∃ b ∈ Set.Icc (-k) k, Separates w.1 b c r x p} := by
  obtain ⟨h1, h2, h3⟩ := prob_fully_random_le_chain hn hr hp hδ hcx hk
  rw [prob_fully_random_separates_eq hn hr hp hδ hcx hk,
    prob_exists_bias_mem_Icc_separates_eq hn hr hp hδ hcx hk]
  exact h1.trans (h2.trans h3)

/-- The fully random separation probability is bounded above by the unconstrained-bias
random-weight separation probability. -/
theorem prob_fully_random_le_random_weights_exists {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    (jointMeasure n k).real
        {p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
          Separates p_wb.1.1 p_wb.2 c r x p} ≤
      (weightMeasure n).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          ∃ b : ℝ, Separates w.1 b c r x p} := by
  obtain ⟨h1, h2, h3⟩ := prob_fully_random_le_chain hn hr hp hδ hcx hk
  rw [prob_fully_random_separates_eq hn hr hp hδ hcx hk,
    prob_exists_bias_separates_eq hn hr hp hδ hcx]
  exact h1.trans (h2.trans h3)

/-- For `Q ∈ (0, 1)` and `n ≥ 2`, the leading term
`Q ^ ((n - 1)/2) / (((n - 1)/2) * B((n - 1)/2, 1/2))` is strictly bounded above by
`Γ(n/2) / (((n - 1)/2) * Γ((n - 1)/2) * Γ(1/2)) = Γ(n/2) / (Γ((n + 1)/2) * √π)`. -/
theorem leading_term_lt_gamma_ratio {n : ℕ} (hn : 2 ≤ n) {Q : ℝ}
    (hQ : Q ∈ Set.Ioo (0 : ℝ) 1) :
    Q ^ (((n : ℝ) - 1) / 2) /
        ((((n : ℝ) - 1) / 2) * ProbabilityTheory.beta (((n : ℝ) - 1) / 2) (1 / 2)) <
      Real.Gamma ((n : ℝ) / 2) /
        ((((n : ℝ) - 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) * Real.Gamma (1 / 2)) ∧
    Real.Gamma ((n : ℝ) / 2) /
        ((((n : ℝ) - 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) * Real.Gamma (1 / 2)) =
      Real.Gamma ((n : ℝ) / 2) /
        (Real.Gamma (((n : ℝ) + 1) / 2) * Real.sqrt Real.pi) := by
  let a : ℝ := ((n : ℝ) - 1) / 2
  have ha : 0 < a := by
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hn)
    exact div_pos (sub_pos.mpr hn1) two_pos
  have hQpow : Q ^ a < 1 := Real.rpow_lt_one hQ.1.le hQ.2 ha
  have hdenom_pos : 0 < a * ProbabilityTheory.beta a (1 / 2) :=
    mul_pos ha (beta_pos ha (by norm_num))
  have hbeta_eq : ProbabilityTheory.beta a (1 / 2) =
      Real.Gamma a * Real.Gamma (1 / 2) / Real.Gamma ((n : ℝ) / 2) := by
    rw [ProbabilityTheory.beta]
    congr 2
    dsimp [a]
    ring
  have hG_rec : a * Real.Gamma a = Real.Gamma (((n : ℝ) + 1) / 2) := by
    rw [show ((n : ℝ) + 1) / 2 = a + 1 by dsimp [a]; ring, Real.Gamma_add_one ha.ne']
  have hG_half : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  refine ⟨?_, ?_⟩
  · calc Q ^ a / (a * ProbabilityTheory.beta a (1 / 2))
        < 1 / (a * ProbabilityTheory.beta a (1 / 2)) :=
          div_lt_div_of_pos_right hQpow hdenom_pos
      _ = Real.Gamma ((n : ℝ) / 2) / (a * Real.Gamma a * Real.Gamma (1 / 2)) := by
          rw [hbeta_eq]
          field_simp
  · rw [hG_rec, hG_half]

/-- Two-sided Gautschi bounds on the Gamma ratio for `n ≥ 2`:
`√(2 / (n * π)) ≤ Γ(n / 2) / (Γ((n + 1) / 2) * √π) ≤ √(2 / ((n - 1) * π))`. -/
theorem gamma_ratio_bounds {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (2 / ((n : ℝ) * Real.pi)) ≤
      Real.Gamma ((n : ℝ) / 2) / (Real.Gamma (((n : ℝ) + 1) / 2) * Real.sqrt Real.pi) ∧
    Real.Gamma ((n : ℝ) / 2) / (Real.Gamma (((n : ℝ) + 1) / 2) * Real.sqrt Real.pi) ≤
      Real.sqrt (2 / (((n : ℝ) - 1) * Real.pi)) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlow := Metric.sqrt_sub_half_le_Gamma_add_half_div_Gamma
    (by linarith : (1 / 2 : ℝ) < (n : ℝ) / 2)
  have hhigh := Metric.Gamma_add_half_div_Gamma_le_sqrt
    (by linarith : (0 : ℝ) < (n : ℝ) / 2)
  have hplus : (n : ℝ) / 2 + 1 / 2 = ((n : ℝ) + 1) / 2 := by ring
  have hminus : (n : ℝ) / 2 - 1 / 2 = ((n : ℝ) - 1) / 2 := by ring
  rw [hplus, hminus] at hlow
  rw [hplus] at hhigh
  have hGn_pos : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hGn1_pos : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_m_pos : 0 < Real.sqrt (((n : ℝ) - 1) / 2) := Real.sqrt_pos.mpr (by linarith)
  have hinv_low : 1 / Real.sqrt ((n : ℝ) / 2) ≤
      Real.Gamma ((n : ℝ) / 2) / Real.Gamma (((n : ℝ) + 1) / 2) := by
    simpa [one_div, inv_div] using inv_anti₀ (div_pos hGn1_pos hGn_pos) hhigh
  have hinv_high : Real.Gamma ((n : ℝ) / 2) / Real.Gamma (((n : ℝ) + 1) / 2) ≤
      1 / Real.sqrt (((n : ℝ) - 1) / 2) := by
    simpa [one_div, inv_div] using inv_anti₀ hsqrt_m_pos hlow
  have hrew : Real.Gamma ((n : ℝ) / 2) / (Real.Gamma (((n : ℝ) + 1) / 2) * Real.sqrt Real.pi) =
      (Real.Gamma ((n : ℝ) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)) / Real.sqrt Real.pi := by
    ring
  have hsqrt_eq1 : (1 / Real.sqrt ((n : ℝ) / 2)) / Real.sqrt Real.pi =
      Real.sqrt (2 / ((n : ℝ) * Real.pi)) := by
    rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_div (inv_nonneg.mpr (by linarith))]
    congr 1
    field_simp
  have hsqrt_eq2 : (1 / Real.sqrt (((n : ℝ) - 1) / 2)) / Real.sqrt Real.pi =
      Real.sqrt (2 / (((n : ℝ) - 1) * Real.pi)) := by
    rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_div (inv_nonneg.mpr (by linarith))]
    congr 1
    field_simp
  rw [hrew]
  exact ⟨hsqrt_eq1.symm.trans_le (div_le_div_of_nonneg_right hinv_low hpi_pos.le),
    (div_le_div_of_nonneg_right hinv_high hpi_pos.le).trans_eq hsqrt_eq2⟩

/-- Asymptotic equivalence `Γ(n / 2) / (Γ((n + 1) / 2) * √π) ~ √(2 / (n * π))` as `n → ∞`. -/
theorem gamma_ratio_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ Real.Gamma ((n : ℝ) / 2) / (Real.Gamma (((n : ℝ) + 1) / 2) * Real.sqrt Real.pi))
      (fun n : ℕ ↦ Real.sqrt (2 / ((n : ℝ) * Real.pi))) := by
  let f : ℕ → ℝ := fun n ↦
    Real.Gamma ((n : ℝ) / 2) / (Real.Gamma (((n : ℝ) + 1) / 2) * Real.sqrt Real.pi)
  let g : ℕ → ℝ := fun n ↦ Real.sqrt (2 / ((n : ℝ) * Real.pi))
  have hg_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < g n := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact Real.sqrt_pos.mpr (div_pos two_pos (mul_pos hn_pos Real.pi_pos))
  have hlow : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ f n / g n := by
    filter_upwards [Filter.eventually_ge_atTop 2, hg_pos] with n hn hgn
    exact (one_le_div hgn).mpr (gamma_ratio_bounds hn).1
  have hhigh : ∀ᶠ n : ℕ in Filter.atTop, f n / g n ≤ Real.sqrt (1 / (1 - 1 / (n : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop 2, hg_pos] with n hn hgn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : f n / g n ≤ Real.sqrt (2 / (((n : ℝ) - 1) * Real.pi)) / g n :=
      div_le_div_of_nonneg_right (gamma_ratio_bounds hn).2 hgn.le
    have h2 : Real.sqrt (2 / (((n : ℝ) - 1) * Real.pi)) / g n =
        Real.sqrt (1 / (1 - 1 / (n : ℝ))) := by
      rw [← Real.sqrt_div (div_nonneg zero_le_two (mul_nonneg (by linarith) Real.pi_pos.le))]
      congr 1
      have hn_ne : (n : ℝ) ≠ 0 := by linarith
      field_simp
    exact h1.trans_eq h2
  have hlim : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (1 / (1 - 1 / (n : ℝ))))
      Filter.atTop (𝓝 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub : Filter.Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ 1 / (1 - (1 : ℝ) / (n : ℝ)))
        Filter.atTop (𝓝 (1 / (1 - 0))) :=
      tendsto_const_nhds.div hsub (by norm_num)
    simpa using hdiv.sqrt
  have htend : Filter.Tendsto (fun n : ℕ ↦ f n / g n) Filter.atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hlow hhigh
  exact Asymptotics.isEquivalent_of_tendsto_one htend

/-- Strict Gautschi upper bound on the fully random separation probability: for all `n ≥ 2`,
`(jointMeasure n k).real ... < √(2 / ((n - 1) * π))`. -/
theorem prob_fully_random_separates_lt_gautschi {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    (jointMeasure n k).real
        {p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
          Separates p_wb.1.1 p_wb.2 c r x p} <
      Real.sqrt (2 / (((n : ℝ) - 1) * Real.pi)) := by
  obtain ⟨h1, h2, _⟩ := prob_fully_random_le_chain hn hr hp hδ hcx hk
  have hQ : coneParamQ r p δ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨coneParamQ_pos hr hp hδ, coneParamQ_lt_one hr hp hδ⟩
  obtain ⟨hlt, heq⟩ := leading_term_lt_gamma_ratio hn hQ
  have hgam : Real.Gamma ((n : ℝ) / 2) / (Real.Gamma (((n : ℝ) + 1) / 2) * Real.sqrt Real.pi) ≤
      Real.sqrt (2 / (((n : ℝ) - 1) * Real.pi)) := (gamma_ratio_bounds hn).2
  rw [prob_fully_random_separates_eq hn hr hp hδ hcx hk]
  exact ((h1.trans h2).trans_lt (hlt.trans_eq heq)).trans_le hgam

/-- Non-strict Gautschi upper bound on the fully random separation probability: for all `n ≥ 2`,
`(jointMeasure n k).real ... ≤ √(2 / ((n - 1) * π))`. -/
theorem prob_fully_random_separates_le_gautschi {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    (jointMeasure n k).real
        {p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
          Separates p_wb.1.1 p_wb.2 c r x p} ≤
      Real.sqrt (2 / (((n : ℝ) - 1) * Real.pi)) :=
  (prob_fully_random_separates_lt_gautschi hn hr hp hδ hcx hk).le

/-- Uniform `O(1 / √n)` dimensional decay of the fully random separation probability for arbitrary
sequences `(c, x, r, p, δ, k)` satisfying the standing assumptions for `n ≥ 2`. -/
theorem prob_fully_random_separates_isBigO
    {c x : (n : ℕ) → EuclideanSpace ℝ (Fin n)} {r p δ k : ℕ → ℝ}
    (hr : ∀ n, 2 ≤ n → 0 < r n) (hp : ∀ n, 2 ≤ n → 0 < p n)
    (hδ : ∀ n, 2 ≤ n → 0 < δ n)
    (hcx : ∀ n, 2 ≤ n → ‖c n - x n‖ = p n + r n + δ n)
    (hk : ∀ n, 2 ≤ n → max ‖c n‖ ‖x n‖ ≤ k n) :
    (fun n : ℕ ↦
        (jointMeasure n (k n)).real
          {p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
            Separates p_wb.1.1 p_wb.2 (c n) (r n) (x n) (p n)}) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n) := by
  refine Asymptotics.IsBigO.of_bound (Real.sqrt (4 / Real.pi)) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hprob := prob_fully_random_separates_le_gautschi hn
    (hr n hn) (hp n hn) (hδ n hn) (hcx n hn) (hk n hn)
  have hbound : Real.sqrt (2 / (((n : ℝ) - 1) * Real.pi)) ≤
      Real.sqrt (4 / Real.pi) * (1 / Real.sqrt n) := by
    rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have hm_pos : 0 < ((n : ℝ) - 1) * Real.pi := mul_pos (by linarith) Real.pi_pos
    have hrhs : 4 / Real.pi * (n : ℝ)⁻¹ = 4 / ((n : ℝ) * Real.pi) := by ring
    rw [hrhs, div_le_div_iff₀ hm_pos (mul_pos (by linarith) Real.pi_pos)]
    nlinarith [Real.pi_pos]
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (by positivity)]
  exact hprob.trans hbound

/-- Unrestricted neighborhood version of `tendsto_random_weights_prob_one` at `q → 0`. -/
theorem tendsto_random_weights_prob_one_nhds {n : ℕ} (hn : 2 ≤ n) :
    Filter.Tendsto
      (fun q : ℝ ↦
        TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (1 - q ^ 2))
      (nhds 0) (nhds 1) := by
  have ha : 0 < ((n : ℝ) - 1) / 2 := by
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hn)
    exact div_pos (sub_pos.mpr hn1) two_pos
  have hcont : Continuous
      (fun q : ℝ ↦ TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (1 - q ^ 2)) :=
    (TauCeti.continuous_regularizedIncompleteBeta ha.ne' (1 / 2)).comp
      (continuous_const.sub (continuous_pow 2) : Continuous fun q : ℝ ↦ 1 - q ^ 2)
  have hat0 :
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (1 - (0 : ℝ) ^ 2) = 1 := by
    norm_num
    exact TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le (by norm_num) le_rfl
  have htend := (hcont.continuousAt (x := (0 : ℝ))).tendsto
  rw [hat0] at htend
  exact htend

/-- High-separation limit for random weights: as `q = (p + r) / (p + r + δ) → 0⁺`,
`I_{1 - q²}((n - 1)/2, 1/2) → 1`. -/
theorem tendsto_random_weights_prob_one {n : ℕ} (hn : 2 ≤ n) :
    Filter.Tendsto
      (fun q : ℝ ↦
        TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (1 - q ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  (tendsto_random_weights_prob_one_nhds hn).mono_left nhdsWithin_le_nhds

/-- `ε`-neighborhood formulation of the high-separation limit for random weights. -/
theorem tendsto_random_weights_prob_one_eps {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℝ, q ∈ Set.Ioo 0 η →
      1 - ε < TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (1 - q ^ 2) := by
  have hlim := (Metric.tendsto_nhds.mp (tendsto_random_weights_prob_one_nhds hn)) ε hε
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hlim
  refine ⟨η, hη, fun q hq ↦ ?_⟩
  have hdist : dist
      (TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (1 - q ^ 2)) 1 < ε :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hq.1]; exact hq.2)
  rw [Real.dist_eq, abs_sub_lt_iff] at hdist
  linarith [hdist.2]

/-- Ball-separation `ε`-neighborhood formulation: for any dimension `n ≥ 2`, radii `r, p > 0`, and
`ε > 0`, sufficiently large separation `δ` yields random-weight separation probability `> 1 - ε`. -/
theorem exists_delta_random_weights_prob_gt {n : ℕ} (hn : 2 ≤ n) {r p ε : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (c x : EuclideanSpace ℝ (Fin n)) (δ : ℝ),
      δ₀ ≤ δ → ‖c - x‖ = p + r + δ →
      1 - ε < (weightMeasure n).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          ∃ b : ℝ, Separates w.1 b c r x p} := by
  obtain ⟨η, hη, hq⟩ := tendsto_random_weights_prob_one_eps hn hε
  refine ⟨(p + r) / η, by positivity, fun c x δ hδ_ge hcx ↦ ?_⟩
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_ge
  have hden : 0 < p + r + δ := by linarith
  let q : ℝ := (p + r) / (p + r + δ)
  have hq_lt : q < η := by
    have h1 : p + r ≤ η * δ := (div_le_iff₀' hη).mp hδ_ge
    exact (div_lt_iff₀ hden).mpr (by nlinarith)
  rw [prob_exists_bias_separates_eq hn hr hp hδ_pos hcx, coneParamQ_def]
  exact hq q ⟨by positivity, hq_lt⟩

/-- Comparison chain between the fully random separation probability, the conditional expectation,
`δ / (2 * k)`, and the random-bias separation probabilities. -/
theorem prob_fully_random_le_random_biases_chain {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    (jointMeasure n k).real
        {p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
          Separates p_wb.1.1 p_wb.2 c r x p} ≤
      (‖c - x‖ - p - r) / (2 * k) ∧
    (‖c - x‖ - p - r) / (2 * k) = δ / (2 * k) ∧
    δ / (2 * k) =
      (biasMeasure k).real {b : ℝ | Separates (‖x - c‖⁻¹ • (x - c)) b c r x p} ∧
    (biasMeasure k).real {b : ℝ | Separates (‖x - c‖⁻¹ • (x - c)) b c r x p} ≤
      (biasMeasure k).real
        {b : ℝ | ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Separates w b c r x p} := by
  have hden : 0 < p + r + δ := by linarith
  have hk_pos : 0 < k := (pos_of_norm_sub_eq hr hp hδ hcx hk).2.1
  have hxc_norm : ‖x - c‖ = p + r + δ := by rw [norm_sub_rev, hcx]
  let ω₀ : EuclideanSpace ℝ (Fin n) := ‖x - c‖⁻¹ • (x - c)
  have hω₀ : ‖ω₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hxc_norm,
      inv_mul_cancel₀ hden.ne']
  have hpar : ω₀ ∈ ℝ ∙ (c - x) :=
    Submodule.mem_span_singleton.mpr ⟨-‖x - c‖⁻¹, by
      simp only [ω₀, ← neg_sub c x, norm_neg, smul_neg, neg_smul]⟩
  have hstep2 : (‖c - x‖ - p - r) / (2 * k) = δ / (2 * k) := by rw [hcx]; ring
  have hstep3 : δ / (2 * k) = (biasMeasure k).real {b : ℝ | Separates ω₀ b c r x p} :=
    (prob_hyperplane_separates_eq hr hp hδ hcx hk hω₀ hpar).symm
  have hstep4 :
      (biasMeasure k).real {b : ℝ | Separates ω₀ b c r x p} ≤
        (biasMeasure k).real
          {b : ℝ | ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            Separates w b c r x p} :=
    hstep3 ▸ div_le_prob_exists_separates hr hp hδ hcx hk
  have hstep1 :
      (jointMeasure n k).real
          {p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
            Separates p_wb.1.1 p_wb.2 c r x p} ≤
        (‖c - x‖ - p - r) / (2 * k) := by
    rw [hstep2, prob_fully_random_eq_integral_bias hn hr hp hk_pos]
    let _ : IsProbabilityMeasure (weightMeasure n) := isProbabilityMeasure_weightMeasure hn
    have hcongr :
        (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (biasMeasure k).real {b : ℝ | Separates w.1 b c r x p}) =
        fun w ↦ (‖c - x‖ / (2 * k)) * max (|⟪w.1, ω₀⟫_ℝ| - (p + r) / (p + r + δ)) 0 :=
      funext fun w ↦
        prob_bias_separates_given_weight_eq hr hp hδ hcx hk (mem_sphere_zero_iff_norm.mp w.2)
    have hint_f : Integrable
        (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (biasMeasure k).real {b : ℝ | Separates w.1 b c r x p})
        (weightMeasure n) := by
      rw [hcongr]
      exact (by fun_prop : Continuous fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (‖c - x‖ / (2 * k)) *
          max (|⟪w.1, ω₀⟫_ℝ| - (p + r) / (p + r + δ)) 0).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hle : (∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (biasMeasure k).real {b : ℝ | Separates w.1 b c r x p} ∂(weightMeasure n)) ≤
        ∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (δ / (2 * k)) ∂(weightMeasure n) :=
      integral_mono hint_f (integrable_const (δ / (2 * k))) fun w ↦
        prob_bias_separates_given_weight_le hr hp hδ hcx hk (mem_sphere_zero_iff_norm.mp w.2)
    have hconst : (∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (δ / (2 * k)) ∂(weightMeasure n)) = δ / (2 * k) := by simp [Measure.real]
    exact hle.trans_eq hconst
  exact ⟨hstep1, hstep2, hstep3, hstep4⟩

/-- The fully random separation probability is bounded above by the existential random-bias
separation probability. -/
theorem prob_fully_random_le_random_biases {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    (jointMeasure n k).real
        {p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ |
          Separates p_wb.1.1 p_wb.2 c r x p} ≤
      (biasMeasure k).real
        {b : ℝ | ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Separates w b c r x p} := by
  obtain ⟨h1, h2, h3, h4⟩ := prob_fully_random_le_random_biases_chain hn hr hp hδ hcx hk
  exact h1.trans ((h2.trans h3).trans_le h4)

/-- Any positive constant `c₀ > 0` fails to be `O(1 / √n)` as `n → ∞`. -/
theorem not_isBigO_const_one_div_sqrt {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ¬ ((fun _ : ℕ ↦ c₀) =O[Filter.atTop] (fun n : ℕ ↦ 1 / Real.sqrt n)) := by
  intro hbig
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hbig
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  let M : ℝ := max C 1
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (max (N : ℝ) ((M / c₀) ^ 2))
  have hn_N : N ≤ n := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hn_gt).le
  have hn_sq : (M / c₀) ^ 2 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn_gt
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (sq_nonneg _) hn_sq
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hbound := hN n hn_N
  rw [Real.norm_of_nonneg hc₀.le, Real.norm_of_nonneg (by positivity)] at hbound
  have hdiv_nn : (0 : ℝ) ≤ 1 / Real.sqrt n := by positivity
  have h1 : c₀ ≤ M / Real.sqrt n := hbound.trans (by
    rw [div_eq_mul_one_div M (Real.sqrt n)]
    exact mul_le_mul_of_nonneg_right (le_max_left C 1) hdiv_nn)
  have h1' : Real.sqrt n * c₀ ≤ M := by linarith [(le_div_iff₀ hsqrt_pos).mp h1]
  have h2 : Real.sqrt n ≤ M / c₀ := (le_div_iff₀ hc₀).mpr h1'
  have h3 : (n : ℝ) ≤ (M / c₀) ^ 2 := by
    calc (n : ℝ) = Real.sqrt n ^ 2 := (Real.sq_sqrt hn_pos.le).symm
      _ ≤ (M / c₀) ^ 2 := sq_le_sq' (by linarith) h2
  linarith

/-- In particular, `δ / (2 * k)` is not `O(1 / √n)` when `0 < δ` and `0 < k`. -/
theorem not_isBigO_div_two_mul_one_div_sqrt {δ k : ℝ} (hδ : 0 < δ) (hk : 0 < k) :
    ¬ ((fun _ : ℕ ↦ δ / (2 * k)) =O[Filter.atTop] (fun n : ℕ ↦ 1 / Real.sqrt n)) :=
  not_isBigO_const_one_div_sqrt (by positivity)

/-! ### 3. RVFL Networks and Hyperplane Tessellation Orthant Invariance -/

/-- Hidden-layer feature map `ϱ(x) = {ρ(⟪w_j, x⟫_ℝ + b_j)}_{j=1}^m` of an RVFL network. -/
def rvflFeature {n m : ℕ} (ρ : ℝ → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦ ρ (⟪w j, x⟫_ℝ + b j))

/-- Definitional unfolding of `rvflFeature`. -/
theorem rvflFeature_def {n m : ℕ} (ρ : ℝ → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rvflFeature ρ w b x = WithLp.toLp 2 (fun j ↦ ρ (⟪w j, x⟫_ℝ + b j)) :=
  rfl

/-- Coordinate evaluation of `rvflFeature`. -/
@[simp, grind =]
theorem rvflFeature_apply {n m : ℕ} (ρ : ℝ → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    (rvflFeature ρ w b x) j = ρ (⟪w j, x⟫_ℝ + b j) :=
  rfl

/-- Random Vector Functional Link (RVFL) network `x ↦ ⟪a, rvflFeature ρ w b x⟫_ℝ`. -/
def rvflNetwork {n m : ℕ} (ρ : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin m))
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪a, rvflFeature ρ w b x⟫_ℝ

/-- Definitional unfolding of `rvflNetwork`. -/
theorem rvflNetwork_def {n m : ℕ} (ρ : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin m))
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rvflNetwork ρ a w b x = ⟪a, rvflFeature ρ w b x⟫_ℝ :=
  rfl

/-- Expansion of `rvflNetwork` as the finite sum `∑ j, a j * ρ (⟪w j, x⟫_ℝ + b j)`. -/
theorem rvflNetwork_eq_sum {n m : ℕ} (ρ : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin m))
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rvflNetwork ρ a w b x = ∑ j : Fin m, a j * ρ (⟪w j, x⟫_ℝ + b j) := by
  rw [rvflNetwork_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, rvflFeature_apply, mul_comm]

/-- Equivalence relation expressing that `x` and `y` lie in the same cell of the hyperplane
tessellation induced by the hyperplanes `hyperplane (w j) (c j)`. -/
def sameTessellationCell {n m : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin n))
    (c : Fin m → ℝ) (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ j : Fin m,
    (0 < ⟪w j, x⟫_ℝ - c j ↔ 0 < ⟪w j, y⟫_ℝ - c j) ∧
      (⟪w j, x⟫_ℝ - c j < 0 ↔ ⟪w j, y⟫_ℝ - c j < 0)

/-- Definitional unfolding of `sameTessellationCell`. -/
theorem sameTessellationCell_def {n m : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin n))
    (c : Fin m → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    sameTessellationCell w c x y ↔
      ∀ j : Fin m,
        (0 < ⟪w j, x⟫_ℝ - c j ↔ 0 < ⟪w j, y⟫_ℝ - c j) ∧
          (⟪w j, x⟫_ℝ - c j < 0 ↔ ⟪w j, y⟫_ℝ - c j < 0) :=
  Iff.rfl

/-- Points in the same tessellation cell of `{hyperplane (w j) (-b j)}` map to the same orthant
under `rvflFeature ρ w b` whenever `ρ` is positive on positive inputs and nonpositive on
nonpositive inputs. -/
theorem rvflFeature_same_orthant {n m : ℕ} {ρ : ℝ → ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < ρ t) (hnonpos : ∀ t : ℝ, t ≤ 0 → ρ t ≤ 0)
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hcell : sameTessellationCell w (-b) x y) :
    ∀ j : Fin m,
      (0 < (rvflFeature ρ w b x) j ↔ 0 < (rvflFeature ρ w b y) j) ∧
        ((rvflFeature ρ w b x) j ≤ 0 ↔ (rvflFeature ρ w b y) j ≤ 0) := by
  have hiff : ∀ t : ℝ, 0 < ρ t ↔ 0 < t := fun t ↦
    ⟨fun ht ↦ lt_of_not_ge fun hle ↦ (hnonpos t hle).not_gt ht, hpos t⟩
  intro j
  obtain ⟨hgt, _⟩ := hcell j
  simp only [Pi.neg_apply, sub_neg_eq_add] at hgt
  simp only [rvflFeature_apply, hiff, ← not_lt, hgt, and_self]

/-- Strict sign-pattern invariance of `rvflFeature ρ w b` when `ρ` also vanishes at `0` and is
strictly negative on negative inputs. -/
theorem rvflFeature_same_strict_orthant {n m : ℕ} {ρ : ℝ → ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < ρ t) (hzero : ρ 0 = 0) (hneg : ∀ t : ℝ, t < 0 → ρ t < 0)
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hcell : sameTessellationCell w (-b) x y) :
    ∀ j : Fin m,
      (0 < (rvflFeature ρ w b x) j ↔ 0 < (rvflFeature ρ w b y) j) ∧
        ((rvflFeature ρ w b x) j = 0 ↔ (rvflFeature ρ w b y) j = 0) ∧
        ((rvflFeature ρ w b x) j < 0 ↔ (rvflFeature ρ w b y) j < 0) := by
  have hgt_iff : ∀ t : ℝ, 0 < ρ t ↔ 0 < t := fun t ↦
    ⟨fun ht ↦ lt_of_not_ge fun hle ↦ by
      rcases eq_or_lt_of_le hle with rfl | ht_neg
      · rw [hzero] at ht; exact lt_irrefl 0 ht
      · exact (hneg t ht_neg).not_gt ht, hpos t⟩
  have hlt_iff : ∀ t : ℝ, ρ t < 0 ↔ t < 0 := fun t ↦
    ⟨fun ht ↦ lt_of_not_ge fun hge ↦ by
      rcases eq_or_lt_of_le hge with rfl | ht_pos
      · rw [hzero] at ht; exact lt_irrefl 0 ht
      · exact (hpos t ht_pos).not_gt ht, hneg t⟩
  have heq_iff : ∀ t : ℝ, ρ t = 0 ↔ t = 0 := fun t ↦
    ⟨fun ht ↦ by
      rcases lt_trichotomy t 0 with h1 | rfl | h2
      · exact absurd ht (hneg t h1).ne
      · rfl
      · exact absurd ht (hpos t h2).ne', fun ht ↦ ht ▸ hzero⟩
  intro j
  obtain ⟨hgt, hlt⟩ := hcell j
  simp only [Pi.neg_apply, sub_neg_eq_add] at hgt hlt
  have heq : ⟪w j, x⟫_ℝ + b j = 0 ↔ ⟪w j, y⟫_ℝ + b j = 0 := by
    have htri : ∀ u : ℝ, u = 0 ↔ ¬ (0 < u) ∧ ¬ (u < 0) := fun u ↦
      ⟨fun hu ↦ by subst hu; exact ⟨lt_irrefl 0, lt_irrefl 0⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩
    rw [htri, htri, hgt, hlt]
  simp only [rvflFeature_apply, hgt_iff, heq_iff, hlt_iff, hgt, heq, hlt, and_self]

/-- The Rectified Linear Unit (ReLU) activation function `t ↦ max t 0`. -/
def reluActivation (t : ℝ) : ℝ :=
  max t 0

/-- Definitional unfolding of `reluActivation`. -/
theorem reluActivation_def (t : ℝ) : reluActivation t = max t 0 :=
  rfl

/-- `reluActivation` is strictly positive on strictly positive inputs. -/
theorem reluActivation_pos {t : ℝ} (ht : 0 < t) : 0 < reluActivation t := by
  rw [reluActivation_def, max_eq_left ht.le]
  exact ht

/-- `reluActivation` is nonpositive on nonpositive inputs. -/
theorem reluActivation_nonpos {t : ℝ} (ht : t ≤ 0) : reluActivation t ≤ 0 := by
  rw [reluActivation_def, max_eq_right ht]

/-- Orthant invariance of ReLU RVFL features on hyperplane tessellation cells. -/
theorem rvflFeature_relu_same_orthant {n m : ℕ}
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hcell : sameTessellationCell w (-b) x y) :
    ∀ j : Fin m,
      (0 < (rvflFeature reluActivation w b x) j ↔ 0 < (rvflFeature reluActivation w b y) j) ∧
        ((rvflFeature reluActivation w b x) j ≤ 0 ↔ (rvflFeature reluActivation w b y) j ≤ 0) :=
  rvflFeature_same_orthant (fun _ ↦ reluActivation_pos) (fun _ ↦ reluActivation_nonpos) w b hcell

/-- The hard hyperbolic tangent (`hardtanh`) activation function `t ↦ max (-1) (min t 1)`. -/
def hardtanhActivation (t : ℝ) : ℝ :=
  max (-1) (min t 1)

/-- Definitional unfolding of `hardtanhActivation`. -/
theorem hardtanhActivation_def (t : ℝ) : hardtanhActivation t = max (-1) (min t 1) :=
  rfl

/-- `hardtanhActivation` is strictly positive on strictly positive inputs. -/
theorem hardtanhActivation_pos {t : ℝ} (ht : 0 < t) : 0 < hardtanhActivation t := by
  rw [hardtanhActivation_def]
  exact lt_max_of_lt_right (lt_min ht zero_lt_one)

/-- `hardtanhActivation` is nonpositive on nonpositive inputs. -/
theorem hardtanhActivation_nonpos {t : ℝ} (ht : t ≤ 0) : hardtanhActivation t ≤ 0 := by
  rw [hardtanhActivation_def, min_eq_left (ht.trans zero_le_one)]
  exact max_le (by norm_num) ht

/-- `hardtanhActivation` vanishes at `0`. -/
@[simp]
theorem hardtanhActivation_zero : hardtanhActivation 0 = 0 := by
  norm_num [hardtanhActivation_def]

/-- `hardtanhActivation` is strictly negative on strictly negative inputs. -/
theorem hardtanhActivation_neg {t : ℝ} (ht : t < 0) : hardtanhActivation t < 0 := by
  rw [hardtanhActivation_def, min_eq_left (ht.le.trans zero_le_one)]
  exact max_lt (by norm_num) ht

/-- Orthant invariance of `hardtanh` RVFL features on hyperplane tessellation cells. -/
theorem rvflFeature_hardtanh_same_orthant {n m : ℕ}
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hcell : sameTessellationCell w (-b) x y) :
    ∀ j : Fin m,
      (0 < (rvflFeature hardtanhActivation w b x) j ↔
          0 < (rvflFeature hardtanhActivation w b y) j) ∧
        ((rvflFeature hardtanhActivation w b x) j ≤ 0 ↔
          (rvflFeature hardtanhActivation w b y) j ≤ 0) :=
  rvflFeature_same_orthant (fun _ ↦ hardtanhActivation_pos) (fun _ ↦ hardtanhActivation_nonpos)
    w b hcell

/-- Strict ternary sign-pattern invariance of `hardtanh` RVFL features on tessellation cells. -/
theorem rvflFeature_hardtanh_same_strict_orthant {n m : ℕ}
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hcell : sameTessellationCell w (-b) x y) :
    ∀ j : Fin m,
      (0 < (rvflFeature hardtanhActivation w b x) j ↔
          0 < (rvflFeature hardtanhActivation w b y) j) ∧
        ((rvflFeature hardtanhActivation w b x) j = 0 ↔
          (rvflFeature hardtanhActivation w b y) j = 0) ∧
        ((rvflFeature hardtanhActivation w b x) j < 0 ↔
          (rvflFeature hardtanhActivation w b y) j < 0) :=
  rvflFeature_same_strict_orthant (fun _ ↦ hardtanhActivation_pos) hardtanhActivation_zero
    (fun _ ↦ hardtanhActivation_neg) w b hcell

/-- Counterexample showing that the tessellation for `rvflFeature ρ w b` (with pre-activation
`⟪w j, x⟫_ℝ + b j`) is induced by `hyperplane (w j) (-b j)` rather than `hyperplane (w j) (b j)`. -/
theorem rvflFeature_relu_pos_bias_tessellation_counterexample :
    let w : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 0]
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let x : EuclideanSpace ℝ (Fin 2) := !₂[-2, 0]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    sameTessellationCell w b x y ∧
      (rvflFeature reluActivation w b x) 0 ≤ 0 ∧
      0 < (rvflFeature reluActivation w b y) 0 := by
  intro w b x y
  have hwx : ⟪w 0, x⟫_ℝ = -2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [w, x]
  have hwy : ⟪w 0, y⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [w, y]
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · fin_cases j
    simp only [b]
    rw [hwx, hwy]
    constructor <;> constructor <;> intro h <;> linarith
  · simp [rvflFeature_apply, reluActivation_def, b, hwx]
  · simp [rvflFeature_apply, reluActivation_def, b, hwy]

end Discussion

/-! ### 4. Concrete 3-Dimensional Joint Non-Vacuity Witness -/

section Witness3D

/-- First ball center `(1, 1, 0)` in the 3-dimensional non-vacuity witness. -/
def witnessCenter₁ : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 0]

/-- Second ball center `(4, 1, 0)` in the 3-dimensional non-vacuity witness. -/
def witnessCenter₂ : EuclideanSpace ℝ (Fin 3) := !₂[4, 1, 0]

/-- First ball radius `1` in the 3-dimensional non-vacuity witness. -/
def witnessRadius₁ : ℝ := 1

/-- Second ball radius `1` in the 3-dimensional non-vacuity witness. -/
def witnessRadius₂ : ℝ := 1

/-- Separation gap `δ = 1` in the 3-dimensional non-vacuity witness. -/
def witnessDelta : ℝ := 1

/-- Bias sampling bound `k = 5` in the 3-dimensional non-vacuity witness. -/
def witnessK : ℝ := 5

private lemma norm_fin3_sq (w : EuclideanSpace ℝ (Fin 3)) :
    ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

/-- The 3-dimensional Euclidean ball configuration satisfies all standing assumptions. -/
theorem witness_standing_assumptions :
    2 ≤ (3 : ℕ) ∧ 0 < witnessRadius₁ ∧ 0 < witnessRadius₂ ∧ 0 < witnessDelta ∧
      ‖witnessCenter₁ - witnessCenter₂‖ = witnessRadius₂ + witnessRadius₁ + witnessDelta ∧
      max ‖witnessCenter₁‖ ‖witnessCenter₂‖ ≤ witnessK := by
  have hc1 : ‖witnessCenter₁‖ ≤ 5 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_fin3_sq]
    norm_num [witnessCenter₁]
  have hc2 : ‖witnessCenter₂‖ ≤ 5 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_fin3_sq]
    norm_num [witnessCenter₂]
  have hdiff : ‖witnessCenter₁ - witnessCenter₂‖ = 3 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_fin3_sq]
    norm_num [witnessCenter₁, witnessCenter₂]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, max_le hc1 hc2⟩ <;>
    norm_num [witnessRadius₁, witnessRadius₂, witnessDelta, hdiff]

/-- Explicit separating hyperplane `H[(1, 0, 0); 5 / 2]` in `ℝ^3` for the 3-dimensional witness. -/
theorem witness_separates :
    let w : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let b : ℝ := 5 / 2
    ‖w‖ = 1 ∧ b ∈ Set.Icc (-witnessK) witnessK ∧
      Separates w b witnessCenter₁ witnessRadius₁ witnessCenter₂ witnessRadius₂ := by
  intro w b
  have hw : ‖w‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_fin3_sq]; simp [w]
  have hwc : ⟪w, witnessCenter₁⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [w, witnessCenter₁]
  have hwx : ⟪w, witnessCenter₂⟫_ℝ = 4 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [w, witnessCenter₂]
  refine ⟨hw, ⟨by norm_num [witnessK, b], by norm_num [witnessK, b]⟩, ?_⟩
  rw [separates_iff_mem_Icc_of_norm_eq_one hw
    witness_standing_assumptions.2.1 witness_standing_assumptions.2.2.1]
  exact Or.inl (by norm_num [hwc, hwx, witnessRadius₁, witnessRadius₂, b])

/-- Joint non-vacuity application of the fully random separation theorem and Gautschi bound to
the 3-dimensional witness configuration. -/
theorem witness_prob_fully_random_lt_gautschi :
    (jointMeasure 3 witnessK).real
        {p_wb : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ |
          Separates p_wb.1.1 p_wb.2
            witnessCenter₁ witnessRadius₁ witnessCenter₂ witnessRadius₂} <
      Real.sqrt (2 / (((3 : ℝ) - 1) * Real.pi)) :=
  have h := witness_standing_assumptions
  prob_fully_random_separates_lt_gautschi h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

end Witness3D

end Papers.arxiv_2505_10470
