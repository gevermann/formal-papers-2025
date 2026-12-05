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

public import Papers.arxiv_2505_10470.Setting

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Random Biases: Fixed-Orientation Formula, Counterexample, and Exact Support Envelope

This module formalizes the random-bias analysis of Olov Schavemaker,
*"Separating balls with partly random hyperplanes with a view to partly random neural networks"*
(`arXiv:2505.10470`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2505.10470».prob_hyperplane_separates_eq`,
  `Papers.«arxiv-2505.10470».prob_projHyperplane_separates_eq`,
  `Papers.«arxiv-2505.10470».prob_hasLaw_projHyperplane_separates_eq`,
  `Papers.«arxiv-2505.10470».div_le_prob_exists_separates`: exact separation probability
  `δ / (2 * k)` when the unit weight vector is parallel to `c - x`, and the resulting lower bound
  `δ / (2 * k)` on the existential-weight separation probability.
- `Papers.«arxiv-2505.10470».ceCenter₁`, `Papers.«arxiv-2505.10470».ceCenter₂`,
  `Papers.«arxiv-2505.10470».ce_exists_separates_iff`,
  `Papers.«arxiv-2505.10470».ce_prob_exists_separates`,
  `Papers.«arxiv-2505.10470».ce_prob_exists_separates_ne`: explicit 2-dimensional Euclidean
  counterexample showing that existential-weight separation achieves probability `1 / 3` whereas
  fixing the parallel weight orientation achieves `1 / 8`.
- `Papers.«arxiv-2505.10470».coneSupport`, `Papers.«arxiv-2505.10470».maxSeparatingBias`,
  `Papers.«arxiv-2505.10470».minSeparatingBias`,
  `Papers.«arxiv-2505.10470».exists_unit_separates_iff`,
  `Papers.«arxiv-2505.10470».prob_exists_separates_eq`,
  `Papers.«arxiv-2505.10470».prob_exists_separates_eq_div_iff`: sharp closed-form interval and
  probability characterization for existential-weight ball separation in dimension `n ≥ 2`,
  together with necessary and sufficient midpoint-symmetry conditions for equality with
  `δ / (2 * k)`.

## Source correspondence

Formalized from `sampta2025arxiv.tex`, Section 3
(`\label{sec:random_biases}`, `\label{thm:random_biases}`).

## Formalization notes

In Section 3 (`\label{thm:random_biases}`), the second equality
`P_b{H[ωℝ, ω b] separates} = δ / (2k)` and lower bound `δ / (2k) ≤ P_b{∃ w, H[w; b] separates}`
are valid, whereas the first equality `P_b{∃ w, H[w; b] separates} = P_b{H[ωℝ, ω b] separates}`
fails whenever the two balls are not symmetrically positioned about the origin along `x - c`
(witnessed by `ce_prob_exists_separates_ne` and characterized by
`prob_exists_separates_eq_div_iff`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric ProbabilityTheory Real Set
open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2505_10470

/-! ### 1. Fixed-Orientation Separation Probability and Lower Bound -/

section FixedOrientation

private lemma biasMeasure_real_Icc {k u v : ℝ}
    (hk : 0 < k) (huv : u ≤ v) (hku : -k ≤ u) (hvk : v ≤ k) :
    (biasMeasure k).real (Set.Icc u v) = (v - u) / (2 * k) := by
  rw [Measure.real, biasMeasure_eq_cond_Icc, ProbabilityTheory.cond_apply measurableSet_Icc,
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc hku hvk), Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma biasMeasure_real_Icc_union {k u₁ v₁ u₂ v₂ : ℝ}
    (hk : 0 < k) (h1 : u₁ ≤ v₁) (h2 : u₂ ≤ v₂) (hsep : v₁ ≤ u₂)
    (hku₁ : -k ≤ u₁) (hvk₁ : v₁ ≤ k) (hku₂ : -k ≤ u₂) (hvk₂ : v₂ ≤ k) :
    (biasMeasure k).real (Set.Icc u₁ v₁ ∪ Set.Icc u₂ v₂) =
      ((v₁ - u₁) + (v₂ - u₂)) / (2 * k) := by
  have hsub : Set.Icc u₁ v₁ ∪ Set.Icc u₂ v₂ ⊆ Set.Icc (-k) k :=
    Set.union_subset (Set.Icc_subset_Icc hku₁ hvk₁) (Set.Icc_subset_Icc hku₂ hvk₂)
  have hinter : volume (Set.Icc u₁ v₁ ∩ Set.Icc u₂ v₂) = 0 := by
    rw [← le_zero_iff]
    calc volume (Set.Icc u₁ v₁ ∩ Set.Icc u₂ v₂)
        ≤ volume ({v₁} : Set ℝ) := measure_mono fun y hy ↦ by
          simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff] at hy ⊢
          linarith
      _ = 0 := Real.volume_singleton
  have hunion : volume (Set.Icc u₁ v₁ ∪ Set.Icc u₂ v₂) =
      ENNReal.ofReal (v₁ - u₁) + ENNReal.ofReal (v₂ - u₂) := by
    have h := measure_union_add_inter (μ := volume) (Set.Icc u₁ v₁)
      (measurableSet_Icc : MeasurableSet (Set.Icc u₂ v₂))
    rw [hinter, add_zero, Real.volume_Icc, Real.volume_Icc] at h
    exact h
  rw [Measure.real, biasMeasure_eq_cond_Icc, ProbabilityTheory.cond_apply measurableSet_Icc,
    Set.inter_eq_right.mpr hsub, hunion, ← ENNReal.ofReal_add (by linarith) (by linarith),
    Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma separates_set_eq_Icc_of_mem_span {n : ℕ}
    {c x ω : EuclideanSpace ℝ (Fin n)} {r p δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hω : ‖ω‖ = 1) (hpar : ω ∈ ℝ ∙ (c - x)) :
    ∃ u v : ℝ, v - u = δ ∧ {b : ℝ | Separates ω b c r x p} = Set.Icc u v := by
  have hden : 0 < p + r + δ := by linarith
  rw [Submodule.mem_span_singleton] at hpar
  rcases hpar with ⟨t, rfl⟩
  have hnorm_t : (p + r + δ) * |t| = 1 := by
    have h0 : |t| * (p + r + δ) = 1 := by
      simpa [norm_smul, Real.norm_eq_abs, hcx] using hω
    linarith
  have habs_t : |t| = (p + r + δ)⁻¹ := eq_inv_of_mul_eq_one_right hnorm_t
  have hinner_self : ⟪c - x, x - c⟫_ℝ = -(p + r + δ) ^ 2 := by
    rw [← neg_sub x c, inner_neg_left, real_inner_self_eq_norm_sq, norm_sub_rev, hcx]
  rcases abs_eq (inv_nonneg.mpr hden.le) |>.mp habs_t with rfl | rfl
  · have hinner : ⟪(p + r + δ)⁻¹ • (c - x), x - c⟫_ℝ = -(p + r + δ) := by
      rw [real_inner_smul_left, hinner_self]
      field_simp
    have hlt : ⟪(p + r + δ)⁻¹ • (c - x), x⟫_ℝ < ⟪(p + r + δ)⁻¹ • (c - x), c⟫_ℝ := by
      rw [inner_sub_right] at hinner
      linarith
    refine ⟨⟪(p + r + δ)⁻¹ • (c - x), x⟫_ℝ + p,
      ⟪(p + r + δ)⁻¹ • (c - x), c⟫_ℝ - r, ?_, ?_⟩
    · rw [inner_sub_right] at hinner
      linarith
    · ext b
      exact separates_iff_mem_Icc_of_gt hω hr hp hlt
  · have hinner : ⟪-(p + r + δ)⁻¹ • (c - x), x - c⟫_ℝ = p + r + δ := by
      rw [real_inner_smul_left, hinner_self]
      field_simp
    have hlt : ⟪-(p + r + δ)⁻¹ • (c - x), c⟫_ℝ < ⟪-(p + r + δ)⁻¹ • (c - x), x⟫_ℝ := by
      rw [inner_sub_right] at hinner
      linarith
    refine ⟨⟪-(p + r + δ)⁻¹ • (c - x), c⟫_ℝ + r,
      ⟪-(p + r + δ)⁻¹ • (c - x), x⟫_ℝ - p, ?_, ?_⟩
    · rw [inner_sub_right] at hinner
      linarith
    · ext b
      exact separates_iff_mem_Icc_of_lt hω hr hp hlt

/-- When the unit normal `ω` is parallel to `c - x`, the uniform bias probability of separating
`Metric.ball c r` and `Metric.ball x p` equals `δ / (2 * k)`. -/
theorem prob_hyperplane_separates_eq {n : ℕ} {c x ω : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) (hω : ‖ω‖ = 1) (hpar : ω ∈ ℝ ∙ (c - x)) :
    (biasMeasure k).real {b : ℝ | Separates ω b c r x p} = δ / (2 * k) := by
  obtain ⟨u, v, hvu, hset⟩ := separates_set_eq_Icc_of_mem_span hr hp hδ hcx hω hpar
  have huv : u ≤ v := by linarith
  have hu_sep : Separates ω u c r x p := by
    have hu : u ∈ {b : ℝ | Separates ω b c r x p} := by
      rw [hset]
      exact Set.left_mem_Icc.mpr huv
    exact hu
  have hv_sep : Separates ω v c r x p := by
    have hv : v ∈ {b : ℝ | Separates ω b c r x p} := by
      rw [hset]
      exact Set.right_mem_Icc.mpr huv
    exact hv
  have hu_mem : u ∈ Set.Icc (-k) k := mem_Icc_of_separates hω hr hp hk hu_sep
  have hv_mem : v ∈ Set.Icc (-k) k := mem_Icc_of_separates hω hr hp hk hv_sep
  have hk_pos : 0 < k := (pos_of_norm_sub_eq hr hp hδ hcx hk).2.1
  rw [hset, biasMeasure_real_Icc hk_pos huv hu_mem.1 hv_mem.2, hvu]

/-- Projective hyperplane formulation of `prob_hyperplane_separates_eq` for `H[ωℝ, b • ω]`. -/
theorem prob_projHyperplane_separates_eq {n : ℕ} {c x ω : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) (hω : ‖ω‖ = 1) (hpar : ω ∈ ℝ ∙ (c - x))
    (hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)) :
    (biasMeasure k).real
        {b : ℝ | ProjSeparates (Projectivization.mk ℝ ω hω0) (b • ω) c r x p} =
      δ / (2 * k) := by
  have hω_sq : ‖ω‖ ^ 2 = 1 := by rw [hω, one_pow]
  have hset :
      {b : ℝ | ProjSeparates (Projectivization.mk ℝ ω hω0) (b • ω) c r x p} =
        {b : ℝ | Separates ω b c r x p} := by
    ext b
    simp [projSeparates_mk_iff hω0, real_inner_smul_right, hω_sq]
  rw [hset]
  exact prob_hyperplane_separates_eq hr hp hδ hcx hk hω hpar

/-- Random-variable formulation of `prob_projHyperplane_separates_eq` for any bias random
variable `b` with law `biasMeasure k`. -/
theorem prob_hasLaw_projHyperplane_separates_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {b : Ω → ℝ} {n : ℕ} {c x ω : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) (hω : ‖ω‖ = 1) (hpar : ω ∈ ℝ ∙ (c - x))
    (hb : HasLaw b (biasMeasure k) P)
    (hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)) :
    P.real {s : Ω | ProjSeparates (Projectivization.mk ℝ ω hω0) (b s • ω) c r x p} =
      δ / (2 * k) := by
  obtain ⟨u, v, _, hset⟩ := separates_set_eq_Icc_of_mem_span hr hp hδ hcx hω hpar
  set S : Set ℝ := {y : ℝ | Separates ω y c r x p}
  have hS_meas : MeasurableSet S := by rw [hset]; exact measurableSet_Icc
  have hω_sq : ‖ω‖ ^ 2 = 1 := by rw [hω, one_pow]
  have hpre :
      {s : Ω | ProjSeparates (Projectivization.mk ℝ ω hω0) (b s • ω) c r x p} = b ⁻¹' S := by
    ext s
    simp [S, projSeparates_mk_iff hω0, real_inner_smul_right, hω_sq]
  rw [hpre, Measure.real, ← Measure.map_apply_of_aemeasurable hb.aemeasurable hS_meas,
    hb.map_eq, ← Measure.real]
  exact prob_hyperplane_separates_eq hr hp hδ hcx hk hω hpar

/-- Uniform-density formulation of `prob_projHyperplane_separates_eq` for any bias random
variable `b` uniformly distributed on `Set.Icc (-k) k`. -/
theorem prob_isUniform_projHyperplane_separates_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {b : Ω → ℝ} {n : ℕ} {c x ω : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) (hω : ‖ω‖ = 1) (hpar : ω ∈ ℝ ∙ (c - x))
    (hb : pdf.IsUniform b (Set.Icc (-k) k) P)
    (hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)) :
    P.real {s : Ω | ProjSeparates (Projectivization.mk ℝ ω hω0) (b s • ω) c r x p} =
      δ / (2 * k) := by
  rw [pdf.IsUniform, ← biasMeasure_eq_cond_Icc] at hb
  exact prob_hasLaw_projHyperplane_separates_eq hr hp hδ hcx hk hω hpar hb hω0

/-- The parallel weight vector `‖c - x‖⁻¹ • (c - x)` yields the universal lower bound
`δ / (2 * k)` on the existential-weight separation probability. -/
theorem div_le_prob_exists_separates {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    δ / (2 * k) ≤
      (biasMeasure k).real
        {b : ℝ | ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Separates w b c r x p} := by
  have hden : 0 < p + r + δ := by linarith
  set ω : EuclideanSpace ℝ (Fin n) := (p + r + δ)⁻¹ • (c - x)
  have hω : ‖ω‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden.le), hcx, inv_mul_cancel₀ hden.ne']
  have hpar : ω ∈ ℝ ∙ (c - x) := Submodule.mem_span_singleton.mpr ⟨(p + r + δ)⁻¹, rfl⟩
  have hω_mem : ω ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, hω]
  have hsub :
      {b : ℝ | Separates ω b c r x p} ⊆
        {b : ℝ | ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Separates w b c r x p} :=
    fun b hb ↦ ⟨ω, hω_mem, hb⟩
  have hk_pos : 0 < k := (pos_of_norm_sub_eq hr hp hδ hcx hk).2.1
  have hprob : IsProbabilityMeasure (biasMeasure k) := isProbabilityMeasure_biasMeasure hk_pos
  calc δ / (2 * k)
      = (biasMeasure k).real {b : ℝ | Separates ω b c r x p} :=
        (prob_hyperplane_separates_eq hr hp hδ hcx hk hω hpar).symm
    _ ≤ (biasMeasure k).real
          {b : ℝ | ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            Separates w b c r x p} :=
        measureReal_mono hsub

end FixedOrientation

/-! ### 2. Two-Dimensional Counterexample to the Existential Equality -/

section Counterexample

/-- First ball center `(1, 0)` in the 2-dimensional counterexample. -/
def ceCenter₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

/-- Second ball center `(4, 0)` in the 2-dimensional counterexample. -/
def ceCenter₂ : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]

/-- First ball radius `1` in the 2-dimensional counterexample. -/
def ceRadius₁ : ℝ := 1

/-- Second ball radius `1` in the 2-dimensional counterexample. -/
def ceRadius₂ : ℝ := 1

/-- Separation gap `δ = 1` in the 2-dimensional counterexample. -/
def ceDelta : ℝ := 1

/-- Bias sampling bound `k = 4` in the 2-dimensional counterexample. -/
def ceK : ℝ := 4

private lemma norm_fin2_sq (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_fin2_eq_one_iff (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ = 1 ↔ w 0 ^ 2 + w 1 ^ 2 = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg w) zero_le_one, one_pow, norm_fin2_sq]

private lemma inner_ceCenter₁ (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪w, ceCenter₁⟫_ℝ = w 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [ceCenter₁]

private lemma inner_ceCenter₂ (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪w, ceCenter₂⟫_ℝ = 4 * w 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [ceCenter₂]

/-- The 2-dimensional counterexample configuration satisfies all standing assumptions. -/
theorem ce_standing_assumptions :
    2 ≤ (2 : ℕ) ∧ 0 < ceRadius₁ ∧ 0 < ceRadius₂ ∧ 0 < ceDelta ∧
      ‖ceCenter₁ - ceCenter₂‖ = ceRadius₂ + ceRadius₁ + ceDelta ∧
      max ‖ceCenter₁‖ ‖ceCenter₂‖ ≤ ceK := by
  have hc1 : ‖ceCenter₁‖ = 1 := by
    rw [norm_fin2_eq_one_iff]
    simp [ceCenter₁]
  have hc2 : ‖ceCenter₂‖ = 4 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_fin2_sq]
    simp [ceCenter₂]
  have hdiff : ‖ceCenter₁ - ceCenter₂‖ = 3 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_fin2_sq]
    simp [ceCenter₁, ceCenter₂]
    norm_num
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ceRadius₁, ceRadius₂, ceDelta, ceK, hc1, hc2, hdiff]

private lemma ce_exists_separates_pos {b : ℝ} (hb : b ∈ Set.Icc (5 / 3 : ℝ) 3) :
    ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Separates w b ceCenter₁ ceRadius₁ ceCenter₂ ceRadius₂ := by
  rcases hb with ⟨hb1, hb2⟩
  set w₀ : ℝ := min (b - 1) 1
  have hw₀_ge : (2 / 3 : ℝ) ≤ w₀ := le_min (by linarith) (by norm_num)
  have hw₀_le : w₀ ≤ 1 := min_le_right _ _
  have hsq_nonneg : 0 ≤ 1 - w₀ ^ 2 := by nlinarith
  set w : EuclideanSpace ℝ (Fin 2) := !₂[w₀, Real.sqrt (1 - w₀ ^ 2)]
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_fin2_eq_one_iff]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sq_sqrt hsq_nonneg]
    ring
  have hw_sphere : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, hw_norm]
  have hw_low : ⟪w, ceCenter₁⟫_ℝ + ceRadius₁ ≤ b := by
    rw [inner_ceCenter₁]
    have hw₀_b : w₀ ≤ b - 1 := min_le_left _ _
    simp only [w, ceRadius₁, Matrix.cons_val_zero]
    linarith
  have hw_high : b ≤ ⟪w, ceCenter₂⟫_ℝ - ceRadius₂ := by
    rw [inner_ceCenter₂]
    simp only [w, ceRadius₂, Matrix.cons_val_zero]
    rcases le_total (b - 1) 1 with h | h
    · have hw₀_eq : w₀ = b - 1 := min_eq_left h
      linarith
    · have hw₀_eq : w₀ = 1 := min_eq_right h
      linarith
  refine ⟨w, hw_sphere, ?_⟩
  rw [separates_iff_mem_Icc_of_norm_eq_one hw_norm
    ce_standing_assumptions.2.1 ce_standing_assumptions.2.2.1]
  exact Or.inl ⟨hw_low, hw_high⟩

/-- Exact characterization of all biases `b` admitting a separating unit weight in the
2-dimensional counterexample: `b ∈ [-3, -5 / 3] ∪ [5 / 3, 3]`. -/
theorem ce_exists_separates_iff (b : ℝ) :
    (∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Separates w b ceCenter₁ ceRadius₁ ceCenter₂ ceRadius₂) ↔
      b ∈ Set.Icc (-3 : ℝ) (-5 / 3) ∪ Set.Icc (5 / 3) 3 := by
  constructor
  · rintro ⟨w, hw_mem, hsep⟩
    rw [Metric.mem_sphere, dist_zero_right] at hw_mem
    have hw_sq : w 0 ^ 2 + w 1 ^ 2 = 1 := (norm_fin2_eq_one_iff w).mp hw_mem
    have hw0_abs : w 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w 1)]
    have hw0_lo : -1 ≤ w 0 := by nlinarith
    have hw0_hi : w 0 ≤ 1 := by nlinarith
    rw [separates_iff_mem_Icc_of_norm_eq_one hw_mem
      ce_standing_assumptions.2.1 ce_standing_assumptions.2.2.1,
      inner_ceCenter₁, inner_ceCenter₂] at hsep
    rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      simp only [ceRadius₁, ceRadius₂, Set.mem_Icc] at h1 h2 ⊢
      constructor <;> linarith
    · left
      simp only [ceRadius₁, ceRadius₂, Set.mem_Icc] at h1 h2 ⊢
      constructor <;> linarith
  · rintro (hb | hb)
    · have hneg : -b ∈ Set.Icc (5 / 3 : ℝ) 3 := by
        simp only [Set.mem_Icc] at hb ⊢
        constructor <;> linarith
      obtain ⟨w, hw_mem, hsep⟩ := ce_exists_separates_pos hneg
      have hsep_neg :
          Separates (-w) (- -b) ceCenter₁ ceRadius₁ ceCenter₂ ceRadius₂ :=
        (separates_neg_neg w (-b) ceCenter₁ ceRadius₁ ceCenter₂ ceRadius₂).mpr hsep
      rw [neg_neg] at hsep_neg
      refine ⟨-w, ?_, hsep_neg⟩
      simpa [Metric.mem_sphere, dist_zero_right] using hw_mem
    · exact ce_exists_separates_pos hb

/-- In the 2-dimensional counterexample, the existential-weight separation probability is
`1 / 3`. -/
theorem ce_prob_exists_separates :
    (biasMeasure ceK).real
        {b : ℝ | ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Separates w b ceCenter₁ ceRadius₁ ceCenter₂ ceRadius₂} = 1 / 3 := by
  have hset :
      {b : ℝ | ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Separates w b ceCenter₁ ceRadius₁ ceCenter₂ ceRadius₂} =
        Set.Icc (-3 : ℝ) (-5 / 3) ∪ Set.Icc (5 / 3) 3 := by
    ext b
    exact ce_exists_separates_iff b
  rw [hset, biasMeasure_real_Icc_union (by norm_num [ceK]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [ceK]) (by norm_num [ceK]) (by norm_num [ceK]) (by norm_num [ceK])]
  norm_num [ceK]

/-- For any unit vector `ω` parallel to `ceCenter₁ - ceCenter₂`, the fixed-orientation projective
hyperplane separates `ceCenter₁` and `ceCenter₂` with bias probability `1 / 8`. -/
theorem ce_prob_projHyperplane_separates {ω : EuclideanSpace ℝ (Fin 2)}
    (hω : ‖ω‖ = 1) (hpar : ω ∈ ℝ ∙ (ceCenter₁ - ceCenter₂))
    (hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)) :
    (biasMeasure ceK).real
        {b : ℝ | ProjSeparates (Projectivization.mk ℝ ω hω0) (b • ω)
          ceCenter₁ ceRadius₁ ceCenter₂ ceRadius₂} = 1 / 8 := by
  have h := ce_standing_assumptions
  rw [prob_projHyperplane_separates_eq h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
    hω hpar hω0]
  norm_num [ceDelta, ceK]

/-- Counterexample showing that existential-weight separation probability (`1 / 3`) differs from
the parallel fixed-orientation projective hyperplane separation probability (`1 / 8`). -/
theorem ce_prob_exists_separates_ne {ω : EuclideanSpace ℝ (Fin 2)}
    (hω : ‖ω‖ = 1) (hpar : ω ∈ ℝ ∙ (ceCenter₁ - ceCenter₂))
    (hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)) :
    (biasMeasure ceK).real
        {b : ℝ | ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Separates w b ceCenter₁ ceRadius₁ ceCenter₂ ceRadius₂} ≠
      (biasMeasure ceK).real
        {b : ℝ | ProjSeparates (Projectivization.mk ℝ ω hω0) (b • ω)
          ceCenter₁ ceRadius₁ ceCenter₂ ceRadius₂} := by
  rw [ce_prob_exists_separates, ce_prob_projHyperplane_separates hω hpar hω0]
  norm_num

/-- Strict inequality showing that the parallel fixed-orientation separation probability (`1 / 8`)
is strictly smaller than the existential-weight separation probability (`1 / 3`). -/
theorem ce_prob_projHyperplane_separates_lt {ω : EuclideanSpace ℝ (Fin 2)}
    (hω : ‖ω‖ = 1) (hpar : ω ∈ ℝ ∙ (ceCenter₁ - ceCenter₂))
    (hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)) :
    (biasMeasure ceK).real
        {b : ℝ | ProjSeparates (Projectivization.mk ℝ ω hω0) (b • ω)
          ceCenter₁ ceRadius₁ ceCenter₂ ceRadius₂} <
      (biasMeasure ceK).real
        {b : ℝ | ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Separates w b ceCenter₁ ceRadius₁ ceCenter₂ ceRadius₂} := by
  rw [ce_prob_exists_separates, ce_prob_projHyperplane_separates hω hpar hω0]
  norm_num

end Counterexample

/-! ### 3. Sharp Closed-Form Characterization and Equality Criterion -/

section SharpCharacterization

/-- Maximum of `⟪w, z⟫_ℝ` over all unit vectors `w` satisfying `⟪w, d⟫_ℝ ≥ ‖d‖ - δ`. -/
def coneSupport {n : ℕ} (z d : EuclideanSpace ℝ (Fin n)) (δ : ℝ) : ℝ :=
  let ω := ‖d‖⁻¹ • d
  let zPar := ⟪z, ω⟫_ℝ
  let zPerp := z - zPar • ω
  let s := (‖d‖ - δ) / ‖d‖
  let c := Real.sqrt (1 - s ^ 2)
  if ‖zPerp‖ * s ≤ zPar * c then ‖z‖ else zPar * s + ‖zPerp‖ * c

/-- Definitional unfolding of `coneSupport`. -/
theorem coneSupport_def {n : ℕ} (z d : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    coneSupport z d δ =
      let ω := ‖d‖⁻¹ • d
      let zPar := ⟪z, ω⟫_ℝ
      let zPerp := z - zPar • ω
      let s := (‖d‖ - δ) / ‖d‖
      let c := Real.sqrt (1 - s ^ 2)
      if ‖zPerp‖ * s ≤ zPar * c then ‖z‖ else zPar * s + ‖zPerp‖ * c :=
  rfl

/-- Sharp upper bound on positively oriented separating biases `b` for `B[c, r]` and `B[x, p]`. -/
def maxSeparatingBias {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) (p δ : ℝ) : ℝ :=
  coneSupport x (x - c) δ - p

/-- Definitional unfolding of `maxSeparatingBias`. -/
theorem maxSeparatingBias_def {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) (p δ : ℝ) :
    maxSeparatingBias c x p δ = coneSupport x (x - c) δ - p :=
  rfl

/-- Sharp lower bound on positively oriented separating biases `b` for `B[c, r]` and `B[x, p]`. -/
def minSeparatingBias {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) (r δ : ℝ) : ℝ :=
  r - coneSupport (-c) (x - c) δ

/-- Definitional unfolding of `minSeparatingBias`. -/
theorem minSeparatingBias_def {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) (r δ : ℝ) :
    minSeparatingBias c x r δ = r - coneSupport (-c) (x - c) δ :=
  rfl

private lemma norm_unitDir {n : ℕ} {d : EuclideanSpace ℝ (Fin n)} (hd : 0 < ‖d‖) :
    ‖‖d‖⁻¹ • d‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_cancel₀ hd.ne']

private lemma inner_perp_unitDir {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    {ω : EuclideanSpace ℝ (Fin n)} (hω : ‖ω‖ = 1) :
    ⟪z - ⟪z, ω⟫_ℝ • ω, ω⟫_ℝ = 0 := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hω, one_pow, mul_one,
    sub_self]

private lemma norm_sq_add_smul_unitDir {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    {ω : EuclideanSpace ℝ (Fin n)} (hω : ‖ω‖ = 1) (t : ℝ) :
    ‖z + t • ω‖ ^ 2 = (⟪z, ω⟫_ℝ + t) ^ 2 + ‖z - ⟪z, ω⟫_ℝ • ω‖ ^ 2 := by
  set zPerp : EuclideanSpace ℝ (Fin n) := z - ⟪z, ω⟫_ℝ • ω
  have hdecomp : z + t • ω = (⟪z, ω⟫_ℝ + t) • ω + zPerp := by
    simp only [zPerp]
    module
  have hωzPerp : ⟪ω, zPerp⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_perp_unitDir z hω
  have horth : ⟪(⟪z, ω⟫_ℝ + t) • ω, zPerp⟫_ℝ = 0 := by
    rw [real_inner_smul_left (x := ω) (y := zPerp) (⟪z, ω⟫_ℝ + t), hωzPerp, mul_zero]
  rw [hdecomp, norm_add_pow_two_real, horth, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hω]
  ring

private lemma cone_trig_params {normD δ : ℝ} (hd : 0 < normD) (hδ0 : 0 < δ) (hδd : δ ≤ normD) :
    0 ≤ (normD - δ) / normD ∧ (normD - δ) / normD < 1 ∧
      0 < Real.sqrt (1 - ((normD - δ) / normD) ^ 2) ∧
      ((normD - δ) / normD) ^ 2 + Real.sqrt (1 - ((normD - δ) / normD) ^ 2) ^ 2 = 1 := by
  set s : ℝ := (normD - δ) / normD
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hδd) hd.le
  have hs1 : s < 1 := (div_lt_one hd).mpr (by linarith)
  have hsq : 0 < 1 - s ^ 2 := by nlinarith
  have hc : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr hsq
  refine ⟨hs0, hs1, hc, ?_⟩
  rw [Real.sq_sqrt hsq.le]
  ring

private lemma inner_le_coneSupport {n : ℕ} {w z d : EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    (hd : 0 < ‖d‖) (hδ0 : 0 < δ) (hδd : δ ≤ ‖d‖) (hw : ‖w‖ = 1)
    (hwd : ‖d‖ - δ ≤ ⟪w, d⟫_ℝ) :
    ⟪w, z⟫_ℝ ≤ coneSupport z d δ := by
  rw [coneSupport_def]
  dsimp only
  set ω : EuclideanSpace ℝ (Fin n) := ‖d‖⁻¹ • d
  set zPar : ℝ := ⟪z, ω⟫_ℝ
  set zPerp : EuclideanSpace ℝ (Fin n) := z - zPar • ω
  set s : ℝ := (‖d‖ - δ) / ‖d‖
  set c : ℝ := Real.sqrt (1 - s ^ 2)
  have hω : ‖ω‖ = 1 := norm_unitDir hd
  obtain ⟨_, _, hc_pos, hsc⟩ : 0 ≤ s ∧ s < 1 ∧ 0 < c ∧ s ^ 2 + c ^ 2 = 1 :=
    cone_trig_params hd hδ0 hδd
  have hs_le : s ≤ ⟪w, ω⟫_ℝ := by
    rw [real_inner_smul_right, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hwd hd.le
  split_ifs with hcond
  · exact (real_inner_le_norm w z).trans (by rw [hw, one_mul])
  · have hcond' : zPar * c < ‖zPerp‖ * s := not_le.mp hcond
    set t : ℝ := (‖zPerp‖ * s - zPar * c) / c
    have ht_pos : 0 < t := div_pos (sub_pos.mpr hcond') hc_pos
    have hzPar_t : zPar + t = (‖zPerp‖ * s) / c := by
      dsimp [t]
      field_simp
      ring
    have hnorm_sq : ‖z + t • ω‖ ^ 2 = (‖zPerp‖ / c) ^ 2 := by
      rw [norm_sq_add_smul_unitDir z hω t, hzPar_t]
      field_simp
      linear_combination ‖zPerp‖ ^ 2 * hsc
    have hnorm_eq : ‖z + t • ω‖ = ‖zPerp‖ / c :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq
    have hinner_decomp : ⟪w, z⟫_ℝ = ⟪w, z + t • ω⟫_ℝ - t * ⟪w, ω⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right]
      ring
    have h1 : ⟪w, z + t • ω⟫_ℝ ≤ ‖zPerp‖ / c :=
      (real_inner_le_norm w (z + t • ω)).trans (by rw [hw, one_mul, hnorm_eq])
    have h2 : t * s ≤ t * ⟪w, ω⟫_ℝ := mul_le_mul_of_nonneg_left hs_le ht_pos.le
    have h3 : ‖zPerp‖ / c - t * s = zPar * s + ‖zPerp‖ * c := by
      dsimp [t]
      field_simp
      linear_combination -‖zPerp‖ * hsc
    linarith

private lemma exists_angle_inner_eq_coneSupport {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    {d : EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    (hd : 0 < ‖d‖) (hδ0 : 0 < δ) (hδd : δ ≤ ‖d‖) :
    ∃ θ ∈ Set.Icc 0 (Real.arccos ((‖d‖ - δ) / ‖d‖)),
      Real.cos θ * ⟪z, ‖d‖⁻¹ • d⟫_ℝ +
        Real.sin θ * ‖z - ⟪z, ‖d‖⁻¹ • d⟫_ℝ • (‖d‖⁻¹ • d)‖ = coneSupport z d δ := by
  rw [coneSupport_def]
  dsimp only
  set ω : EuclideanSpace ℝ (Fin n) := ‖d‖⁻¹ • d
  set zPar : ℝ := ⟪z, ω⟫_ℝ
  set zPerp : EuclideanSpace ℝ (Fin n) := z - zPar • ω
  set h : ℝ := ‖zPerp‖
  set s : ℝ := (‖d‖ - δ) / ‖d‖
  set c : ℝ := Real.sqrt (1 - s ^ 2)
  set θ₀ : ℝ := Real.arccos s
  have hω : ‖ω‖ = 1 := norm_unitDir hd
  obtain ⟨hs_nonneg, hs_lt, hc_pos, hsc⟩ : 0 ≤ s ∧ s < 1 ∧ 0 < c ∧ s ^ 2 + c ^ 2 = 1 :=
    cone_trig_params hd hδ0 hδd
  have hθ₀_pos : 0 < θ₀ := Real.arccos_pos.mpr hs_lt
  have hθ₀_pi : θ₀ ≤ Real.pi := Real.arccos_le_pi s
  have hcos_θ₀ : Real.cos θ₀ = s := Real.cos_arccos (by linarith) hs_lt.le
  have hsin_θ₀ : Real.sin θ₀ = c := Real.sin_arccos s
  have hz_sq : ‖z‖ ^ 2 = zPar ^ 2 + h ^ 2 := by
    simpa [zPerp, h] using norm_sq_add_smul_unitDir z hω 0
  split_ifs with hcond
  · have hzPar_nonneg : 0 ≤ zPar :=
      nonneg_of_mul_nonneg_left (le_trans (mul_nonneg (norm_nonneg _) hs_nonneg) hcond) hc_pos
    rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hz_pos
    · have hz_zero : z = 0 := norm_eq_zero.mp hz0.symm
      refine ⟨0, ⟨le_rfl, hθ₀_pos.le⟩, ?_⟩
      simp [zPar, zPerp, h, hz_zero]
    · set θ : ℝ := Real.arccos (zPar / ‖z‖)
      have hdiv_nonneg : 0 ≤ zPar / ‖z‖ := div_nonneg hzPar_nonneg hz_pos.le
      have hdiv_le_one : zPar / ‖z‖ ≤ 1 :=
        (div_le_one hz_pos).mpr ((real_inner_le_norm z ω).trans (by rw [hω, mul_one]))
      have hs_le_div : s ≤ zPar / ‖z‖ := by
        rw [le_div_iff₀ hz_pos]
        have h1' : 1 - s ^ 2 = c ^ 2 := by linarith [hsc]
        have hmul_nonneg : 0 ≤ h * s := mul_nonneg (norm_nonneg _) hs_nonneg
        have hdiff_nonneg : 0 ≤ zPar ^ 2 - (s * ‖z‖) ^ 2 := by nlinarith [hz_sq, h1', hcond]
        nlinarith [mul_nonneg hs_nonneg hz_pos.le]
      have hθ_nonneg : 0 ≤ θ := Real.arccos_nonneg _
      have hθ_le : θ ≤ θ₀ := by
        have hmem1 : θ ∈ Set.Icc 0 Real.pi := ⟨hθ_nonneg, Real.arccos_le_pi _⟩
        have hmem2 : θ₀ ∈ Set.Icc 0 Real.pi := ⟨hθ₀_pos.le, hθ₀_pi⟩
        rw [← Real.strictAntiOn_cos.le_iff_ge hmem2 hmem1,
          Real.cos_arccos (by linarith) hdiv_le_one, hcos_θ₀]
        exact hs_le_div
      have hcos_θ : Real.cos θ = zPar / ‖z‖ := Real.cos_arccos (by linarith) hdiv_le_one
      have hsin_θ : Real.sin θ = h / ‖z‖ := by
        rw [Real.sin_arccos]
        have hsq : 1 - (zPar / ‖z‖) ^ 2 = (h / ‖z‖) ^ 2 := by
          field_simp
          linarith [hz_sq]
        rw [hsq, Real.sqrt_sq (div_nonneg (norm_nonneg _) hz_pos.le)]
      refine ⟨θ, ⟨hθ_nonneg, hθ_le⟩, ?_⟩
      rw [hcos_θ, hsin_θ]
      field_simp
      exact hz_sq.symm
  · refine ⟨θ₀, ⟨hθ₀_pos.le, le_rfl⟩, ?_⟩
    rw [hcos_θ₀, hsin_θ₀]
    ring

private lemma exists_unit_orth_decomposition {n : ℕ} (hn : 2 ≤ n)
    {ω : EuclideanSpace ℝ (Fin n)} (hω : ‖ω‖ = 1)
    {zPerp : EuclideanSpace ℝ (Fin n)} (hzPerp : ⟪zPerp, ω⟫_ℝ = 0) :
    ∃ ePerp : EuclideanSpace ℝ (Fin n),
      ‖ePerp‖ = 1 ∧ ⟪ω, ePerp⟫_ℝ = 0 ∧ zPerp = ‖zPerp‖ • ePerp := by
  by_cases hz : zPerp = 0
  · set S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ℝ ∙ ω
    have hS_eq : Module.finrank ℝ S = 1 :=
      finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero))
    have hsum : Module.finrank ℝ S + Module.finrank ℝ Sᗮ =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := S.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, hS_eq] at hsum
    have hperp_pos : 0 < Module.finrank ℝ Sᗮ := by omega
    have hne_bot : Sᗮ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hperp_pos
      exact lt_irrefl 0 hperp_pos
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    set ePerp : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
    have hωv : ⟪ω, v⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv_mem
    refine ⟨ePerp, norm_unitDir hv_pos, ?_, ?_⟩
    · rw [real_inner_smul_right, hωv, mul_zero]
    · simp [hz]
  · have hz_pos : 0 < ‖zPerp‖ := norm_pos_iff.mpr hz
    set ePerp : EuclideanSpace ℝ (Fin n) := ‖zPerp‖⁻¹ • zPerp
    refine ⟨ePerp, norm_unitDir hz_pos, ?_, ?_⟩
    · rw [real_inner_smul_right, real_inner_comm, hzPerp, mul_zero]
    · rw [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]

private lemma inner_cos_sin_add {n : ℕ} {ω ePerp z : EuclideanSpace ℝ (Fin n)}
    (hω : ‖ω‖ = 1) (he : ‖ePerp‖ = 1) (hωe : ⟪ω, ePerp⟫_ℝ = 0)
    {zPar h : ℝ} (hz : z = zPar • ω + h • ePerp) (θ : ℝ) :
    ⟪Real.cos θ • ω + Real.sin θ • ePerp, z⟫_ℝ = Real.cos θ * zPar + Real.sin θ * h := by
  have heω : ⟪ePerp, ω⟫_ℝ = 0 := by rw [real_inner_comm, hωe]
  have hωω : ⟪ω, ω⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hω, one_pow]
  have hee : ⟪ePerp, ePerp⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [hz, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hωω,
    real_inner_smul_left, real_inner_smul_right, hωe,
    real_inner_smul_left, real_inner_smul_right, heω,
    real_inner_smul_left, real_inner_smul_right, hee]
  ring

private lemma exists_unit_separates_of_mem_Icc {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ b : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hb : b ∈ Set.Icc (minSeparatingBias c x r δ) (maxSeparatingBias c x p δ)) :
    ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Separates w b c r x p := by
  set d : EuclideanSpace ℝ (Fin n) := x - c
  have hd_norm : ‖d‖ = p + r + δ := by rw [norm_sub_rev, hcx]
  have hd_pos : 0 < ‖d‖ := by linarith
  have hδd : δ ≤ ‖d‖ := by linarith
  set ω : EuclideanSpace ℝ (Fin n) := ‖d‖⁻¹ • d
  have hω : ‖ω‖ = 1 := norm_unitDir hd_pos
  set xPar : ℝ := ⟪x, ω⟫_ℝ
  set xPerp : EuclideanSpace ℝ (Fin n) := x - xPar • ω
  set cPar : ℝ := ⟪c, ω⟫_ℝ
  set cPerp : EuclideanSpace ℝ (Fin n) := c - cPar • ω
  have hd_eq : d = ‖d‖ • ω := by
    simp only [ω, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
  have hxc_par : xPar - cPar = ‖d‖ := by
    rw [← inner_sub_left, show x - c = d from rfl]
    conv_lhs => rw [hd_eq]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hω, one_pow, mul_one]
  have hxPerp_eq_cPerp : xPerp = cPerp := by
    rw [← sub_eq_zero]
    calc xPerp - cPerp
        = (x - c) - (xPar - cPar) • ω := by simp only [xPerp, cPerp]; module
      _ = d - ‖d‖ • ω := by rw [hxc_par]
      _ = 0 := sub_eq_zero.mpr hd_eq
  obtain ⟨ePerp, he, hωe, hxPerp_decomp⟩ :=
    exists_unit_orth_decomposition hn hω (inner_perp_unitDir x hω)
  set h : ℝ := ‖xPerp‖
  have hxPerp_eq : xPerp = h • ePerp := hxPerp_decomp
  have hcPerp_eq : cPerp = h • ePerp := by rw [← hxPerp_eq_cPerp, hxPerp_eq]
  have hx_decomp : x = xPar • ω + h • ePerp := by
    rw [← hxPerp_eq]
    dsimp [xPerp]
    abel
  have hc_decomp : c = cPar • ω + h • ePerp := by
    rw [← hcPerp_eq]
    dsimp [cPerp]
    abel
  have hneg_c_norm : ‖(-c) - ⟪-c, ω⟫_ℝ • ω‖ = h := by
    have h1 : (-c) - ⟪-c, ω⟫_ℝ • ω = -cPerp := by
      simp only [cPerp, inner_neg_left]
      module
    rw [h1, hcPerp_eq, norm_neg, norm_smul, he, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
  obtain ⟨θMax, hθMax_mem, hθMax_eq⟩ :=
    exists_angle_inner_eq_coneSupport x hd_pos hδ hδd
  obtain ⟨φMax, hφMax_mem, hφMax_eq⟩ :=
    exists_angle_inner_eq_coneSupport (-c) hd_pos hδ hδd
  rw [hneg_c_norm, inner_neg_left] at hφMax_eq
  set s : ℝ := (‖d‖ - δ) / ‖d‖
  set θ₀ : ℝ := Real.arccos s
  have hs_lt : s < 1 := (div_lt_one hd_pos).mpr (by linarith)
  have hθ₀_pos : 0 < θ₀ := Real.arccos_pos.mpr hs_lt
  have hθ₀_pi : θ₀ ≤ Real.pi := Real.arccos_le_pi s
  have hcos_θ₀ : Real.cos θ₀ = s :=
    Real.cos_arccos (by linarith [div_nonneg (sub_nonneg.mpr hδd) hd_pos.le]) hs_lt.le
  set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦ Real.cos θ • ω + Real.sin θ • ePerp
  set L : ℝ → ℝ := fun θ ↦ Real.cos θ * cPar + Real.sin θ * h + r
  set U : ℝ → ℝ := fun θ ↦ Real.cos θ * xPar + Real.sin θ * h - p
  have hγ_norm : ∀ θ : ℝ, ‖γ θ‖ = 1 := fun θ ↦ by
    have hsq : ‖γ θ‖ ^ 2 = 1 := by
      have horth : ⟪Real.cos θ • ω, Real.sin θ • ePerp⟫_ℝ = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, hωe, mul_zero, mul_zero]
      rw [norm_add_pow_two_real, horth, norm_smul (Real.cos θ) ω,
        norm_smul (Real.sin θ) ePerp, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs, hω, he]
      ring_nf
      exact Real.cos_sq_add_sin_sq θ
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hγ_x : ∀ θ : ℝ, ⟪γ θ, x⟫_ℝ - p = U θ := fun θ ↦ by
    rw [inner_cos_sin_add hω he hωe hx_decomp θ]
  have hγ_c : ∀ θ : ℝ, ⟪γ θ, c⟫_ℝ + r = L θ := fun θ ↦ by
    rw [inner_cos_sin_add hω he hωe hc_decomp θ]
  have hLU : ∀ θ ∈ Set.Icc (-θ₀) θ₀, L θ ≤ U θ := fun θ hθ ↦ by
    have habs_le : |θ| ≤ θ₀ := abs_le.mpr hθ
    have hcos_ge : s ≤ Real.cos θ := by
      rw [← Real.cos_abs, ← hcos_θ₀]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hθ₀_pi habs_le
    have hmul : s * ‖d‖ ≤ Real.cos θ * ‖d‖ := mul_le_mul_of_nonneg_right hcos_ge hd_pos.le
    have hs_mul : s * ‖d‖ = p + r := by
      dsimp [s]
      field_simp
      linarith
    have hdiff : U θ - L θ = Real.cos θ * ‖d‖ - (p + r) := by
      dsimp [U, L]
      linear_combination Real.cos θ * hxc_par
    linarith
  have hsep_of_mem : ∀ θ ∈ Set.Icc (-θ₀) θ₀, L θ ≤ b → b ≤ U θ →
      ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Separates w b c r x p :=
    fun θ _ hLb hbU ↦ by
      refine ⟨γ θ, ?_, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, hγ_norm θ]
      · rw [separates_iff_mem_Icc_of_norm_eq_one (hγ_norm θ) hr hp, hγ_c θ, hγ_x θ]
        exact Or.inl ⟨hLb, hbU⟩
  have hθMax_Icc : θMax ∈ Set.Icc (-θ₀) θ₀ := ⟨by linarith [hθMax_mem.1], hθMax_mem.2⟩
  have hU_max : U θMax = maxSeparatingBias c x p δ := by
    rw [maxSeparatingBias_def]
    dsimp [U]
    linarith [hθMax_eq]
  set θMin : ℝ := -φMax
  have hθMin_Icc : θMin ∈ Set.Icc (-θ₀) θ₀ :=
    ⟨by linarith [hφMax_mem.2], by linarith [hφMax_mem.1]⟩
  have hL_min : L θMin = minSeparatingBias c x r δ := by
    rw [minSeparatingBias_def]
    dsimp [L, θMin]
    rw [Real.cos_neg, Real.sin_neg]
    linarith [hφMax_eq]
  rcases hb with ⟨hmb, hbM⟩
  by_cases h1 : L θMax ≤ b
  · exact hsep_of_mem θMax hθMax_Icc h1 (hU_max ▸ hbM)
  · by_cases h2 : b ≤ U θMin
    · exact hsep_of_mem θMin hθMin_Icc (hL_min ▸ hmb) h2
    · push Not at h1 h2
      have hU_cont : Continuous U :=
        ((continuous_cos.mul continuous_const).add (continuous_sin.mul continuous_const)).sub
          continuous_const
      have hmem_uIcc : b ∈ Set.uIcc (U θMin) (U θMax) :=
        Set.mem_uIcc_of_le (by linarith) (by linarith)
      obtain ⟨θ, hθ_uIcc, hUθ⟩ :=
        intermediate_value_uIcc hU_cont.continuousOn hmem_uIcc
      have hθ_Icc : θ ∈ Set.Icc (-θ₀) θ₀ :=
        Set.uIcc_subset_Icc hθMin_Icc hθMax_Icc hθ_uIcc
      exact hsep_of_mem θ hθ_Icc (hUθ ▸ hLU θ hθ_Icc) (hUθ ▸ le_rfl)

/-- Sharp closed-form interval characterization of all biases `b` for which there exists a unit
weight vector separating `Metric.ball c r` and `Metric.ball x p` in dimension `n ≥ 2`. -/
theorem exists_unit_separates_iff {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ) (b : ℝ) :
    (∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Separates w b c r x p) ↔
      b ∈ Set.Icc (minSeparatingBias c x r δ) (maxSeparatingBias c x p δ) ∪
        Set.Icc (-maxSeparatingBias c x p δ) (-minSeparatingBias c x r δ) := by
  have hd_norm : ‖x - c‖ = p + r + δ := by rw [norm_sub_rev, hcx]
  have hd_pos : 0 < ‖x - c‖ := by linarith
  have hδd : δ ≤ ‖x - c‖ := by linarith
  constructor
  · rintro ⟨w, hw_mem, hsep⟩
    rw [Metric.mem_sphere, dist_zero_right] at hw_mem
    rw [separates_iff_mem_Icc_of_norm_eq_one hw_mem hr hp] at hsep
    rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have hwd : ‖x - c‖ - δ ≤ ⟪w, x - c⟫_ℝ := by
        rw [inner_sub_right, hd_norm]
        linarith
      have hx_le : ⟪w, x⟫_ℝ ≤ coneSupport x (x - c) δ :=
        inner_le_coneSupport hd_pos hδ hδd hw_mem hwd
      have hc_le : ⟪w, -c⟫_ℝ ≤ coneSupport (-c) (x - c) δ :=
        inner_le_coneSupport hd_pos hδ hδd hw_mem hwd
      rw [inner_neg_right] at hc_le
      rw [minSeparatingBias_def, maxSeparatingBias_def]
      exact ⟨by linarith, by linarith⟩
    · right
      have hneg_w : ‖-w‖ = 1 := by simp [hw_mem]
      have hwd : ‖x - c‖ - δ ≤ ⟪-w, x - c⟫_ℝ := by
        rw [inner_neg_left, inner_sub_right, hd_norm]
        linarith
      have hx_le : ⟪-w, x⟫_ℝ ≤ coneSupport x (x - c) δ :=
        inner_le_coneSupport hd_pos hδ hδd hneg_w hwd
      have hc_le : ⟪-w, -c⟫_ℝ ≤ coneSupport (-c) (x - c) δ :=
        inner_le_coneSupport hd_pos hδ hδd hneg_w hwd
      rw [inner_neg_left] at hx_le
      rw [inner_neg_left, inner_neg_right, neg_neg] at hc_le
      rw [minSeparatingBias_def, maxSeparatingBias_def]
      exact ⟨by linarith, by linarith⟩
  · rintro (hb | hb)
    · exact exists_unit_separates_of_mem_Icc hn hr hp hδ hcx hb
    · have hneg :
          -b ∈ Set.Icc (minSeparatingBias c x r δ) (maxSeparatingBias c x p δ) := by
        simp only [Set.mem_Icc] at hb ⊢
        exact ⟨by linarith, by linarith⟩
      obtain ⟨w, hw_mem, hsep⟩ := exists_unit_separates_of_mem_Icc hn hr hp hδ hcx hneg
      have hsep_neg : Separates (-w) (- -b) c r x p :=
        (separates_neg_neg w (-b) c r x p).mpr hsep
      rw [neg_neg] at hsep_neg
      refine ⟨-w, ?_, hsep_neg⟩
      simpa [Metric.mem_sphere, dist_zero_right] using hw_mem

private lemma symmetric_Icc_union_eq (m M : ℝ) :
    Set.Icc m M ∪ Set.Icc (-M) (-m) =
      Set.Icc (-max M (-m)) (-max (max m (-M)) 0) ∪
        Set.Icc (max (max m (-M)) 0) (max M (-m)) := by
  set A : ℝ := max (max m (-M)) 0
  set B : ℝ := max M (-m)
  have hnonneg : ∀ y : ℝ, 0 ≤ y →
      (y ∈ Set.Icc m M ∪ Set.Icc (-M) (-m) ↔
        y ∈ Set.Icc (-B) (-A) ∪ Set.Icc A B) := by
    intro y hy
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · right
        have hA : A ≤ y := max_le (max_le h1 (by linarith)) hy
        have hB : y ≤ B := le_max_of_le_left h2
        exact ⟨hA, hB⟩
      · right
        have hA : A ≤ y := max_le (max_le (by linarith) h1) hy
        have hB : y ≤ B := le_max_of_le_right h2
        exact ⟨hA, hB⟩
    · rintro (⟨_, h2⟩ | ⟨h1, h2⟩)
      · left
        have hA0 : 0 ≤ A := le_max_right _ _
        have hy0 : y = 0 := by linarith
        have hA_le0 : A ≤ 0 := by linarith
        have hm0 : m ≤ 0 := (le_max_left m (-M)).trans ((le_max_left _ 0).trans hA_le0)
        have hM0 : -M ≤ 0 := (le_max_right m (-M)).trans ((le_max_left _ 0).trans hA_le0)
        exact ⟨by linarith, by linarith⟩
      · have hm_y : m ≤ y := (le_max_left m (-M)).trans ((le_max_left _ 0).trans h1)
        have hM_y : -M ≤ y := (le_max_right m (-M)).trans ((le_max_left _ 0).trans h1)
        rcases le_total M (-m) with hMm | hMm
        · right
          have hB_eq : B = -m := max_eq_right hMm
          exact ⟨hM_y, by linarith⟩
        · left
          have hB_eq : B = M := max_eq_left hMm
          exact ⟨hm_y, by linarith⟩
  ext b
  rcases le_total 0 b with hb | hb
  · exact hnonneg b hb
  · have h1 : b ∈ Set.Icc m M ∪ Set.Icc (-M) (-m) ↔
        -b ∈ Set.Icc m M ∪ Set.Icc (-M) (-m) := by
      simp only [Set.mem_union, Set.mem_Icc]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [right; left; right; left] <;>
        exact ⟨by linarith, by linarith⟩
    have h2 : b ∈ Set.Icc (-B) (-A) ∪ Set.Icc A B ↔
        -b ∈ Set.Icc (-B) (-A) ∪ Set.Icc A B := by
      simp only [Set.mem_union, Set.mem_Icc]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [right; left; right; left] <;>
        exact ⟨by linarith, by linarith⟩
    rw [h1, h2]
    exact hnonneg (-b) (neg_nonneg.mpr hb)

/-- Exact closed-form evaluation of the existential-weight uniform-bias separation probability
in dimension `n ≥ 2`. -/
theorem prob_exists_separates_eq {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    (biasMeasure k).real
        {b : ℝ | ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Separates w b c r x p} =
      (max (maxSeparatingBias c x p δ) (-minSeparatingBias c x r δ) -
        max (max (minSeparatingBias c x r δ) (-maxSeparatingBias c x p δ)) 0) / k := by
  set m : ℝ := minSeparatingBias c x r δ
  set M : ℝ := maxSeparatingBias c x p δ
  set A : ℝ := max (max m (-M)) 0
  set B : ℝ := max M (-m)
  have hset :
      {b : ℝ | ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Separates w b c r x p} = Set.Icc m M ∪ Set.Icc (-M) (-m) := by
    ext b
    exact exists_unit_separates_iff hn hr hp hδ hcx b
  have hmM : m ≤ M := by
    have hden : 0 < p + r + δ := by linarith
    set ω : EuclideanSpace ℝ (Fin n) := (p + r + δ)⁻¹ • (x - c)
    have hω : ‖ω‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden.le), norm_sub_rev, hcx,
        inv_mul_cancel₀ hden.ne']
    have hxc : ⟪ω, x - c⟫_ℝ = p + r + δ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_sub_rev, hcx]
      field_simp
    have hlt : ⟪ω, c⟫_ℝ < ⟪ω, x⟫_ℝ := by
      rw [inner_sub_right] at hxc
      linarith
    have hsep : Separates ω (⟪ω, c⟫_ℝ + r) c r x p := by
      rw [separates_iff_mem_Icc_of_lt hω hr hp hlt, Set.mem_Icc]
      rw [inner_sub_right] at hxc
      exact ⟨le_rfl, by linarith⟩
    have hmem : ⟪ω, c⟫_ℝ + r ∈ Set.Icc m M ∪ Set.Icc (-M) (-m) :=
      (exists_unit_separates_iff hn hr hp hδ hcx (⟪ω, c⟫_ℝ + r)).mp
        ⟨ω, by rw [Metric.mem_sphere, dist_zero_right, hω], hsep⟩
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hA0 : 0 ≤ A := le_max_right _ _
  have hB0 : 0 ≤ B := by
    rcases le_total 0 M with hM | hM
    · exact hM.trans (le_max_left M (-m))
    · exact (by linarith : 0 ≤ -m).trans (le_max_right M (-m))
  have hAB : A ≤ B :=
    max_le (max_le (hmM.trans (le_max_left M (-m)))
      ((neg_le_neg hmM).trans (le_max_right M (-m)))) hB0
  have hsym : Set.Icc m M ∪ Set.Icc (-M) (-m) = Set.Icc (-B) (-A) ∪ Set.Icc A B :=
    symmetric_Icc_union_eq m M
  have hB_mem : B ∈ Set.Icc m M ∪ Set.Icc (-M) (-m) := by
    rw [hsym]
    exact Or.inr ⟨hAB, le_rfl⟩
  obtain ⟨wB, hwB_mem, hwB_sep⟩ :=
    (exists_unit_separates_iff hn hr hp hδ hcx B).mpr hB_mem
  rw [Metric.mem_sphere, dist_zero_right] at hwB_mem
  have hBk : B ∈ Set.Icc (-k) k := mem_Icc_of_separates hwB_mem hr hp hk hwB_sep
  have hk_pos : 0 < k := (pos_of_norm_sub_eq hr hp hδ hcx hk).2.1
  rw [hset, hsym, biasMeasure_real_Icc_union hk_pos (by linarith) hAB (by linarith)
    (by linarith [hBk.2]) (by linarith) (by linarith) hBk.2]
  ring

private lemma inner_le_coneSupport_self {n : ℕ} (z d : EuclideanSpace ℝ (Fin n)) {δ : ℝ}
    (hd : 0 < ‖d‖) (hδ0 : 0 < δ) (hδd : δ < ‖d‖) :
    ⟪z, ‖d‖⁻¹ • d⟫_ℝ ≤ coneSupport z d δ ∧
      (coneSupport z d δ = ⟪z, ‖d‖⁻¹ • d⟫_ℝ ↔
        z - ⟪z, ‖d‖⁻¹ • d⟫_ℝ • (‖d‖⁻¹ • d) = 0 ∧ 0 ≤ ⟪z, ‖d‖⁻¹ • d⟫_ℝ) := by
  rw [coneSupport_def]
  dsimp only
  set ω : EuclideanSpace ℝ (Fin n) := ‖d‖⁻¹ • d
  set zPar : ℝ := ⟪z, ω⟫_ℝ
  set zPerp : EuclideanSpace ℝ (Fin n) := z - zPar • ω
  set s : ℝ := (‖d‖ - δ) / ‖d‖
  set c : ℝ := Real.sqrt (1 - s ^ 2)
  have hω : ‖ω‖ = 1 := norm_unitDir hd
  have hs_pos : 0 < s := div_pos (sub_pos.mpr hδd) hd
  obtain ⟨_, _, hc_pos, hsc⟩ : 0 ≤ s ∧ s < 1 ∧ 0 < c ∧ s ^ 2 + c ^ 2 = 1 :=
    cone_trig_params hd hδ0 hδd.le
  have hz_sq : ‖z‖ ^ 2 = zPar ^ 2 + ‖zPerp‖ ^ 2 := by
    simpa [zPerp] using norm_sq_add_smul_unitDir z hω 0
  split_ifs with hcond
  · have hle : zPar ≤ ‖z‖ := (real_inner_le_norm z ω).trans (by rw [hω, mul_one])
    refine ⟨hle, ?_⟩
    constructor
    · intro heq
      have hzPar_nonneg : 0 ≤ zPar := heq ▸ norm_nonneg z
      have hperp_sq : ‖zPerp‖ ^ 2 = 0 := by nlinarith [heq]
      have hperp_zero : zPerp = 0 := norm_eq_zero.mp ((sq_eq_zero_iff).mp hperp_sq)
      exact ⟨hperp_zero, hzPar_nonneg⟩
    · rintro ⟨hperp_zero, hzPar_nonneg⟩
      have hperp_norm : ‖zPerp‖ = 0 := by rw [hperp_zero, norm_zero]
      have hsq : ‖z‖ ^ 2 = zPar ^ 2 := by rw [hz_sq, hperp_norm, zero_pow two_ne_zero, add_zero]
      exact (sq_eq_sq₀ (norm_nonneg z) hzPar_nonneg).mp hsq
  · have hcond' : zPar * c < ‖zPerp‖ * s := not_le.mp hcond
    have hgt : zPar < zPar * s + ‖zPerp‖ * c := by
      rcases lt_trichotomy zPar 0 with hzPar | hzPar0 | hzPar
      · have h1 : 0 ≤ ‖zPerp‖ * c := mul_nonneg (norm_nonneg _) hc_pos.le
        have h2 : 0 < zPar * (s - 1) := mul_pos_of_neg_of_neg hzPar (by linarith)
        linarith
      · rw [hzPar0, zero_mul] at hcond' ⊢
        have hperp_pos : 0 < ‖zPerp‖ := pos_of_mul_pos_left hcond' hs_pos.le
        simpa using mul_pos hperp_pos hc_pos
      · have h1' : 1 - s ^ 2 = c ^ 2 := by linarith [hsc]
        have h1 : zPar * c ^ 2 < ‖zPerp‖ * c * s := by nlinarith [hcond', hc_pos]
        rw [← h1'] at h1
        have h2 : zPar * (1 - s) < ‖zPerp‖ * c := by nlinarith [h1, hc_pos, hs_pos]
        linarith
    refine ⟨hgt.le, ?_⟩
    constructor
    · intro heq
      exact absurd heq hgt.ne'
    · rintro ⟨hperp_zero, hzPar_nonneg⟩
      have hperp_norm : ‖zPerp‖ = 0 := by rw [hperp_zero, norm_zero]
      have hnonneg : 0 ≤ zPar * c := mul_nonneg hzPar_nonneg hc_pos.le
      rw [hperp_norm, zero_mul] at hcond'
      linarith

private lemma bias_num_eq_iff {m M δ : ℝ} (hδ : 0 < δ) (hmM : δ ≤ M - m) :
    max M (-m) - max (max m (-M)) 0 = δ / 2 ↔ m = -δ / 2 ∧ M = δ / 2 := by
  constructor
  · intro heq
    rcases le_or_gt 0 m with hm | hm
    · have h1 : max m (-M) = m := max_eq_left (by linarith)
      have h2 : max m 0 = m := max_eq_left hm
      have h3 : max M (-m) = M := max_eq_left (by linarith)
      rw [h1, h2, h3] at heq
      linarith
    · rcases le_or_gt M 0 with hM | hM
      · have h1 : max m (-M) = -M := max_eq_right (by linarith)
        have h2 : max (-M) 0 = -M := max_eq_left (by linarith)
        have h3 : max M (-m) = -m := max_eq_right (by linarith)
        rw [h1, h2, h3] at heq
        linarith
      · rw [max_eq_right (max_le hm.le (by linarith)), sub_zero] at heq
        have hM_le : M ≤ δ / 2 := heq ▸ le_max_left M (-m)
        have hm_ge : -δ / 2 ≤ m := by linarith [le_max_right M (-m)]
        exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    rw [show -(-δ / 2 : ℝ) = δ / 2 by ring, max_self,
      show -((δ / 2 : ℝ)) = -δ / 2 by ring, max_self, max_eq_right (by linarith), sub_zero]

/-- Characterization of when the existential-weight separation probability equals the parallel
fixed-orientation probability `δ / (2 * k)`: equality holds if and only if the two balls are
centered symmetrically around the origin along the axis `‖x - c‖⁻¹ • (x - c)`. -/
theorem prob_exists_separates_eq_div_iff {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    (biasMeasure k).real
        {b : ℝ | ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Separates w b c r x p} = δ / (2 * k) ↔
      c = -(r + δ / 2) • (‖x - c‖⁻¹ • (x - c)) ∧
        x = (p + δ / 2) • (‖x - c‖⁻¹ • (x - c)) := by
  have hd_norm : ‖x - c‖ = p + r + δ := by rw [norm_sub_rev, hcx]
  have hd_pos : 0 < ‖x - c‖ := by linarith
  have hδd : δ < ‖x - c‖ := by linarith
  have hk_pos : 0 < k := (pos_of_norm_sub_eq hr hp hδ hcx hk).2.1
  set ω : EuclideanSpace ℝ (Fin n) := ‖x - c‖⁻¹ • (x - c)
  have hω : ‖ω‖ = 1 := norm_unitDir hd_pos
  obtain ⟨hx_le, hx_iff⟩ := inner_le_coneSupport_self x (x - c) hd_pos hδ hδd
  obtain ⟨hc_le, hc_iff⟩ := inner_le_coneSupport_self (-c) (x - c) hd_pos hδ hδd
  have hsum_par : ⟪x, ω⟫_ℝ + ⟪-c, ω⟫_ℝ = p + r + δ := by
    rw [inner_neg_left, ← sub_eq_add_neg, ← inner_sub_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hd_norm]
    field_simp
  have hmM : δ ≤ maxSeparatingBias c x p δ - minSeparatingBias c x r δ := by
    rw [maxSeparatingBias_def, minSeparatingBias_def]
    linarith
  set m : ℝ := minSeparatingBias c x r δ
  set M : ℝ := maxSeparatingBias c x p δ
  have hdiv :
      (max M (-m) - max (max m (-M)) 0) / k = δ / (2 * k) ↔
        max M (-m) - max (max m (-M)) 0 = δ / 2 := by
    rw [div_eq_div_iff hk_pos.ne' (by positivity)]
    constructor <;> intro h <;> nlinarith
  rw [prob_exists_separates_eq hn hr hp hδ hcx hk]
  change (max M (-m) - max (max m (-M)) 0) / k = δ / (2 * k) ↔ _
  rw [hdiv, bias_num_eq_iff hδ hmM]
  dsimp [m, M]
  rw [minSeparatingBias_def, maxSeparatingBias_def]
  constructor
  · rintro ⟨hm_eq, hM_eq⟩
    have hx_cs : coneSupport x (x - c) δ = p + δ / 2 := by linarith
    have hc_cs : coneSupport (-c) (x - c) δ = r + δ / 2 := by linarith
    have hx_eq_par : coneSupport x (x - c) δ = ⟪x, ω⟫_ℝ := by linarith
    have hc_eq_par : coneSupport (-c) (x - c) δ = ⟪-c, ω⟫_ℝ := by linarith
    obtain ⟨hx_perp, _⟩ := hx_iff.mp hx_eq_par
    obtain ⟨hc_perp, _⟩ := hc_iff.mp hc_eq_par
    have hx_par_val : ⟪x, ω⟫_ℝ = p + δ / 2 := by linarith
    have hc_par_val : ⟪-c, ω⟫_ℝ = r + δ / 2 := by linarith
    have hx_sol : x = (p + δ / 2) • ω := by
      have h1 : x = ⟪x, ω⟫_ℝ • ω := sub_eq_zero.mp hx_perp
      rwa [hx_par_val] at h1
    have hc_sol : c = -(r + δ / 2) • ω := by
      have h1 : -c = ⟪-c, ω⟫_ℝ • ω := sub_eq_zero.mp hc_perp
      rw [hc_par_val] at h1
      calc c = -(-c) := (neg_neg c).symm
        _ = -((r + δ / 2) • ω) := by rw [h1]
        _ = -(r + δ / 2) • ω := (neg_smul (r + δ / 2) ω).symm
    exact ⟨hc_sol, hx_sol⟩
  · rintro ⟨hc_eq, hx_eq⟩
    have hωω : ⟪ω, ω⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hω, one_pow]
    have hx_par : ⟪x, ω⟫_ℝ = p + δ / 2 := by
      rw [hx_eq, real_inner_smul_left, hωω, mul_one]
    have hx_perp : x - ⟪x, ω⟫_ℝ • ω = 0 := by
      rw [hx_par, ← hx_eq, sub_self]
    have hx_cs : coneSupport x (x - c) δ = p + δ / 2 := by
      rw [hx_iff.mpr ⟨hx_perp, by linarith⟩, hx_par]
    have hneg_c_eq : -c = (r + δ / 2) • ω := by
      rw [hc_eq, neg_smul, neg_neg]
    have hc_par : ⟪-c, ω⟫_ℝ = r + δ / 2 := by
      rw [hneg_c_eq, real_inner_smul_left, hωω, mul_one]
    have hc_perp : (-c) - ⟪-c, ω⟫_ℝ • ω = 0 := by
      rw [hc_par, ← hneg_c_eq, sub_self]
    have hc_cs : coneSupport (-c) (x - c) δ = r + δ / 2 := by
      rw [hc_iff.mpr ⟨hc_perp, by linarith⟩, hc_par]
    exact ⟨by linarith, by linarith⟩

end SharpCharacterization

end Papers.arxiv_2505_10470
