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

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2505_10470.Setting
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Random Weights: Spherical Cap and Double-Cone Separation Probabilities

This module formalizes Section 4 (`\label{sec:random_weights}`) of Olov Schavemaker,
*"Separating balls with partly random hyperplanes with a view to partly random neural networks"*
(`arXiv:2505.10470`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2505.10470».prob_abs_inner_ge_uniformSphere`,
  `Papers.«arxiv-2505.10470».prob_abs_inner_gt_uniformSphere`: exact spherical cap / two-sided
  inner-product tail probability under `weightMeasure n` via the regularized incomplete beta
  function `TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (1 - s ^ 2)`.
- `Papers.«arxiv-2505.10470».prob_mem_doubleCone_uniformSphere`,
  `Papers.«arxiv-2505.10470».prob_projAngle_lt_uniformSphere`,
  `Papers.«arxiv-2505.10470».prob_forall_mem_doubleCone_projAngle_lt_uniformSphere`: exact
  projective double-cone probabilities and cone-duality probability identity.
- `Papers.«arxiv-2505.10470».prob_exists_bias_separates_eq`,
  `Papers.«arxiv-2505.10470».prob_exists_bias_mem_Icc_separates_eq`,
  `Papers.«arxiv-2505.10470».prob_separates_coneVertex_eq`,
  `Papers.«arxiv-2505.10470».prob_projHyperplane_coneVertex_separates_eq`,
  `Papers.«arxiv-2505.10470».prob_random_weights_chain`: exact separation probability for random
  unit weights and optimal bias (unconstrained bias, `[-k, k]`-constrained bias, projective
  hyperplane through the cone vertex, and the combined three-way equality).
- `Papers.«arxiv-2505.10470».prob_hasLaw_exists_bias_separates_eq`,
  `Papers.«arxiv-2505.10470».prob_hasLaw_exists_bias_mem_Icc_separates_eq`,
  `Papers.«arxiv-2505.10470».prob_hasLaw_projHyperplane_coneVertex_separates_eq`,
  `Papers.«arxiv-2505.10470».prob_hasLaw_random_weights_chain`: general random-variable forms for
  any `w` satisfying `HasLaw w (weightMeasure n) P`.

## Source correspondence

Formalized from `sampta2025arxiv.tex`, Section 4
(`\label{sec:random_weights}`, `\label{thm:random_weights}`):
- Spherical cap and double-cone beta formulas: `prob_abs_inner_ge_uniformSphere`,
  `prob_mem_doubleCone_uniformSphere`, `prob_forall_mem_doubleCone_projAngle_lt_uniformSphere`.
- Separation probability with random weights and optimal bias: `prob_exists_bias_separates_eq`,
  `prob_exists_bias_mem_Icc_separates_eq`, `prob_projHyperplane_coneVertex_separates_eq`,
  `prob_random_weights_chain`, `prob_hasLaw_exists_bias_separates_eq`.

## Formalization notes

- In Section 4 (`sampta2025arxiv.tex`, lines 243–257), the strict-angle dual cone equals the open
  double cone `{ω ∈ P^{n-1} : projAngle ω a < π/2 - α}` rather than the closed double cone
  `C[a, π/2 - α]` (see `not_forall_mem_doubleCone_projAngle_lt_boundary` in `Setting.lean`);
  because the boundary sphere has zero measure under `weightMeasure n` for `n ≥ 2`, the
  probability identity (`prob_forall_mem_doubleCone_projAngle_lt_uniformSphere`) still holds.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric ProbabilityTheory Real Set
open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2505_10470

/-! ### 1. Spherical Cap and Double-Cone Beta Laws -/

section SphericalCap

private lemma beta_one_half_pos : (0 : ℝ) < 1 / 2 := by
  norm_num

private lemma beta_shape_pos {n : ℕ} (hn : 2 ≤ n) : 0 < ((n : ℝ) - 1) / 2 := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hn)
  exact div_pos (sub_pos.mpr hn1) two_pos

private lemma map_sq_inner_weightMeasure {n : ℕ} (hn : 2 ≤ n)
    {ω : EuclideanSpace ℝ (Fin n)} (hω : ‖ω‖ = 1) :
    (weightMeasure n).map
        (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ⟪ω, w.1⟫_ℝ ^ 2) =
      betaMeasure (1 / 2) (((n : ℝ) - 1) / 2) := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn
  rw [weightMeasure_def, TauCeti.Probability.map_sq_inner_uniformSphereMeasure hd ω]
  have hfun : (fun x : ℝ ↦ ‖ω‖ ^ 2 * x) = id := by
    ext x
    simp [hω]
  simp only [finrank_euclideanSpace_fin, hfun, Measure.map_id]

private lemma projAngle_lt_iff_abs_inner_gt {n : ℕ}
    {u₀ w : EuclideanSpace ℝ (Fin n)} {θ : ℝ}
    (hu₀ : ‖u₀‖ = 1) (hw : ‖w‖ = 1) (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hu₀0 : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero))
    (hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)) :
    projAngle (Projectivization.mk ℝ w hw0) (Projectivization.mk ℝ u₀ hu₀0) < θ ↔
      Real.cos θ < |⟪w, u₀⟫_ℝ| := by
  rw [projAngle_eq_arccos_abs_inner hw hu₀]
  have habs_le : |⟪w, u₀⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm w u₀).trans (by rw [hw, hu₀, mul_one])
  have harc : Real.arccos |⟪w, u₀⟫_ℝ| ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  rw [← Real.strictAntiOn_cos.lt_iff_gt hθ harc,
    Real.cos_arccos (by linarith [abs_nonneg ⟪w, u₀⟫_ℝ]) habs_le]

private lemma one_sub_regularizedIncompleteBeta_sq {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1 - TauCeti.regularizedIncompleteBeta a b (s ^ 2) =
      TauCeti.regularizedIncompleteBeta b a (1 - s ^ 2) := by
  have hmem : s ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg s, by nlinarith⟩
  have hmem' : 1 - s ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have hflip : (fun t : ℝ ↦ t ^ (b - 1) * (1 - t) ^ (a - 1)) =
      fun t : ℝ ↦ (fun u : ℝ ↦ u ^ (a - 1) * (1 - u) ^ (b - 1)) (1 - t) := by
    funext t
    simp only [sub_sub_cancel]
    rw [mul_comm]
  have hsub : ∫ t in (0 : ℝ)..(1 - s ^ 2), t ^ (b - 1) * (1 - t) ^ (a - 1) =
      ∫ t in (s ^ 2)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
    rw [hflip, intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ u ^ (a - 1) * (1 - u) ^ (b - 1)) 1]
    norm_num
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (f := fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) (μ := volume)
    (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb
      (Set.mem_Icc.2 ⟨le_rfl, zero_le_one⟩) hmem)
    (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb
      hmem (Set.mem_Icc.2 ⟨zero_le_one, le_rfl⟩))
  rw [TauCeti.integral_rpow_mul_one_sub_rpow ha hb] at hadd
  rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb hmem,
    TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hb ha hmem',
    hsub, beta_comm b a, sub_eq_iff_eq_add, ← add_div, add_comm _ _, hadd,
    div_self (beta_pos ha hb).ne']

/-- Strict spherical cap / two-sided inner-product tail probability under `weightMeasure n`:
for any unit vector `ω` and `s ∈ [0, 1]`, the probability that `s < |⟪w.1, ω⟫_ℝ|` equals
`TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (1 - s ^ 2)`. -/
theorem prob_abs_inner_gt_uniformSphere {n : ℕ} (hn : 2 ≤ n)
    {ω : EuclideanSpace ℝ (Fin n)} (hω : ‖ω‖ = 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (weightMeasure n).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | s < |⟪w.1, ω⟫_ℝ|} =
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (1 - s ^ 2) := by
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun w ↦ ⟪ω, w.1⟫_ℝ ^ 2
  have hset :
      {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | s < |⟪w.1, ω⟫_ℝ|} =
        f ⁻¹' Set.Ioi (s ^ 2) := by
    ext w
    simp only [f, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    rw [real_inner_comm w.1 ω, ← sq_lt_sq₀ hs0 (abs_nonneg _), sq_abs]
  have hmeas : Measurable f := by fun_prop
  have hmap : (weightMeasure n).real (f ⁻¹' Set.Ioi (s ^ 2)) =
      ((weightMeasure n).map f).real (Set.Ioi (s ^ 2)) := by
    simp only [Measure.real, Measure.map_apply hmeas measurableSet_Ioi]
  rw [hset, hmap, map_sq_inner_weightMeasure hn hω,
    TauCeti.Probability.measureReal_Ioi_betaMeasure beta_one_half_pos (beta_shape_pos hn) (s ^ 2)]
  exact one_sub_regularizedIncompleteBeta_sq beta_one_half_pos (beta_shape_pos hn) hs0 hs1

/-- Closed spherical cap / two-sided inner-product tail probability under `weightMeasure n`:
for any unit vector `ω` and `s ∈ [0, 1]`, the probability that `s ≤ |⟪w.1, ω⟫_ℝ|` equals
`TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (1 - s ^ 2)`. -/
theorem prob_abs_inner_ge_uniformSphere {n : ℕ} (hn : 2 ≤ n)
    {ω : EuclideanSpace ℝ (Fin n)} (hω : ‖ω‖ = 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (weightMeasure n).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | s ≤ |⟪w.1, ω⟫_ℝ|} =
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (1 - s ^ 2) := by
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun w ↦ ⟪ω, w.1⟫_ℝ ^ 2
  have hset :
      {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | s ≤ |⟪w.1, ω⟫_ℝ|} =
        f ⁻¹' Set.Ici (s ^ 2) := by
    ext w
    simp only [f, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
    rw [real_inner_comm w.1 ω, ← sq_le_sq₀ hs0 (abs_nonneg _), sq_abs]
  have hmeas : Measurable f := by fun_prop
  have hp : IsProbabilityMeasure (betaMeasure (1 / 2) (((n : ℝ) - 1) / 2)) :=
    isProbabilityMeasureBeta beta_one_half_pos (beta_shape_pos hn)
  have hsing : betaMeasure (1 / 2) (((n : ℝ) - 1) / 2) {s ^ 2} = 0 :=
    (Measure.continuousAt_cdf_iff _ (s ^ 2)).mp
      (TauCeti.Probability.continuous_cdf_betaMeasure
        beta_one_half_pos (beta_shape_pos hn)).continuousAt
  have hunion : Set.Ioi (s ^ 2) ∪ {s ^ 2} = Set.Ici (s ^ 2) := by
    ext y
    simp [le_iff_lt_or_eq, or_comm]
  have hdisj : Disjoint (Set.Ioi (s ^ 2)) {s ^ 2} :=
    Set.disjoint_singleton_right.mpr (by simp)
  have hmeas_eq :
      (betaMeasure (1 / 2) (((n : ℝ) - 1) / 2)).real (Set.Ici (s ^ 2)) =
        (betaMeasure (1 / 2) (((n : ℝ) - 1) / 2)).real (Set.Ioi (s ^ 2)) := by
    simp only [Measure.real]
    rw [← hunion, measure_union hdisj (measurableSet_singleton _), hsing, add_zero]
  have hmap : (weightMeasure n).real (f ⁻¹' Set.Ici (s ^ 2)) =
      ((weightMeasure n).map f).real (Set.Ici (s ^ 2)) := by
    simp only [Measure.real, Measure.map_apply hmeas measurableSet_Ici]
  rw [hset, hmap, map_sq_inner_weightMeasure hn hω, hmeas_eq,
    TauCeti.Probability.measureReal_Ioi_betaMeasure beta_one_half_pos (beta_shape_pos hn) (s ^ 2)]
  exact one_sub_regularizedIncompleteBeta_sq beta_one_half_pos (beta_shape_pos hn) hs0 hs1

/-- Closed projective double-cone probability under `weightMeasure n`: for unit axis `u₀` and
half-aperture `α ∈ [0, π / 2]`, the probability that `[w] ∈ doubleCone [u₀] α` equals
`TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (Real.sin α ^ 2)`. -/
theorem prob_mem_doubleCone_uniformSphere {n : ℕ} (hn : 2 ≤ n)
    {u₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : ‖u₀‖ = 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / 2) :
    (weightMeasure n).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          Projectivization.mk ℝ w.1
              (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp w.2]; exact one_ne_zero)) ∈
            doubleCone
              (Projectivization.mk ℝ u₀ (norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero)))
              α} =
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (Real.sin α ^ 2) := by
  have hα_Icc : α ∈ Set.Icc 0 Real.pi := ⟨hα0, hα1.trans (half_le_self Real.pi_pos.le)⟩
  have hcos0 : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα1⟩
  have hcos1 : Real.cos α ≤ 1 := Real.cos_le_one α
  have hset :
      {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        Projectivization.mk ℝ w.1
            (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp w.2]; exact one_ne_zero)) ∈
          doubleCone
            (Projectivization.mk ℝ u₀ (norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero)))
            α} =
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | Real.cos α ≤ |⟪w.1, u₀⟫_ℝ|} := by
    ext w
    exact mem_doubleCone_iff_abs_inner_ge hu₀ (mem_sphere_zero_iff_norm.mp w.2) hα_Icc
  rw [hset, prob_abs_inner_ge_uniformSphere hn hu₀ hcos0 hcos1, Real.sin_sq]

/-- Open projective double-cone probability under `weightMeasure n`: for unit axis `u₀` and
half-aperture `α ∈ [0, π / 2]`, the probability that `projAngle [w] [u₀] < α` equals
`TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (Real.sin α ^ 2)`. -/
theorem prob_projAngle_lt_uniformSphere {n : ℕ} (hn : 2 ≤ n)
    {u₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : ‖u₀‖ = 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / 2) :
    (weightMeasure n).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          projAngle
            (Projectivization.mk ℝ w.1
              (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp w.2]; exact one_ne_zero)))
            (Projectivization.mk ℝ u₀ (norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero))) <
            α} =
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (Real.sin α ^ 2) := by
  have hα_Icc : α ∈ Set.Icc 0 Real.pi := ⟨hα0, hα1.trans (half_le_self Real.pi_pos.le)⟩
  have hcos0 : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα1⟩
  have hcos1 : Real.cos α ≤ 1 := Real.cos_le_one α
  have hset :
      {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        projAngle
          (Projectivization.mk ℝ w.1
            (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp w.2]; exact one_ne_zero)))
          (Projectivization.mk ℝ u₀ (norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero))) <
          α} =
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | Real.cos α < |⟪w.1, u₀⟫_ℝ|} := by
    ext w
    exact projAngle_lt_iff_abs_inner_gt hu₀ (mem_sphere_zero_iff_norm.mp w.2) hα_Icc
  rw [hset, prob_abs_inner_gt_uniformSphere hn hu₀ hcos0 hcos1, Real.sin_sq]

/-- Cone-duality probability under `weightMeasure n`: for `α ∈ (0, π / 2)` and unit axis `u₀`,
the probability that `[w]` has projective angle strictly less than `π / 2` with every line in
`doubleCone [u₀] α` equals
`TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (Real.cos α ^ 2)`. -/
theorem prob_forall_mem_doubleCone_projAngle_lt_uniformSphere {n : ℕ} (hn : 2 ≤ n)
    {u₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : ‖u₀‖ = 1)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    (weightMeasure n).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          ∀ ℓ ∈ doubleCone
              (Projectivization.mk ℝ u₀ (norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero)))
              α,
            projAngle ℓ
              (Projectivization.mk ℝ w.1
                (norm_ne_zero_iff.mp
                  (by rw [mem_sphere_zero_iff_norm.mp w.2]; exact one_ne_zero))) <
              Real.pi / 2} =
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (Real.cos α ^ 2) := by
  have hset :
      {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        ∀ ℓ ∈ doubleCone
            (Projectivization.mk ℝ u₀ (norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero)))
            α,
          projAngle ℓ
            (Projectivization.mk ℝ w.1
              (norm_ne_zero_iff.mp
                (by rw [mem_sphere_zero_iff_norm.mp w.2]; exact one_ne_zero))) <
            Real.pi / 2} =
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          projAngle
            (Projectivization.mk ℝ w.1
              (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp w.2]; exact one_ne_zero)))
            (Projectivization.mk ℝ u₀ (norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero))) <
            Real.pi / 2 - α} := by
    ext w
    exact forall_mem_doubleCone_projAngle_lt_iff hα
      (Projectivization.mk ℝ u₀ (norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero)))
      (Projectivization.mk ℝ w.1
        (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp w.2]; exact one_ne_zero)))
  rw [hset, prob_projAngle_lt_uniformSphere hn hu₀ (by linarith [hα.2]) (by linarith [hα.1]),
    Real.sin_pi_div_two_sub]

end SphericalCap

/-! ### 2. Parameter Bounds and Cone Geometry Helpers -/

section ParameterHelpers

/-- Positivity of `coneParamQ r p δ` when `0 < r`, `0 < p`, `0 < δ`. -/
theorem coneParamQ_pos {r p δ : ℝ} (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) :
    0 < coneParamQ r p δ := by
  have hden : 0 < p + r + δ := by linarith
  have hlt : (p + r) / (p + r + δ) < 1 := (div_lt_one hden).mpr (by linarith)
  have hnn : 0 ≤ (p + r) / (p + r + δ) := by positivity
  rw [coneParamQ_def]
  nlinarith

/-- Strict upper bound `coneParamQ r p δ < 1` when `0 < r`, `0 < p`, `0 < δ`. -/
theorem coneParamQ_lt_one {r p δ : ℝ} (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) :
    coneParamQ r p δ < 1 := by
  have hden : 0 < p + r + δ := by linarith
  have hpos : 0 < (p + r) / (p + r + δ) := by positivity
  rw [coneParamQ_def]
  nlinarith [sq_pos_of_pos hpos]

/-- Support membership `coneParamQ r p δ ∈ Set.Icc 0 1` when `0 < r`, `0 < p`, `0 < δ`. -/
theorem coneParamQ_mem_Icc {r p δ : ℝ} (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) :
    coneParamQ r p δ ∈ Set.Icc 0 1 :=
  ⟨(coneParamQ_pos hr hp hδ).le, (coneParamQ_lt_one hr hp hδ).le⟩

private lemma unitAxis_norm_eq_one {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)} {r p δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ) :
    ‖‖x - c‖⁻¹ • (x - c)‖ = 1 := by
  have hden : 0 < p + r + δ := by linarith
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), norm_sub_rev, hcx,
    inv_mul_cancel₀ hden.ne']

end ParameterHelpers

/-! ### 3. Random Weights Separation Probability -/

section RandomWeights

/-- Separation probability under `weightMeasure n` using the cone-vertex bias
`⟪w.1, coneVertex c x r p⟫_ℝ`. -/
theorem prob_separates_coneVertex_eq {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ) :
    (weightMeasure n).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          Separates w.1 ⟪w.1, coneVertex c x r p⟫_ℝ c r x p} =
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) := by
  have hden : 0 < p + r + δ := by linarith
  have hs0 : 0 ≤ (p + r) / (p + r + δ) := by positivity
  have hs1 : (p + r) / (p + r + δ) ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hset :
      {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        Separates w.1 ⟪w.1, coneVertex c x r p⟫_ℝ c r x p} =
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          (p + r) / (p + r + δ) ≤ |⟪w.1, ‖x - c‖⁻¹ • (x - c)⟫_ℝ|} := by
    ext w
    exact separates_inner_coneVertex_iff_abs_inner_ge hr hp hδ hcx
      (mem_sphere_zero_iff_norm.mp w.2)
  rw [hset, prob_abs_inner_ge_uniformSphere hn (unitAxis_norm_eq_one hr hp hδ hcx) hs0 hs1,
    coneParamQ_def]

/-- Projective double-cone separation probability for the double cone touching `Metric.ball c r`
and `Metric.ball x p`. -/
theorem prob_mem_doubleCone_coneVertex_uniformSphere {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hω₀0 : ‖x - c‖⁻¹ • (x - c) ≠ 0 := unitAxis_ne_zero hr hp hδ hcx) :
    (weightMeasure n).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          Projectivization.mk ℝ w.1
              (norm_ne_zero_iff.mp
                (by rw [mem_sphere_zero_iff_norm.mp w.2]; exact one_ne_zero)) ∈
            doubleCone (Projectivization.mk ℝ (‖x - c‖⁻¹ • (x - c)) hω₀0)
              (Real.pi / 2 - Real.arcsin ((p + r) / (p + r + δ)))} =
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) := by
  have hden : 0 < p + r + δ := by linarith
  have hs0 : 0 ≤ (p + r) / (p + r + δ) := by positivity
  have hs1 : (p + r) / (p + r + δ) ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hφ_nonneg : 0 ≤ Real.arcsin ((p + r) / (p + r + δ)) := Real.arcsin_nonneg.mpr hs0
  have hφ_le : Real.arcsin ((p + r) / (p + r + δ)) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  rw [prob_mem_doubleCone_uniformSphere hn (unitAxis_norm_eq_one hr hp hδ hcx)
      (by linarith) (by linarith),
    Real.sin_pi_div_two_sub, cos_sq_arcsin_eq_coneParamQ hr hp hδ]

/-- Probability under `weightMeasure n` that there exists a real bias `b` for which `H[w; b]`
strictly separates `Metric.ball c r` and `Metric.ball x p`. -/
theorem prob_exists_bias_separates_eq {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ) :
    (weightMeasure n).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ∃ b : ℝ, Separates w.1 b c r x p} =
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) := by
  have hset :
      {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ∃ b : ℝ, Separates w.1 b c r x p} =
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          Separates w.1 ⟪w.1, coneVertex c x r p⟫_ℝ c r x p} := by
    ext w
    exact exists_separates_iff_separates_coneVertex hr hp hδ hcx
      (mem_sphere_zero_iff_norm.mp w.2)
  rw [hset, prob_separates_coneVertex_eq hn hr hp hδ hcx]

/-- Probability under `weightMeasure n` that there exists a bounded bias `b ∈ Set.Icc (-k) k`
for which `H[w; b]` strictly separates `Metric.ball c r` and `Metric.ball x p`, whenever
`max ‖c‖ ‖x‖ ≤ k`. -/
theorem prob_exists_bias_mem_Icc_separates_eq {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    (weightMeasure n).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          ∃ b ∈ Set.Icc (-k) k, Separates w.1 b c r x p} =
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) := by
  have hset :
      {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        ∃ b ∈ Set.Icc (-k) k, Separates w.1 b c r x p} =
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          ∃ b : ℝ, Separates w.1 b c r x p} := by
    ext w
    exact exists_mem_Icc_separates_iff (mem_sphere_zero_iff_norm.mp w.2) hr hp hk
  rw [hset, prob_exists_bias_separates_eq hn hr hp hδ hcx]

/-- Probability under `weightMeasure n` that the projective hyperplane
`H[wℝ, ⟪w, coneVertex c x r p⟫_ℝ • w]` strictly separates `Metric.ball c r` and
`Metric.ball x p`. -/
theorem prob_projHyperplane_coneVertex_separates_eq {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ) :
    (weightMeasure n).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          ProjSeparates
            (Projectivization.mk ℝ w.1
              (norm_ne_zero_iff.mp
                (by rw [mem_sphere_zero_iff_norm.mp w.2]; exact one_ne_zero)))
            (⟪w.1, coneVertex c x r p⟫_ℝ • w.1) c r x p} =
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) := by
  have hset :
      {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        ProjSeparates
          (Projectivization.mk ℝ w.1
            (norm_ne_zero_iff.mp
              (by rw [mem_sphere_zero_iff_norm.mp w.2]; exact one_ne_zero)))
          (⟪w.1, coneVertex c x r p⟫_ℝ • w.1) c r x p} =
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          Separates w.1 ⟪w.1, coneVertex c x r p⟫_ℝ c r x p} := by
    ext w
    have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    exact projSeparates_mk_smul_iff hw (norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero))
  rw [hset, prob_separates_coneVertex_eq hn hr hp hδ hcx]

/-- Combined three-way equality for random weights: the probability that some bias separates the
two balls equals `TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ)`,
which in turn equals the separation probability of `H[wℝ, ⟪w, coneVertex c x r p⟫_ℝ • w]`. -/
theorem prob_random_weights_chain {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ) :
    (weightMeasure n).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ∃ b : ℝ, Separates w.1 b c r x p} =
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) ∧
    TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) =
      (weightMeasure n).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          ProjSeparates
            (Projectivization.mk ℝ w.1
              (norm_ne_zero_iff.mp
                (by rw [mem_sphere_zero_iff_norm.mp w.2]; exact one_ne_zero)))
            (⟪w.1, coneVertex c x r p⟫_ℝ • w.1) c r x p} :=
  ⟨prob_exists_bias_separates_eq hn hr hp hδ hcx,
    (prob_projHyperplane_coneVertex_separates_eq hn hr hp hδ hcx).symm⟩

/-- Combined three-way equality for random weights with bias restricted to `Set.Icc (-k) k`
when `max ‖c‖ ‖x‖ ≤ k`. -/
theorem prob_random_weights_mem_Icc_chain {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    (weightMeasure n).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          ∃ b ∈ Set.Icc (-k) k, Separates w.1 b c r x p} =
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) ∧
    TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) =
      (weightMeasure n).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          ProjSeparates
            (Projectivization.mk ℝ w.1
              (norm_ne_zero_iff.mp
                (by rw [mem_sphere_zero_iff_norm.mp w.2]; exact one_ne_zero)))
            (⟪w.1, coneVertex c x r p⟫_ℝ • w.1) c r x p} :=
  ⟨prob_exists_bias_mem_Icc_separates_eq hn hr hp hδ hcx hk,
    (prob_projHyperplane_coneVertex_separates_eq hn hr hp hδ hcx).symm⟩

/-- The random-weight separation probability is strictly positive when `2 ≤ n` and
`0 < r, p, δ`. -/
theorem prob_exists_bias_separates_pos {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ) :
    0 < (weightMeasure n).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          ∃ b : ℝ, Separates w.1 b c r x p} := by
  rw [prob_exists_bias_separates_eq hn hr hp hδ hcx,
    TauCeti.regularizedIncompleteBeta_pos_iff (beta_shape_pos hn) beta_one_half_pos]
  exact coneParamQ_pos hr hp hδ

/-- The random-weight separation probability is strictly less than `1` when `2 ≤ n` and
`0 < r, p, δ`. -/
theorem prob_exists_bias_separates_lt_one {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ) :
    (weightMeasure n).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ∃ b : ℝ, Separates w.1 b c r x p} <
      1 := by
  rw [prob_exists_bias_separates_eq hn hr hp hδ hcx,
    TauCeti.regularizedIncompleteBeta_lt_one_iff (beta_shape_pos hn) beta_one_half_pos]
  exact coneParamQ_lt_one hr hp hδ

end RandomWeights

/-! ### 4. General Random-Variable (`HasLaw`) Forms -/

section HasLawForms

private lemma measurableSet_sphere_abs_inner_ge {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    MeasurableSet
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | t ≤ |⟪u.1, v⟫_ℝ|} := by
  change MeasurableSet
    ((fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ |⟪u.1, v⟫_ℝ|) ⁻¹' Set.Ici t)
  exact measurableSet_Ici.preimage (by fun_prop)

/-- Random-variable spherical cap / two-sided inner-product tail probability for any `w` with
`HasLaw w (weightMeasure n) P`. -/
theorem prob_hasLaw_abs_inner_ge {n : ℕ} (hn : 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hw : HasLaw w (weightMeasure n) P)
    {ω₀ : EuclideanSpace ℝ (Fin n)} (hω₀ : ‖ω₀‖ = 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    P.real {ω | s ≤ |⟪(w ω).1, ω₀⟫_ℝ|} =
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (1 - s ^ 2) := by
  rw [hw.measureReal_eq (measurableSet_sphere_abs_inner_ge ω₀ s),
    prob_abs_inner_ge_uniformSphere hn hω₀ hs0 hs1]

/-- Random-variable double-cone probability for any `w` with `HasLaw w (weightMeasure n) P`. -/
theorem prob_hasLaw_mem_doubleCone {n : ℕ} (hn : 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hw : HasLaw w (weightMeasure n) P)
    {u₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : ‖u₀‖ = 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / 2) :
    P.real
        {ω |
          Projectivization.mk ℝ (w ω).1
              (norm_ne_zero_iff.mp
                (by rw [mem_sphere_zero_iff_norm.mp (w ω).2]; exact one_ne_zero)) ∈
            doubleCone
              (Projectivization.mk ℝ u₀
                (norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero)))
              α} =
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (Real.sin α ^ 2) := by
  have hα_Icc : α ∈ Set.Icc 0 Real.pi := ⟨hα0, hα1.trans (half_le_self Real.pi_pos.le)⟩
  have hset :
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        Projectivization.mk ℝ u.1
            (norm_ne_zero_iff.mp
              (by rw [mem_sphere_zero_iff_norm.mp u.2]; exact one_ne_zero)) ∈
          doubleCone
            (Projectivization.mk ℝ u₀
              (norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero)))
            α} =
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | Real.cos α ≤ |⟪u.1, u₀⟫_ℝ|} := by
    ext u
    exact mem_doubleCone_iff_abs_inner_ge hu₀ (mem_sphere_zero_iff_norm.mp u.2) hα_Icc
  have hmeas :
      MeasurableSet
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          Projectivization.mk ℝ u.1
              (norm_ne_zero_iff.mp
                (by rw [mem_sphere_zero_iff_norm.mp u.2]; exact one_ne_zero)) ∈
            doubleCone
              (Projectivization.mk ℝ u₀
                (norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero)))
              α} := by
    rw [hset]
    exact measurableSet_sphere_abs_inner_ge u₀ (Real.cos α)
  rw [hw.measureReal_eq hmeas, prob_mem_doubleCone_uniformSphere hn hu₀ hα0 hα1]

/-- General random-variable form of the random-weights separation probability: for any `w` with
`HasLaw w (weightMeasure n) P`, the probability that there exists a real bias `b` separating
`Metric.ball c r` and `Metric.ball x p` equals
`TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ)`. -/
theorem prob_hasLaw_exists_bias_separates_eq {n : ℕ} (hn : 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hw : HasLaw w (weightMeasure n) P)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ) :
    P.real {ω | ∃ b : ℝ, Separates (w ω).1 b c r x p} =
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) := by
  have hset :
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ∃ b : ℝ, Separates u.1 b c r x p} =
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | p + r ≤ |⟪u.1, x - c⟫_ℝ|} := by
    ext u
    exact exists_separates_iff_abs_inner_ge (mem_sphere_zero_iff_norm.mp u.2) hr hp
  have hmeas :
      MeasurableSet
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          ∃ b : ℝ, Separates u.1 b c r x p} := by
    rw [hset]
    exact measurableSet_sphere_abs_inner_ge (x - c) (p + r)
  rw [hw.measureReal_eq hmeas, prob_exists_bias_separates_eq hn hr hp hδ hcx]

/-- General random-variable form with bias restricted to `Set.Icc (-k) k` when
`max ‖c‖ ‖x‖ ≤ k`. -/
theorem prob_hasLaw_exists_bias_mem_Icc_separates_eq {n : ℕ} (hn : 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hw : HasLaw w (weightMeasure n) P)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    P.real {ω | ∃ b ∈ Set.Icc (-k) k, Separates (w ω).1 b c r x p} =
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) := by
  have hset :
      {ω | ∃ b ∈ Set.Icc (-k) k, Separates (w ω).1 b c r x p} =
        {ω | ∃ b : ℝ, Separates (w ω).1 b c r x p} := by
    ext ω
    exact exists_mem_Icc_separates_iff (mem_sphere_zero_iff_norm.mp (w ω).2) hr hp hk
  rw [hset, prob_hasLaw_exists_bias_separates_eq hn hw hr hp hδ hcx]

/-- General random-variable form for the projective hyperplane
`H[wℝ, ⟪w, coneVertex c x r p⟫_ℝ • w]`. -/
theorem prob_hasLaw_projHyperplane_coneVertex_separates_eq {n : ℕ} (hn : 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hw : HasLaw w (weightMeasure n) P)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ) :
    P.real
        {ω |
          ProjSeparates
            (Projectivization.mk ℝ (w ω).1
              (norm_ne_zero_iff.mp
                (by rw [mem_sphere_zero_iff_norm.mp (w ω).2]; exact one_ne_zero)))
            (⟪(w ω).1, coneVertex c x r p⟫_ℝ • (w ω).1) c r x p} =
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) := by
  have hset :
      {ω |
        ProjSeparates
          (Projectivization.mk ℝ (w ω).1
            (norm_ne_zero_iff.mp
              (by rw [mem_sphere_zero_iff_norm.mp (w ω).2]; exact one_ne_zero)))
          (⟪(w ω).1, coneVertex c x r p⟫_ℝ • (w ω).1) c r x p} =
        {ω | ∃ b : ℝ, Separates (w ω).1 b c r x p} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hw_norm : ‖(w ω).1‖ = 1 := mem_sphere_zero_iff_norm.mp (w ω).2
    rw [projSeparates_mk_smul_iff hw_norm
      (norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero))]
    exact (exists_separates_iff_separates_coneVertex hr hp hδ hcx hw_norm).symm
  rw [hset, prob_hasLaw_exists_bias_separates_eq hn hw hr hp hδ hcx]

/-- Combined three-way equality for any random unit weight vector `w` with
`HasLaw w (weightMeasure n) P`. -/
theorem prob_hasLaw_random_weights_chain {n : ℕ} (hn : 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hw : HasLaw w (weightMeasure n) P)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ) :
    P.real {ω | ∃ b : ℝ, Separates (w ω).1 b c r x p} =
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) ∧
    TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) =
      P.real
        {ω |
          ProjSeparates
            (Projectivization.mk ℝ (w ω).1
              (norm_ne_zero_iff.mp
                (by rw [mem_sphere_zero_iff_norm.mp (w ω).2]; exact one_ne_zero)))
            (⟪(w ω).1, coneVertex c x r p⟫_ℝ • (w ω).1) c r x p} :=
  ⟨prob_hasLaw_exists_bias_separates_eq hn hw hr hp hδ hcx,
    (prob_hasLaw_projHyperplane_coneVertex_separates_eq hn hw hr hp hδ hcx).symm⟩

/-- Combined three-way equality for any random unit weight vector `w` with
`HasLaw w (weightMeasure n) P` and bias restricted to `Set.Icc (-k) k` when
`max ‖c‖ ‖x‖ ≤ k`. -/
theorem prob_hasLaw_random_weights_mem_Icc_chain {n : ℕ} (hn : 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hw : HasLaw w (weightMeasure n) P)
    {c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    P.real {ω | ∃ b ∈ Set.Icc (-k) k, Separates (w ω).1 b c r x p} =
      TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) ∧
    TauCeti.regularizedIncompleteBeta ((n - 1 : ℝ) / 2) (1 / 2) (coneParamQ r p δ) =
      P.real
        {ω |
          ProjSeparates
            (Projectivization.mk ℝ (w ω).1
              (norm_ne_zero_iff.mp
                (by rw [mem_sphere_zero_iff_norm.mp (w ω).2]; exact one_ne_zero)))
            (⟪(w ω).1, coneVertex c x r p⟫_ℝ • (w ω).1) c r x p} :=
  ⟨prob_hasLaw_exists_bias_mem_Icc_separates_eq hn hw hr hp hδ hcx hk,
    (prob_hasLaw_projHyperplane_coneVertex_separates_eq hn hw hr hp hδ hcx).symm⟩

end HasLawForms

end Papers.arxiv_2505_10470
