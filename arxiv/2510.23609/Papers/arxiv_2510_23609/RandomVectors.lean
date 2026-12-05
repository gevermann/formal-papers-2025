module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rami Luisto, "A short survey on almost orthogonal vectors in a few specific large dimensions",
arXiv:2510.23609 (v1), https://arxiv.org/abs/2510.23609v1. Original paper copyright (c) 2025 Rami
Luisto, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2510_23609.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Random Unit-Vector Cosine Similarity Moments and Equatorial Concentration

This module formalizes the uniform random unit-vector cosine similarity moments, discrepancy
counterexamples, and high-dimensional equatorial concentration of measure from Sections 3.3, 4,
and 5.1.1 of Rami Luisto, *A short survey on almost orthogonal vectors in a few specific large
dimensions* (`arXiv:2510.23609v1`), proved under standard Lean axioms:

1. **Fixed-direction cosine similarity moments on `S^{d - 1}` (`d ≥ 2`)**: for any fixed unit
   vector `u : sphere (0 : E) 1` under `uniformSphereMeasure E`, the expected signed inner product
   `∫ x, ⟪u, x⟫` is `0` (hence `≠ 1 / √d`), the mean squared inner product `∫ x, ⟪u, x⟫ ^ 2` is
   `1 / d` (with root-mean-square `1 / √d`), and the expected absolute inner product
   `∫ x, |⟪u, x⟫|` equals `Γ(d / 2) / (√π * Γ((d + 1) / 2)) < 1 / √d`.
2. **Two-independent-random-unit-vector cosine similarity moments**: under the product measure
   `(uniformSphereMeasure E).prod (uniformSphereMeasure E)` in dimension `d ≥ 2`, the expected
   signed `cosineSimilarity` vanishes (`≠ 1 / √d`), the mean squared `cosineSimilarity` equals
   `1 / d` (so its square root is `1 / √d`), and the expected absolute `cosineSimilarity` equals
   `Γ(d / 2) / (√π * Γ((d + 1) / 2)) < 1 / √d`.
3. **High-dimensional equatorial concentration of measure**: for every `δ > 0`, the uniform sphere
   measure of `{x ∈ S^{d - 1} | δ ≤ |⟪u, x⟫|}` (and likewise the product sphere measure of
   `{(x, y) | δ ≤ |cosineSimilarity x y|}`) is at most `1 / (d * δ ^ 2)`, hence converges to `0`
   as `n → ∞` on `EuclideanSpace ℝ (Fin (n + 1))` (and `EuclideanSpace ℝ (Fin n)`).

## Main declarations

* `Papers.arxiv_2510_23609.integral_inner_uniformSphereMeasure_eq_zero`,
  `Papers.arxiv_2510_23609.integral_inner_sq_uniformSphereMeasure_eq_inv_dim`,
  `Papers.arxiv_2510_23609.sqrt_integral_inner_sq_uniformSphereMeasure_eq`,
  `Papers.arxiv_2510_23609.integral_abs_inner_uniformSphereMeasure_eq`,
  `Papers.arxiv_2510_23609.integral_inner_uniformSphereMeasure_ne_inv_sqrt_dim`,
  `Papers.arxiv_2510_23609.integral_abs_inner_uniformSphereMeasure_lt_inv_sqrt_dim`
* `Papers.arxiv_2510_23609.integral_cosineSimilarity_prod_uniformSphereMeasure_eq_zero`,
  `Papers.arxiv_2510_23609.integral_cosineSimilarity_sq_prod_uniformSphereMeasure_eq_inv_dim`,
  `Papers.arxiv_2510_23609.sqrt_integral_cosineSimilarity_sq_prod_uniformSphereMeasure_eq`,
  `Papers.arxiv_2510_23609.integral_abs_cosineSimilarity_prod_uniformSphereMeasure_eq`,
`Papers.arxiv_2510_23609.integral_cosineSimilarity_prod_uniformSphereMeasure_ne_inv_sqrt_dim`,
`Papers.arxiv_2510_23609.integral_abs_cosineSimilarity_prod_uniformSphereMeasure_lt_inv_sqrt_dim`
* `Papers.arxiv_2510_23609.uniformSphereMeasure_abs_inner_ge_le`,
  `Papers.arxiv_2510_23609.tendsto_uniformSphereMeasure_abs_inner_ge_zero`,
  `Papers.arxiv_2510_23609.tendsto_uniformSphereMeasure_abs_inner_firstBasis_ge_zero`,
  `Papers.arxiv_2510_23609.prod_uniformSphereMeasure_abs_cosineSimilarity_ge_le`,
  `Papers.arxiv_2510_23609.tendsto_prod_uniformSphereMeasure_abs_cosineSimilarity_ge_zero`

## Source correspondence

* `main.tex` (`arXiv:2510.23609v1`):
  - Section 3.3 (`\label{sec:highandlow}`, lines 566–573): concentration of measure of the unit
    sphere near the equator in high dimensions (`uniformSphereMeasure_abs_inner_ge_le`,
    `tendsto_uniformSphereMeasure_abs_inner_ge_zero`).
  - Section 4 (`\label{sec:math_bounds_to_ao}`, lines 588–599) and Section 5.1.1 (lines 802–809):
    cosine similarity distribution, moments, and equatorial concentration of randomly sampled unit
    vectors (`integral_inner_uniformSphereMeasure_eq_zero`,
    `integral_inner_sq_uniformSphereMeasure_eq_inv_dim`,
    `sqrt_integral_inner_sq_uniformSphereMeasure_eq`,
    `integral_abs_inner_uniformSphereMeasure_eq`,
    `integral_cosineSimilarity_prod_uniformSphereMeasure_eq_zero`,
    `integral_cosineSimilarity_sq_prod_uniformSphereMeasure_eq_inv_dim`,
    `sqrt_integral_cosineSimilarity_sq_prod_uniformSphereMeasure_eq`,
    `integral_abs_cosineSimilarity_prod_uniformSphereMeasure_eq`,
    `prod_uniformSphereMeasure_abs_cosineSimilarity_ge_le`,
    `tendsto_prod_uniformSphereMeasure_abs_cosineSimilarity_ge_zero`).

## Formalization notes

* Section 4 (line 598) and Section 5.1.1 (line 804) state that the expected value of the cosine
  similarity of two random `n`-dimensional unit vectors is `1 / √n`. In dimension `d ≥ 2`, the
  expected signed cosine similarity is `0 ≠ 1 / √d`
  (`integral_inner_uniformSphereMeasure_ne_inv_sqrt_dim`,
  `integral_cosineSimilarity_prod_uniformSphereMeasure_ne_inv_sqrt_dim`), the expected absolute
  cosine similarity is `Γ(d / 2) / (√π * Γ((d + 1) / 2)) < 1 / √d`
  (`integral_abs_inner_uniformSphereMeasure_lt_inv_sqrt_dim`,
  `integral_abs_cosineSimilarity_prod_uniformSphereMeasure_lt_inv_sqrt_dim`), and `1 / √d` is the
  root-mean-square cosine similarity
  (`sqrt_integral_cosineSimilarity_sq_prod_uniformSphereMeasure_eq`).
  See `Papers/arxiv_2510_23609/README.md`.
-/

public section

namespace Papers.arxiv_2510_23609

open MeasureTheory ProbabilityTheory Metric Set Real Filter TauCeti.Probability
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

section FixedDirectionMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_comp_inner_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E)
    (u : sphere (0 : E) 1) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x : sphere (0 : E) 1, g ⟪(u : E), (x : E)⟫ ∂(uniformSphereMeasure E) =
      ∫ z : ℝ, g z ∂((betaMeasure (((Module.finrank ℝ E : ℝ) - 1) / 2)
        (((Module.finrank ℝ E : ℝ) - 1) / 2)).map (fun x : ℝ ↦ -1 + 2 * x)) := by
  have h1 : ∫ x : sphere (0 : E) 1, g ⟪(u : E), (x : E)⟫ ∂(uniformSphereMeasure E) =
      ∫ z : ℝ, g z ∂((uniformSphereMeasure E).map
        (fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫)) := by
    rw [integral_map (by fun_prop) hg.aestronglyMeasurable]
  rw [h1, map_inner_uniformSphereMeasure hd (u : E), norm_eq_of_mem_sphere u]
  simp only [one_mul]

/-- Under `uniformSphereMeasure E` in dimension `d ≥ 2`, the expected signed inner product
`∫ x, ⟪u, x⟫` with any fixed unit vector `u` is `0`. -/
theorem integral_inner_uniformSphereMeasure_eq_zero (hd : 2 ≤ Module.finrank ℝ E)
    (u : sphere (0 : E) 1) :
    ∫ x : sphere (0 : E) 1, ⟪(u : E), (x : E)⟫ ∂(uniformSphereMeasure E) = 0 := by
  set d : ℕ := Module.finrank ℝ E
  have ha : 0 < ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    linarith
  rw [integral_comp_inner_uniformSphereMeasure hd u (g := fun z ↦ z) continuous_id]
  simpa using integral_pow_mul_one_sub_sq_rpow_map_centered_betaMeasure ha (r := 0) (by linarith) 1

/-- Under `uniformSphereMeasure E` in dimension `d ≥ 2`, the mean squared inner product
`∫ x, ⟪u, x⟫ ^ 2` with any fixed unit vector `u` is `1 / d`. -/
theorem integral_inner_sq_uniformSphereMeasure_eq_inv_dim (hd : 2 ≤ Module.finrank ℝ E)
    (u : sphere (0 : E) 1) :
    ∫ x : sphere (0 : E) 1, ⟪(u : E), (x : E)⟫ ^ 2 ∂(uniformSphereMeasure E) =
      1 / (Module.finrank ℝ E : ℝ) := by
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have ha : 0 < ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    linarith
  rw [integral_comp_inner_uniformSphereMeasure hd u (continuous_pow 2)]
  have hm := integral_pow_mul_one_sub_sq_rpow_map_centered_betaMeasure ha (r := 0) (by linarith) 2
  simp only [Real.rpow_zero, mul_one, add_zero, even_two, ↓reduceIte, Nat.cast_ofNat] at hm
  rw [hm]
  have hbeta_step : ProbabilityTheory.beta ((2 + 1) / 2) (((d : ℝ) - 1) / 2) =
      (1 / 2) / ((1 / 2) + ((d : ℝ) - 1) / 2) *
        ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2) := by
    have hstep := ProbabilityTheory.beta_add_one_left (a := (1 / 2 : ℝ)) (b := ((d : ℝ) - 1) / 2)
      (by norm_num) (by linarith)
    rwa [show (1 / 2 : ℝ) + 1 = (2 + 1) / 2 by norm_num] at hstep
  rw [hbeta_step, mul_div_cancel_right₀ _ (ProbabilityTheory.beta_pos (by norm_num) ha).ne',
    show (1 / 2 : ℝ) + ((d : ℝ) - 1) / 2 = (d : ℝ) / 2 by ring]
  field_simp [hd_pos.ne']

/-- Under `uniformSphereMeasure E` in dimension `d ≥ 2`, the root-mean-square inner product
`√(∫ x, ⟪u, x⟫ ^ 2)` with any fixed unit vector `u` equals `1 / √d`. -/
theorem sqrt_integral_inner_sq_uniformSphereMeasure_eq (hd : 2 ≤ Module.finrank ℝ E)
    (u : sphere (0 : E) 1) :
    Real.sqrt (∫ x : sphere (0 : E) 1, ⟪(u : E), (x : E)⟫ ^ 2 ∂(uniformSphereMeasure E)) =
      1 / Real.sqrt (Module.finrank ℝ E : ℝ) := by
  rw [integral_inner_sq_uniformSphereMeasure_eq_inv_dim hd u, Real.sqrt_div zero_le_one,
    Real.sqrt_one]

/-- Under `uniformSphereMeasure E` in dimension `d ≥ 2`, the expected absolute inner product
`∫ x, |⟪u, x⟫|` with any fixed unit vector `u` equals `Γ(d / 2) / (√π * Γ((d + 1) / 2))`. -/
theorem integral_abs_inner_uniformSphereMeasure_eq (hd : 2 ≤ Module.finrank ℝ E)
    (u : sphere (0 : E) 1) :
    ∫ x : sphere (0 : E) 1, |⟪(u : E), (x : E)⟫| ∂(uniformSphereMeasure E) =
      Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2)) := by
  set d : ℕ := Module.finrank ℝ E
  have ha : 0 < ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    linarith
  rw [integral_comp_inner_uniformSphereMeasure hd u continuous_abs]
  have hm := integral_abs_rpow_mul_one_sub_sq_rpow_map_centered_betaMeasure ha
    (q := 1) (r := 0) (by norm_num) (by linarith)
  simp only [Real.rpow_one, Real.rpow_zero, mul_one, add_zero] at hm
  rw [hm, ProbabilityTheory.beta, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
    show (1 + 1 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, one_mul,
    show (1 : ℝ) + ((d : ℝ) - 1) / 2 = ((d : ℝ) + 1) / 2 by ring,
    show (1 / 2 : ℝ) + ((d : ℝ) - 1) / 2 = (d : ℝ) / 2 by ring]
  have hga : Real.Gamma (((d : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hgd : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgd1 : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

/-- Under `uniformSphereMeasure E` in dimension `d ≥ 2`, the expected signed inner product with
any fixed unit vector `u` vanishes and is therefore distinct from `1 / √d`. -/
theorem integral_inner_uniformSphereMeasure_ne_inv_sqrt_dim (hd : 2 ≤ Module.finrank ℝ E)
    (u : sphere (0 : E) 1) :
    ∫ x : sphere (0 : E) 1, ⟪(u : E), (x : E)⟫ ∂(uniformSphereMeasure E) ≠
      1 / Real.sqrt (Module.finrank ℝ E : ℝ) := by
  rw [integral_inner_uniformSphereMeasure_eq_zero hd u]
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  exact (div_pos one_pos (Real.sqrt_pos.mpr hd_pos)).ne

/-- Under `uniformSphereMeasure E` in dimension `d ≥ 2`, the expected absolute inner product
`∫ x, |⟪u, x⟫|` with any fixed unit vector `u` is strictly less than `1 / √d`. -/
theorem integral_abs_inner_uniformSphereMeasure_lt_inv_sqrt_dim
    (hd : 2 ≤ Module.finrank ℝ E) (u : sphere (0 : E) 1) :
    ∫ x : sphere (0 : E) 1, |⟪(u : E), (x : E)⟫| ∂(uniformSphereMeasure E) <
      1 / Real.sqrt (Module.finrank ℝ E : ℝ) := by
  rw [integral_abs_inner_uniformSphereMeasure_eq hd u]
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hgd : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hgd1 : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  rw [div_lt_div_iff₀ (mul_pos hpi hgd1) hsd, one_mul]
  have hsq_lt : (Real.Gamma ((d : ℝ) / 2) * Real.sqrt (d : ℝ)) ^ 2 <
      (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 1) / 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le, Real.sq_sqrt Real.pi_pos.le]
    rcases (by omega : d = 2 ∨ 3 ≤ d) with hd2 | hd3
    · rw [hd2]
      have hg32 : Real.Gamma ((((2 : ℕ) : ℝ) + 1) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
        rw [show ((((2 : ℕ) : ℝ) + 1) / 2) = (1 / 2 : ℝ) + 1 by norm_num,
          Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
      rw [show Real.Gamma (((2 : ℕ) : ℝ) / 2) = 1 by norm_num [Real.Gamma_one], hg32,
        mul_pow, Real.sq_sqrt Real.pi_pos.le]
      norm_num
      nlinarith [Real.pi_gt_three]
    · have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      have hs : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
      have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hs
        (by positivity : (0 : ℝ) < ((d : ℝ) + 1) / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      rw [show (1 / 2 : ℝ) * (((d : ℝ) - 1) / 2) + (1 / 2 : ℝ) * (((d : ℝ) + 1) / 2) =
          (d : ℝ) / 2 by ring] at hconv
      have hconv_sq : Real.Gamma ((d : ℝ) / 2) ^ 2 ≤
          Real.Gamma (((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2) := by
        have h1 : Real.Gamma ((d : ℝ) / 2) ^ 2 ≤
            (Real.Gamma (((d : ℝ) - 1) / 2) ^ (1 / 2 : ℝ) *
              Real.Gamma (((d : ℝ) + 1) / 2) ^ (1 / 2 : ℝ)) ^ 2 := by nlinarith [hgd]
        rwa [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (Real.Gamma_pos_of_pos hs).le, Real.sq_sqrt hgd1.le] at h1
      have hrec : Real.Gamma (((d : ℝ) + 1) / 2) =
          (((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) - 1) / 2) := by
        rw [show (((d : ℝ) + 1) / 2) = (((d : ℝ) - 1) / 2) + 1 by ring,
          Real.Gamma_add_one hs.ne']
      have hstep : (((d : ℝ) - 1) / 2) * Real.Gamma ((d : ℝ) / 2) ^ 2 ≤
          Real.Gamma (((d : ℝ) + 1) / 2) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hconv_sq hs.le
        nlinarith [hrec]
      have hpi_d : (d : ℝ) < Real.pi * (((d : ℝ) - 1) / 2) := by nlinarith [Real.pi_gt_three]
      have hmul_lt : Real.Gamma ((d : ℝ) / 2) ^ 2 * (d : ℝ) <
          Real.pi * ((((d : ℝ) - 1) / 2) * Real.Gamma ((d : ℝ) / 2) ^ 2) := by
        nlinarith [sq_pos_of_pos hgd]
      nlinarith [Real.pi_pos]
  nlinarith [mul_pos hgd hsd, mul_pos hpi hgd1]

end FixedDirectionMoments

section TwoRandomVectors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_comp_inner_prod_uniformSphereMeasure {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ g ⟪(p.1 : E), (p.2 : E)⟫)
      ((uniformSphereMeasure E).prod (uniformSphereMeasure E)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image hg.norm |>.bddAbove
  have hcont : Continuous (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
      g ⟪(p.1 : E), (p.2 : E)⟫) := by fun_prop
  refine (integrable_const C).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ hC ⟨⟪(p.1 : E), (p.2 : E)⟫, ?_, rfl⟩)
  rw [Set.mem_Icc, ← abs_le]
  calc |⟪(p.1 : E), (p.2 : E)⟫|
      ≤ ‖(p.1 : E)‖ * ‖(p.2 : E)‖ := abs_real_inner_le_norm (p.1 : E) (p.2 : E)
    _ = 1 := by rw [norm_eq_of_mem_sphere p.1, norm_eq_of_mem_sphere p.2, mul_one]

private lemma integral_comp_cosineSimilarity_prod_uniformSphereMeasure
    (hd : 2 ≤ Module.finrank ℝ E) {g : ℝ → ℝ} (hg : Continuous g) {c : ℝ}
    (hc : ∀ u : sphere (0 : E) 1,
      ∫ x : sphere (0 : E) 1, g ⟪(u : E), (x : E)⟫ ∂(uniformSphereMeasure E) = c) :
    ∫ p : sphere (0 : E) 1 × sphere (0 : E) 1,
      g (cosineSimilarity (p.1 : E) (p.2 : E))
        ∂((uniformSphereMeasure E).prod (uniformSphereMeasure E)) = c := by
  have hnt : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega : 0 < Module.finrank ℝ E)
  have heq : (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
        g (cosineSimilarity (p.1 : E) (p.2 : E))) =
      fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ g ⟪(p.1 : E), (p.2 : E)⟫ := by
    ext p
    rw [cosineSimilarity_of_norm_eq_one (norm_eq_of_mem_sphere p.1) (norm_eq_of_mem_sphere p.2)]
  rw [heq, MeasureTheory.integral_prod _ (integrable_comp_inner_prod_uniformSphereMeasure hg)]
  simp [hc]

/-- For two independent uniform random unit vectors in dimension `d ≥ 2`, the expected signed
cosine similarity vanishes. -/
theorem integral_cosineSimilarity_prod_uniformSphereMeasure_eq_zero
    (hd : 2 ≤ Module.finrank ℝ E) :
    ∫ p : sphere (0 : E) 1 × sphere (0 : E) 1,
      cosineSimilarity (p.1 : E) (p.2 : E)
        ∂((uniformSphereMeasure E).prod (uniformSphereMeasure E)) = 0 :=
  integral_comp_cosineSimilarity_prod_uniformSphereMeasure hd (g := id) continuous_id
    (integral_inner_uniformSphereMeasure_eq_zero hd)

/-- For two independent uniform random unit vectors in dimension `d ≥ 2`, the mean squared cosine
similarity equals `1 / d`. -/
theorem integral_cosineSimilarity_sq_prod_uniformSphereMeasure_eq_inv_dim
    (hd : 2 ≤ Module.finrank ℝ E) :
    ∫ p : sphere (0 : E) 1 × sphere (0 : E) 1,
      cosineSimilarity (p.1 : E) (p.2 : E) ^ 2
        ∂((uniformSphereMeasure E).prod (uniformSphereMeasure E)) =
      1 / (Module.finrank ℝ E : ℝ) :=
  integral_comp_cosineSimilarity_prod_uniformSphereMeasure hd (continuous_pow 2)
    (integral_inner_sq_uniformSphereMeasure_eq_inv_dim hd)

/-- For two independent uniform random unit vectors in dimension `d ≥ 2`, the root-mean-square
cosine similarity equals `1 / √d`. -/
theorem sqrt_integral_cosineSimilarity_sq_prod_uniformSphereMeasure_eq
    (hd : 2 ≤ Module.finrank ℝ E) :
    Real.sqrt (∫ p : sphere (0 : E) 1 × sphere (0 : E) 1,
      cosineSimilarity (p.1 : E) (p.2 : E) ^ 2
        ∂((uniformSphereMeasure E).prod (uniformSphereMeasure E))) =
      1 / Real.sqrt (Module.finrank ℝ E : ℝ) := by
  rw [integral_cosineSimilarity_sq_prod_uniformSphereMeasure_eq_inv_dim hd,
    Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- For two independent uniform random unit vectors in dimension `d ≥ 2`, the expected absolute
cosine similarity equals `Γ(d / 2) / (√π * Γ((d + 1) / 2))`. -/
theorem integral_abs_cosineSimilarity_prod_uniformSphereMeasure_eq
    (hd : 2 ≤ Module.finrank ℝ E) :
    ∫ p : sphere (0 : E) 1 × sphere (0 : E) 1,
      |cosineSimilarity (p.1 : E) (p.2 : E)|
        ∂((uniformSphereMeasure E).prod (uniformSphereMeasure E)) =
      Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2)) :=
  integral_comp_cosineSimilarity_prod_uniformSphereMeasure hd continuous_abs
    (integral_abs_inner_uniformSphereMeasure_eq hd)

/-- For two independent uniform random unit vectors in dimension `d ≥ 2`, the expected signed
cosine similarity vanishes and is therefore distinct from `1 / √d`. -/
theorem integral_cosineSimilarity_prod_uniformSphereMeasure_ne_inv_sqrt_dim
    (hd : 2 ≤ Module.finrank ℝ E) :
    ∫ p : sphere (0 : E) 1 × sphere (0 : E) 1,
      cosineSimilarity (p.1 : E) (p.2 : E)
        ∂((uniformSphereMeasure E).prod (uniformSphereMeasure E)) ≠
      1 / Real.sqrt (Module.finrank ℝ E : ℝ) := by
  rw [integral_cosineSimilarity_prod_uniformSphereMeasure_eq_zero hd]
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  exact (div_pos one_pos (Real.sqrt_pos.mpr hd_pos)).ne

/-- For two independent uniform random unit vectors in dimension `d ≥ 2`, the expected absolute
cosine similarity is strictly less than `1 / √d`. -/
theorem integral_abs_cosineSimilarity_prod_uniformSphereMeasure_lt_inv_sqrt_dim
    (hd : 2 ≤ Module.finrank ℝ E) :
    ∫ p : sphere (0 : E) 1 × sphere (0 : E) 1,
      |cosineSimilarity (p.1 : E) (p.2 : E)|
        ∂((uniformSphereMeasure E).prod (uniformSphereMeasure E)) <
      1 / Real.sqrt (Module.finrank ℝ E : ℝ) := by
  obtain ⟨e₀, he₀⟩ : ∃ v : E, ‖v‖ = 1 := by
    have : Nontrivial E :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega : 0 < Module.finrank ℝ E)
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨‖v‖⁻¹ • v, ?_⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let u₀ : sphere (0 : E) 1 := ⟨e₀, by simpa using he₀⟩
  rw [integral_abs_cosineSimilarity_prod_uniformSphereMeasure_eq hd,
    ← integral_abs_inner_uniformSphereMeasure_eq hd u₀]
  exact integral_abs_inner_uniformSphereMeasure_lt_inv_sqrt_dim hd u₀

end TwoRandomVectors

section EquatorialConcentration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Equatorial Chebyshev concentration bound on `uniformSphereMeasure E` (`d ≥ 2`): for any unit
vector `u` and threshold `δ > 0`, the probability that `|⟪u, x⟫| ≥ δ` is at most
`1 / (d * δ ^ 2)`. -/
theorem uniformSphereMeasure_abs_inner_ge_le (hd : 2 ≤ Module.finrank ℝ E)
    (u : sphere (0 : E) 1) {δ : ℝ} (hδ : 0 < δ) :
    (uniformSphereMeasure E).real {x : sphere (0 : E) 1 | δ ≤ |⟪(u : E), (x : E)⟫|} ≤
      1 / ((Module.finrank ℝ E : ℝ) * δ ^ 2) := by
  have hset : {x : sphere (0 : E) 1 | δ ≤ |⟪(u : E), (x : E)⟫|} =
      {x : sphere (0 : E) 1 | δ ^ 2 ≤ ⟪(u : E), (x : E)⟫ ^ 2} := by
    ext x
    simp only [Set.mem_ofPred]
    rw [← abs_of_pos hδ, ← sq_le_sq, abs_of_pos hδ]
  have hint : Integrable (fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫ ^ 2)
      (uniformSphereMeasure E) := by
    have hcont : Continuous (fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫ ^ 2) := by fun_prop
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
    calc |⟪(u : E), (x : E)⟫|
        ≤ ‖(u : E)‖ * ‖(x : E)‖ := abs_real_inner_le_norm (u : E) (x : E)
      _ = 1 := by rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere x, mul_one]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x : sphere (0 : E) 1 ↦ sq_nonneg ⟪(u : E), (x : E)⟫)
    hint (δ ^ 2)
  rw [integral_inner_sq_uniformSphereMeasure_eq_inv_dim hd u, ← hset] at hmarkov
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  calc (uniformSphereMeasure E).real {x : sphere (0 : E) 1 | δ ≤ |⟪(u : E), (x : E)⟫|}
      ≤ (1 / (Module.finrank ℝ E : ℝ)) / δ ^ 2 := (le_div_iff₀' hδ2).mpr hmarkov
    _ = 1 / ((Module.finrank ℝ E : ℝ) * δ ^ 2) := by rw [div_div]

/-- High-dimensional concentration of the unit sphere near the equator: for every `δ > 0` and any
choice of unit directions `u n` in `ℝ^{n + 1}`, the uniform sphere measure of vectors on `S^n`
having absolute inner product at least `δ` with `u n` converges to `0` as `n → ∞`. -/
theorem tendsto_uniformSphereMeasure_abs_inner_ge_zero {δ : ℝ} (hδ : 0 < δ)
    (u : (n : ℕ) → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Tendsto (fun n : ℕ ↦
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))).real
        {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
          δ ≤ |⟪(u n : EuclideanSpace ℝ (Fin (n + 1))),
            (x : EuclideanSpace ℝ (Fin (n + 1)))⟫|})
      atTop (𝓝 0) := by
  have hbound_tendsto : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) * δ ^ 2)) atTop (𝓝 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp
      (Filter.Tendsto.atTop_mul_const (sq_pos_of_pos hδ)
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 :=
    finrank_euclideanSpace_fin
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by rw [hfin]; omega
  have hle := uniformSphereMeasure_abs_inner_ge_le hd (u n) hδ
  rwa [hfin] at hle

/-- Non-vacuous specialization of `tendsto_uniformSphereMeasure_abs_inner_ge_zero` to the first
standard basis vector `e₀ ∈ S^n ⊂ ℝ^{n + 1}`. -/
theorem tendsto_uniformSphereMeasure_abs_inner_firstBasis_ge_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))).real
        {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
          δ ≤ |⟪EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ),
            (x : EuclideanSpace ℝ (Fin (n + 1)))⟫|})
      atTop (𝓝 0) := by
  let u : (n : ℕ) → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun n ↦
    ⟨EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), by simp⟩
  exact tendsto_uniformSphereMeasure_abs_inner_ge_zero hδ u

/-- Two-vector Chebyshev concentration bound on `(uniformSphereMeasure E).prod
(uniformSphereMeasure E)` (`d ≥ 2`): for every `δ > 0`, the probability that two independent
uniform random unit vectors satisfy `|cosineSimilarity x y| ≥ δ` is at most `1 / (d * δ ^ 2)`. -/
theorem prod_uniformSphereMeasure_abs_cosineSimilarity_ge_le
    (hd : 2 ≤ Module.finrank ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    ((uniformSphereMeasure E).prod (uniformSphereMeasure E)).real
      {p : sphere (0 : E) 1 × sphere (0 : E) 1 |
        δ ≤ |cosineSimilarity (p.1 : E) (p.2 : E)|} ≤
      1 / ((Module.finrank ℝ E : ℝ) * δ ^ 2) := by
  have hset : {p : sphere (0 : E) 1 × sphere (0 : E) 1 |
        δ ≤ |cosineSimilarity (p.1 : E) (p.2 : E)|} =
      {p : sphere (0 : E) 1 × sphere (0 : E) 1 |
        δ ^ 2 ≤ cosineSimilarity (p.1 : E) (p.2 : E) ^ 2} := by
    ext p
    simp only [Set.mem_ofPred]
    rw [← abs_of_pos hδ, ← sq_le_sq, abs_of_pos hδ]
  have hint : Integrable (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
      cosineSimilarity (p.1 : E) (p.2 : E) ^ 2)
      ((uniformSphereMeasure E).prod (uniformSphereMeasure E)) := by
    have heq : (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
          cosineSimilarity (p.1 : E) (p.2 : E) ^ 2) =
        fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ ⟪(p.1 : E), (p.2 : E)⟫ ^ 2 := by
      ext p
      rw [cosineSimilarity_of_norm_eq_one (norm_eq_of_mem_sphere p.1) (norm_eq_of_mem_sphere p.2)]
    rw [heq]
    exact integrable_comp_inner_prod_uniformSphereMeasure (continuous_pow 2)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
      sq_nonneg (cosineSimilarity (p.1 : E) (p.2 : E)))
    hint (δ ^ 2)
  rw [integral_cosineSimilarity_sq_prod_uniformSphereMeasure_eq_inv_dim hd, ← hset] at hmarkov
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  calc ((uniformSphereMeasure E).prod (uniformSphereMeasure E)).real
        {p : sphere (0 : E) 1 × sphere (0 : E) 1 |
          δ ≤ |cosineSimilarity (p.1 : E) (p.2 : E)|}
      ≤ (1 / (Module.finrank ℝ E : ℝ)) / δ ^ 2 := (le_div_iff₀' hδ2).mpr hmarkov
    _ = 1 / ((Module.finrank ℝ E : ℝ) * δ ^ 2) := by rw [div_div]

/-- As the ambient dimension `n → ∞`, two independent uniform random unit vectors in `ℝ^n` are
almost orthogonal with probability approaching `1`: for every `δ > 0`, the probability that
`|cosineSimilarity x y| ≥ δ` converges to `0`. -/
theorem tendsto_prod_uniformSphereMeasure_abs_cosineSimilarity_ge_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).prod
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))).real
        {p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
            sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          δ ≤ |cosineSimilarity (p.1 : EuclideanSpace ℝ (Fin n))
            (p.2 : EuclideanSpace ℝ (Fin n))|})
      atTop (𝓝 0) := by
  have hbound_tendsto : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) * δ ^ 2)) atTop (𝓝 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp
      (Filter.Tendsto.atTop_mul_const (sq_pos_of_pos hδ) tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rw [hfin]; exact hn
  have hle := prod_uniformSphereMeasure_abs_cosineSimilarity_ge_le hd hδ
  rwa [hfin] at hle

end EquatorialConcentration

end

end Papers.arxiv_2510_23609
