module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rami Luisto, "A short survey on almost orthogonal vectors in a few specific large dimensions",
arXiv:2510.23609 (v1), https://arxiv.org/abs/2510.23609v1. Original paper copyright (c) 2025
Rami Luisto, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Geometry.Sphere.Cap
public import Papers.arxiv_2510_23609.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Probability.Distributions.Beta.Quantile
import TauCeti.Probability.Distributions.Beta.Square
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Spherical Cap Area Formulas and Volume-Based Packing Bounds

This module formalizes the spherical-cap geometry and area-based packing upper bounds from
Sections 3.2 and 4.1 of Rami Luisto, *A short survey on almost orthogonal vectors in a few
specific large dimensions* (`arXiv:2510.23609v1`), proved under standard Lean axioms:

1. **Exact spherical-cap and whole-sphere area formulas**: for `n ≥ 2`, `r > 0`, and cap height
   `h ∈ [0, r]` on `sphere 0 r` in `EuclideanSpace ℝ (Fin n)`, the normalized
   `(n - 1)`-dimensional Hausdorff measure of `{x ∈ sphere 0 r | r - h ≤ ⟪x, u⟫}` equals
   `(1 / 2) * (2 * π ^ (n / 2) / Γ(n / 2)) * r ^ (n - 1) *`
   `I_{(2 r h - h^2) / r^2}((n - 1) / 2, 1 / 2)`.
   The whole unit sphere has area `2 * π ^ (n / 2) / Γ(n / 2)`, and under `uniformSphereMeasure`
   each closed or open cap at height `t ∈ [0, 1]` has probability
   `(1 / 2) * I_{1 - t^2}((n - 1) / 2, 1 / 2)`.
2. **Half-angle trigonometric identity and antipodal cap disjointness**: for `ε ∈ [0, 1)` and
   `α = arccos ε`, `h = 1 - cos (α / 2)` satisfies `2 * h - h ^ 2 = 1 - cos (α / 2) ^ 2 =`
   `(1 - ε) / 2`. Moreover, for any family of pairwise `ε`-almost orthogonal unit vectors
   `v : ι → sphere (0 : V) 1`, the `2 * |ι|` open spherical caps around `±v i` at threshold
   `cos (α / 2)` are pairwise disjoint.
3. **Volume-based upper bound on almost orthogonal vectors**: summing the uniform sphere measure
   over the `2 * |ι|` disjoint antipodal open caps yields the unconditional packing bound
   `(Fintype.card ι : ℝ) ≤ (I_{(1 - ε) / 2}((n - 1) / 2, 1 / 2))⁻¹` for every `n ≥ 2` and
   `ε ∈ [0, 1)`, together with closed-form evaluations at `n = 2` (`arccos ε / π`) and `n = 3`
   (`1 - cos (arccos ε / 2)`), and counterexamples in every dimension `n ≥ 2` showing that
   `ϑ = ε / 2` does not characterize `ε`-almost orthogonality for either closed or open caps.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2510_23609`:

* `uniformSphereMeasure_closedSphericalCap_eq_half_regularizedIncompleteBeta`,
  `uniformSphereMeasure_openSphericalCap_eq_half_regularizedIncompleteBeta`,
  `euclideanHausdorffMeasure_sphericalCap_eq`,
  `euclideanHausdorffMeasure_unitSphericalCap_eq`,
  `euclideanHausdorffMeasure_unitSphere_eq`
* `two_mul_height_sub_sq_eq`, `one_sub_cos_half_arccos_sq`,
  `disjoint_openSphericalCap_of_inner_le`,
  `disjoint_openSphericalCap_antipodal_of_pairwiseAlmostOrthogonal`,
  `card_le_inv_regularizedIncompleteBeta_of_pairwiseAlmostOrthogonal_general`,
  `card_le_inv_regularizedIncompleteBeta_of_pairwiseAlmostOrthogonal`
* `regularizedIncompleteBeta_dim_two`, `regularizedIncompleteBeta_dim_three`,
  `exists_counterexample_half_eps_cap_characterization_of_le`,
  `exists_counterexample_half_eps_cap_characterization`

## Source correspondence

* `main.tex` (`arXiv:2510.23609v1`):
  - Section 3.2 (`\label{eq:spherical_cap_area}`, lines 532–555): spherical cap area on
    `sphere 0 r` (`euclideanHausdorffMeasure_sphericalCap_eq`), unit-sphere specialization
    (`euclideanHausdorffMeasure_unitSphericalCap_eq`), and `ϑ = ε / 2` counterexample in every
    dimension `n ≥ 2` (`exists_counterexample_half_eps_cap_characterization_of_le`,
    `exists_counterexample_half_eps_cap_characterization`).
  - Section 4.1 (`\label{sec:volume_based_limits}`, Table `\label{tab:inverse_beta_eps}`, lines
    603–680): whole unit-sphere area (`euclideanHausdorffMeasure_unitSphere_eq`), half-angle
    height identity (`two_mul_height_sub_sq_eq`, `one_sub_cos_half_arccos_sq`), antipodal
    disjoint spherical caps (`disjoint_openSphericalCap_of_inner_le`,
    `disjoint_openSphericalCap_antipodal_of_pairwiseAlmostOrthogonal`), inverse regularized
    incomplete Beta upper bound
    (`card_le_inv_regularizedIncompleteBeta_of_pairwiseAlmostOrthogonal_general`,
    `card_le_inv_regularizedIncompleteBeta_of_pairwiseAlmostOrthogonal`), and exact
    low-dimensional formulas (`regularizedIncompleteBeta_dim_two`,
    `regularizedIncompleteBeta_dim_three`).

## Formalization notes

* Section 3.2 (line 533) states that two unit vectors are `ε`-almost orthonormal iff spherical
  caps with `ϑ = ε / 2` around them are disjoint; the exact half-angle is `arccos(ε) / 2`, not
  `ε / 2`. Both closed-cap and open-cap readings at `ϑ = ε / 2` are refuted in every dimension
  `n ≥ 2` by `exists_counterexample_half_eps_cap_characterization_of_le`
  (see `Papers/arxiv_2510_23609/README.md`).
-/

public section

namespace Papers.arxiv_2510_23609

open MeasureTheory ProbabilityTheory Metric Set Real InnerProductGeometry
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

section SphericalCapMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Under `uniformSphereMeasure E` in dimension `d ≥ 2`, the closed spherical cap at height
`t ∈ [0, 1]` around any unit vector `u` has real probability
`(1 / 2) * I_{1 - t ^ 2}((d - 1) / 2, 1 / 2)`. -/
theorem uniformSphereMeasure_closedSphericalCap_eq_half_regularizedIncompleteBeta
    (hd : 2 ≤ Module.finrank ℝ E) (u : sphere (0 : E) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (TauCeti.Probability.uniformSphereMeasure E).real (closedSphericalCap (u : E) t) =
      (1 / 2) * TauCeti.regularizedIncompleteBeta
        (((Module.finrank ℝ E : ℝ) - 1) / 2) (1 / 2) (1 - t ^ 2) := by
  set d : ℕ := Module.finrank ℝ E
  have ha : 0 < ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    linarith
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < d)
  let _ : IsProbabilityMeasure (betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)) :=
    isProbabilityMeasureBeta h12 ha
  let _ : IsProbabilityMeasure (betaMeasure (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)) :=
    isProbabilityMeasureBeta ha ha
  have hmeas_inner : Measurable (fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫) := by fun_prop
  have hsymm :
      (TauCeti.Probability.uniformSphereMeasure E).real (closedSphericalCap (u : E) t) =
        (TauCeti.Probability.uniformSphereMeasure E).real
          ((fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫) ⁻¹' Iic (-t)) := by
    let negMap : sphere (0 : E) 1 → sphere (0 : E) 1 :=
      Subtype.map (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) (fun x hx ↦ by simpa using hx)
    have hneg_pres : (TauCeti.Probability.uniformSphereMeasure E).map negMap =
        TauCeti.Probability.uniformSphereMeasure E :=
      (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).map_uniformSphereMeasure
    have hpre_neg : negMap ⁻¹' (closedSphericalCap (u : E) t) =
        (fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫) ⁻¹' Iic (-t) := by
      ext x
      simp only [mem_preimage, mem_closedSphericalCap, mem_Iic, negMap, Subtype.map,
        real_inner_comm]
      change t ≤ ⟪(u : E), -(x : E)⟫ ↔ ⟪(u : E), (x : E)⟫ ≤ -t
      rw [inner_neg_right]; constructor <;> intro h <;> linarith
    rw [Measure.real_def, Measure.real_def]
    conv_lhs => rw [← hneg_pres]
    rw [Measure.map_apply (by fun_prop) (isClosed_closedSphericalCap (u : E) t).measurableSet,
      hpre_neg]
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · have hu_ne : (u : E) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)
    have h1 : (TauCeti.Probability.uniformSphereMeasure E).real (closedSphericalCap (u : E) 0) =
        1 / 2 := by
      let _ : IsProbabilityMeasure ((TauCeti.Probability.uniformSphereMeasure E).map
          (fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫)) :=
        ⟨by rw [Measure.map_apply hmeas_inner MeasurableSet.univ, preimage_univ, measure_univ]⟩
      have hmap : ((TauCeti.Probability.uniformSphereMeasure E).map
          (fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫)).real (Iic (0 : ℝ)) =
          TauCeti.regularizedIncompleteBeta (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2) (1 / 2) := by
        have hcdf := TauCeti.Probability.cdf_map_inner_uniformSphereMeasure hd hu_ne (0 : ℝ)
        rw [norm_eq_of_mem_sphere u] at hcdf
        norm_num at hcdf
        rwa [ProbabilityTheory.cdf_eq_real] at hcdf
      have hsymm_beta :
          TauCeti.regularizedIncompleteBeta (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2) (1 / 2) =
            1 / 2 := by
        have h := TauCeti.regularizedIncompleteBeta_symm ha ha (1 / 2 : ℝ)
        norm_num at h
        linarith
      rw [hsymm, neg_zero, Measure.real_def,
        ← Measure.map_apply hmeas_inner measurableSet_Iic, ← Measure.real_def, hmap, hsymm_beta]
    rw [h1, sq, mul_zero, sub_zero,
      TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le h12 le_rfl, mul_one]
  have hdisj : Disjoint (closedSphericalCap (u : E) t)
      ((fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫) ⁻¹' Iic (-t)) := by
    rw [Set.disjoint_left]; intro x h1 h2
    simp only [mem_closedSphericalCap, mem_preimage, mem_Iic, real_inner_comm] at h1 h2
    linarith
  have hunion : closedSphericalCap (u : E) t ∪
      (fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫) ⁻¹' Iic (-t) =
      (fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫ ^ 2) ⁻¹' Ici (t ^ 2) := by
    ext x
    simp only [mem_union, mem_closedSphericalCap, mem_preimage, mem_Iic, mem_Ici, real_inner_comm]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro (h | h)
      · exact sq_le_sq.mpr (by rw [abs_of_pos ht_pos, abs_of_nonneg (by linarith)]; exact h)
      · exact sq_le_sq.mpr (by rw [abs_of_pos ht_pos, abs_of_nonpos (by linarith)]; linarith)
    · have habs : t ≤ |⟪(u : E), (x : E)⟫| := by
        have := sq_le_sq.mp h; rwa [abs_of_pos ht_pos] at this
      rcases le_or_gt 0 ⟪(u : E), (x : E)⟫ with hge | hlt
      · left; rwa [abs_of_nonneg hge] at habs
      · right; rw [abs_of_neg hlt] at habs; linarith
  have htwo :
      2 * (TauCeti.Probability.uniformSphereMeasure E).real (closedSphericalCap (u : E) t) =
        (TauCeti.Probability.uniformSphereMeasure E).real
          ((fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫ ^ 2) ⁻¹' Ici (t ^ 2)) := by
    rw [← hunion, measureReal_union hdisj (hmeas_inner measurableSet_Iic), ← hsymm, two_mul]
  have hsq_law : (TauCeti.Probability.uniformSphereMeasure E).map
      (fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫ ^ 2) =
      betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) := by
    calc (TauCeti.Probability.uniformSphereMeasure E).map
            (fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫ ^ 2)
        = ((TauCeti.Probability.uniformSphereMeasure E).map
            (fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫)).map (fun y : ℝ ↦ y ^ 2) := by
          rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
      _ = ((betaMeasure (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)).map
            (fun y : ℝ ↦ ‖(u : E)‖ * (-1 + 2 * y))).map (fun y : ℝ ↦ y ^ 2) := by
          rw [TauCeti.Probability.map_inner_uniformSphereMeasure hd (u : E)]
      _ = (betaMeasure (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)).map
            (fun y : ℝ ↦ (-1 + 2 * y) ^ 2) := by
          rw [norm_eq_of_mem_sphere u, Measure.map_map (by fun_prop) (by fun_prop)]
          congr 1; ext y; simp
      _ = betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) :=
          TauCeti.Probability.betaMeasure_map_centered_sq (((d : ℝ) - 1) / 2)
  have hbeta_tail :
      (TauCeti.Probability.uniformSphereMeasure E).real
        ((fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫ ^ 2) ⁻¹' Ici (t ^ 2)) =
      TauCeti.regularizedIncompleteBeta (((d : ℝ) - 1) / 2) (1 / 2) (1 - t ^ 2) := by
    have hzero : betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) {t ^ 2} = 0 :=
      (Measure.continuousAt_cdf_iff (betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)) (t ^ 2)).mp
        (TauCeti.Probability.continuous_cdf_betaMeasure h12 ha).continuousAt
    rw [Measure.real_def, ← Measure.map_apply (by fun_prop) measurableSet_Ici, hsq_law,
      ← Measure.real_def, measureReal_congr (Ioi_ae_eq_Ici' hzero).symm,
      TauCeti.Probability.measureReal_Ioi_betaMeasure h12 ha,
      TauCeti.regularizedIncompleteBeta_symm ha h12 (1 - t ^ 2)]
    ring_nf
  linarith

/-- Under `uniformSphereMeasure E` in dimension `d ≥ 2`, the open spherical cap at height
`t ∈ [0, 1]` around any unit vector `u` has the same real probability as the closed cap,
`(1 / 2) * I_{1 - t ^ 2}((d - 1) / 2, 1 / 2)`. -/
theorem uniformSphereMeasure_openSphericalCap_eq_half_regularizedIncompleteBeta
    (hd : 2 ≤ Module.finrank ℝ E) (u : sphere (0 : E) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (TauCeti.Probability.uniformSphereMeasure E).real (openSphericalCap (u : E) t) =
      (1 / 2) * TauCeti.regularizedIncompleteBeta
        (((Module.finrank ℝ E : ℝ) - 1) / 2) (1 / 2) (1 - t ^ 2) := by
  set d : ℕ := Module.finrank ℝ E
  have ha : 0 < ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    linarith
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < d)
  let _ : IsProbabilityMeasure (betaMeasure (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)) :=
    isProbabilityMeasureBeta ha ha
  have hbd_zero : TauCeti.Probability.uniformSphereMeasure E
      {x : sphere (0 : E) 1 | ⟪(x : E), (u : E)⟫ = t} = 0 := by
    have hpre : {x : sphere (0 : E) 1 | ⟪(x : E), (u : E)⟫ = t} =
        (fun x : sphere (0 : E) 1 ↦ ⟪(u : E), (x : E)⟫) ⁻¹' {t} := by
      ext x; simp [real_inner_comm]
    have hpre2 : (fun y : ℝ ↦ (1 : ℝ) * (-1 + 2 * y)) ⁻¹' {t} = {(t + 1) / 2} := by
      ext y; simp only [mem_preimage, mem_singleton_iff, one_mul]
      constructor <;> intro h <;> linarith
    rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton t),
      TauCeti.Probability.map_inner_uniformSphereMeasure hd (u : E), norm_eq_of_mem_sphere u,
      Measure.map_apply (by fun_prop) (measurableSet_singleton t), hpre2]
    exact (Measure.continuousAt_cdf_iff _ ((t + 1) / 2)).mp
      (TauCeti.Probability.continuous_cdf_betaMeasure ha ha).continuousAt
  have hdiff : closedSphericalCap (u : E) t \ openSphericalCap (u : E) t =
      {x : sphere (0 : E) 1 | ⟪(x : E), (u : E)⟫ = t} := by
    ext x; simp only [mem_sdiff, mem_closedSphericalCap, mem_openSphericalCap, mem_ofPred_eq,
      not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
  have hae : (openSphericalCap (u : E) t : Set (sphere (0 : E) 1)) =ᵐ[
      TauCeti.Probability.uniformSphereMeasure E] closedSphericalCap (u : E) t := by
    rw [ae_eq_set]
    exact ⟨by simp [sdiff_eq_empty.mpr (openSphericalCap_subset_closedSphericalCap (u : E) t)],
      by rw [hdiff, hbd_zero]⟩
  rw [measureReal_congr hae,
    uniformSphereMeasure_closedSphericalCap_eq_half_regularizedIncompleteBeta hd u ht]

/-- Spherical cap area formula: for `n ≥ 2`, `r > 0`, unit direction `u`, and cap height
`h ∈ [0, r]`, the `(n - 1)`-dimensional normalized Hausdorff measure of the spherical cap
`{x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r | r - h ≤ ⟪x, u⟫}` equals
`(1 / 2) * (2 * π ^ (n / 2) / Γ(n / 2)) * r ^ (n - 1) *`
`I_{(2 r h - h ^ 2) / r ^ 2}((n - 1) / 2, 1 / 2)`. -/
theorem euclideanHausdorffMeasure_sphericalCap_eq {n : ℕ} (hn : 2 ≤ n) {r h : ℝ}
    (hr : 0 < r) (hh0 : 0 ≤ h) (hhr : h ≤ r) (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).real
        {x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r |
          r - h ≤ ⟪x, (u : EuclideanSpace ℝ (Fin n))⟫} =
      (1 / 2) * (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) * r ^ (n - 1) *
        TauCeti.regularizedIncompleteBeta (((n : ℝ) - 1) / 2) (1 / 2)
          ((2 * r * h - h ^ 2) / r ^ 2) := by
  set E := EuclideanSpace ℝ (Fin n)
  have hfin : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  have hfin2 : 2 ≤ Module.finrank ℝ E := hfin.symm ▸ hn
  have harea_pos : 0 < 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
    have : 0 < (n : ℝ) / 2 := by positivity
    positivity
  set S : Set E := {x ∈ sphere (0 : E) r | r - h ≤ ⟪x, (u : E)⟫}
  set S₁ : Set (sphere (0 : E) 1) := closedSphericalCap (u : E) (1 - h / r)
  have hS_meas : MeasurableSet S :=
    isClosed_sphere.measurableSet.inter
      (isClosed_le (continuous_const : Continuous fun _ : E ↦ r - h)
        (continuous_id.inner (continuous_const : Continuous fun _ : E ↦ (u : E)))).measurableSet
  have hrestrict : (μHE[n - 1] : Measure E) S =
      ((μHE[n - 1] : Measure E).restrict (sphere (0 : E) r)) S := by
    rw [Measure.restrict_apply hS_meas,
      inter_eq_left.mpr (fun _ hx ↦ hx.1 : S ⊆ sphere (0 : E) r)]
  have hpre : (fun x : E ↦ (0 : E) + r • x) ⁻¹' S ∩ sphere (0 : E) 1 =
      Subtype.val '' S₁ := by
    ext x
    simp only [mem_inter_iff, mem_preimage, zero_add, mem_ofPred_eq, S, mem_sphere_zero_iff_norm,
      norm_smul, Real.norm_of_nonneg hr.le, mem_image, S₁, mem_closedSphericalCap, Subtype.exists]
    constructor
    · rintro ⟨⟨_, hin⟩, hx1⟩
      refine ⟨x, by simpa using hx1, ?_, rfl⟩
      rw [real_inner_smul_left] at hin
      have hdiv : (r - h) / r ≤ ⟪x, (u : E)⟫ := by rw [div_le_iff₀ hr]; linarith
      have : 1 - h / r = (r - h) / r := by field_simp
      linarith
    · rintro ⟨y, hy, hin, rfl⟩
      have hy1 : ‖y‖ = 1 := by simpa using hy
      refine ⟨⟨by rw [hy1, mul_one], ?_⟩, hy1⟩
      rw [real_inner_smul_left]
      have hmul := mul_le_mul_of_nonneg_left hin hr.le
      have : r * (1 - h / r) = r - h := by field_simp
      linarith
  have hscale : (μHE[n - 1] : Measure E) S =
      ENNReal.ofReal r ^ (n - 1) * (μHE[n - 1] : Measure E) (Subtype.val '' S₁) := by
    rw [hrestrict, TauCeti.euclideanHausdorffMeasure_restrict_sphere_eq_smul_map (n - 1) 0 hr,
      _root_.smul_apply, Measure.map_apply (by fun_prop) hS_meas,
      Measure.restrict_apply ((by fun_prop : Measurable fun x : E ↦ (0 : E) + r • x) hS_meas),
      hpre, smul_eq_mul]
  have hS₁_meas : MeasurableSet S₁ := (isClosed_closedSphericalCap (u : E) _).measurableSet
  have hhaus_toSphere : (μHE[n - 1] : Measure E) (Subtype.val '' S₁) =
      (volume : Measure E).toSphere S₁ := by
    have himg_meas :=
      (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurableSet_image.mpr
        hS₁_meas
    have hrest : (μHE[n - 1] : Measure E) (Subtype.val '' S₁) =
        ((μHE[Module.finrank ℝ E - 1] : Measure E).restrict (sphere (0 : E) 1))
          (Subtype.val '' S₁) := by
      rw [hfin, Measure.restrict_apply himg_meas,
        inter_eq_left.mpr (by rintro _ ⟨y, _, rfl⟩; exact y.2)]
    rw [hrest, TauCeti.euclideanHausdorffMeasure_restrict_sphere,
      Measure.map_apply measurable_subtype_coe himg_meas,
      Set.preimage_image_eq _ Subtype.val_injective]
  have htoSphere_eq : (volume : Measure E).toSphere S₁ =
      ENNReal.ofReal (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        TauCeti.Probability.uniformSphereMeasure E S₁ := by
    rw [TauCeti.Probability.uniformSphereMeasure_apply, hfin,
      ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr harea_pos).ne' ENNReal.ofReal_ne_top]
  have ht_mem : 1 - h / r ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [(div_le_one hr).mpr hhr], by linarith [div_nonneg hh0 hr.le]⟩
  have harg : 1 - (1 - h / r) ^ 2 = (2 * r * h - h ^ 2) / r ^ 2 := by field_simp; ring
  rw [Measure.real_def, hscale, hhaus_toSphere, htoSphere_eq, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal harea_pos.le, ← Measure.real_def,
    uniformSphereMeasure_closedSphericalCap_eq_half_regularizedIncompleteBeta hfin2 u ht_mem,
    hfin, harg]
  ring

/-- Unit-sphere specialization (`r = 1`) of the spherical cap area formula: for `n ≥ 2` and
`h ∈ [0, 1]`, `μHE[n - 1].real {x ∈ sphere 0 1 | 1 - h ≤ ⟪x, u⟫} =`
`(1 / 2) * (2 * π ^ (n / 2) / Γ(n / 2)) * I_{2 * h - h ^ 2}((n - 1) / 2, 1 / 2)`. -/
theorem euclideanHausdorffMeasure_unitSphericalCap_eq {n : ℕ} (hn : 2 ≤ n) {h : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).real
        {x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          1 - h ≤ ⟪x, (u : EuclideanSpace ℝ (Fin n))⟫} =
      (1 / 2) * (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        TauCeti.regularizedIncompleteBeta (((n : ℝ) - 1) / 2) (1 / 2) (2 * h - h ^ 2) := by
  simpa using euclideanHausdorffMeasure_sphericalCap_eq hn one_pos hh0 hh1 u

/-- Whole unit-sphere area formula: for `n ≥ 2`, the `(n - 1)`-dimensional normalized Hausdorff
measure of `sphere (0 : EuclideanSpace ℝ (Fin n)) 1` equals `2 * π ^ (n / 2) / Γ(n / 2)`. -/
theorem euclideanHausdorffMeasure_unitSphere_eq {n : ℕ} (hn : 2 ≤ n) :
    (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).real
        (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =
      2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
  have h0 := TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal
    (E := EuclideanSpace ℝ (Fin n))
  rw [finrank_euclideanSpace_fin] at h0
  have : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  rw [Measure.real_def, h0, ENNReal.toReal_ofReal (by positivity)]

end SphericalCapMeasure

section VolumeBasedLimit

/-- Algebraic cap-height identity: for `h = 1 - cos (α / 2)`,
`2 * h - h ^ 2 = 1 - cos (α / 2) ^ 2`. -/
theorem two_mul_height_sub_sq_eq (α : ℝ) :
    2 * (1 - Real.cos (α / 2)) - (1 - Real.cos (α / 2)) ^ 2 = 1 - Real.cos (α / 2) ^ 2 := by
  ring

/-- Half-angle simplification for `α = arccos ε` (`ε ∈ [-1, 1]`):
`1 - cos (arccos ε / 2) ^ 2 = (1 - ε) / 2`. -/
theorem one_sub_cos_half_arccos_sq {ε : ℝ} (hε : ε ∈ Icc (-1 : ℝ) 1) :
    1 - Real.cos (Real.arccos ε / 2) ^ 2 = (1 - ε) / 2 := by
  have hcos : Real.cos (Real.arccos ε) = ε := Real.cos_arccos hε.1 hε.2
  have hdouble := Real.cos_two_mul (Real.arccos ε / 2)
  rw [show 2 * (Real.arccos ε / 2) = Real.arccos ε by ring] at hdouble
  linarith

/-- For any two unit vectors `a, b` with `⟪a, b⟫ ≤ ε` (`ε ∈ [-1, 1)`), the open spherical caps
of angular radius `arccos ε / 2` (height threshold `cos (arccos ε / 2)`) around `a` and `b` are
disjoint. -/
theorem disjoint_openSphericalCap_of_inner_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {a b : sphere (0 : V) 1} {ε : ℝ}
    (hε1 : -1 ≤ ε) (hε2 : ε < 1) (hab : ⟪(a : V), (b : V)⟫ ≤ ε) :
    Disjoint (openSphericalCap (a : V) (Real.cos (Real.arccos ε / 2)))
      (openSphericalCap (b : V) (Real.cos (Real.arccos ε / 2))) := by
  set α : ℝ := Real.arccos ε
  set r : ℝ := Real.cos (α / 2)
  have hα_nonneg : 0 ≤ α := Real.arccos_nonneg ε
  have hα_le : α ≤ Real.pi := Real.arccos_le_pi ε
  have hr_nonneg : 0 ≤ r := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have h2r2 : 2 * r ^ 2 - 1 = ε := by
    have hdouble := Real.cos_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at hdouble
    rw [← hdouble, Real.cos_arccos hε1 hε2.le]
  rw [Set.disjoint_left]
  intro x hxa hxb
  rw [mem_openSphericalCap] at hxa hxb
  have ha_norm : ‖(a : V)‖ = 1 := norm_eq_of_mem_sphere a
  have hb_norm : ‖(b : V)‖ = 1 := norm_eq_of_mem_sphere b
  have hx_norm : ‖(x : V)‖ = 1 := norm_eq_of_mem_sphere x
  set sa : ℝ := ⟪(x : V), (a : V)⟫
  set sb : ℝ := ⟪(x : V), (b : V)⟫
  set a' : V := (a : V) - sa • (x : V)
  set b' : V := (b : V) - sb • (x : V)
  have ha'_sq : ‖a'‖ ^ 2 = 1 - sa ^ 2 := by
    have h1 := norm_sub_sq_real (a : V) (sa • (x : V))
    rw [ha_norm, real_inner_smul_right, real_inner_comm (x : V) (a : V), norm_smul,
      Real.norm_eq_abs, hx_norm, mul_one, sq_abs] at h1
    change ‖a'‖ ^ 2 = 1 ^ 2 - 2 * (sa * sa) + sa ^ 2 at h1; linarith
  have hb'_sq : ‖b'‖ ^ 2 = 1 - sb ^ 2 := by
    have h1 := norm_sub_sq_real (b : V) (sb • (x : V))
    rw [hb_norm, real_inner_smul_right, real_inner_comm (x : V) (b : V), norm_smul,
      Real.norm_eq_abs, hx_norm, mul_one, sq_abs] at h1
    change ‖b'‖ ^ 2 = 1 ^ 2 - 2 * (sb * sb) + sb ^ 2 at h1; linarith
  have hinner_decomp : ⟪(a : V), (b : V)⟫ = sa * sb + ⟪a', b'⟫ := by
    have hx_sq : ⟪(x : V), (x : V)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx_norm, one_pow]
    have hax : ⟪(a : V), (x : V)⟫ = sa := real_inner_comm (x : V) (a : V)
    simp only [a', b', inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hx_sq, hax]
    change ⟪(a : V), (b : V)⟫ =
      sa * sb + (⟪(a : V), (b : V)⟫ - sa * sb - (sb * sa - sb * (sa * 1)))
    ring
  have hcs : |⟪a', b'⟫| ≤ ‖a'‖ * ‖b'‖ := abs_real_inner_le_norm a' b'
  have hsa_le1 : sa ≤ 1 := by
    have h1 := abs_real_inner_le_norm (x : V) (a : V)
    rw [hx_norm, ha_norm, mul_one] at h1; exact (abs_le.mp h1).2
  have hsb_le1 : sb ≤ 1 := by
    have h1 := abs_real_inner_le_norm (x : V) (b : V)
    rw [hx_norm, hb_norm, mul_one] at h1; exact (abs_le.mp h1).2
  have hprod_gt : r ^ 2 < sa * sb := by nlinarith
  have ha'_lt : ‖a'‖ ^ 2 < 1 - r ^ 2 := by nlinarith
  have hb'_lt : ‖b'‖ ^ 2 < 1 - r ^ 2 := by nlinarith
  have hnorm_prod_lt : ‖a'‖ * ‖b'‖ < 1 - r ^ 2 := by
    have hsq : (‖a'‖ * ‖b'‖) ^ 2 < (1 - r ^ 2) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg ‖a'‖, sq_nonneg ‖b'‖]
    nlinarith [norm_nonneg a', norm_nonneg b', sq_nonneg ‖a'‖]
  linarith [(abs_le.mp hcs).1]

/-- For a family of pairwise `ε`-almost orthogonal unit vectors (`ε ∈ [0, 1)`), the `2 * |ι|` open
spherical caps around `v i` and `-v i` at threshold `cos (arccos ε / 2)` are pairwise disjoint. -/
theorem disjoint_openSphericalCap_antipodal_of_pairwiseAlmostOrthogonal
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) {v : ι → sphere (0 : V) 1}
    (hv : PairwiseAlmostOrthogonal ε (fun i ↦ (v i : V))) :
    Pairwise (fun p q : ι × Bool ↦
      Disjoint
        (openSphericalCap (if p.2 then (v p.1 : V) else -(v p.1 : V))
          (Real.cos (Real.arccos ε / 2)))
        (openSphericalCap (if q.2 then (v q.1 : V) else -(v q.1 : V))
          (Real.cos (Real.arccos ε / 2)))) := by
  rw [pairwiseAlmostOrthogonal_def] at hv
  intro ⟨i, bi⟩ ⟨j, bj⟩ hne
  let w : ι × Bool → sphere (0 : V) 1 := fun p ↦ if p.2 then v p.1 else -v p.1
  have hw_coe : ∀ p : ι × Bool, (w p : V) = if p.2 then (v p.1 : V) else -(v p.1 : V) := by
    rintro ⟨k, bk⟩; cases bk <;> simp [w]
  rw [← hw_coe (i, bi), ← hw_coe (j, bj)]
  refine disjoint_openSphericalCap_of_inner_le (by linarith) hε1 ?_
  by_cases hij : i = j
  · subst hij
    have hbij : bi ≠ bj := fun h ↦ hne (Prod.ext rfl h)
    cases bi <;> cases bj
    · exact absurd rfl hbij
    · simp only [hw_coe, Bool.false_eq_true, ↓reduceIte, inner_neg_left,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]; linarith
    · simp only [hw_coe, Bool.false_eq_true, ↓reduceIte, inner_neg_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]; linarith
    · exact absurd rfl hbij
  · have habs : |⟪(v i : V), (v j : V)⟫| ≤ ε :=
      (isAlmostOrthogonal_iff_of_norm_eq_one (norm_eq_of_mem_sphere (v i))
        (norm_eq_of_mem_sphere (v j))).mp (hv.2 hij)
    cases bi <;> cases bj <;> simp only [hw_coe, Bool.false_eq_true, ↓reduceIte,
      inner_neg_left, inner_neg_right, neg_neg]
    · exact (abs_le.mp habs).2
    · linarith [(abs_le.mp habs).1]
    · linarith [(abs_le.mp habs).1]
    · exact (abs_le.mp habs).2

private lemma card_le_inv_regularizedIncompleteBeta_borel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : 2 ≤ Module.finrank ℝ E)
    {ι : Type*} [Fintype ι] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {v : ι → sphere (0 : E) 1} (hv : PairwiseAlmostOrthogonal ε (fun i ↦ (v i : E))) :
    (Fintype.card ι : ℝ) ≤
      (TauCeti.regularizedIncompleteBeta (((Module.finrank ℝ E : ℝ) - 1) / 2) (1 / 2)
        ((1 - ε) / 2))⁻¹ := by
  classical
  set d : ℕ := Module.finrank ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < d)
  have ha : 0 < ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    linarith
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  set t : ℝ := Real.cos (Real.arccos ε / 2)
  have ht_mem : t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.arccos_nonneg ε, Real.pi_pos], by linarith [Real.arccos_le_pi ε]⟩,
      Real.cos_le_one _⟩
  have harg : 1 - t ^ 2 = (1 - ε) / 2 := one_sub_cos_half_arccos_sq ⟨by linarith, hε1.le⟩
  let cap : ι × Bool → Set (sphere (0 : E) 1) := fun p ↦
    openSphericalCap (if p.2 then (v p.1 : E) else -(v p.1 : E)) t
  have hdisj : Pairwise fun p q ↦ Disjoint (cap p) (cap q) :=
    disjoint_openSphericalCap_antipodal_of_pairwiseAlmostOrthogonal hε0 hε1 hv
  have hcap_real : ∀ p : ι × Bool,
      (TauCeti.Probability.uniformSphereMeasure E).real (cap p) =
        (1 / 2) *
          TauCeti.regularizedIncompleteBeta (((d : ℝ) - 1) / 2) (1 / 2) ((1 - ε) / 2) := by
    rintro ⟨i, bi⟩
    let u : sphere (0 : E) 1 := if bi then v i else -v i
    have hu_coe : (u : E) = if bi then (v i : E) else -(v i : E) := by cases bi <;> simp [u]
    dsimp only [cap]
    rw [← hu_coe,
      uniformSphereMeasure_openSphericalCap_eq_half_regularizedIncompleteBeta hd u ht_mem, harg]
  have hsum_le :
      ∑ p : ι × Bool, (TauCeti.Probability.uniformSphereMeasure E).real (cap p) ≤ 1 := by
    rw [← measureReal_biUnion_finset (fun p _ q _ hpq ↦ hdisj hpq)
      (fun p _ ↦ (isOpen_openSphericalCap _ _).measurableSet)]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hsum_eq : ∑ p : ι × Bool, (TauCeti.Probability.uniformSphereMeasure E).real (cap p) =
      (Fintype.card ι : ℝ) *
        TauCeti.regularizedIncompleteBeta (((d : ℝ) - 1) / 2) (1 / 2) ((1 - ε) / 2) := by
    rw [Finset.sum_congr rfl fun p _ ↦ hcap_real p, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hI_pos : 0 < TauCeti.regularizedIncompleteBeta
      (((d : ℝ) - 1) / 2) (1 / 2) ((1 - ε) / 2) := by
    have h0 : (0 : ℝ) < (1 - ε) / 2 := by linarith
    have hstrict := TauCeti.strictMonoOn_regularizedIncompleteBeta ha h12
      ⟨le_rfl, zero_le_one⟩ ⟨h0.le, by linarith⟩ h0
    rwa [TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' (1 / 2) le_rfl] at hstrict
  rw [hsum_eq] at hsum_le
  rwa [← one_div, le_div_iff₀ hI_pos]

/-- Volume-based upper bound for arbitrary nonzero `ε`-almost orthogonal vectors: normalization
reduces any finite pairwise `ε`-almost orthogonal family in `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`,
`ε ∈ [0, 1)`) to unit vectors, giving
`(Fintype.card ι : ℝ) ≤ (I_{(1 - ε) / 2}((n - 1) / 2, 1 / 2))⁻¹`. -/
theorem card_le_inv_regularizedIncompleteBeta_of_pairwiseAlmostOrthogonal_general
    {n : ℕ} (hn : 2 ≤ n) {ι : Type*} [Fintype ι] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {v : ι → EuclideanSpace ℝ (Fin n)} (hv : PairwiseAlmostOrthogonal ε v) :
    (Fintype.card ι : ℝ) ≤
      (TauCeti.regularizedIncompleteBeta (((n : ℝ) - 1) / 2) (1 / 2) ((1 - ε) / 2))⁻¹ := by
  rw [pairwiseAlmostOrthogonal_def] at hv
  let u : ι → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun i ↦
    ⟨‖v i‖⁻¹ • v i, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv.1 i))⟩
  have hu : PairwiseAlmostOrthogonal ε (fun i ↦ (u i : EuclideanSpace ℝ (Fin n))) := by
    rw [pairwiseAlmostOrthogonal_def]
    refine ⟨fun i ↦ smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hv.1 i))) (hv.1 i),
      fun i j hij ↦ ?_⟩
    exact ((hv.2 hij).smul_left (inv_ne_zero (norm_ne_zero_iff.mpr (hv.1 i)))).smul_right
      (inv_ne_zero (norm_ne_zero_iff.mpr (hv.1 j)))
  simpa [finrank_euclideanSpace_fin] using
    card_le_inv_regularizedIncompleteBeta_borel
      (by simpa [finrank_euclideanSpace_fin] using hn) hε0 hε1 hu

/-- Volume-based upper bound on `ε`-almost orthogonal unit vectors: for any finite-dimensional
real inner product space `E` of dimension `d ≥ 2`, `ε ∈ [0, 1)`, and any finite family of pairwise
`ε`-almost orthogonal unit vectors `v : ι → sphere (0 : E) 1`,
`(Fintype.card ι : ℝ) ≤ (I_{(1 - ε) / 2}((d - 1) / 2, 1 / 2))⁻¹`. -/
theorem card_le_inv_regularizedIncompleteBeta_of_pairwiseAlmostOrthogonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : 2 ≤ Module.finrank ℝ E)
    {ι : Type*} [Fintype ι] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {v : ι → sphere (0 : E) 1} (hv : PairwiseAlmostOrthogonal ε (fun i ↦ (v i : E))) :
    (Fintype.card ι : ℝ) ≤
      (TauCeti.regularizedIncompleteBeta (((Module.finrank ℝ E : ℝ) - 1) / 2) (1 / 2)
        ((1 - ε) / 2))⁻¹ := by
  let iso := (stdOrthonormalBasis ℝ E).repr
  have hu : PairwiseAlmostOrthogonal ε (fun i ↦ iso (v i : E)) := by
    rw [pairwiseAlmostOrthogonal_def] at hv ⊢
    refine ⟨fun i ↦ norm_ne_zero_iff.mp (by
        rw [iso.norm_map, norm_eq_of_mem_sphere (v i)]; exact one_ne_zero),
      fun i j hij ↦ ?_⟩
    dsimp only
    have hi : ‖(v i : E)‖ = 1 := norm_eq_of_mem_sphere (v i)
    have hj : ‖(v j : E)‖ = 1 := norm_eq_of_mem_sphere (v j)
    rw [isAlmostOrthogonal_iff_of_norm_eq_one (by rw [iso.norm_map, hi])
        (by rw [iso.norm_map, hj]), iso.inner_map_map]
    exact (isAlmostOrthogonal_iff_of_norm_eq_one hi hj).mp (hv.2 hij)
  exact card_le_inv_regularizedIncompleteBeta_of_pairwiseAlmostOrthogonal_general hd hε0 hε1 hu

/-- Closed-form evaluation of the volume-based cap fraction in dimension `n = 2`: for
`ε ∈ [0, 1)`, `I_{(1 - ε) / 2}(1 / 2, 1 / 2) = arccos ε / π`. In particular at `ε = 0`, the
reciprocal bound equals `2`. -/
theorem regularizedIncompleteBeta_dim_two {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    TauCeti.regularizedIncompleteBeta ((((2 : ℕ) : ℝ) - 1) / 2) (1 / 2) ((1 - ε) / 2) =
      Real.arccos ε / Real.pi := by
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have harg : (1 - ε) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hbeta : ProbabilityTheory.beta (1 / 2) (1 / 2) = Real.pi := by
    rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, div_one,
      Real.mul_self_sqrt Real.pi_pos.le]
  rw [show ((((2 : ℕ) : ℝ) - 1) / 2) = 1 / 2 by norm_num,
    TauCeti.regularizedIncompleteBeta_def_of_mem_Icc h12 h12 harg, hbeta]
  set α : ℝ := Real.arccos ε
  have hα0 : 0 ≤ α := Real.arccos_nonneg ε
  have hα_le : α ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hε0
  have hsin_end : Real.sin (α / 2) ^ 2 = (1 - ε) / 2 := by
    linarith [one_sub_cos_half_arccos_sq ⟨by linarith, hε1.le⟩, Real.sin_sq_add_cos_sq (α / 2)]
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) α,
      HasDerivWithinAt (fun θ ↦ Real.sin (θ / 2) ^ 2) (Real.sin (θ / 2) * Real.cos (θ / 2))
        (Ioo 0 α) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun θ : ℝ ↦ Real.sin (θ / 2)) (Real.cos (θ / 2) * (1 / 2)) θ := by
      have hcomp := (Real.hasDerivAt_sin (θ / 2)).comp θ ((hasDerivAt_id' θ).div_const 2)
      exact hcomp.congr_deriv (by ring)
    exact ((h1.pow 2).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun θ : ℝ ↦ Real.sin (θ / 2) ^ 2) (Ioo 0 α) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hs1 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ₁.1])
      (by linarith [hθ₁.2, hα_le] : θ₁ / 2 ≤ Real.pi)
    have hs2 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ₂.1])
      (by linarith [hθ₂.2, hα_le] : θ₂ / 2 ≤ Real.pi)
    have hs_eq : Real.sin (θ₁ / 2) = Real.sin (θ₂ / 2) := by
      have := congr_arg Real.sqrt heq; rwa [Real.sqrt_sq hs1, Real.sqrt_sq hs2] at this
    have hdiv := Real.strictMonoOn_sin.injOn
      ⟨by linarith [hθ₁.1, Real.pi_pos], by linarith [hθ₁.2, hα_le]⟩
      ⟨by linarith [hθ₂.1, Real.pi_pos], by linarith [hθ₂.2, hα_le]⟩ hs_eq
    linarith
  have himg : (fun θ : ℝ ↦ Real.sin (θ / 2) ^ 2) '' Ioo 0 α = Ioo 0 ((1 - ε) / 2) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨θ, ⟨hθ0, hθα⟩, rfl⟩
      have hs0 : 0 < Real.sin (θ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα_le, Real.pi_pos])
      have hs_lt : Real.sin (θ / 2) < Real.sin (α / 2) :=
        Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [hα_le]⟩
          ⟨by linarith [hα0, Real.pi_pos], by linarith [hα_le]⟩ (by linarith)
      refine ⟨sq_pos_of_pos hs0, ?_⟩
      rw [← hsin_end]; nlinarith
    · intro y ⟨hy0, hy1⟩
      have hsy_lt : Real.sqrt y < Real.sin (α / 2) := by
        have hsin_nn : 0 ≤ Real.sin (α / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hα_le])
        have hsq : Real.sqrt y ^ 2 < Real.sin (α / 2) ^ 2 := by
          rw [Real.sq_sqrt hy0.le, hsin_end]; exact hy1
        nlinarith [Real.sqrt_nonneg y]
      refine ⟨2 * Real.arcsin (Real.sqrt y), ⟨?_, ?_⟩, ?_⟩
      · linarith [Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hy0)]
      · have h1 := Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg y]) hsy_lt
          (Real.sin_le_one _)
        rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [hα_le])] at h1; linarith
      · dsimp only
        rw [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
          Real.sin_arcsin (by linarith [Real.sqrt_nonneg y])
            (hsy_lt.le.trans (Real.sin_le_one _)), Real.sq_sqrt hy0.le]
  have hint_eq : ∫ t in (0 : ℝ)..((1 - ε) / 2),
      t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) = α := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo, ← himg,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    have hcongr : EqOn (fun θ ↦ |Real.sin (θ / 2) * Real.cos (θ / 2)| •
        ((Real.sin (θ / 2) ^ 2) ^ ((1 / 2 : ℝ) - 1) *
          (1 - Real.sin (θ / 2) ^ 2) ^ ((1 / 2 : ℝ) - 1))) (fun _ ↦ (1 : ℝ)) (Ioo 0 α) := by
      intro θ hθ
      have hs : 0 < Real.sin (θ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
          (by linarith [hθ.2, hα_le, Real.pi_pos])
      have hc : 0 < Real.cos (θ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, hα_le]⟩
      have h1s : 1 - Real.sin (θ / 2) ^ 2 = Real.cos (θ / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (θ / 2)]
      have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      have hp1 : (Real.sin (θ / 2) ^ 2) ^ ((1 / 2 : ℝ) - 1) = (Real.sin (θ / 2))⁻¹ := by
        rw [hexp, ← Real.rpow_natCast (Real.sin (θ / 2)) 2, ← Real.rpow_mul hs.le]
        norm_num [Real.rpow_neg_one]
      have hp2 : (1 - Real.sin (θ / 2) ^ 2) ^ ((1 / 2 : ℝ) - 1) = (Real.cos (θ / 2))⁻¹ := by
        rw [h1s, hexp, ← Real.rpow_natCast (Real.cos (θ / 2)) 2, ← Real.rpow_mul hc.le]
        norm_num [Real.rpow_neg_one]
      simp only [smul_eq_mul, abs_of_pos (mul_pos hs hc), hp1, hp2]
      field_simp [hs.ne', hc.ne']
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), sub_zero]
  rw [hint_eq]

/-- Closed-form evaluation of the volume-based cap fraction in dimension `n = 3`: for
`ε ∈ [0, 1)`, `I_{(1 - ε) / 2}(1, 1 / 2) = 1 - √((1 + ε) / 2) = 1 - cos (arccos ε / 2)`. -/
theorem regularizedIncompleteBeta_dim_three {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    TauCeti.regularizedIncompleteBeta ((((3 : ℕ) : ℝ) - 1) / 2) (1 / 2) ((1 - ε) / 2) =
      1 - Real.cos (Real.arccos ε / 2) := by
  rw [show ((((3 : ℕ) : ℝ) - 1) / 2) = 1 by norm_num,
    TauCeti.regularizedIncompleteBeta_one_left (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : (0 : ℝ) ≤ (1 - ε) / 2) (by linarith : (1 - ε) / 2 ≤ 1)]
  have hcos_nn : 0 ≤ Real.cos (Real.arccos ε / 2) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.arccos_nonneg ε, Real.pi_pos], by linarith [Real.arccos_le_pi ε]⟩
  have hsq : 1 - (1 - ε) / 2 = Real.cos (Real.arccos ε / 2) ^ 2 := by
    linarith [one_sub_cos_half_arccos_sq ⟨by linarith, hε1.le⟩]
  rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq hcos_nn]

/-- In every dimension `n ≥ 2`, there exist unit vectors `v, w` in `ℝⁿ` that are not
`(1 / 2)`-almost orthogonal (`⟪v, w⟫ = 3 / 4 > 1 / 2`), yet both the closed and open spherical
caps of angular radius `(1 / 2) / 2 = 1 / 4` around `v` and `w` are disjoint. -/
theorem exists_counterexample_half_eps_cap_characterization_of_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ v w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ¬ IsAlmostOrthogonal (1 / 2)
          (v : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n)) ∧
      Disjoint
        (closedSphericalCap (v : EuclideanSpace ℝ (Fin n)) (Real.cos ((1 / 2 : ℝ) / 2)))
        (closedSphericalCap (w : EuclideanSpace ℝ (Fin n)) (Real.cos ((1 / 2 : ℝ) / 2))) ∧
      Disjoint
        (openSphericalCap (v : EuclideanSpace ℝ (Fin n)) (Real.cos ((1 / 2 : ℝ) / 2)))
        (openSphericalCap (w : EuclideanSpace ℝ (Fin n)) (Real.cos ((1 / 2 : ℝ) / 2))) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1]
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
  let e1 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i1 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have he01 : ⟪e0, e1⟫ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left, hi01.symm]
  let v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨e0, by simpa using he0_norm⟩
  let wVec : EuclideanSpace ℝ (Fin n) := (3 / 4 : ℝ) • e0 + (Real.sqrt 7 / 4) • e1
  have hw_sq : ‖wVec‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, he01, mul_zero, mul_zero,
      mul_zero, add_zero, norm_smul, norm_smul, he0_norm, he1_norm, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, div_pow, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
    norm_num
  let w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨wVec, by simpa using (by nlinarith [norm_nonneg wVec] : ‖wVec‖ = 1)⟩
  have hinner : ⟪(v : EuclideanSpace ℝ (Fin n)), (w : EuclideanSpace ℝ (Fin n))⟫ = 3 / 4 := by
    change ⟪e0, (3 / 4 : ℝ) • e0 + (Real.sqrt 7 / 4) • e1⟫ = 3 / 4
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he0_norm, he01]
    norm_num
  have hcos_gt : (3 / 4 : ℝ) < Real.cos (1 / 2) := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 2 : ℝ))]
  have hdouble : 2 * Real.cos ((1 / 2 : ℝ) / 2) ^ 2 - 1 = Real.cos (1 / 2) := by
    have := Real.cos_two_mul ((1 / 2 : ℝ) / 2)
    rw [show 2 * ((1 / 2 : ℝ) / 2) = 1 / 2 by ring] at this; exact this.symm
  have hr_pos : 0 < Real.cos ((1 / 2 : ℝ) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hclosed : Disjoint
      (closedSphericalCap (v : EuclideanSpace ℝ (Fin n)) (Real.cos ((1 / 2 : ℝ) / 2)))
      (closedSphericalCap (w : EuclideanSpace ℝ (Fin n)) (Real.cos ((1 / 2 : ℝ) / 2))) :=
    disjoint_closedSphericalCap (a := v) (b := w) hr_pos (by linarith)
  refine ⟨v, w, ?_, hclosed, hclosed.mono
    (openSphericalCap_subset_closedSphericalCap _ _)
    (openSphericalCap_subset_closedSphericalCap _ _)⟩
  rw [isAlmostOrthogonal_iff_of_norm_eq_one
      (norm_eq_of_mem_sphere v) (norm_eq_of_mem_sphere w), hinner]
  norm_num

/-- In `ℝ²`, there exist unit vectors `v, w` that are not `(1 / 2)`-almost orthogonal, yet both
the closed and open spherical caps of angular radius `(1 / 2) / 2 = 1 / 4` around `v` and `w` are
disjoint. -/
theorem exists_counterexample_half_eps_cap_characterization :
    ∃ v w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ¬ IsAlmostOrthogonal (1 / 2)
          (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) ∧
      Disjoint
        (closedSphericalCap (v : EuclideanSpace ℝ (Fin 2)) (Real.cos ((1 / 2 : ℝ) / 2)))
        (closedSphericalCap (w : EuclideanSpace ℝ (Fin 2)) (Real.cos ((1 / 2 : ℝ) / 2))) ∧
      Disjoint
        (openSphericalCap (v : EuclideanSpace ℝ (Fin 2)) (Real.cos ((1 / 2 : ℝ) / 2)))
        (openSphericalCap (w : EuclideanSpace ℝ (Fin 2)) (Real.cos ((1 / 2 : ℝ) / 2))) :=
  exists_counterexample_half_eps_cap_characterization_of_le le_rfl

end VolumeBasedLimit

end

end Papers.arxiv_2510_23609
