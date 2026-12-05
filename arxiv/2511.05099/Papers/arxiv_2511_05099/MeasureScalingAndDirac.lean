module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Roychowdhury, "Optimal
   Quantization on Spherical Surfaces: Continuous and Discrete Models -- A Beginner-Friendly
   Expository Study", arXiv:2511.05099, https://arxiv.org/abs/2511.05099. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05099.SphericalGeometry
public import Papers.arxiv_2511_05099.QuantizationFoundations

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Radial Projection, Metric Scaling, and Discrete/Dirac Helpers

Shared Section 1 metric scaling invariance, radial projection onto `GeodesicUnitSphere`, finite
weighted Dirac integration lemmas, and discrete uniform arc measures from Mrinal Kanti
Roychowdhury, *Optimal Quantization on Spherical Surfaces: Continuous and Discrete Models -- A
Beginner-Friendly Expository Study* (`arXiv:2511.05099`, staged TeX dated 2025-12-24), verified
with standard Lean axioms.

## Main declarations

* **Radial projection onto `GeodesicUnitSphere`**: `geodesicRadialProj`,
  `geodesicRadialProj_def`, `geodesicRadialProj_toVec`.
* **Metric scaling invariance**: `distortionOrder_map_scaling`, `quantErrorOrder_map_scaling`,
  `quantizationError_map_scaling`, `isOptimalCodebookOrder_map_scaling`,
  `isOptimalNMeans_map_scaling`, `isOptimalNMeans_map_scaling_iff`.
* **Finite Dirac-sum integration**: `integrable_finset_sum_ofReal_dirac`,
  `integral_finset_sum_ofReal_dirac`, `frechetSqFun_finset_dirac`, `distortionError_finset_dirac`.
* **Discrete uniform arc measures**: `discreteUniformArc`, `discreteUniformArc_def`,
  `discreteUniformArcClosed`, `discreteUniformArcClosed_def`.

## Source correspondence

* **Sections 1.4 & 3 (`arXiv:2511.05099`)**: `geodesicRadialProj` (radial normalization to
  `GeodesicUnitSphere`).
* **Sections 1.8 & 1.10–1.11 (`arXiv:2511.05099`)**: `distortionOrder_map_scaling`,
  `quantErrorOrder_map_scaling`, `quantizationError_map_scaling`,
  `isOptimalCodebookOrder_map_scaling`, `isOptimalNMeans_map_scaling`, and finite Dirac-sum
  integration (`integrable_finset_sum_ofReal_dirac`, `integral_finset_sum_ofReal_dirac`,
  `frechetSqFun_finset_dirac`, `distortionError_finset_dirac`).
* **Section 6.2 & Example 8.4 (`arXiv:2511.05099`)**: `discreteUniformArc` and
  `discreteUniformArcClosed`.
-/

public section
noncomputable section

namespace Papers.arxiv_2511_05099

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace Real

/-! ### 1. Radial Projection, Scaling Invariance, and Dirac Integration -/

section GeodesicRadialProj
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial normalization `(1 / ‖m‖) • m` of `m ≠ 0` onto `GeodesicUnitSphere E`. -/
def geodesicRadialProj {m : E} (hm : m ≠ 0) : GeodesicUnitSphere E :=
  ⟨sphereRadialProj zero_lt_one hm⟩

theorem geodesicRadialProj_def {m : E} (hm : m ≠ 0) :
    geodesicRadialProj hm = ⟨sphereRadialProj zero_lt_one hm⟩ := (rfl)

@[simp, grind =]
theorem geodesicRadialProj_toVec {m : E} (hm : m ≠ 0) :
    (geodesicRadialProj hm).toVec = (1 / ‖m‖) • m := by
  rw [GeodesicUnitSphere.toVec_def, geodesicRadialProj_def]
  exact coe_sphereRadialProj zero_lt_one hm

end GeodesicRadialProj

/-- Scaling invariance of `distortionOrder`: if `e : M ≃ N` scales distances by `0 < c`, then
`distortionOrder r (P.map e) (α.map e.toEmbedding) hα.map = c ^ r * distortionOrder r P α hα`. -/
theorem distortionOrder_map_scaling {M N : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [BorelSpace M] [PseudoMetricSpace N] [MeasurableSpace N] [BorelSpace N] (e : M ≃ N)
    {c : ℝ} (hc : 0 < c) (he : ∀ x y : M, dist (e x) (e y) = c * dist x y) (r : ℝ)
    (P : Measure M) (α : Finset M) (hα : α.Nonempty) :
    distortionOrder r (P.map e) (α.map e.toEmbedding) hα.map =
      c ^ r * distortionOrder r P α hα := by
  have he_cont : Continuous e :=
    Metric.continuous_iff.2 fun x ε hε ↦
      ⟨ε / c, div_pos hε hc, fun y hy ↦ by rw [he, mul_comm]; exact (lt_div_iff₀ hc).1 hy⟩
  rw [distortionOrder_def, distortionOrder_def,
    integral_map he_cont.measurable.aemeasurable
      (((continuous_pointSetDist hα.map).measurable.pow_const r).aestronglyMeasurable),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  have hpt : pointSetDist (α.map e.toEmbedding) hα.map (e x) = c * pointSetDist α hα x := by
    simp only [pointSetDist_def, Finset.inf'_map, Function.comp_def,
      Function.Embedding.coeFn_mk]
    rw [Finset.inf'_congr hα rfl fun a _ ↦ he x a]
    refine le_antisymm ?_ (Finset.le_inf' hα _ fun a ha ↦ ?_)
    · obtain ⟨b, hb, hmin⟩ := Finset.exists_mem_eq_inf' hα fun u ↦ dist x u
      rw [hmin]; exact Finset.inf'_le (fun a ↦ c * dist x a) hb
    · exact mul_le_mul_of_nonneg_left (Finset.inf'_le (fun u ↦ dist x u) ha) hc.le
  rw [hpt, Real.mul_rpow hc.le (pointSetDist_nonneg hα x)]

/-- Scaling invariance of `quantErrorOrder`: if `e : M ≃ N` scales distances by `0 < c`, then
`quantErrorOrder n r (P.map e) = c ^ r * quantErrorOrder n r P` for all `r : ℝ`. -/
theorem quantErrorOrder_map_scaling {M N : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [BorelSpace M] [PseudoMetricSpace N] [MeasurableSpace N] [BorelSpace N] (e : M ≃ N)
    {c : ℝ} (hc : 0 < c) (he : ∀ x y : M, dist (e x) (e y) = c * dist x y) (n : ℕ) (r : ℝ)
    (P : Measure M) :
    quantErrorOrder n r (P.map e) = c ^ r * quantErrorOrder n r P := by
  have hcongr : ∀ {β₁ β₂ : Finset N}, β₁ = β₂ → ∀ (h₁ : β₁.Nonempty) (h₂ : β₂.Nonempty),
      distortionOrder r (P.map e) β₁ h₁ = distortionOrder r (P.map e) β₂ h₂ := by
    rintro β₁ _ rfl _ _; rfl
  let S : Set ℝ :=
    {v : ℝ | ∃ (α : Finset M) (hα : α.Nonempty), α.card ≤ n ∧ v = distortionOrder r P α hα}
  have hset : {v : ℝ | ∃ (β : Finset N) (hβ : β.Nonempty),
      β.card ≤ n ∧ v = distortionOrder r (P.map e) β hβ} = (fun v ↦ c ^ r * v) '' S := by
    ext v; constructor
    · rintro ⟨β, hβ, hcard, rfl⟩
      let α : Finset M := β.map e.symm.toEmbedding
      have hmap : α.map e.toEmbedding = β := by ext y; simp [α]
      refine ⟨distortionOrder r P α hβ.map, ⟨α, hβ.map, by simpa [α] using hcard, rfl⟩, ?_⟩
      dsimp only
      rw [← distortionOrder_map_scaling e hc he r P α hβ.map]
      exact hcongr hmap hβ.map.map hβ
    · rintro ⟨_, ⟨α, hα, hcard, rfl⟩, rfl⟩
      exact ⟨α.map e.toEmbedding, hα.map, by simpa using hcard,
        (distortionOrder_map_scaling e hc he r P α hα).symm⟩
  rw [quantErrorOrder_def, hset, quantErrorOrder_def]
  set a : ℝ := c ^ r
  have ha : 0 ≤ a := Real.rpow_nonneg hc.le r
  have hSbdd : BddBelow S :=
    ⟨0, fun _ ⟨α, hα, _, hv⟩ ↦ hv ▸ distortionOrder_nonneg r P α hα⟩
  rcases S.eq_empty_or_nonempty with hS | hSne
  · have hS' :
        {v : ℝ | ∃ (α : Finset M) (hα : α.Nonempty), α.card ≤ n ∧ v = distortionOrder r P α hα} =
          ∅ := hS
    rw [hS, Set.image_empty, Real.sInf_empty, hS', Real.sInf_empty, mul_zero]
  · have himg_bdd : BddBelow ((fun v ↦ a * v) '' S) := by
      obtain ⟨m, hm⟩ := hSbdd
      exact ⟨a * m, fun _ ⟨v, hv, h⟩ ↦ h ▸ mul_le_mul_of_nonneg_left (hm hv) ha⟩
    refine le_antisymm ?_ (le_csInf (hSne.image _) ?_)
    · rcases ha.eq_or_lt with ha0 | hapos
      · obtain ⟨v₀, hv₀⟩ := hSne
        have hle := csInf_le himg_bdd ⟨v₀, hv₀, rfl⟩
        rw [← ha0] at hle ⊢
        simp only [zero_mul] at hle ⊢
        exact hle
      · rw [mul_comm a, ← div_le_iff₀ hapos]
        refine le_csInf hSne fun v hv ↦ (div_le_iff₀ hapos).2 ?_
        rw [mul_comm]
        exact csInf_le himg_bdd ⟨v, hv, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hSbdd hv) ha

/-- Squared-distance scaling invariance
`ProbabilityTheory.quantizationError n (P.map e) = c ^ 2 * ProbabilityTheory.quantizationError n P`.
-/
theorem quantizationError_map_scaling {M N : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [BorelSpace M] [PseudoMetricSpace N] [MeasurableSpace N] [BorelSpace N] (e : M ≃ N)
    {c : ℝ} (hc : 0 < c) (he : ∀ x y : M, dist (e x) (e y) = c * dist x y) (n : ℕ)
    (P : Measure M) :
    ProbabilityTheory.quantizationError n (P.map e) =
      c ^ 2 * ProbabilityTheory.quantizationError n P := by
  simpa only [← quantErrorOrder_two_eq_quantizationError, Real.rpow_two] using
    quantErrorOrder_map_scaling e hc he n 2 P

/-- Optimal order-`r` codebooks are preserved under distance-scaling equivalences `e : M ≃ N`. -/
theorem isOptimalCodebookOrder_map_scaling {M N : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [BorelSpace M] [PseudoMetricSpace N] [MeasurableSpace N] [BorelSpace N] (e : M ≃ N)
    {c : ℝ} (hc : 0 < c) (he : ∀ x y : M, dist (e x) (e y) = c * dist x y) (n : ℕ) (r : ℝ)
    (P : Measure M) (α : Finset M) :
    IsOptimalCodebookOrder n r (P.map e) (α.map e.toEmbedding) ↔
      IsOptimalCodebookOrder n r P α := by
  rw [isOptimalCodebookOrder_iff, isOptimalCodebookOrder_iff]
  have hcr : c ^ r ≠ 0 := (Real.rpow_pos_of_pos hc r).ne'
  constructor
  · rintro ⟨hmap, hcard, herr⟩
    have hα : α.Nonempty := Finset.map_nonempty.1 hmap
    refine ⟨hα, by simpa using hcard, ?_⟩
    have herr' : distortionOrder r (P.map e) (α.map e.toEmbedding) hα.map =
        quantErrorOrder n r (P.map e) := herr
    rw [distortionOrder_map_scaling e hc he r P α hα,
      quantErrorOrder_map_scaling e hc he n r P] at herr'
    exact mul_left_cancel₀ hcr herr'
  · rintro ⟨hα, hcard, herr⟩
    refine ⟨hα.map, by simpa using hcard, ?_⟩
    rw [distortionOrder_map_scaling e hc he r P α hα,
      quantErrorOrder_map_scaling e hc he n r P, herr]

/-- Optimal `n`-means are preserved under distance-scaling equivalences `e : M ≃ N`. -/
theorem isOptimalNMeans_map_scaling {M N : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [BorelSpace M] [PseudoMetricSpace N] [MeasurableSpace N] [BorelSpace N] (e : M ≃ N)
    {c : ℝ} (hc : 0 < c) (he : ∀ x y : M, dist (e x) (e y) = c * dist x y) (n : ℕ)
    (P : Measure M) (α : Finset M) :
    ProbabilityTheory.IsOptimalNMeans n (P.map e) (α.map e.toEmbedding) ↔
      ProbabilityTheory.IsOptimalNMeans n P α := by
  rw [← isOptimalCodebookOrder_two_iff_isOptimalNMeans,
    ← isOptimalCodebookOrder_two_iff_isOptimalNMeans]
  exact isOptimalCodebookOrder_map_scaling e hc he n 2 P α

/-- Pulling back optimal `n`-means `β : Finset N` under a distance-scaling equivalence
`e : M ≃ N`. -/
theorem isOptimalNMeans_map_scaling_iff {M N : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [BorelSpace M] [PseudoMetricSpace N] [MeasurableSpace N] [BorelSpace N] (e : M ≃ N)
    {c : ℝ} (hc : 0 < c) (he : ∀ x y : M, dist (e x) (e y) = c * dist x y) (n : ℕ)
    (P : Measure M) (β : Finset N) :
    ProbabilityTheory.IsOptimalNMeans n (P.map e) β ↔
      ProbabilityTheory.IsOptimalNMeans n P (β.map e.symm.toEmbedding) := by
  have hβ : (β.map e.symm.toEmbedding).map e.toEmbedding = β := by ext y; simp
  rw [← isOptimalNMeans_map_scaling e hc he n P (β.map e.symm.toEmbedding), hβ]

/-- Any real-valued function is integrable with respect to a finite nonnegative-weighted sum of
Dirac measures. -/
theorem integrable_finset_sum_ofReal_dirac {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → M)
    (f : M → ℝ) :
    Integrable f (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih

/-- Bochner integral of `f : M → ℝ` against a finite nonnegative-weighted sum of Dirac measures.
-/
theorem integral_finset_sum_ofReal_dirac {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (x : ι → M) (f : M → ℝ) :
    ∫ z, f z ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) =
      ∑ i ∈ s, w i * f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        (integrable_finset_sum_ofReal_dirac s w x f),
      integral_smul_measure, ENNReal.toReal_ofReal hwa, smul_eq_mul, integral_dirac, ih hws]

/-- Squared-distance Fréchet functional `ProbabilityTheory.frechetSqFun` of a finite
nonnegative-weighted sum of Dirac measures. -/
theorem frechetSqFun_finset_dirac {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [MeasurableSingletonClass M] {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (x : ι → M) (a : M) :
    ProbabilityTheory.frechetSqFun (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) a =
      ∑ i ∈ s, w i * dist (x i) a ^ 2 := by
  rw [frechetSqFun_eq_integral_dist_sq]
  exact integral_finset_sum_ofReal_dirac s w hw x _

/-- Squared-distance codebook distortion `ProbabilityTheory.distortionError` of a finite
nonnegative-weighted sum of Dirac measures. -/
theorem distortionError_finset_dirac {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [MeasurableSingletonClass M] {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (x : ι → M) (α : Finset M) (hα : α.Nonempty) :
    ProbabilityTheory.distortionError (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) α =
      ∑ i ∈ s, w i * pointSetDist α hα (x i) ^ 2 := by
  rw [← distortionOrder_two_eq_distortionError _ α hα, distortionOrder_def]
  simp only [Real.rpow_two]
  exact integral_finset_sum_ofReal_dirac s w hw x _

/-! ### 2. Discrete Uniform Arc Measures -/

/-- Discrete-uniform probability measure on `m` endpoint-inclusive equally spaced points
`i * L / (m - 1)` (`i : Fin m`) spanning an arc of length `L`. -/
def discreteUniformArc (m : ℕ) (L : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (m : ℝ))⁻¹ • ∑ i : Fin m, Measure.dirac ((i : ℝ) * L / ((m : ℝ) - 1))

theorem discreteUniformArc_def (m : ℕ) (L : ℝ) : discreteUniformArc m L =
    (ENNReal.ofReal (m : ℝ))⁻¹ • ∑ i : Fin m, Measure.dirac ((i : ℝ) * L / ((m : ℝ) - 1)) := (rfl)

/-- Discrete-uniform probability measure on `m` equally spaced points `i * L / m` (`i : Fin m`)
with step `L / m` (as in the closed-circle spacing formula of Theorem 6.2.3(ii)). -/
def discreteUniformArcClosed (m : ℕ) (L : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (m : ℝ))⁻¹ • ∑ i : Fin m, Measure.dirac ((i : ℝ) * L / (m : ℝ))

theorem discreteUniformArcClosed_def (m : ℕ) (L : ℝ) : discreteUniformArcClosed m L =
    (ENNReal.ofReal (m : ℝ))⁻¹ • ∑ i : Fin m, Measure.dirac ((i : ℝ) * L / (m : ℝ)) := (rfl)

end Papers.arxiv_2511_05099
end
