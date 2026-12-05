module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayur Sawant, Abdelhamid Tayebi,
   "Constrained Stabilization on the n-Sphere with Conic and Star-shaped Constraints",
   arXiv:2509.02487v1, https://arxiv.org/abs/2509.02487v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import PaperLib.Geometry.Sphere.Girard
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Spherical Measure Nullity and Countable Boundary Lemmas

This module collects general measure-theoretic nullity lemmas on unit spheres
`Metric.sphere (0 : E) 1` and one-dimensional topological countability lemmas on `ℝ` supporting
the almost-global stabilization analysis of `arXiv:2509.02487`:

1. **Countable one-sided isolated sets in `ℝ`**: for any `A : Set ℝ`, the subsets of left-isolated
   and right-isolated points of `A` are countable
   (`Papers.«arxiv-2509.02487».countable_leftIsolated_in_real`,
   `Papers.«arxiv-2509.02487».countable_rightIsolated_in_real`).
2. **Hausdorff nullity of Lipschitz curves**: for `2 ≤ d`, the image of any closed interval
   `Set.Icc a b` under a `LipschitzOnWith` curve has zero `d`-dimensional Hausdorff and Euclidean
   Hausdorff measure (`Papers.«arxiv-2509.02487».hausdorffMeasure_image_Icc_eq_zero`,
   `Papers.«arxiv-2509.02487».euclideanHausdorffMeasure_image_Icc_eq_zero`).
3. **Spherical surface measure nullity**:
   - Subsets orthogonal to a nonzero vector and proper linear-subspace sections of
     `Metric.sphere (0 : E) 1` have zero `(volume : Measure E).toSphere` measure
     (`Papers.«arxiv-2509.02487».toSphere_image_orthogonal_eq_zero`,
     `Papers.«arxiv-2509.02487».toSphere_submodule_eq_zero_of_ne_top`,
     `Papers.«arxiv-2509.02487».toSphere_singleton_eq_zero`,
     `Papers.«arxiv-2509.02487».toSphere_image_twoPlane_eq_zero`).
   - Locally Lipschitz rays `[0, ∞) → Metric.sphere (0 : E) 1` have zero spherical surface measure
     when `3 ≤ Module.finrank ℝ E`
     (`Papers.«arxiv-2509.02487».toSphere_image_locallyLipschitz_Ici_eq_zero`).
   - Spherical null sets are preserved under Lipschitz images and preimages under maps admitting a
     globally Lipschitz left inverse
     (`Papers.«arxiv-2509.02487».toSphere_image_lipschitzOnWith_null`,
     `Papers.«arxiv-2509.02487».toSphere_preimage_of_lipschitzInverse_null`).

## Main declarations

- `Papers.«arxiv-2509.02487».countable_leftIsolated_in_real`,
  `Papers.«arxiv-2509.02487».countable_rightIsolated_in_real`
- `Papers.«arxiv-2509.02487».hausdorffMeasure_image_Icc_eq_zero`,
  `Papers.«arxiv-2509.02487».euclideanHausdorffMeasure_image_Icc_eq_zero`
- `Papers.«arxiv-2509.02487».toSphere_image_orthogonal_eq_zero`,
  `Papers.«arxiv-2509.02487».toSphere_submodule_eq_zero_of_ne_top`,
  `Papers.«arxiv-2509.02487».toSphere_singleton_eq_zero`,
  `Papers.«arxiv-2509.02487».toSphere_image_twoPlane_eq_zero`,
  `Papers.«arxiv-2509.02487».toSphere_image_locallyLipschitz_Ici_eq_zero`,
  `Papers.«arxiv-2509.02487».toSphere_image_lipschitzOnWith_null`,
  `Papers.«arxiv-2509.02487».toSphere_preimage_of_lipschitzInverse_null`

## Source correspondence

- `main.tex` (`\label{proof:main_theorem}`, almost-global
  attractivity on the unit sphere: nullity of equilibrium great circles, two-plane sections,
  trajectory images, and countable boundary-crossing arguments on `ℝ`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2509_02487

/-! ### Countable One-Sided Isolated Sets in `ℝ` -/

section CountableIsolation

/-- For any subset `A : Set ℝ`, the set of left-isolated points of `A` is countable. -/
theorem countable_leftIsolated_in_real (A : Set ℝ) :
    {x ∈ A | ∃ δ > 0, Set.Ioo (x - δ) x ⊆ Aᶜ}.Countable := by
  classical
  let S : Set ℝ := {x ∈ A | ∃ δ > 0, Set.Ioo (x - δ) x ⊆ Aᶜ}
  have hrat : ∀ x : S, ∃ q : ℚ, (q : ℝ) < x.1 ∧ Set.Ioo (q : ℝ) x.1 ⊆ Aᶜ := by
    rintro ⟨x, hxA, δ, hδ, hsub⟩
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (sub_lt_self x hδ)
    exact ⟨q, hq_hi, fun t ht ↦ hsub ⟨hq_lo.trans ht.1, ht.2⟩⟩
  choose q hq_lt hq_sub using hrat
  have hq_inj : Function.Injective q := by
    intro x y hxy
    rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
    · have hmem : x.1 ∈ Set.Ioo (q y : ℝ) y.1 := ⟨hxy ▸ hq_lt x, hlt⟩
      exact False.elim ((hq_sub y hmem) x.2.1)
    · exact Subtype.ext heq
    · have hmem : y.1 ∈ Set.Ioo (q x : ℝ) x.1 := ⟨hxy.symm ▸ hq_lt y, hgt⟩
      exact False.elim ((hq_sub x hmem) y.2.1)
  exact hq_inj.countable

/-- For any subset `A : Set ℝ`, the set of right-isolated points of `A` is countable. -/
theorem countable_rightIsolated_in_real (A : Set ℝ) :
    {x ∈ A | ∃ δ > 0, Set.Ioo x (x + δ) ⊆ Aᶜ}.Countable := by
  have hleft := (countable_leftIsolated_in_real (Neg.neg ⁻¹' A)).preimage_of_injOn
    (f := Neg.neg) neg_injective.injOn
  refine hleft.mono ?_
  rintro x ⟨hxA, δ, hδ, hsub⟩
  refine ⟨by simpa using hxA, δ, hδ, fun t ht ↦ ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_preimage]
  exact hsub ⟨by linarith [ht.2], by linarith [ht.1]⟩

end CountableIsolation

/-! ### Hausdorff Nullity of Lipschitz Curves on Compact Intervals -/

section HausdorffIcc

/-- For `d ≥ 2`, the image of any closed interval `Set.Icc a b` under a `LipschitzOnWith` curve
into an extended metric Borel space has zero `d`-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_image_Icc_eq_zero {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {d : ℕ} (hd : 2 ≤ d)
    {K : ℝ≥0} {γ : ℝ → X} {a b : ℝ} (hγ : LipschitzOnWith K γ (Set.Icc a b)) :
    μH[(d : ℝ)] (γ '' Set.Icc a b) = 0 := by
  have h1 : (μH[(1 : ℝ)] : Measure ℝ) (Set.Icc a b) ≠ ⊤ := by
    rw [hausdorffMeasure_real, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hd_lt : (1 : ℝ) < (d : ℝ) := by
    exact_mod_cast (by omega : 1 < d)
  have hIcc : (μH[(d : ℝ)] : Measure ℝ) (Set.Icc a b) = 0 :=
    (Measure.hausdorffMeasure_zero_or_top hd_lt (Set.Icc a b)).resolve_right h1
  have hle := hγ.hausdorffMeasure_image_le (Nat.cast_nonneg d)
  rw [hIcc, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- For `d ≥ 2`, the image of any closed interval `Set.Icc a b` under a `LipschitzOnWith` curve
into an extended metric Borel space has zero `d`-dimensional Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_image_Icc_eq_zero {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {d : ℕ} (hd : 2 ≤ d)
    {K : ℝ≥0} {γ : ℝ → X} {a b : ℝ} (hγ : LipschitzOnWith K γ (Set.Icc a b)) :
    μHE[d] (γ '' Set.Icc a b) = 0 := by
  rw [Measure.euclideanHausdorffMeasure_eq_zero_iff]
  exact hausdorffMeasure_image_Icc_eq_zero hd hγ

end HausdorffIcc

/-! ### Spherical Surface Measure Nullity -/

section SphericalNullity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Any subset of `Metric.sphere (0 : E) 1` orthogonal to a nonzero vector has zero spherical
surface measure `(volume : Measure E).toSphere`. -/
theorem toSphere_image_orthogonal_eq_zero {S : Set (Metric.sphere (0 : E) 1)}
    (hS : ∃ v : E, v ≠ 0 ∧ ∀ x ∈ S, ⟪(x : E), v⟫_ℝ = 0) :
    (volume : Measure E).toSphere S = 0 := by
  rcases hS with ⟨v, hv, horth⟩
  exact measure_mono_null (fun x hx ↦ horth x hx)
    (InnerProductGeometry.toSphere_volume_greatCircle_eq_zero hv)

/-- The intersection of `Metric.sphere (0 : E) 1` with any proper linear subspace `W ≠ ⊤` has
zero spherical surface measure `(volume : Measure E).toSphere`. -/
theorem toSphere_submodule_eq_zero_of_ne_top {W : Submodule ℝ E} (hW : W ≠ ⊤) :
    (volume : Measure E).toSphere {x : Metric.sphere (0 : E) 1 | (x : E) ∈ W} = 0 := by
  have hlt : Module.finrank ℝ W < Module.finrank ℝ E := by
    simpa [finrank_top] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW)
  have hpos : 0 < Module.finrank ℝ Wᗮ := by
    have hsum := W.finrank_add_finrank_orthogonal
    omega
  have : Nontrivial Wᗮ := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨v, hv_mem⟩, hv_ne⟩ := exists_ne (0 : Wᗮ)
  have hv : v ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext h0)
  exact toSphere_image_orthogonal_eq_zero
    ⟨v, hv, fun x hx ↦ W.inner_right_of_mem_orthogonal hx hv_mem⟩

/-- When `2 ≤ Module.finrank ℝ E`, every singleton on `Metric.sphere (0 : E) 1` has zero
spherical surface measure `(volume : Measure E).toSphere`. -/
theorem toSphere_singleton_eq_zero (hd : 2 ≤ Module.finrank ℝ E)
    (x : Metric.sphere (0 : E) 1) :
    (volume : Measure E).toSphere ({x} : Set (Metric.sphere (0 : E) 1)) = 0 := by
  have hne : Submodule.span ℝ ({(x : E)} : Set E) ≠ ⊤ := fun htop ↦ by
    have hle : Module.finrank ℝ (Submodule.span ℝ ({(x : E)} : Set E)) ≤ 1 :=
      (finrank_span_le_card _).trans (by simp)
    rw [htop, finrank_top] at hle
    omega
  refine measure_mono_null (fun y hy ↦ ?_) (toSphere_submodule_eq_zero_of_ne_top hne)
  simp only [Set.mem_singleton_iff] at hy
  subst hy
  exact Submodule.subset_span (Set.mem_singleton _)

/-- When `3 ≤ Module.finrank ℝ E`, the intersection of `Metric.sphere (0 : E) 1` with the
linear span of any two vectors `a, b : E` has zero spherical surface measure. -/
theorem toSphere_image_twoPlane_eq_zero (hd : 3 ≤ Module.finrank ℝ E) (a b : E) :
    (volume : Measure E).toSphere
      {x : Metric.sphere (0 : E) 1 | (x : E) ∈ Submodule.span ℝ {a, b}} = 0 := by
  have hne : Submodule.span ℝ ({a, b} : Set E) ≠ ⊤ := fun htop ↦ by
    have hle : Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set E)) ≤ 2 :=
      (finrank_span_le_ncard ({a, b} : Set E) (Set.toFinite _)).trans
        ((Set.ncard_insert_le a {b}).trans (by simp))
    rw [htop, finrank_top] at hle
    omega
  exact toSphere_submodule_eq_zero_of_ne_top hne

/-- When `3 ≤ Module.finrank ℝ E`, the image of `Set.Ici 0` under a locally Lipschitz ray
`γ : ℝ → Metric.sphere (0 : E) 1` has zero spherical surface measure. -/
theorem toSphere_image_locallyLipschitz_Ici_eq_zero
    (hd : 3 ≤ Module.finrank ℝ E) {γ : ℝ → Metric.sphere (0 : E) 1}
    (hγ : ∀ N : ℕ, ∃ K : ℝ≥0, LipschitzOnWith K γ (Set.Icc 0 (N : ℝ))) :
    (volume : Measure E).toSphere (γ '' Set.Ici 0) = 0 := by
  have hemb := MeasurableEmbedding.subtype_coe
    (Metric.isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet
  have hsub : γ '' Set.Ici (0 : ℝ) ⊆ ⋃ N : ℕ, γ '' Set.Icc (0 : ℝ) (N : ℝ) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨N, hN⟩ := exists_nat_ge t
    exact Set.mem_iUnion.mpr ⟨N, t, ⟨ht, hN⟩, rfl⟩
  refine measure_mono_null hsub (measure_iUnion_null fun N ↦ ?_)
  obtain ⟨K, hK⟩ := hγ N
  rw [TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure, hemb.comap_apply,
    ← Set.image_comp]
  exact euclideanHausdorffMeasure_image_Icc_eq_zero (by omega)
    (isometry_subtype_coe.lipschitzWith.comp_lipschitzOnWith hK)

/-- The image of a `(volume : Measure E).toSphere`-null set on `Metric.sphere (0 : E) 1` under
a `LipschitzOnWith` map is `(volume : Measure E).toSphere`-null. -/
theorem toSphere_image_lipschitzOnWith_null {K : ℝ≥0}
    {g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    {S : Set (Metric.sphere (0 : E) 1)} (hg : LipschitzOnWith K g S)
    (hS : (volume : Measure E).toSphere S = 0) :
    (volume : Measure E).toSphere (g '' S) = 0 := by
  have hemb := MeasurableEmbedding.subtype_coe
    (Metric.isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet
  have hS_he : μHE[Module.finrank ℝ E - 1] (Subtype.val '' S) = 0 := by
    rw [← hemb.comap_apply, ← TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure]
    exact hS
  have hS_h : μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] S = 0 := by
    rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg _)) S]
    exact Measure.euclideanHausdorffMeasure_eq_zero_iff.mp hS_he
  have hg_h : μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (g '' S) = 0 := by
    have hle := hg.hausdorffMeasure_image_le (Nat.cast_nonneg (Module.finrank ℝ E - 1))
    rw [hS_h, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  rw [TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure, hemb.comap_apply,
    Measure.euclideanHausdorffMeasure_eq_zero_iff,
    isometry_subtype_coe.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg _))]
  exact hg_h

/-- If `f, g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1` satisfy `∀ x, g (f x) = x`
and `g` is globally Lipschitz, then preimages of `(volume : Measure E).toSphere`-null sets under
`f` are `(volume : Measure E).toSphere`-null. -/
theorem toSphere_preimage_of_lipschitzInverse_null {K : ℝ≥0}
    {f g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    (hgf : ∀ x, g (f x) = x) (hg : LipschitzWith K g)
    {S : Set (Metric.sphere (0 : E) 1)} (hS : (volume : Measure E).toSphere S = 0) :
    (volume : Measure E).toSphere (f ⁻¹' S) = 0 :=
  measure_mono_null (s := f ⁻¹' S) (t := g '' S) (fun x hx ↦ ⟨f x, hx, hgf x⟩)
    (toSphere_image_lipschitzOnWith_null hg.lipschitzOnWith hS)

end SphericalNullity

end Papers.arxiv_2509_02487
