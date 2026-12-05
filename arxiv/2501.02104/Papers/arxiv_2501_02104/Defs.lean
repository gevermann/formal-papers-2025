module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip S. Chodrow, "Equivalence of
   Informations Characterizes Bregman Divergences", arXiv:2501.02104 (v1),
   https://arxiv.org/abs/2501.02104. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Bregman Divergences, Information Measures, and Information Equivalence

This module formalizes the foundational definitions and forward agreement result from
Philip S. Chodrow's preprint *Equivalence of Informations Characterizes Bregman Divergences*
(`arXiv:2501.02104v1`): the domain-restricted Bregman divergence `bregmanDivOn` on the affine span
of a convex set `C`, the Jensen gap information `jensenGapInfo`, divergence predicates
`IsDivergenceOn` and `IsRelIntDivergenceOn`, the divergence information `divergenceInfo`, the
information equivalence property `InformationEquivalence`, and the forward Bregman agreement
theorem.

## Main declarations

- `Papers.arxiv_2501_02104.bregmanDivOn`, `Papers.arxiv_2501_02104.bregmanDivOn_def`,
  `Papers.arxiv_2501_02104.bregmanDivOn_self`, `Papers.arxiv_2501_02104.bregmanDivOn_eq_of_mem`,
  `Papers.arxiv_2501_02104.bregmanDivOn_eq_of_hasFDerivWithinAt`,
  `Papers.arxiv_2501_02104.bregmanDivOn_eq_bregmanDivergence`,
  `Papers.arxiv_2501_02104.bregmanDivOn_eq_sub_inner_gradient`,
  `Papers.arxiv_2501_02104.bregmanDivOn_nonneg`,
  `Papers.arxiv_2501_02104.bregmanDivOn_pos_of_ne`,
  `Papers.arxiv_2501_02104.bregmanDivOn_eq_zero_iff`: intrinsic Bregman divergence on the affine
  span of `C`, identifications with Fréchet derivatives, `bregmanDivergence`, and inner products
  with gradients, nonnegativity, strict off-diagonal positivity, and zero-locus characterization.
- `Papers.arxiv_2501_02104.jensenGapInfo`, `Papers.arxiv_2501_02104.jensenGapInfo_def`,
  `Papers.arxiv_2501_02104.jensenGapInfo_nonneg`,
  `Papers.arxiv_2501_02104.jensenGapInfo_eq_zero_iff`: Jensen gap information and its
  nonnegativity and equality characterization.
- `Papers.arxiv_2501_02104.IsDivergenceOn`, `Papers.arxiv_2501_02104.isDivergenceOn_def`,
  `Papers.arxiv_2501_02104.isDivergenceOn_iff`,
  `Papers.arxiv_2501_02104.IsDivergenceOn.isRelIntDivergenceOn`,
  `Papers.arxiv_2501_02104.IsDivergenceOn.self`,
  `Papers.arxiv_2501_02104.IsRelIntDivergenceOn`,
  `Papers.arxiv_2501_02104.isRelIntDivergenceOn_def`,
  `Papers.arxiv_2501_02104.isRelIntDivergenceOn_iff`,
  `Papers.arxiv_2501_02104.IsRelIntDivergenceOn.self`,
  `Papers.arxiv_2501_02104.isRelIntDivergenceOn_bregmanDivOn`: divergence predicates on `C` and on
  `C × intrinsicInterior ℝ C`.
- `Papers.arxiv_2501_02104.divergenceInfo`, `Papers.arxiv_2501_02104.divergenceInfo_def`,
  `Papers.arxiv_2501_02104.divergenceInfo_nonneg`,
  `Papers.arxiv_2501_02104.divergenceInfo_eq_zero_iff`: divergence information relative to the
  centroid and its nonnegativity and vanishing criterion.
- `Papers.arxiv_2501_02104.InformationEquivalence`,
  `Papers.arxiv_2501_02104.informationEquivalence_def`,
  `Papers.arxiv_2501_02104.informationEquivalence_iff`,
  `Papers.arxiv_2501_02104.InformationEquivalence.eq_of_fintype`,
  `Papers.arxiv_2501_02104.InformationEquivalence.of_isProbDist`,
  `Papers.arxiv_2501_02104.jensenGapInfo_eq_divergenceInfo_bregmanDivOn`,
  `Papers.arxiv_2501_02104.informationEquivalence_bregmanDivOn`,
  `Papers.arxiv_2501_02104.bregmanAgreement`,
  `Papers.arxiv_2501_02104.informationEquivalence_bregmanDivergence`: information equivalence,
  finite-index generalizations, and agreement for Bregman divergences.

## Source correspondence

- `content.tex`:
  - Section 1, Eq. (1): `bregmanDivOn` and its derivative/gradient lemmas.
  - Section 2, Definition 1 (Jensen Gap Information): `jensenGapInfo` and its properties.
  - Section 2, Definition 2 (Divergence): `IsDivergenceOn` and `IsRelIntDivergenceOn`.
  - Section 2, Definition 3, Eq. (4): `divergenceInfo`.
  - Section 2, Definition 4, Eq. (5): `InformationEquivalence`.
  - Section 2, Lemma 1:
    `jensenGapInfo_eq_divergenceInfo_bregmanDivOn`, `informationEquivalence_bregmanDivOn`,
    `bregmanAgreement`, `informationEquivalence_bregmanDivergence`.
-/

@[expose] public section

open Set Finset
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2501_02104

section BregmanDivOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The intrinsic Bregman divergence induced by `φ : E → ℝ` relative to `C : Set E`. For
`x, y ∈ affineSpan ℝ C`, it differentiates `w ↦ φ (y + w)` at `0` along the direction subspace
`(affineSpan ℝ C).direction` in the displacement `x - y`; outside `affineSpan ℝ C` it defaults to
`0`. -/
noncomputable def bregmanDivOn (C : Set E) (φ : E → ℝ) (x y : E) : ℝ :=
  @dite _ (x ∈ affineSpan ℝ C ∧ y ∈ affineSpan ℝ C) (Classical.propDecidable _)
    (fun h ↦ φ x - φ y - fderiv ℝ (fun w : (affineSpan ℝ C).direction ↦ φ (y + w)) 0
      ⟨x - y, AffineSubspace.vsub_mem_direction h.1 h.2⟩)
    (fun _ ↦ 0)

/-- Definitional unfolding of `bregmanDivOn`. -/
theorem bregmanDivOn_def (C : Set E) (φ : E → ℝ) (x y : E) :
    bregmanDivOn C φ x y =
      @dite _ (x ∈ affineSpan ℝ C ∧ y ∈ affineSpan ℝ C) (Classical.propDecidable _)
        (fun h ↦ φ x - φ y - fderiv ℝ (fun w : (affineSpan ℝ C).direction ↦ φ (y + w)) 0
          ⟨x - y, AffineSubspace.vsub_mem_direction h.1 h.2⟩)
        (fun _ ↦ 0) :=
  rfl

/-- The intrinsic Bregman divergence vanishes identically on the diagonal. -/
@[simp, grind =]
theorem bregmanDivOn_self (C : Set E) (φ : E → ℝ) (x : E) :
    bregmanDivOn C φ x x = 0 := by
  classical
  rw [bregmanDivOn_def]
  by_cases h : x ∈ affineSpan ℝ C ∧ x ∈ affineSpan ℝ C
  · rw [dite_eq_left h]
    have hzero :
        (⟨x - x, AffineSubspace.vsub_mem_direction h.1 h.2⟩ : (affineSpan ℝ C).direction) = 0 :=
      Subtype.ext (sub_self x)
    rw [hzero, map_zero]
    ring
  · exact dite_eq_right (fun h' ↦ absurd h' h)

/-- Evaluation of `bregmanDivOn C φ x y` when `x` and `y` lie in `affineSpan ℝ C`. -/
theorem bregmanDivOn_eq_of_mem {C : Set E} (φ : E → ℝ) {x y : E}
    (hx : x ∈ affineSpan ℝ C) (hy : y ∈ affineSpan ℝ C) :
    bregmanDivOn C φ x y =
      φ x - φ y - fderiv ℝ (fun w : (affineSpan ℝ C).direction ↦ φ (y + w)) 0
        ⟨x - y, AffineSubspace.vsub_mem_direction hx hy⟩ :=
  dite_eq_left ⟨hx, hy⟩

/-- Helper lemma: the affine translation `w ↦ y + w` on `(affineSpan ℝ C).direction` has Fréchet
derivative `Submodule.subtypeL` at `0`. -/
private lemma hasFDerivAt_add_subtype (C : Set E) (y : E) :
    HasFDerivAt (fun w : (affineSpan ℝ C).direction ↦ y + (w : E))
      (affineSpan ℝ C).direction.subtypeL 0 := by
  have hconst : HasFDerivAt (fun _ : (affineSpan ℝ C).direction ↦ y)
      (0 : (affineSpan ℝ C).direction →L[ℝ] E) 0 :=
    hasFDerivAt_const y 0
  have hsub : HasFDerivAt (fun w : (affineSpan ℝ C).direction ↦ (w : E))
      (affineSpan ℝ C).direction.subtypeL 0 :=
    (affineSpan ℝ C).direction.subtypeL.hasFDerivAt
  convert hconst.add hsub using 1
  simp

/-- When `y ∈ intrinsicInterior ℝ C` and `φ` has Fréchet derivative `L` within `C` at `y`,
`bregmanDivOn C φ x y` equals `φ x - φ y - L (x - y)` for all `x ∈ C`. -/
theorem bregmanDivOn_eq_of_hasFDerivWithinAt {C : Set E} {φ : E → ℝ} {L : E →L[ℝ] ℝ} {x y : E}
    (hx : x ∈ C) (hy : y ∈ intrinsicInterior ℝ C) (hL : HasFDerivWithinAt φ L C y) :
    bregmanDivOn C φ x y = φ x - φ y - L (x - y) := by
  let V := (affineSpan ℝ C).direction
  let S : Set V := {w : V | y + (w : E) ∈ C}
  have hS : S ∈ nhds (0 : V) := TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hy
  have hmaps : MapsTo (fun w : V ↦ y + (w : E)) S C := fun _ hw ↦ hw
  have hg : HasFDerivWithinAt (fun w : V ↦ y + (w : E)) V.subtypeL S 0 :=
    (hasFDerivAt_add_subtype C y).hasFDerivWithinAt
  have hL0 : HasFDerivWithinAt φ L C (y + ((0 : V) : E)) := by simpa using hL
  have hcomp : HasFDerivAt (fun w : V ↦ φ (y + w)) (L.comp V.subtypeL) 0 :=
    (HasFDerivWithinAt.comp (f := fun w : V ↦ y + (w : E)) (0 : V) hL0 hg hmaps).hasFDerivAt hS
  rw [bregmanDivOn_eq_of_mem φ (subset_affineSpan ℝ C hx)
    (subset_affineSpan ℝ C (intrinsicInterior_subset hy)), hcomp.fderiv]
  rfl

/-- On `affineSpan ℝ C`, if `φ` is Fréchet differentiable at `y`, then `bregmanDivOn C φ x y`
agrees with the ambient `bregmanDivergence φ x y`. -/
theorem bregmanDivOn_eq_bregmanDivergence {C : Set E} {φ : E → ℝ} {x y : E}
    (hx : x ∈ affineSpan ℝ C) (hy : y ∈ affineSpan ℝ C) (hφ : DifferentiableAt ℝ φ y) :
    bregmanDivOn C φ x y = bregmanDivergence φ x y := by
  let V := (affineSpan ℝ C).direction
  have hφ0 : HasFDerivAt φ (fderiv ℝ φ y) (y + ((0 : V) : E)) := by
    simpa using hφ.hasFDerivAt
  have hcomp : HasFDerivAt (fun w : V ↦ φ (y + w)) ((fderiv ℝ φ y).comp V.subtypeL) 0 :=
    HasFDerivAt.comp (f := fun w : V ↦ y + (w : E)) (0 : V) hφ0 (hasFDerivAt_add_subtype C y)
  rw [bregmanDivOn_eq_of_mem φ hx hy, hcomp.fderiv, bregmanDivergence_def]
  rfl

/-- In a Hilbert space, if `φ` is Fréchet differentiable at `y`, then on `affineSpan ℝ C` the
intrinsic Bregman divergence equals `φ x - φ y - ⟪gradient φ y, x - y⟫_ℝ`. -/
theorem bregmanDivOn_eq_sub_inner_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} {φ : H → ℝ} {x y : H}
    (hx : x ∈ affineSpan ℝ C) (hy : y ∈ affineSpan ℝ C) (hφ : DifferentiableAt ℝ φ y) :
    bregmanDivOn C φ x y = φ x - φ y - ⟪gradient φ y, x - y⟫_ℝ := by
  rw [bregmanDivOn_eq_bregmanDivergence hx hy hφ, bregmanDivergence_def, inner_gradient_left]

/-- Nonnegativity of `bregmanDivOn` for a convex potential differentiable within `C` at an
intrinsic interior point `y`. -/
theorem bregmanDivOn_nonneg {C : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ C φ) {x y : E}
    (hx : x ∈ C) (hy : y ∈ intrinsicInterior ℝ C) (hdiff : DifferentiableWithinAt ℝ φ C y) :
    0 ≤ bregmanDivOn C φ x y := by
  have hyC : y ∈ C := intrinsicInterior_subset hy
  let L := fderivWithin ℝ φ C y
  have hL : HasFDerivWithinAt φ L C y := hdiff.hasFDerivWithinAt
  let γ : ℝ →ᵃ[ℝ] E := AffineMap.lineMap y x
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) C := hφ.1.mapsTo_lineMap hyC hx
  have hg_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) (φ ∘ γ) :=
    (hφ.comp_affineMap γ).subset hmaps (convex_Icc 0 1)
  have hγ_deriv : HasDerivWithinAt γ (x - y) (Icc (0 : ℝ) 1) 0 := by
    simpa [vsub_eq_sub] using (AffineMap.hasDerivWithinAt_lineMap (s := Icc (0 : ℝ) 1) (x := 0) :
      HasDerivWithinAt (AffineMap.lineMap y x) (x -ᵥ y) (Icc (0 : ℝ) 1) 0)
  have hL0 : HasFDerivWithinAt φ L C (γ 0) := by
    simpa [γ, AffineMap.lineMap_apply_zero] using hL
  have hg_deriv : HasDerivWithinAt (φ ∘ γ) (L (x - y)) (Icc (0 : ℝ) 1) 0 :=
    HasFDerivWithinAt.comp_hasDerivWithinAt 0 hL0 hγ_deriv hmaps
  have hle : L (x - y) ≤ slope (φ ∘ γ) 0 1 :=
    hg_conv.le_slope_of_hasDerivWithinAt (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_lt_one hg_deriv
  have hslope : slope (φ ∘ γ) 0 1 = φ x - φ y := by
    simp [slope_def_field, γ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
  rw [bregmanDivOn_eq_of_hasFDerivWithinAt hx hy hL]
  linarith [hle, hslope]

/-- Strict positivity of `bregmanDivOn C φ x y` when `φ` is strictly convex on `C`, `x ∈ C`,
`y ∈ intrinsicInterior ℝ C`, `φ` is differentiable within `C` at `y`, and `x ≠ y`. -/
theorem bregmanDivOn_pos_of_ne {C : Set E} {φ : E → ℝ} (hφ : StrictConvexOn ℝ C φ) {x y : E}
    (hx : x ∈ C) (hy : y ∈ intrinsicInterior ℝ C) (hdiff : DifferentiableWithinAt ℝ φ C y)
    (hne : x ≠ y) :
    0 < bregmanDivOn C φ x y := by
  have hyC : y ∈ C := intrinsicInterior_subset hy
  let L := fderivWithin ℝ φ C y
  have hL : HasFDerivWithinAt φ L C y := hdiff.hasFDerivWithinAt
  let γ : ℝ →ᵃ[ℝ] E := AffineMap.lineMap y x
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) C := hφ.1.mapsTo_lineMap hyC hx
  have hg_strict : StrictConvexOn ℝ (Icc (0 : ℝ) 1) (φ ∘ γ) := by
    refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ ht a b ha hb hab ↦ ?_⟩
    have hγne : γ t₁ ≠ γ t₂ := by
      intro heq
      have hdiff_γ : γ t₁ - γ t₂ = (t₁ - t₂) • (x - y) := by
        simp only [γ, AffineMap.lineMap_apply_module]
        module
      rw [sub_eq_zero.mpr heq] at hdiff_γ
      exact smul_ne_zero (sub_ne_zero.mpr ht) (sub_ne_zero.mpr hne) hdiff_γ.symm
    have hcombo : γ (a • t₁ + b • t₂) = a • γ t₁ + b • γ t₂ := by
      simp only [γ, AffineMap.lineMap_apply_module, smul_eq_mul]
      have h1 : 1 - (a * t₁ + b * t₂) = a * (1 - t₁) + b * (1 - t₂) := by linarith
      rw [h1]
      module
    change φ (γ (a • t₁ + b • t₂)) < a • φ (γ t₁) + b • φ (γ t₂)
    rw [hcombo]
    exact hφ.2 (hmaps ht₁) (hmaps ht₂) hγne ha hb hab
  have hγ_deriv : HasDerivWithinAt γ (x - y) (Icc (0 : ℝ) 1) 0 := by
    simpa [vsub_eq_sub] using (AffineMap.hasDerivWithinAt_lineMap (s := Icc (0 : ℝ) 1) (x := 0) :
      HasDerivWithinAt (AffineMap.lineMap y x) (x -ᵥ y) (Icc (0 : ℝ) 1) 0)
  have hL0 : HasFDerivWithinAt φ L C (γ 0) := by
    simpa [γ, AffineMap.lineMap_apply_zero] using hL
  have hg_deriv : HasDerivWithinAt (φ ∘ γ) (L (x - y)) (Icc (0 : ℝ) 1) 0 :=
    HasFDerivWithinAt.comp_hasDerivWithinAt 0 hL0 hγ_deriv hmaps
  have hlt : L (x - y) < slope (φ ∘ γ) 0 1 :=
    hg_strict.lt_slope_of_hasDerivWithinAt (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_lt_one hg_deriv
  have hslope : slope (φ ∘ γ) 0 1 = φ x - φ y := by
    simp [slope_def_field, γ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
  rw [bregmanDivOn_eq_of_hasFDerivWithinAt hx hy hL]
  linarith [hlt, hslope]

/-- For a strictly convex potential `φ` on `C` differentiable within `C` at
`y ∈ intrinsicInterior ℝ C`, `bregmanDivOn C φ x y = 0` if and only if `x = y`. -/
theorem bregmanDivOn_eq_zero_iff {C : Set E} {φ : E → ℝ} (hφ : StrictConvexOn ℝ C φ)
    {x y : E} (hx : x ∈ C) (hy : y ∈ intrinsicInterior ℝ C)
    (hdiff : DifferentiableWithinAt ℝ φ C y) :
    bregmanDivOn C φ x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ bregmanDivOn_self C φ x⟩
  by_contra hne
  exact (bregmanDivOn_pos_of_ne hφ hx hy hdiff hne).ne' h

end BregmanDivOn

section JensenGapInfo

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]

/-- The **Jensen gap information** `I_φ(μ, X) = ∑ i, μ i * φ (X i) - φ (∑ i, μ i • X i)`
associated to a potential `φ : E → ℝ`, weights `μ : ι → ℝ`, and points `X : ι → E`. -/
def jensenGapInfo (φ : E → ℝ) (μ : ι → ℝ) (X : ι → E) : ℝ :=
  (∑ i, μ i * φ (X i)) - φ (∑ i, μ i • X i)

/-- Definitional unfolding of `jensenGapInfo`. -/
theorem jensenGapInfo_def (φ : E → ℝ) (μ : ι → ℝ) (X : ι → E) :
    jensenGapInfo φ μ X = (∑ i, μ i * φ (X i)) - φ (∑ i, μ i • X i) :=
  rfl

/-- Nonnegativity of `jensenGapInfo` by Jensen's inequality when `φ` is convex on `C` and `μ` is a
probability weight vector supported on points in `C`. -/
theorem jensenGapInfo_nonneg {C : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ C φ) {μ : ι → ℝ}
    (hμ₀ : ∀ i, 0 ≤ μ i) (hμ₁ : ∑ i, μ i = 1) {X : ι → E} (hX : ∀ i, X i ∈ C) :
    0 ≤ jensenGapInfo φ μ X := by
  have hjensen := hφ.map_sum_le (fun i _ ↦ hμ₀ i) hμ₁ (fun i _ ↦ hX i)
  rw [jensenGapInfo_def, sub_nonneg]
  simpa only [smul_eq_mul] using hjensen

/-- For a strictly convex potential `φ` on `C`, `jensenGapInfo φ μ X = 0` if and only if `X` is
constant on the support `{i | 0 < μ i}` of `μ`. -/
theorem jensenGapInfo_eq_zero_iff {C : Set E} {φ : E → ℝ} (hφ : StrictConvexOn ℝ C φ)
    {μ : ι → ℝ} (hμ₀ : ∀ i, 0 ≤ μ i) (hμ₁ : ∑ i, μ i = 1) {X : ι → E} (hX : ∀ i, X i ∈ C) :
    jensenGapInfo φ μ X = 0 ↔ ∀ i j, 0 < μ i → 0 < μ j → X i = X j := by
  classical
  rw [jensenGapInfo_def, sub_eq_zero, eq_comm]
  let s : Finset ι := Finset.univ.filter fun i ↦ 0 < μ i
  have hs₀ : ∀ i ∈ s, 0 < μ i := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hzero : ∀ i, i ∉ s → μ i = 0 := by
    intro i hi
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hμ₀ i)
  have hs₁ : ∑ i ∈ s, μ i = 1 := by
    rw [← hμ₁]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ hzero i hi
  have hsum_val : ∑ i, μ i * φ (X i) = ∑ i ∈ s, μ i • φ (X i) := by
    symm
    calc
      ∑ i ∈ s, μ i • φ (X i) = ∑ i ∈ s, μ i * φ (X i) := by simp [smul_eq_mul]
      _ = ∑ i, μ i * φ (X i) :=
        Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by simp [hzero i hi]
  have hsum_vec : ∑ i, μ i • X i = ∑ i ∈ s, μ i • X i := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by simp [hzero i hi]
  rw [hsum_val, hsum_vec]
  constructor
  · intro heq i j hi hj
    exact hφ.eq_of_le_map_sum hs₀ hs₁ (fun k _ ↦ hX k) heq.ge
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  · intro hconst
    exact (hφ.map_sum_eq_iff_of_pos hs₀ hs₁ (fun k _ ↦ hX k)).mpr fun i hi j hj ↦
      hconst i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

end JensenGapInfo

section Divergence

/-- A function `d : E → E → ℝ` is a **divergence** on `C` if `0 ≤ d x y` for all `x, y ∈ C` and
`d x y = 0 ↔ x = y`. -/
def IsDivergenceOn {E : Type*} (C : Set E) (d : E → E → ℝ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, 0 ≤ d x y ∧ (d x y = 0 ↔ x = y)

/-- Definitional unfolding of `IsDivergenceOn`. -/
theorem isDivergenceOn_def {E : Type*} (C : Set E) (d : E → E → ℝ) :
    IsDivergenceOn C d = (∀ x ∈ C, ∀ y ∈ C, 0 ≤ d x y ∧ (d x y = 0 ↔ x = y)) :=
  rfl

/-- Characterization of `IsDivergenceOn`. -/
@[simp, grind =]
theorem isDivergenceOn_iff {E : Type*} {C : Set E} {d : E → E → ℝ} :
    IsDivergenceOn C d ↔ ∀ x ∈ C, ∀ y ∈ C, 0 ≤ d x y ∧ (d x y = 0 ↔ x = y) :=
  Iff.rfl

/-- A function `d : E → E → ℝ` is a **relative-interior divergence** on `C` if `0 ≤ d x y` and
`d x y = 0 ↔ x = y` for all `x ∈ C` and `y ∈ intrinsicInterior ℝ C`. -/
def IsRelIntDivergenceOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (d : E → E → ℝ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ intrinsicInterior ℝ C, 0 ≤ d x y ∧ (d x y = 0 ↔ x = y)

/-- Definitional unfolding of `IsRelIntDivergenceOn`. -/
theorem isRelIntDivergenceOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (d : E → E → ℝ) :
    IsRelIntDivergenceOn C d =
      (∀ x ∈ C, ∀ y ∈ intrinsicInterior ℝ C, 0 ≤ d x y ∧ (d x y = 0 ↔ x = y)) :=
  rfl

/-- Characterization of `IsRelIntDivergenceOn`. -/
@[simp, grind =]
theorem isRelIntDivergenceOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {d : E → E → ℝ} :
    IsRelIntDivergenceOn C d ↔
      ∀ x ∈ C, ∀ y ∈ intrinsicInterior ℝ C, 0 ≤ d x y ∧ (d x y = 0 ↔ x = y) :=
  Iff.rfl

/-- Any divergence on `C` restricts to a relative-interior divergence on `C`. -/
theorem IsDivergenceOn.isRelIntDivergenceOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} {d : E → E → ℝ} (hd : IsDivergenceOn C d) :
    IsRelIntDivergenceOn C d :=
  fun x hx y hy ↦ hd x hx y (intrinsicInterior_subset hy)

/-- A divergence on `C` vanishes on the diagonal of `C`. -/
theorem IsDivergenceOn.self {E : Type*} {C : Set E} {d : E → E → ℝ}
    (hd : IsDivergenceOn C d) {x : E} (hx : x ∈ C) : d x x = 0 :=
  (hd x hx x hx).2.mpr rfl

/-- A relative-interior divergence on `C` vanishes on the diagonal of `intrinsicInterior ℝ C`. -/
theorem IsRelIntDivergenceOn.self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {d : E → E → ℝ} (hd : IsRelIntDivergenceOn C d)
    {y : E} (hy : y ∈ intrinsicInterior ℝ C) : d y y = 0 :=
  (hd y (intrinsicInterior_subset hy) y hy).2.mpr rfl

/-- The intrinsic Bregman divergence `bregmanDivOn C φ` of a strictly convex potential `φ`
differentiable within `C` on `intrinsicInterior ℝ C` is a relative-interior divergence on `C`. -/
theorem isRelIntDivergenceOn_bregmanDivOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {φ : E → ℝ} (hφ : StrictConvexOn ℝ C φ)
    (hdiff : ∀ y ∈ intrinsicInterior ℝ C, DifferentiableWithinAt ℝ φ C y) :
    IsRelIntDivergenceOn C (bregmanDivOn C φ) :=
  fun _ hx _ hy ↦
    ⟨bregmanDivOn_nonneg hφ.convexOn hx hy (hdiff _ hy),
      bregmanDivOn_eq_zero_iff hφ hx hy (hdiff _ hy)⟩

end Divergence

section DivergenceInfo

/-- The **divergence information** `I_d(μ, X) = ∑ i, μ i * d (X i) (∑ j, μ j • X j)` measuring the
`μ`-weighted average divergence of `X i` from the centroid `∑ j, μ j • X j`. -/
def divergenceInfo {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (d : E → E → ℝ) (μ : ι → ℝ) (X : ι → E) : ℝ :=
  ∑ i, μ i * d (X i) (∑ j, μ j • X j)

/-- Definitional unfolding of `divergenceInfo`. -/
theorem divergenceInfo_def {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (d : E → E → ℝ) (μ : ι → ℝ) (X : ι → E) :
    divergenceInfo d μ X = ∑ i, μ i * d (X i) (∑ j, μ j • X j) :=
  rfl

/-- Nonnegativity of `divergenceInfo` for a relative-interior divergence `d` on `C` when `μ` has
nonnegative weights, `X` takes values in `C`, and the centroid lies in `intrinsicInterior ℝ C`. -/
theorem divergenceInfo_nonneg {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {C : Set E} {d : E → E → ℝ} (hd : IsRelIntDivergenceOn C d) {μ : ι → ℝ}
    (hμ₀ : ∀ i, 0 ≤ μ i) {X : ι → E} (hX : ∀ i, X i ∈ C)
    (hy : (∑ j, μ j • X j) ∈ intrinsicInterior ℝ C) :
    0 ≤ divergenceInfo d μ X := by
  rw [divergenceInfo_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hμ₀ i) (hd (X i) (hX i) (∑ j, μ j • X j) hy).1

/-- For a relative-interior divergence `d` on `C` and centroid in `intrinsicInterior ℝ C`,
`divergenceInfo d μ X = 0` if and only if every point with strictly positive weight equals the
centroid. -/
theorem divergenceInfo_eq_zero_iff {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {C : Set E} {d : E → E → ℝ} (hd : IsRelIntDivergenceOn C d) {μ : ι → ℝ}
    (hμ₀ : ∀ i, 0 ≤ μ i) {X : ι → E} (hX : ∀ i, X i ∈ C)
    (hy : (∑ j, μ j • X j) ∈ intrinsicInterior ℝ C) :
    divergenceInfo d μ X = 0 ↔ ∀ i, 0 < μ i → X i = ∑ j, μ j • X j := by
  rw [divergenceInfo_def,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hμ₀ i) (hd (X i) (hX i) (∑ j, μ j • X j) hy).1]
  refine ⟨fun h i hpos ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hμi | hdi
    · exact absurd hμi hpos.ne'
    · exact (hd (X i) (hX i) (∑ j, μ j • X j) hy).2.mp hdi
  · rcases eq_or_lt_of_le (hμ₀ i) with hμi | hpos
    · rw [← hμi, zero_mul]
    · rw [(hd (X i) (hX i) (∑ j, μ j • X j) hy).2.mpr (h i hpos), mul_zero]

end DivergenceInfo

section InformationEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pair `(φ, d)` satisfies the **information equivalence property** on `C` if the Jensen gap
information `jensenGapInfo φ μ X` coincides with the divergence information `divergenceInfo d μ X`
for all `n : ℕ`, probability vectors `μ : Fin n → ℝ`, and `X : Fin n → E` in `C` whose centroid
`∑ i, μ i • X i` lies in `intrinsicInterior ℝ C`. -/
def InformationEquivalence (C : Set E) (φ : E → ℝ) (d : E → E → ℝ) : Prop :=
  ∀ {n : ℕ} (μ : Fin n → ℝ) (X : Fin n → E),
    (∀ i, 0 ≤ μ i) → (∑ i, μ i = 1) → (∀ i, X i ∈ C) →
      (∑ i, μ i • X i) ∈ intrinsicInterior ℝ C →
        jensenGapInfo φ μ X = divergenceInfo d μ X

/-- Definitional unfolding of `InformationEquivalence`. -/
theorem informationEquivalence_def (C : Set E) (φ : E → ℝ) (d : E → E → ℝ) :
    InformationEquivalence C φ d =
      (∀ {n : ℕ} (μ : Fin n → ℝ) (X : Fin n → E),
        (∀ i, 0 ≤ μ i) → (∑ i, μ i = 1) → (∀ i, X i ∈ C) →
          (∑ i, μ i • X i) ∈ intrinsicInterior ℝ C →
            jensenGapInfo φ μ X = divergenceInfo d μ X) :=
  rfl

/-- Characterization of `InformationEquivalence`. -/
@[simp, grind =]
theorem informationEquivalence_iff {C : Set E} {φ : E → ℝ} {d : E → E → ℝ} :
    InformationEquivalence C φ d ↔
      ∀ {n : ℕ} (μ : Fin n → ℝ) (X : Fin n → E),
        (∀ i, 0 ≤ μ i) → (∑ i, μ i = 1) → (∀ i, X i ∈ C) →
          (∑ i, μ i • X i) ∈ intrinsicInterior ℝ C →
            jensenGapInfo φ μ X = divergenceInfo d μ X :=
  Iff.rfl

/-- Information equivalence extends from `Fin n` to any `[Fintype ι]`. -/
theorem InformationEquivalence.eq_of_fintype {ι : Type*} [Fintype ι] {C : Set E} {φ : E → ℝ}
    {d : E → E → ℝ} (h : InformationEquivalence C φ d) {μ : ι → ℝ} {X : ι → E}
    (hμ₀ : ∀ i, 0 ≤ μ i) (hμ₁ : ∑ i, μ i = 1) (hX : ∀ i, X i ∈ C)
    (hy : (∑ i, μ i • X i) ∈ intrinsicInterior ℝ C) :
    jensenGapInfo φ μ X = divergenceInfo d μ X := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let μ' : Fin (Fintype.card ι) → ℝ := μ ∘ e.symm
  let X' : Fin (Fintype.card ι) → E := X ∘ e.symm
  have hsum_μ : ∑ k, μ' k = ∑ i, μ i :=
    Fintype.sum_equiv e.symm μ' μ fun _ ↦ rfl
  have hsum_vec : ∑ k, μ' k • X' k = ∑ i, μ i • X i :=
    Fintype.sum_equiv e.symm (fun k ↦ μ' k • X' k) (fun i ↦ μ i • X i) fun _ ↦ rfl
  have hsum_φ : ∑ k, μ' k * φ (X' k) = ∑ i, μ i * φ (X i) :=
    Fintype.sum_equiv e.symm (fun k ↦ μ' k * φ (X' k)) (fun i ↦ μ i * φ (X i)) fun _ ↦ rfl
  have hsum_d :
      ∑ k, μ' k * d (X' k) (∑ j, μ' j • X' j) = ∑ i, μ i * d (X i) (∑ j, μ j • X j) := by
    rw [hsum_vec]
    exact Fintype.sum_equiv e.symm (fun k ↦ μ' k * d (X' k) (∑ j, μ j • X j))
      (fun i ↦ μ i * d (X i) (∑ j, μ j • X j)) fun _ ↦ rfl
  have heq := h μ' X' (fun k ↦ hμ₀ (e.symm k)) (hsum_μ.trans hμ₁) (fun k ↦ hX (e.symm k))
    (hsum_vec.symm ▸ hy)
  rwa [jensenGapInfo_def, divergenceInfo_def, hsum_φ, hsum_d, hsum_vec] at heq

/-- Information equivalence specialized to `ProbabilityTheory.IsProbDist` weights on any finite
type `ι`. -/
theorem InformationEquivalence.of_isProbDist {ι : Type*} [Fintype ι] {C : Set E} {φ : E → ℝ}
    {d : E → E → ℝ} (h : InformationEquivalence C φ d) {μ : ι → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {X : ι → E} (hX : ∀ i, X i ∈ C)
    (hy : (∑ i, μ i • X i) ∈ intrinsicInterior ℝ C) :
    jensenGapInfo φ μ X = divergenceInfo d μ X :=
  h.eq_of_fintype hμ.nonneg hμ.sum_eq_one hX hy

/-- Equality of `jensenGapInfo φ μ X` and `divergenceInfo (bregmanDivOn C φ) μ X` on any finite
index type `ι`, whenever `φ` is differentiable within `C` on `intrinsicInterior ℝ C` and the
centroid lies in `intrinsicInterior ℝ C`. -/
theorem jensenGapInfo_eq_divergenceInfo_bregmanDivOn {ι : Type*} [Fintype ι] {C : Set E}
    {φ : E → ℝ} (hφ : ∀ y ∈ intrinsicInterior ℝ C, DifferentiableWithinAt ℝ φ C y)
    {μ : ι → ℝ} (hμ₁ : ∑ i, μ i = 1) {X : ι → E} (hX : ∀ i, X i ∈ C)
    (hy : (∑ i, μ i • X i) ∈ intrinsicInterior ℝ C) :
    jensenGapInfo φ μ X = divergenceInfo (bregmanDivOn C φ) μ X := by
  let y : E := ∑ j, μ j • X j
  let L : E →L[ℝ] ℝ := fderivWithin ℝ φ C y
  have hL : HasFDerivWithinAt φ L C y := (hφ y hy).hasFDerivWithinAt
  have hterm : ∀ i,
      μ i * bregmanDivOn C φ (X i) y = μ i * φ (X i) - μ i * φ y - L (μ i • (X i - y)) := by
    intro i
    rw [bregmanDivOn_eq_of_hasFDerivWithinAt (hX i) hy hL, map_smul, smul_eq_mul]
    ring
  have hcentroid : ∑ i, μ i • (X i - y) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hμ₁, one_smul]
    exact sub_self y
  rw [divergenceInfo_def]
  change jensenGapInfo φ μ X = ∑ i, μ i * bregmanDivOn C φ (X i) y
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ₁, one_mul,
    ← map_sum, hcentroid, map_zero, sub_zero, jensenGapInfo_def]

/-- The intrinsic Bregman divergence `bregmanDivOn C φ` satisfies information equivalence with `φ`
whenever `φ` is differentiable within `C` on `intrinsicInterior ℝ C`. -/
theorem informationEquivalence_bregmanDivOn {C : Set E} {φ : E → ℝ}
    (hφ : ∀ y ∈ intrinsicInterior ℝ C, DifferentiableWithinAt ℝ φ C y) :
    InformationEquivalence C φ (bregmanDivOn C φ) :=
  fun _ _ _ hμ₁ hX hy ↦ jensenGapInfo_eq_divergenceInfo_bregmanDivOn hφ hμ₁ hX hy

/-- Forward Bregman agreement: for a strictly convex potential `φ` on `C` differentiable within `C`
on `intrinsicInterior ℝ C`, any `d` agreeing with `bregmanDivOn C φ` on `C × intrinsicInterior ℝ C`
is a relative-interior divergence on `C` satisfying information equivalence with `φ`. -/
theorem bregmanAgreement {C : Set E} {φ : E → ℝ} (hφ : StrictConvexOn ℝ C φ)
    (hdiff : ∀ y ∈ intrinsicInterior ℝ C, DifferentiableWithinAt ℝ φ C y)
    {d : E → E → ℝ} (hd : ∀ x ∈ C, ∀ y ∈ intrinsicInterior ℝ C, d x y = bregmanDivOn C φ x y) :
    IsRelIntDivergenceOn C d ∧ InformationEquivalence C φ d := by
  refine ⟨fun x hx y hy ↦ ?_, fun μ X _ hμ₁ hX hy ↦ ?_⟩
  · rw [hd x hx y hy]
    exact isRelIntDivergenceOn_bregmanDivOn hφ hdiff x hx y hy
  · rw [jensenGapInfo_eq_divergenceInfo_bregmanDivOn hdiff hμ₁ hX hy, divergenceInfo_def,
      divergenceInfo_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hd (X i) (hX i) (∑ j, μ j • X j) hy]

/-- When `φ` is Fréchet differentiable on `intrinsicInterior ℝ C`, the ambient `bregmanDivergence φ`
satisfies information equivalence with `φ` on `C`. -/
theorem informationEquivalence_bregmanDivergence {C : Set E} {φ : E → ℝ}
    (hφ : ∀ y ∈ intrinsicInterior ℝ C, DifferentiableAt ℝ φ y) :
    InformationEquivalence C φ (bregmanDivergence φ) := by
  intro n μ X _ hμ₁ hX hy
  rw [jensenGapInfo_eq_divergenceInfo_bregmanDivOn
    (fun y hy' ↦ (hφ y hy').differentiableWithinAt) hμ₁ hX hy,
    divergenceInfo_def, divergenceInfo_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bregmanDivOn_eq_bregmanDivergence (subset_affineSpan ℝ C (hX i))
    (subset_affineSpan ℝ C (intrinsicInterior_subset hy)) (hφ _ hy)]

end InformationEquivalence

end Papers.arxiv_2501_02104
