module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héctor A. Chang-Lara and Sergio D. Zapeta-Tzul, "A dynamic model of congestion",
arXiv:2503.21039, https://arxiv.org/abs/2503.21039v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Calculus on the Nonnegative Orthant and Poincaré's Lemma

Foundational differential calculus on the nonnegative orthant `{x : ι → ℝ | ∀ a, 0 ≤ x a}` for a
finite index type `ι`, establishing unique differentiability, directional monotonicity and convex
supporting tangent inequalities, and Poincaré's lemma for `C¹` vector fields on the orthant via the
radial line-integral potential.

## Main declarations

* `Papers.arxiv_2503_21039.uniqueDiffOn_nonnegOrthant`: unique differentiability on the
  nonnegative orthant `{x : ι → ℝ | ∀ a, 0 ≤ x a}`.
* `Papers.arxiv_2503_21039.convex_nonnegOrthant`: convexity of the nonnegative orthant.
* `Papers.arxiv_2503_21039.monotoneOn_of_fderivWithin_nonneg`: componentwise monotonicity on the
  orthant from nonnegativity of directional derivatives along nonnegative directions.
* `Papers.arxiv_2503_21039.strictMonoOn_of_fderivWithin_pos`: strict monotonicity on the orthant
  from positivity of directional derivatives along nonzero nonnegative directions.
* `Papers.arxiv_2503_21039.sub_ge_fderivWithin_of_convexOn_orthant`: first-order supporting
  tangent inequality for convex functions on the orthant.
* `Papers.arxiv_2503_21039.fderivWithin_nonneg_of_isMinOn`: first-order variational inequality for
  a minimizer on a convex subset of the orthant.
* `Papers.arxiv_2503_21039.poincarePotential`,
  `Papers.arxiv_2503_21039.poincarePotential_def`,
  `Papers.arxiv_2503_21039.poincarePotential_zero`: radial line-integral potential on the orthant.
* `Papers.arxiv_2503_21039.hasFDerivWithinAt_poincarePotential`,
  `Papers.arxiv_2503_21039.fderivWithin_poincarePotential`,
  `Papers.arxiv_2503_21039.fderivWithin_poincarePotential_apply`,
  `Papers.arxiv_2503_21039.contDiffOn_two_poincarePotential`: `C²` regularity and derivative of
  the radial potential under the symmetry condition.
* `Papers.arxiv_2503_21039.poincare_lemma_orthant`,
  `Papers.arxiv_2503_21039.symm_fderivWithin_iff_partial`,
  `Papers.arxiv_2503_21039.poincare_lemma_orthant_partial`: equivalence between existence of a
  `C²` potential on the orthant and symmetry of the Jacobian of `g`.

## Source correspondence

* `main.tex` (`arXiv:2503.21039v1`, Section 2.3, lines 427–443,
  Poincaré lemma and radial potential formula; variational inequalities and monotonicity helpers
  used across Sections 2–4).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_21039

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Orthant Geometry -/

/-- The nonnegative orthant `{x : ι → ℝ | ∀ a, 0 ≤ x a}` has unique differentiability at every
point. -/
theorem uniqueDiffOn_nonnegOrthant {ι : Type*} :
    UniqueDiffOn ℝ {x : ι → ℝ | ∀ a, 0 ≤ x a} := by
  have hpi : {x : ι → ℝ | ∀ a, 0 ≤ x a} = Set.univ.pi (fun _ : ι ↦ Set.Ici (0 : ℝ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Ici, true_implies]
  rw [hpi]
  exact UniqueDiffOn.univ_pi fun _ ↦ uniqueDiffOn_Ici 0

/-- The nonnegative orthant `{x : ι → ℝ | ∀ a, 0 ≤ x a}` is convex. -/
theorem convex_nonnegOrthant {ι : Type*} :
    Convex ℝ {x : ι → ℝ | ∀ a, 0 ≤ x a} := by
  intro x hx y hy a b ha hb _ e
  exact add_nonneg (mul_nonneg ha (hx e)) (mul_nonneg hb (hy e))

/-! ### 2. Monotonicity and Convex Tangent Inequalities on the Orthant -/

section MonotonicityAndConvexity

variable {ι : Type*} [Finite ι]

/-- A differentiable function on the nonnegative orthant whose directional derivatives along all
nonnegative directions are nonnegative is componentwise monotone on the orthant. -/
theorem monotoneOn_of_fderivWithin_nonneg {H : (ι → ℝ) → ℝ}
    (hH : DifferentiableOn ℝ H {x : ι → ℝ | ∀ a, 0 ≤ x a})
    (hderiv : ∀ i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}, ∀ v ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a},
      0 ≤ fderivWithin ℝ H {x : ι → ℝ | ∀ a, 0 ≤ x a} i v)
    {i j : ι → ℝ} (hi : i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a})
    (hj : j ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}) (hij : ∀ a, i a ≤ j a) :
    H i ≤ H j := by
  have instFin : Fintype ι := Fintype.ofFinite ι
  let S : Set (ι → ℝ) := {x : ι → ℝ | ∀ a, 0 ≤ x a}
  let γ : ℝ →ᵃ[ℝ] ι → ℝ := AffineMap.lineMap i j
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) S := convex_nonnegOrthant.mapsTo_lineMap hi hj
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (H ∘ γ) (fderivWithin ℝ H S (γ t) (j - i)) (Icc (0 : ℝ) 1) t :=
    fun t ht ↦ (hH (γ t) (hmaps ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      AffineMap.hasDerivWithinAt_lineMap hmaps
  have hv : j - i ∈ S := fun a ↦ sub_nonneg.2 (hij a)
  have hmono : MonotoneOn (H ∘ γ) (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t ↦ fderivWithin ℝ H S (γ t) (j - i)) (convex_Icc 0 1)
      (fun t ht ↦ (hder t ht).continuousWithinAt) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hder t (Ioo_subset_Icc_self ht)).mono interior_subset
    · intro t ht
      rw [interior_Icc] at ht
      exact hderiv (γ t) (hmaps (Ioo_subset_Icc_self ht)) (j - i) hv
  simpa [γ] using hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one

/-- A differentiable function on the nonnegative orthant whose directional derivatives along all
nonzero nonnegative directions are strictly positive is strictly componentwise monotone on the
orthant. -/
theorem strictMonoOn_of_fderivWithin_pos {H : (ι → ℝ) → ℝ}
    (hH : DifferentiableOn ℝ H {x : ι → ℝ | ∀ a, 0 ≤ x a})
    (hpos : ∀ i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}, ∀ v ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a},
      (∃ a, 0 < v a) → 0 < fderivWithin ℝ H {x : ι → ℝ | ∀ a, 0 ≤ x a} i v)
    {i j : ι → ℝ} (hi : i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a})
    (hj : j ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}) (hij : ∀ a, i a ≤ j a)
    (hlt : ∃ a, i a < j a) :
    H i < H j := by
  have instFin : Fintype ι := Fintype.ofFinite ι
  let S : Set (ι → ℝ) := {x : ι → ℝ | ∀ a, 0 ≤ x a}
  let γ : ℝ →ᵃ[ℝ] ι → ℝ := AffineMap.lineMap i j
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) S := convex_nonnegOrthant.mapsTo_lineMap hi hj
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (H ∘ γ) (fderivWithin ℝ H S (γ t) (j - i)) (Icc (0 : ℝ) 1) t :=
    fun t ht ↦ (hH (γ t) (hmaps ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      AffineMap.hasDerivWithinAt_lineMap hmaps
  have hv : j - i ∈ S := fun a ↦ sub_nonneg.2 (hij a)
  have hvpos : ∃ a, 0 < (j - i) a := by
    obtain ⟨a, ha⟩ := hlt
    exact ⟨a, sub_pos.2 ha⟩
  have hsmono : StrictMonoOn (H ∘ γ) (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun t ↦ fderivWithin ℝ H S (γ t) (j - i)) (convex_Icc 0 1)
      (fun t ht ↦ (hder t ht).continuousWithinAt) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hder t (Ioo_subset_Icc_self ht)).mono interior_subset
    · intro t ht
      rw [interior_Icc] at ht
      exact hpos (γ t) (hmaps (Ioo_subset_Icc_self ht)) (j - i) hv hvpos
  simpa [γ] using hsmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one

/-- First-order supporting tangent inequality for a convex function on the nonnegative orthant:
at any point of differentiability within the orthant, the function lies above its tangent plane on
the entire orthant. -/
theorem sub_ge_fderivWithin_of_convexOn_orthant {H : (ι → ℝ) → ℝ}
    (hconv : ConvexOn ℝ {x : ι → ℝ | ∀ a, 0 ≤ x a} H)
    {i : ι → ℝ} (hi : i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a})
    (hd : DifferentiableWithinAt ℝ H {x : ι → ℝ | ∀ a, 0 ≤ x a} i)
    {j : ι → ℝ} (hj : j ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}) :
    fderivWithin ℝ H {x : ι → ℝ | ∀ a, 0 ≤ x a} i (j - i) ≤ H j - H i := by
  have instFin : Fintype ι := Fintype.ofFinite ι
  let S : Set (ι → ℝ) := {x : ι → ℝ | ∀ a, 0 ≤ x a}
  let γ : ℝ →ᵃ[ℝ] ι → ℝ := AffineMap.lineMap i j
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) S := convex_nonnegOrthant.mapsTo_lineMap hi hj
  have hconvγ : ConvexOn ℝ (Icc (0 : ℝ) 1) (H ∘ γ) :=
    (hconv.comp_affineMap γ).subset hmaps (convex_Icc 0 1)
  have hder0 : HasDerivWithinAt (H ∘ γ) (fderivWithin ℝ H S i (j - i)) (Icc (0 : ℝ) 1) 0 := by
    have hd' : DifferentiableWithinAt ℝ H S (γ 0) := by simpa [γ] using hd
    simpa [γ] using hd'.hasFDerivWithinAt.comp_hasDerivWithinAt 0
      AffineMap.hasDerivWithinAt_lineMap hmaps
  have hslope := hconvγ.le_slope_of_hasDerivWithinAt (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) zero_lt_one hder0
  simpa [γ, slope_def_field] using hslope

/-- First-order variational inequality for a minimizer on a convex subset `C` of the nonnegative
orthant `{x : ι → ℝ | ∀ a, 0 ≤ x a}`: if `H` is differentiable within the orthant at `x₀ ∈ C`
and attains its minimum on `C` at `x₀`, then
`0 ≤ fderivWithin ℝ H {x : ι → ℝ | ∀ a, 0 ≤ x a} x₀ (y - x₀)` for all `y ∈ C`. -/
theorem fderivWithin_nonneg_of_isMinOn {H : (ι → ℝ) → ℝ}
    {C : Set (ι → ℝ)} {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ C) (hC : Convex ℝ C) (hCS : C ⊆ {x : ι → ℝ | ∀ a, 0 ≤ x a})
    (hd : DifferentiableWithinAt ℝ H {x : ι → ℝ | ∀ a, 0 ≤ x a} x₀)
    (hmin : IsMinOn H C x₀) {y : ι → ℝ} (hy : y ∈ C) :
    0 ≤ fderivWithin ℝ H {x : ι → ℝ | ∀ a, 0 ≤ x a} x₀ (y - x₀) := by
  have instFin : Fintype ι := Fintype.ofFinite ι
  let S : Set (ι → ℝ) := {x : ι → ℝ | ∀ a, 0 ≤ x a}
  let γ : ℝ →ᵃ[ℝ] ι → ℝ := AffineMap.lineMap x₀ y
  have hmapsC : MapsTo γ (Icc (0 : ℝ) 1) C := hC.mapsTo_lineMap hx₀ hy
  have hmapsS : MapsTo γ (Icc (0 : ℝ) 1) S := hmapsC.mono_right hCS
  have hder0 : HasDerivWithinAt (H ∘ γ) (fderivWithin ℝ H S x₀ (y - x₀)) (Icc (0 : ℝ) 1) 0 := by
    have hd' : DifferentiableWithinAt ℝ H S (γ 0) := by simpa [γ] using hd
    exact (hd'.hasFDerivWithinAt.comp_hasDerivWithinAt 0 AffineMap.hasDerivWithinAt_lineMap
      hmapsS).congr_deriv (by simp [γ])
  have htend : Tendsto (slope (H ∘ γ) 0) (𝓝[Ioc (0 : ℝ) 1] 0)
      (𝓝 (fderivWithin ℝ H S x₀ (y - x₀))) := by
    have hsub : Ioc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 \ {(0 : ℝ)} :=
      fun t ht ↦ ⟨⟨ht.1.le, ht.2⟩, ht.1.ne'⟩
    exact ((hasDerivWithinAt_iff_tendsto_slope.1 hder0).mono_left (nhdsWithin_mono 0 hsub))
  have hnonneg : ∀ᶠ t in 𝓝[Ioc (0 : ℝ) 1] (0 : ℝ), 0 ≤ slope (H ∘ γ) 0 t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field, sub_zero, Function.comp_apply, Function.comp_apply,
      AffineMap.lineMap_apply_zero]
    exact div_nonneg (sub_nonneg.2 (hmin (hmapsC ⟨ht.1.le, ht.2⟩))) ht.1.le
  have hne : (𝓝[Ioc (0 : ℝ) 1] (0 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by simp [closure_Ioc zero_ne_one])
  exact ge_of_tendsto htend hnonneg

end MonotonicityAndConvexity

/-! ### 3. Poincaré's Lemma on the Nonnegative Orthant -/

section Poincare

private lemma smul_mem_nonnegOrthant {ι : Type*} {x : ι → ℝ}
    (hx : x ∈ {y : ι → ℝ | ∀ a, 0 ≤ y a}) {t : ℝ} (ht : 0 ≤ t) :
    t • x ∈ {y : ι → ℝ | ∀ a, 0 ≤ y a} :=
  fun a ↦ mul_nonneg ht (hx a)

private lemma hasDerivWithinAt_smul_const_nonnegOrthant {ι : Type*} [Finite ι]
    {g : (ι → ℝ) → (ι → ℝ)} (hg : DifferentiableOn ℝ g {x : ι → ℝ | ∀ a, 0 ≤ x a})
    {i : ι → ℝ} (hi : i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s : ℝ ↦ g (s • i))
      (fderivWithin ℝ g {x : ι → ℝ | ∀ a, 0 ≤ x a} (t • i) i) (Icc (0 : ℝ) 1) t := by
  have instFin : Fintype ι := Fintype.ofFinite ι
  have hmaps : MapsTo (fun s : ℝ ↦ s • i) (Icc (0 : ℝ) 1) {x : ι → ℝ | ∀ a, 0 ≤ x a} :=
    fun s hs ↦ smul_mem_nonnegOrthant hi hs.1
  have hlin : HasDerivWithinAt (fun s : ℝ ↦ s • i) i (Icc (0 : ℝ) 1) t := by
    simpa using ((hasDerivAt_id t).smul_const i).hasDerivWithinAt
  exact (hg (t • i) (smul_mem_nonnegOrthant hi ht.1)).hasFDerivWithinAt.comp_hasDerivWithinAt
    t hlin hmaps

private lemma fderivWithin_coord_apply {ι : Type*} [Finite ι] {g : (ι → ℝ) → (ι → ℝ)}
    (hg : DifferentiableOn ℝ g {x : ι → ℝ | ∀ a, 0 ≤ x a})
    {x : ι → ℝ} (hx : x ∈ {y : ι → ℝ | ∀ a, 0 ≤ y a}) (e : ι) (v : ι → ℝ) :
    fderivWithin ℝ (fun y ↦ g y e) {y : ι → ℝ | ∀ a, 0 ≤ y a} x v =
      fderivWithin ℝ g {y : ι → ℝ | ∀ a, 0 ≤ y a} x v e := by
  have instFin : Fintype ι := Fintype.ofFinite ι
  have hproj : HasFDerivWithinAt (fun y ↦ g y e)
      ((ContinuousLinearMap.proj e : (ι → ℝ) →L[ℝ] ℝ).comp
        (fderivWithin ℝ g {y : ι → ℝ | ∀ a, 0 ≤ y a} x))
      {y : ι → ℝ | ∀ a, 0 ≤ y a} x :=
    (ContinuousLinearMap.proj e : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt
      x (hg x hx).hasFDerivWithinAt
  rw [hproj.fderivWithin (uniqueDiffOn_nonnegOrthant x hx)]
  rfl

private lemma mem_closure_interior_nonnegOrthant {ι : Type*} [Finite ι] {i : ι → ℝ}
    (hi : i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}) :
    i ∈ closure (interior {x : ι → ℝ | ∀ a, 0 ≤ x a}) := by
  have hpi : {x : ι → ℝ | ∀ a, 0 ≤ x a} = Set.univ.pi (fun _ : ι ↦ Set.Ici (0 : ℝ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Ici, true_implies]
  rw [hpi, interior_pi_set Set.finite_univ, closure_pi_set]
  intro a _
  rw [interior_Ici, closure_Ioi]
  exact hi a

variable {ι : Type*} [Fintype ι]

/-- The radial line-integral potential `H(i) = ∫ t in 0..1, ∑ e, g (t • i) e * i e` associated
to a vector field `g : (ι → ℝ) → (ι → ℝ)`. -/
noncomputable def poincarePotential (g : (ι → ℝ) → (ι → ℝ)) (i : ι → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ e : ι, g (t • i) e * i e

/-- Definitional unfolding of `poincarePotential`. -/
theorem poincarePotential_def (g : (ι → ℝ) → (ι → ℝ)) (i : ι → ℝ) :
    poincarePotential g i = ∫ t in (0 : ℝ)..1, ∑ e : ι, g (t • i) e * i e :=
  rfl

/-- The radial potential vanishes at the origin. -/
@[simp, grind =]
theorem poincarePotential_zero (g : (ι → ℝ) → (ι → ℝ)) :
    poincarePotential g 0 = 0 := by
  simp [poincarePotential_def]

private lemma continuousOn_radial_sum {F : (ι → ℝ) → (ι → ℝ)}
    (hF : ContinuousOn F {x : ι → ℝ | ∀ a, 0 ≤ x a})
    {x : ι → ℝ} (hx : x ∈ {y : ι → ℝ | ∀ a, 0 ≤ y a}) (v : ι → ℝ) :
    ContinuousOn (fun t : ℝ ↦ ∑ e : ι, F (t • x) e * v e) (Icc (0 : ℝ) 1) := by
  have hmaps : MapsTo (fun t : ℝ ↦ t • x) (Icc (0 : ℝ) 1) {y : ι → ℝ | ∀ a, 0 ≤ y a} :=
    fun t ht ↦ smul_mem_nonnegOrthant hx ht.1
  have hFx : ContinuousOn (fun t : ℝ ↦ F (t • x)) (Icc (0 : ℝ) 1) :=
    hF.comp (continuous_id.smul continuous_const).continuousOn hmaps
  exact continuousOn_finsetSum _ fun e _ ↦
    ((continuous_apply e).comp_continuousOn hFx).mul continuousOn_const

private lemma intervalIntegrable_radial_sum {F : (ι → ℝ) → (ι → ℝ)}
    (hF : ContinuousOn F {x : ι → ℝ | ∀ a, 0 ≤ x a})
    {x : ι → ℝ} (hx : x ∈ {y : ι → ℝ | ∀ a, 0 ≤ y a}) (v : ι → ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ ∑ e : ι, F (t • x) e * v e) volume 0 1 :=
  (continuousOn_radial_sum hF hx v).intervalIntegrable_of_Icc zero_le_one

private lemma poincare_ftc_linear {g : (ι → ℝ) → (ι → ℝ)}
    (hg : ContDiffOn ℝ 1 g {x : ι → ℝ | ∀ a, 0 ≤ x a})
    {i : ι → ℝ} (hi : i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}) (v : ι → ℝ) :
    ∑ e : ι, g i e * v e =
      ∫ t in (0 : ℝ)..1,
        (∑ e : ι, g (t • i) e * v e +
          t * ∑ e : ι, fderivWithin ℝ g {x : ι → ℝ | ∀ a, 0 ≤ x a} (t • i) i e * v e) := by
  let S : Set (ι → ℝ) := {x : ι → ℝ | ∀ a, 0 ≤ x a}
  have hdiff : DifferentiableOn ℝ g S := hg.differentiableOn one_ne_zero
  have hDg_cont : ContinuousOn (fderivWithin ℝ g S) S :=
    hg.continuousOn_fderivWithin uniqueDiffOn_nonnegOrthant le_rfl
  let φ : ℝ → ℝ := fun t ↦ t * ∑ e : ι, g (t • i) e * v e
  let φ' : ℝ → ℝ := fun t ↦
    ∑ e : ι, g (t • i) e * v e + t * ∑ e : ι, fderivWithin ℝ g S (t • i) i e * v e
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc (0 : ℝ) 1) t := by
    intro t ht
    have hcomp : ∀ e : ι,
        HasDerivWithinAt (fun s : ℝ ↦ g (s • i) e * v e)
          (fderivWithin ℝ g S (t • i) i e * v e) (Icc (0 : ℝ) 1) t := by
      intro e
      have hcoord : HasDerivWithinAt (fun s : ℝ ↦ g (s • i) e)
          (fderivWithin ℝ g S (t • i) i e) (Icc (0 : ℝ) 1) t :=
        (ContinuousLinearMap.proj e : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt
          t (hasDerivWithinAt_smul_const_nonnegOrthant hdiff hi ht)
      exact hcoord.mul_const (v e)
    have hsum : HasDerivWithinAt (fun s : ℝ ↦ ∑ e : ι, g (s • i) e * v e)
        (∑ e : ι, fderivWithin ℝ g S (t • i) i e * v e) (Icc (0 : ℝ) 1) t :=
      HasDerivWithinAt.fun_sum fun e _ ↦ hcomp e
    simpa [φ, φ', one_mul] using ((hasDerivWithinAt_id t (Icc 0 1)).fun_mul hsum)
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) := fun t ht ↦ (hder t ht).continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Icc (0 : ℝ) 1) := by
    refine ContinuousOn.add (continuousOn_radial_sum hg.continuousOn hi v)
      (continuousOn_id.mul (continuousOn_radial_sum
        (F := fun x ↦ fderivWithin ℝ g S x i) ?_ hi v))
    exact (ContinuousLinearMap.apply ℝ (ι → ℝ) i).continuous.comp_continuousOn hDg_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hφ_cont
    (fun t ht ↦ (hder t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hφ'_cont.intervalIntegrable_of_Icc zero_le_one)
  simpa [φ] using hftc.symm

private lemma poincare_diff_eq_integral {g : (ι → ℝ) → (ι → ℝ)}
    (hg : ContDiffOn ℝ 1 g {x : ι → ℝ | ∀ a, 0 ≤ x a})
    (hsymm : ∀ i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}, ∀ v w : ι → ℝ,
      ∑ e : ι, fderivWithin ℝ (fun x ↦ g x e) {x : ι → ℝ | ∀ a, 0 ≤ x a} i v * w e =
        ∑ e : ι, fderivWithin ℝ (fun x ↦ g x e) {x : ι → ℝ | ∀ a, 0 ≤ x a} i w * v e)
    {i j : ι → ℝ} (hi : i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a})
    (hj : j ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}) :
    poincarePotential g j - poincarePotential g i -
        (∑ e : ι, g i e • (ContinuousLinearMap.proj e : (ι → ℝ) →L[ℝ] ℝ)) (j - i) =
      ∫ t in (0 : ℝ)..1,
        (∑ e : ι, (g (t • j) e - g (t • i) e) * (j e - i e) +
          ∑ e : ι, (g (t • j) e - g (t • i) e -
            fderivWithin ℝ g {x : ι → ℝ | ∀ a, 0 ≤ x a} (t • i) (t • j - t • i) e) * i e) := by
  let S : Set (ι → ℝ) := {x : ι → ℝ | ∀ a, 0 ≤ x a}
  have hdiff : DifferentiableOn ℝ g S := hg.differentiableOn one_ne_zero
  have hDg_cont : ContinuousOn (fderivWithin ℝ g S) S :=
    hg.continuousOn_fderivWithin uniqueDiffOn_nonnegOrthant le_rfl
  have hL : (∑ e : ι, g i e • (ContinuousLinearMap.proj e : (ι → ℝ) →L[ℝ] ℝ)) (j - i) =
      ∑ e : ι, g i e * (j - i) e := by
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
  have hftc := poincare_ftc_linear hg hi (j - i)
  have hsymm_t : ∀ t ∈ Icc (0 : ℝ) 1,
      t * ∑ e : ι, fderivWithin ℝ g S (t • i) i e * (j e - i e) =
        ∑ e : ι, fderivWithin ℝ g S (t • i) (t • j - t • i) e * i e := by
    intro t ht
    have h1 : ∑ e : ι, fderivWithin ℝ g S (t • i) i e * (j e - i e) =
        ∑ e : ι, fderivWithin ℝ g S (t • i) (j - i) e * i e := by
      have hts := hsymm (t • i) (smul_mem_nonnegOrthant hi ht.1) i (j - i)
      simpa only [fderivWithin_coord_apply hdiff (smul_mem_nonnegOrthant hi ht.1), Pi.sub_apply]
        using hts
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hsmul : fderivWithin ℝ g S (t • i) (t • j - t • i) =
        t • fderivWithin ℝ g S (t • i) (j - i) := by
      rw [← smul_sub, ContinuousLinearMap.map_smul]
    rw [hsmul, Pi.smul_apply, smul_eq_mul]
    ring
  have hint_j := intervalIntegrable_radial_sum hg.continuousOn hj j
  have hint_i := intervalIntegrable_radial_sum hg.continuousOn hi i
  have hint_L : IntervalIntegrable (fun t : ℝ ↦
      ∑ e : ι, g (t • i) e * (j - i) e +
        t * ∑ e : ι, fderivWithin ℝ g S (t • i) i e * (j - i) e) volume 0 1 := by
    refine ((continuousOn_radial_sum hg.continuousOn hi (j - i)).add
      (continuousOn_id.mul (continuousOn_radial_sum
        (F := fun x ↦ fderivWithin ℝ g S x i) ?_ hi (j - i)))).intervalIntegrable_of_Icc
        zero_le_one
    exact (ContinuousLinearMap.apply ℝ (ι → ℝ) i).continuous.comp_continuousOn hDg_cont
  rw [poincarePotential_def, poincarePotential_def, hL, hftc,
    ← intervalIntegral.integral_sub hint_j hint_i,
    ← intervalIntegral.integral_sub (hint_j.sub hint_i) hint_L]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [Pi.sub_apply]
  rw [hsymm_t t ht]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-- If `g` is `C¹` on the nonnegative orthant and satisfies the bilinear Jacobian symmetry
condition, then `poincarePotential g` is differentiable within the orthant at every point
`i` of the orthant with derivative `∑ e, g i e • ContinuousLinearMap.proj e`. -/
theorem hasFDerivWithinAt_poincarePotential {g : (ι → ℝ) → (ι → ℝ)}
    (hg : ContDiffOn ℝ 1 g {x : ι → ℝ | ∀ a, 0 ≤ x a})
    (hsymm : ∀ i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}, ∀ v w : ι → ℝ,
      ∑ e : ι, fderivWithin ℝ (fun x ↦ g x e) {x : ι → ℝ | ∀ a, 0 ≤ x a} i v * w e =
        ∑ e : ι, fderivWithin ℝ (fun x ↦ g x e) {x : ι → ℝ | ∀ a, 0 ≤ x a} i w * v e)
    {i : ι → ℝ} (hi : i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}) :
    HasFDerivWithinAt (poincarePotential g)
      (∑ e : ι, g i e • (ContinuousLinearMap.proj e : (ι → ℝ) →L[ℝ] ℝ))
      {x : ι → ℝ | ∀ a, 0 ≤ x a} i := by
  let S : Set (ι → ℝ) := {x : ι → ℝ | ∀ a, 0 ≤ x a}
  let L : (ι → ℝ) →L[ℝ] ℝ := ∑ e : ι, g i e • (ContinuousLinearMap.proj e : (ι → ℝ) →L[ℝ] ℝ)
  have hdiff : DifferentiableOn ℝ g S := hg.differentiableOn one_ne_zero
  have hDg_cont : ContinuousOn (fderivWithin ℝ g S) S :=
    hg.continuousOn_fderivWithin uniqueDiffOn_nonnegOrthant le_rfl
  let K : Set (ι → ℝ) := S ∩ Metric.closedBall (0 : ι → ℝ) (‖i‖ + 1)
  have hS_closed : IsClosed S := by
    rw [show S = ⋂ a : ι, {x : ι → ℝ | 0 ≤ x a} by ext x; simp [S]]
    exact isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : ι → ℝ) (‖i‖ + 1)).inter_left hS_closed
  have hg_unif : UniformContinuousOn g K :=
    hK_compact.uniformContinuousOn_of_continuous (hg.continuousOn.mono Set.inter_subset_left)
  have hDg_unif : UniformContinuousOn (fderivWithin ℝ g S) K :=
    hK_compact.uniformContinuousOn_of_continuous (hDg_cont.mono Set.inter_subset_left)
  rw [hasFDerivWithinAt_iff_tendsto, Metric.tendsto_nhds]
  intro c hc
  let ε : ℝ := c / ((Fintype.card ι : ℝ) * (1 + ‖i‖) + 1)
  have hdenom_pos : 0 < (Fintype.card ι : ℝ) * (1 + ‖i‖) + 1 := by positivity
  have hε : 0 < ε := div_pos hc hdenom_pos
  obtain ⟨δ₁, hδ₁, huc₁⟩ := Metric.uniformContinuousOn_iff.1 hg_unif ε hε
  obtain ⟨δ₂, hδ₂, huc₂⟩ := Metric.uniformContinuousOn_iff.1 hDg_unif ε hε
  let δ : ℝ := min 1 (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min one_pos (lt_min hδ₁ hδ₂)
  refine Metric.mem_nhdsWithin_iff.2 ⟨δ, hδ, fun j ⟨hdist, hj⟩ ↦ ?_⟩
  change dist (‖j - i‖⁻¹ * ‖poincarePotential g j - poincarePotential g i - L (j - i)‖) 0 < c
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.2 (norm_nonneg _))
    (norm_nonneg _))]
  have hji_norm : ‖j - i‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hdist
  have hj_norm : ‖j‖ ≤ ‖i‖ + 1 := by
    calc ‖j‖ = ‖i + (j - i)‖ := by abel_nf
      _ ≤ ‖i‖ + ‖j - i‖ := norm_add_le _ _
      _ ≤ ‖i‖ + 1 := by linarith [hji_norm.le.trans (min_le_left _ _)]
  let R : ℝ → ℝ := fun t ↦
    ∑ e : ι, (g (t • j) e - g (t • i) e) * (j e - i e) +
      ∑ e : ι, (g (t • j) e - g (t • i) e - fderivWithin ℝ g S (t • i) (t • j - t • i) e) * i e
  have hdiff_eq :
      poincarePotential g j - poincarePotential g i - L (j - i) = ∫ t in (0 : ℝ)..1, R t :=
    poincare_diff_eq_integral hg hsymm hi hj
  have hR_bound :
      ∀ t ∈ Icc (0 : ℝ) 1, ‖R t‖ ≤ (Fintype.card ι : ℝ) * (1 + ‖i‖) * ε * ‖j - i‖ := by
    intro t ht
    have hti_K : t • i ∈ K := by
      refine ⟨smul_mem_nonnegOrthant hi ht.1, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (by linarith)
    have htj_K : t • j ∈ K := by
      refine ⟨smul_mem_nonnegOrthant hj ht.1, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hj_norm
    have hdist_t : dist (t • j) (t • i) ≤ ‖j - i‖ := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hg_close : ‖g (t • j) - g (t • i)‖ ≤ ε := by
      have h1 := huc₁ (t • j) htj_K (t • i) hti_K (hdist_t.trans_lt (hji_norm.trans_le
        ((min_le_right _ _).trans (min_le_left _ _))))
      simpa [dist_eq_norm] using h1.le
    let U : Set (ι → ℝ) := S ∩ Metric.closedBall (t • i) ‖j - i‖
    have hU_conv : Convex ℝ U := convex_nonnegOrthant.inter (convex_closedBall _ _)
    have hti_U : t • i ∈ U := ⟨hti_K.1, Metric.mem_closedBall_self (norm_nonneg _)⟩
    have htj_U : t • j ∈ U := ⟨htj_K.1, by simpa [Metric.mem_closedBall] using hdist_t⟩
    have hDg_bound : ∀ z ∈ U, ‖fderivWithin ℝ g S z - fderivWithin ℝ g S (t • i)‖ ≤ ε := by
      intro z hz
      have hz_K : z ∈ K := by
        refine ⟨hz.1, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hzt : ‖z - t • i‖ ≤ ‖j - i‖ := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2
        have hti_norm : ‖t • i‖ ≤ ‖i‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2
        calc ‖z‖ = ‖t • i + (z - t • i)‖ := by abel_nf
          _ ≤ ‖t • i‖ + ‖z - t • i‖ := norm_add_le _ _
          _ ≤ ‖i‖ + ‖j - i‖ := add_le_add hti_norm hzt
          _ ≤ ‖i‖ + 1 := by linarith [hji_norm.le.trans (min_le_left _ _)]
      have hz_dist : dist z (t • i) < δ₂ := by
        have hzt : dist z (t • i) ≤ ‖j - i‖ := by simpa [Metric.mem_closedBall] using hz.2
        exact hzt.trans_lt (hji_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      simpa [dist_eq_norm] using (huc₂ z hz_K (t • i) hti_K hz_dist).le
    have hmvt :
        ‖g (t • j) - g (t • i) - fderivWithin ℝ g S (t • i) (t • j - t • i)‖ ≤ ε * ‖j - i‖ := by
      have hm := hU_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun z (hz : z ∈ U) ↦ (hdiff z hz.1).hasFDerivWithinAt.mono Set.inter_subset_left)
        hDg_bound hti_U htj_U
      exact hm.trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hdist_t) hε.le)
    have hterm1 : ∀ e : ι, ‖(g (t • j) e - g (t • i) e) * (j e - i e)‖ ≤ ε * ‖j - i‖ :=
      fun e ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have ha : |g (t • j) e - g (t • i) e| ≤ ε :=
          (norm_le_pi_norm (g (t • j) - g (t • i)) e).trans hg_close
        have hb : |j e - i e| ≤ ‖j - i‖ := norm_le_pi_norm (j - i) e
        exact mul_le_mul ha hb (abs_nonneg _) hε.le
    have hterm2 : ∀ e : ι,
        ‖(g (t • j) e - g (t • i) e - fderivWithin ℝ g S (t • i) (t • j - t • i) e) * i e‖ ≤
          ε * ‖j - i‖ * ‖i‖ := fun e ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have ha : |g (t • j) e - g (t • i) e - fderivWithin ℝ g S (t • i) (t • j - t • i) e| ≤
          ε * ‖j - i‖ :=
        (norm_le_pi_norm
          (g (t • j) - g (t • i) - fderivWithin ℝ g S (t • i) (t • j - t • i)) e).trans hmvt
      have hb : |i e| ≤ ‖i‖ := norm_le_pi_norm i e
      exact mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hε.le (norm_nonneg _))
    calc ‖R t‖ ≤ ‖∑ e : ι, (g (t • j) e - g (t • i) e) * (j e - i e)‖ +
          ‖∑ e : ι, (g (t • j) e - g (t • i) e -
            fderivWithin ℝ g S (t • i) (t • j - t • i) e) * i e‖ := norm_add_le _ _
      _ ≤ ∑ e : ι, ‖(g (t • j) e - g (t • i) e) * (j e - i e)‖ +
          ∑ e : ι, ‖(g (t • j) e - g (t • i) e -
            fderivWithin ℝ g S (t • i) (t • j - t • i) e) * i e‖ :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ ≤ ∑ _e : ι, ε * ‖j - i‖ + ∑ _e : ι, ε * ‖j - i‖ * ‖i‖ :=
        add_le_add (Finset.sum_le_sum fun e _ ↦ hterm1 e) (Finset.sum_le_sum fun e _ ↦ hterm2 e)
      _ = (Fintype.card ι : ℝ) * (1 + ‖i‖) * ε * ‖j - i‖ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hint_bound :
      ‖poincarePotential g j - poincarePotential g i - L (j - i)‖ ≤
        (Fintype.card ι : ℝ) * (1 + ‖i‖) * ε * ‖j - i‖ := by
    rw [hdiff_eq]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := R) (C := (Fintype.card ι : ℝ) * (1 + ‖i‖) * ε * ‖j - i‖) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      exact hR_bound t (Ioc_subset_Icc_self ht)
    simpa using hnorm
  have hinv : ‖j - i‖⁻¹ * ‖j - i‖ ≤ 1 := by
    by_cases h0 : ‖j - i‖ = 0
    · simp [h0]
    · rw [inv_mul_cancel₀ h0]
  calc ‖j - i‖⁻¹ * ‖poincarePotential g j - poincarePotential g i - L (j - i)‖
      ≤ ‖j - i‖⁻¹ * ((Fintype.card ι : ℝ) * (1 + ‖i‖) * ε * ‖j - i‖) :=
        mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.2 (norm_nonneg _))
    _ = (Fintype.card ι : ℝ) * (1 + ‖i‖) * ε * (‖j - i‖⁻¹ * ‖j - i‖) := by ring
    _ ≤ (Fintype.card ι : ℝ) * (1 + ‖i‖) * ε * 1 :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ < c := by
        rw [mul_one, show ε = c / ((Fintype.card ι : ℝ) * (1 + ‖i‖) + 1) from rfl,
          ← mul_div_assoc, div_lt_iff₀ hdenom_pos]
        nlinarith

/-- Fréchet derivative of `poincarePotential g` within the nonnegative orthant under the symmetry
condition. -/
theorem fderivWithin_poincarePotential {g : (ι → ℝ) → (ι → ℝ)}
    (hg : ContDiffOn ℝ 1 g {x : ι → ℝ | ∀ a, 0 ≤ x a})
    (hsymm : ∀ i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}, ∀ v w : ι → ℝ,
      ∑ e : ι, fderivWithin ℝ (fun x ↦ g x e) {x : ι → ℝ | ∀ a, 0 ≤ x a} i v * w e =
        ∑ e : ι, fderivWithin ℝ (fun x ↦ g x e) {x : ι → ℝ | ∀ a, 0 ≤ x a} i w * v e)
    {i : ι → ℝ} (hi : i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}) :
    fderivWithin ℝ (poincarePotential g) {x : ι → ℝ | ∀ a, 0 ≤ x a} i =
      ∑ e : ι, g i e • ContinuousLinearMap.proj e :=
  (hasFDerivWithinAt_poincarePotential hg hsymm hi).fderivWithin
    (uniqueDiffOn_nonnegOrthant i hi)

/-- Coordinate formula for the directional derivative of `poincarePotential g` within the
nonnegative orthant under the symmetry condition. -/
theorem fderivWithin_poincarePotential_apply {g : (ι → ℝ) → (ι → ℝ)}
    (hg : ContDiffOn ℝ 1 g {x : ι → ℝ | ∀ a, 0 ≤ x a})
    (hsymm : ∀ i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}, ∀ v w : ι → ℝ,
      ∑ e : ι, fderivWithin ℝ (fun x ↦ g x e) {x : ι → ℝ | ∀ a, 0 ≤ x a} i v * w e =
        ∑ e : ι, fderivWithin ℝ (fun x ↦ g x e) {x : ι → ℝ | ∀ a, 0 ≤ x a} i w * v e)
    {i : ι → ℝ} (hi : i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}) (v : ι → ℝ) :
    fderivWithin ℝ (poincarePotential g) {x : ι → ℝ | ∀ a, 0 ≤ x a} i v =
      ∑ e : ι, g i e * v e := by
  rw [fderivWithin_poincarePotential hg hsymm hi]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- Under `C¹` regularity and the Jacobian symmetry condition on the nonnegative orthant,
`poincarePotential g` is `C²` on the nonnegative orthant. -/
theorem contDiffOn_two_poincarePotential {g : (ι → ℝ) → (ι → ℝ)}
    (hg : ContDiffOn ℝ 1 g {x : ι → ℝ | ∀ a, 0 ≤ x a})
    (hsymm : ∀ i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}, ∀ v w : ι → ℝ,
      ∑ e : ι, fderivWithin ℝ (fun x ↦ g x e) {x : ι → ℝ | ∀ a, 0 ≤ x a} i v * w e =
        ∑ e : ι, fderivWithin ℝ (fun x ↦ g x e) {x : ι → ℝ | ∀ a, 0 ≤ x a} i w * v e) :
    ContDiffOn ℝ 2 (poincarePotential g) {x : ι → ℝ | ∀ a, 0 ≤ x a} := by
  let S : Set (ι → ℝ) := {x : ι → ℝ | ∀ a, 0 ≤ x a}
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_fderivWithin uniqueDiffOn_nonnegOrthant]
  refine ⟨fun i hi ↦ (hasFDerivWithinAt_poincarePotential hg hsymm hi).differentiableWithinAt,
    by simp, ?_⟩
  have hsum : ContDiffOn ℝ 1 (fun i : ι → ℝ ↦ ∑ e : ι,
      g i e • (ContinuousLinearMap.proj e : (ι → ℝ) →L[ℝ] ℝ)) S := by
    refine ContDiffOn.sum fun e _ ↦ ?_
    exact ((contDiffOn_pi.1 hg) e).smul contDiffOn_const
  exact hsum.congr fun i hi ↦ fderivWithin_poincarePotential hg hsymm hi

/-- **Poincaré Lemma on the nonnegative orthant**: a `C¹` vector field `g` on the nonnegative
orthant admits a `C²` scalar potential `H` with `∇H = g` on the orthant if and only if the
Fréchet derivative of `g` within the orthant satisfies the bilinear symmetry condition. -/
theorem poincare_lemma_orthant {g : (ι → ℝ) → (ι → ℝ)}
    (hg : ContDiffOn ℝ 1 g {x : ι → ℝ | ∀ a, 0 ≤ x a}) :
    (∃ H : (ι → ℝ) → ℝ, ContDiffOn ℝ 2 H {x : ι → ℝ | ∀ a, 0 ≤ x a} ∧
      ∀ i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}, ∀ v : ι → ℝ,
        fderivWithin ℝ H {x : ι → ℝ | ∀ a, 0 ≤ x a} i v = ∑ e : ι, g i e * v e) ↔
      (∀ i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}, ∀ v w : ι → ℝ,
        ∑ e : ι, fderivWithin ℝ (fun x ↦ g x e) {x : ι → ℝ | ∀ a, 0 ≤ x a} i v * w e =
          ∑ e : ι, fderivWithin ℝ (fun x ↦ g x e) {x : ι → ℝ | ∀ a, 0 ≤ x a} i w * v e) := by
  let S : Set (ι → ℝ) := {x : ι → ℝ | ∀ a, 0 ≤ x a}
  constructor
  · rintro ⟨H, hH2, hHgrad⟩ i hi v w
    let L : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ :=
      fun x ↦ ∑ e : ι, g x e • ContinuousLinearMap.proj e
    have heq : S.EqOn (fderivWithin ℝ H S) L := by
      intro x hx
      ext u
      rw [hHgrad x hx u]
      simp [L, smul_eq_mul]
    have hL_der : HasFDerivWithinAt L
        (∑ e : ι, (fderivWithin ℝ (fun x ↦ g x e) S i).smulRight
          (ContinuousLinearMap.proj e))
        S i := by
      refine HasFDerivWithinAt.fun_sum fun e _ ↦ ?_
      have hg_e : DifferentiableWithinAt ℝ (fun x ↦ g x e) S i :=
        ((contDiffOn_pi.1 hg) e).differentiableOn one_ne_zero i hi
      exact hg_e.hasFDerivWithinAt.smul_const (ContinuousLinearMap.proj e)
    have hH_der : fderivWithin ℝ (fderivWithin ℝ H S) S i =
        ∑ e : ι, (fderivWithin ℝ (fun x ↦ g x e) S i).smulRight
          (ContinuousLinearMap.proj e) := by
      rw [fderivWithin_congr heq (heq hi)]
      exact hL_der.fderivWithin (uniqueDiffOn_nonnegOrthant i hi)
    have hsymm := (hH2 i hi).isSymmSndFDerivWithinAt (by simp) uniqueDiffOn_nonnegOrthant
      (mem_closure_interior_nonnegOrthant hi) hi v w
    have hval : ∀ a b : ι → ℝ,
        fderivWithin ℝ (fderivWithin ℝ H S) S i a b =
          ∑ e : ι, fderivWithin ℝ (fun x ↦ g x e) S i a * b e := by
      intro a b
      rw [hH_der]
      simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rwa [hval v w, hval w v] at hsymm
  · intro hsymm
    exact ⟨poincarePotential g, contDiffOn_two_poincarePotential hg hsymm,
      fun i hi v ↦ fderivWithin_poincarePotential_apply hg hsymm hi v⟩

private lemma pi_eq_sum_single (v : ι → ℝ) :
    v = ∑ e : ι, v e • (by classical exact Pi.single e (1 : ℝ)) := by
  classical
  ext a
  simp [Pi.single_apply]

/-- Equivalence between the bilinear symmetry condition on the orthant derivative of `g` and
equality of the mixed coordinate partial derivatives `∂_{e₁} g_{e₂} = ∂_{e₂} g_{e₁}`. -/
theorem symm_fderivWithin_iff_partial (g : (ι → ℝ) → (ι → ℝ)) (i : ι → ℝ) :
    (∀ v w : ι → ℝ,
      ∑ e : ι, fderivWithin ℝ (fun x ↦ g x e) {x : ι → ℝ | ∀ a, 0 ≤ x a} i v * w e =
        ∑ e : ι, fderivWithin ℝ (fun x ↦ g x e) {x : ι → ℝ | ∀ a, 0 ≤ x a} i w * v e) ↔
      (∀ e₁ e₂ : ι,
        fderivWithin ℝ (fun x ↦ g x e₂) {x : ι → ℝ | ∀ a, 0 ≤ x a} i
          (by classical exact Pi.single e₁ (1 : ℝ)) =
        fderivWithin ℝ (fun x ↦ g x e₁) {x : ι → ℝ | ∀ a, 0 ≤ x a} i
          (by classical exact Pi.single e₂ (1 : ℝ))) := by
  classical
  let S : Set (ι → ℝ) := {x : ι → ℝ | ∀ a, 0 ≤ x a}
  constructor
  · intro h e₁ e₂
    have h12 :=
      h (by classical exact Pi.single e₁ (1 : ℝ)) (by classical exact Pi.single e₂ (1 : ℝ))
    simpa [Pi.single_apply] using h12
  · intro h v w
    calc ∑ e : ι, fderivWithin ℝ (fun x ↦ g x e) S i v * w e
        = ∑ e₂ : ι, fderivWithin ℝ (fun x ↦ g x e₂) S i
            (∑ e₁ : ι, v e₁ • (by classical exact Pi.single e₁ (1 : ℝ))) * w e₂ := by
          refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
          rw [← pi_eq_sum_single v]
      _ = ∑ e₂ : ι, ∑ e₁ : ι,
            (v e₁ * w e₂) * fderivWithin ℝ (fun x ↦ g x e₂) S i
              (by classical exact Pi.single e₁ (1 : ℝ)) := by
          refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
          rw [map_smul, smul_eq_mul]
          ring
      _ = ∑ e₁ : ι, ∑ e₂ : ι,
            (w e₂ * v e₁) * fderivWithin ℝ (fun x ↦ g x e₁) S i
              (by classical exact Pi.single e₂ (1 : ℝ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
          rw [h e₁ e₂, mul_comm (v e₁) (w e₂)]
      _ = ∑ e₁ : ι, fderivWithin ℝ (fun x ↦ g x e₁) S i
            (∑ e₂ : ι, w e₂ • (by classical exact Pi.single e₂ (1 : ℝ))) * v e₁ := by
          refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
          rw [map_smul, smul_eq_mul]
          ring
      _ = ∑ e : ι, fderivWithin ℝ (fun x ↦ g x e) S i w * v e := by
          refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
          rw [← pi_eq_sum_single w]

/-- Coordinate form of Poincaré's lemma on the nonnegative orthant: a `C¹` vector field `g` on the
orthant admits a `C²` potential `H` with `∇H = g` on the orthant if and only if
`∂_{e₁} g_{e₂} = ∂_{e₂} g_{e₁}` at every point of the orthant. -/
theorem poincare_lemma_orthant_partial {g : (ι → ℝ) → (ι → ℝ)}
    (hg : ContDiffOn ℝ 1 g {x : ι → ℝ | ∀ a, 0 ≤ x a}) :
    (∃ H : (ι → ℝ) → ℝ, ContDiffOn ℝ 2 H {x : ι → ℝ | ∀ a, 0 ≤ x a} ∧
      ∀ i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}, ∀ v : ι → ℝ,
        fderivWithin ℝ H {x : ι → ℝ | ∀ a, 0 ≤ x a} i v = ∑ e : ι, g i e * v e) ↔
      (∀ i ∈ {x : ι → ℝ | ∀ a, 0 ≤ x a}, ∀ e₁ e₂ : ι,
        fderivWithin ℝ (fun x ↦ g x e₂) {x : ι → ℝ | ∀ a, 0 ≤ x a} i
          (by classical exact Pi.single e₁ (1 : ℝ)) =
        fderivWithin ℝ (fun x ↦ g x e₁) {x : ι → ℝ | ∀ a, 0 ≤ x a} i
          (by classical exact Pi.single e₂ (1 : ℝ))) := by
  rw [poincare_lemma_orthant hg]
  exact forall₂_congr fun i _ ↦ symm_fderivWithin_iff_partial g i

end Poincare

end Papers.arxiv_2503_21039
