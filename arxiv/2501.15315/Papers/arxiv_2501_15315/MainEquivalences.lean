module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marijan Marković,
   "Lipschitz conditions on bounded harmonic functions on the upper half-space",
   arXiv:2501.15315 (v1), https://arxiv.org/abs/2501.15315v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors is implied.
   See README.md. -/
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2501_15315.Defs

import Mathlib.Analysis.Normed.Module.HahnBanach
import Papers.arxiv_2501_15315.BoundaryHolder
import Papers.arxiv_2501_15315.KhavinsonHalfSpace
import Papers.arxiv_2501_15315.VerticalHolder

/-!
# Modulus Hölder Equivalences and Vector-Valued Seminorm Equivalences on the Upper Half-Space

This module establishes the two main equivalence theorems for bounded harmonic functions on the
Euclidean upper half-space `upperHalfSpace n` (`1 ≤ n`) that are continuous on
`closure (upperHalfSpace n)` with Hölder exponent `α ∈ (0, 1)`:

1. **Modulus Hölder equivalences for real-valued harmonic functions (`1 ≤ n`)**: for any bounded
   real-valued harmonic function `U` on `upperHalfSpace n` that is continuous on
   `closure (upperHalfSpace n)`, the following three conditions are equivalent:
   * `(H1)` interior `α`-Hölder continuity of `U` on `upperHalfSpace n`,
   * `(H2)` boundary `α`-Hölder continuity of `|U|` on `ℝⁿ⁻¹`,
   * `(H3)` vertical `α`-Hölder growth of `|U|` along half-lines orthogonal to the boundary.
   For `2 ≤ n`, we also prove the quantitative `(H2) → (H1)` estimate with explicit constant
   `128 * (n + 1) / (α * (1 - α) ^ 2) * C₂`.
2. **Vector-valued Hölder seminorm equivalences (`1 ≤ n`, arbitrary normed space `F`)**: on the
   class `boundedHarmonicHalfSpaceClass n F` of bounded `F`-valued harmonic functions on
   `upperHalfSpace n` continuous on `closure (upperHalfSpace n)` (for an arbitrary real normed space
   `F`, via Hahn–Banach scalarization), the interior seminorm `halfSpaceHolderSeminorm1`, the
   boundary seminorm `halfSpaceHolderSeminorm2`, the vertical difference seminorm
   `halfSpaceHolderSeminorm3`, and the one-sided vertical seminorm `halfSpaceHolderSeminorm4` are
   mutually equivalent in the sense of `AreEquivalentQuantities`, and are simultaneously strictly
   positive and finite on an explicit non-constant witness whenever `2 ≤ n` and `Nontrivial F`.

## Main declarations

* `Papers.arxiv_2501_15315.abs_sub_le_of_boundary_modulus_holder`,
  `Papers.arxiv_2501_15315.holder_upperHalfSpace_of_boundary_modulus_holder`: quantitative (`2 ≤
  n`) and
  existential (`1 ≤ n`) global interior `α`-Hölder regularity from boundary modulus `α`-Hölder
  continuity.
* `Papers.arxiv_2501_15315.boundary_modulus_holder_of_holder_upperHalfSpace`,
  `Papers.arxiv_2501_15315.vertical_modulus_holder_of_holder_upperHalfSpace`: boundary and vertical
  modulus `α`-Hölder bounds from interior `α`-Hölder continuity (`1 ≤ n`).
* `Papers.arxiv_2501_15315.halfSpace_holder_iff_boundary_modulus`,
  `Papers.arxiv_2501_15315.halfSpace_holder_iff_vertical_modulus`,
  `Papers.arxiv_2501_15315.halfSpace_boundary_modulus_iff_vertical_modulus`,
  `Papers.arxiv_2501_15315.halfSpace_modulus_holder_equivalences`: pairwise and combined three-way
  equivalences among `(H1)`, `(H2)`, and `(H3)` (`1 ≤ n`).
* `Papers.arxiv_2501_15315.boundedHarmonicHalfSpaceClass`: the class of bounded `F`-valued harmonic
  functions on `upperHalfSpace n` continuous on `closure (upperHalfSpace n)`.
* `Papers.arxiv_2501_15315.eq_of_harmonicOnNhd_upperHalfSpace_one_normedSpace`: constancy of bounded
  `F`-valued harmonic functions on `upperHalfSpace 1`.
* `Papers.arxiv_2501_15315.halfSpaceHolderSeminorm2_le_seminorm1`,
  `Papers.arxiv_2501_15315.halfSpaceHolderSeminorm3_le_seminorm1`,
  `Papers.arxiv_2501_15315.halfSpaceHolderSeminorm4_le_seminorm3`,
  `Papers.arxiv_2501_15315.halfSpaceHolderSeminorm1_le_mul_seminorm2`,
  `Papers.arxiv_2501_15315.halfSpaceHolderSeminorm1_le_mul_seminorm4`,
  `Papers.arxiv_2501_15315.halfSpaceHolderSeminorm1_le_mul_seminorm3`: quantitative `ℝ≥0∞`
  comparisons
  among the four half-space Hölder seminorms.
* `Papers.arxiv_2501_15315.areEquivalentQuantities_halfSpaceHolderSeminorm1_seminorm2`,
  `Papers.arxiv_2501_15315.areEquivalentQuantities_halfSpaceHolderSeminorm1_seminorm3`,
  `Papers.arxiv_2501_15315.areEquivalentQuantities_halfSpaceHolderSeminorm2_seminorm3`,
  `Papers.arxiv_2501_15315.areEquivalentQuantities_halfSpaceHolderSeminorm1_seminorm4`,
  `Papers.arxiv_2501_15315.areEquivalentQuantities_halfSpaceHolderSeminorms`:
  `AreEquivalentQuantities`
  equivalences on `boundedHarmonicHalfSpaceClass n F` (`1 ≤ n`).
* `Papers.arxiv_2501_15315.exists_nontrivial_mem_boundedHarmonicHalfSpaceClass`: intended-domain
  non-vacuity check in arbitrary nontrivial normed spaces (`2 ≤ n`).

## Source correspondence

* Section 1 & Section 2 of `arXiv:2501.15315v1`: `\label{TH.MAIN.4}` (three-way modulus Hölder
  equivalence `(H1) ↔ (H2) ↔ (H3)` on `ℝⁿ₊`) and `\label{TH.MAIN}` (equivalence of the vector-valued
  Hölder seminorms `‖U‖₁`, `‖U‖₂`, `‖U‖₃`, via the auxiliary seminorm `‖U‖₄`).
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_15315

/-! ### Closure extension helper along vertical translations -/

private theorem norm_sub_le_closure_of_upperHalfSpace {F : Type*} [SeminormedAddCommGroup F]
    {n : ℕ} (hn : 1 ≤ n) {α C : ℝ} {U : EuclideanSpace ℝ (Fin n) → F}
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (h : ∀ x ∈ upperHalfSpace n, ∀ y ∈ upperHalfSpace n, ‖U x - U y‖ ≤ C * ‖x - y‖ ^ α)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure (upperHalfSpace n))
    (hy : y ∈ closure (upperHalfSpace n)) :
    ‖U x - U y‖ ≤ C * ‖x - y‖ ^ α := by
  have hshift_uhs : ∀ {z : EuclideanSpace ℝ (Fin n)}, z ∈ closure (upperHalfSpace n) →
      ∀ {t : ℝ}, 0 < t → z + t • lastBasisVec n ∈ upperHalfSpace n := by
    intro z hz t ht
    rw [closure_upperHalfSpace hn, mem_closedUpperHalfSpace_iff] at hz
    rw [mem_upperHalfSpace_iff, lastCoord_add, lastCoord_smul, lastBasisVec_def,
      lastCoord_halfSpacePoint hn, mul_one]
    linarith
  have htend_pt : ∀ {z : EuclideanSpace ℝ (Fin n)}, z ∈ closure (upperHalfSpace n) →
      Tendsto (fun t : ℝ ↦ U (z + t • lastBasisVec n)) (𝓝[>] 0) (𝓝 (U z)) := by
    intro z hz
    have hcont_aff : Continuous (fun t : ℝ ↦ z + t • lastBasisVec n) := by fun_prop
    have ht_nhds : Tendsto (fun t : ℝ ↦ z + t • lastBasisVec n) (𝓝[>] 0) (𝓝 z) := by
      simpa using (hcont_aff.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (hcont z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ subset_closure (hshift_uhs hz ht)⟩)
  refine le_of_tendsto (((htend_pt hx).sub (htend_pt hy)).norm)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
  have hbound := h _ (hshift_uhs hx ht) _ (hshift_uhs hy ht)
  rwa [add_sub_add_right_eq_sub x y (t • lastBasisVec n)] at hbound

private theorem halfSpacePoint_zero_mem_closure_upperHalfSpace {n : ℕ} (hn : 1 ≤ n)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) :
    halfSpacePoint x' 0 ∈ closure (upperHalfSpace n) := by
  rw [closure_upperHalfSpace hn]
  exact (halfSpacePoint_mem_closedUpperHalfSpace_iff hn).mpr le_rfl

/-! ### Modulus Hölder equivalences on the upper half-space -/

/-- Quantitative **global interior Hölder estimate from boundary modulus Hölder continuity**:
for `2 ≤ n` and `α ∈ (0, 1)`, if `U` is bounded and harmonic on `upperHalfSpace n`, continuous on
`closure (upperHalfSpace n)`, and satisfies
`|(|U (halfSpacePoint x' 0)| - |U (halfSpacePoint y' 0)|)| ≤ C₂ * ‖x' - y'‖ ^ α` for all
`x', y' ∈ ℝⁿ⁻¹`, then
`|U x - U y| ≤ 128 * (n + 1) / (α * (1 - α) ^ 2) * C₂ * ‖x - y‖ ^ α` for all
`x, y ∈ upperHalfSpace n`. -/
theorem abs_sub_le_of_boundary_modulus_holder {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {C₂ : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (hmod : ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
      |(|U (halfSpacePoint x' 0)| - |U (halfSpacePoint y' 0)|)| ≤ C₂ * ‖x' - y'‖ ^ α)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n)
    (hy : y ∈ upperHalfSpace n) :
    |U x - U y| ≤ 128 * ((n : ℝ) + 1) / (α * (1 - α) ^ 2) * C₂ * ‖x - y‖ ^ α := by
  have hn1 : 1 ≤ n := by omega
  have hcont_bdy : Continuous (fun x' : EuclideanSpace ℝ (Fin (n - 1)) ↦ U (halfSpacePoint x' 0)) :=
    hcont.comp_continuous (continuous_halfSpacePoint.comp (continuous_id.prodMk continuous_const))
      (halfSpacePoint_zero_mem_closure_upperHalfSpace hn1)
  have hbdy := abs_boundary_sub_le_two_mul_of_abs_sub hα.1 hcont_bdy hmod
  refine (abs_sub_le_of_boundary_holder hn hα hU hcont hbdd hbdy hx hy).trans_eq ?_
  ring

/-- **Boundary modulus Hölder continuity implies global interior Hölder continuity**:
for `1 ≤ n` and `α ∈ (0, 1)`, if `U` is a real-valued bounded harmonic function on
`upperHalfSpace n`, continuous on `closure (upperHalfSpace n)`, such that there exists `C₂` with
`|(|U (halfSpacePoint x' 0)| - |U (halfSpacePoint y' 0)|)| ≤ C₂ * ‖x' - y'‖ ^ α` for all
`x', y' ∈ ℝⁿ⁻¹`, then there exists `C₁` such that `|U x - U y| ≤ C₁ * ‖x - y‖ ^ α` for all
`x, y ∈ upperHalfSpace n`. -/
theorem holder_upperHalfSpace_of_boundary_modulus_holder {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (hmod : ∃ C₂ : ℝ, ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
      |(|U (halfSpacePoint x' 0)| - |U (halfSpacePoint y' 0)|)| ≤ C₂ * ‖x' - y'‖ ^ α) :
    ∃ C₁ : ℝ, ∀ x ∈ upperHalfSpace n, ∀ y ∈ upperHalfSpace n,
      |U x - U y| ≤ C₁ * ‖x - y‖ ^ α := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨0, fun x hx y hy ↦ ?_⟩
    rw [eq_of_harmonicOnNhd_upperHalfSpace_one hU hbdd hx hy, sub_self, abs_zero, zero_mul]
  · obtain ⟨C₂, hC₂⟩ := hmod
    exact ⟨128 * ((n : ℝ) + 1) / (α * (1 - α) ^ 2) * C₂, fun _ hx _ hy ↦
      abs_sub_le_of_boundary_modulus_holder hn2 hα hU hcont hbdd hC₂ hx hy⟩

/-- **Interior Hölder continuity implies boundary modulus Hölder continuity**:
for `1 ≤ n` and any `α : ℝ`, if `U` is continuous on `closure (upperHalfSpace n)` and satisfies
`|U x - U y| ≤ C₁ * ‖x - y‖ ^ α` on `upperHalfSpace n`, then `|U|` satisfies the `α`-Hölder bound
on the boundary hyperplane `ℝⁿ⁻¹`. -/
theorem boundary_modulus_holder_of_holder_upperHalfSpace {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hH1 : ∃ C₁ : ℝ, ∀ x ∈ upperHalfSpace n, ∀ y ∈ upperHalfSpace n,
      |U x - U y| ≤ C₁ * ‖x - y‖ ^ α) :
    ∃ C₂ : ℝ, ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
      |(|U (halfSpacePoint x' 0)| - |U (halfSpacePoint y' 0)|)| ≤ C₂ * ‖x' - y'‖ ^ α := by
  obtain ⟨C₁, hC₁⟩ := hH1
  refine ⟨C₁, fun x' y' ↦ ?_⟩
  have hcl := norm_sub_le_closure_of_upperHalfSpace hn hcont
    (fun x hx y hy ↦ by simpa only [Real.norm_eq_abs] using hC₁ x hx y hy)
    (halfSpacePoint_zero_mem_closure_upperHalfSpace hn x')
    (halfSpacePoint_zero_mem_closure_upperHalfSpace hn y')
  rw [Real.norm_eq_abs, ← dist_eq_norm, dist_halfSpacePoint_zero, dist_eq_norm] at hcl
  exact (abs_abs_sub_abs_le _ _).trans hcl

/-- **Interior Hölder continuity implies vertical modulus Hölder growth**:
for `1 ≤ n` and any `α : ℝ`, if `U` is continuous on `closure (upperHalfSpace n)` and satisfies
`|U x - U y| ≤ C₁ * ‖x - y‖ ^ α` on `upperHalfSpace n`, then `|U|` satisfies the vertical
`α`-Hölder bound `|(|U (halfSpacePoint x' xn)| - |U (halfSpacePoint x' 0)|)| ≤ C₃ * xn ^ α` for
all `x' ∈ ℝⁿ⁻¹` and `0 < xn`. -/
theorem vertical_modulus_holder_of_holder_upperHalfSpace {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hH1 : ∃ C₁ : ℝ, ∀ x ∈ upperHalfSpace n, ∀ y ∈ upperHalfSpace n,
      |U x - U y| ≤ C₁ * ‖x - y‖ ^ α) :
    ∃ C₃ : ℝ, ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ), 0 < xn →
      |(|U (halfSpacePoint x' xn)| - |U (halfSpacePoint x' 0)|)| ≤ C₃ * xn ^ α := by
  obtain ⟨C₁, hC₁⟩ := hH1
  refine ⟨C₁, fun x' xn hxn ↦ ?_⟩
  have hxxn : halfSpacePoint x' xn ∈ closure (upperHalfSpace n) :=
    subset_closure ((halfSpacePoint_mem_upperHalfSpace_iff hn).mpr hxn)
  have hcl := norm_sub_le_closure_of_upperHalfSpace hn hcont
    (fun x hx y hy ↦ by simpa only [Real.norm_eq_abs] using hC₁ x hx y hy)
    hxxn (halfSpacePoint_zero_mem_closure_upperHalfSpace hn x')
  rw [Real.norm_eq_abs, ← dist_eq_norm, dist_halfSpacePoint_same_fst hn, sub_zero,
    abs_of_pos hxn] at hcl
  exact (abs_abs_sub_abs_le _ _).trans hcl

/-- **Equivalence between interior Hölder continuity and boundary modulus Hölder continuity**:
for `1 ≤ n`, `α ∈ (0, 1)`, and any real-valued bounded harmonic function `U` on `upperHalfSpace n`
continuous on `closure (upperHalfSpace n)`, interior `α`-Hölder continuity `(H1)` is equivalent to
boundary modulus `α`-Hölder continuity `(H2)`. -/
theorem halfSpace_holder_iff_boundary_modulus {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n)) :
    (∃ C₁ : ℝ, ∀ x ∈ upperHalfSpace n, ∀ y ∈ upperHalfSpace n,
        |U x - U y| ≤ C₁ * ‖x - y‖ ^ α) ↔
      (∃ C₂ : ℝ, ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
        |(|U (halfSpacePoint x' 0)| - |U (halfSpacePoint y' 0)|)| ≤ C₂ * ‖x' - y'‖ ^ α) :=
  ⟨boundary_modulus_holder_of_holder_upperHalfSpace hn hcont,
    holder_upperHalfSpace_of_boundary_modulus_holder hn hα hU hcont hbdd⟩

/-- **Equivalence between interior Hölder continuity and vertical modulus Hölder growth**:
for `1 ≤ n`, `α ∈ (0, 1)`, and any real-valued bounded harmonic function `U` on `upperHalfSpace n`
continuous on `closure (upperHalfSpace n)`, interior `α`-Hölder continuity `(H1)` is equivalent to
vertical modulus `α`-Hölder growth `(H3)`. -/
theorem halfSpace_holder_iff_vertical_modulus {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n)) :
    (∃ C₁ : ℝ, ∀ x ∈ upperHalfSpace n, ∀ y ∈ upperHalfSpace n,
        |U x - U y| ≤ C₁ * ‖x - y‖ ^ α) ↔
      (∃ C₃ : ℝ, ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ), 0 < xn →
        |(|U (halfSpacePoint x' xn)| - |U (halfSpacePoint x' 0)|)| ≤ C₃ * xn ^ α) :=
  ⟨vertical_modulus_holder_of_holder_upperHalfSpace hn hcont,
    holder_upperHalfSpace_of_vertical_modulus_holder hn hα hU hcont hbdd⟩

/-- **Equivalence between boundary modulus Hölder continuity and vertical modulus Hölder growth**:
for `1 ≤ n`, `α ∈ (0, 1)`, and any real-valued bounded harmonic function `U` on `upperHalfSpace n`
continuous on `closure (upperHalfSpace n)`, boundary modulus `α`-Hölder continuity `(H2)` is
equivalent to vertical modulus `α`-Hölder growth `(H3)`. -/
theorem halfSpace_boundary_modulus_iff_vertical_modulus {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n)) :
    (∃ C₂ : ℝ, ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
        |(|U (halfSpacePoint x' 0)| - |U (halfSpacePoint y' 0)|)| ≤ C₂ * ‖x' - y'‖ ^ α) ↔
      (∃ C₃ : ℝ, ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ), 0 < xn →
        |(|U (halfSpacePoint x' xn)| - |U (halfSpacePoint x' 0)|)| ≤ C₃ * xn ^ α) :=
  (halfSpace_holder_iff_boundary_modulus hn hα hU hcont hbdd).symm.trans
    (halfSpace_holder_iff_vertical_modulus hn hα hU hcont hbdd)

/-- **Three-way modulus Hölder equivalence on the upper half-space**:
for `1 ≤ n`, `α ∈ (0, 1)`, and any real-valued bounded harmonic function `U` on `upperHalfSpace n`
continuous on `closure (upperHalfSpace n)`, interior `α`-Hölder continuity `(H1)`, boundary modulus
`α`-Hölder continuity `(H2)`, and vertical modulus `α`-Hölder growth `(H3)` are mutually
equivalent. -/
theorem halfSpace_modulus_holder_equivalences {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n)) :
    ((∃ C₁ : ℝ, ∀ x ∈ upperHalfSpace n, ∀ y ∈ upperHalfSpace n,
        |U x - U y| ≤ C₁ * ‖x - y‖ ^ α) ↔
      (∃ C₂ : ℝ, ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
        |(|U (halfSpacePoint x' 0)| - |U (halfSpacePoint y' 0)|)| ≤ C₂ * ‖x' - y'‖ ^ α)) ∧
    ((∃ C₂ : ℝ, ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
        |(|U (halfSpacePoint x' 0)| - |U (halfSpacePoint y' 0)|)| ≤ C₂ * ‖x' - y'‖ ^ α) ↔
      (∃ C₃ : ℝ, ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ), 0 < xn →
        |(|U (halfSpacePoint x' xn)| - |U (halfSpacePoint x' 0)|)| ≤ C₃ * xn ^ α)) ∧
    ((∃ C₁ : ℝ, ∀ x ∈ upperHalfSpace n, ∀ y ∈ upperHalfSpace n,
        |U x - U y| ≤ C₁ * ‖x - y‖ ^ α) ↔
      (∃ C₃ : ℝ, ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ), 0 < xn →
        |(|U (halfSpacePoint x' xn)| - |U (halfSpacePoint x' 0)|)| ≤ C₃ * xn ^ α)) :=
  ⟨halfSpace_holder_iff_boundary_modulus hn hα hU hcont hbdd,
    halfSpace_boundary_modulus_iff_vertical_modulus hn hα hU hcont hbdd,
    halfSpace_holder_iff_vertical_modulus hn hα hU hcont hbdd⟩

/-! ### Vector-valued bounded harmonic class and Hölder seminorm equivalences -/

/-- The class of bounded `F`-valued harmonic functions on `upperHalfSpace n` that are continuous on
`closure (upperHalfSpace n)`. -/
def boundedHarmonicHalfSpaceClass (n : ℕ) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] : Set (EuclideanSpace ℝ (Fin n) → F) :=
  {U | HarmonicOnNhd U (upperHalfSpace n) ∧
    ContinuousOn U (closure (upperHalfSpace n)) ∧
    Bornology.IsBounded (U '' upperHalfSpace n)}

/-- Defining formula for `boundedHarmonicHalfSpaceClass`. -/
theorem boundedHarmonicHalfSpaceClass_def (n : ℕ) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    boundedHarmonicHalfSpaceClass n F =
      {U | HarmonicOnNhd U (upperHalfSpace n) ∧
        ContinuousOn U (closure (upperHalfSpace n)) ∧
        Bornology.IsBounded (U '' upperHalfSpace n)} := by
  rw [boundedHarmonicHalfSpaceClass]

@[simp, grind =]
theorem mem_boundedHarmonicHalfSpaceClass_iff {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : EuclideanSpace ℝ (Fin n) → F} :
    U ∈ boundedHarmonicHalfSpaceClass n F ↔
      HarmonicOnNhd U (upperHalfSpace n) ∧
        ContinuousOn U (closure (upperHalfSpace n)) ∧
        Bornology.IsBounded (U '' upperHalfSpace n) := by
  rw [boundedHarmonicHalfSpaceClass, Set.mem_ofPred_eq]

/-- Every bounded `F`-valued harmonic function `U` on `upperHalfSpace 1` (for an arbitrary real
normed space `F`) is constant on `upperHalfSpace 1`. -/
theorem eq_of_harmonicOnNhd_upperHalfSpace_one_normedSpace
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : EuclideanSpace ℝ (Fin 1) → F}
    (hU : HarmonicOnNhd U (upperHalfSpace 1))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace 1))
    {x y : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ upperHalfSpace 1)
    (hy : y ∈ upperHalfSpace 1) :
    U x = U y := by
  obtain ⟨ℓ, _, hℓ_eq⟩ := exists_dual_vector'' ℝ (U x - U y)
  have hℓ_bdd : Bornology.IsBounded ((ℓ ∘ U) '' upperHalfSpace 1) := by
    rw [Set.image_comp]
    exact ℓ.lipschitzWith.isBounded_image hbdd
  have hconst := eq_of_harmonicOnNhd_upperHalfSpace_one (hU.comp_CLM ℓ) hℓ_bdd hx hy
  have hzero : ℓ (U x - U y) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hconst
  exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa using hℓ_eq.symm.trans hzero))

/-- For `1 ≤ n`, any `α : ℝ`, and any `U : EuclideanSpace ℝ (Fin n) → F` continuous on
`closure (upperHalfSpace n)`, the boundary `α`-Hölder seminorm is bounded by the interior
`α`-Hölder seminorm: `halfSpaceHolderSeminorm2 n α U ≤ halfSpaceHolderSeminorm1 n α U`. -/
theorem halfSpaceHolderSeminorm2_le_seminorm1 {F : Type*} [SeminormedAddCommGroup F]
    {n : ℕ} (hn : 1 ≤ n) (α : ℝ) {U : EuclideanSpace ℝ (Fin n) → F}
    (hcont : ContinuousOn U (closure (upperHalfSpace n))) :
    halfSpaceHolderSeminorm2 n α U ≤ halfSpaceHolderSeminorm1 n α U := by
  rcases eq_top_or_lt_top (halfSpaceHolderSeminorm1 n α U) with htop | hlt
  · rw [htop]
    exact le_top
  · set c : ℝ := (halfSpaceHolderSeminorm1 n α U).toReal
    have hc_eq : ENNReal.ofReal c = halfSpaceHolderSeminorm1 n α U :=
      ENNReal.ofReal_toReal hlt.ne
    have h1 := (halfSpaceHolderSeminorm1_le_ofReal_iff ENNReal.toReal_nonneg).mp hc_eq.symm.le
    rw [← hc_eq, halfSpaceHolderSeminorm2_le_ofReal_iff ENNReal.toReal_nonneg]
    intro x' y'
    have hcl := norm_sub_le_closure_of_upperHalfSpace hn hcont h1
      (halfSpacePoint_zero_mem_closure_upperHalfSpace hn x')
      (halfSpacePoint_zero_mem_closure_upperHalfSpace hn y')
    have hdist : ‖halfSpacePoint x' 0 - halfSpacePoint y' 0‖ = ‖x' - y'‖ := by
      rw [← dist_eq_norm, dist_halfSpacePoint_zero, dist_eq_norm]
    rwa [hdist] at hcl

/-- For `1 ≤ n`, any `α : ℝ`, and any `U : EuclideanSpace ℝ (Fin n) → F`, the vertical difference
`α`-Hölder seminorm is bounded by the interior `α`-Hölder seminorm:
`halfSpaceHolderSeminorm3 n α U ≤ halfSpaceHolderSeminorm1 n α U`. -/
theorem halfSpaceHolderSeminorm3_le_seminorm1 {F : Type*} [SeminormedAddCommGroup F]
    {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (U : EuclideanSpace ℝ (Fin n) → F) :
    halfSpaceHolderSeminorm3 n α U ≤ halfSpaceHolderSeminorm1 n α U := by
  rw [halfSpaceHolderSeminorm3_def, halfSpaceHolderSeminorm1_def]
  refine iSup_le fun x' ↦ iSup_le fun xn ↦ iSup_le fun hxn ↦
    iSup_le fun yn ↦ iSup_le fun hyn ↦ iSup_le fun hne ↦ ?_
  let x := halfSpacePoint x' xn
  let y := halfSpacePoint x' yn
  have hx : x ∈ upperHalfSpace n := (halfSpacePoint_mem_upperHalfSpace_iff hn).mpr hxn
  have hy : y ∈ upperHalfSpace n := (halfSpacePoint_mem_upperHalfSpace_iff hn).mpr hyn
  have hxy : x ≠ y := fun h ↦ hne (by simpa [x, y, hn] using congrArg lastCoord h)
  have hdist : ‖x - y‖ = |xn - yn| := by
    rw [← dist_eq_norm, dist_halfSpacePoint_same_fst hn]
  exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y
    (le_iSup_of_le hy (le_iSup_of_le hxy (by rw [hdist])))))

/-- For any `n : ℕ`, any `0 ≤ α`, and any `U : EuclideanSpace ℝ (Fin n) → F`, the one-sided
vertical seminorm `halfSpaceHolderSeminorm4` is bounded by `halfSpaceHolderSeminorm3`:
`halfSpaceHolderSeminorm4 n α U ≤ halfSpaceHolderSeminorm3 n α U`. -/
theorem halfSpaceHolderSeminorm4_le_seminorm3 {F : Type*} [SeminormedAddCommGroup F]
    (n : ℕ) {α : ℝ} (hα : 0 ≤ α) (U : EuclideanSpace ℝ (Fin n) → F) :
    halfSpaceHolderSeminorm4 n α U ≤ halfSpaceHolderSeminorm3 n α U := by
  rw [halfSpaceHolderSeminorm4_def, halfSpaceHolderSeminorm3_def]
  refine iSup_le fun x' ↦ iSup_le fun xn ↦ iSup_le fun hxn ↦
    iSup_le fun yn ↦ iSup_le fun hlt ↦ ?_
  have hyn : 0 < yn := hxn.trans hlt
  have hne : xn ≠ yn := hlt.ne
  have hrpow : |xn - yn| ^ α ≤ yn ^ α := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    exact Real.rpow_le_rpow (sub_nonneg.mpr hlt.le) (sub_le_self yn hxn.le) hα
  have hpos : 0 < |xn - yn| ^ α := Real.rpow_pos_of_pos (abs_sub_pos.mpr hne) α
  refine le_iSup_of_le x' (le_iSup_of_le xn (le_iSup_of_le hxn
    (le_iSup_of_le yn (le_iSup_of_le hyn (le_iSup_of_le hne ?_)))))
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (norm_nonneg _) hpos hrpow)

/-- Quantitative **boundary-to-interior seminorm bound** for vector-valued harmonic functions:
for `1 ≤ n`, `α ∈ (0, 1)`, any real normed space `F`, and any
`U ∈ boundedHarmonicHalfSpaceClass n F`,
`halfSpaceHolderSeminorm1 n α U ≤ ENNReal.ofReal (64 * (n + 1) / (α * (1 - α) ^ 2)) *
  halfSpaceHolderSeminorm2 n α U`. -/
theorem halfSpaceHolderSeminorm1_le_mul_seminorm2
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {U : EuclideanSpace ℝ (Fin n) → F}
    (hU : U ∈ boundedHarmonicHalfSpaceClass n F) :
    halfSpaceHolderSeminorm1 n α U ≤
      ENNReal.ofReal (64 * ((n : ℝ) + 1) / (α * (1 - α) ^ 2)) *
        halfSpaceHolderSeminorm2 n α U := by
  obtain ⟨hU_harm, hU_cont, hU_bdd⟩ := mem_boundedHarmonicHalfSpaceClass_iff.mp hU
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hzero : halfSpaceHolderSeminorm1 1 α U ≤ ENNReal.ofReal 0 := by
      rw [halfSpaceHolderSeminorm1_le_ofReal_iff le_rfl]
      intro x hx y hy
      rw [eq_of_harmonicOnNhd_upperHalfSpace_one_normedSpace hU_harm hU_bdd hx hy,
        sub_self, norm_zero, zero_mul]
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hzero
    rw [hzero]
    exact zero_le
  · set K : ℝ := 64 * ((n : ℝ) + 1) / (α * (1 - α) ^ 2)
    have hK_pos : 0 < K := by
      have hα0 : 0 < α := hα.1
      have h1α : 0 < 1 - α := sub_pos.mpr hα.2
      dsimp [K]
      positivity
    rcases eq_top_or_lt_top (halfSpaceHolderSeminorm2 n α U) with htop | hlt
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK_pos).ne']
      exact le_top
    · set c : ℝ := (halfSpaceHolderSeminorm2 n α U).toReal
      have hc_eq : ENNReal.ofReal c = halfSpaceHolderSeminorm2 n α U :=
        ENNReal.ofReal_toReal hlt.ne
      have hbdy := (halfSpaceHolderSeminorm2_le_ofReal_iff ENNReal.toReal_nonneg).mp hc_eq.symm.le
      rw [← hc_eq, ← ENNReal.ofReal_mul hK_pos.le,
        halfSpaceHolderSeminorm1_le_ofReal_iff (mul_nonneg hK_pos.le ENNReal.toReal_nonneg)]
      intro x hx y hy
      obtain ⟨ℓ, hℓ_norm, hℓ_eq⟩ := exists_dual_vector'' ℝ (U x - U y)
      have hℓ_bdd : Bornology.IsBounded ((ℓ ∘ U) '' upperHalfSpace n) := by
        rw [Set.image_comp]
        exact ℓ.lipschitzWith.isBounded_image hU_bdd
      have hℓ_bdy : ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
          |(ℓ ∘ U) (halfSpacePoint x' 0) - (ℓ ∘ U) (halfSpacePoint y' 0)| ≤
            c * ‖x' - y'‖ ^ α := fun x' y' ↦ by
        rw [Function.comp_apply, Function.comp_apply, ← map_sub, ← Real.norm_eq_abs]
        exact (ℓ.le_opNorm _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hℓ_norm).trans (hbdy x' y'))
      have hbound := abs_sub_le_of_boundary_holder hn2 hα (hU_harm.comp_CLM ℓ)
        (ℓ.continuous.comp_continuousOn hU_cont) hℓ_bdd hℓ_bdy hx hy
      rw [Function.comp_apply, Function.comp_apply, ← map_sub, hℓ_eq] at hbound
      simpa [abs_of_nonneg (norm_nonneg _)] using hbound

/-- Quantitative **one-sided-vertical-to-interior seminorm bound** for vector-valued harmonic
functions: for `1 ≤ n`, `α ∈ (0, 1)`, any real normed space `F`, and any
`U ∈ boundedHarmonicHalfSpaceClass n F`,
`halfSpaceHolderSeminorm1 n α U ≤ ENNReal.ofReal (208 * (n + 2) / (α * (1 - α))) *
  halfSpaceHolderSeminorm4 n α U`. -/
theorem halfSpaceHolderSeminorm1_le_mul_seminorm4
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {U : EuclideanSpace ℝ (Fin n) → F}
    (hU : U ∈ boundedHarmonicHalfSpaceClass n F) :
    halfSpaceHolderSeminorm1 n α U ≤
      ENNReal.ofReal (208 * ((n : ℝ) + 2) / (α * (1 - α))) *
        halfSpaceHolderSeminorm4 n α U := by
  obtain ⟨hU_harm, _, hU_bdd⟩ := mem_boundedHarmonicHalfSpaceClass_iff.mp hU
  set K : ℝ := 208 * ((n : ℝ) + 2) / (α * (1 - α))
  have hK_pos : 0 < K := by
    have hα0 : 0 < α := hα.1
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    dsimp [K]
    positivity
  rcases eq_top_or_lt_top (halfSpaceHolderSeminorm4 n α U) with htop | hlt
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK_pos).ne']
    exact le_top
  · set c : ℝ := (halfSpaceHolderSeminorm4 n α U).toReal
    have hc_eq : ENNReal.ofReal c = halfSpaceHolderSeminorm4 n α U :=
      ENNReal.ofReal_toReal hlt.ne
    have hvert := (halfSpaceHolderSeminorm4_le_ofReal_iff ENNReal.toReal_nonneg).mp hc_eq.symm.le
    rw [← hc_eq, ← ENNReal.ofReal_mul hK_pos.le,
      halfSpaceHolderSeminorm1_le_ofReal_iff (mul_nonneg hK_pos.le ENNReal.toReal_nonneg)]
    intro x hx y hy
    obtain ⟨ℓ, hℓ_norm, hℓ_eq⟩ := exists_dual_vector'' ℝ (U x - U y)
    have hℓ_bdd : Bornology.IsBounded ((ℓ ∘ U) '' upperHalfSpace n) := by
      rw [Set.image_comp]
      exact ℓ.lipschitzWith.isBounded_image hU_bdd
    have hℓ_vert : ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn yn : ℝ),
        0 < xn → xn < yn →
          |(ℓ ∘ U) (halfSpacePoint x' xn) - (ℓ ∘ U) (halfSpacePoint x' yn)| ≤
            c * yn ^ α := fun x' xn yn hxn hlt_xy ↦ by
      rw [Function.comp_apply, Function.comp_apply, ← map_sub, ← Real.norm_eq_abs]
      exact (ℓ.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hℓ_norm).trans (hvert x' xn yn hxn hlt_xy))
    have hbound := abs_sub_le_of_vertical_holder hn hα (hU_harm.comp_CLM ℓ) hℓ_bdd hℓ_vert hx hy
    rw [Function.comp_apply, Function.comp_apply, ← map_sub, hℓ_eq] at hbound
    simpa [abs_of_nonneg (norm_nonneg _)] using hbound

/-- Quantitative **vertical-to-interior seminorm bound** for vector-valued harmonic functions:
for `1 ≤ n`, `α ∈ (0, 1)`, any real normed space `F`, and any
`U ∈ boundedHarmonicHalfSpaceClass n F`,
`halfSpaceHolderSeminorm1 n α U ≤ ENNReal.ofReal (208 * (n + 2) / (α * (1 - α))) *
  halfSpaceHolderSeminorm3 n α U`. -/
theorem halfSpaceHolderSeminorm1_le_mul_seminorm3
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {U : EuclideanSpace ℝ (Fin n) → F}
    (hU : U ∈ boundedHarmonicHalfSpaceClass n F) :
    halfSpaceHolderSeminorm1 n α U ≤
      ENNReal.ofReal (208 * ((n : ℝ) + 2) / (α * (1 - α))) *
        halfSpaceHolderSeminorm3 n α U := by
  refine (halfSpaceHolderSeminorm1_le_mul_seminorm4 hn hα hU).trans ?_
  gcongr
  exact halfSpaceHolderSeminorm4_le_seminorm3 n hα.1.le U

/-- **Equivalence of the interior and boundary Hölder seminorms** on
`boundedHarmonicHalfSpaceClass n F` (`1 ≤ n`, `α ∈ (0, 1)`, arbitrary real normed space `F`). -/
theorem areEquivalentQuantities_halfSpaceHolderSeminorm1_seminorm2
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    AreEquivalentQuantities (boundedHarmonicHalfSpaceClass n F)
      (halfSpaceHolderSeminorm1 n α) (halfSpaceHolderSeminorm2 n α) := by
  have hC₁ : 0 < 64 * ((n : ℝ) + 1) / (α * (1 - α) ^ 2) := by
    have hα0 : 0 < α := hα.1
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    positivity
  rw [areEquivalentQuantities_iff]
  refine ⟨64 * ((n : ℝ) + 1) / (α * (1 - α) ^ 2), hC₁, 1, one_pos, fun U hU ↦
    ⟨halfSpaceHolderSeminorm1_le_mul_seminorm2 hn hα hU, ?_⟩⟩
  rw [ENNReal.ofReal_one, one_mul]
  exact halfSpaceHolderSeminorm2_le_seminorm1 hn α
    (mem_boundedHarmonicHalfSpaceClass_iff.mp hU).2.1

/-- **Equivalence of the interior and vertical difference Hölder seminorms** on
`boundedHarmonicHalfSpaceClass n F` (`1 ≤ n`, `α ∈ (0, 1)`, arbitrary real normed space `F`). -/
theorem areEquivalentQuantities_halfSpaceHolderSeminorm1_seminorm3
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    AreEquivalentQuantities (boundedHarmonicHalfSpaceClass n F)
      (halfSpaceHolderSeminorm1 n α) (halfSpaceHolderSeminorm3 n α) := by
  have hC₁ : 0 < 208 * ((n : ℝ) + 2) / (α * (1 - α)) := by
    have hα0 : 0 < α := hα.1
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    positivity
  rw [areEquivalentQuantities_iff]
  refine ⟨208 * ((n : ℝ) + 2) / (α * (1 - α)), hC₁, 1, one_pos, fun U hU ↦
    ⟨halfSpaceHolderSeminorm1_le_mul_seminorm3 hn hα hU, ?_⟩⟩
  rw [ENNReal.ofReal_one, one_mul]
  exact halfSpaceHolderSeminorm3_le_seminorm1 hn α U

/-- **Equivalence of the boundary and vertical difference Hölder seminorms** on
`boundedHarmonicHalfSpaceClass n F` (`1 ≤ n`, `α ∈ (0, 1)`, arbitrary real normed space `F`). -/
theorem areEquivalentQuantities_halfSpaceHolderSeminorm2_seminorm3
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    AreEquivalentQuantities (boundedHarmonicHalfSpaceClass n F)
      (halfSpaceHolderSeminorm2 n α) (halfSpaceHolderSeminorm3 n α) :=
  (areEquivalentQuantities_halfSpaceHolderSeminorm1_seminorm2 hn hα).symm.trans
    (areEquivalentQuantities_halfSpaceHolderSeminorm1_seminorm3 hn hα)

/-- **Equivalence of the interior and one-sided vertical Hölder seminorms** on
`boundedHarmonicHalfSpaceClass n F` (`1 ≤ n`, `α ∈ (0, 1)`, arbitrary real normed space `F`). -/
theorem areEquivalentQuantities_halfSpaceHolderSeminorm1_seminorm4
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    AreEquivalentQuantities (boundedHarmonicHalfSpaceClass n F)
      (halfSpaceHolderSeminorm1 n α) (halfSpaceHolderSeminorm4 n α) := by
  have hC₁ : 0 < 208 * ((n : ℝ) + 2) / (α * (1 - α)) := by
    have hα0 : 0 < α := hα.1
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    positivity
  rw [areEquivalentQuantities_iff]
  refine ⟨208 * ((n : ℝ) + 2) / (α * (1 - α)), hC₁, 1, one_pos, fun U hU ↦
    ⟨halfSpaceHolderSeminorm1_le_mul_seminorm4 hn hα hU, ?_⟩⟩
  rw [ENNReal.ofReal_one, one_mul]
  exact (halfSpaceHolderSeminorm4_le_seminorm3 n hα.1.le U).trans
    (halfSpaceHolderSeminorm3_le_seminorm1 hn α U)

/-- **Mutual equivalence of the three half-space Hölder seminorms** (`‖U‖₁`, `‖U‖₂`, `‖U‖₃`) on
`boundedHarmonicHalfSpaceClass n F` for `1 ≤ n`, `α ∈ (0, 1)`, and any real normed space `F`. -/
theorem areEquivalentQuantities_halfSpaceHolderSeminorms
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    AreEquivalentQuantities (boundedHarmonicHalfSpaceClass n F)
        (halfSpaceHolderSeminorm1 n α) (halfSpaceHolderSeminorm2 n α) ∧
      AreEquivalentQuantities (boundedHarmonicHalfSpaceClass n F)
        (halfSpaceHolderSeminorm2 n α) (halfSpaceHolderSeminorm3 n α) ∧
      AreEquivalentQuantities (boundedHarmonicHalfSpaceClass n F)
        (halfSpaceHolderSeminorm1 n α) (halfSpaceHolderSeminorm3 n α) :=
  ⟨areEquivalentQuantities_halfSpaceHolderSeminorm1_seminorm2 hn hα,
    areEquivalentQuantities_halfSpaceHolderSeminorm2_seminorm3 hn hα,
    areEquivalentQuantities_halfSpaceHolderSeminorm1_seminorm3 hn hα⟩

/-! ### Vector-valued intended-domain non-vacuity check -/

/-- **Vector-valued non-vacuity on `boundedHarmonicHalfSpaceClass`**: for every dimension `2 ≤ n`,
every exponent `α ∈ (0, 1)`, and every nontrivial real normed space `F`, there exists a bounded
`F`-valued harmonic function `U` on `upperHalfSpace n` continuous on `closure (upperHalfSpace n)`
whose three Hölder seminorms `halfSpaceHolderSeminorm1`, `halfSpaceHolderSeminorm2`, and
`halfSpaceHolderSeminorm3` are simultaneously strictly positive and finite. -/
theorem exists_nontrivial_mem_boundedHarmonicHalfSpaceClass
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
    {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ U ∈ boundedHarmonicHalfSpaceClass n F,
      (0 < halfSpaceHolderSeminorm1 n α U ∧ halfSpaceHolderSeminorm1 n α U < ⊤) ∧
      (0 < halfSpaceHolderSeminorm2 n α U ∧ halfSpaceHolderSeminorm2 n α U < ⊤) ∧
      (0 < halfSpaceHolderSeminorm3 n α U ∧ halfSpaceHolderSeminorm3 n α U < ⊤) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let L : ℝ →L[ℝ] F := (1 : ℝ →L[ℝ] ℝ).smulRight v₀
  let U : EuclideanSpace ℝ (Fin n) → F := L ∘ shiftedPoissonWitness n
  have hU_apply : ∀ x, U x = shiftedPoissonWitness n x • v₀ := fun x ↦ by
    simp [U, L]
  have hU_mem : U ∈ boundedHarmonicHalfSpaceClass n F := by
    rw [mem_boundedHarmonicHalfSpaceClass_iff]
    refine ⟨(harmonicOnNhd_shiftedPoissonWitness hn1).comp_CLM L,
      L.continuous.comp_continuousOn (continuousOn_shiftedPoissonWitness_closure hn1), ?_⟩
    rw [Set.image_comp]
    exact L.lipschitzWith.isBounded_image (isBounded_shiftedPoissonWitness_upperHalfSpace n)
  have h1_pos : 0 < halfSpaceHolderSeminorm1 n α U := by
    let p : EuclideanSpace ℝ (Fin n) := halfSpacePoint 0 1
    let q : EuclideanSpace ℝ (Fin n) := halfSpacePoint 0 2
    have hp : p ∈ upperHalfSpace n := (halfSpacePoint_mem_upperHalfSpace_iff hn1).mpr one_pos
    have hq : q ∈ upperHalfSpace n := (halfSpacePoint_mem_upperHalfSpace_iff hn1).mpr two_pos
    have hpq : p ≠ q := fun h ↦ by simpa [p, q, hn1] using congrArg lastCoord h
    have hdiff_pos : 0 < ‖U p - U q‖ := by
      rw [hU_apply, hU_apply, ← sub_smul, norm_smul, Real.norm_eq_abs]
      exact mul_pos (abs_sub_pos.mpr (shiftedPoissonWitness_ne_on_upperHalfSpace hn)) hv₀_pos
    have hq_pos : 0 < ENNReal.ofReal (‖U p - U q‖ / ‖p - q‖ ^ α) :=
      ENNReal.ofReal_pos.mpr (div_pos hdiff_pos (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hpq) α))
    rw [halfSpaceHolderSeminorm1_def]
    exact hq_pos.trans_le (le_iSup_of_le p (le_iSup_of_le hp
      (le_iSup_of_le q (le_iSup_of_le hq (le_iSup_of_le hpq le_rfl)))))
  obtain ⟨C, hC_pos, hC⟩ := exists_holder_bounds_shiftedPoissonWitness hn1 hα
  have h1_lt : halfSpaceHolderSeminorm1 n α U < ⊤ := by
    have hle : halfSpaceHolderSeminorm1 n α U ≤ ENNReal.ofReal (C * ‖v₀‖) := by
      rw [halfSpaceHolderSeminorm1_le_ofReal_iff (mul_nonneg hC_pos.le hv₀_pos.le)]
      intro x hx y hy
      rw [hU_apply, hU_apply, ← sub_smul, norm_smul, Real.norm_eq_abs]
      have hw := hC x (upperHalfSpace_subset_closedUpperHalfSpace n hx)
        y (upperHalfSpace_subset_closedUpperHalfSpace n hy)
      exact (mul_le_mul_of_nonneg_right hw hv₀_pos.le).trans_eq (by ring)
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have h2_lt : halfSpaceHolderSeminorm2 n α U < ⊤ :=
    (halfSpaceHolderSeminorm2_le_seminorm1 hn1 α
      (mem_boundedHarmonicHalfSpaceClass_iff.mp hU_mem).2.1).trans_lt h1_lt
  have h3_lt : halfSpaceHolderSeminorm3 n α U < ⊤ :=
    (halfSpaceHolderSeminorm3_le_seminorm1 hn1 α U).trans_lt h1_lt
  have h2_pos : 0 < halfSpaceHolderSeminorm2 n α U := by
    rw [pos_iff_ne_zero]
    intro h2_zero
    have hle := halfSpaceHolderSeminorm1_le_mul_seminorm2 hn1 hα hU_mem
    rw [h2_zero, mul_zero, nonpos_iff_eq_zero] at hle
    exact h1_pos.ne' hle
  have h3_pos : 0 < halfSpaceHolderSeminorm3 n α U := by
    rw [pos_iff_ne_zero]
    intro h3_zero
    have hle := halfSpaceHolderSeminorm1_le_mul_seminorm3 hn1 hα hU_mem
    rw [h3_zero, mul_zero, nonpos_iff_eq_zero] at hle
    exact h1_pos.ne' hle
  exact ⟨U, hU_mem, ⟨h1_pos, h1_lt⟩, ⟨h2_pos, h2_lt⟩, ⟨h3_pos, h3_lt⟩⟩

end Papers.arxiv_2501_15315

end
