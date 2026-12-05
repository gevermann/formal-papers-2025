module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Monod, "Eigenfunctionals for
   positive operators", arXiv:2512.10646, https://arxiv.org/abs/2512.10646v5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.LinearAlgebra.Span.Defs
public import Papers.arxiv_2512_10646.OrderIdeal

import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Kantorovich's Positive Linear Extension Theorem

This module proves Kantorovich's positive linear extension theorem (`[Jameson, Thm. 1.6.1]`,
`[Aliprantis–Tourky, Thm. 1.36]`, cited in `eigenform_final.tex`,
Section 2, line 385) by reduction to Mathlib's M. Riesz extension theorem (`riesz_extension`), and
specializes it to extending positive linear functionals from `Submodule.span ℝ A` to `orderIdeal A`
for any nonnegative generating subset `A ⊆ V⁺`. All results use standard Lean axioms.

## Main declarations

All declarations live in `Papers.arxiv_2512_10646`:

* `kantorovich_extension`: Kantorovich's positive linear extension theorem for any majorizing
  subspace `E : Submodule ℝ V` of an ordered real vector space `V`.
* `exists_positiveLinearMap_extension_orderIdeal`: specialization extending a positive linear
  functional on `Submodule.span ℝ A` (`A ⊆ V⁺`) to `orderIdeal A`.

## References

* G. J. O. Jameson, *Ordered Linear Spaces*, Theorem 1.6.1 (`[Jameson, Thm. 1.6.1]`).
* C. D. Aliprantis and R. Tourky, *Cones and Duality*, Theorem 1.36 (`[Aliprantis–Tourky,
  Thm. 1.36]`).
* N. Monod, *Eigenfunctionals for positive operators*, `arXiv:2512.10646v5`, Section 2, line 385.
-/

public section

namespace Papers.arxiv_2512_10646

/-- **Kantorovich's positive linear extension theorem** (`[Jameson, Thm. 1.6.1]`,
`[Aliprantis–Tourky, Thm. 1.36]`): if `E` is a majorizing (cofinal) real linear subspace of an
ordered real vector space `V`, then every positive linear functional `ζ : E →ₚ[ℝ] ℝ` extends to a
positive linear functional `ζ_ext : V →ₚ[ℝ] ℝ`. -/
theorem kantorovich_extension {V : Type*} [AddCommGroup V] [PartialOrder V]
    [IsOrderedAddMonoid V] [Module ℝ V] [PosSMulMono ℝ V] {E : Submodule ℝ V}
    (hmaj : ∀ u : V, ∃ e ∈ E, u ≤ e) (ζ : E →ₚ[ℝ] ℝ) :
    ∃ ζ_ext : V →ₚ[ℝ] ℝ, ∀ (x : V) (hx : x ∈ E), ζ_ext x = ζ ⟨x, hx⟩ := by
  let s : PointedCone ℝ V := PointedCone.positive ℝ V
  let f : V →ₗ.[ℝ] ℝ := ⟨E, ζ.toLinearMap⟩
  have hnonneg : ∀ x : f.domain, (x : V) ∈ s → 0 ≤ f x := fun x hx ↦
    ζ.map_nonneg (show (0 : E) ≤ x from hx)
  have hdense : ∀ y : V, ∃ x : f.domain, (x : V) + y ∈ s := by
    intro y
    obtain ⟨e, heE, hye⟩ := hmaj (-y)
    refine ⟨⟨e, heE⟩, ?_⟩
    have h : 0 ≤ e - -y := sub_nonneg.mpr hye
    change 0 ≤ e + y
    rwa [sub_neg_eq_add] at h
  obtain ⟨g, hg_ext, hg_nonneg⟩ := riesz_extension s f hnonneg hdense
  refine ⟨PositiveLinearMap.mk₀ g fun x hx ↦ hg_nonneg x hx, fun x hx ↦ ?_⟩
  exact hg_ext ⟨x, hx⟩

/-- Specialization of Kantorovich's theorem to `orderIdeal A`: for `A ⊆ V⁺`, every positive linear
functional on `Submodule.span ℝ A` extends to a positive linear functional on `orderIdeal A`. -/
theorem exists_positiveLinearMap_extension_orderIdeal {V : Type*} [AddCommGroup V]
    [PartialOrder V] [IsOrderedAddMonoid V] [Module ℝ V] [PosSMulMono ℝ V] {A : Set V}
    (hA : ∀ a ∈ A, 0 ≤ a) (ζ : Submodule.span ℝ A →ₚ[ℝ] ℝ) :
    ∃ ζ_ext : orderIdeal A →ₚ[ℝ] ℝ,
      ∀ (x : V) (hx : x ∈ Submodule.span ℝ A),
        ζ_ext ⟨x, Submodule.span_le.mpr (subset_orderIdeal A) hx⟩ = ζ ⟨x, hx⟩ := by
  let : PosSMulMono ℝ (orderIdeal A) :=
    PosSMulMono.lift (Subtype.val : orderIdeal A → V) (fun {_ _} ↦ Iff.rfl) fun _ _ ↦ rfl
  let E : Submodule ℝ (orderIdeal A) := (Submodule.span ℝ A).comap (orderIdeal A).subtype
  have hmaj : ∀ u : orderIdeal A, ∃ e ∈ E, u ≤ e := by
    intro u
    obtain ⟨e₀, he₀_span, hue₀⟩ := exists_mem_span_le_of_mem_orderIdeal hA u.2
    refine ⟨⟨e₀, Submodule.span_le.mpr (subset_orderIdeal A) he₀_span⟩, he₀_span, hue₀⟩
  let ι : E →ₗ[ℝ] Submodule.span ℝ A :=
    { toFun := fun x ↦ ⟨((x : orderIdeal A) : V), x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ζ_E : E →ₚ[ℝ] ℝ :=
    { toLinearMap := ζ.toLinearMap.comp ι
      monotone' := fun a b h ↦ ζ.monotone' (show ι a ≤ ι b from h) }
  obtain ⟨ζ_ext, hζ_ext⟩ := kantorovich_extension hmaj ζ_E
  refine ⟨ζ_ext, fun x hx ↦ ?_⟩
  exact hζ_ext ⟨x, Submodule.span_le.mpr (subset_orderIdeal A) hx⟩ hx

end Papers.arxiv_2512_10646
