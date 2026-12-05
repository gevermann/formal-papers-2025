module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoffer Tarmet, "The Optimal Ratio of a
   Generalized Chaos Game in Regular Polytopes", arXiv:2505.18669,
   https://arxiv.org/abs/2505.18669. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18669.OptimalRatio

/-!
# Shared Flag-Transitivity and Supporting-Hyperplane Helpers for Infinite Polytope Families

Shared proof helpers for proving flag transitivity (`Convex.IsRegularPolytope`), supporting
functional face membership, and segment `vectorSpan` identities across the infinite polytope
family modules.

## Main declarations

- `isRegularPolytope_of_gradedFlag_transitive`: graded-flag orbit criterion for
  `Convex.IsRegularPolytope`.
- `isFace_linearFunctional_eq_iff_subset`: face characterization via a supporting continuous linear
  functional.
- `ifVectorSpan_segment_eq_span_singleton`: `vectorSpan ℝ (segment ℝ u v) = ℝ ∙ (v - u)`.

## Source correspondence

Internal supporting lemmas for Section 5 (Tables 1–4) of `main.tex`.
-/

public section

open Set

namespace Papers.arxiv_2505_18669

/-- If a full-dimensional convex polytope `P` has an affine-isometry symmetry group acting
transitively from a base graded flag `F₀` onto every graded flag `F`, then `P` is a regular
polytope (`Convex.IsRegularPolytope P`). -/
theorem isRegularPolytope_of_gradedFlag_transitive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : Convex.IsPolytope P) (hfull : Convex.IsFullDimensional P)
    {d : ℕ} (hd : Module.finrank ℝ E = d) {F₀ : Fin (d + 1) → Set E}
    (htrans : ∀ F : Fin (d + 1) → Set E, Convex.IsGradedFlag P F →
      ∃ g : E ≃ᵃⁱ[ℝ] E, g '' P = P ∧ ∀ k, g '' F₀ k = F k) :
    Convex.IsRegularPolytope P := by
  refine ⟨hP, hfull.nonempty, fun C₁ C₂ hC₁ hC₂ ↦ ?_⟩
  let e := Convex.flagEquivGradedFlagOfFinrank hP hfull hd
  let F₁ := e ⟨C₁, hC₁⟩; let F₂ := e ⟨C₂, hC₂⟩
  obtain ⟨g₁, hg₁P, hg₁F⟩ := htrans F₁.1 F₁.2
  obtain ⟨g₂, hg₂P, hg₂F⟩ := htrans F₂.1 F₂.2
  have hC₁eq : C₁ = insert ∅ (Set.range F₁.1) := by
    have h := congrArg Subtype.val (e.symm_apply_apply ⟨C₁, hC₁⟩)
    rw [Convex.flagEquivGradedFlagOfFinrank_symm_apply] at h; exact h.symm
  have hC₂eq : C₂ = insert ∅ (Set.range F₂.1) := by
    have h := congrArg Subtype.val (e.symm_apply_apply ⟨C₂, hC₂⟩)
    rw [Convex.flagEquivGradedFlagOfFinrank_symm_apply] at h; exact h.symm
  refine ⟨g₁.symm.trans g₂, ?_, ?_⟩
  · rw [AffineIsometryEquiv.coe_trans, Set.image_comp,
      show g₁.symm '' P = P by nth_rw 1 [← hg₁P]; ext; simp, hg₂P]
  · rw [hC₁eq, hC₂eq]; ext Q; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro ⟨R, rfl | ⟨k, rfl⟩, rfl⟩
      · left; simp
      · right; refine ⟨k, ?_⟩
        rw [AffineIsometryEquiv.coe_trans, Set.image_comp, ← hg₁F k,
          show g₁.symm '' (g₁ '' F₀ k) = F₀ k by ext; simp, hg₂F k]
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨∅, Or.inl rfl, by simp⟩
      · refine ⟨F₁.1 k, Or.inr ⟨k, rfl⟩, ?_⟩
        rw [AffineIsometryEquiv.coe_trans, Set.image_comp, ← hg₁F k,
          show g₁.symm '' (g₁ '' F₀ k) = F₀ k by ext; simp, hg₂F k]

/-- If `f : StrongDual ℝ E` satisfies `f x ≤ M` on `P` and cuts out `F ⊆ P` as `{x ∈ P | f x = M}`,
then `F` is a face of `P`. -/
theorem isFace_linearFunctional_eq_iff_subset {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P F : Set E}
    (f : StrongDual ℝ E) {M : ℝ} (hP_le : ∀ x ∈ P, f x ≤ M)
    (hF_iff : ∀ x ∈ P, x ∈ F ↔ f x = M) (hF_sub : F ⊆ P) :
    Convex.IsFace P F := by
  intro ⟨x₀, hx₀F⟩
  have hx₀M : f x₀ = M := (hF_iff x₀ (hF_sub hx₀F)).mp hx₀F
  refine ⟨f, Subset.antisymm ?_ ?_⟩
  · exact fun x hxF ↦ ⟨hF_sub hxF, fun y hyP ↦
      (hP_le y hyP).trans_eq ((hF_iff x (hF_sub hxF)).mp hxF).symm⟩
  · exact fun x ⟨hxP, hmax⟩ ↦
      (hF_iff x hxP).mpr (le_antisymm (hP_le x hxP) (hx₀M ▸ hmax x₀ (hF_sub hx₀F)))

/-- The vector span of a closed segment `segment ℝ u v` equals `ℝ ∙ (v - u)`. -/
theorem ifVectorSpan_segment_eq_span_singleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u v : E} : vectorSpan ℝ (segment ℝ u v) = ℝ ∙ (v - u) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (singleton_subset_iff.mpr
    (vsub_mem_vectorSpan ℝ (right_mem_segment ℝ u v) (left_mem_segment ℝ u v))))
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨x, ⟨a₁, b₁, -, -, hab₁, rfl⟩, y, ⟨a₂, b₂, -, -, hab₂, rfl⟩, rfl⟩
  have hdiff : (a₁ • u + b₁ • v) -ᵥ (a₂ • u + b₂ • v) = (b₁ - b₂) • (v - u) := by
    rw [vsub_eq_sub, show a₁ = 1 - b₁ by linarith, show a₂ = 1 - b₂ by linarith]; module
  change (a₁ • u + b₁ • v) -ᵥ (a₂ • u + b₂ • v) ∈ ℝ ∙ (v - u)
  rw [hdiff]; exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))

end Papers.arxiv_2505_18669
