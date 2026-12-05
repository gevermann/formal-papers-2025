module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Tent, "On universal-homogeneous
   hyperbolic graphs and spaces and their isometry groups", arXiv:2502.14813,
   https://arxiv.org/abs/2502.14813, DOI: https://doi.org/10.1112/blms.70307. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14813.CanonicalAmalgam
public import Papers.arxiv_2502_14813.MarkedFraisseLimit

/-!
# Marked Canonical Amalgams and Finite-Distinguished Intersections

Equips `CanonicalAmalgam` with the countable intersection-closed family of $\delta$-closed
subsets whose nonempty factor traces pull back to distinguished subsets, constructs canonical left
and right marked embeddings, and proves $\delta$-hyperbolicity, distinguished singletons and
unions, left/right embedding countability, and nonempty intersections for finite distinguished
families (`sInter_mem_of_finite_distinguished`) for Katrin Tent (`arXiv:2502.14813`).

## Main declarations

- `isDeltaClosed_image_of_isometry`, `isDeltaClosed_of_image_isometry`
- `canonicalAmalgamBridge`, `canonicalAmalgamDistinguished`, `canonicalAmalgamMarked`,
  `canonicalAmalgamMarkedInl`, `canonicalAmalgamMarkedInr`,
  `canonicalAmalgamMarked_inl_comp_eq_inr_comp`
- `canonicalAmalgamMarked_all_deltaClosed`, `univ_mem_canonicalAmalgamMarked`,
  `isDeltaHyperbolic_canonicalAmalgamMarked`,
  `canonicalAmalgamMarked_has_singleton_distinguished`,
  `isDeltaClosed_union_mem_distinguished`
- `countable_emb_canonicalAmalgamMarked_restrict_left`,
  `countable_emb_canonicalAmalgamMarked_left`, `countable_emb_canonicalAmalgamMarked_right`,
  `sInter_mem_of_finite_distinguished`

## Source correspondence

- `hyperbolicUrysohn.tex`: support infrastructure for
  `\label{thm:amalgamation works}`, and
  `\label{cor: marked closure}`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Metric Set

namespace Papers.arxiv_2502_14813

universe u

section MarkedCanonicalAmalgam

/-- Pushing forward a $\delta$-closed set along an isometric embedding with $\delta$-closed range
gives a $\delta$-closed set. -/
theorem isDeltaClosed_image_of_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {δ : ℝ} {f : X → Y} (hf : Isometry f) (hrange : IsDeltaClosed δ (Set.range f))
    {S : Set X} (hS : IsDeltaClosed δ S) : IsDeltaClosed δ (f '' S) := by
  let e : X ≃ᵢ Set.range f := hf.isometryEquivOnRange
  have himg : ((↑) : Set.range f → Y) '' (e '' S) = f '' S := by
    ext y; exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩,
      by rintro ⟨x, hx, rfl⟩; exact ⟨⟨f x, ⟨x, rfl⟩⟩, ⟨x, hx, rfl⟩, rfl⟩⟩
  have hpre : ((↑) : Set.range f → Y) ⁻¹' (f '' S) = e '' S := by
    rw [← himg, Set.preimage_image_eq _ Subtype.val_injective]
  exact (hpre ▸ hS.image_isometryEquiv e).trans (Set.image_subset_range f S) hrange

/-- Pulling back $\delta$-closedness along an isometric embedding. -/
theorem isDeltaClosed_of_image_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {δ : ℝ} {f : X → Y} (hf : Isometry f) {S : Set X}
    (himg : IsDeltaClosed δ (f '' S)) : IsDeltaClosed δ S := by
  let e : X ≃ᵢ Set.range f := hf.isometryEquivOnRange
  have hEq : ((↑) : Set.range f → Y) '' (e '' S) = f '' S := by
    ext y; exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩,
      by rintro ⟨x, hx, rfl⟩; exact ⟨⟨f x, ⟨x, rfl⟩⟩, ⟨x, hx, rfl⟩, rfl⟩⟩
  have hpre : ((↑) : Set.range f → Y) ⁻¹' (f '' S) = e '' S := by
    rw [← hEq, Set.preimage_image_eq _ Subtype.val_injective]
  exact (isDeltaClosed_image_isometryEquiv_iff e).mp
    (hpre ▸ himg.of_subset (Set.image_subset_range f S))

/-- Isometric equivalence `Set.range i₁ ≃ᵢ Set.range i₂` induced by `i₁ : A → B₁` and
`i₂ : A → B₂`. -/
noncomputable def canonicalAmalgamBridge {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) :
    Set.range i₁ ≃ᵢ Set.range i₂ :=
  (i₁.toIsoRestrict.symm.trans i₂.toIsoRestrict).toIsometryEquiv

lemma canonicalAmalgamBridge_def {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) :
    canonicalAmalgamBridge i₁ i₂ =
      (i₁.toIsoRestrict.symm.trans i₂.toIsoRestrict).toIsometryEquiv := rfl

@[simp]
lemma canonicalAmalgamBridge_apply_mem {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) (a : A) :
    canonicalAmalgamBridge i₁ i₂ ⟨i₁ a, ⟨a, rfl⟩⟩ = ⟨i₂ a, ⟨a, rfl⟩⟩ := by
  change i₂.toIsoRestrict (i₁.toIsoRestrict.symm (i₁.toIsoRestrict a)) = i₂.toIsoRestrict a
  rw [i₁.toIsoRestrict.symm_apply_apply]

@[simp]
lemma canonicalAmalgamBridge_symm_apply_mem {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) (a : A) :
    (canonicalAmalgamBridge i₁ i₂).symm ⟨i₂ a, ⟨a, rfl⟩⟩ = ⟨i₁ a, ⟨a, rfl⟩⟩ :=
  (canonicalAmalgamBridge i₁ i₂).injective (by simp)

private lemma preimage_eq_of_opt_trace {X Y : Type*} (f : X → Y) {A B : Set Y}
    (h : (@dite _ (A ∩ Set.range f).Nonempty (Classical.propDecidable _)
        (fun _ ↦ some (f ⁻¹' A)) (fun _ ↦ none) : Option (Set X)) =
      @dite _ (B ∩ Set.range f).Nonempty (Classical.propDecidable _)
        (fun _ ↦ some (f ⁻¹' B)) (fun _ ↦ none)) :
    f ⁻¹' A = f ⁻¹' B := by
  classical
  by_cases hA : (A ∩ Set.range f).Nonempty <;> by_cases hB : (B ∩ Set.range f).Nonempty
  · rw [dite_eq_left hA, dite_eq_left hB] at h; exact Option.some.inj h
  · rw [dite_eq_left hA, dite_eq_right hB] at h; cases h
  · rw [dite_eq_right hA, dite_eq_left hB] at h; cases h
  · ext x; exact ⟨fun hx ↦ False.elim (hA ⟨f x, hx, x, rfl⟩),
      fun hx ↦ False.elim (hB ⟨f x, hx, x, rfl⟩)⟩

/-- Distinguished subset family of `canonicalAmalgamMarked`. -/
noncomputable def canonicalAmalgamDistinguished {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) (δ : ℝ)
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂)) :
    Set (Set (CanonicalAmalgam hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂))) :=
  let inl : B₁ → CanonicalAmalgam hA₁.isGated hA₂.isGated
      (canonicalAmalgamBridge i₁ i₂) := CanonicalAmalgam.inl
  let inr := CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)
  {X | IsDeltaClosed δ X ∧
    ((X ∩ Set.range inl).Nonempty → inl ⁻¹' X ∈ B₁.distinguished) ∧
    ((X ∩ Set.range inr).Nonempty → inr ⁻¹' X ∈ B₂.distinguished)}

/-- Canonical `MarkedMetricSpace` on `CanonicalAmalgam` along marked embeddings
`i₁ : A → B₁` and `i₂ : A → B₂` with $\delta$-closed ranges. -/
noncomputable def canonicalAmalgamMarked {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂)) : MarkedMetricSpace.{u} where
  carrier := CanonicalAmalgam hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)
  metricSpace := inferInstance
  distinguished := canonicalAmalgamDistinguished i₁ i₂ δ hA₁ hA₂
  countable_distinguished := by
    classical
    let e := canonicalAmalgamBridge i₁ i₂
    let inl : B₁ → CanonicalAmalgam hA₁.isGated hA₂.isGated e := CanonicalAmalgam.inl
    let inr : B₂ → CanonicalAmalgam hA₁.isGated hA₂.isGated e :=
      CanonicalAmalgam.inr hA₁.isGated hA₂.isGated e
    have _ : Countable B₁.distinguished := Set.countable_coe_iff.mpr B₁.countable_distinguished
    have _ : Countable B₂.distinguished := Set.countable_coe_iff.mpr B₂.countable_distinguished
    let trace₁ : Set (CanonicalAmalgam hA₁.isGated hA₂.isGated e) → Option (Set B₁) :=
      fun X ↦ if (X ∩ Set.range inl).Nonempty then some (inl ⁻¹' X) else none
    let trace₂ : Set (CanonicalAmalgam hA₁.isGated hA₂.isGated e) → Option (Set B₂) :=
      fun X ↦ if (X ∩ Set.range inr).Nonempty then some (inr ⁻¹' X) else none
    let enc : canonicalAmalgamDistinguished i₁ i₂ δ hA₁ hA₂ →
        Option B₁.distinguished × Option B₂.distinguished := fun X ↦
      (if h₁ : (X.1 ∩ Set.range inl).Nonempty then some ⟨inl ⁻¹' X.1, X.2.2.1 h₁⟩ else none,
       if h₂ : (X.1 ∩ Set.range inr).Nonempty then some ⟨inr ⁻¹' X.1, X.2.2.2 h₂⟩ else none)
    have hmap₁ : ∀ X : canonicalAmalgamDistinguished i₁ i₂ δ hA₁ hA₂,
        Option.map Subtype.val (enc X).1 = trace₁ X.1 := fun X ↦ by
      by_cases h₁ : (X.1 ∩ Set.range inl).Nonempty <;> simp [enc, trace₁, h₁]
    have hmap₂ : ∀ X : canonicalAmalgamDistinguished i₁ i₂ δ hA₁ hA₂,
        Option.map Subtype.val (enc X).2 = trace₂ X.1 := fun X ↦ by
      by_cases h₂ : (X.1 ∩ Set.range inr).Nonempty <;> simp [enc, trace₂, h₂]
    have henc_inj : Injective enc := fun X Y hXY ↦ by
      have hpre₁ := preimage_eq_of_opt_trace inl
        ((hmap₁ X).symm.trans ((congrArg (Option.map Subtype.val ∘ Prod.fst) hXY).trans (hmap₁ Y)))
      have hpre₂ := preimage_eq_of_opt_trace inr
        ((hmap₂ X).symm.trans ((congrArg (Option.map Subtype.val ∘ Prod.snd) hXY).trans (hmap₂ Y)))
      apply Subtype.ext; ext z; cases z with
      | inl x => exact Set.ext_iff.mp hpre₁ x
      | inrRest y =>
        rw [← CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated e y.2]
        exact Set.ext_iff.mp hpre₂ y.1
    exact Set.countable_coe_iff.mp henc_inj.countable
  inter_mem := by
    rintro X Y ⟨hX_dc, hX₁, hX₂⟩ ⟨hY_dc, hY₁, hY₂⟩ hne
    refine ⟨hX_dc.inter hY_dc hne, ?_, ?_⟩
    · rintro ⟨_, ⟨hxX, hxY⟩, x, rfl⟩
      exact B₁.inter_mem (hX₁ ⟨_, hxX, x, rfl⟩) (hY₁ ⟨_, hxY, x, rfl⟩) ⟨x, hxX, hxY⟩
    · rintro ⟨_, ⟨hyX, hyY⟩, y, rfl⟩
      exact B₂.inter_mem (hX₂ ⟨_, hyX, y, rfl⟩) (hY₂ ⟨_, hyY, y, rfl⟩) ⟨y, hyX, hyY⟩

private lemma canonicalAmalgamMarked_carrier_eq {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂)) :
    (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂).carrier =
      CanonicalAmalgam hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂) := rfl

/-- Every distinguished subset of `canonicalAmalgamMarked i₁ i₂ hA₁ hA₂` is $\delta$-closed. -/
theorem canonicalAmalgamMarked_all_deltaClosed {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂)) :
    ∀ X ∈ (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂).distinguished,
      IsDeltaClosed (X := canonicalAmalgamMarked i₁ i₂ hA₁ hA₂) δ X :=
  fun _ hX ↦ hX.1

/-- `Set.univ` is distinguished in `canonicalAmalgamMarked` when distinguished in `B₁`, `B₂`. -/
theorem univ_mem_canonicalAmalgamMarked {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂))
    (hB₁ : Set.univ ∈ B₁.distinguished) (hB₂ : Set.univ ∈ B₂.distinguished) :
    Set.univ ∈ (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂).distinguished :=
  ⟨isDeltaClosed_univ δ, fun _ ↦ hB₁, fun _ ↦ hB₂⟩

/-- If $B_1$ and $B_2$ are Gromov $\delta$-hyperbolic, then so is `canonicalAmalgamMarked`. -/
theorem isDeltaHyperbolic_canonicalAmalgamMarked {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂))
    (hB₁ : Metric.IsDeltaHyperbolic B₁ δ) (hB₂ : Metric.IsDeltaHyperbolic B₂ δ) :
    Metric.IsDeltaHyperbolic (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂) δ :=
  isDeltaHyperbolic_canonicalAmalgam hB₁ hB₂ hA₁ hA₂

private lemma inl_apply_eq_inr_apply {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂)) (a : A) :
    (CanonicalAmalgam.inl (i₁ a) : CanonicalAmalgam hA₁.isGated hA₂.isGated
      (canonicalAmalgamBridge i₁ i₂)) =
      CanonicalAmalgam.inr hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂) (i₂ a) := by
  have h := CanonicalAmalgam.inl_eq_inr hA₁.isGated hA₂.isGated
    (canonicalAmalgamBridge i₁ i₂) ⟨i₁ a, ⟨a, rfl⟩⟩
  rwa [congrArg Subtype.val (canonicalAmalgamBridge_apply_mem i₁ i₂ a)] at h

private lemma inr_preimage_inl_image {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂)) (S : Set B₁) :
    CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂) ⁻¹'
      ((CanonicalAmalgam.inl : B₁ → CanonicalAmalgam hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂)) '' S) = i₂ '' (i₁ ⁻¹' S) := by
  ext y; simp only [Set.mem_preimage, Set.mem_image]; constructor
  · rintro ⟨x, hx, hEq⟩
    by_cases hy : y ∈ Set.range i₂
    · rcases hy with ⟨a, rfl⟩
      rw [← inl_apply_eq_inr_apply i₁ i₂ hA₁ hA₂ a] at hEq
      have hx' := CanonicalAmalgam.inl_injective hA₁.isGated hA₂.isGated _ hEq
      exact ⟨a, hx' ▸ hx, rfl⟩
    · rw [CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated _ hy] at hEq; cases hEq
  · rintro ⟨a, ha, rfl⟩; exact ⟨i₁ a, ha, inl_apply_eq_inr_apply i₁ i₂ hA₁ hA₂ a⟩

private lemma inl_preimage_inr_image {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂)) (T : Set B₂) :
    (CanonicalAmalgam.inl : B₁ → CanonicalAmalgam hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂)) ⁻¹'
      (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂) '' T) = i₁ '' (i₂ ⁻¹' T) := by
  ext x; simp only [Set.mem_preimage, Set.mem_image]; constructor
  · rintro ⟨y, hy, hEq⟩
    by_cases hyA : y ∈ Set.range i₂
    · rcases hyA with ⟨a, rfl⟩
      rw [← inl_apply_eq_inr_apply i₁ i₂ hA₁ hA₂ a] at hEq
      exact ⟨a, hy, CanonicalAmalgam.inl_injective hA₁.isGated hA₂.isGated _ hEq⟩
    · rw [CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated _ hyA] at hEq; cases hEq
  · rintro ⟨a, ha, rfl⟩; exact ⟨i₂ a, ha, (inl_apply_eq_inr_apply i₁ i₂ hA₁ hA₂ a).symm⟩

private lemma cross_mem_distinguished_right {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂)) {S : Set B₁} (hS : S ∈ B₁.distinguished)
    (hne : (((CanonicalAmalgam.inl : B₁ → CanonicalAmalgam hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂)) '' S) ∩
      Set.range (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂))).Nonempty) :
    CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂) ⁻¹'
      ((CanonicalAmalgam.inl : B₁ → CanonicalAmalgam hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂)) '' S) ∈ B₂.distinguished := by
  rw [inr_preimage_inl_image i₁ i₂ hA₁ hA₂ S]
  obtain ⟨z, hzS, y, hyEq⟩ := hne
  have hy : y ∈ i₂ '' (i₁ ⁻¹' S) := by
    rw [← inr_preimage_inl_image i₁ i₂ hA₁ hA₂ S, Set.mem_preimage, hyEq]
    exact hzS
  obtain ⟨a, ha, -⟩ := hy
  have hInter := B₁.inter_mem hS i₁.range_mem_distinguished ⟨i₁ a, ha, a, rfl⟩
  have hImg : i₁ '' (i₁ ⁻¹' S) = S ∩ Set.range i₁ := by
    rw [Set.image_preimage_eq_range_inter, Set.inter_comm]
  exact (i₂.image_mem_distinguished_iff _).mpr
    ((i₁.image_mem_distinguished_iff _).mp (hImg.symm ▸ hInter))

private lemma cross_mem_distinguished_left {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂)) {T : Set B₂} (hT : T ∈ B₂.distinguished)
    (hne : ((CanonicalAmalgam.inr hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂) '' T) ∩
      Set.range (CanonicalAmalgam.inl : B₁ → CanonicalAmalgam hA₁.isGated
        hA₂.isGated (canonicalAmalgamBridge i₁ i₂))).Nonempty) :
    (CanonicalAmalgam.inl : B₁ → CanonicalAmalgam hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂)) ⁻¹'
      (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂) '' T) ∈ B₁.distinguished := by
  rw [inl_preimage_inr_image i₁ i₂ hA₁ hA₂ T]
  obtain ⟨z, hzT, x, hxEq⟩ := hne
  have hx : x ∈ i₁ '' (i₂ ⁻¹' T) := by
    rw [← inl_preimage_inr_image i₁ i₂ hA₁ hA₂ T, Set.mem_preimage, hxEq]
    exact hzT
  obtain ⟨a, ha, -⟩ := hx
  have hInter := B₂.inter_mem hT i₂.range_mem_distinguished ⟨i₂ a, ha, a, rfl⟩
  have hImg : i₂ '' (i₂ ⁻¹' T) = T ∩ Set.range i₂ := by
    rw [Set.image_preimage_eq_range_inter, Set.inter_comm]
  exact (i₁.image_mem_distinguished_iff _).mpr
    ((i₂.image_mem_distinguished_iff _).mp (hImg.symm ▸ hInter))

/-- Canonical left marked metric embedding $B_1 \to B_1 \otimes_A B_2$. -/
noncomputable def canonicalAmalgamMarkedInl {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂))
    (hB₁_univ : Set.univ ∈ B₁.distinguished)
    (hB₁_dc : ∀ S ∈ B₁.distinguished, IsDeltaClosed δ S) :
    MarkedMetricEmb B₁ (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂) where
  toFun := (CanonicalAmalgam.inl : B₁ → CanonicalAmalgam hA₁.isGated hA₂.isGated
    (canonicalAmalgamBridge i₁ i₂))
  isometry' :=
    CanonicalAmalgam.isometry_inl hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)
  range_mem := by
    let inl : B₁ → CanonicalAmalgam hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂) := CanonicalAmalgam.inl
    let inr := CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)
    have hpre : inl ⁻¹' Set.range inl = Set.univ := Set.preimage_range (f := inl)
    exact ⟨CanonicalAmalgam.isDeltaClosed_range_inl hA₁.isGated hA₂.isGated _ hA₂,
      fun _ ↦ hpre ▸ hB₁_univ,
      fun hne ↦ by
        let ⟨z, hzL, hzR⟩ := hne
        have hne' : ((inl '' Set.univ) ∩ Set.range inr).Nonempty :=
          ⟨z, Set.image_univ.symm ▸ hzL, hzR⟩
        have hEq : inr ⁻¹' Set.range inl = inr ⁻¹' (inl '' Set.univ) := by rw [Set.image_univ]
        change inr ⁻¹' Set.range inl ∈ B₂.distinguished
        rw [hEq]
        exact cross_mem_distinguished_right i₁ i₂ hA₁ hA₂ hB₁_univ hne'⟩
  image_mem_iff S := by
    let inl : B₁ → CanonicalAmalgam hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂) := CanonicalAmalgam.inl
    have hinj := CanonicalAmalgam.inl_injective hA₁.isGated hA₂.isGated
      (canonicalAmalgamBridge i₁ i₂)
    refine ⟨?_, ?_⟩
    · rintro ⟨hS_dc, h₁, -⟩
      have hne : (inl '' S ∩ Set.range inl).Nonempty :=
        hS_dc.nonempty.mono (Set.subset_inter Subset.rfl (Set.image_subset_range inl S))
      have hpre := h₁ hne
      change inl ⁻¹' (inl '' S) ∈ B₁.distinguished at hpre
      rwa [Set.preimage_image_eq S hinj] at hpre
    · intro hS
      refine ⟨isDeltaClosed_image_of_isometry
          (CanonicalAmalgam.isometry_inl hA₁.isGated hA₂.isGated _)
          (CanonicalAmalgam.isDeltaClosed_range_inl hA₁.isGated hA₂.isGated _ hA₂)
          (hB₁_dc S hS),
        fun _ ↦ ?_,
        fun hne ↦ cross_mem_distinguished_right i₁ i₂ hA₁ hA₂ hS hne⟩
      change inl ⁻¹' (inl '' S) ∈ B₁.distinguished
      rwa [Set.preimage_image_eq S hinj]

@[simp, grind =]
lemma canonicalAmalgamMarkedInl_apply {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂))
    (hB₁_univ : Set.univ ∈ B₁.distinguished)
    (hB₁_dc : ∀ S ∈ B₁.distinguished, IsDeltaClosed δ S) (x : B₁) :
    canonicalAmalgamMarkedInl i₁ i₂ hA₁ hA₂ hB₁_univ hB₁_dc x =
      (CanonicalAmalgam.inl x : CanonicalAmalgam hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂)) := rfl

/-- Canonical right marked metric embedding $B_2 \to B_1 \otimes_A B_2$. -/
noncomputable def canonicalAmalgamMarkedInr {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂))
    (hB₂_univ : Set.univ ∈ B₂.distinguished)
    (hB₂_dc : ∀ T ∈ B₂.distinguished, IsDeltaClosed δ T) :
    MarkedMetricEmb B₂ (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂) where
  toFun := CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)
  isometry' :=
    CanonicalAmalgam.isometry_inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)
  range_mem := by
    let inl : B₁ → CanonicalAmalgam hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂) := CanonicalAmalgam.inl
    let inr := CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)
    have hpre : inr ⁻¹' Set.range inr = Set.univ := Set.preimage_range (f := inr)
    exact ⟨CanonicalAmalgam.isDeltaClosed_range_inr hA₁.isGated hA₂.isGated _ hA₁,
      fun hne ↦ by
        let ⟨z, hzR, hzL⟩ := hne
        have hne' : ((inr '' Set.univ) ∩ Set.range inl).Nonempty :=
          ⟨z, Set.image_univ.symm ▸ hzR, hzL⟩
        have hEq : inl ⁻¹' Set.range inr = inl ⁻¹' (inr '' Set.univ) := by rw [Set.image_univ]
        change inl ⁻¹' Set.range inr ∈ B₁.distinguished
        rw [hEq]
        exact cross_mem_distinguished_left i₁ i₂ hA₁ hA₂ hB₂_univ hne',
      fun _ ↦ hpre ▸ hB₂_univ⟩
  image_mem_iff T := by
    let inr := CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)
    have hinj := CanonicalAmalgam.inr_injective hA₁.isGated hA₂.isGated
      (canonicalAmalgamBridge i₁ i₂)
    refine ⟨?_, ?_⟩
    · rintro ⟨hT_dc, -, h₂⟩
      have hne : (inr '' T ∩ Set.range inr).Nonempty :=
        hT_dc.nonempty.mono (Set.subset_inter Subset.rfl (Set.image_subset_range inr T))
      have hpre := h₂ hne
      change inr ⁻¹' (inr '' T) ∈ B₂.distinguished at hpre
      rwa [Set.preimage_image_eq T hinj] at hpre
    · intro hT
      refine ⟨isDeltaClosed_image_of_isometry
          (CanonicalAmalgam.isometry_inr hA₁.isGated hA₂.isGated _)
          (CanonicalAmalgam.isDeltaClosed_range_inr hA₁.isGated hA₂.isGated _ hA₁)
          (hB₂_dc T hT),
        fun hne ↦ cross_mem_distinguished_left i₁ i₂ hA₁ hA₂ hT hne,
        fun _ ↦ ?_⟩
      change inr ⁻¹' (inr '' T) ∈ B₂.distinguished
      rwa [Set.preimage_image_eq T hinj]

@[simp, grind =]
lemma canonicalAmalgamMarkedInr_apply {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂))
    (hB₂_univ : Set.univ ∈ B₂.distinguished)
    (hB₂_dc : ∀ T ∈ B₂.distinguished, IsDeltaClosed δ T) (y : B₂) :
    canonicalAmalgamMarkedInr i₁ i₂ hA₁ hA₂ hB₂_univ hB₂_dc y =
      CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂) y := rfl

/-- The left and right marked embeddings into `canonicalAmalgamMarked` commute with `i₁`, `i₂`. -/
theorem canonicalAmalgamMarked_inl_comp_eq_inr_comp {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂))
    (hB₁_univ : Set.univ ∈ B₁.distinguished)
    (hB₁_dc : ∀ S ∈ B₁.distinguished, IsDeltaClosed δ S)
    (hB₂_univ : Set.univ ∈ B₂.distinguished)
    (hB₂_dc : ∀ T ∈ B₂.distinguished, IsDeltaClosed δ T) :
    (canonicalAmalgamMarkedInl i₁ i₂ hA₁ hA₂ hB₁_univ hB₁_dc).comp i₁ =
      (canonicalAmalgamMarkedInr i₁ i₂ hA₁ hA₂ hB₂_univ hB₂_dc).comp i₂ :=
  MarkedMetricEmb.ext fun a ↦ inl_apply_eq_inr_apply i₁ i₂ hA₁ hA₂ a

/-- If $\delta \ge 0$ and $B_1$ contains a distinguished singleton, then so does
`canonicalAmalgamMarked i₁ i₂ hA₁ hA₂`. -/
theorem canonicalAmalgamMarked_has_singleton_distinguished
    {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ} (hδ : 0 ≤ δ)
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂))
    (hsingle : ∃ x : B₁, ({x} : Set B₁) ∈ B₁.distinguished) :
    ∃ z : canonicalAmalgamMarked i₁ i₂ hA₁ hA₂,
      ({z} : Set (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂)) ∈
        (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂).distinguished := by
  obtain ⟨x, hx⟩ := hsingle
  let inl : B₁ → CanonicalAmalgam hA₁.isGated hA₂.isGated
      (canonicalAmalgamBridge i₁ i₂) := CanonicalAmalgam.inl
  let inr := CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)
  have hinj := CanonicalAmalgam.inl_injective hA₁.isGated hA₂.isGated
    (canonicalAmalgamBridge i₁ i₂)
  have hS : ({inl x} : Set (CanonicalAmalgam hA₁.isGated hA₂.isGated
      (canonicalAmalgamBridge i₁ i₂))) = inl '' {x} := Set.image_singleton.symm
  refine ⟨inl x, isDeltaClosed_singleton hδ (inl x), fun _ ↦ ?_, fun hne ↦ ?_⟩
  · change inl ⁻¹' ({inl x} : Set _) ∈ B₁.distinguished
    rw [hS, Set.preimage_image_eq _ hinj]
    exact hx
  · let ⟨z, hzL, hzR⟩ := hne
    have hne' : ((inl '' {x}) ∩ Set.range inr).Nonempty :=
      ⟨z, Set.image_singleton.symm ▸ hzL, hzR⟩
    have hEq : inr ⁻¹' ({inl x} : Set (CanonicalAmalgam hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂))) = inr ⁻¹' (inl '' {x}) := by rw [hS]
    change inr ⁻¹' ({inl x} : Set _) ∈ B₂.distinguished
    rw [hEq]
    exact cross_mem_distinguished_right i₁ i₂ hA₁ hA₂ hx hne'

/-- If $X_1 \in B_1.\mathrm{distinguished}$ contains $\mathrm{range}(i_1)$ and
$X_2 \in B_2.\mathrm{distinguished}$ contains $\mathrm{range}(i_2)$, with both $X_1, X_2$
$\delta$-closed, then $\mathrm{inl}(X_1) \cup \mathrm{inr}(X_2)$ is distinguished in
`canonicalAmalgamMarked i₁ i₂ hA₁ hA₂`. -/
theorem isDeltaClosed_union_mem_distinguished {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂))
    {X₁ : Set B₁} (hX₁ : X₁ ∈ B₁.distinguished) (hAX₁ : Set.range i₁ ⊆ X₁)
    (hX₁_dc : IsDeltaClosed δ X₁)
    {X₂ : Set B₂} (hX₂ : X₂ ∈ B₂.distinguished) (hAX₂ : Set.range i₂ ⊆ X₂)
    (hX₂_dc : IsDeltaClosed δ X₂) :
    ((CanonicalAmalgam.inl : B₁ → CanonicalAmalgam hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂)) '' X₁ ∪
      CanonicalAmalgam.inr hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂) '' X₂) ∈
      (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂).distinguished := by
  have hinj₁ := CanonicalAmalgam.inl_injective hA₁.isGated hA₂.isGated
    (canonicalAmalgamBridge i₁ i₂)
  have hinj₂ := CanonicalAmalgam.inr_injective hA₁.isGated hA₂.isGated
    (canonicalAmalgamBridge i₁ i₂)
  exact ⟨isDeltaClosed_union_in_canonicalAmalgam hAX₁ hX₁_dc hAX₂ hX₂_dc,
    fun _ ↦ by
      rw [Set.preimage_union, Set.preimage_image_eq X₁ hinj₁,
        inl_preimage_inr_image i₁ i₂ hA₁ hA₂ X₂,
        Set.union_eq_left.mpr ((Set.image_subset_range _ _).trans hAX₁)]
      exact hX₁,
    fun _ ↦ by
      rw [Set.preimage_union, Set.preimage_image_eq X₂ hinj₂,
        inr_preimage_inl_image i₁ i₂ hA₁ hA₂ X₁,
        Set.union_eq_right.mpr ((Set.image_subset_range _ _).trans hAX₂)]
      exact hX₂⟩

private noncomputable def factorMarkedEmb {M N P : MarkedMetricSpace.{u}}
    (f : MarkedMetricEmb M P) (k : MarkedMetricEmb N P)
    (hsub : Set.range f ⊆ Set.range k) : MarkedMetricEmb M N := by
  let g : M → N := fun m ↦ k.toIsoRestrict.symm ⟨f m, hsub ⟨m, rfl⟩⟩
  have hkg : ∀ m : M, k (g m) = f m := fun m ↦ k.apply_toIsoRestrict_symm ⟨f m, hsub ⟨m, rfl⟩⟩
  have hcomp : k ∘ g = f := funext hkg
  refine ⟨g, Isometry.of_dist_eq fun x y ↦ ?_, ?_, fun U ↦ ?_⟩
  · rw [← k.dist_eq, hkg, hkg, f.dist_eq]
  · rw [← k.image_mem_distinguished_iff, ← Set.range_comp, hcomp]
    exact f.range_mem_distinguished
  · rw [← k.image_mem_distinguished_iff, ← Set.image_comp, hcomp, f.image_mem_distinguished_iff]

private lemma factorMarkedEmb_comp {M N P : MarkedMetricSpace.{u}}
    (f : MarkedMetricEmb M P) (k : MarkedMetricEmb N P)
    (hsub : Set.range f ⊆ Set.range k) (m : M) :
    k (factorMarkedEmb f k hsub m) = f m :=
  k.apply_toIsoRestrict_symm ⟨f m, hsub ⟨m, rfl⟩⟩

private lemma canonicalAmalgam_mem_union {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂))
    (z : canonicalAmalgamMarked i₁ i₂ hA₁ hA₂) :
    (∃ x : B₁, (CanonicalAmalgam.inl x : CanonicalAmalgam hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂)) = z) ∨
      (∃ y : B₂, CanonicalAmalgam.inr hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂) y = z) :=
  (Set.mem_union _ _ _).mp
    (CanonicalAmalgam.range_inl_union_range_inr
      hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂) ▸ Set.mem_univ z)

/-- Left countability of marked embeddings out of a distinguished restriction of
`canonicalAmalgamMarked`. -/
theorem countable_emb_canonicalAmalgamMarked_restrict_left
    {A B₁ B₂ Y : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂))
    (hB₁_univ : Set.univ ∈ B₁.distinguished)
    (hB₁_dc : ∀ S ∈ B₁.distinguished, IsDeltaClosed δ S)
    (hB₂_univ : Set.univ ∈ B₂.distinguished)
    (hB₂_dc : ∀ T ∈ B₂.distinguished, IsDeltaClosed δ T)
    (S : Set (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂))
    (hS : S ∈ (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂).distinguished)
    (hcnt₁ : ∀ (S₁ : Set B₁) (hS₁ : S₁ ∈ B₁.distinguished),
      Countable (MarkedMetricEmb (B₁.restrict S₁ hS₁) Y))
    (hcnt₂ : ∀ (S₂ : Set B₂) (hS₂ : S₂ ∈ B₂.distinguished),
      Countable (MarkedMetricEmb (B₂.restrict S₂ hS₂) Y)) :
    Countable (MarkedMetricEmb
      ((canonicalAmalgamMarked i₁ i₂ hA₁ hA₂).restrict S hS) Y) := by
  let D := canonicalAmalgamMarked i₁ i₂ hA₁ hA₂
  let k₁ := canonicalAmalgamMarkedInl i₁ i₂ hA₁ hA₂ hB₁_univ hB₁_dc
  let k₂ := canonicalAmalgamMarkedInr i₁ i₂ hA₁ hA₂ hB₂_univ hB₂_dc
  have hS' : IsDeltaClosed (X := D) δ S ∧
      ((S ∩ Set.range k₁).Nonempty → k₁ ⁻¹' S ∈ B₁.distinguished) ∧
      ((S ∩ Set.range k₂).Nonempty → k₂ ⁻¹' S ∈ B₂.distinguished) := hS
  have hsub₁ : ∀ (h₁ : (S ∩ Set.range k₁).Nonempty),
      Set.range (k₁.comp (B₁.restrictEmb (k₁ ⁻¹' S) (hS'.2.1 h₁))) ⊆
        Set.range (D.restrictEmb S hS) := by
    rintro _ _ ⟨x, rfl⟩; exact ⟨⟨k₁ x.1, x.2⟩, rfl⟩
  have hsub₂ : ∀ (h₂ : (S ∩ Set.range k₂).Nonempty),
      Set.range (k₂.comp (B₂.restrictEmb (k₂ ⁻¹' S) (hS'.2.2 h₂))) ⊆
        Set.range (D.restrictEmb S hS) := by
    rintro _ _ ⟨y, rfl⟩; exact ⟨⟨k₂ y.1, y.2⟩, rfl⟩
  by_cases h₁ : (S ∩ Set.range k₁).Nonempty <;> by_cases h₂ : (S ∩ Set.range k₂).Nonempty
  · have _ := hcnt₁ (k₁ ⁻¹' S) (hS'.2.1 h₁); have _ := hcnt₂ (k₂ ⁻¹' S) (hS'.2.2 h₂)
    let j₁ := factorMarkedEmb (k₁.comp (B₁.restrictEmb (k₁ ⁻¹' S) (hS'.2.1 h₁)))
      (D.restrictEmb S hS) (hsub₁ h₁)
    let j₂ := factorMarkedEmb (k₂.comp (B₂.restrictEmb (k₂ ⁻¹' S) (hS'.2.2 h₂)))
      (D.restrictEmb S hS) (hsub₂ h₂)
    have hinj : Injective (fun f : MarkedMetricEmb (D.restrict S hS) Y ↦
        (f.comp j₁, f.comp j₂)) := fun f g hfg ↦ by
      ext ⟨z, hz⟩
      rcases canonicalAmalgam_mem_union i₁ i₂ hA₁ hA₂ z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · have hfg₁ := DFunLike.congr_fun (Prod.ext_iff.mp hfg).1
          (⟨x, hz⟩ : B₁.restrict (k₁ ⁻¹' S) (hS'.2.1 h₁))
        change f (j₁ ⟨x, hz⟩) = g (j₁ ⟨x, hz⟩) at hfg₁
        have hk₁ : (j₁ (⟨x, hz⟩ : B₁.restrict (k₁ ⁻¹' S) (hS'.2.1 h₁))).1 = k₁ x :=
          factorMarkedEmb_comp (k₁.comp (B₁.restrictEmb (k₁ ⁻¹' S) (hS'.2.1 h₁)))
            (D.restrictEmb S hS) (hsub₁ h₁) ⟨x, hz⟩
        have hj₁ : j₁ (⟨x, hz⟩ : B₁.restrict (k₁ ⁻¹' S) (hS'.2.1 h₁)) = ⟨k₁ x, hz⟩ :=
          Subtype.ext hk₁
        exact (congrArg f hj₁).symm.trans (hfg₁.trans (congrArg g hj₁))
      · have hfg₂ := DFunLike.congr_fun (Prod.ext_iff.mp hfg).2
          (⟨y, hz⟩ : B₂.restrict (k₂ ⁻¹' S) (hS'.2.2 h₂))
        change f (j₂ ⟨y, hz⟩) = g (j₂ ⟨y, hz⟩) at hfg₂
        have hk₂ : (j₂ (⟨y, hz⟩ : B₂.restrict (k₂ ⁻¹' S) (hS'.2.2 h₂))).1 = k₂ y :=
          factorMarkedEmb_comp (k₂.comp (B₂.restrictEmb (k₂ ⁻¹' S) (hS'.2.2 h₂)))
            (D.restrictEmb S hS) (hsub₂ h₂) ⟨y, hz⟩
        have hj₂ : j₂ (⟨y, hz⟩ : B₂.restrict (k₂ ⁻¹' S) (hS'.2.2 h₂)) = ⟨k₂ y, hz⟩ :=
          Subtype.ext hk₂
        exact (congrArg f hj₂).symm.trans (hfg₂.trans (congrArg g hj₂))
    exact hinj.countable
  · have _ := hcnt₁ (k₁ ⁻¹' S) (hS'.2.1 h₁)
    let j₁ := factorMarkedEmb (k₁.comp (B₁.restrictEmb (k₁ ⁻¹' S) (hS'.2.1 h₁)))
      (D.restrictEmb S hS) (hsub₁ h₁)
    have hinj : Injective (fun f : MarkedMetricEmb (D.restrict S hS) Y ↦ f.comp j₁) :=
      fun f g hfg ↦ by
        ext ⟨z, hz⟩
        rcases canonicalAmalgam_mem_union i₁ i₂ hA₁ hA₂ z with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · have hfg₁ := DFunLike.congr_fun hfg (⟨x, hz⟩ : B₁.restrict (k₁ ⁻¹' S) (hS'.2.1 h₁))
          change f (j₁ ⟨x, hz⟩) = g (j₁ ⟨x, hz⟩) at hfg₁
          have hk₁ : (j₁ (⟨x, hz⟩ : B₁.restrict (k₁ ⁻¹' S) (hS'.2.1 h₁))).1 = k₁ x :=
            factorMarkedEmb_comp (k₁.comp (B₁.restrictEmb (k₁ ⁻¹' S) (hS'.2.1 h₁)))
              (D.restrictEmb S hS) (hsub₁ h₁) ⟨x, hz⟩
          have hj₁ : j₁ (⟨x, hz⟩ : B₁.restrict (k₁ ⁻¹' S) (hS'.2.1 h₁)) = ⟨k₁ x, hz⟩ :=
            Subtype.ext hk₁
          exact (congrArg f hj₁).symm.trans (hfg₁.trans (congrArg g hj₁))
        · exact False.elim (h₂ ⟨k₂ y, hz, y, rfl⟩)
    exact hinj.countable
  · have _ := hcnt₂ (k₂ ⁻¹' S) (hS'.2.2 h₂)
    let j₂ := factorMarkedEmb (k₂.comp (B₂.restrictEmb (k₂ ⁻¹' S) (hS'.2.2 h₂)))
      (D.restrictEmb S hS) (hsub₂ h₂)
    have hinj : Injective (fun f : MarkedMetricEmb (D.restrict S hS) Y ↦ f.comp j₂) :=
      fun f g hfg ↦ by
        ext ⟨z, hz⟩
        rcases canonicalAmalgam_mem_union i₁ i₂ hA₁ hA₂ z with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · exact False.elim (h₁ ⟨k₁ x, hz, x, rfl⟩)
        · have hfg₂ := DFunLike.congr_fun hfg (⟨y, hz⟩ : B₂.restrict (k₂ ⁻¹' S) (hS'.2.2 h₂))
          change f (j₂ ⟨y, hz⟩) = g (j₂ ⟨y, hz⟩) at hfg₂
          have hk₂ : (j₂ (⟨y, hz⟩ : B₂.restrict (k₂ ⁻¹' S) (hS'.2.2 h₂))).1 = k₂ y :=
            factorMarkedEmb_comp (k₂.comp (B₂.restrictEmb (k₂ ⁻¹' S) (hS'.2.2 h₂)))
              (D.restrictEmb S hS) (hsub₂ h₂) ⟨y, hz⟩
          have hj₂ : j₂ (⟨y, hz⟩ : B₂.restrict (k₂ ⁻¹' S) (hS'.2.2 h₂)) = ⟨k₂ y, hz⟩ :=
            Subtype.ext hk₂
          exact (congrArg f hj₂).symm.trans (hfg₂.trans (congrArg g hj₂))
    exact hinj.countable
  · obtain ⟨z, hz⟩ := hS'.1.nonempty
    rcases canonicalAmalgam_mem_union i₁ i₂ hA₁ hA₂ z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact False.elim (h₁ ⟨k₁ x, hz, x, rfl⟩)
    · exact False.elim (h₂ ⟨k₂ y, hz, y, rfl⟩)

/-- Left countability of marked embeddings out of `canonicalAmalgamMarked`: if `B₁` and `B₂` admit
countably many marked embeddings into `Y`, then so does `canonicalAmalgamMarked i₁ i₂ hA₁ hA₂`. -/
theorem countable_emb_canonicalAmalgamMarked_left {A B₁ B₂ Y : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂))
    (hB₁_univ : Set.univ ∈ B₁.distinguished)
    (hB₁_dc : ∀ S ∈ B₁.distinguished, IsDeltaClosed δ S)
    (hB₂_univ : Set.univ ∈ B₂.distinguished)
    (hB₂_dc : ∀ T ∈ B₂.distinguished, IsDeltaClosed δ T)
    (hcnt₁ : Countable (MarkedMetricEmb B₁ Y))
    (hcnt₂ : Countable (MarkedMetricEmb B₂ Y)) :
    Countable (MarkedMetricEmb (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂) Y) := by
  let k₁ := canonicalAmalgamMarkedInl i₁ i₂ hA₁ hA₂ hB₁_univ hB₁_dc
  let k₂ := canonicalAmalgamMarkedInr i₁ i₂ hA₁ hA₂ hB₂_univ hB₂_dc
  have hinj : Injective (fun f : MarkedMetricEmb
      (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂) Y ↦ (f.comp k₁, f.comp k₂)) := fun f g hfg ↦ by
    ext z
    rcases canonicalAmalgam_mem_union i₁ i₂ hA₁ hA₂ z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact DFunLike.congr_fun (Prod.ext_iff.mp hfg).1 x
    · exact DFunLike.congr_fun (Prod.ext_iff.mp hfg).2 y
  exact hinj.countable

private lemma preimage_range_mem_distinguished {X N D : MarkedMetricSpace.{u}}
    (k : MarkedMetricEmb N D) (f : MarkedMetricEmb X D)
    (hne : (f ⁻¹' Set.range k).Nonempty) : f ⁻¹' Set.range k ∈ X.distinguished := by
  obtain ⟨x, hx⟩ := hne
  rw [← f.image_mem_distinguished_iff, Set.image_preimage_eq_range_inter]
  exact D.inter_mem f.range_mem_distinguished k.range_mem_distinguished ⟨f x, ⟨x, rfl⟩, hx⟩

private noncomputable def factorPreimageBranch {X N D : MarkedMetricSpace.{u}}
    (k : MarkedMetricEmb N D) (f : MarkedMetricEmb X D) :
    Option (Σ S : X.distinguished, MarkedMetricEmb (X.restrict S.1 S.2) N) :=
  @dite _ (f ⁻¹' Set.range k).Nonempty (Classical.propDecidable _)
    (fun h ↦ let hS := preimage_range_mem_distinguished k f h
      some ⟨⟨f ⁻¹' Set.range k, hS⟩,
        factorMarkedEmb (f.comp (X.restrictEmb _ hS)) k (by rintro _ ⟨y, rfl⟩; exact y.2)⟩)
    (fun _ ↦ none)

private lemma eq_of_factorPreimageBranch_eq {X N D : MarkedMetricSpace.{u}}
    (k : MarkedMetricEmb N D) {f₁ f₂ : MarkedMetricEmb X D}
    (hEq : factorPreimageBranch k f₁ = factorPreimageBranch k f₂)
    {x : X} (hx₁ : x ∈ f₁ ⁻¹' Set.range k) : f₁ x = f₂ x := by
  classical
  have hne₁ : (f₁ ⁻¹' Set.range k).Nonempty := ⟨x, hx₁⟩
  have hne₂ : (f₂ ⁻¹' Set.range k).Nonempty := by
    by_contra hnot
    simp only [factorPreimageBranch, dite_eq_left hne₁, dite_eq_right hnot] at hEq
    cases hEq
  simp only [factorPreimageBranch, dite_eq_left hne₁, dite_eq_left hne₂, Option.some.injEq] at hEq
  have hSetEq : f₁ ⁻¹' Set.range k = f₂ ⁻¹' Set.range k :=
    congrArg (fun p : Σ S : X.distinguished, MarkedMetricEmb (X.restrict S.1 S.2) N ↦
      p.1.1) hEq
  have hx₂ : x ∈ f₂ ⁻¹' Set.range k := hSetEq ▸ hx₁
  have hsub₁ : Set.range (f₁.comp (X.restrictEmb _ (preimage_range_mem_distinguished k f₁ hne₁))) ⊆
      Set.range k := by rintro _ ⟨y, rfl⟩; exact y.2
  have hsub₂ : Set.range (f₂.comp (X.restrictEmb _ (preimage_range_mem_distinguished k f₂ hne₂))) ⊆
      Set.range k := by rintro _ ⟨y, rfl⟩; exact y.2
  have hgEq :
      factorMarkedEmb (f₁.comp (X.restrictEmb _ (preimage_range_mem_distinguished k f₁ hne₁)))
        k hsub₁ ⟨x, hx₁⟩ =
      factorMarkedEmb (f₂.comp (X.restrictEmb _ (preimage_range_mem_distinguished k f₂ hne₂)))
        k hsub₂ ⟨x, hx₂⟩ := by
    have hSigma : ∀ {S₁ S₂ : X.distinguished}
        (g₁ : MarkedMetricEmb (X.restrict S₁.1 S₁.2) N)
        (g₂ : MarkedMetricEmb (X.restrict S₂.1 S₂.2) N)
        (h : (⟨S₁, g₁⟩ : Σ S : X.distinguished, MarkedMetricEmb (X.restrict S.1 S.2) N) =
          ⟨S₂, g₂⟩)
        (hx₁' : x ∈ S₁.1) (hx₂' : x ∈ S₂.1), g₁ ⟨x, hx₁'⟩ = g₂ ⟨x, hx₂'⟩ := by
      intro S₁ S₂ g₁ g₂ h hx₁' hx₂'
      have hS : S₁ = S₂ := congrArg Sigma.fst h
      subst hS
      have hg : g₁ = g₂ := eq_of_heq (Sigma.ext_iff.mp h).2
      subst hg
      rfl
    exact hSigma _ _ hEq hx₁ hx₂
  have h₁ := factorMarkedEmb_comp
    (f₁.comp (X.restrictEmb _ (preimage_range_mem_distinguished k f₁ hne₁))) k hsub₁ ⟨x, hx₁⟩
  have h₂ := factorMarkedEmb_comp
    (f₂.comp (X.restrictEmb _ (preimage_range_mem_distinguished k f₂ hne₂))) k hsub₂ ⟨x, hx₂⟩
  exact h₁.symm.trans ((congrArg k hgEq).trans h₂)

/-- Right countability of marked embeddings into `canonicalAmalgamMarked`: if every distinguished
restriction of `X` admits countably many marked embeddings into `B₁` and into `B₂`, then `X` admits
countably many marked embeddings into `canonicalAmalgamMarked i₁ i₂ hA₁ hA₂`. -/
theorem countable_emb_canonicalAmalgamMarked_right {X A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂))
    (hB₁_univ : Set.univ ∈ B₁.distinguished)
    (hB₁_dc : ∀ S ∈ B₁.distinguished, IsDeltaClosed δ S)
    (hB₂_univ : Set.univ ∈ B₂.distinguished)
    (hB₂_dc : ∀ T ∈ B₂.distinguished, IsDeltaClosed δ T)
    (hcnt₁ : ∀ (S : Set X) (hS : S ∈ X.distinguished),
      Countable (MarkedMetricEmb (X.restrict S hS) B₁))
    (hcnt₂ : ∀ (S : Set X) (hS : S ∈ X.distinguished),
      Countable (MarkedMetricEmb (X.restrict S hS) B₂)) :
    Countable (MarkedMetricEmb X (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂)) := by
  let D := canonicalAmalgamMarked i₁ i₂ hA₁ hA₂
  let k₁ := canonicalAmalgamMarkedInl i₁ i₂ hA₁ hA₂ hB₁_univ hB₁_dc
  let k₂ := canonicalAmalgamMarkedInr i₁ i₂ hA₁ hA₂ hB₂_univ hB₂_dc
  have _ : Countable X.distinguished := Set.countable_coe_iff.mpr X.countable_distinguished
  have _ : ∀ S : X.distinguished, Countable (MarkedMetricEmb (X.restrict S.1 S.2) B₁) :=
    fun S ↦ hcnt₁ S.1 S.2
  have _ : ∀ S : X.distinguished, Countable (MarkedMetricEmb (X.restrict S.1 S.2) B₂) :=
    fun S ↦ hcnt₂ S.1 S.2
  have hinj : Injective (fun f : MarkedMetricEmb X D ↦
      (factorPreimageBranch k₁ f, factorPreimageBranch k₂ f)) := fun f₁ f₂ hEq ↦ by
    ext x
    rcases canonicalAmalgam_mem_union i₁ i₂ hA₁ hA₂ (f₁ x) with ⟨b₁, hb₁⟩ | ⟨b₂, hb₂⟩
    · exact eq_of_factorPreimageBranch_eq k₁ (Prod.ext_iff.mp hEq).1 ⟨b₁, hb₁⟩
    · exact eq_of_factorPreimageBranch_eq k₂ (Prod.ext_iff.mp hEq).2 ⟨b₂, hb₂⟩
  exact hinj.countable

private lemma biInter_mem_distinguished {M : MarkedMetricSpace.{u}}
    {s : Finset (Set M)} (hs : s.Nonempty) (hsub : ∀ C ∈ s, C ∈ M.distinguished)
    (hne : (⋂ C ∈ s, C).Nonempty) : (⋂ C ∈ s, C) ∈ M.distinguished := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton C =>
    simpa only [Finset.mem_singleton, Set.iInter_iInter_eq_left] using
      hsub C (Finset.mem_singleton_self C)
  | cons C t hCt ht ih =>
    have hsplit : (⋂ D ∈ Finset.cons C t hCt, D) = C ∩ ⋂ D ∈ t, D := by
      ext x; simp only [Finset.mem_cons, Set.mem_iInter, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨h C (Or.inl rfl), fun D hD ↦ h D (Or.inr hD)⟩,
        fun ⟨hC, ht'⟩ D hD ↦ hD.elim (fun hDC ↦ hDC ▸ hC) (ht' D)⟩
    rw [hsplit] at hne ⊢
    exact M.inter_mem (hsub C (Finset.mem_cons_self C t))
      (ih (fun D hD ↦ hsub D (Finset.mem_cons.mpr (Or.inr hD))) (hne.mono Set.inter_subset_right))
      hne

/-- If every distinguished subset of `M` is finite, then any nonempty family
`ℱ ⊆ M.distinguished` with nonempty intersection has `⋂₀ ℱ ∈ M.distinguished`. -/
theorem sInter_mem_of_finite_distinguished {M : MarkedMetricSpace.{u}}
    (hfin : ∀ S ∈ M.distinguished, S.Finite) {ℱ : Set (Set M)}
    (hℱ_ne : ℱ.Nonempty) (hℱ_sub : ℱ ⊆ M.distinguished) (hne : (⋂₀ ℱ).Nonempty) :
    ⋂₀ ℱ ∈ M.distinguished := by
  classical
  obtain ⟨S₀, hS₀⟩ := hℱ_ne
  let 𝒢 : Set (Set M) := (fun S ↦ S₀ ∩ S) '' ℱ
  have h𝒢_fin : 𝒢.Finite :=
    (hfin S₀ (hℱ_sub hS₀)).finite_subsets.subset
      (by rintro _ ⟨S, _, rfl⟩; exact Set.inter_subset_left)
  have hEq : (⋂ C ∈ h𝒢_fin.toFinset, C) = ⋂₀ ℱ := by
    ext x; simp only [Set.mem_iInter, h𝒢_fin.mem_toFinset, Set.mem_sInter]
    exact ⟨fun h S hS ↦ (h (S₀ ∩ S) ⟨S, hS, rfl⟩).2,
      fun h C ⟨S, hS, hCS⟩ ↦ hCS ▸ ⟨h S₀ hS₀, h S hS⟩⟩
  rw [← hEq]
  refine biInter_mem_distinguished (h𝒢_fin.toFinset_nonempty.mpr ⟨S₀, S₀, hS₀, Set.inter_self S₀⟩)
    (fun C hC ↦ ?_) (hEq.symm ▸ hne)
  obtain ⟨S, hS, rfl⟩ := h𝒢_fin.mem_toFinset.mp hC
  exact M.inter_mem (hℱ_sub hS₀) (hℱ_sub hS)
    (hne.mono fun _ hx ↦ ⟨Set.mem_sInter.mp hx S₀ hS₀, Set.mem_sInter.mp hx S hS⟩)

end MarkedCanonicalAmalgam

end Papers.arxiv_2502_14813
