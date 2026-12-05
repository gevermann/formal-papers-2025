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

public import Papers.arxiv_2502_14813.MarkedClosure

/-!
# Functoriality and Sub-Amalgam Embeddings for Marked Canonical Amalgams

Develops the factor-swap marked isomorphism `canonicalAmalgamMarkedSwap`, the factor restriction
embedding `factorInclEmb`, the sub-amalgam marked embedding `canonicalAmalgamSubEmb`, and right
monotonicity `markedStationaryIndep_mono_right` / `stationaryIndep_mono_right_aux` supporting
Section 5 of Katrin Tent (`arXiv:2502.14813`).

## Main declarations

- `canonicalAmalgamMarkedSwap`, `canonicalAmalgamMarkedSwap_inl`, `canonicalAmalgamMarkedSwap_inr`
- `factorInclEmb`, `factorInclEmb_apply`, `range_factorInclEmb_deltaClosed`
- `canonicalAmalgamSubEmb`, `canonicalAmalgamSubEmb_inl`, `canonicalAmalgamSubEmb_inr`
- `markedStationaryIndep_mono_right`, `stationaryIndep_mono_right_aux`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  functoriality and monotonicity infrastructure for `\label{def:SIR}` and `\label{prop:SIR}`.

## Formalization Notes

None.
-/

public section

open Function Metric Set

namespace Papers.arxiv_2502_14813

universe u

/-! ### Factor Swap Isomorphism and Sub-Amalgam Embeddings -/

section AmalgamFunctoriality

/-- Symmetry marked isomorphism swapping the left and right factors of `canonicalAmalgamMarked`. -/
noncomputable def canonicalAmalgamMarkedSwap
    {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂)) :
    MarkedMetricIso (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂)
      (canonicalAmalgamMarked i₂ i₁ hA₂ hA₁) := by
  let inl₁ : B₁ → canonicalAmalgamMarked i₁ i₂ hA₁ hA₂ := CanonicalAmalgam.inl
  let inr₁ : B₂ → canonicalAmalgamMarked i₁ i₂ hA₁ hA₂ :=
    CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)
  let inl₂ : B₂ → canonicalAmalgamMarked i₂ i₁ hA₂ hA₁ := CanonicalAmalgam.inl
  let inr₂ : B₁ → canonicalAmalgamMarked i₂ i₁ hA₂ hA₁ :=
    CanonicalAmalgam.inr hA₂.isGated hA₁.isGated (canonicalAmalgamBridge i₂ i₁)
  have hcross : ∀ (x : B₁) (y : B₂),
      dist (inl₂ y) (inr₂ x) = dist (inl₁ x) (inr₁ y) := fun x y ↦ by
    change dist (CanonicalAmalgam.inl y : CanonicalAmalgam hA₂.isGated hA₁.isGated
        (canonicalAmalgamBridge i₂ i₁))
        (CanonicalAmalgam.inr hA₂.isGated hA₁.isGated (canonicalAmalgamBridge i₂ i₁) x) =
      dist (CanonicalAmalgam.inl x : CanonicalAmalgam hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂))
        (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂) y)
    rw [CanonicalAmalgam.dist_inl_inr, CanonicalAmalgam.dist_inl_inr,
      CanonicalAmalgam.crossDist_def, CanonicalAmalgam.crossDist_def,
      dist_comm y (Metric.gate (Set.range i₂) hA₂.isGated y),
      dist_comm (Metric.gate (Set.range i₁) hA₁.isGated x) x]
    obtain ⟨a₁, ha₁⟩ := Metric.gate_mem (Set.range i₁) hA₁.isGated x
    obtain ⟨a₂, ha₂⟩ := Metric.gate_mem (Set.range i₂) hA₂.isGated y
    have hs₁ : (⟨Metric.gate (Set.range i₁) hA₁.isGated x,
          Metric.gate_mem (Set.range i₁) hA₁.isGated x⟩ : Set.range i₁) =
        ⟨i₁ a₁, ⟨a₁, rfl⟩⟩ := Subtype.ext ha₁.symm
    have hs₂ : (⟨Metric.gate (Set.range i₂) hA₂.isGated y,
          Metric.gate_mem (Set.range i₂) hA₂.isGated y⟩ : Set.range i₂) =
        ⟨i₂ a₂, ⟨a₂, rfl⟩⟩ := Subtype.ext ha₂.symm
    have he₁ : (canonicalAmalgamBridge i₁ i₂
        ⟨Metric.gate (Set.range i₁) hA₁.isGated x,
          Metric.gate_mem (Set.range i₁) hA₁.isGated x⟩).1 = i₂ a₁ := by
      rw [hs₁, canonicalAmalgamBridge_apply_mem]
    have he₂ : (canonicalAmalgamBridge i₂ i₁
        ⟨Metric.gate (Set.range i₂) hA₂.isGated y,
          Metric.gate_mem (Set.range i₂) hA₂.isGated y⟩).1 = i₁ a₂ := by
      rw [hs₂, canonicalAmalgamBridge_apply_mem]
    rw [he₁, he₂, ← ha₁, ← ha₂, dist_comm (i₁ a₂) (i₁ a₁), i₁.dist_eq, i₂.dist_eq]
    ring
  let fFun : canonicalAmalgamMarked i₁ i₂ hA₁ hA₂ → canonicalAmalgamMarked i₂ i₁ hA₂ hA₁
    | .inl x => inr₂ x
    | .inrRest y => inl₂ y.1
  let gFun : canonicalAmalgamMarked i₂ i₁ hA₂ hA₁ → canonicalAmalgamMarked i₁ i₂ hA₁ hA₂
    | .inl y => inr₁ y
    | .inrRest x => inl₁ x.1
  have hgf_inl : ∀ x : B₁, gFun (inr₂ x) = inl₁ x := fun x ↦ by
    by_cases hx : x ∈ Set.range i₁
    · rcases hx with ⟨a, rfl⟩
      have hinr : inr₂ (i₁ a) = inl₂ (i₂ a) := by
        change CanonicalAmalgam.inr hA₂.isGated hA₁.isGated
          (canonicalAmalgamBridge i₂ i₁) (i₁ a) = CanonicalAmalgam.inl (i₂ a)
        rw [CanonicalAmalgam.inr_of_mem hA₂.isGated hA₁.isGated
          (canonicalAmalgamBridge i₂ i₁) (⟨a, rfl⟩ : i₁ a ∈ Set.range i₁),
          canonicalAmalgamBridge_symm_apply_mem]
      change gFun (inr₂ (i₁ a)) = inl₁ (i₁ a)
      rw [hinr]
      change CanonicalAmalgam.inr hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂) (i₂ a) = CanonicalAmalgam.inl (i₁ a)
      rw [CanonicalAmalgam.inr_of_mem hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂) (⟨a, rfl⟩ : i₂ a ∈ Set.range i₂),
        canonicalAmalgamBridge_symm_apply_mem]
    · have hinr : inr₂ x = CanonicalAmalgam.inrRest ⟨x, hx⟩ :=
        CanonicalAmalgam.inr_of_notMem hA₂.isGated hA₁.isGated (canonicalAmalgamBridge i₂ i₁) hx
      change gFun (inr₂ x) = inl₁ x
      rw [hinr]
  have hfg_inl : ∀ y : B₂, fFun (inr₁ y) = inl₂ y := fun y ↦ by
    by_cases hy : y ∈ Set.range i₂
    · rcases hy with ⟨a, rfl⟩
      have hinr : inr₁ (i₂ a) = inl₁ (i₁ a) := by
        change CanonicalAmalgam.inr hA₁.isGated hA₂.isGated
          (canonicalAmalgamBridge i₁ i₂) (i₂ a) = CanonicalAmalgam.inl (i₁ a)
        rw [CanonicalAmalgam.inr_of_mem hA₁.isGated hA₂.isGated
          (canonicalAmalgamBridge i₁ i₂) (⟨a, rfl⟩ : i₂ a ∈ Set.range i₂),
          canonicalAmalgamBridge_symm_apply_mem]
      change fFun (inr₁ (i₂ a)) = inl₂ (i₂ a)
      rw [hinr]
      change CanonicalAmalgam.inr hA₂.isGated hA₁.isGated
        (canonicalAmalgamBridge i₂ i₁) (i₁ a) = CanonicalAmalgam.inl (i₂ a)
      rw [CanonicalAmalgam.inr_of_mem hA₂.isGated hA₁.isGated
        (canonicalAmalgamBridge i₂ i₁) (⟨a, rfl⟩ : i₁ a ∈ Set.range i₁),
        canonicalAmalgamBridge_symm_apply_mem]
    · have hinr : inr₁ y = CanonicalAmalgam.inrRest ⟨y, hy⟩ :=
        CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂) hy
      change fFun (inr₁ y) = inl₂ y
      rw [hinr]
  let e : canonicalAmalgamMarked i₁ i₂ hA₁ hA₂ ≃ᵢ canonicalAmalgamMarked i₂ i₁ hA₂ hA₁ :=
    { toFun := fFun
      invFun := gFun
      left_inv := fun z ↦ by
        cases z with
        | inl x => exact hgf_inl x
        | inrRest y =>
          change inr₁ y.1 = CanonicalAmalgam.inrRest y
          exact CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated
            (canonicalAmalgamBridge i₁ i₂) y.2
      right_inv := fun z ↦ by
        cases z with
        | inl y => exact hfg_inl y
        | inrRest x =>
          change inr₂ x.1 = CanonicalAmalgam.inrRest x
          exact CanonicalAmalgam.inr_of_notMem hA₂.isGated hA₁.isGated
            (canonicalAmalgamBridge i₂ i₁) x.2
      isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
        cases p with
        | inl x₁ =>
          cases q with
          | inl x₂ =>
            exact (CanonicalAmalgam.dist_inr_inr hA₂.isGated hA₁.isGated _ x₁ x₂).trans
              (CanonicalAmalgam.dist_inl_inl hA₁.isGated hA₂.isGated _ x₁ x₂).symm
          | inrRest y₂ =>
            have hq : CanonicalAmalgam.inrRest y₂ = inr₁ y₂.1 :=
              (CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated _ y₂.2).symm
            change dist (inr₂ x₁) (inl₂ y₂.1) = dist (inl₁ x₁) (CanonicalAmalgam.inrRest y₂)
            rw [hq, dist_comm, hcross]
        | inrRest y₁ =>
          cases q with
          | inl x₂ =>
            have hp : CanonicalAmalgam.inrRest y₁ = inr₁ y₁.1 :=
              (CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated _ y₁.2).symm
            change dist (inl₂ y₁.1) (inr₂ x₂) = dist (CanonicalAmalgam.inrRest y₁) (inl₁ x₂)
            rw [hp, hcross, dist_comm (inl₁ x₂) (inr₁ y₁.1)]; rfl
          | inrRest y₂ =>
            have hp : CanonicalAmalgam.inrRest y₁ = inr₁ y₁.1 :=
              (CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated _ y₁.2).symm
            have hq : CanonicalAmalgam.inrRest y₂ = inr₁ y₂.1 :=
              (CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated _ y₂.2).symm
            change dist (inl₂ y₁.1) (inl₂ y₂.1) =
              dist (CanonicalAmalgam.inrRest y₁) (CanonicalAmalgam.inrRest y₂)
            rw [hp, hq]
            exact (CanonicalAmalgam.dist_inl_inl hA₂.isGated hA₁.isGated _ y₁.1 y₂.1).trans
              (CanonicalAmalgam.dist_inr_inr hA₁.isGated hA₂.isGated _ y₁.1 y₂.1).symm }
  have he_inl : ∀ x : B₁, e (inl₁ x) = inr₂ x := fun _ ↦ rfl
  have he_inr : ∀ y : B₂, e (inr₁ y) = inl₂ y := hfg_inl
  have hrange₁ : e '' Set.range inl₁ = Set.range inr₂ := by
    ext z; simp only [Set.mem_image]; constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, (he_inl x).symm⟩
    · rintro ⟨x, rfl⟩; exact ⟨inl₁ x, ⟨x, rfl⟩, he_inl x⟩
  have hrange₂ : e '' Set.range inr₁ = Set.range inl₂ := by
    ext z; simp only [Set.mem_image]; constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨y, (he_inr y).symm⟩
    · rintro ⟨y, rfl⟩; exact ⟨inr₁ y, ⟨y, rfl⟩, he_inr y⟩
  refine ⟨e, fun S ↦ ?_⟩
  have hpre₁ : inl₂ ⁻¹' (e '' S) = inr₁ ⁻¹' S := by
    ext y; simp only [Set.mem_preimage, Set.mem_image]; constructor
    · rintro ⟨z, hz, hze⟩; rw [← he_inr y] at hze; exact e.injective hze ▸ hz
    · intro hy; exact ⟨inr₁ y, hy, he_inr y⟩
  have hpre₂ : inr₂ ⁻¹' (e '' S) = inl₁ ⁻¹' S := by
    ext x; simp only [Set.mem_preimage, Set.mem_image]; constructor
    · rintro ⟨z, hz, hze⟩; rw [← he_inl x] at hze; exact e.injective hze ▸ hz
    · intro hx; exact ⟨inl₁ x, hx, he_inl x⟩
  have hne₁ : ((e '' S) ∩ Set.range inl₂).Nonempty ↔ (S ∩ Set.range inr₁).Nonempty := by
    rw [← hrange₂, ← Set.image_inter e.injective, Set.image_nonempty]
  have hne₂ : ((e '' S) ∩ Set.range inr₂).Nonempty ↔ (S ∩ Set.range inl₁).Nonempty := by
    rw [← hrange₁, ← Set.image_inter e.injective, Set.image_nonempty]
  change (IsDeltaClosed δ (e '' S) ∧
      ((e '' S ∩ Set.range inl₂).Nonempty → inl₂ ⁻¹' (e '' S) ∈ B₂.distinguished) ∧
      ((e '' S ∩ Set.range inr₂).Nonempty → inr₂ ⁻¹' (e '' S) ∈ B₁.distinguished)) ↔
    (IsDeltaClosed δ S ∧
      ((S ∩ Set.range inl₁).Nonempty → inl₁ ⁻¹' S ∈ B₁.distinguished) ∧
      ((S ∩ Set.range inr₁).Nonempty → inr₁ ⁻¹' S ∈ B₂.distinguished))
  rw [isDeltaClosed_image_isometryEquiv_iff e, hne₁, hne₂, hpre₁, hpre₂]
  tauto

lemma canonicalAmalgamMarkedSwap_inl
    {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂)) (x : B₁) :
    canonicalAmalgamMarkedSwap i₁ i₂ hA₁ hA₂
      (CanonicalAmalgam.inl x : CanonicalAmalgam hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂)) =
      CanonicalAmalgam.inr hA₂.isGated hA₁.isGated (canonicalAmalgamBridge i₂ i₁) x := by
  rfl

lemma canonicalAmalgamMarkedSwap_inr
    {A B₁ B₂ : MarkedMetricSpace.{u}}
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂)) (y : B₂) :
    canonicalAmalgamMarkedSwap i₁ i₂ hA₁ hA₂
      (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂) y) =
      (CanonicalAmalgam.inl y : CanonicalAmalgam hA₂.isGated hA₁.isGated
        (canonicalAmalgamBridge i₂ i₁)) := by
  by_cases hy : y ∈ Set.range i₂
  · rcases hy with ⟨a, rfl⟩
    have hL : (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂) (i₂ a)) =
        (CanonicalAmalgam.inl (i₁ a) : CanonicalAmalgam hA₁.isGated hA₂.isGated
          (canonicalAmalgamBridge i₁ i₂)) := by
      rw [CanonicalAmalgam.inr_of_mem hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂) (⟨a, rfl⟩ : i₂ a ∈ Set.range i₂),
        canonicalAmalgamBridge_symm_apply_mem]
    have hR : (CanonicalAmalgam.inr hA₂.isGated hA₁.isGated
        (canonicalAmalgamBridge i₂ i₁) (i₁ a)) =
        (CanonicalAmalgam.inl (i₂ a) : CanonicalAmalgam hA₂.isGated hA₁.isGated
          (canonicalAmalgamBridge i₂ i₁)) := by
      rw [CanonicalAmalgam.inr_of_mem hA₂.isGated hA₁.isGated
        (canonicalAmalgamBridge i₂ i₁) (⟨a, rfl⟩ : i₁ a ∈ Set.range i₁),
        canonicalAmalgamBridge_symm_apply_mem]
    rw [hL, canonicalAmalgamMarkedSwap_inl, hR]
  · have hL : CanonicalAmalgam.inr hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂) y = CanonicalAmalgam.inrRest ⟨y, hy⟩ :=
      CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂) hy
    rw [hL]; rfl

/-- Factor a marked embedding `i : A → B` through a distinguished subset `X ⊆ B` containing
`Set.range i`. -/
@[expose] noncomputable def factorInclEmb {A B : MarkedMetricSpace.{u}}
    (i : MarkedMetricEmb A B) {X : Set B} (hX : X ∈ B.distinguished)
    (hAX : Set.range i ⊆ X) : MarkedMetricEmb A (B.restrict X hX) where
  toFun a := ⟨i a, hAX ⟨a, rfl⟩⟩
  isometry' := Isometry.of_dist_eq fun a₁ a₂ ↦ i.dist_eq a₁ a₂
  range_mem := by
    have hEq : ((↑) : X → B) '' Set.range (fun a : A ↦ (⟨i a, hAX ⟨a, rfl⟩⟩ : X)) =
        Set.range i := by
      ext z; exact ⟨by rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩,
        by rintro ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, rfl⟩⟩
    change ((↑) : X → B) '' Set.range (fun a : A ↦ (⟨i a, hAX ⟨a, rfl⟩⟩ : X)) ∈ B.distinguished
    rw [hEq]; exact i.range_mem_distinguished
  image_mem_iff S := by
    have hEq : ((↑) : X → B) '' ((fun a : A ↦ (⟨i a, hAX ⟨a, rfl⟩⟩ : X)) '' S) = i '' S := by
      ext z; simp only [Set.mem_image]; constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨⟨i a, hAX ⟨a, rfl⟩⟩, ⟨a, ha, rfl⟩, rfl⟩
    change ((↑) : X → B) '' ((fun a : A ↦ (⟨i a, hAX ⟨a, rfl⟩⟩ : X)) '' S) ∈ B.distinguished ↔
      S ∈ A.distinguished
    rw [hEq, i.image_mem_distinguished_iff]

@[simp]
lemma factorInclEmb_apply {A B : MarkedMetricSpace.{u}}
    (i : MarkedMetricEmb A B) {X : Set B} (hX : X ∈ B.distinguished)
    (hAX : Set.range i ⊆ X) (a : A) :
    (factorInclEmb i hX hAX a).1 = i a := rfl

lemma range_factorInclEmb_deltaClosed {A B : MarkedMetricSpace.{u}}
    {i : MarkedMetricEmb A B} {δ : ℝ} (hA : IsDeltaClosed δ (Set.range i))
    {X : Set B} (hX : X ∈ B.distinguished) (hAX : Set.range i ⊆ X) :
    IsDeltaClosed δ (Set.range (factorInclEmb i hX hAX)) := by
  have hPre : ((↑) : X → B) ⁻¹' Set.range i = Set.range (factorInclEmb i hX hAX) := by
    ext ⟨z, hz⟩; simp only [Set.mem_preimage, Set.mem_range]; constructor
    · rintro ⟨a, ha⟩; exact ⟨a, Subtype.ext ha⟩
    · rintro ⟨a, ha⟩; exact ⟨a, congrArg Subtype.val ha⟩
  rw [← hPre]; exact hA.of_subset hAX

/-- Canonical marked embedding from `X₁ ⊗_A X₂` into `B₁ ⊗_A B₂` when `A ⊆ X₁ ⊆ B₁` and
`A ⊆ X₂ ⊆ B₂` are distinguished $\delta$-closed subsets. -/
noncomputable def canonicalAmalgamSubEmb {A B₁ B₂ : MarkedMetricSpace.{u}}
    {i₁ : MarkedMetricEmb A B₁} {i₂ : MarkedMetricEmb A B₂} {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂))
    {X₁ : Set B₁} (hX₁ : X₁ ∈ B₁.distinguished) (hAX₁ : Set.range i₁ ⊆ X₁)
    (hX₁_dc : IsDeltaClosed δ X₁)
    {X₂ : Set B₂} (hX₂ : X₂ ∈ B₂.distinguished) (hAX₂ : Set.range i₂ ⊆ X₂)
    (hX₂_dc : IsDeltaClosed δ X₂) :
    MarkedMetricEmb
      (canonicalAmalgamMarked (factorInclEmb i₁ hX₁ hAX₁) (factorInclEmb i₂ hX₂ hAX₂)
        (range_factorInclEmb_deltaClosed hA₁ hX₁ hAX₁)
        (range_factorInclEmb_deltaClosed hA₂ hX₂ hAX₂))
      (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂) := by
  let j₁ := factorInclEmb i₁ hX₁ hAX₁
  let j₂ := factorInclEmb i₂ hX₂ hAX₂
  let hB₁ := range_factorInclEmb_deltaClosed hA₁ hX₁ hAX₁
  let hB₂ := range_factorInclEmb_deltaClosed hA₂ hX₂ hAX₂
  let inl₁ : B₁.restrict X₁ hX₁ → canonicalAmalgamMarked j₁ j₂ hB₁ hB₂ := CanonicalAmalgam.inl
  let inr₁ : B₂.restrict X₂ hX₂ → canonicalAmalgamMarked j₁ j₂ hB₁ hB₂ :=
    CanonicalAmalgam.inr hB₁.isGated hB₂.isGated (canonicalAmalgamBridge j₁ j₂)
  let inl₂ : B₁ → canonicalAmalgamMarked i₁ i₂ hA₁ hA₂ := CanonicalAmalgam.inl
  let inr₂ : B₂ → canonicalAmalgamMarked i₁ i₂ hA₁ hA₂ :=
    CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)
  let fFun : canonicalAmalgamMarked j₁ j₂ hB₁ hB₂ → canonicalAmalgamMarked i₁ i₂ hA₁ hA₂
    | .inl x => inl₂ x.1
    | .inrRest y => inr₂ y.1.1
  have hf_inr : ∀ y : B₂.restrict X₂ hX₂, fFun (inr₁ y) = inr₂ y.1 := fun y ↦ by
    by_cases hy : y ∈ Set.range j₂
    · rcases hy with ⟨a, rfl⟩
      have hL : inr₁ (j₂ a) = inl₁ (j₁ a) := by
        dsimp only [inr₁, inl₁]
        rw [CanonicalAmalgam.inr_of_mem hB₁.isGated hB₂.isGated _ ⟨a, rfl⟩,
          canonicalAmalgamBridge_symm_apply_mem]
      have hR : inr₂ (j₂ a).1 = inl₂ (j₁ a).1 := by
        dsimp only [inr₂, inl₂]
        change CanonicalAmalgam.inr hA₁.isGated hA₂.isGated _ (i₂ a) =
          CanonicalAmalgam.inl (i₁ a)
        rw [CanonicalAmalgam.inr_of_mem hA₁.isGated hA₂.isGated _ ⟨a, rfl⟩,
          canonicalAmalgamBridge_symm_apply_mem]
      rw [hL, hR]
    · have hL : inr₁ y = CanonicalAmalgam.inrRest ⟨y, hy⟩ :=
        CanonicalAmalgam.inr_of_notMem hB₁.isGated hB₂.isGated _ hy
      rw [hL]
  have hinjL := CanonicalAmalgam.inl_injective hA₁.isGated hA₂.isGated
    (canonicalAmalgamBridge i₁ i₂)
  have hinjR := CanonicalAmalgam.inr_injective hA₁.isGated hA₂.isGated
    (canonicalAmalgamBridge i₁ i₂)
  have hnot_inl_inrRest : ∀ (x : B₁) (y' : {y : B₂.restrict X₂ hX₂ // y ∉ Set.range j₂}),
      inr₂ y'.1.1 = inl₂ x → False := fun x y' hwf ↦ by
    have hmem : (CanonicalAmalgam.inl x :
        CanonicalAmalgam hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)) ∈
      Set.range (CanonicalAmalgam.inl : B₁ → _) ∩
      Set.range (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated _) :=
      ⟨⟨x, rfl⟩, ⟨y'.1.1, hwf⟩⟩
    rw [CanonicalAmalgam.range_inl_inter_range_inr,
      CanonicalAmalgam.inl_image_eq_inr_image] at hmem
    obtain ⟨w, hw_a, hwe⟩ := hmem
    have hzw' : w = y'.1.1 := hinjR (hwe.trans hwf.symm)
    rw [hzw'] at hw_a
    rcases hw_a with ⟨a, ha⟩
    exact y'.2 ⟨a, Subtype.ext ha⟩
  have hf_inj : Injective fFun := fun p q hpq ↦ by
    cases p with
    | inl x₁ =>
      cases q with
      | inl x₂ => exact congrArg CanonicalAmalgam.inl (Subtype.ext (hinjL hpq))
      | inrRest y₂ => exact False.elim (hnot_inl_inrRest x₁.1 y₂ hpq.symm)
    | inrRest y₁ =>
      cases q with
      | inl x₂ => exact False.elim (hnot_inl_inrRest x₂.1 y₁ hpq)
      | inrRest y₂ =>
        change inr₂ y₁.1.1 = inr₂ y₂.1.1 at hpq
        exact congrArg CanonicalAmalgam.inrRest (Subtype.ext (Subtype.ext (hinjR hpq)))
  have hisom : Isometry fFun := Isometry.of_dist_eq fun p q ↦ by
    have hgate₁ : ∀ x : B₁.restrict X₁ hX₁,
        (Metric.gate (Set.range j₁) hB₁.isGated x).1 =
          Metric.gate (Set.range i₁) hA₁.isGated x.1 := fun x ↦ by
      refine (Metric.gate_eq_of_isGate hA₁.isGated ⟨?_, ?_⟩).symm
      · obtain ⟨a, ha⟩ := Metric.gate_mem (Set.range j₁) hB₁.isGated x
        exact ⟨a, congrArg Subtype.val ha⟩
      · rintro _ ⟨a, rfl⟩
        exact Metric.dist_eq_dist_gate_add (Set.range j₁) hB₁.isGated x ⟨a, rfl⟩
    have hgate₂ : ∀ y : B₂.restrict X₂ hX₂,
        (Metric.gate (Set.range j₂) hB₂.isGated y).1 =
          Metric.gate (Set.range i₂) hA₂.isGated y.1 := fun y ↦ by
      refine (Metric.gate_eq_of_isGate hA₂.isGated ⟨?_, ?_⟩).symm
      · obtain ⟨a, ha⟩ := Metric.gate_mem (Set.range j₂) hB₂.isGated y
        exact ⟨a, congrArg Subtype.val ha⟩
      · rintro _ ⟨a, rfl⟩
        exact Metric.dist_eq_dist_gate_add (Set.range j₂) hB₂.isGated y ⟨a, rfl⟩
    have hcross : ∀ (x : B₁.restrict X₁ hX₁) (y : B₂.restrict X₂ hX₂),
        dist (fFun (inl₁ x)) (fFun (inr₁ y)) = dist (inl₁ x) (inr₁ y) := fun x y ↦ by
      rw [hf_inr y]
      change dist (CanonicalAmalgam.inl x.1 : CanonicalAmalgam hA₁.isGated hA₂.isGated
            (canonicalAmalgamBridge i₁ i₂))
          (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂) y.1) =
        dist (CanonicalAmalgam.inl x : CanonicalAmalgam hB₁.isGated hB₂.isGated
            (canonicalAmalgamBridge j₁ j₂))
          (CanonicalAmalgam.inr hB₁.isGated hB₂.isGated (canonicalAmalgamBridge j₁ j₂) y)
      rw [CanonicalAmalgam.dist_inl_inr, CanonicalAmalgam.dist_inl_inr,
        CanonicalAmalgam.crossDist_def, CanonicalAmalgam.crossDist_def]
      obtain ⟨a, ha⟩ := Metric.gate_mem (Set.range j₁) hB₁.isGated x
      have hs1 : (⟨Metric.gate (Set.range j₁) hB₁.isGated x,
            Metric.gate_mem (Set.range j₁) hB₁.isGated x⟩ : Set.range j₁) =
          ⟨j₁ a, ⟨a, rfl⟩⟩ := Subtype.ext ha.symm
      have hgx1 : Metric.gate (Set.range i₁) hA₁.isGated x.1 = i₁ a := by
        rw [← hgate₁ x, ← ha]; rfl
      have hs2 : (⟨Metric.gate (Set.range i₁) hA₁.isGated x.1,
            Metric.gate_mem (Set.range i₁) hA₁.isGated x.1⟩ : Set.range i₁) =
          ⟨i₁ a, ⟨a, rfl⟩⟩ := Subtype.ext hgx1
      have he1 : (canonicalAmalgamBridge j₁ j₂
          ⟨Metric.gate (Set.range j₁) hB₁.isGated x,
            Metric.gate_mem (Set.range j₁) hB₁.isGated x⟩).1 = j₂ a := by
        rw [hs1, canonicalAmalgamBridge_apply_mem]
      have he2 : (canonicalAmalgamBridge i₁ i₂
          ⟨Metric.gate (Set.range i₁) hA₁.isGated x.1,
            Metric.gate_mem (Set.range i₁) hA₁.isGated x.1⟩).1 = i₂ a := by
        rw [hs2, canonicalAmalgamBridge_apply_mem]
      have hd1 : dist x.1 (Metric.gate (Set.range i₁) hA₁.isGated x.1) =
          dist x (Metric.gate (Set.range j₁) hB₁.isGated x) := by
        change dist x.1 (Metric.gate (Set.range i₁) hA₁.isGated x.1) =
          dist x.1 (Metric.gate (Set.range j₁) hB₁.isGated x).1
        rw [hgate₁ x]
      have hd2 : dist (canonicalAmalgamBridge i₁ i₂
            ⟨Metric.gate (Set.range i₁) hA₁.isGated x.1,
              Metric.gate_mem (Set.range i₁) hA₁.isGated x.1⟩).1
            (Metric.gate (Set.range i₂) hA₂.isGated y.1) =
          dist (canonicalAmalgamBridge j₁ j₂
            ⟨Metric.gate (Set.range j₁) hB₁.isGated x,
              Metric.gate_mem (Set.range j₁) hB₁.isGated x⟩).1
            (Metric.gate (Set.range j₂) hB₂.isGated y) := by
        rw [he2, ← hgate₂ y]
        change dist (j₂ a).1 _ = dist (canonicalAmalgamBridge j₁ j₂ _).1.1 _
        rw [he1]
      have hd3 : dist (Metric.gate (Set.range i₂) hA₂.isGated y.1) y.1 =
          dist (Metric.gate (Set.range j₂) hB₂.isGated y) y := by
        change dist (Metric.gate (Set.range i₂) hA₂.isGated y.1) y.1 =
          dist (Metric.gate (Set.range j₂) hB₂.isGated y).1 y.1
        rw [hgate₂ y]
      rw [hd1, hd2, hd3]
    cases p with
    | inl x₁ =>
      cases q with
      | inl x₂ => exact rfl
      | inrRest y₂ =>
        have hq : CanonicalAmalgam.inrRest y₂ = inr₁ y₂.1 :=
          (CanonicalAmalgam.inr_of_notMem hB₁.isGated hB₂.isGated _ y₂.2).symm
        rw [hq]; exact hcross x₁ y₂.1
    | inrRest y₁ =>
      cases q with
      | inl x₂ =>
        have hp : CanonicalAmalgam.inrRest y₁ = inr₁ y₁.1 :=
          (CanonicalAmalgam.inr_of_notMem hB₁.isGated hB₂.isGated _ y₁.2).symm
        rw [hp, dist_comm, hcross x₂ y₁.1, dist_comm]
      | inrRest y₂ =>
        have hp : CanonicalAmalgam.inrRest y₁ = inr₁ y₁.1 :=
          (CanonicalAmalgam.inr_of_notMem hB₁.isGated hB₂.isGated _ y₁.2).symm
        have hq : CanonicalAmalgam.inrRest y₂ = inr₁ y₂.1 :=
          (CanonicalAmalgam.inr_of_notMem hB₁.isGated hB₂.isGated _ y₂.2).symm
        rw [hp, hq, hf_inr y₁.1, hf_inr y₂.1]
        exact (CanonicalAmalgam.dist_inr_inr hA₁.isGated hA₂.isGated _ y₁.1.1 y₂.1.1).trans
          (CanonicalAmalgam.dist_inr_inr hB₁.isGated hB₂.isGated _ y₁.1 y₂.1).symm
  have hRange : Set.range fFun = inl₂ '' X₁ ∪ inr₂ '' X₂ := by
    ext z; simp only [Set.mem_range, Set.mem_union, Set.mem_image]; constructor
    · rintro ⟨w, rfl⟩
      cases w with
      | inl x => exact Or.inl ⟨x.1, x.2, rfl⟩
      | inrRest y => exact Or.inr ⟨y.1.1, y.1.2, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨inl₁ ⟨x, hx⟩, rfl⟩
      · exact ⟨inr₁ ⟨y, hy⟩, hf_inr ⟨y, hy⟩⟩
  have hPre₁ : ∀ S, inl₂ ⁻¹' (fFun '' S) =
      (fun x : B₁.restrict X₁ hX₁ ↦ (x.1 : B₁)) '' (inl₁ ⁻¹' S) := fun S ↦ by
    ext x; simp only [Set.mem_preimage, Set.mem_image]; constructor
    · rintro ⟨w, hw, hwf⟩
      cases w with
      | inl x' => exact ⟨x', hw, CanonicalAmalgam.inl.inj hwf⟩
      | inrRest y' => exact False.elim (hnot_inl_inrRest x y' hwf)
    · rintro ⟨x', hx', rfl⟩; exact ⟨inl₁ x', hx', rfl⟩
  have hPre₂ : ∀ S, inr₂ ⁻¹' (fFun '' S) =
      (fun y : B₂.restrict X₂ hX₂ ↦ (y.1 : B₂)) '' (inr₁ ⁻¹' S) := fun S ↦ by
    ext y; simp only [Set.mem_preimage, Set.mem_image]; constructor
    · rintro ⟨w, hw, hwf⟩
      cases w with
      | inl x' =>
        have hmem : (CanonicalAmalgam.inl x'.1 :
            CanonicalAmalgam hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)) ∈
          Set.range (CanonicalAmalgam.inl : B₁ → _) ∩
          Set.range (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated _) :=
          ⟨⟨x'.1, rfl⟩, ⟨y, hwf.symm⟩⟩
        rw [CanonicalAmalgam.range_inl_inter_range_inr] at hmem
        obtain ⟨a, ⟨a₀, ha₀⟩, hae⟩ := hmem
        have hx'0 : x'.1 = i₁ a₀ := (CanonicalAmalgam.inl.inj hae.symm).trans ha₀.symm
        have hwf' : fFun (inl₁ x') = inr₂ y := hwf
        have hy_eq : inr₂ y = inr₂ (i₂ a₀) := by
          rw [← hwf']
          change inl₂ x'.1 = inr₂ (i₂ a₀)
          rw [hx'0]
          change CanonicalAmalgam.inl (i₁ a₀) = CanonicalAmalgam.inr _ _ _ (i₂ a₀)
          rw [CanonicalAmalgam.inr_of_mem hA₁.isGated hA₂.isGated _ ⟨a₀, rfl⟩,
            canonicalAmalgamBridge_symm_apply_mem]
        have hy0 := hinjR hy_eq
        refine ⟨⟨y, hy0 ▸ hAX₂ ⟨a₀, rfl⟩⟩, ?_, rfl⟩
        have h1 : fFun (inr₁ ⟨y, hy0 ▸ hAX₂ ⟨a₀, rfl⟩⟩) = fFun (inl₁ x') :=
          (hf_inr ⟨y, hy0 ▸ hAX₂ ⟨a₀, rfl⟩⟩).trans hwf'.symm
        have h2 : inr₁ ⟨y, hy0 ▸ hAX₂ ⟨a₀, rfl⟩⟩ = inl₁ x' := hf_inj h1
        change inr₁ ⟨y, hy0 ▸ hAX₂ ⟨a₀, rfl⟩⟩ ∈ S
        rwa [h2]
      | inrRest y' =>
        have hy' : y'.1.1 = y := hinjR hwf
        refine ⟨y'.1, ?_, hy'⟩
        have h1 : inr₁ y'.1 = CanonicalAmalgam.inrRest y' :=
          CanonicalAmalgam.inr_of_notMem hB₁.isGated hB₂.isGated _ y'.2
        change inr₁ y'.1 ∈ S; rwa [h1]
    · rintro ⟨y', hy', rfl⟩; exact ⟨inr₁ y', hy', hf_inr y'⟩
  refine ⟨fFun, hisom, ?_, fun S ↦ ?_⟩
  · rw [hRange]
    exact isDeltaClosed_union_mem_distinguished i₁ i₂ hA₁ hA₂ hX₁ hAX₁ hX₁_dc hX₂ hAX₂ hX₂_dc
  · have hne₁ : ((fFun '' S) ∩ Set.range inl₂).Nonempty ↔ (S ∩ Set.range inl₁).Nonempty := by
      constructor
      · rintro ⟨z, ⟨w, hw, rfl⟩, x, hzx⟩
        cases w with
        | inl x' => exact ⟨inl₁ x', hw, x', rfl⟩
        | inrRest y' => exact False.elim (hnot_inl_inrRest x y' hzx.symm)
      · rintro ⟨_, hw, x', rfl⟩; exact ⟨fFun (inl₁ x'), ⟨inl₁ x', hw, rfl⟩, x'.1, rfl⟩
    have hne₂ : ((fFun '' S) ∩ Set.range inr₂).Nonempty ↔ (S ∩ Set.range inr₁).Nonempty := by
      constructor
      · rintro ⟨z, ⟨w, hw, rfl⟩, y, hzy⟩
        have hz_pre : y ∈ inr₂ ⁻¹' (fFun '' S) := ⟨w, hw, hzy.symm⟩
        rw [hPre₂ S] at hz_pre
        obtain ⟨y', hy', _⟩ := hz_pre
        exact ⟨inr₁ y', hy', y', rfl⟩
      · rintro ⟨_, hw, y', rfl⟩; exact ⟨fFun (inr₁ y'), ⟨inr₁ y', hw, rfl⟩, y'.1, (hf_inr y').symm⟩
    have hRangeDc : IsDeltaClosed δ (Set.range fFun) := by
      rw [hRange]
      exact isDeltaClosed_union_in_canonicalAmalgam hAX₁ hX₁_dc hAX₂ hX₂_dc
    have hDc_iff : IsDeltaClosed δ (fFun '' S) ↔ IsDeltaClosed δ S :=
      ⟨isDeltaClosed_of_image_isometry hisom, isDeltaClosed_image_of_isometry hisom hRangeDc⟩
    change (IsDeltaClosed δ (fFun '' S) ∧
        ((fFun '' S ∩ Set.range inl₂).Nonempty → inl₂ ⁻¹' (fFun '' S) ∈ B₁.distinguished) ∧
        ((fFun '' S ∩ Set.range inr₂).Nonempty → inr₂ ⁻¹' (fFun '' S) ∈ B₂.distinguished)) ↔
      (IsDeltaClosed δ S ∧
        ((S ∩ Set.range inl₁).Nonempty → inl₁ ⁻¹' S ∈ (B₁.restrict X₁ hX₁).distinguished) ∧
        ((S ∩ Set.range inr₁).Nonempty → inr₁ ⁻¹' S ∈ (B₂.restrict X₂ hX₂).distinguished))
    rw [hDc_iff, hne₁, hne₂, hPre₁ S, hPre₂ S]
    rfl

@[simp]
lemma canonicalAmalgamSubEmb_inl {A B₁ B₂ : MarkedMetricSpace.{u}}
    {i₁ : MarkedMetricEmb A B₁} {i₂ : MarkedMetricEmb A B₂} {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂))
    {X₁ : Set B₁} (hX₁ : X₁ ∈ B₁.distinguished) (hAX₁ : Set.range i₁ ⊆ X₁)
    (hX₁_dc : IsDeltaClosed δ X₁)
    {X₂ : Set B₂} (hX₂ : X₂ ∈ B₂.distinguished) (hAX₂ : Set.range i₂ ⊆ X₂)
    (hX₂_dc : IsDeltaClosed δ X₂)
    (x : B₁.restrict X₁ hX₁) :
    canonicalAmalgamSubEmb hA₁ hA₂ hX₁ hAX₁ hX₁_dc hX₂ hAX₂ hX₂_dc
      (CanonicalAmalgam.inl x :
        CanonicalAmalgam
          (range_factorInclEmb_deltaClosed hA₁ hX₁ hAX₁).isGated
          (range_factorInclEmb_deltaClosed hA₂ hX₂ hAX₂).isGated
          (canonicalAmalgamBridge (factorInclEmb i₁ hX₁ hAX₁) (factorInclEmb i₂ hX₂ hAX₂))) =
      (CanonicalAmalgam.inl x.1 :
        CanonicalAmalgam hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)) := by
  rfl

@[simp]
lemma canonicalAmalgamSubEmb_inr {A B₁ B₂ : MarkedMetricSpace.{u}}
    {i₁ : MarkedMetricEmb A B₁} {i₂ : MarkedMetricEmb A B₂} {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂))
    {X₁ : Set B₁} (hX₁ : X₁ ∈ B₁.distinguished) (hAX₁ : Set.range i₁ ⊆ X₁)
    (hX₁_dc : IsDeltaClosed δ X₁)
    {X₂ : Set B₂} (hX₂ : X₂ ∈ B₂.distinguished) (hAX₂ : Set.range i₂ ⊆ X₂)
    (hX₂_dc : IsDeltaClosed δ X₂)
    (y : B₂.restrict X₂ hX₂) :
    canonicalAmalgamSubEmb hA₁ hA₂ hX₁ hAX₁ hX₁_dc hX₂ hAX₂ hX₂_dc
      (CanonicalAmalgam.inr
        (range_factorInclEmb_deltaClosed hA₁ hX₁ hAX₁).isGated
        (range_factorInclEmb_deltaClosed hA₂ hX₂ hAX₂).isGated
        (canonicalAmalgamBridge (factorInclEmb i₁ hX₁ hAX₁) (factorInclEmb i₂ hX₂ hAX₂)) y) =
      CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂) y.1 := by
  let j₁ := factorInclEmb i₁ hX₁ hAX₁
  let j₂ := factorInclEmb i₂ hX₂ hAX₂
  let hB₁ := range_factorInclEmb_deltaClosed hA₁ hX₁ hAX₁
  let hB₂ := range_factorInclEmb_deltaClosed hA₂ hX₂ hAX₂
  by_cases hy : y ∈ Set.range j₂
  · rcases hy with ⟨a, rfl⟩
    have hL : (CanonicalAmalgam.inr hB₁.isGated hB₂.isGated
        (canonicalAmalgamBridge j₁ j₂) (j₂ a)) =
        (CanonicalAmalgam.inl (j₁ a) : CanonicalAmalgam hB₁.isGated hB₂.isGated
          (canonicalAmalgamBridge j₁ j₂)) := by
      rw [CanonicalAmalgam.inr_of_mem hB₁.isGated hB₂.isGated _ ⟨a, rfl⟩,
        canonicalAmalgamBridge_symm_apply_mem]
    have hR : CanonicalAmalgam.inr hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂) (j₂ a).1 =
        (CanonicalAmalgam.inl (j₁ a).1 : CanonicalAmalgam hA₁.isGated hA₂.isGated
          (canonicalAmalgamBridge i₁ i₂)) := by
      change CanonicalAmalgam.inr hA₁.isGated hA₂.isGated _ (i₂ a) = CanonicalAmalgam.inl (i₁ a)
      rw [CanonicalAmalgam.inr_of_mem hA₁.isGated hA₂.isGated _ ⟨a, rfl⟩,
        canonicalAmalgamBridge_symm_apply_mem]
    rw [hL, hR]
    exact canonicalAmalgamSubEmb_inl hA₁ hA₂ hX₁ hAX₁ hX₁_dc hX₂ hAX₂ hX₂_dc (j₁ a)
  · have hL : CanonicalAmalgam.inr hB₁.isGated hB₂.isGated
        (canonicalAmalgamBridge j₁ j₂) y = CanonicalAmalgam.inrRest ⟨y, hy⟩ :=
      CanonicalAmalgam.inr_of_notMem hB₁.isGated hB₂.isGated _ hy
    rw [hL]; rfl

end AmalgamFunctoriality

/-! ### Right Monotonicity of `MarkedStationaryIndep` -/

section MarkedLimitMono

/-- Right monotonicity of `MarkedStationaryIndep` (`\label{prop:SIR}` (2)):
$\mathrm{Ind}(A, B, C \cup D) \implies \mathrm{Ind}(A, B, C)$. -/
theorem markedStationaryIndep_mono_right {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S)
    (hmem : ∀ {S : Set M}, S.Finite → S.Nonempty → markedClosure M S ∈ M.distinguished)
    {A B C D : Set M} (hInd : MarkedStationaryIndep hdc A B (C ∪ D)) :
    MarkedStationaryIndep hdc A B C := by
  have hInd₀ := hInd
  rcases hInd with ⟨hAfin, hBfin, hBne, hCDfin, hB, hAB, hBCD, hABCD, Φ, hΦL, hΦR⟩
  have hCfin : C.Finite := hCDfin.subset Set.subset_union_left
  have hBC : markedClosure M (B ∪ C) ∈ M.distinguished :=
    hmem (hBfin.union hCfin) (hBne.mono Set.subset_union_left)
  let i₁ := restrictInclEmb M hB hAB (markedClosure_mono Set.subset_union_right)
  let i₂ := restrictInclEmb M hB hBCD (markedClosure_mono Set.subset_union_left)
  let j₁ := restrictInclEmb M hB hAB (markedClosure_mono Set.subset_union_right)
  let j₂ := restrictInclEmb M hB hBC (markedClosure_mono Set.subset_union_left)
  have hA₁ := range_restrictInclEmb_deltaClosed_of hdc hB hAB
    (markedClosure_mono Set.subset_union_right)
  have hA₂ := range_restrictInclEmb_deltaClosed_of hdc hB hBCD
    (markedClosure_mono Set.subset_union_left)
  have hAB_sub : Set.range i₁ ⊆ Set.univ := Set.subset_univ _
  have hBC_sub_BCD : markedClosure M (B ∪ C) ⊆ markedClosure M (B ∪ (C ∪ D)) :=
    markedClosure_mono (Set.union_subset_union_right B Set.subset_union_left)
  let X₁ : Set (M.restrict (markedClosure M (A ∪ B)) hAB) := Set.univ
  let X₂ : Set (M.restrict (markedClosure M (B ∪ (C ∪ D))) hBCD) :=
    ((↑) : markedClosure M (B ∪ (C ∪ D)) → M) ⁻¹' markedClosure M (B ∪ C)
  have hX₁ : X₁ ∈ (M.restrict (markedClosure M (A ∪ B)) hAB).distinguished :=
    M.univ_mem_restrict _ hAB
  have hX₂ : X₂ ∈ (M.restrict (markedClosure M (B ∪ (C ∪ D))) hBCD).distinguished :=
    M.preimage_mem_restrict_distinguished hBCD hBC hBC_sub_BCD
  have hAX₂ : Set.range i₂ ⊆ X₂ := by
    rintro _ ⟨b, rfl⟩
    exact markedClosure_mono Set.subset_union_left b.2
  have hX₁_dc : IsDeltaClosed δ X₁ := (restrict_all_deltaClosed hdc _ hAB) _ hX₁
  have hX₂_dc : IsDeltaClosed δ X₂ := (restrict_all_deltaClosed hdc _ hBCD) _ hX₂
  let ψSub := canonicalAmalgamSubEmb hA₁ hA₂ hX₁ hAB_sub hX₁_dc hX₂ hAX₂ hX₂_dc
  let ψ₁ : MarkedMetricIso (M.restrict (markedClosure M (A ∪ B)) hAB)
      ((M.restrict (markedClosure M (A ∪ B)) hAB).restrict Set.univ hX₁) :=
    { toIsometryEquiv :=
        { toFun := fun x ↦ ⟨x, trivial⟩
          invFun := fun y ↦ y.1
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
      map_distinguished_iff S := by
        let f : M.restrict (markedClosure M (A ∪ B)) hAB →
            (M.restrict (markedClosure M (A ∪ B)) hAB).restrict Set.univ hX₁ :=
          fun x ↦ ⟨x, trivial⟩
        change Subtype.val '' (f '' S) ∈
            (M.restrict (markedClosure M (A ∪ B)) hAB).distinguished ↔
          S ∈ (M.restrict (markedClosure M (A ∪ B)) hAB).distinguished
        have hEq : Subtype.val '' (f '' S) = S := by
          ext z; exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hx,
            fun hz ↦ ⟨f z, ⟨z, hz, rfl⟩, rfl⟩⟩
        rw [hEq] }
  let ψ₂ : MarkedMetricIso (M.restrict (markedClosure M (B ∪ C)) hBC)
      ((M.restrict (markedClosure M (B ∪ (C ∪ D))) hBCD).restrict X₂ hX₂) :=
    { toIsometryEquiv :=
        { toFun := fun y ↦ ⟨⟨y.1, hBC_sub_BCD y.2⟩, y.2⟩
          invFun := fun z ↦ ⟨z.1.1, z.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
      map_distinguished_iff S := by
        let f : M.restrict (markedClosure M (B ∪ C)) hBC →
            (M.restrict (markedClosure M (B ∪ (C ∪ D))) hBCD).restrict X₂ hX₂ :=
          fun y ↦ ⟨⟨y.1, hBC_sub_BCD y.2⟩, y.2⟩
        change Subtype.val '' (Subtype.val '' (f '' S)) ∈ M.distinguished ↔
          Subtype.val '' S ∈ M.distinguished
        have hEq : Subtype.val '' (Subtype.val '' (f '' S)) = Subtype.val '' S := by
          ext z; simp only [Set.mem_image]; constructor
          · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
          · rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨f y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
        rw [hEq] }
  have hc₁ : ∀ b, ψ₁ (j₁ b) = factorInclEmb i₁ hX₁ hAB_sub b := fun _ ↦ rfl
  have hc₂ : ∀ b, ψ₂ (j₂ b) = factorInclEmb i₂ hX₂ hAX₂ b := fun _ ↦ rfl
  have hj₁_dc := range_restrictInclEmb_deltaClosed_of hdc hB hAB
    (markedClosure_mono Set.subset_union_right)
  have hj₂_dc := range_restrictInclEmb_deltaClosed_of hdc hB hBC
    (markedClosure_mono Set.subset_union_left)
  let ψCongr := canonicalAmalgamMarkedCongr hj₁_dc hj₂_dc
    (range_factorInclEmb_deltaClosed hA₁ hX₁ hAB_sub)
    (range_factorInclEmb_deltaClosed hA₂ hX₂ hAX₂)
    (.refl _) ψ₁ ψ₂ hc₁ hc₂
  let ψTotal : MarkedMetricEmb (markedClosureAmalgam hdc hB hAB hBC)
      (M.restrict (markedClosure M (A ∪ B ∪ (C ∪ D))) hABCD) :=
    (Φ.toEmb (univ_mem_canonicalAmalgamMarked i₁ i₂ hA₁ hA₂
        (M.univ_mem_restrict _ hAB) (M.univ_mem_restrict _ hBCD))).comp
      (ψSub.comp (ψCongr.toEmb (univ_mem_canonicalAmalgamMarked j₁ j₂ hj₁_dc hj₂_dc
        (M.univ_mem_restrict _ hAB) (M.univ_mem_restrict _ hBC))))
  have hψTotal_val : ∀ w : markedClosureAmalgam hdc hB hAB hBC,
      (ψTotal w).1 = markedClosureAmalgamGlue hdc hB hAB hBC w := fun w ↦ by
    rcases markedClosureAmalgam_union_eq_univ hdc hB hAB hBC w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have h1 := canonicalAmalgamMarkedCongr_inl hj₁_dc hj₂_dc
        (range_factorInclEmb_deltaClosed hA₁ hX₁ hAB_sub)
        (range_factorInclEmb_deltaClosed hA₂ hX₂ hAX₂) (.refl _) ψ₁ ψ₂ hc₁ hc₂ x
      have h2 := canonicalAmalgamSubEmb_inl hA₁ hA₂ hX₁ hAB_sub hX₁_dc hX₂ hAX₂ hX₂_dc (ψ₁ x)
      have hcomp : ψSub (ψCongr (markedClosureAmalgamInl hdc hB hAB hBC x)) =
          markedClosureAmalgamInl hdc hB hAB hBCD x := by
        change ψSub (ψCongr (CanonicalAmalgam.inl x)) = CanonicalAmalgam.inl x
        rw [h1]; exact h2
      change (Φ (ψSub (ψCongr (markedClosureAmalgamInl hdc hB hAB hBC x)))).1 = _
      rw [hcomp, hΦL x, markedClosureAmalgamGlue_inl]
    · have h1 := canonicalAmalgamMarkedCongr_inr hj₁_dc hj₂_dc
        (range_factorInclEmb_deltaClosed hA₁ hX₁ hAB_sub)
        (range_factorInclEmb_deltaClosed hA₂ hX₂ hAX₂) (.refl _) ψ₁ ψ₂ hc₁ hc₂ y
      have h2 := canonicalAmalgamSubEmb_inr hA₁ hA₂ hX₁ hAB_sub hX₁_dc hX₂ hAX₂ hX₂_dc (ψ₂ y)
      have hcomp : ψSub (ψCongr (markedClosureAmalgamInr hdc hB hAB hBC y)) =
          markedClosureAmalgamInr hdc hB hAB hBCD ⟨y.1, hBC_sub_BCD y.2⟩ := by
        change ψSub (ψCongr (CanonicalAmalgam.inr hj₁_dc.isGated hj₂_dc.isGated
            (canonicalAmalgamBridge j₁ j₂) y)) =
          CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)
            ⟨y.1, hBC_sub_BCD y.2⟩
        rw [h1]; exact h2
      change (Φ (ψSub (ψCongr (markedClosureAmalgamInr hdc hB hAB hBC y)))).1 = _
      rw [hcomp, hΦR ⟨y.1, hBC_sub_BCD y.2⟩, markedClosureAmalgamGlue_inr]
  have hRange_emb : Set.range (fun w ↦ (ψTotal w).1) ∈ M.distinguished := by
    have hr : Subtype.val '' Set.range ψTotal ∈ M.distinguished := ψTotal.range_mem_distinguished
    have hEq : Set.range (fun w ↦ (ψTotal w).1) = Subtype.val '' Set.range ψTotal := by
      ext z; exact ⟨by rintro ⟨w, rfl⟩; exact ⟨ψTotal w, ⟨w, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨w, rfl⟩⟩
    rwa [hEq]
  have hRange_eq : Set.range (fun w ↦ (ψTotal w).1) =
      markedClosure M (A ∪ B) ∪ markedClosure M (B ∪ C) := by
    rw [← markedClosureAmalgamGlue_range hdc hB hAB hBC]
    ext z; simp only [Set.mem_range]; exact exists_congr fun w ↦ by rw [hψTotal_val w]
  have hUnion : markedClosure M (A ∪ B ∪ C) =
      markedClosure M (A ∪ B) ∪ markedClosure M (B ∪ C) := by
    refine Set.Subset.antisymm ?_
      (Set.union_subset (markedClosure_mono Set.subset_union_left)
        (markedClosure_mono (Set.union_assoc A B C ▸ Set.subset_union_right)))
    refine markedClosure_subset (hRange_eq ▸ hRange_emb) ?_
    rintro z ((hz | hz) | hz)
    · exact Or.inl (subset_markedClosure _ (Or.inl hz))
    · exact Or.inl (subset_markedClosure _ (Or.inr hz))
    · exact Or.inr (subset_markedClosure _ (Or.inr hz))
  have hDist_orig := ((markedStationaryIndep_iff_dist_eq hdc hmem).mp hInd₀).2.2.2.2.2
  rw [markedStationaryIndep_iff_dist_eq hdc hmem]
  refine ⟨hAfin, hBfin, hBne, hCfin, hUnion, fun hB_dc ↦ ⟨?_, ?_⟩⟩
  · intro x hx y hy
    exact (hDist_orig hB_dc).1 x hx y (hBC_sub_BCD hy)
  · intro hB' hAB' hBC' S
    have hψ_emb := ψTotal.image_mem_distinguished_iff S
    change ((↑) : markedClosure M (A ∪ B ∪ (C ∪ D)) → M) '' (ψTotal '' S) ∈
      M.distinguished ↔ _ at hψ_emb
    have hSub : ((↑) : markedClosure M (A ∪ B ∪ (C ∪ D)) → M) '' (ψTotal '' S) =
        markedClosureAmalgamGlue hdc hB' hAB' hBC' '' S := by
      ext z; simp only [Set.mem_image]; constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, (hψTotal_val w).symm⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨ψTotal w, ⟨w, hw, rfl⟩, hψTotal_val w⟩
    rw [hSub] at hψ_emb
    exact hψ_emb.symm

lemma stationaryIndep_mono_right_aux {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    (hC₀ : IsMarkedDeltaClass δ C₀) (hfin : ∀ M ∈ C₀, Finite M)
    {A B C D : Set (markedHyperbolicLimit hC₀)} (hInd : StationaryIndep hC₀ A B (C ∪ D)) :
    StationaryIndep hC₀ A B C :=
  markedStationaryIndep_mono_right (limit_props hC₀).2.2
    (markedClosure_mem_distinguished_limit hC₀ hfin) hInd

end MarkedLimitMono

end Papers.arxiv_2502_14813
