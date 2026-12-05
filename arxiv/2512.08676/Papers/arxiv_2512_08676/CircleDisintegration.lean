module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung The Tran, "Raimi's theorem for
   manifolds with circle symmetry", arXiv:2512.08676, https://arxiv.org/abs/2512.08676.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Circle Disintegration and Probability Normalization

This module establishes product disintegration for rotation-invariant finite measures on
`AddCircle T × Y`, automatic probability normalization for measures satisfying circle-bundle
product disintegration, and equivariant disintegration from a measure-preserving circle action and
an almost-everywhere measurable trivialization `Φ : AddCircle T × Y ≃ᵐ {x : X // x ∉ N}`.

Specifically, under standard Lean axioms:
1. Any finite measure `ρ` on `AddCircle T × Y` invariant under first-factor translations
   `(θ, y) ↦ (α +ᵥ θ, y)` factors as `(@AddCircle.haarAddCircle T _).prod (ρ.map Prod.snd)`
   (`Papers.arxiv_2512_08676.prod_eq_haarAddCircle_prod_of_vadd_invariant`).
2. Any measure `μ` on `X` satisfying product disintegration against a probability measure `ν` on
   `Y` and normalized Haar measure `AddCircle.haarAddCircle` on `AddCircle (1 : ℝ)` along
   `Φ : AddCircle (1 : ℝ) × Y ≃ᵐ {x : X // x ∉ N}` is automatically a probability measure
   (`Papers.arxiv_2512_08676.isProbabilityMeasure_of_circleBundle_disint`).
3. Given a probability space `(X, μ)` with a measure-preserving family `R : AddCircle T → X → X`,
   a measurable `μ`-null set `N`, and an equivariant measurable equivalence
   `Φ : AddCircle T × Y ≃ᵐ {x : X // x ∉ N}` satisfying `(Φ (θ + α, y) : X) = R α (Φ (θ, y))`,
   the fiber marginal `ν := (μ.comap Subtype.val).map (Prod.snd ∘ Φ.symm)` is a probability
   measure and every bounded measurable `f : X → ℝ` integrates by iterated Fubini disintegration
   (`Papers.arxiv_2512_08676.integral_eq_haarAddCircle_prod_of_equivariant`).

## Main declarations

- `Papers.arxiv_2512_08676.prod_eq_haarAddCircle_prod_of_vadd_invariant`: product
  factorization of rotation-invariant finite measures on `AddCircle T × Y`.
- `Papers.arxiv_2512_08676.isProbabilityMeasure_of_circleBundle_disint`: probability
  normalization from product disintegration along `AddCircle (1 : ℝ) × Y ≃ᵐ {x : X // x ∉ N}`.
- `Papers.arxiv_2512_08676.integral_eq_haarAddCircle_prod_of_equivariant`: fiber probability
  measure and iterated integral disintegration from an equivariant measurable equivalence.

## Source correspondence

- `Raimi_s_theorem__1_.tex`, Section 2: circle-bundle equivariance, product disintegration, and
  automatic probability normalization of `(X, μ)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_08676

open Function MeasureTheory Set
open scoped ENNReal MeasureTheory Pointwise

/-- If a finite measure `ρ` on `AddCircle T × Y` is invariant under first-factor translations
`(θ, y) ↦ (α +ᵥ θ, y)` for all `α : AddCircle T`, then `ρ` equals the product of normalized Haar
measure `AddCircle.haarAddCircle` and the second-coordinate marginal `ρ.map Prod.snd`. -/
theorem prod_eq_haarAddCircle_prod_of_vadd_invariant (T : ℝ) [Fact (0 < T)]
    {Y : Type*} [MeasurableSpace Y] (ρ : Measure (AddCircle T × Y)) [IsFiniteMeasure ρ]
    (h_inv : ∀ α : AddCircle T, ρ.map (Prod.map (α +ᵥ ·) id) = ρ) :
    ρ = (@AddCircle.haarAddCircle T _).prod (ρ.map Prod.snd) := by
  have hsnd_fin : IsFiniteMeasure (ρ.map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ]; exact measure_lt_top ρ _⟩
  symm
  refine Measure.prod_eq fun A B hA hB ↦ ?_
  let μB : Measure (AddCircle T) := (ρ.restrict (Set.univ ×ˢ B)).map Prod.fst
  have hμB_fin : IsFiniteMeasure μB :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; exact measure_lt_top _ _⟩
  have hμB_inv : μB.IsAddLeftInvariant := by
    refine ⟨fun α ↦ ?_⟩
    ext S hS
    have hαS : MeasurableSet ((α + ·) ⁻¹' S) := (measurable_const_add α) hS
    rw [Measure.map_apply (measurable_const_add α) hS,
      Measure.map_apply measurable_fst hαS,
      Measure.map_apply measurable_fst hS,
      Measure.restrict_apply' (MeasurableSet.univ.prod hB),
      Measure.restrict_apply' (MeasurableSet.univ.prod hB)]
    have hpre₁ : Prod.fst ⁻¹' ((α + ·) ⁻¹' S) ∩ Set.univ ×ˢ B =
        Prod.map (α +ᵥ ·) id ⁻¹' (S ×ˢ B) := by
      ext ⟨θ, y⟩
      simp [vadd_eq_add]
    have hpre₂ : Prod.fst ⁻¹' S ∩ Set.univ ×ˢ B = S ×ˢ B := by
      ext ⟨θ, y⟩
      simp
    have hmeas_map : Measurable (Prod.map (α +ᵥ ·) (id : Y → Y)) :=
      (measurable_const_add α).prodMap measurable_id
    rw [hpre₁, hpre₂, ← Measure.map_apply hmeas_map (hS.prod hB), h_inv α]
  have hsmul := Measure.isAddLeftInvariant_eq_smul μB (@AddCircle.haarAddCircle T _)
  have huniv :
      (Measure.addHaarScalarFactor μB (@AddCircle.haarAddCircle T _) : ℝ≥0∞) =
        (ρ.map Prod.snd) B := by
    have heval := congrArg (fun ν : Measure (AddCircle T) ↦ ν Set.univ) hsmul
    simp only [Measure.coe_nnreal_smul_apply, measure_univ, mul_one] at heval
    have hμB_univ : μB Set.univ = (ρ.map Prod.snd) B := by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ,
        Measure.restrict_apply' (MeasurableSet.univ.prod hB),
        Measure.map_apply measurable_snd hB]
      congr 1
      ext ⟨θ, y⟩
      simp
    exact heval.symm.trans hμB_univ
  have hμB_A : μB A = ρ (A ×ˢ B) := by
    rw [Measure.map_apply measurable_fst hA,
      Measure.restrict_apply' (MeasurableSet.univ.prod hB)]
    congr 1
    ext ⟨θ, y⟩
    simp
  have hevalA := congrArg (fun ν : Measure (AddCircle T) ↦ ν A) hsmul
  simp only [Measure.coe_nnreal_smul_apply] at hevalA
  rw [← hμB_A, hevalA, huniv, mul_comm]

/-- Any measure `μ` on `X` satisfying product disintegration against a probability measure `ν` on
`Y` and normalized Haar measure `AddCircle.haarAddCircle` on `AddCircle (1 : ℝ)` along
`Φ : AddCircle (1 : ℝ) × Y ≃ᵐ {x : X // x ∉ N}` is automatically a probability measure, proved by
evaluating the disintegration identity on the constant function `1`. -/
theorem isProbabilityMeasure_of_circleBundle_disint {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν]
    {N : Set X} (Φ : AddCircle (1 : ℝ) × Y ≃ᵐ {x : X // x ∉ N})
    (h_disint : ∀ f : X → ℝ, Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
      ∫ x, f x ∂μ =
        ∫ θ, ∫ y, f (Φ (θ, y)) ∂ν ∂(@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)) :
    IsProbabilityMeasure μ := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hint := h_disint (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩
  simp only [integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ,
    ENNReal.toReal_one] at hint
  refine ⟨?_⟩
  have hne_top : μ Set.univ ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at hint
    norm_num at hint
  rw [← ENNReal.ofReal_toReal hne_top, hint, ENNReal.ofReal_one]

private lemma comap_subtype_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A : Set X} (hA : MeasurableSet A) {U : Set {x : X // x ∈ A}} (hU : MeasurableSet U) :
    (μ.comap (Subtype.val : {x : X // x ∈ A} → X)) U = μ (Subtype.val '' U) := by
  have hemb := MeasurableEmbedding.subtype_coe hA
  have himg_meas : MeasurableSet (Subtype.val '' U) := hemb.measurableSet_image.mpr hU
  have h1 :=
    congrArg (fun κ : Measure X ↦ κ (Subtype.val '' U)) (map_comap_subtype_coe hA μ)
  rw [Measure.map_apply measurable_subtype_coe himg_meas,
    Set.preimage_image_eq U Subtype.val_injective,
    Measure.restrict_apply himg_meas,
    Set.inter_eq_self_of_subset_left (Subtype.coe_image_subset A U)] at h1
  exact h1

private lemma comap_subtype_notMem_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {N : Set X} (hN : MeasurableSet N) {U : Set {x : X // x ∉ N}} (hU : MeasurableSet U) :
    (μ.comap (Subtype.val : {x : X // x ∉ N} → X)) U = μ (Subtype.val '' U) :=
  comap_subtype_apply μ hN.compl hU

private lemma map_subtype_comap_eq_self {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {N : Set X} (hN_meas : MeasurableSet N) (hN_zero : μ N = 0) :
    (μ.comap (Subtype.val : {x : X // x ∉ N} → X)).map Subtype.val = μ := by
  ext S hS
  rw [Measure.map_apply measurable_subtype_coe hS,
    comap_subtype_notMem_apply μ hN_meas (measurable_subtype_coe hS)]
  have himg : (Subtype.val : {x : X // x ∉ N} → X) '' (Subtype.val ⁻¹' S) = S \ N := by
    ext x
    exact ⟨fun ⟨u, hu, hux⟩ ↦ ⟨hux ▸ hu, hux ▸ u.2⟩,
      fun ⟨hxS, hxN⟩ ↦ ⟨⟨x, hxN⟩, hxS, rfl⟩⟩
  rw [himg, measure_sdiff_null hN_zero]

private lemma map_symm_comap_vadd_invariant {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {T : ℝ} (μ : Measure X) {R : AddCircle T → X → X}
    (hR_mp : ∀ α, MeasurePreserving (R α) μ μ)
    {N : Set X} (hN_meas : MeasurableSet N) (hN_zero : μ N = 0)
    (Φ : AddCircle T × Y ≃ᵐ {x : X // x ∉ N})
    (h_equiv : ∀ θ α y, (Φ (α +ᵥ θ, y) : X) = R α (Φ (θ, y))) (α : AddCircle T) :
    ((μ.comap Subtype.val).map Φ.symm).map (Prod.map (α +ᵥ ·) id) =
      (μ.comap Subtype.val).map Φ.symm := by
  have hemb_sub := MeasurableEmbedding.subtype_coe hN_meas.compl
  have hemb_Φ := Φ.measurableEmbedding
  have hmeas_Tα : Measurable (Prod.map (α +ᵥ ·) (id : Y → Y)) :=
    (measurable_const_add α).prodMap measurable_id
  ext E hE
  rw [Measure.map_apply hmeas_Tα hE, Measure.map_apply Φ.symm.measurable (hmeas_Tα hE),
    Measure.map_apply Φ.symm.measurable hE,
    comap_subtype_notMem_apply μ hN_meas (Φ.symm.measurable (hmeas_Tα hE)),
    comap_subtype_notMem_apply μ hN_meas (Φ.symm.measurable hE)]
  have hpre_eq : ∀ S : Set (AddCircle T × Y), Φ.symm ⁻¹' S = Φ '' S := fun S ↦ by
    ext u
    simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hu ↦ ⟨Φ.symm u, hu, Φ.apply_symm_apply u⟩,
      fun ⟨p, hp, hpu⟩ ↦ hpu ▸ (Φ.symm_apply_apply p).symm ▸ hp⟩
  rw [hpre_eq, hpre_eq]
  have hT_pre : Prod.map (α +ᵥ ·) (id : Y → Y) ⁻¹' E =
      Prod.map ((-α) +ᵥ ·) (id : Y → Y) '' E := by
    ext ⟨θ, y⟩
    simp only [Prod.map_apply, id_eq, Set.mem_preimage, Set.mem_image, Prod.exists,
      Prod.mk.injEq, exists_eq_right_right, vadd_eq_add]
    exact ⟨fun h ↦ ⟨α + θ, h, neg_add_cancel_left α θ⟩,
      fun ⟨θ', hθ', h_eq⟩ ↦ by rwa [← h_eq, add_neg_cancel_left]⟩
  rw [hT_pre]
  let A : Set X := Subtype.val '' (Φ '' (Prod.map ((-α) +ᵥ ·) id '' E))
  let B : Set X := Subtype.val '' (Φ '' E)
  have hB_meas : MeasurableSet B :=
    hemb_sub.measurableSet_image.mpr (hemb_Φ.measurableSet_image.mpr hE)
  have hA_sub : A ⊆ R α ⁻¹' B := by
    rintro _ ⟨_, ⟨p', ⟨⟨θ, y⟩, hE_mem, hp'⟩, rfl⟩, rfl⟩
    rw [← hp']
    change R α (Φ ((-α) +ᵥ θ, y) : X) ∈ B
    rw [← h_equiv ((-α) +ᵥ θ) α y]
    have hcancel : α +ᵥ ((-α) +ᵥ θ) = θ := by
      simp [vadd_eq_add]
    rw [hcancel]
    exact ⟨Φ (θ, y), ⟨(θ, y), hE_mem, rfl⟩, rfl⟩
  have hpre_sub : R α ⁻¹' B ⊆ A ∪ N := by
    intro x hx
    by_cases hxN : x ∈ N
    · exact Or.inr hxN
    · left
      let u : {z : X // z ∉ N} := ⟨x, hxN⟩
      obtain ⟨⟨θ', y'⟩, hΦu⟩ := Φ.surjective u
      have hx_eq : (Φ (θ', y') : X) = x := congrArg Subtype.val hΦu
      rcases hx with ⟨_, ⟨⟨θ, y⟩, hE_mem, rfl⟩, hRx⟩
      have heq_X : (Φ (α +ᵥ θ', y') : X) = (Φ (θ, y) : X) := by
        rw [h_equiv θ' α y', hx_eq]
        exact hRx.symm
      have heq_pair : (α +ᵥ θ', y') = (θ, y) := Φ.injective (Subtype.ext heq_X)
      have hθ' : θ' = (-α) +ᵥ θ := by
        have h1 : α + θ' = θ := congrArg Prod.fst heq_pair
        simp only [vadd_eq_add]
        rw [← h1, neg_add_cancel_left]
      have hy' : y' = y := congrArg Prod.snd heq_pair
      refine ⟨Φ (θ', y'), ⟨(θ', y'), ⟨(θ, y), hE_mem, ?_⟩, rfl⟩, hx_eq⟩
      simp [Prod.map_apply, hθ', hy']
  have hμ_pre : μ (R α ⁻¹' B) = μ B :=
    (hR_mp α).measure_preimage hB_meas.nullMeasurableSet
  have hle₁ : μ A ≤ μ B := hμ_pre ▸ measure_mono hA_sub
  have hle₂ : μ B ≤ μ A := by
    calc
      μ B = μ (R α ⁻¹' B) := hμ_pre.symm
      _ ≤ μ (A ∪ N) := measure_mono hpre_sub
      _ ≤ μ A + μ N := measure_union_le A N
      _ = μ A := by rw [hN_zero, add_zero]
  exact le_antisymm hle₁ hle₂

private lemma map_symm_comap_eq_haarAddCircle_prod {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {T : ℝ} [Fact (0 < T)]
    (μ : Measure X) [IsProbabilityMeasure μ] {R : AddCircle T → X → X}
    (hR_mp : ∀ α, MeasurePreserving (R α) μ μ)
    {N : Set X} (hN_meas : MeasurableSet N) (hN_zero : μ N = 0)
    (Φ : AddCircle T × Y ≃ᵐ {x : X // x ∉ N})
    (h_equiv : ∀ θ α y, (Φ (α +ᵥ θ, y) : X) = R α (Φ (θ, y))) :
    (μ.comap Subtype.val).map Φ.symm =
      (@AddCircle.haarAddCircle T _).prod
        ((μ.comap Subtype.val).map (Prod.snd ∘ Φ.symm)) := by
  have hmap_sub := map_subtype_comap_eq_self μ hN_meas hN_zero
  have hcomap_univ : (μ.comap (Subtype.val : {x : X // x ∉ N} → X)) Set.univ = 1 := by
    have hu := congrArg (fun ν : Measure X ↦ ν Set.univ) hmap_sub
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
      measure_univ (μ := μ)] at hu
    exact hu
  have hfin_ρ : IsFiniteMeasure ((μ.comap Subtype.val).map Φ.symm) :=
    ⟨by
      rw [Measure.map_apply Φ.symm.measurable MeasurableSet.univ, Set.preimage_univ,
        hcomap_univ]
      exact ENNReal.one_lt_top⟩
  have hprod := prod_eq_haarAddCircle_prod_of_vadd_invariant T
    ((μ.comap Subtype.val).map Φ.symm)
    (map_symm_comap_vadd_invariant μ hR_mp hN_meas hN_zero Φ h_equiv)
  rwa [Measure.map_map measurable_snd Φ.symm.measurable] at hprod

/-- Given a probability space `(X, μ)` with a measure-preserving family
`R : AddCircle T → X → X`, a measurable null set `N`, and an equivariant measurable isomorphism
`Φ : AddCircle T × Y ≃ᵐ {x : X // x ∉ N}` satisfying `(Φ (θ + α, y) : X) = R α (Φ (θ, y))`,
the second-factor marginal `ν := (μ.comap Subtype.val).map (Prod.snd ∘ Φ.symm)` is a probability
measure and every bounded measurable `f : X → ℝ` integrates via product disintegration against
`AddCircle.haarAddCircle` and `ν`. -/
theorem integral_eq_haarAddCircle_prod_of_equivariant {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {T : ℝ} [Fact (0 < T)]
    (μ : Measure X) [IsProbabilityMeasure μ] (R : AddCircle T → X → X)
    (hR_mp : ∀ α, MeasurePreserving (R α) μ μ)
    {N : Set X} (hN_meas : MeasurableSet N) (hN_zero : μ N = 0)
    (Φ : AddCircle T × Y ≃ᵐ {x : X // x ∉ N})
    (h_equiv : ∀ θ α y, (Φ (θ + α, y) : X) = R α (Φ (θ, y))) :
    IsProbabilityMeasure ((μ.comap Subtype.val).map (Prod.snd ∘ Φ.symm)) ∧
      ∀ f : X → ℝ, Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
        ∫ x, f x ∂μ =
          ∫ θ, ∫ y, f (Φ (θ, y))
            ∂((μ.comap Subtype.val).map (Prod.snd ∘ Φ.symm))
            ∂(@AddCircle.haarAddCircle T _) := by
  have hmap_sub := map_subtype_comap_eq_self μ hN_meas hN_zero
  have hcomap_univ : (μ.comap (Subtype.val : {x : X // x ∉ N} → X)) Set.univ = 1 := by
    have hu := congrArg (fun κ : Measure X ↦ κ Set.univ) hmap_sub
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
      measure_univ (μ := μ)] at hu
    exact hu
  have hprob_ν : IsProbabilityMeasure ((μ.comap Subtype.val).map (Prod.snd ∘ Φ.symm)) :=
    ⟨by
      rw [Measure.map_apply (measurable_snd.comp Φ.symm.measurable) MeasurableSet.univ,
        Set.preimage_univ, hcomap_univ]⟩
  refine ⟨hprob_ν, fun f hf_meas ⟨C, hC⟩ ↦ ?_⟩
  have h_equiv_vadd : ∀ θ α y, (Φ (α +ᵥ θ, y) : X) = R α (Φ (θ, y)) := by
    intro θ α y
    rw [vadd_eq_add, add_comm]
    exact h_equiv θ α y
  have hprod :=
    map_symm_comap_eq_haarAddCircle_prod μ hR_mp hN_meas hN_zero Φ h_equiv_vadd
  have hmeas_comp :
      Measurable (Subtype.val ∘ (Φ : AddCircle T × Y → {x : X // x ∉ N})) :=
    measurable_subtype_coe.comp Φ.measurable
  have hμ_eq :
      (((@AddCircle.haarAddCircle T _).prod
        ((μ.comap Subtype.val).map (Prod.snd ∘ Φ.symm))).map
        (Subtype.val ∘ (Φ : AddCircle T × Y → {x : X // x ∉ N}))) = μ := by
    rw [← hprod, Measure.map_map hmeas_comp Φ.symm.measurable]
    have hcomp :
        (Subtype.val ∘ (Φ : AddCircle T × Y → {x : X // x ∉ N})) ∘ Φ.symm = Subtype.val := by
      ext u
      simp
    rw [hcomp, hmap_sub]
  conv_lhs => rw [← hμ_eq]
  rw [integral_map hmeas_comp.aemeasurable hf_meas.aestronglyMeasurable]
  have hint :
      Integrable (fun p : AddCircle T × Y ↦ f (Φ p))
        ((@AddCircle.haarAddCircle T _).prod
          ((μ.comap Subtype.val).map (Prod.snd ∘ Φ.symm))) :=
    Integrable.of_bound (hf_meas.comp hmeas_comp).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p ↦ hC (Φ p))
  exact integral_prod (fun p : AddCircle T × Y ↦ f (Φ p)) hint

end Papers.arxiv_2512_08676
