module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Howard W.
   Levinson, "Coloring graphs as complete graph invariants", arXiv:2504.20978,
   https://arxiv.org/abs/2504.20978, DOI: https://doi.org/10.1016/j.disc.2026.115245. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20978.LabeledLinkGraph
public import Papers.arxiv_2504_20978.Partition
public import Papers.arxiv_2504_20978.Subgraphs

import Mathlib.Data.Fintype.Card

/-!
# Partition Transfer to `G'` and Labeled Link Graph Edge Transport

This module formalizes Algorithm 2 isomorphism transport, partition transfer to `G'`
(`lem:partition-G'`: `lem_partition_G'`), and hypercube edge-label transport between `L_{[α]}`
(`HasLLGEdgeLabel`) and `L'_{[α]}` (`HasLLGPrimeEdgeLabel`) from Shamil Asgarli, Sara Krehbiel,
and Howard W. Levinson, "Coloring graphs as complete graph invariants" (`arXiv:2504.20978`,
`paper.tex:1090-1102, 1475-1671`):

1. **Algorithm 2 isomorphism transport**: `isHypercubeExtension_iso_iff`,
   `isConsistentHypercubeAntipode_iso_iff`, and `isValidAlg2Partition_iso_iff`.
2. **Hypercube evaluation and constant free-color transport**:
   `recoloringGraph_hypercube_eval_of_embed`, `freeColorTransport`, `freeColorTransport_eq`,
   `freeColorTransport_mem_freeColors`, `iso_recolorVertex_eq_freeColorTransport`,
   `freeColorTransport_injective`, and `freeColorTransport_notMem_range`.
3. **Partition transfer to `G'` (`lem:partition-G'`)**: `compColorClass_const_of_iso`,
   `iso_subgraphEmbed_eq_iff`, and `lem_partition_G'`.
4. **Hypercube edge-label transport**: `hasLLGPrimeEdgeLabel_symm`, `hasLLGPrimeEdgeLabel_unique`,
   `hasLLGPrimeEdgeLabel_of_hasLLGEdgeLabel`, `hasLLGPrimeEdgeLabel_exists_of_adj`,
   `hypercube_to_part_change`, `same_free_color_in_G'`, `diff_free_color_in_G'`,
   `same_part_diff_free_color_in_G'`, and `cross_comp_disjoint_in_G'`.

All results are formalised under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_20978

open SimpleGraph

/-! ### 1. Algorithm 2 Isomorphism Transport -/

section Alg2IsoTransport

variable {U₁ U₂ : Type*} {C₁ : SimpleGraph U₁} {C₂ : SimpleGraph U₂}

private def equivImage {α β : Type*} (e : α ≃ β) (S : Set α) : S ≃ (e '' S : Set β) where
  toFun x := ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨e.symm y.1, by
    rcases y.2 with ⟨x, hx, hxy⟩
    simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

private def indexedHypercubeCongr {S₁ S₂ : Type*} (e : S₁ ≃ S₂) :
    indexedHypercubeGraph S₁ ≃g indexedHypercubeGraph S₂ where
  toFun f := f ∘ e.symm
  invFun g := g ∘ e
  left_inv f := funext fun _ ↦ by simp
  right_inv g := funext fun _ ↦ by simp
  map_rel_iff' {f₁ f₂} := by
    simp only [indexedHypercubeGraph_adj, ne_eq]
    constructor
    · rintro ⟨j, hj, hother⟩
      refine ⟨e.symm j, hj, fun i hi ↦ ?_⟩
      simpa using hother (e i) (fun h ↦ hi (by rw [← h, Equiv.symm_apply_apply]))
    · rintro ⟨i, hi, hother⟩
      refine ⟨e i, by simpa using hi, fun j hj ↦ ?_⟩
      exact hother (e.symm j) fun h ↦ hj (by rw [← h, Equiv.apply_symm_apply])

private lemma isPartition_image_iff {α β : Type*} (e : α ≃ β) (P : Set (Set α)) :
    Setoid.IsPartition ((fun S : Set α ↦ e '' S) '' P) ↔ Setoid.IsPartition P := by
  simp only [Setoid.IsPartition, Set.mem_image, not_exists, not_and]
  constructor
  · rintro ⟨hne, hex⟩
    refine ⟨fun hP ↦ hne ∅ hP (Set.image_empty _), fun a ↦ ?_⟩
    obtain ⟨S', ⟨⟨S, hS, rfl⟩, ha⟩, huniq⟩ := hex (e a)
    refine ⟨S, ⟨hS, e.injective.mem_set_image.mp ha⟩, fun T ⟨hT, haT⟩ ↦ ?_⟩
    have hEq := huniq (e '' T) ⟨⟨T, hT, rfl⟩, ⟨a, haT, rfl⟩⟩
    exact Set.image_injective.mpr e.injective hEq
  · rintro ⟨hne, hex⟩
    refine ⟨fun S hS hEq ↦ hne (Set.image_eq_empty.mp hEq ▸ hS), fun b ↦ ?_⟩
    obtain ⟨S, ⟨hS, haS⟩, huniq⟩ := hex (e.symm b)
    refine ⟨e '' S, ⟨⟨S, hS, rfl⟩, ⟨e.symm b, haS, e.apply_symm_apply b⟩⟩, ?_⟩
    rintro T' ⟨⟨T, hT, rfl⟩, ⟨a, haT, hab⟩⟩
    have ha' : e.symm b ∈ T := by simpa [← hab] using haT
    exact congrArg (Set.image e) (huniq T ⟨hT, ha'⟩)

private lemma isConsistentHypercubeAntipode_congr {U : Type*} {C : SimpleGraph U}
    {S₁ S₂ : Type*} (eS : S₁ ≃ S₂) (Q : indexedHypercubeGraph S₂ ↪g C) :
    IsConsistentHypercubeAntipode C ((indexedHypercubeCongr eS).toRelEmbedding.trans Q) ↔
      IsConsistentHypercubeAntipode C Q := by
  rw [isConsistentHypercubeAntipode_def, isConsistentHypercubeAntipode_def]
  have ht : ((indexedHypercubeCongr eS).toRelEmbedding.trans Q) (fun _ ↦ true) =
      Q (fun _ ↦ true) := rfl
  rw [ht]
  refine and_congr Iff.rfl ⟨fun ⟨comp', s', hs'⟩ ↦ ⟨comp', s', ?_⟩,
    fun ⟨comp', s', hs'⟩ ↦ ⟨comp', s', ?_⟩⟩
  · intro v₂ f₂ hfv hother
    let f₁ : S₁ → Bool := f₂ ∘ eS
    have hfv₁ : f₁ (eS.symm v₂) = false := by simp [f₁, hfv]
    have hother₁ : ∀ w₁ : S₁, w₁ ≠ eS.symm v₂ → f₁ w₁ = true := fun w₁ hw₁ ↦
      hother (eS w₁) fun h ↦ hw₁ (eS.eq_symm_apply.mpr h)
    obtain ⟨u, hu⟩ := hs' (eS.symm v₂) f₁ hfv₁ hother₁
    have hfeq : (indexedHypercubeCongr eS) f₁ = f₂ :=
      funext fun x ↦ congrArg f₂ (eS.apply_symm_apply x)
    change Q ((indexedHypercubeCongr eS) f₁) = (s'.1 u).1.1 at hu
    rw [hfeq] at hu
    exact ⟨u, hu⟩
  · intro v₁ f₁ hfv hother
    let f₂ : S₂ → Bool := f₁ ∘ eS.symm
    have hfv₂ : f₂ (eS v₁) = false := by simp [f₂, hfv]
    have hother₂ : ∀ w₂ : S₂, w₂ ≠ eS v₁ → f₂ w₂ = true := fun w₂ hw₂ ↦
      hother (eS.symm w₂) fun h ↦ hw₂ (eS.symm_apply_eq.mp h)
    exact hs' (eS v₁) f₂ hfv₂ hother₂

theorem isConsistentHypercubeAntipode_iso_iff (e : C₁ ≃g C₂) {S : Type*}
    (Q : indexedHypercubeGraph S ↪g C₁) :
    IsConsistentHypercubeAntipode C₂ (Q.trans e.toRelEmbedding) ↔
      IsConsistentHypercubeAntipode C₁ Q := by
  rw [isConsistentHypercubeAntipode_def, isConsistentHypercubeAntipode_def]
  change IsAbstractLinkVertex C₂ (e (Q (fun _ ↦ true))) ∧ _ ↔ _
  rw [isAbstractLinkVertex_iso_iff e (Q (fun _ ↦ true))]
  refine and_congr Iff.rfl ?_
  let isoR := reconstructedGraphAtIso e (Q (fun _ ↦ true))
  constructor
  · rintro ⟨comp₂, s₂, hs₂⟩
    obtain ⟨comp₁, rfl⟩ := isoR.connectedComponentEquiv.surjective comp₂
    let sEquiv : ↥comp₁ ≃ ↥(isoR.connectedComponentEquiv comp₁) :=
      ConnectedComponent.isoEquivSupp isoR comp₁
    let t₁ := (validColorSelectionEquiv e (Q (fun _ ↦ true)) comp₁).symm s₂
    refine ⟨comp₁, t₁, ?_⟩
    intro v f hfv hother
    obtain ⟨u₂, hu₂⟩ := hs₂ v f hfv hother
    let u₁ : ↥comp₁ := sEquiv.symm u₂
    refine ⟨u₁, ?_⟩
    have hval : (t₁.1 u₁).1.1 = e.symm (s₂.1 (sEquiv u₁)).1.1 :=
      validColorSelectionEquiv_symm_apply_val e (Q (fun _ ↦ true)) comp₁ s₂ u₁
    have hu_eq : sEquiv u₁ = u₂ := sEquiv.apply_symm_apply u₂
    have hs₂_eq : (s₂.1 (sEquiv u₁)).1.1 = e (Q f) :=
      (congrArg (fun w ↦ (s₂.1 w).1.1) hu_eq).trans hu₂.symm
    change Q f = (t₁.1 u₁).1.1
    rw [hval, hs₂_eq, RelIso.symm_apply_apply]
  · rintro ⟨comp₁, s₁, hs₁⟩
    let comp₂ := isoR.connectedComponentEquiv comp₁
    let sEquiv : ↥comp₁ ≃ ↥comp₂ := ConnectedComponent.isoEquivSupp isoR comp₁
    let t₂ := validColorSelectionEquiv e (Q (fun _ ↦ true)) comp₁ s₁
    refine ⟨comp₂, t₂, ?_⟩
    intro v f hfv hother
    obtain ⟨u₁, hu₁⟩ := hs₁ v f hfv hother
    let u₂ : ↥comp₂ := sEquiv u₁
    refine ⟨u₂, ?_⟩
    have hval : (t₂.1 u₂).1.1 = e (s₁.1 (sEquiv.symm u₂)).1.1 :=
      validColorSelectionEquiv_apply_val e (Q (fun _ ↦ true)) comp₁ s₁ u₂
    have hu_eq : sEquiv.symm u₂ = u₁ := sEquiv.symm_apply_apply u₁
    change e (Q f) = (t₂.1 u₂).1.1
    rw [hval, congrArg (fun w ↦ e (s₁.1 w).1.1) hu_eq, ← hu₁]

theorem isHypercubeExtension_iso_iff (e : C₁ ≃g C₂) (α : U₁)
    (comp : (reconstructedGraphAt C₁ α).ConnectedComponent)
    (s : ValidColorSelection C₁ α comp) (S : Set ↥comp)
    (Q : indexedHypercubeGraph S ↪g C₁)
    (Q' : indexedHypercubeGraph
      (ConnectedComponent.isoEquivSupp (reconstructedGraphAtIso e α) comp '' S : Set _) ↪g C₂)
    (hQ' : ∀ g, Q' g = e (Q fun x ↦ g ⟨ConnectedComponent.isoEquivSupp
      (reconstructedGraphAtIso e α) comp x.1, x.1, x.2, rfl⟩)) :
    IsHypercubeExtension C₂ (e α) (validColorSelectionEquiv e α comp s)
        (ConnectedComponent.isoEquivSupp (reconstructedGraphAtIso e α) comp '' S) Q' ↔
      IsHypercubeExtension C₁ α s S Q := by
  let sEquiv := ConnectedComponent.isoEquivSupp (reconstructedGraphAtIso e α) comp
  rw [isHypercubeExtension_def, isHypercubeExtension_def]
  have hQ'_comp : ∀ g : (sEquiv '' S : Set _) → Bool,
      Q' g = e (Q (g ∘ equivImage sEquiv S)) := hQ'
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨e.injective ?_, fun v f hfv hother ↦ ?_⟩
    · rw [hQ'_comp, Function.comp_def] at h0
      exact h0
    · let v' := equivImage sEquiv S v
      let f' : (sEquiv '' S : Set _) → Bool := f ∘ (equivImage sEquiv S).symm
      have hf'v : f' v' = true := by simp [f', v', hfv]
      have hf'o : ∀ w' : (sEquiv '' S : Set _), w' ≠ v' → f' w' = false := fun w' hw' ↦
        hother ((equivImage sEquiv S).symm w') fun h ↦
          hw' ((equivImage sEquiv S).symm.injective (by simpa [v'] using h))
      have hres := h1 v' f' hf'v hf'o
      have hf_eq : f' ∘ equivImage sEquiv S = f := funext fun x ↦ by simp [f']
      rw [hQ'_comp, hf_eq, validColorSelectionEquiv_apply_val] at hres
      have hsymm : (ConnectedComponent.isoEquivSupp
          (reconstructedGraphAtIso e α) comp).symm v'.1 = v.1 :=
        sEquiv.symm_apply_apply v.1
      exact (e.injective hres).trans (congrArg (fun u : ↥comp ↦ (s.1 u).1.1) hsymm)
  · rintro ⟨h0, h1⟩
    refine ⟨?_, fun v' f' hf'v hf'o ↦ ?_⟩
    · rw [hQ'_comp, Function.comp_def]
      exact congrArg e h0
    · let v := (equivImage sEquiv S).symm v'
      let f := f' ∘ equivImage sEquiv S
      have hfv : f v = true := by simp [f, v, hf'v]
      have hfo : ∀ w : S, w ≠ v → f w = false := fun w hw ↦
        hf'o (equivImage sEquiv S w) fun h ↦
          hw ((equivImage sEquiv S).injective (by simpa [v] using h))
      have hres := h1 v f hfv hfo
      rw [hQ'_comp, validColorSelectionEquiv_apply_val]
      have hv_eq : sEquiv.symm v'.1 = v.1 := rfl
      rw [hv_eq]
      exact congrArg e hres

theorem isValidAlg2Partition_iso_iff (e : C₁ ≃g C₂) (α : U₁)
    (comp : (reconstructedGraphAt C₁ α).ConnectedComponent)
    (s : ValidColorSelection C₁ α comp) (P : Set (Set ↥comp)) :
    let isoR := reconstructedGraphAtIso e α
    let sEquiv := ConnectedComponent.isoEquivSupp isoR comp
    IsValidAlg2Partition C₂ (e α) (isoR.connectedComponentEquiv comp)
        (validColorSelectionEquiv e α comp s)
        ((fun S : Set ↥comp ↦ sEquiv '' S) '' P) ↔
      IsValidAlg2Partition C₁ α comp s P := by
  intro isoR sEquiv
  rw [isValidAlg2Partition_def, isValidAlg2Partition_def]
  have hpart : Setoid.IsPartition ((fun S : Set ↥comp ↦ sEquiv '' S) '' P) ↔
      Setoid.IsPartition P := isPartition_image_iff sEquiv P
  have hncard : ((fun S : Set ↥comp ↦ sEquiv '' S) '' P).ncard = P.ncard :=
    Set.ncard_image_of_injective P (Set.image_injective.mpr sEquiv.injective)
  have hcongr : comp.toSimpleGraph ≃g (isoR.connectedComponentEquiv comp).toSimpleGraph :=
    isoR.induce (by
      refine ⟨fun v hv ↦ ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hv,
        isoR.injective.injOn, fun w hw ↦ ⟨isoR.symm w, ?_, isoR.apply_symm_apply w⟩⟩
      exact ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hw)
  have hchr : (isoR.connectedComponentEquiv comp).toSimpleGraph.chromaticNumber =
      comp.toSimpleGraph.chromaticNumber :=
    (chromaticNumber_congr hcongr).symm
  rw [hpart, hncard, hchr]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h S hS
    obtain ⟨Q', hExt', hAnt'⟩ := h (sEquiv '' S) ⟨S, hS, rfl⟩
    let Q₀ : indexedHypercubeGraph (sEquiv '' S : Set _) ↪g C₁ := Q'.trans e.symm.toRelEmbedding
    let Q : indexedHypercubeGraph S ↪g C₁ :=
      (indexedHypercubeCongr (equivImage sEquiv S)).toRelEmbedding.trans Q₀
    have hQ'_eq : ∀ g : (sEquiv '' S : Set _) → Bool,
        Q' g = e (Q fun x ↦ g ⟨sEquiv x.1, x.1, x.2, rfl⟩) := by
      intro g
      have hcomp : (fun x : S ↦ g ⟨sEquiv x.1, x.1, x.2, rfl⟩) ∘ (equivImage sEquiv S).symm =
          g := by
        ext y
        simp [equivImage]
      change Q' g = e (e.symm (Q' ((fun x ↦ g ⟨sEquiv x.1, x.1, x.2, rfl⟩) ∘
        (equivImage sEquiv S).symm)))
      rw [hcomp, RelIso.apply_symm_apply]
    refine ⟨Q, (isHypercubeExtension_iso_iff e α comp s S Q Q' hQ'_eq).mp hExt', ?_⟩
    have hAnt₀ : IsConsistentHypercubeAntipode C₁ Q₀ := by
      rw [← isConsistentHypercubeAntipode_iso_iff e Q₀]
      have heq : Q₀.trans e.toRelEmbedding = Q' := by
        ext f
        simp [Q₀]
      rwa [heq]
    exact (isConsistentHypercubeAntipode_congr (equivImage sEquiv S) Q₀).mpr hAnt₀
  · intro h S' hS'
    obtain ⟨S, hS, rfl⟩ := hS'
    obtain ⟨Q, hExt, hAnt⟩ := h S hS
    let Q' : indexedHypercubeGraph (sEquiv '' S : Set _) ↪g C₂ :=
      (indexedHypercubeCongr (equivImage sEquiv S).symm).toRelEmbedding.trans
        (Q.trans e.toRelEmbedding)
    have hQ'_eq : ∀ g : (sEquiv '' S : Set _) → Bool,
        Q' g = e (Q fun x ↦ g ⟨sEquiv x.1, x.1, x.2, rfl⟩) := by
      intro g
      change e (Q (g ∘ ((equivImage sEquiv S).symm).symm)) = _
      congr 2
    refine ⟨Q', (isHypercubeExtension_iso_iff e α comp s S Q Q' hQ'_eq).mpr hExt, ?_⟩
    rw [isConsistentHypercubeAntipode_congr (equivImage sEquiv S).symm (Q.trans e.toRelEmbedding),
      isConsistentHypercubeAntipode_iso_iff e Q]
    exact hAnt

end Alg2IsoTransport

/-! ### 2. General Hypercube Evaluation and Constant Free-Color Transport -/

section HyperEvalAndFreeColorTransport

private lemma recoloringGraph_square_unique {W : Type*} {H : SimpleGraph W} {m : ℕ}
    {z x₁ x₂ w : H.Coloring (Fin m)} {v₁ v₂ : W} (hv₁₂ : v₁ ≠ v₂)
    (hx₁_eq : ∀ v, v ≠ v₁ → x₁ v = z v) (hx₁_ne : x₁ v₁ ≠ z v₁)
    (hx₂_eq : ∀ v, v ≠ v₂ → x₂ v = z v)
    (hadj₁ : (H.recoloringGraph (Fin m)).Adj x₁ w)
    (hadj₂ : (H.recoloringGraph (Fin m)).Adj x₂ w)
    (hne : w ≠ z) (hnadj : ¬ (H.recoloringGraph (Fin m)).Adj z w) :
    (∀ v, v ≠ v₁ → v ≠ v₂ → w v = z v) ∧ w v₁ = x₁ v₁ ∧ w v₂ = x₂ v₂ := by
  obtain ⟨p₁, _, hp₁_uniq⟩ := recoloringGraph_adj_iff_existsUnique.mp hadj₁
  obtain ⟨p₂, _, hp₂_uniq⟩ := recoloringGraph_adj_iff_existsUnique.mp hadj₂
  have hoff : ∀ v, v ≠ v₁ → v ≠ v₂ → w v = z v := by
    intro v hv₁ hv₂
    by_contra hbad
    have hx₁w : x₁ v ≠ w v := by rwa [hx₁_eq v hv₁, ne_comm]
    have hx₂w : x₂ v ≠ w v := by rwa [hx₂_eq v hv₂, ne_comm]
    have hp₁ : p₁ = v := (hp₁_uniq v hx₁w).symm
    have hp₂ : p₂ = v := (hp₂_uniq v hx₂w).symm
    have hw₁ : w v₁ = x₁ v₁ := by
      by_contra hne₁
      exact hv₁ (hp₁ ▸ hp₁_uniq v₁ fun h ↦ hne₁ h.symm).symm
    have hw₂ : w v₁ = z v₁ := by
      rw [← hx₂_eq v₁ hv₁₂]
      by_contra hne₂
      exact hv₁ (hp₂ ▸ hp₂_uniq v₁ fun h ↦ hne₂ h.symm).symm
    exact hx₁_ne (hw₁.symm.trans hw₂)
  have hw₁_ne : w v₁ ≠ z v₁ := by
    intro heq
    apply hnadj
    refine recoloringGraph_adj_of_ne v₂ (fun heq₂ ↦ hne ?_) fun v hv ↦ ?_
    · refine DFunLike.ext _ _ fun v ↦ ?_
      by_cases hv₁ : v = v₁
      · exact hv₁ ▸ heq
      · by_cases hv₂ : v = v₂
        · exact (hv₂ ▸ heq₂).symm
        · exact hoff v hv₁ hv₂
    · by_cases hv₁ : v = v₁
      · exact (hv₁ ▸ heq).symm
      · exact (hoff v hv₁ hv).symm
  have hw₂_ne : w v₂ ≠ z v₂ := by
    intro heq
    apply hnadj
    refine recoloringGraph_adj_of_ne v₁ (fun heq₁ ↦ hne ?_) fun v hv ↦ ?_
    · refine DFunLike.ext _ _ fun v ↦ ?_
      by_cases hv₁ : v = v₁
      · exact (hv₁ ▸ heq₁).symm
      · by_cases hv₂ : v = v₂
        · exact hv₂ ▸ heq
        · exact hoff v hv₁ hv₂
    · by_cases hv₂ : v = v₂
      · exact (hv₂ ▸ heq).symm
      · exact (hoff v hv hv₂).symm
  have hw₁ : w v₁ = x₁ v₁ := by
    by_contra hbad
    have hp₁ : p₁ = v₁ := (hp₁_uniq v₁ (Ne.symm hbad)).symm
    have hwv₂ : w v₂ = x₁ v₂ := by
      by_contra hbad₂
      exact hv₁₂.symm (hp₁ ▸ hp₁_uniq v₂ (Ne.symm hbad₂))
    exact hw₂_ne (hwv₂.trans (hx₁_eq v₂ hv₁₂.symm))
  have hw₂ : w v₂ = x₂ v₂ := by
    by_contra hbad
    have hp₂ : p₂ = v₂ := (hp₂_uniq v₂ (Ne.symm hbad)).symm
    have hwv₁ : w v₁ = x₂ v₁ := by
      by_contra hbad₁
      exact hv₁₂ (hp₂ ▸ hp₂_uniq v₁ (Ne.symm hbad₁))
    exact hw₁_ne (hwv₁.trans (hx₂_eq v₁ hv₁₂))
  exact ⟨hoff, hw₁, hw₂⟩

private lemma card_filter_update_false {S : Type*} [Fintype S] [DecidableEq S]
    (g : S → Bool) (u : S) (hu : g u = true) :
    (Finset.univ.filter fun w : S ↦ Function.update g u false w = true).card + 1 =
      (Finset.univ.filter fun w : S ↦ g w = true).card := by
  have hsub : (Finset.univ.filter fun w : S ↦ Function.update g u false w = true) =
      (Finset.univ.filter fun w : S ↦ g w = true).erase u := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hw : w = u <;> simp [hw]
  rw [hsub, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)]

/-- Any hypercube embedding into `H.recoloringGraph (Fin m)` whose `false` vertex is `z` and
whose coordinate-1 neighbors recolor injected vertices `embed u` to `d'` agrees pointwise on every
`f : S → Bool` with recoloring the `true`-coordinates to `d'`. -/
theorem recoloringGraph_hypercube_eval_of_embed {W : Type*} {H : SimpleGraph W} {m : ℕ}
    {S : Type*} [Finite S] (embed : S ↪ W) (z : H.Coloring (Fin m)) (d' : Fin m)
    {Q' : indexedHypercubeGraph S ↪g H.recoloringGraph (Fin m)}
    (h0 : Q' (fun _ ↦ false) = z)
    (hd' : ∀ u : S, d' ≠ z (embed u))
    (h1 : ∀ (u : S) (f : S → Bool), f u = true → (∀ w : S, w ≠ u → f w = false) →
      Q' f (embed u) = d' ∧ ∀ w : W, w ≠ embed u → Q' f w = z w)
    (f : S → Bool) :
    (∀ u : S, f u = true → Q' f (embed u) = d') ∧
      (∀ u : S, f u = false → Q' f (embed u) = z (embed u)) ∧
      (∀ w : W, (∀ u : S, embed u ≠ w) → Q' f w = z w) := by
  classical
  let _ := Fintype.ofFinite S
  let Good (g' : S → Bool) : Prop :=
    (∀ u : S, g' u = true → Q' g' (embed u) = d') ∧
      (∀ u : S, g' u = false → Q' g' (embed u) = z (embed u)) ∧
      (∀ w : W, (∀ u : S, embed u ≠ w) → Q' g' w = z w)
  suffices h : ∀ n : ℕ, ∀ g : S → Bool,
      (Finset.univ.filter fun u : S ↦ g u = true).card = n → Good g from h _ f rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hcard
    rcases n with _ | _ | k
    · have hg : g = fun _ ↦ false := funext fun u ↦ by_contra fun hbad ↦ by
        have hpos : 0 < (Finset.univ.filter fun w : S ↦ g w = true).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u,
            Bool.eq_true_of_not_eq_false hbad⟩⟩
        omega
      subst hg
      dsimp only [Good]
      rw [h0]
      exact ⟨fun u h ↦ by simp at h, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    · obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hcard
      have hu₀_mem : u₀ ∈ Finset.univ.filter (fun u : S ↦ g u = true) := by
        rw [hu₀]; exact Finset.mem_singleton_self u₀
      have hg_true : g u₀ = true := (Finset.mem_filter.mp hu₀_mem).2
      have hg_other : ∀ w : S, w ≠ u₀ → g w = false := fun w hw ↦ by_contra fun hbad ↦ by
        have hw_mem : w ∈ ({u₀} : Finset S) := by
          rw [← hu₀]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, Bool.eq_true_of_not_eq_false hbad⟩
        exact hw (Finset.mem_singleton.mp hw_mem)
      obtain ⟨hself, hoff⟩ := h1 u₀ g hg_true hg_other
      refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun w hw ↦ ?_⟩
      · have heq : u = u₀ := by_contra fun hne ↦ by simp [hg_other u hne] at hu
        subst heq; exact hself
      · have hne : u ≠ u₀ := fun h ↦ by simp [h, hg_true] at hu
        exact hoff (embed u) (embed.injective.ne hne)
      · exact hoff w (hw u₀).symm
    · have hge : 1 < (Finset.univ.filter fun u : S ↦ g u = true).card := by omega
      obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp hge
      have hg₁ : g u₁ = true := (Finset.mem_filter.mp hu₁).2
      have hg₂ : g u₂ = true := (Finset.mem_filter.mp hu₂).2
      let g₀ : S → Bool := Function.update (Function.update g u₁ false) u₂ false
      let g₁ : S → Bool := Function.update g u₂ false
      let g₂ : S → Bool := Function.update g u₁ false
      have hg₁_card : (Finset.univ.filter fun u : S ↦ g₁ u = true).card = k + 1 := by
        have hc := card_filter_update_false g u₂ hg₂
        dsimp only [g₁]
        omega
      have hg₂_card : (Finset.univ.filter fun u : S ↦ g₂ u = true).card = k + 1 := by
        have hc := card_filter_update_false g u₁ hg₁
        dsimp only [g₂]
        omega
      have hg₀_card : (Finset.univ.filter fun u : S ↦ g₀ u = true).card = k := by
        have hg₀_eq : g₀ = Function.update g₂ u₂ false := funext fun w ↦ by
          by_cases h2 : w = u₂ <;> simp [g₀, g₂, h2]
        have hc := card_filter_update_false g₂ u₂ (by simp [g₂, hu₁₂.symm, hg₂])
        rw [← hg₀_eq, hg₂_card] at hc
        omega
      have ih₀ := ih k (by omega) g₀ hg₀_card
      have ih₁ := ih (k + 1) (by omega) g₁ hg₁_card
      have ih₂ := ih (k + 1) (by omega) g₂ hg₂_card
      have hadj₁ : (indexedHypercubeGraph S).Adj g₁ g :=
        ⟨u₂, by simp [g₁, hg₂], fun w hw ↦ by simp [g₁, hw]⟩
      have hadj₂ : (indexedHypercubeGraph S).Adj g₂ g :=
        ⟨u₁, by simp [g₂, hg₁], fun w hw ↦ by simp [g₂, hw]⟩
      have hne₀ : g ≠ g₀ := fun heq ↦ by
        have h1' := congrFun heq u₁
        simp [g₀, hg₁, hu₁₂] at h1'
      have hnadj₀ : ¬ (indexedHypercubeGraph S).Adj g₀ g := by
        rintro ⟨u, _, huniq⟩
        by_cases h1' : u = u₁
        · subst h1'; exact absurd (huniq u₂ hu₁₂.symm) (by simp [g₀, hg₂])
        · exact absurd (huniq u₁ (Ne.symm h1')) (by simp [g₀, hg₁, hu₁₂])
      have hagrees : ∀ (g' : S → Bool) (u₀ : S),
          (∀ v, v ≠ u₀ → g' v = g₀ v) → g' u₀ = true → g₀ u₀ = false → Good g' →
          (∀ w, w ≠ embed u₀ → Q' g' w = Q' g₀ w) ∧
            Q' g' (embed u₀) ≠ Q' g₀ (embed u₀) := by
        intro g' u₀ hdiff hgt hg0f ih'
        refine ⟨fun w hw ↦ ?_, ?_⟩
        · by_cases hex : ∃ u : S, embed u = w
          · rcases hex with ⟨u, rfl⟩
            have hu : u ≠ u₀ := fun h ↦ hw (congrArg embed h)
            cases hval : g₀ u
            · rw [ih'.2.1 u ((hdiff u hu).trans hval), ih₀.2.1 u hval]
            · rw [ih'.1 u ((hdiff u hu).trans hval), ih₀.1 u hval]
          · push Not at hex
            rw [ih'.2.2 w hex, ih₀.2.2 w hex]
        · rw [ih'.1 u₀ hgt, ih₀.2.1 u₀ hg0f]
          exact hd' u₀
      have hx₁ := hagrees g₁ u₁ (fun v hv ↦ by
        by_cases h2 : v = u₂ <;> simp [g₀, g₁, hv, h2]) (by simp [g₁, hu₁₂, hg₁])
        (by simp [g₀, hu₁₂]) ih₁
      have hx₂ := hagrees g₂ u₂ (fun v hv ↦ by
        by_cases h1' : v = u₁ <;> simp [g₀, g₂, hv, h1', hu₁₂]) (by simp [g₂, hu₁₂.symm, hg₂])
        (by simp [g₀]) ih₂
      have hsq := recoloringGraph_square_unique (embed.injective.ne hu₁₂) hx₁.1 hx₁.2 hx₂.1
        (Q'.map_rel_iff.mpr hadj₁) (Q'.map_rel_iff.mpr hadj₂)
        (Q'.injective.ne hne₀) (by rwa [Q'.map_rel_iff])
      refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun w hw ↦ ?_⟩
      · by_cases hu1 : u = u₁
        · rw [hu1, hsq.2.1, ih₁.1 u₁ (by simp [g₁, hu₁₂, hg₁])]
        · by_cases hu2 : u = u₂
          · rw [hu2, hsq.2.2, ih₂.1 u₂ (by simp [g₂, hu₁₂.symm, hg₂])]
          · rw [hsq.1 (embed u) (embed.injective.ne hu1) (embed.injective.ne hu2),
              ih₀.1 u (by simp [g₀, hu1, hu2, hu])]
      · have hu1 : u ≠ u₁ := fun h ↦ by simp [h, hg₁] at hu
        have hu2 : u ≠ u₂ := fun h ↦ by simp [h, hg₂] at hu
        rw [hsq.1 (embed u) (embed.injective.ne hu1) (embed.injective.ne hu2),
          ih₀.2.1 u (by simp [g₀, hu1, hu2, hu])]
      · rw [hsq.1 w (hw u₁).symm (hw u₂).symm, ih₀.2.2 w hw]

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} {k χ' : ℕ}

private noncomputable def validColorSelectionOfFree (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (c : G.ConnectedComponent)
    (d : Fin k) (hd : d ∉ compColorImage α c) :
    ValidColorSelection (G.recoloringGraph (Fin k)) α
      ((reconstructedGraphAt_iso_of_isLinkColoring hk hα).connectedComponentEquiv.symm c) := by
  let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα
  let comp := eα.connectedComponentEquiv.symm c
  have hc : eα.connectedComponentEquiv comp = c := eα.connectedComponentEquiv.apply_symm_apply c
  have hfree : ∀ u : ↥comp,
      d ∈ freeColors G k α (neighborCliqueEquivFreeColors G k α u.1).1 := by
    intro u
    have hu : eα u.1 ∈ c := by
      rw [← hc]
      exact ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr u.2
    have hsub := compl_compColorImage_subset_freeColors α c hu (Finset.mem_compl.mpr hd)
    rwa [← reconstructedGraphAt_iso_of_isLinkColoring_apply hk hα u.1]
  refine ⟨fun u ↦ (cliqueColorEquiv G k α u.1).symm ⟨d, hfree u⟩, fun u₁ u₂ hadj ↦ ?_⟩
  have hne : u₁.1 ≠ u₂.1 := hadj.ne
  rw [exists_isSpanningSquare_iff hne]
  push Not
  have he := ((reconstructedGraphAt_recoloringGraph_adj α u₁.1 u₂.1).mp hadj).1
  refine ⟨he, ?_⟩
  simp only [Equiv.apply_symm_apply]

private lemma validColorSelectionOfFree_color (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (c : G.ConnectedComponent)
    (d : Fin k) (hd : d ∉ compColorImage α c) :
    validColorSelectionColor (validColorSelectionOfFree hk hα c d hd) = d := by
  rw [validColorSelectionColor_def]
  dsimp only [validColorSelectionOfFree]
  rw [Equiv.apply_symm_apply]

private lemma validColorSelectionOfFree_apply_val (hk : G.chromaticNumber < (k : ℕ∞))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (c : G.ConnectedComponent)
    (d : Fin k) (hd : d ∉ compColorImage α c)
    (u : ↥((reconstructedGraphAt_iso_of_isLinkColoring hk hα).connectedComponentEquiv.symm c))
    (hfree : d ∈ freeColors G k α (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1)) :
    ((validColorSelectionOfFree hk hα c d hd).1 u).1.1 =
      α.recolorVertex (reconstructedGraphAt_iso_of_isLinkColoring hk hα u.1) d
        (fun x hxu ↦ (mem_freeColors.mp hfree).2 x hxu.symm) := by
  classical
  let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα
  refine DFunLike.ext _ _ fun w ↦ ?_
  dsimp only [validColorSelectionOfFree]
  by_cases hw : w = eα u.1
  · subst hw
    rw [Coloring.recolorVertex_self]
    rw [reconstructedGraphAt_iso_of_isLinkColoring_apply hk hα u.1]
    exact cliqueColorEquiv_symm_apply_self α u.1 _
  · rw [Coloring.recolorVertex_of_ne _ _ _ _ hw]
    change ((cliqueColorEquiv G k α u.1).symm _).1.1 w = α w
    have hw' : w ≠ (neighborCliqueEquivFreeColors G k α u.1).1 := by
      rwa [← reconstructedGraphAt_iso_of_isLinkColoring_apply hk hα u.1]
    exact cliqueColorEquiv_symm_apply_of_ne α u.1 _ hw'

/-- Canonical constant transport of a free color `d ∉ compColorImage α c` on component `c` to
`Fin χ'` along `iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ')`. -/
noncomputable def freeColorTransport (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (c : G.ConnectedComponent)
    (d : {d : Fin k // d ∉ compColorImage α c}) : Fin χ' :=
  (freeColorEquivOfIso hk iso hα c.out ⟨d.1,
    compl_compColorImage_subset_freeColors α c c.out_eq (Finset.mem_compl.mpr d.2)⟩).1

theorem freeColorTransport_def (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (c : G.ConnectedComponent)
    (d : {d : Fin k // d ∉ compColorImage α c}) :
    freeColorTransport hk iso hα c d =
      (freeColorEquivOfIso hk iso hα c.out ⟨d.1,
        compl_compColorImage_subset_freeColors α c c.out_eq (Finset.mem_compl.mpr d.2)⟩).1 := by
  rfl

/-- `freeColorTransport hk iso hα c d` agrees with
`(freeColorEquivOfIso hk iso hα v ⟨d.1, ...⟩).1` for every vertex `v ∈ c`. -/
theorem freeColorTransport_eq (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {c : G.ConnectedComponent} {v : V}
    (hv : v ∈ c) (d : {d : Fin k // d ∉ compColorImage α c}) :
    (freeColorEquivOfIso hk iso hα v ⟨d.1,
        compl_compColorImage_subset_freeColors α c hv (Finset.mem_compl.mpr d.2)⟩).1 =
      freeColorTransport hk iso hα c d := by
  let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα
  let comp := eα.connectedComponentEquiv.symm c
  have hc : eα.connectedComponentEquiv comp = c := eα.connectedComponentEquiv.apply_symm_apply c
  let s := validColorSelectionOfFree hk hα c d.1 d.2
  let s' := validColorSelectionEquiv iso α comp s
  obtain ⟨b', hb'⟩ := validColorSelection_const_color s'
  have hconst : ∀ {w : V} (hw : w ∈ c),
      (freeColorEquivOfIso hk iso hα w ⟨d.1,
        compl_compColorImage_subset_freeColors α c hw (Finset.mem_compl.mpr d.2)⟩).1 = b' := by
    intro w hw
    have hw_comp : eα.symm w ∈ comp.supp := by
      refine ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr ?_
      change w ∈ eα.connectedComponentEquiv comp
      rw [hc]
      exact hw
    let u : ↥comp := ⟨eα.symm w, hw_comp⟩
    let u' := ConnectedComponent.isoEquivSupp (reconstructedGraphAtIso iso α) comp u
    have hu_val : eα u.1 = w := eα.apply_symm_apply w
    have hfree_u : d.1 ∈ freeColors G k α (eα u.1) := by
      rw [hu_val]
      exact compl_compColorImage_subset_freeColors α c hw (Finset.mem_compl.mpr d.2)
    have hsu : (s.1 u).1.1 = α.recolorVertex w d.1
        (fun x hxw ↦ (mem_freeColors.mp
          (compl_compColorImage_subset_freeColors α c hw (Finset.mem_compl.mpr d.2))).2
          x hxw.symm) := by
      rw [validColorSelectionOfFree_apply_val hk hα c d.1 d.2 u hfree_u]
      refine DFunLike.ext _ _ fun z ↦ ?_
      by_cases hzw : z = w
      · subst hzw
        rw [Coloring.recolorVertex_self]
        exact (DFunLike.congr_arg (α.recolorVertex (eα u.1) d.1 _) hu_val.symm).trans
          (Coloring.recolorVertex_self _ _ _ _)
      · rw [Coloring.recolorVertex_of_ne _ _ _ _ (by rwa [hu_val]),
          Coloring.recolorVertex_of_ne _ _ _ _ hzw]
    have hu'_eq : u'.1 = reconstructedCliqueIso hk iso hα w := by
      change reconstructedGraphAtIso iso α (eα.symm w) = _
      rw [reconstructedGraphAtIso_apply, reconstructedCliqueIso_apply]
    have hw'_eq : (neighborCliqueEquivFreeColors G' χ' (iso α) u'.1).1 =
        subgraphEmbed hk iso hα w := by
      rw [hu'_eq, subgraphEmbed_apply]
    have hs'u' : (s'.1 u').1.1 = iso ((s.1 u).1.1) := by
      dsimp only [s']
      rw [validColorSelectionEquiv_apply_val, Equiv.symm_apply_apply]
    calc (freeColorEquivOfIso hk iso hα w ⟨d.1,
            compl_compColorImage_subset_freeColors α c hw (Finset.mem_compl.mpr d.2)⟩).1
      _ = (iso (α.recolorVertex w d.1 _)) (subgraphEmbed hk iso hα w) :=
          (iso_recolorVertex_apply_self hk iso hα _).symm
      _ = (s'.1 u').1.1 (neighborCliqueEquivFreeColors G' χ' (iso α) u'.1).1 := by
          rw [hw'_eq, hs'u', hsu]
      _ = (cliqueColorEquiv G' χ' (iso α) u'.1 (s'.1 u')).1 :=
          (cliqueColorEquiv_apply_val (iso α) u'.1 (s'.1 u')).symm
      _ = b' := hb' u'
  rw [freeColorTransport_def, hconst hv, hconst c.out_eq]

theorem freeColorTransport_mem_freeColors (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {c : G.ConnectedComponent} {v : V}
    (hv : v ∈ c) (d : {d : Fin k // d ∉ compColorImage α c}) :
    freeColorTransport hk iso hα c d ∈
      freeColors G' χ' (iso α) (subgraphEmbed hk iso hα v) := by
  rw [← freeColorTransport_eq hk iso hα hv d]
  exact (freeColorEquivOfIso hk iso hα v _).2

theorem iso_recolorVertex_eq_freeColorTransport (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {c : G.ConnectedComponent} {v : V}
    (hv : v ∈ c) (d : {d : Fin k // d ∉ compColorImage α c})
    (hfree : d.1 ∈ freeColors G k α v)
    (hfree' : freeColorTransport hk iso hα c d ∈
      freeColors G' χ' (iso α) (subgraphEmbed hk iso hα v)) :
    iso (α.recolorVertex v d.1 (fun u huv ↦ (mem_freeColors.mp hfree).2 u huv.symm)) =
      (iso α).recolorVertex (subgraphEmbed hk iso hα v) (freeColorTransport hk iso hα c d)
        (fun u huv ↦ (mem_freeColors.mp hfree').2 u huv.symm) := by
  classical
  rw [iso_recolorVertex_eq hk iso hα hfree]
  have hd_eq : (freeColorEquivOfIso hk iso hα v ⟨d.1, hfree⟩).1 =
      freeColorTransport hk iso hα c d := by
    convert freeColorTransport_eq hk iso hα hv d
  refine DFunLike.ext _ _ fun w ↦ ?_
  by_cases hw : w = subgraphEmbed hk iso hα v
  · subst hw
    rw [Coloring.recolorVertex_self, Coloring.recolorVertex_self, hd_eq]
  · rw [Coloring.recolorVertex_of_ne _ _ _ _ hw, Coloring.recolorVertex_of_ne _ _ _ _ hw]

theorem freeColorTransport_injective (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (c : G.ConnectedComponent) :
    Function.Injective (freeColorTransport hk iso hα c) := by
  intro d₁ d₂ heq
  have heq' : (freeColorEquivOfIso hk iso hα c.out ⟨d₁.1,
      compl_compColorImage_subset_freeColors α c c.out_eq (Finset.mem_compl.mpr d₁.2)⟩) =
      (freeColorEquivOfIso hk iso hα c.out ⟨d₂.1,
      compl_compColorImage_subset_freeColors α c c.out_eq (Finset.mem_compl.mpr d₂.2)⟩) :=
    Subtype.ext heq
  have hsub := (freeColorEquivOfIso hk iso hα c.out).injective heq'
  exact Subtype.ext (Subtype.mk.inj hsub)

theorem freeColorTransport_notMem_range (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {c : G.ConnectedComponent} {v : V}
    (hv : v ∈ c) (d : {d : Fin k // d ∉ compColorImage α c}) :
    freeColorTransport hk iso hα c d ≠ (iso α) (subgraphEmbed hk iso hα v) :=
  (mem_freeColors.mp (freeColorTransport_mem_freeColors hk iso hα hv d)).1

end HyperEvalAndFreeColorTransport

/-! ### 3. Partition Transfer to `G'` (`lem:partition-G'`) -/

section PartitionTransferGPrime

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} {k χ' : ℕ}

/-- Every color class `compColorClass α c a` of a link `k`-coloring `α` is mapped by
`subgraphEmbed hk iso hα` into a monochromatic subset of `W` under `iso α`. -/
theorem compColorClass_const_of_iso [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {c : G.ConnectedComponent} {a : Fin k}
    {u v : V} (hu : u ∈ compColorClass α c a) (hv : v ∈ compColorClass α c a) :
    (iso α) (subgraphEmbed hk iso hα u) = (iso α) (subgraphEmbed hk iso hα v) := by
  classical
  have hu' := mem_compColorClass.mp hu
  have hv' := mem_compColorClass.mp hv
  have ha_img : a ∈ compColorImage α c := mem_compColorImage.mpr ⟨u, hu'.1, hu'.2⟩
  have hlt : (compColorImage α c).card < k := card_compColorImage_lt_of_isLinkColoring hα hk c
  have hcompl_pos : 0 < ((compColorImage α c)ᶜ : Finset (Fin k)).card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨d, hd_mem⟩ := Finset.card_pos.mp hcompl_pos
  have hd : d ∉ compColorImage α c := Finset.mem_compl.mp hd_mem
  let d' := freeColorTransport hk iso hα c ⟨d, hd⟩
  let eα := reconstructedGraphAt_iso_of_isLinkColoring hk hα
  let comp := eα.connectedComponentEquiv.symm c
  have hc : eα.connectedComponentEquiv comp = c := eα.connectedComponentEquiv.apply_symm_apply c
  let s := validColorSelectionOfFree hk hα c d hd
  let S : Set ↥comp := (fun x : ↥comp ↦ (eα x.1 : V)) ⁻¹' compColorClass α c a
  have hS : S ∈ restrictedCompPartition hk hα comp := by
    rw [mem_restrictedCompPartition, hc]
    exact ⟨compColorClass α c a, mem_compPartition.mpr ⟨a, ha_img, rfl⟩, rfl⟩
  let Q := hypercubeOfColorClass hk hα comp s hS
  let Q' := Q.trans iso.toRelEmbedding
  let embed : S ↪ W :=
    ⟨fun x ↦ subgraphEmbed hk iso hα (eα x.1.1), fun x₁ x₂ heq ↦
      Subtype.ext (Subtype.ext (eα.injective ((subgraphEmbed hk iso hα).injective heq)))⟩
  have hx_c : ∀ x : S, eα x.1.1 ∈ c := fun x ↦ by
    rw [← hc]
    exact ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr x.1.2
  have hExt := hypercubeOfColorClass_isHypercubeExtension hk hα comp s hS
  rw [isHypercubeExtension_def] at hExt
  have hQ'0 : Q' (fun _ ↦ false) = iso α := congrArg iso hExt.1
  have hd'_ne : ∀ x : S, d' ≠ (iso α) (embed x) := fun x ↦
    freeColorTransport_notMem_range hk iso hα (hx_c x) ⟨d, hd⟩
  have hQ'1 : ∀ (x : S) (f : S → Bool), f x = true → (∀ y : S, y ≠ x → f y = false) →
      Q' f (embed x) = d' ∧ ∀ w : W, w ≠ embed x → Q' f w = (iso α) w := by
    intro x f hfx hother
    have hQf : Q f = (s.1 x.1).1.1 := hExt.2 x f hfx hother
    have hfree : d ∈ freeColors G k α (eα x.1.1) :=
      compl_compColorImage_subset_freeColors α c (hx_c x) (Finset.mem_compl.mpr hd)
    have hfree' : d' ∈ freeColors G' χ' (iso α) (embed x) :=
      freeColorTransport_mem_freeColors hk iso hα (hx_c x) ⟨d, hd⟩
    have hrecol : Q' f = (iso α).recolorVertex (embed x) d'
        (fun w hwx ↦ (mem_freeColors.mp hfree').2 w hwx.symm) := by
      change iso (Q f) = _
      rw [hQf, validColorSelectionOfFree_apply_val hk hα c d hd x.1 hfree]
      exact iso_recolorVertex_eq_freeColorTransport hk iso hα (hx_c x) ⟨d, hd⟩ hfree hfree'
    rw [hrecol]
    exact ⟨Coloring.recolorVertex_self _ _ _ _,
      fun w hw ↦ Coloring.recolorVertex_of_ne _ _ _ _ hw⟩
  have hAnt : IsConsistentHypercubeAntipode (G'.recoloringGraph (Fin χ')) Q' :=
    (isConsistentHypercubeAntipode_iso_iff iso Q).mpr
      (hypercubeOfColorClass_isConsistentHypercubeAntipode hk hα comp s hS)
  rw [isConsistentHypercubeAntipode_def] at hAnt
  obtain ⟨_, comp', s', hret⟩ := hAnt
  obtain ⟨b', hb'⟩ := validColorSelection_const_color s'
  have hconst : ∀ x : S, (iso α) (embed x) = b' := by
    intro x
    let f : S → Bool := fun y ↦ if y = x then false else true
    have hfx : f x = false := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hother : ∀ y : S, y ≠ x → f y = true := fun y hy ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hy
    obtain ⟨u', hu'⟩ := hret x f hfx hother
    have heval_f :=
      recoloringGraph_hypercube_eval_of_embed embed (iso α) d' hQ'0 hd'_ne hQ'1 f
    have heval_t :=
      recoloringGraph_hypercube_eval_of_embed embed (iso α) d' hQ'0 hd'_ne hQ'1 (fun _ ↦ true)
    have hdiff_x : Q' (fun _ ↦ true) (embed x) ≠ Q' f (embed x) := by
      rw [heval_t.1 x rfl, heval_f.2.1 x hfx]
      exact hd'_ne x
    have huniq := (recoloringGraph_adj_iff_existsUnique.mp (s'.1 u').1.2).choose_spec.2
    have hdiff_eq : diffVertex (s'.1 u').1.2 = embed x := by
      rw [diffVertex_def]
      exact (huniq (embed x) (hu' ▸ hdiff_x)).symm
    have hw_eq : (neighborCliqueEquivFreeColors G' χ' (Q' (fun _ ↦ true)) u'.1).1 = embed x :=
      (mem_neighborClique_iff_diffVertex.mp (s'.1 u').2).symm.trans hdiff_eq
    calc (iso α) (embed x)
      _ = Q' f (embed x) := (heval_f.2.1 x hfx).symm
      _ = (s'.1 u').1.1 (neighborCliqueEquivFreeColors G' χ' (Q' (fun _ ↦ true)) u'.1).1 := by
          rw [hu', hw_eq]
      _ = (cliqueColorEquiv G' χ' (Q' (fun _ ↦ true)) u'.1 (s'.1 u')).1 :=
          (cliqueColorEquiv_apply_val (Q' (fun _ ↦ true)) u'.1 (s'.1 u')).symm
      _ = b' := hb' u'
  have hu_mem : eα.symm u ∈ comp.supp := by
    refine ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr ?_
    change u ∈ eα.connectedComponentEquiv comp
    rw [hc]
    exact hu'.1
  have hv_mem : eα.symm v ∈ comp.supp := by
    refine ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr ?_
    change v ∈ eα.connectedComponentEquiv comp
    rw [hc]
    exact hv'.1
  let xu : S := ⟨⟨eα.symm u, hu_mem⟩, by
    simpa [S, eα.apply_symm_apply] using hu⟩
  let xv : S := ⟨⟨eα.symm v, hv_mem⟩, by
    simpa [S, eα.apply_symm_apply] using hv⟩
  have hxu_eq : embed xu = subgraphEmbed hk iso hα u :=
    congrArg (subgraphEmbed hk iso hα) (eα.apply_symm_apply u)
  have hxv_eq : embed xv = subgraphEmbed hk iso hα v :=
    congrArg (subgraphEmbed hk iso hα) (eα.apply_symm_apply v)
  rw [← hxu_eq, ← hxv_eq, hconst xu, hconst xv]

/-- Within each connected component `c`, `iso α ∘ subgraphEmbed hk iso hα` identifies two
vertices iff `α` assigns them the same color. -/
theorem iso_subgraphEmbed_eq_iff [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {c : G.ConnectedComponent}
    {u v : V} (hu : u ∈ c) (hv : v ∈ c) :
    (iso α) (subgraphEmbed hk iso hα u) = (iso α) (subgraphEmbed hk iso hα v) ↔ α u = α v := by
  classical
  constructor
  · intro heq
    by_contra hne
    let φ := subgraphEmbed hk iso hα
    let g : compColorImage α c → Fin χ' := fun a ↦
      (iso α) (φ (mem_compColorImage.mp a.2).choose)
    have hg_eq : ∀ {w : V} (hw : w ∈ c),
        g ⟨α w, mem_compColorImage.mpr ⟨w, hw, rfl⟩⟩ = (iso α) (φ w) := by
      intro w hw
      have ha : α w ∈ compColorImage α c := mem_compColorImage.mpr ⟨w, hw, rfl⟩
      have hspec := (mem_compColorImage.mp ha).choose_spec
      exact compColorClass_const_of_iso hk iso hα
        (mem_compColorClass.mpr hspec) (mem_compColorClass.mpr ⟨hw, rfl⟩)
    let au : compColorImage α c := ⟨α u, mem_compColorImage.mpr ⟨u, hu, rfl⟩⟩
    let av : compColorImage α c := ⟨α v, mem_compColorImage.mpr ⟨v, hv, rfl⟩⟩
    have hauv : au ≠ av := fun h ↦ hne (congrArg Subtype.val h)
    have hguv : g au = g av := (hg_eq hu).trans (heq.trans (hg_eq hv).symm)
    let img : Finset (Fin χ') := Finset.univ.image g
    have himg_eq : img = (Finset.univ.erase au).image g := by
      ext b'
      simp only [img, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        and_true]
      constructor
      · rintro ⟨a, rfl⟩
        by_cases ha : a = au
        · subst ha
          exact ⟨av, hauv.symm, hguv.symm⟩
        · exact ⟨a, ha, rfl⟩
      · rintro ⟨a, _, rfl⟩
        exact ⟨a, rfl⟩
    have himg_lt : img.card < (compColorImage α c).card := by
      rw [himg_eq]
      refine lt_of_le_of_lt Finset.card_image_le ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ au), Finset.card_univ, Fintype.card_coe]
      have hpos : 0 < (compColorImage α c).card :=
        Finset.card_pos.mpr ⟨α u, mem_compColorImage.mpr ⟨u, hu, rfl⟩⟩
      omega
    let col : c.toSimpleGraph.Coloring img :=
      Coloring.mk
        (fun w ↦ ⟨(iso α) (φ w.1), Finset.mem_image.mpr
          ⟨⟨α w.1, mem_compColorImage.mpr ⟨w.1, w.2, rfl⟩⟩, Finset.mem_univ _,
            hg_eq w.2⟩⟩)
        fun {x y} hxy hcol ↦ by
          have hadj' : G'.Adj (φ x.1) (φ y.1) := subgraphEmbed_adj_of_adj hk iso hα hxy
          exact (iso α).valid hadj' (congrArg Subtype.val hcol)
    have hchr := col.colorable.chromaticNumber_le
    rw [Fintype.card_coe, ← isLinkColoring_iff.mp hα c, Nat.cast_le] at hchr
    omega
  · intro heq
    exact compColorClass_const_of_iso hk iso hα
      (mem_compColorClass.mpr ⟨hu, rfl⟩) (mem_compColorClass.mpr ⟨hv, heq.symm⟩)

/-- Partition transfer to `G'` (`lem:partition-G'`): Under `G.chromaticNumber < k` and
`iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ')`, for every link `k`-coloring
`α` and connected component `c` of `G`, `k ≤ χ'`, `iso α` uses exactly `χ(c)` colors on
`subgraphEmbed hk iso hα '' c.supp`, and there is an injection `ψ : Fin k → Fin χ'` with
`(iso α) (subgraphEmbed hk iso hα v) = ψ (α v)` for all `v ∈ c`. -/
theorem lem_partition_G' [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (c : G.ConnectedComponent) :
    k ≤ χ' ∧
      ({b' : Fin χ' | ∃ v ∈ c, (iso α) (subgraphEmbed hk iso hα v) = b'}.ncard : ℕ∞) =
        c.toSimpleGraph.chromaticNumber ∧
      {b' : Fin χ' | ∃ v ∈ c, (iso α) (subgraphEmbed hk iso hα v) = b'}.ncard =
        (compColorImage α c).card ∧
      ∃ ψ : Fin k → Fin χ', Function.Injective ψ ∧
        ∀ v ∈ c, (iso α) (subgraphEmbed hk iso hα v) = ψ (α v) := by
  classical
  let φ := subgraphEmbed hk iso hα
  let g : compColorImage α c → Fin χ' := fun a ↦
    (iso α) (φ (mem_compColorImage.mp a.2).choose)
  have hg_eq : ∀ {v : V} (hv : v ∈ c),
      g ⟨α v, mem_compColorImage.mpr ⟨v, hv, rfl⟩⟩ = (iso α) (φ v) := by
    intro v hv
    have ha : α v ∈ compColorImage α c := mem_compColorImage.mpr ⟨v, hv, rfl⟩
    have hspec := (mem_compColorImage.mp ha).choose_spec
    exact compColorClass_const_of_iso hk iso hα
      (mem_compColorClass.mpr hspec) (mem_compColorClass.mpr ⟨hv, rfl⟩)
  have hg_inj : Function.Injective g := by
    intro a₁ a₂ heq
    have h1 := (mem_compColorImage.mp a₁.2).choose_spec
    have h2 := (mem_compColorImage.mp a₂.2).choose_spec
    have hcol := (iso_subgraphEmbed_eq_iff hk iso hα h1.1 h2.1).mp heq
    exact Subtype.ext (h1.2.symm.trans (hcol.trans h2.2))
  let used' : Finset (Fin χ') := Finset.univ.image g
  have hused'_card : used'.card = (compColorImage α c).card := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_coe]
  have hset_eq : {b' : Fin χ' | ∃ v ∈ c, (iso α) (φ v) = b'} = (used' : Set (Fin χ')) := by
    ext b'
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, used', Finset.mem_image, Finset.mem_univ,
      true_and, Subtype.exists]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨α v, mem_compColorImage.mpr ⟨v, hv, rfl⟩, hg_eq hv⟩
    · rintro ⟨a, ha, rfl⟩
      have hspec := (mem_compColorImage.mp ha).choose_spec
      exact ⟨(mem_compColorImage.mp ha).choose, hspec.1, rfl⟩
  have hncard_eq : {b' : Fin χ' | ∃ v ∈ c, (iso α) (φ v) = b'}.ncard =
      (compColorImage α c).card := by
    rw [hset_eq, Set.ncard_coe_finset, hused'_card]
  have hlink := isLinkColoring_iff.mp hα c
  have hncard_chr :
      ({b' : Fin χ' | ∃ v ∈ c, (iso α) (φ v) = b'}.ncard : ℕ∞) =
        c.toSimpleGraph.chromaticNumber := by
    rw [hncard_eq, hlink]
  obtain ⟨A, hAcard, hA⟩ := exists_commonFreeColors_of_iso hk iso hα c
  have hchr_toNat : c.toSimpleGraph.chromaticNumber.toNat = (compColorImage α c).card := by
    rw [← hlink, ENat.toNat_natCast]
  have hA_sub : A ⊆ used'ᶜ := by
    intro a' ha'
    rw [Finset.mem_compl]
    intro ha'_used
    have ha'_set : a' ∈ {b' : Fin χ' | ∃ v ∈ c, (iso α) (φ v) = b'} := by
      rw [hset_eq]
      exact Finset.mem_coe.mpr ha'_used
    obtain ⟨v, hv, hv_eq⟩ := ha'_set
    have hfree := mem_freeColors.mp (hA a' ha' v hv)
    exact hfree.1 hv_eq.symm
  have hle_compl : k - (compColorImage α c).card ≤ (used'ᶜ : Finset (Fin χ')).card := by
    rw [← hchr_toNat, ← hAcard]
    exact Finset.card_le_card hA_sub
  have hcompl_card' : (used'ᶜ : Finset (Fin χ')).card = χ' - (compColorImage α c).card := by
    rw [Finset.card_compl, Fintype.card_fin, hused'_card]
  have hlt_k : (compColorImage α c).card < k := card_compColorImage_lt_of_isLinkColoring hα hk c
  have hk_le : k ≤ χ' := by omega
  have hcompl_k : ((compColorImage α c)ᶜ : Finset (Fin k)).card ≤
      (used'ᶜ : Finset (Fin χ')).card := by
    simpa [Finset.card_compl, Fintype.card_fin] using hle_compl
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcompl_k
  let ψ : Fin k → Fin χ' := fun a ↦
    if ha : a ∈ compColorImage α c then g ⟨a, ha⟩
    else (Finset.equivOfCardEq hTcard.symm ⟨a, Finset.mem_compl.mpr ha⟩).1
  have hψ_inj : Function.Injective ψ := by
    intro a₁ a₂ heq
    dsimp only [ψ] at heq
    split_ifs at heq with ha₁ ha₂ ha₂
    · exact congrArg Subtype.val (hg_inj heq)
    · exfalso
      have hm₁ : g ⟨a₁, ha₁⟩ ∈ used' :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hm₂ : (Finset.equivOfCardEq hTcard.symm ⟨a₂, Finset.mem_compl.mpr ha₂⟩).1 ∈
          used'ᶜ :=
        hTsub (Finset.equivOfCardEq hTcard.symm ⟨a₂, Finset.mem_compl.mpr ha₂⟩).2
      exact (Finset.mem_compl.mp hm₂) (heq ▸ hm₁)
    · exfalso
      have hm₂ : g ⟨a₂, ha₂⟩ ∈ used' :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hm₁ : (Finset.equivOfCardEq hTcard.symm ⟨a₁, Finset.mem_compl.mpr ha₁⟩).1 ∈
          used'ᶜ :=
        hTsub (Finset.equivOfCardEq hTcard.symm ⟨a₁, Finset.mem_compl.mpr ha₁⟩).2
      exact (Finset.mem_compl.mp hm₁) (heq.symm ▸ hm₂)
    · have hsub : (⟨a₁, Finset.mem_compl.mpr ha₁⟩ : ↥(compColorImage α c)ᶜ) =
          ⟨a₂, Finset.mem_compl.mpr ha₂⟩ :=
        (Finset.equivOfCardEq hTcard.symm).injective (Subtype.ext heq)
      exact congrArg Subtype.val hsub
  refine ⟨hk_le, hncard_chr, hncard_eq, ψ, hψ_inj, fun v hv ↦ ?_⟩
  have hav : α v ∈ compColorImage α c := mem_compColorImage.mpr ⟨v, hv, rfl⟩
  dsimp only [ψ]
  rw [dite_eq_left_of_eq_true (eq_true hav)]
  exact (hg_eq hv).symm

end PartitionTransferGPrime

/-! ### 4. Hypercube Edge-Label Transport between `L_{[α]}` and `L'_{[α]}` -/

section HypercubeEdgeTransport

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} {k χ' : ℕ}

/-- Symmetry of edge labels in `L'_{[α]}`. -/
theorem hasLLGPrimeEdgeLabel_symm
    {iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ')}
    {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {Q : Set W} {c'₁ c'₂ : Fin χ'}
    (h : HasLLGPrimeEdgeLabel iso α β γ Q c'₁ c'₂) :
    HasLLGPrimeEdgeLabel iso α γ β Q c'₂ c'₁ := by
  rw [hasLLGPrimeEdgeLabel_def] at h ⊢
  exact ⟨h.1.symm, h.2.1, h.2.2.1.symm,
    fun w hw ↦ ⟨(h.2.2.2.1 w hw).2, (h.2.2.2.1 w hw).1⟩,
    fun w hw ↦ (h.2.2.2.2 w hw).symm⟩

/-- Uniqueness of the part subset and endpoint colors on any `HasLLGPrimeEdgeLabel` edge. -/
theorem hasLLGPrimeEdgeLabel_unique
    {iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ')}
    {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {Q₁ Q₂ : Set W} {c'₁₁ c'₁₂ c'₂₁ c'₂₂ : Fin χ'}
    (h₁ : HasLLGPrimeEdgeLabel iso α β γ Q₁ c'₁₁ c'₁₂)
    (h₂ : HasLLGPrimeEdgeLabel iso α β γ Q₂ c'₂₁ c'₂₂) :
    Q₁ = Q₂ ∧ c'₁₁ = c'₂₁ ∧ c'₁₂ = c'₂₂ := by
  rw [hasLLGPrimeEdgeLabel_def] at h₁ h₂
  have hmem₁ : ∀ w : W, w ∈ Q₁ ↔ iso β.1 w ≠ iso γ.1 w := fun w ↦
    ⟨fun hw ↦ by
      obtain ⟨hβw, hγw⟩ := h₁.2.2.2.1 w hw
      rw [hβw, hγw]
      exact h₁.2.2.1,
     fun hne ↦ by_contra fun hw ↦ hne (h₁.2.2.2.2 w hw)⟩
  have hmem₂ : ∀ w : W, w ∈ Q₂ ↔ iso β.1 w ≠ iso γ.1 w := fun w ↦
    ⟨fun hw ↦ by
      obtain ⟨hβw, hγw⟩ := h₂.2.2.2.1 w hw
      rw [hβw, hγw]
      exact h₂.2.2.1,
     fun hne ↦ by_contra fun hw ↦ hne (h₂.2.2.2.2 w hw)⟩
  have hQ : Q₁ = Q₂ := Set.ext fun w ↦ (hmem₁ w).trans (hmem₂ w).symm
  obtain ⟨w₀, hw₀⟩ := h₁.2.1
  have hw₀₂ : w₀ ∈ Q₂ := hQ ▸ hw₀
  exact ⟨hQ, (h₁.2.2.2.1 w₀ hw₀).1.symm.trans (h₂.2.2.2.1 w₀ hw₀₂).1,
    (h₁.2.2.2.1 w₀ hw₀).2.symm.trans (h₂.2.2.2.1 w₀ hw₀₂).2⟩

/-- On any `HasLLGEdgeLabel α β γ c a d₁ d₂` edge, the target color `d₂` is unused on `c` in `β`.
-/
theorem notMem_compColorImage_of_hasLLGEdgeLabel {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {c : G.ConnectedComponent} {a : compColorImage α c} {d₁ d₂ : Fin k}
    (hlab : HasLLGEdgeLabel α β γ c a d₁ d₂) :
    d₂ ∉ compColorImage β.1 c := by
  rw [hasLLGEdgeLabel_def] at hlab
  rw [mem_compColorImage]
  rintro ⟨v, hv, hβv⟩
  let a' : compColorImage α c := ⟨α v, mem_compColorImage.mpr ⟨v, hv, rfl⟩⟩
  have hpa' : partColor α β.1 c a' = d₂ :=
    (partColor_eq_of_areEquivalent β.2 hv rfl).trans hβv
  have ha'ne : a' ≠ a := fun h ↦ hlab.2.2.2.1 (by
    calc d₁
      _ = partColor α β.1 c a := hlab.2.1.symm
      _ = partColor α β.1 c a' := congrArg (partColor α β.1 c) h.symm
      _ = d₂ := hpa')
  have hσne : (⟨c, a'⟩ : Σ x, compColorImage α x) ≠ ⟨c, a⟩ := fun h ↦
    ha'ne (eq_of_heq (Sigma.ext_iff.mp h).2)
  have heq_γ := (hlab.2.2.2.2 ⟨c, a'⟩ hσne).symm.trans hpa'
  have ha'_eq := partColor_injective α γ c (heq_γ.trans hlab.2.2.1.symm)
  exact ha'ne ha'_eq

private lemma compColorClass_eq_of_hasLLGEdgeLabel {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {c : G.ConnectedComponent} {a : compColorImage α c} {d₁ d₂ : Fin k}
    (hlab : HasLLGEdgeLabel α β γ c a d₁ d₂) :
    compColorClass α c a.1 = compColorClass β.1 c d₁ := by
  rw [hasLLGEdgeLabel_def] at hlab
  ext v
  simp only [mem_compColorClass]
  refine and_congr_right fun hv ↦ ⟨fun hva ↦ ?_, fun hvβ ↦ ?_⟩
  · exact (partColor_eq_of_areEquivalent β.2 hv hva).symm.trans hlab.2.1
  · let a' : compColorImage α c := ⟨α v, mem_compColorImage.mpr ⟨v, hv, rfl⟩⟩
    have hpa' : partColor α β.1 c a' = d₁ :=
      (partColor_eq_of_areEquivalent β.2 hv rfl).trans hvβ
    exact congrArg Subtype.val (partColor_injective α β c (hpa'.trans hlab.2.1.symm))

/-- Explicit construction of the `HasLLGPrimeEdgeLabel` edge label in `L'_{[α]}` from a
`HasLLGEdgeLabel` edge label in `L_{[α]}`. -/
theorem hasLLGPrimeEdgeLabel_of_hasLLGEdgeLabel [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {β γ : linkOrbit α}
    {c : G.ConnectedComponent} {a : compColorImage α c} {d₁ d₂ : Fin k}
    (hlab : HasLLGEdgeLabel α β γ c a d₁ d₂) :
    let hβ : IsLinkColoring β.1 := β.2.isLinkColoring_iff.mp hα
    let hd₂ : d₂ ∉ compColorImage β.1 c := notMem_compColorImage_of_hasLLGEdgeLabel hlab
    let φβ := subgraphEmbed hk iso hβ
    let Q := φβ '' compColorClass α c a.1
    let b' := (iso β.1) (φβ (mem_compColorImage.mp a.2).choose)
    let d' := freeColorTransport hk iso hβ c ⟨d₂, hd₂⟩
    HasLLGPrimeEdgeLabel iso α β γ Q b' d' ∧
      Q.ncard = (compColorClass α c a.1).ncard ∧
      ∀ v ∈ compColorClass α c a.1, (iso β.1) (φβ v) = b' := by
  classical
  intro hβ hd₂ φβ Q b' d'
  have hlab_d := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab
  have hclass_eq : compColorClass α c a.1 = compColorClass β.1 c d₁ :=
    compColorClass_eq_of_hasLLGEdgeLabel hlab
  have hv₀_spec := (mem_compColorImage.mp a.2).choose_spec
  have hv₀_mem : (mem_compColorImage.mp a.2).choose ∈ compColorClass α c a.1 :=
    mem_compColorClass.mpr hv₀_spec
  have hd₁_img : d₁ ∈ compColorImage β.1 c := by
    rw [mem_compColorImage]
    have hv₀_β := mem_compColorClass.mp (hclass_eq ▸ hv₀_mem)
    exact ⟨(mem_compColorImage.mp a.2).choose, hv₀_β.1, hv₀_β.2⟩
  let eβ := reconstructedGraphAt_iso_of_isLinkColoring hk hβ
  let comp := eβ.connectedComponentEquiv.symm c
  have hc : eβ.connectedComponentEquiv comp = c := eβ.connectedComponentEquiv.apply_symm_apply c
  let s := validColorSelectionOfFree hk hβ c d₂ hd₂
  let S : Set ↥comp := (fun x : ↥comp ↦ (eβ x.1 : V)) ⁻¹' compColorClass β.1 c d₁
  have hS : S ∈ restrictedCompPartition hk hβ comp := by
    rw [mem_restrictedCompPartition, hc]
    exact ⟨compColorClass β.1 c d₁, mem_compPartition.mpr ⟨d₁, hd₁_img, rfl⟩, rfl⟩
  let Qβ := hypercubeOfColorClass hk hβ comp s hS
  have hQβ_top : Qβ (fun _ ↦ true) = γ.1 := by
    refine DFunLike.ext _ _ fun v ↦ ?_
    by_cases hv : v ∈ compColorClass β.1 c d₁
    · have hv_mem : eβ.symm v ∈ comp.supp := by
        refine ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr ?_
        change v ∈ eβ.connectedComponentEquiv comp
        rw [hc]
        exact (mem_compColorClass.mp hv).1
      let x : S := ⟨⟨eβ.symm v, hv_mem⟩, by
        simpa [S, eβ.apply_symm_apply] using hv⟩
      have hx_eq : eβ x.1.1 = v := eβ.apply_symm_apply v
      have hQval : Qβ (fun _ ↦ true) v = validColorSelectionColor s := by
        rw [← hx_eq]
        exact hypercubeOfColorClass_apply_true hk hβ comp s hS (fun _ ↦ true) rfl
      have hv_α := mem_compColorClass.mp (hclass_eq ▸ hv)
      have hγval : γ.1 v = d₂ :=
        (partColor_eq_of_areEquivalent γ.2 hv_α.1 hv_α.2).symm.trans hlab_d.2.2.1
      rw [hQval, validColorSelectionOfFree_color, hγval]
    · have hno : ∀ x : S, eβ x.1.1 ≠ v := fun x hxv ↦ hv (hxv ▸ x.2)
      rw [hypercubeOfColorClass_apply_of_notMem hk hβ comp s hS (fun _ ↦ true) hno]
      let cv := G.connectedComponentMk v
      let av : compColorImage α cv := ⟨α v, mem_compColorImage.mpr ⟨v, rfl, rfl⟩⟩
      have hne_p : (⟨cv, av⟩ : Σ x, compColorImage α x) ≠ ⟨c, a⟩ := by
        intro heq
        obtain ⟨hcv, hav⟩ := Sigma.ext_iff.mp heq
        subst hcv
        obtain rfl : av = a := eq_of_heq hav
        have hvc : v ∈ compColorClass α cv av.1 := mem_compColorClass.mpr ⟨rfl, rfl⟩
        exact hv (hclass_eq ▸ hvc)
      have heq_part := hlab_d.2.2.2.2 ⟨cv, av⟩ hne_p
      rw [partColor_eq_of_areEquivalent β.2 rfl rfl,
        partColor_eq_of_areEquivalent γ.2 rfl rfl] at heq_part
      exact heq_part
  let Q' := Qβ.trans iso.toRelEmbedding
  let embed : S ↪ W :=
    ⟨fun x ↦ φβ (eβ x.1.1), fun x₁ x₂ heq ↦
      Subtype.ext (Subtype.ext (eβ.injective (φβ.injective heq)))⟩
  have hx_c : ∀ x : S, eβ x.1.1 ∈ c := fun x ↦ by
    rw [← hc]
    exact ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr x.1.2
  have hExt := hypercubeOfColorClass_isHypercubeExtension hk hβ comp s hS
  rw [isHypercubeExtension_def] at hExt
  have hQ'0 : Q' (fun _ ↦ false) = iso β.1 := congrArg iso hExt.1
  have hd'_ne : ∀ x : S, d' ≠ (iso β.1) (embed x) := fun x ↦
    freeColorTransport_notMem_range hk iso hβ (hx_c x) ⟨d₂, hd₂⟩
  have hQ'1 : ∀ (x : S) (f : S → Bool), f x = true → (∀ y : S, y ≠ x → f y = false) →
      Q' f (embed x) = d' ∧ ∀ w : W, w ≠ embed x → Q' f w = (iso β.1) w := by
    intro x f hfx hother
    have hQf : Qβ f = (s.1 x.1).1.1 := hExt.2 x f hfx hother
    have hfree : d₂ ∈ freeColors G k β.1 (eβ x.1.1) :=
      compl_compColorImage_subset_freeColors β.1 c (hx_c x) (Finset.mem_compl.mpr hd₂)
    have hfree' : d' ∈ freeColors G' χ' (iso β.1) (embed x) :=
      freeColorTransport_mem_freeColors hk iso hβ (hx_c x) ⟨d₂, hd₂⟩
    have hrecol : Q' f = (iso β.1).recolorVertex (embed x) d'
        (fun w hwx ↦ (mem_freeColors.mp hfree').2 w hwx.symm) := by
      change iso (Qβ f) = _
      rw [hQf, validColorSelectionOfFree_apply_val hk hβ c d₂ hd₂ x.1 hfree]
      exact iso_recolorVertex_eq_freeColorTransport hk iso hβ (hx_c x) ⟨d₂, hd₂⟩ hfree hfree'
    rw [hrecol]
    exact ⟨Coloring.recolorVertex_self _ _ _ _,
      fun w hw ↦ Coloring.recolorVertex_of_ne _ _ _ _ hw⟩
  have heval :=
    recoloringGraph_hypercube_eval_of_embed embed (iso β.1) d' hQ'0 hd'_ne hQ'1 (fun _ ↦ true)
  have hQ'top : Q' (fun _ ↦ true) = iso γ.1 := congrArg iso hQβ_top
  have hb'_const : ∀ v ∈ compColorClass α c a.1, (iso β.1) (φβ v) = b' := by
    intro v hv
    exact compColorClass_const_of_iso hk iso hβ (hclass_eq ▸ hv) (hclass_eq ▸ hv₀_mem)
  have hQ_ne : Q.Nonempty := ⟨φβ (mem_compColorImage.mp a.2).choose, _, hv₀_mem, rfl⟩
  have hbd' : b' ≠ d' := (freeColorTransport_notMem_range hk iso hβ hv₀_spec.1 ⟨d₂, hd₂⟩).symm
  have hmem_iff : ∀ w : W, w ∈ Q ↔ ∃ x : S, embed x = w := by
    intro w
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv_β : v ∈ compColorClass β.1 c d₁ := hclass_eq ▸ hv
      have hv_mem : eβ.symm v ∈ comp.supp := by
        refine ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr ?_
        change v ∈ eβ.connectedComponentEquiv comp
        rw [hc]
        exact (mem_compColorClass.mp hv_β).1
      refine ⟨⟨⟨eβ.symm v, hv_mem⟩, by simpa [S, eβ.apply_symm_apply] using hv_β⟩, ?_⟩
      exact congrArg φβ (eβ.apply_symm_apply v)
    · rintro ⟨x, rfl⟩
      exact ⟨eβ x.1.1, hclass_eq.symm ▸ x.2, rfl⟩
  refine ⟨?_, Set.ncard_image_of_injective _ φβ.injective, hb'_const⟩
  rw [hasLLGPrimeEdgeLabel_def]
  refine ⟨hlab_d.1, hQ_ne, hbd', fun w hw ↦ ⟨?_, ?_⟩, fun w hw ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := hw
    exact hb'_const v hv
  · obtain ⟨x, rfl⟩ := (hmem_iff w).mp hw
    rw [← hQ'top]
    exact heval.1 x rfl
  · have hno : ∀ x : S, embed x ≠ w := fun x hxw ↦ hw ((hmem_iff w).mpr ⟨x, hxw⟩)
    rw [← hQ'top]
    exact (heval.2.2 w hno).symm

/-- Every edge of `linkGraph α` admits a `HasLLGPrimeEdgeLabel` edge label in `L'_{[α]}`. -/
theorem hasLLGPrimeEdgeLabel_exists_of_adj [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {β γ : linkOrbit α}
    (hadj : (linkGraph α).Adj β γ) :
    ∃ Q : Set W, ∃ c'₁ c'₂ : Fin χ', HasLLGPrimeEdgeLabel iso α β γ Q c'₁ c'₂ := by
  obtain ⟨c, a, hlab⟩ := hasLLGEdgeLabel_exists_of_adj hadj
  exact ⟨_, _, _, (hasLLGPrimeEdgeLabel_of_hasLLGEdgeLabel hk iso hα hlab).1⟩

/-- Correspondence between `HasLLGEdgeLabel` in `L_{[α]}` and `HasLLGPrimeEdgeLabel` in
`L'_{[α]}`: `Q' = subgraphEmbed hk iso hβ '' compColorClass α c a.1`,
`|Q'| = |compColorClass α c a.1|`, `iso β.1` is constant with value `b'` on `Q'`, and
`d' = freeColorTransport hk iso hβ c ⟨d₂, _⟩`. -/
theorem hypercube_to_part_change [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {β γ : linkOrbit α}
    {c : G.ConnectedComponent} {a : compColorImage α c} {d₁ d₂ : Fin k}
    (hlab : HasLLGEdgeLabel α β γ c a d₁ d₂)
    {Q' : Set W} {b' d' : Fin χ'}
    (hprime : HasLLGPrimeEdgeLabel iso α β γ Q' b' d') :
    let hβ : IsLinkColoring β.1 := β.2.isLinkColoring_iff.mp hα
    let hd₂ : d₂ ∉ compColorImage β.1 c := notMem_compColorImage_of_hasLLGEdgeLabel hlab
    Q' = subgraphEmbed hk iso hβ '' compColorClass α c a.1 ∧
      Q'.ncard = (compColorClass α c a.1).ncard ∧
      (∀ v ∈ compColorClass α c a.1, (iso β.1) (subgraphEmbed hk iso hβ v) = b') ∧
      d' = freeColorTransport hk iso hβ c ⟨d₂, hd₂⟩ := by
  intro hβ hd₂
  obtain ⟨hp, hncard, hconst⟩ := hasLLGPrimeEdgeLabel_of_hasLLGEdgeLabel hk iso hα hlab
  obtain ⟨hQ, hb', hd'⟩ := hasLLGPrimeEdgeLabel_unique hprime hp
  refine ⟨hQ, ?_, ?_, hd'⟩
  · rw [hQ]
    exact hncard
  · intro v hv
    rw [hb']
    exact hconst v hv

/-- Same component, distinct parts changing to the SAME free color `d` in `L_{[α]}` transport to
disjoint parts `Q₁, Q₂` with distinct initial colors `b'₁ ≠ b'₂` and the same target free color
`d'₁ = d'₂` distinct from both `b'₁` and `b'₂` in `L'_{[α]}`. -/
theorem same_free_color_in_G' [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {β γ₁ γ₂ : linkOrbit α}
    {c : G.ConnectedComponent} {p₁ p₂ : compColorImage α c} {b₁ b₂ d : Fin k}
    {Q₁ Q₂ : Set W} {b'₁ d'₁ b'₂ d'₂ : Fin χ'}
    (hp : p₁ ≠ p₂)
    (hlab₁ : HasLLGEdgeLabel α β γ₁ c p₁ b₁ d)
    (hlab₂ : HasLLGEdgeLabel α β γ₂ c p₂ b₂ d)
    (hp₁ : HasLLGPrimeEdgeLabel iso α β γ₁ Q₁ b'₁ d'₁)
    (hp₂ : HasLLGPrimeEdgeLabel iso α β γ₂ Q₂ b'₂ d'₂) :
    Disjoint Q₁ Q₂ ∧ b'₁ ≠ b'₂ ∧ d'₁ = d'₂ ∧ b'₁ ≠ d'₁ ∧ b'₂ ≠ d'₁ := by
  let hβ : IsLinkColoring β.1 := β.2.isLinkColoring_iff.mp hα
  let φβ := subgraphEmbed hk iso hβ
  obtain ⟨hQ₁, _, hconst₁, hd'₁⟩ := hypercube_to_part_change hk iso hα hlab₁ hp₁
  obtain ⟨hQ₂, _, hconst₂, hd'₂⟩ := hypercube_to_part_change hk iso hα hlab₂ hp₂
  have hd_eq : d'₁ = d'₂ := hd'₁.trans hd'₂.symm
  have hdisj : Disjoint Q₁ Q₂ := by
    rw [hQ₁, hQ₂]
    exact Set.disjoint_image_of_injective φβ.injective
      (compColorClass_disjoint (Or.inr (Subtype.coe_ne_coe.mpr hp)))
  have hb_ne : b'₁ ≠ b'₂ := by
    obtain ⟨v₁, hv₁, hαv₁⟩ := mem_compColorImage.mp p₁.2
    obtain ⟨v₂, hv₂, hαv₂⟩ := mem_compColorImage.mp p₂.2
    have h1 := hconst₁ v₁ (mem_compColorClass.mpr ⟨hv₁, hαv₁⟩)
    have h2 := hconst₂ v₂ (mem_compColorClass.mpr ⟨hv₂, hαv₂⟩)
    intro heq
    have hβ_eq : β.1 v₁ = β.1 v₂ :=
      (iso_subgraphEmbed_eq_iff hk iso hβ hv₁ hv₂).mp (h1.trans (heq.trans h2.symm))
    have hp_eq : partColor α β.1 c p₁ = partColor α β.1 c p₂ := by
      rw [partColor_eq_of_areEquivalent β.2 hv₁ hαv₁,
        partColor_eq_of_areEquivalent β.2 hv₂ hαv₂]
      exact hβ_eq
    exact hp (partColor_injective α β c hp_eq)
  have hbd₁ : b'₁ ≠ d'₁ := ((hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp hp₁).2.2.1
  have hbd₂ : b'₂ ≠ d'₁ := by
    rw [hd_eq]
    exact ((hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp hp₂).2.2.1
  exact ⟨hdisj, hb_ne, hd_eq, hbd₁, hbd₂⟩

/-- Same component, distinct parts changing to DIFFERENT free colors `d₁ ≠ d₂` in `L_{[α]}`
transport to disjoint parts `Q₁, Q₂` with pairwise distinct colors `b'₁, b'₂, d'₁, d'₂` in
`L'_{[α]}`. -/
theorem diff_free_color_in_G' [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {β γ₁ γ₂ : linkOrbit α}
    {c : G.ConnectedComponent} {p₁ p₂ : compColorImage α c} {b₁ b₂ d₁ d₂ : Fin k}
    {Q₁ Q₂ : Set W} {b'₁ d'₁ b'₂ d'₂ : Fin χ'}
    (hp : p₁ ≠ p₂) (hd : d₁ ≠ d₂)
    (hlab₁ : HasLLGEdgeLabel α β γ₁ c p₁ b₁ d₁)
    (hlab₂ : HasLLGEdgeLabel α β γ₂ c p₂ b₂ d₂)
    (hp₁ : HasLLGPrimeEdgeLabel iso α β γ₁ Q₁ b'₁ d'₁)
    (hp₂ : HasLLGPrimeEdgeLabel iso α β γ₂ Q₂ b'₂ d'₂) :
    Disjoint Q₁ Q₂ ∧ b'₁ ≠ b'₂ ∧ d'₁ ≠ d'₂ ∧
      b'₁ ≠ d'₁ ∧ b'₁ ≠ d'₂ ∧ b'₂ ≠ d'₁ ∧ b'₂ ≠ d'₂ := by
  let hβ : IsLinkColoring β.1 := β.2.isLinkColoring_iff.mp hα
  let φβ := subgraphEmbed hk iso hβ
  obtain ⟨hQ₁, _, hconst₁, hd'₁⟩ := hypercube_to_part_change hk iso hα hlab₁ hp₁
  obtain ⟨hQ₂, _, hconst₂, hd'₂⟩ := hypercube_to_part_change hk iso hα hlab₂ hp₂
  have hdisj : Disjoint Q₁ Q₂ := by
    rw [hQ₁, hQ₂]
    exact Set.disjoint_image_of_injective φβ.injective
      (compColorClass_disjoint (Or.inr (Subtype.coe_ne_coe.mpr hp)))
  obtain ⟨v₁, hv₁, hαv₁⟩ := mem_compColorImage.mp p₁.2
  obtain ⟨v₂, hv₂, hαv₂⟩ := mem_compColorImage.mp p₂.2
  have h1 := hconst₁ v₁ (mem_compColorClass.mpr ⟨hv₁, hαv₁⟩)
  have h2 := hconst₂ v₂ (mem_compColorClass.mpr ⟨hv₂, hαv₂⟩)
  have hb_ne : b'₁ ≠ b'₂ := by
    intro heq
    have hβ_eq : β.1 v₁ = β.1 v₂ :=
      (iso_subgraphEmbed_eq_iff hk iso hβ hv₁ hv₂).mp (h1.trans (heq.trans h2.symm))
    have hp_eq : partColor α β.1 c p₁ = partColor α β.1 c p₂ := by
      rw [partColor_eq_of_areEquivalent β.2 hv₁ hαv₁,
        partColor_eq_of_areEquivalent β.2 hv₂ hαv₂]
      exact hβ_eq
    exact hp (partColor_injective α β c hp_eq)
  have hd_ne : d'₁ ≠ d'₂ := by
    rw [hd'₁, hd'₂]
    intro heq
    exact hd (congrArg Subtype.val (freeColorTransport_injective hk iso hβ c heq))
  have hbd₁₁ : b'₁ ≠ d'₁ := ((hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp hp₁).2.2.1
  have hbd₂₂ : b'₂ ≠ d'₂ := ((hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp hp₂).2.2.1
  have hbd₁₂ : b'₁ ≠ d'₂ := by
    rw [← h1, hd'₂]
    exact (freeColorTransport_notMem_range hk iso hβ hv₁ _).symm
  have hbd₂₁ : b'₂ ≠ d'₁ := by
    rw [← h2, hd'₁]
    exact (freeColorTransport_notMem_range hk iso hβ hv₂ _).symm
  exact ⟨hdisj, hb_ne, hd_ne, hbd₁₁, hbd₁₂, hbd₂₁, hbd₂₂⟩

/-- Same component, same part `p` changing to DIFFERENT free colors `d₁ ≠ d₂` in `L_{[α]}`
transport to the SAME subset `Q₁ = Q₂` with the same initial color `b'₁ = b'₂` and distinct target
colors `d'₁ ≠ d'₂` in `L'_{[α]}`. -/
theorem same_part_diff_free_color_in_G' [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {β γ₁ γ₂ : linkOrbit α}
    {c : G.ConnectedComponent} {p : compColorImage α c} {b d₁ d₂ : Fin k}
    {Q₁ Q₂ : Set W} {b'₁ d'₁ b'₂ d'₂ : Fin χ'}
    (hd : d₁ ≠ d₂)
    (hlab₁ : HasLLGEdgeLabel α β γ₁ c p b d₁)
    (hlab₂ : HasLLGEdgeLabel α β γ₂ c p b d₂)
    (hp₁ : HasLLGPrimeEdgeLabel iso α β γ₁ Q₁ b'₁ d'₁)
    (hp₂ : HasLLGPrimeEdgeLabel iso α β γ₂ Q₂ b'₂ d'₂) :
    Q₁ = Q₂ ∧ b'₁ = b'₂ ∧ d'₁ ≠ d'₂ ∧ b'₁ ≠ d'₁ ∧ b'₁ ≠ d'₂ := by
  let hβ : IsLinkColoring β.1 := β.2.isLinkColoring_iff.mp hα
  obtain ⟨hQ₁, _, hconst₁, hd'₁⟩ := hypercube_to_part_change hk iso hα hlab₁ hp₁
  obtain ⟨hQ₂, _, hconst₂, hd'₂⟩ := hypercube_to_part_change hk iso hα hlab₂ hp₂
  have hQ : Q₁ = Q₂ := hQ₁.trans hQ₂.symm
  obtain ⟨v, hv, hαv⟩ := mem_compColorImage.mp p.2
  have hb_eq : b'₁ = b'₂ :=
    (hconst₁ v (mem_compColorClass.mpr ⟨hv, hαv⟩)).symm.trans
      (hconst₂ v (mem_compColorClass.mpr ⟨hv, hαv⟩))
  have hd_ne : d'₁ ≠ d'₂ := by
    rw [hd'₁, hd'₂]
    intro heq
    exact hd (congrArg Subtype.val (freeColorTransport_injective hk iso hβ c heq))
  have hbd₁ : b'₁ ≠ d'₁ := ((hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp hp₁).2.2.1
  have hbd₂ : b'₁ ≠ d'₂ := by
    rw [hb_eq]
    exact ((hasLLGPrimeEdgeLabel_def _ _ _ _ _ _ _).mp hp₂).2.2.1
  exact ⟨hQ, hb_eq, hd_ne, hbd₁, hbd₂⟩

/-- Distinct components `c₁ ≠ c₂` changing parts `p₁, p₂` in `L_{[α]}` transport to disjoint
parts `Q₁, Q₂` in `L'_{[α]}`. -/
theorem cross_comp_disjoint_in_G' [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {β γ₁ γ₂ : linkOrbit α}
    {c₁ c₂ : G.ConnectedComponent} {p₁ : compColorImage α c₁} {p₂ : compColorImage α c₂}
    {b₁ d₁ b₂ d₂ : Fin k} {Q₁ Q₂ : Set W} {b'₁ d'₁ b'₂ d'₂ : Fin χ'}
    (hc : c₁ ≠ c₂)
    (hlab₁ : HasLLGEdgeLabel α β γ₁ c₁ p₁ b₁ d₁)
    (hlab₂ : HasLLGEdgeLabel α β γ₂ c₂ p₂ b₂ d₂)
    (hp₁ : HasLLGPrimeEdgeLabel iso α β γ₁ Q₁ b'₁ d'₁)
    (hp₂ : HasLLGPrimeEdgeLabel iso α β γ₂ Q₂ b'₂ d'₂) :
    Disjoint Q₁ Q₂ := by
  let hβ : IsLinkColoring β.1 := β.2.isLinkColoring_iff.mp hα
  let φβ := subgraphEmbed hk iso hβ
  obtain ⟨hQ₁, _⟩ := hypercube_to_part_change hk iso hα hlab₁ hp₁
  obtain ⟨hQ₂, _⟩ := hypercube_to_part_change hk iso hα hlab₂ hp₂
  rw [hQ₁, hQ₂]
  exact Set.disjoint_image_of_injective φβ.injective (compColorClass_disjoint (Or.inl hc))

end HypercubeEdgeTransport

end Papers.arxiv_2504_20978
