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

public import Papers.arxiv_2504_20978.Gluing

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma

/-!
# Surgery Extension of Colorings to `G'`

This module formalizes the surgery extension lemma (`lem:all_extend`) from Shamil Asgarli, Sara
Krehbiel, and Howard W. Levinson, "Coloring graphs as complete graph invariants"
(`arXiv:2504.20978`).

Given `iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ')` with `G.chromaticNumber < k`
and a link `k`-coloring `α`, the surgery map `liftColoring hk iso hα` transports any proper
`k`-coloring `β` of `G` to a proper `χ'`-coloring of `G'` by applying `gluingColorMap` on
`Set.range (subgraphEmbed hk iso hα)` and keeping `iso α` fixed on `lockedSet hk iso hα`.
Counting recoloring-graph degrees across `[α]` proves that `liftColoring` is a neighbor-surjective
induced embedding `G.recoloringGraph (Fin k) ↪g G'.recoloringGraph (Fin χ')`, which preserves
`IsAbstractLinkVertex` and yields `lem_all_extend`.

All results are formalised under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_20978

open SimpleGraph

section SurgeryLifting

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} {k χ' : ℕ}

private lemma diffVertex_ne_local {U : Type*} {H : SimpleGraph U} {m : ℕ}
    {c₁ c₂ : H.Coloring (Fin m)} (h : c₂ ∈ (H.recoloringGraph (Fin m)).neighborSet c₁) :
    c₁ (diffVertex h) ≠ c₂ (diffVertex h) := by
  rw [diffVertex_def]
  exact (recoloringGraph_adj_iff_existsUnique.mp h).choose_spec.1

private lemma diffVertex_unique_local {U : Type*} {H : SimpleGraph U} {m : ℕ}
    {c₁ c₂ : H.Coloring (Fin m)} (h : c₂ ∈ (H.recoloringGraph (Fin m)).neighborSet c₁)
    {u : U} (hu : u ≠ diffVertex h) :
    c₂ u = c₁ u := by
  rw [diffVertex_def] at hu
  by_contra hne
  exact hu ((recoloringGraph_adj_iff_existsUnique.mp h).choose_spec.2 u (Ne.symm hne))

/-- Surgery lift `β̃_{G'} : G'.Coloring (Fin χ')` of an arbitrary `k`-coloring `β` of `G` using
the gluing data `(gluingColorMap hk iso hα, subgraphEmbed hk iso hα)` and keeping `iso α` fixed
on `lockedSet hk iso hα`. -/
noncomputable def liftColoring [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (β : G.Coloring (Fin k)) : G'.Coloring (Fin χ') := by
  classical
  refine Coloring.mk (fun w ↦
    if hw : w ∈ Set.range (subgraphEmbed hk iso hα) then
      gluingColorMap hk iso hα (G.connectedComponentMk hw.choose) (β hw.choose)
    else
      iso α w) ?_
  intro w₁ w₂ hadj heq
  split_ifs at heq with hw₁ hw₂ hw₂
  · let u₁ := hw₁.choose
    let u₂ := hw₂.choose
    have h₁ : subgraphEmbed hk iso hα u₁ = w₁ := hw₁.choose_spec
    have h₂ : subgraphEmbed hk iso hα u₂ = w₂ := hw₂.choose_spec
    have hadj' : G'.Adj (subgraphEmbed hk iso hα u₁) (subgraphEmbed hk iso hα u₂) := by
      rwa [h₁, h₂]
    by_cases hcomp : G.connectedComponentMk u₁ = G.connectedComponentMk u₂
    · have hGadj : G.Adj u₁ u₂ :=
        (subgraphEmbed_adj_iff_of_same_comp hk iso hα (G.connectedComponentMk u₁)
          rfl hcomp.symm).mp hadj'
      rw [hcomp] at heq
      exact β.valid hGadj (gluingColorMap_injective hk iso hα _ heq)
    · have hdisj := disjoint_palettes_of_adj hk iso hα hcomp rfl rfl hadj'
      exact Set.disjoint_left.mp hdisj ⟨β u₁, rfl⟩ ⟨β u₂, heq.symm⟩
  · have hadj' : G'.Adj (subgraphEmbed hk iso hα hw₁.choose) w₂ := by
      rwa [hw₁.choose_spec]
    exact locked_neighbor_notMem_palette hk iso hα rfl (mem_lockedSet.mpr hw₂) hadj'
      ⟨β hw₁.choose, heq⟩
  · have hadj' : G'.Adj (subgraphEmbed hk iso hα hw₂.choose) w₁ := by
      rw [hw₂.choose_spec]
      exact hadj.symm
    exact locked_neighbor_notMem_palette hk iso hα rfl (mem_lockedSet.mpr hw₁) hadj'
      ⟨β hw₂.choose, heq.symm⟩
  · exact (iso α).valid hadj heq

/-- Evaluation of `liftColoring` on vertices in `Set.range (subgraphEmbed hk iso hα)`. -/
theorem liftColoring_subgraphEmbed [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (β : G.Coloring (Fin k)) (v : V) :
    liftColoring hk iso hα β (subgraphEmbed hk iso hα v) =
      gluingColorMap hk iso hα (G.connectedComponentMk v) (β v) := by
  classical
  have hv : subgraphEmbed hk iso hα v ∈ Set.range (subgraphEmbed hk iso hα) := ⟨v, rfl⟩
  change (if hw : subgraphEmbed hk iso hα v ∈ Set.range (subgraphEmbed hk iso hα) then
      gluingColorMap hk iso hα (G.connectedComponentMk hw.choose) (β hw.choose)
    else iso α (subgraphEmbed hk iso hα v)) = _
  simp only [hv, ↓reduceDIte]
  have hch : hv.choose = v := (subgraphEmbed hk iso hα).injective hv.choose_spec
  rw [hch]

/-- Evaluation of `liftColoring` on vertices in `lockedSet hk iso hα`. -/
@[simp]
theorem liftColoring_lockedSet [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (β : G.Coloring (Fin k)) {w : W} (hw : w ∈ lockedSet hk iso hα) :
    liftColoring hk iso hα β w = iso α w := by
  classical
  have hnot : w ∉ Set.range (subgraphEmbed hk iso hα) := mem_lockedSet.mp hw
  change (if hw' : w ∈ Set.range (subgraphEmbed hk iso hα) then
      gluingColorMap hk iso hα (G.connectedComponentMk hw'.choose) (β hw'.choose)
    else iso α w) = _
  simp only [hnot, ↓reduceDIte]

/-- For every equivalent link coloring `β ∈ linkOrbit α`, `liftColoring` agrees with `iso β.1`. -/
theorem liftColoring_eq_iso_of_areEquivalent [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (β : linkOrbit α) :
    liftColoring hk iso hα β.1 = iso β.1 := by
  refine DFunLike.ext _ _ fun w ↦ ?_
  by_cases hw : w ∈ Set.range (subgraphEmbed hk iso hα)
  · rcases hw with ⟨v, rfl⟩
    rw [liftColoring_subgraphEmbed, cor_gluing_relations hk iso hα β rfl]
  · rw [liftColoring_lockedSet hk iso hα β.1 (mem_lockedSet.mpr hw),
      cor_equivalent_links_agree_on_L hk iso hα β (mem_lockedSet.mpr hw)]

/-- `liftColoring` is injective on `G.Coloring (Fin k)`. -/
theorem liftColoring_injective [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) :
    Function.Injective (liftColoring hk iso hα) := by
  intro β₁ β₂ heq
  refine DFunLike.ext _ _ fun v ↦ ?_
  have hv := DFunLike.congr_fun heq (subgraphEmbed hk iso hα v)
  rw [liftColoring_subgraphEmbed, liftColoring_subgraphEmbed] at hv
  exact gluingColorMap_injective hk iso hα _ hv

private noncomputable def neighborSetEquivSigmaFreeColors {U : Type*} {H : SimpleGraph U}
    {m : ℕ} (c : H.Coloring (Fin m)) :
    (H.recoloringGraph (Fin m)).neighborSet c ≃ Σ u : U, freeColors H m c u where
  toFun x :=
    ⟨diffVertex x.2, ⟨x.1 (diffVertex x.2),
      mem_freeColors.mpr ⟨(diffVertex_ne_local x.2).symm, fun u hu heq ↦
        x.1.valid hu (by
          rw [diffVertex_unique_local x.2 (H.ne_of_adj hu), heq])⟩⟩⟩
  invFun p :=
    ⟨c.recolorVertex p.1 p.2.1 (fun u hu ↦ (mem_freeColors.mp p.2.2).2 u hu.symm),
      recolorVertex_mem_neighborSet p.2.2⟩
  left_inv x := by
    refine Subtype.ext (DFunLike.ext _ _ fun u ↦ ?_)
    dsimp only
    by_cases hu : u = diffVertex x.2
    · subst hu
      exact Coloring.recolorVertex_self _ _ _ _
    · exact (Coloring.recolorVertex_of_ne _ _ _ _ hu).trans (diffVertex_unique_local x.2 hu).symm
  right_inv p := by
    have hmem : c.recolorVertex p.1 p.2.1 (fun u hu ↦ (mem_freeColors.mp p.2.2).2 u hu.symm) ∈
        (H.recoloringGraph (Fin m)).neighborSet c :=
      recolorVertex_mem_neighborSet p.2.2
    have hdiff : diffVertex hmem = p.1 := by
      have hne : c p.1 ≠ c.recolorVertex p.1 p.2.1
          (fun u hu ↦ (mem_freeColors.mp p.2.2).2 u hu.symm) p.1 := by
        rw [Coloring.recolorVertex_self]
        exact (mem_freeColors.mp p.2.2).1.symm
      by_contra hne'
      exact hne (diffVertex_unique_local hmem (Ne.symm hne')).symm
    dsimp only
    refine Sigma.ext hdiff ?_
    refine (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hdiff])).mpr ?_
    dsimp only
    rw [hdiff]
    exact Coloring.recolorVertex_self _ _ _ _

private lemma card_neighborSet_eq_sum_freeColors {U : Type*} [Fintype U] {H : SimpleGraph U}
    {m : ℕ} (c : H.Coloring (Fin m)) :
    Nat.card ((H.recoloringGraph (Fin m)).neighborSet c) =
      ∑ u : U, (freeColors H m c u).card := by
  classical
  rw [Nat.card_congr (neighborSetEquivSigmaFreeColors c), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ Fintype.card_coe _

private lemma freeColors_image_subset_liftColoring [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (β : G.Coloring (Fin k)) (u : V) :
    (freeColors G k β u).image (gluingColorMap hk iso hα (G.connectedComponentMk u)) ⊆
      freeColors G' χ' (liftColoring hk iso hα β) (subgraphEmbed hk iso hα u) := by
  classical
  intro c' hc'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc'
  obtain ⟨hane, hadj_β⟩ := mem_freeColors.mp ha
  refine mem_freeColors.mpr ⟨?_, fun z hz heq ↦ ?_⟩
  · rw [liftColoring_subgraphEmbed]
    exact fun h ↦ hane (gluingColorMap_injective hk iso hα _ h)
  · by_cases hz_mem : z ∈ Set.range (subgraphEmbed hk iso hα)
    · rcases hz_mem with ⟨v, rfl⟩
      rw [liftColoring_subgraphEmbed] at heq
      by_cases hcomp : G.connectedComponentMk u = G.connectedComponentMk v
      · have hGadj : G.Adj v u :=
          (subgraphEmbed_adj_iff_of_same_comp hk iso hα (G.connectedComponentMk u)
            hcomp.symm rfl).mp hz
        rw [← hcomp] at heq
        exact hadj_β v hGadj (gluingColorMap_injective hk iso hα _ heq)
      · have hdisj := disjoint_palettes_of_adj hk iso hα hcomp rfl rfl hz.symm
        exact Set.disjoint_left.mp hdisj ⟨a, rfl⟩ ⟨β v, heq⟩
    · rw [liftColoring_lockedSet hk iso hα β (mem_lockedSet.mpr hz_mem)] at heq
      exact locked_neighbor_notMem_palette hk iso hα rfl (mem_lockedSet.mpr hz_mem) hz.symm
        ⟨a, heq.symm⟩

private lemma linkOrbit_freeColors_exact [Finite V] [Finite W]
    (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (γ : linkOrbit α) :
    (∀ w ∈ lockedSet hk iso hα, freeColors G' χ' (iso γ.1) w = ∅) ∧
    (∀ u : V, freeColors G' χ' (iso γ.1) (subgraphEmbed hk iso hα u) =
      (freeColors G k γ.1 u).image (gluingColorMap hk iso hα (G.connectedComponentMk u))) := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let φ := subgraphEmbed hk iso hα
  let ψ := gluingColorMap hk iso hα
  have hsub : ∀ u : V, (freeColors G k γ.1 u).image (ψ (G.connectedComponentMk u)) ⊆
      freeColors G' χ' (iso γ.1) (φ u) := fun u ↦ by
    rw [← liftColoring_eq_iso_of_areEquivalent hk iso hα γ]
    exact freeColors_image_subset_liftColoring hk iso hα γ.1 u
  have hcard_le : ∀ u : V, (freeColors G k γ.1 u).card ≤
      (freeColors G' χ' (iso γ.1) (φ u)).card := fun u ↦ by
    calc (freeColors G k γ.1 u).card
      _ = ((freeColors G k γ.1 u).image (ψ (G.connectedComponentMk u))).card :=
          (Finset.card_image_of_injective _ (gluingColorMap_injective hk iso hα _)).symm
      _ ≤ (freeColors G' χ' (iso γ.1) (φ u)).card := Finset.card_le_card (hsub u)
  have hdeg : ∑ u : V, (freeColors G k γ.1 u).card =
      ∑ w : W, (freeColors G' χ' (iso γ.1) w).card := by
    rw [← card_neighborSet_eq_sum_freeColors, ← card_neighborSet_eq_sum_freeColors]
    exact Nat.card_congr (neighborSetIso iso γ.1).toEquiv
  let S : Finset W := Finset.univ.image φ
  have hsum_S : ∑ w ∈ S, (freeColors G' χ' (iso γ.1) w).card =
      ∑ u : V, (freeColors G' χ' (iso γ.1) (φ u)).card :=
    Finset.sum_image fun _ _ _ _ h ↦ φ.injective h
  have hsum_split : ∑ w : W, (freeColors G' χ' (iso γ.1) w).card =
      (∑ w ∈ S, (freeColors G' χ' (iso γ.1) w).card) +
      (∑ w ∈ Sᶜ, (freeColors G' χ' (iso γ.1) w).card) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  have hsum_le : ∑ u : V, (freeColors G k γ.1 u).card ≤
      ∑ u : V, (freeColors G' χ' (iso γ.1) (φ u)).card :=
    Finset.sum_le_sum fun u _ ↦ hcard_le u
  have hsum_eq : ∑ u : V, (freeColors G k γ.1 u).card =
      ∑ u : V, (freeColors G' χ' (iso γ.1) (φ u)).card := by
    omega
  have hcompl_zero : ∑ w ∈ Sᶜ, (freeColors G' χ' (iso γ.1) w).card = 0 := by omega
  have hzero : ∀ w ∈ Sᶜ, (freeColors G' χ' (iso γ.1) w).card = 0 :=
    Finset.sum_eq_zero_iff.mp hcompl_zero
  have heq_u : ∀ u : V, (freeColors G k γ.1 u).card =
      (freeColors G' χ' (iso γ.1) (φ u)).card := fun u ↦
    (Finset.sum_eq_sum_iff_of_le (fun x _ ↦ hcard_le x)).mp hsum_eq u (Finset.mem_univ u)
  refine ⟨fun w hw ↦ ?_, fun u ↦ ?_⟩
  · have hwS : w ∈ Sᶜ := by
      rw [Finset.mem_compl, Finset.mem_image]
      rintro ⟨v, _, rfl⟩
      exact (mem_lockedSet.mp hw) ⟨v, rfl⟩
    exact Finset.card_eq_zero.mp (hzero w hwS)
  · refine (Finset.eq_of_subset_of_card_le (hsub u) ?_).symm
    rw [Finset.card_image_of_injective _ (gluingColorMap_injective hk iso hα _), heq_u u]

private lemma locked_has_locked_neighbor_of_color [Finite V] [Finite W]
    (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    {w : W} (hw : w ∈ lockedSet hk iso hα) {c' : Fin χ'} (hc' : c' ≠ iso α w) :
    ∃ z ∈ lockedSet hk iso hα, G'.Adj w z ∧ iso α z = c' := by
  obtain ⟨γ, hγ_avoid⟩ := exists_linkOrbit_avoiding_color_on_subgraph hk iso hα c'
  have hnot_free : c' ∉ freeColors G' χ' (iso γ.1) w := by
    rw [(linkOrbit_freeColors_exact hk iso hα γ).1 w hw]
    simp
  rw [mem_freeColors, not_and_or] at hnot_free
  have hne : c' ≠ iso γ.1 w := by
    rwa [cor_equivalent_links_agree_on_L hk iso hα γ hw]
  rcases hnot_free with h | h
  · exact False.elim (h hne)
  · push Not at h
    obtain ⟨z, hzw, hzc'⟩ := h
    have hzL : z ∈ lockedSet hk iso hα := mem_lockedSet.mpr (by
      rintro ⟨v, rfl⟩
      exact hγ_avoid v hzc')
    rw [cor_equivalent_links_agree_on_L hk iso hα γ hzL] at hzc'
    exact ⟨z, hzL, hzw.symm, hzc'⟩

private lemma subgraph_has_locked_neighbor_of_color [Finite V] [Finite W]
    (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (u : V) {c' : Fin χ'}
    (hc' : c' ∉ Set.range (gluingColorMap hk iso hα (G.connectedComponentMk u))) :
    ∃ z ∈ lockedSet hk iso hα, G'.Adj (subgraphEmbed hk iso hα u) z ∧ iso α z = c' := by
  obtain ⟨γ, hγ_avoid⟩ := exists_linkOrbit_avoiding_color_on_subgraph hk iso hα c'
  have hnot_free : c' ∉ freeColors G' χ' (iso γ.1) (subgraphEmbed hk iso hα u) := by
    rw [(linkOrbit_freeColors_exact hk iso hα γ).2 u]
    intro hmem
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
    exact hc' ⟨a, ha⟩
  rw [mem_freeColors, not_and_or] at hnot_free
  have hne : c' ≠ iso γ.1 (subgraphEmbed hk iso hα u) := by
    intro heq
    rw [cor_gluing_relations hk iso hα γ (c := G.connectedComponentMk u) rfl] at heq
    exact hc' ⟨γ.1 u, heq.symm⟩
  rcases hnot_free with h | h
  · exact False.elim (h hne)
  · push Not at h
    obtain ⟨z, hzu, hzc'⟩ := h
    have hzL : z ∈ lockedSet hk iso hα := mem_lockedSet.mpr (by
      rintro ⟨v, rfl⟩
      exact hγ_avoid v hzc')
    rw [cor_equivalent_links_agree_on_L hk iso hα γ hzL] at hzc'
    exact ⟨z, hzL, hzu.symm, hzc'⟩

/-- The surgery map `liftColoring` is an induced subgraph embedding
`G.recoloringGraph (Fin k) ↪g G'.recoloringGraph (Fin χ')`. -/
noncomputable def liftColoringEmbed [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) :
    G.recoloringGraph (Fin k) ↪g G'.recoloringGraph (Fin χ') where
  toFun := liftColoring hk iso hα
  inj' := liftColoring_injective hk iso hα
  map_rel_iff' {β₁ β₂} := by
    simp only [recoloringGraph_adj_iff_existsUnique]
    constructor
    · rintro ⟨w, hw_ne, hw_uniq⟩
      change liftColoring hk iso hα β₁ w ≠ liftColoring hk iso hα β₂ w at hw_ne
      have hw_mem : w ∈ Set.range (subgraphEmbed hk iso hα) := by
        by_contra hnot
        rw [liftColoring_lockedSet hk iso hα β₁ (mem_lockedSet.mpr hnot),
          liftColoring_lockedSet hk iso hα β₂ (mem_lockedSet.mpr hnot)] at hw_ne
        exact hw_ne rfl
      rcases hw_mem with ⟨v, rfl⟩
      refine ⟨v, fun h ↦ hw_ne ?_, fun u hu ↦ ?_⟩
      · rw [liftColoring_subgraphEmbed, liftColoring_subgraphEmbed, h]
      · apply (subgraphEmbed hk iso hα).injective
        refine hw_uniq (subgraphEmbed hk iso hα u) ?_
        change liftColoring hk iso hα β₁ (subgraphEmbed hk iso hα u) ≠
          liftColoring hk iso hα β₂ (subgraphEmbed hk iso hα u)
        rw [liftColoring_subgraphEmbed, liftColoring_subgraphEmbed]
        exact fun h ↦ hu (gluingColorMap_injective hk iso hα _ h)
    · rintro ⟨v, hv_ne, hv_uniq⟩
      refine ⟨subgraphEmbed hk iso hα v, ?_, fun w hw ↦ ?_⟩
      · change liftColoring hk iso hα β₁ (subgraphEmbed hk iso hα v) ≠
          liftColoring hk iso hα β₂ (subgraphEmbed hk iso hα v)
        rw [liftColoring_subgraphEmbed, liftColoring_subgraphEmbed]
        exact fun h ↦ hv_ne (gluingColorMap_injective hk iso hα _ h)
      · change liftColoring hk iso hα β₁ w ≠ liftColoring hk iso hα β₂ w at hw
        by_cases hw_mem : w ∈ Set.range (subgraphEmbed hk iso hα)
        · rcases hw_mem with ⟨u, rfl⟩
          have hu_ne : β₁ u ≠ β₂ u := fun h ↦ hw (by
            rw [liftColoring_subgraphEmbed, liftColoring_subgraphEmbed, h])
          exact congrArg (subgraphEmbed hk iso hα) (hv_uniq u hu_ne)
        · rw [liftColoring_lockedSet hk iso hα β₁ (mem_lockedSet.mpr hw_mem),
            liftColoring_lockedSet hk iso hα β₂ (mem_lockedSet.mpr hw_mem)] at hw
          exact False.elim (hw rfl)

/-- Every neighbor of `liftColoring hk iso hα β` in `G'.recoloringGraph (Fin χ')` lies in the
image of `liftColoring hk iso hα` at a neighbor of `β` in `G.recoloringGraph (Fin k)`. -/
theorem liftColoringEmbed_neighbor_surj [Finite V] [Finite W]
    (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (β : G.Coloring (Fin k)) (γ' : G'.Coloring (Fin χ'))
    (hadj : (G'.recoloringGraph (Fin χ')).Adj (liftColoringEmbed hk iso hα β) γ') :
    ∃ γ : G.Coloring (Fin k),
      (G.recoloringGraph (Fin k)).Adj β γ ∧ liftColoringEmbed hk iso hα γ = γ' := by
  have hmem : γ' ∈ (G'.recoloringGraph (Fin χ')).neighborSet (liftColoring hk iso hα β) := hadj
  let w₀ := diffVertex hmem
  have hw₀_ne : liftColoring hk iso hα β w₀ ≠ γ' w₀ := diffVertex_ne_local hmem
  have hw₀_mem : w₀ ∈ Set.range (subgraphEmbed hk iso hα) := by
    by_contra hnot
    have hw₀L : w₀ ∈ lockedSet hk iso hα := mem_lockedSet.mpr hnot
    have hc' : γ' w₀ ≠ iso α w₀ := by
      rw [liftColoring_lockedSet hk iso hα β hw₀L] at hw₀_ne
      exact hw₀_ne.symm
    obtain ⟨z, hzL, hzw, hzc'⟩ := locked_has_locked_neighbor_of_color hk iso hα hw₀L hc'
    have hγ'z : γ' z = γ' w₀ := by
      rw [diffVertex_unique_local hmem hzw.ne', liftColoring_lockedSet hk iso hα β hzL, hzc']
    exact γ'.valid hzw hγ'z.symm
  rcases hw₀_mem with ⟨v₀, hv₀⟩
  have hγ'_in_range : γ' w₀ ∈ Set.range (gluingColorMap hk iso hα (G.connectedComponentMk v₀)) := by
    by_contra hnot
    obtain ⟨z, hzL, hzv, hzc'⟩ := subgraph_has_locked_neighbor_of_color hk iso hα v₀ hnot
    rw [hv₀] at hzv
    have hγ'z : γ' z = γ' w₀ := by
      rw [diffVertex_unique_local hmem hzv.ne', liftColoring_lockedSet hk iso hα β hzL, hzc']
    exact γ'.valid hzv hγ'z.symm
  rcases hγ'_in_range with ⟨a, ha⟩
  have ha_valid : ∀ u : V, G.Adj v₀ u → β u ≠ a := by
    intro u huv heq
    have hcomp : G.connectedComponentMk u = G.connectedComponentMk v₀ :=
      ConnectedComponent.sound (Adj.reachable huv.symm)
    have hG'adj : G'.Adj (subgraphEmbed hk iso hα u) w₀ := by
      rw [← hv₀]
      exact subgraphEmbed_adj_of_adj hk iso hα huv.symm
    have hγ'u : γ' (subgraphEmbed hk iso hα u) = γ' w₀ := by
      rw [diffVertex_unique_local hmem hG'adj.ne, liftColoring_subgraphEmbed, hcomp, heq, ha]
    exact γ'.valid hG'adj hγ'u
  let γ : G.Coloring (Fin k) := β.recolorVertex v₀ a ha_valid
  have hβγ_eq : liftColoringEmbed hk iso hα γ = γ' := by
    refine DFunLike.ext _ _ fun w ↦ ?_
    by_cases hw : w = w₀
    · subst hw
      change liftColoring hk iso hα γ w₀ = γ' w₀
      rw [← hv₀, liftColoring_subgraphEmbed]
      rw [Coloring.recolorVertex_self, ha, hv₀]
    · rw [diffVertex_unique_local hmem hw]
      change liftColoring hk iso hα γ w = liftColoring hk iso hα β w
      by_cases hw_mem : w ∈ Set.range (subgraphEmbed hk iso hα)
      · rcases hw_mem with ⟨u, rfl⟩
        have huv : u ≠ v₀ := fun h ↦ hw (h ▸ hv₀)
        rw [liftColoring_subgraphEmbed, liftColoring_subgraphEmbed]
        simp [γ, Coloring.recolorVertex_of_ne _ _ _ _ huv]
      · rw [liftColoring_lockedSet hk iso hα γ (mem_lockedSet.mpr hw_mem),
          liftColoring_lockedSet hk iso hα β (mem_lockedSet.mpr hw_mem)]
  have hβγ_adj : (G.recoloringGraph (Fin k)).Adj β γ := by
    rw [← (liftColoringEmbed hk iso hα).map_rel_iff, hβγ_eq]
    exact hadj
  exact ⟨γ, hβγ_adj, hβγ_eq⟩

end SurgeryLifting

section AbstractLinkPreservation

variable {U₁ U₂ : Type*} {C₁ : SimpleGraph U₁} {C₂ : SimpleGraph U₂}

private noncomputable def neighborSetIsoOfSurj (f : C₁ ↪g C₂)
    (hsurj : ∀ x y', C₂.Adj (f x) y' → ∃ y, C₁.Adj x y ∧ f y = y') (α : U₁) :
    C₁.induce (C₁.neighborSet α) ≃g C₂.induce (C₂.neighborSet (f α)) where
  toFun x := ⟨f x.1, f.map_rel_iff.mpr x.2⟩
  invFun y := ⟨(hsurj α y.1 y.2).choose, (hsurj α y.1 y.2).choose_spec.1⟩
  left_inv x := Subtype.ext (f.injective (hsurj α (f x.1) (f.map_rel_iff.mpr x.2)).choose_spec.2)
  right_inv y := Subtype.ext (hsurj α y.1 y.2).choose_spec.2
  map_rel_iff' := f.map_rel_iff

private noncomputable def neighborCliqueEquivOfSurj (f : C₁ ↪g C₂)
    (hsurj : ∀ x y', C₂.Adj (f x) y' → ∃ y, C₁.Adj x y ∧ f y = y') (α : U₁) :
    NeighborClique C₁ α ≃ NeighborClique C₂ (f α) :=
  (neighborSetIsoOfSurj f hsurj α).connectedComponentEquiv

private noncomputable def neighborCliqueSuppEquivOfSurj (f : C₁ ↪g C₂)
    (hsurj : ∀ x y', C₂.Adj (f x) y' → ∃ y, C₁.Adj x y ∧ f y = y')
    (α : U₁) (i : NeighborClique C₁ α) :
    ↥i ≃ ↥(neighborCliqueEquivOfSurj f hsurj α i) where
  toFun x := ⟨neighborSetIsoOfSurj f hsurj α x.1,
    ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr x.2⟩
  invFun y := ⟨(neighborSetIsoOfSurj f hsurj α).symm y.1,
    ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr y.2⟩
  left_inv x := Subtype.ext ((neighborSetIsoOfSurj f hsurj α).left_inv x.1)
  right_inv y := Subtype.ext ((neighborSetIsoOfSurj f hsurj α).right_inv y.1)

private lemma isCliqueNeighborhood_of_surj (f : C₁ ↪g C₂)
    (hsurj : ∀ x y', C₂.Adj (f x) y' → ∃ y, C₁.Adj x y ∧ f y = y') (α : U₁) :
    isCliqueNeighborhood C₂ (f α) ↔ isCliqueNeighborhood C₁ α := by
  let e := neighborSetIsoOfSurj f hsurj α
  simp only [isCliqueNeighborhood_iff]
  constructor
  · intro h i x hx y hy hxy
    have hx' : e x ∈ (neighborCliqueEquivOfSurj f hsurj α i).supp :=
      (neighborCliqueSuppEquivOfSurj f hsurj α i ⟨x, hx⟩).2
    have hy' : e y ∈ (neighborCliqueEquivOfSurj f hsurj α i).supp :=
      (neighborCliqueSuppEquivOfSurj f hsurj α i ⟨y, hy⟩).2
    have hne : e x ≠ e y := e.injective.ne hxy
    exact e.map_adj_iff.mp (h (neighborCliqueEquivOfSurj f hsurj α i) hx' hy' hne)
  · intro h j x hx y hy hne
    obtain ⟨i, rfl⟩ := (neighborCliqueEquivOfSurj f hsurj α).surjective j
    let x' := ((neighborCliqueSuppEquivOfSurj f hsurj α i).symm ⟨x, hx⟩).1
    let y' := ((neighborCliqueSuppEquivOfSurj f hsurj α i).symm ⟨y, hy⟩).1
    have hx' : x' ∈ i.supp := ((neighborCliqueSuppEquivOfSurj f hsurj α i).symm ⟨x, hx⟩).2
    have hy' : y' ∈ i.supp := ((neighborCliqueSuppEquivOfSurj f hsurj α i).symm ⟨y, hy⟩).2
    have hxy' : x' ≠ y' := by
      intro heq
      apply hne
      have h1 : e x' = x := e.apply_symm_apply x
      have h2 : e y' = y := e.apply_symm_apply y
      rw [← h1, ← h2, heq]
    have hadj := h i hx' hy' hxy'
    have hmap := e.map_adj_iff.mpr hadj
    have h1 : e x' = x := e.apply_symm_apply x
    have h2 : e y' = y := e.apply_symm_apply y
    rwa [h1, h2] at hmap

private lemma isSpanningSquare_of_surj (f : C₁ ↪g C₂)
    (hsurj : ∀ x y', C₂.Adj (f x) y' → ∃ y, C₁.Adj x y ∧ f y = y') {α u v : U₁} {x : U₂} :
    IsSpanningSquare C₂ (f α) (f u) (f v) x ↔ ∃ y : U₁, f y = x ∧ IsSpanningSquare C₁ α u v y := by
  simp only [isSpanningSquare_iff]
  constructor
  · rintro ⟨hxα, hnadj, hux, hvx⟩
    obtain ⟨y, huy, rfl⟩ := hsurj u x hux
    exact ⟨y, rfl, fun h ↦ hxα (congrArg f h), fun h ↦ hnadj (f.map_rel_iff.mpr h),
      huy, f.map_rel_iff.mp hvx⟩
  · rintro ⟨y, rfl, hyα, hnadj, huy, hvy⟩
    exact ⟨fun h ↦ hyα (f.injective h), fun h ↦ hnadj (f.map_rel_iff.mp h),
      f.map_rel_iff.mpr huy, f.map_rel_iff.mpr hvy⟩

private lemma inducedSquareCount_of_surj (f : C₁ ↪g C₂)
    (hsurj : ∀ x y', C₂.Adj (f x) y' → ∃ y, C₁.Adj x y ∧ f y = y')
    (α : U₁) (i j : NeighborClique C₁ α) :
    inducedSquareCount C₂ (f α)
      (neighborCliqueEquivOfSurj f hsurj α i)
      (neighborCliqueEquivOfSurj f hsurj α j) = inducedSquareCount C₁ α i j := by
  rw [inducedSquareCount_def, inducedSquareCount_def]
  let eqi := neighborCliqueSuppEquivOfSurj f hsurj α i
  let eqj := neighborCliqueSuppEquivOfSurj f hsurj α j
  have hinv_ex : ∀ q : { p : (↥(neighborCliqueEquivOfSurj f hsurj α i) ×
        ↥(neighborCliqueEquivOfSurj f hsurj α j)) × U₂ //
        IsSpanningSquare C₂ (f α) p.1.1.1.1 p.1.2.1.1 p.2 },
      ∃ y : U₁, f y = q.1.2 ∧
        IsSpanningSquare C₁ α (eqi.symm q.1.1.1).1.1 (eqj.symm q.1.1.2).1.1 y := by
    intro q
    have h1 : f (eqi.symm q.1.1.1).1.1 = q.1.1.1.1.1 :=
      congrArg Subtype.val ((neighborSetIsoOfSurj f hsurj α).apply_symm_apply q.1.1.1.1)
    have h2 : f (eqj.symm q.1.1.2).1.1 = q.1.1.2.1.1 :=
      congrArg Subtype.val ((neighborSetIsoOfSurj f hsurj α).apply_symm_apply q.1.1.2.1)
    have hq2 : IsSpanningSquare C₂ (f α) (f (eqi.symm q.1.1.1).1.1)
        (f (eqj.symm q.1.1.2).1.1) q.1.2 := by
      rw [h1, h2]
      exact q.2
    exact (isSpanningSquare_of_surj f hsurj).mp hq2
  refine (Nat.card_congr ?_).symm
  exact
    { toFun := fun p ↦ ⟨((eqi p.1.1.1, eqj p.1.1.2), f p.1.2),
        (isSpanningSquare_of_surj f hsurj).mpr ⟨p.1.2, rfl, p.2⟩⟩
      invFun := fun q ↦
        ⟨((eqi.symm q.1.1.1, eqj.symm q.1.1.2), (hinv_ex q).choose), (hinv_ex q).choose_spec.2⟩
      left_inv := fun p ↦ by
        apply Subtype.ext
        refine Prod.ext (Prod.ext (eqi.left_inv p.1.1.1) (eqj.left_inv p.1.1.2)) ?_
        exact f.injective (hinv_ex _).choose_spec.1
      right_inv := fun q ↦ by
        apply Subtype.ext
        refine Prod.ext (Prod.ext (eqi.right_inv q.1.1.1) (eqj.right_inv q.1.1.2)) ?_
        exact (hinv_ex q).choose_spec.1 }

private noncomputable def reconstructedGraphAtIsoOfSurj (f : C₁ ↪g C₂)
    (hsurj : ∀ x y', C₂.Adj (f x) y' → ∃ y, C₁.Adj x y ∧ f y = y') (α : U₁) :
    reconstructedGraphAt C₁ α ≃g reconstructedGraphAt C₂ (f α) where
  toEquiv := neighborCliqueEquivOfSurj f hsurj α
  map_rel_iff' {i j} := by
    simp only [reconstructedGraphAt_adj, inducedSquareCount_of_surj f hsurj α i j]
    have h1 : Nat.card ↥(neighborCliqueEquivOfSurj f hsurj α i) = Nat.card ↥i :=
      (Nat.card_congr (neighborCliqueSuppEquivOfSurj f hsurj α i)).symm
    have h2 : Nat.card ↥(neighborCliqueEquivOfSurj f hsurj α j) = Nat.card ↥j :=
      (Nat.card_congr (neighborCliqueSuppEquivOfSurj f hsurj α j)).symm
    rw [h1, h2]
    exact and_congr_left fun _ ↦ (neighborCliqueEquivOfSurj f hsurj α).injective.ne_iff

private noncomputable def validColorSelectionToOfSurj (f : C₁ ↪g C₂)
    (hsurj : ∀ x y', C₂.Adj (f x) y' → ∃ y, C₁.Adj x y ∧ f y = y') (α : U₁)
    (comp : (reconstructedGraphAt C₁ α).ConnectedComponent)
    (s : ValidColorSelection C₁ α comp) :
    ValidColorSelection C₂ (f α)
      ((reconstructedGraphAtIsoOfSurj f hsurj α).connectedComponentEquiv comp) := by
  let isoR := reconstructedGraphAtIsoOfSurj f hsurj α
  let sEquiv := ConnectedComponent.isoEquivSupp isoR comp
  refine ⟨fun w ↦ ?_, fun w₁ w₂ hadj hsq ↦ ?_⟩
  · let v := sEquiv.symm w
    have hv : neighborCliqueEquivOfSurj f hsurj α v.1 = w.1 := isoR.apply_symm_apply w.1
    exact ⟨(neighborCliqueSuppEquivOfSurj f hsurj α v.1 (s.1 v)).1,
      hv ▸ (neighborCliqueSuppEquivOfSurj f hsurj α v.1 (s.1 v)).2⟩
  · let v₁ := sEquiv.symm w₁
    let v₂ := sEquiv.symm w₂
    have hadj₁ : (reconstructedGraphAt C₁ α).Adj v₁.1 v₂.1 := isoR.symm.map_adj_iff.mpr hadj
    obtain ⟨x, hx⟩ := hsq
    obtain ⟨y, _, hy⟩ := (isSpanningSquare_of_surj f hsurj).mp hx
    exact s.2 v₁ v₂ hadj₁ ⟨y, hy⟩

private noncomputable def validColorSelectionFromOfSurj (f : C₁ ↪g C₂)
    (hsurj : ∀ x y', C₂.Adj (f x) y' → ∃ y, C₁.Adj x y ∧ f y = y') (α : U₁)
    (comp : (reconstructedGraphAt C₁ α).ConnectedComponent)
    (t : ValidColorSelection C₂ (f α)
      ((reconstructedGraphAtIsoOfSurj f hsurj α).connectedComponentEquiv comp)) :
    ValidColorSelection C₁ α comp := by
  let isoR := reconstructedGraphAtIsoOfSurj f hsurj α
  let sEquiv := ConnectedComponent.isoEquivSupp isoR comp
  refine ⟨fun v ↦ ?_, fun v₁ v₂ hadj hsq ↦ ?_⟩
  · let w := sEquiv v
    have hw : neighborCliqueEquivOfSurj f hsurj α v.1 = w.1 := rfl
    exact (neighborCliqueSuppEquivOfSurj f hsurj α v.1).symm ⟨(t.1 w).1, hw.symm ▸ (t.1 w).2⟩
  · let w₁ := sEquiv v₁
    let w₂ := sEquiv v₂
    have hadj₂ : (reconstructedGraphAt C₂ (f α)).Adj w₁.1 w₂.1 := isoR.map_adj_iff.mpr hadj
    obtain ⟨y, hy⟩ := hsq
    have h1 : f ((neighborCliqueSuppEquivOfSurj f hsurj α v₁.1).symm
        ⟨(t.1 w₁).1, (t.1 w₁).2⟩).1.1 = (t.1 w₁).1.1 :=
      congrArg Subtype.val ((neighborSetIsoOfSurj f hsurj α).apply_symm_apply (t.1 w₁).1)
    have h2 : f ((neighborCliqueSuppEquivOfSurj f hsurj α v₂.1).symm
        ⟨(t.1 w₂).1, (t.1 w₂).2⟩).1.1 = (t.1 w₂).1.1 :=
      congrArg Subtype.val ((neighborSetIsoOfSurj f hsurj α).apply_symm_apply (t.1 w₂).1)
    have hx := (isSpanningSquare_of_surj f hsurj).mpr ⟨y, rfl, hy⟩
    rw [h1, h2] at hx
    exact t.2 w₁ w₂ hadj₂ ⟨f y, hx⟩

private noncomputable def validColorSelectionEquivOfSurj (f : C₁ ↪g C₂)
    (hsurj : ∀ x y', C₂.Adj (f x) y' → ∃ y, C₁.Adj x y ∧ f y = y') (α : U₁)
    (comp : (reconstructedGraphAt C₁ α).ConnectedComponent) :
    ValidColorSelection C₁ α comp ≃
      ValidColorSelection C₂ (f α)
        ((reconstructedGraphAtIsoOfSurj f hsurj α).connectedComponentEquiv comp) where
  toFun := validColorSelectionToOfSurj f hsurj α comp
  invFun := validColorSelectionFromOfSurj f hsurj α comp
  left_inv s := by
    ext v
    dsimp [validColorSelectionFromOfSurj, validColorSelectionToOfSurj]
    have hs : (ConnectedComponent.isoEquivSupp (reconstructedGraphAtIsoOfSurj f hsurj α)
        comp).symm ((ConnectedComponent.isoEquivSupp (reconstructedGraphAtIsoOfSurj f hsurj α)
        comp) v) = v := Equiv.symm_apply_apply _ v
    have hval : (neighborSetIsoOfSurj f hsurj α).symm
        (neighborSetIsoOfSurj f hsurj α (s.1 ((ConnectedComponent.isoEquivSupp
          (reconstructedGraphAtIsoOfSurj f hsurj α) comp).symm
          ((ConnectedComponent.isoEquivSupp (reconstructedGraphAtIsoOfSurj f hsurj α)
            comp) v))).1) = (s.1 v).1 := by
      rw [hs]
      exact (neighborSetIsoOfSurj f hsurj α).symm_apply_apply _
    exact congrArg Subtype.val hval
  right_inv t := by
    ext w
    dsimp [validColorSelectionFromOfSurj, validColorSelectionToOfSurj]
    have hs : (ConnectedComponent.isoEquivSupp (reconstructedGraphAtIsoOfSurj f hsurj α) comp)
        ((ConnectedComponent.isoEquivSupp (reconstructedGraphAtIsoOfSurj f hsurj α)
          comp).symm w) = w := Equiv.apply_symm_apply _ w
    have hval : neighborSetIsoOfSurj f hsurj α
        ((neighborSetIsoOfSurj f hsurj α).symm (t.1 ((ConnectedComponent.isoEquivSupp
          (reconstructedGraphAtIsoOfSurj f hsurj α) comp)
          ((ConnectedComponent.isoEquivSupp (reconstructedGraphAtIsoOfSurj f hsurj α)
            comp).symm w))).1) = (t.1 w).1 := by
      rw [hs]
      exact (neighborSetIsoOfSurj f hsurj α).apply_symm_apply _
    exact congrArg Subtype.val hval

private lemma alg1FAt_of_surj (f : C₁ ↪g C₂)
    (hsurj : ∀ x y', C₂.Adj (f x) y' → ∃ y, C₁.Adj x y ∧ f y = y') (α : U₁) :
    alg1FAt C₂ (f α) = alg1FAt C₁ α := by
  let isoR := reconstructedGraphAtIsoOfSurj f hsurj α
  rw [alg1FAt_def, alg1FAt_def, ← finsum_comp_equiv isoR.connectedComponentEquiv]
  refine finsum_congr fun comp ↦ ?_
  rw [alg1FComp_def, alg1FComp_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  let eqV := validColorSelectionEquivOfSurj f hsurj α comp
  let sEquiv := ConnectedComponent.isoEquivSupp isoR comp
  have hval_eq : ∀ (s : ValidColorSelection C₁ α comp)
      (w : ↥(isoR.connectedComponentEquiv comp)),
      ((eqV s).1 w).1.1 = f (s.1 (sEquiv.symm w)).1.1 := fun s w ↦ rfl
  have hdisj_iff : ∀ F : Fin r → ValidColorSelection C₁ α comp,
      IsDisjointSelectionFamily C₂ (f α) (isoR.connectedComponentEquiv comp) (fun a ↦ eqV (F a)) ↔
        IsDisjointSelectionFamily C₁ α comp F := by
    intro F
    simp only [isDisjointSelectionFamily_def]
    constructor
    · intro h a b hab v heq
      apply h a b hab (sEquiv v)
      apply Subtype.ext
      apply Subtype.ext
      rw [hval_eq, hval_eq, sEquiv.symm_apply_apply v]
      exact congrArg (fun z ↦ f z.1.1) heq
    · intro h a b hab w heq
      apply h a b hab (sEquiv.symm w)
      apply Subtype.ext
      apply Subtype.ext
      have h1 : f ((F a).1 (sEquiv.symm w)).1.1 = f ((F b).1 (sEquiv.symm w)).1.1 := by
        rw [← hval_eq, ← hval_eq]
        exact congrArg (fun z ↦ z.1.1) heq
      exact f.injective h1
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨fun a ↦ eqV.symm (G a), ?_⟩
    rw [← hdisj_iff]
    simpa only [Equiv.apply_symm_apply] using hG
  · rintro ⟨F, hF⟩
    exact ⟨fun a ↦ eqV (F a), (hdisj_iff F).mpr hF⟩

/-- Any neighbor-surjective induced embedding `f : C₁ ↪g C₂` between isomorphic graphs
`e : C₁ ≃g C₂` preserves `IsAbstractLinkVertex`. -/
theorem isAbstractLinkVertex_of_neighborSurjEmbed (e : C₁ ≃g C₂) (f : C₁ ↪g C₂)
    (hsurj : ∀ x y', C₂.Adj (f x) y' → ∃ y, C₁.Adj x y ∧ f y = y') (α : U₁) :
    IsAbstractLinkVertex C₂ (f α) ↔ IsAbstractLinkVertex C₁ α := by
  have hcard : Nat.card (NeighborClique C₂ (f α)) = Nat.card (NeighborClique C₁ α) :=
    (Nat.card_congr (neighborCliqueEquivOfSurj f hsurj α)).symm
  have hstep2 : f α ∈ step2Set C₂ ↔ α ∈ step2Set C₁ := by
    simp only [mem_step2Set, isCliqueNeighborhood_of_surj f hsurj α, hcard, alg1N_iso e]
  have halg1M : alg1M C₂ (f α) = alg1M C₁ α := by
    rw [alg1M_def, alg1M_def]
    exact (Nat.card_congr (reconstructedGraphAtIsoOfSurj f hsurj α).mapEdgeSet).symm
  have hstep3 : f α ∈ step3Set C₂ ↔ α ∈ step3Set C₁ := by
    simp only [mem_step3Set, hstep2, halg1M, alg1MMax_iso e]
  have hstep6 : f α ∈ step6Set C₂ ↔ α ∈ step6Set C₁ := by
    simp only [mem_step6Set, hstep3, alg1FAt_of_surj f hsurj α, alg1F_iso e]
  simp only [isAbstractLinkVertex_iff, hstep6]
  refine and_congr Iff.rfl ⟨fun ⟨β, k, hβ⟩ ↦ ?_, fun ⟨α₀, k, hα₀⟩ ↦ ?_⟩
  · exact ⟨e.symm β, k, (alg1SucceedsAt_iso_iff e (e.symm β) k).mp (by simpa using hβ)⟩
  · exact ⟨e α₀, k, (alg1SucceedsAt_iso_iff e α₀ k).mpr hα₀⟩

end AbstractLinkPreservation

section AllExtend

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} {k χ' : ℕ}

/-- Every link `k`-coloring `β` lifts via `liftColoring` to an abstract link vertex of
`G'.recoloringGraph (Fin χ')`. -/
theorem liftColoring_isAbstractLinkVertex [Finite V] [Nonempty V] [Finite W]
    (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α β : G.Coloring (Fin k)} (hα : IsLinkColoring α) (hβ : IsLinkColoring β) :
    IsAbstractLinkVertex (G'.recoloringGraph (Fin χ')) (liftColoring hk iso hα β) := by
  have hβ_abs : IsAbstractLinkVertex (G.recoloringGraph (Fin k)) β :=
    (isAbstractLinkVertex_iff_isLinkColoring hk β).mpr hβ
  exact (isAbstractLinkVertex_of_neighborSurjEmbed iso (liftColoringEmbed hk iso hα)
    (liftColoringEmbed_neighbor_surj hk iso hα) β).mpr hβ_abs

/-- Surgery extension (`lem:all_extend`): given `iso : G.recoloringGraph (Fin k) ≃g
G'.recoloringGraph (Fin χ')` with `G.chromaticNumber < k`, and link colorings `α, β` with
`¬ AreEquivalentColorings α β`, the surgery lift `β̃_{G'} := liftColoring hk iso hα β` is a proper
`χ'`-coloring of `G'` whose corresponding vertex `β̃ := iso.symm β̃_{G'}` is an abstract link
vertex satisfying `¬ AreEquivalentColorings α β̃`. -/
theorem lem_all_extend [Finite V] [Nonempty V] [Finite W]
    (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α β : G.Coloring (Fin k)} (hα : IsLinkColoring α) (hβ : IsLinkColoring β)
    (hne : ¬ AreEquivalentColorings α β) :
    let βtildeG' := liftColoring hk iso hα β
    let βtilde := iso.symm βtildeG'
    (∀ v : V, βtildeG' (subgraphEmbed hk iso hα v) =
      gluingColorMap hk iso hα (G.connectedComponentMk v) (β v)) ∧
    (∀ w ∈ lockedSet hk iso hα, βtildeG' w = iso α w) ∧
    IsAbstractLinkVertex (G'.recoloringGraph (Fin χ')) βtildeG' ∧
    IsAbstractLinkVertex (G.recoloringGraph (Fin k)) βtilde ∧
    ¬ AreEquivalentColorings α βtilde := by
  intro βtildeG' βtilde
  have h_abs' : IsAbstractLinkVertex (G'.recoloringGraph (Fin χ')) βtildeG' :=
    liftColoring_isAbstractLinkVertex hk iso hα hβ
  have h_abs : IsAbstractLinkVertex (G.recoloringGraph (Fin k)) βtilde := by
    rw [← isAbstractLinkVertex_iso_iff iso βtilde]
    simpa only [βtilde, RelIso.apply_symm_apply] using h_abs'
  refine ⟨liftColoring_subgraphEmbed hk iso hα β,
    fun w hw ↦ liftColoring_lockedSet hk iso hα β hw,
    h_abs', h_abs, fun hequiv ↦ hne ?_⟩
  have hβ_eq : β = βtilde := by
    refine DFunLike.ext _ _ fun v ↦ ?_
    have h1 : iso βtilde (subgraphEmbed hk iso hα v) =
        gluingColorMap hk iso hα (G.connectedComponentMk v) (βtilde v) :=
      cor_gluing_relations hk iso hα ⟨βtilde, hequiv⟩ rfl
    have h2 : iso βtilde (subgraphEmbed hk iso hα v) =
        gluingColorMap hk iso hα (G.connectedComponentMk v) (β v) := by
      have heq_iso : iso βtilde = βtildeG' := iso.apply_symm_apply βtildeG'
      rw [heq_iso]
      exact liftColoring_subgraphEmbed hk iso hα β v
    exact gluingColorMap_injective hk iso hα _ (h2.symm.trans h1)
  rwa [hβ_eq]

end AllExtend

end Papers.arxiv_2504_20978
