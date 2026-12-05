module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Mukherjee, Pritam Chandra Pramanik,
   "Combinatorial degree version of a generalized $\mathbb{Z}_p$-Tucker's lemma with a
   combinatorial proof", arXiv:2511.10319v1, https://arxiv.org/abs/2511.10319v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10319.Prelims
public import PaperLib.AlgebraicTopology.SimplicialComplex.SubdivisionCollapse
public import PaperLib.AlgebraicTopology.SimplicialComplex.SubdivisionChainMap
public import PaperLib.AlgebraicTopology.SimplicialComplex.SubdivisionPseudomanifold

import Mathlib.Data.Finset.Card
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map
import TauCeti.Order.Chain

/-!
# Section 4 (Part 1): Combinatorial Spheres Under Barycentric Subdivision

Formalizes the Section 4 lemmas and proposition of arXiv:2511.10319 showing that barycentric
subdivision preserves combinatorial `d`-spheres:

- `T2.21` (`kozlov_barycentricSubdivision_collapse`):
  Kozlov's theorem in discrete Morse collapse form (`FormanCollapsesTo`).
- `th-coll` (`coneOn_formanCollapsesTo_iff`):
  `x * K` collapses into `K` (in Forman's gradient sense) iff `K` is collapsible.
- `c-4.4` (`sup_coneOn_formanCollapsesTo_iff`):
  `K₁ ∪ (x * K₂)` collapses into `K₁` iff `K₂` is collapsible.
- `l-4.2` (`simplexBoundary_deletion_collapsible`,
  `standardSuccSimplexBoundary_deletion_collapsible`):
  deleting any maximal face from the boundary of a `(d + 1)`-simplex yields a collapsible complex.
- `l4.3` (`barycentricSubdivision_simplexBoundary_deletion_collapsible`):
  deleting any maximal face from the first barycentric subdivision of the boundary of a
  `(d + 1)`-simplex yields a collapsible complex.
- `P4.4` (`IsFormanSphere.barycentricSubdivision`, `IsFormanSphere.iterBd`):
  the first and iterated barycentric subdivisions of a combinatorial `d`-sphere are combinatorial
  `d`-spheres.

## Source correspondence

- `Hopf-trace_JV_.tex`: `T2.21` (L344–345), `th-coll` (L348–359),
  `c-4.4` (L362–364), `l-4.2` (L727–733), `l4.3` (L735–751), `P4.4` (L755–770).
-/

public section

open Finset TauCeti

namespace Papers.arxiv_2511_10319

section SubdivisionSpheres

open PreAbstractSimplicialComplex

/-- **Theorem `T2.21` (Kozlov)**: for any finite simplicial complex `K₁` and subcomplex `K₂ ≤ K₁`,
if `K₁` collapses into `K₂` via a gradient vector field, then `Bd(K₁)` collapses into `Bd(K₂)`
(`subdivisionSubcomplex K₁ K₂`) via a gradient vector field. -/
theorem kozlov_barycentricSubdivision_collapse {ι : Type*}
    {K₁ K₂ : PreAbstractSimplicialComplex ι} (hfin : K₁.faces.Finite) (hle : K₂ ≤ K₁)
    (hcol : ∃ V : K₁.FormanVectorField, V.FormanCollapsesTo K₂) :
    ∃ W : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K₁).toPreAbstractSimplicialComplex.FormanVectorField,
      W.FormanCollapsesTo (subdivisionSubcomplex K₁ K₂) := by
  have hcol' : K₁.CollapsesTo K₂ := (formanCollapsesTo_iff_collapsesTo hfin hle).mp hcol
  have hbd_col :
      CollapsesTo
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K₁).toPreAbstractSimplicialComplex
        (subdivisionSubcomplex K₁ K₂) :=
    hcol'.barycentricSubdivision
  exact (formanCollapsesTo_iff_collapsesTo
    (PreAbstractSimplicialComplex.finite_faces_barycentricSubdivision hfin) hbd_col.le).mpr hbd_col

/-- **Lemma `th-coll`**: for a finite simplicial complex `K` and a fresh vertex `{x} ∉ K`,
the cone `coneOn K x` collapses into `K` (in Forman's gradient vector field sense) if and only if
`K` is Forman-collapsible (equivalently, `K.Collapsible`). -/
theorem coneOn_formanCollapsesTo_iff {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {x : ι} (hfin : K.faces.Finite)
    (hx : ({x} : Finset ι) ∉ K) :
    (∃ W : (coneOn K x).FormanVectorField, W.FormanCollapsesTo K) ↔
      (∃ (V : K.FormanVectorField) (v : ι), V.IsGradient ∧ ∀ σ, V.IsCritical σ ↔ σ = {v}) := by
  rw [formanCollapsesTo_iff_collapsesTo (finite_faces_coneOn hfin x) (le_coneOn K x),
    collapsesTo_coneOn_iff hx, collapsible_iff_exists_formanVectorField hfin]

/-- **Corollary `c-4.4`**: for a finite simplicial complex `K₁`, a subcomplex `K₂ ≤ K₁`, and a
fresh vertex `{x} ∉ K₁`, `K₁ ⊔ coneOn K₂ x` collapses into `K₁` (in Forman's gradient vector field
sense) if and only if `K₂` is Forman-collapsible (equivalently, `K₂.Collapsible`). -/
theorem sup_coneOn_formanCollapsesTo_iff {ι : Type*} [DecidableEq ι]
    {K₁ K₂ : PreAbstractSimplicialComplex ι} {x : ι} (hfin : K₁.faces.Finite)
    (hle : K₂ ≤ K₁) (hx : ({x} : Finset ι) ∉ K₁) :
    (∃ W : (K₁ ⊔ coneOn K₂ x).FormanVectorField, W.FormanCollapsesTo K₁) ↔
      (∃ (V : K₂.FormanVectorField) (v : ι), V.IsGradient ∧ ∀ σ, V.IsCritical σ ↔ σ = {v}) := by
  have hsup_fin : (K₁ ⊔ coneOn K₂ x).faces.Finite :=
    hfin.union (finite_faces_coneOn (hfin.subset hle) x)
  rw [formanCollapsesTo_iff_collapsesTo hsup_fin le_sup_left,
    collapsesTo_sup_coneOn_iff hle hx,
    collapsible_iff_exists_formanVectorField (hfin.subset hle)]

/-- Deleting a maximal face from the boundary of a `(d + 1)`-simplex yields a collapsible
simplicial complex. -/
theorem simplexBoundary_deletion_collapsible {ι : Type*} {W : Finset ι} {d : ℕ}
    (hW : W.card = d + 2) {σ : Finset ι}
    (hmax : Maximal (· ∈ PreAbstractSimplicialComplex.simplexBoundary W) σ) :
    (PreAbstractSimplicialComplex.deletion
      (PreAbstractSimplicialComplex.simplexBoundary W) σ).Collapsible := by
  classical
  obtain ⟨hσne, hσW⟩ := mem_simplexBoundary.mp hmax.prop
  have hpure : (simplexBoundary W).IsPure d := isPure_simplexBoundary hW
  have hσcard : σ.card = d + 1 := hpure.card_eq_of_maximal hmax
  have hsdiff_card : (W \ σ).card = 1 := by
    rw [Finset.card_sdiff_of_subset hσW.subset, hW, hσcard]
    omega
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have ha_mem : a ∈ W \ σ := ha_eq ▸ Finset.mem_singleton_self a
  obtain ⟨haW, haσ⟩ := Finset.mem_sdiff.mp ha_mem
  have hcone : IsCone (deletion (simplexBoundary W) σ) a := by
    refine ⟨?_, ?_⟩
    · refine mem_deletion.mpr ⟨mem_simplexBoundary.mpr ⟨Finset.singleton_nonempty a, ?_⟩, ?_⟩
      · refine Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.singleton_subset_iff.mpr haW, fun heq ↦ ?_⟩
        have hc := congrArg Finset.card heq
        simp only [Finset.card_singleton] at hc
        omega
      · intro hsub
        obtain ⟨x, hx⟩ := hσne
        exact haσ (Finset.mem_singleton.mp (hsub hx) ▸ hx)
    · intro τ hτ
      obtain ⟨hτB, hτnot⟩ := mem_deletion.mp hτ
      obtain ⟨_, hτW⟩ := mem_simplexBoundary.mp hτB
      refine mem_deletion.mpr ⟨mem_simplexBoundary.mpr ⟨Finset.insert_nonempty a τ, ?_⟩, ?_⟩
      · refine Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.insert_subset haW hτW.subset, fun heq ↦ hτnot ?_⟩
        intro x hxσ
        have hxW : x ∈ insert a τ := heq ▸ hσW.subset hxσ
        rcases Finset.mem_insert.mp hxW with rfl | hxτ
        · exact (haσ hxσ).elim
        · exact hxτ
      · intro hsub
        exact hτnot ((Finset.subset_insert_iff_of_notMem haσ).mp hsub)
  exact hcone.collapsible ((finite_faces_simplexBoundary W).subset deletion_le)

/-- Deleting a maximal face from the boundary of the standard `(d + 1)`-simplex yields a
collapsible simplicial complex. -/
theorem standardSuccSimplexBoundary_deletion_collapsible {d : ℕ}
    {σ : Finset (Fin (d + 2))}
    (hmax : Maximal (· ∈ AbstractSimplicialComplex.standardSuccSimplexBoundary d) σ) :
    (PreAbstractSimplicialComplex.deletion
      (AbstractSimplicialComplex.standardSuccSimplexBoundary d).toPreAbstractSimplicialComplex
      σ).Collapsible := by
  have hmax' :
      Maximal
        (· ∈ PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin (d + 2))))
        σ :=
    ⟨mem_simplexBoundary.mpr
        (AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff.mp hmax.prop),
      fun ρ hρ hsub ↦ hmax.2
        (AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff.mpr
          (mem_simplexBoundary.mp hρ))
        hsub⟩
  rw [AbstractSimplicialComplex.standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
  exact simplexBoundary_deletion_collapsible (Finset.card_fin (d + 2)) hmax'

/-- Core inductive step for deleting a maximal face `τ` from the barycentric subdivision of a
complex `K` around a maximal `(d + 1)`-simplex `σ` whose deletion is collapsible. -/
private theorem collapsible_deletion_barycentricSubdivision_step {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {σ : Finset ι}
    (hmax : Maximal (· ∈ K) σ) (hσ_card : σ.card = d + 2)
    (hdel : (deletion K σ).Collapsible)
    {τ : Finset (TauCeti.SetLike.Face K)}
    (hτ : τ ∈ (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex)
    (hτ_card : τ.card = d + 2) (hmem : (⟨σ, hmax.prop⟩ : TauCeti.SetLike.Face K) ∈ τ)
    (hIH : ∀ {η : Finset (TauCeti.SetLike.Face (simplexBoundary σ))},
      Maximal (· ∈ (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        (simplexBoundary σ)).toPreAbstractSimplicialComplex) η →
      (deletion (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        (simplexBoundary σ)).toPreAbstractSimplicialComplex η).Collapsible) :
    (deletion (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex τ).Collapsible := by
  classical
  let B :=
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex
  let vσ : TauCeti.SetLike.Face K := ⟨σ, hmax.prop⟩
  let K₁ := subdivisionSubcomplex K (deletion K σ)
  have hK₁_col : K₁.Collapsible := by
    dsimp only [K₁]
    rw [← map_faceInclusion_barycentricSubdivision (deletion_le : deletion K σ ≤ K)]
    exact hdel.barycentricSubdivision.map _ (faceInclusion deletion_le).injective
  have hbd_le : simplexBoundary σ ≤ K := by
    intro ω hω
    obtain ⟨hωne, hωσ⟩ := mem_simplexBoundary.mp hω
    exact (K.isRelLowerSet_faces hmax.prop).2 hωσ.subset hωne
  have hbd_del : simplexBoundary σ ≤ deletion K σ := by
    intro ω hω
    obtain ⟨hωne, hωσ⟩ := mem_simplexBoundary.mp hω
    exact mem_deletion.mpr ⟨(K.isRelLowerSet_faces hmax.prop).2 hωσ.subset hωne,
      fun hsub ↦ hωσ.ne (le_antisymm hωσ.subset hsub)⟩
  let η : Finset (TauCeti.SetLike.Face K) := τ.erase vσ
  let B_bd :=
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (simplexBoundary σ)).toPreAbstractSimplicialComplex
  let f := faceInclusion hbd_le
  have hη_card : η.card = d + 1 := by
    rw [Finset.card_erase_of_mem hmem, hτ_card]
    omega
  have hη_ne : η.Nonempty := Finset.card_pos.mp (by omega)
  have hη_B : η ∈ B := (B.isRelLowerSet_faces hτ).2 (Finset.erase_subset vσ τ) hη_ne
  have hη_mem_bd : ∀ ω ∈ η, ω.1 ∈ simplexBoundary σ := by
    intro ω hω
    have hωτ : ω ∈ τ := Finset.mem_of_mem_erase hω
    have hωne : ω ≠ vσ := Finset.ne_of_mem_erase hω
    refine mem_simplexBoundary.mpr ⟨(K.isRelLowerSet_faces ω.2).1,
      Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ hωne (Subtype.ext heq)⟩⟩
    rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
        hτ hωτ hmem with h | h
    · exact h
    · exact hmax.2 ω.2 h
  have hη_sub : η ∈ subdivisionSubcomplex K (simplexBoundary σ) :=
    mem_subdivisionSubcomplex_iff.mpr ⟨hη_B, hη_mem_bd⟩
  rw [← map_faceInclusion_barycentricSubdivision hbd_le] at hη_sub
  obtain ⟨η', hη'B, hη'_img⟩ := mem_map_iff.mp hη_sub
  have hBbd_pure : B_bd.IsPure d := (isPure_simplexBoundary hσ_card).barycentricSubdivision
  have hη'_card : η'.card = d + 1 := by
    rw [← hη_card, ← hη'_img, Finset.card_image_of_injective _ f.injective]
  have hη'_max : Maximal (· ∈ B_bd) η' :=
    ⟨hη'B, fun ρ hρ hsub ↦ by
      have hle := hBbd_pure.card_le hρ
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hη'_card]; exact hle)).symm.subset⟩
  have hK₂'_col : (deletion B_bd η').Collapsible := hIH hη'_max
  let K₂ := deletion (subdivisionSubcomplex K (simplexBoundary σ)) η
  have hK₂_col : K₂.Collapsible := by
    have hmap := hK₂'_col.map f f.injective
    rwa [map_deletion f f.injective, map_faceInclusion_barycentricSubdivision hbd_le,
      hη'_img] at hmap
  have hK₂K₁ : K₂ ≤ K₁ :=
    deletion_le.trans (subdivisionSubcomplex_mono K hbd_del)
  have hvσ_notMem : ({vσ} : Finset (TauCeti.SetLike.Face K)) ∉ K₁ := by
    intro h
    have hσ_del : σ ∈ deletion K σ :=
      (mem_subdivisionSubcomplex_iff.mp h).2 vσ (Finset.mem_singleton_self vσ)
    exact (mem_deletion.mp hσ_del).2 Finset.Subset.rfl
  have hdel_eq : deletion B τ = K₁ ⊔ coneOn K₂ vσ := by
    refine SetLike.ext fun ρ ↦ ?_
    rw [mem_deletion]
    change (ρ ∈ B ∧ ¬ τ ⊆ ρ) ↔ (ρ ∈ K₁ ∨ ρ ∈ coneOn K₂ vσ)
    constructor
    · rintro ⟨hρB, hnotτ⟩
      by_cases hvσρ : vσ ∈ ρ
      · refine Or.inr ?_
        by_cases hρeq : ρ = {vσ}
        · exact hρeq ▸ apex_mem_coneOn K₂ vσ
        · have herase_ne : (ρ.erase vσ).Nonempty := by
            by_contra hem
            rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hem
            rcases hem with rfl | rfl
            · exact (B.isRelLowerSet_faces hρB).1.ne_empty rfl
            · exact hρeq rfl
          have herase_K₂ : ρ.erase vσ ∈ K₂ := by
            rw [mem_deletion, mem_subdivisionSubcomplex_iff]
            refine ⟨⟨(B.isRelLowerSet_faces hρB).2 (Finset.erase_subset vσ ρ) herase_ne,
              fun ω hω ↦ ?_⟩, fun hsub ↦ hnotτ ?_⟩
            · have hωρ : ω ∈ ρ := Finset.mem_of_mem_erase hω
              have hωne : ω ≠ vσ := Finset.ne_of_mem_erase hω
              refine mem_simplexBoundary.mpr ⟨(K.isRelLowerSet_faces ω.2).1,
                Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ hωne (Subtype.ext heq)⟩⟩
              rcases
                TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
                  hρB hωρ hvσρ with h | h
              · exact h
              · exact hmax.2 ω.2 h
            · intro x hxτ
              by_cases hxv : x = vσ
              · exact hxv ▸ hvσρ
              · exact Finset.erase_subset vσ ρ (hsub (Finset.mem_erase.mpr ⟨hxv, hxτ⟩))
          rw [← Finset.insert_erase hvσρ]
          exact insert_mem_coneOn herase_K₂
      · refine Or.inl (mem_subdivisionSubcomplex_iff.mpr ⟨hρB, fun ω hω ↦ ?_⟩)
        refine mem_deletion.mpr ⟨ω.2, fun hsub ↦ ?_⟩
        have heq : ω.1 = σ := le_antisymm (hmax.2 ω.2 hsub) hsub
        have hωeq : ω = vσ := Subtype.ext heq
        exact hvσρ (hωeq ▸ hω)
    · rintro (hρ | hρ)
      · obtain ⟨hρB, hρdel⟩ := mem_subdivisionSubcomplex_iff.mp hρ
        refine ⟨hρB, fun hsub ↦ ?_⟩
        exact (mem_deletion.mp (hρdel vσ (hsub hmem))).2 Finset.Subset.rfl
      · rcases mem_coneOn_iff.mp hρ with hρK₂ | rfl | ⟨ρ', hρ', rfl⟩
        · obtain ⟨hρB, hρdel⟩ := mem_subdivisionSubcomplex_iff.mp (hK₂K₁ hρK₂)
          refine ⟨hρB, fun hsub ↦ ?_⟩
          exact (mem_deletion.mp (hρdel vσ (hsub hmem))).2 Finset.Subset.rfl
        · refine ⟨?_, fun hsub ↦ ?_⟩
          · rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
              TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff]
            exact ⟨Finset.singleton_nonempty vσ, by simp⟩
          · have hle : τ.card ≤ 1 := by simpa using Finset.card_le_card hsub
            omega
        · obtain ⟨hρ'sub, hnotη⟩ := mem_deletion.mp hρ'
          obtain ⟨hρ'B, hρ'bd⟩ := mem_subdivisionSubcomplex_iff.mp hρ'sub
          refine ⟨?_, fun hsub ↦ hnotη ?_⟩
          · change insert vσ ρ' ∈
              TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K
            rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'] at hρ'B ⊢
            refine ⟨Finset.insert_nonempty vσ ρ', fun ω₁ hω₁ ω₂ hω₂ ↦ ?_⟩
            have hω_sub : ∀ ω ∈ ρ', ω.1 ⊆ σ := fun ω hω ↦
              (mem_simplexBoundary.mp (hρ'bd ω hω)).2.subset
            rcases Finset.mem_insert.mp hω₁ with rfl | hω₁ <;>
              rcases Finset.mem_insert.mp hω₂ with rfl | hω₂
            · exact Or.inl Finset.Subset.rfl
            · exact Or.inr (hω_sub ω₂ hω₂)
            · exact Or.inl (hω_sub ω₁ hω₁)
            · exact hρ'B.2 ω₁ hω₁ ω₂ hω₂
          · intro x hxη
            have hxτ : x ∈ τ := Finset.mem_of_mem_erase hxη
            have hxne : x ≠ vσ := Finset.ne_of_mem_erase hxη
            exact (Finset.mem_insert.mp (hsub hxτ)).resolve_left hxne
  have hcolTo : CollapsesTo (deletion B τ) K₁ := by
    rw [hdel_eq]
    exact (collapsesTo_sup_coneOn_iff hK₂K₁ hvσ_notMem).mpr hK₂_col
  exact hK₁_col.of_collapsesTo hcolTo

/-- Deleting a maximal face from the first barycentric subdivision of the boundary of a
`(d + 1)`-simplex yields a collapsible simplicial complex. -/
theorem barycentricSubdivision_simplexBoundary_deletion_collapsible {ι : Type*} {W : Finset ι}
    {d : ℕ} (hW : W.card = d + 2)
    {τ : Finset (TauCeti.SetLike.Face (PreAbstractSimplicialComplex.simplexBoundary W))}
    (hmax : Maximal (· ∈ (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (PreAbstractSimplicialComplex.simplexBoundary W)).toPreAbstractSimplicialComplex) τ) :
    (PreAbstractSimplicialComplex.deletion
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        (PreAbstractSimplicialComplex.simplexBoundary W)).toPreAbstractSimplicialComplex
      τ).Collapsible := by
  classical
  revert W hW τ hmax
  induction d with
  | zero =>
    intro W hW τ hmax
    let S := simplexBoundary W
    let B := (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      S).toPreAbstractSimplicialComplex
    have hSpure : S.IsPure 0 := isPure_simplexBoundary hW
    have hBpure : B.IsPure 0 := hSpure.barycentricSubdivision
    have hτcard : τ.card = 1 := hBpure.card_eq_of_maximal hmax
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hτcard
    have hv_card : v.1.card = 1 := by
      obtain ⟨hvne, hvW⟩ := mem_simplexBoundary.mp v.2
      have hpos : 0 < v.1.card := Finset.card_pos.mpr hvne
      have hle : v.1.card ≤ 1 := hSpure.card_le v.2
      omega
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hv_card
    have hsdiff_card : (W \ v.1).card = 1 := by
      obtain ⟨_, hvW⟩ := mem_simplexBoundary.mp v.2
      rw [Finset.card_sdiff_of_subset hvW.subset, hW, hv_card]
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hb_mem : b ∈ W \ v.1 := hb_eq ▸ Finset.mem_singleton_self b
    obtain ⟨hbW, hbv⟩ := Finset.mem_sdiff.mp hb_mem
    have hu_mem : ({b} : Finset ι) ∈ S := by
      refine mem_simplexBoundary.mpr ⟨Finset.singleton_nonempty b,
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hbW, fun heq ↦ ?_⟩⟩
      have hc := congrArg Finset.card heq
      simp only [Finset.card_singleton] at hc
      omega
    let u : TauCeti.SetLike.Face S := ⟨{b}, hu_mem⟩
    have hdel_eq : deletion B {v} = point u := by
      refine SetLike.ext fun ρ ↦ ?_
      rw [mem_deletion, mem_point]
      constructor
      · rintro ⟨hρB, hnot⟩
        have hρne : ρ.Nonempty := by
          rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
            TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff] at hρB
          exact hρB.1
        have hρcard : ρ.card = 1 := by
          have hpos : 0 < ρ.card := Finset.card_pos.mpr hρne
          have hle : ρ.card ≤ 1 := hBpure.card_le hρB
          omega
        obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hρcard
        have hw_card : w.1.card = 1 := by
          obtain ⟨hwne, _⟩ := mem_simplexBoundary.mp w.2
          have hpos : 0 < w.1.card := Finset.card_pos.mpr hwne
          have hle : w.1.card ≤ 1 := hSpure.card_le w.2
          omega
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hw_card
        have hxW : x ∈ W := by
          obtain ⟨_, hwW⟩ := mem_simplexBoundary.mp w.2
          exact hwW.subset (hx_eq ▸ Finset.mem_singleton_self x)
        have hxw : w ≠ v := fun heq ↦ hnot (by rw [heq])
        have hxa : x ≠ a := fun h ↦ hxw (Subtype.ext (by rw [hx_eq, h, ha_eq]))
        have hxv : x ∉ v.1 := by rwa [ha_eq, Finset.mem_singleton]
        have hxb : x = b := by
          have : x ∈ ({b} : Finset ι) := hb_eq ▸ Finset.mem_sdiff.mpr ⟨hxW, hxv⟩
          exact Finset.mem_singleton.mp this
        have hwu : w = u := Subtype.ext (by rw [hx_eq, hxb])
        rw [hwu]
      · rintro rfl
        refine ⟨?_, fun hsub ↦ ?_⟩
        · rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
            TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff]
          exact ⟨Finset.singleton_nonempty u, by simp⟩
        · have hvu : v = u := Finset.singleton_subset_singleton.mp hsub
          have hbu : b ∈ u.1 := Finset.mem_singleton_self b
          exact hbv (hvu ▸ hbu)
    rw [hdel_eq]
    exact Collapsible.point u
  | succ d' ih =>
    intro W hW τ hmax
    let S := simplexBoundary W
    let B := (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      S).toPreAbstractSimplicialComplex
    have hSpure : S.IsPure (d' + 1) := isPure_simplexBoundary hW
    have hBpure : B.IsPure (d' + 1) := hSpure.barycentricSubdivision
    have hτcard : τ.card = d' + 2 := hBpure.card_eq_of_maximal hmax
    have hτchain : τ.Nonempty ∧
        IsChain (· ≤ ·) (↑τ : Set (TauCeti.SetLike.Face S)) :=
      TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
        (_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mp hmax.prop)
    obtain ⟨vσ, hvσ_mem, hvσ_max⟩ :=
      IsChain.exists_isGreatest hτchain.2 τ.finite_toSet hτchain.1
    let σ := vσ.1
    have hσS : σ ∈ S := vσ.2
    have hinj_card : Set.InjOn (fun ω : TauCeti.SetLike.Face S ↦ ω.1.card) τ := by
      intro ω₁ hω₁ ω₂ hω₂ hcard
      apply Subtype.ext
      rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
          hmax.prop hω₁ hω₂ with h | h
      · exact Finset.eq_of_subset_of_card_le h hcard.ge
      · exact (Finset.eq_of_subset_of_card_le h hcard.le).symm
    have hmaps : τ.image (fun ω : TauCeti.SetLike.Face S ↦ ω.1.card) ⊆ Finset.Icc 1 σ.card := by
      intro k hk
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hk
      have hpos : 0 < ω.1.card := Finset.card_pos.mpr (S.isRelLowerSet_faces ω.2).1
      have hle : ω.1 ⊆ σ := TauCeti.SetLike.face_le_iff.mp (hvσ_max hω)
      exact Finset.mem_Icc.mpr ⟨hpos, Finset.card_le_card hle⟩
    have hσ_ge : d' + 2 ≤ σ.card := by
      calc d' + 2 = τ.card := hτcard.symm
        _ = (τ.image (fun ω : TauCeti.SetLike.Face S ↦ ω.1.card)).card :=
            (Finset.card_image_of_injOn hinj_card).symm
        _ ≤ (Finset.Icc 1 σ.card).card := Finset.card_le_card hmaps
        _ = σ.card := by simp
    have hσ_le : σ.card ≤ d' + 2 := hSpure.card_le hσS
    have hσ_card : σ.card = d' + 2 := le_antisymm hσ_le hσ_ge
    have hσ_max : Maximal (· ∈ S) σ :=
      ⟨hσS, fun ρ hρ hsub ↦ by
        have hle := hSpure.card_le hρ
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hσ_card]; exact hle)).symm.subset⟩
    have hdel : (deletion S σ).Collapsible := simplexBoundary_deletion_collapsible hW hσ_max
    exact collapsible_deletion_barycentricSubdivision_step hσ_max hσ_card hdel hmax.prop hτcard
      hvσ_mem (fun hmax' ↦ ih hσ_card hmax')

/-- The first barycentric subdivision of a combinatorial `d`-sphere is a combinatorial
`d`-sphere. -/
theorem IsFormanSphere.barycentricSubdivision {ι : Type*} {K : AbstractSimplicialComplex ι}
    {d : ℕ} (hS : IsFormanSphere K d) : IsFormanSphere K.barycentricSubdivision d := by
  classical
  have hp : K.barycentricSubdivision.IsPseudomanifold d :=
    AbstractSimplicialComplex.IsPseudomanifold.barycentricSubdivision hS.isPseudomanifold
  have hc : K.barycentricSubdivision.IsClosedWeakPseudomanifold d :=
    AbstractSimplicialComplex.IsClosedWeakPseudomanifold.barycentricSubdivision
      hS.isClosedWeakPseudomanifold
  have hfin : K.barycentricSubdivision.faces.Finite :=
    AbstractSimplicialComplex.finite_faces_barycentricSubdivision hS.finite_faces
  refine (isFormanSphere_iff_exists_collapsible_deletion hp hc hfin).mpr ?_
  cases d with
  | zero =>
    obtain ⟨v, w, hv, hw, hvw, hfaces⟩ := hS.card_zero_simplices_eq_two
    have hvK : v ∈ K := by change v ∈ K.faces; rw [hfaces]; exact Set.mem_insert _ _
    have hwK : w ∈ K := by
      change w ∈ K.faces; rw [hfaces]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    let u₀ : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex := ⟨v, hvK⟩
    let u₁ : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex := ⟨w, hwK⟩
    have hBpure : K.barycentricSubdivision.toPreAbstractSimplicialComplex.IsPure 0 :=
      hS.isPure.barycentricSubdivision
    have hτ_mem : ({u₁} : Finset _) ∈ K.barycentricSubdivision := by
      rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        _root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff]
      exact ⟨Finset.singleton_nonempty u₁, by simp⟩
    have hτ_max : Maximal (· ∈ K.barycentricSubdivision) ({u₁} : Finset _) :=
      ⟨hτ_mem, fun ρ hρ hsub ↦ by
        have hle := hBpure.card_le hρ
        exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hle)).symm.subset⟩
    have hdel_eq :
        deletion K.barycentricSubdivision.toPreAbstractSimplicialComplex {u₁} = point u₀ := by
      refine SetLike.ext fun ρ ↦ ?_
      rw [mem_deletion, mem_point]
      constructor
      · rintro ⟨hρB, hnot⟩
        have hρne : ρ.Nonempty :=
          (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp hρB).1
        have hρcard : ρ.card = 1 := by
          have hpos : 0 < ρ.card := Finset.card_pos.mpr hρne
          have hle : ρ.card ≤ 1 := hBpure.card_le hρB
          omega
        obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hρcard
        have hzK : z.1 ∈ K.faces := z.2
        rw [hfaces, Set.mem_insert_iff, Set.mem_singleton_iff] at hzK
        rcases hzK with hzv | hzw
        · exact congrArg (fun x ↦ ({x} : Finset _)) (Subtype.ext hzv)
        · have hzu : z = u₁ := Subtype.ext hzw
          exact (hnot (by rw [hzu])).elim
      · rintro rfl
        refine ⟨?_, fun hsub ↦ hvw ?_⟩
        · rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
            TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff]
          exact ⟨Finset.singleton_nonempty u₀, by simp⟩
        · have hu : u₁ = u₀ := Finset.singleton_subset_singleton.mp hsub
          exact (congrArg Subtype.val hu).symm
    refine ⟨{u₁}, hτ_max, ?_⟩
    rw [hdel_eq]
    exact Collapsible.point u₀
  | succ d' =>
    obtain ⟨σ, hσmax, hdel⟩ :=
      (isFormanSphere_iff_exists_collapsible_deletion
        hS.isPseudomanifold hS.isClosedWeakPseudomanifold hS.finite_faces).mp hS
    have hσ_card : σ.card = d' + 2 := hS.isPure.card_eq_of_maximal hσmax
    let vσ : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex := ⟨σ, hσmax.prop⟩
    have hBpure : K.barycentricSubdivision.toPreAbstractSimplicialComplex.IsPure (d' + 1) :=
      hS.isPure.barycentricSubdivision
    have hvσ_mem : ({vσ} : Finset _) ∈ K.barycentricSubdivision.toPreAbstractSimplicialComplex := by
      rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff]
      exact ⟨Finset.singleton_nonempty vσ, by simp⟩
    obtain ⟨τ, hτB, hvστ, hτ_card⟩ := hBpure.exists_coface hvσ_mem
    have hτ_max : Maximal (· ∈ K.barycentricSubdivision) τ :=
      ⟨hτB, fun ρ hρ hsub ↦ by
        have hle := hBpure.card_le hρ
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hτ_card]; exact hle)).symm.subset⟩
    refine ⟨τ, hτ_max, ?_⟩
    exact collapsible_deletion_barycentricSubdivision_step hσmax hσ_card hdel hτB hτ_card
      (Finset.singleton_subset_iff.mp hvστ)
      (fun hmax' ↦ barycentricSubdivision_simplexBoundary_deletion_collapsible hσ_card hmax')

/-- Every iterated barycentric subdivision `iterBd K k` of a combinatorial `d`-sphere is a
combinatorial `d`-sphere. -/
theorem IsFormanSphere.iterBd {ι : Type*} {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hS : IsFormanSphere K d) (k : ℕ) :
    IsFormanSphere (AbstractSimplicialComplex.iterBd K k) d := by
  induction k with
  | zero =>
    rw [AbstractSimplicialComplex.iterBd_zero]
    exact hS
  | succ k ih =>
    rw [AbstractSimplicialComplex.iterBd_succ]
    exact ih.barycentricSubdivision

end SubdivisionSpheres

end Papers.arxiv_2511_10319
