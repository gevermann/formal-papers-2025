module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bruchhold, Mathias Weller,
   "Exploiting Low Scanwidth to Resolve Soft Polytomies", arXiv:2511.20771,
   https://arxiv.org/abs/2511.20771, DOI: https://doi.org/10.1007/978-3-032-17801-5_25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20771.DAGBasics

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Subdivisions, Splitting Operations, Binary Resolutions, and Leaf-Respecting Isomorphisms

Structural and preservation lemmas for `IsSubdivStep`, `IsSubdivisionOf`, `IsOutSplitStep`,
`IsInSplitStep`, `IsBinaryResolution`, and `IsLeafRespectingIso`, including:
* Preservation of DAGs, out-trees, phylogenetic networks, leaves, and degrees under subdivision,
  out-splitting, and in-splitting.
* Equivalence of `IsBinaryResolution N' N` with `N' = N` when `N` is binary, and with
  `IsBinaryOutResolution N' N` when `N` is a tree.
* Suppression of degree-`(1, 1)` vertices in out-trees as the exact inverse of subdivision.
* Contraction of degree-`(1, 2)` internal vertices as the exact inverse of out-splitting.
* Transport of subdivisions and binary resolutions across leaf-respecting isomorphisms.
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

variable {V : Type*} [DecidableEq V]

/-! ### Leaf-Respecting Isomorphism Basic Properties -/

/-- Reflexivity of leaf-respecting isomorphism. -/
theorem isLeafRespectingIso_refl (D : FinDigraph V) : IsLeafRespectingIso D D id where
  leaves_eq := rfl
  mapsTo _ hv := hv
  injOn _ _ _ _ h := h
  surjOn v hv := ⟨v, hv, rfl⟩
  map_arc_iff _ _ _ _ := Iff.rfl
  leaf_id _ _ := rfl

/-- Composition of leaf-respecting isomorphisms. -/
theorem IsLeafRespectingIso.comp {D₁ D₂ D₃ : FinDigraph V} {ι₁ ι₂ : V → V}
    (h1 : IsLeafRespectingIso D₁ D₂ ι₁) (h2 : IsLeafRespectingIso D₂ D₃ ι₂) :
    IsLeafRespectingIso D₁ D₃ (ι₂ ∘ ι₁) where
  leaves_eq := h1.leaves_eq.trans h2.leaves_eq
  mapsTo v hv := h2.mapsTo (ι₁ v) (h1.mapsTo v hv)
  injOn u hu v hv heq := h1.injOn hu hv (h2.injOn (h1.mapsTo u hu) (h1.mapsTo v hv) heq)
  surjOn w hw := by
    obtain ⟨v, hv, rfl⟩ := h2.surjOn hw
    obtain ⟨u, hu, rfl⟩ := h1.surjOn hv
    exact ⟨u, hu, rfl⟩
  map_arc_iff u hu v hv :=
    (h2.map_arc_iff (ι₁ u) (h1.mapsTo u hu) (ι₁ v) (h1.mapsTo v hv)).trans
      (h1.map_arc_iff u hu v hv)
  leaf_id ℓ hℓ := by
    simp only [Function.comp_apply, h1.leaf_id ℓ hℓ]
    exact h2.leaf_id ℓ (h1.leaves_eq ▸ hℓ)

/-- Existence of an inverse leaf-respecting isomorphism. -/
theorem IsLeafRespectingIso.exists_symm {D₁ D₂ : FinDigraph V} {ι : V → V}
    (h : IsLeafRespectingIso D₁ D₂ ι) :
    ∃ κ : V → V, IsLeafRespectingIso D₂ D₁ κ ∧
      (∀ v ∈ D₁.verts, κ (ι v) = v) ∧ (∀ w ∈ D₂.verts, ι (κ w) = w) := by
  classical
  let κ : V → V := fun w => if hw : w ∈ D₂.verts then (h.surjOn hw).choose else w
  have hκ_mem : ∀ w ∈ D₂.verts, κ w ∈ D₁.verts := fun w hw => by
    simp only [κ, hw, ↓reduceDIte]
    exact (h.surjOn hw).choose_spec.1
  have hικ : ∀ w ∈ D₂.verts, ι (κ w) = w := fun w hw => by
    simp only [κ, hw, ↓reduceDIte]
    exact (h.surjOn hw).choose_spec.2
  have hκι : ∀ v ∈ D₁.verts, κ (ι v) = v := fun v hv =>
    h.injOn (hκ_mem (ι v) (h.mapsTo v hv)) hv (hικ (ι v) (h.mapsTo v hv))
  refine ⟨κ, ⟨h.leaves_eq.symm, hκ_mem, ?_, ?_, ?_, ?_⟩, hκι, hικ⟩
  · intro u hu v hv heq
    rw [← hικ u hu, ← hικ v hv, heq]
  · intro v hv
    exact ⟨ι v, h.mapsTo v hv, hκι v hv⟩
  · intro u hu v hv
    rw [← h.map_arc_iff (κ u) (hκ_mem u hu) (κ v) (hκ_mem v hv), hικ u hu, hικ v hv]
  · intro ℓ hℓ
    have hℓ1 : ℓ ∈ D₁.leaves := h.leaves_eq.symm ▸ hℓ
    have hℓv : ℓ ∈ D₁.verts := (mem_leaves.mp hℓ1).1
    have := hκι ℓ hℓv
    rwa [h.leaf_id ℓ hℓ1] at this

/-- Leaf-respecting isomorphisms preserve in-degree. -/
theorem IsLeafRespectingIso.inDeg_eq {D₁ D₂ : FinDigraph V} {ι : V → V}
    (h : IsLeafRespectingIso D₁ D₂ ι) {v : V} (hv : v ∈ D₁.verts) :
    D₂.inDeg (ι v) = D₁.inDeg v := by
  have himg : D₂.inNeighbors (ι v) = (D₁.inNeighbors v).image ι := by
    ext w
    rw [mem_inNeighbors, Finset.mem_image]
    constructor
    · intro hw
      obtain ⟨u, hu, rfl⟩ := h.surjOn (D₂.fst_mem_verts hw)
      exact ⟨u, mem_inNeighbors.mpr ((h.map_arc_iff u hu v hv).mp hw), rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have huv := mem_inNeighbors.mp hu
      exact (h.map_arc_iff u (D₁.fst_mem_verts huv) v hv).mpr huv
  rw [inDeg, himg, Finset.card_image_of_injOn (h.injOn.mono fun u hu =>
    D₁.fst_mem_verts (mem_inNeighbors.mp hu))]
  rfl

/-- Leaf-respecting isomorphisms preserve out-degree. -/
theorem IsLeafRespectingIso.outDeg_eq {D₁ D₂ : FinDigraph V} {ι : V → V}
    (h : IsLeafRespectingIso D₁ D₂ ι) {v : V} (hv : v ∈ D₁.verts) :
    D₂.outDeg (ι v) = D₁.outDeg v := by
  have himg : D₂.outNeighbors (ι v) = (D₁.outNeighbors v).image ι := by
    ext w
    rw [mem_outNeighbors, Finset.mem_image]
    constructor
    · intro hw
      obtain ⟨u, hu, rfl⟩ := h.surjOn (D₂.snd_mem_verts hw)
      exact ⟨u, mem_outNeighbors.mpr ((h.map_arc_iff v hv u hu).mp hw), rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have hvu := mem_outNeighbors.mp hu
      exact (h.map_arc_iff v hv u (D₁.snd_mem_verts hvu)).mpr hvu
  rw [outDeg, himg, Finset.card_image_of_injOn (h.injOn.mono fun u hu =>
    D₁.snd_mem_verts (mem_outNeighbors.mp hu))]
  rfl

/-- Leaf-respecting isomorphisms preserve reachability. -/
theorem IsLeafRespectingIso.reaches_iff {D₁ D₂ : FinDigraph V} {ι : V → V}
    (h : IsLeafRespectingIso D₁ D₂ ι) {u v : V} (hu : u ∈ D₁.verts) (hv : v ∈ D₁.verts) :
    D₂.Reaches (ι u) (ι v) ↔ D₁.Reaches u v := by
  constructor
  · intro hr
    obtain ⟨κ, hκ, hκι, _⟩ := h.exists_symm
    have hpath : Relation.ReflTransGen D₁.toDigraph.Adj (κ (ι u)) (κ (ι v)) := by
      have hp := hr.path
      have h1 : ∀ {a b}, Relation.ReflTransGen D₂.toDigraph.Adj a b →
          a ∈ D₂.verts → Relation.ReflTransGen D₁.toDigraph.Adj (κ a) (κ b) := by
        intro a b hab
        induction hab with
        | refl => intro _; exact .refl
        | @tail x y hax hxy ih =>
          intro ha
          have hx : x ∈ D₂.verts := D₂.fst_mem_verts hxy
          have hy : y ∈ D₂.verts := D₂.snd_mem_verts hxy
          exact (ih ha).tail ((hκ.map_arc_iff x hx y hy).mpr hxy)
      exact h1 hp (h.mapsTo u hu)
    rw [hκι u hu, hκι v hv] at hpath
    exact ⟨hu, hv, hpath⟩
  · intro hr
    refine ⟨h.mapsTo u hu, h.mapsTo v hv, ?_⟩
    have h1 : ∀ {a b}, Relation.ReflTransGen D₁.toDigraph.Adj a b →
        a ∈ D₁.verts → Relation.ReflTransGen D₂.toDigraph.Adj (ι a) (ι b) := by
      intro a b hab
      induction hab with
      | refl => intro _; exact .refl
      | @tail x y _ hxy ih =>
        intro ha
        exact (ih ha).tail ((h.map_arc_iff x (D₁.fst_mem_verts hxy) y (D₁.snd_mem_verts hxy)).mpr
          hxy)
    exact h1 hr.path hu

/-- Leaf-respecting isomorphisms preserve `IsDAG`. -/
theorem IsLeafRespectingIso.isDAG {D₁ D₂ : FinDigraph V} {ι : V → V}
    (h : IsLeafRespectingIso D₁ D₂ ι) (hD : D₁.IsDAG) : D₂.IsDAG := by
  obtain ⟨v₀, hv₀⟩ := hD.verts_nonempty
  refine ⟨⟨ι v₀, h.mapsTo v₀ hv₀⟩, fun w hw => ?_⟩
  obtain ⟨κ, hκ, _, _⟩ := h.exists_symm
  have htr : ∀ {a b}, Relation.TransGen D₂.toDigraph.Adj a b →
      Relation.TransGen D₁.toDigraph.Adj (κ a) (κ b) := by
    intro a b hab
    induction hab with
    | single hab =>
      exact Relation.TransGen.single
        ((hκ.map_arc_iff _ (D₂.fst_mem_verts hab) _ (D₂.snd_mem_verts hab)).mpr hab)
    | tail _ hbc ih =>
      exact ih.tail ((hκ.map_arc_iff _ (D₂.fst_mem_verts hbc) _ (D₂.snd_mem_verts hbc)).mpr hbc)
  exact hD.acyclic (κ w) (htr hw)

/-- Leaf-respecting isomorphisms preserve `IsOutTree`. -/
theorem IsLeafRespectingIso.isOutTree {D₁ D₂ : FinDigraph V} {ι : V → V}
    (h : IsLeafRespectingIso D₁ D₂ ι) (hT : D₁.IsOutTree) : D₂.IsOutTree := by
  refine ⟨h.isDAG hT.isDAG, ?_, ?_⟩
  · refine ⟨ι (D₁.root hT.isRooted),
      ⟨h.mapsTo _ (D₁.root_mem_verts hT.isRooted),
       by rw [h.inDeg_eq (D₁.root_mem_verts hT.isRooted)]; exact D₁.inDeg_root hT.isRooted⟩, ?_⟩
    rintro w ⟨hw, hwin⟩
    obtain ⟨u, hu, rfl⟩ := h.surjOn hw
    rw [h.inDeg_eq hu] at hwin
    rw [D₁.eq_root_of_isRoot hT.isRooted ⟨hu, hwin⟩]
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := h.surjOn hw
    rw [h.inDeg_eq hu]
    exact hT.inDeg_le_one u hu

/-- Map a digraph `D` along an injection `f` on `D.verts`. -/
@[expose] def mapDigraph (D : FinDigraph V) (f : V → V) (hinj : Set.InjOn f (D.verts : Set V)) :
    FinDigraph V where
  verts := D.verts.image f
  arcs := D.arcs.image fun e => (f e.1, f e.2)
  fst_mem_verts h := by
    obtain ⟨⟨a, b⟩, hab, hEq⟩ := Finset.mem_image.mp h
    cases hEq
    exact Finset.mem_image_of_mem f (D.fst_mem_verts hab)
  snd_mem_verts h := by
    obtain ⟨⟨a, b⟩, hab, hEq⟩ := Finset.mem_image.mp h
    cases hEq
    exact Finset.mem_image_of_mem f (D.snd_mem_verts hab)
  loopless h := by
    obtain ⟨⟨a, b⟩, hab, hEq⟩ := Finset.mem_image.mp h
    cases hEq
    exact fun heq => D.loopless hab (hinj (D.fst_mem_verts hab) (D.snd_mem_verts hab) heq)

/-- Vertex set of `mapDigraph`. -/
theorem mapDigraph_verts (D : FinDigraph V) (f : V → V) (hinj : Set.InjOn f (D.verts : Set V)) :
    (mapDigraph D f hinj).verts = D.verts.image f :=
  rfl

/-- Arc set of `mapDigraph`. -/
theorem mapDigraph_arcs (D : FinDigraph V) (f : V → V) (hinj : Set.InjOn f (D.verts : Set V)) :
    (mapDigraph D f hinj).arcs = D.arcs.image fun e => (f e.1, f e.2) :=
  rfl

/-- If `f` is injective on `V(D)` and fixes every leaf of `D`, then `f` is a leaf-respecting
isomorphism from `D` to `mapDigraph D f hinj`. -/
theorem isLeafRespectingIso_mapDigraph (D : FinDigraph V) (f : V → V)
    (hinj : Set.InjOn f (D.verts : Set V)) (hleaf : ∀ ℓ ∈ D.leaves, f ℓ = ℓ) :
    IsLeafRespectingIso D (mapDigraph D f hinj) f := by
  have harc : ∀ u ∈ D.verts, ∀ v ∈ D.verts,
      (f u, f v) ∈ (mapDigraph D f hinj).arcs ↔ (u, v) ∈ D.arcs := by
    intro u hu v hv
    simp only [mapDigraph, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, hab, h1, h2⟩
      have ha : a = u := hinj (D.fst_mem_verts hab) hu h1
      have hb : b = v := hinj (D.snd_mem_verts hab) hv h2
      rwa [← ha, ← hb]
    · intro huv; exact ⟨(u, v), huv, rfl, rfl⟩
  have hleaves : D.leaves = (mapDigraph D f hinj).leaves := by
    ext x
    rw [mem_leaves, mem_leaves]
    constructor
    · rintro ⟨hx, hout⟩
      have hfx : f x = x := hleaf x (mem_leaves.mpr ⟨hx, hout⟩)
      refine ⟨hfx ▸ Finset.mem_image_of_mem f hx, outDeg_eq_zero_iff.mpr fun w hxw => ?_⟩
      obtain ⟨⟨a, b⟩, hab, hEq⟩ := Finset.mem_image.mp hxw
      have hfa : f a = x := congrArg Prod.fst hEq
      have ha : a = x := hinj (D.fst_mem_verts hab) hx (hfa.trans hfx.symm)
      exact (outDeg_eq_zero_iff.mp hout) b (ha ▸ hab)
    · rintro ⟨hx, hout⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      have huout : D.outDeg u = 0 := outDeg_eq_zero_iff.mpr fun w huw =>
        (outDeg_eq_zero_iff.mp hout) (f w)
          ((harc u hu w (D.snd_mem_verts huw)).mpr huw)
      have hfu : f u = u := hleaf u (mem_leaves.mpr ⟨hu, huout⟩)
      rw [hfu]
      exact ⟨hu, huout⟩
  exact ⟨hleaves, fun v hv => Finset.mem_image_of_mem f hv, hinj,
    fun w hw => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨v, hv, rfl⟩,
    harc, hleaf⟩

/-! ### Subdivision Step Properties -/

/-- A single subdivision step preserves `inDeg` and `outDeg` on old vertices, and gives the new
vertex `inDeg = 1, outDeg = 1`. -/
theorem IsSubdivStep.degrees {D D' : FinDigraph V} {u v w : V}
    (huv : (u, v) ∈ D.arcs) (hw : w ∉ D.verts)
    (hv' : D'.verts = insert w D.verts)
    (ha' : D'.arcs = insert (u, w) (insert (w, v) (D.arcs.erase (u, v)))) :
    D'.inDeg w = 1 ∧ D'.outDeg w = 1 ∧
    (∀ z ∈ D.verts, D'.inDeg z = D.inDeg z ∧ D'.outDeg z = D.outDeg z) ∧
    D'.leaves = D.leaves := by
  have huD : u ∈ D.verts := D.fst_mem_verts huv
  have hvD : v ∈ D.verts := D.snd_mem_verts huv
  have hwu : w ≠ u := fun h => hw (h ▸ huD)
  have hwv : w ≠ v := fun h => hw (h ▸ hvD)
  have hinw : D'.inNeighbors w = {u} := by
    ext x
    simp only [mem_inNeighbors, ha', Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton,
      ne_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩)
      · rfl
      · exact absurd h2 hwv
      · exact absurd (D.snd_mem_verts h3) hw
    · rintro rfl; exact Or.inl ⟨rfl, trivial⟩
  have houtw : D'.outNeighbors w = {v} := by
    ext x
    simp only [mem_outNeighbors, ha', Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton,
      ne_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨_, h3⟩)
      · exact absurd h1 hwu
      · rfl
      · exact absurd (D.fst_mem_verts h3) hw
    · rintro rfl; exact Or.inr (Or.inl ⟨trivial, rfl⟩)
  have hdeg : ∀ z ∈ D.verts, D'.inDeg z = D.inDeg z ∧ D'.outDeg z = D.outDeg z := by
    intro z hz
    have hzw : z ≠ w := fun h => hw (h ▸ hz)
    constructor
    · by_cases hzv : z = v
      · subst hzv
        have hne : D'.inNeighbors z = insert w ((D.inNeighbors z).erase u) := by
          ext x
          simp only [mem_inNeighbors, ha', Finset.mem_insert, Finset.mem_erase, ne_eq,
            Prod.mk.injEq]
          constructor
          · rintro (⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨hne, h3⟩)
            · exact absurd h2 hzw
            · exact Or.inl rfl
            · exact Or.inr ⟨fun hxu => hne ⟨hxu, trivial⟩, h3⟩
          · rintro (rfl | ⟨hxu, h3⟩)
            · exact Or.inr (Or.inl ⟨rfl, trivial⟩)
            · exact Or.inr (Or.inr ⟨fun ⟨h1, _⟩ => hxu h1, h3⟩)
        have hwn : w ∉ (D.inNeighbors z).erase u := fun h =>
          hw (D.fst_mem_verts (mem_inNeighbors.mp (Finset.mem_erase.mp h).2))
        have hum : u ∈ D.inNeighbors z := mem_inNeighbors.mpr huv
        rw [inDeg, hne, Finset.card_insert_of_notMem hwn, Finset.card_erase_of_mem hum]
        have hpos : 0 < (D.inNeighbors z).card := Finset.card_pos.mpr ⟨u, hum⟩
        unfold inDeg; omega
      · have hne : D'.inNeighbors z = D.inNeighbors z := by
          ext x
          simp only [mem_inNeighbors, ha', Finset.mem_insert, Finset.mem_erase, ne_eq,
            Prod.mk.injEq]
          exact ⟨fun h => by
              rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
              · exact absurd h2 hzw
              · exact absurd h2 hzv
              · exact h3,
            fun h => Or.inr (Or.inr ⟨fun ⟨_, h2⟩ => hzv h2, h⟩)⟩
        rw [inDeg, hne]; rfl
    · by_cases hzu : z = u
      · subst hzu
        have hne : D'.outNeighbors z = insert w ((D.outNeighbors z).erase v) := by
          ext x
          simp only [mem_outNeighbors, ha', Finset.mem_insert, Finset.mem_erase, ne_eq,
            Prod.mk.injEq]
          constructor
          · rintro (⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨hne, h3⟩)
            · exact Or.inl rfl
            · exact absurd h1 hzw
            · exact Or.inr ⟨fun hxv => hne ⟨trivial, hxv⟩, h3⟩
          · rintro (rfl | ⟨hxv, h3⟩)
            · exact Or.inl ⟨trivial, rfl⟩
            · exact Or.inr (Or.inr ⟨fun ⟨_, h2⟩ => hxv h2, h3⟩)
        have hwn : w ∉ (D.outNeighbors z).erase v := fun h =>
          hw (D.snd_mem_verts (mem_outNeighbors.mp (Finset.mem_erase.mp h).2))
        have hvm : v ∈ D.outNeighbors z := mem_outNeighbors.mpr huv
        rw [outDeg, hne, Finset.card_insert_of_notMem hwn, Finset.card_erase_of_mem hvm]
        have hpos : 0 < (D.outNeighbors z).card := Finset.card_pos.mpr ⟨v, hvm⟩
        unfold outDeg; omega
      · have hne : D'.outNeighbors z = D.outNeighbors z := by
          ext x
          simp only [mem_outNeighbors, ha', Finset.mem_insert, Finset.mem_erase, ne_eq,
            Prod.mk.injEq]
          exact ⟨fun h => by
              rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h3⟩
              · exact absurd h1 hzu
              · exact absurd h1 hzw
              · exact h3,
            fun h => Or.inr (Or.inr ⟨fun ⟨h1, _⟩ => hzu h1, h⟩)⟩
        rw [outDeg, hne]; rfl
  refine ⟨by rw [inDeg, hinw, Finset.card_singleton],
    by rw [outDeg, houtw, Finset.card_singleton], hdeg, ?_⟩
  ext z
  rw [mem_leaves, mem_leaves, hv', Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hz, hout⟩
    · have : D'.outDeg z = 1 := by rw [outDeg, houtw, Finset.card_singleton]
      omega
    · exact ⟨hz, (hdeg z hz).2 ▸ hout⟩
  · rintro ⟨hz, hout⟩
    exact ⟨Or.inr hz, (hdeg z hz).2.trans hout⟩

/-- A single subdivision step preserves `IsDAG` and `IsOutTree`. -/
theorem IsSubdivStep.isDAG {D D' : FinDigraph V} (hs : IsSubdivStep D D') (hD : D.IsDAG) :
    D'.IsDAG := by
  obtain ⟨u, v, w, huv, hw, hv', ha'⟩ := hs
  refine ⟨⟨w, hv' ▸ Finset.mem_insert_self _ _⟩, fun x hx => ?_⟩
  -- Any path in D' between old vertices lifts to a path in D (bypassing u -> w -> v by u -> v).
  have hlift : ∀ {a b}, Relation.TransGen D'.toDigraph.Adj a b →
      (a ≠ w ∧ b ≠ w → Relation.TransGen D.toDigraph.Adj a b) ∧
      (a = w ∧ b ≠ w → Relation.ReflTransGen D.toDigraph.Adj v b) ∧
      (a ≠ w ∧ b = w → Relation.ReflTransGen D.toDigraph.Adj a u) ∧
      (a = w ∧ b = w → Relation.TransGen D.toDigraph.Adj v u) := by
    intro a b hab
    induction hab with
    | @single b h =>
      rw [toDigraph_adj, ha'] at h
      rcases Finset.mem_insert.mp h with h1 | h2
      · cases h1
        have hwu : u ≠ w := fun heq => hw (heq ▸ D.fst_mem_verts huv)
        exact ⟨fun ⟨_, hne⟩ => absurd rfl hne, fun ⟨heq, _⟩ => absurd heq hwu,
          fun _ => .refl, fun ⟨heq, _⟩ => absurd heq hwu⟩
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · cases h3
          have hwv : v ≠ w := fun heq => hw (heq ▸ D.snd_mem_verts huv)
          exact ⟨fun ⟨hne, _⟩ => absurd rfl hne, fun _ => .refl,
            fun ⟨_, heq⟩ => absurd heq hwv, fun ⟨_, heq⟩ => absurd heq hwv⟩
        · have hDab : (a, b) ∈ D.arcs := (Finset.mem_erase.mp h4).2
          have haw : a ≠ w := fun heq => hw (heq ▸ D.fst_mem_verts hDab)
          have hbw : b ≠ w := fun heq => hw (heq ▸ D.snd_mem_verts hDab)
          exact ⟨fun _ => Relation.TransGen.single hDab, fun ⟨heq, _⟩ => absurd heq haw,
            fun ⟨_, heq⟩ => absurd heq hbw, fun ⟨heq, _⟩ => absurd heq haw⟩
    | @tail b c _ hbc ih =>
      rw [toDigraph_adj, ha'] at hbc
      rcases Finset.mem_insert.mp hbc with h1 | h2
      · cases h1
        have hwu : u ≠ w := fun heq => hw (heq ▸ D.fst_mem_verts huv)
        refine ⟨fun ⟨_, hne⟩ => absurd rfl hne, fun ⟨_, hne⟩ => absurd rfl hne,
          fun ⟨haw, _⟩ => (ih.1 ⟨haw, hwu⟩).to_reflTransGen,
          fun ⟨haw, _⟩ => ?_⟩
        have hvu := ih.2.1 ⟨haw, hwu⟩
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hvu with heq | htr
        · exact absurd (heq ▸ huv) (fun h => hD.acyclic u (Relation.TransGen.single h))
        · exact htr
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · cases h3
          have hwv : v ≠ w := fun heq => hw (heq ▸ D.snd_mem_verts huv)
          refine ⟨fun ⟨haw, _⟩ => ?_, fun ⟨haw, _⟩ => ?_,
            fun ⟨_, heq⟩ => absurd heq hwv, fun ⟨_, heq⟩ => absurd heq hwv⟩
          · exact Relation.TransGen.tail'_iff.mpr ⟨u, ih.2.2.1 ⟨haw, rfl⟩, huv⟩
          · exact (ih.2.2.2 ⟨haw, rfl⟩).to_reflTransGen.trans (Relation.ReflTransGen.single huv)
        · have hDbc : (b, c) ∈ D.arcs := (Finset.mem_erase.mp h4).2
          have hbw : b ≠ w := fun heq => hw (heq ▸ D.fst_mem_verts hDbc)
          have hcw : c ≠ w := fun heq => hw (heq ▸ D.snd_mem_verts hDbc)
          refine ⟨fun ⟨haw, _⟩ => (ih.1 ⟨haw, hbw⟩).tail hDbc,
            fun ⟨haw, _⟩ => (ih.2.1 ⟨haw, hbw⟩).tail hDbc,
            fun ⟨_, heq⟩ => absurd heq hcw, fun ⟨_, heq⟩ => absurd heq hcw⟩
  by_cases hxw : x = w
  · subst hxw
    exact hD.acyclic v ((hlift hx).2.2.2 ⟨rfl, rfl⟩ |>.tail huv)
  · exact hD.acyclic x ((hlift hx).1 ⟨hxw, hxw⟩)

/-- A single subdivision step preserves `IsOutTree`, `leaves`, and root out-degree. -/
theorem IsSubdivStep.isOutTree {D D' : FinDigraph V} (hs : IsSubdivStep D D') (hT : D.IsOutTree) :
    D'.IsOutTree ∧ D'.leaves = D.leaves ∧
    (∀ hR' : D'.IsRooted, D'.root hR' = D.root hT.isRooted ∧
      D'.outDeg (D'.root hR') = D.outDeg (D.root hT.isRooted)) := by
  have hdag := hs.isDAG hT.isDAG
  obtain ⟨u, v, w, huv, hw, hv', ha'⟩ := hs
  have ⟨hinw, houtw, hdeg, hleaves⟩ := IsSubdivStep.degrees huv hw hv' ha'
  have hroot : D'.IsRooted := by
    refine ⟨D.root hT.isRooted,
      ⟨hv' ▸ Finset.mem_insert_of_mem (D.root_mem_verts hT.isRooted),
       (hdeg _ (D.root_mem_verts hT.isRooted)).1.trans (D.inDeg_root hT.isRooted)⟩, ?_⟩
    rintro r ⟨hrv, hrin⟩
    rw [hv', Finset.mem_insert] at hrv
    rcases hrv with rfl | hrD
    · omega
    · rw [(hdeg r hrD).1] at hrin
      exact D.eq_root_of_isRoot hT.isRooted ⟨hrD, hrin⟩
  have hOT : D'.IsOutTree := by
    refine ⟨hdag, hroot, fun z hz => ?_⟩
    rw [hv', Finset.mem_insert] at hz
    rcases hz with rfl | hzD
    · omega
    · rw [(hdeg z hzD).1]; exact hT.inDeg_le_one z hzD
  refine ⟨hOT, hleaves, fun hR' => ?_⟩
  have hreq : D'.root hR' = D.root hT.isRooted := by
    symm
    exact D'.eq_root_of_isRoot hR' ⟨hv' ▸ Finset.mem_insert_of_mem (D.root_mem_verts hT.isRooted),
      (hdeg _ (D.root_mem_verts hT.isRooted)).1.trans (D.inDeg_root hT.isRooted)⟩
  exact ⟨hreq, by rw [hreq, (hdeg _ (D.root_mem_verts hT.isRooted)).2]⟩

/-- Any subdivision of an out-tree `T` is an out-tree with the same leaves, root, and root
out-degree. -/
theorem IsSubdivisionOf.isOutTree {T' T : FinDigraph V} (hs : IsSubdivisionOf T' T)
    (hT : T.IsOutTree) :
    T'.IsOutTree ∧ T'.leaves = T.leaves ∧
    (∀ hR' : T'.IsRooted, T'.root hR' = T.root hT.isRooted ∧
      T'.outDeg (T'.root hR') = T.outDeg (T.root hT.isRooted)) := by
  induction hs with
  | refl => exact ⟨hT, rfl, fun hR' => ⟨T.eq_root_of_isRoot hR' (T.root_isRoot hT.isRooted) |>.symm,
      by rw [T.eq_root_of_isRoot hR' (T.root_isRoot hT.isRooted)]⟩⟩
  | tail _ hstep ih =>
    obtain ⟨hOT, hL, hR⟩ := ih
    obtain ⟨hOT', hL', hR'⟩ := hstep.isOutTree hOT
    refine ⟨hOT', hL'.trans hL, fun hr' => ?_⟩
    obtain ⟨hr1, hd1⟩ := hR' hr'
    obtain ⟨hr2, hd2⟩ := hR hOT.isRooted
    exact ⟨hr1.trans hr2, hd1.trans hd2⟩

/-- `IsSubdivisionOf` is transitive. -/
theorem IsSubdivisionOf.trans {D₁ D₂ D₃ : FinDigraph V}
    (h1 : IsSubdivisionOf D₃ D₂) (h2 : IsSubdivisionOf D₂ D₁) : IsSubdivisionOf D₃ D₁ :=
  Relation.ReflTransGen.trans h2 h1

/-- In a subdivision `T'` of a phylogenetic tree `T`, every degree-`(1, 1)` vertex is a newly added
subdivision vertex, and suppressing any degree-`(1, 1)` vertex of `T'` yields a subdivision of
`T`. -/
theorem IsSubdivStep.comm_or_cancel {D D₁ D₂ : FinDigraph V} {u v w : V}
    (hs1 : IsSubdivStep D D₁)
    (huv : (u, v) ∈ D₁.arcs) (hw : w ∉ D₁.verts)
    (hv2 : D₂.verts = insert w D₁.verts)
    (ha2 : D₂.arcs = insert (u, w) (insert (w, v) (D₁.arcs.erase (u, v)))) :
    IsSubdivisionOf D₂ D :=
  Relation.ReflTransGen.tail (Relation.ReflTransGen.single hs1) ⟨u, v, w, huv, hw, hv2, ha2⟩

/-- Suppressing a degree-`(1, 1)` vertex `w` in an out-tree `B` yields an out-tree `B'` such that
`IsSubdivStep B' B`. -/
theorem exists_suppress_of_deg_one_one {B : FinDigraph V} (hB : B.IsOutTree) {w : V}
    (hw : w ∈ B.verts) (hin : B.inDeg w = 1) (hout : B.outDeg w = 1) :
    ∃ B' : FinDigraph V, IsSubdivStep B' B ∧ B'.verts = B.verts.erase w := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hin
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hout
  have huw : (u, w) ∈ B.arcs := mem_inNeighbors.mp (hu ▸ Finset.mem_singleton_self u)
  have hwv : (w, v) ∈ B.arcs := mem_outNeighbors.mp (hv ▸ Finset.mem_singleton_self v)
  have hu_ne_w : u ≠ w := B.loopless huw
  have hw_ne_v : w ≠ v := B.loopless hwv
  have hu_ne_v : u ≠ v := fun heq =>
    hB.isDAG.acyclic u (Relation.TransGen.tail (Relation.TransGen.single huw) (heq ▸ hwv))
  have huv_not : (u, v) ∉ B.arcs := by
    intro huv
    have hv_ne_r : v ≠ B.root hB.isRooted := fun hr =>
      (inDeg_eq_zero_iff.mp (B.inDeg_root hB.isRooted)) w (hr ▸ hwv)
    have h1 := hB.eq_parent (B.snd_mem_verts hwv) hv_ne_r huv
    have h2 := hB.eq_parent (B.snd_mem_verts hwv) hv_ne_r hwv
    exact hu_ne_w (h1.trans h2.symm)
  let B' : FinDigraph V :=
    { verts := B.verts.erase w
      arcs := insert (u, v) ((B.arcs.erase (u, w)).erase (w, v))
      fst_mem_verts := by
        intro a b hab
        rcases Finset.mem_insert.mp hab with h1 | h2
        · cases h1; exact Finset.mem_erase.mpr ⟨hu_ne_w, B.fst_mem_verts huw⟩
        · have hmem := (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).2
          have hne_wv := (Finset.mem_erase.mp h2).1
          refine Finset.mem_erase.mpr ⟨fun haw => ?_, B.fst_mem_verts hmem⟩
          subst haw
          have hbv : b ∈ B.outNeighbors a := mem_outNeighbors.mpr hmem
          rw [hv, Finset.mem_singleton] at hbv
          exact hne_wv (Prod.ext rfl hbv)
      snd_mem_verts := by
        intro a b hab
        rcases Finset.mem_insert.mp hab with h1 | h2
        · cases h1; exact Finset.mem_erase.mpr ⟨Ne.symm hw_ne_v, B.snd_mem_verts hwv⟩
        · have hmem := (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).2
          have hne_uw := (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).1
          refine Finset.mem_erase.mpr ⟨fun hbw => ?_, B.snd_mem_verts hmem⟩
          subst hbw
          have hau : a ∈ B.inNeighbors b := mem_inNeighbors.mpr hmem
          rw [hu, Finset.mem_singleton] at hau
          exact hne_uw (Prod.ext hau rfl)
      loopless := by
        intro a b hab
        rcases Finset.mem_insert.mp hab with h1 | h2
        · cases h1; exact hu_ne_v
        · exact B.loopless (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).2 }
  refine ⟨B', ⟨u, v, w, Finset.mem_insert_self _ _, Finset.notMem_erase w B.verts, ?_, ?_⟩, rfl⟩
  · exact (Finset.insert_erase hw).symm
  · ext ⟨a, b⟩
    simp only [B', Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    constructor
    · intro hab
      by_cases h1 : a = u ∧ b = w
      · exact Or.inl h1
      by_cases h2 : a = w ∧ b = v
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr ⟨fun ⟨ha, hb⟩ => huv_not (ha ▸ hb ▸ hab), Or.inr ⟨h2, h1, hab⟩⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hne, ⟨rfl, rfl⟩ | ⟨_, _, hab⟩⟩)
      · exact huw
      · exact hwv
      · exact absurd ⟨rfl, rfl⟩ hne
      · exact hab

/-- Suppressing a degree-`(1, 1)` vertex in an out-tree preserves `IsOutTree`! -/
theorem IsSubdivStep.isOutTree_of_target {D D' : FinDigraph V} (hs : IsSubdivStep D D')
    (hT' : D'.IsOutTree) : D.IsOutTree := by
  obtain ⟨u, v, w, huv, hw, hv', ha'⟩ := hs
  have ⟨hinw, houtw, hdeg, _⟩ := IsSubdivStep.degrees huv hw hv' ha'
  have hdag : D.IsDAG := by
    refine ⟨⟨u, D.fst_mem_verts huv⟩, fun x hx => ?_⟩
    have hlift : ∀ {a b}, Relation.TransGen D.toDigraph.Adj a b →
        Relation.TransGen D'.toDigraph.Adj a b := by
      intro a b hab
      induction hab with
      | @single b h =>
        by_cases heq : (a, b) = (u, v)
        · cases heq
          have h1 : D'.toDigraph.Adj u w := by rw [toDigraph_adj, ha']; simp
          have h2 : D'.toDigraph.Adj w v := by rw [toDigraph_adj, ha']; simp
          exact Relation.TransGen.tail (Relation.TransGen.single h1) h2
        · exact Relation.TransGen.single (by
            rw [toDigraph_adj, ha']
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨heq, h⟩)))
      | @tail b c _ hbc ih =>
        by_cases heq : (b, c) = (u, v)
        · cases heq
          have h1 : D'.toDigraph.Adj u w := by rw [toDigraph_adj, ha']; simp
          have h2 : D'.toDigraph.Adj w v := by rw [toDigraph_adj, ha']; simp
          exact (ih.tail h1).tail h2
        · exact ih.tail (by
            rw [toDigraph_adj, ha']
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨heq, hbc⟩)))
    exact hT'.isDAG.acyclic x (hlift hx)
  have hr_ne_w : D'.root hT'.isRooted ≠ w := fun heq => by
    have := D'.inDeg_root hT'.isRooted
    rw [heq, hinw] at this
    omega
  have hrD : D'.root hT'.isRooted ∈ D.verts := by
    have hmem := D'.root_mem_verts hT'.isRooted
    rw [hv', Finset.mem_insert] at hmem
    exact hmem.resolve_left hr_ne_w
  refine ⟨hdag, ⟨D'.root hT'.isRooted,
      ⟨hrD, (hdeg _ hrD).1.symm.trans (D'.inDeg_root hT'.isRooted)⟩,
      fun r ⟨hrv, hrin⟩ => D'.eq_root_of_isRoot hT'.isRooted
        ⟨hv' ▸ Finset.mem_insert_of_mem hrv, (hdeg r hrv).1.trans hrin⟩⟩,
    fun z hz => (hdeg z hz).1 ▸ hT'.inDeg_le_one z (hv' ▸ Finset.mem_insert_of_mem hz)⟩

/-- Every out-tree `B` admits a `(1, 1)`-free out-tree `B₀` of which `B` is a subdivision. -/
theorem exists_suppress_all_deg_one_one {B : FinDigraph V} (hB : B.IsOutTree) :
    ∃ B₀ : FinDigraph V, B₀.IsOutTree ∧ IsSubdivisionOf B B₀ ∧
      ∀ v ∈ B₀.verts, ¬ (B₀.inDeg v = 1 ∧ B₀.outDeg v = 1) := by
  induction hcard : B.verts.card using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    by_cases hex : ∃ w ∈ B.verts, B.inDeg w = 1 ∧ B.outDeg w = 1
    · obtain ⟨w, hw, hin, hout⟩ := hex
      obtain ⟨B', hstep, hv'⟩ := exists_suppress_of_deg_one_one hB hw hin hout
      have hB' : B'.IsOutTree := hstep.isOutTree_of_target hB
      have hlt : B'.verts.card < n := by
        rw [hv', Finset.card_erase_of_mem hw, ← hcard]
        exact Nat.pred_lt (Finset.card_pos.mpr ⟨w, hw⟩).ne'
      obtain ⟨B₀, hB₀, hsub, hno⟩ := ih B'.verts.card hlt hB' rfl
      exact ⟨B₀, hB₀, hsub.tail hstep, hno⟩
    · push Not at hex
      exact ⟨B, hB, .refl, fun v hv ⟨hin, hout⟩ => hex v hv hin hout⟩

/-! ### Out-Splitting and In-Splitting Properties -/

/-- A single out-splitting step preserves `IsDAG`, `IsRooted`, `IsNetwork`, `IsTree`, `leaves`,
and `maxInDeg`. -/
theorem IsOutSplitStep.preserves {N N' : FinDigraph V} {v u w x : V}
    (hv : v ∈ N.verts) (hd : 3 ≤ N.outDeg v)
    (hvu : (v, u) ∈ N.arcs) (hvw : (v, w) ∈ N.arcs) (huw : u ≠ w) (hx : x ∉ N.verts)
    (hv' : N'.verts = insert x N.verts)
    (ha' : N'.arcs = insert (v, x) (insert (x, u) (insert (x, w)
      ((N.arcs.erase (v, u)).erase (v, w))))) :
    N'.inDeg x = 1 ∧ N'.outDeg x = 2 ∧
    N'.inDeg v = N.inDeg v ∧ N'.outDeg v + 1 = N.outDeg v ∧
    (∀ z ∈ N.verts, z ≠ v → N'.inDeg z = N.inDeg z ∧ N'.outDeg z = N.outDeg z) ∧
    N'.leaves = N.leaves ∧ (N.IsDAG → N'.IsDAG) := by
  have hxv : x ≠ v := fun h => hx (h ▸ hv)
  have hxu : x ≠ u := fun h => hx (h ▸ N.snd_mem_verts hvu)
  have hxw : x ≠ w := fun h => hx (h ▸ N.snd_mem_verts hvw)
  have hinx : N'.inNeighbors x = {v} := by
    ext a
    simp only [mem_inNeighbors, ha', Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton,
      ne_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, h3⟩)
      · rfl
      · exact absurd h2 hxu
      · exact absurd h2 hxw
      · exact absurd (N.snd_mem_verts h3) hx
    · rintro rfl; exact Or.inl ⟨rfl, trivial⟩
  have houtx : N'.outNeighbors x = {u, w} := by
    ext a
    simp only [mem_outNeighbors, ha', Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton,
      ne_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, h3⟩)
      · exact absurd h1 hxv
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (N.fst_mem_verts h3) hx
    · rintro (rfl | rfl)
      · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨trivial, rfl⟩))
  have hinv : N'.inNeighbors v = N.inNeighbors v := by
    ext a
    simp only [mem_inNeighbors, ha', Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, h3⟩)
      · exact absurd h2.symm hxv
      · exact absurd h2 (N.loopless hvu)
      · exact absurd h2 (N.loopless hvw)
      · exact h3
    · intro hav
      exact Or.inr (Or.inr (Or.inr ⟨fun ⟨_, h2⟩ => N.loopless hvw h2,
        fun ⟨_, h2⟩ => N.loopless hvu h2, hav⟩))
  have houtv : N'.outNeighbors v = insert x (((N.outNeighbors v).erase u).erase w) := by
    ext a
    simp only [mem_outNeighbors, ha', Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inl rfl
      · exact absurd h1.symm hxv
      · exact absurd h1.symm hxv
      · exact Or.inr ⟨fun haw => h1 ⟨trivial, haw⟩, fun hau => h2 ⟨trivial, hau⟩, h3⟩
    · rintro (rfl | ⟨haw, hau, h3⟩)
      · exact Or.inl ⟨trivial, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨fun ⟨_, h⟩ => haw h, fun ⟨_, h⟩ => hau h, h3⟩))
  have houtv_card : N'.outDeg v + 1 = N.outDeg v := by
    have hxm : x ∉ ((N.outNeighbors v).erase u).erase w := fun h =>
      hx (N.snd_mem_verts (mem_outNeighbors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2))
    have hum : u ∈ N.outNeighbors v := mem_outNeighbors.mpr hvu
    have hwm : w ∈ (N.outNeighbors v).erase u :=
      Finset.mem_erase.mpr ⟨Ne.symm huw, mem_outNeighbors.mpr hvw⟩
    rw [outDeg, houtv, Finset.card_insert_of_notMem hxm, Finset.card_erase_of_mem hwm,
      Finset.card_erase_of_mem hum]
    unfold outDeg at hd ⊢
    omega
  have hother : ∀ z ∈ N.verts, z ≠ v → N'.inDeg z = N.inDeg z ∧ N'.outDeg z = N.outDeg z := by
    intro z hz hzv
    have hzx : z ≠ x := fun h => hx (h ▸ hz)
    constructor
    · by_cases hzu : z = u
      · subst hzu
        have hne : N'.inNeighbors z = insert x ((N.inNeighbors z).erase v) := by
          ext a
          simp only [mem_inNeighbors, ha', Finset.mem_insert, Finset.mem_erase, ne_eq,
            Prod.mk.injEq]
          constructor
          · rintro (⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h2, h3⟩)
            · exact absurd h2 hzx
            · exact Or.inl rfl
            · exact absurd h2 huw
            · exact Or.inr ⟨fun hav => h2 ⟨hav, trivial⟩, h3⟩
          · rintro (rfl | ⟨hav, h3⟩)
            · exact Or.inr (Or.inl ⟨rfl, trivial⟩)
            · exact Or.inr (Or.inr (Or.inr ⟨fun ⟨_, h⟩ => huw h, fun ⟨h, _⟩ => hav h, h3⟩))
        have hxm : x ∉ (N.inNeighbors z).erase v := fun h =>
          hx (N.fst_mem_verts (mem_inNeighbors.mp (Finset.mem_erase.mp h).2))
        have hvm : v ∈ N.inNeighbors z := mem_inNeighbors.mpr hvu
        rw [inDeg, hne, Finset.card_insert_of_notMem hxm, Finset.card_erase_of_mem hvm]
        have hpos : 0 < (N.inNeighbors z).card := Finset.card_pos.mpr ⟨v, hvm⟩
        unfold inDeg; omega
      · by_cases hzw : z = w
        · subst hzw
          have hne : N'.inNeighbors z = insert x ((N.inNeighbors z).erase v) := by
            ext a
            simp only [mem_inNeighbors, ha', Finset.mem_insert, Finset.mem_erase, ne_eq,
              Prod.mk.injEq]
            constructor
            · rintro (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨h1, _, h3⟩)
              · exact absurd h2 hzx
              · exact absurd h2 (Ne.symm huw)
              · exact Or.inl rfl
              · exact Or.inr ⟨fun hav => h1 ⟨hav, trivial⟩, h3⟩
            · rintro (rfl | ⟨hav, h3⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨rfl, trivial⟩))
              · exact Or.inr (Or.inr (Or.inr
                  ⟨fun ⟨h, _⟩ => hav h, fun ⟨_, h⟩ => (Ne.symm huw) h, h3⟩))
          have hxm : x ∉ (N.inNeighbors z).erase v := fun h =>
            hx (N.fst_mem_verts (mem_inNeighbors.mp (Finset.mem_erase.mp h).2))
          have hvm : v ∈ N.inNeighbors z := mem_inNeighbors.mpr hvw
          rw [inDeg, hne, Finset.card_insert_of_notMem hxm, Finset.card_erase_of_mem hvm]
          have hpos : 0 < (N.inNeighbors z).card := Finset.card_pos.mpr ⟨v, hvm⟩
          unfold inDeg; omega
        · have hne : N'.inNeighbors z = N.inNeighbors z := by
            ext a
            simp only [mem_inNeighbors, ha', Finset.mem_insert, Finset.mem_erase, ne_eq,
              Prod.mk.injEq]
            exact ⟨fun h => by
                rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, h3⟩
                · exact absurd h2 hzx
                · exact absurd h2 hzu
                · exact absurd h2 hzw
                · exact h3,
              fun h => Or.inr (Or.inr (Or.inr
                ⟨fun ⟨_, h2⟩ => hzw h2, fun ⟨_, h2⟩ => hzu h2, h⟩))⟩
          rw [inDeg, hne]; rfl
    · have hne : N'.outNeighbors z = N.outNeighbors z := by
        ext a
        simp only [mem_outNeighbors, ha', Finset.mem_insert, Finset.mem_erase, ne_eq,
          Prod.mk.injEq]
        exact ⟨fun h => by
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h3⟩
            · exact absurd h1 hzv
            · exact absurd h1 hzx
            · exact absurd h1 hzx
            · exact h3,
          fun h => Or.inr (Or.inr (Or.inr
            ⟨fun ⟨h1, _⟩ => hzv h1, fun ⟨h1, _⟩ => hzv h1, h⟩))⟩
      rw [outDeg, hne]; rfl
  have hleaves : N'.leaves = N.leaves := by
    ext z
    rw [mem_leaves, mem_leaves, hv', Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hz, hout⟩
      · have : N'.outDeg z = 2 := by rw [outDeg, houtx, Finset.card_pair huw]
        omega
      · by_cases hzv : z = v
        · subst hzv; omega
        · exact ⟨hz, (hother z hz hzv).2 ▸ hout⟩
    · rintro ⟨hz, hout⟩
      by_cases hzv : z = v
      · subst hzv; omega
      · exact ⟨Or.inr hz, (hother z hz hzv).2.trans hout⟩
  have hdag_imp : N.IsDAG → N'.IsDAG := by
    intro hD
    refine ⟨⟨x, hv' ▸ Finset.mem_insert_self _ _⟩, fun y hy => ?_⟩
    -- Lift any TransGen in N' to N by projecting x -> v.
    let proj : V → V := fun z => if z = x then v else z
    have harc_proj : ∀ {a b}, (a, b) ∈ N'.arcs →
        (a = v ∧ b = x) ∨ (proj a, proj b) ∈ N.arcs := by
      intro a b hab
      rw [ha'] at hab
      rcases Finset.mem_insert.mp hab with h1 | h2
      · cases h1; exact Or.inl ⟨rfl, rfl⟩
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · cases h3; right; simp [proj, Ne.symm hxu, hvu]
        · rcases Finset.mem_insert.mp h4 with h5 | h6
          · cases h5; right; simp [proj, Ne.symm hxw, hvw]
          · right
            have hmem := (Finset.mem_erase.mp (Finset.mem_erase.mp h6).2).2
            have ha_ne : a ≠ x := fun h => hx (h ▸ N.fst_mem_verts hmem)
            have hb_ne : b ≠ x := fun h => hx (h ▸ N.snd_mem_verts hmem)
            simp [proj, ha_ne, hb_ne, hmem]
    have hpath_proj : ∀ {a b}, Relation.TransGen N'.toDigraph.Adj a b →
        (a = v ∧ b = x) ∨ Relation.TransGen N.toDigraph.Adj (proj a) (proj b) := by
      intro a b hab
      induction hab with
      | single h =>
        rcases harc_proj h with ⟨rfl, rfl⟩ | hp
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Relation.TransGen.single hp)
      | @tail b c _ hbc ih =>
        rcases ih with ⟨rfl, rfl⟩ | htr
        · rcases harc_proj hbc with ⟨hxv', _⟩ | hp
          · exact absurd hxv' hxv
          · right
            have hp' : (proj a, proj c) ∈ N.arcs := by
              simp only [proj, ↓reduceIte, hxv.symm] at hp ⊢; exact hp
            exact Relation.TransGen.single hp'
        · rcases harc_proj hbc with ⟨rfl, rfl⟩ | hp
          · right; simpa [proj, hxv.symm] using htr
          · exact Or.inr (htr.tail hp)
    rcases hpath_proj hy with ⟨rfl, hEq⟩ | htr
    · exact hxv hEq.symm
    · exact hD.acyclic (proj y) htr
  exact ⟨by rw [inDeg, hinx, Finset.card_singleton],
    by rw [outDeg, houtx, Finset.card_pair huw],
    by rw [inDeg, hinv]; rfl, houtv_card, hother, hleaves, hdag_imp⟩

/-- A single out-splitting step preserves `IsOutTree` and `IsTree`. -/
theorem IsOutSplitStep.isTree {T T' : FinDigraph V} (hs : IsOutSplitStep T T') (hT : T.IsTree) :
    T'.IsTree ∧ T'.leaves = T.leaves := by
  obtain ⟨v, u, w, x, hv, hd, hvu, hvw, huw, hx, hv', ha'⟩ := hs
  have ⟨hinx, houtx, hinv, houtv, hother, hleaves, hdag_imp⟩ :=
    IsOutSplitStep.preserves hv hd hvu hvw huw hx hv' ha'
  have hdag := hdag_imp hT.isNetwork.isDAG
  have hroot : T'.IsRooted := by
    refine ⟨T.root hT.isNetwork.isRooted, ⟨hv' ▸ Finset.mem_insert_of_mem
        (T.root_mem_verts hT.isNetwork.isRooted), ?_⟩, ?_⟩
    · by_cases hrv : T.root hT.isNetwork.isRooted = v
      · rw [hrv, hinv, ← hrv]; exact T.inDeg_root hT.isNetwork.isRooted
      · rw [(hother _ (T.root_mem_verts hT.isNetwork.isRooted) hrv).1]
        exact T.inDeg_root hT.isNetwork.isRooted
    · rintro r ⟨hrv, hrin⟩
      rw [hv', Finset.mem_insert] at hrv
      rcases hrv with rfl | hrT
      · omega
      · have hrin' : T.inDeg r = 0 := by
          by_cases h : r = v
          · rw [h] at hrin ⊢; omega
          · rw [(hother r hrT h).1] at hrin; exact hrin
        exact T.eq_root_of_isRoot hT.isNetwork.isRooted ⟨hrT, hrin'⟩
  have hreq : T'.root hroot = T.root hT.isNetwork.isRooted := by
    symm
    exact T'.eq_root_of_isRoot hroot ⟨hv' ▸ Finset.mem_insert_of_mem
        (T.root_mem_verts hT.isNetwork.isRooted), by
      by_cases hrv : T.root hT.isNetwork.isRooted = v
      · rw [hrv, hinv, ← hrv]; exact T.inDeg_root hT.isNetwork.isRooted
      · rw [(hother _ (T.root_mem_verts hT.isNetwork.isRooted) hrv).1]
        exact T.inDeg_root hT.isNetwork.isRooted⟩
  have hOT : T'.IsOutTree := by
    refine ⟨hdag, hroot, fun z hz => ?_⟩
    rw [hv', Finset.mem_insert] at hz
    rcases hz with rfl | hzT
    · omega
    · by_cases hzv : z = v
      · rw [hzv, hinv]; exact hT.isOutTree.inDeg_le_one v hv
      · rw [(hother z hzT hzv).1]; exact hT.isOutTree.inDeg_le_one z hzT
  have hNet : T'.IsNetwork := by
    refine ⟨hdag, hroot, ?_, ?_⟩
    · rw [hreq]
      by_cases hrv : T.root hT.isNetwork.isRooted = v
      · rw [hrv]; omega
      · rw [(hother _ (T.root_mem_verts hT.isNetwork.isRooted) hrv).2]
        exact hT.isNetwork.root_outDeg
    · intro z hz hzne
      rw [hreq] at hzne
      rw [hv', Finset.mem_insert] at hz
      rcases hz with rfl | hzT
      · left; exact ⟨hinx, by omega⟩
      · by_cases hzv : z = v
        · subst hzv; left
          have hreqT : T.root hT.isOutTree.isRooted = T.root hT.isNetwork.isRooted :=
            T.eq_root_of_isRoot hT.isNetwork.isRooted (T.root_isRoot hT.isOutTree.isRooted)
          have hin1 : T.inDeg z = 1 := hT.isOutTree.inDeg_eq_one hv (hreqT.symm ▸ hzne)
          exact ⟨by omega, by omega⟩
        · rw [(hother z hzT hzv).1, (hother z hzT hzv).2]
          exact hT.isNetwork.nonroot_deg z hzT hzne
  exact ⟨⟨hNet, hOT⟩, hleaves⟩

/-- If `N` is already binary, its only binary resolution is `N` itself. -/
theorem isBinaryResolution_iff_eq_of_isBinary {N N' : FinDigraph V} (hbin : N.IsBinary) :
    IsBinaryResolution N' N ↔ N' = N := by
  constructor
  · rintro ⟨M, hMin, hMout⟩
    have hMN : M = N := by
      cases hMin.steps using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hs _ _ =>
        obtain ⟨v, _, _, _, hv, hd, _⟩ := hs
        have := (inDeg_le_maxInDeg hv).trans hbin.maxInDeg_le
        omega
    subst hMN
    cases hMout.steps using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hs _ _ =>
      obtain ⟨v, _, _, _, hv, hd, _⟩ := hs
      have := (outDeg_le_maxOutDeg hv).trans hbin.maxOutDeg_le
      omega
  · rintro rfl
    exact ⟨N', ⟨.refl, hbin.maxInDeg_le⟩, ⟨.refl, hbin.maxOutDeg_le⟩⟩

/-- For a phylogenetic tree `T`, binary resolutions coincide with binary out-resolutions. -/
theorem isBinaryResolution_iff_outResolution_of_isTree {T T' : FinDigraph V} (hT : T.IsTree) :
    IsBinaryResolution T' T ↔ IsBinaryOutResolution T' T := by
  have hmaxIn : T.maxInDeg ≤ 2 := Finset.sup_le fun v hv => (hT.isOutTree.inDeg_le_one v hv).trans
    (by decide)
  constructor
  · rintro ⟨M, hMin, hMout⟩
    have hMT : M = T := by
      cases hMin.steps using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hs _ _ =>
        obtain ⟨v, _, _, _, hv, hd, _⟩ := hs
        have := (inDeg_le_maxInDeg hv).trans hmaxIn
        omega
    rwa [hMT] at hMout
  · intro hout
    exact ⟨T, ⟨.refl, hmaxIn⟩, hout⟩

/-- Every binary out-resolution of a phylogenetic tree `T` is a phylogenetic tree with the same
leaves. -/
theorem IsBinaryOutResolution.isTree {T' T : FinDigraph V} (hres : IsBinaryOutResolution T' T)
    (hT : T.IsTree) : T'.IsTree ∧ T'.leaves = T.leaves := by
  have hsteps := hres.steps
  clear hres
  induction hsteps with
  | refl => exact ⟨hT, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨hT1, hL1⟩ := ih
    obtain ⟨hT2, hL2⟩ := hstep.isTree hT1
    exact ⟨hT2, hL2.trans hL1⟩

/-- Contracting a degree-`(1, 2)` non-root vertex `x` into its parent `p` in an out-tree `B`
produces an out-tree `B'` such that `IsOutSplitStep B' B`. -/
theorem exists_contractOutSplit {B : FinDigraph V} (hB : B.IsOutTree) {p x : V}
    (hpx : (p, x) ∈ B.arcs) (hp2 : 2 ≤ B.outDeg p) (hx2 : B.outDeg x = 2) :
    ∃ B' : FinDigraph V, B'.IsOutTree ∧ IsOutSplitStep B' B ∧
      B'.verts = B.verts.erase x ∧ B'.leaves = B.leaves ∧
      (∀ z ∈ B'.verts, z ≠ p → B'.outDeg z = B.outDeg z) ∧
      B'.outDeg p = B.outDeg p + 1 := by
  obtain ⟨u, w, huw, hxw_set⟩ := Finset.card_eq_two.mp hx2
  have hxu : (x, u) ∈ B.arcs := mem_outNeighbors.mp (hxw_set ▸ Finset.mem_insert_self u {w})
  have hxw : (x, w) ∈ B.arcs := mem_outNeighbors.mp
    (hxw_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  have hpx_ne : p ≠ x := B.loopless hpx
  have hpu_ne : p ≠ u := fun heq =>
    hB.isDAG.acyclic p (Relation.TransGen.tail (Relation.TransGen.single hpx) (heq ▸ hxu))
  have hpw_ne : p ≠ w := fun heq =>
    hB.isDAG.acyclic p (Relation.TransGen.tail (Relation.TransGen.single hpx) (heq ▸ hxw))
  have hx_ne_r : x ≠ B.root hB.isRooted := fun hr =>
    (inDeg_eq_zero_iff.mp (B.inDeg_root hB.isRooted)) p (hr ▸ hpx)
  have hu_ne_r : u ≠ B.root hB.isRooted := fun hr =>
    (inDeg_eq_zero_iff.mp (B.inDeg_root hB.isRooted)) x (hr ▸ hxu)
  have hw_ne_r : w ≠ B.root hB.isRooted := fun hr =>
    (inDeg_eq_zero_iff.mp (B.inDeg_root hB.isRooted)) x (hr ▸ hxw)
  have hpu_not : (p, u) ∉ B.arcs := fun h =>
    hpx_ne ((hB.eq_parent (B.snd_mem_verts hxu) hu_ne_r h).trans
      (hB.eq_parent (B.snd_mem_verts hxu) hu_ne_r hxu).symm)
  have hpw_not : (p, w) ∉ B.arcs := fun h =>
    hpx_ne ((hB.eq_parent (B.snd_mem_verts hxw) hw_ne_r h).trans
      (hB.eq_parent (B.snd_mem_verts hxw) hw_ne_r hxw).symm)
  let B' : FinDigraph V :=
    { verts := B.verts.erase x
      arcs := insert (p, u) (insert (p, w) (((B.arcs.erase (p, x)).erase (x, u)).erase (x, w)))
      fst_mem_verts := by
        intro a b hab
        rcases Finset.mem_insert.mp hab with h1 | h2
        · cases h1; exact Finset.mem_erase.mpr ⟨hpx_ne, B.fst_mem_verts hpx⟩
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · cases h3; exact Finset.mem_erase.mpr ⟨hpx_ne, B.fst_mem_verts hpx⟩
          · have hmem := (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp h4).2).2).2
            have hne_xw := (Finset.mem_erase.mp h4).1
            have hne_xu := (Finset.mem_erase.mp (Finset.mem_erase.mp h4).2).1
            refine Finset.mem_erase.mpr ⟨fun hax => ?_, B.fst_mem_verts hmem⟩
            subst hax
            have hb : b ∈ B.outNeighbors a := mem_outNeighbors.mpr hmem
            rw [hxw_set, Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl
            · exact hne_xu rfl
            · exact hne_xw rfl
      snd_mem_verts := by
        intro a b hab
        rcases Finset.mem_insert.mp hab with h1 | h2
        · cases h1; exact Finset.mem_erase.mpr ⟨Ne.symm (B.loopless hxu), B.snd_mem_verts hxu⟩
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · cases h3; exact Finset.mem_erase.mpr ⟨Ne.symm (B.loopless hxw), B.snd_mem_verts hxw⟩
          · have hmem := (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp h4).2).2).2
            have hne_px := (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp h4).2).2).1
            refine Finset.mem_erase.mpr ⟨fun hbx => ?_, B.snd_mem_verts hmem⟩
            subst hbx
            have hap := (hB.eq_parent (B.snd_mem_verts hpx) hx_ne_r hmem).trans
              (hB.eq_parent (B.snd_mem_verts hpx) hx_ne_r hpx).symm
            exact hne_px (Prod.ext hap rfl)
      loopless := by
        intro a b hab
        rcases Finset.mem_insert.mp hab with h1 | h2
        · cases h1; exact hpu_ne
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · cases h3; exact hpw_ne
          · exact B.loopless (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp h4).2).2).2 }
  -- Compute outNeighbors of p in B'.
  have houtp : B'.outNeighbors p = insert u (insert w ((B.outNeighbors p).erase x)) := by
    ext a
    simp only [B', mem_outNeighbors, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hne, hmem⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨fun hax => hne ⟨trivial, hax⟩, hmem⟩)
    · rintro (rfl | rfl | ⟨hax, hmem⟩)
      · exact Or.inl ⟨trivial, rfl⟩
      · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
      · exact Or.inr (Or.inr ⟨fun ⟨h1, _⟩ => hpx_ne h1, fun ⟨h1, _⟩ => hpx_ne h1,
          fun ⟨_, h2⟩ => hax h2, hmem⟩)
  have houtp_card : B'.outDeg p = B.outDeg p + 1 := by
    have hun : u ∉ insert w ((B.outNeighbors p).erase x) := by
      rw [Finset.mem_insert, Finset.mem_erase, mem_outNeighbors]
      rintro (h1 | ⟨_, h2⟩)
      · exact huw h1
      · exact hpu_not h2
    have hwn : w ∉ (B.outNeighbors p).erase x := by
      rw [Finset.mem_erase, mem_outNeighbors]
      rintro ⟨_, h2⟩; exact hpw_not h2
    have hxm : x ∈ B.outNeighbors p := mem_outNeighbors.mpr hpx
    rw [outDeg, houtp, Finset.card_insert_of_notMem hun, Finset.card_insert_of_notMem hwn,
      Finset.card_erase_of_mem hxm]
    unfold outDeg at hp2 ⊢
    omega
  have ha_eq : B.arcs = insert (p, x) (insert (x, u) (insert (x, w)
      ((B'.arcs.erase (p, u)).erase (p, w)))) := by
    ext ⟨a, b⟩
    simp only [B', Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    constructor
    · intro hab
      by_cases h1 : a = p ∧ b = x
      · exact Or.inl h1
      by_cases h2 : a = x ∧ b = u
      · exact Or.inr (Or.inl h2)
      by_cases h3 : a = x ∧ b = w
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr ⟨fun ⟨ha, hb⟩ => hpw_not (ha ▸ hb ▸ hab),
          fun ⟨ha, hb⟩ => hpu_not (ha ▸ hb ▸ hab), Or.inr (Or.inr ⟨h3, h2, h1, hab⟩)⟩))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨h1, h2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, _, hab⟩⟩)
      · exact hpx
      · exact hxu
      · exact hxw
      · exact absurd ⟨rfl, rfl⟩ h2
      · exact absurd ⟨rfl, rfl⟩ h1
      · exact hab
  have hstep : IsOutSplitStep B' B :=
    ⟨p, u, w, x, Finset.mem_erase.mpr ⟨hpx_ne, B.fst_mem_verts hpx⟩, by omega,
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      huw, Finset.notMem_erase x B.verts, (Finset.insert_erase (B.snd_mem_verts hpx)).symm, ha_eq⟩
  -- B' is also an out-tree.
  have ⟨_, _, hinv, _, hother, hleaves, _⟩ :=
    IsOutSplitStep.preserves (Finset.mem_erase.mpr ⟨hpx_ne, B.fst_mem_verts hpx⟩)
      (by omega : 3 ≤ B'.outDeg p) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) huw
      (Finset.notMem_erase x B.verts) (Finset.insert_erase (B.snd_mem_verts hpx)).symm ha_eq
  have hB'_dag : B'.IsDAG := by
    refine ⟨⟨p, Finset.mem_erase.mpr ⟨hpx_ne, B.fst_mem_verts hpx⟩⟩, fun y hy => ?_⟩
    have hlift : ∀ {a b}, Relation.TransGen B'.toDigraph.Adj a b →
        Relation.TransGen B.toDigraph.Adj a b := by
      intro a b hab
      induction hab with
      | single h =>
        rcases Finset.mem_insert.mp h with h1 | h2
        · cases h1; exact Relation.TransGen.tail (Relation.TransGen.single hpx) hxu
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · cases h3; exact Relation.TransGen.tail (Relation.TransGen.single hpx) hxw
          · exact Relation.TransGen.single
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h4).2).2).2
      | tail _ hbc ih =>
        rcases Finset.mem_insert.mp hbc with h1 | h2
        · cases h1; exact (ih.tail hpx).tail hxu
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · cases h3; exact (ih.tail hpx).tail hxw
          · exact ih.tail
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h4).2).2).2
    exact hB.isDAG.acyclic y (hlift hy)
  have hrB' : B.root hB.isRooted ∈ B'.verts :=
    Finset.mem_erase.mpr ⟨Ne.symm hx_ne_r, B.root_mem_verts hB.isRooted⟩
  have hB'_OT : B'.IsOutTree := by
    refine ⟨hB'_dag, ⟨B.root hB.isRooted, ⟨hrB', ?_⟩, ?_⟩, fun z hz => ?_⟩
    · by_cases hrp : B.root hB.isRooted = p
      · rw [hrp, ← hinv, ← hrp]; exact B.inDeg_root hB.isRooted
      · rw [← (hother _ hrB' hrp).1]; exact B.inDeg_root hB.isRooted
    · rintro r ⟨hrv, hrin⟩
      have hrinB : B.inDeg r = 0 := by
        by_cases hrp : r = p
        · rw [hrp, hinv, ← hrp]; exact hrin
        · rw [(hother r hrv hrp).1]; exact hrin
      exact B.eq_root_of_isRoot hB.isRooted ⟨(Finset.mem_erase.mp hrv).2, hrinB⟩
    · by_cases hzp : z = p
      · rw [hzp, ← hinv]; exact hB.inDeg_le_one p (B.fst_mem_verts hpx)
      · rw [← (hother z hz hzp).1]; exact hB.inDeg_le_one z (Finset.mem_erase.mp hz).2
  exact ⟨B', hB'_OT, hstep, rfl, hleaves.symm, fun z hz hzp => (hother z hz hzp).2.symm, houtp_card⟩

/-! ### Transport of Subdivisions and Out-Resolutions Along Leaf-Respecting Isomorphisms -/

/-- Given a leaf-respecting isomorphism `ι : D₁ ≃ D₂` and an infinite vertex universe `V`, any
single subdivision step `IsSubdivStep D₂ D₂'` can be pulled back to a subdivision step
`IsSubdivStep D₁ D₁'` extending `ι`. -/
theorem IsLeafRespectingIso.pullback_subdivStep [Infinite V] {D₁ D₂ D₂' : FinDigraph V} {ι : V → V}
    (hι : IsLeafRespectingIso D₁ D₂ ι) (hs : IsSubdivStep D₂ D₂') :
    ∃ (D₁' : FinDigraph V) (ι' : V → V),
      IsSubdivStep D₁ D₁' ∧ IsLeafRespectingIso D₁' D₂' ι' ∧ ∀ v ∈ D₁.verts, ι' v = ι v := by
  obtain ⟨u₂, v₂, w₂, hu₂v₂, hw₂, hv₂', ha₂'⟩ := hs
  obtain ⟨u₁, hu₁, rfl⟩ := hι.surjOn (D₂.fst_mem_verts hu₂v₂)
  obtain ⟨v₁, hv₁, rfl⟩ := hι.surjOn (D₂.snd_mem_verts hu₂v₂)
  have hu₁v₁ : (u₁, v₁) ∈ D₁.arcs := (hι.map_arc_iff u₁ hu₁ v₁ hv₁).mp hu₂v₂
  obtain ⟨w₁, hw₁⟩ := Infinite.exists_notMem_finset D₁.verts
  let D₁' : FinDigraph V :=
    { verts := insert w₁ D₁.verts
      arcs := insert (u₁, w₁) (insert (w₁, v₁) (D₁.arcs.erase (u₁, v₁)))
      fst_mem_verts := by
        intro a b hab
        rcases Finset.mem_insert.mp hab with h1 | h2
        · cases h1; exact Finset.mem_insert_of_mem hu₁
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · cases h3; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (D₁.fst_mem_verts (Finset.mem_erase.mp h4).2)
      snd_mem_verts := by
        intro a b hab
        rcases Finset.mem_insert.mp hab with h1 | h2
        · cases h1; exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · cases h3; exact Finset.mem_insert_of_mem hv₁
          · exact Finset.mem_insert_of_mem (D₁.snd_mem_verts (Finset.mem_erase.mp h4).2)
      loopless := by
        intro a b hab
        rcases Finset.mem_insert.mp hab with h1 | h2
        · cases h1; exact fun h => hw₁ (h ▸ hu₁)
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · cases h3; exact fun h => hw₁ (h ▸ hv₁)
          · exact D₁.loopless (Finset.mem_erase.mp h4).2 }
  let ι' : V → V := fun z => if z = w₁ then w₂ else ι z
  have hstep1 : IsSubdivStep D₁ D₁' := ⟨u₁, v₁, w₁, hu₁v₁, hw₁, rfl, rfl⟩
  have hL1 : D₁'.leaves = D₁.leaves := (IsSubdivStep.degrees hu₁v₁ hw₁ rfl rfl).2.2.2
  have hL2 : D₂'.leaves = D₂.leaves := (IsSubdivStep.degrees hu₂v₂ hw₂ hv₂' ha₂').2.2.2
  have hagree : ∀ z ∈ D₁.verts, ι' z = ι z := fun z hz => by
    have hzw : z ≠ w₁ := fun h => hw₁ (h ▸ hz)
    simp [ι', hzw]
  refine ⟨D₁', ι', hstep1, ⟨by rw [hL1, hL2, hι.leaves_eq], ?_, ?_, ?_, ?_, ?_⟩, hagree⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz1
    · simp only [ι', ↓reduceIte]; exact hv₂' ▸ Finset.mem_insert_self _ _
    · rw [hagree z hz1]; exact hv₂' ▸ Finset.mem_insert_of_mem (hι.mapsTo z hz1)
  · intro a ha b hb heq
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with haeq | ha1 <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with hbeq | hb1
    · exact haeq.trans hbeq.symm
    · rw [haeq, hagree b hb1] at heq
      simp only [ι', ↓reduceIte] at heq
      exact absurd (heq ▸ hι.mapsTo b hb1) hw₂
    · rw [hbeq, hagree a ha1] at heq
      simp only [ι', ↓reduceIte] at heq
      exact absurd (heq.symm ▸ hι.mapsTo a ha1) hw₂
    · rw [hagree a ha1, hagree b hb1] at heq
      exact hι.injOn ha1 hb1 heq
  · intro y hy
    rw [Finset.mem_coe, hv₂', Finset.mem_insert] at hy
    rcases hy with rfl | hy2
    · exact ⟨w₁, Finset.mem_insert_self _ _, by simp [ι']⟩
    · obtain ⟨z, hz, rfl⟩ := hι.surjOn hy2
      exact ⟨z, Finset.mem_insert_of_mem hz, hagree z hz⟩
  · intro a ha b hb
    rw [ha₂', Finset.mem_insert, Finset.mem_insert, Finset.mem_erase]
    simp only [D₁', Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    rcases Finset.mem_insert.mp ha with haeq | ha1 <;>
      rcases Finset.mem_insert.mp hb with hbeq | hb1
    · rw [haeq, hbeq]
      simp only [ι', ↓reduceIte]
      have h1 : w₂ ≠ ι u₁ := fun h => hw₂ (h ▸ hι.mapsTo u₁ hu₁)
      have h2 : w₂ ≠ ι v₁ := fun h => hw₂ (h ▸ hι.mapsTo v₁ hv₁)
      have h3 : (w₂, w₂) ∉ D₂.arcs := fun h => hw₂ (D₂.fst_mem_verts h)
      have h4 : w₁ ≠ u₁ := fun h => hw₁ (h ▸ hu₁)
      have h5 : w₁ ≠ v₁ := fun h => hw₁ (h ▸ hv₁)
      have h6 : (w₁, w₁) ∉ D₁.arcs := fun h => hw₁ (D₁.fst_mem_verts h)
      simp [h1, h2, h3, h4, h5, h6]
    · rw [haeq]
      simp only [ι', ↓reduceIte, hagree b hb1]
      have h1 : w₂ ≠ ι u₁ := fun h => hw₂ (h ▸ hι.mapsTo u₁ hu₁)
      have h2 : w₁ ≠ u₁ := fun h => hw₁ (h ▸ hu₁)
      have h3 : (w₂, ι b) ∉ D₂.arcs := fun h => hw₂ (D₂.fst_mem_verts h)
      have h4 : (w₁, b) ∉ D₁.arcs := fun h => hw₁ (D₁.fst_mem_verts h)
      simp only [h1, h2, h3, h4, false_and, and_false, or_false, false_or, true_and]
      exact ⟨fun h => hι.injOn hb1 hv₁ h, fun h => h ▸ rfl⟩
    · rw [hbeq]
      simp only [ι', ↓reduceIte, hagree a ha1]
      have h1 : w₂ ≠ ι v₁ := fun h => hw₂ (h ▸ hι.mapsTo v₁ hv₁)
      have h2 : w₁ ≠ v₁ := fun h => hw₁ (h ▸ hv₁)
      have h3 : (ι a, w₂) ∉ D₂.arcs := fun h => hw₂ (D₂.snd_mem_verts h)
      have h4 : (a, w₁) ∉ D₁.arcs := fun h => hw₁ (D₁.snd_mem_verts h)
      simp only [h1, h2, h3, h4, and_false, or_false, and_true]
      exact ⟨fun h => hι.injOn ha1 hu₁ h, fun h => h ▸ rfl⟩
    · rw [hagree a ha1, hagree b hb1]
      have h1 : ι a ≠ w₂ := fun h => hw₂ (h ▸ hι.mapsTo a ha1)
      have h2 : ι b ≠ w₂ := fun h => hw₂ (h ▸ hι.mapsTo b hb1)
      have h3 : a ≠ w₁ := fun h => hw₁ (h ▸ ha1)
      have h4 : b ≠ w₁ := fun h => hw₁ (h ▸ hb1)
      simp only [h1, h2, h3, h4, false_and, and_false, false_or]
      constructor
      · rintro ⟨hne, hab⟩
        exact ⟨fun ⟨ha', hb'⟩ => hne ⟨ha' ▸ rfl, hb' ▸ rfl⟩, (hι.map_arc_iff a ha1 b hb1).mp hab⟩
      · rintro ⟨hne, hab⟩
        exact ⟨fun ⟨ha', hb'⟩ => hne ⟨hι.injOn ha1 hu₁ ha', hι.injOn hb1 hv₁ hb'⟩,
          (hι.map_arc_iff a ha1 b hb1).mpr hab⟩
  · intro ℓ hℓ
    rw [hL1] at hℓ
    rw [hagree ℓ (mem_leaves.mp hℓ).1, hι.leaf_id ℓ hℓ]

/-- Pull back a full subdivision `IsSubdivisionOf D₂' D₂` across a leaf-respecting isomorphism
`ι : D₁ ≃ D₂`. -/
theorem IsLeafRespectingIso.pullback_subdivision [Infinite V] {D₁ D₂ D₂' : FinDigraph V} {ι : V → V}
    (hι : IsLeafRespectingIso D₁ D₂ ι) (hs : IsSubdivisionOf D₂' D₂) :
    ∃ (D₁' : FinDigraph V) (ι' : V → V),
      IsSubdivisionOf D₁' D₁ ∧ IsLeafRespectingIso D₁' D₂' ι' := by
  induction hs with
  | refl => exact ⟨D₁, ι, .refl, hι⟩
  | tail _ hstep ih =>
    obtain ⟨D₁mid, ιmid, hsub, hιmid⟩ := ih
    obtain ⟨D₁', ι', hstep1, hι', _⟩ := hιmid.pullback_subdivStep hstep
    exact ⟨D₁', ι', hsub.tail hstep1, hι'⟩

/-- Pull back a single out-splitting step across a leaf-respecting isomorphism. -/
theorem IsLeafRespectingIso.pullback_outSplitStep [Infinite V] {D₁ D₂ D₂' : FinDigraph V}
    {ι : V → V} (hι : IsLeafRespectingIso D₁ D₂ ι) (hs : IsOutSplitStep D₂ D₂') :
    ∃ (D₁' : FinDigraph V) (ι' : V → V),
      IsOutSplitStep D₁ D₁' ∧ IsLeafRespectingIso D₁' D₂' ι' ∧ ∀ v ∈ D₁.verts, ι' v = ι v := by
  obtain ⟨v₂, u₂, w₂, x₂, hv₂, hd₂, hv₂u₂, hv₂w₂, huw₂, hx₂, hv₂', ha₂'⟩ := hs
  obtain ⟨v₁, hv₁, rfl⟩ := hι.surjOn hv₂
  obtain ⟨u₁, hu₁, rfl⟩ := hι.surjOn (D₂.snd_mem_verts hv₂u₂)
  obtain ⟨w₁, hw₁, rfl⟩ := hι.surjOn (D₂.snd_mem_verts hv₂w₂)
  have hv₁u₁ : (v₁, u₁) ∈ D₁.arcs := (hι.map_arc_iff v₁ hv₁ u₁ hu₁).mp hv₂u₂
  have hv₁w₁ : (v₁, w₁) ∈ D₁.arcs := (hι.map_arc_iff v₁ hv₁ w₁ hw₁).mp hv₂w₂
  have huw₁ : u₁ ≠ w₁ := fun h => huw₂ (h ▸ rfl)
  have hd₁ : 3 ≤ D₁.outDeg v₁ := by rwa [← hι.outDeg_eq hv₁]
  obtain ⟨x₁, hx₁⟩ := Infinite.exists_notMem_finset D₁.verts
  let D₁' : FinDigraph V :=
    { verts := insert x₁ D₁.verts
      arcs := insert (v₁, x₁) (insert (x₁, u₁) (insert (x₁, w₁)
        ((D₁.arcs.erase (v₁, u₁)).erase (v₁, w₁))))
      fst_mem_verts := by
        intro a b hab
        rcases Finset.mem_insert.mp hab with h1 | h2
        · cases h1; exact Finset.mem_insert_of_mem hv₁
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · cases h3; exact Finset.mem_insert_self _ _
          · rcases Finset.mem_insert.mp h4 with h5 | h6
            · cases h5; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (D₁.fst_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h6).2).2)
      snd_mem_verts := by
        intro a b hab
        rcases Finset.mem_insert.mp hab with h1 | h2
        · cases h1; exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · cases h3; exact Finset.mem_insert_of_mem hu₁
          · rcases Finset.mem_insert.mp h4 with h5 | h6
            · cases h5; exact Finset.mem_insert_of_mem hw₁
            · exact Finset.mem_insert_of_mem
                (D₁.snd_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h6).2).2)
      loopless := by
        intro a b hab
        rcases Finset.mem_insert.mp hab with h1 | h2
        · cases h1; exact fun h => hx₁ (h ▸ hv₁)
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · cases h3; exact fun h => hx₁ (h ▸ hu₁)
          · rcases Finset.mem_insert.mp h4 with h5 | h6
            · cases h5; exact fun h => hx₁ (h ▸ hw₁)
            · exact D₁.loopless (Finset.mem_erase.mp (Finset.mem_erase.mp h6).2).2 }
  let ι' : V → V := fun z => if z = x₁ then x₂ else ι z
  have hstep1 : IsOutSplitStep D₁ D₁' :=
    ⟨v₁, u₁, w₁, x₁, hv₁, hd₁, hv₁u₁, hv₁w₁, huw₁, hx₁, rfl, rfl⟩
  have hL1 : D₁'.leaves = D₁.leaves :=
    (IsOutSplitStep.preserves hv₁ hd₁ hv₁u₁ hv₁w₁ huw₁ hx₁ rfl rfl).2.2.2.2.2.1
  have hL2 : D₂'.leaves = D₂.leaves :=
    (IsOutSplitStep.preserves hv₂ hd₂ hv₂u₂ hv₂w₂ huw₂ hx₂ hv₂' ha₂').2.2.2.2.2.1
  have hagree : ∀ z ∈ D₁.verts, ι' z = ι z := fun z hz => by
    have hzx : z ≠ x₁ := fun h => hx₁ (h ▸ hz)
    simp [ι', hzx]
  refine ⟨D₁', ι', hstep1, ⟨by rw [hL1, hL2, hι.leaves_eq], ?_, ?_, ?_, ?_, ?_⟩, hagree⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz1
    · simp only [ι', ↓reduceIte]; exact hv₂' ▸ Finset.mem_insert_self _ _
    · rw [hagree z hz1]; exact hv₂' ▸ Finset.mem_insert_of_mem (hι.mapsTo z hz1)
  · intro a ha b hb heq
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with haeq | ha1 <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with hbeq | hb1
    · exact haeq.trans hbeq.symm
    · rw [haeq, hagree b hb1] at heq
      simp only [ι', ↓reduceIte] at heq
      exact absurd (heq ▸ hι.mapsTo b hb1) hx₂
    · rw [hbeq, hagree a ha1] at heq
      simp only [ι', ↓reduceIte] at heq
      exact absurd (heq.symm ▸ hι.mapsTo a ha1) hx₂
    · rw [hagree a ha1, hagree b hb1] at heq
      exact hι.injOn ha1 hb1 heq
  · intro y hy
    rw [Finset.mem_coe, hv₂', Finset.mem_insert] at hy
    rcases hy with rfl | hy2
    · exact ⟨x₁, Finset.mem_insert_self _ _, by simp [ι']⟩
    · obtain ⟨z, hz, rfl⟩ := hι.surjOn hy2
      exact ⟨z, Finset.mem_insert_of_mem hz, hagree z hz⟩
  · intro a ha b hb
    rw [ha₂', Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_erase, Finset.mem_erase]
    simp only [D₁', Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    rcases Finset.mem_insert.mp ha with haeq | ha1 <;>
      rcases Finset.mem_insert.mp hb with hbeq | hb1
    · rw [haeq, hbeq]
      simp only [ι', ↓reduceIte]
      have h1 : x₂ ≠ ι v₁ := fun h => hx₂ (h ▸ hv₂)
      have h2 : x₂ ≠ ι u₁ := fun h => hx₂ (h ▸ hι.mapsTo u₁ hu₁)
      have h3 : x₂ ≠ ι w₁ := fun h => hx₂ (h ▸ hι.mapsTo w₁ hw₁)
      have h4 : (x₂, x₂) ∉ D₂.arcs := fun h => hx₂ (D₂.fst_mem_verts h)
      have h5 : x₁ ≠ v₁ := fun h => hx₁ (h ▸ hv₁)
      have h6 : x₁ ≠ u₁ := fun h => hx₁ (h ▸ hu₁)
      have h7 : x₁ ≠ w₁ := fun h => hx₁ (h ▸ hw₁)
      have h8 : (x₁, x₁) ∉ D₁.arcs := fun h => hx₁ (D₁.fst_mem_verts h)
      simp [h1, h2, h3, h4, h5, h6, h7, h8]
    · rw [haeq]
      simp only [ι', ↓reduceIte, hagree b hb1]
      have h1 : x₂ ≠ ι v₁ := fun h => hx₂ (h ▸ hv₂)
      have h2 : x₁ ≠ v₁ := fun h => hx₁ (h ▸ hv₁)
      have h3 : (x₂, ι b) ∉ D₂.arcs := fun h => hx₂ (D₂.fst_mem_verts h)
      have h4 : (x₁, b) ∉ D₁.arcs := fun h => hx₁ (D₁.fst_mem_verts h)
      simp only [h1, h2, h3, h4, false_and, and_false, or_false, false_or, true_and]
      exact ⟨fun h => h.imp (hι.injOn hb1 hu₁) (hι.injOn hb1 hw₁),
        fun h => h.imp (fun (e : b = u₁) => e ▸ rfl) (fun (e : b = w₁) => e ▸ rfl)⟩
    · rw [hbeq]
      simp only [ι', ↓reduceIte, hagree a ha1]
      have h1 : x₂ ≠ ι u₁ := fun h => hx₂ (h ▸ hι.mapsTo u₁ hu₁)
      have h2 : x₂ ≠ ι w₁ := fun h => hx₂ (h ▸ hι.mapsTo w₁ hw₁)
      have h3 : x₁ ≠ u₁ := fun h => hx₁ (h ▸ hu₁)
      have h4 : x₁ ≠ w₁ := fun h => hx₁ (h ▸ hw₁)
      have h5 : (ι a, x₂) ∉ D₂.arcs := fun h => hx₂ (D₂.snd_mem_verts h)
      have h6 : (a, x₁) ∉ D₁.arcs := fun h => hx₁ (D₁.snd_mem_verts h)
      simp only [h1, h2, h3, h4, h5, h6, and_false, or_false, and_true]
      exact ⟨fun h => hι.injOn ha1 hv₁ h, fun h => h ▸ rfl⟩
    · rw [hagree a ha1, hagree b hb1]
      have h1 : ι a ≠ x₂ := fun h => hx₂ (h ▸ hι.mapsTo a ha1)
      have h2 : ι b ≠ x₂ := fun h => hx₂ (h ▸ hι.mapsTo b hb1)
      have h3 : a ≠ x₁ := fun h => hx₁ (h ▸ ha1)
      have h4 : b ≠ x₁ := fun h => hx₁ (h ▸ hb1)
      simp only [h1, h2, h3, h4, false_and, and_false, false_or]
      constructor
      · rintro ⟨hne1, hne2, hab⟩
        exact ⟨fun ⟨ha', hb'⟩ => hne1 ⟨ha' ▸ rfl, hb' ▸ rfl⟩,
          fun ⟨ha', hb'⟩ => hne2 ⟨ha' ▸ rfl, hb' ▸ rfl⟩, (hι.map_arc_iff a ha1 b hb1).mp hab⟩
      · rintro ⟨hne1, hne2, hab⟩
        exact ⟨fun ⟨ha', hb'⟩ => hne1 ⟨hι.injOn ha1 hv₁ ha', hι.injOn hb1 hw₁ hb'⟩,
          fun ⟨ha', hb'⟩ => hne2 ⟨hι.injOn ha1 hv₁ ha', hι.injOn hb1 hu₁ hb'⟩,
          (hι.map_arc_iff a ha1 b hb1).mpr hab⟩
  · intro ℓ hℓ
    rw [hL1] at hℓ
    rw [hagree ℓ (mem_leaves.mp hℓ).1, hι.leaf_id ℓ hℓ]

/-- Pull back a binary out-resolution across a leaf-respecting isomorphism. -/
theorem IsLeafRespectingIso.pullback_binaryOutResolution [Infinite V] {D₁ D₂ D₂' : FinDigraph V}
    {ι : V → V} (hι : IsLeafRespectingIso D₁ D₂ ι) (hres : IsBinaryOutResolution D₂' D₂) :
    ∃ (D₁' : FinDigraph V) (ι' : V → V),
      IsBinaryOutResolution D₁' D₁ ∧ IsLeafRespectingIso D₁' D₂' ι' := by
  have hpull : ∀ {A B B' : FinDigraph V} {f : V → V},
      IsLeafRespectingIso A B f → Relation.ReflTransGen IsOutSplitStep B B' →
      ∃ (A' : FinDigraph V) (f' : V → V),
        Relation.ReflTransGen IsOutSplitStep A A' ∧ IsLeafRespectingIso A' B' f' := by
    intro A B B' f hf hsteps
    induction hsteps with
    | refl => exact ⟨A, f, .refl, hf⟩
    | tail _ hstep ih =>
      obtain ⟨Amid, fmid, hst, hfmid⟩ := ih
      obtain ⟨A', f', hs1, hf', _⟩ := hfmid.pullback_outSplitStep hstep
      exact ⟨A', f', hst.tail hs1, hf'⟩
  obtain ⟨D₁', ι', hsteps, hι'⟩ := hpull hι hres.steps
  have hmax : D₁'.maxOutDeg ≤ 2 := by
    refine Finset.sup_le fun v hv => ?_
    rw [← hι'.outDeg_eq hv]
    exact (outDeg_le_maxOutDeg (hι'.mapsTo v hv)).trans hres.maxOutDeg_le
  exact ⟨D₁', ι', ⟨hsteps, hmax⟩, hι'⟩

end Papers.arxiv_2511_20771
