module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Galliot, Valentin Gledel, Aline
   Parreau, "The Avoider-Enforcer game on hypergraphs of rank 3", arXiv:2503.21672,
   https://arxiv.org/abs/2503.21672. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21672.HypergraphOps

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Linear Walks and Linear Trees for Rank-3 Avoider–Enforcer Games

Isolated vertices, isolated `2`-edges, linear simple walks, linear trees (`addTreeEdge`,
`IsLinearTree`), and Proposition `\ref{prop:leafedge}` for Section 4 of `arXiv:2503.21672v1`.

## Main declarations

- `Papers.arxiv_2503_21672.IsIsolatedVertex`, `Papers.arxiv_2503_21672.IsIsolatedTwoEdge`
- `Papers.arxiv_2503_21672.FormsLinearSimpleWalk`,
  `Papers.arxiv_2503_21672.addTreeEdge`, `Papers.arxiv_2503_21672.IsLinearTree`
- `Papers.arxiv_2503_21672.prop_leafedge_zero`, `Papers.arxiv_2503_21672.prop_leafedge_one`,
  `Papers.arxiv_2503_21672.prop_leafedge_two`

## Source correspondence

- `main.tex` (`arXiv:2503.21672v1`, lines 149–151, 603–620):
  linear trees, linear simple walks, and Proposition `\ref{prop:leafedge}`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Hypergraph

namespace Papers.arxiv_2503_21672

section WalksAndTrees

variable {V W : Type*}

lemma IsLeafEdge.mem {H : Hypergraph V} {e : Set V} (h : IsLeafEdge H e) : e ∈ E(H) :=
  ((isLeafEdge_def H e).mp h).1

lemma IsLeafEdge.sub {H : Hypergraph V} {e : Set V} (h : IsLeafEdge H e) :
    {v ∈ e | 1 < H.degree v}.Subsingleton := ((isLeafEdge_def H e).mp h).2

lemma exists_eq_image_of_iso {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    (hne : V(G).Nonempty) : ∃ f : V → W, Set.InjOn f V(G) ∧ G.image f = H := by
  classical
  obtain ⟨v₀, hv₀⟩ := hne
  let f : V → W := fun z ↦ if hz : z ∈ V(G) then (φ.toEquiv ⟨z, hz⟩ : W) else φ.toEquiv ⟨v₀, hv₀⟩
  have hf_eq : ∀ z (hz : z ∈ V(G)), f z = φ.toEquiv ⟨z, hz⟩ := fun z hz ↦ by simp [f, hz]
  have hinj : Set.InjOn f V(G) := fun x hx y hy hxy ↦ congrArg Subtype.val
    (φ.toEquiv.injective (Subtype.ext ((hf_eq x hx).symm.trans (hxy.trans (hf_eq y hy)))))
  have hmap : ∀ s ⊆ V(G), f '' s = Hypergraph.mapSet φ.toEquiv s := fun s hs ↦ by
    ext w; rw [Set.mem_image, Hypergraph.mem_mapSet_iff]
    exact ⟨fun ⟨x, hxs, hfx⟩ ↦ ⟨⟨x, hs hxs⟩, hxs, hf_eq x (hs hxs) ▸ hfx⟩,
      fun ⟨u, hus, huw⟩ ↦ ⟨u.1, hus, (hf_eq u.1 u.2).trans huw⟩⟩
  refine ⟨f, hinj, ?_⟩; ext w
  · simp only [Hypergraph.image_vertexSet, hmap V(G) Subset.rfl, Hypergraph.mem_mapSet_iff]
    exact ⟨fun ⟨u, _, h⟩ ↦ h ▸ (φ.toEquiv u).2, fun hw ↦ ⟨φ.toEquiv.symm ⟨w, hw⟩,
      (φ.toEquiv.symm ⟨w, hw⟩).2, congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨w, hw⟩)⟩⟩
  · simp only [Hypergraph.mem_edgeSet_image, ← φ.map_edgeSet, Set.mem_image]
    exact ⟨fun ⟨e, he, hw⟩ ↦ ⟨e, he, (hmap e (G.subset_vertexSet_of_mem_edgeSet he)).symm.trans hw⟩,
      fun ⟨e, he, hw⟩ ↦ ⟨e, he, (hmap e (G.subset_vertexSet_of_mem_edgeSet he)).trans hw⟩⟩

/-- Hypergraph isomorphism `G.Iso (G.image f)` induced by an injection `f` on `V(G)`. -/
noncomputable def iso_of_image_injOn {G : Hypergraph V} {f : V → W} (hf : Set.InjOn f V(G)) :
    G.Iso (G.image f) :=
  let eqV : V(G) ≃ V(G.image f) :=
    (Equiv.Set.imageOfInjOn f V(G) hf).trans
      ⟨fun x ↦ ⟨x.1, (G.image_vertexSet f).symm ▸ x.2⟩,
       fun x ↦ ⟨x.1, (G.image_vertexSet f) ▸ x.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  Hypergraph.Iso.ofBijectiveEdges eqV
    (fun e he ↦ by
      have hm : Hypergraph.mapSet eqV e = f '' e := by
        ext w; rw [Hypergraph.mem_mapSet_iff]
        exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨x.1, hx, hfx⟩,
          fun ⟨x, hx, hfx⟩ ↦ ⟨⟨x, G.mem_vertexSet_of_mem_edgeSet he hx⟩, hx, hfx⟩⟩
      exact hm ▸ Hypergraph.image_mem_edgeSet_image he)
    (fun g ⟨e, he, hfe⟩ ↦ by
      have hmap : Hypergraph.mapSet eqV e = f '' e := by
        ext w; rw [Hypergraph.mem_mapSet_iff]
        exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨x.1, hx, hfx⟩,
          fun ⟨x, hx, hfx⟩ ↦ ⟨⟨x, G.mem_vertexSet_of_mem_edgeSet he hx⟩, hx, hfx⟩⟩
      have hsymm := Hypergraph.mapSet_symm_mapSet eqV (G.subset_vertexSet_of_mem_edgeSet he)
      rwa [← hfe, ← hmap, hsymm])

lemma degree_image_of_injOn {G : Hypergraph V} {f : V → W} (hf : Set.InjOn f V(G))
    {v : V} (hv : v ∈ V(G)) : (G.image f).degree (f v) = G.degree v := by
  symm; rw [Hypergraph.degree_def, Hypergraph.degree_def]
  refine Set.ncard_congr (fun e _ ↦ f '' e)
    (fun e he ↦ by
      rw [Hypergraph.mem_incEdges_iff] at he ⊢
      exact ⟨Hypergraph.image_mem_edgeSet_image he.1, Set.mem_image_of_mem f he.2⟩)
    (fun e₁ e₂ he₁ he₂ hm ↦ (hf.image_eq_image_iff
      (G.subset_vertexSet_of_mem_edgeSet (Hypergraph.mem_incEdges_iff.mp he₁).1)
      (G.subset_vertexSet_of_mem_edgeSet (Hypergraph.mem_incEdges_iff.mp he₂).1)).mp hm)
    (fun g hg ↦ by
      obtain ⟨⟨e, he, rfl⟩, u, hue, hfu⟩ := Hypergraph.mem_incEdges_iff.mp hg
      obtain rfl : u = v := hf (G.mem_vertexSet_of_mem_edgeSet he hue) hv hfu
      exact ⟨e, Hypergraph.mem_incEdges_iff.mpr ⟨he, hue⟩, rfl⟩)

/-- A hypergraph `H` is an *isolated vertex* if `V(H) = {v}` for some `v : V` and `E(H) = ∅`. -/
def IsIsolatedVertex (H : Hypergraph V) : Prop := ∃ v : V, V(H) = {v} ∧ E(H) = ∅

lemma isIsolatedVertex_def (H : Hypergraph V) :
    IsIsolatedVertex H ↔ ∃ v : V, V(H) = {v} ∧ E(H) = ∅ := by exact Iff.rfl

@[simp] theorem isIsolatedVertex_trivialOn_singleton (v : V) :
    IsIsolatedVertex (Hypergraph.trivialOn {v}) := ⟨v, rfl, rfl⟩

theorem IsIsolatedVertex.eq_trivialOn {H : Hypergraph V} (h : IsIsolatedVertex H) :
    ∃ v : V, H = Hypergraph.trivialOn {v} := by
  rcases h with ⟨v, hV, hE⟩; exact ⟨v, by ext <;> simp [hV, hE]⟩

theorem IsIsolatedVertex.isOdd {H : Hypergraph V} (h : IsIsolatedVertex H) : IsOdd H := by
  rcases h with ⟨v, hV, -⟩; rw [isOdd_def]
  exact ⟨hV ▸ Set.finite_singleton v, by simp [Hypergraph.order_def, hV]⟩

theorem IsIsolatedVertex.isConnected {H : Hypergraph V} (h : IsIsolatedVertex H) :
    H.IsConnected := by
  rcases h with ⟨v, hV, -⟩; rw [Hypergraph.isConnected_def]
  refine ⟨hV ▸ Set.singleton_nonempty v, fun u hu w hw ↦ ?_⟩
  have huv : u = v := Set.mem_singleton_iff.mp (hV ▸ hu)
  have hwv : w = v := Set.mem_singleton_iff.mp (hV ▸ hw)
  rw [huv, hwv]; exact Hypergraph.VertReachable.refl (huv ▸ hu)

private lemma isIsolatedVertex_iff_order_edgeSet (H : Hypergraph V) :
    IsIsolatedVertex H ↔ H.order = 1 ∧ E(H) = ∅ := by
  rw [isIsolatedVertex_def, Hypergraph.order_def, Set.ncard_eq_one]; aesop

theorem iso_isIsolatedVertex_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    IsIsolatedVertex G ↔ IsIsolatedVertex H := by
  rw [isIsolatedVertex_iff_order_edgeSet, isIsolatedVertex_iff_order_edgeSet, φ.order_eq,
    ← φ.map_edgeSet, Set.image_eq_empty]

/-- A hypergraph `H` is an *isolated `2`-edge* if `V(H) = {a, b}`, `E(H) = {{a, b}}`, `a ≠ b`. -/
def IsIsolatedTwoEdge (H : Hypergraph V) : Prop :=
  ∃ a b : V, a ≠ b ∧ V(H) = {a, b} ∧ E(H) = {{a, b}}

lemma isIsolatedTwoEdge_def (H : Hypergraph V) :
    IsIsolatedTwoEdge H ↔ ∃ a b : V, a ≠ b ∧ V(H) = {a, b} ∧ E(H) = {{a, b}} := by exact Iff.rfl

theorem IsIsolatedTwoEdge.isEven {H : Hypergraph V} (h : IsIsolatedTwoEdge H) : IsEven H := by
  rcases h with ⟨a, b, hab, hV, -⟩; rw [isEven_def]
  exact ⟨hV ▸ (Set.finite_singleton b).insert a,
    by rw [Hypergraph.order_def, hV, Set.ncard_pair hab]; decide⟩

theorem IsIsolatedTwoEdge.isConnected {H : Hypergraph V} (h : IsIsolatedTwoEdge H) :
    H.IsConnected := by
  rcases h with ⟨a, b, _, hV, hE⟩; rw [Hypergraph.isConnected_def]
  exact ⟨⟨a, hV ▸ Set.mem_insert a {b}⟩, fun _ hu _ hw ↦
    Hypergraph.VertReachable.of_mem_edgeSet (hE ▸ Set.mem_singleton _) (hV ▸ hu) (hV ▸ hw)⟩

private lemma isIsolatedTwoEdge_iff_invariants (H : Hypergraph V) :
    IsIsolatedTwoEdge H ↔ H.order = 2 ∧ H.size = 1 ∧ H.IsUniform 2 := by
  refine ⟨fun ⟨a, b, hab, hV, hE⟩ ↦ ⟨by rw [Hypergraph.order_def, hV, Set.ncard_pair hab],
    by simp [Hypergraph.size_def, hE], ?_⟩, fun ⟨ho, hs, hu⟩ ↦ ?_⟩
  · rw [Hypergraph.isUniform_def]; rintro e he; rw [hE, Set.mem_singleton_iff] at he; subst he
    exact ⟨(Set.finite_singleton b).insert a, Set.ncard_pair hab⟩
  · obtain ⟨a, b, hab, hV⟩ := Set.ncard_eq_two.mp (Hypergraph.order_def H ▸ ho)
    obtain ⟨e, hE⟩ := Set.ncard_eq_one.mp (Hypergraph.size_def H ▸ hs)
    have heE : e ∈ E(H) := hE ▸ Set.mem_singleton e
    have he_eq := Set.eq_of_subset_of_ncard_le (hV ▸ H.subset_vertexSet_of_mem_edgeSet heE)
      (by rw [Set.ncard_pair hab, hu.ncard_eq heE]) ((Set.finite_singleton b).insert a)
    exact ⟨a, b, hab, hV, he_eq ▸ hE⟩

theorem iso_isIsolatedTwoEdge_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    IsIsolatedTwoEdge G ↔ IsIsolatedTwoEdge H := by
  rw [isIsolatedTwoEdge_iff_invariants, isIsolatedTwoEdge_iff_invariants, φ.order_eq, φ.size_eq,
    φ.isUniform_iff]

/-- A hypergraph `H` *forms a linear simple walk* `es = [e₀, …, e_{ℓ-1}]`. -/
def FormsLinearSimpleWalk (H : Hypergraph V) (es : List (Set V)) : Prop :=
  es ≠ [] ∧ es.Nodup ∧ (∀ e ∈ es, e.Finite ∧ e.Nonempty) ∧
    V(H) = ⋃₀ {e | e ∈ es} ∧ E(H) = {e | e ∈ es} ∧
    (∀ i (hi : i + 1 < es.length), (es[i] ∩ es[i + 1]).ncard = 1) ∧
    (∀ i j (hi : i < es.length) (hj : j < es.length), i + 2 ≤ j → Disjoint es[i] es[j])

lemma formsLinearSimpleWalk_def (H : Hypergraph V) (es : List (Set V)) :
    FormsLinearSimpleWalk H es ↔
      es ≠ [] ∧ es.Nodup ∧ (∀ e ∈ es, e.Finite ∧ e.Nonempty) ∧
        V(H) = ⋃₀ {e | e ∈ es} ∧ E(H) = {e | e ∈ es} ∧
        (∀ i (hi : i + 1 < es.length), (es[i] ∩ es[i + 1]).ncard = 1) ∧
        (∀ i j (hi : i < es.length) (hj : j < es.length), i + 2 ≤ j → Disjoint es[i] es[j]) := by
  exact Iff.rfl

lemma FormsLinearSimpleWalk.ne_nil {H : Hypergraph V} {es : List (Set V)}
    (hw : FormsLinearSimpleWalk H es) : es ≠ [] := ((formsLinearSimpleWalk_def H es).mp hw).1

lemma FormsLinearSimpleWalk.nodup {H : Hypergraph V} {es : List (Set V)}
    (hw : FormsLinearSimpleWalk H es) : es.Nodup := ((formsLinearSimpleWalk_def H es).mp hw).2.1

lemma FormsLinearSimpleWalk.finite_nonempty {H : Hypergraph V} {es : List (Set V)}
    (hw : FormsLinearSimpleWalk H es) : ∀ e ∈ es, e.Finite ∧ e.Nonempty :=
  ((formsLinearSimpleWalk_def H es).mp hw).2.2.1

lemma FormsLinearSimpleWalk.vertexSet_eq {H : Hypergraph V} {es : List (Set V)}
    (hw : FormsLinearSimpleWalk H es) : V(H) = ⋃₀ {e | e ∈ es} :=
  ((formsLinearSimpleWalk_def H es).mp hw).2.2.2.1

lemma FormsLinearSimpleWalk.edgeSet_eq {H : Hypergraph V} {es : List (Set V)}
    (hw : FormsLinearSimpleWalk H es) : E(H) = {e | e ∈ es} :=
  ((formsLinearSimpleWalk_def H es).mp hw).2.2.2.2.1

lemma FormsLinearSimpleWalk.inter_ncard_eq_one {H : Hypergraph V} {es : List (Set V)}
    (hw : FormsLinearSimpleWalk H es) :
    ∀ i (hi : i + 1 < es.length), (es[i] ∩ es[i + 1]).ncard = 1 :=
  ((formsLinearSimpleWalk_def H es).mp hw).2.2.2.2.2.1

lemma FormsLinearSimpleWalk.disjoint_of_add_two_le {H : Hypergraph V} {es : List (Set V)}
    (hw : FormsLinearSimpleWalk H es) :
    ∀ i j (hi : i < es.length) (hj : j < es.length), i + 2 ≤ j → Disjoint es[i] es[j] :=
  ((formsLinearSimpleWalk_def H es).mp hw).2.2.2.2.2.2

lemma formsLinearSimpleWalk_mk {H : Hypergraph V} {es : List (Set V)}
    (hne : es ≠ []) (hnd : es.Nodup) (hfin : ∀ e ∈ es, e.Finite ∧ e.Nonempty)
    (hV : V(H) = ⋃₀ {e | e ∈ es}) (hE : E(H) = {e | e ∈ es})
    (hadj : ∀ i (hi : i + 1 < es.length), (es[i] ∩ es[i + 1]).ncard = 1)
    (hdisj : ∀ i j (hi : i < es.length) (hj : j < es.length), i + 2 ≤ j → Disjoint es[i] es[j]) :
    FormsLinearSimpleWalk H es :=
  (formsLinearSimpleWalk_def H es).mpr ⟨hne, hnd, hfin, hV, hE, hadj, hdisj⟩

/-- The hypergraph whose edges are the sets in `es` and whose vertex set is their union. -/
def walkHypergraph (es : List (Set V)) : Hypergraph V where
  vertexSet := ⋃₀ {e | e ∈ es}
  edgeSet := {e | e ∈ es}
  subset_vertexSet_of_mem_edgeSet' _ he := Set.subset_sUnion_of_mem he

@[simp] theorem walkHypergraph_vertexSet (es : List (Set V)) :
    V(walkHypergraph es) = ⋃₀ {e | e ∈ es} := by rfl

@[simp] theorem walkHypergraph_edgeSet (es : List (Set V)) :
    E(walkHypergraph es) = {e | e ∈ es} := by rfl

theorem FormsLinearSimpleWalk.reverse {H : Hypergraph V} {es : List (Set V)}
    (hw : FormsLinearSimpleWalk H es) : FormsLinearSimpleWalk H es.reverse := by
  rcases hw with ⟨hne, hnd, hfin, hV, hE, hadj, hdisj⟩
  have hset : {e | e ∈ es.reverse} = {e | e ∈ es} := by ext; simp
  refine ⟨List.reverse_ne_nil_iff.mpr hne, List.nodup_reverse.mpr hnd,
    fun e he ↦ hfin e (List.mem_reverse.mp he), hset ▸ hV, hset ▸ hE, fun i hi ↦ ?_,
    fun i j hi hj hij ↦ ?_⟩
  · rw [List.length_reverse] at hi; rw [List.getElem_reverse, List.getElem_reverse]
    let k := es.length - 1 - (i + 1)
    have h_eq : es[es.length - 1 - i] = es[k + 1] := by congr 1; omega
    rw [h_eq, Set.inter_comm]; exact hadj k (by omega)
  · rw [List.length_reverse] at hi hj; rw [List.getElem_reverse, List.getElem_reverse]
    exact (hdisj (es.length - 1 - j) (es.length - 1 - i) (by omega) (by omega) (by omega)).symm

theorem FormsLinearSimpleWalk.isLinear {H : Hypergraph V} {es : List (Set V)}
    (hw : FormsLinearSimpleWalk H es) : H.IsLinear := by
  rcases hw with ⟨_, _, _, _, hE, hadj, hdisj⟩
  have aux : ∀ i j (hi : i < es.length) (hj : j < es.length),
      i < j → (es[i] ∩ es[j]).Subsingleton := fun i j hi hj hij ↦ by
    by_cases h1 : j = i + 1
    · subst h1; obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (hadj i hj); exact hx ▸ subsingleton_singleton
    · exact (hdisj i j hi hj (by omega)).eq_bot ▸ Set.subsingleton_empty
  rw [Hypergraph.isLinear_def]; intro e₁ he₁ e₂ he₂ hne
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hE ▸ he₁)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hE ▸ he₂)
  rcases Nat.lt_or_gt_of_ne (fun h : i = j ↦ hne (by subst h; rfl)) with hlt | hgt
  · exact aux i j hi hj hlt
  · exact Set.inter_comm es[i] es[j] ▸ aux j i hj hi hgt

theorem FormsLinearSimpleWalk.finite_vertexSet {H : Hypergraph V} {es : List (Set V)}
    (hw : FormsLinearSimpleWalk H es) : V(H).Finite :=
  hw.2.2.2.1 ▸ (List.finite_toSet es).sUnion fun e he ↦ (hw.2.2.1 e he).1

theorem FormsLinearSimpleWalk.isConnected {H : Hypergraph V} {es : List (Set V)}
    (hw : FormsLinearSimpleWalk H es) : H.IsConnected := by
  rcases hw with ⟨hne, _, hfin, hV, hE, hadj, _⟩
  have hpos : 0 < es.length := List.length_pos_iff.mpr hne
  have hreach : ∀ d i (hi : i + d < es.length), ∀ u ∈ es[i], ∀ v ∈ es[i + d],
      H.VertReachable u v := by
    intro d; induction d with
    | zero => exact fun i hi u hu v hv ↦
        Hypergraph.VertReachable.of_mem_edgeSet (hE ▸ List.getElem_mem hi) hu (by simpa using hv)
    | succ d ih =>
      intro i hi u hu v hv; obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (hadj (i + d) hi)
      have hw' : w ∈ es[i + d] ∧ w ∈ es[i + d + 1] :=
        (Set.mem_inter_iff _ _ _).mp (hw ▸ Set.mem_singleton w)
      exact (ih i (by omega) u hu w hw'.1).trans
        (Hypergraph.VertReachable.of_mem_edgeSet (hE ▸ List.getElem_mem hi) hw'.2 hv)
  obtain ⟨x₀, hx₀⟩ := (hfin es[0] (List.getElem_mem hpos)).2; rw [Hypergraph.isConnected_def]
  refine ⟨⟨x₀, hV ▸ Set.mem_sUnion_of_mem hx₀ (List.getElem_mem hpos)⟩, fun u hu v hv ↦ ?_⟩
  obtain ⟨_, he₁, hu₁⟩ := Set.mem_sUnion.mp (hV ▸ hu)
  obtain ⟨_, he₂, hv₂⟩ := Set.mem_sUnion.mp (hV ▸ hv)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he₂
  rcases le_total i j with hij | hji
  · exact hreach (j - i) i (by omega) u hu₁ v ((by congr 1; omega : es[j] = es[i + (j - i)]) ▸ hv₂)
  · exact (hreach (i - j) j (by omega) v hv₂ u
      ((by congr 1; omega : es[i] = es[j + (i - j)]) ▸ hu₁)).symm

theorem FormsLinearSimpleWalk.size_eq_length {H : Hypergraph V} {es : List (Set V)}
    (hw : FormsLinearSimpleWalk H es) : H.size = es.length := by
  classical
  have hset : E(H) = (es.toFinset : Set (Set V)) := by rw [hw.2.2.2.2.1]; ext; simp
  rw [Hypergraph.size_def, hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hw.2.1]

private lemma walk_sUnion_ncard : ∀ (es : List (Set V)), es ≠ [] → (∀ e ∈ es, e.Finite) →
    (∀ i (hi : i + 1 < es.length), (es[i] ∩ es[i + 1]).ncard = 1) →
    (∀ i j (hi : i < es.length) (hj : j < es.length), i + 2 ≤ j → Disjoint es[i] es[j]) →
    (⋃₀ {e | e ∈ es}).ncard + (es.length - 1) = (es.map Set.ncard).sum
  | [], hne, _, _, _ => False.elim (hne rfl)
  | [_], _, _, _, _ => by simp
  | e₀ :: e₁ :: rest, _, hfin, hadj, hdisj => by
    have hih := walk_sUnion_ncard (e₁ :: rest) (by simp)
      (fun e he ↦ hfin e (List.mem_cons_of_mem e₀ he))
      (fun i hi ↦ hadj (i + 1) (by simpa using hi))
      (fun i j hi hj hij ↦ hdisj (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega))
    have hu : ⋃₀ {e | e ∈ e₀ :: e₁ :: rest} = e₀ ∪ ⋃₀ {e | e ∈ e₁ :: rest} := by
      ext x; simp only [Set.mem_sUnion, Set.mem_ofPred_eq, List.mem_cons, Set.mem_union]
      exact ⟨fun ⟨e, h, hx⟩ ↦ h.elim (fun he ↦ Or.inl (he ▸ hx)) fun ht ↦ Or.inr ⟨e, ht, hx⟩,
        fun h ↦ h.elim (fun hx ↦ ⟨e₀, Or.inl rfl, hx⟩) fun ⟨e, ht, hx⟩ ↦ ⟨e, Or.inr ht, hx⟩⟩
    have hint : e₀ ∩ ⋃₀ {e | e ∈ e₁ :: rest} = e₀ ∩ e₁ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_sUnion, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hx0, e, he, hxe⟩ ↦ ⟨hx0, ?_⟩,
        fun ⟨hx0, hx1⟩ ↦ ⟨hx0, e₁, List.mem_cons_self, hx1⟩⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
      obtain rfl : k = 0 := by
        by_contra hk0
        exact Set.disjoint_left.mp (hdisj 0 (k + 1) (by simp) (by simp at hk ⊢; omega)
          (by omega)) hx0 hxe
      exact hxe
    have hcard := Set.ncard_union_add_ncard_inter e₀ (⋃₀ {e | e ∈ e₁ :: rest})
      (hfin e₀ List.mem_cons_self)
      ((List.finite_toSet (e₁ :: rest)).sUnion fun e he ↦ hfin e (List.mem_cons_of_mem e₀ he))
    have hadj0 : (e₀ ∩ e₁).ncard = 1 := hadj 0 (by simp)
    rw [← hu, hint, hadj0] at hcard
    simp only [List.length_cons, List.map_cons, List.sum_cons] at hih ⊢; omega

lemma formsLinearSimpleWalk_order_add_length_sub_one {H : Hypergraph V} {es : List (Set V)}
    (hw : FormsLinearSimpleWalk H es) :
    H.order + (es.length - 1) = (es.map Set.ncard).sum := by
  rw [Hypergraph.order_def, hw.2.2.2.1]
  exact walk_sUnion_ncard es hw.1 (fun e he ↦ (hw.2.2.1 e he).1) hw.2.2.2.2.2.1 hw.2.2.2.2.2.2

lemma formsLinearSimpleWalk_image {G : Hypergraph V} {es : List (Set V)}
    (hw : FormsLinearSimpleWalk G es) {f : V → W} (hf : Set.InjOn f V(G)) :
    FormsLinearSimpleWalk (G.image f) (es.map (Set.image f)) := by
  rcases hw with ⟨hne, hnd, hfin, hV, hE, hadj, hdisj⟩
  have heV : ∀ e ∈ es, e ⊆ V(G) := fun e he ↦ G.subset_vertexSet_of_mem_edgeSet (hE ▸ he)
  refine ⟨by simpa using hne, hnd.map_on (fun e₁ h₁ e₂ h₂ hm ↦
      (hf.image_eq_image_iff (heV _ h₁) (heV _ h₂)).mp hm),
    fun g hg ↦ ?_, ?_, by ext g; simp [hE], fun i hi ↦ ?_, fun i j hi hj hij ↦ ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    exact ⟨(hfin e he).1.image f, (hfin e he).2.image f⟩
  · ext w; simp only [Hypergraph.image_vertexSet, hV, Set.mem_image, Set.mem_sUnion,
      Set.mem_ofPred_eq, List.mem_map]
    exact ⟨fun ⟨x, ⟨e, he, hx⟩, hfw⟩ ↦ ⟨f '' e, ⟨e, he, rfl⟩, x, hx, hfw⟩,
      fun ⟨_, ⟨e, he, rfl⟩, x, hx, hfw⟩ ↦ ⟨x, ⟨e, he, hx⟩, hfw⟩⟩
  · rw [List.length_map] at hi; rw [List.getElem_map, List.getElem_map,
      ← hf.image_inter (heV _ (List.getElem_mem (by omega))) (heV _ (List.getElem_mem hi)),
      (hf.mono (Set.inter_subset_left.trans (heV _ (List.getElem_mem (by omega))))).ncard_image]
    exact hadj i hi
  · rw [List.length_map] at hi hj; rw [List.getElem_map, List.getElem_map,
      Set.disjoint_iff_inter_eq_empty, ← hf.image_inter (heV _ (List.getElem_mem hi))
      (heV _ (List.getElem_mem hj)), Set.disjoint_iff_inter_eq_empty.mp (hdisj i j hi hj hij),
      Set.image_empty]

lemma formsLinearSimpleWalk_take {H : Hypergraph V} {es : List (Set V)}
    (hw : FormsLinearSimpleWalk H es) {k : ℕ} (hk0 : 0 < k) (hkle : k ≤ es.length) :
    FormsLinearSimpleWalk (walkHypergraph (es.take k)) (es.take k) := by
  refine ⟨by simp [List.take_eq_nil_iff, hw.1]; omega, hw.2.1.take,
    fun e he ↦ hw.2.2.1 e (List.mem_of_mem_take he), rfl, rfl, fun i hi ↦ ?_,
    fun i j hi hj hij ↦ ?_⟩
  · rw [List.length_take_of_le hkle] at hi; rw [List.getElem_take, List.getElem_take]
    exact hw.2.2.2.2.2.1 i (by omega)
  · rw [List.length_take_of_le hkle] at hi hj; rw [List.getElem_take, List.getElem_take]
    exact hw.2.2.2.2.2.2 i j (by omega) (by omega) hij

lemma formsLinearSimpleWalk_append {H₁ H₂ H : Hypergraph V} {es₁ es₂ : List (Set V)}
    (hw₁ : FormsLinearSimpleWalk H₁ es₁) (hw₂ : FormsLinearSimpleWalk H₂ es₂)
    (hV : V(H) = ⋃₀ {e | e ∈ es₁ ++ es₂}) (hE : E(H) = {e | e ∈ es₁ ++ es₂})
    (hne_mid : es₁[es₁.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hw₁.ne_nil) Nat.one_pos) ≠
      es₂[0]'(List.length_pos_iff.mpr hw₂.ne_nil))
    (hadj_mid : (es₁[es₁.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hw₁.ne_nil)
      Nat.one_pos) ∩ es₂[0]'(List.length_pos_iff.mpr hw₂.ne_nil)).ncard = 1)
    (hdisj_mid : ∀ i j (hi : i < es₁.length) (hj : j < es₂.length),
      ¬ (i = es₁.length - 1 ∧ j = 0) → Disjoint es₁[i] es₂[j]) :
    FormsLinearSimpleWalk H (es₁ ++ es₂) := by
  have hp₁ : 0 < es₁.length := List.length_pos_iff.mpr hw₁.1
  have hp₂ : 0 < es₂.length := List.length_pos_iff.mpr hw₂.1
  refine ⟨List.append_ne_nil_of_left_ne_nil hw₁.1 _, List.nodup_append.mpr ⟨hw₁.2.1, hw₂.2.1,
      fun a ha b hb hab ↦ ?_⟩, fun f hf ↦ (List.mem_append.mp hf).elim (hw₁.2.2.1 f) (hw₂.2.2.1 f),
    hV, hE, fun i hi ↦ ?_, fun i j hi hj hij ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    by_cases hij : i = es₁.length - 1 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := hij; exact hne_mid hab
    · obtain ⟨x, hx⟩ := (hw₁.2.2.1 es₁[i] (List.getElem_mem hi)).2
      exact Set.disjoint_left.mp (hdisj_mid i j hi hj hij) hx (hab ▸ hx)
  · rw [List.length_append] at hi
    by_cases hlt : i + 1 < es₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact hw₁.2.2.2.2.2.1 i hlt
    · by_cases heq : i + 1 = es₁.length
      · have hi_eq : i = es₁.length - 1 := by omega
        subst hi_eq; rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simpa [heq] using hadj_mid
      · have hgt : es₁.length ≤ i := by omega
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have heq' : es₂[i + 1 - es₁.length]'(by omega) = es₂[i - es₁.length + 1]'(by omega) := by
          congr 1; omega
        rw [heq']; exact hw₂.2.2.2.2.2.1 (i - es₁.length) (by omega)
  · rw [List.length_append] at hi hj
    by_cases hj1 : j < es₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hj1]
      exact hw₁.2.2.2.2.2.2 i j (by omega) hj1 hij
    · by_cases hi1 : i < es₁.length
      · rw [List.getElem_append_left hi1, List.getElem_append_right (by omega)]
        exact hdisj_mid i (j - es₁.length) hi1 (by omega) (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        exact hw₂.2.2.2.2.2.2 (i - es₁.length) (j - es₁.length) (by omega) (by omega) (by omega)

/-- Attach a hyperedge `e` to a hypergraph `T`, adjoining the vertices of `e` to `V(T)`. -/
def addTreeEdge (T : Hypergraph V) (e : Set V) : Hypergraph V where
  vertexSet := V(T) ∪ e
  edgeSet := insert e E(T)
  subset_vertexSet_of_mem_edgeSet' _ hf :=
    hf.elim (fun h ↦ h ▸ Set.subset_union_right)
      fun h ↦ (T.subset_vertexSet_of_mem_edgeSet h).trans Set.subset_union_left

lemma addTreeEdge_def (T : Hypergraph V) (e : Set V) :
    addTreeEdge T e =
      { vertexSet := V(T) ∪ e
        edgeSet := insert e E(T)
        subset_vertexSet_of_mem_edgeSet' := fun _ hf ↦
          hf.elim (fun h ↦ h ▸ Set.subset_union_right)
            fun h ↦ (T.subset_vertexSet_of_mem_edgeSet h).trans Set.subset_union_left } := by rfl

@[simp] theorem addTreeEdge_vertexSet (T : Hypergraph V) (e : Set V) :
    V(addTreeEdge T e) = V(T) ∪ e := by rfl

@[simp] theorem addTreeEdge_edgeSet (T : Hypergraph V) (e : Set V) :
    E(addTreeEdge T e) = insert e E(T) := by rfl

/-- Recursive definition of a *linear tree*. -/
inductive IsLinearTree : Hypergraph V → Prop
  | isolated (v : V) : IsLinearTree (Hypergraph.trivialOn {v})
  | addEdge {T : Hypergraph V} (e : Set V) :
      IsLinearTree T → e.Finite → e ∉ E(T) → (e ∩ V(T)).ncard = 1 →
        IsLinearTree (addTreeEdge T e)

theorem IsLinearTree.finite_vertexSet {T : Hypergraph V} (hT : IsLinearTree T) : V(T).Finite := by
  induction hT with
  | isolated v => exact Set.finite_singleton v
  | addEdge _ _ hef _ _ ih => exact ih.union hef

theorem IsLinearTree.isConnected {T : Hypergraph V} (hT : IsLinearTree T) : T.IsConnected := by
  induction hT with
  | isolated v => exact (isIsolatedVertex_trivialOn_singleton v).isConnected
  | @addEdge T₀ e _ _ _ hnc ih =>
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hnc
    have hx_mem : x ∈ e ∧ x ∈ V(T₀) := (Set.mem_inter_iff _ _ _).mp (hx ▸ Set.mem_singleton x)
    have hsub : T₀.IsSubhypergraph (addTreeEdge T₀ e) :=
      ⟨Set.subset_union_left, Set.subset_insert e E(T₀)⟩
    have hto_x : ∀ u ∈ V(addTreeEdge T₀ e), (addTreeEdge T₀ e).VertReachable u x := fun u hu ↦
      hu.elim (fun h ↦ (((Hypergraph.isConnected_def T₀).mp ih).2 h hx_mem.2).of_isSubhypergraph
        hsub) fun h ↦ Hypergraph.VertReachable.of_mem_edgeSet (Set.mem_insert e E(T₀)) h hx_mem.1
    rw [Hypergraph.isConnected_def]
    exact ⟨⟨x, Or.inl hx_mem.2⟩, fun u hu w hw ↦ (hto_x u hu).trans (hto_x w hw).symm⟩

theorem IsLinearTree.isLinear {T : Hypergraph V} (hT : IsLinearTree T) : T.IsLinear := by
  induction hT with
  | isolated v => exact (Hypergraph.IsTrivial.trivialOn (Set.singleton_nonempty v)).isLinear
  | @addEdge T₀ e _ _ _ hnc ih =>
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hnc
    have hsub_inter : ∀ f ∈ E(T₀), (e ∩ f).Subsingleton := fun f hf ↦
      Set.subsingleton_singleton.anti
        (hx ▸ Set.inter_subset_inter_right e (T₀.subset_vertexSet_of_mem_edgeSet hf))
    rw [Hypergraph.isLinear_def]; rintro f₁ (hl₁ | hf₁) f₂ (hl₂ | hf₂) hne
    · exact False.elim (hne (hl₁.trans hl₂.symm))
    · exact hl₁ ▸ hsub_inter f₂ hf₂
    · exact hl₂ ▸ Set.inter_comm f₁ e ▸ hsub_inter f₁ hf₁
    · exact ih.inter_subsingleton hf₁ hf₂ hne

private lemma iso_isLinearTree {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    (hG : IsLinearTree G) : IsLinearTree H := by
  suffices aux : ∀ {A : Type _} {G₀ : Hypergraph A} {B : Type _} {H₀ : Hypergraph B},
      G₀.Iso H₀ → IsLinearTree G₀ → IsLinearTree H₀ from aux φ hG
  intro A G₀ B H₀ ψ hG₀
  induction hG₀ generalizing B with
  | isolated v =>
    obtain ⟨f, _, rfl⟩ := exists_eq_image_of_iso ψ (Set.singleton_nonempty v)
    have heq : (Hypergraph.trivialOn ({v} : Set A)).image f = Hypergraph.trivialOn {f v} := by
      ext <;> simp
    exact heq ▸ IsLinearTree.isolated (f v)
  | @addEdge T₀ e hT₀ hef heE hnc ih =>
    obtain ⟨f, hf, rfl⟩ := exists_eq_image_of_iso ψ
      ((Hypergraph.isConnected_def _).mp (IsLinearTree.addEdge e hT₀ hef heE hnc).isConnected).1
    have heq : (addTreeEdge T₀ e).image f = addTreeEdge (T₀.image f) (f '' e) := by
      ext <;> simp [Set.image_union]
    have hnot : f '' e ∉ E(T₀.image f) := fun ⟨g, hg, hfg⟩ ↦ heE
      (((hf.image_eq_image_iff Set.subset_union_right
        ((T₀.subset_vertexSet_of_mem_edgeSet hg).trans Set.subset_union_left)).mp hfg.symm) ▸ hg)
    have hint : (f '' e ∩ V(T₀.image f)).ncard = 1 := by
      simp only [Hypergraph.image_vertexSet, ← hf.image_inter Set.subset_union_right
        Set.subset_union_left]
      rwa [(hf.mono (Set.inter_subset_left.trans Set.subset_union_right)).ncard_image]
    exact heq ▸ IsLinearTree.addEdge (f '' e)
      (ih (iso_of_image_injOn (hf.mono Set.subset_union_left))) (hef.image f) hnot hint

theorem iso_isLinearTree_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    IsLinearTree G ↔ IsLinearTree H := ⟨iso_isLinearTree φ, iso_isLinearTree φ.symm⟩

lemma addTreeEdge_degree {T : Hypergraph V} (hV : V(T).Finite) {e : Set V}
    (heE : e ∉ E(T)) :
    (∀ v ∈ e, (addTreeEdge T e).degree v = T.degree v + 1) ∧
      (∀ v ∉ e, (addTreeEdge T e).degree v = T.degree v) := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have hinc : (addTreeEdge T e).incEdges v = insert e (T.incEdges v) := by
      ext f; simp only [Hypergraph.mem_incEdges_iff, addTreeEdge_edgeSet, Set.mem_insert_iff]
      exact ⟨fun ⟨h, hvf⟩ ↦ h.elim Or.inl fun hT ↦ Or.inr ⟨hT, hvf⟩,
        fun h ↦ h.elim (fun hf ↦ ⟨Or.inl hf, hf ▸ hv⟩) fun ⟨hT, hvf⟩ ↦ ⟨Or.inr hT, hvf⟩⟩
    rw [Hypergraph.degree_def, hinc, Set.ncard_insert_of_notMem
      (fun h ↦ heE (Hypergraph.mem_incEdges_iff.mp h).1) (T.finite_incEdges hV v),
      Hypergraph.degree_def]
  · have hinc : (addTreeEdge T e).incEdges v = T.incEdges v := by
      ext f; simp only [Hypergraph.mem_incEdges_iff, addTreeEdge_edgeSet, Set.mem_insert_iff]
      exact ⟨fun ⟨h, hvf⟩ ↦ ⟨h.resolve_left (fun hf ↦ hv (hf ▸ hvf)), hvf⟩,
        fun ⟨hT, hvf⟩ ↦ ⟨Or.inr hT, hvf⟩⟩
    rw [Hypergraph.degree_def, hinc, Hypergraph.degree_def]

private lemma isLeafEdge_addTreeEdge_self {T : Hypergraph V} (hV : V(T).Finite) {e : Set V}
    (heE : e ∉ E(T)) (hnc : (e ∩ V(T)).ncard = 1) :
    IsLeafEdge (addTreeEdge T e) e := by
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hnc; rw [isLeafEdge_def]
  refine ⟨Set.mem_insert e E(T), (Set.subsingleton_singleton (a := x)).anti fun v hv ↦ ?_⟩
  by_contra hvx
  have hnot : v ∉ V(T) := fun hvT ↦ hvx (Set.mem_singleton_iff.mp (hx ▸ ⟨hv.1, hvT⟩))
  have hd := (addTreeEdge_degree hV heE).1 v hv.1
  rw [T.degree_eq_zero_of_notMem hnot] at hd; exact absurd hv.2 (by omega)

private lemma addTreeEdge_leafEdges_step {T : Hypergraph V} (hV : V(T).Finite) {e : Set V}
    (heE : e ∉ E(T)) (hnc : (e ∩ V(T)).ncard = 1) :
    ({f | IsLeafEdge (addTreeEdge T e) f} = insert e {f | IsLeafEdge T f}) ∨
      (2 ≤ T.size ∧ ∃ f₀, IsLeafEdge T f₀ ∧
        {f | IsLeafEdge (addTreeEdge T e) f} = insert e ({f | IsLeafEdge T f} \ {f₀}) ∧
        ∃ x, e ∩ V(T) = {x} ∧ T.incEdges x = {f₀}) := by
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hnc
  have hdeg := addTreeEdge_degree hV heE
  have hfinE := T.finite_edgeSet_of_finite_vertexSet hV
  have he_leaf := isLeafEdge_addTreeEdge_self hV heE hnc
  have hmono : ∀ f ∈ E(T), IsLeafEdge (addTreeEdge T e) f → IsLeafEdge T f := fun f hf hf' ↦
    (isLeafEdge_def T f).mpr ⟨hf, hf'.sub.anti fun v hv ↦ ⟨hv.1, by
      by_cases hve : v ∈ e; · have := hdeg.1 v hve; have := hv.2; omega
      · rw [hdeg.2 v hve]; exact hv.2⟩⟩
  have hkeep : ∀ f, IsLeafEdge T f → ¬ IsLeafEdge (addTreeEdge T e) f →
      2 ≤ T.size ∧ x ∈ f ∧ T.degree x = 1 := by
    intro f hfL hnot; have hfE := hfL.mem
    have hns : ¬ {v ∈ f | 1 < (addTreeEdge T e).degree v}.Subsingleton := fun hs ↦
      hnot ((isLeafEdge_def _ f).mpr ⟨Set.mem_insert_of_mem e hfE, hs⟩)
    obtain ⟨u, hu, y, hy, huy⟩ := Set.not_subsingleton_iff.mp hns
    have deg_ne : ∀ w ∈ f, w ≠ x → 1 < (addTreeEdge T e).degree w → 1 < T.degree w :=
      fun w hwf hwx hd ↦ by
        have hwe : w ∉ e := fun hwe ↦ hwx (Set.mem_singleton_iff.mp
          (hx ▸ ⟨hwe, T.mem_vertexSet_of_mem_edgeSet hfE hwf⟩))
        rwa [hdeg.2 w hwe] at hd
    have h_ex : ∃ z ∈ f, z ≠ x ∧ 1 < T.degree z ∧ x ∈ f := by
      by_cases hux : u = x
      · subst hux; exact ⟨y, hy.1, huy.symm, deg_ne y hy.1 huy.symm hy.2, hu.1⟩
      · by_cases hyx : y = x
        · subst hyx; exact ⟨u, hu.1, hux, deg_ne u hu.1 hux hu.2, hy.1⟩
        · exact False.elim (huy (hfL.sub ⟨hu.1, deg_ne u hu.1 hux hu.2⟩
            ⟨hy.1, deg_ne y hy.1 hyx hy.2⟩))
    obtain ⟨z, hzf, hzx, hdz, hxf⟩ := h_ex
    have hdx_pos : 1 ≤ T.degree x := (Set.ncard_pos (T.finite_incEdges hV x)).mpr
      ⟨f, Hypergraph.mem_incEdges_iff.mpr ⟨hfE, hxf⟩⟩
    have hdx_le : ¬ 1 < T.degree x := fun hgt ↦ hzx (hfL.sub ⟨hzf, hdz⟩ ⟨hxf, hgt⟩)
    exact ⟨lt_of_lt_of_le hdz (Hypergraph.degree_def T z ▸
      Set.ncard_le_ncard (T.incEdges_subset_edgeSet z) hfinE), hxf, by omega⟩
  by_cases hdrop : ∃ f₀, IsLeafEdge T f₀ ∧ ¬ IsLeafEdge (addTreeEdge T e) f₀
  · obtain ⟨f₀, hf₀L, hf₀nL⟩ := hdrop; obtain ⟨h2s, hxf₀, hdx1⟩ := hkeep f₀ hf₀L hf₀nL
    have hinc_x : T.incEdges x = {f₀} := by
      obtain ⟨g, hg⟩ := Set.ncard_eq_one.mp hdx1
      exact (Set.mem_singleton_iff.mp
        (hg ▸ Hypergraph.mem_incEdges_iff.mpr ⟨hf₀L.mem, hxf₀⟩)) ▸ hg
    refine Or.inr ⟨h2s, f₀, hf₀L, ?_, x, hx, hinc_x⟩
    ext f; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun hf' ↦ hf'.mem.elim Or.inl fun hfT ↦ Or.inr ⟨hmono f hfT hf',
      fun h ↦ hf₀nL (h ▸ hf')⟩, fun h ↦ h.elim (fun hf ↦ hf ▸ he_leaf) fun ⟨hfL, hne⟩ ↦ ?_⟩
    by_contra hnot
    exact hne (Set.mem_singleton_iff.mp (hinc_x ▸
      Hypergraph.mem_incEdges_iff.mpr ⟨hfL.mem, (hkeep f hfL hnot).2.1⟩))
  · push Not at hdrop; refine Or.inl ?_
    ext f; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    exact ⟨fun hf' ↦ hf'.mem.elim Or.inl fun hfT ↦ Or.inr (hmono f hfT hf'),
      fun h ↦ h.elim (fun hf ↦ hf ▸ he_leaf) (hdrop f)⟩

private lemma isLinearTree_min_leafEdges {T : Hypergraph V} (hT : IsLinearTree T) :
    (T.size = 0 ↔ IsIsolatedVertex T) ∧
      (T.size = 1 → ∃ e, FormsLinearSimpleWalk T [e]) ∧
      min T.size 2 ≤ {f | IsLeafEdge T f}.ncard := by
  induction hT with
  | isolated v => simp [Hypergraph.trivialOn_size]
  | @addEdge T₀ e hT₀ hef heE hnc ih =>
    have hfin₀ := T₀.finite_edgeSet_of_finite_vertexSet hT₀.finite_vertexSet
    have hsize : (addTreeEdge T₀ e).size = T₀.size + 1 := by
      rw [Hypergraph.size_def, addTreeEdge_edgeSet, Set.ncard_insert_of_notMem heE hfin₀,
        Hypergraph.size_def]
    have hfinL₀ : {f | IsLeafEdge T₀ f}.Finite := hfin₀.subset fun _ h ↦ IsLeafEdge.mem h
    have he_notL : e ∉ {f | IsLeafEdge T₀ f} := fun h ↦ heE (IsLeafEdge.mem h)
    refine ⟨⟨by omega, fun ⟨_, _, hE⟩ ↦
        False.elim (Set.notMem_empty e (hE ▸ Set.mem_insert e E(T₀)))⟩, fun h1 ↦ ?_, ?_⟩
    · obtain ⟨v, hVT₀, hET₀⟩ := ih.1.mp (by omega)
      obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hnc
      have hx_mem : x ∈ e ∧ x ∈ V(T₀) := (Set.mem_inter_iff _ _ _).mp (hx ▸ Set.mem_singleton x)
      obtain rfl : x = v := Set.mem_singleton_iff.mp (hVT₀ ▸ hx_mem.2)
      refine ⟨e, by simp, by simp, fun f hf ↦ List.mem_singleton.mp hf ▸ ⟨hef, ⟨x, hx_mem.1⟩⟩, ?_,
        by rw [addTreeEdge_edgeSet, hET₀]; ext; simp, fun i hi ↦ by simp at hi,
        fun i j hi hj hij ↦ by simp at hi hj; omega⟩
      rw [addTreeEdge_vertexSet, hVT₀, Set.singleton_union, Set.insert_eq_of_mem hx_mem.1]; simp
    · rcases addTreeEdge_leafEdges_step hT₀.finite_vertexSet heE hnc with
        hins | ⟨_, f₀, hf₀L, hs, -⟩
      · rw [hins, Set.ncard_insert_of_notMem he_notL hfinL₀]; have := ih.2.2; omega
      · have hf₀_mem : f₀ ∈ {f | IsLeafEdge T₀ f} := hf₀L
        rw [hs, Set.ncard_insert_of_notMem (fun h ↦ he_notL (Set.mem_sdiff_singleton.mp h).1)
            hfinL₀.sdiff,
          Set.ncard_sdiff_singleton_of_mem hf₀_mem,
          Nat.sub_add_cancel ((Set.ncard_pos hfinL₀).mpr ⟨f₀, hf₀_mem⟩)]
        have := ih.2.2; omega

/-- Proposition `\ref{prop:leafedge}` (zero leaf-edges). -/
theorem prop_leafedge_zero {T : Hypergraph V} (hT : IsLinearTree T)
    (h0 : ∀ e, ¬ IsLeafEdge T e) : IsIsolatedVertex T := by
  cases hT with
  | isolated v => exact isIsolatedVertex_trivialOn_singleton v
  | @addEdge T₀ e hT₀ _ heE hnc =>
    exact False.elim (h0 e (isLeafEdge_addTreeEdge_self hT₀.finite_vertexSet heE hnc))

/-- Proposition `\ref{prop:leafedge}` (one leaf-edge). -/
theorem prop_leafedge_one {T : Hypergraph V} (hT : IsLinearTree T) {e : Set V}
    (h1 : {f | IsLeafEdge T f} = {e}) : T.size = 1 := by
  have hcard : {f | IsLeafEdge T f}.ncard = 1 := by rw [h1]; exact Set.ncard_singleton e
  obtain ⟨h0_iff, _, hmin⟩ := isLinearTree_min_leafEdges hT
  have hnot0 : T.size ≠ 0 := fun h0 ↦ by
    obtain ⟨_, _, hE⟩ := h0_iff.mp h0
    have he : e ∈ {f | IsLeafEdge T f} := h1 ▸ Set.mem_singleton e
    exact Set.notMem_empty e (hE ▸ IsLeafEdge.mem he)
  omega

/-- Proposition `\ref{prop:leafedge}` (two leaf-edges). -/
theorem prop_leafedge_two {T : Hypergraph V} (hT : IsLinearTree T) {e e' : Set V}
    (hne : e ≠ e') (h2 : {f | IsLeafEdge T f} = {e, e'}) :
    ∃ es : List (Set V),
      FormsLinearSimpleWalk T es ∧ es.head? = some e ∧ es.getLast? = some e' := by
  have orient : ∀ {K : Hypergraph V} {es : List (Set V)} {a b u v : Set V},
      FormsLinearSimpleWalk K es → es.head? = some a → es.getLast? = some b → u ≠ v →
      ({u, v} : Set (Set V)) ⊆ {a, b} →
      ∃ es', FormsLinearSimpleWalk K es' ∧ es'.head? = some u ∧ es'.getLast? = some v := by
    intro K es a b u v hw hh hl huv hsub
    rcases hsub (Set.mem_insert u {v}) with rfl | rfl <;>
      rcases hsub (Set.mem_insert_of_mem u (Set.mem_singleton v)) with rfl | rfl
    · exact False.elim (huv rfl)
    · exact ⟨es, hw, hh, hl⟩
    · exact ⟨es.reverse, hw.reverse, List.head?_reverse.trans hl, List.getLast?_reverse.trans hh⟩
    · exact False.elim (huv rfl)
  induction hT generalizing e e' with
  | isolated v =>
    have hm : e ∈ {f | IsLeafEdge (Hypergraph.trivialOn {v}) f} := h2 ▸ Set.mem_insert e {e'}
    exact False.elim (IsLeafEdge.mem hm)
  | @addEdge T₀ e_new hT₀ hef heE hnc ih =>
    have hcardL' : {f | IsLeafEdge (addTreeEdge T₀ e_new) f}.ncard = 2 := by
      rw [h2, Set.ncard_pair hne]
    obtain ⟨h0_iff, h1_walk, hmin⟩ := isLinearTree_min_leafEdges hT₀
    have hfinL₀ : {f | IsLeafEdge T₀ f}.Finite :=
      (T₀.finite_edgeSet_of_finite_vertexSet hT₀.finite_vertexSet).subset fun _ h ↦
        IsLeafEdge.mem h
    have he_notL : e_new ∉ {f | IsLeafEdge T₀ f} := fun (h : IsLeafEdge T₀ e_new) ↦ heE h.mem
    have snoc : ∀ {es₀ : List (Set V)} {x : V} (hw₀ : FormsLinearSimpleWalk T₀ es₀),
        e_new ∩ V(T₀) = {x} →
        T₀.incEdges x =
          {es₀[es₀.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hw₀.ne_nil) Nat.one_pos)} →
        FormsLinearSimpleWalk (addTreeEdge T₀ e_new) (es₀ ++ [e_new]) := by
      intro es₀ x hw₀ hx hinc_x
      have hx_mem : x ∈ e_new ∧ x ∈ V(T₀) :=
        (Set.mem_inter_iff _ _ _).mp (hx ▸ Set.mem_singleton x)
      have hw_new : FormsLinearSimpleWalk (walkHypergraph [e_new]) [e_new] :=
        ⟨by simp, by simp, fun f hf ↦ List.mem_singleton.mp hf ▸ ⟨hef, ⟨x, hx_mem.1⟩⟩,
          rfl, rfl, fun i hi ↦ by simp at hi, fun i j hi hj hij ↦ by simp at hi hj; omega⟩
      let f₀ :=
        es₀[es₀.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hw₀.ne_nil) Nat.one_pos)
      have hf₀_inc : f₀ ∈ T₀.incEdges x := hinc_x ▸ Set.mem_singleton f₀
      have hxf₀ := (Hypergraph.mem_incEdges_iff.mp hf₀_inc).2
      have hf₀E := (Hypergraph.mem_incEdges_iff.mp hf₀_inc).1
      refine formsLinearSimpleWalk_append hw₀ hw_new ?_ (by ext; simp [hw₀.2.2.2.2.1, or_comm])
        (fun h ↦ heE (by simp only [List.getElem_singleton] at h; rw [← h]; exact hf₀E)) ?_
        (fun i j hi hj hij ↦ ?_)
      · ext z; simp only [addTreeEdge_vertexSet, hw₀.2.2.2.1, Set.mem_union, Set.mem_sUnion,
          Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
        exact ⟨fun h ↦ h.elim (fun ⟨g, hg, hzg⟩ ↦ ⟨g, Or.inl hg, hzg⟩) fun hze ↦
            ⟨e_new, Or.inr rfl, hze⟩,
          fun ⟨g, hg, hzg⟩ ↦ hg.elim (fun hg' ↦ Or.inl ⟨g, hg', hzg⟩) fun hg' ↦ Or.inr (hg' ▸ hzg)⟩
      · simp only [List.getElem_singleton]
        have hf₀_inter : f₀ ∩ e_new = {x} := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hzf, hze⟩ ↦ Set.mem_singleton_iff.mp
            (hx ▸ ⟨hze, T₀.mem_vertexSet_of_mem_edgeSet hf₀E hzf⟩),
            fun hzx ↦ ⟨hzx ▸ hxf₀, hzx ▸ hx_mem.1⟩⟩
        rw [hf₀_inter, Set.ncard_singleton]
      · simp only [List.length_singleton] at hj; obtain rfl : j = 0 := by omega
        simp only [List.getElem_singleton, Set.disjoint_left]; intro z hzi hze
        have hzi_V := T₀.mem_vertexSet_of_mem_edgeSet (hw₀.2.2.2.2.1 ▸ List.getElem_mem hi) hzi
        obtain rfl : z = x := Set.mem_singleton_iff.mp (hx ▸ ⟨hze, hzi_V⟩)
        have hm : es₀[i] ∈ T₀.incEdges z :=
          Hypergraph.mem_incEdges_iff.mpr ⟨hw₀.2.2.2.2.1 ▸ List.getElem_mem hi, hzi⟩
        rw [hinc_x, Set.mem_singleton_iff] at hm
        exact hij ⟨(List.Nodup.getElem_inj_iff hw₀.2.1).mp hm, rfl⟩
    rcases addTreeEdge_leafEdges_step hT₀.finite_vertexSet heE hnc with
      hins | ⟨_, f₀, hf₀L, hs, x, hx, hinc⟩
    · have hcard₀ : {f | IsLeafEdge T₀ f}.ncard = 1 := by
        have := Set.ncard_insert_of_notMem he_notL hfinL₀; rw [← hins, hcardL'] at this; omega
      have hnot0 : T₀.size ≠ 0 := fun h0 ↦ by
        obtain ⟨_, _, hET₀⟩ := h0_iff.mp h0; obtain ⟨g, hg⟩ := Set.ncard_eq_one.mp hcard₀
        have hg' : g ∈ {f | IsLeafEdge T₀ f} := hg ▸ Set.mem_singleton g
        exact Set.notMem_empty g (hET₀ ▸ IsLeafEdge.mem hg')
      obtain ⟨e₁, hw₁⟩ := h1_walk (by omega)
      have hVT₀ : V(T₀) = e₁ := by simpa using hw₁.2.2.2.1
      have hET₀ : E(T₀) = {e₁} := by ext; simp [hw₁.2.2.2.2.1]
      obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hnc
      have hx_e₁ : x ∈ e₁ := hVT₀ ▸ ((Set.mem_inter_iff _ _ _).mp (hx ▸ Set.mem_singleton x)).2
      have hinc_x : T₀.incEdges x = {e₁} := by
        ext f; rw [Hypergraph.mem_incEdges_iff, hET₀, Set.mem_singleton_iff]
        exact ⟨And.left, fun hf ↦ ⟨hf, hf ▸ hx_e₁⟩⟩
      exact orient (snoc hw₁ hx (by simpa using hinc_x)) rfl rfl hne
        (h2 ▸ fun f (hf : IsLeafEdge _ f) ↦ by simpa [hET₀, or_comm] using hf.mem)
    · have hf₀_mem : f₀ ∈ {f | IsLeafEdge T₀ f} := hf₀L
      have hcard₀ : {f | IsLeafEdge T₀ f}.ncard = 2 := by
        have h1 := Set.ncard_insert_of_notMem (s := {f | IsLeafEdge T₀ f} \ {f₀}) (a := e_new)
          (fun h ↦ he_notL (Set.mem_sdiff_singleton.mp h).1) (hfinL₀.sdiff)
        have h2' := Set.ncard_sdiff_singleton_of_mem hf₀_mem
        have hpos := (Set.ncard_pos hfinL₀).mpr ⟨f₀, hf₀_mem⟩
        rw [← hs, hcardL'] at h1; omega
      obtain ⟨g, hg⟩ := Set.ncard_eq_one.mp
        (by rw [Set.ncard_sdiff_singleton_of_mem hf₀_mem, hcard₀])
      have hg_mem : g ∈ {f | IsLeafEdge T₀ f} \ {f₀} := hg ▸ Set.mem_singleton g
      have hL₀_eq : {f | IsLeafEdge T₀ f} = {g, f₀} := by
        ext f; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hf ↦ ?_, fun h ↦ h.elim (fun hf ↦ hf ▸ hg_mem.1) (fun hf ↦ hf ▸ hf₀L)⟩
        by_cases hff₀ : f = f₀; · exact Or.inr hff₀
        · exact Or.inl (Set.mem_singleton_iff.mp (hg ▸ ⟨hf, hff₀⟩))
      obtain ⟨es₀, hw₀, hhead₀, hlast₀⟩ := ih hg_mem.2 hL₀_eq
      have hlast_idx :
          es₀[es₀.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hw₀.ne_nil) Nat.one_pos) =
            f₀ := by
        rw [List.getLast?_eq_some_getLast hw₀.1, Option.some.injEq,
          List.getLast_eq_getElem] at hlast₀; exact hlast₀
      exact orient (a := g) (b := e_new) (snoc hw₀ hx (hlast_idx.symm ▸ hinc))
        (by rwa [List.head?_append_of_ne_nil (l₁ := es₀) (l₂ := [e_new]) hw₀.1]) (by simp) hne
        (by
          rw [← h2, hs, hg]; intro f hf
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf ⊢
          rcases hf with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl)

end WalksAndTrees

end Papers.arxiv_2503_21672
