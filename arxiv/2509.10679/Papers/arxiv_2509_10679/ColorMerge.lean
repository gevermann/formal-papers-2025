module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keevash, Peleg Michaeli, "A
   generalised Ramsey--Turán problem for matchings", arXiv:2509.10679 (v1),
   https://arxiv.org/abs/2509.10679. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10679.Decycle

/-!
# Coloured Graph Merging

Formalizes coloured graph merging and Lemma 3.8 (`lem:merge:clr`, Merging in coloured graphs) from
Peter Keevash and Peleg Michaeli, *"A generalised Ramsey–Turán problem for matchings"*
(`arXiv:2509.10679v1`, `monomatch.tex:2176-2256`), under standard Lean axioms:

- `mergeColor`: replaces colour `j` of `G` by `dMerge (G.color j) L w K`, leaving `G.uncolored`,
  `G.theta`, and all other colours unchanged (`monomatch.tex:2182`);
- `mergeColor_isProper`, `mergeColor_nontrivialComps`, `mergeColor_isHyperforest`, and
  `copyCount_le_mergeColor`: component, hyperforest, and clique-count preservation lemmas;
- `lem_mergeColor`: all six conclusions of Lemma 3.8 (`lem:merge:clr`), together with the strict
  decrease of `(nontrivialComps G).card` used in the peeling termination argument.
-/

public section

namespace Papers.arxiv_2509_10679

open SimpleGraph Finset
open scoped BigOperators

/-! ### 1. Coloured Merging Operation (`monomatch.tex:2182`) -/

/-- Coloured graph merging (`monomatch.tex:2182`): replaces colour `j` of `G` with
`dMerge (G.color j) L w K`, leaving `G.uncolored`, `G.theta`, and all other colours unchanged. -/
def mergeColor {V : Type*} {q : ℕ} (G : PartialMultiColoring V q) (j : Fin q)
    (L : Finset V) (w : V) (K : Finset V) : PartialMultiColoring V q where
  uncolored := G.uncolored
  color := Function.update G.color j (dMerge (G.color j) L w K)
  theta := G.theta

theorem mergeColor_def {V : Type*} {q : ℕ} (G : PartialMultiColoring V q) (j : Fin q)
    (L : Finset V) (w : V) (K : Finset V) :
    mergeColor G j L w K =
      ⟨G.uncolored, Function.update G.color j (dMerge (G.color j) L w K), G.theta⟩ := by
  rw [mergeColor]

@[simp, grind =] theorem mergeColor_uncolored {V : Type*} {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L : Finset V) (w : V) (K : Finset V) :
    (mergeColor G j L w K).uncolored = G.uncolored := by rw [mergeColor_def]

@[simp, grind =] theorem mergeColor_theta {V : Type*} {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L : Finset V) (w : V) (K : Finset V) :
    (mergeColor G j L w K).theta = G.theta := by rw [mergeColor_def]

theorem mergeColor_color {V : Type*} {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L : Finset V) (w : V) (K : Finset V) :
    (mergeColor G j L w K).color = Function.update G.color j (dMerge (G.color j) L w K) := by
  rw [mergeColor_def]

@[simp, grind =] theorem mergeColor_color_self {V : Type*} {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L : Finset V) (w : V) (K : Finset V) :
    (mergeColor G j L w K).color j = dMerge (G.color j) L w K := by
  rw [mergeColor_color, Function.update_self]

@[simp, grind =] theorem mergeColor_color_of_ne {V : Type*} {q : ℕ}
    {G : PartialMultiColoring V q} {j i : Fin q} {L : Finset V} {w : V} {K : Finset V}
    (hij : i ≠ j) :
    (mergeColor G j L w K).color i = G.color i := by
  rw [mergeColor_color, Function.update_of_ne hij]

/-! ### 2. Properness, Nontrivial Components, and Hyperforest Preservation -/

private lemma disjoint_theta_of_mem_geComps {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) {j : Fin q} {C : Finset V}
    (hC : C ∈ geComps (G.color j)) (hC2 : 2 ≤ C.card) :
    Disjoint G.theta C := by
  classical
  set S : Finset V := univ \ G.theta
  have hiso : ∀ ⦃x y : V⦄, (G.color j).Adj x y → x ∈ S ∧ y ∈ S := fun x y hxy ↦
    let ⟨hx, hy⟩ := hprop.adj_color_notMem_theta hxy
    ⟨mem_sdiff.mpr ⟨mem_univ x, hx⟩, mem_sdiff.mpr ⟨mem_univ y, hy⟩⟩
  have hC' : C ∈ (geComps (G.color j)).filter (fun K ↦ 2 ≤ K.card) := mem_filter.mpr ⟨hC, hC2⟩
  rw [filter_card_ge_two_geComps_eq_of_adj_mem hiso, mem_filter] at hC'
  have hsub := (((G.color j).gallaiEdmondsComps_props S).1 C hC'.1).2.1.trans
    ((G.color j).gallaiEdmondsD_subset S)
  exact Finset.disjoint_left.mpr fun v hvθ hvC ↦ (mem_sdiff.mp (hsub hvC)).2 hvθ

private lemma linkVert_mem_comp {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} {j : Fin q} {L : Finset V}
    (hL : L ∈ geComps (G.color j)) (hL2 : 2 ≤ L.card)
    (heL : ((cliqueHypergraph G).inc (some (j, L))).Nonempty)
    {w : V} (hw : w = linkVert (cliqueHypergraph G) (some (j, L)) heL) :
    w ∈ L := by
  have hpL : (j, L) ∈ nontrivialComps G := mem_nontrivialComps.mpr ⟨hL, hL2⟩
  have hmem := linkVert_mem (cliqueHypergraph G) (some (j, L)) heL
  rwa [← hw, cliqueHypergraph_inc_some_of_mem hpL] at hmem

private lemma card_cliqueHypergraph_edges_of_nonempty {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} (hne : (nontrivialComps G).Nonempty) :
    (cliqueHypergraph G).edges.card = (nontrivialComps G).card := by
  classical
  have hedges : (cliqueHypergraph G).edges = (nontrivialComps G).image some := by
    ext e
    cases e with
    | none => simp [hne]
    | some p => simp [mem_image]
  rw [hedges, card_image_of_injective _ (Option.some_injective _)]

private lemma merge_comp_notMem_nontrivialComps {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} {j : Fin q} {L K : Finset V}
    (hL : L ∈ geComps (G.color j)) (hK : K ∈ geComps (G.color j)) (hne : L ≠ K)
    (hL2 : 2 ≤ L.card) (hK2 : 2 ≤ K.card) {w : V} (hwL : w ∈ L) :
    (j, L.erase w ∪ K) ∉ nontrivialComps G := by
  intro hmem
  obtain ⟨hcomp, _⟩ := mem_nontrivialComps.mp hmem
  have hprops := geComps_props (G.color j)
  have hLK_disj : Disjoint L K := hprops.2.2.1 hL hK hne
  have hL'K_disj : Disjoint (L.erase w) K := hLK_disj.mono_left (erase_subset _ _)
  obtain ⟨k, hk⟩ := card_pos.mp (by omega : 0 < K.card)
  have heq : L.erase w ∪ K = K := by_contra fun hne' ↦
    Finset.disjoint_left.mp (hprops.2.2.1 hcomp hK hne') (mem_union_right _ hk) hk
  have hL'_pos : 0 < (L.erase w).card := by
    have := card_erase_add_one hwL
    omega
  obtain ⟨x, hx⟩ := card_pos.mp hL'_pos
  exact Finset.disjoint_left.mp hL'K_disj hx (heq ▸ mem_union_left _ hx)

/-- Coloured merging of two nontrivial components `L, K` of the same colour preserves
properness. -/
theorem mergeColor_isProper {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) (j : Fin q) {L K : Finset V}
    (hL : L ∈ geComps (G.color j)) (hK : K ∈ geComps (G.color j))
    (hL2 : 2 ≤ L.card) (hK2 : 2 ≤ K.card) (w : V) :
    IsProper (mergeColor G j L w K) := by
  have hdisjL := disjoint_theta_of_mem_geComps hprop hL hL2
  have hdisjK := disjoint_theta_of_mem_geComps hprop hK hK2
  rw [isProper_iff_uncolored_eq_starGraph]
  refine ⟨by rw [mergeColor_uncolored, mergeColor_theta]; exact hprop.uncolored_eq_starGraph, ?_⟩
  intro i u v ⟨h0, hi⟩
  rw [mergeColor_uncolored] at h0
  by_cases hij : i = j
  · subst hij
    rw [mergeColor_color_self, dMerge_adj] at hi
    have hθ : u ∈ G.theta ∨ v ∈ G.theta :=
      (starGraph_adj.mp (hprop.uncolored_eq_starGraph ▸ h0)).2
    rcases hi.2 with ⟨⟨huL, _⟩, hvK⟩ | ⟨⟨hvL, _⟩, huK⟩ | ⟨hGj, _⟩
    · exact hθ.elim (fun hu ↦ Finset.disjoint_left.mp hdisjL hu huL)
        (fun hv ↦ Finset.disjoint_left.mp hdisjK hv hvK)
    · exact hθ.elim (fun hu ↦ Finset.disjoint_left.mp hdisjK hu huK)
        (fun hv ↦ Finset.disjoint_left.mp hdisjL hv hvL)
    · exact (isProper_iff_uncolored_eq_starGraph.mp hprop).2 i u v ⟨h0, hGj⟩
  · rw [mergeColor_color_of_ne hij] at hi
    exact (isProper_iff_uncolored_eq_starGraph.mp hprop).2 i u v ⟨h0, hi⟩

/-- Exact update of `nontrivialComps` under `mergeColor`. -/
theorem mergeColor_nontrivialComps {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} {j : Fin q} (hDj : IsDComplete (G.color j))
    {L K : Finset V} (hL : L ∈ geComps (G.color j)) (hK : K ∈ geComps (G.color j))
    (hne : L ≠ K) (hK2 : 2 ≤ K.card) {w : V} (hwL : w ∈ L) :
    nontrivialComps (mergeColor G j L w K) =
      insert (j, L.erase w ∪ K) (((nontrivialComps G).erase (j, L)).erase (j, K)) := by
  have hdMerge := lem_dMerge hDj hL hK hne hwL
  have hLK2 : 2 ≤ (L.erase w ∪ K).card :=
    hK2.trans (card_le_card subset_union_right)
  ext ⟨i, C⟩
  by_cases hij : i = j
  · subst hij
    simp only [mem_nontrivialComps, mergeColor_color_self, hdMerge.2.2.2.2.1,
      mem_insert, mem_erase, ne_eq, Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨rfl | rfl | ⟨hCK, hCL, hC⟩, hC2⟩
      · simp at hC2
      · exact Or.inl rfl
      · exact Or.inr ⟨hCK, hCL, hC, hC2⟩
    · rintro (rfl | ⟨hCK, hCL, hC, hC2⟩)
      · exact ⟨Or.inr (Or.inl rfl), hLK2⟩
      · exact ⟨Or.inr (Or.inr ⟨hCK, hCL, hC⟩), hC2⟩
  · simp only [mem_nontrivialComps, mergeColor_color_of_ne hij, mem_insert, mem_erase,
      Prod.mk.injEq, hij, false_and, false_or, ne_eq, not_false_eq_true, true_and]

/-- Merging two nontrivial components of colour `j` decreases `(nontrivialComps G).card`
by `1`. -/
theorem card_mergeColor_nontrivialComps {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} {j : Fin q} (hDj : IsDComplete (G.color j))
    {L K : Finset V} (hL : L ∈ geComps (G.color j)) (hK : K ∈ geComps (G.color j))
    (hne : L ≠ K) (hL2 : 2 ≤ L.card) (hK2 : 2 ≤ K.card) {w : V} (hwL : w ∈ L) :
    (nontrivialComps (mergeColor G j L w K)).Nonempty ∧
      (nontrivialComps (mergeColor G j L w K)).card + 1 = (nontrivialComps G).card := by
  classical
  have hpL : (j, L) ∈ nontrivialComps G := mem_nontrivialComps.mpr ⟨hL, hL2⟩
  have hpK : (j, K) ∈ nontrivialComps G := mem_nontrivialComps.mpr ⟨hK, hK2⟩
  have hp_ne : (j, K) ≠ (j, L) := fun h ↦ hne (Prod.ext_iff.mp h).2.symm
  have hnt := mergeColor_nontrivialComps hDj hL hK hne hK2 hwL
  have hnot : (j, L.erase w ∪ K) ∉ ((nontrivialComps G).erase (j, L)).erase (j, K) :=
    fun h ↦ merge_comp_notMem_nontrivialComps hL hK hne hL2 hK2 hwL
      (erase_subset _ _ (erase_subset _ _ h))
  refine ⟨⟨(j, L.erase w ∪ K), hnt ▸ mem_insert_self _ _⟩, ?_⟩
  rw [hnt, card_insert_of_notMem hnot,
    card_erase_of_mem (mem_erase.mpr ⟨hp_ne, hpK⟩), card_erase_of_mem hpL]
  have h2 : 2 ≤ (nontrivialComps G).card := one_lt_card.mpr ⟨_, hpL, _, hpK, hp_ne.symm⟩
  omega

/-- Coloured merging of a leaf component `L` into `K ≠ L` of the same colour preserves
`IsHyperforest (cliqueHypergraph _)`. -/
theorem mergeColor_isHyperforest {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} (hacyc : IsDAcyclic G) (j : Fin q) {L K : Finset V}
    (hL : L ∈ geComps (G.color j)) (hK : K ∈ geComps (G.color j)) (hne : L ≠ K)
    (hL2 : 2 ≤ L.card) (hK2 : 2 ≤ K.card)
    (hleaf : IsLeafEdge (cliqueHypergraph G) (some (j, L)))
    (heL : ((cliqueHypergraph G).inc (some (j, L))).Nonempty)
    {w : V} (hw : w = linkVert (cliqueHypergraph G) (some (j, L)) heL) :
    IsHyperforest (cliqueHypergraph (mergeColor G j L w K)) := by
  classical
  set G' := mergeColor G j L w K
  obtain ⟨hDmc, hhf⟩ := isDAcyclic_iff.mp hacyc
  have hDj : IsDComplete (G.color j) := (isDCompleteMC_iff.mp hDmc) j
  have hwL : w ∈ L := linkVert_mem_comp hL hL2 heL hw
  have hpL : (j, L) ∈ nontrivialComps G := mem_nontrivialComps.mpr ⟨hL, hL2⟩
  have hpK : (j, K) ∈ nontrivialComps G := mem_nontrivialComps.mpr ⟨hK, hK2⟩
  have heK_mem : some (j, K) ∈ (cliqueHypergraph G).edges :=
    mem_cliqueHypergraph_edges_some.mpr hpK
  have hne_e : some (j, L) ≠ some (j, K) :=
    fun h ↦ hne (Prod.ext_iff.mp (Option.some.inj h)).2
  let H₀ := mergeLeafEdge (cliqueHypergraph G) (some (j, L)) (some (j, K)) heL
  have hH₀ : IsHyperforest H₀ := hhf.mergeLeafEdge hleaf heL
  have hnt := mergeColor_nontrivialComps hDj hL hK hne hK2 hwL
  have hne' : (nontrivialComps G').Nonempty := ⟨(j, L.erase w ∪ K), hnt ▸ mem_insert_self _ _⟩
  have hnot_K : (j, K) ∉ nontrivialComps G' := by
    intro hmem
    rw [hnt, mem_insert] at hmem
    rcases hmem with heq | hrest
    · have hL'K_eq : L.erase w ∪ K = K := (Prod.ext_iff.mp heq).2.symm
      have hprops := geComps_props (G.color j)
      have hL'K_disj : Disjoint (L.erase w) K :=
        (hprops.2.2.1 hL hK hne).mono_left (erase_subset _ _)
      have hL'_pos : 0 < (L.erase w).card := by have := card_erase_add_one hwL; omega
      obtain ⟨x, hx⟩ := card_pos.mp hL'_pos
      exact Finset.disjoint_left.mp hL'K_disj hx (hL'K_eq ▸ mem_union_left _ hx)
    · exact (mem_erase.mp hrest).1 rfl
  let fVal : Option (Fin q × Finset V) → Option (Fin q × Finset V) := fun e ↦
    if e = some (j, L.erase w ∪ K) then some (j, K) else e
  have hf_mem : ∀ e ∈ (cliqueHypergraph G').edges, fVal e ∈ H₀.edges := by
    intro e he
    cases e with
    | none => exact absurd hne' (mem_cliqueHypergraph_edges_none.mp he).1
    | some p =>
      have hp : p ∈ nontrivialComps G' := mem_cliqueHypergraph_edges_some.mp he
      dsimp only [fVal]
      split_ifs with hpeq
      · exact mem_mergeLeafEdge_edges_iff.mpr ⟨hne_e.symm, heK_mem⟩
      · have hp' : p ∈ ((nontrivialComps G).erase (j, L)).erase (j, K) :=
          (mem_insert.mp (hnt ▸ hp)).resolve_left fun h ↦ hpeq (congrArg some h)
        exact mem_mergeLeafEdge_edges_iff.mpr ⟨fun h ↦ (mem_erase.mp (mem_erase.mp hp').2).1
          (Option.some.inj h), mem_cliqueHypergraph_edges_some.mpr
            (erase_subset _ _ (erase_subset _ _ hp'))⟩
  let f : (cliqueHypergraph G').edges → H₀.edges := fun e ↦ ⟨fVal e.1, hf_mem e.1 e.2⟩
  refine hH₀.of_injective_inc_subset f ?_ ?_
  · intro e₁ e₂ heq
    have hval : fVal e₁.1 = fVal e₂.1 := Subtype.mk.inj heq
    dsimp only [fVal] at hval
    split_ifs at hval with h1 h2
    · exact Subtype.ext (h1.trans h2.symm)
    · exact absurd (mem_cliqueHypergraph_edges_some.mp (hval ▸ e₂.2)) hnot_K
    · exact absurd (mem_cliqueHypergraph_edges_some.mp (hval.symm ▸ e₁.2)) hnot_K
    · exact Subtype.ext hval
  · intro e v hv
    cases he_eq : e.1 with
    | none => exact absurd hne' (mem_cliqueHypergraph_edges_none.mp (he_eq ▸ e.2)).1
    | some p =>
      have hp : p ∈ nontrivialComps G' := mem_cliqueHypergraph_edges_some.mp (he_eq ▸ e.2)
      have hv_p : v ∈ p.2 := by
        rwa [← cliqueHypergraph_inc_some_of_mem hp, ← he_eq]
      dsimp only [f, fVal]
      rw [he_eq]
      split_ifs with hpeq
      · have hpeq' : p = (j, L.erase w ∪ K) := Option.some.inj hpeq
        rw [hpeq'] at hv_p
        rw [mergeLeafEdge_inc_second heL heK_mem hne_e, cliqueHypergraph_inc_some_of_mem hpK,
          cliqueHypergraph_inc_some_of_mem hpL, ← hw]
        exact union_comm (L.erase w) K ▸ hv_p
      · have hp' : p ∈ ((nontrivialComps G).erase (j, L)).erase (j, K) :=
          (mem_insert.mp (hnt ▸ hp)).resolve_left fun h ↦ hpeq (congrArg some h)
        have hneL : some p ≠ some (j, L) :=
          fun h ↦ (mem_erase.mp (mem_erase.mp hp').2).1 (Option.some.inj h)
        have hneK : some p ≠ some (j, K) := fun h ↦ (mem_erase.mp hp').1 (Option.some.inj h)
        rw [mergeLeafEdge_inc_of_ne heL hneL hneK,
          cliqueHypergraph_inc_some_of_mem (erase_subset _ _ (erase_subset _ _ hp'))]
        exact hv_p

/-! ### 3. Clique-Count Monotonicity (`m_ℓ(G) ≤ m_ℓ(G')`) -/

private lemma adj_color_mem_of_mem_erase_linkVert {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} (hacyc : IsDAcyclic G) {j : Fin q} {L : Finset V}
    (hL : L ∈ geComps (G.color j)) (hL2 : 2 ≤ L.card)
    (hleaf : IsLeafEdge (cliqueHypergraph G) (some (j, L)))
    (heL : ((cliqueHypergraph G).inc (some (j, L))).Nonempty)
    {w : V} (hw : w = linkVert (cliqueHypergraph G) (some (j, L)) heL)
    {i : Fin q} {v u : V} (hv : v ∈ L.erase w) (hadj : (G.color i).Adj v u) :
    i = j ∧ u ∈ L := by
  have hDi : IsDComplete (G.color i) := (isDCompleteMC_iff.mp (isDAcyclic_iff.mp hacyc).1) i
  have hst := isDComplete_iff.mp hDi
  have hprops := geComps_props (G.color i)
  obtain ⟨C, hC, hvC⟩ := mem_biUnion.mp (hprops.2.2.2 ▸ hst.2.2.1.symm ▸ mem_univ v)
  have huC : u ∈ C := hprops.2.1 C hC v hvC u (hst.2.2.1.symm ▸ mem_univ u) hadj
  have hC2 : 2 ≤ C.card := one_lt_card.mpr ⟨v, hvC, u, huC, hadj.ne⟩
  have hpC : (i, C) ∈ nontrivialComps G := mem_nontrivialComps.mpr ⟨hC, hC2⟩
  have hpL : (j, L) ∈ nontrivialComps G := mem_nontrivialComps.mpr ⟨hL, hL2⟩
  have heq : some (i, C) = some (j, L) := by
    by_contra hne_e
    have hdisj := disjoint_erase_linkVert_of_ne heL hleaf hne_e
    rw [cliqueHypergraph_inc_some_of_mem hpL, cliqueHypergraph_inc_some_of_mem hpC, ← hw] at hdisj
    exact Finset.disjoint_left.mp hdisj hv hvC
  have hij : i = j := (Prod.ext_iff.mp (Option.some.inj heq)).1
  have hCL : C = L := (Prod.ext_iff.mp (Option.some.inj heq)).2
  exact ⟨hij, hCL ▸ huC⟩

private lemma adj_underlyingGraph_mem_of_mem_erase_linkVert {V : Type*} [Fintype V]
    [DecidableEq V] {q : ℕ} {G : PartialMultiColoring V q} (hprop : IsProper G)
    (hacyc : IsDAcyclic G) {j : Fin q} {L : Finset V} (hL : L ∈ geComps (G.color j))
    (hL2 : 2 ≤ L.card) (hleaf : IsLeafEdge (cliqueHypergraph G) (some (j, L)))
    (heL : ((cliqueHypergraph G).inc (some (j, L))).Nonempty)
    {w : V} (hw : w = linkVert (cliqueHypergraph G) (some (j, L)) heL)
    {v u : V} (hv : v ∈ L.erase w) (hadj : (underlyingGraph G).Adj v u) :
    u ∈ G.theta ∪ L := by
  rcases underlyingGraph_adj.mp hadj with h0 | ⟨i, hi⟩
  · have hθ := (starGraph_adj.mp (hprop.uncolored_eq_starGraph ▸ h0)).2
    have hdisj := disjoint_theta_of_mem_geComps hprop hL hL2
    exact mem_union_left _
      (hθ.resolve_left fun hvθ ↦ Finset.disjoint_left.mp hdisj hvθ (erase_subset _ _ hv))
  · exact mem_union_right _
      (adj_color_mem_of_mem_erase_linkVert hacyc hL hL2 hleaf heL hw hv hi).2

private lemma edge_lost_of_underlyingGraph_mergeColor {V : Type*} [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} {j : Fin q} {L K : Finset V} {w a b : V}
    (hadj : (underlyingGraph G).Adj a b)
    (hnadj : ¬ (underlyingGraph (mergeColor G j L w K)).Adj a b) :
    (a = w ∧ b ∈ L.erase w) ∨ (b = w ∧ a ∈ L.erase w) := by
  rcases underlyingGraph_adj.mp hadj with h0 | ⟨i, hi⟩
  · exact False.elim (hnadj (underlyingGraph_adj.mpr (Or.inl (by simp [h0]))))
  · by_cases hij : i = j
    · subst hij
      have hdm : ¬ (dMerge (G.color i) L w K).Adj a b := fun hd ↦
        hnadj (underlyingGraph_adj.mpr (Or.inr ⟨i, by rw [mergeColor_color_self]; exact hd⟩))
      rw [dMerge_adj] at hdm
      by_contra hnot
      refine hdm ⟨hi.ne, Or.inr (Or.inr ⟨hi, ?_⟩)⟩
      rintro (⟨rfl, hbL, hbw⟩ | ⟨rfl, haL, haw⟩)
      · exact hnot (Or.inl ⟨rfl, mem_erase.mpr ⟨hbw, hbL⟩⟩)
      · exact hnot (Or.inr ⟨rfl, mem_erase.mpr ⟨haw, haL⟩⟩)
    · exact False.elim (hnadj (underlyingGraph_adj.mpr
        (Or.inr ⟨i, by simp [mergeColor_color_of_ne hij, hi]⟩)))

private lemma mem_loss_of_mem_cliqueFinset_of_mem_erase_linkVert {V : Type*} [Fintype V]
    [DecidableEq V] {q : ℕ} {G : PartialMultiColoring V q}
    [DecidableRel (underlyingGraph G).Adj] (hprop : IsProper G) (hacyc : IsDAcyclic G)
    {j : Fin q} {L : Finset V} (hL : L ∈ geComps (G.color j))
    (hL2 : 2 ≤ L.card) (hleaf : IsLeafEdge (cliqueHypergraph G) (some (j, L)))
    (heL : ((cliqueHypergraph G).inc (some (j, L))).Nonempty)
    {w : V} (hw : w = linkVert (cliqueHypergraph G) (some (j, L)) heL)
    {ℓ : ℕ} {R : Finset V} (hR : R ∈ (underlyingGraph G).cliqueFinset ℓ)
    {v : V} (hvR : v ∈ R) (hvL' : v ∈ L.erase w) :
    R ∈ (G.theta ∪ L).powersetCard ℓ \ (insert w G.theta).powersetCard ℓ := by
  rw [mem_cliqueFinset_iff, isNClique_iff] at hR
  have hsub : R ⊆ G.theta ∪ L := by
    intro u huR
    by_cases huv : u = v
    · exact huv ▸ mem_union_right _ (erase_subset _ _ hvL')
    · exact adj_underlyingGraph_mem_of_mem_erase_linkVert hprop hacyc hL hL2 hleaf heL hw hvL'
        (hR.1 hvR huR fun h ↦ huv h.symm)
  have hnot : R ∉ (insert w G.theta).powersetCard ℓ := by
    intro hmem
    have hdisj := disjoint_theta_of_mem_geComps hprop hL hL2
    rcases mem_insert.mp ((mem_powersetCard.mp hmem).1 hvR) with hvw | hvθ
    · exact (mem_erase.mp hvL').1 hvw
    · exact Finset.disjoint_left.mp hdisj hvθ (erase_subset _ _ hvL')
  exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hsub, hR.2⟩, hnot⟩

/-- Coloured merging does not decrease the unlabelled $K_\ell$ copy count
(`monomatch.tex:2228`). -/
theorem copyCount_le_mergeColor {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) (hacyc : IsDAcyclic G) (j : Fin q)
    {L K : Finset V} (hL : L ∈ geComps (G.color j)) (hK : K ∈ geComps (G.color j))
    (hne : L ≠ K) (hL2 : 2 ≤ L.card) (hK2 : 2 ≤ K.card)
    (hleaf : IsLeafEdge (cliqueHypergraph G) (some (j, L)))
    (heL : ((cliqueHypergraph G).inc (some (j, L))).Nonempty)
    {w : V} (hw : w = linkVert (cliqueHypergraph G) (some (j, L)) heL) (ℓ : ℕ) :
    G.copyCount ℓ ≤ (mergeColor G j L w K).copyCount ℓ := by
  classical
  let G' := mergeColor G j L w K
  let H := underlyingGraph G
  let H' := underlyingGraph G'
  let Y := G.theta
  let L' := L.erase w
  let Loss := (Y ∪ L).powersetCard ℓ \ (insert w Y).powersetCard ℓ
  let Base := H.cliqueFinset ℓ \ Loss
  let Gain := (Y ∪ K ∪ L').powersetCard ℓ \ (Y ∪ K).powersetCard ℓ
  have hDj : IsDComplete (G.color j) := (isDCompleteMC_iff.mp (isDAcyclic_iff.mp hacyc).1) j
  have hwL : w ∈ L := linkVert_mem_comp hL hL2 heL hw
  have hdMerge := lem_dMerge hDj hL hK hne hwL
  have hdisjYL : Disjoint Y L := disjoint_theta_of_mem_geComps hprop hL hL2
  have hdisjYK : Disjoint Y K := disjoint_theta_of_mem_geComps hprop hK hK2
  have hdisjLK : Disjoint L K := (geComps_props (G.color j)).2.2.1 hL hK hne
  have hdisjYL' : Disjoint Y L' := hdisjYL.mono_right (erase_subset _ _)
  have hdisjKL' : Disjoint K L' := hdisjLK.symm.mono_right (erase_subset _ _)
  have hcov : H.cliqueFinset ℓ ⊆ Base ∪ Loss := fun R hR ↦
    if hRL : R ∈ Loss then mem_union_right _ hRL else mem_union_left _ (mem_sdiff.mpr ⟨hR, hRL⟩)
  have hBase_sub : Base ⊆ H'.cliqueFinset ℓ := by
    intro R hR
    obtain ⟨hRH, hnotLoss⟩ := mem_sdiff.mp hR
    have hR_orig := hRH
    rw [mem_cliqueFinset_iff, isNClique_iff] at hRH ⊢
    refine ⟨fun a ha b hb hab ↦ ?_, hRH.2⟩
    by_contra hnadj
    have hlost := edge_lost_of_underlyingGraph_mergeColor (hRH.1 ha hb hab) hnadj
    rcases hlost with ⟨_, hbL'⟩ | ⟨_, haL'⟩
    · exact hnotLoss (mem_loss_of_mem_cliqueFinset_of_mem_erase_linkVert
        hprop hacyc hL hL2 hleaf heL hw hR_orig hb hbL')
    · exact hnotLoss (mem_loss_of_mem_cliqueFinset_of_mem_erase_linkVert
        hprop hacyc hL hL2 hleaf heL hw hR_orig ha haL')
  have hGain_sub : Gain ⊆ H'.cliqueFinset ℓ := by
    intro R hR
    obtain ⟨hsub_card, hcard⟩ := mem_powersetCard.mp (mem_sdiff.mp hR).1
    rw [mem_cliqueFinset_iff, isNClique_iff]
    refine ⟨fun u hu v hv huv ↦ ?_, hcard⟩
    have huU := hsub_card hu
    have hvU := hsub_card hv
    rw [underlyingGraph_adj]
    by_cases hθ : u ∈ Y ∨ v ∈ Y
    · refine Or.inl ?_
      rw [mergeColor_uncolored, hprop.uncolored_eq_starGraph, starGraph_adj]
      exact ⟨huv, hθ⟩
    · push Not at hθ
      have hcliq : (G'.color j).IsClique ((L' ∪ K : Finset V) : Set V) := by
        rw [mergeColor_color_self]
        exact ((isDComplete_iff.mp hdMerge.1).2.2.2 (L' ∪ K)
          (hdMerge.2.2.2.2.1 ▸ mem_insert_of_mem (mem_insert_self _ _))).1
      have huLK : u ∈ L' ∪ K := by
        rcases mem_union.mp huU with huYK | huL'
        · exact mem_union_right _ ((mem_union.mp huYK).resolve_left hθ.1)
        · exact mem_union_left _ huL'
      have hvLK : v ∈ L' ∪ K := by
        rcases mem_union.mp hvU with hvYK | hvL'
        · exact mem_union_right _ ((mem_union.mp hvYK).resolve_left hθ.2)
        · exact mem_union_left _ hvL'
      exact Or.inr ⟨j, hcliq huLK hvLK huv⟩
  have hdisj_BG : Disjoint Base Gain := by
    refine Finset.disjoint_left.mpr fun R hRB hRG ↦ ?_
    obtain ⟨hRH, hnotLoss⟩ := mem_sdiff.mp hRB
    obtain ⟨hRG1, hRG2⟩ := mem_sdiff.mp hRG
    obtain ⟨hsub_card, hcard⟩ := mem_powersetCard.mp hRG1
    have hnotsub : ¬ R ⊆ Y ∪ K := fun hsub ↦ hRG2 (mem_powersetCard.mpr ⟨hsub, hcard⟩)
    obtain ⟨v, hvR, hvYK⟩ := Finset.not_subset.mp hnotsub
    have hvL' : v ∈ L' := (mem_union.mp (hsub_card hvR)).resolve_left hvYK
    exact hnotLoss (mem_loss_of_mem_cliqueFinset_of_mem_erase_linkVert
      hprop hacyc hL hL2 hleaf heL hw hRH hvR hvL')
  have hLoss_le_Gain : Loss.card ≤ Gain.card := by
    have hsub1 : (insert w Y).powersetCard ℓ ⊆ (Y ∪ L).powersetCard ℓ :=
      powersetCard_mono (insert_subset (mem_union_right _ hwL) subset_union_left)
    have hsub2 : (Y ∪ K).powersetCard ℓ ⊆ (Y ∪ K ∪ L').powersetCard ℓ :=
      powersetCard_mono subset_union_left
    have hc1 := card_sdiff_add_card_eq_card hsub1
    have hc2 := card_sdiff_add_card_eq_card hsub2
    change Loss.card + ((insert w Y).powersetCard ℓ).card = ((Y ∪ L).powersetCard ℓ).card at hc1
    change Gain.card + ((Y ∪ K).powersetCard ℓ).card =
      ((Y ∪ K ∪ L').powersetCard ℓ).card at hc2
    rw [card_powersetCard, card_powersetCard] at hc1 hc2
    obtain ⟨_, ⟨lam, hL_odd⟩⟩ := (isDComplete_iff.mp hDj).2.2.2 L hL
    obtain ⟨_, ⟨kap, hK_odd⟩⟩ := (isDComplete_iff.mp hDj).2.2.2 K hK
    have hwY : w ∉ Y := fun h ↦ Finset.disjoint_left.mp hdisjYL h hwL
    have hL'_card : L'.card = 2 * lam := by
      have := card_erase_add_one hwL; dsimp only [L']; omega
    have hc_ins : (insert w Y).card = Y.card + 1 := card_insert_of_notMem hwY
    have hc_YL : (Y ∪ L).card = Y.card + 1 + 2 * lam := by
      rw [card_union_of_disjoint hdisjYL]; omega
    have hc_YK : (Y ∪ K).card = Y.card + 1 + 2 * kap := by
      rw [card_union_of_disjoint hdisjYK]; omega
    have hc_YKL' : (Y ∪ K ∪ L').card = Y.card + 1 + 2 * kap + 2 * lam := by
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisjYL', hdisjKL'⟩),
        hc_YK, hL'_card]
    rw [hc_ins, hc_YL] at hc1
    rw [hc_YK, hc_YKL'] at hc2
    have hiep := lem_choose_iep (Y.card + 1) (2 * kap) (2 * lam) ℓ
    omega
  rw [PartialMultiColoring.copyCount_def, PartialMultiColoring.copyCount_def,
    copyCount_top_eq_card_cliqueFinset, copyCount_top_eq_card_cliqueFinset]
  have h1 : (H.cliqueFinset ℓ).card ≤ Base.card + Loss.card :=
    (card_le_card hcov).trans (card_union_le Base Loss)
  have h2 : Base.card + Gain.card ≤ (H'.cliqueFinset ℓ).card := by
    rw [← card_union_of_disjoint hdisj_BG]
    exact card_le_card (union_subset hBase_sub hGain_sub)
  dsimp only [H, H', G'] at h1 h2
  omega

/-! ### 4. Lemma 3.8 (`lem:merge:clr`, `monomatch.tex:2176-2256`) -/

/-- **Lemma 3.8 (`\label{lem:merge:clr}`, `monomatch.tex:2176-2256`)**: merging a leaf component
`L` at `w = \mathrm{link}(L)` into another nontrivial component `K ≠ L` of colour `j` preserves
all colour matching numbers, `matchingNumSum`, `theta`, properness, and $D$-acyclicity,
strictly decreases the number of hyperedges of `cliqueHypergraph` and `nontrivialComps`, and does
not decrease the unlabelled $K_\ell$ copy count for any `ℓ : ℕ`.
(The hypothesis `|L| ≤ |K|` stated in `monomatch.tex:2179` is unused and omitted.) -/
theorem lem_mergeColor {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) (hacyc : IsDAcyclic G)
    (j : Fin q) (L K : Finset V) (hL : L ∈ geComps (G.color j))
    (hK : K ∈ geComps (G.color j)) (hne : L ≠ K) (hL2 : 2 ≤ L.card) (hK2 : 2 ≤ K.card)
    (hleaf : IsLeafEdge (cliqueHypergraph G) (some (j, L)))
    (heL : ((cliqueHypergraph G).inc (some (j, L))).Nonempty)
    {w : V} (hw : w = linkVert (cliqueHypergraph G) (some (j, L)) heL) :
    let G' := mergeColor G j L w K
    (∀ i : Fin q, (G'.color i).maxMatchingSize = (G.color i).maxMatchingSize) ∧
      matchingNumSum G' = matchingNumSum G ∧
      G'.theta = G.theta ∧
      IsProper G' ∧
      IsDAcyclic G' ∧
      (cliqueHypergraph G').edges.card < (cliqueHypergraph G).edges.card ∧
      (nontrivialComps G').card < (nontrivialComps G).card ∧
      ∀ ℓ : ℕ, G.copyCount ℓ ≤ G'.copyCount ℓ := by
  classical
  intro G'
  obtain ⟨hDmc, _⟩ := isDAcyclic_iff.mp hacyc
  have hDj : IsDComplete (G.color j) := (isDCompleteMC_iff.mp hDmc) j
  have hwL : w ∈ L := linkVert_mem_comp hL hL2 heL hw
  have hdMerge := lem_dMerge hDj hL hK hne hwL
  have hmatch : ∀ i : Fin q, (G'.color i).maxMatchingSize = (G.color i).maxMatchingSize :=
    fun i ↦ if hij : i = j then by subst hij; simpa [G'] using hdMerge.2.2.2.2.2.2
    else by rw [mergeColor_color_of_ne hij]
  have hmns : matchingNumSum G' = matchingNumSum G := by
    rw [matchingNumSum_def, matchingNumSum_def]
    exact Finset.sum_congr rfl fun i _ ↦ hmatch i
  have hD' : IsDCompleteMC G' := isDCompleteMC_iff.mpr fun i ↦
    if hij : i = j then by subst hij; simpa [G'] using hdMerge.1
    else by rw [mergeColor_color_of_ne hij]; exact (isDCompleteMC_iff.mp hDmc) i
  have hprop' : IsProper G' := mergeColor_isProper hprop j hL hK hL2 hK2 w
  have hhf' : IsHyperforest (cliqueHypergraph G') :=
    mergeColor_isHyperforest hacyc j hL hK hne hL2 hK2 hleaf heL hw
  have ⟨hne_nt', hcard_nt'⟩ := card_mergeColor_nontrivialComps hDj hL hK hne hL2 hK2 hwL
  have hne_nt : (nontrivialComps G).Nonempty := ⟨(j, L), mem_nontrivialComps.mpr ⟨hL, hL2⟩⟩
  have hcard_edges' : (cliqueHypergraph G').edges.card < (cliqueHypergraph G).edges.card := by
    rw [card_cliqueHypergraph_edges_of_nonempty hne_nt',
      card_cliqueHypergraph_edges_of_nonempty hne_nt]
    omega
  exact ⟨hmatch, hmns, mergeColor_theta G j L w K, hprop', isDAcyclic_iff.mpr ⟨hD', hhf'⟩,
    hcard_edges', by dsimp only [G']; omega, fun ℓ ↦ copyCount_le_mergeColor hprop hacyc j hL hK
      hne hL2 hK2 hleaf heL hw ℓ⟩

end Papers.arxiv_2509_10679
