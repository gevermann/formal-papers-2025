module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans U. Simon, "RTD-Conjecture and Concept
   Classes Induced by Graphs", arXiv:2502.09453, https://arxiv.org/abs/2502.09453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09453.ConnectedRTD
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Public Refutations of Disconnected RTD Claims

Formalizes the concrete 12-vertex counterexample $K_{3,3} \sqcup K_{3,3}$ (`graphTwoK33`)
refuting two literal disconnected-graph claims of `arXiv:2502.09453`:
- Theorem `th:con-rtd-vcd` (`main.tex:1093-1095`) stated without a connectedness hypothesis:
  $\ell(K_{3,3} \sqcup K_{3,3}) = 4$ and
  $\mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(K_{3,3} \sqcup K_{3,3})) = 4$, yet
  $\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(K_{3,3} \sqcup K_{3,3})) = 5$ (and even removing
  the empty set still yields
  $\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(K_{3,3} \sqcup K_{3,3}) \setminus \{\emptyset\})
  = 5 > 4 = \mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(K_{3,3} \sqcup K_{3,3}) \setminus
  \{\emptyset\})$).
- Remark `rem:components` Eq. (`eq:components-rtd`, `main.tex:803-804`) without the `+ 1`
  additive term: both connected components $G_c \cong K_{3,3}$ satisfy
  $\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G_c)) = 4$, yet
  $\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(K_{3,3} \sqcup K_{3,3})) = 5$.

The sharp repaired theorems (`rtd_conConcepts_le_vcDim_conConcepts_of_connected` for all
finite connected graphs, and `rtd_conConcepts_le_vcDim_conConcepts_add_one` /
`rtd_conConcepts_le_sup_components_add_one` for arbitrary finite graphs) are proved in
`ConnectedRTD.lean` and `ConnectedComponents.lean`.
-/

public section

namespace Papers.arxiv_2502_09453

section DisconnectedRefutation

/-- The complete bipartite graph $K_{3,3}$ on `Fin 6`, with bipartition `{0, 1, 2}` and
`{3, 4, 5}`. -/
@[expose]
def graphK33 : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Explicit 4-leaf spanning tree of $K_{3,3}$ (double star with edges
`0-3, 0-4, 0-5, 3-1, 3-2`). -/
private def graphK33SpanTree : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨
    (u = 3 ∧ (v = 0 ∨ v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 0) ∨ (u = 5 ∧ v = 0)
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

private theorem graphK33SpanTree_le : graphK33SpanTree ≤ graphK33 := by
  intro u v h
  fin_cases u <;> fin_cases v <;> simp_all [graphK33SpanTree, graphK33]

private theorem mem_fin12_012 {x : Fin 12} (hx : x.val < 3) :
    x ∈ ({0, 1, 2} : Finset (Fin 12)) := by
  fin_cases x <;> simp at hx ⊢

private theorem mem_fin12_345 {x : Fin 12} (h1 : 3 ≤ x.val) (h2 : x.val < 6) :
    x ∈ ({3, 4, 5} : Finset (Fin 12)) := by
  fin_cases x <;> simp at h1 h2 ⊢

private theorem mem_fin12_678 {x : Fin 12} (h1 : 6 ≤ x.val) (h2 : x.val < 9) :
    x ∈ ({6, 7, 8} : Finset (Fin 12)) := by
  fin_cases x <;> simp at h1 h2 ⊢

private theorem mem_fin12_91011 {x : Fin 12} (h1 : 9 ≤ x.val) :
    x ∈ ({9, 10, 11} : Finset (Fin 12)) := by
  fin_cases x <;> simp at h1 ⊢

/-- $K_{3,3}$ is connected and has $(\ell, \mathrm{RTD}, \mathrm{VCD})$-triple `(4, 4, 4)`. -/
theorem conTriple_graphK33 :
    graphK33.Connected ∧
    maxLeafConnected graphK33 = 4 ∧
    rtd (conConcepts graphK33) = 4 ∧
    (conConcepts graphK33).vcDim = 4 := by
  classical
  have hconn : graphK33.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    have h0 : ∀ x : Fin 6, graphK33.Reachable 0 x := by
      intro x
      by_cases hx : x.val < 3
      · exact (SimpleGraph.Adj.reachable (v := (3 : Fin 6)) (Or.inl ⟨by decide, by decide⟩)).trans
          (SimpleGraph.Adj.reachable (Or.inr ⟨by decide, hx⟩))
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨by decide, by omega⟩)
    exact (h0 a).symm.trans (h0 b)
  have hdeg3 : ∀ v : Fin 6, (openNeighborhood graphK33 v).card = 3 := by
    intro v
    fin_cases v
    · have h : openNeighborhood graphK33 0 = {3, 4, 5} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [graphK33]
      change (openNeighborhood graphK33 0).card = 3; rw [h]; decide
    · have h : openNeighborhood graphK33 1 = {3, 4, 5} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [graphK33]
      change (openNeighborhood graphK33 1).card = 3; rw [h]; decide
    · have h : openNeighborhood graphK33 2 = {3, 4, 5} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [graphK33]
      change (openNeighborhood graphK33 2).card = 3; rw [h]; decide
    · have h : openNeighborhood graphK33 3 = {0, 1, 2} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [graphK33]
      change (openNeighborhood graphK33 3).card = 3; rw [h]; decide
    · have h : openNeighborhood graphK33 4 = {0, 1, 2} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [graphK33]
      change (openNeighborhood graphK33 4).card = 3; rw [h]; decide
    · have h : openNeighborhood graphK33 5 = {0, 1, 2} := by
        ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [graphK33]
      change (openNeighborhood graphK33 5).card = 3; rw [h]; decide
  have hell : maxLeafConnected graphK33 = 4 := by
    apply le_antisymm
    · rw [maxLeafConnected_le_iff]
      intro T hTG hT
      let L := treeLeaves T
      let I := Finset.univ \ L
      have hLI : L.card + I.card = 6 := by
        have h1 : I.card = (Finset.univ : Finset (Fin 6)).card - L.card :=
          Finset.card_sdiff_of_subset (Finset.subset_univ L)
        have hU : (Finset.univ : Finset (Fin 6)).card = 6 := by decide
        have hL6 : L.card ≤ 6 := by simpa [hU] using Finset.card_le_univ L
        omega
      have hsum : ∑ x : Fin 6, T.degree x = 10 := by
        rw [T.sum_degrees_eq_twice_card_edges]
        have hE := hT.card_edgeFinset
        have h6 : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
        omega
      have hsplit : ∑ x : Fin 6, T.degree x =
          (∑ x ∈ L, T.degree x) + (∑ x ∈ I, T.degree x) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1; ext x; simp
      have hsL : ∑ x ∈ L, T.degree x ≤ L.card := by
        calc ∑ x ∈ L, T.degree x ≤ ∑ _ ∈ L, (1 : ℕ) := Finset.sum_le_sum fun x hx ↦ by
              rw [← card_openNeighborhood]; exact mem_treeLeaves_iff_card.1 hx
          _ = L.card := by simp
      have hsI : ∑ x ∈ I, T.degree x ≤ 3 * I.card := by
        calc ∑ x ∈ I, T.degree x ≤ ∑ _ ∈ I, (3 : ℕ) := Finset.sum_le_sum fun x _ ↦ by
              rw [← card_openNeighborhood]
              have h1 : (openNeighborhood T x).card ≤ (openNeighborhood graphK33 x).card :=
                Finset.card_le_card fun y hy ↦
                  mem_openNeighborhood.2 (hTG (mem_openNeighborhood.1 hy))
              rw [hdeg3 x] at h1; exact h1
          _ = 3 * I.card := by simp [mul_comm]
      rw [numTreeLeaves_eq_card]
      change L.card ≤ 4
      omega
    · have hT₀_conn : graphK33SpanTree.Connected := by
        refine ⟨fun a b ↦ ?_⟩
        have h0 : ∀ x : Fin 6, graphK33SpanTree.Reachable 0 x := by
          intro x
          fin_cases x
          · exact SimpleGraph.Reachable.refl _
          · exact (SimpleGraph.Adj.reachable (v := (3 : Fin 6))
              (by simp [graphK33SpanTree])).trans
              (SimpleGraph.Adj.reachable (by simp [graphK33SpanTree]))
          · exact (SimpleGraph.Adj.reachable (v := (3 : Fin 6))
              (by simp [graphK33SpanTree])).trans
              (SimpleGraph.Adj.reachable (by simp [graphK33SpanTree]))
          · exact SimpleGraph.Adj.reachable (by simp [graphK33SpanTree])
          · exact SimpleGraph.Adj.reachable (by simp [graphK33SpanTree])
          · exact SimpleGraph.Adj.reachable (by simp [graphK33SpanTree])
        exact (h0 a).symm.trans (h0 b)
      have hT₀_deg : ∀ x : Fin 6,
          (openNeighborhood graphK33SpanTree x).card = if x = 0 ∨ x = 3 then 3 else 1 := by
        intro x
        fin_cases x
        · have h : openNeighborhood graphK33SpanTree 0 = {3, 4, 5} := by
            ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [graphK33SpanTree]
          change (openNeighborhood graphK33SpanTree 0).card = _; rw [h]; decide
        · have h : openNeighborhood graphK33SpanTree 1 = {3} := by
            ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [graphK33SpanTree]
          change (openNeighborhood graphK33SpanTree 1).card = _; rw [h]; decide
        · have h : openNeighborhood graphK33SpanTree 2 = {3} := by
            ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [graphK33SpanTree]
          change (openNeighborhood graphK33SpanTree 2).card = _; rw [h]; decide
        · have h : openNeighborhood graphK33SpanTree 3 = {0, 1, 2} := by
            ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [graphK33SpanTree]
          change (openNeighborhood graphK33SpanTree 3).card = _; rw [h]; decide
        · have h : openNeighborhood graphK33SpanTree 4 = {0} := by
            ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [graphK33SpanTree]
          change (openNeighborhood graphK33SpanTree 4).card = _; rw [h]; decide
        · have h : openNeighborhood graphK33SpanTree 5 = {0} := by
            ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [graphK33SpanTree]
          change (openNeighborhood graphK33SpanTree 5).card = _; rw [h]; decide
      have hT₀_tree : graphK33SpanTree.IsTree := by
        rw [SimpleGraph.isTree_iff_connected_and_card]
        refine ⟨hT₀_conn, ?_⟩
        have hsum : ∑ x : Fin 6, graphK33SpanTree.degree x = 10 := by
          have hEq : ∑ x : Fin 6, graphK33SpanTree.degree x =
              ∑ x : Fin 6, (if x = 0 ∨ x = 3 then 3 else 1) :=
            Finset.sum_congr rfl fun x _ ↦ by rw [← card_openNeighborhood, hT₀_deg x]
          rw [hEq]; decide
        have h2e := graphK33SpanTree.sum_degrees_eq_twice_card_edges
        have hcardE : graphK33SpanTree.edgeFinset.card = 5 := by omega
        have hnc : Nat.card graphK33SpanTree.edgeSet = graphK33SpanTree.edgeFinset.card := by
          rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
        rw [hnc, hcardE, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hT₀_leaves : numTreeLeaves graphK33SpanTree = 4 := by
        rw [numTreeLeaves_eq_card]
        have hL : treeLeaves graphK33SpanTree = {1, 2, 4, 5} := by
          ext x; rw [mem_treeLeaves_iff_card, hT₀_deg x]; fin_cases x <;> decide
        rw [hL]; decide
      exact hT₀_leaves ▸ numTreeLeaves_le_maxLeafConnected graphK33SpanTree_le hT₀_tree
  have hvcd_ne5 : (conConcepts graphK33).vcDim ≠ maxLeafConnected graphK33 + 1 := by
    intro h5
    rw [vcDim_conConcepts_eq_maxLeafConnected_add_one_iff_exists_tree hconn] at h5
    obtain ⟨T, u, hT, hleaves, hu_int, hpaths⟩ := h5
    rw [hell] at hleaves
    let _ : Fintype T.verts := Fintype.ofFinite _
    have hLcard : (treeLeaves T.coe).card = 4 := by
      rw [← numTreeLeaves_eq_card, ← subgraphLeaves_eq T, hleaves]
    have hT_deg_le3 : ∀ x : T.verts, (openNeighborhood T.coe x).card ≤ 3 := fun x ↦ by
      have hsub : (openNeighborhood T.coe x).image Subtype.val ⊆ openNeighborhood graphK33 x.1 := by
        intro y hy
        rcases Finset.mem_image.1 hy with ⟨z, hz, rfl⟩
        exact mem_openNeighborhood.2 (T.adj_sub (mem_openNeighborhood.1 hz))
      have h1 := (Finset.card_le_card hsub).trans (le_of_eq (hdeg3 x.1))
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at h1
      exact h1
    have hI_card : (Finset.univ \ treeLeaves T.coe).card = Fintype.card T.verts - 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hLcard]
    have hV_le6 : Fintype.card T.verts ≤ 6 := by
      have h1 := Fintype.card_le_of_injective (Subtype.val : T.verts → Fin 6) Subtype.val_injective
      simpa using h1
    have hsum_T : ∑ x : T.verts, (openNeighborhood T.coe x).card =
        2 * (Fintype.card T.verts - 1) := by
      have hdeg_eq : ∀ x : T.verts,
          (openNeighborhood T.coe x).card = T.coe.degree x := fun x ↦ by
        rw [SimpleGraph.degree]
        congr 1; ext y; simp [SimpleGraph.mem_neighborFinset, mem_openNeighborhood]
      have hsum_eq : ∑ x : T.verts, (openNeighborhood T.coe x).card =
          ∑ x : T.verts, T.coe.degree x := Finset.sum_congr rfl fun x _ ↦ hdeg_eq x
      rw [hsum_eq]
      have h2e : ∑ x : T.verts, T.coe.degree x = 2 * T.coe.edgeFinset.card := by
        convert T.coe.sum_degrees_eq_twice_card_edges
      have hE : T.coe.edgeFinset.card + 1 = Fintype.card T.verts := by
        convert hT.card_edgeFinset
      omega
    have hsplit_T : ∑ x : T.verts, (openNeighborhood T.coe x).card =
        (∑ x ∈ treeLeaves T.coe, (openNeighborhood T.coe x).card) +
        (∑ x ∈ Finset.univ \ treeLeaves T.coe, (openNeighborhood T.coe x).card) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext x; simp
    have hsL : ∑ x ∈ treeLeaves T.coe, (openNeighborhood T.coe x).card ≤ 4 := by
      calc ∑ x ∈ treeLeaves T.coe, (openNeighborhood T.coe x).card
          ≤ ∑ _ ∈ treeLeaves T.coe, (1 : ℕ) :=
            Finset.sum_le_sum fun x hx ↦ mem_treeLeaves_iff_card.1 hx
        _ = 4 := by simp [hLcard]
    have hsI : ∑ x ∈ Finset.univ \ treeLeaves T.coe, (openNeighborhood T.coe x).card ≤
        3 * (Finset.univ \ treeLeaves T.coe).card := by
      calc ∑ x ∈ Finset.univ \ treeLeaves T.coe, (openNeighborhood T.coe x).card
          ≤ ∑ _ ∈ Finset.univ \ treeLeaves T.coe, (3 : ℕ) :=
            Finset.sum_le_sum fun x _ ↦ hT_deg_le3 x
        _ = 3 * (Finset.univ \ treeLeaves T.coe).card := by simp [mul_comm]
    have hV6 : Fintype.card T.verts = 6 := by
      have hge5 : 5 ≤ Fintype.card T.verts := by
        have hsub : insert u (treeLeaves T.coe) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hu_int, hLcard, Finset.card_univ] at this
        exact this
      omega
    have hI2 : (Finset.univ \ treeLeaves T.coe).card = 2 := by omega
    have huI : u ∈ Finset.univ \ treeLeaves T.coe := Finset.mem_sdiff.2 ⟨Finset.mem_univ u, hu_int⟩
    obtain ⟨w, hwI, hwu⟩ : ∃ w ∈ Finset.univ \ treeLeaves T.coe, w ≠ u := by
      obtain ⟨a, ha, b, hb, hab⟩ :=
        Finset.one_lt_card.1 (by omega : 1 < (Finset.univ \ treeLeaves T.coe).card)
      by_cases hau : a = u
      · exact ⟨b, hb, fun h ↦ hab (hau.trans h.symm)⟩
      · exact ⟨a, ha, hau⟩
    have hI_pair : Finset.univ \ treeLeaves T.coe = {u, w} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · exact Finset.insert_subset huI (Finset.singleton_subset_iff.2 hwI)
      · rw [hI2, Finset.card_pair hwu.symm]
    have huw_adj : T.coe.Adj u w := by
      obtain ⟨p⟩ := hT.connected u w
      let qp := p.toPath
      cases hq : qp.1 with
      | nil => exact (hwu (SimpleGraph.Walk.Nil.eq (hq ▸ SimpleGraph.Walk.Nil.nil)).symm).elim
      | @cons _ b _ hub r =>
        cases r with
        | nil => exact hub
        | @cons _ c _ hbc r' =>
          have hb_deg2 : 2 ≤ (openNeighborhood T.coe b).card := by
            have huc : u ≠ c := by
              have hnodup := qp.2.support_nodup
              rw [hq] at hnodup
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
              exact fun h ↦ hnodup.1 (Or.inr (h ▸ SimpleGraph.Walk.start_mem_support r'))
            have hsub : ({u, c} : Finset T.verts) ⊆ openNeighborhood T.coe b := by
              intro z hz
              rw [mem_openNeighborhood]
              rcases Finset.mem_insert.1 hz with rfl | hz'
              · exact hub.symm
              · rw [Finset.mem_singleton.1 hz']; exact hbc
            have := Finset.card_le_card hsub
            rw [Finset.card_pair huc] at this
            exact this
          have hbI : b ∈ Finset.univ \ treeLeaves T.coe := by
            refine Finset.mem_sdiff.2 ⟨Finset.mem_univ b, ?_⟩
            rw [mem_treeLeaves_iff_card]; omega
          rw [hI_pair] at hbI
          rcases Finset.mem_insert.1 hbI with rfl | hbw
          · exact (hub.ne rfl).elim
          · rw [Finset.mem_singleton.1 hbw] at hub; exact hub
    have hverts_univ : ∀ x : Fin 6, x ∈ T.verts := by
      have himg : (Finset.univ : Finset T.verts).image Subtype.val = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, hV6,
          Fintype.card_fin]
      intro x
      have hx : x ∈ (Finset.univ : Finset T.verts).image Subtype.val := by rw [himg]; simp
      rcases Finset.mem_image.1 hx with ⟨y, _, rfl⟩
      exact y.2
    have hside_ne : (u.1.val < 3) ≠ (w.1.val < 3) := by
      rcases T.adj_sub huw_adj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Nat.not_lt.2]
    let wSide : Finset (Fin 6) := Finset.univ.filter fun x : Fin 6 ↦ (x.val < 3) ↔ (w.1.val < 3)
    have hwSide_card : wSide.card = 3 := by
      by_cases hw3 : w.1.val < 3
      · have hEq : wSide = {0, 1, 2} := by
          ext x; simp only [wSide, Finset.mem_filter, Finset.mem_univ, true_and, hw3, iff_true]
          fin_cases x <;> decide
        rw [hEq]; decide
      · have hEq : wSide = {3, 4, 5} := by
          ext x; simp only [wSide, Finset.mem_filter, Finset.mem_univ, true_and, hw3, iff_false]
          fin_cases x <;> decide
        rw [hEq]; decide
    have hw_in_wSide : w.1 ∈ wSide := Finset.mem_filter.2 ⟨Finset.mem_univ _, Iff.rfl⟩
    have her_card : (wSide.erase w.1).card = 2 := by
      rw [Finset.card_erase_of_mem hw_in_wSide, hwSide_card]
    obtain ⟨v₁, v₂, hv₁₂, hv_pair⟩ := Finset.card_eq_two.1 her_card
    have hv₁_mem : v₁ ∈ wSide.erase w.1 := hv_pair.symm ▸ Finset.mem_insert_self v₁ {v₂}
    have hv₂_mem : v₂ ∈ wSide.erase w.1 :=
      hv_pair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)
    have hv₁_leaf : (⟨v₁, hverts_univ v₁⟩ : T.verts) ∈ treeLeaves T.coe := by
      by_contra hnl
      have hmem : (⟨v₁, hverts_univ v₁⟩ : T.verts) ∈ Finset.univ \ treeLeaves T.coe :=
        Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnl⟩
      rw [hI_pair] at hmem
      rcases Finset.mem_insert.1 hmem with hEq | hEq
      · have hv₁s := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hv₁_mem)).2
        have hEq' : v₁ = u.1 := congrArg Subtype.val hEq
        exact hside_ne (propext (hEq' ▸ hv₁s))
      · exact (Finset.ne_of_mem_erase hv₁_mem) (congrArg Subtype.val (Finset.mem_singleton.1 hEq))
    have hv₂_leaf : (⟨v₂, hverts_univ v₂⟩ : T.verts) ∈ treeLeaves T.coe := by
      by_contra hnl
      have hmem : (⟨v₂, hverts_univ v₂⟩ : T.verts) ∈ Finset.univ \ treeLeaves T.coe :=
        Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnl⟩
      rw [hI_pair] at hmem
      rcases Finset.mem_insert.1 hmem with hEq | hEq
      · have hv₂s := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hv₂_mem)).2
        have hEq' : v₂ = u.1 := congrArg Subtype.val hEq
        exact hside_ne (propext (hEq' ▸ hv₂s))
      · exact (Finset.ne_of_mem_erase hv₂_mem) (congrArg Subtype.val (Finset.mem_singleton.1 hEq))
    obtain ⟨walk, hu_not, hother⟩ :=
      hpaths ⟨v₁, hverts_univ v₁⟩ ⟨v₂, hverts_univ v₂⟩ hv₁_leaf hv₂_leaf
        (fun h ↦ hv₁₂ (congrArg Subtype.val h))
    cases walk with
    | nil => exact hv₁₂ rfl
    | @cons _ b _ hv₁b r =>
      have hb_in : b ∈ (SimpleGraph.Walk.cons hv₁b r).support :=
        List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support r)
      by_cases hbu : b = u.1
      · exact hu_not (hbu ▸ hb_in)
      · have hv₁s := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hv₁_mem)).2
        have hv₂s := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hv₂_mem)).2
        have hb_opp : (b.val < 3) ↔ ¬ (w.1.val < 3) := by
          have hv₁b' : graphK33.Adj v₁ b := hv₁b
          rcases hv₁b' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hw3 : w.1.val < 3 := hv₁s.1 h1
            simp [hw3]; omega
          · have hw3 : ¬ w.1.val < 3 := fun h ↦ by have := hv₁s.2 h; omega
            simp [hw3, h2]
        have hbw : b ≠ w.1 := fun h ↦ by rw [h] at hb_opp; tauto
        have hbv₁ : b ≠ v₁ := hv₁b.ne.symm
        have hbv₂ : b ≠ v₂ := fun h ↦ by rw [h] at hb_opp; tauto
        have hb_leaf : (⟨b, hverts_univ b⟩ : T.verts) ∈ treeLeaves T.coe := by
          by_contra hnl
          have hmem : (⟨b, hverts_univ b⟩ : T.verts) ∈ Finset.univ \ treeLeaves T.coe :=
            Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnl⟩
          rw [hI_pair] at hmem
          rcases Finset.mem_insert.1 hmem with hEq | hEq
          · exact hbu (congrArg Subtype.val hEq)
          · exact hbw (congrArg Subtype.val (Finset.mem_singleton.1 hEq))
        exact hother ⟨b, hverts_univ b⟩ hb_leaf (fun h ↦ hbv₁ (congrArg Subtype.val h))
          (fun h ↦ hbv₂ (congrArg Subtype.val h)) hb_in
  have hchain := conConcepts_chain_of_connected hconn
  refine ⟨hconn, hell, by omega, by omega⟩

/-- The 12-vertex disjoint union $K_{3,3} \sqcup K_{3,3}$ on `Fin 12`: component `0` lives on
`{0, ..., 5}` (bipartition `{0, 1, 2}` vs `{3, 4, 5}`) and component `1` lives on `{6, ..., 11}`
(bipartition `{6, 7, 8}` vs `{9, 10, 11}`). -/
@[expose]
def graphTwoK33 : SimpleGraph (Fin 12) where
  Adj u v :=
    ((u.val < 3 ∧ 3 ≤ v.val ∧ v.val < 6) ∨ (3 ≤ u.val ∧ u.val < 6 ∧ v.val < 3)) ∨
    ((6 ≤ u.val ∧ u.val < 9 ∧ 9 ≤ v.val) ∨ (9 ≤ u.val ∧ 6 ≤ v.val ∧ v.val < 9))
  symm := ⟨fun _ _ h ↦ by
    rcases h with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl (Or.inr ⟨h2, h3, h1⟩)
    · exact Or.inl (Or.inl ⟨h3, h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h3, h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h2, h3, h1⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with (⟨h1, h2, _⟩ | ⟨h1, _, h3⟩) | (⟨_, h2, h3⟩ | ⟨h1, _, h3⟩) <;> omega⟩

private noncomputable def twoK33Ge2 : Finset (Finset (Fin 12)) :=
  (conConcepts graphTwoK33).filter fun X ↦ 2 ≤ X.card

private theorem twoK33Ge2_subset_erase :
    twoK33Ge2 ⊆ (conConcepts graphTwoK33).erase ∅ := by
  intro X hX
  rcases Finset.mem_filter.1 hX with ⟨hXcon, hX2⟩
  exact Finset.mem_erase.2 ⟨fun h ↦ by simp [h] at hX2, hXcon⟩

private theorem twoK33_edge_mem_ge2 {a b : Fin 12} (hab : graphTwoK33.Adj a b) :
    ({a, b} : Finset (Fin 12)) ∈ twoK33Ge2 := by
  refine Finset.mem_filter.2 ⟨mem_conConcepts.2 ?_, by rw [Finset.card_pair hab.ne]⟩
  intro x y
  rcases Finset.mem_insert.1 (Finset.mem_coe.1 x.2) with hx | hx <;>
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 y.2) with hy | hy
  · have : x = y := Subtype.ext (hx.trans hy.symm); rw [this]
  · have hy' : y.1 = b := Finset.mem_singleton.1 hy
    exact SimpleGraph.Adj.reachable (show (graphTwoK33.induce _).Adj x y from by
      change graphTwoK33.Adj x.1 y.1; rw [hx, hy']; exact hab)
  · have hx' : x.1 = b := Finset.mem_singleton.1 hx
    exact SimpleGraph.Adj.reachable (show (graphTwoK33.induce _).Adj x y from by
      change graphTwoK33.Adj x.1 y.1; rw [hx', hy]; exact hab.symm)
  · have : x = y := Subtype.ext ((Finset.mem_singleton.1 hx).trans
      (Finset.mem_singleton.1 hy).symm)
    rw [this]

private theorem twoK33_bip_mem_ge2 {A B : Finset (Fin 12)} (hAB : Disjoint A B)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, graphTwoK33.Adj a b) {S : Finset (Fin 12)}
    (hSAB : S ⊆ A ∪ B) (hSA : (S ∩ A).Nonempty) (hSB : (S ∩ B).Nonempty) :
    S ∈ twoK33Ge2 := by
  obtain ⟨a₀, ha₀⟩ := hSA
  obtain ⟨b₀, hb₀⟩ := hSB
  rcases Finset.mem_inter.1 ha₀ with ⟨ha₀S, ha₀A⟩
  rcases Finset.mem_inter.1 hb₀ with ⟨hb₀S, hb₀B⟩
  have ha₀b₀ : a₀ ≠ b₀ := fun h ↦ Finset.disjoint_left.1 hAB ha₀A (h ▸ hb₀B)
  have hcard2 : 2 ≤ S.card := by
    have hsub : ({a₀, b₀} : Finset (Fin 12)) ⊆ S :=
      Finset.insert_subset ha₀S (Finset.singleton_subset_iff.2 hb₀S)
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair ha₀b₀] at this
  refine Finset.mem_filter.2 ⟨mem_conConcepts.2 ?_, hcard2⟩
  have hto : ∀ x : (S : Set (Fin 12)),
      (graphTwoK33.induce (S : Set (Fin 12))).Reachable x ⟨a₀, ha₀S⟩ := by
    intro x
    rcases Finset.mem_union.1 (hSAB (Finset.mem_coe.1 x.2)) with hxA | hxB
    · exact (SimpleGraph.Adj.reachable
        (v := (⟨b₀, hb₀S⟩ : (S : Set (Fin 12)))) (hadj x.1 hxA b₀ hb₀B)).trans
        (SimpleGraph.Adj.reachable (hadj a₀ ha₀A b₀ hb₀B).symm)
    · exact SimpleGraph.Adj.reachable (hadj a₀ ha₀A x.1 hxB).symm
  exact fun x y ↦ (hto x).trans (hto y).symm

private theorem five_le_tdMin_twoK33Ge2 : 5 ≤ tdMin twoK33Ge2 := by
  have hC₂_ne : twoK33Ge2.Nonempty :=
    ⟨{0, 3}, twoK33_edge_mem_ge2 (Or.inl (Or.inl ⟨by decide, by decide, by decide⟩))⟩
  rw [le_tdMin_iff hC₂_ne]
  intro C hC
  rw [le_tdConcept_iff]
  intro D hTD
  rcases Finset.mem_filter.1 hC with ⟨hCcon, hC2⟩
  obtain ⟨x₀, hx₀C⟩ := Finset.card_pos.1 (by omega : 0 < C.card)
  have hsame_half : ∀ x ∈ C, (x.val < 6 ↔ x₀.val < 6) := by
    intro x hx
    obtain ⟨p⟩ := (mem_conConcepts.1 hCcon) ⟨x, hx⟩ ⟨x₀, hx₀C⟩
    have hw : ∀ {u w : (C : Set (Fin 12))}, (graphTwoK33.induce (C : Set (Fin 12))).Walk u w →
        (u.1.val < 6 ↔ w.1.val < 6) := by
      intro u w q
      induction q with
      | nil => exact Iff.rfl
      | @cons u v w huv _ ih =>
        have huv' : graphTwoK33.Adj u.1 v.1 := huv
        have h1 : u.1.val < 6 ↔ v.1.val < 6 := by
          rcases huv' with (⟨_, _, _⟩ | ⟨_, _, _⟩) | (⟨_, _, _⟩ | ⟨_, _, _⟩) <;>
            constructor <;> intro <;> omega
        exact h1.trans ih
    exact hw p
  let A : Finset (Fin 12) := if x₀.val < 6 then {0, 1, 2} else {6, 7, 8}
  let B : Finset (Fin 12) := if x₀.val < 6 then {3, 4, 5} else {9, 10, 11}
  let A' : Finset (Fin 12) := if x₀.val < 6 then {6, 7, 8} else {0, 1, 2}
  let B' : Finset (Fin 12) := if x₀.val < 6 then {9, 10, 11} else {3, 4, 5}
  have hAB_disj : Disjoint A B := by dsimp only [A, B]; split_ifs <;> decide
  have hAB_card : (A ∪ B).card = 6 := by dsimp only [A, B]; split_ifs <;> decide
  have hA'B'_disj : Disjoint (A ∪ B) (A' ∪ B') := by
    dsimp only [A, B, A', B']; split_ifs <;> decide
  have hA'_card : A'.card = 3 := by dsimp only [A']; split_ifs <;> decide
  have hB'_card : B'.card = 3 := by dsimp only [B']; split_ifs <;> decide
  have hAB_adj : ∀ a ∈ A, ∀ b ∈ B, graphTwoK33.Adj a b := by
    dsimp only [A, B]; split_ifs
    · intro a ha b hb; fin_cases a <;> fin_cases b <;> simp [graphTwoK33] at ha hb ⊢
    · intro a ha b hb; fin_cases a <;> fin_cases b <;> simp [graphTwoK33] at ha hb ⊢
  have hA'B'_adj : ∀ a ∈ A', ∀ b ∈ B', graphTwoK33.Adj a b := by
    dsimp only [A', B']; split_ifs
    · intro a ha b hb; fin_cases a <;> fin_cases b <;> simp [graphTwoK33] at ha hb ⊢
    · intro a ha b hb; fin_cases a <;> fin_cases b <;> simp [graphTwoK33] at ha hb ⊢
  have hC_sub : C ⊆ A ∪ B := by
    intro x hx
    have hh := hsame_half x hx
    dsimp only [A, B]
    split_ifs with h0
    · have hx6 : x.val < 6 := hh.2 h0
      by_cases hx3 : x.val < 3
      · exact Finset.mem_union_left _ (mem_fin12_012 hx3)
      · exact Finset.mem_union_right _ (mem_fin12_345 (by omega) hx6)
    · have hx6 : ¬ x.val < 6 := fun h ↦ h0 (hh.1 h)
      by_cases hx9 : x.val < 9
      · exact Finset.mem_union_left _ (mem_fin12_678 (by omega) hx9)
      · exact Finset.mem_union_right _ (mem_fin12_91011 (by omega))
  obtain ⟨y₀, hy₀C, hx₀y₀⟩ : ∃ y ∈ C, x₀ ≠ y := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < C.card)
    by_cases hax : a = x₀
    · exact ⟨b, hb, hax ▸ hab⟩
    · exact ⟨a, ha, Ne.symm hax⟩
  obtain ⟨p₀⟩ := (mem_conConcepts.1 hCcon) ⟨x₀, hx₀C⟩ ⟨y₀, hy₀C⟩
  have hCA_CB_ne : (C ∩ A).Nonempty ∧ (C ∩ B).Nonempty := by
    cases p₀ with
    | nil => exact (hx₀y₀ rfl).elim
    | @cons _ b _ hxb _ =>
      have hxb' : graphTwoK33.Adj x₀ b.1 := hxb
      have hbC : b.1 ∈ C := Finset.mem_coe.1 b.2
      dsimp only [A, B]
      split_ifs with h0
      · rcases hxb' with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | (⟨h1, _, _⟩ | ⟨h1, _, _⟩)
        · exact ⟨⟨x₀, Finset.mem_inter.2 ⟨hx₀C, mem_fin12_012 h1⟩⟩,
            ⟨b.1, Finset.mem_inter.2 ⟨hbC, mem_fin12_345 h2 h3⟩⟩⟩
        · exact ⟨⟨b.1, Finset.mem_inter.2 ⟨hbC, mem_fin12_012 h3⟩⟩,
            ⟨x₀, Finset.mem_inter.2 ⟨hx₀C, mem_fin12_345 h1 h2⟩⟩⟩
        · omega
        · omega
      · rcases hxb' with (⟨h1, _, _⟩ | ⟨_, h2, _⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · omega
        · omega
        · exact ⟨⟨x₀, Finset.mem_inter.2 ⟨hx₀C, mem_fin12_678 h1 h2⟩⟩,
            ⟨b.1, Finset.mem_inter.2 ⟨hbC, mem_fin12_91011 h3⟩⟩⟩
        · exact ⟨⟨b.1, Finset.mem_inter.2 ⟨hbC, mem_fin12_678 h2 h3⟩⟩,
            ⟨x₀, Finset.mem_inter.2 ⟨hx₀C, mem_fin12_91011 h1⟩⟩⟩
  obtain ⟨hCA_ne, hCB_ne⟩ := hCA_CB_ne
  have hout_sub_D : (A ∪ B) \ C ⊆ D := by
    intro z hz
    rcases Finset.mem_sdiff.1 hz with ⟨hzAB, hzC⟩
    have hins : insert z C ∈ twoK33Ge2 :=
      twoK33_bip_mem_ge2 hAB_disj hAB_adj (Finset.insert_subset hzAB hC_sub)
        (hCA_ne.mono (Finset.inter_subset_inter_right (Finset.subset_insert z C)))
        (hCB_ne.mono (Finset.inter_subset_inter_right (Finset.subset_insert z C)))
    have hne : insert z C ≠ C := fun h ↦ hzC (h ▸ Finset.mem_insert_self z C)
    obtain ⟨w, hwD, hwSep⟩ := hTD (insert z C) hins hne
    have hwz : w = z := by
      by_contra hne'
      exact hwSep (by simp [hne'])
    exact hwz ▸ hwD
  have her_in_D : ∀ x ∈ C, C.erase x ∈ twoK33Ge2 → x ∈ D := by
    intro x hxC her
    have hne : C.erase x ≠ C := fun h ↦ Finset.notMem_erase x C (h.symm ▸ hxC)
    obtain ⟨w, hwD, hwSep⟩ := hTD (C.erase x) her hne
    have hwx : w = x := by
      by_contra hne'
      exact hwSep (by simp [hne'])
    exact hwx ▸ hwD
  by_cases hC_eq2 : C.card = 2
  · have hout4 : ((A ∪ B) \ C).card = 4 := by
      rw [Finset.card_sdiff_of_subset hC_sub, hAB_card, hC_eq2]
    by_cases hDC : (D ∩ C).Nonempty
    · have hdisj : Disjoint ((A ∪ B) \ C) (D ∩ C) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2; exact (Finset.mem_sdiff.1 hx1).2 (Finset.mem_inter.1 hx2).2
      have hsub : ((A ∪ B) \ C) ∪ (D ∩ C) ⊆ D :=
        Finset.union_subset hout_sub_D Finset.inter_subset_left
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hout4] at h1
      have hpos := Finset.card_pos.2 hDC
      omega
    · have hDC_empty : Disjoint D C :=
        Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 hDC)
      have hcover_other : 3 ≤ (D ∩ (A' ∪ B')).card := by
        by_contra hlt
        have hA'_not : ¬ A' ⊆ D := fun h ↦ by
          have hle : A'.card ≤ (D ∩ (A' ∪ B')).card := Finset.card_le_card fun x hx ↦
            Finset.mem_inter.2 ⟨h hx, Finset.mem_union_left B' hx⟩
          omega
        have hB'_not : ¬ B' ⊆ D := fun h ↦ by
          have hle : B'.card ≤ (D ∩ (A' ∪ B')).card := Finset.card_le_card fun x hx ↦
            Finset.mem_inter.2 ⟨h hx, Finset.mem_union_right A' hx⟩
          omega
        obtain ⟨a, haA', haD⟩ := Finset.not_subset.1 hA'_not
        obtain ⟨b, hbB', hbD⟩ := Finset.not_subset.1 hB'_not
        have hE : ({a, b} : Finset (Fin 12)) ∈ twoK33Ge2 :=
          twoK33_edge_mem_ge2 (hA'B'_adj a haA' b hbB')
        have hE_ne : ({a, b} : Finset (Fin 12)) ≠ C := fun hEq ↦ by
          have haC : a ∈ C := hEq ▸ Finset.mem_insert_self a {b}
          exact Finset.disjoint_left.1 hA'B'_disj (hC_sub haC) (Finset.mem_union_left B' haA')
        obtain ⟨w, hwD, hwSep⟩ := hTD {a, b} hE hE_ne
        have hwC : w ∉ C := Finset.disjoint_left.1 hDC_empty hwD
        have hwE : w ∉ ({a, b} : Finset (Fin 12)) := by
          intro h
          rcases Finset.mem_insert.1 h with rfl | h2
          · exact haD hwD
          · exact hbD ((Finset.mem_singleton.1 h2) ▸ hwD)
        exact hwSep (by simp [hwC, hwE])
      have hdisj : Disjoint ((A ∪ B) \ C) (D ∩ (A' ∪ B')) :=
        hA'B'_disj.mono Finset.sdiff_subset Finset.inter_subset_right
      have hsub : ((A ∪ B) \ C) ∪ (D ∩ (A' ∪ B')) ⊆ D :=
        Finset.union_subset hout_sub_D Finset.inter_subset_left
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hout4] at h1
      omega
  · have hC3 : 3 ≤ C.card := by omega
    have hC_split : (C ∩ A).card + (C ∩ B).card = C.card := by
      have hd : Disjoint (C ∩ A) (C ∩ B) :=
        hAB_disj.mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ by
        rcases Finset.mem_union.1 (hC_sub hx) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩⟩
    have hCA_pos : 1 ≤ (C ∩ A).card := Finset.card_pos.2 hCA_ne
    have hCB_pos : 1 ≤ (C ∩ B).card := Finset.card_pos.2 hCB_ne
    have hC_le6 : C.card ≤ 6 := (Finset.card_le_card hC_sub).trans (le_of_eq hAB_card)
    have hside_sub : ∀ (S₁ S₂ : Finset (Fin 12)),
        Disjoint S₁ S₂ → (∀ a ∈ S₁, ∀ b ∈ S₂, graphTwoK33.Adj a b) →
        C ⊆ S₁ ∪ S₂ → 2 ≤ (C ∩ S₁).card → (C ∩ S₂).Nonempty → C ∩ S₁ ⊆ D := by
      intro S₁ S₂ hdisjS hadjS hCS hS1 hS2 a ha
      rcases Finset.mem_inter.1 ha with ⟨haC, ha1⟩
      apply her_in_D a haC
      refine twoK33_bip_mem_ge2 hdisjS hadjS ((Finset.erase_subset a C).trans hCS) ?_ ?_
      · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < (C ∩ S₁).card)
        by_cases hxa : x = a
        · exact ⟨y, Finset.mem_inter.2 ⟨Finset.mem_erase.2
            ⟨fun h ↦ hxy (hxa.trans h.symm), (Finset.mem_inter.1 hy).1⟩,
            (Finset.mem_inter.1 hy).2⟩⟩
        · exact ⟨x, Finset.mem_inter.2 ⟨Finset.mem_erase.2 ⟨hxa, (Finset.mem_inter.1 hx).1⟩,
            (Finset.mem_inter.1 hx).2⟩⟩
      · obtain ⟨b, hb⟩ := hS2
        have hba : b ≠ a := fun h ↦
          Finset.disjoint_left.1 hdisjS ha1 (h ▸ (Finset.mem_inter.1 hb).2)
        exact ⟨b, Finset.mem_inter.2 ⟨Finset.mem_erase.2 ⟨hba, (Finset.mem_inter.1 hb).1⟩,
          (Finset.mem_inter.1 hb).2⟩⟩
    have hBA_adj : ∀ b ∈ B, ∀ a ∈ A, graphTwoK33.Adj b a := fun b hb a ha ↦ (hAB_adj a ha b hb).symm
    have hC_sub_BA : C ⊆ B ∪ A := hC_sub.trans (by rw [Finset.union_comm])
    by_cases hCA2 : 2 ≤ (C ∩ A).card
    · have hCA_sub_D : C ∩ A ⊆ D := hside_sub A B hAB_disj hAB_adj hC_sub hCA2 hCB_ne
      by_cases hCB2 : 2 ≤ (C ∩ B).card
      · have hCB_sub_D : C ∩ B ⊆ D :=
          hside_sub B A hAB_disj.symm hBA_adj hC_sub_BA hCB2 hCA_ne
        have hsub : A ∪ B ⊆ D := by
          intro x hx
          by_cases hxC : x ∈ C
          · rcases Finset.mem_union.1 hx with h | h
            · exact hCA_sub_D (Finset.mem_inter.2 ⟨hxC, h⟩)
            · exact hCB_sub_D (Finset.mem_inter.2 ⟨hxC, h⟩)
          · exact hout_sub_D (Finset.mem_sdiff.2 ⟨hx, hxC⟩)
        have := Finset.card_le_card hsub
        omega
      · have hdisj : Disjoint ((A ∪ B) \ C) (C ∩ A) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_inter.1 h2).1
        have hsub : ((A ∪ B) \ C) ∪ (C ∩ A) ⊆ D := Finset.union_subset hout_sub_D hCA_sub_D
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hC_sub, hAB_card] at h1
        omega
    · have hCB2 : 2 ≤ (C ∩ B).card := by omega
      have hCB_sub_D : C ∩ B ⊆ D :=
        hside_sub B A hAB_disj.symm hBA_adj hC_sub_BA hCB2 hCA_ne
      have hdisj : Disjoint ((A ∪ B) \ C) (C ∩ B) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_inter.1 h2).1
      have hsub : ((A ∪ B) \ C) ∪ (C ∩ B) ⊆ D := Finset.union_subset hout_sub_D hCB_sub_D
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hC_sub, hAB_card] at h1
      omega

/-- Public refutation of the literal disconnected Theorem `th:con-rtd-vcd` (`main.tex:1093-1095`)
and literal Remark `rem:components` Eq. (`eq:components-rtd`, `main.tex:803-804`) on
$K_{3,3} \sqcup K_{3,3}$ (`graphTwoK33`):
- $\ell(K_{3,3} \sqcup K_{3,3}) = 4$,
- $\mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(K_{3,3} \sqcup K_{3,3})) = 4$,
- every connected component $G_c$ satisfies $\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G_c)) = 4$,
- yet $\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(K_{3,3} \sqcup K_{3,3})) = 5$ (and even removing
  the empty set still yields $\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(K_{3,3} \sqcup K_{3,3})
  \setminus \{\emptyset\}) = 5 > 4 = \mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(K_{3,3} \sqcup
  K_{3,3}) \setminus \{\emptyset\})$). -/
theorem conTriple_twoK33_refutation :
    maxLeafParam graphTwoK33 = 4 ∧
    (conConcepts graphTwoK33).vcDim = 4 ∧
    rtd (conConcepts graphTwoK33) = 5 ∧
    rtd ((conConcepts graphTwoK33).erase ∅) = 5 ∧
    ((conConcepts graphTwoK33).erase ∅).vcDim = 4 ∧
    ∀ (c : graphTwoK33.ConnectedComponent),
      let _ : Fintype c.supp := Fintype.ofFinite _
      rtd (conConcepts c.toSimpleGraph) = 4 := by
  classical
  have hcomp_iso :
      ∀ c : graphTwoK33.ConnectedComponent, Nonempty (c.toSimpleGraph ≃g graphK33) := by
    intro c
    obtain ⟨x₀, hx₀⟩ := c.nonempty_supp
    have hreach_same : ∀ a b : Fin 12, graphTwoK33.Reachable a b ↔ (a.val < 6 ↔ b.val < 6) := by
      intro a b
      constructor
      · rintro ⟨p⟩
        induction p with
        | nil => exact Iff.rfl
        | @cons a b d hab _ ih =>
          have h1 : a.val < 6 ↔ b.val < 6 := by
            rcases hab with (⟨_, _, _⟩ | ⟨_, _, _⟩) | (⟨_, _, _⟩ | ⟨_, _, _⟩) <;>
              constructor <;> intro <;> omega
          exact h1.trans ih
      · intro hiff
        by_cases ha6 : a.val < 6
        · have hb6 : b.val < 6 := hiff.1 ha6
          have h0 : ∀ x : Fin 12, x.val < 6 → graphTwoK33.Reachable 0 x := fun x hx ↦ by
            by_cases hx3 : x.val < 3
            · exact (SimpleGraph.Adj.reachable (v := (3 : Fin 12))
                (Or.inl (Or.inl ⟨by decide, by decide, by decide⟩))).trans
                (SimpleGraph.Adj.reachable (Or.inl (Or.inr ⟨by decide, by decide, hx3⟩)))
            · exact SimpleGraph.Adj.reachable (Or.inl (Or.inl ⟨by decide, by omega, hx⟩))
          exact (h0 a ha6).symm.trans (h0 b hb6)
        · have hb6 : ¬ b.val < 6 := fun h ↦ ha6 (hiff.2 h)
          have h6 : ∀ x : Fin 12, ¬ x.val < 6 → graphTwoK33.Reachable 6 x := fun x hx ↦ by
            by_cases hx9 : x.val < 9
            · exact (SimpleGraph.Adj.reachable (v := (9 : Fin 12))
                (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩))).trans
                (SimpleGraph.Adj.reachable (Or.inr (Or.inr ⟨by decide, by omega, hx9⟩)))
            · exact SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨by decide, by decide, by omega⟩))
          exact (h6 a ha6).symm.trans (h6 b hb6)
    have hc_supp : ∀ x : Fin 12, x ∈ c.supp ↔ (x.val < 6 ↔ x₀.val < 6) := fun x ↦ by
      have : x ∈ c.supp ↔ graphTwoK33.Reachable x x₀ := by
        change graphTwoK33.connectedComponentMk x = c ↔ _
        rw [← hx₀]
        exact SimpleGraph.ConnectedComponent.eq
      exact this.trans (hreach_same x x₀)
    by_cases hx₀6 : x₀.val < 6
    · refine ⟨{
        toFun := fun x ↦ ⟨x.1.val, (hc_supp x.1).1 x.2 |>.2 hx₀6⟩
        invFun := fun y ↦ ⟨⟨y.val, by omega⟩, (hc_supp ⟨y.val, by omega⟩).2 (by simp [hx₀6, y.2])⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := by
          intro a b
          have ha6 : a.1.val < 6 := ((hc_supp a.1).1 a.2).2 hx₀6
          have hb6 : b.1.val < 6 := ((hc_supp b.1).1 b.2).2 hx₀6
          change graphK33.Adj ⟨a.1.val, ha6⟩ ⟨b.1.val, hb6⟩ ↔ graphTwoK33.Adj a.1 b.1
          simp only [graphK33, graphTwoK33]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl (Or.inl ⟨h1, h2, hb6⟩)
            · exact Or.inl (Or.inr ⟨h1, ha6, h2⟩)
          · rintro ((⟨h1, h2, _⟩ | ⟨h1, _, h3⟩) | (⟨h1, _, _⟩ | ⟨h1, _, _⟩))
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h3⟩
            · omega
            · omega }⟩
    · refine ⟨{
        toFun := fun x ↦ ⟨x.1.val - 6, by
          have hx6 : ¬ x.1.val < 6 := fun h ↦ hx₀6 (((hc_supp x.1).1 x.2).1 h)
          omega⟩
        invFun := fun y ↦ ⟨⟨y.val + 6, by omega⟩, (hc_supp ⟨y.val + 6, by omega⟩).2
          (by simp [hx₀6])⟩
        left_inv := fun ⟨⟨v, hv⟩, hmem⟩ ↦ by
          have hv6 : ¬ v < 6 := fun h ↦ hx₀6 (((hc_supp ⟨v, hv⟩).1 hmem).1 h)
          apply Subtype.ext; apply Fin.ext; dsimp; omega
        right_inv := fun ⟨v, hv⟩ ↦ by apply Fin.ext; dsimp; omega
        map_rel_iff' := by
          intro a b
          have ha6 : ¬ a.1.val < 6 := fun h ↦ hx₀6 (((hc_supp a.1).1 a.2).1 h)
          have hb6 : ¬ b.1.val < 6 := fun h ↦ hx₀6 (((hc_supp b.1).1 b.2).1 h)
          change graphK33.Adj ⟨a.1.val - 6, _⟩ ⟨b.1.val - 6, _⟩ ↔ graphTwoK33.Adj a.1 b.1
          simp only [graphK33, graphTwoK33]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
            · exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
          · rintro ((⟨h1, _, _⟩ | ⟨_, h2, _⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩))
            · omega
            · omega
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr ⟨by omega, by omega⟩ }⟩
  have hK33 := conTriple_graphK33
  have hcomp_vals : ∀ c : graphTwoK33.ConnectedComponent,
      let _ : Fintype c.supp := Fintype.ofFinite _
      @maxLeafConnected c.supp (Fintype.ofFinite _) c.toSimpleGraph = 4 ∧
      (conConcepts c.toSimpleGraph).vcDim = 4 ∧
      rtd (conConcepts c.toSimpleGraph) = 4 := by
    intro c
    dsimp only
    let _ : Fintype c.supp := Fintype.ofFinite _
    obtain ⟨e⟩ := hcomp_iso c
    have hell_c : maxLeafConnected c.toSimpleGraph = 4 := by
      rw [maxLeafConnected_congr e, hK33.2.1]
    have hcon_eq : (conConcepts c.toSimpleGraph).image (Finset.map e.toEquiv.toEmbedding) =
        conConcepts graphK33 := by
      ext S
      rw [Finset.mem_image]
      constructor
      · rintro ⟨Y, hY, rfl⟩
        rw [mem_conConcepts]
        intro a b
        rcases Finset.mem_map.1 (Finset.mem_coe.1 a.2) with ⟨a', ha', haEq⟩
        rcases Finset.mem_map.1 (Finset.mem_coe.1 b.2) with ⟨b', hb', hbEq⟩
        obtain ⟨p⟩ := (mem_conConcepts.1 hY) ⟨a', ha'⟩ ⟨b', hb'⟩
        have hlift : ∀ {u w : (Y : Set c.supp)},
            (c.toSimpleGraph.induce (Y : Set c.supp)).Walk u w →
            (graphK33.induce ((Y.map e.toEquiv.toEmbedding : Finset (Fin 6)) : Set (Fin 6))).Walk
              ⟨e u.1, Finset.mem_coe.2 (Finset.mem_map.2 ⟨u.1, Finset.mem_coe.1 u.2, rfl⟩)⟩
              ⟨e w.1, Finset.mem_coe.2 (Finset.mem_map.2 ⟨w.1, Finset.mem_coe.1 w.2, rfl⟩)⟩ := by
          intro u w q
          induction q with
          | nil => exact SimpleGraph.Walk.nil
          | @cons u v w huv _ ih =>
            exact SimpleGraph.Walk.cons
              (show (graphK33.induce _).Adj
                ⟨e u.1, Finset.mem_coe.2 (Finset.mem_map.2 ⟨u.1, Finset.mem_coe.1 u.2, rfl⟩)⟩
                ⟨e v.1, Finset.mem_coe.2 (Finset.mem_map.2 ⟨v.1, Finset.mem_coe.1 v.2, rfl⟩)⟩
                from e.map_rel_iff.2 huv) ih
        have haS : a = ⟨e a', Finset.mem_coe.2 (Finset.mem_map.2 ⟨a', ha', rfl⟩)⟩ :=
          Subtype.ext haEq.symm
        have hbS : b = ⟨e b', Finset.mem_coe.2 (Finset.mem_map.2 ⟨b', hb', rfl⟩)⟩ :=
          Subtype.ext hbEq.symm
        rw [haS, hbS]; exact ⟨hlift p⟩
      · intro hS
        refine ⟨S.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
        · rw [mem_conConcepts]
          intro a b
          rcases Finset.mem_map.1 (Finset.mem_coe.1 a.2) with ⟨a', ha', haEq⟩
          rcases Finset.mem_map.1 (Finset.mem_coe.1 b.2) with ⟨b', hb', hbEq⟩
          obtain ⟨p⟩ := (mem_conConcepts.1 hS) ⟨a', ha'⟩ ⟨b', hb'⟩
          have hlift : ∀ {u w : (S : Set (Fin 6))},
              (graphK33.induce (S : Set (Fin 6))).Walk u w →
              (c.toSimpleGraph.induce
                ((S.map e.symm.toEquiv.toEmbedding : Finset c.supp) : Set c.supp)).Walk
                ⟨e.symm u.1,
                  Finset.mem_coe.2 (Finset.mem_map.2 ⟨u.1, Finset.mem_coe.1 u.2, rfl⟩)⟩
                ⟨e.symm w.1,
                  Finset.mem_coe.2 (Finset.mem_map.2 ⟨w.1, Finset.mem_coe.1 w.2, rfl⟩)⟩ := by
            intro u w q
            induction q with
            | nil => exact SimpleGraph.Walk.nil
            | @cons u v w huv _ ih =>
              exact SimpleGraph.Walk.cons
                (show (c.toSimpleGraph.induce _).Adj
                  ⟨e.symm u.1,
                    Finset.mem_coe.2 (Finset.mem_map.2 ⟨u.1, Finset.mem_coe.1 u.2, rfl⟩)⟩
                  ⟨e.symm v.1,
                    Finset.mem_coe.2 (Finset.mem_map.2 ⟨v.1, Finset.mem_coe.1 v.2, rfl⟩)⟩
                  from e.symm.map_rel_iff.2 huv) ih
          have haS : a = ⟨e.symm a', Finset.mem_coe.2 (Finset.mem_map.2 ⟨a', ha', rfl⟩)⟩ :=
            Subtype.ext haEq.symm
          have hbS : b = ⟨e.symm b', Finset.mem_coe.2 (Finset.mem_map.2 ⟨b', hb', rfl⟩)⟩ :=
            Subtype.ext hbEq.symm
          rw [haS, hbS]; exact ⟨hlift p⟩
        · ext x
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, hEq⟩
            have hEq' : y = x := by simpa using hEq
            exact hEq' ▸ hy
          · intro hx
            exact ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
    have hvcd_c : (conConcepts c.toSimpleGraph).vcDim = 4 := by
      rw [← vcDim_image_map e.toEquiv.toEmbedding (conConcepts c.toSimpleGraph), hcon_eq,
        hK33.2.2.2]
    have hrtd_c : rtd (conConcepts c.toSimpleGraph) = 4 := by
      rw [← rtd_image_map e.toEquiv.toEmbedding (conConcepts c.toSimpleGraph), hcon_eq, hK33.2.2.1]
    exact ⟨hell_c, hvcd_c, hrtd_c⟩
  let c₀ : graphTwoK33.ConnectedComponent := graphTwoK33.connectedComponentMk 0
  have hell_two : maxLeafParam graphTwoK33 = 4 := by
    apply le_antisymm
    · rw [maxLeafParam_le_iff]
      intro c; exact (hcomp_vals c).1.le
    · have := maxLeafConnected_component_le_maxLeafParam c₀ (inst := Fintype.ofFinite _)
      have h4 := (hcomp_vals c₀).1
      omega
  have hvcd_two : (conConcepts graphTwoK33).vcDim = 4 := by
    apply le_antisymm
    · let _ : Fintype graphTwoK33.ConnectedComponent := Fintype.ofFinite _
      have hsup := vcDim_conConcepts_eq_sup_components graphTwoK33
      dsimp only at hsup
      rw [hsup]
      exact Finset.sup_le fun c _ ↦ (hcomp_vals c).2.1.le
    · exact hell_two ▸ maxLeafParam_le_vcDim_conConcepts graphTwoK33
  have hrtd_er_ge5 : 5 ≤ rtd ((conConcepts graphTwoK33).erase ∅) :=
    five_le_tdMin_twoK33Ge2.trans (tdMin_le_rtd_of_subset twoK33Ge2_subset_erase)
  have hrtd_ge5 : 5 ≤ rtd (conConcepts graphTwoK33) :=
    hrtd_er_ge5.trans (rtd_mono (Finset.erase_subset _ _))
  have hrtd_le5 : rtd (conConcepts graphTwoK33) ≤ 5 := by
    have := rtd_conConcepts_le_maxLeafParam_add_one graphTwoK33
    omega
  have hrtd_er_le5 : rtd ((conConcepts graphTwoK33).erase ∅) ≤ 5 :=
    (rtd_mono (Finset.erase_subset _ _)).trans hrtd_le5
  have hvcd_er_eq4 : ((conConcepts graphTwoK33).erase ∅).vcDim = 4 := by
    apply le_antisymm
    · exact (Finset.vcDim_mono (Finset.erase_subset _ _)).trans (le_of_eq hvcd_two)
    · have hshat :
          ((conConcepts graphTwoK33).erase ∅).Shatters ({1, 2, 4, 5} : Finset (Fin 12)) := by
        intro S hS
        have hC : ({0, 3} : Finset (Fin 12)) ∪ S ∈ twoK33Ge2 := by
          refine twoK33_bip_mem_ge2 (A := {0, 1, 2}) (B := {3, 4, 5}) (by decide)
            (fun a ha b hb ↦ by fin_cases a <;> fin_cases b <;> simp [graphTwoK33] at ha hb ⊢)
            ?_ ⟨0, by simp⟩ ⟨3, by simp⟩
          intro x hx
          rcases Finset.mem_union.1 hx with h | h
          · fin_cases x <;> simp at h ⊢
          · have := hS h; fin_cases x <;> simp at this ⊢
        refine ⟨{0, 3} ∪ S, twoK33Ge2_subset_erase hC, ?_⟩
        ext x
        rw [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx4, hx03 | hxS⟩
          · fin_cases x <;> simp at hx4 hx03
          · exact hxS
        · intro hxS; exact ⟨hS hxS, Or.inr hxS⟩
      have hcard4 : ({1, 2, 4, 5} : Finset (Fin 12)).card = 4 := by decide
      simpa [hcard4] using hshat.card_le_vcDim
  refine ⟨hell_two, hvcd_two, by omega, by omega, hvcd_er_eq4, fun c ↦ (hcomp_vals c).2.2⟩

/-- Explicit universal refutation of the literal disconnected Theorem `th:con-rtd-vcd`
(`main.tex:1093-1095`): it is false that $\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G)) \le
\mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G))$ holds for all finite graphs $G$. -/
theorem not_thConRtdVcd_disconnected :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      rtd (conConcepts G) ≤ (conConcepts G).vcDim := by
  intro hall
  have hle := hall (Fin 12) graphTwoK33
  have href := conTriple_twoK33_refutation
  omega

/-- Explicit universal refutation of literal Remark `rem:components` Eq. (`eq:components-rtd`,
`main.tex:803-804`) without the `+ 1` additive term: $\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G))$
can strictly exceed the maximum of $\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G_c))$ over the
connected components $G_c$ of $G$. -/
theorem not_eqComponentsRtd_without_add_one :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
      rtd (conConcepts G) = Finset.univ.sup fun c : G.ConnectedComponent ↦
        let _ : Fintype c.supp := Fintype.ofFinite _
        rtd (conConcepts c.toSimpleGraph) := by
  classical
  intro hall
  have hEq := hall (Fin 12) graphTwoK33
  dsimp only at hEq
  have href := conTriple_twoK33_refutation
  have hle : rtd (conConcepts graphTwoK33) ≤ 4 :=
    hEq.le.trans (Finset.sup_le fun c _ ↦ (href.2.2.2.2.2 c).le)
  have h5 : rtd (conConcepts graphTwoK33) = 5 := href.2.2.1
  omega

end DisconnectedRefutation

end Papers.arxiv_2502_09453
