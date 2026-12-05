module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enno Adler, Stefan Böttcher, Rita Hartel,
   "Compressing Hypergraphs using Suffix Sorting", arXiv:2506.05023,
   https://arxiv.org/abs/2506.05023. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05023.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith

/-!
# Suffix Order (Theorem 1), Edge Reconstruction, and CSA Properties (`arXiv:2506.05023`)

This module proves the structural properties of Algorithm 1 (`constructT`), exact edge
reconstruction from `T`, **Theorem 1 (`theorem:suffix_order`)**, its CSA sign corollary and
no-runs remark, the unary-degree characterization of bitvector `D`, the `rank_D`/`select_D`
formulas for `T[SA[i]]`, `S(v)`, and `degree(v)`, and the single-cycle rotation recovery property
of `Ψ_CSA`.

## Main results

- `Papers.arxiv_2506_05023.constructT_length`, `Papers.arxiv_2506_05023.constructT_count`:
  `|T| = M_G` and `count(T, v) = degree(v)`.
- `Papers.arxiv_2506_05023.reconstructEdges_constructT`: partitioning `T` after every position
  `i` with `T[i] ≥ T[i + 1]` recovers `sortedEdges G` (`arXiv:2506.05023`, Section "Construction").
- `Papers.arxiv_2506_05023.drop_edgeStart_strictAnti`: edge-start suffix reversal lemma
  `edgeStart k₁ < edgeStart k₂ ↔ T.drop (edgeStart k₂) < T.drop (edgeStart k₁)`.
- `Papers.arxiv_2506_05023.theorem_suffix_order`: **Theorem 1 (`theorem:suffix_order`)** — if
  `T[j + 1] ≤ T[j]`, then `T[j + 1 ..] < T[j ..]`.
- `Papers.arxiv_2506_05023.psiCSA_lt_iff_le`, `Papers.arxiv_2506_05023.psiCSA_gt_iff_lt`:
  for non-final `SA[i] < M_G - 1`, `Ψ_CSA[i] < i ↔ T[SA[i] + 1] ≤ T[SA[i]]`.
- `Papers.arxiv_2506_05023.no_adjacent_eq_of_no_duplicate_loops`: remark after Theorem 1.
- `Papers.arxiv_2506_05023.bitvectorD_getElem_eq_true_iff`,
  `Papers.arxiv_2506_05023.rankD_sub_one_eq_text_sa`,
  `Papers.arxiv_2506_05023.mem_nodeInterval_iff`,
  `Papers.arxiv_2506_05023.degree_eq_nodeInterval_len`: exact `D`, `rank_D`, and `select_D`
  formulas.
- `Papers.arxiv_2506_05023.psiCSA_single_cycle`,
  `Papers.arxiv_2506_05023.psiCSA_recovers_rotation`: `Ψ_CSA` has one cycle of length `M_G`
  and recovers a rotation of `T`.
-/

public section

namespace Papers.arxiv_2506_05023

open Cslib.Algorithms.Lean.SuffixArray

section EdgeListStructure

/-- Predicate characterizing an ordered list of nonempty, strictly ascending hyperedges sorted in
standard descending lexicographic order (`descLex`). -/
@[expose] def IsOrderedEdgeList (edges : List (List ℕ)) : Prop :=
  (∀ e ∈ edges, e ≠ [] ∧ e.Pairwise (· < ·)) ∧ edges.Pairwise descLex

/-- Starting position of edge `k` in `edges.flatten`. -/
@[expose] def edgeStart (edges : List (List ℕ)) (k : ℕ) : ℕ :=
  (edges.take k).flatten.length

/-- `edgeStart edges 0 = 0`. -/
@[simp] theorem edgeStart_zero (edges : List (List ℕ)) : edgeStart edges 0 = 0 := rfl

/-- Step recurrence for `edgeStart`. -/
theorem edgeStart_succ (edges : List (List ℕ)) {k : ℕ} (hk : k < edges.length) :
    edgeStart edges (k + 1) = edgeStart edges k + edges[k].length := by
  simp only [edgeStart, List.take_succ_eq_append_getElem hk, List.flatten_append,
    List.length_append, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- `edgeStart` on a cons list for successor index. -/
theorem edgeStart_cons_succ (e : List ℕ) (es : List (List ℕ)) (k : ℕ) :
    edgeStart (e :: es) (k + 1) = e.length + edgeStart es k := by
  simp [edgeStart]

/-- `edgeStart` at `edges.length` equals `edges.flatten.length`. -/
theorem edgeStart_length (edges : List (List ℕ)) :
    edgeStart edges edges.length = edges.flatten.length := by
  simp [edgeStart]

/-- Dropping `edgeStart edges k` from `edges.flatten` leaves `(edges.drop k).flatten`. -/
theorem drop_edgeStart_flatten (edges : List (List ℕ)) (k : ℕ) :
    edges.flatten.drop (edgeStart edges k) = (edges.drop k).flatten := by
  conv_lhs => rw [← List.take_append_drop k edges, List.flatten_append]
  simp [edgeStart]

/-- `edgeStart` is monotone on `0 ≤ k ≤ edges.length`. -/
theorem edgeStart_mono (edges : List (List ℕ)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hk₂ : k₂ ≤ edges.length) : edgeStart edges k₁ ≤ edgeStart edges k₂ := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0; exact le_rfl
  | succ k₂ ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · rw [edgeStart_succ edges (by omega)]
      exact le_trans (ih (by omega) (by omega)) (Nat.le_add_right _ _)

/-- `edgeStart` is strictly monotone on `0 ≤ k ≤ edges.length` when every edge is nonempty. -/
theorem edgeStart_strictMono {edges : List (List ℕ)} (hne : ∀ e ∈ edges, e ≠ []) {k₁ k₂ : ℕ}
    (hk : k₁ < k₂) (hk₂ : k₂ ≤ edges.length) :
    edgeStart edges k₁ < edgeStart edges k₂ := by
  induction k₂ with
  | zero => omega
  | succ k₂ ih =>
    have hpos : 0 < edges[k₂].length := List.length_pos_iff.mpr (hne _ (List.getElem_mem _))
    rw [edgeStart_succ edges (by omega)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · omega
    · have := ih hlt (by omega)
      omega

/-- Every `edgeStart edges k` with `k < edges.length` is strictly less than `edges.flatten.length`
when all edges are nonempty. -/
theorem edgeStart_lt_flatten {edges : List (List ℕ)} (hne : ∀ e ∈ edges, e ≠ []) {k : ℕ}
    (hk : k < edges.length) : edgeStart edges k < edges.flatten.length := by
  rw [← edgeStart_length edges]
  exact edgeStart_strictMono hne hk le_rfl

/-- Every T-position `p < edges.flatten.length` lies in a unique edge block
`[edgeStart edges k, edgeStart edges k + edges[k].length)` and satisfies
`edges.flatten[p] = edges[k][p - edgeStart edges k]`. -/
theorem exists_edge_block (edges : List (List ℕ)) {p : ℕ} (hp : p < edges.flatten.length) :
    ∃ (k : ℕ) (hk : k < edges.length)
      (hge : edgeStart edges k ≤ p) (hlt : p < edgeStart edges k + edges[k].length),
      edges.flatten[p] = edges[k][p - edgeStart edges k]'(by omega) := by
  induction edges generalizing p with
  | nil => simp at hp
  | cons e es ih =>
    have hp' : p < e.length + es.flatten.length := by
      simpa only [List.flatten_cons, List.length_append] using hp
    by_cases h1 : p < e.length
    · refine ⟨0, Nat.zero_lt_succ _, Nat.zero_le _, by simpa using h1, ?_⟩
      simp [List.getElem_append_left h1]
    · obtain ⟨k, hk, hge, hlt, hval⟩ := ih (p := p - e.length) (by omega)
      refine ⟨k + 1, Nat.succ_lt_succ hk, ?_, ?_, ?_⟩
      · rw [edgeStart_cons_succ]; omega
      · rw [edgeStart_cons_succ]; simp only [List.getElem_cons_succ]; omega
      · have hflat : (e :: es).flatten[p]'hp = es.flatten[p - e.length]'(by omega) := by
          simp [List.getElem_append_right (by omega : e.length ≤ p)]
        rw [hflat, hval]
        simp only [List.getElem_cons_succ, edgeStart_cons_succ]
        congr 1
        omega

/-- Uniqueness of the edge block containing a position `p`. -/
theorem edge_block_unique {edges : List (List ℕ)} {p k₁ k₂ : ℕ}
    (hk₁ : k₁ < edges.length) (hk₂ : k₂ < edges.length)
    (h1a : edgeStart edges k₁ ≤ p) (h1b : p < edgeStart edges k₁ + edges[k₁].length)
    (h2a : edgeStart edges k₂ ≤ p) (h2b : p < edgeStart edges k₂ + edges[k₂].length) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := edgeStart_mono edges (k₁ := k₁ + 1) (k₂ := k₂) (by omega) hk₂.le
    rw [edgeStart_succ edges hk₁] at hle
    omega
  · have hle := edgeStart_mono edges (k₁ := k₂ + 1) (k₂ := k₁) (by omega) hk₁.le
    rw [edgeStart_succ edges hk₂] at hle
    omega

/-- Explicit formula for `nextTInBlocks` on any position `p` inside edge block `k`. -/
theorem nextTInBlocks_eq_of_block (s : ℕ) (edges : List (List ℕ)) {k p : ℕ}
    (hk : k < edges.length)
    (hge : s + edgeStart edges k ≤ p) (hlt : p < s + edgeStart edges k + edges[k].length) :
    nextTInBlocks s edges p =
      if p + 1 < s + edgeStart edges k + edges[k].length then p + 1 else s + edgeStart edges k := by
  induction edges generalizing s k with
  | nil => simp at hk
  | cons e es ih =>
    cases k with
    | zero =>
      simp only [edgeStart_zero, add_zero, List.getElem_cons_zero] at hge hlt ⊢
      exact nextTInBlocks_cons_lt s e es hlt
    | succ k =>
      simp only [edgeStart_cons_succ, List.getElem_cons_succ] at hge hlt ⊢
      have hnot : ¬ p < s + e.length := by omega
      rw [nextTInBlocks_cons_ge s e es hnot]
      have hrec := ih (s + e.length) (Nat.lt_of_succ_lt_succ hk) (by omega) (by omega)
      simpa [Nat.add_assoc] using hrec

/-- Within an `IsOrderedEdgeList`, the first element of edge `k` is at least the first element of
edge `k'`, for `k ≤ k'`. -/
theorem head_ge_head_of_descLex {e₁ e₂ : List ℕ} (h1 : e₁ ≠ []) (h2 : e₂ ≠ [])
    (hle : descLex e₁ e₂) : e₂[0]'(List.length_pos_iff.mpr h2) ≤
      e₁[0]'(List.length_pos_iff.mpr h1) := by
  cases e₁ with
  | nil => exact (h1 rfl).elim
  | cons a t₁ =>
    cases e₂ with
    | nil => exact (h2 rfl).elim
    | cons b t₂ =>
      simp only [List.getElem_cons_zero]
      by_contra hgt
      push Not at hgt
      have hlt : a :: t₁ < b :: t₂ := List.Lex.rel hgt
      exact not_lt_of_ge hle hlt

private theorem flatten_getElem_next_edgeStart {edges : List (List ℕ)}
    (hE : IsOrderedEdgeList edges) {k p : ℕ} (hk : k < edges.length)
    (hp1 : p + 1 < edges.flatten.length) (hend : p + 1 = edgeStart edges (k + 1)) :
    ∃ (hk1 : k + 1 < edges.length) (hne_k : edges[k] ≠ []) (hne_k1 : edges[k + 1] ≠ []),
      edges.flatten[p + 1]'hp1 = edges[k + 1][0]'(List.length_pos_iff.mpr hne_k1) ∧
      descLex edges[k] edges[k + 1] ∧
      edges[k + 1][0]'(List.length_pos_iff.mpr hne_k1) ≤
        edges[k][0]'(List.length_pos_iff.mpr hne_k) := by
  have hk1 : k + 1 < edges.length := by
    by_contra hge_len
    have hlen : k + 1 = edges.length := by omega
    rw [hend, hlen, edgeStart_length] at hp1
    exact lt_irrefl _ hp1
  have hne_k : edges[k] ≠ [] := (hE.1 _ (List.getElem_mem hk)).1
  have hne_k1 : edges[k + 1] ≠ [] := (hE.1 _ (List.getElem_mem hk1)).1
  have hp1_val : edges.flatten[p + 1]'hp1 = edges[k + 1][0]'(List.length_pos_iff.mpr hne_k1) := by
    obtain ⟨k', hk', ha, hb, hv⟩ := exists_edge_block edges hp1
    have hpos : 0 < edges[k + 1].length := List.length_pos_iff.mpr hne_k1
    have hkk := edge_block_unique hk1 hk' (by omega) (by omega) ha hb
    subst hkk
    simpa [hend] using hv
  have hdesc : descLex edges[k] edges[k + 1] :=
    List.pairwise_iff_getElem.mp hE.2 k (k + 1) hk hk1 (Nat.lt_succ_self k)
  exact ⟨hk1, hne_k, hne_k1, hp1_val, hdesc, head_ge_head_of_descLex hne_k hne_k1 hdesc⟩

/-- For an `IsOrderedEdgeList`, at any non-final position `p` with `p + 1 < T.length`,
`T[p] < T[p + 1]` holds iff `p` and `p + 1` belong to the same edge block. -/
theorem getElem_lt_succ_iff_same_block {edges : List (List ℕ)} (hE : IsOrderedEdgeList edges)
    {k p : ℕ} (hk : k < edges.length)
    (hge : edgeStart edges k ≤ p) (hlt : p < edgeStart edges k + edges[k].length)
    (hp1 : p + 1 < edges.flatten.length) :
    edges.flatten[p] < edges.flatten[p + 1] ↔ p + 1 < edgeStart edges k + edges[k].length := by
  have hp_val : edges.flatten[p] = edges[k][p - edgeStart edges k]'(by omega) := by
    obtain ⟨k', hk', ha, hb, hv⟩ := exists_edge_block edges (by omega : p < edges.flatten.length)
    have hkk := edge_block_unique hk hk' hge hlt ha hb
    subst hkk
    exact hv
  by_cases hsame : p + 1 < edgeStart edges k + edges[k].length
  · have hp1_val : edges.flatten[p + 1] = edges[k][p + 1 - edgeStart edges k]'(by omega) := by
      obtain ⟨k', hk', ha, hb, hv⟩ := exists_edge_block edges hp1
      have hkk := edge_block_unique hk hk' (by omega) hsame ha hb
      subst hkk
      exact hv
    rw [hp_val, hp1_val]
    have hpw := (hE.1 edges[k] (List.getElem_mem hk)).2
    have hinc := List.pairwise_iff_getElem.mp hpw (p - edgeStart edges k)
      (p + 1 - edgeStart edges k) (by omega) (by omega) (by omega)
    exact ⟨fun _ => hsame, fun _ => hinc⟩
  · have hend : p + 1 = edgeStart edges (k + 1) := by
      rw [edgeStart_succ edges hk]; omega
    obtain ⟨_, hne_k, _, hp1_val, _, hhead⟩ :=
      flatten_getElem_next_edgeStart hE hk hp1 hend
    have hfirst_le : edges[k][0]'(List.length_pos_iff.mpr hne_k) ≤
        edges[k][p - edgeStart edges k]'(by omega) := by
      rcases Nat.eq_zero_or_pos (p - edgeStart edges k) with h0 | hpos
      · simp [h0]
      · exact (List.pairwise_iff_getElem.mp (hE.1 _ (List.getElem_mem hk)).2
          0 (p - edgeStart edges k) (List.length_pos_iff.mpr hne_k) (by omega) hpos).le
    rw [hp_val, hp1_val]
    exact ⟨fun h => absurd h (not_lt_of_ge (le_trans hhead hfirst_le)), fun h => (hsame h).elim⟩

end EdgeListStructure

section ConstructTProperties

variable {E : Type*}

/-- Each `sortedEdge e` is strictly increasing. -/
theorem sortedEdge_pairwise_lt (e : Finset ℕ) : (sortedEdge e).Pairwise (· < ·) :=
  ((e.pairwise_sort (· ≤ ·)).and (e.sort_nodup (· ≤ ·))).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2

/-- The length of `sortedEdge e` is `e.card`. -/
@[simp] theorem sortedEdge_length (e : Finset ℕ) : (sortedEdge e).length = e.card :=
  e.length_sort (· ≤ ·)

/-- Membership in `sortedEdge e` is equivalent to membership in `e`. -/
@[simp] theorem mem_sortedEdge_iff {e : Finset ℕ} {v : ℕ} : v ∈ sortedEdge e ↔ v ∈ e :=
  Finset.mem_sort (· ≤ ·)

/-- `sortedEdge e` has no duplicate elements. -/
theorem sortedEdge_nodup (e : Finset ℕ) : (sortedEdge e).Nodup :=
  e.sort_nodup (· ≤ ·)

/-- Each vertex appears in `sortedEdge e` once if `v ∈ e` and zero times otherwise. -/
theorem sortedEdge_count (e : Finset ℕ) (v : ℕ) :
    (sortedEdge e).count v = if v ∈ e then 1 else 0 := by
  by_cases hv : v ∈ e
  · simp [hv, List.Nodup.count (sortedEdge_nodup e), mem_sortedEdge_iff]
  · have hnot : v ∉ sortedEdge e := fun h => hv (mem_sortedEdge_iff.mp h)
    simp [hv, List.count_eq_zero.mpr hnot]

/-- `sortedEdges G` is a permutation (as a multiset) of `edgeListMultiset G`. -/
theorem sortedEdges_coe (G : MultiHypergraph ℕ E) :
    (sortedEdges G : Multiset (List ℕ)) = edgeListMultiset G :=
  Multiset.sort_eq (edgeListMultiset G) descLex

/-- `sortedEdges G` is sorted in descending lexicographic order (`descLex`). -/
theorem sortedEdges_pairwise (G : MultiHypergraph ℕ E) :
    (sortedEdges G).Pairwise descLex :=
  Multiset.pairwise_sort (edgeListMultiset G) descLex

/-- Under `HasNonemptyEdges G`, `sortedEdges G` is an `IsOrderedEdgeList`. -/
theorem sortedEdges_isOrderedEdgeList {G : MultiHypergraph ℕ E} (hG : HasNonemptyEdges G) :
    IsOrderedEdgeList (sortedEdges G) := by
  refine ⟨fun l hl => ?_, sortedEdges_pairwise G⟩
  have hmem : l ∈ edgeListMultiset G := by
    rw [← sortedEdges_coe G]
    exact hl
  obtain ⟨e, he, rfl⟩ := mem_edgeListMultiset.mp hmem
  refine ⟨?_, sortedEdge_pairwise_lt (G.inc e)⟩
  have hpos : 0 < (sortedEdge (G.inc e)).length := by
    rw [sortedEdge_length]
    exact Finset.card_pos.mpr (hG e he)
  exact List.ne_nil_of_length_pos hpos

/-- The length of `constructT G` equals `totalRank G = M_G`. -/
theorem constructT_length (G : MultiHypergraph ℕ E) :
    (constructT G).length = totalRank G := by
  rw [constructT_length_eq_flatten, List.length_flatten]
  have h1 : ((sortedEdges G).map List.length).sum =
      ((sortedEdges G : Multiset (List ℕ)).map List.length).sum := rfl
  rw [h1, sortedEdges_coe, sum_length_edgeListMultiset]

/-- The number of occurrences of vertex `v` in `constructT G` equals `G.degree v`. -/
theorem constructT_count (G : MultiHypergraph ℕ E) (v : ℕ) :
    (constructT G).count v = G.degree v := by
  rw [count_constructT_eq_sum]
  have h1 : ((sortedEdges G).map (List.count v)).sum =
      ((sortedEdges G : Multiset (List ℕ)).map (List.count v)).sum := rfl
  rw [h1, sortedEdges_coe, sum_count_edgeListMultiset]

/-- Every symbol occurring in `constructT G` belongs to `G.verts`. -/
theorem mem_verts_of_mem_constructT {G : MultiHypergraph ℕ E} {v : ℕ}
    (hv : v ∈ constructT G) : v ∈ G.verts := by
  obtain ⟨l, hl, hvl⟩ := mem_constructT_iff.mp hv
  have hmem : l ∈ edgeListMultiset G := by
    rw [← sortedEdges_coe G]
    exact hl
  obtain ⟨e, he, rfl⟩ := mem_edgeListMultiset.mp hmem
  exact G.inc_subset_verts he (mem_sortedEdge_iff.mp hvl)

end ConstructTProperties

section EdgeReconstruction

private theorem reconstructEdgesAux_append {l rest : List ℕ} {acc : List ℕ} {prev : ℕ}
    (hinc : (prev :: l).Pairwise (· < ·))
    (hcut : ∀ y ys, rest = y :: ys → y ≤ (prev :: l).getLast (List.cons_ne_nil _ _)) :
    reconstructEdgesAux prev acc (l ++ rest) =
      (acc.reverse ++ l) :: reconstructEdges rest := by
  induction l generalizing prev acc with
  | nil =>
    cases rest with
    | nil =>
      rw [List.nil_append, reconstructEdgesAux_nil, reconstructEdges_nil, List.append_nil]
    | cons y ys =>
      have hle : y ≤ prev := hcut y ys rfl
      have hnot : ¬ prev < y := not_lt_of_ge hle
      rw [List.nil_append, reconstructEdgesAux_cons_ge hnot, reconstructEdges_cons, List.append_nil]
  | cons a l' ih =>
    have hpa : prev < a := (List.pairwise_cons.mp hinc).1 a List.mem_cons_self
    have hinc' : (a :: l').Pairwise (· < ·) := (List.pairwise_cons.mp hinc).2
    have hcut' : ∀ y ys, rest = y :: ys → y ≤ (a :: l').getLast (List.cons_ne_nil _ _) := by
      intro y ys hrest
      simpa using hcut y ys hrest
    rw [List.cons_append, reconstructEdgesAux_cons_lt hpa, ih hinc' hcut']
    simp

/-- Reconstructing edges by splitting after every position `i` with `T[i] ≥ T[i + 1]` recovers
any `IsOrderedEdgeList` from its flattened text. -/
theorem reconstructEdges_flatten {edges : List (List ℕ)} (hE : IsOrderedEdgeList edges) :
    reconstructEdges edges.flatten = edges := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    have he_ne : e ≠ [] := (hE.1 e List.mem_cons_self).1
    have he_inc : e.Pairwise (· < ·) := (hE.1 e List.mem_cons_self).2
    have hE_es : IsOrderedEdgeList es :=
      ⟨fun e' he' => hE.1 e' (List.mem_cons_of_mem _ he'), (List.pairwise_cons.mp hE.2).2⟩
    cases e with
    | nil => exact (he_ne rfl).elim
    | cons a l =>
      rw [List.flatten_cons, List.cons_append, reconstructEdges_cons]
      have hcut : ∀ y ys, es.flatten = y :: ys → y ≤ (a :: l).getLast (List.cons_ne_nil _ _) := by
        intro y ys hflat
        cases es with
        | nil => simp at hflat
        | cons e₂ es' =>
          have he₂_ne : e₂ ≠ [] := (hE.1 e₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
          cases e₂ with
          | nil => exact (he₂_ne rfl).elim
          | cons b l₂ =>
            simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hflat
            have hby : b = y := hflat.1
            subst hby
            have hdesc : descLex (a :: l) (b :: l₂) :=
              (List.pairwise_cons.mp hE.2).1 (b :: l₂) List.mem_cons_self
            have hba : b ≤ a := head_ge_head_of_descLex (List.cons_ne_nil _ _)
              (List.cons_ne_nil _ _) hdesc
            have ha_le_last : a ≤ (a :: l).getLast (List.cons_ne_nil _ _) := by
              cases l with
              | nil => exact le_rfl
              | cons c l' =>
                exact ((List.pairwise_cons.mp he_inc).1 _
                  (List.getLast_mem (List.cons_ne_nil c l'))).le
            exact le_trans hba ha_le_last
      rw [reconstructEdgesAux_append he_inc hcut, ih hE_es]
      simp

/-- **Edge reconstruction from `T`** (`arXiv:2506.05023`, Section "Construction"): partitioning
`constructT G` after every position `i` where `T[i] ≥ T[i + 1]` recovers `sortedEdges G`. -/
theorem reconstructEdges_constructT {E : Type*} {G : MultiHypergraph ℕ E}
    (hG : HasNonemptyEdges G) :
    reconstructEdges (constructT G) = sortedEdges G :=
  reconstructEdges_flatten (sortedEdges_isOrderedEdgeList hG)

end EdgeReconstruction

section SuffixOrderTheorem

/-- Prepending a common prefix preserves strict lexicographic order on lists. -/
theorem append_lt_append_left {α : Type*} [LinearOrder α] (p : List α) {l₁ l₂ : List α}
    (h : l₁ < l₂) : p ++ l₁ < p ++ l₂ := by
  induction p with
  | nil => simpa using h
  | cons a p ih =>
    simp only [List.cons_append]
    exact List.lex_cons_iff.mpr ih

private theorem list_not_lt_nil {α : Type*} [LinearOrder α] (l : List α) : ¬ l < [] := by
  intro h
  exact nomatch h

private theorem list_cons_lt_cons_iff {α : Type*} [LinearOrder α] {a : α} {l₁ l₂ : List α} :
    a :: l₁ < a :: l₂ ↔ l₁ < l₂ :=
  List.lex_cons_iff

private theorem list_lt_append_of_lt {e₁ e₂ t rest : List ℕ}
    (he₁ : e₁.Pairwise (· < ·)) (he₂_inc : e₂.Pairwise (· < ·))
    (he₂ : e₂ ≠ []) (hlt : e₂ < e₁)
    (ht : ∀ y ys, t = y :: ys → y ≤ e₂[0]'(List.length_pos_iff.mpr he₂)) :
    e₂ ++ t < e₁ ++ rest := by
  induction e₂ generalizing e₁ with
  | nil => exact (he₂ rfl).elim
  | cons a t₂ ih =>
    cases e₁ with
    | nil => exact (list_not_lt_nil _ hlt).elim
    | cons b t₁ =>
      simp only [List.cons_append]
      rcases lt_trichotomy a b with hab | rfl | hab
      · exact List.Lex.rel hab
      · rw [list_cons_lt_cons_iff] at hlt ⊢
        cases t₂ with
        | nil =>
          cases t₁ with
          | nil => exact (lt_irrefl [] hlt).elim
          | cons c t₁' =>
            have hac : a < c := (List.pairwise_cons.mp he₁).1 c List.mem_cons_self
            cases t with
            | nil => exact List.Lex.nil
            | cons y ys =>
              have hya : y ≤ a := ht y ys rfl
              exact List.Lex.rel (lt_of_le_of_lt hya hac)
        | cons a' t₂' =>
          have ht₁_inc : t₁.Pairwise (· < ·) := (List.pairwise_cons.mp he₁).2
          have ht₂_inc : (a' :: t₂').Pairwise (· < ·) := (List.pairwise_cons.mp he₂_inc).2
          have haa' : a < a' := (List.pairwise_cons.mp he₂_inc).1 a' List.mem_cons_self
          exact ih ht₁_inc ht₂_inc (List.cons_ne_nil _ _) hlt fun y ys hty =>
            le_trans (ht y ys hty) haa'.le
      · exact absurd hlt (not_lt_of_gt (List.Lex.rel hab))

/-- For an `IsOrderedEdgeList`, dropping the first edge yields a strictly smaller suffix. -/
theorem flatten_tail_lt_cons {e₁ e₂ : List ℕ} {es : List (List ℕ)}
    (hE : IsOrderedEdgeList (e₁ :: e₂ :: es)) :
    (e₂ :: es).flatten < (e₁ :: e₂ :: es).flatten := by
  induction es generalizing e₁ e₂ with
  | nil =>
    have h1 := hE.1 e₁ List.mem_cons_self
    have h2 := hE.1 e₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hdesc : e₂ ≤ e₁ := (List.pairwise_cons.mp hE.2).1 e₂ List.mem_cons_self
    rcases lt_or_eq_of_le hdesc with hlt | rfl
    · simpa using list_lt_append_of_lt (t := []) (rest := e₂) h1.2 h2.2 h2.1 hlt
        (fun _ _ h => absurd h.symm (List.cons_ne_nil _ _))
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      conv_lhs => rw [← List.append_nil e₂]
      exact append_lt_append_left e₂ (by cases e₂ with
        | nil => exact (h2.1 rfl).elim
        | cons _ _ => exact List.Lex.nil)
  | cons e₃ es' ih =>
    have h1 := hE.1 e₁ List.mem_cons_self
    have h2 := hE.1 e₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 := hE.1 e₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hdesc12 : e₂ ≤ e₁ := (List.pairwise_cons.mp hE.2).1 e₂ List.mem_cons_self
    have hE_tail : IsOrderedEdgeList (e₂ :: e₃ :: es') :=
      ⟨fun e he => hE.1 e (List.mem_cons_of_mem _ he), (List.pairwise_cons.mp hE.2).2⟩
    rcases lt_or_eq_of_le hdesc12 with hlt | rfl
    · have hdesc23 : descLex e₂ e₃ := (List.pairwise_cons.mp hE_tail.2).1 e₃ List.mem_cons_self
      have ht : ∀ y ys, (e₃ :: es').flatten = y :: ys →
          y ≤ e₂[0]'(List.length_pos_iff.mpr h2.1) := by
        intro y ys hflat
        cases e₃ with
        | nil => exact (h3.1 rfl).elim
        | cons c t₃ =>
          simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hflat
          rw [← hflat.1]
          exact head_ge_head_of_descLex h2.1 (List.cons_ne_nil _ _) hdesc23
      simp only [List.flatten_cons]
      exact list_lt_append_of_lt h1.2 h2.2 h2.1 hlt ht
    · simp only [List.flatten_cons]
      exact append_lt_append_left e₂ (ih hE_tail)

/-- **Master Edge-Start Reversal Lemma**: for an `IsOrderedEdgeList`, later edge start positions
produce strictly smaller suffixes of `edges.flatten`. -/
theorem drop_edgeStart_strictAnti {edges : List (List ℕ)} (hE : IsOrderedEdgeList edges)
    {k₁ k₂ : ℕ} (hk : k₁ < k₂) (hk₂ : k₂ < edges.length) :
    edges.flatten.drop (edgeStart edges k₂) < edges.flatten.drop (edgeStart edges k₁) := by
  induction k₂ with
  | zero => omega
  | succ k₂ ih =>
    have hstep : edges.flatten.drop (edgeStart edges (k₂ + 1)) <
        edges.flatten.drop (edgeStart edges k₂) := by
      rw [drop_edgeStart_flatten, drop_edgeStart_flatten]
      have hdrop_k2 : edges.drop k₂ = edges[k₂] :: edges[k₂ + 1] :: edges.drop (k₂ + 2) := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hk₂]
      have hdrop_k21 : edges.drop (k₂ + 1) = edges[k₂ + 1] :: edges.drop (k₂ + 2) :=
        List.drop_eq_getElem_cons hk₂
      rw [hdrop_k2, hdrop_k21]
      have hE_drop : IsOrderedEdgeList (edges.drop k₂) :=
        ⟨fun e he => hE.1 e (List.mem_of_mem_drop he), hE.2.drop⟩
      rw [hdrop_k2] at hE_drop
      exact flatten_tail_lt_cons hE_drop
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · exact hstep
    · exact lt_trans hstep (ih hlt (by omega))

/-- Equivalence form of the Edge-Start Reversal Lemma: `k₁ < k₂ ↔ T[start k₂..] < T[start k₁..]`. -/
theorem drop_edgeStart_lt_iff {edges : List (List ℕ)} (hE : IsOrderedEdgeList edges)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < edges.length) (hk₂ : k₂ < edges.length) :
    edges.flatten.drop (edgeStart edges k₂) < edges.flatten.drop (edgeStart edges k₁) ↔
      k₁ < k₂ := by
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (drop_edgeStart_strictAnti hE hgt hk₁)
  · intro hlt
    exact drop_edgeStart_strictAnti hE hlt hk₂

/-- General list form of **Theorem 1 (`theorem:suffix_order`)**: for any `IsOrderedEdgeList`,
if `T[j + 1] ≤ T[j]` then `T[j + 1 ..] < T[j ..]`. -/
theorem suffix_order_of_isOrderedEdgeList {edges : List (List ℕ)} (hE : IsOrderedEdgeList edges)
    {j : ℕ} (hj1 : j + 1 < edges.flatten.length)
    (hle : edges.flatten[j + 1] ≤ edges.flatten[j]'(by omega)) :
    edges.flatten.drop (j + 1) < edges.flatten.drop j := by
  set T := edges.flatten
  have hj : j < T.length := by omega
  rcases lt_or_eq_of_le hle with hlt | heq
  · rw [List.drop_eq_getElem_cons hj1, List.drop_eq_getElem_cons hj]
    exact List.Lex.rel hlt
  · obtain ⟨k, hk, hge, hlt_blk, hj_val⟩ := exists_edge_block edges hj
    have hnot_same : ¬ j + 1 < edgeStart edges k + edges[k].length := by
      intro hsame
      have hlt_step := (getElem_lt_succ_iff_same_block hE hk hge hlt_blk hj1).mpr hsame
      exact not_lt_of_ge hle hlt_step
    have hend : j + 1 = edgeStart edges (k + 1) := by
      rw [edgeStart_succ edges hk]; omega
    obtain ⟨hk1, hne_k, _, hj1_val, _, hhead⟩ :=
      flatten_getElem_next_edgeStart hE hk hj1 hend
    have hj_is_start : j = edgeStart edges k := by
      by_contra hne_start
      have hpos_off : 0 < j - edgeStart edges k := by omega
      have hstrict := List.pairwise_iff_getElem.mp (hE.1 _ (List.getElem_mem hk)).2
        0 (j - edgeStart edges k) (List.length_pos_iff.mpr hne_k) (by omega) hpos_off
      rw [hj_val, hj1_val] at heq
      omega
    rw [hend, hj_is_start]
    exact drop_edgeStart_strictAnti hE (Nat.lt_succ_self k) hk1

/-- **Theorem 1 (`theorem:suffix_order`, `arXiv:2506.05023`, Appendix A)**:
Let `T = constructT G` be constructed under standard descending lexicographic edge order.
If `T[j + 1] ≤ T[j]`, then `T[j + 1 ..] < T[j ..]`. -/
theorem theorem_suffix_order {E : Type*} {G : MultiHypergraph ℕ E} (hG : HasNonemptyEdges G)
    {j : ℕ} (hj1 : j + 1 < (constructT G).length)
    (hle : (constructT G)[j + 1] ≤ (constructT G)[j]'(by omega)) :
    (constructT G).drop (j + 1) < (constructT G).drop j :=
  suffix_order_of_isOrderedEdgeList (sortedEdges_isOrderedEdgeList hG) hj1 hle

/-- Corollary of Theorem 1 (`arXiv:2506.05023`, Section "Construction"): for any non-final
T-position `j = SA[i] < M_G - 1`, `Ψ_CSA[i] < i` holds iff `T[j + 1] ≤ T[j]`. -/
theorem psiCSA_lt_iff_le {E : Type*} {G : MultiHypergraph ℕ E} (hG : HasNonemptyEdges G)
    (i : Fin (constructT G).length)
    (hnotlast : (saPerm (constructT G) i).val + 1 < (constructT G).length) :
    psiCSA (constructT G) i < i ↔
      (constructT G)[(saPerm (constructT G) i).val + 1]'hnotlast ≤
        (constructT G)[(saPerm (constructT G) i).val]'(saPerm (constructT G) i).isLt := by
  have hsa := isSuffixArray_suffixArray (constructT G)
  have hsa_psi :
      (saPerm (constructT G) (psiCSA (constructT G) i)).val =
        (saPerm (constructT G) i).val + 1 := by
    rw [saPerm_psiCSA_val]
    exact Nat.mod_eq_of_lt hnotlast
  have hlt_iff : psiCSA (constructT G) i < i ↔
      (constructT G).drop (saPerm (constructT G) (psiCSA (constructT G) i)).val <
        (constructT G).drop (saPerm (constructT G) i).val := by
    have h := hsa.lt_iff_drop_lt (r := (psiCSA (constructT G) i).val) (r' := i.val)
      (by rw [hsa.length_eq]; exact (psiCSA (constructT G) i).isLt)
      (by rw [hsa.length_eq]; exact i.isLt)
    exact h
  rw [hlt_iff, hsa_psi]
  constructor
  · intro hdrop
    by_contra hgt
    push Not at hgt
    rw [List.drop_eq_getElem_cons hnotlast,
      List.drop_eq_getElem_cons (saPerm (constructT G) i).isLt] at hdrop
    exact lt_asymm hdrop (List.Lex.rel hgt)
  · intro hle
    exact theorem_suffix_order hG hnotlast hle

/-- Corollary of Theorem 1 (`arXiv:2506.05023`, Section "Construction"): for any non-final
T-position `j = SA[i] < M_G - 1`, `i < Ψ_CSA[i]` holds iff `T[j] < T[j + 1]`. -/
theorem psiCSA_gt_iff_lt {E : Type*} {G : MultiHypergraph ℕ E} (hG : HasNonemptyEdges G)
    (i : Fin (constructT G).length)
    (hnotlast : (saPerm (constructT G) i).val + 1 < (constructT G).length) :
    i < psiCSA (constructT G) i ↔
      (constructT G)[(saPerm (constructT G) i).val]'(saPerm (constructT G) i).isLt <
        (constructT G)[(saPerm (constructT G) i).val + 1]'hnotlast := by
  have hne : psiCSA (constructT G) i ≠ i := by
    intro heq
    have hsa := congrArg (fun x => (saPerm (constructT G) x).val) heq
    rw [saPerm_psiCSA_val, Nat.mod_eq_of_lt hnotlast] at hsa
    omega
  have hlt := psiCSA_lt_iff_le hG i hnotlast
  constructor
  · intro hgt
    by_contra hle
    push Not at hle
    exact lt_asymm hgt (hlt.mpr hle)
  · intro hlt_val
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact absurd (hlt.mp h1) (not_le_of_gt hlt_val)
    · exact h2

/-- Remark after Theorem 1 (`arXiv:2506.05023`, Appendix A): if `G` has no duplicate loops at any
single vertex, then `constructT G` has no adjacent equal symbols (no runs of length `≥ 2`). -/
theorem no_adjacent_eq_of_no_duplicate_loops {E : Type*} {G : MultiHypergraph ℕ E}
    (hG : HasNonemptyEdges G)
    (hloops : ∀ v, (G.edges.filter fun e => G.inc e = {v}).card ≤ 1)
    {j : ℕ} (hj1 : j + 1 < (constructT G).length) :
    (constructT G)[j]'(by omega) ≠ (constructT G)[j + 1] := by
  classical
  intro heq
  set edges := sortedEdges G
  have hE : IsOrderedEdgeList edges := sortedEdges_isOrderedEdgeList hG
  have hj1' : j + 1 < edges.flatten.length := hj1
  have hj : j < edges.flatten.length := by omega
  obtain ⟨k, hk, hge, hlt_blk, hj_val⟩ := exists_edge_block edges hj
  have hnot_same : ¬ j + 1 < edgeStart edges k + edges[k].length := by
    intro hsame
    have hlt_step := (getElem_lt_succ_iff_same_block hE hk hge hlt_blk hj1').mpr hsame
    exact ne_of_lt hlt_step heq
  have hend : j + 1 = edgeStart edges (k + 1) := by
    rw [edgeStart_succ edges hk]; omega
  obtain ⟨hk1, hne_k, hne_k1, hj1_val, hdesc, hhead⟩ :=
    flatten_getElem_next_edgeStart hE hk hj1' hend
  have heq' : edges.flatten[j]'hj = edges.flatten[j + 1]'hj1' := heq
  have hj_start : j = edgeStart edges k := by
    by_contra hne_s
    have hpos_off : 0 < j - edgeStart edges k := by omega
    have hstrict := List.pairwise_iff_getElem.mp (hE.1 _ (List.getElem_mem hk)).2
      0 (j - edgeStart edges k) (List.length_pos_iff.mpr hne_k) (by omega) hpos_off
    rw [hj_val, hj1_val] at heq'
    omega
  set v := edges.flatten[j]'hj
  have hek_eq : edges[k] = [v] := by
    have hlen1 : edges[k].length = 1 := by omega
    cases h : edges[k] with
    | nil => simp [h] at hlen1
    | cons a l =>
      cases l with
      | nil =>
        have : a = v := by
          have := hj_val
          simp only [hj_start, Nat.sub_self, h, List.getElem_cons_zero] at this
          exact this.symm
        rw [this]
      | cons _ _ => simp [h] at hlen1
  have hek1_eq : edges[k + 1] = [v] := by
    have hv1 : edges[k + 1][0]'(List.length_pos_iff.mpr hne_k1) = v := by
      rw [← hj1_val, ← heq']
    cases h : edges[k + 1] with
    | nil => exact (hne_k1 h).elim
    | cons a l =>
      have hav : a = v := by simpa [h] using hv1
      subst hav
      cases l with
      | nil => rfl
      | cons b l' =>
        rw [hek_eq, h] at hdesc
        have hlt : [v] < v :: b :: l' := List.lex_cons_iff.mpr List.Lex.nil
        exact absurd hlt (not_lt_of_ge hdesc)
  have hcount2 : 2 ≤ edges.count [v] := by
    have hsub : ([v] :: [v] :: []).Sublist edges := by
      have hdrop := List.drop_eq_getElem_cons hk
      rw [List.drop_eq_getElem_cons hk1] at hdrop
      have hsub1 : ([edges[k], edges[k + 1]]).Sublist (edges.drop k) := by
        rw [hdrop]
        exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
      rw [hek_eq, hek1_eq] at hsub1
      exact hsub1.trans (List.drop_sublist k edges)
    simpa using hsub.count_le [v]
  have hcount_eq : edges.count [v] = (G.edges.filter fun e => G.inc e = {v}).card := by
    have hcoe : edges.count [v] = (edgeListMultiset G).count [v] := by
      rw [← sortedEdges_coe G]
      convert (Multiset.coe_count [v] edges).symm
    rw [hcoe, count_edgeListMultiset]
    change (G.edges.val.filter fun e => [v] = sortedEdge (G.inc e)).card =
      (G.edges.val.filter fun e => G.inc e = {v}).card
    congr 1
    refine Multiset.filter_congr fun e _ => ?_
    constructor
    · intro hs
      ext x
      rw [← mem_sortedEdge_iff, ← hs, List.mem_singleton, Finset.mem_singleton]
    · intro hs
      rw [hs, sortedEdge_singleton]
  have hle1 := hloops v
  omega

end SuffixOrderTheorem

section BitvectorDAndPsiCSA

variable {E : Type*}

/-- Prefix sum of vertex degrees `prefixDeg G v = ∑ u < v, degree(u)`. -/
noncomputable def prefixDeg (G : MultiHypergraph ℕ E) (v : ℕ) : ℕ :=
  ∑ u ∈ Finset.range v, G.degree u

/-- `prefixDeg G 0 = 0`. -/
@[simp] theorem prefixDeg_zero (G : MultiHypergraph ℕ E) : prefixDeg G 0 = 0 := by
  simp [prefixDeg]

/-- Step formula for `prefixDeg`. -/
theorem prefixDeg_succ (G : MultiHypergraph ℕ E) (v : ℕ) :
    prefixDeg G (v + 1) = prefixDeg G v + G.degree v := by
  simp [prefixDeg, Finset.sum_range_succ]

/-- For a valid hypergraph, `prefixDeg G |V_G| = totalRank G = M_G`. -/
theorem prefixDeg_verts_card {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) :
    prefixDeg G G.verts.card = totalRank G := by
  rw [prefixDeg, ← hG.verts_eq_range, totalRank_eq_sum_degree]

/-- `prefixDeg G` is monotone. -/
theorem prefixDeg_mono (G : MultiHypergraph ℕ E) {u v : ℕ} (h : u ≤ v) :
    prefixDeg G u ≤ prefixDeg G v :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- For a valid hypergraph, `prefixDeg G` is strictly monotone on `0 ≤ u < v ≤ |V_G|`. -/
theorem prefixDeg_strictMono {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) {u v : ℕ}
    (huv : u < v) (hv : v ≤ G.verts.card) :
    prefixDeg G u < prefixDeg G v := by
  induction v with
  | zero => omega
  | succ v ih =>
    rw [prefixDeg_succ]
    have hpos : 0 < G.degree v := hG.pos_degree v (hG.mem_verts_iff.mpr (by omega))
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ huv) with rfl | hlt
    · omega
    · have := ih hlt (by omega)
      omega

/-- The first characters `T[SA[i]]` of the sorted suffixes are nondecreasing in `i`. -/
theorem text_saPerm_mono {α : Type*} [LinearOrder α] (T : List α) {i j : Fin T.length}
    (hij : i ≤ j) :
    T[(saPerm T i).val]'(saPerm T i).isLt ≤ T[(saPerm T j).val]'(saPerm T j).isLt := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hsa := isSuffixArray_suffixArray T
    have hdrop : T.drop (saPerm T i).val < T.drop (saPerm T j).val := by
      have := hsa.drop_lt_drop (r := i.val) (r' := j.val) hlt
        (by rw [hsa.length_eq]; exact j.isLt)
      simpa only [saPerm_apply_val] using this
    rw [List.drop_eq_getElem_cons (saPerm T i).isLt,
      List.drop_eq_getElem_cons (saPerm T j).isLt] at hdrop
    by_contra hgt
    push Not at hgt
    exact lt_asymm hdrop (List.Lex.rel hgt)

private theorem card_filter_text_saPerm_eq {G : MultiHypergraph ℕ E} (v : ℕ) :
    (Finset.univ.filter fun i : Fin (constructT G).length =>
      (constructT G)[(saPerm (constructT G) i).val]'(saPerm _ i).isLt = v).card = G.degree v := by
  have hbij :
      (Finset.univ.filter fun i : Fin (constructT G).length =>
        (constructT G)[(saPerm (constructT G) i).val]'(saPerm _ i).isLt = v).card =
      (Finset.univ.filter fun p : Fin (constructT G).length =>
        (constructT G)[p.val]'p.isLt = v).card := by
    refine Finset.card_bij (fun i _ => saPerm (constructT G) i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact (saPerm (constructT G)).injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(saPerm (constructT G)).symm p, ?_, Equiv.apply_symm_apply _ _⟩
      simp [hp]
  rw [hbij]
  have hrank := rankT_eq_card_filter (constructT G) (constructT G).length v
  have hge : rankT (constructT G) (constructT G).length v = (constructT G).count v :=
    rankT_of_ge (constructT G) v (by omega)
  rw [hge, constructT_count] at hrank
  rw [hrank]
  congr 1
  ext p
  simp

private theorem card_filter_text_saPerm_lt {G : MultiHypergraph ℕ E} (v : ℕ) :
    (Finset.univ.filter fun i : Fin (constructT G).length =>
      (constructT G)[(saPerm (constructT G) i).val]'(saPerm _ i).isLt < v).card =
      prefixDeg G v := by
  induction v with
  | zero => simp [prefixDeg]
  | succ v ih =>
    rw [prefixDeg_succ, ← ih, ← card_filter_text_saPerm_eq (G := G) v]
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin (constructT G).length =>
          (constructT G)[(saPerm (constructT G) i).val]'(saPerm _ i).isLt < v)
        (Finset.univ.filter fun i : Fin (constructT G).length =>
          (constructT G)[(saPerm (constructT G) i).val]'(saPerm _ i).isLt = v) := by
      rw [Finset.disjoint_filter]
      intro _ _ hlt heq
      omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega

/-- In `constructT G`, the suffix at SA-position `i` starts with a symbol `< v` iff
`i < prefixDeg G v`. -/
theorem text_saPerm_lt_iff {G : MultiHypergraph ℕ E} (v : ℕ) (i : Fin (constructT G).length) :
    (constructT G)[(saPerm (constructT G) i).val]'(saPerm _ i).isLt < v ↔
      i.val < prefixDeg G v := by
  set S := Finset.univ.filter fun j : Fin (constructT G).length =>
    (constructT G)[(saPerm (constructT G) j).val]'(saPerm _ j).isLt < v
  have hcard : S.card = prefixDeg G v := card_filter_text_saPerm_lt v
  have hdown : ∀ j k : Fin (constructT G).length, j ≤ k → k ∈ S → j ∈ S := by
    intro j k hjk hk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact lt_of_le_of_lt (text_saPerm_mono (constructT G) hjk) hk
  have hS_eq : S = Finset.univ.filter fun j : Fin (constructT G).length => j.val < S.card := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      have hsub :
          (Finset.univ.filter fun k : Fin (constructT G).length => k.val ≤ j.val) ⊆ S := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact hdown k j hk hj
      have hcard_le := Finset.card_le_card hsub
      have hcard_init :
          (Finset.univ.filter fun k : Fin (constructT G).length => k.val ≤ j.val).card =
            j.val + 1 := by
        have hbij :
            (Finset.univ.filter fun k : Fin (constructT G).length => k.val ≤ j.val).card =
              (Finset.range (j.val + 1)).card := by
          refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact Finset.mem_range.mpr (by omega)
          · intro _ _ _ _ h
            exact Fin.ext h
          · intro n hn
            have hn' : n < j.val + 1 := Finset.mem_range.mp hn
            refine ⟨⟨n, by omega⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
        rw [hbij, Finset.card_range]
      omega
    · intro hjlt
      by_contra hnot
      have hsub :
          S ⊆ Finset.univ.filter fun k : Fin (constructT G).length => k.val < j.val := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        push Not at hge
        exact hnot (hdown j k hge hk)
      have hcard_le := Finset.card_le_card hsub
      have hcard_init :
          (Finset.univ.filter fun k : Fin (constructT G).length => k.val < j.val).card =
            j.val := by
        have hbij :
            (Finset.univ.filter fun k : Fin (constructT G).length => k.val < j.val).card =
              (Finset.range j.val).card := by
          refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact Finset.mem_range.mpr hk
          · intro _ _ _ _ h
            exact Fin.ext h
          · intro n hn
            have hn' : n < j.val := Finset.mem_range.mp hn
            refine ⟨⟨n, by omega⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hn'
        rw [hbij, Finset.card_range]
      omega
  have hmem : i ∈ S ↔ i.val < prefixDeg G v := by
    rw [hS_eq, hcard]
    simp
  simpa [S] using hmem

/-- In `constructT G`, the suffix at SA-position `i` starts with vertex `v` iff
`prefixDeg G v ≤ i < prefixDeg G (v + 1)`. -/
theorem text_saPerm_eq_iff {G : MultiHypergraph ℕ E} (v : ℕ) (i : Fin (constructT G).length) :
    (constructT G)[(saPerm (constructT G) i).val]'(saPerm _ i).isLt = v ↔
      prefixDeg G v ≤ i.val ∧ i.val < prefixDeg G (v + 1) := by
  have h1 := text_saPerm_lt_iff (G := G) v i
  have h2 := text_saPerm_lt_iff (G := G) (v + 1) i
  omega

/-- **Unary-degree characterization of `D`** (`arXiv:2506.05023`, Section "Construction"):
for a valid hypergraph `G`, `D[k] = true` iff `k = prefixDeg G v` for some `v ≤ |V_G|`. -/
theorem bitvectorD_getElem_eq_true_iff {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G)
    {k : ℕ} (hk : k < (bitvectorD (constructT G)).length) :
    (bitvectorD (constructT G))[k]'hk = true ↔ ∃ v ≤ G.verts.card, k = prefixDeg G v := by
  have hlen : (bitvectorD (constructT G)).length = (constructT G).length + 1 :=
    bitvectorD_length (constructT G)
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : k < (constructT G).length + 1)) with
    hlt | rfl
  · rw [bitvectorD_getElem_lt (constructT G) ⟨k, hlt⟩]
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceDIte, true_iff]
      exact ⟨0, Nat.zero_le _, rfl⟩
    · simp only [hk0, ↓reduceDIte, decide_eq_true_eq]
      set a := (constructT G)[(saPerm (constructT G) ⟨k - 1, by omega⟩).val]'(saPerm _ _).isLt
      set b := (constructT G)[(saPerm (constructT G) ⟨k, hlt⟩).val]'(saPerm _ _).isLt
      have ha_mem : a ∈ G.verts := mem_verts_of_mem_constructT (List.getElem_mem _)
      have hb_mem : b ∈ G.verts := mem_verts_of_mem_constructT (List.getElem_mem _)
      have ha_lt : a < G.verts.card := hG.mem_verts_iff.mp ha_mem
      have hb_lt : b < G.verts.card := hG.mem_verts_iff.mp hb_mem
      have ha_rng := (text_saPerm_eq_iff (G := G) a ⟨k - 1, by omega⟩).mp rfl
      have hb_rng := (text_saPerm_eq_iff (G := G) b ⟨k, hlt⟩).mp rfl
      simp only at ha_rng hb_rng
      have hab : a ≤ b := text_saPerm_mono (constructT G) (i := ⟨k - 1, by omega⟩) (j := ⟨k, hlt⟩)
        (by change k - 1 ≤ k; omega)
      constructor
      · intro hlt_ab
        refine ⟨b, hb_lt.le, ?_⟩
        have hle_b : prefixDeg G (a + 1) ≤ prefixDeg G b := prefixDeg_mono G (by omega)
        omega
      · rintro ⟨v, hv_le, hkv⟩
        have hvb : v ≤ b := by
          by_contra hgt
          push Not at hgt
          have hle := prefixDeg_mono G (u := b + 1) (v := v) (by omega)
          omega
        have hav : a < v := by
          by_contra hge
          push Not at hge
          have hle := prefixDeg_mono G (u := v) (v := a) hge
          omega
        omega
  · rw [bitvectorD_last]
    exact ⟨fun _ => ⟨G.verts.card, le_rfl, by rw [prefixDeg_verts_card hG, constructT_length]⟩,
      fun _ => rfl⟩

/-- Total number of `true` bits in `bitvectorD (constructT G)` is `|V_G| + 1`. -/
theorem bitvectorD_count_true {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) :
    (bitvectorD (constructT G)).count true = G.verts.card + 1 := by
  set D := bitvectorD (constructT G)
  have hrank := rankT_eq_card_filter D D.length true
  rw [rankT_of_ge D true (by omega)] at hrank
  rw [hrank]
  have hbij :
      (Finset.univ.filter fun i : Fin D.length => i.val ≤ D.length ∧ D[i] = true).card =
      (Finset.range (G.verts.card + 1)).card := by
    refine Finset.card_bij (fun i hi =>
      Classical.choose ((bitvectorD_getElem_eq_true_iff hG i.isLt).mp
        (Finset.mem_filter.mp hi).2.2)) ?_ ?_ ?_
    · intro i hi
      have hspec := Classical.choose_spec
        ((bitvectorD_getElem_eq_true_iff hG i.isLt).mp (Finset.mem_filter.mp hi).2.2)
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := Classical.choose_spec
        ((bitvectorD_getElem_eq_true_iff hG i₁.isLt).mp (Finset.mem_filter.mp hi₁).2.2)
      have h2 := Classical.choose_spec
        ((bitvectorD_getElem_eq_true_iff hG i₂.isLt).mp (Finset.mem_filter.mp hi₂).2.2)
      apply Fin.ext
      rw [h1.2, h2.2, heq]
    · intro v hv
      have hv_le : v ≤ G.verts.card := by
        have := Finset.mem_range.mp hv; omega
      have hlt : prefixDeg G v < D.length := by
        have hle := prefixDeg_mono G hv_le
        rw [prefixDeg_verts_card hG, ← constructT_length G] at hle
        simp only [D, bitvectorD_length]; omega
      have htrue : D[prefixDeg G v]'hlt = true :=
        (bitvectorD_getElem_eq_true_iff hG hlt).mpr ⟨v, hv_le, rfl⟩
      refine ⟨⟨prefixDeg G v, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Nat.le_of_lt hlt, htrue⟩
      · have hspec := Classical.choose_spec
          ((bitvectorD_getElem_eq_true_iff hG hlt).mp htrue)
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h2
        · exact ne_of_lt (prefixDeg_strictMono hG h1 hv_le) hspec.2.symm
        · exact ne_of_lt (prefixDeg_strictMono hG h2 hspec.1) hspec.2
  rw [hbij, Finset.card_range]

/-- At any prefix-sum position `prefixDeg G v` (`v ≤ |V_G|`), `rank_D(prefixDeg G v, 1) = v + 1`. -/
theorem rankD_prefixDeg {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) {v : ℕ}
    (hv : v ≤ G.verts.card) :
    rankT (bitvectorD (constructT G)) (prefixDeg G v) true = v + 1 := by
  set D := bitvectorD (constructT G)
  rw [rankT_eq_card_filter]
  have hbij :
      (Finset.univ.filter fun i : Fin D.length => i.val ≤ prefixDeg G v ∧ D[i] = true).card =
      (Finset.range (v + 1)).card := by
    refine Finset.card_bij (fun i hi =>
      Classical.choose ((bitvectorD_getElem_eq_true_iff hG i.isLt).mp
        (Finset.mem_filter.mp hi).2.2)) ?_ ?_ ?_
    · intro i hi
      have hi_mem := Finset.mem_filter.mp hi
      have hspec := Classical.choose_spec
        ((bitvectorD_getElem_eq_true_iff hG i.isLt).mp hi_mem.2.2)
      have hle_v :
          Classical.choose ((bitvectorD_getElem_eq_true_iff hG i.isLt).mp hi_mem.2.2) ≤ v := by
        by_contra hgt
        push Not at hgt
        have := prefixDeg_strictMono hG hgt hspec.1
        omega
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := Classical.choose_spec
        ((bitvectorD_getElem_eq_true_iff hG i₁.isLt).mp (Finset.mem_filter.mp hi₁).2.2)
      have h2 := Classical.choose_spec
        ((bitvectorD_getElem_eq_true_iff hG i₂.isLt).mp (Finset.mem_filter.mp hi₂).2.2)
      apply Fin.ext
      rw [h1.2, h2.2, heq]
    · intro u hu
      have hu_le : u ≤ v := by
        have := Finset.mem_range.mp hu; omega
      have hlt : prefixDeg G u < D.length := by
        have hle := prefixDeg_mono G (le_trans hu_le hv)
        rw [prefixDeg_verts_card hG, ← constructT_length G] at hle
        simp only [D, bitvectorD_length]; omega
      have htrue : D[prefixDeg G u]'hlt = true :=
        (bitvectorD_getElem_eq_true_iff hG hlt).mpr ⟨u, le_trans hu_le hv, rfl⟩
      refine ⟨⟨prefixDeg G u, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨prefixDeg_mono G hu_le, htrue⟩
      · have hspec := Classical.choose_spec
          ((bitvectorD_getElem_eq_true_iff hG hlt).mp htrue)
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h2
        · exact ne_of_lt (prefixDeg_strictMono hG h1 (le_trans hu_le hv)) hspec.2.symm
        · exact ne_of_lt (prefixDeg_strictMono hG h2 hspec.1) hspec.2
  rw [hbij, Finset.card_range]

/-- `select_D(v + 1, 1) = prefixDeg G v` for all `v ≤ |V_G|` (`arXiv:2506.05023`, Section
"Construction"). -/
theorem selectD_eq_prefixDeg {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) {v : ℕ}
    (hv : v ≤ G.verts.card) :
    selectT (bitvectorD (constructT G)) (v + 1) true = prefixDeg G v := by
  set D := bitvectorD (constructT G)
  have hcnt : v + 1 ≤ D.count true := by
    rw [bitvectorD_count_true hG]; omega
  rw [selectT_eq_iff D true (by omega) hcnt]
  have hlt : prefixDeg G v < D.length := by
    have hle := prefixDeg_mono G hv
    rw [prefixDeg_verts_card hG, ← constructT_length G] at hle
    simp only [D, bitvectorD_length]; omega
  refine ⟨hlt, rankD_prefixDeg hG hv, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos v with rfl | hvpos
  · simp at hj
  · have hle_prev : j ≤ prefixDeg G v - 1 := by omega
    have hstep := rankT_at_pos D true hlt (by
      have := prefixDeg_strictMono hG hvpos hv
      simp at this; omega)
    have htrue : D[prefixDeg G v]'hlt = true :=
      (bitvectorD_getElem_eq_true_iff hG hlt).mpr ⟨v, hv, rfl⟩
    rw [rankD_prefixDeg hG hv, htrue] at hstep
    have hmono := rankT_mono D true hle_prev
    simp only [↓reduceIte] at hstep
    omega

/-- **Symbol recovery from `D`** (`arXiv:2506.05023`, Preliminaries):
for every SA-position `i < M_G`, `T[SA[i]] = rank_D(i, 1) - 1`. -/
theorem rankD_sub_one_eq_text_sa {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G)
    (i : Fin (constructT G).length) :
    rankT (bitvectorD (constructT G)) i.val true - 1 =
      (constructT G)[(saPerm (constructT G) i).val]'(saPerm _ i).isLt := by
  set D := bitvectorD (constructT G)
  set v := (constructT G)[(saPerm (constructT G) i).val]'(saPerm _ i).isLt
  have hv_lt : v < G.verts.card :=
    hG.mem_verts_iff.mp (mem_verts_of_mem_constructT (List.getElem_mem _))
  have hrng := (text_saPerm_eq_iff (G := G) v i).mp rfl
  have hge : v + 1 ≤ rankT D i.val true := by
    rw [← rankD_prefixDeg hG hv_lt.le]
    exact rankT_mono D true hrng.1
  have hlt : rankT D i.val true < v + 2 := by
    have hsel := selectD_eq_prefixDeg hG (v := v + 1) (by omega)
    have hcnt : v + 2 ≤ D.count true := by
      rw [bitvectorD_count_true hG]; omega
    have ⟨_, _, hmin⟩ := (selectT_eq_iff D true (by omega) hcnt).mp hsel
    exact hmin i.val hrng.2
  omega

/-- **Node SA-interval characterization** (`arXiv:2506.05023`, Section "Construction"):
for `v < |V_G|` and `i < M_G`, `i ∈ S(v) = [select_D(v + 1, 1), select_D(v + 2, 1))` iff
`T[SA[i]] = v`. -/
theorem mem_nodeInterval_iff {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) {v : ℕ}
    (hv : v < G.verts.card) (i : Fin (constructT G).length) :
    ((nodeInterval (constructT G) v).1 ≤ i.val ∧ i.val < (nodeInterval (constructT G) v).2) ↔
      (constructT G)[(saPerm (constructT G) i).val]'(saPerm _ i).isLt = v := by
  rw [nodeInterval_fst, nodeInterval_snd, selectD_eq_prefixDeg hG hv.le,
    selectD_eq_prefixDeg hG (v := v + 1) (by omega)]
  exact (text_saPerm_eq_iff (G := G) v i).symm

/-- Endpoint bounds of `nodeInterval`: `0 ≤ S(v).1 < S(v).2 ≤ M_G` for every `v < |V_G|`. -/
theorem nodeInterval_bounds {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) {v : ℕ}
    (hv : v < G.verts.card) :
    (nodeInterval (constructT G) v).1 < (nodeInterval (constructT G) v).2 ∧
      (nodeInterval (constructT G) v).2 ≤ (constructT G).length := by
  rw [nodeInterval_fst, nodeInterval_snd, selectD_eq_prefixDeg hG hv.le,
    selectD_eq_prefixDeg hG (v := v + 1) (by omega)]
  refine ⟨prefixDeg_strictMono hG (Nat.lt_succ_self v) (by omega), ?_⟩
  rw [constructT_length, ← prefixDeg_verts_card hG]
  exact prefixDeg_mono G (by omega)

/-- **Degree query formula** (`arXiv:2506.05023`, Section "Queries"):
`degree(v) = select_D(v + 2, 1) - select_D(v + 1, 1)` for every `v ∈ V_G`. -/
theorem degree_eq_nodeInterval_len {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) {v : ℕ}
    (hv : v < G.verts.card) :
    G.degree v = (nodeInterval (constructT G) v).2 - (nodeInterval (constructT G) v).1 := by
  rw [nodeInterval_fst, nodeInterval_snd, selectD_eq_prefixDeg hG hv.le,
    selectD_eq_prefixDeg hG (v := v + 1) (by omega), prefixDeg_succ]
  omega

/-- Iterated power of `shiftPerm`: `(shiftPerm n ^ k) j = (j + k) mod n`. -/
theorem shiftPerm_pow_val (n k : ℕ) (j : Fin n) :
    ((shiftPerm n ^ k) j).val = (j.val + k) % n := by
  induction k with
  | zero =>
    simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (((shiftPerm n ^ k) j).val + 1) % n = (j.val + (k + 1)) % n
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

/-- Conjugation formula for powers of `psiCSA`. -/
theorem psiCSA_pow_apply {α : Type*} [LinearOrder α] (T : List α) (k : ℕ) (i : Fin T.length) :
    (psiCSA T ^ k) i = (saPerm T).symm ((shiftPerm T.length ^ k) (saPerm T i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply, psiCSA_apply_eq,
      Equiv.apply_symm_apply]

/-- **Single-cycle property of `Ψ_CSA`** (`arXiv:2506.05023`, Preliminaries):
`Ψ_CSA` acts transitively on all `M_G` SA-positions, and `(Ψ_CSA ^ k) i = i ↔ |T| ∣ k`. -/
theorem psiCSA_single_cycle {α : Type*} [LinearOrder α] (T : List α) :
    (∀ i j : Fin T.length, ∃ k < T.length, (psiCSA T ^ k) i = j) ∧
      (∀ (k : ℕ) (i : Fin T.length), (psiCSA T ^ k) i = i ↔ T.length ∣ k) := by
  constructor
  · intro i j
    have hn : 0 < T.length := Nat.zero_lt_of_lt i.isLt
    let p := (saPerm T i).val
    let q := (saPerm T j).val
    have hp : p < T.length := (saPerm T i).isLt
    have hq : q < T.length := (saPerm T j).isLt
    let k := (q + T.length - p) % T.length
    refine ⟨k, Nat.mod_lt _ hn, ?_⟩
    rw [psiCSA_pow_apply]
    apply (saPerm T).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    rw [shiftPerm_pow_val]
    dsimp only [p, q, k]
    rw [Nat.add_mod_mod, show (saPerm T i).val + ((saPerm T j).val + T.length - (saPerm T i).val) =
      (saPerm T j).val + T.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
  · intro k i
    rw [psiCSA_pow_apply]
    have hiff : (saPerm T).symm ((shiftPerm T.length ^ k) (saPerm T i)) = i ↔
        ((shiftPerm T.length ^ k) (saPerm T i)).val = (saPerm T i).val := by
      constructor
      · intro h
        have h' := congrArg (fun x => (saPerm T x).val) h
        simpa using h'
      · intro h
        apply (saPerm T).injective
        rw [Equiv.apply_symm_apply]
        exact Fin.ext h
    rw [hiff, shiftPerm_pow_val]
    have hp : (saPerm T i).val < T.length := (saPerm T i).isLt
    constructor
    · intro hmod
      have hdiv := Nat.div_add_mod ((saPerm T i).val + k) T.length
      rw [hmod] at hdiv
      exact ⟨((saPerm T i).val + k) / T.length, by omega⟩
    · rintro ⟨m, rfl⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]

/-- **Rotation recovery from `(D, Ψ_CSA)`** (`arXiv:2506.05023`, Preliminaries):
computing `rank_D(Ψ_CSA^k[i], 1) - 1` along the cycle of `Ψ_CSA` retrieves `T.rotate SA[i]`. -/
theorem psiCSA_recovers_rotation {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G)
    (i : Fin (constructT G).length) :
    List.ofFn (fun k : Fin (constructT G).length =>
      rankT (bitvectorD (constructT G)) ((psiCSA (constructT G) ^ k.val) i).val true - 1) =
      (constructT G).rotate (saPerm (constructT G) i).val := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [List.getElem_ofFn, List.getElem_rotate]
    rw [rankD_sub_one_eq_text_sa hG]
    have hpos : (saPerm (constructT G) ((psiCSA (constructT G) ^ k) i)).val =
        ((saPerm (constructT G) i).val + k) % (constructT G).length := by
      rw [psiCSA_pow_apply, Equiv.apply_symm_apply, shiftPerm_pow_val]
    congr 1
    rw [hpos, Nat.add_comm]

end BitvectorDAndPsiCSA

end Papers.arxiv_2506_05023

