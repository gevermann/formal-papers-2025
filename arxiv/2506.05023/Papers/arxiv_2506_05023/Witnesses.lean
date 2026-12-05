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

public import Papers.arxiv_2506_05023.ContainsQuery
public import Papers.arxiv_2506_05023.ExistsQuery
public import Papers.arxiv_2506_05023.Analysis

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Concrete Witnesses, Paper Running Example `H`, and Counterexamples (`arXiv:2506.05023`)

This module provides:
1. **Joint non-vacuity witness (`exampleH`)**: the exact running example hypergraph `H` from
   `arXiv:2506.05023` (Preliminaries and Figures 1–3), with `V_H = {0, 1, 2, 3, 4}` and multiset
   of edges `[{0, 1, 2, 3}, {1, 2, 3}, {2}, {0, 1, 2, 4}, {2}]` (containing both rank-1 loops and
   duplicate edges), proving `IsValidHypergraph exampleH` together with exact values of `M_H`,
   `R`, `degree(2)`, `T`, `SA`, `D`, `Ψ`, `adjustPsiPadded`, `decompressEdges`, `containsQuery`,
   and `existsQuery`.
2. **Four concrete counterexample theorems** on valid hypergraphs (`IsValidHypergraph`) certifying
   each of the four repairable discrepancies documented in `README.md` (`## Formalization Notes`):
   - `counterexample_shortPrefixFirst_suffixOrder`: literal shorter-prefix-first edge ordering
     (`main.tex:141`) violates Theorem 1 (`theorem:suffix_order`) on `({0, 1}, {{0}, {0, 1}})`.
   - `counterexample_unpadded_adjustPsi` and `counterexample_unpadded_psiCSA_not_mono`: unpadded
     `adjustΨ` (`main.tex:178–201`) and unpadded `Ψ_CSA` (`main.tex:433`) fail without the
     top/bottom sentinels disclosed in the proof of Theorem 2 (`main.tex:441`).
   - `counterexample_strict_lt_decompression`: scanning only `Ψ[i] < i` (`main.tex:213`) drops all
     rank-1 loops on the paper's own running example `H` (whereas `Ψ[i] ≤ i` recovers `E_H`).
   - `counterexample_forward_exists`: the literal forward bounding-box `exists` procedure
     (`main.tex:254`) overcounts `Q = {0, 1, 2}` on simple loop-free hypergraph
     `({0, 1, 2, 3}, {{0, 2}, {0, 1, 2, 3}, {0, 1, 2}})` (returning `3`, and `2` for the `|S|`
     closing variant, vs. true multiplicity `1` returned by backward-search `existsQuery`).
-/

public section

namespace Papers.arxiv_2506_05023

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.SuffixArray

section ComputationHelpers

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem degree_eq_card_filter_dec {E : Type*} (G : MultiHypergraph ℕ E) (v : ℕ) :
    G.degree v = (G.edges.filter fun e => v ∈ G.inc e).card := by
  rw [MultiHypergraph.degree_def]
  congr 1
  ext e
  simp [MultiHypergraph.mem_incEdges_iff]

private theorem isValid_of_fin {n : ℕ} [NeZero n] (G : MultiHypergraph ℕ (Fin n))
    (hverts : G.verts = Finset.range G.verts.card)
    (hedges : G.edges = Finset.univ)
    (hinc : ∀ e : Fin n, (G.inc e).Nonempty)
    (hdeg : ∀ v ∈ G.verts, 0 < (G.edges.filter fun e => v ∈ G.inc e).card) :
    IsValidHypergraph G where
  verts_eq_range := hverts
  edges_nonempty := ⟨0, hedges ▸ Finset.mem_univ 0⟩
  nonempty_inc := fun e _ => hinc e
  pos_degree := fun v hv => by rw [degree_eq_card_filter_dec]; exact hdeg v hv

private theorem sortedEdge_eq_of_nodup {e : Finset ℕ} {l : List ℕ}
    (hsort : l.Pairwise (· < ·)) (hmem : ∀ x, x ∈ l ↔ x ∈ e) :
    sortedEdge e = l := by
  have h1 : (sortedEdge e).Pairwise (· ≤ ·) := (sortedEdge_pairwise_lt e).imp le_of_lt
  have h2 : l.Pairwise (· ≤ ·) := hsort.imp le_of_lt
  have hnd1 : (sortedEdge e).Nodup := (sortedEdge_pairwise_lt e).imp ne_of_lt
  have hnd2 : l.Nodup := hsort.imp ne_of_lt
  have hperm : (sortedEdge e).Perm l :=
    (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => mem_sortedEdge.trans (hmem x).symm
  exact hperm.eq_of_pairwise' h1 h2

private theorem sortedEdges_eq_of_list {E : Type*} {G : MultiHypergraph ℕ E}
    {l : List (List ℕ)} (hcoe : (l : Multiset (List ℕ)) = edgeListMultiset G)
    (hsort : l.Pairwise descLex) :
    sortedEdges G = l := by
  have h1 := sortedEdges_coe G
  have h2 : (sortedEdges G).Pairwise descLex := Multiset.pairwise_sort (edgeListMultiset G) descLex
  have hperm : (sortedEdges G).Perm l := Multiset.coe_eq_coe.mp (h1.trans hcoe.symm)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) h2 hsort

private theorem sortedEdgesShortPrefixFirst_eq_of_list {E : Type*} {G : MultiHypergraph ℕ E}
    {l : List (List ℕ)} (hcoe : (l : Multiset (List ℕ)) = edgeListMultiset G)
    (hsort : l.Pairwise descLexShortFirst) :
    sortedEdgesShortPrefixFirst G = l := by
  have h1 : (sortedEdgesShortPrefixFirst G : Multiset (List ℕ)) = edgeListMultiset G :=
    Multiset.sort_eq (edgeListMultiset G) descLexShortFirst
  have h2 : (sortedEdgesShortPrefixFirst G).Pairwise descLexShortFirst :=
    Multiset.pairwise_sort (edgeListMultiset G) descLexShortFirst
  have hperm : (sortedEdgesShortPrefixFirst G).Perm l := Multiset.coe_eq_coe.mp (h1.trans hcoe.symm)
  exact hperm.eq_of_pairwise (fun a b _ _ h1 h2 => Std.Antisymm.antisymm a b h1 h2) h2 hsort

private theorem suffixArray_eq_of_dec {α : Type*} [LinearOrder α] {T : List α} {sa : List ℕ}
    (h : IsSuffixArray T sa) :
    suffixArray T = sa :=
  ((isSuffixArray_iff_eq_suffixArray (w := T) (sa := sa)).mp h).symm

private theorem saPerm_val_eq {α : Type*} [LinearOrder α] {T : List α} {sa : List ℕ}
    (hsa : suffixArray T = sa) (i : Fin T.length) :
    (saPerm T i).val = sa.getD i.val 0 := by
  have hlen : sa.length = T.length := by
    rw [← hsa]; exact (isSuffixArray_suffixArray T).length_eq
  have hi : i.val < sa.length := by omega
  change (suffixArray T)[i.val]'_ = sa.getD i.val 0
  rw [getD_eq_getElem sa 0 hi]
  simp [hsa]

private theorem saPerm_symm_val_eq {α : Type*} [LinearOrder α] {T : List α} {sa : List ℕ}
    (hsa : suffixArray T = sa) (p : Fin T.length) :
    ((saPerm T).symm p).val = sa.idxOf p.val := by
  change (suffixArray T).idxOf p.val = sa.idxOf p.val
  rw [hsa]

private theorem psiCSA_val_eq {α : Type*} [LinearOrder α] {T : List α} {sa : List ℕ}
    (hsa : suffixArray T = sa) (i : Fin T.length) :
    (psiCSA T i).val = sa.idxOf ((sa.getD i.val 0 + 1) % T.length) := by
  change ((saPerm T).symm (shiftPerm T.length (saPerm T i))).val = _
  rw [saPerm_symm_val_eq hsa]
  change sa.idxOf (((saPerm T i).val + 1) % T.length) = _
  rw [saPerm_val_eq hsa]

private theorem psiOfEdges_val_eq {edges : List (List ℕ)} {sa : List ℕ}
    (hsa : suffixArray edges.flatten = sa) (i : Fin edges.flatten.length) :
    (psiOfEdges edges i).val = sa.idxOf (nextTInBlocks 0 edges (sa.getD i.val 0)) := by
  change ((saPerm edges.flatten).symm (edgeNextPerm edges (saPerm edges.flatten i))).val = _
  rw [saPerm_symm_val_eq hsa]
  change sa.idxOf (nextTInBlocks 0 edges (saPerm edges.flatten i).val) = _
  rw [saPerm_val_eq hsa]

private theorem bitvectorD_eq_of_sa {T : List ℕ} {sa : List ℕ}
    (hsa : suffixArray T = sa) :
    bitvectorD T =
      (List.ofFn fun i : Fin T.length =>
        if i.val = 0 then true
        else decide (T.getD (sa.getD (i.val - 1) 0) 0 < T.getD (sa.getD i.val 0) 0)) ++ [true] := by
  have hlen : sa.length = T.length := by
    rw [← hsa]; exact (isSuffixArray_suffixArray T).length_eq
  apply List.ext_getElem
  · simp [bitvectorD_length]
  · intro k hk1 hk2
    have hDlen : (bitvectorD T).length = T.length + 1 := bitvectorD_length T
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : k < T.length + 1)) with hlt | rfl
    · rw [bitvectorD_getElem_lt T ⟨k, hlt⟩, List.getElem_append_left (by simp [hlt]),
        List.getElem_ofFn]
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceDIte, ↓reduceIte]
        have h1 : (saPerm T ⟨k - 1, by omega⟩).val = sa.getD (k - 1) 0 := saPerm_val_eq hsa _
        have h2 : (saPerm T ⟨k, hlt⟩).val = sa.getD k 0 := saPerm_val_eq hsa _
        have hp1 : sa.getD (k - 1) 0 < T.length := h1 ▸ (saPerm T ⟨k - 1, by omega⟩).isLt
        have hp2 : sa.getD k 0 < T.length := h2 ▸ (saPerm T ⟨k, hlt⟩).isLt
        rw [getD_eq_getElem T 0 hp1, getD_eq_getElem T 0 hp2]
        congr 1
        simp only [h1, h2]
    · rw [bitvectorD_last, List.getElem_append_right (by simp)]
      simp

private theorem lowerBound_eq_of_spec (t : ℕ → Bool) {lo hi k : ℕ}
    (h1 : lo ≤ k) (h2 : k ≤ hi)
    (h3 : ∀ m, lo ≤ m → m < k → t m = true)
    (h4 : ∀ m, k ≤ m → m < hi → t m = false) :
    lowerBound t lo hi = k := by
  have hmono : ∀ m m', lo ≤ m → m ≤ m' → m' < hi → t m' = true → t m = true := by
    intro m m' hm hmm' hm' ht'
    by_cases hmk : m < k
    · exact h3 m hm hmk
    · have hfalse := h4 m' (by omega) hm'
      rw [hfalse] at ht'
      exact Bool.noConfusion ht'
  obtain ⟨hb1, hb2, hb3, hb4⟩ := lowerBound_spec t hmono
  rw [Nat.max_eq_right (le_trans h1 h2)] at hb2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ht := h3 _ hb1 hlt
    have hf := hb4 _ le_rfl (lt_of_lt_of_le hlt h2)
    rw [ht] at hf
    exact Bool.noConfusion hf
  · have ht := hb3 _ h1 hgt
    have hf := h4 _ le_rfl (lt_of_lt_of_le hgt hb2)
    rw [ht] at hf
    exact Bool.noConfusion hf

end ComputationHelpers

section RunningExampleH

/-- The running example hypergraph `H` from `arXiv:2506.05023` (Preliminaries and Figures 1–3):
`V_H = {0, 1, 2, 3, 4}` and `E_H = [{0, 1, 2, 3}, {1, 2, 3}, {2}, {0, 1, 2, 4}, {2}]`. -/
@[expose] def exampleH : MultiHypergraph ℕ (Fin 5) where
  verts := {0, 1, 2, 3, 4}
  edges := Finset.univ
  inc := ![{0, 1, 2, 3}, {1, 2, 3}, {2}, {0, 1, 2, 4}, {2}]
  inc_subset_verts := by
    intro e _
    fin_cases e <;> decide
  inc_eq_empty_of_notMem := fun _ h => (h (Finset.mem_univ _)).elim

/-- **Joint non-vacuity witness**: the paper's running example `exampleH` (which contains both
rank-1 loops `{2}` and duplicate edges) satisfies all standing assumptions of
`IsValidHypergraph`. -/
theorem exampleH_isValid : IsValidHypergraph exampleH :=
  isValid_of_fin exampleH (by decide) rfl (fun e => by fin_cases e <;> decide) (by decide)

/-- Total incidence count `M_H = 13` (`arXiv:2506.05023`, Preliminaries). -/
theorem exampleH_totalRank : totalRank exampleH = 13 := by decide

/-- Maximum hyperedge rank `R = 4` on `H`. -/
theorem exampleH_maxRank : maxRank exampleH = 4 := by decide

/-- `degree(2) = 5` on `H` (`arXiv:2506.05023`, Preliminaries). -/
theorem exampleH_degree_two : exampleH.degree 2 = 5 := by
  rw [degree_eq_card_filter_dec]; decide

/-- Exact sorted edge list of `H` (`arXiv:2506.05023`, Section "Construction"). -/
theorem exampleH_sortedEdges :
    sortedEdges exampleH = [[2], [2], [1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 3]] := by
  have he0 : sortedEdge (exampleH.inc 0) = [0, 1, 2, 3] :=
    sortedEdge_eq_of_nodup (by decide) (by intro x; simp [exampleH])
  have he1 : sortedEdge (exampleH.inc 1) = [1, 2, 3] :=
    sortedEdge_eq_of_nodup (by decide) (by intro x; simp [exampleH])
  have he2 : sortedEdge (exampleH.inc 2) = [2] :=
    sortedEdge_eq_of_nodup (by decide) (by intro x; simp [exampleH])
  have he3 : sortedEdge (exampleH.inc 3) = [0, 1, 2, 4] :=
    sortedEdge_eq_of_nodup (by decide) (by intro x; simp [exampleH])
  have he4 : sortedEdge (exampleH.inc 4) = [2] :=
    sortedEdge_eq_of_nodup (by decide) (by intro x; simp [exampleH])
  apply sortedEdges_eq_of_list
  · have huniv : exampleH.edges.val = ([0, 1, 2, 3, 4] : List (Fin 5)) := by decide
    rw [edgeListMultiset_eq_of_edges_val huniv]
    simp only [List.map_cons, List.map_nil, he0, he1, he2, he3, he4]
    exact Multiset.coe_eq_coe.mpr (by decide)
  · decide

/-- Exact constructed text `T` of `H` (`arXiv:2506.05023`, Section "Construction"):
`T = [2, 2, 1, 2, 3, 0, 1, 2, 4, 0, 1, 2, 3]`. -/
theorem exampleH_constructT :
    constructT exampleH = [2, 2, 1, 2, 3, 0, 1, 2, 4, 0, 1, 2, 3] :=
  constructT_eq_of_sortedEdges exampleH_sortedEdges

/-- Exact suffix array `SA` of `T` on `H` (`arXiv:2506.05023`, Figure 1). -/
theorem exampleH_suffixArray :
    suffixArray (constructT exampleH) = [9, 5, 10, 2, 6, 1, 0, 11, 3, 7, 12, 4, 8] := by
  rw [exampleH_constructT]
  exact suffixArray_eq_of_dec (by decide)

/-- Exact unary bitvector `D` on `H` (`arXiv:2506.05023`, Figure 1). -/
theorem exampleH_bitvectorD :
    bitvectorD (constructT exampleH) =
      [true, false, true, false, false, true, false, false, false, false, true, false, true,
        true] := by
  have hsa := exampleH_suffixArray
  rw [exampleH_constructT] at hsa ⊢
  rw [bitvectorD_eq_of_sa hsa]
  decide

/-- Exact edge-cycle permutation `Ψ` on `H` (`arXiv:2506.05023`, Figure 2):
`Ψ = [2, 4, 7, 8, 9, 5, 6, 10, 11, 12, 0, 3, 1]`. -/
theorem exampleH_psi :
    List.ofFn (fun i : Fin (constructT exampleH).length => (psi exampleH i).val) =
      [2, 4, 7, 8, 9, 5, 6, 10, 11, 12, 0, 3, 1] := by
  have hsa : suffixArray (sortedEdges exampleH).flatten =
      [9, 5, 10, 2, 6, 1, 0, 11, 3, 7, 12, 4, 8] := exampleH_suffixArray
  have hfn : (List.ofFn fun i : Fin (constructT exampleH).length => (psi exampleH i).val) =
      List.ofFn fun i : Fin (sortedEdges exampleH).flatten.length =>
        ([9, 5, 10, 2, 6, 1, 0, 11, 3, 7, 12, 4, 8] : List ℕ).idxOf
          (nextTInBlocks 0 (sortedEdges exampleH)
            (([9, 5, 10, 2, 6, 1, 0, 11, 3, 7, 12, 4, 8] : List ℕ).getD i.val 0)) := by
    apply List.ext_getElem
    · rw [List.length_ofFn, List.length_ofFn, constructT_length_eq_flatten]
    · intro k hk1 hk2
      simp only [List.getElem_ofFn]
      exact psiOfEdges_val_eq hsa ⟨k, by rw [← constructT_length_eq_flatten]; simpa using hk1⟩
  rw [hfn, exampleH_sortedEdges]
  decide

/-- Sentinel-padded Algorithm 2 (`adjustPsiPadded`) produces the exact `Ψ` of `H`. -/
theorem exampleH_adjustPsiPadded :
    adjustPsiPadded (constructT exampleH) = [2, 4, 7, 8, 9, 5, 6, 10, 11, 12, 0, 3, 1] := by
  rw [adjustPsiPadded_constructT_eq_psi exampleH_isValid, exampleH_psi]

/-- Concrete query checks on `H`: `exists({2}) = 2`, `exists({0, 1, 2, 3}) = 1`,
`exists({0, 1, 2}) = 0`, and `|contains({1, 2})| = 3`. -/
theorem exampleH_queries :
    existsQuery exampleH {2} = 2 ∧
      existsQuery exampleH {0, 1, 2, 3} = 1 ∧
      existsQuery exampleH {0, 1, 2} = 0 ∧
      (containsQuery exampleH {1, 2}).card = 3 := by
  rw [theorem_exists_correct exampleH_isValid, theorem_exists_correct exampleH_isValid,
    theorem_exists_correct exampleH_isValid, containsQuery_eq_filter exampleH_isValid]
  decide

end RunningExampleH

section Counterexamples

/-! ### Counterexample 1: Shorter-prefix-first edge order violates Theorem 1 (`main.tex:141`) -/

/-- Valid 2-vertex, 2-edge hypergraph `G₁ = ({0, 1}, {{0}, {0, 1}})` refuting shorter-prefix-first
edge ordering. -/
@[expose] def cexShortPrefixG : MultiHypergraph ℕ (Fin 2) where
  verts := {0, 1}
  edges := Finset.univ
  inc := ![{0}, {0, 1}]
  inc_subset_verts := by intro e _; fin_cases e <;> decide
  inc_eq_empty_of_notMem := fun _ h => (h (Finset.mem_univ _)).elim

/-- `cexShortPrefixG` satisfies all standing assumptions of `IsValidHypergraph`. -/
theorem cexShortPrefixG_isValid : IsValidHypergraph cexShortPrefixG :=
  isValid_of_fin cexShortPrefixG (by decide) rfl (fun e => by fin_cases e <;> decide) (by decide)

/-- **Counterexample 1 (`arXiv:2506.05023`, Section "Construction", `main.tex:141`)**:
under the literal shorter-prefix-first tie-breaking (`constructTShortPrefixFirst`), the valid
hypergraph `G₁ = ({0, 1}, {{0}, {0, 1}})` yields `T = [0, 0, 1]`, where `T[1] ≤ T[0]` yet
`T[1..] = [0, 1] > [0, 0, 1] = T[0..]`, directly refuting Theorem 1 (`theorem:suffix_order`).
Under standard descending lexicographic order (`descLex`, matching the proof of Theorem 1),
`constructT G₁ = [0, 1, 0]` and Theorem 1 holds unconditionally (`theorem_suffix_order`). -/
theorem counterexample_shortPrefixFirst_suffixOrder :
    IsValidHypergraph cexShortPrefixG ∧
      constructTShortPrefixFirst cexShortPrefixG = [0, 0, 1] ∧
      (∃ (i : ℕ) (hi1 : i + 1 < (constructTShortPrefixFirst cexShortPrefixG).length),
        (constructTShortPrefixFirst cexShortPrefixG)[i + 1]'hi1 ≤
          (constructTShortPrefixFirst cexShortPrefixG)[i]'(Nat.lt_of_succ_lt hi1) ∧
        ¬ (constructTShortPrefixFirst cexShortPrefixG).drop (i + 1) <
            (constructTShortPrefixFirst cexShortPrefixG).drop i) := by
  have he0 : sortedEdge (cexShortPrefixG.inc 0) = [0] :=
    sortedEdge_eq_of_nodup (by decide) (by intro x; simp [cexShortPrefixG])
  have he1 : sortedEdge (cexShortPrefixG.inc 1) = [0, 1] :=
    sortedEdge_eq_of_nodup (by decide) (by intro x; simp [cexShortPrefixG])
  have hsorted : sortedEdgesShortPrefixFirst cexShortPrefixG = [[0], [0, 1]] := by
    apply sortedEdgesShortPrefixFirst_eq_of_list
    · have huniv : cexShortPrefixG.edges.val = ([0, 1] : List (Fin 2)) := by decide
      rw [edgeListMultiset_eq_of_edges_val huniv]
      simp only [List.map_cons, List.map_nil, he0, he1]
    · decide
  have hT : constructTShortPrefixFirst cexShortPrefixG = [0, 0, 1] :=
    constructTShortPrefixFirst_eq_of_sortedEdges hsorted
  refine ⟨cexShortPrefixG_isValid, hT, 0, ?_, ?_, ?_⟩
  · rw [hT]; decide
  · simp only [hT]; change 0 ≤ 0; exact le_rfl
  · simp only [hT]
    change ¬ [0, 1] < [0, 0, 1]
    decide

/-! ### Counterexample 2: Unpadded `adjustΨ` and `Ψ_CSA` without sentinels (`main.tex:178–201`) -/

/-- Valid 2-vertex, 2-edge hypergraph `G₂ = ({0, 1}, {{1}, {0}})` refuting unpadded `adjustΨ`. -/
@[expose] def cexUnpaddedG : MultiHypergraph ℕ (Fin 2) where
  verts := {0, 1}
  edges := Finset.univ
  inc := ![{1}, {0}]
  inc_subset_verts := by intro e _; fin_cases e <;> decide
  inc_eq_empty_of_notMem := fun _ h => (h (Finset.mem_univ _)).elim

/-- `cexUnpaddedG` satisfies all standing assumptions of `IsValidHypergraph`. -/
theorem cexUnpaddedG_isValid : IsValidHypergraph cexUnpaddedG :=
  isValid_of_fin cexUnpaddedG (by decide) rfl (fun e => by fin_cases e <;> decide) (by decide)

/-- **Counterexample 2a (`arXiv:2506.05023`, Algorithm 2, `main.tex:178–201`)**:
without the top/bottom sentinels disclosed in the proof of Theorem 2 (`main.tex:441`),
Algorithm 2 (`adjustPsi`) applied to unpadded `Ψ_CSA` of `G₂ = ({0, 1}, {{1}, {0}})` outputs
`[1, 0]` (a single 2-cycle) instead of the true edge-cycle permutation `Ψ = [0, 1]` (two 1-cycles),
whereas sentinel-padded `adjustPsiPadded` produces `[0, 1]`. -/
theorem counterexample_unpadded_adjustPsi :
    IsValidHypergraph cexUnpaddedG ∧
      adjustPsi (List.ofFn fun i : Fin (constructT cexUnpaddedG).length =>
        (psiCSA (constructT cexUnpaddedG) i).val) = [1, 0] ∧
      List.ofFn (fun i : Fin (constructT cexUnpaddedG).length => (psi cexUnpaddedG i).val) =
        [0, 1] ∧
      adjustPsi (List.ofFn fun i : Fin (constructT cexUnpaddedG).length =>
        (psiCSA (constructT cexUnpaddedG) i).val) ≠
        List.ofFn (fun i : Fin (constructT cexUnpaddedG).length => (psi cexUnpaddedG i).val) ∧
      adjustPsiPadded (constructT cexUnpaddedG) =
        List.ofFn (fun i : Fin (constructT cexUnpaddedG).length => (psi cexUnpaddedG i).val) := by
  have he0 : sortedEdge (cexUnpaddedG.inc 0) = [1] :=
    sortedEdge_eq_of_nodup (by decide) (by intro x; simp [cexUnpaddedG])
  have he1 : sortedEdge (cexUnpaddedG.inc 1) = [0] :=
    sortedEdge_eq_of_nodup (by decide) (by intro x; simp [cexUnpaddedG])
  have hsorted : sortedEdges cexUnpaddedG = [[1], [0]] := by
    apply sortedEdges_eq_of_list
    · have huniv : cexUnpaddedG.edges.val = ([0, 1] : List (Fin 2)) := by decide
      rw [edgeListMultiset_eq_of_edges_val huniv]
      simp only [List.map_cons, List.map_nil, he0, he1]
    · decide
  have hT : constructT cexUnpaddedG = [1, 0] := constructT_eq_of_sortedEdges hsorted
  have hsa : suffixArray (constructT cexUnpaddedG) = [1, 0] := by
    rw [hT]; exact suffixArray_eq_of_dec (by decide)
  have hpsiCSA :
      (List.ofFn fun i : Fin (constructT cexUnpaddedG).length =>
        (psiCSA (constructT cexUnpaddedG) i).val) = [1, 0] := by
    have hfn :
        (List.ofFn fun i : Fin (constructT cexUnpaddedG).length =>
          (psiCSA (constructT cexUnpaddedG) i).val) =
        List.ofFn fun i : Fin (constructT cexUnpaddedG).length =>
          ([1, 0] : List ℕ).idxOf
            ((([1, 0] : List ℕ).getD i.val 0 + 1) % (constructT cexUnpaddedG).length) := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.getElem_ofFn]
        exact psiCSA_val_eq hsa ⟨k, by simpa using hk1⟩
    rw [hfn, hT]
    decide
  have hadj : adjustPsi (List.ofFn fun i : Fin (constructT cexUnpaddedG).length =>
      (psiCSA (constructT cexUnpaddedG) i).val) = [1, 0] := by
    rw [hpsiCSA]
    decide
  have hpsi : List.ofFn (fun i : Fin (constructT cexUnpaddedG).length => (psi cexUnpaddedG i).val) =
      [0, 1] := by
    have hsa' : suffixArray (sortedEdges cexUnpaddedG).flatten = [1, 0] := hsa
    have hfn :
        (List.ofFn fun i : Fin (constructT cexUnpaddedG).length => (psi cexUnpaddedG i).val) =
        List.ofFn fun i : Fin (sortedEdges cexUnpaddedG).flatten.length =>
          ([1, 0] : List ℕ).idxOf
            (nextTInBlocks 0 (sortedEdges cexUnpaddedG) (([1, 0] : List ℕ).getD i.val 0)) := by
      apply List.ext_getElem
      · rw [List.length_ofFn, List.length_ofFn, constructT_length_eq_flatten]
      · intro k hk1 hk2
        simp only [List.getElem_ofFn]
        exact psiOfEdges_val_eq hsa' ⟨k, by rw [← constructT_length_eq_flatten]; simpa using hk1⟩
    rw [hfn, hsorted]
    decide
  refine ⟨cexUnpaddedG_isValid, hadj, hpsi, ?_, ?_⟩
  · rw [hadj, hpsi]; decide
  · exact adjustPsiPadded_constructT_eq_psi cexUnpaddedG_isValid

/-- Valid 3-vertex, 4-edge hypergraph `G₃ = ({0, 1, 2}, {{1}, {0, 2}, {0, 1, 2}, {0, 1, 2}})` on
which unpadded `Ψ_CSA` is not strictly increasing on `S(2)`. -/
@[expose] def cexUnpaddedMonoG : MultiHypergraph ℕ (Fin 4) where
  verts := {0, 1, 2}
  edges := Finset.univ
  inc := ![{1}, {0, 2}, {0, 1, 2}, {0, 1, 2}]
  inc_subset_verts := by intro e _; fin_cases e <;> decide
  inc_eq_empty_of_notMem := fun _ h => (h (Finset.mem_univ _)).elim

/-- `cexUnpaddedMonoG` satisfies all standing assumptions of `IsValidHypergraph`. -/
theorem cexUnpaddedMonoG_isValid : IsValidHypergraph cexUnpaddedMonoG :=
  isValid_of_fin cexUnpaddedMonoG (by decide) rfl (fun e => by fin_cases e <;> decide) (by decide)

/-- **Counterexample 2b (`arXiv:2506.05023`, Theorem 2 proof step 1, `main.tex:433`)**:
without top/bottom sentinels, `Ψ_CSA` on `G₃` takes values `[3, 0, 1]` on `S(2) = {6, 7, 8}`,
so `Ψ_CSA[6] = 3 > 0 = Ψ_CSA[7]` violates strict monotonicity on `S(2)` (repaired by padding `T`
with sentinels: `psiCSA_padded_strictMonoOn_symbol`). -/
theorem counterexample_unpadded_psiCSA_not_mono :
    IsValidHypergraph cexUnpaddedMonoG ∧
      ∃ (v : ℕ) (_hv : v < cexUnpaddedMonoG.verts.card)
        (i₁ i₂ : Fin (constructT cexUnpaddedMonoG).length),
        i₁ < i₂ ∧
        (nodeInterval (constructT cexUnpaddedMonoG) v).1 ≤ i₁.val ∧
        i₁.val < (nodeInterval (constructT cexUnpaddedMonoG) v).2 ∧
        (nodeInterval (constructT cexUnpaddedMonoG) v).1 ≤ i₂.val ∧
        i₂.val < (nodeInterval (constructT cexUnpaddedMonoG) v).2 ∧
        ¬ psiCSA (constructT cexUnpaddedMonoG) i₁ < psiCSA (constructT cexUnpaddedMonoG) i₂ := by
  have he0 : sortedEdge (cexUnpaddedMonoG.inc 0) = [1] :=
    sortedEdge_eq_of_nodup (by decide) (by intro x; simp [cexUnpaddedMonoG])
  have he1 : sortedEdge (cexUnpaddedMonoG.inc 1) = [0, 2] :=
    sortedEdge_eq_of_nodup (by decide) (by intro x; simp [cexUnpaddedMonoG])
  have he2 : sortedEdge (cexUnpaddedMonoG.inc 2) = [0, 1, 2] :=
    sortedEdge_eq_of_nodup (by decide) (by intro x; simp [cexUnpaddedMonoG])
  have he3 : sortedEdge (cexUnpaddedMonoG.inc 3) = [0, 1, 2] :=
    sortedEdge_eq_of_nodup (by decide) (by intro x; simp [cexUnpaddedMonoG])
  have hsorted : sortedEdges cexUnpaddedMonoG = [[1], [0, 2], [0, 1, 2], [0, 1, 2]] := by
    apply sortedEdges_eq_of_list
    · have huniv : cexUnpaddedMonoG.edges.val = ([0, 1, 2, 3] : List (Fin 4)) := by decide
      rw [edgeListMultiset_eq_of_edges_val huniv]
      simp only [List.map_cons, List.map_nil, he0, he1, he2, he3]
    · decide
  have hT : constructT cexUnpaddedMonoG = [1, 0, 2, 0, 1, 2, 0, 1, 2] :=
    constructT_eq_of_sortedEdges hsorted
  have hsa : suffixArray (constructT cexUnpaddedMonoG) = [6, 3, 1, 0, 7, 4, 8, 5, 2] := by
    rw [hT]; exact suffixArray_eq_of_dec (by decide)
  have hD : bitvectorD (constructT cexUnpaddedMonoG) =
      [true, false, false, true, false, false, true, false, false, true] := by
    have hsa' := hsa; rw [hT] at hsa' ⊢; rw [bitvectorD_eq_of_sa hsa']; decide
  have hS2 : nodeInterval (constructT cexUnpaddedMonoG) 2 = (6, 9) := by
    rw [nodeInterval_eq_of_bitvectorD hD]; decide
  have hlen : (constructT cexUnpaddedMonoG).length = 9 := by rw [hT]; rfl
  let i₁ : Fin (constructT cexUnpaddedMonoG).length := ⟨6, by omega⟩
  let i₂ : Fin (constructT cexUnpaddedMonoG).length := ⟨7, by omega⟩
  have hpsi1 : (psiCSA (constructT cexUnpaddedMonoG) i₁).val = 3 := by
    rw [psiCSA_val_eq hsa]; simp only [i₁, hT]; decide
  have hpsi2 : (psiCSA (constructT cexUnpaddedMonoG) i₂).val = 0 := by
    rw [psiCSA_val_eq hsa]; simp only [i₂, hT]; decide
  refine ⟨cexUnpaddedMonoG_isValid, 2, by decide, i₁, i₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 6 < 7; omega
  · rw [hS2]
  · rw [hS2]; change 6 < 9; omega
  · rw [hS2]; change 6 ≤ 7; omega
  · rw [hS2]; change 7 < 9; omega
  · intro hlt
    have : (psiCSA (constructT cexUnpaddedMonoG) i₁).val <
        (psiCSA (constructT cexUnpaddedMonoG) i₂).val := hlt
    omega

/-! ### Counterexample 3: Strict `<` decompression drops rank-1 loops (`main.tex:213`) -/

/-- **Counterexample 3 (`arXiv:2506.05023`, Section "Decompression", `main.tex:213`)**:
on the paper's own running example `exampleH` (which contains two rank-1 loops `{2}`), scanning
only SA-positions with `Ψ[i] < i` (`decompressEdgesStrictLt`) outputs only 3 hyperedges instead
of all 5 (`decompressEdgesStrictLt exampleH ≠ exampleH.edges.val.map exampleH.inc`), whereas
scanning `Ψ[i] ≤ i` (`decompressEdges`, matching Figure 2) recovers `E_H` exactly. -/
theorem counterexample_strict_lt_decompression :
    IsValidHypergraph exampleH ∧
      (decompressEdgesStrictLt exampleH).card = 3 ∧
      (exampleH.edges.val.map exampleH.inc).card = 5 ∧
      decompressEdgesStrictLt exampleH ≠ exampleH.edges.val.map exampleH.inc ∧
      decompressEdges exampleH = exampleH.edges.val.map exampleH.inc := by
  have hpsi := exampleH_psi
  have hlen : (constructT exampleH).length = 13 := by rw [exampleH_constructT]; rfl
  have hcard_lt : (decompressEdgesStrictLt exampleH).card = 3 := by
    rw [decompressEdgesStrictLt_card]
    have hcount :
        (Finset.univ.filter fun i : Fin (constructT exampleH).length =>
          psi exampleH i < i).card =
        ((List.finRange (constructT exampleH).length).filter fun i =>
          decide ((psi exampleH i).val < i.val)).length := by
      rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange _))]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
        List.mem_finRange, decide_eq_true_eq]
      exact Fin.lt_def
    rw [hcount]
    have hzip :
        ((List.finRange (constructT exampleH).length).filter fun i =>
          decide ((psi exampleH i).val < i.val)).length =
        ((List.ofFn fun i : Fin (constructT exampleH).length =>
          decide ((psi exampleH i).val < i.val)).filter (· = true)).length := by
      have hmap :
          (List.ofFn fun i : Fin (constructT exampleH).length =>
            decide ((psi exampleH i).val < i.val)) =
          (List.finRange (constructT exampleH).length).map fun i =>
            decide ((psi exampleH i).val < i.val) := by
        apply List.ext_getElem <;> simp
      rw [hmap, List.filter_map, List.length_map]
      congr 1
    rw [hzip]
    have hbools :
        (List.ofFn fun i : Fin (constructT exampleH).length =>
          decide ((psi exampleH i).val < i.val)) =
        (List.zipWith (fun p q => decide (p < q))
          (List.ofFn fun i : Fin (constructT exampleH).length => (psi exampleH i).val)
          (List.range (constructT exampleH).length)) := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [Fin.val_fin_lt, List.getElem_ofFn, List.getElem_zipWith, List.getElem_range,
          decide_eq_decide]
        exact Fin.lt_def
    rw [hbools, hpsi, hlen]
    decide
  have hcard_true : (exampleH.edges.val.map exampleH.inc).card = 5 := by decide
  refine ⟨exampleH_isValid, hcard_lt, hcard_true, ?_, decompressEdges_eq_edges exampleH_isValid⟩
  intro heq
  have := congrArg Multiset.card heq
  omega

/-! ### Counterexample 4: Forward bounding-box `exists` overcounts (`main.tex:254, 456`) -/

/-- Simple, loop-free valid hypergraph `G₄ = ({0, 1, 2, 3}, {{0, 2}, {0, 1, 2, 3}, {0, 1, 2}})`
refuting the literal forward bounding-box `exists` algorithm of `main.tex:254`. -/
@[expose] def cexForwardExistsG : MultiHypergraph ℕ (Fin 3) where
  verts := {0, 1, 2, 3}
  edges := Finset.univ
  inc := ![{0, 2}, {0, 1, 2, 3}, {0, 1, 2}]
  inc_subset_verts := by intro e _; fin_cases e <;> decide
  inc_eq_empty_of_notMem := fun _ h => (h (Finset.mem_univ _)).elim

/-- `cexForwardExistsG` satisfies all standing assumptions of `IsValidHypergraph`. -/
theorem cexForwardExistsG_isValid : IsValidHypergraph cexForwardExistsG :=
  isValid_of_fin cexForwardExistsG (by decide) rfl (fun e => by fin_cases e <;> decide) (by decide)

/-- **Counterexample 4 (`arXiv:2506.05023`, Section "Queries", `main.tex:254`, & proof
`main.tex:456`)**: on the valid, simple, loop-free hypergraph
`G₄ = ({0, 1, 2, 3}, {{0, 2}, {0, 1, 2, 3}, {0, 1, 2}})` with query `Q = {0, 1, 2}`:
- the true multiplicity of `Q` in `G₄` is `1`,
- backward-search `existsQuery G₄ Q` (Theorem 3) returns `1`,
- literal forward bounding-box `forwardExistsQuery G₄ Q` returns `3`, and
- even returning `|S|` at the closing step (`forwardExistsQueryCard G₄ Q`) returns `2` (because
  the intermediate bounding box `[Ψ[min S], Ψ[max S]] = [5, 7]` on `S(2)` sweeps in SA-position `6`
  belonging to `{0, 2}`). -/
theorem counterexample_forward_exists :
    IsValidHypergraph cexForwardExistsG ∧
      (cexForwardExistsG.edges.filter fun e => cexForwardExistsG.inc e = {0, 1, 2}).card = 1 ∧
      existsQuery cexForwardExistsG {0, 1, 2} = 1 ∧
      forwardExistsQuery cexForwardExistsG {0, 1, 2} = 3 ∧
      forwardExistsQueryCard cexForwardExistsG {0, 1, 2} = 2 := by
  have he0 : sortedEdge (cexForwardExistsG.inc 0) = [0, 2] :=
    sortedEdge_eq_of_nodup (by decide) (by intro x; simp [cexForwardExistsG])
  have he1 : sortedEdge (cexForwardExistsG.inc 1) = [0, 1, 2, 3] :=
    sortedEdge_eq_of_nodup (by decide) (by intro x; simp [cexForwardExistsG])
  have he2 : sortedEdge (cexForwardExistsG.inc 2) = [0, 1, 2] :=
    sortedEdge_eq_of_nodup (by decide) (by intro x; simp [cexForwardExistsG])
  have hsorted : sortedEdges cexForwardExistsG = [[0, 2], [0, 1, 2, 3], [0, 1, 2]] := by
    apply sortedEdges_eq_of_list
    · have huniv : cexForwardExistsG.edges.val = ([0, 1, 2] : List (Fin 3)) := by decide
      rw [edgeListMultiset_eq_of_edges_val huniv]
      simp only [List.map_cons, List.map_nil, he0, he1, he2]
    · decide
  have hT : constructT cexForwardExistsG = [0, 2, 0, 1, 2, 3, 0, 1, 2] :=
    constructT_eq_of_sortedEdges hsorted
  have hsa : suffixArray (constructT cexForwardExistsG) = [6, 2, 0, 7, 3, 8, 1, 4, 5] := by
    rw [hT]; exact suffixArray_eq_of_dec (by decide)
  have hD : bitvectorD (constructT cexForwardExistsG) =
      [true, false, false, true, false, true, false, false, true, true] := by
    have hsa' := hsa; rw [hT] at hsa' ⊢; rw [bitvectorD_eq_of_sa hsa']; decide
  have hS0 : nodeInterval (constructT cexForwardExistsG) 0 = (0, 3) := by
    rw [nodeInterval_eq_of_bitvectorD hD]; decide
  have hS1 : nodeInterval (constructT cexForwardExistsG) 1 = (3, 5) := by
    rw [nodeInterval_eq_of_bitvectorD hD]; decide
  have hS2 : nodeInterval (constructT cexForwardExistsG) 2 = (5, 8) := by
    rw [nodeInterval_eq_of_bitvectorD hD]; decide
  have hlen : (constructT cexForwardExistsG).length = 9 := by rw [hT]; rfl
  have hpsi_val : ∀ i : Fin (constructT cexForwardExistsG).length,
      (psi cexForwardExistsG i).val =
        ([3, 4, 6, 5, 7, 0, 2, 8, 1] : List ℕ).getD i.val 0 := by
    intro i
    have hsa' : suffixArray (sortedEdges cexForwardExistsG).flatten =
        [6, 2, 0, 7, 3, 8, 1, 4, 5] := hsa
    have h1 := psiOfEdges_val_eq hsa' i
    change (psi cexForwardExistsG i).val = _ at h1
    rw [h1]
    obtain ⟨k, hk⟩ := i
    have hk9 : k < 9 := hlen ▸ hk
    dsimp only
    rw [hsorted]
    interval_cases k <;> decide
  have hq : sortedEdge ({0, 1, 2} : Finset ℕ) = [0, 1, 2] :=
    sortedEdge_eq_of_nodup (by decide) (by intro x; simp)
  have hQne : ({0, 1, 2} : Finset ℕ) ≠ ∅ := by decide
  have hQsub : ({0, 1, 2} : Finset ℕ) ⊆ cexForwardExistsG.verts := by decide
  have hfn : ∀ c,
      (fun m => if h : m < (constructT cexForwardExistsG).length then
        decide ((psi cexForwardExistsG ⟨m, h⟩).val < c) else false) =
      (fun m => if m < 9 then
        decide (([3, 4, 6, 5, 7, 0, 2, 8, 1] : List ℕ).getD m 0 < c) else false) := by
    intro c; funext m
    by_cases hm : m < 9
    · have hm' : m < (constructT cexForwardExistsG).length := by omega
      simp only [hm, hm', ↓reduceDIte, ↓reduceIte, hpsi_val ⟨m, hm'⟩]
    · have hm' : ¬ m < (constructT cexForwardExistsG).length := by omega
      simp only [hm, hm', ↓reduceDIte, ↓reduceIte]
  have hstep1 :
      forwardBoxStep (constructT cexForwardExistsG) (psi cexForwardExistsG) (0, 3) 1 = (3, 5) := by
    have hlo : lowerBound (fun m => if h : m < (constructT cexForwardExistsG).length then
        decide ((psi cexForwardExistsG ⟨m, h⟩).val < 3) else false) 0 3 = 0 := by
      rw [hfn]
      exact lowerBound_eq_of_spec _ (by omega) (by omega) (fun m _ hm => by omega)
        (fun m hm1 hm2 => by interval_cases m <;> decide)
    have hhi : lowerBound (fun m => if h : m < (constructT cexForwardExistsG).length then
        decide ((psi cexForwardExistsG ⟨m, h⟩).val < 5) else false) 0 3 = 2 := by
      rw [hfn]
      exact lowerBound_eq_of_spec _ (by omega) (by omega)
        (fun m hm1 hm2 => by interval_cases m <;> decide)
        (fun m hm1 hm2 => by interval_cases m; decide)
    rw [forwardBoxStep_eq_of_bounds _ _ _ _ hS1 hlo hhi (by omega) (by omega) (by omega),
      hpsi_val, hpsi_val]
    rfl
  have hstep2 :
      forwardBoxStep (constructT cexForwardExistsG) (psi cexForwardExistsG) (3, 5) 2 = (5, 8) := by
    have hlo : lowerBound (fun m => if h : m < (constructT cexForwardExistsG).length then
        decide ((psi cexForwardExistsG ⟨m, h⟩).val < 5) else false) 3 5 = 3 := by
      rw [hfn]
      exact lowerBound_eq_of_spec _ (by omega) (by omega) (fun m hm1 hm2 => by omega)
        (fun m hm1 hm2 => by interval_cases m <;> decide)
    have hhi : lowerBound (fun m => if h : m < (constructT cexForwardExistsG).length then
        decide ((psi cexForwardExistsG ⟨m, h⟩).val < 8) else false) 3 5 = 5 := by
      rw [hfn]
      exact lowerBound_eq_of_spec _ (by omega) (by omega)
        (fun m hm1 hm2 => by interval_cases m <;> decide)
        (fun m hm1 hm2 => by omega)
    rw [forwardBoxStep_eq_of_bounds _ _ _ _ hS2 hlo hhi (by omega) (by omega) (by omega),
      hpsi_val, hpsi_val]
    rfl
  have hlo3 : lowerBound (fun m => if h : m < (constructT cexForwardExistsG).length then
      decide ((psi cexForwardExistsG ⟨m, h⟩).val < 0) else false) 5 8 = 5 := by
    rw [hfn]
    exact lowerBound_eq_of_spec _ (by omega) (by omega) (fun m hm1 hm2 => by omega)
      (fun m hm1 hm2 => by interval_cases m <;> decide)
  have hhi3 : lowerBound (fun m => if h : m < (constructT cexForwardExistsG).length then
      decide ((psi cexForwardExistsG ⟨m, h⟩).val < 3) else false) 5 8 = 7 := by
    rw [hfn]
    exact lowerBound_eq_of_spec _ (by omega) (by omega)
      (fun m hm1 hm2 => by interval_cases m <;> decide)
      (fun m hm1 hm2 => by interval_cases m; decide)
  have hstep3 :
      forwardBoxStep (constructT cexForwardExistsG) (psi cexForwardExistsG) (5, 8) 0 = (0, 3) := by
    rw [forwardBoxStep_eq_of_bounds _ _ _ _ hS0 hlo3 hhi3 (by omega) (by omega) (by omega),
      hpsi_val, hpsi_val]
    rfl
  have hfwd : forwardExistsQuery cexForwardExistsG {0, 1, 2} = 3 := by
    rw [forwardExistsQuery_eq_of_sortedEdge hQne hQsub hq]
    simp only [List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, hS0,
      hstep1, hstep2, hstep3]
  have hIlast : [1, 2].foldl
      (forwardBoxStep (constructT cexForwardExistsG) (psi cexForwardExistsG))
      (nodeInterval (constructT cexForwardExistsG) 0) = (5, 8) := by
    simp only [List.foldl_cons, List.foldl_nil, hS0, hstep1, hstep2]
  have hfwdCard : forwardExistsQueryCard cexForwardExistsG {0, 1, 2} = 2 := by
    rw [forwardExistsQueryCard_eq_of_sortedEdge hQne hQsub hq hIlast hS0, hlo3, hhi3]
  have htrue : (cexForwardExistsG.edges.filter fun e => cexForwardExistsG.inc e = {0, 1, 2}).card =
      1 := by decide
  refine ⟨cexForwardExistsG_isValid, htrue, ?_, hfwd, hfwdCard⟩
  rw [theorem_exists_correct cexForwardExistsG_isValid, htrue]

end Counterexamples

end Papers.arxiv_2506_05023
