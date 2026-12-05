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

public import Papers.arxiv_2506_05023.SuffixOrder

import Mathlib.Tactic.Linarith

/-!
# Edge Cycles, Algorithm 2 (`adjustΨ`), Theorem 2, and Decompression (`arXiv:2506.05023`)

This module proves:
- **Theorem 2 (`theorem:increasing_subsequence`)**: `Ψ` is strictly increasing on every node
  SA-interval `S(v)` (`v ∈ V_G`) and therefore decomposes into at most `|V_G|` contiguous strictly
  increasing subsequences.
- **Sentinel-padded CSA and Algorithm 2 (`adjustΨ`)**: adding a highest sentinel at the start of
  `T` and a lowest sentinel at the end of `T` (as stated in the proof of Theorem 2) preserves the
  suffix array of `T`, makes `Ψ'_CSA` strictly increasing on every symbol interval, and causes
  Algorithm 2 (`adjustPsi`) followed by stripping the sentinel 2-cycle `{0, M_G + 1}` to produce
  the exact edge-cycle permutation `Ψ`.
- **Decompression**: every edge has a unique SA-position `i` with `Ψ[i] ≤ i` (its highest-node
  position; strictly `<` for rank `≥ 2`, equal for rank-`1` loops), and decoding the `Ψ`-orbits
  of `{i : Ψ[i] ≤ i}` via `rank_D(·, 1) - 1` recovers the exact edge multiset `E_G`.
- **Sampled difference decoding (`Ψ_Δ`)**: reconstructing `Ψ[i]` from `psiDelta` in at most `t`
  additions.

## Main results

- `Papers.arxiv_2506_05023.psi_strictMonoOn_nodeInterval`: `Ψ` is strictly increasing on `S(v)`.
- `Papers.arxiv_2506_05023.theorem_increasing_subsequence`: **Theorem 2
  (`theorem:increasing_subsequence`)** — `Ψ` consists of at most `|V_G|` contiguous strictly
  increasing subsequences.
- `Papers.arxiv_2506_05023.suffixArray_paddedText`,
  `Papers.arxiv_2506_05023.psiCSA_padded_strictMonoOn_symbol`,
  `Papers.arxiv_2506_05023.adjustPsiPadded_constructT_eq_psi`: sentinel suffix-array
  preservation, `Ψ'_CSA` monotonicity, and exact correctness of Algorithm 2 (`adjustΨ`).
- `Papers.arxiv_2506_05023.psi_le_self_iff_last_in_block`,
  `Papers.arxiv_2506_05023.decompressEdges_eq_edges`: exact hypergraph decompression from
  `(D, Ψ)`.
- `Papers.arxiv_2506_05023.decodePsiDelta_psiDelta`: exact recovery of `Ψ[i]` from `Ψ_Δ`.
-/

public section

namespace Papers.arxiv_2506_05023

open Cslib.Algorithms.Lean.SuffixArray

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem not_lt_nil {α : Type*} [LinearOrder α] (l : List α) : ¬ l < [] :=
  fun h => nomatch h

section TheoremTwoMonotonicity

/-- Core monotonicity theorem for `psiOfEdges`: for any `IsOrderedEdgeList edges`, if two
SA-positions `i₁ < i₂` start with the same vertex `T[SA[i₁]] = T[SA[i₂]]`, then
`psiOfEdges edges i₁ < psiOfEdges edges i₂`. -/
theorem psiOfEdges_strictMonoOn_symbol {edges : List (List ℕ)} (hE : IsOrderedEdgeList edges)
    {i₁ i₂ : Fin edges.flatten.length} (hi : i₁ < i₂)
    (hsym : edges.flatten[(saPerm edges.flatten i₁).val]'(saPerm _ i₁).isLt =
      edges.flatten[(saPerm edges.flatten i₂).val]'(saPerm _ i₂).isLt) :
    psiOfEdges edges i₁ < psiOfEdges edges i₂ := by
  have hsa := isSuffixArray_suffixArray edges.flatten
  have hlt_iff : ∀ a b : Fin edges.flatten.length,
      a < b ↔ edges.flatten.drop (saPerm edges.flatten a).val <
        edges.flatten.drop (saPerm edges.flatten b).val := by
    intro a b
    have h := hsa.lt_iff_drop_lt (r := a.val) (r' := b.val)
      (by rw [hsa.length_eq]; exact a.isLt)
      (by rw [hsa.length_eq]; exact b.isLt)
    exact h
  have hdrop : edges.flatten.drop (saPerm edges.flatten i₁).val <
      edges.flatten.drop (saPerm edges.flatten i₂).val := (hlt_iff i₁ i₂).mp hi
  set p₁ := (saPerm edges.flatten i₁).val
  set p₂ := (saPerm edges.flatten i₂).val
  have hp₁ : p₁ < edges.flatten.length := (saPerm edges.flatten i₁).isLt
  have hp₂ : p₂ < edges.flatten.length := (saPerm edges.flatten i₂).isLt
  have hdrop_succ : edges.flatten.drop (p₁ + 1) < edges.flatten.drop (p₂ + 1) := by
    rw [List.drop_eq_getElem_cons hp₁, List.drop_eq_getElem_cons hp₂] at hdrop
    rw [hsym] at hdrop
    exact List.lex_cons_iff.mp hdrop
  obtain ⟨k₁, hk₁, hge₁, hlt₁, hval₁⟩ := exists_edge_block edges hp₁
  obtain ⟨k₂, hk₂, hge₂, hlt₂, hval₂⟩ := exists_edge_block edges hp₂
  have hq₁ : (saPerm edges.flatten (psiOfEdges edges i₁)).val = nextTInBlocks 0 edges p₁ :=
    saPerm_psiOfEdges_val edges i₁
  have hq₂ : (saPerm edges.flatten (psiOfEdges edges i₂)).val = nextTInBlocks 0 edges p₂ :=
    saPerm_psiOfEdges_val edges i₂
  have hnext₁ : nextTInBlocks 0 edges p₁ =
      if p₁ + 1 < edgeStart edges k₁ + edges[k₁].length then p₁ + 1 else edgeStart edges k₁ := by
    simpa using nextTInBlocks_eq_of_block 0 edges hk₁ (by simpa using hge₁) (by simpa using hlt₁)
  have hnext₂ : nextTInBlocks 0 edges p₂ =
      if p₂ + 1 < edgeStart edges k₂ + edges[k₂].length then p₂ + 1 else edgeStart edges k₂ := by
    simpa using nextTInBlocks_eq_of_block 0 edges hk₂ (by simpa using hge₂) (by simpa using hlt₂)
  rw [hlt_iff, hq₁, hq₂, hnext₁, hnext₂]
  by_cases hs₁ : p₁ + 1 < edgeStart edges k₁ + edges[k₁].length <;>
    by_cases hs₂ : p₂ + 1 < edgeStart edges k₂ + edges[k₂].length
  · -- Case A: neither `p₁` nor `p₂` is the last position of its edge.
    simp only [hs₁, hs₂, ↓reduceIte]
    exact hdrop_succ
  · -- Case C: `p₁` is not last, `p₂` is last — impossible by `hdrop_succ`.
    exfalso
    have hp₁1 : p₁ + 1 < edges.flatten.length :=
      lt_of_lt_of_le hs₁ (by
        rw [← edgeStart_succ edges hk₁, ← edgeStart_length edges]
        exact edgeStart_mono edges (by omega) le_rfl)
    have hlt_v₁ : edges.flatten[p₁]'hp₁ < edges.flatten[p₁ + 1]'hp₁1 :=
      (getElem_lt_succ_iff_same_block hE hk₁ hge₁ hlt₁ hp₁1).mpr hs₁
    by_cases hp₂1 : p₂ + 1 < edges.flatten.length
    · have hle_v₂ : edges.flatten[p₂ + 1]'hp₂1 ≤ edges.flatten[p₂]'hp₂ := by
        by_contra hgt
        push Not at hgt
        exact hs₂ ((getElem_lt_succ_iff_same_block hE hk₂ hge₂ hlt₂ hp₂1).mp hgt)
      rw [List.drop_eq_getElem_cons hp₁1, List.drop_eq_getElem_cons hp₂1] at hdrop_succ
      have hgt_head : edges.flatten[p₂ + 1]'hp₂1 < edges.flatten[p₁ + 1]'hp₁1 := by
        rw [← hsym] at hle_v₂
        exact lt_of_le_of_lt hle_v₂ hlt_v₁
      exact lt_asymm hdrop_succ (List.Lex.rel hgt_head)
    · have hnil : edges.flatten.drop (p₂ + 1) = [] :=
        List.drop_eq_nil_of_le (by omega)
      rw [hnil] at hdrop_succ
      exact not_lt_nil _ hdrop_succ
  · -- Case B: `p₁` is last, `p₂` is not last.
    simp only [hs₁, hs₂, ↓reduceIte]
    have hp₂1 : p₂ + 1 < edges.flatten.length :=
      lt_of_lt_of_le hs₂ (by
        rw [← edgeStart_succ edges hk₂, ← edgeStart_length edges]
        exact edgeStart_mono edges (by omega) le_rfl)
    have hlt_v₂ : edges.flatten[p₂]'hp₂ < edges.flatten[p₂ + 1]'hp₂1 :=
      (getElem_lt_succ_iff_same_block hE hk₂ hge₂ hlt₂ hp₂1).mpr hs₂
    have hst₁_lt : edgeStart edges k₁ < edges.flatten.length :=
      edgeStart_lt_flatten (fun e he => (hE.1 e he).1) hk₁
    have hst₁_val : edges.flatten[edgeStart edges k₁]'hst₁_lt =
        edges[k₁][0]'(List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem hk₁)).1) := by
      obtain ⟨k', hk', ha, hb, hv⟩ := exists_edge_block edges hst₁_lt
      have hpos : 0 < edges[k₁].length := List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem hk₁)).1
      have hkk := edge_block_unique hk₁ hk' le_rfl (by omega) ha hb
      subst hkk
      simpa using hv
    have hle_start : edges[k₁][0]'(List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem hk₁)).1) ≤
        edges[k₁][p₁ - edgeStart edges k₁]'(by omega) := by
      rcases Nat.eq_zero_or_pos (p₁ - edgeStart edges k₁) with h0 | hpos
      · simp [h0]
      · exact (List.pairwise_iff_getElem.mp (hE.1 _ (List.getElem_mem hk₁)).2
          0 (p₁ - edgeStart edges k₁)
          (List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem hk₁)).1) (by omega) hpos).le
    have hhead_lt : edges.flatten[edgeStart edges k₁]'hst₁_lt < edges.flatten[p₂ + 1]'hp₂1 := by
      rw [hst₁_val]
      have h1 : edges.flatten[p₁]'hp₁ = edges.flatten[p₂]'hp₂ := hsym
      rw [hval₁] at h1
      omega
    rw [List.drop_eq_getElem_cons hst₁_lt, List.drop_eq_getElem_cons hp₂1]
    exact List.Lex.rel hhead_lt
  · -- Case D: both `p₁` and `p₂` are last positions of their edges.
    simp only [hs₁, hs₂, ↓reduceIte]
    have hend₁ : p₁ + 1 = edgeStart edges (k₁ + 1) := by
      rw [edgeStart_succ edges hk₁]; omega
    have hend₂ : p₂ + 1 = edgeStart edges (k₂ + 1) := by
      rw [edgeStart_succ edges hk₂]; omega
    have hk₂1 : k₂ + 1 < edges.length := by
      by_contra hge_len
      have hlen : k₂ + 1 = edges.length := by omega
      have hnil : edges.flatten.drop (p₂ + 1) = [] := by
        rw [hend₂, hlen, edgeStart_length]
        exact List.drop_eq_nil_of_le le_rfl
      rw [hnil] at hdrop_succ
      exact not_lt_nil _ hdrop_succ
    have hk₂_lt_k₁ : k₂ < k₁ := by
      by_cases hk₁1 : k₁ + 1 < edges.length
      · rw [hend₁, hend₂] at hdrop_succ
        have := (drop_edgeStart_lt_iff hE hk₂1 hk₁1).mp hdrop_succ
        omega
      · omega
    exact drop_edgeStart_strictAnti hE hk₂_lt_k₁ hk₁

/-- **Strict monotonicity on every `S(v)`**: for a valid hypergraph `G` and every `v < |V_G|`,
`Ψ` is strictly increasing on the node SA-interval `S(v)`. -/
theorem psi_strictMonoOn_nodeInterval {E : Type*} {G : MultiHypergraph ℕ E}
    (hG : IsValidHypergraph G) {v : ℕ} (hv : v < G.verts.card)
    {i₁ i₂ : Fin (constructT G).length} (hi : i₁ < i₂)
    (h1 : (nodeInterval (constructT G) v).1 ≤ i₁.val ∧ i₁.val < (nodeInterval (constructT G) v).2)
    (h2 : (nodeInterval (constructT G) v).1 ≤ i₂.val ∧ i₂.val < (nodeInterval (constructT G) v).2) :
    psi G i₁ < psi G i₂ := by
  have hsym₁ := (mem_nodeInterval_iff hG hv i₁).mp h1
  have hsym₂ := (mem_nodeInterval_iff hG hv i₂).mp h2
  exact psiOfEdges_strictMonoOn_symbol (sortedEdges_isOrderedEdgeList hG.nonempty_inc) hi
    (hsym₁.trans hsym₂.symm)

/-- **Theorem 2 (`theorem:increasing_subsequence`, `arXiv:2506.05023`, Appendix A)**:
For any valid hypergraph `G`, `Ψ` consists of at most `|V_G|` contiguous strictly increasing
subsequences:
1. The intervals `S(v)` (`v < |V_G|`) partition `{0, …, M_G - 1}` into `|V_G|` contiguous intervals
   on each of which `Ψ` is strictly increasing.
2. Consequently, the number of contiguous strictly increasing runs of `Ψ` (one plus the number of
   positions `i < M_G - 1` where `Ψ[i + 1] ≤ Ψ[i]`) is at most `|V_G|`. -/
theorem theorem_increasing_subsequence {E : Type*} {G : MultiHypergraph ℕ E}
    (hG : IsValidHypergraph G) :
    (∀ v < G.verts.card, ∀ i₁ i₂ : Fin (constructT G).length, i₁ < i₂ →
      (nodeInterval (constructT G) v).1 ≤ i₁.val → i₁.val < (nodeInterval (constructT G) v).2 →
      (nodeInterval (constructT G) v).1 ≤ i₂.val → i₂.val < (nodeInterval (constructT G) v).2 →
      psi G i₁ < psi G i₂) ∧
    (Finset.univ.filter fun i : Fin ((constructT G).length - 1) =>
      psi G ⟨i.val + 1, by omega⟩ ≤ psi G ⟨i.val, by omega⟩).card + 1 ≤ G.verts.card := by
  refine ⟨fun v hv i₁ i₂ hi h1a h1b h2a h2b =>
    psi_strictMonoOn_nodeInterval hG hv hi ⟨h1a, h1b⟩ ⟨h2a, h2b⟩, ?_⟩
  set D := bitvectorD (constructT G)
  have hTpos : 0 < (constructT G).length := by
    rw [constructT_length]; exact hG.totalRank_pos
  -- Every descent `i` with `Ψ[i + 1] ≤ Ψ[i]` forces `D[i + 1] = true`, with `0 < i + 1 < |T|`.
  let descents := Finset.univ.filter fun i : Fin ((constructT G).length - 1) =>
    psi G ⟨i.val + 1, by omega⟩ ≤ psi G ⟨i.val, by omega⟩
  let interiorOnes := Finset.univ.filter fun j : Fin D.length =>
    0 < j.val ∧ j.val < (constructT G).length ∧ D[j] = true
  have hinj : descents.card ≤ interiorOnes.card := by
    refine Finset.card_le_card_of_injOn
      (fun i => (⟨i.val + 1, by simp only [D, bitvectorD_length]; omega⟩ : Fin D.length)) ?_ ?_
    · intro i hi
      have hi_lt : i.val < (constructT G).length - 1 := i.isLt
      have hTlen : (constructT G).length = (sortedEdges G).flatten.length := rfl
      simp only [Finset.mem_coe, descents, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_coe, interiorOnes, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, by omega, ?_⟩
      have hne_sym :
          (constructT G)[(saPerm (constructT G) ⟨i.val, by omega⟩).val]'(saPerm _ _).isLt ≠
          (constructT G)[(saPerm (constructT G) ⟨i.val + 1, by omega⟩).val]'(saPerm _ _).isLt := by
        intro heq
        have hlt := psiOfEdges_strictMonoOn_symbol (sortedEdges_isOrderedEdgeList hG.nonempty_inc)
          (i₁ := ⟨i.val, by omega⟩) (i₂ := ⟨i.val + 1, by omega⟩) (by
            change i.val < i.val + 1; omega) heq
        exact not_lt_of_ge hi hlt
      have hmono := text_saPerm_mono (constructT G)
        (i := ⟨i.val, by omega⟩) (j := ⟨i.val + 1, by omega⟩) (by
          change i.val ≤ i.val + 1; omega)
      have hlt_sym := lt_of_le_of_ne hmono hne_sym
      have hD := bitvectorD_getElem_lt (constructT G) ⟨i.val + 1, by omega⟩
      simpa [D, hlt_sym] using hD
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
  -- Total `true` entries in `D` equal `|V_G| + 1`, and `0` and `|T|` are both `true`.
  let allOnes := Finset.univ.filter fun j : Fin D.length => D[j] = true
  have hall_card : allOnes.card = G.verts.card + 1 := by
    have hrank := rankT_eq_card_filter D D.length true
    rw [rankT_of_ge D true (by omega), bitvectorD_count_true hG] at hrank
    rw [hrank]
    congr 1
    ext j
    simp [allOnes]
  let j0 : Fin D.length := ⟨0, by simp only [D, bitvectorD_length]; omega⟩
  let jEnd : Fin D.length := ⟨(constructT G).length, by simp only [D, bitvectorD_length]; omega⟩
  have hj0_mem : j0 ∈ allOnes := by
    simp only [allOnes, Finset.mem_filter, Finset.mem_univ, true_and, j0]
    have := bitvectorD_getElem_lt (constructT G) ⟨0, hTpos⟩
    simpa [D] using this
  have hjEnd_mem : jEnd ∈ allOnes := by
    simp only [allOnes, Finset.mem_filter, Finset.mem_univ, true_and, jEnd]
    exact bitvectorD_last (constructT G)
  have hj0_ne : j0 ≠ jEnd := fun h => by
    have := congrArg Fin.val h
    simp only [j0, jEnd] at this
    omega
  have hsub : insert j0 (insert jEnd interiorOnes) ⊆ allOnes := by
    intro j hj
    simp only [Finset.mem_insert] at hj
    rcases hj with rfl | rfl | hj
    · exact hj0_mem
    · exact hjEnd_mem
    · simp only [interiorOnes, allOnes, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.2.2
  have hj0_not : j0 ∉ insert jEnd interiorOnes := by
    simp only [Finset.mem_insert, interiorOnes, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, j0]
    exact ⟨hj0_ne, fun h => by omega⟩
  have hjEnd_not : jEnd ∉ interiorOnes := by
    simp only [interiorOnes, Finset.mem_filter, Finset.mem_univ, true_and, jEnd]
    intro h; omega
  have hcard_bound := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hj0_not, Finset.card_insert_of_notMem hjEnd_not,
    hall_card] at hcard_bound
  change descents.card + 1 ≤ G.verts.card
  omega

end TheoremTwoMonotonicity

section SentinelAndAdjustPsi

/-- `embedVertex` is strictly monotone from `ℕ` to `SentinelAlpha`. -/
theorem embedVertex_strictMono : StrictMono embedVertex := by
  intro a b hab
  exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hab)

/-- Every embedded vertex lies strictly above `⊥` and strictly below `⊤`. -/
theorem bot_lt_embedVertex (v : ℕ) : (⊥ : SentinelAlpha) < embedVertex v :=
  WithBot.bot_lt_coe _

/-- Every embedded vertex lies strictly below `((⊤ : WithTop ℕ) : SentinelAlpha)`. -/
theorem embedVertex_lt_top (v : ℕ) :
    embedVertex v < ((⊤ : WithTop ℕ) : SentinelAlpha) :=
  WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top v)

/-- `⊥ < ((⊤ : WithTop ℕ) : SentinelAlpha)`. -/
theorem bot_lt_top_sentinel : (⊥ : SentinelAlpha) < ((⊤ : WithTop ℕ) : SentinelAlpha) :=
  WithBot.bot_lt_coe _

/-- Appending the lowest sentinel `⊥` after embedding into `SentinelAlpha` preserves strict
lexicographic order on lists of natural numbers. -/
theorem map_embedVertex_append_bot_lt {u v : List ℕ} (h : u < v) :
    u.map embedVertex ++ [⊥] < v.map embedVertex ++ [⊥] := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact (lt_irrefl [] h).elim
    | cons b v' =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append]
      exact List.Lex.rel (bot_lt_embedVertex b)
  | cons a u' ih =>
    cases v with
    | nil => exact nomatch h
    | cons b v' =>
      simp only [List.map_cons, List.cons_append]
      rcases lt_trichotomy a b with hab | rfl | hab
      · exact List.Lex.rel (embedVertex_strictMono hab)
      · exact List.lex_cons_iff.mpr (ih (List.lex_cons_iff.mp h))
      · exact absurd h (not_lt_of_gt (List.Lex.rel hab))

/-- **Exact suffix array of the sentinel-padded text** (`arXiv:2506.05023`, proof of Theorem 2):
`SA(T') = (|T| + 1) :: (SA(T).map (· + 1) ++ [0])`. -/
theorem suffixArray_paddedText (T : List ℕ) :
    suffixArray (paddedText T) =
      (T.length + 1) :: (((suffixArray T).map (· + 1)) ++ [0]) := by
  have hsa := isSuffixArray_suffixArray T
  set sa' := (T.length + 1) :: (((suffixArray T).map (· + 1)) ++ [0])
  symm
  rw [← isSuffixArray_iff_eq_suffixArray]
  constructor
  · -- Permutation of `List.range (T.length + 2)`
    have hperm_mid : ((suffixArray T).map (· + 1)).Perm ((List.range T.length).map (· + 1)) :=
      hsa.perm.map (· + 1)
    have hrange_eq : List.range (T.length + 2) =
        0 :: (((List.range T.length).map (· + 1)) ++ [T.length + 1]) := by
      rw [List.range_succ, List.range_succ_eq_map]
      simp
    rw [paddedText_length, hrange_eq]
    have h1 : sa'.Perm ((T.length + 1) :: (((List.range T.length).map (· + 1)) ++ [0])) :=
      List.Perm.cons _ (hperm_mid.append_right [0])
    have h2 : ((T.length + 1) :: (((List.range T.length).map (· + 1)) ++ [0])).Perm
        (0 :: (((List.range T.length).map (· + 1)) ++ [T.length + 1])) := by
      have ha := List.perm_append_singleton (T.length + 1) ((List.range T.length).map (· + 1))
      have hb := List.perm_append_singleton 0 ((List.range T.length).map (· + 1))
      exact (List.Perm.cons _ hb).trans
        ((List.Perm.swap _ _ _).trans (List.Perm.cons _ ha.symm))
    exact h1.trans h2
  · -- Strictly increasing suffixes of `paddedText T`
    dsimp only [sa']
    rw [List.pairwise_cons]
    constructor
    · -- First element `T.length + 1` has suffix `[⊥]`, strictly less than every other suffix.
      intro q hq
      have hdrop_last : (paddedText T).drop (T.length + 1) = [⊥] := by
        simpa [List.drop_eq_nil_of_le le_rfl] using drop_paddedText_succ T le_rfl
      rw [hdrop_last]
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hq
      rcases hq with ⟨p, hp, rfl⟩ | rfl
      · have hp_lt : p < T.length := hsa.mem_iff.mp hp
        rw [drop_paddedText_succ T hp_lt.le, List.drop_eq_getElem_cons hp_lt, List.map_cons,
          List.cons_append]
        exact List.Lex.rel (bot_lt_embedVertex _)
      · rw [drop_paddedText_zero]
        exact List.Lex.rel bot_lt_top_sentinel
    · -- Tail `(suffixArray T).map (· + 1) ++ [0]`
      rw [List.pairwise_append]
      refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
      · rw [List.pairwise_map]
        refine hsa.sorted.imp_of_mem fun {a b} ha hb hab => ?_
        have ha_lt : a < T.length := hsa.mem_iff.mp ha
        have hb_lt : b < T.length := hsa.mem_iff.mp hb
        rw [drop_paddedText_succ T ha_lt.le, drop_paddedText_succ T hb_lt.le]
        exact map_embedVertex_append_bot_lt hab
      · intro q hq z hz
        simp only [List.mem_singleton] at hz
        subst hz
        simp only [List.mem_map] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        have hp_lt : p < T.length := hsa.mem_iff.mp hp
        rw [drop_paddedText_succ T hp_lt.le, List.drop_eq_getElem_cons hp_lt, List.map_cons,
          List.cons_append, drop_paddedText_zero]
        exact List.Lex.rel (embedVertex_lt_top _)

/-- `SA'[0] = |T| + 1` on `paddedText T`. -/
theorem saPerm_paddedText_zero (T : List ℕ) :
    (saPerm (paddedText T) ⟨0, by simp⟩).val = T.length + 1 := by
  change (suffixArray (paddedText T))[0]'_ = T.length + 1
  simp [suffixArray_paddedText]

/-- `SA'[|T| + 1] = 0` on `paddedText T`. -/
theorem saPerm_paddedText_last (T : List ℕ) :
    (saPerm (paddedText T) ⟨T.length + 1, by simp⟩).val = 0 := by
  change (suffixArray (paddedText T))[T.length + 1]'_ = 0
  have hlen : (suffixArray T).length = T.length := (isSuffixArray_suffixArray T).length_eq
  simp only [suffixArray_paddedText]
  rw [List.getElem_cons_succ, List.getElem_append_right (by simp [hlen])]
  simp [hlen]

/-- `SA'[i + 1] = SA[i] + 1` for every `i < |T|` on `paddedText T`. -/
theorem saPerm_paddedText_succ (T : List ℕ) (i : Fin T.length) :
    (saPerm (paddedText T) ⟨i.val + 1, by simp⟩).val = (saPerm T i).val + 1 := by
  change (suffixArray (paddedText T))[i.val + 1]'_ = (suffixArray T)[i.val]'_ + 1
  have hlen : (suffixArray T).length = T.length := (isSuffixArray_suffixArray T).length_eq
  simp only [suffixArray_paddedText]
  rw [List.getElem_cons_succ, List.getElem_append_left (by simp [hlen])]
  simp

/-- Inverse suffix array of `paddedText T` at position `0` is `|T| + 1`. -/
theorem saPerm_symm_paddedText_zero (T : List ℕ) :
    ((saPerm (paddedText T)).symm ⟨0, by simp⟩).val = T.length + 1 := by
  have h : saPerm (paddedText T) ⟨T.length + 1, by simp⟩ = ⟨0, by simp⟩ :=
    Fin.ext (saPerm_paddedText_last T)
  have h2 := congrArg (fun x => ((saPerm (paddedText T)).symm x).val) h
  simpa using h2.symm

/-- Inverse suffix array of `paddedText T` at position `|T| + 1` is `0`. -/
theorem saPerm_symm_paddedText_last (T : List ℕ) :
    ((saPerm (paddedText T)).symm ⟨T.length + 1, by simp⟩).val = 0 := by
  have h : saPerm (paddedText T) ⟨0, by simp⟩ = ⟨T.length + 1, by simp⟩ :=
    Fin.ext (saPerm_paddedText_zero T)
  have h2 := congrArg (fun x => ((saPerm (paddedText T)).symm x).val) h
  simpa using h2.symm

/-- Inverse suffix array of `paddedText T` at position `p + 1` (`p < |T|`) is `SA⁻¹[p] + 1`. -/
theorem saPerm_symm_paddedText_succ (T : List ℕ) (p : Fin T.length) :
    ((saPerm (paddedText T)).symm ⟨p.val + 1, by simp⟩).val =
      ((saPerm T).symm p).val + 1 := by
  have h : saPerm (paddedText T) ⟨((saPerm T).symm p).val + 1, by simp⟩ =
      ⟨p.val + 1, by simp⟩ := by
    apply Fin.ext
    rw [saPerm_paddedText_succ]
    simp
  have h2 := congrArg (fun x => ((saPerm (paddedText T)).symm x).val) h
  simpa using h2.symm

/-- **Monotonicity of `Ψ'_CSA` on the sentinel-padded text** (`arXiv:2506.05023`, proof of
Theorem 2): on `paddedText T`, `Ψ'_CSA` is strictly increasing on every symbol interval. -/
theorem psiCSA_padded_strictMonoOn_symbol (T : List ℕ) {i₁ i₂ : Fin (paddedText T).length}
    (hi : i₁ < i₂)
    (hsym : (paddedText T)[(saPerm (paddedText T) i₁).val]'(saPerm _ i₁).isLt =
      (paddedText T)[(saPerm (paddedText T) i₂).val]'(saPerm _ i₂).isLt) :
    psiCSA (paddedText T) i₁ < psiCSA (paddedText T) i₂ := by
  have hsa := isSuffixArray_suffixArray (paddedText T)
  have hlt_iff : ∀ a b : Fin (paddedText T).length,
      a < b ↔ (paddedText T).drop (saPerm (paddedText T) a).val <
        (paddedText T).drop (saPerm (paddedText T) b).val := by
    intro a b
    exact hsa.lt_iff_drop_lt (r := a.val) (r' := b.val)
      (by rw [hsa.length_eq]; exact a.isLt)
      (by rw [hsa.length_eq]; exact b.isLt)
  set p₁ := (saPerm (paddedText T) i₁).val
  set p₂ := (saPerm (paddedText T) i₂).val
  have hp₁ : p₁ < (paddedText T).length := (saPerm (paddedText T) i₁).isLt
  have hp₂ : p₂ < (paddedText T).length := (saPerm (paddedText T) i₂).isLt
  -- Neither `p₁` nor `p₂` can be `T.length + 1` (the unique `⊥`), since `p₁ ≠ p₂` and equal.
  have hp_ne : p₁ ≠ p₂ := fun heq => ne_of_lt hi ((saPerm (paddedText T)).injective (Fin.ext heq))
  have hnot_last : ∀ p : Fin (paddedText T).length, ∀ q : Fin (paddedText T).length,
      p ≠ q → (paddedText T)[p.val]'p.isLt = (paddedText T)[q.val]'q.isLt →
      p.val + 1 < (paddedText T).length := by
    intro p q hpq heq_pq
    have hlen : (paddedText T).length = T.length + 2 := paddedText_length T
    by_contra hlast
    have hp_end : p.val = T.length + 1 := by omega
    have hval_p : (paddedText T)[p.val]'p.isLt = ⊥ := by
      simpa [hp_end] using paddedText_last T
    rw [hval_p] at heq_pq
    have hq_end : q.val = T.length + 1 := by
      rcases Nat.eq_zero_or_pos q.val with hq0 | hqpos
      · have hval_q : (paddedText T)[q.val]'q.isLt = ((⊤ : WithTop ℕ) : SentinelAlpha) := by
          simpa [hq0] using paddedText_zero T
        rw [hval_q] at heq_pq
        exact absurd heq_pq (ne_of_lt bot_lt_top_sentinel)
      · by_cases hq_lt : q.val < T.length + 1
        · have hval_q : (paddedText T)[q.val]'q.isLt = embedVertex T[q.val - 1] := by
            have := paddedText_succ T (p := q.val - 1) (by omega)
            simpa [show q.val - 1 + 1 = q.val by omega] using this
          rw [hval_q] at heq_pq
          exact absurd heq_pq (ne_of_lt (bot_lt_embedVertex _))
        · omega
    exact hpq (Fin.ext (by omega))
  have hp₁1 : p₁ + 1 < (paddedText T).length :=
    hnot_last (saPerm (paddedText T) i₁) (saPerm (paddedText T) i₂)
      (fun h => hp_ne (congrArg Fin.val h)) hsym
  have hp₂1 : p₂ + 1 < (paddedText T).length :=
    hnot_last (saPerm (paddedText T) i₂) (saPerm (paddedText T) i₁)
      (fun h => hp_ne (congrArg Fin.val h).symm) hsym.symm
  have hdrop := (hlt_iff i₁ i₂).mp hi
  rw [List.drop_eq_getElem_cons hp₁, List.drop_eq_getElem_cons hp₂, hsym] at hdrop
  have hdrop_succ := List.lex_cons_iff.mp hdrop
  have hq₁ : (saPerm (paddedText T) (psiCSA (paddedText T) i₁)).val = p₁ + 1 := by
    rw [saPerm_psiCSA_val]
    exact Nat.mod_eq_of_lt hp₁1
  have hq₂ : (saPerm (paddedText T) (psiCSA (paddedText T) i₂)).val = p₂ + 1 := by
    rw [saPerm_psiCSA_val]
    exact Nat.mod_eq_of_lt hp₂1
  rw [hlt_iff, hq₁, hq₂]
  exact hdrop_succ

private theorem adjustPsiLoop_spec {edges : List (List ℕ)} (hE : IsOrderedEdgeList edges)
    (hne_edges : edges ≠ []) :
    let saIdx : ℕ → ℕ := fun pos =>
      if h : pos < (paddedText edges.flatten).length then
        ((saPerm (paddedText edges.flatten)).symm ⟨pos, h⟩).val
      else 0
    let target : ℕ → ℕ := fun pos =>
      if pos = 0 then 0
      else if pos - 1 < edges.flatten.length then saIdx (nextTInBlocks 0 edges (pos - 1) + 1)
      else edges.flatten.length + 1
    ∀ (rem : ℕ) (ψ : List ℕ) (lastFirst : ℕ),
      rem ≤ edges.flatten.length + 1 →
      ψ.length = (paddedText edges.flatten).length →
      (edges.flatten.length + 1 - rem = 0 → lastFirst = 0) →
      (0 < edges.flatten.length + 1 - rem →
        edges.flatten.length + 1 - rem < edges.flatten.length + 1 →
        ∃ (k : ℕ) (hk : k < edges.length),
          edgeStart edges k ≤ edges.flatten.length + 1 - rem - 1 ∧
          edges.flatten.length + 1 - rem - 1 < edgeStart edges k + edges[k].length ∧
          lastFirst = saIdx (edgeStart edges k + 1)) →
      (∀ q < edges.flatten.length + 1 - rem, ψ.getD (saIdx q) 0 = target q) →
      (∀ q, edges.flatten.length + 1 - rem ≤ q → q < (paddedText edges.flatten).length →
        ψ.getD (saIdx q) 0 = saIdx ((q + 1) % (paddedText edges.flatten).length)) →
      let res := adjustPsiLoop (rem + 1) ψ
        (saIdx (edges.flatten.length + 1 - rem))
        (saIdx ((edges.flatten.length + 1 - rem + 1) % (paddedText edges.flatten).length))
        lastFirst
      res.length = (paddedText edges.flatten).length ∧
      ∀ q < (paddedText edges.flatten).length, res.getD (saIdx q) 0 = target q := by
  intro saIdx target rem
  have hT'_len : (paddedText edges.flatten).length = edges.flatten.length + 2 :=
    paddedText_length edges.flatten
  have hsaIdx_lt : ∀ q < (paddedText edges.flatten).length,
      saIdx q < (paddedText edges.flatten).length := by
    intro q hq
    simp only [saIdx, hq, ↓reduceDIte]
    exact ((saPerm (paddedText edges.flatten)).symm ⟨q, hq⟩).isLt
  have hsaIdx_inj : ∀ q₁ q₂,
      q₁ < (paddedText edges.flatten).length → q₂ < (paddedText edges.flatten).length →
      saIdx q₁ = saIdx q₂ → q₁ = q₂ := by
    intro q₁ q₂ h1 h2 heq
    simp only [saIdx, h1, h2, ↓reduceDIte] at heq
    have := (saPerm (paddedText edges.flatten)).symm.injective (Fin.ext heq)
    exact congrArg Fin.val this
  have hsaIdx_zero : saIdx 0 = edges.flatten.length + 1 := by
    simp only [saIdx, show 0 < (paddedText edges.flatten).length by omega, ↓reduceDIte]
    exact saPerm_symm_paddedText_zero edges.flatten
  have hsaIdx_last : saIdx (edges.flatten.length + 1) = 0 := by
    simp only [saIdx, show edges.flatten.length + 1 < (paddedText edges.flatten).length by omega,
      ↓reduceDIte]
    exact saPerm_symm_paddedText_last edges.flatten
  have hsaIdx_succ : ∀ p (hp : p < edges.flatten.length),
      saIdx (p + 1) = ((saPerm edges.flatten).symm ⟨p, hp⟩).val + 1 := by
    intro p hp
    simp only [saIdx, show p + 1 < (paddedText edges.flatten).length by omega, ↓reduceDIte]
    exact saPerm_symm_paddedText_succ edges.flatten ⟨p, hp⟩
  have hT_pos : 0 < edges.flatten.length := by
    cases edges with
    | nil => exact (hne_edges rfl).elim
    | cons e es =>
      have he_ne : e ≠ [] := (hE.1 e List.mem_cons_self).1
      have hpos : 0 < e.length := List.length_pos_iff.mpr he_ne
      simp; omega
  induction rem with
  | zero =>
    intro ψ lastFirst _ hlen _ _ hdone hunmod
    simp only [Nat.sub_zero] at hdone hunmod ⊢
    rw [hsaIdx_last, adjustPsiLoop_succ_zero]
    refine ⟨hlen, fun q hq => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : q < edges.flatten.length + 2)) with
      hlt | rfl
    · exact hdone q hlt
    · have hu := hunmod (edges.flatten.length + 1) le_rfl hq
      have hmod : (edges.flatten.length + 1 + 1) % (paddedText edges.flatten).length = 0 := by
        rw [hT'_len]; exact Nat.mod_self _
      rw [hu, hmod, hsaIdx_zero]
      simp [target]
  | succ rem ih =>
    intro ψ lastFirst hrem hlen hlf0 hlfpos hdone hunmod
    set pos := edges.flatten.length + 1 - (rem + 1)
    have hpos_lt : pos < edges.flatten.length + 1 := by omega
    have hpos_lt' : pos < (paddedText edges.flatten).length := by omega
    have hcur_ne : saIdx pos ≠ 0 := by
      intro h0
      have := hsaIdx_inj pos (edges.flatten.length + 1) hpos_lt' (by omega)
        (h0.trans hsaIdx_last.symm)
      omega
    have hnext_mod : (pos + 1) % (paddedText edges.flatten).length = pos + 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hcur_lt : saIdx pos < ψ.length := by rw [hlen]; exact hsaIdx_lt pos hpos_lt'
    have hnxt_lt : saIdx (pos + 1) < ψ.length := by rw [hlen]; exact hsaIdx_lt (pos + 1) (by omega)
    have hcur_ne_nxt : saIdx pos ≠ saIdx (pos + 1) := by
      intro h
      have := hsaIdx_inj pos (pos + 1) hpos_lt' (by omega) h
      omega
    have hstep_unfold :
        adjustPsiLoop (rem + 1 + 1) ψ (saIdx pos)
          (saIdx ((pos + 1) % (paddedText edges.flatten).length)) lastFirst =
        let ψ' := if saIdx (pos + 1) < saIdx pos then ψ.set (saIdx pos) lastFirst else ψ
        let lastFirst' := if saIdx (pos + 1) < saIdx pos then saIdx (pos + 1) else lastFirst
        adjustPsiLoop (rem + 1) ψ' (saIdx (pos + 1))
          (ψ'.getD (saIdx (pos + 1)) 0) lastFirst' := by
      rw [hnext_mod]
      exact adjustPsiLoop_succ_ne_zero (rem + 1) ψ hcur_ne (saIdx (pos + 1)) lastFirst
    rw [hstep_unfold]
    dsimp only
    set cond := saIdx (pos + 1) < saIdx pos
    set ψ' := if cond then ψ.set (saIdx pos) lastFirst else ψ
    set lastFirst' := if cond then saIdx (pos + 1) else lastFirst
    have hψ'_len : ψ'.length = (paddedText edges.flatten).length := by
      by_cases hc : cond <;> simp [ψ', hc, hlen]
    have hψ'_getD_ne : ∀ idx, idx < (paddedText edges.flatten).length → idx ≠ saIdx pos →
        ψ'.getD idx 0 = ψ.getD idx 0 := by
      intro idx hidx hne
      rw [getD_eq_getElem _ _ (by omega), getD_eq_getElem _ _ (by omega)]
      by_cases hc : cond
      · simp [ψ', hc, List.getElem_set_ne hne.symm]
      · simp [ψ', hc]
    have hψ'_getD_self : cond → ψ'.getD (saIdx pos) 0 = lastFirst := by
      intro hc
      rw [getD_eq_getElem _ _ (by rw [hψ'_len]; exact hsaIdx_lt pos hpos_lt')]
      simp [ψ', hc]
    have hnxt'_eq : ψ'.getD (saIdx (pos + 1)) 0 =
        saIdx ((pos + 1 + 1) % (paddedText edges.flatten).length) := by
      rw [hψ'_getD_ne _ (hsaIdx_lt (pos + 1) (by omega)) hcur_ne_nxt.symm]
      exact hunmod (pos + 1) (by omega) (by omega)
    rw [hnxt'_eq]
    have hpos_succ : edges.flatten.length + 1 - rem = pos + 1 := by omega
    rw [← hpos_succ]
    refine ih ψ' lastFirst' (by omega) hψ'_len (fun h0 => by omega) ?_ ?_ ?_
    · -- Invariant on `lastFirst'` at `pos + 1`
      intro _ hpos1_lt
      rw [hpos_succ] at hpos1_lt ⊢
      rcases Nat.eq_zero_or_pos pos with hpos0 | hpos_gt
      · have hcond : cond := by
          simp only [cond, hpos0, Nat.zero_add, hsaIdx_zero, hsaIdx_succ 0 hT_pos]
          have := ((saPerm edges.flatten).symm ⟨0, hT_pos⟩).isLt
          omega
        have hk0 : 0 < edges.length := List.length_pos_iff.mpr hne_edges
        have hlen0 : 0 < edges[0].length :=
          List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem hk0)).1
        refine ⟨0, hk0, by simp [hpos0], by simp [hpos0]; omega, ?_⟩
        simp [lastFirst', hcond, hpos0]
      · set p := pos - 1
        have hp : p < edges.flatten.length := by omega
        obtain ⟨k, hk, hge, hlt, hlf_eq⟩ := hlfpos hpos_gt hpos_lt
        have hp_pos : pos = p + 1 := by omega
        by_cases hsame : p + 1 < edgeStart edges k + edges[k].length
        · have hp1 : p + 1 < edges.flatten.length :=
            lt_of_lt_of_le hsame (by
              rw [← edgeStart_succ edges hk, ← edgeStart_length edges]
              exact edgeStart_mono edges (by omega) le_rfl)
          have hlt_sym : edges.flatten[p]'hp < edges.flatten[p + 1]'hp1 :=
            (getElem_lt_succ_iff_same_block hE hk hge hlt hp1).mpr hsame
          have hlt_sa :
              ((saPerm edges.flatten).symm ⟨p, hp⟩).val <
                ((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).val := by
            have hsa := isSuffixArray_suffixArray edges.flatten
            have h := hsa.lt_iff_drop_lt (r := ((saPerm edges.flatten).symm ⟨p, hp⟩).val)
              (r' := ((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).val)
              (by rw [hsa.length_eq]; exact ((saPerm edges.flatten).symm ⟨p, hp⟩).isLt)
              (by rw [hsa.length_eq]; exact ((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).isLt)
            have hsa1 : (suffixArray edges.flatten)[((saPerm edges.flatten).symm ⟨p, hp⟩).val]'(by
                rw [hsa.length_eq]; exact ((saPerm edges.flatten).symm ⟨p, hp⟩).isLt) = p :=
              congrArg Fin.val (Equiv.apply_symm_apply (saPerm edges.flatten) ⟨p, hp⟩)
            have hsa2 :
                (suffixArray edges.flatten)[((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).val]'(by
                  rw [hsa.length_eq]; exact ((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).isLt) =
                  p + 1 :=
              congrArg Fin.val (Equiv.apply_symm_apply (saPerm edges.flatten) ⟨p + 1, hp1⟩)
            rw [hsa1, hsa2] at h
            rw [h, List.drop_eq_getElem_cons hp, List.drop_eq_getElem_cons hp1]
            exact List.Lex.rel hlt_sym
          have hnot_cond : ¬ cond := by
            simp only [cond, hp_pos, hsaIdx_succ p hp, hsaIdx_succ (p + 1) hp1]
            omega
          refine ⟨k, hk, by omega, by omega, ?_⟩
          simp [lastFirst', hnot_cond, hlf_eq]
        · have hend : p + 1 = edgeStart edges (k + 1) := by
            rw [edgeStart_succ edges hk]; omega
          have hk1 : k + 1 < edges.length := by
            by_contra hge_len
            have hlen_eq : k + 1 = edges.length := by omega
            have hp_last : p + 1 = edges.flatten.length := by rw [hend, hlen_eq, edgeStart_length]
            omega
          have hp1 : p + 1 < edges.flatten.length := by
            rw [hend]
            exact edgeStart_lt_flatten (fun e he => (hE.1 e he).1) hk1
          have hle_sym : edges.flatten[p + 1]'hp1 ≤ edges.flatten[p]'hp := by
            by_contra hgt
            push Not at hgt
            exact hsame ((getElem_lt_succ_iff_same_block hE hk hge hlt hp1).mp hgt)
          have hdrop_lt : edges.flatten.drop (p + 1) < edges.flatten.drop p :=
            suffix_order_of_isOrderedEdgeList hE hp1 hle_sym
          have hlt_sa :
              ((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).val <
                ((saPerm edges.flatten).symm ⟨p, hp⟩).val := by
            have hsa := isSuffixArray_suffixArray edges.flatten
            have h := hsa.lt_iff_drop_lt (r := ((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).val)
              (r' := ((saPerm edges.flatten).symm ⟨p, hp⟩).val)
              (by rw [hsa.length_eq]; exact ((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).isLt)
              (by rw [hsa.length_eq]; exact ((saPerm edges.flatten).symm ⟨p, hp⟩).isLt)
            have hsa1 :
                (suffixArray edges.flatten)[((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).val]'(by
                  rw [hsa.length_eq]; exact ((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).isLt) =
                  p + 1 :=
              congrArg Fin.val (Equiv.apply_symm_apply (saPerm edges.flatten) ⟨p + 1, hp1⟩)
            have hsa2 : (suffixArray edges.flatten)[((saPerm edges.flatten).symm ⟨p, hp⟩).val]'(by
                rw [hsa.length_eq]; exact ((saPerm edges.flatten).symm ⟨p, hp⟩).isLt) = p :=
              congrArg Fin.val (Equiv.apply_symm_apply (saPerm edges.flatten) ⟨p, hp⟩)
            rw [hsa1, hsa2] at h
            exact h.mpr hdrop_lt
          have hcond : cond := by
            simp only [cond, hp_pos, hsaIdx_succ p hp, hsaIdx_succ (p + 1) hp1]
            omega
          have hpos_len1 : 0 < edges[k + 1].length :=
            List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem hk1)).1
          refine ⟨k + 1, hk1, by omega, by omega, ?_⟩
          simp [lastFirst', hcond, hp_pos, hend]
    · -- Invariant `hdone` on `q < pos + 1`
      intro q hq
      rw [hpos_succ] at hq
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hqlt | rfl
      · have hne : saIdx q ≠ saIdx pos := fun h =>
          ne_of_lt hqlt (hsaIdx_inj q pos (by omega) hpos_lt' h)
        rw [hψ'_getD_ne _ (hsaIdx_lt q (by omega)) hne]
        exact hdone q hqlt
      · -- At `q = pos`, prove `ψ'.getD (saIdx pos) 0 = target pos`!
        rcases Nat.eq_zero_or_pos pos with hpos0 | hpos_gt
        · have hcond : cond := by
            simp only [cond, hpos0, Nat.zero_add, hsaIdx_zero, hsaIdx_succ 0 hT_pos]
            have := ((saPerm edges.flatten).symm ⟨0, hT_pos⟩).isLt
            omega
          rw [hψ'_getD_self hcond, hlf0 hpos0]
          simp [target, hpos0]
        · set p := pos - 1
          have hp : p < edges.flatten.length := by omega
          have hp_pos : pos = p + 1 := by omega
          obtain ⟨k, hk, hge, hlt, hlf_eq⟩ := hlfpos hpos_gt hpos_lt
          have hnext_blk : nextTInBlocks 0 edges p =
              if p + 1 < edgeStart edges k + edges[k].length then p + 1
              else edgeStart edges k := by
            simpa using
              nextTInBlocks_eq_of_block 0 edges hk (by simpa using hge) (by simpa using hlt)
          have htgt : target pos = saIdx (nextTInBlocks 0 edges p + 1) := by
            have hne0 : pos ≠ 0 := by omega
            have hltp : pos - 1 < edges.flatten.length := by omega
            simp only [target, hne0, ↓reduceIte, hltp, p]
          rw [htgt, hnext_blk]
          by_cases hsame : p + 1 < edgeStart edges k + edges[k].length
          · have hp1 : p + 1 < edges.flatten.length :=
              lt_of_lt_of_le hsame (by
                rw [← edgeStart_succ edges hk, ← edgeStart_length edges]
                exact edgeStart_mono edges (by omega) le_rfl)
            have hlt_sym : edges.flatten[p]'hp < edges.flatten[p + 1]'hp1 :=
              (getElem_lt_succ_iff_same_block hE hk hge hlt hp1).mpr hsame
            have hlt_sa :
                ((saPerm edges.flatten).symm ⟨p, hp⟩).val <
                  ((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).val := by
              have hsa := isSuffixArray_suffixArray edges.flatten
              have h := hsa.lt_iff_drop_lt (r := ((saPerm edges.flatten).symm ⟨p, hp⟩).val)
                (r' := ((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).val)
                (by rw [hsa.length_eq]; exact ((saPerm edges.flatten).symm ⟨p, hp⟩).isLt)
                (by rw [hsa.length_eq]; exact ((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).isLt)
              have hsa1 : (suffixArray edges.flatten)[((saPerm edges.flatten).symm ⟨p, hp⟩).val]'(by
                  rw [hsa.length_eq]; exact ((saPerm edges.flatten).symm ⟨p, hp⟩).isLt) = p :=
                congrArg Fin.val (Equiv.apply_symm_apply (saPerm edges.flatten) ⟨p, hp⟩)
              have hsa2 :
                  (suffixArray edges.flatten)[((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).val]'(by
                    rw [hsa.length_eq]; exact ((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).isLt) =
                    p + 1 :=
                congrArg Fin.val (Equiv.apply_symm_apply (saPerm edges.flatten) ⟨p + 1, hp1⟩)
              rw [hsa1, hsa2] at h
              rw [h, List.drop_eq_getElem_cons hp, List.drop_eq_getElem_cons hp1]
              exact List.Lex.rel hlt_sym
            have hnot_cond : ¬ cond := by
              simp only [cond, hp_pos, hsaIdx_succ p hp, hsaIdx_succ (p + 1) hp1]
              omega
            simp only [ψ', hnot_cond, ↓reduceIte, hsame]
            have hu := hunmod pos le_rfl hpos_lt'
            rw [hu, hnext_mod, hp_pos]
          · have hend : p + 1 = edgeStart edges (k + 1) := by
              rw [edgeStart_succ edges hk]; omega
            have hcond : cond := by
              by_cases hk1 : k + 1 < edges.length
              · have hp1 : p + 1 < edges.flatten.length := by
                  rw [hend]
                  exact edgeStart_lt_flatten (fun e he => (hE.1 e he).1) hk1
                have hle_sym : edges.flatten[p + 1]'hp1 ≤ edges.flatten[p]'hp := by
                  by_contra hgt
                  push Not at hgt
                  exact hsame ((getElem_lt_succ_iff_same_block hE hk hge hlt hp1).mp hgt)
                have hdrop_lt : edges.flatten.drop (p + 1) < edges.flatten.drop p :=
                  suffix_order_of_isOrderedEdgeList hE hp1 hle_sym
                have hlt_sa :
                    ((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).val <
                      ((saPerm edges.flatten).symm ⟨p, hp⟩).val := by
                  have hsa := isSuffixArray_suffixArray edges.flatten
                  have h := hsa.lt_iff_drop_lt (r := ((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).val)
                    (r' := ((saPerm edges.flatten).symm ⟨p, hp⟩).val)
                    (by rw [hsa.length_eq]; exact ((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).isLt)
                    (by rw [hsa.length_eq]; exact ((saPerm edges.flatten).symm ⟨p, hp⟩).isLt)
                  have hsa1 :
                      (suffixArray edges.flatten)[
                        ((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).val]'(by
                          rw [hsa.length_eq]
                          exact ((saPerm edges.flatten).symm ⟨p + 1, hp1⟩).isLt) =
                        p + 1 :=
                    congrArg Fin.val (Equiv.apply_symm_apply (saPerm edges.flatten) ⟨p + 1, hp1⟩)
                  have hsa2 :
                      (suffixArray edges.flatten)[((saPerm edges.flatten).symm ⟨p, hp⟩).val]'(by
                        rw [hsa.length_eq]; exact ((saPerm edges.flatten).symm ⟨p, hp⟩).isLt) = p :=
                    congrArg Fin.val (Equiv.apply_symm_apply (saPerm edges.flatten) ⟨p, hp⟩)
                  rw [hsa1, hsa2] at h
                  exact h.mpr hdrop_lt
                simp only [cond, hp_pos, hsaIdx_succ p hp, hsaIdx_succ (p + 1) hp1]
                omega
              · have hlen : k + 1 = edges.length := by omega
                have hp_last : p + 1 = edges.flatten.length := by
                  rw [hend, hlen, edgeStart_length]
                have hpos_end : pos = edges.flatten.length := by omega
                have hpos1_end : pos + 1 = edges.flatten.length + 1 := by omega
                simp only [cond, hpos1_end, hsaIdx_last]
                rw [hp_pos, hsaIdx_succ p hp]
                omega
            rw [hψ'_getD_self hcond]
            simp only [hsame, ↓reduceIte, hlf_eq]
    · -- Invariant `hunmod` on `q ≥ pos + 1`
      intro q hq1 hq2
      rw [hpos_succ] at hq1
      have hne : saIdx q ≠ saIdx pos := fun h =>
        ne_of_gt (by omega : pos < q) (hsaIdx_inj q pos hq2 hpos_lt' h)
      rw [hψ'_getD_ne _ (hsaIdx_lt q hq2) hne]
      exact hunmod q (by omega) hq2

/-- **Algorithm 2 (`adjustΨ`) exact correctness with sentinel padding** (`arXiv:2506.05023`,
Algorithm 2 & proof of Theorem 2): for any nonempty `IsOrderedEdgeList`, running `adjustPsi` on
`Ψ_CSA(paddedText T)` and removing the sentinel 2-cycle `{0, M_G + 1}` yields the exact
edge-cycle permutation `psiOfEdges edges`. -/
theorem adjustPsiPadded_eq_psiOfEdges {edges : List (List ℕ)} (hE : IsOrderedEdgeList edges)
    (hne : edges ≠ []) :
    adjustPsiPadded edges.flatten =
      List.ofFn (fun i : Fin edges.flatten.length => (psiOfEdges edges i).val) := by
  set ψ₀ := List.ofFn (fun i : Fin (paddedText edges.flatten).length =>
    (psiCSA (paddedText edges.flatten) i).val)
  have hT'_len : (paddedText edges.flatten).length = edges.flatten.length + 2 :=
    paddedText_length edges.flatten
  have hψ₀_len : ψ₀.length = (paddedText edges.flatten).length := by simp [ψ₀]
  let saIdx : ℕ → ℕ := fun pos =>
    if h : pos < (paddedText edges.flatten).length then
      ((saPerm (paddedText edges.flatten)).symm ⟨pos, h⟩).val
    else 0
  have hsaIdx_zero : saIdx 0 = edges.flatten.length + 1 := by
    simp only [saIdx, show 0 < (paddedText edges.flatten).length by omega, ↓reduceDIte]
    exact saPerm_symm_paddedText_zero edges.flatten
  have hsaIdx_last : saIdx (edges.flatten.length + 1) = 0 := by
    simp only [saIdx, show edges.flatten.length + 1 < (paddedText edges.flatten).length by omega,
      ↓reduceDIte]
    exact saPerm_symm_paddedText_last edges.flatten
  have hsaIdx_succ : ∀ p (hp : p < edges.flatten.length),
      saIdx (p + 1) = ((saPerm edges.flatten).symm ⟨p, hp⟩).val + 1 := by
    intro p hp
    simp only [saIdx, show p + 1 < (paddedText edges.flatten).length by omega, ↓reduceDIte]
    exact saPerm_symm_paddedText_succ edges.flatten ⟨p, hp⟩
  have hψ₀_at : ∀ q, q < (paddedText edges.flatten).length →
      ψ₀.getD (saIdx q) 0 = saIdx ((q + 1) % (paddedText edges.flatten).length) := by
    intro q hq
    have hidx_lt : saIdx q < (paddedText edges.flatten).length := by
      simp only [saIdx, hq, ↓reduceDIte]
      exact ((saPerm (paddedText edges.flatten)).symm ⟨q, hq⟩).isLt
    rw [getD_eq_getElem _ _ (by omega)]
    have hget : ψ₀[saIdx q]'(by omega) =
        (psiCSA (paddedText edges.flatten) ⟨saIdx q, hidx_lt⟩).val := by
      simp only [ψ₀, List.getElem_ofFn]
    rw [hget]
    have hfin : (⟨saIdx q, hidx_lt⟩ : Fin (paddedText edges.flatten).length) =
        (saPerm (paddedText edges.flatten)).symm ⟨q, hq⟩ := by
      apply Fin.ext
      simp only [saIdx, hq, ↓reduceDIte]
    rw [hfin, psiCSA_apply_eq, Equiv.apply_symm_apply]
    have hsh : shiftPerm (paddedText edges.flatten).length ⟨q, hq⟩ =
        ⟨(q + 1) % (paddedText edges.flatten).length,
          Nat.mod_lt _ (by omega : 0 < (paddedText edges.flatten).length)⟩ :=
      Fin.ext (shiftPerm_apply_val _ _)
    rw [hsh]
    simp only [saIdx, Nat.mod_lt _ (by omega : 0 < (paddedText edges.flatten).length),
      ↓reduceDIte]
  have hcur0 : ψ₀.getD 0 0 = saIdx 0 := by
    have h := hψ₀_at (edges.flatten.length + 1) (by omega)
    have hmod : (edges.flatten.length + 1 + 1) % (paddedText edges.flatten).length = 0 := by
      rw [hT'_len]; exact Nat.mod_self _
    rw [hsaIdx_last, hmod] at h
    exact h
  have hnxt0 : ψ₀.getD (saIdx 0) 0 = saIdx ((0 + 1) % (paddedText edges.flatten).length) :=
    hψ₀_at 0 (by omega)
  have hspec := adjustPsiLoop_spec hE hne (edges.flatten.length + 1) ψ₀ 0 le_rfl hψ₀_len
    (fun _ => rfl) (by simp) (by simp)
    (fun q _ hq => hψ₀_at q hq)
  simp only [Nat.sub_self] at hspec
  have hloop_eq : adjustPsi ψ₀ =
      adjustPsiLoop (edges.flatten.length + 1 + 1) ψ₀ (saIdx 0)
        (saIdx ((0 + 1) % (paddedText edges.flatten).length)) 0 := by
    rw [adjustPsi_eq_loop, hcur0, hnxt0, hψ₀_len, hT'_len]
  obtain ⟨hadj_len, hadj_val⟩ := hspec
  rw [← hloop_eq] at hadj_len hadj_val
  rw [adjustPsiPadded_eq_map]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_take, List.length_drop, List.length_ofFn]
    change min edges.flatten.length ((adjustPsi ψ₀).length - 1) = edges.flatten.length
    omega
  · intro i hi1 hi2
    have hiT : i < edges.flatten.length := by simpa using hi2
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    set p : Fin edges.flatten.length := saPerm edges.flatten ⟨i, hiT⟩
    have hidx : saIdx (p.val + 1) = i + 1 := by
      rw [hsaIdx_succ p.val p.isLt]
      simp [p]
    have hval := hadj_val (p.val + 1) (by omega)
    have hval' : (adjustPsi ψ₀).getD (i + 1) 0 = saIdx (nextTInBlocks 0 edges p.val + 1) := by
      have hp1_ne : p.val + 1 ≠ 0 := by omega
      have hval1 : (adjustPsi ψ₀).getD (saIdx (p.val + 1)) 0 =
          if p.val + 1 = 0 then 0
          else if p.val + 1 - 1 < edges.flatten.length then
            saIdx (nextTInBlocks 0 edges (p.val + 1 - 1) + 1)
          else edges.flatten.length + 1 := hval
      rw [hidx] at hval1
      simp only [hp1_ne, ↓reduceIte, Nat.add_sub_cancel, p.isLt] at hval1
      exact hval1
    have hnext_lt : nextTInBlocks 0 edges p.val < edges.flatten.length := by
      simpa using (nextTInBlocks_lt 0 edges (p := p.val) (Nat.zero_le _) (by simpa using p.isLt)).2
    have hidx_next : saIdx (nextTInBlocks 0 edges p.val + 1) =
        (psiOfEdges edges ⟨i, hiT⟩).val + 1 := by
      rw [hsaIdx_succ _ hnext_lt, psiOfEdges_apply_eq]
      have hne_eq : (⟨nextTInBlocks 0 edges p.val, hnext_lt⟩ : Fin edges.flatten.length) =
          edgeNextPerm edges p := Fin.ext (edgeNextPerm_apply_val edges p).symm
      rw [hne_eq]
    have hget : (adjustPsi ψ₀)[1 + i]'(by omega) = (adjustPsi ψ₀).getD (i + 1) 0 := by
      rw [getD_eq_getElem _ _ (by omega)]
      congr 1
      omega
    rw [hget, hval', hidx_next]
    omega

/-- **Algorithm 2 (`adjustΨ`) exact correctness for any valid hypergraph `G`** (`arXiv:2506.05023`,
Algorithm 2 & proof of Theorem 2). -/
theorem adjustPsiPadded_constructT_eq_psi {E : Type*} {G : MultiHypergraph ℕ E}
    (hG : IsValidHypergraph G) :
    adjustPsiPadded (constructT G) =
      List.ofFn (fun i : Fin (constructT G).length => (psi G i).val) := by
  have hne : sortedEdges G ≠ [] := by
    intro h0
    have hlen := constructT_length G
    rw [constructT_length_eq_flatten, h0, List.flatten_nil, List.length_nil] at hlen
    have hpos := hG.totalRank_pos
    omega
  exact adjustPsiPadded_eq_psiOfEdges (sortedEdges_isOrderedEdgeList hG.nonempty_inc) hne

end SentinelAndAdjustPsi

section Decompression

variable {E : Type*}

/-- Iterated power of `edgeNextPerm` on a position inside block `k` cycles modulo
`edges[k].length`. -/
theorem edgeNextPerm_pow_of_block (edges : List (List ℕ)) {k : ℕ} (hk : k < edges.length)
    (p : Fin edges.flatten.length)
    (hge : edgeStart edges k ≤ p.val) (hlt : p.val < edgeStart edges k + edges[k].length)
    (r : ℕ) :
    ((edgeNextPerm edges ^ r) p).val =
      edgeStart edges k + (p.val - edgeStart edges k + r) % edges[k].length := by
  have hlen_pos : 0 < edges[k].length := by omega
  induction r with
  | zero =>
    simp [Nat.mod_eq_of_lt (by omega : p.val - edgeStart edges k < edges[k].length)]
    omega
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    set q := (edgeNextPerm edges ^ r) p
    have hq_val : q.val =
        edgeStart edges k + (p.val - edgeStart edges k + r) % edges[k].length := ih
    have hq_ge : edgeStart edges k ≤ q.val := by omega
    have hq_lt : q.val < edgeStart edges k + edges[k].length := by
      have := Nat.mod_lt (p.val - edgeStart edges k + r) hlen_pos
      omega
    have hnext : (edgeNextPerm edges q).val =
        if q.val + 1 < edgeStart edges k + edges[k].length then
          q.val + 1
        else edgeStart edges k := by
      rw [edgeNextPerm_apply_val]
      simpa using
        nextTInBlocks_eq_of_block 0 edges hk (by simpa using hq_ge) (by simpa using hq_lt)
    rw [hnext]
    set m := (p.val - edgeStart edges k + r) % edges[k].length
    have hm : m < edges[k].length := Nat.mod_lt _ hlen_pos
    have hmod_succ : (p.val - edgeStart edges k + (r + 1)) % edges[k].length =
        (m + 1) % edges[k].length := by
      rw [show p.val - edgeStart edges k + (r + 1) = (p.val - edgeStart edges k + r) + 1 by omega,
        ← Nat.mod_add_mod]
    rw [hmod_succ]
    split_ifs with hlt1
    · have hm1 : m + 1 < edges[k].length := by omega
      rw [Nat.mod_eq_of_lt hm1]; omega
    · have hm1 : m + 1 = edges[k].length := by omega
      rw [hm1, Nat.mod_self, add_zero]

/-- Conjugation formula for powers of `psiOfEdges`. -/
theorem psiOfEdges_pow_apply (edges : List (List ℕ)) (r : ℕ) (i : Fin edges.flatten.length) :
    (psiOfEdges edges ^ r) i =
      (saPerm edges.flatten).symm ((edgeNextPerm edges ^ r) (saPerm edges.flatten i)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply,
      psiOfEdges_apply_eq, Equiv.apply_symm_apply]

/-- **Cycle period equals edge rank**: for any SA-position `i` belonging to edge block `k`,
`(Ψ^r) i = i` iff `edges[k].length ∣ r`. -/
theorem psiOfEdges_pow_eq_self_iff (edges : List (List ℕ)) {k : ℕ} (hk : k < edges.length)
    (i : Fin edges.flatten.length)
    (hge : edgeStart edges k ≤ (saPerm edges.flatten i).val)
    (hlt : (saPerm edges.flatten i).val < edgeStart edges k + edges[k].length) (r : ℕ) :
    (psiOfEdges edges ^ r) i = i ↔ edges[k].length ∣ r := by
  rw [psiOfEdges_pow_apply]
  have hiff : (saPerm edges.flatten).symm ((edgeNextPerm edges ^ r) (saPerm edges.flatten i)) = i ↔
      ((edgeNextPerm edges ^ r) (saPerm edges.flatten i)).val = (saPerm edges.flatten i).val := by
    constructor
    · intro h; simpa using congrArg (fun x => (saPerm edges.flatten x).val) h
    · intro h; apply (saPerm edges.flatten).injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h
  rw [hiff, edgeNextPerm_pow_of_block edges hk _ hge hlt r]
  set off := (saPerm edges.flatten i).val - edgeStart edges k
  set L := edges[k].length
  have hoff : off < L := by omega
  constructor
  · intro heq
    have hmod : (off + r) % L = off := by omega
    have hdiv := Nat.div_add_mod (off + r) L
    rw [hmod] at hdiv
    exact ⟨(off + r) / L, by omega⟩
  · rintro ⟨m, rfl⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoff]
    omega

/-- **Unique cycle representative (`Ψ[i] ≤ i`)** (`arXiv:2506.05023`, Section "Decompression" &
Figure 2): for an `IsOrderedEdgeList`, an SA-position `i` satisfies `Ψ[i] ≤ i` iff `SA[i]` is the
last (highest-node) position of its edge block `k` (with strict `<` iff `edges[k].length ≥ 2` and
equality iff `edges[k].length = 1`). -/
theorem psiOfEdges_le_self_iff_last_in_block {edges : List (List ℕ)} (hE : IsOrderedEdgeList edges)
    {k : ℕ} (hk : k < edges.length) (i : Fin edges.flatten.length)
    (hge : edgeStart edges k ≤ (saPerm edges.flatten i).val)
    (hlt : (saPerm edges.flatten i).val < edgeStart edges k + edges[k].length) :
    psiOfEdges edges i ≤ i ↔
      (saPerm edges.flatten i).val + 1 = edgeStart edges k + edges[k].length := by
  have hsa := isSuffixArray_suffixArray edges.flatten
  have hlt_iff : ∀ a b : Fin edges.flatten.length,
      a < b ↔ edges.flatten.drop (saPerm edges.flatten a).val <
        edges.flatten.drop (saPerm edges.flatten b).val := fun a b =>
    hsa.lt_iff_drop_lt (r := a.val) (r' := b.val)
      (by rw [hsa.length_eq]; exact a.isLt) (by rw [hsa.length_eq]; exact b.isLt)
  set p := (saPerm edges.flatten i).val
  have hp : p < edges.flatten.length := (saPerm edges.flatten i).isLt
  have hnext : (saPerm edges.flatten (psiOfEdges edges i)).val =
      if p + 1 < edgeStart edges k + edges[k].length then p + 1 else edgeStart edges k := by
    rw [saPerm_psiOfEdges_val]
    simpa [p] using nextTInBlocks_eq_of_block 0 edges hk (by simpa using hge) (by simpa using hlt)
  by_cases hsame : p + 1 < edgeStart edges k + edges[k].length
  · have hp1 : p + 1 < edges.flatten.length :=
      lt_of_lt_of_le hsame (by
        rw [← edgeStart_succ edges hk, ← edgeStart_length edges]
        exact edgeStart_mono edges (by omega) le_rfl)
    have hlt_sym : edges.flatten[p]'hp < edges.flatten[p + 1]'hp1 :=
      (getElem_lt_succ_iff_same_block hE hk hge hlt hp1).mpr hsame
    have hgt : i < psiOfEdges edges i := by
      rw [hlt_iff, hnext]
      simp only [hsame, ↓reduceIte]
      change edges.flatten.drop p < edges.flatten.drop (p + 1)
      rw [List.drop_eq_getElem_cons hp, List.drop_eq_getElem_cons hp1]
      exact List.Lex.rel hlt_sym
    exact ⟨fun hle => absurd hgt (not_lt_of_ge hle), fun heq => by omega⟩
  · have hlast : p + 1 = edgeStart edges k + edges[k].length := by omega
    refine ⟨fun _ => hlast, fun _ => ?_⟩
    rcases eq_or_lt_of_le hge with hloop | hgt_start
    · -- Rank-1 loop: `p = edgeStart edges k`, so `Ψ[i] = i`!
      have heq : psiOfEdges edges i = i := by
        apply (saPerm edges.flatten).injective
        apply Fin.ext
        rw [hnext]
        simp only [hsame, ↓reduceIte]
        exact hloop
      exact le_of_eq heq
    · -- Rank ≥ 2: `T[edgeStart edges k] < T[p]`, so `Ψ[i] < i`!
      have hst_lt : edgeStart edges k < edges.flatten.length :=
        edgeStart_lt_flatten (fun e he => (hE.1 e he).1) hk
      have hst_val : edges.flatten[edgeStart edges k]'hst_lt =
          edges[k][0]'(List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem hk)).1) := by
        obtain ⟨k', hk', ha, hb, hv⟩ := exists_edge_block edges hst_lt
        have hpos : 0 < edges[k].length := List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem hk)).1
        have hkk := edge_block_unique hk hk' le_rfl (by omega) ha hb
        subst hkk; simpa using hv
      have hp_val : edges.flatten[p]'hp = edges[k][p - edgeStart edges k]'(by omega) := by
        obtain ⟨k', hk', ha, hb, hv⟩ := exists_edge_block edges hp
        have hkk := edge_block_unique hk hk' hge hlt ha hb
        subst hkk; exact hv
      have hstrict : edges[k][0]'(List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem hk)).1) <
          edges[k][p - edgeStart edges k]'(by omega) :=
        List.pairwise_iff_getElem.mp (hE.1 _ (List.getElem_mem hk)).2
          0 (p - edgeStart edges k)
          (List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem hk)).1) (by omega) (by omega)
      have hlt_psi : psiOfEdges edges i < i := by
        rw [hlt_iff, hnext]
        simp only [hsame, ↓reduceIte]
        change edges.flatten.drop (edgeStart edges k) < edges.flatten.drop p
        rw [List.drop_eq_getElem_cons hst_lt, List.drop_eq_getElem_cons hp, hst_val, hp_val]
        exact List.Lex.rel hstrict
      exact hlt_psi.le

/-- Extract the edge belonging to SA-position `i` by traversing its `Ψ`-orbit and decoding each
SA-position via `rank_D(j, 1) - 1` (`arXiv:2506.05023`, Section "Decompression"). -/
@[expose] def extractEdgeLoop {n : ℕ} (D : List Bool) (ψ : Equiv.Perm (Fin n)) (start : Fin n) :
    ℕ → Fin n → List ℕ → List ℕ
  | 0, _, acc => acc
  | fuel + 1, cur, acc =>
    let v := rankT D cur.val true - 1
    let nxt := ψ cur
    if nxt = start then (v :: acc).reverse
    else extractEdgeLoop D ψ start fuel nxt (v :: acc)

/-- Decompress the single hyperedge containing SA-position `i` as a `Finset ℕ`
(`arXiv:2506.05023`, Section "Decompression"). -/
@[expose] def extractEdge {n : ℕ} (D : List Bool) (ψ : Equiv.Perm (Fin n)) (i : Fin n) : Finset ℕ :=
  (extractEdgeLoop D ψ i n i []).toFinset

/-- Decompress the entire hyperedge multiset of `G` by scanning all SA-positions `i` with
`Ψ[i] ≤ i` and extracting each cycle (`arXiv:2506.05023`, Section "Decompression", repaired
from `<` to `≤` for rank-1 loops as in Figure 2). -/
@[expose] def decompressEdges (G : MultiHypergraph ℕ E) : Multiset (Finset ℕ) :=
  let T := constructT G
  let D := bitvectorD T
  let ψ := psi G
  ((Finset.univ.filter fun i : Fin T.length => ψ i ≤ i).val).map (extractEdge D ψ)

/-- Literal strict-`<` decompression variant from `arXiv:2506.05023` (Section "Decompression",
p. 5), used in `Witnesses.lean` to prove that scanning only `Ψ[i] < i` drops rank-1 loops. -/
@[expose] def decompressEdgesStrictLt (G : MultiHypergraph ℕ E) : Multiset (Finset ℕ) :=
  let T := constructT G
  let D := bitvectorD T
  let ψ := psi G
  ((Finset.univ.filter fun i : Fin T.length => ψ i < i).val).map (extractEdge D ψ)

/-- Cardinality of `decompressEdgesStrictLt G` equals the number of SA-positions `i` with
`Ψ[i] < i`. -/
theorem decompressEdgesStrictLt_card (G : MultiHypergraph ℕ E) :
    (decompressEdgesStrictLt G).card =
      (Finset.univ.filter fun i : Fin (constructT G).length => psi G i < i).card := by
  rw [decompressEdgesStrictLt, Multiset.card_map]
  rfl

private theorem extractEdgeLoop_orbit {n : ℕ} (D : List Bool) (ψ : Equiv.Perm (Fin n))
    (start : Fin n) {L : ℕ}
    (hper : ∀ r, (ψ ^ r) start = start ↔ L ∣ r) :
    ∀ (steps : ℕ) (fuel : ℕ) (acc : List ℕ),
      steps < L → L - steps ≤ fuel →
      extractEdgeLoop D ψ start fuel ((ψ ^ steps) start) acc =
        acc.reverse ++
          (List.range (L - steps)).map (fun r =>
            rankT D (((ψ ^ (steps + r)) start).val) true - 1) := by
  intro steps fuel
  induction fuel generalizing steps with
  | zero => intro _ _ hle; omega
  | succ fuel ih =>
    intro acc hlt hle
    have hstep_eq : ψ ((ψ ^ steps) start) = (ψ ^ (steps + 1)) start := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    simp only [extractEdgeLoop, hstep_eq]
    by_cases hlast : steps + 1 = L
    · have heq : (ψ ^ (steps + 1)) start = start := (hper _).mpr (by rw [hlast])
      simp only [heq, ↓reduceIte, show L - steps = 1 by omega, List.range_one, List.map_singleton,
        add_zero, List.reverse_cons]
    · have hlt1 : steps + 1 < L := by omega
      have hne : (ψ ^ (steps + 1)) start ≠ start := by
        intro h
        have hdvd := (hper _).mp h
        have hge := Nat.le_of_dvd (by omega) hdvd
        omega
      simp only [hne, ↓reduceIte]
      rw [ih (steps + 1) ((rankT D ((ψ ^ steps) start).val true - 1) :: acc) hlt1 (by omega)]
      have hrange : L - steps = (L - (steps + 1)) + 1 := by omega
      rw [hrange, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, Function.comp_def,
        add_zero]
      congr 2
      apply List.map_congr_left
      intro r _
      have hr_eq : steps + 1 + r = steps + (r + 1) := by omega
      rw [hr_eq]

/-- Extracting the edge at any SA-position `i` belonging to edge block `k` recovers the exact
vertex set `(sortedEdges G)[k].toFinset`. -/
theorem extractEdge_eq_block {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G)
    {k : ℕ} (hk : k < (sortedEdges G).length) (i : Fin (constructT G).length)
    (hge : edgeStart (sortedEdges G) k ≤ (saPerm (constructT G) i).val)
    (hlt : (saPerm (constructT G) i).val <
      edgeStart (sortedEdges G) k + (sortedEdges G)[k].length) :
    extractEdge (bitvectorD (constructT G)) (psi G) i = (sortedEdges G)[k].toFinset := by
  have hE := sortedEdges_isOrderedEdgeList hG.nonempty_inc
  have hLpos : 0 < (sortedEdges G)[k].length :=
    List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem hk)).1
  have hTlen : (constructT G).length = (sortedEdges G).flatten.length := rfl
  have hLle : (sortedEdges G)[k].length ≤ (constructT G).length := by
    have h1 := edgeStart_mono (sortedEdges G) (k₁ := k + 1) (k₂ := (sortedEdges G).length)
      (by omega) le_rfl
    rw [edgeStart_succ (sortedEdges G) hk, edgeStart_length (sortedEdges G)] at h1
    omega
  have hper := psiOfEdges_pow_eq_self_iff (sortedEdges G) hk i hge hlt
  have hloop := extractEdgeLoop_orbit (bitvectorD (constructT G)) (psi G) i hper
    0 (constructT G).length [] hLpos (by omega)
  simp only [pow_zero, Equiv.Perm.one_apply, Nat.sub_zero, List.reverse_nil, List.nil_append,
    Nat.zero_add] at hloop
  rw [extractEdge, hloop]
  ext v
  simp only [List.mem_toFinset, List.mem_map, List.mem_range]
  have hoff : (saPerm (constructT G) i).val - edgeStart (sortedEdges G) k <
      (sortedEdges G)[k].length := by omega
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [rankD_sub_one_eq_text_sa hG]
    have hpos : (saPerm (constructT G) ((psi G ^ r) i)).val =
        edgeStart (sortedEdges G) k +
          ((saPerm (constructT G) i).val - edgeStart (sortedEdges G) k + r) %
            (sortedEdges G)[k].length := by
      have hpow := psiOfEdges_pow_apply (sortedEdges G) r i
      have h1 : (saPerm (sortedEdges G).flatten ((psiOfEdges (sortedEdges G) ^ r) i)).val =
          ((edgeNextPerm (sortedEdges G) ^ r) (saPerm (sortedEdges G).flatten i)).val := by
        rw [hpow, Equiv.apply_symm_apply]
      exact h1.trans (edgeNextPerm_pow_of_block (sortedEdges G) hk _ hge hlt r)
    have hmod :
        ((saPerm (constructT G) i).val - edgeStart (sortedEdges G) k + r) %
          (sortedEdges G)[k].length < (sortedEdges G)[k].length := Nat.mod_lt _ hLpos
    obtain ⟨k', hk', ha, hb, hv⟩ := exists_edge_block (sortedEdges G)
      (saPerm (constructT G) ((psi G ^ r) i)).isLt
    have hkk := edge_block_unique hk hk' (by omega) (by omega) ha hb
    subst hkk
    change (sortedEdges G).flatten[(saPerm (constructT G) ((psi G ^ r) i)).val]'_ ∈ _
    rw [hv]
    exact List.getElem_mem _
  · intro hv
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hv
    let off := (saPerm (constructT G) i).val - edgeStart (sortedEdges G) k
    let r := (m + (sortedEdges G)[k].length - off) % (sortedEdges G)[k].length
    refine ⟨r, Nat.mod_lt _ hLpos, ?_⟩
    rw [rankD_sub_one_eq_text_sa hG]
    have hpos : (saPerm (constructT G) ((psi G ^ r) i)).val = edgeStart (sortedEdges G) k + m := by
      have hpow := psiOfEdges_pow_apply (sortedEdges G) r i
      have h1 : (saPerm (sortedEdges G).flatten ((psiOfEdges (sortedEdges G) ^ r) i)).val =
          ((edgeNextPerm (sortedEdges G) ^ r) (saPerm (sortedEdges G).flatten i)).val := by
        rw [hpow, Equiv.apply_symm_apply]
      have h2 : (saPerm (constructT G) ((psi G ^ r) i)).val =
          edgeStart (sortedEdges G) k + (off + r) % (sortedEdges G)[k].length :=
        h1.trans (edgeNextPerm_pow_of_block (sortedEdges G) hk _ hge hlt r)
      have h3 : (off + r) % (sortedEdges G)[k].length = m := by
        dsimp only [r]
        rw [Nat.add_mod_mod,
          show off + (m + (sortedEdges G)[k].length - off) = m + (sortedEdges G)[k].length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hm]
      rw [h2, h3]
    obtain ⟨k', hk', ha, hb, hv_blk⟩ := exists_edge_block (sortedEdges G)
      (saPerm (constructT G) ((psi G ^ r) i)).isLt
    have hkk := edge_block_unique hk hk' (by omega) (by omega) ha hb
    subst hkk
    change (sortedEdges G).flatten[(saPerm (constructT G) ((psi G ^ r) i)).val]'_ = _
    rw [hv_blk]
    congr 1
    omega

/-- **Exact HyperCSA Decompression Theorem** (`arXiv:2506.05023`, Section "Decompression"):
for any valid hypergraph `G`, scanning all SA-positions `i` with `Ψ[i] ≤ i` and decoding each
`Ψ`-cycle via `rank_D(·, 1) - 1` reconstructs the exact hyperedge multiset `E_G`. -/
theorem decompressEdges_eq_edges {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) :
    decompressEdges G = G.edges.val.map G.inc := by
  have hE := sortedEdges_isOrderedEdgeList hG.nonempty_inc
  have hTlen : (constructT G).length = (sortedEdges G).flatten.length := rfl
  let lastSA : Fin (sortedEdges G).length → Fin (constructT G).length := fun k =>
    have hpos : 0 < (sortedEdges G)[k.val].length :=
      List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem k.isLt)).1
    have hlt : edgeStart (sortedEdges G) k.val + (sortedEdges G)[k.val].length - 1 <
        (constructT G).length := by
      have h1 := edgeStart_mono (sortedEdges G) (k₁ := k.val + 1) (k₂ := (sortedEdges G).length)
        (by omega) le_rfl
      rw [edgeStart_succ (sortedEdges G) k.isLt, edgeStart_length (sortedEdges G)] at h1
      omega
    (saPerm (constructT G)).symm
      ⟨edgeStart (sortedEdges G) k.val + (sortedEdges G)[k.val].length - 1, hlt⟩
  have hlastSA_val : ∀ k : Fin (sortedEdges G).length,
      (saPerm (constructT G) (lastSA k)).val =
        edgeStart (sortedEdges G) k.val + (sortedEdges G)[k.val].length - 1 := by
    intro k
    simp [lastSA]
  have hfilt_eq :
      (Finset.univ.filter fun i : Fin (constructT G).length => psi G i ≤ i) =
      Finset.univ.image lastSA := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    obtain ⟨k, hk, hge, hlt, _⟩ := exists_edge_block (sortedEdges G) (saPerm (constructT G) i).isLt
    have hiff := psiOfEdges_le_self_iff_last_in_block hE hk i hge hlt
    constructor
    · intro hle
      have hlast : (saPerm (constructT G) i).val + 1 =
          edgeStart (sortedEdges G) k + (sortedEdges G)[k].length := hiff.mp hle
      refine ⟨⟨k, hk⟩, ?_⟩
      apply (saPerm (constructT G)).injective
      apply Fin.ext
      rw [hlastSA_val]
      simp only
      omega
    · rintro ⟨k', rfl⟩
      have hpos : 0 < (sortedEdges G)[k'.val].length :=
        List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem k'.isLt)).1
      have hv : (saPerm (sortedEdges G).flatten (lastSA k')).val =
          edgeStart (sortedEdges G) k'.val + (sortedEdges G)[k'.val].length - 1 := hlastSA_val k'
      exact (psiOfEdges_le_self_iff_last_in_block hE k'.isLt (lastSA k')
        (by omega) (by omega)).mpr (by omega)
  have hlastSA_inj : Function.Injective lastSA := by
    intro k₁ k₂ heq
    have hv : (saPerm (constructT G) (lastSA k₁)).val = (saPerm (constructT G) (lastSA k₂)).val :=
      congrArg (fun x => (saPerm (constructT G) x).val) heq
    have hpos₁ : 0 < (sortedEdges G)[k₁.val].length :=
      List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem k₁.isLt)).1
    have hpos₂ : 0 < (sortedEdges G)[k₂.val].length :=
      List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem k₂.isLt)).1
    have hkk := edge_block_unique (p := (saPerm (constructT G) (lastSA k₁)).val) k₁.isLt k₂.isLt
      (by rw [hlastSA_val]; omega) (by rw [hlastSA_val]; omega)
      (by rw [hv, hlastSA_val]; omega) (by rw [hv, hlastSA_val]; omega)
    exact Fin.ext hkk
  change ((Finset.univ.filter fun i : Fin (constructT G).length => psi G i ≤ i).val).map
    (extractEdge (bitvectorD (constructT G)) (psi G)) = G.edges.val.map G.inc
  rw [hfilt_eq, Finset.image_val_of_injOn (fun a _ b _ h => hlastSA_inj h), Multiset.map_map]
  have hmap_eq :
      (Finset.univ.val.map (extractEdge (bitvectorD (constructT G)) (psi G) ∘ lastSA)) =
      ((sortedEdges G) : Multiset (List ℕ)).map List.toFinset := by
    have hlist :
        List.ofFn (fun k : Fin (sortedEdges G).length =>
          extractEdge (bitvectorD (constructT G)) (psi G) (lastSA k)) =
        (sortedEdges G).map List.toFinset := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.getElem_ofFn, List.getElem_map]
        have hk : k < (sortedEdges G).length := by simpa using hk2
        have hpos : 0 < (sortedEdges G)[k].length :=
          List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem hk)).1
        have hv : (saPerm (constructT G) (lastSA ⟨k, hk⟩)).val =
            edgeStart (sortedEdges G) k + (sortedEdges G)[k].length - 1 := hlastSA_val ⟨k, hk⟩
        exact extractEdge_eq_block hG hk (lastSA ⟨k, hk⟩) (by omega) (by omega)
    have hfin : (Finset.univ : Finset (Fin (sortedEdges G).length)).val =
        (List.finRange (sortedEdges G).length : Multiset _) := rfl
    rw [hfin, Multiset.map_coe]
    have hcoe : (List.finRange (sortedEdges G).length).map
        (extractEdge (bitvectorD (constructT G)) (psi G) ∘ lastSA) =
        List.ofFn (fun k : Fin (sortedEdges G).length =>
          extractEdge (bitvectorD (constructT G)) (psi G) (lastSA k)) := by
      apply List.ext_getElem <;> simp
    rw [hcoe, hlist, ← Multiset.map_coe]
  rw [hmap_eq, sortedEdges_coe, map_edgeListMultiset_toFinset]

end Decompression

section SampledDeltaDecoding

/-- **Exact decoding of `Ψ_Δ` in at most `t` steps** (`arXiv:2506.05023`, Section "Theoretical
Analysis of HyperCSA"): for any sampling period `t > 0`, summing the absolute sample at
`i - i % t` with the `i % t < t` subsequent differences recovers `Ψ[i]`. -/
theorem decodePsiDelta_psiDelta {n : ℕ} (ψ : Equiv.Perm (Fin n)) {t : ℕ} (ht : 0 < t)
    (i : Fin n) :
    decodePsiDelta (psiDelta ψ t) t i.val = ((ψ i).val : ℤ) := by
  rw [decodePsiDelta_of_pos _ ht]
  set base := i.val - i.val % t
  have hi_lt : i.val < n := i.isLt
  have hmod_le : i.val % t ≤ i.val := Nat.mod_le i.val t
  have hbase_mod : base % t = 0 := by
    have hdiv := Nat.div_add_mod i.val t
    have hbase_eq : base = t * (i.val / t) := by omega
    rw [hbase_eq, Nat.mul_mod_right]
  have hrem_lt : i.val % t < t := Nat.mod_lt _ ht
  have hfold : ∀ (m : ℕ) (hm : m ≤ i.val % t),
      (List.range (m + 1)).foldl
        (fun acc k => acc + (psiDelta ψ t).getD (base + k) 0) 0 =
        ((ψ ⟨base + m, by omega⟩).val : ℤ) := by
    intro m hm
    induction m with
    | zero =>
      simp only [List.range_one, List.foldl_cons, List.foldl_nil, zero_add, add_zero]
      have hlt : base < (psiDelta ψ t).length := by rw [psiDelta_length]; omega
      rw [getD_eq_getElem _ _ hlt, psiDelta_getElem_mod_zero ψ (by omega) hbase_mod]
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hlt : base + (m + 1) < (psiDelta ψ t).length := by rw [psiDelta_length]; omega
      rw [getD_eq_getElem _ _ hlt]
      have hne_mod : (base + (m + 1)) % t ≠ 0 := by
        rw [Nat.add_mod, hbase_mod, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [psiDelta_getElem_mod_ne_zero ψ (by omega) hne_mod]
      have hsub : (⟨base + (m + 1) - 1, by omega⟩ : Fin n) = ⟨base + m, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel (base + m) 1)
      rw [hsub]
      omega
  have hres := hfold (i.val % t) le_rfl
  have hbi : (⟨base + i.val % t, by omega⟩ : Fin n) = i := by
    apply Fin.ext; dsimp only [base]; omega
  simpa [hbi] using hres

end SampledDeltaDecoding

end Papers.arxiv_2506_05023

