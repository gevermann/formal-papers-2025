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

public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.WithBot

import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for HyperCSA (`arXiv:2506.05023`)

This module defines the hypergraph, string, suffix-array, compressed-suffix-array (CSA),
sentinel-padding, and HyperCSA permutation structures from Enno Adler, Stefan Böttcher, and
Rita Hartel, *"Compressing Hypergraphs using Suffix Sorting"* (`arXiv:2506.05023`), Sections
"Preliminaries" and "HyperCSA".

## Main definitions

- `Papers.arxiv_2506_05023.IsValidHypergraph`: standing well-formedness assumptions on a finite
  multi-hypergraph `G : MultiHypergraph ℕ E` (vertex set `{0, …, |V_G| - 1}`, nonempty hyperedges,
  and every vertex occurring in at least one hyperedge).
- `Papers.arxiv_2506_05023.totalRank`, `Papers.arxiv_2506_05023.maxRank`: total incidence count
  `M_G` and maximum hyperedge rank `R`.
- `Papers.arxiv_2506_05023.rankT`, `Papers.arxiv_2506_05023.selectT`: `rank` and `select`
  queries on strings and bitvectors.
- `Papers.arxiv_2506_05023.sortedEdge`, `Papers.arxiv_2506_05023.sortedEdges`,
  `Papers.arxiv_2506_05023.constructT`, `Papers.arxiv_2506_05023.reconstructEdges`:
  Algorithm 1 (`constructT`) under standard descending lexicographic edge order (matching the
  proof of Theorem 1), its edge-partition inverse, and the shorter-prefix-first variant
  `constructTShortPrefixFirst` matching the literal wording of Section "Construction".
- `Papers.arxiv_2506_05023.saPerm`, `Papers.arxiv_2506_05023.bitvectorD`,
  `Papers.arxiv_2506_05023.nodeInterval`, `Papers.arxiv_2506_05023.psiCSA`: suffix-array
  permutation `SA`, unary degree bitvector `D`, node SA-interval `S(v)`, and CSA cyclic
  permutation `Ψ_CSA`, built directly on `Cslib.Algorithms.Lean.SuffixArray.suffixArray`.
- `Papers.arxiv_2506_05023.adjustPsi`, `Papers.arxiv_2506_05023.paddedText`,
  `Papers.arxiv_2506_05023.adjustPsiPadded`, `Papers.arxiv_2506_05023.edgeNextPerm`,
  `Papers.arxiv_2506_05023.psi`, `Papers.arxiv_2506_05023.psiDelta`: Algorithm 2 (`adjustΨ`),
  the sentinel-padded construction from the proof of Theorem 2, the edge-cycle permutation `Ψ`,
  and the sampled difference representation `Ψ_Δ`.
-/

public section

namespace Papers.arxiv_2506_05023

open Cslib.Algorithms.Lean.SuffixArray

section HypergraphPreliminaries

variable {E : Type*}

/-- A finite multi-hypergraph `G` has nonempty hyperedges when every active hyperedge contains at
least one vertex. -/
@[expose] def HasNonemptyEdges (G : MultiHypergraph ℕ E) : Prop :=
  ∀ e ∈ G.edges, (G.inc e).Nonempty

/-- Standing assumptions of `arXiv:2506.05023` (Preliminaries): the vertex set is
`V_G = {0, 1, …, |V_G| - 1}`, the edge collection is nonempty, every hyperedge is nonempty, and
every vertex in `V_G` occurs in at least one hyperedge (`degree(v) > 0`). -/
structure IsValidHypergraph (G : MultiHypergraph ℕ E) : Prop where
  /-- Vertices are numbered `0, 1, …, |V_G| - 1`. -/
  verts_eq_range : G.verts = Finset.range G.verts.card
  /-- The hypergraph contains at least one hyperedge. -/
  edges_nonempty : G.edges.Nonempty
  /-- Every hyperedge is nonempty (`e ≠ ∅`). -/
  nonempty_inc : HasNonemptyEdges G
  /-- Every vertex in `V_G` occurs in at least one hyperedge. -/
  pos_degree : ∀ v ∈ G.verts, 0 < G.degree v

/-- The total incidence count `M_G = ∑ e ∈ E_G, |e|` of a multi-hypergraph `G`. -/
@[expose] def totalRank (G : MultiHypergraph ℕ E) : ℕ :=
  ∑ e ∈ G.edges, (G.inc e).card

/-- The maximum hyperedge rank `R = max_{e ∈ E_G} |e|` (or `0` if `E_G` is empty). -/
@[expose] def maxRank (G : MultiHypergraph ℕ E) : ℕ :=
  G.edges.sup (fun e => (G.inc e).card)

/-- Handshaking identity (`arXiv:2506.05023`, Preliminaries):
`M_G = ∑ e ∈ E_G, rank(e) = ∑ v ∈ V_G, degree(v)`. -/
theorem totalRank_eq_sum_degree (G : MultiHypergraph ℕ E) :
    totalRank G = ∑ v ∈ G.verts, G.degree v :=
  (G.sum_degree_eq_sum_card_inc).symm

/-- Total incidence count equals the number of vertex-edge flags of `G`. -/
theorem totalRank_eq_card_flags (G : MultiHypergraph ℕ E) :
    totalRank G = G.flags.card :=
  G.sum_card_inc_eq_card_flags

/-- Every hyperedge rank is bounded above by `maxRank G`. -/
theorem card_inc_le_maxRank {G : MultiHypergraph ℕ E} {e : E} (he : e ∈ G.edges) :
    (G.inc e).card ≤ maxRank G :=
  Finset.le_sup (f := fun e => (G.inc e).card) he

/-- A valid hypergraph has strictly positive vertex count `|V_G| > 0`. -/
theorem IsValidHypergraph.verts_card_pos {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) :
    0 < G.verts.card := by
  obtain ⟨e, he⟩ := hG.edges_nonempty
  obtain ⟨v, hv⟩ := hG.nonempty_inc e he
  exact Finset.card_pos.mpr ⟨v, G.inc_subset_verts he hv⟩

/-- A valid hypergraph has strictly positive total incidence count `M_G > 0`. -/
theorem IsValidHypergraph.totalRank_pos {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) :
    0 < totalRank G := by
  obtain ⟨e, he⟩ := hG.edges_nonempty
  have hpos : 0 < (G.inc e).card := Finset.card_pos.mpr (hG.nonempty_inc e he)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun e => (G.inc e).card) (fun _ _ => Nat.zero_le _) he)

/-- Membership in the vertex set of a valid hypergraph is equivalent to `v < |V_G|`. -/
theorem IsValidHypergraph.mem_verts_iff {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G)
    {v : ℕ} : v ∈ G.verts ↔ v < G.verts.card := by
  conv_lhs => rw [hG.verts_eq_range]
  exact Finset.mem_range

end HypergraphPreliminaries

section RankAndSelect

variable {α : Type*} [DecidableEq α]

/-- `rankT T x c` is the number of occurrences of `c` in `T[0 .. x]` (inclusive of position `x`). -/
@[expose] def rankT (T : List α) (x : ℕ) (c : α) : ℕ :=
  (T.take (x + 1)).count c

/-- `selectT T x c` is the least index `i < T.length` with `rankT T i c = x`, or `T.length` if no
such index exists. -/
@[expose] def selectT (T : List α) (x : ℕ) (c : α) : ℕ :=
  (List.range T.length).findIdx (fun i => decide (rankT T i c = x))

/-- `rankT` equals the number of positions `i ≤ x` in `T` holding `c`. -/
theorem rankT_eq_card_filter (T : List α) (x : ℕ) (c : α) :
    rankT T x c = (Finset.univ.filter fun i : Fin T.length => i.val ≤ x ∧ T[i] = c).card := by
  rw [rankT]
  induction T generalizing x with
  | nil => simp
  | cons a tl ih =>
    cases x with
    | zero =>
      simp only [Nat.zero_add, List.take_succ_cons, List.take_zero, List.count_cons,
        List.count_nil, Nat.zero_add, beq_iff_eq]
      have hset :
          (Finset.univ.filter fun i : Fin (a :: tl).length => i.val ≤ 0 ∧ (a :: tl)[i] = c) =
          if a = c then {(⟨0, Nat.zero_lt_succ _⟩ : Fin (a :: tl).length)} else ∅ := by
        ext ⟨i, hi⟩
        cases i with
        | zero => by_cases hac : a = c <;> simp [hac]
        | succ j => by_cases hac : a = c <;> simp [hac]
      rw [hset]
      by_cases hac : a = c <;> simp [hac]
    | succ x =>
      simp only [List.take_succ_cons, List.count_cons, beq_iff_eq, ih x]
      let emb : Fin tl.length ↪ Fin (a :: tl).length :=
        ⟨fun j => ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, fun _ _ h =>
          Fin.ext (Nat.succ.inj (congrArg Fin.val h))⟩
      have hsplit :
          (Finset.univ.filter fun i : Fin (a :: tl).length => i.val ≤ x + 1 ∧ (a :: tl)[i] = c) =
          (if a = c then {(⟨0, Nat.zero_lt_succ _⟩ : Fin (a :: tl).length)} else ∅) ∪
            (Finset.univ.filter fun j : Fin tl.length => j.val ≤ x ∧ tl[j] = c).map emb := by
        ext ⟨i, hi⟩
        cases i with
        | zero =>
          by_cases hac : a = c
          · simp [hac]
          · simp only [hac, ↓reduceIte, Finset.empty_union, Finset.mem_filter, Finset.mem_univ,
              Nat.zero_le, true_and, Finset.mem_map]
            refine ⟨fun h => (hac h).elim, fun ⟨k, _, hk⟩ => ?_⟩
            have h0 : k.val + 1 = 0 := congrArg Fin.val hk
            omega
        | succ j =>
          have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
          by_cases hac : a = c <;>
          · simp only [hac, ↓reduceIte, Finset.mem_union, Finset.mem_singleton,
              Finset.notMem_empty, Finset.mem_filter, Finset.mem_univ, true_and,
              Nat.succ_le_succ_iff, Finset.mem_map, Fin.ext_iff, Nat.succ_ne_zero, false_or]
            refine ⟨fun h => ⟨⟨j, hj⟩, h, rfl⟩, fun ⟨k, hk, hkj⟩ => ?_⟩
            have hval : k.val = j := Nat.succ.inj hkj
            simpa [hval] using hk
      have hdisj : Disjoint
          (if a = c then ({⟨0, Nat.zero_lt_succ _⟩} : Finset (Fin (a :: tl).length)) else ∅)
          ((Finset.univ.filter fun j : Fin tl.length => j.val ≤ x ∧ tl[j] = c).map emb) := by
        by_cases hac : a = c
        · simp only [hac, ↓reduceIte, Finset.disjoint_singleton_left, Finset.mem_map]
          rintro ⟨k, _, hk⟩
          have h0 : k.val + 1 = 0 := congrArg Fin.val hk
          omega
        · simp [hac]
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
      by_cases hac : a = c <;> simp [hac, Nat.add_comm]

/-- `rankT` is monotone in the position `x`. -/
theorem rankT_mono (T : List α) (c : α) {x y : ℕ} (hxy : x ≤ y) :
    rankT T x c ≤ rankT T y c := by
  rw [rankT_eq_card_filter, rankT_eq_card_filter]
  exact Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨le_trans hi.1 hxy, hi.2⟩

/-- Step formula for `rankT`: advancing from `x` to `x + 1` adds `1` iff `T[x + 1] = c`. -/
theorem rankT_succ (T : List α) (x : ℕ) (c : α) (hx : x + 1 < T.length) :
    rankT T (x + 1) c = rankT T x c + if T[x + 1] = c then 1 else 0 := by
  simp only [rankT, List.take_succ_eq_append_getElem hx, List.count_append, List.count_singleton,
    beq_iff_eq]

/-- Value of `rankT` at position `0` for a nonempty list. -/
theorem rankT_zero (T : List α) (c : α) (hT : 0 < T.length) :
    rankT T 0 c = if T[0] = c then 1 else 0 := by
  cases T with
  | nil => simp at hT
  | cons a tl =>
    simp only [rankT, Nat.zero_add, List.take_succ_cons, List.take_zero, List.count_cons,
      List.count_nil, Nat.zero_add, List.getElem_cons_zero, beq_iff_eq]

/-- For `x + 1 ≥ T.length`, `rankT T x c` equals the total count `T.count c`. -/
theorem rankT_of_ge (T : List α) (c : α) {x : ℕ} (hx : T.length ≤ x + 1) :
    rankT T x c = T.count c := by
  simp [rankT, List.take_of_length_le hx]

/-- `rankT T x c` is always at most `T.count c`. -/
theorem rankT_le_count (T : List α) (x : ℕ) (c : α) :
    rankT T x c ≤ T.count c := by
  calc rankT T x c ≤ rankT T (max x T.length) c := rankT_mono T c (Nat.le_max_left x T.length)
    _ = T.count c := rankT_of_ge T c (by omega)

/-- If `T[i] = c` for `i < T.length`, then `rankT T i c = rankT T (i - 1) c + 1` when `0 < i`. -/
theorem rankT_at_pos (T : List α) (c : α) {i : ℕ} (hi : i < T.length) (hi0 : 0 < i) :
    rankT T i c = rankT T (i - 1) c + if T[i] = c then 1 else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simpa using rankT_succ T k c hi

/-- Intermediate value property for `rankT`: every `k` with `1 ≤ k ≤ T.count c` is attained at
some position `i < T.length`. -/
theorem exists_rankT_eq (T : List α) (c : α) {k : ℕ} (hk1 : 1 ≤ k) (hkle : k ≤ T.count c) :
    ∃ i < T.length, rankT T i c = k := by
  have hTpos : 0 < T.length := by
    by_contra h
    have h0 : T = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    simp at hkle
    omega
  have hrec : ∀ m, m < T.length → k ≤ rankT T m c → ∃ i ≤ m, rankT T i c = k := by
    intro m
    induction m with
    | zero =>
      intro hm hle
      rw [rankT_zero T c hTpos] at hle
      refine ⟨0, le_rfl, ?_⟩
      rw [rankT_zero T c hTpos]
      split_ifs at hle ⊢ <;> omega
    | succ m ih =>
      intro hm hle
      by_cases hprev : k ≤ rankT T m c
      · obtain ⟨i, him, hi⟩ := ih (by omega) hprev
        exact ⟨i, by omega, hi⟩
      · have hstep := rankT_succ T m c hm
        refine ⟨m + 1, le_rfl, ?_⟩
        split_ifs at hstep <;> omega
  have hlast : k ≤ rankT T (T.length - 1) c := by
    rw [rankT_of_ge T c (by omega)]
    exact hkle
  obtain ⟨i, hi, heq⟩ := hrec (T.length - 1) (by omega) hlast
  exact ⟨i, by omega, heq⟩

/-- Specification of `selectT`: for `1 ≤ k ≤ T.count c`, `selectT T k c` is the unique least index
`i < T.length` with `rankT T i c = k`, and at that index `T[i] = c`. -/
theorem selectT_spec (T : List α) (c : α) {k : ℕ} (hk1 : 1 ≤ k) (hkle : k ≤ T.count c) :
    let i := selectT T k c
    ∃ hi : i < T.length,
      rankT T i c = k ∧ T[i] = c ∧ ∀ j < i, rankT T j c < k := by
  obtain ⟨i₀, hi₀, hr₀⟩ := exists_rankT_eq T c hk1 hkle
  have hex : ∃ x ∈ List.range T.length, decide (rankT T x c = k) = true :=
    ⟨i₀, List.mem_range.mpr hi₀, decide_eq_true hr₀⟩
  have hlt : selectT T k c < T.length := by
    simpa [selectT, List.length_range] using List.findIdx_lt_length.mpr hex
  have hsat : rankT T (selectT T k c) c = k := by
    have hlt' : (List.range T.length).findIdx (fun i => decide (rankT T i c = k)) <
        (List.range T.length).length := by
      simpa [selectT, List.length_range] using hlt
    have h := List.findIdx_getElem (xs := List.range T.length)
      (p := fun i => decide (rankT T i c = k)) (w := hlt')
    simpa [selectT, List.getElem_range] using h
  have hmin : ∀ j < selectT T k c, rankT T j c < k := by
    intro j hj
    have hnot := List.not_of_lt_findIdx (xs := List.range T.length)
      (p := fun i => decide (rankT T i c = k)) (i := j) (h := by simpa [selectT] using hj)
    simp only [List.getElem_range, decide_eq_false_iff_not] at hnot
    have hle : rankT T j c ≤ rankT T (selectT T k c) c := rankT_mono T c hj.le
    omega
  have hval : T[selectT T k c]'hlt = c := by
    rcases Nat.eq_zero_or_pos (selectT T k c) with h0 | hpos
    · have hrz := rankT_zero T c (by omega)
      have hsat0 : rankT T 0 c = k := by simpa [h0] using hsat
      rw [hsat0] at hrz
      split_ifs at hrz with hc
      · simpa [h0] using hc
      · omega
    · have hprev := hmin (selectT T k c - 1) (by omega)
      have hstep := rankT_at_pos T c hlt hpos
      rw [hsat] at hstep
      split_ifs at hstep with hc
      · exact hc
      · omega
  exact ⟨hlt, hsat, hval, hmin⟩

/-- Uniqueness characterization of `selectT`: `selectT T k c = i` iff `i < T.length`,
`rankT T i c = k`, and every earlier position has strictly smaller rank. -/
theorem selectT_eq_iff (T : List α) (c : α) {k i : ℕ} (hk1 : 1 ≤ k) (hkle : k ≤ T.count c) :
    selectT T k c = i ↔
      i < T.length ∧ rankT T i c = k ∧ ∀ j < i, rankT T j c < k := by
  obtain ⟨hlt, hsat, _, hmin⟩ := selectT_spec T c hk1 hkle
  constructor
  · rintro rfl
    exact ⟨hlt, hsat, hmin⟩
  · rintro ⟨_, hr, hltj⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact absurd hsat (ne_of_lt (hltj _ h1))
    · exact absurd hr (ne_of_lt (hmin _ h2))

/-- `selectT` is strictly monotone in `k` over `1 ≤ k₁ < k₂ ≤ T.count c`. -/
theorem selectT_strictMono (T : List α) (c : α) {k₁ k₂ : ℕ}
    (hk1 : 1 ≤ k₁) (hk12 : k₁ < k₂) (hk2 : k₂ ≤ T.count c) :
    selectT T k₁ c < selectT T k₂ c := by
  obtain ⟨_, hr1, _, _⟩ := selectT_spec T c hk1 (le_trans hk12.le hk2)
  obtain ⟨_, hr2, _, hmin2⟩ := selectT_spec T c (by omega) hk2
  by_contra hge
  push Not at hge
  have hmono := rankT_mono T c hge
  omega

/-- Counting occurrences of `c` in `T.take (x + 1)` via positions `i ≤ x`. -/
theorem count_take_succ_eq_card_filter (T : List α) (x : ℕ) (c : α) :
    (T.take (x + 1)).count c =
      (Finset.univ.filter fun i : Fin T.length => i.val ≤ x ∧ T[i] = c).card :=
  rankT_eq_card_filter T x c

end RankAndSelect

section EdgeSortingAndText

variable {E : Type*}

/-- Sort the vertices of a hyperedge `e : Finset ℕ` in ascending order. -/
@[expose] def sortedEdge (e : Finset ℕ) : List ℕ :=
  e.sort (· ≤ ·)

/-- Multiset of ascending-sorted hyperedges of `G`. -/
@[expose] def edgeListMultiset (G : MultiHypergraph ℕ E) : Multiset (List ℕ) :=
  G.edges.val.map (fun e => sortedEdge (G.inc e))

/-- Standard descending lexicographic relation on `List ℕ` (where a longer extension precedes a
proper prefix, matching the proof of Theorem 1 in `arXiv:2506.05023`). -/
@[expose] def descLex (a b : List ℕ) : Prop := b ≤ a

instance instDecidableRelDescLex : DecidableRel descLex :=
  fun a b => inferInstanceAs (Decidable (b ≤ a))

instance instIsTransDescLex : IsTrans (List ℕ) descLex where
  trans _ _ _ hab hbc := le_trans hbc hab

instance instAntisymmDescLex : Std.Antisymm descLex where
  antisymm _ _ hab hba := le_antisymm hba hab

instance instTotalDescLex : Std.Total descLex where
  total a b := le_total b a

/-- The sorted list of hyperedges of `G` under standard descending lexicographic order (`descLex`),
as used in the proof of Theorem 1 (`arXiv:2506.05023`). -/
@[expose] def sortedEdges (G : MultiHypergraph ℕ E) : List (List ℕ) :=
  (edgeListMultiset G).sort descLex

/-- Algorithm 1 (`constructT`, `arXiv:2506.05023`): concatenate the sorted hyperedges of `G` into
the text string `T` of length `M_G`. -/
@[expose] def constructT (G : MultiHypergraph ℕ E) : List ℕ :=
  (sortedEdges G).flatten

/-- Alternative descending edge comparator placing a shorter prefix before a longer extension
(literal wording of Section "Construction", `arXiv:2506.05023`, p. 4). Used to formalize the
counterexample showing that shorter-prefix-first violates Theorem 1. -/
@[expose] def descLexShortFirst (a b : List ℕ) : Prop :=
  a.map OrderDual.toDual ≤ b.map OrderDual.toDual

instance instDecidableRelDescLexShortFirst : DecidableRel descLexShortFirst :=
  fun a b => inferInstanceAs (Decidable (a.map OrderDual.toDual ≤ b.map OrderDual.toDual))

instance instIsTransDescLexShortFirst : IsTrans (List ℕ) descLexShortFirst where
  trans _ _ _ hab hbc := le_trans hab hbc

instance instAntisymmDescLexShortFirst : Std.Antisymm descLexShortFirst where
  antisymm a b hab hba := by
    have heq := le_antisymm hab hba
    exact List.map_injective_iff.mpr OrderDual.toDual.injective heq

instance instTotalDescLexShortFirst : Std.Total descLexShortFirst where
  total a b := le_total (a.map OrderDual.toDual) (b.map OrderDual.toDual)

/-- Edge list sorted under `descLexShortFirst` (shorter prefix first). -/
@[expose] def sortedEdgesShortPrefixFirst (G : MultiHypergraph ℕ E) : List (List ℕ) :=
  (edgeListMultiset G).sort descLexShortFirst

/-- Text string `T` constructed using shorter-prefix-first edge order (`descLexShortFirst`). -/
@[expose] def constructTShortPrefixFirst (G : MultiHypergraph ℕ E) : List ℕ :=
  (sortedEdgesShortPrefixFirst G).flatten

/-- Auxiliary helper splitting a nonempty ascending run from the front of a list of natural
numbers, cutting after every position `i` where `T[i] ≥ T[i + 1]`. -/
@[expose] def reconstructEdgesAux (prev : ℕ) (acc : List ℕ) : List ℕ → List (List ℕ)
  | [] => [acc.reverse]
  | x :: xs =>
    if prev < x then
      reconstructEdgesAux x (x :: acc) xs
    else
      acc.reverse :: reconstructEdgesAux x [x] xs

/-- Reconstruct the ordered list of hyperedges from `T` by partitioning `T` after every position
`i` with `T[i] ≥ T[i + 1]` (`arXiv:2506.05023`, Section "Construction"). -/
@[expose] def reconstructEdges : List ℕ → List (List ℕ)
  | [] => []
  | x :: xs => reconstructEdgesAux x [x] xs

/-- Membership in `sortedEdge e` is equivalent to membership in `e`. -/
theorem mem_sortedEdge {e : Finset ℕ} {v : ℕ} : v ∈ sortedEdge e ↔ v ∈ e :=
  Finset.mem_sort (· ≤ ·)

/-- Length of `sortedEdge e` equals `e.card`. -/
theorem length_sortedEdge (e : Finset ℕ) : (sortedEdge e).length = e.card :=
  Finset.length_sort (· ≤ ·)

/-- Converting `sortedEdge e` back to a `Finset` recovers `e`. -/
theorem toFinset_sortedEdge (e : Finset ℕ) : (sortedEdge e).toFinset = e := by
  ext v; simp [mem_sortedEdge]

/-- Underlying multiset of `sortedEdge e` is `e.val`. -/
theorem sortedEdge_coe (e : Finset ℕ) : (sortedEdge e : Multiset ℕ) = e.val :=
  Finset.sort_eq e (· ≤ ·)

/-- Summing a function over `sortedEdge e` equals summing over `e`. -/
theorem sum_map_sortedEdge {M : Type*} [AddCommMonoid M] (e : Finset ℕ) (f : ℕ → M) :
    ((sortedEdge e).map f).sum = ∑ v ∈ e, f v := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, sortedEdge_coe]; rfl

/-- `sortedEdge` of a singleton `{v}` is `[v]`. -/
theorem sortedEdge_singleton (v : ℕ) : sortedEdge {v} = [v] := by
  simp [sortedEdge]

/-- Membership characterization for `edgeListMultiset G`. -/
theorem mem_edgeListMultiset {G : MultiHypergraph ℕ E} {l : List ℕ} :
    l ∈ edgeListMultiset G ↔ ∃ e ∈ G.edges, sortedEdge (G.inc e) = l :=
  Multiset.mem_map

/-- Mapping `List.toFinset` over `edgeListMultiset G` recovers the hyperedge multiset of `G`. -/
theorem map_edgeListMultiset_toFinset (G : MultiHypergraph ℕ E) :
    (edgeListMultiset G).map List.toFinset = G.edges.val.map G.inc := by
  rw [edgeListMultiset, Multiset.map_map]
  congr 1
  funext e
  exact toFinset_sortedEdge (G.inc e)

/-- Counting occurrences of `l` in `edgeListMultiset G`. -/
theorem count_edgeListMultiset (G : MultiHypergraph ℕ E) (l : List ℕ) :
    (edgeListMultiset G).count l = (G.edges.val.filter fun e => l = sortedEdge (G.inc e)).card := by
  classical
  rw [edgeListMultiset, Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  rfl

/-- Total length of all lists in `edgeListMultiset G` equals `totalRank G`. -/
theorem sum_length_edgeListMultiset (G : MultiHypergraph ℕ E) :
    ((edgeListMultiset G).map List.length).sum = totalRank G := by
  rw [edgeListMultiset, totalRank, Multiset.map_map]
  change (G.edges.val.map fun e => (sortedEdge (G.inc e)).length).sum =
    (G.edges.val.map fun e => (G.inc e).card).sum
  congr 1
  apply Multiset.map_congr rfl
  intro e _
  exact length_sortedEdge (G.inc e)

/-- Total occurrences of `v` across `edgeListMultiset G` equals `G.degree v`. -/
theorem sum_count_edgeListMultiset (G : MultiHypergraph ℕ E) (v : ℕ) :
    ((edgeListMultiset G).map (fun e => e.count v)).sum = G.degree v := by
  classical
  rw [edgeListMultiset, Multiset.map_map]
  have hterm : ∀ e : E, (sortedEdge (G.inc e)).count v = if v ∈ G.inc e then 1 else 0 := by
    intro e
    have hnd : (sortedEdge (G.inc e)).Nodup := Finset.sort_nodup (G.inc e) (· ≤ ·)
    by_cases hv : v ∈ G.inc e
    · have hmem : v ∈ sortedEdge (G.inc e) := mem_sortedEdge.mpr hv
      simp only [hv, ↓reduceIte]
      exact List.count_eq_one_of_mem hnd hmem
    · have hnot : v ∉ sortedEdge (G.inc e) := fun h => hv (mem_sortedEdge.mp h)
      simp only [hv, ↓reduceIte]
      exact List.count_eq_zero.mpr hnot
  have hmap : (G.edges.val.map (List.count v ∘ fun e => sortedEdge (G.inc e))) =
      G.edges.val.map (fun e => if v ∈ G.inc e then 1 else 0) :=
    Multiset.map_congr rfl fun e _ => hterm e
  rw [hmap]
  change ∑ e ∈ G.edges, (if v ∈ G.inc e then 1 else 0) = G.degree v
  rw [Finset.sum_boole, Nat.cast_id, MultiHypergraph.degree_def]
  congr 1
  ext e
  simp [MultiHypergraph.mem_incEdges_iff]

/-- Computing `edgeListMultiset G` from an explicit enumeration of `G.edges.val`. -/
theorem edgeListMultiset_eq_of_edges_val {G : MultiHypergraph ℕ E} {l : List E}
    (h : G.edges.val = l) :
    edgeListMultiset G = ((l.map fun e => sortedEdge (G.inc e)) : List (List ℕ)) := by
  rw [edgeListMultiset, h, Multiset.map_coe]

/-- Explicit value of `constructT G` given `sortedEdges G = l`. -/
theorem constructT_eq_of_sortedEdges {G : MultiHypergraph ℕ E} {l : List (List ℕ)}
    (h : sortedEdges G = l) :
    constructT G = l.flatten := by
  rw [constructT, h]

/-- Length of `constructT G` equals `(sortedEdges G).flatten.length`. -/
theorem constructT_length_eq_flatten (G : MultiHypergraph ℕ E) :
    (constructT G).length = (sortedEdges G).flatten.length := rfl

/-- Membership in `constructT G` in terms of `sortedEdges G`. -/
theorem mem_constructT_iff {G : MultiHypergraph ℕ E} {v : ℕ} :
    v ∈ constructT G ↔ ∃ e ∈ sortedEdges G, v ∈ e :=
  List.mem_flatten

/-- Symbol count in `constructT G` equals the sum of counts across `sortedEdges G`. -/
theorem count_constructT_eq_sum (G : MultiHypergraph ℕ E) (v : ℕ) :
    (constructT G).count v = ((sortedEdges G).map (fun e => e.count v)).sum := by
  rw [constructT, List.count_flatten]

/-- Explicit value of `constructTShortPrefixFirst G` given `sortedEdgesShortPrefixFirst G = l`. -/
theorem constructTShortPrefixFirst_eq_of_sortedEdges {G : MultiHypergraph ℕ E} {l : List (List ℕ)}
    (h : sortedEdgesShortPrefixFirst G = l) :
    constructTShortPrefixFirst G = l.flatten := by
  rw [constructTShortPrefixFirst, h]

/-- Reconstructing edges from an empty text produces an empty list. -/
theorem reconstructEdges_nil : reconstructEdges [] = [] := rfl

/-- Reconstructing edges from a nonempty text starts `reconstructEdgesAux` at the head symbol. -/
theorem reconstructEdges_cons (x : ℕ) (xs : List ℕ) :
    reconstructEdges (x :: xs) = reconstructEdgesAux x [x] xs := rfl

/-- Base case of `reconstructEdgesAux` at the end of the text. -/
theorem reconstructEdgesAux_nil (prev : ℕ) (acc : List ℕ) :
    reconstructEdgesAux prev acc [] = [acc.reverse] := rfl

/-- Stepping `reconstructEdgesAux` on a strictly increasing symbol extends the current edge. -/
theorem reconstructEdgesAux_cons_lt {prev x : ℕ} (h : prev < x) (acc xs : List ℕ) :
    reconstructEdgesAux prev acc (x :: xs) = reconstructEdgesAux x (x :: acc) xs := by
  simp [reconstructEdgesAux, h]

/-- Stepping `reconstructEdgesAux` on a non-increasing symbol closes the current edge. -/
theorem reconstructEdgesAux_cons_ge {prev x : ℕ} (h : ¬ prev < x) (acc xs : List ℕ) :
    reconstructEdgesAux prev acc (x :: xs) = acc.reverse :: reconstructEdgesAux x [x] xs := by
  simp [reconstructEdgesAux, h]

end EdgeSortingAndText

section SuffixArrayAndCSA

variable {α : Type*} [LinearOrder α]

/-- The suffix-array map `SA : Fin T.length → Fin T.length` extracted from
`Cslib.Algorithms.Lean.SuffixArray.suffixArray`. -/
@[expose] def saFn (T : List α) (i : Fin T.length) : Fin T.length :=
  have hsa := isSuffixArray_suffixArray T
  ⟨(suffixArray T)[i.val]'(by rw [hsa.length_eq]; exact i.isLt),
    hsa.getElem_lt (by rw [hsa.length_eq]; exact i.isLt)⟩

/-- The inverse suffix-array map `SA⁻¹ : Fin T.length → Fin T.length`. -/
@[expose] def saInvFn (T : List α) (p : Fin T.length) : Fin T.length :=
  have hsa := isSuffixArray_suffixArray T
  ⟨(suffixArray T).idxOf p.val, by
    have hlen := hsa.length_eq
    have hlt : (suffixArray T).idxOf p.val < (suffixArray T).length :=
      List.idxOf_lt_length_iff.mpr (hsa.mem_iff.mpr p.isLt)
    omega⟩

/-- `saFn` and `saInvFn` form a computable permutation `SA : Equiv.Perm (Fin T.length)`. -/
@[expose] def saPerm (T : List α) : Equiv.Perm (Fin T.length) where
  toFun := saFn T
  invFun := saInvFn T
  left_inv i := by
    have hsa := isSuffixArray_suffixArray T
    apply Fin.ext
    simpa [saFn, saInvFn] using
      List.Nodup.idxOf_getElem hsa.nodup i.val (by rw [hsa.length_eq]; exact i.isLt)
  right_inv p := by
    apply Fin.ext
    simp [saFn, saInvFn]

/-- Cyclic `+1 (mod n)` shift permutation on `Fin n`. -/
@[expose] def shiftPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun j := ⟨(j.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
  invFun j := ⟨(j.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
  left_inv j := by
    apply Fin.ext
    dsimp only
    have hj := j.isLt
    by_cases h : j.val + 1 < n
    · have h1 : (j.val + 1) % n = j.val + 1 := Nat.mod_eq_of_lt h
      rw [h1, show j.val + 1 + n - 1 = j.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have hlast : j.val + 1 = n := by omega
      rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv j := by
    apply Fin.ext
    dsimp only
    have hj := j.isLt
    by_cases h : j.val = 0
    · have h1 : (j.val + n - 1) % n = n - 1 := by
        rw [h, Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show n - 1 + 1 = n by omega, Nat.mod_self, h]
    · have h1 : (j.val + n - 1) % n = j.val - 1 := by
        rw [show j.val + n - 1 = (j.val - 1) + n by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj]

/-- The CSA cyclic permutation `Ψ_CSA[i] = SA⁻¹[(SA[i] + 1) mod |T|]` (`arXiv:2506.05023`,
Preliminaries). -/
@[expose] def psiCSA (T : List α) : Equiv.Perm (Fin T.length) :=
  (saPerm T).trans ((shiftPerm T.length).trans (saPerm T).symm)

/-- The CSA bitvector `D` of length `|T| + 1`: `D[i] = true` iff `i = 0` or
`T[SA[i - 1]] < T[SA[i]]` for `i < |T|`, plus the appended sentinel `D[|T|] = true`
(`arXiv:2506.05023`, Section "Construction"). -/
@[expose] def bitvectorD (T : List ℕ) : List Bool :=
  List.ofFn (fun i : Fin T.length =>
    if h : i.val = 0 then true
    else decide (T[(saPerm T ⟨i.val - 1, by omega⟩).val]'(saPerm T _).isLt <
      T[(saPerm T i).val]'(saPerm T i).isLt)) ++ [true]

/-- The half-open SA-interval `S(v) = [select_D(v + 1, 1), select_D(v + 2, 1))` associated with
node `v` (`arXiv:2506.05023`, Section "Construction"). -/
@[expose] def nodeInterval (T : List ℕ) (v : ℕ) : ℕ × ℕ :=
  (selectT (bitvectorD T) (v + 1) true, selectT (bitvectorD T) (v + 2) true)

/-- Value of `saPerm T i` as an entry of `suffixArray T`. -/
theorem saPerm_apply_val (T : List α) (i : Fin T.length) :
    (saPerm T i).val =
      (suffixArray T)[i.val]'(by rw [(isSuffixArray_suffixArray T).length_eq]; exact i.isLt) := rfl

/-- Value of `shiftPerm n j` is `(j + 1) % n`. -/
theorem shiftPerm_apply_val (n : ℕ) (j : Fin n) :
    (shiftPerm n j).val = (j.val + 1) % n := rfl

/-- Applying `saPerm T` after `psiCSA T` shifts by `+1 (mod |T|)`. -/
theorem saPerm_psiCSA (T : List α) (i : Fin T.length) :
    saPerm T (psiCSA T i) = shiftPerm T.length (saPerm T i) := by
  simp [psiCSA]

/-- T-position reached by `psiCSA T i`: `SA[Ψ_CSA[i]] = (SA[i] + 1) mod |T|`. -/
theorem saPerm_psiCSA_val (T : List α) (i : Fin T.length) :
    (saPerm T (psiCSA T i)).val = ((saPerm T i).val + 1) % T.length := by
  rw [saPerm_psiCSA, shiftPerm_apply_val]

/-- Conjugation formula for `psiCSA T i`. -/
theorem psiCSA_apply_eq (T : List α) (i : Fin T.length) :
    psiCSA T i = (saPerm T).symm (shiftPerm T.length (saPerm T i)) := rfl

/-- Length of `bitvectorD T` is `|T| + 1`. -/
@[simp] theorem bitvectorD_length (T : List ℕ) : (bitvectorD T).length = T.length + 1 := by
  simp [bitvectorD]

/-- Entry `k < |T|` of `bitvectorD T` is `true` iff `k = 0` or `T[SA[k - 1]] < T[SA[k]]`. -/
theorem bitvectorD_getElem_lt (T : List ℕ) (k : Fin T.length) :
    (bitvectorD T)[k.val]'(by rw [bitvectorD_length]; omega) =
      if _ : k.val = 0 then true
      else decide (T[(saPerm T ⟨k.val - 1, by omega⟩).val]'(saPerm T _).isLt <
        T[(saPerm T k).val]'(saPerm T k).isLt) := by
  simp [bitvectorD, List.getElem_append_left]

/-- Final sentinel entry `bitvectorD T [|T|]` is `true`. -/
theorem bitvectorD_last (T : List ℕ) :
    (bitvectorD T)[T.length]'(by rw [bitvectorD_length]; omega) = true := by
  simp [bitvectorD]

/-- Left endpoint of `nodeInterval T v` is `select_D(v + 1, 1)`. -/
theorem nodeInterval_fst (T : List ℕ) (v : ℕ) :
    (nodeInterval T v).1 = selectT (bitvectorD T) (v + 1) true := rfl

/-- Right endpoint of `nodeInterval T v` is `select_D(v + 2, 1)`. -/
theorem nodeInterval_snd (T : List ℕ) (v : ℕ) :
    (nodeInterval T v).2 = selectT (bitvectorD T) (v + 2) true := rfl

/-- Computing `nodeInterval T v` given an explicit value `bitvectorD T = D`. -/
theorem nodeInterval_eq_of_bitvectorD {T : List ℕ} {D : List Bool} (hD : bitvectorD T = D)
    (v : ℕ) :
    nodeInterval T v = (selectT D (v + 1) true, selectT D (v + 2) true) := by
  rw [nodeInterval, hD]

end SuffixArrayAndCSA

section EdgeCycleAndAdjustPsi

/-- Given a list of nonempty hyperedges `edges`, compute the starting T-position of each edge in
`edges.flatten`. -/
@[expose] def edgeStartsAux : ℕ → List (List ℕ) → List ℕ
  | _, [] => []
  | pos, e :: es => pos :: edgeStartsAux (pos + e.length) es

/-- Starting T-positions of the edges inside `edges.flatten`. -/
@[expose] def edgeStarts (edges : List (List ℕ)) : List ℕ :=
  edgeStartsAux 0 edges

/-- Within-edge successor function on T-positions (for a single edge occupying `[s, s + len)`):
advances `p ↦ p + 1` inside the edge and wraps `s + len - 1 ↦ s`. -/
@[expose] def nextTInBlocks (s : ℕ) : List (List ℕ) → ℕ → ℕ
  | [], p => p
  | e :: es, p =>
    if p < s + e.length then
      if p + 1 < s + e.length then p + 1 else s
    else
      nextTInBlocks (s + e.length) es p

/-- Within-edge predecessor function on T-positions (the inverse of `nextTInBlocks`):
moves `p ↦ p - 1` inside an edge and wraps `s ↦ s + len - 1`. -/
@[expose] def prevTInBlocks (s : ℕ) : List (List ℕ) → ℕ → ℕ
  | [], p => p
  | e :: es, p =>
    if p < s + e.length then
      if p = s then s + e.length - 1 else p - 1
    else
      prevTInBlocks (s + e.length) es p

/-- `nextTInBlocks` maps `[s, s + edges.flatten.length)` into itself. -/
theorem nextTInBlocks_lt (s : ℕ) (edges : List (List ℕ)) {p : ℕ}
    (hs : s ≤ p) (hp : p < s + edges.flatten.length) :
    s ≤ nextTInBlocks s edges p ∧ nextTInBlocks s edges p < s + edges.flatten.length := by
  induction edges generalizing s with
  | nil => simp at hp; omega
  | cons e es ih =>
    simp only [nextTInBlocks, List.flatten_cons, List.length_append] at hp ⊢
    by_cases h1 : p < s + e.length
    · simp only [h1, ↓reduceIte]
      split_ifs with h2
      · omega
      · exact ⟨le_rfl, by omega⟩
    · simp only [h1, ↓reduceIte]
      have ⟨hge, hlt⟩ := ih (s + e.length) (by omega) (by omega)
      exact ⟨by omega, by omega⟩

/-- `prevTInBlocks` maps `[s, s + edges.flatten.length)` into itself. -/
theorem prevTInBlocks_lt (s : ℕ) (edges : List (List ℕ)) {p : ℕ}
    (hs : s ≤ p) (hp : p < s + edges.flatten.length) :
    s ≤ prevTInBlocks s edges p ∧ prevTInBlocks s edges p < s + edges.flatten.length := by
  induction edges generalizing s with
  | nil => simp at hp; omega
  | cons e es ih =>
    simp only [prevTInBlocks, List.flatten_cons, List.length_append] at hp ⊢
    by_cases h1 : p < s + e.length
    · simp only [h1, ↓reduceIte]
      split_ifs with h2
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
    · simp only [h1, ↓reduceIte]
      have ⟨hge, hlt⟩ := ih (s + e.length) (by omega) (by omega)
      exact ⟨by omega, by omega⟩

/-- `prevTInBlocks` is a left inverse to `nextTInBlocks` on `[s, s + edges.flatten.length)`. -/
theorem prevTInBlocks_nextTInBlocks (s : ℕ) (edges : List (List ℕ)) {p : ℕ}
    (hs : s ≤ p) (hp : p < s + edges.flatten.length) :
    prevTInBlocks s edges (nextTInBlocks s edges p) = p := by
  induction edges generalizing s with
  | nil => simp at hp; omega
  | cons e es ih =>
    simp only [List.flatten_cons, List.length_append] at hp
    by_cases h1 : p < s + e.length
    · have hnext : nextTInBlocks s (e :: es) p = if p + 1 < s + e.length then p + 1 else s := by
        simp [nextTInBlocks, h1]
      rw [hnext]
      split_ifs with h2
      · have hlt : p + 1 < s + e.length := h2
        have hne : p + 1 ≠ s := by omega
        simp [prevTInBlocks, hlt, hne]
      · have hlt : s < s + e.length := by omega
        simp only [prevTInBlocks, hlt, ↓reduceIte]
        omega
    · have hnext : nextTInBlocks s (e :: es) p = nextTInBlocks (s + e.length) es p := by
        simp [nextTInBlocks, h1]
      have ⟨hge, _⟩ := nextTInBlocks_lt (s + e.length) es (p := p) (by omega) (by omega)
      rw [hnext]
      simp only [prevTInBlocks, show ¬ nextTInBlocks (s + e.length) es p < s + e.length by omega,
        ↓reduceIte]
      exact ih (s + e.length) (by omega) (by omega)

/-- `prevTInBlocks` is a right inverse to `nextTInBlocks` on `[s, s + edges.flatten.length)`. -/
theorem nextTInBlocks_prevTInBlocks (s : ℕ) (edges : List (List ℕ)) {p : ℕ}
    (hs : s ≤ p) (hp : p < s + edges.flatten.length) :
    nextTInBlocks s edges (prevTInBlocks s edges p) = p := by
  induction edges generalizing s with
  | nil => simp at hp; omega
  | cons e es ih =>
    simp only [List.flatten_cons, List.length_append] at hp
    by_cases h1 : p < s + e.length
    · have hprev : prevTInBlocks s (e :: es) p = if p = s then s + e.length - 1 else p - 1 := by
        simp [prevTInBlocks, h1]
      rw [hprev]
      split_ifs with h2
      · have hlt : s + e.length - 1 < s + e.length := by omega
        have hnot : ¬ s + e.length - 1 + 1 < s + e.length := by omega
        simp only [nextTInBlocks, hlt, hnot, ↓reduceIte]
        omega
      · have hlt : p - 1 < s + e.length := by omega
        have hlt2 : p - 1 + 1 < s + e.length := by omega
        simp only [nextTInBlocks, hlt, hlt2, ↓reduceIte]
        omega
    · have hprev : prevTInBlocks s (e :: es) p = prevTInBlocks (s + e.length) es p := by
        simp [prevTInBlocks, h1]
      have ⟨hge, _⟩ := prevTInBlocks_lt (s + e.length) es (p := p) (by omega) (by omega)
      rw [hprev]
      simp only [nextTInBlocks, show ¬ prevTInBlocks (s + e.length) es p < s + e.length by omega,
        ↓reduceIte]
      exact ih (s + e.length) (by omega) (by omega)

/-- The edge-cycle permutation on T-positions for a list of hyperedges `edges`: advances within
each edge and wraps the last position of each edge back to its first position. -/
@[expose] def edgeNextPerm (edges : List (List ℕ)) : Equiv.Perm (Fin edges.flatten.length) where
  toFun p := ⟨nextTInBlocks 0 edges p.val, by
    simpa using (nextTInBlocks_lt 0 edges (p := p.val) (Nat.zero_le _) (by simpa using p.isLt)).2⟩
  invFun p := ⟨prevTInBlocks 0 edges p.val, by
    simpa using (prevTInBlocks_lt 0 edges (p := p.val) (Nat.zero_le _) (by simpa using p.isLt)).2⟩
  left_inv p :=
    Fin.ext (prevTInBlocks_nextTInBlocks 0 edges (Nat.zero_le _) (by simpa using p.isLt))
  right_inv p :=
    Fin.ext (nextTInBlocks_prevTInBlocks 0 edges (Nat.zero_le _) (by simpa using p.isLt))

/-- The HyperCSA edge-cycle permutation `Ψ` on SA-positions induced by an ordered edge list
`edges` (`arXiv:2506.05023`, Section "Construction"). -/
@[expose] def psiOfEdges (edges : List (List ℕ)) : Equiv.Perm (Fin edges.flatten.length) :=
  (saPerm edges.flatten).trans ((edgeNextPerm edges).trans (saPerm edges.flatten).symm)

/-- The HyperCSA permutation `Ψ` of a multi-hypergraph `G` (`arXiv:2506.05023`, Section
"Construction"). -/
@[expose] def psi {E : Type*} (G : MultiHypergraph ℕ E) :
    Equiv.Perm (Fin (constructT G).length) :=
  psiOfEdges (sortedEdges G)

/-- Fuel-bounded imperative loop implementing Algorithm 2 (`adjustΨ`, `arXiv:2506.05023`, p. 5). -/
@[expose] def adjustPsiLoop : ℕ → List ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, ψ, _, _, _ => ψ
  | fuel + 1, ψ, cur, nxt, lastFirst =>
    if cur = 0 then ψ
    else
      let ψ' := if nxt < cur then ψ.set cur lastFirst else ψ
      let lastFirst' := if nxt < cur then nxt else lastFirst
      let cur' := nxt
      let nxt' := ψ'.getD nxt 0
      adjustPsiLoop fuel ψ' cur' nxt' lastFirst'

/-- Algorithm 2 (`adjustΨ`, `arXiv:2506.05023`, p. 5): traverse the cycle of `ψ` starting at
`ψ[0]`, redirecting every decreasing edge transition `nxt < cur` back to `last_first_node`. -/
@[expose] def adjustPsi (ψ : List ℕ) : List ℕ :=
  let cur := ψ.getD 0 0
  let nxt := ψ.getD cur 0
  adjustPsiLoop ψ.length ψ cur nxt 0

/-- Sentinel-extended alphabet `WithBot (WithTop ℕ)` adding a lowest sentinel `⊥` strictly below
all `ℕ` and a highest sentinel `⊤` strictly above all `ℕ` (`arXiv:2506.05023`, proof of
Theorem 2). -/
abbrev SentinelAlpha : Type := WithBot (WithTop ℕ)

/-- Embed a vertex label `v : ℕ` into `SentinelAlpha`. -/
@[expose] def embedVertex (v : ℕ) : SentinelAlpha := ((v : WithTop ℕ) : SentinelAlpha)

/-- Sentinel-padded text `T' = [⊤] ++ T ++ [⊥]` used by HyperCSA's CSA construction
(`arXiv:2506.05023`, proof of Theorem 2). -/
@[expose] def paddedText (T : List ℕ) : List SentinelAlpha :=
  ((⊤ : WithTop ℕ) : SentinelAlpha) :: T.map embedVertex ++ [⊥]

/-- Full Algorithm 2 pipeline with the sentinel padding described in the proof of Theorem 2:
compute `Ψ_CSA` on `paddedText T`, run `adjustPsi`, remove the sentinel 2-cycle `{0, |T| + 1}`,
and shift indices by `-1`. -/
@[expose] def adjustPsiPadded (T : List ℕ) : List ℕ :=
  let T' := paddedText T
  let ψ' := List.ofFn (fun i : Fin T'.length => (psiCSA T' i).val)
  let adj := adjustPsi ψ'
  ((adj.drop 1).take T.length).map (· - 1)

/-- Sampled difference encoding `Ψ_Δ` (`arXiv:2506.05023`, Section "Theoretical Analysis of
HyperCSA"): stores the absolute value `Ψ[i]` at every multiple of `t` (`i % t = 0`) and the signed
difference `Ψ[i] - Ψ[i - 1]` elsewhere. -/
@[expose] def psiDelta {n : ℕ} (ψ : Equiv.Perm (Fin n)) (t : ℕ) : List ℤ :=
  List.ofFn fun i : Fin n =>
    if i.val % t = 0 then ((ψ i).val : ℤ)
    else ((ψ i).val : ℤ) - ((ψ ⟨i.val - 1, by omega⟩).val : ℤ)

/-- Reconstruct `Ψ[i]` from the sampled difference array `Ψ_Δ` by summing at most `i % t < t`
differences starting from the preceding absolute sample at `i - i % t`. -/
@[expose] def decodePsiDelta (δ : List ℤ) (t i : ℕ) : ℤ :=
  if t = 0 then δ.getD i 0
  else
    let base := i - i % t
    (List.range (i % t + 1)).foldl (fun acc k => acc + δ.getD (base + k) 0) 0

/-- Stepping `nextTInBlocks` inside the first edge block. -/
theorem nextTInBlocks_cons_lt (s : ℕ) (e : List ℕ) (es : List (List ℕ)) {p : ℕ}
    (hp : p < s + e.length) :
    nextTInBlocks s (e :: es) p = if p + 1 < s + e.length then p + 1 else s := by
  simp [nextTInBlocks, hp]

/-- Stepping `nextTInBlocks` past the first edge block. -/
theorem nextTInBlocks_cons_ge (s : ℕ) (e : List ℕ) (es : List (List ℕ)) {p : ℕ}
    (hp : ¬ p < s + e.length) :
    nextTInBlocks s (e :: es) p = nextTInBlocks (s + e.length) es p := by
  simp [nextTInBlocks, hp]

/-- Value of `edgeNextPerm edges p` is `nextTInBlocks 0 edges p`. -/
theorem edgeNextPerm_apply_val (edges : List (List ℕ)) (p : Fin edges.flatten.length) :
    (edgeNextPerm edges p).val = nextTInBlocks 0 edges p.val := rfl

/-- Applying `saPerm` after `psiOfEdges` yields `edgeNextPerm`. -/
theorem saPerm_psiOfEdges (edges : List (List ℕ)) (i : Fin edges.flatten.length) :
    saPerm edges.flatten (psiOfEdges edges i) =
      edgeNextPerm edges (saPerm edges.flatten i) := by
  simp [psiOfEdges]

/-- T-position reached by `psiOfEdges edges i`. -/
theorem saPerm_psiOfEdges_val (edges : List (List ℕ)) (i : Fin edges.flatten.length) :
    (saPerm edges.flatten (psiOfEdges edges i)).val =
      nextTInBlocks 0 edges (saPerm edges.flatten i).val := by
  rw [saPerm_psiOfEdges, edgeNextPerm_apply_val]

/-- Conjugation formula for `psiOfEdges edges i`. -/
theorem psiOfEdges_apply_eq (edges : List (List ℕ)) (i : Fin edges.flatten.length) :
    psiOfEdges edges i =
      (saPerm edges.flatten).symm (edgeNextPerm edges (saPerm edges.flatten i)) := rfl

/-- Base step of `adjustPsiLoop` at `cur = 0`. -/
theorem adjustPsiLoop_succ_zero (fuel : ℕ) (ψ : List ℕ) (nxt lastFirst : ℕ) :
    adjustPsiLoop (fuel + 1) ψ 0 nxt lastFirst = ψ := by
  simp [adjustPsiLoop]

/-- Recursive step of `adjustPsiLoop` when `cur ≠ 0`. -/
theorem adjustPsiLoop_succ_ne_zero (fuel : ℕ) (ψ : List ℕ) {cur : ℕ} (hcur : cur ≠ 0)
    (nxt lastFirst : ℕ) :
    adjustPsiLoop (fuel + 1) ψ cur nxt lastFirst =
      let ψ' := if nxt < cur then ψ.set cur lastFirst else ψ
      let lastFirst' := if nxt < cur then nxt else lastFirst
      adjustPsiLoop fuel ψ' nxt (ψ'.getD nxt 0) lastFirst' := by
  simp [adjustPsiLoop, hcur]

/-- Explicit loop characterization of `adjustPsi`. -/
theorem adjustPsi_eq_loop (ψ : List ℕ) :
    adjustPsi ψ = adjustPsiLoop ψ.length ψ (ψ.getD 0 0) (ψ.getD (ψ.getD 0 0) 0) 0 := rfl

/-- Length of `paddedText T` is `|T| + 2`. -/
@[simp] theorem paddedText_length (T : List ℕ) : (paddedText T).length = T.length + 2 := by
  simp [paddedText]

/-- Element at index `0` of `paddedText T` is `((⊤ : WithTop ℕ) : SentinelAlpha)`. -/
theorem paddedText_zero (T : List ℕ) :
    (paddedText T)[0]'(by simp) = ((⊤ : WithTop ℕ) : SentinelAlpha) := by
  simp [paddedText]

/-- Element at index `T.length + 1` of `paddedText T` is `⊥`. -/
theorem paddedText_last (T : List ℕ) :
    (paddedText T)[T.length + 1]'(by simp) = ⊥ := by
  simp [paddedText]

/-- Element at index `p + 1` (`p < T.length`) of `paddedText T` is `embedVertex T[p]`. -/
theorem paddedText_succ (T : List ℕ) {p : ℕ} (hp : p < T.length) :
    (paddedText T)[p + 1]'(by simp; omega) = embedVertex (T[p]'hp) := by
  simp [paddedText, List.getElem_append_left (by simpa : p < (T.map embedVertex).length)]

/-- Suffix of `paddedText T` starting at `0`. -/
theorem drop_paddedText_zero (T : List ℕ) :
    (paddedText T).drop 0 =
      ((⊤ : WithTop ℕ) : SentinelAlpha) :: (T.map embedVertex ++ [⊥]) := by
  simp [paddedText]

/-- Suffix of `paddedText T` starting at `p + 1` (`p ≤ T.length`). -/
theorem drop_paddedText_succ (T : List ℕ) {p : ℕ} (hp : p ≤ T.length) :
    (paddedText T).drop (p + 1) = (T.drop p).map embedVertex ++ [⊥] := by
  simp [paddedText, List.drop_append_of_le_length (by simpa : p ≤ (T.map embedVertex).length),
    List.map_drop]

/-- Unfolding `adjustPsiPadded T` in terms of `adjustPsi` on the padded `Ψ_CSA` list. -/
theorem adjustPsiPadded_eq_map (T : List ℕ) :
    adjustPsiPadded T =
      (((adjustPsi (List.ofFn fun i : Fin (paddedText T).length =>
        (psiCSA (paddedText T) i).val)).drop 1).take T.length).map (· - 1) := rfl

/-- Length of `psiDelta ψ t` is `n`. -/
theorem psiDelta_length {n : ℕ} (ψ : Equiv.Perm (Fin n)) (t : ℕ) :
    (psiDelta ψ t).length = n := by
  simp [psiDelta]

/-- Entry of `psiDelta ψ t` at a sampled multiple `i % t = 0`. -/
theorem psiDelta_getElem_mod_zero {n : ℕ} (ψ : Equiv.Perm (Fin n)) {t i : ℕ}
    (hi : i < n) (hmod : i % t = 0) :
    (psiDelta ψ t)[i]'(by rw [psiDelta_length]; exact hi) = ((ψ ⟨i, hi⟩).val : ℤ) := by
  simp [psiDelta, hmod]

/-- Entry of `psiDelta ψ t` at a non-multiple `i % t ≠ 0` (`i > 0`). -/
theorem psiDelta_getElem_mod_ne_zero {n : ℕ} (ψ : Equiv.Perm (Fin n)) {t i : ℕ}
    (hi : i < n) (hmod : i % t ≠ 0) :
    (psiDelta ψ t)[i]'(by rw [psiDelta_length]; exact hi) =
      ((ψ ⟨i, hi⟩).val : ℤ) - ((ψ ⟨i - 1, by omega⟩).val : ℤ) := by
  simp [psiDelta, hmod]

/-- Fold formula for `decodePsiDelta δ t i` when `0 < t`. -/
theorem decodePsiDelta_of_pos (δ : List ℤ) {t : ℕ} (ht : 0 < t) (i : ℕ) :
    decodePsiDelta δ t i =
      (List.range (i % t + 1)).foldl (fun acc k => acc + δ.getD (i - i % t + k) 0) 0 := by
  have ht0 : t ≠ 0 := by omega
  simp [decodePsiDelta, ht0]

end EdgeCycleAndAdjustPsi

end Papers.arxiv_2506_05023
