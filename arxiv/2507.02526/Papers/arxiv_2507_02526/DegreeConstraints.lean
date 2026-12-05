module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New
   orientable sequences", arXiv:2507.02526, https://arxiv.org/abs/2507.02526, DOI:
   https://doi.org/10.1007/s00236-026-00528-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02526.SubgraphPredicates
public import Papers.arxiv_2507_02526.TupleCounting

/-!
# Preliminaries and In-Out-Degree Constraints on Sequence-Subgraphs

Arc enumeration and degree balance for sequence-subgraphs $B(S, n)$, together with the in-degree
and out-degree constraints on vertices of $B_k^*(n - 1)$ (`arXiv:2507.02526v1`, Chris J. Mitchell
and Peter R. Wild, *New orientable sequences*, Lean with standard axioms):

1. **Preliminaries on $B_k^*(n)$ and $B(S, n)$ (Section 2.1)**:
   exact arc counts of `asymDeBruijnDigraph`, degree balance of `edgeSubgraph`, and arc count
   `2 * m`, balance, and inclusion `sequenceSubgraph n S ≤ asymDeBruijnDigraph k (n - 1)`.
2. **In-out-degree constraints (Section 2.2)**:
   characterization of in- and out-degrees in `asymDeBruijnDigraph` via left- and
   right-semi-symmetry, classification of words that are both left- and right-semi-symmetric, degree
   imbalance at non-uniform semi-symmetric vertices, and existence of excluded arcs in
   $B_k^*(n - 1) \setminus B(S, n)$.

## Main declarations

- `arcCount_asymDeBruijnDigraph_eq_sub_pow_div`, `arcCount_asymDeBruijnDigraph`,
  `isBalanced_edgeSubgraph`, `arcCount_sequenceSubgraph`, `isBalanced_sequenceSubgraph`,
  `sequenceSubgraph_le_asymDeBruijnDigraph`, `sequenceSubgraph_basic_properties`
- `exists_snocWord_not_adj_of_lt_outDegree`, `exists_consWord_not_adj_of_lt_inDegree`,
  `inDegree_asymDeBruijnDigraph`, `outDegree_asymDeBruijnDigraph`,
  `vertex_degree_asymDeBruijnDigraph_of_three_le`
- `isUniformWord_or_isAlternatingWord_of_left_right_semiSymmetric`,
  `isUniformWord_of_even_of_left_right_semiSymmetric`,
  `inDegree_and_outDegree_of_even_of_isLeftSemiSymmetric`,
  `outDegree_and_inDegree_of_even_of_isRightSemiSymmetric`,
  `exists_excluded_snocWord_of_even_of_isLeftSemiSymmetric`,
  `exists_excluded_consWord_of_even_of_isRightSemiSymmetric`,
  `exists_excluded_snocWord_of_isLeftSemiSymmetric_of_not_isAlternatingWord`,
  `exists_excluded_consWord_of_isRightSemiSymmetric_of_not_isAlternatingWord`

## Source correspondence

Formalizes Sections 2.1–2.2 (`\label{subsection:preliminaries_for_bounds}` and
`\label{subsection:in-out-constraints}`, lines 180–355) of `arXiv:2507.02526`
(`Orientable_tuple_construction_250703_w_bbl.tex`, `arXiv:2507.02526v1`):
- Section 2.1:
  `arcCount_asymDeBruijnDigraph`, `isBalanced_edgeSubgraph`, `arcCount_sequenceSubgraph`,
  `isBalanced_sequenceSubgraph`, `sequenceSubgraph_le_asymDeBruijnDigraph`, and
  `sequenceSubgraph_basic_properties`.
- Section 2.2: degree formulas and excluded-edge
  corollaries.

## Formalization notes

Formalization notes on Section 2.2 of `arXiv:2507.02526v1`:
- In `\label{lemma:combining_left_right-semi-symmetric}`(ii),
  `\label{corollary:left-right-in-out}`(iii)–(iv), and
  `\label{corollary:excluded_tuples_by_unequal_degree}`(iii)–(iv), the conclusions hold for every
  $n \ge 4$ without restricting to odd $n$ (and on line 320, the second item of
  `\label{corollary:left-right-in-out}` is typeset as `\item[i)]` for `\item[ii)]`).
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2507_02526

/-! ### 1. Preliminaries on $B_k^*(n)$ and $B(S, n)$ (Section 2.1) -/

section Preliminaries

/-- For `[NeZero k]` and `1 ≤ n`, the asymmetric de Bruijn digraph `asymDeBruijnDigraph k n`
($B_k^*(n)$) contains `k ^ (n + 1) - k ^ ((n + 2) / 2)` directed arcs. -/
theorem arcCount_asymDeBruijnDigraph_eq_sub_pow_div {k n : ℕ} [NeZero k] (hn : 1 ≤ n) :
    (asymDeBruijnDigraph k n).arcCount = k ^ (n + 1) - k ^ ((n + 2) / 2) := by
  rw [asymDeBruijnDigraph_succ_eq_wordSubdigraph, arcCount_wordSubdigraph (by omega),
    card_isAsymmetricWord_eq_sub_pow_div]

/-- For `[NeZero k]` and `1 ≤ n`, the asymmetric de Bruijn digraph `asymDeBruijnDigraph k n`
($B_k^*(n)$) contains `k ^ (n + 1) - k ^ ⌈((n + 1 : ℕ) : ℚ) / 2⌉₊` directed arcs. -/
theorem arcCount_asymDeBruijnDigraph {k n : ℕ} [NeZero k] (hn : 1 ≤ n) :
    (asymDeBruijnDigraph k n).arcCount = k ^ (n + 1) - k ^ ⌈((n + 1 : ℕ) : ℚ) / 2⌉₊ := by
  rw [nat_ceil_div_two (n + 1), arcCount_asymDeBruijnDigraph_eq_sub_pow_div hn]

/-- For any `k`-ary `n`-window sequence `S` of period `m`, the edge-subgraph `edgeSubgraph n S`
($E_n(S)$) is balanced: every vertex has in-degree equal to out-degree, both equal to the number
of occurrences of that `(n - 1)`-tuple within a single period of `S`. -/
theorem isBalanced_edgeSubgraph {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (h : IsWindowSequence k n m S) : (edgeSubgraph n S).IsBalanced := by
  classical
  rw [Digraph.isBalanced_iff]
  intro v
  have hn2 := h.two_le_n
  have hm1 := h.one_le_m
  rw [edgeSubgraph_def, inDegree_wordSubdigraph hn2, outDegree_wordSubdigraph hn2]
  let J : Finset (Fin m) := univ.filter fun r : Fin m ↦ seqWindow (n - 1) S (r.1 : ℤ) = v
  have hin : #{s : ZMod k | ∃ i : ℤ, seqWindow n S i = consWord s v} = #J := by
    symm
    refine Finset.card_bij (fun r _ ↦ S ((r.1 : ℤ) - 1))
      (fun r hr ↦ by
        simp only [J, mem_filter, mem_univ, true_and] at hr ⊢
        refine ⟨(r.1 : ℤ) - 1, ?_⟩
        have hsuf : wordSuffix (seqWindow n S ((r.1 : ℤ) - 1)) = v := by
          simpa [wordSuffix_seqWindow] using hr
        have h0 : seqWindow n S ((r.1 : ℤ) - 1) ⟨0, by omega⟩ = S ((r.1 : ℤ) - 1) := by
          simp [seqWindow_apply]
        rw [← consWord_mk_zero_wordSuffix (by omega : 1 ≤ n) (seqWindow n S ((r.1 : ℤ) - 1)),
          h0, hsuf])
      (fun r₁ hr₁ r₂ hr₂ heq ↦ by
        simp only [J, mem_filter, mem_univ, true_and] at hr₁ hr₂
        have hw : seqWindow n S ((r₁.1 : ℤ) - 1) = seqWindow n S ((r₂.1 : ℤ) - 1) := by
          rw [← consWord_mk_zero_wordSuffix (by omega : 1 ≤ n) (seqWindow n S ((r₁.1 : ℤ) - 1)),
            ← consWord_mk_zero_wordSuffix (by omega : 1 ≤ n) (seqWindow n S ((r₂.1 : ℤ) - 1))]
          congr 1
          · simpa [seqWindow_apply] using heq
          · simp [wordSuffix_seqWindow, hr₁, hr₂]
        have hmod := (h.modEq_of_seqWindow_eq hw).add_right 1
        simp only [sub_add_cancel] at hmod
        rw [Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
          Int.emod_eq_of_lt (by omega) (by omega)] at hmod
        exact Fin.ext (Int.ofNat.inj hmod))
      (fun s hs ↦ by
        simp only [J, mem_filter, mem_univ, true_and] at hs ⊢
        obtain ⟨i, hi⟩ := hs
        have hs0 : S i = s := by
          simpa [seqWindow_apply, consWord_mk_zero (by omega : 0 < n)] using
            congrFun hi ⟨0, by omega⟩
        have hsuf : seqWindow (n - 1) S (i + 1) = v := by
          simpa [wordSuffix_seqWindow] using congrArg wordSuffix hi
        have hnonneg : 0 ≤ (i + 1) % (m : ℤ) := Int.emod_nonneg _ (by omega)
        have hlt : (i + 1) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
        let r : ℕ := ((i + 1) % (m : ℤ)).natAbs
        have hr_cast : (r : ℤ) = (i + 1) % (m : ℤ) := Int.natAbs_of_nonneg hnonneg
        have hmod : (r : ℤ) ≡ i + 1 [ZMOD (m : ℤ)] := by rw [hr_cast]; exact Int.mod_modEq _ _
        have hmod_pred : (r : ℤ) - 1 ≡ i [ZMOD (m : ℤ)] := by simpa using hmod.sub_right 1
        have hS_eq : S ((r : ℤ) - 1) = S i := by
          simpa [seqWindow_apply] using
            congrFun (seqWindow_eq_of_modEq h.periodic 1 hmod_pred) ⟨0, by omega⟩
        exact ⟨⟨r, by omega⟩, (seqWindow_eq_of_modEq h.periodic (n - 1) hmod).trans hsuf,
          hS_eq.trans hs0⟩)
  have hout : #{t : ZMod k | ∃ i : ℤ, seqWindow n S i = snocWord v t} = #J := by
    symm
    refine Finset.card_bij (fun r _ ↦ S ((r.1 : ℤ) + (n - 1 : ℕ)))
      (fun r hr ↦ by
        simp only [J, mem_filter, mem_univ, true_and] at hr ⊢
        refine ⟨r.1, ?_⟩
        have hpre : wordPrefix (seqWindow n S (r.1 : ℤ)) = v := hr
        have hlast : seqWindow n S (r.1 : ℤ) ⟨n - 1, by omega⟩ = S ((r.1 : ℤ) + (n - 1 : ℕ)) :=
          seqWindow_apply _ _ _ _
        rw [← snocWord_wordPrefix_last (by omega : 1 ≤ n) (seqWindow n S (r.1 : ℤ)), hpre, hlast])
      (fun r₁ hr₁ r₂ hr₂ heq ↦ by
        simp only [J, mem_filter, mem_univ, true_and] at hr₁ hr₂
        apply h.injective_seqWindow_fin; dsimp only
        have hp₁ : wordPrefix (seqWindow n S (r₁.1 : ℤ)) = v := hr₁
        have hp₂ : wordPrefix (seqWindow n S (r₂.1 : ℤ)) = v := hr₂
        have hl₁ : seqWindow n S (r₁.1 : ℤ) ⟨n - 1, by omega⟩ = S ((r₁.1 : ℤ) + (n - 1 : ℕ)) :=
          seqWindow_apply _ _ _ _
        have hl₂ : seqWindow n S (r₂.1 : ℤ) ⟨n - 1, by omega⟩ = S ((r₂.1 : ℤ) + (n - 1 : ℕ)) :=
          seqWindow_apply _ _ _ _
        rw [← snocWord_wordPrefix_last (by omega : 1 ≤ n) (seqWindow n S (r₁.1 : ℤ)),
          ← snocWord_wordPrefix_last (by omega : 1 ≤ n) (seqWindow n S (r₂.1 : ℤ)),
          hp₁, hp₂, hl₁, hl₂, heq])
      (fun t ht ↦ by
        simp only [J, mem_filter, mem_univ, true_and,
          exists_seqWindow_eq_iff_exists_lt_period hm1 h.periodic] at ht ⊢
        obtain ⟨r, hr_lt, hrt⟩ := ht
        have hpre : seqWindow (n - 1) S (r : ℤ) = v := by
          simpa [wordPrefix_seqWindow] using congrArg wordPrefix hrt
        have hlast : S ((r : ℤ) + (n - 1 : ℕ)) = t := by
          simpa [seqWindow_apply, snocWord_last (by omega : 1 ≤ n)] using
            congrFun hrt ⟨n - 1, by omega⟩
        exact ⟨⟨r, hr_lt⟩, hpre, hlast⟩)
  rw [hin, hout]

alias IsWindowSequence.isBalanced_edgeSubgraph := isBalanced_edgeSubgraph

/-- For any `k`-ary orientable sequence `S` of order `n` and period `m`, the sequence-subgraph
`sequenceSubgraph n S` ($B(S, n)$) contains `2 * m` directed arcs. -/
theorem arcCount_sequenceSubgraph {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (h : IsOrientableSequence k n m S) : (sequenceSubgraph n S).arcCount = 2 * m := by
  rw [sequenceSubgraph_eq_sup, Digraph.arcCount_sup_of_disjoint h.disjoint_edgeSubgraph_reverseSeq,
    h.isWindowSequence.arcCount_edgeSubgraph, h.reverseSeq.isWindowSequence.arcCount_edgeSubgraph,
    two_mul]

alias IsOrientableSequence.arcCount_sequenceSubgraph := arcCount_sequenceSubgraph

/-- For any `k`-ary orientable sequence `S` of order `n` and period `m`, every vertex of the
sequence-subgraph `sequenceSubgraph n S` ($B(S, n)$) has in-degree equal to its out-degree. -/
theorem isBalanced_sequenceSubgraph {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (h : IsOrientableSequence k n m S) : (sequenceSubgraph n S).IsBalanced := by
  rw [sequenceSubgraph_eq_sup]
  exact Digraph.IsBalanced.sup_of_disjoint h.disjoint_edgeSubgraph_reverseSeq
    h.isWindowSequence.isBalanced_edgeSubgraph
    h.reverseSeq.isWindowSequence.isBalanced_edgeSubgraph

alias IsOrientableSequence.isBalanced_sequenceSubgraph := isBalanced_sequenceSubgraph

/-- For any `k`-ary orientable sequence `S` of order `n` and period `m`, `sequenceSubgraph n S`
($B(S, n)$) is a spanning subdigraph of `asymDeBruijnDigraph k (n - 1)` ($B_k^*(n - 1)$). -/
theorem sequenceSubgraph_le_asymDeBruijnDigraph {k n m : ℕ} {S : ℤ → ZMod k}
    (h : IsOrientableSequence k n m S) :
    sequenceSubgraph n S ≤ asymDeBruijnDigraph k (n - 1) := by
  rw [sequenceSubgraph_def, asymDeBruijnDigraph_eq_wordSubdigraph h.isWindowSequence.two_le_n]
  refine wordSubdigraph_mono fun u hu ↦ ?_
  rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact h.isAsymmetricWord_seqWindow i
  · exact h.reverseSeq.isAsymmetricWord_seqWindow i

alias IsOrientableSequence.sequenceSubgraph_le_asymDeBruijnDigraph :=
  sequenceSubgraph_le_asymDeBruijnDigraph

/-- Combined basic properties of `sequenceSubgraph n S` ($B(S, n)$) for an orientable sequence `S`
of order `n` and period `m`: it has `2 * m` arcs, is balanced, and is a spanning subdigraph of
`asymDeBruijnDigraph k (n - 1)` ($B_k^*(n - 1)$). -/
theorem sequenceSubgraph_basic_properties {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (h : IsOrientableSequence k n m S) :
    (sequenceSubgraph n S).arcCount = 2 * m ∧
      (sequenceSubgraph n S).IsBalanced ∧
      sequenceSubgraph n S ≤ asymDeBruijnDigraph k (n - 1) :=
  ⟨arcCount_sequenceSubgraph h, isBalanced_sequenceSubgraph h,
    sequenceSubgraph_le_asymDeBruijnDigraph h⟩

alias IsOrientableSequence.sequenceSubgraph_basic_properties := sequenceSubgraph_basic_properties

end Preliminaries

/-! ### 2. In-Out-Degree Constraints on the Sequence-Subgraph (Section 2.2) -/

section InOutDegreeConstraints

/-- If `H ≤ asymDeBruijnDigraph k (n - 1)` has strictly smaller out-degree than
`asymDeBruijnDigraph k (n - 1)` at `a`, there is an excluded outgoing asymmetric `snocWord a x`. -/
theorem exists_snocWord_not_adj_of_lt_outDegree {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    {H : Digraph (Fin (n - 1) → ZMod k)} (hH : H ≤ asymDeBruijnDigraph k (n - 1))
    {a : Fin (n - 1) → ZMod k}
    (hlt : H.outDegree a < (asymDeBruijnDigraph k (n - 1)).outDegree a) :
    ∃ x : ZMod k,
      IsAsymmetricWord (snocWord a x) ∧
        (asymDeBruijnDigraph k (n - 1)).Adj a (wordSuffix (snocWord a x)) ∧
        ¬ H.Adj a (wordSuffix (snocWord a x)) := by
  classical
  have hasym_adj : ∀ x : ZMod k,
      (asymDeBruijnDigraph k (n - 1)).Adj a (wordSuffix (snocWord a x)) ↔
        IsAsymmetricWord (snocWord a x) := fun x ↦ by
    rw [asymDeBruijnDigraph_eq_wordSubdigraph hn]
    have h := @wordSubdigraph_adj_wordPrefix_wordSuffix_iff k n hn IsAsymmetricWord (snocWord a x)
    rwa [wordPrefix_snocWord] at h
  by_contra! hall
  have hH_eq := eq_wordSubdigraph_of_le_zmodDeBruijnDigraph hn
    (hH.trans (asymDeBruijnDigraph_le k (n - 1)))
  have houtH : H.outDegree a = #{x : ZMod k | H.Adj a (wordSuffix (snocWord a x))} := by
    conv_lhs => rw [hH_eq]
    rw [outDegree_wordSubdigraph hn]; simp only [wordPrefix_snocWord]
  have houtB : (asymDeBruijnDigraph k (n - 1)).outDegree a =
      #{x : ZMod k | IsAsymmetricWord (snocWord a x)} := by
    rw [asymDeBruijnDigraph_eq_wordSubdigraph hn, outDegree_wordSubdigraph hn]
  have hcard : (asymDeBruijnDigraph k (n - 1)).outDegree a ≤ H.outDegree a := by
    rw [houtB, houtH]
    exact card_le_card fun x hx ↦ mem_filter.mpr
      ⟨mem_univ _, hall x (mem_filter.mp hx).2 ((hasym_adj x).mpr (mem_filter.mp hx).2)⟩
  omega

/-- If `H ≤ asymDeBruijnDigraph k (n - 1)` has strictly smaller in-degree than
`asymDeBruijnDigraph k (n - 1)` at `a`, there is an excluded incoming asymmetric `consWord y a`. -/
theorem exists_consWord_not_adj_of_lt_inDegree {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    {H : Digraph (Fin (n - 1) → ZMod k)} (hH : H ≤ asymDeBruijnDigraph k (n - 1))
    {a : Fin (n - 1) → ZMod k}
    (hlt : H.inDegree a < (asymDeBruijnDigraph k (n - 1)).inDegree a) :
    ∃ y : ZMod k,
      IsAsymmetricWord (consWord y a) ∧
        (asymDeBruijnDigraph k (n - 1)).Adj (wordPrefix (consWord y a)) a ∧
        ¬ H.Adj (wordPrefix (consWord y a)) a := by
  classical
  have hasym_adj : ∀ y : ZMod k,
      (asymDeBruijnDigraph k (n - 1)).Adj (wordPrefix (consWord y a)) a ↔
        IsAsymmetricWord (consWord y a) := fun y ↦ by
    rw [asymDeBruijnDigraph_eq_wordSubdigraph hn]
    have h := @wordSubdigraph_adj_wordPrefix_wordSuffix_iff k n hn IsAsymmetricWord (consWord y a)
    rwa [wordSuffix_consWord] at h
  by_contra! hall
  have hH_eq := eq_wordSubdigraph_of_le_zmodDeBruijnDigraph hn
    (hH.trans (asymDeBruijnDigraph_le k (n - 1)))
  have hinH : H.inDegree a = #{y : ZMod k | H.Adj (wordPrefix (consWord y a)) a} := by
    conv_lhs => rw [hH_eq]
    rw [inDegree_wordSubdigraph hn]; simp only [wordSuffix_consWord]
  have hinB : (asymDeBruijnDigraph k (n - 1)).inDegree a =
      #{y : ZMod k | IsAsymmetricWord (consWord y a)} := by
    rw [asymDeBruijnDigraph_eq_wordSubdigraph hn, inDegree_wordSubdigraph hn]
  have hcard : (asymDeBruijnDigraph k (n - 1)).inDegree a ≤ H.inDegree a := by
    rw [hinB, hinH]
    exact card_le_card fun y hy ↦ mem_filter.mpr
      ⟨mem_univ _, hall y (mem_filter.mp hy).2 ((hasym_adj y).mpr (mem_filter.mp hy).2)⟩
  omega

/-- For `2 ≤ n`, prepending `s` to `a : Fin (n - 1) → α` produces a symmetric `n`-letter word if
and only if `a` is left-semi-symmetric and `s` equals the last letter of `a`. -/
theorem isSymmetricWord_consWord_iff {α : Type*} {n : ℕ} (hn : 2 ≤ n) (s : α)
    (a : Fin (n - 1) → α) :
    IsSymmetricWord (consWord s a) ↔ IsLeftSemiSymmetric a ∧ s = a ⟨n - 2, by omega⟩ := by
  rw [isSymmetricWord_iff_index, isLeftSemiSymmetric_iff_index]
  constructor
  · intro h
    have hs : s = a ⟨n - 2, by omega⟩ := by
      have h0 := h 0 (by omega)
      have hlast : (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨(n - 2) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [consWord_mk_zero (by omega), hlast, consWord_mk_succ] at h0
    refine ⟨fun i hi ↦ ?_, hs⟩
    have hi' := h (i + 1) (by omega)
    have hrhs : (⟨n - 1 - (i + 1), by omega⟩ : Fin n) = ⟨(n - 3 - i) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [consWord_mk_succ, hrhs, consWord_mk_succ] at hi'
    exact hi'.trans (congrArg a (Fin.ext (by dsimp; omega)))
  · rintro ⟨hl, rfl⟩ i hi
    rcases eq_or_ne i 0 with rfl | hi0
    · have hlast : (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨(n - 2) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [consWord_mk_zero (by omega), hlast, consWord_mk_succ]
    · by_cases hilt : i < n - 1
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hrhs : (⟨n - 1 - (j + 1), by omega⟩ : Fin n) = ⟨(n - 3 - j) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [consWord_mk_succ, hrhs, consWord_mk_succ]
        exact (hl j (by omega)).trans (congrArg a (Fin.ext (by dsimp; omega)))
      · obtain rfl : i = (n - 2) + 1 := by omega
        have hrhs : (⟨n - 1 - (n - 2 + 1), by omega⟩ : Fin n) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [consWord_mk_succ, hrhs, consWord_mk_zero (by omega)]

/-- For `2 ≤ n`, appending `t` to `a : Fin (n - 1) → α` produces a symmetric `n`-letter word if and
only if `a` is right-semi-symmetric and `t` equals the first letter of `a`. -/
theorem isSymmetricWord_snocWord_iff {α : Type*} {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → α)
    (t : α) :
    IsSymmetricWord (snocWord a t) ↔ IsRightSemiSymmetric a ∧ t = a ⟨0, by omega⟩ := by
  rw [← isSymmetricWord_reverseWord_iff, reverseWord_snocWord, isSymmetricWord_consWord_iff hn,
    isLeftSemiSymmetric_reverseWord_iff, reverseWord_apply_mk]
  have hidx : (⟨n - 1 - 1 - (n - 2), by omega⟩ : Fin (n - 1)) = ⟨0, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx]

/-- For `[NeZero k]` and `1 ≤ n`, a vertex `a` in `asymDeBruijnDigraph k n` ($B_k^*(n)$) has
in-degree `k - 1` if `a` is left-semi-symmetric and in-degree `k` otherwise. -/
theorem inDegree_asymDeBruijnDigraph {k n : ℕ} [NeZero k] (hn : 1 ≤ n) (a : Fin n → ZMod k) :
    (asymDeBruijnDigraph k n).inDegree a = if IsLeftSemiSymmetric a then k - 1 else k := by
  rw [asymDeBruijnDigraph_succ_eq_wordSubdigraph, inDegree_wordSubdigraph (by omega)]
  have hpred : ∀ s : ZMod k,
      IsAsymmetricWord (consWord (n := n + 1) s a) ↔
        ¬ (IsLeftSemiSymmetric a ∧ s = a ⟨n - 1, by omega⟩) := fun s ↦ by
    rw [isAsymmetricWord_iff, isSymmetricWord_consWord_iff (n := n + 1) (by omega)]; exact .rfl
  split_ifs with hl
  · have hfilt : (univ.filter fun s : ZMod k ↦ IsAsymmetricWord (consWord (n := n + 1) s a)) =
        univ.erase (a ⟨n - 1, by omega⟩) := by ext s; simp [hpred, hl]
    rw [hfilt, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  · have hfilt : (univ.filter fun s : ZMod k ↦ IsAsymmetricWord (consWord (n := n + 1) s a)) =
        univ := by ext s; simp [hpred, hl]
    rw [hfilt, card_univ, ZMod.card]

/-- For `[NeZero k]` and `1 ≤ n`, a vertex `a` in `asymDeBruijnDigraph k n` ($B_k^*(n)$) has
in-degree `k - 1` if and only if `a` is left-semi-symmetric. -/
theorem inDegree_asymDeBruijnDigraph_eq_sub_one_iff {k n : ℕ} [NeZero k] (hn : 1 ≤ n)
    {a : Fin n → ZMod k} :
    (asymDeBruijnDigraph k n).inDegree a = k - 1 ↔ IsLeftSemiSymmetric a := by
  have hk : 1 ≤ k := NeZero.pos k
  rw [inDegree_asymDeBruijnDigraph hn]
  split_ifs with hl <;> simp [hl]; omega

/-- For `[NeZero k]` and `1 ≤ n`, a vertex `a` in `asymDeBruijnDigraph k n` ($B_k^*(n)$) has
in-degree `k` if and only if `a` is not left-semi-symmetric. -/
theorem inDegree_asymDeBruijnDigraph_eq_iff {k n : ℕ} [NeZero k] (hn : 1 ≤ n)
    {a : Fin n → ZMod k} :
    (asymDeBruijnDigraph k n).inDegree a = k ↔ ¬ IsLeftSemiSymmetric a := by
  have hk : 1 ≤ k := NeZero.pos k
  rw [inDegree_asymDeBruijnDigraph hn]
  split_ifs with hl <;> simp [hl]; omega

/-- For `[NeZero k]` and `1 ≤ n`, a vertex `a` in `asymDeBruijnDigraph k n` ($B_k^*(n)$) has
out-degree `k - 1` if `a` is right-semi-symmetric and out-degree `k` otherwise. -/
theorem outDegree_asymDeBruijnDigraph {k n : ℕ} [NeZero k] (hn : 1 ≤ n) (a : Fin n → ZMod k) :
    (asymDeBruijnDigraph k n).outDegree a = if IsRightSemiSymmetric a then k - 1 else k := by
  rw [asymDeBruijnDigraph_succ_eq_wordSubdigraph, outDegree_wordSubdigraph (by omega)]
  have hpred : ∀ t : ZMod k,
      IsAsymmetricWord (snocWord (n := n + 1) a t) ↔
        ¬ (IsRightSemiSymmetric a ∧ t = a ⟨0, by omega⟩) := fun t ↦ by
    rw [isAsymmetricWord_iff, isSymmetricWord_snocWord_iff (n := n + 1) (by omega)]
  split_ifs with hr
  · have hfilt : (univ.filter fun t : ZMod k ↦ IsAsymmetricWord (snocWord (n := n + 1) a t)) =
        univ.erase (a ⟨0, by omega⟩) := by ext t; simp [hpred, hr]
    rw [hfilt, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  · have hfilt : (univ.filter fun t : ZMod k ↦ IsAsymmetricWord (snocWord (n := n + 1) a t)) =
        univ := by ext t; simp [hpred, hr]
    rw [hfilt, card_univ, ZMod.card]

/-- For `[NeZero k]` and `1 ≤ n`, a vertex `a` in `asymDeBruijnDigraph k n` ($B_k^*(n)$) has
out-degree `k - 1` if and only if `a` is right-semi-symmetric. -/
theorem outDegree_asymDeBruijnDigraph_eq_sub_one_iff {k n : ℕ} [NeZero k] (hn : 1 ≤ n)
    {a : Fin n → ZMod k} :
    (asymDeBruijnDigraph k n).outDegree a = k - 1 ↔ IsRightSemiSymmetric a := by
  have hk : 1 ≤ k := NeZero.pos k
  rw [outDegree_asymDeBruijnDigraph hn]
  split_ifs with hr <;> simp [hr]; omega

/-- For `[NeZero k]` and `1 ≤ n`, a vertex `a` in `asymDeBruijnDigraph k n` ($B_k^*(n)$) has
out-degree `k` if and only if `a` is not right-semi-symmetric. -/
theorem outDegree_asymDeBruijnDigraph_eq_iff {k n : ℕ} [NeZero k] (hn : 1 ≤ n)
    {a : Fin n → ZMod k} :
    (asymDeBruijnDigraph k n).outDegree a = k ↔ ¬ IsRightSemiSymmetric a := by
  have hk : 1 ≤ k := NeZero.pos k
  rw [outDegree_asymDeBruijnDigraph hn]
  split_ifs with hr <;> simp [hr]; omega

/-- Bundled degree characterization in `asymDeBruijnDigraph k n` ($B_k^*(n)$) for `3 ≤ n`:
in-degree is `k - 1` iff left-semi-symmetric (and `k` otherwise), while out-degree is `k - 1` iff
right-semi-symmetric (and `k` otherwise). -/
theorem vertex_degree_asymDeBruijnDigraph_of_three_le {k n : ℕ} [NeZero k] (hn : 3 ≤ n)
    (a : Fin n → ZMod k) :
    ((asymDeBruijnDigraph k n).inDegree a = k - 1 ↔ IsLeftSemiSymmetric a) ∧
      (¬ IsLeftSemiSymmetric a → (asymDeBruijnDigraph k n).inDegree a = k) ∧
      ((asymDeBruijnDigraph k n).outDegree a = k - 1 ↔ IsRightSemiSymmetric a) ∧
      (¬ IsRightSemiSymmetric a → (asymDeBruijnDigraph k n).outDegree a = k) := by
  have hn1 : 1 ≤ n := by omega
  exact ⟨inDegree_asymDeBruijnDigraph_eq_sub_one_iff hn1,
    (inDegree_asymDeBruijnDigraph_eq_iff hn1).mpr,
    outDegree_asymDeBruijnDigraph_eq_sub_one_iff hn1,
    (outDegree_asymDeBruijnDigraph_eq_iff hn1).mpr⟩

private lemma two_periodic_of_left_right_semiSymmetric {α : Type*} {n : ℕ} (hn : 4 ≤ n)
    {a : Fin (n - 1) → α} (hl : IsLeftSemiSymmetric a) (hr : IsRightSemiSymmetric a) :
    ∀ idx : Fin (n - 1),
      a idx = if Even idx.1 then a ⟨0, by omega⟩ else a ⟨1, by omega⟩ := by
  have hstep : ∀ (i : ℕ) (hi : i + 2 < n - 1), a ⟨i, by omega⟩ = a ⟨i + 2, hi⟩ := by
    intro i hi
    have h1 := isLeftSemiSymmetric_iff_index.mp hl i (by omega)
    have h2 := isRightSemiSymmetric_iff_index.mp hr (n - 3 - i) (by omega) (by omega)
    calc a ⟨i, by omega⟩
      _ = a ⟨n - 1 - 2 - i, by omega⟩ := h1
      _ = a ⟨n - 3 - i, by omega⟩ := congrArg a (Fin.ext (by dsimp; omega))
      _ = a ⟨(n - 1) - (n - 3 - i), by omega⟩ := h2
      _ = a ⟨i + 2, hi⟩ := congrArg a (Fin.ext (by dsimp; omega))
  intro ⟨idx, hidx⟩
  rcases Nat.even_or_odd' idx with ⟨q, rfl | rfl⟩
  · have hev : Even (2 * q) := ⟨q, by omega⟩
    simpa [hev] using word_apply_mul_add_eq hstep q 0 (by omega)
  · have hod : ¬ Even (2 * q + 1) := by rintro ⟨r, hr⟩; omega
    simpa [hod] using word_apply_mul_add_eq hstep q 1 hidx

/-- For `4 ≤ n`, any `(n - 1)`-letter word that is both left-semi-symmetric and
right-semi-symmetric is either uniform or alternating. -/
theorem isUniformWord_or_isAlternatingWord_of_left_right_semiSymmetric {α : Type*} {n : ℕ}
    (hn : 4 ≤ n) {a : Fin (n - 1) → α} (hl : IsLeftSemiSymmetric a)
    (hr : IsRightSemiSymmetric a) : IsUniformWord a ∨ IsAlternatingWord a := by
  by_cases hu : IsUniformWord a
  · exact .inl hu
  · exact .inr (isAlternatingWord_iff.mpr
      ⟨⟨a ⟨0, by omega⟩, a ⟨1, by omega⟩, two_periodic_of_left_right_semiSymmetric hn hl hr⟩, hu⟩)

/-- For `4 ≤ n` with `Even n`, any `(n - 1)`-letter word that is both left-semi-symmetric and
right-semi-symmetric is uniform. -/
theorem isUniformWord_of_even_of_left_right_semiSymmetric {α : Type*} {n : ℕ} (hn : 4 ≤ n)
    (heven : Even n) {a : Fin (n - 1) → α} (hl : IsLeftSemiSymmetric a)
    (hr : IsRightSemiSymmetric a) : IsUniformWord a := by
  have hper := two_periodic_of_left_right_semiSymmetric hn hl hr
  obtain ⟨q, rfl⟩ := heven
  have hmid : a ⟨q - 1, by omega⟩ = a ⟨q - 2, by omega⟩ :=
    (isLeftSemiSymmetric_iff_index.mp hl (q - 1) (by omega)).trans
      (congrArg a (Fin.ext (by dsimp; omega)))
  have hc : a ⟨0, by omega⟩ = a ⟨1, by omega⟩ := by
    rw [hper ⟨q - 1, by omega⟩, hper ⟨q - 2, by omega⟩] at hmid
    rcases Nat.even_or_odd' (q - 2) with ⟨s, hs | hs⟩
    · have he1 : Even (q - 2) := ⟨s, by omega⟩
      have he2 : ¬ Even (q - 1) := by
        rw [show q - 1 = (q - 2) + 1 by omega, hs]; rintro ⟨t, ht⟩; omega
      simpa [he1, he2] using hmid.symm
    · have he1 : ¬ Even (q - 2) := by rw [hs]; rintro ⟨t, ht⟩; omega
      have he2 : Even (q - 1) := ⟨s + 1, by omega⟩
      simpa [he1, he2] using hmid
  rw [isUniformWord_iff]; intro i j; rw [hper i, hper j, hc]; split_ifs <;> rfl

/-- For `[NeZero k]` and even `n ≥ 4`, every non-uniform left-semi-symmetric vertex `a` in
`asymDeBruijnDigraph k (n - 1)` has in-degree `k - 1` and out-degree `k`. -/
theorem inDegree_and_outDegree_of_even_of_isLeftSemiSymmetric {k n : ℕ} [NeZero k] (hn : 4 ≤ n)
    (heven : Even n) {a : Fin (n - 1) → ZMod k} (hnu : ¬ IsUniformWord a)
    (hl : IsLeftSemiSymmetric a) :
    (asymDeBruijnDigraph k (n - 1)).inDegree a = k - 1 ∧
      (asymDeBruijnDigraph k (n - 1)).outDegree a = k :=
  ⟨(inDegree_asymDeBruijnDigraph_eq_sub_one_iff (by omega)).mpr hl,
    (outDegree_asymDeBruijnDigraph_eq_iff (by omega)).mpr fun hr ↦
      hnu (isUniformWord_of_even_of_left_right_semiSymmetric hn heven hl hr)⟩

/-- For `[NeZero k]` and even `n ≥ 4`, every non-uniform right-semi-symmetric vertex `a` in
`asymDeBruijnDigraph k (n - 1)` has out-degree `k - 1` and in-degree `k`. -/
theorem outDegree_and_inDegree_of_even_of_isRightSemiSymmetric {k n : ℕ} [NeZero k] (hn : 4 ≤ n)
    (heven : Even n) {a : Fin (n - 1) → ZMod k} (hnu : ¬ IsUniformWord a)
    (hr : IsRightSemiSymmetric a) :
    (asymDeBruijnDigraph k (n - 1)).outDegree a = k - 1 ∧
      (asymDeBruijnDigraph k (n - 1)).inDegree a = k :=
  ⟨(outDegree_asymDeBruijnDigraph_eq_sub_one_iff (by omega)).mpr hr,
    (inDegree_asymDeBruijnDigraph_eq_iff (by omega)).mpr fun hl ↦
      hnu (isUniformWord_of_even_of_left_right_semiSymmetric hn heven hl hr)⟩

/-- For `[NeZero k]` and `4 ≤ n`, every non-uniform non-alternating left-semi-symmetric vertex `a`
in `asymDeBruijnDigraph k (n - 1)` has in-degree `k - 1` and out-degree `k`. -/
theorem inDegree_and_outDegree_of_isLeftSemiSymmetric_of_not_isAlternatingWord {k n : ℕ}
    [NeZero k] (hn : 4 ≤ n) {a : Fin (n - 1) → ZMod k} (hnu : ¬ IsUniformWord a)
    (hl : IsLeftSemiSymmetric a) (hna : ¬ IsAlternatingWord a) :
    (asymDeBruijnDigraph k (n - 1)).inDegree a = k - 1 ∧
      (asymDeBruijnDigraph k (n - 1)).outDegree a = k :=
  ⟨(inDegree_asymDeBruijnDigraph_eq_sub_one_iff (by omega)).mpr hl,
    (outDegree_asymDeBruijnDigraph_eq_iff (by omega)).mpr fun hr ↦
      (isUniformWord_or_isAlternatingWord_of_left_right_semiSymmetric hn hl hr).elim hnu hna⟩

/-- For `[NeZero k]` and `4 ≤ n`, every non-uniform non-alternating right-semi-symmetric vertex `a`
in `asymDeBruijnDigraph k (n - 1)` has out-degree `k - 1` and in-degree `k`. -/
theorem outDegree_and_inDegree_of_isRightSemiSymmetric_of_not_isAlternatingWord {k n : ℕ}
    [NeZero k] (hn : 4 ≤ n) {a : Fin (n - 1) → ZMod k} (hnu : ¬ IsUniformWord a)
    (hr : IsRightSemiSymmetric a) (hna : ¬ IsAlternatingWord a) :
    (asymDeBruijnDigraph k (n - 1)).outDegree a = k - 1 ∧
      (asymDeBruijnDigraph k (n - 1)).inDegree a = k :=
  ⟨(outDegree_asymDeBruijnDigraph_eq_sub_one_iff (by omega)).mpr hr,
    (inDegree_asymDeBruijnDigraph_eq_iff (by omega)).mpr fun hl ↦
      (isUniformWord_or_isAlternatingWord_of_left_right_semiSymmetric hn hl hr).elim hnu hna⟩

/-- For any orientable sequence `S` of even order `n ≥ 4`, every non-uniform left-semi-symmetric
`(n - 1)`-tuple `a` admits an outgoing asymmetric `n`-tuple `snocWord a x` in
`asymDeBruijnDigraph k (n - 1)` that does not occur in `sequenceSubgraph n S`. -/
theorem exists_excluded_snocWord_of_even_of_isLeftSemiSymmetric {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) (hn : 4 ≤ n) (heven : Even n)
    {a : Fin (n - 1) → ZMod k} (hnu : ¬ IsUniformWord a) (hl : IsLeftSemiSymmetric a) :
    ∃ x : ZMod k,
      IsAsymmetricWord (snocWord a x) ∧
        (asymDeBruijnDigraph k (n - 1)).Adj a (wordSuffix (snocWord a x)) ∧
        ¬ (sequenceSubgraph n S).Adj a (wordSuffix (snocWord a x)) := by
  have : NeZero k := hS.isWindowSequence.neZero_k; have hk := hS.isWindowSequence.two_le_k
  obtain ⟨hin, hout⟩ := inDegree_and_outDegree_of_even_of_isLeftSemiSymmetric hn heven hnu hl
  have hle := sequenceSubgraph_le_asymDeBruijnDigraph hS
  have hbal := hS.isBalanced_sequenceSubgraph.outDegree_eq_inDegree a
  have hmono := Digraph.inDegree_mono hle a
  exact exists_snocWord_not_adj_of_lt_outDegree (by omega) hle (by omega)

/-- For any orientable sequence `S` of even order `n ≥ 4`, every non-uniform right-semi-symmetric
`(n - 1)`-tuple `a` admits an incoming asymmetric `n`-tuple `consWord y a` in
`asymDeBruijnDigraph k (n - 1)` that does not occur in `sequenceSubgraph n S`. -/
theorem exists_excluded_consWord_of_even_of_isRightSemiSymmetric {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) (hn : 4 ≤ n) (heven : Even n)
    {a : Fin (n - 1) → ZMod k} (hnu : ¬ IsUniformWord a) (hr : IsRightSemiSymmetric a) :
    ∃ y : ZMod k,
      IsAsymmetricWord (consWord y a) ∧
        (asymDeBruijnDigraph k (n - 1)).Adj (wordPrefix (consWord y a)) a ∧
        ¬ (sequenceSubgraph n S).Adj (wordPrefix (consWord y a)) a := by
  have : NeZero k := hS.isWindowSequence.neZero_k; have hk := hS.isWindowSequence.two_le_k
  obtain ⟨hout, hin⟩ := outDegree_and_inDegree_of_even_of_isRightSemiSymmetric hn heven hnu hr
  have hle := sequenceSubgraph_le_asymDeBruijnDigraph hS
  have hbal := hS.isBalanced_sequenceSubgraph.inDegree_eq_outDegree a
  have hmono := Digraph.outDegree_mono hle a
  exact exists_consWord_not_adj_of_lt_inDegree (by omega) hle (by omega)

/-- For any orientable sequence `S` of order `n ≥ 4`, every non-uniform non-alternating
left-semi-symmetric `(n - 1)`-tuple `a` admits an outgoing asymmetric `n`-tuple `snocWord a x` in
`asymDeBruijnDigraph k (n - 1)` that does not occur in `sequenceSubgraph n S`. -/
theorem exists_excluded_snocWord_of_isLeftSemiSymmetric_of_not_isAlternatingWord {k n m : ℕ}
    {S : ℤ → ZMod k} (hS : IsOrientableSequence k n m S) (hn : 4 ≤ n)
    {a : Fin (n - 1) → ZMod k} (hnu : ¬ IsUniformWord a) (hl : IsLeftSemiSymmetric a)
    (hna : ¬ IsAlternatingWord a) :
    ∃ x : ZMod k,
      IsAsymmetricWord (snocWord a x) ∧
        (asymDeBruijnDigraph k (n - 1)).Adj a (wordSuffix (snocWord a x)) ∧
        ¬ (sequenceSubgraph n S).Adj a (wordSuffix (snocWord a x)) := by
  have : NeZero k := hS.isWindowSequence.neZero_k; have hk := hS.isWindowSequence.two_le_k
  obtain ⟨hin, hout⟩ :=
    inDegree_and_outDegree_of_isLeftSemiSymmetric_of_not_isAlternatingWord hn hnu hl hna
  have hle := sequenceSubgraph_le_asymDeBruijnDigraph hS
  have hbal := hS.isBalanced_sequenceSubgraph.outDegree_eq_inDegree a
  have hmono := Digraph.inDegree_mono hle a
  exact exists_snocWord_not_adj_of_lt_outDegree (by omega) hle (by omega)

/-- For any orientable sequence `S` of order `n ≥ 4`, every non-uniform non-alternating
right-semi-symmetric `(n - 1)`-tuple `a` admits an incoming asymmetric `n`-tuple `consWord y a` in
`asymDeBruijnDigraph k (n - 1)` that does not occur in `sequenceSubgraph n S`. -/
theorem exists_excluded_consWord_of_isRightSemiSymmetric_of_not_isAlternatingWord {k n m : ℕ}
    {S : ℤ → ZMod k} (hS : IsOrientableSequence k n m S) (hn : 4 ≤ n)
    {a : Fin (n - 1) → ZMod k} (hnu : ¬ IsUniformWord a) (hr : IsRightSemiSymmetric a)
    (hna : ¬ IsAlternatingWord a) :
    ∃ y : ZMod k,
      IsAsymmetricWord (consWord y a) ∧
        (asymDeBruijnDigraph k (n - 1)).Adj (wordPrefix (consWord y a)) a ∧
        ¬ (sequenceSubgraph n S).Adj (wordPrefix (consWord y a)) a := by
  have : NeZero k := hS.isWindowSequence.neZero_k; have hk := hS.isWindowSequence.two_le_k
  obtain ⟨hout, hin⟩ :=
    outDegree_and_inDegree_of_isRightSemiSymmetric_of_not_isAlternatingWord hn hnu hr hna
  have hle := sequenceSubgraph_le_asymDeBruijnDigraph hS
  have hbal := hS.isBalanced_sequenceSubgraph.inDegree_eq_outDegree a
  have hmono := Digraph.outDegree_mono hle a
  exact exists_consWord_not_adj_of_lt_inDegree (by omega) hle (by omega)

end InOutDegreeConstraints

end Papers.arxiv_2507_02526
