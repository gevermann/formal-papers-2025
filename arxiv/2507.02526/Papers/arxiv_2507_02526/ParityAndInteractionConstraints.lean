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

public import Papers.arxiv_2507_02526.DegreeConstraints

/-!
# Degree-Parity and Constraint-Interaction Lemmas on Sequence-Subgraphs

Parity exclusions at symmetric vertices of $B(S, n)$ and overlapping tuple templates for edges
connecting symmetric or semi-symmetric $(n - 1)$-tuples (`arXiv:2507.02526v1`, Chris J. Mitchell
and Peter R. Wild, *New orientable sequences*, Lean with standard axioms):

1. **Degree-parity constraints (Section 2.3)**:
   uniformity of symmetric words that are left- or right-semi-symmetric, even in- and out-degrees
   of symmetric vertices in `sequenceSubgraph n S`, odd degrees in `asymDeBruijnDigraph k (n - 1)`
   by parity of $k$, and resulting excluded outgoing/incoming arcs.
2. **Constraint interactions (Section 2.4)**:
   classification of $n$-tuples whose length-$(n - 1)$ prefix and suffix satisfy symmetry or
   semi-symmetry constraints into period-$2$, period-$3$, and period-$4$ templates with modular
   boundary identifications.
3. **Concrete non-vacuity witness over `ZMod 3`**:
   `sequenceSubgraph_ternaryModSeq_witness`.

## Main declarations

- `isUniformWord_of_isLeftSemiSymmetric_of_isSymmetricWord`,
  `isUniformWord_of_isRightSemiSymmetric_of_isSymmetricWord`
- `inDegree_edgeSubgraph_reverseSeq`, `outDegree_edgeSubgraph_reverseSeq`,
  `even_inDegree_and_outDegree_sequenceSubgraph_of_isSymmetricWord`
- `odd_inDegree_and_outDegree_asymDeBruijnDigraph_of_even_of_isUniformWord`,
  `odd_inDegree_and_outDegree_asymDeBruijnDigraph_of_odd_of_isSymmetricWord`
- `exists_excluded_snocWord_of_even_k_of_isUniformWord`,
  `exists_excluded_consWord_of_even_k_of_isUniformWord`,
  `exists_excluded_snocWord_of_odd_k_of_isSymmetricWord`,
  `exists_excluded_consWord_of_odd_k_of_isSymmetricWord`
- `constraint_interaction_symmetric_symmetric`,
  `constraint_interaction_symmetric_rightSemiSymmetric`,
  `constraint_interaction_leftSemiSymmetric_symmetric`,
  `constraint_interaction_leftSemiSymmetric_rightSemiSymmetric`
- `sequenceSubgraph_ternaryModSeq_witness`

## Source correspondence

Formalizes Sections 2.3–2.4 (`\label{subsection:parity-constraints}` and
`\label{subsection:constraint-interactions}`, lines 356–511) of `arXiv:2507.02526`
(`Orientable_tuple_construction_250703_w_bbl.tex`, `arXiv:2507.02526v1`):
- Section 2.3.
- Section 2.4.

## Formalization notes

Formalization note on Section 2.4 of `arXiv:2507.02526v1`:
- In the proof of `\label{lemma:constraint-interactions}`(iv) (line 501), the intermediate shift
  range for $a_i = a_{i + 4}$ is written $0 \le i \le n - 3$ rather than $0 \le i \le n - 5$; the
  lemma statement itself holds verbatim for all $n \ge 5$.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2507_02526

/-! ### 1. Degree-Parity Constraints on the Sequence-Subgraph (Section 2.3) -/

section DegreeParityConstraints

/-- Any finite word that is both left-semi-symmetric and symmetric is uniform. -/
theorem isUniformWord_of_isLeftSemiSymmetric_of_isSymmetricWord {α : Type*} {n : ℕ}
    {a : Fin n → α} (hl : IsLeftSemiSymmetric a) (hs : IsSymmetricWord a) : IsUniformWord a := by
  rcases le_or_gt n 1 with hn1 | hn2
  · exact isUniformWord_of_le_one hn1 a
  · have hstep : ∀ (j : ℕ) (hj : j + 1 < n), a ⟨j, by omega⟩ = a ⟨j + 1, hj⟩ := by
      intro j hj
      have h1 := isLeftSemiSymmetric_iff_index.mp hl (n - 2 - j) (by omega)
      have h2 := isSymmetricWord_iff_index.mp hs (n - 2 - j) (by omega)
      calc a ⟨j, by omega⟩
        _ = a ⟨n - 2 - (n - 2 - j), by omega⟩ := congrArg a (Fin.ext (by dsimp; omega))
        _ = a ⟨n - 2 - j, by omega⟩ := h1.symm
        _ = a ⟨n - 1 - (n - 2 - j), by omega⟩ := h2
        _ = a ⟨j + 1, hj⟩ := congrArg a (Fin.ext (by dsimp; omega))
    rw [isUniformWord_iff]; intro x y
    have hx : a x = a ⟨0, by omega⟩ := by
      simpa using word_apply_mul_add_eq hstep x.1 0 (by omega)
    have hy : a y = a ⟨0, by omega⟩ := by
      simpa using word_apply_mul_add_eq hstep y.1 0 (by omega)
    exact hx.trans hy.symm

/-- Any finite word that is both right-semi-symmetric and symmetric is uniform. -/
theorem isUniformWord_of_isRightSemiSymmetric_of_isSymmetricWord {α : Type*} {n : ℕ}
    {a : Fin n → α} (hr : IsRightSemiSymmetric a) (hs : IsSymmetricWord a) : IsUniformWord a :=
  isUniformWord_reverseWord_iff.mp <|
    isUniformWord_of_isLeftSemiSymmetric_of_isSymmetricWord
      (isLeftSemiSymmetric_reverseWord_iff.mpr hr)
      (isSymmetricWord_reverseWord_iff.mpr hs)

/-- For `[NeZero k]` and `2 ≤ n`, the in-degree of `a` in `edgeSubgraph n (reverseSeq S)` equals
the out-degree of `reverseWord a` in `edgeSubgraph n S`. -/
theorem inDegree_edgeSubgraph_reverseSeq {k n : ℕ} [NeZero k] (hn : 2 ≤ n) (S : ℤ → ZMod k)
    (a : Fin (n - 1) → ZMod k) :
    (edgeSubgraph n (reverseSeq S)).inDegree a = (edgeSubgraph n S).outDegree (reverseWord a) := by
  classical
  rw [edgeSubgraph_def, edgeSubgraph_def, inDegree_wordSubdigraph hn, outDegree_wordSubdigraph hn]
  congr 1; ext s; simp [exists_seqWindow_reverseSeq_iff (by omega : 1 ≤ n)]

/-- For `[NeZero k]` and `2 ≤ n`, the out-degree of `a` in `edgeSubgraph n (reverseSeq S)` equals
the in-degree of `reverseWord a` in `edgeSubgraph n S`. -/
theorem outDegree_edgeSubgraph_reverseSeq {k n : ℕ} [NeZero k] (hn : 2 ≤ n) (S : ℤ → ZMod k)
    (a : Fin (n - 1) → ZMod k) :
    (edgeSubgraph n (reverseSeq S)).outDegree a = (edgeSubgraph n S).inDegree (reverseWord a) := by
  classical
  rw [edgeSubgraph_def, edgeSubgraph_def, outDegree_wordSubdigraph hn, inDegree_wordSubdigraph hn]
  congr 1; ext t; simp [exists_seqWindow_reverseSeq_iff (by omega : 1 ≤ n)]

/-- For any `k`-ary orientable sequence `S` of order `n` and period `m`, every symmetric vertex `a`
of `sequenceSubgraph n S` ($B(S, n)$) has even in-degree and even out-degree. -/
theorem even_inDegree_and_outDegree_sequenceSubgraph_of_isSymmetricWord {k n m : ℕ} [NeZero k]
    {S : ℤ → ZMod k} (hS : IsOrientableSequence k n m S) {a : Fin (n - 1) → ZMod k}
    (ha : IsSymmetricWord a) :
    Even ((sequenceSubgraph n S).inDegree a) ∧ Even ((sequenceSubgraph n S).outDegree a) := by
  have hin : Even ((sequenceSubgraph n S).inDegree a) := by
    rw [sequenceSubgraph_eq_sup, inDegree_sup_of_disjoint hS.disjoint_edgeSubgraph_reverseSeq a,
      inDegree_edgeSubgraph_reverseSeq hS.isWindowSequence.two_le_n S a,
      isSymmetricWord_iff_reverseWord_eq.mp ha,
      (isBalanced_edgeSubgraph hS.isWindowSequence).inDegree_eq_outDegree a]
    exact ⟨(edgeSubgraph n S).outDegree a, rfl⟩
  exact ⟨hin, (isBalanced_sequenceSubgraph hS).inDegree_eq_outDegree a ▸ hin⟩

/-- For `[NeZero k]`, `2 ≤ n`, and `Even k`, every uniform vertex `a` in
`asymDeBruijnDigraph k (n - 1)` ($B_k^*(n - 1)$) has odd in-degree and odd out-degree. -/
theorem odd_inDegree_and_outDegree_asymDeBruijnDigraph_of_even_of_isUniformWord {k n : ℕ}
    [NeZero k] (hn : 2 ≤ n) (hk : Even k) {a : Fin (n - 1) → ZMod k} (ha : IsUniformWord a) :
    Odd ((asymDeBruijnDigraph k (n - 1)).inDegree a) ∧
      Odd ((asymDeBruijnDigraph k (n - 1)).outDegree a) := by
  have hk_pos : 1 ≤ k := NeZero.pos k
  obtain ⟨r, rfl⟩ := hk
  have hodd : Odd (r + r - 1) := ⟨r - 1, by omega⟩
  rw [(inDegree_asymDeBruijnDigraph_eq_sub_one_iff (by omega)).mpr ha.isLeftSemiSymmetric,
    (outDegree_asymDeBruijnDigraph_eq_sub_one_iff (by omega)).mpr ha.isRightSemiSymmetric]
  exact ⟨hodd, hodd⟩

/-- For `[NeZero k]`, `2 ≤ n`, and `Odd k`, every symmetric non-uniform vertex `a` in
`asymDeBruijnDigraph k (n - 1)` ($B_k^*(n - 1)$) has odd in-degree and odd out-degree. -/
theorem odd_inDegree_and_outDegree_asymDeBruijnDigraph_of_odd_of_isSymmetricWord {k n : ℕ}
    [NeZero k] (hn : 2 ≤ n) (hk : Odd k) {a : Fin (n - 1) → ZMod k} (hs : IsSymmetricWord a)
    (hnu : ¬ IsUniformWord a) :
    Odd ((asymDeBruijnDigraph k (n - 1)).inDegree a) ∧
      Odd ((asymDeBruijnDigraph k (n - 1)).outDegree a) := by
  have hnl : ¬ IsLeftSemiSymmetric a := fun hl ↦
    hnu (isUniformWord_of_isLeftSemiSymmetric_of_isSymmetricWord hl hs)
  have hnr : ¬ IsRightSemiSymmetric a := fun hr ↦
    hnu (isUniformWord_of_isRightSemiSymmetric_of_isSymmetricWord hr hs)
  rw [(inDegree_asymDeBruijnDigraph_eq_iff (by omega)).mpr hnl,
    (outDegree_asymDeBruijnDigraph_eq_iff (by omega)).mpr hnr]
  exact ⟨hk, hk⟩

/-- For any `k`-ary orientable sequence `S` of order `n` with `Even k`, every uniform
`(n - 1)`-tuple `a` admits an outgoing asymmetric `n`-tuple `snocWord a x` in
`asymDeBruijnDigraph k (n - 1)` that does not occur in `sequenceSubgraph n S`. -/
theorem exists_excluded_snocWord_of_even_k_of_isUniformWord {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) (hk : Even k) {a : Fin (n - 1) → ZMod k}
    (ha : IsUniformWord a) :
    ∃ x : ZMod k,
      IsAsymmetricWord (snocWord a x) ∧
        (asymDeBruijnDigraph k (n - 1)).Adj a (wordSuffix (snocWord a x)) ∧
        ¬ (sequenceSubgraph n S).Adj a (wordSuffix (snocWord a x)) := by
  have : NeZero k := hS.isWindowSequence.neZero_k
  have hn := hS.isWindowSequence.two_le_n
  have hle := sequenceSubgraph_le_asymDeBruijnDigraph hS
  have heven :=
    (even_inDegree_and_outDegree_sequenceSubgraph_of_isSymmetricWord hS ha.isSymmetricWord).2
  have hodd := (odd_inDegree_and_outDegree_asymDeBruijnDigraph_of_even_of_isUniformWord hn hk ha).2
  exact exists_snocWord_not_adj_of_lt_outDegree hn hle
    (Nat.lt_of_le_of_ne (Digraph.outDegree_mono hle a)
      (fun heq ↦ Nat.not_odd_iff_even.mpr heven (heq ▸ hodd)))

/-- For any `k`-ary orientable sequence `S` of order `n` with `Even k`, every uniform
`(n - 1)`-tuple `a` admits an incoming asymmetric `n`-tuple `consWord y a` in
`asymDeBruijnDigraph k (n - 1)` that does not occur in `sequenceSubgraph n S`. -/
theorem exists_excluded_consWord_of_even_k_of_isUniformWord {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) (hk : Even k) {a : Fin (n - 1) → ZMod k}
    (ha : IsUniformWord a) :
    ∃ y : ZMod k,
      IsAsymmetricWord (consWord y a) ∧
        (asymDeBruijnDigraph k (n - 1)).Adj (wordPrefix (consWord y a)) a ∧
        ¬ (sequenceSubgraph n S).Adj (wordPrefix (consWord y a)) a := by
  have : NeZero k := hS.isWindowSequence.neZero_k
  have hn := hS.isWindowSequence.two_le_n
  have hle := sequenceSubgraph_le_asymDeBruijnDigraph hS
  have heven :=
    (even_inDegree_and_outDegree_sequenceSubgraph_of_isSymmetricWord hS ha.isSymmetricWord).1
  have hodd := (odd_inDegree_and_outDegree_asymDeBruijnDigraph_of_even_of_isUniformWord hn hk ha).1
  exact exists_consWord_not_adj_of_lt_inDegree hn hle
    (Nat.lt_of_le_of_ne (Digraph.inDegree_mono hle a)
      (fun heq ↦ Nat.not_odd_iff_even.mpr heven (heq ▸ hodd)))

/-- For any `k`-ary orientable sequence `S` of order `n` with `Odd k`, every symmetric non-uniform
`(n - 1)`-tuple `a` admits an outgoing asymmetric `n`-tuple `snocWord a x` in
`asymDeBruijnDigraph k (n - 1)` that does not occur in `sequenceSubgraph n S`. -/
theorem exists_excluded_snocWord_of_odd_k_of_isSymmetricWord {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) (hk : Odd k) {a : Fin (n - 1) → ZMod k}
    (hs : IsSymmetricWord a) (hnu : ¬ IsUniformWord a) :
    ∃ x : ZMod k,
      IsAsymmetricWord (snocWord a x) ∧
        (asymDeBruijnDigraph k (n - 1)).Adj a (wordSuffix (snocWord a x)) ∧
        ¬ (sequenceSubgraph n S).Adj a (wordSuffix (snocWord a x)) := by
  have : NeZero k := hS.isWindowSequence.neZero_k
  have hn := hS.isWindowSequence.two_le_n
  have hle := sequenceSubgraph_le_asymDeBruijnDigraph hS
  have heven := (even_inDegree_and_outDegree_sequenceSubgraph_of_isSymmetricWord hS hs).2
  have hodd :=
    (odd_inDegree_and_outDegree_asymDeBruijnDigraph_of_odd_of_isSymmetricWord hn hk hs hnu).2
  exact exists_snocWord_not_adj_of_lt_outDegree hn hle
    (Nat.lt_of_le_of_ne (Digraph.outDegree_mono hle a)
      (fun heq ↦ Nat.not_odd_iff_even.mpr heven (heq ▸ hodd)))

/-- For any `k`-ary orientable sequence `S` of order `n` with `Odd k`, every symmetric non-uniform
`(n - 1)`-tuple `a` admits an incoming asymmetric `n`-tuple `consWord y a` in
`asymDeBruijnDigraph k (n - 1)` that does not occur in `sequenceSubgraph n S`. -/
theorem exists_excluded_consWord_of_odd_k_of_isSymmetricWord {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) (hk : Odd k) {a : Fin (n - 1) → ZMod k}
    (hs : IsSymmetricWord a) (hnu : ¬ IsUniformWord a) :
    ∃ y : ZMod k,
      IsAsymmetricWord (consWord y a) ∧
        (asymDeBruijnDigraph k (n - 1)).Adj (wordPrefix (consWord y a)) a ∧
        ¬ (sequenceSubgraph n S).Adj (wordPrefix (consWord y a)) a := by
  have : NeZero k := hS.isWindowSequence.neZero_k
  have hn := hS.isWindowSequence.two_le_n
  have hle := sequenceSubgraph_le_asymDeBruijnDigraph hS
  have heven := (even_inDegree_and_outDegree_sequenceSubgraph_of_isSymmetricWord hS hs).1
  have hodd :=
    (odd_inDegree_and_outDegree_asymDeBruijnDigraph_of_odd_of_isSymmetricWord hn hk hs hnu).1
  exact exists_consWord_not_adj_of_lt_inDegree hn hle
    (Nat.lt_of_le_of_ne (Digraph.inDegree_mono hle a)
      (fun heq ↦ Nat.not_odd_iff_even.mpr heven (heq ▸ hodd)))

end DegreeParityConstraints

/-! ### 2. Constraint Interactions on Overlapping $(n - 1)$-Tuples (Section 2.4) -/

section ConstraintInteractions

/-- If `3 ≤ n` and both `wordPrefix e` and `wordSuffix e` of `e : Fin n → α` are symmetric, then
either both `wordPrefix e` and `wordSuffix e` are uniform, or `Even n` holds and both
`wordPrefix e` and `wordSuffix e` are alternating. -/
theorem constraint_interaction_symmetric_symmetric {α : Type*} {n : ℕ} (hn : 3 ≤ n)
    {e : Fin n → α} (ha : IsSymmetricWord (wordPrefix e)) (hb : IsSymmetricWord (wordSuffix e)) :
    (IsUniformWord (wordPrefix e) ∧ IsUniformWord (wordSuffix e)) ∨
      (Even n ∧ IsAlternatingWord (wordPrefix e) ∧ IsAlternatingWord (wordSuffix e)) := by
  have hstep : ∀ (i : ℕ) (hi : i + 2 < n), e ⟨i, by omega⟩ = e ⟨i + 2, hi⟩ := by
    intro i hi
    have h1 := isSymmetricWord_iff_index.mp ha i (by omega)
    have h2 := isSymmetricWord_iff_index.mp hb (n - 3 - i) (by omega)
    simp only [wordPrefix_apply] at h1; simp only [wordSuffix_apply] at h2
    calc e ⟨i, by omega⟩
      _ = e ⟨n - 1 - 1 - i, by omega⟩ := h1
      _ = e ⟨(n - 3 - i) + 1, by omega⟩ := congrArg e (Fin.ext (by dsimp; omega))
      _ = e ⟨n - 1 - 1 - (n - 3 - i) + 1, by omega⟩ := h2
      _ = e ⟨i + 2, hi⟩ := congrArg e (Fin.ext (by dsimp; omega))
  have hper : ∀ idx : Fin n, e idx = if Even idx.1 then e ⟨0, by omega⟩ else e ⟨1, by omega⟩ := by
    intro ⟨idx, hidx⟩
    rcases Nat.even_or_odd' idx with ⟨q, rfl | rfl⟩
    · have hev : Even (2 * q) := ⟨q, by omega⟩
      simpa [hev] using word_apply_mul_add_eq hstep q 0 (by omega)
    · have hod : ¬ Even (2 * q + 1) := by rintro ⟨r, hr⟩; omega
      simpa [hod] using word_apply_mul_add_eq hstep q 1 hidx
  by_cases hc : e ⟨0, by omega⟩ = e ⟨1, by omega⟩
  · have hu : IsUniformWord e := by
      rw [isUniformWord_iff]; intro x y; rw [hper x, hper y, hc]; split_ifs <;> rfl
    exact .inl ⟨hu.wordPrefix, hu.wordSuffix⟩
  · refine .inr ⟨?_, ?_, ?_⟩
    · by_contra hneven
      rcases Nat.even_or_odd' n with ⟨q, hq | hq⟩
      · exact hneven ⟨q, by omega⟩
      · have h0 := isSymmetricWord_iff_index.mp ha 0 (by omega)
        simp only [wordPrefix_apply] at h0
        have he0 : e ⟨0, by omega⟩ = e ⟨n - 2, by omega⟩ :=
          h0.trans (congrArg e (Fin.ext (by dsimp; omega)))
        have hod_n2 : ¬ Even (n - 2) := by
          rw [show n - 2 = 2 * (q - 1) + 1 by omega]; rintro ⟨r, hr⟩; omega
        exact hc (by simpa [hper ⟨n - 2, by omega⟩, hod_n2] using he0)
    · rw [isAlternatingWord_iff_of_two_le (by omega)]
      exact ⟨by simpa [wordPrefix_apply] using hc,
        fun i ↦ by simpa [wordPrefix_apply] using hper ⟨i.1, by omega⟩⟩
    · rw [isAlternatingWord_iff_of_two_le (by omega)]
      have h0s : (wordSuffix e) ⟨0, by omega⟩ = e ⟨1, by omega⟩ := wordSuffix_apply _ _
      have h1s : (wordSuffix e) ⟨1, by omega⟩ = e ⟨0, by omega⟩ := by
        simpa [wordSuffix_apply] using (hstep 0 (by omega)).symm
      rw [h0s, h1s]
      refine ⟨Ne.symm hc, fun i ↦ ?_⟩
      rw [wordSuffix_apply, hper ⟨i.1 + 1, by omega⟩]
      have hpar : Even (i.1 + 1) ↔ ¬ Even i.1 := by
        rcases Nat.even_or_odd' i.1 with ⟨r, hr | hr⟩
        · rw [hr]; exact ⟨by rintro ⟨t, ht⟩; omega, fun h ↦ (h ⟨r, by omega⟩).elim⟩
        · rw [hr]; exact ⟨fun _ ⟨t, ht⟩ ↦ by omega, fun _ ↦ ⟨r + 1, by omega⟩⟩
      by_cases hi_ev : Even i.1 <;> simp [hpar, hi_ev]

/-- If `5 ≤ n`, `wordPrefix e` is symmetric, and `wordSuffix e` is right-semi-symmetric, then `e`
is `3`-periodic with template `c : Fin 3 → α` satisfying `c 0 = c 1` when `n % 3 = 0`,
`c 0 = c 2` when `n % 3 = 1`, and `c 1 = c 2` when `n % 3 = 2`. -/
theorem constraint_interaction_symmetric_rightSemiSymmetric {α : Type*} {n : ℕ} (hn : 5 ≤ n)
    {e : Fin n → α} (ha : IsSymmetricWord (wordPrefix e))
    (hb : IsRightSemiSymmetric (wordSuffix e)) :
    ∃ c : Fin 3 → α,
      (∀ (i : ℕ) (j : Fin 3) (h : 3 * i + j.1 < n), e ⟨3 * i + j.1, h⟩ = c j) ∧
        (n % 3 = 0 → c 0 = c 1) ∧
        (n % 3 = 1 → c 0 = c 2) ∧
        (n % 3 = 2 → c 1 = c 2) := by
  have hstep : ∀ (i : ℕ) (hi : i + 3 < n), e ⟨i, by omega⟩ = e ⟨i + 3, hi⟩ := by
    intro i hi
    have h1 := isSymmetricWord_iff_index.mp ha i (by omega)
    have h2 := isRightSemiSymmetric_iff_index.mp hb (n - 3 - i) (by omega) (by omega)
    simp only [wordPrefix_apply] at h1; simp only [wordSuffix_apply] at h2
    calc e ⟨i, by omega⟩
      _ = e ⟨n - 1 - 1 - i, by omega⟩ := h1
      _ = e ⟨(n - 3 - i) + 1, by omega⟩ := congrArg e (Fin.ext (by dsimp; omega))
      _ = e ⟨(n - 1 - (n - 3 - i)) + 1, by omega⟩ := h2
      _ = e ⟨i + 3, hi⟩ := congrArg e (Fin.ext (by dsimp; omega))
  let c : Fin 3 → α := fun j ↦ e ⟨j.1, by omega⟩
  have hc_per : ∀ (i : ℕ) (j : Fin 3) (h : 3 * i + j.1 < n), e ⟨3 * i + j.1, h⟩ = c j :=
    fun i j h ↦ word_apply_mul_add_eq hstep i j.1 h
  have hc0 : c 0 = e ⟨n - 2, by omega⟩ := by
    have h0 := isSymmetricWord_iff_index.mp ha 0 (by omega)
    simp only [wordPrefix_apply] at h0
    exact h0.trans (congrArg e (Fin.ext (by dsimp; omega)))
  have hc2 : c 2 = e ⟨n - 1, by omega⟩ := by
    have h2 := isRightSemiSymmetric_iff_index.mp hb 1 (by omega) (by omega)
    simp only [wordSuffix_apply] at h2
    exact h2.trans (congrArg e (Fin.ext (by dsimp; omega)))
  exact ⟨c, hc_per,
    fun h0 ↦ hc0.trans (word_apply_mod_eq hc_per (n - 2) (by omega) 1 (by change _ = 1; omega)),
    fun h1 ↦ (hc2.trans
      (word_apply_mod_eq hc_per (n - 1) (by omega) 0 (by change _ = 0; omega))).symm,
    fun h2 ↦ (hc2.trans
      (word_apply_mod_eq hc_per (n - 1) (by omega) 1 (by change _ = 1; omega))).symm⟩

/-- If `5 ≤ n`, `wordPrefix e` is left-semi-symmetric, and `wordSuffix e` is symmetric, then `e` is
`3`-periodic with template `c : Fin 3 → α` satisfying `c 1 = c 2` when `n % 3 = 0`, `c 0 = c 1`
when `n % 3 = 1`, and `c 0 = c 2` when `n % 3 = 2`. -/
theorem constraint_interaction_leftSemiSymmetric_symmetric {α : Type*} {n : ℕ} (hn : 5 ≤ n)
    {e : Fin n → α} (ha : IsLeftSemiSymmetric (wordPrefix e))
    (hb : IsSymmetricWord (wordSuffix e)) :
    ∃ c : Fin 3 → α,
      (∀ (i : ℕ) (j : Fin 3) (h : 3 * i + j.1 < n), e ⟨3 * i + j.1, h⟩ = c j) ∧
        (n % 3 = 0 → c 1 = c 2) ∧
        (n % 3 = 1 → c 0 = c 1) ∧
        (n % 3 = 2 → c 0 = c 2) := by
  have hstep : ∀ (i : ℕ) (hi : i + 3 < n), e ⟨i, by omega⟩ = e ⟨i + 3, hi⟩ := by
    intro i hi
    have h1 := isLeftSemiSymmetric_iff_index.mp ha i (by omega)
    have h2 := isSymmetricWord_iff_index.mp hb (n - 4 - i) (by omega)
    simp only [wordPrefix_apply] at h1; simp only [wordSuffix_apply] at h2
    calc e ⟨i, by omega⟩
      _ = e ⟨n - 1 - 2 - i, by omega⟩ := h1
      _ = e ⟨(n - 4 - i) + 1, by omega⟩ := congrArg e (Fin.ext (by dsimp; omega))
      _ = e ⟨n - 1 - 1 - (n - 4 - i) + 1, by omega⟩ := h2
      _ = e ⟨i + 3, hi⟩ := congrArg e (Fin.ext (by dsimp; omega))
  let c : Fin 3 → α := fun j ↦ e ⟨j.1, by omega⟩
  have hc_per : ∀ (i : ℕ) (j : Fin 3) (h : 3 * i + j.1 < n), e ⟨3 * i + j.1, h⟩ = c j :=
    fun i j h ↦ word_apply_mul_add_eq hstep i j.1 h
  have hc1 : c 1 = e ⟨n - 1, by omega⟩ := by
    have h1 := isSymmetricWord_iff_index.mp hb 0 (by omega)
    simp only [wordSuffix_apply] at h1
    exact h1.trans (congrArg e (Fin.ext (by dsimp; omega)))
  have hc0 : c 0 = e ⟨n - 3, by omega⟩ := by
    have h0 := isLeftSemiSymmetric_iff_index.mp ha 0 (by omega)
    simp only [wordPrefix_apply] at h0
    exact h0.trans (congrArg e (Fin.ext (by dsimp; omega)))
  exact ⟨c, hc_per,
    fun h0 ↦ hc1.trans (word_apply_mod_eq hc_per (n - 1) (by omega) 2 (by change _ = 2; omega)),
    fun h1 ↦ (hc1.trans
      (word_apply_mod_eq hc_per (n - 1) (by omega) 0 (by change _ = 0; omega))).symm,
    fun h2 ↦ hc0.trans (word_apply_mod_eq hc_per (n - 3) (by omega) 2 (by change _ = 2; omega))⟩

/-- If `5 ≤ n`, `wordPrefix e` is left-semi-symmetric, and `wordSuffix e` is right-semi-symmetric,
then `e` is `4`-periodic with template `c : Fin 4 → α` satisfying `c 0 = c 1 ∧ c 2 = c 3` when
`n % 4 = 0`, `c 0 = c 2` when `n % 4 = 1`, `c 0 = c 3 ∧ c 1 = c 2` when `n % 4 = 2`, and
`c 1 = c 3` when `n % 4 = 3`. -/
theorem constraint_interaction_leftSemiSymmetric_rightSemiSymmetric {α : Type*} {n : ℕ}
    (hn : 5 ≤ n) {e : Fin n → α} (ha : IsLeftSemiSymmetric (wordPrefix e))
    (hb : IsRightSemiSymmetric (wordSuffix e)) :
    ∃ c : Fin 4 → α,
      (∀ (i : ℕ) (j : Fin 4) (h : 4 * i + j.1 < n), e ⟨4 * i + j.1, h⟩ = c j) ∧
        (n % 4 = 0 → c 0 = c 1 ∧ c 2 = c 3) ∧
        (n % 4 = 1 → c 0 = c 2) ∧
        (n % 4 = 2 → c 0 = c 3 ∧ c 1 = c 2) ∧
        (n % 4 = 3 → c 1 = c 3) := by
  have hstep : ∀ (i : ℕ) (hi : i + 4 < n), e ⟨i, by omega⟩ = e ⟨i + 4, hi⟩ := by
    intro i hi
    have h1 := isLeftSemiSymmetric_iff_index.mp ha i (by omega)
    have h2 := isRightSemiSymmetric_iff_index.mp hb (n - 4 - i) (by omega) (by omega)
    simp only [wordPrefix_apply] at h1; simp only [wordSuffix_apply] at h2
    calc e ⟨i, by omega⟩
      _ = e ⟨n - 1 - 2 - i, by omega⟩ := h1
      _ = e ⟨(n - 4 - i) + 1, by omega⟩ := congrArg e (Fin.ext (by dsimp; omega))
      _ = e ⟨(n - 1 - (n - 4 - i)) + 1, by omega⟩ := h2
      _ = e ⟨i + 4, hi⟩ := congrArg e (Fin.ext (by dsimp; omega))
  let c : Fin 4 → α := fun j ↦ e ⟨j.1, by omega⟩
  have hc_per : ∀ (i : ℕ) (j : Fin 4) (h : 4 * i + j.1 < n), e ⟨4 * i + j.1, h⟩ = c j :=
    fun i j h ↦ word_apply_mul_add_eq hstep i j.1 h
  have hc0 : c 0 = e ⟨n - 3, by omega⟩ := by
    have h0 := isLeftSemiSymmetric_iff_index.mp ha 0 (by omega)
    simp only [wordPrefix_apply] at h0
    exact h0.trans (congrArg e (Fin.ext (by dsimp; omega)))
  have hc1 : c 1 = e ⟨n - 4, by omega⟩ := by
    have h1 := isLeftSemiSymmetric_iff_index.mp ha 1 (by omega)
    simp only [wordPrefix_apply] at h1
    exact h1.trans (congrArg e (Fin.ext (by dsimp; omega)))
  have hc2 : c 2 = e ⟨n - 1, by omega⟩ := by
    have h2 := isRightSemiSymmetric_iff_index.mp hb 1 (by omega) (by omega)
    simp only [wordSuffix_apply] at h2
    exact h2.trans (congrArg e (Fin.ext (by dsimp; omega)))
  exact ⟨c, hc_per,
    fun h0 ↦
      ⟨hc0.trans (word_apply_mod_eq hc_per (n - 3) (by omega) 1 (by change _ = 1; omega)),
       hc2.trans (word_apply_mod_eq hc_per (n - 1) (by omega) 3 (by change _ = 3; omega))⟩,
    fun h1 ↦ hc0.trans (word_apply_mod_eq hc_per (n - 3) (by omega) 2 (by change _ = 2; omega)),
    fun h2 ↦
      ⟨hc0.trans (word_apply_mod_eq hc_per (n - 3) (by omega) 3 (by change _ = 3; omega)),
       (hc2.trans (word_apply_mod_eq hc_per (n - 1) (by omega) 1 (by change _ = 1; omega))).symm⟩,
    fun h3 ↦ hc1.trans (word_apply_mod_eq hc_per (n - 4) (by omega) 3 (by change _ = 3; omega))⟩

end ConstraintInteractions

/-! ### 3. Concrete Non-Vacuity Witness over `ZMod 3` -/

section ParityWitnesses

/-- Concrete non-vacuity witness over `ZMod 3`: `sequenceSubgraph 2 ternaryModSeq` has `6` arcs and
even degree at every vertex, while `asymDeBruijnDigraph 3 2` has `18` arcs. -/
theorem sequenceSubgraph_ternaryModSeq_witness :
    (sequenceSubgraph 2 ternaryModSeq).arcCount = 6 ∧
      (sequenceSubgraph 2 ternaryModSeq).IsBalanced ∧
      Even ((sequenceSubgraph 2 ternaryModSeq).inDegree 0) ∧
      (asymDeBruijnDigraph 3 2).arcCount = 18 := by
  have hor := isOrientableSequence_ternaryModSeq
  exact ⟨arcCount_sequenceSubgraph hor, isBalanced_sequenceSubgraph hor,
    (even_inDegree_and_outDegree_sequenceSubgraph_of_isSymmetricWord hor
      (isUniformWord_const 0).isSymmetricWord).1,
    (arcCount_asymDeBruijnDigraph_eq_sub_pow_div (by decide)).trans rfl⟩

end ParityWitnesses

end Papers.arxiv_2507_02526
