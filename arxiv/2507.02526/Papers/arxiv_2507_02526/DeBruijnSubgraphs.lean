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

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Eulerian
public import PaperLib.Combinatorics.Words.DeBruijn
public import Papers.arxiv_2507_02526.SequenceDefs

/-!
# De Bruijn Digraphs and Spanning Word-Edge Subgraphs

Order-$d$ $k$-ary de Bruijn digraphs and word-edge spanning subdigraphs (`arXiv:2507.02526v1`,
Chris J. Mitchell and Peter R. Wild, *New orientable sequences*, Lean with standard axioms):

1. **Order-$d$ $k$-ary de Bruijn digraphs (`zmodDeBruijnDigraph`)**:
   $B_k(d)$ on `Fin d → ZMod k`, its canonical digraph isomorphism `zmodDeBruijnDigraphIso` with
   `deBruijnDigraph (ZMod k) d`, arc enumeration `arcCount_zmodDeBruijnDigraph`, and regular
   in- and out-degrees `inDegree_zmodDeBruijnDigraph` and `outDegree_zmodDeBruijnDigraph`.
2. **Word-edge spanning subdigraphs (`wordSubdigraph`)**:
   the general $n$-tuple predicate subdigraph constructor in $B_k(n - 1)$ with lattice operations,
   arc count `arcCount_wordSubdigraph`, in- and out-degree formulas `inDegree_wordSubdigraph` and
   `outDegree_wordSubdigraph`, and digraph supremum/uniqueness lemmas (`eq_of_le_of_arcCount_eq`,
   `outDegree_sup_of_disjoint`, `inDegree_sup_of_disjoint`, `card_filter_equiv`).
3. **Asymmetric de Bruijn, edge, and sequence subgraphs**:
   `asymDeBruijnDigraph` ($B_k^*(d)$), `edgeSubgraph` ($E_n(S)$), and `sequenceSubgraph`
   ($B(S, n)$), including arc-disjointness of $E_n(S)$ and $E_n(S^R)$ for orientable sequences.

## Main declarations

- `zmodDeBruijnDigraph`, `zmodDeBruijnDigraphIso`, `arcCount_zmodDeBruijnDigraph`,
  `inDegree_zmodDeBruijnDigraph`, `outDegree_zmodDeBruijnDigraph`
- `wordSubdigraph`, `arcCount_wordSubdigraph`, `inDegree_wordSubdigraph`, `outDegree_wordSubdigraph`
- `eq_of_le_of_arcCount_eq`, `outDegree_sup_of_disjoint`, `inDegree_sup_of_disjoint`,
  `card_filter_equiv`
- `asymDeBruijnDigraph`, `edgeSubgraph`, `sequenceSubgraph`,
  `IsOrientableSequence.disjoint_edgeSubgraph_reverseSeq`

## Source correspondence

Formalizes the de Bruijn and spanning-subgraph definitions of `arXiv:2507.02526`
(`Orientable_tuple_construction_250703_w_bbl.tex`, `arXiv:2507.02526v1`):
- Section 1.2 (lines 133–147): `zmodDeBruijnDigraph` ($B_k(n)$).
- Section 2.1 (lines 205–220): `asymDeBruijnDigraph` ($B_k^*(n)$, Definition 2.4) and
  `sequenceSubgraph` ($B(S, n)$, Definition 2.6).
- Section 3.2 (`\label{definition:En(s)}`, lines 857–864): `edgeSubgraph` ($E_n(S)$).

## Formalization notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2507_02526

/-! ### 1. De Bruijn Digraph $B_k(d)$ and Spanning Word-Edge Subgraphs -/

section DeBruijnSubgraphs

/-- The order-`d` `k`-ary de Bruijn digraph `B_k(d)` on `Fin d → ZMod k`, with a directed arc from
`x` to `y` whenever `y_i = x_{i + 1}` for every `0 ≤ i < d - 1`. -/
def zmodDeBruijnDigraph (k d : ℕ) : Digraph (Fin d → ZMod k) where
  Adj x y := ∀ (i : ℕ) (hi : i + 1 < d), y ⟨i, Nat.lt_of_succ_lt hi⟩ = x ⟨i + 1, hi⟩
lemma zmodDeBruijnDigraph_def (k d : ℕ) :
    zmodDeBruijnDigraph k d =
      ⟨fun x y ↦ ∀ (i : ℕ) (hi : i + 1 < d), y ⟨i, Nat.lt_of_succ_lt hi⟩ = x ⟨i + 1, hi⟩⟩ := rfl
@[simp, grind =] theorem zmodDeBruijnDigraph_adj (k d : ℕ) (x y : Fin d → ZMod k) :
    (zmodDeBruijnDigraph k d).Adj x y ↔
      ∀ (i : ℕ) (hi : i + 1 < d), y ⟨i, Nat.lt_of_succ_lt hi⟩ = x ⟨i + 1, hi⟩ := .rfl

/-- Decidability of adjacency in `zmodDeBruijnDigraph k d`. -/
instance instDecidableRelZmodDeBruijnDigraphAdj (k d : ℕ) :
    DecidableRel (zmodDeBruijnDigraph k d).Adj :=
  fun x y ↦
    decidable_of_iff (∀ j : Fin (d - 1), y ⟨j.1, by omega⟩ = x ⟨j.1 + 1, by omega⟩)
      ⟨fun h i hi ↦ h ⟨i, by omega⟩, fun h j ↦ h j.1 (by omega)⟩

/-- Arc characterization of `zmodDeBruijnDigraph k d` by `(d + 1)`-letter edge labels. -/
theorem zmodDeBruijnDigraph_adj_iff_exists_word {k d : ℕ} {x y : Fin d → ZMod k} :
    (zmodDeBruijnDigraph k d).Adj x y ↔
      ∃ u : Fin (d + 1) → ZMod k, Fin.init u = x ∧ Fin.tail u = y := by
  constructor
  · intro hadj; rcases d with _ | d'
    · exact ⟨fun _ ↦ 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · refine ⟨Fin.snoc x (y ⟨d', Nat.lt_succ_self d'⟩), by simp, ?_⟩
      ext ⟨j, hj⟩; simp only [Fin.tail, Fin.snoc]
      by_cases hlt : j + 1 < d' + 1
      · simp only [Fin.val_succ, hlt, ↓reduceDIte]; simpa [cast_eq] using (hadj j hlt).symm
      · obtain rfl : j = d' := by omega
        simp
  · rintro ⟨u, rfl, rfl⟩ i hi; rfl

/-- Reversing both endpoint words flips the direction of adjacency in `zmodDeBruijnDigraph k d`. -/
theorem zmodDeBruijnDigraph_adj_reverseWord_iff (k d : ℕ) (x y : Fin d → ZMod k) :
    (zmodDeBruijnDigraph k d).Adj (reverseWord y) (reverseWord x) ↔
      (zmodDeBruijnDigraph k d).Adj x y := by
  simp only [zmodDeBruijnDigraph_adj_iff_exists_word]
  refine ⟨fun ⟨u, hu₁, hu₂⟩ ↦ ⟨reverseWord u, ?_, ?_⟩,
    fun ⟨u, hu₁, hu₂⟩ ↦ ⟨reverseWord u, ?_, ?_⟩⟩
  · rw [init_reverseWord, hu₂, reverseWord_reverseWord]
  · rw [tail_reverseWord, hu₁, reverseWord_reverseWord]
  · rw [init_reverseWord, hu₂]
  · rw [tail_reverseWord, hu₁]

/-- Pointwise negation preserves adjacency in `zmodDeBruijnDigraph k d`. -/
theorem zmodDeBruijnDigraph_adj_neg_iff (k d : ℕ) (x y : Fin d → ZMod k) :
    (zmodDeBruijnDigraph k d).Adj (-x) (-y) ↔ (zmodDeBruijnDigraph k d).Adj x y :=
  ⟨fun h i hi ↦ neg_injective (h i hi), fun h i hi ↦ congrArg Neg.neg (h i hi)⟩

/-- Canonical digraph isomorphism between `zmodDeBruijnDigraph k d` and
`deBruijnDigraph (ZMod k) d` for `1 ≤ d`. -/
def zmodDeBruijnDigraphIso {k d : ℕ} (hd : 1 ≤ d) :
    (zmodDeBruijnDigraph k d).Iso (deBruijnDigraph (ZMod k) d) where
  toEquiv := (DeBruijnVertex.equivTuple (ZMod k) d).symm
  map_rel_iff' {x y} := by
    rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take hd, zmodDeBruijnDigraph_adj]
    simp only [DeBruijnVertex.equivTuple_symm_apply, DeBruijnVertex.val_mk]
    constructor
    · intro h i hi
      have hget := congrArg (fun l : List (ZMod k) ↦ l[i]?) h
      have hlen₁ : i < ((List.ofFn x).drop 1).length := by simp; omega
      have hlen₂ : i < ((List.ofFn y).take (d - 1)).length := by simp; omega
      rw [List.getElem?_eq_getElem hlen₁, List.getElem?_eq_getElem hlen₂, List.getElem_drop,
        List.getElem_take, List.getElem_ofFn, List.getElem_ofFn] at hget
      simpa [Nat.add_comm 1 i] using (Option.some.inj hget).symm
    · intro h; refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.length_drop, List.length_ofFn] at hi₁
      rw [List.getElem_drop, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
      simpa [Nat.add_comm 1 i] using (h i (by omega)).symm
@[simp] theorem zmodDeBruijnDigraphIso_apply {k d : ℕ} (hd : 1 ≤ d) (x : Fin d → ZMod k) :
    zmodDeBruijnDigraphIso hd x = (DeBruijnVertex.equivTuple (ZMod k) d).symm x := rfl
@[simp] theorem zmodDeBruijnDigraphIso_symm_apply {k d : ℕ} (hd : 1 ≤ d)
    (v : DeBruijnVertex (ZMod k) d) :
    (zmodDeBruijnDigraphIso hd).symm v = DeBruijnVertex.equivTuple (ZMod k) d v := rfl

/-- Spanning subdigraph of `B_k(n - 1)` whose directed arcs correspond to `n`-letter words
`u : Fin n → ZMod k` satisfying `P u`, joining `wordPrefix u` to `wordSuffix u`. -/
def wordSubdigraph (k n : ℕ) (P : (Fin n → ZMod k) → Prop) : Digraph (Fin (n - 1) → ZMod k) where
  Adj x y := ∃ u : Fin n → ZMod k, P u ∧ wordPrefix u = x ∧ wordSuffix u = y
lemma wordSubdigraph_def (k n : ℕ) (P : (Fin n → ZMod k) → Prop) :
    wordSubdigraph k n P =
      ⟨fun x y ↦ ∃ u : Fin n → ZMod k, P u ∧ wordPrefix u = x ∧ wordSuffix u = y⟩ := rfl
@[simp, grind =] theorem wordSubdigraph_adj (k n : ℕ) (P : (Fin n → ZMod k) → Prop)
    (x y : Fin (n - 1) → ZMod k) :
    (wordSubdigraph k n P).Adj x y ↔
      ∃ u : Fin n → ZMod k, P u ∧ wordPrefix u = x ∧ wordSuffix u = y := .rfl

/-- Decidability of adjacency in `wordSubdigraph k n P` for `[NeZero k]` and `[DecidablePred P]`. -/
instance instDecidableRelWordSubdigraphAdj {k n : ℕ} [NeZero k] (P : (Fin n → ZMod k) → Prop)
    [DecidablePred P] : DecidableRel (wordSubdigraph k n P).Adj :=
  fun x y ↦ decidable_of_iff _ (wordSubdigraph_adj k n P x y).symm

/-- Every `wordSubdigraph k n P` is a spanning subdigraph of `zmodDeBruijnDigraph k (n - 1)`. -/
theorem wordSubdigraph_le_zmodDeBruijnDigraph (k n : ℕ) (P : (Fin n → ZMod k) → Prop) :
    wordSubdigraph k n P ≤ zmodDeBruijnDigraph k (n - 1) := by
  rintro x y ⟨u, -, rfl, rfl⟩ i hi; rfl

/-- Monotonicity of `wordSubdigraph` in the word predicate `P`. -/
theorem wordSubdigraph_mono {k n : ℕ} {P Q : (Fin n → ZMod k) → Prop}
    (h : ∀ u, P u → Q u) : wordSubdigraph k n P ≤ wordSubdigraph k n Q :=
  fun _ _ ⟨u, hP, hx, hy⟩ ↦ ⟨u, h u hP, hx, hy⟩
@[simp] theorem wordSubdigraph_false_eq (k n : ℕ) :
    wordSubdigraph k n (fun _ ↦ False) = ⊥ := by ext x y; simp

/-- `wordSubdigraph` converts pointwise disjunction of word predicates into digraph supremum. -/
theorem wordSubdigraph_or (k n : ℕ) (P Q : (Fin n → ZMod k) → Prop) :
    wordSubdigraph k n (fun u ↦ P u ∨ Q u) = wordSubdigraph k n P ⊔ wordSubdigraph k n Q := by
  ext x y; simp only [wordSubdigraph_adj, Digraph.sup_adj]
  exact ⟨fun ⟨u, hPQ, hx, hy⟩ ↦ hPQ.elim (fun hP ↦ .inl ⟨u, hP, hx, hy⟩)
    (fun hQ ↦ .inr ⟨u, hQ, hx, hy⟩),
    fun h ↦ h.elim (fun ⟨u, hP, hx, hy⟩ ↦ ⟨u, .inl hP, hx, hy⟩)
      (fun ⟨u, hQ, hx, hy⟩ ↦ ⟨u, .inr hQ, hx, hy⟩)⟩

/-- For `2 ≤ n`, `wordSubdigraph` with `True` recovers `zmodDeBruijnDigraph k (n - 1)`. -/
theorem wordSubdigraph_true_eq {k n : ℕ} (hn : 2 ≤ n) :
    wordSubdigraph k n (fun _ ↦ True) = zmodDeBruijnDigraph k (n - 1) := by
  refine le_antisymm (wordSubdigraph_le_zmodDeBruijnDigraph k n _) fun x y hadj ↦ ?_
  refine ⟨snocWord x (y ⟨n - 2, by omega⟩), trivial, wordPrefix_snocWord x _, ?_⟩
  ext ⟨j, hj⟩; rw [wordSuffix_apply]
  by_cases hlt : j + 1 < n - 1
  · rw [snocWord_mk_of_lt x _ (j + 1) hlt, ← hadj j hlt]
  · obtain rfl : j = n - 2 := by omega
    simpa [show n - 2 + 1 = n - 1 by omega] using snocWord_last (by omega) x (y ⟨n - 2, by omega⟩)

/-- For `2 ≤ n`, `(wordPrefix u, wordSuffix u)` is an arc of `wordSubdigraph k n P` if and only if
`P u` holds. -/
theorem wordSubdigraph_adj_wordPrefix_wordSuffix_iff {k n : ℕ} (hn : 2 ≤ n)
    {P : (Fin n → ZMod k) → Prop} {u : Fin n → ZMod k} :
    (wordSubdigraph k n P).Adj (wordPrefix u) (wordSuffix u) ↔ P u := by
  refine ⟨fun ⟨u', hP', hpre, hsuf⟩ ↦ ?_, fun hP ↦ ⟨u, hP, rfl, rfl⟩⟩
  rwa [← eq_of_wordPrefix_eq_of_wordSuffix_eq hn hpre hsuf]

/-- For `2 ≤ n`, `wordSubdigraph` converts pointwise conjunction of word predicates into digraph
infimum. -/
theorem wordSubdigraph_and {k n : ℕ} (hn : 2 ≤ n) (P Q : (Fin n → ZMod k) → Prop) :
    wordSubdigraph k n (fun u ↦ P u ∧ Q u) = wordSubdigraph k n P ⊓ wordSubdigraph k n Q := by
  ext x y; simp only [Digraph.inf_adj]
  refine ⟨fun ⟨u, ⟨hP, hQ⟩, hx, hy⟩ ↦ ⟨⟨u, hP, hx, hy⟩, ⟨u, hQ, hx, hy⟩⟩, ?_⟩
  rintro ⟨⟨u, hP, rfl, rfl⟩, hQ⟩
  exact ⟨u, ⟨hP, (wordSubdigraph_adj_wordPrefix_wordSuffix_iff hn).mp hQ⟩, rfl, rfl⟩

/-- For `2 ≤ n`, every spanning subdigraph `T ≤ zmodDeBruijnDigraph k (n - 1)` is represented as a
`wordSubdigraph` over its `n`-tuple arcs. -/
theorem eq_wordSubdigraph_of_le_zmodDeBruijnDigraph {k n : ℕ} (hn : 2 ≤ n)
    {T : Digraph (Fin (n - 1) → ZMod k)} (hT : T ≤ zmodDeBruijnDigraph k (n - 1)) :
    T = wordSubdigraph k n (fun u ↦ T.Adj (wordPrefix u) (wordSuffix u)) := by
  ext x y; rw [wordSubdigraph_adj]
  refine ⟨fun hxy ↦ ?_, fun ⟨u, hu, hx, hy⟩ ↦ hx ▸ hy ▸ hu⟩
  have hadj : (wordSubdigraph k n (fun _ ↦ True)).Adj x y := by
    rw [wordSubdigraph_true_eq hn]; exact hT hxy
  obtain ⟨u, -, rfl, rfl⟩ := (wordSubdigraph_adj k n _ x y).mp hadj
  exact ⟨u, hxy, rfl, rfl⟩

/-- For `[NeZero k]` and `2 ≤ n`, the number of directed arcs in `wordSubdigraph k n P` equals the
number of `n`-tuples satisfying `P`. -/
theorem arcCount_wordSubdigraph {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (P : (Fin n → ZMod k) → Prop) [DecidablePred P] :
    (wordSubdigraph k n P).arcCount = #{u : Fin n → ZMod k | P u} := by
  rw [Digraph.arcCount_eq_card_filter]; symm
  refine Finset.card_bij (fun u _ ↦ (wordPrefix u, wordSuffix u))
    (fun u hu ↦ by simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact ⟨u, hu, rfl, rfl⟩)
    (fun u₁ _ u₂ _ h ↦
      eq_of_wordPrefix_eq_of_wordSuffix_eq hn (Prod.mk.inj h).1 (Prod.mk.inj h).2)
    (fun ⟨x, y⟩ hxy ↦ by
      simp only [mem_filter, mem_univ, true_and, wordSubdigraph_adj] at hxy
      obtain ⟨u, hP, rfl, rfl⟩ := hxy
      exact ⟨u, mem_filter.mpr ⟨mem_univ u, hP⟩, rfl⟩)

/-- For `[NeZero k]` and `2 ≤ n`, the in-degree of `y` in `wordSubdigraph k n P` equals the number
of initial symbols `s : ZMod k` such that `P (consWord s y)` holds. -/
theorem inDegree_wordSubdigraph {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (P : (Fin n → ZMod k) → Prop) [DecidablePred P] (y : Fin (n - 1) → ZMod k) :
    (wordSubdigraph k n P).inDegree y = #{s : ZMod k | P (consWord s y)} := by
  rw [Digraph.inDegree_eq_card_filter]; symm
  refine Finset.card_bij (fun s _ ↦ wordPrefix (consWord s y))
    (fun s hs ↦ by
      simp only [mem_filter, mem_univ, true_and] at hs ⊢
      exact ⟨consWord s y, hs, rfl, wordSuffix_consWord s y⟩)
    (fun s₁ _ s₂ _ h ↦ by
      simpa [wordPrefix_apply, consWord_mk_zero (by omega : 0 < n)] using congrFun h ⟨0, by omega⟩)
    (fun x hx ↦ by
      simp only [mem_filter, mem_univ, true_and, wordSubdigraph_adj] at hx
      obtain ⟨u, hP, rfl, rfl⟩ := hx
      have hu := consWord_mk_zero_wordSuffix (by omega) u
      exact ⟨u ⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, hu.symm ▸ hP⟩, by rw [hu]⟩)

/-- For `[NeZero k]` and `2 ≤ n`, the out-degree of `x` in `wordSubdigraph k n P` equals the number
of terminal symbols `t : ZMod k` such that `P (snocWord x t)` holds. -/
theorem outDegree_wordSubdigraph {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (P : (Fin n → ZMod k) → Prop) [DecidablePred P] (x : Fin (n - 1) → ZMod k) :
    (wordSubdigraph k n P).outDegree x = #{t : ZMod k | P (snocWord x t)} := by
  rw [Digraph.outDegree_eq_card_filter]; symm
  refine Finset.card_bij (fun t _ ↦ wordSuffix (snocWord x t))
    (fun t ht ↦ by
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      exact ⟨snocWord x t, ht, wordPrefix_snocWord x t, rfl⟩)
    (fun t₁ _ t₂ _ h ↦ by
      simpa [wordSuffix_apply, show n - 2 + 1 = n - 1 by omega,
        snocWord_last (by omega : 1 ≤ n)] using congrFun h ⟨n - 2, by omega⟩)
    (fun y hy ↦ by
      simp only [mem_filter, mem_univ, true_and, wordSubdigraph_adj] at hy
      obtain ⟨u, hP, rfl, rfl⟩ := hy
      have hu := snocWord_wordPrefix_last (by omega) u
      exact ⟨u ⟨n - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, hu.symm ▸ hP⟩, by rw [hu]⟩)

/-- For `[NeZero k]` and `1 ≤ d`, `zmodDeBruijnDigraph k d` has `k ^ (d + 1)` arcs. -/
theorem arcCount_zmodDeBruijnDigraph {k d : ℕ} [NeZero k] (hd : 1 ≤ d) :
    (zmodDeBruijnDigraph k d).arcCount = k ^ (d + 1) := by
  have heq : zmodDeBruijnDigraph k d = wordSubdigraph k (d + 1) (fun _ ↦ True) :=
    (wordSubdigraph_true_eq (k := k) (n := d + 1) (by omega)).symm
  rw [heq, arcCount_wordSubdigraph (by omega)]; simp [ZMod.card]

/-- For `[NeZero k]` and `1 ≤ d`, every vertex of `zmodDeBruijnDigraph k d` has in-degree `k`. -/
theorem inDegree_zmodDeBruijnDigraph {k d : ℕ} [NeZero k] (hd : 1 ≤ d)
    (y : Fin d → ZMod k) : (zmodDeBruijnDigraph k d).inDegree y = k := by
  have heq : zmodDeBruijnDigraph k d = wordSubdigraph k (d + 1) (fun _ ↦ True) :=
    (wordSubdigraph_true_eq (k := k) (n := d + 1) (by omega)).symm
  rw [heq, inDegree_wordSubdigraph (by omega)]; simp [ZMod.card]

/-- For `[NeZero k]` and `1 ≤ d`, every vertex of `zmodDeBruijnDigraph k d` has out-degree `k`. -/
theorem outDegree_zmodDeBruijnDigraph {k d : ℕ} [NeZero k] (hd : 1 ≤ d)
    (x : Fin d → ZMod k) : (zmodDeBruijnDigraph k d).outDegree x = k := by
  have heq : zmodDeBruijnDigraph k d = wordSubdigraph k (d + 1) (fun _ ↦ True) :=
    (wordSubdigraph_true_eq (k := k) (n := d + 1) (by omega)).symm
  rw [heq, outDegree_wordSubdigraph (by omega)]; simp [ZMod.card]

/-- Two finite spanning subdigraphs with `D₁ ≤ D₂` and equal arc count are equal. -/
theorem eq_of_le_of_arcCount_eq {V : Type*} [Fintype V] {D₁ D₂ : Digraph V}
    (hle : D₁ ≤ D₂) (harc : D₁.arcCount = D₂.arcCount) : D₁ = D₂ := by
  have hsub : D₁.arcSet ⊆ D₂.arcSet := fun _ hp ↦ hle hp
  have hncard : D₂.arcSet.ncard ≤ D₁.arcSet.ncard := by
    rw [← Digraph.arcCount_eq_ncard, ← Digraph.arcCount_eq_ncard, harc]
  have hset := Set.eq_of_subset_of_ncard_le hsub hncard (Set.toFinite _)
  ext x y
  exact Set.ext_iff.mp hset (x, y)

/-- Out-degree additivity on arc-disjoint digraph suprema. -/
theorem outDegree_sup_of_disjoint {V : Type*} [Fintype V] {D₁ D₂ : Digraph V}
    (hdisj : Disjoint D₁ D₂) (v : V) :
    (D₁ ⊔ D₂).outDegree v = D₁.outDegree v + D₂.outDegree v := by
  rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard,
    show (D₁ ⊔ D₂).outNeighborSet v = D₁.outNeighborSet v ∪ D₂.outNeighborSet v by
      ext w; simp [Digraph.mem_outNeighborSet_iff]]
  refine Set.ncard_union_eq (Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_)
    (Set.toFinite _) (Set.toFinite _)
  rw [Digraph.mem_outNeighborSet_iff] at hw₁ hw₂
  have hbot : (D₁ ⊓ D₂).Adj v w := ⟨hw₁, hw₂⟩
  rwa [disjoint_iff.mp hdisj] at hbot

/-- In-degree additivity on arc-disjoint digraph suprema. -/
theorem inDegree_sup_of_disjoint {V : Type*} [Fintype V] {D₁ D₂ : Digraph V}
    (hdisj : Disjoint D₁ D₂) (v : V) :
    (D₁ ⊔ D₂).inDegree v = D₁.inDegree v + D₂.inDegree v := by
  have hdisj_rev : Disjoint D₁.reverse D₂.reverse := by
    rw [disjoint_iff, ← Digraph.reverse_inf, disjoint_iff.mp hdisj, Digraph.reverse_bot]
  rw [← Digraph.outDegree_reverse, Digraph.reverse_sup, outDegree_sup_of_disjoint hdisj_rev v,
    Digraph.outDegree_reverse, Digraph.outDegree_reverse]

/-- Transport of filtered Finset cardinality across an equivalence `e : α ≃ β`. -/
theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) [DecidablePred P] [DecidablePred (fun a ↦ P (e a))] :
    #{a : α | P (e a)} = #{b : β | P b} :=
  Finset.card_bij (fun a _ ↦ e a)
    (fun a ha ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b,
      mem_filter.mpr ⟨mem_univ _,
        by simpa only [Equiv.apply_symm_apply] using (mem_filter.mp hb).2⟩,
      e.apply_symm_apply b⟩)

/-- The asymmetric de Bruijn subgraph `B_k^*(d)` of `B_k(d)` obtained by removing all edges
corresponding to symmetric `(d + 1)`-tuples. -/
def asymDeBruijnDigraph (k d : ℕ) : Digraph (Fin d → ZMod k) where
  Adj x y := ∃ u : Fin (d + 1) → ZMod k, IsAsymmetricWord u ∧ Fin.init u = x ∧ Fin.tail u = y
lemma asymDeBruijnDigraph_def (k d : ℕ) :
    asymDeBruijnDigraph k d =
      ⟨fun x y ↦
        ∃ u : Fin (d + 1) → ZMod k, IsAsymmetricWord u ∧ Fin.init u = x ∧ Fin.tail u = y⟩ := rfl
@[simp, grind =] theorem asymDeBruijnDigraph_adj (k d : ℕ) (x y : Fin d → ZMod k) :
    (asymDeBruijnDigraph k d).Adj x y ↔
      ∃ u : Fin (d + 1) → ZMod k, IsAsymmetricWord u ∧ Fin.init u = x ∧ Fin.tail u = y := .rfl

/-- `asymDeBruijnDigraph k d` coincides with `wordSubdigraph k (d + 1) IsAsymmetricWord`. -/
theorem asymDeBruijnDigraph_succ_eq_wordSubdigraph (k d : ℕ) :
    asymDeBruijnDigraph k d = wordSubdigraph k (d + 1) IsAsymmetricWord := rfl

/-- For `2 ≤ n`, `asymDeBruijnDigraph k (n - 1)` coincides with
`wordSubdigraph k n IsAsymmetricWord`. -/
theorem asymDeBruijnDigraph_eq_wordSubdigraph {k n : ℕ} (hn : 2 ≤ n) :
    asymDeBruijnDigraph k (n - 1) = wordSubdigraph k n IsAsymmetricWord := by
  rcases n with _ | _ | d; exacts [by omega, by omega, rfl]

/-- `asymDeBruijnDigraph k d` is a spanning subdigraph of `zmodDeBruijnDigraph k d`. -/
theorem asymDeBruijnDigraph_le (k d : ℕ) :
    asymDeBruijnDigraph k d ≤ zmodDeBruijnDigraph k d :=
  wordSubdigraph_le_zmodDeBruijnDigraph k (d + 1) IsAsymmetricWord

/-- The edge-subgraph `E_n(S)` of `B_k(n - 1)` whose directed arcs correspond to the length-`n`
sliding windows occurring in `S`. -/
def edgeSubgraph {k : ℕ} (n : ℕ) (S : ℤ → ZMod k) : Digraph (Fin (n - 1) → ZMod k) :=
  wordSubdigraph k n (fun u ↦ ∃ i : ℤ, seqWindow n S i = u)
lemma edgeSubgraph_def {k : ℕ} (n : ℕ) (S : ℤ → ZMod k) :
    edgeSubgraph n S = wordSubdigraph k n (fun u ↦ ∃ i : ℤ, seqWindow n S i = u) := rfl
@[simp, grind =] theorem edgeSubgraph_adj {k : ℕ} (n : ℕ) (S : ℤ → ZMod k)
    (x y : Fin (n - 1) → ZMod k) :
    (edgeSubgraph n S).Adj x y ↔
      ∃ u : Fin n → ZMod k,
        (∃ i : ℤ, seqWindow n S i = u) ∧ wordPrefix u = x ∧ wordSuffix u = y := .rfl

/-- Direct sliding-window characterization of adjacency in `edgeSubgraph n S`: `x → y` if and only
if `x = s_{n - 1}(i)` and `y = s_{n - 1}(i + 1)` for some `i : ℤ`. -/
theorem edgeSubgraph_adj_iff_exists_index {k : ℕ} (n : ℕ) (S : ℤ → ZMod k)
    (x y : Fin (n - 1) → ZMod k) :
    (edgeSubgraph n S).Adj x y ↔
      ∃ i : ℤ, seqWindow (n - 1) S i = x ∧ seqWindow (n - 1) S (i + 1) = y := by
  rw [edgeSubgraph_adj]
  refine ⟨?_, fun ⟨i, hx, hy⟩ ↦ ⟨seqWindow n S i, ⟨i, rfl⟩, ?_, ?_⟩⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl, rfl⟩; exact ⟨i, rfl, (wordSuffix_seqWindow n S i).symm⟩
  · rwa [wordPrefix_seqWindow]
  · rwa [wordSuffix_seqWindow]

/-- For an `m`-periodic sequence `S` (`1 ≤ m`), `edgeSubgraph n S` coincides with the word
subdigraph defined by windows `{s_n(i) | 0 ≤ i < m}` in a single period. -/
theorem edgeSubgraph_eq_wordSubdigraph_lt_period {k n m : ℕ} {S : ℤ → ZMod k} (hm : 1 ≤ m)
    (hper : Periodic S (m : ℤ)) :
    edgeSubgraph n S = wordSubdigraph k n (fun u ↦ ∃ i < m, seqWindow n S (i : ℤ) = u) := by
  ext x y; simp only [edgeSubgraph_adj, wordSubdigraph_adj,
    exists_seqWindow_eq_iff_exists_lt_period hm hper]

/-- `edgeSubgraph n S` is a spanning subdigraph of `zmodDeBruijnDigraph k (n - 1)`. -/
theorem edgeSubgraph_le_zmodDeBruijnDigraph {k : ℕ} (n : ℕ) (S : ℤ → ZMod k) :
    edgeSubgraph n S ≤ zmodDeBruijnDigraph k (n - 1) :=
  wordSubdigraph_le_zmodDeBruijnDigraph k n _

/-- For any `k`-ary `n`-window sequence `S` of period `m`, `edgeSubgraph n S` contains `m` arcs. -/
theorem IsWindowSequence.arcCount_edgeSubgraph {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (h : IsWindowSequence k n m S) : (edgeSubgraph n S).arcCount = m := by
  classical
  rw [edgeSubgraph_def, arcCount_wordSubdigraph h.two_le_n]
  have heq : (univ.filter fun u : Fin n → ZMod k ↦ ∃ i : ℤ, seqWindow n S i = u) =
      univ.image (fun r : Fin m ↦ seqWindow n S (r.1 : ℤ)) := by
    ext u; simp only [mem_filter, mem_univ, true_and, mem_image,
      exists_seqWindow_eq_iff_exists_lt_period h.one_le_m h.periodic]
    exact ⟨fun ⟨i, hi, hu⟩ ↦ ⟨⟨i, hi⟩, hu⟩, fun ⟨r, hr⟩ ↦ ⟨r.1, r.2, hr⟩⟩
  rw [heq, Finset.card_image_of_injective _ h.injective_seqWindow_fin, Finset.card_univ,
    Fintype.card_fin]

/-- The sequence-subgraph `B(S, n)` of `B_k(n - 1)` whose directed arcs correspond to the
length-`n` sliding windows occurring in either `S` or `reverseSeq S`. -/
def sequenceSubgraph {k : ℕ} (n : ℕ) (S : ℤ → ZMod k) : Digraph (Fin (n - 1) → ZMod k) :=
  wordSubdigraph k n
    (fun u ↦ (∃ i : ℤ, seqWindow n S i = u) ∨ (∃ i : ℤ, seqWindow n (reverseSeq S) i = u))
lemma sequenceSubgraph_def {k : ℕ} (n : ℕ) (S : ℤ → ZMod k) :
    sequenceSubgraph n S =
      wordSubdigraph k n
        (fun u ↦ (∃ i : ℤ, seqWindow n S i = u) ∨ (∃ i : ℤ, seqWindow n (reverseSeq S) i = u)) :=
  rfl
@[simp, grind =] theorem sequenceSubgraph_adj {k : ℕ} (n : ℕ) (S : ℤ → ZMod k)
    (x y : Fin (n - 1) → ZMod k) :
    (sequenceSubgraph n S).Adj x y ↔
      ∃ u : Fin n → ZMod k,
        ((∃ i : ℤ, seqWindow n S i = u) ∨ (∃ i : ℤ, seqWindow n (reverseSeq S) i = u)) ∧
          wordPrefix u = x ∧ wordSuffix u = y := .rfl

/-- `sequenceSubgraph n S` decomposes as `edgeSubgraph n S ⊔ edgeSubgraph n (reverseSeq S)`. -/
theorem sequenceSubgraph_eq_sup {k : ℕ} (n : ℕ) (S : ℤ → ZMod k) :
    sequenceSubgraph n S = edgeSubgraph n S ⊔ edgeSubgraph n (reverseSeq S) :=
  wordSubdigraph_or k n _ _
@[simp] theorem sequenceSubgraph_reverseSeq {k : ℕ} (n : ℕ) (S : ℤ → ZMod k) :
    sequenceSubgraph n (reverseSeq S) = sequenceSubgraph n S := by
  rw [sequenceSubgraph_eq_sup, reverseSeq_reverseSeq, sup_comm, ← sequenceSubgraph_eq_sup]
/-- `edgeSubgraph n S` is a spanning subdigraph of `sequenceSubgraph n S`. -/
theorem edgeSubgraph_le_sequenceSubgraph {k : ℕ} (n : ℕ) (S : ℤ → ZMod k) :
    edgeSubgraph n S ≤ sequenceSubgraph n S := by rw [sequenceSubgraph_eq_sup]; exact le_sup_left
/-- `sequenceSubgraph n S` is a spanning subdigraph of `zmodDeBruijnDigraph k (n - 1)`. -/
theorem sequenceSubgraph_le_zmodDeBruijnDigraph {k : ℕ} (n : ℕ) (S : ℤ → ZMod k) :
    sequenceSubgraph n S ≤ zmodDeBruijnDigraph k (n - 1) :=
  wordSubdigraph_le_zmodDeBruijnDigraph k n _

/-- For an orientable sequence `S`, `edgeSubgraph n S` and `edgeSubgraph n (reverseSeq S)` are
arc-disjoint. -/
theorem IsOrientableSequence.disjoint_edgeSubgraph_reverseSeq {k n m : ℕ} {S : ℤ → ZMod k}
    (h : IsOrientableSequence k n m S) :
    Disjoint (edgeSubgraph n S)
      (edgeSubgraph n (Papers.arxiv_2507_02526.reverseSeq S)) := by
  rw [disjoint_iff, edgeSubgraph_def, edgeSubgraph_def,
    ← wordSubdigraph_and h.isWindowSequence.two_le_n]
  convert wordSubdigraph_false_eq k n with u
  simp only [iff_false, not_and]
  rintro ⟨i, rfl⟩ ⟨j, hj⟩; exact h.seqWindow_ne_seqWindow_reverseSeq i j hj.symm

end DeBruijnSubgraphs

end Papers.arxiv_2507_02526
