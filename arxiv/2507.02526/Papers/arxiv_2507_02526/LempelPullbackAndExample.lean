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

public import Papers.arxiv_2507_02526.LempelHomomorphism
import Mathlib.Tactic.Ring

/-!
# Inverse Lempel Homomorphism Pullback and Example 5.5

Pullback of antinegasymmetric spanning subdigraphs $T \le B_k(n - 1)$ along the Lempel
difference homomorphism $D = D_1$ to antisymmetric spanning subdigraphs $D^{-1}(T) \le B_k(n)$,
together with the explicit quaternary order-$3$ orientable sequence of period $20$ from Example 5.5
(`arXiv:2507.02526v1`, Chris J. Mitchell and Peter R. Wild, *New orientable sequences*, Lean with
standard axioms):

1. **Lempel pullback (`lempelPullback`)**:
   pullback $D^{-1}(T)$ in $B_k(n)$ with exact arc scaling $|D^{-1}(E)| = k|E|$
   (`arcCount_lempelPullback`), degree transport (`inDegree_lempelPullback`,
   `outDegree_lempelPullback`), balance preservation (`isBalanced_lempelPullback`), lifting of
   antinegasymmetry to antisymmetry (`isAntisymmetricSubgraph_lempelPullback`), and the combined
   statement `lempelPullback_antisymmetric_and_balanced`.
2. **Concrete period-$20$ witness (`example55Seq`)**:
   explicit $5$-arc antinegasymmetric subgraph `example55BaseSubgraph` of $B_4(1)$, its five-family
   $20$-arc pullback characterization (`example55Pullback_iff_mem`), and the $4$-ary orientable
   sequence `example55Seq` of order $3$ and period $20$ realizing that pullback
   (`isOrientableSequence_and_edgeSubgraph_example55Seq`).

## Main declarations

- `lempelPullback`, `lempelPullback_le_zmodDeBruijnDigraph`, `lempelPullback_adj_iff`,
  `lempelPullback_wordSubdigraph`, `arcCount_lempelPullback`, `inDegree_lempelPullback`,
  `outDegree_lempelPullback`, `isBalanced_lempelPullback`,
  `isAntisymmetricSubgraph_lempelPullback`, `lempelPullback_antisymmetric_and_balanced`
- `isOrientableSequence_and_edgeSubgraph_of_periodic_witness`
- `example55EdgePred`, `example55BaseSubgraph`, `example55BaseSubgraph_properties`,
  `example55Pullback_iff_mem`, `example55Period`, `example55Seq`,
  `isOrientableSequence_and_edgeSubgraph_example55Seq`, `isOrientableSequence_example55Seq`,
  `edgeSubgraph_example55Seq`

## Source correspondence

Formalizes Section 5.2 (`\label{lemma:Lempel_antisymmetry}`, Lemma 5.4, Example 5.5,
lines 1146–1214) of `arXiv:2507.02526`
(`Orientable_tuple_construction_250703_w_bbl.tex`, `arXiv:2507.02526v1`).

## Formalization notes

Formalization note on Lemma 5.4 (`\label{lemma:Lempel_antisymmetry}`, line 1160 of
`arXiv:2507.02526v1`):
- Lemma 5.4 is stated for $k \ge 3$, whereas its proof (lines 1167–1195) holds for all $k \ge 2$
  (`IsAntinegasymmetricSubgraph k (n - 1) T`).
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2507_02526

/-! ### 1. Inverse Lempel Homomorphism Pullback (`Section 5.2`) -/

section LempelPullback

/-- The Lempel pullback `D⁻¹(T)` of a subdigraph `T` of `B_k(n - 1)` into `B_k(n)`, whose directed
arcs correspond to `(n + 1)`-letter words `a` whose Lempel difference `lempelDiff a` forms a
directed arc `(wordPrefix (lempelDiff a), wordSuffix (lempelDiff a))` of `T`. -/
def lempelPullback (k n : ℕ) (T : Digraph (Fin (n - 1) → ZMod k)) :
    Digraph (Fin n → ZMod k) :=
  wordSubdigraph k (n + 1)
    (fun a ↦ T.Adj (wordPrefix (lempelDiff a)) (wordSuffix (lempelDiff a)))

lemma lempelPullback_def (k n : ℕ) (T : Digraph (Fin (n - 1) → ZMod k)) :
    lempelPullback k n T =
      wordSubdigraph k (n + 1)
        (fun a ↦ T.Adj (wordPrefix (lempelDiff a)) (wordSuffix (lempelDiff a))) := rfl

@[simp, grind =] theorem lempelPullback_adj (k n : ℕ) (T : Digraph (Fin (n - 1) → ZMod k))
    (x y : Fin n → ZMod k) :
    (lempelPullback k n T).Adj x y ↔
      ∃ a : Fin (n + 1) → ZMod k,
        T.Adj (wordPrefix (lempelDiff a)) (wordSuffix (lempelDiff a)) ∧
          wordPrefix a = x ∧ wordSuffix a = y := .rfl

/-- Decidability of adjacency in `lempelPullback k n T` for `[NeZero k]` and
`[DecidableRel T.Adj]`. -/
instance instDecidableRelLempelPullbackAdj {k n : ℕ} [NeZero k]
    (T : Digraph (Fin (n - 1) → ZMod k)) [DecidableRel T.Adj] :
    DecidableRel (lempelPullback k n T).Adj :=
  instDecidableRelWordSubdigraphAdj _

/-- `lempelPullback k n T` is a spanning subdigraph of `zmodDeBruijnDigraph k n`. -/
theorem lempelPullback_le_zmodDeBruijnDigraph (k n : ℕ)
    (T : Digraph (Fin (n - 1) → ZMod k)) :
    lempelPullback k n T ≤ zmodDeBruijnDigraph k n :=
  wordSubdigraph_le_zmodDeBruijnDigraph k (n + 1) _

/-- Vertex-pair characterization of `lempelPullback`: `x → y` in `lempelPullback k n T` if and only
if `x → y` in `zmodDeBruijnDigraph k n` and `lempelDiff x → lempelDiff y` in `T`. -/
theorem lempelPullback_adj_iff (k n : ℕ) (T : Digraph (Fin (n - 1) → ZMod k))
    (x y : Fin n → ZMod k) :
    (lempelPullback k n T).Adj x y ↔
      (zmodDeBruijnDigraph k n).Adj x y ∧ T.Adj (lempelDiff x) (lempelDiff y) := by
  rw [lempelPullback_adj, zmodDeBruijnDigraph_adj_iff_exists_word]
  constructor
  · rintro ⟨a, hT, rfl, rfl⟩
    rw [wordPrefix_lempelMap, wordSuffix_lempelMap] at hT
    exact ⟨⟨a, rfl, rfl⟩, hT⟩
  · rintro ⟨⟨a, rfl, rfl⟩, hT⟩
    refine ⟨a, ?_, rfl, rfl⟩
    rwa [wordPrefix_lempelMap, wordSuffix_lempelMap]

/-- For `2 ≤ n`, pulling back `wordSubdigraph k n P` along `lempelDiff` yields
`wordSubdigraph k (n + 1) (fun a ↦ P (lempelDiff a))`. -/
theorem lempelPullback_wordSubdigraph {k n : ℕ} (hn : 2 ≤ n)
    (P : (Fin n → ZMod k) → Prop) :
    lempelPullback k n (wordSubdigraph k n P) =
      wordSubdigraph k (n + 1) (fun a ↦ P (lempelDiff a)) := by
  ext x y
  simp only [lempelPullback_adj, wordSubdigraph_adj_wordPrefix_wordSuffix_iff hn,
    wordSubdigraph_adj]

/-- For `[NeZero k]`, `2 ≤ n`, and any spanning subdigraph `T ≤ zmodDeBruijnDigraph k (n - 1)`,
`lempelPullback k n T` contains exactly `k * T.arcCount` directed arcs. -/
theorem arcCount_lempelPullback {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    {T : Digraph (Fin (n - 1) → ZMod k)} (hT : T ≤ zmodDeBruijnDigraph k (n - 1)) :
    (lempelPullback k n T).arcCount = k * T.arcCount := by
  classical
  let P : (Fin n → ZMod k) → Prop := fun u ↦ T.Adj (wordPrefix u) (wordSuffix u)
  have hT_eq : T = wordSubdigraph k n P := eq_wordSubdigraph_of_le_zmodDeBruijnDigraph hn hT
  have heqv : {a : Fin (n + 1) → ZMod k // P (lempelDiff a)} ≃
      ZMod k × {u : Fin n → ZMod k // P u} :=
    { toFun := fun a ↦ (a.1 ⟨0, by omega⟩, ⟨lempelDiff a.1, a.2⟩)
      invFun := fun p ↦
        ⟨lempelReconstruct (n := n + 1) 1 p.1 p.2.1, by
          have h := lempelMap_lempelReconstruct (n := n + 1) 1 1 p.1 p.2.1
          simp only [mul_one, one_smul] at h
          change P (lempelMap 1 (lempelReconstruct (n := n + 1) 1 p.1 p.2.1))
          rw [h]; exact p.2.2⟩
      left_inv := fun a ↦ Subtype.ext
        (lempelReconstruct_lempelMap (by omega : 1 ≤ n + 1) (mul_one (1 : ZMod k)) a.1)
      right_inv := fun ⟨c, u, hu⟩ ↦ by
        apply Prod.ext
        · exact lempelReconstruct_mk_zero (by omega : 1 ≤ n + 1) 1 c u
        · apply Subtype.ext
          simpa using lempelMap_lempelReconstruct (n := n + 1) 1 1 c u }
  rw [lempelPullback_def, arcCount_wordSubdigraph (by omega : 2 ≤ n + 1)]
  conv_rhs => rw [hT_eq, arcCount_wordSubdigraph hn]
  calc #{a : Fin (n + 1) → ZMod k | P (lempelDiff a)}
      = Fintype.card {a : Fin (n + 1) → ZMod k // P (lempelDiff a)} :=
        (Fintype.card_subtype _).symm
    _ = Fintype.card (ZMod k × {u : Fin n → ZMod k // P u}) := Fintype.card_congr heqv
    _ = k * Fintype.card {u : Fin n → ZMod k // P u} := by
        rw [Fintype.card_prod, ZMod.card]
    _ = k * #{u : Fin n → ZMod k | P u} := by rw [Fintype.card_subtype]

/-- For `[NeZero k]`, `2 ≤ n`, and `T ≤ zmodDeBruijnDigraph k (n - 1)`, the in-degree of any vertex
`x` in `lempelPullback k n T` equals the in-degree of `lempelDiff x` in `T`. -/
theorem inDegree_lempelPullback {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    {T : Digraph (Fin (n - 1) → ZMod k)} (hT : T ≤ zmodDeBruijnDigraph k (n - 1))
    (x : Fin n → ZMod k) :
    (lempelPullback k n T).inDegree x = T.inDegree (lempelDiff x) := by
  classical
  let P : (Fin n → ZMod k) → Prop := fun u ↦ T.Adj (wordPrefix u) (wordSuffix u)
  have hT_eq : T = wordSubdigraph k n P := eq_wordSubdigraph_of_le_zmodDeBruijnDigraph hn hT
  rw [lempelPullback_def, inDegree_wordSubdigraph (by omega : 2 ≤ n + 1)]
  conv_rhs => rw [hT_eq, inDegree_wordSubdigraph hn]
  refine Finset.card_bij (fun s _ ↦ x ⟨0, by omega⟩ - s) ?_ ?_ ?_
  · intro s hs
    simp only [P, mem_filter, mem_univ, true_and] at hs ⊢
    rwa [lempelDiff_consWord (by omega : 2 ≤ n + 1)] at hs
  · intro s₁ _ s₂ _ h
    calc s₁ = x ⟨0, by omega⟩ - (x ⟨0, by omega⟩ - s₁) := by ring
      _ = x ⟨0, by omega⟩ - (x ⟨0, by omega⟩ - s₂) := by rw [h]
      _ = s₂ := by ring
  · intro d hd
    simp only [P, mem_filter, mem_univ, true_and] at hd
    refine ⟨x ⟨0, by omega⟩ - d, ?_, by ring⟩
    simp only [mem_filter, mem_univ, true_and, lempelDiff_consWord (by omega : 2 ≤ n + 1)]
    rwa [show x ⟨0, by omega⟩ - (x ⟨0, by omega⟩ - d) = d by ring]

/-- For `[NeZero k]`, `2 ≤ n`, and `T ≤ zmodDeBruijnDigraph k (n - 1)`, the out-degree of any
vertex `x` in `lempelPullback k n T` equals the out-degree of `lempelDiff x` in `T`. -/
theorem outDegree_lempelPullback {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    {T : Digraph (Fin (n - 1) → ZMod k)} (hT : T ≤ zmodDeBruijnDigraph k (n - 1))
    (x : Fin n → ZMod k) :
    (lempelPullback k n T).outDegree x = T.outDegree (lempelDiff x) := by
  classical
  let P : (Fin n → ZMod k) → Prop := fun u ↦ T.Adj (wordPrefix u) (wordSuffix u)
  have hT_eq : T = wordSubdigraph k n P := eq_wordSubdigraph_of_le_zmodDeBruijnDigraph hn hT
  have hlast : n + 1 - 2 = n - 1 := by omega
  rw [lempelPullback_def, outDegree_wordSubdigraph (by omega : 2 ≤ n + 1)]
  conv_rhs => rw [hT_eq, outDegree_wordSubdigraph hn]
  refine Finset.card_bij (fun t _ ↦ t - x ⟨n - 1, by omega⟩) ?_ ?_ ?_
  · intro t ht
    simp only [P, mem_filter, mem_univ, true_and] at ht ⊢
    rw [lempelDiff_snocWord (by omega : 2 ≤ n + 1)] at ht
    simpa only [hlast] using ht
  · intro t₁ _ t₂ _ h
    exact sub_left_inj.mp h
  · intro d hd
    simp only [P, mem_filter, mem_univ, true_and] at hd
    refine ⟨d + x ⟨n - 1, by omega⟩, ?_, by ring⟩
    simp only [mem_filter, mem_univ, true_and, lempelDiff_snocWord (by omega : 2 ≤ n + 1), hlast,
      add_sub_cancel_right]
    exact hd

/-- Degree-balance preservation under `lempelPullback`: if `T ≤ zmodDeBruijnDigraph k (n - 1)` is
balanced (`2 ≤ n`), then `lempelPullback k n T` is balanced. -/
theorem isBalanced_lempelPullback {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    {T : Digraph (Fin (n - 1) → ZMod k)} (hT : T ≤ zmodDeBruijnDigraph k (n - 1))
    (hbal : T.IsBalanced) :
    (lempelPullback k n T).IsBalanced := by
  rw [Digraph.isBalanced_iff]; intro x
  rw [inDegree_lempelPullback hn hT x, outDegree_lempelPullback hn hT x]
  exact (hbal.outDegree_eq_inDegree (lempelDiff x)).symm

/-- Pulling back any antinegasymmetric subgraph `T` of `B_k(n - 1)` along the Lempel homomorphism
produces an antisymmetric subgraph `lempelPullback k n T` of `B_k(n)`. -/
theorem isAntisymmetricSubgraph_lempelPullback {k n : ℕ}
    {T : Digraph (Fin (n - 1) → ZMod k)}
    (hT : IsAntinegasymmetricSubgraph k (n - 1) T) :
    IsAntisymmetricSubgraph k n (lempelPullback k n T) := by
  obtain ⟨hk, hn1, _, hanti⟩ := isAntinegasymmetricSubgraph_iff.mp hT
  rw [lempelPullback_def]
  refine (isAntisymmetricSubgraph_wordSubdigraph_iff (n := n + 1) hk (by omega)).mpr ?_
  intro a ha hrev
  rw [lempelDiff_reverseWord, wordPrefix_neg, wordPrefix_reverseWord,
    wordSuffix_neg, wordSuffix_reverseWord] at hrev
  exact hanti _ _ ha hrev

/-- Combined Lempel pullback theorem: for any antinegasymmetric subgraph `T` of `B_k(n - 1)`,
`lempelPullback k n T` is an antisymmetric subgraph of `B_k(n)` of arc count `k * T.arcCount`, and
inherits degree balance whenever `T` is degree-balanced. -/
theorem lempelPullback_antisymmetric_and_balanced {k n : ℕ} [NeZero k]
    {T : Digraph (Fin (n - 1) → ZMod k)}
    (hT : IsAntinegasymmetricSubgraph k (n - 1) T) :
    IsAntisymmetricSubgraph k n (lempelPullback k n T) ∧
      (lempelPullback k n T).arcCount = k * T.arcCount ∧
      (T.IsBalanced → (lempelPullback k n T).IsBalanced) := by
  obtain ⟨_, hn1, hle, _⟩ := isAntinegasymmetricSubgraph_iff.mp hT
  exact ⟨isAntisymmetricSubgraph_lempelPullback hT,
    arcCount_lempelPullback (by omega) hle,
    isBalanced_lempelPullback (by omega) hle⟩

/-- Verification helper for concrete periodic orientable sequence witnesses matching
`wordSubdigraph k d Q`. -/
theorem isOrientableSequence_and_edgeSubgraph_of_periodic_witness
    {k d m : ℕ} [NeZero k] (hk : 2 ≤ k) (hd : 2 ≤ d) (hm : 1 ≤ m)
    {S : ℤ → ZMod k} (hper : Periodic S (m : ℤ))
    {Q : (Fin d → ZMod k) → Prop}
    (hanti : IsAntisymmetricSubgraph k (d - 1) (wordSubdigraph k d Q))
    (harc : (wordSubdigraph k d Q).arcCount = m)
    (hmem : ∀ r : Fin m, Q (seqWindow d S (r.1 : ℤ)))
    (hnodup :
      ((List.finRange m).map (fun s : Fin m ↦
        (List.finRange d).map (fun j : Fin d ↦ (seqWindow d S (s.1 : ℤ) j).val))).Nodup) :
    IsOrientableSequence k d m S ∧ edgeSubgraph d S = wordSubdigraph k d Q := by
  classical
  have hmod : ∀ i : ℤ, ∃ r : Fin m, (r.1 : ℤ) = i % (m : ℤ) := fun i ↦ by
    have h0 : 0 ≤ i % (m : ℤ) := Int.emod_nonneg i (by omega)
    have h1 : i % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos i (by omega)
    exact ⟨⟨(i % (m : ℤ)).natAbs, by omega⟩, Int.natAbs_of_nonneg h0⟩
  have hwin : IsWindowSequence k d m S := by
    refine isWindowSequence_iff.mpr ⟨hk, hd, hm, hper, fun i j hij ↦ ?_⟩
    obtain ⟨r₁, hr₁⟩ := hmod i
    obtain ⟨r₂, hr₂⟩ := hmod j
    have hi : seqWindow d S (r₁.1 : ℤ) = seqWindow d S i :=
      seqWindow_eq_of_modEq hper d (by rw [hr₁]; exact Int.mod_modEq i (m : ℤ))
    have hj : seqWindow d S (r₂.1 : ℤ) = seqWindow d S j :=
      seqWindow_eq_of_modEq hper d (by rw [hr₂]; exact Int.mod_modEq j (m : ℤ))
    have hr_eq : seqWindow d S (r₁.1 : ℤ) = seqWindow d S (r₂.1 : ℤ) :=
      hi.trans (hij.trans hj.symm)
    let tbl := (List.finRange m).map
      (fun s : Fin m ↦ (List.finRange d).map (fun j : Fin d ↦ (seqWindow d S (s.1 : ℤ) j).val))
    have hlen : tbl.length = m := by simp [tbl]
    have hget_eq : (tbl[r₁.1]'(by omega)) = (tbl[r₂.1]'(by omega)) := by
      simp only [tbl, List.getElem_map, List.getElem_finRange, Fin.cast_mk, hr_eq]
    have hidx : r₁.1 = r₂.1 := (hnodup.getElem_inj_iff).mp hget_eq
    rw [Int.ModEq, ← hr₁, ← hr₂, hidx]
  have hle : edgeSubgraph d S ≤ wordSubdigraph k d Q := by
    rw [edgeSubgraph_def]
    refine wordSubdigraph_mono ?_
    rintro u ⟨i, rfl⟩
    obtain ⟨r, hr⟩ := hmod i
    have hEq : seqWindow d S i = seqWindow d S (r.1 : ℤ) :=
      (seqWindow_eq_of_modEq hper d (by rw [hr]; exact Int.mod_modEq i (m : ℤ))).symm
    rw [hEq]; exact hmem r
  have hEq : edgeSubgraph d S = wordSubdigraph k d Q := by
    let F₁ := univ.filter
      (fun p : (Fin (d - 1) → ZMod k) × (Fin (d - 1) → ZMod k) ↦
        (edgeSubgraph d S).Adj p.1 p.2)
    let F₂ := univ.filter
      (fun p : (Fin (d - 1) → ZMod k) × (Fin (d - 1) → ZMod k) ↦
        (wordSubdigraph k d Q).Adj p.1 p.2)
    have hsub : F₁ ⊆ F₂ := fun p hp ↦ by
      simp only [F₁, F₂, mem_filter, mem_univ, true_and] at hp ⊢
      exact hle hp
    have hcard₁ : #F₁ = m := by
      rw [← hwin.arcCount_edgeSubgraph, Digraph.arcCount_eq_card_filter]
    have hcard₂ : #F₂ = m := by
      rw [← harc, Digraph.arcCount_eq_card_filter]
    have hFeq : F₁ = F₂ := Finset.eq_of_subset_of_card_le hsub (by omega)
    ext x y
    have hmem_iff := Finset.ext_iff.mp hFeq (x, y)
    simpa only [F₁, F₂, mem_filter, mem_univ, true_and] using hmem_iff
  exact ⟨(isOrientableSequence_iff_isAntisymmetricSubgraph hwin).mpr (hEq ▸ hanti), hEq⟩

end LempelPullback

/-! ### 2. Explicit Quaternary Period-20 Witness (`Example 5.5`) -/

section Example55

/-- Edge predicate for the `5`-arc antinegasymmetric subgraph of `B_4(1)` consisting of quaternary
pairs containing `1` and avoiding `3 = -1`: `{(1, 0), (1, 1), (1, 2), (0, 1), (2, 1)}`. -/
def example55EdgePred (u : Fin 2 → ZMod 4) : Prop :=
  (u 0 = 1 ∧ u 1 ≠ 3) ∨ (u 1 = 1 ∧ u 0 ≠ 3)

lemma example55EdgePred_def (u : Fin 2 → ZMod 4) :
    example55EdgePred u = ((u 0 = 1 ∧ u 1 ≠ 3) ∨ (u 1 = 1 ∧ u 0 ≠ 3)) := rfl

@[grind =] theorem example55EdgePred_iff {u : Fin 2 → ZMod 4} :
    example55EdgePred u ↔ (u 0 = 1 ∧ u 1 ≠ 3) ∨ (u 1 = 1 ∧ u 0 ≠ 3) := .rfl

/-- Decidability of `example55EdgePred`. -/
instance instDecidablePredExample55EdgePred : DecidablePred example55EdgePred :=
  fun _ ↦ decidable_of_iff _ example55EdgePred_iff.symm

/-- Explicit enumeration of the `5` pairs satisfying `example55EdgePred`. -/
theorem example55EdgePred_iff_mem (u : Fin 2 → ZMod 4) :
    example55EdgePred u ↔
      (u 0 = 1 ∧ u 1 = 0) ∨ (u 0 = 1 ∧ u 1 = 1) ∨ (u 0 = 1 ∧ u 1 = 2) ∨
        (u 0 = 0 ∧ u 1 = 1) ∨ (u 0 = 2 ∧ u 1 = 1) := by
  revert u; rw [forall_zmodWord_iff_all]; decide

/-- The `5`-arc antinegasymmetric spanning subdigraph of `B_4(1)` generated by `example55EdgePred`.
-/
def example55BaseSubgraph : Digraph (Fin 1 → ZMod 4) :=
  wordSubdigraph 4 2 example55EdgePred

lemma example55BaseSubgraph_def :
    example55BaseSubgraph = wordSubdigraph 4 2 example55EdgePred := rfl

/-- `example55BaseSubgraph` is an antinegasymmetric, degree-balanced subgraph of `B_4(1)` with `5`
arcs, and its Lempel pullback in `B_4(2)` has `20` arcs. -/
theorem example55BaseSubgraph_properties :
    IsAntinegasymmetricSubgraph 4 1 example55BaseSubgraph ∧
      example55BaseSubgraph.IsBalanced ∧
      example55BaseSubgraph.arcCount = 5 ∧
      (lempelPullback 4 2 example55BaseSubgraph).arcCount = 20 := by
  have hanti : IsAntinegasymmetricSubgraph 4 1 example55BaseSubgraph := by
    rw [example55BaseSubgraph_def]
    refine (isAntinegasymmetricSubgraph_wordSubdigraph_iff
      (k := 4) (n := 2) (by decide) (by decide)).mpr ?_
    rw [forall_zmodWord_iff_all]; decide
  have hbal : example55BaseSubgraph.IsBalanced := by
    rw [Digraph.isBalanced_iff]; intro v
    rw [example55BaseSubgraph_def, inDegree_wordSubdigraph (by decide),
      outDegree_wordSubdigraph (by decide)]
    revert v; rw [forall_zmodWord_iff_all]; decide
  have harc : example55BaseSubgraph.arcCount = 5 := by
    rw [example55BaseSubgraph_def, arcCount_wordSubdigraph (by decide),
      card_filter_zmodWord_eq_countP]
    decide
  refine ⟨hanti, hbal, harc, ?_⟩
  have hle : example55BaseSubgraph ≤ zmodDeBruijnDigraph 4 1 := by
    rw [example55BaseSubgraph_def]; exact wordSubdigraph_le_zmodDeBruijnDigraph 4 2 _
  rw [arcCount_lempelPullback (k := 4) (n := 2) (by decide) hle, harc]

/-- Explicit five-family characterization of the `20` directed arcs of
`lempelPullback 4 2 example55BaseSubgraph`:
`{(c, c + 1, c + 1), (c, c + 1, c + 2), (c, c + 1, c + 3), (c, c, c + 1), (c, c + 2, c + 3)}`. -/
theorem example55Pullback_iff_mem (a : Fin 3 → ZMod 4) :
    (lempelPullback 4 2 example55BaseSubgraph).Adj (wordPrefix a) (wordSuffix a) ↔
      ∃ c : ZMod 4,
        a = ![c, c + 1, c + 1] ∨ a = ![c, c + 1, c + 2] ∨ a = ![c, c + 1, c + 3] ∨
          a = ![c, c, c + 1] ∨ a = ![c, c + 2, c + 3] := by
  rw [example55BaseSubgraph_def, lempelPullback_wordSubdigraph (by decide),
    wordSubdigraph_adj_wordPrefix_wordSuffix_iff (by decide)]
  revert a; rw [forall_zmodWord_iff_all]; decide

/-- Single-period list `[0,0,1,1,2,0,1,2,2,3,0,1,3,0,2,3,1,2,3,3]` for the quaternary order-`3`
orientable sequence of period `20`. -/
def example55Period : List (ZMod 4) :=
  [0, 0, 1, 1, 2, 0, 1, 2, 2, 3, 0, 1, 3, 0, 2, 3, 1, 2, 3, 3]

/-- Bi-infinite `20`-periodic quaternary sequence extending `example55Period`. -/
def example55Seq (i : ℤ) : ZMod 4 :=
  example55Period.getD (i % 20).natAbs 0

lemma example55Seq_def (i : ℤ) :
    example55Seq i = example55Period.getD (i % 20).natAbs 0 := rfl

/-- `example55Seq` is a `4`-ary orientable sequence of order `3` and period `20` whose
edge-subgraph equals `lempelPullback 4 2 example55BaseSubgraph`. -/
theorem isOrientableSequence_and_edgeSubgraph_example55Seq :
    IsOrientableSequence 4 3 20 example55Seq ∧
      edgeSubgraph 3 example55Seq = lempelPullback 4 2 example55BaseSubgraph := by
  obtain ⟨hanti_base, _, _, harc_pull⟩ := example55BaseSubgraph_properties
  have hpull_eq : lempelPullback 4 2 example55BaseSubgraph =
      wordSubdigraph 4 3 (fun a ↦ example55EdgePred (lempelDiff a)) := by
    rw [example55BaseSubgraph_def, lempelPullback_wordSubdigraph (by decide)]
  have hanti_pull : IsAntisymmetricSubgraph 4 2
      (wordSubdigraph 4 3 (fun a ↦ example55EdgePred (lempelDiff a))) := by
    rw [← hpull_eq]; exact isAntisymmetricSubgraph_lempelPullback hanti_base
  have harc_word : (wordSubdigraph 4 3 (fun a ↦ example55EdgePred (lempelDiff a))).arcCount =
      20 := by
    rwa [← hpull_eq]
  have hper : Periodic example55Seq 20 := fun i ↦ by
    simp only [example55Seq_def, Int.add_emod_right]
  rw [hpull_eq]
  exact isOrientableSequence_and_edgeSubgraph_of_periodic_witness
    (by decide) (by decide) (by decide) hper hanti_pull harc_word (by decide) (by decide)

/-- `example55Seq` is a `4`-ary orientable sequence of order `3` and period `20`. -/
theorem isOrientableSequence_example55Seq :
    IsOrientableSequence 4 3 20 example55Seq :=
  isOrientableSequence_and_edgeSubgraph_example55Seq.1

/-- The edge-subgraph of `example55Seq` is `lempelPullback 4 2 example55BaseSubgraph`. -/
theorem edgeSubgraph_example55Seq :
    edgeSubgraph 3 example55Seq = lempelPullback 4 2 example55BaseSubgraph :=
  isOrientableSequence_and_edgeSubgraph_example55Seq.2

end Example55

end Papers.arxiv_2507_02526
