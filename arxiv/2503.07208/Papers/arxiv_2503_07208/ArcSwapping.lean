module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Lawqueen Kanesh, Madhumita
   Kundu, Daniel Lokshtanov, Saket Saurabh, "A Quadratic Vertex Kernel and a Subexponential
   Algorithm for Subset-FAST", arXiv:2503.07208 (v1), https://arxiv.org/abs/2503.07208v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07208.RelevantVertices

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.3: Arc Swapping Lemma and Linear Bound on Relevant Vertices

This module formalizes Section 5.3 (*Linear Bound on the Number of Relevant Vertices*,
`main.tex:1261-1352`) of Jana, Kanesh, Kundu, Lokshtanov, and Saurabh (`arXiv:2503.07208v1`)
under standard Lean axioms:

1. **Single arc-swap algebra and subset-degree updates** (`arcSwap`, `applyArcSwaps`,
   `isTournament_arcSwap`, `eqvCls_arcSwap_eq`, `isTerminalConsistent_arcSwap_iff`).
2. **Lemma 35 — Arc Swapping Lemma** (`\label{lem:swapping_lemma}`, `main.tex:1293-1320`):
   `arc_swapping_sound` and `arc_swapping_sound_of_mem_relevantVertices`.
3. **Linear Upper Bound `2 * k + 2` on `Z_Relevant`**
   (`\label{lem-upper-bound-relevant}`, `main.tex:1327-1340`):
   computable two-phase swap procedure (`swapReduceRelevantOnList`, `swapReduceRelevant`,
   `swapReduceRelevant_spec`) and `[Finite V]` existence (`exists_arcSwapped_relevantVertices_le`).

## Main declarations

- `Papers.arxiv_2503_07208.arcSwap`, `Papers.arxiv_2503_07208.applyArcSwaps`,
  `Papers.arxiv_2503_07208.arc_swapping_sound`,
  `Papers.arxiv_2503_07208.arc_swapping_sound_of_mem_relevantVertices`
- `Papers.arxiv_2503_07208.swapReduceRelevant`,
  `Papers.arxiv_2503_07208.swapReduceRelevant_spec`,
  `Papers.arxiv_2503_07208.exists_arcSwapped_relevantVertices_le`

## Source correspondence

- `main.tex` (`arXiv:2503.07208v1`, lines 1261–1352):
  `\label{lem:swapping_lemma}`, `\label{lem-upper-bound-relevant}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2503_07208

open Finset Function Relation

local instance instDecidableRelDigraphReverseAdj {V : Type*} (D : Digraph V) [DecidableRel D.Adj] :
    DecidableRel D.reverse.Adj := fun u v ↦ inferInstanceAs (Decidable (D.Adj v u))

/-! ### 1. Single Arc-Swap Operation, Degree Updates, and Invariants -/

@[expose] public section

section ArcSwapAlgebra
variable {V : Type*}

/-- Single arc-swap operation `T ⊛ {(z, p), (q, z)}` (`main.tex:1294`). -/
def arcSwap (T : Digraph V) (z p q : V) : Digraph V := reverseArcs T {(z, p), (q, z)}

lemma arcSwap_def (T : Digraph V) (z p q : V) :
    arcSwap T z p q = reverseArcs T {(z, p), (q, z)} := rfl

@[simp, grind =] theorem arcSwap_adj (T : Digraph V) (z p q u v : V) :
    (arcSwap T z p q).Adj u v ↔ (T.Adj u v ∨ (v, u) = (z, p) ∨ (v, u) = (q, z)) ∧
      ¬ ((u, v) = (z, p) ∨ (u, v) = (q, z)) := by simp [arcSwap_def, reverseArcs_adj]

/-- Decidability of adjacency in `arcSwap T z p q`. -/
instance instDecidableRelArcSwapAdj [DecidableEq V] (T : Digraph V) [DecidableRel T.Adj]
    (z p q : V) : DecidableRel (arcSwap T z p q).Adj := fun u v ↦
  decidable_of_iff _ (arcSwap_adj T z p q u v).symm

/-- Sequential application of a list of arc-swap triples `(z, p, q)`. -/
def applyArcSwaps (T : Digraph V) : List (V × V × V) → Digraph V
  | [] => T
  | (z, p, q) :: rest => applyArcSwaps (arcSwap T z p q) rest

@[simp] theorem applyArcSwaps_nil (T : Digraph V) : applyArcSwaps T [] = T := rfl

@[simp] theorem applyArcSwaps_cons (T : Digraph V) (z p q : V) (rest : List (V × V × V)) :
    applyArcSwaps T ((z, p, q) :: rest) = applyArcSwaps (arcSwap T z p q) rest := rfl

@[simp] theorem applyArcSwaps_append (T : Digraph V) (L₁ L₂ : List (V × V × V)) :
    applyArcSwaps T (L₁ ++ L₂) = applyArcSwaps (applyArcSwaps T L₁) L₂ := by
  induction L₁ generalizing T with
  | nil => rfl
  | cons s rest ih => rcases s with ⟨z, p, q⟩; exact ih (arcSwap T z p q)

/-- Decidability of adjacency in `applyArcSwaps T swaps`. -/
instance instDecidableRelApplyArcSwapsAdj [DecidableEq V] (T : Digraph V) [DecidableRel T.Adj] :
    ∀ swaps : List (V × V × V), DecidableRel (applyArcSwaps T swaps).Adj
  | [] => inferInstanceAs (DecidableRel T.Adj)
  | (z, p, q) :: rest => instDecidableRelApplyArcSwapsAdj (arcSwap T z p q) rest

@[simp] theorem reverse_arcSwap (T : Digraph V) (z p q : V) :
    (arcSwap T z p q).reverse = arcSwap T.reverse z q p := by
  ext u v; simp only [Digraph.reverse_adj, arcSwap_adj, Prod.mk.injEq]; tauto

private lemma swap_distinct {T : Digraph V} (hT : T.IsOriented) {z p q : V}
    (hzp : T.Adj z p) (hqz : T.Adj q z) : z ≠ p ∧ q ≠ z ∧ p ≠ q :=
  ⟨hT.isLoopless.ne_of_adj hzp, hT.isLoopless.ne_of_adj hqz,
    fun hpq ↦ hT.not_adj_symm hzp (by rwa [hpq])⟩

private lemma swap_pair_subset_arcSet {T : Digraph V} {z p q : V}
    (hzp : T.Adj z p) (hqz : T.Adj q z) : ({(z, p), (q, z)} : Set (V × V)) ⊆ T.arcSet := by
  rintro _ (rfl | rfl) <;> assumption

/-- Reversing `{(z, p), (q, z)} ⊆ T.arcSet` in a tournament `T` yields a tournament. -/
theorem isTournament_arcSwap {T : Digraph V} (hT : T.IsTournament) {z p q : V}
    (hzp : T.Adj z p) (hqz : T.Adj q z) : (arcSwap T z p q).IsTournament :=
  isTournament_reverseArcs hT (swap_pair_subset_arcSet hzp hqz)

/-- Swapping `(z, p)` and `(q, z)` yields `(p, z)` and `(z, q)`, cancelling with `(z, q, p)`. -/
theorem arcSwap_adj_and_cancel {T : Digraph V} (hT : T.IsOriented) {z p q : V}
    (hzp : T.Adj z p) (hqz : T.Adj q z) :
    (arcSwap T z p q).Adj p z ∧ (arcSwap T z p q).Adj z q ∧
      arcSwap (arcSwap T z p q) z q p = T := by
  obtain ⟨hzp_ne, hqz_ne, hpq_ne⟩ := swap_distinct hT hzp hqz
  refine ⟨by simp [arcSwap_adj, hzp_ne.symm, hpq_ne],
    by simp [arcSwap_adj, hqz_ne.symm, hpq_ne.symm], ?_⟩
  have hrev : revArcSet ({(z, p), (q, z)} : Set (V × V)) = {(z, q), (p, z)} := by
    ext ⟨u, v⟩; simp only [mem_revArcSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq]; tauto
  rw [arcSwap_def, arcSwap_def, ← hrev]
  exact reverseArcs_revArcSet_cancel hT (swap_pair_subset_arcSet hzp hqz)

theorem arcSwap_adj_iff_of_not_touch {T : Digraph V} {z p q u v : V}
    (h1 : (u, v) ≠ (z, p)) (h2 : (u, v) ≠ (q, z)) (h3 : (v, u) ≠ (z, p)) (h4 : (v, u) ≠ (q, z)) :
    (arcSwap T z p q).Adj u v ↔ T.Adj u v := by simp [arcSwap_adj, h1, h2, h3, h4]

/-- Any arc incident to `S` is untouched when `z, p, q ∉ S`. -/
theorem arcSwap_adj_iff_of_mem_S {T : Digraph V} {S : Set V} {z p q u v : V}
    (hz : z ∉ S) (hp : p ∉ S) (hq : q ∉ S) (hS : u ∈ S ∨ v ∈ S) :
    (arcSwap T z p q).Adj u v ↔ T.Adj u v := by
  refine arcSwap_adj_iff_of_not_touch ?_ ?_ ?_ ?_ <;> rintro heq <;>
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩ <;> rcases hS with h | h <;> exact absurd h ‹_›

/-- `typeTS` is preserved for every vertex when `z, p, q ∉ S`. -/
theorem typeTS_arcSwap_eq (T : Digraph V) {S : Set V} {z p q : V}
    (hz : z ∉ S) (hp : p ∉ S) (hq : q ∉ S) (v : V) :
    typeTS (arcSwap T z p q) S v = typeTS T S v := by
  ext s; exact and_congr_right fun hs ↦ arcSwap_adj_iff_of_mem_S hz hp hq (.inl hs)

/-- Every equivalence class `eqvCls` is preserved when `z, p, q ∉ S`. -/
theorem eqvCls_arcSwap_eq (T : Digraph V) {S : Set V} {z p q : V}
    (hz : z ∉ S) (hp : p ∉ S) (hq : q ∉ S) (X : Set V) :
    eqvCls (arcSwap T z p q) S X = eqvCls T S X := by
  ext v; simp [mem_eqvCls_iff, typeTS_arcSwap_eq T hz hp hq v]

/-- For `x ≠ p, q` and `p, q ∈ B`, `inDegIn` within `B` is invariant under `arcSwap T z p q`. -/
theorem inDegIn_arcSwap_eq_of_ne [Finite V] {T : Digraph V} (hT : T.IsOriented) {B : Set V}
    {z p q x : V} (hzp : T.Adj z p) (hqz : T.Adj q z) (hpB : p ∈ B) (hqB : q ∈ B)
    (hxp : x ≠ p) (hxq : x ≠ q) :
    inDegIn (arcSwap T z p q) B x = inDegIn T B x := by
  obtain ⟨hzp_ne, hqz_ne, hpq_ne⟩ := swap_distinct hT hzp hqz
  rcases eq_or_ne x z with hxz | hxz
  · rw [hxz]
    have hset : B ∩ (arcSwap T z p q).inNeighborSet z =
        insert p ((B ∩ T.inNeighborSet z) \ {q}) := by
      ext b; simp only [Set.mem_inter_iff, Digraph.mem_inNeighborSet_iff, arcSwap_adj,
        Prod.mk.injEq, true_and, and_true, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hbB, hbz | rfl | ⟨hzq, -⟩, hnot⟩
        exacts [.inr ⟨⟨hbB, hbz⟩, fun hbq ↦ hnot (.inr hbq)⟩, .inl rfl, absurd hzq.symm hqz_ne]
      · rintro (rfl | ⟨⟨hbB, hbz⟩, hbq⟩)
        exacts [⟨hpB, .inr (.inl rfl), fun h ↦ h.elim (fun h1 ↦ hzp_ne h1.2) hpq_ne⟩,
          ⟨hbB, .inl hbz, fun h ↦ h.elim (fun h1 ↦ hzp_ne h1.2) hbq⟩]
    have hp_not : p ∉ (B ∩ T.inNeighborSet z) \ {q} :=
      fun ⟨⟨_, hpz⟩, _⟩ ↦ hT.not_adj_symm hzp hpz
    rw [inDegIn_def, inDegIn_def, hset, Set.ncard_insert_of_notMem hp_not]
    exact Set.ncard_sdiff_singleton_add_one ⟨hqB, hqz⟩
  · rw [inDegIn_def, inDegIn_def]; congr 1; ext b
    exact and_congr_right fun _ ↦ arcSwap_adj_iff_of_not_touch
      (fun h ↦ hxp (Prod.mk.inj h).2) (fun h ↦ hxz (Prod.mk.inj h).2)
      (fun h ↦ hxz (Prod.mk.inj h).1) (fun h ↦ hxq (Prod.mk.inj h).1)

theorem outDegIn_arcSwap_eq_of_ne [Finite V] {T : Digraph V} (hT : T.IsOriented) {B : Set V}
    {z p q x : V} (hzp : T.Adj z p) (hqz : T.Adj q z) (hpB : p ∈ B) (hqB : q ∈ B)
    (hxp : x ≠ p) (hxq : x ≠ q) :
    outDegIn (arcSwap T z p q) B x = outDegIn T B x := by
  rw [← inDegIn_reverse, reverse_arcSwap, ← inDegIn_reverse T]
  exact inDegIn_arcSwap_eq_of_ne (Digraph.isOriented_reverse_iff.mpr hT) hqz hzp hqB hpB hxq hxp

/-- When `p, q ∈ B` and `z ∉ B`, `inDegIn` and `outDegIn` in `B` are unchanged at every `v : V`. -/
theorem inDegIn_arcSwap_of_notMem [Finite V] {T : Digraph V} (hT : T.IsOriented) {B : Set V}
    {z p q : V} (hzp : T.Adj z p) (hqz : T.Adj q z) (hpB : p ∈ B) (hqB : q ∈ B) (hzB : z ∉ B)
    (v : V) : inDegIn (arcSwap T z p q) B v = inDegIn T B v := by
  rcases eq_or_ne v z with hvz | hvz
  · subst hvz
    exact inDegIn_arcSwap_eq_of_ne hT hzp hqz hpB hqB
      (fun h ↦ hzB (by rwa [h])) (fun h ↦ hzB (by rwa [h]))
  · rw [inDegIn_def, inDegIn_def]; congr 1; ext b
    exact and_congr_right fun hbB ↦ arcSwap_adj_iff_of_not_touch
      (fun h ↦ hzB (by rw [← (Prod.mk.inj h).1]; exact hbB)) (fun h ↦ hvz (Prod.mk.inj h).2)
      (fun h ↦ hvz (Prod.mk.inj h).1) (fun h ↦ hzB (by rw [← (Prod.mk.inj h).2]; exact hbB))

theorem outDegIn_arcSwap_of_notMem [Finite V] {T : Digraph V} (hT : T.IsOriented) {B : Set V}
    {z p q : V} (hzp : T.Adj z p) (hqz : T.Adj q z) (hpB : p ∈ B) (hqB : q ∈ B) (hzB : z ∉ B)
    (v : V) : outDegIn (arcSwap T z p q) B v = outDegIn T B v := by
  rw [← inDegIn_reverse, reverse_arcSwap, ← inDegIn_reverse T]
  exact inDegIn_arcSwap_of_notMem (Digraph.isOriented_reverse_iff.mpr hT) hqz hzp hqB hpB hzB v

/-- When `p, q, z ∈ B`, `inDegIn` in `B` at `p` decreases by `1` and at `q` increases by `1`. -/
theorem inDegIn_arcSwap_of_mem_left [Finite V] {T : Digraph V} (hT : T.IsOriented) {B : Set V}
    {z p q : V} (hzp : T.Adj z p) (hqz : T.Adj q z) (hzB : z ∈ B) :
    inDegIn (arcSwap T z p q) B p + 1 = inDegIn T B p := by
  obtain ⟨hzp_ne, _, hpq_ne⟩ := swap_distinct hT hzp hqz
  have hset : B ∩ (arcSwap T z p q).inNeighborSet p = (B ∩ T.inNeighborSet p) \ {z} := by
    ext b; simp only [Set.mem_inter_iff, Digraph.mem_inNeighborSet_iff, arcSwap_adj, Prod.mk.injEq,
      and_true, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hbB, hbp | ⟨h1, -⟩ | ⟨h1, -⟩, hnot⟩
      exacts [⟨⟨hbB, hbp⟩, fun hbz ↦ hnot (.inl hbz)⟩, absurd h1.symm hzp_ne, absurd h1 hpq_ne]
    · rintro ⟨⟨hbB, hbp⟩, hbz⟩
      exact ⟨hbB, .inl hbp, fun h ↦ h.elim hbz fun h2 ↦ hzp_ne h2.2.symm⟩
  rw [inDegIn_def, inDegIn_def, hset]
  exact Set.ncard_sdiff_singleton_add_one ⟨hzB, hzp⟩

theorem inDegIn_arcSwap_of_mem_right [Finite V] {T : Digraph V} (hT : T.IsOriented) {B : Set V}
    {z p q : V} (hzp : T.Adj z p) (hqz : T.Adj q z) (hzB : z ∈ B) :
    inDegIn (arcSwap T z p q) B q = inDegIn T B q + 1 := by
  obtain ⟨_, hqz_ne, hpq_ne⟩ := swap_distinct hT hzp hqz
  have hset : B ∩ (arcSwap T z p q).inNeighborSet q = insert z (B ∩ T.inNeighborSet q) := by
    ext b; simp only [Set.mem_inter_iff, Digraph.mem_inNeighborSet_iff, arcSwap_adj, Prod.mk.injEq,
      true_and, Set.mem_insert_iff]
    constructor
    · rintro ⟨hbB, hbq | ⟨h1, -⟩ | rfl, -⟩
      exacts [.inr ⟨hbB, hbq⟩, absurd h1 hqz_ne, .inl rfl]
    · rintro (rfl | ⟨hbB, hbq⟩)
      exacts [⟨hzB, .inr (.inr rfl),
        fun h ↦ h.elim (fun h1 ↦ hpq_ne h1.2.symm) (fun h2 ↦ hqz_ne h2.2)⟩,
        ⟨hbB, .inl hbq, fun h ↦ h.elim (fun h1 ↦ hpq_ne h1.2.symm) (fun h2 ↦ hqz_ne h2.2)⟩]
  have hz_not : z ∉ B ∩ T.inNeighborSet q := fun h ↦ hT.not_adj_symm hqz h.2
  rw [inDegIn_def, inDegIn_def, hset, Set.ncard_insert_of_notMem hz_not]

theorem outDegIn_arcSwap_of_mem_left [Finite V] {T : Digraph V} (hT : T.IsOriented) {B : Set V}
    {z p q : V} (hzp : T.Adj z p) (hqz : T.Adj q z) (hzB : z ∈ B) :
    outDegIn (arcSwap T z p q) B p = outDegIn T B p + 1 := by
  rw [← inDegIn_reverse, reverse_arcSwap, ← inDegIn_reverse T]
  exact inDegIn_arcSwap_of_mem_right (Digraph.isOriented_reverse_iff.mpr hT) hqz hzp hzB

theorem outDegIn_arcSwap_of_mem_right [Finite V] {T : Digraph V} (hT : T.IsOriented) {B : Set V}
    {z p q : V} (hzp : T.Adj z p) (hqz : T.Adj q z) (hzB : z ∈ B) :
    outDegIn (arcSwap T z p q) B q + 1 = outDegIn T B q := by
  rw [← inDegIn_reverse, reverse_arcSwap, ← inDegIn_reverse T]
  exact inDegIn_arcSwap_of_mem_left (Digraph.isOriented_reverse_iff.mpr hT) hqz hzp hzB

/-- `IsTerminalConsistent` is preserved under `arcSwap T z p q` for `z ∉ S` and `p, q ∈ eqvCls`. -/
theorem isTerminalConsistent_arcSwap_iff [Finite V] {T : Digraph V} (hT : T.IsOriented)
    {S S₁ : Set V} {k : ℤ} (hS₁ : S₁ ⊆ S) {z p q : V} (hz : z ∉ S)
    (hp : p ∈ eqvCls T S S₁) (hq : q ∈ eqvCls T S S₁) (hzp : T.Adj z p) (hqz : T.Adj q z) :
    IsTerminalConsistent (arcSwap T z p q) S S₁ k ↔ IsTerminalConsistent T S S₁ k := by
  have heqv := eqvCls_arcSwap_eq T hz hp.1 hq.1 S₁
  simp only [isTerminalConsistent_def, heqv]
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact forall₂_congr fun s₁ hs₁ ↦ forall₂_congr fun _ _ ↦
      not_congr (arcSwap_adj_iff_of_mem_S hz hp.1 hq.1 (.inr (hS₁ hs₁)))
  · refine forall₂_congr fun r hr ↦ forall₂_congr fun s₁ hs₁ ↦
      imp_congr (arcSwap_adj_iff_of_mem_S hz hp.1 hq.1 (.inr (hS₁ hs₁))) ?_
    rw [inDegIn_arcSwap_eq_of_ne hT hzp hqz hp hq
      (fun h ↦ (mem_remVertices_iff.mp hr).2 (by rwa [h]))
      (fun h ↦ (mem_remVertices_iff.mp hr).2 (by rwa [h]))]
  · refine forall₂_congr fun r hr ↦ forall₂_congr fun s₂ hs₂ ↦
      imp_congr (arcSwap_adj_iff_of_mem_S hz hp.1 hq.1 (.inl hs₂.1)) ?_
    rw [outDegIn_arcSwap_eq_of_ne hT hzp hqz hp hq
      (fun h ↦ (mem_remVertices_iff.mp hr).2 (by rwa [h]))
      (fun h ↦ (mem_remVertices_iff.mp hr).2 (by rwa [h]))]

end ArcSwapAlgebra

/-! ### 2. Lemma 35: Arc Swapping Lemma (`lem:swapping_lemma`) -/

section ArcSwappingLemma
variable {V : Type*}

private lemma isSureArc_left_of_inDegIn_ge [Finite V] {T : Digraph V} (hT : T.IsOriented)
    {S S₁ : Set V} {k : ℤ} (hS₁ : S₁ ⊆ S) {s₁ x : V} (hs₁ : s₁ ∈ S₁)
    (hx : x ∈ eqvCls T S S₁) (hdeg : k ≤ (inDegIn T (eqvCls T S S₁) x : ℤ)) :
    IsSureArc T S k (s₁, x) :=
  isSureArc_of_two_step_witnesses hT (adj_of_mem_eqvCls_of_mem hx hs₁)
    (Set.toFinite (eqvCls T S S₁ ∩ T.inNeighborSet x)) (inDegIn_def T _ x ▸ hdeg)
    fun _ hw ↦ ⟨adj_of_mem_eqvCls_of_mem hw.1 hs₁, hw.2, .inl (hS₁ hs₁)⟩

private lemma isSureArc_right_of_outDegIn_ge [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S S₁ : Set V} {k : ℤ} {s₂ x : V} (hs₂ : s₂ ∈ S \ S₁)
    (hx : x ∈ eqvCls T S S₁) (hdeg : k ≤ (outDegIn T (eqvCls T S S₁) x : ℤ)) :
    IsSureArc T S k (x, s₂) :=
  isSureArc_of_two_step_witnesses hT.isOriented (adj_of_mem_eqvCls_of_mem_sdiff hT hx hs₂)
    (Set.toFinite (eqvCls T S S₁ ∩ T.outNeighborSet x)) (outDegIn_def T _ x ▸ hdeg)
    fun _ hw ↦ ⟨hw.2, adj_of_mem_eqvCls_of_mem_sdiff hT hw.1 hs₂, .inr (.inl hs₂.1)⟩

/-- Rotating a cyclic triangle containing `s` places `s` first. -/
theorem unpack_isSTriangle {D : Digraph V} {S Δ : Set V} (hΔ : IsSTriangle D S Δ) :
    ∃ s a b : V, s ∈ S ∧ s ≠ a ∧ a ≠ b ∧ s ≠ b ∧ D.Adj s a ∧ D.Adj a b ∧ D.Adj b s := by
  obtain ⟨⟨u, v, w, huv, hvw, huw, rfl, h1, h2, h3⟩, s, hsΔ, hsS⟩ := hΔ
  rcases hsΔ with rfl | rfl | rfl
  exacts [⟨s, v, w, hsS, huv, hvw, huw, h1, h2, h3⟩,
    ⟨s, w, u, hsS, hvw, huw.symm, huv.symm, h2, h3, h1⟩,
    ⟨s, u, v, hsS, huw.symm, huv, hvw.symm, h3, h1, h2⟩]

private lemma mk_isSTriangle {D : Digraph V} {S : Set V} {s a b : V} (hs : s ∈ S)
    (hsa_ne : s ≠ a) (hab_ne : a ≠ b) (hsb_ne : s ≠ b)
    (hsa : D.Adj s a) (hab : D.Adj a b) (hbs : D.Adj b s) :
    ∃ Δ : Set V, IsSTriangle D S Δ :=
  ⟨{s, a, b}, ⟨s, a, b, hsa_ne, hab_ne, hsb_ne, rfl, hsa, hab, hbs⟩, s, by simp, hs⟩

private lemma isSubsetFASTRevYes_swap_one_hit {T : Digraph V} (hT : T.IsOriented)
    {S : Set V} {k : ℤ} {F : Set (V × V)} (hFfin : F.Finite) (hFk : (F.ncard : ℤ) ≤ k)
    (hFsub : F ⊆ T.arcSet) (hFacyc : IsSAcyclic (reverseArcs T F) S) {a b c d : V}
    (hab : T.Adj a b) (hcd : T.Adj c d) (habF : (a, b) ∈ F) (hcdF : (c, d) ∉ F) :
    IsSubsetFASTRevYes (reverseArcs T {(a, b), (c, d)}) S k := by
  have hab_ne := hT.isLoopless.ne_of_adj hab
  have hcd_ne := hT.isLoopless.ne_of_adj hcd
  have hnot_baF : (b, a) ∉ F := fun h ↦ hT.not_adj_symm hab (hFsub h)
  have hnot_dcF : (d, c) ∉ F := fun h ↦ hT.not_adj_symm hcd (hFsub h)
  have hab_dc_ne : (a, b) ≠ (d, c) := fun h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2] at hab; exact hT.not_adj_symm hcd hab
  have hab_cd_ne : (a, b) ≠ (c, d) := fun h ↦ hcdF (by rwa [← h])
  have hba_ab : (b, a) ≠ (a, b) := fun h ↦ hab_ne (Prod.mk.inj h).2
  have hba_cd : (b, a) ≠ (c, d) :=
    fun h ↦ hab_dc_ne (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
  have hba_dc : (b, a) ≠ (d, c) :=
    fun h ↦ hab_cd_ne (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
  have hdc_cd : (d, c) ≠ (c, d) := fun h ↦ hcd_ne (Prod.mk.inj h).2
  let T' := reverseArcs T {(a, b), (c, d)}
  let F' := insert (d, c) (F \ {(a, b)})
  have hF'sub : F' ⊆ T'.arcSet := by
    rintro ⟨u, v⟩ (heq | ⟨huvF, hne⟩)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨.inr (.inr rfl), fun h ↦ h.elim (fun h1 ↦ hab_dc_ne h1.symm) hdc_cd⟩
    · exact ⟨.inl (hFsub huvF), fun h ↦ h.elim hne fun h2 ↦ hcdF (by rwa [← h2])⟩
  have hcard : F'.ncard = F.ncard := by
    have hnot_mem : (d, c) ∉ F \ {(a, b)} := fun h ↦ hnot_dcF h.1
    rw [Set.ncard_insert_of_notMem hnot_mem hFfin.sdiff,
      Set.ncard_sdiff_singleton_add_one habF hFfin]
  have hrev_eq : reverseArcs T' F' = reverseArcs T F := by
    ext u v
    by_cases h1 : (u, v) = (a, b)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      exact iff_of_false
        (fun ⟨h, _⟩ ↦ h.elim (fun ht ↦ ht.2 (.inl rfl))
          (fun hf ↦ hf.elim hba_dc fun hf' ↦ hnot_baF hf'.1))
        (fun ⟨_, h⟩ ↦ h habF)
    · by_cases h2 : (u, v) = (b, a)
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact iff_of_true
          ⟨.inl ⟨.inr (.inl rfl), fun h ↦ h.elim hba_ab hba_cd⟩,
            fun h ↦ h.elim hba_dc fun hf' ↦ hnot_baF hf'.1⟩
          ⟨.inr habF, hnot_baF⟩
      · by_cases h3 : (u, v) = (c, d)
        · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
          exact iff_of_true
            ⟨.inr (.inl rfl), fun h ↦ h.elim hdc_cd.symm fun hf' ↦ hcdF hf'.1⟩
            ⟨.inl hcd, hcdF⟩
        · by_cases h4 : (u, v) = (d, c)
          · rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩
            exact iff_of_false (fun ⟨_, h⟩ ↦ h (.inl rfl))
              (fun ⟨h, _⟩ ↦ h.elim (hT.not_adj_symm hcd) hcdF)
          · have r1 : (v, u) ≠ (a, b) := fun h ↦ h2 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
            have r3 : (v, u) ≠ (c, d) := fun h ↦ h4 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
            have r4 : (v, u) ≠ (d, c) := fun h ↦ h3 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
            simp [T', F', reverseArcs_adj, h1, h3, h4, r1, r3, r4]
  exact ⟨F', hFfin.sdiff.insert _, by omega, hF'sub, hrev_eq ▸ hFacyc⟩

private lemma isSubsetFASTRevYes_arcSwap_of_deg_ge [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {S S₁ : Set V} {k : ℤ} (hS₁ : S₁ ⊆ S) {z p q : V}
    (hz : z ∉ S) (hp : p ∈ eqvCls T S S₁) (hq : q ∈ eqvCls T S S₁)
    (hzp : T.Adj z p) (hqz : T.Adj q z)
    (hp_out : k ≤ (outDegIn T (eqvCls T S S₁) p : ℤ))
    (hq_in : k ≤ (inDegIn T (eqvCls T S S₁) q : ℤ))
    (hyes : IsSubsetFASTRevYes T S k) :
    IsSubsetFASTRevYes (arcSwap T z p q) S k := by
  obtain ⟨hzp_ne, hqz_ne, _⟩ := swap_distinct hT.isOriented hzp hqz
  obtain ⟨F, hFfin, hFk, hFsub, hFacyc⟩ := hyes
  let P : Set (V × V) := {(z, p), (q, z)}
  let T' := arcSwap T z p q
  have hPsub : P ⊆ T.arcSet := swap_pair_subset_arcSet hzp hqz
  have hnot_pzF : (p, z) ∉ F := fun h ↦ hT.isOriented.not_adj_symm hzp (hFsub h)
  have hnot_zqF : (z, q) ∉ F := fun h ↦ hT.isOriented.not_adj_symm hqz (hFsub h)
  by_cases hzpF : (z, p) ∈ F
  · by_cases hqzF : (q, z) ∈ F
    · let F' := F \ P
      have hF'sub : F' ⊆ T'.arcSet := fun ⟨u, v⟩ ⟨huvF, huvP⟩ ↦ ⟨.inl (hFsub huvF), huvP⟩
      have hdisj' : Disjoint (revArcSet P) F' := by
        refine Set.disjoint_left.mpr fun ⟨u, v⟩ huv ⟨huvF, _⟩ ↦ ?_
        rcases huv with h1 | h2 <;> rcases Prod.mk.inj ‹_› with ⟨rfl, rfl⟩
        exacts [hnot_pzF huvF, hnot_zqF huvF]
      have hPF : P ∪ F' = F := Set.union_sdiff_cancel (by rintro _ (rfl | rfl) <;> assumption)
      have hrev_eq : reverseArcs T' F' = reverseArcs T F := by
        dsimp only [T']
        rw [arcSwap_def, reverseArcs_reverseArcs_of_disjoint hT.isOriented hPsub hF'sub hdisj', hPF]
      have hle : F'.ncard ≤ F.ncard := Set.ncard_le_ncard Set.sdiff_subset hFfin
      exact ⟨F', hFfin.sdiff, by omega, hF'sub, hrev_eq ▸ hFacyc⟩
    · exact isSubsetFASTRevYes_swap_one_hit hT.isOriented hFfin hFk hFsub hFacyc hzp hqz hzpF hqzF
  · by_cases hqzF : (q, z) ∈ F
    · rw [arcSwap_def, Set.pair_comm]
      exact isSubsetFASTRevYes_swap_one_hit hT.isOriented hFfin hFk hFsub hFacyc hqz hzp hqzF hzpF
    · have hFT' : F ⊆ T'.arcSet := fun ⟨u, v⟩ huvF ↦
        ⟨.inl (hFsub huvF),
          fun h ↦ h.elim (fun h1 ↦ hzpF (by rwa [← h1])) (fun h2 ↦ hqzF (by rwa [← h2]))⟩
      have hT' : T'.IsTournament := isTournament_arcSwap hT hzp hqz
      have hTF : (reverseArcs T F).IsTournament := isTournament_reverseArcs hT hFsub
      have hT'F : (reverseArcs T' F).IsTournament := isTournament_reverseArcs hT' hFT'
      refine ⟨F, hFfin, hFk, hFT', (isSAcyclic_iff_not_exists_isSTriangle hT'F).mpr ?_⟩
      rintro ⟨Δ, hΔ⟩
      obtain ⟨s, a, b, hsS, hsa_ne, hab_ne, hsb_ne, hsa', hab', hbs'⟩ := unpack_isSTriangle hΔ
      have hsa : (reverseArcs T F).Adj s a :=
        ⟨hsa'.1.imp_left fun h ↦ (arcSwap_adj_iff_of_mem_S hz hp.1 hq.1 (.inl hsS)).mp h, hsa'.2⟩
      have hbs : (reverseArcs T F).Adj b s :=
        ⟨hbs'.1.imp_left fun h ↦ (arcSwap_adj_iff_of_mem_S hz hp.1 hq.1 (.inr hsS)).mp h, hbs'.2⟩
      have hno_tri := (isSAcyclic_iff_not_exists_isSTriangle hTF).mp hFacyc
      by_cases hab : (reverseArcs T F).Adj a b
      · exact hno_tri (mk_isSTriangle hsS hsa_ne hab_ne hsb_ne hsa hab hbs)
      · have hextra : (a = p ∧ b = z) ∨ (a = z ∧ b = q) := by
          simp only [reverseArcs_adj, T', arcSwap_adj, Prod.mk.injEq] at hab' hab
          rcases hab'.1 with (⟨habT | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩) | hbaF
          exacts [(hab ⟨.inl habT, hab'.2⟩).elim, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩,
            (hab ⟨.inr hbaF, hab'.2⟩).elim]
        rcases hextra with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hsS₁ : s ∈ S₁ := by
            by_contra hsnot
            have hsure := isSureArc_right_of_outDegIn_ge hT ⟨hsS, hsnot⟩ hp hp_out
            exact hTF.isOriented.not_adj_symm hsa
              ⟨.inl (adj_of_mem_eqvCls_of_mem_sdiff hT hp ⟨hsS, hsnot⟩),
                hsure.2 F hFfin hFk ⟨hFsub, hFacyc⟩⟩
          have hsure_sq := isSureArc_left_of_inDegIn_ge hT.isOriented hS₁ hsS₁ hq hq_in
          have hsq : (reverseArcs T F).Adj s q :=
            ⟨.inl (adj_of_mem_eqvCls_of_mem hq hsS₁), hsure_sq.2 F hFfin hFk ⟨hFsub, hFacyc⟩⟩
          exact hno_tri (mk_isSTriangle hsS (fun h ↦ hq.1 (by rwa [← h])) hqz_ne hsb_ne hsq
            ⟨.inl hqz, hqzF⟩ hbs)
        · have hsS₂ : s ∈ S \ S₁ := ⟨hsS, fun hs₁ ↦ by
            have hsure := isSureArc_left_of_inDegIn_ge hT.isOriented hS₁ hs₁ hq hq_in
            exact hTF.isOriented.not_adj_symm
              ⟨.inl (adj_of_mem_eqvCls_of_mem hq hs₁), hsure.2 F hFfin hFk ⟨hFsub, hFacyc⟩⟩ hbs⟩
          have hsure_ps := isSureArc_right_of_outDegIn_ge hT hsS₂ hp hp_out
          have hps : (reverseArcs T F).Adj p s :=
            ⟨.inl (adj_of_mem_eqvCls_of_mem_sdiff hT hp hsS₂),
              hsure_ps.2 F hFfin hFk ⟨hFsub, hFacyc⟩⟩
          exact hno_tri (mk_isSTriangle hsS hsa_ne hzp_ne (fun h ↦ hp.1 (by rwa [← h])) hsa
            ⟨.inl hzp, hzpF⟩ hps)

/-- **Arc Swapping Lemma** (`\label{lem:swapping_lemma}`, `main.tex:1293-1320`):
for any non-terminal vertex `z ∉ S` and `p, q ∈ coreZ T (eqvCls T S S₁) k` (`S₁ ⊆ S`) with
`T.Adj z p` and `T.Adj q z`, `(T, S, k)` is a yes-instance of `Subset-FAST-Rev` if and only if
`(reverseArcs T {(z, p), (q, z)}, S, k)` is a yes-instance. -/
theorem arc_swapping_sound [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S S₁ : Set V} {k : ℤ} (hS₁ : S₁ ⊆ S) {z p q : V}
    (hz : z ∉ S) (hp : p ∈ coreZ T (eqvCls T S S₁) k) (hq : q ∈ coreZ T (eqvCls T S S₁) k)
    (hzp : T.Adj z p) (hqz : T.Adj q z) :
    IsSubsetFASTRevYes T S k ↔ IsSubsetFASTRevYes (reverseArcs T {(z, p), (q, z)}) S k := by
  rw [← arcSwap_def]
  have hp_out_ge := hp.2.2; have hq_in_ge := hq.2.1
  refine ⟨fun hyes ↦ isSubsetFASTRevYes_arcSwap_of_deg_ge hT hS₁ hz hp.1 hq.1 hzp hqz
    (by omega) (by omega) hyes, fun hyes' ↦ ?_⟩
  let T' := arcSwap T z p q
  have hT' : T'.IsTournament := isTournament_arcSwap hT hzp hqz
  obtain ⟨hpz', hzq', hcancel⟩ := arcSwap_adj_and_cancel hT.isOriented hzp hqz
  have heqv : eqvCls T' S S₁ = eqvCls T S S₁ := eqvCls_arcSwap_eq T hz hp.1.1 hq.1.1 S₁
  have hq'_out : k ≤ (outDegIn T' (eqvCls T' S S₁) q : ℤ) := by
    rw [heqv]; dsimp only [T']
    by_cases hzZ : z ∈ eqvCls T S S₁
    · have h1 := outDegIn_arcSwap_of_mem_right hT.isOriented hzp hqz hzZ
      have h2 := hq.2.2; omega
    · rw [outDegIn_arcSwap_of_notMem hT.isOriented hzp hqz hp.1 hq.1 hzZ q]
      have h2 := hq.2.2; omega
  have hp'_in : k ≤ (inDegIn T' (eqvCls T' S S₁) p : ℤ) := by
    rw [heqv]; dsimp only [T']
    by_cases hzZ : z ∈ eqvCls T S S₁
    · have h1 := inDegIn_arcSwap_of_mem_left hT.isOriented hzp hqz hzZ
      have h2 := hp.2.1; omega
    · rw [inDegIn_arcSwap_of_notMem hT.isOriented hzp hqz hp.1 hq.1 hzZ p]
      have h2 := hp.2.1; omega
  have hback := isSubsetFASTRevYes_arcSwap_of_deg_ge hT' hS₁ hz
    (by rw [heqv]; exact hq.1) (by rw [heqv]; exact hp.1) hzq' hpz' hq'_out hp'_in hyes'
  rwa [hcancel] at hback

/-- Direct specialization of `arc_swapping_sound` to `p, q ∈ relevantVertices` (`main.tex:1294`). -/
theorem arc_swapping_sound_of_mem_relevantVertices [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {S S₁ : Set V} {k : ℤ} (hS₁ : S₁ ⊆ S) {z p q : V}
    (hz : z ∉ S) (hp : p ∈ relevantVertices T S (eqvCls T S S₁) k)
    (hq : q ∈ relevantVertices T S (eqvCls T S S₁) k) (hzp : T.Adj z p) (hqz : T.Adj q z) :
    IsSubsetFASTRevYes T S k ↔ IsSubsetFASTRevYes (reverseArcs T {(z, p), (q, z)}) S k :=
  arc_swapping_sound hT hS₁ hz (relevantVertices_subset_coreZ _ _ _ _ hp)
    (relevantVertices_subset_coreZ _ _ _ _ hq) hzp hqz

end ArcSwappingLemma

end

/-! ### 3. Lemma 36: Potential-Guided Computable Swap Reduction (`lem-upper-bound-relevant`) -/

public section

section SwapReduceRelevant
variable {V : Type*}

private def inDegFin (T : Digraph V) [DecidableRel T.Adj] (B : Finset V) (v : V) : ℕ :=
  (B.filter fun b ↦ T.Adj b v).card

private lemma inDegFin_eq (T : Digraph V) [DecidableRel T.Adj] (B : Finset V)
    (v : V) : inDegFin T B v = inDegIn T (B : Set V) v := by
  have heq : ((B.filter fun b ↦ T.Adj b v : Finset V) : Set V) = (B : Set V) ∩ T.inNeighborSet v :=
    by ext b; simp
  rw [inDegFin, ← Set.ncard_coe_finset, heq, inDegIn_def]

private def eqvClsFin [Fintype V] (T : Digraph V) [DecidableRel T.Adj]
    (S S₁ : Set V) [DecidablePred (· ∈ S)] [DecidablePred (· ∈ S₁)] : Finset V :=
  Finset.univ.filter fun v ↦ v ∉ S ∧ ∀ s, s ∈ S → (T.Adj s v ↔ s ∈ S₁)

private lemma coe_eqvClsFin [Fintype V] (T : Digraph V) [DecidableRel T.Adj]
    {S S₁ : Set V} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ S₁)] (hS₁ : S₁ ⊆ S) :
    (eqvClsFin T S S₁ : Set V) = eqvCls T S S₁ := by
  ext v; simp only [eqvClsFin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_eqvCls_iff, Set.ext_iff, mem_typeTS_iff]
  exact and_congr_right fun _ ↦ ⟨fun h s ↦ ⟨fun ⟨hs, hsv⟩ ↦ (h s hs).mp hsv,
    fun hs₁ ↦ ⟨hS₁ hs₁, (h s (hS₁ hs₁)).mpr hs₁⟩⟩,
    fun h s hs ↦ ⟨fun hsv ↦ (h s).mp ⟨hs, hsv⟩, fun hs₁ ↦ ((h s).mpr hs₁).2⟩⟩

private def coreZFin (T : Digraph V) [DecidableRel T.Adj] (ZF : Finset V) (k : ℤ) : Finset V :=
  ZF.filter fun v ↦ k + 1 ≤ (inDegFin T ZF v : ℤ) ∧ k + 1 ≤ (inDegFin T.reverse ZF v : ℤ)

private lemma coe_coreZFin (T : Digraph V) [DecidableRel T.Adj] (ZF : Finset V)
    (k : ℤ) : (coreZFin T ZF k : Set V) = coreZ T (ZF : Set V) k := by
  ext v; simp [coreZFin, inDegFin_eq, mem_coreZ_iff]

private lemma coreZFin_reverse (T : Digraph V) [DecidableRel T.Adj] (ZF : Finset V)
    (k : ℤ) : coreZFin T.reverse ZF k = coreZFin T ZF k := by
  ext v; simp only [coreZFin, Finset.mem_filter, inDegFin, Digraph.reverse_adj,
    Digraph.reverse_reverse]; tauto

private def tildeZMinusFin (T : Digraph V) [DecidableRel T.Adj] (ZF : Finset V)
    (k : ℤ) : Finset V := ZF.filter fun v ↦ (inDegFin T ZF v : ℤ) ≤ k

private lemma coe_tildeZMinusFin (T : Digraph V) [DecidableRel T.Adj]
    (ZF : Finset V) (k : ℤ) : (tildeZMinusFin T ZF k : Set V) = tildeZMinus T (ZF : Set V) k := by
  ext v; simp [tildeZMinusFin, inDegFin_eq, mem_tildeZMinus_iff]

private def inNeighborsFin (T : Digraph V) [DecidableRel T.Adj]
    (B A : Finset V) : Finset V := B.filter fun b ↦ ∃ a ∈ A, T.Adj b a

private lemma coe_inNeighborsFin (T : Digraph V) [DecidableRel T.Adj]
    (B A : Finset V) :
    (inNeighborsFin T B A : Set V) = inNeighborsIn T (B : Set V) (A : Set V) := by
  ext b; simp [inNeighborsFin, mem_inNeighborsIn_iff]

private lemma card_inNeighborsFin_eq (T : Digraph V) [DecidableRel T.Adj]
    (ZF : Finset V) (k : ℤ) :
    (inNeighborsFin T (coreZFin T ZF k) (tildeZMinusFin T ZF k)).card =
      (inNeighborsIn T (coreZ T (ZF : Set V) k) (tildeZMinus T (ZF : Set V) k)).ncard := by
  rw [← Set.ncard_coe_finset, coe_inNeighborsFin, coe_coreZFin, coe_tildeZMinusFin]

private lemma card_inNeighborsFin_reverse_eq (T : Digraph V) [DecidableRel T.Adj]
    (ZF : Finset V) (k : ℤ) :
    (inNeighborsFin T.reverse (coreZFin T ZF k) (tildeZMinusFin T.reverse ZF k)).card =
      (outNeighborsIn T (coreZ T (ZF : Set V) k) (tildeZPlus T (ZF : Set V) k)).ncard := by
  have hrev : tildeZMinus T.reverse (ZF : Set V) k = tildeZPlus T (ZF : Set V) k := by
    ext x; simp [mem_tildeZMinus_iff, mem_tildeZPlus_iff]
  rw [← Set.ncard_coe_finset, coe_inNeighborsFin, coe_coreZFin, coe_tildeZMinusFin, hrev,
    inNeighborsIn_reverse]

private def catRLtFin [Fintype V] [DecidableEq V] (T : Digraph V) [DecidableRel T.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] (ZF : Finset V) (k : ℤ) : Finset V :=
  Finset.univ.filter fun v ↦ v ∉ S ∧ v ∉ ZF ∧
    (inDegFin T (coreZFin T ZF k) v : ℤ) ≤ k ∧ k + 1 ≤ (inDegFin T.reverse (coreZFin T ZF k) v : ℤ)

private lemma coe_catRLtFin [Fintype V] [DecidableEq V] (T : Digraph V) [DecidableRel T.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] (ZF : Finset V) (k : ℤ) :
    (catRLtFin T S ZF k : Set V) = catRLt T S (ZF : Set V) k := by
  ext v; simp only [catRLtFin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    inDegFin_eq, coe_coreZFin, inDegIn_reverse, mem_catRLt_iff, mem_remVertices_iff]; tauto

private lemma coreZ_reverse (D : Digraph V) (Z : Set V) (k : ℤ) :
    coreZ D.reverse Z k = coreZ D Z k := by
  ext x; simp [mem_coreZ_iff, and_comm]

private lemma catRLt_reverse (D : Digraph V) (S Z : Set V) (k : ℤ) :
    catRLt D.reverse S Z k = catRGt D S Z k := by
  ext v; simp [mem_catRLt_iff, mem_catRGt_iff, coreZ_reverse, and_comm]

private def pickMaxOn (f : V → ℕ) : List V → Option V
  | [] => none
  | x :: xs =>
    match pickMaxOn f xs with
    | none => some x
    | some y => if f y ≤ f x then some x else some y

private lemma pickMaxOn_eq_none_iff (f : V → ℕ) (L : List V) : pickMaxOn f L = none ↔ L = [] := by
  induction L with
  | nil => simp [pickMaxOn]
  | cons _ xs _ =>
    simp only [pickMaxOn, List.cons_ne_nil, iff_false]
    cases pickMaxOn f xs with
    | none => dsimp only; simp
    | some _ => dsimp only; split_ifs <;> simp

private lemma pickMaxOn_spec {f : V → ℕ} {L : List V} {u : V} (h : pickMaxOn f L = some u) :
    u ∈ L ∧ ∀ w ∈ L, f w ≤ f u := by
  induction L generalizing u with
  | nil => simp [pickMaxOn] at h
  | cons x xs ih =>
    simp only [pickMaxOn] at h
    cases hm : pickMaxOn f xs with
    | none =>
      rw [hm] at h; injection h with hux; subst hux; rw [pickMaxOn_eq_none_iff] at hm; simp [hm]
    | some y =>
      rw [hm] at h; dsimp only at h; obtain ⟨hy_mem, hy_max⟩ := ih hm
      split_ifs at h with hle <;> injection h with hu <;> subst hu
      · refine ⟨List.mem_cons_self .., fun w hw ↦ ?_⟩
        rcases List.mem_cons.mp hw with rfl | hwx; exacts [le_rfl, (hy_max w hwx).trans hle]
      · refine ⟨List.mem_cons_of_mem x hy_mem, fun w hw ↦ ?_⟩
        rcases List.mem_cons.mp hw with rfl | hwx; exacts [by omega, hy_max w hwx]

private def extendFinset [DecidableEq V] (Z' A : Finset V) (target : ℕ) : List V → Finset V
  | [] => A
  | x :: xs =>
    let B := extendFinset Z' A target xs
    if B.card < target ∧ x ∈ Z' then insert x B else B

private lemma extendFinset_spec [DecidableEq V] {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    {Z' A : Finset V} {target : ℕ} (hAZ : A ⊆ Z') (hAt : A.card ≤ target)
    (htZ : target ≤ Z'.card) :
    A ⊆ extendFinset Z' A target verts ∧ extendFinset Z' A target verts ⊆ Z' ∧
      (extendFinset Z' A target verts).card = target := by
  have hall : ∀ L : List V, A ⊆ extendFinset Z' A target L ∧
      extendFinset Z' A target L ⊆ Z' ∧ (extendFinset Z' A target L).card ≤ target ∧
      ((extendFinset Z' A target L).card < target →
        ∀ x ∈ L, x ∈ Z' → x ∈ extendFinset Z' A target L) := fun L ↦ by
    induction L with
    | nil => exact ⟨Finset.Subset.rfl, hAZ, hAt, fun _ _ hx ↦ by simp at hx⟩
    | cons y ys ih =>
      obtain ⟨hA, hZ, hle, hmem⟩ := ih; simp only [extendFinset]; split_ifs with hc
      · refine ⟨hA.trans (Finset.subset_insert y _), Finset.insert_subset_iff.mpr ⟨hc.2, hZ⟩,
          (Finset.card_insert_le y _).trans (by omega), fun hlt x hx hxZ ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxy
        exacts [Finset.mem_insert_self x _, Finset.mem_insert_of_mem (hmem hc.1 x hxy hxZ)]
      · refine ⟨hA, hZ, hle, fun hlt x hx hxZ ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxy
        exacts [(hc ⟨hlt, hxZ⟩).elim, hmem hlt x hxy hxZ]
  obtain ⟨hA, hZ, hle, hmem⟩ := hall verts; refine ⟨hA, hZ, ?_⟩; by_contra hne
  have := Finset.card_le_card fun x hxZ ↦ hmem (lt_of_le_of_ne hle hne) x (hverts x) hxZ; omega

private lemma of_find?_decide {p : V → Prop} [DecidablePred p] {L : List V} {x : V}
    (h : L.find? (fun v ↦ decide (p v)) = some x) : p x :=
  of_decide_eq_true (by simpa using List.find?_some h)

private def findPhaseAInSwap [DecidableEq V] (verts : List V) (T : Digraph V)
    [DecidableRel T.Adj] (ZF : Finset V) (k : ℤ) : Option (V × V × V) :=
  let ZMinF := tildeZMinusFin T ZF k
  let A := inNeighborsFin T (coreZFin T ZF k) ZMinF
  if k.toNat + 1 < A.card then
    match pickMaxOn (inDegFin T ZF) (verts.filter (· ∈ A)) with
    | none => none
    | some u =>
      match verts.find? fun v ↦ decide (v ∈ ZMinF ∧ T.Adj u v) with
      | none => none
      | some v =>
        match verts.find? fun w ↦ decide (w ∈ A ∧ w ≠ u ∧ ¬ T.Adj w v) with
        | none => none
        | some w => some (v, w, u)
  else none

private def phaseAStep [DecidableEq V] (verts : List V) (T : Digraph V) [DecidableRel T.Adj]
    (ZF : Finset V) (k : ℤ) : Option (V × V × V) :=
  match findPhaseAInSwap verts T ZF k with
  | some s => some s
  | none =>
    match findPhaseAInSwap verts T.reverse ZF k with
    | some (z, p, q) => some (z, q, p)
    | none => none

private def phaseALoop [DecidableEq V] (verts : List V) (ZF : Finset V) (k : ℤ) :
    ℕ → ∀ (T : Digraph V) [DecidableRel T.Adj], List (V × V × V)
  | 0, _, _ => []
  | fuel + 1, T, _ =>
    match phaseAStep verts T ZF k with
    | none => []
    | some (z, p, q) => (z, p, q) :: phaseALoop verts ZF k fuel (arcSwap T z p q)

private lemma phaseALoop_succ_of_none [DecidableEq V] {verts : List V} {ZF : Finset V} {k : ℤ}
    {fuel : ℕ} {T : Digraph V} [DecidableRel T.Adj] (hs : phaseAStep verts T ZF k = none) :
    phaseALoop verts ZF k (fuel + 1) T = [] := by simp [phaseALoop, hs]

private lemma phaseALoop_succ_of_some [DecidableEq V] {verts : List V} {ZF : Finset V} {k : ℤ}
    {fuel : ℕ} {T : Digraph V} [DecidableRel T.Adj] {z p q : V}
    (hs : phaseAStep verts T ZF k = some (z, p, q)) :
    phaseALoop verts ZF k (fuel + 1) T =
      (z, p, q) :: phaseALoop verts ZF k fuel (arcSwap T z p q) := by simp [phaseALoop, hs]

private def phaseAPot (T : Digraph V) [DecidableRel T.Adj] (ZF : Finset V) : ℕ :=
  ∑ x ∈ ZF, (inDegFin T ZF x) ^ 2

private lemma inDegIn_add_outDegIn_of_mem_finset [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {ZF : Finset V} {x : V} (hx : x ∈ ZF) :
    inDegIn T (ZF : Set V) x + outDegIn T (ZF : Set V) x + 1 = ZF.card := by
  have hin : ((ZF : Set V) \ {x}) ∩ T.inNeighborSet x = (ZF : Set V) ∩ T.inNeighborSet x := by
    ext b; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      Digraph.mem_inNeighborSet_iff]
    exact ⟨fun ⟨⟨hb, _⟩, hbx⟩ ↦ ⟨hb, hbx⟩,
      fun ⟨hb, hbx⟩ ↦ ⟨⟨hb, hT.isLoopless.ne_of_adj hbx⟩, hbx⟩⟩
  have hout : ((ZF : Set V) \ {x}) ∩ T.outNeighborSet x = (ZF : Set V) ∩ T.outNeighborSet x := by
    ext b; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      Digraph.mem_outNeighborSet_iff]
    exact ⟨fun ⟨⟨hb, _⟩, hxb⟩ ↦ ⟨hb, hxb⟩,
      fun ⟨hb, hxb⟩ ↦ ⟨⟨hb, (hT.isLoopless.ne_of_adj hxb).symm⟩, hxb⟩⟩
  have hsum := inDegIn_add_outDegIn_of_notMem hT (B := (ZF : Set V) \ {x}) (fun h ↦ h.2 rfl)
  rw [inDegIn_def, outDegIn_def, hin, hout, ← inDegIn_def, ← outDegIn_def] at hsum
  have hcard := Set.ncard_sdiff_singleton_add_one (Finset.mem_coe.mpr hx)
  rw [Set.ncard_coe_finset] at hcard; omega

private lemma phaseAPot_le_cube (T : Digraph V) [DecidableRel T.Adj]
    (ZF : Finset V) : phaseAPot T ZF ≤ ZF.card ^ 3 := by
  calc phaseAPot T ZF
      ≤ ∑ _x ∈ ZF, ZF.card ^ 2 := Finset.sum_le_sum fun x _ ↦
        Nat.pow_le_pow_left (Finset.card_filter_le _ _) 2
    _ = ZF.card * ZF.card ^ 2 := by simp
    _ = ZF.card ^ 3 := by ring

private lemma phaseAPot_strict_inc [Finite V] [DecidableEq V] {T : Digraph V} [DecidableRel T.Adj]
    (hT : T.IsTournament) {ZF : Finset V} {z p q : V}
    (hz : z ∈ ZF) (hp : p ∈ ZF) (hq : q ∈ ZF) (hzp : T.Adj z p) (hqz : T.Adj q z)
    (hdeg : inDegIn T (ZF : Set V) p ≤ inDegIn T (ZF : Set V) q) :
    phaseAPot T ZF + 2 ≤ phaseAPot (arcSwap T z p q) ZF := by
  obtain ⟨_, _, hpq_ne⟩ := swap_distinct hT.isOriented hzp hqz
  let rest := (ZF.erase p).erase q
  have hq_rest : q ∈ ZF.erase p := Finset.mem_erase.mpr ⟨hpq_ne.symm, hq⟩
  have hsplit : ∀ f : V → ℕ, ∑ x ∈ ZF, f x = f p + (f q + ∑ x ∈ rest, f x) := fun f ↦ by
    rw [← Finset.add_sum_erase ZF f hp, ← Finset.add_sum_erase (ZF.erase p) f hq_rest]
  have hrest_eq : ∑ x ∈ rest, (inDegFin (arcSwap T z p q) ZF x) ^ 2 =
      ∑ x ∈ rest, (inDegFin T ZF x) ^ 2 := Finset.sum_congr rfl fun x hx ↦ by
    obtain ⟨hxq, hxp⟩ := Finset.mem_erase.mp hx
    rw [inDegFin_eq, inDegFin_eq, inDegIn_arcSwap_eq_of_ne hT.isOriented hzp hqz
      (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq) (Finset.mem_erase.mp hxp).1 hxq]
  have hp_upd := inDegIn_arcSwap_of_mem_left hT.isOriented hzp hqz (Finset.mem_coe.mpr hz)
  have hq_upd := inDegIn_arcSwap_of_mem_right hT.isOriented hzp hqz (Finset.mem_coe.mpr hz)
  rw [phaseAPot, phaseAPot, hsplit, hsplit, hrest_eq]; simp only [inDegFin_eq]
  set ap' := inDegIn (arcSwap T z p q) (ZF : Set V) p; set aq := inDegIn T (ZF : Set V) q
  rw [← hp_upd] at hdeg ⊢; rw [hq_upd]
  have hsq : (ap' + 1) ^ 2 + aq ^ 2 + 2 ≤ ap' ^ 2 + (aq + 1) ^ 2 :=
    calc (ap' + 1) ^ 2 + aq ^ 2 + 2 = ap' ^ 2 + aq ^ 2 + 2 * ap' + 3 := by ring
      _ ≤ ap' ^ 2 + aq ^ 2 + 2 * aq + 1 := by omega
      _ = ap' ^ 2 + (aq + 1) ^ 2 := by ring
  omega

private lemma findPhaseAInSwap_spec [DecidableEq V] {verts : List V}
    (hverts : ∀ v : V, v ∈ verts) {T : Digraph V} [DecidableRel T.Adj] (hT : T.IsTournament)
    {ZF : Finset V} {k : ℤ} (hk : 0 ≤ k) :
    match findPhaseAInSwap verts T ZF k with
    | none => (inNeighborsFin T (coreZFin T ZF k) (tildeZMinusFin T ZF k)).card ≤ k.toNat + 1
    | some (z, p, q) =>
        z ∈ ZF ∧ p ∈ coreZ T (ZF : Set V) k ∧ q ∈ coreZ T (ZF : Set V) k ∧
          T.Adj z p ∧ T.Adj q z ∧ inDegIn T (ZF : Set V) p ≤ inDegIn T (ZF : Set V) q := by
  have hd : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
  let ZMinF := tildeZMinusFin T ZF k
  let A := inNeighborsFin T (coreZFin T ZF k) ZMinF
  by_cases hA : k.toNat + 1 < A.card
  · have hL_ne : verts.filter (· ∈ A) ≠ [] := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hverts x, decide_eq_true hx⟩)
    cases hm : pickMaxOn (inDegFin T ZF) (verts.filter (· ∈ A)) with
    | none => exfalso; exact hL_ne ((pickMaxOn_eq_none_iff _ _).mp hm)
    | some u =>
      obtain ⟨huL, hu_max⟩ := pickMaxOn_spec hm
      have huA : u ∈ A := of_decide_eq_true (List.mem_filter.mp huL).2
      obtain ⟨huZ', v₀, hv₀, huv₀⟩ :=
        Finset.mem_filter.mp (show u ∈ (coreZFin T ZF k).filter _ from huA)
      cases hfv : verts.find? (fun v ↦ decide (v ∈ ZMinF ∧ T.Adj u v)) with
      | none =>
        exfalso
        exact absurd (decide_eq_true ⟨hv₀, huv₀⟩) (List.find?_eq_none.mp hfv v₀ (hverts v₀))
      | some v =>
        obtain ⟨hvMin, huv⟩ := of_find?_decide hfv
        obtain ⟨hvZ, hv_le⟩ := Finset.mem_filter.mp (show v ∈ ZF.filter _ from hvMin)
        have hex_w : ∃ w, w ∈ A ∧ w ≠ u ∧ ¬ T.Adj w v := by
          by_contra hall; push Not at hall
          have hsub : A.erase u ⊆ ZF.filter (fun b ↦ T.Adj b v) := fun w hw ↦ by
            obtain ⟨hwu, hwA⟩ := Finset.mem_erase.mp hw
            have hwZ' := (Finset.mem_filter.mp (show w ∈ (coreZFin T ZF k).filter _ from hwA)).1
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwZ').1, hall w hwA hwu⟩
          have hc1 : A.card - 1 ≤ inDegFin T ZF v := by
            rw [← Finset.card_erase_of_mem huA]; exact Finset.card_le_card hsub
          omega
        cases hfw : verts.find? (fun w ↦ decide (w ∈ A ∧ w ≠ u ∧ ¬ T.Adj w v)) with
        | none =>
          exfalso; obtain ⟨w₀, hw₀⟩ := hex_w
          exact absurd (decide_eq_true hw₀) (List.find?_eq_none.mp hfw w₀ (hverts w₀))
        | some w =>
          obtain ⟨hwA, _, hnwv⟩ := of_find?_decide hfw
          have heq_step : findPhaseAInSwap verts T ZF k = some (v, w, u) := by
            unfold findPhaseAInSwap
            change (if k.toNat + 1 < A.card then _ else none) = some (v, w, u)
            simp only [hA, ↓reduceIte]; rw [hm]; dsimp only; rw [hfv]; dsimp only; rw [hfw]
          rw [heq_step]
          have hwZ'_fin := (Finset.mem_filter.mp (show w ∈ (coreZFin T ZF k).filter _ from hwA)).1
          have hwZ' : w ∈ coreZ T (ZF : Set V) k :=
            coe_coreZFin T ZF k ▸ Finset.mem_coe.mpr hwZ'_fin
          have huZ'_c : u ∈ coreZ T (ZF : Set V) k :=
            coe_coreZFin T ZF k ▸ Finset.mem_coe.mpr huZ'
          have hwv_ne : v ≠ w := fun h ↦ by
            have := hwZ'.2.1; rw [inDegFin_eq] at hv_le; subst h; omega
          exact ⟨hvZ, hwZ', huZ'_c, (hT.adj_or_adj hwv_ne).resolve_right hnwv, huv, by
            rw [← inDegFin_eq, ← inDegFin_eq]
            exact hu_max w (List.mem_filter.mpr ⟨hverts w, decide_eq_true hwA⟩)⟩
  · have heq_none : findPhaseAInSwap verts T ZF k = none := by
      simp only [findPhaseAInSwap, ZMinF, A, hA, ↓reduceIte]
    rw [heq_none]; dsimp only; dsimp only [A, ZMinF] at hA; omega

private lemma phaseAStep_spec [Finite V] [DecidableEq V] {verts : List V}
    (hverts : ∀ v : V, v ∈ verts) {T : Digraph V} [DecidableRel T.Adj] (hT : T.IsTournament)
    {ZF : Finset V} {k : ℤ} (hk : 0 ≤ k) :
    match phaseAStep verts T ZF k with
    | none =>
        (inNeighborsIn T (coreZ T (ZF : Set V) k) (tildeZMinus T (ZF : Set V) k)).ncard ≤
          k.toNat + 1 ∧
        (outNeighborsIn T (coreZ T (ZF : Set V) k) (tildeZPlus T (ZF : Set V) k)).ncard ≤
          k.toNat + 1
    | some (z, p, q) =>
        z ∈ ZF ∧ p ∈ coreZ T (ZF : Set V) k ∧ q ∈ coreZ T (ZF : Set V) k ∧
          T.Adj z p ∧ T.Adj q z ∧ phaseAPot T ZF + 2 ≤ phaseAPot (arcSwap T z p q) ZF := by
  have hs1 := findPhaseAInSwap_spec hverts hT (ZF := ZF) hk
  simp only [phaseAStep]
  cases h1 : findPhaseAInSwap verts T ZF k with
  | some triple =>
    rcases triple with ⟨z, p, q⟩; rw [h1] at hs1
    obtain ⟨hzZ, hpC, hqC, hzp, hqz, hdeg⟩ := hs1
    exact ⟨hzZ, hpC, hqC, hzp, hqz,
      phaseAPot_strict_inc hT hzZ (Finset.mem_coe.mp hpC.1) (Finset.mem_coe.mp hqC.1) hzp hqz hdeg⟩
  | none =>
    rw [h1, card_inNeighborsFin_eq] at hs1
    have hTrev : T.reverse.IsTournament := Digraph.isTournament_reverse_iff.mpr hT
    have hs2 := findPhaseAInSwap_spec hverts hTrev (ZF := ZF) hk
    cases h2 : findPhaseAInSwap verts T.reverse ZF k with
    | none =>
      rw [h2, coreZFin_reverse, card_inNeighborsFin_reverse_eq] at hs2
      exact ⟨hs1, hs2⟩
    | some triple =>
      rcases triple with ⟨z, p, q⟩; rw [h2] at hs2
      obtain ⟨hzZ, hpC, hqC, hpz, hzq, hout_le⟩ := hs2
      have hcore_rev : ∀ x, x ∈ coreZ T.reverse (ZF : Set V) k ↔ x ∈ coreZ T (ZF : Set V) k :=
        fun x ↦ by simp [mem_coreZ_iff, and_comm]
      have hpC' : p ∈ coreZ T (ZF : Set V) k := (hcore_rev p).mp hpC
      have hqC' : q ∈ coreZ T (ZF : Set V) k := (hcore_rev q).mp hqC
      have hdeg : inDegIn T (ZF : Set V) q ≤ inDegIn T (ZF : Set V) p := by
        rw [inDegIn_reverse, inDegIn_reverse] at hout_le
        have := inDegIn_add_outDegIn_of_mem_finset hT (Finset.mem_coe.mp hpC'.1)
        have := inDegIn_add_outDegIn_of_mem_finset hT (Finset.mem_coe.mp hqC'.1); omega
      exact ⟨hzZ, hqC', hpC', hzq, hpz, phaseAPot_strict_inc hT hzZ
        (Finset.mem_coe.mp hqC'.1) (Finset.mem_coe.mp hpC'.1) hzq hpz hdeg⟩

private def findPhaseBInSwap [DecidableEq V] (verts : List V) (T : Digraph V)
    [DecidableRel T.Adj] (Z'F K RLtF : Finset V) : Option (V × V × V) :=
  match verts.find? fun v ↦ decide (v ∈ RLtF ∧ ∃ u ∈ Z'F \ K, T.Adj u v) with
  | none => none
  | some v =>
    match verts.find? fun u ↦ decide (u ∈ Z'F \ K ∧ T.Adj u v) with
    | none => none
    | some u =>
      match verts.find? fun w ↦ decide (w ∈ K ∧ ¬ T.Adj w v) with
      | none => none
      | some w => some (v, w, u)

private def phaseBStep [DecidableEq V] (verts : List V) (T : Digraph V) [DecidableRel T.Adj]
    (Z'F K₁ K₂ RLtF RGtF : Finset V) : Option (V × V × V) :=
  match findPhaseBInSwap verts T Z'F K₁ RLtF with
  | some s => some s
  | none =>
    match findPhaseBInSwap verts T.reverse Z'F K₂ RGtF with
    | some (z, p, q) => some (z, q, p)
    | none => none

private def phaseBLoop [DecidableEq V] (verts : List V) (Z'F K₁ K₂ RLtF RGtF : Finset V) :
    ℕ → ∀ (T : Digraph V) [DecidableRel T.Adj], List (V × V × V)
  | 0, _, _ => []
  | fuel + 1, T, _ =>
    match phaseBStep verts T Z'F K₁ K₂ RLtF RGtF with
    | none => []
    | some (z, p, q) => (z, p, q) :: phaseBLoop verts Z'F K₁ K₂ RLtF RGtF fuel (arcSwap T z p q)

private lemma phaseBLoop_succ_of_none [DecidableEq V] {verts : List V}
    {Z'F K₁ K₂ RLtF RGtF : Finset V} {fuel : ℕ} {T : Digraph V} [DecidableRel T.Adj]
    (hs : phaseBStep verts T Z'F K₁ K₂ RLtF RGtF = none) :
    phaseBLoop verts Z'F K₁ K₂ RLtF RGtF (fuel + 1) T = [] := by simp [phaseBLoop, hs]

private lemma phaseBLoop_succ_of_some [DecidableEq V] {verts : List V}
    {Z'F K₁ K₂ RLtF RGtF : Finset V} {fuel : ℕ} {T : Digraph V} [DecidableRel T.Adj] {z p q : V}
    (hs : phaseBStep verts T Z'F K₁ K₂ RLtF RGtF = some (z, p, q)) :
    phaseBLoop verts Z'F K₁ K₂ RLtF RGtF (fuel + 1) T =
      (z, p, q) :: phaseBLoop verts Z'F K₁ K₂ RLtF RGtF fuel (arcSwap T z p q) := by
  simp [phaseBLoop, hs]

private def phaseBDefect [DecidableEq V] (T : Digraph V) [DecidableRel T.Adj]
    (Z'F K₁ K₂ RLtF RGtF : Finset V) : ℕ :=
  (∑ v ∈ RLtF, inDegFin T (Z'F \ K₁) v) + (∑ v ∈ RGtF, inDegFin T.reverse (Z'F \ K₂) v)

/-- Computable swap sequence reducing `|relevantVertices|` to at most `2 * k + 2`, parameterized by
an explicit vertex enumeration `verts : List V` under `[Fintype V] [DecidableEq V]`. -/
def swapReduceRelevantSwapsOnList [Fintype V] [DecidableEq V] (verts : List V)
    (T : Digraph V) [DecidableRel T.Adj] (S S₁ : Set V)
    [DecidablePred (· ∈ S)] [DecidablePred (· ∈ S₁)] (k : ℤ) : List (V × V × V) :=
  let ZF := eqvClsFin T S S₁
  let swapsA := phaseALoop verts ZF k (ZF.card ^ 3) T
  let TA := applyArcSwaps T swapsA
  let d := k.toNat
  let Z'F := coreZFin TA ZF k
  if Z'F.card ≤ d + 1 then swapsA
  else
    let A₁ := inNeighborsFin TA Z'F (tildeZMinusFin TA ZF k)
    let A₂ := inNeighborsFin TA.reverse Z'F (tildeZMinusFin TA.reverse ZF k)
    let K₁ := extendFinset Z'F A₁ (d + 1) verts
    let K₂ := extendFinset Z'F A₂ (d + 1) verts
    swapsA ++ phaseBLoop verts Z'F K₁ K₂ (catRLtFin TA S ZF k) (catRLtFin TA.reverse S ZF k)
      ((d + 1) * Fintype.card V) TA

/-- Computable tournament produced by `swapReduceRelevantSwapsOnList`. -/
def swapReduceRelevantOnList [Fintype V] [DecidableEq V] (verts : List V)
    (T : Digraph V) [DecidableRel T.Adj] (S S₁ : Set V)
    [DecidablePred (· ∈ S)] [DecidablePred (· ∈ S₁)] (k : ℤ) : Digraph V :=
  applyArcSwaps T (swapReduceRelevantSwapsOnList verts T S S₁ k)

theorem swapReduceRelevantOnList_def [Fintype V] [DecidableEq V] (verts : List V)
    (T : Digraph V) [DecidableRel T.Adj] (S S₁ : Set V)
    [DecidablePred (· ∈ S)] [DecidablePred (· ∈ S₁)] (k : ℤ) :
    swapReduceRelevantOnList verts T S S₁ k =
      applyArcSwaps T (swapReduceRelevantSwapsOnList verts T S S₁ k) := by rfl

/-- Computable swap sequence under `[LinearOrder V]`, using `Finset.univ.sort (· ≤ ·)`. -/
def swapReduceRelevantSwaps [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    (S S₁ : Set V) [DecidablePred (· ∈ S)] [DecidablePred (· ∈ S₁)] (k : ℤ) : List (V × V × V) :=
  swapReduceRelevantSwapsOnList (Finset.univ.sort (· ≤ ·)) T S S₁ k

/-- Computable tournament reducing `|relevantVertices|` to at most `2 * k + 2` (`main.tex:1327`). -/
def swapReduceRelevant [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    (S S₁ : Set V) [DecidablePred (· ∈ S)] [DecidablePred (· ∈ S₁)] (k : ℤ) : Digraph V :=
  applyArcSwaps T (swapReduceRelevantSwaps T S S₁ k)

theorem swapReduceRelevant_def [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    (S S₁ : Set V) [DecidablePred (· ∈ S)] [DecidablePred (· ∈ S₁)] (k : ℤ) :
    swapReduceRelevant T S S₁ k = applyArcSwaps T (swapReduceRelevantSwaps T S S₁ k) := by rfl

private lemma phaseALoop_spec [Finite V] [DecidableEq V] {verts : List V}
    (hverts : ∀ v : V, v ∈ verts) {S S₁ : Set V} (hS₁ : S₁ ⊆ S) {ZF : Finset V} {k : ℤ}
    (hk : 0 ≤ k) :
    ∀ (fuel : ℕ) (T : Digraph V) [DecidableRel T.Adj],
      T.IsTournament → (ZF : Set V) = eqvCls T S S₁ → ZF.card ^ 3 - phaseAPot T ZF ≤ fuel →
      let swaps := phaseALoop verts ZF k fuel T
      let T' := applyArcSwaps T swaps
      swaps.length ≤ fuel ∧ T'.IsTournament ∧
      (∀ v, typeTS T' S v = typeTS T S v) ∧ (∀ X, eqvCls T' S X = eqvCls T S X) ∧
      (IsTerminalConsistent T' S S₁ k ↔ IsTerminalConsistent T S S₁ k) ∧
      (IsSubsetFASTRevYes T S k ↔ IsSubsetFASTRevYes T' S k) ∧
      (inNeighborsIn T' (coreZ T' (ZF : Set V) k) (tildeZMinus T' (ZF : Set V) k)).ncard ≤
        k.toNat + 1 ∧
      (outNeighborsIn T' (coreZ T' (ZF : Set V) k) (tildeZPlus T' (ZF : Set V) k)).ncard ≤
        k.toNat + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro T _ hT _ hfuel
    have hstep := phaseAStep_spec hverts hT (ZF := ZF) hk
    cases hs : phaseAStep verts T ZF k with
    | none =>
      rw [hs] at hstep
      exact ⟨le_rfl, hT, fun _ ↦ rfl, fun _ ↦ rfl, .rfl, .rfl, hstep.1, hstep.2⟩
    | some triple =>
      rcases triple with ⟨z, p, q⟩; rw [hs] at hstep
      have := phaseAPot_le_cube (arcSwap T z p q) ZF; have := hstep.2.2.2.2.2; omega
  | succ fuel ih =>
    intro T _ hT hZF hfuel
    have hstep := phaseAStep_spec hverts hT (ZF := ZF) hk
    cases hs : phaseAStep verts T ZF k with
    | none =>
      rw [hs] at hstep; dsimp only; rw [phaseALoop_succ_of_none hs]
      exact ⟨Nat.zero_le _, hT, fun _ ↦ rfl, fun _ ↦ rfl, .rfl, .rfl, hstep.1, hstep.2⟩
    | some triple =>
      rcases triple with ⟨z, p, q⟩
      rw [hs] at hstep; dsimp only; rw [phaseALoop_succ_of_some hs, applyArcSwaps_cons]
      obtain ⟨hzZ, hpC, hqC, hzp, hqz, hinc⟩ := hstep
      have hzZ' : z ∈ eqvCls T S S₁ := hZF ▸ Finset.mem_coe.mpr hzZ
      have hpC' : p ∈ coreZ T (eqvCls T S S₁) k := hZF ▸ hpC
      have hqC' : q ∈ coreZ T (eqvCls T S S₁) k := hZF ▸ hqC
      let T₁ := arcSwap T z p q
      have hT₁ : T₁.IsTournament := isTournament_arcSwap hT hzp hqz
      have hZF₁ : (ZF : Set V) = eqvCls T₁ S S₁ :=
        hZF.trans (eqvCls_arcSwap_eq T hzZ'.1 hpC'.1.1 hqC'.1.1 S₁).symm
      have hfuel₁ : ZF.card ^ 3 - phaseAPot T₁ ZF ≤ fuel := by
        dsimp only [T₁]; have := phaseAPot_le_cube (arcSwap T z p q) ZF; omega
      obtain ⟨hlen, hT', htype', heqv', hcons', hyes', hA₁, hA₂⟩ := ih T₁ hT₁ hZF₁ hfuel₁
      refine ⟨Nat.succ_le_succ hlen, hT',
        fun v ↦ (htype' v).trans (typeTS_arcSwap_eq T hzZ'.1 hpC'.1.1 hqC'.1.1 v),
        fun X ↦ (heqv' X).trans (eqvCls_arcSwap_eq T hzZ'.1 hpC'.1.1 hqC'.1.1 X),
        hcons'.trans (isTerminalConsistent_arcSwap_iff hT.isOriented hS₁ hzZ'.1 hpC'.1 hqC'.1
          hzp hqz),
        (arc_swapping_sound hT hS₁ hzZ'.1 hpC' hqC' hzp hqz).trans hyes', hA₁, hA₂⟩

private lemma findPhaseBInSwap_spec [Fintype V] [DecidableEq V] {verts : List V}
    (hverts : ∀ v : V, v ∈ verts) {T : Digraph V} [DecidableRel T.Adj] (hT : T.IsTournament)
    {S : Set V} [DecidablePred (· ∈ S)] {ZF Z'F K₁ K₂ RLtF RGtF : Finset V} {k : ℤ}
    (hk : 0 ≤ k) (hZ'F : Z'F = coreZFin T ZF k) (hK₁ : K₁ ⊆ Z'F ∧ K₁.card = k.toNat + 1)
    (hRLt : RLtF = catRLtFin T S ZF k) (hRGt : RGtF = catRLtFin T.reverse S ZF k) :
    match findPhaseBInSwap verts T Z'F K₁ RLtF with
    | none => inNeighborsIn T (Z'F : Set V) (RLtF : Set V) ⊆ (K₁ : Set V)
    | some (z, p, q) =>
        z ∈ remVertices S (ZF : Set V) ∧ p ∈ (Z'F : Set V) ∧ q ∈ (Z'F : Set V) ∧
          T.Adj z p ∧ T.Adj q z ∧
          phaseBDefect (arcSwap T z p q) Z'F K₁ K₂ RLtF RGtF + 1 =
            phaseBDefect T Z'F K₁ K₂ RLtF RGtF := by
  have hd : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
  have hRGt_coe : (RGtF : Set V) = catRGt T S (ZF : Set V) k := by
    rw [hRGt, coe_catRLtFin, catRLt_reverse]
  have hdisj_R : Disjoint RLtF RGtF := by
    rw [← Finset.disjoint_coe, hRLt, coe_catRLtFin, hRGt_coe]
    exact disjoint_catRLt_catRGt T S (ZF : Set V) k
  cases hfv : verts.find? (fun v ↦ decide (v ∈ RLtF ∧ ∃ u ∈ Z'F \ K₁, T.Adj u v)) with
  | none =>
    have heq_none : findPhaseBInSwap verts T Z'F K₁ RLtF = none := by
      unfold findPhaseBInSwap; rw [hfv]
    rw [heq_none]; intro b ⟨hbZ', v, hvR, hbv⟩; by_contra hbK₁
    exact absurd (decide_eq_true ⟨hvR, b, Finset.mem_sdiff.mpr ⟨hbZ', hbK₁⟩, hbv⟩)
      (List.find?_eq_none.mp hfv v (hverts v))
  | some v =>
    obtain ⟨hvR, u₀, hu₀, hu₀v⟩ := of_find?_decide hfv
    have hv_cat : v ∈ catRLt T S (ZF : Set V) k :=
      coe_catRLtFin T S ZF k ▸ (Finset.mem_coe.mpr (hRLt ▸ hvR))
    have hv_rem : v ∈ remVertices S (ZF : Set V) := hv_cat.1
    have hv_deg : inDegFin T Z'F v ≤ k.toNat := by
      have hle := hv_cat.2.1; rw [hZ'F, inDegFin_eq, coe_coreZFin]; omega
    cases hfu : verts.find? (fun u ↦ decide (u ∈ Z'F \ K₁ ∧ T.Adj u v)) with
    | none =>
      exfalso; exact absurd (decide_eq_true ⟨hu₀, hu₀v⟩) (List.find?_eq_none.mp hfu u₀ (hverts u₀))
    | some u =>
      obtain ⟨hu_sdiff, huv⟩ := of_find?_decide hfu
      obtain ⟨huZ', _⟩ := Finset.mem_sdiff.mp hu_sdiff
      have hex_w : ∃ w, w ∈ K₁ ∧ ¬ T.Adj w v := by
        by_contra hall; push Not at hall
        have hc : K₁.card ≤ inDegFin T Z'F v :=
          Finset.card_le_card fun w hw ↦ Finset.mem_filter.mpr ⟨hK₁.1 hw, hall w hw⟩
        omega
      cases hfw : verts.find? (fun w ↦ decide (w ∈ K₁ ∧ ¬ T.Adj w v)) with
      | none =>
        exfalso; obtain ⟨w₀, hw₀⟩ := hex_w
        exact absurd (decide_eq_true hw₀) (List.find?_eq_none.mp hfw w₀ (hverts w₀))
      | some w =>
        obtain ⟨hwK₁, hnwv⟩ := of_find?_decide hfw
        have heq_some : findPhaseBInSwap verts T Z'F K₁ RLtF = some (v, w, u) := by
          unfold findPhaseBInSwap; rw [hfv]; dsimp only; rw [hfu]; dsimp only; rw [hfw]
        rw [heq_some]
        have hwZ' : w ∈ Z'F := hK₁.1 hwK₁
        have hv_notZ : v ∉ (ZF : Set V) := (mem_remVertices_iff.mp hv_rem).2
        have hb_memZ : ∀ {b}, b ∈ Z'F → b ∈ (ZF : Set V) := fun hb ↦
          (coreZ_subset T (ZF : Set V) k) (coe_coreZFin T ZF k ▸ Finset.mem_coe.mpr (hZ'F ▸ hb))
        have hvw : T.Adj v w :=
          (hT.adj_or_adj fun h : v = w ↦ hv_notZ (h ▸ hb_memZ hwZ')).resolve_right hnwv
        refine ⟨hv_rem, hwZ', huZ', hvw, huv, ?_⟩
        let T' := arcSwap T v w u
        have hv_not_RGt : v ∉ RGtF := Finset.disjoint_left.mp hdisj_R hvR
        have hRGt_eq : ∑ x ∈ RGtF, inDegFin T'.reverse (Z'F \ K₂) x =
            ∑ x ∈ RGtF, inDegFin T.reverse (Z'F \ K₂) x := Finset.sum_congr rfl fun x hx ↦ by
          have hxv : x ≠ v := fun h ↦ hv_not_RGt (by rwa [← h])
          refine congrArg Finset.card (Finset.filter_congr fun b hb ↦ ?_)
          have hbZ := hb_memZ (Finset.mem_sdiff.mp hb).1
          exact arcSwap_adj_iff_of_not_touch (fun h ↦ hxv (Prod.mk.inj h).1)
            (fun h ↦ hv_notZ (by rw [← (Prod.mk.inj h).2]; exact hbZ))
            (fun h ↦ hv_notZ (by rw [← (Prod.mk.inj h).1]; exact hbZ))
            (fun h ↦ hxv (Prod.mk.inj h).2)
        have hRLt_rest : ∑ x ∈ RLtF.erase v, inDegFin T' (Z'F \ K₁) x =
            ∑ x ∈ RLtF.erase v, inDegFin T (Z'F \ K₁) x := Finset.sum_congr rfl fun x hx ↦ by
          obtain ⟨hxv, _⟩ := Finset.mem_erase.mp hx
          refine congrArg Finset.card (Finset.filter_congr fun b hb ↦ ?_)
          have hbZ := hb_memZ (Finset.mem_sdiff.mp hb).1
          exact arcSwap_adj_iff_of_not_touch
            (fun h ↦ hv_notZ (by rw [← (Prod.mk.inj h).1]; exact hbZ))
            (fun h ↦ hxv (Prod.mk.inj h).2) (fun h ↦ hxv (Prod.mk.inj h).1)
            (fun h ↦ hv_notZ (by rw [← (Prod.mk.inj h).2]; exact hbZ))
        have hv_dec : inDegFin T' (Z'F \ K₁) v + 1 = inDegFin T (Z'F \ K₁) v := by
          obtain ⟨_, huv_ne, _⟩ := swap_distinct hT.isOriented hvw huv
          have hfilt : (Z'F \ K₁).filter (fun b ↦ T'.Adj b v) =
              ((Z'F \ K₁).filter (fun b ↦ T.Adj b v)).erase u := by
            ext b; simp only [T', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase,
              arcSwap_adj, Prod.mk.injEq, true_and, and_true]
            constructor
            · rintro ⟨⟨hbZ', hbK₁⟩, hbv | rfl | ⟨h1, -⟩, hnot⟩
              exacts [⟨fun hbu ↦ hnot (.inr hbu), ⟨hbZ', hbK₁⟩, hbv⟩,
                absurd hwK₁ hbK₁, absurd h1.symm huv_ne]
            · rintro ⟨hbu, ⟨hbZ', hbK₁⟩, hbv⟩
              exact ⟨⟨hbZ', hbK₁⟩, .inl hbv, fun h ↦ h.elim
                (fun h1 ↦ hv_notZ (by rw [← h1.1]; exact hb_memZ hbZ')) hbu⟩
          rw [inDegFin, inDegFin, hfilt,
            Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hu_sdiff, huv⟩)]
        dsimp only [T'] at hRGt_eq hRLt_rest hv_dec
        rw [phaseBDefect, phaseBDefect, hRGt_eq, ← Finset.add_sum_erase RLtF _ hvR,
          ← Finset.add_sum_erase RLtF _ hvR, hRLt_rest]; omega

private lemma phaseBStep_spec [Fintype V] [DecidableEq V] {verts : List V}
    (hverts : ∀ v : V, v ∈ verts) {T : Digraph V} [DecidableRel T.Adj] (hT : T.IsTournament)
    {S : Set V} [DecidablePred (· ∈ S)] {ZF Z'F K₁ K₂ RLtF RGtF : Finset V} {k : ℤ}
    (hk : 0 ≤ k) (hZ'F : Z'F = coreZFin T ZF k)
    (hK₁ : K₁ ⊆ Z'F ∧ K₁.card = k.toNat + 1) (hK₂ : K₂ ⊆ Z'F ∧ K₂.card = k.toNat + 1)
    (hRLt : RLtF = catRLtFin T S ZF k) (hRGt : RGtF = catRLtFin T.reverse S ZF k) :
    match phaseBStep verts T Z'F K₁ K₂ RLtF RGtF with
    | none =>
        inNeighborsIn T (Z'F : Set V) (RLtF : Set V) ⊆ (K₁ : Set V) ∧
          outNeighborsIn T (Z'F : Set V) (RGtF : Set V) ⊆ (K₂ : Set V)
    | some (z, p, q) =>
        z ∈ remVertices S (ZF : Set V) ∧ p ∈ (Z'F : Set V) ∧ q ∈ (Z'F : Set V) ∧
          T.Adj z p ∧ T.Adj q z ∧
          phaseBDefect (arcSwap T z p q) Z'F K₁ K₂ RLtF RGtF + 1 =
            phaseBDefect T Z'F K₁ K₂ RLtF RGtF := by
  have hs1 := findPhaseBInSwap_spec (K₂ := K₂) hverts hT hk hZ'F hK₁ hRLt hRGt
  simp only [phaseBStep]
  cases h1 : findPhaseBInSwap verts T Z'F K₁ RLtF with
  | some triple => rcases triple with ⟨z, p, q⟩; rwa [h1] at hs1
  | none =>
    rw [h1] at hs1
    have hTrev : T.reverse.IsTournament := Digraph.isTournament_reverse_iff.mpr hT
    have hZ'F_rev : Z'F = coreZFin T.reverse ZF k := hZ'F.trans (coreZFin_reverse T ZF k).symm
    have hs2 := findPhaseBInSwap_spec (K₂ := K₁) hverts hTrev hk hZ'F_rev hK₂ hRGt hRLt
    cases h2 : findPhaseBInSwap verts T.reverse Z'F K₂ RGtF with
    | none => rw [h2] at hs2; exact ⟨hs1, hs2⟩
    | some triple =>
      rcases triple with ⟨z, p, q⟩; rw [h2] at hs2
      obtain ⟨hz_rem, hpZ', hqZ', hpz, hzq, hdec⟩ := hs2
      have hdef_lhs : phaseBDefect (arcSwap T.reverse z p q) Z'F K₂ K₁ RGtF RLtF =
          phaseBDefect (arcSwap T z q p) Z'F K₁ K₂ RLtF RGtF := by
        unfold phaseBDefect; rw [Nat.add_comm]; congr 1 <;>
          refine Finset.sum_congr rfl fun v _ ↦ congrArg Finset.card
            (Finset.filter_congr fun b _ ↦ by
              simp only [Digraph.reverse_adj, arcSwap_adj, Prod.mk.injEq]; tauto)
      rw [hdef_lhs, show phaseBDefect T.reverse Z'F K₂ K₁ RGtF RLtF =
        phaseBDefect T Z'F K₁ K₂ RLtF RGtF from Nat.add_comm _ _] at hdec
      exact ⟨hz_rem, hqZ', hpZ', hzq, hpz, hdec⟩

private lemma phaseBLoop_spec [Fintype V] [DecidableEq V] {verts : List V}
    (hverts : ∀ v : V, v ∈ verts) {S S₁ : Set V} [DecidablePred (· ∈ S)] (hS₁ : S₁ ⊆ S)
    {ZF Z'F K₁ K₂ RLtF RGtF : Finset V} {k : ℤ} (hk : 0 ≤ k)
    (hK₁ : K₁ ⊆ Z'F ∧ K₁.card = k.toNat + 1) (hK₂ : K₂ ⊆ Z'F ∧ K₂.card = k.toNat + 1) :
    ∀ (fuel : ℕ) (T : Digraph V) [DecidableRel T.Adj],
      T.IsTournament → (ZF : Set V) = eqvCls T S S₁ → Z'F = coreZFin T ZF k →
      RLtF = catRLtFin T S ZF k → RGtF = catRLtFin T.reverse S ZF k →
      inNeighborsIn T (Z'F : Set V) (tildeZMinus T (ZF : Set V) k) ⊆ (K₁ : Set V) →
      outNeighborsIn T (Z'F : Set V) (tildeZPlus T (ZF : Set V) k) ⊆ (K₂ : Set V) →
      phaseBDefect T Z'F K₁ K₂ RLtF RGtF ≤ fuel →
      let swaps := phaseBLoop verts Z'F K₁ K₂ RLtF RGtF fuel T
      let T' := applyArcSwaps T swaps
      swaps.length ≤ fuel ∧ T'.IsTournament ∧
      (∀ v, typeTS T' S v = typeTS T S v) ∧ (∀ X, eqvCls T' S X = eqvCls T S X) ∧
      (IsTerminalConsistent T' S S₁ k ↔ IsTerminalConsistent T S S₁ k) ∧
      (IsSubsetFASTRevYes T S k ↔ IsSubsetFASTRevYes T' S k) ∧
      relevantVertices T' S (ZF : Set V) k ⊆ ((K₁ ∪ K₂ : Finset V) : Set V) := by
  have hdone : ∀ (T : Digraph V) [DecidableRel T.Adj],
      Z'F = coreZFin T ZF k → RLtF = catRLtFin T S ZF k → RGtF = catRLtFin T.reverse S ZF k →
      inNeighborsIn T (Z'F : Set V) (tildeZMinus T (ZF : Set V) k) ⊆ (K₁ : Set V) →
      outNeighborsIn T (Z'F : Set V) (tildeZPlus T (ZF : Set V) k) ⊆ (K₂ : Set V) →
      inNeighborsIn T (Z'F : Set V) (RLtF : Set V) ⊆ (K₁ : Set V) →
      outNeighborsIn T (Z'F : Set V) (RGtF : Set V) ⊆ (K₂ : Set V) →
      relevantVertices T S (ZF : Set V) k ⊆ ((K₁ ∪ K₂ : Finset V) : Set V) := by
    intro T _ hZ'F hRLt hRGt hMin hPlus h1 h2
    have hZ'_set : (Z'F : Set V) = coreZ T (ZF : Set V) k := hZ'F ▸ coe_coreZFin T ZF k
    have hRLt_set : (RLtF : Set V) = catRLt T S (ZF : Set V) k := hRLt ▸ coe_catRLtFin T S ZF k
    have hRGt_set : (RGtF : Set V) = catRGt T S (ZF : Set V) k := by
      rw [hRGt, coe_catRLtFin, catRLt_reverse]
    rw [relevantVertices_def, ← hZ'_set, ← hRLt_set, ← hRGt_set, Finset.coe_union]
    rintro b (((hb | hb) | hb) | hb)
    exacts [.inl (h1 hb), .inr (h2 hb), .inl (hMin hb), .inr (hPlus hb)]
  intro fuel; induction fuel with
  | zero =>
    intro T _ hT _ hZ'F hRLt hRGt hMin hPlus hfuel
    have hstep := phaseBStep_spec hverts hT hk hZ'F hK₁ hK₂ hRLt hRGt
    cases hs : phaseBStep verts T Z'F K₁ K₂ RLtF RGtF with
    | none =>
      rw [hs] at hstep
      exact ⟨le_rfl, hT, fun _ ↦ rfl, fun _ ↦ rfl, .rfl, .rfl,
        hdone T hZ'F hRLt hRGt hMin hPlus hstep.1 hstep.2⟩
    | some triple => rcases triple with ⟨z, p, q⟩; rw [hs] at hstep; have := hstep.2.2.2.2.2; omega
  | succ fuel ih =>
    intro T _ hT hZF hZ'F hRLt hRGt hMin hPlus hfuel
    have hstep := phaseBStep_spec hverts hT hk hZ'F hK₁ hK₂ hRLt hRGt
    cases hs : phaseBStep verts T Z'F K₁ K₂ RLtF RGtF with
    | none =>
      rw [hs] at hstep; dsimp only; rw [phaseBLoop_succ_of_none hs]
      exact ⟨Nat.zero_le _, hT, fun _ ↦ rfl, fun _ ↦ rfl, .rfl, .rfl,
        hdone T hZ'F hRLt hRGt hMin hPlus hstep.1 hstep.2⟩
    | some triple =>
      rcases triple with ⟨z, p, q⟩
      rw [hs] at hstep; dsimp only; rw [phaseBLoop_succ_of_some hs, applyArcSwaps_cons]
      obtain ⟨hz_rem, hpZ', hqZ', hzp, hqz, hdec⟩ := hstep
      obtain ⟨hzS, hzZ⟩ := mem_remVertices_iff.mp hz_rem
      have hZ'_set : (Z'F : Set V) = coreZ T (ZF : Set V) k := hZ'F ▸ coe_coreZFin T ZF k
      have hpC : p ∈ coreZ T (ZF : Set V) k := hZ'_set ▸ hpZ'
      have hqC : q ∈ coreZ T (ZF : Set V) k := hZ'_set ▸ hqZ'
      have hpC' : p ∈ coreZ T (eqvCls T S S₁) k := hZF ▸ hpC
      have hqC' : q ∈ coreZ T (eqvCls T S S₁) k := hZF ▸ hqC
      let T₁ := arcSwap T z p q
      have hT₁ : T₁.IsTournament := isTournament_arcSwap hT hzp hqz
      have hZF₁ : (ZF : Set V) = eqvCls T₁ S S₁ :=
        hZF.trans (eqvCls_arcSwap_eq T hzS hpC'.1.1 hqC'.1.1 S₁).symm
      have hinZ := inDegIn_arcSwap_of_notMem hT.isOriented hzp hqz hpC.1 hqC.1 hzZ
      have houtZ := outDegIn_arcSwap_of_notMem hT.isOriented hzp hqz hpC.1 hqC.1 hzZ
      have hcore_eq : coreZ T₁ (ZF : Set V) k = coreZ T (ZF : Set V) k := by
        ext v; rw [mem_coreZ_iff, mem_coreZ_iff]; dsimp only [T₁]; rw [hinZ v, houtZ v]
      have hZ'F₁ : Z'F = coreZFin T₁ ZF k :=
        Finset.coe_inj.mp (by rw [coe_coreZFin, hcore_eq, ← coe_coreZFin, ← hZ'F])
      have hzZ' : z ∉ (Z'F : Set V) := fun h ↦ hzZ (hZ'_set ▸ h).1
      have hinZ' := inDegIn_arcSwap_of_notMem hT.isOriented hzp hqz hpZ' hqZ' hzZ'
      have houtZ' := outDegIn_arcSwap_of_notMem hT.isOriented hzp hqz hpZ' hqZ' hzZ'
      have hRLt₁ : RLtF = catRLtFin T₁ S ZF k := Finset.coe_inj.mp (by
        rw [hRLt, coe_catRLtFin, coe_catRLtFin]
        ext v; rw [mem_catRLt_iff, mem_catRLt_iff, hcore_eq, ← hZ'_set]
        dsimp only [T₁]; rw [hinZ' v, houtZ' v])
      have hRGt₁ : RGtF = catRLtFin T₁.reverse S ZF k := Finset.coe_inj.mp (by
        rw [hRGt, coe_catRLtFin, coe_catRLtFin]
        ext v; rw [mem_catRLt_iff, mem_catRLt_iff, coreZ_reverse, coreZ_reverse, hcore_eq,
          ← hZ'_set, inDegIn_reverse, inDegIn_reverse, outDegIn_reverse, outDegIn_reverse]
        dsimp only [T₁]; rw [hinZ' v, houtZ' v])
      have hMin₁ :
          inNeighborsIn T₁ (Z'F : Set V) (tildeZMinus T₁ (ZF : Set V) k) ⊆ (K₁ : Set V) :=
        fun b ⟨hbZ', a, ⟨haZ, ha_deg⟩, hba⟩ ↦ by
          have hbZ : b ∈ (ZF : Set V) := (hZ'_set ▸ hbZ').1
          exact hMin ⟨hbZ', a, ⟨haZ, hinZ a ▸ ha_deg⟩, (arcSwap_adj_iff_of_not_touch
            (fun h ↦ hzZ (by rw [← (Prod.mk.inj h).1]; exact hbZ))
            (fun h ↦ hzZ (by rw [← (Prod.mk.inj h).2]; exact haZ))
            (fun h ↦ hzZ (by rw [← (Prod.mk.inj h).1]; exact haZ))
            (fun h ↦ hzZ (by rw [← (Prod.mk.inj h).2]; exact hbZ))).mp hba⟩
      have hPlus₁ :
          outNeighborsIn T₁ (Z'F : Set V) (tildeZPlus T₁ (ZF : Set V) k) ⊆ (K₂ : Set V) :=
        fun b ⟨hbZ', a, ⟨haZ, ha_deg⟩, hab⟩ ↦ by
          have hbZ : b ∈ (ZF : Set V) := (hZ'_set ▸ hbZ').1
          exact hPlus ⟨hbZ', a, ⟨haZ, houtZ a ▸ ha_deg⟩, (arcSwap_adj_iff_of_not_touch
            (fun h ↦ hzZ (by rw [← (Prod.mk.inj h).1]; exact haZ))
            (fun h ↦ hzZ (by rw [← (Prod.mk.inj h).2]; exact hbZ))
            (fun h ↦ hzZ (by rw [← (Prod.mk.inj h).1]; exact hbZ))
            (fun h ↦ hzZ (by rw [← (Prod.mk.inj h).2]; exact haZ))).mp hab⟩
      have hfuel₁ : phaseBDefect T₁ Z'F K₁ K₂ RLtF RGtF ≤ fuel := by
        change phaseBDefect T₁ Z'F K₁ K₂ RLtF RGtF + 1 = _ at hdec; omega
      obtain ⟨hlen, hT', htype', heqv', hcons', hyes', hrel⟩ :=
        ih T₁ hT₁ hZF₁ hZ'F₁ hRLt₁ hRGt₁ hMin₁ hPlus₁ hfuel₁
      refine ⟨Nat.succ_le_succ hlen, hT',
        fun v ↦ (htype' v).trans (typeTS_arcSwap_eq T hzS hpC'.1.1 hqC'.1.1 v),
        fun X ↦ (heqv' X).trans (eqvCls_arcSwap_eq T hzS hpC'.1.1 hqC'.1.1 X),
        hcons'.trans (isTerminalConsistent_arcSwap_iff hT.isOriented hS₁ hzS hpC'.1 hqC'.1
          hzp hqz),
        (arc_swapping_sound hT hS₁ hzS hpC' hqC' hzp hqz).trans hyes', hrel⟩

/-- **Correctness and polynomial swap-count bound for `swapReduceRelevantOnList`**
(`\label{lem-upper-bound-relevant}`, `main.tex:1327-1340`). -/
theorem swapReduceRelevantOnList_spec [Fintype V] [DecidableEq V] {verts : List V}
    (hverts : ∀ v : V, v ∈ verts) {T : Digraph V} [DecidableRel T.Adj] (hT : T.IsTournament)
    {S S₁ : Set V} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ S₁)] {k : ℤ}
    (hk : 0 ≤ k) (hS₁ : S₁ ⊆ S) :
    let swaps := swapReduceRelevantSwapsOnList verts T S S₁ k
    let T' := swapReduceRelevantOnList verts T S S₁ k
    swaps.length ≤ (eqvCls T S S₁).ncard ^ 3 + 2 * (k.toNat + 1) * Fintype.card V ∧
    T'.IsTournament ∧ (∀ v, typeTS T' S v = typeTS T S v) ∧ (∀ X, eqvCls T' S X = eqvCls T S X) ∧
    (IsTerminalConsistent T' S S₁ k ↔ IsTerminalConsistent T S S₁ k) ∧
    (IsSubsetFASTRevYes T S k ↔ IsSubsetFASTRevYes T' S k) ∧
    ((relevantVertices T' S (eqvCls T' S S₁) k).ncard : ℤ) ≤ 2 * k + 2 := by
  let ZF := eqvClsFin T S S₁
  have hZF : (ZF : Set V) = eqvCls T S S₁ := coe_eqvClsFin T hS₁
  have hZF_card : ZF.card = (eqvCls T S S₁).ncard := by rw [← hZF, Set.ncard_coe_finset]
  obtain ⟨hlenA, hTA, htypeA, heqvA, hconsA, hyesA, hA₁_le, hA₂_le⟩ :=
    phaseALoop_spec hverts hS₁ hk (ZF.card ^ 3) T hT hZF (Nat.sub_le _ _)
  let swapsA := phaseALoop verts ZF k (ZF.card ^ 3) T
  let TA := applyArcSwaps T swapsA
  let d := k.toNat; have hd : (d : ℤ) = k := Int.toNat_of_nonneg hk
  let Z'F := coreZFin TA ZF k
  let A₁ := inNeighborsFin TA Z'F (tildeZMinusFin TA ZF k)
  let A₂ := inNeighborsFin TA.reverse Z'F (tildeZMinusFin TA.reverse ZF k)
  let K₁ := extendFinset Z'F A₁ (d + 1) verts
  let K₂ := extendFinset Z'F A₂ (d + 1) verts
  let RLtF := catRLtFin TA S ZF k
  let RGtF := catRLtFin TA.reverse S ZF k
  have hswaps_eq : swapReduceRelevantSwapsOnList verts T S S₁ k =
      if Z'F.card ≤ d + 1 then swapsA
      else swapsA ++ phaseBLoop verts Z'F K₁ K₂ RLtF RGtF ((d + 1) * Fintype.card V) TA := rfl
  dsimp only [swapReduceRelevantOnList]; rw [hswaps_eq]
  by_cases hsmall : Z'F.card ≤ d + 1
  · simp only [hsmall, ↓reduceIte]
    refine ⟨hlenA.trans (by rw [hZF_card]; omega), hTA, htypeA, heqvA, hconsA, hyesA, ?_⟩
    change ((relevantVertices TA S (eqvCls TA S S₁) k).ncard : ℤ) ≤ 2 * k + 2
    have hsub : relevantVertices TA S (eqvCls TA S S₁) k ⊆ (Z'F : Set V) := by
      rw [(heqvA S₁).trans hZF.symm, coe_coreZFin]
      exact relevantVertices_subset_coreZ TA S (ZF : Set V) k
    have hle : (relevantVertices TA S (eqvCls TA S S₁) k).ncard ≤ Z'F.card := by
      rw [← Set.ncard_coe_finset Z'F]; exact Set.ncard_le_ncard hsub
    omega
  · simp only [hsmall, ↓reduceIte]
    have hA₁_card : A₁.card ≤ d + 1 := by
      dsimp only [A₁, Z'F]; rw [card_inNeighborsFin_eq]; exact hA₁_le
    have hA₂_card : A₂.card ≤ d + 1 := by
      dsimp only [A₂, Z'F]; rw [card_inNeighborsFin_reverse_eq]; exact hA₂_le
    have hK₁_sp := extendFinset_spec hverts (Finset.filter_subset _ Z'F) hA₁_card (by omega)
    have hK₂_sp := extendFinset_spec hverts (Finset.filter_subset _ Z'F) hA₂_card (by omega)
    have hK₁_pair : K₁ ⊆ Z'F ∧ K₁.card = d + 1 := ⟨hK₁_sp.2.1, hK₁_sp.2.2⟩
    have hK₂_pair : K₂ ⊆ Z'F ∧ K₂.card = d + 1 := ⟨hK₂_sp.2.1, hK₂_sp.2.2⟩
    have hMinA :
        inNeighborsIn TA (Z'F : Set V) (tildeZMinus TA (ZF : Set V) k) ⊆ (K₁ : Set V) := by
      rw [← coe_tildeZMinusFin, ← coe_inNeighborsFin]; exact Finset.coe_subset.mpr hK₁_sp.1
    have hPlusA :
        outNeighborsIn TA (Z'F : Set V) (tildeZPlus TA (ZF : Set V) k) ⊆ (K₂ : Set V) := by
      have h1 : tildeZPlus TA (ZF : Set V) k = (tildeZMinusFin TA.reverse ZF k : Set V) := by
        rw [coe_tildeZMinusFin]; ext x; simp [mem_tildeZMinus_iff, mem_tildeZPlus_iff]
      rw [h1, ← inNeighborsIn_reverse, ← coe_inNeighborsFin]; exact Finset.coe_subset.mpr hK₂_sp.1
    have hdef_le : phaseBDefect TA Z'F K₁ K₂ RLtF RGtF ≤ (d + 1) * Fintype.card V := by
      have h1 : ∀ v ∈ RLtF, inDegFin TA (Z'F \ K₁) v ≤ d := fun v hv ↦ by
        have hm : inDegFin TA (Z'F \ K₁) v ≤ inDegFin TA Z'F v :=
          Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
        have hle := (Finset.mem_filter.mp hv).2.2.2.1; dsimp only [Z'F, d] at hm ⊢; omega
      have h2 : ∀ v ∈ RGtF, inDegFin TA.reverse (Z'F \ K₂) v ≤ d := fun v hv ↦ by
        have hm : inDegFin TA.reverse (Z'F \ K₂) v ≤ inDegFin TA.reverse Z'F v :=
          Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
        have hle := (Finset.mem_filter.mp hv).2.2.2.1
        rw [coreZFin_reverse] at hle; dsimp only [Z'F, d] at hm ⊢; omega
      have hRGt_coe : (RGtF : Set V) = catRGt TA S (ZF : Set V) k := by
        rw [coe_catRLtFin, catRLt_reverse]
      have hdisj : Disjoint RLtF RGtF := by
        rw [← Finset.disjoint_coe, coe_catRLtFin, hRGt_coe]
        exact disjoint_catRLt_catRGt TA S (ZF : Set V) k
      have hcard_R : RLtF.card + RGtF.card ≤ Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
      calc phaseBDefect TA Z'F K₁ K₂ RLtF RGtF
          ≤ (∑ _v ∈ RLtF, d) + (∑ _v ∈ RGtF, d) :=
            Nat.add_le_add (Finset.sum_le_sum h1) (Finset.sum_le_sum h2)
        _ = (RLtF.card + RGtF.card) * d := by simp [Nat.add_mul]
        _ ≤ Fintype.card V * (d + 1) := Nat.mul_le_mul hcard_R (Nat.le_succ d)
        _ = (d + 1) * Fintype.card V := Nat.mul_comm _ _
    obtain ⟨hlenB, hTB, htypeB, heqvB, hconsB, hyesB, hrelB⟩ :=
      phaseBLoop_spec (ZF := ZF) (Z'F := Z'F) (K₁ := K₁) (K₂ := K₂) (RLtF := RLtF) (RGtF := RGtF)
        hverts hS₁ hk hK₁_pair hK₂_pair ((d + 1) * Fintype.card V) TA hTA
        (hZF.trans (heqvA S₁).symm) rfl rfl rfl hMinA hPlusA hdef_le
    rw [applyArcSwaps_append]
    refine ⟨?_, hTB, fun v ↦ (htypeB v).trans (htypeA v),
      fun X ↦ (heqvB X).trans (heqvA X), hconsB.trans hconsA, hyesA.trans hyesB, ?_⟩
    · rw [List.length_append]; refine (Nat.add_le_add hlenA hlenB).trans ?_; rw [hZF_card]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    · let TB := applyArcSwaps TA
        (phaseBLoop verts Z'F K₁ K₂ RLtF RGtF ((d + 1) * Fintype.card V) TA)
      change ((relevantVertices TB S (eqvCls TB S S₁) k).ncard : ℤ) ≤ 2 * k + 2
      have heqvTB : eqvCls TB S S₁ = (ZF : Set V) := (heqvB S₁).trans ((heqvA S₁).trans hZF.symm)
      rw [heqvTB]
      have hle_nat : (relevantVertices TB S (ZF : Set V) k).ncard ≤ 2 * d + 2 :=
        (Set.ncard_le_ncard hrelB).trans (by
          rw [Set.ncard_coe_finset]
          exact (Finset.card_union_le K₁ K₂).trans (by rw [hK₁_pair.2, hK₂_pair.2]; omega))
      omega

/-- **Linear Relevant-Vertex Bound (computable specification)**
(`\label{lem-upper-bound-relevant}`, `main.tex:1327-1340`). -/
theorem swapReduceRelevant_spec [Fintype V] [LinearOrder V] {T : Digraph V} [DecidableRel T.Adj]
    (hT : T.IsTournament) {S S₁ : Set V} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ S₁)] {k : ℤ}
    (hk : 0 ≤ k) (hS₁ : S₁ ⊆ S) :
    let swaps := swapReduceRelevantSwaps T S S₁ k
    let T' := swapReduceRelevant T S S₁ k
    swaps.length ≤ (eqvCls T S S₁).ncard ^ 3 + 2 * (k.toNat + 1) * Fintype.card V ∧
    T'.IsTournament ∧ (∀ v, typeTS T' S v = typeTS T S v) ∧ (∀ X, eqvCls T' S X = eqvCls T S X) ∧
    (IsTerminalConsistent T' S S₁ k ↔ IsTerminalConsistent T S S₁ k) ∧
    (IsSubsetFASTRevYes T S k ↔ IsSubsetFASTRevYes T' S k) ∧
    ((relevantVertices T' S (eqvCls T' S S₁) k).ncard : ℤ) ≤ 2 * k + 2 :=
  swapReduceRelevantOnList_spec (fun v ↦ (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ v))
    hT hk hS₁

/-- **Linear `2 * k + 2` Relevant-Vertex Bound** (`\label{lem-upper-bound-relevant}`,
`main.tex:1327-1340`). -/
theorem exists_arcSwapped_relevantVertices_le [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S S₁ : Set V} {k : ℤ} (hk : 0 ≤ k) (hS₁ : S₁ ⊆ S) :
    ∃ swaps : List (V × V × V),
      let T' := applyArcSwaps T swaps
      swaps.length ≤ (eqvCls T S S₁).ncard ^ 3 + 2 * (k.toNat + 1) * Nat.card V ∧
      T'.IsTournament ∧ (∀ v, typeTS T' S v = typeTS T S v) ∧
      (∀ X, eqvCls T' S X = eqvCls T S X) ∧
      (IsTerminalConsistent T' S S₁ k ↔ IsTerminalConsistent T S S₁ k) ∧
      (IsSubsetFASTRevYes T S k ↔ IsSubsetFASTRevYes T' S k) ∧
      ((relevantVertices T' S (eqvCls T' S S₁) k).ncard : ℤ) ≤ 2 * k + 2 := by
  cases nonempty_fintype V; classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let verts : List V := (List.finRange n).map e.symm
  have hverts : ∀ v : V, v ∈ verts := fun v ↦
    List.mem_map.mpr ⟨e v, List.mem_finRange (e v), Equiv.symm_apply_apply e v⟩
  refine ⟨swapReduceRelevantSwapsOnList verts T S S₁ k, ?_⟩
  have hsp := swapReduceRelevantOnList_spec hverts hT hk hS₁
  rwa [Nat.card_eq_fintype_card]

/-- Concrete non-vacuity witness on `Fin 9` (`S = {0, 8}`, `S₁ = {0}`, `k = 0`). -/
theorem exists_fin_nine_arcSwapping_witness :
    ∃ (T : Digraph (Fin 9)) (S S₁ : Set (Fin 9)) (z p q : Fin 9)
      (swaps : List (Fin 9 × Fin 9 × Fin 9)),
      T.IsTournament ∧ S₁ ⊆ S ∧ z ∉ S ∧
      p ∈ coreZ T (eqvCls T S S₁) 0 ∧ q ∈ coreZ T (eqvCls T S S₁) 0 ∧
      T.Adj z p ∧ T.Adj q z ∧ IsSubsetFASTRevYes (arcSwap T z p q) S 0 ∧
      ((relevantVertices (applyArcSwaps T swaps) S
        (eqvCls (applyArcSwaps T swaps) S S₁) 0).ncard : ℤ) ≤ 2 := by
  let T : Digraph (Fin 9) := Digraph.ofLinearOrder inferInstance
  let S : Set (Fin 9) := {0, 8}
  let S₁ : Set (Fin 9) := {0}
  let ZF : Finset (Fin 9) := {1, 2, 3, 4, 5, 6, 7}
  have hT : T.IsTournament := Digraph.isTournament_ofLinearOrder inferInstance
  have hS₁ : S₁ ⊆ S := fun _ hx ↦ .inl hx
  have hZ_eq : eqvCls T S S₁ = (ZF : Set (Fin 9)) := by
    ext v; simp only [mem_eqvCls_iff, Set.ext_iff, mem_typeTS_iff, Finset.mem_coe, T, S, S₁, ZF,
      Digraph.ofLinearOrder_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases v <;> decide
  have hmem : ∀ x a b : Fin 9, x ∈ ZF → a ∈ ZF → b ∈ ZF → a < x → x < b →
      x ∈ coreZ T (eqvCls T S S₁) 0 := fun x a b hx ha hb hax hxb ↦ by
    refine ⟨by rw [hZ_eq]; exact hx, ?_, ?_⟩
    · have hle := Set.ncard_le_ncard (s := ({a} : Set (Fin 9)))
        (t := eqvCls T S S₁ ∩ T.inNeighborSet x)
        fun u hu ↦ by rw [Set.mem_singleton_iff.mp hu, hZ_eq]; exact ⟨ha, hax⟩
      rw [Set.ncard_singleton] at hle; rw [inDegIn_def]; omega
    · have hle := Set.ncard_le_ncard (s := ({b} : Set (Fin 9)))
        (t := eqvCls T S S₁ ∩ T.outNeighborSet x)
        fun u hu ↦ by rw [Set.mem_singleton_iff.mp hu, hZ_eq]; exact ⟨hb, hxb⟩
      rw [Set.ncard_singleton] at hle; rw [outDegIn_def]; omega
  have hp := hmem 4 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq := hmem 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hacyc : IsSAcyclic T S := (isSAcyclic_iff_not_exists_isSTriangle hT).mpr
    fun ⟨_, ⟨_, _, _, _, _, _, rfl, h1, h2, h3⟩, _⟩ ↦ lt_asymm (lt_trans h1 h2) h3
  have hyes : IsSubsetFASTRevYes T S 0 :=
    ⟨∅, Set.finite_empty, by simp, Set.empty_subset _, by simpa using hacyc⟩
  have hzS : (3 : Fin 9) ∉ S := by simp [S]
  have h34 : T.Adj 3 4 := by change (3 : Fin 9) < 4; decide
  have h23 : T.Adj 2 3 := by change (2 : Fin 9) < 3; decide
  obtain ⟨swaps, _, _, _, _, _, _, hred⟩ :=
    exists_arcSwapped_relevantVertices_le hT (S := S) (S₁ := S₁) (le_refl 0) hS₁
  exact ⟨T, S, S₁, 3, 4, 2, swaps, hT, hS₁, hzS, hp, hq, h34, h23,
    (arc_swapping_sound hT hS₁ hzS hp hq h34 h23).mp hyes, by simpa using hred⟩

end SwapReduceRelevant

end

end Papers.arxiv_2503_07208
