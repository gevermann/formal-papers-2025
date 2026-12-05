module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Daniel W. Cranston, Jan van den Heuvel, Ross J. Kang, "Reconfiguration of List Colourings",
   arXiv:2505.08020, https://arxiv.org/abs/2505.08020. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08020.KeyLemma
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Data.Finset.Card

/-!
# Regular Graph Reconfiguration: Two-Match, Claim 1, and 3-Connected Case

Proves the foundational `regular-sec` lemmas of `arXiv:2505.08020`,
together with shared recolouring sequence and bound helpers used across the `2`-connected regular
graph proof:
- `twomatch_exists_seq`, `twomatch_equiv` (Lemma `twomatch-lem`): recolouring between two
  `L`-colourings sharing a common very good pair colour in at most
  `(3(n-2)^2 + 5(n-2)) / 2` steps.
- `disjoint_veryGoodPairs_exists_seq_of_ne`, `disjoint_veryGoodPairs_exists_seq` (Claim `clm1A`):
  connecting two `(\Delta + 1)`-colourings having disjoint very good pairs in at most
  `6(n-2)^2 + 10(n-2)` steps.
- `threeConnected_regular_exists_seq`, `threeConnected_regular_equiv`,
  `threeConnected_regular_unfrozen_preconnected` (Lemma `3connected-reg-lem`): recolouring
  between unfrozen `(\Delta + 1)`-colourings of a `3`-connected `\Delta`-regular graph in at most
  `6n^2` steps.

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`,
Section `\label{regular-sec}`, lines 585-702):
- Lemma `\label{twomatch-lem}` (lines 585-596): `twomatch_exists_seq`, `twomatch_equiv`.
- Lemma `\label{3connected-reg-lem}` (lines 598-616): `threeConnected_regular_exists_seq`,
  `threeConnected_regular_equiv`, `threeConnected_regular_unfrozen_preconnected`.
- Claim `\label{clm1A}` (lines 687-702): `disjoint_veryGoodPairs_exists_seq_of_ne`,
  `disjoint_veryGoodPairs_exists_seq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section TwomatchAndDisjoint

variable {V α : Type*}

/-- Step-count identity for concatenating two nonempty lists along their shared endpoint. -/
lemma append_length_sub_one {X : Type*} {s₁ s₂ : List X}
    (h₁ : s₁ ≠ []) (h₂ : s₂ ≠ []) :
    (s₁ ++ s₂.tail).length - 1 = (s₁.length - 1) + (s₂.length - 1) := by
  have hp₁ : 0 < s₁.length := List.length_pos_of_ne_nil h₁
  have hp₂ : 0 < s₂.length := List.length_pos_of_ne_nil h₂
  simp only [List.length_append, List.length_tail]
  omega

/-- Two vertex pairs `{x₁, x₂}` and `{y₁, y₂}` are disjoint if all four cross-inequalities
hold. -/
lemma pair_set_disjoint {x₁ x₂ y₁ y₂ : V}
    (h1 : x₁ ≠ y₁) (h2 : x₁ ≠ y₂) (h3 : x₂ ≠ y₁) (h4 : x₂ ≠ y₂) :
    ({x₁, x₂} : Set V) ∩ {y₁, y₂} = ∅ := by
  ext u; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro (rfl | rfl) (rfl | rfl) <;> [exact h1 rfl; exact h2 rfl; exact h3 rfl; exact h4 rfl]

/-- Concatenate a prefix sequence `a ↝ a'` with `a' ↝ b`, tracking the total length bound. -/
lemma prefix_seq {G : SimpleGraph V} {L : V → Finset α} {a a' b : G.Coloring α}
    {sa sm : List (G.Coloring α)} (hsa : IsListRecoloringSeqFrom L a a' sa)
    (hsm : IsListRecoloringSeqFrom L a' b sm) {bound : ℕ}
    (hlen : (sa.length - 1) + (sm.length - 1) ≤ bound) :
    ∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ bound := by
  refine ⟨sa ++ sm.tail, hsa.append hsm, ?_⟩
  rw [append_length_sub_one hsa.1.ne_nil hsm.1.ne_nil]; exact hlen

/-- Concatenate `a' ↝ b'` with the reverse of `b ↝ b'`, tracking the total length bound. -/
lemma rev_sandwich_seq {G : SimpleGraph V} {L : V → Finset α} {a' b' b : G.Coloring α}
    {sm sb : List (G.Coloring α)} (hsm : IsListRecoloringSeqFrom L a' b' sm)
    (hsb : IsListRecoloringSeqFrom L b b' sb) {bound : ℕ}
    (hlen : (sm.length - 1) + (sb.length - 1) ≤ bound) :
    ∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom L a' b seq ∧ seq.length - 1 ≤ bound := by
  refine ⟨sm ++ sb.reverse.tail, hsm.append hsb.reverse, ?_⟩
  rw [append_length_sub_one hsm.1.ne_nil hsb.reverse.1.ne_nil, List.length_reverse]; exact hlen

/-- Concatenate `a ↝ a'`, `a' ↝ b'`, and the reverse of `b ↝ b'`, tracking the total length bound.
-/
lemma sandwich_seq {G : SimpleGraph V} {L : V → Finset α} {a a' b' b : G.Coloring α}
    {sa sm sb : List (G.Coloring α)} (hsa : IsListRecoloringSeqFrom L a a' sa)
    (hsm : IsListRecoloringSeqFrom L a' b' sm) (hsb : IsListRecoloringSeqFrom L b b' sb)
    {bound : ℕ} (hlen : (sa.length - 1) + (sm.length - 1) + (sb.length - 1) ≤ bound) :
    ∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ bound := by
  refine ⟨(sa ++ sm.tail) ++ sb.reverse.tail, (hsa.append hsm).append hsb.reverse, ?_⟩
  have h12 := (hsa.append hsm).1.ne_nil
  rw [append_length_sub_one h12 hsb.reverse.1.ne_nil,
    append_length_sub_one hsa.1.ne_nil hsm.1.ne_nil, List.length_reverse]
  exact hlen

/-- Membership in `insert a (insert b s)` outside `{a, b}` implies membership in `s`. -/
lemma mem_of_mem_insert_pair [DecidableEq V] {x a b : V} {s : Finset V}
    (hx : x ∈ insert a (insert b s)) (hxa : x ≠ a) (hxb : x ≠ b) : x ∈ s := by
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact absurd rfl hxa
  · rcases Finset.mem_insert.mp hx' with rfl | hxs
    · exact absurd rfl hxb
    · exact hxs

/-- Two distinct neighbours `w₁, w₂` of `v` cannot both lie in `{z₁, z₂}` unless `v` is adjacent
to both `z₁` and `z₂`. -/
lemma not_both_in_pair_of_not_adj_both {G : SimpleGraph V} {v z₁ z₂ w₁ w₂ : V}
    (hv_not : ¬ (G.Adj v z₁ ∧ G.Adj v z₂)) (hne : w₁ ≠ w₂)
    (hw₁ : G.Adj v w₁) (hw₂ : G.Adj v w₂) :
    ¬ (w₁ ∈ ({z₁, z₂} : Set V) ∧ w₂ ∈ ({z₁, z₂} : Set V)) := by
  rintro ⟨h1, h2⟩; apply hv_not; constructor
  · rcases h1 with rfl | rfl
    · exact hw₁
    · rcases h2 with rfl | rfl <;> [exact hw₂; exact absurd rfl hne]
  · rcases h1 with rfl | rfl
    · rcases h2 with rfl | rfl <;> [exact absurd rfl hne; exact hw₂]
    · exact hw₁

/-- A constant `(Δ + 1)`-colour list assignment on a `Δ`-regular graph is a `+1`-list
assignment. -/
lemma isPlusList_const_of_isRegular {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) {S : Finset α} (hS : S.card = Δ + 1) :
    IsPlusList G (fun _ ↦ S) 1 := fun v ↦ by
  rw [isPlusListAt_iff, hreg.degree_eq v, hS]

/-- Arithmetic bound `6(n-2)^2 + 10(n-2) + 2(n-1) + 3 ≤ 6n^2` for `n ≥ 2`. -/
lemma quad_bound_helper {n : ℕ} (hn : 2 ≤ n) :
    6 * (n - 2) ^ 2 + 10 * (n - 2) + 2 * (n - 1) + 3 ≤ 6 * n ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : (m + 2) ^ 2 = m ^ 2 + 4 * m + 4 := by ring
  omega

/-- Arithmetic bound `3 * ((3(n-2)^2 + 5(n-2)) / 2) + 2(n-1) ≤ 6n^2` for `n ≥ 2`. -/
lemma quad_three_halves_bound {n : ℕ} (hn : 2 ≤ n) :
    3 * ((3 * (n - 2) ^ 2 + 5 * (n - 2)) / 2) + 2 * (n - 1) ≤ 6 * n ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hdiv : (3 * m ^ 2 + 5 * m) / 2 ≤ 2 * m ^ 2 + 3 * m := by
    refine Nat.div_le_of_le_mul ?_
    have hsq : 0 ≤ m ^ 2 := Nat.zero_le _
    omega
  have h1 : (m + 2) ^ 2 = m ^ 2 + 4 * m + 4 := by ring
  omega

/-- If `v ∈ W` has a `+1`-list in `G` and at least two distinct neighbours outside `W` that all
receive the same colour under `a`, then `v` has a `+2`-list under `listRestrict G L a W`. -/
lemma isPlusListAt_two_listRestrict_same_color [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (a : G.Coloring α) (W : Set V)
    [Fintype W] [DecidableRel (G.induce W).Adj] {v u₁ u₂ : V}
    (hvW : v ∈ W) (hv1 : IsPlusListAt G L 1 v) (hne : u₁ ≠ u₂)
    (hu₁ : G.Adj v u₁) (hu₂ : G.Adj v u₂) (hu₁W : u₁ ∉ W) (hu₂W : u₂ ∉ W)
    (hcol : ∀ w : V, G.Adj v w → w ∉ W → a w = a u₁) :
    IsPlusListAt (G.induce W) (listRestrict G L a W) 2 ⟨v, hvW⟩ := by
  classical
  let sIn := (G.neighborFinset v).filter (· ∈ W)
  let sOut := (G.neighborFinset v).filter (· ∉ W)
  have hpart : sIn.card + sOut.card = G.degree v := by
    have hdisj : Disjoint sIn sOut := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : sIn ∪ sOut = G.neighborFinset v := by
      ext x; simp only [sIn, sOut, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun h ↦ if hx : x ∈ W then Or.inl ⟨h, hx⟩ else Or.inr ⟨h, hx⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree]
  have hsOut_ge : 2 ≤ sOut.card := by
    have hsub : {u₁, u₂} ⊆ sOut := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v _).mpr hu₁, hu₁W⟩
      · rw [Finset.mem_singleton.mp hw']
        exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v _).mpr hu₂, hu₂W⟩
    calc 2 = ({u₁, u₂} : Finset V).card := (Finset.card_pair hne).symm
      _ ≤ sOut.card := Finset.card_le_card hsub
  have himg_card : (sOut.image a).card ≤ 1 := by
    have hsub : sOut.image a ⊆ {a u₁} := fun c hc ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hvw, hwW⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_singleton.mpr (hcol w ((G.mem_neighborFinset v w).mp hvw) hwW)
    exact (Finset.card_le_card hsub).trans (by simp)
  have hin_eq : ((G.induce W).neighborFinset ⟨v, hvW⟩).card = sIn.card := by
    let emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    rw [← Finset.card_map emb]
    congr 1; ext u
    simp only [sIn, Finset.mem_map, emb, Function.Embedding.coeFn_mk, mem_neighborFinset,
      Finset.mem_filter, Subtype.exists]
    exact ⟨fun ⟨w, hwW, hvw, hwu⟩ ↦ hwu ▸ ⟨hvw, hwW⟩, fun ⟨hvu, huW⟩ ↦ ⟨u, huW, hvu, rfl⟩⟩
  rw [isPlusListAt_iff] at hv1 ⊢
  change G.degree v + 1 ≤ (L v).card at hv1
  have hlist_eq : listRestrict G L a W ⟨v, hvW⟩ = L v \ sOut.image a := by
    ext c
    simp [sOut, mem_listRestrict_iff, Finset.mem_sdiff, Finset.mem_image,
      Finset.mem_filter, mem_neighborFinset]
  have hsdiff : (L v).card ≤ (L v \ sOut.image a).card + (sOut.image a).card := by
    have h1 := Finset.card_sdiff_add_card_inter (L v) (sOut.image a)
    have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := L v) (s₂ := sOut.image a))
    omega
  rw [← (G.induce W).card_neighborFinset_eq_degree ⟨v, hvW⟩, hin_eq, hlist_eq]
  omega

/-- Symmetry of `IsVeryGoodPair` in the two paired neighbours. -/
lemma isVeryGoodPair_symm {G : SimpleGraph V} {a : G.Coloring α} {v w₁ w₂ : V}
    (h : IsVeryGoodPair G a v w₁ w₂) : IsVeryGoodPair G a v w₂ w₁ := by
  have hswap : ({w₂, w₁} : Set V) = {w₁, w₂} := Set.pair_comm w₂ w₁
  let e : (G.induce ({w₂, w₁} : Set V)ᶜ) ≃g (G.induce ({w₁, w₂} : Set V)ᶜ) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hswap ▸ hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, hswap.symm ▸ hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨h.1.symm, e.symm.connected_iff.mp h.2⟩

/-- Lemma `twomatch-lem` (sequence form): if `w₁, w₂` is a very good pair for `v` with respect to
both `a` and `b` and `a w₁ = b w₁`, then `a` can be recoloured to `b` without recolouring `w₁` or
`w₂` in at most `(3(n-2)^2 + 5(n-2)) / 2` steps. -/
theorem twomatch_exists_seq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) {a b : G.Coloring α}
    (ha : a.RespectsList L) (hb : b.RespectsList L) {v w₁ w₂ : V}
    (hvg_a : IsVeryGoodPair G a v w₁ w₂) (hvg_b : IsVeryGoodPair G b v w₁ w₂)
    (heq : a w₁ = b w₁) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧
      (∀ d ∈ seq, d w₁ = a w₁ ∧ d w₂ = a w₂) ∧
      seq.length - 1 ≤ (3 * (Fintype.card V - 2) ^ 2 + 5 * (Fintype.card V - 2)) / 2 := by
  classical
  let W : Set V := ({w₁, w₂} : Set V)ᶜ
  have hwne : w₁ ≠ w₂ := hvg_a.1.1
  have hvw₁ : G.Adj v w₁ := hvg_a.1.2.1
  have hvw₂ : G.Adj v w₂ := hvg_a.1.2.2.1
  have haw : a w₁ = a w₂ := hvg_a.1.2.2.2
  have heq₂ : a w₂ = b w₂ := haw.symm.trans (heq.trans hvg_b.1.2.2.2)
  have hvW : v ∈ W := by
    rintro (rfl | rfl) <;> [exact G.loopless.irrefl _ hvw₁; exact G.loopless.irrefl _ hvw₂]
  have hplusW : IsPlusList (G.induce W) (listRestrict G L a W) 1 :=
    fun u ↦ isPlusListAt_listRestrict a W (hplus u.1)
  have hv2 : IsPlusListAt (G.induce W) (listRestrict G L a W) 2 ⟨v, hvW⟩ :=
    isPlusListAt_two_listRestrict_same_color a W hvW (hplus v) hwne hvw₁ hvw₂
      (by simp [W]) (by simp [W]) fun w _ hwW ↦ by
        have hww : w = w₁ ∨ w = w₂ := by
          by_contra hnot; exact hwW fun h ↦ hnot (by simpa using h)
        rcases hww with rfl | rfl <;> [rfl; exact haw.symm]
  have haW : (a.induce W).RespectsList (listRestrict G L a W) :=
    induce_respectsList_listRestrict ha W
  have hbW : (b.induce W).RespectsList (listRestrict G L a W) := fun u ↦ by
    rw [mem_listRestrict_iff]
    refine ⟨hb u.1, fun z huz hzW ↦ ?_⟩
    have hzw : z = w₁ ∨ z = w₂ := by
      by_contra hnot; exact hzW fun h ↦ hnot (by simpa using h)
    rcases hzw with rfl | rfl
    · rw [heq]; exact (b.valid huz).symm
    · rw [heq₂]; exact (b.valid huz).symm
  obtain ⟨seq', hseq', hlen'⟩ := keyLemma_exists_seq hvg_a.2 hplusW ⟨⟨v, hvW⟩, hv2⟩ haW hbW
  obtain ⟨hc, seq, hseq, hlen, hout⟩ := lift_listRecoloringSeq_of_induce ha hseq'
  have hov : overrideColoring a W (b.induce W) hc = b := by
    ext u
    by_cases hu : u ∈ W
    · simp [overrideColoring_apply_mem a (b.induce W) hc hu]
    · rw [overrideColoring_apply_notMem a (b.induce W) hc hu]
      have huw : u = w₁ ∨ u = w₂ := by
        by_contra hnot; exact hu fun h ↦ hnot (by simpa using h)
      rcases huw with rfl | rfl <;> [exact heq; exact heq₂]
  have hcardW : Fintype.card W = Fintype.card V - 2 := by
    let e : W ≃ ((Finset.univ \ ({w₁, w₂} : Finset V) : Finset V)) :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
          fun h ↦ hx (by simpa using h)⟩⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x, fun h ↦ (Finset.mem_sdiff.mp hx).2 (by simpa using h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Finset.card_pair hwne]
  rw [hov] at hseq
  refine ⟨seq, hseq, fun d hd ↦ ⟨hout d hd w₁ (by simp [W]), hout d hd w₂ (by simp [W])⟩, ?_⟩
  rw [← hlen, hcardW] at hlen'
  exact hlen'

/-- Lemma `twomatch-lem` (`ListRecoloringEquiv` form). -/
theorem twomatch_equiv [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) {a b : G.Coloring α}
    (ha : a.RespectsList L) (hb : b.RespectsList L) {v w₁ w₂ : V}
    (hvg_a : IsVeryGoodPair G a v w₁ w₂) (hvg_b : IsVeryGoodPair G b v w₁ w₂)
    (heq : a w₁ = b w₁) : ListRecoloringEquiv G L a b :=
  let ⟨_, hseq, _⟩ := twomatch_exists_seq hplus ha hb hvg_a hvg_b heq
  hseq.equiv

/-- Extending a constant-list `+1`-assignment from two disjoint non-adjacent pairs coloured with
distinct colours `col₁ ≠ col₂`. -/
lemma exists_extending_two_pairs [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset α} {x₁ x₂ y₁ y₂ : V} (hplus : IsPlusList G (fun _ ↦ S) 1)
    (hx_nadj : ¬ G.Adj x₁ x₂) (hy_nadj : ¬ G.Adj y₁ y₂)
    (hdisj : ({x₁, x₂} : Set V) ∩ {y₁, y₂} = ∅)
    {col₁ col₂ : α} (hcol₁ : col₁ ∈ S) (hcol₂ : col₂ ∈ S) (hcol_ne : col₁ ≠ col₂) :
    ∃ c : G.Coloring α, c.RespectsList (fun _ ↦ S) ∧
      c x₁ = col₁ ∧ c x₂ = col₁ ∧ c y₁ = col₂ ∧ c y₂ = col₂ := by
  classical
  let U : Finset V := {x₁, x₂, y₁, y₂}
  have hxy_ne : ∀ {p q : V}, p ∈ ({x₁, x₂} : Set V) → q ∈ ({y₁, y₂} : Set V) → p ≠ q := by
    intro p q hp hq hpq
    have hm : p ∈ ({x₁, x₂} : Set V) ∩ {y₁, y₂} := ⟨hp, hpq ▸ hq⟩
    rw [hdisj] at hm; exact hm
  let f : U → α := fun u ↦ if u.1 = x₁ ∨ u.1 = x₂ then col₁ else col₂
  have hf_valid : ∀ {p q : U}, (G.induce (U : Set V)).Adj p q → f p ≠ f q := by
    intro p q hpq
    have hpqG : G.Adj p.1 q.1 := hpq
    by_cases hp : p.1 = x₁ ∨ p.1 = x₂ <;> by_cases hq : q.1 = x₁ ∨ q.1 = x₂
    · simp only [f, hp, hq, ↓reduceIte]; exfalso
      rcases hp with hpx | hpx <;> rcases hq with hqx | hqx
      · exact G.loopless.irrefl _ (hpx ▸ hqx ▸ hpqG)
      · exact hx_nadj (hpx ▸ hqx ▸ hpqG)
      · exact hx_nadj (hpx ▸ hqx ▸ hpqG.symm)
      · exact G.loopless.irrefl _ (hpx ▸ hqx ▸ hpqG)
    · simp only [f, hp, hq, ↓reduceIte]; exact hcol_ne
    · simp only [f, hp, hq, ↓reduceIte]; exact hcol_ne.symm
    · simp only [f, hp, hq, ↓reduceIte]; exfalso
      have hy_of : ∀ u : U, ¬ (u.1 = x₁ ∨ u.1 = x₂) → u.1 = y₁ ∨ u.1 = y₂ := fun u hu ↦ by
        have hm := u.2; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3 | h4
        · exact absurd (Or.inl h1) hu
        · exact absurd (Or.inr h2) hu
        · exact Or.inl h3
        · exact Or.inr h4
      rcases hy_of p hp with hpy | hpy <;> rcases hy_of q hq with hqy | hqy
      · exact G.loopless.irrefl _ (hpy ▸ hqy ▸ hpqG)
      · exact hy_nadj (hpy ▸ hqy ▸ hpqG)
      · exact hy_nadj (hpy ▸ hqy ▸ hpqG.symm)
      · exact G.loopless.irrefl _ (hpy ▸ hqy ▸ hpqG)
  let c₀ : (G.induce (U : Set V)).Coloring α := Coloring.mk f hf_valid
  have hc₀L : c₀.RespectsList (fun _ ↦ S) := fun u ↦ by
    change f u ∈ S; by_cases hu : u.1 = x₁ ∨ u.1 = x₂ <;> simp [f, hu, hcol₁, hcol₂]
  obtain ⟨c, hcL, hext⟩ := exists_respectsList_extending_all hplus U c₀ hc₀L
  have hy₁_not : ¬ (y₁ = x₁ ∨ y₁ = x₂) := by
    rintro (h | h) <;> [exact hxy_ne (Or.inl rfl) (Or.inl rfl) h.symm;
      exact hxy_ne (Or.inr rfl) (Or.inl rfl) h.symm]
  have hy₂_not : ¬ (y₂ = x₁ ∨ y₂ = x₂) := by
    rintro (h | h) <;> [exact hxy_ne (Or.inl rfl) (Or.inr rfl) h.symm;
      exact hxy_ne (Or.inr rfl) (Or.inr rfl) h.symm]
  exact ⟨c, hcL,
    (hext ⟨x₁, by simp [U]⟩).trans (by change f ⟨x₁, _⟩ = col₁; simp [f]),
    (hext ⟨x₂, by simp [U]⟩).trans (by change f ⟨x₂, _⟩ = col₁; simp [f]),
    (hext ⟨y₁, by simp [U]⟩).trans (by change f ⟨y₁, _⟩ = col₂; simp [f, hy₁_not]),
    (hext ⟨y₂, by simp [U]⟩).trans (by change f ⟨y₂, _⟩ = col₂; simp [f, hy₂_not])⟩

/-- Claim `clm1A` helper (distinct-colour case): if `a` and `b` admit disjoint very good pairs
with `a x₁ ≠ b y₁`, then `a` recolours to `b` in at most `3(n-2)^2 + 5(n-2)` steps. -/
theorem disjoint_veryGoodPairs_exists_seq_of_ne [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ)
    {S : Finset α} (hS : S.card = Δ + 1) {a b : G.Coloring α}
    (ha : a.RespectsList (fun _ ↦ S)) (hb : b.RespectsList (fun _ ↦ S))
    {v₁ x₁ x₂ v₂ y₁ y₂ : V}
    (hvg_a : IsVeryGoodPair G a v₁ x₁ x₂) (hvg_b : IsVeryGoodPair G b v₂ y₁ y₂)
    (hdisj : ({x₁, x₂} : Set V) ∩ {y₁, y₂} = ∅) (hne : a x₁ ≠ b y₁) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom (fun _ ↦ S) a b seq ∧
      seq.length - 1 ≤ 3 * (Fintype.card V - 2) ^ 2 + 5 * (Fintype.card V - 2) := by
  have hplus := isPlusList_const_of_isRegular hreg hS
  obtain ⟨c, hcL, hcx₁, hcx₂, hcy₁, hcy₂⟩ := exists_extending_two_pairs hplus
    hvg_a.1.not_adj hvg_b.1.not_adj hdisj (ha x₁) (hb y₁) hne
  have hvgc_a : IsVeryGoodPair G c v₁ x₁ x₂ :=
    ⟨⟨hvg_a.1.1, hvg_a.1.2.1, hvg_a.1.2.2.1, hcx₁.trans hcx₂.symm⟩, hvg_a.2⟩
  have hvgc_b : IsVeryGoodPair G c v₂ y₁ y₂ :=
    ⟨⟨hvg_b.1.1, hvg_b.1.2.1, hvg_b.1.2.2.1, hcy₁.trans hcy₂.symm⟩, hvg_b.2⟩
  obtain ⟨seq₁, hseq₁, _, _⟩ := twomatch_exists_seq hplus ha hcL hvg_a hvgc_a hcx₁.symm
  obtain ⟨seq₂, hseq₂, _, _⟩ := twomatch_exists_seq hplus hcL hb hvgc_b hvg_b hcy₁
  refine ⟨seq₁ ++ seq₂.tail, hseq₁.append hseq₂, ?_⟩
  rw [append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil]
  omega

/-- Claim `clm1A` helper (general case): if `G` is `Δ`-regular (`Δ ≥ 3`) and `a, b` are
`(Δ + 1)`-colourings admitting disjoint very good pairs, then `a` recolours to `b` in at most
`6(n-2)^2 + 10(n-2)` steps. -/
theorem disjoint_veryGoodPairs_exists_seq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) (hΔ : 3 ≤ Δ)
    {S : Finset α} (hS : S.card = Δ + 1) {a b : G.Coloring α}
    (ha : a.RespectsList (fun _ ↦ S)) (hb : b.RespectsList (fun _ ↦ S))
    {v₁ x₁ x₂ v₂ y₁ y₂ : V}
    (hvg_a : IsVeryGoodPair G a v₁ x₁ x₂) (hvg_b : IsVeryGoodPair G b v₂ y₁ y₂)
    (hdisj : ({x₁, x₂} : Set V) ∩ {y₁, y₂} = ∅) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom (fun _ ↦ S) a b seq ∧
      seq.length - 1 ≤ 6 * (Fintype.card V - 2) ^ 2 + 10 * (Fintype.card V - 2) := by
  classical
  by_cases hne : a x₁ ≠ b y₁
  · obtain ⟨seq, hseq, hlen⟩ :=
      disjoint_veryGoodPairs_exists_seq_of_ne hreg hS ha hb hvg_a hvg_b hdisj hne
    exact ⟨seq, hseq, hlen.trans (by omega)⟩
  · push Not at hne
    have hplus := isPlusList_const_of_isRegular hreg hS
    have hcol₁ : a x₁ ∈ S := ha x₁
    have hS₂ : 0 < (S.erase (a x₁)).card := by rw [Finset.card_erase_of_mem hcol₁, hS]; omega
    obtain ⟨col₂, hcol₂_mem⟩ := Finset.card_pos.mp hS₂
    obtain ⟨h₂₁, _⟩ := Finset.mem_erase.mp hcol₂_mem
    have hS₃ : 0 < ((S.erase (a x₁)).erase col₂).card := by
      rw [Finset.card_erase_of_mem hcol₂_mem, Finset.card_erase_of_mem hcol₁, hS]; omega
    obtain ⟨col₃, hcol₃_mem⟩ := Finset.card_pos.mp hS₃
    obtain ⟨h₃₂, hcol₃_mem'⟩ := Finset.mem_erase.mp hcol₃_mem
    obtain ⟨h₃₁, hcol₃⟩ := Finset.mem_erase.mp hcol₃_mem'
    obtain ⟨c, hcL, hcx₁, hcx₂, hcy₁, hcy₂⟩ := exists_extending_two_pairs hplus
      hvg_a.1.not_adj hvg_b.1.not_adj hdisj hcol₃ (Finset.mem_erase.mp hcol₂_mem).2 h₃₂
    have hvg_ca : IsVeryGoodPair G c v₁ x₁ x₂ :=
      ⟨⟨hvg_a.1.1, hvg_a.1.2.1, hvg_a.1.2.2.1, hcx₁.trans hcx₂.symm⟩, hvg_a.2⟩
    have hvg_cb : IsVeryGoodPair G c v₂ y₁ y₂ :=
      ⟨⟨hvg_b.1.1, hvg_b.1.2.1, hvg_b.1.2.2.1, hcy₁.trans hcy₂.symm⟩, hvg_b.2⟩
    obtain ⟨s₁, hs₁, _⟩ := disjoint_veryGoodPairs_exists_seq_of_ne hreg hS ha hcL hvg_a hvg_cb
      hdisj (by rw [hcy₁]; exact h₂₁.symm)
    obtain ⟨s₂, hs₂, _⟩ := disjoint_veryGoodPairs_exists_seq_of_ne hreg hS hcL hb hvg_ca hvg_b
      hdisj (by rw [hcx₁, ← hne]; exact h₃₁)
    refine ⟨s₁ ++ s₂.tail, hs₁.append hs₂, ?_⟩
    rw [append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil]
    omega

end TwomatchAndDisjoint

section ThreeConnected

variable {V α : Type*}

private lemma three_le_of_isVertexConnected_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hconn3 : G.IsVertexConnected 3)
    (hreg : G.IsRegularOfDegree Δ) : 3 ≤ Δ := by
  classical
  have hcard4 : 4 ≤ Fintype.card V := by simpa using hconn3.add_one_le_natCard
  obtain ⟨v⟩ := hconn3.nonempty
  by_contra hlt
  push Not at hlt
  have hdeg : G.degree v = Δ := hreg.degree_eq v
  have hcard_lt : (insert v (G.neighborFinset v)).card < Fintype.card V := by
    calc (insert v (G.neighborFinset v)).card
        ≤ (G.neighborFinset v).card + 1 := Finset.card_insert_le _ _
      _ = Δ + 1 := by rw [G.card_neighborFinset_eq_degree, hdeg]
      _ < 4 := by omega
      _ ≤ Fintype.card V := hcard4
  have hne_sdiff : (Finset.univ \ insert v (G.neighborFinset v)).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  obtain ⟨u, hu_sdiff⟩ := hne_sdiff
  have hu := Finset.mem_sdiff.mp hu_sdiff |>.2
  simp only [Finset.mem_insert, mem_neighborFinset, not_or] at hu
  have hs_card : (G.neighborSet v).encard < (3 : ℕ∞) := by
    rw [G.encard_neighborSet, hdeg]
    exact_mod_cast hlt
  have hpre := (isVertexConnected_iff.mp hconn3).2 hs_card
  have hv_mem : v ∈ (G.neighborSet v)ᶜ := by simp
  have hu_mem : u ∈ (G.neighborSet v)ᶜ := hu.2
  obtain ⟨p⟩ := hpre ⟨v, hv_mem⟩ ⟨u, hu_mem⟩
  cases p with
  | nil => exact hu.1 rfl
  | @cons _ w _ hadj _ => exact w.2 hadj

private lemma isVeryGoodPair_of_isVertexConnected_three {G : SimpleGraph V}
    (hconn3 : G.IsVertexConnected 3) {a : G.Coloring α} {v w₁ w₂ : V}
    (hgp : IsGoodPair G a v w₁ w₂) : IsVeryGoodPair G a v w₁ w₂ := by
  have hcard4 : 4 ≤ ENat.card V := by
    have h := hconn3.add_one_le_card
    norm_num at h
    exact h
  have hs_card : ({w₁, w₂} : Set V).encard < (3 : ℕ∞) := by
    have hle : ({w₁, w₂} : Set V).encard ≤ 2 :=
      (Set.encard_insert_le {w₂} w₁).trans (by norm_num)
    exact lt_of_le_of_lt hle (by decide)
  have hpre := (isVertexConnected_iff.mp hconn3).2 hs_card
  have hne : Nonempty (({w₁, w₂} : Set V)ᶜ : Set V) := by
    by_contra h
    rw [nonempty_subtype, not_exists] at h
    have huniv : (Set.univ : Set V) ⊆ ({w₁, w₂} : Set V) := fun z _ ↦ by
      by_contra hz; exact h z hz
    have hle : ENat.card V ≤ 2 := by
      calc ENat.card V = (Set.univ : Set V).encard := (Set.encard_univ V).symm
        _ ≤ ({w₁, w₂} : Set V).encard := Set.encard_le_encard huniv
        _ ≤ 2 := (Set.encard_insert_le {w₂} w₁).trans (by norm_num)
    exact absurd (hcard4.trans hle) (by decide)
  exact ⟨hgp, ⟨hpre⟩⟩

/-- Lemma `3connected-reg-lem` (sequence form): any two unfrozen `(Δ + 1)`-colourings `a` and `b`
of a `3`-connected `Δ`-regular graph can be recoloured into one another in at most `6n^2` steps.
-/
theorem threeConnected_regular_exists_seq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hconn3 : G.IsVertexConnected 3) (hreg : G.IsRegularOfDegree Δ)
    {S : Finset α} (hS : S.card = Δ + 1) {a b : G.Coloring α}
    (ha : a.RespectsList (fun _ ↦ S)) (hb : b.RespectsList (fun _ ↦ S))
    (hua : IsColoringUnfrozen G (fun _ ↦ S) a) (hub : IsColoringUnfrozen G (fun _ ↦ S) b) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom (fun _ ↦ S) a b seq ∧
      seq.length - 1 ≤ 6 * Fintype.card V ^ 2 := by
  have hΔ : 3 ≤ Δ := three_le_of_isVertexConnected_three hconn3 hreg
  have hconn : G.Connected := hconn3.connected (by decide)
  have hplus := isPlusList_const_of_isRegular hreg hS
  obtain ⟨v, hv⟩ := hua
  obtain ⟨w₁, w₂, hgp_a⟩ := exists_isGoodPair_of_isVertexUnfrozen hS ha (hreg.degree_eq v) hv
  have hvg_a := isVeryGoodPair_of_isVertexConnected_three hconn3 hgp_a
  obtain ⟨b', seq₁, hseq₁, hwb', hlen₁⟩ :=
    exists_unfrozen_at_of_isColoringUnfrozen hconn hplus hb hub w₁
  have hb'L : b'.RespectsList (fun _ ↦ S) := hseq₁.2 b' (List.mem_of_getLast? hseq₁.1.2.2)
  obtain ⟨x₁, x₂, hgp_b⟩ := exists_isGoodPair_of_isVertexUnfrozen hS hb'L (hreg.degree_eq w₁) hwb'
  have hvg_b := isVeryGoodPair_of_isVertexConnected_three hconn3 hgp_b
  have hdisj : ({w₁, w₂} : Set V) ∩ {x₁, x₂} = ∅ := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) (rfl | rfl)
    · exact hgp_b.2.1.ne rfl
    · exact hgp_b.2.2.1.ne rfl
    · exact hgp_a.not_adj hgp_b.2.1
    · exact hgp_a.not_adj hgp_b.2.2.1
  obtain ⟨seq₂, hseq₂, hlen₂⟩ :=
    disjoint_veryGoodPairs_exists_seq hreg hΔ hS ha hb'L hvg_a hvg_b hdisj
  refine ⟨seq₂ ++ seq₁.reverse.tail, hseq₂.append hseq₁.reverse, ?_⟩
  rw [append_length_sub_one hseq₂.1.ne_nil hseq₁.reverse.1.ne_nil, List.length_reverse]
  have hcard4 : 4 ≤ Fintype.card V := by simpa using hconn3.add_one_le_natCard
  have hq := quad_bound_helper (n := Fintype.card V) (by omega)
  omega

/-- Lemma `3connected-reg-lem` (`ListRecoloringEquiv` form). -/
theorem threeConnected_regular_equiv [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hconn3 : G.IsVertexConnected 3) (hreg : G.IsRegularOfDegree Δ)
    {S : Finset α} (hS : S.card = Δ + 1) {a b : G.Coloring α}
    (ha : a.RespectsList (fun _ ↦ S)) (hb : b.RespectsList (fun _ ↦ S))
    (hua : IsColoringUnfrozen G (fun _ ↦ S) a) (hub : IsColoringUnfrozen G (fun _ ↦ S) b) :
    ListRecoloringEquiv G (fun _ ↦ S) a b :=
  let ⟨_, hseq, _⟩ := threeConnected_regular_exists_seq hconn3 hreg hS ha hb hua hub
  hseq.equiv

/-- Lemma `3connected-reg-lem` (preconnectedness of the unfrozen reconfiguration graph). -/
theorem threeConnected_regular_unfrozen_preconnected [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hconn3 : G.IsVertexConnected 3)
    (hreg : G.IsRegularOfDegree Δ) {S : Finset α} (hS : S.card = Δ + 1) :
    (unfrozenListRecoloringGraph G (fun _ ↦ S)).Preconnected :=
  fun ⟨_, ha, hua⟩ ⟨_, hb, hub⟩ ↦
    (threeConnected_regular_equiv hconn3 hreg hS ha hb hua hub).unfrozen_reachable hua hub

end ThreeConnected

end Papers.arxiv_2505_08020
