module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrin E. Ruth, Maria K. Cameron, "Theory
   and algorithms for clusters of cycles in graphs for material networks", arXiv:2511.09732,
   https://arxiv.org/abs/2511.09732v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09732.CyclePairOverlap

import Mathlib.Tactic.Linarith

/-!
# Pairwise Cycle Simplification and MCB Postprocessing

This module formalizes Theorem `Thm:MCB_Pair_Swap` (`L3070–3077` and Appendix B.2 proof
`L4093–4148`) and Algorithm `alg:merge_MCB` (`L3087–3098`) of Perrin E. Ruth and Maria K. Cameron,
*Theory and algorithms for clusters of cycles in graphs for material networks*
(`arXiv:2511.09732v1`).

## Main declarations

* `mcb_pair_swap_of_nonempty`: for any distinct intersecting cycles `C₁ ≠ C₂` in an MCB `M`,
  there exists `C₁'` such that `insert C₁' (M.erase C₁)` is an MCB and
  `IntersectsOverSinglePath G C₁' C₂`.
* `mcb_pair_swap`: formulation of `Thm:MCB_Pair_Swap` assuming
  `2 ≤ (cycleVerts C₁ ∩ cycleVerts C₂).card`.
* `mergeMCBStep`, `mergeMCBRun`, `isMCB_mergeMCBStep`, `isMCB_mergeMCBRun`: iterative MCB
  pair-merging postprocessing (`alg:merge_MCB`), preserving `IsMCB` at every step.

## Source correspondence

Corresponds to `Exchangeable_Cycles_ArXiv.tex`:
* `\label{Thm:MCB_Pair_Swap}` (`L3070–3077`, `L4093–4148`): `mcb_pair_swap_of_nonempty`,
  `mcb_pair_swap`.
* `\label{alg:merge_MCB}` (`L3087–3098`): `mergeMCBStep`, `mergeMCBRun`, `isMCB_mergeMCBStep`,
  `isMCB_mergeMCBRun`.

## Formalization Notes

None for Theorem `Thm:MCB_Pair_Swap` or Algorithm `alg:merge_MCB` (`arXiv:2511.09732v1`).
Note that `L3100` explicitly records that global termination of `alg:merge_MCB` with every pair
sharing at most one path is open; accordingly we formalize the step invariant `isMCB_mergeMCBRun`.
-/

public section

namespace Papers.arxiv_2511_09732

open SimpleGraph Finset

section SwapHelpers

private lemma zmod2_add_self_cps {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h := add_smul (1 : ZMod 2) 1 x
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11, zero_smul, one_smul] at h; exact h.symm

private lemma pairwise_rel_of_ne_cps {α : Type*} {R : α → α → Prop}
    (hsymm : ∀ ⦃a b⦄, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: xs, hp, a, b, ha, hb, hne => by
    rw [List.pairwise_cons] at hp; rw [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hne
    · exact hp.1 b hb
    · exact hsymm (hp.1 a ha)
    · exact pairwise_rel_of_ne_cps hsymm hp.2 ha hb hne

private lemma take_finRange_succ_cps {k m : ℕ} (hm : m + 1 ≤ k) :
    (List.finRange k).take (m + 1) = (List.finRange k).take m ++ [⟨m, hm⟩] := by
  have hlen : m < (List.finRange k).length := by simp; omega
  rw [List.take_add_one, List.getElem?_eq_getElem hlen]; simp [List.getElem_finRange]

private lemma support_tail_left_nodup_cps {V : Type*} {G : SimpleGraph V}
    {γ₁ γ₂ : SimpleCycle G} (d : CycleIntersectionDecomp G γ₁ γ₂) :
    ((List.finRange d.k).flatMap
      fun i ↦ (d.P i).support.tail ++ (d.Q₁ i).support.tail).Nodup := by
  rw [← support_tail_stitchWalk, ← d.w₁_eq]; exact d.hw₁.support_nodup

private lemma support_tail_right_nodup_cps {V : Type*} {G : SimpleGraph V}
    {γ₁ γ₂ : SimpleCycle G} (d : CycleIntersectionDecomp G γ₁ γ₂) :
    ((List.finRange d.k).flatMap
      fun i ↦ (d.P i).support.tail ++ (d.Q₂ i).support.tail).Nodup := by
  rw [← support_tail_stitchWalk, ← d.w₂_eq]; exact d.hw₂.support_nodup

private lemma decomp_P_support_tail_disjoint {V : Type*} {G : SimpleGraph V}
    {γ₁ γ₂ : SimpleCycle G} (d : CycleIntersectionDecomp G γ₁ γ₂)
    {i j : Fin d.k} (hij : i ≠ j) :
    (d.P i).support.tail.Disjoint (d.P j).support.tail := by
  have hp := (List.nodup_flatMap.mp (support_tail_left_nodup_cps d)).2
  have hd := pairwise_rel_of_ne_cps (fun _ _ h ↦ h.symm) hp
    (List.mem_finRange i) (List.mem_finRange j) hij
  exact fun x h1 h2 ↦ hd (List.mem_append_left _ h1) (List.mem_append_left _ h2)

private lemma decomp_Q₁_support_tail_disjoint {V : Type*} {G : SimpleGraph V}
    {γ₁ γ₂ : SimpleCycle G} (d : CycleIntersectionDecomp G γ₁ γ₂)
    {i j : Fin d.k} (hij : i ≠ j) :
    (d.Q₁ i).support.tail.Disjoint (d.Q₁ j).support.tail := by
  have hp := (List.nodup_flatMap.mp (support_tail_left_nodup_cps d)).2
  have hd := pairwise_rel_of_ne_cps (fun _ _ h ↦ h.symm) hp
    (List.mem_finRange i) (List.mem_finRange j) hij
  exact fun x h1 h2 ↦ hd (List.mem_append_right _ h1) (List.mem_append_right _ h2)

private lemma decomp_Q₂_support_tail_disjoint {V : Type*} {G : SimpleGraph V}
    {γ₁ γ₂ : SimpleCycle G} (d : CycleIntersectionDecomp G γ₁ γ₂)
    {i j : Fin d.k} (hij : i ≠ j) :
    (d.Q₂ i).support.tail.Disjoint (d.Q₂ j).support.tail := by
  have hp := (List.nodup_flatMap.mp (support_tail_right_nodup_cps d)).2
  have hd := pairwise_rel_of_ne_cps (fun _ _ h ↦ h.symm) hp
    (List.mem_finRange i) (List.mem_finRange j) hij
  exact fun x h1 h2 ↦ hd (List.mem_append_right _ h1) (List.mem_append_right _ h2)

private lemma decomp_P_Q₁_support_tail_disjoint {V : Type*} {G : SimpleGraph V}
    {γ₁ γ₂ : SimpleCycle G} (d : CycleIntersectionDecomp G γ₁ γ₂) (i j : Fin d.k) :
    (d.P i).support.tail.Disjoint (d.Q₁ j).support.tail := by
  have hnd := List.nodup_flatMap.mp (support_tail_left_nodup_cps d)
  by_cases hij : i = j
  · subst hij
    have hd := (List.nodup_append.mp (hnd.1 i (List.mem_finRange i))).2.2
    exact fun x h1 h2 ↦ hd x h1 x h2 rfl
  · have hd := pairwise_rel_of_ne_cps (fun _ _ h ↦ h.symm) hnd.2
      (List.mem_finRange i) (List.mem_finRange j) hij
    exact fun x h1 h2 ↦ hd (List.mem_append_left _ h1) (List.mem_append_right _ h2)

private lemma decomp_P_Q₂_support_tail_disjoint {V : Type*} {G : SimpleGraph V}
    {γ₁ γ₂ : SimpleCycle G} (d : CycleIntersectionDecomp G γ₁ γ₂) (i j : Fin d.k) :
    (d.P i).support.tail.Disjoint (d.Q₂ j).support.tail := by
  have hnd := List.nodup_flatMap.mp (support_tail_right_nodup_cps d)
  by_cases hij : i = j
  · subst hij
    have hd := (List.nodup_append.mp (hnd.1 i (List.mem_finRange i))).2.2
    exact fun x h1 h2 ↦ hd x h1 x h2 rfl
  · have hd := pairwise_rel_of_ne_cps (fun _ _ h ↦ h.symm) hnd.2
      (List.mem_finRange i) (List.mem_finRange j) hij
    exact fun x h1 h2 ↦ hd (List.mem_append_left _ h1) (List.mem_append_right _ h2)

private lemma decomp_Q₁_Q₂_support_tail_disjoint {V : Type*} {G : SimpleGraph V}
    {γ₁ γ₂ : SimpleCycle G} (d : CycleIntersectionDecomp G γ₁ γ₂)
    (hk1 : 1 < d.k) {i j : Fin d.k} (hij : i ≠ j) :
    (d.Q₁ i).support.tail.Disjoint (d.Q₂ j).support.tail := by
  intro x hx1 hx2
  obtain ⟨hx1e, hx2e⟩ :=
    d.Q₁_Q₂_support_inter (List.mem_of_mem_tail hx1) (List.mem_of_mem_tail hx2)
  have hbi : d.b i ∉ (d.Q₁ i).support.tail := by
    have hnd := (d.Q₁_isPath (Or.inl hk1) i).support_nodup
    rw [← List.cons_head_tail (d.Q₁ i).support_ne_nil, List.nodup_cons, Walk.head_support] at hnd
    exact hnd.1
  have hbj : d.b j ∉ (d.Q₂ j).support.tail := by
    have hnd := (d.Q₂_isPath (Or.inl hk1) j).support_nodup
    rw [← List.cons_head_tail (d.Q₂ j).support_ne_nil, List.nodup_cons, Walk.head_support] at hnd
    exact hnd.1
  have ha1 : x = d.a (cycNext d.hk i) := hx1e.resolve_left (fun h ↦ hbi (h ▸ hx1))
  have ha2 : x = d.a (cycNext d.hk j) := hx2e.resolve_left (fun h ↦ hbj (h ▸ hx2))
  exact hij (cycNext_injective d.hk (d.a_injective (ha1.symm.trans ha2)))

private lemma walk_mem_support_iff_edges {V : Type*} {G : SimpleGraph V}
    {u : V} {w : G.Walk u u} (hw : w.IsCycle) (x : V) :
    x ∈ w.support ↔ ∃ e ∈ (SimpleCycle.ofWalk w hw).edges, x ∈ e := by
  rw [cycleWalk_mem_support_iff hw rfl x]

private lemma mergedWalk_isCycle_and_props {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {γ₁ γ₂ : SimpleCycle G}
    (d : CycleIntersectionDecomp G γ₁ γ₂) (hk2 : 2 ≤ d.k) :
    let Q' : ∀ i : Fin d.k, G.Walk (d.b i) (d.a (cycNext d.hk i)) :=
      fun i ↦ if i.val + 1 < d.k then d.Q₂ i else d.Q₁ i
    let w' := stitchWalk d.hk d.P Q'
    ∃ hw' : w'.IsCycle,
      IntersectsOverSinglePath G (SimpleCycle.ofWalk w' hw').toCycleSpace γ₂.toCycleSpace := by
  intro Q' w'
  have hk1 : 1 < d.k := by omega
  have hw' : w'.IsCycle := by
    refine isCycle_stitchWalk d.hk d.P Q' d.P_isPath ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i; dsimp only [Q']; split_ifs <;> [exact d.Q₂_pos i; exact d.Q₁_pos i]
    · intro i; dsimp only [Q']; split_ifs <;> [exact d.Q₂_isTrail i; exact d.Q₁_isTrail i]
    · intro i; dsimp only [Q']; split_ifs
      · exact d.Q₂_support_tail_nodup i
      · exact d.Q₁_support_tail_nodup i
    · intro i; dsimp only [Q']; split_ifs
      · exact d.P_Q₂_edges_disjoint i i
      · exact d.P_Q₁_edges_disjoint i i
    · intro i j hij e he1 he2
      simp only [List.mem_append] at he1 he2
      rcases he1 with hp1 | hq1 <;> rcases he2 with hp2 | hq2
      · exact d.P_edges_disjoint hij hp1 hp2
      · dsimp only [Q'] at hq2; split_ifs at hq2
        · exact d.P_Q₂_edges_disjoint i j hp1 hq2
        · exact d.P_Q₁_edges_disjoint i j hp1 hq2
      · dsimp only [Q'] at hq1; split_ifs at hq1
        · exact d.P_Q₂_edges_disjoint j i hp2 hq1
        · exact d.P_Q₁_edges_disjoint j i hp2 hq1
      · dsimp only [Q'] at hq1 hq2; split_ifs at hq1 hq2
        · exact d.Q₂_edges_disjoint hij hq1 hq2
        · exact d.Q₁_Q₂_edges_disjoint j i hq2 hq1
        · exact d.Q₁_Q₂_edges_disjoint i j hq1 hq2
        · exact d.Q₁_edges_disjoint hij hq1 hq2
    · intro i; dsimp only [Q']; split_ifs
      · exact decomp_P_Q₂_support_tail_disjoint d i i
      · exact decomp_P_Q₁_support_tail_disjoint d i i
    · intro i j hij x hx1 hx2
      simp only [List.mem_append] at hx1 hx2
      rcases hx1 with hp1 | hq1 <;> rcases hx2 with hp2 | hq2
      · exact decomp_P_support_tail_disjoint d hij hp1 hp2
      · dsimp only [Q'] at hq2; split_ifs at hq2
        · exact decomp_P_Q₂_support_tail_disjoint d i j hp1 hq2
        · exact decomp_P_Q₁_support_tail_disjoint d i j hp1 hq2
      · dsimp only [Q'] at hq1; split_ifs at hq1
        · exact decomp_P_Q₂_support_tail_disjoint d j i hp2 hq1
        · exact decomp_P_Q₁_support_tail_disjoint d j i hp2 hq1
      · dsimp only [Q'] at hq1 hq2; split_ifs at hq1 hq2
        · exact decomp_Q₂_support_tail_disjoint d hij hq1 hq2
        · exact decomp_Q₁_Q₂_support_tail_disjoint d hk1 hij.symm hq2 hq1
        · exact decomp_Q₁_Q₂_support_tail_disjoint d hk1 hij hq1 hq2
        · exact decomp_Q₁_support_tail_disjoint d hij hq1 hq2
  refine ⟨hw', ?_⟩
  let γ' := SimpleCycle.ofWalk w' hw'
  let last : Fin d.k := ⟨d.k - 1, Nat.sub_lt d.hk Nat.zero_lt_one⟩
  let pref0 : G.Walk (d.a ⟨0, d.hk⟩) (d.a last) :=
    (stitchPrefix d.hk d.P d.Q₂ (d.k - 1) (Nat.sub_le d.k 1)).copy rfl
      (congrArg d.a (modFin_lt d.hk (Nat.sub_lt d.hk Nat.zero_lt_one)))
  let p : G.Walk (d.a ⟨0, d.hk⟩) (d.b last) := pref0.append (d.P last)
  have hfin : List.finRange d.k = (List.finRange d.k).take (d.k - 1) ++ [last] := by
    have h1 := take_finRange_succ_cps (k := d.k) (m := d.k - 1) (by omega)
    calc List.finRange d.k
        = (List.finRange d.k).take ((d.k - 1) + 1) := by
          rw [List.take_of_length_le (by simp; omega)]
      _ = (List.finRange d.k).take (d.k - 1) ++ [last] := h1
  have hp_edges : p.edges =
      ((List.finRange d.k).take (d.k - 1)).flatMap (fun i ↦ (d.P i).edges ++ (d.Q₂ i).edges) ++
        (d.P last).edges := by
    dsimp only [p, pref0]
    rw [Walk.edges_append, Walk.edges_copy, edges_stitchPrefix]
  have hp_tail : p.support.tail =
      ((List.finRange d.k).take (d.k - 1)).flatMap
        (fun i ↦ (d.P i).support.tail ++ (d.Q₂ i).support.tail) ++ (d.P last).support.tail := by
    dsimp only [p, pref0]
    rw [Walk.tail_support_append, Walk.support_copy, support_tail_stitchPrefix]
  have hw₂_tail : d.w₂.support.tail = p.support.tail ++ (d.Q₂ last).support.tail := by
    rw [d.w₂_eq, support_tail_stitchWalk]
    conv_lhs => rw [hfin, List.flatMap_append, List.flatMap_singleton]
    rw [hp_tail, List.append_assoc]
  have hnx_last : cycNext d.hk last = ⟨0, d.hk⟩ := Fin.ext (by
    change ((d.k - 1) + 1) % d.k = 0; rw [Nat.sub_add_cancel d.hk, Nat.mod_self])
  have ha0_in_Q₂ : d.a ⟨0, d.hk⟩ ∈ (d.Q₂ last).support.tail := by
    have hnil : ¬ (d.Q₂ last).Nil := Walk.not_nil_iff_lt_length.mpr (d.Q₂_pos last)
    have hend := (d.Q₂ last).end_mem_tail_support hnil
    exact congrArg d.a hnx_last ▸ hend
  have hp_isPath : p.IsPath := by
    have hnd := d.hw₂.support_nodup
    rw [hw₂_tail, List.nodup_append] at hnd
    rw [Walk.isPath_def, ← List.cons_head_tail p.support_ne_nil, List.nodup_cons, Walk.head_support]
    exact ⟨fun ha ↦ hnd.2.2 _ ha _ ha0_in_Q₂ rfl, hnd.1⟩
  have hmem_take : ∀ i : Fin d.k, i ∈ (List.finRange d.k).take (d.k - 1) ↔ i.val + 1 < d.k := by
    intro i; rw [List.mem_iff_getElem]; constructor
    · rintro ⟨j, hj, rfl⟩; rw [List.length_take, List.length_finRange] at hj
      rw [List.getElem_take, List.getElem_finRange]; dsimp; omega
    · intro hi
      refine ⟨i.val, by rw [List.length_take, List.length_finRange]; omega, ?_⟩
      rw [List.getElem_take, List.getElem_finRange]; exact Fin.ext rfl
  have hp_mem_edges : ∀ e : Sym2 V,
      e ∈ p.edges ↔ (∃ i : Fin d.k, e ∈ (d.P i).edges) ∨
        (∃ i : Fin d.k, i.val + 1 < d.k ∧ e ∈ (d.Q₂ i).edges) := by
    intro e; rw [hp_edges, List.mem_append, List.mem_flatMap]
    simp only [hmem_take, List.mem_append]
    constructor
    · rintro (⟨i, hi, hep | heq⟩ | hel)
      · exact Or.inl ⟨i, hep⟩
      · exact Or.inr ⟨i, hi, heq⟩
      · exact Or.inl ⟨last, hel⟩
    · rintro (⟨i, hei⟩ | ⟨i, hi, hei⟩)
      · by_cases hi' : i.val + 1 < d.k
        · exact Or.inl ⟨i, hi', Or.inl hei⟩
        · have hil : i = last := Fin.ext (by have := i.isLt; change i.val = d.k - 1; omega)
          exact Or.inr (hil ▸ hei)
      · exact Or.inl ⟨i, hi, Or.inr hei⟩
  have hp_mem_support : ∀ x : V,
      x ∈ p.support ↔ x ∈ (d.P last).support ∨
        (x = d.a ⟨0, d.hk⟩ ∨
          ∃ i : Fin d.k, i.val < d.k - 1 ∧ (x ∈ (d.P i).support ∨ x ∈ (d.Q₂ i).support)) := by
    intro x; dsimp only [p, pref0]
    rw [Walk.mem_support_append_iff, Walk.support_copy, mem_support_stitchPrefix_iff, or_comm]
  refine ⟨d.a ⟨0, d.hk⟩, d.b last, p, hp_isPath, ?_, ?_⟩
  · intro x
    simp only [mem_cycleVerts_iff, cycleEdges_simpleCycle]
    rw [← walk_mem_support_iff_edges hw' x, ← d.mem_support_right_iff x, hp_mem_support x]
    constructor
    · rintro (hxP | rfl | ⟨i, hi, hxi⟩)
      · exact ⟨(mem_support_stitchWalk_iff d.hk d.P Q' x).mpr ⟨last, Or.inl hxP⟩,
          d.w₂_eq ▸ (mem_support_stitchWalk_iff d.hk d.P d.Q₂ x).mpr ⟨last, Or.inl hxP⟩⟩
      · exact ⟨(mem_support_stitchWalk_iff d.hk d.P Q' _).mpr
            ⟨⟨0, d.hk⟩, Or.inl (d.P ⟨0, d.hk⟩).start_mem_support⟩,
          d.w₂_eq ▸ (mem_support_stitchWalk_iff d.hk d.P d.Q₂ _).mpr
            ⟨⟨0, d.hk⟩, Or.inl (d.P ⟨0, d.hk⟩).start_mem_support⟩⟩
      · have hi' : i.val + 1 < d.k := by omega
        have hqeq : Q' i = d.Q₂ i := by dsimp only [Q']; simp [hi']
        exact ⟨(mem_support_stitchWalk_iff d.hk d.P Q' x).mpr ⟨i, hqeq ▸ hxi⟩,
          d.w₂_eq ▸ (mem_support_stitchWalk_iff d.hk d.P d.Q₂ x).mpr ⟨i, hxi⟩⟩
    · rintro ⟨hxw', hxw₂⟩
      rw [mem_support_stitchWalk_iff] at hxw'
      obtain ⟨i, hxi | hxi⟩ := hxw'
      · by_cases hi : i.val < d.k - 1
        · exact Or.inr (Or.inr ⟨i, hi, Or.inl hxi⟩)
        · have hil : i = last := Fin.ext (by have := i.isLt; change i.val = d.k - 1; omega)
          exact Or.inl (hil ▸ hxi)
      · by_cases hi : i.val + 1 < d.k
        · have hqeq : Q' i = d.Q₂ i := by dsimp only [Q']; simp [hi]
          exact Or.inr (Or.inr ⟨i, by omega, Or.inr (hqeq ▸ hxi)⟩)
        · have hil : i = last := Fin.ext (by have := i.isLt; change i.val = d.k - 1; omega)
          subst hil
          have hqeq : Q' last = d.Q₁ last := by
            dsimp only [Q', last]; rw [ite_eq_right_iff]; intro h; omega
          rw [hqeq] at hxi
          by_cases hxb : x = d.b last
          · exact Or.inl (hxb ▸ (d.P last).end_mem_support)
          · by_cases hxa : x = d.a (cycNext d.hk last)
            · exact Or.inr (Or.inl (hxa.trans (congrArg d.a hnx_last)))
            · exact absurd hxw₂ (d.Q₁_internal_notMem_right last hxi hxb hxa)
  · intro e
    simp only [cycleEdges_simpleCycle, SimpleCycle.mem_edges_ofWalk_iff]
    rw [d.mem_edges_right_iff e, hp_mem_edges e]
    constructor
    · rintro (⟨i, hei⟩ | ⟨i, hi, hei⟩)
      · exact ⟨(mem_edges_stitchWalk_iff d.hk d.P Q' e).mpr ⟨i, Or.inl hei⟩,
          d.w₂_eq ▸ (mem_edges_stitchWalk_iff d.hk d.P d.Q₂ e).mpr ⟨i, Or.inl hei⟩⟩
      · have hqeq : Q' i = d.Q₂ i := by dsimp only [Q']; simp [hi]
        exact ⟨(mem_edges_stitchWalk_iff d.hk d.P Q' e).mpr ⟨i, Or.inr (hqeq ▸ hei)⟩,
          d.w₂_eq ▸ (mem_edges_stitchWalk_iff d.hk d.P d.Q₂ e).mpr ⟨i, Or.inr hei⟩⟩
    · rintro ⟨hew', hew₂⟩
      rw [mem_edges_stitchWalk_iff] at hew'
      obtain ⟨i, hei | hei⟩ := hew'
      · exact Or.inl ⟨i, hei⟩
      · by_cases hi : i.val + 1 < d.k
        · have hqeq : Q' i = d.Q₂ i := by dsimp only [Q']; simp [hi]
          exact Or.inr ⟨i, hi, hqeq ▸ hei⟩
        · have hil : i = last := Fin.ext (by have := i.isLt; change i.val = d.k - 1; omega)
          subst hil
          have hqeq : Q' last = d.Q₁ last := by
            dsimp only [Q', last]; rw [ite_eq_right_iff]; intro h; omega
          exact absurd hew₂ (d.Q₁_edges_notMem_right last (hqeq ▸ hei))

private lemma pairSwap_short_prefix {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {M : Finset G.cycleSpace} (hM : IsMCB G M)
    {γ₁ γ₂ : SimpleCycle G} (hγ₁M : γ₁.toCycleSpace ∈ M)
    (d : CycleIntersectionDecomp G γ₁ γ₂) (hk2 : 2 ≤ d.k)
    (hpre : ∀ i : Fin d.k, i.val + 1 < d.k →
      (d.Q₁ i).length = (d.Q₂ i).length ∧ (d.Q₁ i).length + (d.Q₂ i).length < γ₁.length) :
    ∃ C₁' : G.cycleSpace,
      IsMCB G (insert C₁' (M.erase γ₁.toCycleSpace)) ∧
      IntersectsOverSinglePath G C₁' γ₂.toCycleSpace := by
  let Q' : ∀ i : Fin d.k, G.Walk (d.b i) (d.a (cycNext d.hk i)) :=
    fun i ↦ if i.val + 1 < d.k then d.Q₂ i else d.Q₁ i
  let w' := stitchWalk d.hk d.P Q'
  obtain ⟨hw', hsingle⟩ := mergedWalk_isCycle_and_props d hk2
  let γ' := SimpleCycle.ofWalk w' hw'
  have hγ'_len : γ'.length = γ₁.length := by
    rw [SimpleCycle.length_ofWalk, length_stitchWalk, ← d.sum_lengths_left,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Q']; split_ifs with hi
    · rw [(hpre i hi).1]
    · rfl
  have hbne : ∀ i : Fin d.k, d.b i ≠ d.a (cycNext d.hk i) := d.b_ne_a_cycNext (by omega)
  let ce : Fin d.k → SimpleCycle G := fun i ↦
    SimpleCycle.ofWalk ((d.Q₁ i).append (d.Q₂ i).reverse) (d.Q_union_isCycle i (hbne i))
  have hce_ed : ∀ (i : Fin d.k) (e : Sym2 V),
      e ∈ (ce i).edges ↔ e ∈ (d.Q₁ i).edges ∨ e ∈ (d.Q₂ i).edges := fun i e ↦ by
    rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_append, List.mem_append, Walk.edges_reverse,
      List.mem_reverse]
  have hce_dj : ∀ i ∈ (Finset.univ : Finset (Fin d.k)), ∀ j ∈ (Finset.univ : Finset (Fin d.k)),
      i ≠ j → Disjoint (ce i).edges (ce j).edges := fun i _ j _ hij ↦ by
    rw [Finset.disjoint_left]; intro e hei hej
    rcases (hce_ed i e).mp hei with h1 | h1 <;> rcases (hce_ed j e).mp hej with h2 | h2
    · exact d.Q₁_edges_disjoint hij h1 h2
    · exact d.Q₁_Q₂_edges_disjoint i j h1 h2
    · exact d.Q₁_Q₂_edges_disjoint j i h2 h1
    · exact d.Q₂_edges_disjoint hij h1 h2
  have hce_inj : Function.Injective (fun i : Fin d.k ↦ (ce i).toCycleSpace) := by
    intro i j hij; by_contra hne
    have heq_ed : (ce i).edges = (ce j).edges := by
      simpa [cycleEdges_simpleCycle] using congrArg cycleEdges hij
    obtain ⟨e, he⟩ :=
      List.exists_mem_of_length_pos (by rw [Walk.length_edges]; exact d.Q₁_pos i)
    have hej : e ∈ (ce j).edges := heq_ed ▸ (hce_ed i e).mpr (Or.inl he)
    exact Finset.disjoint_left.mp (hce_dj i (Finset.mem_univ i) j (Finset.mem_univ j) hne)
      ((hce_ed i e).mpr (Or.inl he)) hej
  let S_idx : Finset (Fin d.k) := Finset.univ.filter fun i ↦ i.val + 1 < d.k
  let Y : Finset G.cycleSpace := S_idx.image (fun i ↦ (ce i).toCycleSpace)
  have hsum_eq : γ₁.toCycleSpace = γ'.toCycleSpace + ∑ y ∈ Y, y := by
    rw [← cycleEdges_eq_iff, cycleEdges_add, cycleEdges_simpleCycle, cycleEdges_simpleCycle,
      Finset.sum_image (fun i _ j _ h ↦ hce_inj h),
      cycleEdges_sum_eq_biUnion_of_disjoint S_idx ce
        (fun i hi j hj hij ↦ hce_dj i (Finset.mem_univ i) j (Finset.mem_univ j) hij)]
    ext e
    simp only [Finset.mem_symmDiff, Finset.mem_biUnion, S_idx, Finset.mem_filter, Finset.mem_univ,
      true_and, hce_ed]
    rw [d.mem_edges_left_iff e, d.w₁_eq, mem_edges_stitchWalk_iff]
    change (∃ i : Fin d.k, e ∈ (d.P i).edges ∨ e ∈ (d.Q₁ i).edges) ↔
      (e ∈ w'.edges ∧ ¬ ∃ i : Fin d.k, i.val + 1 < d.k ∧
        (e ∈ (d.Q₁ i).edges ∨ e ∈ (d.Q₂ i).edges)) ∨
      ((∃ i : Fin d.k, i.val + 1 < d.k ∧ (e ∈ (d.Q₁ i).edges ∨ e ∈ (d.Q₂ i).edges)) ∧
        e ∉ w'.edges)
    have hw'_ed : ∀ x : Sym2 V, x ∈ w'.edges ↔
        (∃ i : Fin d.k, x ∈ (d.P i).edges) ∨
        (∃ i : Fin d.k, i.val + 1 < d.k ∧ x ∈ (d.Q₂ i).edges) ∨
        (∃ i : Fin d.k, ¬ i.val + 1 < d.k ∧ x ∈ (d.Q₁ i).edges) := fun x ↦ by
      rw [mem_edges_stitchWalk_iff]; constructor
      · rintro ⟨i, hi | hi⟩
        · exact Or.inl ⟨i, hi⟩
        · by_cases hit : i.val + 1 < d.k
          · have hq : Q' i = d.Q₂ i := by dsimp only [Q']; simp [hit]
            exact Or.inr (Or.inl ⟨i, hit, hq ▸ hi⟩)
          · have hq : Q' i = d.Q₁ i := by dsimp only [Q']; simp [hit]
            exact Or.inr (Or.inr ⟨i, hit, hq ▸ hi⟩)
      · rintro (⟨i, hi⟩ | ⟨i, hit, hi⟩ | ⟨i, hit, hi⟩)
        · exact ⟨i, Or.inl hi⟩
        · have hq : Q' i = d.Q₂ i := by dsimp only [Q']; simp [hit]
          exact ⟨i, Or.inr (hq ▸ hi)⟩
        · have hq : Q' i = d.Q₁ i := by dsimp only [Q']; simp [hit]
          exact ⟨i, Or.inr (hq ▸ hi)⟩
    rw [hw'_ed e]
    constructor
    · rintro ⟨i, hi | hi⟩
      · refine Or.inl ⟨Or.inl ⟨i, hi⟩, ?_⟩
        rintro ⟨j, _, hj | hj⟩
        · exact d.P_Q₁_edges_disjoint i j hi hj
        · exact d.P_Q₂_edges_disjoint i j hi hj
      · by_cases hit : i.val + 1 < d.k
        · refine Or.inr ⟨⟨i, hit, Or.inl hi⟩, ?_⟩
          rintro (⟨j, hj⟩ | ⟨j, _, hj⟩ | ⟨j, hjt, hj⟩)
          · exact d.P_Q₁_edges_disjoint j i hj hi
          · exact d.Q₁_Q₂_edges_disjoint i j hi hj
          · have hij : i ≠ j := fun h ↦ hjt (h ▸ hit)
            exact d.Q₁_edges_disjoint hij hi hj
        · refine Or.inl ⟨Or.inr (Or.inr ⟨i, hit, hi⟩), ?_⟩
          rintro ⟨j, hjt, hj | hj⟩
          · have hij : i ≠ j := fun h ↦ hit (h ▸ hjt)
            exact d.Q₁_edges_disjoint hij hi hj
          · exact d.Q₁_Q₂_edges_disjoint i j hi hj
    · rintro (⟨h1 | ⟨i, _, hi⟩ | ⟨i, _, hi⟩, hnot⟩ | ⟨⟨i, hit, hi | hi⟩, hnot⟩)
      · obtain ⟨i, hi⟩ := h1; exact ⟨i, Or.inl hi⟩
      · exact absurd ⟨i, ‹_›, Or.inr hi⟩ hnot
      · exact ⟨i, Or.inr hi⟩
      · exact ⟨i, Or.inr hi⟩
      · exact absurd (Or.inr (Or.inl ⟨i, hit, hi⟩)) hnot
  have hYlt : ∀ y ∈ Y, cycleLength y < cycleLength γ₁.toCycleSpace := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    have hi' : i.val + 1 < d.k := (Finset.mem_filter.mp hi).2
    rw [cycleLength_simpleCycle, cycleLength_simpleCycle, SimpleCycle.length_ofWalk,
      Walk.length_append, Walk.length_reverse]
    exact (hpre i hi').2
  have hγ₁rel : γ₁.toCycleSpace ∈ RelevantCycles G := mem_relevantCycles_iff.mpr ⟨M, hM, hγ₁M⟩
  have hlen_eq : cycleLength γ₁.toCycleSpace = cycleLength γ'.toCycleSpace := by
    rw [cycleLength_simpleCycle, cycleLength_simpleCycle, hγ'_len]
  have hγ'rel : γ'.toCycleSpace ∈ RelevantCycles G :=
    (mem_relevantCycles_iff_of_add_shorter hlen_eq Y hYlt hsum_eq).mp hγ₁rel
  have hsli : ShortLoopInterchangeable G γ₁.toCycleSpace γ'.toCycleSpace :=
    (shortLoopInterchangeable_def _ _).mpr ⟨hγ₁rel, hγ'rel, hlen_eq, Y, hYlt, hsum_eq⟩
  exact ⟨γ'.toCycleSpace, hsli.mcb_exchange hM hγ₁M, hsingle⟩

end SwapHelpers

section PairSwapTheorem

/-- **Pairwise MCB Cycle Simplification (`Thm:MCB_Pair_Swap`)**:
for any two distinct cycles `C₁ ≠ C₂` in an MCB `M` sharing at least one vertex, there exists a
cycle `C₁'` such that `(M \ {C₁}) ∪ {C₁'}` is an MCB and `C₁'` intersects `C₂` over a single
path (`IntersectsOverSinglePath G C₁' C₂`). -/
theorem mcb_pair_swap_of_nonempty {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {M : Finset G.cycleSpace} (hM : IsMCB G M) {C₁ C₂ : G.cycleSpace}
    (hC₁ : C₁ ∈ M) (hC₂ : C₂ ∈ M) (hCne : C₁ ≠ C₂)
    (hshare : (cycleVerts C₁ ∩ cycleVerts C₂).Nonempty) :
    ∃ C₁' : G.cycleSpace,
      IsMCB G (insert C₁' (M.erase C₁)) ∧
      IntersectsOverSinglePath G C₁' C₂ := by
  by_cases hle : cycleLength C₁ ≤ cycleLength C₂
  · obtain ⟨γ₁, γ₂, d, rfl, rfl, h1, _, _, _, hcase⟩ :=
      mcb_intersect_format_strict hM hC₁ hC₂ hCne hle hshare
    by_cases hk1 : d.k = 1
    · refine ⟨γ₁.toCycleSpace, ?_, d.intersectsOverSinglePath_of_k_eq_one hk1⟩
      rwa [Finset.insert_erase hC₁]
    · have hk2 : 2 ≤ d.k := by have := d.hk; omega
      rcases hcase with ⟨hk2', hP0, hP1, hq1, hq2⟩ | hstrict
      · let i0 : Fin d.k := ⟨0, d.hk⟩
        let i1 : Fin d.k := ⟨1, hk2'.symm ▸ Nat.one_lt_two⟩
        have hbne0 : d.b i0 ≠ d.a (cycNext d.hk i0) := d.b_ne_a_cycNext (by omega) i0
        let γ₁' := SimpleCycle.ofWalk ((d.Q₁ i0).append (d.Q₂ i0).reverse)
          (d.Q_union_isCycle i0 hbne0)
        let Q' : ∀ i : Fin d.k, G.Walk (d.b i) (d.a (cycNext d.hk i)) :=
          fun i ↦ if i.val + 1 < d.k then d.Q₂ i else d.Q₁ i
        obtain ⟨hw'', hsingle''⟩ := mergedWalk_isCycle_and_props d hk2
        let γ₁'' := SimpleCycle.ofWalk (stitchWalk d.hk d.P Q') hw''
        have hP_edges_empty : ∀ i : Fin d.k, (d.P i).edges = [] := fun i ↦ by
          have hi : i = i0 ∨ i = i1 := by
            have := i.isLt; rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : i.val < 2) with h | h
            · exact Or.inl (Fin.ext (by change i.val = 0; omega))
            · exact Or.inr (Fin.ext (by change i.val = 1; omega))
          rw [← List.length_eq_zero_iff, Walk.length_edges]
          rcases hi with rfl | rfl <;> assumption
        have hγ₁'_len : γ₁'.length = γ₁.length := by
          dsimp only [γ₁', i0]
          rw [SimpleCycle.length_ofWalk, Walk.length_append, Walk.length_reverse]
          omega
        have hγ₁''_len : γ₁''.length = γ₁.length := by
          have hsum_l := d.sum_lengths_left
          have hPsum : (∑ i : Fin d.k, (d.P i).length) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [← Walk.length_edges, hP_edges_empty i, List.length_nil]
          rw [hPsum, zero_add] at hsum_l
          have hFin2 : ∀ f : Fin d.k → ℕ, (∑ i : Fin d.k, f i) = f i0 + f i1 := fun f ↦ by
            have hadd :=
              Finset.add_sum_erase (Finset.univ : Finset (Fin d.k)) f (Finset.mem_univ i0)
            have her : (Finset.univ : Finset (Fin d.k)).erase i0 = {i1} := by
              ext j; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton, and_true]
              constructor
              · intro hj
                have hne0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
                have hjlt := j.isLt; exact Fin.ext (by change j.val = 1; omega)
              · rintro rfl; intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
            rw [← hadd, her, Finset.sum_singleton]
          rw [SimpleCycle.length_ofWalk, length_stitchWalk, Finset.sum_add_distrib, hPsum, zero_add]
          rw [hFin2 (fun i ↦ (Q' i).length)]
          have hQ'0 : Q' i0 = d.Q₂ i0 := by dsimp only [Q']; simp [i0, hk2']
          have hQ'1 : Q' i1 = d.Q₁ i1 := by dsimp only [Q']; simp [i1, hk2']
          rw [hQ'0, hQ'1]
          have hQ₁sum := hFin2 (fun i ↦ (d.Q₁ i).length)
          dsimp only [i0] at hQ₁sum ⊢
          omega
        have hsum_pair : γ₁'.toCycleSpace + γ₁''.toCycleSpace = γ₁.toCycleSpace := by
          rw [← cycleEdges_eq_iff, cycleEdges_add, cycleEdges_simpleCycle, cycleEdges_simpleCycle,
            cycleEdges_simpleCycle]
          ext e
          simp only [Finset.mem_symmDiff, γ₁', γ₁'', SimpleCycle.mem_edges_ofWalk_iff,
            Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse,
            mem_edges_stitchWalk_iff, d.mem_edges_left_iff, d.w₁_eq]
          have hj_cases : ∀ j : Fin d.k, j = i0 ∨ j = i1 := fun j ↦ by
            have := j.isLt
            by_cases hj0 : j.val = 0
            · exact Or.inl (Fin.ext hj0)
            · exact Or.inr (Fin.ext (by change j.val = 1; omega))
          have hQ'0 : Q' i0 = d.Q₂ i0 := by dsimp only [Q']; simp [i0, hk2']
          have hQ'1 : Q' i1 = d.Q₁ i1 := by dsimp only [Q']; simp [i1, hk2']
          have hi01 : i0 ≠ i1 := fun h ↦ by
            have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
          constructor
          · rintro (⟨h1 | h1, hnot⟩ | ⟨⟨j, hj | hj⟩, hnot⟩)
            · exact ⟨i0, Or.inr h1⟩
            · exact absurd ⟨i0, Or.inr (hQ'0.symm ▸ h1)⟩ hnot
            · rw [hP_edges_empty j] at hj; exact absurd hj List.not_mem_nil
            · rcases hj_cases j with rfl | rfl
              · rw [hQ'0] at hj; exact absurd (Or.inr hj) hnot
              · rw [hQ'1] at hj; exact ⟨i1, Or.inr hj⟩
          · rintro ⟨j, hj | hj⟩
            · rw [hP_edges_empty j] at hj; exact absurd hj List.not_mem_nil
            · rcases hj_cases j with rfl | rfl
              · refine Or.inl ⟨Or.inl hj, ?_⟩
                rintro ⟨m, hm | hm⟩
                · rw [hP_edges_empty m] at hm; exact List.not_mem_nil hm
                · rcases hj_cases m with rfl | rfl
                  · rw [hQ'0] at hm; exact d.Q₁_Q₂_edges_disjoint i0 i0 hj hm
                  · rw [hQ'1] at hm; exact d.Q₁_edges_disjoint hi01 hj hm
              · refine Or.inr ⟨⟨i1, Or.inr (hQ'1.symm ▸ hj)⟩, ?_⟩
                rintro (h1 | h1)
                · exact d.Q₁_edges_disjoint hi01.symm hj h1
                · exact d.Q₁_Q₂_edges_disjoint i1 i0 hj h1
        have hsingle' : IntersectsOverSinglePath G γ₁'.toCycleSpace γ₂.toCycleSpace := by
          refine ⟨d.b i0, d.a (cycNext d.hk i0), d.Q₂ i0, d.Q₂_isPath (Or.inl hk2) i0, ?_, ?_⟩
          · intro x
            simp only [mem_cycleVerts_iff, cycleEdges_simpleCycle]
            rw [← walk_mem_support_iff_edges (d.Q_union_isCycle i0 hbne0) x,
              ← d.mem_support_right_iff x, Walk.mem_support_append_iff, Walk.support_reverse,
              List.mem_reverse]
            constructor
            · intro hx2
              refine ⟨Or.inr hx2, d.w₂_eq ▸
                (mem_support_stitchWalk_iff d.hk d.P d.Q₂ x).mpr ⟨i0, Or.inr hx2⟩⟩
            · rintro ⟨hx1 | hx2, hxw₂⟩
              · by_cases hxb : x = d.b i0
                · exact hxb ▸ (d.Q₂ i0).start_mem_support
                · by_cases hxa : x = d.a (cycNext d.hk i0)
                  · exact hxa ▸ (d.Q₂ i0).end_mem_support
                  · exact absurd hxw₂ (d.Q₁_internal_notMem_right i0 hx1 hxb hxa)
              · exact hx2
          · intro e
            simp only [γ₁', cycleEdges_simpleCycle, SimpleCycle.mem_edges_ofWalk_iff,
              Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse]
            rw [d.mem_edges_right_iff e]
            exact ⟨fun he ↦ ⟨Or.inr he, d.w₂_eq ▸
                (mem_edges_stitchWalk_iff d.hk d.P d.Q₂ e).mpr ⟨i0, Or.inr he⟩⟩,
              fun ⟨he, hew₂⟩ ↦ he.elim (fun h1 ↦ absurd hew₂ (d.Q₁_edges_notMem_right i0 h1)) id⟩
        have hexp : expand M γ₁.toCycleSpace =
            symmDiff (expand M γ₁'.toCycleSpace) (expand M γ₁''.toCycleSpace) := by
          rw [← hsum_pair, expand_add hM.1]
        have hmem_sym : γ₁.toCycleSpace ∈
            symmDiff (expand M γ₁'.toCycleSpace) (expand M γ₁''.toCycleSpace) := by
          rw [← hexp, expand_mem hM.1 hC₁]; exact Finset.mem_singleton_self _
        rcases Finset.mem_symmDiff.mp hmem_sym with ⟨h_in', _⟩ | ⟨h_in'', _⟩
        · have hMCB' := (relevant_mcb_test hM γ₁'.toCycleSpace).2.2 γ₁.toCycleSpace h_in'
            (by rw [cycleLength_simpleCycle, cycleLength_simpleCycle, hγ₁'_len])
          exact ⟨γ₁'.toCycleSpace, hMCB', hsingle'⟩
        · have hMCB'' := (relevant_mcb_test hM γ₁''.toCycleSpace).2.2 γ₁.toCycleSpace h_in''
            (by rw [cycleLength_simpleCycle, cycleLength_simpleCycle, hγ₁''_len])
          exact ⟨γ₁''.toCycleSpace, hMCB'', hsingle''⟩
      · exact pairSwap_short_prefix hM hC₁ d hk2
          (fun i hi ↦ ⟨(h1 i hi).1, by have := (h1 i hi).1; have := hstrict i hi; omega⟩)
  · have hlt : cycleLength C₂ < cycleLength C₁ := lt_of_not_ge hle
    obtain ⟨γ₂, γ₁, d, rfl, rfl, h1, _, _, _, _⟩ :=
      mcb_intersect_format_strict hM hC₂ hC₁ hCne.symm hlt.le
        (by rwa [Finset.inter_comm])
    by_cases hk1 : d.k = 1
    · refine ⟨γ₁.toCycleSpace, ?_, d.symm.intersectsOverSinglePath_of_k_eq_one hk1⟩
      rwa [Finset.insert_erase hC₁]
    · have hk2 : 2 ≤ d.k := by have := d.hk; omega
      have hlen_γ : γ₂.length < γ₁.length := by
        simpa [cycleLength_simpleCycle] using hlt
      exact pairSwap_short_prefix hM hC₁ d.symm hk2 fun i hi ↦ by
        obtain ⟨heq, h2le⟩ := h1 i hi
        change (d.Q₂ i).length = (d.Q₁ i).length ∧ (d.Q₂ i).length + (d.Q₁ i).length < γ₁.length
        exact ⟨heq.symm, by omega⟩

/-- **Pairwise MCB Cycle Simplification (`Thm:MCB_Pair_Swap`, Section 5.2)**:
for any two distinct cycles `C₁ ≠ C₂` in an MCB `M` sharing at least two vertices, there exists
`C₁'` such that `(M \ {C₁}) ∪ {C₁'}` is an MCB and `IntersectsOverSinglePath G C₁' C₂`. -/
theorem mcb_pair_swap {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {M : Finset G.cycleSpace} (hM : IsMCB G M) {C₁ C₂ : G.cycleSpace}
    (hC₁ : C₁ ∈ M) (hC₂ : C₂ ∈ M) (hCne : C₁ ≠ C₂)
    (hshare2 : 2 ≤ (cycleVerts C₁ ∩ cycleVerts C₂).card) :
    ∃ C₁' : G.cycleSpace,
      IsMCB G (insert C₁' (M.erase C₁)) ∧
      IntersectsOverSinglePath G C₁' C₂ := by
  exact mcb_pair_swap_of_nonempty hM hC₁ hC₂ hCne (Finset.card_pos.mp (by omega))

end PairSwapTheorem

section MergeMCBAlgorithm

/-- Single postprocessing step of Algorithm `alg:merge_MCB` (`L3091–3095`): if `M` is an MCB and
`C₁ ≠ C₂` in `M` share at least two vertices without intersecting over a single path, replace `C₁`
by the witness `C₁'` from `mcb_pair_swap` so `C₁'` and `C₂` intersect over a single path;
otherwise leave `M` unchanged. -/
noncomputable def mergeMCBStep {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (M : Finset G.cycleSpace) (C₁ C₂ : G.cycleSpace) :
    Finset G.cycleSpace := by
  classical
  exact if h : IsMCB G M ∧ C₁ ∈ M ∧ C₂ ∈ M ∧ C₁ ≠ C₂ ∧
      2 ≤ (cycleVerts C₁ ∩ cycleVerts C₂).card ∧ ¬ IntersectsOverSinglePath G C₁ C₂ then
    insert (mcb_pair_swap h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1).choose (M.erase C₁)
  else M

/-- Iterative postprocessing run of Algorithm `alg:merge_MCB` over a sequence of candidate cycle
pairs `(C₁, C₂)`. -/
noncomputable def mergeMCBRun {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (M₀ : Finset G.cycleSpace)
    (pairs : List (G.cycleSpace × G.cycleSpace)) : Finset G.cycleSpace :=
  pairs.foldl (fun M p ↦ mergeMCBStep M p.1 p.2) M₀

/-- Each step of `alg:merge_MCB` preserves `IsMCB`, and when triggered produces a replacement cycle
`C₁' ∈ mergeMCBStep M C₁ C₂` intersecting `C₂` over a single path. -/
theorem isMCB_mergeMCBStep {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {M : Finset G.cycleSpace} (hM : IsMCB G M) (C₁ C₂ : G.cycleSpace) :
    IsMCB G (mergeMCBStep M C₁ C₂) ∧
      (C₁ ∈ M → C₂ ∈ M → C₁ ≠ C₂ → 2 ≤ (cycleVerts C₁ ∩ cycleVerts C₂).card →
        ∃ C₁' ∈ mergeMCBStep M C₁ C₂, C₂ ∈ mergeMCBStep M C₁ C₂ ∧
          IntersectsOverSinglePath G C₁' C₂) := by
  classical
  dsimp only [mergeMCBStep]
  split_ifs with h
  · have hspec := (mcb_pair_swap h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1).choose_spec
    refine ⟨hspec.1, fun _ _ _ _ ↦ ⟨_, Finset.mem_insert_self _ _, ?_, hspec.2⟩⟩
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h.2.2.2.1.symm, h.2.2.1⟩)
  · refine ⟨hM, fun hC₁ hC₂ hne hcard ↦ ?_⟩
    by_cases hsingle : IntersectsOverSinglePath G C₁ C₂
    · exact ⟨C₁, hC₁, hC₂, hsingle⟩
    · exact absurd ⟨hM, hC₁, hC₂, hne, hcard, hsingle⟩ h

/-- Algorithm `alg:merge_MCB` preserves `IsMCB` across arbitrary sequences of swap steps. -/
theorem isMCB_mergeMCBRun {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {M₀ : Finset G.cycleSpace} (hM₀ : IsMCB G M₀)
    (pairs : List (G.cycleSpace × G.cycleSpace)) :
    IsMCB G (mergeMCBRun M₀ pairs) := by
  induction pairs generalizing M₀ with
  | nil => exact hM₀
  | cons p ps ih => exact ih (isMCB_mergeMCBStep hM₀ p.1 p.2).1

end MergeMCBAlgorithm

end Papers.arxiv_2511_09732
