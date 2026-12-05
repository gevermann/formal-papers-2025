module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, "Bell coloring graphs: realizability and reconstruction", arXiv:2512.10177 (v1),
   https://arxiv.org/abs/2512.10177. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2512_10177.Defs
public import Papers.arxiv_2512_10177.TreeBipartitions
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Degree Structure of Tree Bell 3-Coloring Graphs

This module formalizes the vertex-degree lemmas from Section 5 (`sec:tree-reconstruction`) of
`arXiv:2512.10177v1` (`lem:max-degree-B3T`, `lem:degree-n-implies-bipartition`, and
`lem:degree-of-bipartition`):

1. `subsingleton_adjAt_tree`: in a tree `T`, each vertex `v` realizes at most one edge incident to
   any given partition `P`.
2. `degree_bellGraph_tree_le` and `maxDegree_bellGraph_tree_le` (`lem:max-degree-B3T`): every vertex
   of `B_3(T)` has degree at most `n = |V(T)|`.
3. `degree_bellGraph_tree_le_sub_one_of_empty_notMem` (`lem:degree-n-implies-bipartition`): every
   partition with three nonempty parts has degree at most `n - 1` in `B_3(T)`.
4. `treeBipartitionNeighbor`, `neighborSet_treeBipartition_eq`, and `degree_treeBipartition_eq`
   (`lem:degree-of-bipartition`): for `n ≥ 6`, the bipartition `Z = {X, Y, ∅}` has degree `n` if
   `3 ≤ |X|` and `n - 1` otherwise (`|X| ∈ {1, 2}`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_10177

open SimpleGraph

/-! ### Internal Multiset Helpers -/

private theorem pairwise_disjoint_cons_td {α : Type*} [GeneralizedBooleanAlgebra α]
    {a : α} {m : Multiset α} :
    (a ::ₘ m).Pairwise Disjoint ↔ m.Pairwise Disjoint ∧ ∀ b ∈ m, Disjoint a b := by
  constructor
  · rintro ⟨l, hl, hp⟩
    have ha : a ∈ l := Multiset.mem_coe.mp (hl ▸ Multiset.mem_cons_self a m)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    rw [List.pairwise_append] at hp; obtain ⟨hp₁, hp₂, hp₁₂⟩ := hp
    rw [List.pairwise_cons] at hp₂
    have hm : m = ↑(l₁ ++ l₂) := by
      classical
      refine (Multiset.cons_inj_right a).mp ?_
      calc
        a ::ₘ m = ↑(l₁ ++ a :: l₂) := hl
        _ = ↑l₁ + a ::ₘ ↑l₂ := by rw [← Multiset.coe_add, ← Multiset.cons_coe]
        _ = a ::ₘ (↑l₁ + ↑l₂) := Multiset.add_cons a _ _
        _ = a ::ₘ ↑(l₁ ++ l₂) := by rw [Multiset.coe_add]
    subst hm
    refine ⟨⟨l₁ ++ l₂, rfl, List.pairwise_append.mpr ⟨hp₁, hp₂.2,
      fun x hx y hy ↦ hp₁₂ x hx y (List.mem_cons_of_mem a hy)⟩⟩, fun b hb ↦ ?_⟩
    rcases List.mem_append.mp (Multiset.mem_coe.mp hb) with hb | hb
    · exact (hp₁₂ b hb a List.mem_cons_self).symm
    · exact hp₂.1 b hb
  · rintro ⟨⟨l, rfl, hp⟩, hdisj⟩
    exact ⟨a :: l, rfl, List.pairwise_cons.mpr ⟨fun b hb ↦ hdisj b (Multiset.mem_coe.mpr hb), hp⟩⟩

private theorem multiset_card_two_exists_td {α : Type*} {m : Multiset α} (hm : m.card = 2) :
    ∃ a b : α, m = a ::ₘ b ::ₘ 0 := by
  have hne0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne0
  obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem ha
  have hr1 : r.card = 1 := by rw [hr, Multiset.card_cons] at hm; omega
  have hrne0 : r ≠ 0 := fun h ↦ by simp [h] at hr1
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hrne0
  obtain ⟨r', hr'⟩ := Multiset.exists_cons_of_mem hb
  have hr0 : r' = 0 := Multiset.card_eq_zero.mp (by rw [hr', Multiset.card_cons] at hr1; omega)
  exact ⟨a, b, by rw [hr, hr', hr0]⟩

private theorem multiset_card_three_exists_td {α : Type*} {m : Multiset α} (hm : m.card = 3) :
    ∃ a b c : α, m = a ::ₘ b ::ₘ c ::ₘ 0 := by
  have hne0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne0
  obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem ha
  have hr2 : r.card = 2 := by rw [hr, Multiset.card_cons] at hm; omega
  obtain ⟨b, c, hbc⟩ := multiset_card_two_exists_td hr2
  exact ⟨a, b, c, by rw [hr, hbc]⟩

/-! ### Maximum Degree Bound (`lem:max-degree-B3T`) -/

/-- For a tree `T`, every vertex `v` is responsible for at most one neighbor of `P` in `B_3(T)`. -/
theorem subsingleton_adjAt_tree {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (P : StablePartition T 3) (v : V) :
    {R : StablePartition T 3 | AdjAt T 3 v P R}.Subsingleton := by
  have : Fintype V := Fintype.ofFinite V
  intro R₁ hR₁ R₂ hR₂
  by_cases hn : Fintype.card V ≤ 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn
    have h1 : Fintype.card V = 1 := le_antisymm hn (Fintype.card_pos_iff.mpr hT.connected.nonempty)
    have hcard := natCard_stablePartition_tree_of_card_eq_one hT h1
    have hsub := Nat.card_eq_one_iff_exists.mp hcard
    exact (hsub.choose_spec R₁).trans (hsub.choose_spec R₂).symm
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, huv⟩ := exists_ne v
    obtain ⟨p, _⟩ := hT.connected.exists_isPath v u
    have hvw : T.Adj v p.snd := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne huv.symm)
    obtain ⟨V₁, V₂, M₁, _, hv₁, hv₂, hP₁, hR₁'⟩ := adjAt_iff_exists_parts.mp hR₁
    obtain ⟨U₁, U₂, M₂, _, hu₁, hu₂, hP₂, hR₂'⟩ := adjAt_iff_exists_parts.mp hR₂
    have hM1c : M₁.card = 1 := by
      have hc := congr_arg Multiset.card hP₁; rw [P.card_parts] at hc; simpa using hc
    have hM2c : M₂.card = 1 := by
      have hc := congr_arg Multiset.card hP₂; rw [P.card_parts] at hc; simpa using hc
    obtain ⟨V₃, hM₁⟩ := Multiset.card_eq_one.mp hM1c
    obtain ⟨U₃, hM₂⟩ := Multiset.card_eq_one.mp hM2c
    subst hM₁ hM₂
    have hpv1 : P.partOf v = insert v V₁ :=
      P.partOf_eq_of_mem (hP₁ ▸ Multiset.mem_cons_self _ _) (Set.mem_insert v V₁)
    have hpv2 : P.partOf v = insert v U₁ :=
      P.partOf_eq_of_mem (hP₂ ▸ Multiset.mem_cons_self _ _) (Set.mem_insert v U₁)
    have hVU1 : V₁ = U₁ := by
      simpa [Set.insert_sdiff_self_of_notMem hv₁, Set.insert_sdiff_self_of_notMem hu₁] using
        congr_arg (· \ {v}) (hpv1.symm.trans hpv2)
    have hpair : (V₂ ::ₘ {V₃} : Multiset (Set V)) = U₂ ::ₘ {U₃} :=
      (Multiset.cons_inj_right (insert v V₁)).mp (by rw [← hP₁, hP₂, hVU1])
    have hw_not1 : p.snd ∉ insert v V₁ := fun hw ↦
      P.not_adj_of_mem_same_part (hP₁ ▸ Multiset.mem_cons_self _ _) (Set.mem_insert v V₁) hw hvw
    have hw_notV2 : p.snd ∉ V₂ := fun hw ↦
      R₁.not_adj_of_mem_same_part (hR₁' ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        (Set.mem_insert v V₂) (Set.mem_insert_of_mem v hw) hvw
    have hw_V3 : p.snd ∈ V₃ := by
      obtain ⟨s, hs, hws⟩ := P.exists_mem p.snd
      rw [hP₁, Multiset.mem_cons, Multiset.mem_cons] at hs
      rcases hs with rfl | rfl | hs
      · exact False.elim (hw_not1 hws)
      · exact False.elim (hw_notV2 hws)
      · exact (Multiset.mem_singleton.mp hs) ▸ hws
    have hw_notU2 : p.snd ∉ U₂ := fun hw ↦
      R₂.not_adj_of_mem_same_part (hR₂' ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        (Set.mem_insert v U₂) (Set.mem_insert_of_mem v hw) hvw
    have hU2_mem : U₂ ∈ (V₂ ::ₘ {V₃} : Multiset (Set V)) :=
      hpair ▸ Multiset.mem_cons_self _ _
    have hVU2 : V₂ = U₂ :=
      ((Multiset.mem_cons.mp hU2_mem).resolve_right fun h ↦
        hw_notU2 ((Multiset.mem_singleton.mp h).symm ▸ hw_V3)).symm
    have hVU3 : V₃ = U₃ :=
      Multiset.singleton_inj.mp ((Multiset.cons_inj_right V₂).mp (hVU2 ▸ hpair))
    exact StablePartition.ext (by rw [hR₁', hR₂', hVU1, hVU2, hVU3])

/-- `lem:max-degree-B3T`: for a finite tree `T` of order `n`, every vertex `P` of `B_3(T)` has
degree at most `n`. -/
theorem degree_bellGraph_tree_le {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (P : StablePartition T 3) [Fintype ((bellGraph T 3).neighborSet P)] :
    (bellGraph T 3).degree P ≤ Fintype.card V := by
  classical
  have hmap : ∀ R : (bellGraph T 3).neighborFinset P, ∃ v : V, AdjAt T 3 v P R.1 := fun R ↦
    (bellGraph_adj).mp ((mem_neighborFinset _ _ _).mp R.2)
  let f : (bellGraph T 3).neighborFinset P → V := fun R ↦ (hmap R).choose
  have hinj : Function.Injective f := fun R₁ R₂ h ↦ Subtype.ext <|
    subsingleton_adjAt_tree hT P (f R₁) (hmap R₁).choose_spec (h ▸ (hmap R₂).choose_spec)
  calc
    (bellGraph T 3).degree P = ((bellGraph T 3).neighborFinset P).card :=
      (card_neighborFinset_eq_degree _ _).symm
    _ = Fintype.card ((bellGraph T 3).neighborFinset P) := (Fintype.card_coe _).symm
    _ ≤ Fintype.card V := Fintype.card_le_of_injective f hinj

/-- `lem:max-degree-B3T` (maximum degree version): `(bellGraph T 3).maxDegree ≤ Fintype.card V`. -/
theorem maxDegree_bellGraph_tree_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) [Fintype (StablePartition T 3)] [DecidableRel (bellGraph T 3).Adj] :
    (bellGraph T 3).maxDegree ≤ Fintype.card V :=
  SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun P ↦ degree_bellGraph_tree_le hT P

/-! ### Degree `n` Implies Bipartition (`lem:degree-n-implies-bipartition`) -/

private theorem partOf_adj_eq_of_adjAt_tree {V : Type*} {T : SimpleGraph V}
    {P R : StablePartition T 3} {v w₁ w₂ : V} (hv : AdjAt T 3 v P R)
    (h₁ : T.Adj v w₁) (h₂ : T.Adj v w₂) : P.partOf w₁ = P.partOf w₂ := by
  obtain ⟨V₁, V₂, M, _, _, _, hP, hR⟩ := adjAt_iff_exists_parts.mp hv
  have hMc : M.card = 1 := by
    have hc := congr_arg Multiset.card hP; rw [P.card_parts] at hc; simpa using hc
  obtain ⟨V₃, rfl⟩ := Multiset.card_eq_one.mp hMc
  have hmem : ∀ w, T.Adj v w → w ∈ V₃ := fun w hadj ↦ by
    have hnot1 : w ∉ insert v V₁ := fun hw ↦
      P.not_adj_of_mem_same_part (hP ▸ Multiset.mem_cons_self _ _) (Set.mem_insert v V₁) hw hadj
    have hnot2 : w ∉ V₂ := fun hw ↦
      R.not_adj_of_mem_same_part (hR ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        (Set.mem_insert v V₂) (Set.mem_insert_of_mem v hw) hadj
    obtain ⟨s, hs, hws⟩ := P.exists_mem w
    rw [hP, Multiset.mem_cons, Multiset.mem_cons] at hs
    rcases hs with rfl | rfl | hs
    · exact False.elim (hnot1 hws)
    · exact False.elim (hnot2 hws)
    · exact (Multiset.mem_singleton.mp hs) ▸ hws
  have hV3 : V₃ ∈ P.parts := hP ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
    (Multiset.mem_singleton_self _))
  exact (P.partOf_eq_of_mem hV3 (hmem w₁ h₁)).trans (P.partOf_eq_of_mem hV3 (hmem w₂ h₂)).symm

/-- `lem:degree-n-implies-bipartition`: every partition `P : StablePartition T 3` with three
nonempty parts (`∅ ∉ P.parts`) has degree at most `n - 1` in `B_3(T)`. -/
theorem degree_bellGraph_tree_le_sub_one_of_empty_notMem {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {P : StablePartition T 3} (hP : (∅ : Set V) ∉ P.parts)
    [Fintype ((bellGraph T 3).neighborSet P)] :
    (bellGraph T 3).degree P ≤ Fintype.card V - 1 := by
  classical
  have hle := degree_bellGraph_tree_le hT P
  have h3 : 3 ≤ Fintype.card V := three_le_card_of_empty_notMem hP
  by_contra hgt
  have heq : (bellGraph T 3).degree P = Fintype.card V := by omega
  have hmap : ∀ R : (bellGraph T 3).neighborFinset P, ∃ v : V, AdjAt T 3 v P R.1 := fun R ↦
    (bellGraph_adj).mp ((mem_neighborFinset _ _ _).mp R.2)
  let f : (bellGraph T 3).neighborFinset P → V := fun R ↦ (hmap R).choose
  have hinj : Function.Injective f := fun R₁ R₂ h ↦ Subtype.ext <|
    subsingleton_adjAt_tree hT P (f R₁) (hmap R₁).choose_spec (h ▸ (hmap R₂).choose_spec)
  have hcard_eq : Fintype.card ((bellGraph T 3).neighborFinset P) = Fintype.card V := by
    rw [Fintype.card_coe, card_neighborFinset_eq_degree, heq]
  have hsurj : Function.Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, hcard_eq⟩ |>.2
  have hex_adjAt : ∀ v : V, ∃ R, AdjAt T 3 v P R := fun v ↦
    let ⟨R, hR⟩ := hsurj v; ⟨R.1, hR ▸ (hmap R).choose_spec⟩
  have hadj_eq : ∀ v w₁ w₂ : V, T.Adj v w₁ → T.Adj v w₂ → P.partOf w₁ = P.partOf w₂ :=
    fun v w₁ w₂ h₁ h₂ ↦ let ⟨_, hR⟩ := hex_adjAt v; partOf_adj_eq_of_adjAt_tree hR h₁ h₂
  obtain ⟨r⟩ := hT.connected.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hur⟩ := exists_ne r
  obtain ⟨p, _⟩ := hT.connected.exists_isPath r u
  let r₁ := p.snd
  have hr₁ : T.Adj r r₁ := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hur.symm)
  have hwalk : ∀ {v r' : V} (q : T.Walk v r'), r' = r →
      (Even q.length → P.partOf v = P.partOf r ∧ ∀ w, T.Adj v w → P.partOf w = P.partOf r₁) ∧
      (¬ Even q.length →
        P.partOf v = P.partOf r₁ ∧ ∀ w, T.Adj v w → P.partOf w = P.partOf r) := by
    intro v r' q hr'
    induction q with
    | nil =>
      exact ⟨fun _ ↦ ⟨congrArg P.partOf hr', fun w hw ↦ hadj_eq _ w r₁ hw (hr' ▸ hr₁)⟩,
        fun hne ↦ False.elim (hne ⟨0, rfl⟩)⟩
    | @cons a b c hadj q' ih =>
      obtain ⟨ih1, ih2⟩ := ih hr'
      rw [Walk.length_cons, Nat.even_add_one]
      exact ⟨fun hnot ↦ ⟨(ih2 hnot).2 a hadj.symm, fun w hw ↦ (hadj_eq a w b hw hadj).trans
          (ih2 hnot).1⟩,
        fun hnotnot ↦ let h := not_not.mp hnotnot
          ⟨(ih1 h).2 a hadj.symm, fun w hw ↦ (hadj_eq a w b hw hadj).trans (ih1 h).1⟩⟩
  have hpart_two : ∀ v : V, P.partOf v = P.partOf r ∨ P.partOf v = P.partOf r₁ := fun v ↦ by
    obtain ⟨q⟩ := hT.connected v r
    have hq := hwalk q rfl
    by_cases hev : Even q.length
    · exact Or.inl (hq.1 hev).1
    · exact Or.inr (hq.2 hev).1
  obtain ⟨s₁, s₂, s₃, hparts⟩ := multiset_card_three_exists_td P.card_parts
  have hne_s : ∀ s ∈ P.parts, ∃ v : V, P.partOf v = s := fun s hs ↦ by
    have hsne : s.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ hP (h ▸ hs)
    obtain ⟨v, hv⟩ := hsne
    exact ⟨v, P.partOf_eq_of_mem hs hv⟩
  obtain ⟨v₁, hv₁⟩ := hne_s s₁ (hparts ▸ Multiset.mem_cons_self _ _)
  obtain ⟨v₂, hv₂⟩ := hne_s s₂ (hparts ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  obtain ⟨v₃, hv₃⟩ := hne_s s₃
    (hparts ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  have hp1 := (pairwise_disjoint_cons_td.mp (hparts ▸ P.pairwise_disjoint)).2
  have hp2 := (pairwise_disjoint_cons_td.mp (pairwise_disjoint_cons_td.mp
    (hparts ▸ P.pairwise_disjoint)).1).2
  have hs12 : s₁ ≠ s₂ := fun h ↦ (Set.nonempty_iff_ne_empty.mpr fun he ↦
    hP (he ▸ hparts ▸ Multiset.mem_cons_self _ _)).ne_empty
    (disjoint_self.mp (h ▸ hp1 s₂ (Multiset.mem_cons_self _ _)))
  have hs13 : s₁ ≠ s₃ := fun h ↦ (Set.nonempty_iff_ne_empty.mpr fun he ↦
    hP (he ▸ hparts ▸ Multiset.mem_cons_self _ _)).ne_empty
    (disjoint_self.mp (h ▸ hp1 s₃ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))
  have hs23 : s₂ ≠ s₃ := fun h ↦ (Set.nonempty_iff_ne_empty.mpr fun he ↦
    hP (he ▸ hparts ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))).ne_empty
    (disjoint_self.mp (h ▸ hp2 s₃ (Multiset.mem_cons_self _ _)))
  rcases hpart_two v₁ with h1 | h1 <;> rcases hpart_two v₂ with h2 | h2 <;>
    rcases hpart_two v₃ with h3 | h3
  · exact hs12 (hv₁.symm.trans (h1.trans h2.symm |>.trans hv₂))
  · exact hs12 (hv₁.symm.trans (h1.trans h2.symm |>.trans hv₂))
  · exact hs13 (hv₁.symm.trans (h1.trans h3.symm |>.trans hv₃))
  · exact hs23 (hv₂.symm.trans (h2.trans h3.symm |>.trans hv₃))
  · exact hs23 (hv₂.symm.trans (h2.trans h3.symm |>.trans hv₃))
  · exact hs13 (hv₁.symm.trans (h1.trans h3.symm |>.trans hv₃))
  · exact hs12 (hv₁.symm.trans (h1.trans h2.symm |>.trans hv₂))
  · exact hs12 (hv₁.symm.trans (h1.trans h2.symm |>.trans hv₂))

/-! ### Bipartition Neighbors and Exact Degree (`lem:degree-of-bipartition`) -/

/-- The partition `Z_v` obtained from `treeBipartition hT` by moving vertex `v` into the empty
part. -/
noncomputable def treeBipartitionNeighbor {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (v : V) : StablePartition T 3 :=
  (treeBipartition hT).moveVertex v ∅ (empty_mem_treeBipartition hT)
    (Set.notMem_empty v) (by simp)

/-- The singleton `{z}` is the part of `z` in `treeBipartitionNeighbor hT z`. -/
@[simp]
theorem partOf_treeBipartitionNeighbor_self {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (z : V) : (treeBipartitionNeighbor hT z).partOf z = {z} := by
  rw [treeBipartitionNeighbor, (treeBipartition hT).partOf_moveVertex_self]
  ext x; simp

/-- The singleton `{z}` belongs to `(treeBipartitionNeighbor hT z).parts`. -/
theorem mem_parts_treeBipartitionNeighbor_singleton {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (z : V) : ({z} : Set V) ∈ (treeBipartitionNeighbor hT z).parts := by
  rw [← partOf_treeBipartitionNeighbor_self hT z]
  exact (treeBipartitionNeighbor hT z).partOf_mem z

/-- Part of `x ≠ z` belonging to `(treeBipartition hT).partOf z` in
`treeBipartitionNeighbor hT z`. -/
theorem partOf_treeBipartitionNeighbor_of_mem {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {z x : V} (hx : x ∈ (treeBipartition hT).partOf z) (hxz : x ≠ z) :
    (treeBipartitionNeighbor hT z).partOf x = (treeBipartition hT).partOf z \ {z} :=
  (treeBipartition hT).partOf_moveVertex_of_mem_partOf z ∅ (empty_mem_treeBipartition hT)
    (Set.notMem_empty z) (by simp) hx hxz

/-- Part of `x` outside `(treeBipartition hT).partOf z` in `treeBipartitionNeighbor hT z`. -/
theorem partOf_treeBipartitionNeighbor_of_notMem {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {z x : V} (hx : x ∉ (treeBipartition hT).partOf z) :
    (treeBipartitionNeighbor hT z).partOf x = (treeBipartition hT).partOf x :=
  (treeBipartition hT).partOf_moveVertex_of_notMem z ∅ (empty_mem_treeBipartition hT)
    (Set.notMem_empty z) (by simp) hx (Set.notMem_empty x)

/-- Adjacency characterization for `treeBipartitionNeighbor`: `Z ~_v Z_v` iff `Z.partOf v ≠ {v}`. -/
theorem adjAt_treeBipartitionNeighbor_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (v : V) :
    AdjAt T 3 v (treeBipartition hT) (treeBipartitionNeighbor hT v) ↔
      (treeBipartition hT).partOf v ≠ {v} := by
  rw [treeBipartitionNeighbor, StablePartition.adjAt_moveVertex_iff]
  refine not_iff_not.mpr ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext x
  simp only [Set.mem_singleton_iff]
  exact ⟨fun hx ↦ by_contra fun hxv ↦ (h ▸ ⟨hx, hxv⟩ : x ∈ (∅ : Set V)),
    fun hx ↦ hx ▸ (treeBipartition hT).mem_partOf_self v⟩

/-- In a nontrivial tree, the neighborhood of `treeBipartition hT` in `B_3(T)` equals the image of
`{v : V | (treeBipartition hT).partOf v ≠ {v}}` under `treeBipartitionNeighbor hT`. -/
theorem neighborSet_treeBipartition_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    (bellGraph T 3).neighborSet (treeBipartition hT) =
      treeBipartitionNeighbor hT '' {v : V | (treeBipartition hT).partOf v ≠ {v}} := by
  ext R
  rw [mem_neighborSet, Set.mem_image, bellGraph_adj]
  constructor
  · rintro ⟨v, hv⟩
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, huv⟩ := exists_ne v
    obtain ⟨p, _⟩ := hT.connected.exists_isPath v u
    have hvw : T.Adj v p.snd := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne huv.symm)
    obtain ⟨V₁, V₂, M, hV12, hv₁, hv₂, hZ, hR⟩ := adjAt_iff_exists_parts.mp hv
    have hMc : M.card = 1 := by
      have hc := congr_arg Multiset.card hZ; rw [(treeBipartition hT).card_parts] at hc
      simpa using hc
    obtain ⟨V₃, rfl⟩ := Multiset.card_eq_one.mp hMc
    have hnot1 : p.snd ∉ insert v V₁ := fun hw ↦
      (treeBipartition hT).not_adj_of_mem_same_part (hZ ▸ Multiset.mem_cons_self _ _)
        (Set.mem_insert v V₁) hw hvw
    have hnot2 : p.snd ∉ V₂ := fun hw ↦
      R.not_adj_of_mem_same_part (hR ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        (Set.mem_insert v V₂) (Set.mem_insert_of_mem v hw) hvw
    have hw3 : p.snd ∈ V₃ := by
      obtain ⟨s, hs, hws⟩ := (treeBipartition hT).exists_mem p.snd
      rw [hZ, Multiset.mem_cons, Multiset.mem_cons] at hs
      rcases hs with rfl | rfl | hs
      · exact False.elim (hnot1 hws)
      · exact False.elim (hnot2 hws)
      · exact (Multiset.mem_singleton.mp hs) ▸ hws
    have hV3_ne : V₃ ≠ ∅ := fun h ↦ by simp [h] at hw3
    have hV2_empty : V₂ = ∅ := by
      have hemp := empty_mem_treeBipartition hT
      rw [hZ, Multiset.mem_cons, Multiset.mem_cons] at hemp
      rcases hemp with h | h | h
      · exact False.elim (Set.notMem_empty v (h ▸ Set.mem_insert v V₁))
      · exact h.symm
      · exact False.elim (hV3_ne (Multiset.mem_singleton.mp h).symm)
    subst hV2_empty
    have hV1_ne : V₁ ≠ ∅ := hV12
    have hZpv : (treeBipartition hT).partOf v = insert v V₁ :=
      (treeBipartition hT).partOf_eq_of_mem (hZ ▸ Multiset.mem_cons_self _ _) (Set.mem_insert v V₁)
    have hpv_ne : (treeBipartition hT).partOf v ≠ {v} := fun h ↦ hV1_ne (by
      have := congr_arg (· \ {v}) (hZpv.symm.trans h)
      simpa [Set.insert_sdiff_self_of_notMem hv₁] using this)
    have hadj_n : AdjAt T 3 v (treeBipartition hT) (treeBipartitionNeighbor hT v) :=
      (adjAt_treeBipartitionNeighbor_iff hT v).mpr hpv_ne
    have hReq : R = treeBipartitionNeighbor hT v :=
      subsingleton_adjAt_tree hT (treeBipartition hT) v hv hadj_n
    exact ⟨v, hpv_ne, hReq.symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, (adjAt_treeBipartitionNeighbor_iff hT v).mpr hv⟩

private theorem parts_treeBipartitionNeighbor {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (z : V) :
    (treeBipartitionNeighbor hT z).parts =
      ((treeBipartition hT).partOf z \ {z}) ::ₘ ({z} : Set V) ::ₘ
        (if z ∈ treeSmallerPart hT then (treeLargerPart hT : Set V)
         else (treeSmallerPart hT : Set V)) ::ₘ 0 := by
  let Z := treeBipartition hT
  let other : Set V :=
    if z ∈ treeSmallerPart hT then (treeLargerPart hT : Set V) else (treeSmallerPart hT : Set V)
  have hz_mem_other : z ∉ other := by
    dsimp only [other]; split_ifs with hz
    · exact Finset.disjoint_left.mp (disjoint_treeSmallerPart_treeLargerPart hT) hz
    · exact hz
  have hpart_other_disj : Disjoint (Z.partOf z) other := by
    rw [treeBipartition_partOf_eq hT z]; dsimp only [other]; split_ifs
    · exact Finset.disjoint_coe.mpr (disjoint_treeSmallerPart_treeLargerPart hT)
    · exact (Finset.disjoint_coe.mpr (disjoint_treeSmallerPart_treeLargerPart hT)).symm
  have hcov : ∀ v : V, v ∈ Z.partOf z \ {z} ∨ v ∈ ({z} : Set V) ∨ v ∈ other := fun v ↦ by
    by_cases hvz : v = z
    · exact Or.inr (Or.inl hvz)
    · have hv_mem : v ∈ Z.partOf z ∨ v ∈ other := by
        rw [treeBipartition_partOf_eq hT z]; dsimp only [other]
        have hu := Finset.mem_union.mp
          ((treeSmallerPart_union_treeLargerPart hT).symm ▸ Finset.mem_univ v)
        split_ifs
        · exact hu
        · exact hu.symm
      exact hv_mem.elim (fun h ↦ Or.inl ⟨h, hvz⟩) (fun h ↦ Or.inr (Or.inr h))
  have hind_other : T.IsIndepSet other := by
    dsimp only [other]; split_ifs
    · exact fun u hu v hv _ hadj ↦ by
        rcases (isBipartiteWith_treeParts hT).mem_of_adj hadj with ⟨h, _⟩ | ⟨_, h⟩
        · exact Finset.disjoint_left.mp (disjoint_treeSmallerPart_treeLargerPart hT) h hu
        · exact Finset.disjoint_left.mp (disjoint_treeSmallerPart_treeLargerPart hT) h hv
    · exact fun u hu v hv _ hadj ↦ by
        rcases (isBipartiteWith_treeParts hT).mem_of_adj hadj with ⟨_, h⟩ | ⟨h, _⟩
        · exact Finset.disjoint_left.mp (disjoint_treeSmallerPart_treeLargerPart hT) hv h
        · exact Finset.disjoint_left.mp (disjoint_treeSmallerPart_treeLargerPart hT) hu h
  let Q : StablePartition T 3 :=
    stablePartitionOfThreeSets (Z.partOf z \ {z}) {z} other
      (Set.disjoint_singleton_right.mpr fun h ↦ h.2 rfl)
      (Disjoint.mono_left Set.sdiff_subset hpart_other_disj)
      (Set.disjoint_singleton_left.mpr hz_mem_other)
      hcov (Set.Pairwise.mono Set.sdiff_subset (Z.isIndepSet_partOf z))
      (Set.pairwise_singleton _ _) hind_other
  have hQparts : Q.parts = (Z.partOf z \ {z}) ::ₘ ({z} : Set V) ::ₘ other ::ₘ 0 :=
    parts_stablePartitionOfThreeSets _ _ _ _ _ _ _ _ _ _
  have hPQ : treeBipartitionNeighbor hT z = Q :=
    StablePartition.eq_of_forall_partOf_eq fun v ↦ by
      by_cases hvz : v = z
      · subst hvz
        rw [treeBipartitionNeighbor, Z.partOf_moveVertex_self]
        symm; simpa using Q.partOf_eq_of_mem
          (hQparts ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (Set.mem_singleton v)
      · by_cases hvP : v ∈ Z.partOf z
        · rw [treeBipartitionNeighbor, Z.partOf_moveVertex_of_mem_partOf _ _ _ _ _ hvP hvz]
          symm; exact Q.partOf_eq_of_mem (hQparts ▸ Multiset.mem_cons_self _ _) ⟨hvP, hvz⟩
        · have hv_other : v ∈ other := (hcov v).elim (fun h ↦ False.elim (hvP h.1))
            fun h ↦ h.elim (fun heq ↦ False.elim (hvz heq)) id
          rw [treeBipartitionNeighbor,
            Z.partOf_moveVertex_of_notMem _ _ _ _ _ hvP (Set.notMem_empty v)]
          have hZpv : Z.partOf v = other := by
            rw [treeBipartition_partOf_eq hT v]; dsimp only [other] at hv_other ⊢
            rw [treeBipartition_partOf_eq hT z] at hvP
            split_ifs at hvP hv_other ⊢ with hv _
            · exact False.elim (hvP hv)
            · rfl
            · rfl
            · exact False.elim (hv hv_other)
          rw [hZpv]
          symm; exact Q.partOf_eq_of_mem
            (hQparts ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
              (Multiset.mem_cons_self _ _)))
            hv_other
  exact (congr_arg StablePartition.parts hPQ).trans hQparts

/-- For a generic tree (`3 ≤ |X|`) and distinct vertices `z ≠ u`, erasing `u` from
`treeBipartitionNeighbor hT z` leaves no empty part. -/
theorem not_empty_mem_eraseVertex_treeBipartitionNeighbor {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hX : 3 ≤ (treeSmallerPart hT).card)
    {z u : V} (hzu : z ≠ u) :
    (∅ : Set V) ∉ (treeBipartitionNeighbor hT z).eraseVertex u := by
  classical
  intro hmem
  rw [StablePartition.eraseVertex_def, parts_treeBipartitionNeighbor hT z] at hmem
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.mem_cons, Multiset.notMem_zero,
    or_false] at hmem
  have hle_XY := treeSmallerPart_card_le hT
  have hdiff_ne : ∀ {A : Finset V}, 3 ≤ A.card → (((A : Set V) \ {z}) \ {u}).Nonempty := by
    intro A hA
    have hc : (A \ {z, u} : Finset V).card ≥ 1 := by
      have hs := Finset.card_sdiff_add_card_inter A {z, u}
      have hi : (A ∩ {z, u}).card ≤ ({z, u} : Finset V).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hp : ({z, u} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hc
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
    exact ⟨w, ⟨hw.1, fun h ↦ hw.2 (Or.inl h)⟩, fun h ↦ hw.2 (Or.inr h)⟩
  have hother_ne : ∀ {A : Finset V}, 3 ≤ A.card → ((A : Set V) \ {u}).Nonempty := by
    intro A hA
    have hc : (A \ {u} : Finset V).card ≥ 2 := by
      have hs := Finset.card_sdiff_add_card_inter A {u}
      have hi : (A ∩ {u}).card ≤ ({u} : Finset V).card :=
        Finset.card_le_card Finset.inter_subset_right
      simp only [Finset.card_singleton] at hi
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (A \ {u}).card)
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
    exact ⟨w, hw.1, hw.2⟩
  rcases hmem with h1 | h2 | h3
  · rw [treeBipartition_partOf_eq hT z] at h1
    split_ifs at h1
    · obtain ⟨w, hw⟩ := hdiff_ne hX
      exact Set.notMem_empty w (h1 ▸ hw)
    · obtain ⟨w, hw⟩ := hdiff_ne (hX.trans hle_XY)
      exact Set.notMem_empty w (h1 ▸ hw)
  · exact Set.notMem_empty z (h2 ▸ ⟨Set.mem_singleton z, hzu⟩)
  · split_ifs at h3
    · obtain ⟨w, hw⟩ := hother_ne (hX.trans hle_XY)
      exact Set.notMem_empty w (h3 ▸ hw)
    · obtain ⟨w, hw⟩ := hother_ne hX
      exact Set.notMem_empty w (h3 ▸ hw)

/-- Equality criterion for bipartition neighbors `Z_u = Z_w`. -/
theorem treeBipartitionNeighbor_eq_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hY : 3 ≤ (treeLargerPart hT).card)
    {u w : V} :
    treeBipartitionNeighbor hT u = treeBipartitionNeighbor hT w ↔
      u = w ∨
        (u ∈ treeSmallerPart hT ∧ w ∈ treeSmallerPart hT ∧ (treeSmallerPart hT).card = 2) := by
  classical
  constructor
  · intro heq
    have hp := congr_arg StablePartition.parts heq
    rw [parts_treeBipartitionNeighbor hT u, parts_treeBipartitionNeighbor hT w] at hp
    by_cases huX : u ∈ treeSmallerPart hT <;> by_cases hwX : w ∈ treeSmallerPart hT
    · by_cases huw : u = w
      · exact Or.inl huw
      · right
        rw [treeBipartition_partOf_eq hT u, treeBipartition_partOf_eq hT w] at hp
        simp only [huX, hwX, ↓reduceIte] at hp
        have hdrop : (((treeSmallerPart hT : Set V) \ {u}) ::ₘ ({u} : Set V) ::ₘ 0) =
            (((treeSmallerPart hT : Set V) \ {w}) ::ₘ ({w} : Set V) ::ₘ 0) := by
          have hs : ({(treeLargerPart hT : Set V)} +
                (((treeSmallerPart hT : Set V) \ {u}) ::ₘ ({u} : Set V) ::ₘ 0)) =
              ({(treeLargerPart hT : Set V)} +
                (((treeSmallerPart hT : Set V) \ {w}) ::ₘ ({w} : Set V) ::ₘ 0)) := by
            simpa [Multiset.cons_swap, add_comm] using hp
          exact Multiset.add_right_inj.mp hs
        have hmem : ({w} : Set V) ∈
            (((treeSmallerPart hT : Set V) \ {u}) ::ₘ ({u} : Set V) ::ₘ 0) :=
          hdrop ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
        have hw_eq : ({w} : Set V) = (treeSmallerPart hT : Set V) \ {u} :=
          (Multiset.mem_cons.mp hmem).resolve_right fun h ↦
            huw (Set.singleton_eq_singleton_iff.mp (Multiset.mem_singleton.mp h)).symm
        have hXeq : treeSmallerPart hT = {u, w} := by
          ext x
          have hmem' : x ∈ (treeSmallerPart hT : Set V) \ {u} ↔ x ∈ ({w} : Set V) := by
            rw [← hw_eq]
          simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hmem'
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hx ↦ if hxu : x = u then Or.inl hxu else Or.inr (hmem'.mp ⟨hx, hxu⟩),
            fun h ↦ h.elim (fun h ↦ h ▸ huX) (fun h ↦ h ▸ hwX)⟩
        refine ⟨huX, hwX, ?_⟩
        rw [hXeq, Finset.card_pair huw]
    · exfalso
      rw [treeBipartition_partOf_eq hT u, treeBipartition_partOf_eq hT w] at hp
      simp only [huX, hwX, ↓reduceIte] at hp
      have hwY : w ∈ treeLargerPart hT :=
        (Finset.mem_union.mp ((treeSmallerPart_union_treeLargerPart hT).symm ▸
          Finset.mem_univ w)).resolve_left hwX
      have hmem : (treeLargerPart hT : Set V) ∈
          (((treeLargerPart hT : Set V) \ {w}) ::ₘ ({w} : Set V) ::ₘ
            (treeSmallerPart hT : Set V) ::ₘ 0) :=
        hp ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
      rcases hmem with h | h | h
      · have hne : w ∈ (treeLargerPart hT : Set V) \ {w} := h ▸ hwY
        exact hne.2 rfl
      · have hc := congr_arg Set.ncard h
        rw [Set.ncard_coe_finset, Set.ncard_singleton] at hc; omega
      · exact Finset.disjoint_left.mp (disjoint_treeSmallerPart_treeLargerPart hT)
          (Finset.mem_coe.mp (h ▸ hwY)) hwY
    · exfalso
      rw [treeBipartition_partOf_eq hT u, treeBipartition_partOf_eq hT w] at hp
      simp only [huX, hwX, ↓reduceIte] at hp
      have huY : u ∈ treeLargerPart hT :=
        (Finset.mem_union.mp ((treeSmallerPart_union_treeLargerPart hT).symm ▸
          Finset.mem_univ u)).resolve_left huX
      have hmem : (treeLargerPart hT : Set V) ∈
          (((treeLargerPart hT : Set V) \ {u}) ::ₘ ({u} : Set V) ::ₘ
            (treeSmallerPart hT : Set V) ::ₘ 0) :=
        hp.symm ▸
          Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
      rcases hmem with h | h | h
      · have hne : u ∈ (treeLargerPart hT : Set V) \ {u} := h ▸ huY
        exact hne.2 rfl
      · have hc := congr_arg Set.ncard h
        rw [Set.ncard_coe_finset, Set.ncard_singleton] at hc; omega
      · exact Finset.disjoint_left.mp (disjoint_treeSmallerPart_treeLargerPart hT)
          (Finset.mem_coe.mp (h ▸ huY)) huY
    · left
      rw [treeBipartition_partOf_eq hT u, treeBipartition_partOf_eq hT w] at hp
      simp only [huX, hwX, ↓reduceIte] at hp
      have huY : u ∈ treeLargerPart hT :=
        (Finset.mem_union.mp ((treeSmallerPart_union_treeLargerPart hT).symm ▸
          Finset.mem_univ u)).resolve_left huX
      have hwY : w ∈ treeLargerPart hT :=
        (Finset.mem_union.mp ((treeSmallerPart_union_treeLargerPart hT).symm ▸
          Finset.mem_univ w)).resolve_left hwX
      have hmem : ({u} : Set V) ∈
          (((treeLargerPart hT : Set V) \ {w}) ::ₘ ({w} : Set V) ::ₘ
            (treeSmallerPart hT : Set V) ::ₘ 0) :=
        hp ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
      rcases hmem with h | h | h
      · have hc := congr_arg Set.ncard h
        have hcY : ((treeLargerPart hT : Set V) \ {w}).ncard = (treeLargerPart hT).card - 1 := by
          rw [← Finset.coe_singleton, ← Finset.coe_sdiff, Set.ncard_coe_finset,
            Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hwY),
            Finset.card_singleton]
        rw [Set.ncard_singleton, hcY] at hc; omega
      · exact Set.singleton_eq_singleton_iff.mp h
      · exact False.elim (Finset.disjoint_left.mp (disjoint_treeSmallerPart_treeLargerPart hT)
          (Finset.mem_coe.mp (h ▸ rfl)) huY)
  · rintro (rfl | ⟨huX, hwX, hX2⟩)
    · rfl
    · by_cases huw : u = w
      · rw [huw]
      · refine StablePartition.ext ?_
        rw [parts_treeBipartitionNeighbor hT u, parts_treeBipartitionNeighbor hT w,
          treeBipartition_partOf_eq hT u, treeBipartition_partOf_eq hT w]
        simp only [huX, hwX, ↓reduceIte]
        have hXeq : treeSmallerPart hT = {u, w} := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨huX, Finset.singleton_subset_iff.mpr hwX⟩)
          (by rw [Finset.card_pair huw, hX2])).symm
        have h1 : (treeSmallerPart hT : Set V) \ {u} = {w} := by
          rw [hXeq]; ext x
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_sdiff,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_left hne, fun hx ↦ ⟨Or.inr hx, hx ▸ Ne.symm huw⟩⟩
        have h2 : (treeSmallerPart hT : Set V) \ {w} = {u} := by
          rw [hXeq]; ext x
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_sdiff,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_right hne, fun hx ↦ ⟨Or.inl hx, hx ▸ huw⟩⟩
        rw [h1, h2, Multiset.cons_swap]

/-- `lem:degree-of-bipartition` (Case `|X| = 1`, `3 ≤ |Y|`): `deg(Z) = n - 1`. -/
theorem degree_treeBipartition_eq_of_card_eq_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hX : (treeSmallerPart hT).card = 1)
    (hY : 3 ≤ (treeLargerPart hT).card)
    [Fintype ((bellGraph T 3).neighborSet (treeBipartition hT))] :
    (bellGraph T 3).degree (treeBipartition hT) = Fintype.card V - 1 := by
  classical
  have hsum := card_treeSmallerPart_add_treeLargerPart hT
  have hfilt : {v : V | (treeBipartition hT).partOf v ≠ {v}} =
      (treeLargerPart hT : Set V) := by
    ext v; simp only [Set.mem_ofPred_eq, Finset.mem_coe, ne_eq]
    rw [treeBipartition_partOf_eq hT v]
    by_cases hvX : v ∈ treeSmallerPart hT
    · simp only [hvX, ↓reduceIte]
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hX
      have hv : v = c := Finset.mem_singleton.mp (hc ▸ hvX)
      have hset : (treeSmallerPart hT : Set V) = {v} := by rw [hc, hv, Finset.coe_singleton]
      have hvY : v ∉ treeLargerPart hT :=
        Finset.disjoint_left.mp (disjoint_treeSmallerPart_treeLargerPart hT) hvX
      exact ⟨fun h ↦ (h hset).elim, fun h ↦ (hvY h).elim⟩
    · simp only [hvX, ↓reduceIte]
      have hvY : v ∈ treeLargerPart hT :=
        (Finset.mem_union.mp ((treeSmallerPart_union_treeLargerPart hT).symm ▸
          Finset.mem_univ v)).resolve_left hvX
      refine ⟨fun _ ↦ hvY, fun _ h ↦ ?_⟩
      have hc := congr_arg Set.ncard h
      rw [Set.ncard_coe_finset, Set.ncard_singleton] at hc; omega
  have hdeg : (bellGraph T 3).degree (treeBipartition hT) =
      ((bellGraph T 3).neighborSet (treeBipartition hT)).ncard := by
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  rw [hdeg, neighborSet_treeBipartition_eq hT (by omega), hfilt,
    ← Finset.coe_image, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  · omega
  · intro u hu v _ heq
    rcases (treeBipartitionNeighbor_eq_iff hT hY).mp heq with rfl | ⟨huX, _, _⟩
    · rfl
    · exact False.elim (Finset.disjoint_left.mp (disjoint_treeSmallerPart_treeLargerPart hT) huX hu)

/-- `lem:degree-of-bipartition` (Case `|X| = 2`, `3 ≤ |Y|`): `deg(Z) = n - 1`. -/
theorem degree_treeBipartition_eq_of_card_eq_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hX : (treeSmallerPart hT).card = 2)
    (hY : 3 ≤ (treeLargerPart hT).card)
    [Fintype ((bellGraph T 3).neighborSet (treeBipartition hT))] :
    (bellGraph T 3).degree (treeBipartition hT) = Fintype.card V - 1 := by
  classical
  have hsum := card_treeSmallerPart_add_treeLargerPart hT
  obtain ⟨u₀, w₀, huw, hXeq⟩ := Finset.card_eq_two.mp hX
  have hpart_ne : ∀ v : V, (treeBipartition hT).partOf v ≠ {v} := fun v h ↦ by
    rw [treeBipartition_partOf_eq hT v] at h
    split_ifs at h <;> have hc := congr_arg Set.ncard h <;>
      rw [Set.ncard_coe_finset, Set.ncard_singleton] at hc <;> omega
  have hfilt : {v : V | (treeBipartition hT).partOf v ≠ {v}} = Set.univ :=
    Set.eq_univ_iff_forall.mpr hpart_ne
  have himg : treeBipartitionNeighbor hT '' Set.univ =
      treeBipartitionNeighbor hT '' ((insert u₀ (treeLargerPart hT) : Finset V) : Set V) := by
    ext R; simp only [Set.mem_image, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_insert]
    refine ⟨?_, fun ⟨v, _, hv⟩ ↦ ⟨v, hv⟩⟩
    rintro ⟨v, rfl⟩
    by_cases hvX : v ∈ treeSmallerPart hT
    · refine ⟨u₀, Or.inl rfl, (treeBipartitionNeighbor_eq_iff hT hY).mpr (Or.inr ⟨?_, hvX, hX⟩)⟩
      rw [hXeq]; exact Finset.mem_insert_self _ _
    · have hvY : v ∈ treeLargerPart hT :=
        (Finset.mem_union.mp ((treeSmallerPart_union_treeLargerPart hT).symm ▸
          Finset.mem_univ v)).resolve_left hvX
      exact ⟨v, Or.inr hvY, rfl⟩
  have hinj : Set.InjOn (treeBipartitionNeighbor hT)
      ((insert u₀ (treeLargerPart hT) : Finset V) : Set V) := by
    intro a ha b hb heq
    rcases (treeBipartitionNeighbor_eq_iff hT hY).mp heq with rfl | ⟨haX, hbX, _⟩
    · rfl
    · have ha' : a = u₀ := (Finset.mem_insert.mp (Finset.mem_coe.mp ha)).resolve_right
        fun haY ↦ Finset.disjoint_left.mp (disjoint_treeSmallerPart_treeLargerPart hT) haX haY
      have hb' : b = u₀ := (Finset.mem_insert.mp (Finset.mem_coe.mp hb)).resolve_right
        fun hbY ↦ Finset.disjoint_left.mp (disjoint_treeSmallerPart_treeLargerPart hT) hbX hbY
      exact ha'.trans hb'.symm
  have hu0Y : u₀ ∉ treeLargerPart hT :=
    Finset.disjoint_left.mp (disjoint_treeSmallerPart_treeLargerPart hT)
      (hXeq ▸ Finset.mem_insert_self _ _)
  have hdeg : (bellGraph T 3).degree (treeBipartition hT) =
      ((bellGraph T 3).neighborSet (treeBipartition hT)).ncard := by
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  rw [hdeg, neighborSet_treeBipartition_eq hT (by omega), hfilt, himg,
    ← Finset.coe_image, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj,
    Finset.card_insert_of_notMem hu0Y]
  omega

/-- `lem:degree-of-bipartition` (Case `3 ≤ |X|`): `deg(Z) = n`. -/
theorem degree_treeBipartition_eq_of_three_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hX : 3 ≤ (treeSmallerPart hT).card)
    [Fintype ((bellGraph T 3).neighborSet (treeBipartition hT))] :
    (bellGraph T 3).degree (treeBipartition hT) = Fintype.card V := by
  classical
  have hY : 3 ≤ (treeLargerPart hT).card := hX.trans (treeSmallerPart_card_le hT)
  have hsum := card_treeSmallerPart_add_treeLargerPart hT
  have hpart_ne : ∀ v : V, (treeBipartition hT).partOf v ≠ {v} := fun v h ↦ by
    rw [treeBipartition_partOf_eq hT v] at h
    split_ifs at h <;> have hc := congr_arg Set.ncard h <;>
      rw [Set.ncard_coe_finset, Set.ncard_singleton] at hc <;> omega
  have hfilt : {v : V | (treeBipartition hT).partOf v ≠ {v}} = Set.univ :=
    Set.eq_univ_iff_forall.mpr hpart_ne
  have hinj : Function.Injective (treeBipartitionNeighbor hT) := fun u w heq ↦ by
    rcases (treeBipartitionNeighbor_eq_iff hT hY).mp heq with rfl | ⟨_, _, h2⟩
    · rfl
    · omega
  have hdeg : (bellGraph T 3).degree (treeBipartition hT) =
      ((bellGraph T 3).neighborSet (treeBipartition hT)).ncard := by
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  rw [hdeg, neighborSet_treeBipartition_eq hT (by omega), hfilt,
    ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-- `lem:degree-of-bipartition`: exact degree of `treeBipartition hT` for any finite tree of
order `n ≥ 6`. -/
theorem degree_treeBipartition_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 6 ≤ Fintype.card V)
    [Fintype ((bellGraph T 3).neighborSet (treeBipartition hT))] :
    (bellGraph T 3).degree (treeBipartition hT) =
      if 3 ≤ (treeSmallerPart hT).card then Fintype.card V else Fintype.card V - 1 := by
  have hsum := card_treeSmallerPart_add_treeLargerPart hT
  have hle := treeSmallerPart_card_le hT
  have hpos : 1 ≤ (treeSmallerPart hT).card :=
    Finset.card_pos.mpr (treeSmallerPart_nonempty hT (by omega))
  have hY : 3 ≤ (treeLargerPart hT).card := by omega
  split_ifs with h3
  · exact degree_treeBipartition_eq_of_three_le hT h3
  · have h12 : (treeSmallerPart hT).card = 1 ∨ (treeSmallerPart hT).card = 2 := by omega
    rcases h12 with h1 | h2
    · exact degree_treeBipartition_eq_of_card_eq_one hT h1 hY
    · exact degree_treeBipartition_eq_of_card_eq_two hT h2 hY

end Papers.arxiv_2512_10177
