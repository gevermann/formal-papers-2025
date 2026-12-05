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
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2512_10177.Defs
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Doubly Realized Edges and Concrete Bell Coloring Graph Examples

This module establishes Lemma `lem:double_edge` and Remark `rem:double-edge-responsible`
(characterization and multiplicity bound `≤ 2` for doubly realized edges) together with all
Section 1/2 concrete examples (`B_2(\overline{K}_2) ≃g K₂`, `B_3(K₃ ⊔ K₁) ≃g K₃`,
`B_3(P₄) ≃g C₄`, `B_3(K_{1,3}) ≃g B_4(K₃ ⊔ K₁) ≃g K₄`, non-isomorphism of the corresponding
multigraphs, and the counterexample showing that the decomposition in `lem:double_edge` requires
allowing `P` and `Q` to be swapped).
-/

public section

namespace Papers.arxiv_2512_10177

open SimpleGraph

/-! ### Internal Multiset Helper -/

private theorem map_sdiff_singleton_eq_self {V : Type*} {m : Multiset (Set V)} {v : V}
    (hv : ∀ s ∈ m, v ∉ s) : m.map (· \ {v}) = m := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    simp only [Multiset.map_cons, sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr
      (hv a (Multiset.mem_cons_self a s))), ih (fun b hb ↦ hv b (Multiset.mem_cons_of_mem hb))]

private theorem pairwise_disjoint_cons {α : Type*} [GeneralizedBooleanAlgebra α]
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

/-! ### Characterization of Doubly Realized Edges (`lem:double_edge`) -/

private theorem double_edge_of_mem_left {V : Type*} {G : SimpleGraph V} {k : ℕ} {v w : V}
    {P Q : StablePartition G k} (hw : AdjAt G k w P Q) (hvw : v ≠ w)
    {V₁ V₂ : Set V} {R : Multiset (Set V)} (hv₁ : v ∉ V₁) (hv₂ : v ∉ V₂)
    (hP : P.parts = insert v V₁ ::ₘ V₂ ::ₘ R) (hQ : Q.parts = V₁ ::ₘ insert v V₂ ::ₘ R)
    (hwV₁ : w ∈ V₁) :
    P.parts = ({v, w} : Set V) ::ₘ ∅ ::ₘ R ∧
      Q.parts = ({v} : Set V) ::ₘ ({w} : Set V) ::ₘ R := by
  have hdP := (pairwise_disjoint_cons.mp (hP ▸ P.pairwise_disjoint)).2
  have hw_ins : w ∈ insert v V₁ := Set.mem_insert_of_mem v hwV₁
  have hw₂ : w ∉ V₂ := Set.disjoint_left.mp (hdP V₂ (Multiset.mem_cons_self V₂ R)) hw_ins
  have hwR : ∀ s ∈ R, w ∉ s := fun s hs ↦
    Set.disjoint_left.mp (hdP s (Multiset.mem_cons_of_mem hs)) hw_ins
  set V₁' := V₁ \ {w}
  have hw₁' : w ∉ V₁' := fun h ↦ h.2 rfl
  have hv₁' : v ∉ V₁' := fun h ↦ hv₁ h.1
  have hV₁ : V₁ = insert w V₁' :=
    (Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hwV₁)).symm
  have hs1 : (insert v V₁) \ {w} = insert v V₁' := by
    ext x; simp only [hV₁, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | hx, hxw⟩
      · exact Or.inl rfl
      · exact False.elim (hxw rfl)
      · exact Or.inr hx
    · rintro (rfl | hx)
      · exact ⟨Or.inl rfl, hvw⟩
      · exact ⟨Or.inr (Or.inr hx), hx.2⟩
  have hs2 : (insert v V₂) \ {w} = insert v V₂ :=
    sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr fun h ↦
      (Set.mem_insert_iff.mp h).elim (fun hv ↦ hvw hv.symm) hw₂)
  have herP : P.eraseVertex w = insert v V₁' ::ₘ V₂ ::ₘ R := by
    rw [StablePartition.eraseVertex_def, hP, Multiset.map_cons, Multiset.map_cons, hs1,
      sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hw₂), map_sdiff_singleton_eq_self hwR]
  have herQ : Q.eraseVertex w = V₁' ::ₘ insert v V₂ ::ₘ R := by
    rw [StablePartition.eraseVertex_def, hQ, Multiset.map_cons, Multiset.map_cons, hs2,
      map_sdiff_singleton_eq_self hwR]
  have hpair : (insert v V₁' ::ₘ {V₂} : Multiset (Set V)) = V₁' ::ₘ {insert v V₂} := by
    have hadd : (insert v V₁' ::ₘ {V₂}) + R = (V₁' ::ₘ {insert v V₂}) + R := by
      simpa using herP.symm.trans (hw.eraseVertex_eq.trans herQ)
    exact Multiset.add_left_inj.mp hadd
  have hins_mem : insert v V₁' ∈ (V₁' ::ₘ {insert v V₂} : Multiset (Set V)) :=
    hpair ▸ Multiset.mem_cons_self _ _
  have hins_eq : insert v V₁' = insert v V₂ := Multiset.mem_singleton.mp
    ((Multiset.mem_cons.mp hins_mem).resolve_left fun h ↦ hv₁' (h ▸ Set.mem_insert v V₁'))
  have hV12_eq : V₁' = V₂ := by
    simpa [Set.insert_sdiff_self_of_notMem hv₁', Set.insert_sdiff_self_of_notMem hv₂] using
      congr_arg (· \ {v}) hins_eq
  have hV₂_empty : V₂ = ∅ := by
    rw [← Set.bot_eq_empty, ← disjoint_self]
    refine Disjoint.mono_left ?_ (hdP V₂ (Multiset.mem_cons_self V₂ R))
    rw [← hV12_eq]; exact Set.sdiff_subset.trans (Set.subset_insert v V₁)
  have hV₁_eq : V₁ = {w} := by rw [hV₁, hV12_eq, hV₂_empty]; ext x; simp
  have hsing : insert v (∅ : Set V) = {v} := by ext x; simp
  exact ⟨by rw [hP, hV₁_eq, hV₂_empty], by rw [hQ, hV₁_eq, hV₂_empty, hsing, Multiset.cons_swap]⟩

/-- Characterization of doubly realized edges: if distinct vertices `v ≠ w` both realize `P ~ Q`,
then `v` and `w` are nonadjacent in `G`, `2 ≤ k`, and up to swapping `P` and `Q` their parts
decompose as `{{v, w}, ∅} ∪ R` and `{{v}, {w}} ∪ R`. -/
theorem adjAt_double_edge_decomp {V : Type*} {G : SimpleGraph V} {k : ℕ} {v w : V}
    {P Q : StablePartition G k} (hv : AdjAt G k v P Q) (hw : AdjAt G k w P Q) (hvw : v ≠ w) :
    ¬ G.Adj v w ∧ 2 ≤ k ∧ ∃ R : Multiset (Set V),
      R.card = k - 2 ∧ (∀ s ∈ R, G.IsIndepSet s) ∧ (∀ s ∈ R, v ∉ s ∧ w ∉ s) ∧
      ((P.parts = ({v, w} : Set V) ::ₘ ∅ ::ₘ R ∧
          Q.parts = ({v} : Set V) ::ₘ ({w} : Set V) ::ₘ R) ∨
        (Q.parts = ({v, w} : Set V) ::ₘ ∅ ::ₘ R ∧
          P.parts = ({v} : Set V) ::ₘ ({w} : Set V) ::ₘ R)) := by
  obtain ⟨V₁, V₂, R, hV12, hv₁, hv₂, hP, hQ⟩ := adjAt_iff_exists_parts.mp hv
  have hdecomp : (P.parts = ({v, w} : Set V) ::ₘ ∅ ::ₘ R ∧
      Q.parts = ({v} : Set V) ::ₘ ({w} : Set V) ::ₘ R) ∨
      (Q.parts = ({v, w} : Set V) ::ₘ ∅ ::ₘ R ∧
      P.parts = ({v} : Set V) ::ₘ ({w} : Set V) ::ₘ R) := by
    obtain ⟨s, hs, hws⟩ := P.exists_mem w
    rw [hP, Multiset.mem_cons, Multiset.mem_cons] at hs
    rcases hs with rfl | rfl | hs
    · exact Or.inl (double_edge_of_mem_left hw hvw hv₁ hv₂ hP hQ
        ((Set.mem_insert_iff.mp hws).resolve_left hvw.symm))
    · exact Or.inr (double_edge_of_mem_left hw.symm hvw hv₂ hv₁
        (hQ.trans (Multiset.cons_swap _ _ _)) (hP.trans (Multiset.cons_swap _ _ _)) hws)
    · exfalso
      obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem hs
      have hpP : (s ::ₘ insert v V₁ ::ₘ V₂ ::ₘ R').Pairwise Disjoint := by
        have hswap : s ::ₘ insert v V₁ ::ₘ V₂ ::ₘ R' = insert v V₁ ::ₘ V₂ ::ₘ s ::ₘ R' := by
          rw [Multiset.cons_swap s, Multiset.cons_swap V₂ s]
        exact hswap ▸ hP ▸ P.pairwise_disjoint
      have hds := (pairwise_disjoint_cons.mp hpP).2
      have hw_ins1 : w ∉ insert v V₁ :=
        Set.disjoint_left.mp (hds _ (Multiset.mem_cons_self _ _)) hws
      have hw₂ : w ∉ V₂ :=
        Set.disjoint_left.mp (hds _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))) hws
      have hwR' : ∀ t ∈ R', w ∉ t := fun t ht ↦ Set.disjoint_left.mp
        (hds _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ht))) hws
      have hw₁ : w ∉ V₁ := fun h ↦ hw_ins1 (Set.mem_insert_of_mem v h)
      have hw_ins2 : w ∉ insert v V₂ := fun h ↦
        (Set.mem_insert_iff.mp h).elim (fun hv ↦ hvw hv.symm) hw₂
      have herP : P.eraseVertex w = insert v V₁ ::ₘ V₂ ::ₘ (s \ {w}) ::ₘ R' := by
        rw [StablePartition.eraseVertex_def, hP, Multiset.map_cons, Multiset.map_cons,
          Multiset.map_cons, sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hw_ins1),
          sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hw₂),
          map_sdiff_singleton_eq_self hwR']
      have herQ : Q.eraseVertex w = V₁ ::ₘ insert v V₂ ::ₘ (s \ {w}) ::ₘ R' := by
        rw [StablePartition.eraseVertex_def, hQ, Multiset.map_cons, Multiset.map_cons,
          Multiset.map_cons, sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hw₁),
          sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hw_ins2),
          map_sdiff_singleton_eq_self hwR']
      have hheq : insert v V₁ ::ₘ V₂ ::ₘ (s \ {w}) ::ₘ R' =
          V₁ ::ₘ insert v V₂ ::ₘ (s \ {w}) ::ₘ R' :=
        herP.symm.trans (hw.eraseVertex_eq.trans herQ)
      have hpair : (insert v V₁ ::ₘ {V₂} : Multiset (Set V)) = V₁ ::ₘ {insert v V₂} := by
        have hadd : (insert v V₁ ::ₘ {V₂}) + ((s \ {w}) ::ₘ R') =
            (V₁ ::ₘ {insert v V₂}) + ((s \ {w}) ::ₘ R') := by
          rw [Multiset.cons_add, Multiset.singleton_add, Multiset.cons_add,
            Multiset.singleton_add]
          exact hheq
        exact Multiset.add_left_inj.mp hadd
      have hins_mem : insert v V₁ ∈ (V₁ ::ₘ {insert v V₂} : Multiset (Set V)) :=
        hpair ▸ Multiset.mem_cons_self _ _
      have hins_eq : insert v V₁ = insert v V₂ := Multiset.mem_singleton.mp
        ((Multiset.mem_cons.mp hins_mem).resolve_left fun h ↦ hv₁ (h ▸ Set.mem_insert v V₁))
      have hd := congr_arg (· \ {v}) hins_eq
      rw [Set.insert_sdiff_self_of_notMem hv₁, Set.insert_sdiff_self_of_notMem hv₂] at hd
      exact hV12 hd
  obtain ⟨S, hS⟩ : ∃ S : StablePartition G k, S.parts = ({v, w} : Set V) ::ₘ ∅ ::ₘ R :=
    hdecomp.elim (fun h ↦ ⟨P, h.1⟩) (fun h ↦ ⟨Q, h.1⟩)
  have hnotadj : ¬ G.Adj v w := S.not_adj_of_mem_same_part (hS ▸ Multiset.mem_cons_self _ _)
    (Set.mem_insert v {w}) (Set.mem_insert_of_mem v rfl)
  have hcard : R.card + 2 = k := by
    have hc := S.card_parts; rw [hS, Multiset.card_cons, Multiset.card_cons] at hc; exact hc
  have hpS := (pairwise_disjoint_cons.mp (hS ▸ S.pairwise_disjoint)).2
  exact ⟨hnotadj, by omega, R, by omega,
    fun s hs ↦ S.isIndepSet_of_mem (hS ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs)),
    fun s hs ↦
      let hd := hpS s (Multiset.mem_cons_of_mem hs)
      ⟨Set.disjoint_left.mp hd (Set.mem_insert v {w}),
        Set.disjoint_left.mp hd (Set.mem_insert_of_mem v rfl)⟩,
    hdecomp⟩

private theorem adjAt_of_pair_empty_parts {V : Type*} {G : SimpleGraph V} {k : ℕ} {v w : V}
    {P Q : StablePartition G k} (hvw : v ≠ w) {R : Multiset (Set V)}
    (hP : P.parts = ({v, w} : Set V) ::ₘ ∅ ::ₘ R)
    (hQ : Q.parts = ({v} : Set V) ::ₘ ({w} : Set V) ::ₘ R) :
    AdjAt G k v P Q := by
  have hsing : insert v (∅ : Set V) = {v} := by ext x; simp
  exact adjAt_iff_exists_parts.mpr ⟨{w}, ∅, R, Set.singleton_ne_empty w,
    Set.mem_singleton_iff.not.mpr hvw, Set.notMem_empty v, hP,
    by rw [hQ, hsing, Multiset.cons_swap]⟩

/-- Exact iff characterization of doubly realized edges for distinct vertices `v ≠ w`. -/
theorem adjAt_and_adjAt_iff_decomp {V : Type*} {G : SimpleGraph V} {k : ℕ} {v w : V}
    {P Q : StablePartition G k} (hvw : v ≠ w) :
    AdjAt G k v P Q ∧ AdjAt G k w P Q ↔
      ∃ R : Multiset (Set V),
        (P.parts = ({v, w} : Set V) ::ₘ ∅ ::ₘ R ∧
            Q.parts = ({v} : Set V) ::ₘ ({w} : Set V) ::ₘ R) ∨
          (Q.parts = ({v, w} : Set V) ::ₘ ∅ ::ₘ R ∧
            P.parts = ({v} : Set V) ::ₘ ({w} : Set V) ::ₘ R) := by
  refine ⟨fun ⟨hv, hw⟩ ↦ let ⟨_, _, R, _, _, _, hd⟩ := adjAt_double_edge_decomp hv hw hvw
    ⟨R, hd⟩, ?_⟩
  rintro ⟨R, ⟨hP, hQ⟩ | ⟨hQ, hP⟩⟩
  · exact ⟨adjAt_of_pair_empty_parts hvw hP hQ,
      adjAt_of_pair_empty_parts hvw.symm (by simpa [Set.pair_comm] using hP)
        (by rw [hQ, Multiset.cons_swap])⟩
  · exact ⟨(adjAt_of_pair_empty_parts hvw hQ hP).symm,
      (adjAt_of_pair_empty_parts hvw.symm (by simpa [Set.pair_comm] using hQ)
        (by rw [hP, Multiset.cons_swap])).symm⟩

private theorem partOf_union_eq_pair_of_double_edge {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {v w : V} {P Q : StablePartition G k} (hv : AdjAt G k v P Q) (hw : AdjAt G k w P Q)
    (hvw : v ≠ w) : P.partOf v ∪ Q.partOf v = {v, w} := by
  obtain ⟨R, ⟨hP, hQ⟩ | ⟨hQ, hP⟩⟩ := (adjAt_and_adjAt_iff_decomp hvw).mp ⟨hv, hw⟩
  · rw [P.partOf_eq_of_mem (hP ▸ Multiset.mem_cons_self _ _) (Set.mem_insert v {w}),
      Q.partOf_eq_of_mem (hQ ▸ Multiset.mem_cons_self _ _) rfl]; ext x; simp
  · rw [P.partOf_eq_of_mem (hP ▸ Multiset.mem_cons_self _ _) rfl,
      Q.partOf_eq_of_mem (hQ ▸ Multiset.mem_cons_self _ _) (Set.mem_insert v {w})]; ext x; simp

/-- At most two distinct vertices of `G` can simultaneously realize the same edge `P ~ Q`. -/
theorem eq_or_eq_of_adjAt_three {V : Type*} {G : SimpleGraph V} {k : ℕ} {v w x : V}
    {P Q : StablePartition G k} (hv : AdjAt G k v P Q) (hw : AdjAt G k w P Q)
    (hx : AdjAt G k x P Q) (hvw : v ≠ w) : x = v ∨ x = w := by
  by_cases hxv : x = v
  · exact Or.inl hxv
  · have hpair : ({v, x} : Set V) = {v, w} :=
      (partOf_union_eq_pair_of_double_edge hv hx (Ne.symm hxv)).symm.trans
        (partOf_union_eq_pair_of_double_edge hv hw hvw)
    exact (Set.mem_insert_iff.mp (hpair ▸ Set.mem_insert_of_mem v rfl)).imp_right
      Set.mem_singleton_iff.mp

private theorem adjAt_set_eq_empty_or_subset_pair {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P Q : StablePartition G k) :
    {u : V | AdjAt G k u P Q} = ∅ ∨ ∃ v w : V, {u : V | AdjAt G k u P Q} ⊆ {v, w} := by
  by_cases hne : {u : V | AdjAt G k u P Q}.Nonempty
  · obtain ⟨v, hv⟩ := hne
    by_cases h2 : ∃ w, AdjAt G k w P Q ∧ v ≠ w
    · obtain ⟨w, hw, hvw⟩ := h2
      exact Or.inr ⟨v, w, fun x hx ↦ by
        rcases eq_or_eq_of_adjAt_three hv hw hx hvw with rfl | rfl
        · exact Set.mem_insert x {w}
        · exact Set.mem_insert_of_mem v rfl⟩
    · push Not at h2
      exact Or.inr ⟨v, v, fun x hx ↦ Set.mem_insert_iff.mpr (Or.inl (h2 x hx).symm)⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

/-- The set of vertices responsible for any pair `(P, Q)` of stable `k`-partitions is finite,
even when `V` is infinite. -/
theorem finite_adjAt_set {V : Type*} {G : SimpleGraph V} {k : ℕ} (P Q : StablePartition G k) :
    {u : V | AdjAt G k u P Q}.Finite := by
  rcases adjAt_set_eq_empty_or_subset_pair P Q with h | ⟨v, w, h⟩
  · rw [h]; exact Set.finite_empty
  · exact ((Set.finite_singleton w).insert v).subset h

/-- Every edge of `bellGraph G k` has extended multiplicity at most `2`. -/
theorem encard_adjAt_le_two {V : Type*} {G : SimpleGraph V} {k : ℕ} (P Q : StablePartition G k) :
    {u : V | AdjAt G k u P Q}.encard ≤ 2 := by
  rcases adjAt_set_eq_empty_or_subset_pair P Q with h | ⟨v, w, h⟩
  · rw [h]; simp
  · calc
      {u : V | AdjAt G k u P Q}.encard ≤ ({v, w} : Set V).encard := Set.encard_le_encard h
      _ ≤ ({w} : Set V).encard + 1 := Set.encard_insert_le {w} v
      _ = 2 := by rw [Set.encard_singleton]; rfl

/-- Every edge of `bellGraph G k` is realized by at most `2` vertices of `G`. -/
theorem ncard_adjAt_le_two {V : Type*} {G : SimpleGraph V} {k : ℕ} (P Q : StablePartition G k) :
    {u : V | AdjAt G k u P Q}.ncard ≤ 2 := by
  rcases adjAt_set_eq_empty_or_subset_pair P Q with h | ⟨v, w, h⟩
  · rw [h]; simp
  · calc
      {u : V | AdjAt G k u P Q}.ncard ≤ ({v, w} : Set V).ncard :=
        Set.ncard_le_ncard h ((Set.finite_singleton w).insert v)
      _ ≤ ({w} : Set V).ncard + 1 := Set.ncard_insert_le v {w}
      _ = 2 := by rw [Set.ncard_singleton]

/-! ### Finite Partition Constructors and Concrete Examples -/

private def ofFinsetList {V : Type*} {G : SimpleGraph V} (L : List (Finset V)) {k : ℕ}
    (hk : L.length = k) (hdisj : L.Pairwise Disjoint) (hcov : ∀ v : V, ∃ s ∈ L, v ∈ s)
    (hind : ∀ s ∈ L, G.IsIndepSet (s : Set V)) : StablePartition G k where
  parts := (L.map (fun s : Finset V ↦ (s : Set V)) : List (Set V))
  card_parts := by simp [hk]
  pairwise_disjoint := ⟨L.map (fun s : Finset V ↦ (s : Set V)), rfl,
    hdisj.map _ fun _ _ h ↦ Finset.disjoint_coe.mpr h⟩
  exists_mem v := by
    obtain ⟨s, hs, hv⟩ := hcov v
    exact ⟨(s : Set V), Multiset.mem_coe.mpr (List.mem_map_of_mem hs), Finset.mem_coe.mpr hv⟩
  isIndepSet_of_mem := by
    intro t ht; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ht)
    exact hind s hs

private theorem ofFinsetList_eq_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {L₁ L₂ : List (Finset V)} {hk₁ : L₁.length = k} {hk₂ : L₂.length = k}
    {hd₁ hd₂ hc₁ hc₂ hi₁ hi₂} :
    ofFinsetList (G := G) L₁ hk₁ hd₁ hc₁ hi₁ = ofFinsetList L₂ hk₂ hd₂ hc₂ hi₂ ↔ L₁.Perm L₂ := by
  rw [← StablePartition.parts_inj]
  change Multiset.map (fun s : Finset V ↦ (s : Set V)) (L₁ : Multiset (Finset V)) =
    Multiset.map (fun s : Finset V ↦ (s : Set V)) (L₂ : Multiset (Finset V)) ↔ L₁.Perm L₂
  rw [(Multiset.map_injective Finset.coe_injective).eq_iff, Multiset.coe_eq_coe]

private theorem eraseVertex_ofFinsetList_eq_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {v : V} {L₁ L₂ : List (Finset V)} {hk₁ : L₁.length = k} {hk₂ : L₂.length = k}
    {hd₁ hd₂ hc₁ hc₂ hi₁ hi₂} :
    (ofFinsetList (G := G) L₁ hk₁ hd₁ hc₁ hi₁).eraseVertex v =
      (ofFinsetList (G := G) L₂ hk₂ hd₂ hc₂ hi₂).eraseVertex v ↔
        (L₁.map (·.erase v)).Perm (L₂.map (·.erase v)) := by
  have her : ∀ (L : List (Finset V)) (hk : L.length = k) hd hc hi,
      (ofFinsetList (G := G) L hk hd hc hi).eraseVertex v =
        Multiset.map (fun s : Finset V ↦ (s : Set V)) (L.map (·.erase v) : Multiset (Finset V)) :=
    fun L _ _ _ _ ↦ by
      rw [StablePartition.eraseVertex_def]
      change ((L.map (fun s : Finset V ↦ (s : Set V)) : List (Set V)) : Multiset (Set V)).map
          (· \ {v}) =
        Multiset.map (fun s : Finset V ↦ (s : Set V))
          ((L.map (·.erase v) : List (Finset V)) : Multiset (Finset V))
      simp only [Multiset.map_coe, Multiset.coe_eq_coe, List.map_map]
      have hfn : ((· \ {v}) ∘ fun s : Finset V ↦ (s : Set V)) =
          ((fun s : Finset V ↦ (s : Set V)) ∘ (·.erase v)) := by
        funext s; simp [Finset.coe_erase]
      rw [hfn]
  rw [her, her, (Multiset.map_injective Finset.coe_injective).eq_iff, Multiset.coe_eq_coe]

private noncomputable def bellGraphIsoOfFinsetTable {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (L : W → List (Finset V))
    (hk : ∀ a, (L a).length = k) (hd : ∀ a, (L a).Pairwise Disjoint)
    (hc : ∀ a (v : V), ∃ s ∈ L a, v ∈ s) (hi : ∀ a, ∀ s ∈ L a, G.IsIndepSet (s : Set V))
    (hinj : ∀ a b, (L a).Perm (L b) → a = b)
    (hsurj : ∀ P : StablePartition G k,
      ∃ a : W, P = ofFinsetList (L a) (hk a) (hd a) (hc a) (hi a))
    (hadj : ∀ a b : W,
      (∃ v : V, ¬ (L a).Perm (L b) ∧ ((L a).map (·.erase v)).Perm ((L b).map (·.erase v))) ↔
        H.Adj a b) :
    bellGraph G k ≃g H := by
  let f : W → StablePartition G k := fun a ↦ ofFinsetList (L a) (hk a) (hd a) (hc a) (hi a)
  have hf_inj : Function.Injective f := fun a b h ↦ hinj a b (ofFinsetList_eq_iff.mp h)
  have hf_surj : Function.Surjective f := fun P ↦ by
    obtain ⟨a, rfl⟩ := hsurj P; exact ⟨a, rfl⟩
  let e := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  exact
    { toEquiv := e.symm
      map_rel_iff' := fun {P Q} ↦ by
        obtain ⟨a, rfl⟩ := e.surjective P
        obtain ⟨b, rfl⟩ := e.surjective Q
        change H.Adj (e.symm (e a)) (e.symm (e b)) ↔ (bellGraph G k).Adj (f a) (f b)
        rw [e.symm_apply_apply, e.symm_apply_apply, ← hadj a b]
        simp only [bellGraph_adj, adjAt_iff, f, ne_eq, ofFinsetList_eq_iff,
          eraseVertex_ofFinsetList_eq_iff] }

private theorem surj_of_table_of_le_3 {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (L : W → List (Finset V))
    (hk : ∀ a, (L a).length = k) (hd : ∀ a, (L a).Pairwise Disjoint)
    (hc : ∀ a (v : V), ∃ s ∈ L a, v ∈ s) (hi : ∀ a, ∀ s ∈ L a, G.IsIndepSet (s : Set V))
    (hmem : ∀ c : V → Fin k, (∀ u v, G.Adj u v → c u ≠ c v) →
      ∃ a : W, (List.ofFn fun j : Fin k ↦ Finset.univ.filter (c · = j)).Perm (L a)) :
    ∀ P : StablePartition G k,
      ∃ a : W, P = ofFinsetList (L a) (hk a) (hd a) (hc a) (hi a) := by
  classical
  intro P
  obtain ⟨col, rfl⟩ := P.exists_ofColoring
  obtain ⟨a, hperm⟩ := hmem col fun u v h ↦ col.valid h
  refine ⟨a, StablePartition.ext ?_⟩
  rw [StablePartition.parts_ofColoring]
  have h2 : (ofFinsetList (L a) (hk a) (hd a) (hc a) (hi a)).parts =
      ↑((L a).map (fun s : Finset V ↦ (s : Set V))) := rfl
  rw [h2]
  have hmap : ((List.ofFn fun j : Fin k ↦ Finset.univ.filter (col · = j)).map
      (fun s : Finset V ↦ (s : Set V)) : List (Set V)) =
      List.ofFn fun j : Fin k ↦ ({v : V | col v = j} : Set V) := by
    simp [List.ofFn_eq_map, Finset.coe_filter]
  rw [← hmap, Multiset.coe_eq_coe]
  exact hperm.map (fun s : Finset V ↦ (s : Set V))

/-- Counterexample showing that the symmetric hypothesis `AdjAt G k v P Q ∧ AdjAt G k w P Q`
requires allowing `P` and `Q` to be swapped in the decomposition `{{v, w}, ∅} ∪ R`. -/
theorem double_edge_asymmetric_counterexample :
    ∃ P Q : StablePartition (⊥ : SimpleGraph (Fin 2)) 2,
      P ≠ Q ∧ (0 : Fin 2) ≠ 1 ∧
      AdjAt (⊥ : SimpleGraph (Fin 2)) 2 0 P Q ∧
      AdjAt (⊥ : SimpleGraph (Fin 2)) 2 1 P Q ∧
      (∅ : Set (Fin 2)) ∉ P.parts ∧
      ¬ ∃ R : Multiset (Set (Fin 2)), P.parts = ({0, 1} : Set (Fin 2)) ::ₘ ∅ ::ₘ R := by
  let P : StablePartition (⊥ : SimpleGraph (Fin 2)) 2 :=
    ofFinsetList [{0}, {1}] rfl (by decide) (by decide) (by decide)
  let Q : StablePartition (⊥ : SimpleGraph (Fin 2)) 2 :=
    ofFinsetList [{0, 1}, ∅] rfl (by decide) (by decide) (by decide)
  have hne : P ≠ Q := fun h ↦ absurd (ofFinsetList_eq_iff.mp h) (by decide)
  have hnotempty : (∅ : Set (Fin 2)) ∉ P.parts := by
    intro hmem
    simp only [P, ofFinsetList, List.map_cons, List.map_nil, Multiset.mem_coe,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h
    · have : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := by rw [h]; simp
      exact this
    · have : (1 : Fin 2) ∈ (∅ : Set (Fin 2)) := by rw [h]; simp
      exact this
  exact ⟨P, Q, hne, by decide,
    adjAt_iff.mpr ⟨hne, eraseVertex_ofFinsetList_eq_iff.mpr (by decide)⟩,
    adjAt_iff.mpr ⟨hne, eraseVertex_ofFinsetList_eq_iff.mpr (by decide)⟩,
    hnotempty, fun ⟨R, hR⟩ ↦ hnotempty (hR ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))⟩

/-- The Bell `2`-coloring graph of the edgeless graph on `2` vertices is isomorphic to `K₂`. -/
noncomputable def bellGraphBotFin2Iso :
    bellGraph (⊥ : SimpleGraph (Fin 2)) 2 ≃g completeGraph (Fin 2) :=
  bellGraphIsoOfFinsetTable (![[{0, 1}, ∅], [{0}, {1}]])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (surj_of_table_of_le_3 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide)

private local instance instDecidableRelK3SumK1Adj :
    DecidableRel (completeGraph (Fin 3) ⊕g completeGraph (Fin 1)).Adj := fun a b ↦
  match a, b with
  | .inl x, .inl y => decidable_of_iff (x ≠ y) (by simp)
  | .inr x, .inr y => decidable_of_iff (x ≠ y) (by simp)
  | .inl _, .inr _ => isFalse (by simp)
  | .inr _, .inl _ => isFalse (by simp)

/-- The Bell `3`-coloring graph of `K₃ ⊔ K₁` is isomorphic to `K₃`. -/
noncomputable def bellGraphK3SumK1ThreeIso :
    bellGraph (completeGraph (Fin 3) ⊕g completeGraph (Fin 1)) 3 ≃g completeGraph (Fin 3) :=
  bellGraphIsoOfFinsetTable
    (![[{.inl 0, .inr 0}, {.inl 1}, {.inl 2}],
       [{.inl 0}, {.inl 1, .inr 0}, {.inl 2}],
       [{.inl 0}, {.inl 1}, {.inl 2, .inr 0}]])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (surj_of_table_of_le_3 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide)

/-- The Bell `3`-coloring graph of the `4`-vertex path `P₄` is isomorphic to the `4`-cycle `C₄`. -/
noncomputable def bellGraphPathFourIso :
    bellGraph (pathGraph 4) 3 ≃g cycleGraph 4 :=
  bellGraphIsoOfFinsetTable
    (![[{0, 2}, {1}, {3}], [{0, 3}, {1}, {2}], [{0}, {1, 3}, {2}], [{0, 2}, {1, 3}, ∅]])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (surj_of_table_of_le_3 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide)

/-- The Bell `2`-coloring graph of the edgeless graph on `3` vertices is isomorphic to `K₄`. -/
noncomputable def bellGraphBotFin3TwoIso :
    bellGraph (⊥ : SimpleGraph (Fin 3)) 2 ≃g completeGraph (Fin 4) :=
  bellGraphIsoOfFinsetTable
    (![[{0, 1, 2}, ∅], [{0}, {1, 2}], [{0, 2}, {1}], [{0, 1}, {2}]])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (surj_of_table_of_le_3 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide)

private def clawComplIsoBotFin3 :
    (starGraph (0 : Fin 4)).induce ({0}ᶜ : Set (Fin 4)) ≃g (⊥ : SimpleGraph (Fin 3)) where
  toEquiv :=
    { toFun := fun x ↦ x.1.pred x.2
      invFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      left_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 x.2)
      right_inv := fun i ↦ Fin.pred_succ i }
  map_rel_iff' {x y} := by
    simp only [bot_adj, induce_adj, starGraph_adj, false_iff, not_and, not_or]
    exact fun _ ↦ ⟨x.2, y.2⟩

/-- The Bell `3`-coloring multigraph of the claw `K_{1,3}` is isomorphic to the Bell `2`-coloring
multigraph of `K̄₃`. -/
noncomputable def bellMultigraphClawThreeIsoBotThree :
    (bellMultigraph (starGraph (0 : Fin 4)) 3).Iso (bellMultigraph (⊥ : SimpleGraph (Fin 3)) 2) :=
  (bellMultigraphUniversalIso isUniversal_starGraph_self 2).trans
    (bellMultigraphCongr clawComplIsoBotFin3 2)

/-- The Bell `3`-coloring graph of the claw `K_{1,3}` is isomorphic to `K₄`. -/
noncomputable def bellGraphClawThreeIso :
    bellGraph (starGraph (0 : Fin 4)) 3 ≃g completeGraph (Fin 4) :=
  (bellGraphUniversalIso isUniversal_starGraph_self 2).trans
    ((bellGraphCongr clawComplIsoBotFin3 2).trans bellGraphBotFin3TwoIso)

private def k3SumK1FourTable : Fin 4 → List (Finset (Fin 3 ⊕ Fin 1))
  | 0 => [{.inl 0, .inr 0}, {.inl 1}, {.inl 2}, ∅]
  | 1 => [{.inl 0}, {.inl 1, .inr 0}, {.inl 2}, ∅]
  | 2 => [{.inl 0}, {.inl 1}, {.inl 2, .inr 0}, ∅]
  | 3 => [{.inl 0}, {.inl 1}, {.inl 2}, {.inr 0}]

private theorem k3SumK1FourTable_len (a : Fin 4) : (k3SumK1FourTable a).length = 4 := by
  fin_cases a <;> rfl

private theorem k3SumK1FourTable_disj (a : Fin 4) :
    (k3SumK1FourTable a).Pairwise Disjoint := by
  fin_cases a
  · decide
  · decide
  · decide
  · decide

private theorem k3SumK1FourTable_cov (a : Fin 4) (v : Fin 3 ⊕ Fin 1) :
    ∃ s ∈ k3SumK1FourTable a, v ∈ s := by
  fin_cases a
  · revert v; decide
  · revert v; decide
  · revert v; decide
  · revert v; decide

private theorem k3SumK1FourTable_indep (a : Fin 4) :
    ∀ s ∈ k3SumK1FourTable a,
      (completeGraph (Fin 3) ⊕g completeGraph (Fin 1)).IsIndepSet (s : Set _) := by
  fin_cases a
  · decide
  · decide
  · decide
  · decide

private theorem stablePartition_k3sumk1_four_cases
    (P : StablePartition (completeGraph (Fin 3) ⊕g completeGraph (Fin 1)) 4) :
    ∃ a : Fin 4, P = ofFinsetList (k3SumK1FourTable a) (k3SumK1FourTable_len a)
      (k3SumK1FourTable_disj a) (k3SumK1FourTable_cov a) (k3SumK1FourTable_indep a) := by
  have hQ_part : ∀ (a : Fin 4) (s : Finset (Fin 3 ⊕ Fin 1)) (v : Fin 3 ⊕ Fin 1),
      s ∈ k3SumK1FourTable a → v ∈ s →
      (ofFinsetList (k3SumK1FourTable a) (k3SumK1FourTable_len a)
        (k3SumK1FourTable_disj a) (k3SumK1FourTable_cov a) (k3SumK1FourTable_indep a)).partOf v =
        (s : Set _) := fun a s v hs hv ↦
    StablePartition.partOf_eq_of_mem _
      (by simp only [ofFinsetList, Multiset.mem_coe, List.mem_map]; exact ⟨s, hs, rfl⟩) hv
  have hdisj : ∀ (i j : Fin 3), i ≠ j →
      P.partOf (.inl i) ≠ P.partOf (.inl j) := fun i j hij ↦
    P.partOf_ne_of_adj (by simp [hij])
  have hsplit : ∀ (v : Fin 3 ⊕ Fin 1),
      (v = .inl 0 ∨ v = .inl 1 ∨ v = .inl 2 ∨ v = .inr 0) := fun v ↦ by
    rcases v with i | j
    · fin_cases i <;> simp
    · fin_cases j; simp
  have hcase0 : P.partOf (.inr 0) = P.partOf (.inl 0) →
      P = ofFinsetList (k3SumK1FourTable 0) (k3SumK1FourTable_len 0)
        (k3SumK1FourTable_disj 0) (k3SumK1FourTable_cov 0) (k3SumK1FourTable_indep 0) := by
    intro h0
    have h01 : P.partOf (.inr 0) ≠ P.partOf (.inl 1) :=
      fun h ↦ hdisj 0 1 (by decide) (h0.symm.trans h)
    have h02 : P.partOf (.inr 0) ≠ P.partOf (.inl 2) :=
      fun h ↦ hdisj 0 2 (by decide) (h0.symm.trans h)
    refine StablePartition.eq_of_forall_partOf_eq fun v ↦ ?_
    rcases hsplit v with rfl | rfl | rfl | rfl
    · rw [hQ_part 0 {.inl 0, .inr 0} (.inl 0) (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, hdisj 1 0 (by decide), hdisj 2 0 (by decide), h0]
    · rw [hQ_part 0 {.inl 1} (.inl 1) (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, hdisj 0 1 (by decide), hdisj 2 1 (by decide), h01]
    · rw [hQ_part 0 {.inl 2} (.inl 2) (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, hdisj 0 2 (by decide), hdisj 1 2 (by decide), h02]
    · rw [hQ_part 0 {.inl 0, .inr 0} (.inr 0) (by decide) (by decide), h0]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, hdisj 1 0 (by decide), hdisj 2 0 (by decide), h0]
  have hcase1 : P.partOf (.inr 0) = P.partOf (.inl 1) →
      P = ofFinsetList (k3SumK1FourTable 1) (k3SumK1FourTable_len 1)
        (k3SumK1FourTable_disj 1) (k3SumK1FourTable_cov 1) (k3SumK1FourTable_indep 1) := by
    intro h1
    have h10 : P.partOf (.inr 0) ≠ P.partOf (.inl 0) :=
      fun h ↦ hdisj 1 0 (by decide) (h1.symm.trans h)
    have h12 : P.partOf (.inr 0) ≠ P.partOf (.inl 2) :=
      fun h ↦ hdisj 1 2 (by decide) (h1.symm.trans h)
    refine StablePartition.eq_of_forall_partOf_eq fun v ↦ ?_
    rcases hsplit v with rfl | rfl | rfl | rfl
    · rw [hQ_part 1 {.inl 0} (.inl 0) (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, hdisj 1 0 (by decide), hdisj 2 0 (by decide), h10]
    · rw [hQ_part 1 {.inl 1, .inr 0} (.inl 1) (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, hdisj 0 1 (by decide), hdisj 2 1 (by decide), h1]
    · rw [hQ_part 1 {.inl 2} (.inl 2) (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, hdisj 0 2 (by decide), hdisj 1 2 (by decide), h12]
    · rw [hQ_part 1 {.inl 1, .inr 0} (.inr 0) (by decide) (by decide), h1]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, hdisj 0 1 (by decide), hdisj 2 1 (by decide), h1]
  have hcase2 : P.partOf (.inr 0) = P.partOf (.inl 2) →
      P = ofFinsetList (k3SumK1FourTable 2) (k3SumK1FourTable_len 2)
        (k3SumK1FourTable_disj 2) (k3SumK1FourTable_cov 2) (k3SumK1FourTable_indep 2) := by
    intro h2
    have h20 : P.partOf (.inr 0) ≠ P.partOf (.inl 0) :=
      fun h ↦ hdisj 2 0 (by decide) (h2.symm.trans h)
    have h21 : P.partOf (.inr 0) ≠ P.partOf (.inl 1) :=
      fun h ↦ hdisj 2 1 (by decide) (h2.symm.trans h)
    refine StablePartition.eq_of_forall_partOf_eq fun v ↦ ?_
    rcases hsplit v with rfl | rfl | rfl | rfl
    · rw [hQ_part 2 {.inl 0} (.inl 0) (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, hdisj 1 0 (by decide), hdisj 2 0 (by decide), h20]
    · rw [hQ_part 2 {.inl 1} (.inl 1) (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, hdisj 0 1 (by decide), hdisj 2 1 (by decide), h21]
    · rw [hQ_part 2 {.inl 2, .inr 0} (.inl 2) (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, hdisj 0 2 (by decide), hdisj 1 2 (by decide), h2]
    · rw [hQ_part 2 {.inl 2, .inr 0} (.inr 0) (by decide) (by decide), h2]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, hdisj 0 2 (by decide), hdisj 1 2 (by decide), h2]
  have hcase3 : P.partOf (.inr 0) ≠ P.partOf (.inl 0) →
      P.partOf (.inr 0) ≠ P.partOf (.inl 1) →
      P.partOf (.inr 0) ≠ P.partOf (.inl 2) →
      P = ofFinsetList (k3SumK1FourTable 3) (k3SumK1FourTable_len 3)
        (k3SumK1FourTable_disj 3) (k3SumK1FourTable_cov 3) (k3SumK1FourTable_indep 3) := by
    intro h0 h1 h2
    refine StablePartition.eq_of_forall_partOf_eq fun v ↦ ?_
    rcases hsplit v with rfl | rfl | rfl | rfl
    · rw [hQ_part 3 {.inl 0} (.inl 0) (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, hdisj 1 0 (by decide), hdisj 2 0 (by decide), h0]
    · rw [hQ_part 3 {.inl 1} (.inl 1) (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, hdisj 0 1 (by decide), hdisj 2 1 (by decide), h1]
    · rw [hQ_part 3 {.inl 2} (.inl 2) (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, hdisj 0 2 (by decide), hdisj 1 2 (by decide), h2]
    · rw [hQ_part 3 {.inr 0} (.inr 0) (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, h0.symm, h1.symm, h2.symm]
  by_cases h0 : P.partOf (.inr 0) = P.partOf (.inl 0)
  · exact ⟨0, hcase0 h0⟩
  · by_cases h1 : P.partOf (.inr 0) = P.partOf (.inl 1)
    · exact ⟨1, hcase1 h1⟩
    · by_cases h2 : P.partOf (.inr 0) = P.partOf (.inl 2)
      · exact ⟨2, hcase2 h2⟩
      · exact ⟨3, hcase3 h0 h1 h2⟩

/-- The Bell `4`-coloring graph of `K₃ ⊔ K₁` is isomorphic to `K₄`. -/
noncomputable def bellGraphK3SumK1FourIso :
    bellGraph (completeGraph (Fin 3) ⊕g completeGraph (Fin 1)) 4 ≃g completeGraph (Fin 4) :=
  bellGraphIsoOfFinsetTable k3SumK1FourTable k3SumK1FourTable_len k3SumK1FourTable_disj
    k3SumK1FourTable_cov k3SumK1FourTable_indep (by decide)
    stablePartition_k3sumk1_four_cases (by decide)

/-- Although `bellGraph (starGraph 0) 3` and `bellGraph (K₃ ⊔ K₁) 4` are both isomorphic to `K₄`,
their Bell coloring multigraphs are non-isomorphic because only the latter has doubly realized
edges. -/
theorem isEmpty_bellMultigraphClawThreeIsoK3SumK1Four :
    IsEmpty ((bellMultigraph (starGraph (0 : Fin 4)) 3).Iso
      (bellMultigraph (completeGraph (Fin 3) ⊕g completeGraph (Fin 1)) 4)) := by
  refine ⟨fun Φ ↦ ?_⟩
  let Ψ := bellMultigraphClawThreeIsoBotThree.symm.trans Φ
  let P : StablePartition (completeGraph (Fin 3) ⊕g completeGraph (Fin 1)) 4 :=
    ofFinsetList [{.inl 0, .inr 0}, {.inl 1}, {.inl 2}, ∅] rfl (by decide) (by decide) (by decide)
  let Q : StablePartition (completeGraph (Fin 3) ⊕g completeGraph (Fin 1)) 4 :=
    ofFinsetList [{.inl 0}, {.inl 1}, {.inl 2}, {.inr 0}] rfl (by decide) (by decide) (by decide)
  have hPQ : P ≠ Q := fun h ↦ absurd (ofFinsetList_eq_iff.mp h) (by decide)
  have hv₁ : AdjAt _ 4 (.inl 0) P Q :=
    adjAt_iff.mpr ⟨hPQ, eraseVertex_ofFinsetList_eq_iff.mpr (by decide)⟩
  have hv₂ : AdjAt _ 4 (.inr 0) P Q :=
    adjAt_iff.mpr ⟨hPQ, eraseVertex_ofFinsetList_eq_iff.mpr (by decide)⟩
  let eqv := bellMultigraphIsoAdjAtEquiv Ψ.symm P Q
  let u₁ := eqv ⟨.inl 0, hv₁⟩
  let u₂ := eqv ⟨.inr 0, hv₂⟩
  have hinj : (⟨.inl 0, hv₁⟩ : {v // AdjAt _ 4 v P Q}) ≠ ⟨.inr 0, hv₂⟩ := by
    intro h; cases h
  have hu12 : u₁.1 ≠ u₂.1 := fun h ↦ absurd (eqv.injective (Subtype.ext h)) hinj
  obtain ⟨_, _, R, hRcard, _, _, hd⟩ := adjAt_double_edge_decomp u₁.2 u₂.2 hu12
  have hR0 : R = 0 := Multiset.card_eq_zero.mp hRcard
  obtain ⟨S, hS⟩ : ∃ S : StablePartition (⊥ : SimpleGraph (Fin 3)) 2,
      S.parts = ({u₁.1, u₂.1} : Set (Fin 3)) ::ₘ ∅ ::ₘ 0 :=
    hd.elim (fun h ↦ ⟨_, hR0 ▸ h.1⟩) (fun h ↦ ⟨_, hR0 ▸ h.1⟩)
  have hex3 : ∀ a b : Fin 3, ∃ x : Fin 3, x ≠ a ∧ x ≠ b := by decide
  obtain ⟨x, hx1, hx2⟩ := hex3 u₁.1 u₂.1
  obtain ⟨s, hs, hxs⟩ := S.exists_mem x
  rw [hS, Multiset.mem_cons, Multiset.mem_cons] at hs
  rcases hs with rfl | rfl | h0
  · exact (Set.mem_insert_iff.mp hxs).elim hx1 fun h ↦ hx2 (Set.mem_singleton_iff.mp h)
  · exact hxs
  · exact Multiset.notMem_zero _ h0

end Papers.arxiv_2512_10177
