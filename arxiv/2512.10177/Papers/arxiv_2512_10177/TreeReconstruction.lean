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
public import Papers.arxiv_2512_10177.TreeDegrees
import PaperLib.Combinatorics.SimpleGraph.FoldedGraph
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases
import Papers.arxiv_2512_10177.DoubleBrooms
import Papers.arxiv_2512_10177.DoubleEdgesAndExamples
import Papers.arxiv_2512_10177.TreeDegreeClassification
import Papers.arxiv_2512_10177.TreeStars

/-!
# Generic Tree Reconstruction and Full Tree Reconstruction Theorem (`thm:tree-reconstruction`)

This module completes Section 5 (`sec:tree-reconstruction`) of `arXiv:2512.10177v1`:

1. `not_adjAt_double_of_three_le_treeSmallerPart`: generic trees (`3 ≤ |X|`) admit no doubly
   realized edges in `B_3(T)`.
2. `exists_common_neighbor_ne_treeBipartition_iff` (`lem:generic-tree-reconstruction`): for a
   generic tree (`3 ≤ |X|`), `Z_u` and `Z_v` (`u ≠ v`) share a common neighbor in `B_3(T)`
   distinct from `Z` if and only if `u` and `v` are nonadjacent in `T`.
3. `tree_iso_of_three_le_card_treeSmallerPart` and
   `bellGraph_tree_iso_iff_of_three_le_card_treeSmallerPart`: generic tree reconstruction
   corollary (`bell-graph.tex:1621-1623`).
4. `exists_bellGraph_tree_iso_not_iso_one_two`: concrete boundary witness showing
   `B_3(K₁) ≃g B_3(K₂)` while `K₁ ≄g K₂`.
5. `tree_iso_of_card_eq_le_five`, `bellGraph_tree_iso_iff_of_card_eq`, and
   `bellGraph_tree_iso_iff_of_nontrivial` (`thm:tree-reconstruction`): `B_3(T₁) ≃g B_3(T₂)` if
   and only if `T₁ ≃g T₂` for all equal-order trees (`n ≥ 1`) and all nontrivial trees
   (`2 ≤ n`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_10177

open SimpleGraph

/-! ### Generic Tree Non-Doubling and Diamond Criterion (`lem:generic-tree-reconstruction`) -/

/-- In a generic tree (`3 ≤ |X|`), no edge of `B_3(T)` is doubly realized. -/
theorem not_adjAt_double_of_three_le_treeSmallerPart {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hX : 3 ≤ (treeSmallerPart hT).card)
    {v w : V} (hvw : v ≠ w) (P Q : StablePartition T 3) :
    ¬ (AdjAt T 3 v P Q ∧ AdjAt T 3 w P Q) := by
  rintro ⟨hv, hw⟩
  obtain ⟨_, _, R, _, _, _, hd⟩ := adjAt_double_edge_decomp hv hw hvw
  obtain ⟨S, hS⟩ : ∃ S : StablePartition T 3, S.parts = ({v, w} : Set V) ::ₘ ∅ ::ₘ R :=
    hd.elim (fun h ↦ ⟨P, h.1⟩) (fun h ↦ ⟨Q, h.1⟩)
  have hSZ : S = treeBipartition hT :=
    eq_treeBipartition_of_empty_mem hT (hS ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hmem : ({v, w} : Set V) ∈ (treeBipartition hT).parts := by
    rw [← hSZ, hS]; exact Multiset.mem_cons_self _ _
  rw [treeBipartition_parts_eq hT] at hmem
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
  have hle_vw : ({v, w} : Set V).ncard ≤ 2 :=
    (Set.ncard_insert_le v {w}).trans (by rw [Set.ncard_singleton])
  have hle_XY := treeSmallerPart_card_le hT
  rcases hmem with h | h | h
  · have hc := congr_arg Set.ncard h
    rw [Set.ncard_coe_finset] at hc; omega
  · have hc := congr_arg Set.ncard h
    rw [Set.ncard_coe_finset] at hc; omega
  · exact Set.notMem_empty v (h ▸ Set.mem_insert v {w})

private theorem three_le_ncard_partOf_treeBipartition {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hX : 3 ≤ (treeSmallerPart hT).card) (z : V) :
    3 ≤ ((treeBipartition hT).partOf z).ncard := by
  classical
  rw [treeBipartition_partOf_eq hT z]
  have hle := treeSmallerPart_card_le hT
  split_ifs <;> rw [Set.ncard_coe_finset] <;> omega

private theorem mem_partOf_trans {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : StablePartition G k} {a b c : V} (hab : a ∈ P.partOf b) (hbc : b ∈ P.partOf c) :
    a ∈ P.partOf c :=
  P.mem_partOf_iff.mpr ((P.mem_partOf_iff.mp hab).trans (P.mem_partOf_iff.mp hbc))

private theorem mem_partOf_symm {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : StablePartition G k} {a b : V} (hab : a ∈ P.partOf b) : b ∈ P.partOf a :=
  P.mem_partOf_iff.mpr (P.mem_partOf_iff.mp hab).symm

private theorem not_mem_partOf_treeBipartition_of_adj {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    u ∉ (treeBipartition hT).partOf v := fun h ↦
  (treeBipartition hT).not_adj_of_mem_same_part ((treeBipartition hT).partOf_mem v) h
    ((treeBipartition hT).mem_partOf_self v) hadj

private theorem partOf_eq_of_notMem_treeBipartition {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {u x v : V}
    (hx : x ∉ (treeBipartition hT).partOf u) (hv : v ∉ (treeBipartition hT).partOf u) :
    (treeBipartition hT).partOf x = (treeBipartition hT).partOf v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [treeBipartition_partOf_eq hT u] at hx hv
  rw [treeBipartition_partOf_eq hT x, treeBipartition_partOf_eq hT v]
  have hcov : ∀ z : V, z ∈ treeSmallerPart hT ∨ z ∈ treeLargerPart hT := fun z ↦
    Finset.mem_union.mp ((treeSmallerPart_union_treeLargerPart hT).symm ▸ Finset.mem_univ z)
  by_cases huX : u ∈ treeSmallerPart hT <;> by_cases hxX : x ∈ treeSmallerPart hT <;>
    by_cases hvX : v ∈ treeSmallerPart hT
  · simp only [huX, ↓reduceIte, Finset.mem_coe] at hx
    exact (hx hxX).elim
  · simp only [huX, ↓reduceIte, Finset.mem_coe] at hx
    exact (hx hxX).elim
  · simp only [huX, ↓reduceIte, Finset.mem_coe] at hv
    exact (hv hvX).elim
  · simp only [hxX, hvX, ↓reduceIte]
  · simp only [hxX, hvX, ↓reduceIte]
  · simp only [huX, ↓reduceIte, Finset.mem_coe] at hv
    exact (hv ((hcov v).resolve_left hvX)).elim
  · simp only [huX, ↓reduceIte, Finset.mem_coe] at hx
    exact (hx ((hcov x).resolve_left hxX)).elim
  · simp only [huX, ↓reduceIte, Finset.mem_coe] at hx
    exact (hx ((hcov x).resolve_left hxX)).elim

private theorem adj_treeBipartitionNeighbor_pair_partition {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (huv : u ≠ v) (hnadj : ¬ T.Adj u v)
    (R : StablePartition T 3)
    (hR_parts : R.parts = ((treeSmallerPart hT : Set V) \ {u, v}) ::ₘ
      ((treeLargerPart hT : Set V) \ {u, v}) ::ₘ ({u, v} : Set V) ::ₘ 0) :
    (bellGraph T 3).Adj (treeBipartitionNeighbor hT u) R := by
  classical
  have hZu_sing : ({u} : Set V) ∈ (treeBipartitionNeighbor hT u).parts :=
    mem_parts_treeBipartitionNeighbor_singleton hT u
  have hv_nmem : v ∉ ({u} : Set V) := fun h ↦ huv.symm (Set.mem_singleton_iff.mp h)
  have hv_ind : T.IsIndepSet (insert v ({u} : Set V)) := fun a ha b hb hne hadj ↦ by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [hne rfl, hnadj hadj.symm, hnadj hadj, hne rfl]
  let M := (treeBipartitionNeighbor hT u).moveVertex v {u} hZu_sing hv_nmem hv_ind
  have hMR : M = R := by
    refine StablePartition.eq_of_forall_partOf_eq fun x ↦ ?_
    have hR_uv : R.partOf u = {u, v} :=
      R.partOf_eq_of_mem (hR_parts ▸ Multiset.mem_cons_of_mem
        (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))) (Set.mem_insert u {v})
    have hR_vu : R.partOf v = {u, v} :=
      R.partOf_eq_of_mem (hR_parts ▸ Multiset.mem_cons_of_mem
        (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
        (Set.mem_insert_of_mem u (Set.mem_singleton v))
    by_cases hxv : x = v
    · subst hxv
      have hm : M.partOf x = insert x ({u} : Set V) :=
        (treeBipartitionNeighbor hT u).partOf_moveVertex_self x {u} hZu_sing hv_nmem hv_ind
      rw [hm, hR_vu]; ext z; simp [or_comm]
    · by_cases hxu : x = u
      · subst hxu
        have hm : M.partOf x = insert v ({x} : Set V) :=
          (treeBipartitionNeighbor hT x).partOf_moveVertex_of_mem_target v {x} hZu_sing
            hv_nmem hv_ind (Set.mem_singleton x)
        rw [hm, hR_uv]; ext z; simp [or_comm]
      · have hx_nmem_uv : x ∉ ({u, v} : Set V) := fun h ↦ h.elim hxu hxv
        have hZx_sdiff : ((treeBipartition hT).partOf x) \ {u, v} = R.partOf x := by
          rw [treeBipartition_partOf_eq hT x]
          by_cases hxX : x ∈ treeSmallerPart hT
          · simp only [hxX, ↓reduceIte]
            exact (R.partOf_eq_of_mem (s := (treeSmallerPart hT : Set V) \ {u, v})
              (hR_parts ▸ Multiset.mem_cons_self _ _) ⟨hxX, hx_nmem_uv⟩).symm
          · simp only [hxX, ↓reduceIte]
            have hxY : x ∈ treeLargerPart hT :=
              (Finset.mem_union.mp ((treeSmallerPart_union_treeLargerPart hT).symm ▸
                Finset.mem_univ x)).resolve_left hxX
            exact (R.partOf_eq_of_mem (s := (treeLargerPart hT : Set V) \ {u, v})
              (hR_parts ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
              ⟨hxY, hx_nmem_uv⟩).symm
        rw [← hZx_sdiff]
        by_cases hxZu : x ∈ (treeBipartition hT).partOf u <;>
          by_cases hvZu : v ∈ (treeBipartition hT).partOf u
        · have hZux : (treeBipartitionNeighbor hT u).partOf x =
              (treeBipartition hT).partOf u \ {u} :=
            partOf_treeBipartitionNeighbor_of_mem hT hxZu hxu
          have hZuv : (treeBipartitionNeighbor hT u).partOf v =
              (treeBipartition hT).partOf u \ {u} :=
            partOf_treeBipartitionNeighbor_of_mem hT hvZu huv.symm
          have hxZv : x ∈ (treeBipartitionNeighbor hT u).partOf v := by
            rw [StablePartition.mem_partOf_iff, hZux, hZuv]
          rw [StablePartition.partOf_moveVertex_of_mem_partOf _ _ _ _ _ _ hxZv hxv, hZuv]
          have hZx : (treeBipartition hT).partOf x = (treeBipartition hT).partOf u :=
            (treeBipartition hT).mem_partOf_iff.mp hxZu
          rw [hZx]; ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff,
            Set.mem_singleton_iff, not_or]; tauto
        · have hZux : (treeBipartitionNeighbor hT u).partOf x =
              (treeBipartition hT).partOf u \ {u} :=
            partOf_treeBipartitionNeighbor_of_mem hT hxZu hxu
          have hZuv : (treeBipartitionNeighbor hT u).partOf v =
              (treeBipartition hT).partOf v :=
            partOf_treeBipartitionNeighbor_of_notMem hT hvZu
          have hxZv : x ∉ (treeBipartitionNeighbor hT u).partOf v := fun h ↦ by
            rw [hZuv] at h
            exact hvZu (mem_partOf_trans (mem_partOf_symm h) hxZu)
          rw [StablePartition.partOf_moveVertex_of_notMem _ _ _ _ _ _ hxZv
            (Set.mem_singleton_iff.not.mpr hxu), hZux]
          have hZx : (treeBipartition hT).partOf x = (treeBipartition hT).partOf u :=
            (treeBipartition hT).mem_partOf_iff.mp hxZu
          rw [hZx]; ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff,
            Set.mem_singleton_iff, not_or]
          exact ⟨fun ⟨hz, hzu⟩ ↦ ⟨hz, hzu, fun hzv ↦ hvZu (hzv ▸ hz)⟩,
            fun ⟨hz, hzu, _⟩ ↦ ⟨hz, hzu⟩⟩
        · have hZux : (treeBipartitionNeighbor hT u).partOf x =
              (treeBipartition hT).partOf x :=
            partOf_treeBipartitionNeighbor_of_notMem hT hxZu
          have hZuv : (treeBipartitionNeighbor hT u).partOf v =
              (treeBipartition hT).partOf u \ {u} :=
            partOf_treeBipartitionNeighbor_of_mem hT hvZu huv.symm
          have hxZv : x ∉ (treeBipartitionNeighbor hT u).partOf v := fun h ↦ by
            rw [hZuv] at h; exact hxZu h.1
          rw [StablePartition.partOf_moveVertex_of_notMem _ _ _ _ _ _ hxZv
            (Set.mem_singleton_iff.not.mpr hxu), hZux]
          ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          refine ⟨fun hz ↦ ⟨hz, fun hzu ↦ hxZu ?_, fun hzv ↦ ?_⟩, fun ⟨hz, _, _⟩ ↦ hz⟩
          · exact mem_partOf_symm (hzu ▸ hz)
          · exact hxZu (mem_partOf_trans (mem_partOf_symm (hzv ▸ hz)) hvZu)
        · have hZux : (treeBipartitionNeighbor hT u).partOf x =
              (treeBipartition hT).partOf x :=
            partOf_treeBipartitionNeighbor_of_notMem hT hxZu
          have hZuv : (treeBipartitionNeighbor hT u).partOf v =
              (treeBipartition hT).partOf v :=
            partOf_treeBipartitionNeighbor_of_notMem hT hvZu
          have hZ_xv : (treeBipartition hT).partOf x = (treeBipartition hT).partOf v :=
            partOf_eq_of_notMem_treeBipartition hT hxZu hvZu
          have hxZv : x ∈ (treeBipartitionNeighbor hT u).partOf v := by
            rw [StablePartition.mem_partOf_iff, hZux, hZuv, hZ_xv]
          rw [StablePartition.partOf_moveVertex_of_mem_partOf _ _ _ _ _ _ hxZv hxv, hZuv, ← hZ_xv]
          ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          refine ⟨fun ⟨hz, hzv⟩ ↦ ⟨hz, fun hzu ↦ hxZu ?_, hzv⟩,
            fun ⟨hz, _, hzv⟩ ↦ ⟨hz, hzv⟩⟩
          exact mem_partOf_symm (hzu ▸ hz)
  have hadj_M : AdjAt T 3 v (treeBipartitionNeighbor hT u) M := by
    rw [StablePartition.adjAt_moveVertex_iff]
    intro heq
    have hmem_u : u ∈ (treeBipartitionNeighbor hT u).partOf v \ {v} := by
      rw [heq]; exact Set.mem_singleton u
    have hsame := (treeBipartitionNeighbor hT u).mem_partOf_iff.mp hmem_u.1
    have hpu : (treeBipartitionNeighbor hT u).partOf u = {u} :=
      partOf_treeBipartitionNeighbor_self hT u
    have hv_in : v ∈ ({u} : Set V) := by
      rw [← hpu, hsame]; exact (treeBipartitionNeighbor hT u).mem_partOf_self v
    exact huv (Set.mem_singleton_iff.mp hv_in).symm
  exact bellGraph_adj.mpr ⟨v, hMR ▸ hadj_M⟩

/-- Lemma `lem:generic-tree-reconstruction`: for a generic tree `T` (`3 ≤ |X|`, hence `6 ≤ n`)
and distinct vertices `u ≠ v`, the neighbors `Z_u` and `Z_v` share a common neighbor in `B_3(T)`
distinct from `Z` if and only if `u` and `v` are nonadjacent in `T`. -/
theorem exists_common_neighbor_ne_treeBipartition_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hX : 3 ≤ (treeSmallerPart hT).card)
    {u v : V} (huv : u ≠ v) :
    (∃ R : StablePartition T 3, R ≠ treeBipartition hT ∧
        (bellGraph T 3).Adj (treeBipartitionNeighbor hT u) R ∧
        (bellGraph T 3).Adj (treeBipartitionNeighbor hT v) R) ↔
      ¬ T.Adj u v := by
  classical
  constructor
  · rintro ⟨R, hRZ, hRu, hRv⟩ hadj
    rw [bellGraph_adj] at hRu hRv
    obtain ⟨a, ha⟩ := hRu
    obtain ⟨b, hb⟩ := hRv
    have ha_ne_u : a ≠ u := by
      intro hau; subst hau
      have hZu : AdjAt T 3 a (treeBipartition hT) (treeBipartitionNeighbor hT a) :=
        (adjAt_treeBipartitionNeighbor_iff hT a).mpr fun h ↦ by
          have := three_le_ncard_partOf_treeBipartition hT hX a
          rw [h, Set.ncard_singleton] at this; omega
      have hZR : AdjAt T 3 a (treeBipartition hT) R :=
        hZu.trans_of_ne ha hRZ.symm
      exact ha.ne (subsingleton_adjAt_tree hT (treeBipartition hT) a hZu hZR)
    have hb_ne_v : b ≠ v := by
      intro hbv; subst hbv
      have hZv : AdjAt T 3 b (treeBipartition hT) (treeBipartitionNeighbor hT b) :=
        (adjAt_treeBipartitionNeighbor_iff hT b).mpr fun h ↦ by
          have := three_le_ncard_partOf_treeBipartition hT hX b
          rw [h, Set.ncard_singleton] at this; omega
      have hZR : AdjAt T 3 b (treeBipartition hT) R :=
        hZv.trans_of_ne hb hRZ.symm
      exact hb.ne (subsingleton_adjAt_tree hT (treeBipartition hT) b hZv hZR)
    have hdiff : ∀ x : V, x ≠ a → x ≠ b →
        (treeBipartitionNeighbor hT u).partOf x \ {a, b} =
          (treeBipartitionNeighbor hT v).partOf x \ {a, b} := fun x hxa hxb ↦ by
      have ha' := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq ha.eraseVertex_eq hxa
      have hb' := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq hb.eraseVertex_eq hxb
      have h1 : (treeBipartitionNeighbor hT u).partOf x \ {a, b} =
          (R.partOf x \ {a}) \ {b} := by
        rw [← ha']; ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or]; tauto
      have h2 : (treeBipartitionNeighbor hT v).partOf x \ {a, b} =
          (R.partOf x \ {b}) \ {a} := by
        rw [← hb']; ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or]; tauto
      rw [h1, h2]; ext z; simp only [Set.mem_sdiff, Set.mem_singleton_iff]; tauto
    have hsame_from_other : ∀ {u₀ v₀ a₀ b₀ : V},
        T.Adj u₀ v₀ → a₀ ≠ u₀ → b₀ ≠ v₀ →
        (∀ x : V, x ≠ a₀ → x ≠ b₀ →
          (treeBipartitionNeighbor hT u₀).partOf x \ {a₀, b₀} =
            (treeBipartitionNeighbor hT v₀).partOf x \ {a₀, b₀}) →
        b₀ = u₀ := by
      intro u₀ v₀ a₀ b₀ hadj₀ ha₀ hb₀ hd
      by_contra hbu
      have hxu := hd u₀ ha₀.symm (Ne.symm hbu)
      have hZu₀ : (treeBipartitionNeighbor hT u₀).partOf u₀ = {u₀} :=
        partOf_treeBipartitionNeighbor_self hT u₀
      have hZv₀ : (treeBipartitionNeighbor hT v₀).partOf u₀ = (treeBipartition hT).partOf u₀ :=
        partOf_treeBipartitionNeighbor_of_notMem hT (not_mem_partOf_treeBipartition_of_adj hT hadj₀)
      rw [hZu₀, hZv₀] at hxu
      have hsub : (treeBipartition hT).partOf u₀ ⊆ {u₀, a₀, b₀} := fun z hz ↦ by
        by_cases hza : z = a₀
        · exact Or.inr (Or.inl hza)
        · by_cases hzb : z = b₀
          · exact Or.inr (Or.inr hzb)
          · have hz' : z ∈ (treeBipartition hT).partOf u₀ \ {a₀, b₀} :=
              ⟨hz, fun h ↦ h.elim hza hzb⟩
            rw [← hxu] at hz'
            exact Or.inl (Set.mem_singleton_iff.mp hz'.1)
      have hcard_Zu := three_le_ncard_partOf_treeBipartition hT hX u₀
      have ha_in : a₀ ∈ (treeBipartition hT).partOf u₀ := by
        by_contra han
        have hsub' : (treeBipartition hT).partOf u₀ ⊆ {u₀, b₀} := fun z hz ↦ by
          rcases hsub hz with rfl | rfl | rfl
          exacts [Or.inl rfl, False.elim (han hz), Or.inr rfl]
        have hle := (Set.ncard_le_ncard hsub' ((Set.finite_singleton b₀).insert u₀)).trans
          ((Set.ncard_insert_le u₀ {b₀}).trans (by rw [Set.ncard_singleton]))
        omega
      have hb_in : b₀ ∈ (treeBipartition hT).partOf u₀ := by
        by_contra hbn
        have hsub' : (treeBipartition hT).partOf u₀ ⊆ {u₀, a₀} := fun z hz ↦ by
          rcases hsub hz with rfl | rfl | rfl
          exacts [Or.inl rfl, Or.inr rfl, False.elim (hbn hz)]
        have hle := (Set.ncard_le_ncard hsub' ((Set.finite_singleton a₀).insert u₀)).trans
          ((Set.ncard_insert_le u₀ {a₀}).trans (by rw [Set.ncard_singleton]))
        omega
      have ha_nv : a₀ ∉ (treeBipartition hT).partOf v₀ := fun hv ↦
        not_mem_partOf_treeBipartition_of_adj hT hadj₀
          (mem_partOf_trans (mem_partOf_symm ha_in) hv)
      have hb_nv : b₀ ∉ (treeBipartition hT).partOf v₀ := fun hv ↦
        not_mem_partOf_treeBipartition_of_adj hT hadj₀
          (mem_partOf_trans (mem_partOf_symm hb_in) hv)
      have hcard_Zv := three_le_ncard_partOf_treeBipartition hT hX v₀
      have hnon : ((treeBipartition hT).partOf v₀ \ {v₀}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hle :=
          (Set.ncard_le_ncard (Set.sdiff_eq_empty.mp hemp) (Set.finite_singleton v₀)).trans
            (by rw [Set.ncard_singleton])
        omega
      obtain ⟨y, hy, hyv⟩ := hnon
      have hy_a : y ≠ a₀ := fun h ↦ ha_nv (h ▸ hy)
      have hy_b : y ≠ b₀ := fun h ↦ hb_nv (h ▸ hy)
      have hy_eq := hd y hy_a hy_b
      have hZu_y : (treeBipartitionNeighbor hT u₀).partOf y = (treeBipartition hT).partOf v₀ := by
        have hy_nu : y ∉ (treeBipartition hT).partOf u₀ := fun hu ↦
          not_mem_partOf_treeBipartition_of_adj hT hadj₀
            (mem_partOf_trans (mem_partOf_symm hu) hy)
        rw [partOf_treeBipartitionNeighbor_of_notMem hT hy_nu,
          (treeBipartition hT).mem_partOf_iff.mp hy]
      have hZv_y : (treeBipartitionNeighbor hT v₀).partOf y =
          (treeBipartition hT).partOf v₀ \ {v₀} :=
        partOf_treeBipartitionNeighbor_of_mem hT hy hyv
      rw [hZu_y, hZv_y] at hy_eq
      have hv_lhs : v₀ ∈ (treeBipartition hT).partOf v₀ \ {a₀, b₀} :=
        ⟨(treeBipartition hT).mem_partOf_self v₀, fun h ↦
          h.elim (fun h ↦ ha_nv (h ▸ (treeBipartition hT).mem_partOf_self v₀))
            (fun h ↦ hb_nv (h ▸ (treeBipartition hT).mem_partOf_self v₀))⟩
      rw [hy_eq] at hv_lhs
      exact hv_lhs.1.2 rfl
    have hbu : b = u := hsame_from_other hadj ha_ne_u hb_ne_v hdiff
    have hav : a = v := hsame_from_other hadj.symm hb_ne_v ha_ne_u fun x hxb hxa ↦ by
      have h := (hdiff x hxa hxb).symm
      simpa [Set.pair_comm] using h
    subst hbu hav
    have hRu_sub : R.partOf b \ {a} = {b} := by
      have h1 := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq ha.eraseVertex_eq.symm
        huv
      rw [h1, partOf_treeBipartitionNeighbor_self hT b,
        sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr huv.symm)]
    have hRa_nmem : a ∉ R.partOf b := fun hm ↦
      R.not_adj_of_mem_same_part (R.partOf_mem b) hm (R.mem_partOf_self b) hadj.symm
    have hRu_eq : R.partOf b = {b} := by
      rw [← sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hRa_nmem), hRu_sub]
    have hempty_R : (∅ : Set V) ∈ R.eraseVertex b := by
      rw [StablePartition.eraseVertex_def, Multiset.mem_map]
      exact ⟨R.partOf b, R.partOf_mem b, by rw [hRu_eq, sdiff_self]; rfl⟩
    rw [← hb.eraseVertex_eq] at hempty_R
    exact not_empty_mem_eraseVertex_treeBipartitionNeighbor hT hX huv.symm hempty_R
  · intro hnadj
    let X : Set V := (treeSmallerPart hT : Set V)
    let Y : Set V := (treeLargerPart hT : Set V)
    have hXY : Disjoint X Y := Finset.disjoint_coe.mpr (disjoint_treeSmallerPart_treeLargerPart hT)
    let R := stablePartitionOfThreeSets (X \ {u, v}) (Y \ {u, v}) {u, v}
      (Disjoint.mono Set.sdiff_subset Set.sdiff_subset hXY)
      disjoint_sdiff_self_left disjoint_sdiff_self_left
      (fun x ↦ by
        by_cases hxu : x = u
        · exact Or.inr (Or.inr (Set.mem_insert_iff.mpr (Or.inl hxu)))
        · by_cases hxv : x = v
          · exact Or.inr (Or.inr (Set.mem_insert_iff.mpr (Or.inr hxv)))
          · have hcov := Finset.mem_union.mp
              ((treeSmallerPart_union_treeLargerPart hT).symm ▸ Finset.mem_univ x)
            have hnot : x ∉ ({u, v} : Set V) := fun h ↦ h.elim hxu hxv
            exact hcov.elim (fun h ↦ Or.inl ⟨h, hnot⟩) (fun h ↦ Or.inr (Or.inl ⟨h, hnot⟩)))
      (Set.Pairwise.mono Set.sdiff_subset fun a ha b hb _ hadj ↦
        (isBipartiteWith_treeParts hT).mem_of_adj hadj |>.elim
          (fun ⟨_, h⟩ ↦ Set.disjoint_left.mp hXY hb h)
          (fun ⟨h, _⟩ ↦ Set.disjoint_left.mp hXY ha h))
      (Set.Pairwise.mono Set.sdiff_subset fun a ha b hb _ hadj ↦
        (isBipartiteWith_treeParts hT).mem_of_adj hadj |>.elim
          (fun ⟨h, _⟩ ↦ Set.disjoint_left.mp hXY h ha)
          (fun ⟨_, h⟩ ↦ Set.disjoint_left.mp hXY h hb))
      (fun a ha b hb hne hadj ↦ by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        exacts [hne rfl, hnadj hadj, hnadj hadj.symm, hne rfl])
    have hR_parts : R.parts = (X \ {u, v}) ::ₘ (Y \ {u, v}) ::ₘ ({u, v} : Set V) ::ₘ 0 :=
      parts_stablePartitionOfThreeSets _ _ _ _ _ _ _ _ _ _
    have hRZ : R ≠ treeBipartition hT := by
      intro h
      have hemp : (∅ : Set V) ∈ R.parts := h ▸ empty_mem_treeBipartition hT
      simp only [hR_parts, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hemp
      have hle_XY := treeSmallerPart_card_le hT
      have hsub_ne : ∀ (A : Finset V), 3 ≤ A.card → ((A : Set V) \ {u, v}).Nonempty := by
        intro A hA
        have hc : (A \ {u, v} : Finset V).card ≥ 1 := by
          have hs := Finset.card_sdiff_add_card_inter A {u, v}
          have hi : (A ∩ {u, v}).card ≤ ({u, v} : Finset V).card :=
            Finset.card_le_card Finset.inter_subset_right
          have hp : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
          omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hc
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx
        exact ⟨x, hx.1, fun h ↦ hx.2 (by simpa using h)⟩
      rcases hemp with hX0 | hY0 | huv0
      · obtain ⟨x, hx⟩ := hsub_ne (treeSmallerPart hT) hX
        exact Set.notMem_empty x (hX0 ▸ hx)
      · obtain ⟨x, hx⟩ := hsub_ne (treeLargerPart hT) (hX.trans hle_XY)
        exact Set.notMem_empty x (hY0 ▸ hx)
      · exact Set.notMem_empty u (huv0 ▸ Set.mem_insert u {v})
    have hRu : (bellGraph T 3).Adj (treeBipartitionNeighbor hT u) R :=
      adj_treeBipartitionNeighbor_pair_partition hT huv hnadj R hR_parts
    have hRv : (bellGraph T 3).Adj (treeBipartitionNeighbor hT v) R := by
      have hR_parts' : R.parts = ((treeSmallerPart hT : Set V) \ {v, u}) ::ₘ
          ((treeLargerPart hT : Set V) \ {v, u}) ::ₘ ({v, u} : Set V) ::ₘ 0 := by
        rw [hR_parts, Set.pair_comm u v]
      exact adj_treeBipartitionNeighbor_pair_partition hT huv.symm (mt Adj.symm hnadj) R hR_parts'
    exact ⟨R, hRZ, hRu, hRv⟩

/-- Generic tree reconstruction corollary (`bell-graph.tex:1621-1623`): if `T₁` is a generic tree
(`3 ≤ |X₁|`) and `bellGraph T₁ 3 ≃g bellGraph T₂ 3`, then `T₁ ≃g T₂`. -/
theorem tree_iso_of_three_le_card_treeSmallerPart {V₁ V₂ : Type*} [Fintype V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hX₁ : 3 ≤ (treeSmallerPart hT₁).card) (e : bellGraph T₁ 3 ≃g bellGraph T₂ 3) :
    Nonempty (T₁ ≃g T₂) := by
  classical
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  have hsum₁ := card_treeSmallerPart_add_treeLargerPart hT₁
  have hle₁ := treeSmallerPart_card_le hT₁
  have hn₁ : 6 ≤ Fintype.card V₁ := by omega
  have hcard_eq := card_eq_of_bellGraph_tree_iso hT₁ hT₂ (by omega) e
  have hn₂ : 6 ≤ Fintype.card V₂ := hcard_eq ▸ hn₁
  have hX₂ : 3 ≤ (treeSmallerPart hT₂).card :=
    (three_le_card_treeSmallerPart_iff_of_bellGraph_iso hT₁ hT₂ hn₁ e).mp hX₁
  let _ : ∀ P, Fintype ((bellGraph T₁ 3).neighborSet P) := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ Q, Fintype ((bellGraph T₂ 3).neighborSet Q) := fun _ ↦ Fintype.ofFinite _
  have heZ : e (treeBipartition hT₁) = treeBipartition hT₂ := by
    by_contra hne
    have hdeg1 := degree_treeBipartition_eq_of_three_le hT₁ hX₁
    have hdeg2 : (bellGraph T₂ 3).degree (e (treeBipartition hT₁)) = Fintype.card V₁ := by
      rw [e.degree_eq, hdeg1]
    have hle := degree_bellGraph_tree_le_sub_one_of_empty_notMem hT₂
      (fun hm ↦ hne (eq_treeBipartition_of_empty_mem hT₂ hm))
    omega
  have heZ_symm : e.symm (treeBipartition hT₂) = treeBipartition hT₁ := by
    rw [← heZ, e.symm_apply_apply]
  have hZ₁_adj : ∀ u : V₁, (bellGraph T₁ 3).Adj (treeBipartition hT₁)
      (treeBipartitionNeighbor hT₁ u) := fun u ↦
    bellGraph_adj.mpr ⟨u, (adjAt_treeBipartitionNeighbor_iff hT₁ u).mpr fun h ↦ by
      have := three_le_ncard_partOf_treeBipartition hT₁ hX₁ u
      rw [h, Set.ncard_singleton] at this; omega⟩
  have hZ₂_adj : ∀ v : V₂, (bellGraph T₂ 3).Adj (treeBipartition hT₂)
      (treeBipartitionNeighbor hT₂ v) := fun v ↦
    bellGraph_adj.mpr ⟨v, (adjAt_treeBipartitionNeighbor_iff hT₂ v).mpr fun h ↦ by
      have := three_le_ncard_partOf_treeBipartition hT₂ hX₂ v
      rw [h, Set.ncard_singleton] at this; omega⟩
  have hfwd : ∀ u : V₁, ∃ v : V₂,
      treeBipartitionNeighbor hT₂ v = e (treeBipartitionNeighbor hT₁ u) := fun u ↦ by
    have hadj : e (treeBipartitionNeighbor hT₁ u) ∈
        (bellGraph T₂ 3).neighborSet (treeBipartition hT₂) := by
      rw [mem_neighborSet, ← heZ, e.map_adj_iff]
      exact hZ₁_adj u
    rw [neighborSet_treeBipartition_eq hT₂ (by omega)] at hadj
    obtain ⟨v, _, hv⟩ := hadj
    exact ⟨v, hv⟩
  have hbwd : ∀ v : V₂, ∃ u : V₁,
      treeBipartitionNeighbor hT₁ u = e.symm (treeBipartitionNeighbor hT₂ v) := fun v ↦ by
    have hadj : e.symm (treeBipartitionNeighbor hT₂ v) ∈
        (bellGraph T₁ 3).neighborSet (treeBipartition hT₁) := by
      rw [mem_neighborSet, ← heZ_symm, e.symm.map_adj_iff]
      exact hZ₂_adj v
    rw [neighborSet_treeBipartition_eq hT₁ (by omega)] at hadj
    obtain ⟨u, _, hu⟩ := hadj
    exact ⟨u, hu⟩
  have hinj₁ : Function.Injective (treeBipartitionNeighbor hT₁) := fun u₁ u₂ h ↦ by
    rcases (treeBipartitionNeighbor_eq_iff hT₁ (hX₁.trans (treeSmallerPart_card_le hT₁))).mp h
      with rfl | ⟨_, _, h2⟩
    · rfl
    · omega
  have hinj₂ : Function.Injective (treeBipartitionNeighbor hT₂) := fun v₁ v₂ h ↦ by
    rcases (treeBipartitionNeighbor_eq_iff hT₂ (hX₂.trans (treeSmallerPart_card_le hT₂))).mp h
      with rfl | ⟨_, _, h2⟩
    · rfl
    · omega
  let toFun : V₁ → V₂ := fun u ↦ (hfwd u).choose
  let invFun : V₂ → V₁ := fun v ↦ (hbwd v).choose
  let φ : V₁ ≃ V₂ :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun u ↦ hinj₁ <| by
        have h1 := (hbwd (toFun u)).choose_spec
        have h2 := (hfwd u).choose_spec
        change treeBipartitionNeighbor hT₁ (invFun (toFun u)) = _
        rw [h1, h2, e.symm_apply_apply]
      right_inv := fun v ↦ hinj₂ <| by
        have h1 := (hfwd (invFun v)).choose_spec
        have h2 := (hbwd v).choose_spec
        change treeBipartitionNeighbor hT₂ (toFun (invFun v)) = _
        rw [h1, h2, e.apply_symm_apply] }
  have hφ_spec : ∀ u : V₁, treeBipartitionNeighbor hT₂ (φ u) = e (treeBipartitionNeighbor hT₁ u) :=
    fun u ↦ (hfwd u).choose_spec
  refine ⟨{ toEquiv := φ, map_rel_iff' {u v} := ?_ }⟩
  by_cases huv : u = v
  · subst huv; simp
  · have hφne : φ u ≠ φ v := fun h ↦ huv (φ.injective h)
    have h_iff : ¬ T₂.Adj (φ u) (φ v) ↔ ¬ T₁.Adj u v := by
      rw [← exists_common_neighbor_ne_treeBipartition_iff hT₂ hX₂ hφne,
        ← exists_common_neighbor_ne_treeBipartition_iff hT₁ hX₁ huv]
      constructor
      · rintro ⟨R₂, hR₂Z, hR₂u, hR₂v⟩
        refine ⟨e.symm R₂, fun h ↦ hR₂Z (by rw [← heZ, ← h, e.apply_symm_apply]), ?_, ?_⟩
        · have hu' : (bellGraph T₂ 3).Adj (e (treeBipartitionNeighbor hT₁ u)) R₂ := by
            rw [← hφ_spec u]; exact hR₂u
          rw [← e.symm.map_adj_iff] at hu'
          simpa using hu'
        · have hv' : (bellGraph T₂ 3).Adj (e (treeBipartitionNeighbor hT₁ v)) R₂ := by
            rw [← hφ_spec v]; exact hR₂v
          rw [← e.symm.map_adj_iff] at hv'
          simpa using hv'
      · rintro ⟨R₁, hR₁Z, hR₁u, hR₁v⟩
        refine ⟨e R₁, fun h ↦ hR₁Z (e.injective (h.trans heZ.symm)), ?_, ?_⟩
        · rw [hφ_spec u, e.map_adj_iff]; exact hR₁u
        · rw [hφ_spec v, e.map_adj_iff]; exact hR₁v
    exact not_iff_not.mp h_iff

/-- Generic tree reconstruction corollary (`iff` form, `bell-graph.tex:1621-1623`). -/
theorem bellGraph_tree_iso_iff_of_three_le_card_treeSmallerPart
    {V₁ V₂ : Type*} [Fintype V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hX₁ : 3 ≤ (treeSmallerPart hT₁).card) :
    Nonempty (bellGraph T₁ 3 ≃g bellGraph T₂ 3) ↔ Nonempty (T₁ ≃g T₂) :=
  ⟨fun ⟨e⟩ ↦ tree_iso_of_three_le_card_treeSmallerPart hT₁ hT₂ hX₁ e,
    fun ⟨e⟩ ↦ ⟨bellGraphCongr e 3⟩⟩

/-! ### Small-Order Counterexample (`K₁` vs `K₂`) and Trees of Order `≤ 5` -/

private theorem isTree_bot_fin_one : (⊥ : SimpleGraph (Fin 1)).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun x y ↦ Subsingleton.elim x y ▸ Reachable.refl x⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    edgeFinset_bot, Finset.card_empty]
  simp

private theorem isTree_completeGraph_fin_two : (completeGraph (Fin 2)).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun x y ↦ if h : x = y then h ▸ Reachable.refl x else Adj.reachable h⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
  have he1 : (completeGraph (Fin 2)).edgeFinset.card = 1 := by
    simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin 2)
  rw [he1]
  simp

private def isoOfSubsingleton {V₁ V₂ : Type*} [Subsingleton V₁] [Subsingleton V₂]
    (v₁ : V₁) (v₂ : V₂) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : G₁ ≃g G₂ where
  toFun _ := v₂
  invFun _ := v₁
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_rel_iff' {a b} := by rw [Subsingleton.elim a b]; simp

/-- Boundary witness for `thm:tree-reconstruction`: both `K₁` (`⊥ : SimpleGraph (Fin 1)`) and
`K₂` (`completeGraph (Fin 2)`) are finite trees with `1`-vertex Bell `3`-coloring graphs
`B_3(K₁) ≃g K₁ ≃g B_3(K₂)`, whereas `K₁ ≄g K₂`. -/
theorem exists_bellGraph_tree_iso_not_iso_one_two :
    (⊥ : SimpleGraph (Fin 1)).IsTree ∧
    (completeGraph (Fin 2)).IsTree ∧
    Nonempty (bellGraph (⊥ : SimpleGraph (Fin 1)) 3 ≃g bellGraph (completeGraph (Fin 2)) 3) ∧
    IsEmpty ((⊥ : SimpleGraph (Fin 1)) ≃g completeGraph (Fin 2)) := by
  have hT₁ := isTree_bot_fin_one
  have hT₂ := isTree_completeGraph_fin_two
  have hc₁ : Nat.card (StablePartition (⊥ : SimpleGraph (Fin 1)) 3) = 1 :=
    natCard_stablePartition_tree_of_card_eq_one hT₁ (Fintype.card_fin 1)
  have hc₂ : Nat.card (StablePartition (completeGraph (Fin 2)) 3) = 1 := by
    simpa using natCard_stablePartition_tree hT₂ (by simp)
  let _ : Fintype (StablePartition (⊥ : SimpleGraph (Fin 1)) 3) := Fintype.ofFinite _
  let _ : Fintype (StablePartition (completeGraph (Fin 2)) 3) := Fintype.ofFinite _
  have hsub₁ : Subsingleton (StablePartition (⊥ : SimpleGraph (Fin 1)) 3) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, hc₁])
  have hsub₂ : Subsingleton (StablePartition (completeGraph (Fin 2)) 3) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, hc₂])
  refine ⟨hT₁, hT₂, ⟨isoOfSubsingleton (treeBipartition hT₁) (treeBipartition hT₂) _ _⟩,
    ⟨fun e ↦ ?_⟩⟩
  have h := Fintype.card_congr e.toEquiv
  simp at h

private theorem adj_iff_ne_of_isTree_card_two {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : Fintype.card V = 2) (x y : V) : T.Adj x y ↔ x ≠ y := by
  refine ⟨Adj.ne, fun hne ↦ ?_⟩
  obtain ⟨p, _⟩ := hT.connected.exists_isPath x y
  have hadj := p.adj_snd (Walk.not_nil_of_ne hne)
  have hsy : p.snd = y := by
    by_contra hny
    let f : Fin 3 → V := ![x, y, p.snd]
    have hinj : Function.Injective f := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [f] at hij
      all_goals first | rfl | exact absurd hij hne | exact absurd hij.symm hne |
        exact absurd hij hadj.ne | exact absurd hij.symm hadj.ne |
        exact absurd hij hny | exact absurd hij.symm hny
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin, hcard] at hle
    omega
  exact hsy ▸ hadj

private def doubleBroomOneZeroIsoPathFour : doubleBroomGraph 1 0 ≃g pathGraph 4 where
  toFun
    | .inl 0 => 1
    | .inl 1 => 2
    | .inl 2 => 3
    | .inr (.inl 0) => 0
    | .inr (.inr j) => Fin.elim0 j
  invFun
    | 0 => .inr (.inl 0)
    | 1 => .inl 0
    | 2 => .inl 1
    | 3 => .inl 2
  left_inv := by
    rintro (k | i | j)
    · fin_cases k <;> rfl
    · fin_cases i; rfl
    · exact Fin.elim0 j
  right_inv := by intro i; fin_cases i <;> rfl
  map_rel_iff' {x y} := by
    rcases x with k₁ | i₁ | j₁ <;> rcases y with k₂ | i₂ | j₂
    · fin_cases k₁ <;> fin_cases k₂ <;> simp [pathGraph_adj]
    · fin_cases k₁ <;> fin_cases i₂ <;> simp [pathGraph_adj]
    · exact Fin.elim0 j₂
    · fin_cases i₁; fin_cases k₂ <;> simp [pathGraph_adj]
    · fin_cases i₁; fin_cases i₂; simp
    · exact Fin.elim0 j₂
    · exact Fin.elim0 j₁
    · exact Fin.elim0 j₁
    · exact Fin.elim0 j₁

private theorem card_edgeFinset_bellGraph_of_card_four_star {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : Fintype.card V = 4)
    (hX : (treeSmallerPart hT).card = 1)
    [Fintype (bellGraph T 3).edgeSet] :
    (bellGraph T 3).edgeFinset.card = 6 := by
  classical
  obtain ⟨c, rfl⟩ := exists_eq_starGraph_of_card_treeSmallerPart_eq_one hT (by omega) hX
  obtain ⟨e0⟩ := starGraph_iso_of_card_eq (by simpa using hcard) c (0 : Fin 4)
  let _ : Fintype (bellGraph (starGraph (0 : Fin 4)) 3).edgeSet := Fintype.ofFinite _
  let e : bellGraph (starGraph c) 3 ≃g completeGraph (Fin 4) :=
    (bellGraphCongr e0 3).trans bellGraphClawThreeIso
  rw [e.card_edgeFinset_eq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  decide

private theorem card_edgeFinset_bellGraph_of_card_four_broom {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : Fintype.card V = 4)
    (hX : (treeSmallerPart hT).card = 2)
    [Fintype (bellGraph T 3).edgeSet] :
    (bellGraph T 3).edgeFinset.card = 4 := by
  classical
  obtain ⟨a, b, hba, hab, ⟨e0⟩⟩ :=
    exists_doubleBroomGraph_iso_of_card_treeSmallerPart_eq_two hT hX
  have ha1 : a = 1 := by omega
  have hb0 : b = 0 := by omega
  subst ha1 hb0
  let _ : Fintype (bellGraph (pathGraph 4) 3).edgeSet := Fintype.ofFinite _
  let e : bellGraph T 3 ≃g cycleGraph 4 :=
    (bellGraphCongr (e0.trans doubleBroomOneZeroIsoPathFour) 3).trans bellGraphPathFourIso
  rw [e.card_edgeFinset_eq]
  decide

private theorem card_edgeFinset_bellGraph_of_card_five_star {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : Fintype.card V = 5)
    (hX : (treeSmallerPart hT).card = 1)
    [Fintype (bellGraph T 3).edgeSet] :
    (bellGraph T 3).edgeFinset.card = 16 := by
  classical
  obtain ⟨c, rfl⟩ := exists_eq_starGraph_of_card_treeSmallerPart_eq_one hT (by omega) hX
  obtain ⟨e0⟩ := starGraph_iso_of_card_eq (by simpa using hcard) c (0 : Fin 5)
  let e : bellGraph (starGraph c) 3 ≃g foldedCubeGraph 4 :=
    (bellGraphCongr e0 3).trans (bellGraphStarIsoFoldedCube (0 : Fin 5) (by simp))
  rw [e.card_edgeFinset_eq, card_edgeFinset_foldedCubeGraph (by omega)]
  norm_num

/-- Reconstruction for equal-order trees of order `n ≤ 5`. -/
theorem tree_iso_of_card_eq_le_five {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hcard : Fintype.card V₁ = Fintype.card V₂) (hle : Fintype.card V₁ ≤ 5)
    (e : bellGraph T₁ 3 ≃g bellGraph T₂ 3) : Nonempty (T₁ ≃g T₂) := by
  classical
  have hcard₀ : Fintype.card V₁ = Fintype.card V₂ := hcard
  have hpos : 1 ≤ Fintype.card V₁ := Fintype.card_pos_iff.mpr hT₁.connected.nonempty
  interval_cases hn : Fintype.card V₁
  · have : Subsingleton V₁ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have : Subsingleton V₂ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨isoOfSubsingleton hT₁.connected.nonempty.some hT₂.connected.nonempty.some T₁ T₂⟩
  · obtain ⟨f⟩ := Fintype.card_eq.mp (by omega : Fintype.card V₁ = Fintype.card V₂)
    refine ⟨{ toEquiv := f, map_rel_iff' := ?_ }⟩
    intro x y
    rw [adj_iff_ne_of_isTree_card_two hT₂ (by omega),
      adj_iff_ne_of_isTree_card_two hT₁ (by omega), f.injective.ne_iff]
  · have hsum₁ := card_treeSmallerPart_add_treeLargerPart hT₁
    have hsum₂ := card_treeSmallerPart_add_treeLargerPart hT₂
    have hle₁ := treeSmallerPart_card_le hT₁; have hle₂ := treeSmallerPart_card_le hT₂
    have hp₁ := Finset.card_pos.mpr (treeSmallerPart_nonempty hT₁ (by omega))
    have hp₂ := Finset.card_pos.mpr (treeSmallerPart_nonempty hT₂ (by omega))
    obtain ⟨c₁, rfl⟩ := exists_eq_starGraph_of_card_treeSmallerPart_eq_one hT₁ (by omega) (by omega)
    obtain ⟨c₂, rfl⟩ := exists_eq_starGraph_of_card_treeSmallerPart_eq_one hT₂ (by omega) (by omega)
    exact starGraph_iso_of_card_eq (by omega) c₁ c₂
  · have hsum₁ := card_treeSmallerPart_add_treeLargerPart hT₁
    have hsum₂ := card_treeSmallerPart_add_treeLargerPart hT₂
    have hle₁ := treeSmallerPart_card_le hT₁; have hle₂ := treeSmallerPart_card_le hT₂
    have hp₁ := Finset.card_pos.mpr (treeSmallerPart_nonempty hT₁ (by omega))
    have hp₂ := Finset.card_pos.mpr (treeSmallerPart_nonempty hT₂ (by omega))
    have h12₁ : (treeSmallerPart hT₁).card = 1 ∨ (treeSmallerPart hT₁).card = 2 := by omega
    have h12₂ : (treeSmallerPart hT₂).card = 1 ∨ (treeSmallerPart hT₂).card = 2 := by omega
    let _ : Fintype (bellGraph T₁ 3).edgeSet := Fintype.ofFinite _
    let _ : Fintype (bellGraph T₂ 3).edgeSet := Fintype.ofFinite _
    have hedge := e.card_edgeFinset_eq
    rcases h12₁ with hX₁ | hX₁ <;> rcases h12₂ with hX₂ | hX₂
    · obtain ⟨c₁, rfl⟩ := exists_eq_starGraph_of_card_treeSmallerPart_eq_one hT₁ (by omega) hX₁
      obtain ⟨c₂, rfl⟩ := exists_eq_starGraph_of_card_treeSmallerPart_eq_one hT₂ (by omega) hX₂
      exact starGraph_iso_of_card_eq (by omega) c₁ c₂
    · rw [card_edgeFinset_bellGraph_of_card_four_star hT₁ hn hX₁,
        card_edgeFinset_bellGraph_of_card_four_broom hT₂ (by omega) hX₂] at hedge
      omega
    · rw [card_edgeFinset_bellGraph_of_card_four_broom hT₁ hn hX₁,
        card_edgeFinset_bellGraph_of_card_four_star hT₂ (by omega) hX₂] at hedge
      omega
    · obtain ⟨a₁, b₁, hba₁, hab₁, ⟨e₁⟩⟩ :=
        exists_doubleBroomGraph_iso_of_card_treeSmallerPart_eq_two hT₁ hX₁
      obtain ⟨a₂, b₂, hba₂, hab₂, ⟨e₂⟩⟩ :=
        exists_doubleBroomGraph_iso_of_card_treeSmallerPart_eq_two hT₂ hX₂
      have : a₁ = 1 := by omega
      have : b₁ = 0 := by omega
      have : a₂ = 1 := by omega
      have : b₂ = 0 := by omega
      subst a₁ b₁ a₂ b₂
      exact ⟨e₁.trans e₂.symm⟩
  · have hsum₁ := card_treeSmallerPart_add_treeLargerPart hT₁
    have hsum₂ := card_treeSmallerPart_add_treeLargerPart hT₂
    have hle₁ := treeSmallerPart_card_le hT₁; have hle₂ := treeSmallerPart_card_le hT₂
    have hp₁ := Finset.card_pos.mpr (treeSmallerPart_nonempty hT₁ (by omega))
    have hp₂ := Finset.card_pos.mpr (treeSmallerPart_nonempty hT₂ (by omega))
    have h12₁ : (treeSmallerPart hT₁).card = 1 ∨ (treeSmallerPart hT₁).card = 2 := by omega
    have h12₂ : (treeSmallerPart hT₂).card = 1 ∨ (treeSmallerPart hT₂).card = 2 := by omega
    let _ : Fintype (bellGraph T₁ 3).edgeSet := Fintype.ofFinite _
    let _ : Fintype (bellGraph T₂ 3).edgeSet := Fintype.ofFinite _
    rcases h12₁ with hX₁ | hX₁ <;> rcases h12₂ with hX₂ | hX₂
    · obtain ⟨c₁, rfl⟩ := exists_eq_starGraph_of_card_treeSmallerPart_eq_one hT₁ (by omega) hX₁
      obtain ⟨c₂, rfl⟩ := exists_eq_starGraph_of_card_treeSmallerPart_eq_one hT₂ (by omega) hX₂
      exact starGraph_iso_of_card_eq (by omega) c₁ c₂
    · obtain ⟨a₂, b₂, hba₂, hab₂, ⟨e₂⟩⟩ :=
        exists_doubleBroomGraph_iso_of_card_treeSmallerPart_eq_two hT₂ hX₂
      let _ : Fintype (bellGraph (doubleBroomGraph a₂ b₂) 3).edgeSet := Fintype.ofFinite _
      let eb₂ : bellGraph T₁ 3 ≃g bellGraph (doubleBroomGraph a₂ b₂) 3 :=
        e.trans (bellGraphCongr e₂ 3)
      have he₂ := eb₂.card_edgeFinset_eq
      rw [card_edgeFinset_bellGraph_of_card_five_star hT₁ hn hX₁,
        card_edgeFinset_bellGraph_doubleBroom a₂ b₂ (by omega)] at he₂
      have ha_le : a₂ = 2 ∧ b₂ = 0 ∨ a₂ = 1 ∧ b₂ = 1 := by omega
      rcases ha_le with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at he₂
    · obtain ⟨a₁, b₁, hba₁, hab₁, ⟨e₁⟩⟩ :=
        exists_doubleBroomGraph_iso_of_card_treeSmallerPart_eq_two hT₁ hX₁
      let _ : Fintype (bellGraph (doubleBroomGraph a₁ b₁) 3).edgeSet := Fintype.ofFinite _
      let eb₁ : bellGraph (doubleBroomGraph a₁ b₁) 3 ≃g bellGraph T₂ 3 :=
        (bellGraphCongr e₁.symm 3).trans e
      have he₁ := eb₁.card_edgeFinset_eq
      rw [card_edgeFinset_bellGraph_doubleBroom a₁ b₁ (by omega),
        card_edgeFinset_bellGraph_of_card_five_star hT₂ (by omega) hX₂] at he₁
      have ha_le : a₁ = 2 ∧ b₁ = 0 ∨ a₁ = 1 ∧ b₁ = 1 := by omega
      rcases ha_le with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at he₁
    · obtain ⟨a₁, b₁, _, hab₁, ⟨e₁⟩⟩ :=
        exists_doubleBroomGraph_iso_of_card_treeSmallerPart_eq_two hT₁ hX₁
      obtain ⟨a₂, b₂, _, hab₂, ⟨e₂⟩⟩ :=
        exists_doubleBroomGraph_iso_of_card_treeSmallerPart_eq_two hT₂ hX₂
      let eb := (bellGraphCongr e₁.symm 3).trans (e.trans (bellGraphCongr e₂ 3))
      obtain ⟨emid⟩ := doubleBroomGraph_iso_of_bellGraph_iso (by omega) (by omega) eb
      exact ⟨(e₁.trans emid).trans e₂.symm⟩

/-! ### Full Tree Reconstruction Theorem (`thm:tree-reconstruction`) -/

/-- Tree reconstruction for all finite trees of equal order (`n ≥ 1`): if
`bellGraph T₁ 3 ≃g bellGraph T₂ 3`, then `T₁ ≃g T₂`. -/
theorem tree_iso_of_bellGraph_iso_of_card_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hcard : Fintype.card V₁ = Fintype.card V₂)
    (e : bellGraph T₁ 3 ≃g bellGraph T₂ 3) : Nonempty (T₁ ≃g T₂) := by
  by_cases hn : Fintype.card V₁ ≤ 5
  · exact tree_iso_of_card_eq_le_five hT₁ hT₂ hcard hn e
  · have hn6 : 6 ≤ Fintype.card V₁ := by omega
    have hpos₁ : 1 ≤ (treeSmallerPart hT₁).card :=
      Finset.card_pos.mpr (treeSmallerPart_nonempty hT₁ (by omega))
    rcases (by omega : (treeSmallerPart hT₁).card = 1 ∨ (treeSmallerPart hT₁).card = 2 ∨
        3 ≤ (treeSmallerPart hT₁).card) with hX₁ | hX₁ | hX₁
    · have hX₂ := (card_treeSmallerPart_eq_one_iff_of_bellGraph_iso hT₁ hT₂ hn6 e).mp hX₁
      obtain ⟨c₁, rfl⟩ := exists_eq_starGraph_of_card_treeSmallerPart_eq_one hT₁ (by omega) hX₁
      obtain ⟨c₂, rfl⟩ := exists_eq_starGraph_of_card_treeSmallerPart_eq_one hT₂ (by omega) hX₂
      exact starGraph_iso_of_card_eq hcard c₁ c₂
    · have hX₂ := (card_treeSmallerPart_eq_two_iff_of_bellGraph_iso hT₁ hT₂ hn6 e).mp hX₁
      obtain ⟨a₁, b₁, _, hab₁, ⟨e₁⟩⟩ :=
        exists_doubleBroomGraph_iso_of_card_treeSmallerPart_eq_two hT₁ hX₁
      obtain ⟨a₂, b₂, _, hab₂, ⟨e₂⟩⟩ :=
        exists_doubleBroomGraph_iso_of_card_treeSmallerPart_eq_two hT₂ hX₂
      let eb := (bellGraphCongr e₁.symm 3).trans (e.trans (bellGraphCongr e₂ 3))
      obtain ⟨emid⟩ := doubleBroomGraph_iso_of_bellGraph_iso (by omega) (by omega) eb
      exact ⟨(e₁.trans emid).trans e₂.symm⟩
    · exact tree_iso_of_three_le_card_treeSmallerPart hT₁ hT₂ hX₁ e

/-- Theorem `thm:tree-reconstruction` (equal-order form): for finite trees `T₁` and `T₂` of the
same order, `B_3(T₁) ≃g B_3(T₂)` if and only if `T₁ ≃g T₂`. -/
theorem bellGraph_tree_iso_iff_of_card_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hcard : Fintype.card V₁ = Fintype.card V₂) :
    Nonempty (bellGraph T₁ 3 ≃g bellGraph T₂ 3) ↔ Nonempty (T₁ ≃g T₂) :=
  ⟨fun ⟨e⟩ ↦ tree_iso_of_bellGraph_iso_of_card_eq hT₁ hT₂ hcard e,
    fun ⟨e⟩ ↦ ⟨bellGraphCongr e 3⟩⟩

/-- Tree reconstruction for all nontrivial finite trees (`2 ≤ n`): `B_3(T₁) ≃g B_3(T₂)` implies
`T₁` and `T₂` have the same order and `T₁ ≃g T₂`. -/
theorem tree_iso_of_bellGraph_iso_of_nontrivial {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hn₁ : 2 ≤ Fintype.card V₁) (hn₂ : 2 ≤ Fintype.card V₂)
    (e : bellGraph T₁ 3 ≃g bellGraph T₂ 3) : Nonempty (T₁ ≃g T₂) := by
  have hnc₁ := natCard_stablePartition_tree hT₁ hn₁
  have hnc₂ := natCard_stablePartition_tree hT₂ hn₂
  have hnc_eq : Nat.card (StablePartition T₁ 3) = Nat.card (StablePartition T₂ 3) :=
    Nat.card_congr e.toEquiv
  have hpow : 2 ^ (Fintype.card V₁ - 2) = 2 ^ (Fintype.card V₂ - 2) := by omega
  have hsub := Nat.pow_right_injective (by omega : 2 ≤ 2) hpow
  exact tree_iso_of_bellGraph_iso_of_card_eq hT₁ hT₂ (by omega) e

/-- Theorem `thm:tree-reconstruction` and Intro Theorem C (nontrivial-tree form): for all
nontrivial finite trees (`2 ≤ |V(T₁)|`, `2 ≤ |V(T₂)|`), `B_3(T₁) ≃g B_3(T₂)` if and only if
`T₁ ≃g T₂`. -/
theorem bellGraph_tree_iso_iff_of_nontrivial {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hn₁ : 2 ≤ Fintype.card V₁) (hn₂ : 2 ≤ Fintype.card V₂) :
    Nonempty (bellGraph T₁ 3 ≃g bellGraph T₂ 3) ↔ Nonempty (T₁ ≃g T₂) :=
  ⟨fun ⟨e⟩ ↦ tree_iso_of_bellGraph_iso_of_nontrivial hT₁ hT₂ hn₁ hn₂ e,
    fun ⟨e⟩ ↦ ⟨bellGraphCongr e 3⟩⟩

end Papers.arxiv_2512_10177
