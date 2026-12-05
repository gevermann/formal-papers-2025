module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhav Dhar, Ashlesha Hota, Palash Dey,
   Sudeshna Kolay, "Minimizing Envy and Maximizing Happiness in Graphical House Allocation",
   arXiv:2505.00296, https://arxiv.org/abs/2505.00296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00296.Defs
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Subtree
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# Balanced Separators for Bounded-Treewidth Graphs

This module proves the structural fact cited in Section 6.2 (`exact.tex:115`, `exact.tex:246`):
every graph of treewidth at most `tw` admits a `(tw + 1)`-balanced separator, and the class of
graphs of treewidth at most `tw` is `(fun _ => tw + 1)`-balanced-separable (`IsBalancedSeparable`).

The proof uses `CslibFrontier`'s `SimpleGraph.treewidth`, `SimpleGraph.RootedTreeDecomposition`,
and `SimpleGraph.RootedTreeDecomposition.subtreeVerts`.
-/

public section

namespace Papers.arxiv_2505_00296

/-! ## Two-Way Balanced Grouping of Disjoint Pieces -/

/-- Given a list of pairwise-disjoint pieces `L : List (Finset V)` with no edges between distinct
pieces, total size at most `N`, and every piece satisfying `3 * P.card ≤ 2 * N`, we can group the
pieces into two disjoint unions `V₁, V₂` covering `L` with no edges between `V₁` and `V₂`, and
`3 * V₁.card ≤ 2 * N`, `3 * V₂.card ≤ 2 * N`. -/
private theorem exists_balanced_partition_of_pieces {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : ℕ) (L : List (Finset V))
    (hdisj : L.Pairwise Disjoint)
    (hno : L.Pairwise fun P Q => ∀ u ∈ P, ∀ v ∈ Q, ¬ G.Adj u v)
    (hsmall : ∀ P ∈ L, 3 * P.card ≤ 2 * N)
    (htot : (L.foldr (fun (A B : Finset V) => A ∪ B) ∅).card ≤ N) :
    ∃ V₁ V₂ : Finset V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = L.foldr (fun (A B : Finset V) => A ∪ B) ∅ ∧
      3 * V₁.card ≤ 2 * N ∧ 3 * V₂.card ≤ 2 * N ∧
      ∀ u ∈ V₁, ∀ v ∈ V₂, ¬ G.Adj u v := by
  have hmem_foldr : ∀ (M : List (Finset V)) (x : V),
      x ∈ M.foldr (fun (A B : Finset V) => A ∪ B) ∅ ↔ ∃ P ∈ M, x ∈ P := by
    intro M x
    induction M with
    | nil => simp
    | cons P rest ih => simp [ih]
  have hcard_foldr : ∀ (M : List (Finset V)), M.Pairwise Disjoint →
      (M.foldr (fun (A B : Finset V) => A ∪ B) ∅).card = (M.map Finset.card).sum := by
    intro M hd
    induction M with
    | nil => simp
    | cons P rest ih =>
      rw [List.pairwise_cons] at hd
      simp only [List.map_cons, List.sum_cons]
      have hdisjP : Disjoint P (rest.foldr (fun (A B : Finset V) => A ∪ B) ∅) := by
        rw [Finset.disjoint_left]
        intro x hx hmem
        obtain ⟨Q, hQ, hxQ⟩ := (hmem_foldr rest x).mp hmem
        exact Finset.disjoint_left.mp (hd.1 Q hQ) hx hxQ
      rw [List.foldr_cons, Finset.card_union_of_disjoint hdisjP, ih hd.2]
  -- Helper: split a list `M` at any prefix `k` preserves disjointness and no-cross-edges
  have hsplit_idx : ∀ (k : ℕ),
      let V₁ := (L.take k).foldr (fun (A B : Finset V) => A ∪ B) ∅
      let V₂ := (L.drop k).foldr (fun (A B : Finset V) => A ∪ B) ∅
      Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = L.foldr (fun (A B : Finset V) => A ∪ B) ∅ ∧
        (∀ u ∈ V₁, ∀ v ∈ V₂, ¬ G.Adj u v) := by
    intro k
    have hL : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
    have hd_app : (L.take k ++ L.drop k).Pairwise Disjoint := hL ▸ hdisj
    have hno_app : (L.take k ++ L.drop k).Pairwise (fun P Q => ∀ u ∈ P, ∀ v ∈ Q, ¬ G.Adj u v) :=
      hL ▸ hno
    rw [List.pairwise_append] at hd_app hno_app
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨P, hP, hxP⟩ := (hmem_foldr _ x).mp hx1
      obtain ⟨Q, hQ, hxQ⟩ := (hmem_foldr _ x).mp hx2
      exact Finset.disjoint_left.mp (hd_app.2.2 P hP Q hQ) hxP hxQ
    · ext x
      simp only [Finset.mem_union, hmem_foldr]
      constructor
      · rintro (⟨P, hP, hx⟩ | ⟨P, hP, hx⟩)
        · exact ⟨P, List.mem_of_mem_take hP, hx⟩
        · exact ⟨P, List.mem_of_mem_drop hP, hx⟩
      · rintro ⟨P, hP, hx⟩
        rw [hL, List.mem_append] at hP
        rcases hP with h1 | h2
        · exact Or.inl ⟨P, h1, hx⟩
        · exact Or.inr ⟨P, h2, hx⟩
    · intro u hu v hv
      obtain ⟨P, hP, huP⟩ := (hmem_foldr _ u).mp hu
      obtain ⟨Q, hQ, hvQ⟩ := (hmem_foldr _ v).mp hv
      exact hno_app.2.2 P hP Q hQ u huP v hvQ
  by_cases hbig : ∃ P ∈ L, N ≤ 3 * P.card
  · -- Case 1: some single piece `P` has `N ≤ 3 * P.card ≤ 2 * N`.
    obtain ⟨P, hP_mem, hP_ge⟩ := hbig
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP_mem
    let V₁ : Finset V := L[i]'hi
    let V₂ : Finset V := (L.foldr (fun (A B : Finset V) => A ∪ B) ∅) \ V₁
    have hV1_sub : V₁ ⊆ L.foldr (fun (A B : Finset V) => A ∪ B) ∅ := fun x hx =>
      (hmem_foldr L x).mpr ⟨L[i]'hi, List.getElem_mem hi, hx⟩
    refine ⟨V₁, V₂, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hV1_sub,
      hsmall _ (List.getElem_mem hi), ?_, ?_⟩
    · have hcard2 : V₂.card = (L.foldr (fun (A B : Finset V) => A ∪ B) ∅).card - V₁.card :=
        Finset.card_sdiff_of_subset hV1_sub
      have hle : V₁.card ≤ (L.foldr (fun (A B : Finset V) => A ∪ B) ∅).card :=
        Finset.card_le_card hV1_sub
      have hV1_eq : V₁.card = (L[i]'hi).card := rfl
      omega
    · intro u hu v hv hadj
      obtain ⟨hv_tot, hv_not⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨Q, hQ_mem, hvQ⟩ := (hmem_foldr L v).mp hv_tot
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hQ_mem
      have hij : i ≠ j := fun h => by subst h; exact hv_not hvQ
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hno i j hi hj hlt u hu v hvQ hadj
      · exact List.pairwise_iff_getElem.mp hno j i hj hi hgt v hvQ u hu ((G.adj_comm u v).mp hadj)
  · -- Case 2: every piece has `3 * P.card < N`.
    push Not at hbig
    by_cases htot_lt : 3 * (L.foldr (fun (A B : Finset V) => A ∪ B) ∅).card ≤ 2 * N
    · refine ⟨L.foldr (fun (A B : Finset V) => A ∪ B) ∅, ∅, Finset.disjoint_empty_right _,
        Finset.union_empty _, htot_lt, by simp, fun _ _ _ hv => absurd hv (Finset.notMem_empty _)⟩
    · -- Find the smallest `k ≤ L.length` with `N ≤ 3 * ((L.take k).foldr ... ∅).card`.
      have hex : ∃ k : ℕ, N ≤ 3 * ((L.take k).foldr (fun (A B : Finset V) => A ∪ B) ∅).card :=
        ⟨L.length, by rw [List.take_length]; omega⟩
      classical
      let k := Nat.find hex
      have hk_spec : N ≤ 3 * ((L.take k).foldr (fun (A B : Finset V) => A ∪ B) ∅).card :=
        Nat.find_spec hex
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0] at hk_spec
        simp at hk_spec
        omega
      have hk_le : k ≤ L.length := by
        by_contra hgt
        have hlt : L.length < k := by omega
        have hmin := Nat.find_min hex hlt
        rw [List.take_length] at hmin
        omega
      have hprev : 3 * ((L.take (k - 1)).foldr (fun (A B : Finset V) => A ∪ B) ∅).card < N := by
        have hmin := Nat.find_min hex (by omega : k - 1 < k)
        omega
      obtain ⟨hdisj12, hunion12, hno12⟩ := hsplit_idx k
      refine ⟨(L.take k).foldr (fun (A B : Finset V) => A ∪ B) ∅,
        (L.drop k).foldr (fun (A B : Finset V) => A ∪ B) ∅, hdisj12, hunion12, ?_, ?_, hno12⟩
      · have hkm1_lt : k - 1 < L.length := by omega
        have htake_eq : L.take k = L.take (k - 1) ++ [L[k - 1]'hkm1_lt] := by
          have : k = (k - 1) + 1 := by omega
          conv_lhs => rw [this]
          exact List.take_succ_eq_append_getElem hkm1_lt
        have hd_take : (L.take k).Pairwise Disjoint := hdisj.sublist (List.take_sublist k L)
        have hd_prev : (L.take (k - 1)).Pairwise Disjoint :=
          hdisj.sublist (List.take_sublist (k - 1) L)
        rw [hcard_foldr _ hd_take, htake_eq, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, ← hcard_foldr _ hd_prev]
        have hlast := hbig (L[k - 1]'hkm1_lt) (List.getElem_mem hkm1_lt)
        omega
      · have hcard_sum : ((L.take k).foldr (fun (A B : Finset V) => A ∪ B) ∅).card +
            ((L.drop k).foldr (fun (A B : Finset V) => A ∪ B) ∅).card =
            (L.foldr (fun (A B : Finset V) => A ∪ B) ∅).card := by
          rw [← Finset.card_union_of_disjoint hdisj12, hunion12]
        omega

/-! ## Treewidth ⇒ `(tw + 1)`-Balanced Separator -/

/-- Every finite graph `G` with `G.treewidth ≤ tw` admits a `(tw + 1)`-balanced separator. -/
theorem exists_balancedSeparator_of_treewidth_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (tw : ℕ) (htw : G.treewidth ≤ tw) :
    ∃ S V₁ V₂ : Finset V, IsBalancedSeparator G (tw + 1) S V₁ V₂ := by
  classical
  set n := Fintype.card V
  by_cases hn0 : n = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    refine ⟨∅, ∅, ∅, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, ?_, by simp, by simp, by simp,
      fun u => isEmptyElim u⟩
    ext v; exact isEmptyElim v
  · obtain ⟨m, D, hD⟩ := SimpleGraph.treewidth_le_iff.mp htw
    obtain ⟨k, R, hR⟩ := D.exists_rooted_width_eq
    have hRw : R.width ≤ tw := hR ▸ hD
    let heavy : Finset (Fin (k + 1)) :=
      Finset.univ.filter fun i => 2 * n < 3 * (R.subtreeVerts i).card
    have h0_mem : (0 : Fin (k + 1)) ∈ heavy := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have huniv : R.subtreeVerts 0 = Finset.univ := by
        ext v; simp [R.mem_subtreeVerts_zero v]
      rw [huniv, Finset.card_univ]
      omega
    let i₀ : Fin (k + 1) := heavy.max' ⟨0, h0_mem⟩
    have hi₀_mem : i₀ ∈ heavy := Finset.max'_mem heavy ⟨0, h0_mem⟩
    have hi₀_heavy : 2 * n < 3 * (R.subtreeVerts i₀).card := (Finset.mem_filter.mp hi₀_mem).2
    let S : Finset V := R.bag i₀
    have hS_card : S.card ≤ tw + 1 := (R.card_bag_le i₀).trans (Nat.add_le_add_right hRw 1)
    let Aup : Finset V := Finset.univ \ R.subtreeVerts i₀
    let childList : List (Fin (k + 1)) := (R.children i₀).toList
    let pieces : List (Finset V) := Aup :: childList.map fun c => R.subtreeVerts c \ S
    have hAup_small : 3 * Aup.card ≤ 2 * n := by
      have hcard : Aup.card = n - (R.subtreeVerts i₀).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have hle : (R.subtreeVerts i₀).card ≤ n :=
        (Finset.card_le_univ _).trans_eq rfl
      omega
    have hchild_small : ∀ c ∈ R.children i₀, 3 * (R.subtreeVerts c \ S).card ≤ 2 * n := by
      intro c hc
      have hlt : i₀ < c := R.lt_of_mem_children hc
      have hc_not_heavy : c ∉ heavy := fun hmem =>
        not_le_of_gt hlt (Finset.le_max' heavy c hmem)
      have hc_le : 3 * (R.subtreeVerts c).card ≤ 2 * n := by
        simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hc_not_heavy
        exact hc_not_heavy
      have hsub : (R.subtreeVerts c \ S).card ≤ (R.subtreeVerts c).card :=
        Finset.card_le_card Finset.sdiff_subset
      omega
    have hchild_adj_closed : ∀ c ∈ R.children i₀, ∀ u ∈ R.subtreeVerts c \ S, ∀ v : V,
        G.Adj u v → v ∈ R.subtreeVerts c := by
      intro c hc u hu v hadj
      obtain ⟨hu_sub, hu_notS⟩ := Finset.mem_sdiff.mp hu
      have hpar : R.parent c = i₀ := (R.mem_children.mp hc).2
      exact R.mem_subtreeVerts_of_adj hu_sub (by rwa [hpar]) hadj
    have hdisj : pieces.Pairwise Disjoint := by
      rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro Q hQ
        obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hQ
        have hc : c ∈ R.children i₀ := Finset.mem_toList.mp hc_mem
        rw [Finset.disjoint_left]
        intro v hvA hvC
        exact (Finset.mem_sdiff.mp hvA).2
          (R.subtreeVerts_subset_of_mem_children hc (Finset.mem_sdiff.mp hvC).1)
      · rw [List.pairwise_map]
        refine (Finset.nodup_toList (R.children i₀)).pairwise_of_forall_ne
          fun c₁ hc₁ c₂ hc₂ hne => ?_
        have hc₁' : c₁ ∈ R.children i₀ := Finset.mem_toList.mp hc₁
        have hc₂' : c₂ ∈ R.children i₀ := Finset.mem_toList.mp hc₂
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        obtain ⟨hv1s, hv1not⟩ := Finset.mem_sdiff.mp hv1
        obtain ⟨hv2s, _⟩ := Finset.mem_sdiff.mp hv2
        exact hne (R.eq_of_mem_subtreeVerts_of_mem_children hc₁' hc₂' hv1s hv2s hv1not)
    have hno : pieces.Pairwise fun P Q => ∀ u ∈ P, ∀ v ∈ Q, ¬ G.Adj u v := by
      rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro Q hQ u hu v hv hadj
        obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hQ
        have hc : c ∈ R.children i₀ := Finset.mem_toList.mp hc_mem
        have hu_sub : u ∈ R.subtreeVerts c :=
          hchild_adj_closed c hc v hv u ((G.adj_comm u v).mp hadj)
        exact (Finset.mem_sdiff.mp hu).2 (R.subtreeVerts_subset_of_mem_children hc hu_sub)
      · rw [List.pairwise_map]
        refine (Finset.nodup_toList (R.children i₀)).pairwise_of_forall_ne
          fun c₁ hc₁ c₂ hc₂ hne u hu v hv hadj => ?_
        have hc₁' : c₁ ∈ R.children i₀ := Finset.mem_toList.mp hc₁
        have hc₂' : c₂ ∈ R.children i₀ := Finset.mem_toList.mp hc₂
        have hv_sub1 : v ∈ R.subtreeVerts c₁ := hchild_adj_closed c₁ hc₁' u hu v hadj
        obtain ⟨hv_sub2, hv_notS⟩ := Finset.mem_sdiff.mp hv
        exact hne (R.eq_of_mem_subtreeVerts_of_mem_children hc₁' hc₂' hv_sub1 hv_sub2 hv_notS)
    have hsmall : ∀ P ∈ pieces, 3 * P.card ≤ 2 * n := by
      intro P hP
      rw [List.mem_cons] at hP
      rcases hP with rfl | hP'
      · exact hAup_small
      · obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hP'
        exact hchild_small c (Finset.mem_toList.mp hc_mem)
    have hfold_eq : pieces.foldr (fun (A B : Finset V) => A ∪ B) ∅ = Finset.univ \ S := by
      have hmem_foldr : ∀ (M : List (Finset V)) (x : V),
          x ∈ M.foldr (fun (A B : Finset V) => A ∪ B) ∅ ↔ ∃ P ∈ M, x ∈ P := by
        intro M x
        induction M with
        | nil => simp
        | cons P rest ih => simp [ih]
      ext v
      rw [hmem_foldr, Finset.mem_sdiff]
      constructor
      · rintro ⟨P, hP, hvP⟩
        rw [List.mem_cons] at hP
        rcases hP with rfl | hP'
        · refine ⟨Finset.mem_univ v, fun hvS =>
            (Finset.mem_sdiff.mp hvP).2 (R.bag_subset_subtreeVerts i₀ hvS)⟩
        · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hP'
          exact ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hvP).2⟩
      · rintro ⟨_, hv_notS⟩
        by_cases hsub : v ∈ R.subtreeVerts i₀
        · obtain ⟨c, hc, hvc⟩ := R.exists_mem_children_of_mem_subtreeVerts hsub hv_notS
          refine ⟨R.subtreeVerts c \ S, List.mem_cons_of_mem _
            (List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩),
            Finset.mem_sdiff.mpr ⟨hvc, hv_notS⟩⟩
        · exact ⟨Aup, List.mem_cons_self .., Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hsub⟩⟩
    have htot : (pieces.foldr (fun (A B : Finset V) => A ∪ B) ∅).card ≤ n := by
      rw [hfold_eq]
      exact Finset.card_le_univ _
    obtain ⟨V₁, V₂, hdisj12, hunion12, hV1, hV2, hno12⟩ :=
      exists_balanced_partition_of_pieces G n pieces hdisj hno hsmall htot
    rw [hfold_eq] at hunion12
    have hSV1 : Disjoint S V₁ := by
      rw [Finset.disjoint_left]
      intro v hvS hv1
      have : v ∈ Finset.univ \ S := hunion12 ▸ Finset.mem_union_left V₂ hv1
      exact (Finset.mem_sdiff.mp this).2 hvS
    have hSV2 : Disjoint S V₂ := by
      rw [Finset.disjoint_left]
      intro v hvS hv2
      have : v ∈ Finset.univ \ S := hunion12 ▸ Finset.mem_union_right V₁ hv2
      exact (Finset.mem_sdiff.mp this).2 hvS
    have huniv : S ∪ V₁ ∪ V₂ = Finset.univ := by
      rw [Finset.union_assoc, hunion12, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    exact ⟨S, V₁, V₂, hSV1, hSV2, hdisj12, huniv, hS_card, hV1, hV2, hno12⟩

/-- The class of graphs of treewidth at most `tw` is `(fun _ => tw + 1)`-balanced-separable
(`exact.tex:115`). -/
theorem isBalancedSeparable_treewidth_le (tw : ℕ) :
    IsBalancedSeparable (fun {n} (G : SimpleGraph (Fin n)) => G.treewidth ≤ tw)
      (fun _ => tw + 1) := by
  refine ⟨?_, fun G hG => exists_balancedSeparator_of_treewidth_le G tw hG⟩
  intro n m G H hG ⟨e, he⟩
  let f : H →g G := ⟨e, fun {u v} huv => (he u v).mp huv⟩
  exact (SimpleGraph.treewidth_le_of_hom f e.injective).trans hG

end Papers.arxiv_2505_00296
