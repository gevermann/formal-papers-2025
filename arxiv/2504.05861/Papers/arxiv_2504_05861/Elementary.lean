module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2504_05861.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PaperLib.Combinatorics.SimpleGraph.Spanner.Multiplicative

/-!
# Elementary Spanner Upper and Lower Bounds (`arXiv:2504.05861`)

This module formalizes the foundational graph-theoretic results of `arXiv:2504.05861`:

* `thm_althofer` (`main.tex:168-170`, Theorem 1.1): Althöfer et al. (1993) `(2t - 1)`-spanner
  bound, directly recalling `PaperLib.Combinatorics.SimpleGraph.Spanner.Multiplicative`.
* `lem_easy_3hop` (`main.tex:348-357`, Lemma 2.1): 3-hop spanner of size $O(m^2 + n)$ when
  $V$ is an independent set.
* `cor_easy_3hop` (`main.tex:361-366`, Corollary 2.2): 3-hop spanner of size $O(n^{3/2})$ for
  general graphs.
* `lem_easy_2hop` (`main.tex:591-600`, Lemma 3.1): 2-hop spanner of size $O(m^2 + n)$ for a
  bipartite graph union a clique on $U$.
* `cor_easy_2hop` (`main.tex:606-608`, Corollary 3.2): 2-hop spanner of size $O(n^{3/2})$ for a
  bipartite graph union a clique on $U$ with $|U| + |V| = n$.
* `obs_lb_3hop` (`main.tex:817-823`, Observation 5.1): every 3-hop spanner of a $K_{2,2}$-free
  bipartite graph contains all its edges.
* `lem_lb_2hop` (`main.tex:832-842`, Lemma 5.2): charging lower bound $|E(H)| \ge |E'|$ for
  2-hop spanners of graphs with $K_{2,2}$-free bipartite cross-edges.
-/

public section

namespace Papers.arxiv_2504_05861

open SimpleGraph

/-! ### 1. Althöfer et al. (1993) Spanner Bound (Theorem 1.1) -/

/-- **Theorem 1.1** (`thm:althofer`, `main.tex:168-170`, Althöfer et al. 1993): every simple
graph `G` on `n` vertices and every integer `t ≥ 1` admit a `(2t - 1)`-hop spanner `G'` with
at most `n * (n ^ (1 / t) + 1) = O(n ^ (1 + 1 / t))` edges. Directly recalls
`SimpleGraph.exists_isMultSpanner_card_le` from `PaperLib`. -/
theorem thm_althofer {V : Type*} [Fintype V] (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    ∃ G' : SimpleGraph V,
      IsHopSpanner G (2 * t - 1) G' ∧
      (G'.edgeSet.ncard : ℝ) ≤
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ ((1 : ℝ) / t) + 1) := by
  classical
  obtain ⟨H, hspan, _, hcard⟩ := SimpleGraph.exists_isMultSpanner_card_le G ht
  refine ⟨H, ?_, ?_⟩
  · have hcast : ((2 * t - 1 : ℕ) : ℝ) = 2 * (t : ℝ) - 1 := by
      have h1 : 1 ≤ 2 * t := by omega
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rwa [isHopSpanner_iff_isMultSpanner, hcast]
  · rw [edgeSet_ncard_eq_card_edgeFinset]
    exact hcard

/-! ### 2. Lop-Sided 3-Hop Spanner Lemma and General $O(n^{3/2})$ Bound -/

/-- **Lemma 2.1** (`lem:easy:3hop`, `main.tex:348-357`): if `G` is a graph on `U ⊕ V` where
`|U| = m`, `|V| = n`, and `V` is an independent set, then `G` has a 3-hop spanner with at most
`2 * m ^ 2 + n` edges (in particular, $O(m^2 + n)$). -/
theorem lem_easy_3hop {U V : Type*} [Fintype U] [Fintype V] (G : SimpleGraph (U ⊕ V))
    (hV_indep : ∀ v₁ v₂ : V, ¬ G.Adj (Sum.inr v₁) (Sum.inr v₂)) :
    ∃ H : SimpleGraph (U ⊕ V),
      IsHopSpanner G 3 H ∧
      H.edgeSet.ncard ≤ 2 * (Fintype.card U) ^ 2 + Fintype.card V := by
  classical
  let hasNb : V → Prop := fun v ↦ ∃ u : U, G.Adj (Sum.inl u) (Sum.inr v)
  let eV : Finset (Sym2 (U ⊕ V)) :=
    (Finset.univ.filter hasNb).attach.image fun ⟨v, hv⟩ ↦
      s(Sum.inl (Classical.choose (Finset.mem_filter.mp hv).2), Sum.inr v)
  let ordEquiv : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let ltU : U → U → Prop := fun u₁ u₂ ↦ ordEquiv u₁ < ordEquiv u₂
  let pairsOrd := ((Finset.univ : Finset U) ×ˢ (Finset.univ : Finset U)).filter
    fun p ↦ ltU p.1 p.2 ∧ ∃ w : U ⊕ V, G.Adj (Sum.inl p.1) w ∧ G.Adj w (Sum.inl p.2)
  let eUOrd : Finset (Sym2 (U ⊕ V)) :=
    (((Finset.univ : Finset U) ×ˢ (Finset.univ : Finset U)).filter
      fun p ↦ ltU p.1 p.2 ∧ G.Adj (Sum.inl p.1) (Sum.inl p.2)).image
      fun p ↦ s(Sum.inl p.1, Sum.inl p.2)
  let eP1 : Finset (Sym2 (U ⊕ V)) :=
    pairsOrd.attach.image fun ⟨p, hp⟩ ↦
      s(Sum.inl p.1, Classical.choose (Finset.mem_filter.mp hp).2.2)
  let eP2 : Finset (Sym2 (U ⊕ V)) :=
    pairsOrd.attach.image fun ⟨p, hp⟩ ↦
      s(Classical.choose (Finset.mem_filter.mp hp).2.2, Sum.inl p.2)
  let E : Finset (Sym2 (U ⊕ V)) := eUOrd ∪ (eV ∪ (eP1 ∪ eP2))
  let H : SimpleGraph (U ⊕ V) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (U ⊕ V)))
  have hE_sub : ∀ e ∈ E, e ∈ G.edgeSet := by
    intro e he
    simp only [E, Finset.mem_union] at he
    rcases he with h1 | h2 | h3 | h4
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
      exact (Finset.mem_filter.mp hp).2.2
    · obtain ⟨⟨v, hv⟩, _, rfl⟩ := Finset.mem_image.mp h2
      exact Classical.choose_spec (Finset.mem_filter.mp hv).2
    · obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp h3
      exact (Classical.choose_spec (Finset.mem_filter.mp hp).2.2).1
    · obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp h4
      exact (Classical.choose_spec (Finset.mem_filter.mp hp).2.2).2
  have hHG : H ≤ G := fun x y hxy ↦ hE_sub s(x, y) (Finset.mem_coe.mp hxy.1)
  have hmemH : ∀ x y : U ⊕ V, s(x, y) ∈ E → H.Adj x y := fun x y hxy ↦
    ⟨hxy, (show G.Adj x y from hE_sub s(x, y) hxy).ne⟩
  have hpair_lt_card :
      (((Finset.univ : Finset U) ×ˢ (Finset.univ : Finset U)).filter
        fun p ↦ ltU p.1 p.2).card * 2 ≤ (Fintype.card U) ^ 2 := by
    let S := ((Finset.univ : Finset U) ×ˢ (Finset.univ : Finset U)).filter fun p ↦ ltU p.1 p.2
    let S' := S.image Prod.swap
    have hdisj : Disjoint S S' := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp'
      exact lt_asymm (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
    have hcardS' : S'.card = S.card :=
      Finset.card_image_of_injective S Prod.swap_injective
    have hunion : (S ∪ S').card ≤ ((Finset.univ : Finset U) ×ˢ (Finset.univ : Finset U)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj, hcardS', Finset.card_product,
      Finset.card_univ, ← sq] at hunion
    linarith
  have hE_card : E.card ≤ 2 * (Fintype.card U) ^ 2 + Fintype.card V := by
    have h1 : eUOrd.card ≤
        (((Finset.univ : Finset U) ×ˢ (Finset.univ : Finset U)).filter
          fun p ↦ ltU p.1 p.2).card := by
      refine Finset.card_image_le.trans (Finset.card_le_card ?_)
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
    have h2 : eV.card ≤ Fintype.card V := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_attach]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have h3 : eP1.card ≤
        (((Finset.univ : Finset U) ×ˢ (Finset.univ : Finset U)).filter
          fun p ↦ ltU p.1 p.2).card := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_attach]
      refine Finset.card_le_card ?_
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
    have h4 : eP2.card ≤
        (((Finset.univ : Finset U) ×ˢ (Finset.univ : Finset U)).filter
          fun p ↦ ltU p.1 p.2).card := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_attach]
      refine Finset.card_le_card ?_
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
    have hunion : E.card ≤ eUOrd.card + (eV.card + (eP1.card + eP2.card)) :=
      (Finset.card_union_le _ _).trans
        (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)
    omega
  refine ⟨H, ?_, ?_⟩
  · rw [isHopSpanner_iff_walk]
    refine ⟨hHG, fun x y hxy ↦ ?_⟩
    have h2hop : ∀ u₁ u₂ : U, u₁ ≠ u₂ →
        (∃ w : U ⊕ V, G.Adj (Sum.inl u₁) w ∧ G.Adj w (Sum.inl u₂)) →
        ∃ q : H.Walk (Sum.inl u₁) (Sum.inl u₂), q.length ≤ 2 := by
      intro u₁ u₂ hne hw
      rcases lt_trichotomy (ordEquiv u₁) (ordEquiv u₂) with hlt | heq | hgt
      · have hp : (u₁, u₂) ∈ pairsOrd :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hw⟩
        set w₀ := Classical.choose (Finset.mem_filter.mp hp).2.2
        have h1 : H.Adj (Sum.inl u₁) w₀ := hmemH _ _ (by
          simp only [E, Finset.mem_union]
          refine Or.inr (Or.inr (Or.inl ?_))
          exact Finset.mem_image.mpr ⟨⟨(u₁, u₂), hp⟩, Finset.mem_attach _ _, rfl⟩)
        have h2 : H.Adj w₀ (Sum.inl u₂) := hmemH _ _ (by
          simp only [E, Finset.mem_union]
          refine Or.inr (Or.inr (Or.inr ?_))
          exact Finset.mem_image.mpr ⟨⟨(u₁, u₂), hp⟩, Finset.mem_attach _ _, rfl⟩)
        exact ⟨Walk.cons h1 (Walk.cons h2 .nil), by simp⟩
      · exact (hne (ordEquiv.injective heq)).elim
      · have hw' : ∃ w : U ⊕ V, G.Adj (Sum.inl u₂) w ∧ G.Adj w (Sum.inl u₁) := by
          obtain ⟨w, hw1, hw2⟩ := hw
          exact ⟨w, hw2.symm, hw1.symm⟩
        have hp : (u₂, u₁) ∈ pairsOrd :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hw'⟩
        set w₀ := Classical.choose (Finset.mem_filter.mp hp).2.2
        have h1 : H.Adj (Sum.inl u₂) w₀ := hmemH _ _ (by
          simp only [E, Finset.mem_union]
          refine Or.inr (Or.inr (Or.inl ?_))
          exact Finset.mem_image.mpr ⟨⟨(u₂, u₁), hp⟩, Finset.mem_attach _ _, rfl⟩)
        have h2 : H.Adj w₀ (Sum.inl u₁) := hmemH _ _ (by
          simp only [E, Finset.mem_union]
          refine Or.inr (Or.inr (Or.inr ?_))
          exact Finset.mem_image.mpr ⟨⟨(u₂, u₁), hp⟩, Finset.mem_attach _ _, rfl⟩)
        exact ⟨Walk.cons h2.symm (Walk.cons h1.symm .nil), by simp⟩
    rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂
    · have hne : u₁ ≠ u₂ := fun h ↦ hxy.ne (congrArg Sum.inl h)
      have hHedge : H.Adj (Sum.inl u₁) (Sum.inl u₂) := by
        rcases lt_trichotomy (ordEquiv u₁) (ordEquiv u₂) with hlt | heq | hgt
        · exact hmemH _ _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(u₁, u₂),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hxy⟩, rfl⟩))
        · exact (hne (ordEquiv.injective heq)).elim
        · exact (hmemH _ _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(u₂, u₁),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hxy.symm⟩, rfl⟩))).symm
      exact ⟨hHedge.toWalk, by simp⟩
    · have hv : v₂ ∈ Finset.univ.filter hasNb :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁, hxy⟩
      set u' := Classical.choose (Finset.mem_filter.mp hv).2
      have hu'v₂_G : G.Adj (Sum.inl u') (Sum.inr v₂) :=
        Classical.choose_spec (Finset.mem_filter.mp hv).2
      have hu'v₂_H : H.Adj (Sum.inl u') (Sum.inr v₂) := hmemH _ _ (by
        simp only [E, Finset.mem_union]
        exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨⟨v₂, hv⟩, Finset.mem_attach _ _, rfl⟩)))
      by_cases heq : u₁ = u'
      · subst heq
        exact ⟨hu'v₂_H.toWalk, by simp⟩
      · obtain ⟨q, hq⟩ := h2hop u₁ u' heq ⟨Sum.inr v₂, hxy, hu'v₂_G.symm⟩
        exact ⟨q.append hu'v₂_H.toWalk, by simp; omega⟩
    · have hv : v₁ ∈ Finset.univ.filter hasNb :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₂, hxy.symm⟩
      set u' := Classical.choose (Finset.mem_filter.mp hv).2
      have hu'v₁_G : G.Adj (Sum.inl u') (Sum.inr v₁) :=
        Classical.choose_spec (Finset.mem_filter.mp hv).2
      have hu'v₁_H : H.Adj (Sum.inl u') (Sum.inr v₁) := hmemH _ _ (by
        simp only [E, Finset.mem_union]
        exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨⟨v₁, hv⟩, Finset.mem_attach _ _, rfl⟩)))
      by_cases heq : u₂ = u'
      · subst heq
        exact ⟨hu'v₁_H.symm.toWalk, by simp⟩
      · obtain ⟨q, hq⟩ := h2hop u' u₂ (Ne.symm heq) ⟨Sum.inr v₁, hu'v₁_G, hxy⟩
        exact ⟨Walk.cons hu'v₁_H.symm q, by simp; omega⟩
    · exact (hV_indep v₁ v₂ hxy).elim
  · have hsub : H.edgeSet ⊆ (E : Set (Sym2 (U ⊕ V))) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b => exact he.1
    exact (Set.ncard_le_ncard hsub (Finset.finite_toSet E)).trans
      (by rw [Set.ncard_coe_finset]; exact hE_card)

/-- **Corollary 2.2** (`cor:easy:3hop`, `main.tex:361-366`): every graph `G` on `n` vertices has
a 3-hop spanner of size $O(n^{3/2})$ (explicitly at most `18 * n ^ (3 / 2 : ℝ)` edges). -/
theorem cor_easy_3hop {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ H : SimpleGraph V,
      IsHopSpanner G 3 H ∧
      (H.edgeSet.ncard : ℝ) ≤ 18 * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) := by
  classical
  set n := Fintype.card V
  by_cases hn : n = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    refine ⟨⊥, ?_, by simp [hn]⟩
    rw [isHopSpanner_iff_walk]
    exact ⟨bot_le, fun u _ _ ↦ IsEmpty.elim ‹IsEmpty V› u⟩
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn
  let s : ℕ := Nat.sqrt n + 1
  have hs_pos : 0 < s := Nat.succ_pos _
  have hn_le_ss : n ≤ s * s := le_of_lt (Nat.lt_succ_sqrt n)
  let e : V ≃ Fin n := Fintype.equivFin V
  let blk : V → Fin s := fun v ↦
    ⟨(e v).1 / s, Nat.div_lt_of_lt_mul (lt_of_lt_of_le (e v).2 hn_le_ss)⟩
  have hblk_card : ∀ i : Fin s, Fintype.card {v : V // blk v = i} ≤ s := by
    intro i
    let f : {v : V // blk v = i} → Fin s := fun ⟨v, _⟩ ↦ ⟨(e v).1 % s, Nat.mod_lt _ hs_pos⟩
    have hf : Function.Injective f := by
      rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
      apply Subtype.ext
      apply e.injective
      apply Fin.ext
      have hdiv : (e v₁).1 / s = (e v₂).1 / s :=
        (congrArg Fin.val hv₁).trans (congrArg Fin.val hv₂).symm
      have hmod : (e v₁).1 % s = (e v₂).1 % s := congrArg Fin.val heq
      have h1 := Nat.div_add_mod (e v₁).1 s
      have h2 := Nat.div_add_mod (e v₂).1 s
      rw [hdiv, hmod] at h1
      exact h1.symm.trans h2
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  let Gᵢ : Fin s → SimpleGraph V := fun i ↦
    { Adj := fun u v ↦ G.Adj u v ∧ (blk u = i ∨ blk v = i)
      symm := ⟨fun _ _ ⟨hadj, h⟩ ↦ ⟨hadj.symm, h.symm⟩⟩
      loopless := ⟨fun _ ⟨hadj, _⟩ ↦ hadj.ne rfl⟩ }
  have hex : ∀ i : Fin s, ∃ H : SimpleGraph V,
      IsHopSpanner (Gᵢ i) 3 H ∧ H.edgeSet.ncard ≤ 2 * s ^ 2 + n := by
    intro i
    let Uᵢ := {v : V // blk v = i}
    let Wᵢ := {v : V // blk v ≠ i}
    let eqv : Uᵢ ⊕ Wᵢ ≃ V :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun v ↦ if h : blk v = i then Sum.inl ⟨v, h⟩ else Sum.inr ⟨v, h⟩
        left_inv := by
          rintro (⟨v, hv⟩ | ⟨v, hv⟩) <;> simp [hv]
        right_inv := fun v ↦ by by_cases h : blk v = i <;> simp [h] }
    let G' : SimpleGraph (Uᵢ ⊕ Wᵢ) := (Gᵢ i).comap eqv
    have hW_indep : ∀ w₁ w₂ : Wᵢ, ¬ G'.Adj (Sum.inr w₁) (Sum.inr w₂) := by
      intro w₁ w₂ h
      rcases h.2 with h1 | h2
      · exact w₁.2 h1
      · exact w₂.2 h2
    obtain ⟨H', hH'span, hH'card⟩ := lem_easy_3hop G' hW_indep
    have iso : G' ≃g Gᵢ i :=
      { toEquiv := eqv
        map_rel_iff' := by intro a b; simp [G'] }
    obtain ⟨H, hHspan, hHcard⟩ := isHopSpanner_map_iso iso hH'span
    refine ⟨H, hHspan, ?_⟩
    rw [hHcard]
    have hUcard : Fintype.card Uᵢ ≤ s := hblk_card i
    have hWcard : Fintype.card Wᵢ ≤ n := Fintype.card_subtype_le _
    calc H'.edgeSet.ncard
        ≤ 2 * (Fintype.card Uᵢ) ^ 2 + Fintype.card Wᵢ := hH'card
      _ ≤ 2 * s ^ 2 + n := by nlinarith
  choose Hᵢ hHᵢ_span hHᵢ_card using hex
  refine ⟨⨆ i ∈ (Finset.univ : Finset (Fin s)), Hᵢ i, ?_, ?_⟩
  · exact isHopSpanner_biSup_of_le (Gᵢ := Gᵢ)
      (fun u v huv ↦ ⟨blk u, Finset.mem_univ _, huv, Or.inl rfl⟩)
      (fun i _ _ _ h ↦ h.1)
      (fun i _ ↦ hHᵢ_span i)
  · have hcard : (⨆ i ∈ (Finset.univ : Finset (Fin s)), Hᵢ i).edgeSet.ncard ≤
        s * (2 * s ^ 2 + n) := by
      calc (⨆ i ∈ (Finset.univ : Finset (Fin s)), Hᵢ i).edgeSet.ncard
          ≤ ∑ i ∈ (Finset.univ : Finset (Fin s)), (Hᵢ i).edgeSet.ncard :=
            edgeSet_ncard_biSup_le _ _
        _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin s)), (2 * s ^ 2 + n) :=
            Finset.sum_le_sum fun i _ ↦ hHᵢ_card i
        _ = s * (2 * s ^ 2 + n) := by simp
    have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le n
    have hs_le : (s : ℝ) ≤ 2 * Real.sqrt n := by
      have h1 : (1 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]
        exact_mod_cast hn_pos
      have : (s : ℝ) = (Nat.sqrt n : ℝ) + 1 := by simp [s]
      linarith
    have hrpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]
      norm_num
    have hsq_sqrt : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hcast : ((⨆ i ∈ (Finset.univ : Finset (Fin s)), Hᵢ i).edgeSet.ncard : ℝ) ≤
        (s : ℝ) * (2 * (s : ℝ) ^ 2 + (n : ℝ)) := by exact_mod_cast hcard
    rw [hrpow]
    have hsq_s : (s : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by nlinarith [hs_le, hsq_sqrt]
    nlinarith [Real.sqrt_nonneg (n : ℝ)]

/-! ### 3. Lop-Sided 2-Hop Spanner Lemma and $O(n^{3/2})$ Bound (Section 3.1) -/

/-- **Lemma 3.1** (`lem:easy:2hop`, `main.tex:591-600`): if `G = (U ∪ V, E)` is a bipartite graph
with `|U| = m`, `|V| = n`, and `G⁺` is the union of `G` with a clique on `U`, then `G⁺` has a
2-hop spanner with at most `m ^ 2 + n` edges (in fact `≤ m * (m - 1) / 2 + n`). -/
theorem lem_easy_2hop {U V : Type*} [Fintype U] [Fintype V] (R : U → V → Prop) :
    ∃ H : SimpleGraph (U ⊕ V),
      IsHopSpanner (bipartiteWithClique R) 2 H ∧
      H.edgeSet.ncard ≤ (Fintype.card U) ^ 2 + Fintype.card V := by
  classical
  let hasNb : V → Prop := fun v ↦ ∃ u : U, R u v
  let eV : Finset (Sym2 (U ⊕ V)) :=
    (Finset.univ.filter hasNb).attach.image fun ⟨v, hv⟩ ↦
      s(Sum.inl (Classical.choose (Finset.mem_filter.mp hv).2), Sum.inr v)
  let eU : Finset (Sym2 (U ⊕ V)) :=
    ((Finset.univ : Finset U) ×ˢ (Finset.univ : Finset U)).filter (fun p ↦ p.1 ≠ p.2) |>.image
      fun p ↦ s(Sum.inl p.1, Sum.inl p.2)
  let E : Finset (Sym2 (U ⊕ V)) := eU ∪ eV
  let H : SimpleGraph (U ⊕ V) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (U ⊕ V)))
  have hE_sub : ∀ e ∈ E, e ∈ (bipartiteWithClique R).edgeSet := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
      exact (Finset.mem_filter.mp hp).2
    · obtain ⟨⟨v, hv⟩, _, rfl⟩ := Finset.mem_image.mp h2
      exact Classical.choose_spec (Finset.mem_filter.mp hv).2
  have hHG : H ≤ bipartiteWithClique R := fun x y hxy ↦ hE_sub s(x, y) (Finset.mem_coe.mp hxy.1)
  have hmemH : ∀ x y : U ⊕ V, s(x, y) ∈ E → H.Adj x y := fun x y hxy ↦
    ⟨hxy, (show (bipartiteWithClique R).Adj x y from hE_sub s(x, y) hxy).ne⟩
  refine ⟨H, ?_, ?_⟩
  · rw [isHopSpanner_iff_walk]
    refine ⟨hHG, fun x y hxy ↦ ?_⟩
    rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂
    · have hadj : H.Adj (Sum.inl u₁) (Sum.inl u₂) := hmemH _ _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩))
      exact ⟨hadj.toWalk, by simp⟩
    · have hv : v₂ ∈ Finset.univ.filter hasNb :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁, hxy⟩
      set u' := Classical.choose (Finset.mem_filter.mp hv).2
      have hu'v₂ : H.Adj (Sum.inl u') (Sum.inr v₂) := hmemH _ _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨v₂, hv⟩, Finset.mem_attach _ _, rfl⟩))
      by_cases heq : u₁ = u'
      · subst heq
        exact ⟨hu'v₂.toWalk, by simp⟩
      · have hu₁u' : H.Adj (Sum.inl u₁) (Sum.inl u') := hmemH _ _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(u₁, u'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩, rfl⟩))
        exact ⟨Walk.cons hu₁u' (Walk.cons hu'v₂ .nil), by simp⟩
    · have hv : v₁ ∈ Finset.univ.filter hasNb :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₂, hxy⟩
      set u' := Classical.choose (Finset.mem_filter.mp hv).2
      have hu'v₁ : H.Adj (Sum.inl u') (Sum.inr v₁) := hmemH _ _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨v₁, hv⟩, Finset.mem_attach _ _, rfl⟩))
      by_cases heq : u₂ = u'
      · subst heq
        exact ⟨hu'v₁.symm.toWalk, by simp⟩
      · have hu'u₂ : H.Adj (Sum.inl u') (Sum.inl u₂) := hmemH _ _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(u', u₂),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm heq⟩, rfl⟩))
        exact ⟨Walk.cons hu'v₁.symm (Walk.cons hu'u₂ .nil), by simp⟩
    · exact hxy.elim
  · have hsub : H.edgeSet ⊆ (E : Set (Sym2 (U ⊕ V))) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b => exact he.1
    have h1 : eU.card ≤ (Fintype.card U) ^ 2 := by
      refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
      simp [sq]
    have h2 : eV.card ≤ Fintype.card V := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_attach]
      exact (Finset.card_filter_le _ _).trans (by simp)
    calc H.edgeSet.ncard
        ≤ (E : Set (Sym2 (U ⊕ V))).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet E)
      _ = E.card := Set.ncard_coe_finset E
      _ ≤ eU.card + eV.card := Finset.card_union_le _ _
      _ ≤ (Fintype.card U) ^ 2 + Fintype.card V := Nat.add_le_add h1 h2

/-- **Corollary 3.2** (`cor:easy:2hop`, `main.tex:606-608`): if `G = (U ∪ V, E)` is a bipartite
graph with `|U| + |V| = n` and `G⁺` is the union of `G` and a clique on `U`, then `G⁺` has a
2-hop spanner of size $O(n^{3/2})$ (explicitly at most `12 * n ^ (3 / 2 : ℝ)` edges). -/
theorem cor_easy_2hop {U V : Type*} [Fintype U] [Fintype V] (R : U → V → Prop) :
    ∃ H : SimpleGraph (U ⊕ V),
      IsHopSpanner (bipartiteWithClique R) 2 H ∧
      (H.edgeSet.ncard : ℝ) ≤
        12 * ((Fintype.card U + Fintype.card V : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
  classical
  set n := Fintype.card U + Fintype.card V
  by_cases hn : n = 0
  · have hU0 : Fintype.card U = 0 := by omega
    have hV0 : Fintype.card V = 0 := by omega
    have hUempty : IsEmpty U := Fintype.card_eq_zero_iff.mp hU0
    have hVempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    refine ⟨⊥, ?_, by simp [hn]⟩
    rw [isHopSpanner_iff_walk]
    refine ⟨bot_le, fun x _ _ ↦ ?_⟩
    rcases x with u | v
    · exact hUempty.elim u
    · exact hVempty.elim v
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn
  let s : ℕ := Nat.sqrt n + 1
  have hs_pos : 0 < s := Nat.succ_pos _
  have hn_le_ss : n ≤ s * s := le_of_lt (Nat.lt_succ_sqrt n)
  let eU : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let blk : U → Fin s := fun u ↦
    ⟨(eU u).1 / s, Nat.div_lt_of_lt_mul (lt_of_lt_of_le (eU u).2 (le_trans (by omega) hn_le_ss))⟩
  have hblk_card : ∀ i : Fin s, Fintype.card {u : U // blk u = i} ≤ s := by
    intro i
    let f : {u : U // blk u = i} → Fin s := fun ⟨u, _⟩ ↦ ⟨(eU u).1 % s, Nat.mod_lt _ hs_pos⟩
    have hf : Function.Injective f := by
      rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
      apply Subtype.ext
      apply eU.injective
      apply Fin.ext
      have hdiv : (eU u₁).1 / s = (eU u₂).1 / s :=
        (congrArg Fin.val hu₁).trans (congrArg Fin.val hu₂).symm
      have hmod : (eU u₁).1 % s = (eU u₂).1 % s := congrArg Fin.val heq
      have h1 := Nat.div_add_mod (eU u₁).1 s
      have h2 := Nat.div_add_mod (eU u₂).1 s
      rw [hdiv, hmod] at h1
      exact h1.symm.trans h2
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  let Gᵢ : Fin s → SimpleGraph (U ⊕ V) := fun i ↦
    { Adj := fun x y ↦ match x, y with
        | Sum.inl u₁, Sum.inl u₂ => blk u₁ = i ∧ blk u₂ = i ∧ u₁ ≠ u₂
        | Sum.inl u, Sum.inr v => blk u = i ∧ R u v
        | Sum.inr v, Sum.inl u => blk u = i ∧ R u v
        | Sum.inr _, Sum.inr _ => False
      symm := ⟨by
        rintro (u₁ | v₁) (u₂ | v₂) h
        · exact ⟨h.2.1, h.1, h.2.2.symm⟩
        · exact h
        · exact h
        · exact h⟩
      loopless := ⟨by
        rintro (u | v) h
        · exact h.2.2 rfl
        · exact h⟩ }
  have hex : ∀ i : Fin s, ∃ H : SimpleGraph (U ⊕ V),
      IsHopSpanner (Gᵢ i) 2 H ∧ H.edgeSet.ncard ≤ s ^ 2 + Fintype.card V := by
    intro i
    let Uᵢ := {u : U // blk u = i}
    obtain ⟨H', hH'span, hH'card⟩ := lem_easy_2hop (fun (u : Uᵢ) (v : V) ↦ R u.1 v)
    let emb : Uᵢ ⊕ V ↪ U ⊕ V :=
      ⟨Sum.map Subtype.val id, by
        rintro (⟨u₁, hu₁⟩ | v₁) (⟨u₂, hu₂⟩ | v₂) hxy
        · simp only [Sum.map_inl, Sum.inl.injEq] at hxy
          subst hxy; rfl
        · cases hxy
        · cases hxy
        · simp only [Sum.map_inr, id_eq, Sum.inr.injEq] at hxy
          subst hxy; rfl⟩
    let H : SimpleGraph (U ⊕ V) := H'.map emb
    refine ⟨H, ?_, ?_⟩
    · rw [isHopSpanner_iff_walk] at hH'span ⊢
      refine ⟨?_, fun x y hxy ↦ ?_⟩
      · intro x y ⟨_, a, b, hab, ha, hb⟩
        subst ha hb
        have hG := hH'span.1 hab
        rcases a with ⟨u₁, hu₁⟩ | v₁ <;> rcases b with ⟨u₂, hu₂⟩ | v₂
        · exact ⟨hu₁, hu₂, fun h ↦ hG (Subtype.ext h)⟩
        · exact ⟨hu₁, hG⟩
        · exact ⟨hu₂, hG⟩
        · exact hG.elim
      · rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂
        · have hpre : (bipartiteWithClique fun (u : Uᵢ) (v : V) ↦ R u.1 v).Adj
              (Sum.inl ⟨u₁, hxy.1⟩) (Sum.inl ⟨u₂, hxy.2.1⟩) :=
            fun h ↦ hxy.2.2 (congrArg Subtype.val h)
          obtain ⟨p, hp⟩ := hH'span.2 _ _ hpre
          let f : H' →g H := ⟨emb, fun hab ↦ ⟨emb.injective.ne hab.ne, _, _, hab, rfl, rfl⟩⟩
          have hf₁ : f (Sum.inl ⟨u₁, hxy.1⟩) = Sum.inl u₁ := rfl
          have hf₂ : f (Sum.inl ⟨u₂, hxy.2.1⟩) = Sum.inl u₂ := rfl
          exact ⟨(p.map f).copy hf₁ hf₂,
            by simp only [Walk.length_copy, Walk.length_map]; exact hp⟩
        · have hpre : (bipartiteWithClique fun (u : Uᵢ) (v : V) ↦ R u.1 v).Adj
              (Sum.inl ⟨u₁, hxy.1⟩) (Sum.inr v₂) := hxy.2
          obtain ⟨p, hp⟩ := hH'span.2 _ _ hpre
          let f : H' →g H := ⟨emb, fun hab ↦ ⟨emb.injective.ne hab.ne, _, _, hab, rfl, rfl⟩⟩
          have hf₁ : f (Sum.inl ⟨u₁, hxy.1⟩) = Sum.inl u₁ := rfl
          have hf₂ : f (Sum.inr v₂) = Sum.inr v₂ := rfl
          exact ⟨(p.map f).copy hf₁ hf₂,
            by simp only [Walk.length_copy, Walk.length_map]; exact hp⟩
        · have hpre : (bipartiteWithClique fun (u : Uᵢ) (v : V) ↦ R u.1 v).Adj
              (Sum.inr v₁) (Sum.inl ⟨u₂, hxy.1⟩) := hxy.2
          obtain ⟨p, hp⟩ := hH'span.2 _ _ hpre
          let f : H' →g H := ⟨emb, fun hab ↦ ⟨emb.injective.ne hab.ne, _, _, hab, rfl, rfl⟩⟩
          have hf₁ : f (Sum.inr v₁) = Sum.inr v₁ := rfl
          have hf₂ : f (Sum.inl ⟨u₂, hxy.1⟩) = Sum.inl u₂ := rfl
          exact ⟨(p.map f).copy hf₁ hf₂,
            by simp only [Walk.length_copy, Walk.length_map]; exact hp⟩
        · exact hxy.elim
    · have hsub : H.edgeSet ⊆ Sym2.map emb '' H'.edgeSet := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          rcases he with ⟨_, a, b, hab, rfl, rfl⟩
          exact ⟨s(a, b), hab, rfl⟩
      have hUcard : Fintype.card Uᵢ ≤ s := hblk_card i
      calc H.edgeSet.ncard
          ≤ (Sym2.map emb '' H'.edgeSet).ncard :=
            Set.ncard_le_ncard hsub ((Set.toFinite _).image _)
        _ ≤ H'.edgeSet.ncard := Set.ncard_image_le (Set.toFinite _)
        _ ≤ (Fintype.card Uᵢ) ^ 2 + Fintype.card V := hH'card
        _ ≤ s ^ 2 + Fintype.card V := by nlinarith
  choose Hᵢ hHᵢ_span hHᵢ_card using hex
  obtain ⟨Hstar, hHstar_span, hHstar_card⟩ := exists_twoHopSpanner_clique_left (U := U) (V := V)
  let Htot : SimpleGraph (U ⊕ V) := Hstar ⊔ ⨆ i ∈ (Finset.univ : Finset (Fin s)), Hᵢ i
  refine ⟨Htot, ?_, ?_⟩
  · have hcov : bipartiteWithClique R ≤
        (bipartiteWithClique fun (_ : U) (_ : V) ↦ False) ⊔
          ⨆ i ∈ (Finset.univ : Finset (Fin s)), Gᵢ i := by
      rintro (u₁ | v₁) (u₂ | v₂) hxy
      · exact Or.inl hxy
      · exact Or.inr (by
          simp only [iSup_adj, Finset.mem_univ, exists_true_left]
          exact ⟨blk u₁, rfl, hxy⟩)
      · exact Or.inr (by
          simp only [iSup_adj, Finset.mem_univ, exists_true_left]
          exact ⟨blk u₂, rfl, hxy⟩)
      · exact hxy.elim
    have hle1 : (bipartiteWithClique fun (_ : U) (_ : V) ↦ False) ≤ bipartiteWithClique R := by
      rintro (u₁ | v₁) (u₂ | v₂) h <;> first | exact h | exact h.elim
    have hle2 : (⨆ i ∈ (Finset.univ : Finset (Fin s)), Gᵢ i) ≤ bipartiteWithClique R := by
      refine iSup₂_le fun i _ ↦ ?_
      rintro (u₁ | v₁) (u₂ | v₂) h
      · exact h.2.2
      · exact h.2
      · exact h.2
      · exact h.elim
    have hsup_span : IsHopSpanner (⨆ i ∈ (Finset.univ : Finset (Fin s)), Gᵢ i) 2
        (⨆ i ∈ (Finset.univ : Finset (Fin s)), Hᵢ i) :=
      isHopSpanner_biSup_of_le (Gᵢ := Gᵢ)
        (fun u v huv ↦ by
          simp only [iSup_adj, Finset.mem_univ, exists_true_left] at huv
          obtain ⟨i, hi⟩ := huv
          exact ⟨i, Finset.mem_univ _, hi⟩)
        (fun i _ ↦ le_iSup₂ (f := fun j _ ↦ Gᵢ j) i (Finset.mem_univ i))
        (fun i _ ↦ hHᵢ_span i)
    exact isHopSpanner_sup_of_le hcov hle1 hle2 hHstar_span hsup_span
  · have hcard : Htot.edgeSet.ncard ≤ Fintype.card U + s * (s ^ 2 + Fintype.card V) := by
      calc Htot.edgeSet.ncard
          ≤ Hstar.edgeSet.ncard +
              (⨆ i ∈ (Finset.univ : Finset (Fin s)), Hᵢ i).edgeSet.ncard :=
            edgeSet_ncard_sup_le _ _
        _ ≤ Fintype.card U + ∑ i ∈ (Finset.univ : Finset (Fin s)), (Hᵢ i).edgeSet.ncard :=
            Nat.add_le_add hHstar_card (edgeSet_ncard_biSup_le _ _)
        _ ≤ Fintype.card U + ∑ _i ∈ (Finset.univ : Finset (Fin s)), (s ^ 2 + Fintype.card V) :=
            Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦ hHᵢ_card i) _
        _ = Fintype.card U + s * (s ^ 2 + Fintype.card V) := by simp
    have hV_le_n : Fintype.card V ≤ n := Nat.le_add_left _ _
    have hU_le_n : Fintype.card U ≤ n := Nat.le_add_right _ _
    have hcard' : Htot.edgeSet.ncard ≤ n + s * (s ^ 2 + n) := by
      calc Htot.edgeSet.ncard
          ≤ Fintype.card U + s * (s ^ 2 + Fintype.card V) := hcard
        _ ≤ n + s * (s ^ 2 + n) :=
            Nat.add_le_add hU_le_n (Nat.mul_le_mul_left s (Nat.add_le_add_left hV_le_n _))
    have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le n
    have hs_le : (s : ℝ) ≤ 2 * Real.sqrt n := by
      have h1 : (1 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]
        exact_mod_cast hn_pos
      have : (s : ℝ) = (Nat.sqrt n : ℝ) + 1 := by simp [s]
      linarith
    have hrpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]
      norm_num
    have hsq_sqrt : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hcast : (Htot.edgeSet.ncard : ℝ) ≤ (n : ℝ) + (s : ℝ) * ((s : ℝ) ^ 2 + (n : ℝ)) := by
      exact_mod_cast hcard'
    have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]
      exact_mod_cast hn_pos
    have hsq_s : (s : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by nlinarith [hs_le, hsq_sqrt]
    change (Htot.edgeSet.ncard : ℝ) ≤ 12 * (n : ℝ) ^ ((3 : ℝ) / 2)
    rw [hrpow]
    nlinarith [Real.sqrt_nonneg (n : ℝ)]

/-! ### 4. Section 5 Lower Bound Lemmas (Observation 5.1 & Lemma 5.2) -/

/-- **Observation 5.1** (`obs:lb:3hop`, `main.tex:817-823`): if a bipartite graph `G` does not
contain `K_{2,2}` (a 4-cycle), then any 3-hop spanner `H` of `G` must include all edges of `G`
(i.e. `H = G`). -/
theorem obs_lb_3hop {U V : Type*} {R : U → V → Prop}
    (hK22 : IsK22Free (bipartiteGraph R)) {H : SimpleGraph (U ⊕ V)}
    (hH : IsHopSpanner (bipartiteGraph R) 3 H) :
    H = bipartiteGraph R := by
  refine le_antisymm hH.le ?_
  intro x y hxy
  by_contra hnot
  obtain ⟨p, hp⟩ := (isHopSpanner_iff_walk.mp hH).2 x y hxy
  have hcase : ∀ (u : U) (v : V), R u v → ¬ H.Adj (Sum.inl u) (Sum.inr v) →
      ∀ (q : H.Walk (Sum.inl u) (Sum.inr v)), q.length ≤ 3 → False := by
    intro u v huv hno q hq
    cases q with
    | cons h1 q1 =>
      have h1G := hH.le h1
      rename_i z1
      rcases z1 with u1 | v1
      · exact bipartiteGraph_adj_inl_inl h1G
      · cases q1 with
        | nil => exact hno h1
        | cons h2 q2 =>
          have h2G := hH.le h2
          rename_i z2
          rcases z2 with u2 | v2
          · cases q2 with
            | cons h3 q3 =>
              have h3G := hH.le h3
              rename_i z3
              rcases z3 with u3 | v3
              · exact bipartiteGraph_adj_inl_inl h3G
              · cases q3 with
                | nil =>
                  have hu : u ≠ u2 := by
                    rintro rfl
                    exact hno h3
                  have hv : v1 ≠ v := by
                    rintro rfl
                    exact hno h1
                  exact (isK22Free_bipartiteGraph_iff.mp hK22) u u2 v1 v hu hv h1G huv h2G h3G
                | cons _ _ =>
                  simp only [Walk.length_cons] at hq
                  omega
          · exact bipartiteGraph_adj_inr_inr h2G
  rcases x with u | v <;> rcases y with u' | v'
  · exact bipartiteGraph_adj_inl_inl hxy
  · exact hcase u v' hxy hnot p hp
  · exact hcase u' v hxy (fun h ↦ hnot h.symm) p.reverse (by simpa using hp)
  · exact bipartiteGraph_adj_inr_inr hxy

/-- **Lemma 5.2** (`lem:lb:2hop`, `main.tex:832-842`): if `G` is a graph on `U ⊕ V` and its
bipartite cross-subgraph `E'` on `U × V` does not contain `K_{2,2}`, then any 2-hop spanner `H`
of `G` has at least `|E'|` edges. -/
theorem lem_lb_2hop {U V : Type*} [Finite U] [Finite V] (G : SimpleGraph (U ⊕ V))
    (hK22 : IsK22Free (bipartiteGraph fun u v ↦ G.Adj (Sum.inl u) (Sum.inr v)))
    {H : SimpleGraph (U ⊕ V)} (hH : IsHopSpanner G 2 H) :
    (bipartiteGraph fun u v ↦ G.Adj (Sum.inl u) (Sum.inr v)).edgeSet.ncard ≤ H.edgeSet.ncard := by
  classical
  let R : U → V → Prop := fun u v ↦ G.Adj (Sum.inl u) (Sum.inr v)
  let E' := bipartiteGraph R
  have hK22' := isK22Free_bipartiteGraph_iff.mp hK22
  have hex_charge : ∀ e : E'.edgeSet, ∃ eH : H.edgeSet,
      (e.1 ∈ H.edgeSet ∧ eH.1 = e.1) ∨
      (e.1 ∉ H.edgeSet ∧
        ((∃ (u u' : U) (v : V), e.1 = s(Sum.inl u, Sum.inr v) ∧
            eH.1 = s(Sum.inl u, Sum.inl u') ∧ u ≠ u' ∧ H.Adj (Sum.inl u') (Sum.inr v)) ∨
         (∃ (u : U) (v v' : V), e.1 = s(Sum.inl u, Sum.inr v) ∧
            eH.1 = s(Sum.inr v, Sum.inr v') ∧ v ≠ v' ∧ H.Adj (Sum.inl u) (Sum.inr v')))) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      by_cases hmem : s(x, y) ∈ H.edgeSet
      · exact ⟨⟨s(x, y), hmem⟩, Or.inl ⟨hmem, rfl⟩⟩
      · have hEadj : E'.Adj x y := he
        have hGxy : G.Adj x y := by
          rcases x with u | v <;> rcases y with u' | v'
          · exact False.elim hEadj
          · exact hEadj
          · exact (show G.Adj (Sum.inl u') (Sum.inr v) from hEadj).symm
          · exact False.elim hEadj
        obtain ⟨p, hp⟩ := (isHopSpanner_iff_walk.mp hH).2 x y hGxy
        have hlen2 : ∃ z : U ⊕ V, H.Adj x z ∧ H.Adj z y := by
          cases p with
          | nil => exact (hGxy.ne rfl).elim
          | cons h1 q1 =>
            cases q1 with
            | nil => exact (hmem h1).elim
            | cons h2 q2 =>
              cases q2 with
              | nil => exact ⟨_, h1, h2⟩
              | cons _ _ =>
                simp only [Walk.length_cons] at hp
                omega
        obtain ⟨z, hxz, hzy⟩ := hlen2
        rcases x with u | v <;> rcases y with u' | v'
        · exact False.elim hEadj
        · rcases z with u0 | v0
          · exact ⟨⟨s(Sum.inl u, Sum.inl u0), hxz⟩,
              Or.inr ⟨hmem, Or.inl ⟨u, u0, v', rfl, rfl,
                fun h ↦ hxz.ne (congrArg Sum.inl h), hzy⟩⟩⟩
          · exact ⟨⟨s(Sum.inr v', Sum.inr v0), hzy.symm⟩,
              Or.inr ⟨hmem, Or.inr ⟨u, v', v0, rfl, rfl,
                fun h ↦ hzy.ne (congrArg Sum.inr h.symm), hxz⟩⟩⟩
        · rcases z with u0 | v0
          · exact ⟨⟨s(Sum.inl u', Sum.inl u0), hzy.symm⟩,
              Or.inr ⟨hmem, Or.inl ⟨u', u0, v, Sym2.eq_swap, rfl,
                fun h ↦ hzy.ne (congrArg Sum.inl h.symm), hxz.symm⟩⟩⟩
          · exact ⟨⟨s(Sum.inr v, Sum.inr v0), hxz⟩,
              Or.inr ⟨hmem, Or.inr ⟨u', v, v0, Sym2.eq_swap, rfl,
                fun h ↦ hxz.ne (congrArg Sum.inr h), hzy.symm⟩⟩⟩
        · exact False.elim hEadj
  let φ : E'.edgeSet → H.edgeSet := fun e ↦ Classical.choose (hex_charge e)
  have hφ : ∀ e : E'.edgeSet,
      (e.1 ∈ H.edgeSet ∧ (φ e).1 = e.1) ∨
      (e.1 ∉ H.edgeSet ∧
        ((∃ (u u' : U) (v : V), e.1 = s(Sum.inl u, Sum.inr v) ∧
            (φ e).1 = s(Sum.inl u, Sum.inl u') ∧ u ≠ u' ∧ H.Adj (Sum.inl u') (Sum.inr v)) ∨
         (∃ (u : U) (v v' : V), e.1 = s(Sum.inl u, Sum.inr v) ∧
            (φ e).1 = s(Sum.inr v, Sum.inr v') ∧ v ≠ v' ∧ H.Adj (Sum.inl u) (Sum.inr v')))) :=
    fun e ↦ Classical.choose_spec (hex_charge e)
  have hinj : Function.Injective φ := by
    intro e₁ e₂ heq
    have hval : (φ e₁).1 = (φ e₂).1 := congrArg Subtype.val heq
    by_contra hne
    have hne_val : e₁.1 ≠ e₂.1 := fun h ↦ hne (Subtype.ext h)
    have hcross_ne_left : ∀ (u a b : U) (v : V),
        s(Sum.inl u, Sum.inr v) ≠ s(Sum.inl a, Sum.inl b) := by
      intro u a b v h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
    have hcross_ne_right : ∀ (u : U) (v a b : V),
        s(Sum.inl u, Sum.inr v) ≠ s(Sum.inr a, Sum.inr b) := by
      intro u v a b h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    have hleft_ne_right : ∀ (u₁ u₂ : U) (v₁ v₂ : V),
        s(Sum.inl u₁, Sum.inl u₂) ≠ s(Sum.inr v₁, Sum.inr v₂) := by
      intro u₁ u₂ v₁ v₂ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    have he1_cross : ∃ (u : U) (v : V), e₁.1 = s(Sum.inl u, Sum.inr v) := by
      rcases e₁ with ⟨x, hx⟩
      induction x using Sym2.ind with
      | _ a b =>
        have hadj : E'.Adj a b := hx
        rcases a with u | v <;> rcases b with u' | v'
        · exact False.elim hadj
        · exact ⟨u, v', rfl⟩
        · exact ⟨u', v, Sym2.eq_swap⟩
        · exact False.elim hadj
    have he2_cross : ∃ (u : U) (v : V), e₂.1 = s(Sum.inl u, Sum.inr v) := by
      rcases e₂ with ⟨x, hx⟩
      induction x using Sym2.ind with
      | _ a b =>
        have hadj : E'.Adj a b := hx
        rcases a with u | v <;> rcases b with u' | v'
        · exact False.elim hadj
        · exact ⟨u, v', rfl⟩
        · exact ⟨u', v, Sym2.eq_swap⟩
        · exact False.elim hadj
    rcases hφ e₁ with ⟨_, h1eq⟩ | ⟨h1not, h1L | h1R⟩ <;>
      rcases hφ e₂ with ⟨_, h2eq⟩ | ⟨h2not, h2L | h2R⟩
    · exact hne_val (h1eq.symm.trans (hval.trans h2eq))
    · obtain ⟨u0, v0, he1⟩ := he1_cross
      obtain ⟨u, u', v, _, h2φ, _, _⟩ := h2L
      exact hcross_ne_left u0 u u' v0 (he1.symm.trans (h1eq.symm.trans (hval.trans h2φ)))
    · obtain ⟨u0, v0, he1⟩ := he1_cross
      obtain ⟨u, v, v', _, h2φ, _, _⟩ := h2R
      exact hcross_ne_right u0 v0 v v' (he1.symm.trans (h1eq.symm.trans (hval.trans h2φ)))
    · obtain ⟨u0, v0, he2⟩ := he2_cross
      obtain ⟨u, u', v, _, h1φ, _, _⟩ := h1L
      exact hcross_ne_left u0 u u' v0 (he2.symm.trans (h2eq.symm.trans (hval.symm.trans h1φ)))
    · obtain ⟨u₁, u₁', v₁, he1, h1φ, hu₁, hg₁⟩ := h1L
      obtain ⟨u₂, u₂', v₂, he2, h2φ, _, hg₂⟩ := h2L
      have hpair : s(Sum.inl u₁, Sum.inl u₁') = s(Sum.inl u₂, Sum.inl u₂') :=
        h1φ.symm.trans (hval.trans h2φ)
      have hf₁ : G.Adj (Sum.inl u₁) (Sum.inr v₁) := by
        have h := e₁.2; rw [he1] at h; exact h
      have hf₂ : G.Adj (Sum.inl u₂) (Sum.inr v₂) := by
        have h := e₂.2; rw [he2] at h; exact h
      have hg₁G : G.Adj (Sum.inl u₁') (Sum.inr v₁) := hH.le hg₁
      have hg₂G : G.Adj (Sum.inl u₂') (Sum.inr v₂) := hH.le hg₂
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · cases hA; cases hB
        have hvne : v₁ ≠ v₂ := by
          rintro rfl
          exact hne_val (he1.trans he2.symm)
        exact hK22' u₁ u₁' v₁ v₂ hu₁ hvne hf₁ hf₂ hg₁G hg₂G
      · cases hA; cases hB
        have hvne : v₁ ≠ v₂ := by
          rintro rfl
          exact h2not (he2.symm ▸ hg₁)
        exact hK22' u₁ u₁' v₁ v₂ hu₁ hvne hf₁ hg₂G hg₁G hf₂
    · obtain ⟨u₁, u₁', _, _, h1φ, _, _⟩ := h1L
      obtain ⟨_, v₂, v₂', _, h2φ, _, _⟩ := h2R
      exact hleft_ne_right u₁ u₁' v₂ v₂' (h1φ.symm.trans (hval.trans h2φ))
    · obtain ⟨u0, v0, he2⟩ := he2_cross
      obtain ⟨u, v, v', _, h1φ, _, _⟩ := h1R
      exact hcross_ne_right u0 v0 v v' (he2.symm.trans (h2eq.symm.trans (hval.symm.trans h1φ)))
    · obtain ⟨_, v₁, v₁', _, h1φ, _, _⟩ := h1R
      obtain ⟨u₂, u₂', _, _, h2φ, _, _⟩ := h2L
      exact hleft_ne_right u₂ u₂' v₁ v₁' (h2φ.symm.trans (hval.symm.trans h1φ))
    · obtain ⟨u₁, v₁, v₁', he1, h1φ, hv₁, hg₁⟩ := h1R
      obtain ⟨u₂, v₂, v₂', he2, h2φ, _, hg₂⟩ := h2R
      have hpair : s(Sum.inr v₁, Sum.inr v₁') = s(Sum.inr v₂, Sum.inr v₂') :=
        h1φ.symm.trans (hval.trans h2φ)
      have hf₁ : G.Adj (Sum.inl u₁) (Sum.inr v₁) := by
        have h := e₁.2; rw [he1] at h; exact h
      have hf₂ : G.Adj (Sum.inl u₂) (Sum.inr v₂) := by
        have h := e₂.2; rw [he2] at h; exact h
      have hg₁G : G.Adj (Sum.inl u₁) (Sum.inr v₁') := hH.le hg₁
      have hg₂G : G.Adj (Sum.inl u₂) (Sum.inr v₂') := hH.le hg₂
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · cases hA; cases hB
        have hune : u₁ ≠ u₂ := by
          rintro rfl
          exact hne_val (he1.trans he2.symm)
        exact hK22' u₁ u₂ v₁ v₁' hune hv₁ hf₁ hg₁G hf₂ hg₂G
      · cases hA; cases hB
        have hune : u₁ ≠ u₂ := by
          rintro rfl
          exact h2not (he2.symm ▸ hg₁)
        exact hK22' u₁ u₂ v₁ v₁' hune hv₁ hf₁ hg₁G hg₂G hf₂
  have : Fintype E'.edgeSet := Fintype.ofFinite _
  have : Fintype H.edgeSet := Fintype.ofFinite _
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  simpa using Fintype.card_le_of_injective φ hinj

end Papers.arxiv_2504_05861
