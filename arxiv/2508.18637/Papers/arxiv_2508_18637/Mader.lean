module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Chandra
   Chekuri, Shubhang Kulkarni, "Hypergraph Splitting-Off via Element-Connectivity Preserving
   Reductions", arXiv:2508.18637, https://arxiv.org/abs/2508.18637. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18637.MultigraphCuts

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Mader's Splitting-Off Theorem for Undirected Multigraphs

This module formalizes Mader's local-edge-connectivity preserving splitting-off theorem
(Theorem 1.1 / `thm:mader` in `main.tex`) unconditionally under
standard Lean axioms on `Combinatorics.Multigraph`, following Frank's cut-uncrossing proof.

## Main results

- `Papers.arxiv_2508_18637.mader_splitting_off`:
  Mader's theorem (Theorem 1.1, `thm:mader`): if `G` is a finite loopless multigraph with
  `0 < deg(s)`, `deg(s) ≠ 3`, and `s` not incident to a cut edge, then some pair of distinct
  edges `su, sv` incident to `s` can be split off while preserving `λ_G(x, y)` for all
  distinct `x, y ≠ s`.

## References

- W. Mader, *A reduction method for edge-connectivity in graphs*, Ann. Discrete Math. 3 (1978),
  145–164.
- A. Frank, *On a theorem of Mader*, Discrete Math. 101 (1992), 49–57.
- K. Chandrasekaran, C. Chekuri, S. Kulkarni, *Hypergraph Splitting-Off via
  Element-Connectivity Preserving Reductions*, arXiv:2508.18637 (2025), Theorem 1.1 (`thm:mader`).
-/

public section

namespace Papers.arxiv_2508_18637

open Combinatorics Finset

section MaderProof

variable {V E : Type*}

private noncomputable def sEdges [Finite E] (G : Multigraph V E) (s : V) (X : Finset V) :
    Finset E :=
  mgCrossEdges G {s} X

private noncomputable def es [Finite E] (G : Multigraph V E) (s : V) (X : Finset V) : ℕ :=
  #(sEdges G s X)

private lemma mem_sEdges_iff [Finite E] {G : Multigraph V E} {s : V} {X : Finset V} {e : E} :
    e ∈ sEdges G s X ↔ ∃ v ∈ X, G.IsLink e s v := by
  simp [sEdges, mem_mgCrossEdges_iff]

private lemma es_mono [Finite E] {G : Multigraph V E} {s : V} {X Y : Finset V} (h : X ⊆ Y) :
    es G s X ≤ es G s Y :=
  Finset.card_le_card fun e he ↦ by
    obtain ⟨v, hv, hlink⟩ := mem_sEdges_iff.1 he
    exact mem_sEdges_iff.2 ⟨v, h hv, hlink⟩

private lemma es_union_add_inter [Finite E] [DecidableEq V] (G : Multigraph V E) (s : V)
    (X Y : Finset V) (hsX : s ∉ X) :
    es G s (X ∪ Y) + es G s (X ∩ Y) = es G s X + es G s Y := by
  classical
  have hunion : sEdges G s (X ∪ Y) = sEdges G s X ∪ sEdges G s Y := by
    ext e
    simp only [mem_sEdges_iff, Finset.mem_union]
    exact ⟨fun ⟨v, hv, h⟩ ↦ hv.elim (fun hx ↦ Or.inl ⟨v, hx, h⟩) (fun hy ↦ Or.inr ⟨v, hy, h⟩),
      fun h ↦ h.elim (fun ⟨v, hx, hl⟩ ↦ ⟨v, Or.inl hx, hl⟩)
        (fun ⟨v, hy, hl⟩ ↦ ⟨v, Or.inr hy, hl⟩)⟩
  have hinter : sEdges G s (X ∩ Y) = sEdges G s X ∩ sEdges G s Y := by
    ext e
    simp only [mem_sEdges_iff, Finset.mem_inter]
    constructor
    · rintro ⟨v, ⟨hx, hy⟩, hl⟩; exact ⟨⟨v, hx, hl⟩, ⟨v, hy, hl⟩⟩
    · rintro ⟨⟨u, hu, hlu⟩, ⟨v, hv, hlv⟩⟩
      have heq : s(s, u) = s(s, v) := hlu.ends_eq.symm.trans hlv.ends_eq
      rcases Sym2.eq_iff.1 heq with ⟨_, rfl⟩ | ⟨_, hus⟩
      · exact ⟨u, ⟨hu, hv⟩, hlu⟩
      · exact False.elim (hsX (hus ▸ hu))
  rw [es, es, es, es, hunion, hinter, Finset.card_union_add_card_inter]

private lemma es_empty [Finite E] (G : Multigraph V E) (s : V) : es G s ∅ = 0 := by
  rw [es, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨_, hv, _⟩ := mem_sEdges_iff.1 he
  exact Finset.notMem_empty _ hv

private lemma es_pos_iff [Finite E] {G : Multigraph V E} {s : V} {X : Finset V} :
    1 ≤ es G s X ↔ ∃ e : E, ∃ v ∈ X, G.IsLink e s v := by
  rw [es, Finset.one_le_card]
  exact ⟨fun ⟨e, he⟩ ↦ ⟨e, mem_sEdges_iff.1 he⟩,
    fun ⟨e, v, hv, h⟩ ↦ ⟨e, mem_sEdges_iff.2 ⟨v, hv, h⟩⟩⟩

private lemma es_le_mgCrossEdges_compl [Fintype V] [Finite E] [DecidableEq V]
    {G : Multigraph V E} {s : V} {A U : Finset V}
    (hs : s ∉ U) : es G s A ≤ #(mgCrossEdges G A Uᶜ) := by
  refine Finset.card_le_card fun e he ↦ ?_
  obtain ⟨v, hv, hlink⟩ := mem_sEdges_iff.1 he
  exact mem_mgCrossEdges_iff.2 ⟨v, hv, s, by simp [hs], hlink.symm⟩

private lemma mgCutSize_ge_two_of_es_pos [Fintype V] [Finite E] [DecidableEq V]
    {G : Multigraph V E} {s : V}
    (hcut : ∀ e : E, s ∈ G.ends e → ¬ IsMgCutEdge G e)
    {X : Finset V} (hX : X ⊆ Finset.univ.erase s) (hes : 1 ≤ es G s X) :
    2 ≤ mgCutSize G X := by
  have hsX : s ∉ X := fun h ↦ (Finset.mem_erase.1 (hX h)).1 rfl
  obtain ⟨e₀, v, hvX, hlink⟩ := es_pos_iff.1 hes
  have he₀ : e₀ ∈ mgCutEdges G X := mem_mgCutEdges_iff.2 ⟨v, hvX, s, hsX, hlink.symm⟩
  have hpos : 1 ≤ mgCutSize G X := by
    rw [mgCutSize_eq_card]; exact Finset.one_le_card.2 ⟨e₀, he₀⟩
  by_contra hlt
  have h1 : #(mgCutEdges G X) = 1 := by rw [← mgCutSize_eq_card]; omega
  obtain ⟨e, heq⟩ := Finset.card_eq_one.1 h1
  have : e₀ = e := Finset.mem_singleton.1 (heq ▸ he₀)
  subst this
  exact hcut e₀ hlink.left_mem
    ((isMgCutEdge_iff_exists_mgCutEdges_eq_singleton G e₀).2 ⟨X, heq⟩)

variable [Fintype V] [Fintype E] [DecidableEq V]

private lemma es_univ_erase_eq_degree {G : Multigraph V E} (hloop : G.IsLoopless)
    (s : V) : es G s (Finset.univ.erase s) = G.vertexDegree s := by
  classical
  rw [G.vertexDegree_eq_card_nonloop_add_two_mul_card_loop s]
  have h0 : (Finset.univ.filter fun e : E ↦ G.ends e = s(s, s)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ h
    exact (Multigraph.isLoopless_iff G).1 hloop e
      ((G.isLoop_iff_isDiag).1 ((G.isLoop_iff_exists).2 ⟨s, h⟩))
  rw [h0, mul_zero, add_zero, es]
  congr 1
  ext e
  simp only [mem_sEdges_iff, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
    true_and]
  constructor
  · rintro ⟨v, hvs, hlink⟩
    refine ⟨hlink.left_mem, fun heq ↦ hvs ?_⟩
    have := hlink.ends_eq.symm.trans heq
    rcases Sym2.eq_iff.1 this with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact h
  · rintro ⟨hs, hne⟩
    obtain ⟨v, hlink⟩ := (G.inc_iff_exists_isLink).1 ((G.inc_iff).2 hs)
    exact ⟨v, fun hvs ↦ hne (by rw [hlink.ends_eq, hvs]), hlink⟩

private lemma mgCutSize_sdiff_self_compl {G : Multigraph V E} (hloop : G.IsLoopless)
    (s : V) {X : Finset V} (hX : X ⊆ Finset.univ.erase s) :
    mgCutSize G X + G.vertexDegree s =
      mgCutSize G ((Finset.univ.erase s) \ X) + 2 * es G s X := by
  classical
  have hsX : s ∉ X := fun h ↦ (Finset.mem_erase.1 (hX h)).1 rfl
  have hcomp : (Finset.univ.erase s) \ X = (insert s X)ᶜ := by
    ext v; simp
  rw [hcomp, mgCutSize_compl]
  have hdisj : Disjoint ({s} : Finset V) X := Finset.disjoint_singleton_left.2 hsX
  have h1 := mgCutSize_add_eq_inter_add_union_add G {s} X
  have hI : ({s} : Finset V) ∩ X = ∅ := Finset.disjoint_iff_inter_eq_empty.1 hdisj
  have hU : ({s} : Finset V) ∪ X = insert s X := (Finset.insert_eq s X).symm
  have hA : ({s} : Finset V) \ X = {s} := Finset.sdiff_eq_self_of_disjoint hdisj
  have hB : X \ {s} = X := Finset.sdiff_eq_self_of_disjoint hdisj.symm
  have hE : mgCutSize G (∅ : Finset V) = 0 := by
    rw [mgCutSize_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he; obtain ⟨_, hu, _⟩ := mem_mgCutEdges_iff.1 he; exact Finset.notMem_empty _ hu
  have hdeg : mgCutSize G {s} = G.vertexDegree s := by
    rw [← es_univ_erase_eq_degree hloop s, mgCutSize_eq_card, es]
    congr 1
    ext e
    rw [mem_mgCutEdges_iff, mem_sEdges_iff]
    simp [Finset.mem_erase, ne_comm]
  rw [hI, hE, hU, hA, hB, hdeg] at h1
  change mgCutSize G X + G.vertexDegree s =
    mgCutSize G (insert s X) + 2 * #(mgCrossEdges G {s} X)
  omega

/-- Maximum pairwise local edge-connectivity across a nonempty proper subset `X ⊂ V \ {s}`. -/
private noncomputable def req (G : Multigraph V E) (s : V) (X : Finset V) : ℕ :=
  Finset.sup (X ×ˢ ((Finset.univ.erase s) \ X)) fun p ↦ mgLocalEdgeConn G p.1 p.2

private lemma mgLocalEdgeConn_le_req {G : Multigraph V E} {s : V} {X : Finset V}
    {x y : V} (hx : x ∈ X) (hy : y ∈ (Finset.univ.erase s) \ X) :
    mgLocalEdgeConn G x y ≤ req G s X :=
  Finset.le_sup (f := fun p : V × V ↦ mgLocalEdgeConn G p.1 p.2) (b := (x, y))
    (Finset.mem_product.2 ⟨hx, hy⟩)

private lemma req_le_mgCutSize {G : Multigraph V E} {s : V} {X : Finset V} :
    req G s X ≤ mgCutSize G X := by
  refine Finset.sup_le fun p hp ↦ ?_
  rcases Finset.mem_product.1 hp with ⟨hx, hy⟩
  exact mgLocalEdgeConn_le_mgCutSize hx (Finset.mem_sdiff.1 hy).2

private lemma exists_pair_eq_req (G : Multigraph V E) {s : V} {X : Finset V}
    (hne : X.Nonempty) (hprop : ((Finset.univ.erase s) \ X).Nonempty) :
    ∃ x ∈ X, ∃ y ∈ (Finset.univ.erase s) \ X, mgLocalEdgeConn G x y = req G s X := by
  obtain ⟨⟨x, y⟩, hmem, hmax⟩ := Finset.exists_mem_eq_sup (X ×ˢ ((Finset.univ.erase s) \ X))
    (hne.product hprop) (fun p ↦ mgLocalEdgeConn G p.1 p.2)
  rcases Finset.mem_product.1 hmem with ⟨hx, hy⟩
  exact ⟨x, hx, y, hy, hmax.symm⟩

private lemma req_sdiff_self {G : Multigraph V E} {s : V} {X : Finset V}
    (hX : X ⊆ Finset.univ.erase s) :
    req G s ((Finset.univ.erase s) \ X) = req G s X := by
  have hss : (Finset.univ.erase s) \ ((Finset.univ.erase s) \ X) = X := by
    ext v; simp only [Finset.mem_sdiff]; exact ⟨fun ⟨_, h⟩ ↦ by_contra fun hv ↦ h ⟨‹_›, hv⟩,
      fun hv ↦ ⟨hX hv, fun h ↦ h.2 hv⟩⟩
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun p hp ↦ ?_
    rcases Finset.mem_product.1 hp with ⟨hx, hy⟩
    rw [hss] at hy
    rw [mgLocalEdgeConn_comm]
    exact mgLocalEdgeConn_le_req hy hx
  · refine Finset.sup_le fun p hp ↦ ?_
    rcases Finset.mem_product.1 hp with ⟨hx, hy⟩
    rw [mgLocalEdgeConn_comm]
    refine mgLocalEdgeConn_le_req hy ?_
    rw [hss]; exact hx

private lemma req_union_le_max {G : Multigraph V E} {s : V} {A B : Finset V} :
    req G s (A ∪ B) ≤ max (req G s A) (req G s B) := by
  refine Finset.sup_le fun p hp ↦ ?_
  rcases Finset.mem_product.1 hp with ⟨hx, hy⟩
  rcases Finset.mem_sdiff.1 hy with ⟨hyV, hyAB⟩
  rcases Finset.mem_union.1 hx with hxA | hxB
  · exact le_trans (mgLocalEdgeConn_le_req hxA
      (Finset.mem_sdiff.2 ⟨hyV, fun h ↦ hyAB (Finset.mem_union_left B h)⟩)) (le_max_left _ _)
  · exact le_trans (mgLocalEdgeConn_le_req hxB
      (Finset.mem_sdiff.2 ⟨hyV, fun h ↦ hyAB (Finset.mem_union_right A h)⟩)) (le_max_right _ _)

/-- The 16-case uncrossing lemma for `req`: for any two crossing sets `X, Y ⊂ V \ {s}`,
either `req(X) + req(Y) ≤ req(X ∩ Y) + req(X ∪ Y)` (when `X ∪ Y ≠ V \ {s}`) or
`req(X) + req(Y) ≤ req(X \ Y) + req(Y \ X)`. -/
private lemma req_uncrossing (G : Multigraph V E) {s : V} {X Y : Finset V}
    (hX : X ⊆ Finset.univ.erase s) (hY : Y ⊆ Finset.univ.erase s)
    (hXne : X.Nonempty) (hXpr : ((Finset.univ.erase s) \ X).Nonempty)
    (hYne : Y.Nonempty) (hYpr : ((Finset.univ.erase s) \ Y).Nonempty) :
    (X ∪ Y ≠ Finset.univ.erase s ∧ req G s X + req G s Y ≤ req G s (X ∩ Y) + req G s (X ∪ Y)) ∨
      req G s X + req G s Y ≤ req G s (X \ Y) + req G s (Y \ X) := by
  by_cases hU : X ∪ Y = Finset.univ.erase s
  · right
    have h1 : X \ Y = (Finset.univ.erase s) \ Y := by
      ext v; simp only [Finset.mem_sdiff]
      constructor
      · exact fun ⟨hvX, hvY⟩ ↦ ⟨hX hvX, hvY⟩
      · intro ⟨hvV, hvY⟩
        rw [← hU, Finset.mem_union] at hvV
        exact ⟨hvV.resolve_right hvY, hvY⟩
    have h2 : Y \ X = (Finset.univ.erase s) \ X := by
      ext v; simp only [Finset.mem_sdiff]
      constructor
      · exact fun ⟨hvY, hvX⟩ ↦ ⟨hY hvY, hvX⟩
      · intro ⟨hvV, hvX⟩
        rw [← hU, Finset.mem_union] at hvV
        exact ⟨hvV.resolve_left hvX, hvX⟩
    rw [h1, h2, req_sdiff_self hY, req_sdiff_self hX]; omega
  · obtain ⟨x, hxX, y, hy, hxy⟩ := exists_pair_eq_req G hXne hXpr
    obtain ⟨a, haY, b, hb, hab⟩ := exists_pair_eq_req G hYne hYpr
    rcases Finset.mem_sdiff.1 hy with ⟨hyV, hyX⟩
    rcases Finset.mem_sdiff.1 hb with ⟨hbV, hbY⟩
    have hxV : x ∈ Finset.univ.erase s := hX hxX
    have haV : a ∈ Finset.univ.erase s := hY haY
    have hsub_or : req G s X + req G s Y ≤ req G s (X ∩ Y) + req G s (X ∪ Y) ∨
        req G s X + req G s Y ≤ req G s (X \ Y) + req G s (Y \ X) := by
      by_cases hxY : x ∈ Y <;> by_cases hyY : y ∈ Y <;>
        by_cases haX : a ∈ X <;> by_cases hbX : b ∈ X
      · -- x ∈ X∩Y, y ∈ Y\X, a ∈ X∩Y, b ∈ X\Y
        right
        have h1 : req G s X ≤ req G s (Y \ X) := by
          rw [← hxy, mgLocalEdgeConn_comm]
          exact mgLocalEdgeConn_le_req (Finset.mem_sdiff.2 ⟨hyY, hyX⟩)
            (Finset.mem_sdiff.2 ⟨hxV, fun h ↦ (Finset.mem_sdiff.1 h).2 hxX⟩)
        have h2 : req G s Y ≤ req G s (X \ Y) := by
          rw [← hab, mgLocalEdgeConn_comm]
          exact mgLocalEdgeConn_le_req (Finset.mem_sdiff.2 ⟨hbX, hbY⟩)
            (Finset.mem_sdiff.2 ⟨haV, fun h ↦ (Finset.mem_sdiff.1 h).2 haY⟩)
        omega
      · -- x ∈ X∩Y, y ∈ Y\X, a ∈ X∩Y, b ∉ X∪Y
        left
        have h1 : req G s X ≤ req G s (X ∩ Y) := by
          rw [← hxy]
          exact mgLocalEdgeConn_le_req (Finset.mem_inter.2 ⟨hxX, hxY⟩)
            (Finset.mem_sdiff.2 ⟨hyV, fun h ↦ hyX (Finset.mem_inter.1 h).1⟩)
        have h2 : req G s Y ≤ req G s (X ∪ Y) := by
          rw [← hab]
          exact mgLocalEdgeConn_le_req (Finset.mem_union_right X haY)
            (Finset.mem_sdiff.2 ⟨hbV, fun h ↦ (Finset.mem_union.1 h).elim hbX hbY⟩)
        omega
      · -- x ∈ X∩Y, y ∈ Y\X, a ∈ Y\X, b ∈ X\Y
        right
        have h1 : req G s X ≤ req G s (Y \ X) := by
          rw [← hxy, mgLocalEdgeConn_comm]
          exact mgLocalEdgeConn_le_req (Finset.mem_sdiff.2 ⟨hyY, hyX⟩)
            (Finset.mem_sdiff.2 ⟨hxV, fun h ↦ (Finset.mem_sdiff.1 h).2 hxX⟩)
        have h2 : req G s Y ≤ req G s (X \ Y) := by
          rw [← hab, mgLocalEdgeConn_comm]
          exact mgLocalEdgeConn_le_req (Finset.mem_sdiff.2 ⟨hbX, hbY⟩)
            (Finset.mem_sdiff.2 ⟨haV, fun h ↦ (Finset.mem_sdiff.1 h).2 haY⟩)
        omega
      · -- x ∈ X∩Y, y ∈ Y\X, a ∈ Y\X, b ∉ X∪Y
        left
        have h1 : req G s X ≤ req G s (X ∩ Y) := by
          rw [← hxy]
          exact mgLocalEdgeConn_le_req (Finset.mem_inter.2 ⟨hxX, hxY⟩)
            (Finset.mem_sdiff.2 ⟨hyV, fun h ↦ hyX (Finset.mem_inter.1 h).1⟩)
        have h2 : req G s Y ≤ req G s (X ∪ Y) := by
          rw [← hab]
          exact mgLocalEdgeConn_le_req (Finset.mem_union_right X haY)
            (Finset.mem_sdiff.2 ⟨hbV, fun h ↦ (Finset.mem_union.1 h).elim hbX hbY⟩)
        omega
      · -- x ∈ X∩Y, y ∉ X∪Y, a ∈ X∩Y, b ∈ X\Y
        left
        have h1 : req G s X ≤ req G s (X ∪ Y) := by
          rw [← hxy]
          exact mgLocalEdgeConn_le_req (Finset.mem_union_left Y hxX)
            (Finset.mem_sdiff.2 ⟨hyV, fun h ↦ (Finset.mem_union.1 h).elim hyX hyY⟩)
        have h2 : req G s Y ≤ req G s (X ∩ Y) := by
          rw [← hab]
          exact mgLocalEdgeConn_le_req (Finset.mem_inter.2 ⟨haX, haY⟩)
            (Finset.mem_sdiff.2 ⟨hbV, fun h ↦ hbY (Finset.mem_inter.1 h).2⟩)
        omega
      · -- x ∈ X∩Y, y ∉ X∪Y, a ∈ X∩Y, b ∉ X∪Y
        left
        have h1 : req G s X ≤ req G s (X ∩ Y) := by
          rw [← hxy]
          exact mgLocalEdgeConn_le_req (Finset.mem_inter.2 ⟨hxX, hxY⟩)
            (Finset.mem_sdiff.2 ⟨hyV, fun h ↦ hyX (Finset.mem_inter.1 h).1⟩)
        have h2 : req G s Y ≤ req G s (X ∪ Y) := by
          rw [← hab]
          exact mgLocalEdgeConn_le_req (Finset.mem_union_right X haY)
            (Finset.mem_sdiff.2 ⟨hbV, fun h ↦ (Finset.mem_union.1 h).elim hbX hbY⟩)
        omega
      · -- x ∈ X∩Y, y ∉ X∪Y, a ∈ Y\X, b ∈ X\Y (the (1, 0, 0, 1) case)
        have hX1 : req G s X ≤ req G s (X ∩ Y) := by
          rw [← hxy]
          exact mgLocalEdgeConn_le_req (Finset.mem_inter.2 ⟨hxX, hxY⟩)
            (Finset.mem_sdiff.2 ⟨hyV, fun h ↦ hyX (Finset.mem_inter.1 h).1⟩)
        have hX2 : req G s X ≤ req G s (X ∪ Y) := by
          rw [← hxy]
          exact mgLocalEdgeConn_le_req (Finset.mem_union_left Y hxX)
            (Finset.mem_sdiff.2 ⟨hyV, fun h ↦ (Finset.mem_union.1 h).elim hyX hyY⟩)
        have hY1 : req G s Y ≤ req G s (X \ Y) := by
          rw [← hab, mgLocalEdgeConn_comm]
          exact mgLocalEdgeConn_le_req (Finset.mem_sdiff.2 ⟨hbX, hbY⟩)
            (Finset.mem_sdiff.2 ⟨haV, fun h ↦ haX (Finset.mem_sdiff.1 h).1⟩)
        have hY2 : req G s Y ≤ req G s (Y \ X) := by
          rw [← hab]
          exact mgLocalEdgeConn_le_req (Finset.mem_sdiff.2 ⟨haY, haX⟩)
            (Finset.mem_sdiff.2 ⟨hbV, fun h ↦ hbY (Finset.mem_sdiff.1 h).1⟩)
        by_cases hcmp : req G s Y ≤ req G s X
        · left; omega
        · right; omega
      · -- x ∈ X∩Y, y ∉ X∪Y, a ∈ Y\X, b ∉ X∪Y
        left
        have h1 : req G s X ≤ req G s (X ∩ Y) := by
          rw [← hxy]
          exact mgLocalEdgeConn_le_req (Finset.mem_inter.2 ⟨hxX, hxY⟩)
            (Finset.mem_sdiff.2 ⟨hyV, fun h ↦ hyX (Finset.mem_inter.1 h).1⟩)
        have h2 : req G s Y ≤ req G s (X ∪ Y) := by
          rw [← hab]
          exact mgLocalEdgeConn_le_req (Finset.mem_union_right X haY)
            (Finset.mem_sdiff.2 ⟨hbV, fun h ↦ (Finset.mem_union.1 h).elim hbX hbY⟩)
        omega
      · -- x ∈ X\Y, y ∈ Y\X, a ∈ X∩Y, b ∈ X\Y
        right
        have h1 : req G s X ≤ req G s (Y \ X) := by
          rw [← hxy, mgLocalEdgeConn_comm]
          exact mgLocalEdgeConn_le_req (Finset.mem_sdiff.2 ⟨hyY, hyX⟩)
            (Finset.mem_sdiff.2 ⟨hxV, fun h ↦ hxY (Finset.mem_sdiff.1 h).1⟩)
        have h2 : req G s Y ≤ req G s (X \ Y) := by
          rw [← hab, mgLocalEdgeConn_comm]
          exact mgLocalEdgeConn_le_req (Finset.mem_sdiff.2 ⟨hbX, hbY⟩)
            (Finset.mem_sdiff.2 ⟨haV, fun h ↦ (Finset.mem_sdiff.1 h).2 haY⟩)
        omega
      · -- x ∈ X\Y, y ∈ Y\X, a ∈ X∩Y, b ∉ X∪Y (the (0, 1, 1, 0) case)
        have hX1 : req G s X ≤ req G s (X \ Y) := by
          rw [← hxy]
          exact mgLocalEdgeConn_le_req (Finset.mem_sdiff.2 ⟨hxX, hxY⟩)
            (Finset.mem_sdiff.2 ⟨hyV, fun h ↦ hyX (Finset.mem_sdiff.1 h).1⟩)
        have hX2 : req G s X ≤ req G s (Y \ X) := by
          rw [← hxy, mgLocalEdgeConn_comm]
          exact mgLocalEdgeConn_le_req (Finset.mem_sdiff.2 ⟨hyY, hyX⟩)
            (Finset.mem_sdiff.2 ⟨hxV, fun h ↦ hxY (Finset.mem_sdiff.1 h).1⟩)
        have hY1 : req G s Y ≤ req G s (X ∩ Y) := by
          rw [← hab]
          exact mgLocalEdgeConn_le_req (Finset.mem_inter.2 ⟨haX, haY⟩)
            (Finset.mem_sdiff.2 ⟨hbV, fun h ↦ hbY (Finset.mem_inter.1 h).2⟩)
        have hY2 : req G s Y ≤ req G s (X ∪ Y) := by
          rw [← hab]
          exact mgLocalEdgeConn_le_req (Finset.mem_union_right X haY)
            (Finset.mem_sdiff.2 ⟨hbV, fun h ↦ (Finset.mem_union.1 h).elim hbX hbY⟩)
        by_cases hcmp : req G s X ≤ req G s Y
        · left; omega
        · right; omega
      · -- x ∈ X\Y, y ∈ Y\X, a ∈ Y\X, b ∈ X\Y
        right
        have h1 : req G s X ≤ req G s (X \ Y) := by
          rw [← hxy]
          exact mgLocalEdgeConn_le_req (Finset.mem_sdiff.2 ⟨hxX, hxY⟩)
            (Finset.mem_sdiff.2 ⟨hyV, fun h ↦ hyX (Finset.mem_sdiff.1 h).1⟩)
        have h2 : req G s Y ≤ req G s (Y \ X) := by
          rw [← hab]
          exact mgLocalEdgeConn_le_req (Finset.mem_sdiff.2 ⟨haY, haX⟩)
            (Finset.mem_sdiff.2 ⟨hbV, fun h ↦ hbY (Finset.mem_sdiff.1 h).1⟩)
        omega
      · -- x ∈ X\Y, y ∈ Y\X, a ∈ Y\X, b ∉ X∪Y
        right
        have h1 : req G s X ≤ req G s (X \ Y) := by
          rw [← hxy]
          exact mgLocalEdgeConn_le_req (Finset.mem_sdiff.2 ⟨hxX, hxY⟩)
            (Finset.mem_sdiff.2 ⟨hyV, fun h ↦ hyX (Finset.mem_sdiff.1 h).1⟩)
        have h2 : req G s Y ≤ req G s (Y \ X) := by
          rw [← hab]
          exact mgLocalEdgeConn_le_req (Finset.mem_sdiff.2 ⟨haY, haX⟩)
            (Finset.mem_sdiff.2 ⟨hbV, fun h ↦ hbY (Finset.mem_sdiff.1 h).1⟩)
        omega
      · -- x ∈ X\Y, y ∉ X∪Y, a ∈ X∩Y, b ∈ X\Y
        left
        have h1 : req G s X ≤ req G s (X ∪ Y) := by
          rw [← hxy]
          exact mgLocalEdgeConn_le_req (Finset.mem_union_left Y hxX)
            (Finset.mem_sdiff.2 ⟨hyV, fun h ↦ (Finset.mem_union.1 h).elim hyX hyY⟩)
        have h2 : req G s Y ≤ req G s (X ∩ Y) := by
          rw [← hab]
          exact mgLocalEdgeConn_le_req (Finset.mem_inter.2 ⟨haX, haY⟩)
            (Finset.mem_sdiff.2 ⟨hbV, fun h ↦ hbY (Finset.mem_inter.1 h).2⟩)
        omega
      · -- x ∈ X\Y, y ∉ X∪Y, a ∈ X∩Y, b ∉ X∪Y
        left
        have h1 : req G s X ≤ req G s (X ∪ Y) := by
          rw [← hxy]
          exact mgLocalEdgeConn_le_req (Finset.mem_union_left Y hxX)
            (Finset.mem_sdiff.2 ⟨hyV, fun h ↦ (Finset.mem_union.1 h).elim hyX hyY⟩)
        have h2 : req G s Y ≤ req G s (X ∩ Y) := by
          rw [← hab]
          exact mgLocalEdgeConn_le_req (Finset.mem_inter.2 ⟨haX, haY⟩)
            (Finset.mem_sdiff.2 ⟨hbV, fun h ↦ hbY (Finset.mem_inter.1 h).2⟩)
        omega
      · -- x ∈ X\Y, y ∉ X∪Y, a ∈ Y\X, b ∈ X\Y
        right
        have h1 : req G s X ≤ req G s (X \ Y) := by
          rw [← hxy]
          exact mgLocalEdgeConn_le_req (Finset.mem_sdiff.2 ⟨hxX, hxY⟩)
            (Finset.mem_sdiff.2 ⟨hyV, fun h ↦ hyX (Finset.mem_sdiff.1 h).1⟩)
        have h2 : req G s Y ≤ req G s (Y \ X) := by
          rw [← hab]
          exact mgLocalEdgeConn_le_req (Finset.mem_sdiff.2 ⟨haY, haX⟩)
            (Finset.mem_sdiff.2 ⟨hbV, fun h ↦ hbY (Finset.mem_sdiff.1 h).1⟩)
        omega
      · -- x ∈ X\Y, y ∉ X∪Y, a ∈ Y\X, b ∉ X∪Y
        right
        have h1 : req G s X ≤ req G s (X \ Y) := by
          rw [← hxy]
          exact mgLocalEdgeConn_le_req (Finset.mem_sdiff.2 ⟨hxX, hxY⟩)
            (Finset.mem_sdiff.2 ⟨hyV, fun h ↦ hyX (Finset.mem_sdiff.1 h).1⟩)
        have h2 : req G s Y ≤ req G s (Y \ X) := by
          rw [← hab]
          exact mgLocalEdgeConn_le_req (Finset.mem_sdiff.2 ⟨haY, haX⟩)
            (Finset.mem_sdiff.2 ⟨hbV, fun h ↦ hbY (Finset.mem_sdiff.1 h).1⟩)
        omega
    exact hsub_or.imp (fun h ↦ ⟨hU, h⟩) id

/-- Surplus `s(X) = d_G(X) - R(X)`. -/
private noncomputable def surplus (G : Multigraph V E) (s : V) (X : Finset V) : ℕ :=
  mgCutSize G X - req G s X

/-- A nonempty proper subset `X ⊂ V \ {s}`. -/
private def IsProperSub (s : V) (X : Finset V) : Prop :=
  X ⊆ Finset.univ.erase s ∧ X.Nonempty ∧ X ≠ Finset.univ.erase s

private lemma isProperSub_sdiff_nonempty {s : V} {X : Finset V} (h : IsProperSub s X) :
    ((Finset.univ.erase s) \ X).Nonempty := by
  rw [Finset.sdiff_nonempty]
  intro hsub
  exact h.2.2 (Finset.Subset.antisymm h.1 hsub)

private lemma surplus_add_req (G : Multigraph V E) (s : V) (X : Finset V) :
    surplus G s X + req G s X = mgCutSize G X :=
  Nat.sub_add_cancel req_le_mgCutSize

private lemma surplus_sdiff_self {G : Multigraph V E} (hloop : G.IsLoopless) (s : V)
    {X : Finset V} (hX : X ⊆ Finset.univ.erase s) :
    surplus G s X + G.vertexDegree s =
      surplus G s ((Finset.univ.erase s) \ X) + 2 * es G s X := by
  have h1 := mgCutSize_sdiff_self_compl hloop s hX
  have h2 := req_sdiff_self (G := G) hX
  have h3 := surplus_add_req G s X
  have h4 := surplus_add_req G s ((Finset.univ.erase s) \ X)
  omega

private lemma surplus_uncrossing (G : Multigraph V E) {s : V} {X Y : Finset V}
    (hX : IsProperSub s X) (hY : IsProperSub s Y) :
    (X ∪ Y ≠ Finset.univ.erase s ∧
      surplus G s (X ∩ Y) + surplus G s (X ∪ Y) + 2 * #(mgCrossEdges G (X \ Y) (Y \ X)) ≤
        surplus G s X + surplus G s Y) ∨
    surplus G s (X \ Y) + surplus G s (Y \ X) +
        2 * #(mgCrossEdges G (X ∩ Y) (X ∪ Y)ᶜ) ≤
      surplus G s X + surplus G s Y := by
  have hsub := mgCutSize_add_eq_inter_add_union_add G X Y
  have hpos := mgCutSize_add_eq_sdiff_add_sdiff_add G X Y
  have h1 := surplus_add_req G s X; have h2 := surplus_add_req G s Y
  have h3 := surplus_add_req G s (X ∩ Y); have h4 := surplus_add_req G s (X ∪ Y)
  have h5 := surplus_add_req G s (X \ Y); have h6 := surplus_add_req G s (Y \ X)
  rcases req_uncrossing G hX.1 hY.1 hX.2.1 (isProperSub_sdiff_nonempty hX)
      hY.2.1 (isProperSub_sdiff_nonempty hY) with ⟨hU, hr⟩ | hr
  · left; exact ⟨hU, by omega⟩
  · right; omega

/-- A subset `X` is *dangerous* if `X` is a nonempty proper subset of `V \ {s}` with
`surplus G s X ≤ 1`. -/
private def IsDangerous (G : Multigraph V E) (s : V) (X : Finset V) : Prop :=
  IsProperSub s X ∧ surplus G s X ≤ 1

/-- A subset `X` is *tight* if `X` is a nonempty proper subset of `V \ {s}` with
`surplus G s X = 0`. -/
private def IsTight (G : Multigraph V E) (s : V) (X : Finset V) : Prop :=
  IsProperSub s X ∧ surplus G s X = 0

/-- An inclusion-maximal dangerous set meeting the neighborhood of `s`. -/
private def IsMaxDangerous (G : Multigraph V E) (s : V) (X : Finset V) : Prop :=
  IsDangerous G s X ∧ 1 ≤ es G s X ∧ ∀ Y : Finset V, IsDangerous G s Y → X ⊆ Y → Y = X

private lemma exists_maxDangerous_superset {G : Multigraph V E} {s : V} {X : Finset V}
    (hX : IsDangerous G s X) (hes : 1 ≤ es G s X) :
    ∃ M : Finset V, IsMaxDangerous G s M ∧ X ⊆ M := by
  classical
  let F : Finset (Finset V) :=
    (Finset.univ.erase s).powerset.filter fun Y ↦ IsDangerous G s Y ∧ X ⊆ Y
  have hXF : X ∈ F := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hX.1.1, hX, Finset.Subset.rfl⟩
  obtain ⟨M, hMF, hmax⟩ := F.exists_max_image Finset.card ⟨X, hXF⟩
  rcases Finset.mem_filter.1 hMF with ⟨_, hMD, hXM⟩
  refine ⟨M, ⟨hMD, hes.trans (es_mono hXM), fun Y hYD hMY ↦ ?_⟩, hXM⟩
  have hYF : Y ∈ F :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hYD.1.1, hYD, hXM.trans hMY⟩
  exact (Finset.eq_of_subset_of_card_le hMY (hmax Y hYF)).symm

private lemma surplus_union_ge_two_of_no_cross {G : Multigraph V E} {s : V}
    (hcut : ∀ e : E, s ∈ G.ends e → ¬ IsMgCutEdge G e)
    {A B : Finset V} (hA : A ⊆ Finset.univ.erase s) (hB : B ⊆ Finset.univ.erase s)
    (hAB : Disjoint A B) (hcross : mgCrossEdges G A B = ∅)
    (heA : 1 ≤ es G s A) (heB : 1 ≤ es G s B) :
    2 ≤ surplus G s (A ∪ B) := by
  have hdA := mgCutSize_ge_two_of_es_pos hcut hA heA
  have hdB := mgCutSize_ge_two_of_es_pos hcut hB heB
  have hadd := mgCutSize_union_of_disjoint_of_no_cross G hAB hcross
  have hreq := req_union_le_max (G := G) (s := s) (A := A) (B := B)
  have hrA : req G s A ≤ mgCutSize G A := req_le_mgCutSize
  have hrB : req G s B ≤ mgCutSize G B := req_le_mgCutSize
  have hsu := surplus_add_req G s (A ∪ B)
  omega

/-- If no dangerous set contains both `u` and `v`, splitting off `(e₁, e₂)` preserves all local
edge-connectivities among vertices other than `s`. -/
private lemma preserves_of_no_dangerous {G : Multigraph V E} {s u v : V} {e₁ e₂ : E}
    (hne : e₁ ≠ e₂) (h₁ : G.IsLink e₁ s u) (h₂ : G.IsLink e₂ s v)
    (hno : ∀ X : Finset V, IsDangerous G s X → ¬ (u ∈ X ∧ v ∈ X)) :
    ∀ x y : V, x ≠ s → y ≠ s → x ≠ y →
      mgLocalEdgeConn (splitOffMultigraph G e₁ e₂ u v) x y = mgLocalEdgeConn G x y := by
  intro x y hxs hys hxy
  let G' := splitOffMultigraph G e₁ e₂ u v
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hxS, hyS, hSc⟩ := exists_mgCutSize_eq_mgLocalEdgeConn G hxy
    by_cases hsS : s ∈ S
    · have hxC : x ∉ Sᶜ := by simp [hxS]
      have hyC : y ∈ Sᶜ := by simp [hyS]
      have hsC : s ∉ Sᶜ := by simp [hsS]
      have hcut' := splitOffMultigraph_mgCutSize hne h₁ h₂ hsC
      have hle : mgLocalEdgeConn G' y x ≤ mgCutSize G' Sᶜ :=
        mgLocalEdgeConn_le_mgCutSize hyC hxC
      rw [mgLocalEdgeConn_comm, hcut', mgCutSize_compl, hSc] at hle
      change mgLocalEdgeConn G' x y ≤ _
      split_ifs at hle <;> omega
    · have hcut' := splitOffMultigraph_mgCutSize hne h₁ h₂ hsS
      have hle : mgLocalEdgeConn G' x y ≤ mgCutSize G' S :=
        mgLocalEdgeConn_le_mgCutSize hxS hyS
      rw [hcut', hSc] at hle
      change mgLocalEdgeConn G' x y ≤ _
      split_ifs at hle <;> omega
  · obtain ⟨S, hxS, hyS, hSc⟩ := exists_mgCutSize_eq_mgLocalEdgeConn G' hxy
    have hstep : ∀ T : Finset V, x ∈ T → y ∉ T → s ∉ T →
        mgLocalEdgeConn G x y ≤ mgCutSize G' T := by
      intro T hxT hyT hsT
      have hTsub : T ⊆ Finset.univ.erase s :=
        fun w hw ↦ Finset.mem_erase.2 ⟨fun hws ↦ hsT (hws ▸ hw), Finset.mem_univ w⟩
      have hTprop : IsProperSub s T :=
        ⟨hTsub, ⟨x, hxT⟩, fun heq ↦ hyT (heq ▸ Finset.mem_erase.2 ⟨hys, Finset.mem_univ y⟩)⟩
      have hreq : mgLocalEdgeConn G x y ≤ req G s T :=
        mgLocalEdgeConn_le_req hxT
          (Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hys, Finset.mem_univ y⟩, hyT⟩)
      rw [splitOffMultigraph_mgCutSize hne h₁ h₂ hsT]
      split_ifs with huv
      · have hnd : ¬ IsDangerous G s T := fun hd ↦ hno T hd huv
        have hge2 : 2 ≤ surplus G s T := by
          by_contra hlt; exact hnd ⟨hTprop, by omega⟩
        have hsu := surplus_add_req G s T
        omega
      · exact mgLocalEdgeConn_le_mgCutSize hxT hyT
    by_cases hsS : s ∈ S
    · have hstep' : ∀ T : Finset V, y ∈ T → x ∉ T → s ∉ T →
          mgLocalEdgeConn G y x ≤ mgCutSize G' T := by
        intro T hyT hxT hsT
        have hTsub : T ⊆ Finset.univ.erase s :=
          fun w hw ↦ Finset.mem_erase.2 ⟨fun hws ↦ hsT (hws ▸ hw), Finset.mem_univ w⟩
        have hTprop : IsProperSub s T :=
          ⟨hTsub, ⟨y, hyT⟩, fun heq ↦ hxT (heq ▸ Finset.mem_erase.2 ⟨hxs, Finset.mem_univ x⟩)⟩
        have hreq : mgLocalEdgeConn G y x ≤ req G s T :=
          mgLocalEdgeConn_le_req hyT
            (Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hxs, Finset.mem_univ x⟩, hxT⟩)
        rw [splitOffMultigraph_mgCutSize hne h₁ h₂ hsT]
        split_ifs with huv
        · have hnd : ¬ IsDangerous G s T := fun hd ↦ hno T hd huv
          have hge2 : 2 ≤ surplus G s T := by
            by_contra hlt; exact hnd ⟨hTprop, by omega⟩
          have hsu := surplus_add_req G s T
          omega
        · exact mgLocalEdgeConn_le_mgCutSize hyT hxT
      rw [mgLocalEdgeConn_comm, ← hSc, ← mgCutSize_compl]
      exact hstep' Sᶜ (by simp [hyS]) (by simp [hxS]) (by simp [hsS])
    · rw [← hSc]; exact hstep S hxS hyS hsS

/-- Two-set classification for distinct maximal dangerous sets sharing a neighbor of `s`. -/
private lemma two_set_classification {G : Multigraph V E} {s : V} {X Y : Finset V}
    (hX : IsMaxDangerous G s X) (hY : IsMaxDangerous G s Y)
    (hXY : X ≠ Y) (hesI : 1 ≤ es G s (X ∩ Y)) :
    (es G s (X ∩ Y) = 1 ∧ surplus G s X = 1 ∧ surplus G s Y = 1 ∧
      surplus G s (X \ Y) = 0 ∧ surplus G s (Y \ X) = 0 ∧
      mgCrossEdges G (X ∩ Y) ((Finset.univ.erase s) \ (X ∪ Y)) = ∅) ∨
    (X ∪ Y ≠ Finset.univ.erase s ∧ surplus G s X = 1 ∧ surplus G s Y = 1 ∧
      surplus G s (X ∩ Y) = 0 ∧ surplus G s (X ∪ Y) = 2 ∧
      mgCrossEdges G (X \ Y) (Y \ X) = ∅) := by
  classical
  have hXsub : ¬ X ⊆ Y := fun h ↦ hXY (hX.2.2 Y hY.1 h).symm
  have hYsub : ¬ Y ⊆ X := fun h ↦ hXY (hY.2.2 X hX.1 h)
  rcases surplus_uncrossing G hX.1.1 hY.1.1 with ⟨hU, hsub⟩ | hpos
  · right
    have hUprop : IsProperSub s (X ∪ Y) :=
      ⟨Finset.union_subset hX.1.1.1 hY.1.1.1, hX.1.1.2.1.mono Finset.subset_union_left, hU⟩
    have hUnd : ¬ IsDangerous G s (X ∪ Y) := fun hD ↦ by
      have heq := hX.2.2 (X ∪ Y) hD Finset.subset_union_left
      exact hYsub (heq ▸ Finset.subset_union_right)
    have hUge2 : 2 ≤ surplus G s (X ∪ Y) := by
      by_contra hlt; exact hUnd ⟨hUprop, by omega⟩
    have hXle := hX.1.2; have hYle := hY.1.2
    have hc0 : #(mgCrossEdges G (X \ Y) (Y \ X)) = 0 := by omega
    exact ⟨hU, by omega, by omega, by omega, by omega, Finset.card_eq_zero.1 hc0⟩
  · left
    have hsU : s ∉ X ∪ Y := fun h ↦ by
      rcases Finset.mem_union.1 h with h1 | h2
      · exact (Finset.mem_erase.1 (hX.1.1.1 h1)).1 rfl
      · exact (Finset.mem_erase.1 (hY.1.1.1 h2)).1 rfl
    have hcle : es G s (X ∩ Y) + #(mgCrossEdges G (X ∩ Y) ((Finset.univ.erase s) \ (X ∪ Y))) ≤
        #(mgCrossEdges G (X ∩ Y) (X ∪ Y)ᶜ) := by
      have hdisj :
          Disjoint (sEdges G s (X ∩ Y))
            (mgCrossEdges G (X ∩ Y) ((Finset.univ.erase s) \ (X ∪ Y))) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        obtain ⟨v, hv, hlv⟩ := mem_sEdges_iff.1 he1
        obtain ⟨a, ha, b, hb, hlab⟩ := mem_mgCrossEdges_iff.1 he2
        have hsI : s ∉ X ∩ Y := fun h ↦ hsU (Finset.mem_union_left Y (Finset.mem_inter.1 h).1)
        have hsb : b ≠ s := (Finset.mem_erase.1 (Finset.mem_sdiff.1 hb).1).1
        have heq : s(s, v) = s(a, b) := hlv.ends_eq.symm.trans hlab.ends_eq
        rcases Sym2.eq_iff.1 heq with ⟨hsa, _⟩ | ⟨hsb', _⟩
        · exact hsI (hsa ▸ ha)
        · exact hsb hsb'.symm
      rw [es, ← Finset.card_union_of_disjoint hdisj]
      refine Finset.card_le_card fun e he ↦ ?_
      rcases Finset.mem_union.1 he with h1 | h2
      · obtain ⟨v, hv, hlv⟩ := mem_sEdges_iff.1 h1
        exact mem_mgCrossEdges_iff.2 ⟨v, hv, s, Finset.mem_compl.2 hsU, hlv.symm⟩
      · obtain ⟨a, ha, b, hb, hlab⟩ := mem_mgCrossEdges_iff.1 h2
        exact mem_mgCrossEdges_iff.2 ⟨a, ha, b, Finset.mem_compl.2 (Finset.mem_sdiff.1 hb).2, hlab⟩
    have hXle := hX.1.2; have hYle := hY.1.2
    have hzero : #(mgCrossEdges G (X ∩ Y) ((Finset.univ.erase s) \ (X ∪ Y))) = 0 := by omega
    exact ⟨by omega, by omega, by omega, by omega, by omega, Finset.card_eq_zero.1 hzero⟩

/-- Tight absorption: any tight set sharing a neighbor of `s` with a maximal dangerous set `Z`
lies inside `Z`. -/
private lemma tight_subset_maxDangerous {G : Multigraph V E} {s : V} {W Z : Finset V}
    (hW : IsTight G s W) (hZ : IsMaxDangerous G s Z) (hesI : 1 ≤ es G s (W ∩ Z)) :
    W ⊆ Z := by
  by_contra hWsub
  have hsU : s ∉ W ∪ Z := fun h ↦ by
    rcases Finset.mem_union.1 h with h1 | h2
    · exact (Finset.mem_erase.1 (hW.1.1 h1)).1 rfl
    · exact (Finset.mem_erase.1 (hZ.1.1.1 h2)).1 rfl
  rcases surplus_uncrossing G hW.1 hZ.1.1 with ⟨hU, hsub⟩ | hpos
  · have hUprop : IsProperSub s (W ∪ Z) :=
      ⟨Finset.union_subset hW.1.1 hZ.1.1.1, hZ.1.1.2.1.mono Finset.subset_union_right, hU⟩
    have hUD : IsDangerous G s (W ∪ Z) := ⟨hUprop, by have := hW.2; have := hZ.1.2; omega⟩
    have heq := hZ.2.2 (W ∪ Z) hUD Finset.subset_union_right
    exact hWsub (heq ▸ Finset.subset_union_left)
  · have hle := es_le_mgCrossEdges_compl (G := G) (A := W ∩ Z) hsU
    have := hW.2; have := hZ.1.2; omega

/-- Tight union: two tight sets sharing a neighbor of `s` have a tight union. -/
private lemma tight_union_tight {G : Multigraph V E} {s : V} {W₁ W₂ : Finset V}
    (hW₁ : IsTight G s W₁) (hW₂ : IsTight G s W₂) (hesI : 1 ≤ es G s (W₁ ∩ W₂)) :
    IsTight G s (W₁ ∪ W₂) := by
  have hsU : s ∉ W₁ ∪ W₂ := fun h ↦ by
    rcases Finset.mem_union.1 h with h1 | h2
    · exact (Finset.mem_erase.1 (hW₁.1.1 h1)).1 rfl
    · exact (Finset.mem_erase.1 (hW₂.1.1 h2)).1 rfl
  rcases surplus_uncrossing G hW₁.1 hW₂.1 with ⟨hU, hsub⟩ | hpos
  · refine ⟨⟨Finset.union_subset hW₁.1.1 hW₂.1.1,
      hW₁.1.2.1.mono Finset.subset_union_left, hU⟩, ?_⟩
    have := hW₁.2; have := hW₂.2; omega
  · have hle := es_le_mgCrossEdges_compl (G := G) (A := W₁ ∩ W₂) hsU
    have := hW₁.2; have := hW₂.2; omega

private lemma exists_maxTight_superset {G : Multigraph V E} {s : V} {W : Finset V}
    (hW : IsTight G s W) :
    ∃ M : Finset V, IsTight G s M ∧ W ⊆ M ∧
      ∀ T : Finset V, IsTight G s T → M ⊆ T → T = M := by
  classical
  let F : Finset (Finset V) :=
    (Finset.univ.erase s).powerset.filter fun Y ↦ IsTight G s Y ∧ W ⊆ Y
  have hWF : W ∈ F := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hW.1.1, hW, Finset.Subset.rfl⟩
  obtain ⟨M, hMF, hmax⟩ := F.exists_max_image Finset.card ⟨W, hWF⟩
  rcases Finset.mem_filter.1 hMF with ⟨_, hMT, hWM⟩
  refine ⟨M, hMT, hWM, fun T hTT hMTsub ↦ ?_⟩
  have hTF : T ∈ F :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hTT.1.1, hTT, hWM.trans hMTsub⟩
  exact (Finset.eq_of_subset_of_card_le hMTsub (hmax T hTF)).symm

/-- Lemma F (No Type S): distinct maximal dangerous sets `X₁, X₂` with edges from `s` into
`X₁ ∩ X₂`, `X₁ \ X₂`, and `X₂ \ X₁` must satisfy Type P (cannot be Type S). -/
private lemma mader_no_typeS {G : Multigraph V E} {s : V}
    (hloop : G.IsLoopless) (hcut : ∀ e : E, s ∈ G.ends e → ¬ IsMgCutEdge G e)
    (hcover_pair : ∀ u v : V, (∃ e : E, G.IsLink e s u) → (∃ e : E, G.IsLink e s v) →
      u ≠ v → ∃ M : Finset V, IsMaxDangerous G s M ∧ u ∈ M ∧ v ∈ M)
    {X₁ X₂ : Finset V} (hX₁ : IsMaxDangerous G s X₁) (hX₂ : IsMaxDangerous G s X₂)
    (hesI : 1 ≤ es G s (X₁ ∩ X₂)) (hes1 : 1 ≤ es G s (X₁ \ X₂)) (hes2 : 1 ≤ es G s (X₂ \ X₁)) :
    es G s (X₁ ∩ X₂) = 1 ∧ surplus G s (X₁ \ X₂) = 0 ∧ surplus G s (X₂ \ X₁) = 0 ∧
      mgCrossEdges G (X₁ ∩ X₂) ((Finset.univ.erase s) \ (X₁ ∪ X₂)) = ∅ := by
  classical
  have hne : X₁ ≠ X₂ := by
    rintro rfl
    have h0 : es G s (X₁ \ X₁) = 0 := by rw [Finset.sdiff_self]; exact es_empty G s
    omega
  rcases two_set_classification hX₁ hX₂ hne hesI with hP | hS
  · exact ⟨hP.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2⟩
  · exfalso
    rcases hS with ⟨hU, _, _, hI0, hU2, hcross0⟩
    obtain ⟨eu, u, huI, hlu⟩ := es_pos_iff.1 hesI
    obtain ⟨ev1, v₁, hv1, hlv1⟩ := es_pos_iff.1 hes1
    obtain ⟨ev2, v₂, hv2, hlv2⟩ := es_pos_iff.1 hes2
    have hWtight : IsTight G s (X₁ ∩ X₂) :=
      ⟨⟨Finset.inter_subset_left.trans hX₁.1.1.1, ⟨u, huI⟩,
        fun heq ↦ by
          have := hX₁.1.1.2.2
          exact this (Finset.Subset.antisymm hX₁.1.1.1 (heq ▸ Finset.inter_subset_left))⟩, hI0⟩
    obtain ⟨W, hWT, hIW, hWmax⟩ := exists_maxTight_superset hWtight
    have hWX1 : W ⊆ X₁ :=
      tight_subset_maxDangerous hWT hX₁
        (hesI.trans (es_mono (Finset.subset_inter hIW Finset.inter_subset_left)))
    have hWX2 : W ⊆ X₂ :=
      tight_subset_maxDangerous hWT hX₂
        (hesI.trans (es_mono (Finset.subset_inter hIW Finset.inter_subset_right)))
    have hWeq : W = X₁ ∩ X₂ := Finset.Subset.antisymm (Finset.subset_inter hWX1 hWX2) hIW
    have hv12 : v₁ ≠ v₂ := fun h ↦ (Finset.mem_sdiff.1 hv1).2 (h ▸ (Finset.mem_sdiff.1 hv2).1)
    obtain ⟨Z, hZ, hv1Z, hv2Z⟩ := hcover_pair v₁ v₂ ⟨ev1, hlv1⟩ ⟨ev2, hlv2⟩ hv12
    have hesWZ : es G s (W ∩ Z) = 0 := by
      by_contra hpos
      have h1 : 1 ≤ es G s (W ∩ Z) := by omega
      have hWZ : W ⊆ Z := tight_subset_maxDangerous hWT hZ h1
      have hX1Z : X₁ ≠ Z := fun h ↦ (Finset.mem_sdiff.1 hv2).2 (h ▸ hv2Z)
      have hesX1Z : 2 ≤ es G s (X₁ ∩ Z) := by
        have hsub : insert v₁ W ⊆ X₁ ∩ Z :=
          Finset.insert_subset (Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hv1).1, hv1Z⟩)
            (Finset.subset_inter hWX1 hWZ)
        have hdisj : Disjoint (sEdges G s W) (sEdges G s {v₁}) := by
          rw [Finset.disjoint_left]
          intro e heW hev
          obtain ⟨a, haW, hla⟩ := mem_sEdges_iff.1 heW
          obtain ⟨b, hb, hlb⟩ := mem_sEdges_iff.1 hev
          rw [Finset.mem_singleton] at hb
          rw [hb] at hlb
          have heq : s(s, a) = s(s, v₁) := hla.ends_eq.symm.trans hlb.ends_eq
          rcases Sym2.eq_iff.1 heq with ⟨_, rfl⟩ | ⟨_, has⟩
          · exact (Finset.mem_sdiff.1 hv1).2 (Finset.mem_inter.1 (hWeq ▸ haW)).2
          · exact hloop.ne_of_isLink hla has.symm
        have hcard : es G s W + 1 ≤ es G s (insert v₁ W) := by
          have h1v : 1 ≤ es G s {v₁} := es_pos_iff.2 ⟨ev1, v₁, Finset.mem_singleton_self _, hlv1⟩
          have hsub2 : sEdges G s W ∪ sEdges G s {v₁} ⊆ sEdges G s (insert v₁ W) := by
            intro e he
            rcases Finset.mem_union.1 he with h | h
            · obtain ⟨a, ha, hl⟩ := mem_sEdges_iff.1 h
              exact mem_sEdges_iff.2 ⟨a, Finset.mem_insert_of_mem ha, hl⟩
            · obtain ⟨a, ha, hl⟩ := mem_sEdges_iff.1 h
              rw [Finset.mem_singleton] at ha
              rw [ha] at hl
              exact mem_sEdges_iff.2 ⟨v₁, Finset.mem_insert_self _ _, hl⟩
          have hc := Finset.card_le_card hsub2
          rw [Finset.card_union_of_disjoint hdisj] at hc
          change es G s W + es G s {v₁} ≤ es G s (insert v₁ W) at hc
          omega
        have hesW : 1 ≤ es G s W := hWeq.symm ▸ hesI
        exact le_trans (by omega : 2 ≤ es G s W + 1) (hcard.trans (es_mono hsub))
      rcases two_set_classification hX₁ hZ hX1Z (by omega) with hP' | hS'
      · omega
      · have hX1Ztight : IsTight G s (X₁ ∩ Z) :=
          ⟨⟨Finset.inter_subset_left.trans hX₁.1.1.1, ⟨v₁, Finset.mem_inter.2
              ⟨(Finset.mem_sdiff.1 hv1).1, hv1Z⟩⟩,
            fun heq ↦ hX₁.1.1.2.2
              (Finset.Subset.antisymm hX₁.1.1.1 (heq ▸ Finset.inter_subset_left))⟩, hS'.2.2.2.1⟩
        have heq := hWmax (X₁ ∩ Z) hX1Ztight (Finset.subset_inter hWX1 hWZ)
        have hv1W : v₁ ∈ W := heq ▸ Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hv1).1, hv1Z⟩
        exact (Finset.mem_sdiff.1 hv1).2 (Finset.mem_inter.1 (hWeq ▸ hv1W)).2
    have hv1W : v₁ ∉ W := fun h ↦ (Finset.mem_sdiff.1 hv1).2 (Finset.mem_inter.1 (hWeq ▸ h)).2
    have hv2W : v₂ ∉ W := fun h ↦ (Finset.mem_sdiff.1 hv2).2 (Finset.mem_inter.1 (hWeq ▸ h)).1
    have huW : u ∈ W := hWeq.symm ▸ huI
    have huZ : u ∉ Z := fun h ↦ by
      have : 1 ≤ es G s (W ∩ Z) := es_pos_iff.2 ⟨eu, u, Finset.mem_inter.2 ⟨huW, h⟩, hlu⟩
      omega
    let Z' : Finset V := Z \ W
    have hv1Z' : v₁ ∈ Z' := Finset.mem_sdiff.2 ⟨hv1Z, hv1W⟩
    have hv2Z' : v₂ ∈ Z' := Finset.mem_sdiff.2 ⟨hv2Z, hv2W⟩
    have hZ'prop : IsProperSub s Z' :=
      ⟨Finset.sdiff_subset.trans hZ.1.1.1, ⟨v₁, hv1Z'⟩,
        fun heq ↦ by
          have huV : u ∈ Finset.univ.erase s := hWT.1.1 huW
          rw [← heq] at huV
          exact (Finset.mem_sdiff.1 huV).2 huW⟩
    have hZ'sur : surplus G s Z' ≤ 1 := by
      by_cases hWZ : W ∩ Z = ∅
      · have : Z' = Z := Finset.sdiff_eq_self_of_disjoint
          (Finset.disjoint_iff_inter_eq_empty.2 hWZ).symm
        rw [this]; exact hZ.1.2
      · rcases surplus_uncrossing G hWT.1 hZ.1.1 with ⟨hUWZ, hsub⟩ | hpos
        · have hD : IsDangerous G s (W ∪ Z) :=
            ⟨⟨Finset.union_subset hWT.1.1 hZ.1.1.1, hZ.1.1.2.1.mono Finset.subset_union_right,
              hUWZ⟩, by have := hWT.2; have := hZ.1.2; omega⟩
          have heq := hZ.2.2 (W ∪ Z) hD Finset.subset_union_right
          exact False.elim (huZ (heq ▸ Finset.mem_union_left Z huW))
        · change surplus G s (Z \ W) ≤ 1
          have := hWT.2; have := hZ.1.2; omega
    let A := (X₁ \ X₂) ∩ Z'
    let B := (X₂ \ X₁) ∩ Z'
    have hAB_eq : (X₁ ∪ X₂) ∩ Z' = A ∪ B := by
      ext x
      simp only [A, B, Z', hWeq, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      tauto
    have hAB_disj : Disjoint A B :=
      Finset.disjoint_left.2 fun x hxA hxB ↦
        (Finset.mem_sdiff.1 (Finset.mem_inter.1 hxA).1).2
          (Finset.mem_sdiff.1 (Finset.mem_inter.1 hxB).1).1
    have hAB_cross : mgCrossEdges G A B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨a, ha, b, hb, hlab⟩ := mem_mgCrossEdges_iff.1 he
      have : e ∈ mgCrossEdges G (X₁ \ X₂) (X₂ \ X₁) :=
        mem_mgCrossEdges_iff.2 ⟨a, (Finset.mem_inter.1 ha).1, b, (Finset.mem_inter.1 hb).1, hlab⟩
      rw [hcross0] at this
      exact Finset.notMem_empty e this
    have hsur_int : 2 ≤ surplus G s ((X₁ ∪ X₂) ∩ Z') := by
      rw [hAB_eq]
      exact surplus_union_ge_two_of_no_cross hcut
        (Finset.inter_subset_left.trans (Finset.sdiff_subset.trans hX₁.1.1.1))
        (Finset.inter_subset_left.trans (Finset.sdiff_subset.trans hX₂.1.1.1))
        hAB_disj hAB_cross
        (es_pos_iff.2 ⟨ev1, v₁, Finset.mem_inter.2 ⟨hv1, hv1Z'⟩, hlv1⟩)
        (es_pos_iff.2 ⟨ev2, v₂, Finset.mem_inter.2 ⟨hv2, hv2Z'⟩, hlv2⟩)
    have hUprop : IsProperSub s (X₁ ∪ X₂) :=
      ⟨Finset.union_subset hX₁.1.1.1 hX₂.1.1.1, hX₁.1.1.2.1.mono Finset.subset_union_left, hU⟩
    have hesUZ' : 2 ≤ es G s ((X₁ ∪ X₂) ∩ Z') := by
      have hdisj_v : Disjoint (sEdges G s A) (sEdges G s B) := by
        rw [Finset.disjoint_left]
        intro e heA heB
        obtain ⟨a, ha, hla⟩ := mem_sEdges_iff.1 heA
        obtain ⟨b, hb, hlb⟩ := mem_sEdges_iff.1 heB
        have heq : s(s, a) = s(s, b) := hla.ends_eq.symm.trans hlb.ends_eq
        rcases Sym2.eq_iff.1 heq with ⟨_, rfl⟩ | ⟨_, has⟩
        · exact Finset.disjoint_left.1 hAB_disj ha hb
        · exact hloop.ne_of_isLink hla has.symm
      have heA : 1 ≤ es G s A := es_pos_iff.2 ⟨ev1, v₁, Finset.mem_inter.2 ⟨hv1, hv1Z'⟩, hlv1⟩
      have heB : 1 ≤ es G s B := es_pos_iff.2 ⟨ev2, v₂, Finset.mem_inter.2 ⟨hv2, hv2Z'⟩, hlv2⟩
      have hsub : sEdges G s A ∪ sEdges G s B ⊆ sEdges G s ((X₁ ∪ X₂) ∩ Z') := by
        intro e he
        rw [hAB_eq]
        rcases Finset.mem_union.1 he with h | h
        · obtain ⟨a, ha, hl⟩ := mem_sEdges_iff.1 h
          exact mem_sEdges_iff.2 ⟨a, Finset.mem_union_left B ha, hl⟩
        · obtain ⟨b, hb, hl⟩ := mem_sEdges_iff.1 h
          exact mem_sEdges_iff.2 ⟨b, Finset.mem_union_right A hb, hl⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj_v] at hc
      change es G s A + es G s B ≤ es G s ((X₁ ∪ X₂) ∩ Z') at hc
      omega
    rcases surplus_uncrossing G hUprop hZ'prop with ⟨hU3, hsub3⟩ | hpos3
    · have hD3 : IsDangerous G s (X₁ ∪ X₂ ∪ Z') :=
        ⟨⟨Finset.union_subset hUprop.1 hZ'prop.1,
          hX₁.1.1.2.1.mono (Finset.subset_union_left.trans Finset.subset_union_left), hU3⟩,
          by omega⟩
      have heq := hX₁.2.2 (X₁ ∪ X₂ ∪ Z') hD3
        (Finset.subset_union_left.trans Finset.subset_union_left)
      have hv2X1 : v₂ ∈ X₁ :=
        heq ▸ Finset.mem_union_left Z' (Finset.mem_union_right X₁ (Finset.mem_sdiff.1 hv2).1)
      exact (Finset.mem_sdiff.1 hv2).2 hv2X1
    · have hsU3 : s ∉ (X₁ ∪ X₂) ∪ Z' := fun h ↦ by
        rcases Finset.mem_union.1 h with h1 | h2
        · exact (Finset.mem_erase.1 (hUprop.1 h1)).1 rfl
        · exact (Finset.mem_erase.1 (hZ'prop.1 h2)).1 rfl
      have hle := es_le_mgCrossEdges_compl (G := G) (A := (X₁ ∪ X₂) ∩ Z') hsU3
      omega

/-- Core contradiction for Mader's theorem when `4 ≤ deg(s)` and every pair of distinct edges at
`s` is covered by a dangerous set. -/
private lemma mader_core_contradiction {G : Multigraph V E} {s : V}
    (hloop : G.IsLoopless) (hdeg4 : 4 ≤ G.vertexDegree s)
    (hcut : ∀ e : E, s ∈ G.ends e → ¬ IsMgCutEdge G e)
    (hcov : ∀ e₁ e₂ : E, ∀ u v : V, e₁ ≠ e₂ → G.IsLink e₁ s u → G.IsLink e₂ s v →
      ∃ X : Finset V, IsDangerous G s X ∧ u ∈ X ∧ v ∈ X) : False := by
  classical
  let V₀ : Finset V := Finset.univ.erase s
  have hcompl_bound : ∀ X : Finset V, IsDangerous G s X → 2 * es G s X ≤ G.vertexDegree s + 1 := by
    intro X hX
    have := surplus_sdiff_self hloop s hX.1.1
    have := hX.2
    omega
  have hes_miss_two : ∀ X : Finset V, IsDangerous G s X → 2 ≤ es G s (V₀ \ X) := by
    intro X hX
    have hcb := hcompl_bound X hX
    have hsX : s ∉ X := fun h ↦ (Finset.mem_erase.1 (hX.1.1 h)).1 rfl
    have hadd := es_union_add_inter G s X (V₀ \ X) hsX
    have hu : X ∪ (V₀ \ X) = V₀ := Finset.union_sdiff_of_subset hX.1.1
    have hi : X ∩ (V₀ \ X) = ∅ := Finset.inter_sdiff_self X V₀
    rw [hu, hi, es_empty, add_zero, es_univ_erase_eq_degree hloop s] at hadd
    omega
  have hcover_pair : ∀ u v : V, (∃ e : E, G.IsLink e s u) → (∃ e : E, G.IsLink e s v) →
      u ≠ v → ∃ M : Finset V, IsMaxDangerous G s M ∧ u ∈ M ∧ v ∈ M := by
    rintro u v ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ huv
    have hne : e₁ ≠ e₂ := by
      rintro rfl
      have heq : s(s, u) = s(s, v) := h₁.ends_eq.symm.trans h₂.ends_eq
      rcases Sym2.eq_iff.1 heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact huv h
      · exact hloop.ne_of_isLink h₂ h
    obtain ⟨X, hXD, huX, hvX⟩ := hcov e₁ e₂ u v hne h₁ h₂
    obtain ⟨M, hM, hXM⟩ := exists_maxDangerous_superset hXD (es_pos_iff.2 ⟨e₁, u, huX, h₁⟩)
    exact ⟨M, hM, hXM huX, hXM hvX⟩
  have hno_typeS : ∀ X₁ X₂ : Finset V, IsMaxDangerous G s X₁ → IsMaxDangerous G s X₂ →
      1 ≤ es G s (X₁ ∩ X₂) → 1 ≤ es G s (X₁ \ X₂) → 1 ≤ es G s (X₂ \ X₁) →
      es G s (X₁ ∩ X₂) = 1 ∧ surplus G s (X₁ \ X₂) = 0 ∧ surplus G s (X₂ \ X₁) = 0 ∧
        mgCrossEdges G (X₁ ∩ X₂) (V₀ \ (X₁ ∪ X₂)) = ∅ :=
    fun _ _ hX₁ hX₂ hesI hes1 hes2 ↦ mader_no_typeS hloop hcut hcover_pair hX₁ hX₂ hesI hes1 hes2
  have hlemmaB : ∀ W Z : Finset V, IsTight G s W → IsMaxDangerous G s Z →
      1 ≤ es G s (W ∩ Z) → W ⊆ Z :=
    fun _ _ hW hZ hesI ↦ tight_subset_maxDangerous hW hZ hesI
  have hlemmaC : ∀ W₁ W₂ : Finset V, IsTight G s W₁ → IsTight G s W₂ →
      1 ≤ es G s (W₁ ∩ W₂) → IsTight G s (W₁ ∪ W₂) :=
    fun _ _ hW₁ hW₂ hesI ↦ tight_union_tight hW₁ hW₂ hesI
  -- Finale: pick any edge `e₀ = su₀` at `s`.
  have hpos0 : 1 ≤ es G s V₀ := by rw [es_univ_erase_eq_degree hloop s]; omega
  obtain ⟨e₀, u₀, hu₀V, hl₀⟩ := es_pos_iff.1 hpos0
  let N : Finset V := V₀.filter fun v ↦ ∃ e : E, G.IsLink e s v
  have hNs_sub : ∀ X : Finset V, N ⊆ X → es G s X = G.vertexDegree s := by
    intro X hNX
    have hsub : sEdges G s V₀ ⊆ sEdges G s X := fun e he ↦ by
      obtain ⟨v, hv, hl⟩ := mem_sEdges_iff.1 he
      exact mem_sEdges_iff.2 ⟨v, hNX (Finset.mem_filter.2 ⟨hv, e, hl⟩), hl⟩
    have hle1 : G.vertexDegree s ≤ es G s X := by
      rw [← es_univ_erase_eq_degree hloop s]; exact Finset.card_le_card hsub
    have hle2 : es G s X ≤ G.vertexDegree s := by
      rw [← es_univ_erase_eq_degree hloop s]
      refine Finset.card_le_card fun e he ↦ ?_
      obtain ⟨v, _, hl⟩ := mem_sEdges_iff.1 he
      exact mem_sEdges_iff.2 ⟨v, Finset.mem_erase.2 ⟨(hloop.ne_of_isLink hl).symm,
        Finset.mem_univ v⟩, hl⟩
    omega
  -- First, `N` has at least two distinct vertices (otherwise `u₀` has `es({u₀}) = deg(s)`).
  have hN_card2 : ∃ v₀ ∈ N, v₀ ≠ u₀ := by
    by_contra h
    push Not at h
    have hN_eq : N = {u₀} := by
      ext v
      simp only [Finset.mem_singleton]
      exact ⟨h v, fun hv ↦ hv ▸ Finset.mem_filter.2 ⟨hu₀V, e₀, hl₀⟩⟩
    -- Since `deg(s) ≥ 4`, there are two distinct edges incident to `s`, both linked to `u₀`.
    have hc2 : 2 ≤ #(sEdges G s V₀) := by
      change 2 ≤ es G s V₀; rw [es_univ_erase_eq_degree hloop s]; omega
    obtain ⟨ea, hea, eb, heb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < #(sEdges G s V₀))
    obtain ⟨va, hva, hla⟩ := mem_sEdges_iff.1 hea
    obtain ⟨vb, hvb, hlb⟩ := mem_sEdges_iff.1 heb
    have hva' : va = u₀ := h va (Finset.mem_filter.2 ⟨hva, ea, hla⟩)
    have hvb' : vb = u₀ := h vb (Finset.mem_filter.2 ⟨hvb, eb, hlb⟩)
    rw [hva'] at hla
    rw [hvb'] at hlb
    obtain ⟨X, hXD, huX, _⟩ := hcov ea eb u₀ u₀ hab hla hlb
    have hNX : N ⊆ X := by rw [hN_eq]; exact Finset.singleton_subset_iff.2 huX
    have := hNs_sub X hNX
    have := hcompl_bound X hXD
    omega
  -- Build a minimum-cardinality family `ℱ` of maximal dangerous sets containing `u₀` covering `N`.
  let M₀ : Finset (Finset V) :=
    V₀.powerset.filter fun X ↦ IsMaxDangerous G s X ∧ u₀ ∈ X
  have hM₀_cov : ∀ v ∈ N, ∃ X ∈ M₀, v ∈ X := by
    intro v hv
    by_cases hvu : v = u₀
    · rw [hvu]
      obtain ⟨v₀, hv₀N, hv₀u⟩ := hN_card2
      obtain ⟨_, ev₀, hlv₀⟩ := Finset.mem_filter.1 hv₀N
      obtain ⟨X, hXM, huX, _⟩ := hcover_pair u₀ v₀ ⟨e₀, hl₀⟩ ⟨ev₀, hlv₀⟩ hv₀u.symm
      exact ⟨X, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hXM.1.1.1, hXM, huX⟩, huX⟩
    · obtain ⟨_, ev, hlv⟩ := Finset.mem_filter.1 hv
      obtain ⟨X, hXM, huX, hvX⟩ := hcover_pair u₀ v ⟨e₀, hl₀⟩ ⟨ev, hlv⟩ (Ne.symm hvu)
      exact ⟨X, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hXM.1.1.1, hXM, huX⟩, hvX⟩
  let Cov : Finset (Finset (Finset V)) :=
    M₀.powerset.filter fun ℱ ↦ N ⊆ ℱ.biUnion id
  have hM₀_in_Cov : M₀ ∈ Cov := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, fun v hv ↦ ?_⟩
    obtain ⟨X, hXM, hvX⟩ := hM₀_cov v hv
    exact Finset.mem_biUnion.2 ⟨X, hXM, hvX⟩
  obtain ⟨ℱ, hℱCov, hℱmin⟩ := Cov.exists_min_image Finset.card ⟨M₀, hM₀_in_Cov⟩
  rcases Finset.mem_filter.1 hℱCov with ⟨hℱsub, hNcov⟩
  rw [Finset.mem_powerset] at hℱsub
  -- Every member `X ∈ ℱ` has a private neighbor `v ∈ N` not in any other `Y ∈ ℱ`.
  have hprivate : ∀ X ∈ ℱ, ∃ v ∈ N, v ∈ X ∧ ∀ Y ∈ ℱ, Y ≠ X → v ∉ Y := by
    intro X hX
    by_contra h
    push Not at h
    have hcov' : N ⊆ (ℱ.erase X).biUnion id := by
      intro v hv
      obtain ⟨Y, hY, hvY⟩ := Finset.mem_biUnion.1 (hNcov hv)
      by_cases hYX : Y = X
      · subst hYX
        obtain ⟨Z, hZ, hZX, hvZ⟩ := h v hv hvY
        exact Finset.mem_biUnion.2 ⟨Z, Finset.mem_erase.2 ⟨hZX, hZ⟩, hvZ⟩
      · exact Finset.mem_biUnion.2 ⟨Y, Finset.mem_erase.2 ⟨hYX, hY⟩, hvY⟩
    have hmem' : ℱ.erase X ∈ Cov :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ((Finset.erase_subset X ℱ).trans hℱsub), hcov'⟩
    have hle := hℱmin (ℱ.erase X) hmem'
    have hlt := Finset.card_erase_lt_of_mem hX
    omega
  -- `ℱ` has size at least 2 (no single `X ∈ M₀` covers `N`).
  have hℱcard2 : 2 ≤ #ℱ := by
    by_contra hlt
    have hle1 : #ℱ ≤ 1 := by omega
    rcases Finset.card_le_one_iff_subset_singleton.1 hle1 with ⟨X₀, hsub0⟩
    by_cases hX₀ : X₀ ∈ ℱ
    · have hX₀M : IsMaxDangerous G s X₀ := (Finset.mem_filter.1 (hℱsub hX₀)).2.1
      have hNX₀ : N ⊆ X₀ := fun v hv ↦ by
        obtain ⟨Y, hY, hvY⟩ := Finset.mem_biUnion.1 (hNcov hv)
        have hYX := Finset.mem_singleton.1 (hsub0 hY)
        exact hYX ▸ hvY
      have := hNs_sub X₀ hNX₀
      have := hcompl_bound X₀ hX₀M.1
      omega
    · have hℱempty : ℱ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro Y hY
        have hYX := Finset.mem_singleton.1 (hsub0 hY)
        exact hX₀ (hYX ▸ hY)
      have hu₀N : u₀ ∈ N := Finset.mem_filter.2 ⟨hu₀V, e₀, hl₀⟩
      have := hNcov hu₀N
      rw [hℱempty, Finset.biUnion_empty] at this
      exact Finset.notMem_empty u₀ this
  -- Every distinct pair `X, Y ∈ ℱ` satisfies Type P!
  have hpairP : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, X ≠ Y →
      es G s (X ∩ Y) = 1 ∧ surplus G s (X \ Y) = 0 ∧ surplus G s (Y \ X) = 0 ∧
        mgCrossEdges G (X ∩ Y) (V₀ \ (X ∪ Y)) = ∅ := by
    intro X hX Y hY hXY
    have hXM := (Finset.mem_filter.1 (hℱsub hX)).2
    have hYM := (Finset.mem_filter.1 (hℱsub hY)).2
    obtain ⟨vx, hvxN, hvxX, hvxpriv⟩ := hprivate X hX
    obtain ⟨vy, hvyN, hvyY, hvypriv⟩ := hprivate Y hY
    obtain ⟨_, ex, hlx⟩ := Finset.mem_filter.1 hvxN
    obtain ⟨_, ey, hly⟩ := Finset.mem_filter.1 hvyN
    exact hno_typeS X Y hXM.1 hYM.1
      (es_pos_iff.2 ⟨e₀, u₀, Finset.mem_inter.2 ⟨hXM.2, hYM.2⟩, hl₀⟩)
      (es_pos_iff.2 ⟨ex, vx, Finset.mem_sdiff.2 ⟨hvxX, hvxpriv Y hY hXY.symm⟩, hlx⟩)
      (es_pos_iff.2 ⟨ey, vy, Finset.mem_sdiff.2 ⟨hvyY, hvypriv X hX hXY⟩, hly⟩)
  by_cases hcard2 : #ℱ = 2
  · -- Case k = 2: `ℱ = {X₁, X₂}` covers `N`.
    obtain ⟨X₁, X₂, h12, hℱeq⟩ := Finset.card_eq_two.1 hcard2
    have hX₁ : X₁ ∈ ℱ := hℱeq ▸ Finset.mem_insert_self X₁ {X₂}
    have hX₂ : X₂ ∈ ℱ := hℱeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self X₂)
    have hX₁M := (Finset.mem_filter.1 (hℱsub hX₁)).2
    have hX₂M := (Finset.mem_filter.1 (hℱsub hX₂)).2
    obtain ⟨hesI, hsur1, hsur2, _⟩ := hpairP X₁ hX₁ X₂ hX₂ h12
    obtain ⟨v₁, hv1N, hv1X1, hv1priv⟩ := hprivate X₁ hX₁
    obtain ⟨v₂, hv2N, hv2X2, hv2priv⟩ := hprivate X₂ hX₂
    obtain ⟨_, ev1, hlv1⟩ := Finset.mem_filter.1 hv1N
    obtain ⟨_, ev2, hlv2⟩ := Finset.mem_filter.1 hv2N
    have hv1n2 : v₁ ∉ X₂ := hv1priv X₂ hX₂ h12.symm
    have hv2n1 : v₂ ∉ X₁ := hv2priv X₁ hX₁ h12
    have hv12 : v₁ ≠ v₂ := fun h ↦ hv1n2 (h ▸ hv2X2)
    obtain ⟨Z, hZ, hv1Z, hv2Z⟩ := hcover_pair v₁ v₂ ⟨ev1, hlv1⟩ ⟨ev2, hlv2⟩ hv12
    have hT1 : IsTight G s (X₁ \ X₂) :=
      ⟨⟨Finset.sdiff_subset.trans hX₁M.1.1.1.1, ⟨v₁, Finset.mem_sdiff.2 ⟨hv1X1, hv1n2⟩⟩,
        fun heq ↦ by
          have hv2V : v₂ ∈ Finset.univ.erase s := (Finset.mem_filter.1 hv2N).1
          rw [← heq] at hv2V
          exact hv2n1 (Finset.mem_sdiff.1 hv2V).1⟩,
        hsur1⟩
    have hT2 : IsTight G s (X₂ \ X₁) :=
      ⟨⟨Finset.sdiff_subset.trans hX₂M.1.1.1.1, ⟨v₂, Finset.mem_sdiff.2 ⟨hv2X2, hv2n1⟩⟩,
        fun heq ↦ by
          have hv1V : v₁ ∈ Finset.univ.erase s := (Finset.mem_filter.1 hv1N).1
          rw [← heq] at hv1V
          exact hv1n2 (Finset.mem_sdiff.1 hv1V).1⟩,
        hsur2⟩
    have h1Z : X₁ \ X₂ ⊆ Z := hlemmaB (X₁ \ X₂) Z hT1 hZ
      (es_pos_iff.2 ⟨ev1, v₁, Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hv1X1, hv1n2⟩, hv1Z⟩, hlv1⟩)
    have h2Z : X₂ \ X₁ ⊆ Z := hlemmaB (X₂ \ X₁) Z hT2 hZ
      (es_pos_iff.2 ⟨ev2, v₂, Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hv2X2, hv2n1⟩, hv2Z⟩, hlv2⟩)
    have hNU : N ⊆ X₁ ∪ X₂ := by
      intro v hv
      have := hNcov hv
      rw [hℱeq] at this
      simpa using this
    have hesU : es G s (X₁ ∪ X₂) = G.vertexDegree s := hNs_sub (X₁ ∪ X₂) hNU
    have hsX1 : s ∉ X₁ := fun h ↦ (Finset.mem_erase.1 (hX₁M.1.1.1.1 h)).1 rfl
    have hsX2 : s ∉ X₂ := fun h ↦ (Finset.mem_erase.1 (hX₂M.1.1.1.1 h)).1 rfl
    have hpart1 : es G s (X₁ \ X₂) + es G s (X₁ ∩ X₂) = es G s X₁ := by
      have h := es_union_add_inter G s (X₁ \ X₂) (X₁ ∩ X₂)
        (fun hh ↦ hsX1 (Finset.mem_sdiff.1 hh).1)
      have hu : (X₁ \ X₂) ∪ (X₁ ∩ X₂) = X₁ := Finset.sdiff_union_inter X₁ X₂
      have hi : (X₁ \ X₂) ∩ (X₁ ∩ X₂) = ∅ := by ext v; simp
      rw [hu, hi, es_empty, add_zero] at h; exact h.symm
    have hpart2 : es G s (X₂ \ X₁) + es G s (X₁ ∩ X₂) = es G s X₂ := by
      have h := es_union_add_inter G s (X₂ \ X₁) (X₁ ∩ X₂)
        (fun hh ↦ hsX2 (Finset.mem_sdiff.1 hh).1)
      have hu : (X₂ \ X₁) ∪ (X₁ ∩ X₂) = X₂ := by ext v; simp; tauto
      have hi : (X₂ \ X₁) ∩ (X₁ ∩ X₂) = ∅ := by ext v; simp; tauto
      rw [hu, hi, es_empty, add_zero] at h; exact h.symm
    have hun := es_union_add_inter G s X₁ X₂ hsX1
    have hZbig : es G s (X₁ \ X₂) + es G s (X₂ \ X₁) ≤ es G s Z := by
      have hadd := es_union_add_inter G s (X₁ \ X₂) (X₂ \ X₁)
        (fun hh ↦ hsX1 (Finset.mem_sdiff.1 hh).1)
      have hi : (X₁ \ X₂) ∩ (X₂ \ X₁) = ∅ := by ext v; simp
      rw [hi, es_empty, add_zero] at hadd
      rw [← hadd]
      exact es_mono (Finset.union_subset h1Z h2Z)
    have hZb := hcompl_bound Z hZ.1
    omega
  · -- Case k ≥ 3: pick three distinct sets `X₁, X₂, X₃ ∈ ℱ` and exhibit a cut edge at `s`.
    have hge3 : 3 ≤ #ℱ := by omega
    obtain ⟨X₁, hX₁, hrest1⟩ : ∃ X₁ ∈ ℱ, 2 ≤ #(ℱ.erase X₁) := by
      obtain ⟨X₁, hX₁⟩ := Finset.card_pos.1 (by omega : 0 < #ℱ)
      exact ⟨X₁, hX₁, by rw [Finset.card_erase_of_mem hX₁]; omega⟩
    obtain ⟨X₂, hX₂e, hrest2⟩ : ∃ X₂ ∈ ℱ.erase X₁, 1 ≤ #((ℱ.erase X₁).erase X₂) := by
      obtain ⟨X₂, hX₂⟩ := Finset.card_pos.1 (by omega : 0 < #(ℱ.erase X₁))
      exact ⟨X₂, hX₂, by rw [Finset.card_erase_of_mem hX₂]; omega⟩
    obtain ⟨X₃, hX₃e⟩ := Finset.card_pos.1 (by omega : 0 < #((ℱ.erase X₁).erase X₂))
    have hX₂ : X₂ ∈ ℱ := (Finset.mem_erase.1 hX₂e).2
    have h21 : X₂ ≠ X₁ := (Finset.mem_erase.1 hX₂e).1
    have hX₃ : X₃ ∈ ℱ := (Finset.mem_erase.1 (Finset.mem_erase.1 hX₃e).2).2
    have h32 : X₃ ≠ X₂ := (Finset.mem_erase.1 hX₃e).1
    have h31 : X₃ ≠ X₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hX₃e).2).1
    have hX₁M := (Finset.mem_filter.1 (hℱsub hX₁)).2
    have hX₂M := (Finset.mem_filter.1 (hℱsub hX₂)).2
    have hX₃M := (Finset.mem_filter.1 (hℱsub hX₃)).2
    obtain ⟨hes12, h12s1, h12s2, h12cr⟩ := hpairP X₁ hX₁ X₂ hX₂ h21.symm
    obtain ⟨hes13, h13s1, h13s3, h13cr⟩ := hpairP X₁ hX₁ X₃ hX₃ h31.symm
    obtain ⟨hes23, h23s2, h23s3, h23cr⟩ := hpairP X₂ hX₂ X₃ hX₃ h32.symm
    obtain ⟨v₁, hv1N, hv1X1, hv1priv⟩ := hprivate X₁ hX₁
    obtain ⟨v₂, hv2N, hv2X2, hv2priv⟩ := hprivate X₂ hX₂
    obtain ⟨v₃, hv3N, hv3X3, hv3priv⟩ := hprivate X₃ hX₃
    obtain ⟨_, ev1, hlv1⟩ := Finset.mem_filter.1 hv1N
    obtain ⟨_, ev2, hlv2⟩ := Finset.mem_filter.1 hv2N
    obtain ⟨_, ev3, hlv3⟩ := Finset.mem_filter.1 hv3N
    let A := X₁ ∩ X₂ ∩ X₃
    have hu₀A : u₀ ∈ A := Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hX₁M.2, hX₂M.2⟩, hX₃M.2⟩
    have hAsub : A ⊆ V₀ :=
      Finset.inter_subset_left.trans (Finset.inter_subset_left.trans hX₁M.1.1.1.1)
    have hesA : es G s A = 1 := by
      have h1 : 1 ≤ es G s A := es_pos_iff.2 ⟨e₀, u₀, hu₀A, hl₀⟩
      have h2 : es G s A ≤ es G s (X₁ ∩ X₂) := es_mono Finset.inter_subset_left
      omega
    -- Build the three tight sets `Yᵢ = Xᵢ \ A`.
    have hmkY : ∀ X Y Z : Finset V, IsMaxDangerous G s X →
        surplus G s (X \ Y) = 0 → surplus G s (X \ Z) = 0 →
        ∀ v : V, ∀ ev : E, G.IsLink ev s v → v ∈ X → v ∉ Y → v ∉ Z → u₀ ∈ X ∩ Y ∩ Z →
        IsTight G s (X \ (X ∩ Y ∩ Z)) := by
      intro X Y Z hXM hsXY hsXZ v ev hlv hvX hvY hvZ huA
      have hT1 : IsTight G s (X \ Y) :=
        ⟨⟨Finset.sdiff_subset.trans hXM.1.1.1, ⟨v, Finset.mem_sdiff.2 ⟨hvX, hvY⟩⟩,
          fun heq ↦ by
            have hu0 : u₀ ∈ Finset.univ.erase s := hu₀V
            rw [← heq] at hu0
            exact (Finset.mem_sdiff.1 hu0).2 (Finset.mem_inter.1 (Finset.mem_inter.1 huA).1).2⟩,
          hsXY⟩
      have hT2 : IsTight G s (X \ Z) :=
        ⟨⟨Finset.sdiff_subset.trans hXM.1.1.1, ⟨v, Finset.mem_sdiff.2 ⟨hvX, hvZ⟩⟩,
          fun heq ↦ by
            have hu0 : u₀ ∈ Finset.univ.erase s := hu₀V
            rw [← heq] at hu0
            exact (Finset.mem_sdiff.1 hu0).2 (Finset.mem_inter.1 huA).2⟩,
          hsXZ⟩
      have heq : (X \ Y) ∪ (X \ Z) = X \ (X ∩ Y ∩ Z) := by
        ext x; simp [Finset.mem_sdiff, Finset.mem_inter]; tauto
      rw [← heq]
      exact hlemmaC (X \ Y) (X \ Z) hT1 hT2
        (es_pos_iff.2 ⟨ev, v, Finset.mem_inter.2
          ⟨Finset.mem_sdiff.2 ⟨hvX, hvY⟩, Finset.mem_sdiff.2 ⟨hvX, hvZ⟩⟩, hlv⟩)
    have hY1 : IsTight G s (X₁ \ A) := hmkY X₁ X₂ X₃ hX₁M.1 h12s1 h13s1 v₁ ev1 hlv1 hv1X1
      (hv1priv X₂ hX₂ h21) (hv1priv X₃ hX₃ h31) hu₀A
    have hA2 : X₂ ∩ X₁ ∩ X₃ = A := by ext x; simp [A]; tauto
    have hY2 : IsTight G s (X₂ \ A) := hA2 ▸ hmkY X₂ X₁ X₃ hX₂M.1 h12s2 h23s2 v₂ ev2 hlv2 hv2X2
      (hv2priv X₁ hX₁ h21.symm) (hv2priv X₃ hX₃ h32) (hA2.symm ▸ hu₀A)
    have hA3 : X₃ ∩ X₁ ∩ X₂ = A := by ext x; simp [A]; tauto
    have hY3 : IsTight G s (X₃ \ A) := hA3 ▸ hmkY X₃ X₁ X₂ hX₃M.1 h13s3 h23s3 v₃ ev3 hlv3 hv3X3
      (hv3priv X₁ hX₁ h31.symm) (hv3priv X₂ hX₂ h32.symm) (hA3.symm ▸ hu₀A)
    -- Helper: `d_G(A, (Xᵢ ∩ Xⱼ) \ Xₖ) = 0`.
    have hno_B : ∀ X Y : Finset V, IsMaxDangerous G s X → A ⊆ X →
        IsTight G s (X \ A) → IsTight G s (Y \ A) →
        ∀ vx : V, ∀ ex : E, G.IsLink ex s vx → vx ∈ X → vx ∉ A →
        ∀ vy : V, vy ∈ Y → vy ∉ X →
        mgCrossEdges G A ((X \ A) ∩ (Y \ A)) = ∅ := by
      intro X Y hXM hAX hTX hTY vx ex hlx hvxX hvxA vy hvyY hvyX
      have hAY : Disjoint A (X \ A ∪ Y \ A) := by
        rw [Finset.disjoint_left]
        intro x hxA hxU
        rcases Finset.mem_union.1 hxU with h1 | h2
        · exact (Finset.mem_sdiff.1 h1).2 hxA
        · exact (Finset.mem_sdiff.1 h2).2 hxA
      rcases surplus_uncrossing G hTX.1 hTY.1 with ⟨hU, hsub⟩ | hpos
      · exfalso
        have hUT : IsTight G s (X \ A ∪ Y \ A) :=
          ⟨⟨Finset.union_subset hTX.1.1 hTY.1.1, hTX.1.2.1.mono Finset.subset_union_left, hU⟩,
            by have := hTX.2; have := hTY.2; omega⟩
        have hsubX := hlemmaB (X \ A ∪ Y \ A) X hUT hXM
          (es_pos_iff.2 ⟨ex, vx, Finset.mem_inter.2
            ⟨Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hvxX, hvxA⟩), hvxX⟩, hlx⟩)
        have hvyA : vy ∉ A := fun h ↦ hvyX (hAX h)
        exact hvyX (hsubX (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hvyY, hvyA⟩)))
      · have h0 : #(mgCrossEdges G ((X \ A) ∩ (Y \ A)) (X \ A ∪ Y \ A)ᶜ) = 0 := by
          have := hTX.2; have := hTY.2; omega
        have hemp := Finset.card_eq_zero.1 h0
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨a, haA, b, hbI, hlab⟩ := mem_mgCrossEdges_iff.1 he
        have : e ∈ mgCrossEdges G ((X \ A) ∩ (Y \ A)) (X \ A ∪ Y \ A)ᶜ :=
          mem_mgCrossEdges_iff.2
            ⟨b, hbI, a, Finset.mem_compl.2 (Finset.disjoint_left.1 hAY haA), hlab.symm⟩
        rw [hemp] at this
        exact Finset.notMem_empty e this
    have hv1A : v₁ ∉ A :=
      fun h ↦ hv1priv X₂ hX₂ h21 (Finset.mem_inter.1 (Finset.mem_inter.1 h).1).2
    have hv2A : v₂ ∉ A :=
      fun h ↦ hv2priv X₁ hX₁ h21.symm (Finset.mem_inter.1 (Finset.mem_inter.1 h).1).1
    have hAX1 : A ⊆ X₁ := Finset.inter_subset_left.trans Finset.inter_subset_left
    have hAX2 : A ⊆ X₂ := Finset.inter_subset_left.trans Finset.inter_subset_right
    have hB12 := hno_B X₁ X₂ hX₁M.1 hAX1 hY1 hY2 v₁ ev1 hlv1 hv1X1 hv1A v₂ hv2X2
      (hv2priv X₁ hX₁ h21.symm)
    have hB13 := hno_B X₁ X₃ hX₁M.1 hAX1 hY1 hY3 v₁ ev1 hlv1 hv1X1 hv1A v₃ hv3X3
      (hv3priv X₁ hX₁ h31.symm)
    have hB23 := hno_B X₂ X₃ hX₂M.1 hAX2 hY2 hY3 v₂ ev2 hlv2 hv2X2 hv2A v₃ hv3X3
      (hv3priv X₂ hX₂ h32.symm)
    -- Therefore NO edge goes between `A` and `V₀ \ A`, so `mgCutSize G A = es G s A = 1`!
    have hno_V0 : ∀ e : E, ∀ a ∈ A, ∀ b ∈ V₀ \ A, ¬ G.IsLink e a b := by
      intro e a haA b hb hlab
      rcases Finset.mem_sdiff.1 hb with ⟨hbV, hbA⟩
      have ha12 : a ∈ X₁ ∩ X₂ := (Finset.mem_inter.1 haA).1
      have ha13 : a ∈ X₁ ∩ X₃ := Finset.mem_inter.2 ⟨(Finset.mem_inter.1 ha12).1,
        (Finset.mem_inter.1 haA).2⟩
      have ha23 : a ∈ X₂ ∩ X₃ := Finset.mem_inter.2 ⟨(Finset.mem_inter.1 ha12).2,
        (Finset.mem_inter.1 haA).2⟩
      by_cases hb1 : b ∈ X₁ <;> by_cases hb2 : b ∈ X₂ <;> by_cases hb3 : b ∈ X₃
      · exact hbA (Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hb1, hb2⟩, hb3⟩)
      · have : e ∈ mgCrossEdges G A ((X₁ \ A) ∩ (X₂ \ A)) :=
          mem_mgCrossEdges_iff.2 ⟨a, haA, b, Finset.mem_inter.2
            ⟨Finset.mem_sdiff.2 ⟨hb1, hbA⟩, Finset.mem_sdiff.2 ⟨hb2, hbA⟩⟩, hlab⟩
        rw [hB12] at this; exact Finset.notMem_empty e this
      · have : e ∈ mgCrossEdges G A ((X₁ \ A) ∩ (X₃ \ A)) :=
          mem_mgCrossEdges_iff.2 ⟨a, haA, b, Finset.mem_inter.2
            ⟨Finset.mem_sdiff.2 ⟨hb1, hbA⟩, Finset.mem_sdiff.2 ⟨hb3, hbA⟩⟩, hlab⟩
        rw [hB13] at this; exact Finset.notMem_empty e this
      · have : e ∈ mgCrossEdges G (X₂ ∩ X₃) (V₀ \ (X₂ ∪ X₃)) :=
          mem_mgCrossEdges_iff.2 ⟨a, ha23, b, Finset.mem_sdiff.2
            ⟨hbV, by simp [hb2, hb3]⟩, hlab⟩
        rw [h23cr] at this; exact Finset.notMem_empty e this
      · have : e ∈ mgCrossEdges G A ((X₂ \ A) ∩ (X₃ \ A)) :=
          mem_mgCrossEdges_iff.2 ⟨a, haA, b, Finset.mem_inter.2
            ⟨Finset.mem_sdiff.2 ⟨hb2, hbA⟩, Finset.mem_sdiff.2 ⟨hb3, hbA⟩⟩, hlab⟩
        rw [hB23] at this; exact Finset.notMem_empty e this
      · have : e ∈ mgCrossEdges G (X₁ ∩ X₃) (V₀ \ (X₁ ∪ X₃)) :=
          mem_mgCrossEdges_iff.2 ⟨a, ha13, b, Finset.mem_sdiff.2
            ⟨hbV, by simp [hb1, hb3]⟩, hlab⟩
        rw [h13cr] at this; exact Finset.notMem_empty e this
      · have : e ∈ mgCrossEdges G (X₁ ∩ X₂) (V₀ \ (X₁ ∪ X₂)) :=
          mem_mgCrossEdges_iff.2 ⟨a, ha12, b, Finset.mem_sdiff.2
            ⟨hbV, by simp [hb1, hb2]⟩, hlab⟩
        rw [h12cr] at this; exact Finset.notMem_empty e this
      · have : e ∈ mgCrossEdges G (X₁ ∩ X₂) (V₀ \ (X₁ ∪ X₂)) :=
          mem_mgCrossEdges_iff.2 ⟨a, ha12, b, Finset.mem_sdiff.2
            ⟨hbV, by simp [hb1, hb2]⟩, hlab⟩
        rw [h12cr] at this; exact Finset.notMem_empty e this
    have hcutA : mgCutSize G A = 1 := by
      have heq : mgCutEdges G A = sEdges G s A := by
        ext e
        rw [mem_mgCutEdges_iff, mem_sEdges_iff]
        constructor
        · rintro ⟨a, ha, b, hb, hlab⟩
          by_cases hbs : b = s
          · exact ⟨a, ha, hbs ▸ hlab.symm⟩
          · exact False.elim (hno_V0 e a ha b
              (Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hbs, Finset.mem_univ b⟩, hb⟩) hlab)
        · rintro ⟨a, ha, hla⟩
          exact ⟨a, ha, s, fun h ↦ (Finset.mem_erase.1 (hAsub h)).1 rfl, hla.symm⟩
      rw [mgCutSize_eq_card, heq]; exact hesA
    have hge2 := mgCutSize_ge_two_of_es_pos hcut hAsub (by omega : 1 ≤ es G s A)
    omega

end MaderProof

/-- **Theorem 1.1 (`thm:mader`, Mader 1978).** Let `G = (V ∪ {s}, E)` be a finite loopless
undirected multigraph where `0 < deg(s)`, `deg(s) ≠ 3`, and `s` is not incident to a cut edge
of `G`. Then there exist two distinct edges `e₁ = su` and `e₂ = sv` incident to `s` such that
the multigraph `G'` obtained from `G` by replacing `e₁` and `e₂` with `uv` preserves local
edge-connectivity `λ_{G'}(x, y) = λ_G(x, y)` for all distinct `x, y ≠ s`. -/
theorem mader_splitting_off {V E : Type*} [Finite V] [Fintype E]
    (G : Multigraph V E) (s : V)
    (hloop : G.IsLoopless) (hpos : 0 < G.vertexDegree s) (hne3 : G.vertexDegree s ≠ 3)
    (hcut : ∀ e : E, s ∈ G.ends e → ¬ IsMgCutEdge G e) :
    ∃ (e₁ e₂ : E) (u v : V), e₁ ≠ e₂ ∧ G.IsLink e₁ s u ∧ G.IsLink e₂ s v ∧
      ∀ x y : V, x ≠ s → y ≠ s → x ≠ y →
        mgLocalEdgeConn (splitOffMultigraph G e₁ e₂ u v) x y = mgLocalEdgeConn G x y := by
  have : Fintype V := Fintype.ofFinite V
  classical
  -- First, `deg(s) ≠ 1` because a unique edge incident to `s` would be a cut edge.
  have hdeg2 : 2 ≤ G.vertexDegree s := by
    by_contra hlt
    have h1 : G.vertexDegree s = 1 := by omega
    have hcut1 : #(mgCutEdges G {s}) = 1 := by
      rw [← mgCutSize_eq_card, ← h1, ← es_univ_erase_eq_degree hloop s, mgCutSize_eq_card, es]
      congr 1; ext e; rw [mem_mgCutEdges_iff, mem_sEdges_iff]
      simp [Finset.mem_erase, ne_comm]
    obtain ⟨e, heq⟩ := Finset.card_eq_one.1 hcut1
    have he : e ∈ mgCutEdges G {s} := heq ▸ Finset.mem_singleton_self e
    obtain ⟨a, ha, _, _, hab⟩ := mem_mgCutEdges_iff.1 he
    rw [Finset.mem_singleton] at ha
    rw [ha] at hab
    exact hcut e hab.left_mem
      ((isMgCutEdge_iff_exists_mgCutEdges_eq_singleton G e).2 ⟨{s}, heq⟩)
  by_cases hdeg_eq2 : G.vertexDegree s = 2
  · -- When `deg(s) = 2`, the unique pair of edges at `s` is always splittable!
    have hcard : #(sEdges G s (Finset.univ.erase s)) = 2 := by
      change es G s (Finset.univ.erase s) = 2
      rw [es_univ_erase_eq_degree hloop s]; exact hdeg_eq2
    obtain ⟨e₁, e₂, hne, hset⟩ := Finset.card_eq_two.1 hcard
    have h1m : e₁ ∈ sEdges G s (Finset.univ.erase s) := hset ▸ Finset.mem_insert_self e₁ {e₂}
    have h2m : e₂ ∈ sEdges G s (Finset.univ.erase s) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)
    obtain ⟨u, _, h₁⟩ := mem_sEdges_iff.1 h1m
    obtain ⟨v, _, h₂⟩ := mem_sEdges_iff.1 h2m
    refine ⟨e₁, e₂, u, v, hne, h₁, h₂, preserves_of_no_dangerous hne h₁ h₂ ?_⟩
    intro X hXD ⟨huX, hvX⟩
    have h2le : 2 ≤ es G s X := by
      have hsub : ({e₁, e₂} : Finset E) ⊆ sEdges G s X := by
        intro e he
        rcases Finset.mem_insert.1 he with rfl | he2
        · exact mem_sEdges_iff.2 ⟨u, huX, h₁⟩
        · rw [Finset.mem_singleton.1 he2]; exact mem_sEdges_iff.2 ⟨v, hvX, h₂⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at this; exact this
    have := surplus_sdiff_self hloop s hXD.1.1
    have := hXD.2
    omega
  · -- When `deg(s) ≥ 4`, apply the cut-uncrossing contradiction.
    by_contra hno
    push Not at hno
    refine mader_core_contradiction hloop (by omega) hcut ?_
    intro e₁ e₂ u v hne h₁ h₂
    by_contra hnd
    push Not at hnd
    obtain ⟨x, y, hxs, hys, hxy, hneq⟩ := hno e₁ e₂ u v hne h₁ h₂
    exact hneq (preserves_of_no_dangerous hne h₁ h₂
      (fun X hXD ⟨hu, hv⟩ ↦ hnd X hXD hu hv) x y hxs hys hxy)

end Papers.arxiv_2508_18637
