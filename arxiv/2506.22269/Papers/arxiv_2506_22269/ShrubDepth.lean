module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Dvořák, Dušan Knop, Michal Opler,
   Jan Pokorný, Ondřej Suchý, Krisztina Szilágyi, "Density of Traceable Graphs",
   arXiv:2506.22269v1, https://arxiv.org/abs/2506.22269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.Combinatorics.StructuralDecomposition.ShrubDepth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_2506_22269.NeighborhoodDiversity
import Papers.arxiv_2506_22269.Preliminaries
import Mathlib.Analysis.MeanInequalities
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Edge Density of Traceable Graphs with Bounded Shrub-Depth

This module formalizes Theorems 13 and 14 of *Density of Traceable Graphs* (`arXiv:2506.22269v1`,
Section 3):

1. `lower_bound_sd` (`thm:lower_bound_sd`, Theorem 13): every traceable finite graph `G` on
   `n ≥ 2` vertices admitting a `(d, m)`-tree-model (`1 ≤ d`, `2 ≤ m`) has at least
   `(1 / (16 * m)) * n ^ (1 + 1 / (2 ^ d - 1))` edges (proved via the sharper inductive constant
   `1 / (8 * m)`).
2. `upper_bound_sd` (`thm:upper_bound_sd`, Theorem 14): for every `d ≥ 1` and infinitely many `n`,
   there exists a traceable graph on `n` vertices admitting a `(d, 2 ^ (d - 1))`-tree-model and
   having at most `2 ^ (2 * d + 2) * n ^ (1 + 1 / (2 ^ d - 1))` edges.

## Main declarations

- `Papers.arxiv_2506_22269.lower_bound_sd`
- `Papers.arxiv_2506_22269.upper_bound_sd`

## Source correspondence

- `main.tex`:
  - `thm:lower_bound_sd` (L396–428, Theorem 13): `lower_bound_sd` (handling
    single-vertex run segments and odd run counts `ℓ`, where `⌊ℓ / 2⌋ ≥ ℓ / 3`, via the sharper
    inductive constant `1 / (8 * m)`).
  - `thm:upper_bound_sd` (L430–492, Theorem 14): `upper_bound_sd`.

## Formalization notes

None (the inductive proof of `thm:lower_bound_sd` handles odd `ℓ` and length-`1` segments cleanly
without modifying the theorem statement).
-/

public section

namespace Papers.arxiv_2506_22269

open Finset SimpleGraph

/-! ### 1. Lower Bound via Child-Subtree Run Splitting and Weighted AM-GM -/

section LowerBound

private def crossEdgeBool {V α : Type*} [DecidableEq α] (c : V → α) (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun u v ↦ decide (c u ≠ c v), fun _ _ ↦ by simp [ne_comm]⟩ e

@[simp]
private lemma crossEdgeBool_mk {V α : Type*} [DecidableEq α] (c : V → α) (u v : V) :
    crossEdgeBool c s(u, v) = decide (c u ≠ c v) := rfl

private def blockEdgeBool {V : Type*} [DecidableEq V] (S : Finset V) (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun u v ↦ decide (u ∈ S ∧ v ∈ S), fun _ _ ↦ by simp [and_comm]⟩ e

@[simp]
private lemma blockEdgeBool_mk {V : Type*} [DecidableEq V] (S : Finset V) (u v : V) :
    blockEdgeBool S s(u, v) = decide (u ∈ S ∧ v ∈ S) := rfl

private lemma sum_fin_getElem_eq_map_sum {α : Type*} (l : List α) (f : α → ℕ) :
    ∑ i : Fin l.length, f l[i] = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h := Fin.sum_univ_succ (fun i : Fin (t.length + 1) ↦ f (a :: t)[i])
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ] at h
    simpa [List.map_cons, List.sum_cons, ih] using h

private lemma sum_runs_length_eq_support_length {V α : Type*} [DecidableEq α]
    (c : V → α) (l : List V) :
    ∑ i : Fin (contiguousRuns c l).length, (contiguousRuns c l)[i].2.length = l.length := by
  have h1 := congrArg List.length (contiguousRuns_flatten c l)
  rw [List.length_flatten, List.map_map] at h1
  exact (sum_fin_getElem_eq_map_sum _ _).trans h1

private lemma card_crossEdges_add_sum_blockEdges_le {V α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj] (c : V → α) (l : List V)
    (hnd : l.Nodup) :
    let runs := contiguousRuns c l
    let crossEdges : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ crossEdgeBool c e
    let blockEdges : Fin runs.length → Finset (Sym2 V) := fun i ↦
      G.edgeFinset.filter fun e ↦ blockEdgeBool runs[i].2.toFinset e
    (∀ i : Fin runs.length,
        (G.induce (runs[i].2.toFinset : Set V)).edgeFinset.card = (blockEdges i).card) ∧
      crossEdges.card + ∑ i : Fin runs.length, (blockEdges i).card ≤ G.edgeFinset.card := by
  classical
  intro runs crossEdges blockEdges
  have hspec := contiguousRuns_mem_spec c l
  have hdisj_runs := contiguousRuns_blocks_disjoint_fin c hnd
  have hblock_card : ∀ i : Fin runs.length,
      (G.induce (runs[i].2.toFinset : Set V)).edgeFinset.card = (blockEdges i).card := by
    intro i
    let f : Sym2 (runs[i].2.toFinset : Set V) ↪ Sym2 V :=
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    have hmap : (G.induce (runs[i].2.toFinset : Set V)).edgeFinset.map f = blockEdges i := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_map, mem_edgeFinset, Function.Embedding.coeFn_mk, f, blockEdges,
          Finset.mem_filter, blockEdgeBool_mk, decide_eq_true_eq]
        constructor
        · rintro ⟨e', he', heq⟩
          induction e' using Sym2.ind with
          | _ x y =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨he', x.2, y.2⟩
            · exact ⟨he'.symm, y.2, x.2⟩
        · rintro ⟨hadj, hu, hv⟩
          refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj, ?_⟩
          simp
    rw [← hmap, Finset.card_map]
  refine ⟨hblock_card, ?_⟩
  have hpw : Pairwise fun i j : Fin runs.length ↦ Disjoint (blockEdges i) (blockEdges j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e hei hej
    induction e using Sym2.ind with
    | _ u v =>
      simp only [blockEdges, Finset.mem_filter, blockEdgeBool_mk, decide_eq_true_eq] at hei hej
      exact Finset.disjoint_left.mp (hdisj_runs hij) hei.2.1 hej.2.1
  have hdisj_cross : Disjoint crossEdges (Finset.univ.biUnion blockEdges) := by
    rw [Finset.disjoint_left]
    intro e hcr hbl
    rw [Finset.mem_biUnion] at hbl
    obtain ⟨i, _, hi⟩ := hbl
    induction e using Sym2.ind with
    | _ u v =>
      simp only [crossEdges, Finset.mem_filter, crossEdgeBool_mk, decide_eq_true_eq] at hcr
      simp only [blockEdges, Finset.mem_filter, blockEdgeBool_mk, decide_eq_true_eq] at hi
      have hmem := hspec runs[i] (List.getElem_mem i.isLt)
      have hcu := hmem.2 u (List.mem_toFinset.mp hi.2.1)
      have hcv := hmem.2 v (List.mem_toFinset.mp hi.2.2)
      exact hcr.2 (hcu.trans hcv.symm)
  have hsub : crossEdges ∪ Finset.univ.biUnion blockEdges ⊆ G.edgeFinset :=
    Finset.union_subset (Finset.filter_subset _ G.edgeFinset)
      (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ G.edgeFinset)
  have hcard_union :
      (crossEdges ∪ Finset.univ.biUnion blockEdges).card =
        crossEdges.card + ∑ i : Fin runs.length, (blockEdges i).card := by
    rw [Finset.card_union_of_disjoint hdisj_cross, Finset.card_biUnion]
    intro i _ j _ hij
    exact hpw hij
  rw [← hcard_union]
  exact Finset.card_le_card hsub

private lemma crossEdges_lower_bound_linear {V α : Type*} [Fintype V]
    [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj] (c : V → α) (l : List V)
    (hnd : l.Nodup) (hchain : l.IsChain G.Adj) :
    let runs := contiguousRuns c l
    let crossEdges : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ crossEdgeBool c e
    runs.length - 1 ≤ crossEdges.card := by
  classical
  intro runs crossEdges
  by_cases hlen : runs.length ≤ 1
  · omega
  · have hlen2 : 2 ≤ runs.length := by omega
    have hspec := contiguousRuns_mem_spec c l
    have hne : ∀ i : Fin runs.length, runs[i].2 ≠ [] :=
      fun i ↦ (hspec runs[i] (List.getElem_mem i.isLt)).1
    have hch_blocks := (contiguousRuns_blocks_isChain c hchain).2
    have hch_ne := contiguousRuns_isChain_ne c l
    have hdisj := contiguousRuns_blocks_disjoint_fin c hnd
    let f : Fin (runs.length - 1) → Sym2 V := fun k ↦
      let i0 : Fin runs.length := ⟨k.1, by omega⟩
      let i1 : Fin runs.length := ⟨k.1 + 1, by omega⟩
      s(runs[i0].2.getLast (hne i0), runs[i1].2.head (hne i1))
    have hmem : ∀ k : Fin (runs.length - 1), f k ∈ crossEdges := by
      intro k
      have hk1 : k.1 + 1 < runs.length := by omega
      have hadj_ex := (List.isChain_iff_getElem.mp hch_blocks) k.1 hk1
      obtain ⟨_, _, hadj⟩ := hadj_ex
      have hne_c := (List.isChain_iff_getElem.mp hch_ne) k.1 hk1
      let i0 : Fin runs.length := ⟨k.1, by omega⟩
      let i1 : Fin runs.length := ⟨k.1 + 1, hk1⟩
      have hcu : c (runs[i0].2.getLast (hne i0)) = runs[i0].1 :=
        (hspec runs[i0] (List.getElem_mem i0.isLt)).2 _ (List.getLast_mem (hne i0))
      have hcv : c (runs[i1].2.head (hne i1)) = runs[i1].1 :=
        (hspec runs[i1] (List.getElem_mem i1.isLt)).2 _ (List.head_mem (hne i1))
      simp only [crossEdges, Finset.mem_filter, mem_edgeFinset, crossEdgeBool_mk,
        decide_eq_true_eq, f]
      exact ⟨hadj, fun heq ↦ hne_c (hcu.symm.trans (heq.trans hcv))⟩
    have hinj : Function.Injective f := by
      intro k1 k2 heq
      let i10 : Fin runs.length := ⟨k1.1, by omega⟩
      let i11 : Fin runs.length := ⟨k1.1 + 1, by omega⟩
      let i20 : Fin runs.length := ⟨k2.1, by omega⟩
      let i21 : Fin runs.length := ⟨k2.1 + 1, by omega⟩
      have hu1 : runs[i10].2.getLast (hne i10) ∈ runs[i10].2.toFinset :=
        List.mem_toFinset.mpr (List.getLast_mem (hne i10))
      have hv1 : runs[i11].2.head (hne i11) ∈ runs[i11].2.toFinset :=
        List.mem_toFinset.mpr (List.head_mem (hne i11))
      have hu2 : runs[i20].2.getLast (hne i20) ∈ runs[i20].2.toFinset :=
        List.mem_toFinset.mpr (List.getLast_mem (hne i20))
      have hv2 : runs[i21].2.head (hne i21) ∈ runs[i21].2.toFinset :=
        List.mem_toFinset.mpr (List.head_mem (hne i21))
      rcases Sym2.eq_iff.mp heq with ⟨hu_eq, _⟩ | ⟨huv1, huv2⟩
      · have hi : i10 = i20 := by
          by_contra hij
          exact Finset.disjoint_left.mp (hdisj hij) hu1 (hu_eq ▸ hu2)
        exact Fin.ext (by simpa [i10, i20] using congrArg Fin.val hi)
      · have hi1 : i10 = i21 := by
          by_contra hij
          exact Finset.disjoint_left.mp (hdisj hij) hu1 (huv1 ▸ hv2)
        have hi2 : i11 = i20 := by
          by_contra hij
          exact Finset.disjoint_left.mp (hdisj hij) hv1 (huv2 ▸ hu2)
        have hv1' := congrArg Fin.val hi1
        have hv2' := congrArg Fin.val hi2
        dsimp [i10, i21, i11, i20] at hv1' hv2'
        omega
    have hcard_le : (Finset.univ : Finset (Fin (runs.length - 1))).card ≤ crossEdges.card :=
      Finset.card_le_card_of_injOn f (fun k _ ↦ hmem k) (fun _ _ _ _ h ↦ hinj h)
    simpa using hcard_le

private lemma crossEdges_lower_bound_quad {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d m : ℕ} (hd : 1 ≤ d) (M : G.ShrubTree d m)
    (l : List V) (hnd : l.Nodup) (hchain : l.IsChain G.Adj) :
    let _ : DecidableEq M.Node := Classical.decEq M.Node
    let runs := contiguousRuns (M.childOf hd) l
    let crossEdges : Finset (Sym2 V) :=
      G.edgeFinset.filter fun e ↦ crossEdgeBool (M.childOf hd) e
    ((runs.length / 2 : ℕ) : ℝ) ^ 2 / (4 * (m : ℝ)) ≤ (crossEdges.card : ℝ) := by
  classical
  intro _ runs crossEdges
  let h : ℕ := runs.length / 2
  by_cases hh : h = 0
  · simp [h, hh]
  · have hm_pos : 0 < m := M.color_pos
    have hm_ne_univ : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm_pos)
    have hspec := contiguousRuns_mem_spec (M.childOf hd) l
    have hne : ∀ i : Fin runs.length, runs[i].2 ≠ [] :=
      fun i ↦ (hspec runs[i] (List.getElem_mem i.isLt)).1
    have hch_blocks := (contiguousRuns_blocks_isChain (M.childOf hd) hchain).2
    have hch_ne := contiguousRuns_isChain_ne (M.childOf hd) l
    have hdisj := contiguousRuns_blocks_disjoint_fin (M.childOf hd) hnd
    let i0 : Fin h → Fin runs.length := fun k ↦ ⟨2 * k.1, by omega⟩
    let i1 : Fin h → Fin runs.length := fun k ↦ ⟨2 * k.1 + 1, by omega⟩
    let x : Fin h → V := fun k ↦ runs[i0 k].2.getLast (hne (i0 k))
    let y : Fin h → V := fun k ↦ runs[i1 k].2.head (hne (i1 k))
    have hx_mem : ∀ k : Fin h, x k ∈ runs[i0 k].2.toFinset := fun k ↦
      List.mem_toFinset.mpr (List.getLast_mem (hne (i0 k)))
    have hy_mem : ∀ k : Fin h, y k ∈ runs[i1 k].2.toFinset := fun k ↦
      List.mem_toFinset.mpr (List.head_mem (hne (i1 k)))
    have hx_inj : Function.Injective x := by
      intro k1 k2 heq
      by_contra hne_k
      have hidx : i0 k1 ≠ i0 k2 := by
        intro hfeq
        exact hne_k (Fin.ext (by have := congrArg Fin.val hfeq; dsimp [i0] at this; omega))
      exact Finset.disjoint_left.mp (hdisj hidx) (hx_mem k1) (heq ▸ hx_mem k2)
    have hy_inj : Function.Injective y := by
      intro k1 k2 heq
      by_contra hne_k
      have hidx : i1 k1 ≠ i1 k2 := by
        intro hfeq
        exact hne_k (Fin.ext (by have := congrArg Fin.val hfeq; dsimp [i1] at this; omega))
      exact Finset.disjoint_left.mp (hdisj hidx) (hy_mem k1) (heq ▸ hy_mem k2)
    have hxy_disj : ∀ k1 k2 : Fin h, x k1 ≠ y k2 := by
      intro k1 k2 heq
      have hidx : i0 k1 ≠ i1 k2 := by
        intro hfeq
        have := congrArg Fin.val hfeq
        dsimp [i0, i1] at this
        omega
      exact Finset.disjoint_left.mp (hdisj hidx) (hx_mem k1) (heq ▸ hy_mem k2)
    have hxy_adj : ∀ k : Fin h, G.Adj (x k) (y k) := by
      intro k
      have hk1 : 2 * k.1 + 1 < runs.length := by omega
      obtain ⟨_, _, hadj⟩ := (List.isChain_iff_getElem.mp hch_blocks) (2 * k.1) hk1
      exact hadj
    have hxy_cne : ∀ k : Fin h, M.childOf hd (x k) ≠ M.childOf hd (y k) := by
      intro k heq
      have hk1 : 2 * k.1 + 1 < runs.length := by omega
      have hne_c := (List.isChain_iff_getElem.mp hch_ne) (2 * k.1) hk1
      have hcx : M.childOf hd (x k) = runs[i0 k].1 :=
        (hspec runs[i0 k] (List.getElem_mem _)).2 _ (List.mem_toFinset.mp (hx_mem k))
      have hcy : M.childOf hd (y k) = runs[i1 k].1 :=
        (hspec runs[i1 k] (List.getElem_mem _)).2 _ (List.mem_toFinset.mp (hy_mem k))
      exact hne_c (hcx.symm.trans (heq.trans hcy))
    have hxy_sig : ∀ k : Fin h, (M.color (x k), M.color (y k), d) ∈ M.sig := fun k ↦
      (M.adj_iff_sig_of_childOf_ne hd (hxy_cne k)).mp (hxy_adj k)
    let goodPairs : Finset (Fin h × Fin h) :=
      Finset.univ.filter fun p ↦
        M.color (x p.1) = M.color (x p.2) ∧ M.childOf hd (x p.1) ≠ M.childOf hd (y p.2)
    have hgood_le_cross : goodPairs.card ≤ crossEdges.card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ s(x p.1, y p.2)) ?_ ?_
      · rintro ⟨k1, k2⟩ hp
        simp only [Finset.mem_coe, goodPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hsig1 : (M.color (x k1), M.color (y k2), d) ∈ M.sig := hp.1 ▸ hxy_sig k2
        have hadj1 : G.Adj (x k1) (y k2) :=
          (M.adj_iff_sig_of_childOf_ne hd hp.2).mpr hsig1
        simp only [Finset.mem_coe, crossEdges, Finset.mem_filter, mem_edgeFinset,
          crossEdgeBool_mk, decide_eq_true_eq]
        exact ⟨hadj1, hp.2⟩
      · rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext (hx_inj h1) (hy_inj h2)
        · exact absurd h1 (hxy_disj a1 b2)
    let I : Fin m → Finset (Fin h) := fun j ↦ Finset.univ.filter fun k ↦ M.color (x k) = j
    let goodPairsJ : Fin m → Finset (Fin h × Fin h) := fun j ↦
      (I j ×ˢ I j).filter fun p ↦ M.childOf hd (x p.1) ≠ M.childOf hd (y p.2)
    have hgood_eq : goodPairs = Finset.univ.biUnion goodPairsJ := by
      ext ⟨k1, k2⟩
      simp only [goodPairs, goodPairsJ, I, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨hcol, hcne⟩
        exact ⟨M.color (x k1), ⟨⟨rfl, hcol.symm⟩, hcne⟩⟩
      · rintro ⟨j, ⟨⟨rfl, hcol⟩, hcne⟩⟩
        exact ⟨hcol.symm, hcne⟩
    have hpwJ : Pairwise fun j1 j2 : Fin m ↦ Disjoint (goodPairsJ j1) (goodPairsJ j2) := by
      intro j1 j2 hij
      rw [Finset.disjoint_left]
      rintro ⟨k1, k2⟩ h1 h2
      simp only [goodPairsJ, I, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at h1 h2
      exact hij (h1.1.1.symm.trans h2.1.1)
    have hgood_sum : goodPairs.card = ∑ j : Fin m, (goodPairsJ j).card := by
      rw [hgood_eq, Finset.card_biUnion (fun j1 _ j2 _ hne_j ↦ hpwJ hne_j)]
    have hj_bound : ∀ j : Fin m, ((I j).card : ℝ) ^ 2 / 4 ≤ ((goodPairsJ j).card : ℝ) := by
      intro j
      by_cases hcase : ∃ t : M.Node,
          (I j).card ≤ 2 * ((I j).filter fun k ↦ M.childOf hd (x k) = t).card
      · obtain ⟨t, ht⟩ := hcase
        let A := (I j).filter fun k ↦ M.childOf hd (x k) = t
        have hsubA : A ×ˢ A ⊆ goodPairsJ j := by
          rintro ⟨k1, k2⟩ hk
          rw [Finset.mem_product] at hk
          have hk1 := Finset.mem_filter.mp hk.1
          have hk2 := Finset.mem_filter.mp hk.2
          simp only [goodPairsJ, Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨hk1.1, hk2.1⟩, fun heq ↦ hxy_cne k2 ?_⟩
          exact hk2.2.trans (hk1.2.symm.trans heq)
        have hcardA : A.card * A.card ≤ (goodPairsJ j).card := by
          rw [← Finset.card_product]
          exact Finset.card_le_card hsubA
        have hnat : (I j).card ^ 2 ≤ 4 * (goodPairsJ j).card := by
          nlinarith [ht, hcardA]
        have hreal : ((I j).card : ℝ) ^ 2 ≤ 4 * ((goodPairsJ j).card : ℝ) := by
          exact_mod_cast hnat
        linarith
      · push Not at hcase
        have hcard_prod : (goodPairsJ j).card =
            ∑ k2 ∈ I j,
              ((I j).filter fun k1 ↦ M.childOf hd (x k1) ≠ M.childOf hd (y k2)).card := by
          rw [Finset.card_filter, Finset.sum_product_right]
          refine Finset.sum_congr rfl fun k2 _ ↦ ?_
          rw [Finset.card_filter]
        have hterm : ∀ k2 ∈ I j, (I j).card ≤
            2 * ((I j).filter fun k1 ↦ M.childOf hd (x k1) ≠ M.childOf hd (y k2)).card := by
          intro k2 _
          have hpart :
              ((I j).filter fun k1 ↦ M.childOf hd (x k1) ≠ M.childOf hd (y k2)).card +
                ((I j).filter fun k1 ↦ M.childOf hd (x k1) = M.childOf hd (y k2)).card =
                (I j).card := by
            rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
            have h1 :
                ∑ k1 ∈ I j, ((if M.childOf hd (x k1) ≠ M.childOf hd (y k2) then 1 else 0) +
                  (if M.childOf hd (x k1) = M.childOf hd (y k2) then 1 else 0)) =
                  ∑ _k1 ∈ I j, 1 := by
              refine Finset.sum_congr rfl fun k1 _ ↦ ?_
              by_cases heq : M.childOf hd (x k1) = M.childOf hd (y k2) <;> simp [heq]
            rw [h1, Finset.sum_const, smul_eq_mul, mul_one]
          have hlt := hcase (M.childOf hd (y k2))
          omega
        have hsum_le : (I j).card * (I j).card ≤ 2 * (goodPairsJ j).card := by
          calc
            (I j).card * (I j).card = ∑ _k2 ∈ I j, (I j).card := by
              simp [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ k2 ∈ I j,
                2 * ((I j).filter fun k1 ↦ M.childOf hd (x k1) ≠ M.childOf hd (y k2)).card :=
              Finset.sum_le_sum hterm
            _ = 2 * (goodPairsJ j).card := by rw [← Finset.mul_sum, hcard_prod]
        have hreal : ((I j).card : ℝ) ^ 2 ≤ 2 * ((goodPairsJ j).card : ℝ) := by
          have hcastR : ((I j).card : ℝ) * ((I j).card : ℝ) ≤ 2 * ((goodPairsJ j).card : ℝ) := by
            exact_mod_cast hsum_le
          linarith [sq ((I j).card : ℝ)]
        linarith
    have hsum_I : ∑ j : Fin m, (I j).card = h := by
      have hpart : (Finset.univ : Finset (Fin h)) = Finset.univ.biUnion I := by
        ext k
        simp only [I, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and,
          true_iff]
        exact ⟨M.color (x k), rfl⟩
      have hpwI : Pairwise fun j1 j2 : Fin m ↦ Disjoint (I j1) (I j2) := by
        intro j1 j2 hij
        rw [Finset.disjoint_left]
        intro k h1 h2
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hij (h1.symm.trans h2)
      have hcard := congrArg Finset.card hpart
      rw [Finset.card_univ, Fintype.card_fin,
        Finset.card_biUnion (fun j1 _ j2 _ hne_j ↦ hpwI hne_j)] at hcard
      exact hcard.symm
    have hjensen := jensen_sq (Finset.univ : Finset (Fin m)) hm_ne_univ
      (fun j ↦ ((I j).card : ℝ))
    have hsum_IR : ∑ j : Fin m, ((I j).card : ℝ) = (h : ℝ) := by exact_mod_cast hsum_I
    rw [hsum_IR, Finset.card_univ, Fintype.card_fin] at hjensen
    have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hdiv : (h : ℝ) ^ 2 / (4 * (m : ℝ)) ≤
        ∑ j : Fin m, ((I j).card : ℝ) ^ 2 / 4 := by
      rw [← Finset.sum_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      calc
        (h : ℝ) ^ 2 / (4 * (m : ℝ)) * 4 = (m : ℝ) * ((h : ℝ) / (m : ℝ)) ^ 2 := by
          field_simp
        _ ≤ ∑ j : Fin m, ((I j).card : ℝ) ^ 2 := hjensen
    have hgood_R : (goodPairs.card : ℝ) ≤ (crossEdges.card : ℝ) := by
      exact_mod_cast hgood_le_cross
    have hsum_good_R : ∑ j : Fin m, ((goodPairsJ j).card : ℝ) = (goodPairs.card : ℝ) := by
      exact_mod_cast hgood_sum.symm
    calc
      ((runs.length / 2 : ℕ) : ℝ) ^ 2 / (4 * (m : ℝ))
          = (h : ℝ) ^ 2 / (4 * (m : ℝ)) := rfl
      _ ≤ ∑ j : Fin m, ((I j).card : ℝ) ^ 2 / 4 := hdiv
      _ ≤ ∑ j : Fin m, ((goodPairsJ j).card : ℝ) := Finset.sum_le_sum fun j _ ↦ hj_bound j
      _ = (goodPairs.card : ℝ) := hsum_good_R
      _ ≤ (crossEdges.card : ℝ) := hgood_R

private lemma lower_bound_sd_weighted_am_gm {d' m : ℕ} (hd' : 1 ≤ d') (hm : 2 ≤ m)
    {ℓ n : ℝ} (hℓ : 2 ≤ ℓ) (hn : 2 ≤ n) :
    (1 / (8 * (m : ℝ))) * n ^ (1 + 1 / ((2 : ℝ) ^ (d' + 1) - 1)) ≤
      ℓ ^ 2 / (45 * (m : ℝ)) +
        (1 / (8 * (m : ℝ))) *
          (n ^ (1 + 1 / ((2 : ℝ) ^ d' - 1)) / ℓ ^ (1 / ((2 : ℝ) ^ d' - 1))) := by
  let K : ℕ := 2 * (2 ^ d' - 1)
  have h2d'_ge : 2 ≤ 2 ^ d' := by
    have : 2 ^ 1 ≤ 2 ^ d' := Nat.pow_le_pow_right (by omega) hd'
    simpa using this
  have hK2 : 2 ≤ K := by dsimp [K]; omega
  let k : ℝ := (2 : ℝ) ^ d' - 1
  have hk_ge : 1 ≤ k := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ d' := by exact_mod_cast h2d'_ge
    dsimp [k]
    linarith
  have hk_pos : 0 < k := by linarith
  have hKR : (K : ℝ) = 2 * k := by
    have hcast : ((2 ^ d' - 1 : ℕ) : ℝ) = k := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ d')]
      push_cast
      rfl
    dsimp [K]
    rw [Nat.cast_mul, Nat.cast_ofNat, hcast]
  have hd1_eq : (2 : ℝ) ^ (d' + 1) - 1 = 2 * k + 1 := by
    dsimp [k]
    rw [pow_succ']
    ring
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hℓ_pos : 0 < ℓ := by linarith
  have hn_pos : 0 < n := by linarith
  have h2k1_pos : 0 < 2 * k + 1 := by linarith
  let w1 : ℝ := 1 / (2 * k + 1)
  let w2 : ℝ := 2 * k / (2 * k + 1)
  have hw1 : 0 ≤ w1 := by positivity
  have hw2 : 0 ≤ w2 := by positivity
  have hw12 : w1 + w2 = 1 := by
    dsimp [w1, w2]
    field_simp
    ring
  let z1 : ℝ := ((2 * k + 1) / (45 * (m : ℝ))) * ℓ ^ 2
  let z2 : ℝ := ((2 * k + 1) / (16 * k * (m : ℝ))) * (n ^ (1 + 1 / k) / ℓ ^ (1 / k))
  have hz1 : 0 ≤ z1 := by positivity
  have hz2 : 0 ≤ z2 := by positivity
  have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hz1 hz2 hw12
  have harith : w1 * z1 + w2 * z2 =
      ℓ ^ 2 / (45 * (m : ℝ)) +
        (1 / (8 * (m : ℝ))) * (n ^ (1 + 1 / k) / ℓ ^ (1 / k)) := by
    dsimp [w1, w2, z1, z2]
    field_simp
    ring
  let C : ℝ :=
    ((2 * k + 1) / (45 * (m : ℝ))) ^ w1 * ((2 * k + 1) / (16 * k * (m : ℝ))) ^ w2
  have hgeom : z1 ^ w1 * z2 ^ w2 = C * n ^ (1 + 1 / (2 * k + 1)) := by
    have hz1_eq : z1 ^ w1 = ((2 * k + 1) / (45 * (m : ℝ))) ^ w1 * (ℓ ^ (2 : ℕ)) ^ w1 := by
      dsimp [z1]
      rw [Real.mul_rpow (by positivity) (by positivity)]
    have hz2_eq : z2 ^ w2 =
        ((2 * k + 1) / (16 * k * (m : ℝ))) ^ w2 *
          ((n ^ (1 + 1 / k)) ^ w2 / (ℓ ^ (1 / k)) ^ w2) := by
      dsimp [z2]
      rw [Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      exact Real.div_rpow (x := n ^ (1 + 1 / k)) (y := ℓ ^ (1 / k))
        (by positivity) (by positivity) w2
    have hℓ1 : (ℓ ^ (2 : ℕ)) ^ w1 = ℓ ^ (2 / (2 * k + 1)) := by
      rw [← Real.rpow_natCast ℓ 2, ← Real.rpow_mul hℓ_pos.le]
      congr 1
      dsimp [w1]
      ring
    have hℓ2 : (ℓ ^ (1 / k)) ^ w2 = ℓ ^ (2 / (2 * k + 1)) := by
      rw [← Real.rpow_mul hℓ_pos.le]
      congr 1
      dsimp [w2]
      field_simp
    have hn_pow : (n ^ (1 + 1 / k)) ^ w2 = n ^ (1 + 1 / (2 * k + 1)) := by
      rw [← Real.rpow_mul hn_pos.le]
      congr 1
      dsimp [w2]
      field_simp
      ring
    have hℓ_pos_pow : 0 < ℓ ^ (2 / (2 * k + 1)) := Real.rpow_pos_of_pos hℓ_pos _
    rw [hz1_eq, hz2_eq, hℓ1, hℓ2, hn_pow]
    dsimp [C]
    field_simp [hℓ_pos_pow.ne']
  have hC_ge : 1 / (8 * (m : ℝ)) ≤ C := by
    have hbern : (2 : ℝ) ≤ (1 + 1 / (2 * k)) ^ K := by
      have hge_neg2 : (-2 : ℝ) ≤ 1 / (2 * k) := by
        linarith [show (0 : ℝ) ≤ 1 / (2 * k) by positivity]
      have h1 := one_add_mul_le_pow hge_neg2 K
      have hmul : (K : ℝ) * (1 / (2 * k)) = 1 := by
        rw [hKR]
        field_simp
      linarith
    have hprod_ge : (1 : ℝ) ≤ (8 * (2 * k + 1) / 45) * (1 + 1 / (2 * k)) ^ K := by
      have h16 : (45 : ℝ) ≤ 8 * (2 * k + 1) * (1 + 1 / (2 * k)) ^ K := by
        nlinarith [hk_ge, hbern]
      linarith
    have hpow_ge : (1 / (8 * (m : ℝ))) ^ (2 * k + 1) ≤ C ^ (2 * k + 1) := by
      have hC_pow : C ^ (2 * k + 1) =
          ((2 * k + 1) / (45 * (m : ℝ))) * ((2 * k + 1) / (16 * k * (m : ℝ))) ^ K := by
        dsimp [C]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity)]
        have hw1m : w1 * (2 * k + 1) = 1 := by dsimp [w1]; field_simp
        have hw2m : w2 * (2 * k + 1) = (K : ℝ) := by
          dsimp [w2]
          rw [hKR]
          field_simp
        rw [hw1m, hw2m, Real.rpow_one, Real.rpow_natCast]
      have hC_factor : C ^ (2 * k + 1) =
          (1 / (8 * (m : ℝ))) ^ (K + 1) *
            ((8 * (2 * k + 1) / 45) * (1 + 1 / (2 * k)) ^ K) := by
        rw [hC_pow]
        have hf1 : (2 * k + 1) / (45 * (m : ℝ)) =
            (1 / (8 * (m : ℝ))) * (8 * (2 * k + 1) / 45) := by
          field_simp
        have hf2 : (2 * k + 1) / (16 * k * (m : ℝ)) =
            (1 / (8 * (m : ℝ))) * (1 + 1 / (2 * k)) := by
          field_simp
          ring
        rw [hf1, hf2, mul_pow, pow_succ']
        ring
      have hlhs_eq : (1 / (8 * (m : ℝ))) ^ (2 * k + 1) = (1 / (8 * (m : ℝ))) ^ (K + 1) := by
        have hexp : (2 * k + 1 : ℝ) = ((K + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one, hKR]
        rw [hexp, Real.rpow_natCast]
      rw [hlhs_eq, hC_factor]
      exact le_mul_of_one_le_right (by positivity) hprod_ge
    have hrpow := Real.rpow_le_rpow (by positivity) hpow_ge
      (show 0 ≤ 1 / (2 * k + 1) by positivity)
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at hrpow
    have hinv : (2 * k + 1) * (1 / (2 * k + 1)) = 1 := by field_simp
    rwa [hinv, Real.rpow_one, Real.rpow_one] at hrpow
  have hn_pow_nonneg : 0 ≤ n ^ (1 + 1 / (2 * k + 1)) := by positivity
  rw [hd1_eq]
  calc
    (1 / (8 * (m : ℝ))) * n ^ (1 + 1 / (2 * k + 1))
        ≤ C * n ^ (1 + 1 / (2 * k + 1)) := mul_le_mul_of_nonneg_right hC_ge hn_pow_nonneg
    _ = z1 ^ w1 * z2 ^ w2 := hgeom.symm
    _ ≤ w1 * z1 + w2 * z2 := ham
    _ = ℓ ^ 2 / (45 * (m : ℝ)) +
          (1 / (8 * (m : ℝ))) * (n ^ (1 + 1 / k) / ℓ ^ (1 / k)) := harith

private lemma add_le_add_cancel_aux {a b c d e : ℝ} (h1 : a + b ≤ c) (h2 : d ≤ e + b) :
    a + d ≤ c + e := by linarith

private lemma lower_bound_sd_combine {d' m ℓ n crossCard totCard : ℕ}
    (len blockCard : Fin ℓ → ℕ)
    (hd' : 1 ≤ d') (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) (hn : 2 ≤ n)
    (hcross_lin_nat : ℓ - 1 ≤ crossCard)
    (hcross_quad : ((ℓ / 2 : ℕ) : ℝ) ^ 2 / (4 * (m : ℝ)) ≤ (crossCard : ℝ))
    (htotal_nat : crossCard + ∑ i : Fin ℓ, blockCard i ≤ totCard)
    (hsum_len : ∑ i : Fin ℓ, len i = n)
    (hblock_ind : ∀ i : Fin ℓ,
      (1 / (8 * (m : ℝ))) * (len i : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ d' - 1)) ≤
        (blockCard i : ℝ) + (if len i = 1 then 1 / (8 * (m : ℝ)) else 0)) :
    (1 / (8 * (m : ℝ))) * (n : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ (d' + 1) - 1)) ≤ (totCard : ℝ) := by
  let s1 : ℕ := ((Finset.univ : Finset (Fin ℓ)).filter fun i ↦ len i = 1).card
  have hs1_le : s1 ≤ ℓ := by
    simpa [s1] using (Finset.card_filter_le (Finset.univ : Finset (Fin ℓ)) fun i ↦ len i = 1)
  have hcross_lin : (ℓ : ℝ) - 1 ≤ (crossCard : ℝ) := by
    have hcast : ((ℓ - 1 : ℕ) : ℝ) ≤ (crossCard : ℝ) := by exact_mod_cast hcross_lin_nat
    rwa [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at hcast
  have hℓ_div : (ℓ : ℝ) / 3 ≤ ((ℓ / 2 : ℕ) : ℝ) := by
    have hnat : ℓ ≤ 3 * (ℓ / 2) := by omega
    have hcast : (ℓ : ℝ) ≤ 3 * ((ℓ / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hcross_quad' : (ℓ : ℝ) ^ 2 / (36 * (m : ℝ)) ≤ (crossCard : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hsq : ((ℓ : ℝ) / 3) ^ 2 ≤ ((ℓ / 2 : ℕ) : ℝ) ^ 2 := by nlinarith [hℓ_div]
    have hdiv : (ℓ : ℝ) ^ 2 / (36 * (m : ℝ)) ≤
        ((ℓ / 2 : ℕ) : ℝ) ^ 2 / (4 * (m : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hsq, hm_pos]
    exact hdiv.trans hcross_quad
  have hs1_bound : (s1 : ℝ) / (8 * (m : ℝ)) ≤ ((ℓ : ℝ) - 1) / 5 := by
    have hnat : 5 * s1 ≤ 16 * (ℓ - 1) := by omega
    have hcast : 5 * (s1 : ℝ) ≤ 16 * ((ℓ : ℝ) - 1) := by
      have hcast' : ((5 * s1 : ℕ) : ℝ) ≤ ((16 * (ℓ - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at hcast'
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h16 : (s1 : ℝ) / (8 * (m : ℝ)) ≤ (s1 : ℝ) / 16 := by
      have hs1_nn : (0 : ℝ) ≤ (s1 : ℝ) := by positivity
      gcongr
      linarith
    linarith
  have hcross_comb :
      (ℓ : ℝ) ^ 2 / (45 * (m : ℝ)) + (s1 : ℝ) / (8 * (m : ℝ)) ≤ (crossCard : ℝ) := by
    have hq45 : (ℓ : ℝ) ^ 2 / (45 * (m : ℝ)) = (4 / 5) * ((ℓ : ℝ) ^ 2 / (36 * (m : ℝ))) := by
      ring
    linarith [hcross_lin, hcross_quad', hs1_bound, hq45]
  let q : ℝ := 1 + 1 / ((2 : ℝ) ^ d' - 1)
  have hsum_ones :
      ∑ i : Fin ℓ, (if len i = 1 then (1 / (8 * (m : ℝ))) else 0) =
        (s1 : ℝ) / (8 * (m : ℝ)) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change (s1 : ℝ) * (1 / (8 * (m : ℝ))) = (s1 : ℝ) / (8 * (m : ℝ))
    ring
  have hsum_blocks :
      (ℓ : ℝ) ^ 2 / (45 * (m : ℝ)) +
          (1 / (8 * (m : ℝ))) * ∑ i : Fin ℓ, (len i : ℝ) ^ q ≤
        (totCard : ℝ) := by
    have hsum_le :
        ∑ i : Fin ℓ, (1 / (8 * (m : ℝ))) * (len i : ℝ) ^ q ≤
          ∑ i : Fin ℓ, ((blockCard i : ℝ) +
            (if len i = 1 then (1 / (8 * (m : ℝ))) else 0)) :=
      Finset.sum_le_sum fun i _ ↦ hblock_ind i
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_ones] at hsum_le
    have h1 := add_le_add_cancel_aux hcross_comb hsum_le
    have htotR : (crossCard : ℝ) + ∑ i : Fin ℓ, (blockCard i : ℝ) ≤ (totCard : ℝ) := by
      exact_mod_cast htotal_nat
    exact h1.trans htotR
  have hsum_lenR : ∑ i : Fin ℓ, (len i : ℝ) = (n : ℝ) := by exact_mod_cast hsum_len
  have hne_ℓ : (Finset.univ : Finset (Fin ℓ)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  have hq_ge : 1 ≤ q := by
    have : (0 : ℝ) < (2 : ℝ) ^ d' - 1 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ d' := by
        exact_mod_cast (show 2 ^ 1 ≤ 2 ^ d' from Nat.pow_le_pow_right (by omega) hd')
      linarith
    dsimp [q]
    linarith [show (0 : ℝ) ≤ 1 / ((2 : ℝ) ^ d' - 1) by positivity]
  have hj := jensen_rpow hq_ge (Finset.univ : Finset (Fin ℓ)) hne_ℓ
    (fun i ↦ (len i : ℝ)) (fun _ _ ↦ by positivity)
  rw [hsum_lenR, Finset.card_univ, Fintype.card_fin] at hj
  have hj' : (n : ℝ) ^ q / (ℓ : ℝ) ^ (1 / ((2 : ℝ) ^ d' - 1)) ≤
      ∑ i : Fin ℓ, (len i : ℝ) ^ q := by
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hden : (ℓ : ℝ) ^ q = (ℓ : ℝ) * (ℓ : ℝ) ^ (1 / ((2 : ℝ) ^ d' - 1)) := by
      rw [show q = 1 + 1 / ((2 : ℝ) ^ d' - 1) from rfl, Real.rpow_add hℓ_pos, Real.rpow_one]
    have hrpow_div :
        (ℓ : ℝ) * ((n : ℝ) / (ℓ : ℝ)) ^ q =
          (n : ℝ) ^ q / (ℓ : ℝ) ^ (1 / ((2 : ℝ) ^ d' - 1)) := by
      rw [Real.div_rpow hn_nn hℓ_pos.le, hden]
      have hpow_ne : (ℓ : ℝ) ^ (1 / ((2 : ℝ) ^ d' - 1)) ≠ 0 :=
        (Real.rpow_pos_of_pos hℓ_pos _).ne'
      field_simp [hℓ_pos.ne', hpow_ne]
    linarith [hj, hrpow_div]
  have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ham := lower_bound_sd_weighted_am_gm hd' hm hℓR hnR
  calc
    (1 / (8 * (m : ℝ))) * (n : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ (d' + 1) - 1))
        ≤ (ℓ : ℝ) ^ 2 / (45 * (m : ℝ)) +
            (1 / (8 * (m : ℝ))) * ((n : ℝ) ^ q / (ℓ : ℝ) ^ (1 / ((2 : ℝ) ^ d' - 1))) := ham
    _ ≤ (ℓ : ℝ) ^ 2 / (45 * (m : ℝ)) +
          (1 / (8 * (m : ℝ))) * ∑ i : Fin ℓ, (len i : ℝ) ^ q := by gcongr
    _ ≤ (totCard : ℝ) := hsum_blocks

private lemma lower_bound_sd_step {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d' m : ℕ} (hd' : 1 ≤ d') (hm : 2 ≤ m) (hn : 2 ≤ Fintype.card V)
    (hham : G.HasHamiltonianPath) (M : G.ShrubTree (d' + 1) m)
    (huniq : ¬ ∀ u v : V, M.childOf (by omega) u = M.childOf (by omega) v)
    (ih : ∀ (S : Set V) [Fintype S] [DecidableEq S] [DecidableRel (G.induce S).Adj],
      2 ≤ Fintype.card S → (G.induce S).HasHamiltonianPath →
      (G.induce S).HasTreeModel d' m →
      (1 / (8 * (m : ℝ))) * (Fintype.card S : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ d' - 1)) ≤
        ((G.induce S).edgeFinset.card : ℝ)) :
    (1 / (8 * (m : ℝ))) * (Fintype.card V : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ (d' + 1) - 1)) ≤
      (G.edgeFinset.card : ℝ) := by
  let _ : DecidableEq M.Node := Classical.decEq M.Node
  have hd_pos : 1 ≤ d' + 1 := by omega
  obtain ⟨_, _, p, hp⟩ := hham
  let c : V → M.Node := M.childOf hd_pos
  let runs := contiguousRuns c p.support
  let ℓ : ℕ := runs.length
  have hsupp_ne : p.support ≠ [] := Walk.support_ne_nil p
  have hruns_ne : runs ≠ [] := contiguousRuns_ne_nil c hsupp_ne
  have hspec := contiguousRuns_mem_spec c p.support
  have hℓ_ge2 : 2 ≤ ℓ := by
    by_contra hlt
    have hℓ1 : ℓ = 1 := by
      have : 0 < ℓ := List.length_pos_of_ne_nil hruns_ne
      omega
    obtain ⟨⟨a, blk⟩, hruns_eq⟩ := List.length_eq_one_iff.mp hℓ1
    have hflat : (runs.map Prod.snd).flatten = p.support := contiguousRuns_flatten c p.support
    rw [hruns_eq, List.map_singleton, List.flatten_singleton] at hflat
    have hmem_a : (a, blk) ∈ runs := by rw [hruns_eq]; simp
    have hall : ∀ v : V, c v = a := fun v ↦ (hspec (a, blk) hmem_a).2 v (hflat ▸ hp.mem_support v)
    exact huniq fun u v ↦ (hall u).trans (hall v).symm
  let crossEdges : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ crossEdgeBool c e
  let blockEdges : Fin ℓ → Finset (Sym2 V) := fun i ↦
    G.edgeFinset.filter fun e ↦ blockEdgeBool runs[i].2.toFinset e
  obtain ⟨hblock_card, htotal_nat⟩ :=
    card_crossEdges_add_sum_blockEdges_le (G := G) c p.support hp.isPath.support_nodup
  have hcross_lin_nat := crossEdges_lower_bound_linear c p.support
    hp.isPath.support_nodup p.isChain_adj_support
  have hcross_quad := crossEdges_lower_bound_quad hd_pos M p.support
    hp.isPath.support_nodup p.isChain_adj_support
  have hblock_ind : ∀ i : Fin ℓ,
      (1 / (8 * (m : ℝ))) * (runs[i].2.length : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ d' - 1)) ≤
        ((blockEdges i).card : ℝ) +
          (if runs[i].2.length = 1 then 1 / (8 * (m : ℝ)) else 0) := by
    intro i
    have hbi_ne : runs[i].2 ≠ [] := (hspec runs[i] (List.getElem_mem i.isLt)).1
    have hbi_nd : runs[i].2.Nodup :=
      (contiguousRuns_blocks_nodup c hp.isPath.support_nodup).1 runs[i]
        (List.getElem_mem i.isLt)
    have hbi_ch : runs[i].2.IsChain G.Adj :=
      (contiguousRuns_blocks_isChain c p.isChain_adj_support).1 runs[i]
        (List.getElem_mem i.isLt)
    have hcard_i : Fintype.card (runs[i].2.toFinset : Set V) = runs[i].2.length := by
      rw [← Set.toFinset_card, ← List.toFinset_card_of_nodup hbi_nd]
      congr 1
      ext x
      simp
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (List.length_pos_of_ne_nil hbi_ne)) with h1 | h2
    · have hlen1 : runs[i].2.length = 1 := h1.symm
      simp only [hlen1, ↓reduceIte, Nat.cast_one, Real.one_rpow, mul_one]
      linarith [show (0 : ℝ) ≤ ((blockEdges i).card : ℝ) by positivity]
    · have hlen2 : 2 ≤ runs[i].2.length := h2
      have hne_set : (runs[i].2.toFinset : Set V).Nonempty := by
        obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hbi_ne
        exact ⟨w, List.mem_toFinset.mpr hw⟩
      let w0 : V := runs[i].2.head hbi_ne
      have hchild : M.isTree.IsChild M.root M.root runs[i].1 := by
        have hcw : M.childOf hd_pos w0 = runs[i].1 :=
          (hspec runs[i] (List.getElem_mem i.isLt)).2 w0 (List.head_mem hbi_ne)
        simpa [hcw] using M.isChild_childOf hd_pos w0
      have hsub_sec : ∀ v ∈ (runs[i].2.toFinset : Set V),
          M.leaf v ∈ M.isTree.sector M.root runs[i].1 := by
        intro v hv
        have hcv : M.childOf hd_pos v = runs[i].1 :=
          (hspec runs[i] (List.getElem_mem i.isLt)).2 v (List.mem_toFinset.mp hv)
        simpa [hcv] using M.mem_sector_childOf hd_pos v
      have hsd_i : (G.induce (runs[i].2.toFinset : Set V)).HasTreeModel d' m :=
        hasTreeModel_iff.mpr ⟨M.induceSubDepthOfMemSector hd_pos hchild hne_set hsub_sec⟩
      have hham_i : (G.induce (runs[i].2.toFinset : Set V)).HasHamiltonianPath :=
        hasHamiltonianPath_induce_of_isChain runs[i].2 hbi_ne hbi_nd hbi_ch
      have hih_i := ih (runs[i].2.toFinset : Set V) (hcard_i ▸ hlen2) hham_i hsd_i
      rw [hcard_i, hblock_card i] at hih_i
      have hnot1 : runs[i].2.length ≠ 1 := by omega
      simp only [hnot1, ↓reduceIte, add_zero]
      exact hih_i
  have hsum_len : ∑ i : Fin ℓ, runs[i].2.length = Fintype.card V := by
    have h1 : ∑ i : Fin ℓ, runs[i].2.length = p.support.length :=
      sum_runs_length_eq_support_length c p.support
    have hps : p.support.length = Fintype.card V := by
      rw [Walk.length_support, hp.length_eq]
      exact Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card V)
    exact h1.trans hps
  exact lower_bound_sd_combine (fun i ↦ runs[i].2.length) (fun i ↦ (blockEdges i).card)
    hd' hm hℓ_ge2 hn hcross_lin_nat hcross_quad htotal_nat hsum_len hblock_ind

private theorem lower_bound_sd_aux.{u} (d : ℕ) (hd : 1 ≤ d) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {m : ℕ}, 2 ≤ m → 2 ≤ Fintype.card V → G.HasHamiltonianPath → G.HasTreeModel d m →
      (1 / (8 * (m : ℝ))) * (Fintype.card V : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ d - 1)) ≤
        (G.edgeFinset.card : ℝ) := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro V _ _ G _ m hm hn hham hsd
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hnd_le : G.neighborhoodDiversity ≤ m := hsd.neighborhoodDiversity_le_of_depth_one
    have hnd_pos : 1 ≤ G.neighborhoodDiversity := one_le_neighborhoodDiversity G
    have hlow := lower_bound_nd hn hham
    have hndR_pos : (0 : ℝ) < (G.neighborhoodDiversity : ℝ) := by exact_mod_cast hnd_pos
    have hndR_le : (G.neighborhoodDiversity : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnd_le
    have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hsq : (Fintype.card V : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ 1 - 1)) =
        (Fintype.card V : ℝ) ^ 2 := by
      have hexp : (1 + 1 / ((2 : ℝ) ^ 1 - 1) : ℝ) = (2 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    rw [hsq]
    have hfrac1 : (1 / (8 * (m : ℝ))) * (Fintype.card V : ℝ) ^ 2 ≤
        (Fintype.card V : ℝ) ^ 2 / (4 * (m : ℝ)) := by
      have hn_nonneg : 0 ≤ (Fintype.card V : ℝ) ^ 2 := by positivity
      calc
        (1 / (8 * (m : ℝ))) * (Fintype.card V : ℝ) ^ 2
            ≤ (1 / (4 * (m : ℝ))) * (Fintype.card V : ℝ) ^ 2 := by
              gcongr
              linarith
        _ = (Fintype.card V : ℝ) ^ 2 / (4 * (m : ℝ)) := by ring
    have hfrac2 : (Fintype.card V : ℝ) ^ 2 / (4 * (m : ℝ)) ≤
        (Fintype.card V : ℝ) ^ 2 / (4 * (G.neighborhoodDiversity : ℝ)) := by
      gcongr
    exact hfrac1.trans (hfrac2.trans hlow)
  | succ d' hd' ih =>
    intro V _ _ G _ m hm hn hham hsd
    have hd_pos : 1 ≤ d' + 1 := by omega
    obtain ⟨M⟩ := hasTreeModel_iff.mp hsd
    by_cases huniq : ∀ u v : V, M.childOf hd_pos u = M.childOf hd_pos v
    · have hsub : G.HasTreeModel d' m :=
        hasTreeModel_iff.mpr ⟨M.subDepthOfUniqueChild hd_pos huniq⟩
      have hih := ih hm hn hham hsub
      have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ Fintype.card V)
      have h2d'_gt : (1 : ℝ) < (2 : ℝ) ^ d' := by
        have : (2 : ℝ) ≤ (2 : ℝ) ^ d' := by
          exact_mod_cast (show 2 ^ 1 ≤ 2 ^ d' from Nat.pow_le_pow_right (by omega) hd')
        linarith
      have hexp_le : (1 + 1 / ((2 : ℝ) ^ (d' + 1) - 1) : ℝ) ≤ 1 + 1 / ((2 : ℝ) ^ d' - 1) := by
        have h1 : (0 : ℝ) < (2 : ℝ) ^ d' - 1 := by linarith
        have h2 : (2 : ℝ) ^ d' - 1 ≤ (2 : ℝ) ^ (d' + 1) - 1 := by
          rw [pow_succ']
          linarith
        gcongr
      have hrpow := Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
      have hm_pos : (0 : ℝ) ≤ 1 / (8 * (m : ℝ)) := by positivity
      exact (mul_le_mul_of_nonneg_left hrpow hm_pos).trans hih
    · exact lower_bound_sd_step hd' hm hn hham M huniq
        (fun S _ _ _ hcardS hhamS hsdS ↦ ih hm hcardS hhamS hsdS)

/-- **Theorem 13** (`thm:lower_bound_sd`, `arXiv:2506.22269v1`, Section 3):
Every traceable finite simple graph `G` on `n ≥ 2` vertices admitting a `(d, m)`-tree-model
(`1 ≤ d`, `2 ≤ m`) has at least `(1 / (16 * m)) * n ^ (1 + 1 / (2 ^ d - 1))` edges. -/
theorem lower_bound_sd {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d m : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d)
    (hn : 2 ≤ Fintype.card V) (hham : G.HasHamiltonianPath)
    (hsd : G.HasTreeModel d m) :
    (1 / (16 * (m : ℝ))) *
        (Fintype.card V : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ d - 1)) ≤
      (G.edgeFinset.card : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h16 : (1 / (16 * (m : ℝ))) ≤ 1 / (8 * (m : ℝ)) := by
    gcongr
    linarith
  have hrpow_nn : 0 ≤ (Fintype.card V : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ d - 1)) := by positivity
  exact (mul_le_mul_of_nonneg_right h16 hrpow_nn).trans (lower_bound_sd_aux d hd hm hn hham hsd)

end LowerBound

/-! ### 2. Upper Bound via Iterated Root-Fan Gluing -/

section UpperBound

private def gammaSd : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | d + 1 => 4 * gammaSd d + 32

private lemma gammaSd_succ {d : ℕ} (hd : 1 ≤ d) :
    gammaSd (d + 1) = 4 * gammaSd d + 32 := by
  cases d with
  | zero => omega
  | succ k => rfl

private lemma gammaSd_le_three_mul_four_pow_sub {d : ℕ} (hd : 1 ≤ d) :
    gammaSd d ≤ 3 * 4 ^ d - 11 := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [gammaSd]
  | succ k hk ih =>
    have h4 : 4 ≤ 4 ^ k := Nat.le_self_pow (by omega) 4
    have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    rw [gammaSd_succ hk]
    omega

private lemma gammaSd_le_two_pow {d : ℕ} (hd : 1 ≤ d) :
    gammaSd d ≤ 2 ^ (2 * d + 2) := by
  have h1 := gammaSd_le_three_mul_four_pow_sub hd
  have h2 : 4 ^ (d + 1) = 2 ^ (2 * d + 2) := by
    rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul]
    ring_nf
  have hpow : 4 ^ (d + 1) = 4 * 4 ^ d := by ring
  omega

private lemma walk_head_support {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.head (Walk.support_ne_nil p) = u := by
  cases p <;> rfl

private lemma walk_getLast_support {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.getLast (Walk.support_ne_nil p) = v := by
  induction p with
  | nil => rfl
  | cons _ q ih =>
    simp [Walk.support_cons, List.getLast_cons (Walk.support_ne_nil q), ih]

private lemma shrubFanGraph_hasHamiltonianPath {V' : Type*} [DecidableEq V']
    {G' : SimpleGraph V'} {s m' : ℕ} (hs : 1 ≤ s) (c : Fin s × V' → Fin m')
    (topRel : Fin m' → Fin m' → Prop) {u' v' : V'} {p' : G'.Walk u' v'}
    (hp' : p'.IsHamiltonian)
    (htop : ∀ i j : Fin s, i ≠ j →
      topRel (c (i, v')) (c (j, u')) ∧ topRel (c (j, u')) (c (i, v'))) :
    (shrubFanGraph G' c topRel).HasHamiltonianPath := by
  let G := shrubFanGraph G' c topRel
  let φ : Fin s → G' →g G := fun i ↦
    ⟨fun x ↦ (i, x), fun h ↦ by simp [G, shrubFanGraph_adj, h]⟩
  have hchain_aux : ∀ idx : List (Fin s), idx.Nodup →
      (idx.flatMap fun i ↦ p'.support.map (fun x ↦ (i, x))).IsChain G.Adj := by
    intro idx hnd
    induction idx with
    | nil => simp
    | cons i rest ih =>
      rw [List.nodup_cons] at hnd
      have ih_rest := ih hnd.2
      rw [List.flatMap_cons]
      have hsingle : (p'.support.map fun x ↦ (i, x)).IsChain G.Adj := by
        simpa [φ, Walk.support_map] using (p'.map (φ i)).isChain_adj_support
      cases rest with
      | nil => simpa using hsingle
      | cons j rest' =>
        rw [List.isChain_append]
        refine ⟨hsingle, ih_rest, fun x hx y hy ↦ ?_⟩
        have hx_eq : x = (i, v') := by
          have hlast : (p'.support.map fun z ↦ (i, z)).getLast? = some (i, v') := by
            rw [List.getLast?_map, List.getLast?_eq_some_getLast (Walk.support_ne_nil p'),
              walk_getLast_support p']
            rfl
          rw [hlast] at hx
          exact (Option.some.inj hx).symm
        have hy_eq : y = (j, u') := by
          have hhead : (p'.support.map fun z ↦ (j, z)).head? = some (j, u') := by
            rw [List.head?_map, List.head?_eq_some_head (Walk.support_ne_nil p'),
              walk_head_support p']
            rfl
          rw [List.flatMap_cons, List.head?_append, hhead] at hy
          simp only [Option.some_or] at hy
          exact (Option.some.inj hy).symm
        subst hx_eq
        subst hy_eq
        have hij : i ≠ j := fun heq ↦ hnd.1 (heq ▸ List.mem_cons_self)
        simpa [G, shrubFanGraph_adj, hij] using htop i j hij
  let L : List (Fin s × V') :=
    (List.finRange s).flatMap fun i ↦ p'.support.map (fun x ↦ (i, x))
  have hL_ne : L ≠ [] := by
    intro hnil
    have hmem : ((⟨0, hs⟩ : Fin s), u') ∈ L := by
      rw [List.mem_flatMap]
      exact ⟨⟨0, hs⟩, List.mem_finRange _, List.mem_map.mpr ⟨u', p'.start_mem_support, rfl⟩⟩
    rw [hnil] at hmem
    simp at hmem
  have hL_nd : L.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
    · exact hp'.isPath.support_nodup.map fun _ _ h ↦ (Prod.mk.inj h).2
    · refine (List.nodup_finRange s).imp ?_
      intro i j hij z hzi hzj
      rw [List.mem_map] at hzi hzj
      obtain ⟨_, _, rfl⟩ := hzi
      obtain ⟨_, _, hzeq⟩ := hzj
      exact hij (Prod.mk.inj hzeq).1.symm
  have hL_chain : L.IsChain G.Adj := hchain_aux (List.finRange s) (List.nodup_finRange s)
  let p := Walk.ofSupport L hL_ne hL_chain
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def, Walk.support_ofSupport]
    exact hL_nd
  refine ⟨L.head hL_ne, L.getLast hL_ne, p, hp_path.isHamiltonian_of_mem fun ⟨i, x⟩ ↦ ?_⟩
  rw [Walk.support_ofSupport]
  rw [List.mem_flatMap]
  exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨x, hp'.mem_support x, rfl⟩⟩

private lemma shrubFanGraph_card_edgeFinset_le {V' : Type*} [Fintype V']
    {G' : SimpleGraph V'} [DecidableRel G'.Adj] {s m' : ℕ} (c : Fin s × V' → Fin m')
    (topRel : Fin m' → Fin m' → Prop) [DecidableRel topRel] (U : Finset V')
    (hU : ∀ i j : Fin s, ∀ x y : V', i ≠ j → topRel (c (i, x)) (c (j, y)) → x ∈ U ∧ y ∈ U) :
    (shrubFanGraph G' c topRel).edgeFinset.card ≤
      s * G'.edgeFinset.card + (s * U.card).choose 2 := by
  classical
  let G := shrubFanGraph G' c topRel
  let fiberEdges : Fin s → Finset (Sym2 (Fin s × V')) := fun i ↦
    G'.edgeFinset.map
      ⟨Sym2.map (fun x ↦ (i, x)), Sym2.map.injective fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let T : Finset (Fin s × V') := Finset.univ ×ˢ U
  let crossTopEdges : Finset (Sym2 (Fin s × V')) :=
    (⊤ : SimpleGraph T).edgeFinset.map
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hsub : G.edgeFinset ⊆ Finset.univ.biUnion fiberEdges ∪ crossTopEdges := by
    intro e he
    induction e using Sym2.ind with
    | _ p q =>
      rcases p with ⟨i, x⟩
      rcases q with ⟨j, y⟩
      rw [mem_edgeFinset, mem_edgeSet, shrubFanGraph_adj] at he
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte] at he
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩)
        refine Finset.mem_map.mpr ⟨s(x, y), by rw [mem_edgeFinset, mem_edgeSet]; exact he, ?_⟩
        simp
      · simp only [hij, ↓reduceIte] at he
        obtain ⟨hxU, hyU⟩ := hU i j x y hij he.1
        have hpT : (i, x) ∈ T := Finset.mem_product.mpr ⟨Finset.mem_univ _, hxU⟩
        have hqT : (j, y) ∈ T := Finset.mem_product.mpr ⟨Finset.mem_univ _, hyU⟩
        have hpq : (⟨(i, x), hpT⟩ : T) ≠ ⟨(j, y), hqT⟩ := fun h ↦
          hij (congrArg (fun z ↦ z.1.1) h)
        refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨s(⟨(i, x), hpT⟩, ⟨(j, y), hqT⟩),
          by rw [mem_edgeFinset, mem_edgeSet, top_adj]; exact hpq, ?_⟩)
        simp
  have hfiber_card : (Finset.univ.biUnion fiberEdges).card ≤ s * G'.edgeFinset.card := by
    calc
      (Finset.univ.biUnion fiberEdges).card
          ≤ ∑ i : Fin s, (fiberEdges i).card := Finset.card_biUnion_le
      _ = ∑ _i : Fin s, G'.edgeFinset.card := Finset.sum_congr rfl fun i _ ↦ Finset.card_map _
      _ = s * G'.edgeFinset.card := by simp
  have hcross_card : crossTopEdges.card = (s * U.card).choose 2 := by
    rw [Finset.card_map, card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe,
      Finset.card_product, Finset.card_univ, Fintype.card_fin]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

private lemma exists_traceable_sd_ge (d : ℕ) (hd : 1 ≤ d) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
        (_ : DecidableRel G.Adj),
        n ≤ Fintype.card V ∧ G.HasHamiltonianPath ∧ G.HasTreeModel d (2 ^ (d - 1)) ∧
          (G.edgeFinset.card : ℝ) ≤
            (gammaSd d : ℝ) * (n : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ d - 1)) := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro n hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨Fin n, inferInstance, inferInstance, ⊤, inferInstance,
      by simp, hasHamiltonianPath_top, hasTreeModel_one_top, ?_⟩
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have h2 : 2 * n.choose 2 ≤ 2 * n ^ 2 := by
      rw [Nat.choose_two_right]
      have hmul : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      have hev : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
      nlinarith [Nat.div_mul_cancel hev]
    have hnat : n.choose 2 ≤ n ^ 2 := by omega
    have hcast : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
    have hrpow : (n : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ 1 - 1)) = (n : ℝ) ^ 2 := by
      rw [show (1 + 1 / ((2 : ℝ) ^ 1 - 1) : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hgamma1 : (gammaSd 1 : ℝ) = 1 := by norm_num [gammaSd]
    rw [hgamma1, one_mul, hrpow]
    exact hcast
  | succ d' hd' ih =>
    intro n hn
    have h2d'_ge : (2 : ℝ) ≤ (2 : ℝ) ^ d' := by
      exact_mod_cast (show 2 ^ 1 ≤ 2 ^ d' from Nat.pow_le_pow_right (by omega) hd')
    have hk_pos : (0 : ℝ) < (2 : ℝ) ^ d' - 1 := by linarith
    have hk1_pos : (0 : ℝ) < (2 : ℝ) ^ (d' + 1) - 1 := by
      rw [pow_succ']
      linarith
    let α : ℝ := ((2 : ℝ) ^ d' - 1) / ((2 : ℝ) ^ (d' + 1) - 1)
    let β : ℝ := (2 : ℝ) ^ d' / ((2 : ℝ) ^ (d' + 1) - 1)
    have hα_pos : 0 < α := div_pos hk_pos hk1_pos
    have hα_le1 : α ≤ 1 := (div_le_one hk1_pos).mpr (by rw [pow_succ']; linarith)
    have hαβ : 1 - α = β := by
      dsimp [α, β]
      field_simp [hk1_pos.ne']
      rw [pow_succ']
      ring
    have h2β : 2 * β = 1 + 1 / ((2 : ℝ) ^ (d' + 1) - 1) := by
      dsimp [β]
      field_simp [hk1_pos.ne']
      rw [pow_succ']
      ring
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnα_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1R hα_pos.le
    let n' : ℕ := Nat.floor ((n : ℝ) ^ α)
    have hn'1 : 1 ≤ n' := Nat.le_floor (by simpa using hnα_ge1)
    have hn'R_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast hn'1
    have hn'_le : (n' : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (by positivity)
    have hn'_ge_half : (n : ℝ) ^ α / 2 ≤ (n' : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ α)
      have h1 : (1 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'1
      dsimp [n'] at h1 ⊢
      linarith
    obtain ⟨V', _, _, G', _, hn'V', hham', hsd', hedge'⟩ := ih n' hn'1
    let s : ℕ := Nat.ceil ((n : ℝ) / (n' : ℝ))
    have hs1 : 1 ≤ s := by
      have hpos : (0 : ℝ) < (n : ℝ) / (n' : ℝ) := div_pos (by linarith) hn'R_pos
      have hs_pos : (0 : ℝ) < (s : ℝ) := hpos.trans_le (Nat.le_ceil _)
      exact_mod_cast (show (0 : ℕ) < s by exact_mod_cast hs_pos)
    have hn_le_sn' : n ≤ s * n' := by
      have hceil : (n : ℝ) / (n' : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
      have hmul : (n : ℝ) ≤ (s : ℝ) * (n' : ℝ) := (div_le_iff₀ hn'R_pos).mp hceil
      exact_mod_cast (show ((n : ℕ) : ℝ) ≤ ((s * n' : ℕ) : ℝ) by simpa [Nat.cast_mul] using hmul)
    have hs_ub : (s : ℝ) ≤ 4 * (n : ℝ) ^ β := by
      have hnα_le_n : (n : ℝ) ^ α ≤ (n : ℝ) := by
        calc
          (n : ℝ) ^ α ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1R hα_le1
          _ = (n : ℝ) := Real.rpow_one _
      have hn'_le_n : (n' : ℝ) ≤ (n : ℝ) := hn'_le.trans hnα_le_n
      have hdiv_ge1 : (1 : ℝ) ≤ (n : ℝ) / (n' : ℝ) := (one_le_div hn'R_pos).mpr hn'_le_n
      have hs_lt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) / (n' : ℝ) by linarith)
      have hs_le2 : (s : ℝ) ≤ 2 * ((n : ℝ) / (n' : ℝ)) := by
        dsimp [s]
        linarith
      have hdiv_ub : (n : ℝ) / (n' : ℝ) ≤ 2 * (n : ℝ) ^ β := by
        have h1 : (n : ℝ) / (n' : ℝ) ≤ (n : ℝ) / ((n : ℝ) ^ α / 2) := by
          gcongr
        have h2 : (n : ℝ) / ((n : ℝ) ^ α / 2) = 2 * (n : ℝ) ^ β := by
          rw [← hαβ, Real.rpow_sub (by linarith : (0 : ℝ) < (n : ℝ)), Real.rpow_one]
          have hpow_ne : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by linarith) α).ne'
          field_simp [hpow_ne]
        exact h1.trans_eq h2
      linarith
    obtain ⟨u', v', p', hp'⟩ := hham'
    obtain ⟨M'⟩ := hasTreeModel_iff.mp hsd'
    have hmul_pow : 2 * 2 ^ (d' - 1) = 2 ^ d' := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hd']
    let eCol : Fin 2 × Fin (2 ^ (d' - 1)) ≃ Fin (2 ^ d') :=
      finProdFinEquiv.trans (finCongr hmul_pow)
    let proj : Fin (2 ^ d') → Fin (2 ^ (d' - 1)) := fun k ↦ (eCol.symm k).2
    let topRel : Fin (2 ^ d') → Fin (2 ^ d') → Prop :=
      fun a b ↦ (eCol.symm a).1 = 1 ∧ (eCol.symm b).1 = 1
    let c : Fin s × V' → Fin (2 ^ d') :=
      fun p ↦ eCol (if p.2 = u' ∨ p.2 = v' then 1 else 0, M'.color p.2)
    let G := shrubFanGraph G' c topRel
    have hcard_ge : n ≤ Fintype.card (Fin s × V') := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact hn_le_sn'.trans (Nat.mul_le_mul_left s hn'V')
    have hham_G : G.HasHamiltonianPath := by
      refine shrubFanGraph_hasHamiltonianPath hs1 c topRel hp' (fun i j _ ↦ ?_)
      simp [topRel, c]
    have hsd_G : G.HasTreeModel (d' + 1) (2 ^ ((d' + 1) - 1)) := by
      have hc_proj : ∀ p, proj (c p) = M'.color p.2 := fun p ↦ by simp [proj, c]
      have htop_symm : ∀ a b, topRel a b ↔ topRel b a := fun a b ↦ and_comm
      have h : G.HasTreeModel (d' + 1) (2 ^ d') :=
        hasTreeModel_iff.mpr ⟨M'.fan hs1 proj c hc_proj topRel htop_symm⟩
      simpa using h
    let U : Finset V' := {u', v'}
    have hU :
        ∀ i j : Fin s, ∀ x y : V', i ≠ j → topRel (c (i, x)) (c (j, y)) → x ∈ U ∧ y ∈ U := by
      intro i j x y _ hrel
      simp only [topRel, c, Equiv.symm_apply_apply] at hrel
      have hx : x = u' ∨ x = v' := by
        by_contra hnot
        simp [hnot] at hrel
      have hy : y = u' ∨ y = v' := by
        by_contra hnot
        simp [hnot] at hrel
      exact ⟨by rcases hx with rfl | rfl <;> simp [U],
        by rcases hy with rfl | rfl <;> simp [U]⟩
    have hedge_nat : G.edgeFinset.card ≤ s * G'.edgeFinset.card + (2 * s).choose 2 := by
      have h1 := shrubFanGraph_card_edgeFinset_le (G' := G') c topRel U hU
      have hU2 : U.card ≤ 2 := Finset.card_le_two
      have hch : (s * U.card).choose 2 ≤ (2 * s).choose 2 :=
        Nat.choose_le_choose 2 (by nlinarith [hU2])
      exact h1.trans (Nat.add_le_add_left hch _)
    have hedge'_R : (G'.edgeFinset.card : ℝ) ≤ (gammaSd d' : ℝ) * (n : ℝ) ^ β := by
      have hexp_eq : α * (1 + 1 / ((2 : ℝ) ^ d' - 1)) = β := by
        dsimp [α, β]
        field_simp [hk_pos.ne', hk1_pos.ne']
        ring
      have hrpow_le : (n' : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ d' - 1)) ≤ (n : ℝ) ^ β := by
        calc
          (n' : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ d' - 1))
              ≤ ((n : ℝ) ^ α) ^ (1 + 1 / ((2 : ℝ) ^ d' - 1)) := by
                gcongr
          _ = (n : ℝ) ^ (α * (1 + 1 / ((2 : ℝ) ^ d' - 1))) :=
              (Real.rpow_mul (by positivity) _ _).symm
          _ = (n : ℝ) ^ β := by rw [hexp_eq]
      exact hedge'.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
    have hn2β : ((n : ℝ) ^ β) ^ 2 = (n : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ (d' + 1) - 1)) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ β) 2, ← Real.rpow_mul (by positivity)]
      rw [Nat.cast_ofNat, mul_comm, h2β]
    have hedge_R : (G.edgeFinset.card : ℝ) ≤
        (gammaSd (d' + 1) : ℝ) * (n : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ (d' + 1) - 1)) := by
      have hch_nat : (2 * s).choose 2 ≤ 2 * s ^ 2 := by
        rw [Nat.choose_two_right]
        have hmul : 2 * s * (2 * s - 1) ≤ 2 * s * (2 * s) :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
        have hev : 2 ∣ 2 * s * (2 * s - 1) := dvd_mul_of_dvd_left (dvd_mul_right 2 s) _
        nlinarith [Nat.div_mul_cancel hev]
      have hedge_nat' : G.edgeFinset.card ≤ s * G'.edgeFinset.card + 2 * s ^ 2 :=
        hedge_nat.trans (Nat.add_le_add_left hch_nat _)
      have hedge_cast : (G.edgeFinset.card : ℝ) ≤
          (s : ℝ) * (G'.edgeFinset.card : ℝ) + 2 * (s : ℝ) ^ 2 := by
        exact_mod_cast hedge_nat'
      have hpart1 : (s : ℝ) * (G'.edgeFinset.card : ℝ) ≤
          4 * (gammaSd d' : ℝ) * ((n : ℝ) ^ β) ^ 2 := by
        calc
          (s : ℝ) * (G'.edgeFinset.card : ℝ)
              ≤ (4 * (n : ℝ) ^ β) * ((gammaSd d' : ℝ) * (n : ℝ) ^ β) :=
                mul_le_mul hs_ub hedge'_R (by positivity) (by positivity)
          _ = 4 * (gammaSd d' : ℝ) * ((n : ℝ) ^ β) ^ 2 := by ring
      have hpart2 : 2 * (s : ℝ) ^ 2 ≤ 32 * ((n : ℝ) ^ β) ^ 2 := by
        have hsq : (s : ℝ) ^ 2 ≤ (4 * (n : ℝ) ^ β) ^ 2 := by
          nlinarith [hs_ub, show (0 : ℝ) ≤ (s : ℝ) by positivity]
        linarith
      have hgamma : (gammaSd (d' + 1) : ℝ) = 4 * (gammaSd d' : ℝ) + 32 := by
        rw [gammaSd_succ hd']
        push_cast
        ring
      calc
        (G.edgeFinset.card : ℝ) ≤ (s : ℝ) * (G'.edgeFinset.card : ℝ) + 2 * (s : ℝ) ^ 2 :=
          hedge_cast
        _ ≤ (4 * (gammaSd d' : ℝ) + 32) * ((n : ℝ) ^ β) ^ 2 := by linarith [hpart1, hpart2]
        _ = (gammaSd (d' + 1) : ℝ) * (n : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ (d' + 1) - 1)) := by
          rw [hgamma, hn2β]
    exact ⟨Fin s × V', inferInstance, inferInstance, G, inferInstance,
      hcard_ge, hham_G, hsd_G, hedge_R⟩

private lemma induce_prefix_of_hasHamiltonianPath {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {N : ℕ} (hN1 : 1 ≤ N) (hN : N ≤ Fintype.card V)
    (hham : G.HasHamiltonianPath) {d m : ℕ} (hsd : G.HasTreeModel d m) :
    ∃ (G0 : SimpleGraph (Fin N)) (_ : DecidableRel G0.Adj),
      G0.HasHamiltonianPath ∧ G0.HasTreeModel d m ∧ G0.edgeFinset.card ≤ G.edgeFinset.card := by
  classical
  obtain ⟨_, _, p, hp⟩ := hham
  let l : List V := p.support.take N
  have hlen_supp : p.support.length = Fintype.card V := by
    rw [Walk.length_support, hp.length_eq]
    omega
  have hl_len : l.length = N := List.length_take_of_le (hlen_supp ▸ hN)
  have hl_ne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hl_nd : l.Nodup := hp.isPath.support_nodup.take
  have hl_chain : l.IsChain G.Adj := p.isChain_adj_support.take N
  let S : Finset V := l.toFinset
  have hS_card : S.card = N := by
    rw [List.toFinset_card_of_nodup hl_nd, hl_len]
  have hS_ne : (S : Set V).Nonempty := by
    rw [Finset.coe_nonempty, ← Finset.card_pos]
    omega
  have hham_S : (G.induce (S : Set V)).HasHamiltonianPath :=
    hasHamiltonianPath_induce_of_isChain l hl_ne hl_nd hl_chain
  have hsd_S : (G.induce (S : Set V)).HasTreeModel d m := hsd.induce hS_ne
  let e : (S : Set V) ≃ Fin N := Fintype.equivFinOfCardEq (by simp [hS_card])
  let G0 : SimpleGraph (Fin N) := (G.induce (S : Set V)).comap e.symm
  let instDec : DecidableRel G0.Adj := inferInstance
  let eIso : G.induce (S : Set V) ≃g G0 :=
    { toFun := e
      invFun := e.symm
      left_inv := e.symm_apply_apply
      right_inv := e.apply_symm_apply
      map_rel_iff' := by simp [G0] }
  have hham_G0 : G0.HasHamiltonianPath := eIso.hasHamiltonianPath_iff.mp hham_S
  have hsd_G0 : G0.HasTreeModel d m := eIso.hasTreeModel_iff.mp hsd_S
  have hedge_le : G0.edgeFinset.card ≤ G.edgeFinset.card := by
    let f : Sym2 (Fin N) ↪ Sym2 V :=
      ⟨Sym2.map (fun x : Fin N ↦ (e.symm x).1),
        Sym2.map.injective (Subtype.val_injective.comp e.symm.injective)⟩
    have hsub : G0.edgeFinset.map f ⊆ G.edgeFinset := by
      intro s hs
      rw [Finset.mem_map] at hs
      obtain ⟨s', hs', rfl⟩ := hs
      induction s' using Sym2.ind with
      | _ a b =>
        simp only [f, Function.Embedding.coeFn_mk, Sym2.map_mk, mem_edgeFinset, mem_edgeSet]
        rw [mem_edgeFinset, mem_edgeSet] at hs'
        exact hs'
    simpa [Finset.card_map] using Finset.card_le_card hsub
  exact ⟨G0, instDec, hham_G0, hsd_G0, hedge_le⟩

/-- **Theorem 14** (`thm:upper_bound_sd`, `arXiv:2506.22269v1`, Section 3):
For every `d ≥ 1` and infinitely many `n`, there exists a traceable graph `G` on `n` vertices
admitting a `(d, 2 ^ (d - 1))`-tree-model and having at most
`2 ^ (2 * d + 2) * n ^ (1 + 1 / (2 ^ d - 1))` edges. -/
theorem upper_bound_sd {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      N ≤ n ∧ G.HasHamiltonianPath ∧ G.HasTreeModel d (2 ^ (d - 1)) ∧
        (G.edgeFinset.card : ℝ) ≤
          (2 : ℝ) ^ (2 * d + 2) * (n : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ d - 1)) := by
  let n : ℕ := max 1 N
  have hn1 : 1 ≤ n := le_max_left 1 N
  have hnN : N ≤ n := le_max_right 1 N
  obtain ⟨V, _, _, G_big, _, hcard, hham_big, hsd_big, hedge_big⟩ :=
    exists_traceable_sd_ge d hd n hn1
  obtain ⟨G, instDec, hham, hsd, hedge_le⟩ :=
    induce_prefix_of_hasHamiltonianPath hn1 hcard hham_big hsd_big
  have hgamma : (gammaSd d : ℝ) ≤ (2 : ℝ) ^ (2 * d + 2) := by
    exact_mod_cast gammaSd_le_two_pow hd
  have hrpow_nn : 0 ≤ (n : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ d - 1)) := by positivity
  have hedge_R : (G.edgeFinset.card : ℝ) ≤
      (2 : ℝ) ^ (2 * d + 2) * (n : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ d - 1)) := by
    have hcast : (G.edgeFinset.card : ℝ) ≤ (G_big.edgeFinset.card : ℝ) := by
      exact_mod_cast hedge_le
    exact hcast.trans (hedge_big.trans (mul_le_mul_of_nonneg_right hgamma hrpow_nn))
  exact ⟨n, G, instDec, hnN, hham, hsd, hedge_R⟩

end UpperBound

end Papers.arxiv_2506_22269
