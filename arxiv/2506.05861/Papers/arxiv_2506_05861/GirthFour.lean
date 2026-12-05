module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystal Guo, Gordon F. Royle, "Cubic graphs
   with no eigenvalues in the interval (-2,0)", arXiv:2506.05861 (v1),
   https://arxiv.org/abs/2506.05861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05861.GirthFourCorona
public import Papers.arxiv_2506_05861.GirthFourExtension

import Mathlib.Tactic.FinCases

/-!
# No `C₂` Lemma, `c1lemma`, and Girth-Four Classification (`arXiv:2506.05861v1`)

This module completes the formalization of `girth4NEW.tex:1-660` (`arXiv:2506.05861v1`):

- **No `C₂` Lemma** (`fig:corc2`, `girth4NEW.tex:308-326`): no `4`-cycle in a finite connected
  cubic graph of girth `4` without eigenvalues in `(-2, 0)` has corona `C₂`.
- **Lemma `c1lemma`** (`fig:corc1`, `girth4NEW.tex:332-368`): when `G` is not isomorphic to
  `K₃,₃`, every `4`-cycle has an induced `C₁` corona (`IsInducedCoronaC1 G u v`).
- **Girth-`4` Classification Theorem** (`girth4NEW.tex:464-497`): `G ≃g K₃,₃` or
  `∃ n ≥ 2, G ≃g cubicFamilyGraph n`.

## Main declarations

- `Papers.«arxiv-2506.05861».not_isCoronaC2_of_egirth`,
  `Papers.«arxiv-2506.05861».not_isCoronaC2`: ruling out `C₂` coronas.
- `Papers.«arxiv-2506.05861».c1lemma`: every `4`-cycle has induced `C₁` corona unless
  `G ≃g K₃,₃`.
- `Papers.«arxiv-2506.05861».girthFour_classification`: main girth-`4` classification theorem.

## Source correspondence

- `girth4NEW.tex` (`308-326`, `\label{fig:corc2}`): `not_isCoronaC2`.
- `girth4NEW.tex` (`332-368`, `\label{c1lemma}`, `\label{fig:corc1}`): `c1lemma`.
- `girth4NEW.tex` (`464-497`, `\label{fig:xtendgadget}`): `girthFour_classification`.

-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2506_05861

/-! ### 1. Ruling Out `C₂` and Inducing `C₁` (`fig:corc2`, `c1lemma`) -/

section NoC2AndC1Lemma

private lemma thirdNeighbor_one_eq_three_of_iso_k33
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (e : G ≃g SimpleGraph.completeEquipartiteGraph 2 3)
    (hreg : G.IsRegularOfDegree 3) (hegirth : (4 : ℕ∞) ≤ G.egirth)
    {u : ZMod 4 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 4, G.Adj (u t) (u (t + 1))) :
    thirdNeighbor G hreg (by decide) u hu_inj hu_adj 1 =
      thirdNeighbor G hreg (by decide) u hu_inj hu_adj 3 := by
  let v := thirdNeighbor G hreg (by decide) u hu_inj hu_adj
  have hv_out := thirdNeighbor_notMem_range_of_egirth hreg (by decide) hegirth hu_inj hu_adj
  have h01 : (e (u 0)).1 ≠ (e (u 1)).1 :=
    (SimpleGraph.completeEquipartiteGraph_adj).mp (e.map_adj_iff.mpr (hu_adj 0))
  have h21 : (e (u 2)).1 ≠ (e (u 1)).1 :=
    (SimpleGraph.completeEquipartiteGraph_adj).mp (e.map_adj_iff.mpr (hu_adj 1).symm)
  have hv1_1 : (e (v 1)).1 ≠ (e (u 1)).1 :=
    (SimpleGraph.completeEquipartiteGraph_adj).mp
      (e.map_adj_iff.mpr (thirdNeighbor_adj hreg (by decide) hu_inj hu_adj 1).symm)
  have h30 : (e (u 3)).1 ≠ (e (u 0)).1 :=
    (SimpleGraph.completeEquipartiteGraph_adj).mp (e.map_adj_iff.mpr (hu_adj 3))
  have hv3_3 : (e (v 3)).1 ≠ (e (u 3)).1 :=
    (SimpleGraph.completeEquipartiteGraph_adj).mp
      (e.map_adj_iff.mpr (thirdNeighbor_adj hreg (by decide) hu_inj hu_adj 3).symm)
  have eq_of_ne : ∀ a b c : Fin 2, a ≠ b → c ≠ b → c = a := by
    intro a b c hab hcb; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  have h20 : (e (u 2)).1 = (e (u 0)).1 := eq_of_ne _ _ _ h01 h21
  have hv10 : (e (v 1)).1 = (e (u 0)).1 := eq_of_ne _ _ _ h01 hv1_1
  have hv30 : (e (v 3)).1 = (e (u 0)).1 :=
    eq_of_ne (e (u 0)).1 (e (u 3)).1 (e (v 3)).1 h30.symm hv3_3
  let xs : Fin 4 → V := fun i ↦ match i with | 0 => u 0 | 1 => u 2 | 2 => v 1 | 3 => v 3
  have hfst : ∀ i : Fin 4, (e (xs i)).1 = (e (u 0)).1 := by
    intro i; fin_cases i <;> simp [xs, h20, hv10, hv30]
  obtain ⟨i, j, hij, hsnd⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin 4 ↦ (e (xs i)).2) (by decide)
  have heq : xs i = xs j := e.injective (Prod.ext ((hfst i).trans (hfst j).symm) hsnd)
  have hv1_ne_u : ∀ t, v 1 ≠ u t := fun t h ↦ hv_out 1 ⟨t, h.symm⟩
  have hu_ne_v1 : ∀ t, u t ≠ v 1 := fun t h ↦ hv_out 1 ⟨t, h⟩
  have hv3_ne_u : ∀ t, v 3 ≠ u t := fun t h ↦ hv_out 3 ⟨t, h.symm⟩
  have hu_ne_v3 : ∀ t, u t ≠ v 3 := fun t h ↦ hv_out 3 ⟨t, h⟩
  fin_cases i <;> fin_cases j <;> dsimp only [xs] at heq
  all_goals
    first
    | exact absurd rfl hij
    | exact absurd (hu_inj heq) (by decide)
    | exact absurd heq (hv1_ne_u _)
    | exact absurd heq (hu_ne_v1 _)
    | exact absurd heq (hv3_ne_u _)
    | exact absurd heq (hu_ne_v3 _)
    | exact heq
    | exact heq.symm

private lemma not_adj_symm {V : Type*} {G : SimpleGraph V} {x y : V}
    (h : ¬ G.Adj x y) : ¬ G.Adj y x :=
  fun h' ↦ h h'.symm

private lemma no_c2_pair_contradiction
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hegirth : (4 : ℕ∞) ≤ G.egirth)
    (hspec : NoEigenvaluesInOpenNegTwoZero G)
    {u0 u2 a a' b b' : V} (hu02 : u0 ≠ u2)
    (hnb_a : G.neighborFinset a = {u0, u2, a'})
    (hnb_b : G.neighborFinset b = {u0, u2, b'})
    (hb_u0 : b ≠ u0) (hb_u2 : b ≠ u2)
    (ha'_u0 : a' ≠ u0) (ha'_u2 : a' ≠ u2) (hb'_u0 : b' ≠ u0) (hb'_u2 : b' ≠ u2)
    (hab : a ≠ b) (ha'b' : a' ≠ b') (hnot_a'b' : ¬ G.Adj a' b') : False := by
  have ha_adj0 : G.Adj a u0 := by
    have : u0 ∈ G.neighborFinset a := by rw [hnb_a]; simp
    simpa [SimpleGraph.mem_neighborFinset] using this
  have ha_adj2 : G.Adj a u2 := by
    have : u2 ∈ G.neighborFinset a := by rw [hnb_a]; simp
    simpa [SimpleGraph.mem_neighborFinset] using this
  have ha_adj' : G.Adj a a' := by
    have : a' ∈ G.neighborFinset a := by rw [hnb_a]; simp
    simpa [SimpleGraph.mem_neighborFinset] using this
  have hb_adj0 : G.Adj b u0 := by
    have : u0 ∈ G.neighborFinset b := by rw [hnb_b]; simp
    simpa [SimpleGraph.mem_neighborFinset] using this
  have hb_adj2 : G.Adj b u2 := by
    have : u2 ∈ G.neighborFinset b := by rw [hnb_b]; simp
    simpa [SimpleGraph.mem_neighborFinset] using this
  have hb_adj' : G.Adj b b' := by
    have : b' ∈ G.neighborFinset b := by rw [hnb_b]; simp
    simpa [SimpleGraph.mem_neighborFinset] using this
  have hnot_ab : ¬ G.Adj a b :=
    not_adj_of_neighborFinset_eq_triple hnb_a hb_u0 hb_u2 fun h ↦
      hnot_a'b' (h ▸ hb_adj')
  have hnot_ba' : ¬ G.Adj b a' := by
    intro hadj
    have hm : a' ∈ G.neighborFinset b := by simp [SimpleGraph.mem_neighborFinset, hadj]
    rw [hnb_b] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact ha'_u0 rfl
    · exact ha'_u2 rfl
    · exact ha'b' rfl
  have hnot_ab' : ¬ G.Adj a b' := by
    intro hadj
    have hm : b' ∈ G.neighborFinset a := by simp [SimpleGraph.mem_neighborFinset, hadj]
    rw [hnb_a] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact hb'_u0 rfl
    · exact hb'_u2 rfl
    · exact ha'b' rfl
  have hb'_ne_a : b' ≠ a := fun h ↦ hnot_ab (h ▸ hb_adj').symm
  have ha'_ne_b : a' ≠ b := fun h ↦ hnot_ab (h ▸ ha_adj')
  have hnot_u0_b' : ¬ G.Adj u0 b' := fun h ↦
    not_adj_of_common_neighbor_of_four_le_egirth hegirth hb_adj0 h hb_adj'.symm
  have hnot_u2_b' : ¬ G.Adj u2 b' := fun h ↦
    not_adj_of_common_neighbor_of_four_le_egirth hegirth hb_adj2 h hb_adj'.symm
  have hnot_u0_a' : ¬ G.Adj u0 a' := fun h ↦
    not_adj_of_common_neighbor_of_four_le_egirth hegirth ha_adj0 h ha_adj'.symm
  have hnot_u2_a' : ¬ G.Adj u2 a' := fun h ↦
    not_adj_of_common_neighbor_of_four_le_egirth hegirth ha_adj2 h ha_adj'.symm
  let α : ℝ := ((G.neighborFinset a' ∩ G.neighborFinset b').card : ℝ)
  refine not_noEigenvalues_four_alpha hreg (x₀ := a) (x₁ := a') (x₂ := b) (x₃ := b') (α := α)
    (Nat.cast_nonneg _) ?_ ?_ ?_ ?_ ?_ ?_ hspec
  · exact mMatrix_adj_of_egirth G hegirth ha_adj'
  · rw [mMatrix_apply_of_ne_of_not_adj G hab hnot_ab,
      card_inter_neighborFinset_of_eq_triple hnb_a hu02 ha'_u0.symm ha'_u2.symm]
    simp [hb_adj0, hb_adj2, hnot_ba']
  · rw [mMatrix_apply_of_ne_of_not_adj G hb'_ne_a.symm hnot_ab',
      card_inter_neighborFinset_of_eq_triple hnb_a hu02 ha'_u0.symm ha'_u2.symm]
    simp [not_adj_symm hnot_u0_b', not_adj_symm hnot_u2_b', not_adj_symm hnot_a'b']
  · rw [mMatrix_apply_of_ne_of_not_adj G ha'_ne_b (not_adj_symm hnot_ba'), Finset.inter_comm,
      card_inter_neighborFinset_of_eq_triple hnb_b hu02 hb'_u0.symm hb'_u2.symm]
    simp [not_adj_symm hnot_u0_a', not_adj_symm hnot_u2_a', hnot_a'b']
  · exact mMatrix_apply_of_ne_of_not_adj G ha'b' hnot_a'b'
  · exact mMatrix_adj_of_egirth G hegirth hb_adj'

/-- No `C₂` Lemma (`girth4NEW.tex:308-326`, extended-girth version): a finite connected cubic
graph `G` with `(4 : ℕ∞) ≤ G.egirth` and `NoEigenvaluesInOpenNegTwoZero G` has no `4`-cycle with
corona `C₂`. -/
theorem not_isCoronaC2_of_egirth
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected) (hegirth : (4 : ℕ∞) ≤ G.egirth)
    (hspec : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 4 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 4, G.Adj (u t) (u (t + 1))) :
    ¬ IsCoronaC2 (thirdNeighbor G hreg (by decide) u hu_inj hu_adj) := by
  suffices hmain : ∀ {u₀ : ZMod 4 → V} (hu₀_inj : Function.Injective u₀)
      (hu₀_adj : ∀ t : ZMod 4, G.Adj (u₀ t) (u₀ (t + 1))),
      let v₀ := thirdNeighbor G hreg (by decide) u₀ hu₀_inj hu₀_adj
      v₀ 0 = v₀ 2 → v₀ 1 = v₀ 3 by
    intro hc2
    rcases (isCoronaC2_iff _).mp hc2 with ⟨h02, h13⟩ | ⟨h13, h02⟩
    · exact h13 (hmain hu_inj hu_adj h02)
    · have hsh := hmain (injective_cycleShift hu_inj 1) (adj_cycleShift hu_adj 1)
        (by rw [thirdNeighbor_cycleShift hreg hu_inj hu_adj 1 0,
            thirdNeighbor_cycleShift hreg hu_inj hu_adj 1 2]; exact h13)
      rw [thirdNeighbor_cycleShift hreg hu_inj hu_adj 1 1,
        thirdNeighbor_cycleShift hreg hu_inj hu_adj 1 3] at hsh
      exact h02 hsh.symm
  intro u₀ hu₀_inj hu₀_adj v₀ hv02
  by_contra hv13
  have hv_out := thirdNeighbor_notMem_range_of_egirth hreg (by decide) hegirth hu₀_inj hu₀_adj
  have hv_adj : ∀ i : ZMod 4, G.Adj (u₀ i) (v₀ i) :=
    thirdNeighbor_adj hreg (by decide) hu₀_inj hu₀_adj
  have hu2_v0 : G.Adj (u₀ 2) (v₀ 0) := by rw [hv02]; exact hv_adj 2
  have hu02_ne : u₀ 0 ≠ u₀ 2 := hu₀_inj.ne (by decide)
  have hnk : IsEmpty (G ≃g SimpleGraph.completeEquipartiteGraph 2 3) :=
    ⟨fun e ↦ hv13 (thirdNeighbor_one_eq_three_of_iso_k33 e hreg hegirth hu₀_inj hu₀_adj)⟩
  obtain ⟨v0p, ⟨hv0p_adj, hv0p_ne0, hv0p_ne2⟩, _⟩ :=
    existsUnique_thirdNeighbor_of_two_adj hreg (hv_adj 0).symm hu2_v0.symm hu02_ne
  have hv0p_ne1 : v0p ≠ v₀ 1 := by
    rintro rfl
    let c : ZMod 4 → V := fun t ↦
      match t.val with | 0 => u₀ 0 | 1 => u₀ 1 | 2 => u₀ 2 | _ => v₀ 0
    have hc_inj : Function.Injective c := by
      have hv0_ne_u : ∀ t, v₀ 0 ≠ u₀ t := fun t h ↦ hv_out 0 ⟨t, h.symm⟩
      have hu_ne_v0 : ∀ t, u₀ t ≠ v₀ 0 := fun t h ↦ hv_out 0 ⟨t, h⟩
      intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only [c] at hij
      all_goals
        first
        | rfl
        | exact absurd (hu₀_inj hij) (by decide)
        | exact absurd hij (hu_ne_v0 _)
        | exact absurd hij (hv0_ne_u _)
    have hc_adj : ∀ t : ZMod 4, G.Adj (c t) (c (t + 1)) := by
      intro t; fin_cases t <;> dsimp only [c]
      · exact hu₀_adj 0
      · exact hu₀_adj 1
      · exact hu2_v0
      · exact (hv_adj 0).symm
    let w := thirdNeighbor G hreg (by decide) c hc_inj hc_adj
    have hw0 : w 0 = u₀ 3 := (existsUnique_thirdNeighbor hreg (by decide) c hc_inj hc_adj 0).unique
      ⟨thirdNeighbor_adj hreg (by decide) _ _ 0, thirdNeighbor_ne_prev hreg (by decide) _ _ 0,
       thirdNeighbor_ne_next hreg (by decide) _ _ 0⟩
      ⟨(hu₀_adj 3).symm, fun h ↦ hv_out 0 ⟨3, h⟩, hu₀_inj.ne (by decide)⟩
    have hw2 : w 2 = u₀ 3 := (existsUnique_thirdNeighbor hreg (by decide) c hc_inj hc_adj 2).unique
      ⟨thirdNeighbor_adj hreg (by decide) _ _ 2, thirdNeighbor_ne_prev hreg (by decide) _ _ 2,
       thirdNeighbor_ne_next hreg (by decide) _ _ 2⟩
      ⟨hu₀_adj 2, hu₀_inj.ne (by decide), fun h ↦ hv_out 0 ⟨3, h⟩⟩
    have hw1 : w 1 = v₀ 1 := (existsUnique_thirdNeighbor hreg (by decide) c hc_inj hc_adj 1).unique
      ⟨thirdNeighbor_adj hreg (by decide) _ _ 1, thirdNeighbor_ne_prev hreg (by decide) _ _ 1,
       thirdNeighbor_ne_next hreg (by decide) _ _ 1⟩
      ⟨hv_adj 1, fun h ↦ hv_out 1 ⟨0, h.symm⟩, fun h ↦ hv_out 1 ⟨2, h.symm⟩⟩
    have hw3 : w 3 = v₀ 1 := (existsUnique_thirdNeighbor hreg (by decide) c hc_inj hc_adj 3).unique
      ⟨thirdNeighbor_adj hreg (by decide) _ _ 3, thirdNeighbor_ne_prev hreg (by decide) _ _ 3,
       thirdNeighbor_ne_next hreg (by decide) _ _ 3⟩
      ⟨hv0p_adj, hv0p_ne2, hv0p_ne0⟩
    exact hnk.false (iso_completeEquipartiteGraph_two_three_of_isCoronaC3_of_egirth
      hreg hconn hegirth hspec hc_inj hc_adj ((isCoronaC3_iff w).mpr ⟨hw0.trans hw2.symm,
        hw1.trans hw3.symm⟩)).some
  have hv0p_ne3 : v0p ≠ v₀ 3 := by
    rintro rfl
    let c : ZMod 4 → V := fun t ↦
      match t.val with | 0 => u₀ 0 | 1 => u₀ 3 | 2 => u₀ 2 | _ => v₀ 0
    have hc_inj : Function.Injective c := by
      have hv0_ne_u : ∀ t, v₀ 0 ≠ u₀ t := fun t h ↦ hv_out 0 ⟨t, h.symm⟩
      have hu_ne_v0 : ∀ t, u₀ t ≠ v₀ 0 := fun t h ↦ hv_out 0 ⟨t, h⟩
      intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only [c] at hij
      all_goals
        first
        | rfl
        | exact absurd (hu₀_inj hij) (by decide)
        | exact absurd hij (hu_ne_v0 _)
        | exact absurd hij (hv0_ne_u _)
    have hc_adj : ∀ t : ZMod 4, G.Adj (c t) (c (t + 1)) := by
      intro t; fin_cases t <;> dsimp only [c]
      · exact (hu₀_adj 3).symm
      · exact (hu₀_adj 2).symm
      · exact hu2_v0
      · exact (hv_adj 0).symm
    let w := thirdNeighbor G hreg (by decide) c hc_inj hc_adj
    have hw0 : w 0 = u₀ 1 := (existsUnique_thirdNeighbor hreg (by decide) c hc_inj hc_adj 0).unique
      ⟨thirdNeighbor_adj hreg (by decide) _ _ 0, thirdNeighbor_ne_prev hreg (by decide) _ _ 0,
       thirdNeighbor_ne_next hreg (by decide) _ _ 0⟩
      ⟨hu₀_adj 0, fun h ↦ hv_out 0 ⟨1, h⟩, hu₀_inj.ne (by decide)⟩
    have hw2 : w 2 = u₀ 1 := (existsUnique_thirdNeighbor hreg (by decide) c hc_inj hc_adj 2).unique
      ⟨thirdNeighbor_adj hreg (by decide) _ _ 2, thirdNeighbor_ne_prev hreg (by decide) _ _ 2,
       thirdNeighbor_ne_next hreg (by decide) _ _ 2⟩
      ⟨(hu₀_adj 1).symm, hu₀_inj.ne (by decide), fun h ↦ hv_out 0 ⟨1, h⟩⟩
    have hw1 : w 1 = v₀ 3 := (existsUnique_thirdNeighbor hreg (by decide) c hc_inj hc_adj 1).unique
      ⟨thirdNeighbor_adj hreg (by decide) _ _ 1, thirdNeighbor_ne_prev hreg (by decide) _ _ 1,
       thirdNeighbor_ne_next hreg (by decide) _ _ 1⟩
      ⟨hv_adj 3, fun h ↦ hv_out 3 ⟨0, h.symm⟩, fun h ↦ hv_out 3 ⟨2, h.symm⟩⟩
    have hw3 : w 3 = v₀ 3 := (existsUnique_thirdNeighbor hreg (by decide) c hc_inj hc_adj 3).unique
      ⟨thirdNeighbor_adj hreg (by decide) _ _ 3, thirdNeighbor_ne_prev hreg (by decide) _ _ 3,
       thirdNeighbor_ne_next hreg (by decide) _ _ 3⟩
      ⟨hv0p_adj, hv0p_ne2, hv0p_ne0⟩
    exact hnk.false (iso_completeEquipartiteGraph_two_three_of_isCoronaC3_of_egirth
      hreg hconn hegirth hspec hc_inj hc_adj ((isCoronaC3_iff w).mpr ⟨hw0.trans hw2.symm,
        hw1.trans hw3.symm⟩)).some
  have hnb_u1 : G.neighborFinset (u₀ 1) = {u₀ 0, u₀ 2, v₀ 1} := by
    rw [cycle_neighborFinset_eq hreg hu₀_inj hu₀_adj 1,
      show (1 : ZMod 4) - 1 = 0 by decide, show (1 : ZMod 4) + 1 = 2 by decide]
  have hnb_u3 : G.neighborFinset (u₀ 3) = {u₀ 0, u₀ 2, v₀ 3} := by
    rw [cycle_neighborFinset_eq hreg hu₀_inj hu₀_adj 3,
      show (3 : ZMod 4) - 1 = 2 by decide, show (3 : ZMod 4) + 1 = 0 by decide,
      Finset.insert_comm]
  have hnb_v0 : G.neighborFinset (v₀ 0) = {u₀ 0, u₀ 2, v0p} :=
    neighborFinset_eq_of_three_adj hreg (hv_adj 0).symm hu2_v0.symm hv0p_adj
      hu02_ne hv0p_ne0.symm hv0p_ne2.symm
  have htri : ¬ (G.Adj (v₀ 1) (v₀ 3) ∧ G.Adj (v₀ 3) v0p ∧ G.Adj v0p (v₀ 1)) :=
    fun ⟨h1, h2, h3⟩ ↦ not_adj_of_common_neighbor_of_four_le_egirth hegirth h1 h2 h3
  by_cases h13 : G.Adj (v₀ 1) (v₀ 3)
  · by_cases h3p : G.Adj (v₀ 3) v0p
    · exact no_c2_pair_contradiction hreg hegirth hspec hu02_ne hnb_u1 hnb_v0
        (fun h ↦ hv_out 0 ⟨0, h.symm⟩) (fun h ↦ hv_out 0 ⟨2, h.symm⟩)
        (fun h ↦ hv_out 1 ⟨0, h.symm⟩) (fun h ↦ hv_out 1 ⟨2, h.symm⟩) hv0p_ne0 hv0p_ne2
        (fun h ↦ hv_out 0 ⟨1, h⟩) hv0p_ne1.symm (fun h ↦ htri ⟨h13, h3p, h.symm⟩)
    · exact no_c2_pair_contradiction hreg hegirth hspec hu02_ne hnb_u3 hnb_v0
        (fun h ↦ hv_out 0 ⟨0, h.symm⟩) (fun h ↦ hv_out 0 ⟨2, h.symm⟩)
        (fun h ↦ hv_out 3 ⟨0, h.symm⟩) (fun h ↦ hv_out 3 ⟨2, h.symm⟩) hv0p_ne0 hv0p_ne2
        (fun h ↦ hv_out 0 ⟨3, h⟩) hv0p_ne3.symm h3p
  · exact no_c2_pair_contradiction hreg hegirth hspec hu02_ne hnb_u1 hnb_u3
      (hu₀_inj.ne (by decide)) (hu₀_inj.ne (by decide))
      (fun h ↦ hv_out 1 ⟨0, h.symm⟩) (fun h ↦ hv_out 1 ⟨2, h.symm⟩)
      (fun h ↦ hv_out 3 ⟨0, h.symm⟩) (fun h ↦ hv_out 3 ⟨2, h.symm⟩)
      (hu₀_inj.ne (by decide)) hv13 h13

/-- No `C₂` Lemma (`girth4NEW.tex:308-326`, `G.girth = 4` form). -/
theorem not_isCoronaC2
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected) (hgirth : G.girth = 4)
    (hspec : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 4 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 4, G.Adj (u t) (u (t + 1))) :
    ¬ IsCoronaC2 (thirdNeighbor G hreg (by decide) u hu_inj hu_adj) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨_, heq, _⟩ := three_le_girth_of_isRegularOfDegree_three G hreg
  have hegirth : (4 : ℕ∞) ≤ G.egirth := by simp [← heq, hgirth]
  exact not_isCoronaC2_of_egirth hreg hconn hegirth hspec hu_inj hu_adj

/-- Lemma `c1lemma` (`girth4NEW.tex:332-368`, `fig:corc1`): if `G` is a finite connected cubic
graph of extended girth `≥ 4` with no eigenvalues in `(-2, 0)` and `G` is not isomorphic to
`K₃,₃`, then every `4`-cycle `u` has induced `C₁` corona (`IsInducedCoronaC1 G u v`). -/
theorem c1lemma
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected) (hegirth : (4 : ℕ∞) ≤ G.egirth)
    (hspec : NoEigenvaluesInOpenNegTwoZero G)
    (hnk : IsEmpty (G ≃g SimpleGraph.completeEquipartiteGraph 2 3))
    {u : ZMod 4 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 4, G.Adj (u t) (u (t + 1))) :
    IsInducedCoronaC1 G u (thirdNeighbor G hreg (by decide) u hu_inj hu_adj) := by
  have hcor : ∀ {u₀ : ZMod 4 → V} (hu₀_inj : Function.Injective u₀)
      (hu₀_adj : ∀ t : ZMod 4, G.Adj (u₀ t) (u₀ (t + 1))),
      let v₀ := thirdNeighbor G hreg (by decide) u₀ hu₀_inj hu₀_adj
      IsCoronaC1 v₀ ∧ Function.Injective (Sum.elim u₀ v₀) := by
    intro u₀ hu₀_inj hu₀_adj
    rcases (corona_trichotomy hreg hegirth hu₀_inj hu₀_adj).2 with hc3 | hc2 | ⟨hc1, hinj8⟩
    · exact False.elim (hnk.false (iso_completeEquipartiteGraph_two_three_of_isCoronaC3_of_egirth
        hreg hconn hegirth hspec hu₀_inj hu₀_adj hc3).some)
    · exact False.elim (not_isCoronaC2_of_egirth hreg hconn hegirth hspec hu₀_inj hu₀_adj hc2)
    · exact ⟨hc1, hinj8⟩
  have hadj02 : ∀ {u₀ : ZMod 4 → V} (hu₀_inj : Function.Injective u₀)
      (hu₀_adj : ∀ t : ZMod 4, G.Adj (u₀ t) (u₀ (t + 1))),
      G.Adj (thirdNeighbor G hreg (by decide) u₀ hu₀_inj hu₀_adj 0)
        (thirdNeighbor G hreg (by decide) u₀ hu₀_inj hu₀_adj 2) := by
    intro u₀ hu₀_inj hu₀_adj
    let v₀ := thirdNeighbor G hreg (by decide) u₀ hu₀_inj hu₀_adj
    obtain ⟨hc1, hinj8⟩ := hcor hu₀_inj hu₀_adj
    have hne_uv : ∀ i j, u₀ i ≠ v₀ j := fun i j h ↦ nomatch (@hinj8 (Sum.inl i) (Sum.inr j) h)
    have hne_vu : ∀ i j, v₀ i ≠ u₀ j := fun i j h ↦ nomatch (@hinj8 (Sum.inr i) (Sum.inl j) h)
    have hc1' := (isCoronaC1_iff v₀).mp hc1
    by_contra hnot02
    have hnot02' : ¬ G.Adj (v₀ 0) (v₀ 2) := hnot02
    have hnb_u0 : G.neighborFinset (u₀ 0) = {u₀ 3, u₀ 1, v₀ 0} := by
      rw [cycle_neighborFinset_eq hreg hu₀_inj hu₀_adj 0,
        show (0 : ZMod 4) - 1 = 3 by decide, show (0 : ZMod 4) + 1 = 1 by decide]
    have hnb_u2 : G.neighborFinset (u₀ 2) = {u₀ 1, u₀ 3, v₀ 2} := by
      rw [cycle_neighborFinset_eq hreg hu₀_inj hu₀_adj 2,
        show (2 : ZMod 4) - 1 = 1 by decide, show (2 : ZMod 4) + 1 = 3 by decide]
    have hu0_not_u2 : ¬ G.Adj (u₀ 0) (u₀ 2) :=
      (cycle_adj_iff_of_egirth hegirth u₀ hu₀_inj hu₀_adj 0 2).not.mpr (by decide)
    have hu0_not_v2 : ¬ G.Adj (u₀ 0) (v₀ 2) :=
      (cycle_adj_thirdNeighbor_iff_thirdNeighbor_eq hreg (by decide) hegirth hu₀_inj hu₀_adj 2 0
        ).not.mpr hc1'.1
    have hu2_not_v0 : ¬ G.Adj (u₀ 2) (v₀ 0) :=
      (cycle_adj_thirdNeighbor_iff_thirdNeighbor_eq hreg (by decide) hegirth hu₀_inj hu₀_adj 0 2
        ).not.mpr hc1'.1.symm
    have hv2_not_u1 : ¬ G.Adj (v₀ 2) (u₀ 1) := fun h ↦
      thirdNeighbor_ne_add_one_of_four_le_egirth hreg hegirth hu₀_inj hu₀_adj 1
        (by simpa [show (1 : ZMod 4) + 1 = 2 by decide] using
          (cycle_adj_thirdNeighbor_iff_thirdNeighbor_eq hreg (by decide) hegirth hu₀_inj hu₀_adj
            2 1).mp h.symm)
    have hv2_not_u3 : ¬ G.Adj (v₀ 2) (u₀ 3) := fun h ↦
      thirdNeighbor_ne_sub_one_of_four_le_egirth hreg hegirth hu₀_inj hu₀_adj 3
        (by simpa [show (3 : ZMod 4) - 1 = 2 by decide] using
          (cycle_adj_thirdNeighbor_iff_thirdNeighbor_eq hreg (by decide) hegirth hu₀_inj hu₀_adj
            2 3).mp h.symm)
    have hv0_not_u1 : ¬ G.Adj (v₀ 0) (u₀ 1) := fun h ↦
      thirdNeighbor_ne_add_one_of_four_le_egirth hreg hegirth hu₀_inj hu₀_adj 0
        (by simpa [show (0 : ZMod 4) + 1 = 1 by decide] using
          ((cycle_adj_thirdNeighbor_iff_thirdNeighbor_eq hreg (by decide) hegirth hu₀_inj hu₀_adj
            0 1).mp h.symm).symm)
    have hv0_not_u3 : ¬ G.Adj (v₀ 0) (u₀ 3) := fun h ↦
      thirdNeighbor_ne_sub_one_of_four_le_egirth hreg hegirth hu₀_inj hu₀_adj 0
        (by simpa [show (0 : ZMod 4) - 1 = 3 by decide] using
          ((cycle_adj_thirdNeighbor_iff_thirdNeighbor_eq hreg (by decide) hegirth hu₀_inj hu₀_adj
            0 3).mp h.symm).symm)
    have hu23 : G.Adj (u₀ 2) (u₀ 3) := hu₀_adj 2
    have hu21 : G.Adj (u₀ 2) (u₀ 1) := (hu₀_adj 1).symm
    let α : ℝ := ((G.neighborFinset (v₀ 0) ∩ G.neighborFinset (v₀ 2)).card : ℝ)
    refine not_noEigenvalues_four_alpha hreg (x₀ := u₀ 0) (x₁ := v₀ 0) (x₂ := u₀ 2) (x₃ := v₀ 2)
      (α := α) (Nat.cast_nonneg _) ?_ ?_ ?_ ?_ ?_ ?_ hspec
    · exact mMatrix_adj_of_egirth G hegirth
        (thirdNeighbor_adj hreg (by decide) hu₀_inj hu₀_adj 0)
    · rw [mMatrix_apply_of_ne_of_not_adj G (hu₀_inj.ne (by decide)) hu0_not_u2,
        card_inter_neighborFinset_of_eq_triple hnb_u0 (hu₀_inj.ne (by decide))
          (hne_uv 3 0) (hne_uv 1 0)]
      simp [hu23, hu21, hu2_not_v0]
    · rw [mMatrix_apply_of_ne_of_not_adj G (hne_uv 0 2) hu0_not_v2,
        card_inter_neighborFinset_of_eq_triple hnb_u0 (hu₀_inj.ne (by decide))
          (hne_uv 3 0) (hne_uv 1 0)]
      simp [hv2_not_u3, hv2_not_u1, not_adj_symm hnot02']
    · rw [mMatrix_apply_of_ne_of_not_adj G (hne_vu 0 2) (not_adj_symm hu2_not_v0),
        Finset.inter_comm,
        card_inter_neighborFinset_of_eq_triple hnb_u2 (hu₀_inj.ne (by decide))
          (hne_uv 1 2) (hne_uv 3 2)]
      simp [hv0_not_u1, hv0_not_u3, hnot02']
    · exact mMatrix_apply_of_ne_of_not_adj G hc1'.1 hnot02'
    · exact mMatrix_adj_of_egirth G hegirth
        (thirdNeighbor_adj hreg (by decide) hu₀_inj hu₀_adj 2)
  have h02 := hadj02 hu_inj hu_adj
  have h13 : G.Adj (thirdNeighbor G hreg (by decide) u hu_inj hu_adj 1)
      (thirdNeighbor G hreg (by decide) u hu_inj hu_adj 3) := by
    have hsh := hadj02 (injective_cycleShift hu_inj 1) (adj_cycleShift hu_adj 1)
    rw [thirdNeighbor_cycleShift hreg hu_inj hu_adj 1 0,
      thirdNeighbor_cycleShift hreg hu_inj hu_adj 1 2] at hsh
    exact hsh
  have hno_consec : ∀ i : ZMod 4,
      ¬ G.Adj (thirdNeighbor G hreg (by decide) u hu_inj hu_adj i)
        (thirdNeighbor G hreg (by decide) u hu_inj hu_adj (i + 1)) := by
    suffices h01 : ∀ {u₀ : ZMod 4 → V} (hu₀_inj : Function.Injective u₀)
        (hu₀_adj : ∀ t : ZMod 4, G.Adj (u₀ t) (u₀ (t + 1))),
        ¬ G.Adj (thirdNeighbor G hreg (by decide) u₀ hu₀_inj hu₀_adj 0)
          (thirdNeighbor G hreg (by decide) u₀ hu₀_inj hu₀_adj 1) by
      intro i
      have hsh := h01 (injective_cycleShift hu_inj i) (adj_cycleShift hu_adj i)
      rw [thirdNeighbor_cycleShift hreg hu_inj hu_adj i 0,
        thirdNeighbor_cycleShift hreg hu_inj hu_adj i 1, zero_add, add_comm 1 i] at hsh
      exact hsh
    intro u₀ hu₀_inj hu₀_adj hv01
    let v₀ := thirdNeighbor G hreg (by decide) u₀ hu₀_inj hu₀_adj
    obtain ⟨hc1, hinj8⟩ := hcor hu₀_inj hu₀_adj
    have hne_uv : ∀ i j, u₀ i ≠ v₀ j := fun i j h ↦ nomatch (@hinj8 (Sum.inl i) (Sum.inr j) h)
    have hc1' := (isCoronaC1_iff v₀).mp hc1
    have hv01' : G.Adj (v₀ 0) (v₀ 1) := hv01
    have hv02_adj : G.Adj (v₀ 0) (v₀ 2) := hadj02 hu₀_inj hu₀_adj
    have hv0_u0 : G.Adj (v₀ 0) (u₀ 0) := (thirdNeighbor_adj hreg (by decide) hu₀_inj hu₀_adj 0).symm
    have hv2_u2 : G.Adj (v₀ 2) (u₀ 2) := (thirdNeighbor_adj hreg (by decide) hu₀_inj hu₀_adj 2).symm
    have hu23 : G.Adj (u₀ 2) (u₀ 3) := hu₀_adj 2
    have hu21 : G.Adj (u₀ 2) (u₀ 1) := (hu₀_adj 1).symm
    have hnb_u0 : G.neighborFinset (u₀ 0) = {u₀ 3, u₀ 1, v₀ 0} := by
      rw [cycle_neighborFinset_eq hreg hu₀_inj hu₀_adj 0,
        show (0 : ZMod 4) - 1 = 3 by decide, show (0 : ZMod 4) + 1 = 1 by decide]
    have hnb_u1 : G.neighborFinset (u₀ 1) = {u₀ 0, u₀ 2, v₀ 1} := by
      rw [cycle_neighborFinset_eq hreg hu₀_inj hu₀_adj 1,
        show (1 : ZMod 4) - 1 = 0 by decide, show (1 : ZMod 4) + 1 = 2 by decide]
    have hnb_u2 : G.neighborFinset (u₀ 2) = {u₀ 1, u₀ 3, v₀ 2} := by
      rw [cycle_neighborFinset_eq hreg hu₀_inj hu₀_adj 2,
        show (2 : ZMod 4) - 1 = 1 by decide, show (2 : ZMod 4) + 1 = 3 by decide]
    have hnot_u0_u2 : ¬ G.Adj (u₀ 0) (u₀ 2) :=
      (cycle_adj_iff_of_egirth hegirth u₀ hu₀_inj hu₀_adj 0 2).not.mpr (by decide)
    have hnot_u0_v2 : ¬ G.Adj (u₀ 0) (v₀ 2) :=
      (cycle_adj_thirdNeighbor_iff_thirdNeighbor_eq hreg (by decide) hegirth hu₀_inj hu₀_adj 2 0
        ).not.mpr hc1'.1
    have hnot_u1_v0 : ¬ G.Adj (u₀ 1) (v₀ 0) :=
      (cycle_adj_thirdNeighbor_iff_thirdNeighbor_eq hreg (by decide) hegirth hu₀_inj hu₀_adj 0 1
        ).not.mpr (by simpa [show (0 : ZMod 4) + 1 = 1 by decide] using
          (thirdNeighbor_ne_add_one_of_four_le_egirth hreg hegirth hu₀_inj hu₀_adj 0).symm)
    have hnot_u1_v2 : ¬ G.Adj (u₀ 1) (v₀ 2) :=
      (cycle_adj_thirdNeighbor_iff_thirdNeighbor_eq hreg (by decide) hegirth hu₀_inj hu₀_adj 2 1
        ).not.mpr (by simpa [show (1 : ZMod 4) + 1 = 2 by decide] using
          thirdNeighbor_ne_add_one_of_four_le_egirth hreg hegirth hu₀_inj hu₀_adj 1)
    have hnot_u2_v0 : ¬ G.Adj (u₀ 2) (v₀ 0) :=
      (cycle_adj_thirdNeighbor_iff_thirdNeighbor_eq hreg (by decide) hegirth hu₀_inj hu₀_adj 0 2
        ).not.mpr hc1'.1.symm
    have hnot_v1_v2 : ¬ G.Adj (v₀ 1) (v₀ 2) := fun h ↦
      not_adj_of_common_neighbor_of_four_le_egirth hegirth hv01'.symm hv02_adj h.symm
    have hnot_u3_v2 : ¬ G.Adj (u₀ 3) (v₀ 2) :=
      (cycle_adj_thirdNeighbor_iff_thirdNeighbor_eq hreg (by decide) hegirth hu₀_inj hu₀_adj 2 3
        ).not.mpr (by simpa [show (3 : ZMod 4) - 1 = 2 by decide] using
          thirdNeighbor_ne_sub_one_of_four_le_egirth hreg hegirth hu₀_inj hu₀_adj 3)
    have hnot_u3_v0 : ¬ G.Adj (u₀ 3) (v₀ 0) :=
      (cycle_adj_thirdNeighbor_iff_thirdNeighbor_eq hreg (by decide) hegirth hu₀_inj hu₀_adj 0 3
        ).not.mpr (by simpa [show (0 : ZMod 4) - 1 = 3 by decide] using
          (thirdNeighbor_ne_sub_one_of_four_le_egirth hreg hegirth hu₀_inj hu₀_adj 0).symm)
    refine not_noEigenvalues_five_A hreg (x₀ := u₀ 0) (x₁ := u₀ 1) (x₂ := u₀ 2) (x₃ := v₀ 0)
      (x₄ := v₀ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hspec
    · exact mMatrix_adj_of_egirth G hegirth (hu₀_adj 0)
    · rw [mMatrix_apply_of_ne_of_not_adj G (hu₀_inj.ne (by decide)) hnot_u0_u2,
        card_inter_neighborFinset_of_eq_triple hnb_u0 (hu₀_inj.ne (by decide))
          (hne_uv 3 0) (hne_uv 1 0)]
      simp [hu23, hu21, hnot_u2_v0]
    · exact mMatrix_adj_of_egirth G hegirth hv0_u0.symm
    · rw [mMatrix_apply_of_ne_of_not_adj G (hne_uv 0 2) hnot_u0_v2,
        card_inter_neighborFinset_of_eq_triple hnb_u0 (hu₀_inj.ne (by decide))
          (hne_uv 3 0) (hne_uv 1 0)]
      simp [not_adj_symm hnot_u3_v2, not_adj_symm hnot_u1_v2, hv02_adj.symm]
    · exact mMatrix_adj_of_egirth G hegirth (hu₀_adj 1)
    · rw [mMatrix_apply_of_ne_of_not_adj G (hne_uv 1 0) hnot_u1_v0,
        card_inter_neighborFinset_of_eq_triple hnb_u1 (hu₀_inj.ne (by decide))
          (hne_uv 0 1) (hne_uv 2 1)]
      simp [hv0_u0, not_adj_symm hnot_u2_v0, hv01']
    · rw [mMatrix_apply_of_ne_of_not_adj G (hne_uv 1 2) hnot_u1_v2,
        card_inter_neighborFinset_of_eq_triple hnb_u1 (hu₀_inj.ne (by decide))
          (hne_uv 0 1) (hne_uv 2 1)]
      simp [not_adj_symm hnot_u0_v2, hv2_u2, not_adj_symm hnot_v1_v2]
    · rw [mMatrix_apply_of_ne_of_not_adj G (hne_uv 2 0) hnot_u2_v0,
        card_inter_neighborFinset_of_eq_triple hnb_u2 (hu₀_inj.ne (by decide))
          (hne_uv 1 2) (hne_uv 3 2)]
      simp [not_adj_symm hnot_u1_v0, not_adj_symm hnot_u3_v0, hv02_adj]
    · exact mMatrix_adj_of_egirth G hegirth hv2_u2.symm
    · exact mMatrix_adj_of_egirth G hegirth hv02_adj
  exact (isInducedCoronaC1_iff G u _).mpr
    ⟨(hcor hu_inj hu_adj).2, h02, h13, hno_consec⟩

end NoC2AndC1Lemma

/-! ### 2. Girth-Four Classification Theorem -/

section Classification

/-- Main Girth-`4` Classification Theorem (`girth4NEW.tex:464-497`): every finite
connected cubic graph `G` of girth `4` with no eigenvalues in `(-2, 0)` is isomorphic either to
`K₃,₃` (`SimpleGraph.completeEquipartiteGraph 2 3`) or to `cubicFamilyGraph n` for some `n ≥ 2`. -/
theorem girthFour_classification
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected)
    (hgirth : G.girth = 4) (hspec : NoEigenvaluesInOpenNegTwoZero G) :
    Nonempty (G ≃g SimpleGraph.completeEquipartiteGraph 2 3) ∨
      ∃ n ≥ 2, Nonempty (G ≃g cubicFamilyGraph n) := by
  by_cases hk : Nonempty (G ≃g SimpleGraph.completeEquipartiteGraph 2 3)
  · exact Or.inl hk
  · right
    have : Nonempty V := hconn.nonempty
    have hnk : IsEmpty (G ≃g SimpleGraph.completeEquipartiteGraph 2 3) :=
      not_nonempty_iff.mp hk
    obtain ⟨_, heq, _, c, hc, hlen⟩ := three_le_girth_of_isRegularOfDegree_three G hreg
    have hegirth : (4 : ℕ∞) ≤ G.egirth := by simp [← heq, hgirth]
    have hlen4 : c.length = 4 := hlen.trans hgirth
    obtain ⟨_, u', hu'_inj, hu'_adj⟩ := exists_cycleMap_of_isCycle hc
    have transport : ∀ {m : ℕ} (hm : m = 4) (w : ZMod m → V),
        Function.Injective w → (∀ t : ZMod m, G.Adj (w t) (w (t + 1))) →
        ∃ u : ZMod 4 → V, Function.Injective u ∧ ∀ t : ZMod 4, G.Adj (u t) (u (t + 1)) := by
      rintro _ rfl w hi ha; exact ⟨w, hi, ha⟩
    obtain ⟨u, hu_inj, hu_adj⟩ := transport hlen4 u' hu'_inj hu'_adj
    exact exists_iso_cubicFamilyGraph_of_isInducedCoronaC1 G hreg hconn hegirth hspec
      (fun w hw_inj hw_adj ↦ c1lemma hreg hconn hegirth hspec hnk hw_inj hw_adj)
      u hu_inj hu_adj

end Classification

end Papers.arxiv_2506_05861
