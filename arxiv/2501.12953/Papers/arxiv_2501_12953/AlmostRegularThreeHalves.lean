module

/- Source paper attribution (adapted work):
   Adapted from: Zichao Dong, Jun Gao, Hong Liu, "Bipartite Turán problems via graph gluing",
   arXiv:2501.12953, https://arxiv.org/abs/2501.12953 (DOI: https://doi.org/10.1112/blms.70243).
   Copyright © 2025 Zichao Dong, Jun Gao, Hong Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Jiang–Seiver Almost-Regular Subgraph Lemma at Exponent 3/2

This module formalizes the `10^3`-almost-regularization lemma at edge exponent `3 / 2` used in
Section 3.1 of Zichao Dong, Jun Gao, and Hong Liu, *Bipartite Turán problems via graph gluing*
(`arXiv:2501.12953`, citing Jiang–Seiver).

## Main declarations

- `SimpleGraph.exists_almostRegular_subgraph_three_halves`: every `n`-vertex graph (`n ≥ 2`) with
  at least `C * n^{3/2}` edges (`C ≥ 1`) contains a nonempty induced subgraph `G[S]` on
  `|S| ≥ n^{1/12}` vertices with `e(G[S]) ≥ (C / 3) * |S|^{3/2}` and `Δ(G[S]) ≤ 1000 * δ(G[S])`.

## Source correspondence

Corresponds to `turan_merge_arxiv.tex` (`arXiv:2501.12953`):
- `\label{lem:JiangSeiverK-almost}`:
  `Papers.arxiv_2501_12953.exists_almostRegular_subgraph_three_halves`.
-/

@[expose] public section

open Finset SimpleGraph
open scoped SimpleGraph

namespace Papers.arxiv_2501_12953

private lemma card_edgeFinset_induce_le_sq_div_two {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤ (S.card : ℝ) ^ 2 / 2 := by
  classical
  have h2e : 2 * (G.induce (S : Set V)).edgeFinset.card ≤ S.card * S.card := by
    calc 2 * (G.induce (S : Set V)).edgeFinset.card
        = ∑ v : S, (G.induce (S : Set V)).degree v :=
          (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _v : S, S.card := Finset.sum_le_sum fun v _ ↦ by
          have hlt := (G.induce (S : Set V)).degree_lt_card_verts v
          have hcard : Fintype.card (S : Set V) = S.card := Fintype.card_coe S; omega
      _ = S.card * S.card := by rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
  have h2eR : 2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast h2e
  linarith

private lemma card_edgeFinset_induce_eq_zero_of_card_le_one {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hS : S.card ≤ 1) :
    (G.induce (S : Set V)).edgeFinset.card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro e he
  induction e using Sym2.ind with | _ u v =>
    have hne : u.1 ≠ v.1 := (mem_edgeFinset.mp he).ne
    have hpair : ({u.1, v.1} : Finset V) ⊆ S := fun x hx ↦
      (mem_insert.mp hx).elim (· ▸ u.2) (fun h ↦ (mem_singleton.mp h) ▸ v.2)
    have hcard := card_le_card hpair; rw [card_pair hne] at hcard; omega

private lemma degree_induce_mono {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (hST : S ⊆ T) {v : V} (hv : v ∈ S) :
    (G.induce (S : Set V)).degree ⟨v, hv⟩ ≤ (G.induce (T : Set V)).degree ⟨v, hST hv⟩ := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn (fun w : S ↦ (⟨w.1, hST w.2⟩ : T))
    (fun w hw ↦ (mem_neighborFinset (G.induce (T : Set V)) ⟨v, hST hv⟩ ⟨w.1, hST w.2⟩).mpr
      ((mem_neighborFinset (G.induce (S : Set V)) ⟨v, hv⟩ w).mp hw))
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : T ↦ x.1) h))

private lemma card_edgeFinset_induce_erase_add {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {x : V} (hx : x ∈ S) :
    (G.induce ((S.erase x : Finset V) : Set V)).edgeFinset.card +
      (G.induce (S : Set V)).degree ⟨x, hx⟩ = (G.induce (S : Set V)).edgeFinset.card := by
  let e : G.induce ((S.erase x : Finset V) : Set V) ≃g
      (G.induce (S : Set V)).induce ({⟨x, hx⟩}ᶜ : Set S) :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨⟨y, mem_of_mem_erase hy⟩,
        by simpa [Subtype.ext_iff] using ne_of_mem_erase hy⟩
      invFun := fun ⟨⟨y, hyS⟩, hne⟩ ↦ ⟨y, mem_erase.mpr ⟨by simpa [Subtype.ext_iff] using hne, hyS⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, map_rel_iff' := Iff.rfl }
  have heq_inst : ∀ (H : SimpleGraph ({⟨x, hx⟩}ᶜ : Set S)) (i₁ i₂ : Fintype H.edgeSet),
      (@edgeFinset _ H i₁).card = (@edgeFinset _ H i₂).card := fun _ _ _ ↦
    congrArg Finset.card (by ext a; simp only [mem_edgeFinset])
  have h1' : (G.induce ((S.erase x : Finset V) : Set V)).edgeFinset.card =
      ((G.induce (S : Set V)).deleteIncidenceSet ⟨x, hx⟩).edgeFinset.card := by
    rw [e.card_edgeFinset_eq,
      ← card_edgeFinset_induce_compl_singleton (G.induce (S : Set V)) ⟨x, hx⟩]
    exact heq_inst _ _ _
  rw [h1', card_edgeFinset_deleteIncidenceSet (G.induce (S : Set V)) ⟨x, hx⟩]
  refine Nat.sub_add_cancel ?_
  rw [← card_incidenceFinset_eq_degree]
  exact card_le_card ((G.induce (S : Set V)).incidenceFinset_subset ⟨x, hx⟩)

private lemma peel_below_threshold {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (U : Finset V) :
    ∃ S ⊆ U,
      ((G.induce (U : Set V)).edgeFinset.card : ℝ) ≤
        ((G.induce (S : Set V)).edgeFinset.card : ℝ) + ((U.card - S.card : ℕ) : ℝ) * t ∧
      ∀ v : S, t ≤ ((G.induce (S : Set V)).degree v : ℝ) := by
  classical
  induction hk : U.card using Nat.strongRecOn generalizing U with
  | ind k ih =>
    by_cases hall : ∀ v : U, t ≤ ((G.induce (U : Set V)).degree v : ℝ)
    · exact ⟨U, Subset.rfl, by rw [← hk, Nat.sub_self]; simp, hall⟩
    · push Not at hall; obtain ⟨⟨v, hv⟩, hdeg⟩ := hall
      have hcard_er : (U.erase v).card = U.card - 1 := card_erase_of_mem hv
      have hpos : 1 ≤ U.card := card_pos.mpr ⟨v, hv⟩
      obtain ⟨S, hSU', hedge', hmin⟩ := ih (U.erase v).card (by omega) (U.erase v) rfl
      have hSU : S ⊆ U := hSU'.trans (erase_subset v U)
      have hScard : S.card ≤ (U.erase v).card := card_le_card hSU'
      have hsplit : ((G.induce ((U.erase v : Finset V) : Set V)).edgeFinset.card : ℝ) +
          ((G.induce (U : Set V)).degree ⟨v, hv⟩ : ℝ) =
          ((G.induce (U : Set V)).edgeFinset.card : ℝ) := by
        exact_mod_cast card_edgeFinset_induce_erase_add G U hv
      have hdiff : ((k - S.card : ℕ) : ℝ) = (((U.erase v).card - S.card : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show k - S.card = (U.erase v).card - S.card + 1 by omega)
      exact ⟨S, hSU, by rw [hdiff]; nlinarith, hmin⟩

private lemma card_edgeFinset_induce_subset_filter {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hAB : A ⊆ B) :
    (G.induce (A : Set V)).edgeFinset.card =
      ((G.induce (B : Set V)).edgeFinset.filter fun e ↦ ∀ w ∈ e, w.1 ∈ A).card := by
  refine Finset.card_bij (fun e _ ↦ e.map fun w : A ↦ (⟨w.1, hAB w.2⟩ : B)) ?_ ?_ ?_
  · intro e he; induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset] at he
      refine mem_filter.mpr ⟨mem_edgeFinset.mpr he, fun w hw ↦ ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact u.2; exact v.2]
  · intro e₁ _ e₂ _ h
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
        change s((⟨u₁.1, _⟩ : B), ⟨v₁.1, _⟩) = s(⟨u₂.1, _⟩, ⟨v₂.1, _⟩) at h
        rw [Sym2.eq_iff] at h ⊢
        exact h.imp
          (fun ⟨h1, h2⟩ ↦ ⟨Subtype.ext (congrArg (fun x : B ↦ x.1) h1),
            Subtype.ext (congrArg (fun x : B ↦ x.1) h2)⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨Subtype.ext (congrArg (fun x : B ↦ x.1) h1),
            Subtype.ext (congrArg (fun x : B ↦ x.1) h2)⟩)
  · intro e he; induction e using Sym2.ind with | _ u v =>
      rcases mem_filter.mp he with ⟨heB, hA⟩; rw [mem_edgeFinset] at heB
      exact ⟨s(⟨u.1, hA u (by simp)⟩, ⟨v.1, hA v (by simp)⟩), mem_edgeFinset.mpr heB, rfl⟩

private lemma card_edgeFinset_induce_union_split {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V} (hXY : Disjoint X Y) :
    (G.induce ((X ∪ Y : Finset V) : Set V)).edgeFinset.card =
      (G.induce (X : Set V)).edgeFinset.card + (G.induce (Y : Set V)).edgeFinset.card +
        ∑ u ∈ X, (Y.filter (G.Adj u ·)).card := by
  classical
  let E := (G.induce ((X ∪ Y : Finset V) : Set V)).edgeFinset
  let Ex := E.filter fun e ↦ ∀ w ∈ e, w.1 ∈ X
  let Ey := E.filter fun e ↦ ∀ w ∈ e, w.1 ∈ Y
  let Exy := E.filter fun e ↦ (∃ w ∈ e, w.1 ∈ X) ∧ (∃ w ∈ e, w.1 ∈ Y)
  have hExy_card : ∑ u ∈ X, (Y.filter (G.Adj u ·)).card = Exy.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun (p : Σ _ : V, V) (hp : p ∈ X.sigma fun u ↦ Y.filter (G.Adj u ·)) ↦
        s((⟨p.1, mem_union_left Y (mem_sigma.mp hp).1⟩ : ↑(X ∪ Y)),
          (⟨p.2, mem_union_right X (mem_filter.mp (mem_sigma.mp hp).2).1⟩ : ↑(X ∪ Y))))
      (fun ⟨u, v⟩ hp ↦ by
        rcases mem_sigma.mp hp with ⟨huX, hvY⟩; rcases mem_filter.mp hvY with ⟨hvY', hadj⟩
        exact mem_filter.mpr ⟨mem_edgeFinset.mpr hadj,
          ⟨⟨u, mem_union_left Y huX⟩, by simp, huX⟩, ⟨⟨v, mem_union_right X hvY'⟩, by simp, hvY'⟩⟩)
      (fun ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ h ↦ by
        rcases mem_sigma.mp hp₁ with ⟨hu₁, _⟩; rcases mem_sigma.mp hp₂ with ⟨_, hv₂⟩
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Sigma.ext (congrArg (fun x : ↑(X ∪ Y) ↦ x.1) h1)
            (heq_of_eq (congrArg (fun x : ↑(X ∪ Y) ↦ x.1) h2))
        · have hEq : u₁ = v₂ := congrArg (fun x : ↑(X ∪ Y) ↦ x.1) h1
          exact False.elim (Finset.disjoint_left.mp hXY hu₁ (hEq ▸ (mem_filter.mp hv₂).1)))
      (fun e he ↦ by
        induction e using Sym2.ind with | _ u v =>
          rcases mem_filter.mp he with ⟨heE, ⟨w₁, hw₁, hw₁X⟩, ⟨w₂, hw₂, hw₂Y⟩⟩
          rw [mem_edgeFinset] at heE
          rcases Sym2.mem_iff.mp hw₁ with hw1 | hw1 <;> rcases Sym2.mem_iff.mp hw₂ with hw2 | hw2
          · exact False.elim (Finset.disjoint_left.mp hXY (hw1 ▸ hw₁X) (hw2 ▸ hw₂Y))
          · exact ⟨⟨u.1, v.1⟩, mem_sigma.mpr ⟨hw1 ▸ hw₁X, mem_filter.mpr ⟨hw2 ▸ hw₂Y, heE⟩⟩, rfl⟩
          · exact ⟨⟨v.1, u.1⟩, mem_sigma.mpr ⟨hw1 ▸ hw₁X, mem_filter.mpr ⟨hw2 ▸ hw₂Y, heE.symm⟩⟩,
              Sym2.eq_swap⟩
          · exact False.elim (Finset.disjoint_left.mp hXY (hw1 ▸ hw₁X) (hw2 ▸ hw₂Y)))
  have hunion : E = Ex ∪ Ey ∪ Exy := by
    ext e; simp only [mem_union, Ex, Ey, Exy, mem_filter]
    refine ⟨fun heE ↦ ?_, fun h ↦ by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h⟩
    induction e using Sym2.ind with | _ u v =>
      rcases mem_union.mp u.2 with huX | huY <;> rcases mem_union.mp v.2 with hvX | hvY
      · left; left
        exact ⟨heE, fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
      · right; exact ⟨heE, ⟨u, by simp, huX⟩, ⟨v, by simp, hvY⟩⟩
      · right; exact ⟨heE, ⟨v, by simp, hvX⟩, ⟨u, by simp, huY⟩⟩
      · left; right
        exact ⟨heE, fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
  have hd1 : Disjoint Ex Ey := Finset.disjoint_left.mpr fun e hx hy ↦ by
    induction e using Sym2.ind with | _ u _ =>
      exact Finset.disjoint_left.mp hXY ((mem_filter.mp hx).2 u (by simp))
        ((mem_filter.mp hy).2 u (by simp))
  have hd2 : Disjoint (Ex ∪ Ey) Exy := Finset.disjoint_left.mpr fun e hxy hcr ↦ by
    rcases mem_filter.mp hcr with ⟨_, ⟨w₁, hw₁, hw₁X⟩, ⟨w₂, hw₂, hw₂Y⟩⟩
    exact (mem_union.mp hxy).elim
      (fun hx ↦ Finset.disjoint_left.mp hXY ((mem_filter.mp hx).2 w₂ hw₂) hw₂Y)
      (fun hy ↦ Finset.disjoint_left.mp hXY hw₁X ((mem_filter.mp hy).2 w₁ hw₁))
  rw [show (G.induce ((X ∪ Y : Finset V) : Set V)).edgeFinset.card = E.card from rfl, hunion,
    card_union_of_disjoint hd2, card_union_of_disjoint hd1,
    card_edgeFinset_induce_subset_filter G subset_union_left,
    card_edgeFinset_induce_subset_filter G subset_union_right, hExy_card]

private lemma exists_subset_crossing_ge_avg {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) {k : ℕ} (hk1 : 1 ≤ k)
    (hkY : k ≤ Y.card) :
    ∃ B ∈ Y.powersetCard k,
      k * (∑ u ∈ X, (Y.filter (G.Adj u ·)).card) ≤
        Y.card * (∑ u ∈ X, (B.filter (G.Adj u ·)).card) := by
  classical
  let Ω := Y.powersetCard k
  let f : Finset V → ℕ := fun B ↦ ∑ u ∈ X, (B.filter (G.Adj u ·)).card
  have hsum : ∑ B ∈ Ω, f B =
      (Y.card - 1).choose (k - 1) * ∑ u ∈ X, (Y.filter (G.Adj u ·)).card := by
    dsimp only [f]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcnt : ∀ B ∈ Ω, (B.filter (G.Adj u ·)).card =
        ∑ v ∈ Y.filter (G.Adj u ·), if v ∈ B then 1 else 0 := fun B hB ↦ by
      rw [Finset.sum_boole, Nat.cast_id]
      exact congrArg Finset.card (by
        ext v; simp only [mem_filter]
        exact ⟨fun ⟨hvB, hadj⟩ ↦ ⟨⟨(mem_powersetCard.mp hB).1 hvB, hadj⟩, hvB⟩,
          fun ⟨⟨_, hadj⟩, hvB⟩ ↦ ⟨hvB, hadj⟩⟩)
    rw [Finset.sum_congr rfl hcnt, Finset.sum_comm]
    have hdeg_v : ∀ v ∈ Y.filter (G.Adj u ·),
        (∑ B ∈ Ω, if v ∈ B then 1 else 0) = (Y.card - 1).choose (k - 1) := fun v hv ↦ by
      rw [Finset.sum_boole, Nat.cast_id]
      have hvY : v ∈ Y := (mem_filter.mp hv).1
      have hbij : (Ω.filter (v ∈ ·)).card = ((Y.erase v).powersetCard (k - 1)).card :=
        Finset.card_bij (fun B _ ↦ B.erase v)
          (fun B hB ↦ by
            rcases mem_filter.mp hB with ⟨hBΩ, hvB⟩; rcases mem_powersetCard.mp hBΩ with ⟨hBY, hBc⟩
            exact mem_powersetCard.mpr
              ⟨erase_subset_erase v hBY, by rw [card_erase_of_mem hvB, hBc]⟩)
          (fun B₁ hB₁ B₂ hB₂ heq ↦ by
            rw [← insert_erase (mem_filter.mp hB₁).2, ← insert_erase (mem_filter.mp hB₂).2, heq])
          (fun T hT ↦ by
            rcases mem_powersetCard.mp hT with ⟨hTY, hTcard⟩
            have hvT : v ∉ T := fun hv' ↦ (mem_erase.mp (hTY hv')).1 rfl
            exact ⟨insert v T, mem_filter.mpr ⟨mem_powersetCard.mpr
              ⟨insert_subset hvY (hTY.trans (erase_subset v Y)),
                by rw [card_insert_of_notMem hvT, hTcard]; omega⟩, mem_insert_self v T⟩,
              erase_insert hvT⟩)
      rw [hbij, card_powersetCard, card_erase_of_mem hvY]
    rw [Finset.sum_congr rfl hdeg_v, sum_const, smul_eq_mul, mul_comm]
  have hchoose : k * Y.card.choose k = Y.card * (Y.card - 1).choose (k - 1) := by
    have h := Nat.add_one_mul_choose_eq (Y.card - 1) (k - 1)
    rw [show Y.card - 1 + 1 = Y.card by omega, show k - 1 + 1 = k by omega] at h; linarith
  have hle : ∑ _B ∈ Ω, k * (∑ u ∈ X, (Y.filter (G.Adj u ·)).card) ≤ ∑ B ∈ Ω, Y.card * f B := by
    rw [sum_const, smul_eq_mul, card_powersetCard, ← Finset.mul_sum, hsum]
    rw [show Y.card.choose k * (k * ∑ u ∈ X, (Y.filter (G.Adj u ·)).card) =
      (k * Y.card.choose k) * ∑ u ∈ X, (Y.filter (G.Adj u ·)).card by ring, hchoose, mul_assoc]
  exact exists_le_of_sum_le (card_pos.mp (by rw [card_powersetCard]; exact Nat.choose_pos hkY)) hle

private lemma almostRegular_const_high : ((166 : ℝ) ^ ((7 : ℝ) / 5))⁻¹ ≤ 1 / 100 := by
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  have h := Real.rpow_le_rpow (by norm_num) (show (100 : ℝ) ^ 5 ≤ (166 : ℝ) ^ 7 by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 5)
  rw [← Real.rpow_natCast (100 : ℝ) 5, ← Real.rpow_natCast (166 : ℝ) 7,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at h
  norm_num at h; linarith

private lemma almostRegular_const_cross :
    (3 : ℝ) ^ ((7 : ℝ) / 5) / (2 * (166 : ℝ) ^ ((2 : ℝ) / 5)) ≤ 31 / 100 := by
  have h5 : ((3 : ℝ) ^ ((7 : ℝ) / 5)) ^ (5 : ℕ) ≤
      (31 / 100 * (2 * (166 : ℝ) ^ ((2 : ℝ) / 5))) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_pow, mul_pow,
      ← Real.rpow_natCast ((166 : ℝ) ^ ((2 : ℝ) / 5)) 5,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 166)]
    norm_num
  rw [div_le_iff₀ (by positivity)]
  by_contra hlt; push Not at hlt
  linarith [pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 5 ≠ 0)]

private lemma almostRegular_const_card :
    (1 : ℝ) ≤ Real.sqrt (2 / 3) * (2 : ℝ) ^ ((5 : ℝ) / 4) := by
  have h4 : (1 : ℝ) ^ (4 : ℕ) ≤ (Real.sqrt (2 / 3) * (2 : ℝ) ^ ((5 : ℝ) / 4)) ^ (4 : ℕ) := by
    rw [mul_pow, show (Real.sqrt (2 / 3)) ^ (4 : ℕ) = ((Real.sqrt (2 / 3)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ ((5 : ℝ) / 4)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  by_contra hlt; push Not at hlt
  linarith [pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)]

private lemma cross_edges_rpow_algebra {a h m : ℝ} (ha : 0 < a) (hh : 0 < h) (hm : 0 < m)
    (h166 : 166 * h ≤ a) :
    m * ((3 * h) ^ ((7 : ℝ) / 5) / a ^ ((7 : ℝ) / 5)) * (a / (2 * h)) ≤ (31 / 100 : ℝ) * m := by
  have hratio : h / a ≤ (166 : ℝ)⁻¹ := by
    rw [div_le_iff₀ ha, inv_mul_eq_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 166)]; linarith
  have hpow25 : (h / a) ^ ((2 : ℝ) / 5) ≤ ((166 : ℝ) ^ ((2 : ℝ) / 5))⁻¹ := by
    rw [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 166)]
    exact Real.rpow_le_rpow (by positivity) hratio (by norm_num)
  have hrew : m * ((3 * h) ^ ((7 : ℝ) / 5) / a ^ ((7 : ℝ) / 5)) * (a / (2 * h)) =
      (3 : ℝ) ^ ((7 : ℝ) / 5) / 2 * (h / a) ^ ((2 : ℝ) / 5) * m := by
    rw [Real.mul_rpow (by norm_num) hh.le, Real.div_rpow hh.le ha.le]
    have hh75 : h ^ ((7 : ℝ) / 5) = h * h ^ ((2 : ℝ) / 5) := by
      rw [← Real.rpow_one_add' hh.le (by norm_num)]; congr 1; norm_num
    have ha75 : a ^ ((7 : ℝ) / 5) = a * a ^ ((2 : ℝ) / 5) := by
      rw [← Real.rpow_one_add' ha.le (by norm_num)]; congr 1; norm_num
    rw [hh75, ha75]; field_simp [ha.ne', hh.ne', (by positivity : a ^ ((2 : ℝ) / 5) ≠ 0)]
  rw [hrew]
  calc (3 : ℝ) ^ ((7 : ℝ) / 5) / 2 * (h / a) ^ ((2 : ℝ) / 5) * m
      ≤ (3 : ℝ) ^ ((7 : ℝ) / 5) / 2 * ((166 : ℝ) ^ ((2 : ℝ) / 5))⁻¹ * m := by gcongr
    _ = (3 : ℝ) ^ ((7 : ℝ) / 5) / (2 * (166 : ℝ) ^ ((2 : ℝ) / 5)) * m := by ring
    _ ≤ (31 / 100 : ℝ) * m := mul_le_mul_of_nonneg_right almostRegular_const_cross hm.le

private lemma almostRegular_card_lb_aux {n a s m : ℝ} (hn1 : 1 ≤ n) (ha_pos : 0 < a)
    (hs_nn : 0 ≤ s) (ha_lb : (2 : ℝ) ^ ((5 : ℝ) / 3) * n ^ ((1 : ℝ) / 6) ≤ a)
    (hm_ge : a ^ ((3 : ℝ) / 2) ≤ m) (hs_edges : (1 / 3 : ℝ) * m ≤ s ^ 2 / 2) :
    n ^ ((1 : ℝ) / 12) ≤ s := by
  have hn_pos : 0 < n := by linarith
  have hS_sqrt : Real.sqrt (2 / 3) * a ^ ((3 : ℝ) / 4) ≤ s := by
    have h1 := Real.sqrt_le_sqrt (show (2 / 3 : ℝ) * a ^ ((3 : ℝ) / 2) ≤ s ^ 2 by linarith)
    rw [Real.sqrt_sq hs_nn, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (a ^ ((3 : ℝ) / 2)),
      ← Real.rpow_mul ha_pos.le, show ((3 : ℝ) / 2) * (1 / 2) = 3 / 4 by norm_num] at h1
    exact h1
  have ha34 : (2 : ℝ) ^ ((5 : ℝ) / 4) * n ^ ((1 : ℝ) / 8) ≤ a ^ ((3 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow (by positivity) ha_lb (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul hn_pos.le] at h1
    norm_num at h1; exact h1
  have hpow_le := Real.rpow_le_rpow_of_exponent_le hn1 (show (1 : ℝ) / 12 ≤ 1 / 8 by norm_num)
  calc n ^ ((1 : ℝ) / 12)
      ≤ 1 * n ^ ((1 : ℝ) / 8) := by linarith
    _ ≤ (Real.sqrt (2 / 3) * (2 : ℝ) ^ ((5 : ℝ) / 4)) * n ^ ((1 : ℝ) / 8) :=
        mul_le_mul_of_nonneg_right almostRegular_const_card (by positivity)
    _ = Real.sqrt (2 / 3) * ((2 : ℝ) ^ ((5 : ℝ) / 4) * n ^ ((1 : ℝ) / 8)) := by ring
    _ ≤ Real.sqrt (2 / 3) * a ^ ((3 : ℝ) / 4) := by gcongr
    _ ≤ s := hS_sqrt

private lemma almostRegular_a_lb_aux {n a m C : ℝ} (hn_pos : 0 < n) (ha_pos : 0 < a) (hC : 1 ≤ C)
    (hm_ge : C * n ^ ((1 : ℝ) / 10) * a ^ ((7 : ℝ) / 5) ≤ m) (hm_ub : m ≤ a ^ 2 / 2) :
    (2 : ℝ) ^ ((5 : ℝ) / 3) * n ^ ((1 : ℝ) / 6) ≤ a := by
  have h1 : 2 * n ^ ((1 : ℝ) / 10) ≤ a ^ ((3 : ℝ) / 5) := by
    have : 0 ≤ n ^ ((1 : ℝ) / 10) * a ^ ((7 : ℝ) / 5) := by positivity
    have hpow_eq : a ^ 2 = a ^ ((3 : ℝ) / 5) * a ^ ((7 : ℝ) / 5) := by
      rw [← Real.rpow_add ha_pos, ← Real.rpow_natCast a 2]; congr 1; norm_num
    have hpos75 : 0 < a ^ ((7 : ℝ) / 5) := by positivity
    nlinarith
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 5 / 3)
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn_pos.le,
    ← Real.rpow_mul ha_pos.le] at h2
  norm_num at h2; exact h2

private lemma almostRegular_low_edges_ge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (hA2 : 2 ≤ A.card)
    (hAmax : ∀ B : Finset V, 2 ≤ B.card →
      ((G.induce (B : Set V)).edgeFinset.card : ℝ) / (B.card : ℝ) ^ ((7 : ℝ) / 5) ≤
        ((G.induce (A : Set V)).edgeFinset.card : ℝ) / (A.card : ℝ) ^ ((7 : ℝ) / 5))
    (hm_pos : 0 < ((G.induce (A : Set V)).edgeFinset.card : ℝ)) :
    let d : ℝ := 2 * ((G.induce (A : Set V)).edgeFinset.card : ℝ) / (A.card : ℝ)
    let High : Finset V := A.filter fun v ↦
      ∃ hv : v ∈ A, 166 * d < ((G.induce (A : Set V)).degree ⟨v, hv⟩ : ℝ)
    (68 / 100 : ℝ) * ((G.induce (A : Set V)).edgeFinset.card : ℝ) ≤
      ((G.induce ((A \ High : Finset V) : Set V)).edgeFinset.card : ℝ) := by
  set a : ℕ := A.card
  set m : ℕ := (G.induce (A : Set V)).edgeFinset.card
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  set d : ℝ := 2 * (m : ℝ) / (a : ℝ)
  let High : Finset V := A.filter fun v ↦
    ∃ hv : v ∈ A, 166 * d < ((G.induce (A : Set V)).degree ⟨v, hv⟩ : ℝ)
  let Low : Finset V := A \ High
  have hHigh_sub : High ⊆ A := filter_subset _ _
  have hHigh_Low_disj : Disjoint High Low := disjoint_sdiff
  have hHigh_Low_union : High ∪ Low = A := union_sdiff_of_subset hHigh_sub
  set h : ℕ := High.card
  have hh_le : 166 * (h : ℝ) ≤ (a : ℝ) := by
    have hsum_deg : ∑ v : A, ((G.induce (A : Set V)).degree v : ℝ) = (a : ℝ) * d := by
      have hnat : ∑ v : A, (G.induce (A : Set V)).degree v = 2 * m :=
        (G.induce (A : Set V)).sum_degrees_eq_twice_card_edges
      rw [← Nat.cast_sum, hnat]; push_cast; dsimp only [d]; field_simp [ha_pos.ne']
    let HighSub : Finset A := Finset.univ.filter fun v : A ↦ v.1 ∈ High
    have hHS_card : HighSub.card = h := Finset.card_bij (fun v _ ↦ v.1)
      (fun v hv ↦ (mem_filter.mp hv).2) (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
      (fun v hv ↦ ⟨⟨v, hHigh_sub hv⟩, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩)
    have hsub_sum : (h : ℝ) * (166 * d) ≤ ∑ v : A, ((G.induce (A : Set V)).degree v : ℝ) :=
      calc (h : ℝ) * (166 * d) = ∑ _v ∈ HighSub, (166 * d) := by
            rw [sum_const, nsmul_eq_mul, hHS_card]
        _ ≤ ∑ v ∈ HighSub, ((G.induce (A : Set V)).degree v : ℝ) :=
            Finset.sum_le_sum fun v hv ↦ (mem_filter.mp (mem_filter.mp hv).2).2.choose_spec.le
        _ ≤ ∑ v : A, ((G.induce (A : Set V)).degree v : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
    have hd_pos : 0 < d := by positivity
    nlinarith
  have hHigh_edges : ((G.induce (High : Set V)).edgeFinset.card : ℝ) ≤ (1 / 100 : ℝ) * (m : ℝ) := by
    by_cases hh2 : 2 ≤ h
    · have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      have hmax := hAmax High hh2
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at hmax
      have hratio : (h : ℝ) / (a : ℝ) ≤ (166 : ℝ)⁻¹ := by
        rw [div_le_iff₀ ha_pos, inv_mul_eq_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 166)]; linarith
      have hpow : ((h : ℝ) / (a : ℝ)) ^ ((7 : ℝ) / 5) ≤ ((166 : ℝ) ^ ((7 : ℝ) / 5))⁻¹ := by
        rw [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 166)]
        exact Real.rpow_le_rpow (by positivity) hratio (by norm_num)
      rw [Real.div_rpow hh_pos.le ha_pos.le] at hpow
      have hdiv : ((G.induce (High : Set V)).edgeFinset.card : ℝ) ≤
          (m : ℝ) * ((h : ℝ) ^ ((7 : ℝ) / 5) / (a : ℝ) ^ ((7 : ℝ) / 5)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
      exact hdiv.trans ((mul_le_mul_of_nonneg_left hpow hm_pos.le).trans
        ((mul_le_mul_of_nonneg_left almostRegular_const_high hm_pos.le).trans_eq (by ring)))
    · rw [card_edgeFinset_induce_eq_zero_of_card_le_one G (S := High) (by omega), Nat.cast_zero]
      positivity
  have hCross_edges :
      ((∑ u ∈ High, (Low.filter (G.Adj u ·)).card : ℕ) : ℝ) ≤ (31 / 100 : ℝ) * (m : ℝ) := by
    by_cases hh1 : 1 ≤ h
    · have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      have hLow_card_eq : h + Low.card = a := by
        rw [← card_union_of_disjoint hHigh_Low_disj, hHigh_Low_union]
      have h2h_le : 2 * h ≤ Low.card := by
        have h166 : 166 * h ≤ a := by exact_mod_cast hh_le
        omega
      obtain ⟨B, hBmem, hBavg⟩ := exists_subset_crossing_ge_avg G High Low (by omega) h2h_le
      rcases mem_powersetCard.mp hBmem with ⟨hBLow, hBcard⟩
      have hHB_disj : Disjoint High B := hHigh_Low_disj.mono_right hBLow
      have hHB_card : (High ∪ B).card = 3 * h := by
        rw [card_union_of_disjoint hHB_disj, hBcard]; change h + 2 * h = 3 * h; omega
      have hcross_le_union : ∑ u ∈ High, (B.filter (G.Adj u ·)).card ≤
          (G.induce ((High ∪ B : Finset V) : Set V)).edgeFinset.card := by
        rw [card_edgeFinset_induce_union_split G hHB_disj]; omega
      have hmax := hAmax (High ∪ B) (by omega)
      rw [hHB_card, div_le_div_iff₀ (by positivity) (by positivity)] at hmax
      have hBavg_nat : 2 * h * (∑ u ∈ High, (Low.filter (G.Adj u ·)).card) ≤
          a * (G.induce ((High ∪ B : Finset V) : Set V)).edgeFinset.card :=
        hBavg.trans (Nat.mul_le_mul (by omega : Low.card ≤ a) hcross_le_union)
      have hBavgR : (2 * (h : ℝ)) * ((∑ u ∈ High, (Low.filter (G.Adj u ·)).card : ℕ) : ℝ) ≤
          (a : ℝ) * ((G.induce ((High ∪ B : Finset V) : Set V)).edgeFinset.card : ℝ) := by
        have hcast : ((2 * h * ∑ u ∈ High, (Low.filter (G.Adj u ·)).card : ℕ) : ℝ) ≤
            ((a * (G.induce ((High ∪ B : Finset V) : Set V)).edgeFinset.card : ℕ) : ℝ) := by
          exact_mod_cast hBavg_nat
        simpa [Nat.cast_mul] using hcast
      have hunion_le : ((G.induce ((High ∪ B : Finset V) : Set V)).edgeFinset.card : ℝ) ≤
          (m : ℝ) * ((3 * (h : ℝ)) ^ ((7 : ℝ) / 5) / (a : ℝ) ^ ((7 : ℝ) / 5)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        have hcast : (((3 * h : ℕ) : ℝ)) = 3 * (h : ℝ) := by push_cast; ring
        rw [hcast] at hmax; linarith
      have hstep : ((∑ u ∈ High, (Low.filter (G.Adj u ·)).card : ℕ) : ℝ) ≤
          (m : ℝ) * ((3 * (h : ℝ)) ^ ((7 : ℝ) / 5) / (a : ℝ) ^ ((7 : ℝ) / 5)) *
            ((a : ℝ) / (2 * (h : ℝ))) := by
        have hmul := hBavgR.trans (mul_le_mul_of_nonneg_left hunion_le ha_pos.le)
        rw [show (m : ℝ) * ((3 * (h : ℝ)) ^ ((7 : ℝ) / 5) / (a : ℝ) ^ ((7 : ℝ) / 5)) *
            ((a : ℝ) / (2 * (h : ℝ))) =
            ((a : ℝ) * ((m : ℝ) * ((3 * (h : ℝ)) ^ ((7 : ℝ) / 5) / (a : ℝ) ^ ((7 : ℝ) / 5)))) /
              (2 * (h : ℝ)) by ring, le_div_iff₀ (by positivity)]
        linarith
      exact hstep.trans (cross_edges_rpow_algebra ha_pos hh_pos hm_pos hh_le)
    · have hhemp : High = ∅ := card_eq_zero.mp (by omega)
      rw [hhemp, Finset.sum_empty, Nat.cast_zero]; positivity
  have hsplit : (m : ℝ) = ((G.induce (High : Set V)).edgeFinset.card : ℝ) +
      ((G.induce (Low : Set V)).edgeFinset.card : ℝ) +
      ((∑ u ∈ High, (Low.filter (G.Adj u ·)).card : ℕ) : ℝ) := by
    have h := card_edgeFinset_induce_union_split G hHigh_Low_disj
    rw [hHigh_Low_union] at h; exact_mod_cast h
  linarith

/-- **Jiang–Seiver almost-regularization at exponent `3 / 2`**: for every `C ≥ 1`, there exists
`N : ℕ` (in fact `N = 2` suffices) such that every finite graph `G` on `n ≥ N` vertices with at
least `C * n^(3/2)` edges contains a nonempty induced subgraph `G[S]` on `|S| ≥ n^(1/12)` vertices
with `e(G[S]) ≥ (C / 3) * |S|^(3/2)` and `Δ(G[S]) ≤ 1000 * δ(G[S])`. -/
theorem exists_almostRegular_subgraph_three_halves {C : ℝ} (hC : 1 ≤ C) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V →
      C * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) ≤ (G.edgeFinset.card : ℝ) →
      ∃ S : Finset V, S.Nonempty ∧
        (Fintype.card V : ℝ) ^ ((1 : ℝ) / 12) ≤ (S.card : ℝ) ∧
        (C / 3) * (S.card : ℝ) ^ ((3 : ℝ) / 2) ≤ ((G.induce (S : Set V)).edgeFinset.card : ℝ) ∧
        (G.induce (S : Set V)).maxDegree ≤ 1000 * (G.induce (S : Set V)).minDegree := by
  refine ⟨2, fun {V} _ G _ hn hedges ↦ ?_⟩
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let Φ : Finset (Finset V) := Finset.univ.filter fun A : Finset V ↦ 2 ≤ A.card
  let score : Finset V → ℝ := fun A ↦
    ((G.induce (A : Set V)).edgeFinset.card : ℝ) / (A.card : ℝ) ^ ((7 : ℝ) / 5)
  have huniv_mem : (Finset.univ : Finset V) ∈ Φ :=
    mem_filter.mpr ⟨mem_univ _, by simpa [n] using hn⟩
  obtain ⟨A, hAΦ, hAmax⟩ := Finset.exists_max_image Φ score ⟨Finset.univ, huniv_mem⟩
  have hA2 : 2 ≤ A.card := (mem_filter.mp hAΦ).2
  set a : ℕ := A.card
  set m : ℕ := (G.induce (A : Set V)).edgeFinset.card
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have ha_le_n : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast card_le_univ A
  let eUniv : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, mem_univ v⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have hscore_univ : C * (n : ℝ) ^ ((1 : ℝ) / 10) ≤ score Finset.univ := by
    dsimp only [score]; rw [eUniv.card_edgeFinset_eq, card_univ, le_div_iff₀ (by positivity)]
    calc C * (n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((7 : ℝ) / 5)
        = C * ((n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((7 : ℝ) / 5)) := by ring
      _ = C * (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      _ ≤ (G.edgeFinset.card : ℝ) := hedges
  have hm_ge_n : C * (n : ℝ) ^ ((1 : ℝ) / 10) * (a : ℝ) ^ ((7 : ℝ) / 5) ≤ (m : ℝ) :=
    (le_div_iff₀ (by positivity)).mp (hscore_univ.trans (hAmax Finset.univ huniv_mem))
  have hm_ge_a : C * (a : ℝ) ^ ((3 : ℝ) / 2) ≤ (m : ℝ) := by
    have hpow : (a : ℝ) ^ ((1 : ℝ) / 10) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow ha_pos.le ha_le_n (by norm_num)
    calc C * (a : ℝ) ^ ((3 : ℝ) / 2)
        = C * (a : ℝ) ^ ((1 : ℝ) / 10) * (a : ℝ) ^ ((7 : ℝ) / 5) := by
          rw [mul_assoc, ← Real.rpow_add ha_pos]; congr 2; norm_num
      _ ≤ C * (n : ℝ) ^ ((1 : ℝ) / 10) * (a : ℝ) ^ ((7 : ℝ) / 5) := by gcongr
      _ ≤ (m : ℝ) := hm_ge_n
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge_a
  have ha_lb := almostRegular_a_lb_aux hn_pos ha_pos hC hm_ge_n
    (card_edgeFinset_induce_le_sq_div_two G A)
  set d : ℝ := 2 * (m : ℝ) / (a : ℝ)
  let High : Finset V := A.filter fun v ↦
    ∃ hv : v ∈ A, 166 * d < ((G.induce (A : Set V)).degree ⟨v, hv⟩ : ℝ)
  let Low : Finset V := A \ High
  have hLow_edges : (68 / 100 : ℝ) * (m : ℝ) ≤ ((G.induce (Low : Set V)).edgeFinset.card : ℝ) :=
    almostRegular_low_edges_ge G A hA2
      (fun B hB ↦ hAmax B (mem_filter.mpr ⟨mem_univ _, hB⟩)) hm_pos
  set t : ℝ := (m : ℝ) / (3 * (a : ℝ))
  have ht_pos : 0 < t := by positivity
  obtain ⟨S, hSLow, hS_edges_peel, hS_min⟩ := peel_below_threshold G t Low
  have hSA : S ⊆ A := hSLow.trans sdiff_subset
  have hS_edges_ge : (1 / 3 : ℝ) * (m : ℝ) ≤ ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by
    have hcard_le : ((Low.card - S.card : ℕ) : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast (Nat.sub_le Low.card S.card).trans (card_le_card sdiff_subset)
    have hdel : ((Low.card - S.card : ℕ) : ℝ) * t ≤ (1 / 3 : ℝ) * (m : ℝ) :=
      (mul_le_mul_of_nonneg_right hcard_le ht_pos.le).trans_eq
        (by dsimp only [t]; field_simp [ha_pos.ne'])
    linarith
  have hSne : S.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; subst hemp
    rw [card_edgeFinset_induce_eq_zero_of_card_le_one G (S := (∅ : Finset V)) (by simp),
      Nat.cast_zero] at hS_edges_ge; linarith
  have hS_dense : (C / 3) * (S.card : ℝ) ^ ((3 : ℝ) / 2) ≤
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by
    have hpow : (S.card : ℝ) ^ ((3 : ℝ) / 2) ≤ (a : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast card_le_card hSA) (by norm_num)
    calc (C / 3) * (S.card : ℝ) ^ ((3 : ℝ) / 2)
        ≤ (C / 3) * (a : ℝ) ^ ((3 : ℝ) / 2) := by gcongr
      _ = (1 / 3 : ℝ) * (C * (a : ℝ) ^ ((3 : ℝ) / 2)) := by ring
      _ ≤ (1 / 3 : ℝ) * (m : ℝ) := by linarith
      _ ≤ ((G.induce (S : Set V)).edgeFinset.card : ℝ) := hS_edges_ge
  have hm_ge_a1 : (a : ℝ) ^ ((3 : ℝ) / 2) ≤ (m : ℝ) := by
    have : (0 : ℝ) ≤ (a : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    nlinarith
  have hS_card_lb : (n : ℝ) ^ ((1 : ℝ) / 12) ≤ (S.card : ℝ) :=
    almostRegular_card_lb_aux hn1 ha_pos (Nat.cast_nonneg _) ha_lb hm_ge_a1
      (hS_edges_ge.trans (card_edgeFinset_induce_le_sq_div_two G S))
  have hS_reg : (G.induce (S : Set V)).maxDegree ≤ 1000 * (G.induce (S : Set V)).minDegree := by
    have : Nonempty S := hSne.coe_sort
    obtain ⟨vmin, hvmin⟩ := (G.induce (S : Set V)).exists_minimal_degree_vertex
    have ht_le_min : t ≤ ((G.induce (S : Set V)).minDegree : ℝ) := by rw [hvmin]; exact hS_min vmin
    refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
    have hvNotHigh : v.1 ∉ High := (mem_sdiff.mp (hSLow v.2)).2
    have hdegA_le : ((G.induce (A : Set V)).degree ⟨v.1, hSA v.2⟩ : ℝ) ≤ 166 * d := by
      by_contra hgt; push Not at hgt
      exact hvNotHigh (mem_filter.mpr ⟨hSA v.2, hSA v.2, hgt⟩)
    have hdegS_le : ((G.induce (S : Set V)).degree v : ℝ) ≤ 166 * d :=
      (Nat.cast_le.mpr (degree_induce_mono G hSA v.2)).trans hdegA_le
    have h996 : 166 * d = 996 * t := by dsimp only [d, t]; field_simp [ha_pos.ne']; ring
    exact_mod_cast (by linarith : ((G.induce (S : Set V)).degree v : ℝ) ≤
      1000 * ((G.induce (S : Set V)).minDegree : ℝ))
  exact ⟨S, hSne, hS_card_lb, hS_dense, hS_reg⟩

end Papers.arxiv_2501_12953
