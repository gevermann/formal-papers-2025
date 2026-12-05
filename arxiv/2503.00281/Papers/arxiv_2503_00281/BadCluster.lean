module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqi Zhou, Zhongyi Zhang, Jiong Guo, "An
   FPT Constant-Factor Approximation Algorithm for Correlation Clustering", arXiv:2503.00281,
   https://arxiv.org/abs/2503.00281. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2503_00281.CleanClusterAlg
public import Papers.arxiv_2503_00281.CompleteGraphCC
public import Papers.arxiv_2503_00281.Defs
public import Papers.arxiv_2503_00281.GoodReplaceBad
public import Papers.arxiv_2503_00281.MoreNegEdges
public import Papers.arxiv_2503_00281.ReduceGraph

import Papers.arxiv_2503_00281.GoodReplaceBadApprox
import Papers.arxiv_2503_00281.Lemma1And3
import Papers.arxiv_2503_00281.Lemma2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algorithms `find_neighbors`, `bounded_positive_neighbors`, and `bad_cluster` (`arXiv:2503.00281`)

This module formalizes Procedure `find_neighbors` (`findNeighborsTime`, `main.tex:441-454`),
Algorithm `bounded_positive_neighbors` (`boundedPositiveNeighborsTime`, `main.tex:415-433`), and
Algorithm `bad_cluster` (`badClusterTime`, `main.tex:263-290`), establishing:

* `B`-respecting output (`badClusterTime_isRespecting`),
* FPT running time `≤ 150 * 2 ^ (400 * |B| ^ 3) * (n + 1) ^ 5` (`badClusterTime_time_le`), and
* `68653`-approximation relative to `optMistakesRespecting B` (`badClusterTime_approx`) whenever
  `V \ B` induces a complete signed graph.

## Main definitions

* `Papers.arxiv_2503_00281.findNeighborsTime`
* `Papers.arxiv_2503_00281.boundedPositiveNeighborsTime`
* `Papers.arxiv_2503_00281.badClusterTime`

## Main results

* `Papers.arxiv_2503_00281.badClusterTime_isRespecting`
* `Papers.arxiv_2503_00281.badClusterTime_time_le`
* `Papers.arxiv_2503_00281.badClusterTime_approx`
-/

public section

namespace Papers.arxiv_2503_00281

open Cslib.Algorithms.Lean

section BoundedPositiveNeighbors

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- **Procedure `find_neighbors`** (`arXiv:2503.00281`, `main.tex:441-454`):
explores positive-edge frontier subsets `N'` from `B⁺` up to depth `fuel`, returning the best
clustering among Case 1 (`N' = ∅`: merge `B⁺ ∪ B`), Case 2 (`|B⁺| ≥ |B|`: `good_replace_bad`),
Case 3 (`|N^+(B⁺)| > 132 |B|²`: fallback `𝒞''`), and Case 4 (recursive enumeration over subsets of
`N^+(B⁺)`). -/
def findNeighborsTime (H : SignedGraph V) [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj]
    (B : Finset V) (𝒞'' : Clustering V) :
    ℕ → Finset V → Finset V → TimeM ℕ (Clustering V)
  | 0, _, _ => pure 𝒞''
  | fuel + 1, Bplus, N' =>
    let Bplus' := Bplus ∪ N'
    let nbrs := H.posNeighborsSet Bplus' \ (Bplus' ∪ B)
    if N' = ∅ then
      mergeClusterBBC H (Bplus' ∪ B)
    else if B.card ≤ Bplus'.card then
      goodReplaceBadTime H B Bplus'
    else if 132 * B.card ^ 2 < nbrs.card then
      pure 𝒞''
    else
      evalBestTime H (fun N'' => findNeighborsTime H B 𝒞'' fuel Bplus' N'') 𝒞'' (finsetSubsets nbrs)

theorem findNeighborsTime_isRespecting (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) {𝒞'' : Clustering V} (h𝒞'' : IsRespecting B 𝒞'') :
    ∀ (fuel : ℕ) (Bplus N' : Finset V),
      IsRespecting B (findNeighborsTime H B 𝒞'' fuel Bplus N').ret
  | 0, _, _ => h𝒞''
  | fuel + 1, Bplus, N' => by
    dsimp only [findNeighborsTime]
    split_ifs
    · exact mergeClusterBBC_isRespecting H Finset.subset_union_right
    · exact goodReplaceBadTime_isRespecting H B _
    · exact h𝒞''
    · exact evalBestTime_isRespecting H _ h𝒞'' fun N'' _ =>
        findNeighborsTime_isRespecting H B h𝒞'' fuel _ N''

theorem findNeighborsTime_time_le (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) (𝒞'' : Clustering V) :
    ∀ (fuel : ℕ) (Bplus N' : Finset V),
      (findNeighborsTime H B 𝒞'' fuel Bplus N').time ≤
        10 * (2 ^ (132 * B.card ^ 2 + 1)) ^ fuel * (Fintype.card V + 1) ^ 5
  | 0, _, _ => by simp [findNeighborsTime]
  | fuel + 1, Bplus, N' => by
    dsimp only [findNeighborsTime]
    set n := Fintype.card V
    set M := 132 * B.card ^ 2
    have hpow2 : (n + 1) ^ 2 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
    have hpow_pos : 1 ≤ (2 ^ (M + 1)) ^ fuel := Nat.one_le_pow _ _ (by positivity)
    have hpow_pos1 : 1 ≤ (2 ^ (M + 1)) ^ (fuel + 1) := Nat.one_le_pow _ _ (by positivity)
    split_ifs with h1 h2 h3
    · have hm : (mergeClusterBBC H (Bplus ∪ N' ∪ B)).time ≤ 6 * (n + 1) ^ 5 :=
        mergeClusterBBC_time_le H _
      have hge : 6 * (n + 1) ^ 5 ≤ 10 * (2 ^ (M + 1)) ^ (fuel + 1) * (n + 1) ^ 5 := by
        calc 6 * (n + 1) ^ 5 ≤ 10 * 1 * (n + 1) ^ 5 := by linarith
          _ ≤ 10 * (2 ^ (M + 1)) ^ (fuel + 1) * (n + 1) ^ 5 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 hpow_pos1)
      exact hm.trans hge
    · have hg : (goodReplaceBadTime H B (Bplus ∪ N')).time ≤ 9 * (n + 1) ^ 5 :=
        goodReplaceBadTime_time_le H B _
      have hge : 9 * (n + 1) ^ 5 ≤ 10 * (2 ^ (M + 1)) ^ (fuel + 1) * (n + 1) ^ 5 := by
        calc 9 * (n + 1) ^ 5 ≤ 10 * 1 * (n + 1) ^ 5 := by linarith
          _ ≤ 10 * (2 ^ (M + 1)) ^ (fuel + 1) * (n + 1) ^ 5 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 hpow_pos1)
      exact hg.trans hge
    · simp
    · set nbrs := H.posNeighborsSet (Bplus ∪ N') \ (Bplus ∪ N' ∪ B)
      have hleM : nbrs.card ≤ M := Nat.le_of_not_lt h3
      have hev := evalBestTime_time_le H
        (fun N'' => findNeighborsTime H B 𝒞'' fuel (Bplus ∪ N') N'') 𝒞'' (finsetSubsets nbrs)
        (T := 10 * (2 ^ (M + 1)) ^ fuel * (n + 1) ^ 5)
        (fun N'' _ => findNeighborsTime_time_le H B 𝒞'' fuel (Bplus ∪ N') N'')
      rw [length_finsetSubsets] at hev
      have h2le : 2 ^ nbrs.card ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hleM
      have hstep : 10 * (2 ^ (M + 1)) ^ fuel * (n + 1) ^ 5 + (n + 1) ^ 2 ≤
          2 * (10 * (2 ^ (M + 1)) ^ fuel * (n + 1) ^ 5) := by
        have : (n + 1) ^ 2 ≤ 10 * (2 ^ (M + 1)) ^ fuel * (n + 1) ^ 5 := by
          calc (n + 1) ^ 2 ≤ (n + 1) ^ 5 := hpow2
            _ = 1 * 1 * (n + 1) ^ 5 := by ring
            _ ≤ 10 * (2 ^ (M + 1)) ^ fuel * (n + 1) ^ 5 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) hpow_pos)
        omega
      calc (evalBestTime H (fun N'' => findNeighborsTime H B 𝒞'' fuel (Bplus ∪ N') N'') 𝒞''
              (finsetSubsets nbrs)).time
          ≤ 2 ^ nbrs.card * (10 * (2 ^ (M + 1)) ^ fuel * (n + 1) ^ 5 + (n + 1) ^ 2) := hev
        _ ≤ 2 ^ M * (2 * (10 * (2 ^ (M + 1)) ^ fuel * (n + 1) ^ 5)) :=
            Nat.mul_le_mul h2le hstep
        _ = 10 * ((2 ^ M * 2) * (2 ^ (M + 1)) ^ fuel) * (n + 1) ^ 5 := by ring
        _ = 10 * (2 ^ (M + 1)) ^ (fuel + 1) * (n + 1) ^ 5 := by
            rw [← pow_succ, ← pow_succ']

omit [LinearOrder V] in
/-- Helper: Case 3 of `find_neighbors` forces `130 * |B| < |C_B'|`. -/
private theorem card_badCluster_gt_of_posNeighbors_Bplus_gt (H : SignedGraph V)
    [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj] {B C_B' Bplus' : Finset V}
    (hB_sub : B ⊆ C_B') (hBne : B.Nonempty)
    (hclean : H.IsDeltaClean deltaParam B C_B')
    (hBp_sub : Bplus' ⊆ C_B' \ B) (hBp_lt : Bplus'.card < B.card)
    (hnbrs_gt : 132 * B.card ^ 2 < (H.posNeighborsSet Bplus' \ (Bplus' ∪ B)).card) :
    130 * B.card < C_B'.card := by
  set nbrs := H.posNeighborsSet Bplus' \ (Bplus' ∪ B)
  have hgood := (H.isDeltaClean_of_subset hB_sub hclean).1
  have hsplit : nbrs.card = (nbrs ∩ C_B').card + (nbrs \ C_B').card := by
    have hdisj : Disjoint (nbrs ∩ C_B') (nbrs \ C_B') := Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have h1 : (nbrs ∩ C_B').card ≤ C_B'.card := Finset.card_le_card Finset.inter_subset_right
  have h2 : (nbrs \ C_B').card ≤ ∑ v ∈ Bplus', (H.posNeighbors v \ C_B').card := by
    have hsub : nbrs \ C_B' ⊆ Bplus'.biUnion (fun v => H.posNeighbors v \ C_B') := by
      intro w hw
      obtain ⟨hw_nbrs, hwCB⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨⟨v, hvBp, hadj⟩, _⟩ := H.mem_posNeighborsSet.mp (Finset.mem_sdiff.mp hw_nbrs).1
      exact Finset.mem_biUnion.mpr
        ⟨v, hvBp, Finset.mem_sdiff.mpr ⟨H.mem_posNeighbors.mpr hadj, hwCB⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h3 : 65 * (nbrs \ C_B').card ≤ Bplus'.card * C_B'.card := by
    have hpt : ∀ v ∈ Bplus', 65 * (H.posNeighbors v \ C_B').card ≤ C_B'.card := by
      intro v hv
      have hv_good := hgood v (hBp_sub hv)
      have hr : ((65 * (H.posNeighbors v \ C_B').card : ℕ) : ℝ) ≤ (C_B'.card : ℝ) := by
        have hpos := hv_good.pos_le
        rw [deltaParam_eq] at hpos
        push_cast
        linarith
      exact Nat.cast_le.mp hr
    calc 65 * (nbrs \ C_B').card
        ≤ 65 * ∑ v ∈ Bplus', (H.posNeighbors v \ C_B').card := Nat.mul_le_mul_left 65 h2
      _ = ∑ v ∈ Bplus', 65 * (H.posNeighbors v \ C_B').card := by rw [Finset.mul_sum]
      _ ≤ ∑ _v ∈ Bplus', C_B'.card := Finset.sum_le_sum hpt
      _ = Bplus'.card * C_B'.card := by rw [Finset.sum_const, smul_eq_mul]
  have h65 : 65 * nbrs.card ≤ (65 + Bplus'.card) * C_B'.card := by
    have : 65 * (nbrs ∩ C_B').card + 65 * (nbrs \ C_B').card ≤
        65 * C_B'.card + Bplus'.card * C_B'.card :=
      Nat.add_le_add (Nat.mul_le_mul_left 65 h1) h3
    calc 65 * nbrs.card = 65 * (nbrs ∩ C_B').card + 65 * (nbrs \ C_B').card := by
          rw [hsplit, Nat.mul_add]
      _ ≤ 65 * C_B'.card + Bplus'.card * C_B'.card := this
      _ = (65 + Bplus'.card) * C_B'.card := by ring
  have hB1 : 1 ≤ B.card := Finset.card_pos.mpr hBne
  by_contra hle
  have hCB_le : C_B'.card ≤ 130 * B.card := Nat.le_of_not_lt hle
  have hupper : (65 + Bplus'.card) * C_B'.card ≤ 65 * (132 * B.card ^ 2) := by
    have h1' : 65 + Bplus'.card ≤ 65 + B.card := by omega
    have h2' : (65 + Bplus'.card) * C_B'.card ≤ (65 + B.card) * (130 * B.card) :=
      Nat.mul_le_mul h1' hCB_le
    have h3' : B.card ≤ B.card ^ 2 := by nlinarith
    nlinarith
  omega

omit [LinearOrder V] in
/-- Inject positive edges between disjoint sets `A, C` that lie in different clusters of `𝒪'`
into the positive mistakes of `𝒪'`. -/
private theorem card_posEdgesBetween_le_posMistakes (H : SignedGraph V) [DecidableRel H.pos.Adj]
    {𝒪' : Clustering V} {A C : Finset V} (hdisj : Disjoint A C)
    (hsep : ∀ u ∈ A, ∀ w ∈ C, H.pos.Adj u w → 𝒪'.part u ≠ 𝒪'.part w) :
    (H.posEdgesBetween A C).card ≤ H.posMistakes 𝒪' := by
  rw [H.posMistakes_eq_card_filter]
  refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
  · intro ⟨u, w⟩ hp
    simp only [Finset.mem_coe, SignedGraph.mem_posEdgesBetween] at hp
    simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
      decide_eq_true_eq]
    exact ⟨hp.2.2, hsep u hp.1 w hp.2.1 hp.2.2⟩
  · intro ⟨u₁, w₁⟩ hp₁ ⟨u₂, w₂⟩ hp₂ heq
    simp only [Finset.mem_coe, SignedGraph.mem_posEdgesBetween] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
    · rfl
    · dsimp only at h1
      exact absurd (h1 ▸ hp₂.2.1) (Finset.disjoint_left.mp hdisj hp₁.1)

/-- Key approximation invariant for `findNeighborsTime`: following the true positive-BFS frontier
inside `C_B' = 𝒪'.part b₀` guarantees at most `68653 * H.optMistakesRespecting B` mistakes. -/
private theorem findNeighborsTime_approx (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B : Finset V} {b₀ : V}
    (hH : H.IsReducedGraph B) (hb₀ : b₀ ∈ B)
    {𝒪 𝒪' : Clustering V} (h𝒪_opt : H.mistakes 𝒪 = H.optMistakesRespecting B)
    (h𝒪'_resp : IsRespecting B 𝒪')
    (h𝒪'_clean : ∀ C ∈ 𝒪'.parts, 2 ≤ C.card → (C \ B).Nonempty → H.IsDeltaClean deltaParam B C)
    (h𝒪'_ref : ∀ v : V, 𝒪'.part v ⊆ 𝒪.part v)
    (h𝒪'_cost : H.mistakes 𝒪' ≤ 17161 * H.optMistakesRespecting B)
    {𝒞'' : Clustering V}
    (h𝒞''_large : 130 * B.card < (𝒪'.part b₀).card →
      H.mistakes 𝒞'' ≤ 68653 * H.optMistakesRespecting B) :
    ∀ (fuel : ℕ) (Bplus N' : Finset V),
      Bplus ⊆ 𝒪'.part b₀ \ B →
      N' ⊆ 𝒪'.part b₀ \ B →
      Disjoint Bplus N' →
      H.posNeighborsSet B ∩ 𝒪'.part b₀ ⊆ Bplus ∪ N' →
      H.posNeighborsSet Bplus ∩ (𝒪'.part b₀ \ (Bplus ∪ B)) ⊆ N' →
      Bplus.card < B.card →
      B.card + 1 ≤ Bplus.card + fuel →
      H.mistakes (findNeighborsTime H B 𝒞'' fuel Bplus N').ret ≤
        68653 * H.optMistakesRespecting B := by
  set C_B' := 𝒪'.part b₀
  have hB_sub_CB : B ⊆ C_B' := fun b hb => by
    rw [𝒪'.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ b₀)]
    exact h𝒪'_resp b hb b₀ hb₀
  intro fuel
  induction fuel with
  | zero =>
    intro Bplus _ _ _ _ _ _ hlt hfuel
    exfalso; omega
  | succ fuel ih =>
    intro Bplus N' hBp_sub hN'_sub hdisj hB_cov hBp_cov hlt hfuel
    dsimp only [findNeighborsTime]
    set Bplus' := Bplus ∪ N'
    set nbrs := H.posNeighborsSet Bplus' \ (Bplus' ∪ B)
    have hBp'_sub : Bplus' ⊆ C_B' \ B := Finset.union_subset hBp_sub hN'_sub
    split_ifs with hN'0 hBp'_ge hnbrs_gt
    · -- Case 1: `N' = ∅`. Set `D = Bplus ∪ B ⊆ C_B'`; no `+` edges from `D` to `C_B' \ D`.
      subst hN'0
      set D := (Bplus ∪ ∅) ∪ B
      have hD_eq : D = Bplus ∪ B := by simp only [D, Finset.union_empty]
      have hD_sub_CB : D ⊆ C_B' := by
        rw [hD_eq]; exact Finset.union_subset (hBp_sub.trans Finset.sdiff_subset) hB_sub_CB
      have hneg_D : (H.negEdgesWithin D).card ≤ H.negMistakes 𝒪' := by
        rw [H.negMistakes_eq_card_filter]
        refine Finset.card_le_card fun e he => ?_
        induction e using Sym2.ind with
        | _ x y =>
          simp only [SignedGraph.mem_negEdgesWithin, Finset.mem_filter,
            SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq] at he ⊢
          have hxCB := hD_sub_CB (he.2 x (Sym2.mem_mk_left x y))
          have hyCB := hD_sub_CB (he.2 y (Sym2.mem_mk_right x y))
          exact ⟨he.1,
            ((𝒪'.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ b₀)).mp hxCB).trans
            ((𝒪'.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ b₀)).mp hyCB).symm⟩
      have hpos_D : (H.posEdgesBetween D (Finset.univ \ D)).card ≤ H.posMistakes 𝒪' := by
        refine card_posEdgesBetween_le_posMistakes H Finset.disjoint_sdiff
          fun u hu w hw hadj hpart => ?_
        have hwD : w ∉ D := (Finset.mem_sdiff.mp hw).2
        have huCB : u ∈ C_B' := hD_sub_CB hu
        have hwCB : w ∈ C_B' := by
          have hu_eq : 𝒪'.part u = C_B' :=
            (𝒪'.mem_part_iff_part_eq_part (Finset.mem_univ u) (Finset.mem_univ b₀)).mp huCB
          rw [← hu_eq, hpart]; exact 𝒪'.mem_part (Finset.mem_univ w)
        rw [hD_eq] at hu hwD
        rcases Finset.mem_union.mp hu with huBp | huB
        · have hw_in : w ∈ H.posNeighborsSet Bplus ∩ (C_B' \ (Bplus ∪ B)) :=
            Finset.mem_inter.mpr
              ⟨H.mem_posNeighborsSet.mpr ⟨⟨u, huBp, hadj⟩,
                fun hwBp => hwD (Finset.mem_union_left _ hwBp)⟩,
              Finset.mem_sdiff.mpr ⟨hwCB, hwD⟩⟩
          exact Finset.notMem_empty w (hBp_cov hw_in)
        · have hw_in : w ∈ H.posNeighborsSet B ∩ C_B' :=
            Finset.mem_inter.mpr
              ⟨H.mem_posNeighborsSet.mpr ⟨⟨u, huB, hadj⟩,
                fun hwB => hwD (Finset.mem_union_right _ hwB)⟩, hwCB⟩
          have hmemBp : w ∈ Bplus ∪ ∅ := hB_cov hw_in
          rw [Finset.union_empty] at hmemBp
          exact hwD (Finset.mem_union_left _ hmemBp)
      have hmerge := mistakes_mergeClusterBBC_le H hH.goodComplete (C := D)
        Finset.subset_union_right
      rw [H.mistakes_eq_add] at h𝒪'_cost
      omega
    · -- Case 2: `|Bplus'| ≥ |B|`, so `goodReplaceBadTime H B Bplus'` applies to true optimal `𝒪`.
      have hdisj_B : Disjoint B Bplus' :=
        Finset.disjoint_left.mpr fun b hb hBp => (Finset.mem_sdiff.mp (hBp'_sub hBp)).2 hb
      have h𝒪_resp_union : IsRespecting (B ∪ Bplus') 𝒪 := by
        have hsub : B ∪ Bplus' ⊆ 𝒪.part b₀ := fun x hx => by
          rcases Finset.mem_union.mp hx with hxB | hxBp
          · exact h𝒪'_ref b₀ (hB_sub_CB hxB)
          · exact h𝒪'_ref b₀ (Finset.mem_sdiff.mp (hBp'_sub hxBp)).1
        intro u hu v hv
        exact ((𝒪.mem_part_iff_part_eq_part (Finset.mem_univ u) (Finset.mem_univ b₀)).mp
          (hsub hu)).trans
          ((𝒪.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ b₀)).mp
            (hsub hv)).symm
      have hgrb := goodReplaceBadTime_approx H hH hdisj_B hBp'_ge h𝒪_resp_union
      rw [h𝒪_opt] at hgrb
      exact hgrb
    · -- Case 3: `|nbrs| > 132 |B|²` forces `|C_B'| > 130 |B|`, so `𝒞''` achieves `≤ 68653 * OPT`.
      have hN'ne : N'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hN'0
      obtain ⟨w₀, hw₀⟩ := hN'ne
      have hw₀_diff : w₀ ∈ C_B' \ B := hN'_sub hw₀
      have hCB_2 : 2 ≤ C_B'.card := by
        have hsub : ({b₀, w₀} : Finset V) ⊆ C_B' := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hB_sub_CB hb₀
          · exact (Finset.mem_singleton.mp hz') ▸ (Finset.mem_sdiff.mp hw₀_diff).1
        have hne : b₀ ≠ w₀ := fun h => (Finset.mem_sdiff.mp hw₀_diff).2 (h ▸ hb₀)
        calc 2 = ({b₀, w₀} : Finset V).card := (Finset.card_pair hne).symm
          _ ≤ C_B'.card := Finset.card_le_card hsub
      have hCB_clean : H.IsDeltaClean deltaParam B C_B' :=
        h𝒪'_clean C_B' (𝒪'.part_mem.mpr (Finset.mem_univ b₀)) hCB_2 ⟨w₀, hw₀_diff⟩
      have hCB_gt := card_badCluster_gt_of_posNeighbors_Bplus_gt H hB_sub_CB ⟨b₀, hb₀⟩ hCB_clean
        hBp'_sub (Nat.lt_of_not_ge hBp'_ge) hnbrs_gt
      exact h𝒞''_large hCB_gt
    · -- Case 4: recurse on `N'' = nbrs ∩ C_B' ∈ finsetSubsets nbrs`.
      let N'' := nbrs ∩ C_B'
      have hmem : N'' ∈ finsetSubsets nbrs := mem_finsetSubsets_of_subset Finset.inter_subset_left
      have hle := evalBestTime_mistakes_le_mem H
        (fun N'' => findNeighborsTime H B 𝒞'' fuel Bplus' N'') 𝒞'' hmem
      have hN''_sub : N'' ⊆ C_B' \ B := fun x hx =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, fun hxB =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).2 (Finset.mem_union_right _ hxB)⟩
      have hdisj' : Disjoint Bplus' N'' := Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).1).2 (Finset.mem_union_left _ hx1)
      have hB_cov' : H.posNeighborsSet B ∩ C_B' ⊆ Bplus' ∪ N'' :=
        hB_cov.trans Finset.subset_union_left
      have hBp_cov' : H.posNeighborsSet Bplus' ∩ (C_B' \ (Bplus' ∪ B)) ⊆ N'' := fun x hx => by
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
        obtain ⟨hxCB, hxnot⟩ := Finset.mem_sdiff.mp hx2
        exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx1, hxnot⟩, hxCB⟩
      have hN'pos : 1 ≤ N'.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hN'0)
      have hBp'_card : Bplus'.card = Bplus.card + N'.card := Finset.card_union_of_disjoint hdisj
      have hrec := ih Bplus' N'' hBp'_sub hN''_sub hdisj' hB_cov' hBp_cov'
        (Nat.lt_of_not_ge hBp'_ge) (by omega)
      exact hle.trans hrec

/-- Helper computing the `𝒞''` fallback in Step 1(a) of `bounded_positive_neighbors`. -/
def bpnFallbackTime (H : SignedGraph V) [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj]
    (B : Finset V) (𝒞₂' : Clustering V) (N : Finset V) : TimeM ℕ (Clustering V) :=
  if hN : N.Nonempty then do
    let u := N.min' hN
    let res ← cleanClusterTime H B u
    let Cu := res.2 ∪ B
    if (H.negEdgesBetween B (Cu \ B)).card ≤ (H.posEdgesBetween B (Cu \ B)).card then
      mergeClusterBBC H Cu
    else
      moreNegativeEdgesTime H B Cu
  else
    pure 𝒞₂'

/-- Single iteration of Step 1 of `bounded_positive_neighbors` on subset `N ⊆ N^+(B)`. -/
def bpnStepTime (H : SignedGraph V) [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj]
    (B : Finset V) (𝒞₂' : Clustering V) (N : Finset V) : TimeM ℕ (Clustering V) := do
  let 𝒞'' ← bpnFallbackTime H B 𝒞₂' N
  findNeighborsTime H B 𝒞'' (B.card + 1) ∅ N

private theorem bpnFallbackTime_isRespecting (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) {𝒞₂' : Clustering V} (h𝒞₂ : IsRespecting B 𝒞₂')
    (N : Finset V) : IsRespecting B (bpnFallbackTime H B 𝒞₂' N).ret := by
  dsimp only [bpnFallbackTime]
  split_ifs with hN
  · simp only [TimeM.ret_bind]
    split_ifs
    · exact mergeClusterBBC_isRespecting H Finset.subset_union_right
    · exact moreNegativeEdgesTime_isRespecting H B _
  · exact h𝒞₂

private theorem bpnFallbackTime_time_le (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) (𝒞₂' : Clustering V) (N : Finset V) :
    (bpnFallbackTime H B 𝒞₂' N).time ≤ 19 * 2 ^ (3 * B.card) * (Fintype.card V + 1) ^ 5 := by
  dsimp only [bpnFallbackTime]
  set n := Fintype.card V
  have hpow3 : (n + 1) ^ 3 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
  have hpos : 1 ≤ 2 ^ (3 * B.card) := Nat.one_le_two_pow
  split_ifs with hN
  · simp only [TimeM.time_bind]
    have hcc : (cleanClusterTime H B (N.min' hN)).time ≤ 3 * (n + 1) ^ 3 :=
      cleanClusterTime_time_le H B _
    have hcc' : 3 * (n + 1) ^ 3 ≤ 3 * 2 ^ (3 * B.card) * (n + 1) ^ 5 := by
      calc 3 * (n + 1) ^ 3 ≤ 3 * (n + 1) ^ 5 := Nat.mul_le_mul_left 3 hpow3
        _ = 3 * 1 * (n + 1) ^ 5 := by ring
        _ ≤ 3 * 2 ^ (3 * B.card) * (n + 1) ^ 5 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hpos)
    split_ifs
    · have hm : (mergeClusterBBC H ((cleanClusterTime H B (N.min' hN)).ret.2 ∪ B)).time ≤
          6 * (n + 1) ^ 5 := mergeClusterBBC_time_le H _
      have hm' : 6 * (n + 1) ^ 5 ≤ 16 * 2 ^ (3 * B.card) * (n + 1) ^ 5 := by
        calc 6 * (n + 1) ^ 5 ≤ 16 * 1 * (n + 1) ^ 5 := by linarith
          _ ≤ 16 * 2 ^ (3 * B.card) * (n + 1) ^ 5 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hpos)
      linarith
    · have hm : (moreNegativeEdgesTime H B ((cleanClusterTime H B (N.min' hN)).ret.2 ∪ B)).time ≤
          16 * 2 ^ (3 * B.card) * (n + 1) ^ 5 := moreNegativeEdgesTime_time_le H B _
      linarith
  · simp

/-- **Algorithm `bounded_positive_neighbors`** (`arXiv:2503.00281`, `main.tex:415-433`):
for each subset `N ⊆ N^+(B)`, builds the large-cluster fallback `𝒞''` using `clean_cluster` on an
element `u ∈ N` (when `N ≠ ∅`) and invokes `findNeighborsTime H B 𝒞'' (|B| + 1) ∅ N`, returning
the best clustering (including `𝒞₂' = mergeClusterBBC H B`). -/
def boundedPositiveNeighborsTime (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) : TimeM ℕ (Clustering V) := do
  let 𝒞₂' ← mergeClusterBBC H B
  evalBestTime H (bpnStepTime H B 𝒞₂') 𝒞₂' (finsetSubsets (H.posNeighborsSet B))

theorem boundedPositiveNeighborsTime_isRespecting (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) :
    IsRespecting B (boundedPositiveNeighborsTime H B).ret := by
  dsimp only [boundedPositiveNeighborsTime]
  simp only [TimeM.ret_bind]
  have h𝒞₂ : IsRespecting B (mergeClusterBBC H B).ret :=
    mergeClusterBBC_isRespecting H (Finset.Subset.refl B)
  refine evalBestTime_isRespecting H _ h𝒞₂ fun N _ => ?_
  simp only [bpnStepTime, TimeM.ret_bind]
  exact findNeighborsTime_isRespecting H B (bpnFallbackTime_isRespecting H B h𝒞₂ N) (B.card + 1) ∅ N

theorem boundedPositiveNeighborsTime_time_le (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B : Finset V}
    (hpos_le : (H.posNeighborsSet B).card ≤ 2 * B.card ^ 2 + 130 * B.card) :
    (boundedPositiveNeighborsTime H B).time ≤
      100 * 2 ^ (400 * B.card ^ 3) * (Fintype.card V + 1) ^ 5 := by
  dsimp only [boundedPositiveNeighborsTime]
  simp only [TimeM.time_bind]
  set n := Fintype.card V
  set k := B.card
  set E1 := (132 * k ^ 2 + 1) * (k + 1)
  have hpow2 : (n + 1) ^ 2 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
  have h3k_le : 3 * k ≤ E1 := by dsimp only [E1]; nlinarith
  have hE1_pow : 2 ^ (3 * k) ≤ 2 ^ E1 := Nat.pow_le_pow_right (by norm_num) h3k_le
  have hE1_pos : 1 ≤ 2 ^ E1 := Nat.one_le_two_pow
  have hinner : ∀ N ∈ finsetSubsets (H.posNeighborsSet B),
      (bpnStepTime H B (mergeClusterBBC H B).ret N).time ≤ 30 * 2 ^ E1 * (n + 1) ^ 5 := by
    intro N _
    simp only [bpnStepTime, TimeM.time_bind]
    have hfb : (bpnFallbackTime H B (mergeClusterBBC H B).ret N).time ≤
        19 * 2 ^ (3 * k) * (n + 1) ^ 5 := bpnFallbackTime_time_le H B _ N
    have hfb' : 19 * 2 ^ (3 * k) * (n + 1) ^ 5 ≤ 19 * 2 ^ E1 * (n + 1) ^ 5 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 19 hE1_pow)
    have hfn : (findNeighborsTime H B (bpnFallbackTime H B (mergeClusterBBC H B).ret N).ret
        (k + 1) ∅ N).time ≤ 10 * 2 ^ E1 * (n + 1) ^ 5 := by
      have := findNeighborsTime_time_le H B (bpnFallbackTime H B (mergeClusterBBC H B).ret N).ret
        (k + 1) ∅ N
      rwa [← pow_mul] at this
    linarith
  have hev := evalBestTime_time_le H (bpnStepTime H B (mergeClusterBBC H B).ret)
    (mergeClusterBBC H B).ret (finsetSubsets (H.posNeighborsSet B))
    (T := 30 * 2 ^ E1 * (n + 1) ^ 5) hinner
  rw [length_finsetSubsets] at hev
  have houter_pow : 2 ^ (H.posNeighborsSet B).card ≤ 2 ^ (2 * k ^ 2 + 130 * k) :=
    Nat.pow_le_pow_right (by norm_num) hpos_le
  have hsum_exp : (2 * k ^ 2 + 130 * k) + E1 ≤ 400 * k ^ 3 + 1 := by
    dsimp only [E1]
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · rw [hk0]; norm_num
    · have hk2 : k ≤ k ^ 2 := by nlinarith
      have hk3 : k ^ 2 ≤ k ^ 3 := by nlinarith
      nlinarith
  have hpow_comb : 2 ^ (2 * k ^ 2 + 130 * k) * 2 ^ E1 ≤ 2 * 2 ^ (400 * k ^ 3) := by
    rw [← pow_add]
    calc 2 ^ (2 * k ^ 2 + 130 * k + E1)
        ≤ 2 ^ (400 * k ^ 3 + 1) := Nat.pow_le_pow_right (by norm_num) hsum_exp
      _ = 2 * 2 ^ (400 * k ^ 3) := by rw [pow_succ, mul_comm]
  have hstep : 30 * 2 ^ E1 * (n + 1) ^ 5 + (n + 1) ^ 2 ≤ 31 * 2 ^ E1 * (n + 1) ^ 5 := by
    have : (n + 1) ^ 2 ≤ 1 * 2 ^ E1 * (n + 1) ^ 5 := by
      calc (n + 1) ^ 2 ≤ (n + 1) ^ 5 := hpow2
        _ = 1 * 1 * (n + 1) ^ 5 := by ring
        _ ≤ 1 * 2 ^ E1 * (n + 1) ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1 hE1_pos)
    linarith
  have hev' : (evalBestTime H (bpnStepTime H B (mergeClusterBBC H B).ret) (mergeClusterBBC H B).ret
      (finsetSubsets (H.posNeighborsSet B))).time ≤ 62 * 2 ^ (400 * k ^ 3) * (n + 1) ^ 5 := by
    calc _ ≤ 2 ^ (H.posNeighborsSet B).card * (30 * 2 ^ E1 * (n + 1) ^ 5 + (n + 1) ^ 2) := hev
      _ ≤ 2 ^ (2 * k ^ 2 + 130 * k) * (31 * 2 ^ E1 * (n + 1) ^ 5) :=
          Nat.mul_le_mul houter_pow hstep
      _ = 31 * (2 ^ (2 * k ^ 2 + 130 * k) * 2 ^ E1) * (n + 1) ^ 5 := by ring
      _ ≤ 31 * (2 * 2 ^ (400 * k ^ 3)) * (n + 1) ^ 5 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 31 hpow_comb)
      _ = 62 * 2 ^ (400 * k ^ 3) * (n + 1) ^ 5 := by ring
  have h1 : (mergeClusterBBC H B).time ≤ 6 * (n + 1) ^ 5 := mergeClusterBBC_time_le H B
  have h1' : 6 * (n + 1) ^ 5 ≤ 6 * 2 ^ (400 * k ^ 3) * (n + 1) ^ 5 := by
    calc 6 * (n + 1) ^ 5 = 6 * 1 * (n + 1) ^ 5 := by ring
      _ ≤ 6 * 2 ^ (400 * k ^ 3) * (n + 1) ^ 5 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 Nat.one_le_two_pow)
  linarith

theorem boundedPositiveNeighborsTime_approx (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B : Finset V} {b₀ : V}
    (hH : H.IsReducedGraph B) (hb₀ : b₀ ∈ B)
    {𝒪 𝒪' : Clustering V} (h𝒪_opt : H.mistakes 𝒪 = H.optMistakesRespecting B)
    (h𝒪'_resp : IsRespecting B 𝒪')
    (h𝒪'_clean : ∀ C ∈ 𝒪'.parts, 2 ≤ C.card → (C \ B).Nonempty → H.IsDeltaClean deltaParam B C)
    (h𝒪'_ref : ∀ v : V, 𝒪'.part v ⊆ 𝒪.part v)
    (h𝒪'_cost : H.mistakes 𝒪' ≤ 17161 * H.optMistakesRespecting B) :
    H.mistakes (boundedPositiveNeighborsTime H B).ret ≤ 68653 * H.optMistakesRespecting B := by
  set C_B' := 𝒪'.part b₀
  have hB_sub_CB : B ⊆ C_B' := fun b hb => by
    rw [𝒪'.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ b₀)]
    exact h𝒪'_resp b hb b₀ hb₀
  dsimp only [boundedPositiveNeighborsTime]
  simp only [TimeM.ret_bind]
  let N := H.posNeighborsSet B ∩ C_B'
  have hmem : N ∈ finsetSubsets (H.posNeighborsSet B) :=
    mem_finsetSubsets_of_subset Finset.inter_subset_left
  have hle := evalBestTime_mistakes_le_mem H (bpnStepTime H B (mergeClusterBBC H B).ret)
    (mergeClusterBBC H B).ret hmem
  simp only [bpnStepTime, TimeM.ret_bind] at hle
  have hN_sub : N ⊆ C_B' \ B := fun x hx =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2,
      (H.mem_posNeighborsSet.mp (Finset.mem_inter.mp hx).1).2⟩
  refine hle.trans (findNeighborsTime_approx H hH hb₀ h𝒪_opt h𝒪'_resp h𝒪'_clean h𝒪'_ref
    h𝒪'_cost ?_ (B.card + 1) ∅ N (Finset.empty_subset _) hN_sub (Finset.disjoint_empty_left N)
    (by rw [Finset.empty_union])
    (fun x hx => by
      obtain ⟨⟨b, hb, _⟩, _⟩ := H.mem_posNeighborsSet.mp (Finset.mem_inter.mp hx).1
      exact absurd hb (Finset.notMem_empty b))
    (Finset.card_pos.mpr ⟨b₀, hb₀⟩) (by omega))
  intro hCB_gt
  dsimp only [bpnFallbackTime]
  split_ifs with hNne
  · simp only [TimeM.ret_bind]
    set u := N.min' hNne
    have huN : u ∈ H.posNeighborsSet B := (Finset.mem_inter.mp (Finset.min'_mem N hNne)).1
    have huCB : u ∈ C_B' := (Finset.mem_inter.mp (Finset.min'_mem N hNne)).2
    have hCB_gtR : (2 / deltaParam) * (B.card : ℝ) < (C_B'.card : ℝ) := by
      have : ((130 * B.card : ℕ) : ℝ) < (C_B'.card : ℝ) := by exact_mod_cast hCB_gt
      rw [deltaParam_eq]; push_cast at this; linarith
    obtain ⟨_, _, h13clean, hCB_sub, hdisj_D⟩ :=
      cleanCluster_spec_of_large_badCluster H hH.goodComplete h𝒪'_clean
        (𝒪'.part_mem.mpr (Finset.mem_univ b₀)) hB_sub_CB hCB_gtR huN huCB
    set Cu := (cleanClusterTime H B u).ret.2
    have hCu_union : Cu ∪ B = Cu := Finset.union_eq_left.mpr (hB_sub_CB.trans hCB_sub)
    have hCu_large : 65 * B.card < Cu.card := by
      have hcard_le : (𝒪'.part b₀).card ≤ Cu.card := Finset.card_le_card hCB_sub
      omega
    have hdisj_other : ∀ P ∈ 𝒪'.parts, P ≠ C_B' → P.card = 1 ∨ Disjoint Cu P := by
      intro P hP hPne
      have hpos : 1 ≤ P.card := Finset.card_pos.mpr (𝒪'.nonempty_of_mem_parts hP)
      by_cases h2 : 2 ≤ P.card
      · exact Or.inr (hdisj_D P hP hPne h2)
      · exact Or.inl (by omega)
    rw [hCu_union]
    split_ifs
    · have hm := mistakes_mergeClusterBBC_of_thirteenDeltaClean H hH hb₀ h𝒪'_resp h𝒪'_cost
        hCB_sub (Finset.Subset.refl Cu) h13clean hCu_large hdisj_other
      omega
    · exact moreNegativeEdgesTime_approx H hH hb₀ h𝒪_opt h𝒪'_resp h𝒪'_ref h𝒪'_cost
        hCB_sub h13clean hCu_large hdisj_other
  · -- `N = ∅`, so all positive neighbors of `B` lie outside `C_B'`, and `𝒞₂'` wins.
    simp only [TimeM.ret_pure]
    have hpos_le : (H.posEdgesBetween B (Finset.univ \ B)).card ≤ H.posMistakes 𝒪' := by
      refine card_posEdgesBetween_le_posMistakes H Finset.disjoint_sdiff fun b hb w hw hadj hpart =>
        hNne ⟨w, Finset.mem_inter.mpr
          ⟨H.mem_posNeighborsSet.mpr ⟨⟨b, hb, hadj⟩, (Finset.mem_sdiff.mp hw).2⟩, ?_⟩⟩
      have hb_eq : 𝒪'.part b = C_B' := h𝒪'_resp b hb b₀ hb₀
      rw [← hb_eq, hpart]; exact 𝒪'.mem_part (Finset.mem_univ w)
    have h𝒞₂ := mistakes_mergeClusterBBC_bad H hH
    have hpos_m : H.posMistakes 𝒪' ≤ H.mistakes 𝒪' := by rw [H.mistakes_eq_add]; omega
    omega

end BoundedPositiveNeighbors

section BadCluster

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Qualifying predicate for a candidate vertex `v` in Step 3(a) of `bad_cluster`. -/
private def IsQualifyingStep3a (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) (v : V) (C' C : Finset V) : Prop :=
  (cleanClusterTime H B v).ret = (C', C) ∧
  B ∪ {v} ⊆ C' ∧
  65 * B.card < C'.card ∧
  65 * B.card < C.card ∧
  B ⊆ C ∧
  H.IsDeltaClean (13 * deltaParam) B C

/-- Computable scan over `vs` running `cleanClusterTime H B v` and selecting a qualifying
`(y, C'(y), C(y))` minimizing `|E^+(B, V \ C(y))|`. -/
def pickQualifyingTime (H : SignedGraph V) [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj]
    (B : Finset V) :
    Option (V × Finset V × Finset V) → List V → TimeM ℕ (Option (V × Finset V × Finset V))
  | best, [] => pure best
  | best, v :: vs => do
    let res ← cleanClusterTime H B v
    TimeM.tick ((Fintype.card V + 1) ^ 2)
    let qual : Bool :=
      decide (B ∪ {v} ⊆ res.1 ∧ 65 * B.card < res.1.card ∧ 65 * B.card < res.2.card) &&
        isKDeltaCleanBool H 13 B res.2
    let best' :=
      if qual then
        match best with
        | none => some (v, res.1, res.2)
        | some (_, _, Cy) =>
          if (H.posEdgesBetween B (Finset.univ \ res.2)).card <
              (H.posEdgesBetween B (Finset.univ \ Cy)).card then
            some (v, res.1, res.2)
          else
            best
      else best
    pickQualifyingTime H B best' vs

private theorem pickQualifyingTime_time_le (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) :
    ∀ (best : Option (V × Finset V × Finset V)) (vs : List V),
      (pickQualifyingTime H B best vs).time ≤
        vs.length * (3 * (Fintype.card V + 1) ^ 3 + (Fintype.card V + 1) ^ 2)
  | _, [] => by simp [pickQualifyingTime]
  | best, v :: vs => by
    simp only [pickQualifyingTime, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have h1 := cleanClusterTime_time_le H B v
    set best' : Option (V × Finset V × Finset V) :=
      if (decide (B ∪ {v} ⊆ (cleanClusterTime H B v).ret.1 ∧
            65 * B.card < (cleanClusterTime H B v).ret.1.card ∧
            65 * B.card < (cleanClusterTime H B v).ret.2.card) &&
          isKDeltaCleanBool H 13 B (cleanClusterTime H B v).ret.2) then
        match best with
        | none => some (v, (cleanClusterTime H B v).ret.1, (cleanClusterTime H B v).ret.2)
        | some (_, _, Cy) =>
          if (H.posEdgesBetween B (Finset.univ \ (cleanClusterTime H B v).ret.2)).card <
              (H.posEdgesBetween B (Finset.univ \ Cy)).card then
            some (v, (cleanClusterTime H B v).ret.1, (cleanClusterTime H B v).ret.2)
          else best
      else best
    have h2 := pickQualifyingTime_time_le H B best' vs
    rw [Nat.succ_mul]
    omega

private theorem pickQualifyingTime_valid (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) :
    ∀ (best : Option (V × Finset V × Finset V)) (vs : List V),
      (∀ y C' C, best = some (y, C', C) → IsQualifyingStep3a H B y C' C) →
      ∀ y C' C, (pickQualifyingTime H B best vs).ret = some (y, C', C) →
        IsQualifyingStep3a H B y C' C
  | best, [], hbest => fun y C' C h => hbest y C' C (by simpa [pickQualifyingTime] using h)
  | best, v :: vs, hbest => by
    simp only [pickQualifyingTime, TimeM.ret_bind]
    refine pickQualifyingTime_valid H B _ vs fun y C' C h => ?_
    split_ifs at h with hq
    · have hq' : (B ∪ {v} ⊆ (cleanClusterTime H B v).ret.1 ∧
          65 * B.card < (cleanClusterTime H B v).ret.1.card ∧
          65 * B.card < (cleanClusterTime H B v).ret.2.card) ∧
          B ⊆ (cleanClusterTime H B v).ret.2 ∧
          H.IsDeltaClean (13 * deltaParam) B (cleanClusterTime H B v).ret.2 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, isKDeltaCleanBool_eq_true] at hq
        exact ⟨hq.1, hq.2.1, by simpa using hq.2.2⟩
      cases hbest_eq : best with
      | none =>
        rw [hbest_eq] at h
        obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj h.symm
        exact ⟨rfl, hq'.1.1, hq'.1.2.1, hq'.1.2.2, hq'.2.1, hq'.2.2⟩
      | some p =>
        rcases p with ⟨yb, C'b, Cb⟩
        rw [hbest_eq] at h
        dsimp only at h
        split_ifs at h
        · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj h.symm
          exact ⟨rfl, hq'.1.1, hq'.1.2.1, hq'.1.2.2, hq'.2.1, hq'.2.2⟩
        · exact hbest y C' C (hbest_eq.trans h)
    · exact hbest y C' C h

private theorem pickQualifyingTime_le_init (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) :
    ∀ (best : Option (V × Finset V × Finset V)) (vs : List V) (yb : V) (C'b Cb : Finset V),
      best = some (yb, C'b, Cb) →
      ∃ y C' C, (pickQualifyingTime H B best vs).ret = some (y, C', C) ∧
        (H.posEdgesBetween B (Finset.univ \ C)).card ≤
          (H.posEdgesBetween B (Finset.univ \ Cb)).card
  | best, [], yb, C'b, Cb, hb => by
    subst hb; exact ⟨yb, C'b, Cb, by simp [pickQualifyingTime], le_rfl⟩
  | best, v :: vs, yb, C'b, Cb, hb => by
    subst hb
    simp only [pickQualifyingTime, TimeM.ret_bind]
    split_ifs with hq hlt
    · obtain ⟨y, C', C, hret, hle⟩ :=
        pickQualifyingTime_le_init H B _ vs v _ _ rfl
      exact ⟨y, C', C, hret, hle.trans hlt.le⟩
    · exact pickQualifyingTime_le_init H B _ vs yb C'b Cb rfl
    · exact pickQualifyingTime_le_init H B _ vs yb C'b Cb rfl

private theorem pickQualifyingTime_mem_le (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) :
    ∀ (best : Option (V × Finset V × Finset V)) (vs : List V) {x : V},
      x ∈ vs →
      IsQualifyingStep3a H B x (cleanClusterTime H B x).ret.1 (cleanClusterTime H B x).ret.2 →
      ∃ y C' C, (pickQualifyingTime H B best vs).ret = some (y, C', C) ∧
        (H.posEdgesBetween B (Finset.univ \ C)).card ≤
          (H.posEdgesBetween B (Finset.univ \ (cleanClusterTime H B x).ret.2)).card
  | _, [], _, hx, _ => by simp at hx
  | best, v :: vs, x, hx, hqual => by
    simp only [pickQualifyingTime, TimeM.ret_bind]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hq : (decide (B ∪ {x} ⊆ (cleanClusterTime H B x).ret.1 ∧
          65 * B.card < (cleanClusterTime H B x).ret.1.card ∧
          65 * B.card < (cleanClusterTime H B x).ret.2.card) &&
          isKDeltaCleanBool H 13 B (cleanClusterTime H B x).ret.2) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, isKDeltaCleanBool_eq_true]
        exact ⟨⟨hqual.2.1, hqual.2.2.1, hqual.2.2.2.1⟩, hqual.2.2.2.2.1,
          by simpa using hqual.2.2.2.2.2⟩
      simp only [hq, ↓reduceIte]
      cases hbest : best with
      | none => exact pickQualifyingTime_le_init H B _ vs x _ _ rfl
      | some p =>
        rcases p with ⟨yb, C'b, Cb⟩
        dsimp only
        split_ifs with hlt
        · exact pickQualifyingTime_le_init H B _ vs x _ _ rfl
        · obtain ⟨y, C', C, hret, hle⟩ := pickQualifyingTime_le_init H B _ vs yb C'b Cb rfl
          exact ⟨y, C', C, hret, hle.trans (Nat.le_of_not_lt hlt)⟩
    · exact pickQualifyingTime_mem_le H B _ vs hmem hqual

/-- Step 3(a)(i)-(ii) candidate evaluation on a selected cluster `Cy`, returning the better of the
candidate clustering and `𝒞₂'`. -/
def step3aEvalTime (H : SignedGraph V) [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj]
    (B : Finset V) (𝒞₂' : Clustering V) (Cy : Finset V) : TimeM ℕ (Clustering V) := do
  let 𝒞_cand ←
    if (H.negEdgesBetween B (Cy \ B)).card ≤ (H.posEdgesBetween B (Cy \ B)).card then
      mergeClusterBBC H Cy
    else
      moreNegativeEdgesTime H B Cy
  TimeM.tick ((Fintype.card V + 1) ^ 2)
  pure (if H.mistakes 𝒞_cand < H.mistakes 𝒞₂' then 𝒞_cand else 𝒞₂')

private theorem step3aEvalTime_isRespecting (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B Cy : Finset V} (hBCy : B ⊆ Cy) {𝒞₂' : Clustering V}
    (h𝒞₂ : IsRespecting B 𝒞₂') : IsRespecting B (step3aEvalTime H B 𝒞₂' Cy).ret := by
  dsimp only [step3aEvalTime]
  split_ifs
  · simp only [TimeM.ret_bind, TimeM.ret_pure]
    split_ifs
    · exact mergeClusterBBC_isRespecting H hBCy
    · exact h𝒞₂
  · simp only [TimeM.ret_bind, TimeM.ret_pure]
    split_ifs
    · exact moreNegativeEdgesTime_isRespecting H B Cy
    · exact h𝒞₂

private theorem step3aEvalTime_time_le (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) (𝒞₂' : Clustering V) (Cy : Finset V) :
    (step3aEvalTime H B 𝒞₂' Cy).time ≤ 17 * 2 ^ (3 * B.card) * (Fintype.card V + 1) ^ 5 := by
  dsimp only [step3aEvalTime]
  set n := Fintype.card V
  have hpow2 : (n + 1) ^ 2 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
  have hpos : 1 ≤ 2 ^ (3 * B.card) := Nat.one_le_two_pow
  have h1' : (n + 1) ^ 2 ≤ 1 * 2 ^ (3 * B.card) * (n + 1) ^ 5 := by
    calc (n + 1) ^ 2 ≤ (n + 1) ^ 5 := hpow2
      _ = 1 * 1 * (n + 1) ^ 5 := by ring
      _ ≤ 1 * 2 ^ (3 * B.card) * (n + 1) ^ 5 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1 hpos)
  split_ifs
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    have hm : (mergeClusterBBC H Cy).time ≤ 6 * (n + 1) ^ 5 := mergeClusterBBC_time_le H Cy
    have hm' : 6 * (n + 1) ^ 5 ≤ 16 * 2 ^ (3 * B.card) * (n + 1) ^ 5 := by
      calc 6 * (n + 1) ^ 5 ≤ 16 * 1 * (n + 1) ^ 5 := by linarith
        _ ≤ 16 * 2 ^ (3 * B.card) * (n + 1) ^ 5 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hpos)
    linarith
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    have hm : (moreNegativeEdgesTime H B Cy).time ≤ 16 * 2 ^ (3 * B.card) * (n + 1) ^ 5 :=
      moreNegativeEdgesTime_time_le H B Cy
    linarith

private theorem step3aEvalTime_mistakes_le_init (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) (𝒞₂' : Clustering V) (Cy : Finset V) :
    H.mistakes (step3aEvalTime H B 𝒞₂' Cy).ret ≤ H.mistakes 𝒞₂' := by
  dsimp only [step3aEvalTime]
  split_ifs
  · simp only [TimeM.ret_bind, TimeM.ret_pure]; split_ifs <;> omega
  · simp only [TimeM.ret_bind, TimeM.ret_pure]; split_ifs <;> omega

private theorem step3aEvalTime_mistakes_le_cand (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B : Finset V) (𝒞₂' : Clustering V) (Cy : Finset V) :
    H.mistakes (step3aEvalTime H B 𝒞₂' Cy).ret ≤
      if (H.negEdgesBetween B (Cy \ B)).card ≤ (H.posEdgesBetween B (Cy \ B)).card then
        H.mistakes (mergeClusterBBC H Cy).ret
      else
        H.mistakes (moreNegativeEdgesTime H B Cy).ret := by
  dsimp only [step3aEvalTime]
  split_ifs
  · simp only [TimeM.ret_bind, TimeM.ret_pure]; split_ifs <;> omega
  · simp only [TimeM.ret_bind, TimeM.ret_pure]; split_ifs <;> omega

/-- **Algorithm `bad_cluster`** (`arXiv:2503.00281`, `main.tex:263-290`):
given a signed graph `G` (whose good vertices `V \ B` induce a complete graph) and bad set `B`,
computes a `B`-respecting clustering in `2 ^ (O(|B|³)) · poly(n)` time achieving a
`68653`-approximation to `G.optMistakesRespecting B`. -/
def badClusterTime (G : SignedGraph V) [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj]
    (B : Finset V) : TimeM ℕ (Clustering V) :=
  if B = ∅ then
    bbcClusterTime G
  else do
    TimeM.tick ((Fintype.card V + 1) ^ 2)
    let H := reduceGraph G B
    let 𝒞₂' ← mergeClusterBBC H B
    if 2 * B.card ^ 2 + 130 * B.card < (H.posNeighborsSet B).card then
      let qual ← pickQualifyingTime H B none ((H.posNeighborsSet B).sort (· ≤ ·))
      match qual with
      | none => pure 𝒞₂'
      | some (_, _, Cy) => step3aEvalTime H B 𝒞₂' Cy
    else
      boundedPositiveNeighborsTime H B

theorem badClusterTime_isRespecting (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (B : Finset V) :
    IsRespecting B (badClusterTime G B).ret := by
  dsimp only [badClusterTime]
  split_ifs with hB0 hlarge
  · subst hB0; exact isRespecting_empty _
  · simp only [TimeM.ret_bind]
    set H := reduceGraph G B
    have h𝒞₂ : IsRespecting B (mergeClusterBBC H B).ret :=
      mergeClusterBBC_isRespecting H (Finset.Subset.refl B)
    cases hq : (pickQualifyingTime H B none ((H.posNeighborsSet B).sort (· ≤ ·))).ret with
    | none => simpa [TimeM.ret_pure] using h𝒞₂
    | some p =>
      rcases p with ⟨y, C'y, Cy⟩
      have hval := pickQualifyingTime_valid H B none _ (fun _ _ _ h => by simp at h) y C'y Cy hq
      exact step3aEvalTime_isRespecting H hval.2.2.2.2.1 h𝒞₂
  · simp only [TimeM.ret_bind]
    exact boundedPositiveNeighborsTime_isRespecting (reduceGraph G B) B

theorem badClusterTime_time_le (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (B : Finset V) :
    (badClusterTime G B).time ≤ 150 * 2 ^ (400 * B.card ^ 3) * (Fintype.card V + 1) ^ 5 := by
  dsimp only [badClusterTime]
  set n := Fintype.card V
  set k := B.card
  have hpow2 : (n + 1) ^ 2 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
  have hpow_pos : 1 ≤ 2 ^ (400 * k ^ 3) := Nat.one_le_two_pow
  split_ifs with hB0 hlarge
  · have hbbc : (bbcClusterTime G).time ≤ 5 * (n + 1) ^ 5 := bbcClusterTime_time_le G
    have : 5 * (n + 1) ^ 5 ≤ 150 * 2 ^ (400 * k ^ 3) * (n + 1) ^ 5 := by
      calc 5 * (n + 1) ^ 5 ≤ 150 * 1 * (n + 1) ^ 5 := by linarith
        _ ≤ 150 * 2 ^ (400 * k ^ 3) * (n + 1) ^ 5 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 150 hpow_pos)
    exact hbbc.trans this
  · simp only [TimeM.time_bind, TimeM.time_tick]
    set H := reduceGraph G B
    have h𝒞₂ : (mergeClusterBBC H B).time ≤ 6 * (n + 1) ^ 5 := mergeClusterBBC_time_le H B
    have hpq : (pickQualifyingTime H B none ((H.posNeighborsSet B).sort (· ≤ ·))).time ≤
        4 * (n + 1) ^ 5 := by
      have h1 := pickQualifyingTime_time_le H B none ((H.posNeighborsSet B).sort (· ≤ ·))
      rw [Finset.length_sort] at h1
      have hcard : (H.posNeighborsSet B).card ≤ n :=
        (Finset.card_le_univ _).trans_eq Finset.card_univ
      have h2 : 3 * (n + 1) ^ 3 + (n + 1) ^ 2 ≤ 4 * (n + 1) ^ 4 := by nlinarith
      calc _ ≤ (H.posNeighborsSet B).card * (3 * (n + 1) ^ 3 + (n + 1) ^ 2) := h1
        _ ≤ (n + 1) * (4 * (n + 1) ^ 4) := Nat.mul_le_mul (by omega) h2
        _ = 4 * (n + 1) ^ 5 := by ring
    have h3k_le : 3 * k ≤ 400 * k ^ 3 := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk
      · rw [hk0]; norm_num
      · have : k ≤ k ^ 3 := by nlinarith
        omega
    have h3k_pow : 2 ^ (3 * k) ≤ 2 ^ (400 * k ^ 3) := Nat.pow_le_pow_right (by norm_num) h3k_le
    have hmatch : (match (pickQualifyingTime H B none ((H.posNeighborsSet B).sort (· ≤ ·))).ret with
        | none => pure (mergeClusterBBC H B).ret
        | some (_, _, Cy) => step3aEvalTime H B (mergeClusterBBC H B).ret Cy).time ≤
        17 * 2 ^ (400 * k ^ 3) * (n + 1) ^ 5 := by
      cases (pickQualifyingTime H B none ((H.posNeighborsSet B).sort (· ≤ ·))).ret with
      | none => simp
      | some p =>
        rcases p with ⟨_, _, Cy⟩
        have hm : (step3aEvalTime H B (mergeClusterBBC H B).ret Cy).time ≤
            17 * 2 ^ (3 * k) * (n + 1) ^ 5 := step3aEvalTime_time_le H B _ Cy
        exact hm.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 17 h3k_pow))
    have h11 : 11 * (n + 1) ^ 5 ≤ 11 * 2 ^ (400 * k ^ 3) * (n + 1) ^ 5 := by
      calc 11 * (n + 1) ^ 5 = 11 * 1 * (n + 1) ^ 5 := by ring
        _ ≤ 11 * 2 ^ (400 * k ^ 3) * (n + 1) ^ 5 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 11 hpow_pos)
    linarith
  · simp only [TimeM.time_bind, TimeM.time_tick]
    set H := reduceGraph G B
    have h𝒞₂ : (mergeClusterBBC H B).time ≤ 6 * (n + 1) ^ 5 := mergeClusterBBC_time_le H B
    have hbpn := boundedPositiveNeighborsTime_time_le H (Nat.le_of_not_lt hlarge)
    have h7 : 7 * (n + 1) ^ 5 ≤ 7 * 2 ^ (400 * k ^ 3) * (n + 1) ^ 5 := by
      calc 7 * (n + 1) ^ 5 = 7 * 1 * (n + 1) ^ 5 := by ring
        _ ≤ 7 * 2 ^ (400 * k ^ 3) * (n + 1) ^ 5 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 7 hpow_pos)
    linarith

/-- **Approximation guarantee of Algorithm `bad_cluster`** (`arXiv:2503.00281`, Section 3.2):
for any signed graph `G` whose good vertices `V \ B` induce a complete graph,
`badClusterTime G B` achieves at most `68653 * G.optMistakesRespecting B` mistakes. -/
theorem badClusterTime_approx (G : SignedGraph V) [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj]
    {B : Finset V}
    (hgood : ∀ u v : V, u ∉ B → v ∉ B → u ≠ v → G.pos.Adj u v ∨ G.neg.Adj u v) :
    G.mistakes (badClusterTime G B).ret ≤ 68653 * G.optMistakesRespecting B := by
  by_cases hB0 : B = ∅
  · subst hB0
    have hret : (badClusterTime G ∅).ret = (bbcClusterTime G).ret := by simp [badClusterTime]
    rw [hret]
    have hcomp : G.IsComplete := by
      rw [SignedGraph.isComplete_iff]
      intro u v huv
      exact hgood u v (Finset.notMem_empty u) (Finset.notMem_empty v) huv
    have hbbc := bbcClusterTime_approx G hcomp
    have hopt_eq : G.optMistakes = G.optMistakesRespecting ∅ := by
      refine le_antisymm (G.optMistakes_le_optMistakesRespecting ∅) ?_
      obtain ⟨𝒪, h𝒪⟩ := G.exists_optClustering
      rw [← h𝒪]; exact G.optMistakesRespecting_le (isRespecting_empty 𝒪)
    omega
  · have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB0
    obtain ⟨b₀, hb₀⟩ := hBne
    set H := reduceGraph G B
    have hH : H.IsReducedGraph B := reduceGraph_isReducedGraph G hgood
    have hresp : IsRespecting B (badClusterTime G B).ret := badClusterTime_isRespecting G B
    rw [mistakes_reduceGraph_shift G hresp, optMistakesRespecting_reduceGraph_shift G B]
    suffices hH_approx : H.mistakes (badClusterTime G B).ret ≤ 68653 * H.optMistakesRespecting B by
      dsimp only [H] at hH_approx; omega
    -- Obtain `𝒪` (optimal `B`-respecting on `H`) and `δ`-clean refinement `𝒪'` from Lemma 2.
    have hδ_pos : (0 : ℝ) < deltaParam := by rw [deltaParam_eq]; norm_num
    obtain ⟨𝒪, 𝒪', _, h𝒪_opt, h𝒪'_resp, h𝒪'_clean, h𝒪'_ref, _, h𝒪'_real⟩ :=
      exists_deltaClean_clustering_sharp H B hδ_pos
    have h𝒪'_cost : H.mistakes 𝒪' ≤ 17161 * H.optMistakesRespecting B := by
      have hr : (H.mistakes 𝒪' : ℝ) ≤ ((17161 * H.optMistakesRespecting B : ℕ) : ℝ) := by
        rw [deltaParam_eq] at h𝒪'_real; push_cast; linarith
      exact Nat.cast_le.mp hr
    set C_B' := 𝒪'.part b₀
    have hB_sub_CB : B ⊆ C_B' := fun b hb => by
      rw [𝒪'.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ b₀)]
      exact h𝒪'_resp b hb b₀ hb₀
    have h𝒞₂_bound : H.mistakes (mergeClusterBBC H B).ret ≤
        (H.posEdgesBetween B (Finset.univ \ B)).card + 17162 * H.optMistakesRespecting B :=
      mistakes_mergeClusterBBC_bad H hH
    have hpos_m : H.posMistakes 𝒪' ≤ H.mistakes 𝒪' := by rw [H.mistakes_eq_add]; omega
    dsimp only [badClusterTime]
    simp only [hB0, ↓reduceIte, TimeM.ret_bind]
    split_ifs with hlarge
    · -- Step 3(a): `|N^+(B)| > 2|B|² + 130|B|`.
      simp only [TimeM.ret_bind]
      change H.mistakes (match (pickQualifyingTime H B none
          ((H.posNeighborsSet B).sort (· ≤ ·))).ret with
        | none => pure (mergeClusterBBC H B).ret
        | some (_, _, Cy) => step3aEvalTime H B (mergeClusterBBC H B).ret Cy).ret ≤
        68653 * H.optMistakesRespecting B
      have hret_le_𝒞₂ :
          H.mistakes (match (pickQualifyingTime H B none ((H.posNeighborsSet B).sort (· ≤ ·))).ret
            with
            | none => pure (mergeClusterBBC H B).ret
            | some (_, _, Cy) => step3aEvalTime H B (mergeClusterBBC H B).ret Cy).ret ≤
            H.mistakes (mergeClusterBBC H B).ret := by
        cases (pickQualifyingTime H B none ((H.posNeighborsSet B).sort (· ≤ ·))).ret with
        | none => simp
        | some p =>
          rcases p with ⟨_, _, Cy⟩
          exact step3aEvalTime_mistakes_le_init H B _ Cy
      -- Check whether `N^+(B) ∩ C_B'` is empty (covers both `C_B' = B` and disjoint `N^+(B)`).
      by_cases hhit : (H.posNeighborsSet B ∩ C_B').Nonempty
      · obtain ⟨x, hx⟩ := hhit
        have hxN : x ∈ H.posNeighborsSet B := (Finset.mem_inter.mp hx).1
        have hxCB : x ∈ C_B' := (Finset.mem_inter.mp hx).2
        have hxB : x ∉ B := (H.mem_posNeighborsSet.mp hxN).2
        have hCB_2 : 2 ≤ C_B'.card := by
          have hsub : ({b₀, x} : Finset V) ⊆ C_B' := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hB_sub_CB hb₀
            · exact (Finset.mem_singleton.mp hz') ▸ hxCB
          calc 2 = ({b₀, x} : Finset V).card :=
              (Finset.card_pair fun (h : b₀ = x) => hxB (h ▸ hb₀)).symm
            _ ≤ C_B'.card := Finset.card_le_card hsub
        have hCB_clean : H.IsDeltaClean deltaParam B C_B' :=
          h𝒪'_clean C_B' (𝒪'.part_mem.mpr (Finset.mem_univ b₀)) hCB_2
            ⟨x, Finset.mem_sdiff.mpr ⟨hxCB, hxB⟩⟩
        have hN_gtR : 2 * (B.card : ℝ) ^ 2 + (2 / deltaParam) * (B.card : ℝ) <
            ((H.posNeighborsSet B).card : ℝ) := by
          have : ((2 * B.card ^ 2 + 130 * B.card : ℕ) : ℝ) <
              ((H.posNeighborsSet B).card : ℝ) := by exact_mod_cast hlarge
          rw [deltaParam_eq]; push_cast at this; linarith
        -- Repaired Lemma 3 (`lem:largecase`): `|C_B'| > (2 / δ) |B|`.
        have hCB_gtR : (2 / deltaParam) * (B.card : ℝ) < (C_B'.card : ℝ) :=
          card_badCluster_gt_of_posNeighbors_gt H hδ_pos hB_sub_CB hCB_clean hN_gtR
        -- Lemma 4 (`lem:existx`): `x` qualifies.
        obtain ⟨hx_sub, hx_gt, hx_13, hx_CB, _⟩ :=
          cleanCluster_spec_of_large_badCluster H hH.goodComplete h𝒪'_clean
            (𝒪'.part_mem.mpr (Finset.mem_univ b₀)) hB_sub_CB hCB_gtR hxN hxCB
        have hx_CB' : C_B' ⊆ (cleanClusterTime H B x).ret.2 := hx_CB
        have hx_C'_65 : 65 * B.card < (cleanClusterTime H B x).ret.1.card := by
          have hr : ((65 * B.card : ℕ) : ℝ) < ((cleanClusterTime H B x).ret.1.card : ℝ) := by
            rw [deltaParam_eq] at hx_gt; push_cast; linarith
          exact Nat.cast_lt.mp hr
        have hx_C_65 : 65 * B.card < (cleanClusterTime H B x).ret.2.card := by
          have hCB_130 : 130 * B.card < C_B'.card := by
            have hr : ((130 * B.card : ℕ) : ℝ) < (C_B'.card : ℝ) := by
              rw [deltaParam_eq] at hCB_gtR; push_cast; linarith
            exact Nat.cast_lt.mp hr
          have := Finset.card_le_card hx_CB'
          omega
        have hx_qual : IsQualifyingStep3a H B x (cleanClusterTime H B x).ret.1
            (cleanClusterTime H B x).ret.2 :=
          ⟨rfl, hx_sub, hx_C'_65, hx_C_65, hB_sub_CB.trans hx_CB', hx_13⟩
        have hx_mem : x ∈ (H.posNeighborsSet B).sort (· ≤ ·) := (Finset.mem_sort _).mpr hxN
        obtain ⟨y, C'y, Cy, hpick, hmin_pos⟩ :=
          pickQualifyingTime_mem_le H B none _ hx_mem hx_qual
        have hy_qual := pickQualifyingTime_valid H B none _ (fun _ _ _ h => by simp at h)
          y C'y Cy hpick
        -- Bound `|E^+(B, V \ Cy)| ≤ |E^+(B, V \ C(x))| ≤ |E^+(B, V \ C_B')| ≤ posMistakes 𝒪'`.
        have hpos_out_Cy : (H.posEdgesBetween B (Finset.univ \ Cy)).card ≤ H.posMistakes 𝒪' := by
          refine hmin_pos.trans (card_posEdgesBetween_le_posMistakes H
            (Finset.disjoint_sdiff.mono_left (hB_sub_CB.trans hx_CB'))
            fun b hb w hw _ hpart => (Finset.mem_sdiff.mp hw).2 (hx_CB' ?_))
          have hb_eq : 𝒪'.part b = C_B' := h𝒪'_resp b hb b₀ hb₀
          rw [← hb_eq, hpart]; exact 𝒪'.mem_part (Finset.mem_univ w)
        -- Apply Lemma 5 (`lem:3case`) to `y`.
        have hy_gtR : (1 / deltaParam) * (B.card : ℝ) <
            ((cleanClusterTime H B y).ret.1.card : ℝ) := by
          have : 65 * B.card < (cleanClusterTime H B y).ret.1.card := by
            rw [hy_qual.1]; exact hy_qual.2.2.1
          have hr : ((65 * B.card : ℕ) : ℝ) < ((cleanClusterTime H B y).ret.1.card : ℝ) := by
            exact_mod_cast this
          rw [deltaParam_eq]; push_cast at hr; linarith
        have h3cases := cleanCluster_three_cases H hH.goodComplete h𝒪'_clean
          (𝒪'.part_mem.mpr (Finset.mem_univ b₀)) hB_sub_CB ⟨b₀, hb₀⟩ hy_gtR
        rw [hy_qual.1] at h3cases
        dsimp only at h3cases
        -- Helper for Conditions 1 & 3: `(Cy \ B) ∩ C_B' = ∅` implies `𝒞₂'` gets `≤ 51484 * OPT`.
        have hcond13 : (∀ w ∈ Cy \ B, w ∉ C_B') →
            H.mistakes (mergeClusterBBC H B).ret ≤ 68653 * H.optMistakesRespecting B := by
          intro hdisj_CB
          have hpos_in_Cy : (H.posEdgesBetween B (Cy \ B)).card ≤ H.posMistakes 𝒪' := by
            refine card_posEdgesBetween_le_posMistakes H Finset.disjoint_sdiff
              fun b hb w hw _ hpart => hdisj_CB w hw ?_
            have hb_eq : 𝒪'.part b = C_B' := h𝒪'_resp b hb b₀ hb₀
            rw [← hb_eq, hpart]; exact 𝒪'.mem_part (Finset.mem_univ w)
          have hpos_B : (H.posEdgesBetween B (Finset.univ \ B)).card ≤
              (H.posEdgesBetween B (Cy \ B)).card +
                (H.posEdgesBetween B (Finset.univ \ Cy)).card := by
            have hsub : H.posEdgesBetween B (Finset.univ \ B) ⊆
                H.posEdgesBetween B (Cy \ B) ∪ H.posEdgesBetween B (Finset.univ \ Cy) := by
              intro p hp
              simp only [SignedGraph.mem_posEdgesBetween, Finset.mem_union, Finset.mem_sdiff,
                Finset.mem_univ, true_and] at hp ⊢
              by_cases hp2 : p.2 ∈ Cy
              · exact Or.inl ⟨hp.1, ⟨hp2, hp.2.1⟩, hp.2.2⟩
              · exact Or.inr ⟨hp.1, hp2, hp.2.2⟩
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          omega
        rcases h3cases with hcond1 | ⟨hCB_sub_Cy, hdisj_Cy⟩ | ⟨_, _, _, _, _, hCy_inter, _⟩
        · -- Condition 1: every `w ∈ Cy \ B` is a singleton in `𝒪'`, so `w ∉ C_B'`.
          refine hret_le_𝒞₂.trans (hcond13 fun w hw hwCB => ?_)
          have hw_eq : 𝒪'.part w = C_B' :=
            (𝒪'.mem_part_iff_part_eq_part (Finset.mem_univ w) (Finset.mem_univ b₀)).mp hwCB
          have h1 := hcond1 w hw
          rw [hw_eq] at h1
          omega
        · -- Condition 2: `C_B' ⊆ Cy` and `Cy` is disjoint from all other non-singleton parts.
          have hdisj_other : ∀ P ∈ 𝒪'.parts, P ≠ C_B' → P.card = 1 ∨ Disjoint Cy P := by
            intro P hP hPne
            have hpos : 1 ≤ P.card := Finset.card_pos.mpr (𝒪'.nonempty_of_mem_parts hP)
            by_cases h2 : 2 ≤ P.card
            · exact Or.inr (hdisj_Cy P hP hPne h2)
            · exact Or.inl (by omega)
          rw [hpick]
          refine (step3aEvalTime_mistakes_le_cand H B _ Cy).trans ?_
          split_ifs
          · have := mistakes_mergeClusterBBC_of_thirteenDeltaClean H hH hb₀ h𝒪'_resp h𝒪'_cost
              hCB_sub_Cy (Finset.Subset.refl Cy) hy_qual.2.2.2.2.2 hy_qual.2.2.2.1 hdisj_other
            omega
          · exact moreNegativeEdgesTime_approx H hH hb₀ h𝒪_opt h𝒪'_resp
              h𝒪'_ref h𝒪'_cost hCB_sub_Cy hy_qual.2.2.2.2.2 hy_qual.2.2.2.1 hdisj_other
        · -- Condition 3: `Cy ∩ C_B' = B`, so `(Cy \ B) ∩ C_B' = ∅` and `𝒞₂'` wins.
          refine hret_le_𝒞₂.trans (hcond13 fun w hw hwCB => ?_)
          have hwB : w ∈ B := hCy_inter ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hw).1, hwCB⟩
          exact (Finset.mem_sdiff.mp hw).2 hwB
      · -- `N^+(B) ∩ C_B' = ∅` (includes the repaired Lemma 3 case `C_B' = B`): `𝒞₂'` wins.
        refine hret_le_𝒞₂.trans ?_
        have hpos_B : (H.posEdgesBetween B (Finset.univ \ B)).card ≤ H.posMistakes 𝒪' := by
          refine card_posEdgesBetween_le_posMistakes H Finset.disjoint_sdiff
            fun b hb w hw hadj hpart => hhit ⟨w, Finset.mem_inter.mpr
              ⟨H.mem_posNeighborsSet.mpr ⟨⟨b, hb, hadj⟩, (Finset.mem_sdiff.mp hw).2⟩, ?_⟩⟩
          have hb_eq : 𝒪'.part b = C_B' := h𝒪'_resp b hb b₀ hb₀
          rw [← hb_eq, hpart]; exact 𝒪'.mem_part (Finset.mem_univ w)
        omega
    · -- Step 3(b): `|N^+(B)| ≤ 2|B|² + 130|B|`, handled by `boundedPositiveNeighborsTime`.
      exact boundedPositiveNeighborsTime_approx H hH hb₀ h𝒪_opt h𝒪'_resp h𝒪'_clean h𝒪'_ref h𝒪'_cost

end BadCluster

end Papers.arxiv_2503_00281
