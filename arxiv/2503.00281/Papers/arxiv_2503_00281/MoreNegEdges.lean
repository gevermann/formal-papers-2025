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
public import Papers.arxiv_2503_00281.ClusteringOps
public import Papers.arxiv_2503_00281.CompleteGraphCC
public import Papers.arxiv_2503_00281.Defs
public import Papers.arxiv_2503_00281.GoodReplaceBad
public import Papers.arxiv_2503_00281.ReduceGraph

import Papers.arxiv_2503_00281.GoodReplaceBadApprox
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algorithm `more_negative_edges` and Clean-Cluster Merging (`arXiv:2503.00281`)

This module formalizes deterministic subset enumeration (`finsetSubsets`), candidate evaluation
(`evalBestTime`), single-cluster merging with deterministic complete-graph correlation clustering
(`mergeClusterBBC`), mistake bounds for `13δ`-clean clusters containing `C_B'`, and Algorithm
`more_negative_edges` (`moreNegativeEdgesTime`, `main.tex:349-371`).

## Main definitions

* `Papers.arxiv_2503_00281.finsetSubsets`
* `Papers.arxiv_2503_00281.evalBestTime`
* `Papers.arxiv_2503_00281.mergeClusterBBC`
* `Papers.arxiv_2503_00281.moreNegativeEdgesTime`

## Main results

* `Papers.arxiv_2503_00281.mistakes_mergeClusterBBC_le`
* `Papers.arxiv_2503_00281.mistakes_mergeClusterBBC_of_thirteenDeltaClean`
* `Papers.arxiv_2503_00281.moreNegativeEdgesTime_isRespecting`
* `Papers.arxiv_2503_00281.moreNegativeEdgesTime_time_le`
* `Papers.arxiv_2503_00281.moreNegativeEdgesTime_approx`
-/

public section

namespace Papers.arxiv_2503_00281

open Cslib.Algorithms.Lean

section SubsetAndBestCombinators

/-- Computably list all `Finset` subsets of elements occurring in a list. -/
def listSubsets {α : Type*} [DecidableEq α] : List α → List (Finset α)
  | [] => [∅]
  | x :: xs =>
    let rest := listSubsets xs
    rest ++ rest.map (insert x)

theorem length_listSubsets {α : Type*} [DecidableEq α] (l : List α) :
    (listSubsets l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSubsets, List.length_append, List.length_map, List.length_cons, ih, pow_succ,
      mul_two]

theorem subset_toFinset_of_mem_listSubsets {α : Type*} [DecidableEq α] {l : List α} {S : Finset α}
    (hS : S ∈ listSubsets l) : S ⊆ l.toFinset := by
  induction l generalizing S with
  | nil =>
    simp only [listSubsets, List.mem_singleton] at hS
    subst hS; exact Finset.empty_subset _
  | cons x xs ih =>
    simp only [listSubsets, List.mem_append, List.mem_map] at hS
    rcases hS with h1 | ⟨T, hT, rfl⟩
    · exact (ih h1).trans (by intro y hy; simp [hy])
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyT
      · simp
      · have := ih hT hyT
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this ⊢
        exact Or.inr this

theorem mem_listSubsets_of_subset_toFinset {α : Type*} [DecidableEq α] {l : List α} {S : Finset α}
    (hS : S ⊆ l.toFinset) : S ∈ listSubsets l := by
  induction l generalizing S with
  | nil =>
    have h0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst h0; simp [listSubsets]
  | cons x xs ih =>
    simp only [listSubsets, List.mem_append, List.mem_map]
    by_cases hx : x ∈ S
    · right
      refine ⟨S.erase x, ih ?_, Finset.insert_erase hx⟩
      intro y hy
      obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy
      have hyL := hS hyS
      simp only [List.toFinset_cons, Finset.mem_insert] at hyL
      exact hyL.resolve_left hyx
    · left
      refine ih fun y hy => ?_
      have hyL := hS hy
      simp only [List.toFinset_cons, Finset.mem_insert] at hyL
      exact hyL.resolve_left fun h => hx (h ▸ hy)

/-- Computably list all subsets of a finite set `A : Finset V` using its sorted element list. -/
def finsetSubsets {V : Type*} [LinearOrder V] (A : Finset V) : List (Finset V) :=
  listSubsets (A.sort (· ≤ ·))

theorem length_finsetSubsets {V : Type*} [LinearOrder V] (A : Finset V) :
    (finsetSubsets A).length = 2 ^ A.card := by
  rw [finsetSubsets, length_listSubsets, Finset.length_sort]

theorem subset_of_mem_finsetSubsets {V : Type*} [LinearOrder V] {A S : Finset V}
    (hS : S ∈ finsetSubsets A) : S ⊆ A := by
  have h1 := subset_toFinset_of_mem_listSubsets hS
  intro x hx
  have := h1 hx
  rw [List.mem_toFinset, Finset.mem_sort] at this
  exact this

theorem mem_finsetSubsets_of_subset {V : Type*} [LinearOrder V] {A S : Finset V}
    (hS : S ⊆ A) : S ∈ finsetSubsets A := by
  refine mem_listSubsets_of_subset_toFinset fun x hx => ?_
  rw [List.mem_toFinset, Finset.mem_sort]
  exact hS hx

section EvalBest

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Evaluate a timed clustering producer `f` on every element of `xs`, retaining the clustering
with the fewest mistakes in `G` (starting from fallback `best`). -/
def evalBestTime (G : SignedGraph V) [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj]
    {α : Type*} (f : α → TimeM ℕ (Clustering V)) :
    Clustering V → List α → TimeM ℕ (Clustering V)
  | best, [] => pure best
  | best, a :: as => do
    let c ← f a
    TimeM.tick ((Fintype.card V + 1) ^ 2)
    let best' := if G.mistakes c < G.mistakes best then c else best
    evalBestTime G f best' as

theorem evalBestTime_mistakes_le_init (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] {α : Type*} (f : α → TimeM ℕ (Clustering V))
    (best : Clustering V) (xs : List α) :
    G.mistakes (evalBestTime G f best xs).ret ≤ G.mistakes best := by
  induction xs generalizing best with
  | nil => simp [evalBestTime]
  | cons a as ih =>
    simp only [evalBestTime, TimeM.ret_bind]
    refine (ih _).trans ?_
    split_ifs <;> omega

theorem evalBestTime_mistakes_le_mem (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] {α : Type*} (f : α → TimeM ℕ (Clustering V))
    (best : Clustering V) {xs : List α} {a : α} (ha : a ∈ xs) :
    G.mistakes (evalBestTime G f best xs).ret ≤ G.mistakes (f a).ret := by
  induction xs generalizing best with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [evalBestTime, TimeM.ret_bind]
    rcases List.mem_cons.mp ha with rfl | hmem
    · refine (evalBestTime_mistakes_le_init G f _ xs).trans ?_
      split_ifs <;> omega
    · exact ih _ hmem

theorem evalBestTime_isRespecting (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] {α : Type*} (f : α → TimeM ℕ (Clustering V))
    {B : Finset V} {best : Clustering V} {xs : List α}
    (hbest : IsRespecting B best) (hf : ∀ a ∈ xs, IsRespecting B (f a).ret) :
    IsRespecting B (evalBestTime G f best xs).ret := by
  induction xs generalizing best with
  | nil => simpa [evalBestTime] using hbest
  | cons x xs ih =>
    simp only [evalBestTime, TimeM.ret_bind]
    refine ih ?_ (fun a ha => hf a (List.mem_cons_of_mem x ha))
    split_ifs
    · exact hf x List.mem_cons_self
    · exact hbest

theorem evalBestTime_time_le (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] {α : Type*} (f : α → TimeM ℕ (Clustering V))
    (best : Clustering V) (xs : List α) {T : ℕ} (hT : ∀ a ∈ xs, (f a).time ≤ T) :
    (evalBestTime G f best xs).time ≤ xs.length * (T + (Fintype.card V + 1) ^ 2) := by
  induction xs generalizing best with
  | nil => simp [evalBestTime]
  | cons x xs ih =>
    simp only [evalBestTime, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have hx := hT x List.mem_cons_self
    have hrest := ih (if G.mistakes (f x).ret < G.mistakes best then (f x).ret else best)
      (fun a ha => hT a (List.mem_cons_of_mem x ha))
    rw [Nat.succ_mul]
    omega

end EvalBest

end SubsetAndBestCombinators

section MergeClusterBBC

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Build a clustering by setting `C` as a single cluster and clustering `H[V \ C]` with
deterministic complete-graph correlation clustering (`bbcClusterTime`). -/
def mergeClusterBBC (H : SignedGraph V) [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj]
    (C : Finset V) : TimeM ℕ (Clustering V) := do
  let 𝒞_rest ← bbcClusterTime (H.induceFinset (Finset.univ \ C))
  TimeM.tick ((Fintype.card V + 1) ^ 2)
  pure (mergeCluster C 𝒞_rest)

theorem mergeClusterBBC_isRespecting (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B C : Finset V} (hBC : B ⊆ C) :
    IsRespecting B (mergeClusterBBC H C).ret := by
  simp only [mergeClusterBBC, TimeM.ret_bind, TimeM.ret_pure]
  exact isRespecting_mergeCluster hBC _

theorem mergeClusterBBC_time_le (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (C : Finset V) :
    (mergeClusterBBC H C).time ≤ 6 * (Fintype.card V + 1) ^ 5 := by
  simp only [mergeClusterBBC, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  set n := Fintype.card V
  have hsub := bbcClusterTime_time_le (H.induceFinset (Finset.univ \ C))
  have hcard : Fintype.card (Finset.univ \ C : Finset V) ≤ n := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ _).trans_eq (Finset.card_univ)
  have hpow5 : (Fintype.card (Finset.univ \ C : Finset V) + 1) ^ 5 ≤ (n + 1) ^ 5 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hcard 1) 5
  have hpow2 : (n + 1) ^ 2 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
  have hsub' : (bbcClusterTime (H.induceFinset (Finset.univ \ C))).time ≤ 5 * (n + 1) ^ 5 :=
    hsub.trans (Nat.mul_le_mul_left 5 hpow5)
  omega

/-- Mistake bound for `mergeClusterBBC H C` whenever `H` is good-complete w.r.t. `B` and `B ⊆ C`. -/
theorem mistakes_mergeClusterBBC_le (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B C : Finset V} (hH : H.IsGoodComplete B) (hBC : B ⊆ C) :
    H.mistakes (mergeClusterBBC H C).ret ≤
      (H.negEdgesWithin C).card + (H.posEdgesBetween C (Finset.univ \ C)).card +
      17162 * H.optMistakesRespecting B := by
  simp only [mergeClusterBBC, TimeM.ret_bind, TimeM.ret_pure]
  rw [H.mistakes_mergeCluster C]
  have hcomp : (H.induceFinset (Finset.univ \ C)).IsComplete := by
    rw [SignedGraph.isComplete_iff]
    intro u v huv
    have huB : u.1 ∉ B := fun h => (Finset.mem_sdiff.mp u.2).2 (hBC h)
    have hvB : v.1 ∉ B := fun h => (Finset.mem_sdiff.mp v.2).2 (hBC h)
    have hne : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
    exact hH.good_adj u.1 v.1 huB hvB hne
  have hbbc := bbcClusterTime_approx (H.induceFinset (Finset.univ \ C)) hcomp
  obtain ⟨𝒪, _, h𝒪⟩ := H.exists_optClusteringRespecting B
  have hopt_le : (H.induceFinset (Finset.univ \ C)).optMistakes ≤ H.optMistakesRespecting B := by
    rw [← h𝒪]
    exact ((H.induceFinset (Finset.univ \ C)).optMistakes_le
      (restrictClustering 𝒪 (Finset.univ \ C))).trans
      (H.mistakes_restrictClustering_le 𝒪 (Finset.univ \ C))
  have : 17162 * (H.induceFinset (Finset.univ \ C)).optMistakes ≤
      17162 * H.optMistakesRespecting B := Nat.mul_le_mul_left 17162 hopt_le
  omega

/-- Mistake bound for `mergeClusterBBC H B` (`𝒞₂'`) on a reduced graph `H`: since all edges within
`B` are positive, `(H.negEdgesWithin B).card = 0`. -/
theorem mistakes_mergeClusterBBC_bad (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B : Finset V} (hH : H.IsReducedGraph B) :
    H.mistakes (mergeClusterBBC H B).ret ≤
      (H.posEdgesBetween B (Finset.univ \ B)).card + 17162 * H.optMistakesRespecting B := by
  have hle := mistakes_mergeClusterBBC_le H hH.goodComplete (Finset.Subset.refl B)
  have hneg0 : (H.negEdgesWithin B).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SignedGraph.mem_negEdgesWithin, SimpleGraph.mem_edgeFinset] at he
      exact H.not_neg_adj_of_pos (hH.goodComplete.bad_pos u (he.2 u (Sym2.mem_mk_left u v))
        v (he.2 v (Sym2.mem_mk_right u v)) he.1.ne) he.1
  omega

end MergeClusterBBC

section CleanClusterBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a `13δ`-clean cluster `C` with `|C| > 65 |B|` (`B ≠ ∅`), every good vertex `v ∈ C \ B`
has at least `2 * |N^-(v) ∩ C|` (and at least `|C| / 2`, in fact `2 * pos ≥ |C|`) positive
neighbors in `C \ B`. -/
theorem clean_good_vertex_pos_ge (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B C : Finset V} (hH : H.IsGoodComplete B) (hBC : B ⊆ C)
    (hBne : B.Nonempty) (hclean : H.IsDeltaClean (13 * deltaParam) B C)
    (hC_large : 65 * B.card < C.card) {v : V} (hv : v ∈ C \ B) :
    2 * (H.negNeighbors v ∩ C).card ≤ (H.posNeighbors v ∩ (C \ B)).card ∧
    C.card ≤ 2 * (H.posNeighbors v ∩ (C \ B)).card := by
  have hv_good := (H.isDeltaClean_of_subset hBC hclean).1 v hv
  have hneg_real : ((H.negNeighbors v ∩ C).card : ℝ) ≤ (13 * deltaParam) * (C.card : ℝ) :=
    hv_good.neg_le
  have hneg_nat : 65 * (H.negNeighbors v ∩ C).card ≤ 13 * C.card := by
    have hr : ((65 * (H.negNeighbors v ∩ C).card : ℕ) : ℝ) ≤ ((13 * C.card : ℕ) : ℝ) := by
      rw [deltaParam_eq] at hneg_real
      push_cast
      linarith
    exact Nat.cast_le.mp hr
  have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
  have hpart : (H.posNeighbors v ∩ (C \ B)).card + (H.negNeighbors v ∩ (C \ B)).card =
      (C \ B).card - 1 := by
    have hdisj : Disjoint (H.posNeighbors v ∩ (C \ B)) (H.negNeighbors v ∩ (C \ B)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact H.not_neg_adj_of_pos (H.mem_posNeighbors.mp (Finset.mem_inter.mp hw1).1)
        (H.mem_negNeighbors.mp (Finset.mem_inter.mp hw2).1)
    have hunion :
        (H.posNeighbors v ∩ (C \ B)) ∪ (H.negNeighbors v ∩ (C \ B)) = (C \ B).erase v := by
      ext w
      simp only [Finset.mem_union, Finset.mem_inter, SignedGraph.mem_posNeighbors,
        SignedGraph.mem_negNeighbors, Finset.mem_erase, Finset.mem_sdiff]
      constructor
      · rintro (⟨hp, hw⟩ | ⟨hn, hw⟩)
        · exact ⟨hp.ne', hw⟩
        · exact ⟨hn.ne', hw⟩
      · rintro ⟨hne, hwC, hwB⟩
        rcases hH.good_adj v w hvB hwB hne.symm with hp | hn
        · exact Or.inl ⟨hp, hwC, hwB⟩
        · exact Or.inr ⟨hn, hwC, hwB⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hv]
  have hCB_card : (C \ B).card = C.card - B.card := Finset.card_sdiff_of_subset hBC
  have hneg_sub : (H.negNeighbors v ∩ (C \ B)).card ≤ (H.negNeighbors v ∩ C).card :=
    Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset)
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hBne
  omega

/-- Key structural bound for any `13δ`-clean cluster `C` (`|C| > 65 |B|`, `B ≠ ∅`) and any
intermediate set `D` (`C_B' ⊆ D ⊆ C`) relative to a `B`-respecting clustering `𝒪'` whose
non-singleton clusters other than `C_B'` are disjoint from `C`:
1. `(H.posEdgesBetween D (Finset.univ \ D)).card ≤ H.posMistakes 𝒪'`, and
2. `(H.negEdgesWithin D).card ≤ H.mistakes 𝒪'`. -/
theorem card_edges_of_thirteenDeltaClean (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B C D : Finset V} {b₀ : V}
    (hH : H.IsReducedGraph B) (hb₀ : b₀ ∈ B)
    {𝒪' : Clustering V} (h𝒪'_resp : IsRespecting B 𝒪')
    (hCB_sub_D : 𝒪'.part b₀ ⊆ D) (hD_sub_C : D ⊆ C)
    (hclean : H.IsDeltaClean (13 * deltaParam) B C)
    (hC_large : 65 * B.card < C.card)
    (hdisj_other : ∀ P ∈ 𝒪'.parts, P ≠ 𝒪'.part b₀ → P.card = 1 ∨ Disjoint C P) :
    (H.posEdgesBetween D (Finset.univ \ D)).card ≤ H.posMistakes 𝒪' ∧
    (H.negEdgesWithin D).card ≤ H.mistakes 𝒪' := by
  set C_B' := 𝒪'.part b₀
  have hB_sub_CB : B ⊆ C_B' := fun b hb => by
    rw [𝒪'.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ b₀)]
    exact h𝒪'_resp b hb b₀ hb₀
  have hBC : B ⊆ C := hB_sub_CB.trans (hCB_sub_D.trans hD_sub_C)
  have hsing : ∀ v ∈ C \ C_B', 𝒪'.part v = {v} := by
    intro v hv
    obtain ⟨hvC, hvCB⟩ := Finset.mem_sdiff.mp hv
    have hne : 𝒪'.part v ≠ C_B' := fun h => hvCB (h ▸ 𝒪'.mem_part (Finset.mem_univ v))
    rcases hdisj_other (𝒪'.part v) (𝒪'.part_mem.mpr (Finset.mem_univ v)) hne with hcard1 | hdisj
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
      have hvw : v = w := Finset.mem_singleton.mp (hw ▸ 𝒪'.mem_part (Finset.mem_univ v))
      exact hw.trans (by rw [hvw])
    · exact absurd (𝒪'.mem_part (Finset.mem_univ v)) (Finset.disjoint_left.mp hdisj hvC)
  have hpos_bound : (H.posEdgesBetween D (Finset.univ \ D)).card ≤ H.posMistakes 𝒪' := by
    rw [H.posMistakes_eq_card_filter]
    refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
    · intro ⟨u, w⟩ hp
      simp only [Finset.mem_coe, SignedGraph.mem_posEdgesBetween, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
        decide_eq_true_eq]
      refine ⟨hp.2.2, fun hpart => ?_⟩
      by_cases huCB : u ∈ C_B'
      · have hu_eq : 𝒪'.part u = C_B' :=
          (𝒪'.mem_part_iff_part_eq_part (Finset.mem_univ u) (Finset.mem_univ b₀)).mp huCB
        have hwCB : w ∈ C_B' := by
          rw [← hu_eq, hpart]; exact 𝒪'.mem_part (Finset.mem_univ w)
        exact hp.2.1 (hCB_sub_D hwCB)
      · have hu_sing : 𝒪'.part u = {u} := hsing u (Finset.mem_sdiff.mpr ⟨hD_sub_C hp.1, huCB⟩)
        have hwu : w = u := Finset.mem_singleton.mp
          (by rw [← hu_sing, hpart]; exact 𝒪'.mem_part (Finset.mem_univ w))
        exact hp.2.2.ne hwu.symm
    · intro ⟨u₁, w₁⟩ hp₁ ⟨u₂, w₂⟩ hp₂ heq
      simp only [Finset.mem_coe, SignedGraph.mem_posEdgesBetween, Finset.mem_sdiff] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
      · rfl
      · dsimp only at h1; exact absurd (h1 ▸ hp₂.2.1.2) (not_not.mpr hp₁.1)
  have hneg_bound : (H.negEdgesWithin D).card ≤ H.mistakes 𝒪' := by
    have hsub : H.negEdgesWithin D ⊆ H.negEdgesWithin C := by
      intro e he
      simp only [SignedGraph.mem_negEdgesWithin] at he ⊢
      exact ⟨he.1, fun w hw => hD_sub_C (he.2 w hw)⟩
    refine (Finset.card_le_card hsub).trans ?_
    set E_all := H.negEdgesWithin C
    set E_in := E_all.filter fun e => ∀ w ∈ e, w ∈ C_B'
    set E_out := E_all.filter fun e => ¬ (∀ w ∈ e, w ∈ C_B')
    have hsp : E_all.card = E_in.card + E_out.card := (card_filter_add_not _ _).symm
    have hEin_le : E_in.card ≤ H.negMistakes 𝒪' := by
      rw [H.negMistakes_eq_card_filter]
      refine Finset.card_le_card fun e he => ?_
      induction e using Sym2.ind with
      | _ x y =>
        simp only [E_in, E_all, Finset.mem_filter, SignedGraph.mem_negEdgesWithin,
          SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq] at he ⊢
        have hxCB := he.2 x (Sym2.mem_mk_left x y)
        have hyCB := he.2 y (Sym2.mem_mk_right x y)
        exact ⟨he.1.1,
          ((𝒪'.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ b₀)).mp hxCB).trans
          ((𝒪'.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ b₀)).mp hyCB).symm⟩
    have hEout_le : E_out.card ≤ H.posMistakes 𝒪' := by
      set G_out := C \ C_B'
      have hEout_sub : E_out ⊆ (H.negEdgesBetween G_out C).image (fun p => s(p.1, p.2)) := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          simp only [E_out, E_all, Finset.mem_filter, SignedGraph.mem_negEdgesWithin,
            SimpleGraph.mem_edgeFinset] at he
          have hxC := he.1.2 x (Sym2.mem_mk_left x y)
          have hyC := he.1.2 y (Sym2.mem_mk_right x y)
          by_cases hxCB : x ∈ C_B'
          · have hyCB : y ∉ C_B' := fun hyCB => he.2 fun w hw => by
              rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
            refine Finset.mem_image.mpr ⟨(y, x), ?_, Sym2.eq_swap⟩
            exact H.mem_negEdgesBetween.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hyC, hyCB⟩, hxC, he.1.1.symm⟩
          · refine Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩
            exact H.mem_negEdgesBetween.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hxC, hxCB⟩, hyC, he.1.1⟩
      have h1 : E_out.card ≤ ∑ v ∈ G_out, (H.negNeighbors v ∩ C).card := by
        calc E_out.card
            ≤ ((H.negEdgesBetween G_out C).image (fun p => s(p.1, p.2))).card :=
              Finset.card_le_card hEout_sub
          _ ≤ (H.negEdgesBetween G_out C).card := Finset.card_image_le
          _ = ∑ v ∈ G_out, (H.negNeighbors v ∩ C).card := H.card_negEdgesBetween_eq_sum_left _ _
      have h2 : 2 * ∑ v ∈ G_out, (H.negNeighbors v ∩ C).card ≤
          ∑ v ∈ G_out, (H.posNeighbors v ∩ (C \ B)).card := by
        rw [two_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v hv => ?_
        have hvCB : v ∈ C \ B :=
          Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1,
            fun hvB => (Finset.mem_sdiff.mp hv).2 (hB_sub_CB hvB)⟩
        have hpos_ge := (clean_good_vertex_pos_ge H hH.goodComplete hBC ⟨b₀, hb₀⟩ hclean
          hC_large hvCB).1
        omega
      have h3 : ∑ v ∈ G_out, (H.posNeighbors v ∩ (C \ B)).card ≤ 2 * H.posMistakes 𝒪' := by
        rw [H.two_mul_posMistakes 𝒪']
        have hpt : ∑ v ∈ G_out, (H.posNeighbors v ∩ (C \ B)).card ≤
            ∑ v ∈ G_out, (H.posNeighbors v \ 𝒪'.part v).card := by
          refine Finset.sum_le_sum fun v hv => Finset.card_le_card fun w hw => ?_
          have hposw := H.mem_posNeighbors.mp (Finset.mem_inter.mp hw).1
          rw [hsing v hv]
          exact Finset.mem_sdiff.mpr ⟨H.mem_posNeighbors.mpr hposw,
            fun h => hposw.ne' (Finset.mem_singleton.mp h)⟩
        exact hpt.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G_out)
          fun _ _ _ => Nat.zero_le _)
      omega
    rw [H.mistakes_eq_add]
    omega
  exact ⟨hpos_bound, hneg_bound⟩

/-- Corollary: for any `13δ`-clean `C` (`|C| > 65 |B|`) satisfying Lemma 5 Condition 2 relative to
`𝒪'` (with `H.mistakes 𝒪' ≤ 17161 * H.optMistakesRespecting B`), `mergeClusterBBC H D` for any
`C_B' ⊆ D ⊆ C` achieves at most `51484 * H.optMistakesRespecting B` mistakes. -/
theorem mistakes_mergeClusterBBC_of_thirteenDeltaClean [LinearOrder V] (H : SignedGraph V)
    [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj] {B C D : Finset V} {b₀ : V}
    (hH : H.IsReducedGraph B) (hb₀ : b₀ ∈ B)
    {𝒪' : Clustering V} (h𝒪'_resp : IsRespecting B 𝒪')
    (h𝒪'_cost : H.mistakes 𝒪' ≤ 17161 * H.optMistakesRespecting B)
    (hCB_sub_D : 𝒪'.part b₀ ⊆ D) (hD_sub_C : D ⊆ C)
    (hclean : H.IsDeltaClean (13 * deltaParam) B C)
    (hC_large : 65 * B.card < C.card)
    (hdisj_other : ∀ P ∈ 𝒪'.parts, P ≠ 𝒪'.part b₀ → P.card = 1 ∨ Disjoint C P) :
    H.mistakes (mergeClusterBBC H D).ret ≤ 51484 * H.optMistakesRespecting B := by
  have hB_sub_D : B ⊆ D := fun b hb => hCB_sub_D (by
    rw [𝒪'.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ b₀)]
    exact h𝒪'_resp b hb b₀ hb₀)
  have h1 := mistakes_mergeClusterBBC_le H hH.goodComplete hB_sub_D
  obtain ⟨hpos, hneg⟩ := card_edges_of_thirteenDeltaClean H hH hb₀ h𝒪'_resp hCB_sub_D hD_sub_C
    hclean hC_large hdisj_other
  have hpos_le : H.posMistakes 𝒪' ≤ H.mistakes 𝒪' := by rw [H.mistakes_eq_add]; omega
  omega

end CleanClusterBounds

section MoreNegativeEdges

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- **Algorithm `more_negative_edges`** (`arXiv:2503.00281`, `main.tex:349-371`):
given a reduced graph `H`, bad set `B`, and cluster `C ⊇ B`:
1. Computes `𝒞₂' = mergeClusterBBC H B`.
2. If `|(N^-(B) ∩ C) \ B| < 3 |B|`, enumerates all subsets `R` of `(N^-(B) ∩ C) \ B` and
   evaluates `mergeClusterBBC H ((C \ R) ∪ B)`.
3. Otherwise, selects `3 |B|` vertices `N ⊆ (N^-(B) ∩ C) \ B` and runs `goodReplaceBadTime H B B⁺`
   for every subset `B⁺ ⊆ N` with `|B⁺| ≥ |B|`.
Returns the candidate clustering (including `𝒞₂'`) with the fewest mistakes in `H`. -/
def moreNegativeEdgesTime (H : SignedGraph V) [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj]
    (B C : Finset V) : TimeM ℕ (Clustering V) := do
  let 𝒞₂' ← mergeClusterBBC H B
  let negC := (H.negNeighborsSet B ∩ C) \ B
  if negC.card < 3 * B.card then
    evalBestTime H (fun R => mergeClusterBBC H ((C \ R) ∪ B)) 𝒞₂' (finsetSubsets negC)
  else
    let N := takeFirst negC (3 * B.card)
    evalBestTime H (fun Bplus =>
      if B.card ≤ Bplus.card then goodReplaceBadTime H B Bplus else pure 𝒞₂')
      𝒞₂' (finsetSubsets N)

theorem moreNegativeEdgesTime_isRespecting (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B C : Finset V) :
    IsRespecting B (moreNegativeEdgesTime H B C).ret := by
  dsimp only [moreNegativeEdgesTime]
  simp only [TimeM.ret_bind]
  have h𝒞₂ : IsRespecting B (mergeClusterBBC H B).ret :=
    mergeClusterBBC_isRespecting H (Finset.Subset.refl B)
  split_ifs
  · exact evalBestTime_isRespecting H _ h𝒞₂ fun _ _ =>
      mergeClusterBBC_isRespecting H Finset.subset_union_right
  · exact evalBestTime_isRespecting H _ h𝒞₂ fun Bplus _ => by
      split_ifs
      · exact goodReplaceBadTime_isRespecting H B Bplus
      · exact h𝒞₂

theorem moreNegativeEdgesTime_time_le (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] (B C : Finset V) :
    (moreNegativeEdgesTime H B C).time ≤ 16 * 2 ^ (3 * B.card) * (Fintype.card V + 1) ^ 5 := by
  dsimp only [moreNegativeEdgesTime]
  simp only [TimeM.time_bind]
  set n := Fintype.card V
  have h1 : (mergeClusterBBC H B).time ≤ 6 * (n + 1) ^ 5 := mergeClusterBBC_time_le H B
  have hpow2 : (n + 1) ^ 2 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
  have hpos_pow : 1 ≤ 2 ^ (3 * B.card) := Nat.one_le_two_pow
  split_ifs with hlt
  · have h2 := evalBestTime_time_le H (fun R => mergeClusterBBC H ((C \ R) ∪ B))
      (mergeClusterBBC H B).ret (finsetSubsets ((H.negNeighborsSet B ∩ C) \ B))
      (T := 6 * (n + 1) ^ 5) (fun R _ => mergeClusterBBC_time_le H _)
    rw [length_finsetSubsets] at h2
    have hpow_le : 2 ^ ((H.negNeighborsSet B ∩ C) \ B).card ≤ 2 ^ (3 * B.card) :=
      Nat.pow_le_pow_right (by norm_num) hlt.le
    have h3 : 2 ^ ((H.negNeighborsSet B ∩ C) \ B).card * (6 * (n + 1) ^ 5 + (n + 1) ^ 2) ≤
        7 * 2 ^ (3 * B.card) * (n + 1) ^ 5 := by
      calc 2 ^ ((H.negNeighborsSet B ∩ C) \ B).card * (6 * (n + 1) ^ 5 + (n + 1) ^ 2)
          ≤ 2 ^ (3 * B.card) * (7 * (n + 1) ^ 5) :=
            Nat.mul_le_mul hpow_le (by omega)
        _ = 7 * 2 ^ (3 * B.card) * (n + 1) ^ 5 := by ring
    have h1' : 6 * (n + 1) ^ 5 ≤ 6 * 2 ^ (3 * B.card) * (n + 1) ^ 5 := by
      calc 6 * (n + 1) ^ 5 = 6 * 1 * (n + 1) ^ 5 := by ring
        _ ≤ 6 * 2 ^ (3 * B.card) * (n + 1) ^ 5 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hpos_pow)
    linarith
  · have hge : 3 * B.card ≤ ((H.negNeighborsSet B ∩ C) \ B).card := Nat.le_of_not_lt hlt
    have h2 := evalBestTime_time_le H
      (fun Bplus => if B.card ≤ Bplus.card then goodReplaceBadTime H B Bplus
        else pure (mergeClusterBBC H B).ret)
      (mergeClusterBBC H B).ret
      (finsetSubsets (takeFirst ((H.negNeighborsSet B ∩ C) \ B) (3 * B.card)))
      (T := 9 * (n + 1) ^ 5) (fun Bplus _ => by
        split_ifs
        · exact goodReplaceBadTime_time_le H B Bplus
        · simp)
    rw [length_finsetSubsets, card_takeFirst _ hge] at h2
    have h3 : 2 ^ (3 * B.card) * (9 * (n + 1) ^ 5 + (n + 1) ^ 2) ≤
        10 * 2 ^ (3 * B.card) * (n + 1) ^ 5 := by
      calc 2 ^ (3 * B.card) * (9 * (n + 1) ^ 5 + (n + 1) ^ 2)
          ≤ 2 ^ (3 * B.card) * (10 * (n + 1) ^ 5) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 10 * 2 ^ (3 * B.card) * (n + 1) ^ 5 := by ring
    have h1' : 6 * (n + 1) ^ 5 ≤ 6 * 2 ^ (3 * B.card) * (n + 1) ^ 5 := by
      calc 6 * (n + 1) ^ 5 = 6 * 1 * (n + 1) ^ 5 := by ring
        _ ≤ 6 * 2 ^ (3 * B.card) * (n + 1) ^ 5 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hpos_pow)
    linarith

/-- **Approximation guarantee of `moreNegativeEdgesTime`** (`arXiv:2503.00281`, `main.tex:343-371`):
under `H.IsReducedGraph B`, `b₀ ∈ B`, an optimal `B`-respecting clustering `𝒪` with `δ`-clean
refinement `𝒪'` (`H.mistakes 𝒪' ≤ 17161 * H.optMistakesRespecting B`), and a `13δ`-clean cluster
`C ⊇ C_B'` (`|C| > 65 |B|`) disjoint from all non-singleton clusters of `𝒪'` other than `C_B'`,
`moreNegativeEdgesTime H B C` incurs at most `68653 * H.optMistakesRespecting B` mistakes. -/
theorem moreNegativeEdgesTime_approx (H : SignedGraph V) [DecidableRel H.pos.Adj]
    [DecidableRel H.neg.Adj] {B C : Finset V} {b₀ : V}
    (hH : H.IsReducedGraph B) (hb₀ : b₀ ∈ B)
    {𝒪 𝒪' : Clustering V}
    (h𝒪_opt : H.mistakes 𝒪 = H.optMistakesRespecting B)
    (h𝒪'_resp : IsRespecting B 𝒪')
    (h𝒪'_ref : ∀ v : V, 𝒪'.part v ⊆ 𝒪.part v)
    (h𝒪'_cost : H.mistakes 𝒪' ≤ 17161 * H.optMistakesRespecting B)
    (hCB_sub_C : 𝒪'.part b₀ ⊆ C)
    (hclean : H.IsDeltaClean (13 * deltaParam) B C)
    (hC_large : 65 * B.card < C.card)
    (hdisj_other : ∀ P ∈ 𝒪'.parts, P ≠ 𝒪'.part b₀ → P.card = 1 ∨ Disjoint C P) :
    H.mistakes (moreNegativeEdgesTime H B C).ret ≤ 68653 * H.optMistakesRespecting B := by
  set C_B' := 𝒪'.part b₀
  have hB_sub_CB : B ⊆ C_B' := fun b hb => by
    rw [𝒪'.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ b₀)]
    exact h𝒪'_resp b hb b₀ hb₀
  have hBC : B ⊆ C := hB_sub_CB.trans hCB_sub_C
  dsimp only [moreNegativeEdgesTime]
  simp only [TimeM.ret_bind]
  set negC := (H.negNeighborsSet B ∩ C) \ B
  split_ifs with hlt
  · -- Branch 1: `|negC| < 3|B|`; subset `R = negC \ C_B'` yields `D = C \ R` with `C_B' ⊆ D ⊆ C`.
    let R := negC \ C_B'
    have hR_sub : R ⊆ negC := Finset.sdiff_subset
    have hmem : R ∈ finsetSubsets negC := mem_finsetSubsets_of_subset hR_sub
    have hle := evalBestTime_mistakes_le_mem H (fun R => mergeClusterBBC H ((C \ R) ∪ B))
      (mergeClusterBBC H B).ret hmem
    have hD_eq : (C \ R) ∪ B = C \ R := Finset.union_eq_left.mpr fun b hb =>
      Finset.mem_sdiff.mpr ⟨hBC hb, fun h => (Finset.mem_sdiff.mp h).2 (hB_sub_CB hb)⟩
    rw [hD_eq] at hle
    have hCB_sub_D : C_B' ⊆ C \ R := fun x hx =>
      Finset.mem_sdiff.mpr ⟨hCB_sub_C hx, fun h => (Finset.mem_sdiff.mp h).2 hx⟩
    have hbound := mistakes_mergeClusterBBC_of_thirteenDeltaClean H hH hb₀ h𝒪'_resp h𝒪'_cost
      hCB_sub_D Finset.sdiff_subset hclean hC_large hdisj_other
    omega
  · -- Branch 2: `|negC| ≥ 3|B|`; split `N = takeFirst negC (3|B|)` by `C_B'`.
    have hge : 3 * B.card ≤ negC.card := Nat.le_of_not_lt hlt
    set N := takeFirst negC (3 * B.card)
    have hN_sub : N ⊆ negC := takeFirst_subset negC (3 * B.card)
    have hN_card : N.card = 3 * B.card := card_takeFirst negC hge
    set N_in := N ∩ C_B'
    set N_out := N \ C_B'
    have hN_split : N_in.card + N_out.card = 3 * B.card := by
      have hdisj : Disjoint N_in N_out := Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hunion : N_in ∪ N_out = N := by
        ext x; simp only [N_in, N_out, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hN_card]
    by_cases hNin : B.card ≤ N_in.card
    · -- Subcase 2a: `|N ∩ C_B'| ≥ |B|`, so `goodReplaceBadTime H B N_in` applies to true `𝒪`.
      have hmem : N_in ∈ finsetSubsets N := mem_finsetSubsets_of_subset Finset.inter_subset_left
      have hle := evalBestTime_mistakes_le_mem H
        (fun Bplus => if B.card ≤ Bplus.card then goodReplaceBadTime H B Bplus
          else pure (mergeClusterBBC H B).ret)
        (mergeClusterBBC H B).ret hmem
      simp only [hNin, ↓reduceIte] at hle
      have hdisj_B : Disjoint B N_in := Finset.disjoint_left.mpr fun b hb hNin_b =>
        (Finset.mem_sdiff.mp (hN_sub (Finset.mem_inter.mp hNin_b).1)).2 hb
      have h𝒪_resp_union : IsRespecting (B ∪ N_in) 𝒪 := by
        have hsub_𝒪 : B ∪ N_in ⊆ 𝒪.part b₀ := by
          intro x hx
          rcases Finset.mem_union.mp hx with hxB | hxNin
          · exact h𝒪'_ref b₀ (hB_sub_CB hxB)
          · exact h𝒪'_ref b₀ (Finset.mem_inter.mp hxNin).2
        intro u hu v hv
        exact ((𝒪.mem_part_iff_part_eq_part (Finset.mem_univ u) (Finset.mem_univ b₀)).mp
          (hsub_𝒪 hu)).trans
          ((𝒪.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ b₀)).mp
            (hsub_𝒪 hv)).symm
      have hgrb := goodReplaceBadTime_approx H hH hdisj_B hNin h𝒪_resp_union
      rw [h𝒪_opt] at hgrb
      exact hle.trans hgrb
    · -- Subcase 2b: `|N \ C_B'| ≥ 2|B|`, so `|B| * |C| ≤ 2 * posMistakes 𝒪'` and `𝒞₂'` wins.
      have hNout_ge : 2 * B.card ≤ N_out.card := by omega
      have hsing : ∀ v ∈ N_out, 𝒪'.part v = {v} := by
        intro v hv
        have hvC : v ∈ C := (Finset.mem_inter.mp (Finset.mem_sdiff.mp
          (hN_sub (Finset.mem_sdiff.mp hv).1)).1).2
        have hvCB : v ∉ C_B' := (Finset.mem_sdiff.mp hv).2
        have hne : 𝒪'.part v ≠ C_B' := fun h => hvCB (h ▸ 𝒪'.mem_part (Finset.mem_univ v))
        rcases hdisj_other (𝒪'.part v) (𝒪'.part_mem.mpr (Finset.mem_univ v)) hne with hc1 | hd
        · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
          have hvw : v = w := Finset.mem_singleton.mp (hw ▸ 𝒪'.mem_part (Finset.mem_univ v))
          exact hw.trans (by rw [hvw])
        · exact absurd (𝒪'.mem_part (Finset.mem_univ v)) (Finset.disjoint_left.mp hd hvC)
      have hBC_bound : B.card * C.card ≤ 2 * H.posMistakes 𝒪' := by
        have hsum1 : N_out.card * C.card ≤
            2 * ∑ v ∈ N_out, (H.posNeighbors v ∩ (C \ B)).card := by
          rw [two_mul, ← Finset.sum_add_distrib, ← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun v hv => ?_
          have hvCB : v ∈ C \ B := by
            have hvN := hN_sub (Finset.mem_sdiff.mp hv).1
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hvN).1).2,
              (Finset.mem_sdiff.mp hvN).2⟩
          have h2pos := (clean_good_vertex_pos_ge H hH.goodComplete hBC ⟨b₀, hb₀⟩ hclean
            hC_large hvCB).2
          omega
        have hsum2 : ∑ v ∈ N_out, (H.posNeighbors v ∩ (C \ B)).card ≤ 2 * H.posMistakes 𝒪' := by
          rw [H.two_mul_posMistakes 𝒪']
          have hpt : ∑ v ∈ N_out, (H.posNeighbors v ∩ (C \ B)).card ≤
              ∑ v ∈ N_out, (H.posNeighbors v \ 𝒪'.part v).card := by
            refine Finset.sum_le_sum fun v hv => Finset.card_le_card fun w hw => ?_
            have hposw := H.mem_posNeighbors.mp (Finset.mem_inter.mp hw).1
            rw [hsing v hv]
            exact Finset.mem_sdiff.mpr ⟨H.mem_posNeighbors.mpr hposw,
              fun h => hposw.ne' (Finset.mem_singleton.mp h)⟩
          exact hpt.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N_out)
            fun _ _ _ => Nat.zero_le _)
        have hmul : 2 * (B.card * C.card) ≤ N_out.card * C.card := by
          calc 2 * (B.card * C.card) = (2 * B.card) * C.card := by ring
            _ ≤ N_out.card * C.card := Nat.mul_le_mul_right C.card hNout_ge
        omega
      have hpos_B : (H.posEdgesBetween B (Finset.univ \ B)).card ≤ 3 * H.posMistakes 𝒪' := by
        have hsplit_set : Finset.univ \ B = (C \ B) ∪ (Finset.univ \ C) := by
          ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
          by_cases hxC : x ∈ C
          · simp [hxC]
          · exact ⟨fun _ => Or.inr hxC, fun _ hxB => hxC (hBC hxB)⟩
        have hpos_le_add : (H.posEdgesBetween B (Finset.univ \ B)).card ≤
            (H.posEdgesBetween B (C \ B)).card + (H.posEdgesBetween B (Finset.univ \ C)).card := by
          have hsub : H.posEdgesBetween B (Finset.univ \ B) ⊆
              H.posEdgesBetween B (C \ B) ∪ H.posEdgesBetween B (Finset.univ \ C) := by
            intro p hp
            simp only [SignedGraph.mem_posEdgesBetween, Finset.mem_union] at hp ⊢
            rw [hsplit_set] at hp
            rcases Finset.mem_union.mp hp.2.1 with h1 | h2
            · exact Or.inl ⟨hp.1, h1, hp.2.2⟩
            · exact Or.inr ⟨hp.1, h2, hp.2.2⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hpart1 : (H.posEdgesBetween B (C \ B)).card ≤ B.card * C.card := by
          calc (H.posEdgesBetween B (C \ B)).card
              ≤ (B ×ˢ (C \ B)).card := Finset.card_le_card fun p hp =>
                Finset.mem_product.mpr ⟨(H.mem_posEdgesBetween.mp hp).1,
                  (H.mem_posEdgesBetween.mp hp).2.1⟩
            _ = B.card * (C \ B).card := Finset.card_product _ _
            _ ≤ B.card * C.card := Nat.mul_le_mul_left _ (Finset.card_le_card Finset.sdiff_subset)
        have hpart2 : (H.posEdgesBetween B (Finset.univ \ C)).card ≤ H.posMistakes 𝒪' := by
          have hsub : H.posEdgesBetween B (Finset.univ \ C) ⊆
              H.posEdgesBetween C (Finset.univ \ C) := fun p hp => by
            simp only [SignedGraph.mem_posEdgesBetween] at hp ⊢
            exact ⟨hBC hp.1, hp.2.1, hp.2.2⟩
          exact (Finset.card_le_card hsub).trans
            (card_edges_of_thirteenDeltaClean H hH hb₀ h𝒪'_resp hCB_sub_C
              (Finset.Subset.refl C) hclean hC_large hdisj_other).1
        omega
      have hle := evalBestTime_mistakes_le_init H
        (fun Bplus => if B.card ≤ Bplus.card then goodReplaceBadTime H B Bplus
          else pure (mergeClusterBBC H B).ret)
        (mergeClusterBBC H B).ret (finsetSubsets N)
      have h𝒞₂ := mistakes_mergeClusterBBC_bad H hH
      have hpos_le : H.posMistakes 𝒪' ≤ H.mistakes 𝒪' := by rw [H.mistakes_eq_add]; omega
      omega

end MoreNegativeEdges

end Papers.arxiv_2503_00281
