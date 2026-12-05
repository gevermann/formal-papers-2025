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
public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2503_00281.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# FPT Vertex Cover, Set Partitions, and Isolating-Cut Multiway Cut (`arXiv:2503.00281`)

This module formalizes the three outer subroutines of `Algorithm CC` (`main.tex:181-203`):

1. **Exact FPT Vertex Cover (`minVertexCoverTime`)**: bounded search tree with iterative deepening
   finding a minimum vertex cover `V_b` of `G.emptyGraph` of size `k = vertexCoverNum.toNat` in
   `O(2 ^ k · (n + 1) ^ 2)` time.
2. **Set Partition Enumeration (`allPartitions`)**: computable enumeration of all set partitions of
   `V_b` of cardinality `≤ 2 ^ (|V_b| ^ 2)`, containing the exact restriction of every clustering.
3. **2-Approximation Multiway Cut (`isolatingCutMultiwayTime`)**: Dahlhaus–Johnson–Papadimitriou–
   Seymour–Yannakakis isolating-cut multiway cut on `Fin n` built directly on
   `Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense` and `edmondsKarpDense_correct`, partitioning
   `Fin n` into block-containing parts `V_i ⊇ B_i` (`V_i ∩ V_b = B_i`) plus a good-only remainder
   with at most `2 * G.posMistakes 𝒪` positive edges cut across parts.

## Main definitions

* `Papers.arxiv_2503_00281.minVertexCoverTime`
* `Papers.arxiv_2503_00281.allPartitions`
* `Papers.arxiv_2503_00281.isolatingCutMultiwayTime`
* `Papers.arxiv_2503_00281.multiwayToClustering`

## Main results

* `Papers.arxiv_2503_00281.minVertexCoverTime_isVertexCover`
* `Papers.arxiv_2503_00281.minVertexCoverTime_card`
* `Papers.arxiv_2503_00281.minVertexCoverTime_time_le`
* `Papers.arxiv_2503_00281.length_allPartitions_le`
* `Papers.arxiv_2503_00281.exists_mem_allPartitions_matching`
* `Papers.arxiv_2503_00281.isolatingCutMultiwayTime_spec`
* `Papers.arxiv_2503_00281.isolatingCutMultiwayTime_posMistakes_le`
* `Papers.arxiv_2503_00281.isolatingCutMultiwayTime_time_le`
-/

public section

namespace Papers.arxiv_2503_00281

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.MaxFlow

/-! ### Part 1: Exact FPT Minimum Vertex Cover -/

private theorem exists_min_vertexCover_finset {V : Type*} [Finite V] (G : SignedGraph V) :
    ∃ T : Finset V, G.emptyGraph.IsVertexCover (T : Set V) ∧
      T.card = G.emptyGraph.vertexCoverNum.toNat := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨s, hs_card, hs_vc⟩ := G.emptyGraph.vertexCoverNum_exists
  refine ⟨s.toFinset, by simpa using hs_vc, ?_⟩
  have h1 : s.encard = (s.toFinset.card : ENat) := Set.encard_eq_coe_toFinset_card s
  rw [← hs_card, h1, ENat.toNat_natCast]

section MinVertexCover

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Find an edge of `G.emptyGraph` with neither endpoint in `S`, or `none` if `S` is a vertex
cover of `G.emptyGraph`. -/
def findUncoveredEdge (G : SignedGraph V) [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj]
    (S : Finset V) : Option (V × V) :=
  let rem := (Finset.univ \ S).sort (· ≤ ·)
  (rem.flatMap fun u => rem.map fun v => (u, v)).find? fun p =>
    decide (p.1 ≠ p.2 ∧ ¬ G.pos.Adj p.1 p.2 ∧ ¬ G.neg.Adj p.1 p.2)

private theorem findUncoveredEdge_eq_some (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] {S : Finset V} {u v : V}
    (h : findUncoveredEdge G S = some (u, v)) :
    G.emptyGraph.Adj u v ∧ u ∉ S ∧ v ∉ S := by
  dsimp only [findUncoveredEdge] at h
  have hpred := List.find?_some h
  dsimp only at hpred
  have hmem := List.mem_of_find?_eq_some h
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hmem
  obtain ⟨u', hu', v', hv', rfl, rfl⟩ := hmem
  rw [Finset.mem_sort, Finset.mem_sdiff] at hu' hv'
  exact ⟨G.emptyGraph_adj_iff.mpr (of_decide_eq_true hpred), hu'.2, hv'.2⟩

private theorem findUncoveredEdge_eq_none_iff (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (S : Finset V) :
    findUncoveredEdge G S = none ↔ G.emptyGraph.IsVertexCover (S : Set V) := by
  dsimp only [findUncoveredEdge]
  rw [List.find?_eq_none]
  constructor
  · intro h u v hadj
    by_contra hnot
    push Not at hnot
    have hu : u ∈ (Finset.univ \ S).sort (· ≤ ·) :=
      (Finset.mem_sort _).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot.1⟩)
    have hv : v ∈ (Finset.univ \ S).sort (· ≤ ·) :=
      (Finset.mem_sort _).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot.2⟩)
    have hmem : (u, v) ∈ ((Finset.univ \ S).sort (· ≤ ·)).flatMap
        (fun a => ((Finset.univ \ S).sort (· ≤ ·)).map fun b => (a, b)) :=
      List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩
    exact h (u, v) hmem (decide_eq_true (G.emptyGraph_adj_iff.mp hadj))
  · intro hvc p hp
    simp only [List.mem_flatMap, List.mem_map] at hp
    obtain ⟨u, hu, v, hv, rfl⟩ := hp
    rw [Finset.mem_sort, Finset.mem_sdiff] at hu hv
    simp only [decide_eq_true_eq]
    intro hadj
    exact (hvc (G.emptyGraph_adj_iff.mpr hadj)).elim hu.2 hv.2

/-- Bounded search tree for finding a vertex cover of `G.emptyGraph` extending `S` by at most
`budget` vertices. -/
def vcSearchTime (G : SignedGraph V) [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj] :
    ℕ → Finset V → TimeM ℕ (Option (Finset V))
  | 0, S => do
    TimeM.tick ((Fintype.card V + 1) ^ 2)
    pure (if (findUncoveredEdge G S).isNone then some S else none)
  | budget + 1, S => do
    TimeM.tick ((Fintype.card V + 1) ^ 2)
    match findUncoveredEdge G S with
    | none => pure (some S)
    | some (u, v) => do
      let res₁ ← vcSearchTime G budget (insert u S)
      match res₁ with
      | some cov => pure (some cov)
      | none => vcSearchTime G budget (insert v S)

private theorem vcSearchTime_time_le (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] :
    ∀ (budget : ℕ) (S : Finset V),
      (vcSearchTime G budget S).time ≤ (2 ^ (budget + 1) - 1) * (Fintype.card V + 1) ^ 2
  | 0, S => by
    simp only [vcSearchTime, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    norm_num
  | budget + 1, S => by
    simp only [vcSearchTime, TimeM.time_bind, TimeM.time_tick]
    set n := Fintype.card V
    have hpow_pos : 1 ≤ 2 ^ (budget + 1) := Nat.one_le_two_pow
    cases findUncoveredEdge G S with
    | none =>
      simp only [TimeM.time_pure, add_zero]
      have hge1 : 1 ≤ 2 ^ (budget + 2) - 1 := by
        have : 2 ≤ 2 ^ (budget + 2) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (budget + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      calc (n + 1) ^ 2 = 1 * (n + 1) ^ 2 := by ring
        _ ≤ (2 ^ (budget + 2) - 1) * (n + 1) ^ 2 := Nat.mul_le_mul_right _ hge1
    | some p =>
      rcases p with ⟨u, v⟩
      simp only [TimeM.time_bind]
      have h1 : (vcSearchTime G budget (insert u S)).time ≤
          (2 ^ (budget + 1) - 1) * (n + 1) ^ 2 := vcSearchTime_time_le G budget (insert u S)
      have h2 : (match (vcSearchTime G budget (insert u S)).ret with
          | some cov => pure (some cov)
          | none => vcSearchTime G budget (insert v S)).time ≤
          (2 ^ (budget + 1) - 1) * (n + 1) ^ 2 := by
        cases (vcSearchTime G budget (insert u S)).ret with
        | some cov => simp
        | none => exact vcSearchTime_time_le G budget (insert v S)
      have hpow : 1 + (2 ^ (budget + 1) - 1) + (2 ^ (budget + 1) - 1) = 2 ^ (budget + 2) - 1 := by
        have h2p : 2 ^ (budget + 2) = 2 * 2 ^ (budget + 1) := by rw [pow_succ']
        omega
      calc (n + 1) ^ 2 + ((vcSearchTime G budget (insert u S)).time +
              (match (vcSearchTime G budget (insert u S)).ret with
              | some cov => pure (some cov)
              | none => vcSearchTime G budget (insert v S)).time)
          ≤ (n + 1) ^ 2 + ((2 ^ (budget + 1) - 1) * (n + 1) ^ 2 +
              (2 ^ (budget + 1) - 1) * (n + 1) ^ 2) := by omega
        _ = (1 + (2 ^ (budget + 1) - 1) + (2 ^ (budget + 1) - 1)) * (n + 1) ^ 2 := by ring
        _ = (2 ^ (budget + 2) - 1) * (n + 1) ^ 2 := by rw [hpow]

private theorem vcSearchTime_sound (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] :
    ∀ (budget : ℕ) (S cov : Finset V),
      (vcSearchTime G budget S).ret = some cov →
      G.emptyGraph.IsVertexCover (cov : Set V) ∧ cov.card ≤ S.card + budget
  | 0, S, cov, h => by
    simp only [vcSearchTime, TimeM.ret_bind, TimeM.ret_pure] at h
    by_cases hnone : (findUncoveredEdge G S).isNone = true
    · simp only [hnone, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨(findUncoveredEdge_eq_none_iff G S).mp (Option.isNone_iff_eq_none.mp hnone), by omega⟩
    · simp [hnone] at h
  | budget + 1, S, cov, h => by
    simp only [vcSearchTime, TimeM.ret_bind] at h
    cases hfind : findUncoveredEdge G S with
    | none =>
      rw [hfind] at h
      simp only [TimeM.ret_pure, Option.some.injEq] at h
      subst h
      exact ⟨(findUncoveredEdge_eq_none_iff G S).mp hfind, by omega⟩
    | some p =>
      rcases p with ⟨u, v⟩
      rw [hfind] at h
      simp only [TimeM.ret_bind] at h
      obtain ⟨_, huS, hvS⟩ := findUncoveredEdge_eq_some G hfind
      cases hres : (vcSearchTime G budget (insert u S)).ret with
      | some c1 =>
        rw [hres] at h
        simp only [TimeM.ret_pure, Option.some.injEq] at h
        subst h
        obtain ⟨hvc, hcard⟩ := vcSearchTime_sound G budget (insert u S) c1 hres
        rw [Finset.card_insert_of_notMem huS] at hcard
        exact ⟨hvc, by omega⟩
      | none =>
        rw [hres] at h
        obtain ⟨hvc, hcard⟩ := vcSearchTime_sound G budget (insert v S) cov h
        rw [Finset.card_insert_of_notMem hvS] at hcard
        exact ⟨hvc, by omega⟩

private theorem vcSearchTime_complete (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] :
    ∀ (budget : ℕ) (S T : Finset V),
      G.emptyGraph.IsVertexCover (T : Set V) → S ⊆ T → T.card ≤ S.card + budget →
      (vcSearchTime G budget S).ret ≠ none
  | 0, S, T, hT, hST, hcard => by
    have hST_eq : S = T := Finset.eq_of_subset_of_card_le hST (by omega)
    subst hST_eq
    simp only [vcSearchTime, TimeM.ret_bind, TimeM.ret_pure]
    have hnone : (findUncoveredEdge G S).isNone = true :=
      Option.isNone_iff_eq_none.mpr ((findUncoveredEdge_eq_none_iff G S).mpr hT)
    simp [hnone]
  | budget + 1, S, T, hT, hST, hcard => by
    simp only [vcSearchTime, TimeM.ret_bind]
    cases hfind : findUncoveredEdge G S with
    | none => simp [TimeM.ret_pure]
    | some p =>
      rcases p with ⟨u, v⟩
      simp only [TimeM.ret_bind]
      obtain ⟨hadj, huS, hvS⟩ := findUncoveredEdge_eq_some G hfind
      cases hres : (vcSearchTime G budget (insert u S)).ret with
      | some c1 => simp [TimeM.ret_pure]
      | none =>
        rcases hT hadj with huT | hvT
        · exfalso
          have hsub : insert u S ⊆ T := Finset.insert_subset huT hST
          have hcard' : T.card ≤ (insert u S).card + budget := by
            rw [Finset.card_insert_of_notMem huS]; omega
          exact vcSearchTime_complete G budget (insert u S) T hT hsub hcard' hres
        · have hsub : insert v S ⊆ T := Finset.insert_subset hvT hST
          have hcard' : T.card ≤ (insert v S).card + budget := by
            rw [Finset.card_insert_of_notMem hvS]; omega
          exact vcSearchTime_complete G budget (insert v S) T hT hsub hcard'

/-- Iterative-deepening driver calling `vcSearchTime G d ∅` for `d = 0, 1, ...` until a minimum
vertex cover of `G.emptyGraph` is found. -/
def vcDeepenAux (G : SignedGraph V) [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj] :
    ℕ → ℕ → TimeM ℕ (Finset V)
  | _, 0 => pure Finset.univ
  | d, rem + 1 => do
    let res ← vcSearchTime G d ∅
    match res with
    | some cov => pure cov
    | none => vcDeepenAux G (d + 1) rem

/-- **Exact FPT Minimum Vertex Cover** on `G.emptyGraph` (`arXiv:2503.00281`, Step 1 of
`Algorithm CC`): finds a minimum vertex cover `V_b` of size `k = G.emptyGraph.vertexCoverNum.toNat`
in at most `4 * 2 ^ k * (n + 1) ^ 2` steps. -/
def minVertexCoverTime (G : SignedGraph V) [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj] :
    TimeM ℕ (Finset V) :=
  vcDeepenAux G 0 (Fintype.card V + 1)

private theorem vcDeepenAux_spec (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] :
    ∀ (rem d : ℕ),
      d ≤ G.emptyGraph.vertexCoverNum.toNat →
      G.emptyGraph.vertexCoverNum.toNat < d + rem →
      let out := vcDeepenAux G d rem
      G.emptyGraph.IsVertexCover (out.ret : Set V) ∧
      out.ret.card = G.emptyGraph.vertexCoverNum.toNat ∧
      out.time ≤ 2 ^ (G.emptyGraph.vertexCoverNum.toNat + 2) * (Fintype.card V + 1) ^ 2 -
        2 ^ (d + 1) * (Fintype.card V + 1) ^ 2
  | 0, d, hle, hlt => by exfalso; omega
  | rem + 1, d, hle, hlt => by
    set k := G.emptyGraph.vertexCoverNum.toNat
    set n := Fintype.card V
    have hne_top : G.emptyGraph.vertexCoverNum ≠ ⊤ := SimpleGraph.vertexCoverNum_ne_top_of_finite
    have hk_eq : (k : ENat) = G.emptyGraph.vertexCoverNum := ENat.natCast_toNat hne_top
    have hsearch_t := vcSearchTime_time_le G d ∅
    dsimp only [vcDeepenAux]
    simp only [TimeM.ret_bind, TimeM.time_bind]
    by_cases hdk : d = k
    · subst hdk
      obtain ⟨T, hT_vc, hT_card⟩ := exists_min_vertexCover_finset G
      have hne : (vcSearchTime G k ∅).ret ≠ none :=
        vcSearchTime_complete G k ∅ T hT_vc (Finset.empty_subset T) (by simp [hT_card, k])
      cases hres : (vcSearchTime G k ∅).ret with
      | none => exact absurd hres hne
      | some cov =>
        dsimp only []
        simp only [TimeM.ret_pure, TimeM.time_pure, add_zero]
        obtain ⟨hvc, hcard⟩ := vcSearchTime_sound G k ∅ cov hres
        have hcard_ge : k ≤ cov.card := by
          have h1 : G.emptyGraph.vertexCoverNum ≤ (cov : Set V).encard := hvc.vertexCoverNum_le
          rw [← hk_eq, Set.encard_coe_eq_coe_finsetCard] at h1
          exact Nat.cast_le.mp h1
        have hpow_diff : (2 ^ (k + 1) - 1) * (n + 1) ^ 2 ≤
            2 ^ (k + 2) * (n + 1) ^ 2 - 2 ^ (k + 1) * (n + 1) ^ 2 := by
          have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ', two_mul]
          have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
          rw [h2, Nat.add_mul, Nat.add_sub_cancel]
          exact Nat.mul_le_mul_right _ (by omega)
        exact ⟨hvc, by simp at hcard; omega, hsearch_t.trans hpow_diff⟩
    · have hd_lt : d < k := lt_of_le_of_ne hle hdk
      have hnone : (vcSearchTime G d ∅).ret = none := by
        cases hres : (vcSearchTime G d ∅).ret with
        | none => rfl
        | some cov =>
          exfalso
          obtain ⟨hvc, hcard⟩ := vcSearchTime_sound G d ∅ cov hres
          have h1 : G.emptyGraph.vertexCoverNum ≤ (cov : Set V).encard := hvc.vertexCoverNum_le
          rw [← hk_eq, Set.encard_coe_eq_coe_finsetCard] at h1
          have hge : k ≤ cov.card := Nat.cast_le.mp h1
          simp only [Finset.card_empty, zero_add] at hcard
          omega
      rw [hnone]
      dsimp only []
      obtain ⟨hvc, hcard, htime⟩ := vcDeepenAux_spec G rem (d + 1) (by omega) (by omega)
      refine ⟨hvc, hcard, ?_⟩
      have hpow_le : 2 ^ (d + 2) ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow_split : 2 ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) := by rw [pow_succ', two_mul]
      have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
      have hstep : (2 ^ (d + 1) - 1) * (n + 1) ^ 2 +
          (2 ^ (k + 2) * (n + 1) ^ 2 - 2 ^ (d + 2) * (n + 1) ^ 2) ≤
          2 ^ (k + 2) * (n + 1) ^ 2 - 2 ^ (d + 1) * (n + 1) ^ 2 := by
        have hle1 : (2 ^ (d + 1) - 1) * (n + 1) ^ 2 ≤ 2 ^ (d + 1) * (n + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (by omega)
        have hle2 : 2 ^ (d + 2) * (n + 1) ^ 2 ≤ 2 ^ (k + 2) * (n + 1) ^ 2 :=
          Nat.mul_le_mul_right _ hpow_le
        rw [hpow_split, Nat.add_mul] at hle2 ⊢
        omega
      change (vcSearchTime G d ∅).time + (vcDeepenAux G (d + 1) rem).time ≤
        2 ^ (k + 2) * (n + 1) ^ 2 - 2 ^ (d + 1) * (n + 1) ^ 2
      have htime' : (vcDeepenAux G (d + 1) rem).time ≤
          2 ^ (k + 2) * (n + 1) ^ 2 - 2 ^ (d + 2) * (n + 1) ^ 2 := htime
      have hsearch_t' : (vcSearchTime G d ∅).time ≤ (2 ^ (d + 1) - 1) * (n + 1) ^ 2 := hsearch_t
      omega

theorem minVertexCoverTime_isVertexCover (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] :
    G.emptyGraph.IsVertexCover ((minVertexCoverTime G).ret : Set V) := by
  have hk_le : G.emptyGraph.vertexCoverNum.toNat ≤ Fintype.card V := by
    obtain ⟨T, _, hT⟩ := exists_min_vertexCover_finset G
    rw [← hT]; exact (Finset.card_le_univ T).trans_eq Finset.card_univ
  exact (vcDeepenAux_spec G (Fintype.card V + 1) 0 (Nat.zero_le _) (by omega)).1

theorem minVertexCoverTime_card (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] :
    (minVertexCoverTime G).ret.card = G.emptyGraph.vertexCoverNum.toNat := by
  have hk_le : G.emptyGraph.vertexCoverNum.toNat ≤ Fintype.card V := by
    obtain ⟨T, _, hT⟩ := exists_min_vertexCover_finset G
    rw [← hT]; exact (Finset.card_le_univ T).trans_eq Finset.card_univ
  exact (vcDeepenAux_spec G (Fintype.card V + 1) 0 (Nat.zero_le _) (by omega)).2.1

theorem minVertexCoverTime_time_le (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] :
    (minVertexCoverTime G).time ≤
      4 * 2 ^ G.emptyGraph.vertexCoverNum.toNat * (Fintype.card V + 1) ^ 2 := by
  have hk_le : G.emptyGraph.vertexCoverNum.toNat ≤ Fintype.card V := by
    obtain ⟨T, _, hT⟩ := exists_min_vertexCover_finset G
    rw [← hT]; exact (Finset.card_le_univ T).trans_eq Finset.card_univ
  have h := (vcDeepenAux_spec G (Fintype.card V + 1) 0 (Nat.zero_le _) (by omega)).2.2
  have hpow : 2 ^ (G.emptyGraph.vertexCoverNum.toNat + 2) =
      4 * 2 ^ G.emptyGraph.vertexCoverNum.toNat := by
    rw [pow_add]; ring
  rw [hpow] at h
  exact h.trans (Nat.sub_le _ _)

end MinVertexCover

/-! ### Part 2: Set Partition Enumeration -/

section SetPartitions

/-- Insert element `x` into every existing block of `P`, or as a new singleton block `{x}`. -/
def insertIntoPartition {V : Type*} [DecidableEq V] (x : V) :
    List (Finset V) → List (List (Finset V))
  | [] => [[{x}]]
  | B :: Bs =>
    (insert x B :: Bs) :: (insertIntoPartition x Bs).map (B :: ·)

/-- Computably enumerate all set partitions of the elements of a list `l`. -/
def allPartitionsList {V : Type*} [DecidableEq V] : List V → List (List (Finset V))
  | [] => [[]]
  | x :: xs => (allPartitionsList xs).flatMap (insertIntoPartition x)

/-- Computably enumerate all set partitions of `Vb : Finset V`. -/
def allPartitions {V : Type*} [LinearOrder V] (Vb : Finset V) : List (List (Finset V)) :=
  allPartitionsList (Vb.sort (· ≤ ·))

private theorem length_insertIntoPartition {V : Type*} [DecidableEq V] (x : V) :
    ∀ P : List (Finset V), (insertIntoPartition x P).length = P.length + 1
  | [] => rfl
  | _ :: Bs => by simp [insertIntoPartition, length_insertIntoPartition x Bs]

private theorem mem_foldr_union_iff {α : Type*} [DecidableEq α] (x : α) :
    ∀ L : List (Finset α), x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ L, x ∈ B
  | [] => by simp
  | A :: As => by
    simp only [List.foldr_cons, Finset.mem_union, mem_foldr_union_iff x As, List.mem_cons]
    constructor
    · rintro (hA | ⟨B, hB, hxB⟩)
      · exact ⟨A, Or.inl rfl, hA⟩
      · exact ⟨B, Or.inr hB, hxB⟩
    · rintro ⟨B, rfl | hB, hxB⟩
      · exact Or.inl hxB
      · exact Or.inr ⟨B, hB, hxB⟩

private theorem disjoint_foldr_union_right {α : Type*} [DecidableEq α] (A : Finset α)
    (L : List (Finset α)) : Disjoint A (L.foldr (· ∪ ·) ∅) ↔ ∀ B ∈ L, Disjoint A B := by
  constructor
  · intro h B hB
    rw [Finset.disjoint_left] at h ⊢
    exact fun x hxA hxB => h hxA ((mem_foldr_union_iff x L).mpr ⟨B, hB, hxB⟩)
  · intro h
    rw [Finset.disjoint_left]
    intro x hxA hxL
    obtain ⟨B, hB, hxB⟩ := (mem_foldr_union_iff x L).mp hxL
    exact Finset.disjoint_left.mp (h B hB) hxA hxB

private theorem pairwise_sym_mem {α : Type*} {r : α → α → Prop} (hsym : ∀ {x y}, r x y → r y x) :
    ∀ {L : List α}, L.Pairwise r → ∀ {a b : α}, a ∈ L → b ∈ L → a ≠ b → r a b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: xs, hpw, a, b, ha, hb, hne => by
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact hx b hb'
    · exact hsym (hx a ha')
    · exact pairwise_sym_mem hsym hxs ha' hb' hne

private theorem mem_of_mem_insertIntoPartition {V : Type*} [DecidableEq V] (x : V) :
    ∀ {R S : List (Finset V)}, S ∈ insertIntoPartition x R →
      ∀ {B : Finset V}, B ∈ S → ∀ {v : V}, v ∈ B → v = x ∨ ∃ D ∈ R, v ∈ D
  | [], S, hS, B, hB, v, hv => by
    simp only [insertIntoPartition, List.mem_singleton] at hS; subst hS
    simp only [List.mem_singleton] at hB; subst hB
    exact Or.inl (Finset.mem_singleton.mp hv)
  | D :: Ds, S, hS, B, hB, v, hv => by
    simp only [insertIntoPartition, List.mem_cons, List.mem_map] at hS
    rcases hS with rfl | ⟨T, hT, rfl⟩
    · rcases List.mem_cons.mp hB with rfl | hBDs
      · rcases Finset.mem_insert.mp hv with rfl | hvD
        · exact Or.inl rfl
        · exact Or.inr ⟨D, List.mem_cons_self, hvD⟩
      · exact Or.inr ⟨B, List.mem_cons_of_mem D hBDs, hv⟩
    · rcases List.mem_cons.mp hB with rfl | hBT
      · exact Or.inr ⟨B, List.mem_cons_self, hv⟩
      · rcases mem_of_mem_insertIntoPartition x hT hBT hv with rfl | ⟨E, hE, hvE⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨E, List.mem_cons_of_mem D hE, hvE⟩

private theorem allPartitionsList_valid {V : Type*} [DecidableEq V] :
    ∀ (l : List V), l.Nodup →
      ∀ P ∈ allPartitionsList l,
        (∀ B ∈ P, B.Nonempty) ∧
        P.Pairwise Disjoint ∧
        P.foldr (· ∪ ·) ∅ = l.toFinset ∧
        P.length ≤ l.length
  | [], _, P, hP => by
    simp only [allPartitionsList, List.mem_singleton] at hP
    subst hP
    simp
  | x :: xs, hnd, P, hP => by
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    simp only [allPartitionsList, List.mem_flatMap] at hP
    obtain ⟨Q, hQ, hPQ⟩ := hP
    obtain ⟨hQ_ne, hQ_disj, hQ_union, hQ_len⟩ := allPartitionsList_valid xs hnd_xs Q hQ
    have hx_notin : ∀ B ∈ Q, x ∉ B := fun B hB hxB => by
      have : x ∈ Q.foldr (· ∪ ·) ∅ := (mem_foldr_union_iff x Q).mpr ⟨B, hB, hxB⟩
      rw [hQ_union, List.mem_toFinset] at this
      exact hx_not this
    have hstep : ∀ (R : List (Finset V)),
        (∀ B ∈ R, B.Nonempty) → R.Pairwise Disjoint → (∀ B ∈ R, x ∉ B) →
        ∀ S ∈ insertIntoPartition x R,
          (∀ B ∈ S, B.Nonempty) ∧
          S.Pairwise Disjoint ∧
          S.foldr (· ∪ ·) ∅ = insert x (R.foldr (· ∪ ·) ∅) ∧
          S.length ≤ R.length + 1 := by
      intro R
      induction R with
      | nil =>
        intro _ _ _ S hS
        simp only [insertIntoPartition, List.mem_singleton] at hS
        subst hS
        simp
      | cons C Cs ih =>
        intro hne hdisj hnot S hS
        obtain ⟨hC_disj, hCs_disj⟩ := List.pairwise_cons.mp hdisj
        simp only [insertIntoPartition, List.mem_cons, List.mem_map] at hS
        rcases hS with rfl | ⟨T, hT, rfl⟩
        · refine ⟨?_, ?_, ?_, by simp⟩
          · intro B hB
            rcases List.mem_cons.mp hB with rfl | hBCs
            · exact ⟨x, Finset.mem_insert_self x C⟩
            · exact hne B (List.mem_cons_of_mem C hBCs)
          · refine List.pairwise_cons.mpr ⟨fun B hB => ?_, hCs_disj⟩
            exact Finset.disjoint_insert_left.mpr ⟨hnot B (List.mem_cons_of_mem C hB), hC_disj B hB⟩
          · simp only [List.foldr_cons, Finset.insert_union]
        · obtain ⟨hT_ne, hT_disj, hT_union, hT_len⟩ :=
            ih (fun B hB => hne B (List.mem_cons_of_mem C hB)) hCs_disj
              (fun B hB => hnot B (List.mem_cons_of_mem C hB)) T hT
          refine ⟨?_, ?_, ?_, by simp; omega⟩
          · intro B hB
            rcases List.mem_cons.mp hB with rfl | hBT
            · exact hne B List.mem_cons_self
            · exact hT_ne B hBT
          · refine List.pairwise_cons.mpr ⟨fun B hB => ?_, hT_disj⟩
            rw [Finset.disjoint_left]
            intro y hyC hyB
            have hyT : y ∈ T.foldr (· ∪ ·) ∅ := (mem_foldr_union_iff y T).mpr ⟨B, hB, hyB⟩
            rw [hT_union, Finset.mem_insert] at hyT
            rcases hyT with rfl | hyCs
            · exact hnot C List.mem_cons_self hyC
            · obtain ⟨D, hD, hyD⟩ := (mem_foldr_union_iff y Cs).mp hyCs
              exact Finset.disjoint_left.mp (hC_disj D hD) hyC hyD
          · simp only [List.foldr_cons, hT_union, Finset.union_insert]
    obtain ⟨h1, h2, h3, h4⟩ := hstep Q hQ_ne hQ_disj hx_notin P hPQ
    refine ⟨h1, h2, ?_, by simp; omega⟩
    rw [h3, hQ_union, List.toFinset_cons]

theorem allPartitions_valid {V : Type*} [LinearOrder V] (Vb : Finset V) {P : List (Finset V)}
    (hP : P ∈ allPartitions Vb) :
    (∀ B ∈ P, B.Nonempty) ∧
    P.Pairwise Disjoint ∧
    P.foldr (· ∪ ·) ∅ = Vb ∧
    P.length ≤ Vb.card := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    allPartitionsList_valid (Vb.sort (· ≤ ·)) (Vb.sort_nodup (· ≤ ·)) P hP
  have hto : (Vb.sort (· ≤ ·)).toFinset = Vb := by ext x; simp
  rw [hto] at h3
  rw [Finset.length_sort] at h4
  exact ⟨h1, h2, h3, h4⟩

private theorem length_allPartitionsList_le {V : Type*} [DecidableEq V] :
    ∀ (l : List V), l.Nodup → (allPartitionsList l).length ≤ 2 ^ (l.length ^ 2)
  | [], _ => by simp [allPartitionsList]
  | x :: xs, hnd => by
    obtain ⟨_, hnd_xs⟩ := List.nodup_cons.mp hnd
    have ih := length_allPartitionsList_le xs hnd_xs
    simp only [allPartitionsList, List.length_flatMap, List.length_cons]
    have hsum : (List.map (fun a => (insertIntoPartition x a).length)
        (allPartitionsList xs)).sum ≤ (allPartitionsList xs).length * (xs.length + 1) := by
      have hbound : ∀ L : List (List (Finset V)),
          (∀ Q ∈ L, (insertIntoPartition x Q).length ≤ xs.length + 1) →
          (L.map (fun a => (insertIntoPartition x a).length)).sum ≤ L.length * (xs.length + 1) := by
        intro L
        induction L with
        | nil => simp
        | cons Q Qs ihL =>
          intro hQ
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hQ Q List.mem_cons_self
          have h2 := ihL fun R hR => hQ R (List.mem_cons_of_mem Q hR)
          rw [Nat.succ_mul]
          omega
      exact hbound _ fun Q hQ => by
        rw [length_insertIntoPartition]
        have := (allPartitionsList_valid xs hnd_xs Q hQ).2.2.2
        omega
    have hpow_lin : xs.length + 1 ≤ 2 ^ xs.length := by
      clear ih hsum hnd hnd_xs
      induction xs.length with
      | zero => norm_num
      | succ m ihm => rw [pow_succ']; omega
    have hexp : xs.length ^ 2 + xs.length ≤ (xs.length + 1) ^ 2 := by nlinarith
    calc (List.map (fun a => (insertIntoPartition x a).length) (allPartitionsList xs)).sum
        ≤ (allPartitionsList xs).length * (xs.length + 1) := hsum
      _ ≤ 2 ^ (xs.length ^ 2) * 2 ^ xs.length := Nat.mul_le_mul ih hpow_lin
      _ = 2 ^ (xs.length ^ 2 + xs.length) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ ((xs.length + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp

theorem length_allPartitions_le {V : Type*} [LinearOrder V] (Vb : Finset V) :
    (allPartitions Vb).length ≤ 2 ^ (Vb.card ^ 2) := by
  have h := length_allPartitionsList_le (Vb.sort (· ≤ ·)) (Vb.sort_nodup (· ≤ ·))
  rwa [Finset.length_sort] at h

/-- A partition `P : List (Finset V)` matches clustering `𝒪` on `Vb` if every block of `P` is a
nonempty subset of a cluster of `𝒪`, and distinct blocks of `P` lie in distinct clusters of `𝒪`. -/
def PartitionMatchesClustering {V : Type*} [Fintype V] [DecidableEq V]
    (P : List (Finset V)) (𝒪 : Clustering V) : Prop :=
  (∀ B ∈ P, ∀ u ∈ B, ∀ v ∈ B, 𝒪.part u = 𝒪.part v) ∧
  P.Pairwise (fun B₁ B₂ => ∀ u ∈ B₁, ∀ v ∈ B₂, 𝒪.part u ≠ 𝒪.part v)

theorem PartitionMatchesClustering.part_eq {V : Type*} [Fintype V] [DecidableEq V]
    {P : List (Finset V)} {𝒪 : Clustering V} (h : PartitionMatchesClustering P 𝒪)
    {B : Finset V} (hB : B ∈ P) {u v : V} (hu : u ∈ B) (hv : v ∈ B) :
    𝒪.part u = 𝒪.part v :=
  h.1 B hB u hu v hv

private theorem exists_mem_allPartitionsList_matching {V : Type*} [Fintype V] [DecidableEq V]
    (𝒪 : Clustering V) :
    ∀ (l : List V), l.Nodup →
      ∃ P ∈ allPartitionsList l, PartitionMatchesClustering P 𝒪
  | [], _ => ⟨[], List.mem_singleton_self _, ⟨fun _ h => by simp at h, List.Pairwise.nil⟩⟩
  | x :: xs, hnd => by
    obtain ⟨_, hnd_xs⟩ := List.nodup_cons.mp hnd
    obtain ⟨Q, hQ_mem, hQ_same, hQ_sep⟩ := exists_mem_allPartitionsList_matching 𝒪 xs hnd_xs
    have hins : ∀ R : List (Finset V),
        (∀ B ∈ R, ∀ u ∈ B, ∀ v ∈ B, 𝒪.part u = 𝒪.part v) →
        R.Pairwise (fun B₁ B₂ => ∀ u ∈ B₁, ∀ v ∈ B₂, 𝒪.part u ≠ 𝒪.part v) →
        ∃ S ∈ insertIntoPartition x R, PartitionMatchesClustering S 𝒪 := by
      intro R
      induction R with
      | nil =>
        intro _ _
        refine ⟨[{x}], List.mem_singleton_self _, ?_, by simp⟩
        intro B hB u hu v hv
        simp only [List.mem_singleton] at hB; subst hB
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
      | cons C Cs ih =>
        intro hsame hsep
        obtain ⟨hC_sep, hCs_sep⟩ := List.pairwise_cons.mp hsep
        by_cases hxC : ∃ y ∈ C, 𝒪.part y = 𝒪.part x
        · obtain ⟨y, hyC, hyx⟩ := hxC
          refine ⟨insert x C :: Cs, List.mem_cons_self, ?_, ?_⟩
          · intro B hB u hu v hv
            rcases List.mem_cons.mp hB with rfl | hBCs
            · have hpart : ∀ z ∈ insert x C, 𝒪.part z = 𝒪.part x := fun z hz => by
                rcases Finset.mem_insert.mp hz with rfl | hzC
                · rfl
                · exact (hsame C List.mem_cons_self z hzC y hyC).trans hyx
              exact (hpart u hu).trans (hpart v hv).symm
            · exact hsame B (List.mem_cons_of_mem C hBCs) u hu v hv
          · refine List.pairwise_cons.mpr ⟨fun B hB u hu v hv => ?_, hCs_sep⟩
            rcases Finset.mem_insert.mp hu with rfl | huC
            · rw [← hyx]; exact hC_sep B hB y hyC v hv
            · exact hC_sep B hB u huC v hv
        · push Not at hxC
          obtain ⟨T, hT_mem, hT_same, hT_sep⟩ :=
            ih (fun B hB => hsame B (List.mem_cons_of_mem C hB)) hCs_sep
          refine ⟨C :: T, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨T, hT_mem, rfl⟩), ?_, ?_⟩
          · intro B hB
            rcases List.mem_cons.mp hB with rfl | hBT
            · exact hsame B List.mem_cons_self
            · exact hT_same B hBT
          · refine List.pairwise_cons.mpr ⟨fun B hB u hu v hv => ?_, hT_sep⟩
            rcases mem_of_mem_insertIntoPartition x hT_mem hB hv with rfl | ⟨D, hD, hvD⟩
            · exact hxC u hu
            · exact hC_sep D hD u hu v hvD
    obtain ⟨S, hS_mem, hS_match⟩ := hins Q hQ_same hQ_sep
    exact ⟨S, List.mem_flatMap.mpr ⟨Q, hQ_mem, hS_mem⟩, hS_match⟩

theorem exists_mem_allPartitions_matching {V : Type*} [Fintype V] [LinearOrder V]
    (Vb : Finset V) (𝒪 : Clustering V) :
    ∃ P ∈ allPartitions Vb, PartitionMatchesClustering P 𝒪 :=
  exists_mem_allPartitionsList_matching 𝒪 (Vb.sort (· ≤ ·)) (Vb.sort_nodup (· ≤ ·))

end SetPartitions

/-! ### Part 3: 2-Approximation Multiway Cut via Edmonds–Karp Max-Flow -/

section IsolatingCutMultiway

/-- Auxiliary flow network on `Fin (n + 2)` with super-source `n`, super-sink `n + 1`, infinite
capacity `M = n * n + 1` from `n` to `Bi` and from `others` to `n + 1`, and unit bidirectional
capacity on positive edges of `G`. -/
def isolatingNetwork {n : ℕ} (G : SignedGraph (Fin n)) [DecidableRel G.pos.Adj]
    (Bi others : Finset (Fin n)) : Network (Fin (n + 2)) where
  cap := fun u v =>
    let M := n * n + 1
    if hu : u.val < n then
      if hv : v.val < n then
        if G.pos.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ then 1 else 0
      else if v.val = n + 1 ∧ ⟨u.val, hu⟩ ∈ others then M else 0
    else if u.val = n then
      if hv : v.val < n then
        if ⟨v.val, hv⟩ ∈ Bi then M else 0
      else 0
    else 0
  s := ⟨n, by omega⟩
  t := ⟨n + 1, by omega⟩

/-- Compute a minimum positive-edge cut `S ⊆ Fin n` separating `Bi` from `others` using
`Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense`. -/
def isolatingCutTime {n : ℕ} (G : SignedGraph (Fin n)) [DecidableRel G.pos.Adj]
    (Bi others : Finset (Fin n)) : TimeM ℕ (Finset (Fin n)) := do
  let N := isolatingNetwork G Bi others
  let out := edmondsKarpDense N
  TimeM.tick ((out.augmentations + 1) * (n + 2) ^ 2)
  pure (Finset.univ.filter fun v : Fin n => (⟨v.val, by omega⟩ : Fin (n + 2)) ∈ out.cut)

theorem isolatingCutTime_time_le {n : ℕ} (G : SignedGraph (Fin n)) [DecidableRel G.pos.Adj]
    (Bi others : Finset (Fin n)) :
    (isolatingCutTime G Bi others).time ≤ 2 * (n + 2) ^ 5 := by
  simp only [isolatingCutTime, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  set N := isolatingNetwork G Bi others
  have hst : N.s ≠ N.t := by
    intro h; have := congrArg Fin.val h; dsimp [N, isolatingNetwork] at this; omega
  have haug := (edmondsKarpDense_correct hst).2.2.2.2.1
  have hsym : N.symArcs.card ≤ (n + 2) * (n + 2) := by
    simpa [Fintype.card_fin] using N.card_symArcs_le_card_sq
  have hle : (edmondsKarpDense N).augmentations ≤ (n + 2) ^ 3 := by
    calc (edmondsKarpDense N).augmentations
        ≤ N.symArcs.card * ((n + 2) / 2) := haug
      _ ≤ ((n + 2) * (n + 2)) * (n + 2) := Nat.mul_le_mul hsym (Nat.div_le_self _ _)
      _ = (n + 2) ^ 3 := by ring
  have h1 : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  calc ((edmondsKarpDense N).augmentations + 1) * (n + 2) ^ 2
      ≤ (2 * (n + 2) ^ 3) * (n + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (n + 2) ^ 5 := by ring

/-- Exact cut capacity of a valid isolating cut `S` on `isolatingNetwork G Bi others` whenever
`Bi ⊆ A` and `Disjoint others A`. -/
private theorem isolatingNetwork_cutCapacity_eq {n : ℕ} (G : SignedGraph (Fin n))
    [DecidableRel G.pos.Adj] {Bi others : Finset (Fin n)}
    {S : Finset (Fin (n + 2))} (hS_cut : (isolatingNetwork G Bi others).IsCut S)
    (hBi : ∀ v ∈ Bi, (⟨v.val, by omega⟩ : Fin (n + 2)) ∈ S)
    (hoth : ∀ v ∈ others, (⟨v.val, by omega⟩ : Fin (n + 2)) ∉ S) :
    let A : Finset (Fin n) := Finset.univ.filter fun v => (⟨v.val, by omega⟩ : Fin (n + 2)) ∈ S
    (isolatingNetwork G Bi others).cutCapacity S =
      (G.posEdgesBetween A (Finset.univ \ A)).card := by
  intro A
  set N := isolatingNetwork G Bi others
  have hsS : (⟨n, by omega⟩ : Fin (n + 2)) ∈ S := hS_cut.1
  have htS : (⟨n + 1, by omega⟩ : Fin (n + 2)) ∉ S := hS_cut.2
  rw [Network.cutCapacity, G.card_posEdgesBetween_eq_sum_left]
  -- Drop `s` from outer sum (zero outgoing capacity across `S`) and `t` from inner sums.
  have hsrc_zero : ∑ w ∈ Finset.univ \ S, N.cap ⟨n, by omega⟩ w = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    have hwS : w ∉ S := (Finset.mem_sdiff.mp hw).2
    have hnn : ¬ n < n := Nat.lt_irrefl n
    dsimp only [N, isolatingNetwork]
    simp only [hnn, ↓reduceDIte, ↓reduceIte]
    split_ifs with h1 h2
    · exact absurd (hBi ⟨w.val, h1⟩ h2) hwS
    · rfl
    · rfl
  rw [← Finset.add_sum_erase S (fun u => ∑ w ∈ Finset.univ \ S, N.cap u w) hsS,
    hsrc_zero, zero_add]
  refine (Finset.sum_bij (fun (x : Fin n) _ => (⟨x.val, by omega⟩ : Fin (n + 2))) ?_ ?_ ?_ ?_).symm
  · intro x hx
    exact Finset.mem_erase.mpr
      ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, (Finset.mem_filter.mp hx).2⟩
  · intro x₁ _ x₂ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro u hu
    obtain ⟨hne, huS⟩ := Finset.mem_erase.mp hu
    have hult : u.val < n := by
      have hne_s : u.val ≠ n := fun h => hne (Fin.ext h)
      have hne_t : u.val ≠ n + 1 := fun h => htS ((Fin.ext h : u = ⟨n + 1, by omega⟩) ▸ huS)
      have := u.isLt; omega
    exact ⟨⟨u.val, hult⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩, Fin.ext rfl⟩
  · intro x hx
    have hxS : (⟨x.val, by omega⟩ : Fin (n + 2)) ∈ S := (Finset.mem_filter.mp hx).2
    have hx_nOth : x ∉ others := fun h => hoth x h hxS
    have hsnk_zero : N.cap ⟨x.val, by omega⟩ ⟨n + 1, by omega⟩ = 0 := by
      dsimp only [N, isolatingNetwork]
      have hxlt : x.val < n := x.isLt
      simp [hxlt, hx_nOth]
    rw [← Finset.add_sum_erase (Finset.univ \ S) (fun w => N.cap ⟨x.val, by omega⟩ w)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htS⟩), hsnk_zero, zero_add]
    have hcard_sum : (G.posNeighbors x ∩ (Finset.univ \ A)).card =
        ∑ y ∈ Finset.univ \ A, if G.pos.Adj x y then 1 else 0 := by
      rw [← Finset.card_filter]
      congr 1; ext y
      simp [Finset.mem_inter, SignedGraph.mem_posNeighbors, Finset.mem_filter, Finset.mem_sdiff,
        and_comm]
    rw [hcard_sum]
    refine Finset.sum_bij (fun (y : Fin n) _ => (⟨y.val, by omega⟩ : Fin (n + 2))) ?_ ?_ ?_ ?_
    · intro y hy
      have hyS : (⟨y.val, by omega⟩ : Fin (n + 2)) ∉ S := fun h =>
        (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
      exact Finset.mem_erase.mpr
        ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyS⟩⟩
    · intro y₁ _ y₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro w hw
      obtain ⟨hne, hw_sdiff⟩ := Finset.mem_erase.mp hw
      have hwS : w ∉ S := (Finset.mem_sdiff.mp hw_sdiff).2
      have hwlt : w.val < n := by
        have hne_t : w.val ≠ n + 1 := fun h => hne (Fin.ext h)
        have hne_s : w.val ≠ n := fun h => hwS ((Fin.ext h : w = ⟨n, by omega⟩) ▸ hsS)
        have := w.isLt; omega
      refine ⟨⟨w.val, hwlt⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hA =>
        hwS (by simpa using (Finset.mem_filter.mp hA).2)⟩, Fin.ext rfl⟩
    · intro y _
      dsimp only [N, isolatingNetwork]
      simp [x.isLt, y.isLt]

/-- Correctness and minimality of `isolatingCutTime G Bi others` for disjoint `Bi`, `others`. -/
theorem isolatingCutTime_spec {n : ℕ} (G : SignedGraph (Fin n)) [DecidableRel G.pos.Adj]
    {Bi others : Finset (Fin n)} (hdisj : Disjoint Bi others) :
    let S := (isolatingCutTime G Bi others).ret
    Bi ⊆ S ∧
    Disjoint others S ∧
    ∀ C : Finset (Fin n), Bi ⊆ C → Disjoint others C →
      (G.posEdgesBetween S (Finset.univ \ S)).card ≤
        (G.posEdgesBetween C (Finset.univ \ C)).card := by
  intro S
  set N := isolatingNetwork G Bi others
  have hst : N.s ≠ N.t := by
    intro h; have := congrArg Fin.val h; dsimp [N, isolatingNetwork] at this; omega
  have hmin : N.IsMinCut (edmondsKarpDense N).cut := (edmondsKarpDense_correct hst).2.1
  set cut := (edmondsKarpDense N).cut
  -- Construct feasible cut `T_C` for any `C` separating `Bi` from `others`.
  have hT_spec : ∀ C : Finset (Fin n), Bi ⊆ C → Disjoint others C →
      let T : Finset (Fin (n + 2)) :=
        insert ⟨n, by omega⟩ (Finset.univ.filter fun u => ∃ v ∈ C, u.val = v.val)
      N.IsCut T ∧ N.cutCapacity T = (G.posEdgesBetween C (Finset.univ \ C)).card := by
    intro C hBiC hothC T
    have hT_cut : N.IsCut T := by
      refine ⟨Finset.mem_insert_self _ _, fun ht => ?_⟩
      rcases Finset.mem_insert.mp ht with h1 | h2
      · have := congrArg Fin.val h1; dsimp [N, isolatingNetwork] at this; omega
      · obtain ⟨v, _, hv⟩ := (Finset.mem_filter.mp h2).2
        dsimp [N, isolatingNetwork] at hv; omega
    have hT_Bi : ∀ v ∈ Bi, (⟨v.val, by omega⟩ : Fin (n + 2)) ∈ T := fun v hv =>
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hBiC hv, rfl⟩)
    have hT_oth : ∀ v ∈ others, (⟨v.val, by omega⟩ : Fin (n + 2)) ∉ T := fun v hv hmem => by
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · have := congrArg Fin.val h1; dsimp at this; omega
      · obtain ⟨w, hwC, hvw⟩ := (Finset.mem_filter.mp h2).2
        have : v = w := Fin.ext hvw
        exact Finset.disjoint_left.mp hothC hv (this ▸ hwC)
    have hcap := isolatingNetwork_cutCapacity_eq G hT_cut hT_Bi hT_oth
    have hA_eq :
        (Finset.univ.filter fun v : Fin n => (⟨v.val, by omega⟩ : Fin (n + 2)) ∈ T) = C := by
      ext v
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro (h1 | ⟨w, hwC, hvw⟩)
        · have := congrArg Fin.val h1; dsimp at this; omega
        · exact (Fin.ext hvw) ▸ hwC
      · intro hvC; exact Or.inr ⟨v, hvC, rfl⟩
    rw [hA_eq] at hcap
    exact ⟨hT_cut, hcap⟩
  -- Compare `cut` with `T_{Bi}` to show `N.cutCapacity cut ≤ n * n < M`.
  obtain ⟨hTBi_cut, hTBi_cap⟩ := hT_spec Bi (Finset.Subset.refl Bi) hdisj.symm
  have hcap_lt : N.cutCapacity cut < n * n + 1 := by
    have hle1 : N.cutCapacity cut ≤ N.cutCapacity _ := hmin.2 _ hTBi_cut
    have hle2 : (G.posEdgesBetween Bi (Finset.univ \ Bi)).card ≤ n * n := by
      calc (G.posEdgesBetween Bi (Finset.univ \ Bi)).card
          ≤ (Finset.univ ×ˢ (Finset.univ : Finset (Fin n))).card :=
            Finset.card_le_card fun _ _ =>
              Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
        _ = n * n := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    omega
  have hcut_Bi : ∀ v ∈ Bi, (⟨v.val, by omega⟩ : Fin (n + 2)) ∈ cut := by
    intro v hv
    by_contra hv_out
    have hge : n * n + 1 ≤ N.cutCapacity cut := by
      rw [Network.cutCapacity]
      have h1 : N.cap N.s ⟨v.val, by omega⟩ ≤ ∑ w ∈ Finset.univ \ cut, N.cap N.s w :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_out⟩)
      have h2 : ∑ w ∈ Finset.univ \ cut, N.cap N.s w ≤
          ∑ u ∈ cut, ∑ w ∈ Finset.univ \ cut, N.cap u w :=
        Finset.single_le_sum (f := fun u => ∑ w ∈ Finset.univ \ cut, N.cap u w)
          (fun _ _ => Nat.zero_le _) hmin.1.1
      have hcap_v : N.cap N.s ⟨v.val, by omega⟩ = n * n + 1 := by
        dsimp only [N, isolatingNetwork]; simp [v.isLt, hv]
      omega
    omega
  have hcut_oth : ∀ v ∈ others, (⟨v.val, by omega⟩ : Fin (n + 2)) ∉ cut := by
    intro v hv hv_in
    have hge : n * n + 1 ≤ N.cutCapacity cut := by
      rw [Network.cutCapacity]
      have h1 : N.cap ⟨v.val, by omega⟩ N.t ≤ ∑ w ∈ Finset.univ \ cut, N.cap ⟨v.val, by omega⟩ w :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmin.1.2⟩)
      have h2 : ∑ w ∈ Finset.univ \ cut, N.cap ⟨v.val, by omega⟩ w ≤
          ∑ u ∈ cut, ∑ w ∈ Finset.univ \ cut, N.cap u w :=
        Finset.single_le_sum (f := fun u => ∑ w ∈ Finset.univ \ cut, N.cap u w)
          (fun _ _ => Nat.zero_le _) hv_in
      have hcap_v : N.cap ⟨v.val, by omega⟩ N.t = n * n + 1 := by
        dsimp only [N, isolatingNetwork]; simp [v.isLt, hv]
      omega
    omega
  have hS_eq : S = Finset.univ.filter fun v : Fin n => (⟨v.val, by omega⟩ : Fin (n + 2)) ∈ cut := by
    simp [S, isolatingCutTime, cut, N]
  have hcut_cap := isolatingNetwork_cutCapacity_eq G hmin.1 hcut_Bi hcut_oth
  rw [← hS_eq] at hcut_cap
  refine ⟨fun v hv => hS_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcut_Bi v hv⟩,
    Finset.disjoint_left.mpr fun v hv hS => ?_, ?_⟩
  · have hv' : v ∈ Finset.univ.filter (fun w : Fin n => (⟨w.val, by omega⟩ : Fin (n + 2)) ∈ cut) :=
      hS_eq ▸ hS
    exact hcut_oth v hv (Finset.mem_filter.mp hv').2
  · intro C hBiC hothC
    obtain ⟨hTC_cut, hTC_cap⟩ := hT_spec C hBiC hothC
    have hle := hmin.2 _ hTC_cut
    have hcut_eq : N.cutCapacity cut = (G.posEdgesBetween S (Finset.univ \ S)).card := hcut_cap
    omega

/-- Sequentially compute isolating cuts `S_i` for each block `B_i ∈ blocks`, returning disjointified
pairs `(B_i, V_i)` with `V_i = S_i \ ⋃_{r < i} S_r` and the total covered union `allSeen`. -/
def isolatingCutLoopTime {n : ℕ} (G : SignedGraph (Fin n)) [DecidableRel G.pos.Adj]
    (Vb : Finset (Fin n)) :
    Finset (Fin n) → List (Finset (Fin n)) →
      TimeM ℕ (List (Finset (Fin n) × Finset (Fin n)) × Finset (Fin n))
  | seen, [] => pure ([], seen)
  | seen, Bi :: rest => do
    let Si ← isolatingCutTime G Bi (Vb \ Bi)
    let Vi := Si \ seen
    let (tail, allSeen) ← isolatingCutLoopTime G Vb (seen ∪ Si) rest
    pure ((Bi, Vi) :: tail, allSeen)

/-- **2-Approximation Multiway Cut** (`arXiv:2503.00281`, Step 2(c) of `Algorithm CC`):
given a partition `blocks` of `Vb`, returns `(blockParts, remGood)` where `blockParts` pairs each
`B_i ∈ blocks` with a vertex set `V_i ⊇ B_i` (`V_i ∩ Vb = B_i`) and `remGood = univ \ ⋃ V_i` is
disjoint from `Vb`. -/
def isolatingCutMultiwayTime {n : ℕ} (G : SignedGraph (Fin n)) [DecidableRel G.pos.Adj]
    (Vb : Finset (Fin n)) (blocks : List (Finset (Fin n))) :
    TimeM ℕ (List (Finset (Fin n) × Finset (Fin n)) × Finset (Fin n)) := do
  let (pairs, allSeen) ← isolatingCutLoopTime G Vb ∅ blocks
  pure (pairs, Finset.univ \ allSeen)

/-- Assemble the pairwise disjoint parts `V_i` and optional nonempty `remGood` into a `Clustering`.
-/
def multiwayToClustering {n : ℕ} (pairs : List (Finset (Fin n) × Finset (Fin n)))
    (remGood : Finset (Fin n))
    (hdisj : (pairs.map Prod.snd).Pairwise Disjoint)
    (hne : ∀ p ∈ pairs, p.2.Nonempty)
    (hrem : remGood = Finset.univ \ (pairs.map Prod.snd).foldr (· ∪ ·) ∅) :
    Clustering (Fin n) :=
  let vs := (pairs.map Prod.snd).toFinset
  let parts := if remGood.Nonempty then insert remGood vs else vs
  Finpartition.ofExistsUnique parts
    (fun _ _ => Finset.subset_univ _)
    (fun v _ => by
      have hvs_disj : ∀ U₁ ∈ vs, ∀ U₂ ∈ vs, U₁ ≠ U₂ → Disjoint U₁ U₂ := fun U₁ h1 U₂ h2 hneU =>
        pairwise_sym_mem (fun h => h.symm) hdisj
          (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2) hneU
      by_cases hv_rem : v ∈ remGood
      · have hrem_ne : remGood.Nonempty := ⟨v, hv_rem⟩
        refine ⟨remGood, ⟨by simp [parts, hrem_ne], hv_rem⟩, ?_⟩
        rintro Q ⟨hQ, hvQ⟩
        simp only [parts, hrem_ne, ↓reduceIte, Finset.mem_insert] at hQ
        rcases hQ with rfl | hQvs
        · rfl
        · exfalso
          have hmem_fold : v ∈ (pairs.map Prod.snd).foldr (· ∪ ·) ∅ :=
            (mem_foldr_union_iff v _).mpr ⟨Q, List.mem_toFinset.mp hQvs, hvQ⟩
          rw [hrem] at hv_rem
          exact (Finset.mem_sdiff.mp hv_rem).2 hmem_fold
      · have hv_fold : v ∈ (pairs.map Prod.snd).foldr (· ∪ ·) ∅ := by
          rw [hrem, Finset.mem_sdiff] at hv_rem
          push Not at hv_rem
          exact hv_rem (Finset.mem_univ v)
        obtain ⟨U, hU, hvU⟩ := (mem_foldr_union_iff v _).mp hv_fold
        have hUvs : U ∈ vs := List.mem_toFinset.mpr hU
        have hUparts : U ∈ parts := by
          dsimp only [parts]; split_ifs
          · exact Finset.mem_insert_of_mem hUvs
          · exact hUvs
        refine ⟨U, ⟨hUparts, hvU⟩, ?_⟩
        rintro Q ⟨hQ, hvQ⟩
        have hQvs : Q ∈ vs := by
          dsimp only [parts] at hQ; split_ifs at hQ
          · exact (Finset.mem_insert.mp hQ).resolve_left fun h => hv_rem (h ▸ hvQ)
          · exact hQ
        by_contra hneQU
        exact Finset.disjoint_left.mp (hvs_disj Q hQvs U hUvs hneQU) hvQ hvU)
    (fun hemp => by
      have hvs_ne : ∅ ∉ vs := by
        intro h
        rw [List.mem_toFinset, List.mem_map] at h
        obtain ⟨p, hp, hpe⟩ := h
        exact (hne p hp).ne_empty hpe
      dsimp only [parts] at hemp
      split_ifs at hemp with hr
      · exact (Finset.mem_insert.mp hemp).elim (fun h => hr.ne_empty h.symm) hvs_ne
      · exact hvs_ne hemp)

/-- Explicit description of the parts of `multiwayToClustering`. -/
theorem multiwayToClustering_parts {n : ℕ} (pairs : List (Finset (Fin n) × Finset (Fin n)))
    (remGood : Finset (Fin n)) (hdisj : (pairs.map Prod.snd).Pairwise Disjoint)
    (hne : ∀ p ∈ pairs, p.2.Nonempty)
    (hrem : remGood = Finset.univ \ (pairs.map Prod.snd).foldr (· ∪ ·) ∅) :
    (multiwayToClustering pairs remGood hdisj hne hrem).parts =
      if remGood.Nonempty then insert remGood (pairs.map Prod.snd).toFinset
      else (pairs.map Prod.snd).toFinset := by
  dsimp only [multiwayToClustering]
  exact Finpartition.ofExistsUnique_parts _ _ _ _

theorem isolatingCutMultiwayTime_time_le {n : ℕ} (G : SignedGraph (Fin n)) [DecidableRel G.pos.Adj]
    (Vb : Finset (Fin n)) (blocks : List (Finset (Fin n))) :
    (isolatingCutMultiwayTime G Vb blocks).time ≤ blocks.length * (2 * (n + 2) ^ 5) := by
  have hloop : ∀ (seen : Finset (Fin n)) (bs : List (Finset (Fin n))),
      (isolatingCutLoopTime G Vb seen bs).time ≤ bs.length * (2 * (n + 2) ^ 5) := by
    intro seen bs
    induction bs generalizing seen with
    | nil => simp [isolatingCutLoopTime]
    | cons Bi rest ih =>
      simp only [isolatingCutLoopTime, TimeM.time_bind, TimeM.time_pure, add_zero, List.length_cons]
      have h1 := isolatingCutTime_time_le G Bi (Vb \ Bi)
      have h2 := ih (seen ∪ (isolatingCutTime G Bi (Vb \ Bi)).ret)
      rw [Nat.succ_mul]
      omega
  simpa [isolatingCutMultiwayTime, TimeM.time_bind, TimeM.time_pure] using hloop ∅ blocks

/-- Structural correctness of `isolatingCutLoopTime`. -/
private theorem isolatingCutLoopTime_spec {n : ℕ} (G : SignedGraph (Fin n))
    [DecidableRel G.pos.Adj] (Vb : Finset (Fin n)) :
    ∀ (bs : List (Finset (Fin n))) (seen : Finset (Fin n)),
      (∀ B ∈ bs, B.Nonempty) →
      bs.Pairwise Disjoint →
      bs.foldr (· ∪ ·) ∅ ⊆ Vb →
      Disjoint seen (bs.foldr (· ∪ ·) ∅) →
      let out := (isolatingCutLoopTime G Vb seen bs).ret
      out.1.map Prod.fst = bs ∧
      (∀ p ∈ out.1, p.1 ⊆ p.2 ∧ p.2.Nonempty ∧ p.2 ∩ Vb = p.1 ∧ Disjoint seen p.2) ∧
      (out.1.map Prod.snd).Pairwise Disjoint ∧
      out.2 = seen ∪ (out.1.map Prod.snd).foldr (· ∪ ·) ∅
  | [], seen, _, _, _, _ => by simp [isolatingCutLoopTime]
  | Bi :: rest, seen, hne, hdisj, hsub, hseen_disj => by
    obtain ⟨hBi_disj, hrest_disj⟩ := List.pairwise_cons.mp hdisj
    have hBi_sub : Bi ⊆ Vb := Finset.subset_union_left.trans hsub
    have hrest_sub : rest.foldr (· ∪ ·) ∅ ⊆ Vb := Finset.subset_union_right.trans hsub
    have hBi_seen : Disjoint seen Bi := hseen_disj.mono_right Finset.subset_union_left
    have hrest_seen : Disjoint seen (rest.foldr (· ∪ ·) ∅) :=
      hseen_disj.mono_right Finset.subset_union_right
    have hrest_disj_Bi : Disjoint Bi (rest.foldr (· ∪ ·) ∅) :=
      (disjoint_foldr_union_right Bi rest).mpr hBi_disj
    set Si := (isolatingCutTime G Bi (Vb \ Bi)).ret
    obtain ⟨hBi_Si, hoth_Si, _⟩ :=
      isolatingCutTime_spec G (Finset.disjoint_sdiff : Disjoint Bi (Vb \ Bi))
    have hrest_sub_oth : rest.foldr (· ∪ ·) ∅ ⊆ Vb \ Bi := fun x hx =>
      Finset.mem_sdiff.mpr ⟨hrest_sub hx, Finset.disjoint_right.mp hrest_disj_Bi hx⟩
    have hSi_rest : Disjoint Si (rest.foldr (· ∪ ·) ∅) :=
      (hoth_Si.mono_left hrest_sub_oth).symm
    have hseen'_disj : Disjoint (seen ∪ Si) (rest.foldr (· ∪ ·) ∅) :=
      Finset.disjoint_union_left.mpr ⟨hrest_seen, hSi_rest⟩
    obtain ⟨hmap, hmem, hpw, hunion⟩ := isolatingCutLoopTime_spec G Vb rest (seen ∪ Si)
      (fun B hB => hne B (List.mem_cons_of_mem Bi hB)) hrest_disj hrest_sub hseen'_disj
    simp only [isolatingCutLoopTime, TimeM.ret_bind, TimeM.ret_pure]
    set Vi := Si \ seen
    have hBi_Vi : Bi ⊆ Vi := fun b hb =>
      Finset.mem_sdiff.mpr ⟨hBi_Si hb, Finset.disjoint_right.mp hBi_seen hb⟩
    have hVi_ne : Vi.Nonempty := (hne Bi List.mem_cons_self).mono hBi_Vi
    have hVi_Vb : Vi ∩ Vb = Bi := by
      apply Finset.Subset.antisymm
      · intro x hx
        obtain ⟨hxVi, hxVb⟩ := Finset.mem_inter.mp hx
        by_contra hxBi
        exact Finset.disjoint_left.mp hoth_Si (Finset.mem_sdiff.mpr ⟨hxVb, hxBi⟩)
          (Finset.mem_sdiff.mp hxVi).1
      · exact Finset.subset_inter hBi_Vi hBi_sub
    have hVi_seen : Disjoint seen Vi := Finset.disjoint_sdiff
    refine ⟨by rw [List.map_cons]; exact congrArg (Bi :: ·) hmap, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hBi_Vi, hVi_ne, hVi_Vb, hVi_seen⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hmem p hp'
        exact ⟨h1, h2, h3, h4.mono_left Finset.subset_union_left⟩
    · refine List.pairwise_cons.mpr ⟨fun Vj hVj => ?_, hpw⟩
      rw [List.mem_map] at hVj
      obtain ⟨p, hp, rfl⟩ := hVj
      exact ((hmem p hp).2.2.2.mono_left Finset.subset_union_right).mono_left Finset.sdiff_subset
    · rw [hunion, List.map_cons, List.foldr_cons]
      ext x; simp only [Vi, Finset.mem_union, Finset.mem_sdiff]; tauto

theorem isolatingCutMultiwayTime_spec {n : ℕ} (G : SignedGraph (Fin n)) [DecidableRel G.pos.Adj]
    {Vb : Finset (Fin n)} {blocks : List (Finset (Fin n))}
    (hne : ∀ B ∈ blocks, B.Nonempty) (hdisj : blocks.Pairwise Disjoint)
    (hunion : blocks.foldr (· ∪ ·) ∅ = Vb) :
    let res := (isolatingCutMultiwayTime G Vb blocks).ret
    res.1.map Prod.fst = blocks ∧
    (∀ p ∈ res.1, p.1 ⊆ p.2 ∧ p.2.Nonempty ∧ p.2 ∩ Vb = p.1) ∧
    (res.1.map Prod.snd).Pairwise Disjoint ∧
    res.2 = Finset.univ \ (res.1.map Prod.snd).foldr (· ∪ ·) ∅ ∧
    Disjoint res.2 Vb := by
  obtain ⟨hmap, hmem, hpw, hall⟩ := isolatingCutLoopTime_spec G Vb blocks ∅ hne hdisj
    (hunion ▸ Finset.Subset.refl Vb) (Finset.disjoint_empty_left _)
  simp only [isolatingCutMultiwayTime, TimeM.ret_bind, TimeM.ret_pure, Finset.empty_union] at hall ⊢
  refine ⟨hmap, fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.1, (hmem p hp).2.2.1⟩, hpw,
    by rw [hall], ?_⟩
  rw [Finset.disjoint_left]
  intro v hv_rem hv_Vb
  rw [← hunion] at hv_Vb
  obtain ⟨B, hB, hvB⟩ := (mem_foldr_union_iff v blocks).mp hv_Vb
  rw [← hmap, List.mem_map] at hB
  obtain ⟨p, hp, rfl⟩ := hB
  have hv_in : v ∈ ((isolatingCutLoopTime G Vb ∅ blocks).ret.1.map Prod.snd).foldr (· ∪ ·) ∅ :=
    (mem_foldr_union_iff v _).mpr ⟨p.2, List.mem_map.mpr ⟨p, hp, rfl⟩, (hmem p hp).1 hvB⟩
  exact (Finset.mem_sdiff.mp hv_rem).2 (hall ▸ hv_in)

/-- **2-Approximation positive-cut bound for `isolatingCutMultiwayTime`**:
if `blocks` matches a clustering `𝒪`, then the multiway-cut partition `P_cut` cuts at most
`2 * G.posMistakes 𝒪` positive edges. -/
theorem isolatingCutMultiwayTime_posMistakes_le {n : ℕ} (G : SignedGraph (Fin n))
    [DecidableRel G.pos.Adj] {Vb : Finset (Fin n)} {blocks : List (Finset (Fin n))}
    (hne : ∀ B ∈ blocks, B.Nonempty) (hdisj : blocks.Pairwise Disjoint)
    (hunion : blocks.foldr (· ∪ ·) ∅ = Vb)
    {𝒪 : Clustering (Fin n)} (hmatch : PartitionMatchesClustering blocks 𝒪) :
    let res := (isolatingCutMultiwayTime G Vb blocks).ret
    let spec := isolatingCutMultiwayTime_spec G hne hdisj hunion
    let P_cut := multiwayToClustering res.1 res.2 spec.2.2.1 (fun p hp => (spec.2.1 p hp).2.1)
      spec.2.2.2.1
    G.posMistakes P_cut ≤ 2 * G.posMistakes 𝒪 := by
  intro res spec P_cut
  have hP_parts : P_cut.parts =
      if res.2.Nonempty then insert res.2 (res.1.map Prod.snd).toFinset
      else (res.1.map Prod.snd).toFinset :=
    multiwayToClustering_parts res.1 res.2 spec.2.2.1 (fun p hp => (spec.2.1 p hp).2.1)
      spec.2.2.2.1
  -- Generalize `P_cut` to an opaque clustering variable so `Finpartition.ofExistsUnique` never
  -- unfolds inside `Sym2.lift`.
  generalize P_cut = P at hP_parts ⊢
  -- Step 1: every positive edge cut by `P` lies in the cut of some isolating cut `S_i`.
  let cutEdgeSet (Bi : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    let Si := (isolatingCutTime G Bi (Vb \ Bi)).ret
    (G.posEdgesBetween Si (Finset.univ \ Si)).image fun p => s(p.1, p.2)
  have hcover : (G.pos.edgeFinset.filter fun e =>
      Sym2.lift ⟨fun u v => decide (P.part u ≠ P.part v),
        fun _ _ => by dsimp only; simp only [ne_comm]⟩ e = true) ⊆
      blocks.foldr (fun Bi acc => cutEdgeSet Bi ∪ acc) ∅ := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
        decide_eq_true_eq] at he
      -- Walk `blocks` to find the first block whose `S_i` contains exactly one of `u, v`.
      have hwalk : ∀ (bs : List (Finset (Fin n))) (seen : Finset (Fin n)),
          (∀ B ∈ bs, B.Nonempty) → bs.Pairwise Disjoint → bs.foldr (· ∪ ·) ∅ ⊆ Vb →
          Disjoint seen (bs.foldr (· ∪ ·) ∅) →
          u ∉ seen → v ∉ seen →
          (∀ p ∈ (isolatingCutLoopTime G Vb seen bs).ret.1, ¬ (u ∈ p.2 ∧ v ∈ p.2)) →
          (u ∈ (isolatingCutLoopTime G Vb seen bs).ret.2 ∨
            v ∈ (isolatingCutLoopTime G Vb seen bs).ret.2) →
          s(u, v) ∈ bs.foldr (fun Bi acc => cutEdgeSet Bi ∪ acc) ∅ := by
        intro bs
        induction bs with
        | nil =>
          intro seen _ _ _ _ hu hv _ hor
          simp only [isolatingCutLoopTime, TimeM.ret_pure] at hor
          exact (hor.elim hu hv).elim
        | cons Bi rest ih =>
          intro seen hne' hdisj' hsub' hseen' hu hv hnot_both hor
          obtain ⟨hBi_d, hrest_d⟩ := List.pairwise_cons.mp hdisj'
          set Si := (isolatingCutTime G Bi (Vb \ Bi)).ret
          by_cases huSi : u ∈ Si
          · by_cases hvSi : v ∈ Si
            · exfalso
              apply hnot_both (Bi, Si \ seen)
              · simp [isolatingCutLoopTime, Si]
              · exact ⟨Finset.mem_sdiff.mpr ⟨huSi, hu⟩, Finset.mem_sdiff.mpr ⟨hvSi, hv⟩⟩
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨(u, v), G.mem_posEdgesBetween.mpr
                  ⟨huSi, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvSi⟩, he.1⟩, rfl⟩)
          · by_cases hvSi : v ∈ Si
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨(v, u), G.mem_posEdgesBetween.mpr
                  ⟨hvSi, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huSi⟩, he.1.symm⟩, Sym2.eq_swap⟩)
            · refine Finset.mem_union_right _ ?_
              have hrest_sub : rest.foldr (· ∪ ·) ∅ ⊆ Vb := Finset.subset_union_right.trans hsub'
              have hrest_disj_Bi : Disjoint Bi (rest.foldr (· ∪ ·) ∅) :=
                (disjoint_foldr_union_right Bi rest).mpr hBi_d
              obtain ⟨_, hoth_Si, _⟩ :=
                isolatingCutTime_spec G (Finset.disjoint_sdiff : Disjoint Bi (Vb \ Bi))
              have hseen'_new : Disjoint (seen ∪ Si) (rest.foldr (· ∪ ·) ∅) :=
                Finset.disjoint_union_left.mpr
                  ⟨hseen'.mono_right Finset.subset_union_right,
                    (hoth_Si.mono_left fun x hx => Finset.mem_sdiff.mpr
                      ⟨hrest_sub hx, Finset.disjoint_right.mp hrest_disj_Bi hx⟩).symm⟩
              refine ih (seen ∪ Si) (fun B hB => hne' B (List.mem_cons_of_mem Bi hB)) hrest_d
                hrest_sub hseen'_new (fun h => (Finset.mem_union.mp h).elim hu huSi)
                (fun h => (Finset.mem_union.mp h).elim hv hvSi)
                (fun p hp => hnot_both p (by simp [isolatingCutLoopTime, Si, hp])) ?_
              simpa [isolatingCutLoopTime, Si] using hor
      have hnot_both : ∀ p ∈ (isolatingCutLoopTime G Vb ∅ blocks).ret.1, ¬ (u ∈ p.2 ∧ v ∈ p.2) := by
        intro p hp ⟨hup, hvp⟩
        have hp_mem : p.2 ∈ P.parts := by
          rw [hP_parts]
          have hin : p.2 ∈ (res.1.map Prod.snd).toFinset :=
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
          split_ifs
          · exact Finset.mem_insert_of_mem hin
          · exact hin
        exact he.2 ((P.part_eq_of_mem hp_mem hup).trans (P.part_eq_of_mem hp_mem hvp).symm)
      have hor : u ∈ (isolatingCutLoopTime G Vb ∅ blocks).ret.2 ∨
          v ∈ (isolatingCutLoopTime G Vb ∅ blocks).ret.2 := by
        by_contra hneither
        push Not at hneither
        have hrem_mem : res.2 ∈ P.parts := by
          have hrem_ne : res.2.Nonempty := ⟨u, by
            simp only [res, isolatingCutMultiwayTime, TimeM.ret_bind, TimeM.ret_pure,
              Finset.mem_sdiff, Finset.mem_univ, true_and]
            exact hneither.1⟩
          rw [hP_parts]
          simp [hrem_ne]
        have hu_rem : u ∈ res.2 := by
          simp only [res, isolatingCutMultiwayTime, TimeM.ret_bind, TimeM.ret_pure,
            Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact hneither.1
        have hv_rem : v ∈ res.2 := by
          simp only [res, isolatingCutMultiwayTime, TimeM.ret_bind, TimeM.ret_pure,
            Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact hneither.2
        exact he.2 ((P.part_eq_of_mem hrem_mem hu_rem).trans
          (P.part_eq_of_mem hrem_mem hv_rem).symm)
      exact hwalk blocks ∅ hne hdisj (hunion ▸ Finset.Subset.refl Vb)
        (Finset.disjoint_empty_left _) (Finset.notMem_empty u) (Finset.notMem_empty v)
        hnot_both hor
  -- Step 2: bound `(blocks.foldr ...).card ≤ ∑_{Bi} |E^+(S_i, V \ S_i)| ≤ 2 * posMistakes 𝒪`.
  have hfold_card : (blocks.foldr (fun Bi acc => cutEdgeSet Bi ∪ acc) ∅).card ≤
      (blocks.map fun Bi =>
        (G.posEdgesBetween (isolatingCutTime G Bi (Vb \ Bi)).ret
          (Finset.univ \ (isolatingCutTime G Bi (Vb \ Bi)).ret)).card).sum := by
    suffices ∀ L : List (Finset (Fin n)), (L.foldr (fun Bi acc => cutEdgeSet Bi ∪ acc) ∅).card ≤
        (L.map fun Bi =>
          (G.posEdgesBetween (isolatingCutTime G Bi (Vb \ Bi)).ret
            (Finset.univ \ (isolatingCutTime G Bi (Vb \ Bi)).ret)).card).sum from this blocks
    intro L
    induction L with
    | nil => simp
    | cons Bi rest ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have h1 : (cutEdgeSet Bi ∪ rest.foldr (fun B acc => cutEdgeSet B ∪ acc) ∅).card ≤
          (cutEdgeSet Bi).card + (rest.foldr (fun B acc => cutEdgeSet B ∪ acc) ∅).card :=
        Finset.card_union_le _ _
      have h2 : (cutEdgeSet Bi).card ≤
          (G.posEdgesBetween (isolatingCutTime G Bi (Vb \ Bi)).ret
            (Finset.univ \ (isolatingCutTime G Bi (Vb \ Bi)).ret)).card := Finset.card_image_le
      omega
  -- Map each `Bi ∈ blocks` to its cluster `𝒪.part b_i ∈ 𝒪.parts` (injective by `hmatch.2`!).
  have hblocks_le_opt : (blocks.map fun Bi =>
      (G.posEdgesBetween (isolatingCutTime G Bi (Vb \ Bi)).ret
        (Finset.univ \ (isolatingCutTime G Bi (Vb \ Bi)).ret)).card).sum ≤
      2 * G.posMistakes 𝒪 := by
    -- Pick a representative cluster `C(Bi) ∈ 𝒪.parts` for each `Bi ∈ blocks`.
    classical
    let clusterOf (Bi : Finset (Fin n)) : Finset (Fin n) :=
      if h : Bi.Nonempty then 𝒪.part h.choose else ∅
    have hcl_spec : ∀ Bi ∈ blocks, clusterOf Bi ∈ 𝒪.parts ∧ Bi ⊆ clusterOf Bi ∧
        Disjoint (Vb \ Bi) (clusterOf Bi) := by
      intro Bi hBi
      have hBne := hne Bi hBi
      have hb := hBne.choose_spec
      have hcl_eq : clusterOf Bi = 𝒪.part hBne.choose := by simp [clusterOf, hBne]
      rw [hcl_eq]
      refine ⟨𝒪.part_mem.mpr (Finset.mem_univ _), fun x hx => ?_, ?_⟩
      · rw [𝒪.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ hBne.choose)]
        exact hmatch.1 Bi hBi x hx hBne.choose hb
      · rw [Finset.disjoint_left]
        intro y hy hyC
        obtain ⟨hyVb, hyBi⟩ := Finset.mem_sdiff.mp hy
        rw [← hunion] at hyVb
        obtain ⟨Bj, hBj, hyBj⟩ := (mem_foldr_union_iff y blocks).mp hyVb
        have hneij : Bi ≠ Bj := fun h => hyBi (h ▸ hyBj)
        have hpart_eq : 𝒪.part y = 𝒪.part hBne.choose :=
          (𝒪.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ hBne.choose)).mp hyC
        have hsep : 𝒪.part hBne.choose ≠ 𝒪.part y :=
          pairwise_sym_mem (r := fun B₁ B₂ => ∀ u ∈ B₁, ∀ v ∈ B₂, 𝒪.part u ≠ 𝒪.part v)
            (fun h u hu v hv => (h v hv u hu).symm)
            hmatch.2 hBi hBj hneij hBne.choose hb y hyBj
        exact hsep hpart_eq.symm
    have hnodup_cl : (blocks.map clusterOf).Nodup := by
      suffices ∀ L : List (Finset (Fin n)), (∀ B ∈ L, B.Nonempty) →
          L.Pairwise (fun B₁ B₂ => ∀ u ∈ B₁, ∀ v ∈ B₂, 𝒪.part u ≠ 𝒪.part v) →
          (L.map clusterOf).Nodup from this blocks hne hmatch.2
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons B bs ih =>
        intro hneL hpL
        obtain ⟨hBsep, hbs_sep⟩ := List.pairwise_cons.mp hpL
        refine List.nodup_cons.mpr ⟨fun hmem => ?_,
          ih (fun C hC => hneL C (List.mem_cons_of_mem B hC)) hbs_sep⟩
        rw [List.mem_map] at hmem
        obtain ⟨D, hD, hDeq⟩ := hmem
        have hBne := hneL B List.mem_cons_self
        have hDne := hneL D (List.mem_cons_of_mem B hD)
        simp only [clusterOf, hBne, hDne, ↓reduceDIte] at hDeq
        exact hBsep D hD hBne.choose hBne.choose_spec hDne.choose hDne.choose_spec hDeq.symm
    have hle1 : (blocks.map fun Bi =>
        (G.posEdgesBetween (isolatingCutTime G Bi (Vb \ Bi)).ret
          (Finset.univ \ (isolatingCutTime G Bi (Vb \ Bi)).ret)).card).sum ≤
        (blocks.map fun Bi =>
          (G.posEdgesBetween (clusterOf Bi) (Finset.univ \ clusterOf Bi)).card).sum := by
      have hgen : ∀ L : List (Finset (Fin n)), (∀ Bi ∈ L, Bi ∈ blocks) →
          (L.map fun Bi => (G.posEdgesBetween (isolatingCutTime G Bi (Vb \ Bi)).ret
            (Finset.univ \ (isolatingCutTime G Bi (Vb \ Bi)).ret)).card).sum ≤
          (L.map fun Bi =>
            (G.posEdgesBetween (clusterOf Bi) (Finset.univ \ clusterOf Bi)).card).sum := by
        intro L
        induction L with
        | nil => simp
        | cons Bi rs ihL =>
          intro hL
          simp only [List.map_cons, List.sum_cons]
          have hmemB := hL Bi List.mem_cons_self
          obtain ⟨_, hBi_cl, hoth_cl⟩ := hcl_spec Bi hmemB
          have hminB := (isolatingCutTime_spec G
            (Finset.disjoint_sdiff : Disjoint Bi (Vb \ Bi))).2.2 (clusterOf Bi) hBi_cl hoth_cl
          have htail := ihL fun C hC => hL C (List.mem_cons_of_mem Bi hC)
          omega
      exact hgen blocks fun _ h => h
    have hle2 : (blocks.map fun Bi =>
        (G.posEdgesBetween (clusterOf Bi) (Finset.univ \ clusterOf Bi)).card).sum ≤
        ∑ C ∈ 𝒪.parts, (G.posEdgesBetween C (Finset.univ \ C)).card := by
      have hmap_eq : (blocks.map fun Bi =>
          (G.posEdgesBetween (clusterOf Bi) (Finset.univ \ clusterOf Bi)).card).sum =
          ∑ C ∈ (blocks.map clusterOf).toFinset, (G.posEdgesBetween C (Finset.univ \ C)).card := by
        rw [List.sum_toFinset _ hnodup_cl, List.map_map]; rfl
      rw [hmap_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun C hC => ?_) (fun _ _ _ => Nat.zero_le _)
      rw [List.mem_toFinset, List.mem_map] at hC
      obtain ⟨Bi, hBi, rfl⟩ := hC
      exact (hcl_spec Bi hBi).1
    have hsum_eq : ∑ C ∈ 𝒪.parts, (G.posEdgesBetween C (Finset.univ \ C)).card =
        2 * G.posMistakes 𝒪 := by
      rw [G.two_mul_posMistakes 𝒪, sum_univ_eq_sum_parts 𝒪]
      refine Finset.sum_congr rfl fun C hC => ?_
      rw [G.card_posEdgesBetween_eq_sum_left]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [𝒪.part_eq_of_mem hC hv]
      congr 1; ext w; simp [Finset.mem_inter, Finset.mem_sdiff]
    omega
  rw [G.posMistakes_eq_card_filter P]
  exact ((Finset.card_le_card hcover).trans hfold_card).trans hblocks_le_opt

end IsolatingCutMultiway

end Papers.arxiv_2503_00281
