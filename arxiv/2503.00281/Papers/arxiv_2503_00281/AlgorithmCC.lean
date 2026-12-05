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
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_2503_00281.BadCluster
public import Papers.arxiv_2503_00281.ClusteringOps
public import Papers.arxiv_2503_00281.CompleteGraphCC
public import Papers.arxiv_2503_00281.Defs
public import Papers.arxiv_2503_00281.MoreNegEdges
public import Papers.arxiv_2503_00281.MultiwayAndVC

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algorithm CC: FPT Constant-Factor Approximation for Correlation Clustering (`arXiv:2503.00281`)

This module assembles the full algorithm `Algorithm CC` (`main.tex:181-203`, Theorem 1 at
`main.tex:458-460`) and proves its approximation guarantee and fixed-parameter tractable running
time under standard Lean axioms.

Given a general unweighted signed graph `G` on `Fin n`, `algorithmCC G`:
1. Computes a minimum vertex cover `V_b` of the empty-edge graph `G^0` (equivalently, a minimum
   vertex set whose removal makes `G` complete, of size `k`) via `minVertexCoverTime`.
2. If `V_b = ∅` (`G` is already complete), returns `bbcClusterTime G`.
3. Otherwise enumerates every set partition `blocks ∈ allPartitions V_b` of `V_b`, runs the
   Edmonds–Karp isolating-cut 2-approximation multiway cut `isolatingCutMultiwayTime` to partition
   `Fin n` into block-containing parts `V_i ⊇ B_i` (`V_i ∩ V_b = B_i`) plus a good-only remainder,
   runs `badClusterTime` on each induced subgraph `(G[U], U ∩ V_b)`, combines the clusterings, and
   returns the clustering minimizing total mistakes in `G`.

## Main definitions

* `Papers.arxiv_2503_00281.evalPartitionTime`
* `Papers.arxiv_2503_00281.algorithmCC`

## Main results

* `Papers.arxiv_2503_00281.isComplete_induceFinset_sdiff_iff_isVertexCover`
* `Papers.arxiv_2503_00281.vertexCoverNum_eq_min_deletion_to_complete`
* `Papers.arxiv_2503_00281.algorithmCC_mistakes_le`
* `Papers.arxiv_2503_00281.algorithmCC_time_le`
* `Papers.arxiv_2503_00281.algorithmCC_approx_and_time` — Main Theorem (`main.tex:458-460`)
* `Papers.arxiv_2503_00281.algorithmCC_nonvacuous_witness`
-/

public section

namespace Papers.arxiv_2503_00281

open Cslib.Algorithms.Lean

/-! ### Parameter Equivalence: Deletion Distance to a Complete Graph -/

section ParameterEquiv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Removing `S` from `G` yields a complete signed graph if and only if `S` is a vertex cover of
the empty-edge graph `G.emptyGraph` (`main.tex:105-106`). -/
theorem isComplete_induceFinset_sdiff_iff_isVertexCover (G : SignedGraph V) (S : Finset V) :
    (G.induceFinset (Finset.univ \ S)).IsComplete ↔ G.emptyGraph.IsVertexCover (S : Set V) := by
  rw [SignedGraph.isComplete_iff]
  constructor
  · intro hcomp u v hadj
    rw [G.emptyGraph_adj_iff] at hadj
    by_contra hnot
    push Not at hnot
    have hu : u ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot.1⟩
    have hv : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot.2⟩
    have hne : (⟨u, hu⟩ : {x // x ∈ Finset.univ \ S}) ≠ ⟨v, hv⟩ :=
      fun h => hadj.1 (congrArg Subtype.val h)
    rcases hcomp ⟨u, hu⟩ ⟨v, hv⟩ hne with hp | hn
    · exact hadj.2.1 hp
    · exact hadj.2.2 hn
  · intro hvc x y hxy
    have hx : x.1 ∉ S := (Finset.mem_sdiff.mp x.2).2
    have hy : y.1 ∉ S := (Finset.mem_sdiff.mp y.2).2
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    by_contra hnone
    push Not at hnone
    have hadj : G.emptyGraph.Adj x.1 y.1 := G.emptyGraph_adj_iff.mpr ⟨hne, hnone.1, hnone.2⟩
    exact (hvc hadj).elim hx hy

/-- `G.emptyGraph.vertexCoverNum.toNat` equals the minimum number of vertices whose removal from
`G` results in a complete signed graph (`main.tex:105-106`, `main.tex:458-460`). -/
theorem vertexCoverNum_eq_min_deletion_to_complete (G : SignedGraph V) :
    (∃ S : Finset V, (G.induceFinset (Finset.univ \ S)).IsComplete ∧
      S.card = G.emptyGraph.vertexCoverNum.toNat) ∧
    (∀ S : Finset V, (G.induceFinset (Finset.univ \ S)).IsComplete →
      G.emptyGraph.vertexCoverNum.toNat ≤ S.card) := by
  classical
  have hne_top : G.emptyGraph.vertexCoverNum ≠ ⊤ := SimpleGraph.vertexCoverNum_ne_top_of_finite
  have hk_eq : (G.emptyGraph.vertexCoverNum.toNat : ENat) = G.emptyGraph.vertexCoverNum :=
    ENat.natCast_toNat hne_top
  constructor
  · obtain ⟨s, hs_card, hs_vc⟩ := G.emptyGraph.vertexCoverNum_exists
    refine ⟨s.toFinset, (isComplete_induceFinset_sdiff_iff_isVertexCover G s.toFinset).mpr
      (by simpa using hs_vc), ?_⟩
    have h1 : s.encard = (s.toFinset.card : ENat) := Set.encard_eq_coe_toFinset_card s
    rw [← hs_card, h1, ENat.toNat_natCast]
  · intro S hcomp
    have hvc : G.emptyGraph.IsVertexCover (S : Set V) :=
      (isComplete_induceFinset_sdiff_iff_isVertexCover G S).mp hcomp
    have hle : G.emptyGraph.vertexCoverNum ≤ (S : Set V).encard := hvc.vertexCoverNum_le
    rw [← hk_eq, Set.encard_coe_eq_coe_finsetCard] at hle
    exact Nat.cast_le.mp hle

end ParameterEquiv

/-! ### Partition Evaluation and Top-Level `Algorithm CC` -/

section AlgorithmCC

/-- Computable check that a list of finite sets is pairwise disjoint. -/
def isPairwiseDisjoint {α : Type*} [DecidableEq α] : List (Finset α) → Bool
  | [] => true
  | A :: As => As.all (fun B => decide (A ∩ B = ∅)) && isPairwiseDisjoint As

private theorem isPairwiseDisjoint_eq_true {α : Type*} [DecidableEq α] :
    ∀ L : List (Finset α), isPairwiseDisjoint L = true ↔ L.Pairwise Disjoint
  | [] => by simp [isPairwiseDisjoint]
  | A :: As => by
    simp only [isPairwiseDisjoint, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      isPairwiseDisjoint_eq_true As, List.pairwise_cons, Finset.disjoint_iff_inter_eq_empty]

/-- Bad-vertex subset inside induced part `U`: all elements `x : U` belonging to `Vb`. -/
def subBlock {n : ℕ} (U Vb : Finset (Fin n)) : Finset U :=
  Finset.univ.filter fun x : U => x.1 ∈ Vb

private theorem subBlock_card_le {n : ℕ} (U Vb : Finset (Fin n)) :
    (subBlock U Vb).card ≤ Vb.card := by
  refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
  intro x hx
  exact (Finset.mem_filter.mp hx).2

/-- Evaluate a candidate partition `blocks` of the bad-vertex cover `Vb` (`main.tex:188-200`):
compute an isolating-cut 2-approximation multiway cut partitioning `Fin n`, solve each induced
subproblem via `badClusterTime`, and combine the resulting clusterings. -/
def evalPartitionTime {n : ℕ} (G : SignedGraph (Fin n)) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (Vb : Finset (Fin n)) (blocks : List (Finset (Fin n))) :
    TimeM ℕ (Clustering (Fin n)) :=
  if h : (blocks.all fun B => decide B.Nonempty) = true ∧
      isPairwiseDisjoint blocks = true ∧
      blocks.foldr (· ∪ ·) ∅ = Vb then
    have hne : ∀ B ∈ blocks, B.Nonempty := fun B hB =>
      of_decide_eq_true (List.all_eq_true.mp h.1 B hB)
    have hdisj : blocks.Pairwise Disjoint := (isPairwiseDisjoint_eq_true blocks).mp h.2.1
    let mw := isolatingCutMultiwayTime G Vb blocks
    have hspec := isolatingCutMultiwayTime_spec G hne hdisj h.2.2
    let P_cut := multiwayToClustering mw.ret.1 mw.ret.2 hspec.2.2.1
      (fun p hp => (hspec.2.1 p hp).2.1) hspec.2.2.2.1
    let sub : ∀ U ∈ P_cut.parts, Clustering U := fun U _ =>
      (badClusterTime (G.induceFinset U) (subBlock U Vb)).ret
    do
      TimeM.tick (mw.time + ∑ U ∈ P_cut.parts,
        (badClusterTime (G.induceFinset U) (subBlock U Vb)).time)
      pure (combineClusterings P_cut sub)
  else
    pure indiscreteClustering

/-- **Algorithm `CC`** (`arXiv:2503.00281`, Section 3.1, `main.tex:181-203`):
FPT constant-factor approximation algorithm for Correlation Clustering on general unweighted
signed graphs. -/
def algorithmCC {n : ℕ} (G : SignedGraph (Fin n)) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] : TimeM ℕ (Clustering (Fin n)) := do
  let Vb ← minVertexCoverTime G
  if Vb = ∅ then
    bbcClusterTime G
  else
    evalBestTime G (evalPartitionTime G Vb) indiscreteClustering (allPartitions Vb)

private theorem evalPartitionTime_time_le {n : ℕ} (G : SignedGraph (Fin n))
    [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj] (Vb : Finset (Fin n))
    {blocks : List (Finset (Fin n))} (hlen : blocks.length ≤ Vb.card) :
    (evalPartitionTime G Vb blocks).time ≤ 152 * 2 ^ (400 * Vb.card ^ 3) * (n + 2) ^ 6 := by
  dsimp only [evalPartitionTime]
  split_ifs with h
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    set k := Vb.card
    have hk_le_n : k ≤ n := (Finset.card_le_univ Vb).trans_eq (by simp)
    have hpow_pos : 1 ≤ 2 ^ (400 * k ^ 3) := Nat.one_le_two_pow
    have hmw : (isolatingCutMultiwayTime G Vb blocks).time ≤ 2 * (n + 2) ^ 6 := by
      have h1 := isolatingCutMultiwayTime_time_le G Vb blocks
      calc (isolatingCutMultiwayTime G Vb blocks).time
          ≤ blocks.length * (2 * (n + 2) ^ 5) := h1
        _ ≤ (n + 2) * (2 * (n + 2) ^ 5) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (n + 2) ^ 6 := by ring
    set hne : ∀ B ∈ blocks, B.Nonempty :=
      fun B hB => of_decide_eq_true (List.all_eq_true.mp h.1 B hB)
    set hdisj : blocks.Pairwise Disjoint := (isPairwiseDisjoint_eq_true blocks).mp h.2.1
    set mw := isolatingCutMultiwayTime G Vb blocks
    set hspec := isolatingCutMultiwayTime_spec G hne hdisj h.2.2
    set P_cut := multiwayToClustering mw.ret.1 mw.ret.2 hspec.2.2.1
      (fun p hp => (hspec.2.1 p hp).2.1) hspec.2.2.2.1
    have hP_card : P_cut.parts.card ≤ n + 2 := by
      have hparts := multiwayToClustering_parts mw.ret.1 mw.ret.2 hspec.2.2.1
        (fun p hp => (hspec.2.1 p hp).2.1) hspec.2.2.2.1
      have hmap_len : mw.ret.1.length = blocks.length := by
        have := congrArg List.length hspec.1
        simpa using this
      have hto_card : (mw.ret.1.map Prod.snd).toFinset.card ≤ blocks.length := by
        calc (mw.ret.1.map Prod.snd).toFinset.card
            ≤ (mw.ret.1.map Prod.snd).length := List.toFinset_card_le _
          _ = mw.ret.1.length := List.length_map _
          _ = blocks.length := hmap_len
      change P_cut.parts.card ≤ n + 2
      rw [hparts]
      split_ifs
      · have := Finset.card_insert_le mw.ret.2 (mw.ret.1.map Prod.snd).toFinset
        omega
      · omega
    have hsum_le : ∑ U ∈ P_cut.parts,
        (badClusterTime (G.induceFinset U) (subBlock U Vb)).time ≤
        150 * 2 ^ (400 * k ^ 3) * (n + 2) ^ 6 := by
      have heach : ∀ U ∈ P_cut.parts,
          (badClusterTime (G.induceFinset U) (subBlock U Vb)).time ≤
            150 * 2 ^ (400 * k ^ 3) * (n + 2) ^ 5 := by
        intro U _
        have hbt := badClusterTime_time_le (G.induceFinset U) (subBlock U Vb)
        have hsub_le : (subBlock U Vb).card ≤ k := subBlock_card_le U Vb
        have hcube_le : (subBlock U Vb).card ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hsub_le 3
        have hpow_le : 2 ^ (400 * (subBlock U Vb).card ^ 3) ≤ 2 ^ (400 * k ^ 3) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 400 hcube_le)
        have hU_card : Fintype.card U ≤ n := by
          rw [Fintype.card_coe]
          exact (Finset.card_le_univ U).trans_eq (by simp)
        have hn_le : (Fintype.card U + 1) ^ 5 ≤ (n + 2) ^ 5 :=
          Nat.pow_le_pow_left (by omega) 5
        calc (badClusterTime (G.induceFinset U) (subBlock U Vb)).time
            ≤ 150 * 2 ^ (400 * (subBlock U Vb).card ^ 3) * (Fintype.card U + 1) ^ 5 := hbt
          _ ≤ 150 * 2 ^ (400 * k ^ 3) * (n + 2) ^ 5 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 150 hpow_le) hn_le
      calc ∑ U ∈ P_cut.parts, (badClusterTime (G.induceFinset U) (subBlock U Vb)).time
          ≤ ∑ _U ∈ P_cut.parts, (150 * 2 ^ (400 * k ^ 3) * (n + 2) ^ 5) :=
            Finset.sum_le_sum heach
        _ = P_cut.parts.card * (150 * 2 ^ (400 * k ^ 3) * (n + 2) ^ 5) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (n + 2) * (150 * 2 ^ (400 * k ^ 3) * (n + 2) ^ 5) :=
            Nat.mul_le_mul_right _ hP_card
        _ = 150 * 2 ^ (400 * k ^ 3) * (n + 2) ^ 6 := by ring
    have h2 : 2 * (n + 2) ^ 6 ≤ 2 * 2 ^ (400 * k ^ 3) * (n + 2) ^ 6 := by
      calc 2 * (n + 2) ^ 6 = 2 * 1 * (n + 2) ^ 6 := by ring
        _ ≤ 2 * 2 ^ (400 * k ^ 3) * (n + 2) ^ 6 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hpow_pos)
    linarith
  · simp

private theorem evalPartitionTime_approx {n : ℕ} (G : SignedGraph (Fin n))
    [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj] {Vb : Finset (Fin n)}
    (hvc : G.emptyGraph.IsVertexCover (Vb : Set (Fin n)))
    {blocks : List (Finset (Fin n))} (hblocks : blocks ∈ allPartitions Vb)
    {𝒪 : Clustering (Fin n)} (hmatch : PartitionMatchesClustering blocks 𝒪) :
    G.mistakes (evalPartitionTime G Vb blocks).ret ≤ 68655 * G.mistakes 𝒪 := by
  obtain ⟨hne, hdisj, hunion, _⟩ := allPartitions_valid Vb hblocks
  have hcond : (blocks.all fun B => decide B.Nonempty) = true ∧
      isPairwiseDisjoint blocks = true ∧ blocks.foldr (· ∪ ·) ∅ = Vb :=
    ⟨List.all_eq_true.mpr fun B hB => decide_eq_true (hne B hB),
      (isPairwiseDisjoint_eq_true blocks).mpr hdisj, hunion⟩
  dsimp only [evalPartitionTime]
  split_ifs
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  set mw := isolatingCutMultiwayTime G Vb blocks
  set hspec := isolatingCutMultiwayTime_spec G
    (fun B hB => of_decide_eq_true (List.all_eq_true.mp hcond.1 B hB))
    ((isPairwiseDisjoint_eq_true blocks).mp hcond.2.1) hcond.2.2
  set P_cut := multiwayToClustering mw.ret.1 mw.ret.2 hspec.2.2.1
    (fun p hp => (hspec.2.1 p hp).2.1) hspec.2.2.2.1
  set sub : ∀ U ∈ P_cut.parts, Clustering U := fun U _ =>
    (badClusterTime (G.induceFinset U) (subBlock U Vb)).ret
  -- Decompose mistakes across `P_cut` and inside each induced part `U ∈ P_cut.parts`.
  rw [G.mistakes_combineClusterings P_cut sub]
  -- Bound positive mistakes cut by `P_cut`: at most `2 * G.posMistakes 𝒪`.
  have hpos_cut : G.posMistakes P_cut ≤ 2 * G.posMistakes 𝒪 :=
    isolatingCutMultiwayTime_posMistakes_le G
      (fun B hB => of_decide_eq_true (List.all_eq_true.mp hcond.1 B hB))
      ((isPairwiseDisjoint_eq_true blocks).mp hcond.2.1) hcond.2.2 hmatch
  have hP_parts := multiwayToClustering_parts mw.ret.1 mw.ret.2 hspec.2.2.1
    (fun p hp => (hspec.2.1 p hp).2.1) hspec.2.2.2.1
  -- Bound mistakes inside each induced part `U ∈ P_cut.parts`.
  have hpart_le : ∀ U ∈ P_cut.parts.attach,
      (G.induceFinset U.1).mistakes (sub U.1 U.2) ≤
        68653 * (G.induceFinset U.1).mistakes (restrictClustering 𝒪 U.1) := by
    intro ⟨U, hU⟩ _
    have hgood_U : ∀ x y : U, x ∉ subBlock U Vb → y ∉ subBlock U Vb → x ≠ y →
        (G.induceFinset U).pos.Adj x y ∨ (G.induceFinset U).neg.Adj x y := by
      intro x y hx hy hne_xy
      have hxVb : x.1 ∉ Vb := fun hm => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hm⟩)
      have hyVb : y.1 ∉ Vb := fun hm => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hm⟩)
      have hne_val : x.1 ≠ y.1 := fun h => hne_xy (Subtype.ext h)
      by_contra hnone
      push Not at hnone
      exact (hvc (G.emptyGraph_adj_iff.mpr ⟨hne_val, hnone.1, hnone.2⟩)).elim hxVb hyVb
    have hbad := badClusterTime_approx (G.induceFinset U) hgood_U
    have hresp : IsRespecting (subBlock U Vb) (restrictClustering 𝒪 U) := by
      intro x hx y hy
      have hxVb : x.1 ∈ Vb := (Finset.mem_filter.mp hx).2
      have hyVb : y.1 ∈ Vb := (Finset.mem_filter.mp hy).2
      rw [restrictClustering_part_eq_iff]
      have hU_vs : U ∈ (mw.ret.1.map Prod.snd).toFinset := by
        rw [hP_parts] at hU
        split_ifs at hU
        · exact (Finset.mem_insert.mp hU).resolve_left fun hEq =>
            Finset.disjoint_left.mp hspec.2.2.2.2 (hEq ▸ x.2) hxVb
        · exact hU
      rw [List.mem_toFinset, List.mem_map] at hU_vs
      obtain ⟨p, hp, rfl⟩ := hU_vs
      have hp_Vb : p.2 ∩ Vb = p.1 := (hspec.2.1 p hp).2.2
      have hp1_mem : p.1 ∈ blocks := by
        rw [← hspec.1]
        exact List.mem_map.mpr ⟨p, hp, rfl⟩
      have hx_p1 : x.1 ∈ p.1 := hp_Vb ▸ Finset.mem_inter.mpr ⟨x.2, hxVb⟩
      have hy_p1 : y.1 ∈ p.1 := hp_Vb ▸ Finset.mem_inter.mpr ⟨y.2, hyVb⟩
      exact hmatch.part_eq hp1_mem hx_p1 hy_p1
    have hopt_le : (G.induceFinset U).optMistakesRespecting (subBlock U Vb) ≤
        (G.induceFinset U).mistakes (restrictClustering 𝒪 U) :=
      (G.induceFinset U).optMistakesRespecting_le hresp
    exact hbad.trans (Nat.mul_le_mul_left 68653 hopt_le)
  have hsum_parts : ∑ U ∈ P_cut.parts.attach, (G.induceFinset U.1).mistakes (sub U.1 U.2) ≤
      68653 * G.mistakes 𝒪 := by
    calc ∑ U ∈ P_cut.parts.attach, (G.induceFinset U.1).mistakes (sub U.1 U.2)
        ≤ ∑ U ∈ P_cut.parts.attach,
            68653 * (G.induceFinset U.1).mistakes (restrictClustering 𝒪 U.1) :=
          Finset.sum_le_sum hpart_le
      _ = 68653 * ∑ U ∈ P_cut.parts.attach,
            (G.induceFinset U.1).mistakes (restrictClustering 𝒪 U.1) := (Finset.mul_sum _ _ _).symm
      _ ≤ 68653 * G.mistakes 𝒪 :=
          Nat.mul_le_mul_left 68653 (G.sum_mistakes_restrictClustering_le P_cut 𝒪)
  have hpos_le_tot : G.posMistakes 𝒪 ≤ G.mistakes 𝒪 := by
    rw [G.mistakes_eq_add 𝒪]; omega
  omega

/-- **Exact integer approximation guarantee of `Algorithm CC`**:
for every signed graph `G` on `Fin n`, `algorithmCC G` achieves at most `68655 * G.optMistakes`
mistakes (improving on the paper's headline bound `18 / (1 / 65) ^ 2 + 7.3 = 76057.3`). -/
theorem algorithmCC_mistakes_le {n : ℕ} (G : SignedGraph (Fin n)) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] :
    G.mistakes (algorithmCC G).ret ≤ 68655 * G.optMistakes := by
  dsimp only [algorithmCC]
  simp only [TimeM.ret_bind]
  set Vb := (minVertexCoverTime G).ret
  have hvc : G.emptyGraph.IsVertexCover (Vb : Set (Fin n)) := minVertexCoverTime_isVertexCover G
  split_ifs with hVb0
  · have hcomp : G.IsComplete := by
      have h := (isComplete_induceFinset_sdiff_iff_isVertexCover G Vb).mpr hvc
      rw [SignedGraph.isComplete_iff] at h ⊢
      intro u v huv
      have hu : u ∈ Finset.univ \ Vb := by simp [hVb0]
      have hv : v ∈ Finset.univ \ Vb := by simp [hVb0]
      exact h ⟨u, hu⟩ ⟨v, hv⟩ (fun heq => huv (congrArg Subtype.val heq))
    have hbbc := bbcClusterTime_approx G hcomp
    omega
  · obtain ⟨𝒪, h𝒪⟩ := G.exists_optClustering
    obtain ⟨blocks, hblocks, hmatch⟩ := exists_mem_allPartitions_matching Vb 𝒪
    have hbest := evalBestTime_mistakes_le_mem G (evalPartitionTime G Vb) indiscreteClustering
      hblocks
    have happ := evalPartitionTime_approx G hvc hblocks hmatch
    omega

/-- **Explicit FPT running-time bound of `Algorithm CC`** (`2 ^ O(k ^ 3) · poly(n)`):
for every signed graph `G` on `Fin n` with parameter `k = G.emptyGraph.vertexCoverNum.toNat`,
`(algorithmCC G).time ≤ 157 * 2 ^ (401 * k ^ 3) * (n + 2) ^ 6`. -/
theorem algorithmCC_time_le {n : ℕ} (G : SignedGraph (Fin n)) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] :
    (algorithmCC G).time ≤
      157 * 2 ^ (401 * G.emptyGraph.vertexCoverNum.toNat ^ 3) * (n + 2) ^ 6 := by
  dsimp only [algorithmCC]
  simp only [TimeM.time_bind]
  set Vb := (minVertexCoverTime G).ret
  set k := G.emptyGraph.vertexCoverNum.toNat
  have hVb_card : Vb.card = k := minVertexCoverTime_card G
  have hvc_time : (minVertexCoverTime G).time ≤ 4 * 2 ^ k * (n + 1) ^ 2 := by
    simpa [Fintype.card_fin] using minVertexCoverTime_time_le G
  have hk_le_401 : k ≤ 401 * k ^ 3 := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · rw [hk0]; norm_num
    · have hk3 : k ≤ k ^ 3 := by
        calc k = k * 1 := (mul_one k).symm
          _ ≤ k * k ^ 2 := Nat.mul_le_mul_left k (Nat.one_le_pow 2 k hk)
          _ = k ^ 3 := by ring
      omega
  have h2k_le : 2 ^ k ≤ 2 ^ (401 * k ^ 3) := Nat.pow_le_pow_right (by norm_num) hk_le_401
  have hn2_le6 : (n + 1) ^ 2 ≤ (n + 2) ^ 6 := by
    calc (n + 1) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (n + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hvc_bound : (minVertexCoverTime G).time ≤ 4 * 2 ^ (401 * k ^ 3) * (n + 2) ^ 6 := by
    calc (minVertexCoverTime G).time
        ≤ 4 * 2 ^ k * (n + 1) ^ 2 := hvc_time
      _ ≤ 4 * 2 ^ (401 * k ^ 3) * (n + 2) ^ 6 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 h2k_le) hn2_le6
  split_ifs with hVb0
  · have hbbc : (bbcClusterTime G).time ≤ 5 * (n + 1) ^ 5 := by
      simpa [Fintype.card_fin] using bbcClusterTime_time_le G
    have hn5_le6 : (n + 1) ^ 5 ≤ (n + 2) ^ 6 := by
      calc (n + 1) ^ 5 ≤ (n + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
        _ ≤ (n + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hpow_pos : 1 ≤ 2 ^ (401 * k ^ 3) := Nat.one_le_two_pow
    have hbbc_bound : (bbcClusterTime G).time ≤ 5 * 2 ^ (401 * k ^ 3) * (n + 2) ^ 6 := by
      calc (bbcClusterTime G).time
          ≤ 5 * (n + 1) ^ 5 := hbbc
        _ ≤ 5 * (n + 2) ^ 6 := Nat.mul_le_mul_left 5 hn5_le6
        _ = 5 * 1 * (n + 2) ^ 6 := by ring
        _ ≤ 5 * 2 ^ (401 * k ^ 3) * (n + 2) ^ 6 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hpow_pos)
    linarith
  · have hT : ∀ blocks ∈ allPartitions Vb,
        (evalPartitionTime G Vb blocks).time ≤ 152 * 2 ^ (400 * k ^ 3) * (n + 2) ^ 6 := by
      intro blocks hblocks
      rw [← hVb_card]
      exact evalPartitionTime_time_le G Vb (allPartitions_valid Vb hblocks).2.2.2
    have heval := evalBestTime_time_le G (evalPartitionTime G Vb) indiscreteClustering
      (allPartitions Vb) hT
    rw [Fintype.card_fin] at heval
    have hlen : (allPartitions Vb).length ≤ 2 ^ (k ^ 2) := by
      rw [← hVb_card]; exact length_allPartitions_le Vb
    have hpow400 : 1 ≤ 2 ^ (400 * k ^ 3) := Nat.one_le_two_pow
    have hstep : 152 * 2 ^ (400 * k ^ 3) * (n + 2) ^ 6 + (n + 1) ^ 2 ≤
        153 * 2 ^ (400 * k ^ 3) * (n + 2) ^ 6 := by
      have h1 : (n + 1) ^ 2 ≤ 1 * 2 ^ (400 * k ^ 3) * (n + 2) ^ 6 := by
        calc (n + 1) ^ 2 ≤ (n + 2) ^ 6 := hn2_le6
          _ = 1 * 1 * (n + 2) ^ 6 := by ring
          _ ≤ 1 * 2 ^ (400 * k ^ 3) * (n + 2) ^ 6 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1 hpow400)
      linarith
    have hk2_le_k3 : k ^ 2 ≤ k ^ 3 := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk
      · rw [hk0]; norm_num
      · nlinarith
    have hexp_le : k ^ 2 + 400 * k ^ 3 ≤ 401 * k ^ 3 := by omega
    have heval_bound : (evalBestTime G (evalPartitionTime G Vb) indiscreteClustering
        (allPartitions Vb)).time ≤ 153 * 2 ^ (401 * k ^ 3) * (n + 2) ^ 6 := by
      calc (evalBestTime G (evalPartitionTime G Vb) indiscreteClustering (allPartitions Vb)).time
          ≤ (allPartitions Vb).length * (152 * 2 ^ (400 * k ^ 3) * (n + 2) ^ 6 + (n + 1) ^ 2) :=
            heval
        _ ≤ 2 ^ (k ^ 2) * (153 * 2 ^ (400 * k ^ 3) * (n + 2) ^ 6) :=
            Nat.mul_le_mul hlen hstep
        _ = 153 * (2 ^ (k ^ 2) * 2 ^ (400 * k ^ 3)) * (n + 2) ^ 6 := by ring
        _ = 153 * 2 ^ (k ^ 2 + 400 * k ^ 3) * (n + 2) ^ 6 := by rw [← pow_add]
        _ ≤ 153 * 2 ^ (401 * k ^ 3) * (n + 2) ^ 6 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 153
              (Nat.pow_le_pow_right (by norm_num) hexp_le))
    linarith

/-- **Main Theorem** (`arXiv:2503.00281`, Theorem 1, `main.tex:458-460`):
`Algorithm CC` runs in `2 ^ O(k ^ 3) · poly(n)` time (`≤ 157 * 2 ^ (401 * k ^ 3) * (n + 2) ^ 6`)
and returns a `(18 / δ ^ 2 + 7.3)`-factor approximation (`δ = 1 / 65`) for Correlation Clustering
on general unweighted graphs, where `k` is the minimum number of vertices whose removal results
in a complete graph. -/
theorem algorithmCC_approx_and_time {n : ℕ} (G : SignedGraph (Fin n)) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] :
    let k := G.emptyGraph.vertexCoverNum.toNat
    (G.mistakes (algorithmCC G).ret : ℝ) ≤ (18 / deltaParam ^ 2 + 7.3) * (G.optMistakes : ℝ) ∧
    (algorithmCC G).time ≤ 157 * 2 ^ (401 * k ^ 3) * (n + 2) ^ 6 := by
  refine ⟨?_, algorithmCC_time_le G⟩
  have hm : (G.mistakes (algorithmCC G).ret : ℝ) ≤ (68655 : ℝ) * (G.optMistakes : ℝ) := by
    exact_mod_cast algorithmCC_mistakes_le G
  have hconst : (68655 : ℝ) ≤ 18 / deltaParam ^ 2 + 7.3 := by
    rw [deltaParam_eq]; norm_num
  have hnonneg : (0 : ℝ) ≤ (G.optMistakes : ℝ) := Nat.cast_nonneg _
  exact hm.trans (mul_le_mul_of_nonneg_right hconst hnonneg)

end AlgorithmCC

/-! ### Non-Degenerate Witness -/

section NonVacuityWitness

/-- Concrete incomplete 4-vertex signed graph with positive path `0 -+ 1 -+ 2`, negative edges
`{0, 2}`, `{1, 3}`, `{2, 3}`, and single empty edge `{0, 3}` (so `k = 1` and `OPT = 1`). -/
@[expose] def witnessGraph : SignedGraph (Fin 4) where
  pos := SimpleGraph.fromRel fun u v =>
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)
  neg := SimpleGraph.fromRel fun u v =>
    (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)
  disjoint := by
    rw [disjoint_iff, SimpleGraph.eq_bot_iff_forall_not_adj]
    intro u v ⟨hp, hn⟩
    simp only [SimpleGraph.fromRel_adj] at hp hn
    fin_cases u <;> fin_cases v <;> simp at hp hn

instance instDecidableWitnessPos : DecidableRel witnessGraph.pos.Adj := fun u v => by
  unfold witnessGraph
  dsimp only [SimpleGraph.fromRel_adj]
  infer_instance

instance instDecidableWitnessNeg : DecidableRel witnessGraph.neg.Adj := fun u v => by
  unfold witnessGraph
  dsimp only [SimpleGraph.fromRel_adj]
  infer_instance

/-- Joint non-vacuity witness for `algorithmCC_approx_and_time`: `witnessGraph` is a concrete
non-complete signed graph with positive edges, negative edges, deletion distance `k = 1` to
completeness, and positive optimal cost `OPT ≥ 1`, on which `algorithmCC` achieves the theorem's
approximation and FPT running-time guarantees. -/
theorem algorithmCC_nonvacuous_witness :
    witnessGraph.emptyGraph.vertexCoverNum.toNat = 1 ∧
    1 ≤ witnessGraph.optMistakes ∧
    (witnessGraph.mistakes (algorithmCC witnessGraph).ret : ℝ) ≤
      (18 / deltaParam ^ 2 + 7.3) * (witnessGraph.optMistakes : ℝ) ∧
    (algorithmCC witnessGraph).time ≤ 157 * 2 ^ 401 * 6 ^ 6 := by
  have hk : witnessGraph.emptyGraph.vertexCoverNum.toNat = 1 := by
    obtain ⟨⟨S, hS_comp, hS_card⟩, hmin⟩ :=
      vertexCoverNum_eq_min_deletion_to_complete witnessGraph
    have hle1 : witnessGraph.emptyGraph.vertexCoverNum.toNat ≤ 1 := by
      have hcov0 :
          (witnessGraph.induceFinset (Finset.univ \ ({0} : Finset (Fin 4)))).IsComplete := by
        rw [isComplete_induceFinset_sdiff_iff_isVertexCover]
        intro u v hadj
        rw [witnessGraph.emptyGraph_adj_iff] at hadj
        fin_cases u <;> fin_cases v <;>
          simp [witnessGraph, SimpleGraph.fromRel_adj] at hadj ⊢
      exact (hmin {0} hcov0).trans_eq (Finset.card_singleton 0)
    have hge1 : 1 ≤ witnessGraph.emptyGraph.vertexCoverNum.toNat := by
      by_contra h0
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hS0, isComplete_induceFinset_sdiff_iff_isVertexCover] at hS_comp
      have hadj03 : witnessGraph.emptyGraph.Adj 0 3 := by
        rw [witnessGraph.emptyGraph_adj_iff]
        refine ⟨by decide, ?_, ?_⟩ <;> simp [witnessGraph, SimpleGraph.fromRel_adj]
      exact (hS_comp hadj03).elim (by simp) (by simp)
    omega
  have hopt : 1 ≤ witnessGraph.optMistakes := by
    obtain ⟨𝒪, h𝒪⟩ := witnessGraph.exists_optClustering
    rw [← h𝒪]
    have hp01 : witnessGraph.pos.Adj 0 1 := by simp [witnessGraph, SimpleGraph.fromRel_adj]
    have hp12 : witnessGraph.pos.Adj 1 2 := by simp [witnessGraph, SimpleGraph.fromRel_adj]
    have hn02 : witnessGraph.neg.Adj 0 2 := by simp [witnessGraph, SimpleGraph.fromRel_adj]
    by_cases h01 : 𝒪.part 0 = 𝒪.part 1
    · by_cases h12 : 𝒪.part 1 = 𝒪.part 2
      · have h02 : 𝒪.part 0 = 𝒪.part 2 := h01.trans h12
        have hneg : 1 ≤ witnessGraph.negMistakes 𝒪 := by
          rw [witnessGraph.negMistakes_eq_card_filter]
          refine Finset.card_pos.mpr ⟨s(0, 2), ?_⟩
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
            decide_eq_true_eq]
          exact ⟨hn02, h02⟩
        rw [witnessGraph.mistakes_eq_add]; omega
      · have hpos : 1 ≤ witnessGraph.posMistakes 𝒪 := by
          rw [witnessGraph.posMistakes_eq_card_filter]
          refine Finset.card_pos.mpr ⟨s(1, 2), ?_⟩
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
            decide_eq_true_eq]
          exact ⟨hp12, h12⟩
        rw [witnessGraph.mistakes_eq_add]; omega
    · have hpos : 1 ≤ witnessGraph.posMistakes 𝒪 := by
        rw [witnessGraph.posMistakes_eq_card_filter]
        refine Finset.card_pos.mpr ⟨s(0, 1), ?_⟩
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
          decide_eq_true_eq]
        exact ⟨hp01, h01⟩
      rw [witnessGraph.mistakes_eq_add]; omega
  obtain ⟨happrox, htime⟩ := algorithmCC_approx_and_time witnessGraph
  refine ⟨hk, hopt, happrox, ?_⟩
  rw [hk] at htime
  have h401 : 401 * 1 ^ 3 = 401 := by norm_num
  have h6 : 4 + 2 = 6 := rfl
  rwa [h401, h6] at htime

end NonVacuityWitness

end Papers.arxiv_2503_00281
