module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Guillaume Lagarde, "A
   $(1+ε)$-Approximation for Ultrametric Embedding in Subquadratic Time", arXiv:2503.13409,
   https://arxiv.org/abs/2503.13409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13409.DynamicAFN
public import CslibFrontier.DataStructure.DisjointSet.Tarjan

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-!
# Section 5.2: Approximate Cut-Weight Algorithm (`algo:cw`, Lemmas 15–16, Theorem 2)

This module formalizes Section 5.2 of `arXiv:2503.13409` (`main.tex` lines 843–936, plus
Theorem 2 / `thm:cw`, `main.tex` lines 537–540):

1. **Small-to-large doubling bound (`sum_min_card_left_right_le`)**: for any spanning tree `T` on
   `Fin n` (`n ≥ 1`) and non-decreasing edge ordering `ord`,
   `∑ i, min |L(e_i)| |R(e_i)| ≤ n * Nat.log 2 n`.
2. **Algorithm 3 (`algo:cw`, `main.tex` lines 855–874)**: `afnPrefixState`, `approxCutWeights`,
   and the paired disjoint-set client `algoCWDisjointSetClient` using `DynamicAFNState` and
   `Cslib.DataStructure.DisjointSet`.
3. **Lemma 15 (`lemma:algocw-complexity`, `main.tex` lines 883–903)**: deterministic space
   `≤ K * L * n = Õ(n^{1+1/α²})`, `≤ n * log₂ n` AFN queries, `Õ(n^{1+1/α²})` AVL query and
   merge visits, and `≤ (2 * |E(T)|) * (5 * α(n) + 2)` Tarjan Union-Find steps.
4. **Lemma 16 (`lemma:algocw-correct`, `main.tex` lines 910–935)**: `approxCutWeights` computes an
   `α`-approximation of `ord.cutWeight` with probability `≥ 1 - 1 / n` for all `n ≥ 2` and `α > 1`.
5. **Theorem 2 (`thm:cw`, `main.tex` lines 537–540)**: unconditional approximate cut-weight theorem
   (`thm_cw`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2503_13409.algoCWDisjointSetClient`: DisjointSet `Find`/`Merge` client for
  Algorithm 3.
* `Papers.arxiv_2503_13409.afnPrefixState`, `approxCutWeights`, `approxCutWeightsQueries`,
  `approxCutWeightsQueryVisits`, `approxCutWeightsMergeVisits`: Algorithm 3 (`algo:cw`).

## Main results

* `Papers.arxiv_2503_13409.sum_min_card_left_right_le`: small-to-large doubling lemma.
* `Papers.arxiv_2503_13409.lemma_algocw_complexity`: **Lemma 15 (`lemma:algocw-complexity`)**.
* `Papers.arxiv_2503_13409.lemma_algocw_correct`: **Lemma 16 (`lemma:algocw-correct`)**.
* `Papers.arxiv_2503_13409.thm_cw`: **Theorem 2 (`thm:cw`)**.
-/

public section

namespace Papers.arxiv_2503_13409

open Cslib.DataStructure Cslib.DataStructure.DisjointSet Cslib.DataStructure.AVLTree
open MeasureTheory ProbabilityTheory SimpleGraph Real Set
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Small-to-Large Doubling Lemma -/

section Doubling

/-- Connected component of `z` in the prefix forest `ord.prefixGraph k`. -/
private noncomputable def prefixComp {n : ℕ} {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (ord : OrderedTreeEdges T w) (k : ℕ) (z : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u ↦ (ord.prefixGraph k).Reachable z u

private theorem mem_prefixComp {n : ℕ} {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (ord : OrderedTreeEdges T w) (k : ℕ) {z u : Fin n} :
    u ∈ prefixComp ord k z ↔ (ord.prefixGraph k).Reachable z u := by
  classical
  simp [prefixComp]

private theorem prefixGraph_mono_step {n : ℕ} {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (ord : OrderedTreeEdges T w) (k : ℕ) :
    ord.prefixGraph k ≤ ord.prefixGraph (k + 1) := by
  refine graphOfEdges_le_of_subset fun p hp ↦ ?_
  have hsub : ord.edges.take k <+: ord.edges.take (k + 1) := by
    rw [List.take_add_one]
    exact List.prefix_append _ _
  exact hsub.subset hp

private theorem prefixGraph_succ_adj {n : ℕ} {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (ord : OrderedTreeEdges T w) {k : ℕ} (hk : k < ord.edges.length) :
    (ord.prefixGraph (k + 1)).Adj (ord.edges[k]).1 (ord.edges[k]).2 := by
  rw [OrderedTreeEdges.prefixGraph_adj]
  refine ⟨⟨ord.edges[k], ?_, rfl⟩, (ord.mem_edgeSet _ (List.getElem_mem hk)).ne⟩
  rw [List.mem_iff_getElem]
  exact ⟨k, by rw [List.length_take]; omega, by simp⟩

/-- Smaller cut component at edge index `i` of `ord` (ties broken in favor of `leftComponent i`). -/
private noncomputable def smallComp {n : ℕ} {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (ord : OrderedTreeEdges T w) (i : Fin ord.edges.length) : Finset (Fin n) :=
  if (ord.leftComponent i).card ≤ (ord.rightComponent i).card then ord.leftComponent i
  else ord.rightComponent i

/-- Larger cut component at edge index `i` of `ord`. -/
private noncomputable def largeComp {n : ℕ} {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (ord : OrderedTreeEdges T w) (i : Fin ord.edges.length) : Finset (Fin n) :=
  if (ord.leftComponent i).card ≤ (ord.rightComponent i).card then ord.rightComponent i
  else ord.leftComponent i

/-- **Small-to-large doubling lemma** (`main.tex` lines 896–900): for any spanning tree `T` on
`Fin n` (`n ≥ 1`) and any non-decreasing edge ordering `ord`, the sum of smaller component sizes
across all edge merges is at most `n * Nat.log 2 n`. -/
theorem sum_min_card_left_right_le {n : ℕ}
    {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (hT : T.IsTree) (ord : OrderedTreeEdges T w) :
    ∑ i : Fin ord.edges.length, min (ord.leftComponent i).card (ord.rightComponent i).card ≤
      n * Nat.log 2 n := by
  classical
  have hsmall_card : ∀ i : Fin ord.edges.length,
      (smallComp ord i).card = min (ord.leftComponent i).card (ord.rightComponent i).card :=
    fun i ↦ by
      unfold smallComp
      split_ifs with h
      · exact (min_eq_left h).symm
      · exact (min_eq_right (le_of_not_ge h)).symm
  -- Whenever `z ∈ smallComp ord i`, its prefix component at least doubles from `i` to `i + 1`.
  have hdouble : ∀ (i : Fin ord.edges.length) (z : Fin n), z ∈ smallComp ord i →
      2 * (prefixComp ord i.1 z).card ≤ (prefixComp ord (i.1 + 1) z).card := by
    intro i z hz
    have hdisj : Disjoint (smallComp ord i) (largeComp ord i) := by
      unfold smallComp largeComp
      split_ifs
      · exact ord.disjoint_left_right hT i
      · exact (ord.disjoint_left_right hT i).symm
    have hle_sl : (smallComp ord i).card ≤ (largeComp ord i).card := by
      unfold smallComp largeComp
      split_ifs with h
      · exact h
      · exact le_of_not_ge h
    have heq_small : prefixComp ord i.1 z = smallComp ord i := by
      ext u
      rw [mem_prefixComp]
      unfold smallComp at hz ⊢
      split_ifs at hz ⊢
      · rw [ord.mem_leftComponent] at hz ⊢
        exact ⟨fun hzu ↦ hz.trans hzu, fun hxu ↦ hz.symm.trans hxu⟩
      · rw [ord.mem_rightComponent] at hz ⊢
        exact ⟨fun hzu ↦ hz.trans hzu, fun hyu ↦ hz.symm.trans hyu⟩
    have hsub_union : smallComp ord i ∪ largeComp ord i ⊆ prefixComp ord (i.1 + 1) z := by
      have hadj : (ord.prefixGraph (i.1 + 1)).Adj (ord.edges[i.1]).1 (ord.edges[i.1]).2 :=
        prefixGraph_succ_adj ord i.2
      have hmono := prefixGraph_mono_step ord i.1
      have hzx_or_zy : (ord.prefixGraph (i.1 + 1)).Reachable z (ord.edges[i.1]).1 ∧
          (ord.prefixGraph (i.1 + 1)).Reachable z (ord.edges[i.1]).2 := by
        unfold smallComp at hz
        split_ifs at hz
        · have hxz : (ord.prefixGraph (i.1 + 1)).Reachable (ord.edges[i.1]).1 z :=
            ((ord.mem_leftComponent i).mp hz).mono hmono
          exact ⟨hxz.symm, hxz.symm.trans hadj.reachable⟩
        · have hyz : (ord.prefixGraph (i.1 + 1)).Reachable (ord.edges[i.1]).2 z :=
            ((ord.mem_rightComponent i).mp hz).mono hmono
          exact ⟨hyz.symm.trans hadj.symm.reachable, hyz.symm⟩
      intro u hu
      rw [mem_prefixComp]
      have huLR : u ∈ ord.leftComponent i ∨ u ∈ ord.rightComponent i := by
        rw [Finset.mem_union] at hu
        unfold smallComp largeComp at hu
        split_ifs at hu
        · exact hu
        · exact hu.symm
      rcases huLR with huL | huR
      · exact hzx_or_zy.1.trans (((ord.mem_leftComponent i).mp huL).mono hmono)
      · exact hzx_or_zy.2.trans (((ord.mem_rightComponent i).mp huR).mono hmono)
    calc 2 * (prefixComp ord i.1 z).card
        = 2 * (smallComp ord i).card := by rw [heq_small]
      _ ≤ (smallComp ord i).card + (largeComp ord i).card := by omega
      _ = (smallComp ord i ∪ largeComp ord i).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (prefixComp ord (i.1 + 1) z).card := Finset.card_le_card hsub_union
  -- Induction on `k ≤ ord.edges.length`: `2 ^ #{i < k | z ∈ smallComp i} ≤ |prefixComp k z|`.
  have hpow_le : ∀ (z : Fin n) (k : ℕ), k ≤ ord.edges.length →
      2 ^ (Finset.univ.filter fun i : Fin ord.edges.length ↦ i.1 < k ∧ z ∈ smallComp ord i).card ≤
        (prefixComp ord k z).card := by
    intro z k
    induction k with
    | zero =>
      intro _
      have hemp : (Finset.univ.filter fun i : Fin ord.edges.length ↦
          i.1 < 0 ∧ z ∈ smallComp ord i) = ∅ := by
        ext i; simp
      rw [hemp, Finset.card_empty, pow_zero]
      exact Finset.card_pos.mpr ⟨z, (mem_prefixComp ord 0).mpr .rfl⟩
    | succ k ih =>
      intro hk_le
      have hk_lt : k < ord.edges.length := Nat.lt_of_succ_le hk_le
      let ik : Fin ord.edges.length := ⟨k, hk_lt⟩
      have hih := ih (Nat.le_of_succ_le hk_le)
      have hmono_card : (prefixComp ord k z).card ≤ (prefixComp ord (k + 1) z).card :=
        Finset.card_le_card fun u hu ↦
          (mem_prefixComp ord (k + 1)).mpr
            (((mem_prefixComp ord k).mp hu).mono (prefixGraph_mono_step ord k))
      by_cases hzk : z ∈ smallComp ord ik
      · have hfilt : (Finset.univ.filter fun i : Fin ord.edges.length ↦
              i.1 < k + 1 ∧ z ∈ smallComp ord i) =
            Insert.insert ik (Finset.univ.filter fun i : Fin ord.edges.length ↦
              i.1 < k ∧ z ∈ smallComp ord i) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hlt, hzi⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
            · exact Or.inr ⟨h1, hzi⟩
            · exact Or.inl (Fin.ext h2)
          · rintro (rfl | ⟨h1, hzi⟩)
            · exact ⟨Nat.lt_succ_self k, hzk⟩
            · exact ⟨Nat.lt_succ_of_lt h1, hzi⟩
        have hnot : ik ∉ (Finset.univ.filter fun i : Fin ord.edges.length ↦
            i.1 < k ∧ z ∈ smallComp ord i) := by
          simp [ik]
        rw [hfilt, Finset.card_insert_of_notMem hnot, pow_succ']
        calc 2 * 2 ^ (Finset.univ.filter fun i : Fin ord.edges.length ↦
                i.1 < k ∧ z ∈ smallComp ord i).card
            ≤ 2 * (prefixComp ord k z).card := Nat.mul_le_mul_left 2 hih
          _ ≤ (prefixComp ord (k + 1) z).card := hdouble ik z hzk
      · have hfilt : (Finset.univ.filter fun i : Fin ord.edges.length ↦
              i.1 < k + 1 ∧ z ∈ smallComp ord i) =
            (Finset.univ.filter fun i : Fin ord.edges.length ↦
              i.1 < k ∧ z ∈ smallComp ord i) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hzi⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
            · exact ⟨h1, hzi⟩
            · exact absurd ((show i = ik from Fin.ext h2) ▸ hzi) hzk
          · rintro ⟨h1, hzi⟩
            exact ⟨Nat.lt_succ_of_lt h1, hzi⟩
        rw [hfilt]
        exact hih.trans hmono_card
  -- For every vertex `z`, `#{i | z ∈ smallComp i} ≤ Nat.log 2 n`.
  have hlog_z : ∀ z : Fin n,
      (Finset.univ.filter fun i : Fin ord.edges.length ↦ z ∈ smallComp ord i).card ≤
        Nat.log 2 n := fun z ↦ by
    have h1 := hpow_le z ord.edges.length le_rfl
    have heq : (Finset.univ.filter fun i : Fin ord.edges.length ↦
          i.1 < ord.edges.length ∧ z ∈ smallComp ord i) =
        (Finset.univ.filter fun i : Fin ord.edges.length ↦ z ∈ smallComp ord i) := by
      ext i; simp
    rw [heq] at h1
    have hcard_le : (prefixComp ord ord.edges.length z).card ≤ n := by
      calc (prefixComp ord ord.edges.length z).card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    exact Nat.le_log_of_pow_le one_lt_two (h1.trans hcard_le)
  -- Swap the double sum over edges `i` and vertices `z`.
  calc ∑ i : Fin ord.edges.length, min (ord.leftComponent i).card (ord.rightComponent i).card
      = ∑ i : Fin ord.edges.length, (smallComp ord i).card :=
        Finset.sum_congr rfl fun i _ ↦ (hsmall_card i).symm
    _ = ∑ i : Fin ord.edges.length, ∑ z : Fin n, if z ∈ smallComp ord i then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.card_filter]
        congr 1; ext z; simp
    _ = ∑ z : Fin n, ∑ i : Fin ord.edges.length, if z ∈ smallComp ord i then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ z : Fin n,
          (Finset.univ.filter fun i : Fin ord.edges.length ↦ z ∈ smallComp ord i).card := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.card_filter]
    _ ≤ ∑ _z : Fin n, Nat.log 2 n := Finset.sum_le_sum fun z _ ↦ hlog_z z
    _ = n * Nat.log 2 n := by simp

end Doubling

/-! ### Algorithm 3 (`algo:cw`, `main.tex` lines 855–874) and Disjoint-Set Client -/

section AlgoCW

/-- Disjoint-set client modeling the `Find` (`same`) and `Merge` (`union`) sequence issued by
Algorithm 3 (`algo:cw`, `main.tex` lines 863–872) across a list of tree edges. -/
def algoCWDisjointSetClient {n : ℕ} : List (Fin n × Fin n) → (DisjointSet.spec n).Client Unit
  | [] => pure ()
  | e :: es => do
      let _ ← DisjointSet.same e.1 e.2
      let _ ← DisjointSet.union e.1 e.2
      algoCWDisjointSetClient es

/-- Exact operation history length of `algoCWDisjointSetClient`: two operations (`same`, `union`)
per edge. -/
theorem runClient_algoCWDisjointSetClient_length {n : ℕ} (p : Partition n)
    (es : List (Fin n × Fin n)) :
    ((DisjointSet.spec n).runClient p (algoCWDisjointSetClient es)).2.2.length =
      2 * es.length := by
  induction es generalizing p with
  | nil =>
    simp [algoCWDisjointSetClient]
  | cons e rest ih =>
    simp only [algoCWDisjointSetClient, DisjointSet.same, DisjointSet.union,
      StateTransitionSpec.runClient_lift_bind', DisjointSet.spec, List.length_cons]
    have h := ih (p.merge e.1 e.2)
    change ((DisjointSet.spec n).runClient (p.merge e.1 e.2)
      (algoCWDisjointSetClient rest)).2.2.length + 1 + 1 = 2 * (rest.length + 1)
    omega

/-- Prefix state of the Dynamic Partition AFN data structure after processing the first `k` edges
of `edges` in Algorithm 3 (`algo:cw`). -/
noncomputable def afnPrefixState {d n K L M : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d))
    (dirs : Fin K → Fin L → EuclideanSpace ℝ (Fin d))
    (edges : List (Fin n × Fin n)) : ℕ → DynamicAFNState d n K L M
  | 0 => afnInit (M := M) pts dirs
  | k + 1 =>
    match edges[k]? with
    | none => afnPrefixState pts dirs edges k
    | some e => (afnMerge (afnPrefixState pts dirs edges k) e.1 e.2).1

/-- Core loop invariant of `afnPrefixState` along `ord : OrderedTreeEdges T w`: for every
`k ≤ ord.edges.length`, the partition of `afnPrefixState` coincides identically with connected
components of `ord.prefixGraph k`, the AFN trees satisfy `Valid`, and total nodes `≤ K * L * n`. -/
theorem afnPrefixState_inv {d n K L M : ℕ} (hM : 1 ≤ M)
    (pts : Fin n → EuclideanSpace ℝ (Fin d))
    (dirs : Fin K → Fin L → EuclideanSpace ℝ (Fin d))
    {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (hT : T.IsTree) (ord : OrderedTreeEdges T w) {k : ℕ} (hk : k ≤ ord.edges.length) :
    let st := afnPrefixState (M := M) pts dirs ord.edges k
    st.pts = pts ∧
    st.dirs = dirs ∧
    (∀ a b : Fin n, st.part.rel a b = true ↔ (ord.prefixGraph k).Reachable a b) ∧
    st.Valid ∧
    st.totalNodes ≤ K * L * n := by
  induction k with
  | zero =>
    dsimp only [afnPrefixState]
    have hinit := afnInit_valid (K := K) (L := L) hM pts dirs
    refine ⟨afnInit_pts pts dirs, afnInit_dirs pts dirs, ?_, hinit.1, hinit.2⟩
    intro a b
    rw [afnInit_part, Partition.rel_discrete_eq_true]
    constructor
    · rintro rfl; exact .rfl
    · rintro ⟨p⟩
      cases p with
      | nil => rfl
      | cons hadj _ =>
        rw [OrderedTreeEdges.prefixGraph_adj, List.take_zero] at hadj
        simp at hadj
  | succ k ih =>
    have hk_lt : k < ord.edges.length := Nat.lt_of_succ_le hk
    obtain ⟨hpts, hdirs, hrel, hval, _⟩ := ih (Nat.le_of_succ_le hk)
    set st := afnPrefixState (M := M) pts dirs ord.edges k
    let ik : Fin ord.edges.length := ⟨k, hk_lt⟩
    let e := ord.edges[k]
    have hdisj_rel : st.part.rel e.1 e.2 = false := by
      cases hr : st.part.rel e.1 e.2
      · rfl
      · exfalso
        have hreach : (ord.prefixGraph k).Reachable e.1 e.2 := (hrel e.1 e.2).mp hr
        have he2L : e.2 ∈ ord.leftComponent ik := (ord.mem_leftComponent ik).mpr hreach
        have he2R : e.2 ∈ ord.rightComponent ik := (ord.mem_rightComponent ik).mpr .rfl
        exact Finset.disjoint_left.mp (ord.disjoint_left_right hT ik) he2L he2R
    have hm := afnMerge_spec hM hval hdisj_rel
    have hst_succ :
        afnPrefixState (M := M) pts dirs ord.edges (k + 1) = (afnMerge st e.1 e.2).1 := by
      simp only [afnPrefixState, List.getElem?_eq_getElem hk_lt, st, e]
    rw [hst_succ]
    refine ⟨hm.1.trans hpts, hm.2.1.trans hdirs, ?_, hm.2.2.2.1, hm.2.2.2.2.1⟩
    intro a b
    rw [hm.2.2.1, Partition.rel_merge_eq_true]
    have hmono := prefixGraph_mono_step ord k
    have hadj_e : (ord.prefixGraph (k + 1)).Adj e.1 e.2 := prefixGraph_succ_adj ord hk_lt
    constructor
    · rintro (hab | ⟨hax, hyb⟩ | ⟨hay, hxb⟩)
      · exact ((hrel a b).mp hab).mono hmono
      · exact (((hrel a e.1).mp hax).mono hmono).trans
          (hadj_e.reachable.trans (((hrel e.2 b).mp hyb).mono hmono))
      · exact (((hrel a e.2).mp hay).mono hmono).trans
          (hadj_e.symm.reachable.trans (((hrel e.1 b).mp hxb).mono hmono))
    · rintro ⟨p⟩
      induction p with
      | nil => exact Or.inl (st.part.refl _)
      | @cons u v c huv _ ihp =>
        have hstep : (st.part.merge e.1 e.2).rel u v = true := by
          rw [OrderedTreeEdges.prefixGraph_adj, List.take_add_one, List.getElem?_eq_getElem hk_lt,
            Option.toList_some] at huv
          obtain ⟨⟨q, hq, hsym⟩, hne⟩ := huv
          rw [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq_take | rfl
          · have hadj_k : (ord.prefixGraph k).Adj u v := by
              rw [OrderedTreeEdges.prefixGraph_adj]
              exact ⟨⟨q, hq_take, hsym⟩, hne⟩
            exact Partition.rel_merge_eq_true.mpr (Or.inl ((hrel u v).mpr hadj_k.reachable))
          · rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Partition.rel_merge_eq_true.mpr
                (Or.inr (Or.inl ⟨st.part.refl _, st.part.refl _⟩))
            · exact Partition.rel_merge_eq_true.mpr
                (Or.inr (Or.inr ⟨st.part.refl _, st.part.refl _⟩))
        have hrest : (st.part.merge e.1 e.2).rel v c = true :=
          Partition.rel_merge_eq_true.mpr ihp
        exact Partition.rel_merge_eq_true.mp ((st.part.merge e.1 e.2).trans hstep hrest)

/-- At step `i`, the equivalence classes of `(ord.edges[i]).1` and `(ord.edges[i]).2` in
`afnPrefixState` equal `ord.leftComponent i` and `ord.rightComponent i`. -/
theorem afnPrefixState_classOf_eq {d n K L M : ℕ} (hM : 1 ≤ M)
    (pts : Fin n → EuclideanSpace ℝ (Fin d))
    (dirs : Fin K → Fin L → EuclideanSpace ℝ (Fin d))
    {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (hT : T.IsTree) (ord : OrderedTreeEdges T w) (i : Fin ord.edges.length) :
    let st := afnPrefixState (M := M) pts dirs ord.edges i.1
    st.part.classOf (ord.edges[i.1]).1 = ord.leftComponent i ∧
    st.part.classOf (ord.edges[i.1]).2 = ord.rightComponent i ∧
    st.part.rel (ord.edges[i.1]).1 (ord.edges[i.1]).2 = false := by
  have hinv := afnPrefixState_inv (K := K) (L := L) hM pts dirs hT ord (Nat.le_of_lt i.2)
  have hL : (afnPrefixState (M := M) pts dirs ord.edges i.1).part.classOf (ord.edges[i.1]).1 =
      ord.leftComponent i := by
    ext z
    rw [Partition.mem_classOf, hinv.2.2.1, ord.mem_leftComponent]
  have hR : (afnPrefixState (M := M) pts dirs ord.edges i.1).part.classOf (ord.edges[i.1]).2 =
      ord.rightComponent i := by
    ext z
    rw [Partition.mem_classOf, hinv.2.2.1, ord.mem_rightComponent]
  have hdisj : (afnPrefixState (M := M) pts dirs ord.edges i.1).part.rel
      (ord.edges[i.1]).1 (ord.edges[i.1]).2 = false := by
    cases hr : (afnPrefixState (M := M) pts dirs ord.edges i.1).part.rel
        (ord.edges[i.1]).1 (ord.edges[i.1]).2
    · rfl
    · exfalso
      have h1 : (ord.edges[i.1]).2 ∈ ord.leftComponent i := by
        rw [← hL, Partition.mem_classOf]; exact hr
      have h2 : (ord.edges[i.1]).2 ∈ ord.rightComponent i :=
        (ord.mem_rightComponent i).mpr .rfl
      exact Finset.disjoint_left.mp (ord.disjoint_left_right hT i) h1 h2
  exact ⟨hL, hR, hdisj⟩

/-- Copy-locality of `afnPrefixState`: copy `c`'s AVL trees depend only on `dirs c`. -/
theorem afnPrefixState_trees_copy_local {d n K L M : ℕ} (hM : 1 ≤ M)
    (pts : Fin n → EuclideanSpace ℝ (Fin d))
    {dirs₁ dirs₂ : Fin K → Fin L → EuclideanSpace ℝ (Fin d)}
    {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (hT : T.IsTree) (ord : OrderedTreeEdges T w) {k : ℕ} (hk : k ≤ ord.edges.length)
    {c : Fin K} (hc : dirs₁ c = dirs₂ c) :
    ∀ S i, (afnPrefixState (M := M) pts dirs₁ ord.edges k).trees S c i =
      (afnPrefixState (M := M) pts dirs₂ ord.edges k).trees S c i := by
  induction k with
  | zero =>
    intro S i
    exact afnInit_trees_eq_of_eq pts hc S i
  | succ k ih =>
    have hk_lt : k < ord.edges.length := Nat.lt_of_succ_le hk
    have hinv₁ := afnPrefixState_inv (K := K) (L := L) hM pts dirs₁ hT ord (Nat.le_of_succ_le hk)
    have hinv₂ := afnPrefixState_inv (K := K) (L := L) hM pts dirs₂ hT ord (Nat.le_of_succ_le hk)
    have hpart : (afnPrefixState (M := M) pts dirs₁ ord.edges k).part =
        (afnPrefixState (M := M) pts dirs₂ ord.edges k).part := by
      ext a b
      exact Bool.eq_iff_iff.mpr ((hinv₁.2.2.1 a b).trans (hinv₂.2.2.1 a b).symm)
    intro S i
    simp only [afnPrefixState, List.getElem?_eq_getElem hk_lt]
    exact afnMerge_trees_eq_of_eq hpart (ih (Nat.le_of_succ_le hk))
      (ord.edges[k]).1 (ord.edges[k]).2 S i

/-- **Algorithm 3 (`algo:cw`, `main.tex` lines 855–874)**: computes approximate cut weights `ACW`
for every edge `i : Fin ord.edges.length` of `ord` by querying the dynamic partition AFN data
structure on the larger of the two cut components for every point `z` in the smaller component. -/
noncomputable def approxCutWeights {d n K L M : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d))
    (dirs : Fin K → Fin L → EuclideanSpace ℝ (Fin d))
    (α : ℝ) {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (ord : OrderedTreeEdges T w) (i : Fin ord.edges.length) : ℝ :=
  let st := afnPrefixState (M := M) pts dirs ord.edges i.1
  let e := ord.edges[i.1]
  let Sx := st.part.classOf e.1
  let Sy := st.part.classOf e.2
  if hle : Sx.card ≤ Sy.card then
    α * Sx.sup' (st.part.classOf_nonempty e.1)
      fun z ↦ Dist.dist (pts z) (pts (afnQuery st Sy e.2 (pts z)).1)
  else
    α * Sy.sup' (st.part.classOf_nonempty e.2)
      fun z ↦ Dist.dist (pts z) (pts (afnQuery st Sx e.1 (pts z)).1)

/-- Total number of `afnQuery` calls executed by Algorithm 3 (`algo:cw`). -/
noncomputable def approxCutWeightsQueries {d n K L M : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d))
    (dirs : Fin K → Fin L → EuclideanSpace ℝ (Fin d))
    {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (ord : OrderedTreeEdges T w) : ℕ :=
  ∑ i : Fin ord.edges.length,
    let st := afnPrefixState (M := M) pts dirs ord.edges i.1
    let e := ord.edges[i.1]
    min (st.part.classOf e.1).card (st.part.classOf e.2).card

/-- Total AVL node visits spent in `afnQuery` calls during Algorithm 3 (`algo:cw`). -/
noncomputable def approxCutWeightsQueryVisits {d n K L M : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d))
    (dirs : Fin K → Fin L → EuclideanSpace ℝ (Fin d))
    {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (ord : OrderedTreeEdges T w) : ℕ :=
  ∑ i : Fin ord.edges.length,
    let st := afnPrefixState (M := M) pts dirs ord.edges i.1
    let e := ord.edges[i.1]
    let Sx := st.part.classOf e.1
    let Sy := st.part.classOf e.2
    if Sx.card ≤ Sy.card then
      ∑ z ∈ Sx, (afnQuery st Sy e.2 (pts z)).2
    else
      ∑ z ∈ Sy, (afnQuery st Sx e.1 (pts z)).2

/-- Total AVL node visits spent in `afnMerge` calls during Algorithm 3 (`algo:cw`). -/
noncomputable def approxCutWeightsMergeVisits {d n K L M : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d))
    (dirs : Fin K → Fin L → EuclideanSpace ℝ (Fin d))
    {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (ord : OrderedTreeEdges T w) : ℕ :=
  ∑ i : Fin ord.edges.length,
    let st := afnPrefixState (M := M) pts dirs ord.edges i.1
    let e := ord.edges[i.1]
    (afnMerge st e.1 e.2).2

end AlgoCW

/-! ### Lemma 15, Lemma 16, and Theorem 2 (`thm:cw`) -/

section Lemma15And16

/-- Edge count of `ord : OrderedTreeEdges T w` for a tree `T` on `Fin n` satisfies
`ord.edges.length + 1 = n`. -/
theorem orderedTreeEdges_length_lt {n : ℕ}
    {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (hT : T.IsTree) (ord : OrderedTreeEdges T w) :
    ord.edges.length + 1 = n := by
  classical
  have hfin_eq : (ord.edges.map fun p ↦ s(p.1, p.2)).toFinset = T.edgeFinset := by
    ext e
    rw [List.mem_toFinset, List.mem_map, T.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ a b =>
      constructor
      · rintro ⟨p, hp, hsym⟩
        have hadj := ord.mem_edgeSet p hp
        rw [T.mem_edgeSet]
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact hadj.symm
      · intro he
        obtain ⟨p, hp, hsym⟩ := ord.complete (T.mem_edgeSet.mp he)
        exact ⟨p, hp, hsym.symm⟩
  have hlen : ord.edges.length = T.edgeFinset.card := by
    rw [← hfin_eq, List.toFinset_card_of_nodup ord.nodup_sym2, List.length_map]
  have hcard := hT.card_edgeFinset
  simp only [Fintype.card_fin] at hcard
  omega

/-- **Lemma 15 (`lemma:algocw-complexity`, `main.tex` lines 883–903)**: for any `n ≥ 2`, `α > 1`,
Euclidean configuration `pts`, spanning tree `T` with ordering `ord`, and any directions `dirs`,
Algorithm 3 (`approxCutWeights`) satisfies:
1. Total space at every step `k ≤ ord.edges.length`: `≤ K * L * n = Õ(n^{1+1/α²})`;
2. Total `afnQuery` calls: `≤ n * Nat.log 2 n`;
3. Total AVL query visits: `≤ n * Nat.log 2 n * (K * ((L + M) * (6 log₂(L + 1) + 4 log₂(M + 1))))`;
4. Total AVL merge visits: `≤ n * Nat.log 2 n * (K * L * (6 log₂(M + 2)))`;
5. Disjoint-set Tarjan Union-Find steps: `≤ (2 * ord.edges.length) * (5 * α(n) + 2)` with
   `ord.edges.length + 1 = n`. -/
theorem lemma_algocw_complexity {d n : ℕ} {α : ℝ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d))
    {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (hT : T.IsTree) (ord : OrderedTreeEdges T w)
    (dirs : Fin (afnNumCopies n) → Fin (afnNumDirs n α) → EuclideanSpace ℝ (Fin d)) :
    let K := afnNumCopies n
    let L := afnNumDirs n α
    let M := afnTopM n α
    (∀ k ≤ ord.edges.length,
      (afnPrefixState (M := M) pts dirs ord.edges k).totalNodes ≤ K * L * n) ∧
    approxCutWeightsQueries (M := M) pts dirs ord ≤ n * Nat.log 2 n ∧
    approxCutWeightsQueryVisits (M := M) pts dirs ord ≤
      n * Nat.log 2 n * (K * ((L + M) * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)))) ∧
    approxCutWeightsMergeVisits (M := M) pts dirs ord ≤
      n * Nat.log 2 n * (K * L * (6 * Nat.log 2 (M + 2))) ∧
    total id (UnionFind.run (UnionFind.init n) (algoCWDisjointSetClient ord.edges)).traces ≤
      (2 * ord.edges.length) * (5 * Nat.inverseAckermann n + 2) ∧
    ord.edges.length + 1 = n := by
  intro K L M
  have hM : 1 ≤ M := one_le_afnTopM n α
  have hdoub := sum_min_card_left_right_le hT ord
  -- 1. Space bound at every prefix step.
  have hspace : ∀ k ≤ ord.edges.length,
      (afnPrefixState (M := M) pts dirs ord.edges k).totalNodes ≤ K * L * n := fun k hk ↦
    (afnPrefixState_inv hM pts dirs hT ord hk).2.2.2.2
  -- 2. Total query count bound.
  have hqueries : approxCutWeightsQueries (M := M) pts dirs ord ≤ n * Nat.log 2 n := by
    unfold approxCutWeightsQueries
    have heq : (∑ i : Fin ord.edges.length,
        min ((afnPrefixState (M := M) pts dirs ord.edges i.1).part.classOf (ord.edges[i.1]).1).card
          ((afnPrefixState (M := M) pts dirs ord.edges i.1).part.classOf (ord.edges[i.1]).2).card) =
        ∑ i : Fin ord.edges.length,
          min (ord.leftComponent i).card (ord.rightComponent i).card := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc := afnPrefixState_classOf_eq (K := K) (L := L) hM pts dirs hT ord i
      rw [hc.1, hc.2.1]
    rw [heq]
    exact hdoub
  -- 3. Total AVL query visits bound.
  have hqvis : approxCutWeightsQueryVisits (M := M) pts dirs ord ≤
      n * Nat.log 2 n * (K * ((L + M) * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)))) := by
    unfold approxCutWeightsQueryVisits
    set Q := K * ((L + M) * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)))
    have hstep : ∀ i : Fin ord.edges.length,
        (let st := afnPrefixState (M := M) pts dirs ord.edges i.1
         let e := ord.edges[i.1]
         let Sx := st.part.classOf e.1
         let Sy := st.part.classOf e.2
         if Sx.card ≤ Sy.card then ∑ z ∈ Sx, (afnQuery st Sy e.2 (pts z)).2
         else ∑ z ∈ Sy, (afnQuery st Sx e.1 (pts z)).2) ≤
        min (ord.leftComponent i).card (ord.rightComponent i).card * Q := fun i ↦ by
      dsimp only
      have hinv := afnPrefixState_inv (K := K) (L := L) hM pts dirs hT ord (Nat.le_of_lt i.2)
      have hc := afnPrefixState_classOf_eq (K := K) (L := L) hM pts dirs hT ord i
      set st := afnPrefixState (M := M) pts dirs ord.edges i.1
      split_ifs with hle
      · calc ∑ z ∈ st.part.classOf (ord.edges[i.1]).1,
                (afnQuery st (st.part.classOf (ord.edges[i.1]).2) (ord.edges[i.1]).2 (pts z)).2
            ≤ ∑ _z ∈ st.part.classOf (ord.edges[i.1]).1, Q :=
              Finset.sum_le_sum fun z _ ↦
                (afnQuery_spec hinv.2.2.2.1 (Partition.classOf_mem_components _ _) _
                  (Partition.self_mem_classOf _ _) (pts z)).2.2
          _ = (st.part.classOf (ord.edges[i.1]).1).card * Q := by simp [Finset.sum_const]
          _ = min (ord.leftComponent i).card (ord.rightComponent i).card * Q := by
              rw [hc.1, hc.2.1] at hle; rw [hc.1, min_eq_left hle]
      · calc ∑ z ∈ st.part.classOf (ord.edges[i.1]).2,
                (afnQuery st (st.part.classOf (ord.edges[i.1]).1) (ord.edges[i.1]).1 (pts z)).2
            ≤ ∑ _z ∈ st.part.classOf (ord.edges[i.1]).2, Q :=
              Finset.sum_le_sum fun z _ ↦
                (afnQuery_spec hinv.2.2.2.1 (Partition.classOf_mem_components _ _) _
                  (Partition.self_mem_classOf _ _) (pts z)).2.2
          _ = (st.part.classOf (ord.edges[i.1]).2).card * Q := by simp [Finset.sum_const]
          _ = min (ord.leftComponent i).card (ord.rightComponent i).card * Q := by
              rw [hc.1, hc.2.1] at hle; rw [hc.2.1, min_eq_right (le_of_not_ge hle)]
    calc ∑ i : Fin ord.edges.length, _
        ≤ ∑ i : Fin ord.edges.length,
            min (ord.leftComponent i).card (ord.rightComponent i).card * Q :=
          Finset.sum_le_sum fun i _ ↦ hstep i
      _ = (∑ i : Fin ord.edges.length,
            min (ord.leftComponent i).card (ord.rightComponent i).card) * Q :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ n * Nat.log 2 n * Q := Nat.mul_le_mul_right Q hdoub
  -- 4. Total AVL merge visits bound.
  have hmvis : approxCutWeightsMergeVisits (M := M) pts dirs ord ≤
      n * Nat.log 2 n * (K * L * (6 * Nat.log 2 (M + 2))) := by
    unfold approxCutWeightsMergeVisits
    set B := K * L * (6 * Nat.log 2 (M + 2))
    have hstep : ∀ i : Fin ord.edges.length,
        (afnMerge (afnPrefixState (M := M) pts dirs ord.edges i.1)
          (ord.edges[i.1]).1 (ord.edges[i.1]).2).2 ≤
        min (ord.leftComponent i).card (ord.rightComponent i).card * B := fun i ↦ by
      have hinv := afnPrefixState_inv (K := K) (L := L) hM pts dirs hT ord (Nat.le_of_lt i.2)
      have hc := afnPrefixState_classOf_eq (K := K) (L := L) hM pts dirs hT ord i
      have hm := (afnMerge_spec hM hinv.2.2.2.1 hc.2.2).2.2.2.2.2
      rw [hc.1, hc.2.1] at hm
      calc (afnMerge _ _ _).2
          ≤ K * L * min (min (ord.leftComponent i).card (ord.rightComponent i).card) M *
              (6 * Nat.log 2 (M + 2)) := hm
        _ ≤ K * L * min (ord.leftComponent i).card (ord.rightComponent i).card *
              (6 * Nat.log 2 (M + 2)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (min_le_left _ _))
        _ = min (ord.leftComponent i).card (ord.rightComponent i).card * B := by
            dsimp only [B]; ring
    calc ∑ i : Fin ord.edges.length, _
        ≤ ∑ i : Fin ord.edges.length,
            min (ord.leftComponent i).card (ord.rightComponent i).card * B :=
          Finset.sum_le_sum fun i _ ↦ hstep i
      _ = (∑ i : Fin ord.edges.length,
            min (ord.leftComponent i).card (ord.rightComponent i).card) * B :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ n * Nat.log 2 n * B := Nat.mul_le_mul_right B hdoub
  -- 5. Tarjan Union-Find step bound.
  have huf : total id
      (UnionFind.run (UnionFind.init n) (algoCWDisjointSetClient ord.edges)).traces ≤
      (2 * ord.edges.length) * (5 * Nat.inverseAckermann n + 2) := by
    have hrun := (UnionFind.tarjan_run_correct (algoCWDisjointSetClient ord.edges)).2.2.2
    rw [runClient_algoCWDisjointSetClient_length] at hrun
    exact hrun
  exact ⟨hspace, hqueries, hqvis, hmvis, huf, orderedTreeEdges_length_lt hT ord⟩

/-- **Lemma 16 (`lemma:algocw-correct`, `main.tex` lines 910–935)**: for any `n ≥ 2`, `α > 1`,
injective Euclidean configuration `pts`, spanning tree `T` on `Fin n`, and non-decreasing edge
ordering `ord`, Algorithm 3 (`approxCutWeights`) fails to produce an `α`-approximation of
`ord.cutWeight` with probability at most `1 / n` (for all `n ≥ 2`, since `Nat.log 2 n ≤ n` implies
`(n * Nat.log 2 n) / n³ ≤ 1 / n`). -/
theorem lemma_algocw_correct {d n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 1 < α)
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (hpts : Function.Injective pts)
    {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (hT : T.IsTree) (ord : OrderedTreeEdges T w) :
    let _ : MetricSpace (Fin n) := MetricSpace.induced pts hpts inferInstance
    let K := afnNumCopies n
    let L := afnNumDirs n α
    let M := afnTopM n α
    let μ : Measure (Fin K → Fin L → EuclideanSpace ℝ (Fin d)) :=
      Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin L ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
    μ.real {dirs | ¬ IsApproxCutWeight α ord.cutWeight
        (approxCutWeights (M := M) pts dirs α ord)} ≤
      (n : ℝ)⁻¹ := by
  classical
  intro _ K L M μ
  have hM : 1 ≤ M := one_le_afnTopM n α
  -- Deterministic query parameters `(small i, large i, defLarge i)` per tree edge `i`.
  let qSmall : Fin ord.edges.length → Finset (Fin n) := fun i ↦
    if (ord.leftComponent i).card ≤ (ord.rightComponent i).card then ord.leftComponent i
    else ord.rightComponent i
  let qLarge : Fin ord.edges.length → Finset (Fin n) := fun i ↦
    if (ord.leftComponent i).card ≤ (ord.rightComponent i).card then ord.rightComponent i
    else ord.leftComponent i
  let qDef : Fin ord.edges.length → Fin n := fun i ↦
    if (ord.leftComponent i).card ≤ (ord.rightComponent i).card then (ord.edges[i.1]).2
    else (ord.edges[i.1]).1
  let BadQuery : (i : Fin ord.edges.length) → Fin n →
      Set (Fin K → Fin L → EuclideanSpace ℝ (Fin d)) := fun i z ↦
    {dirs | ¬ IsApproxFarthestNeighbor α ((qLarge i).image pts) (pts z)
      (pts (afnQuery (afnPrefixState (M := M) pts dirs ord.edges i.1)
        (qLarge i) (qDef i) (pts z)).1)}
  -- Deterministic reduction: if every AFN query succeeds, `approxCutWeights` is an `α`-approx.
  have hsub : {dirs : Fin K → Fin L → EuclideanSpace ℝ (Fin d) |
      ¬ IsApproxCutWeight α ord.cutWeight (approxCutWeights (M := M) pts dirs α ord)} ⊆
      ⋃ i : Fin ord.edges.length, ⋃ z ∈ qSmall i, BadQuery i z := by
    intro dirs hfail
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    apply hfail
    rw [isApproxCutWeight_iff]
    intro i
    constructor
    · -- Lower bound: `ord.cutWeight i ≤ approxCutWeights pts dirs α ord i`.
      have hc := afnPrefixState_classOf_eq (K := K) (L := L) hM pts dirs hT ord i
      obtain ⟨x, hxL, y, hyR, hcw_eq⟩ := ord.exists_mem_cutWeight_eq i
      rw [hcw_eq]
      unfold approxCutWeights
      dsimp only
      simp only [hc.1, hc.2.1]
      split_ifs with hle
      · have hx_sm : x ∈ qSmall i := by simp only [qSmall, hle, ↓reduceIte]; exact hxL
        have hgood := isApproxFarthestNeighbor_iff.mp (by
          have := hnot i x hx_sm
          simpa only [BadQuery, Set.mem_ofPred_eq, not_not, qLarge, qDef, hle, ↓reduceIte]
            using this)
        have h1 := hgood.2 (pts y) (Finset.mem_image_of_mem pts hyR)
        have h2 : Dist.dist (pts x) (pts (afnQuery (afnPrefixState (M := M) pts dirs ord.edges i.1)
            (ord.rightComponent i) (ord.edges[i.1]).2 (pts x)).1) ≤
            (ord.leftComponent i).sup' _ fun z ↦
              Dist.dist (pts z) (pts (afnQuery (afnPrefixState (M := M) pts dirs ord.edges i.1)
                (ord.rightComponent i) (ord.edges[i.1]).2 (pts z)).1) :=
          Finset.le_sup' (f := fun z ↦ Dist.dist (pts z)
            (pts (afnQuery (afnPrefixState (M := M) pts dirs ord.edges i.1)
              (ord.rightComponent i) (ord.edges[i.1]).2 (pts z)).1)) hxL
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
      · have hy_sm : y ∈ qSmall i := by simp only [qSmall, hle, ↓reduceIte]; exact hyR
        have hgood := isApproxFarthestNeighbor_iff.mp (by
          have := hnot i y hy_sm
          simpa only [BadQuery, Set.mem_ofPred_eq, not_not, qLarge, qDef, hle, ↓reduceIte]
            using this)
        have h1 : Dist.dist x y ≤ α * Dist.dist (pts y)
            (pts (afnQuery (afnPrefixState (M := M) pts dirs ord.edges i.1)
              (ord.leftComponent i) (ord.edges[i.1]).1 (pts y)).1) := by
          rw [show Dist.dist x y = Dist.dist (pts y) (pts x) from dist_comm (pts x) (pts y)]
          exact hgood.2 (pts x) (Finset.mem_image_of_mem pts hxL)
        have h2 : Dist.dist (pts y) (pts (afnQuery (afnPrefixState (M := M) pts dirs ord.edges i.1)
            (ord.leftComponent i) (ord.edges[i.1]).1 (pts y)).1) ≤
            (ord.rightComponent i).sup' _ fun z ↦
              Dist.dist (pts z) (pts (afnQuery (afnPrefixState (M := M) pts dirs ord.edges i.1)
                (ord.leftComponent i) (ord.edges[i.1]).1 (pts z)).1) :=
          Finset.le_sup' (f := fun z ↦ Dist.dist (pts z)
            (pts (afnQuery (afnPrefixState (M := M) pts dirs ord.edges i.1)
              (ord.leftComponent i) (ord.edges[i.1]).1 (pts z)).1)) hyR
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
    · -- Upper bound: `approxCutWeights pts dirs α ord i ≤ α * ord.cutWeight i`.
      have hinv := afnPrefixState_inv (K := K) (L := L) hM pts dirs hT ord (Nat.le_of_lt i.2)
      have hc := afnPrefixState_classOf_eq (K := K) (L := L) hM pts dirs hT ord i
      unfold approxCutWeights
      dsimp only
      simp only [hc.1, hc.2.1]
      split_ifs with hle
      · refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        refine Finset.sup'_le _ _ fun z hz ↦ ?_
        have hmemR : (afnQuery (afnPrefixState (M := M) pts dirs ord.edges i.1)
            (ord.rightComponent i) (ord.edges[i.1]).2 (pts z)).1 ∈ ord.rightComponent i := by
          have hspec := afnQuery_spec hinv.2.2.2.1
            (hc.2.1 ▸ Partition.classOf_mem_components _ (ord.edges[i.1]).2)
            (ord.edges[i.1]).2 ((ord.mem_rightComponent i).mpr .rfl) (pts z)
          exact hspec.1
        exact ord.dist_le_cutWeight i hz hmemR
      · refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        refine Finset.sup'_le _ _ fun z hz ↦ ?_
        have hmemL : (afnQuery (afnPrefixState (M := M) pts dirs ord.edges i.1)
            (ord.leftComponent i) (ord.edges[i.1]).1 (pts z)).1 ∈ ord.leftComponent i := by
          have hspec := afnQuery_spec hinv.2.2.2.1
            (hc.1 ▸ Partition.classOf_mem_components _ (ord.edges[i.1]).1)
            (ord.edges[i.1]).1 ((ord.mem_leftComponent i).mpr .rfl) (pts z)
          exact hspec.1
        rw [_root_.dist_comm]
        exact ord.dist_le_cutWeight i hmemL hz
  -- Per-query failure probability `≤ 1 / n³` via `afnQuery_fail_le`.
  have hsingle : ∀ (i : Fin ord.edges.length) (z : Fin n),
      μ (BadQuery i z) ≤ ENNReal.ofReal (((n : ℝ) ^ 3)⁻¹) := fun i z ↦ by
    have hdef : qDef i ∈ qLarge i := by
      dsimp only [qDef, qLarge]
      split_ifs
      · exact (ord.mem_rightComponent i).mpr .rfl
      · exact (ord.mem_leftComponent i).mpr .rfl
    have hne : (qLarge i).Nonempty := ⟨qDef i, hdef⟩
    have hcomp : ∀ dirs : Fin K → Fin L → EuclideanSpace ℝ (Fin d),
        qLarge i ∈ (afnPrefixState (M := M) pts dirs ord.edges i.1).part.components := fun dirs ↦ by
      have hc := afnPrefixState_classOf_eq (K := K) (L := L) hM pts dirs hT ord i
      dsimp only [qLarge]
      split_ifs
      · rw [← hc.2.1]; exact Partition.classOf_mem_components _ _
      · rw [← hc.1]; exact Partition.classOf_mem_components _ _
    have hindep : ∀ c : Fin K,
        ∃ f : (Fin L → EuclideanSpace ℝ (Fin d)) → Fin L → AVLTree (ScoredPoint n),
          (∀ a j, IsTopM M ((qLarge i).image fun p ↦ toLex (⟪a j, pts p⟫, p)) (f a j)) ∧
          ∀ dirs j, (afnPrefixState (M := M) pts dirs ord.edges i.1).trees (qLarge i) c j =
            f (dirs c) j := fun c ↦ by
      refine ⟨fun a j ↦
          (afnPrefixState (M := M) pts (fun _ ↦ a) ord.edges i.1).trees (qLarge i) c j,
        fun a j ↦ by
          have hinv_a := afnPrefixState_inv (K := K) (L := L) hM pts (fun _ ↦ a) hT ord
            (Nat.le_of_lt i.2)
          have htop := hinv_a.2.2.2.1.isTopM (hcomp (fun _ ↦ a)) c j
          rw [hinv_a.1, hinv_a.2.1] at htop
          exact htop,
        fun dirs j ↦ afnPrefixState_trees_copy_local hM pts (dirs₁ := dirs)
          (dirs₂ := fun _ ↦ dirs c) hT ord (Nat.le_of_lt i.2) rfl (qLarge i) j⟩
    have hfail := afnQuery_fail_le hn hα pts (qLarge i) hne (qDef i) hdef (pts z)
      (fun dirs ↦ afnPrefixState (M := M) pts dirs ord.edges i.1)
      (fun dirs ↦ (afnPrefixState_inv hM pts dirs hT ord (Nat.le_of_lt i.2)).1)
      (fun dirs ↦ (afnPrefixState_inv hM pts dirs hT ord (Nat.le_of_lt i.2)).2.1)
      (fun dirs ↦ (afnPrefixState_inv hM pts dirs hT ord (Nat.le_of_lt i.2)).2.2.2.1)
      hcomp hindep
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (BadQuery i z))]
    exact ENNReal.ofReal_le_ofReal hfail
  -- Union bound over `∑ i, (qSmall i).card ≤ n * Nat.log 2 n ≤ n ^ 2` queries.
  have hsum_small : ∑ i : Fin ord.edges.length, (qSmall i).card ≤ n * Nat.log 2 n := by
    have heq : ∀ i : Fin ord.edges.length,
        (qSmall i).card = min (ord.leftComponent i).card (ord.rightComponent i).card := fun i ↦ by
      dsimp only [qSmall]
      split_ifs with h
      · exact (min_eq_left h).symm
      · exact (min_eq_right (le_of_not_ge h)).symm
    simp_rw [heq]
    exact sum_min_card_left_right_le hT ord
  have hlog_le_n : Nat.log 2 n ≤ n := by
    have h1 : Nat.log 2 n < 2 ^ Nat.log 2 n := Nat.lt_two_pow_self
    have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    omega
  have hcard_le_sq : ∑ i : Fin ord.edges.length, (qSmall i).card ≤ n ^ 2 := by
    calc ∑ i : Fin ord.edges.length, (qSmall i).card
        ≤ n * Nat.log 2 n := hsum_small
      _ ≤ n * n := Nat.mul_le_mul_left n hlog_le_n
      _ = n ^ 2 := (sq n).symm
  have hmeas_le : μ {dirs | ¬ IsApproxCutWeight α ord.cutWeight
      (approxCutWeights (M := M) pts dirs α ord)} ≤ ENNReal.ofReal ((n : ℝ)⁻¹) := by
    calc μ _ ≤ μ (⋃ i : Fin ord.edges.length, ⋃ z ∈ qSmall i, BadQuery i z) := measure_mono hsub
      _ ≤ ∑ i : Fin ord.edges.length, μ (⋃ z ∈ qSmall i, BadQuery i z) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ i : Fin ord.edges.length, ∑ z ∈ qSmall i, μ (BadQuery i z) :=
          Finset.sum_le_sum fun i _ ↦ measure_biUnion_finset_le _ _
      _ ≤ ∑ i : Fin ord.edges.length, ∑ _z ∈ qSmall i, ENNReal.ofReal (((n : ℝ) ^ 3)⁻¹) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun z _ ↦ hsingle i z
      _ = ((∑ i : Fin ord.edges.length, (qSmall i).card : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal (((n : ℝ) ^ 3)⁻¹) := by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
      _ ≤ ((n ^ 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (((n : ℝ) ^ 3)⁻¹) := by gcongr
      _ = ENNReal.ofReal ((n : ℝ)⁻¹) := by
          rw [← ENNReal.ofReal_natCast (n ^ 2), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          push_cast
          field_simp [(by positivity : (n : ℝ) ≠ 0)]
  rw [Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Theorem 2 (`thm:cw`, `main.tex` lines 537–540)**: for any `α > 1`, `d : ℕ`, `n ≥ 2`,
injective Euclidean configuration `pts : Fin n → EuclideanSpace ℝ (Fin d)`, spanning tree `T` on
`Fin n`, and non-decreasing edge ordering `ord`, Algorithm 3 (`approxCutWeights`) computes an
`α`-approximation of the cut weights `ord.cutWeight` with probability at least `1 - 1 / n` using
`Õ(n^{1+1/α²})` space (`≤ K * L * n` AVL nodes), `≤ n * log₂ n` AFN queries, `Õ(n^{1+1/α²})` AVL
query and merge visits, and `≤ (2 * |E(T)|) * (5 * α(n) + 2)` Tarjan Union-Find steps. -/
theorem thm_cw {d n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 1 < α)
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (hpts : Function.Injective pts)
    {T : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (hT : T.IsTree) (ord : OrderedTreeEdges T w) :
    let _ : MetricSpace (Fin n) := MetricSpace.induced pts hpts inferInstance
    let K := afnNumCopies n
    let L := afnNumDirs n α
    let M := afnTopM n α
    let μ : Measure (Fin K → Fin L → EuclideanSpace ℝ (Fin d)) :=
      Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin L ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
    ((L : ℝ) ≤ Real.log 4 * Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.log n) + α) *
      (n : ℝ) ^ (1 / α ^ 2) + 1) ∧
    (M = 4 * L + 1) ∧
    ((K : ℝ) ≤ 3 * Real.log n / Real.log 2 + 1) ∧
    (∀ dirs : Fin K → Fin L → EuclideanSpace ℝ (Fin d),
      (∀ k ≤ ord.edges.length,
        (afnPrefixState (M := M) pts dirs ord.edges k).totalNodes ≤ K * L * n) ∧
      approxCutWeightsQueries (M := M) pts dirs ord ≤ n * Nat.log 2 n ∧
      approxCutWeightsQueryVisits (M := M) pts dirs ord ≤
        n * Nat.log 2 n * (K * ((L + M) * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)))) ∧
      approxCutWeightsMergeVisits (M := M) pts dirs ord ≤
        n * Nat.log 2 n * (K * L * (6 * Nat.log 2 (M + 2)))) ∧
    total id (UnionFind.run (UnionFind.init n) (algoCWDisjointSetClient ord.edges)).traces ≤
      (2 * ord.edges.length) * (5 * Nat.inverseAckermann n + 2) ∧
    ord.edges.length + 1 = n ∧
    μ.real {dirs | ¬ IsApproxCutWeight α ord.cutWeight
        (approxCutWeights (M := M) pts dirs α ord)} ≤
      (n : ℝ)⁻¹ := by
  intro _ K L M μ
  have hcomp0 := lemma_algocw_complexity (α := α) pts hT ord (fun _ _ ↦ 0)
  refine ⟨afnNumDirs_le hn hα, afnTopM_eq n α, afnNumCopies_le (by omega),
    fun dirs ↦ by
      have hc := lemma_algocw_complexity (α := α) pts hT ord dirs
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩,
    hcomp0.2.2.2.2.1, hcomp0.2.2.2.2.2,
    lemma_algocw_correct hn hα pts hpts hT ord⟩

end Lemma15And16

end Papers.arxiv_2503_13409
