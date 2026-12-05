module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Yu, Jiabao Jin, Xiaoyao Zhong, Peng
   Cheng, Lei Chen, Zhitao Shen, Jingkuan Song, Hengtao Shen, Xuemin Lin, "Approximate Nearest
   Neighbor Search of Large Scale Vectors on Distributed Storage", arXiv:2510.17326,
   https://arxiv.org/abs/2510.17326. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17326.Construction

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph Search, Adaptive Partition Probe (APP), and Asynchronous Query

This module formalizes the search algorithms, geometric early-stopping criteria, and
non-vacuity witnesses from Sections 3.2 and 5 of
*Approximate Nearest Neighbor Search of Large Scale Vectors on Distributed Storage*
(`arXiv:2510.17326`):

- Section 3.2 & Algorithm 1 (`algo:greedy_search`, `main.tex:434-452`): greedy beam search on
  a proximity graph, proving finite termination (`≤ |X|` expansions), heap-size invariant,
  monotone best-candidate distance, local optimality in `G`, and exactness on the complete graph.
- Section 5.1 (`main.tex:936-975`): Adaptive Partition Probe (APP) sphere-overlap equivalence
  (`closedBall c₂ r₂ ∩ closedBall q (dist q c₁ + r₁) ≠ ∅ ↔ dist q c₂ ≤ dist q c₁ + r₁ + r₂`),
  soundness of pruning for exact `1`-NN and `k`-NN retrieval, conservativity of the scale
  factor `ρ ≥ 1`, plus a counterexample under literal squared Euclidean distance `δ` and its
  sharp squared-distance repair.
- Section 5.2 & Algorithm 5 (`algo:search`, `main.tex:977-1038`): asynchronous index search
  state invariants, termination bound (`≤ |Xa|` iterations), and a note on the literal
  pseudocode typo `δ(v*, p*)` in `main.tex:1023`.
- Intended-domain joint non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` simultaneously
  inhabiting PG, PAG, NNS/ANNS/k-NN, `Recall@k`, RNG occlusion, DRS promotion, and APP pruning.

## Main definitions

- `keepClosest`, `GreedyState`, `greedyInit`, `greedyStep`, `greedySearch`,
  `greedySearchResult`: Algorithm 1 (Greedy Search on Graph).
- `AsyncSearchState`, `asyncSearchInit`, `asyncSearchStep`, `asyncSearch`: Algorithm 5
  (Asynchronous Search On Index).

## Main results

- `greedySearch_terminates`, `greedySearch_local_optimum`, `greedySearch_exact_on_complete`:
  termination, local optimality, and completeness of Algorithm 1.
- `app_partition_subset_query_ball`, `app_closedBall_inter_nonempty_iff`,
  `app_pruning_strict_dominance`, `app_pruning_excludes_nearest_neighbor`,
  `app_pruning_excludes_k_nearest_neighbors`, `app_scaled_pruning_sound`: geometric early
  stopping in Euclidean metric (`main.tex:950-967`).
- `app_sqDist_additive_pruning_counterexample`, `app_sqDist_exact_pruning_sound`,
  `app_sqDist_cauchy_schwarz_pruning_sound`: squared-distance formalization note and repairs.
- `asyncSearch_invariants`, `asyncSearch_terminates`,
  `algo_5_break_condition_typo_counterexample`: Algorithm 5 verification.
- `dsann_joint_nonvacuity_witness`: non-degenerate `2D` joint witness across all definitions.
-/

public section

namespace Papers.arxiv_2510_17326

/-! ### Algorithm 1: Greedy Search on Graph (`algo:greedy_search`, `main.tex:434-452`) -/

section GreedySearch

variable {d : ℕ}

/-- Evict one farthest element from `S` with respect to query `xq`. -/
private noncomputable def dropFarthest {X : Finset (EuclideanSpace ℝ (Fin d))}
    (xq : EuclideanSpace ℝ (Fin d)) (S : Finset X) : Finset X := by
  classical
  exact if h : S.Nonempty then
    S.erase (S.exists_max_image (fun v : X ↦ sqEuclideanDist v.1 xq) h).choose
  else ∅

private theorem dropFarthest_subset {X : Finset (EuclideanSpace ℝ (Fin d))}
    (xq : EuclideanSpace ℝ (Fin d)) (S : Finset X) :
    dropFarthest xq S ⊆ S := by
  classical
  unfold dropFarthest
  split_ifs with h
  · exact Finset.erase_subset _ S
  · exact Finset.empty_subset S

private theorem dropFarthest_card {X : Finset (EuclideanSpace ℝ (Fin d))}
    (xq : EuclideanSpace ℝ (Fin d)) (S : Finset X) :
    (dropFarthest xq S).card = S.card - 1 := by
  classical
  unfold dropFarthest
  split_ifs with h
  · exact Finset.card_erase_of_mem
      (S.exists_max_image (fun v : X ↦ sqEuclideanDist v.1 xq) h).choose_spec.1
  · have h0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
    simp [h0]

private theorem dropFarthest_preserves_min {X : Finset (EuclideanSpace ℝ (Fin d))}
    (xq : EuclideanSpace ℝ (Fin d)) {S : Finset X} (hcard : 2 ≤ S.card)
    {v : X} (hv : v ∈ S) :
    ∃ w ∈ dropFarthest xq S, sqEuclideanDist w.1 xq ≤ sqEuclideanDist v.1 xq := by
  classical
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hDropNe : (dropFarthest xq S).Nonempty := by
    rw [← Finset.card_pos, dropFarthest_card]
    omega
  by_cases hvIn : v ∈ dropFarthest xq S
  · exact ⟨v, hvIn, le_rfl⟩
  · obtain ⟨w, hwIn⟩ := hDropNe
    have hwS : w ∈ S := dropFarthest_subset xq S hwIn
    unfold dropFarthest at hvIn
    simp only [hne, ↓reduceDIte] at hvIn
    have hvEq : v = (S.exists_max_image (fun u : X ↦ sqEuclideanDist u.1 xq) hne).choose := by
      by_contra hne'
      exact hvIn (Finset.mem_erase.mpr ⟨hne', hv⟩)
    have hmax := (S.exists_max_image (fun u : X ↦ sqEuclideanDist u.1 xq) hne).choose_spec.2
    rw [← hvEq] at hmax
    exact ⟨w, hwIn, hmax w hwS⟩

private theorem dropFarthest_iterate_spec {X : Finset (EuclideanSpace ℝ (Fin d))}
    (xq : EuclideanSpace ℝ (Fin d)) :
    ∀ (k : ℕ) (S : Finset X),
      (dropFarthest xq)^[k] S ⊆ S ∧
      ((dropFarthest xq)^[k] S).card = S.card - k ∧
      (k < S.card → ∀ v ∈ S,
        ∃ w ∈ (dropFarthest xq)^[k] S, sqEuclideanDist w.1 xq ≤ sqEuclideanDist v.1 xq)
  | 0, S => by
    refine ⟨Finset.Subset.refl S, by simp, fun _ v hv ↦ ⟨v, hv, le_rfl⟩⟩
  | k + 1, S => by
    rw [Function.iterate_succ_apply']
    obtain ⟨hSub, hCard, hMin⟩ := dropFarthest_iterate_spec xq k S
    refine ⟨(dropFarthest_subset xq _).trans hSub, ?_, ?_⟩
    · rw [dropFarthest_card, hCard]
      omega
    · intro hlt v hv
      obtain ⟨u, huIn, huLe⟩ := hMin (by omega) v hv
      have hcard2 : 2 ≤ ((dropFarthest xq)^[k] S).card := by omega
      obtain ⟨w, hwIn, hwLe⟩ := dropFarthest_preserves_min xq hcard2 huIn
      exact ⟨w, hwIn, hwLe.trans huLe⟩

/-- Retain the `min L S.card` closest vertices to query `xq` from candidate set `S`
(modeling the size-`L` max-heap candidate set `C` in Algorithm 1, `main.tex:439, 446, 449`). -/
noncomputable def keepClosest {X : Finset (EuclideanSpace ℝ (Fin d))}
    (xq : EuclideanSpace ℝ (Fin d)) (L : ℕ) (S : Finset X) : Finset X :=
  (dropFarthest xq)^[S.card - L] S

/-- `keepClosest` always returns a subset of `S`. -/
theorem keepClosest_subset {X : Finset (EuclideanSpace ℝ (Fin d))}
    (xq : EuclideanSpace ℝ (Fin d)) (L : ℕ) (S : Finset X) :
    keepClosest xq L S ⊆ S :=
  (dropFarthest_iterate_spec xq (S.card - L) S).1

/-- `keepClosest xq L S` has cardinality `min L S.card`. -/
theorem keepClosest_card {X : Finset (EuclideanSpace ℝ (Fin d))}
    (xq : EuclideanSpace ℝ (Fin d)) (L : ℕ) (S : Finset X) :
    (keepClosest xq L S).card = min L S.card := by
  unfold keepClosest
  rw [(dropFarthest_iterate_spec xq (S.card - L) S).2.1]
  omega

/-- If `1 ≤ L` and `S` is nonempty, `keepClosest xq L S` is nonempty. -/
theorem keepClosest_nonempty {X : Finset (EuclideanSpace ℝ (Fin d))}
    (xq : EuclideanSpace ℝ (Fin d)) {L : ℕ} (hL : 1 ≤ L) {S : Finset X} (hS : S.Nonempty) :
    (keepClosest xq L S).Nonempty := by
  rw [← Finset.card_pos, keepClosest_card]
  have hScard : 1 ≤ S.card := Finset.card_pos.mpr hS
  omega

/-- If `1 ≤ L`, for every `v ∈ S`, `keepClosest xq L S` retains some vertex `w` at least as
close to `xq` as `v`. -/
theorem keepClosest_exists_le {X : Finset (EuclideanSpace ℝ (Fin d))}
    (xq : EuclideanSpace ℝ (Fin d)) {L : ℕ} (hL : 1 ≤ L) {S : Finset X}
    {v : X} (hv : v ∈ S) :
    ∃ w ∈ keepClosest xq L S, sqEuclideanDist w.1 xq ≤ sqEuclideanDist v.1 xq := by
  have hlt : S.card - L < S.card := by
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  exact (dropFarthest_iterate_spec xq (S.card - L) S).2.2 hlt v hv

/-- State of Algorithm 1 (Greedy Search on Graph, `algo:greedy_search`, `main.tex:434-452`):
current candidate heap `cand` and set `expanded` of already-expanded vertices. -/
@[ext]
structure GreedyState (X : Finset (EuclideanSpace ℝ (Fin d))) where
  /-- Current candidate set `C` (max-heap of size at most `L`). -/
  cand : Finset X
  /-- Vertices already expanded during the search loop. -/
  expanded : Finset X

/-- Initial state of Algorithm 1 (`main.tex:439-440`): `C = {s}`, `expanded = ∅`. -/
def greedyInit {X : Finset (EuclideanSpace ℝ (Fin d))} (s : X) : GreedyState X where
  cand := {s}
  expanded := ∅

/-- Single iteration of the `while` loop in Algorithm 1 (`main.tex:442-447`):
if `C \ expanded` is nonempty, expand its closest vertex `c` to `xq` and insert its neighbors
into `C`, keeping at most `L` closest candidates. -/
noncomputable def greedyStep {X : Finset (EuclideanSpace ℝ (Fin d))}
    (G : SimpleGraph X) (xq : EuclideanSpace ℝ (Fin d)) (L : ℕ)
    (st : GreedyState X) : GreedyState X := by
  classical
  exact if h : (st.cand \ st.expanded).Nonempty then
    let c := ((st.cand \ st.expanded).exists_min_image
      (fun v : X ↦ sqEuclideanDist v.1 xq) h).choose
    let nbrs := Finset.univ.filter (fun v : X ↦ G.Adj c v)
    { cand := keepClosest xq L (st.cand ∪ nbrs)
      expanded := insert c st.expanded }
  else st

/-- Execute Algorithm 1 (`algo:greedy_search`) for `|X|` iterations from entry point `s`. -/
noncomputable def greedySearch {X : Finset (EuclideanSpace ℝ (Fin d))}
    (G : SimpleGraph X) (xq : EuclideanSpace ℝ (Fin d)) (L : ℕ) (s : X) : GreedyState X :=
  (greedyStep G xq L)^[X.card] (greedyInit s)

/-- Final returned `K` nearest candidates from Algorithm 1 (`main.tex:449`). -/
noncomputable def greedySearchResult {X : Finset (EuclideanSpace ℝ (Fin d))}
    (G : SimpleGraph X) (xq : EuclideanSpace ℝ (Fin d)) (L K : ℕ) (s : X) : Finset X :=
  keepClosest xq K (greedySearch G xq L s).cand

/-- Expanded sets grow monotonically along `greedyStep`. -/
theorem greedyStep_expanded_subset {X : Finset (EuclideanSpace ℝ (Fin d))}
    (G : SimpleGraph X) (xq : EuclideanSpace ℝ (Fin d)) (L : ℕ) (st : GreedyState X) :
    st.expanded ⊆ (greedyStep G xq L st).expanded := by
  classical
  unfold greedyStep
  split_ifs with h
  · exact Finset.subset_insert _ st.expanded
  · exact Finset.Subset.refl _

/-- Whenever unexpanded candidates remain, `greedyStep` strictly increases `expanded.card` by 1. -/
theorem greedyStep_expanded_card_succ {X : Finset (EuclideanSpace ℝ (Fin d))}
    (G : SimpleGraph X) (xq : EuclideanSpace ℝ (Fin d)) (L : ℕ) {st : GreedyState X}
    (h : (st.cand \ st.expanded).Nonempty) :
    (greedyStep G xq L st).expanded.card = st.expanded.card + 1 := by
  classical
  unfold greedyStep
  simp only [h, ↓reduceDIte]
  have hcMem := ((st.cand \ st.expanded).exists_min_image
    (fun v : X ↦ sqEuclideanDist v.1 xq) h).choose_spec.1
  have hcNotExp :
      ((st.cand \ st.expanded).exists_min_image
        (fun v : X ↦ sqEuclideanDist v.1 xq) h).choose ∉ st.expanded :=
    (Finset.mem_sdiff.mp hcMem).2
  exact Finset.card_insert_of_notMem hcNotExp

/-- Once `st.cand ⊆ st.expanded`, `greedyStep` is a fixed point. -/
theorem greedyStep_of_subset {X : Finset (EuclideanSpace ℝ (Fin d))}
    (G : SimpleGraph X) (xq : EuclideanSpace ℝ (Fin d)) (L : ℕ) {st : GreedyState X}
    (h : st.cand ⊆ st.expanded) :
    greedyStep G xq L st = st := by
  classical
  unfold greedyStep
  have hempty : ¬ (st.cand \ st.expanded).Nonempty := by
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset]
    exact h
  simp only [hempty, ↓reduceDIte]

private theorem greedyStep_iterate_expanded_or_done {X : Finset (EuclideanSpace ℝ (Fin d))}
    (G : SimpleGraph X) (xq : EuclideanSpace ℝ (Fin d)) (L : ℕ) (s : X) :
    ∀ k : ℕ,
      let st := (greedyStep G xq L)^[k] (greedyInit s)
      st.cand ⊆ st.expanded ∨ k ≤ st.expanded.card
  | 0 => Or.inr (Nat.zero_le _)
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    rcases greedyStep_iterate_expanded_or_done G xq L s k with hDone | hCard
    · rw [greedyStep_of_subset G xq L hDone]
      exact Or.inl hDone
    · by_cases hSub : ((greedyStep G xq L)^[k] (greedyInit s)).cand ⊆
          ((greedyStep G xq L)^[k] (greedyInit s)).expanded
      · rw [greedyStep_of_subset G xq L hSub]
        exact Or.inl hSub
      · have hne : (((greedyStep G xq L)^[k] (greedyInit s)).cand \
            ((greedyStep G xq L)^[k] (greedyInit s)).expanded).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
          exact hSub
        right
        rw [greedyStep_expanded_card_succ G xq L hne]
        omega

/-- **Termination of Algorithm 1** (`algo:greedy_search`, `main.tex:442-447`):
after at most `|X|` iterations, no unexpanded candidates remain (`cand ⊆ expanded`). -/
theorem greedySearch_terminates {X : Finset (EuclideanSpace ℝ (Fin d))}
    (G : SimpleGraph X) (xq : EuclideanSpace ℝ (Fin d)) (L : ℕ) (s : X) :
    (greedySearch G xq L s).cand ⊆ (greedySearch G xq L s).expanded := by
  rcases greedyStep_iterate_expanded_or_done G xq L s X.card with hDone | hCard
  · exact hDone
  · have hUniv : (greedySearch G xq L s).expanded = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hLe : (greedySearch G xq L s).expanded.card ≤ Fintype.card X :=
        Finset.card_le_univ _
      have hCardX : Fintype.card X = X.card := Fintype.card_coe X
      unfold greedySearch at hLe ⊢
      omega
    rw [hUniv]
    exact Finset.subset_univ _

/-- Candidate-heap size and nonemptiness invariants of Algorithm 1 for `1 ≤ L`. -/
theorem greedySearch_cand_invariants {X : Finset (EuclideanSpace ℝ (Fin d))}
    (G : SimpleGraph X) (xq : EuclideanSpace ℝ (Fin d)) {L : ℕ} (hL : 1 ≤ L) (s : X) :
    (greedySearch G xq L s).cand.card ≤ L ∧ (greedySearch G xq L s).cand.Nonempty := by
  have hStep : ∀ k : ℕ,
      (((greedyStep G xq L)^[k] (greedyInit s)).cand.card ≤ L ∧
        ((greedyStep G xq L)^[k] (greedyInit s)).cand.Nonempty) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ⟨s, Finset.mem_singleton_self s⟩⟩
      simp only [Function.iterate_zero, id_eq, greedyInit, Finset.card_singleton]
      exact hL
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      classical
      unfold greedyStep
      split_ifs with h
      · refine ⟨?_, ?_⟩
        · rw [keepClosest_card]
          exact min_le_left _ _
        · exact keepClosest_nonempty xq hL (ih.2.mono Finset.subset_union_left)
      · exact ih
  exact hStep X.card

/-- Monotonicity of the best candidate distance along a single step of Algorithm 1 (`1 ≤ L`). -/
theorem greedyStep_best_dist_antitone {X : Finset (EuclideanSpace ℝ (Fin d))}
    (G : SimpleGraph X) (xq : EuclideanSpace ℝ (Fin d)) {L : ℕ} (hL : 1 ≤ L)
    (st : GreedyState X) {v : X} (hv : v ∈ st.cand) :
    ∃ w ∈ (greedyStep G xq L st).cand, sqEuclideanDist w.1 xq ≤ sqEuclideanDist v.1 xq := by
  classical
  unfold greedyStep
  split_ifs with h
  · exact keepClosest_exists_le xq hL (Finset.mem_union_left _ hv)
  · exact ⟨v, hv, le_rfl⟩

private theorem greedyStep_iterate_best_dist_antitone {X : Finset (EuclideanSpace ℝ (Fin d))}
    (G : SimpleGraph X) (xq : EuclideanSpace ℝ (Fin d)) {L : ℕ} (hL : 1 ≤ L)
    (st : GreedyState X) :
    ∀ (m : ℕ) {v : X}, v ∈ st.cand →
      ∃ w ∈ ((greedyStep G xq L)^[m] st).cand, sqEuclideanDist w.1 xq ≤ sqEuclideanDist v.1 xq
  | 0, v, hv => ⟨v, hv, le_rfl⟩
  | m + 1, v, hv => by
    rw [Function.iterate_succ_apply']
    obtain ⟨u, hu, huLe⟩ := greedyStep_iterate_best_dist_antitone G xq hL st m hv
    obtain ⟨w, hw, hwLe⟩ := greedyStep_best_dist_antitone G xq hL _ hu
    exact ⟨w, hw, hwLe.trans huLe⟩

private theorem exists_expansion_step {X : Finset (EuclideanSpace ℝ (Fin d))}
    (G : SimpleGraph X) (xq : EuclideanSpace ℝ (Fin d)) (L : ℕ) (s : X) :
    ∀ (k : ℕ) {c : X}, c ∈ ((greedyStep G xq L)^[k] (greedyInit s)).expanded →
      ∃ j < k,
        ∀ v : X, G.Adj c v →
          1 ≤ L →
          ∃ w ∈ ((greedyStep G xq L)^[j + 1] (greedyInit s)).cand,
            sqEuclideanDist w.1 xq ≤ sqEuclideanDist v.1 xq
  | 0, _, hc => (Finset.notMem_empty _ hc).elim
  | k + 1, c, hc => by
    classical
    rw [Function.iterate_succ_apply'] at hc
    by_cases hOld : c ∈ ((greedyStep G xq L)^[k] (greedyInit s)).expanded
    · obtain ⟨j, hj, hspec⟩ := exists_expansion_step G xq L s k hOld
      exact ⟨j, Nat.lt_succ_of_lt hj, hspec⟩
    · refine ⟨k, Nat.lt_succ_self k, ?_⟩
      intro v hadj hL
      rw [Function.iterate_succ_apply']
      unfold greedyStep at hc ⊢
      split_ifs at hc ⊢ with h
      · rcases Finset.mem_insert.mp hc with rfl | hmem
        · have hvNbr : v ∈ Finset.univ.filter (fun u : X ↦ G.Adj
              (((greedyStep G xq L)^[k] (greedyInit s)).cand \
                ((greedyStep G xq L)^[k] (greedyInit s)).expanded |>.exists_min_image
                (fun u : X ↦ sqEuclideanDist u.1 xq) h).choose u) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hadj
          exact keepClosest_exists_le xq hL (Finset.mem_union_right _ hvNbr)
        · exact (hOld hmem).elim
      · exact (hOld hc).elim

/-- **Local optimality of Algorithm 1** (`algo:greedy_search`, `main.tex:434-452`):
for `1 ≤ L`, any closest candidate `cStar` in the terminated candidate set `C` is a local
minimum of `δ(·, xq)` in `G` (no neighbor of `cStar` in `G` is strictly closer to `xq`). -/
theorem greedySearch_local_optimum {X : Finset (EuclideanSpace ℝ (Fin d))}
    (G : SimpleGraph X) (xq : EuclideanSpace ℝ (Fin d)) {L : ℕ} (hL : 1 ≤ L) (s : X)
    {cStar : X} (hcMem : cStar ∈ (greedySearch G xq L s).cand)
    (hcMin : ∀ u ∈ (greedySearch G xq L s).cand,
      sqEuclideanDist cStar.1 xq ≤ sqEuclideanDist u.1 xq)
    {v : X} (hadj : G.Adj cStar v) :
    sqEuclideanDist cStar.1 xq ≤ sqEuclideanDist v.1 xq := by
  have hcExp : cStar ∈ (greedySearch G xq L s).expanded :=
    greedySearch_terminates G xq L s hcMem
  obtain ⟨j, hj, hStep⟩ := exists_expansion_step G xq L s X.card hcExp
  obtain ⟨w, hwMem, hwLe⟩ := hStep v hadj hL
  have hDiff : X.card = (X.card - (j + 1)) + (j + 1) := by omega
  have hFinal : greedySearch G xq L s =
      (greedyStep G xq L)^[X.card - (j + 1)] ((greedyStep G xq L)^[j + 1] (greedyInit s)) := by
    unfold greedySearch
    rw [← Function.iterate_add_apply, ← hDiff]
  obtain ⟨w', hw'Mem, hw'Le⟩ :=
    greedyStep_iterate_best_dist_antitone G xq hL _ (X.card - (j + 1)) hwMem
  rw [← hFinal] at hw'Mem
  exact (hcMin w' hw'Mem).trans (hw'Le.trans hwLe)

/-- Exactness of Algorithm 1 on the complete graph `⊤`: for `1 ≤ L`, any closest returned
candidate is an exact nearest neighbor of `xq` in `X`. -/
theorem greedySearch_exact_on_complete {X : Finset (EuclideanSpace ℝ (Fin d))}
    (xq : EuclideanSpace ℝ (Fin d)) {L : ℕ} (hL : 1 ≤ L) (s : X)
    {cStar : X} (hcMem : cStar ∈ (greedySearch (⊤ : SimpleGraph X) xq L s).cand)
    (hcMin : ∀ u ∈ (greedySearch (⊤ : SimpleGraph X) xq L s).cand,
      sqEuclideanDist cStar.1 xq ≤ sqEuclideanDist u.1 xq) :
    IsNearestNeighbor X xq cStar.1 := by
  rw [isNearestNeighbor_iff]
  refine ⟨cStar.2, fun x hx ↦ ?_⟩
  by_cases heq : cStar = ⟨x, hx⟩
  · rw [heq]
  · exact greedySearch_local_optimum (⊤ : SimpleGraph X) xq hL s hcMem hcMin
      (show (⊤ : SimpleGraph X).Adj cStar ⟨x, hx⟩ from heq)

/-- Size bound for `greedySearchResult` (`main.tex:449`): returns `min K |C| ≤ K` candidates. -/
theorem greedySearchResult_card_le {X : Finset (EuclideanSpace ℝ (Fin d))}
    (G : SimpleGraph X) (xq : EuclideanSpace ℝ (Fin d)) (L K : ℕ) (s : X) :
    (greedySearchResult G xq L K s).card ≤ K := by
  unfold greedySearchResult
  rw [keepClosest_card]
  exact min_le_left _ _

end GreedySearch

/-! ### Section 5.1: Adaptive Partition Probe (APP) & Sphere Overlap (`main.tex:936-975`) -/

section AdaptivePartitionProbe

variable {d : ℕ}

/-- Partition containment (`main.tex:956-958`):
if the query `q` has Euclidean distance `d = dist q c₁` to aggregation point `c₁`, then every
point in the closed ball `closedBall c₁ r₁` lies in `closedBall q (dist q c₁ + r₁)`. -/
theorem app_partition_subset_query_ball (q c₁ : EuclideanSpace ℝ (Fin d)) (r₁ : ℝ) :
    Metric.closedBall c₁ r₁ ⊆ Metric.closedBall q (dist q c₁ + r₁) := by
  intro x hx
  rw [Metric.mem_closedBall] at hx ⊢
  rw [dist_comm x c₁] at hx
  calc dist x q = dist q x := dist_comm x q
    _ ≤ dist q c₁ + dist c₁ x := dist_triangle q c₁ x
    _ ≤ dist q c₁ + r₁ := by linarith

/-- **Exact sphere-overlap characterization** (`main.tex:958-963`):
for `r₁, r₂ ≥ 0`, partition sphere `closedBall c₂ r₂` overlaps the query sphere
`closedBall q (dist q c₁ + r₁)` iff `dist q c₂ ≤ dist q c₁ + r₁ + r₂`. -/
theorem app_closedBall_inter_nonempty_iff (q c₁ c₂ : EuclideanSpace ℝ (Fin d))
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    (Metric.closedBall c₂ r₂ ∩ Metric.closedBall q (dist q c₁ + r₁)).Nonempty ↔
      dist q c₂ ≤ dist q c₁ + r₁ + r₂ := by
  constructor
  · rintro ⟨y, hy₂, hyq⟩
    rw [Metric.mem_closedBall] at hy₂ hyq
    calc dist q c₂ ≤ dist q y + dist y c₂ := dist_triangle q y c₂
      _ = dist y q + dist y c₂ := by rw [dist_comm q y]
      _ ≤ (dist q c₁ + r₁) + r₂ := by linarith
      _ = dist q c₁ + r₁ + r₂ := by ring
  · intro hle
    by_cases hshort : dist q c₂ ≤ dist q c₁ + r₁
    · refine ⟨c₂, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_self]; exact hr₂
      · rw [Metric.mem_closedBall, dist_comm]; exact hshort
    · push Not at hshort
      have hpos : 0 < dist q c₂ := by
        have hnn : 0 ≤ dist q c₁ + r₁ := add_nonneg dist_nonneg hr₁
        linarith
      let R := dist q c₁ + r₁
      let t := R / dist q c₂
      have hRnn : 0 ≤ R := add_nonneg dist_nonneg hr₁
      have ht0 : 0 ≤ t := div_nonneg hRnn hpos.le
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr hshort.le
      let y := q + t • (c₂ - q)
      refine ⟨y, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : y - c₂ = -(1 - t) • (c₂ - q) := by
          dsimp only [y]
          rw [neg_smul, sub_smul, one_smul]
          abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith),
          ← dist_eq_norm, dist_comm c₂ q]
        have hmul : (1 - t) * dist q c₂ = dist q c₂ - R := by
          dsimp only [t]
          field_simp [hpos.ne']
        rw [hmul]
        linarith
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : y - q = t • (c₂ - q) := by
          dsimp only [y]
          abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0,
          ← dist_eq_norm, dist_comm c₂ q]
        have hmul : t * dist q c₂ = R := div_mul_cancel₀ R hpos.ne'
        rw [hmul]

/-- **Early-stopping disjointness** (`main.tex:952-963`):
if `dist q c₁ + r₁ + r₃ < dist q c₃`, then `closedBall c₃ r₃` is disjoint from
`closedBall q (dist q c₁ + r₁)`. -/
theorem app_pruning_disjoint {q c₁ c₃ : EuclideanSpace ℝ (Fin d)} {r₁ r₃ : ℝ}
    (hPrune : dist q c₁ + r₁ + r₃ < dist q c₃) :
    Disjoint (Metric.closedBall c₃ r₃) (Metric.closedBall q (dist q c₁ + r₁)) := by
  rw [Set.disjoint_left]
  intro y hy₃ hyq
  rw [Metric.mem_closedBall] at hy₃ hyq
  have htri : dist q c₃ ≤ dist q y + dist y c₃ := dist_triangle q y c₃
  rw [dist_comm q y] at htri
  linarith

/-- **Strict distance dominance under APP pruning** (`main.tex:952-963`):
if `dist q c₁ + r₁ + r₃ < dist q c₃`, then every point `x` in partition `closedBall c₁ r₁` is
strictly closer to `q` than every point `y` in pruned partition `closedBall c₃ r₃` (under both
Euclidean distance `dist` and squared Euclidean distance `δ`). -/
theorem app_pruning_strict_dominance {q c₁ c₃ : EuclideanSpace ℝ (Fin d)} {r₁ r₃ : ℝ}
    (hPrune : dist q c₁ + r₁ + r₃ < dist q c₃)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.closedBall c₁ r₁) (hy : y ∈ Metric.closedBall c₃ r₃) :
    dist q x < dist q y ∧ sqEuclideanDist q x < sqEuclideanDist q y := by
  have hxQ : dist q x ≤ dist q c₁ + r₁ := by
    have hx' := app_partition_subset_query_ball q c₁ r₁ hx
    rw [Metric.mem_closedBall, dist_comm] at hx'
    exact hx'
  have hy3 : dist y c₃ ≤ r₃ := Metric.mem_closedBall.mp hy
  have htri : dist q c₃ ≤ dist q y + dist y c₃ := dist_triangle q y c₃
  have hlt : dist q x < dist q y := by linarith
  exact ⟨hlt, sqEuclideanDist_lt_iff_dist_lt.mpr hlt⟩

/-- **Exact 1-NN soundness of APP early stopping**:
if `dist q c₁ + r₁ + r₃ < dist q c₃` and `x ∈ X ∩ closedBall c₁ r₁` (for instance `x = c₁`
when `0 ≤ r₁`), then no point `y ∈ closedBall c₃ r₃` can be a nearest neighbor of `q` in `X`. -/
theorem app_pruning_excludes_nearest_neighbor {X : Finset (EuclideanSpace ℝ (Fin d))}
    {q c₁ c₃ x y : EuclideanSpace ℝ (Fin d)} {r₁ r₃ : ℝ}
    (hPrune : dist q c₁ + r₁ + r₃ < dist q c₃)
    (hxX : x ∈ X) (hxBall : x ∈ Metric.closedBall c₁ r₁)
    (hyBall : y ∈ Metric.closedBall c₃ r₃) :
    ¬ IsNearestNeighbor X q y := by
  intro hNN
  have hlt := (app_pruning_strict_dominance hPrune hxBall hyBall).2
  have hle := hNN.le hxX
  rw [sqEuclideanDist_comm x q, sqEuclideanDist_comm y q] at hle
  linarith

/-- **Exact `k`-NN soundness of APP early stopping**:
if `dist q c₁ + r₁ + r₃ < dist q c₃` and partition `C₁ ⊆ X` lying inside `closedBall c₁ r₁`
already has at least `k` points, then no point `y ∈ closedBall c₃ r₃` can belong to any exact
`k`-nearest neighbor set `R` of `q` in `X`. -/
theorem app_pruning_excludes_k_nearest_neighbors
    {X C₁ R : Finset (EuclideanSpace ℝ (Fin d))}
    {q c₁ c₃ y : EuclideanSpace ℝ (Fin d)} {r₁ r₃ : ℝ} {k : ℕ}
    (hPrune : dist q c₁ + r₁ + r₃ < dist q c₃)
    (hC₁X : C₁ ⊆ X) (hC₁Ball : ∀ x ∈ C₁, x ∈ Metric.closedBall c₁ r₁)
    (hk : k ≤ C₁.card) (hKNN : IsKNearestNeighbors X q k R)
    (hyBall : y ∈ Metric.closedBall c₃ r₃) :
    y ∉ R := by
  classical
  intro hyR
  have hyNotC₁ : y ∉ C₁ := by
    intro hyC₁
    have hlt := (app_pruning_strict_dominance hPrune (hC₁Ball y hyC₁) hyBall).1
    exact lt_irrefl _ hlt
  have hSdiffNe : (C₁ \ R).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    have hInsertSub : insert y C₁ ⊆ R := Finset.insert_subset hyR hempty
    have hCardLe := Finset.card_le_card hInsertSub
    rw [Finset.card_insert_of_notMem hyNotC₁, hKNN.card] at hCardLe
    omega
  obtain ⟨x, hxSdiff⟩ := hSdiffNe
  have hxC₁ : x ∈ C₁ := (Finset.mem_sdiff.mp hxSdiff).1
  have hxNotR : x ∉ R := (Finset.mem_sdiff.mp hxSdiff).2
  have hlt := (app_pruning_strict_dominance hPrune (hC₁Ball x hxC₁) hyBall).2
  have hle := hKNN.le hyR (Finset.mem_sdiff.mpr ⟨hC₁X hxC₁, hxNotR⟩)
  rw [sqEuclideanDist_comm y q, sqEuclideanDist_comm x q] at hle
  linarith

/-- Conservativity of the scale factor `ρ ≥ 1` (`main.tex:965-966`):
exceeding `ρ * (dist q c₁ + r₁ + r₃)` implies exceeding `dist q c₁ + r₁ + r₃`. -/
theorem app_scaled_pruning_sound {q c₁ c₃ : EuclideanSpace ℝ (Fin d)} {r₁ r₃ ρ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₃ : 0 ≤ r₃) (hρ : 1 ≤ ρ)
    (hScaled : ρ * (dist q c₁ + r₁ + r₃) < dist q c₃) :
    dist q c₁ + r₁ + r₃ < dist q c₃ := by
  have hsum : 0 ≤ dist q c₁ + r₁ + r₃ := by linarith [dist_nonneg (x := q) (y := c₁)]
  nlinarith

/-- **Formalization note on Table 1 (`main.tex:284`) vs. Section 5.1 (`main.tex:952-963`)**:
under literal squared Euclidean distance `δ(x, y) = ‖x - y‖²`, the additive pruning condition
`δ(q, c₁) + R₁ + R₂ < δ(q, c₂)` is NOT sound: for every dimension `d ≥ 1`, there exist
`q, c₁, c₂, y ∈ E^d` and `R₁, R₂ ≥ 0` with `δ(y, c₂) ≤ R₂` and
`δ(q, c₁) + R₁ + R₂ < δ(q, c₂)` such that `y` is strictly closer to `q` than `c₁` itself
(indeed `y` is the unique exact nearest neighbor of `q` in `{c₁, c₂, y}`). -/
theorem app_sqDist_additive_pruning_counterexample [NeZero d] :
    ∃ (q c₁ c₂ y : EuclideanSpace ℝ (Fin d)) (R₁ R₂ : ℝ),
      0 ≤ R₁ ∧ 0 ≤ R₂ ∧
      sqEuclideanDist y c₂ ≤ R₂ ∧
      sqEuclideanDist q c₁ + R₁ + R₂ < sqEuclideanDist q c₂ ∧
      sqEuclideanDist q y < sqEuclideanDist q c₁ := by
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let e₀ : EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm (Pi.single i₀ (1 : ℝ))
  have hsqScale : ∀ a b : ℝ, sqEuclideanDist (a • e₀) (b • e₀) = (a - b) ^ 2 := by
    intro a b
    rw [sqEuclideanDist_eq_sum]
    rw [Finset.sum_eq_single i₀]
    · simp [e₀]
    · intro j _ hji
      simp [e₀, hji]
    · intro h
      exact (h (Finset.mem_univ i₀)).elim
  let q : EuclideanSpace ℝ (Fin d) := (0 : ℝ) • e₀
  let c₁ : EuclideanSpace ℝ (Fin d) := (1 : ℝ) • e₀
  let c₂ : EuclideanSpace ℝ (Fin d) := (19 / 10 : ℝ) • e₀
  let y : EuclideanSpace ℝ (Fin d) := (9 / 10 : ℝ) • e₀
  refine ⟨q, c₁, c₂, y, 0, 1, le_rfl, by norm_num, ?_, ?_, ?_⟩
  · dsimp only [y, c₂]; rw [hsqScale]; norm_num
  · dsimp only [q, c₁, c₂]; rw [hsqScale, hsqScale]; norm_num
  · dsimp only [q, c₁, y]; rw [hsqScale, hsqScale]; norm_num

/-- **Sharp repair of APP early stopping under squared Euclidean distance `δ`**:
with squared radii `R₁, R₂`, pruning when
`(√δ(q, c₁) + √R₁ + √R₂)² < δ(q, c₃)` guarantees `δ(q, x) < δ(q, y)` for all
`x` with `δ(x, c₁) ≤ R₁` and `y` with `δ(y, c₃) ≤ R₂`. -/
theorem app_sqDist_exact_pruning_sound {q c₁ c₃ x y : EuclideanSpace ℝ (Fin d)} {R₁ R₂ : ℝ}
    (hPrune : (Real.sqrt (sqEuclideanDist q c₁) + Real.sqrt R₁ + Real.sqrt R₂) ^ 2 <
      sqEuclideanDist q c₃)
    (hx : sqEuclideanDist x c₁ ≤ R₁) (hy : sqEuclideanDist y c₃ ≤ R₂) :
    sqEuclideanDist q x < sqEuclideanDist q y := by
  have hx' : x ∈ Metric.closedBall c₁ (Real.sqrt R₁) := by
    rw [Metric.mem_closedBall, ← sqrt_sqEuclideanDist]
    exact Real.sqrt_le_sqrt hx
  have hy' : y ∈ Metric.closedBall c₃ (Real.sqrt R₂) := by
    rw [Metric.mem_closedBall, ← sqrt_sqEuclideanDist]
    exact Real.sqrt_le_sqrt hy
  have hDistPrune : dist q c₁ + Real.sqrt R₁ + Real.sqrt R₂ < dist q c₃ := by
    rw [sqrt_sqEuclideanDist, sqEuclideanDist_eq_dist_sq] at hPrune
    have hLnn : 0 ≤ dist q c₁ + Real.sqrt R₁ + Real.sqrt R₂ :=
      add_nonneg (add_nonneg dist_nonneg (Real.sqrt_nonneg R₁)) (Real.sqrt_nonneg R₂)
    by_contra hge
    push Not at hge
    have hsq := (sq_le_sq₀ dist_nonneg hLnn).mpr hge
    linarith
  exact (app_pruning_strict_dominance hDistPrune hx' hy').2

/-- **Square-root-free sufficient APP pruning bound under squared Euclidean distance `δ`**:
by Cauchy–Schwarz `(a + b + c)² ≤ 3 (a² + b² + c²)`, pruning when
`3 * (δ(q, c₁) + R₁ + R₂) < δ(q, c₃)` suffices to guarantee `δ(q, x) < δ(q, y)`. -/
theorem app_sqDist_cauchy_schwarz_pruning_sound {q c₁ c₃ x y : EuclideanSpace ℝ (Fin d)}
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hPrune : 3 * (sqEuclideanDist q c₁ + R₁ + R₂) < sqEuclideanDist q c₃)
    (hx : sqEuclideanDist x c₁ ≤ R₁) (hy : sqEuclideanDist y c₃ ≤ R₂) :
    sqEuclideanDist q x < sqEuclideanDist q y := by
  have hCS : (Real.sqrt (sqEuclideanDist q c₁) + Real.sqrt R₁ + Real.sqrt R₂) ^ 2 ≤
      3 * (sqEuclideanDist q c₁ + R₁ + R₂) := by
    have ha := Real.sq_sqrt (sqEuclideanDist_nonneg q c₁)
    have hb := Real.sq_sqrt hR₁
    have hc := Real.sq_sqrt hR₂
    nlinarith [sq_nonneg (Real.sqrt (sqEuclideanDist q c₁) - Real.sqrt R₁),
      sq_nonneg (Real.sqrt (sqEuclideanDist q c₁) - Real.sqrt R₂),
      sq_nonneg (Real.sqrt R₁ - Real.sqrt R₂)]
  exact app_sqDist_exact_pruning_sound (lt_of_le_of_lt hCS hPrune) hx hy

end AdaptivePartitionProbe

/-! ### Section 5.2 & Algorithm 5: Asynchronous Search (`algo:search`, `main.tex:977-1038`) -/

section AsyncSearch

variable {d : ℕ}

/-- Discrete state of Algorithm 5 (`algo:search`, `main.tex:1004-1038`):
timeline `T` of discovered aggregation points, visited set `V`, loaded partition set `C`,
accumulated residual result pool `R`, and early-stop flag `stopped`. -/
@[ext]
structure AsyncSearchState (Xa : Finset (EuclideanSpace ℝ (Fin d))) where
  /-- Timeline `T` of discovered aggregation points. -/
  timeline : Finset Xa
  /-- Set `V` of visited aggregation points. -/
  visited : Finset Xa
  /-- Set `C` of aggregation points whose partition lists have been loaded via I/O. -/
  loaded : Finset Xa
  /-- Accumulated candidate pool `R` loaded from distributed storage. -/
  results : Finset (EuclideanSpace ℝ (Fin d))
  /-- Whether early stopping (`break`, line 1024) has triggered. -/
  stopped : Bool

/-- Initial state of Algorithm 5 (`main.tex:1013-1015`): `T = {s}`, `V = ∅`, `C = ∅`, `R = ∅`. -/
def asyncSearchInit {Xa : Finset (EuclideanSpace ℝ (Fin d))} (s : Xa) :
    AsyncSearchState Xa where
  timeline := {s}
  visited := ∅
  loaded := ∅
  results := ∅
  stopped := false

/-- Single step of Algorithm 5 (`main.tex:1017-1033`) on a PG `Gp` with partition lists `L`,
query `q`, and abstract local-optimum/early-stop guard `shouldStop` and load-ready guard
`reachedOpt`. -/
noncomputable def asyncSearchStep {Xa : Finset (EuclideanSpace ℝ (Fin d))}
    (Gp : SimpleGraph Xa) (L : Xa → Finset (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d))
    (reachedOpt : AsyncSearchState Xa → Bool)
    (shouldStop : AsyncSearchState Xa → Xa → Bool)
    (st : AsyncSearchState Xa) : AsyncSearchState Xa := by
  classical
  exact if st.stopped then st
  else if h : (st.timeline \ st.visited).Nonempty then
    let pStar := ((st.timeline \ st.visited).exists_min_image
      (fun a : Xa ↦ sqEuclideanDist a.1 q) h).choose
    let nbrs := Finset.univ.filter (fun a : Xa ↦ Gp.Adj pStar a)
    let T' := st.timeline ∪ nbrs
    let V' := insert pStar st.visited
    let stMid : AsyncSearchState Xa :=
      { timeline := T', visited := V', loaded := st.loaded,
        results := st.results, stopped := false }
    if reachedOpt stMid then
      if shouldStop stMid pStar then
        { stMid with stopped := true }
      else if hC : (T' \ st.loaded).Nonempty then
        let cStar := ((T' \ st.loaded).exists_min_image
          (fun a : Xa ↦ sqEuclideanDist a.1 q) hC).choose
        { timeline := T'
          visited := V'
          loaded := insert cStar st.loaded
          results := st.results ∪ L cStar
          stopped := false }
      else stMid
    else stMid
  else st

/-- Execute Algorithm 5 for `|Xa|` iterations from start aggregation vertex `s`. -/
noncomputable def asyncSearch {Xa : Finset (EuclideanSpace ℝ (Fin d))}
    (Gp : SimpleGraph Xa) (L : Xa → Finset (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d))
    (reachedOpt : AsyncSearchState Xa → Bool)
    (shouldStop : AsyncSearchState Xa → Xa → Bool)
    (s : Xa) : AsyncSearchState Xa :=
  (asyncSearchStep Gp L q reachedOpt shouldStop)^[Xa.card] (asyncSearchInit s)

/-- Loop invariants of Algorithm 5: `visited ⊆ timeline`, `loaded ⊆ timeline`, and
`results = loaded.biUnion L` (hence `results ⊆ X` whenever every partition list lies in `X`). -/
def AsyncSearchInv {Xa : Finset (EuclideanSpace ℝ (Fin d))}
    (L : Xa → Finset (EuclideanSpace ℝ (Fin d))) (st : AsyncSearchState Xa) : Prop :=
  st.visited ⊆ st.timeline ∧ st.loaded ⊆ st.timeline ∧ st.results = st.loaded.biUnion L

/-- Every step of Algorithm 5 preserves `AsyncSearchInv`. -/
theorem asyncSearchStep_preserves_inv {Xa : Finset (EuclideanSpace ℝ (Fin d))}
    (Gp : SimpleGraph Xa) (L : Xa → Finset (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d))
    (reachedOpt : AsyncSearchState Xa → Bool)
    (shouldStop : AsyncSearchState Xa → Xa → Bool)
    {st : AsyncSearchState Xa} (hInv : AsyncSearchInv L st) :
    AsyncSearchInv L (asyncSearchStep Gp L q reachedOpt shouldStop st) := by
  classical
  rcases hInv with ⟨hVT, hCT, hRes⟩
  unfold asyncSearchStep
  cases hStop : st.stopped
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hNe : (st.timeline \ st.visited).Nonempty
    · simp only [hNe, ↓reduceDIte]
      set pStar := ((st.timeline \ st.visited).exists_min_image
        (fun a : Xa ↦ sqEuclideanDist a.1 q) hNe).choose
      set nbrs := Finset.univ.filter (fun a : Xa ↦ Gp.Adj pStar a)
      set T' := st.timeline ∪ nbrs
      set V' := insert pStar st.visited
      set stMid : AsyncSearchState Xa :=
        { timeline := T', visited := V', loaded := st.loaded,
          results := st.results, stopped := false }
      have hpMem : pStar ∈ st.timeline \ st.visited :=
        ((st.timeline \ st.visited).exists_min_image
          (fun a : Xa ↦ sqEuclideanDist a.1 q) hNe).choose_spec.1
      have hpT : pStar ∈ st.timeline := (Finset.mem_sdiff.mp hpMem).1
      have hV'T' : V' ⊆ T' :=
        Finset.insert_subset (Finset.mem_union_left _ hpT) (hVT.trans Finset.subset_union_left)
      have hCT' : st.loaded ⊆ T' := hCT.trans Finset.subset_union_left
      change AsyncSearchInv L
        (if reachedOpt stMid = true then
          if shouldStop stMid pStar = true then { stMid with stopped := true }
          else if hC : (T' \ st.loaded).Nonempty then
            let cStar := ((T' \ st.loaded).exists_min_image
              (fun a : Xa ↦ sqEuclideanDist a.1 q) hC).choose
            { timeline := T', visited := V', loaded := insert cStar st.loaded,
              results := st.results ∪ L cStar, stopped := false }
          else stMid
        else stMid)
      cases hReach : reachedOpt stMid
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hV'T', hCT', hRes⟩
      · simp only [↓reduceIte]
        cases hBrk : shouldStop stMid pStar
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hC : (T' \ st.loaded).Nonempty
          · simp only [hC, ↓reduceDIte]
            set cStar := ((T' \ st.loaded).exists_min_image
              (fun a : Xa ↦ sqEuclideanDist a.1 q) hC).choose
            have hcT' : cStar ∈ T' :=
              (Finset.mem_sdiff.mp (((T' \ st.loaded).exists_min_image
                (fun a : Xa ↦ sqEuclideanDist a.1 q) hC).choose_spec.1)).1
            refine ⟨hV'T', Finset.insert_subset hcT' hCT', ?_⟩
            rw [Finset.biUnion_insert, Finset.union_comm, ← hRes]
          · simp only [hC, ↓reduceDIte]
            exact ⟨hV'T', hCT', hRes⟩
        · simp only [↓reduceIte]
          exact ⟨hV'T', hCT', hRes⟩
    · simp only [hNe, ↓reduceDIte]
      exact ⟨hVT, hCT, hRes⟩
  · simp only [↓reduceIte]
    exact ⟨hVT, hCT, hRes⟩

/-- **Invariants of Algorithm 5**: after `asyncSearch`, `visited ⊆ timeline`, `loaded ⊆ timeline`,
and `results = loaded.biUnion L`. -/
theorem asyncSearch_invariants {Xa : Finset (EuclideanSpace ℝ (Fin d))}
    (Gp : SimpleGraph Xa) (L : Xa → Finset (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d))
    (reachedOpt : AsyncSearchState Xa → Bool)
    (shouldStop : AsyncSearchState Xa → Xa → Bool) (s : Xa) :
    AsyncSearchInv L (asyncSearch Gp L q reachedOpt shouldStop s) := by
  have hInit : AsyncSearchInv L (asyncSearchInit s) :=
    ⟨Finset.empty_subset _, Finset.empty_subset _, by simp [asyncSearchInit]⟩
  have hIter : ∀ k : ℕ,
      AsyncSearchInv L
        ((asyncSearchStep Gp L q reachedOpt shouldStop)^[k] (asyncSearchInit s)) := by
    intro k
    induction k with
    | zero => exact hInit
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact asyncSearchStep_preserves_inv Gp L q reachedOpt shouldStop ih
  exact hIter Xa.card

private theorem asyncSearchStep_progress {Xa : Finset (EuclideanSpace ℝ (Fin d))}
    (Gp : SimpleGraph Xa) (L : Xa → Finset (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d))
    (reachedOpt : AsyncSearchState Xa → Bool)
    (shouldStop : AsyncSearchState Xa → Xa → Bool)
    (st : AsyncSearchState Xa) {k : ℕ}
    (hPrev : st.stopped = true ∨ st.timeline ⊆ st.visited ∨ k ≤ st.visited.card) :
    let st' := asyncSearchStep Gp L q reachedOpt shouldStop st
    st'.stopped = true ∨ st'.timeline ⊆ st'.visited ∨ k + 1 ≤ st'.visited.card := by
  classical
  dsimp only
  unfold asyncSearchStep
  cases hStop : st.stopped
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hNe : (st.timeline \ st.visited).Nonempty
    · simp only [hNe, ↓reduceDIte]
      have hCard : k ≤ st.visited.card := by
        rcases hPrev with hS | hSub | hC
        · rw [hStop] at hS; exact Bool.noConfusion hS
        · exfalso
          exact (Finset.not_nonempty_iff_eq_empty.mpr
            (Finset.sdiff_eq_empty_iff_subset.mpr hSub)) hNe
        · exact hC
      set pStar := ((st.timeline \ st.visited).exists_min_image
        (fun a : Xa ↦ sqEuclideanDist a.1 q) hNe).choose
      set nbrs := Finset.univ.filter (fun a : Xa ↦ Gp.Adj pStar a)
      set T' := st.timeline ∪ nbrs
      set V' := insert pStar st.visited
      set stMid : AsyncSearchState Xa :=
        { timeline := T', visited := V', loaded := st.loaded,
          results := st.results, stopped := false }
      have hpNotV : pStar ∉ st.visited :=
        (Finset.mem_sdiff.mp (((st.timeline \ st.visited).exists_min_image
          (fun a : Xa ↦ sqEuclideanDist a.1 q) hNe).choose_spec.1)).2
      have hV'Card : k + 1 ≤ V'.card := by
        rw [Finset.card_insert_of_notMem hpNotV]
        omega
      change
        let res :=
          if reachedOpt stMid = true then
            if shouldStop stMid pStar = true then { stMid with stopped := true }
            else if hC : (T' \ st.loaded).Nonempty then
              let cStar := ((T' \ st.loaded).exists_min_image
                (fun a : Xa ↦ sqEuclideanDist a.1 q) hC).choose
              { timeline := T', visited := V', loaded := insert cStar st.loaded,
                results := st.results ∪ L cStar, stopped := false }
            else stMid
          else stMid
        res.stopped = true ∨ res.timeline ⊆ res.visited ∨ k + 1 ≤ res.visited.card
      dsimp only
      cases hReach : reachedOpt stMid
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Or.inr (Or.inr hV'Card)
      · simp only [↓reduceIte]
        cases hBrk : shouldStop stMid pStar
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hC : (T' \ st.loaded).Nonempty
          · simp only [hC, ↓reduceDIte]
            exact Or.inr (Or.inr hV'Card)
          · simp only [hC, ↓reduceDIte]
            exact Or.inr (Or.inr hV'Card)
        · simp only [↓reduceIte]
          exact Or.inl trivial
    · simp only [hNe, ↓reduceDIte]
      right; left
      exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hNe)
  · simp only [↓reduceIte]
    exact Or.inl hStop

private theorem asyncSearch_iterate_progress {Xa : Finset (EuclideanSpace ℝ (Fin d))}
    (Gp : SimpleGraph Xa) (L : Xa → Finset (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d))
    (reachedOpt : AsyncSearchState Xa → Bool)
    (shouldStop : AsyncSearchState Xa → Xa → Bool) (s : Xa) :
    ∀ k : ℕ,
      let st := (asyncSearchStep Gp L q reachedOpt shouldStop)^[k] (asyncSearchInit s)
      st.stopped = true ∨ st.timeline ⊆ st.visited ∨ k ≤ st.visited.card
  | 0 => Or.inr (Or.inr (Nat.zero_le _))
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact asyncSearchStep_progress Gp L q reachedOpt shouldStop _
      (asyncSearch_iterate_progress Gp L q reachedOpt shouldStop s k)

/-- **Termination of Algorithm 5** (`algo:search`, `main.tex:1017-1033`):
within at most `|Xa|` iterations, either early stop has triggered (`stopped = true`) or all
discovered aggregation points have been visited (`timeline ⊆ visited`). -/
theorem asyncSearch_terminates {Xa : Finset (EuclideanSpace ℝ (Fin d))}
    (Gp : SimpleGraph Xa) (L : Xa → Finset (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d))
    (reachedOpt : AsyncSearchState Xa → Bool)
    (shouldStop : AsyncSearchState Xa → Xa → Bool) (s : Xa) :
    (asyncSearch Gp L q reachedOpt shouldStop s).stopped = true ∨
      (asyncSearch Gp L q reachedOpt shouldStop s).timeline ⊆
        (asyncSearch Gp L q reachedOpt shouldStop s).visited := by
  rcases asyncSearch_iterate_progress Gp L q reachedOpt shouldStop s Xa.card with
    hStop | hSub | hCard
  · exact Or.inl hStop
  · exact Or.inr hSub
  · right
    have hUniv : (asyncSearch Gp L q reachedOpt shouldStop s).visited = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hLe : (asyncSearch Gp L q reachedOpt shouldStop s).visited.card ≤ Fintype.card Xa :=
        Finset.card_le_univ _
      have hCardXa : Fintype.card Xa = Xa.card := Fintype.card_coe Xa
      unfold asyncSearch at hLe ⊢
      omega
    rw [hUniv]
    exact Finset.subset_univ _

/-- **Formalization note on Algorithm 5 line 1023 (`main.tex:1023` vs `main.tex:952`)**:
Algorithm 5 line 1023 writes the break test as `δ(q, p*) ≥ ρ (δ(v*, p*) + D[v*] + D[p*])`
(with `δ(v*, p*)` instead of `δ(q, v*)` from prose `main.tex:952`). When `p* = v*` with
zero radius `D[v*] = 0` and `q ≠ v*`, this literal condition holds for every `ρ > 0`
(triggering an immediate `break` before loading `v*`). -/
theorem algo_5_break_condition_typo_counterexample [NeZero d] :
    ∃ (q vStar : EuclideanSpace ℝ (Fin d)),
      q ≠ vStar ∧
      ∀ ρ : ℝ, 0 < ρ →
        ρ * (sqEuclideanDist vStar vStar + 0 + 0) ≤ sqEuclideanDist q vStar := by
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let q : EuclideanSpace ℝ (Fin d) := 0
  let vStar : EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm (Pi.single i₀ (1 : ℝ))
  have hne : q ≠ vStar := by
    intro h
    have h0 : q i₀ = vStar i₀ := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i₀) h
    simp [q, vStar] at h0
  refine ⟨q, vStar, hne, fun ρ _ ↦ ?_⟩
  rw [sqEuclideanDist_self]
  simp

end AsyncSearch

/-! ### Joint Non-Degenerate Intended-Domain Witness in `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitness

/-- Explicit point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private theorem sqEuclideanDist_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    sqEuclideanDist (pt2 x₁ y₁) (pt2 x₂ y₂) = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [sqEuclideanDist_eq_sum, Fin.sum_univ_two]
  simp [pt2]

private theorem pt2_ne_of_first {x₁ y₁ x₂ y₂ : ℝ} (h : x₁ ≠ x₂) :
    pt2 x₁ y₁ ≠ pt2 x₂ y₂ := by
  intro heq
  have h0 : pt2 x₁ y₁ 0 = pt2 x₂ y₂ 0 :=
    congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) heq
  have h0' : x₁ = x₂ := by
    simpa [pt2] using h0
  exact h h0'

private theorem pt2_ne_of_second {x₁ y₁ x₂ y₂ : ℝ} (h : y₁ ≠ y₂) :
    pt2 x₁ y₁ ≠ pt2 x₂ y₂ := by
  intro heq
  have h1 : pt2 x₁ y₁ 1 = pt2 x₂ y₂ 1 :=
    congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) heq
  have h1' : y₁ = y₂ := by
    simpa [pt2] using h1
  exact h h1'

/-- Abstract 5-point configuration lemma keeping vector coordinates opaque for fast checking. -/
private theorem dsann_joint_nonvacuity_of_points
    (a₀ a₁ r₀ r₁ r₂ q : EuclideanSpace ℝ (Fin 2))
    (ha₀a₁ : a₀ ≠ a₁) (ha₀r₀ : a₀ ≠ r₀) (ha₀r₁ : a₀ ≠ r₁) (ha₀r₂ : a₀ ≠ r₂)
    (ha₁r₀ : a₁ ≠ r₀) (ha₁r₁ : a₁ ≠ r₁) (ha₁r₂ : a₁ ≠ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hda₀q : sqEuclideanDist a₀ q = 1) (hda₁q : sqEuclideanDist a₁ q = 16)
    (hdr₀q : sqEuclideanDist r₀ q = 2) (hdr₁q : sqEuclideanDist r₁ q = 4)
    (hdr₂q : sqEuclideanDist r₂ q = 17)
    (hda₀a₁ : sqEuclideanDist a₀ a₁ = 9) (hda₀r₀ : sqEuclideanDist a₀ r₀ = 1)
    (hda₀r₁ : sqEuclideanDist a₀ r₁ = 1) (hda₁r₂ : sqEuclideanDist a₁ r₂ = 1)
    (hdr₁a₁ : sqEuclideanDist r₁ a₁ = 4) :
    ∃ (X Xa : Finset (EuclideanSpace ℝ (Fin 2)))
      (Gp : SimpleGraph Xa) (G : SimpleGraph X)
      (R : Finset (EuclideanSpace ℝ (Fin 2))),
      X.card = 5 ∧ Xa.card = 2 ∧
      IsProximityGraph Xa 9 Gp ∧ Gp.Connected ∧
      IsPointAggregationGraph X Xa 9 1 Gp G ∧ G.Connected ∧
      IsNearestNeighbor X q a₀ ∧
      IsApproxNearestNeighbor X q r₀ 1 ∧
      IsKNearestNeighbors X q 2 R ∧
      recallAtK R R = 1 ∧
      RngOccludes a₀ r₁ a₁ ∧
      ¬ RngOccludes a₀ r₀ r₁ ∧
      dist q a₀ + 1 + 1 < dist q a₁ := by
  classical
  let Xa : Finset (EuclideanSpace ℝ (Fin 2)) := {a₀, a₁}
  let X : Finset (EuclideanSpace ℝ (Fin 2)) := {a₀, a₁, r₀, r₁, r₂}
  have hXaCard : Xa.card = 2 := by simp [Xa, ha₀a₁]
  have hXCard : X.card = 5 := by
    simp [X, ha₀a₁, ha₀r₀, ha₀r₁, ha₀r₂, ha₁r₀, ha₁r₁, ha₁r₂, hr₀r₁, hr₀r₂, hr₁r₂]
  have hSub : Xa ⊆ X := by
    intro x hx
    simp only [Xa, X, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  let Gp : SimpleGraph Xa := ⊤
  have hGpPG : IsProximityGraph Xa 9 Gp := by
    rw [isProximityGraph_iff]
    intro u v _
    have hu := u.2; have hv := v.2
    simp only [Xa, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv]
    · rw [sqEuclideanDist_self]; norm_num
    · rw [hda₀a₁]
    · rw [sqEuclideanDist_comm, hda₀a₁]
    · rw [sqEuclideanDist_self]; norm_num
  have hGpConn : Gp.Connected := by
    have : Nonempty Xa := ⟨⟨a₀, by simp [Xa]⟩⟩
    exact SimpleGraph.connected_top
  let assign : { v : X // v.1 ∉ Xa } → Xa := fun v ↦
    if v.1.1 = r₂ then ⟨a₁, by simp [Xa]⟩ else ⟨a₀, by simp [Xa]⟩
  have hRad : ∀ v : { v : X // v.1 ∉ Xa }, sqEuclideanDist (assign v).1 v.1.1 ≤ 1 := by
    intro v
    have hvX := v.1.2
    have hvXa := v.2
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hvX
    have hnot0 : v.1.1 ≠ a₀ := fun h ↦ hvXa (h ▸ by simp [Xa])
    have hnot1 : v.1.1 ≠ a₁ := fun h ↦ hvXa (h ▸ by simp [Xa])
    rcases hvX with h | h | h | h | h
    · exact (hnot0 h).elim
    · exact (hnot1 h).elim
    · dsimp only [assign]; simp only [h, hr₀r₂, ↓reduceIte]; rw [hda₀r₀]
    · dsimp only [assign]; simp only [h, hr₁r₂, ↓reduceIte]; rw [hda₀r₁]
    · dsimp only [assign]; simp only [h, ↓reduceIte]; rw [hda₁r₂]
  let G : SimpleGraph X := pagGraphOfAssignment Gp assign
  have hPAG : IsPointAggregationGraph X Xa 9 1 Gp G :=
    isPointAggregationGraph_ofAssignment hSub hGpPG assign hRad
  let R : Finset (EuclideanSpace ℝ (Fin 2)) := {a₀, r₀}
  refine ⟨X, Xa, Gp, G, R, hXCard, hXaCard, hGpPG, hGpConn, hPAG,
    hPAG.connected_of_isPointAggregationGraph hGpConn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isNearestNeighbor_iff]
    refine ⟨by simp [X], fun x hx ↦ ?_⟩
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> linarith
  · rw [isApproxNearestNeighbor_iff]
    refine ⟨by simp [X], fun xr hxr ↦ ?_⟩
    have hle : sqEuclideanDist xr q ≤ sqEuclideanDist a₀ q := hxr.le (by simp [X])
    have hge : sqEuclideanDist a₀ q ≤ sqEuclideanDist xr q := by
      have hx := hxr.mem
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> linarith
    linarith
  · rw [isKNearestNeighbors_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [R, X, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
    · simp [R, ha₀r₀]
    · intro x hx y hy
      simp only [Finset.mem_sdiff, R, X, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;>
        rcases hy.1 with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact (hy.2 (Or.inl rfl)).elim
        | exact (hy.2 (Or.inr rfl)).elim
        | linarith
  · exact recallAtK_self ⟨a₀, by simp [R]⟩
  · rw [rngOccludes_iff, sqEuclideanDist_comm r₁ a₀, sqEuclideanDist_comm a₁ a₀]
    exact ⟨by linarith, by linarith⟩
  · intro hOcc
    have h1 := hOcc.sqDist_lt
    rw [sqEuclideanDist_comm r₀ a₀, sqEuclideanDist_comm r₁ a₀] at h1
    linarith
  · have hd0 : dist q a₀ = 1 := by
      rw [← sqrt_sqEuclideanDist, sqEuclideanDist_comm, hda₀q]
      norm_num
    have hd1 : dist q a₁ = 4 := by
      rw [← sqrt_sqEuclideanDist, sqEuclideanDist_comm, hda₁q,
        show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith

/-- **Joint intended-domain non-vacuity witness** in `EuclideanSpace ℝ (Fin 2)`:
a 5-point dataset `X = {(0,0), (3,0), (0,1), (1,0), (3,1)}` with 2 aggregation points
`Xa = {(0,0), (3,0)}` and 3 residual points simultaneously inhabits:
1. A connected Proximity Graph `Gp` on `Xa` (`θ = 9`),
2. A connected Point Aggregation Graph `G` on `X` (`r = 1`) with nontrivial partitions,
3. Exact `1`-NN, `ε`-ANNS (`ε = 1`), `2`-NN, and `Recall@2 = 1`,
4. Both a positive and a negative instance of `RngOccludes`, and
5. Sound APP sphere-overlap early stopping (`dist q a₀ + 1 + 1 < dist q a₁`). -/
theorem dsann_joint_nonvacuity_witness :
    ∃ (X Xa : Finset (EuclideanSpace ℝ (Fin 2)))
      (Gp : SimpleGraph Xa) (G : SimpleGraph X)
      (a₀ a₁ r₀ r₁ q : EuclideanSpace ℝ (Fin 2)) (R : Finset (EuclideanSpace ℝ (Fin 2))),
      X.card = 5 ∧ Xa.card = 2 ∧
      IsProximityGraph Xa 9 Gp ∧ Gp.Connected ∧
      IsPointAggregationGraph X Xa 9 1 Gp G ∧ G.Connected ∧
      IsNearestNeighbor X q a₀ ∧
      IsApproxNearestNeighbor X q r₀ 1 ∧
      IsKNearestNeighbors X q 2 R ∧
      recallAtK R R = 1 ∧
      RngOccludes a₀ r₁ a₁ ∧
      ¬ RngOccludes a₀ r₀ r₁ ∧
      dist q a₀ + 1 + 1 < dist q a₁ := by
  obtain ⟨X, Xa, Gp, G, R, h⟩ :=
    dsann_joint_nonvacuity_of_points
      (pt2 0 0) (pt2 3 0) (pt2 0 1) (pt2 1 0) (pt2 3 1) (pt2 (-1) 0)
      (pt2_ne_of_first (by norm_num)) (pt2_ne_of_second (by norm_num))
      (pt2_ne_of_first (by norm_num)) (pt2_ne_of_first (by norm_num))
      (pt2_ne_of_first (by norm_num)) (pt2_ne_of_first (by norm_num))
      (pt2_ne_of_second (by norm_num)) (pt2_ne_of_first (by norm_num))
      (pt2_ne_of_first (by norm_num)) (pt2_ne_of_first (by norm_num))
      (by rw [sqEuclideanDist_pt2]; norm_num) (by rw [sqEuclideanDist_pt2]; norm_num)
      (by rw [sqEuclideanDist_pt2]; norm_num) (by rw [sqEuclideanDist_pt2]; norm_num)
      (by rw [sqEuclideanDist_pt2]; norm_num) (by rw [sqEuclideanDist_pt2]; norm_num)
      (by rw [sqEuclideanDist_pt2]; norm_num) (by rw [sqEuclideanDist_pt2]; norm_num)
      (by rw [sqEuclideanDist_pt2]; norm_num) (by rw [sqEuclideanDist_pt2]; norm_num)
  exact ⟨X, Xa, Gp, G, pt2 0 0, pt2 3 0, pt2 0 1, pt2 1 0, pt2 (-1) 0, R, h⟩

end NonVacuityWitness

end Papers.arxiv_2510_17326

end
