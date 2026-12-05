module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyao Zhong, Jiabao Jin, Peng Cheng,
   Mingyu Yang, Haoyang Li, Zhitao Shen, Heng Tao Shen, Jingkuan Song, "EnhanceGraph: A
   Continuously Enhanced Graph-based Index for High-dimensional Approximate Nearest Neighbor
   Search", arXiv:2506.13144, https://arxiv.org/abs/2506.13144. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2506_13144.Defs
public import Papers.arxiv_2506_13144.LocalOptimum

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Greedy Search and Conjugate-Graph Search (Algorithms 1 & 2)

Formalization of **Section 3** (`\label{sec:framework}`, `main.tex:172-269`) of `arXiv:2506.13144`:

- **Algorithm 1 (`\label{algo:greedy}`, `main.tex:176-196`)**: `greedySearchStepState`,
  `greedySearchLoop` (with well-founded termination on `(D ∪ I).card - expanded.card`), and
  `greedySearch` over `GreedySearchState`, together with invariants proving subset
  soundness, cardinality bounds, local optimality against all visited and initial nodes
  (`greedySearch_localOptimum_le_visited`), graph-theoretic local minimality
  (`greedySearch_localOptimum_le_neighbors`), and global optimality on greedy-navigable / MSNET
  graphs (`greedySearch_globalOptimum_of_navigable`).
- **Algorithm 2 (`\label{algo:robust_greedy}`, `main.tex:246-263`)**: `greedySearchWithConjugate`,
  together with visited-set overhead bounds (`main.tex:438`), non-degradation of nearest-neighbor
  distance, guaranteed global-optimum recovery whenever `(x_l, x_g) ∈ G'` (`main.tex:143, 241,
  268`), and non-degradation / completeness of `Recall@k` under `IsStrictKNNSet` (`main.tex:486`).
- Concrete intended-domain witnesses in `EuclideanSpace ℝ (Fin 2)`:
  - `example_1_localOptimum_and_conjugate_recovery`: connected 5-point graph demonstrating
    Example 1's heap-eviction local optimum trap (`main.tex:207`) and exact recovery by
    Algorithm 2 (`Recall@1`: `0 → 1`, `Recall@2`: `1/2 → 1`).
  - `theorem_4_1_greedySearch_tie_counterexample`: connected 4-point graph where Algorithm 1
    itself produces a tie-boundary counterexample to Theorem 4.1 without strict separation.
-/

public section

namespace Papers.arxiv_2506_13144

section GreedySearchDef

variable {X : Type*} [PseudoMetricSpace X]

/-- One expansion step of Algorithm 1 (Lines 4–7, `main.tex:185-191`) expanding vertex `c`. -/
noncomputable def greedySearchStepState [DecidableEq X] (tie : LinearOrder X) {D : Finset X}
    (G : ProximityGraph D) (x_q : X) (L : ℕ) (st : GreedySearchState X) (c : X) :
    GreedySearchState X where
  candidates := topKByDist tie x_q L (st.candidates ∪ G.neighbors c)
  expanded := insert c st.expanded
  visited := st.visited ∪ insert c (G.neighbors c)

/-- Well-founded main loop of Algorithm 1 (`main.tex:184-192`): while `C \ expanded` is nonempty,
pick the closest un-expanded candidate `c`, mark it expanded, add `{c} ∪ G[c]` to `visited`, and
truncate `C ∪ G[c]` to its `L` closest points to `x_q`. Terminates in at most `|D ∪ I|` steps. -/
noncomputable def greedySearchLoop [DecidableEq X] (tie : LinearOrder X) {D : Finset X}
    (G : ProximityGraph D) (I : Finset X) (x_q : X) (L : ℕ)
    (st : GreedySearchState X)
    (hC : st.candidates ⊆ D ∪ I)
    (hE : st.expanded ⊆ D ∪ I) : GreedySearchState X :=
  if hne : (st.candidates \ st.expanded).Nonempty then
    let c := nearestByDist tie x_q (st.candidates \ st.expanded) hne
    have hc_mem : c ∈ st.candidates \ st.expanded := nearestByDist_mem tie x_q _ hne
    have hcC : c ∈ st.candidates := (Finset.mem_sdiff.mp hc_mem).1
    have hnextC : (greedySearchStepState tie G x_q L st c).candidates ⊆ D ∪ I :=
      Finset.Subset.trans (topKByDist_subset tie x_q L _)
        (Finset.union_subset hC
          (Finset.Subset.trans (G.neighbors_subset c) Finset.subset_union_left))
    have hnextE : (greedySearchStepState tie G x_q L st c).expanded ⊆ D ∪ I :=
      Finset.insert_subset (hC hcC) hE
    greedySearchLoop tie G I x_q L (greedySearchStepState tie G x_q L st c) hnextC hnextE
  else
    st
termination_by (D ∪ I).card - st.expanded.card
decreasing_by
  have hc_notE : nearestByDist tie x_q (st.candidates \ st.expanded) hne ∉ st.expanded :=
    (Finset.mem_sdiff.mp hc_mem).2
  have hcard : (greedySearchStepState tie G x_q L st
      (nearestByDist tie x_q (st.candidates \ st.expanded) hne)).expanded.card =
      st.expanded.card + 1 := by
    simp only [greedySearchStepState]
    exact Finset.card_insert_of_notMem hc_notE
  have hle : (greedySearchStepState tie G x_q L st
      (nearestByDist tie x_q (st.candidates \ st.expanded) hne)).expanded.card ≤ (D ∪ I).card :=
    Finset.card_le_card hnextE
  omega

/-- Final `GreedySearchState` produced by Algorithm 1 before top-`k` truncation. -/
noncomputable def greedySearchFinalState [DecidableEq X] (tie : LinearOrder X) {D : Finset X}
    (G : ProximityGraph D) (I : Finset X) (x_q : X) (L : ℕ) : GreedySearchState X :=
  let initSt : GreedySearchState X := ⟨topKByDist tie x_q L I, ∅, ∅⟩
  greedySearchLoop tie G I x_q L initSt
    (Finset.Subset.trans (topKByDist_subset tie x_q L I) Finset.subset_union_right)
    (Finset.empty_subset _)

/-- **Algorithm 1 (Greedy Search)** (`\label{algo:greedy}`, `main.tex:176-196`): returns `(R, V)`
where `R` is the set of `k` nearest points to `x_q` in the final candidate set `C`, and `V` is the
set of visited nodes. -/
noncomputable def greedySearch [DecidableEq X] (tie : LinearOrder X) {D : Finset X}
    (G : ProximityGraph D) (I : Finset X) (x_q : X) (L k : ℕ) : Finset X × Finset X :=
  let finalSt := greedySearchFinalState tie G I x_q L
  (topKByDist tie x_q k finalSt.candidates, finalSt.visited)

/-- One-step unfolding of `greedySearchLoop` when un-expanded candidates exist. -/
theorem greedySearchLoop_step [DecidableEq X] (tie : LinearOrder X) {D : Finset X}
    (G : ProximityGraph D) (I : Finset X) (x_q : X) (L : ℕ)
    (st : GreedySearchState X) (hC : st.candidates ⊆ D ∪ I) (hE : st.expanded ⊆ D ∪ I)
    (hne : (st.candidates \ st.expanded).Nonempty) :
    ∃ (hnextC :
        (greedySearchStepState tie G x_q L st
          (nearestByDist tie x_q (st.candidates \ st.expanded) hne)).candidates ⊆ D ∪ I)
      (hnextE :
        (greedySearchStepState tie G x_q L st
          (nearestByDist tie x_q (st.candidates \ st.expanded) hne)).expanded ⊆ D ∪ I),
      greedySearchLoop tie G I x_q L st hC hE =
        greedySearchLoop tie G I x_q L
          (greedySearchStepState tie G x_q L st
            (nearestByDist tie x_q (st.candidates \ st.expanded) hne)) hnextC hnextE := by
  have hc_mem := nearestByDist_mem tie x_q (st.candidates \ st.expanded) hne
  have hnextC : (greedySearchStepState tie G x_q L st
      (nearestByDist tie x_q (st.candidates \ st.expanded) hne)).candidates ⊆ D ∪ I :=
    Finset.Subset.trans (topKByDist_subset tie x_q L _)
      (Finset.union_subset hC
        (Finset.Subset.trans (G.neighbors_subset _) Finset.subset_union_left))
  have hnextE : (greedySearchStepState tie G x_q L st
      (nearestByDist tie x_q (st.candidates \ st.expanded) hne)).expanded ⊆ D ∪ I :=
    Finset.insert_subset (hC (Finset.mem_sdiff.mp hc_mem).1) hE
  refine ⟨hnextC, hnextE, ?_⟩
  rw [greedySearchLoop.eq_def]
  simp only [hne, ↓reduceDIte]

/-- Termination unfolding of `greedySearchLoop` when all candidates are expanded. -/
theorem greedySearchLoop_done [DecidableEq X] (tie : LinearOrder X) {D : Finset X}
    (G : ProximityGraph D) (I : Finset X) (x_q : X) (L : ℕ)
    (st : GreedySearchState X) (hC : st.candidates ⊆ D ∪ I) (hE : st.expanded ⊆ D ∪ I)
    (hdone : ¬ (st.candidates \ st.expanded).Nonempty) :
    greedySearchLoop tie G I x_q L st hC hE = st := by
  rw [greedySearchLoop.eq_def]
  simp only [hdone, ↓reduceDIte]

/-- General induction principle for `greedySearchLoop`: any invariant preserved by each expansion
step holds on the terminal state, and at termination `candidates ⊆ expanded`. -/
theorem greedySearchLoop_ind [DecidableEq X] (tie : LinearOrder X) {D : Finset X}
    (G : ProximityGraph D) (I : Finset X) (x_q : X) (L : ℕ)
    (P : GreedySearchState X → Prop)
    (hstep : ∀ st (hne : (st.candidates \ st.expanded).Nonempty),
      st.candidates ⊆ D ∪ I → st.expanded ⊆ D ∪ I → P st →
      P (greedySearchStepState tie G x_q L st
        (nearestByDist tie x_q (st.candidates \ st.expanded) hne)))
    (st : GreedySearchState X) (hC : st.candidates ⊆ D ∪ I) (hE : st.expanded ⊆ D ∪ I)
    (hP : P st) :
    P (greedySearchLoop tie G I x_q L st hC hE) ∧
      (greedySearchLoop tie G I x_q L st hC hE).candidates ⊆
        (greedySearchLoop tie G I x_q L st hC hE).expanded := by
  by_cases hne : (st.candidates \ st.expanded).Nonempty
  · obtain ⟨hnextC, hnextE, heq⟩ := greedySearchLoop_step tie G I x_q L st hC hE hne
    rw [heq]
    have hPnext := hstep st hne hC hE hP
    exact greedySearchLoop_ind tie G I x_q L P hstep _ hnextC hnextE hPnext
  · rw [greedySearchLoop_done tie G I x_q L st hC hE hne]
    refine ⟨hP, fun x hx ↦ ?_⟩
    by_contra hnot
    exact hne ⟨x, Finset.mem_sdiff.mpr ⟨hx, hnot⟩⟩
termination_by (D ∪ I).card - st.expanded.card
decreasing_by
  have hc_notE : nearestByDist tie x_q (st.candidates \ st.expanded) hne ∉ st.expanded :=
    (Finset.mem_sdiff.mp (nearestByDist_mem tie x_q _ hne)).2
  have hcard : (greedySearchStepState tie G x_q L st
      (nearestByDist tie x_q (st.candidates \ st.expanded) hne)).expanded.card =
      st.expanded.card + 1 := by
    simp only [greedySearchStepState]
    exact Finset.card_insert_of_notMem hc_notE
  have hle : (greedySearchStepState tie G x_q L st
      (nearestByDist tie x_q (st.candidates \ st.expanded) hne)).expanded.card ≤ (D ∪ I).card :=
    Finset.card_le_card hnextE
  omega

/-- If `I ⊆ D`, then both the returned result `R` and the visited set `V` of Algorithm 1 are
subsets of the dataset `D`. -/
theorem greedySearch_subset_dataset [DecidableEq X] (tie : LinearOrder X) {D : Finset X}
    (G : ProximityGraph D) {I : Finset X} (hI : I ⊆ D) (x_q : X) (L k : ℕ) :
    (greedySearch tie G I x_q L k).1 ⊆ D ∧ (greedySearch tie G I x_q L k).2 ⊆ D := by
  let P : GreedySearchState X → Prop := fun st ↦
    st.candidates ⊆ D ∧ st.expanded ⊆ D ∧ st.visited ⊆ D
  have hres := greedySearchLoop_ind tie G I x_q L P
    (fun st hne _ _ hP ↦ by
      have hc : nearestByDist tie x_q (st.candidates \ st.expanded) hne ∈ D :=
        hP.1 (Finset.mem_sdiff.mp (nearestByDist_mem tie x_q _ hne)).1
      refine ⟨Finset.Subset.trans (topKByDist_subset tie x_q L _)
        (Finset.union_subset hP.1 (G.neighbors_subset _)),
        Finset.insert_subset hc hP.2.1,
        Finset.union_subset hP.2.2 (Finset.insert_subset hc (G.neighbors_subset _))⟩)
    ⟨topKByDist tie x_q L I, ∅, ∅⟩
    (Finset.Subset.trans (topKByDist_subset tie x_q L I) Finset.subset_union_right)
    (Finset.empty_subset _)
    ⟨Finset.Subset.trans (topKByDist_subset tie x_q L I) hI,
      Finset.empty_subset D, Finset.empty_subset D⟩
  exact ⟨Finset.Subset.trans (topKByDist_subset tie x_q k _) hres.1.1, hres.1.2.2⟩

/-- The approximate $k$-NNs set returned by Algorithm 1 has cardinality at most `k`. -/
theorem greedySearch_result_card_le [DecidableEq X] (tie : LinearOrder X) {D : Finset X}
    (G : ProximityGraph D) (I : Finset X) (x_q : X) (L k : ℕ) :
    (greedySearch tie G I x_q L k).1.card ≤ k :=
  card_topKByDist_le tie x_q k _

/-- Every node returned by Algorithm 1 has been expanded (hence visited, with all its neighbors
in `V`). -/
theorem greedySearch_result_expanded [DecidableEq X] (tie : LinearOrder X) {D : Finset X}
    (G : ProximityGraph D) (I : Finset X) (x_q : X) (L k : ℕ) :
    (greedySearch tie G I x_q L k).1 ⊆ (greedySearch tie G I x_q L k).2 ∧
      ∀ u ∈ (greedySearch tie G I x_q L k).1,
        G.neighbors u ⊆ (greedySearch tie G I x_q L k).2 := by
  let P : GreedySearchState X → Prop := fun st ↦
    st.expanded ⊆ st.visited ∧ ∀ u ∈ st.expanded, G.neighbors u ⊆ st.visited
  have hres := greedySearchLoop_ind tie G I x_q L P
    (fun st hne _ _ hP ↦ by
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxE
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_left _ (hP.1 hxE)
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huE
        · exact Finset.Subset.trans (Finset.subset_insert _ _) Finset.subset_union_right
        · exact Finset.Subset.trans (hP.2 u huE) Finset.subset_union_left)
    ⟨topKByDist tie x_q L I, ∅, ∅⟩
    (Finset.Subset.trans (topKByDist_subset tie x_q L I) Finset.subset_union_right)
    (Finset.empty_subset _)
    ⟨Finset.empty_subset _, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  have hR_sub_E : (greedySearch tie G I x_q L k).1 ⊆
      (greedySearchFinalState tie G I x_q L).expanded :=
    Finset.Subset.trans (topKByDist_subset tie x_q k _) hres.2
  exact ⟨Finset.Subset.trans hR_sub_E hres.1.1, fun u hu ↦ hres.1.2 u (hR_sub_E hu)⟩

private theorem greedySearchFinalState_min_inv [DecidableEq X] (tie : LinearOrder X) {D : Finset X}
    (G : ProximityGraph D) {I : Finset X} (hI : I.Nonempty) (x_q : X) {L : ℕ} (hL : 0 < L) :
    (greedySearchFinalState tie G I x_q L).candidates.Nonempty ∧
      ∀ x ∈ (greedySearchFinalState tie G I x_q L).visited ∪ I,
        ∃ y ∈ (greedySearchFinalState tie G I x_q L).candidates, dist y x_q ≤ dist x x_q := by
  let P : GreedySearchState X → Prop := fun st ↦
    st.candidates.Nonempty ∧
      ∀ x ∈ st.visited ∪ I, ∃ y ∈ st.candidates, dist y x_q ≤ dist x x_q
  have hres := greedySearchLoop_ind tie G I x_q L P
    (fun st hne _ _ hP ↦ by
      let c := nearestByDist tie x_q (st.candidates \ st.expanded) hne
      have hU_ne : (st.candidates ∪ G.neighbors c).Nonempty := hP.1.mono Finset.subset_union_left
      let y_min := nearestByDist tie x_q (st.candidates ∪ G.neighbors c) hU_ne
      have hy_mem : y_min ∈ topKByDist tie x_q L (st.candidates ∪ G.neighbors c) :=
        nearestByDist_mem_topKByDist tie x_q hL hU_ne
      refine ⟨topKByDist_nonempty tie x_q hL hU_ne, fun x hx ↦ ⟨y_min, hy_mem, ?_⟩⟩
      rcases Finset.mem_union.mp hx with hxV' | hxI
      · rcases Finset.mem_union.mp hxV' with hxV | hxN
        · obtain ⟨y, hyC, hyle⟩ := hP.2 x (Finset.mem_union_left _ hxV)
          exact le_trans (nearestByDist_le tie x_q _ hU_ne (Finset.mem_union_left _ hyC)) hyle
        · rcases Finset.mem_insert.mp hxN with rfl | hxn
          · have hcC : c ∈ st.candidates :=
              (Finset.mem_sdiff.mp (nearestByDist_mem tie x_q _ hne)).1
            exact nearestByDist_le tie x_q _ hU_ne (Finset.mem_union_left _ hcC)
          · exact nearestByDist_le tie x_q _ hU_ne (Finset.mem_union_right _ hxn)
      · obtain ⟨y, hyC, hyle⟩ := hP.2 x (Finset.mem_union_right _ hxI)
        exact le_trans (nearestByDist_le tie x_q _ hU_ne (Finset.mem_union_left _ hyC)) hyle)
    ⟨topKByDist tie x_q L I, ∅, ∅⟩
    (Finset.Subset.trans (topKByDist_subset tie x_q L I) Finset.subset_union_right)
    (Finset.empty_subset _)
    ⟨topKByDist_nonempty tie x_q hL hI, fun x hx ↦ by
      have hxI : x ∈ I := by simpa using hx
      exact ⟨nearestByDist tie x_q I hI, nearestByDist_mem_topKByDist tie x_q hL hI,
        nearestByDist_le tie x_q I hI hxI⟩⟩
  exact hres.1

/-- Algorithm 1 returns a nonempty approximate $k$-NNs set whenever `I` is nonempty and
`L, k > 0`. -/
theorem greedySearch_result_nonempty [DecidableEq X] (tie : LinearOrder X) {D : Finset X}
    (G : ProximityGraph D) {I : Finset X} (hI : I.Nonempty) (x_q : X) {L k : ℕ}
    (hL : 0 < L) (hk : 0 < k) :
    (greedySearch tie G I x_q L k).1.Nonempty :=
  topKByDist_nonempty tie x_q hk (greedySearchFinalState_min_inv tie G hI x_q hL).1

/-- **Visited-set minimality of the greedy-search local optimum**: any local optimum `x_l` of
Algorithm 1's output `R` is at least as close to `x_q` as every visited node in `V` and every
initial node in `I`. -/
theorem greedySearch_localOptimum_le_visited [DecidableEq X] (tie : LinearOrder X) {D : Finset X}
    (G : ProximityGraph D) {I : Finset X} (hI : I.Nonempty) (x_q x_l : X) {L k : ℕ}
    (hL : 0 < L) (hk : 0 < k)
    (hloc : IsLocalOptimum (greedySearch tie G I x_q L k).1 x_q x_l) :
    ∀ x ∈ (greedySearch tie G I x_q L k).2 ∪ I, dist x_l x_q ≤ dist x x_q := by
  obtain ⟨hCne, hmin⟩ := greedySearchFinalState_min_inv tie G hI x_q hL
  intro x hx
  obtain ⟨y, hyC, hyle⟩ := hmin x hx
  let y₀ := nearestByDist tie x_q (greedySearchFinalState tie G I x_q L).candidates hCne
  have hy₀R : y₀ ∈ (greedySearch tie G I x_q L k).1 :=
    nearestByDist_mem_topKByDist tie x_q hk hCne
  have h1 : dist x_l x_q ≤ dist y₀ x_q := hloc.dist_le hy₀R
  have h2 : dist y₀ x_q ≤ dist y x_q := nearestByDist_le tie x_q _ hCne hyC
  exact le_trans h1 (le_trans h2 hyle)

/-- **Graph-theoretic local minimality**: any local optimum `x_l` of Algorithm 1 is at least as
close to `x_q` as every neighbor in `G[x_l]`. -/
theorem greedySearch_localOptimum_le_neighbors [DecidableEq X] (tie : LinearOrder X)
    {D : Finset X} (G : ProximityGraph D) {I : Finset X} (hI : I.Nonempty) (x_q x_l : X)
    {L k : ℕ} (hL : 0 < L) (hk : 0 < k)
    (hloc : IsLocalOptimum (greedySearch tie G I x_q L k).1 x_q x_l) :
    ∀ y ∈ G.neighbors x_l, dist x_l x_q ≤ dist y x_q := by
  intro y hy
  have hyV : y ∈ (greedySearch tie G I x_q L k).2 :=
    (greedySearch_result_expanded tie G I x_q L k).2 x_l hloc.mem hy
  exact greedySearch_localOptimum_le_visited tie G hI x_q x_l hL hk hloc y
    (Finset.mem_union_left _ hyV)

/-- **Navigability / MSNET guarantee** (`main.tex:332, 478`): if `G` has no spurious local minima
for query `x_q` (every non-optimal base point `u ∈ D` has an out-neighbor in `G[u]` strictly
closer to `x_q`), then Algorithm 1 converges to a global optimum of `x_q` in `D`. -/
theorem greedySearch_globalOptimum_of_navigable [DecidableEq X] (tie : LinearOrder X)
    {D : Finset X} (G : ProximityGraph D) {I : Finset X} (hI : I ⊆ D) (hIne : I.Nonempty)
    (x_q x_l : X) {L k : ℕ} (hL : 0 < L) (hk : 0 < k)
    (hloc : IsLocalOptimum (greedySearch tie G I x_q L k).1 x_q x_l)
    (hnav : ∀ u ∈ D, (∃ v ∈ D, dist v x_q < dist u x_q) →
      ∃ w ∈ G.neighbors u, dist w x_q < dist u x_q) :
    IsGlobalOptimum D x_q x_l := by
  have hxlD : x_l ∈ D := (greedySearch_subset_dataset tie G hI x_q L k).1 hloc.mem
  refine isGlobalOptimum_iff.mpr ⟨hxlD, fun x_b hb ↦ ?_⟩
  by_contra hnot
  have hlt : dist x_b x_q < dist x_l x_q := not_le.mp hnot
  obtain ⟨w, hwN, hwlt⟩ := hnav x_l hxlD ⟨x_b, hb, hlt⟩
  have hle := greedySearch_localOptimum_le_neighbors tie G hIne x_q x_l hL hk hloc w hwN
  linarith

end GreedySearchDef

section ConjugateSearch

variable {X : Type*} [PseudoMetricSpace X]

/-- **Algorithm 2 (Greedy Search with Conjugate Graph)** (`\label{algo:robust_greedy}`,
`main.tex:246-263`): executes Algorithm 1 on `G`, takes one hop from the local optimum `x_l` over
`G'[x_l] ∪ {x_l}` to candidate global optimum `x_hat`, expands `G'[x_hat]`, and returns the
top-`k` nearest points of `G'[x_hat] ∪ {x_hat} ∪ R` along with `V' = V ∪ G'[x_hat] ∪ {x_hat}`. -/
noncomputable def greedySearchWithConjugate [DecidableEq X] (tie : LinearOrder X) {D : Finset X}
    (G G' : ProximityGraph D) (I : Finset X) (x_q : X) (L k : ℕ) : Finset X × Finset X :=
  let res := greedySearch tie G I x_q L k
  let R := res.1
  let V := res.2
  if hR : R.Nonempty then
    let x_l := nearestByDist tie x_q R hR
    let x_hat := nearestByDist tie x_q (insert x_l (G'.neighbors x_l)) (Finset.insert_nonempty _ _)
    let V' := V ∪ insert x_hat (G'.neighbors x_hat)
    let R' := topKByDist tie x_q k (insert x_hat (G'.neighbors x_hat) ∪ R)
    (R', V')
  else
    (∅, V)

/-- Output subset soundness of Algorithm 2: when `I ⊆ D`, both `R'` and `V'` lie inside `D`. -/
theorem greedySearchWithConjugate_subset_dataset [DecidableEq X] (tie : LinearOrder X)
    {D : Finset X} (G G' : ProximityGraph D) {I : Finset X} (hI : I ⊆ D)
    (x_q : X) (L k : ℕ) :
    (greedySearchWithConjugate tie G G' I x_q L k).1 ⊆ D ∧
      (greedySearchWithConjugate tie G G' I x_q L k).2 ⊆ D := by
  have h1 := greedySearch_subset_dataset tie G hI x_q L k
  unfold greedySearchWithConjugate
  dsimp only
  split_ifs with hR
  · let x_l := nearestByDist tie x_q (greedySearch tie G I x_q L k).1 hR
    have hxlD : x_l ∈ D := h1.1 (nearestByDist_mem tie x_q _ hR)
    have hstep_sub : insert x_l (G'.neighbors x_l) ⊆ D :=
      Finset.insert_subset hxlD (G'.neighbors_subset x_l)
    let x_hat := nearestByDist tie x_q (insert x_l (G'.neighbors x_l)) (Finset.insert_nonempty _ _)
    have hxhatD : x_hat ∈ D := hstep_sub (nearestByDist_mem tie x_q _ _)
    have haug : insert x_hat (G'.neighbors x_hat) ⊆ D :=
      Finset.insert_subset hxhatD (G'.neighbors_subset x_hat)
    exact ⟨Finset.Subset.trans (topKByDist_subset tie x_q k _) (Finset.union_subset haug h1.1),
      Finset.union_subset h1.2 haug⟩
  · exact ⟨Finset.empty_subset D, h1.2⟩

/-- Cardinality bound of Algorithm 2: `|R'| ≤ k`. -/
theorem greedySearchWithConjugate_result_card_le [DecidableEq X] (tie : LinearOrder X)
    {D : Finset X} (G G' : ProximityGraph D) (I : Finset X) (x_q : X) (L k : ℕ) :
    (greedySearchWithConjugate tie G G' I x_q L k).1.card ≤ k := by
  unfold greedySearchWithConjugate
  dsimp only
  split_ifs
  · exact card_topKByDist_le tie x_q k _
  · exact Nat.zero_le k

/-- **Visited-set overhead bound** (`main.tex:438`): Algorithm 2 extends the visited set `V` of
Algorithm 1 by at most `{x_hat} ∪ G'[x_hat]`, so `V ⊆ V'` and `|V' \ V| ≤ |G'[x_hat]| + 1`. -/
theorem greedySearchWithConjugate_visited_overhead [DecidableEq X] (tie : LinearOrder X)
    {D : Finset X} (G G' : ProximityGraph D) {I : Finset X} (hI : I.Nonempty)
    (x_q : X) {L k : ℕ} (hL : 0 < L) (hk : 0 < k) :
    let res := greedySearch tie G I x_q L k
    let hR := greedySearch_result_nonempty tie G hI x_q hL hk
    let x_l := nearestByDist tie x_q res.1 hR
    let x_hat := nearestByDist tie x_q (insert x_l (G'.neighbors x_l)) (Finset.insert_nonempty _ _)
    let res' := greedySearchWithConjugate tie G G' I x_q L k
    res.2 ⊆ res'.2 ∧ (res'.2 \ res.2).card ≤ (G'.neighbors x_hat).card + 1 := by
  have hR := greedySearch_result_nonempty tie G hI x_q hL hk
  simp only [greedySearchWithConjugate, hR, ↓reduceDIte]
  refine ⟨Finset.subset_union_left, ?_⟩
  have hsub : ∀ {A B : Finset X}, (A ∪ B) \ A ⊆ B := by
    intro A B x hx
    rw [Finset.mem_sdiff, Finset.mem_union] at hx
    exact hx.1.resolve_left hx.2
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

/-- **Monotonicity of nearest-neighbor distance under Algorithm 2**: Algorithm 2 never degrades
the distance of the returned local optimum compared to Algorithm 1. -/
theorem greedySearchWithConjugate_localOptimum_le [DecidableEq X] (tie : LinearOrder X)
    {D : Finset X} (G G' : ProximityGraph D) {I : Finset X} (hI : I.Nonempty)
    (x_q : X) {L k : ℕ} (hL : 0 < L) (hk : 0 < k) :
    let hR := greedySearch_result_nonempty tie G hI x_q hL hk
    let x_l := nearestByDist tie x_q (greedySearch tie G I x_q L k).1 hR
    ∃ hR' : (greedySearchWithConjugate tie G G' I x_q L k).1.Nonempty,
      dist (nearestByDist tie x_q (greedySearchWithConjugate tie G G' I x_q L k).1 hR') x_q ≤
        dist x_l x_q := by
  have hR := greedySearch_result_nonempty tie G hI x_q hL hk
  let x_l := nearestByDist tie x_q (greedySearch tie G I x_q L k).1 hR
  let x_hat := nearestByDist tie x_q (insert x_l (G'.neighbors x_l)) (Finset.insert_nonempty _ _)
  let U := insert x_hat (G'.neighbors x_hat) ∪ (greedySearch tie G I x_q L k).1
  have hUne : U.Nonempty := (Finset.insert_nonempty x_hat _).mono Finset.subset_union_left
  have hR' : (greedySearchWithConjugate tie G G' I x_q L k).1.Nonempty := by
    simp only [greedySearchWithConjugate, hR, ↓reduceDIte]
    exact topKByDist_nonempty tie x_q hk hUne
  refine ⟨hR', ?_⟩
  simp only [greedySearchWithConjugate, hR, ↓reduceDIte]
  rw [nearestByDist_topKByDist_dist_eq tie x_q hk hUne]
  have h1 : dist (nearestByDist tie x_q U hUne) x_q ≤ dist x_hat x_q :=
    nearestByDist_le tie x_q U hUne (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have h2 : dist x_hat x_q ≤ dist x_l x_q :=
    nearestByDist_le tie x_q _ _ (Finset.mem_insert_self _ _)
  exact le_trans h1 h2

/-- **Global optimum recovery guarantee of Algorithm 2** (`main.tex:143, 241, 268, 433`): if the
conjugate graph `G'` contains the routing edge `(x_l, x_g)` from Algorithm 1's local optimum `x_l`
to a global optimum `x_g` (or already `x_l = x_g`), then Algorithm 2 recovers a global optimum in
`R'` (and under `IsUniqueGlobalOptimum`, recovers `x_g` itself with `Recall@1 = 1`). -/
theorem greedySearchWithConjugate_recovers_globalOptimum [DecidableEq X] (tie : LinearOrder X)
    {D : Finset X} (G G' : ProximityGraph D) {I : Finset X} (hI : I ⊆ D) (hIne : I.Nonempty)
    {x_q x_g : X} {L k : ℕ} (hL : 0 < L) (hk : 0 < k)
    (hg : IsGlobalOptimum D x_q x_g)
    (hedge : x_g ∈ insert
      (nearestByDist tie x_q (greedySearch tie G I x_q L k).1
        (greedySearch_result_nonempty tie G hIne x_q hL hk))
      (G'.neighbors (nearestByDist tie x_q (greedySearch tie G I x_q L k).1
        (greedySearch_result_nonempty tie G hIne x_q hL hk)))) :
    ∃ hR' : (greedySearchWithConjugate tie G G' I x_q L k).1.Nonempty,
      IsGlobalOptimum D x_q
        (nearestByDist tie x_q (greedySearchWithConjugate tie G G' I x_q L k).1 hR') := by
  have hR := greedySearch_result_nonempty tie G hIne x_q hL hk
  let x_l := nearestByDist tie x_q (greedySearch tie G I x_q L k).1 hR
  let x_hat := nearestByDist tie x_q (insert x_l (G'.neighbors x_l)) (Finset.insert_nonempty _ _)
  let U := insert x_hat (G'.neighbors x_hat) ∪ (greedySearch tie G I x_q L k).1
  have hUne : U.Nonempty := (Finset.insert_nonempty x_hat _).mono Finset.subset_union_left
  have hR' : (greedySearchWithConjugate tie G G' I x_q L k).1.Nonempty := by
    simp only [greedySearchWithConjugate, hR, ↓reduceDIte]
    exact topKByDist_nonempty tie x_q hk hUne
  refine ⟨hR', ?_⟩
  have hsub := (greedySearchWithConjugate_subset_dataset tie G G' hI x_q L k).1
  have hmemD : nearestByDist tie x_q (greedySearchWithConjugate tie G G' I x_q L k).1 hR' ∈ D :=
    hsub (nearestByDist_mem tie x_q _ hR')
  refine isGlobalOptimum_iff.mpr ⟨hmemD, fun x_b hb ↦ ?_⟩
  have hdist : dist (nearestByDist tie x_q (greedySearchWithConjugate tie G G' I x_q L k).1 hR')
      x_q ≤ dist x_g x_q := by
    simp only [greedySearchWithConjugate, hR, ↓reduceDIte]
    rw [nearestByDist_topKByDist_dist_eq tie x_q hk hUne]
    have h1 : dist (nearestByDist tie x_q U hUne) x_q ≤ dist x_hat x_q :=
      nearestByDist_le tie x_q U hUne (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    have h2 : dist x_hat x_q ≤ dist x_g x_q := nearestByDist_le tie x_q _ _ hedge
    exact le_trans h1 h2
  exact le_trans hdist (hg.dist_le hb)

/-- **Unique global optimum `Recall@1 = 1` guarantee of Algorithm 2**: under a unique global
optimum `x_g`, having `(x_l, x_g) ∈ G'` (or `x_l = x_g`) ensures `x_g ∈ R'` and
`recallAtK {x_g} R' 1 = 1`. -/
theorem greedySearchWithConjugate_recall1_eq_one [DecidableEq X] (tie : LinearOrder X)
    {D : Finset X} (G G' : ProximityGraph D) {I : Finset X} (hI : I ⊆ D) (hIne : I.Nonempty)
    {x_q x_g : X} {L k : ℕ} (hL : 0 < L) (hk : 0 < k)
    (hu : IsUniqueGlobalOptimum D x_q x_g)
    (hedge : x_g ∈ insert
      (nearestByDist tie x_q (greedySearch tie G I x_q L k).1
        (greedySearch_result_nonempty tie G hIne x_q hL hk))
      (G'.neighbors (nearestByDist tie x_q (greedySearch tie G I x_q L k).1
        (greedySearch_result_nonempty tie G hIne x_q hL hk)))) :
    x_g ∈ (greedySearchWithConjugate tie G G' I x_q L k).1 ∧
      recallAtK {x_g} (greedySearchWithConjugate tie G G' I x_q L k).1 1 = 1 := by
  obtain ⟨hR', hopt⟩ :=
    greedySearchWithConjugate_recovers_globalOptimum tie G G' hI hIne hL hk
      hu.isGlobalOptimum hedge
  have heq : nearestByDist tie x_q (greedySearchWithConjugate tie G G' I x_q L k).1 hR' = x_g :=
    hu.eq_of_isGlobalOptimum hopt
  have hmem : x_g ∈ (greedySearchWithConjugate tie G G' I x_q L k).1 :=
    heq ▸ nearestByDist_mem tie x_q _ hR'
  exact ⟨hmem, recallAtK_singleton_eq_one_iff.mpr hmem⟩

/-- Helper lemma: for any candidate pool `U ⊆ D` and boundary-strict `k`-NN set `NN_k`, every
accurate $k$-NN present in `U` survives top-`k` truncation `topKByDist tie x_q k U`. -/
theorem topKByDist_inter_eq_of_isStrictKNNSet [DecidableEq X] (tie : LinearOrder X)
    {D NN_k U : Finset X} {x_q : X} {k : ℕ}
    (hNN : IsStrictKNNSet D x_q k NN_k) (hU : U ⊆ D) :
    topKByDist tie x_q k U ∩ NN_k = U ∩ NN_k := by
  apply Finset.Subset.antisymm
  · exact Finset.inter_subset_inter_right (topKByDist_subset tie x_q k U)
  · intro x hx
    rw [Finset.mem_inter] at hx ⊢
    refine ⟨?_, hx.2⟩
    by_contra hnot
    have hcard_top : (topKByDist tie x_q k U).card = k := by
      have hcard_lt : ¬ U.card ≤ k := by
        intro hle
        have hEq : topKByDist tie x_q k U = U := by
          apply Finset.eq_of_subset_of_card_le (topKByDist_subset tie x_q k U)
          rw [card_topKByDist, Nat.min_eq_right hle]
        exact hnot (hEq.symm ▸ hx.1)
      rw [card_topKByDist, Nat.min_eq_left (le_of_not_ge hcard_lt)]
    have hsub_NN : topKByDist tie x_q k U ⊆ NN_k := by
      intro y hy
      by_contra hy_not
      have hlt : dist x x_q < dist y x_q :=
        hNN.dist_lt hx.2 (hU (topKByDist_subset tie x_q k U hy)) hy_not
      have hle : dist y x_q ≤ dist x x_q := topKByDist_dist_le tie x_q k U hy hx.1 hnot
      linarith
    have hEq : topKByDist tie x_q k U = NN_k :=
      Finset.eq_of_subset_of_card_le hsub_NN (by rw [hNN.card_eq, hcard_top])
    exact hnot (hEq.symm ▸ hx.2)

/-- **Top-$k$ recall non-degradation & complementation theorem** (`main.tex:268, 486`): under a
boundary-strict $k$-NNs set `NN_k`, Algorithm 2 retains every accurate $k$-NN found in
`G'[x_hat] ∪ {x_hat} ∪ R`, never decreases `Recall@k` relative to Algorithm 1, and achieves
`Recall@k = 1` whenever `NN_k ⊆ G'[x_hat] ∪ {x_hat} ∪ R`. -/
theorem greedySearchWithConjugate_recallAtK_ge [DecidableEq X] (tie : LinearOrder X)
    {D NN_k : Finset X} (G G' : ProximityGraph D) {I : Finset X} (hI : I ⊆ D) (hIne : I.Nonempty)
    {x_q : X} {L k : ℕ} (hL : 0 < L) (hk : 0 < k)
    (hNN : IsStrictKNNSet D x_q k NN_k) :
    let R := (greedySearch tie G I x_q L k).1
    let R' := (greedySearchWithConjugate tie G G' I x_q L k).1
    let x_l := nearestByDist tie x_q R (greedySearch_result_nonempty tie G hIne x_q hL hk)
    let x_hat := nearestByDist tie x_q (insert x_l (G'.neighbors x_l)) (Finset.insert_nonempty _ _)
    R' ∩ NN_k = (insert x_hat (G'.neighbors x_hat) ∪ R) ∩ NN_k ∧
      recallAtK NN_k R k ≤ recallAtK NN_k R' k ∧
      (NN_k ⊆ insert x_hat (G'.neighbors x_hat) ∪ R → recallAtK NN_k R' k = 1) := by
  have hR := greedySearch_result_nonempty tie G hIne x_q hL hk
  have hR_sub := (greedySearch_subset_dataset tie G hI x_q L k).1
  let x_l := nearestByDist tie x_q (greedySearch tie G I x_q L k).1 hR
  have hxlD : x_l ∈ D := hR_sub (nearestByDist_mem tie x_q _ hR)
  let x_hat := nearestByDist tie x_q (insert x_l (G'.neighbors x_l)) (Finset.insert_nonempty _ _)
  have hxhatD : x_hat ∈ D :=
    Finset.insert_subset hxlD (G'.neighbors_subset x_l) (nearestByDist_mem tie x_q _ _)
  let U := insert x_hat (G'.neighbors x_hat) ∪ (greedySearch tie G I x_q L k).1
  have hU_sub : U ⊆ D :=
    Finset.union_subset (Finset.insert_subset hxhatD (G'.neighbors_subset x_hat)) hR_sub
  have hinter : (greedySearchWithConjugate tie G G' I x_q L k).1 ∩ NN_k = U ∩ NN_k := by
    simp only [greedySearchWithConjugate, hR, ↓reduceDIte]
    exact topKByDist_inter_eq_of_isStrictKNNSet tie hNN hU_sub
  refine ⟨hinter, ?_, ?_⟩
  · apply recallAtK_le_of_inter_subset
    rw [hinter]
    exact Finset.inter_subset_inter_right Finset.subset_union_right
  · intro hsub
    have hNN_sub_R' : NN_k ⊆ (greedySearchWithConjugate tie G G' I x_q L k).1 := by
      intro x hx
      have hxU : x ∈ U ∩ NN_k := Finset.mem_inter.mpr ⟨hsub hx, hx⟩
      rw [← hinter] at hxU
      exact (Finset.mem_inter.mp hxU).1
    exact recallAtK_eq_one_of_subset hk hNN.card_eq hNN_sub_R'

end ConjugateSearch

section ConcreteWitnesses

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def spt (a b : ℝ) : Vec2 :=
  WithLp.toLp 2 ![a, b]

private theorem dist_spt_zero (a b : ℝ) : dist (spt a b) (spt 0 0) = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp only [spt, Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sub_zero, sq_abs]

private theorem spt_ne_of_fst_ne {a₁ b₁ a₂ b₂ : ℝ} (h : a₁ ≠ a₂) : spt a₁ b₁ ≠ spt a₂ b₂ := by
  intro heq
  have h0 : (spt a₁ b₁).ofLp 0 = (spt a₂ b₂).ofLp 0 :=
    congrFun (congrArg WithLp.ofLp heq) 0
  exact h h0

private theorem topKByDist_eq_self_of_card_le {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (tie : LinearOrder X) (x_q : X) {m : ℕ} {S : Finset X} (h : S.card ≤ m) :
    topKByDist tie x_q m S = S := by
  apply Finset.eq_of_subset_of_card_le (topKByDist_subset tie x_q m S)
  rw [card_topKByDist, Nat.min_eq_right h]

/-- **Example 1 phenomenon & conjugate-graph recovery witness** (`main.tex:207, 246-263`):
on a connected 5-point Euclidean proximity graph `x_l — x_2 — x_1 — x_3 — x_g` in `ℝ²` with query
`x_q = x_g = (0, 0)`, initial node `I = {x_1}`, and `L = k = 2`, Algorithm 1 evicts the bridging
node `x_3` due to the candidate capacity `L = 2` and converges to the local optimum `x_l = (1, 0)`
with `Recall@1 = 0` and `Recall@2 = 1 / 2`. Inserting the conjugate edge `(x_l, x_g)` makes
Algorithm 2 recover both `x_g` and `NN_2 = {x_g, x_l}` with `Recall@1 = 1` and `Recall@2 = 1`,
for every tie-breaking order `tie`. -/
theorem example_1_localOptimum_and_conjugate_recovery
    (tie : LinearOrder (EuclideanSpace ℝ (Fin 2))) :
    ∃ (D : Finset (EuclideanSpace ℝ (Fin 2)))
      (G G' : ProximityGraph D)
      (I : Finset (EuclideanSpace ℝ (Fin 2)))
      (x_q x_g x_l : EuclideanSpace ℝ (Fin 2)),
      D.card = 5 ∧ I ⊆ D ∧ I.Nonempty ∧ x_l ≠ x_g ∧
      IsUniqueGlobalOptimum D x_q x_g ∧
      IsStrictKNNSet D x_q 2 {x_g, x_l} ∧
      IsLocalOptimum (greedySearch tie G I x_q 2 2).1 x_q x_l ∧
      x_g ∉ (greedySearch tie G I x_q 2 2).1 ∧
      recallAtK {x_g} (greedySearch tie G I x_q 2 2).1 1 = 0 ∧
      recallAtK {x_g, x_l} (greedySearch tie G I x_q 2 2).1 2 = 1 / 2 ∧
      (greedySearchWithConjugate tie G G' I x_q 2 2).1 = {x_g, x_l} ∧
      recallAtK {x_g} (greedySearchWithConjugate tie G G' I x_q 2 2).1 1 = 1 ∧
      recallAtK {x_g, x_l} (greedySearchWithConjugate tie G G' I x_q 2 2).1 2 = 1 := by
  let xg : Vec2 := spt 0 0
  let xl : Vec2 := spt 1 0
  let x2 : Vec2 := spt 2 0
  let x1 : Vec2 := spt 3 0
  let x3 : Vec2 := spt 4 0
  have hgl : xg ≠ xl := spt_ne_of_fst_ne (by norm_num)
  have hg2 : xg ≠ x2 := spt_ne_of_fst_ne (by norm_num)
  have hg1 : xg ≠ x1 := spt_ne_of_fst_ne (by norm_num)
  have hg3 : xg ≠ x3 := spt_ne_of_fst_ne (by norm_num)
  have hl2 : xl ≠ x2 := spt_ne_of_fst_ne (by norm_num)
  have hl1 : xl ≠ x1 := spt_ne_of_fst_ne (by norm_num)
  have hl3 : xl ≠ x3 := spt_ne_of_fst_ne (by norm_num)
  have h21 : x2 ≠ x1 := spt_ne_of_fst_ne (by norm_num)
  have h23 : x2 ≠ x3 := spt_ne_of_fst_ne (by norm_num)
  have h13 : x1 ≠ x3 := spt_ne_of_fst_ne (by norm_num)
  have hdg : dist xg xg = 0 := dist_self xg
  have hdl : dist xl xg = 1 := by rw [dist_spt_zero]; norm_num
  have hd2 : dist x2 xg = 2 := by
    rw [dist_spt_zero]; have : (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hd1 : dist x1 xg = 3 := by
    rw [dist_spt_zero]; have : (3 : ℝ) ^ 2 + 0 ^ 2 = 3 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hd3 : dist x3 xg = 4 := by
    rw [dist_spt_zero]; have : (4 : ℝ) ^ 2 + 0 ^ 2 = 4 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  let D : Finset Vec2 := {xg, xl, x2, x1, x3}
  let G : ProximityGraph D :=
    { neighbors := fun u ↦
        if u = x1 then {x2, x3}
        else if u = x2 then {xl, x1}
        else if u = xl then {x2}
        else if u = x3 then {x1, xg}
        else if u = xg then {x3}
        else ∅
      neighbors_subset := fun u ↦ by
        split_ifs <;> intro z hz <;>
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz ⊢ <;> tauto
      neighbors_of_notMem := fun u hu ↦ by
        split_ifs with h1 h2 h3 h4 h5
        · exact absurd (h1 ▸ by simp [D]) hu
        · exact absurd (h2 ▸ by simp [D]) hu
        · exact absurd (h3 ▸ by simp [D]) hu
        · exact absurd (h4 ▸ by simp [D]) hu
        · exact absurd (h5 ▸ by simp [D]) hu
        · rfl }
  let G' : ProximityGraph D := (ProximityGraph.empty D).insertEdge xl xg
  let I : Finset Vec2 := {x1}
  have hI_sub : I ⊆ D := Finset.singleton_subset_iff.mpr (by simp [D])
  have hG1 : G.neighbors x1 = {x2, x3} := by simp [G]
  have hG2 : G.neighbors x2 = {xl, x1} := by simp [G, h21]
  have hGl : G.neighbors xl = {x2} := by simp [G, hl1, hl2]
  have hinitC : topKByDist tie xg 2 I = {x1} :=
    topKByDist_eq_self_of_card_le tie xg (by simp [I])
  have htop1 : topKByDist tie xg 2 ({x1} ∪ G.neighbors x1) = {x2, x1} := by
    rw [hG1]
    apply topKByDist_eq_of_isStrictKNNSet tie
    refine isStrictKNNSet_iff.mpr ⟨?_, by simp [h21], ?_⟩
    · intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      tauto
    · intro r hr b hb hnot
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr hnot
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hr with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        simp_all <;> linarith
  have htop2 : topKByDist tie xg 2 ({x2, x1} ∪ G.neighbors x2) = {xl, x2} := by
    rw [hG2]
    apply topKByDist_eq_of_isStrictKNNSet tie
    refine isStrictKNNSet_iff.mpr ⟨?_, by simp [hl2], ?_⟩
    · intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      tauto
    · intro r hr b hb hnot
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr hnot
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hr with rfl | rfl <;> rcases hb with (rfl | rfl) | (rfl | rfl) <;>
        simp_all <;> linarith
  have htop3 : topKByDist tie xg 2 ({xl, x2} ∪ G.neighbors xl) = {xl, x2} := by
    rw [hGl]
    have hu : ({xl, x2} : Finset Vec2) ∪ {x2} = {xl, x2} := by
      ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hu]
    exact topKByDist_eq_self_of_card_le tie xg (by simp [hl2])
  have hfinalC : (greedySearchFinalState tie G I xg 2).candidates = {xl, x2} := by
    unfold greedySearchFinalState
    simp only [hinitC]
    -- Step 1: expand x1
    have hne1 : (({x1} : Finset Vec2) \ ∅).Nonempty := ⟨x1, by simp⟩
    obtain ⟨hC1, hE1, hs1⟩ := greedySearchLoop_step tie G I xg 2 ⟨{x1}, ∅, ∅⟩ _ _ hne1
    rw [hs1]
    have hc1 : nearestByDist tie xg (({x1} : Finset Vec2) \ ∅) hne1 = x1 := by
      simpa using nearestByDist_mem tie xg (({x1} : Finset Vec2) \ ∅) hne1
    simp only [greedySearchStepState, hc1, htop1] at hC1 hE1 ⊢
    -- Step 2: expand x2
    have hdiff2 : ({x2, x1} : Finset Vec2) \ {x1} = {x2} := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hne⟩
        · rfl
        · exact absurd rfl hne
      · rintro rfl; exact ⟨Or.inl rfl, h21⟩
    have hne2 : (({x2, x1} : Finset Vec2) \ insert x1 ∅).Nonempty := by
      change (({x2, x1} : Finset Vec2) \ {x1}).Nonempty
      rw [hdiff2]; exact ⟨x2, by simp⟩
    obtain ⟨hC2, hE2, hs2⟩ := greedySearchLoop_step tie G I xg 2
      ⟨{x2, x1}, insert x1 ∅, ∅ ∪ insert x1 (G.neighbors x1)⟩ hC1 hE1 hne2
    rw [hs2]
    have hc2 : nearestByDist tie xg (({x2, x1} : Finset Vec2) \ insert x1 ∅) hne2 = x2 := by
      have hm := nearestByDist_mem tie xg _ hne2
      change _ ∈ ({x2, x1} : Finset Vec2) \ {x1} at hm
      rw [hdiff2, Finset.mem_singleton] at hm
      exact hm
    simp only [greedySearchStepState, hc2, htop2] at hC2 hE2 ⊢
    -- Step 3: expand xl
    have hdiff3 : ({xl, x2} : Finset Vec2) \ insert x2 (insert x1 ∅) = {xl} := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        or_false, not_or]
      constructor
      · rintro ⟨rfl | rfl, hne2', _⟩
        · rfl
        · exact absurd rfl hne2'
      · rintro rfl; exact ⟨Or.inl rfl, hl2, hl1⟩
    have hne3 : (({xl, x2} : Finset Vec2) \ insert x2 (insert x1 ∅)).Nonempty := by
      rw [hdiff3]; exact ⟨xl, by simp⟩
    obtain ⟨hC3, hE3, hs3⟩ := greedySearchLoop_step tie G I xg 2
      ⟨{xl, x2}, insert x2 (insert x1 ∅),
        (∅ ∪ insert x1 (G.neighbors x1)) ∪ insert x2 (G.neighbors x2)⟩ hC2 hE2 hne3
    rw [hs3]
    have hc3 : nearestByDist tie xg
        (({xl, x2} : Finset Vec2) \ insert x2 (insert x1 ∅)) hne3 = xl :=
      Finset.mem_singleton.mp
        ((Finset.ext_iff.mp hdiff3 _).mp (nearestByDist_mem tie xg _ hne3))
    simp only [greedySearchStepState, hc3, htop3] at hC3 hE3 ⊢
    -- Done: {xl, x2} \ {xl, x2, x1} = ∅
    have hdone : ¬ (({xl, x2} : Finset Vec2) \ insert xl (insert x2 (insert x1 ∅))).Nonempty := by
      rintro ⟨z, hz⟩
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz
      tauto
    rw [greedySearchLoop_done tie G I xg 2 _ hC3 hE3 hdone]
  have hGS : (greedySearch tie G I xg 2 2).1 = {xl, x2} := by
    unfold greedySearch
    simp only [hfinalC]
    exact topKByDist_eq_self_of_card_le tie xg (by simp [hl2])
  have hu_xg : IsUniqueGlobalOptimum D xg xg := by
    refine isUniqueGlobalOptimum_iff.mpr ⟨by simp [D], fun b hb hne ↦ ?_⟩
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · linarith [hdg, hdl]
    · linarith [hdg, hd2]
    · linarith [hdg, hd1]
    · linarith [hdg, hd3]
  have hNN2 : IsStrictKNNSet D xg 2 {xg, xl} := by
    refine isStrictKNNSet_iff.mpr ⟨?_, by simp [hgl], ?_⟩
    · intro z hz; simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    · intro r hr b hb hnot
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr hnot
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hr with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp_all
  have hR_ne : (greedySearch tie G I xg 2 2).1.Nonempty := by rw [hGS]; exact ⟨xl, by simp⟩
  have hxl_pick : nearestByDist tie xg (greedySearch tie G I xg 2 2).1 hR_ne = xl := by
    apply nearestByDist_eq_of_isUniqueGlobalOptimum
    rw [hGS]
    refine isUniqueGlobalOptimum_iff.mpr ⟨by simp, fun b hb hne ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact absurd rfl hne
    · linarith [hdl, hd2]
  have hG'_xl : G'.neighbors xl = {xg} := by
    rw [ProximityGraph.neighbors_insertEdge_self _ (by simp [D]) (by simp [D]),
      ProximityGraph.neighbors_empty]
    rfl
  have hG'_xg : G'.neighbors xg = ∅ := by
    simp [G', ProximityGraph.neighbors_insertEdge_ne _ hgl]
  have hGS' : (greedySearchWithConjugate tie G G' I xg 2 2).1 = {xg, xl} := by
    unfold greedySearchWithConjugate
    simp only [hR_ne, ↓reduceDIte, hxl_pick, hG'_xl]
    have hxhat :
        nearestByDist tie xg ({xl, xg} : Finset Vec2) (Finset.insert_nonempty _ _) = xg := by
      apply nearestByDist_eq_of_isUniqueGlobalOptimum
      refine isUniqueGlobalOptimum_iff.mpr ⟨by simp, fun b hb hne ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · linarith [hdg, hdl]
      · exact absurd rfl hne
    simp only [hxhat, hG'_xg, hGS]
    apply topKByDist_eq_of_isStrictKNNSet tie
    refine isStrictKNNSet_iff.mpr ⟨?_, by simp [hgl], ?_⟩
    · intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      tauto
    · intro r hr b hb hnot
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr hnot
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        or_false] at hb
      rcases hr with rfl | rfl <;> rcases hb with rfl | (rfl | rfl) <;> simp_all
  refine ⟨D, G, G', I, xg, xg, xl, ?_, hI_sub, ⟨x1, by simp [I]⟩, hgl.symm, hu_xg, hNN2,
    ?_, ?_, ?_, ?_, hGS', ?_, ?_⟩
  · simp [D, hgl, hg2, hg1, hg3, hl2, hl1, hl3, h21, h23, h13]
  · rw [hGS]
    refine isLocalOptimum_iff.mpr ⟨by simp, fun z hz ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> linarith [hdl, hd2]
  · rw [hGS]; simp [hgl, hg2]
  · rw [hGS]
    apply recallAtK_eq_zero_of_inter_empty
    ext z; simp [hgl.symm, hg2.symm]
  · rw [hGS, recallAtK_eq_div]
    have hinter : ({xl, x2} : Finset Vec2) ∩ {xg, xl} = {xl} := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rfl
        · rcases h with h | h
          · exact absurd h.symm hg2
          · exact absurd h.symm hl2
      · rintro rfl; exact ⟨Or.inl rfl, Or.inr rfl⟩
    rw [hinter]; norm_num
  · rw [hGS']
    exact recallAtK_singleton_eq_one_iff.mpr (by simp)
  · rw [hGS']
    exact recallAtK_eq_one_of_subset (by norm_num) (by simp [hgl]) (Finset.Subset.refl _)

/-- **Connected-graph GreedySearch counterexample to Theorem 4.1 (`main.tex:297-303`) with
boundary ties**: on the undirected connected path `p₀ — p₃ — p₁ — p₂` in `ℝ²` (`p₀=(0,0)`,
`p₁=(1,0)`, `p₂=(-1,0)`, `p₃=(2,0)`), running Algorithm 1 (`greedySearch tie G {p₁} p₀ 2 2`)
produces `ANN_2 = {p₁, p₂}` for EVERY tie-breaker `tie`, giving `Recall@2 = 1 / 2 > 0` against
the accurate 2-NN set `NN_2 = {p₀, p₁}` with local optimum `x_l = p₂ ∉ NN_2`. -/
theorem theorem_4_1_greedySearch_tie_counterexample
    (tie : LinearOrder (EuclideanSpace ℝ (Fin 2))) :
    ∃ (D NN_k : Finset (EuclideanSpace ℝ (Fin 2)))
      (G : ProximityGraph D)
      (I : Finset (EuclideanSpace ℝ (Fin 2)))
      (x_q x_l : EuclideanSpace ℝ (Fin 2)),
      D.card = 4 ∧ I ⊆ D ∧ I.Nonempty ∧
      IsKNNSet D x_q 2 NN_k ∧
      (greedySearch tie G I x_q 2 2).1.card = 2 ∧
      IsLocalOptimum (greedySearch tie G I x_q 2 2).1 x_q x_l ∧
      0 < recallAtK NN_k (greedySearch tie G I x_q 2 2).1 2 ∧
      x_l ∉ NN_k := by
  let p₀ : Vec2 := spt 0 0
  let p₁ : Vec2 := spt 1 0
  let p₂ : Vec2 := spt (-1) 0
  let p₃ : Vec2 := spt 2 0
  have h01 : p₀ ≠ p₁ := spt_ne_of_fst_ne (by norm_num)
  have h02 : p₀ ≠ p₂ := spt_ne_of_fst_ne (by norm_num)
  have h03 : p₀ ≠ p₃ := spt_ne_of_fst_ne (by norm_num)
  have h12 : p₁ ≠ p₂ := spt_ne_of_fst_ne (by norm_num)
  have h13 : p₁ ≠ p₃ := spt_ne_of_fst_ne (by norm_num)
  have h23 : p₂ ≠ p₃ := spt_ne_of_fst_ne (by norm_num)
  have hd1 : dist p₁ p₀ = 1 := by rw [dist_spt_zero]; norm_num
  have hd2 : dist p₂ p₀ = 1 := by rw [dist_spt_zero]; norm_num
  have hd3 : dist p₃ p₀ = 2 := by
    rw [dist_spt_zero]; have : (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  let D : Finset Vec2 := {p₀, p₁, p₂, p₃}
  let NN_k : Finset Vec2 := {p₀, p₁}
  let G : ProximityGraph D :=
    { neighbors := fun u ↦
        if u = p₁ then {p₂, p₃}
        else if u = p₂ then {p₁}
        else if u = p₃ then {p₀, p₁}
        else if u = p₀ then {p₃}
        else ∅
      neighbors_subset := fun u ↦ by
        split_ifs <;> intro z hz <;>
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz ⊢ <;> tauto
      neighbors_of_notMem := fun u hu ↦ by
        split_ifs with h1 h2 h3 h4
        · exact absurd (h1 ▸ by simp [D]) hu
        · exact absurd (h2 ▸ by simp [D]) hu
        · exact absurd (h3 ▸ by simp [D]) hu
        · exact absurd (h4 ▸ by simp [D]) hu
        · rfl }
  let I : Finset Vec2 := {p₁}
  have hG1 : G.neighbors p₁ = {p₂, p₃} := by simp [G]
  have hG2 : G.neighbors p₂ = {p₁} := by simp [G, h12.symm]
  have hinitC : topKByDist tie p₀ 2 I = {p₁} :=
    topKByDist_eq_self_of_card_le tie p₀ (by simp [I])
  have htop1 : topKByDist tie p₀ 2 ({p₁} ∪ G.neighbors p₁) = {p₁, p₂} := by
    rw [hG1]
    apply topKByDist_eq_of_isStrictKNNSet tie
    refine isStrictKNNSet_iff.mpr ⟨?_, by simp [h12], ?_⟩
    · intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      tauto
    · intro r hr b hb hnot
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr hnot
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hr with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all
  have htop2 : topKByDist tie p₀ 2 ({p₁, p₂} ∪ G.neighbors p₂) = {p₁, p₂} := by
    rw [hG2]
    have hu : ({p₁, p₂} : Finset Vec2) ∪ {p₁} = {p₁, p₂} := by
      ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hu]
    exact topKByDist_eq_self_of_card_le tie p₀ (by simp [h12])
  have hfinalC : (greedySearchFinalState tie G I p₀ 2).candidates = {p₁, p₂} := by
    unfold greedySearchFinalState
    simp only [hinitC]
    have hne1 : (({p₁} : Finset Vec2) \ ∅).Nonempty := ⟨p₁, by simp⟩
    obtain ⟨hC1, hE1, hs1⟩ := greedySearchLoop_step tie G I p₀ 2 ⟨{p₁}, ∅, ∅⟩ _ _ hne1
    rw [hs1]
    have hc1 : nearestByDist tie p₀ (({p₁} : Finset Vec2) \ ∅) hne1 = p₁ := by
      simpa using nearestByDist_mem tie p₀ (({p₁} : Finset Vec2) \ ∅) hne1
    simp only [greedySearchStepState, hc1, htop1] at hC1 hE1 ⊢
    have hdiff2 : ({p₁, p₂} : Finset Vec2) \ insert p₁ ∅ = {p₂} := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        or_false]
      constructor
      · rintro ⟨rfl | rfl, hne⟩
        · exact absurd rfl hne
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, h12.symm⟩
    have hne2 : (({p₁, p₂} : Finset Vec2) \ insert p₁ ∅).Nonempty := by
      rw [hdiff2]; exact ⟨p₂, by simp⟩
    obtain ⟨hC2, hE2, hs2⟩ := greedySearchLoop_step tie G I p₀ 2
      ⟨{p₁, p₂}, insert p₁ ∅, ∅ ∪ insert p₁ (G.neighbors p₁)⟩ hC1 hE1 hne2
    rw [hs2]
    have hc2 : nearestByDist tie p₀ (({p₁, p₂} : Finset Vec2) \ insert p₁ ∅) hne2 = p₂ :=
      Finset.mem_singleton.mp
        ((Finset.ext_iff.mp hdiff2 _).mp (nearestByDist_mem tie p₀ _ hne2))
    simp only [greedySearchStepState, hc2, htop2] at hC2 hE2 ⊢
    have hdone : ¬ (({p₁, p₂} : Finset Vec2) \ insert p₂ (insert p₁ ∅)).Nonempty := by
      rintro ⟨z, hz⟩
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz
      tauto
    rw [greedySearchLoop_done tie G I p₀ 2 _ hC2 hE2 hdone]
  have hGS : (greedySearch tie G I p₀ 2 2).1 = {p₁, p₂} := by
    unfold greedySearch
    simp only [hfinalC]
    exact topKByDist_eq_self_of_card_le tie p₀ (by simp [h12])
  refine ⟨D, NN_k, G, I, p₀, p₂, ?_, Finset.singleton_subset_iff.mpr (by simp [D]),
    ⟨p₁, by simp [I]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [D, h01, h02, h03, h12, h13, h23]
  · refine isKNNSet_iff.mpr ⟨?_, by simp [NN_k, h01], ?_⟩
    · intro z hz; simp only [NN_k, D, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    · intro r hr b hb hnot
      simp only [NN_k, Finset.mem_insert, Finset.mem_singleton] at hr hnot
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hr with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> simp_all
  · rw [hGS]; simp [h12]
  · rw [hGS]
    refine isLocalOptimum_iff.mpr ⟨by simp, fun x hx ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> linarith [hd1, hd2]
  · rw [hGS, recallAtK_pos_iff (by norm_num)]
    exact ⟨p₁, Finset.mem_inter.mpr ⟨by simp, by simp [NN_k]⟩⟩
  · simp [NN_k, h02.symm, h12.symm]

end ConcreteWitnesses

end Papers.arxiv_2506_13144
