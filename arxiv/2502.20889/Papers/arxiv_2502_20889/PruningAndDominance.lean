module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shawxing Kwok, "A Faster Algorithm for
   Maximum Weight Matching on Unrestricted Bipartite Graphs", arXiv:2502.20889,
   https://arxiv.org/abs/2502.20889. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20889.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.WithBot
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge Pruning and Slack Dominance for `arXiv:2502.20889`

Formalizes Sections 4.2, 4.3 (dominance core), and 4.7 of Shawxing Kwok,
*A Faster Algorithm for Maximum Weight Matching on Unrestricted Bipartite Graphs*
(`arXiv:2502.20889`, `main.tex`).

## Main definitions

* `IsTopKPruned`: `G'` retains the top `min (|G.Adj[l]|) k` heaviest incident edges for each
  `l ∈ L` (`main.tex:625`).
* `pruneTopK`: concrete weight-descending top-`k` edge pruning construction (`main.tex:739–742`).
* `activeRight`: right vertices incident to at least one edge of `G`.

## Main results

* `isTopKPruned_pruneTopK`: `pruneTopK G w k` satisfies `IsTopKPruned G _ w k`.
* `theorem_4_2_1`: **Theorem 4.2.1** (`main.tex:625`): retaining at most the top `|L|` heaviest
  edges per left vertex preserves the maximum matching weight `w(M₁) = w(M₂)`.
* `isMaxWeightMatching_of_pruned`: any MWM of the pruned graph `G'` is also an MWM of `G`.
* `corollary_4_2_2`: **Corollary 4.2.2** (`main.tex:637`): the pruned graph has at most
  `min |E| |L|²` edges (in particular `≤ |L|²`).
* `card_activeRight_le_edges`: the number of non-isolated right vertices after pruning is at most
  `min |E| |L|²`.
* `lemma_4_3_1_min_eq`, `lemma_4_3_1_cases`, `lemma_4_3_1_preserves_feasibility`:
  **Lemma 4.3.1** (`main.tex:643`): edge dominance and ignorability when an unmatched vertex `r₁`
  has slack `≤` that of `r₂`.
* `virtual_edge_slack_dominance`: core dominance inequality of **Theorem 4.3.2** (`main.tex:672`):
  for an unmatched `r'` with `r'.h = 0` and `0 ≤ w'(l, r')`, every virtual edge `(l, r)` (`r ≠ r'`,
  `0 ≤ r.h`, `w'(l, r) = 0`) is dominated by `(l, r')`.
* `descending_adj_tail_dominance`: **Section 4.7 Further Optional Optimization** (`main.tex:1046`):
  in a descending-weight adjacency list, once an unmatched `r` is encountered, all subsequent
  neighbors `r'` are dominated by `r` and ignorable by Lemma 4.3.1.
* `linear_R_exceeds_min_bound`: exhibits the concrete family `|L| = k`, `|R| = |E| = k³` showing
  that literal `Θ(|R|)` per-BFS loops (`main.tex:786, 1020, 1037, 1040`) exceed
  `C * min(|L|³ + |E|, |L| * |E| + |L|² * log₂(|L| + 2))` for large `k` unless isolated right
  vertices are removed after pruning or sparse resets are used.
-/

public section

namespace Papers.arxiv_2502_20889

open Finset
open Cslib.Algorithms.Lean.MaxFlow

/-! ### Section 4.2: Removing Redundant Edges (`main.tex:623–640`) -/

section Pruning

variable {L R α : Type*}

/-- `G'` is obtained from `(G, w)` by retaining, for each `l ∈ L`, exactly `min |G.Adj[l]| k`
heaviest incident edges (`main.tex:625`). -/
structure IsTopKPruned [Fintype R] [LE α]
    (G G' : L × R → Bool) (w : L × R → α) (k : ℕ) : Prop where
  /-- Every edge of `G'` is an edge of `G`. -/
  sub : ∀ e, G' e = true → G e = true
  /-- Each left vertex keeps `min (|G.Adj[l]|) k` neighbors. -/
  card_eq : ∀ l : L, (leftAdj G' l).card = min (leftAdj G l).card k
  /-- Every retained edge incident to `l` is at least as heavy as every discarded edge. -/
  top : ∀ l r₁ r₂, G' (l, r₁) = true → G (l, r₂) = true → G' (l, r₂) = false →
    w (l, r₂) ≤ w (l, r₁)

/-- Sorted descending adjacency list of `l` truncated to at most `k` heaviest edges. -/
@[expose] noncomputable def topKAdjList [Fintype R] [LinearOrder α]
    (G : L × R → Bool) (w : L × R → α) (k : ℕ) (l : L) : List R := by
  classical
  exact ((leftAdj G l).toList.mergeSort (fun r₁ r₂ => decide (w (l, r₂) ≤ w (l, r₁)))).take k

/-- Concrete top-`k` pruned graph retaining the `k` heaviest edges incident to each `l ∈ L`. -/
@[expose] noncomputable def pruneTopK [Fintype R] [LinearOrder α]
    (G : L × R → Bool) (w : L × R → α) (k : ℕ) : L × R → Bool :=
  fun e => by
    classical
    exact decide (e.2 ∈ topKAdjList G w k e.1)

/-- Membership in `pruneTopK G w k` corresponds to membership in `topKAdjList G w k`. -/
theorem pruneTopK_eq_true_iff [Fintype R] [LinearOrder α]
    (G : L × R → Bool) (w : L × R → α) (k : ℕ) (l : L) (r : R) :
    pruneTopK G w k (l, r) = true ↔ r ∈ topKAdjList G w k l := by
  classical
  simp [pruneTopK]

/-- Every adjacency list produced by `topKAdjList` is duplicate-free. -/
theorem nodup_topKAdjList [Fintype R] [LinearOrder α]
    (G : L × R → Bool) (w : L × R → α) (k : ℕ) (l : L) :
    (topKAdjList G w k l).Nodup := by
  classical
  unfold topKAdjList
  exact ((List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)).take

/-- Every adjacency list produced by `topKAdjList` has length at most `k`. -/
theorem length_topKAdjList_le [Fintype R] [LinearOrder α]
    (G : L × R → Bool) (w : L × R → α) (k : ℕ) (l : L) :
    (topKAdjList G w k l).length ≤ k := by
  classical
  unfold topKAdjList
  exact List.length_take_le k _

/-- The concrete `pruneTopK` construction satisfies `IsTopKPruned`. -/
theorem isTopKPruned_pruneTopK [Fintype R] [LinearOrder α]
    (G : L × R → Bool) (w : L × R → α) (k : ℕ) :
    IsTopKPruned G (pruneTopK G w k) w k := by
  classical
  let leR (l : L) (r₁ r₂ : R) : Bool := decide (w (l, r₂) ≤ w (l, r₁))
  have htrans : ∀ l a b c, leR l a b = true → leR l b c = true → leR l a c = true := by
    intro l a b c hab hbc
    simp only [leR, decide_eq_true_eq] at hab hbc ⊢
    exact hbc.trans hab
  have htotal : ∀ l a b, (leR l a b || leR l b a) = true := by
    intro l a b
    simp only [leR, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total (w (l, b)) (w (l, a))
  have hperm : ∀ l, ((leftAdj G l).toList.mergeSort (leR l)).Perm (leftAdj G l).toList :=
    fun l => List.mergeSort_perm _ _
  have hnodup_sorted : ∀ l, ((leftAdj G l).toList.mergeSort (leR l)).Nodup :=
    fun l => (hperm l).nodup_iff.mpr (Finset.nodup_toList _)
  have hsorted : ∀ l, ((leftAdj G l).toList.mergeSort (leR l)).Pairwise
      (fun a b => leR l a b = true) :=
    fun l => List.pairwise_mergeSort (htrans l) (htotal l) _
  have htop_eq : ∀ l, topKAdjList G w k l = ((leftAdj G l).toList.mergeSort (leR l)).take k := by
    intro l; rfl
  have hmem_prune : ∀ l r, pruneTopK G w k (l, r) = true ↔ r ∈ topKAdjList G w k l := by
    intro l r; simp [pruneTopK]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨l, r⟩ hpr
    have hr : r ∈ topKAdjList G w k l := (hmem_prune l r).mp hpr
    rw [htop_eq] at hr
    have hmem_s : r ∈ (leftAdj G l).toList.mergeSort (leR l) := List.mem_of_mem_take hr
    exact mem_leftAdj.mp (Finset.mem_toList.mp ((hperm l).subset hmem_s))
  · intro l
    have hnd : (topKAdjList G w k l).Nodup := by
      rw [htop_eq]
      exact (hnodup_sorted l).take
    have hset : leftAdj (pruneTopK G w k) l = (topKAdjList G w k l).toFinset := by
      ext r
      simp [mem_leftAdj, hmem_prune]
    rw [hset, List.toFinset_card_of_nodup hnd, htop_eq, List.length_take,
      (hperm l).length_eq, Finset.length_toList, Nat.min_comm]
  · intro l r₁ r₂ h₁ h₂ hnot₂
    have hr₁ : r₁ ∈ ((leftAdj G l).toList.mergeSort (leR l)).take k := by
      rw [← htop_eq]
      exact (hmem_prune l r₁).mp h₁
    have hr₂_not : r₂ ∉ ((leftAdj G l).toList.mergeSort (leR l)).take k := by
      intro hmem
      have : pruneTopK G w k (l, r₂) = true := (hmem_prune l r₂).mpr (by rwa [htop_eq])
      rw [hnot₂] at this
      exact Bool.false_ne_true this
    have hr₂_mem : r₂ ∈ (leftAdj G l).toList.mergeSort (leR l) :=
      (hperm l).symm.subset (Finset.mem_toList.mpr (mem_leftAdj.mpr h₂))
    have hr₂_drop : r₂ ∈ ((leftAdj G l).toList.mergeSort (leR l)).drop k := by
      rw [← List.take_append_drop k ((leftAdj G l).toList.mergeSort (leR l))] at hr₂_mem
      exact (List.mem_append.mp hr₂_mem).resolve_left hr₂_not
    have hpw := hsorted l
    rw [← List.take_append_drop k ((leftAdj G l).toList.mergeSort (leR l)),
      List.pairwise_append] at hpw
    have hle := hpw.2.2 r₁ hr₁ r₂ hr₂_drop
    simpa only [leR, decide_eq_true_eq] using hle

/-- Every edge retained by `pruneTopK G w k` belongs to `G`. -/
theorem pruneTopK_subset [Fintype R] [LinearOrder α]
    (G : L × R → Bool) (w : L × R → α) (k : ℕ) (e : L × R) (h : pruneTopK G w k e = true) :
    G e = true :=
  (isTopKPruned_pruneTopK G w k).sub e h

/-- Single-edge replacement step in the proof of **Theorem 4.2.1** (`main.tex:627–636`):
any matching `M` of `G` can be transformed into a matching `M'` of the top-`|L|` pruned graph `G'`
with `matchingWeight w M ≤ matchingWeight w M'`. -/
theorem exists_pruned_matching_ge [Fintype L] [Fintype R]
    [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    {G G' : L × R → Bool} {w : L × R → α}
    (hpruned : IsTopKPruned G G' w (Fintype.card L))
    {M : Finset (L × R)} (hM : IsMatching G M) :
    ∃ M' : Finset (L × R), IsMatching G' M' ∧ matchingWeight w M ≤ matchingWeight w M' := by
  classical
  suffices h : ∀ n : ℕ, ∀ M : Finset (L × R), IsMatching G M →
      (M \ edgeFinset G').card = n →
      ∃ M' : Finset (L × R), IsMatching G' M' ∧ matchingWeight w M ≤ matchingWeight w M' from
    h _ M hM rfl
  intro n
  induction n with
  | zero =>
    intro M hM hcard
    have hsub : M ⊆ edgeFinset G' :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
    refine ⟨M, ⟨fun e he => mem_edgeFinset.mp (hsub he), hM.2.1, hM.2.2⟩, le_rfl⟩
  | succ k ih =>
    intro M hM hcard
    have hne : (M \ edgeFinset G').Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨l, r⟩, hlr_diff⟩ := hne
    have hlrM : (l, r) ∈ M := (Finset.mem_sdiff.mp hlr_diff).1
    have hlr_notG' : G' (l, r) = false := by
      have hnot := (Finset.mem_sdiff.mp hlr_diff).2
      rw [mem_edgeFinset] at hnot
      exact Bool.eq_false_iff.mpr hnot
    have hlrG : G (l, r) = true := hM.1 (l, r) hlrM
    -- Show `(leftAdj G' l).card = Fintype.card L` since `(l, r)` was discarded.
    have hsub_adj : leftAdj G' l ⊆ leftAdj G l :=
      fun x hx => mem_leftAdj.mpr (hpruned.sub (l, x) (mem_leftAdj.mp hx))
    have hssub : leftAdj G' l ⊂ leftAdj G l := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub_adj, ?_⟩
      intro heq
      have : r ∈ leftAdj G' l := heq ▸ mem_leftAdj.mpr hlrG
      rw [mem_leftAdj, hlr_notG'] at this
      exact Bool.false_ne_true this
    have hlt_adj : (leftAdj G' l).card < (leftAdj G l).card := Finset.card_lt_card hssub
    have hcard_adj : (leftAdj G' l).card = Fintype.card L := by
      have hmin := hpruned.card_eq l
      omega
    -- Count matched right vertices other than `r`: at most `|L| - 1`, so some `r' ∈ leftAdj G' l`
    -- is unmatched in `M`.
    have hr_matched : r ∈ matchedRight M := mem_matchedRight.mpr ⟨l, hlrM⟩
    have hcard_M_le : M.card ≤ Fintype.card L := hM.card_le_card_left
    have hcard_MR : (matchedRight M).card = M.card := card_matchedRight hM
    have hcard_MR_erase : ((matchedRight M).erase r).card < Fintype.card L := by
      have hpos : 0 < (matchedRight M).card := Finset.card_pos.mpr ⟨r, hr_matched⟩
      rw [Finset.card_erase_of_mem hr_matched]
      omega
    have hnot_sub : ¬ leftAdj G' l ⊆ (matchedRight M).erase r := by
      intro hle
      have := Finset.card_le_card hle
      omega
    obtain ⟨r', hr'_adj, hr'_not_erase⟩ := Finset.not_subset.mp hnot_sub
    have hr'_ne_r : r' ≠ r := by
      intro heq
      subst heq
      have : G' (l, r') = true := mem_leftAdj.mp hr'_adj
      rw [hlr_notG'] at this
      exact Bool.false_ne_true this
    have hr'_unmatched : r' ∉ matchedRight M := fun hm =>
      hr'_not_erase (Finset.mem_erase.mpr ⟨hr'_ne_r, hm⟩)
    -- Replace `(l, r)` with `(l, r')`.
    let M₁ : Finset (L × R) := insert (l, r') (M.erase (l, r))
    have hlr'_G' : G' (l, r') = true := mem_leftAdj.mp hr'_adj
    have hlr'_G : G (l, r') = true := hpruned.sub (l, r') hlr'_G'
    have hlr'_notM : (l, r') ∉ M.erase (l, r) := fun hm =>
      hr'_unmatched (mem_matchedRight.mpr ⟨l, (Finset.mem_erase.mp hm).2⟩)
    have hM₁ : IsMatching G M₁ := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact hlr'_G
        · exact hM.1 e (Finset.mem_erase.mp he').2
      · intro u v₁ v₂ h₁ h₂
        rcases Finset.mem_insert.mp h₁ with h₁' | h₁' <;>
          rcases Finset.mem_insert.mp h₂ with h₂' | h₂'
        · exact (Prod.mk.inj (h₁'.trans h₂'.symm)).2
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁'
          have hv₂ := hM.2.1 u v₂ r (Finset.mem_erase.mp h₂').2 hlrM
          exact absurd (show (u, v₂) = (u, r) from congrArg (u, ·) hv₂) (Finset.mem_erase.mp h₂').1
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂'
          have hv₁ := hM.2.1 u v₁ r (Finset.mem_erase.mp h₁').2 hlrM
          exact absurd (show (u, v₁) = (u, r) from congrArg (u, ·) hv₁) (Finset.mem_erase.mp h₁').1
        · exact hM.2.1 u v₁ v₂ (Finset.mem_erase.mp h₁').2 (Finset.mem_erase.mp h₂').2
      · intro u₁ u₂ v h₁ h₂
        rcases Finset.mem_insert.mp h₁ with h₁' | h₁' <;>
          rcases Finset.mem_insert.mp h₂ with h₂' | h₂'
        · exact (Prod.mk.inj (h₁'.trans h₂'.symm)).1
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁'
          exact absurd (mem_matchedRight.mpr ⟨u₂, (Finset.mem_erase.mp h₂').2⟩) hr'_unmatched
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂'
          exact absurd (mem_matchedRight.mpr ⟨u₁, (Finset.mem_erase.mp h₁').2⟩) hr'_unmatched
        · exact hM.2.2 u₁ u₂ v (Finset.mem_erase.mp h₁').2 (Finset.mem_erase.mp h₂').2
    have hwt : matchingWeight w M ≤ matchingWeight w M₁ := by
      have hle_edge : w (l, r) ≤ w (l, r') := hpruned.top l r' r hlr'_G' hlrG hlr_notG'
      rw [matchingWeight_insert w hlr'_notM, ← add_matchingWeight_erase w hlrM]
      exact add_le_add hle_edge le_rfl
    have hdiff_eq : M₁ \ edgeFinset G' = (M \ edgeFinset G').erase (l, r) := by
      ext e
      simp only [M₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, mem_edgeFinset]
      constructor
      · rintro ⟨rfl | ⟨hne, heM⟩, hnot⟩
        · exact absurd hlr'_G' hnot
        · exact ⟨hne, heM, hnot⟩
      · rintro ⟨hne, heM, hnot⟩
        exact ⟨Or.inr ⟨hne, heM⟩, hnot⟩
    have hcard₁ : (M₁ \ edgeFinset G').card = k := by
      rw [hdiff_eq, Finset.card_erase_of_mem hlr_diff, hcard]
      omega
    obtain ⟨M', hM', hwt'⟩ := ih M₁ hM₁ hcard₁
    exact ⟨M', hM', hwt.trans hwt'⟩

/-- **Theorem 4.2.1** (`main.tex:625`):
Let `M₁` be an MWM in `(G, w)` and let `G'` retain the top `min (|G.Adj[l]|) |L|` heaviest edges
incident to each `l ∈ L`. For any MWM `M₂` in `(G', w)`, we have `w(M₁) = w(M₂)`. -/
theorem theorem_4_2_1 [Fintype L] [Fintype R]
    [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    {G G' : L × R → Bool} {w : L × R → α}
    (hpruned : IsTopKPruned G G' w (Fintype.card L))
    {M₁ M₂ : Finset (L × R)}
    (hM₁ : IsMaxWeightMatching G w M₁) (hM₂ : IsMaxWeightMatching G' w M₂) :
    matchingWeight w M₁ = matchingWeight w M₂ := by
  have hle₁ : matchingWeight w M₂ ≤ matchingWeight w M₁ :=
    hM₁.2 M₂ (isMatching_mono hpruned.sub hM₂.1)
  obtain ⟨M', hM', hwt'⟩ := exists_pruned_matching_ge hpruned hM₁.1
  have hle₂ : matchingWeight w M₁ ≤ matchingWeight w M₂ := hwt'.trans (hM₂.2 M' hM')
  exact le_antisymm hle₂ hle₁

/-- Any maximum weight matching of the top-`|L|` pruned graph `G'` is also a maximum weight
matching of the original graph `G` (`main.tex:625–636`). -/
theorem isMaxWeightMatching_of_pruned [Fintype L] [Fintype R]
    [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    {G G' : L × R → Bool} {w : L × R → α}
    (hpruned : IsTopKPruned G G' w (Fintype.card L))
    {M₂ : Finset (L × R)} (hM₂ : IsMaxWeightMatching G' w M₂) :
    IsMaxWeightMatching G w M₂ := by
  refine ⟨isMatching_mono hpruned.sub hM₂.1, fun M hM => ?_⟩
  obtain ⟨M', hM', hwt'⟩ := exists_pruned_matching_ge hpruned hM
  exact hwt'.trans (hM₂.2 M' hM')

/-- **Corollary 4.2.2** (`main.tex:637`):
After top-`|L|` edge pruning, the number of edges in the bipartite graph is at most `|L|²` (and at
most `min |E| |L|²`). -/
theorem corollary_4_2_2 [Fintype L] [Fintype R] [LE α]
    {G G' : L × R → Bool} {w : L × R → α}
    (hpruned : IsTopKPruned G G' w (Fintype.card L)) :
    (edgeFinset G').card ≤ min (edgeFinset G).card ((Fintype.card L) ^ 2) := by
  refine le_min ?_ ?_
  · exact Finset.card_le_card fun e he =>
      mem_edgeFinset.mpr (hpruned.sub e (mem_edgeFinset.mp he))
  · rw [card_edgeFinset_eq_sum_leftAdj]
    calc ∑ l : L, (leftAdj G' l).card
        ≤ ∑ _ : L, Fintype.card L := Finset.sum_le_sum fun l _ => by
          rw [hpruned.card_eq l]
          exact Nat.min_le_right _ _
      _ = (Fintype.card L) ^ 2 := by simp [Finset.sum_const, sq]

/-- Right vertices incident to at least one edge of `G`. -/
@[expose] def activeRight [Fintype L] [Fintype R] (G : L × R → Bool) : Finset R :=
  Finset.univ.filter fun r => ∃ l : L, G (l, r) = true

/-- The number of non-isolated right vertices is at most the number of edges of `G`. -/
theorem card_activeRight_le_edgeFinset [Fintype L] [Fintype R] (G : L × R → Bool) :
    (activeRight G).card ≤ (edgeFinset G).card := by
  classical
  have hsub : activeRight G ⊆ (edgeFinset G).image Prod.snd := by
    intro r hr
    obtain ⟨l, hlr⟩ := (Finset.mem_filter.mp hr).2
    exact Finset.mem_image.mpr ⟨(l, r), mem_edgeFinset.mpr hlr, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- After top-`|L|` edge pruning, removing newly isolated right vertices leaves at most
`min |E| |L|²` active right vertices. -/
theorem card_activeRight_pruned_le [Fintype L] [Fintype R] [LE α]
    {G G' : L × R → Bool} {w : L × R → α}
    (hpruned : IsTopKPruned G G' w (Fintype.card L)) :
    (activeRight G').card ≤ min (edgeFinset G).card ((Fintype.card L) ^ 2) :=
  (card_activeRight_le_edgeFinset G').trans (corollary_4_2_2 hpruned)

end Pruning

/-! ### Section 4.3 & Section 4.7: Edge Dominance and Virtual-Edge Elimination -/

section Dominance

variable {L R α : Type*}

/-- **Lemma 4.3.1 (minimum-slack invariance)** (`main.tex:643–670`):
If `d₁ = l.h + r₁.h - w(l, r₁) ≤ d₂ = l.h + r₂.h - w(l, r₂)`, then relaxing `(l, r₁)` while
ignoring `(l, r₂)` yields the exact same pairwise minimum slack as relaxing both edges:
`min (min s₁ d₁) (min s₂ d₂) = min (min s₁ d₁) s₂`. In particular, `δ` is unchanged. -/
theorem lemma_4_3_1_min_eq [Add α] [Sub α] [LinearOrder α]
    {w : L × R → α} {hL : L → α} {hR : R → α}
    {l : L} {r₁ r₂ : R} (s₁ s₂ : WithTop α)
    (hdom : hL l + hR r₁ - w (l, r₁) ≤ hL l + hR r₂ - w (l, r₂)) :
    min (min s₁ (↑(hL l + hR r₁ - w (l, r₁)) : WithTop α))
        (min s₂ (↑(hL l + hR r₂ - w (l, r₂)) : WithTop α)) =
      min (min s₁ (↑(hL l + hR r₁ - w (l, r₁)) : WithTop α)) s₂ := by
  have hle : min s₁ (↑(hL l + hR r₁ - w (l, r₁)) : WithTop α) ≤
      (↑(hL l + hR r₂ - w (l, r₂)) : WithTop α) :=
    le_trans (min_le_right _ _) (WithTop.coe_le_coe.mpr hdom)
  rw [min_comm s₂, ← min_assoc, min_eq_left hle]

/-- **Lemma 4.3.1 (case-by-case priority comparison)** (`main.tex:661–667`):
Under `d₁ ≤ d₂`:
1. If `s₁ ≤ s₂`, then both relaxing and ignoring `(l, r₂)` preserve `s₁' ≤ s₂'`.
2. If `s₂ < s₁` and `s₂ ≤ d₂`, ignoring `(l, r₂)` gives the identical slack `min s₂ d₂ = s₂`.
3. If `s₂ < s₁` and `d₂ < s₂`, both relaxing and ignoring `(l, r₂)` give `s₁' ≤ s₂'`. -/
theorem lemma_4_3_1_cases [LinearOrder α] {d₁ d₂ : α} (s₁ s₂ : WithTop α) (hdom : d₁ ≤ d₂) :
    (s₁ ≤ s₂ → min s₁ (d₁ : WithTop α) ≤ min s₂ (d₂ : WithTop α) ∧
        min s₁ (d₁ : WithTop α) ≤ s₂) ∧
    (s₂ ≤ (d₂ : WithTop α) → min s₂ (d₂ : WithTop α) = s₂) ∧
    ((d₂ : WithTop α) < s₂ → min s₁ (d₁ : WithTop α) ≤ min s₂ (d₂ : WithTop α) ∧
        min s₁ (d₁ : WithTop α) ≤ s₂) := by
  have hcoe : (d₁ : WithTop α) ≤ (d₂ : WithTop α) := WithTop.coe_le_coe.mpr hdom
  refine ⟨fun h12 => ⟨min_le_min h12 hcoe, le_trans (min_le_left _ _) h12⟩,
    fun hle => min_eq_left hle, fun hlt => ?_⟩
  have h1 : min s₁ (d₁ : WithTop α) ≤ (d₂ : WithTop α) := le_trans (min_le_right _ _) hcoe
  exact ⟨le_min (h1.trans hlt.le) h1, h1.trans hlt.le⟩

/-- **Lemma 4.3.1 (feasibility preservation for ignored edges)** (`main.tex:643–670`):
If `d₁ ≤ d₂` and a dual step satisfies `δ ≤ min s₁ d₁`, then `δ ≤ d₂`, so ignoring `(l, r₂)` never
causes a dual adjustment to violate feasibility `l.h' + r₂.h' ≥ w(l, r₂)`. -/
theorem lemma_4_3_1_preserves_feasibility [Add α] [Sub α] [LinearOrder α]
    {w : L × R → α} {hL : L → α} {hR : R → α}
    {l : L} {r₁ r₂ : R} {s₁ : WithTop α} {δ : α}
    (hdom : hL l + hR r₁ - w (l, r₁) ≤ hL l + hR r₂ - w (l, r₂))
    (hδ : (δ : WithTop α) ≤ min s₁ (↑(hL l + hR r₁ - w (l, r₁)) : WithTop α)) :
    δ ≤ hL l + hR r₂ - w (l, r₂) :=
  (WithTop.coe_le_coe.mp (hδ.trans (min_le_right _ _))).trans hdom

/-- Core dominance inequality of **Theorem 4.3.2** (`main.tex:672–683`):
if `r'.h = 0` (Corollary 3.1.4), `0 ≤ r.h` (Corollary 3.1.5), `0 ≤ w'(l, r')`, and `(l, r)` is a
virtual zero-weight edge (`w'(l, r) = 0`), then `(l, r')` dominates `(l, r)`:
`l.h + r'.h - w'(l, r') ≤ l.h + r.h - w'(l, r)`. -/
theorem virtual_edge_slack_dominance [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    {w : L × R → α} {hL : L → α} {hR : R → α}
    {l : L} {r' r : R}
    (hr'_zero : hR r' = 0) (hr_nonneg : 0 ≤ hR r)
    (hw'_nonneg : 0 ≤ w (l, r')) (hw_zero : w (l, r) = 0) :
    hL l + hR r' - w (l, r') ≤ hL l + hR r - w (l, r) := by
  rw [hr'_zero, hw_zero, add_zero, sub_zero]
  have h1 : hL l - w (l, r') ≤ hL l := sub_le_self _ hw'_nonneg
  have h2 : hL l ≤ hL l + hR r := le_add_of_nonneg_right hr_nonneg
  exact h1.trans h2

/-- **Section 4.7 Further Optional Optimization** (`main.tex:1046–1063`):
When `G.Adj[l]` is sorted by weight in descending order and an unmatched vertex `r₁` (`hR r₁ = 0`)
is encountered, every subsequent vertex `r₂` satisfies `w(l, r₂) ≤ w(l, r₁)` and `0 ≤ hR r₂`, so
`l.h + r₁.h - w(l, r₁) ≤ l.h + r₂.h - w(l, r₂)` and all subsequent vertices in `G.Adj[l]` can be
ignored by Lemma 4.3.1. -/
theorem descending_adj_tail_dominance [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    {w : L × R → α} {hL : L → α} {hR : R → α}
    {l : L} {r₁ r₂ : R}
    (hr₁_zero : hR r₁ = 0) (hr₂_nonneg : 0 ≤ hR r₂)
    (hdesc : w (l, r₂) ≤ w (l, r₁)) :
    hL l + hR r₁ - w (l, r₁) ≤ hL l + hR r₂ - w (l, r₂) := by
  rw [hr₁_zero, add_zero]
  have h1 : hL l - w (l, r₁) ≤ hL l - w (l, r₂) := sub_le_sub_left hdesc (hL l)
  have h2 : hL l - w (l, r₂) ≤ hL l + hR r₂ - w (l, r₂) :=
    sub_le_sub_right (le_add_of_nonneg_right hr₂_nonneg) (w (l, r₂))
  exact h1.trans h2

end Dominance

/-! ### Formalization Note: Per-BFS `Θ(|R|)` vs. `O(min(|L|³ + |E|, |L||E| + |L|² log |L|))` -/

section ComplexityNote

/-- On the family `|L| = k`, `|R| = k³`, `|E| = k³` (which satisfies all standing assumptions
`|L| ≤ |R| ≤ |E|` from `main.tex:108` with zero isolated vertices), a literal per-BFS `Θ(|R|)` loop
(`main.tex:786, 1020, 1037, 1040`) incurs `|L| * |R| = k⁴` work, which strictly exceeds
`C * min(|L|³ + |E|, |L| * |E| + |L|² * Nat.log 2 (|L| + 2))` for every constant `C` once
`k > 2 * C`. Thus realizing the claimed `O(min(|L|³ + |E|, |L||E| + |L|² log |L|))` bound when
`|R| > |L|²` requires either removing newly isolated right vertices after Corollary 4.2.2 pruning
or using sparse touched-vertex resets (as formalized in `Kwok.lean`). -/
theorem linear_R_exceeds_min_bound (C : ℕ) :
    ∃ L R E : ℕ, 1 ≤ L ∧ L ≤ R ∧ R ≤ E ∧
      C * min (L ^ 3 + E) (L * E + L ^ 2 * Nat.log 2 (L + 2)) < L * R := by
  refine ⟨2 * C + 1, (2 * C + 1) ^ 3, (2 * C + 1) ^ 3, ?_, ?_, le_rfl, ?_⟩
  · omega
  · set k := 2 * C + 1
    have hk : 1 ≤ k := by omega
    calc k = k * 1 * 1 := by ring
      _ ≤ k * k * k := by nlinarith
      _ = k ^ 3 := by ring
  · set k := 2 * C + 1
    have hmin : min (k ^ 3 + k ^ 3) (k * k ^ 3 + k ^ 2 * Nat.log 2 (k + 2)) ≤ 2 * k ^ 3 := by
      have h1 : min (k ^ 3 + k ^ 3) (k * k ^ 3 + k ^ 2 * Nat.log 2 (k + 2)) ≤ k ^ 3 + k ^ 3 :=
        Nat.min_le_left _ _
      omega
    have hk_pos : 0 < k ^ 3 := by positivity
    calc C * min (k ^ 3 + k ^ 3) (k * k ^ 3 + k ^ 2 * Nat.log 2 (k + 2))
        ≤ C * (2 * k ^ 3) := Nat.mul_le_mul_left C hmin
      _ = (2 * C) * k ^ 3 := by ring
      _ < (2 * C + 1) * k ^ 3 := Nat.mul_lt_mul_of_pos_right (by omega) hk_pos
      _ = k * k ^ 3 := rfl

end ComplexityNote

end Papers.arxiv_2502_20889
