module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Qiong Chang, Yun Li, Jun
   Miyazaki, "GRNND: A GPU-Parallel Relative NN-Descent Algorithm for Efficient Approximate
   Nearest Neighbor Graph Construction", arXiv:2510.02774, https://arxiv.org/abs/2510.02774.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Sort
public import Papers.arxiv_2510_02774.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sequential RNN-Descent Algorithm (`RNN-Descent` and `UPDATE_NEIGHBORS`, Algorithms 1–2)

This module formalizes Section 2.2 of Xiang Li, Qiong Chang, Yun Li, and Jun Miyazaki,
*"GRNND: A GPU-Parallel Relative NN-Descent Algorithm for Efficient Approximate Nearest Neighbor
Graph Construction"* (`arXiv:2510.02774`, `main.tex:195-270`):

## Main definitions

- `prepareCandidates`: Algorithm 2 lines 3–4 (`main.tex:249-250`) — sort `N_v` by ascending
  `d(v, n)`, deduplicate, and truncate to top `R` closest candidates.
- `UpdateNeighborsOutcome`, `updateNeighborsLoop`, `updateNeighbors`: Algorithm 2
  (`\label{alg:update_neighbors}`, `main.tex:243-265`) computing the refined neighbor list `N_v'`
  and redirected edges `(n', n)`.
- `applyUpdateNeighbors`, `rnnInnerSweep`, `addReverseEdges`, `rnnDescent`, `rnnDescentDigraph`:
  Algorithm 1 (`\label{alg:rnn_descent}`, `main.tex:196-213`).

## Main results

- `updateNeighbors_refined_nodup`, `updateNeighbors_refined_length_le`,
  `updateNeighbors_refined_subset`: deduplication, capacity `≤ R`, and subset invariants.
- `updateNeighbors_closest_retained`: when `N_v ≠ []` and `0 < R`, the closest candidate to `v`
  is always retained (`main.tex:236`).
- `updateNeighbors_isRngNeighborhood`: exact Equation (1) RNG invariant — every pair of distinct
  neighbors in `N_v'` satisfies `rngRetain (pos v) (pos n₁) (pos n₂)`.
- `updateNeighbors_euclidean_inner_lt`: Euclidean `> 60°` angular-separation consequence in
  `EuclideanSpace ℝ (Fin D)`.
- `updateNeighbors_redirect_spec`, `updateNeighbors_partition`: exact characterization of every
  pruned candidate's redirection to its first blocking neighbor in `N_v'`.
- `updateNeighbors_retains_rng_minimal`: every candidate with no closer blocking neighbor in the
  top-`R` list is retained in `N_v'`.
- `rnnDescent_preserves_loopFree`: loop-freeness is preserved across all `T₁` outer and `T₂` inner
  iterations of Algorithm 1.
- `rnnDescent_dynamic_pool_can_exceed_cap`: concrete witness showing sequential redirection
  `N_{n'} ← N_{n'} ∪ {n}` can temporarily push a neighbor pool above capacity `R`
  (`main.tex:513-517`).
-/

public section

namespace Papers.arxiv_2510_02774

/-! ### Algorithm 2: `UPDATE_NEIGHBORS` (`main.tex:243-265`) -/

section UpdateNeighbors

variable {V X : Type*} [PseudoMetricSpace X]

/-- Lines 3–4 of Algorithm 2 (`main.tex:249-250`): sort `N` by ascending distance `d(v, n)`,
remove duplicates, and keep the top `R` closest candidates. -/
noncomputable def prepareCandidates [DecidableEq V] (pos : V → X) (v : V) (R : ℕ)
    (N : List V) : List V :=
  ((N.mergeSort fun a b ↦ decide (dist (pos v) (pos a) ≤ dist (pos v) (pos b))).dedup).take R

/-- `prepareCandidates` produces a duplicate-free candidate list. -/
theorem prepareCandidates_nodup [DecidableEq V] (pos : V → X) (v : V) (R : ℕ) (N : List V) :
    (prepareCandidates pos v R N).Nodup :=
  (List.nodup_dedup _).sublist (List.take_sublist R _)

/-- `prepareCandidates` retains at most `R` candidates. -/
theorem prepareCandidates_length_le [DecidableEq V] (pos : V → X) (v : V) (R : ℕ) (N : List V) :
    (prepareCandidates pos v R N).length ≤ R :=
  List.length_take_le R _

/-- Every entry of `prepareCandidates` belongs to the input candidate list `N`. -/
theorem prepareCandidates_subset [DecidableEq V] (pos : V → X) (v : V) (R : ℕ) (N : List V)
    {n : V} (hn : n ∈ prepareCandidates pos v R N) : n ∈ N := by
  unfold prepareCandidates at hn
  have h1 := List.mem_of_mem_take hn
  rw [List.mem_dedup] at h1
  exact (List.mergeSort_perm N _).subset h1

/-- `prepareCandidates` is sorted in nondecreasing order of distance `d(v, ·)`. -/
theorem prepareCandidates_pairwise_le [DecidableEq V] (pos : V → X) (v : V) (R : ℕ) (N : List V) :
    (prepareCandidates pos v R N).Pairwise
      (fun a b ↦ dist (pos v) (pos a) ≤ dist (pos v) (pos b)) := by
  classical
  let le : V → V → Bool := fun a b ↦ decide (dist (pos v) (pos a) ≤ dist (pos v) (pos b))
  have htrans : ∀ a b c : V, le a b = true → le b c = true → le a c = true := by
    intro a b c hab hbc
    simp only [le, decide_eq_true_eq] at hab hbc ⊢
    exact hab.trans hbc
  have htotal : ∀ a b : V, (le a b || le b a) = true := by
    intro a b
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  have hpw_bool : (N.mergeSort le).Pairwise (fun a b ↦ le a b = true) :=
    List.pairwise_mergeSort htrans htotal N
  have hpw : (N.mergeSort le).Pairwise (fun a b ↦ dist (pos v) (pos a) ≤ dist (pos v) (pos b)) :=
    hpw_bool.imp (fun h ↦ of_decide_eq_true h)
  have hsub : List.Sublist (prepareCandidates pos v R N) (N.mergeSort le) :=
    (List.take_sublist R _).trans (List.dedup_sublist _)
  exact hpw.sublist hsub

/-- When `N ≠ []` and `0 < R`, `prepareCandidates` is nonempty and its head minimizes `d(v, ·)`
over all of `N`. -/
theorem prepareCandidates_head_min [DecidableEq V] (pos : V → X) (v : V) {R : ℕ} (hR : 0 < R)
    {N : List V} (hN : N ≠ []) :
    ∃ (n₀ : V) (rest : List V),
      prepareCandidates pos v R N = n₀ :: rest ∧
      ∀ n ∈ N, dist (pos v) (pos n₀) ≤ dist (pos v) (pos n) := by
  classical
  let le : V → V → Bool := fun a b ↦ decide (dist (pos v) (pos a) ≤ dist (pos v) (pos b))
  have htrans : ∀ a b c : V, le a b = true → le b c = true → le a c = true := by
    intro a b c hab hbc
    simp only [le, decide_eq_true_eq] at hab hbc ⊢
    exact hab.trans hbc
  have htotal : ∀ a b : V, (le a b || le b a) = true := by
    intro a b
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  have hsorted_ne : (N.mergeSort le) ≠ [] := by
    intro hempty
    have hlen : N.length = 0 := by
      rw [← (List.mergeSort_perm N le).length_eq, hempty]
      rfl
    exact hN (List.eq_nil_of_length_eq_zero hlen)
  have hdedup_ne : (N.mergeSort le).dedup ≠ [] := by
    intro hempty
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hsorted_ne
    have hmem : a ∈ (N.mergeSort le).dedup := List.mem_dedup.mpr ha
    rw [hempty] at hmem
    cases hmem
  cases hd : (N.mergeSort le).dedup with
  | nil => exact (hdedup_ne hd).elim
  | cons n₀ tail =>
    cases hR_eq : R with
    | zero => omega
    | succ r =>
      have hprep : prepareCandidates pos v (r + 1) N = n₀ :: tail.take r := by
        unfold prepareCandidates
        change ((N.mergeSort le).dedup).take (r + 1) = n₀ :: tail.take r
        rw [hd]
        rfl
      refine ⟨n₀, tail.take r, hprep, fun n hn ↦ ?_⟩
      have hn_sorted : n ∈ N.mergeSort le := (List.mergeSort_perm N le).mem_iff.mpr hn
      have hn_dedup : n ∈ n₀ :: tail := by
        rw [← hd, List.mem_dedup]
        exact hn_sorted
      rcases List.mem_cons.mp hn_dedup with rfl | hntail
      · exact le_rfl
      · have hpw_bool : (N.mergeSort le).Pairwise (fun a b ↦ le a b = true) :=
          List.pairwise_mergeSort htrans htotal N
        have hpw : (n₀ :: tail).Pairwise
            (fun a b ↦ dist (pos v) (pos a) ≤ dist (pos v) (pos b)) := by
          rw [← hd]
          exact (hpw_bool.imp fun h ↦ of_decide_eq_true h).sublist (List.dedup_sublist _)
        exact (List.pairwise_cons.mp hpw).1 n hntail

/-- Outcome of `UPDATE_NEIGHBORS` (Algorithm 2, `main.tex:243-265`) for vertex `v`: the refined
neighbor list `refined` (`N_v'`) and the redirected edges `redirects` (`(n', n)` meaning
`N_{n'} ← N_{n'} ∪ {n}`). -/
@[ext]
structure UpdateNeighborsOutcome (V : Type*) where
  /-- Refined neighbor list `N_v'`. -/
  refined : List V
  /-- Redirected neighbor insertions `(n', n)` into `N_{n'}`. -/
  redirects : List (V × V)

/-- Single step of Algorithm 2 lines 5–17 (`main.tex:251-263`) for candidate `n`: scan `acc.refined`
for the first `n'` satisfying `d(n, n') ≤ d(v, n)`; if found, redirect `n` to `n'` and break;
otherwise append `n` to `acc.refined`. -/
noncomputable def updateNeighborsStep (pos : V → X) (v : V)
    (acc : UpdateNeighborsOutcome V) (n : V) : UpdateNeighborsOutcome V :=
  match acc.refined.find? (fun n' ↦ decide (dist (pos n) (pos n') ≤ dist (pos v) (pos n))) with
  | some n' => ⟨acc.refined, acc.redirects ++ [(n', n)]⟩
  | none => ⟨acc.refined ++ [n], acc.redirects⟩

/-- Inner loop of Algorithm 2 (`main.tex:251-263`) over a prepared candidate list `cands`. -/
noncomputable def updateNeighborsLoop (pos : V → X) (v : V) (cands : List V) :
    UpdateNeighborsOutcome V :=
  cands.foldl (updateNeighborsStep pos v) ⟨[], []⟩

/-- Complete Algorithm 2 (`UPDATE_NEIGHBORS`, `main.tex:243-265`): sort, deduplicate, truncate to
top `R`, then apply greedy RNG pruning and redirection. -/
noncomputable def updateNeighbors [DecidableEq V] (pos : V → X) (v : V) (R : ℕ)
    (N : List V) : UpdateNeighborsOutcome V :=
  updateNeighborsLoop pos v (prepareCandidates pos v R N)

private theorem updateNeighborsLoop_foldl_inv (pos : V → X) (v : V) (cands : List V)
    (acc : UpdateNeighborsOutcome V)
    (hnd_acc : acc.refined.Nodup)
    (hrng_acc : IsRngNeighborhood pos v acc.refined)
    (hred_acc : ∀ p ∈ acc.redirects,
      p.1 ∈ acc.refined ∧ p.1 ≠ p.2 ∧
      dist (pos v) (pos p.1) ≤ dist (pos v) (pos p.2) ∧
      dist (pos p.2) (pos p.1) ≤ dist (pos v) (pos p.2))
    (hnd_cands : cands.Nodup)
    (hdisj : ∀ a ∈ acc.refined, ∀ b ∈ cands, a ≠ b ∧ dist (pos v) (pos a) ≤ dist (pos v) (pos b))
    (hpw_cands : cands.Pairwise (fun a b ↦ dist (pos v) (pos a) ≤ dist (pos v) (pos b))) :
    let out := cands.foldl (updateNeighborsStep pos v) acc
    (∃ extra, List.Sublist extra cands ∧ out.refined = acc.refined ++ extra) ∧
    out.refined.Nodup ∧
    IsRngNeighborhood pos v out.refined ∧
    (∀ p ∈ out.redirects,
      p.1 ∈ out.refined ∧ p.1 ≠ p.2 ∧
      dist (pos v) (pos p.1) ≤ dist (pos v) (pos p.2) ∧
      dist (pos p.2) (pos p.1) ≤ dist (pos v) (pos p.2)) ∧
    (∀ n ∈ cands, n ∈ out.refined ∨ ∃ n' ∈ out.refined, (n', n) ∈ out.redirects) := by
  induction cands generalizing acc with
  | nil =>
    refine ⟨⟨[], List.Sublist.slnil, by simp⟩, hnd_acc, hrng_acc, hred_acc, ?_⟩
    intro n hn; cases hn
  | cons n rest ih =>
    rw [List.nodup_cons] at hnd_cands
    rw [List.pairwise_cons] at hpw_cands
    simp only [List.foldl_cons]
    have hn_after : ∀ a ∈ acc.refined, a ≠ n ∧ dist (pos v) (pos a) ≤ dist (pos v) (pos n) :=
      fun a ha ↦ hdisj a ha n List.mem_cons_self
    cases hfind : acc.refined.find?
        (fun n' ↦ decide (dist (pos n) (pos n') ≤ dist (pos v) (pos n))) with
    | some n' =>
      have hstep : updateNeighborsStep pos v acc n = ⟨acc.refined, acc.redirects ++ [(n', n)]⟩ := by
        unfold updateNeighborsStep
        rw [hfind]
      rw [hstep]
      have hn'_mem : n' ∈ acc.refined := List.mem_of_find?_eq_some hfind
      have hn'_dist : dist (pos n) (pos n') ≤ dist (pos v) (pos n) :=
        of_decide_eq_true (List.find?_some (p := fun m ↦
          decide (dist (pos n) (pos m) ≤ dist (pos v) (pos n))) hfind)
      have hn'_ord := hn_after n' hn'_mem
      let acc' : UpdateNeighborsOutcome V := ⟨acc.refined, acc.redirects ++ [(n', n)]⟩
      have hred' : ∀ p ∈ acc'.redirects,
          p.1 ∈ acc'.refined ∧ p.1 ≠ p.2 ∧
          dist (pos v) (pos p.1) ≤ dist (pos v) (pos p.2) ∧
          dist (pos p.2) (pos p.1) ≤ dist (pos v) (pos p.2) := by
        intro p hp
        rcases List.mem_append.mp hp with hp_old | hp_new
        · exact hred_acc p hp_old
        · rw [List.mem_singleton] at hp_new
          subst hp_new
          exact ⟨hn'_mem, hn'_ord.1, hn'_ord.2, hn'_dist⟩
      have hdisj' : ∀ a ∈ acc'.refined, ∀ b ∈ rest,
          a ≠ b ∧ dist (pos v) (pos a) ≤ dist (pos v) (pos b) :=
        fun a ha b hb ↦ hdisj a ha b (List.mem_cons_of_mem n hb)
      have hrec := ih acc' hnd_acc hrng_acc hred' hnd_cands.2 hdisj' hpw_cands.2
      rcases hrec with ⟨⟨extra, hex_sub, hex_eq⟩, hnd_out, hrng_out, hred_out, hpart_out⟩
      refine ⟨⟨extra, List.Sublist.cons n hex_sub, hex_eq⟩, hnd_out, hrng_out, hred_out, ?_⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm_rest
      · right
        have hsub_ref : acc.refined ⊆ (rest.foldl (updateNeighborsStep pos v) acc').refined := by
          intro x hx
          rw [hex_eq]
          exact List.mem_append_left extra hx
        have hsub_red : ∀ l : List V, ∀ s : UpdateNeighborsOutcome V,
            ∀ q ∈ s.redirects, q ∈ (l.foldl (updateNeighborsStep pos v) s).redirects := by
          intro l
          induction l with
          | nil => intro s q hq; exact hq
          | cons y ys ihy =>
            intro s q hq
            apply ihy
            unfold updateNeighborsStep
            cases s.refined.find? _ <;> simp [hq]
        exact ⟨n', hsub_ref hn'_mem, hsub_red rest acc' (n', m) (by simp [acc'])⟩
      · exact hpart_out m hm_rest
    | none =>
      have hstep : updateNeighborsStep pos v acc n = ⟨acc.refined ++ [n], acc.redirects⟩ := by
        unfold updateNeighborsStep
        rw [hfind]
      rw [hstep]
      let acc' : UpdateNeighborsOutcome V := ⟨acc.refined ++ [n], acc.redirects⟩
      have hnd' : acc'.refined.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd_acc, List.nodup_singleton n, fun a ha b hb ↦ ?_⟩
        rw [List.mem_singleton] at hb
        subst hb
        exact (hn_after a ha).1
      have hno_block : ∀ n' ∈ acc.refined, dist (pos v) (pos n) < dist (pos n) (pos n') := by
        intro n' hn'
        have hf := List.find?_eq_none.mp hfind n' hn'
        simp only [decide_eq_true_eq, not_le] at hf
        exact hf
      have hrng' : IsRngNeighborhood pos v acc'.refined := by
        rw [isRngNeighborhood_iff]
        intro a b ha hb hne
        rcases List.mem_append.mp ha with ha1 | ha2 <;>
        rcases List.mem_append.mp hb with hb1 | hb2
        · exact (isRngNeighborhood_iff pos v _).mp hrng_acc ha1 hb1 hne
        · rcases List.mem_singleton.mp hb2 with rfl
          have hlt := hno_block a ha1
          have hle := (hn_after a ha1).2
          rw [rngRetain_iff]
          rw [dist_comm (pos a) (pos v), dist_comm (pos b) (pos v), dist_comm (pos a) (pos b)]
          exact ⟨lt_of_le_of_lt hle hlt, hlt⟩
        · rcases List.mem_singleton.mp ha2 with rfl
          have hlt := hno_block b hb1
          have hle := (hn_after b hb1).2
          rw [rngRetain_iff]
          rw [dist_comm (pos a) (pos v), dist_comm (pos b) (pos v)]
          exact ⟨hlt, lt_of_le_of_lt hle hlt⟩
        · rw [List.mem_singleton] at ha2 hb2
          exact (hne (ha2.trans hb2.symm)).elim
      have hred' : ∀ p ∈ acc'.redirects,
          p.1 ∈ acc'.refined ∧ p.1 ≠ p.2 ∧
          dist (pos v) (pos p.1) ≤ dist (pos v) (pos p.2) ∧
          dist (pos p.2) (pos p.1) ≤ dist (pos v) (pos p.2) := by
        intro p hp
        obtain ⟨h1, h2, h3, h4⟩ := hred_acc p hp
        exact ⟨List.mem_append_left [n] h1, h2, h3, h4⟩
      have hdisj' : ∀ a ∈ acc'.refined, ∀ b ∈ rest,
          a ≠ b ∧ dist (pos v) (pos a) ≤ dist (pos v) (pos b) := by
        intro a ha b hb
        rcases List.mem_append.mp ha with ha1 | ha2
        · exact hdisj a ha1 b (List.mem_cons_of_mem n hb)
        · rcases List.mem_singleton.mp ha2 with rfl
          refine ⟨fun heq ↦ hnd_cands.1 (heq ▸ hb), hpw_cands.1 b hb⟩
      have hrec := ih acc' hnd' hrng' hred' hnd_cands.2 hdisj' hpw_cands.2
      rcases hrec with ⟨⟨extra, hex_sub, hex_eq⟩, hnd_out, hrng_out, hred_out, hpart_out⟩
      refine ⟨⟨n :: extra, List.Sublist.cons_cons n hex_sub, ?_⟩,
        hnd_out, hrng_out, hred_out, ?_⟩
      · simpa [acc', List.append_assoc] using hex_eq
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm_rest
        · left
          rw [hex_eq]
          simp [acc']
        · exact hpart_out m hm_rest

/-- The refined neighbor list `N_v'` of Algorithm 2 is a sublist of
`prepareCandidates pos v R N`. -/
theorem updateNeighbors_refined_sublist [DecidableEq V] (pos : V → X) (v : V) (R : ℕ)
    (N : List V) :
    List.Sublist (updateNeighbors pos v R N).refined (prepareCandidates pos v R N) := by
  have h := updateNeighborsLoop_foldl_inv pos v (prepareCandidates pos v R N) ⟨[], []⟩
    List.nodup_nil (isRngNeighborhood_nil pos v) (fun _ hp ↦ by cases hp)
    (prepareCandidates_nodup pos v R N) (fun _ ha ↦ by cases ha)
    (prepareCandidates_pairwise_le pos v R N)
  rcases h.1 with ⟨extra, hsub, heq⟩
  simpa [updateNeighbors, updateNeighborsLoop, heq] using hsub

/-- Algorithm 2 outputs a duplicate-free refined neighbor list `N_v'`. -/
theorem updateNeighbors_refined_nodup [DecidableEq V] (pos : V → X) (v : V) (R : ℕ)
    (N : List V) :
    (updateNeighbors pos v R N).refined.Nodup :=
  (prepareCandidates_nodup pos v R N).sublist (updateNeighbors_refined_sublist pos v R N)

/-- Algorithm 2 outputs at most `R` refined neighbors. -/
theorem updateNeighbors_refined_length_le [DecidableEq V] (pos : V → X) (v : V) (R : ℕ)
    (N : List V) :
    (updateNeighbors pos v R N).refined.length ≤ R :=
  (updateNeighbors_refined_sublist pos v R N).length_le.trans
    (prepareCandidates_length_le pos v R N)

/-- Every neighbor retained by Algorithm 2 belongs to the input candidate list `N`. -/
theorem updateNeighbors_refined_subset [DecidableEq V] (pos : V → X) (v : V) (R : ℕ)
    (N : List V) {n : V} (hn : n ∈ (updateNeighbors pos v R N).refined) : n ∈ N :=
  prepareCandidates_subset pos v R N ((updateNeighbors_refined_sublist pos v R N).subset hn)

/-- **Main RNG Invariant for Algorithm 2 (`UPDATE_NEIGHBORS`, Eq. (1)
`main.tex:216-221, 243-265`)**: every pair of distinct neighbors retained in `N_v'` satisfies
Equation (1): `d(n₁, v) < d(n₁, n₂) ∧ d(n₂, v) < d(n₁, n₂)`. -/
theorem updateNeighbors_isRngNeighborhood [DecidableEq V] (pos : V → X) (v : V) (R : ℕ)
    (N : List V) :
    IsRngNeighborhood pos v (updateNeighbors pos v R N).refined := by
  have h := updateNeighborsLoop_foldl_inv pos v (prepareCandidates pos v R N) ⟨[], []⟩
    List.nodup_nil (isRngNeighborhood_nil pos v) (fun _ hp ↦ by cases hp)
    (prepareCandidates_nodup pos v R N) (fun _ ha ↦ by cases ha)
    (prepareCandidates_pairwise_le pos v R N)
  exact h.2.2.1

/-- **Euclidean `> 60°` angular separation for Algorithm 2**: in `EuclideanSpace ℝ (Fin D)`,
any two distinct neighbors retained in `N_v'` satisfy
`2 * ⟪pos n₁ - pos v, pos n₂ - pos v⟫ < min ‖pos n₁ - pos v‖^2 ‖pos n₂ - pos v‖^2`. -/
theorem updateNeighbors_euclidean_inner_lt [DecidableEq V] {D : ℕ}
    (pos : V → EuclideanSpace ℝ (Fin D)) (v : V) (R : ℕ) (N : List V)
    {n₁ n₂ : V} (h₁ : n₁ ∈ (updateNeighbors pos v R N).refined)
    (h₂ : n₂ ∈ (updateNeighbors pos v R N).refined) (hne : n₁ ≠ n₂) :
    2 * @inner ℝ _ _ (pos n₁ - pos v) (pos n₂ - pos v) <
      min (‖pos n₁ - pos v‖ ^ 2) (‖pos n₂ - pos v‖ ^ 2) :=
  rngRetain_euclidean_inner_lt (pos v) (pos n₁) (pos n₂)
    ((isRngNeighborhood_iff pos v _).mp (updateNeighbors_isRngNeighborhood pos v R N) h₁ h₂ hne)

/-- **Closest-neighbor retention (`main.tex:236`)**: when `N ≠ []` and `0 < R`, Algorithm 2 always
retains a closest candidate `n₀ ∈ N` in `N_v'`. -/
theorem updateNeighbors_closest_retained [DecidableEq V] (pos : V → X) (v : V) {R : ℕ}
    (hR : 0 < R) {N : List V} (hN : N ≠ []) :
    ∃ n₀ ∈ (updateNeighbors pos v R N).refined,
      ∀ n ∈ N, dist (pos v) (pos n₀) ≤ dist (pos v) (pos n) := by
  obtain ⟨n₀, rest, hprep, hmin⟩ := prepareCandidates_head_min pos v hR hN
  refine ⟨n₀, ?_, hmin⟩
  have hmem_head : n₀ ∈ (updateNeighborsLoop pos v (n₀ :: rest)).refined := by
    unfold updateNeighborsLoop
    simp only [List.foldl_cons, updateNeighborsStep, List.find?_nil, List.nil_append]
    have hmono : ∀ (l : List V) (acc : UpdateNeighborsOutcome V),
        n₀ ∈ acc.refined → n₀ ∈ (l.foldl (updateNeighborsStep pos v) acc).refined := by
      intro l
      induction l with
      | nil => intro acc hacc; exact hacc
      | cons y ys ih =>
        intro acc hacc
        apply ih
        unfold updateNeighborsStep
        cases acc.refined.find? _ <;> simp [hacc]
    exact hmono rest ⟨[n₀], []⟩ List.mem_cons_self
  unfold updateNeighbors
  rwa [hprep]

/-- **Redirection specification for Algorithm 2**: every redirected pair `(n', n)` redirects `n` to
a distinct retained neighbor `n' ∈ N_v'` with `d(v, n') ≤ d(v, n)` and `d(n, n') ≤ d(v, n)`. -/
theorem updateNeighbors_redirect_spec [DecidableEq V] (pos : V → X) (v : V) (R : ℕ)
    (N : List V) {n' n : V} (h : (n', n) ∈ (updateNeighbors pos v R N).redirects) :
    n' ∈ (updateNeighbors pos v R N).refined ∧
    n' ≠ n ∧
    dist (pos v) (pos n') ≤ dist (pos v) (pos n) ∧
    dist (pos n) (pos n') ≤ dist (pos v) (pos n) := by
  have hinv := updateNeighborsLoop_foldl_inv pos v (prepareCandidates pos v R N) ⟨[], []⟩
    List.nodup_nil (isRngNeighborhood_nil pos v) (fun _ hp ↦ by cases hp)
    (prepareCandidates_nodup pos v R N) (fun _ ha ↦ by cases ha)
    (prepareCandidates_pairwise_le pos v R N)
  exact hinv.2.2.2.1 (n', n) h

/-- **Partition property of Algorithm 2**: every candidate `n` in the top-`R` sorted deduplicated
list is either retained in `N_v'` or redirected to some retained neighbor `n' ∈ N_v'`. -/
theorem updateNeighbors_partition [DecidableEq V] (pos : V → X) (v : V) (R : ℕ) (N : List V)
    {n : V} (hn : n ∈ prepareCandidates pos v R N) :
    n ∈ (updateNeighbors pos v R N).refined ∨
      ∃ n' ∈ (updateNeighbors pos v R N).refined,
        (n', n) ∈ (updateNeighbors pos v R N).redirects := by
  have hinv := updateNeighborsLoop_foldl_inv pos v (prepareCandidates pos v R N) ⟨[], []⟩
    List.nodup_nil (isRngNeighborhood_nil pos v) (fun _ hp ↦ by cases hp)
    (prepareCandidates_nodup pos v R N) (fun _ ha ↦ by cases ha)
    (prepareCandidates_pairwise_le pos v R N)
  exact hinv.2.2.2.2 n hn

/-- **Retention of RNG-minimal edges**: if a top-`R` candidate `n` has no distinct candidate `w`
in `prepareCandidates` satisfying `d(v, w) ≤ d(v, n) ∧ d(n, w) ≤ d(v, n)`, then Algorithm 2 is
guaranteed to retain `n` in `N_v'`. -/
theorem updateNeighbors_retains_rng_minimal [DecidableEq V] (pos : V → X) (v : V) (R : ℕ)
    (N : List V) {n : V} (hn : n ∈ prepareCandidates pos v R N)
    (hmin : ∀ w ∈ prepareCandidates pos v R N, w ≠ n →
      ¬ (dist (pos v) (pos w) ≤ dist (pos v) (pos n) ∧
         dist (pos n) (pos w) ≤ dist (pos v) (pos n))) :
    n ∈ (updateNeighbors pos v R N).refined := by
  rcases updateNeighbors_partition pos v R N hn with hret | ⟨n', _, hred⟩
  · exact hret
  · obtain ⟨hn'_ref, hne, h1, h2⟩ := updateNeighbors_redirect_spec pos v R N hred
    have hn'_prep : n' ∈ prepareCandidates pos v R N :=
      (updateNeighbors_refined_sublist pos v R N).subset hn'_ref
    exact (hmin n' hn'_prep hne ⟨h1, h2⟩).elim

/-- Explicit evaluation of Algorithm 2 on two distinct candidates `[a, b]` with
`d(v, a) < d(v, b)` and `d(b, a) ≤ d(v, b)`: `a` is retained and `b` is redirected to `a`. -/
theorem updateNeighbors_pair_redirect [DecidableEq V] (pos : V → X) {v a b : V} (hab : a ≠ b)
    (hlt : dist (pos v) (pos a) < dist (pos v) (pos b))
    (hblock : dist (pos b) (pos a) ≤ dist (pos v) (pos b)) :
    updateNeighbors pos v 2 [a, b] = ⟨[a], [(a, b)]⟩ := by
  let le : V → V → Bool := fun x y ↦ decide (dist (pos v) (pos x) ≤ dist (pos v) (pos y))
  have hperm : List.Perm ([a, b].mergeSort le) [a, b] := List.mergeSort_perm [a, b] le
  have htrans : ∀ x y z : V, le x y = true → le y z = true → le x z = true := by
    intro x y z hxy hyz
    simp only [le, decide_eq_true_eq] at hxy hyz ⊢
    exact hxy.trans hyz
  have htotal : ∀ x y : V, (le x y || le y x) = true := by
    intro x y
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  have hpw : ([a, b].mergeSort le).Pairwise
      (fun x y ↦ dist (pos v) (pos x) ≤ dist (pos v) (pos y)) :=
    (List.pairwise_mergeSort htrans htotal [a, b]).imp fun h ↦ of_decide_eq_true h
  have hms : [a, b].mergeSort le = [a, b] := by
    rcases List.length_eq_two.mp hperm.length_eq with ⟨x, y, hxy⟩
    rw [hxy] at hperm hpw
    have hx : x = a ∨ x = b := by
      have := hperm.subset (List.mem_cons_self (a := x) (l := [y]))
      simpa using this
    have hy : y = a ∨ y = b := by
      have := hperm.subset (List.mem_cons_of_mem x List.mem_cons_self)
      simpa using this
    have hnd : [x, y].Nodup := hperm.nodup_iff.mpr (by simp [hab])
    have hxyne : x ≠ y := by simpa using (List.nodup_cons.mp hnd).1
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxyne rfl).elim
    · exact hxy
    · have hle_ba : dist (pos v) (pos x) ≤ dist (pos v) (pos y) :=
        (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
      linarith
    · exact (hxyne rfl).elim
  have hprep : prepareCandidates pos v 2 [a, b] = [a, b] := by
    unfold prepareCandidates
    change ([a, b].mergeSort le).dedup.take 2 = [a, b]
    rw [hms, List.dedup_eq_self.mpr (by simp [hab])]
    simp
  unfold updateNeighbors updateNeighborsLoop
  rw [hprep]
  simp only [List.foldl_cons, List.foldl_nil, updateNeighborsStep, List.find?_nil,
    List.nil_append, List.find?_cons]
  simp [hblock]

/-- Explicit evaluation of Algorithm 2 on three distinct candidates `[a, b, c]` with
`d(v, a) < d(v, b) < d(v, c)` when `a` blocks both `b` and `c`: `a` is retained and both `b` and
`c` are redirected onto `a`. -/
theorem updateNeighbors_triple_redirect [DecidableEq V] (pos : V → X) {v a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hlt1 : dist (pos v) (pos a) < dist (pos v) (pos b))
    (hlt2 : dist (pos v) (pos b) < dist (pos v) (pos c))
    (hb : dist (pos b) (pos a) ≤ dist (pos v) (pos b))
    (hc : dist (pos c) (pos a) ≤ dist (pos v) (pos c)) :
    updateNeighbors pos v 3 [a, b, c] = ⟨[a], [(a, b), (a, c)]⟩ := by
  let le : V → V → Bool := fun x y ↦ decide (dist (pos v) (pos x) ≤ dist (pos v) (pos y))
  have hperm : List.Perm ([a, b, c].mergeSort le) [a, b, c] := List.mergeSort_perm [a, b, c] le
  have htrans : ∀ x y z : V, le x y = true → le y z = true → le x z = true := by
    intro x y z hxy hyz
    simp only [le, decide_eq_true_eq] at hxy hyz ⊢
    exact hxy.trans hyz
  have htotal : ∀ x y : V, (le x y || le y x) = true := by
    intro x y
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  have hpw : ([a, b, c].mergeSort le).Pairwise
      (fun x y ↦ dist (pos v) (pos x) ≤ dist (pos v) (pos y)) :=
    (List.pairwise_mergeSort htrans htotal [a, b, c]).imp fun h ↦ of_decide_eq_true h
  have hnd3 : ([a, b, c] : List V).Nodup := by simp [hab, hac, hbc]
  have hms : [a, b, c].mergeSort le = [a, b, c] := by
    rcases List.length_eq_three.mp hperm.length_eq with ⟨x, y, z, hxyz⟩
    rw [hxyz] at hperm hpw
    have hnd : [x, y, z].Nodup := hperm.nodup_iff.mpr hnd3
    have hmem : ∀ u ∈ [x, y, z], u = a ∨ u = b ∨ u = c := fun u hu ↦ by
      have := hperm.subset hu; simpa using this
    have hx := hmem x List.mem_cons_self
    have hy := hmem y (List.mem_cons_of_mem x List.mem_cons_self)
    have hz := hmem z (List.mem_cons_of_mem x (List.mem_cons_of_mem y List.mem_cons_self))
    have hxy_le : dist (pos v) (pos x) ≤ dist (pos v) (pos y) :=
      (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
    have hyz_le : dist (pos v) (pos y) ≤ dist (pos v) (pos z) :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 z List.mem_cons_self
    have hne_xy : x ≠ y := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
    have hne_xz : x ≠ z := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
    have hne_yz : y ≠ z := fun h ↦
      (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h])
    rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    first | exact (hne_xy rfl).elim | exact (hne_xz rfl).elim | exact (hne_yz rfl).elim |
      exact hxyz | linarith
  have hprep : prepareCandidates pos v 3 [a, b, c] = [a, b, c] := by
    unfold prepareCandidates
    change ([a, b, c].mergeSort le).dedup.take 3 = [a, b, c]
    rw [hms, List.dedup_eq_self.mpr hnd3]
    simp
  unfold updateNeighbors updateNeighborsLoop
  rw [hprep]
  simp only [List.foldl_cons, List.foldl_nil, updateNeighborsStep, List.find?_nil,
    List.nil_append, List.find?_cons]
  simp [hb, hc]

end UpdateNeighbors

/-! ### Algorithm 1: Sequential `RNN-Descent` (`main.tex:196-213`) -/

section RnnDescent

variable {V X : Type*} [PseudoMetricSpace X]

/-- Apply a single vertex's `UPDATE_NEIGHBORS` outcome to a dynamic adjacency-list graph `adj`:
replace `adj v` by `out.refined` and append `n` to `adj n'` for every redirected `(n', n)`. -/
noncomputable def applyUpdateNeighbors [DecidableEq V] (pos : V → X) (R : ℕ)
    (adj : V → List V) (v : V) : V → List V :=
  let out := updateNeighbors pos v R (adj v)
  out.redirects.foldl
    (fun g p ↦ Function.update g p.1 (g p.1 ++ [p.2]))
    (Function.update adj v out.refined)

/-- One sequential inner sweep (`∀ v ∈ V : UPDATE_NEIGHBORS(v, R, N_v)`, Algorithm 1 line 6,
`main.tex:206`) over vertex list `order`. -/
noncomputable def rnnInnerSweep [DecidableEq V] (pos : V → X) (R : ℕ) (order : List V)
    (adj : V → List V) : V → List V :=
  order.foldl (applyUpdateNeighbors pos R) adj

/-- Reverse-edge insertion (`∀ v ∈ V : ADD_REVERSE_EDGES(v, R, N_v)`, Algorithm 1 line 9,
`main.tex:209`): for each `v ∈ order` and `n ∈ adj v`, add `v` to `adj n`. -/
def addReverseEdges [DecidableEq V] (order : List V) (adj : V → List V) : V → List V :=
  order.foldl
    (fun g v ↦ (g v).foldl (fun g' n ↦ Function.update g' n (g' n ++ [v])) g)
    adj

/-- Algorithm 1 (`RNN-Descent`, `main.tex:196-213`): run `T₁` outer iterations, each performing
`T₂` sequential `rnnInnerSweep` passes followed by `addReverseEdges` on every outer iteration
except the last (`t₁ ≠ T₁`). -/
noncomputable def rnnDescent [DecidableEq V] (pos : V → X) (R T₁ T₂ : ℕ) (order : List V)
    (init : V → List V) : V → List V :=
  match T₁ with
  | 0 => init
  | t₁ + 1 =>
    let afterInner := (rnnInnerSweep pos R order)^[T₂] init
    match t₁ with
    | 0 => afterInner
    | k + 1 => rnnDescent pos R (k + 1) T₂ order (addReverseEdges order afterInner)

/-- Directed graph `Digraph V` output by Algorithm 1 (`Graph(V, E)`, `main.tex:202`). -/
noncomputable def rnnDescentDigraph [DecidableEq V] (pos : V → X) (R T₁ T₂ : ℕ) (order : List V)
    (init : V → List V) : Digraph V where
  Adj v n := n ∈ rnnDescent pos R T₁ T₂ order init v

/-- Exact count of inner refinement sweeps executed by Algorithm 1 (`T₁ * T₂`). -/
def rnnDescentInnerRounds (T₁ T₂ : ℕ) : ℕ :=
  match T₁ with
  | 0 => 0
  | t₁ + 1 =>
    match t₁ with
    | 0 => T₂
    | k + 1 => T₂ + rnnDescentInnerRounds (k + 1) T₂

/-- Exact count of reverse-edge passes executed by Algorithm 1 (`T₁ - 1`). -/
def rnnDescentReverseRounds (T₁ : ℕ) : ℕ :=
  match T₁ with
  | 0 => 0
  | t₁ + 1 =>
    match t₁ with
    | 0 => 0
    | k + 1 => 1 + rnnDescentReverseRounds (k + 1)

/-- Algorithm 1 executes exactly `T₁ * T₂` inner refinement sweeps and `T₁ - 1` reverse-edge
passes (`main.tex:204-211`). -/
theorem rnnDescent_round_counts (T₁ T₂ : ℕ) :
    rnnDescentInnerRounds T₁ T₂ = T₁ * T₂ ∧ rnnDescentReverseRounds T₁ = T₁ - 1 := by
  induction T₁ with
  | zero => simp [rnnDescentInnerRounds, rnnDescentReverseRounds]
  | succ t₁ ih =>
    cases t₁ with
    | zero => simp [rnnDescentInnerRounds, rnnDescentReverseRounds]
    | succ k =>
      rcases ih with ⟨hi, hr⟩
      refine ⟨?_, ?_⟩
      · dsimp only [rnnDescentInnerRounds]
        rw [hi]
        ring
      · dsimp only [rnnDescentReverseRounds]
        rw [hr]
        omega

/-- Loop-freeness invariant for an adjacency-list graph `adj : V → List V`. -/
def AdjListLoopFree (adj : V → List V) : Prop :=
  ∀ v : V, v ∉ adj v

private theorem foldl_append_loopFree [DecidableEq V] (l : List (V × V)) (g : V → List V)
    (hg : AdjListLoopFree g) (hl : ∀ p ∈ l, p.1 ≠ p.2) :
    AdjListLoopFree (l.foldl (fun acc p ↦ Function.update acc p.1 (acc p.1 ++ [p.2])) g) := by
  induction l generalizing g with
  | nil => exact hg
  | cons p rest ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun q hq ↦ hl q (List.mem_cons_of_mem p hq))
    intro w
    by_cases hw : w = p.1
    · subst hw
      simp only [Function.update_self, List.mem_append, List.mem_singleton, not_or]
      exact ⟨hg p.1, hl p List.mem_cons_self⟩
    · simp only [Function.update_of_ne hw]
      exact hg w

/-- `applyUpdateNeighbors` preserves loop-freeness. -/
theorem applyUpdateNeighbors_preserves_loopFree [DecidableEq V] (pos : V → X) (R : ℕ)
    {adj : V → List V} (hlf : AdjListLoopFree adj) (v : V) :
    AdjListLoopFree (applyUpdateNeighbors pos R adj v) := by
  unfold applyUpdateNeighbors
  refine foldl_append_loopFree _ _ ?_ ?_
  · intro w
    by_cases hw : w = v
    · subst hw
      simp only [Function.update_self]
      intro hmem
      exact hlf w (updateNeighbors_refined_subset pos w R (adj w) hmem)
    · simp only [Function.update_of_ne hw]
      exact hlf w
  · intro p hp
    exact (updateNeighbors_redirect_spec pos v R (adj v) hp).2.1

/-- `rnnInnerSweep` preserves loop-freeness. -/
theorem rnnInnerSweep_preserves_loopFree [DecidableEq V] (pos : V → X) (R : ℕ) (order : List V)
    {adj : V → List V} (hlf : AdjListLoopFree adj) :
    AdjListLoopFree (rnnInnerSweep pos R order adj) := by
  unfold rnnInnerSweep
  induction order generalizing adj with
  | nil => exact hlf
  | cons v rest ih =>
    exact ih (applyUpdateNeighbors_preserves_loopFree pos R hlf v)

/-- `addReverseEdges` preserves loop-freeness. -/
theorem addReverseEdges_preserves_loopFree [DecidableEq V] (order : List V)
    {adj : V → List V} (hlf : AdjListLoopFree adj) :
    AdjListLoopFree (addReverseEdges order adj) := by
  unfold addReverseEdges
  have hstep : ∀ (v : V) (l : List V) (g : V → List V),
      AdjListLoopFree g → v ∉ l →
      AdjListLoopFree (l.foldl (fun g' n ↦ Function.update g' n (g' n ++ [v])) g) := by
    intro v l
    induction l with
    | nil => intro g hg _; exact hg
    | cons n ns ihn =>
      intro g hg hvn
      simp only [List.foldl_cons]
      refine ihn _ ?_ (fun hm ↦ hvn (List.mem_cons_of_mem n hm))
      intro w
      by_cases hw : w = n
      · subst hw
        simp only [Function.update_self, List.mem_append, List.mem_singleton, not_or]
        exact ⟨hg w, fun heq ↦ hvn (heq ▸ List.mem_cons_self)⟩
      · simp only [Function.update_of_ne hw]
        exact hg w
  induction order generalizing adj with
  | nil => exact hlf
  | cons v rest ih =>
    simp only [List.foldl_cons]
    exact ih (hstep v (adj v) adj hlf (hlf v))

/-- **Loop-freeness of Algorithm 1 (`RNN-Descent`, `main.tex:196-213`)**: if the initial random
neighbor lists contain no self-edges, then the output graph `rnnDescentDigraph` is loop-free for
all `R, T₁, T₂ : ℕ`. -/
theorem rnnDescent_preserves_loopFree [DecidableEq V] (pos : V → X) (R T₁ T₂ : ℕ)
    (order : List V) {init : V → List V} (hlf : AdjListLoopFree init) :
    AdjListLoopFree (rnnDescent pos R T₁ T₂ order init) := by
  induction T₁ generalizing init with
  | zero => exact hlf
  | succ t₁ ih =>
    have hiter : ∀ k : ℕ, AdjListLoopFree ((rnnInnerSweep pos R order)^[k] init) := by
      intro k
      induction k with
      | zero => exact hlf
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        exact rnnInnerSweep_preserves_loopFree pos R order ihm
    cases t₁ with
    | zero =>
      unfold rnnDescent
      exact hiter T₂
    | succ k =>
      unfold rnnDescent
      exact ih (addReverseEdges_preserves_loopFree order (hiter T₂))

private noncomputable def pt1D (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x)

private theorem dist_pt1D (a b : ℝ) : dist (pt1D a) (pt1D b) = |a - b| := by
  rw [EuclideanSpace.dist_eq]
  simp [pt1D, Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- **Dynamic-pool overflow in CPU RNN-Descent (`main.tex:513-517`)**: unlike GRNND's
fixed-capacity `DoubleBuffer`, sequential redirection `N_{n'} ← N_{n'} ∪ {n}` (Algorithm 2 line 10)
can enlarge an already-processed neighbor list strictly beyond `R` within a single sweep. -/
theorem rnnDescent_dynamic_pool_can_exceed_cap :
    ∃ (pos : Fin 3 → EuclideanSpace ℝ (Fin 1)) (adj : Fin 3 → List (Fin 3)),
      (∀ v, (adj v).length ≤ 2) ∧
      2 < (applyUpdateNeighbors pos 2 adj 0 1).length := by
  let pos : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    fun v ↦ match v with
      | ⟨0, _⟩ => pt1D 0
      | ⟨1, _⟩ => pt1D 1
      | ⟨2, _⟩ => pt1D 2
  let adj : Fin 3 → List (Fin 3) :=
    fun v ↦ match v with
      | ⟨0, _⟩ => [1, 2]
      | ⟨1, _⟩ => [0, 2]
      | ⟨2, _⟩ => [1]
  refine ⟨pos, adj, ?_, ?_⟩
  · intro v; fin_cases v <;> simp [adj]
  · have hd01 : dist (pos 0) (pos 1) = 1 := by simp only [pos, dist_pt1D]; norm_num
    have hd02 : dist (pos 0) (pos 2) = 2 := by simp only [pos, dist_pt1D]; norm_num
    have hd21 : dist (pos 2) (pos 1) = 1 := by simp only [pos, dist_pt1D]; norm_num
    have hprep : prepareCandidates pos 0 2 (adj 0) = [1, 2] := by
      let le : Fin 3 → Fin 3 → Bool :=
        fun a b ↦ decide (dist (pos 0) (pos a) ≤ dist (pos 0) (pos b))
      have hperm : List.Perm (([1, 2] : List (Fin 3)).mergeSort le) [1, 2] :=
        List.mergeSort_perm [1, 2] le
      have htrans : ∀ a b c : Fin 3, le a b = true → le b c = true → le a c = true := by
        intro a b c hab hbc
        simp only [le, decide_eq_true_eq] at hab hbc ⊢
        exact hab.trans hbc
      have htotal : ∀ a b : Fin 3, (le a b || le b a) = true := by
        intro a b
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _
      have hpw : (([1, 2] : List (Fin 3)).mergeSort le).Pairwise
          (fun a b ↦ dist (pos 0) (pos a) ≤ dist (pos 0) (pos b)) :=
        (List.pairwise_mergeSort htrans htotal [1, 2]).imp fun h ↦ of_decide_eq_true h
      have hms : ([1, 2] : List (Fin 3)).mergeSort le = [1, 2] := by
        have hlen : (([1, 2] : List (Fin 3)).mergeSort le).length = 2 := hperm.length_eq
        rcases List.length_eq_two.mp hlen with ⟨a, b, hab⟩
        rw [hab] at hperm hpw
        have ha : a = 1 ∨ a = 2 := by
          have := hperm.subset (List.mem_cons_self (a := a) (l := [b]))
          simpa using this
        have hb : b = 1 ∨ b = 2 := by
          have := hperm.subset (List.mem_cons_of_mem a List.mem_cons_self)
          simpa using this
        have hnd : [a, b].Nodup := hperm.nodup_iff.mpr (by decide)
        have hne : a ≠ b := (List.nodup_cons.mp hnd).1 |> fun h ↦ by simpa using h
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hne rfl).elim
        · exact hab
        · have hle21 : dist (pos 0) (pos 2) ≤ dist (pos 0) (pos 1) :=
            (List.pairwise_cons.mp hpw).1 1 List.mem_cons_self
          linarith
        · exact (hne rfl).elim
      unfold prepareCandidates
      change (([1, 2] : List (Fin 3)).mergeSort le).dedup.take 2 = [1, 2]
      rw [hms]
      decide
    have hout : updateNeighbors pos 0 2 (adj 0) = ⟨[1], [(1, 2)]⟩ := by
      unfold updateNeighbors updateNeighborsLoop
      rw [hprep]
      simp only [List.foldl_cons, List.foldl_nil, updateNeighborsStep, List.find?_nil,
        List.nil_append, List.find?_cons]
      have hblock : dist (pos 2) (pos 1) ≤ dist (pos 0) (pos 2) := by linarith
      simp [hblock]
    unfold applyUpdateNeighbors
    rw [hout]
    simp [adj]

end RnnDescent

end Papers.arxiv_2510_02774

end
