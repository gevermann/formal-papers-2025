module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystal Guo, Gordon F. Royle, "Cubic graphs
   with no eigenvalues in the interval (-2,0)", arXiv:2506.05861 (v1),
   https://arxiv.org/abs/2506.05861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05861.CycleWalks

import Mathlib.Tactic.Ring

/-!
# Third Neighbors, Girth-Corona Constraints, and Regular Graph Identification (`arXiv:2506.05861v1`)

This module develops the unique third-neighbor API `thirdNeighbor` along a cycle in a finite cubic
graph, proves girth-based constraints (`3..9 ≤ G.egirth`) on coincidences, edges, and common
neighbors among third neighbors and arbitrary vertices, and promotes injective homomorphisms into
connected finite regular graphs of equal degree to graph isomorphisms.

## Main declarations

- `Papers.«arxiv-2506.05861».thirdNeighbor`, `Papers.«arxiv-2506.05861».thirdNeighbor_adj`,
  `Papers.«arxiv-2506.05861».thirdNeighbor_ne_prev`,
  `Papers.«arxiv-2506.05861».thirdNeighbor_ne_next`,
  `Papers.«arxiv-2506.05861».adj_cycle_iff_eq_prev_or_next_or_thirdNeighbor`,
  `Papers.«arxiv-2506.05861».thirdNeighbor_notMem_range_of_egirth`,
  `Papers.«arxiv-2506.05861».cycle_adj_thirdNeighbor_iff_thirdNeighbor_eq`: unique third
  neighbors `v_i` off a cycle `C`.
- `Papers.«arxiv-2506.05861».eq_or_add_two_of_thirdNeighbor_eq`,
  `Papers.«arxiv-2506.05861».thirdNeighbor_injective_of_five_le_egirth`,
  `Papers.«arxiv-2506.05861».cycle_adj_thirdNeighbor_iff_of_five_le_egirth`,
  `Papers.«arxiv-2506.05861».adj_thirdNeighbor_imp_of_five_le_egirth`,
  `Papers.«arxiv-2506.05861».adj_thirdNeighbor_imp_of_egirth_six`,
  `Papers.«arxiv-2506.05861».not_adj_thirdNeighbor_of_seven_le_egirth`,
  `Papers.«arxiv-2506.05861».commonNeighbor_thirdNeighbor_imp_of_five_le_egirth`,
  `Papers.«arxiv-2506.05861».disjoint_neighborFinset_thirdNeighbor_of_nine_le_egirth`: girth
  constraints on coincidences, edges, and common neighbors among `v_i`.
- `Papers.«arxiv-2506.05861».disjoint_neighborFinset_of_adj_of_four_le_egirth`,
  `Papers.«arxiv-2506.05861».card_inter_neighborFinset_le_one_of_five_le_egirth`: general
  short-cycle obstructions.
- `Papers.«arxiv-2506.05861».nonempty_iso_of_hom_injective_of_isRegularOfDegree`: promotes an
  injective homomorphism between connected finite regular graphs of equal degree to `≃g`.

## Source correspondence

- `hardpart.tex` (`9-14`, `35-36`, `98-99`, `162-163`): `thirdNeighbor` and girth-based
  disjointness/adjacency constraints.
- `girth9plus.tex` (`11`): `disjoint_neighborFinset_thirdNeighbor_of_nine_le_egirth`.

-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2506_05861

section CycleCorona

variable {V : Type*}

private lemma walk_len_three_egirth {G : SimpleGraph V} {g : ℕ} [NeZero g]
    (hgirth : (g : ℕ∞) ≤ G.egirth) {u : ZMod g → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1)))
    {a : ZMod g} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ g) {x y : V}
    (hx_ext : x ∉ Set.range u) (hy_ext : y ∉ Set.range u)
    (h1 : G.Adj (u (a + (k : ZMod g))) x) (hxy : G.Adj x y) (h2 : G.Adj y (u a)) :
    g ≤ k + 3 := by
  have hk_lt : k < g := by omega
  let q : G.Walk (u (a + (k : ZMod g))) (u a) := .cons h1 (.cons hxy (.cons h2 .nil))
  have hne_end : u (a + (k : ZMod g)) ≠ u a := by
    intro heq
    have hk0 : (k : ZMod g) = 0 := by simpa using hu_inj heq
    have hv := congrArg ZMod.val hk0
    rw [ZMod.val_natCast_of_lt hk_lt, ZMod.val_zero] at hv
    omega
  have hq_path : q.IsPath := by
    simp only [q, SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨fun h ↦ hx_ext ⟨a + k, h⟩, fun h ↦ hy_ext ⟨a + k, h⟩, hne_end⟩,
      ⟨hxy.ne, fun h ↦ hx_ext ⟨a, h.symm⟩⟩, fun h ↦ hy_ext ⟨a, h.symm⟩⟩
  have hq_ext : ∀ z ∈ q.support.tail.dropLast, z ∉ Set.range u := by
    intro z hz
    change z ∈ [x, y] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcyc := isCycle_cycleArcWalk_append u hu_adj hu_inj a hk1 hk_lt q hq_path hq_ext
    (fun hq1 ↦ by simp [q] at hq1)
  have hle := hcyc.1.egirth_le_length
  rw [hcyc.2] at hle
  have : g ≤ k + q.length := Nat.cast_le.mp (hgirth.trans hle)
  simpa [q] using this

section ThirdNeighbor

private lemma zmod_two_ne_zero {g : ℕ} (hg : 3 ≤ g) : (2 : ZMod g) ≠ 0 := by
  have : NeZero g := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_zero, ← Nat.cast_ofNat, ZMod.val_natCast_of_lt (by omega)] at hv
  omega

private lemma cycle_prev_ne_next {g : ℕ} (hg : 3 ≤ g)
    (u : ZMod g → V) (hu_inj : Function.Injective u) (i : ZMod g) :
    u (i - 1) ≠ u (i + 1) := by
  intro h
  have h1 : i - 1 = i + 1 := hu_inj h
  have h2 : (2 : ZMod g) = 0 := by
    calc (2 : ZMod g) = (i + 1) - (i - 1) := by ring
      _ = (i - 1) - (i - 1) := by rw [← h1]
      _ = 0 := sub_self _
  exact zmod_two_ne_zero hg h2

variable [Fintype V]

/-- Existence and uniqueness of the third neighbor of cycle vertex `u i` outside `{u (i - 1),
u (i + 1)}` in a cubic graph `G`. -/
theorem existsUnique_thirdNeighbor {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {g : ℕ} (hg : 3 ≤ g)
    (u : ZMod g → V) (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) (i : ZMod g) :
    ∃! w : V, G.Adj (u i) w ∧ w ≠ u (i - 1) ∧ w ≠ u (i + 1) := by
  classical
  let S : Finset V := {u (i - 1), u (i + 1)}
  have hprev : G.Adj (u i) (u (i - 1)) := by
    simpa [sub_add_cancel] using (hu_adj (i - 1)).symm
  have hnext : G.Adj (u i) (u (i + 1)) := hu_adj i
  have hS_sub : S ⊆ G.neighborFinset (u i) := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [SimpleGraph.mem_neighborFinset, hprev, hnext]
  have hS_card : S.card = 2 := Finset.card_pair (cycle_prev_ne_next hg u hu_inj i)
  have hdiff_card : (G.neighborFinset (u i) \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset hS_sub, G.card_neighborFinset_eq_degree, hreg (u i), hS_card]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdiff_card
  have hw_mem : w ∈ G.neighborFinset (u i) \ S := hw ▸ Finset.mem_singleton_self w
  simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, S, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hw_mem
  refine ⟨w, hw_mem, fun y hy ↦ ?_⟩
  have hy_mem : y ∈ G.neighborFinset (u i) \ S := by
    simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, S, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    exact hy
  rw [hw, Finset.mem_singleton] at hy_mem
  exact hy_mem

/-- The unique third neighbor `v_i` of cycle vertex `u_i` outside `{u_{i-1}, u_{i+1}}` in a
cubic graph `G`. -/
noncomputable def thirdNeighbor (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {g : ℕ} (hg : 3 ≤ g)
    (u : ZMod g → V) (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) (i : ZMod g) : V :=
  (existsUnique_thirdNeighbor hreg hg u hu_inj hu_adj i).choose

/-- `thirdNeighbor ... i` is adjacent to `u i`. -/
theorem thirdNeighbor_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {g : ℕ} (hg : 3 ≤ g)
    {u : ZMod g → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) (i : ZMod g) :
    G.Adj (u i) (thirdNeighbor G hreg hg u hu_inj hu_adj i) :=
  ((existsUnique_thirdNeighbor hreg hg u hu_inj hu_adj i).choose_spec.1).1

/-- `thirdNeighbor ... i` is distinct from `u (i - 1)`. -/
theorem thirdNeighbor_ne_prev {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {g : ℕ} (hg : 3 ≤ g)
    {u : ZMod g → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) (i : ZMod g) :
    thirdNeighbor G hreg hg u hu_inj hu_adj i ≠ u (i - 1) :=
  ((existsUnique_thirdNeighbor hreg hg u hu_inj hu_adj i).choose_spec.1).2.1

/-- `thirdNeighbor ... i` is distinct from `u (i + 1)`. -/
theorem thirdNeighbor_ne_next {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {g : ℕ} (hg : 3 ≤ g)
    {u : ZMod g → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) (i : ZMod g) :
    thirdNeighbor G hreg hg u hu_inj hu_adj i ≠ u (i + 1) :=
  ((existsUnique_thirdNeighbor hreg hg u hu_inj hu_adj i).choose_spec.1).2.2

/-- A vertex `w` is adjacent to `u i` iff `w = u (i - 1)`, `w = u (i + 1)`, or
`w = thirdNeighbor ... i`. -/
theorem adj_cycle_iff_eq_prev_or_next_or_thirdNeighbor {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {g : ℕ} (hg : 3 ≤ g)
    {u : ZMod g → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) (i : ZMod g) (w : V) :
    G.Adj (u i) w ↔ w = u (i - 1) ∨ w = u (i + 1) ∨
      w = thirdNeighbor G hreg hg u hu_inj hu_adj i := by
  constructor
  · intro hadj
    by_cases h1 : w = u (i - 1); · exact Or.inl h1
    by_cases h2 : w = u (i + 1); · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr
      ((existsUnique_thirdNeighbor hreg hg u hu_inj hu_adj i).choose_spec.2 w ⟨hadj, h1, h2⟩))
  · rintro (rfl | rfl | rfl)
    · simpa [sub_add_cancel] using (hu_adj (i - 1)).symm
    · exact hu_adj i
    · exact thirdNeighbor_adj hreg hg hu_inj hu_adj i

/-- Every third neighbor `v i` lies outside the cycle `Set.range u` when `G.egirth ≥ g ≥ 3`. -/
theorem thirdNeighbor_notMem_range_of_egirth {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {g : ℕ} [NeZero g] (hg3 : 3 ≤ g)
    (hgirth : (g : ℕ∞) ≤ G.egirth) {u : ZMod g → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) (i : ZMod g) :
    thirdNeighbor G hreg hg3 u hu_inj hu_adj i ∉ Set.range u := by
  rintro ⟨j, hj⟩
  have hadj := thirdNeighbor_adj hreg hg3 hu_inj hu_adj i
  rw [← hj, cycle_adj_iff_of_egirth hgirth u hu_inj hu_adj] at hadj
  rcases hadj with rfl | rfl
  · exact thirdNeighbor_ne_next hreg hg3 hu_inj hu_adj i hj.symm
  · exact thirdNeighbor_ne_prev hreg hg3 hu_inj hu_adj i hj.symm

/-- For any `g ≥ 3` with `G.egirth ≥ g`, a cycle vertex `u j` is adjacent to `v i` iff
`v j = v i`. -/
theorem cycle_adj_thirdNeighbor_iff_thirdNeighbor_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {g : ℕ} [NeZero g] (hg3 : 3 ≤ g)
    (hgirth : (g : ℕ∞) ≤ G.egirth) {u : ZMod g → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) (i j : ZMod g) :
    G.Adj (u j) (thirdNeighbor G hreg hg3 u hu_inj hu_adj i) ↔
      thirdNeighbor G hreg hg3 u hu_inj hu_adj j =
        thirdNeighbor G hreg hg3 u hu_inj hu_adj i := by
  constructor
  · intro hji
    rw [adj_cycle_iff_eq_prev_or_next_or_thirdNeighbor hreg hg3 hu_inj hu_adj] at hji
    have hv_ext := thirdNeighbor_notMem_range_of_egirth hreg hg3 hgirth hu_inj hu_adj i
    rcases hji with h | h | h
    · exact absurd ⟨_, h.symm⟩ hv_ext
    · exact absurd ⟨_, h.symm⟩ hv_ext
    · exact h.symm
  · intro h
    rw [← h]
    exact thirdNeighbor_adj hreg hg3 hu_inj hu_adj j

/-- If `v_i = v_j` (`i ≠ j`) in a cycle of girth `g ≥ 4`, then `g = 4` and `j = i + 2`. -/
theorem eq_or_add_two_of_thirdNeighbor_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {g : ℕ} [NeZero g] (hg4 : 4 ≤ g)
    (hgirth : (g : ℕ∞) ≤ G.egirth) {u : ZMod g → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) {i j : ZMod g}
    (heq : thirdNeighbor G hreg (by omega) u hu_inj hu_adj i =
      thirdNeighbor G hreg (by omega) u hu_inj hu_adj j) :
    i = j ∨ (g = 4 ∧ j = i + 2) := by
  by_cases hij : i = j
  · exact Or.inl hij
  right
  let v := thirdNeighbor G hreg (by omega) u hu_inj hu_adj
  have hv_ext : v i ∉ Set.range u :=
    thirdNeighbor_notMem_range_of_egirth hreg (by omega) hgirth hu_inj hu_adj i
  obtain ⟨a, b, k, hpair, hk1, hk2, hab⟩ := exists_arc_le_half_of_ne i j hij
  subst hab
  have hk_lt : k < g := by omega
  have h1 : G.Adj (u (a + (k : ZMod g))) (v i) := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hveq : v a = v (a + (k : ZMod g)) := heq
      rw [hveq]
      exact thirdNeighbor_adj hreg (by omega) hu_inj hu_adj (a + k)
    · exact thirdNeighbor_adj hreg (by omega) hu_inj hu_adj (a + k)
  have h2 : G.Adj (v i) (u a) := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (thirdNeighbor_adj hreg (by omega) hu_inj hu_adj a).symm
    · have hveq : v (a + (k : ZMod g)) = v a := heq
      rw [hveq]
      exact (thirdNeighbor_adj hreg (by omega) hu_inj hu_adj a).symm
  let q : G.Walk (u (a + (k : ZMod g))) (u a) := .cons h1 (.cons h2 .nil)
  have hq_path : q.IsPath := by
    simp only [q, SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨fun h ↦ hv_ext ⟨a + k, h⟩, ?_⟩, fun h ↦ hv_ext ⟨a, h.symm⟩⟩
    intro heq'
    have hk0 : (k : ZMod g) = 0 := by simpa using hu_inj heq'
    have hv := congrArg ZMod.val hk0
    rw [ZMod.val_natCast_of_lt hk_lt, ZMod.val_zero] at hv
    omega
  have hcyc := isCycle_cycleArcWalk_append u hu_adj hu_inj a hk1 hk_lt q hq_path
    (fun z hz ↦ by
      change z ∈ [v i] at hz
      simp only [List.mem_singleton] at hz
      subst hz
      exact hv_ext)
    (fun hq1 ↦ by simp [q] at hq1)
  have hle := hcyc.1.egirth_le_length
  rw [hcyc.2] at hle
  have hge : g ≤ k + 2 := by
    have : g ≤ k + q.length := Nat.cast_le.mp (hgirth.trans hle)
    simpa [q] using this
  have hk_eq : k = 2 := by omega
  have hg4' : g = 4 := by omega
  refine ⟨hg4', ?_⟩
  subst hg4' hk_eq
  rcases hpair with ⟨rfl, hbj⟩ | ⟨rfl, hai⟩
  · simpa using hbj.symm
  · have h22 : (2 : ZMod 4) + 2 = 0 := by decide
    calc a = a + ((2 : ZMod 4) + 2) := by rw [h22, add_zero]
      _ = (a + (2 : ZMod 4)) + 2 := by ring
      _ = i + 2 := by simpa using congrArg (· + (2 : ZMod 4)) hai

/-- When `5 ≤ g ≤ G.egirth`, the third neighbors `v_i` are pairwise distinct. -/
theorem thirdNeighbor_injective_of_five_le_egirth {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {g : ℕ} [NeZero g] (hg5 : 5 ≤ g)
    (hgirth : (g : ℕ∞) ≤ G.egirth) {u : ZMod g → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) :
    Function.Injective (thirdNeighbor G hreg (by omega) u hu_inj hu_adj) := by
  intro i j heq
  rcases eq_or_add_two_of_thirdNeighbor_eq hreg (by omega) hgirth hu_inj hu_adj heq with
    rfl | ⟨hg4, _⟩
  · rfl
  · omega

/-- If `G.egirth ≥ g ≥ 5`, then `u j` is adjacent to `v i` iff `j = i`. -/
theorem cycle_adj_thirdNeighbor_iff_of_five_le_egirth {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {g : ℕ} [NeZero g] (hg5 : 5 ≤ g)
    (hgirth : (g : ℕ∞) ≤ G.egirth) {u : ZMod g → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) (i j : ZMod g) :
    G.Adj (u j) (thirdNeighbor G hreg (by omega) u hu_inj hu_adj i) ↔ j = i := by
  rw [cycle_adj_thirdNeighbor_iff_thirdNeighbor_eq hreg (by omega) hgirth hu_inj hu_adj]
  exact (thirdNeighbor_injective_of_five_le_egirth hreg hg5 hgirth hu_inj hu_adj).eq_iff

/-- If `5 ≤ g ≤ G.egirth` and `v i ~ v j`, then the shorter cycle arc `k` between `i` and `j`
satisfies `g ≤ k + 3`. -/
theorem adj_thirdNeighbor_imp_of_five_le_egirth {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {g : ℕ} [NeZero g] (hg5 : 5 ≤ g)
    (hgirth : (g : ℕ∞) ≤ G.egirth) {u : ZMod g → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) {i j : ZMod g}
    (hadj : G.Adj (thirdNeighbor G hreg (by omega) u hu_inj hu_adj i)
      (thirdNeighbor G hreg (by omega) u hu_inj hu_adj j)) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ g ∧ g ≤ k + 3 ∧ (j = i + (k : ZMod g) ∨ i = j + (k : ZMod g)) := by
  have hij : i ≠ j := by rintro rfl; exact hadj.ne rfl
  obtain ⟨a, b, k, hpair, hk1, hk2, hab⟩ := exists_arc_le_half_of_ne i j hij
  have hv_ext := thirdNeighbor_notMem_range_of_egirth hreg (by omega) hgirth hu_inj hu_adj
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hge := walk_len_three_egirth hgirth hu_inj hu_adj hk1 hk2 (hv_ext b) (hv_ext a)
      (hab ▸ thirdNeighbor_adj hreg (by omega) hu_inj hu_adj b) hadj.symm
      (thirdNeighbor_adj hreg (by omega) hu_inj hu_adj a).symm
    exact ⟨k, hk1, hk2, hge, Or.inl hab⟩
  · have hge := walk_len_three_egirth hgirth hu_inj hu_adj hk1 hk2 (hv_ext b) (hv_ext a)
      (hab ▸ thirdNeighbor_adj hreg (by omega) hu_inj hu_adj b) hadj
      (thirdNeighbor_adj hreg (by omega) hu_inj hu_adj a).symm
    exact ⟨k, hk1, hk2, hge, Or.inr hab⟩

/-- When `g = 6 ≤ G.egirth`, `v i ~ v j` implies `j = i + 3`. -/
theorem adj_thirdNeighbor_imp_of_egirth_six {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hgirth : (6 : ℕ∞) ≤ G.egirth) {u : ZMod 6 → V}
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod 6, G.Adj (u t) (u (t + 1)))
    {i j : ZMod 6}
    (hadj : G.Adj (thirdNeighbor G hreg (by omega) u hu_inj hu_adj i)
      (thirdNeighbor G hreg (by omega) u hu_inj hu_adj j)) :
    j = i + 3 := by
  obtain ⟨k, _, hk2, hge, hdir⟩ :=
    adj_thirdNeighbor_imp_of_five_le_egirth (g := 6) hreg (by decide) hgirth hu_inj hu_adj hadj
  have hk3 : k = 3 := by omega
  subst hk3
  rcases hdir with h | h
  · simpa using h
  · have h33 : (3 : ZMod 6) + 3 = 0 := by decide
    rw [h]
    calc j = j + ((3 : ZMod 6) + 3) := by rw [h33, add_zero]
      _ = j + ((3 : ℕ) : ZMod 6) + 3 := by ring

/-- When `7 ≤ g ≤ G.egirth`, the third neighbors `v_i` form an independent set (`¬ v_i ~ v_j`). -/
theorem not_adj_thirdNeighbor_of_seven_le_egirth {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {g : ℕ} [NeZero g] (hg7 : 7 ≤ g)
    (hgirth : (g : ℕ∞) ≤ G.egirth) {u : ZMod g → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) (i j : ZMod g) :
    ¬ G.Adj (thirdNeighbor G hreg (by omega) u hu_inj hu_adj i)
      (thirdNeighbor G hreg (by omega) u hu_inj hu_adj j) := by
  intro hadj
  obtain ⟨k, _, hk2, hge, _⟩ :=
    adj_thirdNeighbor_imp_of_five_le_egirth hreg (by omega) hgirth hu_inj hu_adj hadj
  omega

/-- If `5 ≤ g ≤ G.egirth`, `i ≠ j`, and `w` is a common neighbor of `v i` and `v j`, then
`w ∉ Set.range u` and the shorter cycle arc `k` between `i` and `j` satisfies `g ≤ k + 4`. -/
theorem commonNeighbor_thirdNeighbor_imp_of_five_le_egirth {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {g : ℕ} [NeZero g] (hg5 : 5 ≤ g)
    (hgirth : (g : ℕ∞) ≤ G.egirth) {u : ZMod g → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) {i j : ZMod g} (hij : i ≠ j) {w : V}
    (hwi : G.Adj (thirdNeighbor G hreg (by omega) u hu_inj hu_adj i) w)
    (hwj : G.Adj (thirdNeighbor G hreg (by omega) u hu_inj hu_adj j) w) :
    w ∉ Set.range u ∧ ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ g ∧ g ≤ k + 4 ∧
      (j = i + (k : ZMod g) ∨ i = j + (k : ZMod g)) := by
  have hw_ext : w ∉ Set.range u := by
    rintro ⟨m, rfl⟩
    have hmi := (cycle_adj_thirdNeighbor_iff_of_five_le_egirth hreg hg5 hgirth hu_inj hu_adj i m).mp
      hwi.symm
    have hmj := (cycle_adj_thirdNeighbor_iff_of_five_le_egirth hreg hg5 hgirth hu_inj hu_adj j m).mp
      hwj.symm
    exact hij (hmi.symm.trans hmj)
  refine ⟨hw_ext, ?_⟩
  let v := thirdNeighbor G hreg (by omega) u hu_inj hu_adj
  have hv_inj : Function.Injective v :=
    thirdNeighbor_injective_of_five_le_egirth hreg hg5 hgirth hu_inj hu_adj
  have hv_ext := thirdNeighbor_notMem_range_of_egirth hreg (by omega) hgirth hu_inj hu_adj
  obtain ⟨a, b, k, hpair, hk1, hk2, hab⟩ := exists_arc_le_half_of_ne i j hij
  have hk_lt : k < g := by omega
  have hne_end : u (a + (k : ZMod g)) ≠ u a := by
    intro heq
    have hk0 : (k : ZMod g) = 0 := by simpa using hu_inj heq
    have hv' := congrArg ZMod.val hk0
    rw [ZMod.val_natCast_of_lt hk_lt, ZMod.val_zero] at hv'
    omega
  have hvb_va : v b ≠ v a := fun h ↦ by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hij (hv_inj h).symm
    · exact hij (hv_inj h)
  have h1 : G.Adj (u (a + (k : ZMod g))) (v b) :=
    hab ▸ thirdNeighbor_adj hreg (by omega) hu_inj hu_adj b
  have hwb : G.Adj (v b) w := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hwj
    · exact hwi
  have hwa : G.Adj w (v a) := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hwi.symm
    · exact hwj.symm
  have h2 : G.Adj (v a) (u a) :=
    (thirdNeighbor_adj hreg (by omega) hu_inj hu_adj a).symm
  let q : G.Walk (u (a + (k : ZMod g))) (u a) :=
    .cons h1 (.cons hwb (.cons hwa (.cons h2 .nil)))
  have hq_path : q.IsPath := by
    simp only [q, SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨fun h ↦ (hv_ext b) ⟨a + k, h⟩, fun h ↦ hw_ext ⟨a + k, h⟩,
      fun h ↦ (hv_ext a) ⟨a + k, h⟩, hne_end⟩,
      ⟨hwb.ne, hvb_va, fun h ↦ (hv_ext b) ⟨a, h.symm⟩⟩,
      ⟨hwa.ne, fun h ↦ hw_ext ⟨a, h.symm⟩⟩, fun h ↦ (hv_ext a) ⟨a, h.symm⟩⟩
  have hq_ext : ∀ z ∈ q.support.tail.dropLast, z ∉ Set.range u := by
    intro z hz
    change z ∈ [v b, w, v a] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact hv_ext b
    · exact hw_ext
    · exact hv_ext a
  have hcyc := isCycle_cycleArcWalk_append u hu_adj hu_inj a hk1 hk_lt q hq_path hq_ext
    (fun hq1 ↦ by simp [q] at hq1)
  have hle := hcyc.1.egirth_le_length
  rw [hcyc.2] at hle
  have hge : g ≤ k + 4 := by
    have : g ≤ k + q.length := Nat.cast_le.mp (hgirth.trans hle)
    simpa [q] using this
  refine ⟨k, hk1, hk2, hge, ?_⟩
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hab
  · exact Or.inr hab

/-- When `9 ≤ g ≤ G.egirth`, distinct third neighbors `v_i` and `v_j` have no common neighbors. -/
theorem disjoint_neighborFinset_thirdNeighbor_of_nine_le_egirth {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {g : ℕ} [NeZero g] (hg9 : 9 ≤ g)
    (hgirth : (g : ℕ∞) ≤ G.egirth) {u : ZMod g → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) {i j : ZMod g} (hij : i ≠ j) :
    Disjoint (G.neighborFinset (thirdNeighbor G hreg (by omega) u hu_inj hu_adj i))
      (G.neighborFinset (thirdNeighbor G hreg (by omega) u hu_inj hu_adj j)) := by
  rw [Finset.disjoint_left]
  intro w hwi hwj
  simp only [SimpleGraph.mem_neighborFinset] at hwi hwj
  obtain ⟨_, k, _, hk2, hge, _⟩ :=
    commonNeighbor_thirdNeighbor_imp_of_five_le_egirth hreg (by omega) hgirth hu_inj hu_adj hij
      hwi hwj
  omega

/-- When `G.egirth ≥ 4`, adjacent vertices have no common neighbors. -/
theorem disjoint_neighborFinset_of_adj_of_four_le_egirth {G : SimpleGraph V}
    [DecidableRel G.Adj] (hgirth : (4 : ℕ∞) ≤ G.egirth) {x y : V} (hxy : G.Adj x y) :
    Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  simp only [SimpleGraph.mem_neighborFinset] at hzx hzy
  have ht : (SimpleGraph.Walk.cons hxy (.cons hzy (.cons hzx.symm .nil)) :
      G.Walk x x).IsTrail := by
    simp [SimpleGraph.Walk.edges_cons, hxy.ne, hzx.ne, hzy.ne, hxy.ne.symm, hzx.ne.symm]
  have hsup : (SimpleGraph.Walk.cons hxy (.cons hzy (.cons hzx.symm .nil)) :
      G.Walk x x).support.tail.Nodup := by
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨hzy.ne, hxy.ne.symm⟩, hzx.ne.symm⟩
  have hc : (SimpleGraph.Walk.cons hxy (.cons hzy (.cons hzx.symm .nil)) :
      G.Walk x x).IsCycle :=
    (SimpleGraph.Walk.isCycle_def _).mpr ⟨ht, by simp, hsup⟩
  have hle := hc.egirth_le_length
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
  exact absurd (hgirth.trans hle) (by decide)

/-- When `G.egirth ≥ 5`, distinct vertices share at most one common neighbor. -/
theorem card_inter_neighborFinset_le_one_of_five_le_egirth {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] (hgirth : (5 : ℕ∞) ≤ G.egirth) {x y : V} (hxy : x ≠ y) :
    (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 1 := by
  by_contra hlt
  have hgt : 1 < (G.neighborFinset x ∩ G.neighborFinset y).card := Nat.lt_of_not_le hlt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha hb
  have ht : (SimpleGraph.Walk.cons ha.1 (.cons ha.2.symm (.cons hb.2 (.cons hb.1.symm .nil))) :
      G.Walk x x).IsTrail := by
    simp [SimpleGraph.Walk.edges_cons, hxy, hxy.symm, hab,
      ha.1.ne, ha.1.ne.symm, ha.2.ne.symm, hb.1.ne, hb.1.ne.symm, hb.2.ne]
  have hsup : (SimpleGraph.Walk.cons ha.1 (.cons ha.2.symm (.cons hb.2 (.cons hb.1.symm .nil))) :
      G.Walk x x).support.tail.Nodup := by
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨ha.2.ne.symm, hab, ha.1.ne.symm⟩, ⟨hb.2.ne, hxy.symm⟩, hb.1.ne.symm⟩
  have hc : (SimpleGraph.Walk.cons ha.1 (.cons ha.2.symm (.cons hb.2 (.cons hb.1.symm .nil))) :
      G.Walk x x).IsCycle :=
    (SimpleGraph.Walk.isCycle_def _).mpr ⟨ht, by simp, hsup⟩
  have hle := hc.egirth_le_length
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
  exact absurd (hgirth.trans hle) (by decide)

end ThirdNeighbor

section RegularIdentification

/-- An injective graph homomorphism from a nonempty finite `d`-regular graph `H` into a
connected finite `d`-regular graph `G` promotes to a graph isomorphism `H ≃g G`. -/
theorem nonempty_iso_of_hom_injective_of_isRegularOfDegree {W V : Type*}
    [Fintype W] [Nonempty W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    {d : ℕ} (hH : H.IsRegularOfDegree d) (hG : G.IsRegularOfDegree d) (hconn : G.Connected)
    (f : W → V) (hf_inj : Function.Injective f)
    (hf_hom : ∀ x y : W, H.Adj x y → G.Adj (f x) (f y)) :
    Nonempty (H ≃g G) := by
  classical
  have hnb (x : W) : (H.neighborFinset x).map ⟨f, hf_inj⟩ = G.neighborFinset (f x) := by
    refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
    · rw [Finset.mem_map] at hv
      obtain ⟨y, hy, rfl⟩ := hv
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hf_hom x y hy
    · rw [Finset.card_map, G.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree,
        hH x, hG (f x)]
  have hf_surj : Function.Surjective f := by
    intro v
    obtain ⟨w₀⟩ := ‹Nonempty W›
    have hreach : G.Reachable (f w₀) v := hconn (f w₀) v
    obtain ⟨p⟩ := hreach
    have hmem : ∀ {a b : V} (q : G.Walk a b), a ∈ Set.range f → b ∈ Set.range f := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a c b hac _ ih =>
        rintro ⟨x, rfl⟩
        have hc : c ∈ G.neighborFinset (f x) := by simp [SimpleGraph.mem_neighborFinset, hac]
        rw [← hnb x, Finset.mem_map] at hc
        obtain ⟨y, _, rfl⟩ := hc
        exact ih ⟨y, rfl⟩
    exact hmem p ⟨w₀, rfl⟩
  let eqv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨⟨eqv, ?_⟩⟩
  intro x y
  refine ⟨fun h ↦ ?_, fun h ↦ hf_hom x y h⟩
  have hy : eqv y ∈ G.neighborFinset (eqv x) := by
    simpa [SimpleGraph.mem_neighborFinset] using h
  change f y ∈ G.neighborFinset (f x) at hy
  rw [← hnb x, Finset.mem_map] at hy
  obtain ⟨y', hy', heq⟩ := hy
  obtain rfl : y' = y := hf_inj heq
  simpa [SimpleGraph.mem_neighborFinset] using hy'

end RegularIdentification

end CycleCorona

end Papers.arxiv_2506_05861
