module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Ma, Junqing Cai, "Fan's condition for
   completely independent spanning trees", arXiv:2502.11522v1, https://arxiv.org/abs/2502.11522v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11522.Section3Setup

/-!
# Case 1 (`|M| = 2`): Two Common Neighbors of the Extremal Pair

This module formalizes Case 1 ($|M| = 2$) of the main theorem for $3$-vertex-connected graphs of
order $n \ge 7$ satisfying $\mu_2(G) \ge n$ in Lean with standard axioms. When the extremal
distance-two pair $(x, y)$ has common neighborhood $M = \{u_1, u_2\}$ (forcing $D = \varnothing$
and $X, Y \ne \varnothing$), we prove that $\max\{d(u_1), d(u_2)\} \ge 4$, that $\{x, y, u_1\}$ is
not a vertex cut whenever $d(u_2) \ge 4$ or $u_1 u_2 \notin E(G)$, and construct explicit
$2$-CIST-partitions in both that regime and the remaining regime $d(u_2) = 3$ with
$u_1 u_2 \in E(G)$.

## Main declarations

* `Papers.arxiv_2502_11522.four_le_degree_or_of_card_partM_eq_two`:
  when $M = \{u_1, u_2\}$, at least one of $u_1$ and $u_2$ has degree at least $4$.
* `Papers.arxiv_2502_11522.preconnected_induce_compl_triple_of_card_partM_eq_two`:
  if $d(u_2) \ge 4$ or $\neg G.\mathrm{Adj}\ u_1\ u_2$, then deleting $\{x, y, u_1\}$ leaves a
  preconnected induced subgraph.
* `Papers.arxiv_2502_11522.hasCISTPartition_two_of_partM_pair_of_four_le_degree_or_not_adj`:
  constructs a $2$-CIST-partition via $(V_1, V_2) = (\{x, y, u_1\}, V \setminus V_1)$ when
  $d(u_1) \ge 4$ and ($d(u_2) \ge 4$ or $\neg G.\mathrm{Adj}\ u_1\ u_2$).
* `Papers.arxiv_2502_11522.hasCISTPartition_two_of_partM_pair_of_degree_eq_three_of_adj`:
  constructs a $2$-CIST-partition via $(V_1, V_2) = (\{y, u_1\}, V \setminus V_1)$ when
  $d(u_2) = 3$ and $G.\mathrm{Adj}\ u_1\ u_2$.
* `Papers.arxiv_2502_11522.hasCISTPartition_two_of_card_partM_eq_two`:
  every $3$-vertex-connected graph of order at least $7$ with $\mu_2(G) \ge n$ admitting an
  extremal distance-two pair with $|M| = 2$ has a $2$-CIST-partition.

## Source correspondence

* Section 3, Case 1 ($|M| = 2$, Claims 3.3 and 3.4, and Subcases 1.1–1.3) of Jie Ma and
  Junqing Cai, *Fan's condition for completely independent spanning trees*, `arXiv:2502.11522v1`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Set SimpleGraph

namespace Papers.arxiv_2502_11522

/-! ### Structural helpers for `|M| = 2` -/

private lemma card_partM_eq_two_of_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y u₁ u₂ : V}
    (hM : partM G x y = {u₁, u₂}) (hu₁₂ : u₁ ≠ u₂) :
    (partM G x y).card = 2 := by
  rw [hM, Finset.card_pair hu₁₂]

private lemma mem_partM_left_of_eq_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y u₁ u₂ : V}
    (hM : partM G x y = {u₁, u₂}) : u₁ ∈ partM G x y := by
  rw [hM]
  exact Finset.mem_insert_self u₁ {u₂}

private lemma mem_partM_right_of_eq_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y u₁ u₂ : V}
    (hM : partM G x y = {u₁, u₂}) : u₂ ∈ partM G x y := by
  rw [hM]
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)

private lemma mem_partM_ne_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y u : V} (hu : u ∈ partM G x y) :
    u ≠ x := by
  rintro rfl
  exact G.loopless.irrefl u (mem_partM.mp hu).1

private lemma mem_partM_ne_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y u : V} (hu : u ∈ partM G x y) :
    u ≠ y := by
  rintro rfl
  exact G.loopless.irrefl u (mem_partM.mp hu).2

private lemma mem_partX_ne_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V} (hz : z ∈ partX G x y) :
    z ≠ x := by
  rintro rfl
  exact G.loopless.irrefl z (mem_partX.mp hz).1

private lemma mem_partX_ne_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V} (hnadj : ¬ G.Adj x y)
    (hz : z ∈ partX G x y) :
    z ≠ y := by
  rintro rfl
  exact hnadj (mem_partX.mp hz).1

private lemma mem_partY_ne_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V} (hnadj : ¬ G.Adj x y)
    (hz : z ∈ partY G x y) :
    z ≠ x := by
  rintro rfl
  exact hnadj (mem_partY.mp hz).1.symm

private lemma mem_partY_ne_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V} (hz : z ∈ partY G x y) :
    z ≠ y := by
  rintro rfl
  exact G.loopless.irrefl z (mem_partY.mp hz).1

private lemma mem_partX_not_mem_partM {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V} (hz : z ∈ partX G x y) :
    z ∉ partM G x y :=
  Finset.disjoint_left.mp (disjoint_partX_partM G x y) hz

private lemma mem_partY_not_mem_partM {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V} (hz : z ∈ partY G x y) :
    z ∉ partM G x y :=
  Finset.disjoint_left.mp (disjoint_partY_partM G x y) hz

private lemma mem_partX_not_mem_partY {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V} (hz : z ∈ partX G x y) :
    z ∉ partY G x y :=
  Finset.disjoint_left.mp (disjoint_partX_partY G x y) hz

private lemma eq_or_mem_of_partM_eq_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) {x y u₁ u₂ : V} (hd : G.edist x y = 2)
    (hM : partM G x y = {u₁, u₂}) (hu₁₂ : u₁ ≠ u₂) (z : V) :
    z = x ∨ z = y ∨ z = u₁ ∨ z = u₂ ∨ z ∈ partX G x y ∨ z ∈ partY G x y := by
  have hD : partD G x y = ∅ :=
    partD_eq_empty_of_card_partM_eq_two hmu hd (card_partM_eq_two_of_pair hM hu₁₂)
  rcases eq_or_mem_part G x y z with rfl | rfl | hzM | hzX | hzY | hzD
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · rw [hM, Finset.mem_insert, Finset.mem_singleton] at hzM
    rcases hzM with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hzX))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hzY))))
  · simp [hD] at hzD

private lemma mem_part_or_eq_of_not_mem_triple {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) {x y u₁ u₂ : V} (hd : G.edist x y = 2)
    (hM : partM G x y = {u₁, u₂}) (hu₁₂ : u₁ ≠ u₂)
    {z : V} (hz : z ∉ ({x, y, u₁} : Finset V)) :
    z = u₂ ∨ z ∈ partX G x y ∨ z ∈ partY G x y := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  rcases eq_or_mem_of_partM_eq_pair hmu hd hM hu₁₂ z with
    rfl | rfl | rfl | rfl | hzX | hzY
  · exact (hz.1 rfl).elim
  · exact (hz.2.1 rfl).elim
  · exact (hz.2.2 rfl).elim
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hzX)
  · exact Or.inr (Or.inr hzY)

private lemma mem_triple_compl_of_mem_partX {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y u₁ : V} (hnadj : ¬ G.Adj x y)
    (hu₁ : u₁ ∈ partM G x y) {z : V} (hz : z ∈ partX G x y) :
    z ∈ (({x, y, u₁} : Finset V) : Set V)ᶜ := by
  simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨mem_partX_ne_left hz, mem_partX_ne_right hnadj hz, ?_⟩
  rintro rfl
  exact mem_partX_not_mem_partM hz hu₁

private lemma mem_triple_compl_of_mem_partY {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y u₁ : V} (hnadj : ¬ G.Adj x y)
    (hu₁ : u₁ ∈ partM G x y) {z : V} (hz : z ∈ partY G x y) :
    z ∈ (({x, y, u₁} : Finset V) : Set V)ᶜ := by
  simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨mem_partY_ne_left hnadj hz, mem_partY_ne_right hz, ?_⟩
  rintro rfl
  exact mem_partY_not_mem_partM hz hu₁

private lemma card_triple_eq_three_of_mem_partM {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y u₁ : V} (hxy : x ≠ y)
    (hu₁ : u₁ ∈ partM G x y) :
    ({x, y, u₁} : Finset V).card = 3 := by
  have hxu₁ : x ≠ u₁ := (mem_partM_ne_left hu₁).symm
  have hyu₁ : y ≠ u₁ := (mem_partM_ne_right hu₁).symm
  rw [Finset.card_insert_of_notMem (by simp [hxy, hxu₁]), Finset.card_pair hyu₁]

private lemma reachable_induce_compl_of_common_adj_not_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) {U : Finset V} {x' y' u₁ : V}
    (hUsub : ∀ w ∈ U, w = x' ∨ w = y' ∨ w = u₁) {a b : V}
    (haU : a ∈ (U : Set V)ᶜ) (hbU : b ∈ (U : Set V)ᶜ)
    (hx'a : G.Adj x' a) (hx'b : G.Adj x' b)
    (hy'a : ¬ G.Adj y' a) (hy'b : ¬ G.Adj y' b)
    (hay' : a ≠ y') (hby' : b ≠ y') :
    (G.induce (U : Set V)ᶜ).Reachable ⟨a, haU⟩ ⟨b, hbU⟩ := by
  classical
  by_contra hnot
  have hab : a ≠ b := by
    rintro rfl
    exact hnot Reachable.rfl
  have hnadj : ¬ G.Adj a b := fun h => hnot (Adj.reachable (by simpa using h))
  have hd_ab : G.edist a b = 2 :=
    edist_eq_two_iff_exists_common_neighbor.mpr ⟨hab, hnadj, x', hx'a.symm, hx'b⟩
  have hsub : G.neighborFinset a ∩ G.neighborFinset b ⊆ {x', u₁} := by
    intro w hw
    simp only [Finset.mem_inter, mem_neighborFinset] at hw
    have hwU : w ∈ U := by
      by_contra hwU'
      have e₁ : (G.induce (U : Set V)ᶜ).Adj ⟨a, haU⟩ ⟨w, hwU'⟩ := hw.1
      have e₂ : (G.induce (U : Set V)ᶜ).Adj ⟨w, hwU'⟩ ⟨b, hbU⟩ := hw.2.symm
      exact hnot (e₁.reachable.trans e₂.reachable)
    rcases hUsub w hwU with rfl | rfl | rfl
    · simp
    · exact (hy'a hw.1.symm).elim
    · simp
  obtain ⟨_, hcard_ab, _⟩ :=
    commonNeighbors_eq_of_subset_of_card_le_two hmu hd_ab hsub Finset.card_le_two
  rcases adj_or_adj_of_commonNeighbors_card_eq_two hmu hd_ab hcard_ab hay'.symm hby'.symm with
    hay | hby
  · exact hy'a hay.symm
  · exact hy'b hby.symm

private lemma false_of_walk_avoids_of_forall_not_adj {V : Type*} {G : SimpleGraph V}
    {U : Finset V} {x : V} (hxU : x ∈ U) {S : Set V} (hUS : ∀ w ∈ U, w = x ∨ w ∈ S)
    {C : (G.induce (U : Set V)ᶜ).ConnectedComponent}
    (hno : ∀ z : V, (hzU : z ∈ (U : Set V)ᶜ) → ⟨z, hzU⟩ ∈ C.supp → ¬ G.Adj x z)
    {z t : V} (q : G.Walk z t) (ht : t = x)
    (hzU : z ∈ (U : Set V)ᶜ) (hzC : ⟨z, hzU⟩ ∈ C.supp)
    (hq : ∀ w ∈ q.support, w ∉ S) : False := by
  induction q with
  | nil => exact hzU (ht ▸ hxU)
  | @cons z w _ hadj q' ih =>
    have hw_nS : w ∉ S := hq w (List.mem_cons_of_mem z q'.start_mem_support)
    by_cases hwx : w = x
    · exact hno z hzU hzC (hwx ▸ hadj).symm
    · have hwU : w ∈ (U : Set V)ᶜ := by
        intro hw_in
        rcases hUS w hw_in with rfl | hwS
        · exact hwx rfl
        · exact hw_nS hwS
      have hadj' : (G.induce (U : Set V)ᶜ).Adj ⟨z, hzU⟩ ⟨w, hwU⟩ := hadj
      exact ih ht hwU (C.mem_supp_of_adj_mem_supp hzC hadj')
        (fun v hv => hq v (List.mem_cons_of_mem z hv))

/-! ### Degree bound on `M` -/

/-- When the common neighborhood `M` of a distance-two pair `(x, y)` in a `3`-vertex-connected
graph of order at least `7` with `muTwo G ≥ |V|` equals `{u₁, u₂}`, at least one of `u₁` or
`u₂` has degree at least `4`. -/
theorem four_le_degree_or_of_card_partM_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 7 ≤ Fintype.card V)
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) (h3conn : G.IsVertexConnected 3)
    {x y u₁ u₂ : V} (hd : G.edist x y = 2) (hM : partM G x y = {u₁, u₂}) (hu₁₂ : u₁ ≠ u₂) :
    4 ≤ G.degree u₁ ∨ 4 ≤ G.degree u₂ := by
  by_contra! hlt
  have hdeg₁_ge : 3 ≤ G.degree u₁ := le_degree_of_isVertexConnected h3conn u₁
  have hdeg₂_ge : 3 ≤ G.degree u₂ := le_degree_of_isVertexConnected h3conn u₂
  have hdeg₁ : G.degree u₁ = 3 := by omega
  have hdeg₂ : G.degree u₂ = 3 := by omega
  have hu₁M := mem_partM_left_of_eq_pair hM
  have hu₂M := mem_partM_right_of_eq_pair hM
  obtain ⟨hxu₁, hyu₁⟩ := mem_partM.mp hu₁M
  obtain ⟨hxu₂, hyu₂⟩ := mem_partM.mp hu₂M
  obtain ⟨hxy, hnadj, _⟩ := edist_eq_two_iff_exists_common_neighbor.mp hd
  by_cases hadj₁₂ : G.Adj u₁ u₂
  · have hsub₁ : {x, y, u₂} ⊆ G.neighborFinset u₁ := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl | rfl
      · exact hxu₁.symm
      · exact hyu₁.symm
      · exact hadj₁₂
    have hcard₁ : ({x, y, u₂} : Finset V).card = 3 := card_triple_eq_three_of_mem_partM hxy hu₂M
    have hN₁ : G.neighborFinset u₁ = {x, y, u₂} :=
      (Finset.eq_of_subset_of_card_le hsub₁
        (by rw [hcard₁, card_neighborFinset_eq_degree, hdeg₁])).symm
    have hsub₂ : {x, y, u₁} ⊆ G.neighborFinset u₂ := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl | rfl
      · exact hxu₂.symm
      · exact hyu₂.symm
      · exact hadj₁₂.symm
    have hcard₂ : ({x, y, u₁} : Finset V).card = 3 := card_triple_eq_three_of_mem_partM hxy hu₁M
    have hN₂ : G.neighborFinset u₂ = {x, y, u₁} :=
      (Finset.eq_of_subset_of_card_le hsub₂
        (by rw [hcard₂, card_neighborFinset_eq_degree, hdeg₂])).symm
    obtain ⟨x₁, hx₁⟩ :=
      partX_nonempty_of_card_partM_eq_two h3conn (card_partM_eq_two_of_pair hM hu₁₂)
    obtain ⟨hxx₁, hnyx₁⟩ := mem_partX.mp hx₁
    have hx₁_ne_x : x₁ ≠ x := mem_partX_ne_left hx₁
    have hx₁_ne_y : x₁ ≠ y := mem_partX_ne_right hnadj hx₁
    have hx₁_ne_u₁ : x₁ ≠ u₁ := fun h => mem_partX_not_mem_partM hx₁ (h ▸ hu₁M)
    have hx₁_ne_u₂ : x₁ ≠ u₂ := fun h => mem_partX_not_mem_partM hx₁ (h ▸ hu₂M)
    have hnadj_x₁u₁ : ¬ G.Adj x₁ u₁ := by
      intro h
      have hx₁N₁ : x₁ ∈ G.neighborFinset u₁ := (G.mem_neighborFinset u₁ x₁).mpr h.symm
      rw [hN₁, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx₁N₁
      rcases hx₁N₁ with rfl | rfl | rfl
      · exact hx₁_ne_x rfl
      · exact hx₁_ne_y rfl
      · exact hx₁_ne_u₂ rfl
    have hnadj_x₁u₂ : ¬ G.Adj x₁ u₂ := by
      intro h
      have hx₁N₂ : x₁ ∈ G.neighborFinset u₂ := (G.mem_neighborFinset u₂ x₁).mpr h.symm
      rw [hN₂, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx₁N₂
      rcases hx₁N₂ with rfl | rfl | rfl
      · exact hx₁_ne_x rfl
      · exact hx₁_ne_y rfl
      · exact hx₁_ne_u₁ rfl
    have hd_x₁u₁ : G.edist x₁ u₁ = 2 :=
      edist_eq_two_iff_exists_common_neighbor.mpr ⟨hx₁_ne_u₁, hnadj_x₁u₁, x, hxx₁.symm, hxu₁⟩
    have hge2 := exists_commonNeighbors_card_ge_two hmu hd_x₁u₁
    have hinter_sub : G.neighborFinset x₁ ∩ G.neighborFinset u₁ ⊆ {x} := by
      intro w hw
      simp only [Finset.mem_inter, mem_neighborFinset] at hw
      have hwN₁ : w ∈ G.neighborFinset u₁ := (G.mem_neighborFinset u₁ w).mpr hw.2
      rw [hN₁, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwN₁
      rcases hwN₁ with rfl | rfl | rfl
      · exact Finset.mem_singleton_self w
      · exact (hnyx₁ hw.1.symm).elim
      · exact (hnadj_x₁u₂ hw.1).elim
    have hle1 : (G.neighborFinset x₁ ∩ G.neighborFinset u₁).card ≤ 1 :=
      (Finset.card_le_card hinter_sub).trans_eq (Finset.card_singleton x)
    omega
  · have hd₁₂ : G.edist u₁ u₂ = 2 :=
      edist_eq_two_iff_exists_common_neighbor.mpr ⟨hu₁₂, hadj₁₂, x, hxu₁.symm, hxu₂⟩
    have hsum : Fintype.card V ≤ G.degree u₁ + G.degree u₂ := le_muTwo_iff.mp hmu hd₁₂
    omega

/-! ### Non-cut criterion for `{x, y, u₁}` -/

/-- When `M = {u₁, u₂}` for a distance-two pair `(x, y)` with `G.degree x ≤ G.degree y` in a
`3`-vertex-connected graph of order at least `7` with `muTwo G ≥ |V|`, if `4 ≤ G.degree u₂` or
`¬ G.Adj u₁ u₂`, then `{x, y, u₁}` is not a vertex cut of `G`. -/
theorem preconnected_induce_compl_triple_of_card_partM_eq_two
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 7 ≤ Fintype.card V) (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G)
    (h3conn : G.IsVertexConnected 3) {x y u₁ u₂ : V}
    (hd : G.edist x y = 2) (hdeg : G.degree x ≤ G.degree y)
    (hM : partM G x y = {u₁, u₂}) (hu₁₂ : u₁ ≠ u₂)
    (hcase : 4 ≤ G.degree u₂ ∨ ¬ G.Adj u₁ u₂) :
    (G.induce (({x, y, u₁} : Finset V) : Set V)ᶜ).Preconnected := by
  by_contra hcut
  obtain ⟨hxy, hnadj, _⟩ := edist_eq_two_iff_exists_common_neighbor.mp hd
  have hu₁M := mem_partM_left_of_eq_pair hM
  have hu₂M := mem_partM_right_of_eq_pair hM
  have hu₁_ne_x : u₁ ≠ x := mem_partM_ne_left hu₁M
  have hu₁_ne_y : u₁ ≠ y := mem_partM_ne_right hu₁M
  have hu₂U : u₂ ∈ (({x, y, u₁} : Finset V) : Set V)ᶜ := by
    simp [mem_partM_ne_left hu₂M, mem_partM_ne_right hu₂M, hu₁₂.symm]
  let U : Finset V := {x, y, u₁}
  have hUsub : ∀ w ∈ U, w = x ∨ w = y ∨ w = u₁ := by
    intro w hw
    simpa [U] using hw
  have hUsub_swap : ∀ w ∈ U, w = y ∨ w = x ∨ w = u₁ := by
    intro w hw
    rcases hUsub w hw with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  have hU_card : U.card = 3 := card_triple_eq_three_of_mem_partM hxy hu₁M
  obtain ⟨C₁, C₂, hC₁₂, hC_cov⟩ :=
    exists_eq_or_eq_connectedComponent_of_card_three_cut hn hmu h3conn hU_card hcut
  have hX_reach : ∀ {a b : V} (ha : a ∈ partX G x y) (hb : b ∈ partX G x y),
      (G.induce (U : Set V)ᶜ).Reachable
        ⟨a, mem_triple_compl_of_mem_partX hnadj hu₁M ha⟩
        ⟨b, mem_triple_compl_of_mem_partX hnadj hu₁M hb⟩ := by
    intro a b ha hb
    obtain ⟨hxa, hnya⟩ := mem_partX.mp ha
    obtain ⟨hxb, hnyb⟩ := mem_partX.mp hb
    exact reachable_induce_compl_of_common_adj_not_adj hmu hUsub _ _ hxa hxb
      hnya hnyb (mem_partX_ne_right hnadj ha) (mem_partX_ne_right hnadj hb)
  have hY_reach : ∀ {a b : V} (ha : a ∈ partY G x y) (hb : b ∈ partY G x y),
      (G.induce (U : Set V)ᶜ).Reachable
        ⟨a, mem_triple_compl_of_mem_partY hnadj hu₁M ha⟩
        ⟨b, mem_triple_compl_of_mem_partY hnadj hu₁M hb⟩ := by
    intro a b ha hb
    obtain ⟨hya, hnxa⟩ := mem_partY.mp ha
    obtain ⟨hyb, hnxb⟩ := mem_partY.mp hb
    exact reachable_induce_compl_of_common_adj_not_adj hmu hUsub_swap _ _ hya hyb
      hnxa hnxb (mem_partY_ne_left hnadj ha) (mem_partY_ne_left hnadj hb)
  have hM_card : (partM G x y).card = 2 := card_partM_eq_two_of_pair hM hu₁₂
  obtain ⟨x₀, hx₀⟩ := partX_nonempty_of_card_partM_eq_two h3conn hM_card
  have hXY_card : (partX G x y).card ≤ (partY G x y).card := card_partX_le_card_partY hdeg
  have hX_pos : 0 < (partX G x y).card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < (partY G x y).card)
  let Cx : (G.induce (U : Set V)ᶜ).ConnectedComponent :=
    (G.induce (U : Set V)ᶜ).connectedComponentMk
      ⟨x₀, mem_triple_compl_of_mem_partX hnadj hu₁M hx₀⟩
  let Cy : (G.induce (U : Set V)ᶜ).ConnectedComponent :=
    (G.induce (U : Set V)ᶜ).connectedComponentMk
      ⟨y₀, mem_triple_compl_of_mem_partY hnadj hu₁M hy₀⟩
  have hX_in_Cx : ∀ {a : V} (ha : a ∈ partX G x y),
      ⟨a, mem_triple_compl_of_mem_partX hnadj hu₁M ha⟩ ∈ Cx.supp := by
    intro a ha
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact hX_reach ha hx₀
  have hY_in_Cy : ∀ {b : V} (hb : b ∈ partY G x y),
      ⟨b, mem_triple_compl_of_mem_partY hnadj hu₁M hb⟩ ∈ Cy.supp := by
    intro b hb
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact hY_reach hb hy₀
  have hCxy : Cx = Cy := by
    by_contra hne_xy
    have hu₂_cases : ⟨u₂, hu₂U⟩ ∈ Cx.supp ∨ ⟨u₂, hu₂U⟩ ∈ Cy.supp := by
      rcases hC_cov ((G.induce (U : Set V)ᶜ).connectedComponentMk ⟨u₂, hu₂U⟩) with
          hu₂C | hu₂C <;>
        rcases hC_cov Cx with hCx_eq | hCx_eq <;>
        rcases hC_cov Cy with hCy_eq | hCy_eq
      · exact (hne_xy (hCx_eq.trans hCy_eq.symm)).elim
      · exact Or.inl (by rw [ConnectedComponent.mem_supp_iff, hu₂C, ← hCx_eq])
      · exact Or.inr (by rw [ConnectedComponent.mem_supp_iff, hu₂C, ← hCy_eq])
      · exact (hne_xy (hCx_eq.trans hCy_eq.symm)).elim
      · exact (hne_xy (hCx_eq.trans hCy_eq.symm)).elim
      · exact Or.inr (by rw [ConnectedComponent.mem_supp_iff, hu₂C, ← hCy_eq])
      · exact Or.inl (by rw [ConnectedComponent.mem_supp_iff, hu₂C, ← hCx_eq])
      · exact (hne_xy (hCx_eq.trans hCy_eq.symm)).elim
    rcases hu₂_cases with hu₂_Cx | hu₂_Cy
    · have hs : (({u₁, y} : Finset V) : Set V).encard < ((3 : ℕ) : ℕ∞) := by
        rw [Set.encard_coe_eq_coe_finsetCard]
        exact Nat.cast_lt.mpr (Nat.lt_of_le_of_lt Finset.card_le_two (by decide))
      have hy₀U := mem_triple_compl_of_mem_partY hnadj hu₁M hy₀
      have hy₀_s : y₀ ∉ (({u₁, y} : Finset V) : Set V) := by
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hy₀U ⊢
        exact ⟨hy₀U.2.2, hy₀U.2.1⟩
      have hx_s : x ∉ (({u₁, y} : Finset V) : Set V) := by simp [hu₁_ne_x.symm, hxy]
      obtain ⟨p, hp⟩ :=
        isVertexReachable_iff_exists_walk.mp (h3conn.isVertexReachable y₀ x) hs hy₀_s hx_s
      have hxU : x ∈ U := Finset.mem_insert_self x {y, u₁}
      have hUS : ∀ w ∈ U, w = x ∨ w ∈ (({u₁, y} : Finset V) : Set V) := by
        intro w hw
        rcases hUsub w hw with rfl | rfl | rfl <;> simp
      have hno : ∀ z : V, (hzU : z ∈ (U : Set V)ᶜ) → ⟨z, hzU⟩ ∈ Cy.supp → ¬ G.Adj x z := by
        intro z hzU hz_supp hxz
        rcases mem_part_or_eq_of_not_mem_triple hmu hd hM hu₁₂ (by simpa [U] using hzU) with
            rfl | hzX | hzY
        · exact hne_xy (ConnectedComponent.eq_of_common_vertex hu₂_Cx hz_supp)
        · exact hne_xy (ConnectedComponent.eq_of_common_vertex (hX_in_Cx hzX) hz_supp)
        · exact (mem_partY.mp hzY).2 hxz
      exact false_of_walk_avoids_of_forall_not_adj hxU hUS hno p rfl hy₀U (hY_in_Cy hy₀) hp
    · have hs : (({u₁, x} : Finset V) : Set V).encard < ((3 : ℕ) : ℕ∞) := by
        rw [Set.encard_coe_eq_coe_finsetCard]
        exact Nat.cast_lt.mpr (Nat.lt_of_le_of_lt Finset.card_le_two (by decide))
      have hx₀U := mem_triple_compl_of_mem_partX hnadj hu₁M hx₀
      have hx₀_s : x₀ ∉ (({u₁, x} : Finset V) : Set V) := by
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hx₀U ⊢
        exact ⟨hx₀U.2.2, hx₀U.1⟩
      have hy_s : y ∉ (({u₁, x} : Finset V) : Set V) := by simp [hu₁_ne_y.symm, hxy.symm]
      obtain ⟨p, hp⟩ :=
        isVertexReachable_iff_exists_walk.mp (h3conn.isVertexReachable x₀ y) hs hx₀_s hy_s
      have hyU : y ∈ U := Finset.mem_insert_of_mem (Finset.mem_insert_self y {u₁})
      have hUS : ∀ w ∈ U, w = y ∨ w ∈ (({u₁, x} : Finset V) : Set V) := by
        intro w hw
        rcases hUsub w hw with rfl | rfl | rfl <;> simp
      have hno : ∀ z : V, (hzU : z ∈ (U : Set V)ᶜ) → ⟨z, hzU⟩ ∈ Cx.supp → ¬ G.Adj y z := by
        intro z hzU hz_supp hyz
        rcases mem_part_or_eq_of_not_mem_triple hmu hd hM hu₁₂ (by simpa [U] using hzU) with
            rfl | hzX | hzY
        · exact hne_xy (ConnectedComponent.eq_of_common_vertex hz_supp hu₂_Cy)
        · exact (mem_partX.mp hzX).2 hyz
        · exact hne_xy (ConnectedComponent.eq_of_common_vertex hz_supp (hY_in_Cy hzY))
      exact false_of_walk_avoids_of_forall_not_adj hyU hUS hno p rfl hx₀U (hX_in_Cx hx₀) hp
  have hCother : ∃ Cother : (G.induce (U : Set V)ᶜ).ConnectedComponent, Cother ≠ Cx := by
    rcases hC_cov Cx with hCx | hCx
    · exact ⟨C₂, hCx ▸ hC₁₂.symm⟩
    · exact ⟨C₁, hCx ▸ hC₁₂⟩
  obtain ⟨Cother, hCother_ne⟩ := hCother
  obtain ⟨v, hv⟩ := Cother.nonempty_supp
  have hv_eq : v.1 = u₂ := by
    rcases mem_part_or_eq_of_not_mem_triple hmu hd hM hu₁₂ (by simpa [U] using v.2) with
        hv₂ | hvX | hvY
    · exact hv₂
    · exact (hCother_ne (ConnectedComponent.eq_of_common_vertex hv (hX_in_Cx hvX))).elim
    · have hv_Cy : ⟨v.1, mem_triple_compl_of_mem_partY hnadj hu₁M hvY⟩ ∈ Cy.supp := hY_in_Cy hvY
      rw [← hCxy] at hv_Cy
      exact (hCother_ne (ConnectedComponent.eq_of_common_vertex hv hv_Cy)).elim
  have hu₂_supp : ⟨u₂, hu₂U⟩ ∈ Cother.supp := by
    have : (⟨u₂, hu₂U⟩ : ↥(U : Set V)ᶜ) = v := Subtype.ext hv_eq.symm
    exact this ▸ hv
  have hNu₂_sub : G.neighborFinset u₂ ⊆ {x, y, u₁} := by
    intro w hw
    rw [mem_neighborFinset] at hw
    by_contra hwU
    have hwU' : w ∈ (U : Set V)ᶜ := by simpa [U] using hwU
    have hadj' : (G.induce (U : Set V)ᶜ).Adj ⟨u₂, hu₂U⟩ ⟨w, hwU'⟩ := hw
    have hw_supp : ⟨w, hwU'⟩ ∈ Cother.supp := Cother.mem_supp_of_adj_mem_supp hu₂_supp hadj'
    rcases mem_part_or_eq_of_not_mem_triple hmu hd hM hu₁₂ hwU with rfl | hwX | hwY
    · exact G.loopless.irrefl w hw
    · exact (hCother_ne (ConnectedComponent.eq_of_common_vertex hw_supp (hX_in_Cx hwX))).elim
    · have hw_Cy : ⟨w, mem_triple_compl_of_mem_partY hnadj hu₁M hwY⟩ ∈ Cy.supp := hY_in_Cy hwY
      rw [← hCxy] at hw_Cy
      exact (hCother_ne (ConnectedComponent.eq_of_common_vertex hw_supp hw_Cy)).elim
  rcases hcase with hdeg₂ | hnadj₁₂
  · have hle3 : G.degree u₂ ≤ 3 := by
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hNu₂_sub).trans Finset.card_le_three
    omega
  · have hNu₂_sub2 : G.neighborFinset u₂ ⊆ {x, y} := by
      intro w hw
      have hw3 := hNu₂_sub hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw3 ⊢
      rcases hw3 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hnadj₁₂ ((G.mem_neighborFinset u₂ w).mp hw).symm).elim
    have hdeg₂_ge : 3 ≤ G.degree u₂ := le_degree_of_isVertexConnected h3conn u₂
    have hle2 : G.degree u₂ ≤ 2 := by
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hNu₂_sub2).trans Finset.card_le_two
    omega

/-! ### Subcases 1.1 and 1.2: `4 ≤ G.degree u₂` or `¬ G.Adj u₁ u₂` -/

/-- Constructs a `2`-CIST-partition when `M = {u₁, u₂}`, `4 ≤ G.degree u₁`, and either
`4 ≤ G.degree u₂` or `¬ G.Adj u₁ u₂`, by taking `V₁ = {x, y, u₁}` and `V₂ = V \ V₁`. -/
theorem hasCISTPartition_two_of_partM_pair_of_four_le_degree_or_not_adj
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 7 ≤ Fintype.card V) (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G)
    (h3conn : G.IsVertexConnected 3) {x y u₁ u₂ : V}
    (hd : G.edist x y = 2) (hdeg : G.degree x ≤ G.degree y)
    (hM : partM G x y = {u₁, u₂}) (hu₁₂ : u₁ ≠ u₂)
    (hdeg₁ : 4 ≤ G.degree u₁) (hcase : 4 ≤ G.degree u₂ ∨ ¬ G.Adj u₁ u₂) :
    HasCISTPartition G 2 := by
  obtain ⟨hxy, hnadj, _⟩ := edist_eq_two_iff_exists_common_neighbor.mp hd
  have hu₁M := mem_partM_left_of_eq_pair hM
  have hu₂M := mem_partM_right_of_eq_pair hM
  obtain ⟨hxu₁, hyu₁⟩ := mem_partM.mp hu₁M
  obtain ⟨hxu₂, hyu₂⟩ := mem_partM.mp hu₂M
  have hu₁_ne_x : u₁ ≠ x := mem_partM_ne_left hu₁M
  have hu₁_ne_y : u₁ ≠ y := mem_partM_ne_right hu₁M
  obtain ⟨x₀, hx₀⟩ := partX_nonempty_of_card_partM_eq_two h3conn (card_partM_eq_two_of_pair hM hu₁₂)
  let V₁ : Set V := (({x, y, u₁} : Finset V) : Set V)
  let V₂ : Set V := V₁ᶜ
  have hxV₁ : x ∈ V₁ := by simp [V₁]
  have hyV₁ : y ∈ V₁ := by simp [V₁]
  have hu₁V₁ : u₁ ∈ V₁ := by simp [V₁]
  have hu₂V₂ : u₂ ∈ V₂ := by
    simp [V₂, V₁, mem_partM_ne_left hu₂M, mem_partM_ne_right hu₂M, hu₁₂.symm]
  have hx₀V₂ : x₀ ∈ V₂ := mem_triple_compl_of_mem_partX hnadj hu₁M hx₀
  have hdisj : Disjoint V₁ V₂ := disjoint_compl_right
  have huniv : V₁ ∪ V₂ = Set.univ := Set.union_compl_self V₁
  have hconn₁ : (G.induce V₁).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨u₁, hu₁V₁⟩, fun ⟨z, hz⟩ => ?_⟩
    simp only [V₁, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact Adj.reachable (by simpa using hxu₁.symm)
    · exact Adj.reachable (by simpa using hyu₁.symm)
    · exact Reachable.rfl
  have hpre₂ : (G.induce V₂).Preconnected :=
    preconnected_induce_compl_triple_of_card_partM_eq_two hn hmu h3conn hd hdeg hM hu₁₂ hcase
  have : Nonempty ↥V₂ := ⟨⟨x₀, hx₀V₂⟩⟩
  have hconn₂ : (G.induce V₂).Connected := ⟨hpre₂⟩
  let B := bipartiteCutGraph G V₁ V₂
  let xB : ↥(V₁ ∪ V₂) := ⟨x, Set.mem_union_left V₂ hxV₁⟩
  let yB : ↥(V₁ ∪ V₂) := ⟨y, Set.mem_union_left V₂ hyV₁⟩
  let u₁B : ↥(V₁ ∪ V₂) := ⟨u₁, Set.mem_union_left V₂ hu₁V₁⟩
  let u₂B : ↥(V₁ ∪ V₂) := ⟨u₂, Set.mem_union_right V₁ hu₂V₂⟩
  have r_u₂ : B.Reachable xB u₂B :=
    (bipartiteCutGraph_adj xB u₂B).mpr ⟨hxu₂, .inl ⟨hxV₁, hu₂V₂⟩⟩ |>.reachable
  have r_y : B.Reachable xB yB :=
    r_u₂.trans ((bipartiteCutGraph_adj u₂B yB).mpr ⟨hyu₂.symm, .inr ⟨hu₂V₂, hyV₁⟩⟩ |>.reachable)
  have r_V₂ : ∀ {w : V} (hw : w ∈ V₂), B.Reachable xB ⟨w, Set.mem_union_right V₁ hw⟩ := by
    intro w hw
    rcases mem_part_or_eq_of_not_mem_triple hmu hd hM hu₁₂ (by simpa [V₂, V₁] using hw) with
        rfl | hwX | hwY
    · exact r_u₂
    · exact (bipartiteCutGraph_adj xB ⟨w, Set.mem_union_right V₁ hw⟩).mpr
        ⟨(mem_partX.mp hwX).1, .inl ⟨hxV₁, hw⟩⟩ |>.reachable
    · exact r_y.trans ((bipartiteCutGraph_adj yB ⟨w, Set.mem_union_right V₁ hw⟩).mpr
        ⟨(mem_partY.mp hwY).1, .inl ⟨hyV₁, hw⟩⟩ |>.reachable)
  let S : Finset V := G.neighborFinset u₁ \ {x, y}
  have hS_sub_V₂ : ∀ w ∈ S, w ∈ V₂ := by
    intro w hw
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    have hwu₁ : w ≠ u₁ := G.ne_of_adj hw.1 |>.symm
    simp [V₂, V₁, hw.2.1, hw.2.2, hwu₁]
  have hS_card : 2 ≤ S.card := by
    have hle : (G.neighborFinset u₁).card ≤ S.card + ({x, y} : Finset V).card := by
      have : G.neighborFinset u₁ ⊆ S ∪ {x, y} := by
        intro w hw
        by_cases hmem : w ∈ ({x, y} : Finset V)
        · exact Finset.mem_union_right _ hmem
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hmem⟩)
      exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    rw [card_neighborFinset_eq_degree, Finset.card_pair hxy] at hle
    omega
  have r_u₁ : B.Reachable xB u₁B := by
    obtain ⟨w, hwS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hwV₂ : w ∈ V₂ := hS_sub_V₂ w hwS
    have hwu₁ : G.Adj w u₁ := ((G.mem_neighborFinset u₁ w).mp (Finset.mem_sdiff.mp hwS).1).symm
    exact (r_V₂ hwV₂).trans
      ((bipartiteCutGraph_adj ⟨w, Set.mem_union_right V₁ hwV₂⟩ u₁B).mpr
        ⟨hwu₁, .inr ⟨hwV₂, hu₁V₁⟩⟩ |>.reachable)
  have hconnB : B.Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨xB, fun ⟨z, hz⟩ => ?_⟩
    rcases (Set.mem_union z V₁ V₂).mp hz with hz₁ | hz₂
    · simp only [V₁, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz₁
      rcases hz₁ with rfl | rfl | rfl
      · exact Reachable.rfl
      · exact r_y
      · exact r_u₁
    · exact r_V₂ hz₂
  have hS_split : S = (S ∩ partX G x y) ∪ (S ∩ partY G x y) ∪ (S ∩ {u₂}) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
    constructor
    · intro hw
      have hwV₂ := hS_sub_V₂ w hw
      rcases mem_part_or_eq_of_not_mem_triple hmu hd hM hu₁₂ (by simpa [V₂, V₁] using hwV₂) with
          rfl | hwX | hwY
      · exact Or.inr ⟨hw, rfl⟩
      · exact Or.inl (Or.inl ⟨hw, hwX⟩)
      · exact Or.inl (Or.inr ⟨hw, hwY⟩)
    · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
  have hS_bound :
      S.card ≤ (S ∩ partX G x y).card + (S ∩ partY G x y).card + (S ∩ {u₂}).card := by
    calc S.card
        = ((S ∩ partX G x y ∪ S ∩ partY G x y) ∪ S ∩ {u₂}).card := by rw [← hS_split]
      _ ≤ (S ∩ partX G x y ∪ S ∩ partY G x y).card + (S ∩ {u₂}).card :=
            Finset.card_union_le _ _
      _ ≤ (S ∩ partX G x y).card + (S ∩ partY G x y).card + (S ∩ {u₂}).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hcyc : ∃ (u : ↥(V₁ ∪ V₂)) (c : B.Walk u u), c.IsCycle := by
    by_cases hX2 : 2 ≤ (S ∩ partX G x y).card
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ partX G x y).card)
      obtain ⟨haS, haX⟩ := Finset.mem_inter.mp ha
      obtain ⟨hbS, hbX⟩ := Finset.mem_inter.mp hb
      have hau₁ : G.Adj a u₁ := ((G.mem_neighborFinset u₁ a).mp (Finset.mem_sdiff.mp haS).1).symm
      have hu₁b : G.Adj u₁ b := (G.mem_neighborFinset u₁ b).mp (Finset.mem_sdiff.mp hbS).1
      obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph hdisj
        hxV₁ hu₁V₁ hu₁_ne_x.symm (hS_sub_V₂ a haS) (hS_sub_V₂ b hbS) hab
        (mem_partX.mp haX).1 hau₁ hu₁b (mem_partX.mp hbX).1.symm
      exact ⟨xB, c, hc⟩
    · by_cases hY2 : 2 ≤ (S ∩ partY G x y).card
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ partY G x y).card)
        obtain ⟨haS, haY⟩ := Finset.mem_inter.mp ha
        obtain ⟨hbS, hbY⟩ := Finset.mem_inter.mp hb
        have hau₁ : G.Adj a u₁ := ((G.mem_neighborFinset u₁ a).mp (Finset.mem_sdiff.mp haS).1).symm
        have hu₁b : G.Adj u₁ b := (G.mem_neighborFinset u₁ b).mp (Finset.mem_sdiff.mp hbS).1
        obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph hdisj
          hyV₁ hu₁V₁ hu₁_ne_y.symm (hS_sub_V₂ a haS) (hS_sub_V₂ b hbS) hab
          (mem_partY.mp haY).1 hau₁ hu₁b (mem_partY.mp hbY).1.symm
        exact ⟨yB, c, hc⟩
      · by_cases hXn : (S ∩ partX G x y).Nonempty
        · obtain ⟨a, ha⟩ := hXn
          obtain ⟨haS, haX⟩ := Finset.mem_inter.mp ha
          have hau₁ : G.Adj a u₁ :=
            ((G.mem_neighborFinset u₁ a).mp (Finset.mem_sdiff.mp haS).1).symm
          have ha_ne_u₂ : a ≠ u₂ := fun h => mem_partX_not_mem_partM haX (h ▸ hu₂M)
          by_cases hYn : (S ∩ partY G x y).Nonempty
          · obtain ⟨b, hb⟩ := hYn
            obtain ⟨hbS, hbY⟩ := Finset.mem_inter.mp hb
            have hu₁b : G.Adj u₁ b := (G.mem_neighborFinset u₁ b).mp (Finset.mem_sdiff.mp hbS).1
            have hab : a ≠ b := fun h => mem_partX_not_mem_partY haX (h ▸ hbY)
            have hb_ne_u₂ : b ≠ u₂ := fun h => mem_partY_not_mem_partM hbY (h ▸ hu₂M)
            obtain ⟨c, hc⟩ := exists_sixCycle_bipartiteCutGraph hdisj
              hxV₁ hu₁V₁ hyV₁ hu₁_ne_x.symm hxy hu₁_ne_y
              (hS_sub_V₂ a haS) (hS_sub_V₂ b hbS) hu₂V₂ hab ha_ne_u₂ hb_ne_u₂
              (mem_partX.mp haX).1 hau₁ hu₁b (mem_partY.mp hbY).1.symm hyu₂ hxu₂.symm
            exact ⟨xB, c, hc⟩
          · have hY0 : (S ∩ partY G x y).card = 0 :=
              Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hYn)
            have hu₂_pos : 0 < (S ∩ {u₂}).card := by omega
            obtain ⟨w, hw⟩ := Finset.card_pos.mp hu₂_pos
            obtain ⟨hwS, hw_eq⟩ := Finset.mem_inter.mp hw
            rw [Finset.mem_singleton] at hw_eq
            subst w
            have hu₁u₂ : G.Adj u₁ u₂ := (G.mem_neighborFinset u₁ u₂).mp (Finset.mem_sdiff.mp hwS).1
            obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph hdisj
              hxV₁ hu₁V₁ hu₁_ne_x.symm (hS_sub_V₂ a haS) hu₂V₂ ha_ne_u₂
              (mem_partX.mp haX).1 hau₁ hu₁u₂ hxu₂.symm
            exact ⟨xB, c, hc⟩
        · have hX0 : (S ∩ partX G x y).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hXn)
          have hYpos : 0 < (S ∩ partY G x y).card := by
            have hle1 : (S ∩ {u₂}).card ≤ 1 :=
              (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_singleton u₂)
            omega
          have hu₂_pos : 0 < (S ∩ {u₂}).card := by omega
          obtain ⟨b, hb⟩ := Finset.card_pos.mp hYpos
          obtain ⟨hbS, hbY⟩ := Finset.mem_inter.mp hb
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hu₂_pos
          obtain ⟨hwS, hw_eq⟩ := Finset.mem_inter.mp hw
          rw [Finset.mem_singleton] at hw_eq
          subst w
          have hbu₁ : G.Adj b u₁ :=
            ((G.mem_neighborFinset u₁ b).mp (Finset.mem_sdiff.mp hbS).1).symm
          have hu₁u₂ : G.Adj u₁ u₂ := (G.mem_neighborFinset u₁ u₂).mp (Finset.mem_sdiff.mp hwS).1
          have hb_ne_u₂ : b ≠ u₂ := fun h => mem_partY_not_mem_partM hbY (h ▸ hu₂M)
          obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph hdisj
            hyV₁ hu₁V₁ hu₁_ne_y.symm (hS_sub_V₂ b hbS) hu₂V₂ hb_ne_u₂
            (mem_partY.mp hbY).1 hbu₁ hu₁u₂ hyu₂.symm
          exact ⟨yB, c, hc⟩
  exact hasCISTPartition_two_of_connected_of_exists_cycle hdisj huniv hconn₁ hconn₂ hconnB hcyc

/-! ### Subcase 1.3: `G.degree u₂ = 3` and `G.Adj u₁ u₂` -/

/-- Constructs a `2`-CIST-partition when `M = {u₁, u₂}`, `G.degree u₂ = 3`, and `G.Adj u₁ u₂`,
by taking `V₁ = {y, u₁}` and `V₂ = V \ V₁`. -/
theorem hasCISTPartition_two_of_partM_pair_of_degree_eq_three_of_adj
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G) (h3conn : G.IsVertexConnected 3)
    {x y u₁ u₂ : V} (hd : G.edist x y = 2) (hdeg : G.degree x ≤ G.degree y)
    (hM : partM G x y = {u₁, u₂}) (hu₁₂ : u₁ ≠ u₂)
    (hdeg₂ : G.degree u₂ = 3) (hadj₁₂ : G.Adj u₁ u₂) :
    HasCISTPartition G 2 := by
  obtain ⟨hxy, hnadj, _⟩ := edist_eq_two_iff_exists_common_neighbor.mp hd
  have hu₁M := mem_partM_left_of_eq_pair hM
  have hu₂M := mem_partM_right_of_eq_pair hM
  obtain ⟨hxu₁, hyu₁⟩ := mem_partM.mp hu₁M
  obtain ⟨hxu₂, hyu₂⟩ := mem_partM.mp hu₂M
  have hu₁_ne_x : u₁ ≠ x := mem_partM_ne_left hu₁M
  have hu₁_ne_y : u₁ ≠ y := mem_partM_ne_right hu₁M
  have hu₂_ne_y : u₂ ≠ y := mem_partM_ne_right hu₂M
  have hsub₂ : {x, y, u₁} ⊆ G.neighborFinset u₂ := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]
    rcases hw with rfl | rfl | rfl
    · exact hxu₂.symm
    · exact hyu₂.symm
    · exact hadj₁₂.symm
  have hcard₂ : ({x, y, u₁} : Finset V).card = 3 := card_triple_eq_three_of_mem_partM hxy hu₁M
  have hN₂ : G.neighborFinset u₂ = {x, y, u₁} :=
    (Finset.eq_of_subset_of_card_le hsub₂
      (by rw [hcard₂, card_neighborFinset_eq_degree, hdeg₂])).symm
  have hX_prop : ∀ {a : V}, a ∈ partX G x y →
      G.Adj a u₁ ∧ ∀ {w : V}, w ∈ partY G x y → G.Adj a w := by
    intro a ha
    obtain ⟨hxa, hnya⟩ := mem_partX.mp ha
    have ha_ne_x : a ≠ x := mem_partX_ne_left ha
    have ha_ne_y : a ≠ y := mem_partX_ne_right hnadj ha
    have ha_ne_u₁ : a ≠ u₁ := fun h => mem_partX_not_mem_partM ha (h ▸ hu₁M)
    have ha_ne_u₂ : a ≠ u₂ := fun h => mem_partX_not_mem_partM ha (h ▸ hu₂M)
    have hnadj_au₂ : ¬ G.Adj a u₂ := by
      intro h
      have haN₂ : a ∈ G.neighborFinset u₂ := (G.mem_neighborFinset u₂ a).mpr h.symm
      rw [hN₂, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at haN₂
      rcases haN₂ with rfl | rfl | rfl
      · exact ha_ne_x rfl
      · exact ha_ne_y rfl
      · exact ha_ne_u₁ rfl
    have hd_au₂ : G.edist a u₂ = 2 :=
      edist_eq_two_iff_exists_common_neighbor.mpr ⟨ha_ne_u₂, hnadj_au₂, x, hxa.symm, hxu₂⟩
    have hinter_sub : G.neighborFinset a ∩ G.neighborFinset u₂ ⊆ {x, u₁} := by
      intro w hw
      simp only [Finset.mem_inter, mem_neighborFinset] at hw
      have hwN₂ : w ∈ G.neighborFinset u₂ := (G.mem_neighborFinset u₂ w).mpr hw.2
      rw [hN₂, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwN₂
      rcases hwN₂ with rfl | rfl | rfl
      · exact Finset.mem_insert_self w _
      · exact (hnya hw.1.symm).elim
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
    obtain ⟨hinter_eq, hcard_eq, _⟩ :=
      commonNeighbors_eq_of_subset_of_card_le_two hmu hd_au₂ hinter_sub Finset.card_le_two
    have hu₁_adj : G.Adj a u₁ := by
      have : u₁ ∈ G.neighborFinset a ∩ G.neighborFinset u₂ := by
        rw [hinter_eq]
        simp
      exact (G.mem_neighborFinset a u₁).mp (Finset.mem_inter.mp this).1
    refine ⟨hu₁_adj, fun {w} hw => ?_⟩
    have hwa : w ≠ a := fun h => mem_partX_not_mem_partY ha (h ▸ hw)
    have hwu₂ : w ≠ u₂ := fun h => mem_partY_not_mem_partM hw (h ▸ hu₂M)
    rcases adj_or_adj_of_commonNeighbors_card_eq_two hmu hd_au₂ hcard_eq hwa hwu₂ with haw | hu₂w
    · exact haw
    · have hwN₂ : w ∈ G.neighborFinset u₂ := (G.mem_neighborFinset u₂ w).mpr hu₂w
      rw [hN₂, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwN₂
      rcases hwN₂ with rfl | rfl | rfl
      · exact (mem_partY_ne_left hnadj hw rfl).elim
      · exact (mem_partY_ne_right hw rfl).elim
      · exact (mem_partY_not_mem_partM hw hu₁M).elim
  have hY_adj_u₁ : ∀ {b : V}, b ∈ partY G x y → G.Adj b u₁ := by
    intro b hb
    obtain ⟨hyb, hnxb⟩ := mem_partY.mp hb
    have hb_ne_x : b ≠ x := mem_partY_ne_left hnadj hb
    have hb_ne_y : b ≠ y := mem_partY_ne_right hb
    have hb_ne_u₁ : b ≠ u₁ := fun h => mem_partY_not_mem_partM hb (h ▸ hu₁M)
    have hb_ne_u₂ : b ≠ u₂ := fun h => mem_partY_not_mem_partM hb (h ▸ hu₂M)
    have hnadj_bu₂ : ¬ G.Adj b u₂ := by
      intro h
      have hbN₂ : b ∈ G.neighborFinset u₂ := (G.mem_neighborFinset u₂ b).mpr h.symm
      rw [hN₂, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hbN₂
      rcases hbN₂ with rfl | rfl | rfl
      · exact hb_ne_x rfl
      · exact hb_ne_y rfl
      · exact hb_ne_u₁ rfl
    have hd_bu₂ : G.edist b u₂ = 2 :=
      edist_eq_two_iff_exists_common_neighbor.mpr ⟨hb_ne_u₂, hnadj_bu₂, y, hyb.symm, hyu₂⟩
    have hinter_sub : G.neighborFinset b ∩ G.neighborFinset u₂ ⊆ {y, u₁} := by
      intro w hw
      simp only [Finset.mem_inter, mem_neighborFinset] at hw
      have hwN₂ : w ∈ G.neighborFinset u₂ := (G.mem_neighborFinset u₂ w).mpr hw.2
      rw [hN₂, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwN₂
      rcases hwN₂ with rfl | rfl | rfl
      · exact (hnxb hw.1.symm).elim
      · exact Finset.mem_insert_self w _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
    obtain ⟨hinter_eq, _, _⟩ :=
      commonNeighbors_eq_of_subset_of_card_le_two hmu hd_bu₂ hinter_sub Finset.card_le_two
    have : u₁ ∈ G.neighborFinset b ∩ G.neighborFinset u₂ := by
      rw [hinter_eq]
      simp
    exact (G.mem_neighborFinset b u₁).mp (Finset.mem_inter.mp this).1
  have hM_card : (partM G x y).card = 2 := card_partM_eq_two_of_pair hM hu₁₂
  obtain ⟨x₀, hx₀⟩ := partX_nonempty_of_card_partM_eq_two h3conn hM_card
  have hXY_card : (partX G x y).card ≤ (partY G x y).card := card_partX_le_card_partY hdeg
  have hX_pos : 0 < (partX G x y).card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < (partY G x y).card)
  let V₁ : Set V := {y, u₁}
  let V₂ : Set V := V₁ᶜ
  have hyV₁ : y ∈ V₁ := Or.inl rfl
  have hu₁V₁ : u₁ ∈ V₁ := Or.inr rfl
  have hxV₂ : x ∈ V₂ := by
    simp only [V₂, V₁, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hxy, hu₁_ne_x.symm⟩
  have hu₂V₂ : u₂ ∈ V₂ := by
    simp only [V₂, V₁, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hu₂_ne_y, hu₁₂.symm⟩
  have hx₀V₂ : x₀ ∈ V₂ := by
    simp only [V₂, V₁, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨mem_partX_ne_right hnadj hx₀, fun h => mem_partX_not_mem_partM hx₀ (h ▸ hu₁M)⟩
  have hy₀V₂ : y₀ ∈ V₂ := by
    simp only [V₂, V₁, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨mem_partY_ne_right hy₀, fun h => mem_partY_not_mem_partM hy₀ (h ▸ hu₁M)⟩
  have hdisj : Disjoint V₁ V₂ := disjoint_compl_right
  have huniv : V₁ ∪ V₂ = Set.univ := Set.union_compl_self V₁
  have hconn₁ : (G.induce V₁).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨y, hyV₁⟩, fun ⟨z, hz⟩ => ?_⟩
    simp only [V₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Reachable.rfl
    · exact Adj.reachable (by simpa using hyu₁)
  have hconn₂ : (G.induce V₂).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨x, hxV₂⟩, fun ⟨z, hz⟩ => ?_⟩
    have hz_ne : z ≠ y ∧ z ≠ u₁ := by
      simpa [V₂, V₁, not_or] using hz
    rcases eq_or_mem_of_partM_eq_pair hmu hd hM hu₁₂ z with
        rfl | rfl | rfl | rfl | hzX | hzY
    · exact Reachable.rfl
    · exact (hz_ne.1 rfl).elim
    · exact (hz_ne.2 rfl).elim
    · exact Adj.reachable (by simpa using hxu₂)
    · exact Adj.reachable (by simpa using (mem_partX.mp hzX).1)
    · have ex₀ : (G.induce V₂).Adj ⟨x, hxV₂⟩ ⟨x₀, hx₀V₂⟩ := by
        simpa using (mem_partX.mp hx₀).1
      have ez : (G.induce V₂).Adj ⟨x₀, hx₀V₂⟩ ⟨z, hz⟩ := by
        simpa using (hX_prop hx₀).2 hzY
      exact ex₀.reachable.trans ez.reachable
  let B := bipartiteCutGraph G V₁ V₂
  let yB : ↥(V₁ ∪ V₂) := ⟨y, Set.mem_union_left V₂ hyV₁⟩
  let u₁B : ↥(V₁ ∪ V₂) := ⟨u₁, Set.mem_union_left V₂ hu₁V₁⟩
  let u₂B : ↥(V₁ ∪ V₂) := ⟨u₂, Set.mem_union_right V₁ hu₂V₂⟩
  have hu₁_adj_V₂ : ∀ {w : V} (hw : w ∈ V₂), G.Adj u₁ w := by
    intro w hw
    have hw_ne : w ≠ y ∧ w ≠ u₁ := by
      simpa [V₂, V₁, not_or] using hw
    rcases eq_or_mem_of_partM_eq_pair hmu hd hM hu₁₂ w with
        rfl | rfl | rfl | rfl | hwX | hwY
    · exact hxu₁.symm
    · exact (hw_ne.1 rfl).elim
    · exact (hw_ne.2 rfl).elim
    · exact hadj₁₂
    · exact (hX_prop hwX).1.symm
    · exact (hY_adj_u₁ hwY).symm
  have r_u₂ : B.Reachable u₁B u₂B :=
    (bipartiteCutGraph_adj u₁B u₂B).mpr ⟨hadj₁₂, .inl ⟨hu₁V₁, hu₂V₂⟩⟩ |>.reachable
  have r_y : B.Reachable u₁B yB :=
    r_u₂.trans ((bipartiteCutGraph_adj u₂B yB).mpr ⟨hyu₂.symm, .inr ⟨hu₂V₂, hyV₁⟩⟩ |>.reachable)
  have hconnB : B.Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨u₁B, fun ⟨z, hz⟩ => ?_⟩
    rcases (Set.mem_union z V₁ V₂).mp hz with hz₁ | hz₂
    · simp only [V₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hz₁
      rcases hz₁ with rfl | rfl
      · exact r_y
      · exact Reachable.rfl
    · exact (bipartiteCutGraph_adj u₁B ⟨z, Set.mem_union_right V₁ hz₂⟩).mpr
        ⟨hu₁_adj_V₂ hz₂, .inl ⟨hu₁V₁, hz₂⟩⟩ |>.reachable
  have hy₀_ne_u₂ : y₀ ≠ u₂ := fun h => mem_partY_not_mem_partM hy₀ (h ▸ hu₂M)
  obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph hdisj
    hyV₁ hu₁V₁ hu₁_ne_y.symm hy₀V₂ hu₂V₂ hy₀_ne_u₂
    (mem_partY.mp hy₀).1 (hY_adj_u₁ hy₀) hadj₁₂ hyu₂.symm
  exact hasCISTPartition_two_of_connected_of_exists_cycle hdisj huniv hconn₁ hconn₂ hconnB
    ⟨yB, c, hc⟩

/-! ### Main theorem for Case 1 (`|M| = 2`) -/

/-- Every `3`-vertex-connected graph of order at least `7` with `muTwo G ≥ |V|` admitting a
distance-two pair `(x, y)` with `G.degree x ≤ G.degree y` and `|partM G x y| = 2` has a
`2`-CIST-partition. -/
theorem hasCISTPartition_two_of_edist_eq_two_of_card_partM_eq_two
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 7 ≤ Fintype.card V) (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G)
    (h3conn : G.IsVertexConnected 3) {x y : V} (hd : G.edist x y = 2)
    (hdeg : G.degree x ≤ G.degree y) (hM : (partM G x y).card = 2) :
    HasCISTPartition G 2 := by
  obtain ⟨u₁, u₂, hu₁₂, hM_eq⟩ := Finset.card_eq_two.mp hM
  rcases four_le_degree_or_of_card_partM_eq_two hn hmu h3conn hd hM_eq hu₁₂ with
      hdeg₁ | hdeg₂
  · by_cases hcase : 4 ≤ G.degree u₂ ∨ ¬ G.Adj u₁ u₂
    · exact hasCISTPartition_two_of_partM_pair_of_four_le_degree_or_not_adj
        hn hmu h3conn hd hdeg hM_eq hu₁₂ hdeg₁ hcase
    · push Not at hcase
      have hdeg₂_ge : 3 ≤ G.degree u₂ := le_degree_of_isVertexConnected h3conn u₂
      have hdeg₂_eq : G.degree u₂ = 3 := by omega
      exact hasCISTPartition_two_of_partM_pair_of_degree_eq_three_of_adj
        hmu h3conn hd hdeg hM_eq hu₁₂ hdeg₂_eq hcase.2
  · have hM_swap : partM G x y = {u₂, u₁} := by rw [hM_eq, Finset.pair_comm]
    by_cases hcase : 4 ≤ G.degree u₁ ∨ ¬ G.Adj u₂ u₁
    · exact hasCISTPartition_two_of_partM_pair_of_four_le_degree_or_not_adj
        hn hmu h3conn hd hdeg hM_swap hu₁₂.symm hdeg₂ hcase
    · push Not at hcase
      have hdeg₁_ge : 3 ≤ G.degree u₁ := le_degree_of_isVertexConnected h3conn u₁
      have hdeg₁_eq : G.degree u₁ = 3 := by omega
      exact hasCISTPartition_two_of_partM_pair_of_degree_eq_three_of_adj
        hmu h3conn hd hdeg hM_swap hu₁₂.symm hdeg₁_eq hcase.2

/-- Every `3`-vertex-connected graph of order at least `7` with `muTwo G ≥ |V|` admitting an
extremal distance-two pair `(x, y)` with `|partM G x y| = 2` has a `2`-CIST-partition. -/
theorem hasCISTPartition_two_of_card_partM_eq_two
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 7 ≤ Fintype.card V) (hmu : (Fintype.card V : ℕ∞) ≤ muTwo G)
    (h3conn : G.IsVertexConnected 3) {x y : V} (hxy : IsExtremalDistTwoPair G x y)
    (hM : (partM G x y).card = 2) :
    HasCISTPartition G 2 :=
  hasCISTPartition_two_of_edist_eq_two_of_card_partM_eq_two hn hmu h3conn
    hxy.edist_eq_two hxy.degree_le hM

end Papers.arxiv_2502_11522
