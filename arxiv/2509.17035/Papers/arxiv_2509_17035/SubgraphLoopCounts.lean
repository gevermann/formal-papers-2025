/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnny Lim, "Closed Walks Of Low Dimension
   And Twisted Moments On Self-Loop Graphs", arXiv:2509.17035, https://arxiv.org/abs/2509.17035.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Papers.arxiv_2509_17035.SelfLoopGraphs

import PaperLib.Combinatorics.SpectralGraph.FourCycleTrace

/-!
# Local Loop Degrees, Triangle/Four-Cycle Subgraph Counts, and First Zagreb Index

Formalization of the elementary subgraph and loop-partition invariants introduced in Section 2.2
(lines 386–404) and used in Sections 2.2–2.3 of `arXiv:2509.17035` (`v9-FINAL_21Sept_.tex`, dated
`2025-09-21`, *Closed Walks Of Low Dimension And Twisted Moments On Self-Loop Graphs* by Johnny
Lim): loop cut-degree $n_1(v)$, same-side loop-degree $n_2(v)$, triangle counts partitioned by
loop multiplicity $n_{\triangle_r}(G_S)$, $4$-clique counts $n_{\boxtimes}(G)$, non-clique $4$-cycle
counts $n_{\square}(G)$, the $4$-cycle/$4$-clique partition identity, and the canonical first
Zagreb index bridge $M_1(G) = \sum_{v \in V} d_G(v)^2$.

## Main declarations

- **Local loop degrees**: `loopCrossDeg`, `loopCrossDeg_def`, `loopCrossDeg_of_mem`,
  `loopCrossDeg_of_notMem`, `loopCrossDeg_empty`, `loopCrossDeg_univ`, `loopCrossDeg_bot`,
  `loopCrossDeg_le_degree`, `loopSameDeg`, `loopSameDeg_def`, `loopSameDeg_of_mem`,
  `loopSameDeg_of_notMem`, `loopSameDeg_empty`, `loopSameDeg_univ`, `loopSameDeg_bot`,
  `loopSameDeg_le_degree`, `loopCrossDeg_add_loopSameDeg_eq_degree`,
  `sum_loopCrossDeg_mem_eq_notMem`, `sum_loopCrossDeg_mem_le_sum_degree`.
- **Loop-partitioned triangle counts**: `loopTriangleCount`, `loopTriangleCount_def`,
  `loopTriangleCount_bot`, `loopTriangleCount_eq_zero_of_three_lt`, `loopTriangleCount_empty_zero`,
  `loopTriangleCount_empty_of_ne_zero`, `loopTriangleCount_univ_three`,
  `loopTriangleCount_univ_of_ne_three`, `loopTriangleCount_eq_zero_of_cliqueFree_three`,
  `triangleCount_eq_sum_loopTriangleCount`, `triangleCount_eq_add_loopTriangleCount`,
  `sum_vertexCliqueCount_three_eq_three_mul_triangleCount`,
  `sum_vertexCliqueCount_three_eq_loopTriangleCount`.
- **Four-cliques, non-clique four-cycles, and Zagreb bridge**: `fourCliqueCount`,
  `fourCliqueCount_def`, `fourCliqueCount_bot`, `nonCliqueFourCycleCount`,
  `nonCliqueFourCycleCount_def`, `nonCliqueFourCycleCount_bot`,
  `cycleCount_four_eq_nonCliqueFourCycleCount_add_three_mul_fourCliqueCount`,
  `card_edgeFinset_le_sum_sq_degree`, `adjMatrix_cube_diag_eq`,
  `sum_sq_degree_eq_firstZagrebIndex`, `sum_sq_degree_eq_degreeTopologicalIndex_firstZagreb`.
- **Concrete `[Nontrivial]` sanity checks**: witnesses on `K₂` (`Fin 2`), `K₄` (`Fin 4`), and
  `C₄` (`cycleGraph 4`).

## Source correspondence

Corresponds to `v9-FINAL_21Sept_.tex` (`arXiv:2509.17035`):
- `\label{eq:n1a}`–`\label{eq:nK4}`, `\label{eq:n1n2}`, `\label{eq:n1sum}` (lines 386–441):
  `loopCrossDeg` (using the symmetric cut-degree `(v ∈ S) ≠ (w ∈ S)` so `\eqref{eq:n1a}` holds
  for `v ∈ S` and `\eqref{eq:n1sum}` holds directly for `v ∉ S`), `loopSameDeg`,
  `loopCrossDeg_add_loopSameDeg_eq_degree`, `sum_loopCrossDeg_mem_eq_notMem`,
  `sum_loopCrossDeg_mem_le_sum_degree`, `loopTriangleCount`,
  `sum_vertexCliqueCount_three_eq_loopTriangleCount`, `triangleCount_eq_sum_loopTriangleCount`,
  `fourCliqueCount`, `nonCliqueFourCycleCount`.
- `\label{closed4GS}`, `\label{eq:closed4GGut}` (lines 591–595, 823–828):
  `cycleCount_four_eq_nonCliqueFourCycleCount_add_three_mul_fourCliqueCount`,
  `sum_sq_degree_eq_firstZagrebIndex`, `sum_sq_degree_eq_degreeTopologicalIndex_firstZagreb`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2509_17035

open SimpleGraph

/-! ### 1. Local Loop Cut Degrees and Same-Side Degrees -/

section LoopDegrees

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cut-degree `n₁(v)` of a vertex `v` relative to `S`: the number of neighbors `w` of `v` in
`G` lying on the opposite side of `(S, V \ S)` from `v`. For `v ∈ S` this counts neighbors outside
`S`, and for `v ∉ S` it counts neighbors in `S`. -/
def loopCrossDeg (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] (v : V) : ℕ :=
  #{w ∈ G.neighborFinset v | (v ∈ S) ≠ (w ∈ S)}

/-- Definitional expansion of `loopCrossDeg`. -/
theorem loopCrossDeg_def (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] (v : V) :
    loopCrossDeg G S v = #{w ∈ G.neighborFinset v | (v ∈ S) ≠ (w ∈ S)} := by
  rfl

/-- For `v ∈ S`, `loopCrossDeg G S v` counts neighbors of `v` outside `S`. -/
theorem loopCrossDeg_of_mem {G : SimpleGraph V} {S : Finset V} [DecidableRel G.Adj] {v : V}
    (hv : v ∈ S) :
    loopCrossDeg G S v = #{w ∈ G.neighborFinset v | w ∉ S} := by
  simp [loopCrossDeg_def, hv]

/-- For `v ∉ S`, `loopCrossDeg G S v` counts neighbors of `v` inside `S`. -/
theorem loopCrossDeg_of_notMem {G : SimpleGraph V} {S : Finset V} [DecidableRel G.Adj] {v : V}
    (hv : v ∉ S) :
    loopCrossDeg G S v = #{w ∈ G.neighborFinset v | w ∈ S} := by
  simp [loopCrossDeg_def, hv]

/-- With no loops (`S = ∅`), `loopCrossDeg G ∅ v = 0`. -/
@[simp, grind =]
theorem loopCrossDeg_empty (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    loopCrossDeg G ∅ v = 0 := by
  simp [loopCrossDeg_def]

/-- With all vertices looped (`S = Finset.univ`), `loopCrossDeg G Finset.univ v = 0`. -/
@[simp, grind =]
theorem loopCrossDeg_univ (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    loopCrossDeg G Finset.univ v = 0 := by
  simp [loopCrossDeg_def]

/-- In the edgeless graph `⊥`, `loopCrossDeg` vanishes identically. -/
@[simp, grind =]
theorem loopCrossDeg_bot (S : Finset V) (v : V) :
    loopCrossDeg (⊥ : SimpleGraph V) S v = 0 := by
  simp [loopCrossDeg_def]

/-- Every vertex's cut-degree `loopCrossDeg G S v` is at most `G.degree v`. -/
theorem loopCrossDeg_le_degree (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] (v : V) :
    loopCrossDeg G S v ≤ G.degree v := by
  rw [loopCrossDeg_def, ← G.card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

/-- The same-side loop-degree `n₂(v)`: for `v ∈ S`, the number of neighbors `w` of `v` in `G`
also lying in `S`, and `0` for `v ∉ S`. -/
def loopSameDeg (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] (v : V) : ℕ :=
  if v ∈ S then #{w ∈ G.neighborFinset v | w ∈ S} else 0

/-- Definitional expansion of `loopSameDeg`. -/
theorem loopSameDeg_def (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] (v : V) :
    loopSameDeg G S v = if v ∈ S then #{w ∈ G.neighborFinset v | w ∈ S} else 0 := by
  rfl

/-- For `v ∈ S`, `loopSameDeg G S v` counts neighbors of `v` inside `S`. -/
theorem loopSameDeg_of_mem {G : SimpleGraph V} {S : Finset V} [DecidableRel G.Adj] {v : V}
    (hv : v ∈ S) :
    loopSameDeg G S v = #{w ∈ G.neighborFinset v | w ∈ S} := by
  simp [loopSameDeg_def, hv]

/-- For `v ∉ S`, `loopSameDeg G S v = 0`. -/
@[simp, grind =]
theorem loopSameDeg_of_notMem {G : SimpleGraph V} {S : Finset V} [DecidableRel G.Adj] {v : V}
    (hv : v ∉ S) :
    loopSameDeg G S v = 0 := by
  simp [loopSameDeg_def, hv]

/-- With no loops (`S = ∅`), `loopSameDeg G ∅ v = 0`. -/
@[grind =]
theorem loopSameDeg_empty (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    loopSameDeg G ∅ v = 0 :=
  loopSameDeg_of_notMem (Finset.notMem_empty v)

/-- With all vertices looped (`S = Finset.univ`), `loopSameDeg G Finset.univ v = G.degree v`. -/
@[simp, grind =]
theorem loopSameDeg_univ (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    loopSameDeg G Finset.univ v = G.degree v := by
  simp [loopSameDeg_def]

/-- In the edgeless graph `⊥`, `loopSameDeg` vanishes identically. -/
@[simp, grind =]
theorem loopSameDeg_bot (S : Finset V) (v : V) :
    loopSameDeg (⊥ : SimpleGraph V) S v = 0 := by
  simp [loopSameDeg_def]

/-- Every vertex's `loopSameDeg G S v` is at most `G.degree v`. -/
theorem loopSameDeg_le_degree (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] (v : V) :
    loopSameDeg G S v ≤ G.degree v := by
  by_cases hv : v ∈ S
  · rw [loopSameDeg_of_mem hv, ← G.card_neighborFinset_eq_degree]
    exact Finset.card_filter_le _ _
  · simp [hv]

/-- For every looped vertex `v ∈ S`, `loopCrossDeg G S v + loopSameDeg G S v = G.degree v`. -/
theorem loopCrossDeg_add_loopSameDeg_eq_degree {G : SimpleGraph V} {S : Finset V}
    [DecidableRel G.Adj] {v : V} (hv : v ∈ S) :
    loopCrossDeg G S v + loopSameDeg G S v = G.degree v := by
  rw [loopCrossDeg_of_mem hv, loopSameDeg_of_mem hv, add_comm,
    Finset.card_filter_add_card_filter_not, G.card_neighborFinset_eq_degree]

/-- Cut-edge double counting:
`∑ v ∈ S, loopCrossDeg G S v = ∑ v ∈ Finset.univ \ S, loopCrossDeg G S v`. -/
theorem sum_loopCrossDeg_mem_eq_notMem (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    ∑ v ∈ S, loopCrossDeg G S v = ∑ v ∈ Finset.univ \ S, loopCrossDeg G S v := by
  have h1 : ∑ v ∈ S, loopCrossDeg G S v =
      ∑ v ∈ S, ∑ w ∈ Finset.univ \ S, if G.Adj v w then 1 else 0 := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [loopCrossDeg_of_mem hv, Finset.card_filter, G.neighborFinset_eq_filter]
    have hs : Finset.univ \ S = Finset.univ.filter (· ∉ S) := by
      ext w; simp [Finset.mem_sdiff]
    rw [hs, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : w ∉ S <;> by_cases hvw : G.Adj v w <;> simp [hw, hvw]
  have h2 : ∑ v ∈ Finset.univ \ S, loopCrossDeg G S v =
      ∑ v ∈ Finset.univ \ S, ∑ w ∈ S, if G.Adj v w then 1 else 0 := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [loopCrossDeg_of_notMem (Finset.mem_sdiff.mp hv).2, Finset.card_filter,
      G.neighborFinset_eq_filter]
    have hs : S = Finset.univ.filter (· ∈ S) := by ext w; simp
    conv_rhs => rw [hs, Finset.sum_filter]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : w ∈ S <;> by_cases hvw : G.Adj v w <;> simp [hw, hvw]
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [G.adj_comm v w]

/-- Summing `loopCrossDeg G S v` over `v ∈ S` is bounded above by `∑ v ∈ S, G.degree v`. -/
theorem sum_loopCrossDeg_mem_le_sum_degree (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] :
    ∑ v ∈ S, loopCrossDeg G S v ≤ ∑ v ∈ S, G.degree v :=
  Finset.sum_le_sum fun v _ ↦ loopCrossDeg_le_degree G S v

end LoopDegrees

/-! ### 2. Loop-Partitioned Triangle Counts -/

section LoopTriangles

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number `n_{\triangle_r}(G_S)` of triangles (`3`-cliques) in `G` having exactly `r`
vertices in `S`. -/
def loopTriangleCount (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] (r : ℕ) : ℕ :=
  #((G.cliqueFinset 3).filter fun t ↦ (t ∩ S).card = r)

/-- Definitional expansion of `loopTriangleCount`. -/
theorem loopTriangleCount_def (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] (r : ℕ) :
    loopTriangleCount G S r = #((G.cliqueFinset 3).filter fun t ↦ (t ∩ S).card = r) := by
  rfl

/-- In the edgeless graph `⊥`, `loopTriangleCount` vanishes identically. -/
@[simp, grind =]
theorem loopTriangleCount_bot (S : Finset V) (r : ℕ) :
    loopTriangleCount (⊥ : SimpleGraph V) S r = 0 := by
  simp [loopTriangleCount_def]

/-- Every triangle has at most `3` looped vertices, so `loopTriangleCount G S r = 0` for
`3 < r`. -/
theorem loopTriangleCount_eq_zero_of_three_lt (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 3 < r) :
    loopTriangleCount G S r = 0 := by
  rw [loopTriangleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht
  have hle : (t ∩ S).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq (mem_cliqueFinset_iff.mp ht).card_eq
  omega

/-- With no loops (`S = ∅`), `loopTriangleCount G ∅ 0 = G.triangleCount`. -/
@[simp]
theorem loopTriangleCount_empty_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    loopTriangleCount G ∅ 0 = G.triangleCount := by
  simp [loopTriangleCount_def, triangleCount_def]

/-- With no loops (`S = ∅`), `loopTriangleCount G ∅ r = 0` for `r ≠ 0`. -/
theorem loopTriangleCount_empty_of_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hr : r ≠ 0) :
    loopTriangleCount G ∅ r = 0 := by
  simp [loopTriangleCount_def, hr.symm]

/-- With all vertices looped (`S = Finset.univ`), `loopTriangleCount G Finset.univ 3 =
G.triangleCount`. -/
@[simp]
theorem loopTriangleCount_univ_three (G : SimpleGraph V) [DecidableRel G.Adj] :
    loopTriangleCount G Finset.univ 3 = G.triangleCount := by
  rw [loopTriangleCount_def, triangleCount_def]
  congr 1
  ext t
  simp only [Finset.mem_filter, mem_cliqueFinset_iff, Finset.inter_univ, and_iff_left_iff_imp]
  exact fun ht ↦ ht.card_eq

/-- With all vertices looped (`S = Finset.univ`), `loopTriangleCount G Finset.univ r = 0` for
`r ≠ 3`. -/
theorem loopTriangleCount_univ_of_ne_three (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hr : r ≠ 3) :
    loopTriangleCount G Finset.univ r = 0 := by
  rw [loopTriangleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht
  rw [Finset.inter_univ, (mem_cliqueFinset_iff.mp ht).card_eq]
  exact hr.symm

/-- Every triangle-free graph has `loopTriangleCount G S r = 0` for all `S` and `r`. -/
theorem loopTriangleCount_eq_zero_of_cliqueFree_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (S : Finset V) (r : ℕ) :
    loopTriangleCount G S r = 0 := by
  rw [loopTriangleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun t ht ↦ False.elim (hcf t (mem_cliqueFinset_iff.mp ht))

/-- Partitioning `G.triangleCount` by the number of looped vertices `r ∈ {0, 1, 2, 3}` gives
`G.triangleCount = ∑ r ∈ Finset.range 4, loopTriangleCount G S r`. -/
theorem triangleCount_eq_sum_loopTriangleCount (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] :
    G.triangleCount = ∑ r ∈ Finset.range 4, loopTriangleCount G S r := by
  rw [triangleCount_def]
  have hfib := Finset.card_eq_sum_card_fiberwise (s := G.cliqueFinset 3) (t := Finset.range 4)
    (f := fun t ↦ (t ∩ S).card) fun t ht ↦ by
      rw [Finset.mem_coe, Finset.mem_range]
      have hle : (t ∩ S).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq
          (mem_cliqueFinset_iff.mp ht).card_eq
      exact Nat.lt_succ_of_le hle
  refine hfib.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
  simp only [loopTriangleCount_def]

/-- Expanded form of `triangleCount_eq_sum_loopTriangleCount`. -/
theorem triangleCount_eq_add_loopTriangleCount (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] :
    G.triangleCount =
      loopTriangleCount G S 0 + loopTriangleCount G S 1 +
        loopTriangleCount G S 2 + loopTriangleCount G S 3 := by
  rw [triangleCount_eq_sum_loopTriangleCount, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]

/-- Summing vertex triangle counts over all vertices yields `3 * G.triangleCount`. -/
theorem sum_vertexCliqueCount_three_eq_three_mul_triangleCount (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, G.vertexCliqueCount 3 v = 3 * G.triangleCount := by
  have hswap : ∑ v : V, G.vertexCliqueCount 3 v = ∑ t ∈ G.cliqueFinset 3, t.card := by
    simp only [vertexCliqueCount_def, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hconst : ∑ t ∈ G.cliqueFinset 3, t.card = ∑ _t ∈ G.cliqueFinset 3, 3 :=
    Finset.sum_congr rfl fun t ht ↦ (mem_cliqueFinset_iff.mp ht).card_eq
  rw [hswap, hconst, Finset.sum_const, smul_eq_mul, mul_comm, triangleCount_def]

/-- Double-counting triangles incident to `S`:
`∑ v ∈ S, G.vertexCliqueCount 3 v = loopTriangleCount G S 1 + 2 * loopTriangleCount G S 2 +
3 * loopTriangleCount G S 3`. -/
theorem sum_vertexCliqueCount_three_eq_loopTriangleCount (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] :
    ∑ v ∈ S, G.vertexCliqueCount 3 v =
      loopTriangleCount G S 1 + 2 * loopTriangleCount G S 2 + 3 * loopTriangleCount G S 3 := by
  have hswap : ∑ v ∈ S, G.vertexCliqueCount 3 v = ∑ t ∈ G.cliqueFinset 3, (t ∩ S).card := by
    simp only [vertexCliqueCount_def, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
  have hfib : ∑ t ∈ G.cliqueFinset 3, (t ∩ S).card =
      ∑ r ∈ Finset.range 4, r * loopTriangleCount G S r := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : Finset V ↦ (t ∩ S).card)
      (t := Finset.range 4) fun t ht ↦ by
        rw [Finset.mem_range]
        have hle : (t ∩ S).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_left).trans_eq
            (mem_cliqueFinset_iff.mp ht).card_eq
        omega]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hconst :
        ∑ t ∈ (G.cliqueFinset 3).filter (fun t ↦ (t ∩ S).card = r), (t ∩ S).card =
          ∑ _t ∈ (G.cliqueFinset 3).filter (fun t ↦ (t ∩ S).card = r), r :=
      Finset.sum_congr rfl fun t ht ↦ (Finset.mem_filter.mp ht).2
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, loopTriangleCount_def]
  rw [hswap, hfib, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  ring

end LoopTriangles

/-! ### 3. Four-Cliques, Non-Clique Four-Cycles, and Zagreb Index Bridge -/

section FourCliquesAndFourCycles

variable {V : Type*}

/-- The number `n_\boxtimes(G)` of `4`-cliques (`K_4` subgraphs) in a finite simple graph `G`. -/
def fourCliqueCount [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  #(G.cliqueFinset 4)

/-- Definitional expansion of `fourCliqueCount`. -/
theorem fourCliqueCount_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    fourCliqueCount G = #(G.cliqueFinset 4) := by
  rfl

/-- In the edgeless graph `⊥`, `fourCliqueCount` is `0`. -/
@[simp, grind =]
theorem fourCliqueCount_bot [Fintype V] [DecidableEq V] :
    fourCliqueCount (⊥ : SimpleGraph V) = 0 := by
  simp [fourCliqueCount_def, cliqueFree_bot (n := 4) (by decide)]

/-- The number `n_\square(G)` of unoriented `4`-cycles in `G` whose `4` vertices do not span a
`K_4` in `G`. -/
noncomputable def nonCliqueFourCycleCount [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  #((G.cyclesOfLength 4).filter fun γ ↦ ¬ G.IsNClique 4 (γ.edges.biUnion Sym2.toFinset))

/-- Definitional expansion of `nonCliqueFourCycleCount`. -/
theorem nonCliqueFourCycleCount_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    nonCliqueFourCycleCount G =
      #((G.cyclesOfLength 4).filter fun γ ↦ ¬ G.IsNClique 4 (γ.edges.biUnion Sym2.toFinset)) := by
  rfl

/-- In the edgeless graph `⊥`, `nonCliqueFourCycleCount` is `0`. -/
@[simp, grind =]
theorem nonCliqueFourCycleCount_bot [Fintype V] [DecidableEq V] :
    nonCliqueFourCycleCount (⊥ : SimpleGraph V) = 0 := by
  rw [nonCliqueFourCycleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro γ _
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rcases c with _ | ⟨hadj, _⟩
  · exact absurd rfl hc.ne_nil
  · exact absurd hadj (by simp)

private lemma isSimpleCycleEdgeSet_map_emb {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) {s : Finset (Sym2 W)} (hs : H.IsSimpleCycleEdgeSet s) :
    G.IsSimpleCycleEdgeSet (s.map ⟨Sym2.map f, Sym2.map.injective f.injective⟩) := by
  obtain ⟨u, c, hc, hmem⟩ := hs
  refine ⟨f u, c.map f.toHom, hc.map f.injective, fun x ↦ ?_⟩
  rw [Finset.mem_map, Function.Embedding.coeFn_mk, Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, (hmem y).mp hy, hyx⟩,
    fun ⟨y, hy, hyx⟩ ↦ ⟨y, (hmem y).mpr hy, hyx⟩⟩

private noncomputable def mapCycleEmb {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) (γ : SimpleCycle H) : SimpleCycle G :=
  ⟨γ.edges.map ⟨Sym2.map f, Sym2.map.injective f.injective⟩,
    isSimpleCycleEdgeSet_map_emb f γ.isSimpleCycleEdgeSet⟩

private lemma sym2_toFinset_map_emb {W : Type*} [DecidableEq V] [DecidableEq W]
    (f : W ↪ V) (e : Sym2 W) :
    (Sym2.map f e).toFinset = e.toFinset.map f := by
  induction e using Sym2.ind with | _ a b =>
  ext x
  simp only [Sym2.map_mk, Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_map]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨b, Or.inr rfl, rfl⟩
  · rintro ⟨w, hw, hwx⟩
    rcases hw with rfl | rfl <;> simp [hwx]

private lemma biUnion_toFinset_mapCycleEmb {W : Type*} [DecidableEq V] [DecidableEq W]
    {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) (γ : SimpleCycle H) :
    (mapCycleEmb f γ).edges.biUnion Sym2.toFinset =
      (γ.edges.biUnion Sym2.toFinset).map f.toEmbedding := by
  ext x
  simp only [mapCycleEmb, SimpleCycle.edges_mk, Finset.mem_biUnion, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨e, ⟨e₀, he₀, rfl⟩, hx⟩
    change x ∈ (Sym2.map f.toEmbedding e₀).toFinset at hx
    rw [sym2_toFinset_map_emb f.toEmbedding e₀, Finset.mem_map] at hx
    rcases hx with ⟨w, hw, hwx⟩
    exact ⟨w, ⟨e₀, he₀, hw⟩, hwx⟩
  · rintro ⟨w, ⟨e₀, he₀, hw⟩, hwx⟩
    refine ⟨Sym2.map f e₀, ⟨e₀, he₀, rfl⟩, ?_⟩
    change x ∈ (Sym2.map f.toEmbedding e₀).toFinset
    rw [sym2_toFinset_map_emb f.toEmbedding e₀, Finset.mem_map]
    exact ⟨w, hw, hwx⟩

private lemma biUnion_toFinset_four_cycle [DecidableEq V] {H : SimpleGraph V} {a b c d : V}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) (hda : H.Adj d a)
    (hw : (Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda .nil)))).IsCycle) :
    (SimpleCycle.ofWalk (Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda .nil))))
        hw).edges.biUnion Sym2.toFinset = {a, b, c, d} := by
  ext x
  simp only [Finset.mem_biUnion, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons,
    Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Sym2.mem_toFinset,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨e, rfl | rfl | rfl | rfl, hx⟩ <;> simp only [Sym2.mem_iff] at hx <;> tauto
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨s(x, b), Or.inl rfl, Sym2.mem_mk_left x b⟩
    · exact ⟨s(x, c), Or.inr (Or.inl rfl), Sym2.mem_mk_left x c⟩
    · exact ⟨s(x, d), Or.inr (Or.inr (Or.inl rfl)), Sym2.mem_mk_left x d⟩
    · exact ⟨s(x, a), Or.inr (Or.inr (Or.inr rfl)), Sym2.mem_mk_left x a⟩

private lemma card_biUnion_toFinset_of_mem_cyclesOfLength_four {W : Type*} [Fintype W]
    [DecidableEq W] {H : SimpleGraph W} {γ : SimpleCycle H} (hγ : γ ∈ H.cyclesOfLength 4) :
    #(γ.edges.biUnion Sym2.toFinset) = 4 := by
  rw [mem_cyclesOfLength] at hγ
  obtain ⟨a, w, hw, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk] at hγ
  rcases w with _ | ⟨hab, w₁⟩; · simp at hγ
  rcases w₁ with _ | ⟨hbc, w₂⟩; · simp at hγ
  rcases w₂ with _ | ⟨hcd, w₃⟩; · simp at hγ
  rcases w₃ with _ | ⟨hda, w₄⟩; · simp at hγ
  rcases w₄ with _ | ⟨_, _⟩
  · rename_i b c d
    have hnd := hw.support_nodup
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rw [biUnion_toFinset_four_cycle hab hbc hcd hda hw]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hnd.2.1.1]
    · simp [hnd.1.1, hnd.1.2.1]
    · simp [Ne.symm hnd.1.2.2, Ne.symm hnd.2.1.2, Ne.symm hnd.2.2.1]
  · simp at hγ

private lemma card_filter_biUnion_eq_of_mem_cliqueFinset_four [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : Finset V} (ht : t ∈ G.cliqueFinset 4) :
    #((G.cyclesOfLength 4).filter fun γ ↦ γ.edges.biUnion Sym2.toFinset = t) = 3 := by
  have ht4 := mem_cliqueFinset_iff.mp ht
  have hcard : Fintype.card t = 4 := by simpa using ht4.card_eq
  let φ : Fin 4 ≃ t := (Fintype.equivOfCardEq hcard).symm
  let ι : (⊤ : SimpleGraph (Fin 4)) ↪g G :=
    { toFun := fun i ↦ (φ i).1
      inj' := fun i j h ↦ φ.injective (Subtype.ext h)
      map_rel_iff' := fun {i j} ↦ by
        simp only [top_adj, ne_eq]
        constructor
        · intro hij h
          exact hij.ne (congrArg (fun k : Fin 4 ↦ (φ k).1) h)
        · intro hij
          exact ht4.isClique (φ i).2 (φ j).2 (fun h ↦ hij (φ.injective (Subtype.ext h))) }
  have himg : (Finset.univ : Finset (Fin 4)).map ι.toEmbedding = t := by
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φ i).2,
      fun hv ↦ ⟨φ.symm ⟨v, hv⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨v, hv⟩)⟩⟩
  rw [← cycleCount_four_top_fin_four, cycleCount_def]
  symm
  refine Finset.card_bij (fun γ₀ _ ↦ mapCycleEmb ι γ₀) ?_ ?_ ?_
  · intro γ₀ hγ₀
    have hlen₀ := (mem_cyclesOfLength _ 4 γ₀).mp hγ₀
    rw [Finset.mem_filter, mem_cyclesOfLength]
    refine ⟨?_, ?_⟩
    · dsimp [mapCycleEmb]
      rw [Finset.card_map, ← SimpleCycle.length_def, hlen₀]
    · have huniv : γ₀.edges.biUnion Sym2.toFinset = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [card_biUnion_toFinset_of_mem_cyclesOfLength_four hγ₀, Fintype.card_fin]
      rw [biUnion_toFinset_mapCycleEmb, huniv, himg]
  · intro γ₁ _ γ₂ _ heq
    apply SimpleCycle.ext
    have he := congrArg SimpleCycle.edges heq
    exact Finset.map_injective ⟨Sym2.map ι, Sym2.map.injective ι.injective⟩ he
  · intro γ hγ
    rw [Finset.mem_filter, mem_cyclesOfLength] at hγ
    obtain ⟨hγ_len, hγ_t⟩ := hγ
    obtain ⟨a, w, hw, rfl⟩ := γ.exists_ofWalk_eq
    rw [SimpleCycle.length_ofWalk] at hγ_len
    rcases w with _ | ⟨hab, w₁⟩; · simp at hγ_len
    rcases w₁ with _ | ⟨hbc, w₂⟩; · simp at hγ_len
    rcases w₂ with _ | ⟨hcd, w₃⟩; · simp at hγ_len
    rcases w₃ with _ | ⟨hda, w₄⟩; · simp at hγ_len
    rcases w₄ with _ | ⟨_, _⟩
    · rename_i b c d
      have hnd := hw.support_nodup
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      have hab_ne : a ≠ b := hab.ne
      have hbc_ne : b ≠ c := hbc.ne
      have hcd_ne : c ≠ d := hcd.ne
      have hda_ne : d ≠ a := hda.ne
      have hac_ne : a ≠ c := Ne.symm hnd.2.1.2
      have hbd_ne : b ≠ d := hnd.1.2.1
      have hsub : {a, b, c, d} = t := by
        rw [← biUnion_toFinset_four_cycle hab hbc hcd hda hw]
        exact hγ_t
      have ha_t : a ∈ t := hsub ▸ by simp
      have hb_t : b ∈ t := hsub ▸ by simp
      have hc_t : c ∈ t := hsub ▸ by simp
      have hd_t : d ∈ t := hsub ▸ by simp
      let i₀ := φ.symm ⟨a, ha_t⟩
      let i₁ := φ.symm ⟨b, hb_t⟩
      let i₂ := φ.symm ⟨c, hc_t⟩
      let i₃ := φ.symm ⟨d, hd_t⟩
      have hi₀₁ : (⊤ : SimpleGraph (Fin 4)).Adj i₀ i₁ :=
        φ.symm.injective.ne fun h ↦ hab_ne (congrArg Subtype.val h)
      have hi₁₂ : (⊤ : SimpleGraph (Fin 4)).Adj i₁ i₂ :=
        φ.symm.injective.ne fun h ↦ hbc_ne (congrArg Subtype.val h)
      have hi₂₃ : (⊤ : SimpleGraph (Fin 4)).Adj i₂ i₃ :=
        φ.symm.injective.ne fun h ↦ hcd_ne (congrArg Subtype.val h)
      have hi₃₀ : (⊤ : SimpleGraph (Fin 4)).Adj i₃ i₀ :=
        φ.symm.injective.ne fun h ↦ hda_ne (congrArg Subtype.val h)
      have hi₀₂ : i₀ ≠ i₂ := φ.symm.injective.ne fun h ↦ hac_ne (congrArg Subtype.val h)
      have hi₁₃ : i₁ ≠ i₃ := φ.symm.injective.ne fun h ↦ hbd_ne (congrArg Subtype.val h)
      let w₀ : (⊤ : SimpleGraph (Fin 4)).Walk i₀ i₀ :=
        Walk.cons hi₀₁ (Walk.cons hi₁₂ (Walk.cons hi₂₃ (Walk.cons hi₃₀ .nil)))
      have hw₀ : w₀.IsCycle := by
        rw [Walk.cons_isCycle_iff]
        refine ⟨Walk.IsPath.mk' ?_, ?_⟩
        · simp [hi₁₂.ne, hi₁₃, hi₀₁.ne.symm, hi₂₃.ne, hi₀₂.symm, hi₃₀.ne]
        · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
            Sym2.eq_iff]
          rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨_, h2⟩))
          · exact hi₀₁.ne h1
          · exact hi₀₂ h1
          · exact hi₀₂ h1
          · exact hi₁₂.ne h2
          · exact hi₃₀.ne.symm h1
          · exact hi₁₃ h2
      refine ⟨SimpleCycle.ofWalk w₀ hw₀, (mem_cyclesOfLength _ 4 _).mpr rfl, ?_⟩
      apply SimpleCycle.ext
      ext e
      have hι0 : ι i₀ = a := congrArg Subtype.val (φ.apply_symm_apply ⟨a, ha_t⟩)
      have hι1 : ι i₁ = b := congrArg Subtype.val (φ.apply_symm_apply ⟨b, hb_t⟩)
      have hι2 : ι i₂ = c := congrArg Subtype.val (φ.apply_symm_apply ⟨c, hc_t⟩)
      have hι3 : ι i₃ = d := congrArg Subtype.val (φ.apply_symm_apply ⟨d, hd_t⟩)
      simp only [mapCycleEmb, SimpleCycle.edges_mk, Finset.mem_map, Function.Embedding.coeFn_mk,
        SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, w₀]
      constructor
      · rintro ⟨e₀, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [hι0, hι1, hι2, hι3]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨s(i₀, i₁), Or.inl rfl, by simp [hι0, hι1]⟩
        · exact ⟨s(i₁, i₂), Or.inr (Or.inl rfl), by simp [hι1, hι2]⟩
        · exact ⟨s(i₂, i₃), Or.inr (Or.inr (Or.inl rfl)), by simp [hι2, hι3]⟩
        · exact ⟨s(i₃, i₀), Or.inr (Or.inr (Or.inr rfl)), by simp [hι3, hι0]⟩
    · simp at hγ_len

/-- Decomposition of unoriented `4`-cycles into non-clique `4`-cycles and those supported on
`4`-cliques: `G.cycleCount 4 = nonCliqueFourCycleCount G + 3 * fourCliqueCount G`. -/
theorem cycleCount_four_eq_nonCliqueFourCycleCount_add_three_mul_fourCliqueCount
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.cycleCount 4 = nonCliqueFourCycleCount G + 3 * fourCliqueCount G := by
  have hpart :
      #(G.cyclesOfLength 4) =
        #((G.cyclesOfLength 4).filter fun γ ↦ ¬ G.IsNClique 4 (γ.edges.biUnion Sym2.toFinset)) +
          #((G.cyclesOfLength 4).filter fun γ ↦ G.IsNClique 4 (γ.edges.biUnion Sym2.toFinset)) := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := G.cyclesOfLength 4)
      fun γ ↦ G.IsNClique 4 (γ.edges.biUnion Sym2.toFinset)).symm
  have hcliq :
      #((G.cyclesOfLength 4).filter fun γ ↦ G.IsNClique 4 (γ.edges.biUnion Sym2.toFinset)) =
        3 * #(G.cliqueFinset 4) := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (G.cyclesOfLength 4).filter fun γ ↦ G.IsNClique 4 (γ.edges.biUnion Sym2.toFinset))
      (t := G.cliqueFinset 4) (f := fun γ : SimpleCycle G ↦ γ.edges.biUnion Sym2.toFinset)
      fun γ hγ ↦ mem_cliqueFinset_iff.mpr (Finset.mem_filter.mp hγ).2
    rw [hfib]
    have hterm :
        ∀ t ∈ G.cliqueFinset 4,
          #(((G.cyclesOfLength 4).filter
              fun γ ↦ G.IsNClique 4 (γ.edges.biUnion Sym2.toFinset)).filter
                fun γ ↦ γ.edges.biUnion Sym2.toFinset = t) = 3 := fun t ht ↦ by
      have heq :
          ((G.cyclesOfLength 4).filter
              fun γ ↦ G.IsNClique 4 (γ.edges.biUnion Sym2.toFinset)).filter
                (fun γ ↦ γ.edges.biUnion Sym2.toFinset = t) =
            (G.cyclesOfLength 4).filter fun γ ↦ γ.edges.biUnion Sym2.toFinset = t := by
        ext γ
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
          fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3 ▸ mem_cliqueFinset_iff.mp ht⟩, h3⟩⟩
      rw [heq]
      exact card_filter_biUnion_eq_of_mem_cliqueFinset_four G ht
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [cycleCount_def, hpart, nonCliqueFourCycleCount_def, fourCliqueCount_def, hcliq]

/-- For every finite simple graph `G`, `#G.edgeFinset ≤ ∑ v : V, G.degree v ^ 2`. -/
theorem card_edgeFinset_le_sum_sq_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : #G.edgeFinset ≤ ∑ v : V, G.degree v ^ 2 := by
  have h1 : #G.edgeFinset ≤ 2 * #G.edgeFinset := Nat.le_mul_of_pos_left _ (by decide)
  have h2 := G.sum_degrees_eq_twice_card_edges
  have h3 : ∑ v : V, G.degree v ≤ ∑ v : V, G.degree v ^ 2 := Finset.sum_le_sum fun v _ ↦ by
    rcases eq_or_ne (G.degree v) 0 with hd | hd
    · simp [hd]
    · exact Nat.le_self_pow (by decide) (G.degree v)
  omega

/-- Over `ℕ`, the `(v, v)`-entry of `(G.adjMatrix ℕ) ^ 3` equals
`2 * G.vertexCliqueCount 3 v`. -/
theorem adjMatrix_cube_diag_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (G.adjMatrix ℕ ^ 3) v v = 2 * G.vertexCliqueCount 3 v := by
  conv_lhs => rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Matrix.mul_apply]
  have hsum : ∑ x : V, (G.adjMatrix ℕ ^ 2) v x * G.adjMatrix ℕ x v =
      ∑ x ∈ G.neighborFinset v, #(G.neighborFinset v ∩ G.neighborFinset x) := by
    have hfilt : ∑ x : V, (G.adjMatrix ℕ ^ 2) v x * G.adjMatrix ℕ x v =
        ∑ x ∈ Finset.univ.filter (G.Adj v), (G.adjMatrix ℕ ^ 2) v x := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ ↦ by
        by_cases hvx : G.Adj v x <;> simp [hvx, G.adj_comm, adjMatrix_apply]
    rw [hfilt, ← G.neighborFinset_eq_filter]
    exact Finset.sum_congr rfl fun x _ ↦ G.adjMatrix_sq_apply v x
  let H := G.induce (G.neighborSet v)
  have hdeg : ∀ x : G.neighborSet v, H.degree x = #(G.neighborFinset v ∩ G.neighborFinset x.1) :=
    fun x ↦ by
      rw [← H.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · intro y hy; rw [mem_neighborFinset, induce_adj] at hy
        exact Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset v y.1).mpr y.2, (G.mem_neighborFinset x.1 y.1).mpr hy⟩
      · intro w hw; rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hw
        exact ⟨⟨w, hw.1⟩, (H.mem_neighborFinset x ⟨w, hw.1⟩).mpr hw.2, rfl⟩
  have hdeg_sum : ∑ x ∈ G.neighborFinset v, #(G.neighborFinset v ∩ G.neighborFinset x) =
      ∑ x : G.neighborSet v, H.degree x := by
    rw [← Finset.sum_coe_sort (G.neighborFinset v)]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun x ↦ G.mem_neighborFinset v x) _ _
      fun x ↦ (hdeg ⟨x.1, (G.mem_neighborFinset v x.1).mp x.2⟩).symm
  rw [hsum, hdeg_sum, H.sum_degrees_eq_twice_card_edges,
    G.vertexCliqueCount_three_eq_card_edgeFinset_induce v]

/-- The sum of squared degrees `∑ v, (G.degree v : ℝ) ^ 2` equals `G.firstZagrebIndex`. -/
theorem sum_sq_degree_eq_firstZagrebIndex [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, (G.degree v : ℝ) ^ 2 = G.firstZagrebIndex :=
  G.firstZagrebIndex_eq_sum_degree_sq.symm

/-- The sum of squared degrees `∑ v, (G.degree v : ℝ) ^ 2` equals the first Zagreb degree
topological index `G.degreeTopologicalIndex firstZagrebWeight`. -/
theorem sum_sq_degree_eq_degreeTopologicalIndex_firstZagreb [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, (G.degree v : ℝ) ^ 2 = G.degreeTopologicalIndex firstZagrebWeight :=
  G.firstZagrebIndex_eq_sum_degree_sq.symm.trans G.firstZagrebIndex_eq_degreeTopologicalIndex

end FourCliquesAndFourCycles

/-! ### 4. Concrete `[Nontrivial]` Sanity Checks -/

section Witnesses

/-- On `K₂ = (⊤ : SimpleGraph (Fin 2))` with `S = {0}`, both vertices have `loopCrossDeg = 1`. -/
theorem loopCrossDeg_top_fin_two_singleton (v : Fin 2) :
    loopCrossDeg (⊤ : SimpleGraph (Fin 2)) {0} v = 1 := by
  rw [loopCrossDeg_def]
  fin_cases v <;> decide

/-- On `K₄ = (⊤ : SimpleGraph (Fin 4))`, `fourCliqueCount = 1`. -/
theorem fourCliqueCount_top_fin_four : fourCliqueCount (⊤ : SimpleGraph (Fin 4)) = 1 := by
  rw [fourCliqueCount_def]
  have hcl : (⊤ : SimpleGraph (Fin 4)).cliqueFinset 4 = {Finset.univ} := by
    ext s
    rw [mem_cliqueFinset_iff, Finset.mem_singleton]
    refine ⟨fun hs ↦ Finset.eq_univ_of_card s (by simpa using hs.card_eq), ?_⟩
    rintro rfl
    exact ⟨fun _ _ _ _ h ↦ h, by simp⟩
  rw [hcl, Finset.card_singleton]

/-- On `K₄ = (⊤ : SimpleGraph (Fin 4))`, `nonCliqueFourCycleCount = 0`. -/
theorem nonCliqueFourCycleCount_top_fin_four :
    nonCliqueFourCycleCount (⊤ : SimpleGraph (Fin 4)) = 0 := by
  have h := cycleCount_four_eq_nonCliqueFourCycleCount_add_three_mul_fourCliqueCount
    (⊤ : SimpleGraph (Fin 4))
  rw [cycleCount_four_top_fin_four, fourCliqueCount_top_fin_four] at h
  omega

/-- On `K₄ = (⊤ : SimpleGraph (Fin 4))` with three looped vertices `{0, 1, 2}`, the loop triangle
counts are `n_{\triangle_1} = 0`, `n_{\triangle_2} = 3`, `n_{\triangle_3} = 1`, and
`w₄^{cl} = 207`. -/
theorem loopTriangleCount_and_walk_four_top_fin_four_three_loops :
    loopTriangleCount (⊤ : SimpleGraph (Fin 4)) {0, 1, 2} 1 = 0 ∧
      loopTriangleCount (⊤ : SimpleGraph (Fin 4)) {0, 1, 2} 2 = 3 ∧
      loopTriangleCount (⊤ : SimpleGraph (Fin 4)) {0, 1, 2} 3 = 1 ∧
      selfLoopClosedWalkCount (⊤ : SimpleGraph (Fin 4)) {0, 1, 2} 4 = 207 := by
  refine ⟨by rw [loopTriangleCount_def]; decide, by rw [loopTriangleCount_def]; decide,
    by rw [loopTriangleCount_def]; decide, ?_⟩
  have htr := trace_selfLoopAdjMatrix_pow_eq_selfLoopClosedWalkCount
    (⊤ : SimpleGraph (Fin 4)) {0, 1, 2} ℕ 4
  have hval : ((selfLoopAdjMatrix (⊤ : SimpleGraph (Fin 4)) {0, 1, 2} ℕ) ^ 4).trace = 207 := by
    rw [selfLoopAdjMatrix_def]
    decide
  rw [hval] at htr
  simpa using htr.symm

/-- On `C₄ = cycleGraph 4`, `fourCliqueCount = 0` and `nonCliqueFourCycleCount = 1`. -/
theorem fourCliqueCount_and_nonCliqueFourCycleCount_cycleGraph_four :
    fourCliqueCount (cycleGraph 4) = 0 ∧ nonCliqueFourCycleCount (cycleGraph 4) = 1 := by
  have h4 : fourCliqueCount (cycleGraph 4) = 0 := by rw [fourCliqueCount_def]; decide
  have h := cycleCount_four_eq_nonCliqueFourCycleCount_add_three_mul_fourCliqueCount (cycleGraph 4)
  rw [cycleCount_four_cycleGraph_four, h4] at h
  exact ⟨h4, by omega⟩

end Witnesses

end Papers.arxiv_2509_17035
