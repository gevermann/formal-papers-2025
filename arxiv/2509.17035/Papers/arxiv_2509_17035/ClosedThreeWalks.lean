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

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Papers.arxiv_2509_17035.SubgraphLoopCounts

import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability

/-!
# Closed Three-Walks on Self-Loop Graphs and Graph Families

Formalization of Section 2.2 (lines 408–572) of `arXiv:2509.17035` (`v9-FINAL_21Sept_.tex`, dated
`2025-09-21`, *Closed Walks Of Low Dimension And Twisted Moments On Self-Loop Graphs* by Johnny
Lim): general closed $3$-walk formula $w_3^{cl}(G_S)$, vertex-case partition, third spectral moment
$\mathsf{M}_3(G_S)$, and specializations to $(K_n)_S$, $(K_{a,b})_S$, Kneser $K(2k+1,k)_S$ and
the Petersen graph, Mantel triangle-free bounds, $(C_n)_S$, $(W_n)_S$, and order-$2n$
size-$(n^2+1)$ graphs.

## Main declarations

- **General closed $3$-walks & $\mathsf{M}_3$**: `selfLoopClosedWalkCount_three`,
  `sum_closedWalkThree_cases_eq`, `selfLoopClosedWalkCount_three_eq_cases_sum`,
  `selfLoopClosedWalkCount_three_real`, `selfLoopClosedWalkCount_three_empty`,
  `selfLoopSpectralMoment_three`.
- **Complete & complete bipartite**: `triangleCount_top`, `triangleCount_top_fin`,
  `selfLoopClosedWalkCount_top_fin_three`, `cliqueFree_three_completeBipartiteGraph`,
  `triangleCount_completeBipartiteGraph`, `selfLoopClosedWalkCount_completeBipartiteGraph_three`,
  `selfLoopClosedWalkCount_completeBipartiteGraph_three_parts`.
- **Kneser & Petersen**: `degree_kneserGraph`, `degree_kneserGraph_fin`,
  `degree_kneserGraph_two_mul_add_one`, `cliqueFree_three_kneserGraph`,
  `selfLoopClosedWalkCount_kneserGraph_three`, `petersenIsoKneserFiveTwo`,
  `selfLoopClosedWalkCount_petersenGraph_three`,
  `selfLoopClosedWalkCount_petersenGraph_singleton_three`.
- **Mantel, cycles, wheels, Rademacher**: `selfLoopClosedWalkCount_three_le_of_cliqueFree_three`,
  `selfLoopClosedWalkCount_three_bounds_of_cliqueFree_three`,
  `selfLoopClosedWalkCount_three_empty_of_cliqueFree_three`,
  `selfLoopClosedWalkCount_completeBipartiteGraph_three_univ`, `cliqueFree_three_cycleGraph`,
  `triangleCount_cycleGraph_three`, `selfLoopClosedWalkCount_cycleGraph_three_eq_three`,
  `selfLoopClosedWalkCount_cycleGraph_three_of_four_le`, `degree_wheelGraph_none`,
  `degree_wheelGraph_some`, `card_edgeFinset_wheelGraph`, `triangleCount_wheelGraph`,
  `selfLoopClosedWalkCount_wheelGraph_three_of_mem`,
  `selfLoopClosedWalkCount_wheelGraph_three_of_notMem`, `triangleCount_wheelGraph_three`,
  `wheelGraph_three_discrepancy_witness`, `selfLoopClosedWalkCount_three_ge_of_rademacher`,
  `selfLoopClosedWalkCount_three_le_of_triangleCount_le`, `exists_counterexample_ex2_11_fin_six`.

## Source correspondence

`v9-FINAL_21Sept_.tex` (`arXiv:2509.17035`), lines 408–572:
- `\label{closed3}`, `\label{eq:closed3}` (Thm 2.3 without connectedness/`2 ≤ n`, Rem 2.4).
- Examples 2.5 (`K_n`), 2.6 (`\label{eq:kmnS}`, `K_{a,b}`), 2.7 (`\label{expPetersen}`, Kneser &
  Petersen), 2.8 (Mantel bound + sharpness), 2.9 (`C_n`), 2.10 (`W_n` for `5 ≤ n`), and 2.11
  (Rademacher lower bound, repaired upper bound, and connected `Fin 6` counterexample).
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2509_17035

open SimpleGraph Matrix

/-! ### 1. General Closed Three-Walks and Third Spectral Moment -/

section ClosedThreeWalks

private abbrev loopDiag {V : Type*} [DecidableEq V] (S : Finset V) : Matrix V V ℕ :=
  Matrix.diagonal fun v ↦ if v ∈ S then 1 else 0

private lemma loopDiag_sq {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    loopDiag S ^ 2 = loopDiag S := by
  rw [sq]
  dsimp [loopDiag]
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; ext v; split_ifs <;> norm_num

private lemma selfLoopAdjMatrix_cube_expand {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    selfLoopAdjMatrix G S ℕ ^ 3 =
      G.adjMatrix ℕ ^ 3 + G.adjMatrix ℕ ^ 2 * loopDiag S +
        G.adjMatrix ℕ * loopDiag S * G.adjMatrix ℕ + loopDiag S * G.adjMatrix ℕ ^ 2 +
        G.adjMatrix ℕ * loopDiag S ^ 2 + loopDiag S * G.adjMatrix ℕ * loopDiag S +
        loopDiag S ^ 2 * G.adjMatrix ℕ + loopDiag S ^ 3 := by
  rw [selfLoopAdjMatrix_eq_adjMatrix_add_diagonal]
  set A : Matrix V V ℕ := G.adjMatrix ℕ
  set D : Matrix V V ℕ := loopDiag S
  rw [pow_succ, pow_two]
  simp only [add_mul, mul_add, mul_assoc]
  rw [show A * (A * A) = A ^ 3 by rw [pow_succ, pow_two, mul_assoc],
    show A * (A * D) = A ^ 2 * D by rw [pow_two, mul_assoc],
    show D * (A * A) = D * A ^ 2 by rw [pow_two],
    show A * (D * D) = A * D ^ 2 by rw [pow_two],
    show D * (D * A) = D ^ 2 * A by rw [pow_two, mul_assoc],
    show D * (D * D) = D ^ 3 by rw [pow_succ, pow_two, mul_assoc]]
  abel

private lemma trace_adjMatrix_cube {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℕ ^ 3).trace = 6 * G.triangleCount := by
  rw [Matrix.trace]
  have h : ∀ v : V, (G.adjMatrix ℕ ^ 3).diag v = 2 * G.vertexCliqueCount 3 v := fun v ↦
    adjMatrix_cube_diag_eq G v
  simp_rw [h, ← Finset.mul_sum, sum_vertexCliqueCount_three_eq_three_mul_triangleCount]
  ring

private lemma trace_adjMatrix_sq_mul_diagonal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    (G.adjMatrix ℕ ^ 2 * loopDiag S).trace = ∑ v ∈ S, G.degree v := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, sq,
    G.adjMatrix_mul_self_apply_self, Nat.cast_id, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_mem, Finset.univ_inter]

private lemma trace_adjMatrix_mul_diagonal_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    (G.adjMatrix ℕ * loopDiag S ^ 2).trace = 0 := by
  rw [loopDiag_sq]; simp [Matrix.trace, Matrix.mul_diagonal, adjMatrix_apply]

private lemma trace_diagonal_cube {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (loopDiag S ^ 3).trace = S.card := by
  rw [pow_succ, loopDiag_sq, ← sq, loopDiag_sq]
  simp [Matrix.trace]

/-- Total number of closed `3`-walks on a finite self-loop graph `G_S`:
`w₃^{cl}(G_S) = 3 * ∑ v ∈ S, G.degree v + 6 * G.triangleCount + S.card`. -/
theorem selfLoopClosedWalkCount_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    selfLoopClosedWalkCount G S 3 =
      3 * ∑ v ∈ S, G.degree v + 6 * G.triangleCount + S.card := by
  have htr := trace_selfLoopAdjMatrix_pow_eq_selfLoopClosedWalkCount G S ℕ 3
  set A : Matrix V V ℕ := G.adjMatrix ℕ
  set D : Matrix V V ℕ := loopDiag S
  have hA3 : (A ^ 3).trace = 6 * G.triangleCount := trace_adjMatrix_cube G
  have hA2D : (A ^ 2 * D).trace = ∑ v ∈ S, G.degree v := trace_adjMatrix_sq_mul_diagonal G S
  have hDA2 : (D * A ^ 2).trace = ∑ v ∈ S, G.degree v := by rw [Matrix.trace_mul_comm, hA2D]
  have hADA : (A * D * A).trace = ∑ v ∈ S, G.degree v := by
    rw [Matrix.trace_mul_comm (A * D) A, ← mul_assoc, ← sq, hA2D]
  have hAD2 : (A * D ^ 2).trace = 0 := trace_adjMatrix_mul_diagonal_sq G S
  have hD2A : (D ^ 2 * A).trace = 0 := by rw [Matrix.trace_mul_comm, hAD2]
  have hDAD : (D * A * D).trace = 0 := by
    rw [Matrix.trace_mul_comm (D * A) D, ← mul_assoc, ← sq, hD2A]
  have hD3 : (D ^ 3).trace = S.card := trace_diagonal_cube S
  have hcalc : (selfLoopAdjMatrix G S ℕ ^ 3).trace =
      3 * ∑ v ∈ S, G.degree v + 6 * G.triangleCount + S.card := by
    rw [selfLoopAdjMatrix_cube_expand]
    simp only [Matrix.trace_add]
    rw [hA3, hA2D, hADA, hDA2, hAD2, hDAD, hD2A, hD3]
    ring
  rw [hcalc] at htr
  simpa using htr.symm

private lemma adjMatrix_mul_diag_mul_adjMatrix_diag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] (v : V) :
    (G.adjMatrix ℕ * loopDiag S * G.adjMatrix ℕ) v v = #{w ∈ G.neighborFinset v | w ∈ S} := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, adjMatrix_apply]
  have hterm : ∀ w : V,
      (if G.Adj v w then (1 : ℕ) else 0) * (if w ∈ S then 1 else 0) *
        (if G.Adj w v then 1 else 0) =
      if w ∈ G.neighborFinset v ∧ w ∈ S then 1 else 0 := fun w ↦ by
    by_cases hvw : G.Adj v w <;> by_cases hw : w ∈ S <;>
      simp [hvw, G.adj_comm w v, hw, mem_neighborFinset]
  simp_rw [hterm, ← Finset.card_filter]
  congr 1; ext w; simp

private lemma selfLoopAdjMatrix_cube_diag_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] (v : V) :
    (selfLoopAdjMatrix G S ℕ ^ 3) v v =
      (if v ∈ S then 2 * G.degree v + loopSameDeg G S v + 1 else loopCrossDeg G S v) +
        2 * G.vertexCliqueCount 3 v := by
  have hz1 : (G.adjMatrix ℕ * loopDiag S ^ 2) v v = 0 := by
    rw [loopDiag_sq, Matrix.mul_diagonal]; simp [adjMatrix_apply]
  have hz2 : (loopDiag S * G.adjMatrix ℕ * loopDiag S) v v = 0 := by
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; simp [adjMatrix_apply]
  have hz3 : (loopDiag S ^ 2 * G.adjMatrix ℕ) v v = 0 := by
    rw [loopDiag_sq, Matrix.diagonal_mul]; simp [adjMatrix_apply]
  have h1 : (G.adjMatrix ℕ ^ 2 * loopDiag S) v v = if v ∈ S then G.degree v else 0 := by
    rw [Matrix.mul_diagonal, sq, G.adjMatrix_mul_self_apply_self]; simp [mul_ite]
  have h2 : (loopDiag S * G.adjMatrix ℕ ^ 2) v v = if v ∈ S then G.degree v else 0 := by
    rw [Matrix.diagonal_mul, sq, G.adjMatrix_mul_self_apply_self]; simp [ite_mul]
  have h3 : (loopDiag S ^ 3) v v = if v ∈ S then 1 else 0 := by
    rw [pow_succ, loopDiag_sq, ← sq, loopDiag_sq]; dsimp [loopDiag]; rw [Matrix.diagonal_apply_eq]
  rw [selfLoopAdjMatrix_cube_expand]
  simp only [Matrix.add_apply, adjMatrix_cube_diag_eq, h1, h2, h3, hz1, hz2, hz3,
    adjMatrix_mul_diag_mul_adjMatrix_diag]
  by_cases hv : v ∈ S
  · simp [hv, loopSameDeg_of_mem hv]; ring
  · simp [hv, loopCrossDeg_of_notMem hv]; ring

/-- Algebraic partition identity verifying the case-split sum in terms of `loopCrossDeg`,
`loopSameDeg`, and `vertexCliqueCount 3`:
`∑ v ∈ S, (2 n₁(v) + 3 n₂(v) + 2 n_△(v) + 1) + ∑ v ∉ S, (n₁(v) + 2 n_△(v))`
equals `3 * ∑ v ∈ S, G.degree v + 6 * G.triangleCount + S.card`. -/
theorem sum_closedWalkThree_cases_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    ∑ v ∈ S, (2 * loopCrossDeg G S v + 3 * loopSameDeg G S v +
        2 * G.vertexCliqueCount 3 v + 1) +
      ∑ v ∈ Finset.univ \ S, (loopCrossDeg G S v + 2 * G.vertexCliqueCount 3 v) =
    3 * ∑ v ∈ S, G.degree v + 6 * G.triangleCount + S.card := by
  have h1 : ∑ v ∈ S, (2 * loopCrossDeg G S v + 3 * loopSameDeg G S v +
        2 * G.vertexCliqueCount 3 v + 1) =
      ∑ v ∈ S, (3 * G.degree v - loopCrossDeg G S v) +
        ∑ v ∈ S, 2 * G.vertexCliqueCount 3 v + S.card := by
    have hpt : ∀ v ∈ S,
        2 * loopCrossDeg G S v + 3 * loopSameDeg G S v + 2 * G.vertexCliqueCount 3 v + 1 =
          (3 * G.degree v - loopCrossDeg G S v) + 2 * G.vertexCliqueCount 3 v + 1 := fun v hv ↦ by
      have := loopCrossDeg_add_loopSameDeg_eq_degree (G := G) hv; omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, mul_one]
  have hsub : ∑ v ∈ S, (3 * G.degree v - loopCrossDeg G S v) +
      ∑ v ∈ S, loopCrossDeg G S v = 3 * ∑ v ∈ S, G.degree v := by
    have hpt : ∀ v ∈ S, (3 * G.degree v - loopCrossDeg G S v) + loopCrossDeg G S v =
        3 * G.degree v := fun v _ ↦ by
      have := loopCrossDeg_le_degree G S v; omega
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hpt, Finset.mul_sum]
  have htri : ∑ v ∈ S, 2 * G.vertexCliqueCount 3 v +
      ∑ v ∈ Finset.univ \ S, 2 * G.vertexCliqueCount 3 v = 6 * G.triangleCount := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S), ← Finset.mul_sum,
      sum_vertexCliqueCount_three_eq_three_mul_triangleCount]; ring
  rw [h1, Finset.sum_add_distrib, ← sum_loopCrossDeg_mem_eq_notMem G S]; omega

/-- Vertex-case decomposition of `selfLoopClosedWalkCount G S 3` splitting over `S` (Case 1)
and `Finset.univ \ S` (Case 2). -/
theorem selfLoopClosedWalkCount_three_eq_cases_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    selfLoopClosedWalkCount G S 3 =
      ∑ v ∈ S, (2 * loopCrossDeg G S v + 3 * loopSameDeg G S v +
          2 * G.vertexCliqueCount 3 v + 1) +
        ∑ v ∈ Finset.univ \ S, (loopCrossDeg G S v + 2 * G.vertexCliqueCount 3 v) := by
  have htr := trace_selfLoopAdjMatrix_pow_eq_selfLoopClosedWalkCount G S ℕ 3
  have hsplit : (selfLoopAdjMatrix G S ℕ ^ 3).trace =
      ∑ v ∈ S, (selfLoopAdjMatrix G S ℕ ^ 3) v v +
        ∑ v ∈ Finset.univ \ S, (selfLoopAdjMatrix G S ℕ ^ 3) v v := by
    rw [Matrix.trace, add_comm]
    exact (Finset.sum_sdiff (Finset.subset_univ S)
      (f := fun v ↦ (selfLoopAdjMatrix G S ℕ ^ 3) v v)).symm
  have hmem : ∀ v ∈ S, (selfLoopAdjMatrix G S ℕ ^ 3) v v =
      2 * loopCrossDeg G S v + 3 * loopSameDeg G S v + 2 * G.vertexCliqueCount 3 v + 1 :=
    fun v hv ↦ by
      have := loopCrossDeg_add_loopSameDeg_eq_degree (G := G) hv
      simp only [selfLoopAdjMatrix_cube_diag_eq, hv, ↓reduceIte]; omega
  have hnot : ∀ v ∈ Finset.univ \ S, (selfLoopAdjMatrix G S ℕ ^ 3) v v =
      loopCrossDeg G S v + 2 * G.vertexCliqueCount 3 v := fun v hv ↦ by
    simp only [selfLoopAdjMatrix_cube_diag_eq, (Finset.mem_sdiff.mp hv).2, ↓reduceIte]
  rw [hsplit, Finset.sum_congr rfl hmem, Finset.sum_congr rfl hnot] at htr
  simpa using htr.symm

/-- Real-cast version of the closed `3`-walk formula on `G_S`. -/
theorem selfLoopClosedWalkCount_three_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    (selfLoopClosedWalkCount G S 3 : ℝ) =
      3 * ∑ v ∈ S, (G.degree v : ℝ) + 6 * (G.triangleCount : ℝ) + (S.card : ℝ) := by
  rw [selfLoopClosedWalkCount_three]; push_cast; ring

/-- With no loops (`S = ∅`), `selfLoopClosedWalkCount G ∅ 3 = 6 * G.triangleCount`. -/
@[simp]
theorem selfLoopClosedWalkCount_three_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    selfLoopClosedWalkCount G ∅ 3 = 6 * G.triangleCount := by
  simp [selfLoopClosedWalkCount_three]

/-- Third spectral moment of `G_S`:
`M₃(G_S) = 3 * ∑ v ∈ S, G.degree v + 6 * G.triangleCount + S.card`. -/
theorem selfLoopSpectralMoment_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    selfLoopSpectralMoment G S 3 =
      3 * ∑ v ∈ S, (G.degree v : ℝ) + 6 * (G.triangleCount : ℝ) + (S.card : ℝ) := by
  rw [selfLoopSpectralMoment_eq_selfLoopClosedWalkCount, selfLoopClosedWalkCount_three_real]

end ClosedThreeWalks

/-! ### 2. Complete Self-Loop Graphs $(K_n)_S$ -/

section CompleteGraphExample

/-- The number of triangles in a complete graph on a finite vertex type `V` equals
`(Fintype.card V).choose 3`. -/
theorem triangleCount_top (V : Type*) [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).triangleCount = (Fintype.card V).choose 3 := by
  rw [triangleCount_def]
  have hcl : (⊤ : SimpleGraph V).cliqueFinset 3 = (Finset.univ : Finset V).powersetCard 3 := by
    ext s
    rw [mem_cliqueFinset_iff, Finset.mem_powersetCard, isNClique_iff]
    simp only [Finset.subset_univ, true_and, and_iff_right_iff_imp]
    intro _ x _ y _ hxy
    exact hxy
  rw [hcl, Finset.card_powersetCard, Finset.card_univ]

/-- The number of triangles in `K_n = (⊤ : SimpleGraph (Fin n))` equals `n.choose 3`. -/
theorem triangleCount_top_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).triangleCount = n.choose 3 := by
  rw [triangleCount_top, Fintype.card_fin]

/-- Closed `3`-walk count on complete self-loop graphs `(K_n)_S` for all `n : ℕ`:
`w₃^{cl}((K_n)_S) = S.card * (3 * n - 2) + n * (n - 1) * (n - 2)`. -/
theorem selfLoopClosedWalkCount_top_fin_three (n : ℕ) (S : Finset (Fin n)) :
    selfLoopClosedWalkCount (⊤ : SimpleGraph (Fin n)) S 3 =
      S.card * (3 * n - 2) + n * (n - 1) * (n - 2) := by
  rw [selfLoopClosedWalkCount_three, triangleCount_top_fin]
  have hdeg : ∀ v ∈ S, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := fun v _ ↦ by simp
  rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]
  have htri : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    have hdesc : n.descFactorial 3 = Nat.factorial 3 * n.choose 3 :=
      Nat.descFactorial_eq_factorial_mul_choose n 3
    have hval : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
      ring
    rw [hval, show Nat.factorial 3 = 6 by decide] at hdesc
    exact hdesc.symm
  rw [htri]
  rcases n with _ | n
  · simp [Finset.eq_empty_of_isEmpty S]
  · simp only [Nat.add_sub_cancel]
    rw [show 3 * (n + 1) - 2 = 3 * n + 1 by omega]
    ring

end CompleteGraphExample

/-! ### 3. Complete Bipartite Self-Loop Graphs $(K_{a,b})_S$ -/

section CompleteBipartiteExample

/-- Every complete bipartite graph `completeBipartiteGraph α β` is triangle-free. -/
theorem cliqueFree_three_completeBipartiteGraph (α β : Type*) :
    (completeBipartiteGraph α β).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, hseq⟩ := Finset.card_eq_three.mp hs.card_eq
  subst hseq
  have h12 := hs.isClique (by simp) (by simp) huv
  have h13 := hs.isClique (by simp) (by simp) huw
  have h23 := hs.isClique (by simp) (by simp) hvw
  rcases u with _ | _ <;> rcases v with _ | _ <;> rcases w with _ | _ <;> simp at h12 h13 h23

/-- Every finite complete bipartite graph has `triangleCount = 0`. -/
@[simp]
theorem triangleCount_completeBipartiteGraph (α β : Type*) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableRel (completeBipartiteGraph α β).Adj] :
    (completeBipartiteGraph α β).triangleCount = 0 :=
  (triangleCount_eq_zero_iff _).mpr (cliqueFree_three_completeBipartiteGraph α β)

private lemma degree_completeBipartiteGraph_inl (a b : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] (i : Fin a) :
    (completeBipartiteGraph (Fin a) (Fin b)).degree (.inl i) = b := by
  have hset : (completeBipartiteGraph (Fin a) (Fin b)).neighborFinset (.inl i) =
      Finset.univ.image Sum.inr := by ext y; cases y <;> simp
  rw [← (completeBipartiteGraph (Fin a) (Fin b)).card_neighborFinset_eq_degree, hset,
    Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]

private lemma degree_completeBipartiteGraph_inr (a b : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] (j : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).degree (.inr j) = a := by
  have hset : (completeBipartiteGraph (Fin a) (Fin b)).neighborFinset (.inr j) =
      Finset.univ.image Sum.inl := by ext y; cases y <;> simp
  rw [← (completeBipartiteGraph (Fin a) (Fin b)).card_neighborFinset_eq_degree, hset,
    Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]

private lemma sum_completeBipartiteGraph_parts {a b : ℕ} (S : Finset (Fin a ⊕ Fin b))
    (f : Fin a ⊕ Fin b → ℕ) :
    ∑ v ∈ S, f v =
      ∑ i ∈ S.preimage Sum.inl Sum.inl_injective.injOn, f (.inl i) +
        ∑ j ∈ S.preimage Sum.inr Sum.inr_injective.injOn, f (.inr j) := by
  let S_A := S.preimage Sum.inl Sum.inl_injective.injOn
  let S_B := S.preimage Sum.inr Sum.inr_injective.injOn
  have hdisj : Disjoint (S_A.image Sum.inl) (S_B.image Sum.inr) := by
    rw [Finset.disjoint_left]
    rintro x hx hy
    rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨_, _, h⟩
    exact absurd h (by simp)
  have hunion : S = S_A.image Sum.inl ∪ S_B.image Sum.inr := by
    ext x; rcases x with _ | _ <;> simp [S_A, S_B]
  conv_lhs =>
    rw [hunion, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]

/-- Closed `3`-walk count on complete bipartite self-loop graphs `(K_{a,b})_S` in terms of
`S_A.card`, `S_B.card`, and `S.card`. -/
theorem selfLoopClosedWalkCount_completeBipartiteGraph_three (a b : ℕ)
    (S : Finset (Fin a ⊕ Fin b)) :
    selfLoopClosedWalkCount (completeBipartiteGraph (Fin a) (Fin b)) S 3 =
      3 * (b * (S.preimage Sum.inl Sum.inl_injective.injOn).card +
        a * (S.preimage Sum.inr Sum.inr_injective.injOn).card) + S.card := by
  classical
  let G := completeBipartiteGraph (Fin a) (Fin b)
  let S_A := S.preimage Sum.inl Sum.inl_injective.injOn
  let S_B := S.preimage Sum.inr Sum.inr_injective.injOn
  have hdeg : ∑ v ∈ S, G.degree v = b * S_A.card + a * S_B.card := by
    rw [sum_completeBipartiteGraph_parts S (fun v ↦ G.degree v),
      Finset.sum_congr rfl (fun i _ ↦ degree_completeBipartiteGraph_inl a b i),
      Finset.sum_congr rfl (fun j _ ↦ degree_completeBipartiteGraph_inr a b j),
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    ring
  rw [selfLoopClosedWalkCount_three, triangleCount_completeBipartiteGraph, mul_zero, add_zero, hdeg]

/-- Closed `3`-walk count on `(K_{a,b})_S` expressing `S.card` as `S_A.card + S_B.card`. -/
theorem selfLoopClosedWalkCount_completeBipartiteGraph_three_parts (a b : ℕ)
    (S : Finset (Fin a ⊕ Fin b)) :
    selfLoopClosedWalkCount (completeBipartiteGraph (Fin a) (Fin b)) S 3 =
      3 * (b * (S.preimage Sum.inl Sum.inl_injective.injOn).card +
        a * (S.preimage Sum.inr Sum.inr_injective.injOn).card) +
        ((S.preimage Sum.inl Sum.inl_injective.injOn).card +
          (S.preimage Sum.inr Sum.inr_injective.injOn).card) := by
  have hcard : S.card =
      (S.preimage Sum.inl Sum.inl_injective.injOn).card +
        (S.preimage Sum.inr Sum.inr_injective.injOn).card := by
    simpa using sum_completeBipartiteGraph_parts S (fun _ ↦ 1)
  rw [selfLoopClosedWalkCount_completeBipartiteGraph_three, hcard]

end CompleteBipartiteExample

/-! ### 4. Kneser Graphs $K(2k+1, k)$ and Petersen Graph -/

section KneserAndPetersenExample

/-- For `1 ≤ r`, every vertex `s` of the Kneser graph `kneserGraph V r` has degree
`(Fintype.card V - r).choose r`. -/
theorem degree_kneserGraph {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 1 ≤ r)
    (s : {s : Finset V // s.card = r}) :
    (kneserGraph V r).degree s = (Fintype.card V - r).choose r := by
  rw [← (kneserGraph V r).card_neighborFinset_eq_degree]
  have hbij : #((kneserGraph V r).neighborFinset s) = #((Finset.univ \ s.1).powersetCard r) := by
    refine Finset.card_bij (fun t _ ↦ t.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro t ht
      rw [mem_neighborFinset, kneserGraph_adj_iff_disjoint hr] at ht
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, ht.symm⟩, t.2⟩
    · intro u hu
      rw [Finset.mem_powersetCard, Finset.subset_sdiff] at hu
      exact ⟨⟨u, hu.2⟩,
        (mem_neighborFinset _ _ _).mpr ((kneserGraph_adj_iff_disjoint hr _ _).mpr hu.1.2.symm),
        rfl⟩
  have hdiff : #(Finset.univ \ s.1) = Fintype.card V - r := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s.1)
    rw [Finset.card_univ, s.2] at hadd
    omega
  rw [hbij, Finset.card_powersetCard, hdiff]

/-- Specialization of `degree_kneserGraph` to `Fin n`. -/
theorem degree_kneserGraph_fin {n r : ℕ} (hr : 1 ≤ r)
    (s : {s : Finset (Fin n) // s.card = r}) :
    (kneserGraph (Fin n) r).degree s = (n - r).choose r := by
  rw [degree_kneserGraph hr s, Fintype.card_fin]

/-- For `1 ≤ k`, the Kneser graph `kneserGraph (Fin (2 * k + 1)) k` is `(k + 1)`-regular. -/
theorem degree_kneserGraph_two_mul_add_one {k : ℕ} (hk : 1 ≤ k)
    (s : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    (kneserGraph (Fin (2 * k + 1)) k).degree s = k + 1 := by
  rw [degree_kneserGraph_fin hk s, show 2 * k + 1 - k = k + 1 by omega, Nat.choose_succ_self_right]

/-- For `2 ≤ k`, the Kneser graph `kneserGraph (Fin (2 * k + 1)) k` is triangle-free. -/
theorem cliqueFree_three_kneserGraph {k : ℕ} (hk : 2 ≤ k) :
    (kneserGraph (Fin (2 * k + 1)) k).CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have hadj_ab : Disjoint a.1 b.1 := (ht.isClique (by simp) (by simp) hab).2
  have hadj_ac : Disjoint a.1 c.1 := (ht.isClique (by simp) (by simp) hac).2
  have hadj_bc : Disjoint b.1 c.1 := (ht.isClique (by simp) (by simp) hbc).2
  have hdisj_union : Disjoint (a.1 ∪ b.1) c.1 := Finset.disjoint_union_left.mpr ⟨hadj_ac, hadj_bc⟩
  have hcard : #(a.1 ∪ b.1 ∪ c.1) = 3 * k := by
    rw [Finset.card_union_of_disjoint hdisj_union, Finset.card_union_of_disjoint hadj_ab,
      a.2, b.2, c.2]
    ring
  have hle : #(a.1 ∪ b.1 ∪ c.1) ≤ Fintype.card (Fin (2 * k + 1)) := Finset.card_le_univ _
  rw [hcard, Fintype.card_fin] at hle
  omega

/-- Closed `3`-walk count on the Kneser graph `K(2k + 1, k)` for `2 ≤ k`:
`w₃^{cl}(K(2k + 1, k)_S) = S.card * (3 * k + 4)`. -/
theorem selfLoopClosedWalkCount_kneserGraph_three {k : ℕ} (hk : 2 ≤ k)
    (S : Finset {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    selfLoopClosedWalkCount (kneserGraph (Fin (2 * k + 1)) k) S 3 = S.card * (3 * k + 4) := by
  have htri : (kneserGraph (Fin (2 * k + 1)) k).triangleCount = 0 :=
    (triangleCount_eq_zero_iff _).mpr (cliqueFree_three_kneserGraph hk)
  have hdeg : ∀ s ∈ S, (kneserGraph (Fin (2 * k + 1)) k).degree s = k + 1 := fun s _ ↦
    degree_kneserGraph_two_mul_add_one (by omega) s
  rw [selfLoopClosedWalkCount_three, htri, mul_zero, add_zero, Finset.sum_congr rfl hdeg,
    Finset.sum_const, smul_eq_mul]
  ring

private def petersenToKneserFun :
    Fin 5 × Bool → {s : Finset (Fin 5) // s.card = 2}
  | (i, false) => ⟨{i, i + 2}, by fin_cases i <;> decide⟩
  | (i, true) => ⟨{i + 3, i + 4}, by fin_cases i <;> decide⟩

private def kneserToPetersenFun (s : {s : Finset (Fin 5) // s.card = 2}) : Fin 5 × Bool :=
  if (0 : Fin 5) ∈ s.1 ∧ (2 : Fin 5) ∈ s.1 then (0, false)
  else if (1 : Fin 5) ∈ s.1 ∧ (3 : Fin 5) ∈ s.1 then (1, false)
  else if (2 : Fin 5) ∈ s.1 ∧ (4 : Fin 5) ∈ s.1 then (2, false)
  else if (3 : Fin 5) ∈ s.1 ∧ (0 : Fin 5) ∈ s.1 then (3, false)
  else if (4 : Fin 5) ∈ s.1 ∧ (1 : Fin 5) ∈ s.1 then (4, false)
  else if (3 : Fin 5) ∈ s.1 ∧ (4 : Fin 5) ∈ s.1 then (0, true)
  else if (4 : Fin 5) ∈ s.1 ∧ (0 : Fin 5) ∈ s.1 then (1, true)
  else if (0 : Fin 5) ∈ s.1 ∧ (1 : Fin 5) ∈ s.1 then (2, true)
  else if (1 : Fin 5) ∈ s.1 ∧ (2 : Fin 5) ∈ s.1 then (3, true)
  else (4, true)

/-- Explicit graph isomorphism `petersenGraph ≃g kneserGraph (Fin 5) 2` identifying the Petersen
graph on `Fin 5 × Bool` with the Kneser graph `K(5, 2)`. -/
def petersenIsoKneserFiveTwo : petersenGraph ≃g kneserGraph (Fin 5) 2 where
  toFun := petersenToKneserFun
  invFun := kneserToPetersenFun
  left_inv x := by rcases x with ⟨i, b⟩; fin_cases i <;> cases b <;> decide
  right_inv := by
    intro s
    exact (by decide : ∀ s : {s : Finset (Fin 5) // s.card = 2},
      petersenToKneserFun (kneserToPetersenFun s) = s) s
  map_rel_iff' := by
    intro x y
    exact (by decide : ∀ x y : Fin 5 × Bool,
      (kneserGraph (Fin 5) 2).Adj (petersenToKneserFun x) (petersenToKneserFun y) ↔
        petersenGraph.Adj x y) x y

/-- Closed `3`-walk count on the Petersen graph: `w₃^{cl}((PG)_S) = 10 * S.card`. -/
theorem selfLoopClosedWalkCount_petersenGraph_three (S : Finset (Fin 5 × Bool)) :
    selfLoopClosedWalkCount petersenGraph S 3 = 10 * S.card := by
  rw [selfLoopClosedWalkCount_iso_eq petersenIsoKneserFiveTwo S 3,
    selfLoopClosedWalkCount_kneserGraph_three (k := 2) (by decide), Finset.card_map]
  ring

/-- Concrete singleton-loop witness on the Petersen graph: `w₃^{cl}((PG)_{(0, false)}) = 10`. -/
theorem selfLoopClosedWalkCount_petersenGraph_singleton_three :
    selfLoopClosedWalkCount petersenGraph {(0, false)} 3 = 10 := by
  rw [selfLoopClosedWalkCount_petersenGraph_three, Finset.card_singleton]

end KneserAndPetersenExample

/-! ### 5. Triangle-Free Mantel Upper Bound and Sharpness -/

section MantelBoundExample

/-- Upper bound for closed `3`-walks on any triangle-free self-loop graph `G_S`:
`(w₃^{cl}(G_S) : ℝ) ≤ (3 / 2) * n^2 + n`. -/
theorem selfLoopClosedWalkCount_three_le_of_cliqueFree_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (hG : G.CliqueFree 3) :
    (selfLoopClosedWalkCount G S 3 : ℝ) ≤
      (3 / 2 : ℝ) * (Fintype.card V : ℝ) ^ 2 + (Fintype.card V : ℝ) := by
  classical
  have htri : G.triangleCount = 0 := (triangleCount_eq_zero_iff G).mpr hG
  have hdeg : ∑ v ∈ S, G.degree v ≤ 2 * #G.edgeFinset := by
    calc ∑ v ∈ S, G.degree v ≤ ∑ v : V, G.degree v :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  have hcard : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hnat : selfLoopClosedWalkCount G S 3 ≤ 6 * #G.edgeFinset + Fintype.card V := by
    rw [selfLoopClosedWalkCount_three, htri]
    omega
  have hmantel : 4 * #G.edgeFinset ≤ Fintype.card V ^ 2 := by
    have hm := mantel_card_edgeFinset_le G hG
    omega
  have hnat_r : (selfLoopClosedWalkCount G S 3 : ℝ) ≤
      6 * (#G.edgeFinset : ℝ) + (Fintype.card V : ℝ) := by exact_mod_cast hnat
  have hmantel_r : 4 * (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast hmantel
  linarith

/-- Two-sided bounds for closed `3`-walks on any triangle-free self-loop graph `G_S`:
`0 ≤ (w₃^{cl}(G_S) : ℝ) ≤ (3 / 2) * n^2 + n`. -/
theorem selfLoopClosedWalkCount_three_bounds_of_cliqueFree_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (hG : G.CliqueFree 3) :
    (0 : ℝ) ≤ (selfLoopClosedWalkCount G S 3 : ℝ) ∧
      (selfLoopClosedWalkCount G S 3 : ℝ) ≤
        (3 / 2 : ℝ) * (Fintype.card V : ℝ) ^ 2 + (Fintype.card V : ℝ) :=
  ⟨Nat.cast_nonneg _, selfLoopClosedWalkCount_three_le_of_cliqueFree_three G S hG⟩

/-- Left equality sharpness of the triangle-free bound: when `G` is triangle-free and `S = ∅`,
`w₃^{cl}(G_∅) = 0`. -/
theorem selfLoopClosedWalkCount_three_empty_of_cliqueFree_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    selfLoopClosedWalkCount G ∅ 3 = 0 := by
  classical
  rw [selfLoopClosedWalkCount_three_empty, (triangleCount_eq_zero_iff G).mpr hG, mul_zero]

/-- Right equality sharpness of the triangle-free Mantel bound for even order `n = 2 * k`:
the full-loop balanced complete bipartite graph `(K_{k,k})_{univ}` attains `(3 / 2) * n^2 + n`. -/
theorem selfLoopClosedWalkCount_completeBipartiteGraph_three_univ (k : ℕ) :
    (selfLoopClosedWalkCount (completeBipartiteGraph (Fin k) (Fin k)) Finset.univ 3 : ℝ) =
      (3 / 2 : ℝ) * ((2 * k : ℕ) : ℝ) ^ 2 + ((2 * k : ℕ) : ℝ) := by
  rw [selfLoopClosedWalkCount_completeBipartiteGraph_three]
  have hpreL : ((Finset.univ : Finset (Fin k ⊕ Fin k)).preimage
      Sum.inl Sum.inl_injective.injOn) = Finset.univ := by ext; simp
  have hpreR : ((Finset.univ : Finset (Fin k ⊕ Fin k)).preimage
      Sum.inr Sum.inr_injective.injOn) = Finset.univ := by ext; simp
  rw [hpreL, hpreR, Finset.card_univ, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    two_mul]
  push_cast; ring

end MantelBoundExample

/-! ### 6. Cycle Self-Loop Graphs $(C_n)_S$ -/

section CycleGraphExample

private lemma cycleGraph_adj_iff_val {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val + 1 = n) ∨ (v.val = 0 ∧ u.val + 1 = n) := by
  rw [cycleGraph_adj']
  have hsub_val : ∀ a b : Fin n, (a - b).val = 1 ↔
      a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val + 1 = n) := fun a b ↦ by
    rcases le_or_gt b a with hle | hlt
    · rw [Fin.sub_val_of_le hle]; omega
    · rw [Fin.coe_sub_iff_lt.mpr hlt]; omega
  rw [hsub_val u v, hsub_val v u]
  omega

/-- For `4 ≤ n`, the cycle graph `cycleGraph n` is triangle-free. -/
theorem cliqueFree_three_cycleGraph {n : ℕ} (hn : 4 ≤ n) : (cycleGraph n).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, hseq⟩ := Finset.card_eq_three.mp hs.card_eq
  subst hseq
  have h1 := (cycleGraph_adj_iff_val (by omega)).mp (hs.isClique (by simp) (by simp) hab)
  have h2 := (cycleGraph_adj_iff_val (by omega)).mp (hs.isClique (by simp) (by simp) hac)
  have h3 := (cycleGraph_adj_iff_val (by omega)).mp (hs.isClique (by simp) (by simp) hbc)
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  omega

/-- The `3`-cycle `cycleGraph 3` has `triangleCount = 1`. -/
theorem triangleCount_cycleGraph_three : (cycleGraph 3).triangleCount = 1 := by
  rw [triangleCount_def]
  decide

/-- Closed `3`-walk count on `(C₃)_S`: `w₃^{cl}((C₃)_S) = 7 * S.card + 6`. -/
theorem selfLoopClosedWalkCount_cycleGraph_three_eq_three (S : Finset (Fin 3)) :
    selfLoopClosedWalkCount (cycleGraph 3) S 3 = 7 * S.card + 6 := by
  have hdeg : ∀ v ∈ S, (cycleGraph 3).degree v = 2 := fun _ _ ↦ cycleGraph_degree_three_le
  rw [selfLoopClosedWalkCount_three, triangleCount_cycleGraph_three, Finset.sum_congr rfl hdeg,
    Finset.sum_const, smul_eq_mul]
  ring

/-- Closed `3`-walk count on `(C_n)_S` for `4 ≤ n`: `w₃^{cl}((C_n)_S) = 7 * S.card`. -/
theorem selfLoopClosedWalkCount_cycleGraph_three_of_four_le {n : ℕ} (hn : 4 ≤ n)
    (S : Finset (Fin n)) :
    selfLoopClosedWalkCount (cycleGraph n) S 3 = 7 * S.card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have htri : (cycleGraph (m + 3)).triangleCount = 0 :=
    (triangleCount_eq_zero_iff _).mpr (cliqueFree_three_cycleGraph hn)
  have hdeg : ∀ v ∈ S, (cycleGraph (m + 3)).degree v = 2 := fun _ _ ↦ cycleGraph_degree_three_le
  rw [selfLoopClosedWalkCount_three, htri, mul_zero, add_zero, Finset.sum_congr rfl hdeg,
    Finset.sum_const, smul_eq_mul]
  ring

end CycleGraphExample

/-! ### 7. Wheel Self-Loop Graphs $(W_n)_S$ and $W_4$ Discrepancy -/

section WheelGraphExample

/-- Degree of the central hub `none` in `wheelGraph m` equals `m`. -/
theorem degree_wheelGraph_none (m : ℕ) : (wheelGraph m).degree none = m := by
  have hset : (wheelGraph m).neighborFinset none = Finset.univ.image some := by
    ext x; cases x <;> simp
  rw [← (wheelGraph m).card_neighborFinset_eq_degree, hset,
    Finset.card_image_of_injective _ (fun _ _ ↦ Option.some.inj), Finset.card_univ,
    Fintype.card_fin]

/-- For `3 ≤ m`, every rim vertex `some i` of `wheelGraph m` has degree `3`. -/
theorem degree_wheelGraph_some {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (wheelGraph m).degree (some i) = 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have hset : (wheelGraph (k + 3)).neighborFinset (some i) =
      insert none (((cycleGraph (k + 3)).neighborFinset i).image some) := by
    ext x; cases x <;> simp
  have hnot : none ∉ (((cycleGraph (k + 3)).neighborFinset i).image some) := by simp
  rw [← (wheelGraph (k + 3)).card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (fun _ _ ↦ Option.some.inj),
    (cycleGraph (k + 3)).card_neighborFinset_eq_degree, cycleGraph_degree_three_le]

/-- For `4 ≤ n`, the wheel graph `wheelGraph (n - 1)` of order `n` has `2 * (n - 1)` edges. -/
theorem card_edgeFinset_wheelGraph {n : ℕ} (hn : 4 ≤ n) :
    #(wheelGraph (n - 1)).edgeFinset = 2 * (n - 1) := by
  have hsum := (wheelGraph (n - 1)).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_option, degree_wheelGraph_none] at hsum
  have hrim : ∀ i : Fin (n - 1), (wheelGraph (n - 1)).degree (some i) = 3 :=
    degree_wheelGraph_some (by omega)
  simp only [hrim, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

private lemma card_edgeFinset_cycleGraph_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    #(cycleGraph m).edgeFinset = m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have hsum := (cycleGraph (k + 3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  omega

/-- For `5 ≤ n`, the wheel graph `wheelGraph (n - 1)` of order `n` has `n - 1` triangles. -/
theorem triangleCount_wheelGraph {n : ℕ} (hn : 5 ≤ n) :
    (wheelGraph (n - 1)).triangleCount = n - 1 := by
  classical
  set m := n - 1
  have hm4 : 4 ≤ m := by omega
  have hcf := cliqueFree_three_cycleGraph hm4
  have hnone : ∀ t ∈ (wheelGraph m).cliqueFinset 3, (none : Option (Fin m)) ∈ t := by
    intro t ht
    rw [mem_cliqueFinset_iff] at ht
    by_contra hnot
    let t' := t.preimage Option.some (Option.some_injective _).injOn
    have hcard' : t'.card = 3 := by
      have himg : t'.image Option.some = t := by
        ext x
        simp only [Finset.mem_image, t', Finset.mem_preimage]
        exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hx ↦ by
          cases x with
          | none => exact absurd hx hnot
          | some i => exact ⟨i, hx, rfl⟩⟩
      have hinj := Finset.card_image_of_injOn (s := t') (f := Option.some)
        (Option.some_injective _).injOn
      rw [himg, ht.card_eq] at hinj
      exact hinj.symm
    refine hcf t' ⟨fun i hi j hj hij ↦ ?_, hcard'⟩
    rw [← wheelGraph_adj_some_some m i j]
    exact ht.isClique (Finset.mem_preimage.mp hi) (Finset.mem_preimage.mp hj)
      (fun h ↦ hij (Option.some.inj h))
  have htri : (wheelGraph m).triangleCount = (wheelGraph m).vertexCliqueCount 3 none := by
    rw [triangleCount_def, vertexCliqueCount_def]
    congr 1
    exact (Finset.filter_eq_self.mpr hnone).symm
  let e : cycleGraph m ≃g (wheelGraph m).induce ((wheelGraph m).neighborSet none) :=
    { toFun := fun i ↦ ⟨some i, wheelGraph_adj_none_some m i⟩
      invFun := fun x ↦ match x with
        | ⟨none, hx⟩ => False.elim hx
        | ⟨some i, _⟩ => i
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by rcases x with ⟨_ | i, hx⟩ <;> [exact False.elim hx; rfl]
      map_rel_iff' := Iff.rfl }
  rw [htri, (wheelGraph m).vertexCliqueCount_three_eq_card_edgeFinset_induce none,
    ← e.card_edgeFinset_eq, card_edgeFinset_cycleGraph_of_three_le (by omega)]

/-- Closed `3`-walk count on `(W_n)_S` for `5 ≤ n` when the hub `none` has a loop (`none ∈ S`):
`w₃^{cl}((W_n)_S) = 10 * S.card + 9 * (n - 2)`. -/
theorem selfLoopClosedWalkCount_wheelGraph_three_of_mem {n : ℕ} (hn : 5 ≤ n)
    {S : Finset (Option (Fin (n - 1)))} (h0 : none ∈ S) :
    selfLoopClosedWalkCount (wheelGraph (n - 1)) S 3 = 10 * S.card + 9 * (n - 2) := by
  have hsum_deg : ∑ v ∈ S, (wheelGraph (n - 1)).degree v = (n - 1) + 3 * (S.card - 1) := by
    rw [← Finset.add_sum_erase S (fun v ↦ (wheelGraph (n - 1)).degree v) h0,
      degree_wheelGraph_none]
    have hrim : ∀ v ∈ S.erase none, (wheelGraph (n - 1)).degree v = 3 := fun v hv ↦ by
      cases v with
      | none => exact absurd rfl (Finset.mem_erase.mp hv).1
      | some i => exact degree_wheelGraph_some (by omega) i
    rw [Finset.sum_congr rfl hrim, Finset.sum_const, Finset.card_erase_of_mem h0, smul_eq_mul,
      mul_comm]
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨none, h0⟩
  rw [selfLoopClosedWalkCount_three, hsum_deg, triangleCount_wheelGraph hn]
  omega

/-- Closed `3`-walk count on `(W_n)_S` for `5 ≤ n` when the hub `none` has no loop (`none ∉ S`):
`w₃^{cl}((W_n)_S) = 10 * S.card + 6 * (n - 1)`. -/
theorem selfLoopClosedWalkCount_wheelGraph_three_of_notMem {n : ℕ} (hn : 5 ≤ n)
    {S : Finset (Option (Fin (n - 1)))} (h0 : none ∉ S) :
    selfLoopClosedWalkCount (wheelGraph (n - 1)) S 3 = 10 * S.card + 6 * (n - 1) := by
  have hsum_deg : ∑ v ∈ S, (wheelGraph (n - 1)).degree v = 3 * S.card := by
    have hrim : ∀ v ∈ S, (wheelGraph (n - 1)).degree v = 3 := fun v hv ↦ by
      cases v with
      | none => exact absurd hv h0
      | some i => exact degree_wheelGraph_some (by omega) i
    rw [Finset.sum_congr rfl hrim, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [selfLoopClosedWalkCount_three, hsum_deg, triangleCount_wheelGraph hn]
  omega

/-- At `n = 4`, `wheelGraph 3 ≃g K_4` has `4` triangles (not `4 - 1 = 3`). -/
theorem triangleCount_wheelGraph_three : (wheelGraph 3).triangleCount = 4 := by
  rw [triangleCount_congr wheelGraphThreeIsoFinFour, triangleCount_top_fin]
  decide

/-- Discrepancy witness for `W_4 = wheelGraph 3` showing that `5 ≤ n` is sharp:
`triangleCount = 4 ≠ 3`, and for both `S = {none}` and `S = {some 0}` we have
`w₃^{cl}((W_4)_S) = 34 ≠ 28`. -/
theorem wheelGraph_three_discrepancy_witness :
    (wheelGraph 3).triangleCount = 4 ∧
      (wheelGraph 3).triangleCount ≠ 4 - 1 ∧
      selfLoopClosedWalkCount (wheelGraph 3) {none} 3 = 34 ∧
      selfLoopClosedWalkCount (wheelGraph 3) {none} 3 ≠ 28 ∧
      selfLoopClosedWalkCount (wheelGraph 3) {some 0} 3 = 34 ∧
      selfLoopClosedWalkCount (wheelGraph 3) {some 0} 3 ≠ 28 := by
  have hnone : selfLoopClosedWalkCount (wheelGraph 3) {none} 3 = 34 := by
    rw [selfLoopClosedWalkCount_three, Finset.sum_singleton, degree_wheelGraph_none,
      triangleCount_wheelGraph_three, Finset.card_singleton]
  have hsome : selfLoopClosedWalkCount (wheelGraph 3) {some 0} 3 = 34 := by
    rw [selfLoopClosedWalkCount_three, Finset.sum_singleton,
      degree_wheelGraph_some (by decide) 0, triangleCount_wheelGraph_three, Finset.card_singleton]
  exact ⟨triangleCount_wheelGraph_three, by rw [triangleCount_wheelGraph_three]; decide,
    hnone, by rw [hnone]; decide, hsome, by rw [hsome]; decide⟩

end WheelGraphExample

/-! ### 8. Order-$2n$, Size-$(n^2 + 1)$ Bounds and Counterexample -/

section RademacherAndCounterexample

/-- Rademacher lower bound for closed `3`-walks: if `G` has order `2 * n` and at least `n^2 + 1`
edges, then `3 * ∑ v ∈ S, G.degree v + 6 * n + S.card ≤ selfLoopClosedWalkCount G S 3`. -/
theorem selfLoopClosedWalkCount_three_ge_of_rademacher {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] (n : ℕ)
    (hcard : Fintype.card V = 2 * n) (hedge : n ^ 2 + 1 ≤ #G.edgeFinset) :
    3 * ∑ v ∈ S, G.degree v + 6 * n + S.card ≤ selfLoopClosedWalkCount G S 3 := by
  classical
  have hrad : Fintype.card V / 2 ≤ #(G.cliqueFinset 3) := by
    refine rademacher_triangle_count G ?_
    rw [hcard, show (2 * n) ^ 2 = n ^ 2 * 4 by ring, Nat.mul_div_cancel _ (by decide)]
    exact hedge
  have htri : n ≤ G.triangleCount := by
    rw [triangleCount_def]
    simpa [hcard] using hrad
  rw [selfLoopClosedWalkCount_three]
  omega

/-- Repaired upper bound for closed `3`-walks on a graph with `n^2 + 1` edges under the additional
hypothesis `G.triangleCount ≤ n`. -/
theorem selfLoopClosedWalkCount_three_le_of_triangleCount_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] (n : ℕ)
    (hedge : #G.edgeFinset = n ^ 2 + 1) (htri : G.triangleCount ≤ n) :
    selfLoopClosedWalkCount G S 3 ≤ 6 * (n ^ 2 + n + 1) + S.card := by
  have hdeg_le : ∑ v ∈ S, G.degree v ≤ 2 * #G.edgeFinset := by
    calc ∑ v ∈ S, G.degree v ≤ ∑ v : V, G.degree v :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  rw [selfLoopClosedWalkCount_three, hedge] at *
  omega

private def ex211CounterexampleGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧
    ((u.val < 5 ∧ v.val < 5 ∧ s(u.val, v.val) ≠ s(3, 4)) ∨ s(u.val, v.val) = s(0, 5))
  symm.symm u v h := by
    rw [Sym2.eq_swap (a := v.val) (b := u.val)]
    exact ⟨h.1.symm, h.2.imp (fun ⟨hu, hv, hne⟩ ↦ ⟨hv, hu, hne⟩) id⟩
  loopless.irrefl _ h := h.1 rfl

private instance instDecidableRelEx211CounterexampleGraphAdj :
    DecidableRel ex211CounterexampleGraph.Adj := fun u v ↦
  inferInstanceAs <| Decidable (u ≠ v ∧
    ((u.val < 5 ∧ v.val < 5 ∧ s(u.val, v.val) ≠ s(3, 4)) ∨ s(u.val, v.val) = s(0, 5)))

/-- Connected `6`-vertex counterexample (`n = 3`) to the unguarded `6(n^2 + n + 1) + σ` upper bound
for graphs of order `2n` and size `n^2 + 1`: `K_5 - edge(3, 4)` on `{0..4}` with bridge `(0, 5)`
and `S = Finset.univ` has `10 = 3^2 + 1` edges, `7 > 3` triangles, and
`w₃^{cl}(G_S) = 108 > 84 = 6 * (3^2 + 3 + 1) + 6`. -/
theorem exists_counterexample_ex2_11_fin_six :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj) (S : Finset (Fin 6)),
      G.Connected ∧
      Fintype.card (Fin 6) = 2 * 3 ∧
      #G.edgeFinset = 3 ^ 2 + 1 ∧
      G.triangleCount = 7 ∧
      3 < G.triangleCount ∧
      selfLoopClosedWalkCount G S 3 = 108 ∧
      6 * (3 ^ 2 + 3 + 1) + S.card < selfLoopClosedWalkCount G S 3 := by
  have hconn : ex211CounterexampleGraph.Connected := by
    have h0 : ∀ v : Fin 6, ex211CounterexampleGraph.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact Reachable.refl 0
      all_goals exact Adj.reachable (by decide)
    exact ⟨fun x y ↦ (h0 x).symm.trans (h0 y)⟩
  have hedges : #ex211CounterexampleGraph.edgeFinset = 10 := by decide
  have htri : ex211CounterexampleGraph.triangleCount = 7 := by
    rw [triangleCount_def]
    decide
  have hdeg : ∑ v : Fin 6, ex211CounterexampleGraph.degree v = 20 := by
    rw [ex211CounterexampleGraph.sum_degrees_eq_twice_card_edges, hedges]
  have hwalk : selfLoopClosedWalkCount ex211CounterexampleGraph Finset.univ 3 = 108 := by
    rw [selfLoopClosedWalkCount_three, hdeg, htri, Finset.card_univ, Fintype.card_fin]
  refine ⟨ex211CounterexampleGraph, instDecidableRelEx211CounterexampleGraphAdj, Finset.univ,
    hconn, rfl, hedges, htri, by omega, hwalk, ?_⟩
  rw [hwalk, Finset.card_univ, Fintype.card_fin]
  decide

end RademacherAndCounterexample

end Papers.arxiv_2509_17035
