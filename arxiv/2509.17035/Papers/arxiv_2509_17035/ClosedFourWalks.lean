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

public import Papers.arxiv_2509_17035.SubgraphLoopCounts

import PaperLib.Combinatorics.SpectralGraph.FourCycleTrace

/-!
# Closed Four-Walks on Self-Loop Graphs, Bipartite Graphs, and Complete Graphs

Formalization of Section 2.3 (Theorem 2.12, Corollary 2.13, Remark 2.14, and Examples 2.15, 2.16,
and 2.20) of `arXiv:2509.17035` (`v9-FINAL_21Sept_.tex`, dated `2025-09-21`, *Closed Walks Of Low
Dimension And Twisted Moments On Self-Loop Graphs* by Johnny Lim): the general closed $4$-walk
formula $w_4^{cl}(G_S)$ and fourth spectral moment $\mathsf{M}_4(G_S)$, the Gutman–Das
simple-graph form, and specializations to $(K_4)_S$, $(K_{a,b})_S$, and $K_n$.

## Main declarations

- **General closed $4$-walk and fourth spectral moment**: `selfLoopClosedWalkCount_four`,
  `selfLoopClosedWalkCount_four_real`, `selfLoopClosedWalkCount_four_empty`,
  `selfLoopClosedWalkCount_four_empty_real`, `selfLoopSpectralMoment_four`,
  `selfLoopClosedWalkCount_four_empty_eq_cycleCount`.
- **$(K_4)_S$ and $(K_{a,b})_S$**: `selfLoopClosedWalkCount_top_fin_four_card_three`,
  `selfLoopClosedWalkCount_top_fin_four_zero_one_two`, `fourCliqueCount_completeBipartiteGraph`,
  `nonCliqueFourCycleCount_completeBipartiteGraph`,
  `nonCliqueFourCycleCount_completeBipartiteGraph_real`, `degree_completeBipartiteGraph`,
  `card_edgeFinset_and_sum_sq_completeBipartiteGraph`,
  `selfLoopClosedWalkCount_completeBipartiteGraph_four_empty`,
  `selfLoopClosedWalkCount_completeBipartiteGraph_four`.
- **Complete graphs $K_n$**: `cycleCount_four_top_fin`, `cycleCount_four_top_fin_real`,
  `selfLoopClosedWalkCount_top_four_empty_nat`, `selfLoopClosedWalkCount_top_four_empty`.

## Source correspondence

Corresponds to Section 2.3 of `v9-FINAL_21Sept_.tex`:
- `\label{closed4GS}` (Theorem 2.12, generalized without `Connected`, `2 ≤ n`, `1 ≤ m`):
  `selfLoopClosedWalkCount_four`, `selfLoopClosedWalkCount_four_real`.
- `\label{closed4G}` (Corollary 2.13, generalized without `Connected`, `2 ≤ n`, `1 ≤ m`):
  `selfLoopClosedWalkCount_four_empty`, `selfLoopClosedWalkCount_four_empty_real`.
- `\label{eq:closed4GGut}` (Remark 2.14): `selfLoopSpectralMoment_four`,
  `selfLoopClosedWalkCount_four_empty_eq_cycleCount`.
- Example 2.15 (`(K_4)_S`, `|S| = 3`): `selfLoopClosedWalkCount_top_fin_four_card_three`,
  `selfLoopClosedWalkCount_top_fin_four_zero_one_two`.
- `\label{expKmn}` (Example 2.16, generalized to all `a, b : ℕ`):
  `fourCliqueCount_completeBipartiteGraph`, `nonCliqueFourCycleCount_completeBipartiteGraph`,
  `nonCliqueFourCycleCount_completeBipartiteGraph_real`,
  `selfLoopClosedWalkCount_completeBipartiteGraph_four_empty`,
  `selfLoopClosedWalkCount_completeBipartiteGraph_four`.
- Example 2.20 (`K_n`, `4 ≤ n`): `cycleCount_four_top_fin`, `cycleCount_four_top_fin_real`,
  `selfLoopClosedWalkCount_top_four_empty_nat`, `selfLoopClosedWalkCount_top_four_empty`.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2509_17035

open SimpleGraph

/-! ### 1. General Closed Four-Walk and Fourth Spectral Moment Formulas -/

section GeneralClosedFourWalks

private lemma trace_adjMatrix_pow_four_nat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℕ ^ 4).trace = 2 * (∑ v : V, G.degree v ^ 2 - #G.edgeFinset) +
      8 * (nonCliqueFourCycleCount G + 3 * fourCliqueCount G) := by
  have hmap : (G.adjMatrix ℕ).map (Nat.castRingHom ℝ) = G.adjMatrix ℝ := by
    ext u v
    by_cases huv : G.Adj u v <;> simp [huv, adjMatrix_apply]
  have htr : ((G.adjMatrix ℕ ^ 4).trace : ℝ) = (G.adjMatrix ℝ ^ 4).trace := by
    have hpow : G.adjMatrix ℝ ^ 4 = (G.adjMatrix ℕ ^ 4).map (Nat.castRingHom ℝ) := by
      rw [← hmap, ← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
    rw [hpow, Matrix.trace, Matrix.trace, Nat.cast_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by simp
  have hreal := G.trace_adjMatrix_pow_four_eq_add_sum_sq_degree_sub
  rw [cycleCount_four_eq_nonCliqueFourCycleCount_add_three_mul_fourCliqueCount G] at hreal
  exact_mod_cast (show ((G.adjMatrix ℕ ^ 4).trace : ℝ) =
      ((2 * (∑ v : V, G.degree v ^ 2 - #G.edgeFinset) +
        8 * (nonCliqueFourCycleCount G + 3 * fourCliqueCount G) : ℕ) : ℝ) by
    rw [htr, hreal]
    push_cast [Nat.cast_sub (card_edgeFinset_le_sum_sq_degree G)]
    ring)

private lemma trace_add_diagonal_pow_four {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℕ) (S : Finset V)
    (htrAD : (A * Matrix.diagonal fun v : V ↦ if v ∈ S then 1 else 0).trace = 0) :
    ((A + Matrix.diagonal fun v : V ↦ if v ∈ S then 1 else 0) ^ 4).trace =
      (A ^ 4).trace + 4 * (A ^ 3 * Matrix.diagonal fun v : V ↦ if v ∈ S then 1 else 0).trace +
        4 * (A ^ 2 * Matrix.diagonal fun v : V ↦ if v ∈ S then 1 else 0).trace +
        2 * ((A * Matrix.diagonal fun v : V ↦ if v ∈ S then 1 else 0) *
          (A * Matrix.diagonal fun v : V ↦ if v ∈ S then 1 else 0)).trace +
        (Matrix.diagonal fun v : V ↦ if v ∈ S then 1 else 0).trace := by
  set D : Matrix V V ℕ := Matrix.diagonal fun v ↦ if v ∈ S then 1 else 0
  have hD2 : D * D = D := by
    ext u v
    by_cases huv : u = v
    · subst huv
      by_cases hu : u ∈ S <;> simp [D, hu]
    · simp [D, huv]
  have hsq : (A + D) ^ 2 = A ^ 2 + A * D + D * A + D := by
    rw [sq, add_mul, mul_add, mul_add, ← sq, hD2]
    abel
  conv_lhs => rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hsq]
  simp only [add_mul, mul_add, Matrix.trace_add]
  have h31 : (A ^ 2 * (A * D)).trace = (A ^ 3 * D).trace := by rw [← mul_assoc, ← pow_succ]
  have h32 : (A * D * A ^ 2).trace = (A ^ 3 * D).trace := by
    rw [Matrix.trace_mul_comm (A * D) (A ^ 2), h31]
  have h33 : (D * A * A ^ 2).trace = (A ^ 3 * D).trace := by
    rw [mul_assoc, Matrix.trace_mul_comm D (A * A ^ 2), ← pow_succ']
  have h34 : (A ^ 2 * (D * A)).trace = (A ^ 3 * D).trace := by
    rw [← mul_assoc, Matrix.trace_mul_comm (A ^ 2 * D) A, ← mul_assoc, ← pow_succ']
  have h21 : (A * D * (D * A)).trace = (A ^ 2 * D).trace := by
    rw [mul_assoc A D (D * A), ← mul_assoc D D A, hD2,
      Matrix.trace_mul_comm A (D * A), mul_assoc D A A, ← sq, Matrix.trace_mul_comm D (A ^ 2)]
  have h23 : (D * A * (A * D)).trace = (A ^ 2 * D).trace := by
    rw [mul_assoc D A (A * D), ← mul_assoc A A D, ← sq,
      Matrix.trace_mul_comm D (A ^ 2 * D), mul_assoc (A ^ 2) D D, hD2]
  have hADAD : (D * A * (D * A)).trace = (A * D * (A * D)).trace := by
    rw [mul_assoc D A (D * A), Matrix.trace_mul_comm D (A * (D * A)), ← mul_assoc A D A,
      mul_assoc (A * D) A D]
  have hz1 : (A * D * D).trace = 0 := by rw [mul_assoc, hD2, htrAD]
  have hz2 : (D * A * D).trace = 0 := by
    rw [mul_assoc, Matrix.trace_mul_comm D (A * D), mul_assoc, hD2, htrAD]
  have hz3 : (D * (A * D)).trace = 0 := by
    rw [Matrix.trace_mul_comm D (A * D), mul_assoc, hD2, htrAD]
  have hz4 : (D * (D * A)).trace = 0 := by
    rw [← mul_assoc, hD2, Matrix.trace_mul_comm D A, htrAD]
  rw [show (A ^ 2 * A ^ 2).trace = (A ^ 4).trace from by rw [← pow_add], h31, h32, h33, h34, h21,
    h23, hADAD, hz1, hz2, hz3, hz4, Matrix.trace_mul_comm D (A ^ 2), hD2]
  omega

/-- **Closed $4$-walk count on a self-loop graph (`ℕ` form)**. -/
theorem selfLoopClosedWalkCount_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    selfLoopClosedWalkCount G S 4 =
      S.card + 2 * (∑ v : V, G.degree v ^ 2 - #G.edgeFinset) +
        (6 * ∑ v ∈ S, G.degree v - 2 * ∑ v ∈ S, loopCrossDeg G S v) +
        8 * (loopTriangleCount G S 1 + 2 * loopTriangleCount G S 2 +
          3 * loopTriangleCount G S 3 + nonCliqueFourCycleCount G + 3 * fourCliqueCount G) := by
  have htr := trace_selfLoopAdjMatrix_pow_eq_selfLoopClosedWalkCount G S ℕ 4
  simp only [Nat.cast_id] at htr
  set A : Matrix V V ℕ := G.adjMatrix ℕ
  set D : Matrix V V ℕ := Matrix.diagonal fun v ↦ if v ∈ S then 1 else 0
  have htrAD : (A * D).trace = 0 := by
    simp [Matrix.trace, A, D, Matrix.mul_diagonal, adjMatrix_apply]
  have hexp := trace_add_diagonal_pow_four A S htrAD
  rw [← selfLoopAdjMatrix_eq_adjMatrix_add_diagonal G S ℕ, htr] at hexp
  have htrA3D : (A ^ 3 * D).trace = 2 * (loopTriangleCount G S 1 +
      2 * loopTriangleCount G S 2 + 3 * loopTriangleCount G S 3) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, D, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_congr rfl fun v _ ↦ adjMatrix_cube_diag_eq G v, ← Finset.mul_sum,
      sum_vertexCliqueCount_three_eq_loopTriangleCount G S]
  have htrA2D : (A ^ 2 * D).trace = ∑ v ∈ S, G.degree v := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, D, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun v _ ↦ G.adjMatrix_sq_apply_self v
  have hAD_entry : ∀ x y : V, (A * D) x y = if G.Adj x y ∧ y ∈ S then 1 else 0 := fun x y ↦ by
    simp only [A, D, Matrix.mul_diagonal, adjMatrix_apply]
    by_cases hy : y ∈ S <;> by_cases hxy : G.Adj x y <;> simp [hy, hxy]
  have htrAD2 : ((A * D) * (A * D)).trace = ∑ v ∈ S, loopSameDeg G S v := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hAD_entry]
    have hsplit : ∀ v : V,
        (∑ x : V, (if G.Adj v x ∧ x ∈ S then 1 else 0) * if G.Adj x v ∧ v ∈ S then 1 else 0) =
          if v ∈ S then loopSameDeg G S v else 0 := fun v ↦ by
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte, loopSameDeg_of_mem hv, G.neighborFinset_eq_filter,
          Finset.card_filter, Finset.sum_filter]
        exact Finset.sum_congr rfl fun w _ ↦ by
          by_cases hw : w ∈ S <;> by_cases hvw : G.Adj v w <;> simp [hw, hvw, G.adj_comm w v]
      · simp [hv]
    simp_rw [hsplit, Finset.sum_ite_mem, Finset.univ_inter]
  have htrD : D.trace = S.card := by simp [Matrix.trace, D]
  have hdeg_split : 4 * ∑ v ∈ S, G.degree v + 2 * ∑ v ∈ S, loopSameDeg G S v +
      2 * ∑ v ∈ S, loopCrossDeg G S v = 6 * ∑ v ∈ S, G.degree v := by
    have hsum : ∑ v ∈ S, loopCrossDeg G S v + ∑ v ∈ S, loopSameDeg G S v =
        ∑ v ∈ S, G.degree v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v hv ↦ loopCrossDeg_add_loopSameDeg_eq_degree hv
    omega
  have hle_cross : 2 * ∑ v ∈ S, loopCrossDeg G S v ≤ 6 * ∑ v ∈ S, G.degree v := by
    have h := sum_loopCrossDeg_mem_le_sum_degree G S
    omega
  rw [hexp, trace_adjMatrix_pow_four_nat G, htrA3D, htrA2D, htrAD2, htrD]
  omega

/-- **Closed $4$-walk count on a self-loop graph (`ℝ` form with first Zagreb index)**. -/
theorem selfLoopClosedWalkCount_four_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    (selfLoopClosedWalkCount G S 4 : ℝ) =
      (S.card : ℝ) + 2 * (G.firstZagrebIndex - (#G.edgeFinset : ℝ)) +
        6 * ∑ v ∈ S, (G.degree v : ℝ) - 2 * ∑ v ∈ S, (loopCrossDeg G S v : ℝ) +
        8 * ((loopTriangleCount G S 1 : ℝ) + 2 * (loopTriangleCount G S 2 : ℝ) +
          3 * (loopTriangleCount G S 3 : ℝ) + (nonCliqueFourCycleCount G : ℝ) +
          3 * (fourCliqueCount G : ℝ)) := by
  have hle2 : 2 * ∑ v ∈ S, loopCrossDeg G S v ≤ 6 * ∑ v ∈ S, G.degree v := by
    have h := sum_loopCrossDeg_mem_le_sum_degree G S
    omega
  have h := congrArg (Nat.cast : ℕ → ℝ) (selfLoopClosedWalkCount_four G S)
  push_cast [Nat.cast_sub (card_edgeFinset_le_sum_sq_degree G), Nat.cast_sub hle2] at h
  rw [h, sum_sq_degree_eq_firstZagrebIndex G]
  ring

/-- **Loopless closed $4$-walk count (`ℕ` form)**. -/
theorem selfLoopClosedWalkCount_four_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    selfLoopClosedWalkCount G ∅ 4 =
      2 * (∑ v : V, G.degree v ^ 2 - #G.edgeFinset) +
        8 * (nonCliqueFourCycleCount G + 3 * fourCliqueCount G) := by
  have h := selfLoopClosedWalkCount_four G ∅
  simp only [Finset.card_empty, Finset.sum_empty, mul_zero, Nat.sub_self, zero_add, add_zero,
    loopTriangleCount_empty_of_ne_zero G (by decide : (1 : ℕ) ≠ 0),
    loopTriangleCount_empty_of_ne_zero G (by decide : (2 : ℕ) ≠ 0),
    loopTriangleCount_empty_of_ne_zero G (by decide : (3 : ℕ) ≠ 0)] at h
  exact h

/-- **Loopless closed $4$-walk count (`ℝ` form with first Zagreb index)**. -/
theorem selfLoopClosedWalkCount_four_empty_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (selfLoopClosedWalkCount G ∅ 4 : ℝ) =
      2 * (G.firstZagrebIndex - (#G.edgeFinset : ℝ)) +
        8 * ((nonCliqueFourCycleCount G : ℝ) + 3 * (fourCliqueCount G : ℝ)) := by
  have h := selfLoopClosedWalkCount_four_real G ∅
  simp only [Finset.card_empty, Nat.cast_zero, zero_add, Finset.sum_empty, mul_zero, sub_zero,
    loopTriangleCount_empty_of_ne_zero G (by decide : (1 : ℕ) ≠ 0),
    loopTriangleCount_empty_of_ne_zero G (by decide : (2 : ℕ) ≠ 0),
    loopTriangleCount_empty_of_ne_zero G (by decide : (3 : ℕ) ≠ 0)] at h
  simpa using h

/-- **Fourth spectral moment of a self-loop graph**. -/
theorem selfLoopSpectralMoment_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    selfLoopSpectralMoment G S 4 =
      (S.card : ℝ) + 2 * (G.firstZagrebIndex - (#G.edgeFinset : ℝ)) +
        6 * ∑ v ∈ S, (G.degree v : ℝ) - 2 * ∑ v ∈ S, (loopCrossDeg G S v : ℝ) +
        8 * ((loopTriangleCount G S 1 : ℝ) + 2 * (loopTriangleCount G S 2 : ℝ) +
          3 * (loopTriangleCount G S 3 : ℝ) + (nonCliqueFourCycleCount G : ℝ) +
          3 * (fourCliqueCount G : ℝ)) := by
  rw [selfLoopSpectralMoment_eq_selfLoopClosedWalkCount G S 4, selfLoopClosedWalkCount_four_real]

/-- **Gutman–Das fourth moment form for simple graphs**:
`(w₄^{cl}(G) : ℝ) = 2 * (M₁(G) - |E(G)|) + 8 * c₄(G)`. -/
theorem selfLoopClosedWalkCount_four_empty_eq_cycleCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (selfLoopClosedWalkCount G ∅ 4 : ℝ) =
      2 * (G.firstZagrebIndex - (#G.edgeFinset : ℝ)) + 8 * (G.cycleCount 4 : ℝ) := by
  classical
  rw [selfLoopClosedWalkCount_four_empty_real,
    cycleCount_four_eq_nonCliqueFourCycleCount_add_three_mul_fourCliqueCount G]
  push_cast
  ring

end GeneralClosedFourWalks

/-! ### 2. Concrete $(K_4)_S$ Example with Three Loops -/

section TopFinFourExample

/-- On `K₄ = (⊤ : SimpleGraph (Fin 4))`, any `3`-element loop subset `S` yields
`w₄^{cl}((K₄)_S) = 207`. -/
theorem selfLoopClosedWalkCount_top_fin_four_card_three (S : Finset (Fin 4)) (hS : S.card = 3) :
    selfLoopClosedWalkCount (⊤ : SimpleGraph (Fin 4)) S 4 = 207 := by
  have hcomp : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin, hS]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcomp
  have hk_not : k ∉ S := (Finset.mem_sdiff.mp (hk ▸ Finset.mem_singleton_self k)).2
  let e : (⊤ : SimpleGraph (Fin 4)) ≃g (⊤ : SimpleGraph (Fin 4)) :=
    { toEquiv := Equiv.swap k 3, map_rel_iff' := by simp }
  have hmap : S.map e.toEquiv.toEmbedding = {0, 1, 2} := by
    have h3_not : (3 : Fin 4) ∉ S.map e.toEquiv.toEmbedding := by
      simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Equiv.toEmbedding_apply, not_exists,
        not_and]
      intro x hx hx3
      have hxk : x = k := e.toEquiv.injective (by simpa [e] using hx3)
      exact hk_not (hxk ▸ hx)
    refine Finset.eq_of_subset_of_card_le
      (fun y hy ↦ by fin_cases y <;> simp_all) (by rw [Finset.card_map, hS]; decide)
  rw [selfLoopClosedWalkCount_iso_eq e S 4, hmap]
  exact loopTriangleCount_and_walk_four_top_fin_four_three_loops.2.2.2

/-- Specialization of `selfLoopClosedWalkCount_top_fin_four_card_three` to `S = {0, 1, 2}`. -/
theorem selfLoopClosedWalkCount_top_fin_four_zero_one_two :
    selfLoopClosedWalkCount (⊤ : SimpleGraph (Fin 4)) {0, 1, 2} 4 = 207 :=
  selfLoopClosedWalkCount_top_fin_four_card_three {0, 1, 2} (by decide)

end TopFinFourExample

/-! ### 3. Complete Bipartite Self-Loop Graphs $(K_{a,b})_S$ -/

section CompleteBipartiteExample

private lemma cliqueFree_three_completeBipartiteGraph (α β : Type*) :
    (completeBipartiteGraph α β).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, hseq⟩ := Finset.card_eq_three.mp hs.card_eq
  subst hseq
  have h12 := hs.isClique (by simp) (by simp) huv
  have h13 := hs.isClique (by simp) (by simp) huw
  have h23 := hs.isClique (by simp) (by simp) hvw
  rcases u with _ | _ <;> rcases v with _ | _ <;> rcases w with _ | _ <;> simp at h12 h13 h23

/-- Every complete bipartite graph `completeBipartiteGraph α β` has `fourCliqueCount = 0`. -/
@[simp]
theorem fourCliqueCount_completeBipartiteGraph (α β : Type*) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableRel (completeBipartiteGraph α β).Adj] :
    fourCliqueCount (completeBipartiteGraph α β) = 0 := by
  rw [fourCliqueCount_def, Finset.card_eq_zero, cliqueFinset_eq_empty_iff]
  exact (cliqueFree_three_completeBipartiteGraph α β).mono (by decide : 3 ≤ 4)

/-- On `completeBipartiteGraph (Fin a) (Fin b)`, `nonCliqueFourCycleCount` equals
`a.choose 2 * b.choose 2`. -/
theorem nonCliqueFourCycleCount_completeBipartiteGraph (a b : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] :
    nonCliqueFourCycleCount (completeBipartiteGraph (Fin a) (Fin b)) =
      a.choose 2 * b.choose 2 := by
  have h := cycleCount_four_eq_nonCliqueFourCycleCount_add_three_mul_fourCliqueCount
    (completeBipartiteGraph (Fin a) (Fin b))
  rw [cycleCount_four_completeBipartiteGraph, Fintype.card_fin, Fintype.card_fin,
    fourCliqueCount_completeBipartiteGraph] at h
  omega

/-- Real formula for the `4`-cycle count `n_□(K_{a,b}) = a * b * (a - 1) * (b - 1) / 4`. -/
theorem nonCliqueFourCycleCount_completeBipartiteGraph_real (a b : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] :
    (nonCliqueFourCycleCount (completeBipartiteGraph (Fin a) (Fin b)) : ℝ) =
      (a : ℝ) * (b : ℝ) * ((a : ℝ) - 1) * ((b : ℝ) - 1) / 4 := by
  rw [nonCliqueFourCycleCount_completeBipartiteGraph, Nat.cast_mul, Nat.cast_choose_two,
    Nat.cast_choose_two]
  ring

/-- Vertex degrees in `completeBipartiteGraph (Fin a) (Fin b)`: left vertices have degree `b`
and right vertices have degree `a`. -/
theorem degree_completeBipartiteGraph (a b : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] :
    (∀ i : Fin a, (completeBipartiteGraph (Fin a) (Fin b)).degree (.inl i) = b) ∧
    (∀ j : Fin b, (completeBipartiteGraph (Fin a) (Fin b)).degree (.inr j) = a) := by
  let G := completeBipartiteGraph (Fin a) (Fin b)
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hset : G.neighborFinset (.inl i) = Finset.univ.image Sum.inr := by
      ext y; cases y <;> simp [G]
    rw [← G.card_neighborFinset_eq_degree, hset,
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  · have hset : G.neighborFinset (.inr j) = Finset.univ.image Sum.inl := by
      ext y; cases y <;> simp [G]
    rw [← G.card_neighborFinset_eq_degree, hset,
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]

/-- Edge count and degree-square sum of `completeBipartiteGraph (Fin a) (Fin b)`. -/
theorem card_edgeFinset_and_sum_sq_completeBipartiteGraph (a b : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] :
    #(completeBipartiteGraph (Fin a) (Fin b)).edgeFinset = a * b ∧
      ∑ v : Fin a ⊕ Fin b, (completeBipartiteGraph (Fin a) (Fin b)).degree v ^ 2 =
        a * b ^ 2 + b * a ^ 2 := by
  obtain ⟨hL, hR⟩ := degree_completeBipartiteGraph a b
  have h := (completeBipartiteGraph (Fin a) (Fin b)).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at h
  simp only [hL, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  refine ⟨by linarith, ?_⟩
  rw [Fintype.sum_sum_type]
  simp [hL, hR]

private lemma sum_loop_completeBipartiteGraph {a b : ℕ} (S : Finset (Fin a ⊕ Fin b))
    (f : Fin a ⊕ Fin b → ℕ) :
    ∑ v ∈ S, f v = ∑ i ∈ S.preimage Sum.inl Sum.inl_injective.injOn, f (.inl i) +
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
  conv_lhs => rw [hunion, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
    Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]

/-- **Loopless closed $4$-walk count of `K_{a,b}`**: `w₄^{cl}(K_{a,b}) = 2 * a ^ 2 * b ^ 2`. -/
theorem selfLoopClosedWalkCount_completeBipartiteGraph_four_empty (a b : ℕ) :
    selfLoopClosedWalkCount (completeBipartiteGraph (Fin a) (Fin b)) ∅ 4 =
      2 * a ^ 2 * b ^ 2 := by
  classical
  let G := completeBipartiteGraph (Fin a) (Fin b)
  obtain ⟨he, hsq⟩ := card_edgeFinset_and_sum_sq_completeBipartiteGraph a b
  rw [selfLoopClosedWalkCount_four_empty G, hsq, he,
    nonCliqueFourCycleCount_completeBipartiteGraph, fourCliqueCount_completeBipartiteGraph,
    mul_zero, add_zero]
  have ha : 2 * a.choose 2 = a * (a - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd]
  have hb : 2 * b.choose 2 = b * (b - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self b).two_dvd]
  rw [show 8 * (a.choose 2 * b.choose 2) = 2 * ((2 * a.choose 2) * (2 * b.choose 2)) by ring, ha,
    hb]
  rcases a with _ | a; · simp
  rcases b with _ | b; · simp
  have hle : (a + 1) * (b + 1) ≤ (a + 1) * (b + 1) ^ 2 + (b + 1) * (a + 1) ^ 2 := by nlinarith
  zify [hle]
  simp only [Nat.add_sub_cancel]
  ring

/-- **Closed $4$-walk count of `(K_{a,b})_S`**. -/
theorem selfLoopClosedWalkCount_completeBipartiteGraph_four (a b : ℕ)
    (S : Finset (Fin a ⊕ Fin b)) :
    selfLoopClosedWalkCount (completeBipartiteGraph (Fin a) (Fin b)) S 4 =
      (S.preimage Sum.inl Sum.inl_injective.injOn).card * (4 * b + 1) +
        (S.preimage Sum.inr Sum.inr_injective.injOn).card * (4 * a + 1) +
        4 * (S.preimage Sum.inl Sum.inl_injective.injOn).card *
          (S.preimage Sum.inr Sum.inr_injective.injOn).card +
        2 * a ^ 2 * b ^ 2 := by
  classical
  let G := completeBipartiteGraph (Fin a) (Fin b)
  let S_A := S.preimage Sum.inl Sum.inl_injective.injOn
  let S_B := S.preimage Sum.inr Sum.inr_injective.injOn
  have hSA_le : S_A.card ≤ a := by simpa [Fintype.card_fin] using Finset.card_le_univ S_A
  have hSB_le : S_B.card ≤ b := by simpa [Fintype.card_fin] using Finset.card_le_univ S_B
  have hcard : S.card = S_A.card + S_B.card := by
    simpa [S_A, S_B] using sum_loop_completeBipartiteGraph S (fun _ ↦ 1)
  obtain ⟨hL, hR⟩ := degree_completeBipartiteGraph a b
  have hdeg : ∑ v ∈ S, G.degree v = b * S_A.card + a * S_B.card := by
    rw [sum_loop_completeBipartiteGraph S (fun v ↦ G.degree v),
      Finset.sum_congr rfl (fun i _ ↦ hL i), Finset.sum_congr rfl (fun j _ ↦ hR j),
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    ring
  have hcross_L : ∀ i ∈ S_A, loopCrossDeg G S (.inl i) = b - S_B.card := fun i hi ↦ by
    rw [loopCrossDeg_of_mem (by simpa [S_A] using hi),
      show {w ∈ G.neighborFinset (.inl i) | w ∉ S} = (Finset.univ \ S_B).image Sum.inr from
        by ext w; rcases w with _ | j <;> simp [G, S_B],
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ S_B), Finset.card_univ, Fintype.card_fin]
  have hcross_R : ∀ j ∈ S_B, loopCrossDeg G S (.inr j) = a - S_A.card := fun j hj ↦ by
    rw [loopCrossDeg_of_mem (by simpa [S_B] using hj),
      show {w ∈ G.neighborFinset (.inr j) | w ∉ S} = (Finset.univ \ S_A).image Sum.inl from
        by ext w; rcases w with i | _ <;> simp [G, S_A],
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ S_A), Finset.card_univ, Fintype.card_fin]
  have hcross : ∑ v ∈ S, loopCrossDeg G S v =
      S_A.card * (b - S_B.card) + S_B.card * (a - S_A.card) := by
    rw [sum_loop_completeBipartiteGraph S (loopCrossDeg G S),
      Finset.sum_congr rfl hcross_L, Finset.sum_congr rfl hcross_R,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hcf := cliqueFree_three_completeBipartiteGraph (Fin a) (Fin b)
  have h0_eq : 2 * (∑ v : Fin a ⊕ Fin b, G.degree v ^ 2 - #G.edgeFinset) +
      8 * (nonCliqueFourCycleCount G + 3 * fourCliqueCount G) = 2 * a ^ 2 * b ^ 2 :=
    selfLoopClosedWalkCount_four_empty G ▸
      selfLoopClosedWalkCount_completeBipartiteGraph_four_empty a b
  have hcross_le : 2 * (S_A.card * (b - S_B.card) + S_B.card * (a - S_A.card)) ≤
      6 * (b * S_A.card + a * S_B.card) := by
    have h1 := Nat.mul_le_mul_left S_A.card (Nat.sub_le b S_B.card)
    have h2 := Nat.mul_le_mul_left S_B.card (Nat.sub_le a S_A.card)
    rw [mul_comm b S_A.card, mul_comm a S_B.card]
    omega
  rw [selfLoopClosedWalkCount_four G S, loopTriangleCount_eq_zero_of_cliqueFree_three hcf S 1,
    loopTriangleCount_eq_zero_of_cliqueFree_three hcf S 2,
    loopTriangleCount_eq_zero_of_cliqueFree_three hcf S 3, hcard, hdeg, hcross]
  have hlin : S_A.card + S_B.card + 2 * (∑ v : Fin a ⊕ Fin b, G.degree v ^ 2 - #G.edgeFinset) +
        (6 * (b * S_A.card + a * S_B.card) -
          2 * (S_A.card * (b - S_B.card) + S_B.card * (a - S_A.card))) +
        8 * (0 + 2 * 0 + 3 * 0 + nonCliqueFourCycleCount G + 3 * fourCliqueCount G) =
      S_A.card * (4 * b + 1) + S_B.card * (4 * a + 1) + 4 * S_A.card * S_B.card +
        (2 * (∑ v : Fin a ⊕ Fin b, G.degree v ^ 2 - #G.edgeFinset) +
          8 * (nonCliqueFourCycleCount G + 3 * fourCliqueCount G)) := by
    zify [hSA_le, hSB_le, hcross_le]
    ring
  rw [hlin, h0_eq]

end CompleteBipartiteExample

/-! ### 4. Complete Graphs $K_n$ for $n \ge 4$ -/

section CompleteGraphExample

private lemma card_edgeFinset_top_fin (n : ℕ) :
    #(⊤ : SimpleGraph (Fin n)).edgeFinset = n * (n - 1) / 2 := by
  have hdeg : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := fun v ↦ by simp
  have h := (⊤ : SimpleGraph (Fin n)).sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

private lemma div_two_le_mul_sq_sub (n : ℕ) : n * (n - 1) / 2 ≤ n * (n - 1) ^ 2 :=
  (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) (n - 1)))

/-- **Explicit $4$-cycle count of $K_n$ (`ℕ` form, `4 ≤ n`)**:
`c₄(K_n) = n! / (8 * (n - 4)!)`. -/
theorem cycleCount_four_top_fin {n : ℕ} (hn : 4 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).cycleCount 4 = n.factorial / (8 * (n - 4).factorial) := by
  have h8 := eight_mul_cycleCount_four_top (V := Fin n)
  rw [Fintype.card_fin, Nat.descFactorial_eq_div hn] at h8
  calc (⊤ : SimpleGraph (Fin n)).cycleCount 4
      = (8 * (⊤ : SimpleGraph (Fin n)).cycleCount 4) / 8 := by omega
    _ = (n.factorial / (n - 4).factorial) / 8 := by rw [h8]
    _ = n.factorial / (8 * (n - 4).factorial) := by
        rw [Nat.div_div_eq_div_mul, mul_comm]

/-- **Explicit $4$-cycle count of $K_n$ (`ℝ` form, `4 ≤ n`)**:
`c₄(K_n) = n! / (8 * (n - 4)!)`. -/
theorem cycleCount_four_top_fin_real {n : ℕ} (hn : 4 ≤ n) :
    ((⊤ : SimpleGraph (Fin n)).cycleCount 4 : ℝ) =
      (n.factorial : ℝ) / (8 * ((n - 4).factorial : ℝ)) := by
  have h8 := eight_mul_cycleCount_four_top (V := Fin n)
  rw [Fintype.card_fin] at h8
  have hmul : (n - 4).factorial * (8 * (⊤ : SimpleGraph (Fin n)).cycleCount 4) = n.factorial := by
    rw [h8]
    exact Nat.factorial_mul_descFactorial hn
  have hmul_r := congrArg (Nat.cast : ℕ → ℝ) hmul
  push_cast at hmul_r
  refine eq_div_of_mul_eq (by positivity) ?_
  linarith

/-- **Loopless closed $4$-walk count of `K_n` (`ℕ` form, `4 ≤ n`)**:
`w₄^{cl}(K_n) = 2 * (n * (n - 1)^2 - n * (n - 1) / 2) + n! / (n - 4)!`. -/
theorem selfLoopClosedWalkCount_top_four_empty_nat {n : ℕ} (hn : 4 ≤ n) :
    selfLoopClosedWalkCount (⊤ : SimpleGraph (Fin n)) ∅ 4 =
      2 * (n * (n - 1) ^ 2 - n * (n - 1) / 2) + n.factorial / (n - 4).factorial := by
  have hreal := selfLoopClosedWalkCount_four_empty_eq_cycleCount (⊤ : SimpleGraph (Fin n))
  have hdeg : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := fun v ↦ by simp
  have hsum_sq : (⊤ : SimpleGraph (Fin n)).firstZagrebIndex = ((n * (n - 1) ^ 2 : ℕ) : ℝ) := by
    rw [← sum_sq_degree_eq_firstZagrebIndex]
    simp [hdeg]
  have hcyc : 8 * ((⊤ : SimpleGraph (Fin n)).cycleCount 4 : ℝ) =
      ((n.factorial / (n - 4).factorial : ℕ) : ℝ) := by
    have h8 := eight_mul_cycleCount_four_top (V := Fin n)
    rw [Fintype.card_fin, Nat.descFactorial_eq_div hn] at h8
    exact_mod_cast h8
  exact_mod_cast (show (selfLoopClosedWalkCount (⊤ : SimpleGraph (Fin n)) ∅ 4 : ℝ) =
      ((2 * (n * (n - 1) ^ 2 - n * (n - 1) / 2) + n.factorial / (n - 4).factorial : ℕ) : ℝ) by
    rw [hreal, hsum_sq, card_edgeFinset_top_fin, hcyc]
    push_cast [Nat.cast_sub (div_two_le_mul_sq_sub n)]
    ring)

/-- **Loopless closed $4$-walk count of `K_n` (`ℝ` form, `4 ≤ n`)**:
`w₄^{cl}(K_n) = 2 * n * (n - 1) * (n - 3 / 2) + n! / (n - 4)!`. -/
theorem selfLoopClosedWalkCount_top_four_empty {n : ℕ} (hn : 4 ≤ n) :
    (selfLoopClosedWalkCount (⊤ : SimpleGraph (Fin n)) ∅ 4 : ℝ) =
      2 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 3 / 2) +
        (n.factorial : ℝ) / ((n - 4).factorial : ℝ) := by
  have hdiv2 : ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hmul : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hmul_r := congrArg (Nat.cast : ℕ → ℝ) hmul
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hmul_r
    linarith
  have hdiv_fac : ((n.factorial / (n - 4).factorial : ℕ) : ℝ) =
      (n.factorial : ℝ) / ((n - 4).factorial : ℝ) := by
    have hdvd : (n - 4).factorial ∣ n.factorial :=
      ⟨n.descFactorial 4, (Nat.factorial_mul_descFactorial hn).symm⟩
    have hmul_r := congrArg (Nat.cast : ℕ → ℝ) (Nat.div_mul_cancel hdvd)
    push_cast at hmul_r
    exact eq_div_of_mul_eq (by exact_mod_cast Nat.factorial_ne_zero (n - 4)) hmul_r
  have hcast := congrArg (Nat.cast : ℕ → ℝ) (selfLoopClosedWalkCount_top_four_empty_nat hn)
  push_cast [Nat.cast_sub (div_two_le_mul_sq_sub n), Nat.cast_sub (by omega : 1 ≤ n)] at hcast
  rw [hcast, hdiv2, hdiv_fac]
  ring

end CompleteGraphExample

end Papers.arxiv_2509_17035
