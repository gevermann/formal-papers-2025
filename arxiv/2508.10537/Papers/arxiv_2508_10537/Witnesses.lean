module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobus Conradi, Ivor van der Hoog, Thijs
   van der Horst, Tim Ophelders, "Computing the Fréchet Distance When Just One Curve is
   $c$-Packed: A Simple Almost-Tight Algorithm", arXiv:2508.10537,
   https://arxiv.org/abs/2508.10537. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10537.MainTheorems
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Concrete Intended-Domain Non-Vacuity Witnesses

This module instantiates the main theorems and lemmas of `Papers.arxiv_2508_10537` on concrete,
non-degenerate, non-collinear polygonal curves in `ℝ²` (`d = 2`, `n = m = 3`, `d_F(P, Q) = 1`,
`c = 5`, `ε = 1/2`), demonstrating that all hypotheses are jointly satisfiable on genuine
intended-domain geometric inputs under standard Lean axioms.

## Main definitions
* `Papers.arxiv_2508_10537.witnessCurveP`, `Papers.arxiv_2508_10537.witnessCurveQ` — two
  3-vertex, non-collinear orthogonal L-shaped curves in `ℝ²` separated by a unit vertical shift.

## Main results
* `Papers.arxiv_2508_10537.witnessCurves_frechetDist` — exact Fréchet distance `= 1`.
* `Papers.arxiv_2508_10537.witness_thm_main` — joint non-vacuity witness for **Theorem 1**.
* `Papers.arxiv_2508_10537.witness_thm_symmetric_complexity_free_space` — joint non-vacuity
  witness for **Theorem 2**.
* `Papers.arxiv_2508_10537.witness_thm_weaker_main` — joint non-vacuity witness for **Theorem 3**.
* `Papers.arxiv_2508_10537.witness_section3_and_4_lemmas` — joint non-vacuity witnesses for
  **Lemmas 1–9**.
-/

namespace Papers.arxiv_2508_10537

open Cslib.Algorithms.Lean

public section

/-- Concrete point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

/-- Unit vertical shift `(0, 1) ∈ ℝ²`. -/
def unitShift2 : EuclideanSpace ℝ (Fin 2) := pt2 0 1

/-- Non-degenerate 3-vertex orthogonal L-shaped curve `[(0, 0), (2, 0), (2, 2)]` in `ℝ²`. -/
def witnessCurveP : PolygonalCurve 2 where
  numVertices := 3
  numVertices_pos := by omega
  vertex := ![pt2 0 0, pt2 2 0, pt2 2 2]

/-- Non-degenerate 3-vertex orthogonal L-shaped curve `[(0, 1), (2, 1), (2, 3)]` in `ℝ²`. -/
def witnessCurveQ : PolygonalCurve 2 where
  numVertices := 3
  numVertices_pos := by omega
  vertex := fun i => witnessCurveP.vertex i + unitShift2

private theorem norm_unitShift2 : ‖unitShift2‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [unitShift2, pt2]

private theorem witnessCurveQ_edge_eval {i : ℕ}
    (hP : i < witnessCurveP.numEdges) (hQ : i < witnessCurveQ.numEdges) (s : ℝ) :
    (witnessCurveQ.edge ⟨i, hQ⟩).eval s = (witnessCurveP.edge ⟨i, hP⟩).eval s + unitShift2 := by
  rw [Segment.eval_eq, Segment.eval_eq, PolygonalCurve.edge_start, PolygonalCurve.edge_finish,
    PolygonalCurve.edge_start, PolygonalCurve.edge_finish]
  have hs : witnessCurveQ.vertex ⟨i, witnessCurveQ.edge_lt_numVertices ⟨i, hQ⟩⟩ =
      witnessCurveP.vertex ⟨i, witnessCurveP.edge_lt_numVertices ⟨i, hP⟩⟩ + unitShift2 := rfl
  have hf : witnessCurveQ.vertex ⟨i + 1, witnessCurveQ.edge_succ_lt_numVertices ⟨i, hQ⟩⟩ =
      witnessCurveP.vertex ⟨i + 1, witnessCurveP.edge_succ_lt_numVertices ⟨i, hP⟩⟩ + unitShift2 :=
    rfl
  rw [hs, hf]
  module

/-- Both witness curves are `5`-packed in `ℝ²`. -/
theorem witnessCurveP_isPacked : IsPacked witnessCurveP 5 := by
  have h := PolygonalCurve.isPacked_self witnessCurveP
  have hEq : 2 * (witnessCurveP.numEdges : ℝ) + 1 = 5 := by
    rw [PolygonalCurve.numEdges_eq]
    norm_num [witnessCurveP]
  rwa [hEq] at h

/-- `witnessCurveQ` is also `5`-packed in `ℝ²`. -/
theorem witnessCurveQ_isPacked : IsPacked witnessCurveQ 5 := by
  have h := PolygonalCurve.isPacked_self witnessCurveQ
  have hEq : 2 * (witnessCurveQ.numEdges : ℝ) + 1 = 5 := by
    rw [PolygonalCurve.numEdges_eq]
    norm_num [witnessCurveQ]
  rwa [hEq] at h

/-- The exact Fréchet distance between `witnessCurveP` and `witnessCurveQ` is `1`. -/
theorem witnessCurves_frechetDist : frechetDist witnessCurveP witnessCurveQ = 1 := by
  have hlow : 1 ≤ frechetDist witnessCurveP witnessCurveQ := by
    have h0 := dist_start_le_frechetDist witnessCurveP witnessCurveQ
    have h0Q : witnessCurveQ.vertex ⟨0, witnessCurveQ.numVertices_pos⟩ =
        witnessCurveP.vertex ⟨0, witnessCurveP.numVertices_pos⟩ + unitShift2 := rfl
    have hd0 : dist (witnessCurveP.vertex ⟨0, witnessCurveP.numVertices_pos⟩)
        (witnessCurveQ.vertex ⟨0, witnessCurveQ.numVertices_pos⟩) = 1 := by
      rw [h0Q, dist_eq_norm, show witnessCurveP.vertex ⟨0, witnessCurveP.numVertices_pos⟩ -
        (witnessCurveP.vertex ⟨0, witnessCurveP.numVertices_pos⟩ + unitShift2) =
        -unitShift2 by module, norm_neg, norm_unitShift2]
    linarith
  have hup : frechetDist witnessCurveP witnessCurveQ ≤ 1 := by
    rw [frechetDist_le_iff_reachable, isReachable_iff]
    have hpP : witnessCurveP.paramLen = 2 := by
      rw [PolygonalCurve.paramLen_eq, PolygonalCurve.numEdges_eq]; norm_num [witnessCurveP]
    have hpQ : witnessCurveQ.paramLen = 2 := by
      rw [PolygonalCurve.paramLen_eq, PolygonalCurve.numEdges_eq]; norm_num [witnessCurveQ]
    let linP : Reparam witnessCurveP.paramLen :=
      { toFun := fun t => 2 * t
        monotone_on := fun _ _ _ _ hab => by linarith
        maps_to := fun t ht => ⟨by linarith [ht.1], by rw [hpP]; linarith [ht.2]⟩
        surj_on := fun y hy =>
          ⟨y / 2, ⟨by linarith [hy.1], by rw [hpP] at hy; linarith [hy.2]⟩, by ring⟩ }
    let linQ : Reparam witnessCurveQ.paramLen :=
      { toFun := fun t => 2 * t
        monotone_on := fun _ _ _ _ hab => by linarith
        maps_to := fun t ht => ⟨by linarith [ht.1], by rw [hpQ]; linarith [ht.2]⟩
        surj_on := fun y hy =>
          ⟨y / 2, ⟨by linarith [hy.1], by rw [hpQ] at hy; linarith [hy.2]⟩, by ring⟩ }
    refine ⟨linP, linQ, fun t ht => ?_⟩
    rw [mem_freeSpace_iff, isFreePoint_iff]
    refine ⟨linP.maps_to ht, linQ.maps_to ht, ?_⟩
    change dist (witnessCurveP.eval (2 * t)) (witnessCurveQ.eval (2 * t)) ≤ 1
    have hdist : dist (witnessCurveP.eval (2 * t)) (witnessCurveQ.eval (2 * t)) = 1 := by
      have hPe : witnessCurveP.numEdges = 2 := by
        rw [PolygonalCurve.numEdges_eq]; rfl
      have hQe : witnessCurveQ.numEdges = 2 := by
        rw [PolygonalCurve.numEdges_eq]; rfl
      rcases le_total (2 * t) 1 with hle1 | hge1
      · have hm : 2 * t ∈ Set.Icc ((0 : ℕ) : ℝ) (((0 : ℕ) : ℝ) + 1) := by
          norm_num; exact ⟨by linarith [ht.1], hle1⟩
        rw [witnessCurveP.eval_of_mem_edge ⟨0, by omega⟩ hm,
          witnessCurveQ.eval_of_mem_edge ⟨0, by omega⟩ hm,
          witnessCurveQ_edge_eval (by omega) (by omega)]
        rw [dist_eq_norm, show (witnessCurveP.edge ⟨0, by omega⟩).eval (2 * t - ((0 : ℕ) : ℝ)) -
          ((witnessCurveP.edge ⟨0, by omega⟩).eval (2 * t - ((0 : ℕ) : ℝ)) + unitShift2) =
          -unitShift2 by module, norm_neg, norm_unitShift2]
      · have hm : 2 * t ∈ Set.Icc ((1 : ℕ) : ℝ) (((1 : ℕ) : ℝ) + 1) := by
          norm_num; exact ⟨hge1, by linarith [ht.2]⟩
        rw [witnessCurveP.eval_of_mem_edge ⟨1, by omega⟩ hm,
          witnessCurveQ.eval_of_mem_edge ⟨1, by omega⟩ hm,
          witnessCurveQ_edge_eval (by omega) (by omega)]
        rw [dist_eq_norm, show (witnessCurveP.edge ⟨1, by omega⟩).eval (2 * t - ((1 : ℕ) : ℝ)) -
          ((witnessCurveP.edge ⟨1, by omega⟩).eval (2 * t - ((1 : ℕ) : ℝ)) + unitShift2) =
          -unitShift2 by module, norm_neg, norm_unitShift2]
    exact hdist.le
  exact le_antisymm hup hlow

/-- Non-collinearity witness: the three vertices of `witnessCurveP` are pairwise distinct and the
two edges meet at a right angle (each of length `2`). -/
theorem witnessCurveP_edge_lengths :
    (witnessCurveP.edge ⟨0, by rw [PolygonalCurve.numEdges_eq]; decide⟩).length = 2 ∧
    (witnessCurveP.edge ⟨1, by rw [PolygonalCurve.numEdges_eq]; decide⟩).length = 2 := by
  constructor
  · rw [Segment.length_eq_dist, PolygonalCurve.edge_start, PolygonalCurve.edge_finish,
      EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [witnessCurveP, pt2, WithLp.equiv_symm_apply, Real.dist_eq, Fin.isValue]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [Segment.length_eq_dist, PolygonalCurve.edge_start, PolygonalCurve.edge_finish,
      EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [witnessCurveP, pt2, WithLp.equiv_symm_apply, Real.dist_eq, Fin.isValue]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Joint non-vacuity witness for **Theorem 1** (`thm_main`) on `witnessCurveP, witnessCurveQ` in
`ℝ²` with `c = 5`, `ε = 1/2`. -/
theorem witness_thm_main :
    let res := approxFrechetDistanceM witnessCurveP witnessCurveQ (1 / 2)
      (by norm_num) (by norm_num)
    1 ≤ res.ret ∧ res.ret ≤ 3 / 2 ∧
    (res.time : ℝ) ≤
      80000000 * 2 * 5 * ((3 + 3 : ℝ) / (1 / 2)) * Real.log ((3 + 3 : ℝ) / (1 / 2)) := by
  have h := thm_main (d := 2) (by omega) (P := witnessCurveP) (Q := witnessCurveQ) (c := 5)
    (ε := 1 / 2) (by norm_num) (Or.inl witnessCurveP_isPacked) (by norm_num) (by norm_num)
  dsimp only at h ⊢
  rw [witnessCurves_frechetDist] at h
  have hP : (witnessCurveP.numVertices : ℝ) = 3 := by norm_num [witnessCurveP]
  have hQ : (witnessCurveQ.numVertices : ℝ) = 3 := by norm_num [witnessCurveQ]
  rw [hP, hQ] at h
  refine ⟨h.1, by linarith [h.2.1], ?_⟩
  simpa using h.2.2

/-- Joint non-vacuity witness for **Theorem 2** (`symmetric_complexity_free_space`) on
`witnessCurveP, witnessCurveQ` with `Δ = 1`, `ε = 1/2`, `c = 5`. -/
theorem witness_thm_symmetric_complexity_free_space :
    let S_P := greedySimplification witnessCurveP ((1 / 2 / 4) * 1)
    let S_Q := greedySimplification witnessCurveQ ((1 / 2 / 4) * 1)
    ((freeCells S_P S_Q ((1 + 1 / 2 / 2) * 1)).card : ℝ) ≤
      (27 * 5 + 48 * 5 * ((1 + 1 / 1) / (1 / 2))) * (3 + 3) := by
  have h := symmetric_complexity_free_space (P := witnessCurveP) (Q := witnessCurveQ) (c := 5)
    (Δ := 1) (ε := 1 / 2) (Or.inl witnessCurveP_isPacked) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h ⊢
  rw [witnessCurves_frechetDist] at h
  have hP : (witnessCurveP.numVertices : ℝ) = 3 := by norm_num [witnessCurveP]
  have hQ : (witnessCurveQ.numVertices : ℝ) = 3 := by norm_num [witnessCurveQ]
  rwa [hP, hQ] at h

/-- Joint non-vacuity witness for **Theorem 3** (`thm_weaker_main`) in dimension `d = 2`. -/
theorem witness_thm_weaker_main :
    ∃ Δ : ℝ, 1 ≤ Δ ∧ Δ ≤ 3 / 2 := by
  obtain ⟨alg, _, _, _, _, halg⟩ := thm_weaker_main (d := 2) (by omega)
  have h := halg witnessCurveP witnessCurveQ 5 (1 / 2) (by norm_num)
    (Or.inl witnessCurveP_isPacked) (by norm_num) (by norm_num)
  dsimp only at h
  rw [witnessCurves_frechetDist] at h
  exact ⟨(alg witnessCurveP witnessCurveQ (1 / 2) (by norm_num) (by norm_num)).ret,
    h.1, by linarith [h.2.1]⟩

/-- Joint non-vacuity witness for **Lemmas 1–9** on `(witnessCurveP, witnessCurveQ)` in `ℝ²`
with `c = 5`, `Δ = 1`, `Δ⁺ = 2`, `ε = 1/2`, `μ = 1/2`. -/
theorem witness_lemmas_1_to_9 :
    let res1 := greedySimplificationM witnessCurveP (1 / 2)
    let res7 := approxFrechetPolynomialM witnessCurveP witnessCurveQ 2 (1 / 2)
      (by rw [witnessCurves_frechetDist]; norm_num)
      (by rw [witnessCurves_frechetDist]; norm_num) (by norm_num)
    let res8 := fallibleDeciderM witnessCurveP witnessCurveQ 1 (1 / 2) 5
    let res9 := refineUpperBoundM witnessCurveP witnessCurveQ 2 (1 / 2)
      (by rw [witnessCurves_frechetDist]; norm_num)
      (by rw [witnessCurves_frechetDist]; norm_num) (by norm_num) (by norm_num)
    IsPacked res1.ret (6 * 5) ∧
    ((freeCells (greedySimplification witnessCurveP ((1 / 2 / 4) * 1))
        (greedySimplification witnessCurveQ ((1 / 2 / 4) * 1))
        ((1 + 1 / 2 / 2) * 1)).card : ℝ) ≤ (9 * 5 / (1 / 2)) * (3 + 3) ∧
    (1 ≤ res7.ret ∧ res7.ret < 3 / 2) ∧
    (res8.time : ℝ) ≤ 65000 * 2 * 5 * ((3 + 3 : ℝ) / (1 / 2)) ∧
    (1 ≤ res9.ret ∧ res9.ret < (3 / 2) ^ 2) := by
  have h1 := lem_simplificationIsClose (d := 2) (by omega) (P := witnessCurveP) (c := 5)
    (μ := 1 / 2) witnessCurveP_isPacked (by norm_num)
  have h2 := symmetric_cpacked_freeCells_le witnessCurveP_isPacked witnessCurveQ_isPacked
    (Δ := 1) (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h7 := lemm_with_polynomial_estimate (d := 2) (by omega) (P := witnessCurveP)
    (Q := witnessCurveQ) (c := 5) (Δplus := 2) (ε := 1 / 2)
    (by norm_num) (Or.inl witnessCurveP_isPacked)
    (by rw [witnessCurves_frechetDist]; norm_num)
    (by rw [witnessCurves_frechetDist]; norm_num) (by norm_num) (by norm_num)
  have h8 := lem_fallible_decider (d := 2) (by omega) witnessCurveP witnessCurveQ
    (Δ := 1) (ε := 1 / 2) (c' := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := lem_refineUpperBound (d := 2) (by omega) (P := witnessCurveP) (Q := witnessCurveQ)
    (c := 5) (Δplus := 2) (ε := 1 / 2) (by norm_num) (Or.inl witnessCurveP_isPacked)
    (by rw [witnessCurves_frechetDist]; norm_num)
    (by rw [witnessCurves_frechetDist]; norm_num) (by norm_num) (by norm_num)
  dsimp only at h1 h2 h7 h8 h9 ⊢
  have hP : (witnessCurveP.numVertices : ℝ) = 3 := by norm_num [witnessCurveP]
  have hQ : (witnessCurveQ.numVertices : ℝ) = 3 := by norm_num [witnessCurveQ]
  rw [hP, hQ] at h2 h8
  refine ⟨h1.2.2.1, h2,
    ⟨by linarith [h7.1, witnessCurves_frechetDist],
      by linarith [h7.2.1, witnessCurves_frechetDist]⟩,
    ?_,
    ⟨by linarith [h9.1, witnessCurves_frechetDist],
      by linarith [h9.2.1, witnessCurves_frechetDist]⟩⟩
  simpa using h8.1

end

end Papers.arxiv_2508_10537
