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

public import Papers.arxiv_2508_10537.RealRAM
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bringmann–Mulzer Exponential Fréchet Approximation (`ExponentialApprox`)

This module formalizes the greedy exponential over-approximation subroutine `ExponentialApprox`
from Algorithm 2 of `arXiv:2508.10537` (`main.tex` lines 711–729, originally from Bringmann and
Mulzer 2016):

- `exponentialApproxM P Q`: Real-RAM implementation in `Cslib.Algorithms.Lean.TimeM ℕ` running in
  `O(d * (n + m))` operations (`exponentialApproxM_time_le`).
- Lower bound (`frechetDist_le_exponentialApprox`): `d_F(P, Q) ≤ (exponentialApproxM P Q).ret`.
- Exponential upper bound (`exponentialApprox_le_pow_mul_frechetDist`):
  `(exponentialApproxM P Q).ret ≤ 5 ^ (n + m) * d_F(P, Q)` (and hence
  `≤ 2 ^ (3 * (n + m)) * d_F(P, Q)`).
- Exact zero characterization (`exponentialApprox_eq_zero_iff`):
  `(exponentialApproxM P Q).ret = 0 ↔ d_F(P, Q) = 0`.
-/

public section

namespace Papers.arxiv_2508_10537

open Cslib.Algorithms.Lean

/-! ### Greedy State and `ExponentialApprox` Real-RAM Implementation -/

/-- State `(ix, tx, iy, ty, dAcc)` of the greedy traversal: curve parameters are
`x = ix + tx` and `y = iy + ty`, with running maximum distance `dAcc`. -/
private structure GreedyState where
  ix : ℕ
  tx : ℝ
  iy : ℕ
  ty : ℝ
  dAcc : ℝ

private def GreedyState.xParam (st : GreedyState) : ℝ := (st.ix : ℝ) + st.tx
private def GreedyState.yParam (st : GreedyState) : ℝ := (st.iy : ℝ) + st.ty

private def GreedyState.Valid {d : ℕ} (P Q : PolygonalCurve d) (st : GreedyState) : Prop :=
  st.ix ≤ P.numEdges ∧ 0 ≤ st.tx ∧ st.tx < 1 ∧ (st.ix = P.numEdges → st.tx = 0) ∧
  st.iy ≤ Q.numEdges ∧ 0 ≤ st.ty ∧ st.ty < 1 ∧ (st.iy = Q.numEdges → st.ty = 0)

private theorem GreedyState.xParam_mem {d : ℕ} {P Q : PolygonalCurve d} {st : GreedyState}
    (hv : st.Valid P Q) : st.xParam ∈ Set.Icc 0 P.paramLen := by
  rw [PolygonalCurve.paramLen_eq]
  refine ⟨by dsimp [xParam]; linarith [Nat.cast_nonneg (α := ℝ) st.ix, hv.2.1], ?_⟩
  by_cases hEq : st.ix = P.numEdges
  · dsimp [xParam]; rw [hv.2.2.2.1 hEq, hEq, add_zero]
  · have hlt : st.ix + 1 ≤ P.numEdges := by have := hv.1; omega
    have hcast : (st.ix : ℝ) + 1 ≤ (P.numEdges : ℝ) := by exact_mod_cast hlt
    dsimp [xParam]; linarith [hv.2.2.1]

private theorem GreedyState.yParam_mem {d : ℕ} {P Q : PolygonalCurve d} {st : GreedyState}
    (hv : st.Valid P Q) : st.yParam ∈ Set.Icc 0 Q.paramLen := by
  rw [PolygonalCurve.paramLen_eq]
  refine ⟨by dsimp [yParam]; linarith [Nat.cast_nonneg (α := ℝ) st.iy, hv.2.2.2.2.2.1], ?_⟩
  by_cases hEq : st.iy = Q.numEdges
  · dsimp [yParam]; rw [hv.2.2.2.2.2.2.2 hEq, hEq, add_zero]
  · have hlt : st.iy + 1 ≤ Q.numEdges := by have := hv.2.2.2.2.1; omega
    have hcast : (st.iy : ℝ) + 1 ≤ (Q.numEdges : ℝ) := by exact_mod_cast hlt
    dsimp [yParam]; linarith [hv.2.2.2.2.2.2.1]

/-- Advance position `(i, t)` along edge `i` by local fraction `θ ∈ [0, 1]` toward `i + 1`. -/
private noncomputable def advanceCoord (i : ℕ) (t θ : ℝ) : ℕ × ℝ := by
  classical
  exact if θ = 1 then (i + 1, 0) else (i, t + θ * (1 - t))

private theorem advanceCoord_param (i : ℕ) (t θ : ℝ) :
    ((advanceCoord i t θ).1 : ℝ) + (advanceCoord i t θ).2 =
      ((i : ℝ) + t) + θ * (1 - t) := by
  classical
  unfold advanceCoord
  split_ifs with h1
  · subst h1; push_cast; ring
  · ring

private theorem advanceCoord_valid {n i : ℕ} {t θ : ℝ}
    (hi : i < n) (ht0 : 0 ≤ t) (ht1 : t < 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (advanceCoord i t θ).1 ≤ n ∧
      0 ≤ (advanceCoord i t θ).2 ∧ (advanceCoord i t θ).2 < 1 ∧
      ((advanceCoord i t θ).1 = n → (advanceCoord i t θ).2 = 0) ∧
      i ≤ (advanceCoord i t θ).1 := by
  classical
  unfold advanceCoord
  split_ifs with h1
  · refine ⟨by omega, le_rfl, by norm_num, fun _ => rfl, Nat.le_succ i⟩
  · have hθlt : θ < 1 := lt_of_le_of_ne hθ.2 h1
    have h1t : 0 < 1 - t := by linarith
    refine ⟨by omega, by nlinarith [hθ.1], by nlinarith, fun hEq => by omega, le_rfl⟩

/-- Single step of the Bringmann–Mulzer greedy traversal (`main.tex` L715–726). -/
private noncomputable def greedyStepM {d : ℕ} (P Q : PolygonalCurve d)
    (st : GreedyState) : TimeM ℕ GreedyState :=
  if hx : st.ix < P.numEdges then
    if hy : st.iy < Q.numEdges then by
      classical
      exact do
        let px ← evalSegmentM (P.edge ⟨st.ix, hx⟩).start (P.edge ⟨st.ix, hx⟩).finish st.tx
        let qy ← evalSegmentM (Q.edge ⟨st.iy, hy⟩).start (Q.edge ⟨st.iy, hy⟩).finish st.ty
        let px' := (P.edge ⟨st.ix, hx⟩).finish
        let qy' := (Q.edge ⟨st.iy, hy⟩).finish
        let θx ← pointToSegmentParamM px px' qy'
        let θy ← pointToSegmentParamM qy qy' px'
        let pxStar ← evalSegmentM px px' θx
        let qyStar ← evalSegmentM qy qy' θy
        let dx ← distM pxStar qy'
        let dy ← distM px' qyStar
        TimeM.tick 2
        if dx ≤ dy then
          let (ix', tx') := advanceCoord st.ix st.tx θx
          pure ⟨ix', tx', st.iy + 1, 0, max st.dAcc dx⟩
        else
          let (iy', ty') := advanceCoord st.iy st.ty θy
          pure ⟨st.ix + 1, 0, iy', ty', max st.dAcc dy⟩
    else do
      let dNew ← distM (P.edge ⟨st.ix, hx⟩).finish
        (Q.vertex ⟨Q.numVertices - 1, Nat.sub_lt Q.numVertices_pos Nat.zero_lt_one⟩)
      TimeM.tick 1
      pure ⟨st.ix + 1, 0, st.iy, 0, max st.dAcc dNew⟩
  else if hy : st.iy < Q.numEdges then do
    let dNew ← distM
      (P.vertex ⟨P.numVertices - 1, Nat.sub_lt P.numVertices_pos Nat.zero_lt_one⟩)
      (Q.edge ⟨st.iy, hy⟩).finish
    TimeM.tick 1
    pure ⟨st.ix, 0, st.iy + 1, 0, max st.dAcc dNew⟩
  else do
    TimeM.tick 1
    pure st

private theorem greedyStepM_time_le {d : ℕ} (P Q : PolygonalCurve d) (st : GreedyState) :
    (greedyStepM P Q st).time ≤ 30 * d + 30 := by
  unfold greedyStepM
  split_ifs with hx hy
  · classical
    simp only [TimeM.time_bind, TimeM.time_tick, evalSegmentM_time, pointToSegmentParamM_time,
      distM_time]
    split_ifs <;> simp only [TimeM.time_pure] <;> omega
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, distM_time]; omega
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, distM_time]; omega
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]; omega

private noncomputable def greedyLoopM {d : ℕ} (P Q : PolygonalCurve d) :
    ℕ → GreedyState → TimeM ℕ GreedyState
  | 0, st => do TimeM.tick 1; pure st
  | rem + 1, st =>
      if st.ix = P.numEdges ∧ st.iy = Q.numEdges then do
        TimeM.tick 1
        pure st
      else do
        let st' ← greedyStepM P Q st
        greedyLoopM P Q rem st'

private theorem greedyLoopM_time_le {d : ℕ} (P Q : PolygonalCurve d) :
    ∀ (rem : ℕ) (st : GreedyState),
      (greedyLoopM P Q rem st).time ≤ (30 * d + 30) * rem + 1
  | 0, st => by simp [greedyLoopM]
  | rem + 1, st => by
      simp only [greedyLoopM]
      split_ifs
      · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
        nlinarith
      · simp only [TimeM.time_bind]
        have h1 := greedyStepM_time_le P Q st
        have h2 := greedyLoopM_time_le P Q rem (greedyStepM P Q st).ret
        nlinarith

/-- Real-RAM implementation of Bringmann–Mulzer's `ExponentialApprox(P, Q)` (`main.tex`
Algorithm 2, lines 711–729). -/
noncomputable def exponentialApproxM {d : ℕ} (P Q : PolygonalCurve d) : TimeM ℕ ℝ := do
  let d0 ← distM (P.vertex ⟨0, P.numVertices_pos⟩) (Q.vertex ⟨0, Q.numVertices_pos⟩)
  let stFin ← greedyLoopM P Q (P.numEdges + Q.numEdges) ⟨0, 0, 0, 0, d0⟩
  pure stFin.dAcc

/-- Running time of `exponentialApproxM`: at most `65 * d * (n + m)` operations for `1 ≤ d`. -/
theorem exponentialApproxM_time_le {d : ℕ} (hd : 1 ≤ d) (P Q : PolygonalCurve d) :
    (exponentialApproxM P Q).time ≤ 65 * d * (P.numVertices + Q.numVertices) := by
  simp only [exponentialApproxM, TimeM.time_bind, TimeM.time_pure, distM_time, add_zero]
  have hloop := greedyLoopM_time_le P Q (P.numEdges + Q.numEdges)
    ⟨0, 0, 0, 0, (distM (P.vertex ⟨0, P.numVertices_pos⟩) (Q.vertex ⟨0, Q.numVertices_pos⟩)).ret⟩
  have hPe : P.numEdges ≤ P.numVertices := by rw [PolygonalCurve.numEdges_eq]; omega
  have hQe : Q.numEdges ≤ Q.numVertices := by rw [PolygonalCurve.numEdges_eq]; omega
  have hPpos : 1 ≤ P.numVertices := P.numVertices_pos
  have hQpos : 1 ≤ Q.numVertices := Q.numVertices_pos
  nlinarith

/-! ### Step Geometry, Reachability Lower Bound, and Suffix-Matching Invariant -/

private theorem segment_subeval {d : ℕ} (e : Segment d) (t θ : ℝ) :
    (Segment.mk (e.eval t) e.finish).eval θ = e.eval (t + θ * (1 - t)) := by
  rw [Segment.eval_eq, Segment.eval_eq, Segment.eval_eq]
  have h1 : (1 - θ) * (1 - t) = 1 - (t + θ * (1 - t)) := by ring
  have h2 : (1 - θ) * t + θ = t + θ * (1 - t) := by ring
  rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul, h1, h2]

private theorem eval_edge_param {d : ℕ} (P : PolygonalCurve d) {i : ℕ} (hi : i < P.numEdges)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    P.eval ((i : ℝ) + t) = (P.edge ⟨i, hi⟩).eval t := by
  rw [P.eval_of_mem_edge ⟨i, hi⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  have : (i : ℝ) + t - (i : ℝ) = t := by ring
  rw [this]

private theorem greedyStepM_valid_and_reach {d : ℕ} (P Q : PolygonalCurve d) {st : GreedyState}
    (hv : st.Valid P Q) (hnot : ¬ (st.ix = P.numEdges ∧ st.iy = Q.numEdges))
    (hreach : IsReachable P Q st.dAcc st.xParam st.yParam) :
    let st' := (greedyStepM P Q st).ret
    st'.Valid P Q ∧
      (P.numEdges - st'.ix) + (Q.numEdges - st'.iy) + 1 ≤
        (P.numEdges - st.ix) + (Q.numEdges - st.iy) ∧
      st.dAcc ≤ st'.dAcc ∧
      IsReachable P Q st'.dAcc st'.xParam st'.yParam := by
  intro st'
  have hreach_mono : ∀ {Δ₁ Δ₂ x y : ℝ}, Δ₁ ≤ Δ₂ → IsReachable P Q Δ₁ x y →
      IsReachable P Q Δ₂ x y := by
    intro Δ₁ Δ₂ x y hle hr
    rw [isReachable_iff] at hr ⊢
    obtain ⟨f, g, hfg⟩ := hr
    refine ⟨f, g, fun t ht => ?_⟩
    have h := (isFreePoint_iff P Q _ _ _).mp ((mem_freeSpace_iff P Q _ _).mp (hfg t ht))
    rw [mem_freeSpace_iff, isFreePoint_iff]
    exact ⟨h.1, h.2.1, le_trans h.2.2 hle⟩
  by_cases hx : st.ix < P.numEdges
  · by_cases hy : st.iy < Q.numEdges
    · have hst' : st' = (by
          classical
          let px := (P.edge ⟨st.ix, hx⟩).eval st.tx
          let qy := (Q.edge ⟨st.iy, hy⟩).eval st.ty
          let px' := (P.edge ⟨st.ix, hx⟩).finish
          let qy' := (Q.edge ⟨st.iy, hy⟩).finish
          let θx := (pointToSegmentParamM px px' qy').ret
          let θy := (pointToSegmentParamM qy qy' px').ret
          let dx := dist ((Segment.mk px px').eval θx) qy'
          let dy := dist px' ((Segment.mk qy qy').eval θy)
          exact if dx ≤ dy then
            let (ix', tx') := advanceCoord st.ix st.tx θx
            ⟨ix', tx', st.iy + 1, 0, max st.dAcc dx⟩
          else
            let (iy', ty') := advanceCoord st.iy st.ty θy
            ⟨st.ix + 1, 0, iy', ty', max st.dAcc dy⟩) := by
        dsimp only [st', greedyStepM]
        rw [dite_eq_left hx, dite_eq_left hy]
        classical
        simp only [TimeM.ret_bind, evalSegmentM_ret, distM_ret]
        split_ifs <;> simp only [TimeM.ret_pure]
      set px := (P.edge ⟨st.ix, hx⟩).eval st.tx
      set qy := (Q.edge ⟨st.iy, hy⟩).eval st.ty
      set px' := (P.edge ⟨st.ix, hx⟩).finish
      set qy' := (Q.edge ⟨st.iy, hy⟩).finish
      set θx := (pointToSegmentParamM px px' qy').ret
      set θy := (pointToSegmentParamM qy qy' px').ret
      set dx := dist ((Segment.mk px px').eval θx) qy'
      set dy := dist px' ((Segment.mk qy qy').eval θy)
      have hθx := pointToSegmentParamM_ret_mem px px' qy'
      have hθy := pointToSegmentParamM_ret_mem qy qy' px'
      have hQend : Q.eval ((st.iy + 1 : ℕ) : ℝ) = qy' := by
        have hmem : ((st.iy + 1 : ℕ) : ℝ) ∈ Set.Icc (st.iy : ℝ) ((st.iy : ℝ) + 1) := by
          push_cast; exact ⟨by linarith, le_rfl⟩
        rw [Q.eval_of_mem_edge ⟨st.iy, hy⟩ hmem]
        have : ((st.iy + 1 : ℕ) : ℝ) - (st.iy : ℝ) = 1 := by push_cast; ring
        rw [this, Segment.eval_one]
      have hPend : P.eval ((st.ix + 1 : ℕ) : ℝ) = px' := by
        have hmem : ((st.ix + 1 : ℕ) : ℝ) ∈ Set.Icc (st.ix : ℝ) ((st.ix : ℝ) + 1) := by
          push_cast; exact ⟨by linarith, le_rfl⟩
        rw [P.eval_of_mem_edge ⟨st.ix, hx⟩ hmem]
        have : ((st.ix + 1 : ℕ) : ℝ) - (st.ix : ℝ) = 1 := by push_cast; ring
        rw [this, Segment.eval_one]
      by_cases hle : dx ≤ dy
      · have hst'Eq : st' = ⟨(advanceCoord st.ix st.tx θx).1, (advanceCoord st.ix st.tx θx).2,
            st.iy + 1, 0, max st.dAcc dx⟩ := by
          rw [hst', ite_eq_left hle]
        have hadv := advanceCoord_valid hx hv.2.1 hv.2.2.1 hθx
        have hv' : st'.Valid P Q := by
          rw [hst'Eq]; unfold GreedyState.Valid; dsimp only
          exact ⟨hadv.1, hadv.2.1, hadv.2.2.1, hadv.2.2.2.1,
            by omega, le_rfl, by norm_num, fun _ => rfl⟩
        have hparam : st'.xParam = st.xParam + θx * (1 - st.tx) := by
          rw [hst'Eq]; exact advanceCoord_param st.ix st.tx θx
        have hyParam : st'.yParam = ((st.iy + 1 : ℕ) : ℝ) := by
          rw [hst'Eq]; simp [GreedyState.yParam]
        have hxLe : st.xParam ≤ st'.xParam := by
          rw [hparam]; nlinarith [hθx.1, hv.2.2.1]
        have hyLe : st.yParam ≤ st'.yParam := by
          rw [hyParam]; dsimp [GreedyState.yParam]; push_cast; linarith [hv.2.2.2.2.2.2.1]
        have hxIn : st'.xParam ∈ Set.Icc (st.ix : ℝ) ((st.ix : ℝ) + 1) := by
          rw [hparam]; dsimp [GreedyState.xParam]
          exact ⟨by nlinarith [hv.2.1, hθx.1, hv.2.2.1], by nlinarith [hθx.2, hv.2.2.1]⟩
        have hEvX : P.eval st'.xParam = (Segment.mk px px').eval θx := by
          rw [hparam, GreedyState.xParam, add_assoc,
            eval_edge_param P hx ⟨by nlinarith [hv.2.1, hθx.1, hv.2.2.1],
              by nlinarith [hθx.2, hv.2.2.1]⟩,
            ← segment_subeval (P.edge ⟨st.ix, hx⟩) st.tx θx]
        have hd_le : dist (P.eval st'.xParam) (Q.eval st'.yParam) ≤ st'.dAcc := by
          rw [hEvX, hyParam, hQend, hst'Eq]; exact le_max_right _ _
        refine ⟨hv', by rw [hst'Eq]; dsimp only [θx]; omega,
          by rw [hst'Eq]; exact le_max_left _ _, ?_⟩
        refine (hreach_mono (by rw [hst'Eq]; exact le_max_left _ _) hreach).extend_cell
          (GreedyState.xParam_mem hv).1 (GreedyState.yParam_mem hv).1 hxLe hyLe
          (GreedyState.xParam_mem hv').2 (GreedyState.yParam_mem hv').2
          (Or.inr ⟨⟨st.ix, hx⟩, ⟨by dsimp [GreedyState.xParam]; linarith [hv.2.1],
            by dsimp [GreedyState.xParam]; linarith [hv.2.2.1]⟩, hxIn⟩)
          (Or.inr ⟨⟨st.iy, hy⟩, ⟨by dsimp [GreedyState.yParam]; linarith [hv.2.2.2.2.2.1],
            by dsimp [GreedyState.yParam]; linarith [hv.2.2.2.2.2.2.1]⟩,
            ⟨by rw [hyParam]; push_cast; linarith, by rw [hyParam]; push_cast; rfl⟩⟩) hd_le
      · have hst'Eq : st' = ⟨st.ix + 1, 0, (advanceCoord st.iy st.ty θy).1,
            (advanceCoord st.iy st.ty θy).2, max st.dAcc dy⟩ := by
          rw [hst', ite_eq_right hle]
        have hadv := advanceCoord_valid hy hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1 hθy
        have hv' : st'.Valid P Q := by
          rw [hst'Eq]; unfold GreedyState.Valid; dsimp only
          exact ⟨by omega, le_rfl, by norm_num, fun _ => rfl,
            hadv.1, hadv.2.1, hadv.2.2.1, hadv.2.2.2.1⟩
        have hparam : st'.yParam = st.yParam + θy * (1 - st.ty) := by
          rw [hst'Eq]; exact advanceCoord_param st.iy st.ty θy
        have hxParam : st'.xParam = ((st.ix + 1 : ℕ) : ℝ) := by
          rw [hst'Eq]; simp [GreedyState.xParam]
        have hxLe : st.xParam ≤ st'.xParam := by
          rw [hxParam]; dsimp [GreedyState.xParam]; push_cast; linarith [hv.2.2.1]
        have hyLe : st.yParam ≤ st'.yParam := by
          rw [hparam]; nlinarith [hθy.1, hv.2.2.2.2.2.2.1]
        have hyIn : st'.yParam ∈ Set.Icc (st.iy : ℝ) ((st.iy : ℝ) + 1) := by
          rw [hparam]; dsimp [GreedyState.yParam]
          exact ⟨by nlinarith [hv.2.2.2.2.2.1, hθy.1, hv.2.2.2.2.2.2.1],
            by nlinarith [hθy.2, hv.2.2.2.2.2.2.1]⟩
        have hEvY : Q.eval st'.yParam = (Segment.mk qy qy').eval θy := by
          rw [hparam, GreedyState.yParam, add_assoc,
            eval_edge_param Q hy ⟨by nlinarith [hv.2.2.2.2.2.1, hθy.1, hv.2.2.2.2.2.2.1],
              by nlinarith [hθy.2, hv.2.2.2.2.2.2.1]⟩,
            ← segment_subeval (Q.edge ⟨st.iy, hy⟩) st.ty θy]
        have hd_le : dist (P.eval st'.xParam) (Q.eval st'.yParam) ≤ st'.dAcc := by
          rw [hxParam, hPend, hEvY, hst'Eq]; exact le_max_right _ _
        refine ⟨hv', by rw [hst'Eq]; dsimp only [θy]; omega,
          by rw [hst'Eq]; exact le_max_left _ _, ?_⟩
        refine (hreach_mono (by rw [hst'Eq]; exact le_max_left _ _) hreach).extend_cell
          (GreedyState.xParam_mem hv).1 (GreedyState.yParam_mem hv).1 hxLe hyLe
          (GreedyState.xParam_mem hv').2 (GreedyState.yParam_mem hv').2
          (Or.inr ⟨⟨st.ix, hx⟩, ⟨by dsimp [GreedyState.xParam]; linarith [hv.2.1],
            by dsimp [GreedyState.xParam]; linarith [hv.2.2.1]⟩,
            ⟨by rw [hxParam]; push_cast; linarith, by rw [hxParam]; push_cast; rfl⟩⟩)
          (Or.inr ⟨⟨st.iy, hy⟩, ⟨by dsimp [GreedyState.yParam]; linarith [hv.2.2.2.2.2.1],
            by dsimp [GreedyState.yParam]; linarith [hv.2.2.2.2.2.2.1]⟩, hyIn⟩) hd_le
    · have hiyEq : st.iy = Q.numEdges := by have := hv.2.2.2.2.1; omega
      have hty0 : st.ty = 0 := hv.2.2.2.2.2.2.2 hiyEq
      have hst'Eq : st' = ⟨st.ix + 1, 0, st.iy, 0,
          max st.dAcc (dist (P.edge ⟨st.ix, hx⟩).finish
            (Q.vertex ⟨Q.numVertices - 1, Nat.sub_lt Q.numVertices_pos Nat.zero_lt_one⟩))⟩ := by
        dsimp only [st', greedyStepM]
        rw [dite_eq_left hx, dite_eq_right hy]
        simp only [TimeM.ret_bind, TimeM.ret_pure, distM_ret]
      have hv' : st'.Valid P Q := by
        rw [hst'Eq]; unfold GreedyState.Valid; dsimp only
        exact ⟨by omega, le_rfl, by norm_num, fun _ => rfl, hv.2.2.2.2.1, le_rfl,
          by norm_num, fun _ => rfl⟩
      have hxParam : st'.xParam = ((st.ix + 1 : ℕ) : ℝ) := by
        rw [hst'Eq]; simp [GreedyState.xParam]
      have hyParam : st'.yParam = st.yParam := by
        rw [hst'Eq]; simp [GreedyState.yParam, hty0]
      have hPend : P.eval ((st.ix + 1 : ℕ) : ℝ) = (P.edge ⟨st.ix, hx⟩).finish := by
        rw [P.eval_of_mem_edge ⟨st.ix, hx⟩ ⟨by push_cast; linarith, by push_cast; rfl⟩]
        have : ((st.ix + 1 : ℕ) : ℝ) - (st.ix : ℝ) = 1 := by push_cast; ring
        rw [this, Segment.eval_one]
      have hQend : Q.eval st'.yParam =
          Q.vertex ⟨Q.numVertices - 1, Nat.sub_lt Q.numVertices_pos Nat.zero_lt_one⟩ := by
        rw [hyParam, GreedyState.yParam, hty0, add_zero, hiyEq, ← PolygonalCurve.paramLen_eq,
          PolygonalCurve.eval_paramLen]
      refine ⟨hv', by rw [hst'Eq]; dsimp only; omega, by rw [hst'Eq]; exact le_max_left _ _, ?_⟩
      refine (hreach_mono (by rw [hst'Eq]; exact le_max_left _ _) hreach).extend_cell
        (GreedyState.xParam_mem hv).1 (GreedyState.yParam_mem hv).1
        (by rw [hxParam]; dsimp [GreedyState.xParam]; push_cast; linarith [hv.2.2.1])
        (by rw [hyParam]) (GreedyState.xParam_mem hv').2 (GreedyState.yParam_mem hv').2
        (Or.inr ⟨⟨st.ix, hx⟩, ⟨by dsimp [GreedyState.xParam]; linarith [hv.2.1],
          by dsimp [GreedyState.xParam]; linarith [hv.2.2.1]⟩,
          ⟨by rw [hxParam]; push_cast; linarith, by rw [hxParam]; push_cast; rfl⟩⟩)
        (Or.inl hyParam.symm) ?_
      rw [hxParam, hPend, hQend, hst'Eq]; exact le_max_right _ _
  · have hixEq : st.ix = P.numEdges := by have := hv.1; omega
    have htx0 : st.tx = 0 := hv.2.2.2.1 hixEq
    have hy : st.iy < Q.numEdges := by have := hv.2.2.2.2.1; omega
    have hst'Eq : st' = ⟨st.ix, 0, st.iy + 1, 0,
        max st.dAcc (dist
          (P.vertex ⟨P.numVertices - 1, Nat.sub_lt P.numVertices_pos Nat.zero_lt_one⟩)
          (Q.edge ⟨st.iy, hy⟩).finish)⟩ := by
      dsimp only [st', greedyStepM]
      rw [dite_eq_right hx, dite_eq_left hy]
      simp only [TimeM.ret_bind, TimeM.ret_pure, distM_ret]
    have hv' : st'.Valid P Q := by
      rw [hst'Eq]; unfold GreedyState.Valid; dsimp only
      exact ⟨hv.1, le_rfl, by norm_num, fun _ => rfl, by omega, le_rfl, by norm_num, fun _ => rfl⟩
    have hxParam : st'.xParam = st.xParam := by
      rw [hst'Eq]; simp [GreedyState.xParam, htx0]
    have hyParam : st'.yParam = ((st.iy + 1 : ℕ) : ℝ) := by
      rw [hst'Eq]; simp [GreedyState.yParam]
    have hQend : Q.eval ((st.iy + 1 : ℕ) : ℝ) = (Q.edge ⟨st.iy, hy⟩).finish := by
      rw [Q.eval_of_mem_edge ⟨st.iy, hy⟩ ⟨by push_cast; linarith, by push_cast; rfl⟩]
      have : ((st.iy + 1 : ℕ) : ℝ) - (st.iy : ℝ) = 1 := by push_cast; ring
      rw [this, Segment.eval_one]
    have hPend : P.eval st'.xParam =
        P.vertex ⟨P.numVertices - 1, Nat.sub_lt P.numVertices_pos Nat.zero_lt_one⟩ := by
      rw [hxParam, GreedyState.xParam, htx0, add_zero, hixEq, ← PolygonalCurve.paramLen_eq,
        PolygonalCurve.eval_paramLen]
    refine ⟨hv', by rw [hst'Eq]; dsimp only; omega, by rw [hst'Eq]; exact le_max_left _ _, ?_⟩
    refine (hreach_mono (by rw [hst'Eq]; exact le_max_left _ _) hreach).extend_cell
      (GreedyState.xParam_mem hv).1 (GreedyState.yParam_mem hv).1
      (by rw [hxParam])
      (by rw [hyParam]; dsimp [GreedyState.yParam]; push_cast; linarith [hv.2.2.2.2.2.2.1])
      (GreedyState.xParam_mem hv').2 (GreedyState.yParam_mem hv').2
      (Or.inl hxParam.symm)
      (Or.inr ⟨⟨st.iy, hy⟩, ⟨by dsimp [GreedyState.yParam]; linarith [hv.2.2.2.2.2.1],
        by dsimp [GreedyState.yParam]; linarith [hv.2.2.2.2.2.2.1]⟩,
        ⟨by rw [hyParam]; push_cast; linarith, by rw [hyParam]; push_cast; rfl⟩⟩) ?_
    rw [hyParam, hQend, hPend, hst'Eq]; exact le_max_right _ _

private theorem greedyLoopM_reach {d : ℕ} (P Q : PolygonalCurve d) :
    ∀ (rem : ℕ) (st : GreedyState),
      st.Valid P Q →
      (P.numEdges - st.ix) + (Q.numEdges - st.iy) ≤ rem →
      IsReachable P Q st.dAcc st.xParam st.yParam →
      let fin := (greedyLoopM P Q rem st).ret
      fin.ix = P.numEdges ∧ fin.iy = Q.numEdges ∧ fin.Valid P Q ∧
        IsReachable P Q fin.dAcc P.paramLen Q.paramLen
  | 0, st, hv, hrem, hreach => by
      have hix : st.ix = P.numEdges := by have := hv.1; omega
      have hiy : st.iy = Q.numEdges := by have := hv.2.2.2.2.1; omega
      have hx : st.xParam = P.paramLen := by
        rw [GreedyState.xParam, hv.2.2.2.1 hix, add_zero, hix, PolygonalCurve.paramLen_eq]
      have hy : st.yParam = Q.paramLen := by
        rw [GreedyState.yParam, hv.2.2.2.2.2.2.2 hiy, add_zero, hiy, PolygonalCurve.paramLen_eq]
      simp only [greedyLoopM, TimeM.ret_bind, TimeM.ret_pure]
      exact ⟨hix, hiy, hv, hx ▸ hy ▸ hreach⟩
  | rem + 1, st, hv, hrem, hreach => by
      simp only [greedyLoopM]
      split_ifs with hdone
      · have hx : st.xParam = P.paramLen := by
          rw [GreedyState.xParam, hv.2.2.2.1 hdone.1, add_zero, hdone.1, PolygonalCurve.paramLen_eq]
        have hy : st.yParam = Q.paramLen := by
          rw [GreedyState.yParam, hv.2.2.2.2.2.2.2 hdone.2, add_zero, hdone.2,
            PolygonalCurve.paramLen_eq]
        simp only [TimeM.ret_bind, TimeM.ret_pure]
        exact ⟨hdone.1, hdone.2, hv, hx ▸ hy ▸ hreach⟩
      · simp only [TimeM.ret_bind]
        have hstep := greedyStepM_valid_and_reach P Q hv hdone hreach
        exact greedyLoopM_reach P Q rem (greedyStepM P Q st).ret hstep.1 (by omega) hstep.2.2.2

/-- Lower bound of `ExponentialApprox`: `d_F(P, Q) ≤ (exponentialApproxM P Q).ret`. -/
theorem frechetDist_le_exponentialApprox {d : ℕ} (P Q : PolygonalCurve d) :
    frechetDist P Q ≤ (exponentialApproxM P Q).ret := by
  set d0 := dist (P.vertex ⟨0, P.numVertices_pos⟩) (Q.vertex ⟨0, Q.numVertices_pos⟩)
  have hv0 : (⟨0, 0, 0, 0, d0⟩ : GreedyState).Valid P Q :=
    ⟨Nat.zero_le _, le_rfl, by norm_num, fun _ => rfl,
      Nat.zero_le _, le_rfl, by norm_num, fun _ => rfl⟩
  have hreach0 : IsReachable P Q d0 (0 : ℝ) (0 : ℝ) := by
    rw [isReachable_iff]
    refine ⟨Reparam.linear (le_refl (0 : ℝ)), Reparam.linear (le_refl (0 : ℝ)), fun t ht => ?_⟩
    have h0 : (Reparam.linear (le_refl (0 : ℝ))).toFun t = 0 := by
      have := (Reparam.linear (le_refl (0 : ℝ))).maps_to ht
      linarith [this.1, this.2]
    rw [mem_freeSpace_iff, isFreePoint_iff, h0, PolygonalCurve.eval_zero, PolygonalCurve.eval_zero]
    exact ⟨⟨le_rfl, P.paramLen_nonneg⟩, ⟨le_rfl, Q.paramLen_nonneg⟩, le_rfl⟩
  have hloop := greedyLoopM_reach P Q (P.numEdges + Q.numEdges) ⟨0, 0, 0, 0, d0⟩ hv0
    (by simp) (by simpa [GreedyState.xParam, GreedyState.yParam] using hreach0)
  rw [frechetDist_le_iff_reachable]
  simpa [exponentialApproxM, distM_ret, d0] using hloop.2.2.2

/-! ### Exponential Upper Bound (`5^(n + m) * d_F(P, Q)`) -/

/-- Existence of a monotone continuous suffix matching from `(x, y)` to `(P.paramLen, Q.paramLen)`
with bottleneck cost at most `R`. -/
private def SuffixBound {d : ℕ} (P Q : PolygonalCurve d) (x y R : ℝ) : Prop :=
  ∃ f g : ℝ → ℝ,
    ContinuousOn f (Set.Icc 0 1) ∧ ContinuousOn g (Set.Icc 0 1) ∧
    MonotoneOn f (Set.Icc 0 1) ∧ MonotoneOn g (Set.Icc 0 1) ∧
    f 0 = x ∧ f 1 = P.paramLen ∧ g 0 = y ∧ g 1 = Q.paramLen ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (P.eval (f t)) (Q.eval (g t)) ≤ R

private theorem SuffixBound.symm {d : ℕ} {P Q : PolygonalCurve d} {x y R : ℝ}
    (h : SuffixBound P Q x y R) : SuffixBound Q P y x R := by
  obtain ⟨f, g, hfc, hgc, hfm, hgm, hf0, hf1, hg0, hg1, hdist⟩ := h
  exact ⟨g, f, hgc, hfc, hgm, hfm, hg0, hg1, hf0, hf1, fun t ht => by
    rw [dist_comm]; exact hdist t ht⟩

private theorem SuffixBound.mono_radius {d : ℕ} {P Q : PolygonalCurve d} {x y R₁ R₂ : ℝ}
    (h : SuffixBound P Q x y R₁) (hle : R₁ ≤ R₂) : SuffixBound P Q x y R₂ := by
  obtain ⟨f, g, hfc, hgc, hfm, hgm, hf0, hf1, hg0, hg1, hdist⟩ := h
  exact ⟨f, g, hfc, hgc, hfm, hgm, hf0, hf1, hg0, hg1, fun t ht => le_trans (hdist t ht) hle⟩

private theorem SuffixBound.dist_start {d : ℕ} {P Q : PolygonalCurve d} {x y R : ℝ}
    (h : SuffixBound P Q x y R) : dist (P.eval x) (Q.eval y) ≤ R := by
  obtain ⟨f, g, _, _, _, _, hf0, _, hg0, _, hdist⟩ := h
  have := hdist 0 ⟨le_rfl, by norm_num⟩
  rwa [hf0, hg0] at this

private theorem SuffixBound.restrict {d : ℕ} {P Q : PolygonalCurve d} {R : ℝ}
    {f g : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc 0 1)) (hgc : ContinuousOn g (Set.Icc 0 1))
    (hfm : MonotoneOn f (Set.Icc 0 1)) (hgm : MonotoneOn g (Set.Icc 0 1))
    (hf1 : f 1 = P.paramLen) (hg1 : g 1 = Q.paramLen)
    (hdist : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (P.eval (f t)) (Q.eval (g t)) ≤ R)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    SuffixBound P Q (f τ) (g τ) R := by
  let φ : ℝ → ℝ := fun u => τ + (1 - τ) * u
  have hφ_maps : Set.MapsTo φ (Set.Icc 0 1) (Set.Icc 0 1) := fun u hu =>
    ⟨by dsimp [φ]; nlinarith [hτ.1, hτ.2, hu.1], by dsimp [φ]; nlinarith [hτ.1, hτ.2, hu.2]⟩
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hφ_mono : MonotoneOn φ (Set.Icc 0 1) := fun _ _ _ _ hle => by
    dsimp [φ]; nlinarith [hτ.2]
  refine ⟨fun u => f (φ u), fun u => g (φ u), hfc.comp hφ_cont hφ_maps, hgc.comp hφ_cont hφ_maps,
    fun a ha b hb hle => hfm (hφ_maps ha) (hφ_maps hb) (hφ_mono ha hb hle),
    fun a ha b hb hle => hgm (hφ_maps ha) (hφ_maps hb) (hφ_mono ha hb hle),
    by simp [φ], by simp [φ, hf1], by simp [φ], by simp [φ, hg1],
    fun u hu => hdist (φ u) (hφ_maps hu)⟩

private theorem SuffixBound.prepend_horiz {d : ℕ} {P Q : PolygonalCurve d} {x₀ x₁ y R : ℝ}
    (hx : x₀ ≤ x₁)
    (hsame : ∃ i : Fin P.numEdges,
      x₀ ∈ Set.Icc (i.1 : ℝ) ((i.1 : ℝ) + 1) ∧ x₁ ∈ Set.Icc (i.1 : ℝ) ((i.1 : ℝ) + 1))
    (h0 : dist (P.eval x₀) (Q.eval y) ≤ R)
    (hsuf : SuffixBound P Q x₁ y R) :
    SuffixBound P Q x₀ y R := by
  obtain ⟨f, g, hfc, hgc, hfm, hgm, hf0, hf1, hg0, hg1, hdist⟩ := hsuf
  have h1 : dist (P.eval x₁) (Q.eval y) ≤ R := by
    have := hdist 0 ⟨le_rfl, by norm_num⟩; rwa [hf0, hg0] at this
  let F : ℝ → ℝ := fun u => if u ≤ 1 / 2 then (1 - 2 * u) * x₀ + (2 * u) * x₁ else f (2 * u - 1)
  let G : ℝ → ℝ := fun u => if u ≤ 1 / 2 then y else g (2 * u - 1)
  have hF_left : Set.EqOn F (fun u => (1 - 2 * u) * x₀ + (2 * u) * x₁) (Set.Icc 0 (1 / 2)) :=
    fun u hu => ite_eq_left hu.2
  have hF_right : Set.EqOn F (fun u => f (2 * u - 1)) (Set.Icc (1 / 2) 1) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with hEq | hlt
    · rw [← hEq]; dsimp [F]; rw [ite_eq_left le_rfl]; norm_num; exact hf0.symm
    · dsimp [F]; rw [ite_eq_right (not_le.mpr hlt)]
  have hG_left : Set.EqOn G (fun _ => y) (Set.Icc 0 (1 / 2)) :=
    fun u hu => ite_eq_left hu.2
  have hG_right : Set.EqOn G (fun u => g (2 * u - 1)) (Set.Icc (1 / 2) 1) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with hEq | hlt
    · rw [← hEq]; dsimp [G]; rw [ite_eq_left le_rfl]; norm_num; exact hg0.symm
    · dsimp [G]; rw [ite_eq_right (not_le.mpr hlt)]
  have hunion : Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 / 2) 1 = Set.Icc 0 1 :=
    Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  have hmaps : Set.MapsTo (fun u : ℝ => 2 * u - 1) (Set.Icc (1 / 2) 1) (Set.Icc 0 1) :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hFc : ContinuousOn F (Set.Icc 0 1) := by
    rw [← hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (by fun_prop :
        Continuous fun u : ℝ => (1 - 2 * u) * x₀ + (2 * u) * x₁).continuousOn.congr hF_left
    · exact (hfc.comp (by fun_prop : Continuous fun u : ℝ => 2 * u - 1).continuousOn hmaps).congr
        hF_right
  have hGc : ContinuousOn G (Set.Icc 0 1) := by
    rw [← hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact continuousOn_const.congr hG_left
    · exact (hgc.comp (by fun_prop : Continuous fun u : ℝ => 2 * u - 1).continuousOn hmaps).congr
        hG_right
  have hFm : MonotoneOn F (Set.Icc 0 1) := by
    intro a ha b hb hab
    rcases le_total a (1 / 2) with haL | haR <;> rcases le_total b (1 / 2) with hbL | hbR
    · rw [hF_left ⟨ha.1, haL⟩, hF_left ⟨hb.1, hbL⟩]; nlinarith
    · rw [hF_left ⟨ha.1, haL⟩, hF_right ⟨hbR, hb.2⟩]
      have h1 : (1 - 2 * a) * x₀ + 2 * a * x₁ ≤ x₁ := by nlinarith [ha.1]
      have h2 : x₁ ≤ f (2 * b - 1) := by
        rw [← hf0]; exact hfm ⟨le_rfl, by norm_num⟩ (hmaps ⟨hbR, hb.2⟩) (by linarith)
      linarith
    · have hEq : a = b := by linarith
      rw [hEq]
    · rw [hF_right ⟨haR, ha.2⟩, hF_right ⟨hbR, hb.2⟩]
      exact hfm (hmaps ⟨haR, ha.2⟩) (hmaps ⟨hbR, hb.2⟩) (by linarith)
  have hGm : MonotoneOn G (Set.Icc 0 1) := by
    intro a ha b hb hab
    rcases le_total a (1 / 2) with haL | haR <;> rcases le_total b (1 / 2) with hbL | hbR
    · rw [hG_left ⟨ha.1, haL⟩, hG_left ⟨hb.1, hbL⟩]
    · rw [hG_left ⟨ha.1, haL⟩, hG_right ⟨hbR, hb.2⟩, ← hg0]
      exact hgm ⟨le_rfl, by norm_num⟩ (hmaps ⟨hbR, hb.2⟩) (by linarith)
    · have hEq : a = b := by linarith
      rw [hEq]
    · rw [hG_right ⟨haR, ha.2⟩, hG_right ⟨hbR, hb.2⟩]
      exact hgm (hmaps ⟨haR, ha.2⟩) (hmaps ⟨hbR, hb.2⟩) (by linarith)
  refine ⟨F, G, hFc, hGc, hFm, hGm, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [F]; rw [ite_eq_left (by norm_num)]; ring
  · dsimp [F]; rw [ite_eq_right (by norm_num)]; norm_num; exact hf1
  · dsimp [G]; rw [ite_eq_left (by norm_num)]
  · dsimp [G]; rw [ite_eq_right (by norm_num)]; norm_num; exact hg1
  · intro u hu
    rcases le_total u (1 / 2) with huL | huR
    · rw [hF_left ⟨hu.1, huL⟩, hG_left ⟨hu.1, huL⟩]
      have hcomb : (1 - 2 * u) * y + 2 * u * y = y := by ring
      rw [← hcomb]
      exact dist_eval_convexComb_le P Q (by linarith [hu.1]) (by linarith) (Or.inr hsame)
        (Or.inl rfl) h0 h1
    · rw [hF_right ⟨huR, hu.2⟩, hG_right ⟨huR, hu.2⟩]
      exact hdist (2 * u - 1) (hmaps ⟨huR, hu.2⟩)

/-- Exact 3-factor bound on the opposite corner `(ix + 1, iy + 1)` from the algebraic identity
`(1 - lam*μ)(a + u - v) = (1 - lam)(a + u - μv) + (1 - μ)(a + lam*u - v) - (1 - lam)(1 - μ)a`. -/
private theorem corner_dist_le_three_mul {d : ℕ}
    {p₀ p₁ q₀ q₁ : EuclideanSpace ℝ (Fin d)} {lam μ R : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (h00 : dist p₀ q₀ ≤ R)
    (h1μ : dist p₁ ((Segment.mk q₀ q₁).eval μ) ≤ R)
    (hlam1 : dist ((Segment.mk p₀ p₁).eval lam) q₁ ≤ R) :
    dist p₁ q₁ ≤ 3 * R := by
  have hR : 0 ≤ R := le_trans dist_nonneg h00
  by_cases hlam1Eq : lam = 1
  · subst hlam1Eq; simpa [Segment.eval_one] using le_trans hlam1 (by linarith)
  · by_cases hμ1Eq : μ = 1
    · subst hμ1Eq; simpa [Segment.eval_one] using le_trans h1μ (by linarith)
    · have hlamlt : lam < 1 := lt_of_le_of_ne hlam.2 hlam1Eq
      have hμlt : μ < 1 := lt_of_le_of_ne hμ.2 hμ1Eq
      have hden : 0 < 1 - lam * μ := by nlinarith [hlam.1, hμ.1]
      set a := p₀ - q₀
      set u := p₁ - p₀
      set v := q₁ - q₀
      have hvec1 : p₁ - q₁ = a + u - v := by dsimp [a, u, v]; module
      have hvec2 : p₁ - (Segment.mk q₀ q₁).eval μ = a + u - μ • v := by
        rw [Segment.eval_eq]; dsimp [a, u, v]; module
      have hvec3 : (Segment.mk p₀ p₁).eval lam - q₁ = a + lam • u - v := by
        rw [Segment.eval_eq]; dsimp [a, u, v]; module
      have hid : (1 - lam * μ) • (a + u - v) =
          (1 - lam) • (a + u - μ • v) + (1 - μ) • (a + lam • u - v) -
            ((1 - lam) * (1 - μ)) • a := by
        module
      have hna : ‖a‖ ≤ R := by rwa [← dist_eq_norm]
      have hn1 : ‖a + u - μ • v‖ ≤ R := by rwa [← hvec2, ← dist_eq_norm]
      have hn2 : ‖a + lam • u - v‖ ≤ R := by rwa [← hvec3, ← dist_eq_norm]
      have hnorm : (1 - lam * μ) * dist p₁ q₁ ≤
          ((1 - lam) + (1 - μ) + (1 - lam) * (1 - μ)) * R := by
        rw [dist_eq_norm, hvec1]
        calc
          (1 - lam * μ) * ‖a + u - v‖ = ‖(1 - lam * μ) • (a + u - v)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hden.le]
          _ = ‖((1 - lam) • (a + u - μ • v) + (1 - μ) • (a + lam • u - v)) -
                ((1 - lam) * (1 - μ)) • a‖ := by rw [hid]
          _ ≤ ‖(1 - lam) • (a + u - μ • v) + (1 - μ) • (a + lam • u - v)‖ +
                ‖((1 - lam) * (1 - μ)) • a‖ := norm_sub_le _ _
          _ ≤ ‖(1 - lam) • (a + u - μ • v)‖ + ‖(1 - μ) • (a + lam • u - v)‖ +
                ‖((1 - lam) * (1 - μ)) • a‖ := by gcongr; exact norm_add_le _ _
          _ = (1 - lam) * ‖a + u - μ • v‖ + (1 - μ) * ‖a + lam • u - v‖ +
                ((1 - lam) * (1 - μ)) * ‖a‖ := by
            rw [norm_smul, norm_smul, norm_smul,
              Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg (mul_nonneg (by linarith) (by linarith))]
          _ ≤ (1 - lam) * R + (1 - μ) * R + ((1 - lam) * (1 - μ)) * R := by
            nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - lam) (by linarith : 0 ≤ 1 - μ)]
          _ = ((1 - lam) + (1 - μ) + (1 - lam) * (1 - μ)) * R := by ring
      have hcoef : (1 - lam) + (1 - μ) + (1 - lam) * (1 - μ) ≤ 3 * (1 - lam * μ) := by
        nlinarith [hlam.1, hμ.1]
      have hmul : (1 - lam * μ) * dist p₁ q₁ ≤ (1 - lam * μ) * (3 * R) := by nlinarith
      exact le_of_mul_le_mul_left hmul hden

/-- Lift a suffix matching from `(x₁, y₁)` to `(x₁, yTarget)` (when `y₁ ≤ yTarget ≤ iy + 1` on
edge `iy` of `Q`) by clamping `g` below at `yTarget`. -/
private theorem SuffixBound.clamp_right_edge {d : ℕ} {P Q : PolygonalCurve d}
    {x₁ y₁ yTarget R D : ℝ} (j : Fin Q.numEdges)
    (hy₁ : y₁ ∈ Set.Icc (j.1 : ℝ) ((j.1 : ℝ) + 1))
    (hyT : yTarget ∈ Set.Icc (j.1 : ℝ) ((j.1 : ℝ) + 1))
    (hle : y₁ ≤ yTarget)
    (hsuf : SuffixBound P Q x₁ y₁ R)
    (hD : dist (Q.eval y₁) (Q.eval yTarget) ≤ D) (hDnn : 0 ≤ D) :
    SuffixBound P Q x₁ yTarget (R + D) := by
  obtain ⟨f, g, hfc, hgc, hfm, hgm, hf0, hf1, hg0, hg1, hdist⟩ := hsuf
  let G : ℝ → ℝ := fun u => max yTarget (g u)
  have hyT_le : yTarget ≤ Q.paramLen := by
    rw [PolygonalCurve.paramLen_eq]
    have hcast : (j.1 : ℝ) + 1 ≤ (Q.numEdges : ℝ) := by exact_mod_cast j.2
    linarith [hyT.2]
  refine ⟨f, G, hfc, ContinuousOn.sup continuousOn_const hgc, hfm,
    fun a ha b hb hab => max_le_max_left yTarget (hgm ha hb hab),
    hf0, hf1, by dsimp [G]; rw [hg0, max_eq_left hle],
    by dsimp [G]; rw [hg1, max_eq_right hyT_le], fun u hu => ?_⟩
  rcases le_total yTarget (g u) with hge | hlt
  · dsimp [G]; rw [max_eq_right hge]; linarith [hdist u hu]
  · dsimp [G]; rw [max_eq_left hlt]
    have hgu_ge : y₁ ≤ g u := by rw [← hg0]; exact hgm ⟨le_rfl, by norm_num⟩ hu hu.1
    have hgu_in : g u ∈ Set.Icc (j.1 : ℝ) ((j.1 : ℝ) + 1) :=
      ⟨le_trans hy₁.1 hgu_ge, le_trans hlt hyT.2⟩
    have hqdist : dist (Q.eval (g u)) (Q.eval yTarget) ≤ D := by
      rw [Q.eval_of_mem_edge j hgu_in, Q.eval_of_mem_edge j hyT, Segment.dist_eval_eval]
      have h1 : dist (Q.eval y₁) (Q.eval yTarget) = |yTarget - y₁| * (Q.edge j).length := by
        rw [Q.eval_of_mem_edge j hy₁, Q.eval_of_mem_edge j hyT, Segment.dist_eval_eval,
          show yTarget - (j.1 : ℝ) - (y₁ - (j.1 : ℝ)) = yTarget - y₁ by ring]
      have habs : |yTarget - (j.1 : ℝ) - (g u - (j.1 : ℝ))| ≤ |yTarget - y₁| := by
        rw [show yTarget - (j.1 : ℝ) - (g u - (j.1 : ℝ)) = yTarget - g u by ring,
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      calc
        |yTarget - (j.1 : ℝ) - (g u - (j.1 : ℝ))| * (Q.edge j).length
            ≤ |yTarget - y₁| * (Q.edge j).length :=
          mul_le_mul_of_nonneg_right habs (Q.edge j).length_nonneg
        _ = dist (Q.eval y₁) (Q.eval yTarget) := h1.symm
        _ ≤ D := hD
    calc
      dist (P.eval (f u)) (Q.eval yTarget)
          ≤ dist (P.eval (f u)) (Q.eval (g u)) + dist (Q.eval (g u)) (Q.eval yTarget) :=
        dist_triangle _ _ _
      _ ≤ R + D := add_le_add (hdist u hu) hqdist

/-- Core single-step analysis when the exit time `τ` hits the right boundary `f τ = ix + 1`. -/
private theorem greedyStep_suffix_hit_right {d : ℕ} (P Q : PolygonalCurve d)
    {ix iy : ℕ} {tx ty R : ℝ}
    (hx : ix < P.numEdges) (hy : iy < Q.numEdges)
    (htx0 : 0 ≤ tx) (htx1 : tx < 1) (hty0 : 0 ≤ ty) (hty1 : ty < 1)
    (hR : 0 ≤ R)
    (h00 : dist (P.eval ((ix : ℝ) + tx)) (Q.eval ((iy : ℝ) + ty)) ≤ R)
    {yTau : ℝ} (hyTau_ge : (iy : ℝ) + ty ≤ yTau) (hyTau_le : yTau ≤ (iy : ℝ) + 1)
    (hsufTau : SuffixBound P Q ((ix : ℝ) + 1) yTau R)
    {θx θy : ℝ} (hθx : θx ∈ Set.Icc (0 : ℝ) 1) (hθy : θy ∈ Set.Icc (0 : ℝ) 1)
    (hminY : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      dist (P.eval ((ix : ℝ) + 1))
        ((Segment.mk (Q.eval ((iy : ℝ) + ty)) (Q.eval ((iy : ℝ) + 1))).eval θy) ≤
      dist (P.eval ((ix : ℝ) + 1))
        ((Segment.mk (Q.eval ((iy : ℝ) + ty)) (Q.eval ((iy : ℝ) + 1))).eval s)) :
    let xStar := (ix : ℝ) + tx + θx * (1 - tx)
    let yStar := (iy : ℝ) + ty + θy * (1 - ty)
    let dx := dist (P.eval xStar) (Q.eval ((iy : ℝ) + 1))
    let dy := dist (P.eval ((ix : ℝ) + 1)) (Q.eval yStar)
    (dx ≤ dy → dx ≤ R ∧ SuffixBound P Q xStar ((iy : ℝ) + 1) (5 * R)) ∧
    (¬ dx ≤ dy → dy ≤ R ∧ SuffixBound P Q ((ix : ℝ) + 1) yStar (5 * R)) := by
  intro xStar yStar dx dy
  have h1ty : 0 < 1 - ty := by linarith
  have h1tx : 0 < 1 - tx := by linarith
  have hP0 : P.eval ((ix : ℝ) + tx) = (P.edge ⟨ix, hx⟩).eval tx :=
    eval_edge_param P hx ⟨htx0, htx1.le⟩
  have hP1 : P.eval ((ix : ℝ) + 1) = (P.edge ⟨ix, hx⟩).finish := by
    rw [eval_edge_param P hx ⟨by norm_num, le_rfl⟩, Segment.eval_one]
  have hQ0 : Q.eval ((iy : ℝ) + ty) = (Q.edge ⟨iy, hy⟩).eval ty :=
    eval_edge_param Q hy ⟨hty0, hty1.le⟩
  have hQ1 : Q.eval ((iy : ℝ) + 1) = (Q.edge ⟨iy, hy⟩).finish := by
    rw [eval_edge_param Q hy ⟨by norm_num, le_rfl⟩, Segment.eval_one]
  have hQ_sub : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (Segment.mk (Q.eval ((iy : ℝ) + ty)) (Q.eval ((iy : ℝ) + 1))).eval s =
        Q.eval (((iy : ℝ) + ty) + s * (1 - ty)) := fun s hs => by
    rw [hQ0, hQ1, segment_subeval, add_assoc,
      eval_edge_param Q hy ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩]
  have hP_sub : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (Segment.mk (P.eval ((ix : ℝ) + tx)) (P.eval ((ix : ℝ) + 1))).eval s =
        P.eval (((ix : ℝ) + tx) + s * (1 - tx)) := fun s hs => by
    rw [hP0, hP1, segment_subeval, add_assoc,
      eval_edge_param P hx ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩]
  set μ := (yTau - ((iy : ℝ) + ty)) / (1 - ty)
  have hμ : μ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) h1ty.le, (div_le_one h1ty).mpr (by linarith)⟩
  have hμEq : ((iy : ℝ) + ty) + μ * (1 - ty) = yTau := by
    dsimp [μ]; rw [div_mul_cancel₀ _ (ne_of_gt h1ty)]; ring
  have hdy_le : dy ≤ R := by
    have h1 := hminY μ hμ
    rw [hQ_sub θy hθy, hQ_sub μ hμ, hμEq] at h1
    exact le_trans h1 hsufTau.dist_start
  have hyTau_edge : yTau ∈ Set.Icc (iy : ℝ) ((iy : ℝ) + 1) := ⟨by linarith, hyTau_le⟩
  constructor
  · intro hdxdy
    have hdx_le : dx ≤ R := le_trans hdxdy hdy_le
    refine ⟨hdx_le, ?_⟩
    have hcorner : dist (P.eval ((ix : ℝ) + 1)) (Q.eval ((iy : ℝ) + 1)) ≤ 3 * R := by
      refine corner_dist_le_three_mul hθx hμ h00 ?_ ?_
      · rw [hQ_sub μ hμ, hμEq]; exact hsufTau.dist_start
      · rw [hP_sub θx hθx]; exact hdx_le
    have hQtau1 : dist (Q.eval yTau) (Q.eval ((iy : ℝ) + 1)) ≤ 4 * R := by
      calc
        dist (Q.eval yTau) (Q.eval ((iy : ℝ) + 1))
            ≤ dist (Q.eval yTau) (P.eval ((ix : ℝ) + 1)) +
              dist (P.eval ((ix : ℝ) + 1)) (Q.eval ((iy : ℝ) + 1)) := dist_triangle _ _ _
        _ ≤ R + 3 * R := by
          rw [dist_comm (Q.eval yTau)]; exact add_le_add hsufTau.dist_start hcorner
        _ = 4 * R := by ring
    have hsuf11 : SuffixBound P Q ((ix : ℝ) + 1) ((iy : ℝ) + 1) (5 * R) := by
      have h := hsufTau.clamp_right_edge ⟨iy, hy⟩ hyTau_edge ⟨by linarith, le_rfl⟩ hyTau_le
        hQtau1 (by linarith)
      rwa [show R + 4 * R = 5 * R by ring] at h
    exact hsuf11.prepend_horiz (by dsimp [xStar]; nlinarith [hθx.2])
      ⟨⟨ix, hx⟩, ⟨by dsimp [xStar]; nlinarith [hθx.1], by dsimp [xStar]; nlinarith [hθx.2]⟩,
        ⟨by linarith, le_rfl⟩⟩
      (by linarith)
  · intro _
    refine ⟨hdy_le, ?_⟩
    have hyStar_edge : yStar ∈ Set.Icc (iy : ℝ) ((iy : ℝ) + 1) :=
      ⟨by dsimp [yStar]; nlinarith [hθy.1], by dsimp [yStar]; nlinarith [hθy.2]⟩
    rcases le_total yStar yTau with hle | hge
    · exact (hsufTau.symm.prepend_horiz hle ⟨⟨iy, hy⟩, hyStar_edge, hyTau_edge⟩
        (by rw [dist_comm]; exact hdy_le)).symm.mono_radius (by linarith)
    · have hQdist : dist (Q.eval yTau) (Q.eval yStar) ≤ 2 * R := by
        calc
          dist (Q.eval yTau) (Q.eval yStar)
              ≤ dist (Q.eval yTau) (P.eval ((ix : ℝ) + 1)) +
                dist (P.eval ((ix : ℝ) + 1)) (Q.eval yStar) := dist_triangle _ _ _
          _ ≤ R + R := by rw [dist_comm (Q.eval yTau)]; exact add_le_add hsufTau.dist_start hdy_le
          _ = 2 * R := by ring
      have h := hsufTau.clamp_right_edge ⟨iy, hy⟩ hyTau_edge hyStar_edge hge hQdist (by linarith)
      exact h.mono_radius (by linarith)

/-- One-step invariant for `greedyStepM`: `dAcc' ≤ max dAcc R` and `SuffixBound` at `5 * R`. -/
private theorem greedyStepM_suffix {d : ℕ} (P Q : PolygonalCurve d) {st : GreedyState} {R : ℝ}
    (hv : st.Valid P Q) (hnot : ¬ (st.ix = P.numEdges ∧ st.iy = Q.numEdges))
    (hsuf : SuffixBound P Q st.xParam st.yParam R) :
    let st' := (greedyStepM P Q st).ret
    st'.dAcc ≤ max st.dAcc R ∧ SuffixBound P Q st'.xParam st'.yParam (5 * R) := by
  intro st'
  have hR : 0 ≤ R := le_trans dist_nonneg hsuf.dist_start
  obtain ⟨f, g, hfc, hgc, hfm, hgm, hf0, hf1, hg0, hg1, hdist⟩ := hsuf
  have h00 : dist (P.eval st.xParam) (Q.eval st.yParam) ≤ R := by
    have := hdist 0 ⟨le_rfl, by norm_num⟩; rwa [hf0, hg0] at this
  by_cases hx : st.ix < P.numEdges
  · by_cases hy : st.iy < Q.numEdges
    · have hst' : st' = (by
          classical
          let px := (P.edge ⟨st.ix, hx⟩).eval st.tx
          let qy := (Q.edge ⟨st.iy, hy⟩).eval st.ty
          let px' := (P.edge ⟨st.ix, hx⟩).finish
          let qy' := (Q.edge ⟨st.iy, hy⟩).finish
          let θx := (pointToSegmentParamM px px' qy').ret
          let θy := (pointToSegmentParamM qy qy' px').ret
          let dx := dist ((Segment.mk px px').eval θx) qy'
          let dy := dist px' ((Segment.mk qy qy').eval θy)
          exact if dx ≤ dy then
            let (ix', tx') := advanceCoord st.ix st.tx θx
            ⟨ix', tx', st.iy + 1, 0, max st.dAcc dx⟩
          else
            let (iy', ty') := advanceCoord st.iy st.ty θy
            ⟨st.ix + 1, 0, iy', ty', max st.dAcc dy⟩) := by
        dsimp only [st', greedyStepM]
        rw [dite_eq_left hx, dite_eq_left hy]
        classical
        simp only [TimeM.ret_bind, evalSegmentM_ret, distM_ret]
        split_ifs <;> simp only [TimeM.ret_pure]
      set S : Set ℝ :=
        {t ∈ Set.Icc (0 : ℝ) 1 | (st.ix : ℝ) + 1 ≤ f t ∨ (st.iy : ℝ) + 1 ≤ g t}
      have hS_closed : IsClosed S := by
        have hEq : S = (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' Set.Ici ((st.ix : ℝ) + 1)) ∪
            (Set.Icc (0 : ℝ) 1 ∩ g ⁻¹' Set.Ici ((st.iy : ℝ) + 1)) := by
          ext t; simp [S]
        rw [hEq]
        exact (hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).union
          (hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed fun _ ht => ht.1
      have hS_ne : S.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, Or.inl (by
        rw [hf1, PolygonalCurve.paramLen_eq]; exact_mod_cast hx)⟩
      set τ := sInf S
      have hτ_mem : τ ∈ S := hS_comp.sInf_mem hS_ne
      have hfτ_le : f τ ≤ (st.ix : ℝ) + 1 := by
        by_contra hgt
        push Not at hgt
        have hsub : Set.Icc 0 τ ⊆ Set.Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, le_trans ht.2 hτ_mem.1.2⟩
        have hmem : (st.ix : ℝ) + 1 ∈ Set.Icc (f 0) (f τ) :=
          ⟨by rw [hf0]; dsimp [GreedyState.xParam]; linarith [hv.2.2.1], hgt.le⟩
        obtain ⟨t', ht', hft'⟩ := intermediate_value_Icc hτ_mem.1.1 (hfc.mono hsub) hmem
        have ht'ne : t' ≠ τ := fun hEq => by rw [hEq] at hft'; linarith
        have ht'lt : t' < τ := lt_of_le_of_ne ht'.2 ht'ne
        exact not_le_of_gt ht'lt (csInf_le hS_comp.bddBelow ⟨hsub ht', Or.inl hft'.ge⟩)
      have hgτ_le : g τ ≤ (st.iy : ℝ) + 1 := by
        by_contra hgt
        push Not at hgt
        have hsub : Set.Icc 0 τ ⊆ Set.Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, le_trans ht.2 hτ_mem.1.2⟩
        have hmem : (st.iy : ℝ) + 1 ∈ Set.Icc (g 0) (g τ) :=
          ⟨by rw [hg0]; dsimp [GreedyState.yParam]; linarith [hv.2.2.2.2.2.2.1], hgt.le⟩
        obtain ⟨t', ht', hgt'⟩ := intermediate_value_Icc hτ_mem.1.1 (hgc.mono hsub) hmem
        have ht'ne : t' ≠ τ := fun hEq => by rw [hEq] at hgt'; linarith
        have ht'lt : t' < τ := lt_of_le_of_ne ht'.2 ht'ne
        exact not_le_of_gt ht'lt (csInf_le hS_comp.bddBelow ⟨hsub ht', Or.inr hgt'.ge⟩)
      have hfτ_ge : st.xParam ≤ f τ := by
        rw [← hf0]; exact hfm ⟨le_rfl, by norm_num⟩ hτ_mem.1 hτ_mem.1.1
      have hgτ_ge : st.yParam ≤ g τ := by
        rw [← hg0]; exact hgm ⟨le_rfl, by norm_num⟩ hτ_mem.1 hτ_mem.1.1
      have hsufτ := SuffixBound.restrict hfc hgc hfm hgm hf1 hg1 hdist hτ_mem.1
      set px := (P.edge ⟨st.ix, hx⟩).eval st.tx
      set qy := (Q.edge ⟨st.iy, hy⟩).eval st.ty
      set px' := (P.edge ⟨st.ix, hx⟩).finish
      set qy' := (Q.edge ⟨st.iy, hy⟩).finish
      set θx := (pointToSegmentParamM px px' qy').ret
      set θy := (pointToSegmentParamM qy qy' px').ret
      set dx := dist ((Segment.mk px px').eval θx) qy'
      set dy := dist px' ((Segment.mk qy qy').eval θy)
      have hθx := pointToSegmentParamM_ret_mem px px' qy'
      have hθy := pointToSegmentParamM_ret_mem qy qy' px'
      have hpxEq : px = P.eval ((st.ix : ℝ) + st.tx) :=
        (eval_edge_param P hx ⟨hv.2.1, hv.2.2.1.le⟩).symm
      have hpx'Eq : px' = P.eval ((st.ix : ℝ) + 1) := by
        rw [eval_edge_param P hx ⟨by norm_num, le_rfl⟩, Segment.eval_one]
      have hqyEq : qy = Q.eval ((st.iy : ℝ) + st.ty) :=
        (eval_edge_param Q hy ⟨hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1.le⟩).symm
      have hqy'Eq : qy' = Q.eval ((st.iy : ℝ) + 1) := by
        rw [eval_edge_param Q hy ⟨by norm_num, le_rfl⟩, Segment.eval_one]
      have hdxEq : dx = dist (P.eval ((st.ix : ℝ) + st.tx + θx * (1 - st.tx)))
          (Q.eval ((st.iy : ℝ) + 1)) := by
        dsimp [dx]
        rw [hqy'Eq, segment_subeval (P.edge ⟨st.ix, hx⟩) st.tx θx, add_assoc,
          eval_edge_param P hx ⟨by nlinarith [hv.2.1, hθx.1, hv.2.2.1],
            by nlinarith [hθx.2, hv.2.2.1]⟩]
      have hdyEq : dy = dist (P.eval ((st.ix : ℝ) + 1))
          (Q.eval ((st.iy : ℝ) + st.ty + θy * (1 - st.ty))) := by
        dsimp [dy]
        rw [hpx'Eq, segment_subeval (Q.edge ⟨st.iy, hy⟩) st.ty θy, add_assoc,
          eval_edge_param Q hy ⟨by nlinarith [hv.2.2.2.2.2.1, hθy.1, hv.2.2.2.2.2.2.1],
            by nlinarith [hθy.2, hv.2.2.2.2.2.2.1]⟩]
      rcases hτ_mem.2 with hfHit | hgHit
      · have hfEq : f τ = (st.ix : ℝ) + 1 := le_antisymm hfτ_le hfHit
        have hcore := greedyStep_suffix_hit_right P Q hx hy hv.2.1 hv.2.2.1
          hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1 hR h00 hgτ_ge hgτ_le (hfEq ▸ hsufτ) hθx hθy
          (fun s hs => by
            rw [← hpx'Eq, ← hqyEq, ← hqy'Eq, dist_comm px', dist_comm px']
            exact pointToSegmentParamM_ret_argmin qy qy' px' hs)
        dsimp only at hcore
        dsimp only [θx, θy] at hdxEq hdyEq
        rw [← hdxEq, ← hdyEq] at hcore
        by_cases hle : dx ≤ dy
        · have hres := hcore.1 hle
          have hst'Eq : st' = ⟨(advanceCoord st.ix st.tx θx).1, (advanceCoord st.ix st.tx θx).2,
              st.iy + 1, 0, max st.dAcc dx⟩ := by rw [hst', ite_eq_left hle]
          rw [hst'Eq]
          refine ⟨max_le_max_left st.dAcc hres.1, ?_⟩
          have hxP : (⟨(advanceCoord st.ix st.tx θx).1, (advanceCoord st.ix st.tx θx).2,
              st.iy + 1, 0, max st.dAcc dx⟩ : GreedyState).xParam =
              (st.ix : ℝ) + st.tx + θx * (1 - st.tx) := advanceCoord_param st.ix st.tx θx
          have hyP : (⟨(advanceCoord st.ix st.tx θx).1, (advanceCoord st.ix st.tx θx).2,
              st.iy + 1, 0, max st.dAcc dx⟩ : GreedyState).yParam = (st.iy : ℝ) + 1 := by
            simp [GreedyState.yParam]
          rw [hxP, hyP]; exact hres.2
        · have hres := hcore.2 hle
          have hst'Eq : st' = ⟨st.ix + 1, 0, (advanceCoord st.iy st.ty θy).1,
              (advanceCoord st.iy st.ty θy).2, max st.dAcc dy⟩ := by rw [hst', ite_eq_right hle]
          rw [hst'Eq]
          refine ⟨max_le_max_left st.dAcc hres.1, ?_⟩
          have hxP : (⟨st.ix + 1, 0, (advanceCoord st.iy st.ty θy).1,
              (advanceCoord st.iy st.ty θy).2, max st.dAcc dy⟩ : GreedyState).xParam =
              (st.ix : ℝ) + 1 := by simp [GreedyState.xParam]
          have hyP : (⟨st.ix + 1, 0, (advanceCoord st.iy st.ty θy).1,
              (advanceCoord st.iy st.ty θy).2, max st.dAcc dy⟩ : GreedyState).yParam =
              (st.iy : ℝ) + st.ty + θy * (1 - st.ty) := advanceCoord_param st.iy st.ty θy
          rw [hxP, hyP]; exact hres.2
      · have hgEq : g τ = (st.iy : ℝ) + 1 := le_antisymm hgτ_le hgHit
        have hcore := greedyStep_suffix_hit_right Q P hy hx hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1
          hv.2.1 hv.2.2.1 hR (by rw [dist_comm]; exact h00) hfτ_ge hfτ_le
          ((hgEq ▸ hsufτ).symm) hθy hθx
          (fun s hs => by
            rw [← hqy'Eq, ← hpxEq, ← hpx'Eq, dist_comm qy', dist_comm qy']
            exact pointToSegmentParamM_ret_argmin px px' qy' hs)
        have hdxSym : dist (Q.eval ((st.iy : ℝ) + 1))
            (P.eval ((st.ix : ℝ) + st.tx + θx * (1 - st.tx))) = dx := by
          rw [dist_comm, hdxEq]
        have hdySym : dist (Q.eval ((st.iy : ℝ) + st.ty + θy * (1 - st.ty)))
            (P.eval ((st.ix : ℝ) + 1)) = dy := by
          rw [dist_comm, hdyEq]
        dsimp only at hcore
        dsimp only [θx, θy] at hdxSym hdySym
        rw [hdxSym, hdySym] at hcore
        by_cases hle : dx ≤ dy
        · have hst'Eq : st' = ⟨(advanceCoord st.ix st.tx θx).1, (advanceCoord st.ix st.tx θx).2,
              st.iy + 1, 0, max st.dAcc dx⟩ := by rw [hst', ite_eq_left hle]
          have hres : dx ≤ R ∧ SuffixBound Q P ((st.iy : ℝ) + 1)
              ((st.ix : ℝ) + st.tx + θx * (1 - st.tx)) (5 * R) := by
            rcases lt_or_eq_of_le hle with hlt | hEq
            · exact hcore.2 (not_le_of_gt hlt)
            · have h1 := hcore.1 hEq.symm.le
              have hdxR : dx ≤ R := by linarith
              set xStar := (st.ix : ℝ) + st.tx + θx * (1 - st.tx)
              have hxStar_edge : xStar ∈ Set.Icc (st.ix : ℝ) ((st.ix : ℝ) + 1) :=
                ⟨by dsimp [xStar]; nlinarith [hv.2.1, hθx.1, hv.2.2.1],
                  by dsimp [xStar]; nlinarith [hθx.2, hv.2.2.1]⟩
              have hfτ_edge : f τ ∈ Set.Icc (st.ix : ℝ) ((st.ix : ℝ) + 1) :=
                ⟨by dsimp [GreedyState.xParam] at hfτ_ge; linarith [hv.2.1], hfτ_le⟩
              refine ⟨hdxR, ?_⟩
              rcases le_total xStar (f τ) with hle' | hge'
              · exact ((hgEq ▸ hsufτ).prepend_horiz hle' ⟨⟨st.ix, hx⟩, hxStar_edge, hfτ_edge⟩
                  (by rwa [← hdxEq])).symm.mono_radius (by linarith)
              · have hPdist : dist (P.eval (f τ)) (P.eval xStar) ≤ 2 * R := by
                  calc
                    dist (P.eval (f τ)) (P.eval xStar)
                        ≤ dist (P.eval (f τ)) (Q.eval ((st.iy : ℝ) + 1)) +
                          dist (Q.eval ((st.iy : ℝ) + 1)) (P.eval xStar) := dist_triangle _ _ _
                    _ ≤ R + R := by
                      rw [dist_comm (Q.eval ((st.iy : ℝ) + 1)), ← hdxEq]
                      exact add_le_add (hgEq ▸ hsufτ).dist_start hdxR
                    _ = 2 * R := by ring
                exact ((hgEq ▸ hsufτ).symm.clamp_right_edge ⟨st.ix, hx⟩ hfτ_edge hxStar_edge hge'
                  hPdist (by linarith)).mono_radius (by linarith)
          rw [hst'Eq]
          refine ⟨max_le_max_left st.dAcc hres.1, ?_⟩
          have hxP : (⟨(advanceCoord st.ix st.tx θx).1, (advanceCoord st.ix st.tx θx).2,
              st.iy + 1, 0, max st.dAcc dx⟩ : GreedyState).xParam =
              (st.ix : ℝ) + st.tx + θx * (1 - st.tx) := advanceCoord_param st.ix st.tx θx
          have hyP : (⟨(advanceCoord st.ix st.tx θx).1, (advanceCoord st.ix st.tx θx).2,
              st.iy + 1, 0, max st.dAcc dx⟩ : GreedyState).yParam = (st.iy : ℝ) + 1 := by
            simp [GreedyState.yParam]
          rw [hxP, hyP]; exact hres.2.symm
        · have hres := hcore.1 (le_of_lt (not_le.mp hle))
          have hst'Eq : st' = ⟨st.ix + 1, 0, (advanceCoord st.iy st.ty θy).1,
              (advanceCoord st.iy st.ty θy).2, max st.dAcc dy⟩ := by rw [hst', ite_eq_right hle]
          rw [hst'Eq]
          refine ⟨max_le_max_left st.dAcc hres.1, ?_⟩
          have hxP : (⟨st.ix + 1, 0, (advanceCoord st.iy st.ty θy).1,
              (advanceCoord st.iy st.ty θy).2, max st.dAcc dy⟩ : GreedyState).xParam =
              (st.ix : ℝ) + 1 := by simp [GreedyState.xParam]
          have hyP : (⟨st.ix + 1, 0, (advanceCoord st.iy st.ty θy).1,
              (advanceCoord st.iy st.ty θy).2, max st.dAcc dy⟩ : GreedyState).yParam =
              (st.iy : ℝ) + st.ty + θy * (1 - st.ty) := advanceCoord_param st.iy st.ty θy
          rw [hxP, hyP]; exact hres.2.symm
    · have hiyEq : st.iy = Q.numEdges := by have := hv.2.2.2.2.1; omega
      have hty0 : st.ty = 0 := hv.2.2.2.2.2.2.2 hiyEq
      have hst'Eq : st' = ⟨st.ix + 1, 0, st.iy, 0,
          max st.dAcc (dist (P.edge ⟨st.ix, hx⟩).finish
            (Q.vertex ⟨Q.numVertices - 1, Nat.sub_lt Q.numVertices_pos Nat.zero_lt_one⟩))⟩ := by
        dsimp only [st', greedyStepM]
        rw [dite_eq_left hx, dite_eq_right hy]
        simp only [TimeM.ret_bind, TimeM.ret_pure, distM_ret]
      have hmem : (st.ix : ℝ) + 1 ∈ Set.Icc (f 0) (f 1) := by
        rw [hf0, hf1, PolygonalCurve.paramLen_eq]
        exact ⟨by dsimp [GreedyState.xParam]; linarith [hv.2.2.1], by exact_mod_cast hx⟩
      obtain ⟨τ, hτ, hfτ⟩ := intermediate_value_Icc (by norm_num) hfc hmem
      have hgτ : g τ = Q.paramLen := by
        have h1 : Q.paramLen ≤ g τ := by
          have h0 : g 0 = Q.paramLen := by
            rw [hg0, GreedyState.yParam, hty0, add_zero, hiyEq, PolygonalCurve.paramLen_eq]
          rw [← h0]; exact hgm ⟨le_rfl, by norm_num⟩ hτ hτ.1
        have h2 : g τ ≤ Q.paramLen := by
          rw [← hg1]; exact hgm hτ ⟨by norm_num, le_rfl⟩ hτ.2
        exact le_antisymm h2 h1
      have hPend : P.eval ((st.ix : ℝ) + 1) = (P.edge ⟨st.ix, hx⟩).finish := by
        rw [eval_edge_param P hx ⟨by norm_num, le_rfl⟩, Segment.eval_one]
      have hdNew : dist (P.edge ⟨st.ix, hx⟩).finish
          (Q.vertex ⟨Q.numVertices - 1, Nat.sub_lt Q.numVertices_pos Nat.zero_lt_one⟩) ≤ R := by
        have := hdist τ hτ
        rwa [hfτ, hgτ, hPend, PolygonalCurve.eval_paramLen] at this
      rw [hst'Eq]
      refine ⟨max_le_max_left st.dAcc hdNew, ?_⟩
      simp only [GreedyState.xParam, GreedyState.yParam, Nat.cast_add, Nat.cast_one, add_zero,
        hiyEq, ← PolygonalCurve.paramLen_eq]
      have hsufτ := SuffixBound.restrict hfc hgc hfm hgm hf1 hg1 hdist hτ
      rw [hfτ, hgτ] at hsufτ
      exact hsufτ.mono_radius (by linarith)
  · have hixEq : st.ix = P.numEdges := by have := hv.1; omega
    have htx0 : st.tx = 0 := hv.2.2.2.1 hixEq
    have hy : st.iy < Q.numEdges := by have := hv.2.2.2.2.1; omega
    have hst'Eq : st' = ⟨st.ix, 0, st.iy + 1, 0,
        max st.dAcc (dist
          (P.vertex ⟨P.numVertices - 1, Nat.sub_lt P.numVertices_pos Nat.zero_lt_one⟩)
          (Q.edge ⟨st.iy, hy⟩).finish)⟩ := by
      dsimp only [st', greedyStepM]
      rw [dite_eq_right hx, dite_eq_left hy]
      simp only [TimeM.ret_bind, TimeM.ret_pure, distM_ret]
    have hmem : (st.iy : ℝ) + 1 ∈ Set.Icc (g 0) (g 1) := by
      rw [hg0, hg1, PolygonalCurve.paramLen_eq]
      exact ⟨by dsimp [GreedyState.yParam]; linarith [hv.2.2.2.2.2.2.1], by exact_mod_cast hy⟩
    obtain ⟨τ, hτ, hgτ⟩ := intermediate_value_Icc (by norm_num) hgc hmem
    have hfτ : f τ = P.paramLen := by
      have h1 : P.paramLen ≤ f τ := by
        have h0 : f 0 = P.paramLen := by
          rw [hf0, GreedyState.xParam, htx0, add_zero, hixEq, PolygonalCurve.paramLen_eq]
        rw [← h0]; exact hfm ⟨le_rfl, by norm_num⟩ hτ hτ.1
      have h2 : f τ ≤ P.paramLen := by
        rw [← hf1]; exact hfm hτ ⟨by norm_num, le_rfl⟩ hτ.2
      exact le_antisymm h2 h1
    have hQend : Q.eval ((st.iy : ℝ) + 1) = (Q.edge ⟨st.iy, hy⟩).finish := by
      rw [eval_edge_param Q hy ⟨by norm_num, le_rfl⟩, Segment.eval_one]
    have hdNew : dist
        (P.vertex ⟨P.numVertices - 1, Nat.sub_lt P.numVertices_pos Nat.zero_lt_one⟩)
        (Q.edge ⟨st.iy, hy⟩).finish ≤ R := by
      have := hdist τ hτ
      rwa [hfτ, hgτ, hQend, PolygonalCurve.eval_paramLen] at this
    rw [hst'Eq]
    refine ⟨max_le_max_left st.dAcc hdNew, ?_⟩
    simp only [GreedyState.xParam, GreedyState.yParam, Nat.cast_add, Nat.cast_one, add_zero,
      hixEq, ← PolygonalCurve.paramLen_eq]
    have hsufτ := SuffixBound.restrict hfc hgc hfm hgm hf1 hg1 hdist hτ
    rw [hfτ, hgτ] at hsufτ
    exact hsufτ.mono_radius (by linarith)

private theorem greedyStepM_valid {d : ℕ} (P Q : PolygonalCurve d) {st : GreedyState}
    (hv : st.Valid P Q) : (greedyStepM P Q st).ret.Valid P Q := by
  unfold greedyStepM
  by_cases hx : st.ix < P.numEdges
  · by_cases hy : st.iy < Q.numEdges
    · rw [dite_eq_left hx, dite_eq_left hy]
      classical
      simp only [TimeM.ret_bind, evalSegmentM_ret, distM_ret]
      set px := (P.edge ⟨st.ix, hx⟩).eval st.tx
      set qy := (Q.edge ⟨st.iy, hy⟩).eval st.ty
      set px' := (P.edge ⟨st.ix, hx⟩).finish
      set qy' := (Q.edge ⟨st.iy, hy⟩).finish
      split_ifs
      · simp only [TimeM.ret_pure]
        have hadv := advanceCoord_valid hx hv.2.1 hv.2.2.1 (pointToSegmentParamM_ret_mem px px' qy')
        unfold GreedyState.Valid; dsimp only
        exact ⟨hadv.1, hadv.2.1, hadv.2.2.1, hadv.2.2.2.1,
          by omega, le_rfl, by norm_num, fun _ => rfl⟩
      · simp only [TimeM.ret_pure]
        have hadv := advanceCoord_valid hy hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1
          (pointToSegmentParamM_ret_mem qy qy' px')
        unfold GreedyState.Valid; dsimp only
        exact ⟨by omega, le_rfl, by norm_num, fun _ => rfl,
          hadv.1, hadv.2.1, hadv.2.2.1, hadv.2.2.2.1⟩
    · rw [dite_eq_left hx, dite_eq_right hy]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      unfold GreedyState.Valid; dsimp only
      exact ⟨by omega, le_rfl, by norm_num, fun _ => rfl,
        hv.2.2.2.2.1, le_rfl, by norm_num, fun _ => rfl⟩
  · by_cases hy : st.iy < Q.numEdges
    · rw [dite_eq_right hx, dite_eq_left hy]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      unfold GreedyState.Valid; dsimp only
      exact ⟨hv.1, le_rfl, by norm_num, fun _ => rfl,
        by omega, le_rfl, by norm_num, fun _ => rfl⟩
    · rw [dite_eq_right hx, dite_eq_right hy]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      exact hv

private theorem greedyLoopM_upper {d : ℕ} (P Q : PolygonalCurve d) :
    ∀ (rem : ℕ) (st : GreedyState) (R : ℝ),
      st.Valid P Q →
      0 ≤ R →
      st.dAcc ≤ R →
      SuffixBound P Q st.xParam st.yParam R →
      (greedyLoopM P Q rem st).ret.dAcc ≤ (5 : ℝ) ^ rem * R
  | 0, st, R, _, _, hdR, _ => by
      simp only [greedyLoopM, TimeM.ret_bind, TimeM.ret_pure, pow_zero, one_mul]
      exact hdR
  | rem + 1, st, R, hv, hR, hdR, hsuf => by
      simp only [greedyLoopM]
      split_ifs with hdone
      · simp only [TimeM.ret_bind, TimeM.ret_pure]
        have hpow : (1 : ℝ) ≤ (5 : ℝ) ^ (rem + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      · simp only [TimeM.ret_bind]
        have hv' := greedyStepM_valid P Q hv
        have hstep := greedyStepM_suffix P Q hv hdone hsuf
        have hd' : (greedyStepM P Q st).ret.dAcc ≤ 5 * R := by
          have : max st.dAcc R ≤ R := max_le hdR le_rfl
          linarith [hstep.1]
        have hih := greedyLoopM_upper P Q rem (greedyStepM P Q st).ret (5 * R) hv'
          (by linarith) hd' hstep.2
        calc
          (greedyLoopM P Q rem (greedyStepM P Q st).ret).ret.dAcc
              ≤ (5 : ℝ) ^ rem * (5 * R) := hih
          _ = (5 : ℝ) ^ (rem + 1) * R := by rw [pow_succ]; ring

/-- Exponential upper bound of `ExponentialApprox`:
`(exponentialApproxM P Q).ret ≤ 5 ^ (n + m) * d_F(P, Q)`. -/
theorem exponentialApprox_le_pow_mul_frechetDist {d : ℕ} (P Q : PolygonalCurve d) :
    (exponentialApproxM P Q).ret ≤
      (5 : ℝ) ^ (P.numVertices + Q.numVertices) * frechetDist P Q := by
  obtain ⟨f, g, hfg⟩ := exists_optimal_matching P Q
  set Δ := frechetDist P Q
  have hΔ : 0 ≤ Δ := frechetDist_nonneg P Q
  have hsuf0 : SuffixBound P Q 0 0 Δ :=
    ⟨f.toFun, g.toFun, f.continuousOn P.paramLen_nonneg, g.continuousOn Q.paramLen_nonneg,
      f.monotone_on, g.monotone_on, f.apply_zero P.paramLen_nonneg, f.apply_one P.paramLen_nonneg,
      g.apply_zero Q.paramLen_nonneg, g.apply_one Q.paramLen_nonneg, hfg⟩
  set d0 := dist (P.vertex ⟨0, P.numVertices_pos⟩) (Q.vertex ⟨0, Q.numVertices_pos⟩)
  have hv0 : (⟨0, 0, 0, 0, d0⟩ : GreedyState).Valid P Q :=
    ⟨Nat.zero_le _, le_rfl, by norm_num, fun _ => rfl,
      Nat.zero_le _, le_rfl, by norm_num, fun _ => rfl⟩
  have hd0 : d0 ≤ Δ := dist_start_le_frechetDist P Q
  have hloop := greedyLoopM_upper P Q (P.numEdges + Q.numEdges) ⟨0, 0, 0, 0, d0⟩ Δ hv0 hΔ hd0
    (by simpa [GreedyState.xParam, GreedyState.yParam] using hsuf0)
  have hret : (exponentialApproxM P Q).ret =
      (greedyLoopM P Q (P.numEdges + Q.numEdges) ⟨0, 0, 0, 0, d0⟩).ret.dAcc := by
    simp [exponentialApproxM, distM_ret, d0]
  rw [hret]
  have hle_exp : P.numEdges + Q.numEdges ≤ P.numVertices + Q.numVertices := by
    rw [PolygonalCurve.numEdges_eq, PolygonalCurve.numEdges_eq]; omega
  have hpow : (5 : ℝ) ^ (P.numEdges + Q.numEdges) ≤ (5 : ℝ) ^ (P.numVertices + Q.numVertices) :=
    pow_le_pow_right₀ (by norm_num) hle_exp
  exact le_trans hloop (mul_le_mul_of_nonneg_right hpow hΔ)

/-- Power-of-two form of `ExponentialApprox`'s upper bound:
`(exponentialApproxM P Q).ret ≤ 2 ^ (3 * (n + m)) * d_F(P, Q)`. -/
theorem exponentialApprox_le_two_pow_mul_frechetDist {d : ℕ} (P Q : PolygonalCurve d) :
    (exponentialApproxM P Q).ret ≤
      (2 : ℝ) ^ (3 * (P.numVertices + Q.numVertices)) * frechetDist P Q := by
  have h1 := exponentialApprox_le_pow_mul_frechetDist P Q
  have h2 : (5 : ℝ) ^ (P.numVertices + Q.numVertices) ≤
      (2 : ℝ) ^ (3 * (P.numVertices + Q.numVertices)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (5 : ℝ) ≤ (2 : ℝ) ^ 3) _
  exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (frechetDist_nonneg P Q))

/-- Exact zero characterization: `(exponentialApproxM P Q).ret = 0 ↔ frechetDist P Q = 0`. -/
theorem exponentialApprox_eq_zero_iff {d : ℕ} (P Q : PolygonalCurve d) :
    (exponentialApproxM P Q).ret = 0 ↔ frechetDist P Q = 0 := by
  have hlo := frechetDist_le_exponentialApprox P Q
  have hhi := exponentialApprox_le_pow_mul_frechetDist P Q
  have hnn := frechetDist_nonneg P Q
  constructor
  · intro h0
    rw [h0] at hlo
    exact le_antisymm hlo hnn
  · intro h0
    rw [h0, mul_zero] at hhi
    exact le_antisymm hhi (le_trans hnn hlo)

end Papers.arxiv_2508_10537
