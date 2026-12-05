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

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2508_10537.FreeSpaceComplexity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-RAM Primitives, Timed Simplification (Lemma 1), and Diagonal-Wave Free-Space BFS

This module models Real-RAM computations in `ℝ^d` using the upstream time-complexity monad
`Cslib.Algorithms.Lean.TimeM ℕ`:

## Real-RAM Cost Model
- Each scalar arithmetic operation (`+`, `-`, `*`, `/`, `√`), scalar comparison, or vector
  coordinate read/write costs `1` tick (`TimeM.tick 1`).
- Vector operations in `EuclideanSpace ℝ (Fin d)` explicitly iterate over all `d` coordinates,
  incurring `Θ(d)` ticks (`dotProdM`, `distSqM`, `distM`, `pointToSegmentParamM`,
  `segmentBallIntervalM`).

## Main definitions and results
- `greedySimplificationM` and `lem_simplificationIsClose` (**Lemma 1**, `lem:simplificationIsClose`,
  Driemel et al. Lemma 4.3): constructs the greedy `μ`-simplification in `O(d * n)` time, proving
  `6c`-packedness and `d_F(P, S) ≤ μ`.
- `DeciderOutcome` (`yes | no | timeout`), single-cell Alt–Godau step `stepCellM`, and sorted
  diagonal-frontier merge primitives (`genRightM`, `genUpM`, `mergeCandsM`) supporting the
  diagonal-wave BFS explorer in `FreeSpaceBFS.lean`.
-/

public section

namespace Papers.arxiv_2508_10537

open Cslib.Algorithms.Lean
open scoped BigOperators RealInnerProductSpace

/-! ### Real-RAM Vector Primitives in `ℝ^d` -/

private noncomputable def dotProdLoop {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ∀ (n : ℕ), n ≤ d → TimeM ℕ ℝ
  | 0, _ => do
      TimeM.tick 1
      pure 0
  | n + 1, hn => do
      let acc ← dotProdLoop u v n (Nat.le_of_succ_le hn)
      TimeM.tick 2
      pure (acc + u ⟨n, hn⟩ * v ⟨n, hn⟩)

private theorem dotProdLoop_ret {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ∀ (n : ℕ) (hn : n ≤ d),
      (dotProdLoop u v n hn).ret =
        ∑ k : Fin n, u ⟨k.1, lt_of_lt_of_le k.2 hn⟩ * v ⟨k.1, lt_of_lt_of_le k.2 hn⟩
  | 0, _ => by simp [dotProdLoop]
  | n + 1, hn => by
      simp only [dotProdLoop, TimeM.ret_bind, TimeM.ret_pure]
      rw [dotProdLoop_ret u v n (Nat.le_of_succ_le hn), Fin.sum_univ_castSucc]
      rfl

private theorem dotProdLoop_time {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ∀ (n : ℕ) (hn : n ≤ d), (dotProdLoop u v n hn).time = 2 * n + 1
  | 0, _ => by simp [dotProdLoop]
  | n + 1, hn => by
      simp only [dotProdLoop, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      rw [dotProdLoop_time u v n (Nat.le_of_succ_le hn)]
      omega

/-- Real-RAM inner product `⟪u, v⟫` in `ℝ^d`, looping over `d` coordinates (`2d+1` ticks). -/
noncomputable def dotProdM {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : TimeM ℕ ℝ :=
  dotProdLoop u v d le_rfl

/-- `dotProdM` computes the exact Euclidean inner product `⟪u, v⟫`. -/
theorem dotProdM_ret {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    (dotProdM u v).ret = ⟪u, v⟫ := by
  unfold dotProdM
  rw [dotProdLoop_ret, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- `dotProdM` runs in `2 * d + 1` Real-RAM operations. -/
theorem dotProdM_time {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    (dotProdM u v).time = 2 * d + 1 :=
  dotProdLoop_time u v d le_rfl

/-- Real-RAM vector subtraction `u - v` in `ℝ^d` (`d + 1` ticks). -/
noncomputable def vecSubM {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    TimeM ℕ (EuclideanSpace ℝ (Fin d)) := do
  TimeM.tick (d + 1)
  pure (u - v)

/-- `vecSubM` returns `u - v`. -/
theorem vecSubM_ret {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    (vecSubM u v).ret = u - v := by
  simp [vecSubM]

/-- `vecSubM` runs in `d + 1` operations. -/
theorem vecSubM_time {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    (vecSubM u v).time = d + 1 := by
  simp [vecSubM]

/-- Real-RAM squared Euclidean distance `dist u v ^ 2` (`3d + 2` ticks). -/
noncomputable def distSqM {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : TimeM ℕ ℝ := do
  let diff ← vecSubM u v
  dotProdM diff diff

/-- `distSqM` returns `dist u v ^ 2`. -/
theorem distSqM_ret {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    (distSqM u v).ret = dist u v ^ 2 := by
  simp only [distSqM, TimeM.ret_bind, vecSubM_ret, dotProdM_ret, real_inner_self_eq_norm_sq,
    dist_eq_norm]

/-- `distSqM` runs in `3 * d + 2` operations. -/
theorem distSqM_time {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    (distSqM u v).time = 3 * d + 2 := by
  simp only [distSqM, TimeM.time_bind, vecSubM_time, dotProdM_time]
  omega

/-- Real-RAM Euclidean distance `dist u v` (`3d + 3` ticks). -/
noncomputable def distM {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : TimeM ℕ ℝ := do
  let sq ← distSqM u v
  TimeM.tick 1
  pure (Real.sqrt sq)

/-- `distM` returns `dist u v`. -/
theorem distM_ret {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    (distM u v).ret = dist u v := by
  simp only [distM, TimeM.ret_bind, TimeM.ret_pure, distSqM_ret,
    Real.sqrt_sq dist_nonneg]

/-- `distM` runs in `3 * d + 3` operations. -/
theorem distM_time {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    (distM u v).time = 3 * d + 3 := by
  simp only [distM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, distSqM_time]
  omega

/-- Real-RAM segment evaluation `(1 - t) • a + t • b` (`3d + 1` ticks). -/
noncomputable def evalSegmentM {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    TimeM ℕ (EuclideanSpace ℝ (Fin d)) := do
  TimeM.tick (3 * d + 1)
  pure ((Segment.mk a b).eval t)

/-- `evalSegmentM` returns `(Segment.mk a b).eval t`. -/
theorem evalSegmentM_ret {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (evalSegmentM a b t).ret = (Segment.mk a b).eval t := by
  simp [evalSegmentM]

/-- `evalSegmentM` runs in `3 * d + 1` operations. -/
theorem evalSegmentM_time {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (evalSegmentM a b t).time = 3 * d + 1 := by
  simp [evalSegmentM]

/-- Real-RAM closest-point parameter `t ∈ [0, 1]` on `⟨a, b⟩` minimizing `dist (eval t) q`
(`6d + 8` ticks). -/
noncomputable def pointToSegmentParamM {d : ℕ} (a b q : EuclideanSpace ℝ (Fin d)) :
    TimeM ℕ ℝ := by
  classical
  exact do
    let u ← vecSubM b a
    let w ← vecSubM q a
    let num ← dotProdM w u
    let den ← dotProdM u u
    TimeM.tick 4
    pure (if den = 0 then 0 else max 0 (min 1 (num / den)))

/-- `pointToSegmentParamM` runs in `6 * d + 8` operations. -/
theorem pointToSegmentParamM_time {d : ℕ} (a b q : EuclideanSpace ℝ (Fin d)) :
    (pointToSegmentParamM a b q).time = 6 * d + 8 := by
  simp only [pointToSegmentParamM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
    vecSubM_time, dotProdM_time]
  omega

/-- The parameter returned by `pointToSegmentParamM` lies in `[0, 1]`. -/
theorem pointToSegmentParamM_ret_mem {d : ℕ} (a b q : EuclideanSpace ℝ (Fin d)) :
    (pointToSegmentParamM a b q).ret ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  simp only [pointToSegmentParamM, TimeM.ret_bind, TimeM.ret_pure,
    vecSubM_ret, dotProdM_ret]
  split_ifs
  · exact ⟨le_rfl, by norm_num⟩
  · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The parameter returned by `pointToSegmentParamM` minimizes Euclidean distance to `q` over
`[0, 1]`. -/
theorem pointToSegmentParamM_ret_argmin {d : ℕ} (a b q : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    dist ((Segment.mk a b).eval (pointToSegmentParamM a b q).ret) q ≤
      dist ((Segment.mk a b).eval s) q := by
  classical
  set t := (pointToSegmentParamM a b q).ret
  have ht_eq : t = if ⟪b - a, b - a⟫ = 0 then 0
      else max 0 (min 1 (⟪q - a, b - a⟫ / ⟪b - a, b - a⟫)) := by
    simp only [t, pointToSegmentParamM, TimeM.ret_bind, TimeM.ret_pure,
      vecSubM_ret, dotProdM_ret]
  set u := b - a
  set den := ⟪u, u⟫
  set num := ⟪q - a, u⟫
  by_cases hden : den = 0
  · have hu0 : u = 0 := inner_self_eq_zero.mp hden
    have hab : b = a := sub_eq_zero.mp hu0
    subst hab
    have h1 : (Segment.mk b b).eval t = b := by rw [Segment.eval_eq]; module
    have h2 : (Segment.mk b b).eval s = b := by rw [Segment.eval_eq]; module
    rw [h1, h2]
  · have hden_pos : 0 < den := lt_of_le_of_ne real_inner_self_nonneg (Ne.symm hden)
    have ht_val : t = max 0 (min 1 (num / den)) := by rw [ht_eq, ite_eq_right hden]
    have hsq : dist ((Segment.mk a b).eval t) q ^ 2 ≤ dist ((Segment.mk a b).eval s) q ^ 2 := by
      have hdiff :
          dist ((Segment.mk a b).eval s) q ^ 2 - dist ((Segment.mk a b).eval t) q ^ 2 =
            (s - t) ^ 2 * den + 2 * (s - t) * (t * den - num) := by
        have hv1 : (Segment.mk a b).eval s - q = ((Segment.mk a b).eval t - q) + (s - t) • u := by
          rw [Segment.eval_eq, Segment.eval_eq]; dsimp [u]; module
        have hv2 : (Segment.mk a b).eval t - q = t • u - (q - a) := by
          rw [Segment.eval_eq]; dsimp [u]; module
        have hiu : ⟪u, t • u - (q - a)⟫ = t * den - num := by
          rw [inner_sub_right, inner_smul_right, real_inner_comm (q - a) u]
        rw [dist_eq_norm, dist_eq_norm, hv1, ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          real_inner_comm u ((Segment.mk a b).eval t - q), hv2, hiu]
        simp only [conj_trivial]
        dsimp [den]
        ring
      have hcross : 0 ≤ (s - t) * (t * den - num) := by
        rcases le_total (num / den) 0 with hle0 | hge0
        · have ht0 : t = 0 := by
            rw [ht_val, min_eq_right (le_trans hle0 (by norm_num)), max_eq_left hle0]
          rw [ht0]
          have hnum : num ≤ 0 := by
            have := (div_nonpos_iff.mp hle0)
            rcases this with ⟨_, h⟩ | ⟨h, _⟩
            · linarith
            · exact h
          nlinarith [hs.1]
        · rcases le_total 1 (num / den) with hge1 | hle1
          · have ht1 : t = 1 := by
              rw [ht_val, min_eq_left hge1, max_eq_right (by norm_num)]
            rw [ht1]
            have hnum : den ≤ num := (one_le_div hden_pos).mp hge1
            nlinarith [hs.2]
          · have htm : t = num / den := by
              rw [ht_val, min_eq_right hle1, max_eq_right hge0]
            rw [htm, div_mul_cancel₀ num hden, sub_self, mul_zero]
      have hsq_nn : 0 ≤ (s - t) ^ 2 * den := mul_nonneg (sq_nonneg _) hden_pos.le
      linarith
    nlinarith [dist_nonneg (x := (Segment.mk a b).eval t) (y := q),
      dist_nonneg (x := (Segment.mk a b).eval s) (y := q)]

/-- Real-RAM quadratic solver computing the closed parameter interval `[lo, hi] ⊆ [0, 1]` where
segment `⟨a, b⟩` lies within `δ` of `q` (`8d + 15` ticks). -/
noncomputable def segmentBallIntervalM {d : ℕ}
    (a b q : EuclideanSpace ℝ (Fin d)) (δ : ℝ) : TimeM ℕ (Option (ℝ × ℝ)) := by
  classical
  exact do
    let u ← vecSubM b a
    let w ← vecSubM a q
    let A ← dotProdM u u
    let B ← dotProdM w u
    let C0 ← dotProdM w w
    TimeM.tick 10
    let C := C0 - δ ^ 2
    pure <|
      if A = 0 then
        if C ≤ 0 then some (0, 1) else none
      else
        let D := B ^ 2 - A * C
        if D < 0 then none
        else
          let lo := max 0 ((-B - Real.sqrt D) / A)
          let hi := min 1 ((-B + Real.sqrt D) / A)
          if lo ≤ hi then some (lo, hi) else none

/-- `segmentBallIntervalM` runs in `8 * d + 15` operations. -/
theorem segmentBallIntervalM_time {d : ℕ} (a b q : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    (segmentBallIntervalM a b q δ).time = 8 * d + 15 := by
  simp only [segmentBallIntervalM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
    vecSubM_time, dotProdM_time]
  omega

private theorem dist_sq_segment_eval_sub_aux {d : ℕ}
    (a b q : EuclideanSpace ℝ (Fin d)) (t δ : ℝ) :
    dist (Segment.eval ⟨a, b⟩ t) q ^ 2 - δ ^ 2 =
      ⟪b - a, b - a⟫ * t ^ 2 + 2 * ⟪a - q, b - a⟫ * t + (⟪a - q, a - q⟫ - δ ^ 2) := by
  have hsub : Segment.eval ⟨a, b⟩ t - q = (a - q) + t • (b - a) := by
    rw [Segment.eval_eq]; module
  rw [dist_eq_norm, hsub, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_comm (b - a) (a - q)]
  simp only [conj_trivial]
  ring

/-- For any `0 ≤ δ`, `segmentBallIntervalM` agrees identically with `segmentBallInterval`. -/
theorem segmentBallIntervalM_ret {d : ℕ} (a b q : EuclideanSpace ℝ (Fin d)) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (segmentBallIntervalM a b q δ).ret = segmentBallInterval a b q δ := by
  classical
  set res := (segmentBallIntervalM a b q δ).ret
  have hres_def : res =
      let A := ⟪b - a, b - a⟫
      let B := ⟪a - q, b - a⟫
      let C := ⟪a - q, a - q⟫ - δ ^ 2
      if A = 0 then
        if C ≤ 0 then some (0, 1) else none
      else
        let D := B ^ 2 - A * C
        if D < 0 then none
        else
          let lo := max 0 ((-B - Real.sqrt D) / A)
          let hi := min 1 ((-B + Real.sqrt D) / A)
          if lo ≤ hi then some (lo, hi) else none := by
    simp only [res, segmentBallIntervalM, TimeM.ret_bind, TimeM.ret_pure,
      vecSubM_ret, dotProdM_ret]
  have hquad_le : ∀ t : ℝ, dist (Segment.eval ⟨a, b⟩ t) q ≤ δ ↔
      ⟪b - a, b - a⟫ * t ^ 2 + 2 * ⟪a - q, b - a⟫ * t +
        (⟪a - q, a - q⟫ - δ ^ 2) ≤ 0 := by
    intro t
    have hsq : dist (Segment.eval ⟨a, b⟩ t) q ≤ δ ↔
        dist (Segment.eval ⟨a, b⟩ t) q ^ 2 ≤ δ ^ 2 := by
      constructor
      · intro h; nlinarith [dist_nonneg (x := Segment.eval ⟨a, b⟩ t) (y := q)]
      · intro h; nlinarith [dist_nonneg (x := Segment.eval ⟨a, b⟩ t) (y := q)]
    rw [hsq, ← sub_nonpos, dist_sq_segment_eval_sub_aux]
  have hres_some : ∀ lo hi : ℝ, res = some (lo, hi) →
      0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1 ∧
        ∀ t : ℝ, t ∈ Set.Icc lo hi ↔
          t ∈ Set.Icc (0 : ℝ) 1 ∧ dist (Segment.eval ⟨a, b⟩ t) q ≤ δ := by
    intro lo hi h
    rw [hres_def] at h
    dsimp only at h
    set A := ⟪b - a, b - a⟫
    set B := ⟪a - q, b - a⟫
    set C := ⟪a - q, a - q⟫ - δ ^ 2
    by_cases hA : A = 0
    · rw [ite_eq_left hA] at h
      by_cases hC : C ≤ 0
      · rw [ite_eq_left hC] at h
        injection h with hpair
        have hlo : lo = 0 := (congrArg Prod.fst hpair).symm
        have hhi : hi = 1 := (congrArg Prod.snd hpair).symm
        subst hlo; subst hhi
        refine ⟨le_rfl, by norm_num, le_rfl, fun t => ?_⟩
        have hu0 : b - a = 0 := inner_self_eq_zero.mp hA
        have hval : dist (Segment.eval ⟨a, b⟩ t) q ≤ δ := by
          rw [hquad_le t]
          dsimp [A, B, C] at hC ⊢
          rw [hu0, inner_zero_right, inner_zero_right]
          linarith
        exact ⟨fun ht => ⟨ht, hval⟩, fun ht => ht.1⟩
      · rw [ite_eq_right hC] at h; simp at h
    · rw [ite_eq_right hA] at h
      have hApos : 0 < A := lt_of_le_of_ne real_inner_self_nonneg (Ne.symm hA)
      set D := B ^ 2 - A * C
      by_cases hD : D < 0
      · rw [ite_eq_left hD] at h; simp at h
      · rw [ite_eq_right hD] at h
        have hDnn : 0 ≤ D := not_lt.mp hD
        by_cases hlohi : max 0 ((-B - Real.sqrt D) / A) ≤ min 1 ((-B + Real.sqrt D) / A)
        · rw [ite_eq_left hlohi] at h
          injection h with hpair
          have hlo : lo = max 0 ((-B - Real.sqrt D) / A) := (congrArg Prod.fst hpair).symm
          have hhi : hi = min 1 ((-B + Real.sqrt D) / A) := (congrArg Prod.snd hpair).symm
          subst hlo; subst hhi
          refine ⟨le_max_left _ _, hlohi, min_le_left _ _, fun t => ?_⟩
          rw [hquad_le t]
          have hfact : A * t ^ 2 + 2 * B * t + C ≤ 0 ↔
              (-B - Real.sqrt D) / A ≤ t ∧ t ≤ (-B + Real.sqrt D) / A := by
            have hid : A * (A * t ^ 2 + 2 * B * t + C) = (A * t + B) ^ 2 - D := by dsimp [D]; ring
            have h1 : A * t ^ 2 + 2 * B * t + C ≤ 0 ↔ (A * t + B) ^ 2 ≤ Real.sqrt D ^ 2 := by
              rw [Real.sq_sqrt hDnn]
              constructor
              · intro hle; nlinarith [mul_nonpos_of_nonneg_of_nonpos hApos.le hle]
              · intro hle; nlinarith
            have h2 : (A * t + B) ^ 2 ≤ Real.sqrt D ^ 2 ↔ |A * t + B| ≤ Real.sqrt D := by
              rw [sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg D)]
            rw [h1, h2, abs_le]
            constructor
            · rintro ⟨hL, hR⟩
              exact ⟨(div_le_iff₀ hApos).mpr (by linarith),
                (le_div_iff₀ hApos).mpr (by linarith)⟩
            · rintro ⟨hL, hR⟩
              have hL' := (div_le_iff₀ hApos).mp hL
              have hR' := (le_div_iff₀ hApos).mp hR
              exact ⟨by linarith, by linarith⟩
          rw [hfact]
          simp only [Set.mem_Icc, max_le_iff, le_min_iff]
          tauto
        · rw [ite_eq_right hlohi] at h; simp at h
  have hres_none : res = none →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, δ < dist (Segment.eval ⟨a, b⟩ t) q := by
    intro h t ht
    by_contra hle
    push Not at hle
    have hq := (hquad_le t).mp hle
    rw [hres_def] at h
    dsimp only at h
    set A := ⟪b - a, b - a⟫
    set B := ⟪a - q, b - a⟫
    set C := ⟪a - q, a - q⟫ - δ ^ 2
    by_cases hA : A = 0
    · rw [ite_eq_left hA] at h
      have hu0 : b - a = 0 := inner_self_eq_zero.mp hA
      have hC : C ≤ 0 := by
        dsimp [A, B, C] at hq ⊢
        rw [hu0, inner_zero_right, inner_zero_right] at hq
        linarith
      rw [ite_eq_left hC] at h; simp at h
    · rw [ite_eq_right hA] at h
      have hApos : 0 < A := lt_of_le_of_ne real_inner_self_nonneg (Ne.symm hA)
      set D := B ^ 2 - A * C
      have hid : A * (A * t ^ 2 + 2 * B * t + C) = (A * t + B) ^ 2 - D := by dsimp [D]; ring
      have hDnn : 0 ≤ D := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hApos.le hq, sq_nonneg (A * t + B)]
      rw [ite_eq_right (not_lt.mpr hDnn)] at h
      have hsq : (A * t + B) ^ 2 ≤ Real.sqrt D ^ 2 := by
        rw [Real.sq_sqrt hDnn]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hApos.le hq]
      have habs : |A * t + B| ≤ Real.sqrt D := by
        rw [← abs_of_nonneg (Real.sqrt_nonneg D)]; exact sq_le_sq.mp hsq
      have h3 := abs_le.mp habs
      have hlo : (-B - Real.sqrt D) / A ≤ t := (div_le_iff₀ hApos).mpr (by linarith)
      have hhi : t ≤ (-B + Real.sqrt D) / A := (le_div_iff₀ hApos).mpr (by linarith)
      have hlohi : max 0 ((-B - Real.sqrt D) / A) ≤ min 1 ((-B + Real.sqrt D) / A) :=
        le_trans (max_le ht.1 hlo) (le_min ht.2 hhi)
      rw [ite_eq_left hlohi] at h; simp at h
  cases hr : res with
  | none =>
    cases hs : segmentBallInterval a b q δ with
    | none => rfl
    | some p =>
      obtain ⟨lo, hi⟩ := p
      have hsp := segmentBallInterval_some_spec hδ hs
      have hlo := (hsp.2.2.2 lo).mp ⟨le_rfl, hsp.2.1⟩
      exact absurd hlo.2 (not_le_of_gt (hres_none hr lo hlo.1))
  | some p₁ =>
    obtain ⟨lo₁, hi₁⟩ := p₁
    have hp₁ := hres_some lo₁ hi₁ hr
    cases hs : segmentBallInterval a b q δ with
    | none =>
      have hlo := (hp₁.2.2.2 lo₁).mp ⟨le_rfl, hp₁.2.1⟩
      exact absurd hlo.2 (not_le_of_gt (segmentBallInterval_none_spec hδ hs lo₁ hlo.1))
    | some p₂ =>
      obtain ⟨lo₂, hi₂⟩ := p₂
      have hp₂ := segmentBallInterval_some_spec hδ hs
      have hlo12 : lo₂ ≤ lo₁ :=
        ((hp₂.2.2.2 lo₁).mpr ((hp₁.2.2.2 lo₁).mp ⟨le_rfl, hp₁.2.1⟩)).1
      have hlo21 : lo₁ ≤ lo₂ :=
        ((hp₁.2.2.2 lo₂).mpr ((hp₂.2.2.2 lo₂).mp ⟨le_rfl, hp₂.2.1⟩)).1
      have hhi12 : hi₁ ≤ hi₂ :=
        ((hp₂.2.2.2 hi₁).mpr ((hp₁.2.2.2 hi₁).mp ⟨hp₁.2.1, le_rfl⟩)).2
      have hhi21 : hi₂ ≤ hi₁ :=
        ((hp₁.2.2.2 hi₂).mpr ((hp₂.2.2.2 hi₂).mp ⟨hp₂.2.1, le_rfl⟩)).2
      rw [le_antisymm hlo21 hlo12, le_antisymm hhi12 hhi21]

/-! ### Timed Greedy $\mu$-Simplification (Full Lemma 1) -/

private noncomputable def greedyScanM {d : ℕ} (P : PolygonalCurve d) (μ : ℝ)
    (last : Fin P.numVertices) : List (Fin P.numVertices) → TimeM ℕ (List (Fin P.numVertices))
  | [] => do
      TimeM.tick 1
      pure []
  | cur :: rest => by
      classical
      exact do
        let distVal ← distM (P.vertex last) (P.vertex cur)
        TimeM.tick 1
        if μ ≤ distVal then
          let tail ← greedyScanM P μ cur rest
          pure (cur :: tail)
        else
          greedyScanM P μ last rest

private theorem greedyScanM_ret {d : ℕ} (P : PolygonalCurve d) (μ : ℝ)
    (last : Fin P.numVertices) :
    ∀ rest : List (Fin P.numVertices),
      (greedyScanM P μ last rest).ret = greedyScan P μ last rest
  | [] => by
      simp only [greedyScanM, TimeM.ret_bind, TimeM.ret_pure]
      exact (greedyScan_nil P μ last).symm
  | cur :: rest => by
      classical
      rw [greedyScanM, greedyScan_cons]
      simp only [TimeM.ret_bind, distM_ret]
      split_ifs
      · simp only [TimeM.ret_bind, TimeM.ret_pure, greedyScanM_ret P μ cur rest]
      · exact greedyScanM_ret P μ last rest

private theorem greedyScanM_time {d : ℕ} (P : PolygonalCurve d) (μ : ℝ)
    (last : Fin P.numVertices) :
    ∀ rest : List (Fin P.numVertices),
      (greedyScanM P μ last rest).time = (3 * d + 4) * rest.length + 1
  | [] => by simp [greedyScanM]
  | cur :: rest => by
      classical
      rw [greedyScanM]
      simp only [TimeM.time_bind, TimeM.time_tick, distM_time, List.length_cons]
      split_ifs
      · simp only [TimeM.time_bind, TimeM.time_pure, greedyScanM_time P μ cur rest]
        ring
      · rw [greedyScanM_time P μ last rest]
        ring

/-- Real-RAM greedy `μ`-simplification algorithm computing `greedySimplification P μ` in
`O(d * n)` time (`main.tex` Lemma 1, `lem:simplificationIsClose`). -/
noncomputable def greedySimplificationM {d : ℕ} (P : PolygonalCurve d) (μ : ℝ) :
    TimeM ℕ (PolygonalCurve d) := do
  let v0 : Fin P.numVertices := ⟨0, P.numVertices_pos⟩
  let rest ← greedyScanM P μ v0 (List.finRange P.numVertices).tail
  TimeM.tick 1
  pure
    { numVertices := (v0 :: rest).length
      numVertices_pos := List.length_pos_of_ne_nil (List.cons_ne_nil _ _)
      vertex := fun i => P.vertex ((v0 :: rest).get i) }

/-- `greedySimplificationM` computes the exact curve `greedySimplification P μ`. -/
theorem greedySimplificationM_ret {d : ℕ} (P : PolygonalCurve d) (μ : ℝ) :
    (greedySimplificationM P μ).ret = greedySimplification P μ := by
  have hList : ⟨0, P.numVertices_pos⟩ ::
      (greedyScanM P μ ⟨0, P.numVertices_pos⟩ (List.finRange P.numVertices).tail).ret =
      greedySimplIndices P μ := by
    rw [greedyScanM_ret, greedySimplIndices_eq]
  have hret_eq : (greedySimplificationM P μ).ret =
      { numVertices := (⟨0, P.numVertices_pos⟩ ::
          (greedyScanM P μ ⟨0, P.numVertices_pos⟩
            (List.finRange P.numVertices).tail).ret).length
        numVertices_pos := List.length_pos_of_ne_nil (List.cons_ne_nil _ _)
        vertex := fun i => P.vertex ((⟨0, P.numVertices_pos⟩ ::
          (greedyScanM P μ ⟨0, P.numVertices_pos⟩
            (List.finRange P.numVertices).tail).ret).get i) } := by
    simp only [greedySimplificationM, TimeM.ret_bind, TimeM.ret_pure]
  have hmk : ∀ (L₁ L₂ : List (Fin P.numVertices))
      (h₁ : 0 < L₁.length) (h₂ : 0 < L₂.length),
      L₁ = L₂ →
      (⟨L₁.length, h₁, fun i => P.vertex (L₁.get i)⟩ : PolygonalCurve d) =
        ⟨L₂.length, h₂, fun i => P.vertex (L₂.get i)⟩ := by
    intro L₁ L₂ h₁ h₂ hEq; subst hEq; rfl
  rw [hret_eq, hmk _ (greedySimplIndices P μ) _ (greedySimplIndices_length_pos P μ) hList]
  have hcurve : ∀ (C₁ C₂ : PolygonalCurve d) (h : C₁.numVertices = C₂.numVertices),
      (∀ i : Fin C₂.numVertices, C₁.vertex (Fin.cast h.symm i) = C₂.vertex i) → C₁ = C₂ := by
    intro ⟨n₁, hp₁, v₁⟩ ⟨n₂, hp₂, v₂⟩ h hv
    dsimp only at h hv
    subst h
    congr 1
    funext i
    exact hv i
  refine hcurve _ _ (greedySimplification_numVertices P μ).symm fun i => ?_
  rw [greedySimplification_vertex]

/-- `greedySimplificationM` runs in at most `(3 * d + 4) * P.numVertices + 2` operations. -/
theorem greedySimplificationM_time_le {d : ℕ} (P : PolygonalCurve d) (μ : ℝ) :
    (greedySimplificationM P μ).time ≤ (3 * d + 4) * P.numVertices + 2 := by
  simp only [greedySimplificationM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
    greedyScanM_time]
  have htail : (List.finRange P.numVertices).tail.length = P.numVertices - 1 := by simp
  rw [htail]
  have hle : P.numVertices - 1 ≤ P.numVertices := Nat.sub_le _ _
  nlinarith

/-- **Lemma 1 (`lem:simplificationIsClose`, Driemel et al. Lemma 4.3)**: For any `c`-packed curve
`P` in `ℝ^d` (`d ≥ 1`) with `n` vertices and `μ > 0`, `greedySimplificationM P μ` constructs
the greedy `μ`-simplification `S` in at most `9 * d * n` Real-RAM operations, `S` is `6c`-packed,
and `d_F(P, S) ≤ μ`. -/
theorem lem_simplificationIsClose {d : ℕ} (hd : 1 ≤ d) {P : PolygonalCurve d} {c μ : ℝ}
    (hP : IsPacked P c) (hμ : 0 < μ) :
    let res := greedySimplificationM P μ
    res.ret = greedySimplification P μ ∧
      res.time ≤ 9 * d * P.numVertices ∧
      IsPacked res.ret (6 * c) ∧
      frechetDist P res.ret ≤ μ := by
  intro res
  have hret : res.ret = greedySimplification P μ := greedySimplificationM_ret P μ
  refine ⟨hret, ?_, hret ▸ greedySimplification_isPacked hP hμ,
    hret ▸ greedySimplification_frechetDist_le P hμ⟩
  have ht := greedySimplificationM_time_le P μ
  have hn : 1 ≤ P.numVertices := P.numVertices_pos
  nlinarith

/-! ### Diagonal-Wave Free-Space BFS Explorer (`exploreReachableM`) -/

/-- Outcome of a budgeted or exact free-space reachability exploration. -/
inductive DeciderOutcome where
  /-- Reachable: a monotone `δ`-free path from `(0, 0)` to `(S_P.paramLen, S_Q.paramLen)`. -/
  | yes
  /-- Unreachable: no monotone `δ`-free path exists (all reachable cells exhausted in budget). -/
  | no
  /-- Budget exceeded: more than `B` reachable cells were discovered. -/
  | timeout
  deriving DecidableEq, Repr

private noncomputable def propEdgeM (sameEntry perpEntry : Option ℝ)
    (freeInt : Option (ℝ × ℝ)) : TimeM ℕ (Option ℝ) := do
  TimeM.tick 3
  pure (propEdge sameEntry perpEntry freeInt)

private theorem propEdgeM_ret (s p : Option ℝ) (f : Option (ℝ × ℝ)) :
    (propEdgeM s p f).ret = propEdge s p f := by
  simp [propEdgeM]

private theorem propEdgeM_time (s p : Option ℝ) (f : Option (ℝ × ℝ)) :
    (propEdgeM s p f).time = 3 := by
  simp [propEdgeM]

private noncomputable def vFreeIntM {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ)
    (i j : ℕ) : TimeM ℕ (Option (ℝ × ℝ)) :=
  if hi : i < P.numVertices then
    if hj : j < Q.numEdges then
      segmentBallIntervalM (Q.edge ⟨j, hj⟩).start (Q.edge ⟨j, hj⟩).finish
        (P.vertex ⟨i, hi⟩) δ
    else do TimeM.tick 1; pure none
  else do TimeM.tick 1; pure none

private theorem vFreeIntM_ret {d : ℕ} (P Q : PolygonalCurve d) {δ : ℝ} (hδ : 0 ≤ δ)
    {i j : ℕ} (hi : i < P.numVertices) (hj : j < Q.numEdges) :
    (vFreeIntM P Q δ i j).ret = vFreeInt P Q δ i j := by
  unfold vFreeIntM
  rw [dite_eq_left hi, dite_eq_left hj, segmentBallIntervalM_ret _ _ _ hδ,
    vFreeInt_eq P Q δ hi hj]

private theorem vFreeIntM_time_le {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ) (i j : ℕ) :
    (vFreeIntM P Q δ i j).time ≤ 8 * d + 15 := by
  unfold vFreeIntM
  split_ifs
  · rw [segmentBallIntervalM_time]
  all_goals simp

private noncomputable def hFreeIntM {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ)
    (i j : ℕ) : TimeM ℕ (Option (ℝ × ℝ)) :=
  if hi : i < P.numEdges then
    if hj : j < Q.numVertices then
      segmentBallIntervalM (P.edge ⟨i, hi⟩).start (P.edge ⟨i, hi⟩).finish
        (Q.vertex ⟨j, hj⟩) δ
    else do TimeM.tick 1; pure none
  else do TimeM.tick 1; pure none

private theorem hFreeIntM_ret {d : ℕ} (P Q : PolygonalCurve d) {δ : ℝ} (hδ : 0 ≤ δ)
    {i j : ℕ} (hi : i < P.numEdges) (hj : j < Q.numVertices) :
    (hFreeIntM P Q δ i j).ret = hFreeInt P Q δ i j := by
  unfold hFreeIntM
  rw [dite_eq_left hi, dite_eq_left hj, segmentBallIntervalM_ret _ _ _ hδ,
    hFreeInt_eq P Q δ hi hj]

private theorem hFreeIntM_time_le {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ) (i j : ℕ) :
    (hFreeIntM P Q δ i j).time ≤ 8 * d + 15 := by
  unfold hFreeIntM
  split_ifs
  · rw [segmentBallIntervalM_time]
  all_goals simp

/-- Real-RAM single-cell Alt–Godau propagation step computing `(vReach i j, hReach i j)` from
left and bottom neighbor reachability in `O(d)` ticks. -/
noncomputable def stepCellM {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ)
    (i j : ℕ) (fromLeft fromBot : Option ℝ × Option ℝ) :
    TimeM ℕ (Option ℝ × Option ℝ) := by
  classical
  exact match i, j with
  | 0, 0 => do
      let distVal ← distM
        (P.vertex ⟨0, P.numVertices_pos⟩) (Q.vertex ⟨0, Q.numVertices_pos⟩)
      TimeM.tick 1
      pure (if distVal ≤ δ then (some 0, some 0) else (none, none))
  | 0, j' + 1 => do
      let hInt ← hFreeIntM P Q δ 0 (j' + 1)
      let hR ← propEdgeM fromBot.2 fromBot.1 hInt
      TimeM.tick 1
      pure (if hR = some 0 then some 0 else none, hR)
  | i' + 1, 0 => do
      let vInt ← vFreeIntM P Q δ (i' + 1) 0
      let vR ← propEdgeM fromLeft.1 fromLeft.2 vInt
      TimeM.tick 1
      pure (vR, if vR = some 0 then some 0 else none)
  | i' + 1, j' + 1 => do
      let vInt ← vFreeIntM P Q δ (i' + 1) (j' + 1)
      let hInt ← hFreeIntM P Q δ (i' + 1) (j' + 1)
      let vR ← propEdgeM fromLeft.1 fromLeft.2 vInt
      let hR ← propEdgeM fromBot.2 fromBot.1 hInt
      pure (vR, hR)

/-- `stepCellM` runs in at most `16 * d + 36` Real-RAM operations. -/
theorem stepCellM_time_le {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ)
    (i j : ℕ) (fromLeft fromBot : Option ℝ × Option ℝ) :
    (stepCellM P Q δ i j fromLeft fromBot).time ≤ 16 * d + 36 := by
  cases i with
  | zero =>
    cases j with
    | zero =>
      simp only [stepCellM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, distM_time]
      omega
    | succ j' =>
      simp only [stepCellM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, propEdgeM_time]
      have := hFreeIntM_time_le P Q δ 0 (j' + 1)
      omega
  | succ i' =>
    cases j with
    | zero =>
      simp only [stepCellM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, propEdgeM_time]
      have := vFreeIntM_time_le P Q δ (i' + 1) 0
      omega
    | succ j' =>
      simp only [stepCellM, TimeM.time_bind, TimeM.time_pure, propEdgeM_time]
      have h1 := vFreeIntM_time_le P Q δ (i' + 1) (j' + 1)
      have h2 := hFreeIntM_time_le P Q δ (i' + 1) (j' + 1)
      omega

/-- Given exact neighbor values on an in-bounds cell `(i, j)`, `stepCellM` returns
`cellReach P Q δ i j`. -/
theorem stepCellM_ret {d : ℕ} (P Q : PolygonalCurve d) {δ : ℝ} (hδ : 0 ≤ δ)
    {i j : ℕ} (hi : i < P.numEdges) (hj : j < Q.numEdges)
    (fromLeft fromBot : Option ℝ × Option ℝ)
    (hL : i > 0 → fromLeft = cellReach P Q δ (i - 1) j)
    (hB : j > 0 → fromBot = cellReach P Q δ i (j - 1)) :
    (stepCellM P Q δ i j fromLeft fromBot).ret = cellReach P Q δ i j := by
  have hiV : i < P.numVertices := P.edge_lt_numVertices ⟨i, hi⟩
  have hjV : j < Q.numVertices := Q.edge_lt_numVertices ⟨j, hj⟩
  cases i with
  | zero =>
    cases j with
    | zero =>
      classical
      rw [cellReach_zero_zero]
      simp only [stepCellM, TimeM.ret_bind, TimeM.ret_pure, distM_ret]
    | succ j' =>
      classical
      rw [cellReach_zero_succ]
      have hB' := hB (Nat.succ_pos j')
      simp only [Nat.add_sub_cancel] at hB'
      simp only [stepCellM, TimeM.ret_bind, TimeM.ret_pure,
        hFreeIntM_ret P Q hδ hi hjV, propEdgeM_ret, hB']
  | succ i' =>
    cases j with
    | zero =>
      classical
      rw [cellReach_succ_zero]
      have hL' := hL (Nat.succ_pos i')
      simp only [Nat.add_sub_cancel] at hL'
      simp only [stepCellM, TimeM.ret_bind, TimeM.ret_pure,
        vFreeIntM_ret P Q hδ hiV hj, propEdgeM_ret, hL']
    | succ j' =>
      rw [cellReach_succ_succ]
      have hL' := hL (Nat.succ_pos i')
      have hB' := hB (Nat.succ_pos j')
      simp only [Nat.add_sub_cancel] at hL' hB'
      simp only [stepCellM, TimeM.ret_bind, TimeM.ret_pure,
        vFreeIntM_ret P Q hδ hiV hj, hFreeIntM_ret P Q hδ hi hjV, propEdgeM_ret, hL', hB']

/-- An active cell entry `(i, (vR, hR))` on a BFS diagonal `s = i + j`. -/
abbrev DiagEntry := ℕ × (Option ℝ × Option ℝ)

/-- A candidate cell `(i, fromLeft, fromBot)` on the next BFS diagonal `s + 1`. -/
abbrev DiagCand := ℕ × (Option ℝ × Option ℝ) × (Option ℝ × Option ℝ)

/-- Generate right-neighbor entries `(i + 1, val)` for `i + 1 < m` in linear time. -/
def genRightM (m : ℕ) : List DiagEntry → TimeM ℕ (List DiagEntry)
  | [] => do TimeM.tick 1; pure []
  | (i, val) :: rest => do
      TimeM.tick 1
      let tail ← genRightM m rest
      if i + 1 < m then pure ((i + 1, val) :: tail) else pure tail

/-- Generate up-neighbor entries `(i, val)` for `(s - i) + 1 < k` in linear time. -/
def genUpM (s k : ℕ) : List DiagEntry → TimeM ℕ (List DiagEntry)
  | [] => do TimeM.tick 1; pure []
  | (i, val) :: rest => do
      TimeM.tick 1
      let tail ← genUpM s k rest
      if (s - i) + 1 < k then pure ((i, val) :: tail) else pure tail

/-- Linear-time sorted merge of right-neighbor and up-neighbor candidate lists. -/
def mergeCandsM : List DiagEntry → List DiagEntry → TimeM ℕ (List DiagCand)
  | [], [] => do TimeM.tick 1; pure []
  | [], (i, b) :: ys => do
      TimeM.tick 1
      let rest ← mergeCandsM [] ys
      pure ((i, (none, none), b) :: rest)
  | (i, l) :: xs, [] => do
      TimeM.tick 1
      let rest ← mergeCandsM xs []
      pure ((i, l, (none, none)) :: rest)
  | (i₁, l) :: xs, (i₂, b) :: ys => do
      TimeM.tick 1
      if i₁ < i₂ then
        let rest ← mergeCandsM xs ((i₂, b) :: ys)
        pure ((i₁, l, (none, none)) :: rest)
      else if i₂ < i₁ then
        let rest ← mergeCandsM ((i₁, l) :: xs) ys
        pure ((i₂, (none, none), b) :: rest)
      else
        let rest ← mergeCandsM xs ys
        pure ((i₁, l, b) :: rest)

/-- Running time of `genRightM` is `L.length + 1`. -/
theorem genRightM_time (m : ℕ) :
    ∀ L : List DiagEntry, (genRightM m L).time = L.length + 1
  | [] => by simp [genRightM]
  | (i, val) :: rest => by
      simp only [genRightM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      split_ifs <;> simp [genRightM_time m rest] <;> omega

/-- `genRightM` does not increase list length. -/
theorem genRightM_length_le (m : ℕ) :
    ∀ L : List DiagEntry, (genRightM m L).ret.length ≤ L.length
  | [] => by simp [genRightM]
  | (i, val) :: rest => by
      simp only [genRightM, TimeM.ret_bind, List.length_cons]
      split_ifs
      · simp only [TimeM.ret_pure, List.length_cons]
        exact Nat.succ_le_succ (genRightM_length_le m rest)
      · simp only [TimeM.ret_pure]
        exact Nat.le_succ_of_le (genRightM_length_le m rest)

/-- Membership characterization for `genRightM`. -/
theorem genRightM_mem (m : ℕ) :
    ∀ (L : List DiagEntry) (x : DiagEntry),
      x ∈ (genRightM m L).ret ↔ ∃ i, x = (i + 1, x.2) ∧ i + 1 < m ∧ (i, x.2) ∈ L
  | [], x => by simp [genRightM]
  | (i, val) :: rest, x => by
      simp only [genRightM, TimeM.ret_bind]
      split_ifs with hlt
      · simp only [TimeM.ret_pure, List.mem_cons, genRightM_mem m rest]
        constructor
        · rintro (rfl | ⟨i', hx, hi', hmem⟩)
          · exact ⟨i, rfl, hlt, Or.inl rfl⟩
          · exact ⟨i', hx, hi', Or.inr hmem⟩
        · rintro ⟨i', hx, hi', (hEq | hmem)⟩
          · cases hEq; exact Or.inl hx
          · exact Or.inr ⟨i', hx, hi', hmem⟩
      · simp only [TimeM.ret_pure, List.mem_cons, genRightM_mem m rest]
        constructor
        · rintro ⟨i', hx, hi', hmem⟩
          exact ⟨i', hx, hi', Or.inr hmem⟩
        · rintro ⟨i', hx, hi', (hEq | hmem)⟩
          · cases hEq; exact absurd hi' hlt
          · exact ⟨i', hx, hi', hmem⟩

/-- `genRightM` preserves strict index monotonicity. -/
theorem genRightM_pairwise (m : ℕ) :
    ∀ L : List DiagEntry, L.Pairwise (fun a b => a.1 < b.1) →
      (genRightM m L).ret.Pairwise (fun a b => a.1 < b.1)
  | [], _ => by simp [genRightM]
  | (i, val) :: rest, hpw => by
      rw [List.pairwise_cons] at hpw
      simp only [genRightM, TimeM.ret_bind]
      split_ifs with hlt
      · simp only [TimeM.ret_pure, List.pairwise_cons]
        refine ⟨fun x hx => ?_, genRightM_pairwise m rest hpw.2⟩
        obtain ⟨i', hxEq, _, hmem⟩ := (genRightM_mem m rest x).mp hx
        have hlt' := hpw.1 (i', x.2) hmem
        rw [hxEq]; dsimp only; omega
      · simp only [TimeM.ret_pure]
        exact genRightM_pairwise m rest hpw.2

/-- Running time of `genUpM` is `L.length + 1`. -/
theorem genUpM_time (s k : ℕ) :
    ∀ L : List DiagEntry, (genUpM s k L).time = L.length + 1
  | [] => by simp [genUpM]
  | (i, val) :: rest => by
      simp only [genUpM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      split_ifs <;> simp [genUpM_time s k rest] <;> omega

/-- `genUpM` does not increase list length. -/
theorem genUpM_length_le (s k : ℕ) :
    ∀ L : List DiagEntry, (genUpM s k L).ret.length ≤ L.length
  | [] => by simp [genUpM]
  | (i, val) :: rest => by
      simp only [genUpM, TimeM.ret_bind, List.length_cons]
      split_ifs
      · simp only [TimeM.ret_pure, List.length_cons]
        exact Nat.succ_le_succ (genUpM_length_le s k rest)
      · simp only [TimeM.ret_pure]
        exact Nat.le_succ_of_le (genUpM_length_le s k rest)

/-- Membership characterization for `genUpM`. -/
theorem genUpM_mem (s k : ℕ) :
    ∀ (L : List DiagEntry) (x : DiagEntry),
      x ∈ (genUpM s k L).ret ↔ (s - x.1) + 1 < k ∧ x ∈ L
  | [], x => by simp [genUpM]
  | (i, val) :: rest, x => by
      simp only [genUpM, TimeM.ret_bind]
      split_ifs with hlt
      · simp only [TimeM.ret_pure, List.mem_cons, genUpM_mem s k rest]
        constructor
        · rintro (rfl | ⟨hi, hmem⟩)
          · exact ⟨hlt, Or.inl rfl⟩
          · exact ⟨hi, Or.inr hmem⟩
        · rintro ⟨hi, (rfl | hmem)⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hi, hmem⟩
      · simp only [TimeM.ret_pure, List.mem_cons, genUpM_mem s k rest]
        constructor
        · rintro ⟨hi, hmem⟩; exact ⟨hi, Or.inr hmem⟩
        · rintro ⟨hi, (rfl | hmem)⟩
          · exact absurd hi hlt
          · exact ⟨hi, hmem⟩

/-- `genUpM` preserves strict index monotonicity. -/
theorem genUpM_pairwise (s k : ℕ) :
    ∀ L : List DiagEntry, L.Pairwise (fun a b => a.1 < b.1) →
      (genUpM s k L).ret.Pairwise (fun a b => a.1 < b.1)
  | [], _ => by simp [genUpM]
  | (i, val) :: rest, hpw => by
      rw [List.pairwise_cons] at hpw
      simp only [genUpM, TimeM.ret_bind]
      split_ifs with hlt
      · simp only [TimeM.ret_pure, List.pairwise_cons]
        refine ⟨fun x hx => ?_, genUpM_pairwise s k rest hpw.2⟩
        exact hpw.1 x ((genUpM_mem s k rest x).mp hx).2
      · simp only [TimeM.ret_pure]
        exact genUpM_pairwise s k rest hpw.2

/-- Running time of `mergeCandsM` is at most `xs.length + ys.length + 1`. -/
theorem mergeCandsM_time_le :
    ∀ (xs ys : List DiagEntry), (mergeCandsM xs ys).time ≤ xs.length + ys.length + 1
  | [], [] => by simp [mergeCandsM]
  | [], (i, b) :: ys => by
      simp only [mergeCandsM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons,
        List.length_nil]
      have := mergeCandsM_time_le [] ys
      simp only [List.length_nil, zero_add] at this
      omega
  | (i, l) :: xs, [] => by
      simp only [mergeCandsM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons,
        List.length_nil]
      have := mergeCandsM_time_le xs []
      simp only [List.length_nil, add_zero] at this
      omega
  | (i₁, l) :: xs, (i₂, b) :: ys => by
      simp only [mergeCandsM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      split_ifs
      · simp only [TimeM.time_bind, TimeM.time_pure]
        have := mergeCandsM_time_le xs ((i₂, b) :: ys)
        simp only [List.length_cons] at this
        omega
      · simp only [TimeM.time_bind, TimeM.time_pure]
        have := mergeCandsM_time_le ((i₁, l) :: xs) ys
        simp only [List.length_cons] at this
        omega
      · simp only [TimeM.time_bind, TimeM.time_pure]
        have := mergeCandsM_time_le xs ys
        omega

/-- `mergeCandsM` outputs at most `xs.length + ys.length` candidates. -/
theorem mergeCandsM_length_le :
    ∀ (xs ys : List DiagEntry), (mergeCandsM xs ys).ret.length ≤ xs.length + ys.length
  | [], [] => by simp [mergeCandsM]
  | [], (i, b) :: ys => by
      simp only [mergeCandsM, TimeM.ret_bind, TimeM.ret_pure, List.length_cons,
        List.length_nil]
      have := mergeCandsM_length_le [] ys
      simp only [List.length_nil, zero_add] at this
      omega
  | (i, l) :: xs, [] => by
      simp only [mergeCandsM, TimeM.ret_bind, TimeM.ret_pure, List.length_cons,
        List.length_nil]
      have := mergeCandsM_length_le xs []
      simp only [List.length_nil, add_zero] at this
      omega
  | (i₁, l) :: xs, (i₂, b) :: ys => by
      simp only [mergeCandsM, TimeM.ret_bind, List.length_cons]
      split_ifs
      · simp only [TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
        have := mergeCandsM_length_le xs ((i₂, b) :: ys)
        simp only [List.length_cons] at this
        omega
      · simp only [TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
        have := mergeCandsM_length_le ((i₁, l) :: xs) ys
        simp only [List.length_cons] at this
        omega
      · simp only [TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
        have := mergeCandsM_length_le xs ys
        omega

/-- Full correctness and sortedness specification of `mergeCandsM`. -/
theorem mergeCandsM_spec :
    ∀ (xs ys : List DiagEntry),
      xs.Pairwise (fun a b => a.1 < b.1) →
      ys.Pairwise (fun a b => a.1 < b.1) →
      (mergeCandsM xs ys).ret.Pairwise (fun a b => a.1 < b.1) ∧
      (∀ i l b, (i, l, b) ∈ (mergeCandsM xs ys).ret →
        ((i, l) ∈ xs ∨ (l = (none, none) ∧ ∀ l', (i, l') ∉ xs)) ∧
        ((i, b) ∈ ys ∨ (b = (none, none) ∧ ∀ b', (i, b') ∉ ys)) ∧
        ((∃ l', (i, l') ∈ xs) ∨ (∃ b', (i, b') ∈ ys))) ∧
      (∀ i, (∃ l, (i, l) ∈ xs) ∨ (∃ b, (i, b) ∈ ys) →
        ∃ l b, (i, l, b) ∈ (mergeCandsM xs ys).ret)
  | [], [], _, _ => by simp [mergeCandsM]
  | [], (i, b) :: ys, _, hpy => by
      rw [List.pairwise_cons] at hpy
      have ih := mergeCandsM_spec [] ys List.Pairwise.nil hpy.2
      simp only [mergeCandsM, TimeM.ret_bind, TimeM.ret_pure]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨fun c hc => ?_, ih.1⟩
        rcases (ih.2.1 c.1 c.2.1 c.2.2 hc).2.2 with ⟨_, hnil⟩ | ⟨b', hb'⟩
        · simp at hnil
        · exact hpy.1 (c.1, b') hb'
      · intro i' l' b' hmem
        rcases List.mem_cons.mp hmem with hEq | htail
        · cases hEq
          exact ⟨Or.inr ⟨rfl, fun _ h => by simp at h⟩, Or.inl (List.mem_cons_self ..),
            Or.inr ⟨b, List.mem_cons_self ..⟩⟩
        · have h := ih.2.1 i' l' b' htail
          refine ⟨Or.inr ⟨(h.1.resolve_left (by simp)).1, fun _ hm => by simp at hm⟩,
            ?_, ?_⟩
          · rcases h.2.1 with hmemY | ⟨rfl, hnotY⟩
            · exact Or.inl (List.mem_cons_of_mem _ hmemY)
            · refine Or.inr ⟨rfl, fun b'' hb'' => ?_⟩
              rcases List.mem_cons.mp hb'' with hEq | htl
              · cases hEq
                rcases h.2.2 with ⟨_, hnil⟩ | ⟨b₀, hb₀⟩
                · simp at hnil
                · exact Nat.lt_irrefl i (hpy.1 (i, b₀) hb₀)
              · exact hnotY b'' htl
          · rcases h.2.2 with ⟨_, hnil⟩ | ⟨b₀, hb₀⟩
            · simp at hnil
            · exact Or.inr ⟨b₀, List.mem_cons_of_mem _ hb₀⟩
      · intro i' h
        rcases h with ⟨_, hnil⟩ | ⟨b', hb'⟩
        · simp at hnil
        · rcases List.mem_cons.mp hb' with hEq | htl
          · cases hEq; exact ⟨(none, none), b, List.mem_cons_self ..⟩
          · obtain ⟨l₀, b₀, hmem⟩ := ih.2.2 i' (Or.inr ⟨b', htl⟩)
            exact ⟨l₀, b₀, List.mem_cons_of_mem _ hmem⟩
  | (i, l) :: xs, [], hpx, _ => by
      rw [List.pairwise_cons] at hpx
      have ih := mergeCandsM_spec xs [] hpx.2 List.Pairwise.nil
      simp only [mergeCandsM, TimeM.ret_bind, TimeM.ret_pure]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨fun c hc => ?_, ih.1⟩
        rcases (ih.2.1 c.1 c.2.1 c.2.2 hc).2.2 with ⟨l', hl'⟩ | ⟨_, hnil⟩
        · exact hpx.1 (c.1, l') hl'
        · simp at hnil
      · intro i' l' b' hmem
        rcases List.mem_cons.mp hmem with hEq | htail
        · cases hEq
          exact ⟨Or.inl (List.mem_cons_self ..), Or.inr ⟨rfl, fun _ h => by simp at h⟩,
            Or.inl ⟨l, List.mem_cons_self ..⟩⟩
        · have h := ih.2.1 i' l' b' htail
          refine ⟨?_,
            Or.inr ⟨(h.2.1.resolve_left (by simp)).1, fun _ hm => by simp at hm⟩, ?_⟩
          · rcases h.1 with hmemX | ⟨rfl, hnotX⟩
            · exact Or.inl (List.mem_cons_of_mem _ hmemX)
            · refine Or.inr ⟨rfl, fun l'' hl'' => ?_⟩
              rcases List.mem_cons.mp hl'' with hEq | htl
              · cases hEq
                rcases h.2.2 with ⟨l₀, hl₀⟩ | ⟨_, hnil⟩
                · exact Nat.lt_irrefl i (hpx.1 (i, l₀) hl₀)
                · simp at hnil
              · exact hnotX l'' htl
          · rcases h.2.2 with ⟨l₀, hl₀⟩ | ⟨_, hnil⟩
            · exact Or.inl ⟨l₀, List.mem_cons_of_mem _ hl₀⟩
            · simp at hnil
      · intro i' h
        rcases h with ⟨l', hl'⟩ | ⟨_, hnil⟩
        · rcases List.mem_cons.mp hl' with hEq | htl
          · cases hEq; exact ⟨l, (none, none), List.mem_cons_self ..⟩
          · obtain ⟨l₀, b₀, hmem⟩ := ih.2.2 i' (Or.inl ⟨l', htl⟩)
            exact ⟨l₀, b₀, List.mem_cons_of_mem _ hmem⟩
        · simp at hnil
  | (i₁, l) :: xs, (i₂, b) :: ys, hpx, hpy => by
      rw [List.pairwise_cons] at hpx hpy
      simp only [mergeCandsM, TimeM.ret_bind]
      split_ifs with hlt1 hlt2
      · have ih := mergeCandsM_spec xs ((i₂, b) :: ys) hpx.2 (List.pairwise_cons.mpr hpy)
        simp only [TimeM.ret_bind, TimeM.ret_pure]
        refine ⟨?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun c hc => ?_, ih.1⟩
          rcases (ih.2.1 c.1 c.2.1 c.2.2 hc).2.2 with ⟨l', hl'⟩ | ⟨b', hb'⟩
          · exact hpx.1 (c.1, l') hl'
          · rcases List.mem_cons.mp hb' with hEq | htl
            · cases hEq; exact hlt1
            · exact lt_trans hlt1 (hpy.1 (c.1, b') htl)
        · intro i' l' b' hmem
          rcases List.mem_cons.mp hmem with hEq | htail
          · cases hEq
            refine ⟨Or.inl (List.mem_cons_self ..), Or.inr ⟨rfl, fun b'' hb'' => ?_⟩,
              Or.inl ⟨l, List.mem_cons_self ..⟩⟩
            rcases List.mem_cons.mp hb'' with hE | htl
            · cases hE; exact Nat.lt_irrefl _ hlt1
            · exact Nat.lt_asymm hlt1 (hpy.1 (i₁, b'') htl)
          · have h := ih.2.1 i' l' b' htail
            have hi1_lt : i₁ < i' := by
              rcases h.2.2 with ⟨l₀, hl₀⟩ | ⟨b₀, hb₀⟩
              · exact hpx.1 (i', l₀) hl₀
              · rcases List.mem_cons.mp hb₀ with hE | htl
                · cases hE; exact hlt1
                · exact lt_trans hlt1 (hpy.1 (i', b₀) htl)
            refine ⟨?_, h.2.1, ?_⟩
            · rcases h.1 with hmX | ⟨rfl, hnX⟩
              · exact Or.inl (List.mem_cons_of_mem _ hmX)
              · refine Or.inr ⟨rfl, fun l'' hl'' => ?_⟩
                rcases List.mem_cons.mp hl'' with hE | htl
                · cases hE; exact Nat.lt_irrefl _ hi1_lt
                · exact hnX l'' htl
            · rcases h.2.2 with ⟨l₀, hl₀⟩ | ⟨b₀, hb₀⟩
              · exact Or.inl ⟨l₀, List.mem_cons_of_mem _ hl₀⟩
              · exact Or.inr ⟨b₀, hb₀⟩
        · intro i' h
          rcases h with ⟨l', hl'⟩ | ⟨b', hb'⟩
          · rcases List.mem_cons.mp hl' with hEq | htl
            · cases hEq; exact ⟨l, (none, none), List.mem_cons_self ..⟩
            · obtain ⟨l₀, b₀, hm⟩ := ih.2.2 i' (Or.inl ⟨l', htl⟩)
              exact ⟨l₀, b₀, List.mem_cons_of_mem _ hm⟩
          · obtain ⟨l₀, b₀, hm⟩ := ih.2.2 i' (Or.inr ⟨b', hb'⟩)
            exact ⟨l₀, b₀, List.mem_cons_of_mem _ hm⟩
      · have ih := mergeCandsM_spec ((i₁, l) :: xs) ys (List.pairwise_cons.mpr hpx) hpy.2
        simp only [TimeM.ret_bind, TimeM.ret_pure]
        refine ⟨?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun c hc => ?_, ih.1⟩
          rcases (ih.2.1 c.1 c.2.1 c.2.2 hc).2.2 with ⟨l', hl'⟩ | ⟨b', hb'⟩
          · rcases List.mem_cons.mp hl' with hEq | htl
            · cases hEq; exact hlt2
            · exact lt_trans hlt2 (hpx.1 (c.1, l') htl)
          · exact hpy.1 (c.1, b') hb'
        · intro i' l' b' hmem
          rcases List.mem_cons.mp hmem with hEq | htail
          · cases hEq
            refine ⟨Or.inr ⟨rfl, fun l'' hl'' => ?_⟩, Or.inl (List.mem_cons_self ..),
              Or.inr ⟨b, List.mem_cons_self ..⟩⟩
            rcases List.mem_cons.mp hl'' with hE | htl
            · cases hE; exact Nat.lt_irrefl _ hlt2
            · exact Nat.lt_asymm hlt2 (hpx.1 (i₂, l'') htl)
          · have h := ih.2.1 i' l' b' htail
            have hi2_lt : i₂ < i' := by
              rcases h.2.2 with ⟨l₀, hl₀⟩ | ⟨b₀, hb₀⟩
              · rcases List.mem_cons.mp hl₀ with hE | htl
                · cases hE; exact hlt2
                · exact lt_trans hlt2 (hpx.1 (i', l₀) htl)
              · exact hpy.1 (i', b₀) hb₀
            refine ⟨h.1, ?_, ?_⟩
            · rcases h.2.1 with hmY | ⟨rfl, hnY⟩
              · exact Or.inl (List.mem_cons_of_mem _ hmY)
              · refine Or.inr ⟨rfl, fun b'' hb'' => ?_⟩
                rcases List.mem_cons.mp hb'' with hE | htl
                · cases hE; exact Nat.lt_irrefl _ hi2_lt
                · exact hnY b'' htl
            · rcases h.2.2 with ⟨l₀, hl₀⟩ | ⟨b₀, hb₀⟩
              · exact Or.inl ⟨l₀, hl₀⟩
              · exact Or.inr ⟨b₀, List.mem_cons_of_mem _ hb₀⟩
        · intro i' h
          rcases h with ⟨l', hl'⟩ | ⟨b', hb'⟩
          · obtain ⟨l₀, b₀, hm⟩ := ih.2.2 i' (Or.inl ⟨l', hl'⟩)
            exact ⟨l₀, b₀, List.mem_cons_of_mem _ hm⟩
          · rcases List.mem_cons.mp hb' with hEq | htl
            · cases hEq; exact ⟨(none, none), b, List.mem_cons_self ..⟩
            · obtain ⟨l₀, b₀, hm⟩ := ih.2.2 i' (Or.inr ⟨b', htl⟩)
              exact ⟨l₀, b₀, List.mem_cons_of_mem _ hm⟩
      · have hiEq : i₁ = i₂ := by omega
        subst hiEq
        have ih := mergeCandsM_spec xs ys hpx.2 hpy.2
        simp only [TimeM.ret_bind, TimeM.ret_pure]
        refine ⟨?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun c hc => ?_, ih.1⟩
          rcases (ih.2.1 c.1 c.2.1 c.2.2 hc).2.2 with ⟨l', hl'⟩ | ⟨b', hb'⟩
          · exact hpx.1 (c.1, l') hl'
          · exact hpy.1 (c.1, b') hb'
        · intro i' l' b' hmem
          rcases List.mem_cons.mp hmem with hEq | htail
          · cases hEq
            exact ⟨Or.inl (List.mem_cons_self ..), Or.inl (List.mem_cons_self ..),
              Or.inl ⟨l, List.mem_cons_self ..⟩⟩
          · have h := ih.2.1 i' l' b' htail
            have hi1_lt : i₁ < i' := by
              rcases h.2.2 with ⟨l₀, hl₀⟩ | ⟨b₀, hb₀⟩
              · exact hpx.1 (i', l₀) hl₀
              · exact hpy.1 (i', b₀) hb₀
            refine ⟨?_, ?_, ?_⟩
            · rcases h.1 with hmX | ⟨rfl, hnX⟩
              · exact Or.inl (List.mem_cons_of_mem _ hmX)
              · refine Or.inr ⟨rfl, fun l'' hl'' => ?_⟩
                rcases List.mem_cons.mp hl'' with hE | htl
                · cases hE; exact Nat.lt_irrefl _ hi1_lt
                · exact hnX l'' htl
            · rcases h.2.1 with hmY | ⟨rfl, hnY⟩
              · exact Or.inl (List.mem_cons_of_mem _ hmY)
              · refine Or.inr ⟨rfl, fun b'' hb'' => ?_⟩
                rcases List.mem_cons.mp hb'' with hE | htl
                · cases hE; exact Nat.lt_irrefl _ hi1_lt
                · exact hnY b'' htl
            · rcases h.2.2 with ⟨l₀, hl₀⟩ | ⟨b₀, hb₀⟩
              · exact Or.inl ⟨l₀, List.mem_cons_of_mem _ hl₀⟩
              · exact Or.inr ⟨b₀, List.mem_cons_of_mem _ hb₀⟩
        · intro i' h
          rcases h with ⟨l', hl'⟩ | ⟨b', hb'⟩
          · rcases List.mem_cons.mp hl' with hEq | htl
            · cases hEq; exact ⟨l, b, List.mem_cons_self ..⟩
            · obtain ⟨l₀, b₀, hm⟩ := ih.2.2 i' (Or.inl ⟨l', htl⟩)
              exact ⟨l₀, b₀, List.mem_cons_of_mem _ hm⟩
          · rcases List.mem_cons.mp hb' with hEq | htl
            · cases hEq; exact ⟨l, b, List.mem_cons_self ..⟩
            · obtain ⟨l₀, b₀, hm⟩ := ih.2.2 i' (Or.inr ⟨b', htl⟩)
              exact ⟨l₀, b₀, List.mem_cons_of_mem _ hm⟩


end Papers.arxiv_2508_10537
