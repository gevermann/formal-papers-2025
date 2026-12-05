module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00301.BoundingTrajectories
public import Papers.arxiv_2504_00301.DCGraph

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contraction Map, Wall-Crossing Homotopy, and Unique Stationary Trajectory

This module formalizes Subsection 3.3 (`main.tex` lines 662–831) and the stationary arrival-time
fixed-point and scaling laws (`main.tex` lines 845–849, 1618–1631) of `arXiv:2504.00301`:
fixed-graph contraction $T(G)$ (`stepMap`), dynamic graph $G^{(s)}$ (`rampStepGraph`) and
recurrence graph $G_k$ (`recurrenceGraph`), wall-crossing homotopy (`rampHomotopyHomeomorph`,
`exists_wallCrossing_partition`, `norm_stepMap_rampStepGraph_sub_le`), exponential convergence
(`contractionConst`, `upperTrajSeq_sub_lowerTrajSeq_le`), and unique `stationaryTraj` /
`stationaryInv` with nonlinear fixed-point and scaling laws.

## Main declarations

- `Papers.arxiv_2504_00301.stepMap`, `Papers.arxiv_2504_00301.stepMap_mono_of_stepDist_le`,
  `Papers.arxiv_2504_00301.norm_stepMap_sub_le`
- `Papers.arxiv_2504_00301.rampStepGraph`, `Papers.arxiv_2504_00301.recurrenceGraph`,
  `Papers.arxiv_2504_00301.trajInv_rampStep_loc_eq_stepMap_iff`,
  `Papers.arxiv_2504_00301.IsRecurrenceR.trajInv_loc_eq_stepMap`
- `Papers.arxiv_2504_00301.stepMap_rampStepGraph_le`,
  `Papers.arxiv_2504_00301.rampHomotopyHomeomorph`,
  `Papers.arxiv_2504_00301.exists_wallCrossing_partition`,
  `Papers.arxiv_2504_00301.norm_stepMap_rampStepGraph_sub_le`,
  `Papers.arxiv_2504_00301.norm_trajInv_rampStep_loc_sub_le`
- `Papers.arxiv_2504_00301.contractionConst`,
  `Papers.arxiv_2504_00301.upperTrajSeq_sub_lowerTrajSeq_le`,
  `Papers.arxiv_2504_00301.existsUnique_isStationaryTrajectory`,
  `Papers.arxiv_2504_00301.stationaryTraj`, `Papers.arxiv_2504_00301.stationaryInv`,
  `Papers.arxiv_2504_00301.loc_eq_sum_stationaryInv`,
  `Papers.arxiv_2504_00301.stationaryTraj_scaleLoc`,
  `Papers.arxiv_2504_00301.stationaryInv_scaleLoc`

## Source correspondence

- `main.tex`:
  - `\label{subsec:contractivity}`,
    `\label{eq:convergenceOfDyn1}` (lines 676–699): `stepMap`, `rampStepGraph`, `recurrenceGraph`,
    `IsRecurrenceR.trajInv_loc_eq_stepMap`.
  - `\label{lemma:contractiveMap}` (lines 704–728): `stepMap_mono_of_stepDist_le`,
    `norm_stepMap_sub_le`.
  - `\label{eq:ym}`, `\label{eq:TG=t}` (lines 730–742): `trajInv_rampStep_loc_eq_stepMap_iff`,
    `trajInv_rampStep_loc_eq_stepMap`, `stepMap_rampStepGraph_ne_trajInv_example`.
  - `\label{lemma:contractiveMapImproved}`, `\label{eq:proofContractionImproved1}` (lines 744–802):
    `interpVec`, `stepMap_rampStepGraph_le`, `rampHomotopyHomeomorph`,
    `exists_wallCrossing_partition`, `norm_stepMap_rampStepGraph_sub_le`,
    `norm_trajInv_rampStep_loc_sub_le`.
  - `\label{theorem:convergenceOfDynamics}`, `\label{eq:exponentialconvergence}` (lines 665–672,
    804–831): `contractionConst`, `upperTrajSeq_sub_lowerTrajSeq_le`,
    `abs_sub_stationaryTraj_le_of_lowerSpeedAtPos_le`, `eq_of_isStationaryTrajectory`,
    `existsUnique_isStationaryTrajectory`, `stationaryTraj`, `stationaryInv`.
  - `\label{eq:systemStatCar}` (lines 845–849) and `\label{lemma:step3}` scaling (lines 1618–1631):
    `loc_eq_sum_stationaryInv`, `stationaryTraj_scaleLoc`, `stationaryInv_scaleLoc`.

## Formalization Notes

- `\label{eq:TG=t}` (`main.tex` line 741) and `\label{eq:TGtau=t}` (`main.tex` line 761): for a
  strictly increasing vector $s^{(m)} \in (\mathbb{R}_{>0})^N$, $t^{(m)}(a_i) =
  T(G^{(m)})(s^{(m)})(i)$ holds iff $\sum_{j < i} p_j (s^{(m)}(i) - s^{(m)}(j)) \le a_i$
  (`trajInv_rampStep_loc_eq_stepMap_iff`); otherwise $b_{G^{(m)}}(i) = i$ and $t^{(m)}(a_i) <
  T(G^{(m)})(s^{(m)})(i)$ (`stepMap_rampStepGraph_ne_trajInv_example`). Because $T(G^{(s)})(s)(i) =
  \min_{G \in \mathrm{DC}_N} T(G)(s)(i)$ (`stepMap_rampStepGraph_le`), $\tau \mapsto
  T(G^{(\tau)})(s^{(\tau)})$ is continuous on $[0, 1]$ and `\label{lemma:contractiveMapImproved}`
  holds unconditionally; moreover $\sum_{j < i} p_j (t_k(a_i) - t_k(a_j)) \le a_i - a_1 < a_i$
  holds along every `IsRecurrenceR` sequence dominating `lowerSpeedAtPos`, so
  `\label{eq:convergenceOfDyn1}` and `\label{theorem:convergenceOfDynamics}` hold unconditionally.
-/

public section

namespace Papers.arxiv_2504_00301

open Filter Function MeasureTheory Set Topology

/-! ### 1. Fixed-graph contraction operator $T(G)$ -/

/-- Fixed-graph affine arrival-time operator
$T(G)(s)(i) = q_{b_G(i)}^{-1} \bigl(a_i + \sum_{j \le b_G(i)} p_j (s(j) - s(0))\bigr)$ associated
to $G \in \mathrm{DC}_N$ on $0$-indexed vectors $s : \mathrm{Fin}\,N \to \mathbb{R}$. -/
noncomputable def stepMap {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (G : DCGraph N)
    (s : Fin N → ℝ) (i : Fin N) : ℝ :=
  (w.loc i + ∑ j : Fin N with j ≤ G.rightEnd i, w.rate j * (s j - s ⟨0, hN⟩)) /
    w.cum (G.rightEnd i)

/-- Definitional formula for `stepMap` as a map `(Fin N → ℝ) → (Fin N → ℝ)`. -/
theorem stepMap_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (G : DCGraph N) (s : Fin N → ℝ) :
    stepMap w hN G s = fun i ↦ (w.loc i + ∑ j : Fin N with j ≤ G.rightEnd i,
      w.rate j * (s j - s ⟨0, hN⟩)) / w.cum (G.rightEnd i) := by rfl

/-- Coordinate evaluation of `stepMap w hN G s i`. -/
@[simp, grind =] theorem stepMap_apply {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (G : DCGraph N)
    (s : Fin N → ℝ) (i : Fin N) :
    stepMap w hN G s i = (w.loc i + ∑ j : Fin N with j ≤ G.rightEnd i,
      w.rate j * (s j - s ⟨0, hN⟩)) / w.cum (G.rightEnd i) := by rfl

/-- Continuity of `s ↦ stepMap w hN G s` on $\mathbb{R}^N$. -/
theorem continuous_stepMap {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (G : DCGraph N) :
    Continuous (stepMap w hN G) := by
  refine continuous_pi fun i ↦ ?_
  rw [funext fun s ↦ stepMap_apply w hN G s i]
  exact (continuous_const.add (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    ((continuous_apply j).sub (continuous_apply (⟨0, hN⟩ : Fin N))))).div_const _

private noncomputable def prefixStepVal {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (m : Fin N)
    (s : Fin N → ℝ) (i : Fin N) : ℝ :=
  (w.loc i + ∑ j : Fin N with j ≤ m, w.rate j * (s j - s ⟨0, hN⟩)) / w.cum m

private lemma sum_rate_sub_eq_cum_mul_sub_prefixStepVal {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (m : Fin N) (s : Fin N → ℝ) (i : Fin N) (u : ℝ) :
    (∑ j : Fin N with j ≤ m, w.rate j * (u - s j + s ⟨0, hN⟩)) =
      w.cum m * (u - prefixStepVal w hN m s i) + w.loc i := by
  have hsplit : (∑ j : Fin N with j ≤ m, w.rate j * (u - s j + s ⟨0, hN⟩)) =
      w.cum m * u - ∑ j : Fin N with j ≤ m, w.rate j * (s j - s ⟨0, hN⟩) := by
    rw [w.cum_def, cumRate_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, prefixStepVal, mul_sub, mul_div_cancel₀ _ (w.cum_pos m).ne']; ring

private lemma sub_nonneg_and_le_norm_of_stepDist_le {N : ℕ} (hN : 0 < N) {s₀ s₁ : Fin N → ℝ}
    (hstep : ∀ k : Fin N, stepDist s₀ k ≤ stepDist s₁ k) :
    0 ≤ (s₁ - s₀) ⟨0, hN⟩ ∧
      (∀ j : Fin N, 0 ≤ (s₁ j - s₁ ⟨0, hN⟩) - (s₀ j - s₀ ⟨0, hN⟩)) ∧
      ∀ j : Fin N, j ≠ ⟨0, hN⟩ → (s₁ j - s₁ ⟨0, hN⟩) - (s₀ j - s₀ ⟨0, hN⟩) ≤ ‖s₁ - s₀‖ := by
  let d : Fin N → ℝ := s₁ - s₀
  have hd_step : ∀ k : Fin N, 0 ≤ stepDist d k := fun k ↦ by
    rw [stepDist_sub]; exact sub_nonneg.mpr (hstep k)
  have hd0 : 0 ≤ d ⟨0, hN⟩ := by rw [← stepDist_mk_zero hN d]; exact hd_step ⟨0, hN⟩
  refine ⟨hd0, fun j ↦ ?_, fun j _ ↦ ?_⟩
  · have hmem : (⟨0, hN⟩ : Fin N) ∈ ({k : Fin N | k ≤ j} : Finset (Fin N)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (Nat.zero_le _)⟩
    have hp := congrFun (partialSumDist_stepDist d) j
    rw [partialSumDist_def, ← Finset.add_sum_erase _ _ hmem, stepDist_mk_zero hN] at hp
    have hrest := Finset.sum_nonneg fun k (_ : k ∈ ({k | k ≤ j} : Finset _).erase ⟨0, hN⟩) ↦
      hd_step k
    have hdj : (s₁ j - s₁ ⟨0, hN⟩) - (s₀ j - s₀ ⟨0, hN⟩) = d j - d ⟨0, hN⟩ := by dsimp [d]; ring
    linarith
  · have hdj : (s₁ j - s₁ ⟨0, hN⟩) - (s₀ j - s₀ ⟨0, hN⟩) = d j - d ⟨0, hN⟩ := by dsimp [d]; ring
    have hle_abs : d j ≤ ‖s₁ - s₀‖ :=
      (le_abs_self (d j)).trans (by simpa [d, Real.norm_eq_abs] using norm_le_pi_norm (s₁ - s₀) j)
    linarith

private lemma prefixStepVal_bounds_of_stepDist_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {s₀ s₁ : Fin N → ℝ} (hstep : ∀ k : Fin N, stepDist s₀ k ≤ stepDist s₁ k) (m i : Fin N) :
    0 ≤ prefixStepVal w hN m s₁ i - prefixStepVal w hN m s₀ i ∧
      prefixStepVal w hN m s₁ i - prefixStepVal w hN m s₀ i ≤
        (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩) * ‖s₁ - s₀‖ := by
  obtain ⟨_, hdiff_nn, hdiff_le⟩ := sub_nonneg_and_le_norm_of_stepDist_le hN hstep
  have hqm : 0 < w.cum m := w.cum_pos m
  have hsub : prefixStepVal w hN m s₁ i - prefixStepVal w hN m s₀ i =
      (∑ j : Fin N with j ≤ m, w.rate j * ((s₁ j - s₁ ⟨0, hN⟩) - (s₀ j - s₀ ⟨0, hN⟩))) /
        w.cum m := by
    simp only [prefixStepVal, ← sub_div, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      ← mul_sub]
  rw [hsub]
  refine ⟨div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (w.rate_pos j).le (hdiff_nn j))
    hqm.le, ?_⟩
  let S : Finset (Fin N) := {j : Fin N | j ≤ m}
  have h0S : (⟨0, hN⟩ : Fin N) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (Nat.zero_le _)⟩
  have hsum_ub : (∑ j ∈ S, w.rate j * ((s₁ j - s₁ ⟨0, hN⟩) - (s₀ j - s₀ ⟨0, hN⟩))) ≤
      (w.cum m - w.cum ⟨0, hN⟩) * ‖s₁ - s₀‖ := by
    rw [← Finset.add_sum_erase S _ h0S,
      show w.rate ⟨0, hN⟩ * ((s₁ ⟨0, hN⟩ - s₁ ⟨0, hN⟩) - (s₀ ⟨0, hN⟩ - s₀ ⟨0, hN⟩)) = 0 by ring,
      zero_add]
    refine (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
      (hdiff_le j (Finset.ne_of_mem_erase hj)) (w.rate_pos j).le).trans_eq ?_
    rw [← Finset.sum_mul, w.cum_mk_zero hN]; congr 1
    have herase := Finset.add_sum_erase S (fun j ↦ w.rate j) h0S
    have hcum : ∑ j ∈ S, w.rate j = w.cum m := by rw [w.cum_def, cumRate_def]
    linarith
  have hdiv_le : (∑ j ∈ S, w.rate j * ((s₁ j - s₁ ⟨0, hN⟩) - (s₀ j - s₀ ⟨0, hN⟩))) / w.cum m ≤
      (1 - w.cum ⟨0, hN⟩ / w.cum m) * ‖s₁ - s₀‖ :=
    (div_le_div_of_nonneg_right hsum_ub hqm.le).trans_eq
      (by rw [mul_div_right_comm, sub_div, div_self hqm.ne'])
  exact hdiv_le.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left
    (div_le_div_of_nonneg_left (w.cum_pos ⟨0, hN⟩).le hqm
      (w.cum_strictMono.monotone (Fin.mk_le_mk.mpr (by omega)))) 1) (norm_nonneg _))

/-- Coordinatewise monotonicity $T(G)(s_0)(i) \le T(G)(s_1)(i)$ when consecutive step distances
satisfy `stepDist s₀ ≤ stepDist s₁`. -/
theorem stepMap_mono_of_stepDist_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {s₀ s₁ : Fin N → ℝ}
    (hstep : ∀ k : Fin N, stepDist s₀ k ≤ stepDist s₁ k) (G : DCGraph N) (i : Fin N) :
    stepMap w hN G s₀ i ≤ stepMap w hN G s₁ i :=
  sub_nonneg.mp (prefixStepVal_bounds_of_stepDist_le w hN hstep (G.rightEnd i) i).1

/-- Fixed-graph sup-norm contraction
$\|T(G)(s_1) - T(G)(s_0)\|_\infty \le (1 - q_1 / q_N) \|s_1 - s_0\|_\infty$ whenever
`stepDist s₀ ≤ stepDist s₁`. -/
theorem norm_stepMap_sub_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {s₀ s₁ : Fin N → ℝ}
    (hstep : ∀ k : Fin N, stepDist s₀ k ≤ stepDist s₁ k) (G : DCGraph N) :
    ‖stepMap w hN G s₁ - stepMap w hN G s₀‖ ≤
      (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩) * ‖s₁ - s₀‖ := by
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (w.contractionFactor_nonneg hN) (norm_nonneg _))).mpr fun i ↦ ?_
  obtain ⟨hlo, hhi⟩ := prefixStepVal_bounds_of_stepDist_le w hN hstep (G.rightEnd i) i
  change ‖prefixStepVal w hN (G.rightEnd i) s₁ i - prefixStepVal w hN (G.rightEnd i) s₀ i‖ ≤ _
  rwa [Real.norm_eq_abs, abs_of_nonneg hlo]

/-! ### 2. Dynamic downward closed graph $G^{(s)}$ and recurrence graph $G_k$ -/

/-- Dynamic downward closed graph $G^{(s)} \in \mathrm{DC}_N$ attached to a monotone vector
$s : \mathrm{Fin}\,N \to \mathbb{R}$, with directed edges $(i, j)$ ($i < j$) characterized by
$t^{(s)}(a_i) - s(j) + s(0) > 0$ where $t^{(s)} = \mathrm{trajInv}(\mathrm{rampStep}\,w\,hN\,s)$.
-/
noncomputable def rampStepGraph {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (s : Fin N → ℝ)
    (hs : Monotone s) : DCGraph N where
  edges := by
    classical
    exact Finset.univ.filter fun e : DirectedEdge N ↦
      0 < trajInv (rampStep w hN s) (w.loc e.src) - s e.dst + s ⟨0, hN⟩
  lower' e e' hle he := by
    classical
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [DirectedEdge.le_iff] at hle
    have hcar := isCarTrajectory_rampStep w hN fun j ↦ hs (Fin.mk_le_mk.mpr (Nat.zero_le _))
    linarith [monotone_trajInv hcar (w.loc_strictMono.monotone hle.1), hs hle.2]

/-- Definitional edge-set formula for `rampStepGraph`. -/
theorem rampStepGraph_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (s : Fin N → ℝ)
    (hs : Monotone s) :
    (rampStepGraph w hN s hs).edges = by
      classical
      exact Finset.univ.filter fun e : DirectedEdge N ↦
        0 < trajInv (rampStep w hN s) (w.loc e.src) - s e.dst + s ⟨0, hN⟩ := by rfl

/-- Membership of a directed edge in `rampStepGraph w hN s hs`. -/
@[simp, grind =] theorem mem_edges_rampStepGraph {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (s : Fin N → ℝ) (hs : Monotone s) {e : DirectedEdge N} :
    e ∈ (rampStepGraph w hN s hs).edges ↔
      0 < trajInv (rampStep w hN s) (w.loc e.src) - s e.dst + s ⟨0, hN⟩ := by simp [rampStepGraph]

/-- Directed adjacency in `rampStepGraph w hN s hs`. -/
@[simp, grind =] theorem adj_rampStepGraph {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (s : Fin N → ℝ) (hs : Monotone s) (i j : Fin N) :
    (rampStepGraph w hN s hs).adj i j ↔
      i < j ∧ 0 < trajInv (rampStep w hN s) (w.loc i) - s j + s ⟨0, hN⟩ := by
  by_cases hij : i < j
  · simp [← DCGraph.mk'_mem_edges_iff hij, hij]
  · simp [DCGraph.not_adj_of_ge (not_lt.mp hij), hij]

private lemma rampStep_sub_zero_eq {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {s : Fin N → ℝ}
    (hs : Monotone s) (i : Fin N) :
    rampStep w hN s (s i - s ⟨0, hN⟩) = ∑ j : Fin N with j < i, w.rate j * (s i - s j) := by
  rw [rampStep_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show s i - s ⟨0, hN⟩ - s j + s ⟨0, hN⟩ = s i - s j by ring]
  by_cases hji : j < i
  · rw [ite_eq_left hji, max_eq_left (sub_nonneg.mpr (hs hji.le))]
  · rw [ite_eq_right hji, max_eq_right (sub_nonpos.mpr (hs (not_lt.mp hji))), mul_zero]

private lemma sub_zero_le_trajInv_rampStep_iff {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {s : Fin N → ℝ} (hs : Monotone s) (i j : Fin N) :
    s j - s ⟨0, hN⟩ ≤ trajInv (rampStep w hN s) (w.loc i) ↔
      (∑ k : Fin N with k < j, w.rate k * (s j - s k)) ≤ w.loc i := by
  have hcar := isCarTrajectory_rampStep w hN fun k ↦ hs (Fin.mk_le_mk.mpr (Nat.zero_le _))
  rw [le_trajInv_iff hcar (sub_nonneg.mpr (hs (Fin.mk_le_mk.mpr (Nat.zero_le _))))
    (w.loc_pos i).le, rampStep_sub_zero_eq w hN hs j]

private lemma lt_trajInv_rampStep_sub_zero_iff {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {s : Fin N → ℝ} (hs : Monotone s) (i j : Fin N) :
    0 < trajInv (rampStep w hN s) (w.loc i) - s j + s ⟨0, hN⟩ ↔
      (∑ k : Fin N with k < j, w.rate k * (s j - s k)) < w.loc i := by
  have hcar := isCarTrajectory_rampStep w hN fun k ↦ hs (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hiff : 0 < trajInv (rampStep w hN s) (w.loc i) - s j + s ⟨0, hN⟩ ↔
      ¬ trajInv (rampStep w hN s) (w.loc i) ≤ s j - s ⟨0, hN⟩ := by
    constructor <;> intro h <;> linarith
  rw [hiff, trajInv_le_iff hcar (w.loc_pos i).le
    (sub_nonneg.mpr (hs (Fin.mk_le_mk.mpr (Nat.zero_le _)))),
    rampStep_sub_zero_eq w hN hs j, not_le]

private lemma rampStep_eq_sum_filter_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {s : Fin N → ℝ} (m : Fin N) (u : ℝ)
    (hle : ∀ j : Fin N, j ≤ m → 0 ≤ u - s j + s ⟨0, hN⟩)
    (hgt : ∀ j : Fin N, m < j → u - s j + s ⟨0, hN⟩ ≤ 0) :
    rampStep w hN s u = ∑ j : Fin N with j ≤ m, w.rate j * (u - s j + s ⟨0, hN⟩) := by
  rw [rampStep_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjm : j ≤ m
  · rw [ite_eq_left hjm, max_eq_left (hle j hjm)]
  · rw [ite_eq_right hjm, max_eq_right (hgt j (not_le.mp hjm)), mul_zero]

private lemma trajInv_rampStep_eq_prefixStepVal {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {s : Fin N → ℝ} (hs : Monotone s) (m i : Fin N)
    (hm : s m - s ⟨0, hN⟩ ≤ trajInv (rampStep w hN s) (w.loc i))
    (hgt : ∀ j : Fin N, m < j → trajInv (rampStep w hN s) (w.loc i) - s j + s ⟨0, hN⟩ ≤ 0) :
    trajInv (rampStep w hN s) (w.loc i) = prefixStepVal w hN m s i := by
  let ti := trajInv (rampStep w hN s) (w.loc i)
  have hcar := isCarTrajectory_rampStep w hN fun k ↦ hs (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hloc : w.loc i = w.cum m * (ti - prefixStepVal w hN m s i) + w.loc i := by
    rw [← sum_rate_sub_eq_cum_mul_sub_prefixStepVal w hN m s i ti,
      ← rampStep_eq_sum_filter_le w hN m ti (fun j hj ↦ by linarith [hs hj]) hgt]
    exact (apply_trajInv hcar (w.loc_pos i).le).symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
    w.cum m * (ti - prefixStepVal w hN m s i) = 0)).resolve_left (w.cum_pos m).ne')

private lemma trajInv_rampStep_loc_eq_min_prefixStepVal {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {s : Fin N → ℝ} (hs : Monotone s) (i : Fin N) :
    (∃ m : Fin N, trajInv (rampStep w hN s) (w.loc i) = prefixStepVal w hN m s i) ∧
      ∀ m : Fin N, trajInv (rampStep w hN s) (w.loc i) ≤ prefixStepVal w hN m s i := by
  let ti := trajInv (rampStep w hN s) (w.loc i)
  have hcar := isCarTrajectory_rampStep w hN fun k ↦ hs (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hti_nn : 0 ≤ ti := trajInv_nonneg hcar _
  classical
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ s j - s ⟨0, hN⟩ ≤ ti
  have hS : S.Nonempty := ⟨⟨0, hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
  refine ⟨⟨S.max' hS, trajInv_rampStep_eq_prefixStepVal w hN hs (S.max' hS) i
    (Finset.mem_filter.mp (S.max'_mem hS)).2 fun j hj ↦ ?_⟩, fun m ↦ ?_⟩
  · have hnotS : j ∉ S := fun hjS ↦ (not_le_of_gt hj) (S.le_max' j hjS)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotS; linarith
  · have hap := apply_trajInv hcar (w.loc_pos i).le
    rw [rampStep_def] at hap
    have hge : (∑ j : Fin N with j ≤ m, w.rate j * (ti - s j + s ⟨0, hN⟩)) ≤ w.loc i := by
      rw [← hap]
      exact (Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (le_max_left _ _) (w.rate_pos j).le).trans
        (Finset.sum_le_univ_sum_of_nonneg fun j ↦
          mul_nonneg (w.rate_pos j).le (le_max_right _ _))
    rw [sum_rate_sub_eq_cum_mul_sub_prefixStepVal w hN m s i ti] at hge
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith) (w.cum_pos m))

private lemma trajInv_rampStep_loc_eq_stepMap_of_lt_rightEnd {N : ℕ} (w : ParamSpace N)
    (hN : 0 < N) {s : Fin N → ℝ} (hs : Monotone s) {i : Fin N}
    (hlt : i < (rampStepGraph w hN s hs).rightEnd i) :
    trajInv (rampStep w hN s) (w.loc i) = stepMap w hN (rampStepGraph w hN s hs) s i := by
  let G := rampStepGraph w hN s hs
  have hpos_b : 0 < trajInv (rampStep w hN s) (w.loc i) - s (G.rightEnd i) + s ⟨0, hN⟩ :=
    ((adj_rampStepGraph w hN s hs i _).mp (DCGraph.lt_rightEnd_iff_adj.mp hlt)).2
  refine trajInv_rampStep_eq_prefixStepVal w hN hs (G.rightEnd i) i (by linarith) fun j hj ↦ ?_
  by_contra! hp
  exact (not_le_of_gt hj) (DCGraph.adj_iff_lt_and_le_rightEnd.mp
    ((adj_rampStepGraph w hN s hs i j).mpr ⟨hlt.trans hj, hp⟩)).2

/-- Exact criterion for $t^{(s)}(a_i) = T(G^{(s)})(s)(i)$: for any monotone vector $s$, the
inverse arrival time `trajInv (rampStep w hN s) (w.loc i)` agrees with
`stepMap w hN (rampStepGraph w hN s hs) s i` if and only if
$\sum_{j < i} p_j (s(i) - s(j)) \le a_i$. -/
theorem trajInv_rampStep_loc_eq_stepMap_iff {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {s : Fin N → ℝ} (hs : Monotone s) (i : Fin N) :
    trajInv (rampStep w hN s) (w.loc i) = stepMap w hN (rampStepGraph w hN s hs) s i ↔
      (∑ j : Fin N with j < i, w.rate j * (s i - s j)) ≤ w.loc i := by
  let G := rampStepGraph w hN s hs
  let ti := trajInv (rampStep w hN s) (w.loc i)
  have hcar := isCarTrajectory_rampStep w hN fun k ↦ hs (Fin.mk_le_mk.mpr (Nat.zero_le _))
  rcases eq_or_lt_of_le (G.le_rightEnd i) with hbi | hlt
  · have hb_eq : G.rightEnd i = i := hbi.symm
    have hstep_eq : stepMap w hN G s i = prefixStepVal w hN i s i := by
      rw [stepMap_apply, prefixStepVal, hb_eq]
    constructor
    · intro heq
      by_contra! hgt
      have hti_lt : ti < s i - s ⟨0, hN⟩ := by
        by_contra! hge
        exact not_le.mpr hgt ((sub_zero_le_trajInv_rampStep_iff w hN hs i i).mp hge)
      have hap := apply_trajInv hcar (w.loc_pos i).le
      rw [rampStep_def] at hap
      have htail : (∑ j : Fin N, w.rate j * max (ti - s j + s ⟨0, hN⟩) 0) =
          ∑ j : Fin N with j ≤ i, w.rate j * max (ti - s j + s ⟨0, hN⟩) 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hji : j ≤ i
        · rw [ite_eq_left hji]
        · rw [ite_eq_right hji, max_eq_right (by linarith [hs (not_le.mp hji).le]), mul_zero]
      have hloc_gt : (∑ j : Fin N with j ≤ i, w.rate j * (ti - s j + s ⟨0, hN⟩)) < w.loc i := by
        rw [← hap, htail]
        exact Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left
          (le_max_left _ _) (w.rate_pos j).le)
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩,
            mul_lt_mul_of_pos_left (by rw [max_eq_right (by linarith)]; linarith) (w.rate_pos i)⟩
      rw [sum_rate_sub_eq_cum_mul_sub_prefixStepVal w hN i s i ti, ← hstep_eq] at hloc_gt
      change ti = stepMap w hN G s i at heq
      rw [heq, sub_self, mul_zero, zero_add] at hloc_gt; exact (lt_irrefl _ hloc_gt).elim
    · intro hle
      rw [hstep_eq]
      refine trajInv_rampStep_eq_prefixStepVal w hN hs i i
        ((sub_zero_le_trajInv_rampStep_iff w hN hs i i).mpr hle) fun j hj ↦ ?_
      by_contra! hp
      exact (not_le_of_gt hj) ((DCGraph.adj_iff_lt_and_le_rightEnd.mp
        ((adj_rampStepGraph w hN s hs i j).mpr ⟨hj, hp⟩)).2.trans hb_eq.le)
  · refine ⟨fun _ ↦ ?_, fun _ ↦ trajInv_rampStep_loc_eq_stepMap_of_lt_rightEnd w hN hs hlt⟩
    have hpos_b := ((adj_rampStepGraph w hN s hs i _).mp (DCGraph.lt_rightEnd_iff_adj.mp hlt)).2
    exact (sub_zero_le_trajInv_rampStep_iff w hN hs i i).mp (by linarith [hs hlt.le])

/-- Evaluation $t^{(s)}(a_i) = T(G^{(s)})(s)(i)$ under $\sum_{j < i} p_j (s(i) - s(j)) \le a_i$. -/
theorem trajInv_rampStep_loc_eq_stepMap {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {s : Fin N → ℝ} (hs : Monotone s)
    (hgap : ∀ i : Fin N, (∑ j : Fin N with j < i, w.rate j * (s i - s j)) ≤ w.loc i)
    (i : Fin N) :
    trajInv (rampStep w hN s) (w.loc i) = stepMap w hN (rampStepGraph w hN s hs) s i :=
  (trajInv_rampStep_loc_eq_stepMap_iff w hN hs i).mpr (hgap i)

/-- Counterexample on `canonicalParam 2` ($a = (1, 2)$, $p = (1, 1)$) showing that an unconstrained
strictly positive strictly increasing vector $s = (1, 10)$ violates
$t^{(s)}(a_i) = T(G^{(s)})(s)(i)$ when $\sum_{j < i} p_j (s(i) - s(j)) > a_i$. -/
theorem stepMap_rampStepGraph_ne_trajInv_example :
    ∃ (w : ParamSpace 2) (s : Fin 2 → ℝ) (hs : Monotone s), (∀ i : Fin 2, 0 < stepDist s i) ∧
      trajInv (rampStep w Nat.zero_lt_two s) (w.loc 1) ≠
        stepMap w Nat.zero_lt_two (rampStepGraph w Nat.zero_lt_two s hs) s 1 := by
  let w : ParamSpace 2 := canonicalParam 2
  let s : Fin 2 → ℝ := ![1, 10]
  have hs_step : ∀ i : Fin 2, 0 < stepDist s i := by
    rintro ⟨_ | _ | m, hm⟩
    · rw [stepDist_mk_zero]; norm_num [s]
    · rw [stepDist_mk_succ]; norm_num [s]
    · omega
  have hs : Monotone s := (pos_and_strictMono_iff_stepDist_pos.mpr hs_step).2.monotone
  refine ⟨w, s, hs, hs_step, fun heq ↦ ?_⟩
  have hle := (trajInv_rampStep_loc_eq_stepMap_iff w Nat.zero_lt_two hs 1).mp heq
  have hsum : (∑ j : Fin 2 with j < (1 : Fin 2), w.rate j * (s 1 - s j)) = 9 := by
    rw [show ({j : Fin 2 | j < (1 : Fin 2)} : Finset (Fin 2)) = {0} by decide,
      Finset.sum_singleton]; norm_num [w, s]
  have hloc : w.loc 1 = 2 := by norm_num [w]
  linarith

/-- Dynamic downward closed graph $G_{k+1} \in \mathrm{DC}_N$ along `IsRecurrenceR w hN y`,
associated to the arrival-time vector $j \mapsto t_k(a_j)$. -/
noncomputable def recurrenceGraph {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℕ → ℝ → ℝ}
    (hy : IsRecurrenceR w hN y) (k : ℕ) : DCGraph N :=
  rampStepGraph w hN (fun j ↦ trajInv (y k) (w.loc j))
    ((monotone_trajInv (hy.isCarTrajectory k)).comp w.loc_strictMono.monotone)

/-- Definitional formula for `recurrenceGraph`. -/
theorem recurrenceGraph_def {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y : ℕ → ℝ → ℝ}
    (hy : IsRecurrenceR w hN y) (k : ℕ) :
    recurrenceGraph hy k = rampStepGraph w hN (fun j ↦ trajInv (y k) (w.loc j))
      ((monotone_trajInv (hy.isCarTrajectory k)).comp w.loc_strictMono.monotone) := by rfl

/-- Directed adjacency in `recurrenceGraph hy k` is characterized by
$t_{k+1}(a_i) - t_k(a_j) + t_k(a_1) > 0$ for $i < j$. -/
@[simp, grind =] theorem adj_recurrenceGraph {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y : ℕ → ℝ → ℝ} (hy : IsRecurrenceR w hN y) (k : ℕ) (i j : Fin N) :
    (recurrenceGraph hy k).adj i j ↔ i < j ∧
      0 < trajInv (y (k + 1)) (w.loc i) - trajInv (y k) (w.loc j) +
        trajInv (y k) (w.loc ⟨0, hN⟩) := by
  have hcongr : trajInv (rampStep w hN (fun l ↦ trajInv (y k) (w.loc l))) = trajInv (y (k + 1)) :=
    trajInv_congr fun t ht ↦ by
      simpa [Nat.add_sub_cancel] using (hy.eq_rampStep (Nat.succ_pos k) ht).symm
  rw [recurrenceGraph_def, adj_rampStepGraph, hcongr]

private lemma cum_le_lowerSpeedAtPos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (j : Fin N)
    {x : ℝ} (hx : w.loc j ≤ x) : w.cum j ≤ lowerSpeedAtPos w hN x := by
  rw [w.cum_def, cumRate_def, lowerSpeedAtPos_def,
    ← Finset.sum_insert (a := (⟨0, hN⟩ : Fin N)) (by simp)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ (w.rate_pos i).le
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hi ⊢
  by_cases hi0 : i = ⟨0, hN⟩
  · exact Or.inl hi0
  · exact Or.inr ⟨Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h),
      (w.loc_strictMono.monotone hi).trans hx⟩

private lemma cumStageDist_le_of_lowerSpeedAtPos_le {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y : ℕ → ℝ → ℝ} (hy : IsRecurrenceR w hN y) (k : ℕ)
    (hspeed : ∀ x : ℝ, 0 ≤ x → lowerSpeedAtPos w hN x ≤ rightDeriv (y k) (trajInv (y k) x))
    (i : Fin N) : cumStageDist w y k i ≤ w.loc i - w.loc ⟨0, hN⟩ := by
  have hsd : ∀ j : Fin N, stageDist w y k j ≤
      if h : j.val + 1 < N then w.loc ⟨j.val + 1, h⟩ - w.loc j else 0 := fun j ↦ by
    rw [stageDist_def]; split_ifs with hj
    · have hlt_loc := w.loc_strictMono (Fin.lt_def.mpr (Nat.lt_succ_self j.val) : j < ⟨_, hj⟩)
      have hle_int : trajInv (y k) (w.loc ⟨j.val + 1, hj⟩) - trajInv (y k) (w.loc j) ≤
          (w.cum j)⁻¹ * (w.loc ⟨j.val + 1, hj⟩ - w.loc j) := by
        rw [hy.trajInv_sub_eq_integral k (w.loc_pos j).le hlt_loc.le]
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
          intervalIntegral.integral_mono_on hlt_loc.le
            (hy.intervalIntegrable_inv_rightDeriv_trajInv k (w.loc_pos j).le hlt_loc.le)
            (intervalIntegrable_const (c := (w.cum j)⁻¹)) fun u hu ↦
              inv_anti₀ (w.cum_pos j) ((cum_le_lowerSpeedAtPos w hN j hu.1).trans
                (hspeed u ((w.loc_pos j).le.trans hu.1)))
      calc w.cum j * (trajInv (y k) (w.loc ⟨j.val + 1, hj⟩) - trajInv (y k) (w.loc j))
          ≤ w.cum j * ((w.cum j)⁻¹ * (w.loc ⟨j.val + 1, hj⟩ - w.loc j)) :=
            mul_le_mul_of_nonneg_left hle_int (w.cum_pos j).le
        _ = w.loc ⟨j.val + 1, hj⟩ - w.loc j := by
            rw [← mul_assoc, mul_inv_cancel₀ (w.cum_pos j).ne', one_mul]
    · exact le_rfl
  suffices ∀ (m : ℕ) (hm : m < N), cumStageDist w y k ⟨m, hm⟩ ≤ w.loc ⟨m, hm⟩ - w.loc ⟨0, hN⟩ from
    this i.val i.isLt
  intro m; induction m with
  | zero =>
    intro hm; rw [show (⟨0, hm⟩ : Fin N) = ⟨0, hN⟩ from rfl, sub_self, cumStageDist_def]
    exact le_of_eq (Finset.sum_eq_zero fun j hj ↦ by simp [Fin.lt_def] at hj)
  | succ m ihm =>
    intro hm
    have hm' : m < N := Nat.lt_of_succ_lt hm
    have hset : ({j : Fin N | j < ⟨m + 1, hm⟩} : Finset (Fin N)) =
        insert ⟨m, hm'⟩ ({j : Fin N | j < ⟨m, hm'⟩} : Finset (Fin N)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.lt_def]; omega
    rw [cumStageDist_def, hset, Finset.sum_insert (by simp), ← cumStageDist_def]
    have hsd_m := hsd ⟨m, hm'⟩; simp only [hm, ↓reduceDIte] at hsd_m; linarith [ihm hm']

private lemma lowerSpeedAtPos_le_lowerTrajSeq_all {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    ∀ k : ℕ, ∀ {x : ℝ}, 0 ≤ x →
      lowerSpeedAtPos w hN x ≤
        rightDeriv (lowerTrajSeq w hN k) (trajInv (lowerTrajSeq w hN k) x)
  | 0, x, hx => by rw [rightDeriv_lowerTrajSeq_zero_trajInv w hN hx, ← lowerSpeedAtPos_def]
  | k + 1, x, hx => by
    have hy := isRecurrenceR_lowerTrajSeq w hN
    refine (lowerSpeedAtPos_le_lowerTrajSeq_all w hN k hx).trans <|
      hy.rightDeriv_trajInv_le hy.shift_one (fun s hs ↦ ?_) k hx
    rw [rightDeriv_lowerTrajSeq_zero_trajInv w hN hs, hy.rightDeriv_trajInv_succ_eq_sum 0 hs,
      ← Finset.sum_insert (a := (⟨0, hN⟩ : Fin N)) (by simp)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ (w.rate_pos j).le
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hcum := cumStageDist_le_of_lowerSpeedAtPos_le hy 0
      (fun u hu ↦ by rw [rightDeriv_lowerTrajSeq_zero_trajInv w hN hu, ← lowerSpeedAtPos_def]) j
    rcases hj with rfl | ⟨_, hloc⟩ <;> linarith [w.loc_pos ⟨0, hN⟩]

/-- Along any `IsRecurrenceR w hN y` whose initial speed-at-position dominates `lowerSpeedAtPos`,
every step $k \in \mathbb{N}$ satisfies $\sum_{j < i} p_j (t_k(a_i) - t_k(a_j)) \le a_i - a_1$. -/
theorem IsRecurrenceR.sum_rate_trajInv_loc_sub_le {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y : ℕ → ℝ → ℝ} (hy : IsRecurrenceR w hN y)
    (hlo : ∀ x : ℝ, 0 ≤ x → lowerSpeedAtPos w hN x ≤ rightDeriv (y 0) (trajInv (y 0) x))
    (k : ℕ) (i : Fin N) :
    (∑ j : Fin N with j < i, w.rate j * (trajInv (y k) (w.loc i) - trajInv (y k) (w.loc j))) ≤
      w.loc i - w.loc ⟨0, hN⟩ := by
  let s : Fin N → ℝ := fun j ↦ trajInv (y k) (w.loc j)
  have hs : Monotone s := (monotone_trajInv (hy.isCarTrajectory k)).comp w.loc_strictMono.monotone
  change (∑ j : Fin N with j < i, w.rate j * (s i - s j)) ≤ w.loc i - w.loc ⟨0, hN⟩
  rw [← rampStep_sub_zero_eq w hN hs i]
  have heq := hy.eq_rampStep (Nat.succ_pos k)
    (sub_nonneg.mpr (hs (Fin.mk_le_mk.mpr (Nat.zero_le _))) : 0 ≤ s i - s ⟨0, hN⟩)
  simp only [Nat.succ_sub_one] at heq
  rw [← heq, hy.apply_succ_trajInv_sub_eq_cumStageDist k i]
  refine cumStageDist_le_of_lowerSpeedAtPos_le hy k (fun x hx ↦ ?_) i
  exact (lowerSpeedAtPos_le_lowerTrajSeq_all w hN k hx).trans <|
    (isRecurrenceR_lowerTrajSeq w hN).rightDeriv_trajInv_le hy
      (fun u hu ↦ by
        rw [rightDeriv_lowerTrajSeq_zero_trajInv w hN hu, ← lowerSpeedAtPos_def]; exact hlo u hu)
      k hx

/-- Recursive graph-step equation
$t_{k+1}(a_i) = T(G_{k+1})((t_k(a_j))_{j \in \mathrm{Fin}\,N})(i)$ along any `IsRecurrenceR`
sequence whose initial speed-at-position dominates `lowerSpeedAtPos`. -/
theorem IsRecurrenceR.trajInv_loc_eq_stepMap {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y : ℕ → ℝ → ℝ} (hy : IsRecurrenceR w hN y)
    (hlo : ∀ x : ℝ, 0 ≤ x → lowerSpeedAtPos w hN x ≤ rightDeriv (y 0) (trajInv (y 0) x))
    (k : ℕ) (i : Fin N) :
    trajInv (y (k + 1)) (w.loc i) =
      stepMap w hN (recurrenceGraph hy k) (fun j ↦ trajInv (y k) (w.loc j)) i := by
  let s : Fin N → ℝ := fun j ↦ trajInv (y k) (w.loc j)
  have hs : Monotone s := (monotone_trajInv (hy.isCarTrajectory k)).comp w.loc_strictMono.monotone
  have hcongr : trajInv (y (k + 1)) = trajInv (rampStep w hN s) :=
    trajInv_congr fun t ht ↦ by simpa [Nat.add_sub_cancel] using hy.eq_rampStep (Nat.succ_pos k) ht
  rw [hcongr, recurrenceGraph_def]
  exact trajInv_rampStep_loc_eq_stepMap w hN hs
    (fun m ↦ by linarith [hy.sum_rate_trajInv_loc_sub_le hlo k m, w.loc_pos ⟨0, hN⟩]) i

/-! ### 3. Wall-crossing homotopy and dynamic contraction -/

/-- Variational minimality $T(G^{(s)})(s)(i) \le T(G)(s)(i)$ over all $G \in \mathrm{DC}_N$ for
any monotone vector $s : \mathrm{Fin}\,N \to \mathbb{R}$. -/
theorem stepMap_rampStepGraph_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {s : Fin N → ℝ}
    (hs : Monotone s) (G : DCGraph N) (i : Fin N) :
    stepMap w hN (rampStepGraph w hN s hs) s i ≤ stepMap w hN G s i := by
  let Gs := rampStepGraph w hN s hs
  rcases eq_or_lt_of_le (Gs.le_rightEnd i) with hbi | hib
  · let m := G.rightEnd i
    let u := stepMap w hN Gs s i
    have hb_eq : Gs.rightEnd i = i := hbi.symm
    rcases eq_or_lt_of_le (G.le_rightEnd i) with hmi | him
    · change prefixStepVal w hN (Gs.rightEnd i) s i ≤ prefixStepVal w hN (G.rightEnd i) s i
      rw [hb_eq, ← hmi]
    · have hub_loc : (∑ j : Fin N with j ≤ i, w.rate j * (u - s j + s ⟨0, hN⟩)) = w.loc i := by
        have h := sum_rate_sub_eq_cum_mul_sub_prefixStepVal w hN i s i u
        have hu_eq : u = prefixStepVal w hN i s i := by
          change prefixStepVal w hN (Gs.rightEnd i) s i = _; rw [hb_eq]
        rw [hu_eq, sub_self, mul_zero, zero_add] at h; rwa [← hu_eq] at h
      have hu_le_above : ∀ j : Fin N, i < j → u - s j + s ⟨0, hN⟩ ≤ 0 := fun j hij ↦ by
        have hi1_lt : i.val + 1 < N := by rw [Fin.lt_def] at hij; omega
        let i₁ : Fin N := ⟨i.val + 1, hi1_lt⟩
        have hii₁ : i < i₁ := Fin.lt_def.mpr (Nat.lt_succ_self _)
        have hcar := isCarTrajectory_rampStep w hN fun k ↦ hs (Fin.mk_le_mk.mpr (Nat.zero_le _))
        have hti_le : trajInv (rampStep w hN s) (w.loc i) ≤ s i₁ - s ⟨0, hN⟩ := by
          by_contra! hp
          have ha := (adj_rampStepGraph w hN s hs i i₁).mpr ⟨hii₁, by linarith⟩
          exact (not_lt_of_ge ((DCGraph.adj_iff_lt_and_le_rightEnd.mp ha).2.trans hb_eq.le)) hii₁
        have hloc_le : w.loc i ≤ rampStep w hN s (s i₁ - s ⟨0, hN⟩) :=
          (trajInv_le_iff hcar (w.loc_pos i).le
            (sub_nonneg.mpr (hs (Fin.mk_le_mk.mpr (Nat.zero_le _))))).mp hti_le
        rw [rampStep_sub_zero_eq w hN hs i₁,
          show (Finset.univ.filter fun k : Fin N ↦ k < i₁) =
            Finset.univ.filter fun k : Fin N ↦ k ≤ i by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
              Fin.le_def]; dsimp [i₁]; omega] at hloc_le
        have hdiff_le : w.cum i * (u - (s i₁ - s ⟨0, hN⟩)) ≤ 0 := by
          have heq_diff : w.cum i * (u - (s i₁ - s ⟨0, hN⟩)) =
              (∑ k : Fin N with k ≤ i, w.rate k * (u - s k + s ⟨0, hN⟩)) -
                ∑ k : Fin N with k ≤ i, w.rate k * (s i₁ - s k) := by
            rw [w.cum_def, cumRate_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          linarith [hub_loc]
        have hu_le_i₁ : u ≤ s i₁ - s ⟨0, hN⟩ := by
          linarith [nonpos_of_mul_nonpos_right hdiff_le (w.cum_pos i)]
        have hi₁_le_j : i₁ ≤ j := by rw [Fin.le_def]; rw [Fin.lt_def] at hij; dsimp [i₁]; omega
        linarith [hs hi₁_le_j]
      have hsplit : ({j : Fin N | j ≤ m} : Finset (Fin N)) =
          ({j : Fin N | j ≤ i} : Finset (Fin N)) ∪
            ({j : Fin N | i < j ∧ j ≤ m} : Finset (Fin N)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact ⟨fun hjm ↦ (le_or_gt j i).imp id fun hij ↦ ⟨hij, hjm⟩,
          fun h ↦ h.elim (fun hji ↦ hji.trans him.le) And.right⟩
      have hdisj : Disjoint ({j : Fin N | j ≤ i} : Finset (Fin N))
          ({j : Fin N | i < j ∧ j ≤ m} : Finset (Fin N)) :=
        Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
          (not_lt_of_ge (Finset.mem_filter.mp hj₁).2) (Finset.mem_filter.mp hj₂).2.1
      have hsum_le : (∑ j : Fin N with j ≤ m, w.rate j * (u - s j + s ⟨0, hN⟩)) ≤ w.loc i := by
        rw [hsplit, Finset.sum_union hdisj, hub_loc]
        linarith [Finset.sum_nonpos fun j (hj : j ∈ ({j : Fin N | i < j ∧ j ≤ m} : Finset _)) ↦
          mul_nonpos_of_nonneg_of_nonpos (w.rate_pos j).le
            (hu_le_above j (Finset.mem_filter.mp hj).2.1)]
      rw [sum_rate_sub_eq_cum_mul_sub_prefixStepVal w hN m s i u] at hsum_le
      change u ≤ prefixStepVal w hN m s i
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith) (w.cum_pos m))
  · rw [← trajInv_rampStep_loc_eq_stepMap_of_lt_rightEnd w hN hs hib]
    exact (trajInv_rampStep_loc_eq_min_prefixStepVal w hN hs i).2 (G.rightEnd i)

private lemma stepMap_rampStepGraph_eq_inf' {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {s : Fin N → ℝ} (hs : Monotone s) (i : Fin N) :
    stepMap w hN (rampStepGraph w hN s hs) s i =
      Finset.univ.inf' ⟨⊥, Finset.mem_univ _⟩ (fun G : DCGraph N ↦ stepMap w hN G s i) :=
  le_antisymm (Finset.le_inf' _ _ fun G _ ↦ stepMap_rampStepGraph_le w hN hs G i)
    (Finset.inf'_le _ (Finset.mem_univ (rampStepGraph w hN s hs)))

private lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X]
    (S : Finset ι) (hS : S.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x ↦ S.inf' hS (fun i ↦ f i x)) := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a T haT hT ih =>
    exact ((hf a (Finset.mem_cons_self a T)).min
      (ih fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi)))).congr fun x ↦
        (Finset.inf'_cons hT (fun i ↦ f i x)).symm

/-- Affine interpolation $s^{(\tau)} = (1 - \tau) s_0 + \tau s_1$ on $\mathbb{R}^N$. -/
def interpVec {N : ℕ} (s₀ s₁ : Fin N → ℝ) (τ : ℝ) : Fin N → ℝ := (1 - τ) • s₀ + τ • s₁

/-- Definitional formula for `interpVec`. -/
theorem interpVec_def {N : ℕ} (s₀ s₁ : Fin N → ℝ) (τ : ℝ) :
    interpVec s₀ s₁ τ = (1 - τ) • s₀ + τ • s₁ := by rfl

/-- Left endpoint evaluation `interpVec s₀ s₁ 0 = s₀`. -/
@[simp, grind =] theorem interpVec_zero {N : ℕ} (s₀ s₁ : Fin N → ℝ) : interpVec s₀ s₁ 0 = s₀ := by
  simp [interpVec]

/-- Right endpoint evaluation `interpVec s₀ s₁ 1 = s₁`. -/
@[simp, grind =] theorem interpVec_one {N : ℕ} (s₀ s₁ : Fin N → ℝ) : interpVec s₀ s₁ 1 = s₁ := by
  simp [interpVec]

/-- Collinearity increment formula $s^{(v)} - s^{(u)} = (v - u) \cdot (s_1 - s_0)$. -/
theorem interpVec_sub_interpVec {N : ℕ} (s₀ s₁ : Fin N → ℝ) (u v : ℝ) :
    interpVec s₀ s₁ v - interpVec s₀ s₁ u = (v - u) • (s₁ - s₀) := by
  ext i; simp only [interpVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- If `Monotone s₀` and `stepDist s₀ ≤ stepDist s₁`, then `Monotone s₁`. -/
theorem monotone_of_stepDist_le {N : ℕ} {s₀ s₁ : Fin N → ℝ} (hs₀ : Monotone s₀)
    (hstep : ∀ k : Fin N, stepDist s₀ k ≤ stepDist s₁ k) : Monotone s₁ := by
  have hsucc : ∀ (m : ℕ) (hm : m + 1 < N), s₁ ⟨m, Nat.lt_of_succ_lt hm⟩ ≤ s₁ ⟨m + 1, hm⟩ := by
    intro m hm; have hst := hstep ⟨m + 1, hm⟩; rw [stepDist_mk_succ, stepDist_mk_succ] at hst
    linarith [hs₀ (Fin.mk_le_mk.mpr (Nat.le_succ m) : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin N) ≤
      ⟨m + 1, hm⟩)]
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Fin.mk_le_mk.mp hab)
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (ih (Nat.lt_of_succ_lt hb) (Nat.le_add_right a d)).trans (hsucc (a + d) hb)

/-- Monotonicity of `interpVec s₀ s₁ τ` for $\tau \in [0, 1]$ when `Monotone s₀` and
`stepDist s₀ ≤ stepDist s₁`. -/
theorem monotone_interpVec {N : ℕ} {s₀ s₁ : Fin N → ℝ} (hs₀ : Monotone s₀)
    (hstep : ∀ k : Fin N, stepDist s₀ k ≤ stepDist s₁ k) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Monotone (interpVec s₀ s₁ τ) := fun _ _ hij ↦ by
  simp only [interpVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hs₀ hij) (sub_nonneg.mpr hτ.2))
    (mul_le_mul_of_nonneg_left (monotone_of_stepDist_le hs₀ hstep hij) hτ.1)

private lemma isCarTrajectory_rampStep_interpVec {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {s₀ s₁ : Fin N → ℝ} (hs₀ : Monotone s₀)
    (hstep : ∀ k : Fin N, stepDist s₀ k ≤ stepDist s₁ k) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsCarTrajectory (rampStep w hN (interpVec s₀ s₁ τ)) :=
  isCarTrajectory_rampStep w hN fun _ ↦
    monotone_interpVec hs₀ hstep hτ (Fin.mk_le_mk.mpr (Nat.zero_le _))

private lemma stepDist_interpVec_mono {N : ℕ} {s₀ s₁ : Fin N → ℝ}
    (hstep : ∀ k : Fin N, stepDist s₀ k ≤ stepDist s₁ k) {u v : ℝ} (huv : u ≤ v) (k : Fin N) :
    stepDist (interpVec s₀ s₁ u) k ≤ stepDist (interpVec s₀ s₁ v) k := by
  have hdiff : stepDist (interpVec s₀ s₁ v) k - stepDist (interpVec s₀ s₁ u) k =
      (v - u) * (stepDist s₁ k - stepDist s₀ k) := by
    rw [← Pi.sub_apply, ← stepDist_sub, interpVec_sub_interpVec, stepDist_smul, Pi.smul_apply,
      smul_eq_mul, stepDist_sub, Pi.sub_apply]
  linarith [mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr (hstep k))]

private lemma abs_rampStep_sub_rampStep_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (s₀ s₁ : Fin N → ℝ) (t : ℝ) :
    |rampStep w hN s₀ t - rampStep w hN s₁ t| ≤
      2 * w.cum ⟨N - 1, by omega⟩ * ‖s₁ - s₀‖ := by
  have hqN : w.cum ⟨N - 1, by omega⟩ = ∑ j : Fin N, w.rate j := by
    rw [← w.pref_succ_eq_cum ⟨N - 1, by omega⟩]; exact w.pref_of_le (by dsimp; omega)
  rw [rampStep_def, rampStep_def, ← Finset.sum_sub_distrib, hqN]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun j ↦ w.rate j * (2 * ‖s₁ - s₀‖)) fun j _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul]; ring))
  rw [← mul_sub, abs_mul, abs_of_pos (w.rate_pos j)]
  refine mul_le_mul_of_nonneg_left ?_ (w.rate_pos j).le
  have hmax_lip : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := fun a b ↦ by
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · simp [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_left hb]
  refine (hmax_lip _ _).trans ?_
  rw [show (t - s₀ j + s₀ ⟨0, hN⟩) - (t - s₁ j + s₁ ⟨0, hN⟩) =
      (s₁ - s₀) j - (s₁ - s₀) ⟨0, hN⟩ by simp only [Pi.sub_apply]; ring]
  have hj_le : |(s₁ - s₀) j| ≤ ‖s₁ - s₀‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (s₁ - s₀) j
  have h0_le : |(s₁ - s₀) ⟨0, hN⟩| ≤ ‖s₁ - s₀‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (s₁ - s₀) ⟨0, hN⟩
  exact (abs_sub _ _).trans (by linarith)

/-- Homeomorphism $\varphi : [0, 1] \times [0, \infty) \simeq_t [0, 1] \times [0, \infty)$ mapping
$(\tau, t) \mapsto (\tau, y^{(\tau)}(t))$ with inverse $(\tau, x) \mapsto (\tau, t^{(\tau)}(x))$.
-/
noncomputable def rampHomotopyHomeomorph {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {s₀ s₁ : Fin N → ℝ} (hs₀ : Monotone s₀)
    (hstep : ∀ k : Fin N, stepDist s₀ k ≤ stepDist s₁ k) :
    (Icc (0 : ℝ) 1 × Ici (0 : ℝ)) ≃ₜ (Icc (0 : ℝ) 1 × Ici (0 : ℝ)) where
  toFun p := (p.1, ⟨rampStep w hN (interpVec s₀ s₁ p.1.1) p.2.1,
    (isCarTrajectory_rampStep_interpVec w hN hs₀ hstep p.1.2).apply_nonneg p.2.2⟩)
  invFun p := (p.1, ⟨trajInv (rampStep w hN (interpVec s₀ s₁ p.1.1)) p.2.1,
    trajInv_nonneg (isCarTrajectory_rampStep_interpVec w hN hs₀ hstep p.1.2) p.2.1⟩)
  left_inv p := Prod.ext rfl (Subtype.ext <|
    trajInv_apply (isCarTrajectory_rampStep_interpVec w hN hs₀ hstep p.1.2) p.2.2)
  right_inv p := Prod.ext rfl (Subtype.ext <|
    apply_trajInv (isCarTrajectory_rampStep_interpVec w hN hs₀ hstep p.1.2) p.2.2)
  continuous_toFun := by
    refine Continuous.prodMk continuous_fst (Continuous.subtype_mk ?_ _)
    have hcont_coord : ∀ j : Fin N,
        Continuous (fun p : Icc (0 : ℝ) 1 × Ici (0 : ℝ) ↦ interpVec s₀ s₁ p.1.1 j) := fun j ↦ by
      simp only [interpVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    simp only [rampStep_def]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul
      ((((continuous_subtype_val.comp continuous_snd).sub (hcont_coord j)).add
        (hcont_coord ⟨0, hN⟩)).max continuous_const)
  continuous_invFun := by
    refine Continuous.prodMk continuous_fst (Continuous.subtype_mk ?_ _)
    rw [continuous_iff_continuousAt]; intro p₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    let q₀ := w.cum ⟨0, hN⟩
    let qLast := w.cum ⟨N - 1, by omega⟩
    have hq₀ : 0 < q₀ := w.cum_pos _
    let B : Icc (0 : ℝ) 1 × Ici (0 : ℝ) → ℝ := fun p ↦
      q₀⁻¹ * (2 * qLast * ‖interpVec s₀ s₁ p.1.1 - interpVec s₀ s₁ p₀.1.1‖ + |p.2.1 - p₀.2.1|)
    refine squeeze_zero (g := B) (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      have hcar₀ := isCarTrajectory_rampStep_interpVec w hN hs₀ hstep p₀.1.2
      have hcar := isCarTrajectory_rampStep_interpVec w hN hs₀ hstep p.1.2
      let t₀ := trajInv (rampStep w hN (interpVec s₀ s₁ p₀.1.1)) p₀.2.1
      let t₁ := trajInv (rampStep w hN (interpVec s₀ s₁ p.1.1)) p.2.1
      have hslope : q₀ * |t₁ - t₀| ≤
          |rampStep w hN (interpVec s₀ s₁ p₀.1.1) t₁ -
            rampStep w hN (interpVec s₀ s₁ p₀.1.1) t₀| := by
        rcases le_total t₀ t₁ with hle | hle
        · have hge := rampStep_sub_ge w hN (interpVec s₀ s₁ p₀.1.1) (trajInv_nonneg hcar₀ _) hle
          rwa [abs_of_nonneg (sub_nonneg.mpr hle),
            abs_of_nonneg ((mul_nonneg hq₀.le (sub_nonneg.mpr hle)).trans hge)]
        · have hge := rampStep_sub_ge w hN (interpVec s₀ s₁ p₀.1.1) (trajInv_nonneg hcar _) hle
          rwa [abs_sub_comm t₁ t₀, abs_sub_comm (rampStep _ _ _ t₁) (rampStep _ _ _ t₀),
            abs_of_nonneg (sub_nonneg.mpr hle),
            abs_of_nonneg ((mul_nonneg hq₀.le (sub_nonneg.mpr hle)).trans hge)]
      have h1 : |rampStep w hN (interpVec s₀ s₁ p₀.1.1) t₁ -
          rampStep w hN (interpVec s₀ s₁ p₀.1.1) t₀| ≤
          |rampStep w hN (interpVec s₀ s₁ p₀.1.1) t₁ -
            rampStep w hN (interpVec s₀ s₁ p.1.1) t₁| + |p.2.1 - p₀.2.1| := by
        rw [apply_trajInv hcar₀ p₀.2.2, ← apply_trajInv hcar p.2.2]
        exact abs_sub_le _ (rampStep w hN (interpVec s₀ s₁ p.1.1) t₁) _
      have h2 := abs_rampStep_sub_rampStep_le w hN (interpVec s₀ s₁ p₀.1.1)
        (interpVec s₀ s₁ p.1.1) t₁
      exact (le_inv_mul_iff₀ hq₀).mpr (hslope.trans (by dsimp [qLast]; linarith))
    · have hcont_s : Continuous (fun p : Icc (0 : ℝ) 1 × Ici (0 : ℝ) ↦
          interpVec s₀ s₁ p.1.1) := by
        change Continuous fun p : Icc (0 : ℝ) 1 × Ici (0 : ℝ) ↦ (1 - p.1.1) • s₀ + p.1.1 • s₁
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          continuous_const).add ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
      have hcont_B : Continuous B := continuous_const.mul
        ((continuous_const.mul (hcont_s.sub continuous_const).norm).add
          ((continuous_subtype_val.comp continuous_snd).sub continuous_const).abs)
      have hB0 : B p₀ = 0 := by simp [B]
      have ht := (hcont_B.continuousAt (x := p₀)).tendsto
      rwa [hB0] at ht

private noncomputable def edgeWallFunc {N : ℕ} (w : ParamSpace N) (s₀ s₁ : Fin N → ℝ)
    (e : DirectedEdge N) (τ : ℝ) : ℝ :=
  w.loc e.src -
    ∑ k : Fin N with k < e.dst, w.rate k * (interpVec s₀ s₁ τ e.dst - interpVec s₀ s₁ τ k)

private lemma edgeWallFunc_affine {N : ℕ} (w : ParamSpace N) (s₀ s₁ : Fin N → ℝ)
    (e : DirectedEdge N) (τ : ℝ) :
    edgeWallFunc w s₀ s₁ e τ =
      edgeWallFunc w s₀ s₁ e 0 - τ * (edgeWallFunc w s₀ s₁ e 0 - edgeWallFunc w s₀ s₁ e 1) := by
  have hdiff : edgeWallFunc w s₀ s₁ e 0 - edgeWallFunc w s₀ s₁ e 1 =
      ∑ k : Fin N with k < e.dst, w.rate k * ((s₁ e.dst - s₁ k) - (s₀ e.dst - s₀ k)) := by
    simp only [edgeWallFunc, interpVec_zero, interpVec_one]
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiff, edgeWallFunc, edgeWallFunc, interpVec_zero, Finset.mul_sum]
  have hsum_eq : (∑ k : Fin N with k < e.dst,
        w.rate k * (interpVec s₀ s₁ τ e.dst - interpVec s₀ s₁ τ k)) =
      (∑ k : Fin N with k < e.dst, w.rate k * (s₀ e.dst - s₀ k)) +
        ∑ k : Fin N with k < e.dst,
          τ * (w.rate k * ((s₁ e.dst - s₁ k) - (s₀ e.dst - s₀ k))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [interpVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum_eq]; ring

private noncomputable def wallRootSet {N : ℕ} (w : ParamSpace N) (s₀ s₁ : Fin N → ℝ) :
    Finset ℝ := by
  classical
  exact (Finset.univ.image fun e : DirectedEdge N ↦
    edgeWallFunc w s₀ s₁ e 0 / (edgeWallFunc w s₀ s₁ e 0 - edgeWallFunc w s₀ s₁ e 1)).filter
      fun r : ℝ ↦ 0 < r ∧ r < 1

private lemma rampStepGraph_eq_on_disjoint_wallRootSet {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {s₀ s₁ : Fin N → ℝ} (hs₀ : Monotone s₀)
    (hstep : ∀ k : Fin N, stepDist s₀ k ≤ stepDist s₁ k) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (hdisj : ∀ r ∈ Ioo u v, r ∉ wallRootSet w s₀ s₁) {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ Ioo u v)
    (hτ₂ : τ₂ ∈ Ioo u v) :
    rampStepGraph w hN (interpVec s₀ s₁ τ₁)
        (monotone_interpVec hs₀ hstep ⟨hu.trans hτ₁.1.le, hτ₁.2.le.trans hv⟩) =
      rampStepGraph w hN (interpVec s₀ s₁ τ₂)
        (monotone_interpVec hs₀ hstep ⟨hu.trans hτ₂.1.le, hτ₂.2.le.trans hv⟩) := by
  have hm₁ := monotone_interpVec hs₀ hstep ⟨hu.trans hτ₁.1.le, hτ₁.2.le.trans hv⟩
  have hm₂ := monotone_interpVec hs₀ hstep ⟨hu.trans hτ₂.1.le, hτ₂.2.le.trans hv⟩
  apply DCGraph.ext; ext e
  rw [mem_edges_rampStepGraph, mem_edges_rampStepGraph,
    lt_trajInv_rampStep_sub_zero_iff w hN hm₁, lt_trajInv_rampStep_sub_zero_iff w hN hm₂,
    ← sub_pos (b := ∑ k with k < e.dst, _), ← sub_pos (b := ∑ k with k < e.dst, _)]
  change 0 < edgeWallFunc w s₀ s₁ e τ₁ ↔ 0 < edgeWallFunc w s₀ s₁ e τ₂
  suffices haux : ∀ {a b : ℝ}, a ∈ Ioo u v → b ∈ Ioo u v →
      0 < edgeWallFunc w s₀ s₁ e a → 0 < edgeWallFunc w s₀ s₁ e b from
    ⟨haux hτ₁ hτ₂, haux hτ₂ hτ₁⟩
  intro a b ha hb hpos_a; by_contra! hle_b
  let A := edgeWallFunc w s₀ s₁ e 0
  let B := edgeWallFunc w s₀ s₁ e 0 - edgeWallFunc w s₀ s₁ e 1
  have ha_aff : 0 < A - a * B := by
    have := edgeWallFunc_affine w s₀ s₁ e a; dsimp [A, B] at *; linarith
  have hb_aff : A - b * B ≤ 0 := by
    have := edgeWallFunc_affine w s₀ s₁ e b; dsimp [A, B] at *; linarith
  have hB_ne : B ≠ 0 := fun hB0 ↦ by rw [hB0, mul_zero, sub_zero] at ha_aff hb_aff; linarith
  let r := A / B
  have hr_in : r ∈ Ioo u v := by
    rcases lt_or_gt_of_ne hB_ne with hBlt | hBgt
    · exact ⟨hb.1.trans_le (by dsimp [r]; rw [le_div_iff_of_neg hBlt]; linarith),
        (by dsimp [r]; rw [div_lt_iff_of_neg hBlt]; linarith : r < a).trans ha.2⟩
    · exact ⟨ha.1.trans (by dsimp [r]; rw [lt_div_iff₀ hBgt]; linarith),
        (by dsimp [r]; rw [div_le_iff₀ hBgt]; linarith : r ≤ b).trans_lt hb.2⟩
  apply hdisj r hr_in; classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩,
    hu.trans_lt hr_in.1, hr_in.2.trans_le hv⟩

/-- Finite wall-crossing partition of $[0, 1]$ along $s^{(\tau)} = (1 - \tau) s_0 + \tau s_1$:
there exist $0 = \tau_0 < \tau_1 < \dots < \tau_{r+1} = 1$ and graphs
$G_0, \dots, G_r \in \mathrm{DC}_N$ such that $G^{(\tau)} = G_h$ on each $(\tau_h, \tau_{h+1})$ and
$T(G^{(\tau_h)})(s^{(\tau_h)}) = T(G_h)(s^{(\tau_h)})$,
$T(G^{(\tau_{h+1})})(s^{(\tau_{h+1})}) = T(G_h)(s^{(\tau_{h+1})})$. -/
theorem exists_wallCrossing_partition {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {s₀ s₁ : Fin N → ℝ} (hs₀ : Monotone s₀)
    (hstep : ∀ k : Fin N, stepDist s₀ k ≤ stepDist s₁ k) :
    ∃ (r : ℕ) (τ : Fin (r + 2) → ℝ) (G : Fin (r + 1) → DCGraph N),
      τ 0 = 0 ∧ τ (Fin.last (r + 1)) = 1 ∧ StrictMono τ ∧
        (∀ h : Fin (r + 1), ∀ u ∈ Ioo (τ h.castSucc) (τ h.succ),
          ∃ hu_Icc : u ∈ Icc (0 : ℝ) 1,
            rampStepGraph w hN (interpVec s₀ s₁ u)
              (monotone_interpVec hs₀ hstep hu_Icc) = G h) ∧
        ∀ h : Fin (r + 1),
          (∃ h0 : τ h.castSucc ∈ Icc (0 : ℝ) 1,
            stepMap w hN (rampStepGraph w hN (interpVec s₀ s₁ (τ h.castSucc))
              (monotone_interpVec hs₀ hstep h0)) (interpVec s₀ s₁ (τ h.castSucc)) =
              stepMap w hN (G h) (interpVec s₀ s₁ (τ h.castSucc))) ∧
          (∃ h1 : τ h.succ ∈ Icc (0 : ℝ) 1,
            stepMap w hN (rampStepGraph w hN (interpVec s₀ s₁ (τ h.succ))
              (monotone_interpVec hs₀ hstep h1)) (interpVec s₀ s₁ (τ h.succ)) =
              stepMap w hN (G h) (interpVec s₀ s₁ (τ h.succ))) := by
  classical
  let W := wallRootSet w s₀ s₁
  let P : Finset ℝ := insert 0 (insert 1 W)
  have h0P : (0 : ℝ) ∈ P := Finset.mem_insert_self 0 _
  have h1P : (1 : ℝ) ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 W)
  have hcard_ge : 2 ≤ P.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ P := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact h0P
      · rw [Finset.mem_singleton.mp hx1]; exact h1P
    exact (by norm_num : ({0, 1} : Finset ℝ).card = 2) ▸ Finset.card_le_card hsub
  let r : ℕ := P.card - 2
  have hP_card : P.card = r + 2 := by omega
  let τ : Fin (r + 2) → ℝ := P.orderEmbOfFin hP_card
  have hτ_strict : StrictMono τ := (P.orderEmbOfFin hP_card).strictMono
  have hP_bounds : ∀ x ∈ P, 0 ≤ x ∧ x ≤ 1 := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact ⟨le_rfl, zero_le_one⟩
    · rcases Finset.mem_insert.mp hx1 with rfl | hxW
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨(Finset.mem_filter.mp hxW).2.1.le, (Finset.mem_filter.mp hxW).2.2.le⟩
  have hτ0 : τ 0 = 0 := (Finset.orderEmbOfFin_zero hP_card (by omega)).trans <|
    le_antisymm (P.min'_le 0 h0P) (hP_bounds _ (P.min'_mem ⟨0, h0P⟩)).1
  have hτ1 : τ (Fin.last (r + 1)) = 1 := (Finset.orderEmbOfFin_last hP_card (by omega)).trans <|
    le_antisymm (hP_bounds _ (P.max'_mem ⟨0, h0P⟩)).2 (P.le_max' 1 h1P)
  have hτ_Icc : ∀ k : Fin (r + 2), τ k ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨hτ0 ▸ hτ_strict.monotone (Fin.zero_le k), hτ1 ▸ hτ_strict.monotone (Fin.le_last k)⟩
  have hdisj_h : ∀ (h : Fin (r + 1)) (u : ℝ), u ∈ Ioo (τ h.castSucc) (τ h.succ) → u ∉ W := by
    intro h u hu huW
    have hu_mem : u ∈ Set.range (P.orderEmbOfFin hP_card) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huW)
    obtain ⟨k, hk⟩ := hu_mem
    have hk1 : h.castSucc < k := hτ_strict.lt_iff_lt.mp (by change τ _ < τ k; linarith [hu.1, hk])
    have hk2 : k < h.succ := hτ_strict.lt_iff_lt.mp (by change τ k < τ _; linarith [hu.2, hk])
    rw [Fin.lt_def] at hk1 hk2; dsimp at hk1 hk2; omega
  let mid : Fin (r + 1) → ℝ := fun h ↦ (τ h.castSucc + τ h.succ) / 2
  have hmid_Ioo : ∀ h : Fin (r + 1), mid h ∈ Ioo (τ h.castSucc) (τ h.succ) := fun h ↦ by
    have hlt := hτ_strict (Fin.lt_def.mpr (Nat.lt_succ_self h.val) : h.castSucc < h.succ)
    exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hmid_Icc : ∀ h : Fin (r + 1), mid h ∈ Icc (0 : ℝ) 1 := fun h ↦
    ⟨(hτ_Icc h.castSucc).1.trans (hmid_Ioo h).1.le, (hmid_Ioo h).2.le.trans (hτ_Icc h.succ).2⟩
  let G : Fin (r + 1) → DCGraph N := fun h ↦
    rampStepGraph w hN (interpVec s₀ s₁ (mid h)) (monotone_interpVec hs₀ hstep (hmid_Icc h))
  refine ⟨r, τ, G, hτ0, hτ1, hτ_strict, fun h u hu ↦
    ⟨⟨(hτ_Icc h.castSucc).1.trans hu.1.le, hu.2.le.trans (hτ_Icc h.succ).2⟩,
      rampStepGraph_eq_on_disjoint_wallRootSet w hN hs₀ hstep
        (hτ_Icc h.castSucc).1 (hτ_Icc h.succ).2 (hdisj_h h) hu (hmid_Ioo h)⟩, fun h ↦ ?_⟩
  let F₁ : ℝ → Fin N → ℝ := fun u i ↦ Finset.univ.inf' ⟨⊥, Finset.mem_univ _⟩
    (fun H : DCGraph N ↦ stepMap w hN H (interpVec s₀ s₁ u) i)
  let F₂ : ℝ → Fin N → ℝ := fun u ↦ stepMap w hN (G h) (interpVec s₀ s₁ u)
  have hcont_interp : Continuous (interpVec s₀ s₁) := by
    rw [funext (interpVec_def s₀ s₁)]
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hcont₁ : Continuous F₁ :=
    continuous_pi fun i ↦ continuous_finset_inf' Finset.univ ⟨⊥, Finset.mem_univ _⟩
      fun H _ ↦ (continuous_apply i).comp ((continuous_stepMap w hN H).comp hcont_interp)
  have hcont₂ : Continuous F₂ := (continuous_stepMap w hN (G h)).comp hcont_interp
  have heq_open : EqOn F₁ F₂ (Ioo (τ h.castSucc) (τ h.succ)) := fun u hu ↦ by
    have hu_Icc : u ∈ Icc (0 : ℝ) 1 :=
      ⟨(hτ_Icc h.castSucc).1.trans hu.1.le, hu.2.le.trans (hτ_Icc h.succ).2⟩
    ext i; dsimp only [F₁, F₂]
    rw [← stepMap_rampStepGraph_eq_inf' w hN (monotone_interpVec hs₀ hstep hu_Icc) i,
      rampStepGraph_eq_on_disjoint_wallRootSet w hN hs₀ hstep
        (hτ_Icc h.castSucc).1 (hτ_Icc h.succ).2 (hdisj_h h) hu (hmid_Ioo h)]
  have hlt_h : τ h.castSucc < τ h.succ := hτ_strict (Fin.lt_def.mpr (Nat.lt_succ_self h.val))
  have heq_closed : EqOn F₁ F₂ (Icc (τ h.castSucc) (τ h.succ)) := by
    rw [← closure_Ioo hlt_h.ne]; exact heq_open.closure hcont₁ hcont₂
  exact ⟨⟨hτ_Icc h.castSucc, funext fun i ↦
      (stepMap_rampStepGraph_eq_inf' w hN
        (monotone_interpVec hs₀ hstep (hτ_Icc h.castSucc)) i).trans
        (congrFun (heq_closed ⟨le_rfl, hlt_h.le⟩) i)⟩,
    ⟨hτ_Icc h.succ, funext fun i ↦
      (stepMap_rampStepGraph_eq_inf' w hN
        (monotone_interpVec hs₀ hstep (hτ_Icc h.succ)) i).trans
        (congrFun (heq_closed ⟨hlt_h.le, le_rfl⟩) i)⟩⟩

/-- Dynamic sup-norm contraction
$\|T(G^{(1)})(s_1) - T(G^{(0)})(s_0)\|_\infty \le (1 - q_1 / q_N) \|s_1 - s_0\|_\infty$ across
wall crossings whenever `Monotone s₀` and `stepDist s₀ ≤ stepDist s₁`. -/
theorem norm_stepMap_rampStepGraph_sub_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {s₀ s₁ : Fin N → ℝ} (hs₀ : Monotone s₀)
    (hstep : ∀ k : Fin N, stepDist s₀ k ≤ stepDist s₁ k) :
    ‖stepMap w hN (rampStepGraph w hN s₁ (monotone_of_stepDist_le hs₀ hstep)) s₁ -
        stepMap w hN (rampStepGraph w hN s₀ hs₀) s₀‖ ≤
      (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩) * ‖s₁ - s₀‖ := by
  obtain ⟨r, τ, G, hτ0, hτ1, hτ_strict, _, hend⟩ := exists_wallCrossing_partition w hN hs₀ hstep
  have hτ_Icc : ∀ k : Fin (r + 2), τ k ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨hτ0 ▸ hτ_strict.monotone (Fin.zero_le k), hτ1 ▸ hτ_strict.monotone (Fin.le_last k)⟩
  let V : Fin (r + 2) → Fin N → ℝ := fun k ↦ stepMap w hN (rampStepGraph w hN
    (interpVec s₀ s₁ (τ k)) (monotone_interpVec hs₀ hstep (hτ_Icc k))) (interpVec s₀ s₁ (τ k))
  let c : ℝ := 1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩
  have hseg : ∀ h : Fin (r + 1),
      ‖V h.succ - V h.castSucc‖ ≤ c * (τ h.succ - τ h.castSucc) * ‖s₁ - s₀‖ := fun h ↦ by
    obtain ⟨⟨_, heq₀⟩, ⟨_, heq₁⟩⟩ := hend h
    have hlt_h : τ h.castSucc ≤ τ h.succ :=
      (hτ_strict (Fin.lt_def.mpr (Nat.lt_succ_self h.val))).le
    change ‖stepMap w hN _ _ - stepMap w hN _ _‖ ≤ _; rw [heq₁, heq₀]
    refine (norm_stepMap_sub_le w hN (stepDist_interpVec_mono hstep hlt_h) (G h)).trans_eq ?_
    rw [interpVec_sub_interpVec, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlt_h)]
    dsimp [c]; ring
  have htel : ∀ (m : ℕ) (hm : m < r + 2),
      ‖V ⟨m, hm⟩ - V 0‖ ≤ c * (τ ⟨m, hm⟩ - τ 0) * ‖s₁ - s₀‖ := by
    intro m; induction m with
    | zero => intro hm; rw [show (⟨0, hm⟩ : Fin (r + 2)) = 0 from rfl]; simp
    | succ m ihm =>
      intro hm
      let h_idx : Fin (r + 1) := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      have hcs : h_idx.castSucc = ⟨m, Nat.lt_of_succ_lt hm⟩ := rfl
      have hsu : h_idx.succ = ⟨m + 1, hm⟩ := rfl
      calc ‖V ⟨m + 1, hm⟩ - V 0‖
          = ‖(V h_idx.succ - V h_idx.castSucc) + (V h_idx.castSucc - V 0)‖ := by
            rw [hsu, hcs, sub_add_sub_cancel]
        _ ≤ ‖V h_idx.succ - V h_idx.castSucc‖ + ‖V h_idx.castSucc - V 0‖ := norm_add_le _ _
        _ ≤ c * (τ h_idx.succ - τ h_idx.castSucc) * ‖s₁ - s₀‖ +
              c * (τ ⟨m, Nat.lt_of_succ_lt hm⟩ - τ 0) * ‖s₁ - s₀‖ :=
            add_le_add (hseg h_idx) (hcs ▸ ihm (Nat.lt_of_succ_lt hm))
        _ = c * (τ ⟨m + 1, hm⟩ - τ 0) * ‖s₁ - s₀‖ := by rw [hsu, hcs]; ring
  have hlast := htel (r + 1) (Nat.lt_succ_self (r + 1))
  rw [show (⟨r + 1, Nat.lt_succ_self (r + 1)⟩ : Fin (r + 2)) = Fin.last (r + 1) from rfl,
    hτ1, hτ0, sub_zero, mul_one] at hlast
  have hV0 : V 0 = stepMap w hN (rampStepGraph w hN s₀ hs₀) s₀ := by
    dsimp [V]; congr 1 <;> simp [hτ0]
  have hV1 : V (Fin.last (r + 1)) =
      stepMap w hN (rampStepGraph w hN s₁ (monotone_of_stepDist_le hs₀ hstep)) s₁ := by
    dsimp [V]; congr 1 <;> simp [hτ1]
  rwa [hV1, hV0] at hlast

/-- Unconditional sup-norm contraction of `s ↦ fun i ↦ trajInv (rampStep w hN s) (w.loc i)`
whenever `Monotone s₀` and `stepDist s₀ ≤ stepDist s₁`. -/
theorem norm_trajInv_rampStep_loc_sub_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {s₀ s₁ : Fin N → ℝ} (hs₀ : Monotone s₀)
    (hstep : ∀ k : Fin N, stepDist s₀ k ≤ stepDist s₁ k) :
    ‖(fun i ↦ trajInv (rampStep w hN s₁) (w.loc i)) -
        (fun i ↦ trajInv (rampStep w hN s₀) (w.loc i))‖ ≤
      (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩) * ‖s₁ - s₀‖ := by
  have hs₁ := monotone_of_stepDist_le hs₀ hstep
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (w.contractionFactor_nonneg hN) (norm_nonneg _))).mpr fun i ↦ ?_
  obtain ⟨⟨m₀, hm₀⟩, hle₀⟩ := trajInv_rampStep_loc_eq_min_prefixStepVal w hN hs₀ i
  obtain ⟨⟨m₁, hm₁⟩, hle₁⟩ := trajInv_rampStep_loc_eq_min_prefixStepVal w hN hs₁ i
  have hlo : 0 ≤ trajInv (rampStep w hN s₁) (w.loc i) - trajInv (rampStep w hN s₀) (w.loc i) := by
    linarith [hle₀ m₁, (prefixStepVal_bounds_of_stepDist_le w hN hstep m₁ i).1]
  have hhi : trajInv (rampStep w hN s₁) (w.loc i) - trajInv (rampStep w hN s₀) (w.loc i) ≤
      (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩) * ‖s₁ - s₀‖ := by
    linarith [hle₁ m₀, (prefixStepVal_bounds_of_stepDist_le w hN hstep m₀ i).2]
  change ‖trajInv (rampStep w hN s₁) (w.loc i) - trajInv (rampStep w hN s₀) (w.loc i)‖ ≤ _
  rwa [Real.norm_eq_abs, abs_of_nonneg hlo]

/-! ### 4. Exponential convergence, unique stationary trajectory, and scaling API -/

/-- Explicit positive prefactor $\kappa(w) > 0$ governing uniform exponential convergence of the
bounding sequences `upperTrajSeq w hN k` and `lowerTrajSeq w hN k` at rate $(1 - q_1 / q_N)^k$. -/
noncomputable def contractionConst {N : ℕ} (w : ParamSpace N) (hN : 0 < N) : ℝ :=
  let qFirst := w.cum ⟨0, hN⟩
  let qLast := w.cum ⟨N - 1, by omega⟩
  let s0Diff := ‖(fun j ↦ trajInv (lowerTrajSeq w hN 0) (w.loc j)) -
    (fun j ↦ trajInv (upperTrajSeq w hN 0) (w.loc j))‖
  let initBound := qLast * trajInv (lowerTrajSeq w hN 0) (w.loc ⟨N - 1, by omega⟩)
  max 1 (max initBound (if N = 1 then 0 else 2 * qLast ^ 2 / (qLast - qFirst) * s0Diff))

/-- Definitional formula for `contractionConst`. -/
theorem contractionConst_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    contractionConst w hN = max 1 (max (w.cum ⟨N - 1, by omega⟩ *
      trajInv (lowerTrajSeq w hN 0) (w.loc ⟨N - 1, by omega⟩))
      (if N = 1 then 0 else 2 * w.cum ⟨N - 1, by omega⟩ ^ 2 /
        (w.cum ⟨N - 1, by omega⟩ - w.cum ⟨0, hN⟩) *
        ‖(fun j ↦ trajInv (lowerTrajSeq w hN 0) (w.loc j)) -
          (fun j ↦ trajInv (upperTrajSeq w hN 0) (w.loc j))‖)) := by rfl

/-- Strict positivity $0 < \kappa(w)$ of `contractionConst w hN`. -/
theorem contractionConst_pos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    0 < contractionConst w hN := zero_lt_one.trans_le (le_max_left 1 _)

private lemma norm_trajInv_lower_sub_upper_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    ∀ k : ℕ, ‖(fun j ↦ trajInv (lowerTrajSeq w hN k) (w.loc j)) -
        (fun j ↦ trajInv (upperTrajSeq w hN k) (w.loc j))‖ ≤
      (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩) ^ k *
        ‖(fun j ↦ trajInv (lowerTrajSeq w hN 0) (w.loc j)) -
          (fun j ↦ trajInv (upperTrajSeq w hN 0) (w.loc j))‖
  | 0 => by simp
  | k + 1 => by
    have hy_lo := isRecurrenceR_lowerTrajSeq w hN
    have hy_hi := isRecurrenceR_upperTrajSeq w hN
    let s₀ : Fin N → ℝ := fun j ↦ trajInv (upperTrajSeq w hN k) (w.loc j)
    let s₁ : Fin N → ℝ := fun j ↦ trajInv (lowerTrajSeq w hN k) (w.loc j)
    have hs₀ : Monotone s₀ :=
      (monotone_trajInv (hy_hi.isCarTrajectory k)).comp w.loc_strictMono.monotone
    have hstep : ∀ i : Fin N, stepDist s₀ i ≤ stepDist s₁ i := fun ⟨m, hm⟩ ↦ by
      rcases m with _ | m
      · rw [stepDist_mk_zero, stepDist_mk_zero]
        have hcar_lo := hy_lo.isCarTrajectory k
        have ha0 := (w.loc_pos ⟨0, hm⟩).le
        refine (trajInv_le_iff (hy_hi.isCarTrajectory k) ha0
          (trajInv_nonneg hcar_lo (w.loc ⟨0, hm⟩))).mpr ?_
        have hle := le_upperTrajSeq_of_isRecurrenceR w hN hy_lo k
          (trajInv_nonneg hcar_lo (w.loc ⟨0, hm⟩))
        rwa [apply_trajInv hcar_lo ha0] at hle
      · rw [stepDist_mk_succ, stepDist_mk_succ]
        exact hy_lo.trajInv_sub_le_of_rightDeriv_trajInv_le hy_hi
          (fun x _ ↦ by
            rw [rightDeriv_upperTrajSeq_zero_trajInv w hN x]
            exact hy_lo.rightDeriv_le_cum_last 0 (trajInv_nonneg (hy_lo.isCarTrajectory 0) x))
          k (w.loc_pos _).le (w.loc_strictMono (Fin.lt_def.mpr (Nat.lt_succ_self m))).le
    have heq_lo : (fun j ↦ trajInv (lowerTrajSeq w hN (k + 1)) (w.loc j)) =
        stepMap w hN (rampStepGraph w hN s₁ (monotone_of_stepDist_le hs₀ hstep)) s₁ := by
      ext i; rw [hy_lo.trajInv_loc_eq_stepMap
        (fun x hx ↦ by rw [rightDeriv_lowerTrajSeq_zero_trajInv w hN hx, ← lowerSpeedAtPos_def])
        k i, recurrenceGraph_def]
    have heq_hi : (fun j ↦ trajInv (upperTrajSeq w hN (k + 1)) (w.loc j)) =
        stepMap w hN (rampStepGraph w hN s₀ hs₀) s₀ := by
      ext i; rw [hy_hi.trajInv_loc_eq_stepMap
        (fun x hx ↦ by
          rw [rightDeriv_upperTrajSeq_zero_trajInv w hN x, lowerSpeedAtPos_def,
            ← rightDeriv_lowerTrajSeq_zero_trajInv w hN hx]
          exact hy_lo.rightDeriv_le_cum_last 0 (trajInv_nonneg (hy_lo.isCarTrajectory 0) x))
        k i, recurrenceGraph_def]
    rw [heq_lo, heq_hi]
    exact (norm_stepMap_rampStepGraph_sub_le w hN hs₀ hstep).trans <|
      (mul_le_mul_of_nonneg_left (norm_trajInv_lower_sub_upper_le w hN k)
        (w.contractionFactor_nonneg hN)).trans_eq (by rw [pow_succ', mul_assoc])

/-- Uniform exponential sup-norm bound
$0 \le y_k^+(t) - y_k^-(t) \le \kappa(w) (1 - q_1 / q_N)^k$ for all $k \in \mathbb{N}$ and all
$t \ge 0$. -/
theorem upperTrajSeq_sub_lowerTrajSeq_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (k : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    upperTrajSeq w hN k t - lowerTrajSeq w hN k t ≤
      contractionConst w hN * (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩) ^ k := by
  let qFirst := w.cum ⟨0, hN⟩
  let qLast := w.cum ⟨N - 1, by omega⟩
  have hqLast_pos : 0 < qLast := w.cum_pos _
  rcases k with _ | m
  · rw [pow_zero, mul_one, upperTrajSeq_zero]
    have hup : upperTraj0 w hN t = qLast * t := by
      rw [upperTraj0_def, show upperSpeed0 w hN = fun _ ↦ qLast from funext (upperSpeed0_def w hN),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    let T := trajInv (lowerTrajSeq w hN 0) (w.loc ⟨N - 1, by omega⟩)
    have hy_lo := isRecurrenceR_lowerTrajSeq w hN
    have hcar0 := hy_lo.isCarTrajectory 0
    have hT_nn : 0 ≤ T := trajInv_nonneg hcar0 _
    have hinit_le : qLast * T ≤ contractionConst w hN :=
      (le_max_left _ _).trans (le_max_right 1 _)
    rcases le_or_gt t T with htT | hTt
    · linarith [hcar0.apply_nonneg ht, mul_le_mul_of_nonneg_left htT hqLast_pos.le, hup]
    · let a := lowerTrajSeq w hN 0 T
      let b := lowerTrajSeq w hN 0 t
      have ha_eq : a = w.loc ⟨N - 1, by omega⟩ := apply_trajInv hcar0 (w.loc_pos _).le
      have ha_nn : 0 ≤ a := hcar0.apply_nonneg hT_nn
      have hab : a ≤ b := hcar0.monotoneOn hT_nn ht hTt.le
      have hint := hy_lo.trajInv_sub_eq_integral 0 ha_nn hab
      rw [trajInv_apply hcar0 ht, trajInv_apply hcar0 hT_nn] at hint
      have hconst_on : EqOn (fun s ↦ (rightDeriv (lowerTrajSeq w hN 0)
          (trajInv (lowerTrajSeq w hN 0) s))⁻¹) (fun _ ↦ qLast⁻¹) (uIcc a b) := fun s hs ↦ by
        rw [uIcc_of_le hab] at hs
        have hs_ge : w.loc ⟨N - 1, by omega⟩ ≤ s := ha_eq ▸ hs.1
        dsimp only; congr 1
        rw [rightDeriv_lowerTrajSeq_zero_trajInv w hN (ha_nn.trans hs.1)]
        have hqN : qLast = ∑ j : Fin N, w.rate j := by
          dsimp only [qLast]; rw [← w.pref_succ_eq_cum ⟨N - 1, by omega⟩]
          exact w.pref_of_le (by dsimp; omega)
        rw [hqN]
        have hsplit : (Finset.univ : Finset (Fin N)) =
            insert ⟨0, hN⟩ (Finset.univ.filter fun i : Fin N ↦ 0 < i.val ∧ w.loc i ≤ s) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
            true_iff]
          by_cases hi0 : i = ⟨0, hN⟩
          · exact Or.inl hi0
          · exact Or.inr ⟨Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h),
              (w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))).trans hs_ge⟩
        conv_rhs => rw [hsplit, Finset.sum_insert (by simp)]
      rw [intervalIntegral.integral_congr hconst_on, intervalIntegral.integral_const,
        smul_eq_mul] at hint
      have hba : b - a = qLast * (t - T) := by
        calc b - a = qLast * (qLast⁻¹ * (b - a)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hqLast_pos.ne', one_mul]
          _ = qLast * (t - T) := by rw [mul_comm qLast⁻¹, ← hint]
      dsimp [a, b] at hba ha_nn; linarith [hup]
  · rw [upperTrajSeq_succ, lowerTrajSeq_succ]
    by_cases hN1 : N = 1
    · have heq_ramp : rampStep w hN (fun j ↦ trajInv (upperTrajSeq w hN m) (w.loc j)) t =
          rampStep w hN (fun j ↦ trajInv (lowerTrajSeq w hN m) (w.loc j)) t := by
        rw [rampStep_def, rampStep_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show j = ⟨0, hN⟩ from Fin.ext (by omega), sub_add_cancel, sub_add_cancel]
      rw [heq_ramp, sub_self]
      exact mul_nonneg (contractionConst_pos w hN).le (pow_nonneg (w.contractionFactor_nonneg hN) _)
    · let s₀ : Fin N → ℝ := fun j ↦ trajInv (upperTrajSeq w hN m) (w.loc j)
      let s₁ : Fin N → ℝ := fun j ↦ trajInv (lowerTrajSeq w hN m) (w.loc j)
      let s0Diff := ‖(fun j ↦ trajInv (lowerTrajSeq w hN 0) (w.loc j)) -
        (fun j ↦ trajInv (upperTrajSeq w hN 0) (w.loc j))‖
      let r := 1 - qFirst / qLast
      have hr_nn : 0 ≤ r := w.contractionFactor_nonneg hN
      have hq_sub_pos : 0 < qLast - qFirst :=
        sub_pos.mpr (w.cum_strictMono (Fin.lt_def.mpr (by dsimp; omega)))
      have hr_eq : (2 * qLast ^ 2 / (qLast - qFirst) * s0Diff) * r = 2 * qLast * s0Diff := by
        dsimp [r]
        have : qLast ≠ 0 := hqLast_pos.ne'
        have : qLast - qFirst ≠ 0 := hq_sub_pos.ne'
        field_simp
      have hconst_ge : 2 * qLast ^ 2 / (qLast - qFirst) * s0Diff ≤ contractionConst w hN := by
        rw [contractionConst_def, ite_eq_right hN1]
        exact (le_max_right _ _).trans (le_max_right 1 _)
      calc rampStep w hN s₀ t - rampStep w hN s₁ t
          ≤ 2 * qLast * ‖s₁ - s₀‖ :=
            (le_abs_self _).trans (abs_rampStep_sub_rampStep_le w hN s₀ s₁ t)
        _ ≤ 2 * qLast * (r ^ m * s0Diff) :=
            mul_le_mul_of_nonneg_left (norm_trajInv_lower_sub_upper_le w hN m) (by positivity)
        _ = (2 * qLast ^ 2 / (qLast - qFirst) * s0Diff) * r * r ^ m := by rw [hr_eq]; ring
        _ ≤ contractionConst w hN * r * r ^ m :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_ge hr_nn)
              (pow_nonneg hr_nn m)
        _ = contractionConst w hN * r ^ (m + 1) := by rw [pow_succ', mul_assoc]

/-- Any two stationary trajectories for `(w, hN)` agree on $[0, \infty)$. -/
theorem eq_of_isStationaryTrajectory {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsStationaryTrajectory w hN y₁) (hy₂ : IsStationaryTrajectory w hN y₂) {t : ℝ}
    (ht : 0 ≤ t) : y₁ t = y₂ t := by
  let r := 1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩
  have hbound : ∀ k : ℕ, |y₁ t - y₂ t| ≤ contractionConst w hN * r ^ k := fun k ↦ by
    have h1_lo := lowerTrajSeq_le_of_isStationaryTrajectory hy₁ k ht
    have h1_hi := le_upperTrajSeq_of_isStationaryTrajectory hy₁ k ht
    have h2_lo := lowerTrajSeq_le_of_isStationaryTrajectory hy₂ k ht
    have h2_hi := le_upperTrajSeq_of_isStationaryTrajectory hy₂ k ht
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans
      (upperTrajSeq_sub_lowerTrajSeq_le w hN k ht)
  have htend : Tendsto (fun k : ℕ ↦ contractionConst w hN * r ^ k) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (w.contractionFactor_nonneg hN)
      (w.contractionFactor_lt_one hN)).const_mul (contractionConst w hN)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hbound)))

/-- Canonical stationary trajectory $\widetilde{y}_\infty : \mathbb{R} \to \mathbb{R}$ for
parameters $w \in P^{2N}$ ($0 < N$), equal to `lowerLimitTraj w hN` on $[0, \infty)$ and $0$ on
$(-\infty, 0)$. -/
noncomputable def stationaryTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) : ℝ → ℝ :=
  fun t ↦ if 0 ≤ t then lowerLimitTraj w hN t else 0

/-- Definitional formula for `stationaryTraj`. -/
theorem stationaryTraj_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) :
    stationaryTraj w hN t = if 0 ≤ t then lowerLimitTraj w hN t else 0 := by rfl

/-- Canonical stationary arrival-time inverse
$\widetilde{t}_\infty = \mathrm{trajInv}(\widetilde{y}_\infty)$ for $w \in P^{2N}$ ($0 < N$). -/
noncomputable def stationaryInv {N : ℕ} (w : ParamSpace N) (hN : 0 < N) : ℝ → ℝ :=
  trajInv (stationaryTraj w hN)

/-- Definitional formula for `stationaryInv`. -/
theorem stationaryInv_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    stationaryInv w hN = trajInv (stationaryTraj w hN) := by rfl

/-- `lowerLimitTraj w hN` coincides globally with `stationaryTraj w hN`. -/
theorem lowerLimitTraj_eq_stationaryTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    lowerLimitTraj w hN = stationaryTraj w hN := by
  ext t; rw [stationaryTraj_def]; split_ifs with ht
  · rfl
  · rw [lowerLimitTraj_def, ite_eq_left (by linarith)]

/-- The canonical `stationaryTraj w hN` satisfies `IsStationaryTrajectory w hN`. -/
theorem isStationaryTrajectory_stationaryTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    IsStationaryTrajectory w hN (stationaryTraj w hN) := by
  rw [← lowerLimitTraj_eq_stationaryTraj w hN]; exact isStationaryTrajectory_lowerLimitTraj w hN

/-- The canonical `stationaryTraj w hN` satisfies `IsCarTrajectory`. -/
theorem isCarTrajectory_stationaryTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    IsCarTrajectory (stationaryTraj w hN) :=
  (isStationaryTrajectory_stationaryTraj w hN).isCarTrajectory

/-- Every stationary trajectory agrees with `stationaryTraj w hN` on $[0, \infty)$. -/
theorem eq_stationaryTraj_of_isStationaryTrajectory {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {y : ℝ → ℝ} (hy : IsStationaryTrajectory w hN y) {t : ℝ} (ht : 0 ≤ t) :
    y t = stationaryTraj w hN t :=
  eq_of_isStationaryTrajectory hy (isStationaryTrajectory_stationaryTraj w hN) ht

/-- `upperLimitTraj w hN` coincides globally with `stationaryTraj w hN`. -/
theorem upperLimitTraj_eq_stationaryTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    upperLimitTraj w hN = stationaryTraj w hN := by
  ext t; by_cases ht : 0 ≤ t
  · exact eq_stationaryTraj_of_isStationaryTrajectory
      (isStationaryTrajectory_upperLimitTraj w hN) ht
  · rw [upperLimitTraj_def, ite_eq_left (by linarith), stationaryTraj_def, ite_eq_right ht]

/-- Existence and uniqueness of a stationary trajectory on $\mathbb{R}$ vanishing on $(-\infty, 0)$.
-/
theorem existsUnique_isStationaryTrajectory {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    ∃! y : ℝ → ℝ, (∀ t < 0, y t = 0) ∧ IsStationaryTrajectory w hN y := by
  refine ⟨stationaryTraj w hN,
    ⟨fun t ht ↦ by rw [stationaryTraj_def, ite_eq_right (not_le.mpr ht)],
      isStationaryTrajectory_stationaryTraj w hN⟩, fun y ⟨hy_neg, hy_stat⟩ ↦ funext fun t ↦ ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · rw [hy_neg t ht, stationaryTraj_def, ite_eq_right (not_le.mpr ht)]
  · exact eq_stationaryTraj_of_isStationaryTrajectory hy_stat ht

/-- Uniform exponential convergence
$|y_k(t) - \widetilde{y}_\infty(t)| \le \kappa(w) (1 - q_1/q_N)^k$ on $[0, \infty)$ for any
`IsRecurrenceR w hN y` whose initial speed-at-position dominates `lowerSpeedAtPos`. -/
theorem abs_sub_stationaryTraj_le_of_lowerSpeedAtPos_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {y : ℕ → ℝ → ℝ} (hy : IsRecurrenceR w hN y)
    (hlo : ∀ x : ℝ, 0 ≤ x → lowerSpeedAtPos w hN x ≤ rightDeriv (y 0) (trajInv (y 0) x))
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |y k t - stationaryTraj w hN t| ≤
      contractionConst w hN * (1 - w.cum ⟨0, hN⟩ / w.cum ⟨N - 1, by omega⟩) ^ k := by
  obtain ⟨hy_lo, hy_hi⟩ := lowerTrajSeq_le_and_le_upperTrajSeq w hN hy hlo k ht
  have hst_lo := lowerTrajSeq_le_of_isStationaryTrajectory
    (isStationaryTrajectory_stationaryTraj w hN) k ht
  have hst_hi := le_upperTrajSeq_of_isStationaryTrajectory
    (isStationaryTrajectory_stationaryTraj w hN) k ht
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (upperTrajSeq_sub_lowerTrajSeq_le w hN k ht)

/-- For $t \le 0$, `stationaryTraj w hN t = 0`. -/
theorem stationaryTraj_of_nonpos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t : ℝ} (ht : t ≤ 0) :
    stationaryTraj w hN t = 0 := by
  rw [← lowerLimitTraj_eq_stationaryTraj w hN, lowerLimitTraj_def, ite_eq_left ht]

/-- At $t = 0$, `stationaryTraj w hN 0 = 0`. -/
@[simp, grind =] theorem stationaryTraj_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    stationaryTraj w hN 0 = 0 := stationaryTraj_of_nonpos w hN le_rfl

/-- For $x \le 0$, `stationaryInv w hN x = 0`. -/
theorem stationaryInv_of_nonpos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {x : ℝ} (hx : x ≤ 0) :
    stationaryInv w hN x = 0 := trajInv_of_nonpos _ hx

/-- At $x = 0$, `stationaryInv w hN 0 = 0`. -/
@[simp, grind =] theorem stationaryInv_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    stationaryInv w hN 0 = 0 := stationaryInv_of_nonpos w hN le_rfl

/-- Right inverse identity `stationaryTraj w hN (stationaryInv w hN x) = x` for $x \ge 0$. -/
theorem stationaryTraj_stationaryInv {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x) :
    stationaryTraj w hN (stationaryInv w hN x) = x :=
  apply_trajInv (isCarTrajectory_stationaryTraj w hN) hx

/-- Left inverse identity `stationaryInv w hN (stationaryTraj w hN t) = t` for $t \ge 0$. -/
theorem stationaryInv_stationaryTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    stationaryInv w hN (stationaryTraj w hN t) = t :=
  trajInv_apply (isCarTrajectory_stationaryTraj w hN) ht

/-- Nonnegativity of `stationaryTraj w hN t` for all $t \in \mathbb{R}$. -/
theorem stationaryTraj_nonneg {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) :
    0 ≤ stationaryTraj w hN t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [stationaryTraj_of_nonpos w hN ht]
  · exact (isCarTrajectory_stationaryTraj w hN).apply_nonneg ht.le

/-- Strict positivity of `stationaryTraj w hN t` for $t > 0$. -/
theorem stationaryTraj_pos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t : ℝ} (ht : 0 < t) :
    0 < stationaryTraj w hN t := (isCarTrajectory_stationaryTraj w hN).apply_pos ht

/-- Nonnegativity of `stationaryInv w hN x` for all $x \in \mathbb{R}$. -/
theorem stationaryInv_nonneg {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : ℝ) :
    0 ≤ stationaryInv w hN x := trajInv_nonneg (isCarTrajectory_stationaryTraj w hN) x

/-- Strict positivity of `stationaryInv w hN x` for $x > 0$. -/
theorem stationaryInv_pos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {x : ℝ} (hx : 0 < x) :
    0 < stationaryInv w hN x := trajInv_pos (isCarTrajectory_stationaryTraj w hN) hx

/-- Strict monotonicity of `stationaryTraj w hN` on $[0, \infty)$. -/
theorem strictMonoOn_stationaryTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    StrictMonoOn (stationaryTraj w hN) (Ici 0) := (isCarTrajectory_stationaryTraj w hN).strictMonoOn

/-- Strict monotonicity of `stationaryInv w hN` on $[0, \infty)$. -/
theorem strictMonoOn_stationaryInv {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    StrictMonoOn (stationaryInv w hN) (Ici 0) :=
  strictMonoOn_trajInv (isCarTrajectory_stationaryTraj w hN)

/-- Global monotonicity of `stationaryInv w hN` on $\mathbb{R}$. -/
theorem monotone_stationaryInv {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    Monotone (stationaryInv w hN) := monotone_trajInv (isCarTrajectory_stationaryTraj w hN)

/-- Global continuity of `stationaryTraj w hN` on $\mathbb{R}$. -/
theorem continuous_stationaryTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    Continuous (stationaryTraj w hN) := by
  have h1 : ContinuousOn (stationaryTraj w hN) (Iic 0) :=
    continuousOn_const.congr fun t ht ↦ stationaryTraj_of_nonpos w hN ht
  have h2 := (isCarTrajectory_stationaryTraj w hN).continuousOn
  rw [continuous_iff_continuousAt]; intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact h1.continuousAt (Iic_mem_nhds ht)
  · rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (h2 0 (Set.mem_Ici.mpr le_rfl)) ε hε
    exact ⟨δ, hδ, fun u hu ↦ (le_or_gt u 0).elim
      (fun hu0 ↦ by
        rw [stationaryTraj_of_nonpos w hN hu0, stationaryTraj_zero, dist_self]; exact hε)
      fun hu0 ↦ hball hu0.le hu⟩
  · exact h2.continuousAt (Ici_mem_nhds ht)

/-- Global continuity of `stationaryInv w hN` on $\mathbb{R}$. -/
theorem continuous_stationaryInv {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    Continuous (stationaryInv w hN) := continuous_trajInv (isCarTrajectory_stationaryTraj w hN)

/-- Fixed-point `rampStep` identity for `stationaryTraj w hN` on $[0, \infty)$. -/
theorem stationaryTraj_eq_rampStep {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    stationaryTraj w hN t = rampStep w hN (fun j ↦ stationaryInv w hN (w.loc j)) t :=
  (isStationaryTrajectory_stationaryTraj w hN).eq_rampStep ht

/-- Right-derivative step formula for `stationaryTraj w hN` at $t \ge 0$. -/
theorem rightDeriv_stationaryTraj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    rightDeriv (stationaryTraj w hN) t =
      ∑ j : Fin N with stationaryInv w hN (w.loc j) - stationaryInv w hN (w.loc ⟨0, hN⟩) ≤ t,
        w.rate j := (isStationaryTrajectory_stationaryTraj w hN).rightDeriv_eq ht

/-- Nonlinear fixed-point system $a_i = \sum_{j=1}^N p_j \max(\widetilde{t}_\infty(a_i) -
\widetilde{t}_\infty(a_j) + \widetilde{t}_\infty(a_1), 0)$ for $\widetilde{t}_\infty(a_i)$. -/
theorem loc_eq_sum_stationaryInv {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (i : Fin N) :
    w.loc i = ∑ j : Fin N, w.rate j * max (stationaryInv w hN (w.loc i) -
      stationaryInv w hN (w.loc j) + stationaryInv w hN (w.loc ⟨0, hN⟩)) 0 := by
  have hfp := stationaryTraj_eq_rampStep w hN (stationaryInv_nonneg w hN (w.loc i))
  rwa [stationaryTraj_stationaryInv w hN (w.loc_pos i).le, rampStep_def] at hfp

/-- Positive location-scaling homogeneity
$\widetilde{y}_\infty^{(c\underline{a}, \underline{p})}(c t) =
c\,\widetilde{y}_\infty^{(\underline{a}, \underline{p})}(t)$ for $c > 0$, $t \in \mathbb{R}$. -/
theorem stationaryTraj_scaleLoc {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (c : ℝ) (hc : 0 < c)
    (t : ℝ) : stationaryTraj (w.scaleLoc c hc) hN (c * t) = c * stationaryTraj w hN t := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [stationaryTraj_of_nonpos _ hN (mul_neg_of_pos_of_neg hc ht).le,
      stationaryTraj_of_nonpos w hN ht.le, mul_zero]
  · let yScaled : ℝ → ℝ := fun u ↦ c * stationaryTraj w hN (u / c)
    have hcar_w := isCarTrajectory_stationaryTraj w hN
    have hcar_sc : IsCarTrajectory yScaled := by
      rw [isCarTrajectory_def]
      refine ⟨by simp [yScaled], continuousOn_const.mul
        (hcar_w.continuousOn.comp (continuousOn_id.div_const c) fun u hu ↦ div_nonneg hu hc.le),
        fun u₁ hu₁ u₂ hu₂ hlt ↦ mul_lt_mul_of_pos_left (hcar_w.strictMonoOn
          (div_nonneg hu₁ hc.le) (div_nonneg hu₂ hc.le) (div_lt_div_of_pos_right hlt hc)) hc,
        Filter.tendsto_atTop.mpr fun B ↦ ?_⟩
      obtain ⟨T₀, hT₀⟩ :=
        eventually_atTop.mp (Filter.tendsto_atTop.mp hcar_w.tendsto_atTop (B / c))
      refine eventually_atTop.mpr ⟨max (c * T₀) 0, fun u hu ↦ ?_⟩
      have hmul := mul_le_mul_of_nonneg_left
        (hT₀ (u / c) ((le_div_iff₀ hc).mpr (by linarith [le_max_left (c * T₀) 0]))) hc.le
      rwa [mul_div_cancel₀ B hc.ne'] at hmul
    have hinv_sc : ∀ x : ℝ, 0 ≤ x → trajInv yScaled x = c * stationaryInv w hN (x / c) :=
      fun x hx ↦ (trajInv_eq_iff hcar_sc hx
        (mul_nonneg hc.le (stationaryInv_nonneg w hN _))).mpr (by
          dsimp [yScaled]; rw [mul_div_cancel_left₀ _ hc.ne',
            stationaryTraj_stationaryInv w hN (div_nonneg hx hc.le), mul_div_cancel₀ _ hc.ne'])
    have hstat_sc : IsStationaryTrajectory (w.scaleLoc c hc) hN yScaled := by
      refine (isStationaryTrajectory_iff_isCarTrajectory _ hN yScaled).mpr ⟨hcar_sc, fun u hu ↦ ?_⟩
      rw [rampStep_def]; dsimp [yScaled]
      rw [stationaryTraj_eq_rampStep w hN (div_nonneg hu hc.le), rampStep_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hinv_sc _ ((w.scaleLoc c hc).loc_pos j).le,
        hinv_sc _ ((w.scaleLoc c hc).loc_pos ⟨0, hN⟩).le]
      simp only [ParamSpace.scaleLoc_loc, ParamSpace.scaleLoc_rate, Pi.smul_apply, smul_eq_mul]
      rw [mul_div_cancel_left₀ _ hc.ne', mul_div_cancel_left₀ _ hc.ne',
        show u - c * stationaryInv w hN (w.loc j) + c * stationaryInv w hN (w.loc ⟨0, hN⟩) =
          c * (u / c - stationaryInv w hN (w.loc j) + stationaryInv w hN (w.loc ⟨0, hN⟩)) by
          field_simp,
        show max (c * (u / c - stationaryInv w hN (w.loc j) +
            stationaryInv w hN (w.loc ⟨0, hN⟩))) 0 =
          c * max (u / c - stationaryInv w hN (w.loc j) +
            stationaryInv w hN (w.loc ⟨0, hN⟩)) 0 by
          simpa [mul_zero] using (mul_max_of_nonneg _ 0 hc.le).symm]
      ring
    have heq := eq_stationaryTraj_of_isStationaryTrajectory hstat_sc (mul_nonneg hc.le ht)
    dsimp [yScaled] at heq; rw [mul_div_cancel_left₀ t hc.ne'] at heq; exact heq.symm

/-- Positive location-scaling homogeneity
$\widetilde{t}_\infty^{(c\underline{a}, \underline{p})}(c x) =
c\,\widetilde{t}_\infty^{(\underline{a}, \underline{p})}(x)$ for $c > 0$, $x \in \mathbb{R}$. -/
theorem stationaryInv_scaleLoc {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (c : ℝ) (hc : 0 < c)
    (x : ℝ) : stationaryInv (w.scaleLoc c hc) hN (c * x) = c * stationaryInv w hN x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [stationaryInv_of_nonpos _ hN (mul_nonpos_of_nonneg_of_nonpos hc.le hx),
      stationaryInv_of_nonpos w hN hx, mul_zero]
  · refine (trajInv_eq_iff (isCarTrajectory_stationaryTraj (w.scaleLoc c hc) hN)
      (mul_pos hc hx).le (mul_nonneg hc.le (stationaryInv_nonneg w hN x))).mpr ?_
    rw [stationaryTraj_scaleLoc w hN c hc, stationaryTraj_stationaryInv w hN hx.le]

end Papers.arxiv_2504_00301

end
