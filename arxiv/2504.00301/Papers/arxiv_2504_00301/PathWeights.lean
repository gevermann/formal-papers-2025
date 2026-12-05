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

public import Papers.arxiv_2504_00301.DCGraph
public import Papers.arxiv_2504_00301.ParameterSpace

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.OfMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge and Directed-Path Weights for Downward Closed Graphs

This module formalizes the edge weights $\gamma^{(G)}_{i,j}$ and total directed-path weights
$\Gamma^{(G)}_{i,j}$ associated with a downward closed graph $G \in \mathrm{DC}_N$
(`arXiv:2504.00301`), under standard Lean axioms:

1. **Edge weights**: raw rational edge weights `edgeWeightRaw` on `Fin N → ℝ` and `ParamSpace N`
   evaluations `edgeWeight`, nonnegativity, continuity up to the boundary $p_N = 0$, last-rule
   truncation lemmas, vanishing when `G.prevRightEnd i = G.rightEnd i`, and closed-form formulas
   for `DCGraph.empty`, `DCGraph.complete`, and `DCGraph.line`.
2. **Directed paths and path weights**: finite carrier `DirectedPath G i j`, raw and parameter
   path weights `pathWeightRaw` and `pathWeight`, first-step decompositions, initial-component
   invariance (`zeroComponent`), boundary $p_N = 0$ truncations, and closed-form path weights for
   `DCGraph.empty`, `DCGraph.complete`, and `DCGraph.line`.

## Main declarations

- `Papers.arxiv_2504_00301.edgeWeightRaw`, `Papers.arxiv_2504_00301.edgeWeight`
- `Papers.arxiv_2504_00301.edgeWeight_complete`, `Papers.arxiv_2504_00301.edgeWeight_line`
- `Papers.arxiv_2504_00301.DirectedPath`, `Papers.arxiv_2504_00301.pathWeightRaw`,
  `Papers.arxiv_2504_00301.pathWeight`
- `Papers.arxiv_2504_00301.pathWeightRaw_eq_sum_min_rightEnd`,
  `Papers.arxiv_2504_00301.pathWeight_zero_congr_of_zeroComponent_eq`
- `Papers.arxiv_2504_00301.pathWeightRaw_castSucc_of_last_eq_zero`,
  `Papers.arxiv_2504_00301.pathWeightRaw_castSucc_last_of_last_eq_zero`
- `Papers.arxiv_2504_00301.pathWeight_complete_of_lt`,
  `Papers.arxiv_2504_00301.pathWeight_line_of_le`

## Source correspondence

- `main.tex`:
  - `\label{eq:weightEdges}`, `\label{eq:weightPaths}` (lines 210–230, 920, 975):
    `edgeWeightRaw`, `edgeWeight`, `DirectedPath`, `pathWeightRaw`, `pathWeight`,
    `pathWeightRaw_eq_sum_min_rightEnd`, `pathWeight_zero_congr_of_zeroComponent_eq`.
  - `\label{ex:completespeed}`, `\label{ex:linespeed}` (lines 998–1016):
    `edgeWeight_complete`, `pathWeight_complete_of_lt`, `edgeWeight_line`,
    `pathWeight_line_of_le`.
  - `\label{eq:zigpnzero}`, `\label{eq:zngpnzero}` (lines 1531–1535):
    `edgeWeightRaw_castSucc_of_last_eq_zero`, `edgeWeightRaw_castSucc_last_of_last_eq_zero`,
    `pathWeightRaw_castSucc_of_last_eq_zero`, `pathWeightRaw_castSucc_last_of_last_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00301

open Function Set Topology

/-! ### 1. Edge weights -/

noncomputable section EdgeWeights

/-- Raw edge weight $\gamma^{(G)}_{i,j}(p)$ for $G \in \mathrm{DC}_N$ and rate vector
$p : \mathrm{Fin}\,N \to \mathbb{R}$, equal to
$(q_{b_G(i)} - q_{\max(j - 1, b_G(i - 1))}) / q_{b_G(i - 1)}$ when $(i, j)$ is an edge of $G$
and $0$ otherwise. -/
def edgeWeightRaw {N : ℕ} (G : DCGraph N) (p : Fin N → ℝ) (i j : Fin N) : ℝ :=
  if G.adj i j then
    (cumRate p (G.rightEnd i) - prefixRate p (max j.val ((G.prevRightEnd i).val + 1))) /
      cumRate p (G.prevRightEnd i)
  else 0

/-- Definitional formula for `edgeWeightRaw`. -/
theorem edgeWeightRaw_def {N : ℕ} (G : DCGraph N) (p : Fin N → ℝ) (i j : Fin N) :
    edgeWeightRaw G p i j =
      if G.adj i j then
        (cumRate p (G.rightEnd i) - prefixRate p (max j.val ((G.prevRightEnd i).val + 1))) /
          cumRate p (G.prevRightEnd i)
      else 0 := by rfl

/-- Value of `edgeWeightRaw` on a directed edge `G.adj i j`. -/
theorem edgeWeightRaw_of_adj {N : ℕ} {G : DCGraph N} (p : Fin N → ℝ) {i j : Fin N}
    (h : G.adj i j) :
    edgeWeightRaw G p i j =
      (cumRate p (G.rightEnd i) - prefixRate p (max j.val ((G.prevRightEnd i).val + 1))) /
        cumRate p (G.prevRightEnd i) := by
  simp [edgeWeightRaw, h]

@[simp, grind =]
theorem edgeWeightRaw_of_not_adj {N : ℕ} {G : DCGraph N} (p : Fin N → ℝ) {i j : Fin N}
    (h : ¬ G.adj i j) : edgeWeightRaw G p i j = 0 := by
  simp [edgeWeightRaw, h]

theorem edgeWeightRaw_of_ge {N : ℕ} (G : DCGraph N) (p : Fin N → ℝ) {i j : Fin N}
    (h : j ≤ i) : edgeWeightRaw G p i j = 0 :=
  edgeWeightRaw_of_not_adj p (G.not_adj_of_ge h)

/-- When `G.prevRightEnd i = G.rightEnd i`, every outgoing edge from `i` has zero weight. -/
theorem edgeWeightRaw_eq_zero_of_prevRightEnd_eq_rightEnd {N : ℕ} {G : DCGraph N}
    (p : Fin N → ℝ) {i : Fin N} (h : G.prevRightEnd i = G.rightEnd i) (j : Fin N) :
    edgeWeightRaw G p i j = 0 := by
  by_cases hadj : G.adj i j
  · rw [edgeWeightRaw_of_adj p hadj]
    have hj_le : j.val ≤ (G.prevRightEnd i).val := by
      rw [h]
      exact Fin.le_def.mp (DCGraph.adj_iff_lt_and_le_rightEnd.mp hadj).2
    have hmax : max j.val ((G.prevRightEnd i).val + 1) = (G.prevRightEnd i).val + 1 :=
      Nat.max_eq_right (by omega)
    rw [hmax, prefixRate_succ_eq_cumRate, h, sub_self, zero_div]
  · exact edgeWeightRaw_of_not_adj p hadj

/-- Edge weight $\gamma^{(G)}_{i,j}(\underline{a}, \underline{p})$ evaluated at a parameter point
$w \in P^{2N}$. -/
def edgeWeight {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (i j : Fin N) : ℝ :=
  edgeWeightRaw G w.rate i j

/-- Definitional formula for `edgeWeight`. -/
theorem edgeWeight_def {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (i j : Fin N) :
    edgeWeight G w i j = edgeWeightRaw G w.rate i j := by rfl

/-- Value of `edgeWeight` on a directed edge `G.adj i j` in terms of `w.cum` and `w.pref`. -/
theorem edgeWeight_of_adj {N : ℕ} {G : DCGraph N} (w : ParamSpace N) {i j : Fin N}
    (h : G.adj i j) :
    edgeWeight G w i j =
      (w.cum (G.rightEnd i) - w.pref (max j.val ((G.prevRightEnd i).val + 1))) /
        w.cum (G.prevRightEnd i) := by
  rw [edgeWeight_def, edgeWeightRaw_of_adj w.rate h, w.cumRate_rate, w.prefixRate_rate]

@[simp, grind =]
theorem edgeWeight_of_not_adj {N : ℕ} {G : DCGraph N} (w : ParamSpace N) {i j : Fin N}
    (h : ¬ G.adj i j) : edgeWeight G w i j = 0 :=
  edgeWeightRaw_of_not_adj w.rate h

@[simp, grind =]
theorem edgeWeight_scaleLoc {N : ℕ} (G : DCGraph N) (c : ℝ) (hc : 0 < c) (w : ParamSpace N)
    (i j : Fin N) : edgeWeight G (w.scaleLoc c hc) i j = edgeWeight G w i j := by
  rw [edgeWeight_def, edgeWeight_def, ParamSpace.scaleLoc_rate]

@[simp, grind =]
theorem edgeWeight_ofStepRate {N : ℕ} (G : DCGraph N) (d p : Fin N → ℝ) (hd : ∀ k, 0 < d k)
    (hp : ∀ k, 0 < p k) (i j : Fin N) :
    edgeWeight G (ParamSpace.ofStepRate d p hd hp) i j = edgeWeightRaw G p i j := by
  rw [edgeWeight_def, ParamSpace.ofStepRate_rate]

/-- Nonnegativity of `edgeWeightRaw` whenever $p_0 > 0$ and all rates $p_k \ge 0$. -/
theorem edgeWeightRaw_nonneg {N : ℕ} (G : DCGraph N) {p : Fin N → ℝ} (hN : 0 < N)
    (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ k, 0 ≤ p k) (i j : Fin N) :
    0 ≤ edgeWeightRaw G p i j := by
  by_cases hadj : G.adj i j
  · rw [edgeWeightRaw_of_adj p hadj]
    have hj_le : j ≤ G.rightEnd i := (DCGraph.adj_iff_lt_and_le_rightEnd.mp hadj).2
    have hprev_le : G.prevRightEnd i ≤ G.rightEnd i := G.prevRightEnd_le_rightEnd i
    have hmax : max j.val ((G.prevRightEnd i).val + 1) ≤ (G.rightEnd i).val + 1 := by
      have hjv := Fin.le_def.mp hj_le
      have hpv := Fin.le_def.mp hprev_le
      omega
    have hnum : 0 ≤ cumRate p (G.rightEnd i) -
        prefixRate p (max j.val ((G.prevRightEnd i).val + 1)) := by
      rw [← prefixRate_succ_eq_cumRate p (G.rightEnd i), sub_nonneg]
      exact prefixRate_mono hp hmax
    exact div_nonneg hnum (cumRate_pos_of_zero_pos hN hp0 hp (G.prevRightEnd i)).le
  · rw [edgeWeightRaw_of_not_adj p hadj]

/-- Nonnegativity of `edgeWeight` on `ParamSpace N`. -/
theorem edgeWeight_nonneg {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (i j : Fin N) :
    0 ≤ edgeWeight G w i j :=
  edgeWeightRaw_nonneg G (Nat.zero_lt_of_lt i.isLt) (w.rate_pos _) (fun k ↦ (w.rate_pos k).le) i j

/-- Continuity of `edgeWeightRaw` on
$\{p \in \mathbb{R}^N \mid p_0 > 0 \land \forall k, p_k \ge 0\}$. -/
theorem continuousOn_edgeWeightRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) (i j : Fin N) :
    ContinuousOn (fun p : Fin N → ℝ ↦ edgeWeightRaw G p i j)
      {p | 0 < p ⟨0, hN⟩ ∧ ∀ k, 0 ≤ p k} := by
  by_cases hadj : G.adj i j
  · have hfn : (fun p : Fin N → ℝ ↦ edgeWeightRaw G p i j) =
        fun p ↦ (cumRate p (G.rightEnd i) -
          prefixRate p (max j.val ((G.prevRightEnd i).val + 1))) /
          cumRate p (G.prevRightEnd i) :=
      funext fun p ↦ edgeWeightRaw_of_adj p hadj
    rw [hfn]
    refine ContinuousOn.div ?_ ?_ fun p hp ↦
      (cumRate_pos_of_zero_pos hN hp.1 hp.2 (G.prevRightEnd i)).ne'
    · exact (((continuous_apply _).comp continuous_cumRate).sub
        (continuous_prefixRate _)).continuousOn
    · exact ((continuous_apply _).comp continuous_cumRate).continuousOn
  · rw [funext fun p ↦ edgeWeightRaw_of_not_adj p hadj]
    exact continuousOn_const

/-- Continuity of `edgeWeight` on `ParamSpace N`. -/
theorem continuous_edgeWeight {N : ℕ} (G : DCGraph N) (i j : Fin N) :
    Continuous (fun w : ParamSpace N ↦ edgeWeight G w i j) := by
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  exact (continuousOn_edgeWeightRaw G hN i j).comp_continuous ParamSpace.continuous_rate
    fun w ↦ ⟨w.rate_pos ⟨0, hN⟩, fun k ↦ (w.rate_pos k).le⟩

/-- Rightmost neighbor of `G.restrictInit` in terms of `G.rightEnd`. -/
theorem restrictInit_rightEnd_val {N : ℕ} (G : DCGraph (N + 1)) (i : Fin N) :
    (G.restrictInit.rightEnd i).val = min (G.rightEnd i.castSucc).val (N - 1) := by
  let r : Fin N := ⟨min (G.rightEnd i.castSucc).val (N - 1), by have := i.isLt; omega⟩
  suffices G.restrictInit.rightEnd i = r from congrArg Fin.val this
  refine le_antisymm ?_ ?_
  · rcases G.restrictInit.rightEnd_eq_or_adj i with heq | hadj
    · rw [heq, Fin.le_def]
      have hle : i.val ≤ (G.rightEnd i.castSucc).val := by
        simpa only [Fin.le_def, Fin.val_castSucc] using G.le_rightEnd i.castSucc
      have hi := i.isLt
      dsimp [r]
      omega
    · have hadj' := (G.adj_restrictInit i _).mp hadj
      have hle : (G.restrictInit.rightEnd i).val ≤ (G.rightEnd i.castSucc).val := by
        simpa only [Fin.le_def, Fin.val_castSucc] using
          (DCGraph.adj_iff_lt_and_le_rightEnd.mp hadj').2
      have hm := (G.restrictInit.rightEnd i).isLt
      rw [Fin.le_def]
      dsimp [r]
      omega
  · have hir : i ≤ r := Fin.le_def.mpr (by
      have hle : i.val ≤ (G.rightEnd i.castSucc).val := by
        simpa only [Fin.le_def, Fin.val_castSucc] using G.le_rightEnd i.castSucc
      have hi := i.isLt
      dsimp [r]
      omega)
    rcases eq_or_lt_of_le hir with heq | hlt
    · rw [← heq]; exact G.restrictInit.le_rightEnd i
    · have hadj : G.restrictInit.adj i r := by
        rw [G.adj_restrictInit, DCGraph.adj_iff_lt_and_le_rightEnd]
        exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hlt,
          Fin.le_def.mpr (by simp only [Fin.val_castSucc, r]; exact Nat.min_le_left _ _)⟩
      exact (DCGraph.adj_iff_lt_and_le_rightEnd.mp hadj).2

/-- Shifted rightmost neighbor of `G.restrictInit` in terms of `G.prevRightEnd`. -/
theorem restrictInit_prevRightEnd_val {N : ℕ} (G : DCGraph (N + 1)) (i : Fin N) :
    (G.restrictInit.prevRightEnd i).val = min (G.prevRightEnd i.castSucc).val (N - 1) := by
  rw [DCGraph.prevRightEnd_def, DCGraph.prevRightEnd_def]
  simp only [Fin.val_castSucc]
  split_ifs with h0
  · simp
  · have hpred : (⟨i.val - 1, by omega⟩ : Fin (N + 1)) =
        (⟨i.val - 1, by omega⟩ : Fin N).castSucc := rfl
    rw [hpred, restrictInit_rightEnd_val]

/-- When $p_{N+1} = 0$ and $0 < N$, `cumRate p b` equals `cumRate (initVec p)` at
`min b.val (N - 1)`. -/
theorem cumRate_eq_initVec_min_of_last_eq_zero {N : ℕ} {p : Fin (N + 1) → ℝ} (hN : 0 < N)
    (hp_last : p (Fin.last N) = 0) (b : Fin (N + 1)) :
    cumRate p b = cumRate (initVec p) ⟨min b.val (N - 1), by omega⟩ := by
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ b.isLt) with hlt | heq
  · have hb : b = (⟨b.val, hlt⟩ : Fin N).castSucc := Fin.ext rfl
    have hmin : (⟨min b.val (N - 1), by omega⟩ : Fin N) = ⟨b.val, hlt⟩ :=
      Fin.ext (Nat.min_eq_left (by omega))
    rw [hmin, cumRate_initVec, ← hb]
  · have hb : b = Fin.last N := Fin.ext heq
    have hmin : (⟨min b.val (N - 1), by omega⟩ : Fin N) = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hmin, hb]
    cases N with
    | zero => omega
    | succ m =>
      have hlast : Fin.last (m + 1) = (Fin.last m).succ := rfl
      have hcast : (⟨m + 1 - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (by simp)
      rw [hcast, cumRate_initVec, hlast, cumRate_succ, ← hlast, hp_last, add_zero]

/-- When $p_{N+1} = 0$, `prefixRate p k` equals `prefixRate (initVec p) (min k N)`. -/
theorem prefixRate_eq_initVec_min_of_last_eq_zero {N : ℕ} {p : Fin (N + 1) → ℝ}
    (hp_last : p (Fin.last N) = 0) (k : ℕ) :
    prefixRate p k = prefixRate (initVec p) (min k N) := by
  rcases le_or_gt k N with hle | hgt
  · rw [Nat.min_eq_left hle, prefixRate_initVec_of_le p hle]
  · rw [Nat.min_eq_right hgt.le, prefixRate_of_le p (by omega),
      prefixRate_of_le (initVec p) le_rfl, Fin.sum_univ_castSucc, hp_last, add_zero]
    simp only [initVec_apply]

/-- Truncation of `edgeWeightRaw` on the first $N$ vertices when $p_{N+1} = 0$. -/
theorem edgeWeightRaw_castSucc_of_last_eq_zero {N : ℕ} (G : DCGraph (N + 1))
    {p : Fin (N + 1) → ℝ} (hp_last : p (Fin.last N) = 0) (i j : Fin N) :
    edgeWeightRaw G p i.castSucc j.castSucc =
      edgeWeightRaw G.restrictInit (initVec p) i j := by
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  by_cases hadj : G.restrictInit.adj i j
  · have hadj' : G.adj i.castSucc j.castSucc := (G.adj_restrictInit i j).mp hadj
    rw [edgeWeightRaw_of_adj p hadj', edgeWeightRaw_of_adj (initVec p) hadj,
      cumRate_eq_initVec_min_of_last_eq_zero hN hp_last (G.rightEnd i.castSucc),
      cumRate_eq_initVec_min_of_last_eq_zero hN hp_last (G.prevRightEnd i.castSucc),
      prefixRate_eq_initVec_min_of_last_eq_zero hp_last]
    have hre : (⟨min (G.rightEnd i.castSucc).val (N - 1), by omega⟩ : Fin N) =
        G.restrictInit.rightEnd i := Fin.ext (restrictInit_rightEnd_val G i).symm
    have hpre : (⟨min (G.prevRightEnd i.castSucc).val (N - 1), by omega⟩ : Fin N) =
        G.restrictInit.prevRightEnd i := Fin.ext (restrictInit_prevRightEnd_val G i).symm
    have hmax : min (max j.castSucc.val ((G.prevRightEnd i.castSucc).val + 1)) N =
        max j.val ((G.restrictInit.prevRightEnd i).val + 1) := by
      rw [restrictInit_prevRightEnd_val, Fin.val_castSucc]
      have hj := j.isLt
      omega
    rw [hre, hpre, hmax]
  · have hadj' : ¬ G.adj i.castSucc j.castSucc := by rwa [← G.adj_restrictInit]
    rw [edgeWeightRaw_of_not_adj p hadj', edgeWeightRaw_of_not_adj (initVec p) hadj]

/-- Vanishing of `edgeWeightRaw` into the last vertex `Fin.last N` when $p_{N+1} = 0$. -/
theorem edgeWeightRaw_castSucc_last_of_last_eq_zero {N : ℕ} (G : DCGraph (N + 1))
    {p : Fin (N + 1) → ℝ} (hp_last : p (Fin.last N) = 0) (i : Fin N) :
    edgeWeightRaw G p i.castSucc (Fin.last N) = 0 := by
  by_cases hadj : G.adj i.castSucc (Fin.last N)
  · rw [edgeWeightRaw_of_adj p hadj]
    have hre : G.rightEnd i.castSucc = Fin.last N :=
      le_antisymm (Fin.le_last _) (DCGraph.adj_iff_lt_and_le_rightEnd.mp hadj).2
    rw [hre]
    have hpre := (G.prevRightEnd i.castSucc).isLt
    rcases eq_or_lt_of_le (show max (Fin.last N).val ((G.prevRightEnd i.castSucc).val + 1) ≤
        N + 1 by simp only [Fin.val_last]; omega) with htop | hlt
    · have htop' : prefixRate p (max (Fin.last N).val ((G.prevRightEnd i.castSucc).val + 1)) =
          cumRate p (Fin.last N) := by
        rw [htop, ← prefixRate_succ_eq_cumRate p (Fin.last N), Fin.val_last]
      rw [htop', sub_self, zero_div]
    · have hmaxN : max (Fin.last N).val ((G.prevRightEnd i.castSucc).val + 1) =
          (Fin.last N).val := by simp only [Fin.val_last] at hlt ⊢; omega
      rw [hmaxN, cumRate_sub_prefixRate, hp_last, zero_div]
  · exact edgeWeightRaw_of_not_adj p hadj

@[grind =]
theorem edgeWeightRaw_empty {N : ℕ} (p : Fin N → ℝ) (i j : Fin N) :
    edgeWeightRaw (DCGraph.empty N) p i j = 0 :=
  edgeWeightRaw_of_not_adj p (DCGraph.adj_empty i j)

@[grind =]
theorem edgeWeight_empty {N : ℕ} (w : ParamSpace N) (i j : Fin N) :
    edgeWeight (DCGraph.empty N) w i j = 0 :=
  edgeWeightRaw_empty w.rate i j

/-- Closed-form raw edge weight on the complete graph `DCGraph.complete N`: only edges starting
at vertex `0` have nonzero weight $(q_{N - 1} - q_{j - 1}) / q_0$. -/
theorem edgeWeightRaw_complete {N : ℕ} (p : Fin N → ℝ) (i j : Fin N) :
    edgeWeightRaw (DCGraph.complete N) p i j =
      if i.val = 0 ∧ i < j then
        (cumRate p ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ -
          prefixRate p j.val) / cumRate p ⟨0, Nat.zero_lt_of_lt i.isLt⟩
      else 0 := by
  by_cases hij : i < j
  · by_cases hi0 : i.val = 0
    · rw [ite_eq_left ⟨hi0, hij⟩, edgeWeightRaw_of_adj p ((DCGraph.adj_complete i j).mpr hij),
        DCGraph.rightEnd_complete]
      have hpre : (DCGraph.complete N).prevRightEnd i = ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := by
        simp [DCGraph.prevRightEnd_def, hi0]
      have hj_pos : 1 ≤ j.val := by have := Fin.lt_def.mp hij; omega
      have hmax : max j.val (((DCGraph.complete N).prevRightEnd i).val + 1) = j.val := by
        rw [hpre]; exact Nat.max_eq_left hj_pos
      rw [hmax, hpre]
    · rw [ite_eq_right (not_and.mpr fun h _ ↦ hi0 h)]
      have hpre : (DCGraph.complete N).prevRightEnd i = (DCGraph.complete N).rightEnd i := by
        rw [DCGraph.prevRightEnd_def, dite_eq_right hi0, DCGraph.rightEnd_complete,
          DCGraph.rightEnd_complete]
      exact edgeWeightRaw_eq_zero_of_prevRightEnd_eq_rightEnd p hpre j
  · rw [ite_eq_right (not_and.mpr fun _ h ↦ hij h),
      edgeWeightRaw_of_not_adj p (by rwa [DCGraph.adj_complete])]

/-- Closed-form edge weight on the complete graph `DCGraph.complete N` for $w \in P^{2N}$. -/
theorem edgeWeight_complete {N : ℕ} (w : ParamSpace N) (i j : Fin N) :
    edgeWeight (DCGraph.complete N) w i j =
      if i.val = 0 ∧ i < j then
        (w.cum ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ -
          w.pref j.val) / w.cum ⟨0, Nat.zero_lt_of_lt i.isLt⟩
      else 0 := by
  rw [edgeWeight_def, edgeWeightRaw_complete, w.cumRate_rate, w.prefixRate_rate]

@[simp, grind =]
theorem DCGraph.prevRightEnd_line {N : ℕ} (i : Fin N) :
    (DCGraph.line N).prevRightEnd i = i := by
  rw [DCGraph.prevRightEnd_def]
  split_ifs with hi0
  · exact Fin.ext hi0.symm
  · rw [DCGraph.rightEnd_line]
    have hlt : (⟨i.val - 1, by omega⟩ : Fin N).val + 1 < N := by have := i.isLt; dsimp; omega
    rw [dite_eq_left hlt]
    exact Fin.ext (by dsimp; omega)

/-- Closed-form raw edge weight on the line graph `DCGraph.line N`:
$\gamma^{(L_N)}_{i,j} = \mathbf{1}_{j = i + 1} p_j / q_i$. -/
theorem edgeWeightRaw_line {N : ℕ} (p : Fin N → ℝ) (i j : Fin N) :
    edgeWeightRaw (DCGraph.line N) p i j =
      if j.val = i.val + 1 then p j / cumRate p i else 0 := by
  by_cases hj : j.val = i.val + 1
  · have hadj : (DCGraph.line N).adj i j := (DCGraph.adj_line i j).mpr hj
    have hre : (DCGraph.line N).rightEnd i = j := by
      rw [DCGraph.rightEnd_line, dite_eq_left (hj ▸ j.isLt)]
      exact Fin.ext hj.symm
    rw [ite_eq_left hj, edgeWeightRaw_of_adj p hadj, hre, DCGraph.prevRightEnd_line,
      show max j.val (i.val + 1) = j.val by omega, cumRate_sub_prefixRate]
  · rw [ite_eq_right hj, edgeWeightRaw_of_not_adj p (by rwa [DCGraph.adj_line])]

/-- Closed-form edge weight on the line graph `DCGraph.line N` for $w \in P^{2N}$. -/
theorem edgeWeight_line {N : ℕ} (w : ParamSpace N) (i j : Fin N) :
    edgeWeight (DCGraph.line N) w i j =
      if j.val = i.val + 1 then w.rate j / w.cum i else 0 := by
  rw [edgeWeight_def, edgeWeightRaw_line, w.cumRate_rate]

end EdgeWeights

/-! ### 2. Directed paths and path weights -/

noncomputable section DirectedPaths

/-- A directed path in `G : DCGraph N` from vertex `i` to vertex `j`, represented by its nonempty
vertex sequence starting at `i`, ending at `j`, and linked by `G.adj` at each consecutive step. -/
@[ext]
structure DirectedPath {N : ℕ} (G : DCGraph N) (i j : Fin N) where
  /-- Ordered list of vertices visited by the path. -/
  verts : List (Fin N)
  /-- Nonemptiness of the vertex list. -/
  ne_nil : verts ≠ []
  /-- Initial vertex equals `i`. -/
  head_eq : verts.head ne_nil = i
  /-- Terminal vertex equals `j`. -/
  getLast_eq : verts.getLast ne_nil = j
  /-- Consecutive vertices are linked by `G.adj`. -/
  isChain : verts.IsChain G.adj

namespace DirectedPath

private lemma pairwise_lt_of_isChain_adj {N : ℕ} {G : DCGraph N} :
    ∀ {l : List (Fin N)}, l.IsChain G.adj → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    rcases List.isChain_cons_cons.mp h with ⟨hab, hrest⟩
    have hp := pairwise_lt_of_isChain_adj hrest
    refine List.Pairwise.cons (fun x hx ↦ ?_) hp
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact G.adj_lt hab
    · exact (G.adj_lt hab).trans ((List.pairwise_cons.mp hp).1 x hx')

private lemma eq_of_pairwise_lt_of_mem_iff {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hm => False.elim (List.not_mem_nil ((hm b).mpr List.mem_cons_self))
  | a :: _, [], _, _, hm => False.elim (List.not_mem_nil ((hm a).mp List.mem_cons_self))
  | a :: l₁, b :: l₂, hp₁, hp₂, hm => by
    rcases List.pairwise_cons.mp hp₁ with ⟨ha₁, hp₁'⟩
    rcases List.pairwise_cons.mp hp₂ with ⟨hb₂, hp₂'⟩
    have hab : a ≤ b := by
      rcases List.mem_cons.mp ((hm b).mpr List.mem_cons_self) with rfl | hb₁
      · exact le_rfl
      · exact (ha₁ b hb₁).le
    have hba : b ≤ a := by
      rcases List.mem_cons.mp ((hm a).mp List.mem_cons_self) with rfl | ha₂
      · exact le_rfl
      · exact (hb₂ a ha₂).le
    have heq : a = b := le_antisymm hab hba
    subst heq
    congr 1
    refine eq_of_pairwise_lt_of_mem_iff hp₁' hp₂' fun x ↦ ⟨fun hx₁ ↦ ?_, fun hx₂ ↦ ?_⟩
    · exact (List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem a hx₁))).resolve_left
        (ha₁ x hx₁).ne'
    · exact (List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem a hx₂))).resolve_left
        (hb₂ x hx₂).ne'

/-- A directed path is uniquely determined by the finite set of vertices it visits. -/
theorem toFinset_injective {N : ℕ} {G : DCGraph N} {i j : Fin N} :
    Function.Injective (fun π : DirectedPath G i j ↦ π.verts.toFinset) :=
  fun π₁ π₂ h ↦
    DirectedPath.ext <|
      eq_of_pairwise_lt_of_mem_iff (pairwise_lt_of_isChain_adj π₁.isChain)
        (pairwise_lt_of_isChain_adj π₂.isChain) fun x ↦ by
          simpa only [List.mem_toFinset] using Finset.ext_iff.mp h x

/-- Decidable equality on `DirectedPath G i j` induced by vertex lists. -/
instance instDecidableEq {N : ℕ} {G : DCGraph N} {i j : Fin N} :
    DecidableEq (DirectedPath G i j) :=
  fun π₁ π₂ ↦ decidable_of_iff (π₁.verts = π₂.verts) DirectedPath.ext_iff.symm

/-- Finite enumeration of `DirectedPath G i j` via injection into `Finset (Fin N)`. -/
noncomputable instance instFintype {N : ℕ} {G : DCGraph N} {i j : Fin N} :
    Fintype (DirectedPath G i j) :=
  Fintype.ofInjective (fun π : DirectedPath G i j ↦ π.verts.toFinset) toFinset_injective

/-- The trivial zero-edge directed path `[i]` from `i` to `i`. -/
def refl {N : ℕ} (G : DCGraph N) (i : Fin N) : DirectedPath G i i where
  verts := [i]
  ne_nil := List.cons_ne_nil i []
  head_eq := rfl
  getLast_eq := rfl
  isChain := List.isChain_singleton i

/-- Prepending a first edge `G.adj i h` to a directed path from `h` to `j`. -/
def cons {N : ℕ} {G : DCGraph N} {i h j : Fin N} (hadj : G.adj i h)
    (π : DirectedPath G h j) : DirectedPath G i j where
  verts := i :: π.verts
  ne_nil := List.cons_ne_nil i π.verts
  head_eq := rfl
  getLast_eq := by
    rcases π with ⟨_ | ⟨v, rest⟩, hne, _, hlast, _⟩
    · exact absurd rfl hne
    · simpa only [List.getLast_cons (List.cons_ne_nil v rest)] using hlast
  isChain := by
    rcases π with ⟨_ | ⟨v, rest⟩, hne, hhead, _, hchain⟩
    · exact absurd rfl hne
    · have hv : v = h := hhead
      subst hv
      exact List.isChain_cons_cons.mpr ⟨hadj, hchain⟩

@[simp, grind =]
theorem verts_refl {N : ℕ} (G : DCGraph N) (i : Fin N) :
    (refl G i).verts = [i] := by rfl

@[simp, grind =]
theorem verts_cons {N : ℕ} {G : DCGraph N} {i h j : Fin N} (hadj : G.adj i h)
    (π : DirectedPath G h j) : (cons hadj π).verts = i :: π.verts := by rfl

/-- Every directed path from `i` to `j` satisfies `i ≤ j`. -/
theorem le_of_path {N : ℕ} {G : DCGraph N} {i j : Fin N} (π : DirectedPath G i j) : i ≤ j := by
  rcases π with ⟨_ | ⟨a, _ | ⟨b, tail⟩⟩, hne, hhead, hlast, hchain⟩
  · exact absurd rfl hne
  · have ha : a = i := hhead
    have hj : a = j := hlast
    exact (ha.symm.trans hj).le
  · have hp := pairwise_lt_of_isChain_adj hchain
    have ha : a = i := hhead
    have hlt : a < (b :: tail).getLast (List.cons_ne_nil b tail) :=
      (List.pairwise_cons.mp hp).1 _ (List.getLast_mem _)
    have hj : (b :: tail).getLast (List.cons_ne_nil b tail) = j := by
      simpa only [List.getLast_cons (List.cons_ne_nil b tail)] using hlast
    rw [ha, hj] at hlt
    exact hlt.le

/-- Every directed path from `i` to `i` equals `DirectedPath.refl G i`. -/
theorem eq_refl {N : ℕ} {G : DCGraph N} {i : Fin N} (π : DirectedPath G i i) :
    π = refl G i := by
  apply DirectedPath.ext
  rcases π with ⟨_ | ⟨a, _ | ⟨b, tail⟩⟩, hne, hhead, hlast, hchain⟩
  · exact absurd rfl hne
  · have ha : a = i := hhead
    simp [ha]
  · have hp := pairwise_lt_of_isChain_adj hchain
    have ha : a = i := hhead
    have hlt : a < (b :: tail).getLast (List.cons_ne_nil b tail) :=
      (List.pairwise_cons.mp hp).1 _ (List.getLast_mem _)
    have hj : (b :: tail).getLast (List.cons_ne_nil b tail) = i := by
      simpa only [List.getLast_cons (List.cons_ne_nil b tail)] using hlast
    rw [ha, hj] at hlt
    exact absurd hlt (lt_irrefl i)

end DirectedPath

/-- Product of `edgeWeightRaw G p` along consecutive vertex pairs of a list. -/
def chainWeightRaw {N : ℕ} (G : DCGraph N) (p : Fin N → ℝ) : List (Fin N) → ℝ
  | [] => 1
  | [_] => 1
  | u :: v :: rest => edgeWeightRaw G p u v * chainWeightRaw G p (v :: rest)

@[simp, grind =]
theorem chainWeightRaw_nil {N : ℕ} (G : DCGraph N) (p : Fin N → ℝ) :
    chainWeightRaw G p [] = 1 := by rfl

@[simp, grind =]
theorem chainWeightRaw_singleton {N : ℕ} (G : DCGraph N) (p : Fin N → ℝ) (u : Fin N) :
    chainWeightRaw G p [u] = 1 := by rfl

@[simp, grind =]
theorem chainWeightRaw_cons_cons {N : ℕ} (G : DCGraph N) (p : Fin N → ℝ) (u v : Fin N)
    (rest : List (Fin N)) :
    chainWeightRaw G p (u :: v :: rest) =
      edgeWeightRaw G p u v * chainWeightRaw G p (v :: rest) := by rfl

/-- Raw weight $\prod_{(i', j') \in \pi} \gamma^{(G)}_{i', j'}(p)$ of a directed path `π`. -/
def DirectedPath.weightRaw {N : ℕ} {G : DCGraph N} {i j : Fin N} (π : DirectedPath G i j)
    (p : Fin N → ℝ) : ℝ :=
  chainWeightRaw G p π.verts

/-- Definitional formula for `DirectedPath.weightRaw`. -/
theorem DirectedPath.weightRaw_def {N : ℕ} {G : DCGraph N} {i j : Fin N} (π : DirectedPath G i j)
    (p : Fin N → ℝ) : π.weightRaw p = chainWeightRaw G p π.verts := by rfl

@[simp, grind =]
theorem DirectedPath.weightRaw_refl {N : ℕ} (G : DCGraph N) (i : Fin N) (p : Fin N → ℝ) :
    (DirectedPath.refl G i).weightRaw p = 1 := by rfl

@[simp, grind =]
theorem DirectedPath.weightRaw_cons {N : ℕ} {G : DCGraph N} {i h j : Fin N} (hadj : G.adj i h)
    (π : DirectedPath G h j) (p : Fin N → ℝ) :
    (DirectedPath.cons hadj π).weightRaw p = edgeWeightRaw G p i h * π.weightRaw p := by
  rcases π with ⟨_ | ⟨v, rest⟩, hne, hhead, _, _⟩
  · exact absurd rfl hne
  · have hv : v = h := hhead
    subst hv
    rfl

/-- Raw total directed-path weight $\Gamma^{(G)}_{i,j}(p) = \sum_{\pi \in \mathcal{P}^{(G)}_{i,j}}
\pi.\mathrm{weightRaw}(p)$. -/
def pathWeightRaw {N : ℕ} (G : DCGraph N) (p : Fin N → ℝ) (i j : Fin N) : ℝ :=
  ∑ π : DirectedPath G i j, π.weightRaw p

/-- Definitional formula for `pathWeightRaw`. -/
theorem pathWeightRaw_def {N : ℕ} (G : DCGraph N) (p : Fin N → ℝ) (i j : Fin N) :
    pathWeightRaw G p i j = ∑ π : DirectedPath G i j, π.weightRaw p := by rfl

/-- Total directed-path weight $\Gamma^{(G)}_{i,j}(\underline{a}, \underline{p})$ on $P^{2N}$. -/
def pathWeight {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (i j : Fin N) : ℝ :=
  pathWeightRaw G w.rate i j

/-- Definitional formula for `pathWeight`. -/
theorem pathWeight_def {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (i j : Fin N) :
    pathWeight G w i j = pathWeightRaw G w.rate i j := by rfl

@[simp, grind =]
theorem pathWeight_scaleLoc {N : ℕ} (G : DCGraph N) (c : ℝ) (hc : 0 < c) (w : ParamSpace N)
    (i j : Fin N) : pathWeight G (w.scaleLoc c hc) i j = pathWeight G w i j := by
  rw [pathWeight_def, pathWeight_def, ParamSpace.scaleLoc_rate]

@[simp, grind =]
theorem pathWeight_ofStepRate {N : ℕ} (G : DCGraph N) (d p : Fin N → ℝ) (hd : ∀ k, 0 < d k)
    (hp : ∀ k, 0 < p k) (i j : Fin N) :
    pathWeight G (ParamSpace.ofStepRate d p hd hp) i j = pathWeightRaw G p i j := by
  rw [pathWeight_def, ParamSpace.ofStepRate_rate]

@[simp, grind =]
theorem pathWeightRaw_self {N : ℕ} (G : DCGraph N) (p : Fin N → ℝ) (i : Fin N) :
    pathWeightRaw G p i i = 1 := by
  rw [pathWeightRaw_def, show (Finset.univ : Finset (DirectedPath G i i)) =
      {DirectedPath.refl G i} by
    ext π
    simp [π.eq_refl], Finset.sum_singleton, DirectedPath.weightRaw_refl]

@[simp, grind =]
theorem pathWeight_self {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (i : Fin N) :
    pathWeight G w i i = 1 :=
  pathWeightRaw_self G w.rate i

/-- For `j < i`, there are no directed paths from `i` to `j`, so `pathWeightRaw G p i j = 0`. -/
theorem pathWeightRaw_of_gt {N : ℕ} (G : DCGraph N) (p : Fin N → ℝ) {i j : Fin N}
    (h : j < i) : pathWeightRaw G p i j = 0 := by
  rw [pathWeightRaw_def]
  exact Finset.sum_eq_zero fun π _ ↦ absurd π.le_of_path (not_le.mpr h)

/-- For `j < i`, `pathWeight G w i j = 0`. -/
theorem pathWeight_of_gt {N : ℕ} (G : DCGraph N) (w : ParamSpace N) {i j : Fin N}
    (h : j < i) : pathWeight G w i j = 0 :=
  pathWeightRaw_of_gt G w.rate h

private lemma chainWeightRaw_nonneg {N : ℕ} (G : DCGraph N) {p : Fin N → ℝ} (hN : 0 < N)
    (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ k, 0 ≤ p k) :
    ∀ l : List (Fin N), 0 ≤ chainWeightRaw G p l
  | [] => zero_le_one
  | [_] => zero_le_one
  | u :: v :: rest =>
    mul_nonneg (edgeWeightRaw_nonneg G hN hp0 hp u v)
      (chainWeightRaw_nonneg G hN hp0 hp (v :: rest))

/-- Nonnegativity of `pathWeightRaw` whenever $p_0 > 0$ and all rates $p_k \ge 0$. -/
theorem pathWeightRaw_nonneg {N : ℕ} (G : DCGraph N) {p : Fin N → ℝ} (hN : 0 < N)
    (hp0 : 0 < p ⟨0, hN⟩) (hp : ∀ k, 0 ≤ p k) (i j : Fin N) :
    0 ≤ pathWeightRaw G p i j :=
  Finset.sum_nonneg fun π _ ↦ chainWeightRaw_nonneg G hN hp0 hp π.verts

/-- Nonnegativity of `pathWeight` on `ParamSpace N`. -/
theorem pathWeight_nonneg {N : ℕ} (G : DCGraph N) (w : ParamSpace N) (i j : Fin N) :
    0 ≤ pathWeight G w i j :=
  pathWeightRaw_nonneg G (Nat.zero_lt_of_lt i.isLt) (w.rate_pos _) (fun k ↦ (w.rate_pos k).le) i j

/-- First-step decomposition of `pathWeightRaw` over outgoing edges from `i` when `i < j`. -/
theorem pathWeightRaw_eq_sum_adj {N : ℕ} (G : DCGraph N) (p : Fin N → ℝ) {i j : Fin N}
    (hij : i < j) :
    pathWeightRaw G p i j =
      ∑ h : Fin N with G.adj i h, edgeWeightRaw G p i h * pathWeightRaw G p h j := by
  have hbij : Function.Bijective
      (fun s : Σ h : { h : Fin N // G.adj i h }, DirectedPath G h.val j ↦
        DirectedPath.cons s.1.property s.2) := by
    refine ⟨fun ⟨⟨h₁, hh₁⟩, π₁⟩ ⟨⟨h₂, hh₂⟩, π₂⟩ heq ↦ ?_, fun π ↦ ?_⟩
    · have hv : i :: π₁.verts = i :: π₂.verts := congrArg DirectedPath.verts heq
      have hverts : π₁.verts = π₂.verts := List.cons.inj hv |>.2
      have hh : h₁ = h₂ := by
        have h1 : π₁.verts.head π₁.ne_nil = h₁ := π₁.head_eq
        have h2 : π₂.verts.head π₂.ne_nil = h₂ := π₂.head_eq
        rw [← h1, ← h2]
        simp [hverts]
      subst hh
      exact Sigma.ext rfl (heq_of_eq (DirectedPath.ext hverts))
    · rcases π with ⟨_ | ⟨u, _ | ⟨v, tail⟩⟩, hne, hhead, hlast, hchain⟩
      · exact absurd rfl hne
      · have hu : u = i := hhead
        have hj : u = j := hlast
        exact absurd (hu.symm.trans hj) hij.ne
      · have hu : u = i := hhead
        subst hu
        rcases List.isChain_cons_cons.mp hchain with ⟨hadj, hchain'⟩
        have hlast' : (v :: tail).getLast (List.cons_ne_nil v tail) = j := by
          simpa only [List.getLast_cons (List.cons_ne_nil v tail)] using hlast
        exact ⟨⟨⟨v, hadj⟩, ⟨v :: tail, List.cons_ne_nil v tail, rfl, hlast', hchain'⟩⟩, rfl⟩
  have hsum := Fintype.sum_bijective
    (fun s : Σ h : { h : Fin N // G.adj i h }, DirectedPath G h.val j ↦
      DirectedPath.cons s.1.property s.2)
    hbij
    (fun s ↦ edgeWeightRaw G p i s.1.val * s.2.weightRaw p)
    (fun π ↦ π.weightRaw p)
    (fun s ↦ (DirectedPath.weightRaw_cons s.1.property s.2 p).symm)
  rw [pathWeightRaw_def, ← hsum, Fintype.sum_sigma]
  simp only [← Finset.mul_sum, ← pathWeightRaw_def]
  exact (Finset.sum_subtype (p := fun h : Fin N ↦ G.adj i h)
    (Finset.univ.filter fun h ↦ G.adj i h) (fun _ ↦ by simp)
    (fun h ↦ edgeWeightRaw G p i h * pathWeightRaw G p h j)).symm

/-- First-step decomposition of `pathWeightRaw` over all `h > i` when `i < j`. -/
theorem pathWeightRaw_eq_sum_lt {N : ℕ} (G : DCGraph N) (p : Fin N → ℝ) {i j : Fin N}
    (hij : i < j) :
    pathWeightRaw G p i j =
      ∑ h : Fin N with i < h, edgeWeightRaw G p i h * pathWeightRaw G p h j := by
  rw [pathWeightRaw_eq_sum_adj G p hij]
  refine Finset.sum_subset (fun h hh ↦ ?_) (fun h _ hh ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    exact G.adj_lt hh
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    rw [edgeWeightRaw_of_not_adj p hh, zero_mul]

/-- First-step decomposition of `pathWeightRaw` over `i < h ≤ min j (G.rightEnd i)` when `i < j`. -/
theorem pathWeightRaw_eq_sum_min_rightEnd {N : ℕ} (G : DCGraph N) (p : Fin N → ℝ) {i j : Fin N}
    (hij : i < j) :
    pathWeightRaw G p i j =
      ∑ h : Fin N with i < h ∧ h ≤ min j (G.rightEnd i),
        edgeWeightRaw G p i h * pathWeightRaw G p h j := by
  rw [pathWeightRaw_eq_sum_adj G p hij]
  symm
  refine Finset.sum_subset (fun h hh ↦ ?_) (fun h hh hnot ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_min_iff] at hh ⊢
    exact DCGraph.adj_iff_lt_and_le_rightEnd.mpr ⟨hh.1, hh.2.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_min_iff] at hh hnot
    have hadj := DCGraph.adj_iff_lt_and_le_rightEnd.mp hh
    have hgt : j < h := lt_of_not_ge fun hle ↦ hnot ⟨hadj.1, hle, hadj.2⟩
    rw [pathWeightRaw_of_gt G p hgt, mul_zero]

/-- First-step decomposition of `pathWeight` on `ParamSpace N` when `i < j`. -/
theorem pathWeight_eq_sum_min_rightEnd {N : ℕ} (G : DCGraph N) (w : ParamSpace N) {i j : Fin N}
    (hij : i < j) :
    pathWeight G w i j =
      ∑ h : Fin N with i < h ∧ h ≤ min j (G.rightEnd i),
        edgeWeight G w i h * pathWeight G w h j :=
  pathWeightRaw_eq_sum_min_rightEnd G w.rate hij

/-- When `G.prevRightEnd i = G.rightEnd i`, `pathWeightRaw G p i j = 0` for all `j > i`. -/
theorem pathWeightRaw_eq_zero_of_prevRightEnd_eq_rightEnd {N : ℕ} {G : DCGraph N}
    (p : Fin N → ℝ) {i j : Fin N} (h : G.prevRightEnd i = G.rightEnd i) (hij : i < j) :
    pathWeightRaw G p i j = 0 := by
  rw [pathWeightRaw_eq_sum_lt G p hij]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [edgeWeightRaw_eq_zero_of_prevRightEnd_eq_rightEnd p h k, zero_mul]

private lemma continuousOn_chainWeightRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) :
    ∀ l : List (Fin N), ContinuousOn (fun p : Fin N → ℝ ↦ chainWeightRaw G p l)
      {p | 0 < p ⟨0, hN⟩ ∧ ∀ k, 0 ≤ p k}
  | [] => continuousOn_const
  | [_] => continuousOn_const
  | u :: v :: rest =>
    (continuousOn_edgeWeightRaw G hN u v).mul (continuousOn_chainWeightRaw G hN (v :: rest))

/-- Continuity of `pathWeightRaw` on
$\{p \in \mathbb{R}^N \mid p_0 > 0 \land \forall k, p_k \ge 0\}$. -/
theorem continuousOn_pathWeightRaw {N : ℕ} (G : DCGraph N) (hN : 0 < N) (i j : Fin N) :
    ContinuousOn (fun p : Fin N → ℝ ↦ pathWeightRaw G p i j)
      {p | 0 < p ⟨0, hN⟩ ∧ ∀ k, 0 ≤ p k} :=
  continuousOn_finsetSum _ fun π _ ↦ continuousOn_chainWeightRaw G hN π.verts

/-- Continuity of `pathWeight` on `ParamSpace N`. -/
theorem continuous_pathWeight {N : ℕ} (G : DCGraph N) (i j : Fin N) :
    Continuous (fun w : ParamSpace N ↦ pathWeight G w i j) := by
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  exact (continuousOn_pathWeightRaw G hN i j).comp_continuous ParamSpace.continuous_rate
    fun w ↦ ⟨w.rate_pos ⟨0, hN⟩, fun k ↦ (w.rate_pos k).le⟩

/-- Equality of initial components implies equality of `firstFixedRightEnd`. -/
theorem firstFixedRightEnd_eq_of_zeroComponent_eq {N : ℕ} {G₁ G₂ : DCGraph N} (hN : 0 < N)
    (hcomp : G₁.zeroComponent hN = G₂.zeroComponent hN) :
    G₁.firstFixedRightEnd hN = G₂.firstFixedRightEnd hN := by
  have hreach : ∀ j : Fin N,
      j ≤ G₁.firstFixedRightEnd hN ↔ j ≤ G₂.firstFixedRightEnd hN := fun j ↦ by
    rw [← G₁.reachable_zero_iff_le_firstFixedRightEnd hN,
      ← G₂.reachable_zero_iff_le_firstFixedRightEnd hN,
      ← G₁.mem_zeroComponent_fst hN, ← G₂.mem_zeroComponent_fst hN, hcomp]
  exact le_antisymm ((hreach _).mp le_rfl) ((hreach _).mpr le_rfl)

/-- Equality of initial components implies equality of `rightEnd` on vertices reachable from `0`. -/
theorem rightEnd_eq_of_zeroComponent_eq {N : ℕ} {G₁ G₂ : DCGraph N} (hN : 0 < N)
    (hcomp : G₁.zeroComponent hN = G₂.zeroComponent hN) {k : Fin N}
    (hk : G₁.toSimpleGraph.Reachable ⟨0, hN⟩ k) :
    G₁.rightEnd k = G₂.rightEnd k := by
  have hk₂ : G₂.toSimpleGraph.Reachable ⟨0, hN⟩ k := by
    rwa [← G₂.mem_zeroComponent_fst hN, ← hcomp, G₁.mem_zeroComponent_fst hN]
  have hadj_iff : ∀ j : Fin N, G₁.adj k j ↔ G₂.adj k j := fun j ↦ by
    by_cases hlt : k < j
    · rw [← DCGraph.mk'_mem_edges_iff hlt, ← DCGraph.mk'_mem_edges_iff hlt]
      have hm : DirectedEdge.mk' k j hlt ∈ (G₁.zeroComponent hN).2 ↔
          DirectedEdge.mk' k j hlt ∈ (G₂.zeroComponent hN).2 := by rw [hcomp]
      rw [G₁.mem_zeroComponent_snd hN, G₂.mem_zeroComponent_snd hN, DirectedEdge.src_mk'] at hm
      exact ⟨fun h₁ ↦ (hm.mp ⟨h₁, hk⟩).1, fun h₂ ↦ (hm.mpr ⟨h₂, hk₂⟩).1⟩
    · simp [DCGraph.not_adj_of_ge (not_lt.mp hlt)]
  refine le_antisymm ?_ ?_
  · rcases G₁.rightEnd_eq_or_adj k with heq | hadj
    · rw [heq]; exact G₂.le_rightEnd k
    · exact (DCGraph.adj_iff_lt_and_le_rightEnd.mp ((hadj_iff _).mp hadj)).2
  · rcases G₂.rightEnd_eq_or_adj k with heq | hadj
    · rw [heq]; exact G₁.le_rightEnd k
    · exact (DCGraph.adj_iff_lt_and_le_rightEnd.mp ((hadj_iff _).mpr hadj)).2

/-- Equality of initial components implies equality of `prevRightEnd` on vertices reachable from
`0`. -/
theorem prevRightEnd_eq_of_zeroComponent_eq {N : ℕ} {G₁ G₂ : DCGraph N} (hN : 0 < N)
    (hcomp : G₁.zeroComponent hN = G₂.zeroComponent hN) {k : Fin N}
    (hk : G₁.toSimpleGraph.Reachable ⟨0, hN⟩ k) :
    G₁.prevRightEnd k = G₂.prevRightEnd k := by
  rw [DCGraph.prevRightEnd_def, DCGraph.prevRightEnd_def]
  split_ifs with h0
  · rfl
  · refine rightEnd_eq_of_zeroComponent_eq hN hcomp ?_
    rw [G₁.reachable_zero_iff_le_firstFixedRightEnd hN] at hk ⊢
    exact (Fin.le_def.mpr (by dsimp; omega)).trans hk

private lemma pathWeightRaw_eq_zero_of_le_firstFixed_lt {N : ℕ} (G : DCGraph N) (hN : 0 < N)
    (p : Fin N → ℝ) :
    ∀ (d : ℕ) {i j : Fin N}, (G.firstFixedRightEnd hN).val - i.val ≤ d →
      i ≤ G.firstFixedRightEnd hN → G.firstFixedRightEnd hN < j →
      pathWeightRaw G p i j = 0
  | 0, i, j, hd, hi, hj => by
    have heq : i = G.firstFixedRightEnd hN :=
      Fin.ext (le_antisymm (Fin.le_def.mp hi) (by omega))
    subst heq
    rw [pathWeightRaw_eq_sum_adj G p hj]
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    have hle := (DCGraph.adj_iff_lt_and_le_rightEnd.mp hh).2
    rw [G.rightEnd_firstFixedRightEnd hN] at hle
    exact absurd ((G.adj_lt hh).trans_le hle) (lt_irrefl _)
  | d + 1, i, j, hd, hi, hj => by
    rw [pathWeightRaw_eq_sum_adj G p (hi.trans_lt hj)]
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    have hh_le : h ≤ G.firstFixedRightEnd hN :=
      (DCGraph.adj_iff_lt_and_le_rightEnd.mp hh).2.trans
        ((G.rightEnd_mono hi).trans_eq (G.rightEnd_firstFixedRightEnd hN))
    have hlt := Fin.lt_def.mp (G.adj_lt hh)
    rw [pathWeightRaw_eq_zero_of_le_firstFixed_lt G hN p d (by omega) hh_le hj, mul_zero]

/-- If vertex `j` is not reachable from `0`, then `pathWeightRaw G p ⟨0, hN⟩ j = 0`. -/
theorem pathWeightRaw_zero_of_not_reachable {N : ℕ} (G : DCGraph N) (hN : 0 < N)
    (p : Fin N → ℝ) {j : Fin N} (hj : ¬ G.toSimpleGraph.Reachable ⟨0, hN⟩ j) :
    pathWeightRaw G p ⟨0, hN⟩ j = 0 := by
  rw [G.reachable_zero_iff_le_firstFixedRightEnd hN, not_le] at hj
  exact pathWeightRaw_eq_zero_of_le_firstFixed_lt G hN p (G.firstFixedRightEnd hN).val le_rfl
    (Fin.le_def.mpr (Nat.zero_le _)) hj

/-- If vertex `j` is not reachable from `0`, then `pathWeight G w ⟨0, hN⟩ j = 0`. -/
theorem pathWeight_zero_of_not_reachable {N : ℕ} (G : DCGraph N) (hN : 0 < N)
    (w : ParamSpace N) {j : Fin N} (hj : ¬ G.toSimpleGraph.Reachable ⟨0, hN⟩ j) :
    pathWeight G w ⟨0, hN⟩ j = 0 :=
  pathWeightRaw_zero_of_not_reachable G hN w.rate hj

private lemma pathWeightRaw_congr_of_zeroComponent_eq_le {N : ℕ} {G₁ G₂ : DCGraph N}
    (hN : 0 < N) (hcomp : G₁.zeroComponent hN = G₂.zeroComponent hN) (p : Fin N → ℝ) :
    ∀ (d : ℕ) {i j : Fin N}, j.val - i.val ≤ d → j ≤ G₁.firstFixedRightEnd hN →
      pathWeightRaw G₁ p i j = pathWeightRaw G₂ p i j
  | d, i, j, hd, hj => by
    rcases lt_trichotomy i j with hij | rfl | hji
    · cases d with
      | zero => have := Fin.lt_def.mp hij; omega
      | succ d' =>
        have hi_reach : G₁.toSimpleGraph.Reachable ⟨0, hN⟩ i :=
          (G₁.reachable_zero_iff_le_firstFixedRightEnd hN i).mpr (hij.le.trans hj)
        have hre := rightEnd_eq_of_zeroComponent_eq hN hcomp hi_reach
        have hpre := prevRightEnd_eq_of_zeroComponent_eq hN hcomp hi_reach
        rw [pathWeightRaw_eq_sum_min_rightEnd G₁ p hij,
          pathWeightRaw_eq_sum_min_rightEnd G₂ p hij, hre]
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_min_iff] at hh
        have hadj₁ : G₁.adj i h := DCGraph.adj_iff_lt_and_le_rightEnd.mpr ⟨hh.1, hre ▸ hh.2.2⟩
        have hadj₂ : G₂.adj i h := DCGraph.adj_iff_lt_and_le_rightEnd.mpr ⟨hh.1, hh.2.2⟩
        have hew : edgeWeightRaw G₁ p i h = edgeWeightRaw G₂ p i h := by
          rw [edgeWeightRaw_of_adj p hadj₁, edgeWeightRaw_of_adj p hadj₂, hre, hpre]
        have hlt := Fin.lt_def.mp hh.1
        rw [hew, pathWeightRaw_congr_of_zeroComponent_eq_le hN hcomp p d' (by omega) hj]
    · simp
    · rw [pathWeightRaw_of_gt G₁ p hji, pathWeightRaw_of_gt G₂ p hji]

/-- Graphs sharing the same initial component of vertex `0` have identical `pathWeightRaw` from
`0` to every vertex `j`. -/
theorem pathWeightRaw_zero_congr_of_zeroComponent_eq {N : ℕ} {G₁ G₂ : DCGraph N} (hN : 0 < N)
    (hcomp : G₁.zeroComponent hN = G₂.zeroComponent hN) (p : Fin N → ℝ) (j : Fin N) :
    pathWeightRaw G₁ p ⟨0, hN⟩ j = pathWeightRaw G₂ p ⟨0, hN⟩ j := by
  by_cases hj : G₁.toSimpleGraph.Reachable ⟨0, hN⟩ j
  · exact pathWeightRaw_congr_of_zeroComponent_eq_le hN hcomp p j.val (Nat.sub_le _ _)
      ((G₁.reachable_zero_iff_le_firstFixedRightEnd hN j).mp hj)
  · have hj₂ : ¬ G₂.toSimpleGraph.Reachable ⟨0, hN⟩ j := by
      rwa [← G₂.mem_zeroComponent_fst hN, ← hcomp, G₁.mem_zeroComponent_fst hN]
    rw [pathWeightRaw_zero_of_not_reachable G₁ hN p hj,
      pathWeightRaw_zero_of_not_reachable G₂ hN p hj₂]

/-- Graphs sharing the same initial component of vertex `0` have identical `pathWeight` from `0`. -/
theorem pathWeight_zero_congr_of_zeroComponent_eq {N : ℕ} {G₁ G₂ : DCGraph N} (hN : 0 < N)
    (hcomp : G₁.zeroComponent hN = G₂.zeroComponent hN) (w : ParamSpace N) (j : Fin N) :
    pathWeight G₁ w ⟨0, hN⟩ j = pathWeight G₂ w ⟨0, hN⟩ j :=
  pathWeightRaw_zero_congr_of_zeroComponent_eq hN hcomp w.rate j

private lemma pathWeightRaw_castSucc_last_aux {N : ℕ} (G : DCGraph (N + 1))
    {p : Fin (N + 1) → ℝ} (hp_last : p (Fin.last N) = 0) :
    ∀ (d : ℕ) (i : Fin N), N - i.val ≤ d → pathWeightRaw G p i.castSucc (Fin.last N) = 0
  | d, i, hd => by
    rw [pathWeightRaw_eq_sum_lt G p (Fin.castSucc_lt_last i)]
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    exact Fin.lastCases (motive := fun x ↦ i.castSucc < x →
        edgeWeightRaw G p i.castSucc x * pathWeightRaw G p x (Fin.last N) = 0)
      (fun _ ↦ by rw [edgeWeightRaw_castSucc_last_of_last_eq_zero G hp_last i, zero_mul])
      (fun k hk ↦ by
        cases d with
        | zero =>
          have hi := i.isLt
          have hlt := Fin.lt_def.mp (Fin.castSucc_lt_castSucc_iff.mp hk)
          omega
        | succ d' =>
          have hlt := Fin.lt_def.mp (Fin.castSucc_lt_castSucc_iff.mp hk)
          rw [pathWeightRaw_castSucc_last_aux G hp_last d' k (by omega), mul_zero]) h hh

/-- Vanishing of `pathWeightRaw` into `Fin.last N` when $p_{N+1} = 0$. -/
theorem pathWeightRaw_castSucc_last_of_last_eq_zero {N : ℕ} (G : DCGraph (N + 1))
    {p : Fin (N + 1) → ℝ} (hp_last : p (Fin.last N) = 0) (i : Fin N) :
    pathWeightRaw G p i.castSucc (Fin.last N) = 0 :=
  pathWeightRaw_castSucc_last_aux G hp_last (N - i.val) i le_rfl

private lemma pathWeightRaw_castSucc_aux {N : ℕ} (G : DCGraph (N + 1))
    {p : Fin (N + 1) → ℝ} (hp_last : p (Fin.last N) = 0) :
    ∀ (d : ℕ) (i j : Fin N), j.val - i.val ≤ d →
      pathWeightRaw G p i.castSucc j.castSucc = pathWeightRaw G.restrictInit (initVec p) i j
  | d, i, j, hd => by
    rcases lt_trichotomy i j with hij | rfl | hji
    · cases d with
      | zero => have := Fin.lt_def.mp hij; omega
      | succ d' =>
        rw [pathWeightRaw_eq_sum_lt G p (Fin.castSucc_lt_castSucc_iff.mpr hij),
          pathWeightRaw_eq_sum_lt G.restrictInit (initVec p) hij, Finset.sum_filter,
          Finset.sum_filter, Fin.sum_univ_castSucc]
        simp only [Fin.castSucc_lt_last, ↓reduceIte,
          pathWeightRaw_of_gt G p (Fin.castSucc_lt_last j), mul_zero, add_zero,
          Fin.castSucc_lt_castSucc_iff]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hik
        · rcases lt_or_ge j k with hjk | hkj
          · rw [pathWeightRaw_of_gt G p (Fin.castSucc_lt_castSucc_iff.mpr hjk),
              pathWeightRaw_of_gt G.restrictInit (initVec p) hjk, mul_zero, mul_zero]
          · have hlt := Fin.lt_def.mp hik
            rw [edgeWeightRaw_castSucc_of_last_eq_zero G hp_last i k,
              pathWeightRaw_castSucc_aux G hp_last d' k j (by omega)]
        · rfl
    · simp
    · rw [pathWeightRaw_of_gt G p (Fin.castSucc_lt_castSucc_iff.mpr hji),
        pathWeightRaw_of_gt G.restrictInit (initVec p) hji]

/-- Truncation of `pathWeightRaw` on the first $N$ vertices when $p_{N+1} = 0$. -/
theorem pathWeightRaw_castSucc_of_last_eq_zero {N : ℕ} (G : DCGraph (N + 1))
    {p : Fin (N + 1) → ℝ} (hp_last : p (Fin.last N) = 0) (i j : Fin N) :
    pathWeightRaw G p i.castSucc j.castSucc = pathWeightRaw G.restrictInit (initVec p) i j :=
  pathWeightRaw_castSucc_aux G hp_last (j.val - i.val) i j le_rfl

/-! #### Special graph path weights (`empty`, `complete`, `line`) -/

@[simp, grind =]
theorem pathWeightRaw_empty {N : ℕ} (p : Fin N → ℝ) (i j : Fin N) :
    pathWeightRaw (DCGraph.empty N) p i j = if i = j then 1 else 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ite_eq_right hij.ne, pathWeightRaw_eq_sum_lt (DCGraph.empty N) p hij]
    simp
  · simp
  · rw [ite_eq_right hji.ne', pathWeightRaw_of_gt (DCGraph.empty N) p hji]

@[simp, grind =]
theorem pathWeight_empty {N : ℕ} (w : ParamSpace N) (i j : Fin N) :
    pathWeight (DCGraph.empty N) w i j = if i = j then 1 else 0 :=
  pathWeightRaw_empty w.rate i j

/-- Closed-form raw path weight on `DCGraph.complete N` for `i < j`:
$\Gamma^{(K_N)}_{i,j} = \mathbf{1}_{i = 0} (q_{N - 1} - q_{j - 1}) / q_0$. -/
theorem pathWeightRaw_complete_of_lt {N : ℕ} (p : Fin N → ℝ) {i j : Fin N} (hij : i < j) :
    pathWeightRaw (DCGraph.complete N) p i j =
      if i.val = 0 then
        (cumRate p ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ -
          prefixRate p j.val) / cumRate p ⟨0, Nat.zero_lt_of_lt i.isLt⟩
      else 0 := by
  by_cases hi0 : i.val = 0
  · rw [ite_eq_left hi0, pathWeightRaw_eq_sum_lt (DCGraph.complete N) p hij]
    have hsingle : ∀ h ∈ Finset.univ.filter (fun h : Fin N ↦ i < h), h ≠ j →
        edgeWeightRaw (DCGraph.complete N) p i h *
          pathWeightRaw (DCGraph.complete N) p h j = 0 := by
      intro h hh hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hh0 : h.val ≠ 0 := by have := Fin.lt_def.mp hh; omega
        have hpre : (DCGraph.complete N).prevRightEnd h =
            (DCGraph.complete N).rightEnd h := by
          rw [DCGraph.prevRightEnd_def, dite_eq_right hh0, DCGraph.rightEnd_complete,
            DCGraph.rightEnd_complete]
        rw [pathWeightRaw_eq_zero_of_prevRightEnd_eq_rightEnd p hpre hlt, mul_zero]
      · rw [pathWeightRaw_of_gt (DCGraph.complete N) p hgt, mul_zero]
    rw [Finset.sum_eq_single j (fun h hh hne ↦ hsingle h hh hne)
        (fun hj ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩) hj),
      pathWeightRaw_self, mul_one, edgeWeightRaw_complete, ite_eq_left ⟨hi0, hij⟩]
  · rw [ite_eq_right hi0]
    have hpre : (DCGraph.complete N).prevRightEnd i = (DCGraph.complete N).rightEnd i := by
      rw [DCGraph.prevRightEnd_def, dite_eq_right hi0, DCGraph.rightEnd_complete,
        DCGraph.rightEnd_complete]
    exact pathWeightRaw_eq_zero_of_prevRightEnd_eq_rightEnd p hpre hij

/-- Closed-form path weight on `DCGraph.complete N` for $w \in P^{2N}$ and `i < j`. -/
theorem pathWeight_complete_of_lt {N : ℕ} (w : ParamSpace N) {i j : Fin N} (hij : i < j) :
    pathWeight (DCGraph.complete N) w i j =
      if i.val = 0 then
        (w.cum ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ -
          w.pref j.val) / w.cum ⟨0, Nat.zero_lt_of_lt i.isLt⟩
      else 0 := by
  rw [pathWeight_def, pathWeightRaw_complete_of_lt w.rate hij, w.cumRate_rate, w.prefixRate_rate]

private lemma pathWeightRaw_line_aux {N : ℕ} (p : Fin N → ℝ) :
    ∀ (d : ℕ) {i j : Fin N}, j.val - i.val ≤ d → i ≤ j →
      pathWeightRaw (DCGraph.line N) p i j =
        (∏ k : Fin N with i < k ∧ k ≤ j, p k) /
          ∏ h : Fin N with i ≤ h ∧ h < j, cumRate p h
  | d, i, j, hd, hij => by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · have hk_empty : (Finset.univ.filter fun k : Fin N ↦ i < k ∧ k ≤ i) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun ⟨h1, h2⟩ ↦ (h1.trans_le h2).false
      have hh_empty : (Finset.univ.filter fun h : Fin N ↦ i ≤ h ∧ h < i) = ∅ := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun ⟨h1, h2⟩ ↦ (h1.trans_lt h2).false
      simp only [pathWeightRaw_self, hk_empty, hh_empty, Finset.prod_empty, div_one]
    · cases d with
      | zero => have := Fin.lt_def.mp hlt; omega
      | succ d' =>
        let i' : Fin N := ⟨i.val + 1, by have := Fin.lt_def.mp hlt; have := j.isLt; omega⟩
        have hi'_le : i' ≤ j := Fin.le_def.mpr (by have := Fin.lt_def.mp hlt; dsimp [i']; omega)
        have hadj_set : (Finset.univ.filter fun h : Fin N ↦ (DCGraph.line N).adj i h) = {i'} := by
          ext h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, DCGraph.adj_line,
            Finset.mem_singleton, Fin.ext_iff, i']
        have hk_ins : (Finset.univ.filter fun k : Fin N ↦ i < k ∧ k ≤ j) =
            insert i' (Finset.univ.filter fun k : Fin N ↦ i' < k ∧ k ≤ j) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.lt_def, Fin.le_def, Fin.ext_iff, i']
          have := Fin.le_def.mp hi'_le; omega
        have hk_not : i' ∉ Finset.univ.filter (fun k : Fin N ↦ i' < k ∧ k ≤ j) := by simp
        have hh_ins : (Finset.univ.filter fun h : Fin N ↦ i ≤ h ∧ h < j) =
            insert i (Finset.univ.filter fun h : Fin N ↦ i' ≤ h ∧ h < j) := by
          ext h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.lt_def, Fin.le_def, Fin.ext_iff, i']
          have := Fin.lt_def.mp hlt; omega
        have hh_not : i ∉ Finset.univ.filter (fun h : Fin N ↦ i' ≤ h ∧ h < j) := by
          simp [Fin.le_def, i']
        rw [pathWeightRaw_eq_sum_adj (DCGraph.line N) p hlt, hadj_set, Finset.sum_singleton,
          edgeWeightRaw_line, ite_eq_left (by dsimp [i']),
          pathWeightRaw_line_aux p d' (by dsimp [i']; omega) hi'_le,
          div_mul_div_comm, hk_ins, Finset.prod_insert hk_not,
          hh_ins, Finset.prod_insert hh_not]

/-- Closed-form raw path weight on `DCGraph.line N` for `i ≤ j`:
$\Gamma^{(L_N)}_{i,j} = (\prod_{i < k \le j} p_k) / (\prod_{i \le h < j} q_h)$. -/
theorem pathWeightRaw_line_of_le {N : ℕ} (p : Fin N → ℝ) {i j : Fin N} (hij : i ≤ j) :
    pathWeightRaw (DCGraph.line N) p i j =
      (∏ k : Fin N with i < k ∧ k ≤ j, p k) /
        ∏ h : Fin N with i ≤ h ∧ h < j, cumRate p h :=
  pathWeightRaw_line_aux p (j.val - i.val) le_rfl hij

/-- Closed-form path weight on `DCGraph.line N` for $w \in P^{2N}$ and `i ≤ j`:
$\Gamma^{(L_N)}_{i,j} = (\prod_{i < k \le j} p_k) / (\prod_{i \le h < j} q_h)
= \prod_{i < k \le j} (p_k / q_{k - 1})$. -/
theorem pathWeight_line_of_le {N : ℕ} (w : ParamSpace N) {i j : Fin N} (hij : i ≤ j) :
    pathWeight (DCGraph.line N) w i j =
      (∏ k : Fin N with i < k ∧ k ≤ j, w.rate k) /
        ∏ h : Fin N with i ≤ h ∧ h < j, w.cum h := by
  rw [pathWeight_def, pathWeightRaw_line_of_le w.rate hij, w.cumRate_rate]

end DirectedPaths

end Papers.arxiv_2504_00301

end
