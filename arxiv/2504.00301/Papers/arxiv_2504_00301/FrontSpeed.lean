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

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.Basic
public import Papers.arxiv_2504_00301.ContractionMap
public import Papers.arxiv_2504_00301.LinearSystem

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Sequences
import Papers.arxiv_2504_00301.BoundaryWeights

/-!
# Front Speed Formula, Parameter Continuity, Boundary Limits, and Non-Empty Interiors

This module formalizes Subsections 4.1 and 4.3, Theorems 1.3, 4.4, and 4.9, and Open Question 1.4
(`main.tex` lines 221–235, 852–906, 934–940, 1018–1159) of `arXiv:2504.00301` under standard Lean
axioms:

1. **Stationary DC graph and parameter-space partition**: `stationaryDCGraph`
   ($\mathrm{Gr}(\underline{a}, \underline{p})$), `chiPos`
   ($\chi_i$), `chiPosZero` ($\chi_0 = a_1$), Lemma 4.2
   (`w_loc_lt_chiPos_iff_adj`), `paramRegion` ($P_G$),
   disjointness and covering of `ParamSpace N`, and step-time coordinates `zParam` ($z_i$)
   solving the linear system $\mathcal{S}^{(G)}$ on $P_G$.
2. **Front speed formula**: `zParam_eq_zFormula_of_mem_paramRegion`,
   `inv_zParam_zero_eq_of_mem_paramRegion`, and `inv_stationaryInv_zero_eq_of_mem_paramRegion`.
3. **Continuity, $p_N \to 0$ boundary limit, non-empty interiors, and Problem 1.4**:
   `continuous_zParam`, `continuous_stationaryInv_loc`, `continuous_stationaryTraj_param`, and
   `continuous_chiPos`, $p_N \to 0$ convergence
   (`tendsto_zParam_castSucc_of_last_eq_zero`, `tendsto_zParam_last_of_last_eq_zero`,
   `tendsto_stationaryTraj_of_last_eq_zero`, `tendsto_chiPos_castSucc_of_last_eq_zero`),
   `nonempty_interior_paramRegion`, and connectedness/simple-connectedness predicates
   `IsConnectedParamRegionProblem` and `IsSimplyConnectedParamRegionProblem` (Open Question 1.4).

## Main declarations

- `Papers.arxiv_2504_00301.stationaryDCGraph`, `Papers.arxiv_2504_00301.chiPos`,
  `Papers.arxiv_2504_00301.chiPosZero`, `Papers.arxiv_2504_00301.w_loc_lt_chiPos_iff_adj`
- `Papers.arxiv_2504_00301.paramRegion`, `Papers.arxiv_2504_00301.pairwiseDisjoint_paramRegion`,
  `Papers.arxiv_2504_00301.iUnion_paramRegion_eq_univ`
- `Papers.arxiv_2504_00301.zParam`, `Papers.arxiv_2504_00301.adj_stationaryDCGraph_iff_zParam`,
  `Papers.arxiv_2504_00301.isLinearSystemSol_zParam`
- `Papers.arxiv_2504_00301.zParam_eq_zFormula_of_mem_paramRegion`,
  `Papers.arxiv_2504_00301.inv_zParam_zero_eq_of_mem_paramRegion`,
  `Papers.arxiv_2504_00301.inv_stationaryInv_zero_eq_of_mem_paramRegion`
- `Papers.arxiv_2504_00301.continuous_zParam`,
  `Papers.arxiv_2504_00301.continuous_stationaryInv_loc`,
  `Papers.arxiv_2504_00301.continuous_stationaryTraj_param`,
  `Papers.arxiv_2504_00301.continuous_chiPos`
- `Papers.arxiv_2504_00301.tendsto_zParam_castSucc_of_last_eq_zero`,
  `Papers.arxiv_2504_00301.tendsto_zParam_last_of_last_eq_zero`,
  `Papers.arxiv_2504_00301.tendsto_stationaryTraj_of_last_eq_zero`,
  `Papers.arxiv_2504_00301.tendsto_chiPos_castSucc_of_last_eq_zero`
- `Papers.arxiv_2504_00301.nonempty_interior_paramRegion`
- `Papers.arxiv_2504_00301.IsConnectedParamRegionProblem`,
  `Papers.arxiv_2504_00301.IsSimplyConnectedParamRegionProblem`

## Source correspondence

- `main.tex`:
  - `\label{eq:positivepartpositive}`,
    `\label{subsec:formulaMatrices}` (lines 852–890): `stationaryDCGraph`, `chiPos`, `chiPosZero`,
    `w_loc_lt_chiPos_iff_adj`, `paramRegion`, `pairwiseDisjoint_paramRegion`,
    `iUnion_paramRegion_eq_univ`.
  - `\label{eq:definitionOfZi}`, `\label{eq:edgeGrapz}` (lines 897–916): `zParam`,
    `adj_stationaryDCGraph_iff_zParam`, `isLinearSystemSol_zParam`.
  - `\label{theorem:formulaSpeed}`, `\label{eq:mainspeed}`
    (lines 221–228, 934–940): `zParam_eq_zFormula_of_mem_paramRegion`,
    `inv_zParam_zero_eq_of_mem_paramRegion`, `inv_stationaryInv_zero_eq_of_mem_paramRegion`.
  - `\label{proposition:continuityInParameters}` (lines 1028–1047): `continuous_zParam`,
    `continuous_stationaryInv_loc`, `continuous_stationaryTraj_param`, `continuous_chiPos`.
  - `\label{lemma:continuityInParameterPN}` (lines 1051–1093):
    `tendsto_zParam_castSucc_of_last_eq_zero`, `tendsto_zParam_last_of_last_eq_zero`,
    `tendsto_stationaryTraj_of_last_eq_zero`, `tendsto_chiPos_castSucc_of_last_eq_zero`.
  - `\label{theorem:nonemptiness}` (lines 1022–1024, 1095–1158): `nonempty_interior_paramRegion`.
  - Open Question (`main.tex` lines 233–235): `IsConnectedParamRegionProblem`,
    `IsSimplyConnectedParamRegionProblem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00301

open Filter Function Set Topology

/-! ### 1. Stationary DC graph, $\chi_i$, parameter regions $P_G$, and coordinates $z_i$ -/

section StationaryGraphAndRegions

/-- The downward closed graph $\mathrm{Gr}(\underline{a}, \underline{p}) \in \mathrm{DC}_N$
attached to the stationary arrival times of $w \in P^{2N}$ ($0 < N$), having directed edge
$(i, j)$ ($i < j$) whenever $\widetilde{t}_\infty(a_j) - \widetilde{t}_\infty(a_1) <
\widetilde{t}_\infty(a_i)$. -/
noncomputable def stationaryDCGraph {N : ℕ} (w : ParamSpace N) (hN : 0 < N) : DCGraph N where
  edges := by
    classical
    exact Finset.univ.filter fun e : DirectedEdge N ↦
      stationaryInv w hN (w.loc e.dst) - stationaryInv w hN (w.loc ⟨0, hN⟩) <
        stationaryInv w hN (w.loc e.src)
  lower' e e' hle he := by
    classical
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [DirectedEdge.le_iff] at hle
    have hmono := monotone_stationaryInv w hN
    linarith [hmono (w.loc_strictMono.monotone hle.1), hmono (w.loc_strictMono.monotone hle.2)]

/-- Definitional edge-set formula for `stationaryDCGraph`. -/
theorem stationaryDCGraph_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    (stationaryDCGraph w hN).edges = by
      classical
      exact Finset.univ.filter fun e : DirectedEdge N ↦
        stationaryInv w hN (w.loc e.dst) - stationaryInv w hN (w.loc ⟨0, hN⟩) <
          stationaryInv w hN (w.loc e.src) := by rfl

/-- Membership of a directed edge in `stationaryDCGraph w hN`. -/
@[simp, grind =]
theorem mem_edges_stationaryDCGraph {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {e : DirectedEdge N} :
    e ∈ (stationaryDCGraph w hN).edges ↔
      stationaryInv w hN (w.loc e.dst) - stationaryInv w hN (w.loc ⟨0, hN⟩) <
        stationaryInv w hN (w.loc e.src) := by
  simp [stationaryDCGraph]

/-- Directed adjacency in `stationaryDCGraph w hN`. -/
@[simp, grind =]
theorem adj_stationaryDCGraph {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (i j : Fin N) :
    (stationaryDCGraph w hN).adj i j ↔
      i < j ∧
        stationaryInv w hN (w.loc j) - stationaryInv w hN (w.loc ⟨0, hN⟩) <
          stationaryInv w hN (w.loc i) := by
  by_cases hij : i < j
  · simp [← DCGraph.mk'_mem_edges_iff hij, hij]
  · simp [DCGraph.not_adj_of_ge (not_lt.mp hij), hij]

/-- Positive location rescaling preserves `stationaryDCGraph`. -/
@[simp, grind =]
theorem stationaryDCGraph_scaleLoc {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (c : ℝ) (hc : 0 < c) :
    stationaryDCGraph (w.scaleLoc c hc) hN = stationaryDCGraph w hN := by
  apply DCGraph.ext; ext e
  rw [mem_edges_stationaryDCGraph, mem_edges_stationaryDCGraph]
  simp only [ParamSpace.scaleLoc_loc, Pi.smul_apply, smul_eq_mul, stationaryInv_scaleLoc w hN c hc]
  rw [← mul_sub, mul_lt_mul_iff_right₀ hc]

/-- Stationary car position $\chi_i = \widetilde{y}_\infty(\widetilde{t}_\infty(a_1) +
\widetilde{t}_\infty(a_i))$ for $i \in \mathrm{Fin}\,N$ ($0 < N$). -/
noncomputable def chiPos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (i : Fin N) : ℝ :=
  stationaryTraj w hN (stationaryInv w hN (w.loc ⟨0, hN⟩) + stationaryInv w hN (w.loc i))

/-- Definitional formula for `chiPos`. -/
theorem chiPos_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (i : Fin N) :
    chiPos w hN i =
      stationaryTraj w hN (stationaryInv w hN (w.loc ⟨0, hN⟩) + stationaryInv w hN (w.loc i)) := by
  rfl

/-- Boundary car position $\chi_0 = a_1$ corresponding to $i = 0$ in 1-indexed notation. -/
noncomputable def chiPosZero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) : ℝ := w.loc ⟨0, hN⟩

/-- Definitional formula for `chiPosZero`. -/
theorem chiPosZero_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    chiPosZero w hN = w.loc ⟨0, hN⟩ := by rfl

/-- Car-position characterization of edges in `stationaryDCGraph`: for $i < j$, $a_j < \chi_i$ if
and only if $(i, j)$ is an edge of $\mathrm{Gr}(\underline{a}, \underline{p})$. -/
theorem w_loc_lt_chiPos_iff_adj {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {i j : Fin N}
    (hij : i < j) :
    w.loc j < chiPos w hN i ↔ (stationaryDCGraph w hN).adj i j := by
  have hcar := isCarTrajectory_stationaryTraj w hN
  have haj : 0 ≤ w.loc j := (w.loc_pos j).le
  have ht : 0 ≤ stationaryInv w hN (w.loc ⟨0, hN⟩) + stationaryInv w hN (w.loc i) :=
    add_nonneg (stationaryInv_nonneg w hN _) (stationaryInv_nonneg w hN _)
  rw [adj_stationaryDCGraph w hN i j, and_iff_right hij, chiPos_def,
    ← not_le (a := stationaryTraj w hN
      (stationaryInv w hN (w.loc ⟨0, hN⟩) + stationaryInv w hN (w.loc i))) (b := w.loc j),
    ← le_trajInv_iff hcar ht haj, ← stationaryInv_def, not_le]
  constructor <;> intro h <;> linarith

/-- Strict inequality $\chi_0 < \chi_1$, i.e. $a_1 < \chi_1$. -/
theorem chiPosZero_lt_chiPos_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    chiPosZero w hN < chiPos w hN ⟨0, hN⟩ := by
  have hcar := isCarTrajectory_stationaryTraj w hN
  have h0_pos : 0 < stationaryInv w hN (w.loc ⟨0, hN⟩) :=
    stationaryInv_pos w hN (w.loc_pos ⟨0, hN⟩)
  have ht_lt : stationaryInv w hN (w.loc ⟨0, hN⟩) <
      stationaryInv w hN (w.loc ⟨0, hN⟩) + stationaryInv w hN (w.loc ⟨0, hN⟩) :=
    lt_add_of_pos_right _ h0_pos
  rw [chiPosZero_def, chiPos_def]
  calc w.loc ⟨0, hN⟩ = stationaryTraj w hN (stationaryInv w hN (w.loc ⟨0, hN⟩)) :=
        (stationaryTraj_stationaryInv w hN (w.loc_pos ⟨0, hN⟩).le).symm
    _ < stationaryTraj w hN
          (stationaryInv w hN (w.loc ⟨0, hN⟩) + stationaryInv w hN (w.loc ⟨0, hN⟩)) :=
        hcar.strictMonoOn h0_pos.le (h0_pos.le.trans ht_lt.le) ht_lt

/-- Strict monotonicity of $i \mapsto \chi_i$ on $\mathrm{Fin}\,N$. -/
theorem strictMono_chiPos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    StrictMono (chiPos w hN) := by
  intro i₁ i₂ hlt
  have hcar := isCarTrajectory_stationaryTraj w hN
  have ht₁ : 0 ≤ stationaryInv w hN (w.loc ⟨0, hN⟩) + stationaryInv w hN (w.loc i₁) :=
    add_nonneg (stationaryInv_nonneg w hN _) (stationaryInv_nonneg w hN _)
  have ht_lt :
      stationaryInv w hN (w.loc ⟨0, hN⟩) + stationaryInv w hN (w.loc i₁) <
        stationaryInv w hN (w.loc ⟨0, hN⟩) + stationaryInv w hN (w.loc i₂) :=
    add_lt_add_right
      (strictMonoOn_stationaryInv w hN (w.loc_pos i₁).le (w.loc_pos i₂).le
        (w.loc_strictMono hlt)) (stationaryInv w hN (w.loc ⟨0, hN⟩))
  exact hcar.strictMonoOn ht₁ (ht₁.trans ht_lt.le) ht_lt

/-- Positive location-scaling homogeneity of `chiPos`. -/
@[simp, grind =]
theorem chiPos_scaleLoc {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (c : ℝ) (hc : 0 < c)
    (i : Fin N) : chiPos (w.scaleLoc c hc) hN i = c * chiPos w hN i := by
  rw [chiPos_def, chiPos_def]
  simp only [ParamSpace.scaleLoc_loc, Pi.smul_apply, smul_eq_mul,
    stationaryInv_scaleLoc w hN c hc, ← mul_add, stationaryTraj_scaleLoc w hN c hc]

/-- The parameter-space region $P_G = \{w \in P^{2N} \mid \mathrm{Gr}(w) = G\}$ associated with
a downward closed graph $G \in \mathrm{DC}_N$. -/
def paramRegion {N : ℕ} (G : DCGraph N) (hN : 0 < N) : Set (ParamSpace N) :=
  { w : ParamSpace N | stationaryDCGraph w hN = G }

/-- Definitional characterization of `paramRegion`. -/
theorem paramRegion_def {N : ℕ} (G : DCGraph N) (hN : 0 < N) :
    paramRegion G hN = { w : ParamSpace N | stationaryDCGraph w hN = G } := by rfl

/-- Membership characterization for `paramRegion`. -/
@[simp, grind =]
theorem mem_paramRegion_iff {N : ℕ} {G : DCGraph N} {hN : 0 < N} {w : ParamSpace N} :
    w ∈ paramRegion G hN ↔ stationaryDCGraph w hN = G := Iff.rfl

/-- Every parameter point `w` lies in `paramRegion (stationaryDCGraph w hN) hN`. -/
theorem mem_paramRegion_stationaryDCGraph {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    w ∈ paramRegion (stationaryDCGraph w hN) hN := by rfl

/-- Distinct DC graphs induce pairwise disjoint regions $P_G$. -/
theorem pairwiseDisjoint_paramRegion (N : ℕ) (hN : 0 < N) :
    (Set.univ : Set (DCGraph N)).PairwiseDisjoint (fun G ↦ paramRegion G hN) := by
  intro G₁ _ G₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro w hw₁ hw₂
  exact hne ((mem_paramRegion_iff.mp hw₁).symm.trans (mem_paramRegion_iff.mp hw₂))

/-- The regions $P_G$ cover the entire parameter space $P^{2N}$. -/
theorem iUnion_paramRegion_eq_univ (N : ℕ) (hN : 0 < N) :
    (⋃ G : DCGraph N, paramRegion G hN) = Set.univ := by
  ext w; simp only [Set.mem_iUnion, mem_paramRegion_iff, Set.mem_univ, iff_true]
  exact ⟨stationaryDCGraph w hN, rfl⟩

/-- Positive location rescaling preserves every region `paramRegion G hN`. -/
@[grind =]
theorem scaleLoc_mem_paramRegion_iff {N : ℕ} {G : DCGraph N} {hN : 0 < N} {c : ℝ} (hc : 0 < c)
    {w : ParamSpace N} : w.scaleLoc c hc ∈ paramRegion G hN ↔ w ∈ paramRegion G hN := by
  simp only [mem_paramRegion_iff, stationaryDCGraph_scaleLoc]

/-- Stationary step-time increments
$z_i(\underline{a}, \underline{p}) = \widetilde{t}_\infty(a_i) - \widetilde{t}_\infty(a_{i-1})$
(with $a_0 = 0$ and $\widetilde{t}_\infty(0) = 0$) for $i \in \mathrm{Fin}\,N$ ($0 < N$). -/
noncomputable def zParam {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (i : Fin N) : ℝ :=
  stepDist (fun j : Fin N ↦ stationaryInv w hN (w.loc j)) i

/-- Definitional formula for `zParam`. -/
theorem zParam_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (i : Fin N) :
    zParam w hN i = stepDist (fun j : Fin N ↦ stationaryInv w hN (w.loc j)) i := by rfl

/-- Evaluation of `zParam` at index `⟨0, hN⟩`: $z_1(\underline{a}, \underline{p}) =
\widetilde{t}_\infty(a_1)$. -/
theorem zParam_mk_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    zParam w hN ⟨0, hN⟩ = stationaryInv w hN (w.loc ⟨0, hN⟩) :=
  stepDist_mk_zero hN (fun j : Fin N ↦ stationaryInv w hN (w.loc j))

/-- Evaluation of `zParam` at index `0` for `N + 1`. -/
@[simp, grind =]
theorem zParam_zero {N : ℕ} (w : ParamSpace (N + 1)) :
    zParam w (Nat.succ_pos N) 0 = stationaryInv w (Nat.succ_pos N) (w.loc 0) :=
  zParam_mk_zero w (Nat.succ_pos N)

/-- Evaluation of `zParam` at successor index `⟨k + 1, hk⟩`. -/
theorem zParam_mk_succ {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (k : ℕ) (hk : k + 1 < N) :
    zParam w hN ⟨k + 1, hk⟩ =
      stationaryInv w hN (w.loc ⟨k + 1, hk⟩) -
        stationaryInv w hN (w.loc ⟨k, Nat.lt_of_succ_lt hk⟩) :=
  stepDist_mk_succ (fun j : Fin N ↦ stationaryInv w hN (w.loc j)) k hk

/-- Evaluation of `zParam` at `i.succ`. -/
@[simp, grind =]
theorem zParam_succ {N : ℕ} (w : ParamSpace (N + 1)) (i : Fin N) :
    zParam w (Nat.succ_pos N) i.succ =
      stationaryInv w (Nat.succ_pos N) (w.loc i.succ) -
        stationaryInv w (Nat.succ_pos N) (w.loc i.castSucc) :=
  stepDist_succ (fun j : Fin (N + 1) ↦ stationaryInv w (Nat.succ_pos N) (w.loc j)) i

/-- Strict positivity $z_i(\underline{a}, \underline{p}) > 0$ for all $w \in P^{2N}$ and
$i \in \mathrm{Fin}\,N$. -/
theorem zParam_pos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (i : Fin N) :
    0 < zParam w hN i := by
  by_cases hi : i.val = 0
  · rw [show i = ⟨0, hN⟩ from Fin.ext hi, zParam_mk_zero]
    exact stationaryInv_pos w hN (w.loc_pos ⟨0, hN⟩)
  · rw [zParam_def, stepDist_of_val_ne_zero _ hi]
    let ip : Fin N := ⟨i.val - 1, by omega⟩
    exact sub_pos.mpr (strictMonoOn_stationaryInv w hN (w.loc_pos ip).le (w.loc_pos i).le
      (w.loc_strictMono (Fin.lt_def.mpr (by dsimp [ip]; omega))))

/-- Partial sum recovery $\sum_{l \le i} z_l(\underline{a}, \underline{p}) =
\widetilde{t}_\infty(a_i)$. -/
theorem sum_le_zParam_eq_stationaryInv {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (i : Fin N) :
    (∑ l : Fin N with l ≤ i, zParam w hN l) = stationaryInv w hN (w.loc i) := by
  simpa only [partialSumDist_def, zParam_def] using
    congrFun (partialSumDist_stepDist (fun j : Fin N ↦ stationaryInv w hN (w.loc j))) i

/-- Positive location-scaling homogeneity of `zParam`. -/
@[simp, grind =]
theorem zParam_scaleLoc {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (c : ℝ) (hc : 0 < c)
    (i : Fin N) : zParam (w.scaleLoc c hc) hN i = c * zParam w hN i := by
  have hvec : (fun j : Fin N ↦ stationaryInv (w.scaleLoc c hc) hN ((w.scaleLoc c hc).loc j)) =
      c • (fun j : Fin N ↦ stationaryInv w hN (w.loc j)) := by
    ext j
    simp only [ParamSpace.scaleLoc_loc, Pi.smul_apply, smul_eq_mul,
      stationaryInv_scaleLoc w hN c hc]
  rw [zParam_def, hvec, stepDist_smul, Pi.smul_apply, smul_eq_mul, zParam_def]

private lemma edge_sum_zParam {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {i j : Fin N} (hij : i < j) :
    (∑ l : Fin N with i < l ∧ l ≤ j, zParam w hN l) =
      stationaryInv w hN (w.loc j) - stationaryInv w hN (w.loc i) := by
  have hsub_set : (Finset.univ.filter fun l : Fin N ↦ l ≤ i) ⊆
      (Finset.univ.filter fun l : Fin N ↦ l ≤ j) := fun l hl ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; exact hl.trans hij.le
  have hsdiff : (Finset.univ.filter fun l : Fin N ↦ l ≤ j) \
      (Finset.univ.filter fun l : Fin N ↦ l ≤ i) =
      (Finset.univ.filter fun l : Fin N ↦ i < l ∧ l ≤ j) := by
    ext l; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  have hadd := Finset.sum_sdiff hsub_set (f := zParam w hN)
  rw [hsdiff, sum_le_zParam_eq_stationaryInv w hN i,
    sum_le_zParam_eq_stationaryInv w hN j] at hadd
  linarith

/-- Characterization of edges in `stationaryDCGraph w hN` via $z_1$ and $\sum_{i < l \le j} z_l$.
-/
theorem adj_stationaryDCGraph_iff_zParam {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (i j : Fin N) :
    (stationaryDCGraph w hN).adj i j ↔
      i < j ∧ (∑ l : Fin N with i < l ∧ l ≤ j, zParam w hN l) < zParam w hN ⟨0, hN⟩ := by
  rw [adj_stationaryDCGraph w hN i j]
  refine and_congr_right fun hij ↦ ?_
  rw [edge_sum_zParam w hN hij, zParam_mk_zero]; constructor <;> intro h <;> linarith

/-- When $w \in P_G$, the step-time vector `zParam w hN` solves the linear system
$\mathcal{S}^{(G)}(w)$. -/
theorem isLinearSystemSol_zParam {N : ℕ} {G : DCGraph N} {w : ParamSpace N} {hN : 0 < N}
    (hw : w ∈ paramRegion G hN) : IsLinearSystemSol G w hN (zParam w hN) := by
  rw [mem_paramRegion_iff] at hw; rw [isLinearSystemSol_iff]; intro i
  have hloc := loc_eq_sum_stationaryInv w hN i
  have hsplit : (Finset.univ : Finset (Fin N)) =
      (Finset.univ.filter fun j : Fin N ↦ j ≤ G.rightEnd i) ∪
        (Finset.univ.filter fun j : Fin N ↦ G.rightEnd i < j) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact le_or_gt j (G.rightEnd i)
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin N ↦ j ≤ G.rightEnd i)
      (Finset.univ.filter fun j : Fin N ↦ G.rightEnd i < j) :=
    Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
      (not_lt_of_ge (Finset.mem_filter.mp hj₁).2) (Finset.mem_filter.mp hj₂).2
  rw [hsplit, Finset.sum_union hdisj] at hloc
  have hle_terms :
      (∑ j : Fin N with j ≤ G.rightEnd i,
          w.rate j * max (stationaryInv w hN (w.loc i) - stationaryInv w hN (w.loc j) +
            stationaryInv w hN (w.loc ⟨0, hN⟩)) 0) =
        ∑ j : Fin N with j ≤ G.rightEnd i,
          w.rate j * ((∑ l : Fin N with l ≤ i, zParam w hN l) -
            (∑ l : Fin N with l ≤ j, zParam w hN l) + zParam w hN ⟨0, hN⟩) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [sum_le_zParam_eq_stationaryInv w hN i, sum_le_zParam_eq_stationaryInv w hN j,
      zParam_mk_zero]
    have hnonneg : 0 ≤ stationaryInv w hN (w.loc i) - stationaryInv w hN (w.loc j) +
        stationaryInv w hN (w.loc ⟨0, hN⟩) := by
      rcases le_or_gt j i with hji | hij
      · have hmono := (monotone_stationaryInv w hN) (w.loc_strictMono.monotone hji)
        linarith [stationaryInv_nonneg w hN (w.loc ⟨0, hN⟩)]
      · have hadj : G.adj i j := DCGraph.adj_iff_lt_and_le_rightEnd.mpr ⟨hij, hj⟩
        rw [← hw, adj_stationaryDCGraph] at hadj; linarith [hadj.2]
    rw [max_eq_left hnonneg]
  have hgt_terms :
      (∑ j : Fin N with G.rightEnd i < j,
          w.rate j * max (stationaryInv w hN (w.loc i) - stationaryInv w hN (w.loc j) +
            stationaryInv w hN (w.loc ⟨0, hN⟩)) 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hij : i < j := (G.le_rightEnd i).trans_lt hj
    have hnot_adj : ¬ (stationaryDCGraph w hN).adj i j := by
      rw [hw]; exact fun hadj ↦ (not_le_of_gt hj) (DCGraph.adj_iff_lt_and_le_rightEnd.mp hadj).2
    rw [adj_stationaryDCGraph] at hnot_adj
    have hnonpos : stationaryInv w hN (w.loc i) - stationaryInv w hN (w.loc j) +
        stationaryInv w hN (w.loc ⟨0, hN⟩) ≤ 0 := by
      by_contra! hpos; exact hnot_adj ⟨hij, by linarith⟩
    rw [max_eq_right hnonpos, mul_zero]
  rw [hle_terms, hgt_terms, add_zero] at hloc; exact hloc

end StationaryGraphAndRegions

/-! ### 2. Front speed formula and regionwise identification $z_i = z_i^{(G)}$ -/

section FrontSpeedFormulas

/-- On every region $P_G$, the stationary step-time vector $z(w)$ agrees with the rational formula
$z^{(G)}(w)$. -/
theorem zParam_eq_zFormula_of_mem_paramRegion {N : ℕ} {G : DCGraph N} {w : ParamSpace N}
    {hN : 0 < N} (hw : w ∈ paramRegion G hN) (i : Fin N) :
    zParam w hN i = zFormula G w hN i :=
  congrFun ((isLinearSystemSol_iff_eq_zFormula G w hN (zParam w hN)).mp
    (isLinearSystemSol_zParam hw)) i

/-- Front speed formula $1 / z_1(w) = 1 / z_1^{(G)}(w)$ on $P_G$, matching the explicit rational
formula `\label{eq:mainspeed}`. -/
theorem inv_zParam_zero_eq_of_mem_paramRegion {N : ℕ} {G : DCGraph N} {w : ParamSpace N}
    {hN : 0 < N} (hw : w ∈ paramRegion G hN) :
    1 / zParam w hN ⟨0, hN⟩ =
      (1 + ∑ j : Fin N, pathWeight G w ⟨0, hN⟩ j *
          ((w.cum (G.rightEnd j) - w.cum (G.prevRightEnd j)) / w.cum (G.prevRightEnd j))) /
        ∑ j : Fin N, pathWeight G w ⟨0, hN⟩ j * (w.step j / w.cum (G.prevRightEnd j)) := by
  rw [zParam_eq_zFormula_of_mem_paramRegion hw ⟨0, hN⟩, zFormula_zero G w hN, one_div_div]

/-- Front speed formula $1 / \widetilde{t}_\infty(a_1) = 1 / z_1^{(G)}(w)$ on $P_G$. -/
theorem inv_stationaryInv_zero_eq_of_mem_paramRegion {N : ℕ} {G : DCGraph N} {w : ParamSpace N}
    {hN : 0 < N} (hw : w ∈ paramRegion G hN) :
    1 / stationaryInv w hN (w.loc ⟨0, hN⟩) =
      (1 + ∑ j : Fin N, pathWeight G w ⟨0, hN⟩ j *
          ((w.cum (G.rightEnd j) - w.cum (G.prevRightEnd j)) / w.cum (G.prevRightEnd j))) /
        ∑ j : Fin N, pathWeight G w ⟨0, hN⟩ j * (w.step j / w.cum (G.prevRightEnd j)) := by
  rw [← zParam_mk_zero w hN]; exact inv_zParam_zero_eq_of_mem_paramRegion hw

end FrontSpeedFormulas

/-! ### 3. Parameter continuity and the $p_N \to 0$ boundary limit -/

section ParameterContinuityAndLimits

private lemma isStationaryTrajectory_limit_ramp {N : ℕ} (w₀ : ParamSpace N) (hN : 0 < N)
    (tVec : Fin N → ℝ) (htVec_pos : 0 < tVec ⟨0, hN⟩) (htVec_mono : Monotone tVec)
    (hfp : ∀ i : Fin N,
      w₀.loc i = ∑ j : Fin N, w₀.rate j * max (tVec i - tVec j + tVec ⟨0, hN⟩) 0) :
    tVec = fun i ↦ stationaryInv w₀ hN (w₀.loc i) := by
  let yLim : ℝ → ℝ := rampStep w₀ hN tVec
  have ht_le : ∀ j : Fin N, tVec ⟨0, hN⟩ ≤ tVec j :=
    fun j ↦ htVec_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hcar : IsCarTrajectory yLim := isCarTrajectory_rampStep w₀ hN ht_le
  have hy_loc : ∀ i : Fin N, yLim (tVec i) = w₀.loc i := fun i ↦ by
    simpa only [yLim, rampStep_def] using (hfp i).symm
  have ht_inv : ∀ i : Fin N, trajInv yLim (w₀.loc i) = tVec i := fun i ↦
    (trajInv_eq_iff hcar (w₀.loc_pos i).le (htVec_pos.trans_le (ht_le i)).le).mpr (hy_loc i)
  have hstat : IsStationaryTrajectory w₀ hN yLim := by
    refine (isStationaryTrajectory_iff_isCarTrajectory w₀ hN yLim).mpr ⟨hcar, fun t ht ↦ ?_⟩
    simp only [yLim, ht_inv]
  ext i
  rw [← ht_inv i, stationaryInv_def]
  have hy_eq : EqOn yLim (stationaryTraj w₀ hN) (Ici 0) := fun t ht ↦
    eq_stationaryTraj_of_isStationaryTrajectory hstat ht
  exact congrFun (trajInv_congr hy_eq) (w₀.loc i)

private lemma exists_const_subseq_stationaryDCGraph {N : ℕ} (hN : 0 < N)
    (u : ℕ → ParamSpace N) :
    ∃ G : DCGraph N, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ n : ℕ, stationaryDCGraph (u (φ n)) hN = G := by
  obtain ⟨G, hG_inf⟩ := Finite.exists_infinite_fiber fun n ↦ stationaryDCGraph (u n) hN
  have hfreq : ∃ᶠ n in atTop, stationaryDCGraph (u n) hN = G :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hG_inf)
  obtain ⟨φ, hφ_mono, hφ_eq⟩ := Filter.extraction_of_frequently_atTop hfreq
  exact ⟨G, φ, hφ_mono, hφ_eq⟩

private lemma continuous_zParam_seq {N : ℕ} (hN : 0 < N) :
    SeqContinuous (fun w : ParamSpace N ↦ zParam w hN) := by
  intro u w₀ hu
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hus : Tendsto (fun n ↦ u (ns n)) atTop (𝓝 w₀) := hu.comp hns
  obtain ⟨G, φ, hφ_mono, hφ_eq⟩ := exists_const_subseq_stationaryDCGraph hN fun n ↦ u (ns n)
  refine ⟨φ, ?_⟩
  let uφ : ℕ → ParamSpace N := fun n ↦ u (ns (φ n))
  have hsub_u : Tendsto uφ atTop (𝓝 w₀) := hus.comp hφ_mono.tendsto_atTop
  have hzG_lim : Tendsto (fun n ↦ zFormula G (uφ n) hN) atTop (𝓝 (zFormula G w₀ hN)) :=
    (continuous_pi fun i ↦ continuous_zFormula G hN i).continuousAt.tendsto.comp hsub_u
  have ht_lim : Tendsto (fun n ↦ fun i : Fin N ↦ stationaryInv (uφ n) hN ((uφ n).loc i)) atTop
      (𝓝 (fun i : Fin N ↦ ∑ l : Fin N with l ≤ i, zFormula G w₀ hN l)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have heq_sum : (fun n ↦ stationaryInv (uφ n) hN ((uφ n).loc i)) =
        fun n ↦ ∑ l : Fin N with l ≤ i, zFormula G (uφ n) hN l := by
      ext n
      rw [← sum_le_zParam_eq_stationaryInv (uφ n) hN i]
      exact Finset.sum_congr rfl fun l _ ↦ zParam_eq_zFormula_of_mem_paramRegion (hφ_eq n) l
    rw [heq_sum]
    exact tendsto_finsetSum _ fun l _ ↦ tendsto_pi_nhds.mp hzG_lim l
  let tLim : Fin N → ℝ := fun i ↦ ∑ l : Fin N with l ≤ i, zFormula G w₀ hN l
  have htLim_pos : 0 < tLim ⟨0, hN⟩ := by
    have hset : (Finset.univ.filter fun l : Fin N ↦ l ≤ ⟨0, hN⟩) = {⟨0, hN⟩} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
        Fin.ext_iff]
      omega
    dsimp [tLim]; rw [hset, Finset.sum_singleton]; exact zFormula_zero_pos G w₀ hN
  have htLim_mono : Monotone tLim := by
    have hnn : ∀ l : Fin N, 0 ≤ zFormula G w₀ hN l := fun l ↦ by
      have htend_l : Tendsto (fun n ↦ zParam (uφ n) hN l) atTop (𝓝 (zFormula G w₀ hN l)) :=
        (tendsto_pi_nhds.mp hzG_lim l).congr fun n ↦
          (zParam_eq_zFormula_of_mem_paramRegion (hφ_eq n) l).symm
      exact ge_of_tendsto htend_l (Eventually.of_forall fun n ↦ (zParam_pos _ hN l).le)
    intro i₁ i₂ hle
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun l _ _ ↦ hnn l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact hl.trans hle
  have hfp_lim : ∀ i : Fin N,
      w₀.loc i = ∑ j : Fin N, w₀.rate j * max (tLim i - tLim j + tLim ⟨0, hN⟩) 0 := by
    intro i
    have hlhs : Tendsto (fun n ↦ (uφ n).loc i) atTop (𝓝 (w₀.loc i)) :=
      ((continuous_apply i).comp ParamSpace.continuous_loc).continuousAt.tendsto.comp hsub_u
    have hrhs : Tendsto (fun n ↦ ∑ j : Fin N, (uφ n).rate j *
        max (stationaryInv (uφ n) hN ((uφ n).loc i) - stationaryInv (uφ n) hN ((uφ n).loc j) +
          stationaryInv (uφ n) hN ((uφ n).loc ⟨0, hN⟩)) 0) atTop
        (𝓝 (∑ j : Fin N, w₀.rate j * max (tLim i - tLim j + tLim ⟨0, hN⟩) 0)) := by
      refine tendsto_finsetSum _ fun j _ ↦ ?_
      have hrj : Tendsto (fun n ↦ (uφ n).rate j) atTop (𝓝 (w₀.rate j)) :=
        ((continuous_apply j).comp ParamSpace.continuous_rate).continuousAt.tendsto.comp hsub_u
      exact hrj.mul ((((tendsto_pi_nhds.mp ht_lim i).sub (tendsto_pi_nhds.mp ht_lim j)).add
        (tendsto_pi_nhds.mp ht_lim ⟨0, hN⟩)).max tendsto_const_nhds)
    exact tendsto_nhds_unique hlhs
      (hrhs.congr fun n ↦ (loc_eq_sum_stationaryInv (uφ n) hN i).symm)
  have htLim_eq := isStationaryTrajectory_limit_ramp w₀ hN tLim htLim_pos htLim_mono hfp_lim
  have hzG_eq : zFormula G w₀ hN = zParam w₀ hN := by
    ext i
    have hstep := congrFun (congrArg stepDist htLim_eq) i
    have ht_eq : tLim = partialSumDist (zFormula G w₀ hN) := by
      ext m; dsimp [tLim]; rw [partialSumDist_def]
    rw [show stepDist tLim i = zFormula G w₀ hN i by rw [ht_eq, stepDist_partialSumDist],
      ← zParam_def] at hstep
    exact hstep
  have hcongr : (fun n ↦ zFormula G (uφ n) hN) = fun n ↦ zParam (uφ n) hN := by
    ext n i; exact (zParam_eq_zFormula_of_mem_paramRegion (hφ_eq n) i).symm
  change Tendsto (fun n ↦ zParam (uφ n) hN) atTop (𝓝 (zParam w₀ hN))
  rwa [← hcongr, ← hzG_eq]

/-- Continuity of $w \mapsto z(w)$ on $P^{2N}$. -/
theorem continuous_zParam {N : ℕ} (hN : 0 < N) :
    Continuous (fun w : ParamSpace N ↦ zParam w hN) := by
  have : FirstCountableTopology (ParamSpace N) :=
    (paramSpaceHomeomorphPi N).isEmbedding.firstCountableTopology
  exact (continuous_zParam_seq hN).continuous

/-- Continuity of $w \mapsto z_i(w)$ on $P^{2N}$ for each coordinate $i \in \mathrm{Fin}\,N$. -/
theorem continuous_zParam_apply {N : ℕ} (hN : 0 < N) (i : Fin N) :
    Continuous (fun w : ParamSpace N ↦ zParam w hN i) :=
  (continuous_apply i).comp (continuous_zParam hN)

/-- Continuity of $w \mapsto \widetilde{t}_\infty(a_i)$ on $P^{2N}$. -/
theorem continuous_stationaryInv_loc {N : ℕ} (hN : 0 < N) (i : Fin N) :
    Continuous (fun w : ParamSpace N ↦ stationaryInv w hN (w.loc i)) := by
  have heq : (fun w : ParamSpace N ↦ stationaryInv w hN (w.loc i)) =
      fun w : ParamSpace N ↦ ∑ l : Fin N with l ≤ i, zParam w hN l :=
    funext fun w ↦ (sum_le_zParam_eq_stationaryInv w hN i).symm
  rw [heq]
  exact continuous_finsetSum _ fun l _ ↦ continuous_zParam_apply hN l

/-- Joint continuity of $(w, t) \mapsto \widetilde{y}_\infty^{(w)}(t)$ on
$P^{2N} \times \mathbb{R}$. -/
theorem continuous_stationaryTraj_param {N : ℕ} (hN : 0 < N) :
    Continuous (fun wt : ParamSpace N × ℝ ↦ stationaryTraj wt.1 hN wt.2) := by
  have hformula : (fun wt : ParamSpace N × ℝ ↦ stationaryTraj wt.1 hN wt.2) =
      fun wt ↦ if 0 ≤ wt.2 then
        rampStep wt.1 hN (fun j ↦ stationaryInv wt.1 hN (wt.1.loc j)) wt.2 else 0 := by
    ext ⟨w, t⟩
    split_ifs with ht
    · exact stationaryTraj_eq_rampStep w hN ht
    · exact stationaryTraj_of_nonpos w hN (not_le.mp ht).le
  have hramp : Continuous (fun wt : ParamSpace N × ℝ ↦
      rampStep wt.1 hN (fun j ↦ stationaryInv wt.1 hN (wt.1.loc j)) wt.2) := by
    simp_rw [rampStep_def]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    refine ((continuous_apply j).comp (ParamSpace.continuous_rate.comp continuous_fst)).mul ?_
    refine Continuous.max ?_ continuous_const
    exact (continuous_snd.sub ((continuous_stationaryInv_loc hN j).comp continuous_fst)).add
      ((continuous_stationaryInv_loc hN ⟨0, hN⟩).comp continuous_fst)
  rw [hformula]
  refine Continuous.if ?_ hramp continuous_const
  intro ⟨w, t⟩ hfr
  have ht0 : t = 0 := by
    have hmem : (w, t) ∈ Prod.snd ⁻¹' frontier (Ici (0 : ℝ)) :=
      (continuous_snd (X := ParamSpace N) (Y := ℝ)).frontier_preimage_subset (Ici (0 : ℝ)) hfr
    rwa [frontier_Ici] at hmem
  rw [ht0, rampStep_zero_of_le w hN fun j ↦
    (monotone_stationaryInv w hN) (w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))]

/-- Continuity of $w \mapsto \chi_i(w)$ on $P^{2N}$. -/
theorem continuous_chiPos {N : ℕ} (hN : 0 < N) (i : Fin N) :
    Continuous (fun w : ParamSpace N ↦ chiPos w hN i) := by
  simp_rw [chiPos_def]
  exact (continuous_stationaryTraj_param hN).comp
    (continuous_id.prodMk ((continuous_stationaryInv_loc hN ⟨0, hN⟩).add
      (continuous_stationaryInv_loc hN i)))

/-- Continuity of $w \mapsto \chi_0(w) = a_1$ on $P^{2N}$. -/
theorem continuous_chiPosZero {N : ℕ} (hN : 0 < N) :
    Continuous (fun w : ParamSpace N ↦ chiPosZero w hN) :=
  (continuous_apply ⟨0, hN⟩).comp ParamSpace.continuous_loc

private lemma paramSpace_init_mem {N : ℕ} {a₀ p₀ : Fin (N + 1) → ℝ}
    (ha₀_pos : 0 < a₀ 0) (ha₀_mono : StrictMono a₀)
    (hp₀_pos : ∀ j : Fin N, 0 < p₀ j.castSucc) :
    (initVec a₀, initVec p₀) ∈ paramSpace N := by
  refine mem_paramSpace_iff.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simpa only [initVec_apply] using ha₀_pos.trans_le (ha₀_mono.monotone (Fin.zero_le i.castSucc))
  · simpa only [initVec_apply] using ha₀_mono (Fin.castSucc_lt_castSucc_iff.mpr hij)
  · simpa only [initVec_apply] using hp₀_pos i

/-- Truncating `(a₀, p₀)` with strictly positive leading locations and initial rates yields a point
in `ParamSpace N`. -/
def paramSpaceInit {N : ℕ} {a₀ p₀ : Fin (N + 1) → ℝ}
    (ha₀_pos : 0 < a₀ 0) (ha₀_mono : StrictMono a₀)
    (hp₀_pos : ∀ j : Fin N, 0 < p₀ j.castSucc) : ParamSpace N :=
  ⟨(initVec a₀, initVec p₀), paramSpace_init_mem ha₀_pos ha₀_mono hp₀_pos⟩

@[simp, grind =]
theorem paramSpaceInit_loc {N : ℕ} {a₀ p₀ : Fin (N + 1) → ℝ} (ha₀_pos : 0 < a₀ 0)
    (ha₀_mono : StrictMono a₀) (hp₀_pos : ∀ j : Fin N, 0 < p₀ j.castSucc) :
    (paramSpaceInit ha₀_pos ha₀_mono hp₀_pos).loc = initVec a₀ := by
  rw [ParamSpace.loc_def]; rfl

@[simp, grind =]
theorem paramSpaceInit_rate {N : ℕ} {a₀ p₀ : Fin (N + 1) → ℝ} (ha₀_pos : 0 < a₀ 0)
    (ha₀_mono : StrictMono a₀) (hp₀_pos : ∀ j : Fin N, 0 < p₀ j.castSucc) :
    (paramSpaceInit ha₀_pos ha₀_mono hp₀_pos).rate = initVec p₀ := by
  rw [ParamSpace.rate_def]; rfl

private lemma sum_filter_le_castSucc {N : ℕ} (f : Fin (N + 1) → ℝ) (k : Fin N) :
    (∑ l : Fin (N + 1) with l ≤ k.castSucc, f l) = ∑ l : Fin N with l ≤ k, f l.castSucc := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc,
    ite_eq_right (Fin.castSucc_lt_last k).not_ge, add_zero]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [Fin.castSucc_le_castSucc_iff]

/-- Convergence of the first $N$ coordinates `zParam (w_s s) _ i.castSucc` to `zParam w' hN i` as
the $(N+1)$-rule parameters approach `(a₀, p₀)` with $p_{N+1} \to 0$ ($0 < N$). -/
theorem tendsto_zParam_castSucc_of_last_eq_zero {N : ℕ} (hN : 0 < N)
    {a₀ p₀ : Fin (N + 1) → ℝ} (ha₀_pos : 0 < a₀ 0) (ha₀_mono : StrictMono a₀)
    (hp₀_pos : ∀ j : Fin N, 0 < p₀ j.castSucc) (hp₀_last : p₀ (Fin.last N) = 0)
    {α : Type*} {F : Filter α} {w_s : α → ParamSpace (N + 1)}
    (hw : Tendsto (fun s ↦ (w_s s).val) F (𝓝 (a₀, p₀))) (i : Fin N) :
    Tendsto (fun s ↦ zParam (w_s s) (Nat.succ_pos N) i.castSucc) F
      (𝓝 (zParam (paramSpaceInit ha₀_pos ha₀_mono hp₀_pos) hN i)) := by
  let w' : ParamSpace N := paramSpaceInit ha₀_pos ha₀_mono hp₀_pos
  change Tendsto (fun s ↦ zParam (w_s s) (Nat.succ_pos N) i.castSucc) F (𝓝 (zParam w' hN i))
  let S : Set ((Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) := paramSpace (N + 1)
  have hw_within : Tendsto (fun s ↦ (w_s s).val) F (𝓝[S] (a₀, p₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw
      (Eventually.of_forall fun s ↦ (w_s s).property)
  classical
  let Z : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) → ℝ := fun ap ↦
    if h : ap ∈ S then zParam ⟨ap, h⟩ (Nat.succ_pos N) i.castSucc else 0
  suffices hZ : Tendsto Z (𝓝[S] (a₀, p₀)) (𝓝 (zParam w' hN i)) by
    exact (hZ.comp hw_within).congr fun s ↦ by dsimp [Z]; rw [dite_eq_left (w_s s).property]
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hns_nhds : Tendsto ns atTop (𝓝 (a₀, p₀)) := (tendsto_nhdsWithin_iff.mp hns).1
  obtain ⟨K, hK⟩ := eventually_atTop.mp (tendsto_nhdsWithin_iff.mp hns).2
  let ws : ℕ → ParamSpace (N + 1) := fun n ↦ ⟨ns (n + K), hK (n + K) (Nat.le_add_left K n)⟩
  obtain ⟨G, φ, hφ_mono, hφ_eq⟩ := exists_const_subseq_stationaryDCGraph (Nat.succ_pos N) ws
  refine ⟨fun n ↦ φ n + K, ?_⟩
  let g : ℕ → ParamSpace (N + 1) := fun n ↦ ws (φ n)
  have hsub_val : Tendsto (fun n ↦ (g n).val) atTop (𝓝 (a₀, p₀)) :=
    (hns_nhds.comp (tendsto_add_atTop_nat K)).comp hφ_mono.tendsto_atTop
  let B : Set ((Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
    {ap | 0 < ap.2 ⟨0, Nat.succ_pos N⟩ ∧ ∀ k, 0 ≤ ap.2 k}
  have h0_inB : (a₀, p₀) ∈ B := ⟨hp₀_pos ⟨0, hN⟩, Fin.lastCases hp₀_last.ge fun j ↦ (hp₀_pos j).le⟩
  have hsub_B : Tendsto (fun n ↦ (g n).val) atTop (𝓝[B] (a₀, p₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_val
      (Eventually.of_forall fun n ↦
        ⟨by simpa only [ParamSpace.rate_def] using (g n).rate_pos ⟨0, Nat.succ_pos N⟩,
          fun k ↦ by simpa only [ParamSpace.rate_def] using ((g n).rate_pos k).le⟩)
  let zRaw0 : Fin (N + 1) → ℝ := zRaw G (Nat.succ_pos N) a₀ p₀
  have hzG_all : ∀ k : Fin (N + 1),
      Tendsto (fun n ↦ zFormula G (g n) (Nat.succ_pos N) k) atTop (𝓝 (zRaw0 k)) := fun k ↦ by
    simpa only [Function.comp_def, zFormula_def, ParamSpace.loc_def, ParamSpace.rate_def] using
      (continuousOn_zRaw G (Nat.succ_pos N) k (a₀, p₀) h0_inB).tendsto.comp hsub_B
  let tLim : Fin N → ℝ := fun k ↦ ∑ l : Fin N with l ≤ k, zRaw0 l.castSucc
  have hzG_init : ∀ k : Fin N, zRaw0 k.castSucc = zFormula G.restrictInit w' hN k := fun k ↦ by
    simpa only [zFormula_def, w', paramSpaceInit_loc, paramSpaceInit_rate] using
      zRaw_castSucc_of_last_eq_zero G hN a₀ hp₀_last k
  have htLim_pos : 0 < tLim ⟨0, hN⟩ := by
    have hset : (Finset.univ.filter fun l : Fin N ↦ l ≤ ⟨0, hN⟩) = {⟨0, hN⟩} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
        Fin.ext_iff]
      omega
    dsimp [tLim]; rw [hset, Finset.sum_singleton, hzG_init ⟨0, hN⟩]
    exact zFormula_zero_pos G.restrictInit w' hN
  have hz_nn : ∀ k : Fin (N + 1), 0 ≤ zRaw0 k := fun k ↦
    ge_of_tendsto
      ((hzG_all k).congr fun n ↦ (zParam_eq_zFormula_of_mem_paramRegion (hφ_eq n) k).symm)
      (Eventually.of_forall fun n ↦ (zParam_pos _ _ k).le)
  have htLim_mono : Monotone tLim := fun k₁ k₂ hle ↦
    Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; exact hl.trans hle)
      fun l _ _ ↦ hz_nn l.castSucc
  have ht_lim_all : ∀ k : Fin (N + 1),
      Tendsto (fun n ↦ stationaryInv (g n) (Nat.succ_pos N) ((g n).loc k)) atTop
        (𝓝 (∑ l : Fin (N + 1) with l ≤ k, zRaw0 l)) := fun k ↦ by
    have heq_sum : (fun n ↦ stationaryInv (g n) (Nat.succ_pos N) ((g n).loc k)) =
        fun n ↦ ∑ l : Fin (N + 1) with l ≤ k, zFormula G (g n) (Nat.succ_pos N) l := by
      ext n; rw [← sum_le_zParam_eq_stationaryInv (g n) (Nat.succ_pos N) k]
      exact Finset.sum_congr rfl fun l _ ↦ zParam_eq_zFormula_of_mem_paramRegion (hφ_eq n) l
    rw [heq_sum]; exact tendsto_finsetSum _ fun l _ ↦ hzG_all l
  have hfp_lim : ∀ k : Fin N,
      w'.loc k = ∑ j : Fin N, w'.rate j * max (tLim k - tLim j + tLim ⟨0, hN⟩) 0 := by
    intro k
    have hlhs : Tendsto (fun n ↦ (g n).loc k.castSucc) atTop (𝓝 (w'.loc k)) := by
      have hc := ((continuous_apply k.castSucc).comp continuous_fst).continuousAt.tendsto.comp
        hsub_val
      rw [paramSpaceInit_loc, initVec_apply]
      simpa only [Function.comp_def, ParamSpace.loc_def] using hc
    have hrhs_lim :
        Tendsto (fun n ↦ ∑ j : Fin (N + 1), (g n).rate j *
          max (stationaryInv (g n) (Nat.succ_pos N) ((g n).loc k.castSucc) -
            stationaryInv (g n) (Nat.succ_pos N) ((g n).loc j) +
            stationaryInv (g n) (Nat.succ_pos N) ((g n).loc 0)) 0) atTop
          (𝓝 (∑ j : Fin (N + 1), p₀ j *
            max ((∑ l : Fin (N + 1) with l ≤ k.castSucc, zRaw0 l) -
              (∑ l : Fin (N + 1) with l ≤ j, zRaw0 l) +
              (∑ l : Fin (N + 1) with l ≤ (0 : Fin (N + 1)), zRaw0 l)) 0)) := by
      refine tendsto_finsetSum _ fun j _ ↦ ?_
      have hrj : Tendsto (fun n ↦ (g n).rate j) atTop (𝓝 (p₀ j)) := by
        simpa only [Function.comp_def, ParamSpace.rate_def] using
          ((continuous_apply j).comp continuous_snd).continuousAt.tendsto.comp hsub_val
      exact hrj.mul
        ((((ht_lim_all k.castSucc).sub (ht_lim_all j)).add (ht_lim_all 0)).max tendsto_const_nhds)
    have hsum_eq :
        (∑ j : Fin (N + 1), p₀ j *
          max ((∑ l : Fin (N + 1) with l ≤ k.castSucc, zRaw0 l) -
            (∑ l : Fin (N + 1) with l ≤ j, zRaw0 l) +
            (∑ l : Fin (N + 1) with l ≤ (0 : Fin (N + 1)), zRaw0 l)) 0) =
          ∑ j : Fin N, w'.rate j * max (tLim k - tLim j + tLim ⟨0, hN⟩) 0 := by
      rw [Fin.sum_univ_castSucc, hp₀_last, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h0_eq : (0 : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).castSucc := rfl
      rw [sum_filter_le_castSucc zRaw0 k, sum_filter_le_castSucc zRaw0 j, h0_eq,
        sum_filter_le_castSucc zRaw0 ⟨0, hN⟩]
      dsimp [tLim]
      simp only [w', paramSpaceInit_rate, initVec_apply]
    rw [hsum_eq] at hrhs_lim
    exact tendsto_nhds_unique hlhs
      (hrhs_lim.congr fun n ↦ (loc_eq_sum_stationaryInv (g n) (Nat.succ_pos N) k.castSucc).symm)
  have htLim_eq := isStationaryTrajectory_limit_ramp w' hN tLim htLim_pos htLim_mono hfp_lim
  have hzG_eq : zRaw0 i.castSucc = zParam w' hN i := by
    have hstep := congrFun (congrArg stepDist htLim_eq) i
    have ht_eq : tLim = partialSumDist (fun l : Fin N ↦ zRaw0 l.castSucc) := by
      ext m; dsimp [tLim]; rw [partialSumDist_def]
    rw [show stepDist tLim i = zRaw0 i.castSucc by rw [ht_eq, stepDist_partialSumDist],
      ← zParam_def] at hstep
    exact hstep
  have hZ_eq : (fun n ↦ Z (ns (φ n + K))) =
      fun n ↦ zFormula G (g n) (Nat.succ_pos N) i.castSucc := by
    ext n; dsimp [Z, g, ws]
    rw [dite_eq_left (hK (φ n + K) (Nat.le_add_left K (φ n)))]
    exact zParam_eq_zFormula_of_mem_paramRegion (hφ_eq n) i.castSucc
  rw [show (fun n ↦ Z (ns (φ n + K))) = _ from hZ_eq, ← hzG_eq]
  exact hzG_all i.castSucc

/-- Convergence of the last coordinate `zParam (w_s s) _ (Fin.last N)` to
`stepDist a₀ (Fin.last N) / cumRate (initVec p₀) ⟨N - 1, _⟩` as $p_{N+1} \to 0$ ($0 < N$). -/
theorem tendsto_zParam_last_of_last_eq_zero {N : ℕ} (hN : 0 < N)
    {a₀ p₀ : Fin (N + 1) → ℝ} (hp₀_pos : ∀ j : Fin N, 0 < p₀ j.castSucc)
    (hp₀_last : p₀ (Fin.last N) = 0)
    {α : Type*} {F : Filter α} {w_s : α → ParamSpace (N + 1)}
    (hw : Tendsto (fun s ↦ (w_s s).val) F (𝓝 (a₀, p₀))) :
    Tendsto (fun s ↦ zParam (w_s s) (Nat.succ_pos N) (Fin.last N)) F
      (𝓝 (stepDist a₀ (Fin.last N) / cumRate (initVec p₀) ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)) := by
  let lastN : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hlast_eq : (Fin.last N : Fin (N + 1)) = lastN.succ := Fin.ext (by dsimp [lastN]; omega)
  let q_lo : α → ℝ := fun s ↦ (w_s s).cum lastN.castSucc
  let q_hi : α → ℝ := fun s ↦ (w_s s).cum (Fin.last N)
  let d_s : α → ℝ := fun s ↦ (w_s s).step (Fin.last N)
  have h_bounds : ∀ s, d_s s / q_hi s ≤ zParam (w_s s) (Nat.succ_pos N) (Fin.last N) ∧
      zParam (w_s s) (Nat.succ_pos N) (Fin.last N) ≤ d_s s / q_lo s := by
    intro s
    let w := w_s s
    let t₁ := stationaryInv w (Nat.succ_pos N) (w.loc lastN.castSucc)
    let t₂ := stationaryInv w (Nat.succ_pos N) (w.loc (Fin.last N))
    have ht₁_nn : 0 ≤ t₁ := stationaryInv_nonneg w (Nat.succ_pos N) _
    have ht₁_le_t₂ : t₁ ≤ t₂ :=
      monotone_stationaryInv w (Nat.succ_pos N)
        (w.loc_strictMono (hlast_eq ▸ Fin.castSucc_lt_succ (i := lastN))).le
    have hz_eq : zParam w (Nat.succ_pos N) (Fin.last N) = t₂ - t₁ := by
      rw [hlast_eq, zParam_succ, ← hlast_eq]
    have hd_eq : d_s s = w.loc (Fin.last N) - w.loc lastN.castSucc := by
      change w.step (Fin.last N) = w.loc (Fin.last N) - w.loc lastN.castSucc
      rw [hlast_eq, w.step_succ, ← hlast_eq]
    have hdiff_eq : w.loc (Fin.last N) - w.loc lastN.castSucc =
        rampStep w (Nat.succ_pos N) (fun j ↦ stationaryInv w (Nat.succ_pos N) (w.loc j)) t₂ -
          rampStep w (Nat.succ_pos N) (fun j ↦ stationaryInv w (Nat.succ_pos N) (w.loc j)) t₁ := by
      rw [← stationaryTraj_eq_rampStep w (Nat.succ_pos N) (ht₁_nn.trans ht₁_le_t₂),
        ← stationaryTraj_eq_rampStep w (Nat.succ_pos N) ht₁_nn,
        stationaryTraj_stationaryInv w (Nat.succ_pos N) (w.loc_pos _).le,
        stationaryTraj_stationaryInv w (Nat.succ_pos N) (w.loc_pos _).le]
    have hlo_mul : q_lo s * (t₂ - t₁) ≤ d_s s := by
      rw [hd_eq, hdiff_eq, rampStep_def, rampStep_def, ← Finset.sum_sub_distrib,
        Fin.sum_univ_castSucc]
      have hlast_term :
          0 ≤ w.rate (Fin.last N) *
              max (t₂ - stationaryInv w (Nat.succ_pos N) (w.loc (Fin.last N)) +
                stationaryInv w (Nat.succ_pos N) (w.loc 0)) 0 -
            w.rate (Fin.last N) *
              max (t₁ - stationaryInv w (Nat.succ_pos N) (w.loc (Fin.last N)) +
                stationaryInv w (Nat.succ_pos N) (w.loc 0)) 0 := by
        rw [← mul_sub]
        exact mul_nonneg (w.rate_pos _).le (sub_nonneg.mpr (max_le_max_right 0 (by linarith)))
      have hinit_sum :
          q_lo s * (t₂ - t₁) ≤
            ∑ j : Fin N,
              (w.rate j.castSucc *
                  max (t₂ - stationaryInv w (Nat.succ_pos N) (w.loc j.castSucc) +
                    stationaryInv w (Nat.succ_pos N) (w.loc 0)) 0 -
                w.rate j.castSucc *
                  max (t₁ - stationaryInv w (Nat.succ_pos N) (w.loc j.castSucc) +
                    stationaryInv w (Nat.succ_pos N) (w.loc 0)) 0) := by
        have hq_def : q_lo s = ∑ j : Fin N, w.rate j.castSucc := by
          dsimp [q_lo, w]; rw [w.cum_def, cumRate_def]
          have heq_f : (Finset.univ.filter fun j : Fin (N + 1) ↦ j ≤ lastN.castSucc) =
              Finset.univ.image Fin.castSucc := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            refine Fin.lastCases ?_ (fun m ↦ ?_) k
            · simp only [Fin.le_def, Fin.val_last, Fin.val_castSucc, lastN]
              exact ⟨fun h ↦ by omega, fun ⟨m, hm⟩ ↦ absurd (congrArg Fin.val hm) m.isLt.ne⟩
            · simp only [Fin.castSucc_le_castSucc_iff, Fin.castSucc_inj]
              exact ⟨fun _ ↦ ⟨m, rfl⟩,
                fun _ ↦ Fin.le_def.mpr (by have := m.isLt; dsimp [lastN]; omega)⟩
          rw [heq_f, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)]
        rw [hq_def, Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj_le : stationaryInv w (Nat.succ_pos N) (w.loc j.castSucc) ≤ t₁ :=
          monotone_stationaryInv w (Nat.succ_pos N) (w.loc_strictMono.monotone
            (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_def.mpr (by
              have hj := j.isLt; dsimp [lastN]; omega))))
        have ht0_nn : 0 ≤ stationaryInv w (Nat.succ_pos N) (w.loc 0) :=
          stationaryInv_nonneg w (Nat.succ_pos N) _
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring_nf; rfl
      have h0_eq : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 := rfl
      simp only [h0_eq] at hlast_term hinit_sum ⊢; linarith
    have hhi_mul : d_s s ≤ q_hi s * (t₂ - t₁) := by
      rw [hd_eq, hdiff_eq]; exact rampStep_sub_le w (Nat.succ_pos N) _ ht₁_le_t₂
    rw [hz_eq]
    exact ⟨(div_le_iff₀' ((w_s s).cum_pos _)).mpr hhi_mul,
      (le_div_iff₀' ((w_s s).cum_pos _)).mpr hlo_mul⟩
  have hcum_lim : cumRate p₀ lastN.castSucc = cumRate (initVec p₀) lastN :=
    (cumRate_initVec p₀ lastN).symm
  have hq_lo_tend : Tendsto q_lo F (𝓝 (cumRate (initVec p₀) lastN)) := by
    rw [← hcum_lim]
    simpa only [Function.comp_def, q_lo, ParamSpace.cum_def, ParamSpace.rate_def] using
      ((continuous_apply lastN.castSucc).comp
        (continuous_cumRate.comp continuous_snd)).continuousAt.tendsto.comp hw
  have hq_hi_tend : Tendsto q_hi F (𝓝 (cumRate (initVec p₀) lastN)) := by
    have hcum_last : cumRate p₀ (Fin.last N) = cumRate (initVec p₀) lastN := by
      rw [← hcum_lim, hlast_eq, cumRate_succ, ← hlast_eq, hp₀_last, add_zero]
    rw [← hcum_last]
    simpa only [Function.comp_def, q_hi, ParamSpace.cum_def, ParamSpace.rate_def] using
      ((continuous_apply (Fin.last N)).comp
        (continuous_cumRate.comp continuous_snd)).continuousAt.tendsto.comp hw
  have hd_tend : Tendsto d_s F (𝓝 (stepDist a₀ (Fin.last N))) := by
    simpa only [Function.comp_def, d_s, ParamSpace.step_def, ParamSpace.loc_def] using
      ((continuous_apply (Fin.last N)).comp
        (continuous_stepDist.comp continuous_fst)).continuousAt.tendsto.comp hw
  have hq_pos : cumRate (initVec p₀) lastN ≠ 0 :=
    (cumRate_pos (fun j ↦ by simpa only [initVec_apply] using hp₀_pos j) lastN).ne'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hd_tend.div hq_hi_tend hq_pos) (hd_tend.div hq_lo_tend hq_pos)
    (fun s ↦ (h_bounds s).1) (fun s ↦ (h_bounds s).2)

/-- Convergence of the stationary trajectory `stationaryTraj (w_s s) _ t` to
`stationaryTraj w' hN t` as $p_{N+1} \to 0$ ($0 < N$). -/
theorem tendsto_stationaryTraj_of_last_eq_zero {N : ℕ} (hN : 0 < N)
    {a₀ p₀ : Fin (N + 1) → ℝ} (ha₀_pos : 0 < a₀ 0) (ha₀_mono : StrictMono a₀)
    (hp₀_pos : ∀ j : Fin N, 0 < p₀ j.castSucc) (hp₀_last : p₀ (Fin.last N) = 0)
    {α : Type*} {F : Filter α} {w_s : α → ParamSpace (N + 1)}
    (hw : Tendsto (fun s ↦ (w_s s).val) F (𝓝 (a₀, p₀)))
    {t_s : α → ℝ} {t₀ : ℝ} (ht : Tendsto t_s F (𝓝 t₀)) :
    Tendsto (fun s ↦ stationaryTraj (w_s s) (Nat.succ_pos N) (t_s s)) F
      (𝓝 (stationaryTraj (paramSpaceInit ha₀_pos ha₀_mono hp₀_pos) hN t₀)) := by
  let w' : ParamSpace N := paramSpaceInit ha₀_pos ha₀_mono hp₀_pos
  change Tendsto (fun s ↦ stationaryTraj (w_s s) (Nat.succ_pos N) (t_s s)) F
    (𝓝 (stationaryTraj w' hN t₀))
  let tVec : α → Fin (N + 1) → ℝ := fun s j ↦
    stationaryInv (w_s s) (Nat.succ_pos N) ((w_s s).loc j)
  let tLim : Fin (N + 1) → ℝ := Fin.snoc
    (fun j : Fin N ↦ stationaryInv w' hN (w'.loc j))
    (stationaryInv w' hN (w'.loc ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) +
      stepDist a₀ (Fin.last N) / cumRate (initVec p₀) ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)
  have htVec_tend : ∀ j : Fin (N + 1), Tendsto (fun s ↦ tVec s j) F (𝓝 (tLim j)) := by
    refine Fin.lastCases ?_ (fun j ↦ ?_)
    · have heq : (fun s ↦ tVec s (Fin.last N)) =
          fun s ↦ (∑ l : Fin N, zParam (w_s s) (Nat.succ_pos N) l.castSucc) +
            zParam (w_s s) (Nat.succ_pos N) (Fin.last N) := by
        ext s; dsimp [tVec]
        rw [← sum_le_zParam_eq_stationaryInv (w_s s) (Nat.succ_pos N) (Fin.last N)]
        have huniv : (Finset.univ.filter fun l : Fin (N + 1) ↦ l ≤ Fin.last N) = Finset.univ := by
          ext l; simp [Fin.le_last]
        rw [huniv, Fin.sum_univ_castSucc]
      have hsum_lim :
          Tendsto (fun s ↦ ∑ l : Fin N, zParam (w_s s) (Nat.succ_pos N) l.castSucc) F
            (𝓝 (stationaryInv w' hN (w'.loc ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩))) := by
        rw [← sum_le_zParam_eq_stationaryInv w' hN ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩]
        have huniv : (Finset.univ.filter fun l : Fin N ↦
            l ≤ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) = Finset.univ := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
          exact iff_true_intro (Nat.le_pred_of_lt l.isLt)
        rw [huniv]
        exact tendsto_finsetSum _ fun l _ ↦
          tendsto_zParam_castSucc_of_last_eq_zero hN ha₀_pos ha₀_mono hp₀_pos hp₀_last hw l
      rw [heq]
      simpa only [tLim, Fin.snoc_last] using
        hsum_lim.add (tendsto_zParam_last_of_last_eq_zero hN hp₀_pos hp₀_last hw)
    · have heq : (fun s ↦ tVec s j.castSucc) =
          fun s ↦ ∑ l : Fin N with l ≤ j, zParam (w_s s) (Nat.succ_pos N) l.castSucc := by
        ext s; dsimp [tVec]
        rw [← sum_le_zParam_eq_stationaryInv (w_s s) (Nat.succ_pos N) j.castSucc]
        exact sum_filter_le_castSucc (fun l ↦ zParam (w_s s) (Nat.succ_pos N) l) j
      rw [heq]
      change Tendsto (fun s ↦ ∑ l : Fin N with l ≤ j, zParam (w_s s) (Nat.succ_pos N) l.castSucc)
        F (𝓝 (tLim j.castSucc))
      rw [show tLim j.castSucc = stationaryInv w' hN (w'.loc j) from Fin.snoc_castSucc _ _ j,
        ← sum_le_zParam_eq_stationaryInv w' hN j]
      exact tendsto_finsetSum _ fun l _ ↦
        tendsto_zParam_castSucc_of_last_eq_zero hN ha₀_pos ha₀_mono hp₀_pos hp₀_last hw l
  have ht_ge0 : Tendsto (fun s ↦ max (t_s s) 0) F (𝓝 (max t₀ 0)) := ht.max tendsto_const_nhds
  let ramp_s : α → ℝ := fun s ↦ rampStep (w_s s) (Nat.succ_pos N) (tVec s) (max (t_s s) 0)
  have hramp_tend : Tendsto ramp_s F (𝓝 (stationaryTraj w' hN (max t₀ 0))) := by
    have hramp_lim :
        Tendsto ramp_s F
          (𝓝 (rampStep w' hN (fun j ↦ stationaryInv w' hN (w'.loc j)) (max t₀ 0))) := by
      simp_rw [ramp_s, rampStep_def, Fin.sum_univ_castSucc]
      have h0_eq : (0 : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).castSucc := rfl
      have ht0 : Tendsto (fun s ↦ tVec s 0) F (𝓝 (stationaryInv w' hN (w'.loc ⟨0, hN⟩))) := by
        have h := htVec_tend 0
        rw [h0_eq, show tLim (⟨0, hN⟩ : Fin N).castSucc = stationaryInv w' hN (w'.loc ⟨0, hN⟩) from
          Fin.snoc_castSucc _ _ ⟨0, hN⟩] at h; exact h
      have hinit :
          Tendsto (fun s ↦ ∑ j : Fin N, (w_s s).rate j.castSucc *
            max (max (t_s s) 0 - tVec s j.castSucc + tVec s 0) 0) F
            (𝓝 (∑ j : Fin N, w'.rate j *
              max (max t₀ 0 - stationaryInv w' hN (w'.loc j) +
                stationaryInv w' hN (w'.loc ⟨0, hN⟩)) 0)) := by
        refine tendsto_finsetSum _ fun j _ ↦ ?_
        have hrj : Tendsto (fun s ↦ (w_s s).rate j.castSucc) F (𝓝 (w'.rate j)) := by
          have hc := ((continuous_apply j.castSucc).comp continuous_snd).continuousAt.tendsto.comp
            hw
          rw [paramSpaceInit_rate, initVec_apply]
          simpa only [Function.comp_def, ParamSpace.rate_def] using hc
        have htj : Tendsto (fun s ↦ tVec s j.castSucc) F (𝓝 (stationaryInv w' hN (w'.loc j))) := by
          have h := htVec_tend j.castSucc
          rwa [show tLim j.castSucc = stationaryInv w' hN (w'.loc j) from
            Fin.snoc_castSucc _ _ j] at h
        exact hrj.mul (((ht_ge0.sub htj).add ht0).max tendsto_const_nhds)
      have hlast :
          Tendsto (fun s ↦ (w_s s).rate (Fin.last N) *
            max (max (t_s s) 0 - tVec s (Fin.last N) + tVec s 0) 0) F (𝓝 0) := by
        have hr_last : Tendsto (fun s ↦ (w_s s).rate (Fin.last N)) F (𝓝 0) := by
          simpa only [Function.comp_def, ParamSpace.rate_def, hp₀_last] using
            ((continuous_apply (Fin.last N)).comp continuous_snd).continuousAt.tendsto.comp hw
        have hm := ((ht_ge0.sub (htVec_tend (Fin.last N))).add ht0).max
          (tendsto_const_nhds (x := (0 : ℝ)))
        simpa only [zero_mul] using hr_last.mul hm
      have h0_mk : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 := rfl
      simpa only [h0_mk, add_zero] using hinit.add hlast
    rw [stationaryTraj_eq_rampStep w' hN (le_max_right t₀ 0)]; exact hramp_lim
  have hstat_tend :
      Tendsto (fun s ↦ stationaryTraj (w_s s) (Nat.succ_pos N) (max (t_s s) 0)) F
        (𝓝 (stationaryTraj w' hN (max t₀ 0))) :=
    hramp_tend.congr fun s ↦ (stationaryTraj_eq_rampStep (w_s s) (Nat.succ_pos N)
      (le_max_right (t_s s) 0)).symm
  have h_eq : ∀ s, stationaryTraj (w_s s) (Nat.succ_pos N) (t_s s) =
      stationaryTraj (w_s s) (Nat.succ_pos N) (max (t_s s) 0) := fun s ↦ by
    rcases le_or_gt (t_s s) 0 with hs | hs
    · rw [stationaryTraj_of_nonpos _ _ hs, max_eq_right hs, stationaryTraj_zero]
    · rw [max_eq_left hs.le]
  have h_eq0 : stationaryTraj w' hN t₀ = stationaryTraj w' hN (max t₀ 0) := by
    rcases le_or_gt t₀ 0 with ht0 | ht0
    · rw [stationaryTraj_of_nonpos _ _ ht0, max_eq_right ht0, stationaryTraj_zero]
    · rw [max_eq_left ht0.le]
  rw [h_eq0]; exact hstat_tend.congr fun s ↦ (h_eq s).symm

/-- Convergence of `chiPos (w_s s) _ i.castSucc` to `chiPos w' hN i` as $p_{N+1} \to 0$
($0 < N$). -/
theorem tendsto_chiPos_castSucc_of_last_eq_zero {N : ℕ} (hN : 0 < N)
    {a₀ p₀ : Fin (N + 1) → ℝ} (ha₀_pos : 0 < a₀ 0) (ha₀_mono : StrictMono a₀)
    (hp₀_pos : ∀ j : Fin N, 0 < p₀ j.castSucc) (hp₀_last : p₀ (Fin.last N) = 0)
    {α : Type*} {F : Filter α} {w_s : α → ParamSpace (N + 1)}
    (hw : Tendsto (fun s ↦ (w_s s).val) F (𝓝 (a₀, p₀))) (i : Fin N) :
    Tendsto (fun s ↦ chiPos (w_s s) (Nat.succ_pos N) i.castSucc) F
      (𝓝 (chiPos (paramSpaceInit ha₀_pos ha₀_mono hp₀_pos) hN i)) := by
  let w' : ParamSpace N := paramSpaceInit ha₀_pos ha₀_mono hp₀_pos
  have hinv : ∀ k : Fin N,
      Tendsto (fun s ↦ stationaryInv (w_s s) (Nat.succ_pos N) ((w_s s).loc k.castSucc)) F
        (𝓝 (stationaryInv w' hN (w'.loc k))) := fun k ↦ by
    have heq : (fun s ↦ stationaryInv (w_s s) (Nat.succ_pos N) ((w_s s).loc k.castSucc)) =
        fun s ↦ ∑ l : Fin N with l ≤ k, zParam (w_s s) (Nat.succ_pos N) l.castSucc := by
      ext s
      rw [← sum_le_zParam_eq_stationaryInv (w_s s) (Nat.succ_pos N) k.castSucc]
      exact sum_filter_le_castSucc (fun l ↦ zParam (w_s s) (Nat.succ_pos N) l) k
    rw [heq, ← sum_le_zParam_eq_stationaryInv w' hN k]
    exact tendsto_finsetSum _ fun l _ ↦
      tendsto_zParam_castSucc_of_last_eq_zero hN ha₀_pos ha₀_mono hp₀_pos hp₀_last hw l
  have h0_eq : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).castSucc := rfl
  simp_rw [chiPos_def, h0_eq]
  exact tendsto_stationaryTraj_of_last_eq_zero hN ha₀_pos ha₀_mono hp₀_pos hp₀_last hw
    ((hinv ⟨0, hN⟩).add (hinv i))

end ParameterContinuityAndLimits

/-! ### 4. Non-empty interior of regions $P_G$ and Open Question predicates -/

section NonemptyInteriorAndOpenQuestion

private noncomputable def strictParamRegion {N : ℕ} (G : DCGraph N) (hN : 0 < N) :
    Set (ParamSpace N) :=
  {w : ParamSpace N |
    (∀ e ∈ G.edges, (∑ l : Fin N with e.src < l ∧ l ≤ e.dst, zParam w hN l) < zParam w hN ⟨0, hN⟩) ∧
      ∀ e : DirectedEdge N, e ∉ G.edges →
        zParam w hN ⟨0, hN⟩ < ∑ l : Fin N with e.src < l ∧ l ≤ e.dst, zParam w hN l}

private lemma isOpen_strictParamRegion {N : ℕ} (G : DCGraph N) (hN : 0 < N) :
    IsOpen (strictParamRegion G hN) := by
  have heq : strictParamRegion G hN =
      (⋂ e : {e : DirectedEdge N // e ∈ G.edges},
          {w : ParamSpace N |
            (∑ l : Fin N with e.1.src < l ∧ l ≤ e.1.dst, zParam w hN l) < zParam w hN ⟨0, hN⟩}) ∩
        (⋂ e : {e : DirectedEdge N // e ∉ G.edges},
          {w : ParamSpace N |
            zParam w hN ⟨0, hN⟩ < ∑ l : Fin N with e.1.src < l ∧ l ≤ e.1.dst, zParam w hN l}) := by
    ext w; simp [strictParamRegion, Set.mem_iInter, Set.mem_inter_iff]
  rw [heq]
  exact (isOpen_iInter_of_finite fun e ↦ isOpen_lt
      (continuous_finsetSum _ fun l _ ↦ continuous_zParam_apply hN l)
      (continuous_zParam_apply hN ⟨0, hN⟩)).inter
    (isOpen_iInter_of_finite fun e ↦ isOpen_lt (continuous_zParam_apply hN ⟨0, hN⟩)
      (continuous_finsetSum _ fun l _ ↦ continuous_zParam_apply hN l))

private lemma strictParamRegion_subset_paramRegion {N : ℕ} (G : DCGraph N) (hN : 0 < N) :
    strictParamRegion G hN ⊆ paramRegion G hN := by
  intro w ⟨h1, h2⟩
  rw [mem_paramRegion_iff]; apply DCGraph.ext; ext e
  rw [DCGraph.mem_edges_iff_adj, adj_stationaryDCGraph_iff_zParam, and_iff_right e.src_lt_dst]
  exact ⟨fun hlt ↦ by by_contra he; exact absurd (lt_trans hlt (h2 e he)) (lt_irrefl _),
    fun he ↦ h1 e he⟩

private lemma mem_interior_paramRegion_of_strict {N : ℕ} {G : DCGraph N} {hN : 0 < N}
    {w : ParamSpace N}
    (h1 : ∀ e ∈ G.edges,
      (∑ l : Fin N with e.src < l ∧ l ≤ e.dst, zParam w hN l) < zParam w hN ⟨0, hN⟩)
    (h2 : ∀ e : DirectedEdge N, e ∉ G.edges →
      zParam w hN ⟨0, hN⟩ < ∑ l : Fin N with e.src < l ∧ l ≤ e.dst, zParam w hN l) :
    w ∈ interior (paramRegion G hN) := by
  have hw : w ∈ strictParamRegion G hN := ⟨h1, h2⟩
  rw [← (isOpen_strictParamRegion G hN).interior_eq] at hw
  exact interior_mono (strictParamRegion_subset_paramRegion G hN) hw

private lemma exists_mem_interior_strict_of_nonempty {N : ℕ} (G : DCGraph N) (hN : 0 < N)
    (hne : (interior (paramRegion G hN)).Nonempty) :
    ∃ w : ParamSpace N,
      (∀ e ∈ G.edges,
        (∑ l : Fin N with e.src < l ∧ l ≤ e.dst, zParam w hN l) < zParam w hN ⟨0, hN⟩) ∧
        ∀ e : DirectedEdge N, e ∉ G.edges →
          zParam w hN ⟨0, hN⟩ < ∑ l : Fin N with e.src < l ∧ l ≤ e.dst, zParam w hN l := by
  obtain ⟨w₀, hw₀_int⟩ := hne
  let d₀ : Fin N → ℝ := w₀.step
  let δ : ℝ → Fin N → ℝ := fun t ↦ Function.update d₀ ⟨0, hN⟩ (d₀ ⟨0, hN⟩ - t)
  have hδ_pos : ∀ t : ℝ, t < d₀ ⟨0, hN⟩ → ∀ k : Fin N, 0 < δ t k := fun t ht k ↦ by
    dsimp [δ]
    by_cases hk : k = ⟨0, hN⟩
    · subst hk; rw [Function.update_self]; exact sub_pos.mpr ht
    · rw [Function.update_of_ne hk]; exact w₀.step_pos k
  let f : {t : ℝ // t < d₀ ⟨0, hN⟩} → ParamSpace N :=
    fun t ↦ ParamSpace.ofStepRate (δ t.1) w₀.rate (hδ_pos t.1 t.2) w₀.rate_pos
  have hf_cont : Continuous f := by
    have hc_d : Continuous (fun t : {t : ℝ // t < d₀ ⟨0, hN⟩} ↦ δ t.1) :=
      continuous_pi fun k ↦ by
        dsimp [δ]
        by_cases hk : k = ⟨0, hN⟩
        · subst hk; simp only [Function.update_self]
          exact continuous_const.sub continuous_subtype_val
        · simp only [Function.update_of_ne hk]; exact continuous_const
    have hf_eq : f = fun t ↦ ⟨(partialSumDist (δ t.1), w₀.rate),
        mem_paramSpace_iff_stepDist.mpr ⟨by simpa using hδ_pos t.1 t.2, w₀.rate_pos⟩⟩ :=
      funext fun t ↦ ParamSpace.ofStepRate_def _ _ _ _
    rw [hf_eq]
    exact ((continuous_partialSumDist.comp hc_d).prodMk continuous_const).subtype_mk _
  have hf_zero : f ⟨0, w₀.step_pos ⟨0, hN⟩⟩ = w₀ := by
    apply ParamSpace.ext
    · rw [ParamSpace.ofStepRate_loc]
      have hd_eq : δ 0 = w₀.step := by
        ext k; dsimp [δ]
        by_cases hk : k = ⟨0, hN⟩
        · subst hk; simp [d₀]
        · rw [Function.update_of_ne hk]
      rw [hd_eq, w₀.partialSumDist_step]
    · rw [ParamSpace.ofStepRate_rate]
  have hU_open : IsOpen (f ⁻¹' interior (paramRegion G hN)) :=
    hf_cont.isOpen_preimage _ isOpen_interior
  have h0_mem : (⟨0, w₀.step_pos ⟨0, hN⟩⟩ : {t : ℝ // t < d₀ ⟨0, hN⟩}) ∈
      f ⁻¹' interior (paramRegion G hN) := by
    simpa only [Set.mem_preimage, hf_zero] using hw₀_int
  have hU_nhds : (Subtype.val '' (f ⁻¹' interior (paramRegion G hN))) ∈ 𝓝 (0 : ℝ) :=
    ((isOpen_Iio : IsOpen (Iio (d₀ ⟨0, hN⟩))).isOpenMap_subtype_val _ hU_open).mem_nhds
      ⟨⟨0, w₀.step_pos ⟨0, hN⟩⟩, h0_mem, rfl⟩
  have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Subtype.val '' (f ⁻¹' interior (paramRegion G hN)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_mem hU_nhds
  obtain ⟨t, ⟨⟨t', ht_lt⟩, hw_int, ht'_eq⟩, ht_pos⟩ :=
    (hev_mem.and eventually_mem_nhdsWithin).exists
  have ht'_pos : 0 < t' := by change t' = t at ht'_eq; rw [ht'_eq]; exact ht_pos
  let w : ParamSpace N := f ⟨t', ht_lt⟩
  have hw_mem : w ∈ paramRegion G hN := interior_subset hw_int
  have hw₀_mem : w₀ ∈ paramRegion G hN := interior_subset hw₀_int
  refine ⟨w, fun e he ↦ ?_, fun e he ↦ ?_⟩
  · have hadj : (stationaryDCGraph w hN).adj e.src e.dst := by
      rw [mem_paramRegion_iff.mp hw_mem, ← DCGraph.mem_edges_iff_adj]; exact he
    exact ((adj_stationaryDCGraph_iff_zParam w hN e.src e.dst).mp hadj).2
  · have hz_eq := zParam_eq_zFormula_of_mem_paramRegion hw_mem
    have hz₀_eq := zParam_eq_zFormula_of_mem_paramRegion hw₀_mem
    have hnot_adj₀ : ¬ (stationaryDCGraph w₀ hN).adj e.src e.dst := by
      rw [mem_paramRegion_iff.mp hw₀_mem, ← DCGraph.mem_edges_iff_adj]; exact he
    have hle₀ : zFormula G w₀ hN ⟨0, hN⟩ ≤ edgeZFormula G w₀ hN e := by
      rw [← hz₀_eq ⟨0, hN⟩, edgeZFormula_eq_sum]; simp_rw [← hz₀_eq]
      rw [adj_stationaryDCGraph_iff_zParam] at hnot_adj₀; push Not at hnot_adj₀
      exact hnot_adj₀ e.src_lt_dst
    have htilde₀ : zFormula G w₀ hN ⟨0, hN⟩ ≤ tildeEdgeZFormula G w₀ hN e :=
      (zFormula_zero_le_tildeEdgeZFormula_iff G w₀ hN e).mpr hle₀
    have hrate : w.rate = w₀.rate := ParamSpace.ofStepRate_rate _ _ _ _
    have hstep : w.step = δ t' := ParamSpace.ofStepRate_step _ _ _ _
    have htilde_eq : tildeEdgeZFormula G w hN e = tildeEdgeZFormula G w₀ hN e := by
      rw [tildeEdgeZFormula_eq_sum_fEdgeCoeff, tildeEdgeZFormula_eq_sum_fEdgeCoeff]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hl_ne : l ≠ ⟨0, hN⟩ := fun h ↦ by
        have hlt : e.src.val < l.val := Fin.lt_def.mp hl
        have hval : l.val = 0 := congrArg Fin.val h
        omega
      have hs_eq : w.step l = w₀.step l := by
        rw [hstep]; dsimp [δ, d₀]; exact Function.update_of_ne hl_ne _ _
      rw [fEdgeCoeff_def, fEdgeCoeff_def, hrate, hs_eq]
    have hz0_lt : zFormula G w hN ⟨0, hN⟩ < zFormula G w₀ hN ⟨0, hN⟩ := by
      rw [zFormula_zero_eq_sum_f1Coeff, zFormula_zero_eq_sum_f1Coeff]
      have hf_eq : ∀ l : Fin N, f1Coeff G w hN l = f1Coeff G w₀ hN l := fun l ↦ by
        rw [f1Coeff_def, f1Coeff_def, hrate]
      have hterm_eq : ∀ l : Fin N, l ≠ ⟨0, hN⟩ →
          f1Coeff G w hN l * w.step l = f1Coeff G w₀ hN l * w₀.step l := fun l hl ↦ by
        have hs_eq : w.step l = w₀.step l := by
          rw [hstep]; dsimp [δ, d₀]; exact Function.update_of_ne hl _ _
        rw [hf_eq l, hs_eq]
      have hs0_lt : w.step ⟨0, hN⟩ < w₀.step ⟨0, hN⟩ := by
        rw [hstep]; dsimp [δ, d₀]; rw [Function.update_self]; linarith
      refine Finset.sum_lt_sum (fun l _ ↦ ?_) ⟨⟨0, hN⟩, Finset.mem_univ _, ?_⟩
      · by_cases hl0 : l = ⟨0, hN⟩
        · subst hl0; rw [hf_eq]
          exact mul_le_mul_of_nonneg_left hs0_lt.le (f1Coeff_nonneg G w₀ hN ⟨0, hN⟩)
        · exact (hterm_eq l hl0).le
      · rw [hf_eq]; exact mul_lt_mul_of_pos_left hs0_lt (f1Coeff_zero_pos G w₀ hN)
    have hstrict : zFormula G w hN ⟨0, hN⟩ < edgeZFormula G w hN e :=
      (zFormula_zero_lt_tildeEdgeZFormula_iff G w hN e).mp
        (hz0_lt.trans_le (htilde₀.trans_eq htilde_eq.symm))
    rw [edgeZFormula_eq_sum] at hstrict; simpa only [← hz_eq] using hstrict

private lemma directedEdge_eq_castSucc_of_dst_eq {N : ℕ} (e : DirectedEdge (N + 1)) {j : Fin N}
    (hdst : e.dst = j.castSucc) : ∃ e' : DirectedEdge N, e'.castSucc = e := by
  obtain ⟨i, hi⟩ : ∃ i : Fin N, i.castSucc = e.src :=
    Fin.exists_castSucc_eq.mpr ((lt_trans e.src_lt_dst (hdst ▸ Fin.castSucc_lt_last j)).ne)
  have hij : i < j := by rw [← Fin.castSucc_lt_castSucc_iff, hi, ← hdst]; exact e.src_lt_dst
  exact ⟨DirectedEdge.mk' i j hij, DirectedEdge.ext
    (by rw [DirectedEdge.src_castSucc, DirectedEdge.src_mk', hi])
    (by rw [DirectedEdge.dst_castSucc, DirectedEdge.dst_mk', hdst])⟩

private lemma inductive_step_nonempty_interior_paramRegion {N : ℕ} (hN : 0 < N)
    (ih : ∀ G' : DCGraph N, (interior (paramRegion G' hN)).Nonempty)
    (G : DCGraph (N + 1)) :
    (interior (paramRegion G (Nat.succ_pos N))).Nonempty := by
  obtain ⟨w', hw'_lt, hw'_gt⟩ := exists_mem_interior_strict_of_nonempty G.restrictInit hN
    (ih G.restrictInit)
  have hw'_mem : w' ∈ paramRegion G.restrictInit hN :=
    strictParamRegion_subset_paramRegion G.restrictInit hN ⟨hw'_lt, hw'_gt⟩
  let lastN : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  let S_edge : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ G.adj i.castSucc (Fin.last N)
  have ha_N_exists : ∃ a_N : ℝ, w'.loc lastN < a_N ∧
      (∀ i : Fin N, G.adj i.castSucc (Fin.last N) → a_N < chiPos w' hN i) ∧
      (∀ i : Fin N, ¬ G.adj i.castSucc (Fin.last N) → chiPos w' hN i < a_N) := by
    by_cases hS : S_edge.Nonempty
    · let i₀ : Fin N := S_edge.min' hS
      have hi₀_adj : G.adj i₀.castSucc (Fin.last N) :=
        (Finset.mem_filter.mp (S_edge.min'_mem hS)).2
      have hadj_iff : ∀ i : Fin N, G.adj i.castSucc (Fin.last N) ↔ i₀ ≤ i := fun i ↦
        ⟨fun hi ↦ S_edge.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩),
          fun hle ↦ G.adj_mono_nested (Fin.castSucc_le_castSucc_iff.mpr hle)
            (Fin.castSucc_lt_last i) le_rfl hi₀_adj⟩
      have hloc_lt_chi₀ : w'.loc lastN < chiPos w' hN i₀ := by
        rcases eq_or_lt_of_le (Fin.le_def.mpr (by dsimp [lastN]; omega) : i₀ ≤ lastN) with
            heq | hlt
        · rw [heq]
          have hcar := isCarTrajectory_stationaryTraj w' hN
          have h0_pos : 0 < stationaryInv w' hN (w'.loc ⟨0, hN⟩) :=
            stationaryInv_pos w' hN (w'.loc_pos ⟨0, hN⟩)
          have hlast_nn : 0 ≤ stationaryInv w' hN (w'.loc lastN) := stationaryInv_nonneg w' hN _
          have ht_le : 0 ≤ stationaryInv w' hN (w'.loc ⟨0, hN⟩) +
              stationaryInv w' hN (w'.loc lastN) := add_nonneg h0_pos.le hlast_nn
          have ht_lt : stationaryInv w' hN (w'.loc lastN) <
              stationaryInv w' hN (w'.loc ⟨0, hN⟩) + stationaryInv w' hN (w'.loc lastN) :=
            lt_add_of_pos_left _ h0_pos
          calc w'.loc lastN = stationaryTraj w' hN (stationaryInv w' hN (w'.loc lastN)) :=
                (stationaryTraj_stationaryInv w' hN (w'.loc_pos lastN).le).symm
            _ < stationaryTraj w' hN
                  (stationaryInv w' hN (w'.loc ⟨0, hN⟩) + stationaryInv w' hN (w'.loc lastN)) :=
                hcar.strictMonoOn hlast_nn ht_le ht_lt
            _ = chiPos w' hN lastN := rfl
        · have hadj' : G.restrictInit.adj i₀ lastN := by
            rw [DCGraph.adj_restrictInit]
            exact G.adj_mono_nested le_rfl (Fin.castSucc_lt_castSucc_iff.mpr hlt)
              (Fin.castSucc_lt_last lastN).le hi₀_adj
          rw [← mem_paramRegion_iff.mp hw'_mem] at hadj'
          exact (w_loc_lt_chiPos_iff_adj w' hN hlt).mpr hadj'
      by_cases hi₀0 : i₀.val = 0
      · have hi₀_eq : i₀ = ⟨0, hN⟩ := Fin.ext hi₀0
        refine ⟨(w'.loc lastN + chiPos w' hN i₀) / 2, by linarith,
          fun i hi ↦ lt_of_lt_of_le (by linarith)
            ((strictMono_chiPos w' hN).monotone ((hadj_iff i).mp hi)),
          fun i hi ↦ ?_⟩
        have hnot : ¬ i₀ ≤ i := mt (hadj_iff i).mpr hi
        rw [hi₀_eq, not_le] at hnot
        have hlt0 := Fin.lt_def.mp hnot; simp only at hlt0; omega
      · let ip : Fin N := ⟨i₀.val - 1, by omega⟩
        have hip_lt : ip < i₀ := Fin.lt_def.mpr (by dsimp [ip]; omega)
        have hL_lt : max (w'.loc lastN) (chiPos w' hN ip) < chiPos w' hN i₀ :=
          max_lt hloc_lt_chi₀ (strictMono_chiPos w' hN hip_lt)
        let a_mid := (max (w'.loc lastN) (chiPos w' hN ip) + chiPos w' hN i₀) / 2
        have hL_lt_mid : max (w'.loc lastN) (chiPos w' hN ip) < a_mid := by dsimp [a_mid]; linarith
        have hmid_lt_U : a_mid < chiPos w' hN i₀ := by dsimp [a_mid]; linarith
        refine ⟨a_mid, (le_max_left _ _).trans_lt hL_lt_mid,
          fun i hi ↦ hmid_lt_U.trans_le ((strictMono_chiPos w' hN).monotone ((hadj_iff i).mp hi)),
          fun i hi ↦ ?_⟩
        have hnot : i < i₀ := not_le.mp (mt (hadj_iff i).mpr hi)
        have hle_ip : i ≤ ip := Fin.le_def.mpr (by have := Fin.lt_def.mp hnot; dsimp [ip]; omega)
        exact ((strictMono_chiPos w' hN).monotone hle_ip).trans_lt
          ((le_max_right _ _).trans_lt hL_lt_mid)
    · have hno : ∀ i : Fin N, ¬ G.adj i.castSucc (Fin.last N) := fun i hi ↦
        hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let a_N := max (w'.loc lastN) (chiPos w' hN lastN) + 1
      refine ⟨a_N, by linarith [le_max_left (w'.loc lastN) (chiPos w' hN lastN)],
        fun i hi ↦ absurd hi (hno i), fun i _ ↦ ?_⟩
      have hle_last : i ≤ lastN := Fin.le_def.mpr (by have := i.isLt; dsimp [lastN]; omega)
      have hchi_le : chiPos w' hN i ≤ chiPos w' hN lastN :=
        (strictMono_chiPos w' hN).monotone hle_last
      linarith [le_max_right (w'.loc lastN) (chiPos w' hN lastN)]
  obtain ⟨a_N, ha_N_gt, ha_N_adj, ha_N_nadj⟩ := ha_N_exists
  let a_full : Fin (N + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) w'.loc a_N
  have ha_full_pos : 0 < a_full 0 := by
    have h0 : (0 : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).castSucc := rfl
    rw [h0]; change 0 < Fin.snoc (α := fun _ ↦ ℝ) w'.loc a_N (⟨0, hN⟩ : Fin N).castSucc
    rw [Fin.snoc_castSucc]; exact w'.loc_pos ⟨0, hN⟩
  have ha_full_mono : StrictMono a_full := by
    intro i j hij
    rcases Fin.lastCases (motive := fun x ↦ (∃ k : Fin N, x = k.castSucc) ∨ x = Fin.last N)
        (Or.inr rfl) (fun k ↦ Or.inl ⟨k, rfl⟩) j with ⟨j', rfl⟩ | rfl
    · rcases Fin.lastCases (motive := fun x ↦ (∃ k : Fin N, x = k.castSucc) ∨ x = Fin.last N)
          (Or.inr rfl) (fun k ↦ Or.inl ⟨k, rfl⟩) i with ⟨i', rfl⟩ | rfl
      · dsimp [a_full]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact w'.loc_strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)
      · exact absurd ((Fin.castSucc_lt_last j').trans hij) (lt_irrefl _)
    · rcases Fin.lastCases (motive := fun x ↦ (∃ k : Fin N, x = k.castSucc) ∨ x = Fin.last N)
          (Or.inr rfl) (fun k ↦ Or.inl ⟨k, rfl⟩) i with ⟨i', rfl⟩ | rfl
      · dsimp [a_full]; rw [Fin.snoc_castSucc, Fin.snoc_last]
        have hle : i' ≤ lastN := Fin.le_def.mpr (by have := i'.isLt; dsimp [lastN]; omega)
        exact (w'.loc_strictMono.monotone hle).trans_lt ha_N_gt
      · exact absurd hij (lt_irrefl _)
  let p₀ : Fin (N + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) w'.rate 0
  have hp₀_pos : ∀ j : Fin N, 0 < p₀ j.castSucc := fun j ↦ by
    dsimp [p₀]; rw [Fin.snoc_castSucc]; exact w'.rate_pos j
  have hp₀_last : p₀ (Fin.last N) = 0 := Fin.snoc_last _ _
  let w_eps : ℝ → ParamSpace (N + 1) := fun t ↦
    if ht : 0 < t then
      ⟨(a_full, Fin.snoc (α := fun _ ↦ ℝ) w'.rate t), mem_paramSpace_iff.mpr
        ⟨fun k ↦ ha_full_pos.trans_le (ha_full_mono.monotone (Fin.zero_le k)), ha_full_mono,
          Fin.lastCases (by simpa only [Fin.snoc_last] using ht)
            fun j ↦ by simpa only [Fin.snoc_castSucc] using w'.rate_pos j⟩⟩
    else
      ⟨(a_full, Fin.snoc (α := fun _ ↦ ℝ) w'.rate 1), mem_paramSpace_iff.mpr
        ⟨fun k ↦ ha_full_pos.trans_le (ha_full_mono.monotone (Fin.zero_le k)), ha_full_mono,
          Fin.lastCases (by simpa only [Fin.snoc_last] using zero_lt_one)
            fun j ↦ by simpa only [Fin.snoc_castSucc] using w'.rate_pos j⟩⟩
  have hw_eps_tend : Tendsto (fun t : ℝ ↦ (w_eps t).val) (𝓝[>] (0 : ℝ)) (𝓝 (a_full, p₀)) := by
    have hev_eq : (fun t : ℝ ↦ (w_eps t).val) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t ↦ (a_full, Fin.snoc (α := fun _ ↦ ℝ) w'.rate t) := by
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      have hpos : 0 < t := ht
      change (w_eps t).val = (a_full, Fin.snoc (α := fun _ ↦ ℝ) w'.rate t)
      dsimp [w_eps]; rw [dite_eq_left hpos]
    refine Tendsto.congr' hev_eq.symm ?_
    have hc_p : Continuous (fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) w'.rate t) := by
      refine continuous_pi (Fin.lastCases ?_ fun j ↦ ?_)
      · change Continuous (fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) w'.rate t (Fin.last N))
        simp_rw [Fin.snoc_last]; exact continuous_id
      · change Continuous (fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) w'.rate t j.castSucc)
        simp_rw [Fin.snoc_castSucc]; exact continuous_const
    have hprod : Tendsto (fun t : ℝ ↦ (a_full, Fin.snoc (α := fun _ ↦ ℝ) w'.rate t)) (𝓝[>] (0 : ℝ))
        (𝓝 a_full ×ˢ 𝓝 (Fin.snoc (α := fun _ ↦ ℝ) w'.rate 0)) :=
      tendsto_const_nhds.prodMk (hc_p.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rwa [← nhds_prod_eq] at hprod
  have hw'_eq : paramSpaceInit ha_full_pos ha_full_mono hp₀_pos = w' := by
    apply ParamSpace.ext <;> ext j <;> simp [paramSpaceInit, a_full, p₀]
  have htend_zero : Tendsto (fun t : ℝ ↦ zParam (w_eps t) (Nat.succ_pos N) 0) (𝓝[>] 0)
      (𝓝 (zParam w' hN ⟨0, hN⟩)) := by
    have h0_eq : (0 : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).castSucc := rfl
    rw [h0_eq]; simpa only [hw'_eq] using tendsto_zParam_castSucc_of_last_eq_zero hN ha_full_pos
      ha_full_mono hp₀_pos hp₀_last hw_eps_tend ⟨0, hN⟩
  have htend_edge : ∀ e : DirectedEdge N,
      Tendsto (fun t : ℝ ↦ ∑ l : Fin (N + 1) with e.castSucc.src < l ∧ l ≤ e.castSucc.dst,
        zParam (w_eps t) (Nat.succ_pos N) l) (𝓝[>] 0)
        (𝓝 (∑ l : Fin N with e.src < l ∧ l ≤ e.dst, zParam w' hN l)) := fun e ↦ by
    have heq_sum : ∀ t : ℝ,
        (∑ l : Fin (N + 1) with e.castSucc.src < l ∧ l ≤ e.castSucc.dst,
          zParam (w_eps t) (Nat.succ_pos N) l) =
          ∑ l : Fin N with e.src < l ∧ l ≤ e.dst,
            zParam (w_eps t) (Nat.succ_pos N) l.castSucc := fun t ↦ by
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
      simp only [DirectedEdge.src_castSucc, DirectedEdge.dst_castSucc,
        Fin.castSucc_lt_castSucc_iff, Fin.castSucc_le_castSucc_iff]
      rw [ite_eq_right (fun h ↦ (Fin.castSucc_lt_last e.dst).not_ge h.2), add_zero]
    simp_rw [heq_sum]
    exact tendsto_finsetSum _ fun l _ ↦ by
      simpa only [hw'_eq] using tendsto_zParam_castSucc_of_last_eq_zero hN ha_full_pos
        ha_full_mono hp₀_pos hp₀_last hw_eps_tend l
  have hev_init_lt : ∀ e : DirectedEdge N, e ∈ G.restrictInit.edges → ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (∑ l : Fin (N + 1) with e.castSucc.src < l ∧ l ≤ e.castSucc.dst,
        zParam (w_eps t) (Nat.succ_pos N) l) < zParam (w_eps t) (Nat.succ_pos N) 0 :=
    fun e he ↦ (htend_edge e).eventually_lt htend_zero (hw'_lt e he)
  have hev_init_gt : ∀ e : DirectedEdge N, e ∉ G.restrictInit.edges → ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      zParam (w_eps t) (Nat.succ_pos N) 0 <
        ∑ l : Fin (N + 1) with e.castSucc.src < l ∧ l ≤ e.castSucc.dst,
          zParam (w_eps t) (Nat.succ_pos N) l :=
    fun e he ↦ htend_zero.eventually_lt (htend_edge e) (hw'_gt e he)
  have hev_last_chi : ∀ i : Fin N, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      if G.adj i.castSucc (Fin.last N) then a_N < chiPos (w_eps t) (Nat.succ_pos N) i.castSucc
      else chiPos (w_eps t) (Nat.succ_pos N) i.castSucc < a_N := fun i ↦ by
    have htend_chi := tendsto_chiPos_castSucc_of_last_eq_zero hN ha_full_pos ha_full_mono
      hp₀_pos hp₀_last hw_eps_tend i
    rw [hw'_eq] at htend_chi
    split_ifs with hadj
    · exact tendsto_const_nhds.eventually_lt htend_chi (ha_N_adj i hadj)
    · exact htend_chi.eventually_lt tendsto_const_nhds (ha_N_nadj i hadj)
  have hev_all : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      0 < t ∧
      (∀ e ∈ G.restrictInit.edges,
        (∑ l : Fin (N + 1) with e.castSucc.src < l ∧ l ≤ e.castSucc.dst,
          zParam (w_eps t) (Nat.succ_pos N) l) < zParam (w_eps t) (Nat.succ_pos N) 0) ∧
      (∀ e : DirectedEdge N, e ∉ G.restrictInit.edges →
        zParam (w_eps t) (Nat.succ_pos N) 0 <
          ∑ l : Fin (N + 1) with e.castSucc.src < l ∧ l ≤ e.castSucc.dst,
            zParam (w_eps t) (Nat.succ_pos N) l) ∧
      (∀ i : Fin N,
        if G.adj i.castSucc (Fin.last N) then a_N < chiPos (w_eps t) (Nat.succ_pos N) i.castSucc
        else chiPos (w_eps t) (Nat.succ_pos N) i.castSucc < a_N) := by
    refine (eventually_mem_nhdsWithin).and ((Filter.eventually_all.mpr fun e ↦ ?_).and
      ((Filter.eventually_all.mpr fun e ↦ ?_).and (Filter.eventually_all.mpr hev_last_chi)))
    · by_cases he : e ∈ G.restrictInit.edges
      · exact (hev_init_lt e he).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ absurd h he
    · by_cases he : e ∈ G.restrictInit.edges
      · exact Eventually.of_forall fun _ h ↦ absurd he h
      · exact (hev_init_gt e he).mono fun _ h _ ↦ h
  obtain ⟨t, ht_pos, ht_init_lt, ht_init_gt, ht_last_chi⟩ := hev_all.exists
  let w := w_eps t
  have hw_loc_last : w.loc (Fin.last N) = a_N := by
    change (w_eps t).loc (Fin.last N) = a_N
    dsimp [w_eps]; rw [dite_eq_left ht_pos, ParamSpace.mk_loc]
    exact Fin.snoc_last (α := fun _ ↦ ℝ) a_N w'.loc
  have h0_fin : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 := rfl
  refine ⟨w, mem_interior_paramRegion_of_strict (fun e he ↦ ?_) (fun e he ↦ ?_)⟩
  · rcases Fin.lastCases (motive := fun x ↦ (∃ k : Fin N, x = k.castSucc) ∨ x = Fin.last N)
        (Or.inr rfl) (fun k ↦ Or.inl ⟨k, rfl⟩) e.dst with ⟨j, hdst⟩ | hdst
    · obtain ⟨e', he'_cast⟩ := directedEdge_eq_castSucc_of_dst_eq e hdst
      have he'_mem : e' ∈ G.restrictInit.edges := by
        rw [DCGraph.mem_edges_restrictInit, he'_cast]; exact he
      have hlt := ht_init_lt e' he'_mem
      rw [he'_cast] at hlt; simpa only [h0_fin] using hlt
    · obtain ⟨i, hi⟩ : ∃ i : Fin N, i.castSucc = e.src :=
        Fin.exists_castSucc_eq.mpr ((hdst ▸ e.src_lt_dst).ne)
      have hadj : G.adj i.castSucc (Fin.last N) := by
        rw [hi, ← hdst, ← DCGraph.mem_edges_iff_adj]; exact he
      have hchi := ht_last_chi i; rw [ite_eq_left hadj, ← hw_loc_last] at hchi
      have hadj_stat : (stationaryDCGraph w (Nat.succ_pos N)).adj i.castSucc (Fin.last N) :=
        (w_loc_lt_chiPos_iff_adj w (Nat.succ_pos N) (Fin.castSucc_lt_last i)).mp hchi
      rw [hi, ← hdst] at hadj_stat
      exact ((adj_stationaryDCGraph_iff_zParam w (Nat.succ_pos N) e.src e.dst).mp hadj_stat).2
  · rcases Fin.lastCases (motive := fun x ↦ (∃ k : Fin N, x = k.castSucc) ∨ x = Fin.last N)
        (Or.inr rfl) (fun k ↦ Or.inl ⟨k, rfl⟩) e.dst with ⟨j, hdst⟩ | hdst
    · obtain ⟨e', he'_cast⟩ := directedEdge_eq_castSucc_of_dst_eq e hdst
      have he'_nmem : e' ∉ G.restrictInit.edges := by
        rw [DCGraph.mem_edges_restrictInit, he'_cast]; exact he
      have hlt := ht_init_gt e' he'_nmem
      rw [he'_cast] at hlt; simpa only [h0_fin] using hlt
    · obtain ⟨i, hi⟩ : ∃ i : Fin N, i.castSucc = e.src :=
        Fin.exists_castSucc_eq.mpr ((hdst ▸ e.src_lt_dst).ne)
      have hnadj : ¬ G.adj i.castSucc (Fin.last N) := by
        rw [hi, ← hdst, ← DCGraph.mem_edges_iff_adj]; exact he
      have hchi := ht_last_chi i; rw [ite_eq_right hnadj, ← hw_loc_last] at hchi
      have hchi_eq : chiPos w (Nat.succ_pos N) i.castSucc = stationaryTraj w (Nat.succ_pos N)
          (stationaryInv w (Nat.succ_pos N) (w.loc 0) +
            stationaryInv w (Nat.succ_pos N) (w.loc i.castSucc)) := by rw [chiPos_def, h0_fin]
      have hlt_traj : stationaryTraj w (Nat.succ_pos N)
          (stationaryInv w (Nat.succ_pos N) (w.loc 0) +
            stationaryInv w (Nat.succ_pos N) (w.loc i.castSucc)) <
          stationaryTraj w (Nat.succ_pos N)
            (stationaryInv w (Nat.succ_pos N) (w.loc (Fin.last N))) := by
        rw [stationaryTraj_stationaryInv w (Nat.succ_pos N) (w.loc_pos _).le, ← hchi_eq]
        exact hchi
      have ht_sum_lt : stationaryInv w (Nat.succ_pos N) (w.loc 0) +
          stationaryInv w (Nat.succ_pos N) (w.loc i.castSucc) <
          stationaryInv w (Nat.succ_pos N) (w.loc (Fin.last N)) :=
        ((strictMonoOn_stationaryTraj w (Nat.succ_pos N)).lt_iff_lt
          (add_nonneg (stationaryInv_nonneg w _ _) (stationaryInv_nonneg w _ _))
          (stationaryInv_nonneg w _ _)).mp hlt_traj
      rw [edge_sum_zParam w (Nat.succ_pos N) e.src_lt_dst, h0_fin, zParam_zero, hi.symm, hdst]
      linarith

/-- For every $N > 0$ and every downward closed graph $G \in \mathrm{DC}_N$, the parameter region
$P_G$ has non-empty interior. -/
theorem nonempty_interior_paramRegion :
    ∀ (N : ℕ) (hN : 0 < N) (G : DCGraph N), (interior (paramRegion G hN)).Nonempty
  | 0, hN, _ => absurd hN (Nat.lt_irrefl 0)
  | 1, _, G => by
    have huniv : paramRegion G Nat.one_pos = Set.univ := by
      ext w; simp only [mem_paramRegion_iff, Set.mem_univ, iff_true]
      apply DCGraph.ext; ext e; exact absurd (Fin.lt_def.mp e.src_lt_dst) (by omega)
    rw [huniv, interior_univ]; exact ⟨canonicalParam 1, Set.mem_univ _⟩
  | N + 2, _, G =>
    inductive_step_nonempty_interior_paramRegion (Nat.succ_pos N)
      (nonempty_interior_paramRegion (N + 1) (Nat.succ_pos N)) G

/-- Open connectedness problem for parameter regions: is $P_G \subset P^{2N}$ connected for every
downward closed graph $G \in \mathrm{DC}_N$? -/
def IsConnectedParamRegionProblem (N : ℕ) (hN : 0 < N) : Prop :=
  ∀ G : DCGraph N, IsConnected (paramRegion G hN)

/-- Definitional formula for `IsConnectedParamRegionProblem`. -/
theorem isConnectedParamRegionProblem_def (N : ℕ) (hN : 0 < N) :
    IsConnectedParamRegionProblem N hN = ∀ G : DCGraph N, IsConnected (paramRegion G hN) := by rfl

/-- Equivalence unfolding `IsConnectedParamRegionProblem`. -/
@[simp]
theorem isConnectedParamRegionProblem_iff (N : ℕ) (hN : 0 < N) :
    IsConnectedParamRegionProblem N hN ↔ ∀ G : DCGraph N, IsConnected (paramRegion G hN) := Iff.rfl

/-- Open simple-connectedness problem for parameter regions: is $P_G \subset P^{2N}$ simply
connected for every downward closed graph $G \in \mathrm{DC}_N$? -/
def IsSimplyConnectedParamRegionProblem (N : ℕ) (hN : 0 < N) : Prop :=
  ∀ G : DCGraph N, IsSimplyConnected (paramRegion G hN)

/-- Definitional formula for `IsSimplyConnectedParamRegionProblem`. -/
theorem isSimplyConnectedParamRegionProblem_def (N : ℕ) (hN : 0 < N) :
    IsSimplyConnectedParamRegionProblem N hN =
      ∀ G : DCGraph N, IsSimplyConnected (paramRegion G hN) := by rfl

/-- Equivalence unfolding `IsSimplyConnectedParamRegionProblem`. -/
@[simp]
theorem isSimplyConnectedParamRegionProblem_iff (N : ℕ) (hN : 0 < N) :
    IsSimplyConnectedParamRegionProblem N hN ↔
      ∀ G : DCGraph N, IsSimplyConnected (paramRegion G hN) := Iff.rfl

end NonemptyInteriorAndOpenQuestion
end Papers.arxiv_2504_00301
end
