module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dahoon Lee, Chenglin Fan, Euiwoong Lee,
   "1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP",
   arXiv:2507.15417, https://arxiv.org/abs/2507.15417. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15417.Defs
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Standard CCC LP and Chromatic Cluster LP Relaxations

This module formalizes Section 2.1 (`sec:LP`, `main.tex:215-271`) of Dahoon Lee, Chenglin Fan,
and Euiwoong Lee, *1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster
LP* (`arXiv:2507.15417`):

- `StandardLPSol`, `StandardLPFeasible`, `standardLPObj`: the standard LP relaxation for CCC
  (`eq:LP_CCC`, `main.tex:219-226`), plus existence of an optimal standard LP solution by
  compactness (`exists_optimal_standardLPSol`).
- `ClusterLPSol`, `ClusterLPSol.Feasible`, `ClusterLPSol.obj`: the Chromatic Cluster LP
  relaxation (`eq:CLP-CCC`, `main.tex:232-240`).
- `ClusterLPSol.Feasible.strong_triangle`: derivation of the strengthened bottleneck triangle
  inequality `x_{uv}^c + x_{vw}^c ≥ x_{wu}^c + x_v^c` (`cond:CCC_metric_strong`,
  `main.tex:250-253`).
- `ClusterLPSol.Feasible.toStandardLPFeasible`: every feasible Chromatic Cluster LP solution
  induces a feasible standard LP solution (`main.tex:245-253`).
- `ClusterLPSol.ofClustering`: integral embedding of any `ChromaticClustering` into the
  Chromatic Cluster LP preserving exact objective value (`LP-opt ≤ opt`).
-/

public section

namespace Papers.arxiv_2507_15417

/-! ### Standard CCC LP (`eq:LP_CCC`, `main.tex:219-226`) -/

/-- A variable assignment `(x_u^c, x_{uv}^c)` for the standard CCC LP relaxation (`eq:LP_CCC`,
`main.tex:219-226`). -/
@[ext]
structure StandardLPSol (V L : Type*) where
  /-- Vertex variables `x_u^c`. -/
  xv : V → L → ℝ
  /-- Edge variables `x_{uv}^c`. -/
  xe : V → V → L → ℝ

/-- Feasibility of a `StandardLPSol` for (`eq:LP_CCC`) (`main.tex:221-226`). -/
structure StandardLPFeasible {V L : Type*} [Fintype L] (x : StandardLPSol V L) : Prop where
  /-- Symmetry `x_{uv}^c = x_{vu}^c`. -/
  xe_symm : ∀ u v c, x.xe u v c = x.xe v u c
  /-- Edge-vertex dominance `x_{uv}^c ≥ x_u^c` (`cond:CCC_evdom`, `main.tex:222`). -/
  evdom : ∀ u v c, x.xv u c ≤ x.xe u v c
  /-- Triangle inequality `x_{uv}^c + x_{vw}^c ≥ x_{wu}^c` (`cond:CCC_metric`, `main.tex:223`). -/
  triangle : ∀ u v w c, x.xe w u c ≤ x.xe u v c + x.xe v w c
  /-- Chromatic normalization `∑_{c ∈ L} (1 - x_u^c) = 1` (`cond:CCC_chroma`, `main.tex:224`). -/
  chroma : ∀ u, ∑ c : L, (1 - x.xv u c) = 1
  /-- Vertex bounds `x_u^c ∈ [0, 1]` (`cond:CCC_bd`, `main.tex:225`). -/
  xv_bounds : ∀ u c, 0 ≤ x.xv u c ∧ x.xv u c ≤ 1
  /-- Edge bounds `x_{uv}^c ∈ [0, 1]` (`cond:CCC_bd`, `main.tex:225`). -/
  xe_bounds : ∀ u v c, 0 ≤ x.xe u v c ∧ x.xe u v c ≤ 1

/-- Equivalent chromatic normalization form `∑ c, x_u^c = |L| - 1` (`cond:CCC_chroma`). -/
theorem StandardLPFeasible.sum_xv_eq {V L : Type*} [Fintype L]
    {x : StandardLPSol V L} (hx : StandardLPFeasible x) (u : V) :
    ∑ c : L, x.xv u c = (Fintype.card L : ℝ) - 1 := by
  have h := hx.chroma u
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  linarith

/-- Symmetric edge-vertex dominance `x_v^c ≤ x_{uv}^c`. -/
theorem StandardLPFeasible.evdom_right {V L : Type*} [Fintype L]
    {x : StandardLPSol V L} (hx : StandardLPFeasible x) (u v : V) (c : L) :
    x.xv v c ≤ x.xe u v c := by
  rw [hx.xe_symm]; exact hx.evdom v u c

/-- Cross-color bound `1 - x_u^c ≤ x_u^{c'}` for `c' ≠ c`. -/
theorem StandardLPFeasible.one_sub_xv_le_xv_of_ne {V L : Type*} [Fintype L]
    {x : StandardLPSol V L} (hx : StandardLPFeasible x) (u : V) {c c' : L} (hne : c' ≠ c) :
    1 - x.xv u c ≤ x.xv u c' := by
  classical
  have hpair : ∑ d ∈ ({c, c'} : Finset L), (1 - x.xv u d) ≤ ∑ d : L, (1 - x.xv u d) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun d _ _ ↦ by linarith [(hx.xv_bounds u d).2])
  rw [Finset.sum_pair hne.symm, hx.chroma u] at hpair
  linarith

/-- Per-ordered-pair objective contribution of a standard LP solution (`eq:LP_CCC`,
`main.tex:219`). -/
def lpEdgeCost {V L : Type*} [Fintype L]
    (φ : CCCInstance V L) (xe : V → V → L → ℝ) (u v : V) : ℝ :=
  match φ.edge u v with
  | CCCLabel.diag => 0
  | CCCLabel.color c => xe u v c
  | CCCLabel.neg => ∑ c : L, (1 - xe u v c)

/-- `lpEdgeCost` on a diagonal pair is `0`. -/
@[simp]
theorem lpEdgeCost_self {V L : Type*} [Fintype L]
    (φ : CCCInstance V L) (xe : V → V → L → ℝ) (u : V) :
    lpEdgeCost φ xe u u = 0 := by
  simp [lpEdgeCost]

/-- `lpEdgeCost` on a positive edge `φ(u, v) = color c`. -/
theorem lpEdgeCost_of_color {V L : Type*} [Fintype L]
    {φ : CCCInstance V L} {xe : V → V → L → ℝ} {u v : V} {c : L}
    (h : φ.edge u v = CCCLabel.color c) :
    lpEdgeCost φ xe u v = xe u v c := by
  simp [lpEdgeCost, h]

/-- `lpEdgeCost` on a negative edge `φ(u, v) = neg`. -/
theorem lpEdgeCost_of_neg {V L : Type*} [Fintype L]
    {φ : CCCInstance V L} {xe : V → V → L → ℝ} {u v : V}
    (h : φ.edge u v = CCCLabel.neg) :
    lpEdgeCost φ xe u v = ∑ c : L, (1 - xe u v c) := by
  simp [lpEdgeCost, h]

/-- `lpEdgeCost` is symmetric when `xe` is symmetric. -/
theorem lpEdgeCost_symm {V L : Type*} [Fintype L]
    (φ : CCCInstance V L) {xe : V → V → L → ℝ} (hsym : ∀ u v c, xe u v c = xe v u c) (u v : V) :
    lpEdgeCost φ xe u v = lpEdgeCost φ xe v u := by
  unfold lpEdgeCost
  rw [φ.symm u v]
  cases φ.edge v u with
  | diag => rfl
  | color c => exact hsym u v c
  | neg => refine Finset.sum_congr rfl fun c _ ↦ by rw [hsym u v c]

/-- Objective value of a `StandardLPSol` (`eq:LP_CCC`, `main.tex:219`), dividing the ordered-pair
sum by 2 to sum over unordered pairs `uv ∈ (V choose 2)`. -/
noncomputable def standardLPObj {V L : Type*} [Fintype V] [Fintype L]
    (φ : CCCInstance V L) (x : StandardLPSol V L) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, lpEdgeCost φ x.xe u v

/-- Ordered-pair expansion of `standardLPObj`. -/
theorem standardLPObj_eq_half_sum {V L : Type*} [Fintype V] [Fintype L]
    (φ : CCCInstance V L) (x : StandardLPSol V L) :
    standardLPObj φ x = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, lpEdgeCost φ x.xe u v := by
  unfold standardLPObj; rfl

/-! ### Chromatic Cluster LP (`eq:CLP-CCC`, `main.tex:232-240`) -/

/-- A variable assignment `{z_S^c}` for the Chromatic Cluster LP (`eq:CLP-CCC`, `main.tex:232-240`),
indexed by subsets `S : Finset V` and colors `c : L` (with `z ∅ c = 0`). -/
abbrev ClusterLPSol (V L : Type*) := Finset V → L → ℝ

namespace ClusterLPSol

/-- Induced vertex variable `x_u^c := 1 - ∑_{S ∋ u} z_S^c` (`cond:CLP_vc`, `main.tex:235`). -/
def xv {V L : Type*} [Fintype V] [DecidableEq V]
    (z : ClusterLPSol V L) (u : V) (c : L) : ℝ :=
  1 - ∑ S : Finset V with u ∈ S, z S c

/-- Induced edge variable `x_{uv}^c := 1 - ∑_{S ∋ u, v} z_S^c` (`cond:CLP_ec`, `main.tex:237`). -/
def xe {V L : Type*} [Fintype V] [DecidableEq V]
    (z : ClusterLPSol V L) (u v : V) (c : L) : ℝ :=
  1 - ∑ S : Finset V with u ∈ S ∧ v ∈ S, z S c

/-- The induced `StandardLPSol` from a Chromatic Cluster LP solution `{z_S^c}`. -/
@[expose, simps]
def toStandardLPSol {V L : Type*} [Fintype V] [DecidableEq V]
    (z : ClusterLPSol V L) : StandardLPSol V L where
  xv := xv z
  xe := xe z

/-- Feasibility of `{z_S^c}` for the Chromatic Cluster LP (`eq:CLP-CCC`, `main.tex:234-240`). -/
structure Feasible {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    (z : ClusterLPSol V L) : Prop where
  /-- Nonnegativity `z_S^c ≥ 0` (`cond:CLP_bd`, `main.tex:239`). -/
  nonneg : ∀ S c, 0 ≤ z S c
  /-- Empty clusters carry zero weight (`S ≠ ∅`, `main.tex:239`). -/
  empty_eq_zero : ∀ c, z ∅ c = 0
  /-- Each vertex has total fractional coverage `∑_{c ∈ L} (1 - x_u^c) = 1`
  (`cond:CLP_v`, `main.tex:236`). -/
  cover_eq_one : ∀ u : V, ∑ c : L, ∑ S : Finset V with u ∈ S, z S c = 1

/-- Objective value `obj(z)` of the Chromatic Cluster LP (`eq:CLP-CCC`, `main.tex:232`). -/
noncomputable def obj {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    (φ : CCCInstance V L) (z : ClusterLPSol V L) : ℝ :=
  standardLPObj φ (toStandardLPSol z)

/-- `ClusterLPSol.obj` equals `standardLPObj` of its induced `StandardLPSol`. -/
theorem obj_eq_standardLPObj {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    (φ : CCCInstance V L) (z : ClusterLPSol V L) :
    obj φ z = standardLPObj φ (toStandardLPSol z) := by
  unfold obj; rfl

/-- Support of `{z_S^c}` as a finite set of `(S, c)` pairs with `z S c ≠ 0`. -/
noncomputable def support {V L : Type*} [Fintype V] [Fintype L]
    (z : ClusterLPSol V L) : Finset (Finset V × L) := by
  classical
  exact Finset.univ.filter (fun p ↦ z p.1 p.2 ≠ 0)

/-- Membership characterization for `ClusterLPSol.support`. -/
theorem mem_support_iff {V L : Type*} [Fintype V] [Fintype L]
    (z : ClusterLPSol V L) (p : Finset V × L) :
    p ∈ z.support ↔ z p.1 p.2 ≠ 0 := by
  classical
  simp [support]

/-- `1 - x_u^c = ∑_{S ∋ u} z_S^c`. -/
theorem one_sub_xv {V L : Type*} [Fintype V] [DecidableEq V]
    (z : ClusterLPSol V L) (u : V) (c : L) :
    1 - xv z u c = ∑ S : Finset V with u ∈ S, z S c := by
  simp [xv]

/-- `1 - x_{uv}^c = ∑_{S ∋ u, v} z_S^c`. -/
theorem one_sub_xe {V L : Type*} [Fintype V] [DecidableEq V]
    (z : ClusterLPSol V L) (u v : V) (c : L) :
    1 - xe z u v c = ∑ S : Finset V with u ∈ S ∧ v ∈ S, z S c := by
  simp [xe]

/-- Symmetry `x_{uv}^c = x_{vu}^c`. -/
theorem xe_symm {V L : Type*} [Fintype V] [DecidableEq V]
    (z : ClusterLPSol V L) (u v : V) (c : L) :
    xe z u v c = xe z v u c := by
  simp only [xe, and_comm]

/-- Diagonal edge variable `x_{uu}^c = x_u^c`. -/
theorem xe_self {V L : Type*} [Fintype V] [DecidableEq V]
    (z : ClusterLPSol V L) (u : V) (c : L) :
    xe z u u c = xv z u c := by
  simp [xe, xv]

/-- Strengthened bottleneck triangle inequality (`cond:CCC_metric_strong`, `main.tex:250-253`):
`x_{uv}^c + x_{vw}^c ≥ x_{wu}^c + x_v^c` for all `u, v, w ∈ V` and `c ∈ L`. -/
theorem Feasible.strong_triangle {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    {z : ClusterLPSol V L} (hz : Feasible z) (u v w : V) (c : L) :
    xe z w u c + xv z v c ≤ xe z u v c + xe z v w c := by
  simp only [xe, xv]
  suffices h : (∑ S : Finset V with u ∈ S ∧ v ∈ S, z S c) +
      (∑ S : Finset V with v ∈ S ∧ w ∈ S, z S c) ≤
      (∑ S : Finset V with w ∈ S ∧ u ∈ S, z S c) +
      (∑ S : Finset V with v ∈ S, z S c) by linarith
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  have hnn := hz.nonneg S c
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;>
    simp [hu, hv, hw] <;> linarith

/-- Every feasible Chromatic Cluster LP solution induces a feasible standard CCC LP solution
(`main.tex:245-253`). -/
theorem Feasible.toStandardLPFeasible {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    {z : ClusterLPSol V L} (hz : Feasible z) :
    StandardLPFeasible (toStandardLPSol z) where
  xe_symm := xe_symm z
  evdom u v c := by
    simp only [toStandardLPSol_xv, toStandardLPSol_xe, xv, xe]
    suffices h : ∑ S : Finset V with u ∈ S ∧ v ∈ S, z S c ≤ ∑ S : Finset V with u ∈ S, z S c by
      linarith
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS ↦ ?_) (fun S _ _ ↦ hz.nonneg S c)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact hS.1
  triangle u v w c := by
    simp only [toStandardLPSol_xe]
    have hstr := hz.strong_triangle u v w c
    have hv0 : 0 ≤ xv z v c := by
      simp only [xv]
      have hcov := hz.cover_eq_one v
      have hle : ∑ S : Finset V with v ∈ S, z S c ≤
          ∑ c' : L, ∑ S : Finset V with v ∈ S, z S c' :=
        Finset.single_le_sum (fun c' _ ↦ Finset.sum_nonneg fun S _ ↦ hz.nonneg S c')
          (Finset.mem_univ c)
      linarith
    linarith
  chroma u := by
    simp only [toStandardLPSol_xv, one_sub_xv]
    exact hz.cover_eq_one u
  xv_bounds u c := by
    simp only [toStandardLPSol_xv, xv]
    have hnn : 0 ≤ ∑ S : Finset V with u ∈ S, z S c :=
      Finset.sum_nonneg fun S _ ↦ hz.nonneg S c
    have hle : ∑ S : Finset V with u ∈ S, z S c ≤ 1 := by
      rw [← hz.cover_eq_one u]
      exact Finset.single_le_sum (fun c' _ ↦ Finset.sum_nonneg fun S _ ↦ hz.nonneg S c')
        (Finset.mem_univ c)
    exact ⟨by linarith, by linarith⟩
  xe_bounds u v c := by
    simp only [toStandardLPSol_xe, xe]
    have hnn : 0 ≤ ∑ S : Finset V with u ∈ S ∧ v ∈ S, z S c :=
      Finset.sum_nonneg fun S _ ↦ hz.nonneg S c
    have hle1 : ∑ S : Finset V with u ∈ S ∧ v ∈ S, z S c ≤ ∑ S : Finset V with u ∈ S, z S c :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun S hS ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; exact hS.1)
        (fun S _ _ ↦ hz.nonneg S c)
    have hle2 : ∑ S : Finset V with u ∈ S, z S c ≤ 1 := by
      rw [← hz.cover_eq_one u]
      exact Finset.single_le_sum (fun c' _ ↦ Finset.sum_nonneg fun S _ ↦ hz.nonneg S c')
        (Finset.mem_univ c)
    exact ⟨by linarith, by linarith⟩

/-- Total cluster-matching mass `∑ c, (1 - x_{uv}^c) ≤ 1` for a feasible `ClusterLPSol`. -/
theorem Feasible.sum_one_sub_xe_le_one {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    {z : ClusterLPSol V L} (hz : Feasible z) (u v : V) :
    ∑ c : L, (1 - xe z u v c) ≤ 1 := by
  have hstd := hz.toStandardLPFeasible
  calc ∑ c : L, (1 - xe z u v c)
      ≤ ∑ c : L, (1 - xv z u c) := Finset.sum_le_sum fun c _ ↦ by
        have h := hstd.evdom u v c
        simp only [toStandardLPSol_xv, toStandardLPSol_xe] at h
        linarith
    _ = 1 := by simpa [toStandardLPSol_xv] using hstd.chroma u

/-- Integral Chromatic Cluster LP solution induced by a chromatic clustering `Φ` (using an
arbitrary default color `c₀ : L` for singleton clusters). -/
noncomputable def ofClustering {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (c₀ : L) (Φ : ChromaticClustering V L) : ClusterLPSol V L :=
  fun S c ↦
    if _ : S ∈ Φ.clusters then
      if (∃ u ∈ S, Φ.clusterLabel u = CCCLabel.color c ∨
          (Φ.clusterLabel u = CCCLabel.diag ∧ c = c₀)) then 1 else 0
    else 0

/-- Helper: each cluster `S ∈ Φ.clusters` has a unique assigned color in `ofClustering`. -/
private theorem ofClustering_cluster_color_unique {V L : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq L] (c₀ : L) (Φ : ChromaticClustering V L) (u : V) :
    ∃! c : L, ofClustering c₀ Φ (Φ.clusterOf u) c = 1 := by
  have hmem : Φ.clusterOf u ∈ Φ.clusters := (Φ.mem_clusters_iff _).2 ⟨u, rfl⟩
  cases hlbl : Φ.clusterLabel u with
  | diag =>
    refine ⟨c₀, ?_, ?_⟩
    · dsimp only
      unfold ofClustering
      rw [dite_eq_left hmem]
      exact ite_eq_left (⟨u, Φ.self_mem_clusterOf u, Or.inr ⟨hlbl, rfl⟩⟩)
    · intro c hc
      unfold ofClustering at hc
      rw [dite_eq_left hmem] at hc
      split_ifs at hc with h
      · rcases h with ⟨v, hv, h1 | ⟨_, rfl⟩⟩
        · have heq := Φ.clusterLabel_eq_of_sameCluster ((Φ.mem_clusterOf u v).1 hv)
          rw [hlbl] at heq; rw [← heq] at h1; cases h1
        · rfl
      · norm_num at hc
  | color c₁ =>
    refine ⟨c₁, ?_, ?_⟩
    · dsimp only
      unfold ofClustering
      rw [dite_eq_left hmem]
      exact ite_eq_left (⟨u, Φ.self_mem_clusterOf u, Or.inl hlbl⟩)
    · intro c hc
      unfold ofClustering at hc
      rw [dite_eq_left hmem] at hc
      split_ifs at hc with h
      · rcases h with ⟨v, hv, h1 | ⟨h2, _⟩⟩
        · have heq := Φ.clusterLabel_eq_of_sameCluster ((Φ.mem_clusterOf u v).1 hv)
          rw [hlbl] at heq; rw [← heq] at h1; exact (CCCLabel.color.inj h1).symm
        · have heq := Φ.clusterLabel_eq_of_sameCluster ((Φ.mem_clusterOf u v).1 hv)
          rw [hlbl] at heq; rw [← heq] at h2; cases h2
      · norm_num at hc
  | neg => exact absurd hlbl (Φ.clusterLabel_ne_neg u)

/-- Helper: `ofClustering` is `{0, 1}`-valued and vanishes off `Φ.clusters`. -/
private theorem ofClustering_eq_zero_or_one {V L : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq L] (c₀ : L) (Φ : ChromaticClustering V L) (S : Finset V) (c : L) :
    ofClustering c₀ Φ S c = 0 ∨ ofClustering c₀ Φ S c = 1 := by
  unfold ofClustering
  split_ifs <;> simp

/-- `ofClustering c₀ Φ` is feasible for the Chromatic Cluster LP. -/
theorem ofClustering_feasible {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    [DecidableEq L] (c₀ : L) (Φ : ChromaticClustering V L) : Feasible (ofClustering c₀ Φ) where
  nonneg S c := by
    rcases ofClustering_eq_zero_or_one c₀ Φ S c with h | h <;> linarith
  empty_eq_zero c := by
    have hnot : (∅ : Finset V) ∉ Φ.clusters := fun h ↦
      Finset.not_nonempty_empty (Φ.nonempty_of_mem_clusters h)
    simp [ofClustering, hnot]
  cover_eq_one u := by
    have huniq : ∀ S : Finset V, u ∈ S → S ∈ Φ.clusters → S = Φ.clusterOf u := by
      intro S huS hS
      rcases (Φ.mem_clusters_iff S).1 hS with ⟨w, rfl⟩
      exact (Φ.clusterOf_eq_of_mem huS).symm
    have hinner : ∀ c : L, ∑ S : Finset V with u ∈ S, ofClustering c₀ Φ S c =
        ofClustering c₀ Φ (Φ.clusterOf u) c := by
      intro c
      rw [Finset.sum_eq_single (Φ.clusterOf u)]
      · intro S hS hne
        have huS : u ∈ S := (Finset.mem_filter.1 hS).2
        have hnot : S ∉ Φ.clusters := fun hcl ↦ hne (huniq S huS hcl)
        simp [ofClustering, hnot]
      · intro hnot
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ (Φ.clusterOf u),
          Φ.self_mem_clusterOf u⟩) hnot
    simp_rw [hinner]
    rcases ofClustering_cluster_color_unique c₀ Φ u with ⟨c₁, hc₁, hcuniq⟩
    rw [Finset.sum_eq_single c₁]
    · exact hc₁
    · intro c _ hne
      rcases ofClustering_eq_zero_or_one c₀ Φ (Φ.clusterOf u) c with h0 | h1
      · exact h0
      · exact absurd (hcuniq c h1) hne
    · intro hnot; exact absurd (Finset.mem_univ c₁) hnot

/-- On distinct vertices `u ≠ v`, `ofClustering` induces `xe = 0` iff `Φ(u, v) = color c`. -/
theorem ofClustering_xe {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (c₀ : L) (Φ : ChromaticClustering V L) {u v : V} (huv : u ≠ v) (c : L) :
    xe (ofClustering c₀ Φ) u v c = if Φ.val u v = CCCLabel.color c then 0 else 1 := by
  unfold xe
  have hsum : ∑ S : Finset V with u ∈ S ∧ v ∈ S, ofClustering c₀ Φ S c =
      if Φ.val u v = CCCLabel.color c then 1 else 0 := by
    by_cases hval : Φ.val u v = CCCLabel.color c
    · rw [ite_eq_left hval]
      have hsame : Φ.sameCluster u v := by rw [Φ.sameCluster_iff, hval]; simp
      have hlbl : Φ.clusterLabel u = CCCLabel.color c :=
        (Φ.clusterLabel_eq_val huv hsame).trans hval
      rw [Finset.sum_eq_single (Φ.clusterOf u)]
      · unfold ofClustering
        rw [dite_eq_left ((Φ.mem_clusters_iff _).2 ⟨u, rfl⟩)]
        exact ite_eq_left ⟨u, Φ.self_mem_clusterOf u, Or.inl hlbl⟩
      · intro S hS hne
        have huS : u ∈ S := (Finset.mem_filter.1 hS).2.1
        have hnot : S ∉ Φ.clusters := fun hcl ↦ by
          rcases (Φ.mem_clusters_iff S).1 hcl with ⟨w, rfl⟩
          exact hne (Φ.clusterOf_eq_of_mem huS).symm
        simp [ofClustering, hnot]
      · intro hnot
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ (Φ.clusterOf u),
          Φ.self_mem_clusterOf u, (Φ.mem_clusterOf u v).2 hsame⟩) hnot
    · rw [ite_eq_right hval]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hmem := (Finset.mem_filter.1 hS).2
      by_cases hcl : S ∈ Φ.clusters
      · rcases (Φ.mem_clusters_iff S).1 hcl with ⟨w, rfl⟩
        have hsame : Φ.sameCluster u v :=
          Φ.sameCluster_trans (Φ.sameCluster_symm ((Φ.mem_clusterOf w u).1 hmem.1))
            ((Φ.mem_clusterOf w v).1 hmem.2)
        have hlbl : Φ.clusterLabel u = Φ.val u v := Φ.clusterLabel_eq_val huv hsame
        unfold ofClustering
        rw [dite_eq_left hcl]
        refine ite_eq_right ?_
        rintro ⟨x, hx, h1 | ⟨h2, _⟩⟩
        · have hx_same : Φ.sameCluster u x :=
            Φ.sameCluster_trans (Φ.sameCluster_symm ((Φ.mem_clusterOf w u).1 hmem.1))
              ((Φ.mem_clusterOf w x).1 hx)
          rw [← Φ.clusterLabel_eq_of_sameCluster hx_same, hlbl] at h1
          exact hval h1
        · have hx_same : Φ.sameCluster u x :=
            Φ.sameCluster_trans (Φ.sameCluster_symm ((Φ.mem_clusterOf w u).1 hmem.1))
              ((Φ.mem_clusterOf w x).1 hx)
          rw [← Φ.clusterLabel_eq_of_sameCluster hx_same, hlbl] at h2
          exact Φ.val_ne_diag huv h2
      · simp [ofClustering, hcl]
  rw [hsum]
  split_ifs <;> norm_num

/-- The Chromatic Cluster LP objective of `ofClustering c₀ Φ` equals `obj φ Φ` exactly. -/
theorem ofClustering_obj {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (φ : CCCInstance V L) (c₀ : L) (Φ : ChromaticClustering V L) :
    obj φ (ofClustering c₀ Φ) = (Papers.arxiv_2507_15417.obj φ Φ : ℝ) := by
  rw [obj, standardLPObj]
  have h2 := two_mul_obj_eq_sum_ite φ Φ
  suffices hsum : ∑ u : V, ∑ v : V, lpEdgeCost φ (toStandardLPSol (ofClustering c₀ Φ)).xe u v =
      ∑ u : V, ∑ v : V, if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0 by
    rw [hsum, ← h2]
    ring
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u = v
  · subst huv; simp [lpEdgeCost]
  · simp only [lpEdgeCost, toStandardLPSol_xe]
    cases hφ : φ.edge u v with
    | diag => exact absurd hφ (φ.edge_ne_diag huv)
    | color c =>
      dsimp only
      rw [ofClustering_xe c₀ Φ huv c]
      by_cases hΦ : Φ.val u v = CCCLabel.color c
      · simp [hΦ]
      · simp [hΦ, Ne.symm hΦ]
    | neg =>
      dsimp only
      simp_rw [ofClustering_xe c₀ Φ huv]
      cases hΦ : Φ.val u v with
      | diag => exact absurd hΦ (Φ.val_ne_diag huv)
      | neg => simp
      | color c =>
        simp only [CCCLabel.color.injEq, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
        rw [Finset.sum_eq_single c]
        · simp
        · intro d _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_univ c) hnot

end ClusterLPSol

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : α ↦ (0 : ℝ)))
  | insert i s hi ih =>
    have h1 : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      funext a; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Every finite CCC instance with nonempty color set `L` admits an optimal feasible solution to
the standard CCC LP relaxation (`eq:LP_CCC`), with `standardLPObj φ x* ≤ opt φ`. -/
theorem exists_optimal_standardLPSol {V L : Type*} [Fintype V] [Fintype L] [Nonempty L]
    [DecidableEq L] (φ : CCCInstance V L) :
    ∃ x : StandardLPSol V L, StandardLPFeasible x ∧
      (∀ x', StandardLPFeasible x' → standardLPObj φ x ≤ standardLPObj φ x') ∧
      standardLPObj φ x ≤ (opt φ : ℝ) := by
  classical
  let P := (V → L → ℝ) × (V → V → L → ℝ)
  let toProd : StandardLPSol V L → P := fun x ↦ (x.xv, x.xe)
  let ofProd : P → StandardLPSol V L := fun p ↦ ⟨p.1, p.2⟩
  let S : Set P := {p | StandardLPFeasible (ofProd p)}
  let B : Set P :=
    (Set.pi Set.univ fun _ : V ↦ Set.pi Set.univ fun _ : L ↦ Set.Icc (0 : ℝ) 1) ×ˢ
    (Set.pi Set.univ fun _ : V ↦ Set.pi Set.univ fun _ : V ↦
      Set.pi Set.univ fun _ : L ↦ Set.Icc (0 : ℝ) 1)
  have hB_compact : IsCompact B :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hS_sub : S ⊆ B := by
    intro p hp
    exact ⟨fun u _ c _ ↦ hp.xv_bounds u c, fun u _ v _ c _ ↦ hp.xe_bounds u v c⟩
  have hxv_cont : ∀ u c, Continuous (fun p : P ↦ p.1 u c) := fun u c ↦
    (continuous_apply c).comp ((continuous_apply u).comp continuous_fst)
  have hxe_cont : ∀ u v c, Continuous (fun p : P ↦ p.2 u v c) := fun u v c ↦
    (continuous_apply c).comp ((continuous_apply v).comp
      ((continuous_apply u).comp continuous_snd))
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {p : P | ∀ u v c, p.2 u v c = p.2 v u c} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun c ↦
        isClosed_eq (hxe_cont u v c) (hxe_cont v u c)
    have h2 : IsClosed {p : P | ∀ u v c, p.1 u c ≤ p.2 u v c} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun c ↦
        isClosed_le (hxv_cont u c) (hxe_cont u v c)
    have h3 : IsClosed {p : P | ∀ u v w c, p.2 w u c ≤ p.2 u v c + p.2 v w c} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun w ↦
        isClosed_iInter fun c ↦
          isClosed_le (hxe_cont w u c) ((hxe_cont u v c).add (hxe_cont v w c))
    have h4 : IsClosed {p : P | ∀ u, ∑ c : L, (1 - p.1 u c) = 1} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun u ↦ isClosed_eq
        (continuous_finset_sum_real Finset.univ (fun c (p : P) ↦ 1 - p.1 u c)
          fun c _ ↦ continuous_const.sub (hxv_cont u c))
        continuous_const
    have h5 : IsClosed B := hB_compact.isClosed
    have hEq : S = {p | ∀ u v c, p.2 u v c = p.2 v u c} ∩
        ({p | ∀ u v c, p.1 u c ≤ p.2 u v c} ∩
        ({p | ∀ u v w c, p.2 w u c ≤ p.2 u v c + p.2 v w c} ∩
        ({p | ∀ u, ∑ c : L, (1 - p.1 u c) = 1} ∩ B))) := by
      ext p
      constructor
      · intro hp
        exact ⟨hp.xe_symm, hp.evdom, hp.triangle, hp.chroma, hS_sub hp⟩
      · rintro ⟨h_sym, h_ev, h_tri, h_chr, h_b⟩
        exact ⟨h_sym, h_ev, h_tri, h_chr, fun u c ↦ h_b.1 u trivial c trivial,
          fun u v c ↦ h_b.2 u trivial v trivial c trivial⟩
    rw [hEq]
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hS_compact : IsCompact S := hB_compact.of_isClosed_subset hS_closed hS_sub
  rcases exists_isOptimal φ with ⟨Φopt, hΦopt⟩
  obtain ⟨c₀⟩ := ‹Nonempty L›
  let z₀ := ClusterLPSol.ofClustering c₀ Φopt
  have hz₀_feas : StandardLPFeasible z₀.toStandardLPSol :=
    (ClusterLPSol.ofClustering_feasible c₀ Φopt).toStandardLPFeasible
  have hS_nonempty : S.Nonempty := ⟨toProd z₀.toStandardLPSol, hz₀_feas⟩
  have hcont : Continuous (fun p : P ↦ standardLPObj φ (ofProd p)) := by
    unfold standardLPObj
    refine continuous_const.mul
      (continuous_finset_sum_real Finset.univ
        (fun u (p : P) ↦ ∑ v : V, lpEdgeCost φ (ofProd p).xe u v) fun u _ ↦
        continuous_finset_sum_real Finset.univ
          (fun v (p : P) ↦ lpEdgeCost φ (ofProd p).xe u v) fun v _ ↦ ?_)
    unfold lpEdgeCost
    cases φ.edge u v with
    | diag => exact continuous_const
    | color c => exact hxe_cont u v c
    | neg =>
      exact continuous_finset_sum_real Finset.univ
        (fun c (p : P) ↦ 1 - p.2 u v c) fun c _ ↦ continuous_const.sub (hxe_cont u v c)
  rcases hS_compact.exists_isMinOn hS_nonempty hcont.continuousOn with ⟨pmin, hpminS, hmin⟩
  refine ⟨ofProd pmin, hpminS, fun x' hx' ↦ ?_, ?_⟩
  · have hmem : toProd x' ∈ S := hx'
    exact hmin hmem
  · have hle : standardLPObj φ (ofProd pmin) ≤ standardLPObj φ z₀.toStandardLPSol :=
      hmin (show toProd z₀.toStandardLPSol ∈ S from hz₀_feas)
    have heq : standardLPObj φ z₀.toStandardLPSol = (opt φ : ℝ) := by
      rw [← ClusterLPSol.obj, ClusterLPSol.ofClustering_obj, hΦopt.obj_eq_opt]
    linarith

end Papers.arxiv_2507_15417
