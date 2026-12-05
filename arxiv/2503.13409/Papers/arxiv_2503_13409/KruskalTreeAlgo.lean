module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Guillaume Lagarde, "A
   $(1+ε)$-Approximation for Ultrametric Embedding in Subquadratic Time", arXiv:2503.13409,
   https://arxiv.org/abs/2503.13409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13409.BallCarvingLSH
public import Papers.arxiv_2503_13409.Defs
public import Papers.arxiv_2503_13409.HighLevelApprox
public import Papers.arxiv_2503_13409.KruskalTree
public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
public import CslibFrontier.DataStructure.DisjointSet.Tarjan
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Real

/-!
# Section 4 (Part 2): Multi-Scale Property `(*)`, Kruskal Reduction, and Theorem 1

This module completes Section 4 of `arXiv:2503.13409` (`main.tex` lines 533–535, 605–614,
735–764):

1. **Lemma 6 (`lemma:aux:kt`, `main.tex` lines 610–614, 752–763)**: any minimum spanning tree of a
   graph satisfying Property `(*)` is a `γ`-Kruskal tree of `(⊤, sym2Dist)`, instantiated via
   `Cslib.Algorithms.Lean.Kruskal.kruskalGraph` with Tarjan's Union-Find step bound
   (`Cslib.DataStructure.DisjointSet.UnionFind.tarjan_run_two_param`).
2. **Proposition 5 (`prop:algo-property-star`, `main.tex` lines 605–607, 735–746)**: geometric
   multi-scale union of `coro_kt_bfs` produces a graph satisfying Property `(*)` with probability
   `≥ 1 - 1 / n`, proved both parametrically (for exact `(1 / c ^ 2, c, R)`-LSH families using the
   repaired scale step `τ = 1 + min ((γ - 1) / 2) (min 1 (1 / log n))`) and unconditionally in
   Euclidean space via `BallCarvingLSH.exists_andHash_ballCarvingLSH`.
3. **Theorem 1 (`thm:gammakt`, `main.tex` lines 533–535)**: full randomized subquadratic
   `γ`-Kruskal tree algorithm combining Proposition 5 and Lemma 6, both parametrically and
   unconditionally in Euclidean space under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2503_13409.scaleRatio`: repaired geometric scale ratio `τ` for `n ≥ 2, γ > 1`.
* `Papers.arxiv_2503_13409.multiScaleEdges`, `multiScaleGraph`, `multiScaleWork`: multi-scale
  Local-BFS construction over `K` geometric radii.
* `Papers.arxiv_2503_13409.multiScaleKruskalTree`: spanning tree obtained by running Kruskal's
  algorithm on `multiScaleGraph`.

## Main results

* `Papers.arxiv_2503_13409.isGammaKruskalTree_of_isMST_of_propertyStar`: MST of any Property `(*)`
  graph is a `γ`-Kruskal tree.
* `Papers.arxiv_2503_13409.lemma_aux_kt`: Lemma 6 (`lemma:aux:kt`) with Kruskal + Tarjan bound.
* `Papers.arxiv_2503_13409.prop_algo_property_star_parametric`,
  `prop_algo_property_star_euclidean`: Proposition 5 (`prop:algo-property-star`).
* `Papers.arxiv_2503_13409.thm_gammakt_parametric`, `thm_gammakt`: Theorem 1 (`thm:gammakt`).
-/

public section

namespace Papers.arxiv_2503_13409

open Cslib.Probability Cslib.DataStructure.NearNeighbor Cslib.Algorithms.Lean.Kruskal
open Cslib.DataStructure Cslib.DataStructure.DisjointSet
open MeasureTheory SimpleGraph Real Set
open scoped ENNReal

/-! ### Lemma 6 (`lemma:aux:kt`, `main.tex` lines 610–614, 752–763) -/

section LemmaAuxKt

/-- Walk cut-crossing helper: if `P : V → Prop` holds at `u` and fails at `v`, any walk from `u` to
`v` contains an edge `(x, y)` crossing from `P` to `¬ P`. -/
private theorem exists_crossing_edge_of_walk {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    {u v : V} (q : G.Walk u v) (hu : P u) (hv : ¬ P v) :
    ∃ x y : V, G.Adj x y ∧ s(x, y) ∈ q.edges ∧ P x ∧ ¬ P y := by
  induction q with
  | nil => exact absurd hu hv
  | @cons a b c hab q' ih =>
    by_cases hb : P b
    · obtain ⟨x, y, hxy, hmem, hx, hy⟩ := ih hb hv
      exact ⟨x, y, hxy, List.mem_cons_of_mem _ hmem, hx, hy⟩
    · exact ⟨a, b, hab, List.mem_cons_self, hu, hb⟩

/-- **Graph-theoretic core of Lemma 6 (`lemma:aux:kt`)**: if `G` satisfies Property `(*)` with
parameter `γ ≥ 0` on a finite pseudo-metric space `V`, then every minimum spanning tree `T` of
`(G, sym2Dist)` is a `γ`-Kruskal tree of `(⊤, sym2Dist)`. -/
theorem isGammaKruskalTree_of_isMST_of_propertyStar {V : Type*} [Finite V] [PseudoMetricSpace V]
    {γ : ℝ} (hγ : 0 ≤ γ) {G T : SimpleGraph V}
    (hstar : SatisfiesPropertyStar γ G) (hMST : G.IsMST sym2Dist T) :
    IsGammaKruskalTree (⊤ : SimpleGraph V) sym2Dist γ T := by
  have := Fintype.ofFinite V
  classical
  have hT : T.IsTree := hMST.1.2
  rw [isGammaKruskalTree_iff]
  refine ⟨⟨le_top, hT⟩, fun u v _ _ p hp ↦ ?_⟩
  refine walkMaxWeight_le_of_forall (mul_nonneg hγ dist_nonneg) fun e he ↦ ?_
  -- Removing `e` from `T` disconnects `u` from `v`.
  let H : SimpleGraph V := T.deleteEdges {e}
  let P : V → Prop := fun z ↦ H.Reachable u z
  have huP : P u := .rfl
  have hvP : ¬ P v := by
    intro hreach
    obtain ⟨r, hr⟩ := hreach.exists_isPath
    have hrT : (r.mapLe (deleteEdges_le _)).IsPath := hr.mapLe _
    have huniq : r.mapLe (deleteEdges_le _) = p := (hT.existsUnique_path u v).unique hrT hp
    have he_in_r : e ∈ r.edges := by
      have hm : e ∈ (r.mapLe (deleteEdges_le _)).edges := huniq ▸ he
      rwa [Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq] at hm
    have heH := r.edges_subset_edgeSet he_in_r
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at heH
    exact heH.2 rfl
  -- By Property `(*)`, find a walk in `G` from `u` to `v` of max edge weight `≤ γ * dist u v`.
  obtain ⟨q, hq⟩ := satisfiesPropertyStar_iff.mp hstar u v
  obtain ⟨x, y, hxyG, hxy_mem, hxP, hyP⟩ := exists_crossing_edge_of_walk q huP hvP
  -- The unique `T`-path `rxy` from `x` to `y` must contain `e`, otherwise `x` and `y` would be
  -- reachable in `H = T \ {e}`, contradicting `P x ∧ ¬ P y`.
  obtain ⟨rxy, hrxy⟩ := (hT.connected x y).exists_isPath
  have he_in_rxy : e ∈ rxy.edges := by
    by_contra hnot
    have hrxy_H : H.Reachable x y := by
      have hsub : ∀ e' ∈ rxy.edges, e' ∈ H.edgeSet := fun e' he' ↦ by
        rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨rxy.edges_subset_edgeSet he', fun heq ↦ hnot (heq ▸ he')⟩
      refine ⟨rxy.transfer H fun e' he' ↦ hsub e' he'⟩
    exact hyP (hxP.trans hrxy_H)
  -- Compare `sym2Dist e` with `sym2Dist s(x, y)` using the MST cycle property.
  have he_le_xy : sym2Dist e ≤ sym2Dist s(x, y) := by
    by_cases hxyT : T.Adj x y
    · have huniq : rxy = Walk.cons hxyT Walk.nil :=
        (hT.existsUnique_path x y).unique hrxy
          (Walk.IsPath.cons Walk.IsPath.nil (by simp [hxyT.ne]))
      rw [huniq] at he_in_rxy
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he_in_rxy
      exact le_of_eq (congrArg sym2Dist he_in_rxy)
    · exact IsMST.le_of_mem_path hMST hxyG hxyT hrxy he_in_rxy
  exact he_le_xy.trans (hq s(x, y) hxy_mem)

/-- **Lemma 6 (`lemma:aux:kt`, `main.tex` lines 610–614, 752–763)**: running Kruskal's algorithm
(`Cslib.Algorithms.Lean.Kruskal.kruskalGraph`) on any graph `G` on `Fin n` (`n ≥ 1`) satisfying
Property `(*)` with `γ ≥ 1` yields a spanning tree `T` that is a `γ`-Kruskal tree of
`(⊤, sym2Dist)`, and executing Kruskal's Union-Find client on `sortEdges (graphEdges G sym2Dist)`
from `UnionFind.init n` returns `kruskalGraph G sym2Dist` in at most
`|E(G)| * (5 * α(|E(G)|, n) + 2)` pointer/link steps. -/
theorem lemma_aux_kt {n : ℕ} (hn : 0 < n) [MetricSpace (Fin n)]
    {γ : ℝ} (hγ : 1 ≤ γ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hstar : SatisfiesPropertyStar γ G) :
    let es := graphEdges G sym2Dist
    let T := toSimpleGraph (kruskalGraph G sym2Dist)
    IsGammaKruskalTree (⊤ : SimpleGraph (Fin n)) sym2Dist γ T ∧
    T.IsTree ∧
    (kruskalGraph G sym2Dist).length + 1 = n ∧
    (UnionFind.run (UnionFind.init n) (kruskalClient (sortEdges es))).value =
      kruskalGraph G sym2Dist ∧
    total id (UnionFind.run (UnionFind.init n) (kruskalClient (sortEdges es))).traces ≤
      G.edgeFinset.card * (5 * Nat.inverseAckermannTwo G.edgeFinset.card n + 2) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hconn : G.Connected := hstar.connected
  have hMST : G.IsMST sym2Dist (toSimpleGraph (kruskalGraph G sym2Dist)) :=
    kruskalGraph_isMST hconn sym2Dist
  have hTree := kruskalGraph_isTree hconn sym2Dist
  have hKT := isGammaKruskalTree_of_isMST_of_propertyStar (by linarith) hstar hMST
  have hrun := UnionFind.tarjan_run_two_param (kruskalClient (sortEdges (graphEdges G sym2Dist)))
  rw [runClient_kruskalClient] at hrun
  dsimp only at hrun
  have hlen_sort : (sortEdges (graphEdges G sym2Dist)).length = G.edgeFinset.card := by
    rw [(sortEdges_perm _).length_eq, length_graphEdges]
  have hkruskal_eq : kruskalScan (Partition.discrete n) (sortEdges (graphEdges G sym2Dist)) =
      kruskalGraph G sym2Dist := rfl
  refine ⟨hKT, hTree.1, hTree.2, hrun.1.trans hkruskal_eq, ?_⟩
  simpa only [List.length_map, hlen_sort] using hrun.2.2

end LemmaAuxKt

/-! ### Multi-Scale Local-BFS Construction and Analytic Helpers -/

section MultiScale

/-- Repaired geometric scale step `τ = 1 + min ((γ - 1) / 2) (min 1 (1 / log n))` for
`prop:algo-property-star` (`main.tex` line 740). Keeps `1 < τ < γ` for every `n ≥ 2, γ > 1` while
matching `1 + 1 / log n` asymptotically and preserving `n ^ (1 / (γ / τ) ^ 2) ≤ e^{3/γ²} n^{1/γ²}`.
-/
noncomputable def scaleRatio (γ : ℝ) (n : ℕ) : ℝ :=
  1 + min ((γ - 1) / 2) (min 1 (1 / Real.log n))

private theorem log_one_add_ge_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ Real.log (1 + u) := by
  have hpos : 0 < 1 + u := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  have h1 : 1 - (1 + u)⁻¹ ≤ Real.log (1 + u) := by linarith
  have h2 : u / 2 ≤ 1 - (1 + u)⁻¹ := by
    have heq : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [hpos.ne']; ring
    rw [heq]
    exact div_le_div_of_nonneg_left hu0 hpos (by linarith)
  exact h2.trans h1

private theorem one_lt_scaleRatio {γ : ℝ} (hγ : 1 < γ) {n : ℕ} (hn : 2 ≤ n) :
    1 < scaleRatio γ n := by
  unfold scaleRatio
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hmin : 0 < min ((γ - 1) / 2) (min 1 (1 / Real.log n)) :=
    lt_min (by linarith) (lt_min zero_lt_one (by positivity))
  linarith

private theorem scaleRatio_lt {γ : ℝ} (hγ : 1 < γ) {n : ℕ} :
    scaleRatio γ n < γ := by
  unfold scaleRatio
  have hle : min ((γ - 1) / 2) (min 1 (1 / Real.log n)) ≤ (γ - 1) / 2 := min_le_left _ _
  linarith

private theorem scaleRatio_le_two (γ : ℝ) (n : ℕ) :
    scaleRatio γ n ≤ 2 := by
  unfold scaleRatio
  have hle : min ((γ - 1) / 2) (min 1 (1 / Real.log n)) ≤ 1 :=
    (min_le_right _ _).trans (min_le_left _ _)
  linarith

private theorem scaleRatio_sub_one_le_inv_log (γ : ℝ) (n : ℕ) :
    scaleRatio γ n - 1 ≤ 1 / Real.log n := by
  unfold scaleRatio
  have hle : min ((γ - 1) / 2) (min 1 (1 / Real.log n)) ≤ 1 / Real.log n :=
    (min_le_right _ _).trans (min_le_right _ _)
  linarith

/-- Exponent preservation across the scale refinement `γ' = γ / scaleRatio γ n`:
`n ^ (1 / (γ / τ) ^ 2) ≤ exp (3 / γ ^ 2) * n ^ (1 / γ ^ 2)` for all `n ≥ 2` and `γ > 1`. -/
private theorem rpow_inv_sq_div_scaleRatio_le {γ : ℝ} (hγ : 1 < γ) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (1 / (γ / scaleRatio γ n) ^ 2) ≤
      Real.exp (3 / γ ^ 2) * (n : ℝ) ^ (1 / γ ^ 2) := by
  set τ := scaleRatio γ n
  have hτ1 : 1 < τ := one_lt_scaleRatio hγ hn
  have hτ2 : τ ≤ 2 := scaleRatio_le_two γ n
  have hτ_sub : τ - 1 ≤ 1 / Real.log n := scaleRatio_sub_one_le_inv_log γ n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hγ_pos : 0 < γ := by linarith
  have hdiff : 1 / (γ / τ) ^ 2 - 1 / γ ^ 2 = (τ - 1) * (τ + 1) / γ ^ 2 := by
    field_simp [hγ_pos.ne', (by linarith : τ ≠ 0)]; ring
  have hexp_le : (1 / (γ / τ) ^ 2 - 1 / γ ^ 2) * Real.log n ≤ 3 / γ ^ 2 := by
    rw [hdiff]
    have h1 : (τ - 1) * (τ + 1) ≤ (1 / Real.log n) * 3 :=
      mul_le_mul hτ_sub (by linarith) (by linarith) (by positivity)
    calc (τ - 1) * (τ + 1) / γ ^ 2 * Real.log n
        = ((τ - 1) * (τ + 1) * Real.log n) / γ ^ 2 := by ring
      _ ≤ ((1 / Real.log n * 3) * Real.log n) / γ ^ 2 := by
          gcongr
      _ = 3 / γ ^ 2 := by field_simp [hlog_pos.ne']
  rw [show 1 / (γ / τ) ^ 2 = (1 / (γ / τ) ^ 2 - 1 / γ ^ 2) + 1 / γ ^ 2 by ring,
    Real.rpow_add hn_pos, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (by positivity)

/-- Upper bound on the number of geometric scales `K = ⌈log δ / log τ⌉₊ + 1`. -/
private theorem scaleCount_le_of_ratio {τ δ : ℝ} (hτ1 : 1 < τ) (hτ2 : τ ≤ 2) (hδ : 1 ≤ δ) :
    ((⌈Real.log δ / Real.log τ⌉₊ + 1 : ℕ) : ℝ) ≤
      (2 / (τ - 1)) * Real.log δ + 2 := by
  have hlogτ : (τ - 1) / 2 ≤ Real.log τ := by
    simpa [add_sub_cancel] using log_one_add_ge_half (u := τ - 1) (by linarith) (by linarith)
  have hlogτ_pos : 0 < Real.log τ := lt_of_lt_of_le (by linarith) hlogτ
  have hlogδ : 0 ≤ Real.log δ := Real.log_nonneg hδ
  have hceil : (⌈Real.log δ / Real.log τ⌉₊ : ℝ) ≤ Real.log δ / Real.log τ + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hlogδ hlogτ_pos.le)).le
  have hdiv : Real.log δ / Real.log τ ≤ (2 / (τ - 1)) * Real.log δ := by
    calc Real.log δ / Real.log τ
        ≤ Real.log δ / ((τ - 1) / 2) :=
          div_le_div_of_nonneg_left hlogδ (by linarith) hlogτ
      _ = (2 / (τ - 1)) * Real.log δ := by field_simp [(by linarith : τ - 1 ≠ 0)]
  push_cast
  linarith

/-- Covering lemma for geometric scales `R_k = d_min * τ ^ k`: every pair `(u, v)` with `u ≠ v` in
a finite metric space `X` falls into some scale `k < ⌈log δ / log τ⌉₊ + 1` with
`dist u v ≤ R_k` and `R_k ≤ τ * dist u v`. -/
private theorem exists_scale_covering {X : Type*} [MetricSpace X] [Fintype X]
    {τ : ℝ} (hτ : 1 < τ) {u v : X} (huv : u ≠ v) :
    let dmin := minPairDist X
    let K : ℕ := ⌈Real.log (metricSpread X) / Real.log τ⌉₊ + 1
    ∃ k : Fin K, Dist.dist u v ≤ dmin * τ ^ k.1 ∧ dmin * τ ^ k.1 ≤ τ * Dist.dist u v := by
  intro dmin K
  have hdmin_pos : 0 < dmin := minPairDist_pos X
  have hd_lo : dmin ≤ Dist.dist u v := minPairDist_le_dist huv
  have hd_hi : Dist.dist u v ≤ maxPairDist X := dist_le_maxPairDist huv
  have hlogτ : 0 < Real.log τ := Real.log_pos hτ
  have hratio_ge1 : 1 ≤ Dist.dist u v / dmin := (one_le_div hdmin_pos).mpr hd_lo
  have hratio_leδ : Dist.dist u v / dmin ≤ metricSpread X := by
    rw [metricSpread_eq]
    exact div_le_div_of_nonneg_right hd_hi hdmin_pos.le
  set k0 : ℕ := ⌈Real.log (Dist.dist u v / dmin) / Real.log τ⌉₊
  have hk0_lt : k0 < K := by
    have hle : k0 ≤ ⌈Real.log (metricSpread X) / Real.log τ⌉₊ := by
      refine Nat.ceil_mono ?_
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith) hratio_leδ) hlogτ.le
    omega
  refine ⟨⟨k0, hk0_lt⟩, ?_, ?_⟩
  · dsimp only
    have hge : Real.log (Dist.dist u v / dmin) / Real.log τ ≤ (k0 : ℝ) := Nat.le_ceil _
    have hlog_le : Real.log (Dist.dist u v / dmin) ≤ Real.log (τ ^ k0) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlogτ).mp hge
    have hpow_ge : Dist.dist u v / dmin ≤ τ ^ k0 :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
    rw [mul_comm]
    exact (div_le_iff₀ hdmin_pos).mp hpow_ge
  · dsimp only
    rcases Nat.eq_zero_or_pos k0 with hk0 | hk0
    · rw [hk0, pow_zero, mul_one]
      exact hd_lo.trans (le_mul_of_one_le_left dist_nonneg hτ.le)
    · have hlt : ((k0 - 1 : ℕ) : ℝ) < Real.log (Dist.dist u v / dmin) / Real.log τ := by
        have h1 : k0 - 1 < k0 := by omega
        exact (Nat.lt_ceil.mp h1)
      have hlog_lt : Real.log (τ ^ (k0 - 1)) < Real.log (Dist.dist u v / dmin) := by
        rw [Real.log_pow]
        exact (lt_div_iff₀ hlogτ).mp hlt
      have hpow_lt : τ ^ (k0 - 1) < Dist.dist u v / dmin :=
        (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
      have hpow_eq : τ ^ k0 = τ * τ ^ (k0 - 1) := by
        conv_lhs => rw [show k0 = (k0 - 1) + 1 by omega, pow_succ']
      rw [hpow_eq, ← mul_assoc, mul_comm dmin τ, mul_assoc]
      have hdm : dmin * τ ^ (k0 - 1) ≤ Dist.dist u v := by
        rw [mul_comm]; exact (le_div_iff₀ hdmin_pos).mp hpow_lt.le
      exact mul_le_mul_of_nonneg_left hdm (by linarith)

/-- Concatenation of edge lists across `K` scales, where scale `k : Fin K` runs `L` independent
copies of Algorithm 2 with threshold `γ' * R k` and hash family `hash k`. -/
noncomputable def multiScaleEdges {X : Type*} [PseudoMetricSpace X]
    {K L : ℕ} {ι : Fin K → Type*} {Y : Fin K → Type*} [∀ k, DecidableEq (Y k)]
    (hash : ∀ k, ι k → X → Y k) (γ' : ℝ) (R : Fin K → ℝ)
    (seeds : ∀ k : Fin K, Fin L → ι k) (xs : List X) : List (X × X) :=
  (List.finRange K).flatMap fun k ↦ multiLocalBfsEdges (hash k) (γ' * R k) (seeds k) xs

/-- Simple graph formed by the multi-scale union `multiScaleEdges`. -/
noncomputable def multiScaleGraph {X : Type*} [PseudoMetricSpace X]
    {K L : ℕ} {ι : Fin K → Type*} {Y : Fin K → Type*} [∀ k, DecidableEq (Y k)]
    (hash : ∀ k, ι k → X → Y k) (γ' : ℝ) (R : Fin K → ℝ)
    (seeds : ∀ k : Fin K, Fin L → ι k) (xs : List X) : SimpleGraph X :=
  graphOfEdges (multiScaleEdges hash γ' R seeds xs)

/-- Total BFS work across all `K` scales and `L` runs per scale. -/
noncomputable def multiScaleWork {X : Type*} [PseudoMetricSpace X]
    {K L : ℕ} {ι : Fin K → Type*} {Y : Fin K → Type*} [∀ k, DecidableEq (Y k)]
    (hash : ∀ k, ι k → X → Y k) (γ' : ℝ) (R : Fin K → ℝ)
    (seeds : ∀ k : Fin K, Fin L → ι k) (xs : List X) : ℕ :=
  ∑ k : Fin K, multiLocalBfsWork (hash k) (γ' * R k) (seeds k) xs

/-- Core multi-scale analysis theorem: given `K ≥ 1` positive scales `R k = d_min * τ ^ k`
covering all pairwise distances (`τ > 1`, `γ' = γ / τ ≥ 1`), and at each scale `k` an LSH family
with near probability `≥ p₁ > 0` and far probability `≤ 1 / n`, running `coro_kt_bfs` with
`M = K` at each scale produces a multi-scale graph satisfying:
1. Deterministically at most `K * L * n` edges;
2. Expected total BFS work at most `(7 / 2) * K * L * n`;
3. Failure probability at most `1 / n` for `SatisfiesPropertyStar γ`. -/
private theorem multiScale_core {X : Type*} [MetricSpace X] [Fintype X]
    {γ τ p₁ : ℝ} (hτ : 1 < τ) (hγτ : τ ≤ γ) (hp₁ : 0 < p₁)
    {n : ℕ} (hn : 2 ≤ n) (xs : List X) (hxs_mem : ∀ x : X, x ∈ xs)
    (hxs_len : xs.length = n)
    (K : ℕ := ⌈Real.log (metricSpread X) / Real.log τ⌉₊ + 1)
    (hK_eq : K = ⌈Real.log (metricSpread X) / Real.log τ⌉₊ + 1)
    {ι : Fin K → Type*} {Y : Fin K → Type*}
    [∀ k, MeasurableSpace (ι k)] [∀ k, DecidableEq (Y k)]
    (seed : ∀ k, Measure (ι k)) [∀ k, IsProbabilityMeasure (seed k)]
    (hash : ∀ k, ι k → X → Y k)
    (hmeas : ∀ k, ∀ u ∈ xs, ∀ v ∈ xs, MeasurableSet {i | hash k i u = hash k i v})
    (hLSH : ∀ k : Fin K,
      let Rk := minPairDist X * τ ^ k.1
      IsLocalitySensitive (measureCollisionProb (seed k) (hash k))
        (fun x y ↦ Dist.dist x y ≤ Rk) (fun x y ↦ (γ / τ) * Rk ≤ Dist.dist x y)
        p₁ ((n : ℝ)⁻¹)) :
    let γ' := γ / τ
    let R : Fin K → ℝ := fun k ↦ minPairDist X * τ ^ k.1
    let L : ℕ := ⌈(3 * Real.log n + Real.log K) / p₁⌉₊
    let μ : Measure (∀ k : Fin K, Fin L → ι k) :=
      Measure.pi fun k ↦ Measure.pi fun _ : Fin L ↦ seed k
    (∀ seeds : ∀ k : Fin K, Fin L → ι k,
      (multiScaleEdges hash γ' R seeds xs).length ≤ K * L * n) ∧
    (∫⁻ seeds, (multiScaleWork hash γ' R seeds xs : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal (7 / 2 * (K : ℝ) * (L : ℝ) * (n : ℝ))) ∧
    μ.real {seeds | ¬ SatisfiesPropertyStar γ (multiScaleGraph hash γ' R seeds xs)} ≤
      (n : ℝ)⁻¹ := by
  classical
  cases hxs_len
  intro γ' R L μ
  set n := xs.length
  have hn2 : 2 ≤ n := hn
  have hn_pos : 0 < n := by omega
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < K := by positivity
  have hγ'1 : 1 ≤ γ' := (one_le_div (by linarith)).mpr hγτ
  have hR_nonneg : ∀ k : Fin K, 0 ≤ R k := fun k ↦
    mul_nonneg (minPairDist_pos X).le (pow_nonneg (by linarith) _)
  -- Apply `coro_kt_bfs` at every scale `k : Fin K` with `M = K`.
  have hscale : ∀ k : Fin K,
      (∀ s : Fin L → ι k,
        (multiLocalBfsEdges (hash k) (γ' * R k) s xs).length ≤ L * n ∧
        ∀ e ∈ multiLocalBfsEdges (hash k) (γ' * R k) s xs, Dist.dist e.1 e.2 ≤ γ' * R k) ∧
      (∫⁻ s, (multiLocalBfsWork (hash k) (γ' * R k) s xs : ℝ≥0∞)
          ∂(Measure.pi fun _ : Fin L ↦ seed k) ≤
        ENNReal.ofReal (7 / 2 * (L : ℝ) * (n : ℝ))) ∧
      (Measure.pi fun _ : Fin L ↦ seed k).real {s : Fin L → ι k |
        ∃ u ∈ xs, ∃ v ∈ xs, Dist.dist u v ≤ R k ∧
          ¬ (multiLocalBfsGraph (hash k) (γ' * R k) s xs).Reachable u v} ≤
        ((K : ℝ) * (n : ℝ))⁻¹ := fun k ↦
    coro_kt_bfs (seed k) (hash k) hγ'1 (hR_nonneg k) hp₁ xs hn2 K hK1 (hmeas k) (hLSH k)
  -- (1) Deterministic edge count bound.
  have hdet : ∀ seeds : ∀ k : Fin K, Fin L → ι k,
      (multiScaleEdges hash γ' R seeds xs).length ≤ K * L * n := by
    intro seeds
    rw [multiScaleEdges, List.length_flatMap]
    calc ((List.finRange K).map fun k ↦
            (multiLocalBfsEdges (hash k) (γ' * R k) (seeds k) xs).length).sum
        ≤ ((List.finRange K).map fun _ ↦ L * n).sum :=
          List.sum_le_sum fun k _ ↦ (hscale k).1 (seeds k) |>.1
      _ = K * L * n := by simp [List.sum_replicate, mul_assoc]
  -- (2) Expected total BFS work bound via measurable far-pair bound + `measurePreserving_eval`.
  have hwork : ∫⁻ seeds, (multiScaleWork hash γ' R seeds xs : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal (7 / 2 * (K : ℝ) * (L : ℝ) * (n : ℝ)) := by
    let F : ∀ k : Fin K, ι k → ℝ≥0∞ := fun k i ↦
      ((xs.map fun u ↦ xs.countP fun v ↦
        decide (hash k i u = hash k i v) && !(nearPred (γ' * R k) u v)).sum : ℝ≥0∞)
    have hF_spec : ∀ k : Fin K,
        Measurable (F k) ∧ ∫⁻ i, F k i ∂(seed k) ≤ ENNReal.ofReal (n : ℝ) :=
      fun k ↦ farCollidingSum_spec (seed k) (hash k) xs hn_pos (hmeas k)
        (fun u _ v _ hdist ↦ (hLSH k).le_of_far u v hdist)
    have hF_meas : ∀ k : Fin K, Measurable (F k) := fun k ↦ (hF_spec k).1
    have hF_lint : ∀ k : Fin K, ∫⁻ i, F k i ∂(seed k) ≤ ENNReal.ofReal (n : ℝ) :=
      fun k ↦ (hF_spec k).2
    let G_ub : Fin K → (∀ k : Fin K, Fin L → ι k) → ℝ≥0∞ := fun k seeds ↦
      ∑ j : Fin L, (((3 * n : ℕ) : ℝ≥0∞) + F k (seeds k j) / 2)
    have hpt : ∀ seeds, (multiScaleWork hash γ' R seeds xs : ℝ≥0∞) ≤
        ∑ k : Fin K, G_ub k seeds := fun seeds ↦ by
      rw [multiScaleWork, Nat.cast_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [multiLocalBfsWork_eq, Nat.cast_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hdet_j := localBfs_deterministic (nearPred (γ' * R k))
        (nearPred_symm (γ' * R k)) (nearPred_refl (mul_nonneg (by linarith) (hR_nonneg k)))
        (hash k (seeds k j)) xs
      have hw_le : ((localBfs (nearPred (γ' * R k)) (hash k (seeds k j)) xs).2.2 : ℝ≥0∞) ≤
          ((3 * n : ℕ) : ℝ≥0∞) +
            ((localBfs (nearPred (γ' * R k)) (hash k (seeds k j)) xs).2.1 : ℝ≥0∞) := by
        exact_mod_cast hdet_j.2.2.1
      have hc_le : ((localBfs (nearPred (γ' * R k)) (hash k (seeds k j)) xs).2.1 : ℝ≥0∞) ≤
          F k (seeds k j) / 2 := by
        have h2 : (2 : ℝ≥0∞) *
            ((localBfs (nearPred (γ' * R k)) (hash k (seeds k j)) xs).2.1 : ℝ≥0∞) ≤
            F k (seeds k j) := by
          dsimp only [F]
          exact_mod_cast hdet_j.2.2.2.1
        exact (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
          (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))).mpr (by rwa [mul_comm])
      exact hw_le.trans (add_le_add le_rfl hc_le)
    have hG_meas : ∀ k : Fin K, Measurable (G_ub k) := fun k ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.add
          (((hF_meas k).comp ((measurable_pi_apply j).comp (measurable_pi_apply k))).div_const 2)
    have hG_lint : ∀ k : Fin K, ∫⁻ seeds, G_ub k seeds ∂μ ≤
        ENNReal.ofReal (7 / 2 * (L : ℝ) * (n : ℝ)) := fun k ↦ by
      have hterm_meas : ∀ j : Fin L,
          Measurable (fun seeds : ∀ k' : Fin K, Fin L → ι k' ↦
            ((3 * n : ℕ) : ℝ≥0∞) + F k (seeds k j) / 2) := fun j ↦
        measurable_const.add
          (((hF_meas k).comp ((measurable_pi_apply j).comp (measurable_pi_apply k))).div_const 2)
      have hsum_L : ∀ s : Finset (Fin L),
          ∫⁻ seeds, (∑ j ∈ s, (((3 * n : ℕ) : ℝ≥0∞) + F k (seeds k j) / 2)) ∂μ =
            ∑ j ∈ s, ∫⁻ seeds, (((3 * n : ℕ) : ℝ≥0∞) + F k (seeds k j) / 2) ∂μ := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s' ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [lintegral_add_left (hterm_meas a), ih]
      have hterm_le : ∀ j : Fin L,
          ∫⁻ seeds, (((3 * n : ℕ) : ℝ≥0∞) + F k (seeds k j) / 2) ∂μ ≤
            ENNReal.ofReal (7 / 2 * (n : ℝ)) := fun j ↦ by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        have hdiv : ∫⁻ seeds, F k (seeds k j) / 2 ∂μ = (∫⁻ seeds, F k (seeds k j) ∂μ) / 2 := by
          simp_rw [div_eq_mul_inv]
          exact lintegral_mul_const _
            ((hF_meas k).comp ((measurable_pi_apply j).comp (measurable_pi_apply k)))
        rw [hdiv]
        have hmp : MeasurePreserving
            (fun seeds : ∀ k' : Fin K, Fin L → ι k' ↦ seeds k j) μ (seed k) :=
          (measurePreserving_eval (fun _ : Fin L ↦ seed k) j).comp
            (measurePreserving_eval (fun k' : Fin K ↦ Measure.pi fun _ : Fin L ↦ seed k') k)
        have hcomp : ∫⁻ seeds, F k (seeds k j) ∂μ = ∫⁻ i, F k i ∂(seed k) :=
          hmp.lintegral_comp (hF_meas k)
        rw [hcomp]
        calc ((3 * n : ℕ) : ℝ≥0∞) + (∫⁻ i, F k i ∂(seed k)) / 2
            ≤ ENNReal.ofReal (3 * (n : ℝ)) + ENNReal.ofReal (n : ℝ) / 2 := by
              refine add_le_add ?_ (ENNReal.div_le_div_right (hF_lint k) 2)
              rw [Nat.cast_mul, Nat.cast_ofNat, ← ENNReal.ofReal_natCast n,
                ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
          _ = ENNReal.ofReal (3 * (n : ℝ)) + ENNReal.ofReal ((n : ℝ) / 2) := by
              rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos zero_lt_two]
          _ = ENNReal.ofReal (7 / 2 * (n : ℝ)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      calc ∫⁻ seeds, G_ub k seeds ∂μ
          = ∑ j : Fin L, ∫⁻ seeds, (((3 * n : ℕ) : ℝ≥0∞) + F k (seeds k j) / 2) ∂μ :=
            hsum_L Finset.univ
        _ ≤ ∑ _j : Fin L, ENNReal.ofReal (7 / 2 * (n : ℝ)) :=
            Finset.sum_le_sum fun j _ ↦ hterm_le j
        _ = (L : ℝ≥0∞) * ENNReal.ofReal (7 / 2 * (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ENNReal.ofReal (7 / 2 * (L : ℝ) * (n : ℝ)) := by
            rw [← ENNReal.ofReal_natCast L, ← ENNReal.ofReal_mul (Nat.cast_nonneg L)]
            congr 1; ring
    have hsum_K : ∀ s : Finset (Fin K),
        ∫⁻ seeds, (∑ k ∈ s, G_ub k seeds) ∂μ = ∑ k ∈ s, ∫⁻ seeds, G_ub k seeds ∂μ := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [lintegral_add_left (hG_meas a), ih]
    calc ∫⁻ seeds, (multiScaleWork hash γ' R seeds xs : ℝ≥0∞) ∂μ
        ≤ ∫⁻ seeds, (∑ k : Fin K, G_ub k seeds) ∂μ := lintegral_mono hpt
      _ = ∑ k : Fin K, ∫⁻ seeds, G_ub k seeds ∂μ := hsum_K Finset.univ
      _ ≤ ∑ _k : Fin K, ENNReal.ofReal (7 / 2 * (L : ℝ) * (n : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ hG_lint k
      _ = (K : ℝ≥0∞) * ENNReal.ofReal (7 / 2 * (L : ℝ) * (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal (7 / 2 * (K : ℝ) * (L : ℝ) * (n : ℝ)) := by
          rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
          congr 1; ring
  -- (3) Failure probability via union bound over the `K` scales.
  have hfail : μ.real {seeds | ¬ SatisfiesPropertyStar γ (multiScaleGraph hash γ' R seeds xs)} ≤
      (n : ℝ)⁻¹ := by
    let BadScale : ∀ k : Fin K, Set (Fin L → ι k) := fun k ↦
      {s | ∃ u ∈ xs, ∃ v ∈ xs, Dist.dist u v ≤ R k ∧
        ¬ (multiLocalBfsGraph (hash k) (γ' * R k) s xs).Reachable u v}
    have hsub : {seeds | ¬ SatisfiesPropertyStar γ (multiScaleGraph hash γ' R seeds xs)} ⊆
        ⋃ k : Fin K, (Function.eval k) ⁻¹' (BadScale k) := by
      intro seeds hbad
      rw [Set.mem_iUnion]
      by_contra hall
      push Not at hall
      apply hbad
      rw [satisfiesPropertyStar_iff]
      intro u v
      rcases eq_or_ne u v with rfl | huv
      · exact ⟨Walk.nil, fun e he ↦ by simp at he⟩
      · obtain ⟨k0, hlo, hhi⟩ := exists_scale_covering hτ huv
        let k : Fin K := ⟨k0.1, hK_eq ▸ k0.2⟩
        have hgood := hall k
        simp only [Set.mem_preimage, BadScale, Set.mem_ofPred_eq, not_exists, not_and,
          not_not] at hgood
        have hreach_k : (multiLocalBfsGraph (hash k) (γ' * R k) (seeds k) xs).Reachable u v :=
          hgood u (hxs_mem u) v (hxs_mem v) hlo
        obtain ⟨p⟩ := hreach_k
        have hle_k : multiLocalBfsGraph (hash k) (γ' * R k) (seeds k) xs ≤
            multiScaleGraph hash γ' R seeds xs := by
          intro a b hab
          rw [multiLocalBfsGraph_eq] at hab
          unfold multiScaleGraph
          rw [graphOfEdges_adj] at hab ⊢
          obtain ⟨⟨e, he, hsym'⟩, hne⟩ := hab
          exact ⟨⟨e, List.mem_flatMap.mpr ⟨k, List.mem_finRange k, he⟩, hsym'⟩, hne⟩
        refine ⟨p.mapLe hle_k, fun e he ↦ ?_⟩
        have he_orig : e ∈ p.edges := by
          simpa [Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq] using he
        have hadj := p.edges_subset_edgeSet he_orig
        induction e using Sym2.ind with
        | _ a b =>
          have hab : (multiLocalBfsGraph (hash k) (γ' * R k) (seeds k) xs).Adj a b := hadj
          rw [multiLocalBfsGraph_eq, graphOfEdges_adj] at hab
          obtain ⟨⟨q, hq, hsym'⟩, _⟩ := hab
          have hq_dist := (hscale k).1 (seeds k) |>.2 q hq
          have heq_d : sym2Dist s(a, b) = Dist.dist q.1 q.2 := by
            rw [hsym']; rfl
          rw [heq_d]
          calc Dist.dist q.1 q.2 ≤ γ' * R k := hq_dist
            _ = (γ / τ) * (minPairDist X * τ ^ k.1) := rfl
            _ ≤ (γ / τ) * (τ * Dist.dist u v) :=
                mul_le_mul_of_nonneg_left hhi (by positivity)
            _ = γ * Dist.dist u v := by field_simp [(by linarith : τ ≠ 0)]
    have hmeas_le : μ {seeds | ¬ SatisfiesPropertyStar γ (multiScaleGraph hash γ' R seeds xs)} ≤
        ENNReal.ofReal ((n : ℝ)⁻¹) := by
      calc μ _ ≤ μ (⋃ k : Fin K, (Function.eval k) ⁻¹' (BadScale k)) := measure_mono hsub
        _ ≤ ∑ k : Fin K, μ ((Function.eval k) ⁻¹' (BadScale k)) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ k : Fin K, ENNReal.ofReal (((K : ℝ) * (n : ℝ))⁻¹) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hmp := measurePreserving_eval
              (fun k' : Fin K ↦ Measure.pi fun _ : Fin L ↦ seed k') k
            have hle_map : μ ((Function.eval k) ⁻¹' (BadScale k)) ≤
                (Measure.pi fun _ : Fin L ↦ seed k) (BadScale k) := by
              rw [← hmp.map_eq]
              exact Measure.le_map_apply
                (f := fun f : (∀ k' : Fin K, Fin L → ι k') ↦ f k)
                (measurable_pi_apply k).aemeasurable (BadScale k)
            refine hle_map.trans ?_
            rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal (hscale k).2.2
        _ = (K : ℝ≥0∞) * ENNReal.ofReal (((K : ℝ) * (n : ℝ))⁻¹) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ENNReal.ofReal ((n : ℝ)⁻¹) := by
            rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
            congr 1
            field_simp [hK_pos.ne', (by positivity : (n : ℝ) ≠ 0)]
    rw [Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  exact ⟨hdet, hwork, hfail⟩

end MultiScale

/-! ### Proposition 5 (`prop:algo-property-star`) and Theorem 1 (`thm:gammakt`) -/

section PropAndThm

/-- **Proposition 5 (`prop:algo-property-star`, parametric version, `main.tex` lines 605–607,
735–746)**: given any finite metric space `X` (`n = |X| ≥ 2`, spread `δ = metricSpread X`),
`γ > 1`, and for each radius `R > 0` an exact `(1 / γ'^2, γ', R)`-LSH family with
`γ' = γ / scaleRatio γ n`, multi-scale Local-BFS produces a graph `G` with:
1. `K = ⌈log δ / log τ⌉₊ + 1 ≤ 2 * (2 / (γ - 1) + 1) * (log n + 1) * log δ + 2` scales;
2. `L ≤ (3 * log n + log K) * exp (3 / γ ^ 2) * n ^ (1 / γ ^ 2) + 1` runs per scale;
3. Deterministically at most `K * L * n` edges (`Õ(n^{1+1/γ²} log δ)`);
4. Expected BFS work at most `(7 / 2) * K * L * n` (`Õ(n^{1+1/γ²} log δ)`);
5. Probability at least `1 - 1 / n` of satisfying Property `(*)` with parameter `γ`. -/
theorem prop_algo_property_star_parametric {X : Type*} [MetricSpace X] [Fintype X]
    {γ : ℝ} (hγ : 1 < γ) {n : ℕ} (hn : 2 ≤ n)
    (xs : List X) (hxs_mem : ∀ x : X, x ∈ xs) (hxs_len : xs.length = n)
    {ι : ℝ → Type*} {Y : ℝ → Type*} [∀ R, MeasurableSpace (ι R)] [∀ R, DecidableEq (Y R)]
    (seed : ∀ R, Measure (ι R)) [∀ R, IsProbabilityMeasure (seed R)]
    (hash : ∀ R, ι R → X → Y R)
    (hmeas : ∀ R > 0, ∀ u ∈ xs, ∀ v ∈ xs, MeasurableSet {i | hash R i u = hash R i v})
    (hLSH : ∀ R > 0,
      IsRhoLSH (seed R) (hash R) n (1 / (γ / scaleRatio γ n) ^ 2)
        (γ / scaleRatio γ n) R) :
    let τ := scaleRatio γ n
    let γ' := γ / τ
    let K : ℕ := ⌈Real.log (metricSpread X) / Real.log τ⌉₊ + 1
    let R : Fin K → ℝ := fun k ↦ minPairDist X * τ ^ k.1
    let p₁ : ℝ := ((n : ℝ) ^ (1 / γ' ^ 2))⁻¹
    let L : ℕ := ⌈(3 * Real.log n + Real.log K) / p₁⌉₊
    let μ : Measure (∀ k : Fin K, Fin L → ι (R k)) :=
      Measure.pi fun k ↦ Measure.pi fun _ : Fin L ↦ seed (R k)
    ((K : ℝ) ≤ 2 * (2 / (γ - 1) + 1) * (Real.log n + 1) * Real.log (metricSpread X) + 2) ∧
    ((L : ℝ) ≤ (3 * Real.log n + Real.log K) * Real.exp (3 / γ ^ 2) * (n : ℝ) ^ (1 / γ ^ 2) + 1) ∧
    (∀ seeds : ∀ k : Fin K, Fin L → ι (R k),
      (multiScaleEdges (fun k ↦ hash (R k)) γ' R seeds xs).length ≤ K * L * n) ∧
    (∫⁻ seeds, (multiScaleWork (fun k ↦ hash (R k)) γ' R seeds xs : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal (7 / 2 * (K : ℝ) * (L : ℝ) * (n : ℝ))) ∧
    μ.real {seeds | ¬ SatisfiesPropertyStar γ
        (multiScaleGraph (fun k ↦ hash (R k)) γ' R seeds xs)} ≤
      (n : ℝ)⁻¹ := by
  intro τ γ' K R p₁ L μ
  have hτ1 : 1 < τ := one_lt_scaleRatio hγ hn
  have hτ_lt : τ < γ := scaleRatio_lt hγ
  have hτ2 : τ ≤ 2 := scaleRatio_le_two γ n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hp₁_pos : 0 < p₁ := by positivity
  have hR_pos : ∀ k : Fin K, 0 < R k := fun k ↦
    mul_pos (minPairDist_pos X) (pow_pos (by linarith) _)
  -- Scale count bound.
  have hK_le : (K : ℝ) ≤
      2 * (2 / (γ - 1) + 1) * (Real.log n + 1) * Real.log (metricSpread X) + 2 := by
    have hbase := scaleCount_le_of_ratio hτ1 hτ2 (one_le_metricSpread X)
    have hinv_le : 1 / (τ - 1) ≤ (2 / (γ - 1) + 1) * (Real.log n + 1) := by
      have hτ_def : τ - 1 = min ((γ - 1) / 2) (min 1 (1 / Real.log n)) := by
        simp [τ, scaleRatio]
      rw [hτ_def]
      rcases le_total ((γ - 1) / 2) (min 1 (1 / Real.log n)) with h1 | h1
      · rw [min_eq_left h1]
        have heq : 1 / ((γ - 1) / 2) = 2 / (γ - 1) := by field_simp [(by linarith : γ - 1 ≠ 0)]
        rw [heq]
        nlinarith [div_nonneg zero_le_two (by linarith : 0 ≤ γ - 1)]
      · rw [min_eq_right h1]
        rcases le_total (1 : ℝ) (1 / Real.log n) with h2 | h2
        · rw [min_eq_left h2, div_one]
          nlinarith [div_nonneg zero_le_two (by linarith : 0 ≤ γ - 1)]
        · rw [min_eq_right h2, one_div_one_div]
          nlinarith [div_nonneg zero_le_two (by linarith : 0 ≤ γ - 1)]
    have hlogδ_nonneg : 0 ≤ Real.log (metricSpread X) :=
      Real.log_nonneg (one_le_metricSpread X)
    have h2inv : 2 / (τ - 1) ≤ 2 * (2 / (γ - 1) + 1) * (Real.log n + 1) := by
      have := mul_le_mul_of_nonneg_left hinv_le zero_le_two
      linarith [show 2 * (1 / (τ - 1)) = 2 / (τ - 1) by ring]
    calc (K : ℝ) ≤ (2 / (τ - 1)) * Real.log (metricSpread X) + 2 := hbase
      _ ≤ (2 * (2 / (γ - 1) + 1) * (Real.log n + 1)) * Real.log (metricSpread X) + 2 := by
          gcongr
  -- Run count bound using `rpow_inv_sq_div_scaleRatio_le`.
  have hL_le : (L : ℝ) ≤
      (3 * Real.log n + Real.log K) * Real.exp (3 / γ ^ 2) * (n : ℝ) ^ (1 / γ ^ 2) + 1 := by
    have hK_ge1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have hnum_nonneg : 0 ≤ 3 * Real.log n + Real.log K :=
      add_nonneg (by positivity) (Real.log_nonneg hK_ge1)
    have hceil : (L : ℝ) ≤ (3 * Real.log n + Real.log K) / p₁ + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg hnum_nonneg hp₁_pos.le)).le
    have hdiv_eq : (3 * Real.log n + Real.log K) / p₁ =
        (3 * Real.log n + Real.log K) * (n : ℝ) ^ (1 / γ' ^ 2) := by
      dsimp only [p₁]; rw [div_inv_eq_mul]
    rw [hdiv_eq] at hceil
    have hrpow := rpow_inv_sq_div_scaleRatio_le hγ hn
    have hmul : (3 * Real.log n + Real.log K) * (n : ℝ) ^ (1 / γ' ^ 2) ≤
        (3 * Real.log n + Real.log K) * (Real.exp (3 / γ ^ 2) * (n : ℝ) ^ (1 / γ ^ 2)) :=
      mul_le_mul_of_nonneg_left hrpow hnum_nonneg
    linarith
  have hcore := multiScale_core hτ1 hτ_lt.le hp₁_pos hn xs hxs_mem hxs_len K rfl
    (fun k ↦ seed (R k)) (fun k ↦ hash (R k))
    (fun k u hu v hv ↦ hmeas (R k) (hR_pos k) u hu v hv)
    (fun k ↦ by
      have h1 := hLSH (R k) (hR_pos k)
      refine ⟨fun x y hnear ↦ ?_, fun x y hfar ↦ ?_⟩
      · have := h1.near_le hnear
        rwa [Real.rpow_neg (Nat.cast_nonneg n)] at this
      · exact h1.far_le hfar)
  exact ⟨hK_le, hL_le, hcore.1, hcore.2.1, hcore.2.2⟩

/-- **Proposition 5 (`prop:algo-property-star`, unconditional Euclidean version, `main.tex`
lines 605–607, 735–746)**: for every `γ > 1` and `ε > 0`, there exist explicit Andoni–Indyk
ball-carving parameters `(t, U, w, p₁, p₂)`, a fixed geometric step `τ₀ > 1`, and constants
`C_hash, C_K > 0` (all independent of dimension `d`, point count `n`, and point set `pts`) such
that for every `d : ℕ`, `n ≥ 2`, and injective point configuration
`pts : Fin n → EuclideanSpace ℝ (Fin d)` (equipped with the induced Euclidean metric and spread
`δ = metricSpread (Fin n)`), multi-scale Local-BFS over `K = ⌈log δ / log τ₀⌉₊ + 1` scales
produces a graph on `Fin n` with:
1. `K ≤ C_K * (log δ + 1)` scales;
2. `L ≤ ((3 * log n + log K) / p₁) * n ^ (1 / γ ^ 2 + ε) + 1` runs per scale;
3. Deterministically at most `K * L * n` edges;
4. Expected BFS work at most `(7 / 2) * K * L * n`;
5. Total hash evaluation cost at most `K * L * n * C_hash * (d + 1) * (log n + 1)`;
6. Probability at least `1 - 1 / n` of satisfying Property `(*)` with parameter `γ`. -/
theorem prop_algo_property_star_euclidean {γ ε : ℝ} (hγ : 1 < γ) (hε : 0 < ε) :
    ∃ (t U : ℕ) (τ₀ w p₁ p₂ C_hash C_K : ℝ),
      2 ≤ t ∧ 1 ≤ U ∧ 1 < τ₀ ∧ τ₀ < γ ∧ 0 < w ∧ 0 < p₁ ∧ 0 < p₂ ∧ p₂ < p₁ ∧
      0 < C_hash ∧ 0 < C_K ∧
      ∀ (d n : ℕ) (_hn : 2 ≤ n) (pts : Fin n → EuclideanSpace ℝ (Fin d))
        (hpts : Function.Injective pts),
        let _ : MetricSpace (Fin n) := MetricSpace.induced pts hpts inferInstance
        let δ := metricSpread (Fin n)
        let K : ℕ := ⌈Real.log δ / Real.log τ₀⌉₊ + 1
        let k_and := numHashes n p₂
        let R : Fin K → ℝ := fun k ↦ minPairDist (Fin n) * τ₀ ^ k.1
        let L : ℕ := ⌈(3 * Real.log n + Real.log K) /
          (p₁ * (n : ℝ) ^ (-(1 / γ ^ 2 + ε)))⌉₊
        let baseSeed := Measure.pi fun _ : Fin k_and ↦ andoniIndykMeasure d t U w
        let scaleHash : Fin K → (Fin k_and →
            (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ))) →
            Fin n → (Fin k_and → Option (Fin U × (Fin t → ℤ))) :=
          fun k i x ↦ andHash (andoniIndykHash d t U w) k_and i ((R k)⁻¹ • pts x)
        let μ : Measure (Fin K → Fin L → (Fin k_and →
            (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ)))) :=
          Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin L ↦ baseSeed
        ((K : ℝ) ≤ C_K * (Real.log δ + 1)) ∧
        ((L : ℝ) ≤ ((3 * Real.log n + Real.log K) / p₁) * (n : ℝ) ^ (1 / γ ^ 2 + ε) + 1) ∧
        (∀ seeds : Fin K → Fin L → (Fin k_and →
            (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ))),
          (multiScaleEdges scaleHash (γ / τ₀) R seeds (List.finRange n)).length ≤ K * L * n) ∧
        (∫⁻ seeds, (multiScaleWork scaleHash (γ / τ₀) R seeds (List.finRange n) : ℝ≥0∞) ∂μ ≤
          ENNReal.ofReal (7 / 2 * (K : ℝ) * (L : ℝ) * (n : ℝ))) ∧
        (((K * L * n * (k_and * andoniIndykEvalOps d t U) : ℕ) : ℝ) ≤
          (K : ℝ) * (L : ℝ) * (n : ℝ) * C_hash * ((d : ℝ) + 1) * (Real.log n + 1)) ∧
        μ.real {seeds | ¬ SatisfiesPropertyStar γ
            (multiScaleGraph scaleHash (γ / τ₀) R seeds (List.finRange n))} ≤
          (n : ℝ)⁻¹ := by
  -- Choose a fixed geometric step `τ₀ > 1` with `τ₀ < γ`, `τ₀ ≤ 2`, and
  -- `1 / (γ / τ₀) ^ 2 + ε / 2 ≤ 1 / γ ^ 2 + ε`.
  have hγ_pos : 0 < γ := by linarith
  set τ₀ : ℝ := min ((γ + 1) / 2) (min 2 (Real.sqrt (1 + ε * γ ^ 2 / 2)))
  have hsqrt_gt1 : 1 < Real.sqrt (1 + ε * γ ^ 2 / 2) := by
    rw [Real.lt_sqrt zero_le_one]; nlinarith [mul_pos hε (sq_pos_of_pos hγ_pos)]
  have hτ₀_gt1 : 1 < τ₀ := lt_min (by linarith) (lt_min (by norm_num) hsqrt_gt1)
  have hτ₀_ltγ : τ₀ < γ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hτ₀_le2 : τ₀ ≤ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ₀_le_sqrt : τ₀ ≤ Real.sqrt (1 + ε * γ ^ 2 / 2) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hγ₀_gt1 : 1 < γ / τ₀ := (one_lt_div (by linarith)).mpr hτ₀_ltγ
  have hexp_le : 1 / (γ / τ₀) ^ 2 + ε / 2 ≤ 1 / γ ^ 2 + ε := by
    have hτsq : τ₀ ^ 2 ≤ 1 + ε * γ ^ 2 / 2 := by
      have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ε * γ ^ 2 / 2)
      nlinarith [Real.sqrt_nonneg (1 + ε * γ ^ 2 / 2)]
    have heq : 1 / (γ / τ₀) ^ 2 = τ₀ ^ 2 / γ ^ 2 := by
      field_simp [hγ_pos.ne', (by linarith : τ₀ ≠ 0)]
    rw [heq]
    have hdiv : τ₀ ^ 2 / γ ^ 2 ≤ (1 + ε * γ ^ 2 / 2) / γ ^ 2 :=
      div_le_div_of_nonneg_right hτsq (sq_nonneg γ)
    have hsimp : (1 + ε * γ ^ 2 / 2) / γ ^ 2 = 1 / γ ^ 2 + ε / 2 := by
      field_simp [hγ_pos.ne']
    linarith
  -- Invoke `exists_andHash_ballCarvingLSH` ONCE at `c = γ / τ₀`, `R = 1`, `ε' = ε / 2`.
  obtain ⟨t, U, w, p₁, p₂, C_hash, ht2, hU1, hw, hp₂, hp₂₁, hp₁_le1, hChash, _, hAI⟩ :=
    exists_andHash_ballCarvingLSH hγ₀_gt1 zero_lt_one (half_pos hε)
  have hp₁_pos : 0 < p₁ := hp₂.trans hp₂₁
  set C_K : ℝ := 2 / (τ₀ - 1) + 2
  have hCK_pos : 0 < C_K := by positivity
  refine ⟨t, U, τ₀, w, p₁, p₂, C_hash, C_K, ht2, hU1, hτ₀_gt1, hτ₀_ltγ, hw, hp₁_pos, hp₂, hp₂₁,
    hChash, hCK_pos, ?_⟩
  intro d n hn pts hpts _ δ K k_and R L baseSeed scaleHash μ
  have : IsProbabilityMeasure (andoniIndykMeasure d t U w) :=
    isProbabilityMeasure_andoniIndykMeasure d t U hw
  have : IsProbabilityMeasure baseSeed := by
    dsimp only [baseSeed]; infer_instance
  have hAI_dn := hAI d n (by omega)
  have hR_pos : ∀ k : Fin K, 0 < R k := fun k ↦
    mul_pos (minPairDist_pos (Fin n)) (pow_pos (by linarith) _)
  have hp_eff_pos : 0 < p₁ * (n : ℝ) ^ (-(1 / γ ^ 2 + ε)) := by positivity
  -- Verify measurability of `andHash` collision events on scaled points.
  have hmeas_scale : ∀ k : Fin K, ∀ u ∈ List.finRange n, ∀ v ∈ List.finRange n,
      MeasurableSet {i | scaleHash k i u = scaleHash k i v} := fun k u _ v _ ↦ by
    have heq : {i : Fin k_and → (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ)) |
        scaleHash k i u = scaleHash k i v} =
        Set.pi Set.univ fun _ : Fin k_and ↦
          {p | andoniIndykHash d t U w p ((R k)⁻¹ • pts u) =
            andoniIndykHash d t U w p ((R k)⁻¹ • pts v)} := by
      ext i
      simp only [scaleHash, andHash, Set.mem_ofPred_eq, Set.mem_univ_pi, funext_iff]
    rw [heq]
    exact MeasurableSet.univ_pi fun _ ↦
      measurableSet_andoniIndykHash_eq d t U hw ((R k)⁻¹ • pts u) ((R k)⁻¹ • pts v)
  -- Verify LSH bounds on `(Fin n, MetricSpace.induced pts hpts)` at every scale `R k`.
  have hLSH_scale : ∀ k : Fin K,
      IsLocalitySensitive (measureCollisionProb baseSeed (scaleHash k))
        (fun x y ↦ Dist.dist x y ≤ R k) (fun x y ↦ (γ / τ₀) * R k ≤ Dist.dist x y)
        (p₁ * (n : ℝ) ^ (-(1 / γ ^ 2 + ε))) ((n : ℝ)⁻¹) := fun k ↦ by
    have hRk : 0 < R k := hR_pos k
    have hdist_scale : ∀ x y : Fin n,
        Dist.dist ((R k)⁻¹ • pts x) ((R k)⁻¹ • pts y) = (R k)⁻¹ * Dist.dist x y := fun x y ↦ by
      change Dist.dist ((R k)⁻¹ • pts x) ((R k)⁻¹ • pts y) = (R k)⁻¹ * Dist.dist (pts x) (pts y)
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hRk)]
    have hprob_eq : ∀ x y : Fin n,
        measureCollisionProb baseSeed (scaleHash k) x y =
          measureCollisionProb baseSeed (andHash (andoniIndykHash d t U w) k_and)
            ((R k)⁻¹ • pts x) ((R k)⁻¹ • pts y) := fun _ _ ↦ rfl
    refine ⟨fun x y hnear ↦ ?_, fun x y hfar ↦ ?_⟩
    · rw [hprob_eq]
      have hnear' : Dist.dist ((R k)⁻¹ • pts x) ((R k)⁻¹ • pts y) ≤ 1 := by
        rw [hdist_scale, inv_mul_le_iff₀ hRk, mul_one]; exact hnear
      have h1 := hAI_dn.1.le_of_near ((R k)⁻¹ • pts x) ((R k)⁻¹ • pts y) hnear'
      have hpow : (n : ℝ) ^ (-(1 / γ ^ 2 + ε)) ≤ (n : ℝ) ^ (-(1 / (γ / τ₀) ^ 2 + ε / 2)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      exact (mul_le_mul_of_nonneg_left hpow hp₁_pos.le).trans h1
    · rw [hprob_eq]
      have hfar' : (γ / τ₀) * 1 ≤ Dist.dist ((R k)⁻¹ • pts x) ((R k)⁻¹ • pts y) := by
        rw [mul_one, hdist_scale, le_inv_mul_iff₀ hRk, mul_comm]; exact hfar
      exact hAI_dn.1.le_of_far ((R k)⁻¹ • pts x) ((R k)⁻¹ • pts y) hfar'
  -- Scale count bound `K ≤ C_K * (log δ + 1)`.
  have hK_le : (K : ℝ) ≤ C_K * (Real.log δ + 1) := by
    have hbase := scaleCount_le_of_ratio hτ₀_gt1 hτ₀_le2 (one_le_metricSpread (Fin n))
    have hlogδ : 0 ≤ Real.log δ := Real.log_nonneg (one_le_metricSpread (Fin n))
    dsimp only [C_K]
    nlinarith [div_nonneg zero_le_two (by linarith : 0 ≤ τ₀ - 1)]
  -- Run count bound `L ≤ ((3 * log n + log K) / p₁) * n ^ (1 / γ ^ 2 + ε) + 1`.
  have hL_le : (L : ℝ) ≤
      ((3 * Real.log n + Real.log K) / p₁) * (n : ℝ) ^ (1 / γ ^ 2 + ε) + 1 := by
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hnum : 0 ≤ 3 * Real.log n + Real.log K :=
      add_nonneg (by positivity) (Real.log_nonneg hK1)
    have hceil := (Nat.ceil_lt_add_one (div_nonneg hnum hp_eff_pos.le)).le
    have hrewrite : (3 * Real.log n + Real.log K) / (p₁ * (n : ℝ) ^ (-(1 / γ ^ 2 + ε))) =
        ((3 * Real.log n + Real.log K) / p₁) * (n : ℝ) ^ (1 / γ ^ 2 + ε) := by
      rw [Real.rpow_neg (Nat.cast_nonneg n), div_mul_eq_div_div, div_inv_eq_mul]
    linarith
  -- Hash evaluation cost bound.
  have hhash_cost : (((K * L * n * (k_and * andoniIndykEvalOps d t U) : ℕ) : ℝ)) ≤
      (K : ℝ) * (L : ℝ) * (n : ℝ) * C_hash * ((d : ℝ) + 1) * (Real.log n + 1) := by
    have h1 := hAI_dn.2
    push_cast at h1 ⊢
    calc (K : ℝ) * (L : ℝ) * (n : ℝ) * ((k_and : ℝ) * (andoniIndykEvalOps d t U : ℝ))
        ≤ (K : ℝ) * (L : ℝ) * (n : ℝ) * (C_hash * ((d : ℝ) + 1) * (Real.log n + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (K : ℝ) * (L : ℝ) * (n : ℝ) * C_hash * ((d : ℝ) + 1) * (Real.log n + 1) := by ring
  have hcore := multiScale_core hτ₀_gt1 hτ₀_ltγ.le hp_eff_pos hn
    (List.finRange n) (fun x ↦ List.mem_finRange x) (List.length_finRange) K rfl
    (fun _ ↦ baseSeed) scaleHash hmeas_scale hLSH_scale
  exact ⟨hK_le, hL_le, hcore.1, hcore.2.1, hhash_cost, hcore.2.2⟩

/-- Spanning tree produced by running Kruskal's algorithm (`kruskalGraph`) on `multiScaleGraph`. -/
noncomputable def multiScaleKruskalTree {n : ℕ}
    {K L : ℕ} {ι : Fin K → Type*} {Y : Fin K → Type*}
    (hash : ∀ k, ι k → Fin n → Y k) [∀ k, DecidableEq (Y k)] [MetricSpace (Fin n)]
    (γ' : ℝ) (R : Fin K → ℝ)
    (seeds : ∀ k : Fin K, Fin L → ι k) : SimpleGraph (Fin n) := by
  classical
  exact toSimpleGraph (kruskalGraph (multiScaleGraph hash γ' R seeds (List.finRange n)) sym2Dist)

/-- `multiScaleKruskalTree` depends only on the pairwise hash-collision equivalence relations across
all scales `k : Fin K` and runs `l : Fin L`. -/
theorem multiScaleKruskalTree_congr {n : ℕ}
    {K L : ℕ} {ι : Fin K → Type*} {Y : Fin K → Type*}
    (hash : ∀ k, ι k → Fin n → Y k) [∀ k, DecidableEq (Y k)] [MetricSpace (Fin n)]
    (γ' : ℝ) (R : Fin K → ℝ)
    {s₁ s₂ : ∀ k : Fin K, Fin L → ι k}
    (heq : ∀ (k : Fin K) (l : Fin L) (x y : Fin n),
      hash k (s₁ k l) x = hash k (s₁ k l) y ↔ hash k (s₂ k l) x = hash k (s₂ k l) y) :
    multiScaleKruskalTree hash γ' R s₁ = multiScaleKruskalTree hash γ' R s₂ := by
  have hG : multiScaleGraph hash γ' R s₁ (List.finRange n) =
      multiScaleGraph hash γ' R s₂ (List.finRange n) := by
    unfold multiScaleGraph multiScaleEdges
    congr 1
    refine List.flatMap_congr fun k _ ↦ ?_
    exact multiLocalBfsEdges_congr (hash k) (γ' * R k) fun l x _ y _ ↦ heq k l x y
  unfold multiScaleKruskalTree
  rw [hG]

/-- **Theorem 1 (`thm:gammakt`, parametric version, `main.tex` lines 533–535)**: given any
`n`-point metric space on `Fin n` (`n ≥ 2`), `γ > 1`, and an exact `(1 / γ'^2, γ', R)`-LSH family
for every radius `R > 0`, running multi-scale Local-BFS followed by Kruskal's algorithm computes a
`γ`-Kruskal tree with probability at least `1 - 1 / n`, using at most `K * L * n` edges
(`Õ(n^{1+1/γ²} log δ)` space), expected BFS work at most `(7 / 2) * K * L * n`, and Kruskal
Union-Find step count at most `|E| * (5 * α(|E|, n) + 2)` where `|E| ≤ K * L * n`. -/
theorem thm_gammakt_parametric {n : ℕ} (hn : 2 ≤ n) [MetricSpace (Fin n)]
    {γ : ℝ} (hγ : 1 < γ)
    {ι : ℝ → Type*} {Y : ℝ → Type*} [∀ R, MeasurableSpace (ι R)] [∀ R, DecidableEq (Y R)]
    (seed : ∀ R, Measure (ι R)) [∀ R, IsProbabilityMeasure (seed R)]
    (hash : ∀ R, ι R → Fin n → Y R)
    (hmeas : ∀ R > 0, ∀ u v : Fin n, MeasurableSet {i | hash R i u = hash R i v})
    (hLSH : ∀ R > 0,
      IsRhoLSH (seed R) (hash R) n (1 / (γ / scaleRatio γ n) ^ 2)
        (γ / scaleRatio γ n) R) :
    let τ := scaleRatio γ n
    let γ' := γ / τ
    let K : ℕ := ⌈Real.log (metricSpread (Fin n)) / Real.log τ⌉₊ + 1
    let R : Fin K → ℝ := fun k ↦ minPairDist (Fin n) * τ ^ k.1
    let p₁ : ℝ := ((n : ℝ) ^ (1 / γ' ^ 2))⁻¹
    let L : ℕ := ⌈(3 * Real.log n + Real.log K) / p₁⌉₊
    let μ : Measure (∀ k : Fin K, Fin L → ι (R k)) :=
      Measure.pi fun k ↦ Measure.pi fun _ : Fin L ↦ seed (R k)
    ((K : ℝ) ≤ 2 * (2 / (γ - 1) + 1) * (Real.log n + 1) * Real.log (metricSpread (Fin n)) + 2) ∧
    ((L : ℝ) ≤ (3 * Real.log n + Real.log K) * Real.exp (3 / γ ^ 2) * (n : ℝ) ^ (1 / γ ^ 2) + 1) ∧
    (∀ seeds : ∀ k : Fin K, Fin L → ι (R k),
      (multiScaleEdges (fun k ↦ hash (R k)) γ' R seeds (List.finRange n)).length ≤
      K * L * n) ∧
    (∫⁻ seeds, (multiScaleWork (fun k ↦ hash (R k)) γ' R seeds (List.finRange n) : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal (7 / 2 * (K : ℝ) * (L : ℝ) * (n : ℝ))) ∧
    μ.real {seeds | ¬ IsGammaKruskalTree (⊤ : SimpleGraph (Fin n)) sym2Dist γ
        (multiScaleKruskalTree (fun k ↦ hash (R k)) γ' R seeds)} ≤
      (n : ℝ)⁻¹ := by
  have hprop := prop_algo_property_star_parametric (X := Fin n) hγ hn
    (List.finRange n) (fun x ↦ List.mem_finRange x) List.length_finRange
    seed hash (fun R hR u _ v _ ↦ hmeas R hR u v) hLSH
  refine ⟨hprop.1, hprop.2.1, hprop.2.2.1, hprop.2.2.2.1, ?_⟩
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hprop.2.2.2.2
  intro seeds hnotKT hstar
  apply hnotKT
  classical
  have hkt := (lemma_aux_kt (by omega) hγ.le
    (multiScaleGraph (fun k ↦ hash _) _ _ seeds (List.finRange n)) hstar).1
  simpa only [multiScaleKruskalTree] using hkt

/-- **Theorem 1 (`thm:gammakt`, unconditional Euclidean version, `main.tex` lines 533–535)**:
for every `γ > 1` and `ε > 0`, there exist Andoni–Indyk ball-carving parameters and constants
independent of `d`, `n`, and the point set such that for every `d : ℕ`, `n ≥ 2`, and injective
Euclidean configuration `pts : Fin n → EuclideanSpace ℝ (Fin d)` with spread `δ`, running
multi-scale Local-BFS followed by Kruskal's algorithm (`multiScaleKruskalTree`) yields:
1. Scale count `K ≤ C_K * (log δ + 1)` and repetition count
   `L ≤ ((3 * log n + log K) / p₁) * n ^ (1 / γ ^ 2 + ε) + 1`;
2. Deterministically at most `K * L * n` candidate edges (`Õ(n^{1+1/γ²+ε} log δ)` space);
3. Expected BFS work at most `(7 / 2) * K * L * n`, total hash evaluation ops at most
   `K * L * n * C_hash * (d + 1) * (log n + 1)`, and Kruskal Tarjan Union-Find steps at most
   `m * (5 * α(m, n) + 2)` where `m = |E(G)| ≤ K * L * n`;
4. Probability at least `1 - 1 / n` of outputting a `γ`-Kruskal tree of `(⊤, sym2Dist)` (proved
   unconditionally under standard Lean axioms). -/
theorem thm_gammakt {γ ε : ℝ} (hγ : 1 < γ) (hε : 0 < ε) :
    ∃ (t U : ℕ) (τ₀ w p₁ p₂ C_hash C_K : ℝ),
      2 ≤ t ∧ 1 ≤ U ∧ 1 < τ₀ ∧ τ₀ < γ ∧ 0 < w ∧ 0 < p₁ ∧ 0 < p₂ ∧ p₂ < p₁ ∧
      0 < C_hash ∧ 0 < C_K ∧
      ∀ (d n : ℕ) (_hn : 2 ≤ n) (pts : Fin n → EuclideanSpace ℝ (Fin d))
        (hpts : Function.Injective pts),
        let _ : MetricSpace (Fin n) := MetricSpace.induced pts hpts inferInstance
        let δ := metricSpread (Fin n)
        let K : ℕ := ⌈Real.log δ / Real.log τ₀⌉₊ + 1
        let k_and := numHashes n p₂
        let R : Fin K → ℝ := fun k ↦ minPairDist (Fin n) * τ₀ ^ k.1
        let L : ℕ := ⌈(3 * Real.log n + Real.log K) /
          (p₁ * (n : ℝ) ^ (-(1 / γ ^ 2 + ε)))⌉₊
        let baseSeed := Measure.pi fun _ : Fin k_and ↦ andoniIndykMeasure d t U w
        let scaleHash : Fin K → (Fin k_and →
            (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ))) →
            Fin n → (Fin k_and → Option (Fin U × (Fin t → ℤ))) :=
          fun k i x ↦ andHash (andoniIndykHash d t U w) k_and i ((R k)⁻¹ • pts x)
        let μ : Measure (Fin K → Fin L → (Fin k_and →
            (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ)))) :=
          Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin L ↦ baseSeed
        ((K : ℝ) ≤ C_K * (Real.log δ + 1)) ∧
        ((L : ℝ) ≤ ((3 * Real.log n + Real.log K) / p₁) * (n : ℝ) ^ (1 / γ ^ 2 + ε) + 1) ∧
        (∀ seeds : Fin K → Fin L → (Fin k_and →
            (Fin t → EuclideanSpace ℝ (Fin d)) × (Fin U → (Fin t → ℝ))),
          let G := multiScaleGraph scaleHash (γ / τ₀) R seeds (List.finRange n)
          (multiScaleEdges scaleHash (γ / τ₀) R seeds (List.finRange n)).length ≤ K * L * n ∧
          ∀ [DecidableRel G.Adj],
            G.edgeFinset.card ≤ K * L * n ∧
            total id (UnionFind.run (UnionFind.init n)
              (kruskalClient (sortEdges (graphEdges G sym2Dist)))).traces ≤
                G.edgeFinset.card * (5 * Nat.inverseAckermannTwo G.edgeFinset.card n + 2)) ∧
        (∫⁻ seeds, (multiScaleWork scaleHash (γ / τ₀) R seeds (List.finRange n) : ℝ≥0∞) ∂μ ≤
          ENNReal.ofReal (7 / 2 * (K : ℝ) * (L : ℝ) * (n : ℝ))) ∧
        (((K * L * n * (k_and * andoniIndykEvalOps d t U) : ℕ) : ℝ) ≤
          (K : ℝ) * (L : ℝ) * (n : ℝ) * C_hash * ((d : ℝ) + 1) * (Real.log n + 1)) ∧
        μ.real {seeds | ¬ IsGammaKruskalTree (⊤ : SimpleGraph (Fin n)) sym2Dist γ
            (multiScaleKruskalTree scaleHash (γ / τ₀) R seeds)} ≤
          (n : ℝ)⁻¹ := by
  obtain ⟨t, U, τ₀, w, p₁, p₂, C_hash, C_K, ht2, hU1, hτ₀1, hτ₀γ, hw, hp₁, hp₂, hp₂₁,
    hChash, hCK, hprop⟩ := prop_algo_property_star_euclidean hγ hε
  refine ⟨t, U, τ₀, w, p₁, p₂, C_hash, C_K, ht2, hU1, hτ₀1, hτ₀γ, hw, hp₁, hp₂, hp₂₁,
    hChash, hCK, ?_⟩
  intro d n hn pts hpts _ δ K k_and R L baseSeed scaleHash μ
  have : IsProbabilityMeasure (andoniIndykMeasure d t U w) :=
    isProbabilityMeasure_andoniIndykMeasure d t U hw
  have hp := hprop d n hn pts hpts
  obtain ⟨hK, hL, hlen, hwork, hhash, hfail⟩ := hp
  refine ⟨hK, hL, fun seeds ↦ ?_, hwork, hhash, ?_⟩
  · refine ⟨hlen seeds, ?_⟩
    intro hdec
    let es_raw := multiScaleEdges scaleHash (γ / τ₀) R seeds (List.finRange n)
    let G := multiScaleGraph scaleHash (γ / τ₀) R seeds (List.finRange n)
    have hcard_le : G.edgeFinset.card ≤ es_raw.length := by
      have hsub : G.edgeFinset ⊆ (es_raw.map fun p ↦ s(p.1, p.2)).toFinset := by
        intro e he
        rw [mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := he
          dsimp only [G] at hab
          unfold multiScaleGraph at hab
          rw [graphOfEdges_adj] at hab
          obtain ⟨⟨p, hp_mem, hsym'⟩, _⟩ := hab
          rw [List.mem_toFinset, List.mem_map]
          exact ⟨p, hp_mem, hsym'.symm⟩
      calc G.edgeFinset.card
          ≤ (es_raw.map fun p ↦ s(p.1, p.2)).toFinset.card := Finset.card_le_card hsub
        _ ≤ (es_raw.map fun p ↦ s(p.1, p.2)).length := List.toFinset_card_le _
        _ = es_raw.length := List.length_map _
    have hrun := UnionFind.tarjan_run_two_param (kruskalClient (sortEdges (graphEdges G sym2Dist)))
    rw [runClient_kruskalClient] at hrun
    dsimp only at hrun
    have hlen_sort : (sortEdges (graphEdges G sym2Dist)).length = G.edgeFinset.card := by
      rw [(sortEdges_perm _).length_eq, length_graphEdges]
    refine ⟨hcard_le.trans (hlen seeds), ?_⟩
    simpa only [List.length_map, hlen_sort] using hrun.2.2
  · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hfail
    intro seeds hnotKT hstar
    apply hnotKT
    classical
    have hkt := (lemma_aux_kt (by omega) hγ.le
      (multiScaleGraph _ (γ / τ₀) _ seeds (List.finRange n)) hstar).1
    simpa only [multiScaleKruskalTree] using hkt

end PropAndThm

end Papers.arxiv_2503_13409
