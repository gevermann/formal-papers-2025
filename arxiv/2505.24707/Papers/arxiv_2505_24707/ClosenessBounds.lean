module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Vaidya, Cheng Chang, "Vulnerability
   Measures and Zagreb Indices of Graphs", arXiv:2505.24707 (v1),
   https://arxiv.org/abs/2505.24707v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Closeness
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal and Degree-Diameter Bounds for Closeness and Generalized Closeness

Formalization (proved under standard Lean axioms) of the general closeness and generalized
closeness bounds and diameter-at-most-two formulas from `arXiv:2505.24707v1`
(`VulnerabilityMeasures.tex`, Section 2 lines 156–164 and Section 3 lines 205–310):

1. **Gutman distance-invariant interval discrepancy and sharp repair**:
   - Concrete counterexample (`gutman_interval_diam_counterexample`) on `starGraph (0 : Fin 4)`
     with `f(x) = (x - 2) ^ 2` showing that antitonicity of `f` on `[1, diam(G)]` alone does not
     imply `(pathGraph n).distInvariant f ≤ G.distInvariant f` when `diam(G) < n - 1`.
   - Sharp repaired lower bound (`gutman_tree_distInvariant_ge_pathGraph` and its ordered-pair
     counterpart `gutman_connected_acyclic_sum_lt_ge_pathGraph`) under antitonicity on
     `[1, n - 1]`.
2. **Path and complete-graph bounds for generalized closeness and closeness**:
   - Spanning-tree and complete-supergraph derivation (`genCloseness_bounds` and
     `closeness_bounds`) together with equality attainment on graphs isomorphic to
     `pathGraph (Fintype.card V)` and on `⊤`.
3. **Vertex-neighborhood split, degree-diameter bounds, and diameter-at-most-two formulas**:
   - Vertex-level neighborhood decomposition (`vertexGenCloseness_eq_degree_add_sum_sdiff`) and
     upper/lower vertex bounds (`vertexGenCloseness_le_degree_bound`,
     `vertexGenCloseness_ge_diam_bound`).
   - Graph-wide degree-diameter bounds (`genCloseness_diam_bounds`, `closeness_diam_bounds`) via
     the handshaking identity `∑ i, G.degree i = 2 * #G.edgeFinset`, exact equality attainment
     when `G.diam ≤ 2` (`genCloseness_eq_of_diam_le_two`, `closeness_eq_of_diam_le_two`), and
     concrete witnesses on `cycleGraph 4` (`diam = 2`) and `pathGraph 4` (`diam = 3`).

## Main declarations

- **Gutman discrepancy and repaired tree bound**:
  `Papers.arxiv_2505_24707.sum_lt_starGraph_four_sq_sub_two`,
  `Papers.arxiv_2505_24707.distInvariant_starGraph_four_sq_sub_two`,
  `Papers.arxiv_2505_24707.sum_lt_pathGraph_four_sq_sub_two`,
  `Papers.arxiv_2505_24707.distInvariant_pathGraph_four_sq_sub_two`,
  `Papers.arxiv_2505_24707.gutman_interval_diam_counterexample`,
  `Papers.arxiv_2505_24707.gutman_tree_distInvariant_ge_pathGraph`,
  `Papers.arxiv_2505_24707.gutman_connected_acyclic_sum_lt_ge_pathGraph`.
- **Order-extremal closeness bounds**:
  `Papers.arxiv_2505_24707.genCloseness_eq_two_mul_sum_lt`,
  `Papers.arxiv_2505_24707.genCloseness_bounds`,
  `Papers.arxiv_2505_24707.closeness_bounds`,
  `Papers.arxiv_2505_24707.genCloseness_eq_lower_of_iso_pathGraph`,
  `Papers.arxiv_2505_24707.closeness_eq_lower_of_iso_pathGraph`,
  `Papers.arxiv_2505_24707.genCloseness_eq_upper_of_eq_top`,
  `Papers.arxiv_2505_24707.closeness_eq_upper_of_eq_top`.
- **Degree-diameter bounds and diameter-at-most-two formulas**:
  `Papers.arxiv_2505_24707.vertexGenCloseness_eq_degree_add_sum_sdiff`,
  `Papers.arxiv_2505_24707.vertexGenCloseness_le_degree_bound`,
  `Papers.arxiv_2505_24707.vertexGenCloseness_ge_diam_bound`,
  `Papers.arxiv_2505_24707.genCloseness_diam_bounds`,
  `Papers.arxiv_2505_24707.closeness_diam_bounds`,
  `Papers.arxiv_2505_24707.genCloseness_eq_of_diam_le_two`,
  `Papers.arxiv_2505_24707.closeness_eq_of_diam_le_two`,
  `Papers.arxiv_2505_24707.closeness_diam_bounds_cycleGraph_four_eq`,
  `Papers.arxiv_2505_24707.closeness_diam_bounds_pathGraph_four_strict`.

## Source correspondence

- `VulnerabilityMeasures.tex`, lines 159–163 (Section 2, Theorem 2.5):
  `gutman_interval_diam_counterexample`, `gutman_tree_distInvariant_ge_pathGraph`,
  `gutman_connected_acyclic_sum_lt_ge_pathGraph`.
- `VulnerabilityMeasures.tex`, lines 209–238 (Section 3, Theorem 3.1):
  `genCloseness_eq_two_mul_sum_lt`, `genCloseness_bounds`, `closeness_bounds`,
  `genCloseness_eq_lower_of_iso_pathGraph`, `closeness_eq_lower_of_iso_pathGraph`,
  `genCloseness_eq_upper_of_eq_top`, `closeness_eq_upper_of_eq_top`.
- `VulnerabilityMeasures.tex`, lines 243–309 (Section 3, Theorem 3.2):
  `vertexGenCloseness_eq_degree_add_sum_sdiff`, `vertexGenCloseness_le_degree_bound`,
  `vertexGenCloseness_ge_diam_bound`, `genCloseness_diam_bounds`, `closeness_diam_bounds`,
  `genCloseness_eq_of_diam_le_two`, `closeness_eq_of_diam_le_two`.

## Formalization Notes

See `README.md#formalization-notes` §1: in Section 2, Theorem 2.5
(`VulnerabilityMeasures.tex`, lines 159–163), the stated monotonicity interval `[1, d]` must be
`[1, n - 1]` so that `f` is antitone across the full distance range of `pathGraph n`. The
`n = 4` star counterexample on `[1, d] = [1, 2]` is formalized in
`gutman_interval_diam_counterexample` and the repaired `[1, n - 1]` statement in
`gutman_tree_distInvariant_ge_pathGraph`.
-/

public section

namespace Papers.arxiv_2505_24707

open SimpleGraph
open scoped Finset

/-! ### 1. Gutman's Distance-Invariant Interval Discrepancy and Repaired Bound -/

private lemma sum_lt_fin_four (g : Fin 4 → Fin 4 → ℝ) :
    (∑ u : Fin 4, ∑ v ∈ Finset.univ.filter (u < ·), g u v) =
      g 0 1 + g 0 2 + g 0 3 + g 1 2 + g 1 3 + g 2 3 := by
  rw [Fin.sum_univ_four]
  have h0 : Finset.univ.filter ((0 : Fin 4) < ·) = {1, 2, 3} := by decide
  have h1 : Finset.univ.filter ((1 : Fin 4) < ·) = {2, 3} := by decide
  have h2 : Finset.univ.filter ((2 : Fin 4) < ·) = {3} := by decide
  have h3 : Finset.univ.filter ((3 : Fin 4) < ·) = ∅ := by decide
  rw [h0, h1, h2, h3]
  simp [add_assoc]

/-- Explicit evaluation of $\sum_{u < v} (d(u, v) - 2)^2 = 3$ on the `4`-vertex star
`starGraph (0 : Fin 4)`. -/
theorem sum_lt_starGraph_four_sq_sub_two :
    (∑ u : Fin 4, ∑ v ∈ Finset.univ.filter (u < ·),
      (((starGraph (0 : Fin 4)).dist u v : ℝ) - 2) ^ 2) = 3 := by
  rw [sum_lt_fin_four]
  simp only [dist_starGraph]
  norm_num

/-- Explicit evaluation of `distInvariant` for $f(x) = (x - 2)^2$ on `starGraph (0 : Fin 4)`. -/
theorem distInvariant_starGraph_four_sq_sub_two :
    (starGraph (0 : Fin 4)).distInvariant (fun x : ℝ ↦ (x - 2) ^ 2) = 3 := by
  rw [(connected_starGraph (0 : Fin 4)).distInvariant_eq_sum_lt,
    sum_lt_starGraph_four_sq_sub_two]

/-- Explicit evaluation of $\sum_{u < v} (d(u, v) - 2)^2 = 4$ on `pathGraph 4`. -/
theorem sum_lt_pathGraph_four_sq_sub_two :
    (∑ u : Fin 4, ∑ v ∈ Finset.univ.filter (u < ·),
      (((pathGraph 4).dist u v : ℝ) - 2) ^ 2) = 4 := by
  rw [sum_lt_fin_four]
  simp only [dist_pathGraph_eq_add_sub]
  norm_num

/-- Explicit evaluation of `distInvariant` for $f(x) = (x - 2)^2$ on `pathGraph 4`. -/
theorem distInvariant_pathGraph_four_sq_sub_two :
    (pathGraph 4).distInvariant (fun x : ℝ ↦ (x - 2) ^ 2) = 4 := by
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  rw [hconn.distInvariant_eq_sum_lt, sum_lt_pathGraph_four_sq_sub_two]

/-- Counterexample showing that antitonicity of $f$ only on $[1, \mathrm{diam}(G)]$ does not
suffice for $(P_n).\mathrm{distInvariant}(f) \le G.\mathrm{distInvariant}(f)$ on connected
acyclic `n`-vertex graphs: `starGraph (0 : Fin 4)` is connected and acyclic with diameter `2`,
$f(x) = (x - 2)^2$ is antitone on $[1, 2]$, yet $\phi_f(S_4) = 3 < 4 = \phi_f(P_4)$. -/
theorem gutman_interval_diam_counterexample :
    (starGraph (0 : Fin 4)).Connected ∧
      (starGraph (0 : Fin 4)).IsAcyclic ∧
      (starGraph (0 : Fin 4)).diam = 2 ∧
      AntitoneOn (fun x : ℝ ↦ (x - 2) ^ 2)
        (Set.Icc (1 : ℝ) ((starGraph (0 : Fin 4)).diam : ℝ)) ∧
      (starGraph (0 : Fin 4)).distInvariant (fun x : ℝ ↦ (x - 2) ^ 2) <
        (pathGraph 4).distInvariant (fun x : ℝ ↦ (x - 2) ^ 2) := by
  have hdiam : (starGraph (0 : Fin 4)).diam = 2 :=
    diam_starGraph_fin (r := 3) (by omega)
  refine ⟨connected_starGraph 0, isAcyclic_starGraph 0, hdiam, ?_, ?_⟩
  · rw [hdiam]
    intro x hx y hy hxy
    rcases hx with ⟨_, hx2⟩
    rcases hy with ⟨_, hy2⟩
    push_cast at hx2 hy2
    nlinarith
  · rw [distInvariant_starGraph_four_sq_sub_two, distInvariant_pathGraph_four_sq_sub_two]
    norm_num

/-- Repaired Gutman tree distance-invariant bound: for every finite connected acyclic graph `G`
and every function `f : ℝ → ℝ` that is antitone on `[1, Fintype.card V - 1]`,
`(pathGraph (Fintype.card V)).distInvariant f ≤ G.distInvariant f`. -/
theorem gutman_tree_distInvariant_ge_pathGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hacyc : G.IsAcyclic) {f : ℝ → ℝ}
    (hf : AntitoneOn f (Set.Icc (1 : ℝ) ((Fintype.card V : ℝ) - 1))) :
    (pathGraph (Fintype.card V)).distInvariant f ≤ G.distInvariant f :=
  (IsTree.mk hconn hacyc).distInvariant_ge_pathGraph hf

/-- Ordered-pair formulation of Gutman's tree distance-invariant bound on a linearly ordered
finite vertex type: if `G` is connected and acyclic and `f` is antitone on
`[1, Fintype.card V - 1]`, then `(pathGraph (Fintype.card V)).distInvariant f` is at most
$\sum_{u < v} f(d_G(u, v))$. -/
theorem gutman_connected_acyclic_sum_lt_ge_pathGraph {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (hconn : G.Connected) (hacyc : G.IsAcyclic) {f : ℝ → ℝ}
    (hf : AntitoneOn f (Set.Icc (1 : ℝ) ((Fintype.card V : ℝ) - 1))) :
    (pathGraph (Fintype.card V)).distInvariant f ≤
      ∑ u : V, ∑ v ∈ Finset.univ.filter (u < ·), f (G.dist u v) := by
  rw [← hconn.distInvariant_eq_sum_lt]
  exact gutman_tree_distInvariant_ge_pathGraph hconn hacyc hf

/-! ### 2. Order-Extremal Bounds for Generalized Closeness and Closeness -/

/-- On a connected finite graph over a linearly ordered vertex type, `G.genCloseness α` for
`0 < α` equals twice the strictly ordered pair sum $\sum_{i < j} \alpha^{d_G(i, j)}$. -/
theorem genCloseness_eq_two_mul_sum_lt {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) {α : ℝ} (hα : 0 < α) :
    G.genCloseness α = 2 * ∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), α ^ G.dist i j := by
  rw [G.genCloseness_eq_two_mul_distInvariant_rpow hα, hG.distInvariant_eq_sum_lt]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact Real.rpow_natCast α (G.dist i j)

/-- Sharp lower and upper bounds on `G.genCloseness α` for any connected finite graph `G` and
`0 < α < 1`, established via spanning-tree extraction, spanning-subgraph monotonicity, Gutman's
tree distance-invariant theorem on $x \mapsto \alpha^x$, and closed-form evaluations on
`pathGraph (Fintype.card V)` and `⊤`. -/
theorem genCloseness_bounds {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    2 * ((Fintype.card V : ℝ) * α * (1 - α) - α * (1 - α ^ Fintype.card V)) / (1 - α) ^ 2 ≤
        G.genCloseness α ∧
      G.genCloseness α ≤ α * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    have hmono : T.genCloseness α ≤ G.genCloseness α :=
      genCloseness_mono hTG hα0.le hα1.le
    have hanti : AntitoneOn (fun x : ℝ ↦ α ^ x)
        (Set.Icc (1 : ℝ) ((Fintype.card V : ℝ) - 1)) := by
      intro x _ y _ hxy
      exact Real.rpow_le_rpow_of_exponent_ge hα0 hα1.le hxy
    have htree : (pathGraph (Fintype.card V)).genCloseness α ≤ T.genCloseness α := by
      rw [genCloseness_eq_two_mul_distInvariant_rpow _ hα0,
        genCloseness_eq_two_mul_distInvariant_rpow _ hα0]
      exact mul_le_mul_of_nonneg_left
        (gutman_tree_distInvariant_ge_pathGraph hT.connected hT.isAcyclic hanti) (by norm_num)
    rw [← genCloseness_pathGraph hα1.ne]
    exact htree.trans hmono
  · rw [← genCloseness_top α]
    exact genCloseness_mono le_top hα0.le hα1.le

/-- Sharp lower and upper bounds on `G.closeness` for any connected finite graph `G`, obtained
by specializing `genCloseness_bounds` to `α = 1 / 2`. -/
theorem closeness_bounds {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    2 * (Fintype.card V : ℝ) - 4 + (1 / 2 : ℝ) ^ ((Fintype.card V : ℤ) - 2) ≤ G.closeness ∧
      G.closeness ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
  have ⟨hlow, hupp⟩ := genCloseness_bounds hG (α := 1 / 2) (by norm_num) (by norm_num)
  rw [closeness_def]
  refine ⟨?_, by linarith⟩
  have hzpow : (1 / 2 : ℝ) ^ ((Fintype.card V : ℤ) - 2) =
      4 * (1 / 2 : ℝ) ^ Fintype.card V := by
    rw [zpow_sub₀ (by norm_num : (1 / 2 : ℝ) ≠ 0), zpow_natCast]
    norm_num
    ring
  norm_num at hlow
  linarith

/-- A finite graph isomorphic to `pathGraph (Fintype.card V)` attains the lower generalized
closeness formula for every `α ≠ 1`. -/
theorem genCloseness_eq_lower_of_iso_pathGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hiso : Nonempty (G ≃g pathGraph (Fintype.card V))) {α : ℝ} (hα1 : α ≠ 1) :
    G.genCloseness α =
      2 * ((Fintype.card V : ℝ) * α * (1 - α) - α * (1 - α ^ Fintype.card V)) / (1 - α) ^ 2 := by
  obtain ⟨e⟩ := hiso
  rw [e.genCloseness_eq, genCloseness_pathGraph hα1]

/-- A finite graph isomorphic to `pathGraph (Fintype.card V)` attains the lower closeness bound
$2n - 4 + (1 / 2)^{n - 2}$. -/
theorem closeness_eq_lower_of_iso_pathGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hiso : Nonempty (G ≃g pathGraph (Fintype.card V))) :
    G.closeness =
      2 * (Fintype.card V : ℝ) - 4 + (1 / 2 : ℝ) ^ ((Fintype.card V : ℤ) - 2) := by
  obtain ⟨e⟩ := hiso
  rw [e.closeness_eq, closeness_pathGraph]

/-- The complete graph `G = ⊤` attains the upper generalized closeness bound
$\alpha n (n - 1)$. -/
theorem genCloseness_eq_upper_of_eq_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G = ⊤) (α : ℝ) :
    G.genCloseness α = α * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  subst hG
  exact genCloseness_top α

/-- The complete graph `G = ⊤` attains the upper closeness bound $n (n - 1) / 2$. -/
theorem closeness_eq_upper_of_eq_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G = ⊤) :
    G.closeness = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
  subst hG
  exact closeness_top

/-! ### 3. Degree-Diameter Bounds and Diameter-At-Most-Two Formulas -/

private lemma neighborFinset_subset_erase {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    G.neighborFinset i ⊆ Finset.univ.erase i := by
  intro j hj
  exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset i j).mp hj)).symm,
    Finset.mem_univ j⟩

private lemma card_sdiff_neighborFinset_cast {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    ((#(Finset.univ.erase i \ G.neighborFinset i) : ℕ) : ℝ) =
      (Fintype.card V : ℝ) - 1 - (G.degree i : ℝ) := by
  have hsub := neighborFinset_subset_erase G i
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have hdeg_le : G.degree i ≤ Fintype.card V - 1 := by
    have hcard := Finset.card_le_card hsub
    rwa [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ] at hcard
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, G.card_neighborFinset_eq_degree, Nat.cast_sub hdeg_le,
    Nat.cast_sub hpos, Nat.cast_one]

private lemma two_le_dist_and_le_diam_of_mem_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {i j : V}
    (hj : j ∈ Finset.univ.erase i \ G.neighborFinset i) :
    2 ≤ G.dist i j ∧ G.dist i j ≤ G.diam := by
  obtain ⟨herase, hnot_nbr⟩ := Finset.mem_sdiff.mp hj
  have hij : i ≠ j := (Finset.ne_of_mem_erase herase).symm
  have hnot_adj : ¬ G.Adj i j := by rwa [G.mem_neighborFinset i j] at hnot_nbr
  have hpos : 0 < G.dist i j := (hG i j).pos_dist_of_ne hij
  have hne1 : G.dist i j ≠ 1 := fun h1 ↦ hnot_adj (dist_eq_one_iff_adj.mp h1)
  have _ : Nonempty V := ⟨i⟩
  have hediam : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  exact ⟨by omega, dist_le_diam hediam⟩

/-- Neighborhood decomposition of vertex generalized closeness on a connected finite graph:
$C_\alpha(i) = \alpha \deg_G(i) + \sum_{j \notin N_G(i) \cup \{i\}} \alpha^{d_G(i, j)}$. -/
theorem vertexGenCloseness_eq_degree_add_sum_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (α : ℝ) (i : V) :
    G.vertexGenCloseness α i =
      α * (G.degree i : ℝ) +
        ∑ j ∈ (Finset.univ.erase i) \ G.neighborFinset i, α ^ G.dist i j := by
  rw [hG.vertexGenCloseness_eq_sum_erase,
    ← Finset.sum_sdiff (neighborFinset_subset_erase G i), add_comm]
  congr 1
  have hnbr : ∀ j ∈ G.neighborFinset i, α ^ G.dist i j = α := by
    intro j hj
    rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset i j).mp hj), pow_one]
  rw [Finset.sum_congr rfl hnbr, Finset.sum_const, G.card_neighborFinset_eq_degree,
    nsmul_eq_mul, mul_comm]

/-- Vertex-level upper bound on `G.vertexGenCloseness α i` for a connected finite graph `G` and
`0 < α < 1` in terms of `G.degree i`, bounding non-neighbor distances below by `2`. -/
theorem vertexGenCloseness_le_degree_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (i : V) :
    G.vertexGenCloseness α i ≤
      α * (G.degree i : ℝ) + α ^ 2 * ((Fintype.card V : ℝ) - 1 - (G.degree i : ℝ)) := by
  classical
  rw [vertexGenCloseness_eq_degree_add_sum_sdiff hG α i, ← card_sdiff_neighborFinset_cast G i,
    mul_comm (α ^ 2)]
  gcongr
  have hsum : (∑ j ∈ Finset.univ.erase i \ G.neighborFinset i, α ^ G.dist i j) ≤
      ∑ _j ∈ Finset.univ.erase i \ G.neighborFinset i, α ^ 2 := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    exact pow_le_pow_of_le_one hα0.le hα1.le
      (two_le_dist_and_le_diam_of_mem_sdiff hG hj).1
  simpa [Finset.sum_const, nsmul_eq_mul] using hsum

/-- Vertex-level lower bound on `G.vertexGenCloseness α i` for a connected finite graph `G` and
`0 < α < 1` in terms of `G.degree i` and `G.diam`, bounding non-neighbor distances above by
`G.diam`. -/
theorem vertexGenCloseness_ge_diam_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (i : V) :
    α * (G.degree i : ℝ) + α ^ G.diam * ((Fintype.card V : ℝ) - 1 - (G.degree i : ℝ)) ≤
      G.vertexGenCloseness α i := by
  classical
  rw [vertexGenCloseness_eq_degree_add_sum_sdiff hG α i, ← card_sdiff_neighborFinset_cast G i,
    mul_comm (α ^ G.diam)]
  gcongr
  have hsum : (∑ _j ∈ Finset.univ.erase i \ G.neighborFinset i, α ^ G.diam) ≤
      ∑ j ∈ Finset.univ.erase i \ G.neighborFinset i, α ^ G.dist i j := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    exact pow_le_pow_of_le_one hα0.le hα1.le
      (two_le_dist_and_le_diam_of_mem_sdiff hG hj).2
  simpa [Finset.sum_const, nsmul_eq_mul] using hsum

private lemma sum_degree_weighted {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α β : ℝ) :
    (∑ i : V, (α * (G.degree i : ℝ) + β * ((Fintype.card V : ℝ) - 1 - (G.degree i : ℝ)))) =
      β * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) +
        2 * (#G.edgeFinset : ℝ) * (α - β) := by
  have hterm : ∀ i : V,
      α * (G.degree i : ℝ) + β * ((Fintype.card V : ℝ) - 1 - (G.degree i : ℝ)) =
        β * ((Fintype.card V : ℝ) - 1) + (α - β) * (G.degree i : ℝ) := fun _ ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hdeg : (∑ i : V, (G.degree i : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hdeg]
  ring

/-- Degree-diameter lower and upper bounds on `G.genCloseness α` for any connected finite graph
`G` and `0 < α < 1` in terms of `Fintype.card V`, `#G.edgeFinset`, and `G.diam`. -/
theorem genCloseness_diam_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    α ^ G.diam * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) +
        2 * (#G.edgeFinset : ℝ) * α * (1 - α ^ ((G.diam : ℤ) - 1)) ≤ G.genCloseness α ∧
      G.genCloseness α ≤
        α ^ 2 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) +
          2 * (#G.edgeFinset : ℝ) * α * (1 - α) := by
  rw [genCloseness_def]
  refine ⟨?_, ?_⟩
  · have hlow : (∑ i : V, (α * (G.degree i : ℝ) +
        α ^ G.diam * ((Fintype.card V : ℝ) - 1 - (G.degree i : ℝ)))) ≤
        ∑ i : V, G.vertexGenCloseness α i :=
      Finset.sum_le_sum fun i _ ↦ vertexGenCloseness_ge_diam_bound hG hα0 hα1 i
    rw [sum_degree_weighted G α (α ^ G.diam)] at hlow
    have hzpow : α * (1 - α ^ ((G.diam : ℤ) - 1)) = α - α ^ G.diam := by
      rw [zpow_sub_one₀ hα0.ne', zpow_natCast]
      have hmul : α * (α ^ G.diam * α⁻¹) = α ^ G.diam := by
        rw [mul_comm (α ^ G.diam), ← mul_assoc, mul_inv_cancel₀ hα0.ne', one_mul]
      linarith
    have heq : α ^ G.diam * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) +
        2 * (#G.edgeFinset : ℝ) * α * (1 - α ^ ((G.diam : ℤ) - 1)) =
        α ^ G.diam * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) +
          2 * (#G.edgeFinset : ℝ) * (α - α ^ G.diam) := by
      rw [mul_assoc (2 * (#G.edgeFinset : ℝ)), hzpow]
    rwa [heq]
  · have hupp : (∑ i : V, G.vertexGenCloseness α i) ≤
        ∑ i : V, (α * (G.degree i : ℝ) +
          α ^ 2 * ((Fintype.card V : ℝ) - 1 - (G.degree i : ℝ))) :=
      Finset.sum_le_sum fun i _ ↦ vertexGenCloseness_le_degree_bound hG hα0 hα1 i
    rw [sum_degree_weighted G α (α ^ 2)] at hupp
    linarith

/-- Degree-diameter lower and upper bounds on `G.closeness` for any connected finite graph `G`,
obtained from `genCloseness_diam_bounds` at `α = 1 / 2`. -/
theorem closeness_diam_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / (2 : ℝ) ^ G.diam +
        (#G.edgeFinset : ℝ) * (1 - (1 / 2 : ℝ) ^ ((G.diam : ℤ) - 1)) ≤ G.closeness ∧
      G.closeness ≤
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + 2 * (#G.edgeFinset : ℝ)) / 4 := by
  have ⟨hlow, hupp⟩ := genCloseness_diam_bounds hG (α := 1 / 2) (by norm_num) (by norm_num)
  rw [closeness_def]
  have hpow : (1 / 2 : ℝ) ^ G.diam * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / (2 : ℝ) ^ G.diam := by
    rw [one_div, inv_pow]
    ring
  exact ⟨by linarith, by linarith⟩

/-- Exact generalized closeness formulas when `G` is connected and `G.diam ≤ 2`: both the
diameter-dependent lower formula and the quadratic upper formula coincide with
`G.genCloseness α`. -/
theorem genCloseness_eq_of_diam_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hd : G.diam ≤ 2) (α : ℝ) :
    G.genCloseness α =
        α ^ G.diam * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) +
          2 * (#G.edgeFinset : ℝ) * α * (1 - α ^ ((G.diam : ℤ) - 1)) ∧
      G.genCloseness α =
        α ^ 2 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) +
          2 * (#G.edgeFinset : ℝ) * α * (1 - α) := by
  classical
  have hvert_diam : ∀ i : V, G.vertexGenCloseness α i =
      α * (G.degree i : ℝ) + α ^ G.diam * ((Fintype.card V : ℝ) - 1 - (G.degree i : ℝ)) := by
    intro i
    rw [vertexGenCloseness_eq_degree_add_sum_sdiff hG α i, ← card_sdiff_neighborFinset_cast G i,
      mul_comm (α ^ G.diam)]
    congr 1
    have hcongr : ∀ j ∈ Finset.univ.erase i \ G.neighborFinset i,
        α ^ G.dist i j = α ^ G.diam := by
      intro j hj
      obtain ⟨h2, hle⟩ := two_le_dist_and_le_diam_of_mem_sdiff hG hj
      have heq : G.dist i j = G.diam := by omega
      rw [heq]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hvert_two : ∀ i : V, G.vertexGenCloseness α i =
      α * (G.degree i : ℝ) + α ^ 2 * ((Fintype.card V : ℝ) - 1 - (G.degree i : ℝ)) := by
    intro i
    rw [vertexGenCloseness_eq_degree_add_sum_sdiff hG α i, ← card_sdiff_neighborFinset_cast G i,
      mul_comm (α ^ 2)]
    congr 1
    have hcongr : ∀ j ∈ Finset.univ.erase i \ G.neighborFinset i,
        α ^ G.dist i j = α ^ 2 := by
      intro j hj
      obtain ⟨h2, hle⟩ := two_le_dist_and_le_diam_of_mem_sdiff hG hj
      have heq : G.dist i j = 2 := by omega
      rw [heq]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [genCloseness_def, Finset.sum_congr rfl fun i _ ↦ hvert_diam i,
      sum_degree_weighted G α (α ^ G.diam)]
    rcases eq_or_ne G.diam 0 with hd0 | hdpos
    · have hsub : Subsingleton V := by
        by_contra hnsub
        rw [not_subsingleton_iff_nontrivial] at hnsub
        exact (connected_iff_diam_ne_zero.mp hG) hd0
      have _ : Nonempty V := hG.nonempty
      have hcard1 : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr
        ⟨Classical.arbitrary V, fun y ↦ Subsingleton.elim y _⟩
      have hedges0 : #G.edgeFinset = 0 := by
        have hsum0 : (∑ i : V, G.degree i) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hsub_i := neighborFinset_subset_erase G i
          have hc := Finset.card_le_card hsub_i
          rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, hcard1] at hc
          omega
        have h2 := G.sum_degrees_eq_twice_card_edges
        omega
      rw [hcard1, hedges0]
      norm_num
    · have hd1 : 1 ≤ G.diam := Nat.pos_of_ne_zero hdpos
      have hz : ((G.diam : ℤ) - 1) = ((G.diam - 1 : ℕ) : ℤ) := by omega
      rw [hz, zpow_natCast]
      have hpow : α * α ^ (G.diam - 1) = α ^ G.diam := by
        rw [mul_comm, ← pow_succ, show G.diam - 1 + 1 = G.diam by omega]
      linear_combination 2 * (#G.edgeFinset : ℝ) * hpow
  · rw [genCloseness_def, Finset.sum_congr rfl fun i _ ↦ hvert_two i,
      sum_degree_weighted G α (α ^ 2)]
    ring

/-- Exact closeness formulas when `G` is connected and `G.diam ≤ 2`: both the diameter-dependent
lower bound and the upper bound $(n(n - 1) + 2m) / 4$ equal `G.closeness`. -/
theorem closeness_eq_of_diam_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hd : G.diam ≤ 2) :
    G.closeness =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / (2 : ℝ) ^ G.diam +
          (#G.edgeFinset : ℝ) * (1 - (1 / 2 : ℝ) ^ ((G.diam : ℤ) - 1)) ∧
      G.closeness =
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + 2 * (#G.edgeFinset : ℝ)) / 4 := by
  have ⟨h1, h2⟩ := genCloseness_eq_of_diam_le_two hG hd (1 / 2)
  rw [closeness_def]
  have hpow : (1 / 2 : ℝ) ^ G.diam * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / (2 : ℝ) ^ G.diam := by
    rw [one_div, inv_pow]
    ring
  exact ⟨by linarith, by linarith⟩

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

private lemma diam_cycleGraph_four_eq_two : (cycleGraph 4).diam = 2 := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  have hopp : ∀ u v : Fin 4, ¬ ((cycleGraph 4).Adj u v ∨ u = v) →
      (cycleGraph 4).Adj u (u + 1) ∧ (cycleGraph 4).Adj v (u + 1) := by decide
  have hediam_le : (cycleGraph 4).ediam ≤ (2 : ℕ) := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    by_cases h1 : (cycleGraph 4).Adj u v ∨ u = v
    · exact (edist_le_one_iff_adj_or_eq.mpr h1).trans (by norm_num)
    · have h2 : (cycleGraph 4).edist u v = 2 :=
        edist_eq_two_iff.mpr ⟨fun heq ↦ h1 (Or.inr heq), fun hadj ↦ h1 (Or.inl hadj),
          ⟨u + 1, by simpa [commonNeighbors] using hopp u v h1⟩⟩
      exact h2.le
  have hle2 : (cycleGraph 4).diam ≤ 2 := by
    rw [diam_def, ← ediam_def]
    exact ENat.toNat_le_of_le_natCast hediam_le
  have hge2 : 2 ≤ (cycleGraph 4).diam := by
    have h02 : (0 : Fin 4) ∈ Finset.univ.erase (2 : Fin 4) \
        (cycleGraph 4).neighborFinset (2 : Fin 4) := by decide
    have ⟨h2, hd⟩ := two_le_dist_and_le_diam_of_mem_sdiff hconn h02
    exact h2.trans hd
  omega

/-- Concrete attainment witness on `cycleGraph 4` (`n = 4, m = 4, diam = 2`): both bounds of
`closeness_diam_bounds` coincide with `(cycleGraph 4).closeness = 5`. -/
theorem closeness_diam_bounds_cycleGraph_four_eq :
    (cycleGraph 4).Connected ∧
      (cycleGraph 4).diam = 2 ∧
      #(cycleGraph 4).edgeFinset = 4 ∧
      (cycleGraph 4).closeness = 5 ∧
      (Fintype.card (Fin 4) : ℝ) * ((Fintype.card (Fin 4) : ℝ) - 1) /
          (2 : ℝ) ^ (cycleGraph 4).diam +
        (#(cycleGraph 4).edgeFinset : ℝ) *
          (1 - (1 / 2 : ℝ) ^ (((cycleGraph 4).diam : ℤ) - 1)) =
        (cycleGraph 4).closeness ∧
      (cycleGraph 4).closeness =
        ((Fintype.card (Fin 4) : ℝ) * ((Fintype.card (Fin 4) : ℝ) - 1) +
          2 * (#(cycleGraph 4).edgeFinset : ℝ)) / 4 := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  have hdiam : (cycleGraph 4).diam = 2 := diam_cycleGraph_four_eq_two
  have hedges : #(cycleGraph 4).edgeFinset = 4 := by
    have hdeg : ∀ v : Fin 4, (cycleGraph 4).degree v = 2 := fun _ ↦ cycleGraph_degree_three_le
    have hsum := (cycleGraph 4).sum_degrees_eq_twice_card_edges
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  have ⟨heq_low, heq_upp⟩ := closeness_eq_of_diam_le_two hconn hdiam.le
  have hclose : (cycleGraph 4).closeness = 5 := by
    rw [heq_upp, hedges, Fintype.card_fin]
    norm_num
  exact ⟨hconn, hdiam, hedges, hclose, heq_low.symm, heq_upp⟩

/-- Concrete strict-gap witness on `pathGraph 4` (`n = 4, m = 3, diam = 3`): the lower bound of
`closeness_diam_bounds` is `15 / 4`, `(pathGraph 4).closeness = 17 / 4`, and the upper bound is
`9 / 2`. -/
theorem closeness_diam_bounds_pathGraph_four_strict :
    (pathGraph 4).Connected ∧
      (pathGraph 4).diam = 3 ∧
      #(pathGraph 4).edgeFinset = 3 ∧
      (Fintype.card (Fin 4) : ℝ) * ((Fintype.card (Fin 4) : ℝ) - 1) /
          (2 : ℝ) ^ (pathGraph 4).diam +
        (#(pathGraph 4).edgeFinset : ℝ) *
          (1 - (1 / 2 : ℝ) ^ (((pathGraph 4).diam : ℤ) - 1)) <
        (pathGraph 4).closeness ∧
      (pathGraph 4).closeness <
        ((Fintype.card (Fin 4) : ℝ) * ((Fintype.card (Fin 4) : ℝ) - 1) +
          2 * (#(pathGraph 4).edgeFinset : ℝ)) / 4 := by
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  have hdiam : (pathGraph 4).diam = 3 := diam_pathGraph_four
  have hedges : #(pathGraph 4).edgeFinset = 3 := by
    have htree : #(pathGraph 4).edgeFinset + 1 = Fintype.card (Fin 4) :=
      (isTree_pathGraph_add_one 3).card_edgeFinset
    rw [Fintype.card_fin] at htree
    omega
  refine ⟨hconn, hdiam, hedges, ?_, ?_⟩
  · rw [hdiam, hedges, closeness_pathGraph_four, Fintype.card_fin]
    norm_num
  · rw [hedges, closeness_pathGraph_four, Fintype.card_fin]
    norm_num

end Papers.arxiv_2505_24707
