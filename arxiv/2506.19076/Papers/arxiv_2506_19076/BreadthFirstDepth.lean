module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos M Hernandez-Suarez, "Fast and
   Accurate Reconstruction of Voronoi Generators in Large Tessellations", arXiv:2506.19076,
   https://arxiv.org/abs/2506.19076v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19076.RidgeGraph

/-!
# Breadth-First Reflection Depth and Collinear Planar Diameter Witness

This module formalizes the outward breadth-first reflection layers (`bfsVisited`), the reflection
layer depth $\mathcal{D}(n)$ (`bfsLayerDepth`), and the collinear planar family `collinearSites n`
from Section 4 of Carlos M Hernandez-Suarez, *Fast and Accurate Reconstruction of Voronoi Generators
in Large Tessellations* (`arXiv:2506.19076`, `VoronoiFast.tex`).

We prove `v ∈ bfsVisited G u₀ d ↔ G.dist u₀ v ≤ d` on connected simple graphs, establish that
`bfsLayerDepth G u₀ = Finset.univ.sup (fun v ↦ G.dist u₀ v)` (including for
`voronoiRidgeGraph S`), and construct the explicit collinear $n$-site planar family
`collinearSites n` whose Voronoi ridge graph is a path of length $n - 1$, giving exact anchor
BFS depth $n - 1$ (`bfsLayerDepth_voronoiRidgeGraph_collinearSites`).

## Main declarations

- `Papers.arxiv_2506_19076.bfsVisited`,
  `Papers.arxiv_2506_19076.mem_bfsVisited_iff_dist_le`:
  recursive breadth-first reflection neighborhoods and their characterization as metric balls.
- `Papers.arxiv_2506_19076.bfsLayerDepth`,
  `Papers.arxiv_2506_19076.bfsLayerDepth_eq_sup_dist`,
  `Papers.arxiv_2506_19076.bfsVisited_bfsLayerDepth_eq_univ`,
  `Papers.arxiv_2506_19076.bfsLayerDepth_voronoiRidgeGraph_eq_sup_dist`:
  the breadth-first layer depth $\mathcal{D}(n)$ and its equality with
  $\sup_{v} \mathrm{dist}(u_0, v)$.
- `Papers.arxiv_2506_19076.collinearSite`,
  `Papers.arxiv_2506_19076.collinearSites`,
  `Papers.arxiv_2506_19076.isVoronoiRidgeAdj_collinearSite_succ`,
  `Papers.arxiv_2506_19076.not_isVoronoiRidgeAdj_collinearSite_of_one_lt_abs`,
  `Papers.arxiv_2506_19076.dist_voronoiRidgeGraph_collinearSites`,
  `Papers.arxiv_2506_19076.bfsLayerDepth_voronoiRidgeGraph_collinearSites`,
  `Papers.arxiv_2506_19076.exists_voronoiRidgeGraph_linear_bfsLayerDepth`:
  collinear planar site family exhibiting nearest-neighbor-only ridge adjacency and linear hop
  diameter $n - 1$.

## Source correspondence

Corresponds to `VoronoiFast.tex` (`arXiv:2506.19076`):
- Section 4 (`\label{sec:discussion}`, lines 351–355, outward breadth-first reflection layers,
  graph-distance characterization of $\mathcal{D}(n)$, and worst-case linear planar Voronoi
  family):
  `Papers.arxiv_2506_19076.bfsVisited`,
  `Papers.arxiv_2506_19076.bfsVisited_zero`,
  `Papers.arxiv_2506_19076.bfsVisited_succ`,
  `Papers.arxiv_2506_19076.bfsVisited_mono`,
  `Papers.arxiv_2506_19076.self_mem_bfsVisited`,
  `Papers.arxiv_2506_19076.mem_bfsVisited_iff_dist_le`,
  `Papers.arxiv_2506_19076.bfsLayerDepth`,
  `Papers.arxiv_2506_19076.bfsLayerDepth_def`,
  `Papers.arxiv_2506_19076.bfsVisited_bfsLayerDepth_eq_univ`,
  `Papers.arxiv_2506_19076.bfsLayerDepth_eq_sup_dist`,
  `Papers.arxiv_2506_19076.bfsLayerDepth_voronoiRidgeGraph_eq_sup_dist`,
  `Papers.arxiv_2506_19076.collinearSite`,
  `Papers.arxiv_2506_19076.collinearSite_def`,
  `Papers.arxiv_2506_19076.collinearSite_apply_zero`,
  `Papers.arxiv_2506_19076.collinearSite_apply_one`,
  `Papers.arxiv_2506_19076.collinearSite_injective`,
  `Papers.arxiv_2506_19076.collinearSite_inj`,
  `Papers.arxiv_2506_19076.collinearSites`,
  `Papers.arxiv_2506_19076.collinearSites_def`,
  `Papers.arxiv_2506_19076.mem_collinearSites_iff`,
  `Papers.arxiv_2506_19076.collinearSite_mem_collinearSites`,
  `Papers.arxiv_2506_19076.nonempty_collinearSites`,
  `Papers.arxiv_2506_19076.isVoronoiRidgeAdj_collinearSite_succ`,
  `Papers.arxiv_2506_19076.not_isVoronoiRidgeAdj_collinearSite_of_one_lt_abs`,
  `Papers.arxiv_2506_19076.dist_voronoiRidgeGraph_collinearSites`,
  `Papers.arxiv_2506_19076.bfsLayerDepth_voronoiRidgeGraph_collinearSites`,
  `Papers.arxiv_2506_19076.exists_voronoiRidgeGraph_linear_bfsLayerDepth`.

## Formalization Notes

- **Section 4 (`VoronoiFast.tex`, line 355) — deterministic $\mathcal{O}(n^{1/2})$ diameter claim
  for arbitrary planar graphs**: Section 4 asserts that for an arbitrary planar graph on $n$
  vertices the diameter is $\mathcal{O}(n^{1/2})$. For arbitrary planar graphs (and even planar
  Voronoi ridge-adjacency graphs), the diameter and single-anchor BFS depth can be $\Theta(n)$:
  `dist_voronoiRidgeGraph_collinearSites` and `bfsLayerDepth_voronoiRidgeGraph_collinearSites` show
  that `voronoiRidgeGraph (collinearSites n)` has distance and BFS depth exactly $n - 1$, refuting
  any $C\sqrt{n}$ upper bound (`exists_voronoiRidgeGraph_linear_bfsLayerDepth`).
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2506_19076

/-! ### Breadth-First Reflection Layers and Graph Distance Identity -/

/-- The set of vertices of a simple graph $G$ reached within $d$ breadth-first expansion layers
starting from an anchor vertex $u_0$. -/
def bfsVisited {V : Type*} (G : SimpleGraph V) (u₀ : V) : ℕ → Set V
  | 0 => {u₀}
  | d + 1 => bfsVisited G u₀ d ∪ {v | ∃ u ∈ bfsVisited G u₀ d, G.Adj u v}

/-- Base layer of `bfsVisited` at depth $0$. -/
@[simp, grind =]
lemma bfsVisited_zero {V : Type*} (G : SimpleGraph V) (u₀ : V) :
    bfsVisited G u₀ 0 = {u₀} := by
  rfl

/-- Inductive expansion step of `bfsVisited` at depth $d + 1$. -/
@[simp, grind =]
lemma bfsVisited_succ {V : Type*} (G : SimpleGraph V) (u₀ : V) (d : ℕ) :
    bfsVisited G u₀ (d + 1) =
      bfsVisited G u₀ d ∪ {v | ∃ u ∈ bfsVisited G u₀ d, G.Adj u v} := by
  rfl

/-- Breadth-first visited sets grow monotonically with layer depth. -/
lemma bfsVisited_mono {V : Type*} (G : SimpleGraph V) (u₀ : V) :
    Monotone (bfsVisited G u₀) :=
  monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left

/-- The anchor vertex $u_0$ belongs to `bfsVisited G u₀ d` at every depth $d$. -/
lemma self_mem_bfsVisited {V : Type*} (G : SimpleGraph V) (u₀ : V) (d : ℕ) :
    u₀ ∈ bfsVisited G u₀ d :=
  bfsVisited_mono G u₀ (Nat.zero_le d) (by simp)

/-- On any connected simple graph $G$, a vertex $v$ belongs to the depth-$d$ breadth-first visited
set from $u_0$ if and only if its unweighted graph distance `G.dist u₀ v` is at most $d$. -/
theorem mem_bfsVisited_iff_dist_le {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (u₀ v : V) (d : ℕ) :
    v ∈ bfsVisited G u₀ d ↔ G.dist u₀ v ≤ d := by
  induction d generalizing v with
  | zero =>
    simp only [bfsVisited_zero, Set.mem_singleton_iff, Nat.le_zero, hconn.dist_eq_zero_iff, eq_comm]
  | succ d ih =>
    constructor
    · rintro (hv | ⟨u, hu, hadj⟩)
      · exact (ih v).mp hv |>.trans (Nat.le_succ d)
      · have hdu : G.dist u₀ u ≤ d := (ih u).mp hu
        have htri : G.dist u₀ v ≤ G.dist u₀ u + G.dist u v := hconn.dist_triangle
        have huv : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        lia
    · intro hle
      rcases Nat.of_le_succ hle with hle_d | heq_succ
      · exact Set.mem_union_left _ ((ih v).mpr hle_d)
      · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u₀ v
        have hrev : p.reverse.length = d + 1 := by
          rw [SimpleGraph.Walk.length_reverse, hp, heq_succ]
        cases hq : p.reverse with
        | nil =>
          rw [hq, SimpleGraph.Walk.length_nil] at hrev
          exact absurd hrev (Nat.zero_ne_add_one d)
        | @cons _ u _ hadj q' =>
          rw [hq, SimpleGraph.Walk.length_cons] at hrev
          have hq'_len : q'.length = d := Nat.succ.inj hrev
          have hdu : G.dist u₀ u ≤ d := by
            calc G.dist u₀ u ≤ q'.reverse.length := SimpleGraph.dist_le q'.reverse
              _ = d := by rw [SimpleGraph.Walk.length_reverse, hq'_len]
          exact Set.mem_union_right _ ⟨u, (ih u).mpr hdu, hadj.symm⟩

/-- The breadth-first reflection layer depth $\mathcal{D}$ from an anchor vertex $u_0$, defined as
the minimal number of breadth-first expansion layers required for `bfsVisited G u₀ d` to cover the
entire vertex set. -/
noncomputable def bfsLayerDepth {V : Type*} (G : SimpleGraph V) (u₀ : V) : ℕ :=
  sInf {d : ℕ | bfsVisited G u₀ d = Set.univ}

/-- Definitional equality for `bfsLayerDepth`. -/
lemma bfsLayerDepth_def {V : Type*} (G : SimpleGraph V) (u₀ : V) :
    bfsLayerDepth G u₀ = sInf {d : ℕ | bfsVisited G u₀ d = Set.univ} := by
  rfl

private lemma bfsVisited_eq_univ_iff_sup_dist_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (u₀ : V) (d : ℕ) :
    bfsVisited G u₀ d = Set.univ ↔ Finset.univ.sup (fun v : V ↦ G.dist u₀ v) ≤ d := by
  rw [Set.eq_univ_iff_forall, Finset.sup_le_iff]
  refine ⟨fun h v _ ↦ (mem_bfsVisited_iff_dist_le G hconn u₀ v d).mp (h v),
    fun h v ↦ (mem_bfsVisited_iff_dist_le G hconn u₀ v d).mpr (h v (Finset.mem_univ v))⟩

/-- On any finite connected simple graph $G$, the breadth-first layer depth from an anchor vertex
$u_0$ equals the maximum graph distance $\sup_{v \in V} \mathrm{dist}_G(u_0, v)$ from $u_0$ to the
farthest vertex. -/
theorem bfsLayerDepth_eq_sup_dist {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (u₀ : V) :
    bfsLayerDepth G u₀ = Finset.univ.sup (fun v : V ↦ G.dist u₀ v) := by
  rw [bfsLayerDepth_def]
  let D := Finset.univ.sup (fun v : V ↦ G.dist u₀ v)
  have hset : {d : ℕ | bfsVisited G u₀ d = Set.univ} = Set.Ici D := by
    ext d
    exact bfsVisited_eq_univ_iff_sup_dist_le G hconn u₀ d
  rw [hset]
  exact csInf_Ici

/-- On any finite connected simple graph $G$, expanding `bfsLayerDepth G u₀` breadth-first layers
from $u_0$ visits every vertex of $G$. -/
theorem bfsVisited_bfsLayerDepth_eq_univ {V : Type*} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) (u₀ : V) :
    bfsVisited G u₀ (bfsLayerDepth G u₀) = Set.univ := by
  cases nonempty_fintype V
  rw [bfsLayerDepth_eq_sup_dist G hconn u₀, bfsVisited_eq_univ_iff_sup_dist_le G hconn u₀]

/-- For every nonempty finite planar site set $S$ and anchor site $u_0 \in S$, the breadth-first
reflection layer depth of `voronoiRidgeGraph S` from $u_0$ equals the maximum unweighted hop
distance from $u_0$ across all cells of the Voronoi tessellation. -/
theorem bfsLayerDepth_voronoiRidgeGraph_eq_sup_dist
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty) (u₀ : S) :
    bfsLayerDepth (voronoiRidgeGraph S) u₀ =
      Finset.univ.sup (fun v : S ↦ (voronoiRidgeGraph S).dist u₀ v) :=
  bfsLayerDepth_eq_sup_dist (voronoiRidgeGraph S) (connected_voronoiRidgeGraph hS) u₀

/-! ### Collinear Site Family Witness with Linear Hop Diameter -/

private lemma inner_eq_coord_collinear (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_eq_coord_collinear (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coord_collinear]
  ring

/-- The $i$-th site $(i, 0) \in \mathbb{R}^2$ along the horizontal axis. -/
noncomputable def collinearSite (i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(i : ℝ), 0]

/-- Definitional equality for `collinearSite`. -/
lemma collinearSite_def (i : ℕ) :
    collinearSite i = WithLp.toLp 2 ![(i : ℝ), 0] := by
  rfl

/-- First coordinate of `collinearSite`. -/
@[simp, grind =]
lemma collinearSite_apply_zero (i : ℕ) : collinearSite i 0 = (i : ℝ) := by
  rfl

/-- Second coordinate of `collinearSite`. -/
@[simp, grind =]
lemma collinearSite_apply_one (i : ℕ) : collinearSite i 1 = 0 := by
  rfl

/-- Injectivity of `collinearSite`. -/
lemma collinearSite_injective : Function.Injective collinearSite := by
  intro i j hij
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
  exact Nat.cast_injective h0

/-- Equality characterization for `collinearSite`. -/
@[simp, grind =]
lemma collinearSite_inj {i j : ℕ} : collinearSite i = collinearSite j ↔ i = j :=
  collinearSite_injective.eq_iff

/-- The finite planar configuration of $n$ equally spaced collinear sites
$\{(0, 0), (1, 0), \dots, (n - 1, 0)\} \subseteq \mathbb{R}^2$. -/
noncomputable def collinearSites (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact (Finset.range n).image collinearSite

/-- Definitional equality for `collinearSites`. -/
lemma collinearSites_def (n : ℕ) :
    collinearSites n =
      @Finset.image _ _ (Classical.decEq _) collinearSite (Finset.range n) := by
  ext x
  simp [collinearSites]

/-- Membership characterization for `collinearSites`. -/
@[simp, grind =]
lemma mem_collinearSites_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ collinearSites n ↔ ∃ i < n, collinearSite i = x := by
  classical simp [collinearSites_def]

/-- Index-membership equivalence for `collinearSite` in `collinearSites n`. -/
lemma collinearSite_mem_collinearSites {i n : ℕ} :
    collinearSite i ∈ collinearSites n ↔ i < n := by
  simp

/-- Whenever $1 \le n$, `collinearSites n` is nonempty. -/
lemma nonempty_collinearSites {n : ℕ} (hn : 1 ≤ n) : (collinearSites n).Nonempty :=
  ⟨collinearSite 0, collinearSite_mem_collinearSites.mpr hn⟩

private lemma dist_le_collinearSite_iff (p : EuclideanSpace ℝ (Fin 2)) (i j : ℕ) :
    dist p (collinearSite i) ≤ dist p (collinearSite j) ↔
      (p 0 - (i : ℝ)) ^ 2 ≤ (p 0 - (j : ℝ)) ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖p - collinearSite i‖ ≤ ‖p - collinearSite j‖ ↔
      ‖p - collinearSite i‖ ^ 2 ≤ ‖p - collinearSite j‖ ^ 2 :=
    ⟨fun h ↦ by nlinarith [norm_nonneg (p - collinearSite i), norm_nonneg (p - collinearSite j)],
     fun h ↦ by nlinarith [norm_nonneg (p - collinearSite i), norm_nonneg (p - collinearSite j)]⟩
  rw [hsq, norm_sq_eq_coord_collinear, norm_sq_eq_coord_collinear]
  simp only [PiLp.sub_apply, collinearSite_apply_zero, collinearSite_apply_one, sub_zero]
  constructor <;> intro h <;> linarith

/-- Consecutive sites `collinearSite i` and `collinearSite (i + 1)` are Voronoi ridge-adjacent in
`collinearSites n` whenever $i + 1 < n$. -/
theorem isVoronoiRidgeAdj_collinearSite_succ {i n : ℕ} (hi : i + 1 < n) :
    IsVoronoiRidgeAdj (collinearSites n : Set (EuclideanSpace ℝ (Fin 2)))
      (collinearSite i) (collinearSite (i + 1)) := by
  have hi_lt : i < n := Nat.lt_of_succ_lt hi
  rw [isVoronoiRidgeAdj_iff]
  refine ⟨collinearSite_mem_collinearSites.mpr hi_lt,
    collinearSite_mem_collinearSites.mpr hi, ?_, ?_⟩
  · simp
  · let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(i : ℝ) + 1 / 2, 0]
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(i : ℝ) + 1 / 2, 1]
    have hpq : p ≠ q := by
      intro heq
      have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
      norm_num [p, q] at h1
    have hmem : ∀ r : EuclideanSpace ℝ (Fin 2), r 0 = (i : ℝ) + 1 / 2 →
        r ∈ Metric.voronoiCell (collinearSites n : Set (EuclideanSpace ℝ (Fin 2)))
            (collinearSite i) ∩
          Metric.voronoiCell (collinearSites n : Set (EuclideanSpace ℝ (Fin 2)))
            (collinearSite (i + 1)) := by
      intro r hr0
      constructor
      · refine Metric.mem_voronoiCell_iff.mpr fun z hz ↦ ?_
        rcases mem_collinearSites_iff.mp (Finset.mem_coe.mp hz) with ⟨k, _, rfl⟩
        rw [dist_le_collinearSite_iff, hr0]
        rcases le_or_gt k i with hki | hik
        · have hk_le : (k : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hki
          nlinarith only [hk_le]
        · have hk_ge : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hik
          nlinarith only [hk_ge]
      · refine Metric.mem_voronoiCell_iff.mpr fun z hz ↦ ?_
        rcases mem_collinearSites_iff.mp (Finset.mem_coe.mp hz) with ⟨k, _, rfl⟩
        rw [dist_le_collinearSite_iff, hr0, Nat.cast_add, Nat.cast_one]
        rcases le_or_gt k i with hki | hik
        · have hk_le : (k : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hki
          nlinarith only [hk_le]
        · have hk_ge : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hik
          nlinarith only [hk_ge]
    exact ⟨p, q, hpq, hmem p rfl, hmem q rfl⟩

private lemma not_isVoronoiRidgeAdj_collinearSite_of_succ_lt {i j n : ℕ} (hij : i + 1 < j) :
    ¬ IsVoronoiRidgeAdj (collinearSites n : Set (EuclideanSpace ℝ (Fin 2)))
      (collinearSite i) (collinearSite j) := by
  rw [isVoronoiRidgeAdj_iff]
  rintro ⟨_, hjS, _, p, _, _, ⟨hpi, hpj⟩, _⟩
  have hj_lt : j < n := collinearSite_mem_collinearSites.mp (Finset.mem_coe.mp hjS)
  have hm_lt : i + 1 < n := hij.trans hj_lt
  have hm_mem : collinearSite (i + 1) ∈ (collinearSites n : Set (EuclideanSpace ℝ (Fin 2))) :=
    Finset.mem_coe.mpr (collinearSite_mem_collinearSites.mpr hm_lt)
  have hi_mem : collinearSite i ∈ (collinearSites n : Set (EuclideanSpace ℝ (Fin 2))) :=
    Finset.mem_coe.mpr (collinearSite_mem_collinearSites.mpr (Nat.lt_of_succ_lt hm_lt))
  have h1 : (p 0 - (i : ℝ)) ^ 2 ≤ (p 0 - (j : ℝ)) ^ 2 :=
    (dist_le_collinearSite_iff p i j).mp (Metric.mem_voronoiCell_iff.mp hpi _ hjS)
  have h2 : (p 0 - (j : ℝ)) ^ 2 ≤ (p 0 - (i : ℝ)) ^ 2 :=
    (dist_le_collinearSite_iff p j i).mp (Metric.mem_voronoiCell_iff.mp hpj _ hi_mem)
  have h3 : (p 0 - (i : ℝ)) ^ 2 ≤ (p 0 - ((i + 1 : ℕ) : ℝ)) ^ 2 :=
    (dist_le_collinearSite_iff p i (i + 1)).mp (Metric.mem_voronoiCell_iff.mp hpi _ hm_mem)
  rw [Nat.cast_add, Nat.cast_one] at h3
  have hij_real : (i : ℝ) + 1 < (j : ℝ) := by exact_mod_cast hij
  have hp0 : 2 * p 0 = (i : ℝ) + (j : ℝ) := by nlinarith only [h1, h2, hij_real]
  nlinarith only [h3, hij_real, hp0]

/-- Non-consecutive sites `collinearSite i` and `collinearSite j` with $|i - j| > 1$ are never
Voronoi ridge-adjacent in `collinearSites n`. -/
theorem not_isVoronoiRidgeAdj_collinearSite_of_one_lt_abs {i j n : ℕ}
    (hij : 1 < |(i : ℤ) - (j : ℤ)|) :
    ¬ IsVoronoiRidgeAdj (collinearSites n : Set (EuclideanSpace ℝ (Fin 2)))
      (collinearSite i) (collinearSite j) := by
  rcases lt_or_ge i j with hlt | hge
  · have hsucc : i + 1 < j := by
      rw [abs_of_neg (by lia)] at hij
      lia
    exact not_isVoronoiRidgeAdj_collinearSite_of_succ_lt hsucc
  · have hsucc : j + 1 < i := by
      rw [abs_of_nonneg (by lia)] at hij
      lia
    intro hadj
    exact not_isVoronoiRidgeAdj_collinearSite_of_succ_lt hsucc hadj.symm

private noncomputable def collinearIndex {n : ℕ} (u : collinearSites n) : ℕ :=
  (mem_collinearSites_iff.mp u.2).choose

private lemma collinearSite_collinearIndex {n : ℕ} (u : collinearSites n) :
    collinearSite (collinearIndex u) = u.1 :=
  (mem_collinearSites_iff.mp u.2).choose_spec.2

private lemma collinearIndex_lt {n : ℕ} (u : collinearSites n) : collinearIndex u < n :=
  (mem_collinearSites_iff.mp u.2).choose_spec.1

private lemma collinearIndex_mk {i n : ℕ} (hi : collinearSite i ∈ collinearSites n) :
    collinearIndex ⟨collinearSite i, hi⟩ = i :=
  collinearSite_injective (collinearSite_collinearIndex ⟨collinearSite i, hi⟩)

private lemma abs_sub_collinearIndex_le_walk_length {n : ℕ} {u v : collinearSites n}
    (p : (voronoiRidgeGraph (collinearSites n)).Walk u v) :
    |(collinearIndex u : ℤ) - (collinearIndex v : ℤ)| ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons u w v hadj q ih =>
    have hstep : |(collinearIndex u : ℤ) - (collinearIndex w : ℤ)| ≤ 1 := by
      by_contra! hgt
      have hadj' : IsVoronoiRidgeAdj (collinearSites n : Set (EuclideanSpace ℝ (Fin 2)))
          (collinearSite (collinearIndex u)) (collinearSite (collinearIndex w)) := by
        rw [collinearSite_collinearIndex, collinearSite_collinearIndex]
        exact voronoiRidgeGraph_adj.mp hadj
      exact not_isVoronoiRidgeAdj_collinearSite_of_one_lt_abs hgt hadj'
    have htri := abs_sub_le (collinearIndex u : ℤ) (collinearIndex w : ℤ) (collinearIndex v : ℤ)
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma dist_collinearSites_le_add {n : ℕ} (i k : ℕ) (hik : i + k < n) :
    (voronoiRidgeGraph (collinearSites n)).dist
      ⟨collinearSite i, collinearSite_mem_collinearSites.mpr
        (Nat.lt_of_le_of_lt (Nat.le_add_right i k) hik)⟩
      ⟨collinearSite (i + k), collinearSite_mem_collinearSites.mpr hik⟩ ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hik' : i + k < n := Nat.lt_of_succ_lt hik
    have hi_lt : i < n := Nat.lt_of_le_of_lt (Nat.le_add_right i k) hik'
    let u₀ : collinearSites n := ⟨collinearSite i, collinearSite_mem_collinearSites.mpr hi_lt⟩
    let uk : collinearSites n := ⟨collinearSite (i + k), collinearSite_mem_collinearSites.mpr hik'⟩
    let uk1 : collinearSites n :=
      ⟨collinearSite (i + (k + 1)), collinearSite_mem_collinearSites.mpr hik⟩
    have hadj : (voronoiRidgeGraph (collinearSites n)).Adj uk uk1 := by
      rw [voronoiRidgeGraph_adj]
      simpa [uk, uk1, Nat.add_assoc] using
        isVoronoiRidgeAdj_collinearSite_succ (n := n) (i := i + k) hik
    have hconn := connected_voronoiRidgeGraph (nonempty_collinearSites (Nat.one_le_of_lt hik))
    have htri : (voronoiRidgeGraph (collinearSites n)).dist u₀ uk1 ≤
        (voronoiRidgeGraph (collinearSites n)).dist u₀ uk +
          (voronoiRidgeGraph (collinearSites n)).dist uk uk1 := hconn.dist_triangle
    have h1 : (voronoiRidgeGraph (collinearSites n)).dist uk uk1 = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have hih : (voronoiRidgeGraph (collinearSites n)).dist u₀ uk ≤ k := ih hik'
    lia

/-- For every $n \ge 1$, the unweighted graph distance in `voronoiRidgeGraph (collinearSites n)`
from $(0, 0)$ to $(n - 1, 0)$ equals $n - 1$. -/
theorem dist_voronoiRidgeGraph_collinearSites {n : ℕ} (hn : 1 ≤ n) :
    (voronoiRidgeGraph (collinearSites n)).dist
      ⟨collinearSite 0, collinearSite_mem_collinearSites.mpr hn⟩
      ⟨collinearSite (n - 1), collinearSite_mem_collinearSites.mpr (Nat.sub_lt hn zero_lt_one)⟩ =
        n - 1 := by
  let u₀ : collinearSites n := ⟨collinearSite 0, collinearSite_mem_collinearSites.mpr hn⟩
  let u₁ : collinearSites n :=
    ⟨collinearSite (n - 1), collinearSite_mem_collinearSites.mpr (Nat.sub_lt hn zero_lt_one)⟩
  apply le_antisymm
  · have hle :=
      dist_collinearSites_le_add (n := n) 0 (n - 1) (by simpa using Nat.sub_lt hn zero_lt_one)
    simpa [u₀, u₁] using hle
  · have hconn := connected_voronoiRidgeGraph (nonempty_collinearSites hn)
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u₀ u₁
    have habs := abs_sub_collinearIndex_le_walk_length p
    rw [collinearIndex_mk, collinearIndex_mk, hp] at habs
    have hneg := neg_le_abs ((0 : ℤ) - ((n - 1 : ℕ) : ℤ))
    lia

/-- For every $n \ge 1$, the breadth-first reflection layer depth of
`voronoiRidgeGraph (collinearSites n)` anchored at $(0, 0)$ is $n - 1$. -/
theorem bfsLayerDepth_voronoiRidgeGraph_collinearSites {n : ℕ} (hn : 1 ≤ n) :
    bfsLayerDepth (voronoiRidgeGraph (collinearSites n))
      ⟨collinearSite 0, collinearSite_mem_collinearSites.mpr hn⟩ = n - 1 := by
  let u₀ : collinearSites n := ⟨collinearSite 0, collinearSite_mem_collinearSites.mpr hn⟩
  let u₁ : collinearSites n :=
    ⟨collinearSite (n - 1), collinearSite_mem_collinearSites.mpr (Nat.sub_lt hn zero_lt_one)⟩
  rw [bfsLayerDepth_voronoiRidgeGraph_eq_sup_dist (nonempty_collinearSites hn) u₀]
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro v _
    have hlt : collinearIndex v < n := collinearIndex_lt v
    have hv_eq : v = ⟨collinearSite (collinearIndex v),
        collinearSite_mem_collinearSites.mpr hlt⟩ :=
      Subtype.ext (collinearSite_collinearIndex v).symm
    rw [hv_eq]
    have hle := dist_collinearSites_le_add (n := n) 0 (collinearIndex v) (by simpa using hlt)
    have hle' : (voronoiRidgeGraph (collinearSites n)).dist u₀
        ⟨collinearSite (collinearIndex v), collinearSite_mem_collinearSites.mpr hlt⟩ ≤
          collinearIndex v := by
      simpa [u₀] using hle
    lia
  · calc n - 1 = (voronoiRidgeGraph (collinearSites n)).dist u₀ u₁ :=
          (dist_voronoiRidgeGraph_collinearSites hn).symm
      _ ≤ Finset.univ.sup (fun v : collinearSites n ↦
            (voronoiRidgeGraph (collinearSites n)).dist u₀ v) :=
          Finset.le_sup (f := fun v : collinearSites n ↦
            (voronoiRidgeGraph (collinearSites n)).dist u₀ v) (Finset.mem_univ u₁)

/-- Counterexample to the deterministic $\mathcal{O}(n^{1/2})$ planar diameter claim: for any
constant $C > 0$, there exist nonempty finite planar site sets $S$ (e.g. `collinearSites n` for
sufficiently large $n$) and anchors $u_0 \in S$ whose Voronoi ridge-adjacency breadth-first depth
satisfies $C \sqrt{|S|} < \mathcal{D}$. -/
theorem exists_voronoiRidgeGraph_linear_bfsLayerDepth (C : ℝ) :
    ∃ (n : ℕ) (u₀ : collinearSites n),
      1 ≤ n ∧
      (collinearSites n).card = n ∧
        C * Real.sqrt (n : ℝ) <
          (bfsLayerDepth (voronoiRidgeGraph (collinearSites n)) u₀ : ℝ) := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_gt (max C 0 + 2)
  let n : ℕ := (m + 1) ^ 2
  have hm_pos : 0 < (m : ℝ) := by
    have : (0 : ℝ) ≤ max C 0 := le_max_right C 0
    linarith
  have hn_ge : 1 ≤ n := by
    dsimp [n]
    exact Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
  let u₀ : collinearSites n := ⟨collinearSite 0, collinearSite_mem_collinearSites.mpr hn_ge⟩
  refine ⟨n, u₀, hn_ge, ?_, ?_⟩
  · rw [collinearSites_def]
    convert Finset.card_image_of_injective (Finset.range n) collinearSite_injective
    simp
  · have hdepth := bfsLayerDepth_voronoiRidgeGraph_collinearSites hn_ge
    change bfsLayerDepth (voronoiRidgeGraph (collinearSites n)) u₀ = n - 1 at hdepth
    rw [hdepth, Nat.cast_sub hn_ge, Nat.cast_one]
    have hsqrt : Real.sqrt (n : ℝ) = (m : ℝ) + 1 := by
      have hnonneg : 0 ≤ (m : ℝ) + 1 := by linarith
      have hcast : (n : ℝ) = ((m : ℝ) + 1) ^ 2 := by
        dsimp [n]
        push_cast
        ring
      rw [hcast, Real.sqrt_sq hnonneg]
    rw [hsqrt]
    have hC_lt : C < (m : ℝ) - 2 := by
      have := le_max_left C 0
      linarith
    have hsub : (n : ℝ) - 1 = (m : ℝ) * ((m : ℝ) + 1) + (m : ℝ) := by
      dsimp [n]
      push_cast
      ring
    have hm1 : (1 : ℝ) < (m : ℝ) := by
      have : (0 : ℝ) ≤ max C 0 := le_max_right C 0
      linarith
    nlinarith [le_max_left C 0, le_max_right C 0]

end Papers.arxiv_2506_19076

end
