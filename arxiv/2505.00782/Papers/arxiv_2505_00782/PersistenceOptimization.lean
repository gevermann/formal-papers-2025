module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max M. Chumley, Firas A. Khasawneh,
   "Dynamical System Parameter Path Optimization using Persistent Homology", arXiv:2505.00782,
   https://arxiv.org/abs/2505.00782v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.BottleneckMatching.Basic
public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramSpace
public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.NormNum

/-!
# Point-Cloud Persistent Homology and Persistence Optimization

This module formalizes the point-cloud persistent homology and persistence optimization foundations
of Max M. Chumley and Firas A. Khasawneh, *Dynamical System Parameter Path Optimization using
Persistent Homology* (`arXiv:2505.00782v1`), under standard Lean axioms.

Specifically, we model finite point clouds in Euclidean space $\mathbb{R}^n$, their pairwise
Euclidean distances, open-ball intersection geometry, ambient Čech and Vietoris–Rips complexes,
face-monotone simplex diameter filtrations with their persistent $\mathbb{Z}_2$-homology diagrams,
and bottleneck Lipschitz stability in `AlgebraicTopology.PlanarDiagramSpace`. We then formalize the
general-position condition on point clouds, prove its metric openness and local preservation of
the strict total order on edge lengths and simplex attaching edges, define the attaching-edge unit
direction $P_{i,j}(X) = (X_i - X_j) / \|X_i - X_j\|_2$ and full point-cloud gradient sensitivity,
prove sharpness at coincident points, derive the exact Fréchet derivative of the Vietoris–Rips
persistence map and the chain rule along differentiable persistence objectives $V \circ B$, prove
single-step gradient-descent strict decrease, and instantiate the theory on explicit planar
triangle, rectangle, and general-position four-vertex loop benchmarks.

## Main declarations

- `Papers.arxiv_2505_00782.PointCloud`, `Papers.arxiv_2505_00782.pointCloudSet`,
  `Papers.arxiv_2505_00782.pointCloudDist`: $N$-point clouds in `EuclideanSpace ℝ (Fin n)`,
  underlying point sets, and pairwise Euclidean distances.
- `Papers.arxiv_2505_00782.euclidean_ball_inter_nonempty_iff`,
  `Papers.arxiv_2505_00782.pointCloudVRComplex`,
  `Papers.arxiv_2505_00782.mem_pointCloudVRComplex_iff_ball_inter`,
  `Papers.arxiv_2505_00782.cechComplex_le_pointCloudVRComplex`,
  `Papers.arxiv_2505_00782.pointCloudVRComplex_le_cechComplex`: pairwise radius-$r$ Euclidean
  ball intersection characterization (`dist x y < 2 * r`), radius-$r$ Vietoris–Rips complex on a
  point cloud, filtration monotonicity, and Čech–Vietoris–Rips interleaving inclusions.
- `Papers.arxiv_2505_00782.vrSimplexWeight`,
  `Papers.arxiv_2505_00782.isFaceMonotone_vrSimplexWeight`,
  `Papers.arxiv_2505_00782.vrSublevelComplex`,
  `Papers.arxiv_2505_00782.vrPersistentHomology`,
  `Papers.arxiv_2505_00782.lipschitzWith_vrSimplexPersistenceDiagram`: indexed simplex diameter
  weight, sublevel Vietoris–Rips filtration over $(\mathbb{R}, \le)$, induced persistent
  $\mathbb{Z}_2$-homology diagram, and bottleneck Lipschitz stability in `PlanarDiagramSpace`.
- `Papers.arxiv_2505_00782.IsInGeneralPosition`,
  `Papers.arxiv_2505_00782.existsUnique_attaching_edge_of_isInGeneralPosition`,
  `Papers.arxiv_2505_00782.exists_pos_isInGeneralPosition_and_dist_lt`,
  `Papers.arxiv_2505_00782.isOpen_isInGeneralPosition`: general-position predicate (distinct
  points and pairwise distinct edge lengths), unique attaching-edge theorem, local persistence of
  strict edge ordering, openness in `PointCloud N n`, and positive/negative planar witnesses.
- `Papers.arxiv_2505_00782.attachingUnitVec`, `Papers.arxiv_2505_00782.attachingEdgeGrad`,
  `Papers.arxiv_2505_00782.pointCloudDistFDeriv`,
  `Papers.arxiv_2505_00782.hasFDerivAt_pointCloudDist`,
  `Papers.arxiv_2505_00782.not_differentiableAt_dist_diag`,
  `Papers.arxiv_2505_00782.not_differentiableAt_pointCloudDist_of_eq`: attaching-edge unit vector,
  point-cloud sensitivity vector, exact Fréchet derivative of pairwise Euclidean distance, and
  non-differentiability at coincident points.
- `Papers.arxiv_2505_00782.AttachingPair`, `Papers.arxiv_2505_00782.vrPersistencePairMap`,
  `Papers.arxiv_2505_00782.persistenceDirDeriv`, `Papers.arxiv_2505_00782.vrPersistenceFDeriv`,
  `Papers.arxiv_2505_00782.hasFDerivAt_vrPersistencePairMap`,
  `Papers.arxiv_2505_00782.IsInGeneralPosition.hasFDerivAt_vrSimplexWeight_pairs`: attaching-edge
  persistence map $B$, Leygonie–Oudot–Tillmann directional derivative, Fréchet differentiability of
  $B$, and local agreement with the combinatorial simplex-diameter filtration on general-position
  neighborhoods.
- `Papers.arxiv_2505_00782.hasFDerivAt_comp_vrPersistencePairMap`,
  `Papers.arxiv_2505_00782.persistenceObjectiveGrad`,
  `Papers.arxiv_2505_00782.exists_pos_strict_decrease_gradient_step`,
  `Papers.arxiv_2505_00782.rectCloud`, `Papers.arxiv_2505_00782.generalPositionQuad`:
  persistence optimization chain rule for $V \circ B$, explicit backpropagated point-cloud gradient,
  single-step gradient-descent strict decrease, and concrete four-point planar 1D loop optimization
  benchmarks.

## Source correspondence

- `Sections/methods.tex`, Section 2.1 (`\label{sec:ph}`, lines
  5–15): point clouds in $\mathbb{R}^n$, radius-$r$ ball intersections inducing edges and
  higher-dimensional faces, Vietoris–Rips filtration monotonicity, persistent homology birth-death
  pairs and lifespans, and stability of persistence diagrams under point-cloud perturbations.
- `Sections/methods.tex`, Section 2.2 (`\label{sec:ph_opt}`, lines
  17–34, Eq. (1) `\label{eq:pd_der}` and Fig. 2 `\label{fig:pd_opt_example}`): pipeline
  $\mathcal{M} \xrightarrow{B} \mathrm{Pers} \xrightarrow{V} \mathbb{R}$, attaching-edge unit
  vectors $P_{i,j} = (p_i - p_j) / \|p_i - p_j\|_2$, directional derivative
  $d_{P,\tilde{B}}B(\hat{u})$, general-position condition (distinct points and non-equidistant
  point pairs), chain-rule gradient descent on $V \circ B$, and 1D loop lifespan maximization.

## Formalization Notes

None in Sections 2.1–2.2. Note that Section 2.1 informally introduces the connectivity parameter
$r$ via balls of radius $r$ centered at each point whose intersections add edges and triangles; two
Euclidean balls of radius $r$ intersect if and only if the center distance is strictly less than
$2r$ (`euclidean_ball_inter_nonempty_iff`), so pairwise ball intersection defines the Vietoris–Rips
complex at diameter threshold $2r$ (`mem_pointCloudVRComplex_iff_ball_inter`), while common
multi-way ball intersection defines the ambient Čech complex at radius $r$, sandwiched via
$\check{\mathrm{C}}(X; r) \le \mathrm{VR}(X; 2r) \le \check{\mathrm{C}}(X; 2r)$.
-/

@[expose] public section

open CategoryTheory PaperLib.CategoryTheory
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2505_00782

/-! ### 1. Point Clouds, Ball Intersections, and Vietoris–Rips Filtrations -/

/-- An $N$-point cloud in $n$-dimensional Euclidean space $\mathbb{R}^n$, modeled as an indexed
family `Fin N → EuclideanSpace ℝ (Fin n)` equipped with its standard $L^\infty$-supremum product
norm over vertices and $L^2$ Euclidean norm on each vertex in $\mathbb{R}^n$. -/
abbrev PointCloud (N n : ℕ) : Type :=
  Fin N → EuclideanSpace ℝ (Fin n)

/-- Underlying subset $\{X_i \mid i \in \mathrm{Fin}\,N\} \subseteq \mathbb{R}^n$ of a point cloud
`X : PointCloud N n`. -/
def pointCloudSet {N n : ℕ} (X : PointCloud N n) : Set (EuclideanSpace ℝ (Fin n)) :=
  Set.range X

/-- Definitional unfolding of `pointCloudSet`. -/
lemma pointCloudSet_def {N n : ℕ} (X : PointCloud N n) :
    pointCloudSet X = Set.range X := rfl

/-- Membership characterization for `pointCloudSet`. -/
@[simp, grind =]
lemma mem_pointCloudSet_iff {N n : ℕ} {X : PointCloud N n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ pointCloudSet X ↔ ∃ i : Fin N, X i = x := Iff.rfl

/-- Pairwise Euclidean distance $\|X_i - X_j\|_2$ between vertices $i$ and $j$ of a point cloud
`X : PointCloud N n`. -/
noncomputable def pointCloudDist {N n : ℕ} (X : PointCloud N n) (i j : Fin N) : ℝ :=
  dist (X i) (X j)

/-- Definitional unfolding of `pointCloudDist`. -/
lemma pointCloudDist_def {N n : ℕ} (X : PointCloud N n) (i j : Fin N) :
    pointCloudDist X i j = dist (X i) (X j) := rfl

/-- Evaluation of `pointCloudDist` as Euclidean distance `dist (X i) (X j)`. -/
@[simp, grind =]
lemma pointCloudDist_apply {N n : ℕ} (X : PointCloud N n) (i j : Fin N) :
    pointCloudDist X i j = dist (X i) (X j) := rfl

/-- Self-distance of any vertex in a point cloud vanishes. -/
lemma pointCloudDist_self {N n : ℕ} (X : PointCloud N n) (i : Fin N) :
    pointCloudDist X i i = 0 := dist_self (X i)

/-- Symmetry of pairwise Euclidean distance in a point cloud. -/
lemma pointCloudDist_comm {N n : ℕ} (X : PointCloud N n) (i j : Fin N) :
    pointCloudDist X i j = pointCloudDist X j i := dist_comm (X i) (X j)

/-- Nonnegativity of pairwise Euclidean distance in a point cloud. -/
lemma pointCloudDist_nonneg {N n : ℕ} (X : PointCloud N n) (i j : Fin N) :
    0 ≤ pointCloudDist X i j := dist_nonneg

/-- Perturbing a point cloud from `X` to `Y` changes any pairwise distance by at most
`2 * dist X Y`. -/
theorem abs_pointCloudDist_sub_le {N n : ℕ} (X Y : PointCloud N n) (i j : Fin N) :
    |pointCloudDist X i j - pointCloudDist Y i j| ≤ 2 * dist X Y := by
  have h1 : pointCloudDist X i j - pointCloudDist Y i j ≤
      dist (X i) (Y i) + dist (X j) (Y j) := by
    simp only [pointCloudDist_apply]
    linarith [dist_triangle4 (X i) (Y i) (Y j) (X j), dist_comm (Y j) (X j)]
  have h2 : pointCloudDist Y i j - pointCloudDist X i j ≤
      dist (X i) (Y i) + dist (X j) (Y j) := by
    simp only [pointCloudDist_apply]
    linarith [dist_triangle4 (Y i) (X i) (X j) (Y j), dist_comm (X i) (Y i)]
  have hi : dist (X i) (Y i) ≤ dist X Y := dist_le_pi_dist X Y i
  have hj : dist (X j) (Y j) ≤ dist X Y := dist_le_pi_dist X Y j
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Two open Euclidean balls of radius $r \in \mathbb{R}$ centered at $x, y \in \mathbb{R}^n$
intersect if and only if the Euclidean distance between their centers satisfies
$\mathrm{dist}(x, y) < 2r$. -/
theorem euclidean_ball_inter_nonempty_iff {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    (Metric.ball x r ∩ Metric.ball y r).Nonempty ↔ dist x y < 2 * r := by
  constructor
  · rintro ⟨z, hzx, hzy⟩
    rw [Metric.mem_ball] at hzx hzy
    linarith [dist_triangle x z y, dist_comm z x]
  · intro hxy
    refine ⟨(2 : ℝ)⁻¹ • (x + y), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (2 : ℝ)⁻¹ • (x + y) - x = (2 : ℝ)⁻¹ • (y - x) := by module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
        ← dist_eq_norm, dist_comm]
      linarith
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (2 : ℝ)⁻¹ • (x + y) - y = (2 : ℝ)⁻¹ • (x - y) := by module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
        ← dist_eq_norm]
      linarith

/-- Ambient Vietoris–Rips complex on `pointCloudSet X` at ball-radius connectivity parameter
$r > 0$, i.e., diameter scale $2r$. -/
noncomputable def pointCloudVRComplex {N n : ℕ} (X : PointCloud N n) (r : ℝ) (hr : 0 < r) :
    AbstractSimplicialComplex (pointCloudSet X) :=
  AbstractSimplicialComplex.vietorisRipsComplex (pointCloudSet X) (2 * r) (mul_pos zero_lt_two hr)

/-- Definitional unfolding of `pointCloudVRComplex`. -/
lemma pointCloudVRComplex_def {N n : ℕ} (X : PointCloud N n) (r : ℝ) (hr : 0 < r) :
    pointCloudVRComplex X r hr =
      AbstractSimplicialComplex.vietorisRipsComplex (pointCloudSet X) (2 * r)
        (mul_pos zero_lt_two hr) := rfl

/-- Pairwise open-ball intersection characterization of `pointCloudVRComplex`: a finite subset `σ`
of `pointCloudSet X` is a simplex at ball radius $r > 0$ iff `σ` is nonempty and the radius-$r$
balls around every pair of vertices in `σ` intersect. -/
theorem mem_pointCloudVRComplex_iff_ball_inter {N n : ℕ} {X : PointCloud N n} {r : ℝ} (hr : 0 < r)
    {σ : Finset (pointCloudSet X)} :
    σ ∈ pointCloudVRComplex X r hr ↔
      σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ,
        (Metric.ball (u : EuclideanSpace ℝ (Fin n)) r ∩
          Metric.ball (v : EuclideanSpace ℝ (Fin n)) r).Nonempty := by
  rw [pointCloudVRComplex_def, AbstractSimplicialComplex.mem_vietorisRipsComplex_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ ?_
  rw [euclidean_ball_inter_nonempty_iff (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) r, Subtype.dist_eq]

/-- Filtration monotonicity of `pointCloudVRComplex` as the ball radius increases (`r₁ ≤ r₂`). -/
theorem pointCloudVRComplex_mono {N n : ℕ} (X : PointCloud N n) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h : r₁ ≤ r₂) :
    pointCloudVRComplex X r₁ hr₁ ≤ pointCloudVRComplex X r₂ hr₂ :=
  AbstractSimplicialComplex.vietorisRipsComplex_mono (pointCloudSet X)
    (mul_pos zero_lt_two hr₁) (mul_pos zero_lt_two hr₂) (by linarith)

/-- Nerve-to-Vietoris–Rips inclusion: the ambient Čech complex of radius-$r$ balls around
`pointCloudSet X` is contained in `pointCloudVRComplex X r hr`. -/
theorem cechComplex_le_pointCloudVRComplex {N n : ℕ} (X : PointCloud N n) (r : ℝ) (hr : 0 < r) :
    AbstractSimplicialComplex.cechComplex (pointCloudSet X) r hr ≤ pointCloudVRComplex X r hr :=
  AbstractSimplicialComplex.cechComplex_le_vietorisRipsComplex (pointCloudSet X) r hr

/-- Vietoris–Rips-to-nerve inclusion: `pointCloudVRComplex X r hr` is contained in the ambient Čech
complex of radius-$2r$ balls around `pointCloudSet X`. -/
theorem pointCloudVRComplex_le_cechComplex {N n : ℕ} (X : PointCloud N n) (r : ℝ) (hr : 0 < r) :
    pointCloudVRComplex X r hr ≤
      AbstractSimplicialComplex.cechComplex (pointCloudSet X) (2 * r) (mul_pos zero_lt_two hr) :=
  AbstractSimplicialComplex.vietorisRipsComplex_le_cechComplex (pointCloudSet X) (2 * r)
    (mul_pos zero_lt_two hr)

/-- Indexed Vietoris–Rips simplex diameter weight on vertex subsets `σ : Finset (Fin N)`, equal to
$\max_{i, j \in \sigma} \|X_i - X_j\|_2$ for nonempty `σ` and `0` on `∅`. -/
noncomputable def vrSimplexWeight {N n : ℕ} (X : PointCloud N n) (σ : Finset (Fin N)) : ℝ :=
  if h : σ.Nonempty then
    (σ ×ˢ σ).sup' (h.product h) (fun p ↦ pointCloudDist X p.1 p.2)
  else
    0

/-- Definitional unfolding of `vrSimplexWeight`. -/
lemma vrSimplexWeight_def {N n : ℕ} (X : PointCloud N n) (σ : Finset (Fin N)) :
    vrSimplexWeight X σ =
      if h : σ.Nonempty then
        (σ ×ˢ σ).sup' (h.product h) (fun p ↦ pointCloudDist X p.1 p.2)
      else 0 := rfl

/-- On the empty vertex set, `vrSimplexWeight` vanishes. -/
@[simp, grind =]
lemma vrSimplexWeight_empty {N n : ℕ} (X : PointCloud N n) :
    vrSimplexWeight X ∅ = 0 := by
  simp [vrSimplexWeight_def]

/-- Sublevel threshold characterization of `vrSimplexWeight` on nonempty vertex sets `σ`:
`vrSimplexWeight X σ ≤ a` iff all pairwise distances in `σ` are at most `a`. -/
theorem vrSimplexWeight_le_iff {N n : ℕ} {X : PointCloud N n} {σ : Finset (Fin N)}
    (hσ : σ.Nonempty) {a : ℝ} :
    vrSimplexWeight X σ ≤ a ↔ ∀ i ∈ σ, ∀ j ∈ σ, dist (X i) (X j) ≤ a := by
  rw [vrSimplexWeight_def, dite_eq_left hσ, Finset.sup'_le_iff]
  refine ⟨fun h i hi j hj ↦ h (i, j) (Finset.mem_product.mpr ⟨hi, hj⟩), fun h p hp ↦ ?_⟩
  rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
  exact h p.1 hi p.2 hj

/-- Pairwise vertex distances in a nonempty vertex subset `σ` are bounded above by
`vrSimplexWeight X σ`. -/
lemma dist_le_vrSimplexWeight {N n : ℕ} (X : PointCloud N n) {σ : Finset (Fin N)}
    {i j : Fin N} (hi : i ∈ σ) (hj : j ∈ σ) :
    dist (X i) (X j) ≤ vrSimplexWeight X σ :=
  (vrSimplexWeight_le_iff ⟨i, hi⟩).mp le_rfl i hi j hj

/-- Nonnegativity of `vrSimplexWeight X σ` for every finite vertex subset `σ`. -/
lemma vrSimplexWeight_nonneg {N n : ℕ} (X : PointCloud N n) (σ : Finset (Fin N)) :
    0 ≤ vrSimplexWeight X σ := by
  by_cases hσ : σ.Nonempty
  · obtain ⟨i, hi⟩ := hσ
    exact le_trans dist_nonneg (dist_le_vrSimplexWeight X hi hi)
  · simp [vrSimplexWeight_def, hσ]

/-- On any singleton vertex `{i}`, `vrSimplexWeight` vanishes. -/
@[simp, grind =]
lemma vrSimplexWeight_singleton {N n : ℕ} (X : PointCloud N n) (i : Fin N) :
    vrSimplexWeight X {i} = 0 := by
  apply le_antisymm
  · rw [vrSimplexWeight_le_iff (Finset.singleton_nonempty i)]
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb, dist_self]
  · exact vrSimplexWeight_nonneg X {i}

/-- On any two-vertex subset `{i, j}`, `vrSimplexWeight X {i, j}` equals `dist (X i) (X j)`. -/
@[simp, grind =]
lemma vrSimplexWeight_pair {N n : ℕ} (X : PointCloud N n) (i j : Fin N) :
    vrSimplexWeight X {i, j} = dist (X i) (X j) := by
  have hne : ({i, j} : Finset (Fin N)).Nonempty := ⟨i, by simp⟩
  apply le_antisymm
  · rw [vrSimplexWeight_le_iff hne]
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · rw [dist_self]; exact dist_nonneg
    · rw [Finset.mem_singleton.mp hb']
    · rw [Finset.mem_singleton.mp ha', dist_comm]
    · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb', dist_self]; exact dist_nonneg
  · exact dist_le_vrSimplexWeight X (by simp) (by simp)

/-- Face monotonicity of `vrSimplexWeight X` on the complete simplicial precomplex
`⊤ : PreAbstractSimplicialComplex (Fin N)`. -/
theorem isFaceMonotone_vrSimplexWeight {N n : ℕ} (X : PointCloud N n) :
    (⊤ : PreAbstractSimplicialComplex (Fin N)).IsFaceMonotone (vrSimplexWeight X) := by
  intro σ τ _ hτ hτσ
  rw [vrSimplexWeight_le_iff hτ]
  intro i hi j hj
  exact dist_le_vrSimplexWeight X (hτσ hi) (hτσ hj)

/-- Indexed Vietoris–Rips sublevel precomplex `{σ ⊆ Fin N | σ ≠ ∅ ∧ vrSimplexWeight X σ ≤ a}` at
diameter threshold `a : ℝ`. -/
noncomputable def vrSublevelComplex {N n : ℕ} (X : PointCloud N n) (a : ℝ) :
    PreAbstractSimplicialComplex (Fin N) :=
  (⊤ : PreAbstractSimplicialComplex (Fin N)).weightSublevel (isFaceMonotone_vrSimplexWeight X) a

/-- Definitional unfolding of `vrSublevelComplex`. -/
lemma vrSublevelComplex_def {N n : ℕ} (X : PointCloud N n) (a : ℝ) :
    vrSublevelComplex X a =
      (⊤ : PreAbstractSimplicialComplex (Fin N)).weightSublevel
        (isFaceMonotone_vrSimplexWeight X) a := rfl

/-- Membership characterization for `vrSublevelComplex`: `σ` is a face at threshold `a` iff `σ` is
nonempty and all pairwise vertex distances in `σ` are at most `a`. -/
@[simp, grind =]
theorem mem_vrSublevelComplex_iff {N n : ℕ} {X : PointCloud N n} {a : ℝ} {σ : Finset (Fin N)} :
    σ ∈ vrSublevelComplex X a ↔ σ.Nonempty ∧ ∀ i ∈ σ, ∀ j ∈ σ, dist (X i) (X j) ≤ a := by
  rw [vrSublevelComplex_def, PreAbstractSimplicialComplex.mem_weightSublevel_iff]
  change (σ.Nonempty ∧ vrSimplexWeight X σ ≤ a) ↔ _
  exact and_congr_right fun hσ ↦ vrSimplexWeight_le_iff hσ

/-- Monotonicity of the indexed Vietoris–Rips sublevel filtration in the threshold `a ≤ b`. -/
theorem vrSublevelComplex_mono {N n : ℕ} (X : PointCloud N n) {a b : ℝ} (hab : a ≤ b) :
    vrSublevelComplex X a ≤ vrSublevelComplex X b :=
  PreAbstractSimplicialComplex.weightSublevel_mono _ (isFaceMonotone_vrSimplexWeight X) hab

/-- At threshold `0` on an injective point cloud, `vrSublevelComplex X 0` consists exclusively of
the isolated vertex singletons `{i}` with no higher-dimensional edges or faces. -/
theorem mem_vrSublevelComplex_zero_iff_of_injective {N n : ℕ} {X : PointCloud N n}
    (hX : Function.Injective X) {σ : Finset (Fin N)} :
    σ ∈ vrSublevelComplex X 0 ↔ ∃ i : Fin N, σ = {i} := by
  rw [mem_vrSublevelComplex_iff]
  constructor
  · rintro ⟨⟨i, hi⟩, hdist⟩
    refine ⟨i, Finset.ext fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ Finset.mem_singleton.mp hj ▸ hi⟩⟩
    have h0 : dist (X j) (X i) = 0 := le_antisymm (hdist j hj i hi) dist_nonneg
    exact Finset.mem_singleton.mpr (hX (dist_eq_zero.mp h0))
  · rintro ⟨i, rfl⟩
    exact ⟨Finset.singleton_nonempty i, fun a ha b hb ↦ by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb, dist_self]⟩

/-- Every indexed Vietoris–Rips sublevel complex on `Fin N` has finitely many faces. -/
theorem finite_faces_vrSublevelComplex {N n : ℕ} (X : PointCloud N n) (a : ℝ) :
    (vrSublevelComplex X a).faces.Finite :=
  Set.toFinite _

/-- Degree-`k` persistent $\mathbb{Z}_2$-homology diagram `a ↦ H_k(vrSublevelComplex X a; ZMod 2)`
of a point cloud `X : PointCloud N n` over `(ℝ, ≤)`. -/
noncomputable def vrPersistentHomology {N n : ℕ} (X : PointCloud N n) (k : ℕ) :
    Preorder.Diagram ℝ (ModuleCat (ZMod 2)) :=
  (⊤ : PreAbstractSimplicialComplex (Fin N)).persistentHomologyDiagram
    (isFaceMonotone_vrSimplexWeight X) k

/-- Definitional unfolding of `vrPersistentHomology`. -/
lemma vrPersistentHomology_def {N n : ℕ} (X : PointCloud N n) (k : ℕ) :
    vrPersistentHomology X k =
      (⊤ : PreAbstractSimplicialComplex (Fin N)).persistentHomologyDiagram
        (isFaceMonotone_vrSimplexWeight X) k := rfl

/-- Fiber evaluation of `vrPersistentHomology` at filtration scale `a : ℝ`. -/
@[simp, grind =]
lemma vrPersistentHomology_obj {N n : ℕ} (X : PointCloud N n) (k : ℕ) (a : ℝ) :
    (vrPersistentHomology X k).obj a =
      (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor (Fin N) k).obj
        (vrSublevelComplex X a) := by
  rw [vrPersistentHomology_def, PreAbstractSimplicialComplex.persistentHomologyDiagram_obj,
    vrSublevelComplex_def]

/-- Every homology fiber of `vrPersistentHomology X k` is finite-dimensional over `ZMod 2`. -/
theorem finiteDimensional_vrPersistentHomology {N n : ℕ} (X : PointCloud N n) (k : ℕ) (a : ℝ) :
    FiniteDimensional (ZMod 2) ((vrPersistentHomology X k).obj a) := by
  rw [vrPersistentHomology_obj]
  exact PreAbstractSimplicialComplex.finiteDimensional_zmodTwoHomology_of_finite
    (finite_faces_vrSublevelComplex X a) k

/-- Point-cloud perturbation stability of simplex weights: `|vrSimplexWeight X σ -
vrSimplexWeight Y σ| ≤ 2 * dist X Y` for every `σ : Finset (Fin N)`. -/
theorem abs_vrSimplexWeight_sub_le {N n : ℕ} (X Y : PointCloud N n) (σ : Finset (Fin N)) :
    |vrSimplexWeight X σ - vrSimplexWeight Y σ| ≤ 2 * dist X Y := by
  by_cases hσ : σ.Nonempty
  · refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · rw [sub_le_iff_le_add, vrSimplexWeight_le_iff hσ]
      intro i hi j hj
      have hij := (abs_le.mp (abs_pointCloudDist_sub_le X Y i j)).2
      have hY := dist_le_vrSimplexWeight Y hi hj
      simp only [pointCloudDist_apply] at hij
      linarith
    · rw [sub_le_iff_le_add, vrSimplexWeight_le_iff hσ]
      intro i hi j hj
      have hij := (abs_le.mp (abs_pointCloudDist_sub_le Y X i j)).2
      have hX := dist_le_vrSimplexWeight X hi hj
      rw [dist_comm Y X] at hij
      simp only [pointCloudDist_apply] at hij
      linarith
  · simp [vrSimplexWeight_def, hσ, dist_nonneg]

/-- Whenever a birth simplex `σ` is a nonempty face of a death simplex `τ`, the pair
`(vrSimplexWeight X σ, vrSimplexWeight X τ)` satisfies `AlgebraicTopology.IsBirthDeathPair` and
has nonnegative `AlgebraicTopology.persistenceLifespan`. -/
theorem isBirthDeathPair_vrSimplexWeight {N n : ℕ} (X : PointCloud N n) {σ τ : Finset (Fin N)}
    (hσ : σ.Nonempty) (hστ : σ ⊆ τ) :
    AlgebraicTopology.IsBirthDeathPair (vrSimplexWeight X σ, vrSimplexWeight X τ) ∧
      0 ≤ AlgebraicTopology.persistenceLifespan (vrSimplexWeight X σ, vrSimplexWeight X τ) := by
  have hbd : AlgebraicTopology.IsBirthDeathPair (vrSimplexWeight X σ, vrSimplexWeight X τ) :=
    isFaceMonotone_vrSimplexWeight X (hσ.mono hστ) hσ hστ
  exact ⟨hbd, hbd.persistenceLifespan_nonneg⟩

/-- Bottleneck Lipschitz stability of finite Vietoris–Rips simplex persistence diagrams in
`AlgebraicTopology.PlanarDiagramSpace` under point-cloud perturbations. -/
theorem lipschitzWith_vrSimplexPersistenceDiagram {N n : ℕ} {ι : Type*} [Fintype ι]
    (σ τ : ι → Finset (Fin N)) :
    LipschitzWith 4 (fun X : PointCloud N n ↦
      AlgebraicTopology.PlanarDiagramSpace.ofFamily
        (fun k : ι ↦ (vrSimplexWeight X (σ k), vrSimplexWeight X (τ k)))) := by
  have hfam : LipschitzWith 2 (fun X : PointCloud N n ↦
      fun k : ι ↦ (vrSimplexWeight X (σ k), vrSimplexWeight X (τ k))) := by
    refine LipschitzWith.of_dist_le_mul fun X Y ↦ ?_
    rw [NNReal.coe_ofNat, dist_pi_le_iff (mul_nonneg zero_le_two dist_nonneg)]
    intro k
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (abs_vrSimplexWeight_sub_le X Y (σ k)) (abs_vrSimplexWeight_sub_le X Y (τ k))
  exact (show (4 : NNReal) = 2 * 2 by norm_num) ▸
    AlgebraicTopology.PlanarDiagramSpace.lipschitzWith_ofFamily.comp hfam

/-! ### 2. General Position of Point Clouds and Local Constancy of Edge Order -/

/-- A point cloud `X : PointCloud N n` is in general position if no two distinct indices occupy the
same position in $\mathbb{R}^n$ and no two distinct unordered pairs of distinct vertices have equal
Euclidean distance. -/
def IsInGeneralPosition {N n : ℕ} (X : PointCloud N n) : Prop :=
  (∀ i j : Fin N, i ≠ j → X i ≠ X j) ∧
    ∀ i j k l : Fin N, i ≠ j → k ≠ l → ({i, j} : Finset (Fin N)) ≠ {k, l} →
      dist (X i) (X j) ≠ dist (X k) (X l)

/-- Characterization of `IsInGeneralPosition`. -/
@[simp, grind =]
lemma isInGeneralPosition_iff {N n : ℕ} {X : PointCloud N n} :
    IsInGeneralPosition X ↔
      (∀ i j : Fin N, i ≠ j → X i ≠ X j) ∧
        ∀ i j k l : Fin N, i ≠ j → k ≠ l → ({i, j} : Finset (Fin N)) ≠ {k, l} →
          dist (X i) (X j) ≠ dist (X k) (X l) := Iff.rfl

/-- Distinct indices in a general-position point cloud map to distinct points in $\mathbb{R}^n$. -/
lemma IsInGeneralPosition.point_ne {N n : ℕ} {X : PointCloud N n} (hX : IsInGeneralPosition X)
    {i j : Fin N} (hij : i ≠ j) : X i ≠ X j :=
  hX.1 i j hij

/-- Every general-position point cloud is an injective vertex map `Fin N → ℝ^n`. -/
lemma IsInGeneralPosition.injective {N n : ℕ} {X : PointCloud N n} (hX : IsInGeneralPosition X) :
    Function.Injective X := by
  intro i j hij
  by_contra hne
  exact hX.point_ne hne hij

/-- Every distinct pair of vertices in a general-position point cloud has strictly positive
Euclidean distance. -/
lemma IsInGeneralPosition.dist_pos {N n : ℕ} {X : PointCloud N n} (hX : IsInGeneralPosition X)
    {i j : Fin N} (hij : i ≠ j) : 0 < dist (X i) (X j) :=
  _root_.dist_pos.mpr (hX.point_ne hij)

/-- Distinct unordered edges in a general-position point cloud have distinct lengths. -/
lemma IsInGeneralPosition.dist_ne {N n : ℕ} {X : PointCloud N n} (hX : IsInGeneralPosition X)
    {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l)
    (he : ({i, j} : Finset (Fin N)) ≠ {k, l}) :
    dist (X i) (X j) ≠ dist (X k) (X l) :=
  hX.2 i j k l hij hkl he

/-- Equivalence between `IsInGeneralPosition X` and injectivity of `X` together with injectivity of
`vrSimplexWeight X` on the set of 1-simplices `{e : Finset (Fin N) | e.card = 2}`. -/
theorem isInGeneralPosition_iff_injective_and_vrSimplexWeight_injOn {N n : ℕ}
    (X : PointCloud N n) :
    IsInGeneralPosition X ↔
      Function.Injective X ∧
        Set.InjOn (vrSimplexWeight X) {e : Finset (Fin N) | e.card = 2} := by
  constructor
  · intro hX
    refine ⟨hX.injective, fun e₁ he₁ e₂ he₂ hw ↦ ?_⟩
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp he₁
    obtain ⟨k, l, hkl, rfl⟩ := Finset.card_eq_two.mp he₂
    rw [vrSimplexWeight_pair, vrSimplexWeight_pair] at hw
    by_contra hne
    exact hX.dist_ne hij hkl hne hw
  · rintro ⟨hinj, hinjW⟩
    refine ⟨fun i j hij h ↦ hij (hinj h), fun i j k l hij hkl hne hd ↦ hne ?_⟩
    apply hinjW
    · exact Finset.card_pair hij
    · exact Finset.card_pair hkl
    · rw [vrSimplexWeight_pair, vrSimplexWeight_pair, hd]

/-- In a general-position point cloud, every simplex `σ` of cardinality at least `2` admits a
unique unordered attaching edge `e ⊆ σ` (`e.card = 2`) realizing `vrSimplexWeight X σ`. -/
theorem existsUnique_attaching_edge_of_isInGeneralPosition {N n : ℕ} {X : PointCloud N n}
    (hX : IsInGeneralPosition X) {σ : Finset (Fin N)} (hcard : 2 ≤ σ.card) :
    ∃! e : Finset (Fin N), e ⊆ σ ∧ e.card = 2 ∧ vrSimplexWeight X σ = vrSimplexWeight X e := by
  obtain ⟨i₀, hi₀, j₀, hj₀, hij₀⟩ := Finset.one_lt_card.mp (by omega : 1 < σ.card)
  have hσ : σ.Nonempty := ⟨i₀, hi₀⟩
  obtain ⟨p, hp, hp_eq⟩ :=
    Finset.exists_mem_eq_sup' (hσ.product hσ) (fun p : Fin N × Fin N ↦ pointCloudDist X p.1 p.2)
  rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
  have hw_eq : vrSimplexWeight X σ = dist (X p.1) (X p.2) := by
    rw [vrSimplexWeight_def, dite_eq_left hσ, hp_eq, pointCloudDist_apply]
  have hp_ne : p.1 ≠ p.2 := by
    intro heq
    have hpos : 0 < vrSimplexWeight X σ :=
      lt_of_lt_of_le (hX.dist_pos hij₀) (dist_le_vrSimplexWeight X hi₀ hj₀)
    rw [hw_eq, heq, dist_self] at hpos
    exact lt_irrefl 0 hpos
  have hinj := (isInGeneralPosition_iff_injective_and_vrSimplexWeight_injOn X).mp hX |>.2
  refine ⟨{p.1, p.2}, ⟨?_, Finset.card_pair hp_ne, ?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hp1
    · exact Finset.mem_singleton.mp hx' ▸ hp2
  · rw [vrSimplexWeight_pair, hw_eq]
  · rintro e ⟨_, he_card, he_w⟩
    exact hinj he_card (Finset.card_pair hp_ne) (by rw [← he_w, hw_eq, vrSimplexWeight_pair])

/-- Sufficient squared-distance criterion for `IsInGeneralPosition`: if `X` assigns squared
distances matching an integer-valued table `D i j : ℕ` with `D i j > 0` for `i ≠ j` and
`D i j ≠ D k l` for `{i, j} ≠ {k, l}`, then `X` is in general position. -/
private lemma isInGeneralPosition_of_nat_dist_sq {N n : ℕ} {X : PointCloud N n}
    (D : Fin N → Fin N → ℕ)
    (hD : ∀ i j, dist (X i) (X j) ^ 2 = (D i j : ℝ))
    (hpos : ∀ i j, i ≠ j → 0 < D i j)
    (hne : ∀ i j k l, i ≠ j → k ≠ l → ({i, j} : Finset (Fin N)) ≠ {k, l} → D i j ≠ D k l) :
    IsInGeneralPosition X := by
  refine ⟨fun i j hij heq ↦ ?_, fun i j k l hij hkl he hd ↦ ?_⟩
  · have h0 : (D i j : ℝ) = 0 := by
      have := hD i j
      rw [heq, dist_self] at this
      linarith
    exact (Nat.ne_of_gt (hpos i j hij)) (Nat.cast_eq_zero.mp h0)
  · apply hne i j k l hij hkl he
    exact_mod_cast (hD i j).symm.trans ((congrArg (· ^ 2) hd).trans (hD k l))

/-- Non-degenerate planar triangle `(0, 0), (1, 0), (0, 2)` in `PointCloud 3 2` with side lengths
`1`, `2`, and `√5`. -/
noncomputable def generalPositionTriangle : PointCloud 3 2 :=
  ![!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 2]]

private def triangleDistSqNat : Fin 3 → Fin 3 → ℕ
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 4
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 5
  | 2, 0 => 4
  | 2, 1 => 5
  | 2, 2 => 0

/-- Positive witness: `generalPositionTriangle` in `PointCloud 3 2` satisfies
`IsInGeneralPosition`. -/
theorem isInGeneralPosition_generalPositionTriangle :
    IsInGeneralPosition generalPositionTriangle := by
  refine isInGeneralPosition_of_nat_dist_sq triangleDistSqNat (fun i j ↦ ?_) (by decide)
    (by decide)
  fin_cases i <;> fin_cases j <;>
    simp [generalPositionTriangle, triangleDistSqNat, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
      Real.dist_eq] <;>
    norm_num

/-- Negative witness with coincident vertices `(0, 0), (0, 0), (1, 0)` failing
`IsInGeneralPosition`. -/
noncomputable def coincidentPointCloud : PointCloud 3 2 :=
  ![!₂[(0 : ℝ), 0], !₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0]]

/-- `coincidentPointCloud` fails `IsInGeneralPosition` due to coincident points at `0` and `1`. -/
theorem not_isInGeneralPosition_coincidentPointCloud :
    ¬ IsInGeneralPosition coincidentPointCloud := by
  intro h
  exact h.point_ne (by decide : (0 : Fin 3) ≠ 1) rfl

/-- Negative witness with distinct collinear equidistant vertices `(0, 0), (1, 0), (2, 0)` failing
`IsInGeneralPosition`. -/
noncomputable def equidistantPointCloud : PointCloud 3 2 :=
  ![!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(2 : ℝ), 0]]

/-- `equidistantPointCloud` has pairwise distinct points (`Function.Injective`) yet fails
`IsInGeneralPosition` because `dist (X 0) (X 1) = 1 = dist (X 1) (X 2)`. -/
theorem injective_and_not_isInGeneralPosition_equidistantPointCloud :
    Function.Injective equidistantPointCloud ∧ ¬ IsInGeneralPosition equidistantPointCloud := by
  refine ⟨fun i j hij ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> simp_all [equidistantPointCloud]
  · apply h.dist_ne (i := 0) (j := 1) (k := 1) (l := 2) (by decide) (by decide) (by decide)
    have h01 : dist (equidistantPointCloud 0) (equidistantPointCloud 1) ^ 2 = 1 := by
      simp [equidistantPointCloud, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]
    have h12 : dist (equidistantPointCloud 1) (equidistantPointCloud 2) ^ 2 = 1 := by
      simp [equidistantPointCloud, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]
      norm_num
    nlinarith [dist_nonneg (x := equidistantPointCloud 0) (y := equidistantPointCloud 1),
      dist_nonneg (x := equidistantPointCloud 1) (y := equidistantPointCloud 2)]

/-- Local persistence of general position and strict edge-length ordering: for any point cloud `X`
in general position, there exists `δ > 0` such that every perturbed point cloud `Y` with
`∀ i, ‖Y i - X i‖ < δ` remains in general position and preserves every strict pairwise distance
inequality `dist (X i) (X j) < dist (X k) (X l)`. -/
theorem exists_pos_isInGeneralPosition_and_dist_lt {N n : ℕ} {X : PointCloud N n}
    (hX : IsInGeneralPosition X) :
    ∃ δ > 0, ∀ Y : PointCloud N n, (∀ i, ‖Y i - X i‖ < δ) →
      IsInGeneralPosition Y ∧
        ∀ i j k l : Fin N,
          dist (X i) (X j) < dist (X k) (X l) → dist (Y i) (Y j) < dist (Y k) (Y l) := by
  classical
  let f : (Fin N × Fin N) × (Fin N × Fin N) → ℝ :=
    fun q ↦ pointCloudDist X q.2.1 q.2.2 - pointCloudDist X q.1.1 q.1.2
  let S : Finset ((Fin N × Fin N) × (Fin N × Fin N)) :=
    Finset.univ.filter fun q ↦ 0 < f q
  by_cases hS : S.Nonempty
  · let gap := S.inf' hS f
    have hgap_pos : 0 < gap :=
      (Finset.lt_inf'_iff hS).mpr fun q hq ↦ (Finset.mem_filter.mp hq).2
    refine ⟨gap / 4, by linarith, fun Y hY ↦ ?_⟩
    have hord : ∀ i j k l : Fin N,
        dist (X i) (X j) < dist (X k) (X l) → dist (Y i) (Y j) < dist (Y k) (Y l) := by
      intro i j k l hlt
      have hmem : ((i, j), (k, l)) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_pos.mpr hlt⟩
      have hle : gap ≤ dist (X k) (X l) - dist (X i) (X j) := Finset.inf'_le f hmem
      have hi : dist (Y i) (X i) < gap / 4 := by simpa [dist_eq_norm] using hY i
      have hj : dist (Y j) (X j) < gap / 4 := by simpa [dist_eq_norm] using hY j
      have hk : dist (Y k) (X k) < gap / 4 := by simpa [dist_eq_norm] using hY k
      have hl : dist (Y l) (X l) < gap / 4 := by simpa [dist_eq_norm] using hY l
      have hYij : dist (Y i) (Y j) < dist (X i) (X j) + gap / 2 := by
        linarith [dist_triangle4 (Y i) (X i) (X j) (Y j), dist_comm (X j) (Y j)]
      have hYkl : dist (X k) (X l) - gap / 2 < dist (Y k) (Y l) := by
        linarith [dist_triangle4 (X k) (Y k) (Y l) (X l), dist_comm (X k) (Y k)]
      linarith
    refine ⟨⟨fun i j hij heq ↦ ?_, fun i j k l hij hkl hne hd ↦ ?_⟩, hord⟩
    · have h0 : dist (X i) (X i) < dist (X i) (X j) := by
        simpa [dist_self] using hX.dist_pos hij
      have hY0 := hord i i i j h0
      rw [heq, dist_self] at hY0
      exact lt_irrefl 0 hY0
    · rcases lt_or_gt_of_ne (hX.dist_ne hij hkl hne) with hlt | hgt
      · exact (hord i j k l hlt).ne hd
      · exact (hord k l i j hgt).ne hd.symm
  · refine ⟨1, zero_lt_one, fun Y _ ↦ ?_⟩
    have hempty : ∀ i j k l : Fin N, ¬ dist (X i) (X j) < dist (X k) (X l) := by
      intro i j k l hlt
      exact hS ⟨((i, j), (k, l)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_pos.mpr hlt⟩⟩
    have hno_ne : ∀ i j : Fin N, ¬ i ≠ j := by
      intro i j hij
      exact hempty i i i j (by simpa [dist_self] using hX.dist_pos hij)
    exact ⟨⟨fun i j hij ↦ (hno_ne i j hij).elim, fun i j _ _ hij ↦ (hno_ne i j hij).elim⟩,
      fun i j k l hlt ↦ (hempty i j k l hlt).elim⟩

/-- The set of point clouds in general position is open in `PointCloud N n`. -/
theorem isOpen_isInGeneralPosition (N n : ℕ) :
    IsOpen {X : PointCloud N n | IsInGeneralPosition X} := by
  rw [Metric.isOpen_iff]
  intro X hX
  obtain ⟨δ, hδ, hball⟩ := exists_pos_isInGeneralPosition_and_dist_lt hX
  refine ⟨δ, hδ, fun Y hY ↦ (hball Y fun i ↦ ?_).1⟩
  rw [← dist_eq_norm]
  exact lt_of_le_of_lt (dist_le_pi_dist Y X i) (Metric.mem_ball.mp hY)

/-- Local constancy of the attaching edge of a simplex: whenever strict pairwise distance
inequalities of `X` are preserved by `Y` and `(v, w)` (`v ∈ σ`, `w ∈ σ`) realizes
`vrSimplexWeight X σ` for `X` in general position, `(v, w)` also realizes `vrSimplexWeight Y σ`. -/
theorem vrSimplexWeight_eq_dist_of_order_preserved {N n : ℕ} {X Y : PointCloud N n}
    (hX : IsInGeneralPosition X)
    (hord : ∀ i j k l : Fin N,
      dist (X i) (X j) < dist (X k) (X l) → dist (Y i) (Y j) < dist (Y k) (Y l))
    {σ : Finset (Fin N)} {v w : Fin N} (hv : v ∈ σ) (hw : w ∈ σ)
    (hvw : vrSimplexWeight X σ = dist (X v) (X w)) :
    vrSimplexWeight Y σ = dist (Y v) (Y w) := by
  have hσ : σ.Nonempty := ⟨v, hv⟩
  apply le_antisymm
  · rw [vrSimplexWeight_le_iff hσ]
    intro i hi j hj
    have hleX : dist (X i) (X j) ≤ dist (X v) (X w) := by
      rw [← hvw]
      exact dist_le_vrSimplexWeight X hi hj
    rcases eq_or_lt_of_le hleX with heq | hlt
    · by_cases hij : i = j
      · subst hij; rw [dist_self]; exact dist_nonneg
      · have hvw_ne : v ≠ w := by
          intro h; rw [h, dist_self] at heq
          exact (hX.dist_pos hij).ne' heq
        have hpair_eq : ({i, j} : Finset (Fin N)) = {v, w} := by
          by_contra hne
          exact hX.dist_ne hij hvw_ne hne heq
        have hi_mem : i ∈ ({v, w} : Finset (Fin N)) := hpair_eq ▸ by simp
        have hj_mem : j ∈ ({v, w} : Finset (Fin N)) := hpair_eq ▸ by simp
        rcases Finset.mem_insert.mp hi_mem with rfl | hi' <;>
          rcases Finset.mem_insert.mp hj_mem with rfl | hj'
        · exact (hij rfl).elim
        · rw [Finset.mem_singleton.mp hj']
        · rw [Finset.mem_singleton.mp hi', dist_comm]
        · rw [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj'] at hij
          exact (hij rfl).elim
    · exact (hord i j v w hlt).le
  · exact dist_le_vrSimplexWeight Y hv hw

/-! ### 3. Attaching-Edge Unit Directions and Differentiability of Pairwise Distance -/

/-- Unit direction vector $P_{i,j}(X) = (X_i - X_j) / \|X_i - X_j\|_2 \in \mathbb{R}^n$ along the
oriented edge from vertex `j` to vertex `i`. -/
noncomputable def attachingUnitVec {N n : ℕ} (X : PointCloud N n) (i j : Fin N) :
    EuclideanSpace ℝ (Fin n) :=
  ‖X i - X j‖⁻¹ • (X i - X j)

/-- Definitional unfolding of `attachingUnitVec`. -/
lemma attachingUnitVec_def {N n : ℕ} (X : PointCloud N n) (i j : Fin N) :
    attachingUnitVec X i j = ‖X i - X j‖⁻¹ • (X i - X j) := rfl

/-- Evaluation formula for `attachingUnitVec`. -/
@[simp, grind =]
lemma attachingUnitVec_apply {N n : ℕ} (X : PointCloud N n) (i j : Fin N) :
    attachingUnitVec X i j = ‖X i - X j‖⁻¹ • (X i - X j) := rfl

/-- When `i = j`, `attachingUnitVec X i i` vanishes. -/
lemma attachingUnitVec_self {N n : ℕ} (X : PointCloud N n) (i : Fin N) :
    attachingUnitVec X i i = 0 := by
  simp

/-- Antisymmetry of `attachingUnitVec` under vertex swap: `P_{j,i}(X) = -P_{i,j}(X)`. -/
theorem attachingUnitVec_swap {N n : ℕ} (X : PointCloud N n) (i j : Fin N) :
    attachingUnitVec X j i = -attachingUnitVec X i j := by
  rw [attachingUnitVec_def, attachingUnitVec_def, norm_sub_rev (X j) (X i),
    ← neg_sub (X i) (X j), smul_neg]

/-- Unit-norm property `‖attachingUnitVec X i j‖ = 1` whenever `X i ≠ X j`. -/
theorem norm_attachingUnitVec_eq_one {N n : ℕ} {X : PointCloud N n} {i j : Fin N}
    (hne : X i ≠ X j) :
    ‖attachingUnitVec X i j‖ = 1 := by
  rw [attachingUnitVec_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))]

/-- For `X` in general position and `i ≠ j`, `attachingUnitVec X i j` has unit Euclidean norm. -/
theorem IsInGeneralPosition.norm_attachingUnitVec_eq_one {N n : ℕ} {X : PointCloud N n}
    (hX : IsInGeneralPosition X) {i j : Fin N} (hij : i ≠ j) :
    ‖attachingUnitVec X i j‖ = 1 :=
  Papers.arxiv_2505_00782.norm_attachingUnitVec_eq_one (hX.point_ne hij)

/-- Pairing `attachingUnitVec X i j` with the unperturbed chord `X i - X j` recovers
`dist (X i) (X j)` whenever `X i ≠ X j`. -/
theorem inner_attachingUnitVec_self_sub {N n : ℕ} {X : PointCloud N n} {i j : Fin N}
    (hne : X i ≠ X j) :
    ⟪attachingUnitVec X i j, X i - X j⟫_ℝ = dist (X i) (X j) := by
  have hnorm : ‖X i - X j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [attachingUnitVec_def, real_inner_smul_left, real_inner_self_eq_norm_sq, dist_eq_norm]
  field_simp [hnorm]

/-- Orientation invariance of the directional inner product: swapping `(i, j)` to `(j, i)` leaves
`⟪attachingUnitVec X i j, u i - u j⟫_ℝ` unchanged. -/
theorem inner_attachingUnitVec_sub_swap {N n : ℕ} (X u : PointCloud N n) (i j : Fin N) :
    ⟪attachingUnitVec X j i, u j - u i⟫_ℝ = ⟪attachingUnitVec X i j, u i - u j⟫_ℝ := by
  rw [attachingUnitVec_swap, ← neg_sub (u i) (u j), inner_neg_left, inner_neg_right, neg_neg]

/-- Full point-cloud gradient sensitivity vector in `PointCloud N n` associated to attaching edge
`(i, j)`, placing `attachingUnitVec X i j` at vertex `i`, `-attachingUnitVec X i j` at vertex `j`,
and `0` at all other vertices. -/
noncomputable def attachingEdgeGrad {N n : ℕ} (X : PointCloud N n) (i j : Fin N) :
    PointCloud N n :=
  Pi.single i (attachingUnitVec X i j) - Pi.single j (attachingUnitVec X i j)

/-- Definitional unfolding of `attachingEdgeGrad`. -/
lemma attachingEdgeGrad_def {N n : ℕ} (X : PointCloud N n) (i j : Fin N) :
    attachingEdgeGrad X i j =
      Pi.single i (attachingUnitVec X i j) - Pi.single j (attachingUnitVec X i j) := rfl

/-- Component of `attachingEdgeGrad X i j` at vertex `i` when `i ≠ j`. -/
@[simp]
lemma attachingEdgeGrad_apply_fst {N n : ℕ} (X : PointCloud N n) {i j : Fin N} (hij : i ≠ j) :
    attachingEdgeGrad X i j i = attachingUnitVec X i j := by
  simp [attachingEdgeGrad_def, Pi.single_eq_of_ne hij]

/-- Component of `attachingEdgeGrad X i j` at vertex `j` when `i ≠ j`. -/
@[simp]
lemma attachingEdgeGrad_apply_snd {N n : ℕ} (X : PointCloud N n) {i j : Fin N} (hij : i ≠ j) :
    attachingEdgeGrad X i j j = -attachingUnitVec X i j := by
  simp [attachingEdgeGrad_def, Pi.single_eq_of_ne hij.symm]

/-- Component of `attachingEdgeGrad X i j` vanishes at every vertex `k ∉ {i, j}`. -/
@[simp]
lemma attachingEdgeGrad_apply_of_ne {N n : ℕ} (X : PointCloud N n) {i j k : Fin N}
    (hki : k ≠ i) (hkj : k ≠ j) :
    attachingEdgeGrad X i j k = 0 := by
  simp [attachingEdgeGrad_def, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]

/-- Symmetry of `attachingEdgeGrad` in the unordered edge `{i, j}`. -/
theorem attachingEdgeGrad_swap {N n : ℕ} (X : PointCloud N n) (i j : Fin N) :
    attachingEdgeGrad X j i = attachingEdgeGrad X i j := by
  rw [attachingEdgeGrad_def, attachingEdgeGrad_def, attachingUnitVec_swap, Pi.single_neg,
    Pi.single_neg]
  abel

/-- Pairing `attachingEdgeGrad X i j` with any point-cloud perturbation `u : PointCloud N n` across
all $N$ vertices equals $P_{i,j}(X)^T (u_i - u_j)$. -/
theorem sum_inner_attachingEdgeGrad_eq {N n : ℕ} (X u : PointCloud N n) (i j : Fin N) :
    (∑ k : Fin N, ⟪attachingEdgeGrad X i j k, u k⟫_ℝ) =
      ⟪attachingUnitVec X i j, u i - u j⟫_ℝ := by
  have hsingle : ∀ (a : Fin N) (v : EuclideanSpace ℝ (Fin n)),
      (∑ k : Fin N, ⟪(Pi.single a v : PointCloud N n) k, u k⟫_ℝ) = ⟪v, u a⟫_ℝ := by
    intro a v
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka
      simp [Pi.single_eq_of_ne hka]
    · intro ha
      exact (ha (Finset.mem_univ a)).elim
  simp only [attachingEdgeGrad_def, Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib,
    hsingle, inner_sub_right]

private lemma hasStrictFDerivAt_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : E} (hx : x ≠ 0) :
    HasStrictFDerivAt (fun y : E ↦ ‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x := by
  have hsq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hraw := (hasStrictFDerivAt_norm_sq x).sqrt hsq
  have hfun : (fun y : E ↦ √(‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  have hclm : ((1 / (2 * √(‖x‖ ^ 2))) • (2 • innerSL ℝ x)) = innerSL ℝ (‖x‖⁻¹ • x) := by
    ext v
    simp only [smul_apply, innerSL_apply_apply, Real.sqrt_sq (norm_nonneg x), real_inner_smul_left,
      nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp [hnx]
  rwa [hfun, hclm] at hraw

/-- Continuous linear map giving the Fréchet derivative of `Y ↦ pointCloudDist Y i j` at `X`,
sending perturbation `u` to `⟪attachingUnitVec X i j, u i - u j⟫_ℝ`. -/
noncomputable def pointCloudDistFDeriv {N n : ℕ} (X : PointCloud N n) (i j : Fin N) :
    PointCloud N n →L[ℝ] ℝ :=
  (innerSL ℝ (attachingUnitVec X i j)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) i -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) j)

/-- Definitional unfolding of `pointCloudDistFDeriv`. -/
lemma pointCloudDistFDeriv_def {N n : ℕ} (X : PointCloud N n) (i j : Fin N) :
    pointCloudDistFDeriv X i j =
      (innerSL ℝ (attachingUnitVec X i j)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) i -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) j) :=
  rfl

/-- Evaluation of `pointCloudDistFDeriv X i j` on a point-cloud perturbation `u`. -/
@[simp, grind =]
lemma pointCloudDistFDeriv_apply {N n : ℕ} (X u : PointCloud N n) (i j : Fin N) :
    pointCloudDistFDeriv X i j u = ⟪attachingUnitVec X i j, u i - u j⟫_ℝ := by
  simp only [pointCloudDistFDeriv_def, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply]

/-- Exact strict Fréchet derivative of pairwise Euclidean distance `Y ↦ pointCloudDist Y i j` at
any point cloud `X` with `X i ≠ X j`. -/
theorem hasStrictFDerivAt_pointCloudDist {N n : ℕ} {X : PointCloud N n} {i j : Fin N}
    (hne : X i ≠ X j) :
    HasStrictFDerivAt (fun Y : PointCloud N n ↦ pointCloudDist Y i j)
      (pointCloudDistFDeriv X i j) X := by
  let pi_i : PointCloud N n →L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.proj i
  let pi_j : PointCloud N n →L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.proj j
  have hdiff : HasStrictFDerivAt (fun Y : PointCloud N n ↦ Y i - Y j) (pi_i - pi_j) X :=
    (pi_i.hasStrictFDerivAt (x := X)).sub (pi_j.hasStrictFDerivAt (x := X))
  have hnorm := hasStrictFDerivAt_norm_of_ne_zero (sub_ne_zero.mpr hne)
  simpa only [pointCloudDist_def, dist_eq_norm, pointCloudDistFDeriv_def, attachingUnitVec_def,
    pi_i, pi_j] using hnorm.comp X hdiff

/-- Exact Fréchet derivative of pairwise Euclidean distance `Y ↦ pointCloudDist Y i j` at any point
cloud `X` with `X i ≠ X j`. -/
theorem hasFDerivAt_pointCloudDist {N n : ℕ} {X : PointCloud N n} {i j : Fin N}
    (hne : X i ≠ X j) :
    HasFDerivAt (fun Y : PointCloud N n ↦ pointCloudDist Y i j)
      (pointCloudDistFDeriv X i j) X :=
  (hasStrictFDerivAt_pointCloudDist hne).hasFDerivAt

/-- Sharpness of the distinct-points hypothesis: for $n > 0$, the Euclidean distance map
`p ↦ dist p.1 p.2` on $\mathbb{R}^n \times \mathbb{R}^n$ is not Fréchet differentiable at any
coincident pair `(x, x)`. -/
theorem not_differentiableAt_dist_diag {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    ¬ DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ dist p.1 p.2) (x, x) := by
  intro hdiff
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let γ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun t ↦ (x + t • e₀, x)
  have hγ : DifferentiableAt ℝ γ 0 := by
    refine DifferentiableAt.prodMk ?_ (differentiableAt_const x)
    exact (differentiableAt_const x).add (differentiableAt_id.smul_const e₀)
  have hγ0 : γ 0 = (x, x) := by simp [γ]
  have hcomp : DifferentiableAt ℝ
      ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ dist p.1 p.2) ∘ γ) 0 :=
    (hγ0 ▸ hdiff).comp 0 hγ
  have heq : ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ dist p.1 p.2) ∘ γ) =
      abs := by
    ext t
    simp [γ, dist_eq_norm, norm_smul, he₀]
  exact not_differentiableAt_abs_zero (heq ▸ hcomp)

/-- Sharpness on `PointCloud N n`: for $n > 0$ and `i ≠ j`, if vertices `i` and `j` coincide
(`X i = X j`), then `Y ↦ pointCloudDist Y i j` is not Fréchet differentiable at `X`. -/
theorem not_differentiableAt_pointCloudDist_of_eq {N n : ℕ} (hn : 0 < n) {X : PointCloud N n}
    {i j : Fin N} (hij : i ≠ j) (heq : X i = X j) :
    ¬ DifferentiableAt ℝ (fun Y : PointCloud N n ↦ pointCloudDist Y i j) X := by
  intro hdiff
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let γ : ℝ → PointCloud N n := fun t k ↦ if k = i then X k + t • e₀ else X k
  have hγ : DifferentiableAt ℝ γ 0 := by
    rw [differentiableAt_pi]
    intro k
    by_cases hki : k = i
    · subst hki
      simp only [γ, ↓reduceIte]
      exact (differentiableAt_const (X k)).add (differentiableAt_id.smul_const e₀)
    · simp only [γ, hki, ↓reduceIte]
      exact differentiableAt_const (X k)
  have hγ0 : γ 0 = X := by ext k; simp [γ]
  have hcomp : DifferentiableAt ℝ ((fun Y : PointCloud N n ↦ pointCloudDist Y i j) ∘ γ) 0 :=
    (hγ0 ▸ hdiff).comp 0 hγ
  have hfun : ((fun Y : PointCloud N n ↦ pointCloudDist Y i j) ∘ γ) = abs := by
    ext t
    simp [γ, hij.symm, heq, pointCloudDist_apply, dist_eq_norm, norm_smul, he₀]
  exact not_differentiableAt_abs_zero (hfun ▸ hcomp)

/-! ### 4. Persistence Pair Map, Leygonie–Oudot–Tillmann Derivative, and Chain Rule -/

/-- Attaching-edge vertex indices for a persistence pair in a Vietoris–Rips filtration:
`(vBirth, wBirth)` is the attaching edge of the birth simplex and `(vDeath, wDeath)` is the
attaching edge of the death simplex. -/
@[ext]
structure AttachingPair (N : ℕ) where
  /-- First vertex index of the birth-simplex attaching edge. -/
  vBirth : Fin N
  /-- Second vertex index of the birth-simplex attaching edge. -/
  wBirth : Fin N
  /-- First vertex index of the death-simplex attaching edge. -/
  vDeath : Fin N
  /-- Second vertex index of the death-simplex attaching edge. -/
  wDeath : Fin N
  deriving DecidableEq, Repr

/-- Non-degeneracy of an `AttachingPair`: both the birth attaching edge and the death attaching
edge connect distinct vertex indices. -/
def AttachingPair.HasDistinctVertices {N : ℕ} (p : AttachingPair N) : Prop :=
  p.vBirth ≠ p.wBirth ∧ p.vDeath ≠ p.wDeath

/-- Characterization of `AttachingPair.HasDistinctVertices`. -/
@[simp, grind =]
lemma AttachingPair.hasDistinctVertices_iff {N : ℕ} (p : AttachingPair N) :
    p.HasDistinctVertices ↔ p.vBirth ≠ p.wBirth ∧ p.vDeath ≠ p.wDeath := Iff.rfl

/-- Geometric distinctness of an `AttachingPair` at a point cloud `X`: both the birth attaching
edge and the death attaching edge have non-coincident endpoints in $\mathbb{R}^n$. -/
def AttachingPair.HasDistinctPoints {N n : ℕ} (p : AttachingPair N) (X : PointCloud N n) : Prop :=
  X p.vBirth ≠ X p.wBirth ∧ X p.vDeath ≠ X p.wDeath

/-- Characterization of `AttachingPair.HasDistinctPoints`. -/
@[simp, grind =]
lemma AttachingPair.hasDistinctPoints_iff {N n : ℕ} (p : AttachingPair N) (X : PointCloud N n) :
    p.HasDistinctPoints X ↔ X p.vBirth ≠ X p.wBirth ∧ X p.vDeath ≠ X p.wDeath := Iff.rfl

/-- At a general-position point cloud `X`, every `AttachingPair` with distinct vertex indices has
non-coincident endpoint coordinates. -/
lemma IsInGeneralPosition.hasDistinctPoints {N n : ℕ} {X : PointCloud N n}
    (hX : IsInGeneralPosition X) {p : AttachingPair N} (hp : p.HasDistinctVertices) :
    p.HasDistinctPoints X :=
  ⟨hX.point_ne hp.1, hX.point_ne hp.2⟩

/-- Vietoris–Rips persistence pair map $B(X)$ assigning to a point cloud `X` the $m$-tuple of
birth-death Euclidean edge lengths specified by `pairs : Fin m → AttachingPair N`. -/
noncomputable def vrPersistencePairMap {N n m : ℕ} (pairs : Fin m → AttachingPair N)
    (X : PointCloud N n) : Fin m → ℝ × ℝ :=
  fun k ↦
    (dist (X (pairs k).vBirth) (X (pairs k).wBirth),
     dist (X (pairs k).vDeath) (X (pairs k).wDeath))

/-- Definitional unfolding of `vrPersistencePairMap`. -/
lemma vrPersistencePairMap_def {N n m : ℕ} (pairs : Fin m → AttachingPair N)
    (X : PointCloud N n) :
    vrPersistencePairMap pairs X = fun k ↦
      (dist (X (pairs k).vBirth) (X (pairs k).wBirth),
       dist (X (pairs k).vDeath) (X (pairs k).wDeath)) := rfl

/-- Componentwise evaluation of `vrPersistencePairMap`. -/
@[simp, grind =]
lemma vrPersistencePairMap_apply {N n m : ℕ} (pairs : Fin m → AttachingPair N)
    (X : PointCloud N n) (k : Fin m) :
    vrPersistencePairMap pairs X k =
      (dist (X (pairs k).vBirth) (X (pairs k).wBirth),
       dist (X (pairs k).vDeath) (X (pairs k).wDeath)) := rfl

/-- Directional derivative $d_{P,\tilde{B}} B(u)$ of the Vietoris–Rips persistence map at point
cloud `X` in perturbation direction `u : PointCloud N n`. -/
noncomputable def persistenceDirDeriv {N n m : ℕ} (pairs : Fin m → AttachingPair N)
    (X u : PointCloud N n) : Fin m → ℝ × ℝ :=
  fun k ↦
    (⟪attachingUnitVec X (pairs k).vBirth (pairs k).wBirth,
        u (pairs k).vBirth - u (pairs k).wBirth⟫_ℝ,
     ⟪attachingUnitVec X (pairs k).vDeath (pairs k).wDeath,
        u (pairs k).vDeath - u (pairs k).wDeath⟫_ℝ)

/-- Definitional unfolding of `persistenceDirDeriv`. -/
lemma persistenceDirDeriv_def {N n m : ℕ} (pairs : Fin m → AttachingPair N)
    (X u : PointCloud N n) :
    persistenceDirDeriv pairs X u = fun k ↦
      (⟪attachingUnitVec X (pairs k).vBirth (pairs k).wBirth,
          u (pairs k).vBirth - u (pairs k).wBirth⟫_ℝ,
       ⟪attachingUnitVec X (pairs k).vDeath (pairs k).wDeath,
          u (pairs k).vDeath - u (pairs k).wDeath⟫_ℝ) := rfl

/-- Componentwise evaluation of `persistenceDirDeriv`. -/
@[simp, grind =]
lemma persistenceDirDeriv_apply {N n m : ℕ} (pairs : Fin m → AttachingPair N)
    (X u : PointCloud N n) (k : Fin m) :
    persistenceDirDeriv pairs X u k =
      (⟪attachingUnitVec X (pairs k).vBirth (pairs k).wBirth,
          u (pairs k).vBirth - u (pairs k).wBirth⟫_ℝ,
       ⟪attachingUnitVec X (pairs k).vDeath (pairs k).wDeath,
          u (pairs k).vDeath - u (pairs k).wDeath⟫_ℝ) := rfl

/-- Full point-cloud inner-product presentation of `persistenceDirDeriv`: each coordinate equals the
sum over all $N$ vertices of the inner product with `attachingEdgeGrad`. -/
theorem persistenceDirDeriv_eq_sum_attachingEdgeGrad {N n m : ℕ} (pairs : Fin m → AttachingPair N)
    (X u : PointCloud N n) (k : Fin m) :
    persistenceDirDeriv pairs X u k =
      (∑ i : Fin N, ⟪attachingEdgeGrad X (pairs k).vBirth (pairs k).wBirth i, u i⟫_ℝ,
       ∑ i : Fin N, ⟪attachingEdgeGrad X (pairs k).vDeath (pairs k).wDeath i, u i⟫_ℝ) := by
  rw [persistenceDirDeriv_apply, sum_inner_attachingEdgeGrad_eq, sum_inner_attachingEdgeGrad_eq]

/-- `persistenceDirDeriv` vanishes on the zero perturbation. -/
@[simp]
lemma persistenceDirDeriv_zero {N n m : ℕ} (pairs : Fin m → AttachingPair N) (X : PointCloud N n) :
    persistenceDirDeriv pairs X 0 = 0 := by
  ext k <;> simp

/-- Additivity of `persistenceDirDeriv` in the perturbation vector `u`. -/
theorem persistenceDirDeriv_add {N n m : ℕ} (pairs : Fin m → AttachingPair N)
    (X u₁ u₂ : PointCloud N n) :
    persistenceDirDeriv pairs X (u₁ + u₂) =
      persistenceDirDeriv pairs X u₁ + persistenceDirDeriv pairs X u₂ := by
  ext k <;> simp only [persistenceDirDeriv_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  · rw [show (u₁ (pairs k).vBirth + u₂ (pairs k).vBirth) -
        (u₁ (pairs k).wBirth + u₂ (pairs k).wBirth) =
        (u₁ (pairs k).vBirth - u₁ (pairs k).wBirth) +
        (u₂ (pairs k).vBirth - u₂ (pairs k).wBirth) by abel, inner_add_right]
  · rw [show (u₁ (pairs k).vDeath + u₂ (pairs k).vDeath) -
        (u₁ (pairs k).wDeath + u₂ (pairs k).wDeath) =
        (u₁ (pairs k).vDeath - u₁ (pairs k).wDeath) +
        (u₂ (pairs k).vDeath - u₂ (pairs k).wDeath) by abel, inner_add_right]

/-- Homogeneity of `persistenceDirDeriv` under real scalar multiplication on `u`. -/
theorem persistenceDirDeriv_smul {N n m : ℕ} (pairs : Fin m → AttachingPair N)
    (X : PointCloud N n) (c : ℝ) (u : PointCloud N n) :
    persistenceDirDeriv pairs X (c • u) = c • persistenceDirDeriv pairs X u := by
  ext k <;> simp [persistenceDirDeriv_apply, ← smul_sub, real_inner_smul_right]

/-- Radial Euler identity: evaluating `persistenceDirDeriv pairs X` along radial expansion `u = X`
recovers `vrPersistencePairMap pairs X` whenever all attaching edges have distinct endpoints. -/
theorem persistenceDirDeriv_self {N n m : ℕ} {pairs : Fin m → AttachingPair N}
    {X : PointCloud N n} (h : ∀ k, (pairs k).HasDistinctPoints X) :
    persistenceDirDeriv pairs X X = vrPersistencePairMap pairs X := by
  ext k
  · rw [persistenceDirDeriv_apply, vrPersistencePairMap_apply,
      inner_attachingUnitVec_self_sub (h k).1]
  · rw [persistenceDirDeriv_apply, vrPersistencePairMap_apply,
      inner_attachingUnitVec_self_sub (h k).2]

/-- Bundled continuous linear Fréchet derivative operator
`dB_X : PointCloud N n →L[ℝ] (Fin m → ℝ × ℝ)` of `vrPersistencePairMap pairs` at `X`. -/
noncomputable def vrPersistenceFDeriv {N n m : ℕ} (pairs : Fin m → AttachingPair N)
    (X : PointCloud N n) : PointCloud N n →L[ℝ] (Fin m → ℝ × ℝ) :=
  ContinuousLinearMap.pi fun k ↦
    (pointCloudDistFDeriv X (pairs k).vBirth (pairs k).wBirth).prod
      (pointCloudDistFDeriv X (pairs k).vDeath (pairs k).wDeath)

/-- Definitional unfolding of `vrPersistenceFDeriv`. -/
lemma vrPersistenceFDeriv_def {N n m : ℕ} (pairs : Fin m → AttachingPair N)
    (X : PointCloud N n) :
    vrPersistenceFDeriv pairs X =
      ContinuousLinearMap.pi fun k ↦
        (pointCloudDistFDeriv X (pairs k).vBirth (pairs k).wBirth).prod
          (pointCloudDistFDeriv X (pairs k).vDeath (pairs k).wDeath) := rfl

/-- Applying `vrPersistenceFDeriv pairs X` to perturbation `u` yields `persistenceDirDeriv`. -/
@[simp, grind =]
theorem vrPersistenceFDeriv_apply {N n m : ℕ} (pairs : Fin m → AttachingPair N)
    (X u : PointCloud N n) :
    vrPersistenceFDeriv pairs X u = persistenceDirDeriv pairs X u := by
  ext k <;> simp [vrPersistenceFDeriv_def]

/-- Exact Fréchet differentiability of `vrPersistencePairMap pairs` at any point cloud `X` where
each attaching edge has non-coincident endpoints. -/
theorem hasFDerivAt_vrPersistencePairMap {N n m : ℕ} {pairs : Fin m → AttachingPair N}
    {X : PointCloud N n} (h : ∀ k, (pairs k).HasDistinctPoints X) :
    HasFDerivAt (vrPersistencePairMap pairs) (vrPersistenceFDeriv pairs X) X := by
  rw [vrPersistenceFDeriv_def, hasFDerivAt_pi]
  intro k
  exact (hasFDerivAt_pointCloudDist (h k).1).prodMk (hasFDerivAt_pointCloudDist (h k).2)

/-- Exact Fréchet differentiability of `vrPersistencePairMap pairs` at any general-position point
cloud `X` for non-degenerate attaching pairs (`HasDistinctVertices`). -/
theorem IsInGeneralPosition.hasFDerivAt_vrPersistencePairMap {N n m : ℕ} {X : PointCloud N n}
    (hX : IsInGeneralPosition X) {pairs : Fin m → AttachingPair N}
    (hp : ∀ k, (pairs k).HasDistinctVertices) :
    HasFDerivAt (vrPersistencePairMap pairs) (vrPersistenceFDeriv pairs X) X :=
  Papers.arxiv_2505_00782.hasFDerivAt_vrPersistencePairMap fun k ↦ hX.hasDistinctPoints (hp k)

/-- On a general-position point cloud `X`, if `(σ k, τ k)` are birth-death simplex pairs whose
maximum-diameter attaching edges at `X` are given by `pairs k`, then the true combinatorial simplex
diameter map `Y ↦ fun k ↦ (vrSimplexWeight Y (σ k), vrSimplexWeight Y (τ k))` agrees locally with
`vrPersistencePairMap pairs` and has Fréchet derivative `vrPersistenceFDeriv pairs X` at `X`. -/
theorem IsInGeneralPosition.hasFDerivAt_vrSimplexWeight_pairs {N n m : ℕ} {X : PointCloud N n}
    (hX : IsInGeneralPosition X) {σ τ : Fin m → Finset (Fin N)} {pairs : Fin m → AttachingPair N}
    (hp : ∀ k, (pairs k).HasDistinctVertices)
    (hmemB : ∀ k, (pairs k).vBirth ∈ σ k ∧ (pairs k).wBirth ∈ σ k)
    (hmemD : ∀ k, (pairs k).vDeath ∈ τ k ∧ (pairs k).wDeath ∈ τ k)
    (hwB : ∀ k, vrSimplexWeight X (σ k) = dist (X (pairs k).vBirth) (X (pairs k).wBirth))
    (hwD : ∀ k, vrSimplexWeight X (τ k) = dist (X (pairs k).vDeath) (X (pairs k).wDeath)) :
    HasFDerivAt (fun Y : PointCloud N n ↦
      fun k : Fin m ↦ (vrSimplexWeight Y (σ k), vrSimplexWeight Y (τ k)))
      (vrPersistenceFDeriv pairs X) X := by
  obtain ⟨δ, hδ, hball⟩ := exists_pos_isInGeneralPosition_and_dist_lt hX
  refine (hX.hasFDerivAt_vrPersistencePairMap hp).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds X hδ] with Y hY
  have hord := (hball Y fun i ↦ by
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt (dist_le_pi_dist Y X i) (Metric.mem_ball.mp hY)).2
  ext k
  · exact vrSimplexWeight_eq_dist_of_order_preserved hX hord (hmemB k).1 (hmemB k).2 (hwB k)
  · exact vrSimplexWeight_eq_dist_of_order_preserved hX hord (hmemD k).1 (hmemD k).2 (hwD k)

/-- **Persistence Optimization Chain Rule**: for any real-valued persistence objective
`V : (Fin m → ℝ × ℝ) → ℝ` Fréchet differentiable at `vrPersistencePairMap pairs X`, the composite
objective `V ∘ vrPersistencePairMap pairs` is Fréchet differentiable at `X` with derivative
`V'.comp (vrPersistenceFDeriv pairs X)`. -/
theorem hasFDerivAt_comp_vrPersistencePairMap {N n m : ℕ} {pairs : Fin m → AttachingPair N}
    {X : PointCloud N n} (hB : ∀ k, (pairs k).HasDistinctPoints X)
    {V : (Fin m → ℝ × ℝ) → ℝ} {V' : (Fin m → ℝ × ℝ) →L[ℝ] ℝ}
    (hV : HasFDerivAt V V' (vrPersistencePairMap pairs X)) :
    HasFDerivAt (V ∘ vrPersistencePairMap pairs) (V'.comp (vrPersistenceFDeriv pairs X)) X :=
  hV.comp X (hasFDerivAt_vrPersistencePairMap hB)

/-- Specialization of `hasFDerivAt_comp_vrPersistencePairMap` to general-position point clouds. -/
theorem IsInGeneralPosition.hasFDerivAt_comp_vrPersistencePairMap {N n m : ℕ} {X : PointCloud N n}
    (hX : IsInGeneralPosition X) {pairs : Fin m → AttachingPair N}
    (hp : ∀ k, (pairs k).HasDistinctVertices)
    {V : (Fin m → ℝ × ℝ) → ℝ} {V' : (Fin m → ℝ × ℝ) →L[ℝ] ℝ}
    (hV : HasFDerivAt V V' (vrPersistencePairMap pairs X)) :
    HasFDerivAt (V ∘ vrPersistencePairMap pairs) (V'.comp (vrPersistenceFDeriv pairs X)) X :=
  hV.comp X (hX.hasFDerivAt_vrPersistencePairMap hp)

/-- Explicit backpropagated point-cloud gradient vector $\nabla_X (V \circ B)(X) \in
\mathrm{PointCloud}\,N\,n$ assembling the attaching-edge sensitivities weighted by birth and death
partials of `V'`. -/
noncomputable def persistenceObjectiveGrad {N n m : ℕ} (pairs : Fin m → AttachingPair N)
    (V' : (Fin m → ℝ × ℝ) →L[ℝ] ℝ) (X : PointCloud N n) : PointCloud N n :=
  ∑ k : Fin m,
    (V' (Pi.single k (1, 0)) • attachingEdgeGrad X (pairs k).vBirth (pairs k).wBirth +
     V' (Pi.single k (0, 1)) • attachingEdgeGrad X (pairs k).vDeath (pairs k).wDeath)

/-- Definitional unfolding of `persistenceObjectiveGrad`. -/
lemma persistenceObjectiveGrad_def {N n m : ℕ} (pairs : Fin m → AttachingPair N)
    (V' : (Fin m → ℝ × ℝ) →L[ℝ] ℝ) (X : PointCloud N n) :
    persistenceObjectiveGrad pairs V' X =
      ∑ k : Fin m,
        (V' (Pi.single k (1, 0)) • attachingEdgeGrad X (pairs k).vBirth (pairs k).wBirth +
         V' (Pi.single k (0, 1)) • attachingEdgeGrad X (pairs k).vDeath (pairs k).wDeath) := rfl

/-- Riesz representation identity for `persistenceObjectiveGrad`: the vertexwise Euclidean inner
product with `persistenceObjectiveGrad pairs V' X` equals `(V'.comp (vrPersistenceFDeriv pairs X))`
on every perturbation `u : PointCloud N n`. -/
theorem sum_inner_persistenceObjectiveGrad_eq {N n m : ℕ} (pairs : Fin m → AttachingPair N)
    (V' : (Fin m → ℝ × ℝ) →L[ℝ] ℝ) (X u : PointCloud N n) :
    (∑ i : Fin N, ⟪persistenceObjectiveGrad pairs V' X i, u i⟫_ℝ) =
      (V'.comp (vrPersistenceFDeriv pairs X)) u := by
  have hbasis : ∀ y : Fin m → ℝ × ℝ,
      y = ∑ k : Fin m, ((y k).1 • (Pi.single k ((1 : ℝ), (0 : ℝ)) : Fin m → ℝ × ℝ) +
        (y k).2 • (Pi.single k ((0 : ℝ), (1 : ℝ)) : Fin m → ℝ × ℝ)) := by
    intro y
    ext j
    · rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hsum : (∑ i : Fin N, ⟪persistenceObjectiveGrad pairs V' X i, u i⟫_ℝ) =
      ∑ k : Fin m,
        (V' (Pi.single k (1, 0)) *
          (∑ i : Fin N, ⟪attachingEdgeGrad X (pairs k).vBirth (pairs k).wBirth i, u i⟫_ℝ) +
         V' (Pi.single k (0, 1)) *
          (∑ i : Fin N, ⟪attachingEdgeGrad X (pairs k).vDeath (pairs k).wDeath i, u i⟫_ℝ)) := by
    simp only [persistenceObjectiveGrad_def, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      sum_inner, inner_add_left, real_inner_smul_left]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum]
  simp only [sum_inner_attachingEdgeGrad_eq, ContinuousLinearMap.comp_apply,
    vrPersistenceFDeriv_apply]
  conv_rhs => rw [hbasis (persistenceDirDeriv pairs X u)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, persistenceDirDeriv_apply]
  ring

/-- **Single-Step Gradient-Descent Decrease**: whenever `persistenceObjectiveGrad pairs V' X ≠ 0`,
there exists a positive step threshold `η₀ > 0` such that every learning rate `0 < η < η₀` strictly
decreases `V (vrPersistencePairMap pairs (X - η • persistenceObjectiveGrad pairs V' X))`. -/
theorem exists_pos_strict_decrease_gradient_step {N n m : ℕ} {pairs : Fin m → AttachingPair N}
    {X : PointCloud N n} (hB : ∀ k, (pairs k).HasDistinctPoints X)
    {V : (Fin m → ℝ × ℝ) → ℝ} {V' : (Fin m → ℝ × ℝ) →L[ℝ] ℝ}
    (hV : HasFDerivAt V V' (vrPersistencePairMap pairs X))
    (hG : persistenceObjectiveGrad pairs V' X ≠ 0) :
    ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η < η₀ →
      V (vrPersistencePairMap pairs (X - η • persistenceObjectiveGrad pairs V' X)) <
        V (vrPersistencePairMap pairs X) := by
  let G := persistenceObjectiveGrad pairs V' X
  let c : ℝ := ∑ i : Fin N, ‖G i‖ ^ 2
  have hc_pos : 0 < c := by
    have hex : ∃ i : Fin N, G i ≠ 0 := by
      by_contra hall; push Not at hall; exact hG (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi₀) 2) ?_
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖G i‖) (Finset.mem_univ i₀)
  have hFG : (V'.comp (vrPersistenceFDeriv pairs X)) G = c := by
    rw [← sum_inner_persistenceObjectiveGrad_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact real_inner_self_eq_norm_sq (G i)
  let γ : ℝ → PointCloud N n := fun η ↦ X - η • G
  have hγ : HasFDerivAt γ (-ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) G) 0 := by
    have hlin : HasFDerivAt (fun η : ℝ ↦ η • G)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) G) 0 :=
      (hasFDerivAt_id (0 : ℝ)).smul_const G
    simpa [γ, zero_sub] using (hasFDerivAt_const X (0 : ℝ)).sub hlin
  have hVB : HasFDerivAt (V ∘ vrPersistencePairMap pairs)
      (V'.comp (vrPersistenceFDeriv pairs X)) (γ 0) := by
    simpa [γ] using hasFDerivAt_comp_vrPersistencePairMap hB hV
  have hcomp : HasDerivAt ((V ∘ vrPersistencePairMap pairs) ∘ γ) (-c) 0 := by
    have hd := (hVB.comp 0 hγ).hasDerivAt
    simpa [ContinuousLinearMap.comp_apply, map_neg, hFG] using hd
  have ho := hcomp.isLittleO.def (half_pos hc_pos)
  obtain ⟨η₀, hη₀, hball⟩ := Metric.eventually_nhds_iff.mp ho
  refine ⟨η₀, hη₀, fun η hη_pos hη_lt ↦ ?_⟩
  have hdist : dist η 0 < η₀ := by simpa [Real.dist_eq, abs_of_pos hη_pos] using hη_lt
  have hbound := hball hdist
  simp only [Function.comp_apply, γ, zero_smul, sub_zero, smul_eq_mul, mul_neg,
    Real.norm_eq_abs, abs_of_pos hη_pos] at hbound
  have hle := (abs_le.mp hbound).2
  have hc_eta : 0 < (c / 2) * η := mul_pos (half_pos hc_pos) hη_pos
  linarith

/-! ### 5. Planar 1D Loop Optimization Benchmarks (Rectangle and General-Position Quad) -/

/-- Four-vertex planar rectangle `(0, 0), (a, 0), (a, b), (0, b)` in `PointCloud 4 2`. -/
noncomputable def rectCloud (a b : ℝ) : PointCloud 4 2 :=
  ![!₂[(0 : ℝ), 0], !₂[a, 0], !₂[a, b], !₂[(0 : ℝ), b]]

/-- Attaching-edge pair for a four-vertex planar loop born at edge `(1, 2)` and filled in by
diagonal `(0, 2)`. -/
def rectLoopAttachingPair : AttachingPair 4 where
  vBirth := 1
  wBirth := 2
  vDeath := 0
  wDeath := 2

private lemma mem_vrSublevelComplex_pair_iff {N n : ℕ} {X : PointCloud N n} {c : ℝ}
    (i j : Fin N) :
    {i, j} ∈ vrSublevelComplex X c ↔ dist (X i) (X j) ≤ c := by
  rw [vrSublevelComplex_def, PreAbstractSimplicialComplex.mem_weightSublevel_iff]
  change (({i, j} : Finset (Fin N)).Nonempty ∧ vrSimplexWeight X {i, j} ≤ c) ↔ _
  simp [vrSimplexWeight_pair]

/-- For `0 < a`, `0 < b`, and `a ≤ b`, `rectCloud a b` yields exact 1D loop birth-death pair
`(b, √(a ^ 2 + b ^ 2))` realized by birth 1-simplex `{1, 2}` and death 2-simplex `{0, 1, 2}`, with
all four cycle edges `{0, 1}, {1, 2}, {2, 3}, {3, 0}` present and both diagonals `{0, 2}, {1, 3}`
absent in `vrSublevelComplex (rectCloud a b) b`, and strictly positive persistence lifespan
`√(a ^ 2 + b ^ 2) - b > 0`. -/
theorem rectCloud_persistencePair_and_lifespan_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) :
    vrPersistencePairMap (fun _ : Fin 1 ↦ rectLoopAttachingPair) (rectCloud a b) 0 =
        (b, √(a ^ 2 + b ^ 2)) ∧
      vrSimplexWeight (rectCloud a b) {1, 2} = b ∧
      vrSimplexWeight (rectCloud a b) {0, 1, 2} = √(a ^ 2 + b ^ 2) ∧
      {0, 1} ∈ vrSublevelComplex (rectCloud a b) b ∧
      {1, 2} ∈ vrSublevelComplex (rectCloud a b) b ∧
      {2, 3} ∈ vrSublevelComplex (rectCloud a b) b ∧
      {3, 0} ∈ vrSublevelComplex (rectCloud a b) b ∧
      {0, 2} ∉ vrSublevelComplex (rectCloud a b) b ∧
      {1, 3} ∉ vrSublevelComplex (rectCloud a b) b ∧
      0 < AlgebraicTopology.persistenceLifespan
        (vrPersistencePairMap (fun _ : Fin 1 ↦ rectLoopAttachingPair) (rectCloud a b) 0) := by
  have hdist_eq : ∀ (i j : Fin 4) {c : ℝ}, 0 ≤ c →
      dist (rectCloud a b i) (rectCloud a b j) ^ 2 = c ^ 2 →
      dist (rectCloud a b i) (rectCloud a b j) = c := fun i j _ hc hsq ↦ by
    nlinarith [dist_nonneg (x := rectCloud a b i) (y := rectCloud a b j)]
  have h01 : dist (rectCloud a b 0) (rectCloud a b 1) = a := hdist_eq 0 1 ha.le
    (by simp [rectCloud, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq])
  have h12 : dist (rectCloud a b 1) (rectCloud a b 2) = b := hdist_eq 1 2 hb.le
    (by simp [rectCloud, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq])
  have h23 : dist (rectCloud a b 2) (rectCloud a b 3) = a := hdist_eq 2 3 ha.le
    (by simp [rectCloud, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq])
  have h30 : dist (rectCloud a b 3) (rectCloud a b 0) = b := hdist_eq 3 0 hb.le
    (by simp [rectCloud, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq])
  have h02 : dist (rectCloud a b 0) (rectCloud a b 2) = √(a ^ 2 + b ^ 2) := by
    rw [EuclideanSpace.dist_eq]; simp [rectCloud, Fin.sum_univ_two, Real.dist_eq]
  have h13 : dist (rectCloud a b 1) (rectCloud a b 3) = √(a ^ 2 + b ^ 2) := by
    rw [EuclideanSpace.dist_eq]; simp [rectCloud, Fin.sum_univ_two, Real.dist_eq]
  have ha_le : a ≤ √(a ^ 2 + b ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg b])
  have hlt : b < √(a ^ 2 + b ^ 2) := (Real.lt_sqrt hb.le).mpr (by nlinarith [sq_pos_of_pos ha])
  have hw012 : vrSimplexWeight (rectCloud a b) {0, 1, 2} = √(a ^ 2 + b ^ 2) := by
    refine le_antisymm ((vrSimplexWeight_le_iff ⟨0, by simp⟩).mpr fun i hi j hj ↦ ?_)
      (h02 ▸ dist_le_vrSimplexWeight (rectCloud a b) (by simp) (by simp))
    fin_cases i <;> fin_cases j <;> simp at hi hj
    · rw [dist_self]; positivity
    · exact h01.trans_le ha_le
    · exact h02.le
    · rw [dist_comm]; exact h01.trans_le ha_le
    · rw [dist_self]; positivity
    · exact h12.trans_le hlt.le
    · rw [dist_comm]; exact h02.le
    · rw [dist_comm]; exact h12.trans_le hlt.le
    · rw [dist_self]; positivity
  refine ⟨by simp [vrPersistencePairMap_apply, rectLoopAttachingPair, h12, h02],
    by rw [vrSimplexWeight_pair, h12], hw012,
    (mem_vrSublevelComplex_pair_iff 0 1).mpr (h01.trans_le hab),
    (mem_vrSublevelComplex_pair_iff 1 2).mpr h12.le,
    (mem_vrSublevelComplex_pair_iff 2 3).mpr (h23.trans_le hab),
    (mem_vrSublevelComplex_pair_iff 3 0).mpr h30.le,
    mt (mem_vrSublevelComplex_pair_iff 0 2).mp (not_le.mpr (h02 ▸ hlt)),
    mt (mem_vrSublevelComplex_pair_iff 1 3).mp (not_le.mpr (h13 ▸ hlt)), ?_⟩
  simp [vrPersistencePairMap_apply, rectLoopAttachingPair, h12, h02,
    AlgebraicTopology.persistenceLifespan_apply]
  linarith

/-- Non-degenerate four-vertex planar quadrilateral `(0, 0), (10, 0), (10, 11), (1, 12)` in
`PointCloud 4 2` whose six pairwise squared distances are `82, 100, 121, 145, 221, 225`. -/
noncomputable def generalPositionQuad : PointCloud 4 2 :=
  ![!₂[(0 : ℝ), 0], !₂[(10 : ℝ), 0], !₂[(10 : ℝ), 11], !₂[(1 : ℝ), 12]]

/-- Attaching-edge pair `(vBirth, wBirth) = (0, 3)` (longest cycle edge `√145`) and
`(vDeath, wDeath) = (0, 2)` (shorter diagonal `√221`) for `generalPositionQuad`. -/
def quadLoopAttachingPair : AttachingPair 4 where
  vBirth := 0
  wBirth := 3
  vDeath := 0
  wDeath := 2

private def quadDistSqNat : Fin 4 → Fin 4 → ℕ
  | 0, 0 => 0
  | 0, 1 => 100
  | 0, 2 => 221
  | 0, 3 => 145
  | 1, 0 => 100
  | 1, 1 => 0
  | 1, 2 => 121
  | 1, 3 => 225
  | 2, 0 => 221
  | 2, 1 => 121
  | 2, 2 => 0
  | 2, 3 => 82
  | 3, 0 => 145
  | 3, 1 => 225
  | 3, 2 => 82
  | 3, 3 => 0

private lemma dist_sq_generalPositionQuad (i j : Fin 4) :
    dist (generalPositionQuad i) (generalPositionQuad j) ^ 2 = (quadDistSqNat i j : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    simp [generalPositionQuad, quadDistSqNat, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
      Real.dist_eq] <;>
    norm_num

/-- `generalPositionQuad` satisfies `IsInGeneralPosition`. -/
theorem isInGeneralPosition_generalPositionQuad : IsInGeneralPosition generalPositionQuad :=
  isInGeneralPosition_of_nat_dist_sq quadDistSqNat dist_sq_generalPositionQuad
    (by decide) (by decide)

/-- Linear objective functional `D ↦ -persistenceLifespan (D 0) = (D 0).1 - (D 0).2` minimizing
negative 1D loop persistence (maximizing 1D loop lifespan). -/
noncomputable def negSingleLifespanCLM : (Fin 1 → ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.proj 0)

/-- Evaluation of `negSingleLifespanCLM` as `-AlgebraicTopology.persistenceLifespan (D 0)`. -/
@[simp, grind =]
lemma negSingleLifespanCLM_apply (D : Fin 1 → ℝ × ℝ) :
    negSingleLifespanCLM D = -AlgebraicTopology.persistenceLifespan (D 0) := by
  simp [negSingleLifespanCLM, AlgebraicTopology.persistenceLifespan_apply]

/-- Joint non-vacuity and optimization benchmark on `generalPositionQuad`: `generalPositionQuad` is
in general position, its 1D loop birth-death pair `(√145, √221)` has strictly positive lifespan,
and taking a small gradient-descent step on the negative-lifespan objective strictly increases the
1D loop persistence lifespan. -/
theorem generalPositionQuad_loop_lifespan_strict_increase :
    IsInGeneralPosition generalPositionQuad ∧
      0 < AlgebraicTopology.persistenceLifespan
        (vrPersistencePairMap (fun _ : Fin 1 ↦ quadLoopAttachingPair) generalPositionQuad 0) ∧
      ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η < η₀ →
        AlgebraicTopology.persistenceLifespan
          (vrPersistencePairMap (fun _ : Fin 1 ↦ quadLoopAttachingPair) generalPositionQuad 0) <
        AlgebraicTopology.persistenceLifespan
          (vrPersistencePairMap (fun _ : Fin 1 ↦ quadLoopAttachingPair)
            (generalPositionQuad -
              η • persistenceObjectiveGrad (fun _ : Fin 1 ↦ quadLoopAttachingPair)
                negSingleLifespanCLM generalPositionQuad) 0) := by
  let pairs : Fin 1 → AttachingPair 4 := fun _ ↦ quadLoopAttachingPair
  have hgp := isInGeneralPosition_generalPositionQuad
  have hp : ∀ k, (pairs k).HasDistinctVertices := fun _ ↦ ⟨by decide, by decide⟩
  have hlife_pos : 0 < AlgebraicTopology.persistenceLifespan
      (vrPersistencePairMap pairs generalPositionQuad 0) := by
    have hb2 : dist (generalPositionQuad 0) (generalPositionQuad 3) ^ 2 = 145 := by
      rw [dist_sq_generalPositionQuad]; norm_num [quadDistSqNat]
    have hd2 : dist (generalPositionQuad 0) (generalPositionQuad 2) ^ 2 = 221 := by
      rw [dist_sq_generalPositionQuad]; norm_num [quadDistSqNat]
    have hlt : dist (generalPositionQuad 0) (generalPositionQuad 3) <
        dist (generalPositionQuad 0) (generalPositionQuad 2) := by
      nlinarith [dist_nonneg (x := generalPositionQuad 0) (y := generalPositionQuad 3),
        dist_nonneg (x := generalPositionQuad 0) (y := generalPositionQuad 2)]
    simpa [pairs, quadLoopAttachingPair, vrPersistencePairMap_apply,
      AlgebraicTopology.persistenceLifespan_apply] using hlt
  have hG_ne : persistenceObjectiveGrad pairs negSingleLifespanCLM generalPositionQuad ≠ 0 := by
    intro hG0
    have hrad : (negSingleLifespanCLM.comp (vrPersistenceFDeriv pairs generalPositionQuad))
        generalPositionQuad =
        -AlgebraicTopology.persistenceLifespan
          (vrPersistencePairMap pairs generalPositionQuad 0) := by
      rw [ContinuousLinearMap.comp_apply, vrPersistenceFDeriv_apply,
        persistenceDirDeriv_self (fun k ↦ hgp.hasDistinctPoints (hp k)),
        negSingleLifespanCLM_apply]
    have hzero : (negSingleLifespanCLM.comp (vrPersistenceFDeriv pairs generalPositionQuad))
        generalPositionQuad = 0 := by
      rw [← sum_inner_persistenceObjectiveGrad_eq, hG0]
      simp
    linarith
  obtain ⟨η₀, hη₀, hstep⟩ := exists_pos_strict_decrease_gradient_step
    (fun k ↦ hgp.hasDistinctPoints (hp k)) negSingleLifespanCLM.hasFDerivAt hG_ne
  refine ⟨hgp, hlife_pos, η₀, hη₀, fun η hη1 hη2 ↦ ?_⟩
  have hdec := hstep η hη1 hη2
  simp only [negSingleLifespanCLM_apply, neg_lt_neg_iff] at hdec
  exact hdec

end Papers.arxiv_2505_00782
