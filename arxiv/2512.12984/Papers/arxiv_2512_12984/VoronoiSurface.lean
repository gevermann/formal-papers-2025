module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiayin Lu, Ying Jiang, Yumeng He, Yin Yang,
   Chenfanfu Jiang, "VoroLight: Learning Voronoi Surface Meshes via Sphere Intersection",
   arXiv:2512.12984 (v1), https://arxiv.org/abs/2512.12984. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Discrete.VoronoiVertex.Basic
public import PaperLib.Geometry.Discrete.VoronoiVertex.SurfacePreservation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Stage I of VoroLight: Initial Differentiable Voronoi Surface

This module formalizes the mathematical foundations of Stage I of *VoroLight* (initial polygon
surface construction and optimization) on canonical Euclidean spaces `EuclideanSpace ℝ (Fin 3)` and
`EuclideanSpace ℝ (Fin 2)`:

- **Voxel grid spacing and boundary-reflection sampling**: uniform voxel edge length
  $h_0 = L_{\max} / n_{\mathrm{init}}$, Gaussian-smoothed unit-normal regularization
  $\bm{n}(\bm{x}) = \nabla (G_\sigma * d)(\bm{x}) /
  (\|\nabla (G_\sigma * d)(\bm{x})\| + \varepsilon)$
  with small-$\varepsilon$ convergence to the unit normal, and inward generator reflection
  $\bm{g}_{\mathrm{in}} = \bm{g}_{\mathrm{ext}} - 2 \delta \bm{n}(\bm{g}_{\mathrm{ext}})$ whose
  perpendicular bisector hyperplane passes through the boundary footpoint
  $\bm{x}_b = \bm{g}_{\mathrm{ext}} - \delta \bm{n}(\bm{g}_{\mathrm{ext}})$ with normal
  $\bm{n}(\bm{g}_{\mathrm{ext}})$.
- **Stage I differentiable Voronoi vertex formula**: closed-form linear system
  $\bm{v}_c = \frac{1}{2} A^{-1} \bm{b}$ for four generators in $\mathbb{R}^3$, nonsingularity
  equivalence with affine independence / non-coplanarity, uniqueness, circumcenter and closed
  Voronoi cell coincidences, $C^\infty$ smoothness on the non-degenerate open locus
  $\{\det A \neq 0\}$, and the exact implicit-differentiation Jacobian linear system along smooth
  generator trajectories.
- **Bipartite Voronoi surface extraction and adaptive remeshing**: the separating Voronoi
  interface `Metric.voronoiInterface GIn GExt` between interior and exterior generators, inclusion
  in the union of pairwise perpendicular bisector hyperplanes, and the $\ell_\infty$-displacement
  remeshing criterion $\max_i \|\bm{x}_i^{(t)} - \bm{x}_i^{(t_{\mathrm{last}})}\| > 0.1 h_0$.
- **2D and 3D stability vs. cospherical degeneracy**: generic degree-3 vertices for 3 non-collinear
  generators in $\mathbb{R}^2$ vs. overdetermined 4-generator cocircular degeneracy, generic
  degree-4 vertices for 4 non-coplanar generators in $\mathbb{R}^3$ vs. overdetermined
  5-generator cospherical degeneracy, together with explicit 2D and 3D stable and cospherical
  configurations.

## Main declarations

- `Papers.arxiv_2512_12984.voxelGridSpacing`, `Papers.arxiv_2512_12984.voxelGridSpacing_pos`
- `Papers.arxiv_2512_12984.smoothedNormal`, `Papers.arxiv_2512_12984.norm_smoothedNormal_eq`,
  `Papers.arxiv_2512_12984.norm_smoothedNormal_lt_one`,
  `Papers.arxiv_2512_12984.tendsto_smoothedNormal_zero`
- `Papers.arxiv_2512_12984.reflectGenerator`,
  `Papers.arxiv_2512_12984.midpoint_reflectGenerator`,
  `Papers.arxiv_2512_12984.reflectGenerator_involutive`,
  `Papers.arxiv_2512_12984.bisector_reflectGenerator_iff`,
  `Papers.arxiv_2512_12984.bisector_reflectGenerator_eq_iff`
- `Papers.arxiv_2512_12984.voroVertexMatrix`, `Papers.arxiv_2512_12984.voroVertexRhs`,
  `Papers.arxiv_2512_12984.voroVertex3D`, `Papers.arxiv_2512_12984.voroVertex3D_eq_iff`,
  `Papers.arxiv_2512_12984.voroVertex3D_nonsingular_iff_affineIndependent`,
  `Papers.arxiv_2512_12984.existsUnique_equidistant_of_affineIndependent`,
  `Papers.arxiv_2512_12984.voroVertex3D_eq_circumcenter`,
  `Papers.arxiv_2512_12984.voroVertex3D_mem_voronoiCell`,
  `Papers.arxiv_2512_12984.contDiffOn_voroVertex3D`,
  `Papers.arxiv_2512_12984.differentiableAt_voroVertex3D`,
  `Papers.arxiv_2512_12984.hasFDerivAt_voroVertex3D_linearSystem`
- `Papers.arxiv_2512_12984.stageISurface`,
  `Papers.arxiv_2512_12984.stageISurface_subset_bisector`,
  `Papers.arxiv_2512_12984.needsRemesh`, `Papers.arxiv_2512_12984.needsRemesh_iff_sup'`
- `Papers.arxiv_2512_12984.voroVertex2D`, `Papers.arxiv_2512_12984.stableConfig2D`,
  `Papers.arxiv_2512_12984.degenerateConfig2D`,
  `Papers.arxiv_2512_12984.not_cospherical_stableConfig2D`,
  `Papers.arxiv_2512_12984.cospherical_degenerateConfig2D`,
  `Papers.arxiv_2512_12984.stableConfig3D`, `Papers.arxiv_2512_12984.degenerateConfig3D`,
  `Papers.arxiv_2512_12984.not_cospherical_stableConfig3D`,
  `Papers.arxiv_2512_12984.cospherical_degenerateConfig3D`

## Source correspondence

- `sec/3_method.tex`
- `sec/X_suppl_method.tex`

## Formalization Notes

None.
-/

public section

open scoped Real RealInnerProductSpace Matrix Topology
open EuclideanGeometry PaperLib PaperLib.EuclideanGeometry

namespace Papers.arxiv_2512_12984

/-! ### Voxel Grid Spacing and Boundary-Reflection Point Sampling -/

/-- Uniform cubic voxel grid spacing $h_0 = L_{\max} / n_{\mathrm{init}}$, where $L_{\max}$ is the
longest side of the tight shape bounding box and $n_{\mathrm{init}}$ is the grid resolution along
that side. -/
noncomputable def voxelGridSpacing (Lmax : ℝ) (nInit : ℕ) : ℝ :=
  Lmax / (nInit : ℝ)

/-- Definitional unfolding of `voxelGridSpacing`. -/
theorem voxelGridSpacing_def (Lmax : ℝ) (nInit : ℕ) :
    voxelGridSpacing Lmax nInit = Lmax / (nInit : ℝ) := by
  rfl

/-- Positivity of `voxelGridSpacing` when `0 < Lmax` and `0 < nInit`. -/
theorem voxelGridSpacing_pos {Lmax : ℝ} {nInit : ℕ} (hL : 0 < Lmax) (hn : 0 < nInit) :
    0 < voxelGridSpacing Lmax nInit :=
  div_pos hL (Nat.cast_pos.mpr hn)

/-- Default regularization constant $\varepsilon = 10^{-8}$ used in smoothed surface normal
normalization. -/
noncomputable def defaultNormalEps : ℝ :=
  1e-8

/-- Positivity of `defaultNormalEps`. -/
theorem defaultNormalEps_pos : 0 < defaultNormalEps := by
  rw [defaultNormalEps]
  norm_num

/-- Nonnegativity of `defaultNormalEps`. -/
theorem defaultNormalEps_nonneg : 0 ≤ defaultNormalEps :=
  defaultNormalEps_pos.le

/-- Regularized surface normal $\bm{n}(\bm{x}) = \bm{g} / (\|\bm{g}\| + \varepsilon)$ computed
from the smoothed signed-distance gradient $\bm{g} = \nabla (G_\sigma * d)(\bm{x})$ and
regularization parameter $\varepsilon$. -/
noncomputable def smoothedNormal (grad : EuclideanSpace ℝ (Fin 3)) (eps : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (‖grad‖ + eps)⁻¹ • grad

/-- Definitional unfolding of `smoothedNormal`. -/
theorem smoothedNormal_def (grad : EuclideanSpace ℝ (Fin 3)) (eps : ℝ) :
    smoothedNormal grad eps = (‖grad‖ + eps)⁻¹ • grad := by
  rfl

/-- Coordinate evaluation of `smoothedNormal`. -/
@[simp, grind =]
theorem smoothedNormal_apply (grad : EuclideanSpace ℝ (Fin 3)) (eps : ℝ) (i : Fin 3) :
    smoothedNormal grad eps i = (‖grad‖ + eps)⁻¹ * grad i := by
  rfl

/-- Exact Euclidean norm of `smoothedNormal grad eps` for any `0 ≤ eps`:
$\|\bm{n}(\bm{x})\| = \|\bm{g}\| / (\|\bm{g}\| + \varepsilon)$. -/
theorem norm_smoothedNormal_eq (grad : EuclideanSpace ℝ (Fin 3)) {eps : ℝ}
    (heps : 0 ≤ eps) :
    ‖smoothedNormal grad eps‖ = ‖grad‖ / (‖grad‖ + eps) := by
  rw [smoothedNormal_def, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (add_nonneg (norm_nonneg grad) heps)), div_eq_inv_mul]

/-- Strict sub-unit norm bound `‖smoothedNormal grad eps‖ < 1` for every positive regularization
parameter `0 < eps`. -/
theorem norm_smoothedNormal_lt_one (grad : EuclideanSpace ℝ (Fin 3)) {eps : ℝ}
    (heps : 0 < eps) :
    ‖smoothedNormal grad eps‖ < 1 := by
  rw [norm_smoothedNormal_eq grad heps.le,
    div_lt_one (add_pos_of_nonneg_of_pos (norm_nonneg grad) heps)]
  linarith

/-- For any nonzero gradient `grad ≠ 0`, `‖(‖grad‖)⁻¹ • grad‖ = 1`. -/
theorem norm_unitNormal_of_ne_zero {grad : EuclideanSpace ℝ (Fin 3)} (hgrad : grad ≠ 0) :
    ‖(‖grad‖)⁻¹ • grad‖ = 1 := by
  have hnorm : ‖grad‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg grad)), inv_mul_cancel₀ hnorm]

/-- Small-regularization limit: for any nonzero gradient `grad ≠ 0`, as `eps → 0⁺`,
`smoothedNormal grad eps` converges to the unit normal `(‖grad‖)⁻¹ • grad`. -/
theorem tendsto_smoothedNormal_zero {grad : EuclideanSpace ℝ (Fin 3)} (hgrad : grad ≠ 0) :
    Filter.Tendsto (fun eps : ℝ ↦ smoothedNormal grad eps)
      (𝓝[>] 0) (𝓝 ((‖grad‖)⁻¹ • grad)) := by
  refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
  have hne : ‖grad‖ + (0 : ℝ) ≠ 0 := by
    simpa using norm_ne_zero_iff.mpr hgrad
  have hcont : ContinuousAt (fun eps : ℝ ↦ (‖grad‖ + eps)⁻¹ • grad) 0 :=
    ((continuousAt_const.add continuousAt_id).inv₀ hne).smul continuousAt_const
  simpa [smoothedNormal_def] using hcont.tendsto

/-- Inward boundary-reflection generator placement: given an exterior generator
$\bm{g}_{\mathrm{ext}}$, boundary distance $\delta$, and outward normal $\bm{n}$, returns the
reflected interior generator $\bm{g}_{\mathrm{in}} = \bm{g}_{\mathrm{ext}} - 2 \delta \bm{n}$. -/
def reflectGenerator (gExt : EuclideanSpace ℝ (Fin 3)) (delta : ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  gExt - (2 * delta) • n

/-- Definitional unfolding of `reflectGenerator`. -/
theorem reflectGenerator_def (gExt : EuclideanSpace ℝ (Fin 3)) (delta : ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) :
    reflectGenerator gExt delta n = gExt - (2 * delta) • n := by
  rfl

/-- Coordinate evaluation of `reflectGenerator`. -/
@[simp, grind =]
theorem reflectGenerator_apply (gExt : EuclideanSpace ℝ (Fin 3)) (delta : ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    reflectGenerator gExt delta n i = gExt i - (2 * delta) * n i := by
  rfl

/-- The midpoint between an exterior generator `gExt` and its inward reflection
`reflectGenerator gExt delta n` is the boundary footpoint `gExt - delta • n`. -/
theorem midpoint_reflectGenerator (gExt : EuclideanSpace ℝ (Fin 3)) (delta : ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) :
    midpoint ℝ gExt (reflectGenerator gExt delta n) = gExt - delta • n := by
  rw [reflectGenerator_def, midpoint_eq_smul_add]
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, invOf_eq_inv]
  ring

/-- Reflecting with negated displacement `-delta` recovers the original generator. -/
theorem reflectGenerator_involutive (g : EuclideanSpace ℝ (Fin 3)) (delta : ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) :
    reflectGenerator (reflectGenerator g delta n) (-delta) n = g := by
  rw [reflectGenerator_def, reflectGenerator_def]
  module

/-- General signed bisector half-space equivalence for `reflectGenerator`: a point `x` is at least
as close to `reflectGenerator gExt delta n` as to `gExt` if and only if
`delta * ⟪x - (gExt - delta • n), n⟫ ≤ 0`. -/
theorem bisector_reflectGenerator_le_iff_mul_nonpos (gExt n x : EuclideanSpace ℝ (Fin 3))
    (delta : ℝ) :
    dist x (reflectGenerator gExt delta n) ≤ dist x gExt ↔
      delta * ⟪x - (gExt - delta • n), n⟫ ≤ 0 := by
  set xb : EuclideanSpace ℝ (Fin 3) := gExt - delta • n
  have h1 : x - reflectGenerator gExt delta n = (x - xb) + delta • n := by
    rw [reflectGenerator_def]
    module
  have h2 : x - gExt = (x - xb) - delta • n := by
    module
  have hadd :
      ‖(x - xb) + delta • n‖ ^ 2 =
        ‖x - xb‖ ^ 2 + 2 * (delta * ⟪x - xb, n⟫) + ‖delta • n‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right]
  have hsub :
      ‖(x - xb) - delta • n‖ ^ 2 =
        ‖x - xb‖ ^ 2 - 2 * (delta * ⟪x - xb, n⟫) + ‖delta • n‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right]
  rw [dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg (x - reflectGenerator gExt delta n)) (norm_nonneg (x - gExt)),
    h1, h2, hadd, hsub]
  constructor <;> intro h <;> linarith

/-- Half-space orientation of boundary reflection: for positive boundary distance `0 < delta`,
`x` lies in the closed Voronoi half-space of the reflected interior generator
`reflectGenerator gExt delta n` against `gExt` if and only if `⟪x - (gExt - delta • n), n⟫ ≤ 0`,
placing the Voronoi bisector plane directly at the tangent plane through `x_b = gExt - delta • n`
with normal `n`. -/
theorem bisector_reflectGenerator_iff (gExt n : EuclideanSpace ℝ (Fin 3))
    {delta : ℝ} (hdelta : 0 < delta) (x : EuclideanSpace ℝ (Fin 3)) :
    dist x (reflectGenerator gExt delta n) ≤ dist x gExt ↔
      ⟪x - (gExt - delta • n), n⟫ ≤ 0 := by
  rw [bisector_reflectGenerator_le_iff_mul_nonpos]
  constructor
  · intro h
    by_contra! hpos
    linarith [mul_pos hdelta hpos]
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hdelta.le h

/-- Bisector hyperplane characterization of boundary reflection: for any nonzero `delta ≠ 0`,
`x` is equidistant from `reflectGenerator gExt delta n` and `gExt` if and only if
`⟪x - (gExt - delta • n), n⟫ = 0`. -/
theorem bisector_reflectGenerator_eq_iff (gExt n : EuclideanSpace ℝ (Fin 3))
    {delta : ℝ} (hdelta : delta ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    dist x (reflectGenerator gExt delta n) = dist x gExt ↔
      ⟪x - (gExt - delta • n), n⟫ = 0 := by
  set gIn : EuclideanSpace ℝ (Fin 3) := reflectGenerator gExt delta n
  have hle : dist x gIn ≤ dist x gExt ↔ delta * ⟪x - (gExt - delta • n), n⟫ ≤ 0 :=
    bisector_reflectGenerator_le_iff_mul_nonpos gExt n x delta
  have hfoot : gIn - (-delta) • n = gExt - delta • n := by
    dsimp only [gIn]
    rw [reflectGenerator_def]
    module
  have hge : dist x gExt ≤ dist x gIn ↔ (-delta) * ⟪x - (gExt - delta • n), n⟫ ≤ 0 := by
    have h := bisector_reflectGenerator_le_iff_mul_nonpos gIn n x (-delta)
    rwa [reflectGenerator_involutive, hfoot] at h
  rw [le_antisymm_iff, hle, hge]
  constructor
  · rintro ⟨h1, h2⟩
    have hmul : delta * ⟪x - (gExt - delta • n), n⟫ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hdelta
  · intro heq
    rw [heq, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩

/-! ### Stage I Differentiable Voronoi Vertex Formula in 3D -/

/-- The `3 × 3` generator-difference matrix `A` associated with four 3D generators
`x : Fin 4 → EuclideanSpace ℝ (Fin 3)`, whose `i`-th row is `(x (i + 1) - x 0)ᵀ`. -/
def voroVertexMatrix (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  voronoiMatrix x

/-- Definitional unfolding of `voroVertexMatrix`. -/
theorem voroVertexMatrix_def (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    voroVertexMatrix x = voronoiMatrix x := by
  rfl

/-- Entrywise evaluation of `voroVertexMatrix`. -/
@[simp, grind =]
theorem voroVertexMatrix_apply (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    voroVertexMatrix x i j = x i.succ j - x 0 j :=
  voronoiMatrix_apply x i j

/-- The `3`-vector `b` of squared-norm differences `‖x (i + 1)‖² - ‖x 0‖²` for four 3D
generators `x : Fin 4 → EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def voroVertexRhs (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  voronoiRhs x

/-- Definitional unfolding of `voroVertexRhs`. -/
theorem voroVertexRhs_def (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    voroVertexRhs x = voronoiRhs x := by
  rfl

/-- Coordinate evaluation of `voroVertexRhs`. -/
@[simp, grind =]
theorem voroVertexRhs_apply (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    voroVertexRhs x i = ‖x i.succ‖ ^ 2 - ‖x 0‖ ^ 2 :=
  voronoiRhs_apply x i

/-- Differentiable closed-form 3D Voronoi vertex $\bm{v}_c = \frac{1}{2} A^{-1} \bm{b}$ induced by
four generators $\bm{x}_0, \bm{x}_1, \bm{x}_2, \bm{x}_3 \in \mathbb{R}^3$. -/
noncomputable def voroVertex3D (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  voronoiVertex x

/-- Definitional unfolding of `voroVertex3D`. -/
theorem voroVertex3D_def (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    voroVertex3D x = voronoiVertex x := by
  rfl

/-- Coordinate evaluation of `voroVertex3D`. -/
@[simp, grind =]
theorem voroVertex3D_apply (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    voroVertex3D x i = (1 / 2 : ℝ) * ((voroVertexMatrix x)⁻¹ *ᵥ voroVertexRhs x) i :=
  voronoiVertex_apply x i

/-- Linear-system equivalence for squared distances: `(voroVertexMatrix x).mulVec v.ofLp =
(1 / 2 : ℝ) • voroVertexRhs x` holds if and only if `‖v - x i‖ ^ 2 = ‖v - x 0‖ ^ 2` for all
`i : Fin 4`. -/
theorem voroVertex3D_linearSystem_iff
    (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) :
    (voroVertexMatrix x).mulVec v.ofLp = (1 / 2 : ℝ) • voroVertexRhs x ↔
      ∀ i : Fin 4, ‖v - x i‖ ^ 2 = ‖v - x 0‖ ^ 2 := by
  rw [voroVertexMatrix_def, voroVertexRhs_def]
  simpa only [dist_eq_norm] using voronoiMatrix_mulVec_eq_iff_dist_sq x v

/-- Nonsingularity / affine-independence equivalence in 3D: `(voroVertexMatrix x).det ≠ 0` if
and only if `AffineIndependent ℝ x`. -/
theorem voroVertex3D_nonsingular_iff_affineIndependent
    (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    (voroVertexMatrix x).det ≠ 0 ↔ AffineIndependent ℝ x :=
  voronoiMatrix_det_ne_zero_iff_affineIndependent x

/-- When `(voroVertexMatrix x).det ≠ 0`, a point `v` equals `voroVertex3D x = (1 / 2) A⁻¹ b` if
and only if `‖v - x i‖ ^ 2 = ‖v - x 0‖ ^ 2` for all `i : Fin 4`. -/
theorem voroVertex3D_eq_iff {x : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hx : (voroVertexMatrix x).det ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    v = voroVertex3D x ↔ ∀ i : Fin 4, ‖v - x i‖ ^ 2 = ‖v - x 0‖ ^ 2 := by
  have haff : AffineIndependent ℝ x :=
    (voroVertex3D_nonsingular_iff_affineIndependent x).mp hx
  rw [voroVertex3D_def]
  constructor
  · rintro rfl i
    simpa only [dist_eq_norm] using congrArg (· ^ 2) (dist_voronoiVertex_eq haff i)
  · intro hsq
    refine eq_voronoiVertex_of_dist_eq haff fun i ↦ ?_
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simpa only [dist_eq_norm] using hsq i)

/-- Existence and uniqueness of the point equidistant from four affinely independent generators
in $\mathbb{R}^3$. -/
theorem existsUnique_equidistant_of_affineIndependent
    {x : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hx : AffineIndependent ℝ x) :
    ∃! v : EuclideanSpace ℝ (Fin 3), ∀ i : Fin 4, dist v (x i) = dist v (x 0) :=
  existsUnique_dist_eq_of_affineIndependent hx

/-- Coincidence of `voroVertex3D x` with the circumcenter of the 3-simplex spanned by four
affinely independent generators `x : Fin 4 → EuclideanSpace ℝ (Fin 3)`. -/
theorem voroVertex3D_eq_circumcenter {x : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hx : AffineIndependent ℝ x) :
    voroVertex3D x =
      (⟨x, hx⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3).circumcenter :=
  voronoiVertex_eq_circumcenter hx

/-- Closed Voronoi cell membership for `voroVertex3D x` when no site in `S` is strictly closer to
`voroVertex3D x` than `x 0`. -/
theorem voroVertex3D_mem_voronoiCell {x : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hx : AffineIndependent ℝ x) {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : ∀ y ∈ S, dist (voroVertex3D x) (x 0) ≤ dist (voroVertex3D x) y)
    (i : Fin 4) :
    voroVertex3D x ∈ Metric.voronoiCell S (x i) :=
  voronoiVertex_mem_voronoiCell hx hS i

/-- Smoothness ($C^\infty$) of `voroVertex3D` on the open non-degenerate locus
`{x | (voroVertexMatrix x).det ≠ 0}`. -/
theorem contDiffOn_voroVertex3D :
    ContDiffOn ℝ ⊤ voroVertex3D {x | (voroVertexMatrix x).det ≠ 0} :=
  contDiffOn_voronoiVertex

/-- Fréchet differentiability of `voroVertex3D` at any non-degenerate 4-generator configuration
`(voroVertexMatrix x).det ≠ 0`. -/
theorem differentiableAt_voroVertex3D {x : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hx : (voroVertexMatrix x).det ≠ 0) :
    DifferentiableAt ℝ voroVertex3D x :=
  differentiableAt_voronoiVertex hx

/-- Chain rule for `voroVertex3D` along any differentiable generator trajectory `γ` passing
through a non-degenerate configuration `(voroVertexMatrix (γ t)).det ≠ 0`. -/
theorem hasDerivAt_voroVertex3D_comp
    {γ : ℝ → (Fin 4 → EuclideanSpace ℝ (Fin 3))}
    {γ' : Fin 4 → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (hdet : (voroVertexMatrix (γ t)).det ≠ 0) :
    HasDerivAt (voroVertex3D ∘ γ) (fderiv ℝ voroVertex3D (γ t) γ') t :=
  (differentiableAt_voroVertex3D hdet).hasFDerivAt.comp_hasDerivAt t hγ

/-- Explicit Jacobian / directional derivative identity along a smooth generator curve: for any
curve `γ : ℝ → (Fin 4 → EuclideanSpace ℝ (Fin 3))` with `HasDerivAt γ γ' t` and
`(voroVertexMatrix (γ t)).det ≠ 0`, `voroVertex3D ∘ γ` has derivative `v'` at `t` satisfying the
exact linear system
`⟪γ t i.succ - γ t 0, v'⟫ = ⟪γ t i.succ - voroVertex3D (γ t), γ' i.succ⟫ -
  ⟪γ t 0 - voroVertex3D (γ t), γ' 0⟫`
for all `i : Fin 3`. -/
theorem hasFDerivAt_voroVertex3D_linearSystem
    {γ : ℝ → (Fin 4 → EuclideanSpace ℝ (Fin 3))}
    {γ' : Fin 4 → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (hdet : (voroVertexMatrix (γ t)).det ≠ 0) :
    ∃ v' : EuclideanSpace ℝ (Fin 3),
      HasDerivAt (voroVertex3D ∘ γ) v' t ∧
      ∀ i : Fin 3,
        ⟪γ t i.succ - γ t 0, v'⟫ =
          ⟪γ t i.succ - voroVertex3D (γ t), γ' i.succ⟫ -
            ⟪γ t 0 - voroVertex3D (γ t), γ' 0⟫ := by
  let v' : EuclideanSpace ℝ (Fin 3) := fderiv ℝ voroVertex3D (γ t) γ'
  have hv : HasDerivAt (voroVertex3D ∘ γ) v' t := hasDerivAt_voroVertex3D_comp hγ hdet
  refine ⟨v', hv, fun i ↦ ?_⟩
  have hev : ∀ᶠ s in 𝓝 t, (voroVertexMatrix (γ s)).det ≠ 0 :=
    hγ.continuousAt.eventually (isOpen_det_voronoiMatrix_ne_zero.mem_nhds hdet)
  have heq :
      (fun s ↦ ⟪voroVertex3D (γ s) - γ s i.succ, voroVertex3D (γ s) - γ s i.succ⟫) =ᶠ[𝓝 t]
        (fun s ↦ ⟪voroVertex3D (γ s) - γ s 0, voroVertex3D (γ s) - γ s 0⟫) := by
    filter_upwards [hev] with s hs
    have haff : AffineIndependent ℝ (γ s) :=
      (voroVertex3D_nonsingular_iff_affineIndependent (γ s)).mp hs
    have hdist : dist (voroVertex3D (γ s)) (γ s i.succ) = dist (voroVertex3D (γ s)) (γ s 0) :=
      dist_voronoiVertex_eq haff i.succ
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← dist_eq_norm, ← dist_eq_norm,
      hdist]
  have hγ_coord : ∀ j : Fin 4, HasDerivAt (fun s ↦ γ s j) (γ' j) t :=
    fun j ↦ (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 3)) j).hasFDerivAt.comp_hasDerivAt t hγ
  have hw_succ :
      HasDerivAt (fun s ↦ voroVertex3D (γ s) - γ s i.succ) (v' - γ' i.succ) t :=
    hv.sub (hγ_coord i.succ)
  have hw_zero :
      HasDerivAt (fun s ↦ voroVertex3D (γ s) - γ s 0) (v' - γ' 0) t :=
    hv.sub (hγ_coord 0)
  have hd_succ :
      HasDerivAt (fun s ↦ ⟪voroVertex3D (γ s) - γ s i.succ, voroVertex3D (γ s) - γ s i.succ⟫)
        (2 * ⟪voroVertex3D (γ t) - γ t i.succ, v' - γ' i.succ⟫) t := by
    have h := hw_succ.inner ℝ hw_succ
    nth_rw 2 [real_inner_comm] at h
    rwa [← two_mul] at h
  have hd_zero :
      HasDerivAt (fun s ↦ ⟪voroVertex3D (γ s) - γ s 0, voroVertex3D (γ s) - γ s 0⟫)
        (2 * ⟪voroVertex3D (γ t) - γ t 0, v' - γ' 0⟫) t := by
    have h := hw_zero.inner ℝ hw_zero
    nth_rw 2 [real_inner_comm] at h
    rwa [← two_mul] at h
  have hderiv_eq :
      2 * ⟪voroVertex3D (γ t) - γ t i.succ, v' - γ' i.succ⟫ =
        2 * ⟪voroVertex3D (γ t) - γ t 0, v' - γ' 0⟫ :=
    (hd_succ.congr_of_eventuallyEq heq.symm).unique hd_zero
  have dinner :
      ⟪voroVertex3D (γ t) - γ t i.succ, v' - γ' i.succ⟫ =
        ⟪voroVertex3D (γ t) - γ t 0, v' - γ' 0⟫ := by
    linarith
  rw [inner_sub_right, inner_sub_right] at dinner
  have hleft :
      ⟪γ t i.succ - γ t 0, v'⟫ =
        ⟪voroVertex3D (γ t) - γ t 0, v'⟫ - ⟪voroVertex3D (γ t) - γ t i.succ, v'⟫ := by
    rw [← inner_sub_left]
    congr 1
    module
  have hright1 :
      ⟪γ t i.succ - voroVertex3D (γ t), γ' i.succ⟫ =
        -⟪voroVertex3D (γ t) - γ t i.succ, γ' i.succ⟫ := by
    rw [← inner_neg_left]
    congr 1
    module
  have hright0 :
      ⟪γ t 0 - voroVertex3D (γ t), γ' 0⟫ =
        -⟪voroVertex3D (γ t) - γ t 0, γ' 0⟫ := by
    rw [← inner_neg_left]
    congr 1
    module
  rw [hleft, hright1, hright0]
  linarith

/-- Fréchet derivative linear system at a non-degenerate configuration `x` in direction `dx`. -/
theorem fderiv_voroVertex3D_linearSystem
    {x : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hx : (voroVertexMatrix x).det ≠ 0)
    (dx : Fin 4 → EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ⟪x i.succ - x 0, fderiv ℝ voroVertex3D x dx⟫ =
      ⟪x i.succ - voroVertex3D x, dx i.succ⟫ -
        ⟪x 0 - voroVertex3D x, dx 0⟫ := by
  let γ : ℝ → (Fin 4 → EuclideanSpace ℝ (Fin 3)) := fun s ↦ x + s • dx
  have hγ : HasDerivAt γ dx 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const dx).const_add x
  have hdet0 : (voroVertexMatrix (γ 0)).det ≠ 0 := by
    simpa [γ] using hx
  obtain ⟨v', hv', hsys⟩ := hasFDerivAt_voroVertex3D_linearSystem hγ hdet0
  have hv_eq : v' = fderiv ℝ voroVertex3D x dx := by
    have hcomp := hasDerivAt_voroVertex3D_comp hγ hdet0
    have h0 : γ 0 = x := by simp [γ]
    rw [h0] at hcomp
    exact hv'.unique hcomp
  simpa [γ, hv_eq] using hsys i

/-! ### Bipartite Voronoi Surface Extraction and Adaptive Remeshing -/

/-- The Stage I bipartite Voronoi surface extracted as the union of all shared Voronoi faces
separating interior generator cells `GIn` from exterior generator cells `GExt`. -/
noncomputable def stageISurface (GIn GExt : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.voronoiInterface GIn GExt

/-- Definitional unfolding of `stageISurface`. -/
theorem stageISurface_def (GIn GExt : Set (EuclideanSpace ℝ (Fin 3))) :
    stageISurface GIn GExt = Metric.voronoiInterface GIn GExt := by
  rfl

/-- Membership characterization for `stageISurface`. -/
@[simp, grind =]
theorem mem_stageISurface_iff {GIn GExt : Set (EuclideanSpace ℝ (Fin 3))}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ stageISurface GIn GExt ↔
      ∃ gIn ∈ GIn, ∃ gExt ∈ GExt,
        x ∈ Metric.voronoiCell (GIn ∪ GExt) gIn ∧
        x ∈ Metric.voronoiCell (GIn ∪ GExt) gExt :=
  Metric.mem_voronoiInterface_iff

/-- Every point on `stageISurface GIn GExt` lies on the perpendicular bisector hyperplane
`AffineSubspace.perpBisector gIn gExt` of some `gIn ∈ GIn` and `gExt ∈ GExt`. -/
theorem exists_mem_perpBisector_of_mem_stageISurface
    {GIn GExt : Set (EuclideanSpace ℝ (Fin 3))} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ stageISurface GIn GExt) :
    ∃ gIn ∈ GIn, ∃ gExt ∈ GExt, x ∈ AffineSubspace.perpBisector gIn gExt := by
  obtain ⟨gIn, hgIn, gExt, hgExt, hxIn, hxExt⟩ := mem_stageISurface_iff.mp hx
  rw [Metric.mem_voronoiCell_iff] at hxIn hxExt
  have hle₁ : dist x gIn ≤ dist x gExt := hxIn gExt (Set.mem_union_right GIn hgExt)
  have hle₂ : dist x gExt ≤ dist x gIn := hxExt gIn (Set.mem_union_left GExt hgIn)
  exact ⟨gIn, hgIn, gExt, hgExt,
    AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (le_antisymm hle₁ hle₂)⟩

/-- Set inclusion of `stageISurface GIn GExt` in the union of pairwise perpendicular bisector
hyperplanes between `GIn` and `GExt`. -/
theorem stageISurface_subset_bisector (GIn GExt : Set (EuclideanSpace ℝ (Fin 3))) :
    stageISurface GIn GExt ⊆
      ⋃ gIn ∈ GIn, ⋃ gExt ∈ GExt,
        (AffineSubspace.perpBisector gIn gExt : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro x hx
  obtain ⟨gIn, hgIn, gExt, hgExt, hmem⟩ := exists_mem_perpBisector_of_mem_stageISurface hx
  exact Set.mem_iUnion₂.mpr ⟨gIn, hgIn, Set.mem_iUnion₂.mpr ⟨gExt, hgExt, hmem⟩⟩

/-- Adaptive remeshing trigger predicate: remeshing is triggered when some generator has moved by
strictly more than `0.1 * h₀` since the last cached tessellation `xLast`. -/
def needsRemesh {ι : Type*} (xCurr xLast : ι → EuclideanSpace ℝ (Fin 3)) (h₀ : ℝ) : Prop :=
  ∃ i, (1 / 10 : ℝ) * h₀ < dist (xCurr i) (xLast i)

/-- Definitional unfolding of `needsRemesh`. -/
theorem needsRemesh_def {ι : Type*} (xCurr xLast : ι → EuclideanSpace ℝ (Fin 3)) (h₀ : ℝ) :
    needsRemesh xCurr xLast h₀ = ∃ i, (1 / 10 : ℝ) * h₀ < dist (xCurr i) (xLast i) := by
  rfl

/-- Unfolding equivalence for `needsRemesh`. -/
@[simp, grind =]
theorem needsRemesh_iff {ι : Type*} (xCurr xLast : ι → EuclideanSpace ℝ (Fin 3)) (h₀ : ℝ) :
    needsRemesh xCurr xLast h₀ ↔ ∃ i, (1 / 10 : ℝ) * h₀ < dist (xCurr i) (xLast i) := by
  rfl

/-- Maximum-displacement equivalence for `needsRemesh` over any nonempty finite generator index
type `ι`: remeshing is triggered if and only if
`Δ_max = max_i ‖xCurr i - xLast i‖ > 0.1 * h₀`. -/
theorem needsRemesh_iff_sup' {ι : Type*} [Fintype ι] [Nonempty ι]
    (xCurr xLast : ι → EuclideanSpace ℝ (Fin 3)) (h₀ : ℝ) :
    needsRemesh xCurr xLast h₀ ↔
      (1 / 10 : ℝ) * h₀ <
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ dist (xCurr i) (xLast i)) := by
  rw [needsRemesh_iff, Finset.lt_sup'_iff]
  simp only [Finset.mem_univ, true_and]

/-- When every generator displacement is at most `0.1 * h₀`, remeshing is not triggered and
cached Voronoi connectivity is reused. -/
theorem not_needsRemesh_of_forall_dist_le {ι : Type*}
    {xCurr xLast : ι → EuclideanSpace ℝ (Fin 3)} {h₀ : ℝ}
    (hle : ∀ i, dist (xCurr i) (xLast i) ≤ (1 / 10 : ℝ) * h₀) :
    ¬ needsRemesh xCurr xLast h₀ := by
  rw [needsRemesh_iff]
  push Not
  exact hle

/-! ### 2D and 3D Stability vs. Cospherical Degeneracy -/

/-- Closed-form 2D Voronoi vertex induced by three generators
`x : Fin 3 → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def voroVertex2D (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  voronoiVertex x

/-- Definitional unfolding of `voroVertex2D`. -/
theorem voroVertex2D_def (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    voroVertex2D x = voronoiVertex x := by
  rfl

/-- Coordinate evaluation of `voroVertex2D`. -/
@[simp, grind =]
theorem voroVertex2D_apply (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    voroVertex2D x i =
      (1 / 2 : ℝ) * ((voronoiMatrix x)⁻¹ *ᵥ voronoiRhs x) i :=
  voronoiVertex_apply x i

/-- Three generators `x : Fin 3 → EuclideanSpace ℝ (Fin 2)` are affinely independent if and only if
they are non-collinear. -/
theorem affineIndependent_2D_iff_not_collinear (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    AffineIndependent ℝ x ↔ ¬ Collinear ℝ (Set.range x) :=
  affineIndependent_iff_not_collinear

/-- Nonsingularity / non-collinearity equivalence in 2D: the `2 × 2` Voronoi matrix of three
generators `x : Fin 3 → EuclideanSpace ℝ (Fin 2)` has nonzero determinant if and only if the
generators are non-collinear. -/
theorem voroVertex2D_nonsingular_iff_not_collinear (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    (voronoiMatrix x).det ≠ 0 ↔ ¬ Collinear ℝ (Set.range x) :=
  (voronoiMatrix_det_ne_zero_iff_affineIndependent x).trans
    (affineIndependent_2D_iff_not_collinear x)

/-- Stability of a 2D Voronoi vertex: any three non-collinear generators
`x : Fin 3 → EuclideanSpace ℝ (Fin 2)` determine a unique equidistant Voronoi vertex
`voroVertex2D x`. -/
theorem existsUnique_equidistant_2D_of_not_collinear
    {x : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hx : ¬ Collinear ℝ (Set.range x)) :
    ∃! v : EuclideanSpace ℝ (Fin 2), ∀ i : Fin 3, dist v (x i) = dist v (x 0) :=
  existsUnique_dist_eq_of_affineIndependent
    ((affineIndependent_2D_iff_not_collinear x).mpr hx)

/-- Cocircular characterization of four generators `y : Fin 4 → EuclideanSpace ℝ (Fin 2)`:
`Cospherical (Set.range y)` holds if and only if some point `v` is equidistant from all four
generators. -/
theorem cospherical_2D_iff_exists_dist_eq (y : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    Cospherical (Set.range y) ↔
      ∃ v : EuclideanSpace ℝ (Fin 2), ∀ i : Fin 4, dist v (y i) = dist v (y 0) :=
  cospherical_iff_exists_dist_eq y

/-- Overdetermined 4-generator cocircular condition in 2D: if the first three generators
`y ∘ Fin.castSucc` are affinely independent and all four generators are equidistant from `v`,
then `v = voroVertex2D (y ∘ Fin.castSucc)` and the fourth generator `y 3` lies on the
circumcircle of the first three. -/
theorem mem_circle_voroVertex2D_of_cospherical
    {y : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hy : AffineIndependent ℝ (y ∘ Fin.castSucc))
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ∀ i : Fin 4, dist v (y i) = dist v (y 0)) :
    v = voroVertex2D (y ∘ Fin.castSucc) ∧
      dist (voroVertex2D (y ∘ Fin.castSucc)) (y 3) =
        dist (voroVertex2D (y ∘ Fin.castSucc)) (y 0) :=
  mem_sphere_voronoiVertex_of_cospherical hy hv

/-- Single-equation cocircular degeneracy criterion in 2D: when the first three generators
`y ∘ Fin.castSucc` are affinely independent, `Cospherical (Set.range y)` holds if and only if
the fourth generator `y 3` lies at the same distance from `voroVertex2D (y ∘ Fin.castSucc)` as
`y 0`. -/
theorem cospherical_2D_iff_dist_last_voroVertex2D_eq
    {y : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hy : AffineIndependent ℝ (y ∘ Fin.castSucc)) :
    Cospherical (Set.range y) ↔
      dist (voroVertex2D (y ∘ Fin.castSucc)) (y 3) =
        dist (voroVertex2D (y ∘ Fin.castSucc)) (y 0) :=
  cospherical_iff_dist_last_voronoiVertex_eq hy

/-- Degree-4 degenerate vertex cell incidence in 2D: when four generators
`y : Fin 4 → EuclideanSpace ℝ (Fin 2)` are cocircular with affinely independent 3-prefix, all four
closed Voronoi cells meet at the single vertex `voroVertex2D (y ∘ Fin.castSucc)`. -/
theorem voroVertex2D_mem_voronoiCell_of_cospherical
    {y : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hy : AffineIndependent ℝ (y ∘ Fin.castSucc))
    (hc : Cospherical (Set.range y)) (i : Fin 4) :
    voroVertex2D (y ∘ Fin.castSucc) ∈ Metric.voronoiCell (Set.range y) (y i) := by
  have hlast : dist (voroVertex2D (y ∘ Fin.castSucc)) (y 3) =
      dist (voroVertex2D (y ∘ Fin.castSucc)) (y 0) :=
    (cospherical_2D_iff_dist_last_voroVertex2D_eq hy).mp hc
  have heq : ∀ j : Fin 4,
      dist (voroVertex2D (y ∘ Fin.castSucc)) (y j) =
        dist (voroVertex2D (y ∘ Fin.castSucc)) (y 0) :=
    Fin.lastCases hlast (fun j ↦ dist_voronoiVertex_eq hy j)
  rw [Metric.mem_voronoiCell_iff]
  rintro z ⟨j, rfl⟩
  rw [heq i, heq j]

/-- Generic 2D degree-3 vertex stability: when four generators
`y : Fin 4 → EuclideanSpace ℝ (Fin 2)` are not cocircular, no point can simultaneously belong to
all four closed Voronoi cells. -/
theorem not_forall_mem_voronoiCell_of_not_cospherical_2D
    {y : Fin 4 → EuclideanSpace ℝ (Fin 2)} (hnc : ¬ Cospherical (Set.range y))
    (v : EuclideanSpace ℝ (Fin 2)) :
    ¬ ∀ i : Fin 4, v ∈ Metric.voronoiCell (Set.range y) (y i) := by
  intro hv
  apply hnc
  refine (cospherical_2D_iff_exists_dist_eq y).mpr ⟨v, fun i ↦ le_antisymm ?_ ?_⟩
  · exact (Metric.mem_voronoiCell_iff.mp (hv i)) (y 0) ⟨0, rfl⟩
  · exact (Metric.mem_voronoiCell_iff.mp (hv 0)) (y i) ⟨i, rfl⟩

/-- Four generators `x : Fin 4 → EuclideanSpace ℝ (Fin 3)` are affinely independent if and only if
they are non-coplanar. -/
theorem affineIndependent_3D_iff_not_coplanar (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    AffineIndependent ℝ x ↔ ¬ Coplanar ℝ (Set.range x) := by
  have hfin : FiniteDimensional ℝ (vectorSpan ℝ (Set.range x)) :=
    FiniteDimensional.of_injective (vectorSpan ℝ (Set.range x)).subtype Subtype.val_injective
  rw [coplanar_iff_finrank_le_two,
    affineIndependent_iff_not_finrank_vectorSpan_le ℝ x (Fintype.card_fin 4)]

/-- Nonsingularity / non-coplanarity equivalence in 3D: `(voroVertexMatrix x).det ≠ 0` if and
only if the four generators `x : Fin 4 → EuclideanSpace ℝ (Fin 3)` are non-coplanar. -/
theorem voroVertex3D_nonsingular_iff_not_coplanar (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    (voroVertexMatrix x).det ≠ 0 ↔ ¬ Coplanar ℝ (Set.range x) :=
  (voroVertex3D_nonsingular_iff_affineIndependent x).trans
    (affineIndependent_3D_iff_not_coplanar x)

/-- Stability of a 3D Voronoi vertex: any four non-coplanar generators
`x : Fin 4 → EuclideanSpace ℝ (Fin 3)` determine a unique equidistant Voronoi vertex
`voroVertex3D x`. -/
theorem existsUnique_equidistant_3D_of_not_coplanar
    {x : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hx : ¬ Coplanar ℝ (Set.range x)) :
    ∃! v : EuclideanSpace ℝ (Fin 3), ∀ i : Fin 4, dist v (x i) = dist v (x 0) :=
  existsUnique_equidistant_of_affineIndependent ((affineIndependent_3D_iff_not_coplanar x).mpr hx)

/-- Cospherical characterization of five generators `y : Fin 5 → EuclideanSpace ℝ (Fin 3)`. -/
theorem cospherical_3D_iff_exists_dist_eq (y : Fin 5 → EuclideanSpace ℝ (Fin 3)) :
    Cospherical (Set.range y) ↔
      ∃ v : EuclideanSpace ℝ (Fin 3), ∀ i : Fin 5, dist v (y i) = dist v (y 0) :=
  cospherical_iff_exists_dist_eq y

/-- Overdetermined 5-generator cospherical condition in 3D: if `y ∘ Fin.castSucc` is affinely
independent and all five generators are equidistant from `v`, then
`v = voroVertex3D (y ∘ Fin.castSucc)` and `y 4` lies on the circumsphere of the first four
generators. -/
theorem mem_sphere_voroVertex3D_of_cospherical
    {y : Fin 5 → EuclideanSpace ℝ (Fin 3)}
    (hy : AffineIndependent ℝ (y ∘ Fin.castSucc))
    {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ i : Fin 5, dist v (y i) = dist v (y 0)) :
    v = voroVertex3D (y ∘ Fin.castSucc) ∧
      dist (voroVertex3D (y ∘ Fin.castSucc)) (y 4) =
        dist (voroVertex3D (y ∘ Fin.castSucc)) (y 0) :=
  mem_sphere_voronoiVertex_of_cospherical hy hv

/-- Single-equation cospherical degeneracy criterion in 3D: when the first four generators
`y ∘ Fin.castSucc` are affinely independent, `Cospherical (Set.range y)` holds if and only if
the fifth generator `y 4` lies at the same distance from `voroVertex3D (y ∘ Fin.castSucc)` as
`y 0`. -/
theorem cospherical_3D_iff_dist_last_voroVertex3D_eq
    {y : Fin 5 → EuclideanSpace ℝ (Fin 3)}
    (hy : AffineIndependent ℝ (y ∘ Fin.castSucc)) :
    Cospherical (Set.range y) ↔
      dist (voroVertex3D (y ∘ Fin.castSucc)) (y 4) =
        dist (voroVertex3D (y ∘ Fin.castSucc)) (y 0) :=
  cospherical_iff_dist_last_voronoiVertex_eq hy

/-- Degree-5 degenerate vertex cell incidence in 3D: when five generators
`y : Fin 5 → EuclideanSpace ℝ (Fin 3)` are cospherical with affinely independent 4-prefix, all five
closed Voronoi cells meet at the single vertex `voroVertex3D (y ∘ Fin.castSucc)`. -/
theorem voroVertex3D_mem_voronoiCell_of_cospherical
    {y : Fin 5 → EuclideanSpace ℝ (Fin 3)}
    (hy : AffineIndependent ℝ (y ∘ Fin.castSucc))
    (hc : Cospherical (Set.range y)) (i : Fin 5) :
    voroVertex3D (y ∘ Fin.castSucc) ∈ Metric.voronoiCell (Set.range y) (y i) := by
  have hlast : dist (voroVertex3D (y ∘ Fin.castSucc)) (y 4) =
      dist (voroVertex3D (y ∘ Fin.castSucc)) (y 0) :=
    (cospherical_3D_iff_dist_last_voroVertex3D_eq hy).mp hc
  have heq : ∀ j : Fin 5,
      dist (voroVertex3D (y ∘ Fin.castSucc)) (y j) =
        dist (voroVertex3D (y ∘ Fin.castSucc)) (y 0) :=
    Fin.lastCases hlast (fun j ↦ dist_voronoiVertex_eq hy j)
  rw [Metric.mem_voronoiCell_iff]
  rintro z ⟨j, rfl⟩
  rw [heq i, heq j]

/-- Generic 3D degree-4 vertex stability: when five generators
`y : Fin 5 → EuclideanSpace ℝ (Fin 3)` are not cospherical, no point can simultaneously belong to
all five closed Voronoi cells. -/
theorem not_forall_mem_voronoiCell_of_not_cospherical_3D
    {y : Fin 5 → EuclideanSpace ℝ (Fin 3)} (hnc : ¬ Cospherical (Set.range y))
    (v : EuclideanSpace ℝ (Fin 3)) :
    ¬ ∀ i : Fin 5, v ∈ Metric.voronoiCell (Set.range y) (y i) := by
  intro hv
  apply hnc
  refine (cospherical_3D_iff_exists_dist_eq y).mpr ⟨v, fun i ↦ le_antisymm ?_ ?_⟩
  · exact (Metric.mem_voronoiCell_iff.mp (hv i)) (y 0) ⟨0, rfl⟩
  · exact (Metric.mem_voronoiCell_iff.mp (hv 0)) (y i) ⟨i, rfl⟩

/-! ### Concrete 2D and 3D Stable vs. Cospherical Witnesses -/

private lemma euclid2_dist_sq (u w : EuclideanSpace ℝ (Fin 2)) :
    dist u w ^ 2 = (u 0 - w 0) ^ 2 + (u 1 - w 1) ^ 2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private lemma euclid3_dist_sq (u w : EuclideanSpace ℝ (Fin 3)) :
    dist u w ^ 2 = (u 0 - w 0) ^ 2 + (u 1 - w 1) ^ 2 + (u 2 - w 2) ^ 2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- Concrete 2D stable 4-generator configuration `(0, 0), (1, 0), (0, 1), (1, 2)`: its first
three generators form a non-collinear triangle with Voronoi vertex `(1 / 2, 1 / 2)`, and the
fourth generator `(1, 2)` lies strictly outside its circumcircle, yielding two generic degree-3
Voronoi vertices at `(1 / 2, 1 / 2)` and `(1, 1)`. -/
def stableConfig2D : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 2]]

/-- The 3-generator prefix of `stableConfig2D` is affinely independent (non-collinear). -/
theorem affineIndependent_stableConfig2D_prefix :
    AffineIndependent ℝ (stableConfig2D ∘ Fin.castSucc) := by
  rw [← voronoiMatrix_det_ne_zero_iff_affineIndependent, Matrix.det_fin_two]
  simp [voronoiMatrix_apply, stableConfig2D]

/-- The Voronoi vertex of the first three generators of `stableConfig2D` is `(1 / 2, 1 / 2)`. -/
theorem voroVertex2D_stableConfig2D_prefix :
    voroVertex2D (stableConfig2D ∘ Fin.castSucc) = WithLp.toLp 2 ![1 / 2, 1 / 2] := by
  symm
  rw [voroVertex2D_def]
  refine eq_voronoiVertex_of_dist_eq affineIndependent_stableConfig2D_prefix fun i ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, euclid2_dist_sq, euclid2_dist_sq]
  fin_cases i <;> simp [stableConfig2D] <;> norm_num

/-- `stableConfig2D` is not cocircular (`¬ Cospherical (Set.range stableConfig2D)`). -/
theorem not_cospherical_stableConfig2D : ¬ Cospherical (Set.range stableConfig2D) := by
  rw [cospherical_2D_iff_dist_last_voroVertex2D_eq affineIndependent_stableConfig2D_prefix,
    voroVertex2D_stableConfig2D_prefix]
  intro hdist
  have hsq :
      dist (WithLp.toLp 2 (![1 / 2, 1 / 2] : Fin 2 → ℝ)) (stableConfig2D 3) ^ 2 =
        dist (WithLp.toLp 2 (![1 / 2, 1 / 2] : Fin 2 → ℝ)) (stableConfig2D 0) ^ 2 :=
    congrArg (· ^ 2) hdist
  rw [euclid2_dist_sq, euclid2_dist_sq] at hsq
  simp [stableConfig2D] at hsq
  norm_num at hsq

/-- Concrete 2D degenerate cocircular 4-generator configuration `(0, 0), (1, 0), (0, 1), (1, 1)`
lying on the circle of radius `√2 / 2` centered at `(1 / 2, 1 / 2)`. -/
def degenerateConfig2D : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]

/-- The 3-generator prefix of `degenerateConfig2D` is affinely independent (non-collinear). -/
theorem affineIndependent_degenerateConfig2D_prefix :
    AffineIndependent ℝ (degenerateConfig2D ∘ Fin.castSucc) := by
  rw [← voronoiMatrix_det_ne_zero_iff_affineIndependent, Matrix.det_fin_two]
  simp [voronoiMatrix_apply, degenerateConfig2D]

/-- The Voronoi vertex of the first three generators of `degenerateConfig2D` is
`(1 / 2, 1 / 2)`. -/
theorem voroVertex2D_degenerateConfig2D_prefix :
    voroVertex2D (degenerateConfig2D ∘ Fin.castSucc) = WithLp.toLp 2 ![1 / 2, 1 / 2] := by
  symm
  rw [voroVertex2D_def]
  refine eq_voronoiVertex_of_dist_eq affineIndependent_degenerateConfig2D_prefix fun i ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, euclid2_dist_sq, euclid2_dist_sq]
  fin_cases i <;> simp [degenerateConfig2D] <;> norm_num

/-- `degenerateConfig2D` is cocircular (`Cospherical (Set.range degenerateConfig2D)`). -/
theorem cospherical_degenerateConfig2D : Cospherical (Set.range degenerateConfig2D) := by
  rw [cospherical_2D_iff_dist_last_voroVertex2D_eq affineIndependent_degenerateConfig2D_prefix,
    voroVertex2D_degenerateConfig2D_prefix, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
    euclid2_dist_sq, euclid2_dist_sq]
  simp [degenerateConfig2D]
  norm_num

/-- All four closed Voronoi cells of `degenerateConfig2D` meet at the single degenerate degree-4
vertex `(1 / 2, 1 / 2)`. -/
theorem voroVertex2D_degenerateConfig2D_mem_voronoiCell (i : Fin 4) :
    voroVertex2D (degenerateConfig2D ∘ Fin.castSucc) ∈
      Metric.voronoiCell (Set.range degenerateConfig2D) (degenerateConfig2D i) :=
  voroVertex2D_mem_voronoiCell_of_cospherical
    affineIndependent_degenerateConfig2D_prefix cospherical_degenerateConfig2D i

/-- Concrete 3D stable 5-generator configuration `(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1),
(2, 2, 2)` whose first four generators form a non-coplanar tetrahedron with Voronoi vertex
`(1 / 2, 1 / 2, 1 / 2)` and whose fifth generator lies strictly outside the circumsphere. -/
def stableConfig3D : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0],
    WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![2, 2, 2]]

/-- The Voronoi matrix of the first four generators of `stableConfig3D` is the identity matrix. -/
theorem voroVertexMatrix_stableConfig3D_prefix :
    voroVertexMatrix (stableConfig3D ∘ Fin.castSucc) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stableConfig3D]

/-- The 4-generator prefix of `stableConfig3D` is affinely independent (non-coplanar). -/
theorem affineIndependent_stableConfig3D_prefix :
    AffineIndependent ℝ (stableConfig3D ∘ Fin.castSucc) := by
  rw [← voroVertex3D_nonsingular_iff_affineIndependent, voroVertexMatrix_stableConfig3D_prefix,
    Matrix.det_one]
  norm_num

/-- The Voronoi vertex of the first four generators of `stableConfig3D` is
`(1 / 2, 1 / 2, 1 / 2)`. -/
theorem voroVertex3D_stableConfig3D_prefix :
    voroVertex3D (stableConfig3D ∘ Fin.castSucc) = WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2] := by
  symm
  rw [voroVertex3D_def]
  refine eq_voronoiVertex_of_dist_eq affineIndependent_stableConfig3D_prefix fun i ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, euclid3_dist_sq, euclid3_dist_sq]
  fin_cases i <;> simp [stableConfig3D] <;> norm_num

/-- `stableConfig3D` is not cospherical (`¬ Cospherical (Set.range stableConfig3D)`). -/
theorem not_cospherical_stableConfig3D : ¬ Cospherical (Set.range stableConfig3D) := by
  rw [cospherical_3D_iff_dist_last_voroVertex3D_eq affineIndependent_stableConfig3D_prefix,
    voroVertex3D_stableConfig3D_prefix]
  intro hdist
  have hsq :
      dist (WithLp.toLp 2 (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ)) (stableConfig3D 4) ^ 2 =
        dist (WithLp.toLp 2 (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ)) (stableConfig3D 0) ^ 2 :=
    congrArg (· ^ 2) hdist
  rw [euclid3_dist_sq, euclid3_dist_sq] at hsq
  simp [stableConfig3D] at hsq
  norm_num at hsq

/-- Concrete 3D degenerate cospherical 5-generator configuration `(0, 0, 0), (1, 0, 0), (0, 1, 0),
(0, 0, 1), (1, 1, 1)` lying on the sphere of radius `√3 / 2` centered at `(1 / 2, 1 / 2, 1 / 2)`. -/
def degenerateConfig3D : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0],
    WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![1, 1, 1]]

/-- The Voronoi matrix of the first four generators of `degenerateConfig3D` is the identity
matrix. -/
theorem voroVertexMatrix_degenerateConfig3D_prefix :
    voroVertexMatrix (degenerateConfig3D ∘ Fin.castSucc) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [degenerateConfig3D]

/-- The 4-generator prefix of `degenerateConfig3D` is affinely independent (non-coplanar). -/
theorem affineIndependent_degenerateConfig3D_prefix :
    AffineIndependent ℝ (degenerateConfig3D ∘ Fin.castSucc) := by
  rw [← voroVertex3D_nonsingular_iff_affineIndependent,
    voroVertexMatrix_degenerateConfig3D_prefix, Matrix.det_one]
  norm_num

/-- The Voronoi vertex of the first four generators of `degenerateConfig3D` is
`(1 / 2, 1 / 2, 1 / 2)`. -/
theorem voroVertex3D_degenerateConfig3D_prefix :
    voroVertex3D (degenerateConfig3D ∘ Fin.castSucc) = WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2] := by
  symm
  rw [voroVertex3D_def]
  refine eq_voronoiVertex_of_dist_eq affineIndependent_degenerateConfig3D_prefix fun i ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, euclid3_dist_sq, euclid3_dist_sq]
  fin_cases i <;> simp [degenerateConfig3D] <;> norm_num

/-- `degenerateConfig3D` is cospherical (`Cospherical (Set.range degenerateConfig3D)`). -/
theorem cospherical_degenerateConfig3D : Cospherical (Set.range degenerateConfig3D) := by
  rw [cospherical_3D_iff_dist_last_voroVertex3D_eq affineIndependent_degenerateConfig3D_prefix,
    voroVertex3D_degenerateConfig3D_prefix, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
    euclid3_dist_sq, euclid3_dist_sq]
  simp [degenerateConfig3D]
  norm_num

/-- All five closed Voronoi cells of `degenerateConfig3D` meet at the single degenerate degree-5
vertex `(1 / 2, 1 / 2, 1 / 2)`. -/
theorem voroVertex3D_degenerateConfig3D_mem_voronoiCell (i : Fin 5) :
    voroVertex3D (degenerateConfig3D ∘ Fin.castSucc) ∈
      Metric.voronoiCell (Set.range degenerateConfig3D) (degenerateConfig3D i) :=
  voroVertex3D_mem_voronoiCell_of_cospherical
    affineIndependent_degenerateConfig3D_prefix cospherical_degenerateConfig3D i

end Papers.arxiv_2512_12984

end
