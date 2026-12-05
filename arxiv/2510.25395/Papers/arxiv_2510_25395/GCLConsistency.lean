module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Vedral, Nathaniel Morgan, Dmitri
   Kuzmin, Jacob Moore, "A structure-preserving Lagrangian discontinuous Galerkin method using
   flux and slope limiting", arXiv:2510.25395, https://arxiv.org/abs/2510.25395. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.SecondOrderSSP
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2510_25395.Discretization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Geometric Conservation Law (GCL) Consistency

Formalizes Section 6 (`\label{sec:gcl}`, lines 489–525) and the Appendix (`\label{sec:appendix}`,
lines 768–849) of Joshua Vedral, Nathaniel Morgan, Dmitri Kuzmin, and Jacob Moore,
*A structure-preserving Lagrangian discontinuous Galerkin method using flux and slope limiting*
(`arXiv:2510.25395`, 2025):

- One-dimensional GCL consistency (`gcl1DAlgebraicVolume`, `gcl1DGeometricVolume`,
  `linearTrajectory1D`, `gcl1D_consistent`, Section 6.1).
- Multi-dimensional semi-discrete subcell GCL rate (`gclSubcellVolumeRate`,
  eq. `\label{eq:gcltriag}`), connection to the subcell finite-volume specific-volume flux, and
  exact integration of time-affine GCL rates by SSP-RK2 (`sspRK2_gcl_exact_of_affine`) versus the
  quadratic truncation residual of forward Euler (`forwardEuler_gcl_residual_of_affine`,
  Section 6.2).
- Exact algebraic and geometric volume analysis for two-dimensional triangular elements
  (`triangleArea2D`, `triangleArea2D_eq_det`, `triangleSubcellNormalSum`,
  `triangleAlgebraicVolumeChange`, `triangleGeometricVolumeChange_eq`,
  `triangleGCL_forwardEuler_translation`, `triangleGCL_forwardEuler_rotation_ne`,
  `triangleGCL_sspRK2_consistent`, Appendix, eqs. `\label{eq:coordupd}`–`\label{eq:agv}`).
- Extension to straight-edged quadrilateral elements (`quadArea2D`, `quadArea2D_eq_det`,
  `quadAlgebraicVolumeChange`, `quadGeometricVolumeChange_eq`,
  `quadGCL_forwardEuler_translation`, `quadGCL_forwardEuler_rotation_ne`,
  `quadGCL_sspRK2_consistent`, Appendix Theorem).

## Main declarations

- `Papers.arxiv_2510_25395.gcl1D_consistent`: exact 1D GCL consistency under constant nodal
  velocities.
- `Papers.arxiv_2510_25395.sspRK2_gcl_exact_of_affine`: exact integration of time-affine
  semi-discrete GCL rates by `sspRK2Step`.
- `Papers.arxiv_2510_25395.triangleArea2D_eq_det`: determinant representation of signed triangle
  area.
- `Papers.arxiv_2510_25395.triangleGeometricVolumeChange_eq`: exact identity separating
  algebraic volume change from the $\mathcal{O}(\Delta t^2)$ forward-Euler GCL discrepancy on
  triangles.
- `Papers.arxiv_2510_25395.triangleGCL_forwardEuler_rotation_ne`: explicit non-translation
  witness where forward Euler violates triangle GCL consistency.
- `Papers.arxiv_2510_25395.triangleGCL_sspRK2_consistent`: unconditional GCL consistency of
  SSP-RK2 on triangles under linear nodal trajectories.
- `Papers.arxiv_2510_25395.quadArea2D_eq_det`: determinant representation of signed area for
  straight-edged quadrilaterals.
- `Papers.arxiv_2510_25395.quadGeometricVolumeChange_eq`: exact geometric-versus-algebraic
  volume change identity on straight-edged quadrilaterals.
- `Papers.arxiv_2510_25395.quadGCL_sspRK2_consistent`: unconditional GCL consistency of SSP-RK2
  on straight-edged quadrilaterals under linear nodal trajectories.

## Source correspondence

- `lanl_paper_new.tex`: Section 6 (`\label{sec:gcl}`, lines 489–525) and Appendix
  (`\label{sec:appendix}`, lines 768–849).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_25395

open NumericalAnalysis.TimeIntegration

section OneDimensionalGCL

/-- One-dimensional discretized GCL algebraic volume update
$\tilde{v}_{i+1/2}^{n+1} = \tilde{v}_{i+1/2}^n + \Delta t (u_{i+1} - u_i)$
(Section 6.1, line 496). -/
@[expose] def gcl1DAlgebraicVolume (vTildeN dt uLeft uRight : ℝ) : ℝ :=
  vTildeN + dt * (uRight - uLeft)

@[simp]
theorem gcl1DAlgebraicVolume_def (vTildeN dt uLeft uRight : ℝ) :
    gcl1DAlgebraicVolume vTildeN dt uLeft uRight = vTildeN + dt * (uRight - uLeft) :=
  rfl

/-- One-dimensional geometric volume $v_{i+1/2}(x_i, x_{i+1}) = x_{i+1} - x_i$ of cell
$[x_i, x_{i+1}]$ (Section 6.1, line 500). -/
@[expose] def gcl1DGeometricVolume (xLeft xRight : ℝ) : ℝ :=
  xRight - xLeft

@[simp]
theorem gcl1DGeometricVolume_def (xLeft xRight : ℝ) :
    gcl1DGeometricVolume xLeft xRight = xRight - xLeft :=
  rfl

/-- Linear nodal trajectory $x(t) = x^n + u (t - t^n)$ over $[t^n, t^{n+1}]$ for constant nodal
velocity $u$ (Section 6.1, line 504; Appendix, eq. `\label{eq:coordupd}`). -/
@[expose] def linearTrajectory1D (xN u tN t : ℝ) : ℝ :=
  xN + u * (t - tN)

theorem linearTrajectory1D_def (xN u tN t : ℝ) :
    linearTrajectory1D xN u tN t = xN + u * (t - tN) :=
  rfl

/-- At the initial time $t = t^n$, the linear nodal trajectory equals $x^n$. -/
@[simp]
theorem linearTrajectory1D_at_initial (xN u tN : ℝ) :
    linearTrajectory1D xN u tN tN = xN := by
  simp [linearTrajectory1D_def]

/-- At $t = t^n + \Delta t$, the linear nodal trajectory equals $x^n + \Delta t u$. -/
@[simp]
theorem linearTrajectory1D_at_step (xN u tN dt : ℝ) :
    linearTrajectory1D xN u tN (tN + dt) = xN + dt * u := by
  simp only [linearTrajectory1D_def, add_sub_cancel_left]
  ring

/-- Along linear trajectories on $[t^n, t^{n+1}]$, the 1D geometric volume evolves affinely in
time: $v_{i+1/2}(t) = v_{i+1/2}(t^n) + (t - t^n)(u_{i+1} - u_i)$. -/
theorem gcl1DGeometricVolume_linearTrajectory (xLeftN xRightN uLeft uRight tN t : ℝ) :
    gcl1DGeometricVolume (linearTrajectory1D xLeftN uLeft tN t)
      (linearTrajectory1D xRightN uRight tN t) =
      gcl1DGeometricVolume xLeftN xRightN + (t - tN) * (uRight - uLeft) := by
  simp only [gcl1DGeometricVolume_def, linearTrajectory1D_def]
  ring

/-- One-dimensional GCL consistency (Section 6.1, lines 502–510): if
$\tilde{v}_{i+1/2}^n = x_{i+1}^n - x_i^n$ and $x_k^{n+1} = x_k^n + \Delta t u_k$, then the
updated geometric volume $v_{i+1/2}(x_i^{n+1}, x_{i+1}^{n+1})$ coincides identically with the
algebraic GCL volume $\tilde{v}_{i+1/2}^{n+1}$. -/
theorem gcl1D_consistent {vTildeN xLeftN xRightN xLeftNext xRightNext dt uLeft uRight : ℝ}
    (hvInit : vTildeN = gcl1DGeometricVolume xLeftN xRightN)
    (hxLeft : xLeftNext = xLeftN + dt * uLeft)
    (hxRight : xRightNext = xRightN + dt * uRight) :
    gcl1DGeometricVolume xLeftNext xRightNext =
      gcl1DAlgebraicVolume vTildeN dt uLeft uRight := by
  simp [hvInit, hxLeft, hxRight]
  ring

/-- Trajectory form of 1D GCL consistency: evaluating `gcl1DGeometricVolume` along
`linearTrajectory1D` at $t = t^n + \Delta t$ reproduces `gcl1DAlgebraicVolume`. -/
theorem gcl1D_consistent_trajectory (xLeftN xRightN uLeft uRight tN dt : ℝ) :
    gcl1DGeometricVolume (linearTrajectory1D xLeftN uLeft tN (tN + dt))
      (linearTrajectory1D xRightN uRight tN (tN + dt)) =
      gcl1DAlgebraicVolume (gcl1DGeometricVolume xLeftN xRightN) dt uLeft uRight := by
  exact gcl1D_consistent rfl (linearTrajectory1D_at_step xLeftN uLeft tN dt)
    (linearTrajectory1D_at_step xRightN uRight tN dt)

end OneDimensionalGCL

section MultiDimensionalGCLRate

/-- Semi-discrete subcell GCL volume rate
$\sum_{p \in \mathcal{P}(c)} \sum_{s_f \in \mathcal{SF}(c, p)} a_{cps_f} \mathbf{u}_p \cdot
\mathbf{n}_{cps_f}$ (Section 6.2, eq. `\label{eq:gcltriag}`). -/
@[expose] def gclSubcellVolumeRate {d : ℕ} {P SF : Type*} (nodes : Finset P)
    (subfaces : P → Finset SF) (area : P → SF → ℝ) (uNode : P → Fin d → ℝ)
    (normal : P → SF → Fin d → ℝ) : ℝ :=
  ∑ p ∈ nodes, ∑ sf ∈ subfaces p, area p sf * ∑ k : Fin d, uNode p k * normal p sf k

@[simp]
theorem gclSubcellVolumeRate_def {d : ℕ} {P SF : Type*} (nodes : Finset P)
    (subfaces : P → Finset SF) (area : P → SF → ℝ) (uNode : P → Fin d → ℝ)
    (normal : P → SF → Fin d → ℝ) :
    gclSubcellVolumeRate nodes subfaces area uNode normal =
      ∑ p ∈ nodes, ∑ sf ∈ subfaces p, area p sf * ∑ k : Fin d, uNode p k * normal p sf k :=
  rfl

/-- Connection between `gclSubcellVolumeRate` and the specific-volume component of the subcell
finite-volume flux sum in `Discretization.lean` (Section 5.1, eq. `(14)` and Section 6.2,
eq. `\label{eq:gcltriag}`). -/
theorem gclSubcellVolumeRate_eq_neg_subcellNormalFlux_specVol {d : ℕ} {P SF : Type*}
    (nodes : Finset P) (subfaces : P → Finset SF)
    (area : P → SF → ℝ) (uNode : P → Fin d → ℝ) (pSub : P → SF → ℝ)
    (normal : P → SF → Fin d → ℝ) :
    gclSubcellVolumeRate nodes subfaces area uNode normal =
      -(∑ p ∈ nodes, ∑ sf ∈ subfaces p,
        area p sf • subcellNormalFlux (uNode p) (pSub p sf) (normal p sf)).specVol := by
  rw [gclSubcellVolumeRate_def]
  simp only [ConservedState.sum_specVol, ConservedState.smul_specVol, subcellNormalFlux_specVol,
    mul_neg, Finset.sum_neg_distrib, neg_neg]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun sf _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- On a 1D interval element with left node $0$ (unit outward normal $-1$) and right node $1$
(unit outward normal $+1$), `gclSubcellVolumeRate` reduces to $u_1 - u_0$. -/
theorem gcl1D_subcellRate_eq (uLeft uRight : ℝ) :
    gclSubcellVolumeRate (d := 1) (Finset.univ : Finset (Fin 2))
      (fun _ ↦ (Finset.univ : Finset Unit)) (fun _ _ ↦ 1)
      (fun p _ ↦ if p = 0 then uLeft else uRight)
      (fun p _ _ ↦ if p = 0 then -1 else 1) = uRight - uLeft := by
  rw [gclSubcellVolumeRate_def]
  simp [Fin.sum_univ_two]
  ring

/-- Second-order SSP-RK2 exactness for time-affine GCL rates (Section 6.2, lines 517–518):
whenever the semi-discrete volume rate satisfies $\frac{\mathrm{d}v_c}{\mathrm{d}t}(s) =
a + (s - t^n) b$, `sspRK2Step` reproduces the exact integral
$v_c^n + \Delta t \, a + \frac{1}{2} \Delta t^2 \, b$. -/
theorem sspRK2_gcl_exact_of_affine (rate : ℝ → ℝ → ℝ) (tN dt vN a b : ℝ)
    (hrate : ∀ s v, rate s v = a + (s - tN) * b) :
    sspRK2Step tN dt rate vN = vN + dt * a + (1 / 2 : ℝ) * dt ^ 2 * b := by
  have hfn : rate = fun s _ ↦ a + (s - tN) • b := by
    funext s v
    simpa [smul_eq_mul] using hrate s v
  rw [hfn, sspRK2Step_affine_rhs]
  simp [smul_eq_mul]

/-- Forward-Euler truncation error on time-affine GCL rates (Section 6.2, line 518):
when $\frac{\mathrm{d}v_c}{\mathrm{d}t}(s) = a + (s - t^n) b$, `sspRK2Step` and
`forwardEulerStep` differ by $\frac{1}{2} \Delta t^2 \, b$. -/
theorem forwardEuler_gcl_residual_of_affine (rate : ℝ → ℝ → ℝ) (tN dt vN a b : ℝ)
    (hrate : ∀ s v, rate s v = a + (s - tN) * b) :
    sspRK2Step tN dt rate vN - forwardEulerStep tN dt rate vN =
      (1 / 2 : ℝ) * dt ^ 2 * b := by
  have hfn : rate = fun s _ ↦ a + (s - tN) • b := by
    funext s v
    simpa [smul_eq_mul] using hrate s v
  rw [hfn, forwardEulerStep_affine_rhs_residual]
  simp [smul_eq_mul]

end MultiDimensionalGCLRate

section TriangularGCL

/-- Signed geometric area $v_c = \frac{1}{2}(x_1 y_2 - y_1 x_2 + y_1 x_3 - x_1 y_3 +
x_2 y_3 - x_3 y_2)$ of a 2D triangle with counterclockwise vertices $(x_1, y_1)$,
$(x_2, y_2)$, $(x_3, y_3)$ (Appendix, line 809). -/
@[expose] def triangleArea2D (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x₁ * y₂ - y₁ * x₂ + y₁ * x₃ - x₁ * y₃ + x₂ * y₃ - x₃ * y₂)

@[simp]
theorem triangleArea2D_def (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    triangleArea2D x₁ y₁ x₂ y₂ x₃ y₃ =
      (1 / 2 : ℝ) * (x₁ * y₂ - y₁ * x₂ + y₁ * x₃ - x₁ * y₃ + x₂ * y₃ - x₃ * y₂) :=
  rfl

/-- Determinant formula $v_c = \frac{1}{2} \det \begin{pmatrix} 1 & x_1 & y_1 \\ 1 & x_2 & y_2 \\
1 & x_3 & y_3 \end{pmatrix}$ for the triangle geometric volume (Appendix, lines 806–809). -/
theorem triangleArea2D_eq_det (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    triangleArea2D x₁ y₁ x₂ y₂ x₃ y₃ =
      (1 / 2 : ℝ) *
        (Matrix.of ![![(1 : ℝ), x₁, y₁], ![(1 : ℝ), x₂, y₂], ![(1 : ℝ), x₃, y₃]]).det := by
  rw [triangleArea2D_def, Matrix.det_fin_three]
  simp
  ring

/-- Weighted outward normal $\frac{1}{2}(y_b - y_a, x_a - x_b)$ of the half-edge subface attached
to an oriented boundary edge from $(x_a, y_a)$ to $(x_b, y_b)$ (Appendix, lines 789–798). -/
@[expose] def halfEdgeWeightedNormal (xa ya xb yb : ℝ) : ℝ × ℝ :=
  ((1 / 2 : ℝ) * (yb - ya), (1 / 2 : ℝ) * (xa - xb))

@[simp]
theorem halfEdgeWeightedNormal_def (xa ya xb yb : ℝ) :
    halfEdgeWeightedNormal xa ya xb yb =
      ((1 / 2 : ℝ) * (yb - ya), (1 / 2 : ℝ) * (xa - xb)) :=
  rfl

/-- Sum of the two subface weighted normals attached to vertex $1$ of triangle $(1, 2, 3)$:
$\frac{1}{2}(y_1 - y_3, x_3 - x_1) + \frac{1}{2}(y_2 - y_1, x_1 - x_2)$
(Appendix, lines 793–794). -/
@[expose] def triangleSubcellNormalSum (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) : ℝ × ℝ :=
  ((halfEdgeWeightedNormal x₃ y₃ x₁ y₁).1 + (halfEdgeWeightedNormal x₁ y₁ x₂ y₂).1,
   (halfEdgeWeightedNormal x₃ y₃ x₁ y₁).2 + (halfEdgeWeightedNormal x₁ y₁ x₂ y₂).2)

/-- Simplification of `triangleSubcellNormalSum` at vertex $1$ to
$\frac{1}{2}(y_2 - y_3, x_3 - x_2) = (\partial v_c / \partial x_1, \partial v_c / \partial y_1)$
(Appendix, lines 799, 817–818). -/
theorem triangleSubcellNormalSum_eq (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    triangleSubcellNormalSum x₁ y₁ x₂ y₂ x₃ y₃ =
      ((1 / 2 : ℝ) * (y₂ - y₃), (1 / 2 : ℝ) * (x₃ - x₂)) := by
  ext <;> simp [triangleSubcellNormalSum, halfEdgeWeightedNormal] <;> ring

/-- Cyclic permutation at vertex $2$: the two subface weighted normals sum to
$\frac{1}{2}(y_3 - y_1, x_1 - x_3) = (\partial v_c / \partial x_2, \partial v_c / \partial y_2)$
(Appendix, lines 795–796, 800, 817–818). -/
theorem triangleSubcellNormalSum_vertex2 (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    triangleSubcellNormalSum x₂ y₂ x₃ y₃ x₁ y₁ =
      ((1 / 2 : ℝ) * (y₃ - y₁), (1 / 2 : ℝ) * (x₁ - x₃)) :=
  triangleSubcellNormalSum_eq x₂ y₂ x₃ y₃ x₁ y₁

/-- Cyclic permutation at vertex $3$: the two subface weighted normals sum to
$\frac{1}{2}(y_1 - y_2, x_2 - x_1) = (\partial v_c / \partial x_3, \partial v_c / \partial y_3)$
(Appendix, lines 797–798, 801, 817–818). -/
theorem triangleSubcellNormalSum_vertex3 (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    triangleSubcellNormalSum x₃ y₃ x₁ y₁ x₂ y₂ =
      ((1 / 2 : ℝ) * (y₁ - y₂), (1 / 2 : ℝ) * (x₂ - x₁)) :=
  triangleSubcellNormalSum_eq x₃ y₃ x₁ y₁ x₂ y₂

/-- Semi-discrete subcell GCL volume rate $\sum_{p=1}^3 \sum_{s_f} a_{cps_f} \mathbf{u}_p \cdot
\mathbf{n}_{cps_f}$ on a triangle (Section 6.2, eq. `\label{eq:gcltriag}` and Appendix,
lines 784–801). -/
@[expose] def triangleGCLRate (x₁ y₁ x₂ y₂ x₃ y₃ ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (ux₁ * (y₂ - y₃) + uy₁ * (x₃ - x₂) +
     ux₂ * (y₃ - y₁) + uy₂ * (x₁ - x₃) +
     ux₃ * (y₁ - y₂) + uy₃ * (x₂ - x₁))

@[simp]
theorem triangleGCLRate_def (x₁ y₁ x₂ y₂ x₃ y₃ ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ : ℝ) :
    triangleGCLRate x₁ y₁ x₂ y₂ x₃ y₃ ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ =
      (1 / 2 : ℝ) *
        (ux₁ * (y₂ - y₃) + uy₁ * (x₃ - x₂) +
         ux₂ * (y₃ - y₁) + uy₂ * (x₁ - x₃) +
         ux₃ * (y₁ - y₂) + uy₃ * (x₂ - x₁)) :=
  rfl

/-- Expansion of `triangleGCLRate` into the six subface dot products around the three triangle
vertices (Appendix, lines 793–798). -/
theorem triangleGCLRate_eq_subface_sum (x₁ y₁ x₂ y₂ x₃ y₃ ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ : ℝ) :
    triangleGCLRate x₁ y₁ x₂ y₂ x₃ y₃ ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ =
      (ux₁ * (triangleSubcellNormalSum x₁ y₁ x₂ y₂ x₃ y₃).1 +
       uy₁ * (triangleSubcellNormalSum x₁ y₁ x₂ y₂ x₃ y₃).2) +
      (ux₂ * (triangleSubcellNormalSum x₂ y₂ x₃ y₃ x₁ y₁).1 +
       uy₂ * (triangleSubcellNormalSum x₂ y₂ x₃ y₃ x₁ y₁).2) +
      (ux₃ * (triangleSubcellNormalSum x₃ y₃ x₁ y₁ x₂ y₂).1 +
       uy₃ * (triangleSubcellNormalSum x₃ y₃ x₁ y₁ x₂ y₂).2) := by
  rw [triangleGCLRate_def, triangleSubcellNormalSum_eq, triangleSubcellNormalSum_vertex2,
    triangleSubcellNormalSum_vertex3]
  ring

/-- Algebraic volume change $\tilde{v}_c^{n+1} - \tilde{v}_c^n$ on a triangle computed from
nodal displacements $\Delta x_p = x_p^{n+1} - x_p^n$ and $\Delta y_p = y_p^{n+1} - y_p^n$
(Appendix, eq. `\label{eq:algvol}`, lines 799–801). -/
@[expose] def triangleAlgebraicVolumeChange
    (x₁N y₁N x₂N y₂N x₃N y₃N x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((x₁Next - x₁N) * (y₂N - y₃N) + (y₁Next - y₁N) * (x₃N - x₂N) +
     (x₂Next - x₂N) * (y₃N - y₁N) + (y₂Next - y₂N) * (x₁N - x₃N) +
     (x₃Next - x₃N) * (y₁N - y₂N) + (y₃Next - y₃N) * (x₂N - x₁N))

@[simp]
theorem triangleAlgebraicVolumeChange_def
    (x₁N y₁N x₂N y₂N x₃N y₃N x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next : ℝ) :
    triangleAlgebraicVolumeChange x₁N y₁N x₂N y₂N x₃N y₃N
      x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next =
      (1 / 2 : ℝ) *
        ((x₁Next - x₁N) * (y₂N - y₃N) + (y₁Next - y₁N) * (x₃N - x₂N) +
         (x₂Next - x₂N) * (y₃N - y₁N) + (y₂Next - y₂N) * (x₁N - x₃N) +
         (x₃Next - x₃N) * (y₁N - y₂N) + (y₃Next - y₃N) * (x₂N - x₁N)) :=
  rfl

/-- Under a forward-Euler coordinate update $x_p^{n+1} = x_p^n + \Delta t u_p^x$,
$y_p^{n+1} = y_p^n + \Delta t u_p^y$, `triangleAlgebraicVolumeChange` equals
$\Delta t \cdot \mathrm{triangleGCLRate}$. -/
theorem triangleAlgebraicVolumeChange_of_linear_step
    {x₁N y₁N x₂N y₂N x₃N y₃N x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next
     dt ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ : ℝ}
    (hx₁ : x₁Next = x₁N + dt * ux₁) (hy₁ : y₁Next = y₁N + dt * uy₁)
    (hx₂ : x₂Next = x₂N + dt * ux₂) (hy₂ : y₂Next = y₂N + dt * uy₂)
    (hx₃ : x₃Next = x₃N + dt * ux₃) (hy₃ : y₃Next = y₃N + dt * uy₃) :
    triangleAlgebraicVolumeChange x₁N y₁N x₂N y₂N x₃N y₃N
      x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next =
      dt * triangleGCLRate x₁N y₁N x₂N y₂N x₃N y₃N ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ := by
  rw [hx₁, hy₁, hx₂, hy₂, hx₃, hy₃, triangleAlgebraicVolumeChange_def, triangleGCLRate_def]
  ring

/-- Exact geometric-versus-algebraic volume change identity for a triangle under linear nodal
motion $x_p^{n+1} = x_p^n + \Delta t u_p^x$, $y_p^{n+1} = y_p^n + \Delta t u_p^y$
(Appendix, lines 822–838):
$$v_c^{n+1} - v_c^n = \tilde{v}_c^{n+1} - \tilde{v}_c^n + \frac{1}{2}(\Delta t)^2 \bigl(
u_1^x(u_2^y - u_3^y) + u_2^x(u_3^y - u_1^y) + u_3^x(u_1^y - u_2^y)\bigr).$$ -/
theorem triangleGeometricVolumeChange_eq
    {x₁N y₁N x₂N y₂N x₃N y₃N x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next
     dt ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ : ℝ}
    (hx₁ : x₁Next = x₁N + dt * ux₁) (hy₁ : y₁Next = y₁N + dt * uy₁)
    (hx₂ : x₂Next = x₂N + dt * ux₂) (hy₂ : y₂Next = y₂N + dt * uy₂)
    (hx₃ : x₃Next = x₃N + dt * ux₃) (hy₃ : y₃Next = y₃N + dt * uy₃) :
    triangleArea2D x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next -
      triangleArea2D x₁N y₁N x₂N y₂N x₃N y₃N =
      triangleAlgebraicVolumeChange x₁N y₁N x₂N y₂N x₃N y₃N
        x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next +
      (1 / 2 : ℝ) * dt ^ 2 *
        (ux₁ * (uy₂ - uy₃) + ux₂ * (uy₃ - uy₁) + ux₃ * (uy₁ - uy₂)) := by
  rw [hx₁, hy₁, hx₂, hy₂, hx₃, hy₃, triangleArea2D_def, triangleArea2D_def,
    triangleAlgebraicVolumeChange_def]
  ring

/-- Forward-Euler GCL consistency for pure translations of a triangle (Appendix, line 838):
when all three vertices move with the same velocity $(u^x, u^y)$, the quadratic discrepancy
vanishes and $v_c^{n+1} - v_c^n = \tilde{v}_c^{n+1} - \tilde{v}_c^n$. -/
theorem triangleGCL_forwardEuler_translation
    {x₁N y₁N x₂N y₂N x₃N y₃N x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next dt ux uy : ℝ}
    (hx₁ : x₁Next = x₁N + dt * ux) (hy₁ : y₁Next = y₁N + dt * uy)
    (hx₂ : x₂Next = x₂N + dt * ux) (hy₂ : y₂Next = y₂N + dt * uy)
    (hx₃ : x₃Next = x₃N + dt * ux) (hy₃ : y₃Next = y₃N + dt * uy) :
    triangleArea2D x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next -
      triangleArea2D x₁N y₁N x₂N y₂N x₃N y₃N =
      triangleAlgebraicVolumeChange x₁N y₁N x₂N y₂N x₃N y₃N
        x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next := by
  rw [triangleGeometricVolumeChange_eq hx₁ hy₁ hx₂ hy₂ hx₃ hy₃]
  ring

/-- Explicit counterexample showing failure of forward-Euler GCL consistency on a non-translating
triangle (Section 6.2, line 518 and Appendix, line 838): for $\Delta t = 1$ and nodal velocities
$\mathbf{u}_1 = (0, 0)$, $\mathbf{u}_2 = (1, 0)$, $\mathbf{u}_3 = (0, 1)$, the geometric volume
change exceeds the algebraic forward-Euler volume change by $\frac{1}{2} \neq 0$. -/
theorem triangleGCL_forwardEuler_rotation_ne (x₁N y₁N x₂N y₂N x₃N y₃N : ℝ) :
    triangleArea2D (x₁N + 1 * 0) (y₁N + 1 * 0) (x₂N + 1 * 1) (y₂N + 1 * 0)
      (x₃N + 1 * 0) (y₃N + 1 * 1) - triangleArea2D x₁N y₁N x₂N y₂N x₃N y₃N ≠
      triangleAlgebraicVolumeChange x₁N y₁N x₂N y₂N x₃N y₃N
        (x₁N + 1 * 0) (y₁N + 1 * 0) (x₂N + 1 * 1) (y₂N + 1 * 0)
        (x₃N + 1 * 0) (y₃N + 1 * 1) := by
  rw [triangleGeometricVolumeChange_eq rfl rfl rfl rfl rfl rfl]
  norm_num

/-- Evaluating `triangleGCLRate` along linear nodal trajectories $x_p(s) = x_p^n + (s - t^n) u_p^x$,
$y_p(s) = y_p^n + (s - t^n) u_p^y$ yields an exact affine function of $s$
(Section 6.2, line 517). -/
theorem triangleGCLRate_linearTrajectory
    (x₁N y₁N x₂N y₂N x₃N y₃N ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ tN s : ℝ) :
    triangleGCLRate
      (linearTrajectory1D x₁N ux₁ tN s) (linearTrajectory1D y₁N uy₁ tN s)
      (linearTrajectory1D x₂N ux₂ tN s) (linearTrajectory1D y₂N uy₂ tN s)
      (linearTrajectory1D x₃N ux₃ tN s) (linearTrajectory1D y₃N uy₃ tN s)
      ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ =
      triangleGCLRate x₁N y₁N x₂N y₂N x₃N y₃N ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ +
        (s - tN) * (ux₁ * (uy₂ - uy₃) + ux₂ * (uy₃ - uy₁) + ux₃ * (uy₁ - uy₂)) := by
  simp only [triangleGCLRate_def, linearTrajectory1D_def]
  ring

/-- Unconditional GCL consistency of SSP-RK2 for triangles under linear nodal motion
(Section 6.2, line 517 and Appendix, line 838): integrating the trajectory-evaluated triangle
GCL rate with `sspRK2Step` reproduces the exact geometric volume $v_c^{n+1}$ for arbitrary
nodal velocities $(\mathbf{u}_1, \mathbf{u}_2, \mathbf{u}_3)$ and time step $\Delta t$. -/
theorem triangleGCL_sspRK2_consistent
    (x₁N y₁N x₂N y₂N x₃N y₃N ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ tN dt : ℝ) :
    sspRK2Step tN dt
      (fun s _ ↦ triangleGCLRate
        (linearTrajectory1D x₁N ux₁ tN s) (linearTrajectory1D y₁N uy₁ tN s)
        (linearTrajectory1D x₂N ux₂ tN s) (linearTrajectory1D y₂N uy₂ tN s)
        (linearTrajectory1D x₃N ux₃ tN s) (linearTrajectory1D y₃N uy₃ tN s)
        ux₁ uy₁ ux₂ uy₂ ux₃ uy₃)
      (triangleArea2D x₁N y₁N x₂N y₂N x₃N y₃N) =
      triangleArea2D (x₁N + dt * ux₁) (y₁N + dt * uy₁)
        (x₂N + dt * ux₂) (y₂N + dt * uy₂)
        (x₃N + dt * ux₃) (y₃N + dt * uy₃) := by
  rw [sspRK2_gcl_exact_of_affine _ tN dt _
    (triangleGCLRate x₁N y₁N x₂N y₂N x₃N y₃N ux₁ uy₁ ux₂ uy₂ ux₃ uy₃)
    (ux₁ * (uy₂ - uy₃) + ux₂ * (uy₃ - uy₁) + ux₃ * (uy₁ - uy₂))
    (fun s _ ↦ triangleGCLRate_linearTrajectory
      x₁N y₁N x₂N y₂N x₃N y₃N ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ tN s)]
  have hgeom := triangleGeometricVolumeChange_eq
    (x₁N := x₁N) (y₁N := y₁N) (x₂N := x₂N) (y₂N := y₂N) (x₃N := x₃N) (y₃N := y₃N)
    (dt := dt) (ux₁ := ux₁) (uy₁ := uy₁) (ux₂ := ux₂) (uy₂ := uy₂) (ux₃ := ux₃) (uy₃ := uy₃)
    rfl rfl rfl rfl rfl rfl
  rw [triangleAlgebraicVolumeChange_of_linear_step rfl rfl rfl rfl rfl rfl] at hgeom
  linarith

end TriangularGCL

section QuadrilateralGCL

/-- Signed geometric area
$v_c = \frac{1}{2}(x_1 y_2 - x_1 y_4 - x_2 y_1 + x_2 y_3 - x_3 y_2 + x_3 y_4 + x_4 y_1 - x_4 y_3)$
of a straight-edged 2D quadrilateral with counterclockwise vertices $(x_1, y_1)$, $(x_2, y_2)$,
$(x_3, y_3)$, $(x_4, y_4)$ (Appendix Theorem, line 846). -/
@[expose] def quadArea2D (x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (x₁ * y₂ - x₁ * y₄ - x₂ * y₁ + x₂ * y₃ - x₃ * y₂ + x₃ * y₄ + x₄ * y₁ - x₄ * y₃)

@[simp]
theorem quadArea2D_def (x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : ℝ) :
    quadArea2D x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ =
      (1 / 2 : ℝ) *
        (x₁ * y₂ - x₁ * y₄ - x₂ * y₁ + x₂ * y₃ - x₃ * y₂ + x₃ * y₄ + x₄ * y₁ - x₄ * y₃) :=
  rfl

/-- Determinant formula
$v_c = \frac{1}{2} \det \begin{pmatrix} 1 & 0 & x_1 & y_1 \\ 1 & 1 & x_2 & y_2 \\
1 & 0 & x_3 & y_3 \\ 1 & 1 & x_4 & y_4 \end{pmatrix}$
for the geometric volume of a straight-edged quadrilateral (Appendix Theorem, lines 843–846). -/
theorem quadArea2D_eq_det (x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : ℝ) :
    quadArea2D x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ =
      (1 / 2 : ℝ) *
        (Matrix.of ![![(1 : ℝ), 0, x₁, y₁], ![(1 : ℝ), 1, x₂, y₂],
           ![(1 : ℝ), 0, x₃, y₃], ![(1 : ℝ), 1, x₄, y₄]]).det := by
  rw [quadArea2D_def]
  change (1 / 2 : ℝ) *
    (x₁ * y₂ - x₁ * y₄ - x₂ * y₁ + x₂ * y₃ - x₃ * y₂ + x₃ * y₄ + x₄ * y₁ - x₄ * y₃) =
    (1 / 2 : ℝ) * Matrix.det (Matrix.of ![![(1 : ℝ), 0, x₁, y₁], ![(1 : ℝ), 1, x₂, y₂],
      ![(1 : ℝ), 0, x₃, y₃], ![(1 : ℝ), 1, x₄, y₄]] : Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℝ)
  have h12 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have h21 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
  have h22 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have h31 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have h32 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  rw [Matrix.det_succ_column_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, h12, h21, h22, h31, h32]
  ring

/-- Semi-discrete subcell GCL volume rate on a straight-edged quadrilateral
(Appendix Theorem, line 848). -/
@[expose] def quadGCLRate (x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ ux₄ uy₄ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (ux₁ * (y₂ - y₄) + uy₁ * (x₄ - x₂) +
     ux₂ * (y₃ - y₁) + uy₂ * (x₁ - x₃) +
     ux₃ * (y₄ - y₂) + uy₃ * (x₂ - x₄) +
     ux₄ * (y₁ - y₃) + uy₄ * (x₃ - x₁))

@[simp]
theorem quadGCLRate_def (x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ ux₄ uy₄ : ℝ) :
    quadGCLRate x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ ux₄ uy₄ =
      (1 / 2 : ℝ) *
        (ux₁ * (y₂ - y₄) + uy₁ * (x₄ - x₂) +
         ux₂ * (y₃ - y₁) + uy₂ * (x₁ - x₃) +
         ux₃ * (y₄ - y₂) + uy₃ * (x₂ - x₄) +
         ux₄ * (y₁ - y₃) + uy₄ * (x₃ - x₁)) :=
  rfl

/-- Expansion of `quadGCLRate` into the eight subface weighted-normal dot products around the
four quadrilateral vertices. -/
theorem quadGCLRate_eq_subface_sum
    (x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ ux₄ uy₄ : ℝ) :
    quadGCLRate x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ ux₄ uy₄ =
      (ux₁ * ((halfEdgeWeightedNormal x₄ y₄ x₁ y₁).1 +
        (halfEdgeWeightedNormal x₁ y₁ x₂ y₂).1) +
       uy₁ * ((halfEdgeWeightedNormal x₄ y₄ x₁ y₁).2 +
        (halfEdgeWeightedNormal x₁ y₁ x₂ y₂).2)) +
      (ux₂ * ((halfEdgeWeightedNormal x₁ y₁ x₂ y₂).1 +
        (halfEdgeWeightedNormal x₂ y₂ x₃ y₃).1) +
       uy₂ * ((halfEdgeWeightedNormal x₁ y₁ x₂ y₂).2 +
        (halfEdgeWeightedNormal x₂ y₂ x₃ y₃).2)) +
      (ux₃ * ((halfEdgeWeightedNormal x₂ y₂ x₃ y₃).1 +
        (halfEdgeWeightedNormal x₃ y₃ x₄ y₄).1) +
       uy₃ * ((halfEdgeWeightedNormal x₂ y₂ x₃ y₃).2 +
        (halfEdgeWeightedNormal x₃ y₃ x₄ y₄).2)) +
      (ux₄ * ((halfEdgeWeightedNormal x₃ y₃ x₄ y₄).1 +
        (halfEdgeWeightedNormal x₄ y₄ x₁ y₁).1) +
       uy₄ * ((halfEdgeWeightedNormal x₃ y₃ x₄ y₄).2 +
        (halfEdgeWeightedNormal x₄ y₄ x₁ y₁).2)) := by
  simp only [quadGCLRate_def, halfEdgeWeightedNormal_def]
  ring

/-- Algebraic volume change $\tilde{v}_c^{n+1} - \tilde{v}_c^n$ on a straight-edged quadrilateral
computed via eq. `\label{eq:algvol}` (Appendix Theorem, line 848). -/
@[expose] def quadAlgebraicVolumeChange
    (x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N
     x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next x₄Next y₄Next : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((x₁Next - x₁N) * (y₂N - y₄N) + (y₁Next - y₁N) * (x₄N - x₂N) +
     (x₂Next - x₂N) * (y₃N - y₁N) + (y₂Next - y₂N) * (x₁N - x₃N) +
     (x₃Next - x₃N) * (y₄N - y₂N) + (y₃Next - y₃N) * (x₂N - x₄N) +
     (x₄Next - x₄N) * (y₁N - y₃N) + (y₄Next - y₄N) * (x₃N - x₁N))

@[simp]
theorem quadAlgebraicVolumeChange_def
    (x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N
     x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next x₄Next y₄Next : ℝ) :
    quadAlgebraicVolumeChange x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N
      x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next x₄Next y₄Next =
      (1 / 2 : ℝ) *
        ((x₁Next - x₁N) * (y₂N - y₄N) + (y₁Next - y₁N) * (x₄N - x₂N) +
         (x₂Next - x₂N) * (y₃N - y₁N) + (y₂Next - y₂N) * (x₁N - x₃N) +
         (x₃Next - x₃N) * (y₄N - y₂N) + (y₃Next - y₃N) * (x₂N - x₄N) +
         (x₄Next - x₄N) * (y₁N - y₃N) + (y₄Next - y₄N) * (x₃N - x₁N)) :=
  rfl

/-- Under a forward-Euler coordinate update $x_p^{n+1} = x_p^n + \Delta t u_p^x$,
$y_p^{n+1} = y_p^n + \Delta t u_p^y$, `quadAlgebraicVolumeChange` equals
$\Delta t \cdot \mathrm{quadGCLRate}$. -/
theorem quadAlgebraicVolumeChange_of_linear_step
    {x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N
     x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next x₄Next y₄Next
     dt ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ ux₄ uy₄ : ℝ}
    (hx₁ : x₁Next = x₁N + dt * ux₁) (hy₁ : y₁Next = y₁N + dt * uy₁)
    (hx₂ : x₂Next = x₂N + dt * ux₂) (hy₂ : y₂Next = y₂N + dt * uy₂)
    (hx₃ : x₃Next = x₃N + dt * ux₃) (hy₃ : y₃Next = y₃N + dt * uy₃)
    (hx₄ : x₄Next = x₄N + dt * ux₄) (hy₄ : y₄Next = y₄N + dt * uy₄) :
    quadAlgebraicVolumeChange x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N
      x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next x₄Next y₄Next =
      dt * quadGCLRate x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N
        ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ ux₄ uy₄ := by
  rw [hx₁, hy₁, hx₂, hy₂, hx₃, hy₃, hx₄, hy₄, quadAlgebraicVolumeChange_def, quadGCLRate_def]
  ring

/-- Exact geometric-versus-algebraic volume change identity for a straight-edged quadrilateral
under linear nodal motion $x_p^{n+1} = x_p^n + \Delta t u_p^x$,
$y_p^{n+1} = y_p^n + \Delta t u_p^y$ (Appendix Theorem, lines 840–849):
$$v_c^{n+1} - v_c^n = \tilde{v}_c^{n+1} - \tilde{v}_c^n + \frac{1}{2}(\Delta t)^2 \bigl(
(u_1^x - u_3^x)(u_2^y - u_4^y) - (u_2^x - u_4^x)(u_1^y - u_3^y)\bigr).$$ -/
theorem quadGeometricVolumeChange_eq
    {x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N
     x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next x₄Next y₄Next
     dt ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ ux₄ uy₄ : ℝ}
    (hx₁ : x₁Next = x₁N + dt * ux₁) (hy₁ : y₁Next = y₁N + dt * uy₁)
    (hx₂ : x₂Next = x₂N + dt * ux₂) (hy₂ : y₂Next = y₂N + dt * uy₂)
    (hx₃ : x₃Next = x₃N + dt * ux₃) (hy₃ : y₃Next = y₃N + dt * uy₃)
    (hx₄ : x₄Next = x₄N + dt * ux₄) (hy₄ : y₄Next = y₄N + dt * uy₄) :
    quadArea2D x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next x₄Next y₄Next -
      quadArea2D x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N =
      quadAlgebraicVolumeChange x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N
        x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next x₄Next y₄Next +
      (1 / 2 : ℝ) * dt ^ 2 *
        ((ux₁ - ux₃) * (uy₂ - uy₄) - (ux₂ - ux₄) * (uy₁ - uy₃)) := by
  rw [hx₁, hy₁, hx₂, hy₂, hx₃, hy₃, hx₄, hy₄, quadArea2D_def, quadArea2D_def,
    quadAlgebraicVolumeChange_def]
  ring

/-- Forward-Euler GCL consistency for pure translations of a straight-edged quadrilateral:
when all four vertices share the same velocity $(u^x, u^y)$, the quadratic discrepancy vanishes
and $v_c^{n+1} - v_c^n = \tilde{v}_c^{n+1} - \tilde{v}_c^n$. -/
theorem quadGCL_forwardEuler_translation
    {x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N
     x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next x₄Next y₄Next dt ux uy : ℝ}
    (hx₁ : x₁Next = x₁N + dt * ux) (hy₁ : y₁Next = y₁N + dt * uy)
    (hx₂ : x₂Next = x₂N + dt * ux) (hy₂ : y₂Next = y₂N + dt * uy)
    (hx₃ : x₃Next = x₃N + dt * ux) (hy₃ : y₃Next = y₃N + dt * uy)
    (hx₄ : x₄Next = x₄N + dt * ux) (hy₄ : y₄Next = y₄N + dt * uy) :
    quadArea2D x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next x₄Next y₄Next -
      quadArea2D x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N =
      quadAlgebraicVolumeChange x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N
        x₁Next y₁Next x₂Next y₂Next x₃Next y₃Next x₄Next y₄Next := by
  rw [quadGeometricVolumeChange_eq hx₁ hy₁ hx₂ hy₂ hx₃ hy₃ hx₄ hy₄]
  ring

/-- Explicit counterexample showing failure of forward-Euler GCL consistency on a non-translating
quadrilateral: for $\Delta t = 1$ and nodal velocities $\mathbf{u}_1 = (1, 0)$,
$\mathbf{u}_2 = (0, 1)$, $\mathbf{u}_3 = (-1, 0)$, $\mathbf{u}_4 = (0, -1)$, the geometric
volume change exceeds the algebraic volume change by $2 \neq 0$. -/
theorem quadGCL_forwardEuler_rotation_ne (x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N : ℝ) :
    quadArea2D (x₁N + 1 * 1) (y₁N + 1 * 0) (x₂N + 1 * 0) (y₂N + 1 * 1)
      (x₃N + 1 * (-1)) (y₃N + 1 * 0) (x₄N + 1 * 0) (y₄N + 1 * (-1)) -
      quadArea2D x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N ≠
      quadAlgebraicVolumeChange x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N
        (x₁N + 1 * 1) (y₁N + 1 * 0) (x₂N + 1 * 0) (y₂N + 1 * 1)
        (x₃N + 1 * (-1)) (y₃N + 1 * 0) (x₄N + 1 * 0) (y₄N + 1 * (-1)) := by
  rw [quadGeometricVolumeChange_eq rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num

/-- Evaluating `quadGCLRate` along linear nodal trajectories $x_p(s) = x_p^n + (s - t^n) u_p^x$,
$y_p(s) = y_p^n + (s - t^n) u_p^y$ yields an exact affine function of $s$
(Section 6.2, line 517 and Appendix Theorem, line 848). -/
theorem quadGCLRate_linearTrajectory
    (x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ ux₄ uy₄ tN s : ℝ) :
    quadGCLRate
      (linearTrajectory1D x₁N ux₁ tN s) (linearTrajectory1D y₁N uy₁ tN s)
      (linearTrajectory1D x₂N ux₂ tN s) (linearTrajectory1D y₂N uy₂ tN s)
      (linearTrajectory1D x₃N ux₃ tN s) (linearTrajectory1D y₃N uy₃ tN s)
      (linearTrajectory1D x₄N ux₄ tN s) (linearTrajectory1D y₄N uy₄ tN s)
      ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ ux₄ uy₄ =
      quadGCLRate x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ ux₄ uy₄ +
        (s - tN) * ((ux₁ - ux₃) * (uy₂ - uy₄) - (ux₂ - ux₄) * (uy₁ - uy₃)) := by
  simp only [quadGCLRate_def, linearTrajectory1D_def]
  ring

/-- Unconditional GCL consistency of SSP-RK2 for straight-edged quadrilaterals under linear
nodal motion (Appendix Theorem, lines 840–849): integrating the trajectory-evaluated
quadrilateral GCL rate with `sspRK2Step` reproduces the exact geometric volume $v_c^{n+1}$ for
arbitrary nodal velocities and time step $\Delta t$. -/
theorem quadGCL_sspRK2_consistent
    (x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ ux₄ uy₄ tN dt : ℝ) :
    sspRK2Step tN dt
      (fun s _ ↦ quadGCLRate
        (linearTrajectory1D x₁N ux₁ tN s) (linearTrajectory1D y₁N uy₁ tN s)
        (linearTrajectory1D x₂N ux₂ tN s) (linearTrajectory1D y₂N uy₂ tN s)
        (linearTrajectory1D x₃N ux₃ tN s) (linearTrajectory1D y₃N uy₃ tN s)
        (linearTrajectory1D x₄N ux₄ tN s) (linearTrajectory1D y₄N uy₄ tN s)
        ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ ux₄ uy₄)
      (quadArea2D x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N) =
      quadArea2D (x₁N + dt * ux₁) (y₁N + dt * uy₁)
        (x₂N + dt * ux₂) (y₂N + dt * uy₂)
        (x₃N + dt * ux₃) (y₃N + dt * uy₃)
        (x₄N + dt * ux₄) (y₄N + dt * uy₄) := by
  rw [sspRK2_gcl_exact_of_affine _ tN dt _
    (quadGCLRate x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ ux₄ uy₄)
    ((ux₁ - ux₃) * (uy₂ - uy₄) - (ux₂ - ux₄) * (uy₁ - uy₃))
    (fun s _ ↦ quadGCLRate_linearTrajectory
      x₁N y₁N x₂N y₂N x₃N y₃N x₄N y₄N ux₁ uy₁ ux₂ uy₂ ux₃ uy₃ ux₄ uy₄ tN s)]
  have hgeom := quadGeometricVolumeChange_eq
    (x₁N := x₁N) (y₁N := y₁N) (x₂N := x₂N) (y₂N := y₂N)
    (x₃N := x₃N) (y₃N := y₃N) (x₄N := x₄N) (y₄N := y₄N)
    (dt := dt) (ux₁ := ux₁) (uy₁ := uy₁) (ux₂ := ux₂) (uy₂ := uy₂)
    (ux₃ := ux₃) (uy₃ := uy₃) (ux₄ := ux₄) (uy₄ := uy₄)
    rfl rfl rfl rfl rfl rfl rfl rfl
  rw [quadAlgebraicVolumeChange_of_linear_step rfl rfl rfl rfl rfl rfl rfl rfl] at hgeom
  linarith

end QuadrilateralGCL

end Papers.arxiv_2510_25395
