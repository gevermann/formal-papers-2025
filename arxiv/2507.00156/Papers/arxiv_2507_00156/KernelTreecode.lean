module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Siebor and Svetlana Tlupova,
   "Localized evaluation and fast summation in the extrapolated regularization method for
   integrals in Stokes flow", arXiv:2507.00156 (v1), https://arxiv.org/abs/2507.00156v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BarycentricLagrange
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2507_00156.StokesRegularization

/-!
# Kernel-Independent Treecode, Subtracted Modified Weights, and Octree MAC Traversal

This module formalizes the three-dimensional kernel-independent treecode (KITC) fast summation
algorithm used in the localized extrapolated regularization method of Siebor and Tlupova
(`arXiv:2507.00156v1`) under standard Lean axioms. Source quadrature points are enclosed in
axis-aligned rectangular boxes in $\mathbb{R}^3$ and partitioned recursively into an eight-child
octree. Well-separated target-cluster pairs satisfying the multipole acceptance criterion
$r_c / R \le \theta$ ($\theta < 1$) are approximated via three-dimensional tensor-product
barycentric Lagrange interpolation at Chebyshev–Lobatto nodes with Salzer weights, reducing
far-field interactions to target-independent precomputed modified weights ($6$ per cluster for the
subtracted Stokeslet single-layer sum and $12$ per cluster for the subtracted stresslet
double-layer sum).

## Main declarations

* `Papers.arxiv_2507_00156.AxisBox3`, `Papers.arxiv_2507_00156.unitCubeBox3`,
  `Papers.arxiv_2507_00156.macAccepted`,
  `Papers.arxiv_2507_00156.one_sub_mul_norm_le_norm_of_macAccepted`,
  `Papers.arxiv_2507_00156.abs_stokesletKernel_le_of_macAccepted`,
  `Papers.arxiv_2507_00156.abs_stressletKernel_le_of_macAccepted`: axis-aligned 3D boxes, tight
  Euclidean radius attainment, unit-cube benchmark, MAC well-separation, and uniform kernel bounds.
* `Papers.arxiv_2507_00156.boxChebyshevCoord`, `Papers.arxiv_2507_00156.boxChebyshevPoint`,
  `Papers.arxiv_2507_00156.card_chebyshevMultiIndex`,
  `Papers.arxiv_2507_00156.card_image_boxChebyshevPoint`,
  `Papers.arxiv_2507_00156.boxBarycentricBasis1D`,
  `Papers.arxiv_2507_00156.boxBarycentricBasis1D_eq_eval_basis`,
  `Papers.arxiv_2507_00156.boxTensorBasis3D`: mapped Chebyshev–Lobatto nodes, `(p + 1)^3` node
  cardinality, affine Salzer barycentric basis equivalence, Kronecker delta, partition of unity,
  and monomial reproduction.
* `Papers.arxiv_2507_00156.particleClusterSum`, `Papers.arxiv_2507_00156.kitcModifiedWeight`,
  `Papers.arxiv_2507_00156.kitcKernelInterp`, `Papers.arxiv_2507_00156.kitcClusterApprox`,
  `Papers.arxiv_2507_00156.kitcClusterApprox_eq_particleClusterSum_interp`,
  `Papers.arxiv_2507_00156.abs_particleClusterSum_sub_kitcClusterApprox_le`: KITC modified
  weights, exact Fubini identity, polynomial exactness, and error transfer.
* `Papers.arxiv_2507_00156.stokesletModWeightF`, `Papers.arxiv_2507_00156.stokesletModWeightN`,
  `Papers.arxiv_2507_00156.stokesletSubtracted_kitc_eq_six_weights`,
  `Papers.arxiv_2507_00156.stressletModWeightQN`, `Papers.arxiv_2507_00156.stressletModWeightN`,
  `Papers.arxiv_2507_00156.stressletSubtracted_kitc_eq_twelve_weights`: 6-weight subtracted
  Stokeslet and 12-weight subtracted stresslet precomputation identities.
* `Papers.arxiv_2507_00156.card_octants`, `Papers.arxiv_2507_00156.AxisBox3.octantChild`,
  `Papers.arxiv_2507_00156.OctreeCluster`,
  `Papers.arxiv_2507_00156.OctreeCluster.IsOctreePartition`,
  `Papers.arxiv_2507_00156.OctreeCluster.HasBoundedLeaves`,
  `Papers.arxiv_2507_00156.OctreeCluster.evalTreecode`: eight-child octant subdivision, recursive
  MAC traversal, active far-cluster / near-leaf decomposition, error bound, and exactness.

## Source correspondence

* `\subsection{Fast summation using the kernel-independent treecode}` (`\label{subsec:treecode}`,
  lines 229–270 of `local_extrap_reg.tex`):
  - `\label{MAC}`, Fig. `\ref{target-cluster}`: `AxisBox3`, `macAccepted`,
    `one_sub_mul_norm_le_norm_of_macAccepted`, `abs_stokesletKernel_le_of_macAccepted`,
    `abs_stressletKernel_le_of_macAccepted`.
  - `\label{particle-cluster}`, Eq. `(21)`, `\label{mod_weights}`:
    `boxChebyshevCoord`, `boxChebyshevPoint`, `boxBarycentricBasis1D`, `boxTensorBasis3D`,
    `particleClusterSum`, `kitcModifiedWeight`, `kitcKernelInterp`, `kitcClusterApprox`.
  - Subtracted modified weights and octree MAC traversal (lines 232–237, 266–268):
    `stokesletModWeightF`, `stokesletModWeightN`, `stressletModWeightQN`, `stressletModWeightN`,
    `AxisBox3.octantChild`, `OctreeCluster`, `OctreeCluster.evalTreecode`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00156

open scoped Polynomial

private abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Axis-aligned 3D cluster boxes and the multipole acceptance criterion -/

/-- Axis-aligned rectangular box $\prod_{d=0}^2 [\ell_d, u_d] \subset \mathbb{R}^3$ representing
the bounding box of a three-dimensional source cluster. -/
@[ext]
structure AxisBox3 where
  /-- Coordinatewise lower bounds $\ell_d$ ($d \in \{0, 1, 2\}$). -/
  lower : Fin 3 → ℝ
  /-- Coordinatewise upper bounds $u_d$ ($d \in \{0, 1, 2\}$). -/
  upper : Fin 3 → ℝ

/-- Coordinatewise ordering predicate $\ell_d \le u_d$ for all $d \in \{0, 1, 2\}$. -/
def AxisBox3.IsOrdered (B : AxisBox3) : Prop := ∀ d : Fin 3, B.lower d ≤ B.upper d

@[grind =]
theorem AxisBox3.isOrdered_iff (B : AxisBox3) :
    B.IsOrdered ↔ ∀ d : Fin 3, B.lower d ≤ B.upper d := by rfl

/-- Strict non-degeneracy predicate $\ell_d < u_d$ for all $d \in \{0, 1, 2\}$. -/
def AxisBox3.IsNonDegenerate (B : AxisBox3) : Prop := ∀ d : Fin 3, B.lower d < B.upper d

@[grind =]
theorem AxisBox3.isNonDegenerate_iff (B : AxisBox3) :
    B.IsNonDegenerate ↔ ∀ d : Fin 3, B.lower d < B.upper d := by rfl

theorem AxisBox3.IsNonDegenerate.isOrdered {B : AxisBox3} (hB : B.IsNonDegenerate) :
    B.IsOrdered := fun d ↦ (hB d).le

/-- Geometric center $\mathbf{x}_c = \frac{1}{2}(\boldsymbol{\ell} + \mathbf{u}) \in \mathbb{R}^3$
of an axis-aligned cluster box. -/
def AxisBox3.center (B : AxisBox3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun d ↦ (B.lower d + B.upper d) / 2

theorem AxisBox3.center_def (B : AxisBox3) :
    B.center = WithLp.toLp 2 fun d ↦ (B.lower d + B.upper d) / 2 := by rfl

@[simp, grind =]
theorem AxisBox3.center_apply (B : AxisBox3) (d : Fin 3) :
    B.center d = (B.lower d + B.upper d) / 2 := by rfl

/-- Coordinate half-width $h_d = (u_d - \ell_d) / 2$ of an axis-aligned box along axis `d`. -/
def AxisBox3.halfWidth (B : AxisBox3) (d : Fin 3) : ℝ := (B.upper d - B.lower d) / 2

theorem AxisBox3.halfWidth_def (B : AxisBox3) (d : Fin 3) :
    B.halfWidth d = (B.upper d - B.lower d) / 2 := by rfl

theorem AxisBox3.halfWidth_nonneg {B : AxisBox3} {d : Fin 3} (hd : B.lower d ≤ B.upper d) :
    0 ≤ B.halfWidth d := by rw [AxisBox3.halfWidth_def]; linarith

theorem AxisBox3.halfWidth_pos {B : AxisBox3} {d : Fin 3} (hd : B.lower d < B.upper d) :
    0 < B.halfWidth d := by rw [AxisBox3.halfWidth_def]; linarith

/-- Euclidean cluster radius $r_c = \|\mathbf{h}\|_2 = \sqrt{h_0^2 + h_1^2 + h_2^2}$. -/
def AxisBox3.radius (B : AxisBox3) : ℝ := ‖WithLp.toLp 2 B.halfWidth‖

theorem AxisBox3.radius_def (B : AxisBox3) : B.radius = ‖WithLp.toLp 2 B.halfWidth‖ := by rfl

theorem AxisBox3.radius_nonneg (B : AxisBox3) : 0 ≤ B.radius := norm_nonneg _

theorem AxisBox3.radius_sq_eq (B : AxisBox3) :
    B.radius ^ 2 = ∑ d : Fin 3, B.halfWidth d ^ 2 := by
  rw [AxisBox3.radius_def, EuclideanSpace.real_norm_sq_eq]

theorem AxisBox3.radius_pos {B : AxisBox3} (hB : B.IsNonDegenerate) : 0 < B.radius := by
  rw [AxisBox3.radius_def, norm_pos_iff]
  exact fun h0 ↦ (AxisBox3.halfWidth_pos (hB 0)).ne' (congr_arg (fun v : Vec3 ↦ v 0) h0)

/-- Closed rectangular region $\{x \in \mathbb{R}^3 \mid \forall d,\, \ell_d \le x_d \le u_d\}$. -/
def AxisBox3.memSet (B : AxisBox3) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ d : Fin 3, B.lower d ≤ x d ∧ x d ≤ B.upper d}

theorem AxisBox3.memSet_def (B : AxisBox3) :
    B.memSet = {x | ∀ d : Fin 3, B.lower d ≤ x d ∧ x d ≤ B.upper d} := by rfl

@[simp, grind =]
theorem AxisBox3.mem_memSet_iff {B : AxisBox3} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ B.memSet ↔ ∀ d : Fin 3, B.lower d ≤ x d ∧ x d ≤ B.upper d := by rfl

/-- Upper corner $\mathbf{u} = (u_0, u_1, u_2) \in \mathbb{R}^3$ of an axis-aligned box. -/
def AxisBox3.upperCorner (B : AxisBox3) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 B.upper

theorem AxisBox3.upperCorner_def (B : AxisBox3) : B.upperCorner = WithLp.toLp 2 B.upper := by rfl

@[simp, grind =]
theorem AxisBox3.upperCorner_apply (B : AxisBox3) (d : Fin 3) : B.upperCorner d = B.upper d := by
  rfl

theorem AxisBox3.center_mem_memSet {B : AxisBox3} (hB : B.IsOrdered) : B.center ∈ B.memSet :=
  fun d ↦ by rw [AxisBox3.center_apply]; constructor <;> linarith [hB d]

theorem AxisBox3.upperCorner_mem_memSet {B : AxisBox3} (hB : B.IsOrdered) :
    B.upperCorner ∈ B.memSet := fun d ↦ ⟨hB d, le_rfl⟩

theorem AxisBox3.abs_sub_center_le_halfWidth {B : AxisBox3} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ B.memSet) (d : Fin 3) : |x d - B.center d| ≤ B.halfWidth d := by
  rcases hx d with ⟨hlo, hhi⟩
  rw [AxisBox3.center_apply, AxisBox3.halfWidth_def, abs_le]
  constructor <;> linarith

/-- Every point `x ∈ B.memSet` lies within Euclidean distance `B.radius` of `B.center`. -/
theorem AxisBox3.norm_sub_center_le_radius {B : AxisBox3} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ B.memSet) : ‖x - B.center‖ ≤ B.radius := by
  refine le_of_sq_le_sq ?_ B.radius_nonneg
  rw [EuclideanSpace.real_norm_sq_eq, AxisBox3.radius_sq_eq]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hd := AxisBox3.abs_sub_center_le_halfWidth hx d
  rw [PiLp.sub_apply]
  exact sq_le_sq.mpr (by rwa [abs_of_nonneg ((abs_nonneg _).trans hd)])

/-- The upper corner `B.upperCorner` attains the exact Euclidean distance `B.radius` from
`B.center`. -/
@[simp, grind =]
theorem AxisBox3.norm_upperCorner_sub_center (B : AxisBox3) :
    ‖B.upperCorner - B.center‖ = B.radius := by
  rw [AxisBox3.radius_def]; congr 1; ext d
  simp only [PiLp.sub_apply, AxisBox3.upperCorner_apply, AxisBox3.center_apply,
    AxisBox3.halfWidth_def]
  ring

/-- Tightness of `B.radius`: on any ordered box, every `x ∈ B.memSet` satisfies
`‖x - B.center‖ ≤ B.radius` and `B.upperCorner ∈ B.memSet` achieves equality. -/
theorem AxisBox3.isTightRadius {B : AxisBox3} (hB : B.IsOrdered) :
    (∀ x ∈ B.memSet, ‖x - B.center‖ ≤ B.radius) ∧ ∃ x ∈ B.memSet, ‖x - B.center‖ = B.radius :=
  ⟨fun _ hx ↦ AxisBox3.norm_sub_center_le_radius hx,
    B.upperCorner, B.upperCorner_mem_memSet hB, B.norm_upperCorner_sub_center⟩

/-- Canonical non-degenerate 3D cluster box $[-1, 1]^3$ with center `0` and radius `√3`. -/
def unitCubeBox3 : AxisBox3 := { lower := fun _ ↦ -1, upper := fun _ ↦ 1 }

theorem unitCubeBox3_def : unitCubeBox3 = { lower := fun _ ↦ -1, upper := fun _ ↦ 1 } := by rfl

theorem isNonDegenerate_unitCubeBox3 : unitCubeBox3.IsNonDegenerate :=
  fun _ ↦ by simp [unitCubeBox3_def]

@[simp, grind =]
theorem unitCubeBox3_center : unitCubeBox3.center = 0 := by
  ext d; simp [AxisBox3.center_def, unitCubeBox3_def]

@[simp, grind =]
theorem unitCubeBox3_halfWidth (d : Fin 3) : unitCubeBox3.halfWidth d = 1 := by
  simp [AxisBox3.halfWidth_def, unitCubeBox3_def]

@[simp, grind =]
theorem unitCubeBox3_radius : unitCubeBox3.radius = Real.sqrt 3 := by
  have hsq : unitCubeBox3.radius ^ 2 = 3 := by
    rw [AxisBox3.radius_sq_eq]; simp [unitCubeBox3_halfWidth]
  rw [← Real.sqrt_sq unitCubeBox3.radius_nonneg, hsq]

/-- Multipole acceptance criterion (MAC) $r_c / R \le \theta$ with zero-distance guard
$0 < \|y - x_c\|_2$. -/
def macAccepted (θ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (B : AxisBox3) : Prop :=
  0 < ‖y - B.center‖ ∧ B.radius / ‖y - B.center‖ ≤ θ

theorem macAccepted_def (θ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (B : AxisBox3) :
    macAccepted θ y B = (0 < ‖y - B.center‖ ∧ B.radius / ‖y - B.center‖ ≤ θ) := by rfl

@[simp, grind =]
theorem macAccepted_iff (θ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (B : AxisBox3) :
    macAccepted θ y B ↔ 0 < ‖y - B.center‖ ∧ B.radius / ‖y - B.center‖ ≤ θ := by rfl

theorem not_macAccepted_center (θ : ℝ) (B : AxisBox3) : ¬ macAccepted θ B.center B := by
  rw [macAccepted_def]; simp

theorem radius_le_mul_norm_of_macAccepted {θ : ℝ} {y : EuclideanSpace ℝ (Fin 3)} {B : AxisBox3}
    (hmac : macAccepted θ y B) : B.radius ≤ θ * ‖y - B.center‖ :=
  (div_le_iff₀ hmac.1).mp hmac.2

/-- Non-degenerate MAC witness: on `unitCubeBox3` with opening parameter $\theta = 3/5 = 0.6$,
the exterior target $\mathbf{y} = (2, 2, 2)$ ($R = 2\sqrt{3}$, $r_c / R = 1/2$) is accepted. -/
theorem macAccepted_unitCubeBox3_two :
    macAccepted (3 / 5 : ℝ) (WithLp.toLp 2 fun _ ↦ (2 : ℝ)) unitCubeBox3 := by
  let y : Vec3 := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
  have hnorm_sq : ‖y‖ ^ 2 = 12 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [y]; norm_num
  have h2 : (2 * Real.sqrt 3) ^ 2 = 12 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hnorm : ‖y‖ = 2 * Real.sqrt 3 :=
    (sq_eq_sq₀ (norm_nonneg y) (by positivity)).mp (hnorm_sq.trans h2.symm)
  rw [macAccepted_iff, unitCubeBox3_center, sub_zero, unitCubeBox3_radius, hnorm]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

/-- **Well-separation lower bound under MAC**: if `macAccepted θ y B` holds and `x ∈ B.memSet`,
then $(1 - \theta) \|y - x_c\|_2 \le \|y - x\|_2$. -/
theorem one_sub_mul_norm_le_norm_of_macAccepted {θ : ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    {B : AxisBox3} (hmac : macAccepted θ y B) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ B.memSet) :
    (1 - θ) * ‖y - B.center‖ ≤ ‖y - x‖ := by
  have htri : ‖y - B.center‖ ≤ ‖y - x‖ + ‖x - B.center‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (y - x) (x - B.center)
  linarith [AxisBox3.norm_sub_center_le_radius hx, radius_le_mul_norm_of_macAccepted hmac]

theorem norm_sub_pos_of_macAccepted {θ : ℝ} {y : EuclideanSpace ℝ (Fin 3)} {B : AxisBox3}
    (hmac : macAccepted θ y B) (hθ : θ < 1) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ B.memSet) :
    0 < ‖y - x‖ :=
  (mul_pos (sub_pos.mpr hθ) hmac.1).trans_le (one_sub_mul_norm_le_norm_of_macAccepted hmac hx)

theorem ne_of_macAccepted {θ : ℝ} {y : EuclideanSpace ℝ (Fin 3)} {B : AxisBox3}
    (hmac : macAccepted θ y B) (hθ : θ < 1) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ B.memSet) :
    y ≠ x := fun hxy ↦ by
  have hpos := norm_sub_pos_of_macAccepted hmac hθ hx; simp [hxy] at hpos

/-- Sharpness of $\theta < 1$: at $\theta = 1$, `unitCubeBox3.upperCorner` satisfies
`macAccepted 1 y unitCubeBox3` while belonging to `unitCubeBox3.memSet` ($y = x$). -/
theorem exists_memSet_eq_of_macAccepted_one :
    macAccepted 1 unitCubeBox3.upperCorner unitCubeBox3 ∧
      unitCubeBox3.upperCorner ∈ unitCubeBox3.memSet := by
  have hr : 0 < unitCubeBox3.radius := unitCubeBox3.radius_pos isNonDegenerate_unitCubeBox3
  refine ⟨?_, unitCubeBox3.upperCorner_mem_memSet isNonDegenerate_unitCubeBox3.isOrdered⟩
  rw [macAccepted_iff, unitCubeBox3.norm_upperCorner_sub_center]
  exact ⟨hr, by rw [div_self hr.ne']⟩

/-- **Uniform Stokeslet kernel bound on MAC-accepted clusters** ($\theta < 1$). -/
theorem abs_stokesletKernel_le_of_macAccepted {θ : ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    {B : AxisBox3} (hmac : macAccepted θ y B) (hθ : θ < 1) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ B.memSet) (i j : Fin 3) :
    |stokesletKernel y x i j| ≤ 2 / ((1 - θ) * ‖y - B.center‖) :=
  (abs_stokesletKernel_le y x i j).trans <| div_le_div_of_nonneg_left (by norm_num)
    (mul_pos (sub_pos.mpr hθ) hmac.1) (one_sub_mul_norm_le_norm_of_macAccepted hmac hx)

/-- **Uniform stresslet kernel bound on MAC-accepted clusters** ($\theta < 1$). -/
theorem abs_stressletKernel_le_of_macAccepted {θ : ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    {B : AxisBox3} (hmac : macAccepted θ y B) (hθ : θ < 1) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ B.memSet) (i j k : Fin 3) :
    |stressletKernel y x i j k| ≤ 6 / ((1 - θ) * ‖y - B.center‖) ^ 2 := by
  have hlow_pos : 0 < (1 - θ) * ‖y - B.center‖ := mul_pos (sub_pos.mpr hθ) hmac.1
  have hsq := pow_le_pow_left₀ hlow_pos.le (one_sub_mul_norm_le_norm_of_macAccepted hmac hx) 2
  exact (abs_stressletKernel_le y x i j k).trans
    (div_le_div_of_nonneg_left (by norm_num) (pow_pos hlow_pos 2) hsq)

/-! ### Section 2: 3D tensor-product Chebyshev nodes and Salzer barycentric Lagrange basis -/

/-- Affine mapping $s_{d, k} = x_{c, d} + h_d \cos(k \pi / p)$ of Chebyshev–Lobatto nodes to
$[\ell_d, u_d]$. -/
def boxChebyshevCoord (B : AxisBox3) (p : ℕ) (d : Fin 3) (k : Fin (p + 1)) : ℝ :=
  B.center d + B.halfWidth d * Polynomial.Chebyshev.clenshawCurtisNode p k

theorem boxChebyshevCoord_def (B : AxisBox3) (p : ℕ) (d : Fin 3) (k : Fin (p + 1)) :
    boxChebyshevCoord B p d k =
      B.center d + B.halfWidth d * Polynomial.Chebyshev.clenshawCurtisNode p k := by rfl

@[simp, grind =]
theorem boxChebyshevCoord_zero (B : AxisBox3) (p : ℕ) (d : Fin 3) :
    boxChebyshevCoord B p d 0 = B.upper d := by
  rw [boxChebyshevCoord_def, Polynomial.Chebyshev.clenshawCurtisNode_zero,
    AxisBox3.center_apply, AxisBox3.halfWidth_def]
  ring

theorem boxChebyshevCoord_mem_Icc {B : AxisBox3} (p : ℕ) {d : Fin 3} (hd : B.lower d ≤ B.upper d)
    (k : Fin (p + 1)) :
    B.lower d ≤ boxChebyshevCoord B p d k ∧ boxChebyshevCoord B p d k ≤ B.upper d := by
  rcases Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc p k with ⟨hlo, hhi⟩
  have hhw : 0 ≤ B.halfWidth d := AxisBox3.halfWidth_nonneg hd
  have h1 : -B.halfWidth d ≤ B.halfWidth d * Polynomial.Chebyshev.clenshawCurtisNode p k := by
    nlinarith
  have h2 : B.halfWidth d * Polynomial.Chebyshev.clenshawCurtisNode p k ≤ B.halfWidth d := by
    nlinarith
  rw [boxChebyshevCoord_def, AxisBox3.center_apply, AxisBox3.halfWidth_def]
  rw [AxisBox3.halfWidth_def] at h1 h2
  constructor <;> linarith

theorem strictAnti_boxChebyshevCoord {B : AxisBox3} (p : ℕ) {d : Fin 3}
    (hd : B.lower d < B.upper d) : StrictAnti (boxChebyshevCoord B p d) := fun _ _ hij ↦ by
  rw [boxChebyshevCoord_def, boxChebyshevCoord_def]
  linarith [mul_lt_mul_of_pos_left (Polynomial.Chebyshev.strictAnti_clenshawCurtisNode p hij)
    (AxisBox3.halfWidth_pos hd)]

theorem injective_boxChebyshevCoord {B : AxisBox3} (p : ℕ) {d : Fin 3}
    (hd : B.lower d < B.upper d) : Function.Injective (boxChebyshevCoord B p d) :=
  (strictAnti_boxChebyshevCoord p hd).injective

/-- Three-dimensional tensor-product Chebyshev–Lobatto point $\mathbf{s}_{\mathbf{k}} \in B$. -/
def boxChebyshevPoint (B : AxisBox3) (p : ℕ) (k : Fin 3 → Fin (p + 1)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun d ↦ boxChebyshevCoord B p d (k d)

theorem boxChebyshevPoint_def (B : AxisBox3) (p : ℕ) (k : Fin 3 → Fin (p + 1)) :
    boxChebyshevPoint B p k = WithLp.toLp 2 fun d ↦ boxChebyshevCoord B p d (k d) := by rfl

@[simp, grind =]
theorem boxChebyshevPoint_apply (B : AxisBox3) (p : ℕ) (k : Fin 3 → Fin (p + 1)) (d : Fin 3) :
    boxChebyshevPoint B p k d = boxChebyshevCoord B p d (k d) := by rfl

theorem boxChebyshevPoint_mem_memSet {B : AxisBox3} (hB : B.IsOrdered) (p : ℕ)
    (k : Fin 3 → Fin (p + 1)) : boxChebyshevPoint B p k ∈ B.memSet :=
  fun d ↦ boxChebyshevCoord_mem_Icc p (hB d) (k d)

theorem injective_boxChebyshevPoint {B : AxisBox3} (hB : B.IsNonDegenerate) (p : ℕ) :
    Function.Injective (boxChebyshevPoint B p) := fun _ _ h ↦
  funext fun d ↦ injective_boxChebyshevCoord p (hB d) (congr_arg (fun v : Vec3 ↦ v d) h)

/-- Exact count $(p + 1)^3$ of three-dimensional tensor-product Chebyshev–Lobatto nodes. -/
theorem card_chebyshevMultiIndex (p : ℕ) :
    Fintype.card (Fin 3 → Fin (p + 1)) = (p + 1) ^ 3 := by simp

/-- On any non-degenerate box `B`, the image of `boxChebyshevPoint B p` has exact cardinality
$(p + 1)^3$. -/
theorem card_image_boxChebyshevPoint {B : AxisBox3} (hB : B.IsNonDegenerate) (p : ℕ) :
    (by classical exact (Finset.univ.image (boxChebyshevPoint B p)).card) = (p + 1) ^ 3 := by
  classical
  rw [Finset.card_image_of_injective _ (injective_boxChebyshevPoint hB p), Finset.card_univ,
    card_chebyshevMultiIndex]

/-- True barycentric weight scaling under the affine coordinate map `boxChebyshevCoord`. -/
theorem barycentricWeight_boxChebyshevCoord (B : AxisBox3) (p : ℕ) (d : Fin 3)
    (j : Fin (p + 1)) :
    Lagrange.barycentricWeight Finset.univ (boxChebyshevCoord B p d) j =
      (B.halfWidth d ^ p)⁻¹ *
        Lagrange.barycentricWeight Finset.univ (Polynomial.Chebyshev.clenshawCurtisNode p) j := by
  rw [Lagrange.barycentricWeight_def, Lagrange.barycentricWeight_def]
  have hdiff : ∀ m : Fin (p + 1),
      boxChebyshevCoord B p d j - boxChebyshevCoord B p d m =
        B.halfWidth d * (Polynomial.Chebyshev.clenshawCurtisNode p j -
          Polynomial.Chebyshev.clenshawCurtisNode p m) := fun m ↦ by
    rw [boxChebyshevCoord_def, boxChebyshevCoord_def]; ring
  have hcard : ((Finset.univ : Finset (Fin (p + 1))).erase j).card = p := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega
  rw [Finset.prod_congr rfl fun m _ ↦ hdiff m, Finset.prod_mul_distrib, Finset.prod_const, hcard,
    mul_inv]

/-- Univariate second-form barycentric Lagrange basis function $L_k^{(d)}(t)$ on axis `d` of `B`
evaluated with Salzer's Chebyshev–Lobatto weights. -/
def boxBarycentricBasis1D (B : AxisBox3) (p : ℕ) (d : Fin 3) (k : Fin (p + 1)) (t : ℝ) : ℝ :=
  Lagrange.barycentricBasis Finset.univ (boxChebyshevCoord B p d)
    (Polynomial.Chebyshev.clenshawCurtisBarycentricWeight p) k t

theorem boxBarycentricBasis1D_def (B : AxisBox3) (p : ℕ) (d : Fin 3) (k : Fin (p + 1)) (t : ℝ) :
    boxBarycentricBasis1D B p d k t =
      Lagrange.barycentricBasis Finset.univ (boxChebyshevCoord B p d)
        (Polynomial.Chebyshev.clenshawCurtisBarycentricWeight p) k t := by rfl

@[simp, grind =]
theorem boxBarycentricBasis1D_node {B : AxisBox3} (p : ℕ) {d : Fin 3} (hd : B.lower d < B.upper d)
    (k m : Fin (p + 1)) :
    boxBarycentricBasis1D B p d k (boxChebyshevCoord B p d m) = if k = m then 1 else 0 := by
  rw [boxBarycentricBasis1D_def]
  exact Lagrange.barycentricBasis_node (Polynomial.Chebyshev.clenshawCurtisBarycentricWeight p)
    (injective_boxChebyshevCoord p hd).injOn (Finset.mem_univ k) (Finset.mem_univ m)

/-- **Exact affine Salzer–Chebyshev basis identity**: for $p \ge 1$ and $B.\mathrm{lower}\,d <
B.\mathrm{upper}\,d$, `boxBarycentricBasis1D B p d k t` agrees identically with the Lagrange basis
polynomial `(Lagrange.basis Finset.univ (boxChebyshevCoord B p d) k).eval t` for all $t$. -/
theorem boxBarycentricBasis1D_eq_eval_basis {B : AxisBox3} {p : ℕ} (hp : 1 ≤ p) {d : Fin 3}
    (hd : B.lower d < B.upper d) (k : Fin (p + 1)) (t : ℝ) :
    boxBarycentricBasis1D B p d k t =
      (Lagrange.basis Finset.univ (boxChebyshevCoord B p d) k).eval t := by
  have hhw : 0 < B.halfWidth d := AxisBox3.halfWidth_pos hd
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  let c : ℝ := (B.halfWidth d ^ p)⁻¹ * ((2 : ℝ) ^ (p - 1) / (p : ℝ))
  have hc : c ≠ 0 := by dsimp only [c]; positivity
  have hw : Lagrange.barycentricWeight Finset.univ (boxChebyshevCoord B p d) =
      fun j ↦ c * Polynomial.Chebyshev.clenshawCurtisBarycentricWeight p j :=
    funext fun j ↦ by
      rw [barycentricWeight_boxChebyshevCoord B p d j,
        Polynomial.Chebyshev.barycentricWeight_clenshawCurtisNode hp j, ← mul_assoc]
  rw [boxBarycentricBasis1D_def,
    ← Lagrange.barycentricBasis_const_mul Finset.univ (boxChebyshevCoord B p d)
        (Polynomial.Chebyshev.clenshawCurtisBarycentricWeight p) hc k t,
    ← hw]
  exact Lagrange.barycentricBasis_eq_eval_basis Finset.univ_nonempty
    (injective_boxChebyshevCoord p hd).injOn (Finset.mem_univ k) t

/-- Univariate partition of unity $\sum_{k=0}^p L_k^{(d)}(t) = 1$ ($p \ge 1$). -/
theorem sum_boxBarycentricBasis1D {B : AxisBox3} {p : ℕ} (hp : 1 ≤ p) {d : Fin 3}
    (hd : B.lower d < B.upper d) (t : ℝ) :
    ∑ k : Fin (p + 1), boxBarycentricBasis1D B p d k t = 1 := by
  rw [Finset.sum_congr rfl fun k _ ↦ boxBarycentricBasis1D_eq_eval_basis hp hd k t,
    ← Polynomial.eval_finsetSum,
    Lagrange.sum_basis (injective_boxChebyshevCoord p hd).injOn Finset.univ_nonempty,
    Polynomial.eval_one]

/-- Exact univariate polynomial reproduction of degree $\le p$ by `boxBarycentricBasis1D`
($p \ge 1$). -/
theorem sum_eval_mul_boxBarycentricBasis1D {B : AxisBox3} {p : ℕ} (hp : 1 ≤ p) {d : Fin 3}
    (hd : B.lower d < B.upper d) {P : ℝ[X]} (hP : P.degree ≤ (p : WithBot ℕ)) (t : ℝ) :
    ∑ k : Fin (p + 1), P.eval (boxChebyshevCoord B p d k) * boxBarycentricBasis1D B p d k t =
      P.eval t := by
  have hlt : P.degree < ↑(Finset.univ : Finset (Fin (p + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hP.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self p))
  conv_rhs =>
    rw [Lagrange.eq_interpolate (injective_boxChebyshevCoord p hd).injOn hlt,
      Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, boxBarycentricBasis1D_eq_eval_basis hp hd k t]

/-- Three-dimensional tensor-product barycentric Lagrange basis function
$L_{\mathbf{k}}(\mathbf{x}) = \prod_{d=0}^2 L_{k_d}^{(d)}(x_d)$ on cluster box `B`. -/
def boxTensorBasis3D (B : AxisBox3) (p : ℕ) (k : Fin 3 → Fin (p + 1))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∏ d : Fin 3, boxBarycentricBasis1D B p d (k d) (x d)

theorem boxTensorBasis3D_def (B : AxisBox3) (p : ℕ) (k : Fin 3 → Fin (p + 1))
    (x : EuclideanSpace ℝ (Fin 3)) :
    boxTensorBasis3D B p k x = ∏ d : Fin 3, boxBarycentricBasis1D B p d (k d) (x d) := by rfl

/-- **3D nodal Kronecker-delta property** on any non-degenerate box `B`. -/
@[simp, grind =]
theorem boxTensorBasis3D_node {B : AxisBox3} (hB : B.IsNonDegenerate) (p : ℕ)
    (k m : Fin 3 → Fin (p + 1)) :
    boxTensorBasis3D B p k (boxChebyshevPoint B p m) = if k = m then 1 else 0 := by
  simp only [boxTensorBasis3D_def, boxChebyshevPoint_apply]
  rw [Finset.prod_congr rfl fun d _ ↦ boxBarycentricBasis1D_node p (hB d) (k d) (m d)]
  by_cases hkm : k = m
  · subst hkm; simp
  · rw [ite_eq_right hkm]
    rcases Function.ne_iff.mp hkm with ⟨d, hd⟩
    exact Finset.prod_eq_zero (Finset.mem_univ d) (ite_eq_right hd)

/-- **3D partition of unity**: $\sum_{\mathbf{k}} L_{\mathbf{k}}(\mathbf{x}) = 1$ ($p \ge 1$). -/
theorem sum_boxTensorBasis3D {B : AxisBox3} (hB : B.IsNonDegenerate) {p : ℕ} (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ k : Fin 3 → Fin (p + 1), boxTensorBasis3D B p k x = 1 := by
  simp_rw [boxTensorBasis3D_def]
  rw [← Fintype.prod_sum (fun d j ↦ boxBarycentricBasis1D B p d j (x d))]
  exact Finset.prod_eq_one fun d _ ↦ sum_boxBarycentricBasis1D hp (hB d) (x d)

/-- Exact 3D reproduction of separable polynomials $\prod_{d=0}^2 P_d(x_d)$ ($p \ge 1$). -/
theorem sum_prod_eval_mul_boxTensorBasis3D {B : AxisBox3} (hB : B.IsNonDegenerate) {p : ℕ}
    (hp : 1 ≤ p) (P : Fin 3 → ℝ[X]) (hP : ∀ d : Fin 3, (P d).degree ≤ (p : WithBot ℕ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ k : Fin 3 → Fin (p + 1),
        (∏ d : Fin 3, (P d).eval (boxChebyshevPoint B p k d)) * boxTensorBasis3D B p k x =
      ∏ d : Fin 3, (P d).eval (x d) := by
  have hmul : ∀ k : Fin 3 → Fin (p + 1),
      (∏ d : Fin 3, (P d).eval (boxChebyshevPoint B p k d)) * boxTensorBasis3D B p k x =
        ∏ d : Fin 3, ((P d).eval (boxChebyshevCoord B p d (k d)) *
          boxBarycentricBasis1D B p d (k d) (x d)) := fun k ↦ by
    rw [boxTensorBasis3D_def, ← Finset.prod_mul_distrib]; rfl
  simp_rw [hmul]
  rw [← Fintype.prod_sum (fun d j ↦
    (P d).eval (boxChebyshevCoord B p d j) * boxBarycentricBasis1D B p d j (x d))]
  exact Finset.prod_congr rfl fun d _ ↦ sum_eval_mul_boxBarycentricBasis1D hp (hB d) (hP d) (x d)

/-- **Exact 3D tensor-product monomial reproduction** for $e_0, e_1, e_2 \le p$ ($p \ge 1$). -/
theorem sum_monomial_mul_boxTensorBasis3D {B : AxisBox3} (hB : B.IsNonDegenerate) {p : ℕ}
    (hp : 1 ≤ p) {e₀ e₁ e₂ : ℕ} (he₀ : e₀ ≤ p) (he₁ : e₁ ≤ p) (he₂ : e₂ ≤ p)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ k : Fin 3 → Fin (p + 1),
        (boxChebyshevPoint B p k 0 ^ e₀ * boxChebyshevPoint B p k 1 ^ e₁ *
          boxChebyshevPoint B p k 2 ^ e₂) * boxTensorBasis3D B p k x =
      x 0 ^ e₀ * x 1 ^ e₁ * x 2 ^ e₂ := by
  let P : Fin 3 → ℝ[X] := fun d ↦
    match d with | 0 => Polynomial.X ^ e₀ | 1 => Polynomial.X ^ e₁ | 2 => Polynomial.X ^ e₂
  have hP : ∀ d : Fin 3, (P d).degree ≤ (p : WithBot ℕ) := fun d ↦ by
    fin_cases d <;> simp only [P, Polynomial.degree_X_pow]
    · exact Nat.cast_le.mpr he₀
    · exact Nat.cast_le.mpr he₁
    · exact Nat.cast_le.mpr he₂
  simpa only [Fin.prod_univ_three, P, Polynomial.eval_pow, Polynomial.eval_X] using
    sum_prod_eval_mul_boxTensorBasis3D hB hp P hP x

/-- Coordinate-degree-$\le p$ polynomial space $\mathcal{Q}_p(\mathbb{R}^3)$ spanned by
$x_0^{e_0} x_1^{e_1} x_2^{e_2}$ with $0 \le e_0, e_1, e_2 \le p$. -/
def IsCoordDegreeLE (p : ℕ) (h : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∃ c : (Fin 3 → Fin (p + 1)) → ℝ,
    ∀ x : EuclideanSpace ℝ (Fin 3),
      h x = ∑ e : Fin 3 → Fin (p + 1), c e * ∏ d : Fin 3, x d ^ (e d : ℕ)

theorem IsCoordDegreeLE_def (p : ℕ) (h : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsCoordDegreeLE p h =
      ∃ c : (Fin 3 → Fin (p + 1)) → ℝ,
        ∀ x : EuclideanSpace ℝ (Fin 3),
          h x = ∑ e : Fin 3 → Fin (p + 1), c e * ∏ d : Fin 3, x d ^ (e d : ℕ) := by rfl

/-- Every tensor-product monomial $x_0^{e_0} x_1^{e_1} x_2^{e_2}$ with $e_0, e_1, e_2 \le p$
belongs to `IsCoordDegreeLE p`. -/
theorem isCoordDegreeLE_monomial {p e₀ e₁ e₂ : ℕ} (he₀ : e₀ ≤ p) (he₁ : e₁ ≤ p) (he₂ : e₂ ≤ p) :
    IsCoordDegreeLE p (fun x ↦ x 0 ^ e₀ * x 1 ^ e₁ * x 2 ^ e₂) := by
  classical
  let idx : Fin 3 → Fin (p + 1) := fun d ↦
    match d with
    | 0 => ⟨e₀, Nat.lt_succ_of_le he₀⟩
    | 1 => ⟨e₁, Nat.lt_succ_of_le he₁⟩
    | 2 => ⟨e₂, Nat.lt_succ_of_le he₂⟩
  refine ⟨fun e ↦ if e = idx then 1 else 0, fun x ↦ ?_⟩
  rw [Finset.sum_eq_single idx]
  · simp [idx, Fin.prod_univ_three]
  · intro e _ he; simp [he]
  · intro hmem; exact (hmem (Finset.mem_univ idx)).elim

/-! ### Section 3: Particle-cluster sums, modified weights, and KITC approximation -/

/-- Exact particle-cluster sum $u(\mathbf{y}, C) = \sum_{\mathbf{x} \in C} K(\mathbf{y}, \mathbf{x})
g(\mathbf{x})$. -/
def particleClusterSum (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ x ∈ C, K y x * g x

theorem particleClusterSum_def (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    particleClusterSum C K g y = ∑ x ∈ C, K y x * g x := by rfl

@[simp, grind =]
theorem particleClusterSum_empty (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    particleClusterSum ∅ K g y = 0 := by simp [particleClusterSum_def]

/-- Target-independent KITC modified weight
$\hat{g}_{\mathbf{k}} = \sum_{\mathbf{x} \in C} L_{\mathbf{k}}(\mathbf{x})\, g(\mathbf{x})$. -/
def kitcModifiedWeight (B : AxisBox3) (p : ℕ) (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (k : Fin 3 → Fin (p + 1)) : ℝ :=
  ∑ x ∈ C, boxTensorBasis3D B p k x * g x

theorem kitcModifiedWeight_def (B : AxisBox3) (p : ℕ) (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (k : Fin 3 → Fin (p + 1)) :
    kitcModifiedWeight B p C g k = ∑ x ∈ C, boxTensorBasis3D B p k x * g x := by rfl

theorem kitcModifiedWeight_sub (B : AxisBox3) (p : ℕ) (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ) (k : Fin 3 → Fin (p + 1)) :
    kitcModifiedWeight B p C (fun x ↦ g₁ x - g₂ x) k =
      kitcModifiedWeight B p C g₁ k - kitcModifiedWeight B p C g₂ k := by
  simp only [kitcModifiedWeight_def, mul_sub, Finset.sum_sub_distrib]

theorem kitcModifiedWeight_const_mul (B : AxisBox3) (p : ℕ)
    (C : Finset (EuclideanSpace ℝ (Fin 3))) (a : ℝ) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (k : Fin 3 → Fin (p + 1)) :
    kitcModifiedWeight B p C (fun x ↦ a * g x) k = a * kitcModifiedWeight B p C g k := by
  rw [kitcModifiedWeight_def, kitcModifiedWeight_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Conservation of total cluster weight $\sum_{\mathbf{k}} \hat{g}_{\mathbf{k}} = \sum_{\mathbf{x}
\in C} g(\mathbf{x})$ ($p \ge 1$). -/
theorem sum_kitcModifiedWeight {B : AxisBox3} (hB : B.IsNonDegenerate) {p : ℕ} (hp : 1 ≤ p)
    (C : Finset (EuclideanSpace ℝ (Fin 3))) (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∑ k : Fin 3 → Fin (p + 1), kitcModifiedWeight B p C g k = ∑ x ∈ C, g x := by
  simp only [kitcModifiedWeight_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_mul, sum_boxTensorBasis3D hB hp x, one_mul]

/-- Tensor-product Chebyshev–Lagrange kernel interpolant
$\tilde{K}_{B, p}(\mathbf{y}, \mathbf{x}) = \sum_{\mathbf{k}} K(\mathbf{y}, \mathbf{s}_{\mathbf{k}})
L_{\mathbf{k}}(\mathbf{x})$. -/
def kitcKernelInterp (B : AxisBox3) (p : ℕ)
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (y x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ k : Fin 3 → Fin (p + 1), K y (boxChebyshevPoint B p k) * boxTensorBasis3D B p k x

theorem kitcKernelInterp_def (B : AxisBox3) (p : ℕ)
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (y x : EuclideanSpace ℝ (Fin 3)) :
    kitcKernelInterp B p K y x =
      ∑ k : Fin 3 → Fin (p + 1), K y (boxChebyshevPoint B p k) * boxTensorBasis3D B p k x := by
  rfl

@[simp, grind =]
theorem kitcKernelInterp_node {B : AxisBox3} (hB : B.IsNonDegenerate) (p : ℕ)
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) (m : Fin 3 → Fin (p + 1)) :
    kitcKernelInterp B p K y (boxChebyshevPoint B p m) = K y (boxChebyshevPoint B p m) := by
  rw [kitcKernelInterp_def, Finset.sum_eq_single m]
  · simp [boxTensorBasis3D_node hB]
  · intro k _ hkm; simp [boxTensorBasis3D_node hB, hkm]
  · intro hm; exact (hm (Finset.mem_univ m)).elim

/-- Exact reproduction of source kernels in `IsCoordDegreeLE p` by `kitcKernelInterp`
($p \ge 1$). -/
theorem kitcKernelInterp_eq_of_isCoordDegreeLE {B : AxisBox3} (hB : B.IsNonDegenerate) {p : ℕ}
    (hp : 1 ≤ p) {K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {y : EuclideanSpace ℝ (Fin 3)} (hK : IsCoordDegreeLE p (K y))
    (x : EuclideanSpace ℝ (Fin 3)) : kitcKernelInterp B p K y x = K y x := by
  rcases hK with ⟨c, hc⟩
  rw [kitcKernelInterp_def, hc x]
  simp_rw [hc (boxChebyshevPoint B p _), Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have he0 : (e 0 : ℕ) ≤ p := Nat.lt_succ_iff.mp (e 0).isLt
  have he1 : (e 1 : ℕ) ≤ p := Nat.lt_succ_iff.mp (e 1).isLt
  have he2 : (e 2 : ℕ) ≤ p := Nat.lt_succ_iff.mp (e 2).isLt
  have hterm : ∑ k : Fin 3 → Fin (p + 1),
      c e * (∏ d : Fin 3, boxChebyshevPoint B p k d ^ (e d : ℕ)) * boxTensorBasis3D B p k x =
      c e * ∑ k : Fin 3 → Fin (p + 1),
        (boxChebyshevPoint B p k 0 ^ (e 0 : ℕ) * boxChebyshevPoint B p k 1 ^ (e 1 : ℕ) *
          boxChebyshevPoint B p k 2 ^ (e 2 : ℕ)) * boxTensorBasis3D B p k x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Fin.prod_univ_three]; ring
  rw [hterm, sum_monomial_mul_boxTensorBasis3D hB hp he0 he1 he2 x, Fin.prod_univ_three]

/-- KITC particle-cluster approximation
$u_{\mathrm{KITC}}(\mathbf{y}, C) = \sum_{\mathbf{k}} K(\mathbf{y}, \mathbf{s}_{\mathbf{k}})
\hat{g}_{\mathbf{k}}$. -/
def kitcClusterApprox (B : AxisBox3) (p : ℕ) (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ k : Fin 3 → Fin (p + 1), K y (boxChebyshevPoint B p k) * kitcModifiedWeight B p C g k

theorem kitcClusterApprox_def (B : AxisBox3) (p : ℕ) (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    kitcClusterApprox B p C K g y =
      ∑ k : Fin 3 → Fin (p + 1), K y (boxChebyshevPoint B p k) * kitcModifiedWeight B p C g k := by
  rfl

/-- **Exact KITC Fubini identity**: `kitcClusterApprox B p C K g y` equals the exact
particle-cluster sum of `kitcKernelInterp B p K`. -/
theorem kitcClusterApprox_eq_particleClusterSum_interp (B : AxisBox3) (p : ℕ)
    (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    kitcClusterApprox B p C K g y = particleClusterSum C (kitcKernelInterp B p K) g y := by
  simp only [kitcClusterApprox_def, kitcModifiedWeight_def, particleClusterSum_def,
    kitcKernelInterp_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exactness of `kitcClusterApprox` on coordinate-degree-$\le p$ source kernels ($p \ge 1$). -/
theorem kitcClusterApprox_eq_particleClusterSum_of_isCoordDegreeLE {B : AxisBox3}
    (hB : B.IsNonDegenerate) {p : ℕ} (hp : 1 ≤ p) (C : Finset (EuclideanSpace ℝ (Fin 3)))
    {K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) {y : EuclideanSpace ℝ (Fin 3)}
    (hK : IsCoordDegreeLE p (K y)) :
    kitcClusterApprox B p C K g y = particleClusterSum C K g y := by
  rw [kitcClusterApprox_eq_particleClusterSum_interp, particleClusterSum_def,
    particleClusterSum_def]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [kitcKernelInterp_eq_of_isCoordDegreeLE hB hp hK x]

/-- **Uniform kernel-interpolation error transfer**: if $|K(y, x) - \tilde{K}_{B, p}(y, x)| \le
\varepsilon$ on $C$, then $|u(y, C) - u_{\mathrm{KITC}}(y, C)| \le \varepsilon \sum_{x \in C}
|g(x)|$. -/
theorem abs_particleClusterSum_sub_kitcClusterApprox_le (B : AxisBox3) (p : ℕ)
    (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) {ε : ℝ}
    (hε : ∀ x ∈ C, |K y x - kitcKernelInterp B p K y x| ≤ ε) :
    |particleClusterSum C K g y - kitcClusterApprox B p C K g y| ≤ ε * ∑ x ∈ C, |g x| := by
  rw [kitcClusterApprox_eq_particleClusterSum_interp, particleClusterSum_def,
    particleClusterSum_def, ← Finset.sum_sub_distrib]
  calc |∑ x ∈ C, (K y x * g x - kitcKernelInterp B p K y x * g x)|
      ≤ ∑ x ∈ C, |K y x - kitcKernelInterp B p K y x| * |g x| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ by rw [← sub_mul, abs_mul])
    _ ≤ ∑ x ∈ C, ε * |g x| :=
        Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right (hε x hx) (abs_nonneg (g x))
    _ = ε * ∑ x ∈ C, |g x| := (Finset.mul_sum _ _ _).symm

/-! ### Section 4: 6-weight Stokeslet and 12-weight stresslet subtracted precomputation -/

/-- Precomputed Stokeslet density modified weights for $f_j(\mathbf{x}) w(\mathbf{x})$
($j \in \{0, 1, 2\}$, $3$ arrays). -/
def stokesletModWeightF (B : AxisBox3) (p : ℕ) (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (j : Fin 3) (k : Fin 3 → Fin (p + 1)) : ℝ :=
  kitcModifiedWeight B p C (fun x ↦ f x j * w x) k

theorem stokesletModWeightF_def (B : AxisBox3) (p : ℕ) (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (j : Fin 3) (k : Fin 3 → Fin (p + 1)) :
    stokesletModWeightF B p C f w j k = kitcModifiedWeight B p C (fun x ↦ f x j * w x) k := by
  rfl

/-- Precomputed Stokeslet normal modified weights for $n_j(\mathbf{x}) w(\mathbf{x})$
($j \in \{0, 1, 2\}$, $3$ arrays, giving $6$ modified weight arrays in total). -/
def stokesletModWeightN (B : AxisBox3) (p : ℕ) (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (j : Fin 3) (k : Fin 3 → Fin (p + 1)) : ℝ :=
  kitcModifiedWeight B p C (fun x ↦ n x j * w x) k

theorem stokesletModWeightN_def (B : AxisBox3) (p : ℕ) (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (j : Fin 3) (k : Fin 3 → Fin (p + 1)) :
    stokesletModWeightN B p C n w j k = kitcModifiedWeight B p C (fun x ↦ n x j * w x) k := by
  rfl

/-- **6-weight subtracted Stokeslet KITC precomputation identity**: the KITC approximation of the
singularity-subtracted Stokeslet cluster sum reduces to the 6 target- and `x₀`-independent modified
weight arrays `stokesletModWeightF` and `stokesletModWeightN`. -/
theorem stokesletSubtracted_kitc_eq_six_weights (B : AxisBox3) (p : ℕ)
    (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (f n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) (x₀ y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (1 / (8 * Real.pi)) *
        ∑ x ∈ C, ∑ j : Fin 3,
          kitcKernelInterp B p (fun y' x' ↦ stokesletKernel y' x' i j) y x *
            (f x j - inner ℝ (f x₀) (n x₀) * n x j) * w x =
      (1 / (8 * Real.pi)) *
        ∑ k : Fin 3 → Fin (p + 1), ∑ j : Fin 3,
          stokesletKernel y (boxChebyshevPoint B p k) i j *
            (stokesletModWeightF B p C f w j k -
              inner ℝ (f x₀) (n x₀) * stokesletModWeightN B p C n w j k) := by
  congr 1; rw [Finset.sum_comm]
  have hj : ∀ j : Fin 3,
      ∑ x ∈ C,
        kitcKernelInterp B p (fun y' x' ↦ stokesletKernel y' x' i j) y x *
          (f x j - inner ℝ (f x₀) (n x₀) * n x j) * w x =
      ∑ k : Fin 3 → Fin (p + 1),
        stokesletKernel y (boxChebyshevPoint B p k) i j *
          (stokesletModWeightF B p C f w j k -
            inner ℝ (f x₀) (n x₀) * stokesletModWeightN B p C n w j k) := fun j ↦ by
    have hassoc : ∑ x ∈ C,
        kitcKernelInterp B p (fun y' x' ↦ stokesletKernel y' x' i j) y x *
          (f x j - inner ℝ (f x₀) (n x₀) * n x j) * w x =
      particleClusterSum C (kitcKernelInterp B p (fun y' x' ↦ stokesletKernel y' x' i j))
        (fun x ↦ f x j * w x - inner ℝ (f x₀) (n x₀) * (n x j * w x)) y := by
      rw [particleClusterSum_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hassoc, ← kitcClusterApprox_eq_particleClusterSum_interp, kitcClusterApprox_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [kitcModifiedWeight_sub, kitcModifiedWeight_const_mul, ← stokesletModWeightF_def,
      ← stokesletModWeightN_def]
  rw [Finset.sum_congr rfl fun j _ ↦ hj j, Finset.sum_comm]

/-- Precomputed stresslet tensor modified weights for $q_j(\mathbf{x}) n_m(\mathbf{x})
w(\mathbf{x})$ ($j, m \in \{0, 1, 2\}$, $9$ arrays). -/
def stressletModWeightQN (B : AxisBox3) (p : ℕ) (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (q n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (j m : Fin 3) (k : Fin 3 → Fin (p + 1)) : ℝ :=
  kitcModifiedWeight B p C (fun x ↦ q x j * n x m * w x) k

theorem stressletModWeightQN_def (B : AxisBox3) (p : ℕ) (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (q n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (j m : Fin 3) (k : Fin 3 → Fin (p + 1)) :
    stressletModWeightQN B p C q n w j m k =
      kitcModifiedWeight B p C (fun x ↦ q x j * n x m * w x) k := by rfl

/-- Precomputed stresslet normal modified weights for $n_m(\mathbf{x}) w(\mathbf{x})$
($m \in \{0, 1, 2\}$, $3$ arrays, giving $9 + 3 = 12$ modified weight arrays in total). -/
def stressletModWeightN (B : AxisBox3) (p : ℕ) (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (m : Fin 3) (k : Fin 3 → Fin (p + 1)) : ℝ :=
  kitcModifiedWeight B p C (fun x ↦ n x m * w x) k

theorem stressletModWeightN_def (B : AxisBox3) (p : ℕ) (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (m : Fin 3) (k : Fin 3 → Fin (p + 1)) :
    stressletModWeightN B p C n w m k = kitcModifiedWeight B p C (fun x ↦ n x m * w x) k := by
  rfl

/-- **12-weight subtracted stresslet KITC precomputation identity**: the KITC approximation of the
singularity-subtracted stresslet cluster sum reduces to the 12 target- and `x₀`-independent modified
weight arrays `stressletModWeightQN` and `stressletModWeightN`. -/
theorem stressletSubtracted_kitc_eq_twelve_weights (B : AxisBox3) (p : ℕ)
    (C : Finset (EuclideanSpace ℝ (Fin 3)))
    (q n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) (x₀ y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (1 / (8 * Real.pi)) *
        ∑ x ∈ C, ∑ j : Fin 3, ∑ m : Fin 3,
          kitcKernelInterp B p (fun y' x' ↦ stressletKernel y' x' i j m) y x *
            (q x j - q x₀ j) * n x m * w x =
      (1 / (8 * Real.pi)) *
        ∑ k : Fin 3 → Fin (p + 1), ∑ j : Fin 3, ∑ m : Fin 3,
          stressletKernel y (boxChebyshevPoint B p k) i j m *
            (stressletModWeightQN B p C q n w j m k -
              q x₀ j * stressletModWeightN B p C n w m k) := by
  congr 1; rw [Finset.sum_comm]
  have hjm : ∀ j m : Fin 3,
      ∑ x ∈ C,
        kitcKernelInterp B p (fun y' x' ↦ stressletKernel y' x' i j m) y x *
          (q x j - q x₀ j) * n x m * w x =
      ∑ k : Fin 3 → Fin (p + 1),
        stressletKernel y (boxChebyshevPoint B p k) i j m *
          (stressletModWeightQN B p C q n w j m k -
            q x₀ j * stressletModWeightN B p C n w m k) := fun j m ↦ by
    have hassoc : ∑ x ∈ C,
        kitcKernelInterp B p (fun y' x' ↦ stressletKernel y' x' i j m) y x *
          (q x j - q x₀ j) * n x m * w x =
      particleClusterSum C (kitcKernelInterp B p (fun y' x' ↦ stressletKernel y' x' i j m))
        (fun x ↦ q x j * n x m * w x - q x₀ j * (n x m * w x)) y := by
      rw [particleClusterSum_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hassoc, ← kitcClusterApprox_eq_particleClusterSum_interp, kitcClusterApprox_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [kitcModifiedWeight_sub, kitcModifiedWeight_const_mul, ← stressletModWeightQN_def,
      ← stressletModWeightN_def]
  have hswap : ∑ j : Fin 3, ∑ x ∈ C, ∑ m : Fin 3,
      kitcKernelInterp B p (fun y' x' ↦ stressletKernel y' x' i j m) y x *
        (q x j - q x₀ j) * n x m * w x =
    ∑ j : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3 → Fin (p + 1),
      stressletKernel y (boxChebyshevPoint B p k) i j m *
        (stressletModWeightQN B p C q n w j m k -
          q x₀ j * stressletModWeightN B p C n w m k) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦ hjm j m
  rw [hswap, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]

/-! ### Section 5: Hierarchical octree subdivision and recursive MAC traversal -/

/-- Exact count `2^3 = 8` of child octants in three-dimensional octree subdivision. -/
theorem card_octants : Fintype.card (Fin 3 → Bool) = 8 := by decide

/-- Child box `B.octantChild o` bisecting `B` at `B.center d` along each coordinate axis `d`. -/
def AxisBox3.octantChild (B : AxisBox3) (o : Fin 3 → Bool) : AxisBox3 where
  lower d := if o d then B.center d else B.lower d
  upper d := if o d then B.upper d else B.center d

@[simp, grind =]
theorem AxisBox3.octantChild_lower (B : AxisBox3) (o : Fin 3 → Bool) (d : Fin 3) :
    (B.octantChild o).lower d = if o d then B.center d else B.lower d := by rfl

@[simp, grind =]
theorem AxisBox3.octantChild_upper (B : AxisBox3) (o : Fin 3 → Bool) (d : Fin 3) :
    (B.octantChild o).upper d = if o d then B.upper d else B.center d := by rfl

@[simp, grind =]
theorem AxisBox3.halfWidth_octantChild (B : AxisBox3) (o : Fin 3 → Bool) (d : Fin 3) :
    (B.octantChild o).halfWidth d = B.halfWidth d / 2 := by
  rw [AxisBox3.halfWidth_def, AxisBox3.octantChild_lower, AxisBox3.octantChild_upper,
    AxisBox3.center_apply, AxisBox3.halfWidth_def]
  cases o d <;> simp <;> ring

@[simp, grind =]
theorem AxisBox3.radius_octantChild (B : AxisBox3) (o : Fin 3 → Bool) :
    (B.octantChild o).radius = B.radius / 2 := by
  have hvec : WithLp.toLp 2 (B.octantChild o).halfWidth =
      (1 / 2 : ℝ) • WithLp.toLp 2 B.halfWidth := by
    ext d; simp only [PiLp.smul_apply, smul_eq_mul, AxisBox3.halfWidth_octantChild]; ring
  rw [AxisBox3.radius_def, hvec, norm_smul, Real.norm_of_nonneg (by positivity),
    ← AxisBox3.radius_def]
  ring

theorem AxisBox3.IsNonDegenerate.octantChild {B : AxisBox3} (hB : B.IsNonDegenerate)
    (o : Fin 3 → Bool) : (B.octantChild o).IsNonDegenerate := fun d ↦ by
  rw [AxisBox3.octantChild_lower, AxisBox3.octantChild_upper, AxisBox3.center_apply]
  cases o d <;> simp <;> linarith [hB d]

theorem AxisBox3.memSet_octantChild_subset (B : AxisBox3) (o : Fin 3 → Bool) :
    (B.octantChild o).memSet ⊆ B.memSet := fun x hx d ↦ by
  have hxd := hx d
  rw [AxisBox3.octantChild_lower, AxisBox3.octantChild_upper, AxisBox3.center_apply] at hxd
  cases ho : o d <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at hxd
  · exact ⟨hxd.1, by linarith [hxd.1, hxd.2]⟩
  · exact ⟨by linarith [hxd.1, hxd.2], hxd.2⟩

/-- Exact covering $\bigcup_{o \in \{0, 1\}^3} \mathrm{memSet}(B.\mathrm{octantChild}\,o) =
\mathrm{memSet}(B)$. -/
theorem AxisBox3.iUnion_memSet_octantChild (B : AxisBox3) :
    (⋃ o : Fin 3 → Bool, (B.octantChild o).memSet) = B.memSet := by
  refine Set.Subset.antisymm (Set.iUnion_subset (AxisBox3.memSet_octantChild_subset B)) ?_
  intro x hx
  refine Set.mem_iUnion.mpr ⟨fun d ↦ decide (B.center d ≤ x d), fun d ↦ ?_⟩
  rcases hx d with ⟨hlo, hhi⟩
  rw [AxisBox3.octantChild_lower, AxisBox3.octantChild_upper]; simp only [decide_eq_true_eq]
  split_ifs with hcx
  · exact ⟨hcx, hhi⟩
  · exact ⟨hlo, le_of_not_ge hcx⟩

/-- Hierarchical octree of 3D source clusters, consisting of leaves or eight-child nodes. -/
inductive OctreeCluster where
  /-- Leaf cluster with bounding box `box` and source point set `pts`. -/
  | leaf (box : AxisBox3) (pts : Finset (EuclideanSpace ℝ (Fin 3))) : OctreeCluster
  /-- Internal octree cluster subdivided into eight child clusters indexed by `Fin 3 → Bool`. -/
  | node (box : AxisBox3) (children : (Fin 3 → Bool) → OctreeCluster) : OctreeCluster

/-- Root bounding box of an `OctreeCluster`. -/
def OctreeCluster.box : OctreeCluster → AxisBox3
  | .leaf box _ => box
  | .node box _ => box

@[simp, grind =]
theorem OctreeCluster.box_leaf (box : AxisBox3) (pts : Finset (EuclideanSpace ℝ (Fin 3))) :
    (OctreeCluster.leaf box pts).box = box := by rfl

@[simp, grind =]
theorem OctreeCluster.box_node (box : AxisBox3) (children : (Fin 3 → Bool) → OctreeCluster) :
    (OctreeCluster.node box children).box = box := by rfl

/-- Set of all source quadrature points stored across the leaves of an `OctreeCluster`. -/
def OctreeCluster.allPoints : OctreeCluster → Finset (EuclideanSpace ℝ (Fin 3))
  | .leaf _ pts => pts
  | .node _ children => by classical exact Finset.univ.biUnion fun o ↦ (children o).allPoints

@[simp, grind =]
theorem OctreeCluster.allPoints_leaf (box : AxisBox3) (pts : Finset (EuclideanSpace ℝ (Fin 3))) :
    (OctreeCluster.leaf box pts).allPoints = pts := by rfl

theorem OctreeCluster.allPoints_node (box : AxisBox3) (children : (Fin 3 → Bool) → OctreeCluster) :
    (OctreeCluster.node box children).allPoints =
      by classical exact Finset.univ.biUnion fun o ↦ (children o).allPoints := by rfl

/-- Geometric and set-partition structural invariant for an `OctreeCluster`. -/
def OctreeCluster.IsOctreePartition : OctreeCluster → Prop
  | .leaf box pts => box.IsNonDegenerate ∧ ∀ x ∈ pts, x ∈ box.memSet
  | .node box children =>
    box.IsNonDegenerate ∧ (∀ o, (children o).box = box.octantChild o) ∧
      Pairwise (fun o₁ o₂ ↦ Disjoint (children o₁).allPoints (children o₂).allPoints) ∧
      ∀ o, (children o).IsOctreePartition

@[simp, grind =]
theorem OctreeCluster.isOctreePartition_leaf (box : AxisBox3)
    (pts : Finset (EuclideanSpace ℝ (Fin 3))) :
    (OctreeCluster.leaf box pts).IsOctreePartition ↔
      box.IsNonDegenerate ∧ ∀ x ∈ pts, x ∈ box.memSet := by rfl

@[simp, grind =]
theorem OctreeCluster.isOctreePartition_node (box : AxisBox3)
    (children : (Fin 3 → Bool) → OctreeCluster) :
    (OctreeCluster.node box children).IsOctreePartition ↔
      box.IsNonDegenerate ∧ (∀ o, (children o).box = box.octantChild o) ∧
        Pairwise (fun o₁ o₂ ↦ Disjoint (children o₁).allPoints (children o₂).allPoints) ∧
        ∀ o, (children o).IsOctreePartition := by rfl

/-- Every point stored in `T.allPoints` of a valid octree partition lies inside `T.box.memSet`. -/
theorem OctreeCluster.IsOctreePartition.mem_box_of_mem_allPoints {T : OctreeCluster}
    (hT : T.IsOctreePartition) : ∀ x ∈ T.allPoints, x ∈ T.box.memSet := by
  induction T with
  | leaf _ _ => exact hT.2
  | node box children ih =>
    classical
    intro x hx; rw [OctreeCluster.allPoints_node] at hx
    rcases Finset.mem_biUnion.mp hx with ⟨o, _, hxo⟩
    have hchild := ih o (hT.2.2.2 o) x hxo
    rw [hT.2.1 o] at hchild
    exact AxisBox3.memSet_octantChild_subset box o hchild

/-- Sum decomposition over `allPoints` of a pairwise-disjoint eight-child octree node. -/
theorem OctreeCluster.sum_allPoints_node {box : AxisBox3}
    {children : (Fin 3 → Bool) → OctreeCluster}
    (hdisj : Pairwise (fun o₁ o₂ ↦ Disjoint (children o₁).allPoints (children o₂).allPoints))
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∑ x ∈ (OctreeCluster.node box children).allPoints, φ x =
      ∑ o : Fin 3 → Bool, ∑ x ∈ (children o).allPoints, φ x := by
  classical
  rw [OctreeCluster.allPoints_node]
  exact Finset.sum_biUnion fun _ _ _ _ hne ↦ hdisj hne

/-- Leaf-capacity predicate asserting that every leaf contains at most `N₀` points. -/
def OctreeCluster.HasBoundedLeaves (N₀ : ℕ) : OctreeCluster → Prop
  | .leaf _ pts => pts.card ≤ N₀
  | .node _ children => ∀ o, (children o).HasBoundedLeaves N₀

@[simp, grind =]
theorem OctreeCluster.hasBoundedLeaves_leaf (N₀ : ℕ) (box : AxisBox3)
    (pts : Finset (EuclideanSpace ℝ (Fin 3))) :
    (OctreeCluster.leaf box pts).HasBoundedLeaves N₀ ↔ pts.card ≤ N₀ := by rfl

@[simp, grind =]
theorem OctreeCluster.hasBoundedLeaves_node (N₀ : ℕ) (box : AxisBox3)
    (children : (Fin 3 → Bool) → OctreeCluster) :
    (OctreeCluster.node box children).HasBoundedLeaves N₀ ↔
      ∀ o, (children o).HasBoundedLeaves N₀ := by rfl

/-- Non-degenerate two-level octree on `[-1, 1]^3` holding the eight octant centers. -/
def unitOctreeExample : OctreeCluster :=
  by classical
    exact OctreeCluster.node unitCubeBox3 fun o ↦
      OctreeCluster.leaf (unitCubeBox3.octantChild o) {(unitCubeBox3.octantChild o).center}

private lemma unitCubeBox3_octantChild_center_apply (o : Fin 3 → Bool) (d : Fin 3) :
    (unitCubeBox3.octantChild o).center d = if o d then (1 / 2 : ℝ) else (-1 / 2 : ℝ) := by
  rw [AxisBox3.center_apply, AxisBox3.octantChild_lower, AxisBox3.octantChild_upper,
    unitCubeBox3_center, PiLp.zero_apply, unitCubeBox3_def]
  cases o d <;> simp

/-- Verification that `unitOctreeExample` is a valid octree partition with leaf capacity `1`. -/
theorem isOctreePartition_unitOctreeExample :
    unitOctreeExample.IsOctreePartition ∧ unitOctreeExample.HasBoundedLeaves 1 := by
  classical
  have hinj : Function.Injective (fun o : Fin 3 → Bool ↦ (unitCubeBox3.octantChild o).center) := by
    intro o₁ o₂ h; funext d
    have hd := congr_arg (fun v : Vec3 ↦ v d) h
    rw [unitCubeBox3_octantChild_center_apply, unitCubeBox3_octantChild_center_apply] at hd
    cases ho₁ : o₁ d <;> cases ho₂ : o₂ d <;> simp [ho₁, ho₂] at hd ⊢ <;> norm_num at hd
  have hdef : unitOctreeExample = OctreeCluster.node unitCubeBox3 fun o ↦
      OctreeCluster.leaf (unitCubeBox3.octantChild o) {(unitCubeBox3.octantChild o).center} := rfl
  rw [hdef, OctreeCluster.isOctreePartition_node, OctreeCluster.hasBoundedLeaves_node]
  refine ⟨⟨isNonDegenerate_unitCubeBox3, fun _ ↦ rfl, ?_, fun o ↦ ?_⟩, fun _ ↦ by simp⟩
  · intro o₁ o₂ hne; simp only [OctreeCluster.allPoints_leaf, Finset.disjoint_singleton]
    exact fun h ↦ hne (hinj h)
  · rw [OctreeCluster.isOctreePartition_leaf]
    have hnd := isNonDegenerate_unitCubeBox3.octantChild o
    exact ⟨hnd, fun x hx ↦ Finset.mem_singleton.mp hx ▸ AxisBox3.center_mem_memSet hnd.isOrdered⟩

/-- Recursive MAC treecode evaluator combining KITC far-field cluster evaluation and direct
near-field leaf evaluation. -/
def OctreeCluster.evalTreecode (θ : ℝ) (p : ℕ)
    (K Knear : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) : OctreeCluster → ℝ
  | .leaf box pts =>
    by classical
      exact if macAccepted θ y box then kitcClusterApprox box p pts K g y
        else particleClusterSum pts Knear g y
  | .node box children =>
    by classical
      exact if macAccepted θ y box then
        kitcClusterApprox box p (Finset.univ.biUnion fun o ↦ (children o).allPoints) K g y
      else ∑ o : Fin 3 → Bool, evalTreecode θ p K Knear g y (children o)

theorem OctreeCluster.evalTreecode_leaf (θ : ℝ) (p : ℕ)
    (K Knear : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) (box : AxisBox3)
    (pts : Finset (EuclideanSpace ℝ (Fin 3))) :
    (OctreeCluster.leaf box pts).evalTreecode θ p K Knear g y =
      by classical
        exact if macAccepted θ y box then kitcClusterApprox box p pts K g y
          else particleClusterSum pts Knear g y := by rfl

theorem OctreeCluster.evalTreecode_node (θ : ℝ) (p : ℕ)
    (K Knear : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) (box : AxisBox3)
    (children : (Fin 3 → Bool) → OctreeCluster) :
    (OctreeCluster.node box children).evalTreecode θ p K Knear g y =
      by classical
        exact if macAccepted θ y box then
          kitcClusterApprox box p (Finset.univ.biUnion fun o ↦ (children o).allPoints) K g y
        else ∑ o : Fin 3 → Bool, evalTreecode θ p K Knear g y (children o) := by rfl

/-- When the root box `T.box` satisfies `macAccepted θ y T.box`, `evalTreecode` evaluates the
single far-field cluster approximation `kitcClusterApprox` over `T.allPoints`. -/
theorem OctreeCluster.evalTreecode_of_macAccepted {θ : ℝ} (p : ℕ)
    (K Knear : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) {y : EuclideanSpace ℝ (Fin 3)} {T : OctreeCluster}
    (hmac : macAccepted θ y T.box) :
    T.evalTreecode θ p K Knear g y = kitcClusterApprox T.box p T.allPoints K g y := by
  cases T with
  | leaf box pts =>
    rw [OctreeCluster.box_leaf] at hmac
    rw [OctreeCluster.evalTreecode_leaf, ite_eq_left hmac, OctreeCluster.box_leaf,
      OctreeCluster.allPoints_leaf]
  | node box children =>
    rw [OctreeCluster.box_node] at hmac
    rw [OctreeCluster.evalTreecode_node, ite_eq_left hmac, OctreeCluster.box_node,
      OctreeCluster.allPoints_node]

/-- Enumeration of the eight octant multi-indices `Fin 3 → Bool` in lexicographic order. -/
def octantList : List (Fin 3 → Bool) :=
  [false, true].flatMap fun b₀ ↦
    [false, true].flatMap fun b₁ ↦ [false, true].map fun b₂ ↦ ![b₀, b₁, b₂]

private lemma octantList_nodup : octantList.Nodup := by decide

private lemma mem_octantList (o : Fin 3 → Bool) : o ∈ octantList := by
  have ho : o = ![o 0, o 1, o 2] := by ext d; fin_cases d <;> rfl
  rw [ho]; cases o 0 <;> cases o 1 <;> cases o 2 <;> decide

private lemma octantList_sum_map (φ : (Fin 3 → Bool) → ℝ) :
    (octantList.map φ).sum = ∑ o : Fin 3 → Bool, φ o := by
  have hfin : octantList.toFinset = Finset.univ := by ext o; simp [mem_octantList o]
  rw [← List.sum_toFinset φ octantList_nodup, hfin]

/-- Active MAC-accepted far clusters `(box, pts)` visited during recursive traversal of `T`. -/
def OctreeCluster.farClusters (θ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    OctreeCluster → List (AxisBox3 × Finset (EuclideanSpace ℝ (Fin 3)))
  | .leaf box pts => by classical exact if macAccepted θ y box then [(box, pts)] else []
  | .node box children =>
    by classical
      exact if macAccepted θ y box then
        [(box, Finset.univ.biUnion fun o ↦ (children o).allPoints)]
      else octantList.flatMap fun o ↦ farClusters θ y (children o)

theorem OctreeCluster.farClusters_leaf (θ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (box : AxisBox3)
    (pts : Finset (EuclideanSpace ℝ (Fin 3))) :
    (OctreeCluster.leaf box pts).farClusters θ y =
      by classical exact if macAccepted θ y box then [(box, pts)] else [] := by rfl

theorem OctreeCluster.farClusters_node (θ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (box : AxisBox3)
    (children : (Fin 3 → Bool) → OctreeCluster) :
    (OctreeCluster.node box children).farClusters θ y =
      by classical
        exact if macAccepted θ y box then
          [(box, Finset.univ.biUnion fun o ↦ (children o).allPoints)]
        else octantList.flatMap fun o ↦ farClusters θ y (children o) := by rfl

/-- Active MAC-rejected near leaf clusters `(box, pts)` visited during recursive traversal. -/
def OctreeCluster.nearLeaves (θ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    OctreeCluster → List (AxisBox3 × Finset (EuclideanSpace ℝ (Fin 3)))
  | .leaf box pts => by classical exact if macAccepted θ y box then [] else [(box, pts)]
  | .node box children =>
    by classical
      exact if macAccepted θ y box then []
        else octantList.flatMap fun o ↦ nearLeaves θ y (children o)

theorem OctreeCluster.nearLeaves_leaf (θ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (box : AxisBox3)
    (pts : Finset (EuclideanSpace ℝ (Fin 3))) :
    (OctreeCluster.leaf box pts).nearLeaves θ y =
      by classical exact if macAccepted θ y box then [] else [(box, pts)] := by rfl

theorem OctreeCluster.nearLeaves_node (θ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (box : AxisBox3)
    (children : (Fin 3 → Bool) → OctreeCluster) :
    (OctreeCluster.node box children).nearLeaves θ y =
      by classical
        exact if macAccepted θ y box then []
          else octantList.flatMap fun o ↦ nearLeaves θ y (children o) := by rfl

/-- Every cluster `(B, C) ∈ T.farClusters θ y` satisfies `macAccepted θ y B`, has non-degenerate
box `B`, and encloses `C ⊆ B.memSet` (so `(1 - θ) ‖y - B.center‖ ≤ ‖y - x‖` for `θ < 1`). -/
theorem OctreeCluster.mem_farClusters_properties {θ : ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    {T : OctreeCluster} (hT : T.IsOctreePartition) :
    ∀ bc ∈ T.farClusters θ y,
      macAccepted θ y bc.1 ∧ bc.1.IsNonDegenerate ∧ ∀ x ∈ bc.2, x ∈ bc.1.memSet := by
  induction T with
  | leaf box pts =>
    intro bc hbc; rw [OctreeCluster.farClusters_leaf] at hbc
    split_ifs at hbc with hmac
    · rw [List.mem_singleton.mp hbc]; exact ⟨hmac, hT.1, hT.2⟩
    · simp at hbc
  | node box children ih =>
    intro bc hbc
    have hall := hT.mem_box_of_mem_allPoints
    rw [OctreeCluster.farClusters_node] at hbc
    split_ifs at hbc with hmac
    · rw [List.mem_singleton.mp hbc]
      exact ⟨hmac, hT.1, fun x hx ↦ hall x (by rwa [OctreeCluster.allPoints_node])⟩
    · rcases List.mem_flatMap.mp hbc with ⟨o, _, hbco⟩
      exact ih o (hT.2.2.2 o) bc hbco

/-- Every near leaf `(B, C) ∈ T.nearLeaves θ y` fails the MAC and has `C.card ≤ N₀`. -/
theorem OctreeCluster.mem_nearLeaves_properties {θ : ℝ} {N₀ : ℕ} {y : EuclideanSpace ℝ (Fin 3)}
    {T : OctreeCluster} (hN : T.HasBoundedLeaves N₀) :
    ∀ bc ∈ T.nearLeaves θ y, ¬ macAccepted θ y bc.1 ∧ bc.2.card ≤ N₀ := by
  induction T with
  | leaf box pts =>
    intro bc hbc; rw [OctreeCluster.nearLeaves_leaf] at hbc
    split_ifs at hbc with hmac
    · simp at hbc
    · rw [List.mem_singleton.mp hbc]; exact ⟨hmac, hN⟩
  | node box children ih =>
    intro bc hbc; rw [OctreeCluster.nearLeaves_node] at hbc
    split_ifs at hbc with hmac
    · simp at hbc
    · rcases List.mem_flatMap.mp hbc with ⟨o, _, hbco⟩
      exact ih o (hN o) bc hbco

private lemma sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- **Active-cluster decomposition of `evalTreecode`**: `evalTreecode` equals the $\delta$-reusable
far-field `kitcClusterApprox` sum over `T.farClusters θ y` plus the near-leaf sum over
`T.nearLeaves θ y`. -/
theorem OctreeCluster.evalTreecode_eq_sum_farClusters_add_nearLeaves (θ : ℝ) (p : ℕ)
    (K Knear : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) (T : OctreeCluster) :
    T.evalTreecode θ p K Knear g y =
      ((T.farClusters θ y).map fun bc ↦ kitcClusterApprox bc.1 p bc.2 K g y).sum +
        ((T.nearLeaves θ y).map fun bc ↦ particleClusterSum bc.2 Knear g y).sum := by
  induction T with
  | leaf box pts =>
    rw [OctreeCluster.evalTreecode_leaf, OctreeCluster.farClusters_leaf,
      OctreeCluster.nearLeaves_leaf]
    split_ifs <;> simp
  | node box children ih =>
    rw [OctreeCluster.evalTreecode_node, OctreeCluster.farClusters_node,
      OctreeCluster.nearLeaves_node]
    split_ifs with hmac
    · simp
    · rw [sum_map_flatMap, sum_map_flatMap, octantList_sum_map, octantList_sum_map,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun o _ ↦ ih o

/-- **Disjoint partition sum identity**: every sum over `T.allPoints` splits across
`T.farClusters θ y` and `T.nearLeaves θ y`. -/
theorem OctreeCluster.sum_allPoints_eq_farClusters_add_nearLeaves (θ : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) (φ : EuclideanSpace ℝ (Fin 3) → ℝ) {T : OctreeCluster}
    (hT : T.IsOctreePartition) :
    ∑ x ∈ T.allPoints, φ x =
      ((T.farClusters θ y).map fun bc ↦ ∑ x ∈ bc.2, φ x).sum +
        ((T.nearLeaves θ y).map fun bc ↦ ∑ x ∈ bc.2, φ x).sum := by
  induction T with
  | leaf box pts =>
    rw [OctreeCluster.allPoints_leaf, OctreeCluster.farClusters_leaf,
      OctreeCluster.nearLeaves_leaf]
    split_ifs <;> simp
  | node box children ih =>
    rw [OctreeCluster.farClusters_node, OctreeCluster.nearLeaves_node]
    split_ifs with hmac
    · rw [OctreeCluster.allPoints_node]; simp
    · rw [OctreeCluster.sum_allPoints_node hT.2.2.1, sum_map_flatMap, sum_map_flatMap,
        octantList_sum_map, octantList_sum_map, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun o _ ↦ ih o (hT.2.2.2 o)

/-- **Global octree treecode error transfer** combining far-cluster Chebyshev–Lagrange error
`εFar` and near-leaf kernel discrepancy `εNear`. -/
theorem OctreeCluster.abs_particleClusterSum_sub_evalTreecode_le {θ : ℝ} (p : ℕ)
    (K Knear : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) {εFar εNear : ℝ}
    {T : OctreeCluster} (hT : T.IsOctreePartition)
    (hFar : ∀ bc ∈ T.farClusters θ y, ∀ x ∈ bc.2, |K y x - kitcKernelInterp bc.1 p K y x| ≤ εFar)
    (hNear : ∀ bc ∈ T.nearLeaves θ y, ∀ x ∈ bc.2, |K y x - Knear y x| ≤ εNear) :
    |particleClusterSum T.allPoints K g y - T.evalTreecode θ p K Knear g y| ≤
      εFar * ((T.farClusters θ y).map fun bc ↦ ∑ x ∈ bc.2, |g x|).sum +
        εNear * ((T.nearLeaves θ y).map fun bc ↦ ∑ x ∈ bc.2, |g x|).sum := by
  induction T with
  | leaf box pts =>
    rw [OctreeCluster.allPoints_leaf, OctreeCluster.evalTreecode_leaf,
      OctreeCluster.farClusters_leaf, OctreeCluster.nearLeaves_leaf]
    split_ifs with hmac
    · have hmem : (box, pts) ∈ (OctreeCluster.leaf box pts).farClusters θ y := by
        rw [OctreeCluster.farClusters_leaf, ite_eq_left hmac]; simp
      simpa using abs_particleClusterSum_sub_kitcClusterApprox_le box p pts K g y
        (hFar (box, pts) hmem)
    · have hmem : (box, pts) ∈ (OctreeCluster.leaf box pts).nearLeaves θ y := by
        rw [OctreeCluster.nearLeaves_leaf, ite_eq_right hmac]; simp
      have hb : |particleClusterSum pts K g y - particleClusterSum pts Knear g y| ≤
          εNear * ∑ x ∈ pts, |g x| := by
        rw [particleClusterSum_def, particleClusterSum_def, ← Finset.sum_sub_distrib]
        calc |∑ x ∈ pts, (K y x * g x - Knear y x * g x)|
            ≤ ∑ x ∈ pts, |K y x - Knear y x| * |g x| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun _ _ ↦ by rw [← sub_mul, abs_mul])
          _ ≤ ∑ x ∈ pts, εNear * |g x| :=
              Finset.sum_le_sum fun x hx ↦
                mul_le_mul_of_nonneg_right (hNear (box, pts) hmem x hx) (abs_nonneg _)
          _ = εNear * ∑ x ∈ pts, |g x| := (Finset.mul_sum _ _ _).symm
      simpa using hb
  | node box children ih =>
    rw [OctreeCluster.evalTreecode_node, OctreeCluster.farClusters_node,
      OctreeCluster.nearLeaves_node]
    split_ifs with hmac
    · have hmem : (box, (OctreeCluster.node box children).allPoints) ∈
          (OctreeCluster.node box children).farClusters θ y := by
        rw [OctreeCluster.farClusters_node, ite_eq_left hmac, OctreeCluster.allPoints_node]; simp
      simpa [OctreeCluster.allPoints_node] using
        abs_particleClusterSum_sub_kitcClusterApprox_le box p
          (OctreeCluster.node box children).allPoints K g y
          (hFar (box, (OctreeCluster.node box children).allPoints) hmem)
    · rw [particleClusterSum_def, OctreeCluster.sum_allPoints_node hT.2.2.1,
        ← Finset.sum_sub_distrib, sum_map_flatMap, sum_map_flatMap, octantList_sum_map,
        octantList_sum_map, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ ↦ ?_)
      rw [← particleClusterSum_def]
      refine ih o (hT.2.2.2 o) (fun bc hbc ↦ hFar bc ?_) (fun bc hbc ↦ hNear bc ?_)
      · rw [OctreeCluster.farClusters_node, ite_eq_right hmac]
        exact List.mem_flatMap.mpr ⟨o, mem_octantList o, hbc⟩
      · rw [OctreeCluster.nearLeaves_node, ite_eq_right hmac]
        exact List.mem_flatMap.mpr ⟨o, mem_octantList o, hbc⟩

/-- **Exact polynomial reproduction of recursive octree MAC traversal**: when $p \ge 1$,
`T.IsOctreePartition` holds, `Knear = K`, and `K y` belongs to `IsCoordDegreeLE p`,
`evalTreecode` reproduces $\sum_{\mathbf{x} \in T.\mathrm{allPoints}} K(\mathbf{y}, \mathbf{x})\,
g(\mathbf{x})$ identically. -/
theorem OctreeCluster.evalTreecode_eq_sum_of_isCoordDegreeLE (θ : ℝ) {p : ℕ} (hp : 1 ≤ p)
    {K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) {y : EuclideanSpace ℝ (Fin 3)} (hK : IsCoordDegreeLE p (K y))
    {T : OctreeCluster} (hT : T.IsOctreePartition) :
    T.evalTreecode θ p K K g y = ∑ x ∈ T.allPoints, K y x * g x := by
  induction T with
  | leaf box pts =>
    rw [OctreeCluster.allPoints_leaf, OctreeCluster.evalTreecode_leaf]
    split_ifs
    · rw [kitcClusterApprox_eq_particleClusterSum_of_isCoordDegreeLE hT.1 hp pts g hK,
        particleClusterSum_def]
    · rw [particleClusterSum_def]
  | node box children ih =>
    rw [OctreeCluster.evalTreecode_node]
    split_ifs
    · rw [← OctreeCluster.allPoints_node,
        kitcClusterApprox_eq_particleClusterSum_of_isCoordDegreeLE hT.1 hp _ g hK,
        particleClusterSum_def]
    · rw [OctreeCluster.sum_allPoints_node hT.2.2.1]
      exact Finset.sum_congr rfl fun o _ ↦ ih o (hT.2.2.2 o)

end Papers.arxiv_2507_00156

end
