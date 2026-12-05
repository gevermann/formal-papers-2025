module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Albers, Lael Edwards-Costa, Serge
   Tabachnikov, "Outer length billiards on a large scale", arXiv:2510.08370,
   https://arxiv.org/abs/2510.08370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PlanarSupport
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.TwoDim

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Compactness.Compact

/-!
# Canonical Carriers and Definitions for Outer Length Billiards

This module establishes the planar differential-geometric setup and outer length billiard
definitions on top of `PaperLib.Geometry.Convex.PlanarSupport` and
`PaperLib.Geometry.Convex.SupportFunction`:

- `Papers.arxiv_2510_08370.planarDet` and supplementary identities for
  `ConvexBody.planarUnitVec` and `ConvexBody.planarTangentVec`, compatible with
  `Orientation.areaForm` on `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2510_08370.SupportOval`: $C^3$ strictly convex planar oval parameterized by its
  support function $p(\alpha) > 0$, reusing `ConvexBody.IsPlanarSupportFun`,
  `ConvexBody.planarSupportCurve`, `ConvexBody.planarSupportBody`, `ConvexBody.width`, and
  `Metric.diam`.
- `Papers.arxiv_2510_08370.SupportOval.normalWidth` ($p(\alpha) + p(\alpha + \pi)$) and
  `Papers.arxiv_2510_08370.SupportOval.stripWidth` ($p(\alpha + \pi/2) + p(\alpha - \pi/2)$),
  distinguishing the Section 5 normal-direction width from the Sections 2–4 parallel-support-line
  width.
- `Papers.arxiv_2510_08370.SupportOval.negTangentAngle`,
  `Papers.arxiv_2510_08370.SupportOval.posTangentAngle`,
  `Papers.arxiv_2510_08370.SupportOval.auxCircleCenter`,
  `Papers.arxiv_2510_08370.SupportOval.auxCircleRadius`,
  `Papers.arxiv_2510_08370.SupportOval.outerLengthBilliard`: exterior tangent rays, auxiliary
  circle, and outer length billiard map $F$.
- `Papers.arxiv_2510_08370.SupportOval.circle`,
  `Papers.arxiv_2510_08370.SupportOval.ellipse`: non-degenerate circle and ellipse witnesses.
- `Papers.arxiv_2510_08370.segmentOuterLengthBilliard`: outer length billiard map on a line
  segment and its focal-sum invariant.

## Main declarations

- `Papers.arxiv_2510_08370.planarDet`: oriented planar determinant on `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2510_08370.SupportOval`: $C^3$ strictly positive support-function oval.
- `Papers.arxiv_2510_08370.SupportOval.outerLengthBilliard`: outer length billiard reflection $F$.
- `Papers.arxiv_2510_08370.segmentOuterLengthBilliard`: segment outer length billiard map.

## Source correspondence

- `Fourth_v3.tex` (`arXiv:2510.08370`, Section 1 lines 110–127,
  Section 2 lines 167–173 and 286–287, Section 4 lines 519–520, Section 5 lines 1057–1091).

## Formalization Notes

- Sections 2–4 define $w_\gamma(\alpha)$ as the distance between the two support lines parallel to
  direction $\alpha$ (`SupportOval.stripWidth`), whereas Section 5 (line 1090) defines
  $w(\alpha) = p(\alpha) + p(\alpha + \pi)$ (`SupportOval.normalWidth`). Both are represented
  explicitly in terms of `ConvexBody.width`.
-/

public section

open Filter Metric Set Topology ConvexBody

namespace Papers.arxiv_2510_08370

/-! ### Oriented Area Form and Planar Frame Identities -/

/-- Standard oriented planar determinant $\omega_0(u, v) = u_0 v_1 - u_1 v_0$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarDet (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Definitional unfolding of `planarDet`. -/
theorem planarDet_def (u v : EuclideanSpace ℝ (Fin 2)) :
    planarDet u v = u 0 * v 1 - u 1 * v 0 := (rfl)

/-- Compatibility of `planarDet` with Mathlib's `Orientation.areaForm` for the standard
orientation on `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarDet_eq_areaForm (u v : EuclideanSpace ℝ (Fin 2)) :
    planarDet u v =
      let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
        ⟨finrank_euclideanSpace_fin⟩
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.areaForm u v := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  set b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hu : u = u 0 • b 0 + u 1 • b 1 := by
    ext i
    fin_cases i
    · simp [b, EuclideanSpace.basisFun_toBasis]
    · simp [b, EuclideanSpace.basisFun_toBasis]
  have hv : v = v 0 • b 0 + v 1 • b 1 := by
    ext i
    fin_cases i
    · simp [b, EuclideanSpace.basisFun_toBasis]
    · simp [b, EuclideanSpace.basisFun_toBasis]
  conv_rhs => rw [hu, hv]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Orientation.areaForm_apply_self, mul_zero, add_zero, zero_add]
  have h10 : b.orientation.areaForm (b 1) (b 0) = -b.orientation.areaForm (b 0) (b 1) :=
    b.orientation.areaForm_swap (b 1) (b 0)
  have h01 : b.orientation.areaForm (b 0) (b 1) = 1 := by
    rw [Orientation.areaForm_to_volumeForm,
      Orientation.volumeForm_robust b.orientation (EuclideanSpace.basisFun (Fin 2) ℝ) rfl]
    have hfun : ![b 0, b 1] = ⇑b := by ext i; fin_cases i <;> rfl
    rw [hfun, b.det_self]
  rw [h10, h01, planarDet_def]
  ring

/-- Self inner product of `planarUnitVec α` equals `1`. -/
theorem inner_planarUnitVec_self (α : ℝ) :
    inner ℝ (planarUnitVec α) (planarUnitVec α) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_planarUnitVec, one_pow]

/-- Self inner product of `planarTangentVec α` equals `1`. -/
theorem inner_planarTangentVec_self (α : ℝ) :
    inner ℝ (planarTangentVec α) (planarTangentVec α) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_planarTangentVec, one_pow]

/-- Orthogonal inner product `inner ℝ (planarTangentVec α) (planarUnitVec α) = 0`. -/
theorem inner_planarTangentVec_planarUnitVec_self (α : ℝ) :
    inner ℝ (planarTangentVec α) (planarUnitVec α) = 0 := by
  rw [real_inner_comm, inner_planarUnitVec_planarTangentVec]

/-- Half-period negation of `ConvexBody.planarUnitVec`. -/
@[simp]
theorem planarUnitVec_add_pi (α : ℝ) :
    planarUnitVec (α + Real.pi) = -planarUnitVec α := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Half-period negation of `ConvexBody.planarTangentVec`. -/
@[simp]
theorem planarTangentVec_add_pi (α : ℝ) :
    planarTangentVec (α + Real.pi) = -planarTangentVec α := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Quarter-period relation: `planarUnitVec (α + π / 2) = planarTangentVec α`. -/
@[simp]
theorem planarUnitVec_add_pi_div_two (α : ℝ) :
    planarUnitVec (α + Real.pi / 2) = planarTangentVec α := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- Quarter-period relation: `planarUnitVec (α - π / 2) = -planarTangentVec α`. -/
@[simp]
theorem planarUnitVec_sub_pi_div_two (α : ℝ) :
    planarUnitVec (α - Real.pi / 2) = -planarTangentVec α := by
  ext i
  fin_cases i <;> simp [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]

/-- Determinant of the orthonormal frame $(e(\alpha), e'(\alpha))$ equals `1`. -/
@[simp]
theorem planarDet_planarUnitVec_planarTangentVec (α : ℝ) :
    planarDet (planarUnitVec α) (planarTangentVec α) = 1 := by
  simp only [planarDet_def, planarUnitVec_zero_coord, planarUnitVec_one_coord,
    planarTangentVec_zero_coord, planarTangentVec_one_coord]
  linear_combination Real.cos_sq_add_sin_sq α

/-- Determinant of two radial unit vectors:
$\omega_0(e(\alpha), e(\beta)) = \sin(\beta - \alpha)$. -/
theorem planarDet_planarUnitVec_planarUnitVec (α β : ℝ) :
    planarDet (planarUnitVec α) (planarUnitVec β) = Real.sin (β - α) := by
  simp [planarDet_def, Real.sin_sub]
  ring

/-- Determinant of two tangent unit vectors:
$\omega_0(e'(\alpha), e'(\beta)) = \sin(\beta - \alpha)$. -/
theorem planarDet_planarTangentVec_planarTangentVec (α β : ℝ) :
    planarDet (planarTangentVec α) (planarTangentVec β) = Real.sin (β - α) := by
  simp [planarDet_def, Real.sin_sub]
  ring

/-- Orthogonal basis expansion of any $v \in \mathbb{R}^2$ in the moving frame
$(e(\alpha), e'(\alpha))$. -/
theorem decom_basis (α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    v = inner ℝ v (planarUnitVec α) • planarUnitVec α +
      inner ℝ v (planarTangentVec α) • planarTangentVec α := by
  ext i
  fin_cases i
  · dsimp only
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    linear_combination -v 0 * Real.cos_sq_add_sin_sq α
  · dsimp only
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    linear_combination -v 1 * Real.cos_sq_add_sin_sq α

/-! ### Smooth Strictly Convex Planar Ovals via Canonical Support Carriers -/

/-- A $C^3$ closed quadratically convex planar curve (oval) containing the origin in its interior,
parameterized by its $2\pi$-periodic support function $p : \mathbb{R} \to \mathbb{R}$ with
$p(\alpha) > 0$ and radius of curvature $p(\alpha) + p''(\alpha) > 0$. -/
structure SupportOval where
  /-- Support function $p(\alpha) = \max_{x \in \gamma} \langle x, e(\alpha) \rangle$. -/
  support : ℝ → ℝ
  /-- $C^3$ smoothness of the support function. -/
  contDiff_support : ContDiff ℝ 3 support
  /-- $2\pi$-periodicity of the support function. -/
  periodic_support : Function.Periodic support (2 * Real.pi)
  /-- Strict positivity of the support function (the origin lies inside the oval). -/
  support_pos : ∀ α, 0 < support α
  /-- Strict quadratic convexity: $p(\alpha) + p''(\alpha) > 0$. -/
  support_add_second_deriv_pos : ∀ α, 0 < support α + deriv (deriv support) α

namespace SupportOval

variable (γ : SupportOval)

/-- Every `SupportOval` satisfies `ConvexBody.IsPlanarSupportFun`. -/
theorem isPlanarSupportFun : ConvexBody.IsPlanarSupportFun γ.support := by
  rw [ConvexBody.isPlanarSupportFun_def]
  exact ⟨γ.support_pos, γ.periodic_support, γ.contDiff_support.of_le (by norm_num),
    fun θ ↦ by rw [add_comm]; exact γ.support_add_second_deriv_pos θ⟩

/-- Radius of curvature $\rho(\alpha) = p(\alpha) + p''(\alpha) = 1 / k(\alpha)$. -/
noncomputable def radiusOfCurvature (α : ℝ) : ℝ :=
  γ.support α + deriv (deriv γ.support) α

/-- Definitional unfolding of `SupportOval.radiusOfCurvature`. -/
theorem radiusOfCurvature_def (α : ℝ) :
    γ.radiusOfCurvature α = γ.support α + deriv (deriv γ.support) α := (rfl)

/-- Strict positivity of the radius of curvature $\rho(\alpha) > 0$. -/
theorem radiusOfCurvature_pos (α : ℝ) : 0 < γ.radiusOfCurvature α :=
  γ.support_add_second_deriv_pos α

/-- Curvature $k(\alpha) = (p(\alpha) + p''(\alpha))^{-1}$ parameterized by outward normal angle. -/
noncomputable def curvature (α : ℝ) : ℝ :=
  (γ.radiusOfCurvature α)⁻¹

/-- Definitional unfolding of `SupportOval.curvature`. -/
theorem curvature_def (α : ℝ) : γ.curvature α = (γ.radiusOfCurvature α)⁻¹ := (rfl)

/-- Strict positivity of the curvature $k(\alpha) > 0$. -/
theorem curvature_pos (α : ℝ) : 0 < γ.curvature α :=
  inv_pos.mpr (γ.radiusOfCurvature_pos α)

/-- Derivative of the boundary curve `planarSupportCurve γ.support` with respect to normal angle. -/
theorem hasDerivAt_planarSupportCurve (α : ℝ) :
    HasDerivAt (planarSupportCurve γ.support)
      (γ.radiusOfCurvature α • planarTangentVec α) α := by
  rw [radiusOfCurvature_def, add_comm]
  exact ConvexBody.hasDerivAt_planarSupportCurve (γ.contDiff_support.of_le (by norm_num)) α

/-- Projection of `planarSupportCurve γ.support α` onto the tangent direction
`planarTangentVec α`. -/
@[simp]
theorem inner_planarSupportCurve_planarTangentVec (α : ℝ) :
    inner ℝ (planarSupportCurve γ.support α) (planarTangentVec α) = deriv γ.support α := by
  rw [planarSupportCurve_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_planarUnitVec_planarTangentVec, inner_planarTangentVec_self]
  ring

/-- $2\pi$-periodicity of `deriv γ.support`. -/
theorem periodic_deriv_support : Function.Periodic (deriv γ.support) (2 * Real.pi) := by
  intro α
  have hd : Differentiable ℝ γ.support :=
    (γ.contDiff_support.of_le (by norm_num)).differentiable one_ne_zero
  have hcomp :
      deriv (fun t ↦ γ.support (t + 2 * Real.pi)) α = deriv γ.support (α + 2 * Real.pi) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t + 2 * Real.pi) 1 α := (hasDerivAt_id' α).add_const _
    have h2 := ((hd (α + 2 * Real.pi)).hasDerivAt.comp α h1).deriv
    simpa [Function.comp_def] using h2
  rw [← hcomp]
  exact congrArg (fun g ↦ deriv g α) (funext γ.periodic_support)

/-- $2\pi$-periodicity of the boundary curve `planarSupportCurve γ.support`. -/
theorem periodic_planarSupportCurve :
    Function.Periodic (planarSupportCurve γ.support) (2 * Real.pi) := by
  intro α
  simp [planarSupportCurve_def, γ.periodic_support α, γ.periodic_deriv_support α]

/-- Normal-direction width $p(\alpha) + p(\alpha + \pi)$ expressed via `ConvexBody.width` of
`ConvexBody.planarSupportBody γ.support γ.isPlanarSupportFun`. -/
noncomputable def normalWidth (α : ℝ) : ℝ :=
  (planarSupportBody γ.support γ.isPlanarSupportFun).width
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (planarUnitVec α))

/-- Definitional unfolding of `SupportOval.normalWidth`. -/
theorem normalWidth_def (α : ℝ) :
    γ.normalWidth α = (planarSupportBody γ.support γ.isPlanarSupportFun).width
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (planarUnitVec α)) := (rfl)

/-- Explicit support-function formula `normalWidth α = p(α) + p(α + π)`. -/
theorem normalWidth_eq (α : ℝ) :
    γ.normalWidth α = γ.support α + γ.support (α + Real.pi) := by
  set K := planarSupportBody γ.support γ.isPlanarSupportFun
  rw [normalWidth_def, ConvexBody.width_def, ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ← map_neg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))),
    ← ConvexBody.innerSupportFun_eq_supportFun_toDual]
  change K.innerSupportFun (planarUnitVec α) + K.innerSupportFun (-planarUnitVec α) =
    γ.support α + γ.support (α + Real.pi)
  rw [← planarUnitVec_add_pi, innerSupportFun_planarSupportBody, innerSupportFun_planarSupportBody]

/-- Strict positivity of `normalWidth α`. -/
theorem normalWidth_pos (α : ℝ) : 0 < γ.normalWidth α := by
  rw [γ.normalWidth_eq]
  exact add_pos (γ.support_pos α) (γ.support_pos (α + Real.pi))

/-- Half-period invariance `normalWidth (α + π) = normalWidth α`. -/
theorem normalWidth_add_pi (α : ℝ) : γ.normalWidth (α + Real.pi) = γ.normalWidth α := by
  simp only [normalWidth_eq]
  have h : α + Real.pi + Real.pi = α + 2 * Real.pi := by ring
  rw [h, γ.periodic_support α, add_comm]

/-- Parallel-strip width $w_\gamma(\alpha) = p(\alpha + \pi/2) + p(\alpha - \pi/2)$: distance
between the two support lines of $\gamma$ parallel to direction $e(\alpha)$ (Sections 2–4). -/
noncomputable def stripWidth (α : ℝ) : ℝ :=
  γ.normalWidth (α + Real.pi / 2)

/-- Definitional unfolding of `SupportOval.stripWidth`. -/
theorem stripWidth_def (α : ℝ) : γ.stripWidth α = γ.normalWidth (α + Real.pi / 2) := (rfl)

/-- Explicit support-function formula `stripWidth α = p(α + π/2) + p(α - π/2)`. -/
theorem stripWidth_eq (α : ℝ) :
    γ.stripWidth α = γ.support (α + Real.pi / 2) + γ.support (α - Real.pi / 2) := by
  rw [stripWidth_def, γ.normalWidth_eq]
  have h : α + Real.pi / 2 + Real.pi = (α - Real.pi / 2) + 2 * Real.pi := by ring
  rw [h, γ.periodic_support]

/-- Strict positivity of `stripWidth α`. -/
theorem stripWidth_pos (α : ℝ) : 0 < γ.stripWidth α :=
  γ.normalWidth_pos (α + Real.pi / 2)

/-- Half-period invariance `stripWidth (α + π) = stripWidth α`. -/
theorem stripWidth_add_pi (α : ℝ) : γ.stripWidth (α + Real.pi) = γ.stripWidth α := by
  rw [stripWidth_def, show α + Real.pi + Real.pi / 2 = (α + Real.pi / 2) + Real.pi by ring,
    γ.normalWidth_add_pi, ← stripWidth_def]

/-- Diameter of the oval $\gamma$ as `Metric.diam` of `ConvexBody.planarSupportBody`. -/
noncomputable def diam : ℝ :=
  Metric.diam (planarSupportBody γ.support γ.isPlanarSupportFun : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `SupportOval.diam`. -/
theorem diam_def :
    γ.diam =
      Metric.diam
        (planarSupportBody γ.support γ.isPlanarSupportFun : Set (EuclideanSpace ℝ (Fin 2))) :=
  (rfl)

/-- Strict positivity of the diameter `γ.diam > 0`. -/
theorem diam_pos : 0 < γ.diam := by
  set K := planarSupportBody γ.support γ.isPlanarSupportFun
  have hle : dist (planarSupportCurve γ.support 0) (planarSupportCurve γ.support Real.pi) ≤
      γ.diam :=
    Metric.dist_le_diam_of_mem K.isCompact.isBounded
      (planarSupportCurve_mem_planarSupportBody γ.isPlanarSupportFun 0)
      (planarSupportCurve_mem_planarSupportBody γ.isPlanarSupportFun Real.pi)
  have hne : planarSupportCurve γ.support 0 ≠ planarSupportCurve γ.support Real.pi := by
    intro heq
    have h1 := congrArg (fun v ↦ inner ℝ v (planarUnitVec 0)) heq
    rw [inner_planarSupportCurve_planarUnitVec] at h1
    have h2 : planarUnitVec 0 = -planarUnitVec (0 + Real.pi) := by rw [planarUnitVec_add_pi]; simp
    have h3 : inner ℝ (planarSupportCurve γ.support Real.pi) (planarUnitVec 0) =
        -γ.support Real.pi := by
      rw [h2, zero_add, inner_neg_right, inner_planarSupportCurve_planarUnitVec]
    linarith [γ.support_pos 0, γ.support_pos Real.pi]
  exact lt_of_lt_of_le (dist_pos.mpr hne) hle

/-! ### Uniform Curvature and Radius of Curvature Bounds -/

private lemma exists_shift_mem_Icc_two_pi (a t : ℝ) :
    ∃ k : ℤ, t - k * (2 * Real.pi) ∈ Icc a (a + 2 * Real.pi) := by
  refine ⟨⌊(t - a) / (2 * Real.pi)⌋, ?_, ?_⟩
  · have h1 := Int.floor_le ((t - a) / (2 * Real.pi))
    have h2 : 0 < 2 * Real.pi := by positivity
    have h3 := (mul_le_mul_iff_of_pos_right h2).mpr h1
    rw [div_mul_cancel₀ _ h2.ne'] at h3
    linarith
  · have h1 := Int.lt_floor_add_one ((t - a) / (2 * Real.pi))
    have h2 : 0 < 2 * Real.pi := by positivity
    have h3 := (mul_lt_mul_iff_of_pos_right h2).mpr h1
    rw [div_mul_cancel₀ _ h2.ne'] at h3
    linarith

/-- $2\pi$-periodicity of `γ.radiusOfCurvature`. -/
theorem periodic_radiusOfCurvature : Function.Periodic γ.radiusOfCurvature (2 * Real.pi) := by
  intro α
  have hp2 : ContDiff ℝ 2 γ.support := γ.contDiff_support.of_le (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv γ.support) := (contDiff_succ_iff_deriv.mp hp2).2.2
  have hd : Differentiable ℝ (deriv γ.support) := hd1.differentiable one_ne_zero
  have hcomp : deriv (fun t ↦ deriv γ.support (t + 2 * Real.pi)) α =
      deriv (deriv γ.support) (α + 2 * Real.pi) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t + 2 * Real.pi) 1 α := (hasDerivAt_id' α).add_const _
    have h2 := ((hd (α + 2 * Real.pi)).hasDerivAt.comp α h1).deriv
    simpa [Function.comp_def] using h2
  have hper2 : deriv (deriv γ.support) (α + 2 * Real.pi) = deriv (deriv γ.support) α := by
    rw [← hcomp]
    exact congrArg (fun g ↦ deriv g α) (funext γ.periodic_deriv_support)
  simp [radiusOfCurvature_def, γ.periodic_support α, hper2]

/-- Continuity of `γ.radiusOfCurvature`. -/
theorem continuous_radiusOfCurvature : Continuous γ.radiusOfCurvature := by
  have hp0 : ContDiff ℝ 0 γ.support := γ.contDiff_support.of_le zero_le_three
  have hp2 : ContDiff ℝ 2 γ.support := γ.contDiff_support.of_le (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv γ.support) := (contDiff_succ_iff_deriv.mp hp2).2.2
  have hd2 : ContDiff ℝ 0 (deriv (deriv γ.support)) := (contDiff_succ_iff_deriv.mp hd1).2.2
  exact hp0.continuous.add hd2.continuous

/-- Maximum radius of curvature $\max_{\alpha} \rho(\alpha) > 0$ of the oval $\gamma$. -/
noncomputable def maxRadiusOfCurvature : ℝ :=
  sSup (γ.radiusOfCurvature '' Icc 0 (2 * Real.pi))

/-- Definitional unfolding of `SupportOval.maxRadiusOfCurvature`. -/
theorem maxRadiusOfCurvature_def :
    γ.maxRadiusOfCurvature = sSup (γ.radiusOfCurvature '' Icc 0 (2 * Real.pi)) := (rfl)

/-- Every radius of curvature value is bounded above by `γ.maxRadiusOfCurvature`. -/
theorem radiusOfCurvature_le_max (α : ℝ) :
    γ.radiusOfCurvature α ≤ γ.maxRadiusOfCurvature := by
  have hbdd : BddAbove (γ.radiusOfCurvature '' Icc 0 (2 * Real.pi)) :=
    (isCompact_Icc.image γ.continuous_radiusOfCurvature).bddAbove
  obtain ⟨k, hk⟩ := exists_shift_mem_Icc_two_pi 0 α
  have hper : γ.radiusOfCurvature (α - k * (2 * Real.pi)) = γ.radiusOfCurvature α := by
    have := γ.periodic_radiusOfCurvature.int_mul (-k) α
    simpa [sub_eq_add_neg, neg_mul] using this
  rw [← hper, maxRadiusOfCurvature_def]
  exact le_csSup hbdd ⟨_, by simpa using hk, rfl⟩

/-- Strict positivity of `γ.maxRadiusOfCurvature`. -/
theorem maxRadiusOfCurvature_pos : 0 < γ.maxRadiusOfCurvature :=
  lt_of_lt_of_le (γ.radiusOfCurvature_pos 0) (γ.radiusOfCurvature_le_max 0)

/-- Minimum curvature $m = (\max_\alpha \rho(\alpha))^{-1} > 0$ of the oval $\gamma$. -/
noncomputable def minCurvature : ℝ :=
  (γ.maxRadiusOfCurvature)⁻¹

/-- Definitional unfolding of `SupportOval.minCurvature`. -/
theorem minCurvature_def : γ.minCurvature = (γ.maxRadiusOfCurvature)⁻¹ := (rfl)

/-- Strict positivity of `γ.minCurvature`. -/
theorem minCurvature_pos : 0 < γ.minCurvature :=
  inv_pos.mpr γ.maxRadiusOfCurvature_pos

/-- Uniform lower bound `γ.minCurvature ≤ γ.curvature α` across all normal angles. -/
theorem minCurvature_le_curvature (α : ℝ) : γ.minCurvature ≤ γ.curvature α := by
  rw [minCurvature_def, curvature_def]
  exact inv_anti₀ (γ.radiusOfCurvature_pos α) (γ.radiusOfCurvature_le_max α)

/-! ### Exterior Tangent Rays, Auxiliary Circle, and Outer Length Billiard Map -/

/-- Negative tangent angle $\alpha \in [0, 2\pi)$ from an exterior point $A$ to $\gamma$, where
the positive tangent ray from `planarSupportCurve γ.support α` passes through $A$. -/
noncomputable def negTangentAngle (A : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Classical.epsilon fun α : ℝ ↦
    α ∈ Ico 0 (2 * Real.pi) ∧
    inner ℝ A (planarUnitVec α) = γ.support α ∧
    0 < inner ℝ (A - planarSupportCurve γ.support α) (planarTangentVec α)

/-- Definitional unfolding of `SupportOval.negTangentAngle`. -/
theorem negTangentAngle_def (A : EuclideanSpace ℝ (Fin 2)) :
    γ.negTangentAngle A =
      Classical.epsilon fun α : ℝ ↦
        α ∈ Ico 0 (2 * Real.pi) ∧
        inner ℝ A (planarUnitVec α) = γ.support α ∧
        0 < inner ℝ (A - planarSupportCurve γ.support α) (planarTangentVec α) := (rfl)

/-- Positive tangent angle $\alpha' \in (\alpha, \alpha + \pi)$ from an exterior point $A$ to
$\gamma$, where the negative tangent ray from `planarSupportCurve γ.support α'` passes through
$A$. -/
noncomputable def posTangentAngle (A : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Classical.epsilon fun α' : ℝ ↦
    α' ∈ Ioo (γ.negTangentAngle A) (γ.negTangentAngle A + Real.pi) ∧
    inner ℝ A (planarUnitVec α') = γ.support α' ∧
    inner ℝ (A - planarSupportCurve γ.support α') (planarTangentVec α') < 0

/-- Definitional unfolding of `SupportOval.posTangentAngle`. -/
theorem posTangentAngle_def (A : EuclideanSpace ℝ (Fin 2)) :
    γ.posTangentAngle A =
      Classical.epsilon fun α' : ℝ ↦
        α' ∈ Ioo (γ.negTangentAngle A) (γ.negTangentAngle A + Real.pi) ∧
        inner ℝ A (planarUnitVec α') = γ.support α' ∧
        inner ℝ (A - planarSupportCurve γ.support α') (planarTangentVec α') < 0 := (rfl)

/-- Negative tangency point $x = \gamma(\alpha)$ on the oval from an exterior point $A$. -/
noncomputable def negTangentPt (A : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarSupportCurve γ.support (γ.negTangentAngle A)

/-- Definitional unfolding of `SupportOval.negTangentPt`. -/
theorem negTangentPt_def (A : EuclideanSpace ℝ (Fin 2)) :
    γ.negTangentPt A = planarSupportCurve γ.support (γ.negTangentAngle A) := (rfl)

/-- Positive tangency point $x' = \gamma(\alpha')$ on the oval from an exterior point $A$. -/
noncomputable def posTangentPt (A : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarSupportCurve γ.support (γ.posTangentAngle A)

/-- Definitional unfolding of `SupportOval.posTangentPt`. -/
theorem posTangentPt_def (A : EuclideanSpace ℝ (Fin 2)) :
    γ.posTangentPt A = planarSupportCurve γ.support (γ.posTangentAngle A) := (rfl)

/-- Interior angle $\varphi = \angle xAx' = \pi - (\alpha' - \alpha) \in (0, \pi)$ between the
tangent segments $Ax$ and $Ax'$. -/
noncomputable def tangentAngle (A : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.pi - (γ.posTangentAngle A - γ.negTangentAngle A)

/-- Definitional unfolding of `SupportOval.tangentAngle`. -/
theorem tangentAngle_def (A : EuclideanSpace ℝ (Fin 2)) :
    γ.tangentAngle A = Real.pi - (γ.posTangentAngle A - γ.negTangentAngle A) := (rfl)

/-- Radius $R_C = |Ax'| \cot(\varphi / 2)$ of the auxiliary circle tangent to $\gamma$ at $x'$
and tangent to line $Ax$. -/
noncomputable def auxCircleRadius (A : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dist A (γ.posTangentPt A) / Real.tan (γ.tangentAngle A / 2)

/-- Definitional unfolding of `SupportOval.auxCircleRadius`. -/
theorem auxCircleRadius_def (A : EuclideanSpace ℝ (Fin 2)) :
    γ.auxCircleRadius A = dist A (γ.posTangentPt A) / Real.tan (γ.tangentAngle A / 2) := (rfl)

/-- Center $C = x' + R_C (\cos\alpha', \sin\alpha')$ of the auxiliary circle involved in defining
$F(A)$. -/
noncomputable def auxCircleCenter (A : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  γ.posTangentPt A + γ.auxCircleRadius A • planarUnitVec (γ.posTangentAngle A)

/-- Definitional unfolding of `SupportOval.auxCircleCenter`. -/
theorem auxCircleCenter_def (A : EuclideanSpace ℝ (Fin 2)) :
    γ.auxCircleCenter A =
      γ.posTangentPt A + γ.auxCircleRadius A • planarUnitVec (γ.posTangentAngle A) := (rfl)

/-- Outgoing positive tangency angle $\alpha'' \in (\alpha', \alpha' + \pi)$ of the second common
tangent to $\gamma$ and the auxiliary circle centered at `auxCircleCenter γ A`. -/
noncomputable def outTangentAngle (A : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Classical.epsilon fun α'' : ℝ ↦
    α'' ∈ Ioo (γ.posTangentAngle A) (γ.posTangentAngle A + Real.pi) ∧
    inner ℝ (γ.auxCircleCenter A) (planarUnitVec α'') - γ.support α'' = -γ.auxCircleRadius A

/-- Definitional unfolding of `SupportOval.outTangentAngle`. -/
theorem outTangentAngle_def (A : EuclideanSpace ℝ (Fin 2)) :
    γ.outTangentAngle A =
      Classical.epsilon fun α'' : ℝ ↦
        α'' ∈ Ioo (γ.posTangentAngle A) (γ.posTangentAngle A + Real.pi) ∧
        inner ℝ (γ.auxCircleCenter A) (planarUnitVec α'') - γ.support α'' =
          -γ.auxCircleRadius A := (rfl)

/-- The outer length billiard reflection $F(A) = A'$: the intersection of the positive tangent
line $Ax'$ and the second common tangent line to $\gamma$ and the auxiliary circle at
$\gamma(\alpha'')$. -/
noncomputable def outerLengthBilliard (A : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let α' := γ.posTangentAngle A
  let α'' := γ.outTangentAngle A
  let t := (γ.support α'' - inner ℝ (planarSupportCurve γ.support α') (planarUnitVec α'')) /
    Real.sin (α'' - α')
  planarSupportCurve γ.support α' + t • planarTangentVec α'

/-- Definitional unfolding of `SupportOval.outerLengthBilliard`. -/
theorem outerLengthBilliard_def (A : EuclideanSpace ℝ (Fin 2)) :
    γ.outerLengthBilliard A =
      let α' := γ.posTangentAngle A
      let α'' := γ.outTangentAngle A
      let t := (γ.support α'' - inner ℝ (planarSupportCurve γ.support α') (planarUnitVec α'')) /
        Real.sin (α'' - α')
      planarSupportCurve γ.support α' + t • planarTangentVec α' := (rfl)

/-! ### Concrete Circle and Ellipse Witnesses -/

/-- Circle of radius $r > 0$ centered at the origin as a `SupportOval`. -/
noncomputable def circle (r : ℝ) (hr : 0 < r) : SupportOval where
  support := fun _ ↦ r
  contDiff_support := contDiff_const
  periodic_support := fun _ ↦ rfl
  support_pos := fun _ ↦ hr
  support_add_second_deriv_pos := fun _ ↦ by
    have hd : deriv (fun _ : ℝ ↦ r) = 0 := by ext t; simp
    rw [hd]
    simpa using hr

@[simp]
theorem circle_support (r : ℝ) (hr : 0 < r) (α : ℝ) : (circle r hr).support α = r := (rfl)

@[simp]
theorem circle_normalWidth (r : ℝ) (hr : 0 < r) (α : ℝ) :
    (circle r hr).normalWidth α = 2 * r := by
  simp [normalWidth_eq]; ring

@[simp]
theorem circle_stripWidth (r : ℝ) (hr : 0 < r) (α : ℝ) :
    (circle r hr).stripWidth α = 2 * r := by
  simp [stripWidth_eq]; ring

private lemma ellipse_quad_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    0 < a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2 := by
  have hm : 0 < min (a ^ 2) (b ^ 2) := lt_min (sq_pos_of_pos ha) (sq_pos_of_pos hb)
  calc 0 < min (a ^ 2) (b ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2) := by
        rw [Real.cos_sq_add_sin_sq, mul_one]; exact hm
    _ ≤ a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2 := by
        nlinarith [min_le_left (a ^ 2) (b ^ 2), min_le_right (a ^ 2) (b ^ 2),
          sq_nonneg (Real.cos α), sq_nonneg (Real.sin α)]

/-- Standard axis-aligned ellipse $x^2 / a^2 + y^2 / b^2 = 1$ ($a, b > 0$) as a non-circular
`SupportOval` with support function $p(\alpha) = \sqrt{a^2 \cos^2\alpha + b^2 \sin^2\alpha}$. -/
noncomputable def ellipse (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : SupportOval where
  support := fun α ↦ Real.sqrt (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2)
  contDiff_support := by
    have hq : ContDiff ℝ 3 (fun α ↦ a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2) :=
      ((contDiff_const.mul (Real.contDiff_cos.pow 2)).add
        (contDiff_const.mul (Real.contDiff_sin.pow 2)))
    exact hq.sqrt fun α ↦ (ellipse_quad_pos ha hb α).ne'
  periodic_support := fun α ↦ by
    simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  support_pos := fun α ↦ Real.sqrt_pos.mpr (ellipse_quad_pos ha hb α)
  support_add_second_deriv_pos := fun α ↦ by
    set q : ℝ → ℝ := fun t ↦ a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2
    set p : ℝ → ℝ := fun t ↦ Real.sqrt (q t)
    have hq_pos : ∀ t, 0 < q t := ellipse_quad_pos ha hb
    have hp_pos : ∀ t, 0 < p t := fun t ↦ Real.sqrt_pos.mpr (hq_pos t)
    have hq_deriv : ∀ t, HasDerivAt q (2 * (b ^ 2 - a ^ 2) * Real.sin t * Real.cos t) t := by
      intro t
      have hc := ((Real.hasDerivAt_cos t).pow 2).const_mul (a ^ 2)
      have hs := ((Real.hasDerivAt_sin t).pow 2).const_mul (b ^ 2)
      convert hc.add hs using 1
      ring
    have hp_deriv : ∀ t, HasDerivAt p
        (((b ^ 2 - a ^ 2) * Real.sin t * Real.cos t) / p t) t := by
      intro t
      have h := (hq_deriv t).sqrt (hq_pos t).ne'
      convert h using 1
      dsimp only [p]
      field_simp [(Real.sqrt_pos.mpr (hq_pos t)).ne']
    have hdp_eq : deriv p = fun t ↦ ((b ^ 2 - a ^ 2) * Real.sin t * Real.cos t) / p t :=
      funext fun t ↦ (hp_deriv t).deriv
    rw [hdp_eq]
    have hnum_deriv : HasDerivAt (fun t ↦ (b ^ 2 - a ^ 2) * Real.sin t * Real.cos t)
        ((b ^ 2 - a ^ 2) * (Real.cos α ^ 2 - Real.sin α ^ 2)) α := by
      have h1 := ((Real.hasDerivAt_sin α).const_mul (b ^ 2 - a ^ 2)).mul (Real.hasDerivAt_cos α)
      convert h1 using 1
      ring
    have hquot_deriv := hnum_deriv.div (hp_deriv α) (hp_pos α).ne'
    have hquot_eq : deriv (fun t ↦ (b ^ 2 - a ^ 2) * Real.sin t * Real.cos t / p t) α =
        deriv ((fun t ↦ (b ^ 2 - a ^ 2) * Real.sin t * Real.cos t) / p) α := rfl
    rw [hquot_eq, hquot_deriv.deriv]
    have hp_sq : p α ^ 2 = q α := Real.sq_sqrt (hq_pos α).le
    have hid : p α + ((b ^ 2 - a ^ 2) * (Real.cos α ^ 2 - Real.sin α ^ 2) * p α -
        (b ^ 2 - a ^ 2) * Real.sin α * Real.cos α *
          (((b ^ 2 - a ^ 2) * Real.sin α * Real.cos α) / p α)) / p α ^ 2 =
        (a ^ 2 * b ^ 2) / p α ^ 3 := by
      field_simp [(hp_pos α).ne']
      have hp4 : p α ^ 4 = q α ^ 2 := by calc
        p α ^ 4 = (p α ^ 2) ^ 2 := by ring
        _ = q α ^ 2 := by rw [hp_sq]
      rw [hp4, hp_sq]
      dsimp only [q]
      linear_combination (a ^ 2 * b ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2 + 1)) *
        Real.cos_sq_add_sin_sq α
    rw [hid]
    exact div_pos (mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb)) (pow_pos (hp_pos α) 3)

@[simp]
theorem ellipse_support (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    (ellipse a b ha hb).support α = Real.sqrt (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2) :=
  (rfl)

@[simp]
theorem ellipse_normalWidth (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    (ellipse a b ha hb).normalWidth α =
      2 * Real.sqrt (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2) := by
  simp [normalWidth_eq, Real.cos_add_pi, Real.sin_add_pi]
  ring

@[simp]
theorem ellipse_stripWidth (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    (ellipse a b ha hb).stripWidth α =
      2 * Real.sqrt (a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2) := by
  simp [stripWidth_eq, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  ring

end SupportOval

/-- Outer length billiard map on a line segment $PQ$ (with $P \neq Q$): for a point $C$ outside
the line $PQ$, $G(C)$ lies on the ray from $Q$ beyond $Q$ (in the direction $Q - C$) with the
same focal sum $\|G(C) - P\| + \|G(C) - Q\| = \|C - P\| + \|C - Q\|$. -/
noncomputable def segmentOuterLengthBilliard (P Q C : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let s := dist C P + dist C Q
  let u := (dist Q C)⁻¹ • (Q - C)
  let t := (s ^ 2 - dist Q P ^ 2) / (2 * (s + inner ℝ (Q - P) u))
  Q + t • u

/-- Definitional unfolding of `segmentOuterLengthBilliard`. -/
theorem segmentOuterLengthBilliard_def (P Q C : EuclideanSpace ℝ (Fin 2)) :
    segmentOuterLengthBilliard P Q C =
      let s := dist C P + dist C Q
      let u := (dist Q C)⁻¹ • (Q - C)
      let t := (s ^ 2 - dist Q P ^ 2) / (2 * (s + inner ℝ (Q - P) u))
      Q + t • u := (rfl)

/-- Focal-sum invariance of the outer length billiard map on a segment $PQ$:
$\|G(C) - P\| + \|G(C) - Q\| = \|C - P\| + \|C - Q\|$ whenever $\|P - Q\| < \|C - P\| + \|C - Q\|$.
-/
theorem dist_add_dist_segmentOuterLengthBilliard {P Q C : EuclideanSpace ℝ (Fin 2)}
    (hQC : Q ≠ C) (hstrict : dist Q P < dist C P + dist C Q) :
    dist (segmentOuterLengthBilliard P Q C) P + dist (segmentOuterLengthBilliard P Q C) Q =
      dist C P + dist C Q := by
  set s := dist C P + dist C Q
  set u := (dist Q C)⁻¹ • (Q - C)
  set t := (s ^ 2 - dist Q P ^ 2) / (2 * (s + inner ℝ (Q - P) u))
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (dist_pos.mpr hQC), ← dist_eq_norm,
      inv_mul_cancel₀ (dist_pos.mpr hQC).ne']
  have hinner_ge : -dist Q P ≤ inner ℝ (Q - P) u := by
    have hcs := abs_real_inner_le_norm (Q - P) u
    rw [hu_norm, mul_one, ← dist_eq_norm] at hcs
    linarith [(abs_le.mp hcs).1]
  have hden_pos : 0 < s + inner ℝ (Q - P) u := by linarith
  have ht_pos : 0 < t := by
    refine div_pos ?_ (by positivity)
    have : 0 ≤ dist Q P := dist_nonneg
    nlinarith
  have hst_pos : 0 < s - t := by
    have hnum : s - t = (s ^ 2 + 2 * s * inner ℝ (Q - P) u + dist Q P ^ 2) /
        (2 * (s + inner ℝ (Q - P) u)) := by
      dsimp only [t]
      field_simp [hden_pos.ne']
      ring
    rw [hnum]
    refine div_pos ?_ (by positivity)
    have : 0 ≤ dist Q P := dist_nonneg
    nlinarith
  have hDQ : dist (Q + t • u) Q = t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      hu_norm, mul_one]
  have hDP_sq : dist (Q + t • u) P ^ 2 = (s - t) ^ 2 := by
    rw [dist_eq_norm, show Q + t • u - P = (Q - P) + t • u by abel, norm_add_sq_real,
      inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hu_norm, mul_one,
      ← dist_eq_norm]
    have ht_eq : 2 * t * (s + inner ℝ (Q - P) u) = s ^ 2 - dist Q P ^ 2 := by
      dsimp only [t]
      field_simp [hden_pos.ne']
    linarith
  have hDP : dist (Q + t • u) P = s - t := by
    have h1 := sq_eq_sq₀ dist_nonneg hst_pos.le |>.mp hDP_sq
    exact h1
  rw [segmentOuterLengthBilliard_def]
  dsimp only
  rw [hDP, hDQ]
  ring

end Papers.arxiv_2510_08370
