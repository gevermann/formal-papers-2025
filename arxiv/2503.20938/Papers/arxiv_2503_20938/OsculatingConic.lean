module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Díaz Fuentes, J. Estrada Sarlabous, V.
   Hernández Mederos, "ConicCurv: A curvature estimation algorithm for planar polygons",
   arXiv:2503.20938v1, https://arxiv.org/abs/2503.20938. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20938.BezierConic
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Frenet-Frame Conic Representation and Osculating Conic Contact

Formalization of the Frenet-frame rational conic parametrization and fourth- and fifth-order
osculating conic contact machinery for Section 4 (`sec:apporder`) of R. Díaz Fuentes, J. Estrada
Sarlabous, and V. Hernández Mederos, *ConicCurv: A curvature estimation algorithm for planar
polygons* (`arXiv:2503.20938v1`), under standard Lean axioms.

## Main declarations

* **Frenet-frame conic and rational arc**: `frenetConicMatrix`, `frenetConicMatrix_isSymm`,
  `frenetConicMatrix_det`, `isOnConic_frenetConicMatrix_iff`, `frenetConicDenom`, `frenetConicArc`,
  `isOnConic_frenetConicArc`, `contDiffAt_frenetConicArc`, `deriv_frenetConicArc_zero`,
  `planarSignedCurvature_frenetConicArc_zero`, and `exists_Ioo_injOn_frenetConicArc`.
* **Frenet local curve and osculating conic**: `frenetFrameAngle`, `frenetLocalCurve`,
  `curve_eq_planarRot_frenetLocalCurve`, `frenetOsculatingMatrix`, `frenetOsculatingCurve`,
  `frenetLocalCurve_coord0_sub_linear_isBigO_sq`, `frenetLocalCurve_coord1_sub_quad_isBigO_cube`,
  `frenetLocalCurve_sub_frenetOsculatingCurve_isBigO_pow_five`, and
  `frenetLocalCurve_sub_frenetOsculatingCurve_coords_isBigO_pow_six`.

## Source correspondence

* Section 4 (`sec:apporder`, lines 539–620): local Frenet-frame coordinates (`frenetLocalCurve`),
  quadratic parabola expansion, and fourth- and fifth-order osculating conic approximation
  (`frenetOsculatingCurve`) underlying Eq. `(4.1)` (`\eqref{O4}`) and the curvature order proof.

## Formalization Notes

* Section 4 (`sec:apporder`, lines 546–562): fourth-order osculating conic contact requires `C^5`
  regularity (and `C^6` for the fifth-order normal jet expansion) together with nonvanishing
  signed curvature `planarSignedCurvature γ s₀ ≠ 0`.
-/

public section

namespace Papers.arxiv_2503_20938

open Matrix Filter Topology Asymptotics
open scoped Matrix Real ContDiff InnerProductSpace EuclideanSpace

/-! ### Section 1: Frenet-Frame Conic Matrix and Rational Conic Arc -/

section FrenetConic

/-- Symmetric $3 \times 3$ matrix of a conic tangent to the horizontal axis at the origin in
Frenet coordinates, corresponding to `y = (α / 2) * x ^ 2 + β * x * y + (γ / 2) * y ^ 2`. -/
def frenetConicMatrix (α β γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-α, -β, 0], ![-β, -γ, 1], ![0, 1, 0]]
/-- Definitional unfolding of `frenetConicMatrix`. -/
theorem frenetConicMatrix_def (α β γ : ℝ) :
    frenetConicMatrix α β γ = Matrix.of ![![-α, -β, 0], ![-β, -γ, 1], ![0, 1, 0]] := by rfl
/-- The Frenet-frame conic matrix `frenetConicMatrix α β γ` is symmetric. -/
theorem frenetConicMatrix_isSymm (α β γ : ℝ) : (frenetConicMatrix α β γ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- The determinant of `frenetConicMatrix α β γ` equals the curvature parameter `α`. -/
@[simp] theorem frenetConicMatrix_det (α β γ : ℝ) : (frenetConicMatrix α β γ).det = α := by
  rw [frenetConicMatrix_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
/-- Tangent covector of `frenetConicMatrix α β γ` at the origin `(0, 0)`. -/
@[simp] theorem frenetConicMatrix_mulVec_zero (α β γ : ℝ) :
    (frenetConicMatrix α β γ).mulVec (EuclideanGeometry.affineToProj 0) = ![0, 1, 0] := by
  ext i; fin_cases i <;> simp [frenetConicMatrix_def, EuclideanGeometry.affineToProj_def,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]
/-- Affine equation of `frenetConicMatrix α β γ`: a point `p` lies on the conic iff
`p 1 = α / 2 * p 0 ^ 2 + β * p 0 * p 1 + γ / 2 * p 1 ^ 2`. -/
theorem isOnConic_frenetConicMatrix_iff (α β γ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.IsOnConic (frenetConicMatrix α β γ) (EuclideanGeometry.affineToProj p) ↔
      p 1 = α / 2 * p 0 ^ 2 + β * p 0 * p 1 + γ / 2 * p 1 ^ 2 := by
  rw [EuclideanGeometry.isOnConic_iff, frenetConicMatrix_def]
  simp only [EuclideanGeometry.affineToProj_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> intro h <;> linarith

/-- Quadratic denominator `1 + β * w + (α * γ / 4) * w ^ 2` of `frenetConicArc`. -/
noncomputable def frenetConicDenom (α β γ w : ℝ) : ℝ := 1 + β * w + (α * γ / 4) * w ^ 2
/-- Definitional unfolding of `frenetConicDenom`. -/
theorem frenetConicDenom_def (α β γ w : ℝ) :
    frenetConicDenom α β γ w = 1 + β * w + (α * γ / 4) * w ^ 2 := by rfl
/-- Evaluation of `frenetConicDenom` at `0`. -/
@[simp] theorem frenetConicDenom_zero (α β γ : ℝ) : frenetConicDenom α β γ 0 = 1 := by
  simp [frenetConicDenom_def]
private lemma contDiff_frenetConicDenom {n : WithTop ℕ∞} (α β γ : ℝ) :
    ContDiff ℝ n (frenetConicDenom α β γ) := by
  change ContDiff ℝ n fun w ↦ 1 + β * w + (α * γ / 4) * w ^ 2; fun_prop
/-- The denominator `frenetConicDenom α β γ` is strictly positive on a neighborhood of `0`. -/
theorem eventually_frenetConicDenom_pos (α β γ : ℝ) :
    ∀ᶠ w in 𝓝 0, 0 < frenetConicDenom α β γ w :=
  ((contDiff_frenetConicDenom (n := 0) α β γ).continuous.continuousAt).eventually
    (Ioi_mem_nhds (by simp))

/-- Rational parametrization `w ↦ (w / D(w), (α / 2 * w ^ 2) / D(w))` of `frenetConicMatrix`. -/
noncomputable def frenetConicArc (α β γ w : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![w / frenetConicDenom α β γ w, (α / 2 * w ^ 2) / frenetConicDenom α β γ w]
/-- Definitional unfolding of `frenetConicArc`. -/
theorem frenetConicArc_def (α β γ w : ℝ) :
    frenetConicArc α β γ w = WithLp.toLp 2
      ![w / frenetConicDenom α β γ w, (α / 2 * w ^ 2) / frenetConicDenom α β γ w] := by rfl
/-- First coordinate of `frenetConicArc`. -/
@[simp] theorem frenetConicArc_apply_zero (α β γ w : ℝ) :
    frenetConicArc α β γ w 0 = w / frenetConicDenom α β γ w := by rfl
/-- Second coordinate of `frenetConicArc`. -/
@[simp] theorem frenetConicArc_apply_one (α β γ w : ℝ) :
    frenetConicArc α β γ w 1 = (α / 2 * w ^ 2) / frenetConicDenom α β γ w := by rfl
/-- Evaluation of `frenetConicArc` at `0`. -/
@[simp] theorem frenetConicArc_zero (α β γ : ℝ) : frenetConicArc α β γ 0 = 0 := by
  ext i; fin_cases i <;> simp
/-- Every point `frenetConicArc α β γ w` with `frenetConicDenom α β γ w ≠ 0` lies on
`frenetConicMatrix α β γ`. -/
theorem isOnConic_frenetConicArc {α β γ w : ℝ} (hD : frenetConicDenom α β γ w ≠ 0) :
    EuclideanGeometry.IsOnConic (frenetConicMatrix α β γ)
      (EuclideanGeometry.affineToProj (frenetConicArc α β γ w)) := by
  rw [isOnConic_frenetConicMatrix_iff, frenetConicArc_apply_zero, frenetConicArc_apply_one]
  have hD_eq := frenetConicDenom_def α β γ w; field_simp [hD]; rw [hD_eq]; ring
/-- Near `w = 0`, `frenetConicArc α β γ w` lies on `frenetConicMatrix α β γ`. -/
theorem eventually_isOnConic_frenetConicArc (α β γ : ℝ) :
    ∀ᶠ w in 𝓝 0, EuclideanGeometry.IsOnConic (frenetConicMatrix α β γ)
      (EuclideanGeometry.affineToProj (frenetConicArc α β γ w)) :=
  (eventually_frenetConicDenom_pos α β γ).mono fun _ hw ↦ isOnConic_frenetConicArc hw.ne'
private lemma frenetConicArc_eq_basis (α β γ : ℝ) :
    frenetConicArc α β γ = fun w ↦
      (w / frenetConicDenom α β γ w) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        ((α / 2 * w ^ 2) / frenetConicDenom α β γ w) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  ext w i; fin_cases i <;> simp [frenetConicArc_def, EuclideanSpace.basisFun_apply]
/-- Smoothness (`ContDiffAt ℝ n`) of `frenetConicArc α β γ` at `w = 0`. -/
theorem contDiffAt_frenetConicArc (n : ℕ) (α β γ : ℝ) :
    ContDiffAt ℝ n (frenetConicArc α β γ) 0 := by
  rw [frenetConicArc_eq_basis]
  have hDen := (contDiff_frenetConicDenom (n := n) α β γ).contDiffAt (x := 0)
  have hD : frenetConicDenom α β γ 0 ≠ 0 := by simp
  exact ((contDiffAt_id.div hDen hD).smul contDiffAt_const).add
    (((contDiffAt_const.mul (contDiffAt_id.pow 2)).div hDen hD).smul contDiffAt_const)


private lemma hasDerivAt_frenetConicDenom (α β γ w : ℝ) :
    HasDerivAt (frenetConicDenom α β γ) (β + α * γ / 2 * w) w := by
  change HasDerivAt (fun u ↦ 1 + β * u + (α * γ / 4) * u ^ 2) _ w
  convert ((hasDerivAt_const w (1 : ℝ)).fun_add ((hasDerivAt_id' w).const_mul β)).fun_add
    (((hasDerivAt_id' w).fun_pow 2).const_mul (α * γ / 4)) using 1; norm_num; ring

private lemma hasDerivAt_frenetConicArc_of_ne_zero {α β γ w : ℝ}
    (hD : frenetConicDenom α β γ w ≠ 0) :
    HasDerivAt (frenetConicArc α β γ)
      (((frenetConicDenom α β γ w - w * (β + α * γ / 2 * w)) / frenetConicDenom α β γ w ^ 2) •
          EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (((α * w) * frenetConicDenom α β γ w - (α / 2 * w ^ 2) * (β + α * γ / 2 * w)) /
          frenetConicDenom α β γ w ^ 2) • EuclideanSpace.basisFun (Fin 2) ℝ 1) w := by
  rw [frenetConicArc_eq_basis]; have hDen := hasDerivAt_frenetConicDenom α β γ w
  have h0 : HasDerivAt (fun u ↦ u / frenetConicDenom α β γ u)
      ((frenetConicDenom α β γ w - w * (β + α * γ / 2 * w)) / frenetConicDenom α β γ w ^ 2) w := by
    simpa only [one_mul] using (hasDerivAt_id' w).fun_div hDen hD
  have hnum1 : HasDerivAt (fun u : ℝ ↦ α / 2 * u ^ 2) (α * w) w := by
    convert ((hasDerivAt_id' w).fun_pow 2).const_mul (α / 2) using 1; norm_num; ring
  exact (h0.smul_const _).fun_add ((hnum1.fun_div hDen hD).smul_const _)

/-- Unit horizontal velocity of `frenetConicArc α β γ` at `w = 0`. -/
theorem deriv_frenetConicArc_zero (α β γ : ℝ) :
    deriv (frenetConicArc α β γ) 0 = WithLp.toLp 2 ![1, 0] := by
  rw [(hasDerivAt_frenetConicArc_of_ne_zero (α := α) (β := β) (γ := γ) (w := 0) (by simp)).deriv]
  ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

private lemma deriv_deriv_frenetConicArc_zero (α β γ : ℝ) :
    deriv (deriv (frenetConicArc α β γ)) 0 = WithLp.toLp 2 ![-2 * β, α] := by
  have hev := (eventually_frenetConicDenom_pos α β γ).mono fun w hw ↦
    (hasDerivAt_frenetConicArc_of_ne_zero hw.ne').deriv
  have hD0 : HasDerivAt (frenetConicDenom α β γ) β 0 := by
    simpa using hasDerivAt_frenetConicDenom α β γ 0
  have hD2 : HasDerivAt (fun w ↦ frenetConicDenom α β γ w ^ 2) (2 * β) 0 := by
    convert hD0.fun_pow 2 using 1; simp
  have hD' : HasDerivAt (fun w : ℝ ↦ β + α * γ / 2 * w) (α * γ / 2) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) β).fun_add ((hasDerivAt_id' 0).const_mul (α * γ / 2))
  have hn0 := hD0.fun_sub ((hasDerivAt_id' (0 : ℝ)).fun_mul hD')
  have hn1 := (((hasDerivAt_id' (0 : ℝ)).const_mul α).fun_mul hD0).fun_sub
    ((((hasDerivAt_id' (0 : ℝ)).fun_pow 2).const_mul (α / 2)).fun_mul hD')
  rw [((((hn0.fun_div hD2 (by simp)).smul_const _).fun_add
    ((hn1.fun_div hD2 (by simp)).smul_const _)).congr_of_eventuallyEq hev).deriv]
  ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

private lemma norm_stdBasis_zero : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct]; norm_num [dotProduct, Fin.sum_univ_two]

/-- The signed curvature of `frenetConicArc α β γ` at `w = 0` equals `α`. -/
@[simp] theorem planarSignedCurvature_frenetConicArc_zero (α β γ : ℝ) :
    EuclideanGeometry.planarSignedCurvature (frenetConicArc α β γ) 0 = α := by
  rw [EuclideanGeometry.planarSignedCurvature_def, deriv_frenetConicArc_zero,
    deriv_deriv_frenetConicArc_zero, norm_stdBasis_zero, EuclideanGeometry.planarCross_def]
  norm_num

private lemma exists_Ioo_injOn_of_deriv_coord0_pos
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {P : ℝ → Prop}
    (hf_cd : ContDiffAt ℝ 1 f 0) (hf_d0 : 0 < deriv f 0 0) (hP : ∀ᶠ x in 𝓝 0, P x) :
    ∃ δ > 0, (∀ x ∈ Set.Ioo (-δ) δ, P x) ∧
      StrictMonoOn (fun x ↦ f x 0) (Set.Ioo (-δ) δ) ∧ Set.InjOn f (Set.Ioo (-δ) δ) := by
  let pr0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hg_cd : ContDiffAt ℝ 1 (fun x ↦ f x 0) 0 := pr0.contDiff.contDiffAt.comp 0 hf_cd
  have hg_d0 : deriv (fun x ↦ f x 0) 0 = deriv f 0 0 :=
    (pr0.hasFDerivAt.comp_hasDerivAt 0 (hf_cd.differentiableAt one_ne_zero).hasDerivAt).deriv
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), P x ∧ DifferentiableAt ℝ (fun u ↦ f u 0) x ∧
      0 < deriv (fun u ↦ f u 0) x := by
    filter_upwards [hP, (hg_cd.eventually (by norm_num)).mono fun x hx ↦ hx.differentiableAt
      one_ne_zero, (hg_cd.derivWithin (m := 0) (by norm_num)).continuousAt.eventually
        (Ioi_mem_nhds (hg_d0.symm ▸ hf_d0))] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hmem : ∀ x ∈ Set.Ioo (-δ) δ, x ∈ Metric.ball (0 : ℝ) δ := fun x hx ↦ by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  have hmono : StrictMonoOn (fun x ↦ f x 0) (Set.Ioo (-δ) δ) :=
    strictMonoOn_of_deriv_pos (convex_Ioo (-δ) δ)
      (fun x hx ↦ (hball x (hmem x hx)).2.1.continuousAt.continuousWithinAt)
      (fun x hx ↦ (hball x (hmem x (interior_subset hx))).2.2)
  exact ⟨δ, hδ, fun x hx ↦ (hball x (hmem x hx)).1, hmono,
    fun u hu v hv huv ↦ hmono.injOn hu hv (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) huv)⟩

/-- Local strict monotonicity of the first coordinate and local injectivity of `frenetConicArc` on
an open interval `(-δ, δ)` around `0`. -/
theorem exists_Ioo_injOn_frenetConicArc (α β γ : ℝ) :
    ∃ δ > 0, (∀ w ∈ Set.Ioo (-δ) δ, 0 < frenetConicDenom α β γ w) ∧
      StrictMonoOn (fun w ↦ frenetConicArc α β γ w 0) (Set.Ioo (-δ) δ) ∧
      Set.InjOn (frenetConicArc α β γ) (Set.Ioo (-δ) δ) :=
  exists_Ioo_injOn_of_deriv_coord0_pos (contDiffAt_frenetConicArc 1 α β γ)
    (by simp [deriv_frenetConicArc_zero]) (eventually_frenetConicDenom_pos α β γ)

/-- Neighborhood form of local injectivity and conic incidence for `frenetConicArc`. -/
theorem exists_nhds_injOn_frenetConicArc (α β γ : ℝ) :
    ∃ U ∈ 𝓝 (0 : ℝ), Set.InjOn (frenetConicArc α β γ) U ∧
      ∀ w ∈ U, EuclideanGeometry.IsOnConic (frenetConicMatrix α β γ)
        (EuclideanGeometry.affineToProj (frenetConicArc α β γ w)) := by
  obtain ⟨δ, hδ, hpos, _, hinj⟩ := exists_Ioo_injOn_frenetConicArc α β γ
  exact ⟨Set.Ioo (-δ) δ, Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ, hinj,
    fun w hw ↦ isOnConic_frenetConicArc (hpos w hw).ne'⟩

end FrenetConic

/-! ### Section 2: Frenet Local Curve, $SE(2)$ Reconstruction, and Osculating Conic -/

section OsculatingConic

/-- Oriented angle from `(1, 0)` to `planarUnitTangent γ s₀`. -/
noncomputable def frenetFrameAngle (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) : ℝ :=
  (EuclideanGeometry.stdPlanarOrientation.oangle
    (WithLp.toLp 2 ![1, 0]) (EuclideanGeometry.planarUnitTangent γ s₀)).toReal
/-- Definitional unfolding of `frenetFrameAngle`. -/
theorem frenetFrameAngle_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) :
    frenetFrameAngle γ s₀ = (EuclideanGeometry.stdPlanarOrientation.oangle
      (WithLp.toLp 2 ![1, 0]) (EuclideanGeometry.planarUnitTangent γ s₀)).toReal := by rfl

/-- Local representation of a planar curve `γ` in the Frenet frame centered at `s₀`. -/
noncomputable def frenetLocalCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ σ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![⟪EuclideanGeometry.planarUnitTangent γ s₀, γ (s₀ + σ) - γ s₀⟫_ℝ,
    ⟪EuclideanGeometry.planarUnitNormal γ s₀, γ (s₀ + σ) - γ s₀⟫_ℝ]
/-- Definitional unfolding of `frenetLocalCurve`. -/
theorem frenetLocalCurve_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ σ : ℝ) :
    frenetLocalCurve γ s₀ σ = WithLp.toLp 2
      ![⟪EuclideanGeometry.planarUnitTangent γ s₀, γ (s₀ + σ) - γ s₀⟫_ℝ,
        ⟪EuclideanGeometry.planarUnitNormal γ s₀, γ (s₀ + σ) - γ s₀⟫_ℝ] := by rfl
/-- First coordinate of `frenetLocalCurve`. -/
@[simp] theorem frenetLocalCurve_apply_zero (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ σ : ℝ) :
    frenetLocalCurve γ s₀ σ 0 =
      ⟪EuclideanGeometry.planarUnitTangent γ s₀, γ (s₀ + σ) - γ s₀⟫_ℝ := by rfl
/-- Second coordinate of `frenetLocalCurve`. -/
@[simp] theorem frenetLocalCurve_apply_one (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ σ : ℝ) :
    frenetLocalCurve γ s₀ σ 1 =
      ⟪EuclideanGeometry.planarUnitNormal γ s₀, γ (s₀ + σ) - γ s₀⟫_ℝ := by rfl
/-- Evaluation of `frenetLocalCurve` at `0`. -/
@[simp] theorem frenetLocalCurve_zero (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) :
    frenetLocalCurve γ s₀ 0 = 0 := by ext i; fin_cases i <;> simp

/-- Rotating `(p 0, p 1)` by `frenetFrameAngle γ s₀` expands `p` in the Frenet basis
`(planarUnitTangent γ s₀, planarUnitNormal γ s₀)` whenever `deriv γ s₀ ≠ 0`. -/
theorem planarRot_frenetFrameAngle_apply {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ' : deriv γ s₀ ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarRot (frenetFrameAngle γ s₀) p =
      p 0 • EuclideanGeometry.planarUnitTangent γ s₀ +
        p 1 • EuclideanGeometry.planarUnitNormal γ s₀ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : EuclideanGeometry.planarRot (frenetFrameAngle γ s₀) e₀ =
      EuclideanGeometry.planarUnitTangent γ s₀ := by
    rw [EuclideanGeometry.planarRot_def, frenetFrameAngle_def, Real.Angle.coe_toReal]
    exact (EuclideanGeometry.stdPlanarOrientation.rotation_oangle_eq_iff_norm_eq e₀ _).mpr
      (norm_stdBasis_zero.trans (EuclideanGeometry.norm_planarUnitTangent hγ').symm)
  have he₁ : EuclideanGeometry.planarRot (frenetFrameAngle γ s₀) (EuclideanGeometry.rot90 e₀) =
      EuclideanGeometry.planarUnitNormal γ s₀ := by
    rw [EuclideanGeometry.planarRot_rot90, he₀, EuclideanGeometry.planarUnitNormal_def]
  conv_lhs => rw [show p = p 0 • e₀ + p 1 • EuclideanGeometry.rot90 e₀ by
    ext i; fin_cases i <;> simp [e₀]]
  rw [map_add, map_smul, map_smul, he₀, he₁]
/-- Rotating `(1, 0)` by `frenetFrameAngle γ s₀` gives `planarUnitTangent γ s₀`. -/
theorem planarRot_frenetFrameAngle_stdBasis_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ' : deriv γ s₀ ≠ 0) :
    EuclideanGeometry.planarRot (frenetFrameAngle γ s₀) (WithLp.toLp 2 ![1, 0]) =
      EuclideanGeometry.planarUnitTangent γ s₀ := by
  simpa using planarRot_frenetFrameAngle_apply hγ' (WithLp.toLp 2 ![1, 0])
/-- Rotating `(0, 1)` by `frenetFrameAngle γ s₀` gives `planarUnitNormal γ s₀`. -/
theorem planarRot_frenetFrameAngle_stdBasis_one {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ' : deriv γ s₀ ≠ 0) :
    EuclideanGeometry.planarRot (frenetFrameAngle γ s₀) (WithLp.toLp 2 ![0, 1]) =
      EuclideanGeometry.planarUnitNormal γ s₀ := by
  simpa using planarRot_frenetFrameAngle_apply hγ' (WithLp.toLp 2 ![0, 1])
/-- Inverse rotation formula expressing `frenetLocalCurve γ s₀ σ` via `planarRot`. -/
theorem frenetLocalCurve_eq_planarRot {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ' : deriv γ s₀ ≠ 0) (σ : ℝ) :
    frenetLocalCurve γ s₀ σ =
      EuclideanGeometry.planarRot (-frenetFrameAngle γ s₀) (γ (s₀ + σ) - γ s₀) := by
  apply (EuclideanGeometry.planarRot (frenetFrameAngle γ s₀)).injective
  rw [← EuclideanGeometry.planarRot_add, add_neg_cancel, EuclideanGeometry.planarRot_zero,
    LinearIsometryEquiv.coe_refl, id_eq, planarRot_frenetFrameAngle_apply hγ',
    frenetLocalCurve_apply_zero, frenetLocalCurve_apply_one,
    real_inner_comm (γ (s₀ + σ) - γ s₀) (EuclideanGeometry.planarUnitTangent γ s₀),
    real_inner_comm (γ (s₀ + σ) - γ s₀) (EuclideanGeometry.planarUnitNormal γ s₀)]
  simpa [EuclideanGeometry.planarUnitNormal_def] using
    (EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one
      (EuclideanGeometry.norm_planarUnitTangent hγ') (γ (s₀ + σ) - γ s₀)).symm
/-- Direct $SE(2)$ reconstruction of `γ (s₀ + σ)` from `frenetLocalCurve γ s₀ σ`. -/
theorem curve_eq_planarRot_frenetLocalCurve {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ' : deriv γ s₀ ≠ 0) (σ : ℝ) :
    γ (s₀ + σ) =
      EuclideanGeometry.planarRot (frenetFrameAngle γ s₀) (frenetLocalCurve γ s₀ σ) + γ s₀ := by
  rw [frenetLocalCurve_eq_planarRot hγ', ← EuclideanGeometry.planarRot_add, add_neg_cancel,
    EuclideanGeometry.planarRot_zero, LinearIsometryEquiv.coe_refl, id_eq, sub_add_cancel]
/-- Existential $SE(2)$ reconstruction of `γ (s₀ + σ)` from `frenetLocalCurve γ s₀ σ`. -/
theorem exists_planarRot_frenetLocalCurve {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ' : deriv γ s₀ ≠ 0) :
    ∃ θ : ℝ, ∀ σ : ℝ,
      γ (s₀ + σ) = EuclideanGeometry.planarRot θ (frenetLocalCurve γ s₀ σ) + γ s₀ :=
  ⟨frenetFrameAngle γ s₀, curve_eq_planarRot_frenetLocalCurve hγ'⟩
/-- Smoothness of `frenetLocalCurve γ s₀` at `σ` from smoothness of `γ` at `s₀ + σ`. -/
theorem contDiffAt_frenetLocalCurve {n : WithTop ℕ∞} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s₀ σ : ℝ} (hγ : ContDiffAt ℝ n γ (s₀ + σ)) : ContDiffAt ℝ n (frenetLocalCurve γ s₀) σ := by
  have hshift : ContDiffAt ℝ n (fun u ↦ γ (s₀ + u) - γ s₀) σ :=
    (hγ.comp σ (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const
  rw [show frenetLocalCurve γ s₀ = fun u ↦
      (frenetLocalCurve γ s₀ u 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (frenetLocalCurve γ s₀ u 1) • EuclideanSpace.basisFun (Fin 2) ℝ 1 by
    ext u i; fin_cases i <;> simp [frenetLocalCurve_def, EuclideanSpace.basisFun_apply]]
  exact (((innerSL ℝ (EuclideanGeometry.planarUnitTangent γ s₀)).contDiff.contDiffAt.comp σ
    hshift).smul contDiffAt_const).add (((innerSL ℝ
      (EuclideanGeometry.planarUnitNormal γ s₀)).contDiff.contDiffAt.comp σ hshift).smul
    contDiffAt_const)
/-- Smoothness of `frenetLocalCurve γ s₀` at `0` from smoothness of `γ` at `s₀`. -/
theorem contDiffAt_frenetLocalCurve_zero {n : WithTop ℕ∞} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s₀ : ℝ} (hγ : ContDiffAt ℝ n γ s₀) : ContDiffAt ℝ n (frenetLocalCurve γ s₀) 0 := by
  simpa using contDiffAt_frenetLocalCurve (σ := 0) (by simpa using hγ)

private lemma frenetLocalCurve_eq_const_add_planarRot {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ' : deriv γ s₀ ≠ 0) :
    frenetLocalCurve γ s₀ = fun u ↦ -EuclideanGeometry.planarRot (-frenetFrameAngle γ s₀) (γ s₀) +
      EuclideanGeometry.planarRot (-frenetFrameAngle γ s₀) (γ (s₀ + u)) := by
  ext u; rw [frenetLocalCurve_eq_planarRot hγ', map_sub, sub_eq_add_neg, add_comm]
/-- Derivative of `frenetLocalCurve γ s₀` at `σ` equals the rotated derivative of `γ` at `s₀ + σ`.
-/
theorem deriv_frenetLocalCurve {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ' : deriv γ s₀ ≠ 0) (σ : ℝ) :
    deriv (frenetLocalCurve γ s₀) σ =
      EuclideanGeometry.planarRot (-frenetFrameAngle γ s₀) (deriv γ (s₀ + σ)) := by
  rw [frenetLocalCurve_eq_const_add_planarRot hγ', EuclideanGeometry.deriv_const_add_planarRot,
    deriv_comp_const_add]
/-- Reconstructing `deriv γ (s₀ + σ)` from `deriv (frenetLocalCurve γ s₀) σ`. -/
theorem deriv_eq_planarRot_deriv_frenetLocalCurve {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ' : deriv γ s₀ ≠ 0) (σ : ℝ) :
    deriv γ (s₀ + σ) =
      EuclideanGeometry.planarRot (frenetFrameAngle γ s₀) (deriv (frenetLocalCurve γ s₀) σ) := by
  rw [deriv_frenetLocalCurve hγ', ← EuclideanGeometry.planarRot_add, add_neg_cancel,
    EuclideanGeometry.planarRot_zero, LinearIsometryEquiv.coe_refl, id_eq]
/-- At `σ = 0`, `deriv (frenetLocalCurve γ s₀) 0` equals `(‖deriv γ s₀‖, 0)`. -/
theorem deriv_frenetLocalCurve_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ' : deriv γ s₀ ≠ 0) :
    deriv (frenetLocalCurve γ s₀) 0 = WithLp.toLp 2 ![‖deriv γ s₀‖, 0] := by
  apply (EuclideanGeometry.planarRot (frenetFrameAngle γ s₀)).injective
  rw [← deriv_eq_planarRot_deriv_frenetLocalCurve hγ' 0, add_zero,
    planarRot_frenetFrameAngle_apply hγ']
  simpa using EuclideanGeometry.deriv_eq_norm_smul_planarUnitTangent hγ'
/-- Signed curvature preservation along `frenetLocalCurve γ s₀`. -/
theorem planarSignedCurvature_frenetLocalCurve {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ' : deriv γ s₀ ≠ 0) (σ : ℝ) :
    EuclideanGeometry.planarSignedCurvature (frenetLocalCurve γ s₀) σ =
      EuclideanGeometry.planarSignedCurvature γ (s₀ + σ) := by
  have hd2 : deriv (deriv (fun u ↦ γ (s₀ + u))) σ = deriv (deriv γ) (s₀ + σ) := by
    rw [show deriv (fun u ↦ γ (s₀ + u)) = fun u ↦ deriv γ (s₀ + u) from
      funext fun u ↦ deriv_comp_const_add γ s₀ u, deriv_comp_const_add]
  rw [frenetLocalCurve_eq_const_add_planarRot hγ',
    EuclideanGeometry.planarSignedCurvature_const_add_planarRot,
    EuclideanGeometry.planarSignedCurvature_def, EuclideanGeometry.planarSignedCurvature_def,
    deriv_comp_const_add, hd2]
/-- At `σ = 0`, `frenetLocalCurve γ s₀` has the same signed curvature as `γ` at `s₀`. -/
@[simp] theorem planarSignedCurvature_frenetLocalCurve_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s₀ : ℝ} (hγ' : deriv γ s₀ ≠ 0) :
    EuclideanGeometry.planarSignedCurvature (frenetLocalCurve γ s₀) 0 =
      EuclideanGeometry.planarSignedCurvature γ s₀ := by
  simpa using planarSignedCurvature_frenetLocalCurve hγ' 0


private noncomputable def oscJetX (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) (k : ℕ) : ℝ :=
  iteratedDeriv k (fun σ ↦ frenetLocalCurve γ s₀ σ 0) 0 / (Nat.factorial k : ℝ)
private noncomputable def oscJetY (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) (k : ℕ) : ℝ :=
  iteratedDeriv k (fun σ ↦ frenetLocalCurve γ s₀ σ 1) 0 / (Nat.factorial k : ℝ)
private noncomputable def oscBeta (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) : ℝ :=
  (oscJetY γ s₀ 3 - EuclideanGeometry.planarSignedCurvature γ s₀ * oscJetX γ s₀ 1 *
    oscJetX γ s₀ 2) / (oscJetX γ s₀ 1 * oscJetY γ s₀ 2)
private noncomputable def oscGamma (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) : ℝ :=
  let x₁ := oscJetX γ s₀ 1; let x₂ := oscJetX γ s₀ 2; let x₃ := oscJetX γ s₀ 3
  let y₂ := oscJetY γ s₀ 2; let y₃ := oscJetY γ s₀ 3; let y₄ := oscJetY γ s₀ 4
  2 * (y₄ - EuclideanGeometry.planarSignedCurvature γ s₀ / 2 * (x₂ ^ 2 + 2 * x₁ * x₃) -
    oscBeta γ s₀ * (x₁ * y₃ + x₂ * y₂)) / y₂ ^ 2
private noncomputable def oscWPoly (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ σ : ℝ) : ℝ :=
  let c := EuclideanGeometry.planarSignedCurvature γ s₀ * oscGamma γ s₀ / 4; let β := oscBeta γ s₀
  let x₁ := oscJetX γ s₀ 1; let x₂ := oscJetX γ s₀ 2; let x₃ := oscJetX γ s₀ 3
  let x₄ := oscJetX γ s₀ 4; let x₅ := oscJetX γ s₀ 5
  let w₁ := x₁; let w₂ := x₂ + β * (x₁ * w₁)
  let w₃ := x₃ + β * (x₁ * w₂ + x₂ * w₁) + c * (x₁ * w₁ ^ 2)
  let w₄ := x₄ + β * (x₁ * w₃ + x₂ * w₂ + x₃ * w₁) + c * (2 * x₁ * w₁ * w₂ + x₂ * w₁ ^ 2)
  let w₅ := x₅ + β * (x₁ * w₄ + x₂ * w₃ + x₃ * w₂ + x₄ * w₁) +
    c * (x₁ * (2 * w₁ * w₃ + w₂ ^ 2) + 2 * x₂ * w₁ * w₂ + x₃ * w₁ ^ 2)
  w₁ * σ + w₂ * σ ^ 2 + w₃ * σ ^ 3 + w₄ * σ ^ 4 + w₅ * σ ^ 5

/-- Symmetric $3 \times 3$ matrix of the fourth-order osculating conic of `γ` at `s₀`. -/
noncomputable def frenetOsculatingMatrix (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  frenetConicMatrix (EuclideanGeometry.planarSignedCurvature γ s₀) (oscBeta γ s₀) (oscGamma γ s₀)
/-- The osculating conic matrix `frenetOsculatingMatrix γ s₀` is symmetric. -/
theorem frenetOsculatingMatrix_isSymm (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) :
    (frenetOsculatingMatrix γ s₀).IsSymm := frenetConicMatrix_isSymm _ _ _
/-- The determinant of `frenetOsculatingMatrix γ s₀` equals `planarSignedCurvature γ s₀`. -/
@[simp] theorem frenetOsculatingMatrix_det (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) :
    (frenetOsculatingMatrix γ s₀).det = EuclideanGeometry.planarSignedCurvature γ s₀ :=
  frenetConicMatrix_det _ _ _
/-- When `planarSignedCurvature γ s₀ ≠ 0`, `frenetOsculatingMatrix γ s₀` is nonsingular. -/
theorem frenetOsculatingMatrix_det_ne_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hκ : EuclideanGeometry.planarSignedCurvature γ s₀ ≠ 0) :
    (frenetOsculatingMatrix γ s₀).det ≠ 0 := by rwa [frenetOsculatingMatrix_det]
/-- Tangent covector of `frenetOsculatingMatrix γ s₀` at the origin `(0, 0)`. -/
@[simp] theorem frenetOsculatingMatrix_mulVec_zero (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) :
    (frenetOsculatingMatrix γ s₀).mulVec (EuclideanGeometry.affineToProj 0) = ![0, 1, 0] :=
  frenetConicMatrix_mulVec_zero _ _ _

/-- Parametrized fourth-order osculating conic curve of `γ` at `s₀` in Frenet coordinates. -/
noncomputable def frenetOsculatingCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ σ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  frenetConicArc (EuclideanGeometry.planarSignedCurvature γ s₀) (oscBeta γ s₀) (oscGamma γ s₀)
    (oscWPoly γ s₀ σ)
/-- Evaluation of `frenetOsculatingCurve` at `0`. -/
@[simp] theorem frenetOsculatingCurve_zero (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) :
    frenetOsculatingCurve γ s₀ 0 = 0 := by simp [frenetOsculatingCurve, oscWPoly]

private lemma contDiff_oscWPoly {n : WithTop ℕ∞} (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) :
    ContDiff ℝ n (oscWPoly γ s₀) := by
  change ContDiff ℝ n fun σ ↦ _ * σ + _ * σ ^ 2 + _ * σ ^ 3 + _ * σ ^ 4 + _ * σ ^ 5; fun_prop

private lemma hasDerivAt_oscWPoly_zero (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) :
    HasDerivAt (oscWPoly γ s₀) (oscJetX γ s₀ 1) 0 := by
  have h1 : HasDerivAt (fun σ : ℝ ↦ oscJetX γ s₀ 1 * σ) (oscJetX γ s₀ 1) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (oscJetX γ s₀ 1)
  have hp : ∀ (c : ℝ) (k : ℕ), 2 ≤ k → HasDerivAt (fun σ : ℝ ↦ c * σ ^ k) 0 0 := fun c k hk ↦ by
    simpa [zero_pow (by omega : k - 1 ≠ 0)] using ((hasDerivAt_id' (0 : ℝ)).fun_pow k).const_mul c
  change HasDerivAt (fun σ ↦ oscJetX γ s₀ 1 * σ + _ * σ ^ 2 + _ * σ ^ 3 + _ * σ ^ 4 + _ * σ ^ 5)
    (oscJetX γ s₀ 1) 0
  simpa using (((h1.fun_add (hp _ 2 (by norm_num))).fun_add (hp _ 3 (by norm_num))).fun_add
    (hp _ 4 (by norm_num))).fun_add (hp _ 5 (by norm_num))

private lemma oscJetX_zero (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) : oscJetX γ s₀ 0 = 0 := by
  simp [oscJetX]
private lemma oscJetY_zero (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) : oscJetY γ s₀ 0 = 0 := by
  simp [oscJetY]

private lemma deriv_frenetLocalCurve_coord_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ' : deriv γ s₀ ≠ 0) (j : Fin 2) :
    deriv (fun σ ↦ frenetLocalCurve γ s₀ σ j) 0 =
      (WithLp.toLp 2 ![‖deriv γ s₀‖, 0] : EuclideanSpace ℝ (Fin 2)) j := by
  have hdiff : DifferentiableAt ℝ (frenetLocalCurve γ s₀) 0 := by
    by_contra hnd; have h0 := deriv_zero_of_not_differentiableAt hnd
    rw [deriv_frenetLocalCurve_zero hγ'] at h0
    exact norm_ne_zero_iff.mpr hγ'
      (by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0)
  have hd := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt 0 hdiff.hasDerivAt).deriv
  change deriv (EuclideanSpace.proj (𝕜 := ℝ) j ∘ frenetLocalCurve γ s₀) 0 = _
  rw [hd, deriv_frenetLocalCurve_zero hγ']; rfl

private lemma oscJetX_one_eq_norm {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ' : deriv γ s₀ ≠ 0) : oscJetX γ s₀ 1 = ‖deriv γ s₀‖ := by
  rw [oscJetX, iteratedDeriv_one, deriv_frenetLocalCurve_coord_zero hγ' 0]; simp
private lemma oscJetY_one_eq_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ' : deriv γ s₀ ≠ 0) : oscJetY γ s₀ 1 = 0 := by
  rw [oscJetY, iteratedDeriv_one, deriv_frenetLocalCurve_coord_zero hγ' 1]; simp

private lemma oscJetY_two_eq {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ s₀) (hγ' : deriv γ s₀ ≠ 0) :
    oscJetY γ s₀ 2 = EuclideanGeometry.planarSignedCurvature γ s₀ / 2 * oscJetX γ s₀ 1 ^ 2 := by
  let pr1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hloc := contDiffAt_frenetLocalCurve_zero hγ
  have hev : deriv (fun σ ↦ frenetLocalCurve γ s₀ σ 1) =ᶠ[𝓝 0]
      fun σ ↦ deriv (frenetLocalCurve γ s₀) σ 1 :=
    (hloc.eventually (by norm_num)).mono fun σ hσ ↦
      (pr1.hasFDerivAt.comp_hasDerivAt σ (hσ.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hd2 : deriv (deriv (fun σ ↦ frenetLocalCurve γ s₀ σ 1)) 0 =
      deriv (deriv (frenetLocalCurve γ s₀)) 0 1 := by
    have hd1 := ((hloc.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    exact ((pr1.hasFDerivAt.comp_hasDerivAt 0 hd1).congr_of_eventuallyEq hev).deriv
  have hκ := planarSignedCurvature_frenetLocalCurve_zero hγ'
  rw [EuclideanGeometry.planarSignedCurvature_def, deriv_frenetLocalCurve_zero hγ',
    EuclideanGeometry.planarCross_def] at hκ
  have hnorm : ‖(WithLp.toLp 2 ![‖deriv γ s₀‖, 0] : EuclideanSpace ℝ (Fin 2))‖ = ‖deriv γ s₀‖ := by
    rw [← deriv_frenetLocalCurve_zero hγ', deriv_frenetLocalCurve hγ', add_zero,
      LinearIsometryEquiv.norm_map]
  rw [hnorm] at hκ; have hnorm_ne : ‖deriv γ s₀‖ ≠ 0 := norm_ne_zero_iff.mpr hγ'
  rw [oscJetY, iteratedDeriv_succ, iteratedDeriv_one, hd2, oscJetX_one_eq_norm hγ', ← hκ,
    Nat.factorial_two, Nat.cast_ofNat]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, sub_zero]; field_simp [hnorm_ne]

/-- Smoothness (`ContDiffAt ℝ n`) of `frenetOsculatingCurve γ s₀` at `σ = 0`. -/
theorem contDiffAt_frenetOsculatingCurve (n : ℕ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) :
    ContDiffAt ℝ n (frenetOsculatingCurve γ s₀) 0 := by
  have hw0 : oscWPoly γ s₀ 0 = 0 := by simp [oscWPoly]
  change ContDiffAt ℝ n (frenetConicArc _ _ _ ∘ oscWPoly γ s₀) 0
  exact (hw0 ▸ contDiffAt_frenetConicArc n _ _ _).comp 0 (contDiff_oscWPoly γ s₀).contDiffAt

/-- Near `σ = 0`, `frenetOsculatingCurve γ s₀ σ` lies on `frenetOsculatingMatrix γ s₀`. -/
theorem eventually_isOnConic_frenetOsculatingCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) :
    ∀ᶠ σ in 𝓝 0, EuclideanGeometry.IsOnConic (frenetOsculatingMatrix γ s₀)
      (EuclideanGeometry.affineToProj (frenetOsculatingCurve γ s₀ σ)) := by
  have hw0 : oscWPoly γ s₀ 0 = 0 := by simp [oscWPoly]
  exact (contDiff_oscWPoly (n := 0) γ s₀).continuous.continuousAt.eventually
    (hw0 ▸ eventually_isOnConic_frenetConicArc _ _ _)

/-- First derivative of `frenetOsculatingCurve γ s₀` at `σ = 0`. -/
theorem deriv_frenetOsculatingCurve_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ' : deriv γ s₀ ≠ 0) :
    deriv (frenetOsculatingCurve γ s₀) 0 = WithLp.toLp 2 ![‖deriv γ s₀‖, 0] := by
  have hw0 : oscWPoly γ s₀ 0 = 0 := by simp [oscWPoly]
  have harc : HasDerivAt (frenetConicArc (EuclideanGeometry.planarSignedCurvature γ s₀)
      (oscBeta γ s₀) (oscGamma γ s₀)) (WithLp.toLp 2 ![1, 0]) (oscWPoly γ s₀ 0) := by
    rw [hw0, ← deriv_frenetConicArc_zero (EuclideanGeometry.planarSignedCurvature γ s₀)
      (oscBeta γ s₀) (oscGamma γ s₀)]
    exact ((contDiffAt_frenetConicArc 1 _ _ _).differentiableAt one_ne_zero).hasDerivAt
  change deriv (frenetConicArc _ _ _ ∘ oscWPoly γ s₀) 0 = _
  rw [(harc.scomp (0 : ℝ) (hasDerivAt_oscWPoly_zero γ s₀)).deriv, oscJetX_one_eq_norm hγ']
  ext i; fin_cases i <;> simp

/-- Nonvanishing velocity of `frenetOsculatingCurve γ s₀` at `σ = 0` when `deriv γ s₀ ≠ 0`. -/
theorem deriv_frenetOsculatingCurve_zero_ne_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ' : deriv γ s₀ ≠ 0) : deriv (frenetOsculatingCurve γ s₀) 0 ≠ 0 := by
  rw [deriv_frenetOsculatingCurve_zero hγ']; intro h0
  exact norm_ne_zero_iff.mpr hγ'
    (by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0)

/-- At `σ = 0`, `frenetOsculatingCurve γ s₀` reproduces `planarSignedCurvature γ s₀` exactly. -/
theorem planarSignedCurvature_frenetOsculatingCurve_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s₀ : ℝ} (hγ' : deriv γ s₀ ≠ 0) :
    EuclideanGeometry.planarSignedCurvature (frenetOsculatingCurve γ s₀) 0 =
      EuclideanGeometry.planarSignedCurvature γ s₀ := by
  have hw0 : oscWPoly γ s₀ 0 = 0 := by simp [oscWPoly]
  have hw' : HasDerivAt (oscWPoly γ s₀) ‖deriv γ s₀‖ 0 := by
    rw [← oscJetX_one_eq_norm hγ']; exact hasDerivAt_oscWPoly_zero γ s₀
  have harc2 : ContDiffAt ℝ 2 (frenetConicArc (EuclideanGeometry.planarSignedCurvature γ s₀)
      (oscBeta γ s₀) (oscGamma γ s₀)) (oscWPoly γ s₀ 0) := by
    rw [hw0]; exact contDiffAt_frenetConicArc 2 _ _ _
  change EuclideanGeometry.planarSignedCurvature (frenetConicArc _ _ _ ∘ oscWPoly γ s₀) 0 = _
  rw [EuclideanGeometry.planarSignedCurvature_comp_of_pos hw' (norm_pos_iff.mpr hγ')
    (contDiff_oscWPoly γ s₀).contDiffAt harc2, hw0, planarSignedCurvature_frenetConicArc_zero]

/-- Local strict monotonicity of coordinate `0`, injectivity, and conic incidence of
`frenetOsculatingCurve γ s₀` on `(-δ, δ)` when `deriv γ s₀ ≠ 0`. -/
theorem exists_Ioo_injOn_frenetOsculatingCurve {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ' : deriv γ s₀ ≠ 0) :
    ∃ δ > 0, StrictMonoOn (fun σ ↦ frenetOsculatingCurve γ s₀ σ 0) (Set.Ioo (-δ) δ) ∧
      Set.InjOn (frenetOsculatingCurve γ s₀) (Set.Ioo (-δ) δ) ∧
      ∀ σ ∈ Set.Ioo (-δ) δ, EuclideanGeometry.IsOnConic (frenetOsculatingMatrix γ s₀)
        (EuclideanGeometry.affineToProj (frenetOsculatingCurve γ s₀ σ)) := by
  obtain ⟨δ, hδ, hOn, hmono, hinj⟩ := exists_Ioo_injOn_of_deriv_coord0_pos
    (contDiffAt_frenetOsculatingCurve 1 γ s₀)
    (by simp [deriv_frenetOsculatingCurve_zero hγ', norm_pos_iff.mpr hγ'])
    (eventually_isOnConic_frenetOsculatingCurve γ s₀)
  exact ⟨δ, hδ, hmono, hinj, hOn⟩

/-! #### Taylor Remainders and Fourth- and Fifth-Order Osculating Conic Contact -/

private lemma isBigO_pow_of_le {m k : ℕ} (hmk : m ≤ k) :
    (fun σ : ℝ ↦ σ ^ k) =O[𝓝 0] fun σ : ℝ ↦ σ ^ m := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with σ hσ
  have habs : |σ| ≤ 1 := (by simpa [Metric.mem_ball, Real.dist_eq] using hσ : |σ| < 1).le
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [pow_add, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, one_mul]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) m) (pow_le_one₀ (abs_nonneg _) habs)

private lemma isBigO_pow_of_eq_pow_mul {n : ℕ} {f q : ℝ → ℝ} (hq : ContinuousAt q 0)
    (hf : ∀ᶠ σ in 𝓝 (0 : ℝ), f σ = σ ^ n * q σ) : f =O[𝓝 0] fun σ ↦ σ ^ n := by
  refine (IsBigO.of_bound (‖q 0‖ + 1) ?_).congr' (hf.mono fun _ h ↦ h.symm) EventuallyEq.rfl
  filter_upwards [hq.preimage_mem_nhds (Metric.ball_mem_nhds (q 0) one_pos)] with σ hσ
  have hd : ‖q σ - q 0‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hσ
  have hqσ : ‖q σ‖ ≤ ‖q 0‖ + 1 := by linarith [norm_sub_norm_le (q σ) (q 0)]
  rw [norm_mul, mul_comm (‖q 0‖ + 1)]; exact mul_le_mul_of_nonneg_left hqσ (norm_nonneg _)

private lemma isBigO_div_of_tendsto_ne_zero {n : ℕ} {f g : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hf : f =O[𝓝 0] fun σ ↦ σ ^ n) (hg : Tendsto g (𝓝 0) (𝓝 c)) :
    (fun σ ↦ f σ / g σ) =O[𝓝 0] fun σ ↦ σ ^ n := by
  simpa only [div_eq_mul_inv, mul_one] using
    hf.mul ((hg.inv₀ hc).norm.isBoundedUnder_le.isBigO_one ℝ)

private lemma isBigO_smul_const_vec {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    (h : f =O[l] g) (v : EuclideanSpace ℝ (Fin 2)) : (fun i ↦ f i • v) =O[l] g := by
  obtain ⟨C, hC⟩ := h.bound
  refine IsBigO.of_bound (|C| * ‖v‖) (hC.mono fun i hi ↦ ?_)
  rw [norm_smul, mul_assoc]
  have h1 := mul_le_mul_of_nonneg_right hi (norm_nonneg v)
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg (g i))) (norm_nonneg v)
  linarith

private lemma contDiffAt_taylor_isLittleO_zero {f : ℝ → ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f 0) :
    (fun σ ↦ f σ - ∑ k ∈ Finset.range (n + 1),
      (iteratedDeriv k f 0 / (Nat.factorial k : ℝ)) * σ ^ k) =o[𝓝 0] fun σ ↦ σ ^ n := by
  obtain ⟨u, huo, h0u, hfu⟩ := hf.contDiffOn' le_rfl (by simp)
  simp only [Set.mem_univ, Set.insert_eq_of_mem, Set.univ_inter] at hfu
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp huo 0 h0u
  have hlo := taylor_isLittleO (convex_ball (0 : ℝ) δ) (Metric.mem_ball_self hδ) (hfu.mono hball)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds (0 : ℝ) hδ)] at hlo
  have hpoly : ∀ σ : ℝ, taylorWithinEval f n (Metric.ball 0 δ) 0 σ =
      ∑ k ∈ Finset.range (n + 1), (iteratedDeriv k f 0 / (Nat.factorial k : ℝ)) * σ ^ k :=
    fun σ ↦ by
      rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
        (hf.of_le (mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
        (Metric.mem_ball_self hδ), sub_zero, smul_eq_mul, div_eq_mul_inv]; ring
  simpa only [hpoly, sub_zero] using hlo

private lemma contDiffAt_taylor_prev_isBigO_zero {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1) f 0) :
    (fun σ ↦ f σ - ∑ k ∈ Finset.range (n + 1),
      (iteratedDeriv k f 0 / (Nat.factorial k : ℝ)) * σ ^ k) =O[𝓝 0] fun σ ↦ σ ^ (n + 1) := by
  have hlo := (contDiffAt_taylor_isLittleO_zero (n := n + 1) (by simpa using hf)).isBigO
  refine (hlo.add ((isBigO_refl (fun σ : ℝ ↦ σ ^ (n + 1)) (𝓝 0)).const_mul_left
    (iteratedDeriv (n + 1) f 0 / (Nat.factorial (n + 1) : ℝ)))).congr'
    (Eventually.of_forall fun σ ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [Finset.sum_range_succ]; ring

private lemma isBigO_poly5_mul_poly5 (a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : ℝ) :
    (fun σ : ℝ ↦ (a₁ * σ + a₂ * σ ^ 2 + a₃ * σ ^ 3 + a₄ * σ ^ 4 + a₅ * σ ^ 5) *
        (b₁ * σ + b₂ * σ ^ 2 + b₃ * σ ^ 3 + b₄ * σ ^ 4 + b₅ * σ ^ 5) -
      ((a₁ * b₁) * σ ^ 2 + (a₁ * b₂ + a₂ * b₁) * σ ^ 3 +
        (a₁ * b₃ + a₂ * b₂ + a₃ * b₁) * σ ^ 4 +
        (a₁ * b₄ + a₂ * b₃ + a₃ * b₂ + a₄ * b₁) * σ ^ 5)) =O[𝓝 0] fun σ ↦ σ ^ 6 :=
  isBigO_pow_of_eq_pow_mul
    (q := fun σ ↦ (a₁ * b₅ + a₂ * b₄ + a₃ * b₃ + a₄ * b₂ + a₅ * b₁) +
      (a₂ * b₅ + a₃ * b₄ + a₄ * b₃ + a₅ * b₂) * σ + (a₃ * b₅ + a₄ * b₄ + a₅ * b₃) * σ ^ 2 +
      (a₄ * b₅ + a₅ * b₄) * σ ^ 3 + (a₅ * b₅) * σ ^ 4)
    (by fun_prop) (Eventually.of_forall fun σ ↦ by ring)

private lemma poly_x_sub_osc_isBigO_pow_six (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) :
    (fun σ ↦ (oscJetX γ s₀ 1 * σ + oscJetX γ s₀ 2 * σ ^ 2 + oscJetX γ s₀ 3 * σ ^ 3 +
      oscJetX γ s₀ 4 * σ ^ 4 + oscJetX γ s₀ 5 * σ ^ 5) - frenetOsculatingCurve γ s₀ σ 0)
      =O[𝓝 0] fun σ ↦ σ ^ 6 := by
  set α := EuclideanGeometry.planarSignedCurvature γ s₀
  set β := oscBeta γ s₀; set γc := oscGamma γ s₀; set c := α * γc / 4
  set x₁ := oscJetX γ s₀ 1; set x₂ := oscJetX γ s₀ 2; set x₃ := oscJetX γ s₀ 3
  set x₄ := oscJetX γ s₀ 4; set x₅ := oscJetX γ s₀ 5
  set w₁ := x₁; set w₂ := x₂ + β * (x₁ * w₁)
  set w₃ := x₃ + β * (x₁ * w₂ + x₂ * w₁) + c * (x₁ * w₁ ^ 2)
  set w₄ := x₄ + β * (x₁ * w₃ + x₂ * w₂ + x₃ * w₁) + c * (2 * x₁ * w₁ * w₂ + x₂ * w₁ ^ 2)
  set w₅ := x₅ + β * (x₁ * w₄ + x₂ * w₃ + x₃ * w₂ + x₄ * w₁) +
    c * (x₁ * (2 * w₁ * w₃ + w₂ ^ 2) + 2 * x₂ * w₁ * w₂ + x₃ * w₁ ^ 2)
  let Px : ℝ → ℝ := fun σ ↦ x₁ * σ + x₂ * σ ^ 2 + x₃ * σ ^ 3 + x₄ * σ ^ 4 + x₅ * σ ^ 5
  let W : ℝ → ℝ := oscWPoly γ s₀
  have hW_eq : ∀ σ, W σ = w₁ * σ + w₂ * σ ^ 2 + w₃ * σ ^ 3 + w₄ * σ ^ 4 + w₅ * σ ^ 5 := fun _ ↦ rfl
  have hPW2 : (fun σ ↦ Px σ * W σ ^ 2 - ((x₁ * w₁ ^ 2) * σ ^ 3 +
      (2 * x₁ * w₁ * w₂ + x₂ * w₁ ^ 2) * σ ^ 4 +
      (x₁ * (2 * w₁ * w₃ + w₂ ^ 2) + 2 * x₂ * w₁ * w₂ + x₃ * w₁ ^ 2) * σ ^ 5))
      =O[𝓝 0] fun σ ↦ σ ^ 6 := by
    let W2 : ℝ → ℝ := fun σ ↦
      w₁ ^ 2 * σ ^ 2 + (2 * w₁ * w₂) * σ ^ 3 + (2 * w₁ * w₃ + w₂ ^ 2) * σ ^ 4
    let Px₃ : ℝ → ℝ := fun σ ↦ x₁ * σ + x₂ * σ ^ 2 + x₃ * σ ^ 3
    have ha := isBigO_pow_of_eq_pow_mul (n := 1) (f := Px)
      (q := fun σ ↦ x₁ + x₂ * σ + x₃ * σ ^ 2 + x₄ * σ ^ 3 + x₅ * σ ^ 4) (by fun_prop)
      (Eventually.of_forall fun σ ↦ by dsimp only [Px]; ring)
    have hb : (fun σ ↦ W σ ^ 2 - W2 σ) =O[𝓝 0] fun σ ↦ σ ^ 5 :=
      (((isBigO_poly5_mul_poly5 w₁ w₂ w₃ w₄ w₅ w₁ w₂ w₃ w₄ w₅).trans
        (isBigO_pow_of_le (m := 5) (k := 6) (by norm_num))).add
        ((isBigO_refl (fun σ : ℝ ↦ σ ^ 5) (𝓝 0)).const_mul_left
          (2 * w₁ * w₄ + 2 * w₂ * w₃))).congr'
        (Eventually.of_forall fun σ ↦ by dsimp only [W2]; rw [hW_eq]; ring) EventuallyEq.rfl
    have h1 : (fun σ ↦ Px σ * (W σ ^ 2 - W2 σ)) =O[𝓝 0] fun σ ↦ σ ^ 6 :=
      (ha.mul hb).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring)
    have h2 : (fun σ ↦ (Px σ - Px₃ σ) * W2 σ) =O[𝓝 0] fun σ ↦ σ ^ 6 :=
      ((isBigO_pow_of_eq_pow_mul (n := 4) (q := fun σ ↦ x₄ + x₅ * σ) (by fun_prop)
        (Eventually.of_forall fun σ ↦ by dsimp only [Px, Px₃]; ring)).mul
        (isBigO_pow_of_eq_pow_mul (n := 2) (f := W2)
          (q := fun σ ↦ w₁ ^ 2 + (2 * w₁ * w₂) * σ + (2 * w₁ * w₃ + w₂ ^ 2) * σ ^ 2) (by fun_prop)
          (Eventually.of_forall fun σ ↦ by dsimp only [W2]; ring))).congr'
        EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring)
    have h3 := isBigO_pow_of_eq_pow_mul (n := 6)
      (f := fun σ ↦ Px₃ σ * W2 σ - ((x₁ * w₁ ^ 2) * σ ^ 3 + (2 * x₁ * w₁ * w₂ + x₂ * w₁ ^ 2) *
        σ ^ 4 + (x₁ * (2 * w₁ * w₃ + w₂ ^ 2) + 2 * x₂ * w₁ * w₂ + x₃ * w₁ ^ 2) * σ ^ 5))
      (q := fun σ ↦ (x₂ * (2 * w₁ * w₃ + w₂ ^ 2) + x₃ * (2 * w₁ * w₂)) +
        x₃ * (2 * w₁ * w₃ + w₂ ^ 2) * σ)
      (by fun_prop) (Eventually.of_forall fun σ ↦ by dsimp only [Px₃, W2]; ring)
    exact ((h1.add h2).add h3).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have hnum : (fun σ ↦ Px σ * frenetConicDenom α β γc (W σ) - W σ) =O[𝓝 0] fun σ ↦ σ ^ 6 := by
    have hw1 : w₁ = x₁ := rfl; have hw2 : w₂ = x₂ + β * (x₁ * w₁) := rfl
    have hw3 : w₃ = x₃ + β * (x₁ * w₂ + x₂ * w₁) + c * (x₁ * w₁ ^ 2) := rfl
    have hw4 : w₄ = x₄ + β * (x₁ * w₃ + x₂ * w₂ + x₃ * w₁) +
        c * (2 * x₁ * w₁ * w₂ + x₂ * w₁ ^ 2) := rfl
    have hw5 : w₅ = x₅ + β * (x₁ * w₄ + x₂ * w₃ + x₃ * w₂ + x₄ * w₁) +
        c * (x₁ * (2 * w₁ * w₃ + w₂ ^ 2) + 2 * x₂ * w₁ * w₂ + x₃ * w₁ ^ 2) := rfl
    refine (((isBigO_poly5_mul_poly5 x₁ x₂ x₃ x₄ x₅ w₁ w₂ w₃ w₄ w₅).const_mul_left β).add
      (hPW2.const_mul_left c)).congr' (Eventually.of_forall fun σ ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [frenetConicDenom_def, hW_eq]; dsimp only [Px]
    linear_combination -σ * hw1 - σ ^ 2 * hw2 - σ ^ 3 * hw3 - σ ^ 4 * hw4 - σ ^ 5 * hw5
  have hD_tend : Tendsto (fun σ ↦ frenetConicDenom α β γc (W σ)) (𝓝 0) (𝓝 1) := by
    have hc : ContinuousAt (fun σ ↦ frenetConicDenom α β γc (W σ)) 0 :=
      (contDiff_frenetConicDenom (n := 0) α β γc).continuous.continuousAt.comp
        ((contDiff_oscWPoly (n := 0) γ s₀).continuous.continuousAt (x := 0))
    exact (by simp [W, oscWPoly] : frenetConicDenom α β γc (W 0) = 1) ▸ hc
  refine (isBigO_div_of_tendsto_ne_zero one_ne_zero hnum hD_tend).congr' ?_ EventuallyEq.rfl
  filter_upwards [hD_tend.eventually (Ioi_mem_nhds zero_lt_one)] with σ hDpos
  change (Px σ * frenetConicDenom α β γc (W σ) - W σ) / frenetConicDenom α β γc (W σ) =
    Px σ - W σ / frenetConicDenom α β γc (W σ); field_simp [hDpos.ne']

private noncomputable def oscMu5 (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) : ℝ :=
  oscJetY γ s₀ 5 - EuclideanGeometry.planarSignedCurvature γ s₀ *
      (oscJetX γ s₀ 1 * oscJetX γ s₀ 4 + oscJetX γ s₀ 2 * oscJetX γ s₀ 3) -
    oscBeta γ s₀ * (oscJetX γ s₀ 1 * oscJetY γ s₀ 4 + oscJetX γ s₀ 2 * oscJetY γ s₀ 3 +
      oscJetX γ s₀ 3 * oscJetY γ s₀ 2) - oscGamma γ s₀ * oscJetY γ s₀ 2 * oscJetY γ s₀ 3

private lemma poly_y_sub_osc_isBigO_pow_six {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hκ : EuclideanGeometry.planarSignedCurvature γ s₀ ≠ 0) :
    (fun σ ↦ (oscJetY γ s₀ 2 * σ ^ 2 + oscJetY γ s₀ 3 * σ ^ 3 + oscJetY γ s₀ 4 * σ ^ 4 +
      oscJetY γ s₀ 5 * σ ^ 5) - frenetOsculatingCurve γ s₀ σ 1 - oscMu5 γ s₀ * σ ^ 5)
      =O[𝓝 0] fun σ ↦ σ ^ 6 := by
  set α := EuclideanGeometry.planarSignedCurvature γ s₀
  set β := oscBeta γ s₀; set γc := oscGamma γ s₀; set μ₅ := oscMu5 γ s₀
  set x₁ := oscJetX γ s₀ 1; set x₂ := oscJetX γ s₀ 2; set x₃ := oscJetX γ s₀ 3
  set x₄ := oscJetX γ s₀ 4; set x₅ := oscJetX γ s₀ 5
  set y₂ := oscJetY γ s₀ 2; set y₃ := oscJetY γ s₀ 3; set y₄ := oscJetY γ s₀ 4
  set y₅ := oscJetY γ s₀ 5
  let Px : ℝ → ℝ := fun σ ↦ x₁ * σ + x₂ * σ ^ 2 + x₃ * σ ^ 3 + x₄ * σ ^ 4 + x₅ * σ ^ 5
  let Py : ℝ → ℝ := fun σ ↦ y₂ * σ ^ 2 + y₃ * σ ^ 3 + y₄ * σ ^ 4 + y₅ * σ ^ 5
  let xOsc : ℝ → ℝ := fun σ ↦ frenetOsculatingCurve γ s₀ σ 0
  let yOsc : ℝ → ℝ := fun σ ↦ frenetOsculatingCurve γ s₀ σ 1
  have hx1_ne : x₁ ≠ 0 := by
    change oscJetX γ s₀ 1 ≠ 0; rw [oscJetX_one_eq_norm hγ']; exact norm_ne_zero_iff.mpr hγ'
  have hy2_eq : y₂ = α / 2 * x₁ ^ 2 := oscJetY_two_eq hγ hγ'
  have hy2_ne : y₂ ≠ 0 :=
    hy2_eq ▸ mul_ne_zero (div_ne_zero hκ two_ne_zero) (pow_ne_zero 2 hx1_ne)
  have hβ_eq : β * (x₁ * y₂) = y₃ - α * x₁ * x₂ := div_mul_cancel₀ _ (mul_ne_zero hx1_ne hy2_ne)
  have hγc_eq : γc / 2 * y₂ ^ 2 =
      y₄ - α / 2 * (x₂ ^ 2 + 2 * x₁ * x₃) - β * (x₁ * y₃ + x₂ * y₂) := by
    have h : γc * y₂ ^ 2 = _ := div_mul_cancel₀ _ (pow_ne_zero 2 hy2_ne); linarith
  have hQ_res : (fun σ ↦ Py σ - α / 2 * Px σ ^ 2 - β * Px σ * Py σ - γc / 2 * Py σ ^ 2 -
      μ₅ * σ ^ 5) =O[𝓝 0] fun σ ↦ σ ^ 6 := by
    refine ((((isBigO_poly5_mul_poly5 x₁ x₂ x₃ x₄ x₅ x₁ x₂ x₃ x₄ x₅).const_mul_left (-(α / 2))).add
      ((isBigO_poly5_mul_poly5 x₁ x₂ x₃ x₄ x₅ 0 y₂ y₃ y₄ y₅).const_mul_left (-β))).add
      ((isBigO_poly5_mul_poly5 0 y₂ y₃ y₄ y₅ 0 y₂ y₃ y₄ y₅).const_mul_left (-(γc / 2)))).congr'
      (Eventually.of_forall fun σ ↦ ?_) EventuallyEq.rfl
    dsimp only [Px, Py, μ₅, oscMu5]
    linear_combination -σ ^ 2 * hy2_eq + σ ^ 3 * hβ_eq + σ ^ 4 * hγc_eq
  have hxOsc_cd : ContDiffAt ℝ 1 xOsc 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp 0
      (contDiffAt_frenetOsculatingCurve 1 γ s₀)
  have hyOsc_cd : ContDiffAt ℝ 1 yOsc 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp 0
      (contDiffAt_frenetOsculatingCurve 1 γ s₀)
  have hPy_cd : ContDiffAt ℝ 1 Py 0 := by dsimp only [Py]; fun_prop
  have hPx_cont : ContinuousAt Px 0 := by dsimp only [Px]; fun_prop
  have hx_term : (fun σ ↦ (Px σ - xOsc σ) * (α / 2 * (Px σ + xOsc σ) + β * Py σ))
      =O[𝓝 0] fun σ ↦ σ ^ 6 := by
    have hg : ContinuousAt (fun σ ↦ α / 2 * (Px σ + xOsc σ) + β * Py σ) 0 :=
      (continuousAt_const.mul (hPx_cont.add hxOsc_cd.continuousAt)).add
        (continuousAt_const.mul hPy_cd.continuousAt)
    exact ((poly_x_sub_osc_isBigO_pow_six γ s₀).mul
      (hg.tendsto.norm.isBoundedUnder_le.isBigO_one ℝ)).congr'
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)
  let M : ℝ → ℝ := fun σ ↦ 1 - β * xOsc σ - γc / 2 * (Py σ + yOsc σ)
  have hcdM : ContDiffAt ℝ 1 M 0 := (contDiffAt_const.sub (contDiffAt_const.mul hxOsc_cd)).sub
    (contDiffAt_const.mul (hPy_cd.add hyOsc_cd))
  have hM0 : M 0 = 1 := by simp [M, xOsc, yOsc, Py]
  have hM_diff : (fun σ ↦ (Py σ - yOsc σ) * M σ - μ₅ * σ ^ 5) =O[𝓝 0] fun σ ↦ σ ^ 6 := by
    refine (hQ_res.add hx_term).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_isOnConic_frenetOsculatingCurve γ s₀] with σ hOn
    have hconic := (isOnConic_frenetConicMatrix_iff α β γc _).mp hOn
    change yOsc σ = α / 2 * xOsc σ ^ 2 + β * xOsc σ * yOsc σ + γc / 2 * yOsc σ ^ 2 at hconic
    dsimp only [M]; linear_combination hconic
  have hμ_rem : (fun σ ↦ (μ₅ * σ ^ 5) * (M σ - 1)) =O[𝓝 0] fun σ ↦ σ ^ 6 :=
    (((isBigO_refl (fun σ : ℝ ↦ σ ^ 5) (𝓝 0)).const_mul_left μ₅).mul
      ((contDiffAt_taylor_prev_isBigO_zero (n := 0) hcdM).congr'
        (Eventually.of_forall fun _ ↦ by simp [hM0]) EventuallyEq.rfl)).congr'
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring)
  have hprod : (fun σ ↦ (Py σ - yOsc σ - μ₅ * σ ^ 5) * M σ) =O[𝓝 0] fun σ ↦ σ ^ 6 :=
    (hM_diff.sub hμ_rem).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have hM_tend : Tendsto M (𝓝 0) (𝓝 1) := hM0 ▸ hcdM.continuousAt
  refine (isBigO_div_of_tendsto_ne_zero one_ne_zero hprod hM_tend).congr' ?_ EventuallyEq.rfl
  filter_upwards [hM_tend.eventually (Ioi_mem_nhds zero_lt_one)] with σ hMpos
  exact mul_div_cancel_right₀ _ hMpos.ne'

private lemma frenetLocalCurve_coord_taylor {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ} {n : ℕ}
    (hγ : ContDiffAt ℝ n γ s₀) (hγ' : deriv γ s₀ ≠ 0) (hn : n = 5 ∨ n = 6) :
    ((fun σ ↦ frenetLocalCurve γ s₀ σ 0 -
      (oscJetX γ s₀ 1 * σ + oscJetX γ s₀ 2 * σ ^ 2 + oscJetX γ s₀ 3 * σ ^ 3 +
        oscJetX γ s₀ 4 * σ ^ 4 + oscJetX γ s₀ 5 * σ ^ 5)) =O[𝓝 0] fun σ ↦ σ ^ n) ∧
    ((fun σ ↦ frenetLocalCurve γ s₀ σ 1 -
      (oscJetY γ s₀ 2 * σ ^ 2 + oscJetY γ s₀ 3 * σ ^ 3 + oscJetY γ s₀ 4 * σ ^ 4 +
        oscJetY γ s₀ 5 * σ ^ 5)) =O[𝓝 0] fun σ ↦ σ ^ n) := by
  have hloc := contDiffAt_frenetLocalCurve_zero hγ
  have hx_cd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp 0 hloc
  have hy_cd := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp 0 hloc
  have hsumX : ∀ σ, ∑ k ∈ Finset.range 6, oscJetX γ s₀ k * σ ^ k = oscJetX γ s₀ 1 * σ +
      oscJetX γ s₀ 2 * σ ^ 2 + oscJetX γ s₀ 3 * σ ^ 3 + oscJetX γ s₀ 4 * σ ^ 4 +
      oscJetX γ s₀ 5 * σ ^ 5 := fun σ ↦ by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      oscJetX_zero]; ring
  have hsumY : ∀ σ, ∑ k ∈ Finset.range 6, oscJetY γ s₀ k * σ ^ k = oscJetY γ s₀ 2 * σ ^ 2 +
      oscJetY γ s₀ 3 * σ ^ 3 + oscJetY γ s₀ 4 * σ ^ 4 + oscJetY γ s₀ 5 * σ ^ 5 := fun σ ↦ by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      oscJetY_zero, oscJetY_one_eq_zero hγ']; ring
  rcases hn with rfl | rfl
  · exact ⟨(contDiffAt_taylor_isLittleO_zero hx_cd).isBigO.congr'
        (Eventually.of_forall fun σ ↦ congrArg (frenetLocalCurve γ s₀ σ 0 - ·) (hsumX σ))
        EventuallyEq.rfl,
      (contDiffAt_taylor_isLittleO_zero hy_cd).isBigO.congr'
        (Eventually.of_forall fun σ ↦ congrArg (frenetLocalCurve γ s₀ σ 1 - ·) (hsumY σ))
        EventuallyEq.rfl⟩
  · exact ⟨(contDiffAt_taylor_prev_isBigO_zero (n := 5) hx_cd).congr'
        (Eventually.of_forall fun σ ↦ congrArg (frenetLocalCurve γ s₀ σ 0 - ·) (hsumX σ))
        EventuallyEq.rfl,
      (contDiffAt_taylor_prev_isBigO_zero (n := 5) hy_cd).congr'
        (Eventually.of_forall fun σ ↦ congrArg (frenetLocalCurve γ s₀ σ 1 - ·) (hsumY σ))
        EventuallyEq.rfl⟩

/-- **Fourth-order osculating conic contact**: for a regular `C⁵` planar curve `γ` at `s₀` with
`planarSignedCurvature γ s₀ ≠ 0`, the Frenet-frame curve agrees with its osculating conic up to
`O(σ ^ 5)` as `σ → 0`. -/
theorem frenetLocalCurve_sub_frenetOsculatingCurve_isBigO_pow_five
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 5 γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hκ : EuclideanGeometry.planarSignedCurvature γ s₀ ≠ 0) :
    (fun σ ↦ frenetLocalCurve γ s₀ σ - frenetOsculatingCurve γ s₀ σ) =O[𝓝 0] fun σ ↦ σ ^ 5 := by
  obtain ⟨hx_tay, hy_tay⟩ := frenetLocalCurve_coord_taylor hγ hγ' (Or.inl rfl)
  have hx5 : (fun σ ↦ frenetLocalCurve γ s₀ σ 0 - frenetOsculatingCurve γ s₀ σ 0)
      =O[𝓝 0] fun σ ↦ σ ^ 5 := by
    simpa only [sub_add_sub_cancel] using hx_tay.add ((poly_x_sub_osc_isBigO_pow_six γ s₀).trans
      (isBigO_pow_of_le (m := 5) (k := 6) (by norm_num)))
  have hy5 : (fun σ ↦ frenetLocalCurve γ s₀ σ 1 - frenetOsculatingCurve γ s₀ σ 1)
      =O[𝓝 0] fun σ ↦ σ ^ 5 :=
    (hy_tay.add (((poly_y_sub_osc_isBigO_pow_six (hγ.of_le (by norm_num)) hγ' hκ).trans
      (isBigO_pow_of_le (m := 5) (k := 6) (by norm_num))).add
      ((isBigO_refl (fun σ : ℝ ↦ σ ^ 5) (𝓝 0)).const_mul_left (oscMu5 γ s₀)))).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  rw [show (fun σ ↦ frenetLocalCurve γ s₀ σ - frenetOsculatingCurve γ s₀ σ) = fun σ ↦
      (frenetLocalCurve γ s₀ σ 0 - frenetOsculatingCurve γ s₀ σ 0) •
          EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (frenetLocalCurve γ s₀ σ 1 - frenetOsculatingCurve γ s₀ σ 1) •
          EuclideanSpace.basisFun (Fin 2) ℝ 1 by
    ext σ i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]]
  exact (isBigO_smul_const_vec hx5 (EuclideanSpace.basisFun (Fin 2) ℝ 0)).add
    (isBigO_smul_const_vec hy5 (EuclideanSpace.basisFun (Fin 2) ℝ 1))

/-- **Fifth-order coordinate refinement of osculating conic contact**: for a regular `C⁶` planar
curve `γ` at `s₀` with `planarSignedCurvature γ s₀ ≠ 0`, there exists `μ₅ : ℝ` such that the
tangential discrepancy is `O(σ ^ 6)` and the normal discrepancy is `μ₅ * σ ^ 5 + O(σ ^ 6)`. -/
theorem frenetLocalCurve_sub_frenetOsculatingCurve_coords_isBigO_pow_six
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 6 γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hκ : EuclideanGeometry.planarSignedCurvature γ s₀ ≠ 0) :
    ∃ μ₅ : ℝ,
      ((fun σ ↦ frenetLocalCurve γ s₀ σ 0 - frenetOsculatingCurve γ s₀ σ 0)
        =O[𝓝 0] fun σ ↦ σ ^ 6) ∧
      ((fun σ ↦ frenetLocalCurve γ s₀ σ 1 - frenetOsculatingCurve γ s₀ σ 1 - μ₅ * σ ^ 5)
        =O[𝓝 0] fun σ ↦ σ ^ 6) := by
  obtain ⟨hx_tay, hy_tay⟩ := frenetLocalCurve_coord_taylor hγ hγ' (Or.inr rfl)
  exact ⟨oscMu5 γ s₀,
    by simpa only [sub_add_sub_cancel] using hx_tay.add (poly_x_sub_osc_isBigO_pow_six γ s₀),
    (hy_tay.add (poly_y_sub_osc_isBigO_pow_six (hγ.of_le (by norm_num)) hγ' hκ)).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl⟩

/-- First-order tangential Taylor expansion `frenetLocalCurve γ s₀ σ 0 = ‖deriv γ s₀‖ * σ + O(σ^2)`
for a regular `C²` planar curve at `s₀`. -/
theorem frenetLocalCurve_coord0_sub_linear_isBigO_sq
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ s₀) (hγ' : deriv γ s₀ ≠ 0) :
    (fun σ ↦ frenetLocalCurve γ s₀ σ 0 - ‖deriv γ s₀‖ * σ) =O[𝓝 0] fun σ ↦ σ ^ 2 := by
  have hcd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp 0
    (contDiffAt_frenetLocalCurve_zero hγ)
  refine (contDiffAt_taylor_prev_isBigO_zero (n := 1) hcd).congr'
    (Eventually.of_forall fun σ ↦ ?_) EventuallyEq.rfl
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  change frenetLocalCurve γ s₀ σ 0 - (oscJetX γ s₀ 0 * σ ^ 0 + oscJetX γ s₀ 1 * σ ^ 1) = _
  rw [oscJetX_zero, oscJetX_one_eq_norm hγ']; ring

/-- Second-order normal Taylor expansion
`frenetLocalCurve γ s₀ σ 1 = (planarSignedCurvature γ s₀ / 2) * (‖deriv γ s₀‖ * σ)^2 + O(σ^3)`
for a regular `C³` planar curve at `s₀`. -/
theorem frenetLocalCurve_coord1_sub_quad_isBigO_cube
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hγ : ContDiffAt ℝ 3 γ s₀) (hγ' : deriv γ s₀ ≠ 0) :
    (fun σ ↦ frenetLocalCurve γ s₀ σ 1 -
      (EuclideanGeometry.planarSignedCurvature γ s₀ / 2) * (‖deriv γ s₀‖ * σ) ^ 2)
      =O[𝓝 0] fun σ ↦ σ ^ 3 := by
  have hcd := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp 0
    (contDiffAt_frenetLocalCurve_zero hγ)
  refine (contDiffAt_taylor_prev_isBigO_zero (n := 2) hcd).congr'
    (Eventually.of_forall fun σ ↦ ?_) EventuallyEq.rfl
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  change frenetLocalCurve γ s₀ σ 1 -
    (oscJetY γ s₀ 0 * σ ^ 0 + oscJetY γ s₀ 1 * σ ^ 1 + oscJetY γ s₀ 2 * σ ^ 2) = _
  rw [oscJetY_zero, oscJetY_one_eq_zero hγ', oscJetY_two_eq (hγ.of_le (by norm_num)) hγ',
    oscJetX_one_eq_norm hγ']; ring

end OsculatingConic

end Papers.arxiv_2503_20938

