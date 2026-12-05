module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Remizov, "A Note on the Legendre
   Transformation", arXiv:2512.22943 (v3), https://arxiv.org/abs/2512.22943v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Papers.arxiv_2512_22943.Curves
public import Papers.arxiv_2512_22943.ContactJet

import PaperLib.Analysis.Calculus.TaylorJet.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dual Planar Curves under the Legendre Transformation

Formalization of the geometric Legendre dual `γ*` of a parametrized planar curve
`γ(t) = (φ(t), ψ(t))` in Section 2.2 of Alexey Remizov, *A Note on the Legendre Transformation*
(`arXiv:2512.22943v3`, `Legendre.tex`, lines 195–315), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22943.dualX`, `Papers.arxiv_2512_22943.dualY`,
  `Papers.arxiv_2512_22943.dualCurve`,
  `Papers.arxiv_2512_22943.dualCurve_eq_proj_legendre_lift`.
- `Papers.arxiv_2512_22943.dualCurve_isRegularAt_iff_curvature_ne_zero`,
  `Papers.arxiv_2512_22943.dualCurve_semicubicCusp_of_curvature_zero`,
  `Papers.arxiv_2512_22943.dualCurve_graph_hasCuspOrderAt`,
  `Papers.arxiv_2512_22943.dualCurve_dualCurve_eq`.
- `Papers.arxiv_2512_22943.projectiveDualCurve`,
  `Papers.arxiv_2512_22943.dualCurve_ellipse_hyperbola`,
  `Papers.arxiv_2512_22943.dualCurve_ellipse_image`,
  `Papers.arxiv_2512_22943.projectiveDualCurve_ellipse`,
  `Papers.arxiv_2512_22943.projectiveDualCurve_ellipse_image`.

## Source correspondence

- `arXiv:2512.22943v3` (`Legendre.tex`, Section 2.2, lines 195–315):
  - Diagram Fig. 3: `dualX`, `dualY`, `dualCurve`,
    `dualCurve_eq_proj_legendre_lift`.
  - Example 2: `dualCurve_line`, `dualCurve_parabola`,
    `range_dualCurve_parabola`, `dualCurve_cubicParabola`,
    `isSemicubicCuspAt_dualCurve_cubicParabola`, `curvature_cubicParabola_zero`.
  - Lemma 1 (`\label{Lem-1}`, `\eqref{E5-0}`): `deriv_dualX_eq_curvature`, `deriv_dualY_eq`,
    `deriv_dualCurve_eq`, `dualCurve_isRegularAt_iff_curvature_ne_zero`,
    `dualCurve_semicubicCusp_of_curvature_zero`, `dualCurve_graph_hasCuspOrderAt`,
    `dualCurve_dualCurve_eq`.
  - Graph inflection corollary (lines 267–273): `dualCurve_graph_isRegularAt_iff`,
    `dualCurve_graph_semicubicCusp_of_simpleInflection`.
  - Example 3: `dualCurve_sin_apply`, `dualCurve_sin_isRegularAt_iff`,
    `dualCurve_sin_semicubicCusp_int_mul_pi`.
  - Remark 2 (`\eqref{E15}`) and Example 4: `projectiveDualX`, `projectiveDualY`,
    `projectiveDualCurve`, `projectiveDual_slope_eq`, `dualCurve_ellipse_hyperbola`,
    `dualCurve_ellipse_image`, `projectiveDualCurve_ellipse`,
    `projectiveDualCurve_ellipse_image`.

## Formalization Notes

None in lines 195–315.
-/

public section

noncomputable section

open Filter Topology
open scoped Affine Asymptotics ContDiff Real

namespace Papers.arxiv_2512_22943

/-! ### Dual Curve Construction via Legendrian Lift and Projection -/

/-- First coordinate `X(t) = ψ'(t) / φ'(t)` of the Legendre dual curve. -/
def dualX (φ ψ : ℝ → ℝ) (t : ℝ) : ℝ := deriv ψ t / deriv φ t

/-- Unapplied coordinate formula for `dualX`. -/
theorem dualX_def (φ ψ : ℝ → ℝ) : dualX φ ψ = fun t ↦ deriv ψ t / deriv φ t := by rfl

/-- Evaluation of `dualX` at parameter `t`. -/
@[simp, grind =]
theorem dualX_apply (φ ψ : ℝ → ℝ) (t : ℝ) : dualX φ ψ t = deriv ψ t / deriv φ t := by rfl

/-- Second coordinate `Y(t) = φ(t) * (ψ'(t) / φ'(t)) - ψ(t)` of the Legendre dual curve. -/
def dualY (φ ψ : ℝ → ℝ) (t : ℝ) : ℝ := φ t * (deriv ψ t / deriv φ t) - ψ t

/-- Unapplied coordinate formula for `dualY`. -/
theorem dualY_def (φ ψ : ℝ → ℝ) :
    dualY φ ψ = fun t ↦ φ t * (deriv ψ t / deriv φ t) - ψ t := by rfl

/-- Evaluation of `dualY` at parameter `t`. -/
@[simp, grind =]
theorem dualY_apply (φ ψ : ℝ → ℝ) (t : ℝ) :
    dualY φ ψ t = φ t * (deriv ψ t / deriv φ t) - ψ t := by rfl

/-- Relation `Y(t) = φ(t) X(t) - ψ(t)` connecting `dualY` and `dualX`. -/
theorem dualY_eq_mul_dualX_sub (φ ψ : ℝ → ℝ) (t : ℝ) :
    dualY φ ψ t = φ t * dualX φ ψ t - ψ t := by rw [dualY_apply, dualX_apply]

/-- The Legendre dual planar curve `γ*(t) = (X(t), Y(t))` in `EuclideanSpace ℝ (Fin 2)`. -/
def dualCurve (φ ψ : ℝ → ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  planarCurve (dualX φ ψ) (dualY φ ψ)

/-- Unapplied definition of `dualCurve`. -/
theorem dualCurve_def (φ ψ : ℝ → ℝ) :
    dualCurve φ ψ = planarCurve (dualX φ ψ) (dualY φ ψ) := by rfl

/-- Explicit pair representation of `dualCurve φ ψ t`. -/
theorem dualCurve_apply (φ ψ : ℝ → ℝ) (t : ℝ) :
    dualCurve φ ψ t = !₂[dualX φ ψ t, dualY φ ψ t] := by rw [dualCurve_def, planarCurve_def]

/-- First coordinate of `dualCurve φ ψ t`. -/
@[simp, grind =]
theorem dualCurve_apply_zero (φ ψ : ℝ → ℝ) (t : ℝ) : dualCurve φ ψ t 0 = dualX φ ψ t := by
  rw [dualCurve_def, planarCurve_apply_zero]

/-- Second coordinate of `dualCurve φ ψ t`. -/
@[simp, grind =]
theorem dualCurve_apply_one (φ ψ : ℝ → ℝ) (t : ℝ) : dualCurve φ ψ t 1 = dualY φ ψ t := by
  rw [dualCurve_def, planarCurve_apply_one]

/-- Commutativity of the Legendre duality diagram: projecting `legendreTransformJ1` applied to
`legendrianLift φ ψ t` onto the `(X, Y)`-plane yields `dualCurve φ ψ t`. -/
theorem dualCurve_eq_proj_legendre_lift (φ ψ : ℝ → ℝ) (t : ℝ) :
    !₂[(legendreTransformJ1 (legendrianLift φ ψ t)).1,
      (legendreTransformJ1 (legendrianLift φ ψ t)).2.1] = dualCurve φ ψ t := by
  rw [dualCurve_apply, legendreTransformJ1_apply, legendrianLift_fst, legendrianLift_snd_fst,
    legendrianLift_snd_snd, dualX_apply, dualY_apply]

/-! ### Elementary Dual Curves: Line, Parabola, and Cubic Parabola -/

/-- The Legendre dual of the affine line `x = t, y = a t + b` collapses to `(a, -b)`. -/
theorem dualCurve_line (a b t : ℝ) : dualCurve id (fun x ↦ a * x + b) t = !₂[a, -b] := by
  have hd : deriv (fun x : ℝ ↦ a * x + b) t = a :=
    (((hasDerivAt_id' t).const_mul a).add_const b).deriv.trans (by ring)
  rw [dualCurve_apply, dualX_apply, dualY_apply, hd, deriv_id, div_one]
  ext i; fin_cases i <;> [rfl; (dsimp; ring)]

/-- The image of the dual curve of the line `y = a x + b` is the singleton `{(a, -b)}`. -/
theorem range_dualCurve_line (a b : ℝ) :
    Set.range (dualCurve id (fun x ↦ a * x + b)) = {!₂[a, -b]} := by
  ext q; simp [dualCurve_line, eq_comm]

/-- The Legendre dual of the parabola `x = t, y = t²` is parametrized by `(2 t, t²)`. -/
theorem dualCurve_parabola (t : ℝ) : dualCurve id (· ^ 2) t = !₂[2 * t, t ^ 2] := by
  have hd : deriv (fun x : ℝ ↦ x ^ 2) t = 2 * t := by simp
  rw [dualCurve_apply, dualX_apply, dualY_apply, hd, deriv_id, div_one]
  ext i; fin_cases i <;> [rfl; (dsimp; ring)]

/-- The image of the dual curve of `y = x²` is the parabola `Y = X² / 4`. -/
theorem range_dualCurve_parabola :
    Set.range (dualCurve id (· ^ 2)) = {q : EuclideanSpace ℝ (Fin 2) | q 1 = q 0 ^ 2 / 4} := by
  ext q; simp only [Set.mem_range, Set.mem_ofPred_eq, dualCurve_parabola]
  refine ⟨?_, fun hq ↦ ⟨q 0 / 2, ?_⟩⟩
  · rintro ⟨t, rfl⟩; simp; ring
  · ext i; fin_cases i <;> [(dsimp; ring); (dsimp; rw [hq]; ring)]

/-- The Legendre dual of the cubic parabola `x = t, y = t³` is `(3 t², 2 t³)`. -/
theorem dualCurve_cubicParabola (t : ℝ) : dualCurve id (· ^ 3) t = !₂[3 * t ^ 2, 2 * t ^ 3] := by
  have hd : deriv (fun x : ℝ ↦ x ^ 3) t = 3 * t ^ 2 := by simp
  rw [dualCurve_apply, dualX_apply, dualY_apply, hd, deriv_id, div_one]
  ext i; fin_cases i <;> [rfl; (dsimp; ring)]

/-- The dual curve of the cubic parabola `y = x³` has a semicubic cusp at `t = 0`. -/
theorem isSemicubicCuspAt_dualCurve_cubicParabola :
    IsSemicubicCuspAt (dualCurve id (· ^ 3)) 0 := by
  rw [isSemicubicCuspAt_iff, hasCuspOrderAt_iff]
  refine ⟨3, 2, by norm_num, ?_, ?_⟩ <;>
    exact (Asymptotics.isLittleO_zero _ _).congr'
      (Filter.Eventually.of_forall fun s ↦ by simp [dualCurve_cubicParabola])
      (EventuallyEq.refl _ _)

/-- At the inflection point `t = 0` of the cubic parabola `x = t, y = t³`, the signed curvature
vanishes while its derivative equals `6`. -/
theorem curvature_cubicParabola_zero :
    EuclideanGeometry.planarSignedCurvature (planarCurve id (· ^ 3)) 0 = 0 ∧
      deriv (EuclideanGeometry.planarSignedCurvature (planarCurve id (· ^ 3))) 0 = 6 := by
  have hd1 (t : ℝ) : deriv (fun x : ℝ ↦ x ^ 3) t = 3 * t ^ 2 := by simp
  have hd2 (t : ℝ) : deriv (deriv (fun x : ℝ ↦ x ^ 3)) t = 6 * t := by
    rw [funext hd1, ((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).deriv]; ring
  have hκ_eq (t : ℝ) : EuclideanGeometry.planarSignedCurvature (planarCurve id (· ^ 3)) t =
      (6 * t) / (1 + 9 * t ^ 4) ^ (3 / 2 : ℝ) := by
    rw [planarSignedCurvature_planarCurve differentiableAt_id (differentiableAt_pow 3)
      (by rw [deriv_id']; exact differentiableAt_const 1)
      (by rw [funext hd1]; exact (differentiableAt_pow 2).const_mul 3)]
    rw [deriv_id, show deriv (deriv (id : ℝ → ℝ)) t = 0 by rw [deriv_id']; simp, hd1, hd2]
    congr 1 <;> [ring; (congr 1; ring)]
  refine ⟨by rw [hκ_eq 0]; norm_num, ?_⟩
  rw [funext hκ_eq]
  have hg_inner : HasDerivAt (fun t : ℝ ↦ 1 + 9 * t ^ 4) 0 0 := by
    simpa using ((hasDerivAt_pow 4 (0 : ℝ)).const_mul 9).const_add 1
  have hg : HasDerivAt (fun t : ℝ ↦ (1 + 9 * t ^ 4) ^ (3 / 2 : ℝ)) 0 0 := by
    simpa using hg_inner.rpow_const (Or.inl (by norm_num : (1 : ℝ) + 9 * 0 ^ 4 ≠ 0))
  have hnum : HasDerivAt (fun t : ℝ ↦ 6 * t) 6 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul 6
  have hdiv : HasDerivAt (fun t : ℝ ↦ 6 * t / (1 + 9 * t ^ 4) ^ (3 / 2 : ℝ))
      ((6 * (1 + 9 * (0 : ℝ) ^ 4) ^ (3 / 2 : ℝ) - 6 * 0 * 0) /
        ((1 + 9 * (0 : ℝ) ^ 4) ^ (3 / 2 : ℝ)) ^ 2) 0 := hnum.div hg (by norm_num)
  rw [hdiv.deriv]; norm_num

/-! ### Curvature-Velocity Identities, Regularity, Cusps, and Duality Involution -/

private lemma differentiableAt_dualX_of_contDiffAt {φ ψ : ℝ → ℝ} {t₀ : ℝ}
    (hφ : ContDiffAt ℝ 2 φ t₀) (hψ : ContDiffAt ℝ 2 ψ t₀) (hφ' : deriv φ t₀ ≠ 0) :
    DifferentiableAt ℝ (dualX φ ψ) t₀ := by
  have hdφ' : DifferentiableAt ℝ (deriv φ) t₀ :=
    (hφ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdψ' : DifferentiableAt ℝ (deriv ψ) t₀ :=
    (hψ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [dualX_def]
  exact hdψ'.div hdφ' hφ'

/-- Derivative of `dualX` expressed in terms of the planar signed curvature of `(φ, ψ)`. -/
theorem deriv_dualX_eq_curvature {φ ψ : ℝ → ℝ} {t₀ : ℝ}
    (hφ : ContDiffAt ℝ 2 φ t₀) (hψ : ContDiffAt ℝ 2 ψ t₀) (hφ' : deriv φ t₀ ≠ 0) :
    deriv (dualX φ ψ) t₀ =
      ((deriv φ t₀ ^ 2 + deriv ψ t₀ ^ 2) ^ (3 / 2 : ℝ) / deriv φ t₀ ^ 2) *
        EuclideanGeometry.planarSignedCurvature (planarCurve φ ψ) t₀ := by
  have hdφ : DifferentiableAt ℝ φ t₀ := hφ.differentiableAt (by norm_num)
  have hdψ : DifferentiableAt ℝ ψ t₀ := hψ.differentiableAt (by norm_num)
  have hdφ' : DifferentiableAt ℝ (deriv φ) t₀ :=
    (hφ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdψ' : DifferentiableAt ℝ (deriv ψ) t₀ :=
    (hψ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hpos : 0 < deriv φ t₀ ^ 2 + deriv ψ t₀ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hφ') (sq_nonneg _)
  have hrpow_ne : (deriv φ t₀ ^ 2 + deriv ψ t₀ ^ 2) ^ (3 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hpos _).ne'
  have hdX : HasDerivAt (dualX φ ψ)
      ((deriv (deriv ψ) t₀ * deriv φ t₀ - deriv ψ t₀ * deriv (deriv φ) t₀) / deriv φ t₀ ^ 2) t₀ :=
    hdψ'.hasDerivAt.div hdφ'.hasDerivAt hφ'
  rw [planarSignedCurvature_planarCurve hdφ hdψ hdφ' hdψ', hdX.deriv]
  field_simp [hφ', hrpow_ne]

/-- Contact derivative identity `Y'(t₀) = φ(t₀) X'(t₀)` for the Legendre dual coordinates. -/
theorem deriv_dualY_eq {φ ψ : ℝ → ℝ} {t₀ : ℝ}
    (hφ : ContDiffAt ℝ 2 φ t₀) (hψ : ContDiffAt ℝ 2 ψ t₀) (hφ' : deriv φ t₀ ≠ 0) :
    deriv (dualY φ ψ) t₀ = φ t₀ * deriv (dualX φ ψ) t₀ := by
  have hdφ : DifferentiableAt ℝ φ t₀ := hφ.differentiableAt (by norm_num)
  have hdψ : DifferentiableAt ℝ ψ t₀ := hψ.differentiableAt (by norm_num)
  have hdX : DifferentiableAt ℝ (dualX φ ψ) t₀ :=
    differentiableAt_dualX_of_contDiffAt hφ hψ hφ'
  have hdY : HasDerivAt (dualY φ ψ)
      (deriv φ t₀ * dualX φ ψ t₀ + φ t₀ * deriv (dualX φ ψ) t₀ - deriv ψ t₀) t₀ := by
    rw [funext (dualY_eq_mul_dualX_sub φ ψ)]
    exact (hdφ.hasDerivAt.mul hdX.hasDerivAt).sub hdψ.hasDerivAt
  rw [hdY.deriv, dualX_apply]
  field_simp [hφ']
  ring

/-- Velocity vector of the Legendre dual curve: `(γ*)'(t₀) = X'(t₀) • (1, φ(t₀))`. -/
theorem deriv_dualCurve_eq {φ ψ : ℝ → ℝ} {t₀ : ℝ}
    (hφ : ContDiffAt ℝ 2 φ t₀) (hψ : ContDiffAt ℝ 2 ψ t₀) (hφ' : deriv φ t₀ ≠ 0) :
    deriv (dualCurve φ ψ) t₀ = deriv (dualX φ ψ) t₀ • !₂[1, φ t₀] := by
  have hdX : DifferentiableAt ℝ (dualX φ ψ) t₀ :=
    differentiableAt_dualX_of_contDiffAt hφ hψ hφ'
  have hdY : DifferentiableAt ℝ (dualY φ ψ) t₀ := by
    rw [funext (dualY_eq_mul_dualX_sub φ ψ)]
    exact ((hφ.differentiableAt (by norm_num)).mul hdX).sub (hψ.differentiableAt (by norm_num))
  rw [dualCurve_def, deriv_planarCurve hdX hdY, deriv_dualY_eq hφ hψ hφ']
  ext i; fin_cases i <;> simp [ mul_comm]

/-- A `C²` planar curve with `φ'(t₀) ≠ 0` has a regular dual curve at `t₀` if and only if its
signed curvature at `t₀` is nonzero. -/
theorem dualCurve_isRegularAt_iff_curvature_ne_zero {φ ψ : ℝ → ℝ} {t₀ : ℝ}
    (hφ : ContDiffAt ℝ 2 φ t₀) (hψ : ContDiffAt ℝ 2 ψ t₀) (hφ' : deriv φ t₀ ≠ 0) :
    IsRegularAt (dualCurve φ ψ) t₀ ↔
      EuclideanGeometry.planarSignedCurvature (planarCurve φ ψ) t₀ ≠ 0 := by
  have hvec_ne : (!₂[(1 : ℝ), φ t₀] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have hpos : 0 < deriv φ t₀ ^ 2 + deriv ψ t₀ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hφ') (sq_nonneg _)
  have hfac_ne : (deriv φ t₀ ^ 2 + deriv ψ t₀ ^ 2) ^ (3 / 2 : ℝ) / deriv φ t₀ ^ 2 ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos hpos _).ne' (pow_ne_zero 2 hφ')
  rw [isRegularAt_iff, deriv_dualCurve_eq hφ hψ hφ', smul_ne_zero_iff,
    and_iff_left hvec_ne, deriv_dualX_eq_curvature hφ hψ hφ', mul_ne_zero_iff,
    and_iff_right hfac_ne]

/-- Affine centering and tangent-line shear map `(X, Y) ↦ (X - X₀, (Y - Y₀) - x₀ (X - X₀))`
aligning a dual-curve point `(X₀, Y₀)` of tangent slope `x₀` with the origin and horizontal
cusp axis. -/
def dualCenteredShear (x₀ X₀ Y₀ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[q 0 - X₀, (q 1 - Y₀) - x₀ * (q 0 - X₀)]

/-- Unapplied definition of `dualCenteredShear`. -/
theorem dualCenteredShear_def (x₀ X₀ Y₀ : ℝ) :
    dualCenteredShear x₀ X₀ Y₀ = fun q ↦ !₂[q 0 - X₀, (q 1 - Y₀) - x₀ * (q 0 - X₀)] := by rfl

/-- First coordinate of `dualCenteredShear`. -/
@[simp, grind =]
theorem dualCenteredShear_apply_zero (x₀ X₀ Y₀ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    dualCenteredShear x₀ X₀ Y₀ q 0 = q 0 - X₀ := by rfl

/-- Second coordinate of `dualCenteredShear`. -/
@[simp, grind =]
theorem dualCenteredShear_apply_one (x₀ X₀ Y₀ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    dualCenteredShear x₀ X₀ Y₀ q 1 = (q 1 - Y₀) - x₀ * (q 0 - X₀) := by rfl

/-- `dualCenteredShear` packaged as an invertible affine equivalence of the Euclidean plane with
explicit inverse `w ↦ (w₀ + X₀, w₁ + Y₀ + x₀ w₀)`. -/
def dualCenteredShearAffineEquiv (x₀ X₀ Y₀ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := dualCenteredShear x₀ X₀ Y₀
  invFun w := !₂[w 0 + X₀, w 1 + Y₀ + x₀ * w 0]
  left_inv q := by ext i; fin_cases i <;> simp; ring
  right_inv w := by ext i; fin_cases i <;> simp; ring
  linear :=
    { toFun := fun v ↦ !₂[v 0, v 1 - x₀ * v 0]
      invFun := fun w ↦ !₂[w 0, w 1 + x₀ * w 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [PiLp.add_apply]; ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp [PiLp.smul_apply]; ring
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun w ↦ by ext i; fin_cases i <;> simp }
  map_vadd' q v := by
    ext i; fin_cases i <;> simp [dualCenteredShear_def, vadd_eq_add] <;> ring

/-- Evaluation of `dualCenteredShearAffineEquiv` agrees with `dualCenteredShear`. -/
@[simp, grind =]
theorem dualCenteredShearAffineEquiv_apply (x₀ X₀ Y₀ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    dualCenteredShearAffineEquiv x₀ X₀ Y₀ q = dualCenteredShear x₀ X₀ Y₀ q := by rfl

/-- Explicit inverse formula for `dualCenteredShearAffineEquiv`. -/
@[simp, grind =]
theorem dualCenteredShearAffineEquiv_symm_apply (x₀ X₀ Y₀ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    (dualCenteredShearAffineEquiv x₀ X₀ Y₀).symm w = !₂[w 0 + X₀, w 1 + Y₀ + x₀ * w 0] := by rfl

/-- `dualCenteredShear x₀ X₀ Y₀` is a bijection on `EuclideanSpace ℝ (Fin 2)`. -/
theorem dualCenteredShear_bijective (x₀ X₀ Y₀ : ℝ) :
    Function.Bijective (dualCenteredShear x₀ X₀ Y₀) :=
  (dualCenteredShearAffineEquiv x₀ X₀ Y₀).bijective

private lemma isLittleO_pow_succ_of_deriv_isLittleO {g : ℝ → ℝ} {k : ℕ}
    (hg0 : g 0 = 0) (hdiff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ g s)
    (hderiv : deriv g =o[𝓝 (0 : ℝ)] (fun s ↦ s ^ k)) :
    g =o[𝓝 (0 : ℝ)] (fun s ↦ s ^ (k + 1)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hdiff
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp (hderiv.bound hc)
  refine Metric.eventually_nhds_iff.mpr ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun s hs ↦ ?_⟩
  by_cases hs0 : s = 0
  · simp [hs0, hg0]
  · have hs_lt₁ : |s| < r₁ := by simpa [Real.dist_eq] using hs.trans_le (min_le_left _ _)
    have hs_lt₂ : |s| < r₂ := by simpa [Real.dist_eq] using hs.trans_le (min_le_right _ _)
    have hsub₁ : ∀ u ∈ Metric.closedBall (0 : ℝ) |s|, DifferentiableAt ℝ g u := fun u hu ↦ by
      have hu_le : dist u 0 ≤ |s| := Metric.mem_closedBall.mp hu
      exact hr₁ (hu_le.trans_lt hs_lt₁)
    have hsub₂ : ∀ u ∈ Metric.closedBall (0 : ℝ) |s|, ‖deriv g u‖ ≤ c * |s| ^ k := fun u hu ↦ by
      have hu_le : |u| ≤ |s| := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hu
      have hu_lt₂ : dist u 0 < r₂ := by simpa [Real.dist_eq] using hu_le.trans_lt hs_lt₂
      calc ‖deriv g u‖ ≤ c * ‖u ^ k‖ := hr₂ hu_lt₂
        _ = c * |u| ^ k := by rw [Real.norm_eq_abs, abs_pow]
        _ ≤ c * |s| ^ k := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg u) hu_le k) hc.le
    have hs_mem : s ∈ Metric.closedBall (0 : ℝ) |s| := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hsub₁ hsub₂
      (convex_closedBall (0 : ℝ) |s|) (Metric.mem_closedBall_self (abs_nonneg s)) hs_mem
    simpa [hg0, Real.norm_eq_abs, abs_pow, pow_succ, mul_assoc] using hmvt

/-- At a point `t₀` of a `C³` planar curve `(φ, ψ)` with `φ'(t₀) ≠ 0`, `κ(t₀) = 0`, and
`κ'(t₀) ≠ 0`, the dual curve is singular at `t₀` and, in tangent-aligned affine coordinates
`dualCenteredShear`, exhibits a semicubic cusp at `t₀`. -/
theorem dualCurve_semicubicCusp_of_curvature_zero {φ ψ : ℝ → ℝ} {t₀ : ℝ}
    (hφ : ContDiffAt ℝ 3 φ t₀) (hψ : ContDiffAt ℝ 3 ψ t₀) (hφ' : deriv φ t₀ ≠ 0)
    (hκ0 : EuclideanGeometry.planarSignedCurvature (planarCurve φ ψ) t₀ = 0)
    (hκ' : deriv (EuclideanGeometry.planarSignedCurvature (planarCurve φ ψ)) t₀ ≠ 0) :
    IsSingularAt (dualCurve φ ψ) t₀ ∧
      IsSemicubicCuspAt
        (fun t ↦ dualCenteredShear (φ t₀) (dualX φ ψ t₀) (dualY φ ψ t₀) (dualCurve φ ψ t))
        t₀ := by
  have hφ2 : ContDiffAt ℝ 2 φ t₀ := hφ.of_le (by norm_num)
  have hψ2 : ContDiffAt ℝ 2 ψ t₀ := hψ.of_le (by norm_num)
  have hsing : IsSingularAt (dualCurve φ ψ) t₀ := by
    by_contra hns
    exact (dualCurve_isRegularAt_iff_curvature_ne_zero hφ2 hψ2 hφ').mp
      ((isRegularAt_iff_not_isSingularAt _ _).mpr hns) hκ0
  refine ⟨hsing, ?_⟩
  have hcd_dφ : ContDiffAt ℝ 2 (deriv φ) t₀ := hφ.derivWithin (m := 2) (by norm_num)
  have hcd_dψ : ContDiffAt ℝ 2 (deriv ψ) t₀ := hψ.derivWithin (m := 2) (by norm_num)
  have hcd_X : ContDiffAt ℝ 2 (dualX φ ψ) t₀ := by
    rw [dualX_def]; exact hcd_dψ.div hcd_dφ hφ'
  have hd_ddφ : DifferentiableAt ℝ (deriv (deriv φ)) t₀ :=
    (hcd_dφ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd_ddψ : DifferentiableAt ℝ (deriv (deriv ψ)) t₀ :=
    (hcd_dψ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd_dφ : DifferentiableAt ℝ (deriv φ) t₀ := hcd_dφ.differentiableAt (by norm_num)
  have hd_dψ : DifferentiableAt ℝ (deriv ψ) t₀ := hcd_dψ.differentiableAt (by norm_num)
  have hpos : 0 < deriv φ t₀ ^ 2 + deriv ψ t₀ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hφ') (sq_nonneg _)
  have hev_c2 : ∀ᶠ s in 𝓝 t₀, ContDiffAt ℝ 2 φ s ∧ ContDiffAt ℝ 2 ψ s ∧ deriv φ s ≠ 0 :=
    (hφ2.eventually (by norm_num)).and
      ((hψ2.eventually (by norm_num)).and (hd_dφ.continuousAt.eventually_ne hφ'))
  let F : ℝ → ℝ := fun s ↦ (deriv φ s ^ 2 + deriv ψ s ^ 2) ^ (3 / 2 : ℝ) / deriv φ s ^ 2
  have hFt₀_ne : F t₀ ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos hpos _).ne' (pow_ne_zero 2 hφ')
  have hdF : DifferentiableAt ℝ F t₀ :=
    (((hd_dφ.pow 2).add (hd_dψ.pow 2)).rpow_const (Or.inl hpos.ne')).div
      (hd_dφ.pow 2) (pow_ne_zero 2 hφ')
  let κ := EuclideanGeometry.planarSignedCurvature (planarCurve φ ψ)
  have hκ_ev : κ =ᶠ[𝓝 t₀] fun s ↦
      (deriv φ s * deriv (deriv ψ) s - deriv ψ s * deriv (deriv φ) s) /
        (deriv φ s ^ 2 + deriv ψ s ^ 2) ^ (3 / 2 : ℝ) := by
    filter_upwards [hev_c2] with s ⟨hφs, hψs, _⟩
    exact planarSignedCurvature_planarCurve (hφs.differentiableAt (by norm_num))
      (hψs.differentiableAt (by norm_num))
      ((hφs.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
      ((hψs.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have hdκ : DifferentiableAt ℝ κ t₀ := by
    refine (((((hd_dφ.mul hd_ddψ).sub (hd_dψ.mul hd_ddφ)).div
      (((hd_dφ.pow 2).add (hd_dψ.pow 2)).rpow_const (Or.inl hpos.ne'))
      (Real.rpow_pos_of_pos hpos _).ne').hasDerivAt.congr_of_eventuallyEq
      hκ_ev).differentiableAt)
  have hdX_ev : deriv (dualX φ ψ) =ᶠ[𝓝 t₀] fun s ↦ F s * κ s := by
    filter_upwards [hev_c2] with s ⟨hφs, hψs, hφ's⟩
    exact deriv_dualX_eq_curvature hφs hψs hφ's
  have hdX0 : deriv (dualX φ ψ) t₀ = 0 := by
    rw [deriv_dualX_eq_curvature hφ2 hψ2 hφ', hκ0, mul_zero]
  have hddX : deriv (deriv (dualX φ ψ)) t₀ = F t₀ * deriv κ t₀ := by
    have hprod := ((hdF.hasDerivAt.mul hdκ.hasDerivAt).congr_of_eventuallyEq hdX_ev).deriv
    rw [hprod]; dsimp [κ]; rw [hκ0, mul_zero, zero_add]
  have hddX_ne : deriv (deriv (dualX φ ψ)) t₀ ≠ 0 := by
    rw [hddX]; exact mul_ne_zero hFt₀_ne hκ'
  let α : ℝ := deriv (deriv (dualX φ ψ)) t₀ / 2
  let β : ℝ := deriv φ t₀ * deriv (deriv (dualX φ ψ)) t₀ / 3
  have hαβ_ne : α * β ≠ 0 :=
    mul_ne_zero (div_ne_zero hddX_ne two_ne_zero)
      (div_ne_zero (mul_ne_zero hφ' hddX_ne) (by norm_num))
  have hlin0 : HasDerivAt (fun x : ℝ ↦ t₀ + x) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add t₀
  have hcomp_t₀ : Tendsto (fun s : ℝ ↦ t₀ + s) (𝓝 0) (𝓝 t₀) := by
    simpa using hlin0.continuousAt.tendsto
  rw [isSemicubicCuspAt_iff, hasCuspOrderAt_iff]
  refine ⟨α, β, hαβ_ne, ?_, ?_⟩
  · have htay := TaylorJet.contDiffAt_taylor_isLittleO_univ hcd_X
    refine (htay.comp_tendsto hcomp_t₀).congr' (Filter.Eventually.of_forall fun s ↦ ?_)
      (Filter.Eventually.of_forall fun s ↦ by dsimp; ring)
    dsimp only [Function.comp_def]
    rw [dualCenteredShear_apply_zero, dualCurve_apply_zero, taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDerivWithin_univ, iteratedDeriv_zero, iteratedDeriv_succ, smul_eq_mul,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
      hdX0, mul_zero, add_zero]
    norm_num [Nat.factorial, α]
    ring
  · let v : ℝ → ℝ := fun t ↦
      (dualY φ ψ t - dualY φ ψ t₀) - φ t₀ * (dualX φ ψ t - dualX φ ψ t₀)
    let g : ℝ → ℝ := fun s ↦ v (t₀ + s) - β * s ^ 3
    have hg0 : g 0 = 0 := by simp [g, v]
    have hv_deriv_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
        HasDerivAt g ((φ (t₀ + s) - φ t₀) * deriv (dualX φ ψ) (t₀ + s) - 3 * β * s ^ 2) s := by
      filter_upwards [hcomp_t₀.eventually hev_c2] with s ⟨hφs, hψs, hφ's⟩
      have hdX_s : DifferentiableAt ℝ (dualX φ ψ) (t₀ + s) :=
        differentiableAt_dualX_of_contDiffAt hφs hψs hφ's
      have hdY_s : HasDerivAt (dualY φ ψ) (φ (t₀ + s) * deriv (dualX φ ψ) (t₀ + s)) (t₀ + s) := by
        rw [← deriv_dualY_eq hφs hψs hφ's]
        have hdY_diff : DifferentiableAt ℝ (dualY φ ψ) (t₀ + s) := by
          rw [funext (dualY_eq_mul_dualX_sub φ ψ)]
          exact ((hφs.differentiableAt (by norm_num)).mul hdX_s).sub
            (hψs.differentiableAt (by norm_num))
        exact hdY_diff.hasDerivAt
      have hlin : HasDerivAt (fun u : ℝ ↦ t₀ + u) 1 s := by
        simpa using (hasDerivAt_id s).const_add t₀
      have hv_s : HasDerivAt v ((φ (t₀ + s) - φ t₀) * deriv (dualX φ ψ) (t₀ + s)) (t₀ + s) := by
        have h := (hdY_s.sub_const (dualY φ ψ t₀)).sub
          ((hdX_s.hasDerivAt.sub_const (dualX φ ψ t₀)).const_mul (φ t₀))
        exact h.congr_deriv (by ring)
      have hpow : HasDerivAt (fun u : ℝ ↦ β * u ^ 3) (3 * β * s ^ 2) s := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 3 s).const_mul β
      exact ((hv_s.comp s hlin).congr_deriv (mul_one _)).sub hpow
    have hφ_o : (fun s : ℝ ↦ (φ (t₀ + s) - φ t₀) - deriv φ t₀ * s) =o[𝓝 0] (fun s ↦ s) := by
      have h1 : HasDerivAt φ (deriv φ t₀) (t₀ + 0) := by
        simpa using (hφ2.differentiableAt (by norm_num)).hasDerivAt
      have h2 : HasDerivAt (fun s ↦ φ (t₀ + s)) (deriv φ t₀ * 1) 0 := h1.comp 0 hlin0
      have hd_shift : HasDerivAt (fun s ↦ φ (t₀ + s)) (deriv φ t₀) 0 := by simpa using h2
      simpa [mul_comm] using hd_shift.isLittleO
    have hdX_o : (fun s : ℝ ↦ deriv (dualX φ ψ) (t₀ + s) -
        deriv (deriv (dualX φ ψ)) t₀ * s) =o[𝓝 0] (fun s ↦ s) := by
      have h1 : HasDerivAt (deriv (dualX φ ψ)) (deriv (deriv (dualX φ ψ)) t₀) (t₀ + 0) := by
        simpa using ((hcd_X.derivWithin (m := 1) (by norm_num)).differentiableAt
          (by norm_num)).hasDerivAt
      have h2 : HasDerivAt (fun s ↦ deriv (dualX φ ψ) (t₀ + s))
          (deriv (deriv (dualX φ ψ)) t₀ * 1) 0 := h1.comp 0 hlin0
      have hd_shift : HasDerivAt (fun s ↦ deriv (dualX φ ψ) (t₀ + s))
          (deriv (deriv (dualX φ ψ)) t₀) 0 := by simpa using h2
      simpa [hdX0, mul_comm] using hd_shift.isLittleO
    have hdX_O : (fun s : ℝ ↦ deriv (dualX φ ψ) (t₀ + s)) =O[𝓝 0] (fun s ↦ s) := by
      simpa using hdX_o.isBigO.add
        ((Asymptotics.isBigO_refl (fun s : ℝ ↦ s) (𝓝 0)).const_mul_left
          (deriv (deriv (dualX φ ψ)) t₀))
    have hprod_o : (fun s : ℝ ↦ (φ (t₀ + s) - φ t₀) * deriv (dualX φ ψ) (t₀ + s) -
        3 * β * s ^ 2) =o[𝓝 0] (fun s ↦ s ^ 2) := by
      have h1 := hφ_o.mul_isBigO hdX_O
      have h2 := ((Asymptotics.isBigO_refl (fun s : ℝ ↦ s) (𝓝 0)).const_mul_left
        (deriv φ t₀)).mul_isLittleO hdX_o
      refine (h1.add h2).congr' (Filter.Eventually.of_forall fun s ↦ by dsimp [β]; ring)
        (Filter.Eventually.of_forall fun s ↦ by dsimp; ring)
    have hg_deriv_o : deriv g =o[𝓝 0] (fun s ↦ s ^ 2) :=
      hprod_o.congr' (hv_deriv_ev.mono fun s hs ↦ hs.deriv.symm) (EventuallyEq.refl _ _)
    have hg_o := isLittleO_pow_succ_of_deriv_isLittleO hg0
      (hv_deriv_ev.mono fun s hs ↦ hs.differentiableAt) hg_deriv_o
    exact hg_o.congr' (Filter.Eventually.of_forall fun s ↦ by simp [g, v])
      (EventuallyEq.refl _ _)

/-- For a graph `y = f(x)` whose derivatives at `0` vanish through order `n ≥ 1` while
`f^{(n+1)}(0) ≠ 0`, the Legendre dual curve `dualCurve id f` has a cusp of order `n` at `0`. -/
theorem dualCurve_graph_hasCuspOrderAt {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : ContDiffAt ℝ (n + 1) f 0) (hzero : ∀ k ≤ n, iteratedDeriv k f 0 = 0)
    (hne : iteratedDeriv (n + 1) f 0 ≠ 0) :
    HasCuspOrderAt (dualCurve id f) n 0 := by
  have hf_nat : ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) f 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using hf
  have hf' : ContDiffAt ℝ n (deriv f) 0 := hf.derivWithin (m := n) le_rfl
  let c : ℝ := iteratedDeriv (n + 1) f 0
  let α : ℝ := c / (n.factorial : ℝ)
  let β : ℝ := (n : ℝ) * c / ((n + 1).factorial : ℝ)
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1f_ne : ((n + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hαβ_ne : α * β ≠ 0 :=
    mul_ne_zero (div_ne_zero hne hnf_ne) (div_ne_zero (mul_ne_zero hn_ne hne) hn1f_ne)
  have htay_f' : (fun s : ℝ ↦ deriv f s - α * s ^ n) =o[𝓝 0] (fun s ↦ s ^ n) := by
    refine (TaylorJet.contDiffAt_taylor_isLittleO_univ hf').congr'
      (Filter.Eventually.of_forall fun s ↦ ?_) (Filter.Eventually.of_forall fun s ↦ by simp)
    dsimp only
    rw [taylor_within_apply, Finset.sum_range_succ]
    have hsum0 : ∑ k ∈ Finset.range n,
        ((k.factorial : ℝ)⁻¹ * (s - 0) ^ k) • iteratedDerivWithin k (deriv f) Set.univ 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      rw [iteratedDerivWithin_univ, ← congrFun iteratedDeriv_succ' 0,
        hzero (k + 1) (by omega), smul_zero]
    rw [hsum0, zero_add, iteratedDerivWithin_univ, ← congrFun iteratedDeriv_succ' 0,
      sub_zero, smul_eq_mul]; dsimp [α, c]; ring
  have htay_f : (fun s : ℝ ↦ f s - (c / ((n + 1).factorial : ℝ)) * s ^ (n + 1)) =o[𝓝 0]
      (fun s ↦ s ^ (n + 1)) := by
    refine (TaylorJet.contDiffAt_taylor_isLittleO_univ hf_nat).congr'
      (Filter.Eventually.of_forall fun s ↦ ?_) (Filter.Eventually.of_forall fun s ↦ by simp)
    dsimp only; rw [taylor_within_apply, Finset.sum_range_succ]
    have hsum0 : ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ * (s - 0) ^ k) • iteratedDerivWithin k f Set.univ 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [iteratedDerivWithin_univ, hzero k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
        smul_zero]
    rw [hsum0, zero_add, iteratedDerivWithin_univ, sub_zero, smul_eq_mul]; dsimp [c]; ring
  rw [dualCurve_def, hasCuspOrderAt_planarCurve_iff]
  refine ⟨α, β, hαβ_ne, ?_, ?_⟩
  · exact htay_f'.congr' (Filter.Eventually.of_forall fun s ↦ by simp) (EventuallyEq.refl _ _)
  · have hs_f' : (fun s : ℝ ↦ s * deriv f s - α * s ^ (n + 1)) =o[𝓝 0]
        (fun s ↦ s ^ (n + 1)) :=
      ((Asymptotics.isBigO_refl (fun s : ℝ ↦ s) (𝓝 0)).mul_isLittleO htay_f').congr'
        (Filter.Eventually.of_forall fun s ↦ by dsimp; ring)
        (Filter.Eventually.of_forall fun s ↦ by dsimp; rw [pow_succ'])
    have hβ : α - c / ((n + 1).factorial : ℝ) = β := by
      dsimp [α, β]; rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hnf_ne]; ring
    refine (hs_f'.sub htay_f).congr' (Filter.Eventually.of_forall fun s ↦ ?_)
      (EventuallyEq.refl _ _)
    dsimp only; rw [zero_add, dualY_apply, id_eq, deriv_id, div_one]
    calc (s * deriv f s - α * s ^ (n + 1)) - (f s - c / ((n + 1).factorial : ℝ) * s ^ (n + 1))
        = (s * deriv f s - f s) - (α - c / ((n + 1).factorial : ℝ)) * s ^ (n + 1) := by ring
      _ = s * deriv f s - f s - β * s ^ (n + 1) := by rw [hβ]

/-- Duality involution `(γ*)* = γ`: at any point `t₀` of a `C²` curve `(φ, ψ)` with `φ'(t₀) ≠ 0`
and nonzero curvature, the Legendrian lift of `(dualX φ ψ, dualY φ ψ)` equals
`Λ(legendrianLift φ ψ t₀)` and the double dual curve recovers `planarCurve φ ψ t₀`. -/
theorem dualCurve_dualCurve_eq {φ ψ : ℝ → ℝ} {t₀ : ℝ}
    (hφ : ContDiffAt ℝ 2 φ t₀) (hψ : ContDiffAt ℝ 2 ψ t₀) (hφ' : deriv φ t₀ ≠ 0)
    (hκ : EuclideanGeometry.planarSignedCurvature (planarCurve φ ψ) t₀ ≠ 0) :
    legendrianLift (dualX φ ψ) (dualY φ ψ) t₀ = legendreTransformJ1 (legendrianLift φ ψ t₀) ∧
      dualCurve (dualX φ ψ) (dualY φ ψ) t₀ = planarCurve φ ψ t₀ := by
  have hpos : 0 < deriv φ t₀ ^ 2 + deriv ψ t₀ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hφ') (sq_nonneg _)
  have hfac_ne : (deriv φ t₀ ^ 2 + deriv ψ t₀ ^ 2) ^ (3 / 2 : ℝ) / deriv φ t₀ ^ 2 ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos hpos _).ne' (pow_ne_zero 2 hφ')
  have hdX_ne : deriv (dualX φ ψ) t₀ ≠ 0 := by
    rw [deriv_dualX_eq_curvature hφ hψ hφ']; exact mul_ne_zero hfac_ne hκ
  have hlift : legendrianLift (dualX φ ψ) (dualY φ ψ) t₀ =
      legendreTransformJ1 (legendrianLift φ ψ t₀) := by
    rw [legendrianLift_apply, deriv_dualY_eq hφ hψ hφ', mul_div_cancel_right₀ _ hdX_ne,
      legendreTransformJ1_apply, legendrianLift_fst, legendrianLift_snd_fst,
      legendrianLift_snd_snd, dualX_apply, dualY_apply]
  refine ⟨hlift, ?_⟩
  rw [← dualCurve_eq_proj_legendre_lift, hlift, legendreTransformJ1_involutive,
    legendrianLift_fst, legendrianLift_snd_fst, planarCurve_def]

/-! ### Graph Inflection Corollary and Sine Dual Curve -/

/-- Signed curvature of the graph `x ↦ (x, f x)` of a `C²` function `f`. -/
theorem planarSignedCurvature_graph {f : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiffAt ℝ 2 f x₀) :
    EuclideanGeometry.planarSignedCurvature (planarCurve id f) x₀ =
      iteratedDeriv 2 f x₀ / (1 + deriv f x₀ ^ 2) ^ (3 / 2 : ℝ) := by
  have hdf : DifferentiableAt ℝ f x₀ := hf.differentiableAt (by norm_num)
  have hdf' : DifferentiableAt ℝ (deriv f) x₀ :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [planarSignedCurvature_planarCurve differentiableAt_id hdf
    (by rw [deriv_id']; exact differentiableAt_const 1) hdf']
  have h2 : iteratedDeriv 2 f x₀ = deriv (deriv f) x₀ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [deriv_id, show deriv (deriv (id : ℝ → ℝ)) x₀ = 0 by rw [deriv_id']; simp, h2]
  congr 1 <;> [ring; (congr 1; ring)]

/-- For a `C²` function `f`, the dual curve of its graph `y = f(x)` is regular at `x₀` if and
only if `f''(x₀) ≠ 0`. -/
theorem dualCurve_graph_isRegularAt_iff {f : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiffAt ℝ 2 f x₀) :
    IsRegularAt (dualCurve id f) x₀ ↔ iteratedDeriv 2 f x₀ ≠ 0 := by
  have hden_ne : (1 + deriv f x₀ ^ 2) ^ (3 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [dualCurve_isRegularAt_iff_curvature_ne_zero contDiff_id.contDiffAt hf
    (by simp : deriv (id : ℝ → ℝ) x₀ ≠ 0), planarSignedCurvature_graph hf,
    div_ne_zero_iff, and_iff_left hden_ne]

/-- At any simple inflection point `x₀` of a `C³` function `f` (`f''(x₀) = 0`, `f'''(x₀) ≠ 0`),
the dual curve of the graph `y = f(x)` has a semicubic cusp in tangent-aligned coordinates. -/
theorem dualCurve_graph_semicubicCusp_of_simpleInflection {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ 3 f x₀) (hf2 : iteratedDeriv 2 f x₀ = 0)
    (hf3 : iteratedDeriv 3 f x₀ ≠ 0) :
    IsSemicubicCuspAt
      (fun t ↦ dualCenteredShear x₀ (dualX id f x₀) (dualY id f x₀) (dualCurve id f t)) x₀ := by
  have hf_c2 : ContDiffAt ℝ 2 f x₀ := hf.of_le (by norm_num)
  have hκ0 : EuclideanGeometry.planarSignedCurvature (planarCurve id f) x₀ = 0 := by
    rw [planarSignedCurvature_graph hf_c2, hf2, zero_div]
  have hκ_ev : EuclideanGeometry.planarSignedCurvature (planarCurve id f) =ᶠ[𝓝 x₀]
      fun x ↦ iteratedDeriv 2 f x / (1 + deriv f x ^ 2) ^ (3 / 2 : ℝ) :=
    (hf_c2.eventually (by norm_num)).mono fun x hx ↦ planarSignedCurvature_graph hx
  have hdf' : DifferentiableAt ℝ (deriv f) x₀ :=
    (hf_c2.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd_f2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x₀) x₀ := by
    have h2 : iteratedDeriv 2 f = deriv (deriv f) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have h3 : iteratedDeriv 3 f x₀ = deriv (deriv (deriv f)) x₀ := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, h2]
    rw [h2, h3]
    exact (((hf.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
      (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hden_pos : 0 < 1 + deriv f x₀ ^ 2 := by positivity
  have hden_diff : DifferentiableAt ℝ (fun x ↦ (1 + deriv f x ^ 2) ^ (3 / 2 : ℝ)) x₀ :=
    ((differentiableAt_const 1).add (hdf'.pow 2)).rpow_const (Or.inl hden_pos.ne')
  have hden_ne : (1 + deriv f x₀ ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hden_pos _).ne'
  have hκ' : deriv (EuclideanGeometry.planarSignedCurvature (planarCurve id f)) x₀ ≠ 0 := by
    have hdiv := (hd_f2.div hden_diff.hasDerivAt hden_ne).congr_of_eventuallyEq hκ_ev
    rw [hdiv.deriv, hf2, zero_mul, sub_zero]
    exact div_ne_zero (mul_ne_zero hf3 hden_ne) (pow_ne_zero 2 hden_ne)
  simpa using (dualCurve_semicubicCusp_of_curvature_zero contDiff_id.contDiffAt hf
    (by simp : deriv (id : ℝ → ℝ) x₀ ≠ 0) hκ0 hκ').2

/-- Explicit parametrization `(cos t, t cos t - sin t)` of the curve dual to `y = sin x`. -/
theorem dualCurve_sin_apply (t : ℝ) :
    dualCurve id Real.sin t = !₂[Real.cos t, t * Real.cos t - Real.sin t] := by
  rw [dualCurve_apply, dualX_apply, dualY_apply, Real.deriv_sin, deriv_id, div_one, id_eq]

private lemma iteratedDeriv_two_sin : iteratedDeriv 2 Real.sin = -Real.sin := by
  ext t
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin,
    Real.deriv_cos]
  rfl

private lemma iteratedDeriv_three_sin : iteratedDeriv 3 Real.sin = -Real.cos := by
  ext t
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_two_sin,
    deriv.neg, Real.deriv_sin, Pi.neg_apply]

/-- The dual curve of `y = sin x` is regular at `t` if and only if `t` is not an integer multiple
of `π`. -/
theorem dualCurve_sin_isRegularAt_iff (t : ℝ) :
    IsRegularAt (dualCurve id Real.sin) t ↔ ∀ k : ℤ, t ≠ k * Real.pi := by
  rw [dualCurve_graph_isRegularAt_iff Real.contDiff_sin.contDiffAt, iteratedDeriv_two_sin,
    Pi.neg_apply, neg_ne_zero, ne_eq, Real.sin_eq_zero_iff]
  push Not
  exact ⟨fun h k hk ↦ h k hk.symm, fun h k hk ↦ h k hk.symm⟩

/-- At every integer multiple `k * π`, the dual curve of `y = sin x` has a semicubic cusp in
tangent-aligned coordinates. -/
theorem dualCurve_sin_semicubicCusp_int_mul_pi (k : ℤ) :
    IsSemicubicCuspAt
      (fun t ↦ dualCenteredShear (k * Real.pi) (dualX id Real.sin (k * Real.pi))
        (dualY id Real.sin (k * Real.pi)) (dualCurve id Real.sin t))
      (k * Real.pi) := by
  refine dualCurve_graph_semicubicCusp_of_simpleInflection Real.contDiff_sin.contDiffAt ?_ ?_
  · rw [iteratedDeriv_two_sin, Pi.neg_apply, Real.sin_int_mul_pi, neg_zero]
  · rw [iteratedDeriv_three_sin, Pi.neg_apply, Real.cos_int_mul_pi, neg_ne_zero]
    exact zpow_ne_zero k (by norm_num)

/-! ### Projective Dual Curve and Conic Section Duality -/

/-- First projective dual coordinate `X̄(t) = X(t) / Y(t)`. -/
def projectiveDualX (φ ψ : ℝ → ℝ) (t : ℝ) : ℝ := dualX φ ψ t / dualY φ ψ t

/-- Unapplied coordinate formula for `projectiveDualX`. -/
theorem projectiveDualX_def (φ ψ : ℝ → ℝ) :
    projectiveDualX φ ψ = fun t ↦ dualX φ ψ t / dualY φ ψ t := by rfl

/-- Evaluation of `projectiveDualX` at parameter `t`. -/
@[simp, grind =]
theorem projectiveDualX_apply (φ ψ : ℝ → ℝ) (t : ℝ) :
    projectiveDualX φ ψ t = dualX φ ψ t / dualY φ ψ t := by rfl

/-- Second projective dual coordinate `Ȳ(t) = 1 / Y(t)`. -/
def projectiveDualY (φ ψ : ℝ → ℝ) (t : ℝ) : ℝ := 1 / dualY φ ψ t

/-- Unapplied coordinate formula for `projectiveDualY`. -/
theorem projectiveDualY_def (φ ψ : ℝ → ℝ) :
    projectiveDualY φ ψ = fun t ↦ 1 / dualY φ ψ t := by rfl

/-- Evaluation of `projectiveDualY` at parameter `t`. -/
@[simp, grind =]
theorem projectiveDualY_apply (φ ψ : ℝ → ℝ) (t : ℝ) :
    projectiveDualY φ ψ t = 1 / dualY φ ψ t := by rfl

/-- Projective dual planar curve `t ↦ (X̄(t), Ȳ(t))` used in algebraic geometry. -/
def projectiveDualCurve (φ ψ : ℝ → ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  planarCurve (projectiveDualX φ ψ) (projectiveDualY φ ψ)

/-- Unapplied definition of `projectiveDualCurve`. -/
theorem projectiveDualCurve_def (φ ψ : ℝ → ℝ) :
    projectiveDualCurve φ ψ = planarCurve (projectiveDualX φ ψ) (projectiveDualY φ ψ) := by rfl

/-- First coordinate of `projectiveDualCurve φ ψ t`. -/
@[simp, grind =]
theorem projectiveDualCurve_apply_zero (φ ψ : ℝ → ℝ) (t : ℝ) :
    projectiveDualCurve φ ψ t 0 = projectiveDualX φ ψ t := by
  rw [projectiveDualCurve_def, planarCurve_apply_zero]

/-- Second coordinate of `projectiveDualCurve φ ψ t`. -/
@[simp, grind =]
theorem projectiveDualCurve_apply_one (φ ψ : ℝ → ℝ) (t : ℝ) :
    projectiveDualCurve φ ψ t 1 = projectiveDualY φ ψ t := by
  rw [projectiveDualCurve_def, planarCurve_apply_one]

/-- Projective dual slope formula `P̄ = dȲ / dX̄ = φ(t) / ψ(t)`. -/
theorem projectiveDual_slope_eq {φ ψ : ℝ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 φ t) (hψ : ContDiffAt ℝ 2 ψ t) (hφ' : deriv φ t ≠ 0)
    (hY : dualY φ ψ t ≠ 0) (hX' : deriv (dualX φ ψ) t ≠ 0) (hψ0 : ψ t ≠ 0) :
    deriv (projectiveDualY φ ψ) t / deriv (projectiveDualX φ ψ) t = φ t / ψ t := by
  have hdX : HasDerivAt (dualX φ ψ) (deriv (dualX φ ψ) t) t :=
    (differentiableAt_dualX_of_contDiffAt hφ hψ hφ').hasDerivAt
  have hdY : HasDerivAt (dualY φ ψ) (φ t * deriv (dualX φ ψ) t) t := by
    rw [← deriv_dualY_eq hφ hψ hφ']
    have hdY_diff : DifferentiableAt ℝ (dualY φ ψ) t := by
      rw [funext (dualY_eq_mul_dualX_sub φ ψ)]
      exact ((hφ.differentiableAt (by norm_num)).mul hdX.differentiableAt).sub
        (hψ.differentiableAt (by norm_num))
    exact hdY_diff.hasDerivAt
  have hdXbar_hd : HasDerivAt (projectiveDualX φ ψ)
      ((deriv (dualX φ ψ) t * dualY φ ψ t - dualX φ ψ t * (φ t * deriv (dualX φ ψ) t)) /
        dualY φ ψ t ^ 2) t := hdX.div hdY hY
  have hdYbar_hd : HasDerivAt (projectiveDualY φ ψ)
      ((0 * dualY φ ψ t - 1 * (φ t * deriv (dualX φ ψ) t)) / dualY φ ψ t ^ 2) t :=
    (hasDerivAt_const t (1 : ℝ)).div hdY hY
  have hdXbar : deriv (projectiveDualX φ ψ) t =
      -ψ t * deriv (dualX φ ψ) t / dualY φ ψ t ^ 2 := by
    rw [hdXbar_hd.deriv, dualY_eq_mul_dualX_sub]; ring
  have hdYbar : deriv (projectiveDualY φ ψ) t =
      -φ t * deriv (dualX φ ψ) t / dualY φ ψ t ^ 2 := by rw [hdYbar_hd.deriv]; ring
  rw [hdYbar, hdXbar]; field_simp [hY, hX', hψ0]

/-- For the ellipse `(φ(t), ψ(t)) = (a cos t, b sin t)`, the primal curve satisfies
`(x / a)² + (y / b)² = 1` while its Legendre dual satisfies the hyperbola equation
`Y² - (a X)² = b²`. -/
theorem dualCurve_ellipse_hyperbola {a b t : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hsin : Real.sin t ≠ 0) :
    ((a * Real.cos t) / a) ^ 2 + ((b * Real.sin t) / b) ^ 2 = 1 ∧
      (dualY (fun s ↦ a * Real.cos s) (fun s ↦ b * Real.sin s) t) ^ 2 -
          (a * dualX (fun s ↦ a * Real.cos s) (fun s ↦ b * Real.sin s) t) ^ 2 = b ^ 2 := by
  have hdφ : deriv (fun s : ℝ ↦ a * Real.cos s) t = -(a * Real.sin t) := by
    rw [((Real.hasDerivAt_cos t).const_mul a).deriv]; ring
  have hdψ : deriv (fun s : ℝ ↦ b * Real.sin s) t = b * Real.cos t :=
    ((Real.hasDerivAt_sin t).const_mul b).deriv
  have hcs : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.cos_sq_add_sin_sq t]
  refine ⟨?_, ?_⟩
  · rw [mul_div_cancel_left₀ _ ha, mul_div_cancel_left₀ _ hb]; exact Real.cos_sq_add_sin_sq t
  · rw [dualY_apply, dualX_apply, hdφ, hdψ]; field_simp [ha, hsin]; rw [hcs]; ring

/-- For the ellipse `(φ(t), ψ(t)) = (a cos t, b sin t)`, the projective dual coordinates satisfy
the dual ellipse equation `(a X̄)² + (b Ȳ)² = 1`. -/
theorem projectiveDualCurve_ellipse {a b t : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hsin : Real.sin t ≠ 0) :
    (a * projectiveDualX (fun s ↦ a * Real.cos s) (fun s ↦ b * Real.sin s) t) ^ 2 +
        (b * projectiveDualY (fun s ↦ a * Real.cos s) (fun s ↦ b * Real.sin s) t) ^ 2 = 1 := by
  set φ : ℝ → ℝ := fun s ↦ a * Real.cos s
  set ψ : ℝ → ℝ := fun s ↦ b * Real.sin s
  have hhyp := (dualCurve_ellipse_hyperbola ha hb hsin).2
  have hdφ : deriv φ t = -(a * Real.sin t) := by
    rw [((Real.hasDerivAt_cos t).const_mul a).deriv]; ring
  have hdψ : deriv ψ t = b * Real.cos t := ((Real.hasDerivAt_sin t).const_mul b).deriv
  have hcs : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.cos_sq_add_sin_sq t]
  have hY_eq : dualY φ ψ t = -b / Real.sin t := by
    rw [dualY_apply, hdφ, hdψ]; dsimp [φ, ψ]; field_simp [ha, hsin]; rw [hcs]; ring
  have hY_ne : dualY φ ψ t ≠ 0 := by rw [hY_eq]; exact div_ne_zero (neg_ne_zero.mpr hb) hsin
  rw [projectiveDualX_apply, projectiveDualY_apply]; field_simp [hY_ne]; linarith

private lemma dualX_ellipse (a b t : ℝ) :
    dualX (fun s ↦ a * Real.cos s) (fun s ↦ b * Real.sin s) t =
      -(b * Real.cos t) / (a * Real.sin t) := by
  have hdφ : deriv (fun s : ℝ ↦ a * Real.cos s) t = -(a * Real.sin t) := by
    rw [((Real.hasDerivAt_cos t).const_mul a).deriv]; ring
  have hdψ : deriv (fun s : ℝ ↦ b * Real.sin s) t = b * Real.cos t :=
    ((Real.hasDerivAt_sin t).const_mul b).deriv
  rw [dualX_apply, hdψ, hdφ, div_neg, neg_div]

private lemma dualY_ellipse {a b t : ℝ} (ha : a ≠ 0) (hsin : Real.sin t ≠ 0) :
    dualY (fun s ↦ a * Real.cos s) (fun s ↦ b * Real.sin s) t = -b / Real.sin t := by
  have hdφ : deriv (fun s : ℝ ↦ a * Real.cos s) t = -(a * Real.sin t) := by
    rw [((Real.hasDerivAt_cos t).const_mul a).deriv]; ring
  have hdψ : deriv (fun s : ℝ ↦ b * Real.sin s) t = b * Real.cos t :=
    ((Real.hasDerivAt_sin t).const_mul b).deriv
  have hcs : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.cos_sq_add_sin_sq t]
  rw [dualY_apply, hdφ, hdψ]
  field_simp [ha, hsin]
  rw [hcs]
  ring

private lemma exists_angle_of_sq_add_sq_eq_one {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ t : ℝ, Real.cos t = c ∧ Real.sin t = s := by
  have hc1 : c ≤ 1 := by_contra fun h ↦ by have : 1 < c := not_le.mp h; nlinarith [sq_nonneg s]
  have hcm1 : -1 ≤ c := by_contra fun h ↦ by have : c < -1 := not_le.mp h; nlinarith [sq_nonneg s]
  have hsqrt : √(1 - c ^ 2) = |s| := by
    rw [show (1 : ℝ) - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hs : 0 ≤ s
  · refine ⟨Real.arccos c, Real.cos_arccos hcm1 hc1, ?_⟩
    rw [Real.sin_arccos, hsqrt, abs_of_nonneg hs]
  · refine ⟨-Real.arccos c, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hcm1 hc1]
    · rw [Real.sin_neg, Real.sin_arccos, hsqrt, abs_of_neg (not_le.mp hs), neg_neg]

/-- Full locus characterization of Example 4 in `(X, Y)` coordinates: the Legendre dual curve
of the ellipse `(a cos t, b sin t)` over `{t | Real.sin t ≠ 0}` equals the hyperbola
`Y² - (a X)² = b²`. -/
theorem dualCurve_ellipse_image {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    dualCurve (fun s ↦ a * Real.cos s) (fun s ↦ b * Real.sin s) '' {t : ℝ | Real.sin t ≠ 0} =
      {q : EuclideanSpace ℝ (Fin 2) | q 1 ^ 2 - (a * q 0) ^ 2 = b ^ 2} := by
  ext q
  refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨t, ht, rfl⟩
    simpa [dualCurve_apply_zero, dualCurve_apply_one] using
      (dualCurve_ellipse_hyperbola ha hb ht).2
  · have hq1_sq : 0 < q 1 ^ 2 := by
      have hq' : q 1 ^ 2 - (a * q 0) ^ 2 = b ^ 2 := hq
      nlinarith [sq_pos_of_ne_zero hb, sq_nonneg (a * q 0)]
    have hq1_ne : q 1 ≠ 0 := fun h ↦ by rw [h] at hq1_sq; norm_num at hq1_sq
    have hcs : (a * q 0 / q 1) ^ 2 + (-b / q 1) ^ 2 = 1 := by
      have hq' : q 1 ^ 2 - (a * q 0) ^ 2 = b ^ 2 := hq
      field_simp [hq1_ne]
      linarith
    obtain ⟨t, hcos, hsin⟩ := exists_angle_of_sq_add_sq_eq_one hcs
    have hsin_ne : Real.sin t ≠ 0 := by
      rw [hsin]
      exact div_ne_zero (neg_ne_zero.mpr hb) hq1_ne
    refine ⟨t, hsin_ne, ?_⟩
    have h0 : dualCurve (fun s ↦ a * Real.cos s) (fun s ↦ b * Real.sin s) t 0 = q 0 := by
      rw [dualCurve_apply_zero, dualX_ellipse]
      field_simp [ha, hsin_ne]
      rw [hcos, hsin]
      field_simp [hq1_ne]
    have h1 : dualCurve (fun s ↦ a * Real.cos s) (fun s ↦ b * Real.sin s) t 1 = q 1 := by
      rw [dualCurve_apply_one, dualY_ellipse ha hsin_ne]
      field_simp [hsin_ne]
      rw [hsin]
      field_simp [hq1_ne]
    ext i
    fin_cases i
    · exact h0
    · exact h1

/-- Full locus characterization of Example 4 in projective `(X̄, Ȳ)` coordinates: the projective
dual curve of `(a cos t, b sin t)` over `{t | Real.sin t ≠ 0}` equals the dual ellipse
`(a X̄)² + (b Ȳ)² = 1` away from `Ȳ = 0`. -/
theorem projectiveDualCurve_ellipse_image {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    projectiveDualCurve (fun s ↦ a * Real.cos s) (fun s ↦ b * Real.sin s) ''
        {t : ℝ | Real.sin t ≠ 0} =
      {q : EuclideanSpace ℝ (Fin 2) | (a * q 0) ^ 2 + (b * q 1) ^ 2 = 1 ∧ q 1 ≠ 0} := by
  ext q
  refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [projectiveDualCurve_apply_zero, projectiveDualCurve_apply_one] using
        projectiveDualCurve_ellipse ha hb ht
    · rw [projectiveDualCurve_apply_one, projectiveDualY_apply, dualY_ellipse ha ht]
      exact one_div_ne_zero (div_ne_zero (neg_ne_zero.mpr hb) ht)
  · obtain ⟨hq_eq, hq1_ne⟩ := hq
    have hcs : (a * q 0) ^ 2 + (-(b * q 1)) ^ 2 = 1 := by
      simpa [neg_sq] using hq_eq
    obtain ⟨t, hcos, hsin⟩ := exists_angle_of_sq_add_sq_eq_one hcs
    have hsin_ne : Real.sin t ≠ 0 := by
      rw [hsin]
      exact neg_ne_zero.mpr (mul_ne_zero hb hq1_ne)
    refine ⟨t, hsin_ne, ?_⟩
    have hY_eq : dualY (fun s ↦ a * Real.cos s) (fun s ↦ b * Real.sin s) t = -b / Real.sin t :=
      dualY_ellipse ha hsin_ne
    have hX_eq : dualX (fun s ↦ a * Real.cos s) (fun s ↦ b * Real.sin s) t =
        -(b * Real.cos t) / (a * Real.sin t) :=
      dualX_ellipse a b t
    have h0 :
        projectiveDualCurve (fun s ↦ a * Real.cos s) (fun s ↦ b * Real.sin s) t 0 = q 0 := by
      rw [projectiveDualCurve_apply_zero, projectiveDualX_apply, hX_eq, hY_eq, hcos]
      field_simp [ha, hb, hsin_ne]
    have h1 :
        projectiveDualCurve (fun s ↦ a * Real.cos s) (fun s ↦ b * Real.sin s) t 1 = q 1 := by
      rw [projectiveDualCurve_apply_one, projectiveDualY_apply, hY_eq]
      field_simp [hb, hsin_ne]
      rw [hsin]
      ring
    ext i
    fin_cases i
    · exact h0
    · exact h1

end Papers.arxiv_2512_22943

end
