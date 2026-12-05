module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutaro Kabata, Shigeki Matsutani, Yuta
   Ogata, "Visualization of curvature on curve and surface by tangential angle parametrization",
   arXiv:2508.13708, https://arxiv.org/abs/2508.13708. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2508_13708.TangentialAngle

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Surfaces of Revolution under Tangential-Angle Parametrization

Formalization of the surface-of-revolution theory from Section 3 of Yutaro Kabata, Shigeki
Matsutani, and Yuta Ogata, "Visualization of curvature on curve and surface by tangential angle
parametrization" (`arXiv:2508.13708`), together with explicit counterexamples for source
discrepancies, proved under standard Lean axioms:

- `surfaceOfRevolution`: surface `f(t, u) = (γ₁(t) cos u, γ₁(t) sin u, γ₂(t))` in `ℝ³`.
- First and second fundamental forms (`firstFundFormE`, `firstFundFormF`, `firstFundFormG`,
  `secondFundFormL`, `secondFundFormM`, `secondFundFormN`) and unit normal
  `surfaceOfRevolutionNormal`.
- Principal curvatures `principalCurvature₁` (`= κ(t)`) and `principalCurvature₂`
  (`= γ₂'(t) / (γ₁(t) * ‖γ'(t)‖)`), Gaussian curvature `gaussianCurvature`, and Weingarten
  equations (`hasDerivAt_surfaceOfRevolutionNormal_fst`,
  `hasDerivAt_surfaceOfRevolutionNormal_snd`).
- Parabolic points (`IsParabolicPoint`), ridge points (`IsRidgePoint`), and the inflection/vertex
  correspondences (`fact_inflection_parabolic`, `fact_vertex_ridge`).
- Tangential-angle surface parametrization `surfaceOfRevolutionAngle`, its regularity
  (`normalCross_surfaceOfRevolutionAngle_ne_zero`, `firstFundForm_posDef_surfaceOfRevolutionAngle`),
  and the main surface derivative identity (`deriv_norm_sq_deriv_theta_surfaceOfRevolution`).
- General parametric surface and `TauCeti.shapeOperator` bridges (`surfaceOfRevolutionMap`,
  `firstFundForm_surfaceOfRevolutionMap`, `unitNormal_surfaceOfRevolutionMap`,
  `secondFundFormMat_surfaceOfRevolutionMap`, `weingartenMatrix_surfaceOfRevolutionMap`,
  `toMatrix_shapeOperator_surfaceOfRevolutionMap`, `gaussCurvature_surfaceOfRevolutionMap`,
  `meanCurvature_surfaceOfRevolutionMap`).
- Explicit counterexamples (`erratum_lemma24_constant_neg_one`,
  `erratum_example27_cardano_formula_curvature`, `erratum_section3_cylinder_principalCurvature2`).
-/

@[expose] public section

namespace Papers.arxiv_2508_13708

open Real Set
open scoped Topology RealInnerProductSpace EuclideanSpace

section SurfaceHelpers

private lemma inner_fin3 (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]
  ring

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

private lemma planarCross_fin2 (v w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarCross v w = v 0 * w 1 - v 1 * w 0 := by
  rw [EuclideanGeometry.planarCross_eq_inner_rot90, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

private lemma hasDerivAt_fin3_toLp {f₀ f₁ f₂ : ℝ → ℝ} {f₀' f₁' f₂' t : ℝ}
    (h₀ : HasDerivAt f₀ f₀' t) (h₁ : HasDerivAt f₁ f₁' t) (h₂ : HasDerivAt f₂ f₂' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![f₀', f₁', f₂']) t := by
  set e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  set e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  set e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hfun : (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 3))) =
      fun s ↦ f₀ s • e₀ + (f₁ s • e₁ + f₂ s • e₂) := by
    ext s i; fin_cases i <;> simp [e₀, e₁, e₂]
  have hval : (WithLp.toLp 2 ![f₀', f₁', f₂'] : EuclideanSpace ℝ (Fin 3)) =
      f₀' • e₀ + (f₁' • e₁ + f₂' • e₂) := by
    ext i; fin_cases i <;> simp [e₀, e₁, e₂]
  rw [hfun, hval]
  exact (h₀.smul_const e₀).add ((h₁.smul_const e₁).add (h₂.smul_const e₂))

private lemma hasDerivAt_fin2_toLp {f₀ f₁ : ℝ → ℝ} {f₀' f₁' t : ℝ}
    (h₀ : HasDerivAt f₀ f₀' t) (h₁ : HasDerivAt f₁ f₁' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![f₀', f₁']) t := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hfun : (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ f₀ s • e₀ + f₁ s • e₁ := by
    ext s i; fin_cases i <;> simp [e₀, e₁]
  have hval : (WithLp.toLp 2 ![f₀', f₁'] : EuclideanSpace ℝ (Fin 2)) = f₀' • e₀ + f₁' • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁]
  rw [hfun, hval]
  exact (h₀.smul_const e₀).add (h₁.smul_const e₁)

private lemma hasDerivAt_coord_fin2 {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (i : Fin 2) :
    HasDerivAt (fun s ↦ γ s i) (deriv γ t i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt

end SurfaceHelpers

/-! ### Section 1: Surface of Revolution and Fundamental Forms -/

section FundamentalForms

/-- The surface of revolution `f(t, u) = (γ₁(t) cos u, γ₁(t) sin u, γ₂(t))` in `ℝ³`
generated by a planar profile curve `γ : ℝ → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def surfaceOfRevolution (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![γ t 0 * Real.cos u, γ t 0 * Real.sin u, γ t 1]

/-- Definitional unfolding of `surfaceOfRevolution`. -/
theorem surfaceOfRevolution_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    surfaceOfRevolution γ t u =
      WithLp.toLp 2 ![γ t 0 * Real.cos u, γ t 0 * Real.sin u, γ t 1] := rfl

/-- Coordinate evaluation of `surfaceOfRevolution`. -/
@[simp, grind =]
theorem surfaceOfRevolution_apply (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) (i : Fin 3) :
    surfaceOfRevolution γ t u i =
      ![γ t 0 * Real.cos u, γ t 0 * Real.sin u, γ t 1] i := rfl

/-- First partial derivative `∂f/∂t` of `surfaceOfRevolution γ`. -/
noncomputable def surfaceOfRevolutionDt (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![deriv γ t 0 * Real.cos u, deriv γ t 0 * Real.sin u, deriv γ t 1]

/-- Definitional unfolding of `surfaceOfRevolutionDt`. -/
theorem surfaceOfRevolutionDt_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    surfaceOfRevolutionDt γ t u =
      WithLp.toLp 2 ![deriv γ t 0 * Real.cos u, deriv γ t 0 * Real.sin u, deriv γ t 1] := rfl

/-- First partial derivative `∂f/∂u` of `surfaceOfRevolution γ`. -/
noncomputable def surfaceOfRevolutionDu (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(γ t 0 * Real.sin u), γ t 0 * Real.cos u, 0]

/-- Definitional unfolding of `surfaceOfRevolutionDu`. -/
theorem surfaceOfRevolutionDu_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    surfaceOfRevolutionDu γ t u =
      WithLp.toLp 2 ![-(γ t 0 * Real.sin u), γ t 0 * Real.cos u, 0] := rfl

/-- Second partial derivative `∂²f/∂t²` of `surfaceOfRevolution γ`. -/
noncomputable def surfaceOfRevolutionDtt (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![deriv (deriv γ) t 0 * Real.cos u, deriv (deriv γ) t 0 * Real.sin u, deriv (deriv γ) t 1]

/-- Definitional unfolding of `surfaceOfRevolutionDtt`. -/
theorem surfaceOfRevolutionDtt_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    surfaceOfRevolutionDtt γ t u =
      WithLp.toLp 2
        ![deriv (deriv γ) t 0 * Real.cos u, deriv (deriv γ) t 0 * Real.sin u,
          deriv (deriv γ) t 1] := rfl

/-- Mixed second partial derivative `∂²f/∂t∂u` of `surfaceOfRevolution γ`. -/
noncomputable def surfaceOfRevolutionDtu (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(deriv γ t 0 * Real.sin u), deriv γ t 0 * Real.cos u, 0]

/-- Definitional unfolding of `surfaceOfRevolutionDtu`. -/
theorem surfaceOfRevolutionDtu_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    surfaceOfRevolutionDtu γ t u =
      WithLp.toLp 2 ![-(deriv γ t 0 * Real.sin u), deriv γ t 0 * Real.cos u, 0] := rfl

/-- Second partial derivative `∂²f/∂u²` of `surfaceOfRevolution γ`. -/
noncomputable def surfaceOfRevolutionDuu (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(γ t 0 * Real.cos u), -(γ t 0 * Real.sin u), 0]

/-- Definitional unfolding of `surfaceOfRevolutionDuu`. -/
theorem surfaceOfRevolutionDuu_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    surfaceOfRevolutionDuu γ t u =
      WithLp.toLp 2 ![-(γ t 0 * Real.cos u), -(γ t 0 * Real.sin u), 0] := rfl

/-- Differentiability of `s ↦ surfaceOfRevolution γ s u` with derivative `surfaceOfRevolutionDt`. -/
theorem hasDerivAt_surfaceOfRevolution_fst {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t u : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    HasDerivAt (fun s ↦ surfaceOfRevolution γ s u) (surfaceOfRevolutionDt γ t u) t :=
  hasDerivAt_fin3_toLp ((hasDerivAt_coord_fin2 hγ 0).mul_const (Real.cos u))
    ((hasDerivAt_coord_fin2 hγ 0).mul_const (Real.sin u)) (hasDerivAt_coord_fin2 hγ 1)

/-- Differentiability of `v ↦ surfaceOfRevolution γ t v` with derivative `surfaceOfRevolutionDu`. -/
theorem hasDerivAt_surfaceOfRevolution_snd (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    HasDerivAt (fun v ↦ surfaceOfRevolution γ t v) (surfaceOfRevolutionDu γ t u) u := by
  refine hasDerivAt_fin3_toLp ?_ ?_ (hasDerivAt_const u (γ t 1))
  · simpa [mul_neg] using (Real.hasDerivAt_cos u).const_mul (γ t 0)
  · exact (Real.hasDerivAt_sin u).const_mul (γ t 0)

/-- Differentiability of `s ↦ surfaceOfRevolutionDt γ s u` with derivative
`surfaceOfRevolutionDtt`. -/
theorem hasDerivAt_surfaceOfRevolutionDt_fst {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t u : ℝ}
    (hγ2 : ContDiffAt ℝ 2 γ t) :
    HasDerivAt (fun s ↦ surfaceOfRevolutionDt γ s u) (surfaceOfRevolutionDtt γ t u) t := by
  have hd : DifferentiableAt ℝ (deriv γ) t :=
    (hγ2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact hasDerivAt_fin3_toLp ((hasDerivAt_coord_fin2 hd 0).mul_const (Real.cos u))
    ((hasDerivAt_coord_fin2 hd 0).mul_const (Real.sin u)) (hasDerivAt_coord_fin2 hd 1)

/-- Differentiability of `v ↦ surfaceOfRevolutionDt γ t v` with derivative
`surfaceOfRevolutionDtu`. -/
theorem hasDerivAt_surfaceOfRevolutionDt_snd (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    HasDerivAt (fun v ↦ surfaceOfRevolutionDt γ t v) (surfaceOfRevolutionDtu γ t u) u := by
  refine hasDerivAt_fin3_toLp ?_ ?_ (hasDerivAt_const u (deriv γ t 1))
  · simpa [mul_neg] using (Real.hasDerivAt_cos u).const_mul (deriv γ t 0)
  · exact (Real.hasDerivAt_sin u).const_mul (deriv γ t 0)

/-- Differentiability of `v ↦ surfaceOfRevolutionDu γ t v` with derivative
`surfaceOfRevolutionDuu`. -/
theorem hasDerivAt_surfaceOfRevolutionDu_snd (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    HasDerivAt (fun v ↦ surfaceOfRevolutionDu γ t v) (surfaceOfRevolutionDuu γ t u) u := by
  refine hasDerivAt_fin3_toLp ?_ ?_ (hasDerivAt_const u 0)
  · simpa [neg_mul] using (Real.hasDerivAt_sin u).const_mul (-(γ t 0))
  · simpa [mul_neg] using (Real.hasDerivAt_cos u).const_mul (γ t 0)

/-- First fundamental form coefficient `E = ⟪∂f/∂t, ∂f/∂t⟫`. -/
noncomputable def firstFundFormE (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) : ℝ :=
  ⟪surfaceOfRevolutionDt γ t u, surfaceOfRevolutionDt γ t u⟫

/-- Definitional unfolding of `firstFundFormE`. -/
theorem firstFundFormE_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    firstFundFormE γ t u = ⟪surfaceOfRevolutionDt γ t u, surfaceOfRevolutionDt γ t u⟫ := rfl

/-- First fundamental form coefficient `F = ⟪∂f/∂t, ∂f/∂u⟫`. -/
noncomputable def firstFundFormF (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) : ℝ :=
  ⟪surfaceOfRevolutionDt γ t u, surfaceOfRevolutionDu γ t u⟫

/-- Definitional unfolding of `firstFundFormF`. -/
theorem firstFundFormF_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    firstFundFormF γ t u = ⟪surfaceOfRevolutionDt γ t u, surfaceOfRevolutionDu γ t u⟫ := rfl

/-- First fundamental form coefficient `G = ⟪∂f/∂u, ∂f/∂u⟫`. -/
noncomputable def firstFundFormG (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) : ℝ :=
  ⟪surfaceOfRevolutionDu γ t u, surfaceOfRevolutionDu γ t u⟫

/-- Definitional unfolding of `firstFundFormG`. -/
theorem firstFundFormG_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    firstFundFormG γ t u = ⟪surfaceOfRevolutionDu γ t u, surfaceOfRevolutionDu γ t u⟫ := rfl

/-- `E(t, u) = ‖γ'(t)‖²`. -/
theorem firstFundFormE_eq (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    firstFundFormE γ t u = ‖deriv γ t‖ ^ 2 := by
  rw [firstFundFormE, inner_fin3, norm_sq_fin2]
  simp only [surfaceOfRevolutionDt, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  calc
    deriv γ t 0 * Real.cos u * (deriv γ t 0 * Real.cos u) +
        deriv γ t 0 * Real.sin u * (deriv γ t 0 * Real.sin u) +
        deriv γ t 1 * deriv γ t 1
      = (deriv γ t 0) ^ 2 * (Real.sin u ^ 2 + Real.cos u ^ 2) + (deriv γ t 1) ^ 2 := by ring
    _ = deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- `F(t, u) = 0`, showing `(t, u)` are orthogonal coordinates. -/
theorem firstFundFormF_eq (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    firstFundFormF γ t u = 0 := by
  rw [firstFundFormF, inner_fin3]
  simp [surfaceOfRevolutionDt, surfaceOfRevolutionDu]
  ring

/-- `G(t, u) = γ₁(t)²`. -/
theorem firstFundFormG_eq (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    firstFundFormG γ t u = (γ t 0) ^ 2 := by
  rw [firstFundFormG, inner_fin3]
  simp only [surfaceOfRevolutionDu, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  calc
    -(γ t 0 * Real.sin u) * -(γ t 0 * Real.sin u) +
        γ t 0 * Real.cos u * (γ t 0 * Real.cos u) + 0 * 0
      = (γ t 0) ^ 2 * (Real.sin u ^ 2 + Real.cos u ^ 2) := by ring
    _ = (γ t 0) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Unit normal vector `ν(t, u) = ‖γ'(t)‖⁻¹ • (-γ₂'(t) cos u, -γ₂'(t) sin u, γ₁'(t))` of the
surface of revolution `surfaceOfRevolution γ`. -/
noncomputable def surfaceOfRevolutionNormal (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  ‖deriv γ t‖⁻¹ •
    WithLp.toLp 2 ![-(deriv γ t 1 * Real.cos u), -(deriv γ t 1 * Real.sin u), deriv γ t 0]

/-- Definitional unfolding of `surfaceOfRevolutionNormal`. -/
theorem surfaceOfRevolutionNormal_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    surfaceOfRevolutionNormal γ t u =
      ‖deriv γ t‖⁻¹ •
        WithLp.toLp 2
          ![-(deriv γ t 1 * Real.cos u), -(deriv γ t 1 * Real.sin u), deriv γ t 0] := rfl

/-- When `γ'(t) ≠ 0`, `surfaceOfRevolutionNormal γ t u` has unit norm `1`. -/
theorem norm_surfaceOfRevolutionNormal {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t u : ℝ}
    (hreg : deriv γ t ≠ 0) :
    ‖surfaceOfRevolutionNormal γ t u‖ = 1 := by
  have hn : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hsq : ‖surfaceOfRevolutionNormal γ t u‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_fin3]
    simp only [surfaceOfRevolutionNormal, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hnorm2 : deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 = ‖deriv γ t‖ ^ 2 := (norm_sq_fin2 _).symm
    calc
      ‖deriv γ t‖⁻¹ * -(deriv γ t 1 * Real.cos u) *
            (‖deriv γ t‖⁻¹ * -(deriv γ t 1 * Real.cos u)) +
          ‖deriv γ t‖⁻¹ * -(deriv γ t 1 * Real.sin u) *
            (‖deriv γ t‖⁻¹ * -(deriv γ t 1 * Real.sin u)) +
          ‖deriv γ t‖⁻¹ * deriv γ t 0 * (‖deriv γ t‖⁻¹ * deriv γ t 0)
        = (‖deriv γ t‖⁻¹) ^ 2 *
            ((deriv γ t 1) ^ 2 * (Real.sin u ^ 2 + Real.cos u ^ 2) + (deriv γ t 0) ^ 2) := by ring
      _ = (‖deriv γ t‖⁻¹) ^ 2 * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) := by
          rw [Real.sin_sq_add_cos_sq, mul_one]; ring
      _ = (‖deriv γ t‖⁻¹) ^ 2 * ‖deriv γ t‖ ^ 2 := by rw [hnorm2]
      _ = 1 ^ 2 := by field_simp [hn]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- `surfaceOfRevolutionNormal` is orthogonal to `∂f/∂t`. -/
theorem inner_dt_surfaceOfRevolutionNormal (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    ⟪surfaceOfRevolutionDt γ t u, surfaceOfRevolutionNormal γ t u⟫ = 0 := by
  rw [inner_fin3]
  simp only [surfaceOfRevolutionDt, surfaceOfRevolutionNormal, PiLp.smul_apply, smul_eq_mul,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc
    deriv γ t 0 * Real.cos u * (‖deriv γ t‖⁻¹ * -(deriv γ t 1 * Real.cos u)) +
        deriv γ t 0 * Real.sin u * (‖deriv γ t‖⁻¹ * -(deriv γ t 1 * Real.sin u)) +
        deriv γ t 1 * (‖deriv γ t‖⁻¹ * deriv γ t 0)
      = ‖deriv γ t‖⁻¹ * deriv γ t 0 * deriv γ t 1 *
          (1 - (Real.sin u ^ 2 + Real.cos u ^ 2)) := by ring
    _ = 0 := by rw [Real.sin_sq_add_cos_sq, sub_self, mul_zero]

/-- `surfaceOfRevolutionNormal` is orthogonal to `∂f/∂u`. -/
theorem inner_du_surfaceOfRevolutionNormal (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    ⟪surfaceOfRevolutionDu γ t u, surfaceOfRevolutionNormal γ t u⟫ = 0 := by
  rw [inner_fin3]
  simp [surfaceOfRevolutionDu, surfaceOfRevolutionNormal]
  ring

/-- Second fundamental form coefficient `L = ⟪∂²f/∂t², ν⟫`. -/
noncomputable def secondFundFormL (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) : ℝ :=
  ⟪surfaceOfRevolutionDtt γ t u, surfaceOfRevolutionNormal γ t u⟫

/-- Definitional unfolding of `secondFundFormL`. -/
theorem secondFundFormL_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    secondFundFormL γ t u = ⟪surfaceOfRevolutionDtt γ t u, surfaceOfRevolutionNormal γ t u⟫ := rfl

/-- Second fundamental form coefficient `M = ⟪∂²f/∂t∂u, ν⟫`. -/
noncomputable def secondFundFormM (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) : ℝ :=
  ⟪surfaceOfRevolutionDtu γ t u, surfaceOfRevolutionNormal γ t u⟫

/-- Definitional unfolding of `secondFundFormM`. -/
theorem secondFundFormM_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    secondFundFormM γ t u = ⟪surfaceOfRevolutionDtu γ t u, surfaceOfRevolutionNormal γ t u⟫ := rfl

/-- Second fundamental form coefficient `N = ⟪∂²f/∂u², ν⟫`. -/
noncomputable def secondFundFormN (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) : ℝ :=
  ⟪surfaceOfRevolutionDuu γ t u, surfaceOfRevolutionNormal γ t u⟫

/-- Definitional unfolding of `secondFundFormN`. -/
theorem secondFundFormN_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    secondFundFormN γ t u = ⟪surfaceOfRevolutionDuu γ t u, surfaceOfRevolutionNormal γ t u⟫ := rfl

/-- `L(t, u) = κ(t) * ‖γ'(t)‖²`. -/
theorem secondFundFormL_eq {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t u : ℝ} (hreg : deriv γ t ≠ 0) :
    secondFundFormL γ t u = EuclideanGeometry.planarSignedCurvature γ t * ‖deriv γ t‖ ^ 2 := by
  have hn : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  rw [secondFundFormL, inner_fin3, EuclideanGeometry.planarSignedCurvature_def, planarCross_fin2]
  simp only [surfaceOfRevolutionDtt, surfaceOfRevolutionNormal, PiLp.smul_apply, smul_eq_mul,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc
    deriv (deriv γ) t 0 * Real.cos u * (‖deriv γ t‖⁻¹ * -(deriv γ t 1 * Real.cos u)) +
        deriv (deriv γ) t 0 * Real.sin u * (‖deriv γ t‖⁻¹ * -(deriv γ t 1 * Real.sin u)) +
        deriv (deriv γ) t 1 * (‖deriv γ t‖⁻¹ * deriv γ t 0)
      = ‖deriv γ t‖⁻¹ * (deriv γ t 0 * deriv (deriv γ) t 1 -
          deriv γ t 1 * deriv (deriv γ) t 0 * (Real.sin u ^ 2 + Real.cos u ^ 2)) := by ring
    _ = ‖deriv γ t‖⁻¹ * (deriv γ t 0 * deriv (deriv γ) t 1 -
          deriv γ t 1 * deriv (deriv γ) t 0) := by rw [Real.sin_sq_add_cos_sq, mul_one]
    _ = (deriv γ t 0 * deriv (deriv γ) t 1 - deriv γ t 1 * deriv (deriv γ) t 0) /
          ‖deriv γ t‖ ^ 3 * ‖deriv γ t‖ ^ 2 := by field_simp [hn]

/-- `M(t, u) = 0`, confirming `(t, u)` are curvature coordinates. -/
theorem secondFundFormM_eq (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    secondFundFormM γ t u = 0 := by
  rw [secondFundFormM, inner_fin3]
  simp [surfaceOfRevolutionDtu, surfaceOfRevolutionNormal]
  ring

/-- `N(t, u) = γ₁(t) * γ₂'(t) / ‖γ'(t)‖`. -/
theorem secondFundFormN_eq (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    secondFundFormN γ t u = γ t 0 * deriv γ t 1 / ‖deriv γ t‖ := by
  rw [secondFundFormN, inner_fin3]
  simp only [surfaceOfRevolutionDuu, surfaceOfRevolutionNormal, PiLp.smul_apply, smul_eq_mul,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc
    -(γ t 0 * Real.cos u) * (‖deriv γ t‖⁻¹ * -(deriv γ t 1 * Real.cos u)) +
        -(γ t 0 * Real.sin u) * (‖deriv γ t‖⁻¹ * -(deriv γ t 1 * Real.sin u)) +
        0 * (‖deriv γ t‖⁻¹ * deriv γ t 0)
      = ‖deriv γ t‖⁻¹ * (γ t 0 * deriv γ t 1) * (Real.sin u ^ 2 + Real.cos u ^ 2) := by ring
    _ = γ t 0 * deriv γ t 1 / ‖deriv γ t‖ := by
        rw [Real.sin_sq_add_cos_sq, mul_one, inv_mul_eq_div]

end FundamentalForms

/-! ### Section 2: Principal Curvatures, Gaussian Curvature, Parabolic & Ridge Points -/

section PrincipalCurvatures

/-- Principal curvature `κ₁ = L / E` along the profile (`t`-curve) of `surfaceOfRevolution γ`. -/
noncomputable def principalCurvature₁ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) : ℝ :=
  secondFundFormL γ t u / firstFundFormE γ t u

/-- Definitional unfolding of `principalCurvature₁`. -/
theorem principalCurvature₁_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    principalCurvature₁ γ t u = secondFundFormL γ t u / firstFundFormE γ t u := rfl

/-- Principal curvature `κ₂ = N / G` along the parallel circle (`u`-curve) of
`surfaceOfRevolution γ`. -/
noncomputable def principalCurvature₂ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) : ℝ :=
  secondFundFormN γ t u / firstFundFormG γ t u

/-- Definitional unfolding of `principalCurvature₂`. -/
theorem principalCurvature₂_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    principalCurvature₂ γ t u = secondFundFormN γ t u / firstFundFormG γ t u := rfl

/-- Gaussian curvature `K = κ₁ * κ₂` of `surfaceOfRevolution γ`. -/
noncomputable def gaussianCurvature (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) : ℝ :=
  principalCurvature₁ γ t u * principalCurvature₂ γ t u

/-- Definitional unfolding of `gaussianCurvature`. -/
theorem gaussianCurvature_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    gaussianCurvature γ t u = principalCurvature₁ γ t u * principalCurvature₂ γ t u := rfl

/-- Along the profile curve, `principalCurvature₁ γ t u` coincides with the planar signed
curvature `planarSignedCurvature γ t` whenever `γ'(t) ≠ 0`. -/
theorem principalCurvature₁_eq {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t u : ℝ}
    (hreg : deriv γ t ≠ 0) :
    principalCurvature₁ γ t u = EuclideanGeometry.planarSignedCurvature γ t := by
  have hn : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  rw [principalCurvature₁, secondFundFormL_eq hreg, firstFundFormE_eq]
  field_simp [hn]

/-- Along the parallel circle (`u`-curve), `principalCurvature₂ γ t u` equals
`γ₂'(t) / (γ₁(t) * ‖γ'(t)‖)` whenever `γ₁(t) ≠ 0` and `γ'(t) ≠ 0`. -/
theorem principalCurvature₂_eq {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t u : ℝ}
    (hγ0 : γ t 0 ≠ 0) (hreg : deriv γ t ≠ 0) :
    principalCurvature₂ γ t u = deriv γ t 1 / (γ t 0 * ‖deriv γ t‖) := by
  have hn : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  rw [principalCurvature₂, secondFundFormN_eq, firstFundFormG_eq]
  field_simp [hγ0, hn]

/-- For a unit-speed profile curve (`‖γ'(s)‖ = 1`), `principalCurvature₂ γ s u = γ₂'(s) / γ₁(s)`. -/
theorem principalCurvature₂_eq_of_unitSpeed {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s u : ℝ}
    (hγ0 : γ s 0 ≠ 0) (hunit : ‖deriv γ s‖ = 1) :
    principalCurvature₂ γ s u = deriv γ s 1 / γ s 0 := by
  have hreg : deriv γ s ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit]; exact one_ne_zero)
  rw [principalCurvature₂_eq hγ0 hreg, hunit, mul_one]

/-- Gaussian curvature formula `K(t, u) = κ(t) * γ₂'(t) / (γ₁(t) * ‖γ'(t)‖)`. -/
theorem gaussianCurvature_eq {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t u : ℝ}
    (hγ0 : γ t 0 ≠ 0) (hreg : deriv γ t ≠ 0) :
    gaussianCurvature γ t u =
      EuclideanGeometry.planarSignedCurvature γ t * (deriv γ t 1 / (γ t 0 * ‖deriv γ t‖)) := by
  rw [gaussianCurvature, principalCurvature₁_eq hreg, principalCurvature₂_eq hγ0 hreg]

/-- Weingarten equation along `t`: `∂ν/∂t = -κ₁ ∂f/∂t`. -/
theorem hasDerivAt_surfaceOfRevolutionNormal_fst {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t u : ℝ}
    (hγ2 : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    HasDerivAt (fun s ↦ surfaceOfRevolutionNormal γ s u)
      (-(principalCurvature₁ γ t u) • surfaceOfRevolutionDt γ t u) t := by
  have hN : HasDerivAt (EuclideanGeometry.planarUnitNormal γ)
      (-(‖deriv γ t‖ * EuclideanGeometry.planarSignedCurvature γ t) •
        EuclideanGeometry.planarUnitTangent γ t) t :=
    EuclideanGeometry.hasDerivAt_planarUnitNormal hγ2 hreg
  have hN_eq : -(‖deriv γ t‖ * EuclideanGeometry.planarSignedCurvature γ t) •
      EuclideanGeometry.planarUnitTangent γ t = -(principalCurvature₁ γ t u) • deriv γ t := by
    calc
      -(‖deriv γ t‖ * EuclideanGeometry.planarSignedCurvature γ t) •
          EuclideanGeometry.planarUnitTangent γ t
        = -EuclideanGeometry.planarSignedCurvature γ t •
            (‖deriv γ t‖ • EuclideanGeometry.planarUnitTangent γ t) := by
          rw [smul_smul, neg_mul, mul_comm]
      _ = -(principalCurvature₁ γ t u) • deriv γ t := by
          rw [principalCurvature₁_eq hreg]
          conv_rhs => rw [EuclideanGeometry.deriv_eq_norm_smul_planarUnitTangent hreg]
  rw [hN_eq] at hN
  have hN0 : HasDerivAt (fun s ↦ EuclideanGeometry.planarUnitNormal γ s 0)
      (-(principalCurvature₁ γ t u) * deriv γ t 0) t := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.comp_hasDerivAt t hN
  have hN1 : HasDerivAt (fun s ↦ EuclideanGeometry.planarUnitNormal γ s 1)
      (-(principalCurvature₁ γ t u) * deriv γ t 1) t := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.comp_hasDerivAt t hN
  have hfun : (fun s ↦ surfaceOfRevolutionNormal γ s u) = fun s ↦ (WithLp.toLp 2
      ![EuclideanGeometry.planarUnitNormal γ s 0 * Real.cos u,
        EuclideanGeometry.planarUnitNormal γ s 0 * Real.sin u,
        EuclideanGeometry.planarUnitNormal γ s 1] : EuclideanSpace ℝ (Fin 3)) := by
    ext s i
    fin_cases i <;> simp [surfaceOfRevolutionNormal, EuclideanGeometry.planarUnitNormal_def,
      EuclideanGeometry.planarUnitTangent_def] <;> ring
  rw [hfun]
  refine (hasDerivAt_fin3_toLp (hN0.mul_const (Real.cos u)) (hN0.mul_const (Real.sin u))
    hN1).congr_deriv ?_
  ext i
  fin_cases i <;> simp [surfaceOfRevolutionDt] <;> ring

/-- Weingarten equation along `u`: `∂ν/∂u = -κ₂ ∂f/∂u`. -/
theorem hasDerivAt_surfaceOfRevolutionNormal_snd {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t u : ℝ}
    (hγ0 : γ t 0 ≠ 0) (hreg : deriv γ t ≠ 0) :
    HasDerivAt (fun v ↦ surfaceOfRevolutionNormal γ t v)
      (-(principalCurvature₂ γ t u) • surfaceOfRevolutionDu γ t u) u := by
  have hd : HasDerivAt (fun v ↦ surfaceOfRevolutionNormal γ t v)
      (‖deriv γ t‖⁻¹ • WithLp.toLp 2 ![deriv γ t 1 * Real.sin u, -(deriv γ t 1 * Real.cos u), 0])
      u := by
    have hfun : (fun v ↦ surfaceOfRevolutionNormal γ t v) =
        ‖deriv γ t‖⁻¹ • fun v ↦ (WithLp.toLp 2
          ![-(deriv γ t 1 * Real.cos v), -(deriv γ t 1 * Real.sin v), deriv γ t 0] :
          EuclideanSpace ℝ (Fin 3)) := by
      ext v i; simp [surfaceOfRevolutionNormal]
    rw [hfun]
    refine (hasDerivAt_fin3_toLp
      (f₀ := fun v ↦ -(deriv γ t 1 * Real.cos v))
      (f₁ := fun v ↦ -(deriv γ t 1 * Real.sin v))
      (f₂ := fun _ ↦ deriv γ t 0) ?_ ?_ (hasDerivAt_const u (deriv γ t 0))).const_smul ‖deriv γ t‖⁻¹
    · simpa [neg_mul] using (Real.hasDerivAt_cos u).const_mul (-(deriv γ t 1))
    · simpa [neg_mul] using (Real.hasDerivAt_sin u).const_mul (-(deriv γ t 1))
  refine hd.congr_deriv ?_
  rw [principalCurvature₂_eq hγ0 hreg]
  ext i; fin_cases i <;> simp [surfaceOfRevolutionDu] <;> field_simp [hγ0]

/-- A parameter point `(t, u)` is a parabolic point of `surfaceOfRevolution γ` if `K(t, u) = 0`. -/
def IsParabolicPoint (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) : Prop :=
  gaussianCurvature γ t u = 0

/-- Definitional unfolding of `IsParabolicPoint`. -/
theorem isParabolicPoint_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    IsParabolicPoint γ t u = (gaussianCurvature γ t u = 0) := rfl

/-- Membership characterization of `IsParabolicPoint`. -/
@[simp, grind =]
theorem isParabolicPoint_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t u : ℝ} :
    IsParabolicPoint γ t u ↔ gaussianCurvature γ t u = 0 := Iff.rfl

/-- A parameter point `(t, u)` is a ridge point of `surfaceOfRevolution γ` (along the profile
family) if `(∂κ₁/∂t)(t, u) = 0`. -/
def IsRidgePoint (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) : Prop :=
  deriv (fun s ↦ principalCurvature₁ γ s u) t = 0

/-- Definitional unfolding of `IsRidgePoint`. -/
theorem isRidgePoint_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    IsRidgePoint γ t u = (deriv (fun s ↦ principalCurvature₁ γ s u) t = 0) := rfl

/-- Membership characterization of `IsRidgePoint`. -/
@[simp, grind =]
theorem isRidgePoint_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t u : ℝ} :
    IsRidgePoint γ t u ↔ deriv (fun s ↦ principalCurvature₁ γ s u) t = 0 := Iff.rfl

/-- Fact 3.1(1) of `arXiv:2508.13708`: if `γ(t)` is an inflection point (`κ(t) = 0`) of a regular
profile curve (`γ₁(t) ≠ 0`, `γ'(t) ≠ 0`), then `(t, u)` is a parabolic point of the surface of
revolution for every `u ∈ ℝ`. -/
theorem fact_inflection_parabolic {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ0 : γ t 0 ≠ 0) (hreg : deriv γ t ≠ 0)
    (hinf : EuclideanGeometry.planarSignedCurvature γ t = 0) (u : ℝ) :
    IsParabolicPoint γ t u := by
  rw [isParabolicPoint_iff, gaussianCurvature_eq hγ0 hreg, hinf, zero_mul]

/-- Fact 3.1(2) of `arXiv:2508.13708`: on an open interval `J` where `γ` is regular (`γ'(s) ≠ 0`),
`γ(t)` is a vertex of `γ` if and only if `(t, u)` is a ridge point of the surface of revolution
for every `u ∈ ℝ`. -/
theorem fact_vertex_ridge {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ} {t : ℝ}
    (hJ_open : IsOpen J) (ht : t ∈ J) (hreg : IsRegularCurveOn γ J) (u : ℝ) :
    IsVertexPoint γ t ↔ IsRidgePoint γ t u := by
  have hev : (fun s ↦ principalCurvature₁ γ s u) =ᶠ[𝓝 t]
      EuclideanGeometry.planarSignedCurvature γ := by
    filter_upwards [hJ_open.mem_nhds ht] with s hs
    exact principalCurvature₁_eq (hreg s hs)
  rw [isVertexPoint_iff, isRidgePoint_iff, hev.deriv_eq, and_iff_right (hreg t ht)]

end PrincipalCurvatures

/-! ### Section 3: Tangential-Angle Surface Parametrization -/

section SurfaceAngleParametrization

/-- Surface of revolution parametrized by the profile's tangential angle `ϑ` and revolution angle
`u`: `(ϑ, u) ↦ surfaceOfRevolution γ (arcLengthOfAngle γ c J ϑ) u`. -/
noncomputable def surfaceOfRevolutionAngle (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (c : ℝ) (J : Set ℝ) (ϑ u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  surfaceOfRevolution γ (arcLengthOfAngle γ c J ϑ) u

/-- Definitional unfolding of `surfaceOfRevolutionAngle`. -/
theorem surfaceOfRevolutionAngle_def (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (c : ℝ) (J : Set ℝ) (ϑ u : ℝ) :
    surfaceOfRevolutionAngle γ c J ϑ u =
      surfaceOfRevolution γ (arcLengthOfAngle γ c J ϑ) u := rfl

/-- Squared norm of `∂f/∂ϑ` for `surfaceOfRevolutionAngle γ c J` equals
`‖(γ ∘ arcLengthOfAngle γ c J)'(ϑ)‖²`. -/
theorem norm_sq_deriv_theta_surfaceOfRevolution
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hunit : HasUnitSpeedOn γ J)
    (hno : HasNoInflectionsOn γ J) {ϑ : ℝ} (hϑ : ϑ ∈ tangentialAngle γ c '' J) (u : ℝ) :
    ‖deriv (fun φ ↦ surfaceOfRevolutionAngle γ c J φ u) ϑ‖ ^ 2 =
      ‖deriv (γ ∘ arcLengthOfAngle γ c J) ϑ‖ ^ 2 := by
  set ψ : ℝ → ℝ := arcLengthOfAngle γ c J
  set γ_ϑ : ℝ → EuclideanSpace ℝ (Fin 2) := γ ∘ ψ
  have hs : ψ ϑ ∈ J := arcLengthOfAngle_mem_of_mem_image hϑ
  have hψd : HasDerivAt ψ (EuclideanGeometry.planarSignedCurvature γ (ψ ϑ))⁻¹ ϑ :=
    hasDerivAt_arcLengthOfAngle hJ_open hJ_conv hc hγ hunit.isRegularCurveOn hno hϑ
  have hγd : DifferentiableAt ℝ γ (ψ ϑ) :=
    (hγ.contDiffAt (hJ_open.mem_nhds hs)).differentiableAt (by norm_num)
  have hγ_ϑd : DifferentiableAt ℝ γ_ϑ ϑ := hγd.comp ϑ hψd.differentiableAt
  have hfd : HasDerivAt (fun φ ↦ surfaceOfRevolutionAngle γ c J φ u)
      (WithLp.toLp 2 ![deriv γ_ϑ ϑ 0 * Real.cos u, deriv γ_ϑ ϑ 0 * Real.sin u, deriv γ_ϑ ϑ 1])
      ϑ := by
    refine hasDerivAt_fin3_toLp ?_ ?_ (hasDerivAt_coord_fin2 hγ_ϑd 1)
    · exact (hasDerivAt_coord_fin2 hγ_ϑd 0).mul_const (Real.cos u)
    · exact (hasDerivAt_coord_fin2 hγ_ϑd 0).mul_const (Real.sin u)
  rw [hfd.deriv, ← real_inner_self_eq_norm_sq, inner_fin3, norm_sq_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc
    deriv γ_ϑ ϑ 0 * Real.cos u * (deriv γ_ϑ ϑ 0 * Real.cos u) +
        deriv γ_ϑ ϑ 0 * Real.sin u * (deriv γ_ϑ ϑ 0 * Real.sin u) +
        deriv γ_ϑ ϑ 1 * deriv γ_ϑ ϑ 1
      = (deriv γ_ϑ ϑ 0) ^ 2 * (Real.sin u ^ 2 + Real.cos u ^ 2) + (deriv γ_ϑ ϑ 1) ^ 2 := by ring
    _ = deriv γ_ϑ ϑ 0 ^ 2 + deriv γ_ϑ ϑ 1 ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Corollary 3.2 of `arXiv:2508.13708`: for a surface of
revolution generated by a unit-speed `C³` inflection-free profile curve `γ` on an open interval `J`,
`(∂/∂ϑ) ‖∂f/∂ϑ‖² = -2 / κ₁(s(ϑ), u)⁴ * (∂κ₁/∂s)(s(ϑ), u)`. -/
theorem deriv_norm_sq_deriv_theta_surfaceOfRevolution
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 3 γ J) (hunit : HasUnitSpeedOn γ J)
    (hno : HasNoInflectionsOn γ J) {ϑ : ℝ} (hϑ : ϑ ∈ tangentialAngle γ c '' J) (u : ℝ) :
    deriv (fun φ ↦ ‖deriv (fun ψ ↦ surfaceOfRevolutionAngle γ c J ψ u) φ‖ ^ 2) ϑ =
      -2 / (principalCurvature₁ γ (arcLengthOfAngle γ c J ϑ) u) ^ 4 *
        deriv (fun s ↦ principalCurvature₁ γ s u) (arcLengthOfAngle γ c J ϑ) := by
  have hγ2 : ContDiffOn ℝ 2 γ J := hγ.of_le (by norm_num)
  have hK_open : IsOpen (tangentialAngle γ c '' J) :=
    isOpen_image_tangentialAngle hJ_open hJ_conv hc hγ2 hunit.isRegularCurveOn hno
  have hev_surf :
      (fun φ ↦ ‖deriv (fun ψ ↦ surfaceOfRevolutionAngle γ c J ψ u) φ‖ ^ 2) =ᶠ[𝓝 ϑ]
        fun φ ↦ ‖deriv (γ ∘ arcLengthOfAngle γ c J) φ‖ ^ 2 := by
    filter_upwards [hK_open.mem_nhds hϑ] with φ hφ
    exact norm_sq_deriv_theta_surfaceOfRevolution hJ_open hJ_conv hc hγ2 hunit hno hφ u
  have hs : arcLengthOfAngle γ c J ϑ ∈ J := arcLengthOfAngle_mem_of_mem_image hϑ
  have hev_κ : (fun s ↦ principalCurvature₁ γ s u) =ᶠ[𝓝 (arcLengthOfAngle γ c J ϑ)]
      EuclideanGeometry.planarSignedCurvature γ := by
    filter_upwards [hJ_open.mem_nhds hs] with s hs_mem
    exact principalCurvature₁_eq (hunit.deriv_ne_zero hs_mem)
  rw [hev_surf.deriv_eq,
    deriv_norm_sq_deriv_comp_arcLengthOfAngle hJ_open hJ_conv hc hγ hunit hno hϑ,
    principalCurvature₁_eq (hunit.deriv_ne_zero hs), hev_κ.deriv_eq]

end SurfaceAngleParametrization

/-! ### Section 4: Parametric Surface and Shape Operator Bridges -/

section ParametricSurfaceBridge

private lemma hasFDerivAt_fin2_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ : E → ℝ} {f₀' f₁' : E →L[ℝ] ℝ} {x : E}
    (h₀ : HasFDerivAt f₀ f₀' x) (h₁ : HasFDerivAt f₁ f₁' x) :
    HasFDerivAt (fun y ↦ (WithLp.toLp 2 ![f₀ y, f₁ y] : EuclideanSpace ℝ (Fin 2)))
      (f₀'.smulRight (WithLp.toLp 2 ![1, 0]) + f₁'.smulRight (WithLp.toLp 2 ![0, 1])) x := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hfun : (fun y ↦ (WithLp.toLp 2 ![f₀ y, f₁ y] : EuclideanSpace ℝ (Fin 2))) =
      fun y ↦ f₀ y • e₀ + f₁ y • e₁ := by
    ext y i; fin_cases i <;> simp [e₀, e₁]
  rw [hfun]
  exact (h₀.smul_const e₀).add (h₁.smul_const e₁)

private lemma hasFDerivAt_fin3_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ : E → ℝ} {f₀' f₁' f₂' : E →L[ℝ] ℝ} {x : E}
    (h₀ : HasFDerivAt f₀ f₀' x) (h₁ : HasFDerivAt f₁ f₁' x) (h₂ : HasFDerivAt f₂ f₂' x) :
    HasFDerivAt (fun y ↦ (WithLp.toLp 2 ![f₀ y, f₁ y, f₂ y] : EuclideanSpace ℝ (Fin 3)))
      (f₀'.smulRight (WithLp.toLp 2 ![1, 0, 0]) +
        (f₁'.smulRight (WithLp.toLp 2 ![0, 1, 0]) +
          f₂'.smulRight (WithLp.toLp 2 ![0, 0, 1]))) x := by
  set e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  set e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  set e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hfun : (fun y ↦ (WithLp.toLp 2 ![f₀ y, f₁ y, f₂ y] : EuclideanSpace ℝ (Fin 3))) =
      fun y ↦ f₀ y • e₀ + (f₁ y • e₁ + f₂ y • e₂) := by
    ext y i; fin_cases i <;> simp [e₀, e₁, e₂]
  rw [hfun]
  exact (h₀.smul_const e₀).add ((h₁.smul_const e₁).add (h₂.smul_const e₂))

private lemma norm_sq_unnormalizedNormal (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    ‖(WithLp.toLp 2 ![-(deriv γ t 1 * Real.cos u), -(deriv γ t 1 * Real.sin u), deriv γ t 0] :
      EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ‖deriv γ t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin3, norm_sq_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc
    -(deriv γ t 1 * Real.cos u) * -(deriv γ t 1 * Real.cos u) +
        -(deriv γ t 1 * Real.sin u) * -(deriv γ t 1 * Real.sin u) +
        deriv γ t 0 * deriv γ t 0
      = (deriv γ t 1) ^ 2 * (Real.sin u ^ 2 + Real.cos u ^ 2) + (deriv γ t 0) ^ 2 := by ring
    _ = deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]; ring

private lemma norm_unnormalizedNormal (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t u : ℝ) :
    ‖(WithLp.toLp 2 ![-(deriv γ t 1 * Real.cos u), -(deriv γ t 1 * Real.sin u), deriv γ t 0] :
      EuclideanSpace ℝ (Fin 3))‖ = ‖deriv γ t‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_unnormalizedNormal γ t u)

/-- Uncurried surface-of-revolution parametrization `ℝ² → ℝ³` sending `p = (t, u)` to
`surfaceOfRevolution γ t u`. -/
noncomputable def surfaceOfRevolutionMap (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  surfaceOfRevolution γ (p 0) (p 1)

/-- Definitional unfolding of `surfaceOfRevolutionMap`. -/
theorem surfaceOfRevolutionMap_def (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    surfaceOfRevolutionMap γ p = surfaceOfRevolution γ (p 0) (p 1) := rfl

/-- Pointwise evaluation of `surfaceOfRevolutionMap`. -/
@[simp, grind =]
theorem surfaceOfRevolutionMap_apply (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    surfaceOfRevolutionMap γ p = surfaceOfRevolution γ (p 0) (p 1) := rfl

private lemma contDiffAt_surfaceOfRevolutionMap {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hγ2 : ContDiffAt ℝ 2 γ (p 0)) :
    ContDiffAt ℝ 2 (surfaceOfRevolutionMap γ) p := by
  set P₀ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  set P₁ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  set e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  set e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  set e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hP₀ : ContDiffAt ℝ 2 P₀ p := P₀.contDiff.contDiffAt.of_le le_top
  have hP₁ : ContDiffAt ℝ 2 P₁ p := P₁.contDiff.contDiffAt.of_le le_top
  have hγ_comp : ContDiffAt ℝ 2 (fun q ↦ γ (P₀ q)) p := hγ2.comp p hP₀
  have hγ₀ : ContDiffAt ℝ 2 (fun q ↦ γ (P₀ q) 0) p :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.contDiffAt.of_le le_top).comp
      p hγ_comp
  have hγ₁ : ContDiffAt ℝ 2 (fun q ↦ γ (P₀ q) 1) p :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.contDiffAt.of_le le_top).comp
      p hγ_comp
  have hcos : ContDiffAt ℝ 2 (fun q ↦ Real.cos (P₁ q)) p :=
    (Real.contDiff_cos.contDiffAt.of_le le_top).comp p hP₁
  have hsin : ContDiffAt ℝ 2 (fun q ↦ Real.sin (P₁ q)) p :=
    (Real.contDiff_sin.contDiffAt.of_le le_top).comp p hP₁
  have hfun : surfaceOfRevolutionMap γ = fun q ↦
      (γ (P₀ q) 0 * Real.cos (P₁ q)) • e₀ +
        ((γ (P₀ q) 0 * Real.sin (P₁ q)) • e₁ + γ (P₀ q) 1 • e₂) := by
    ext q i; fin_cases i <;> simp [P₀, P₁, e₀, e₁, e₂]
  rw [hfun]
  exact ((hγ₀.mul hcos).smul contDiffAt_const).add
    (((hγ₀.mul hsin).smul contDiffAt_const).add (hγ₁.smul contDiffAt_const))

/-- Fréchet differentiability of `surfaceOfRevolutionMap γ` at `p` when `γ` is differentiable at
`p 0`. -/
theorem hasFDerivAt_surfaceOfRevolutionMap {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hγ : DifferentiableAt ℝ γ (p 0)) :
    HasFDerivAt (surfaceOfRevolutionMap γ)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight
          (surfaceOfRevolutionDt γ (p 0) (p 1)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight
          (surfaceOfRevolutionDu γ (p 0) (p 1)))
      p := by
  set P₀ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  set P₁ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hγ₀ : HasFDerivAt (fun q ↦ γ (P₀ q) 0) (deriv γ (p 0) 0 • P₀) p := by
    simpa only [Function.comp_def] using
      (hasDerivAt_coord_fin2 hγ 0).comp_hasFDerivAt p P₀.hasFDerivAt
  have hγ₁ : HasFDerivAt (fun q ↦ γ (P₀ q) 1) (deriv γ (p 0) 1 • P₀) p := by
    simpa only [Function.comp_def] using
      (hasDerivAt_coord_fin2 hγ 1).comp_hasFDerivAt p P₀.hasFDerivAt
  have hcos : HasFDerivAt (fun q ↦ Real.cos (P₁ q)) ((-Real.sin (p 1)) • P₁) p := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p P₁.hasFDerivAt
  have hsin : HasFDerivAt (fun q ↦ Real.sin (P₁ q)) (Real.cos (p 1) • P₁) p := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p P₁.hasFDerivAt
  refine (hasFDerivAt_fin3_toLp (hγ₀.mul hcos) (hγ₀.mul hsin) hγ₁).congr_fderiv ?_
  ext v k
  fin_cases k <;> simp [P₀, P₁, surfaceOfRevolutionDt, surfaceOfRevolutionDu] <;> ring

/-- First coordinate tangent vector of `surfaceOfRevolutionMap γ` at `p` equals
`surfaceOfRevolutionDt γ (p 0) (p 1)`. -/
theorem paramTangent_surfaceOfRevolutionMap_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hγ : DifferentiableAt ℝ γ (p 0)) :
    ParametricSurface.paramTangent (surfaceOfRevolutionMap γ) p 0 =
      surfaceOfRevolutionDt γ (p 0) (p 1) := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_surfaceOfRevolutionMap hγ).fderiv]
  ext k
  fin_cases k <;> simp [surfaceOfRevolutionDt]

/-- Second coordinate tangent vector of `surfaceOfRevolutionMap γ` at `p` equals
`surfaceOfRevolutionDu γ (p 0) (p 1)`. -/
theorem paramTangent_surfaceOfRevolutionMap_one {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hγ : DifferentiableAt ℝ γ (p 0)) :
    ParametricSurface.paramTangent (surfaceOfRevolutionMap γ) p 1 =
      surfaceOfRevolutionDu γ (p 0) (p 1) := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_surfaceOfRevolutionMap hγ).fderiv]
  ext k
  fin_cases k <;> simp [surfaceOfRevolutionDu]

/-- The first fundamental form of `surfaceOfRevolutionMap γ` at `p` is the diagonal matrix
`diag(E, G)`. -/
theorem firstFundForm_surfaceOfRevolutionMap {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hγ : DifferentiableAt ℝ γ (p 0)) :
    ParametricSurface.firstFundForm (surfaceOfRevolutionMap γ) p =
      Matrix.diagonal ![firstFundFormE γ (p 0) (p 1), firstFundFormG γ (p 0) (p 1)] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [ParametricSurface.firstFundForm_apply, paramTangent_surfaceOfRevolutionMap_zero hγ,
      firstFundFormE_def]
  · simp [ParametricSurface.firstFundForm_apply, paramTangent_surfaceOfRevolutionMap_zero hγ,
      paramTangent_surfaceOfRevolutionMap_one hγ, ← firstFundFormF_def, firstFundFormF_eq]
  · simp [ParametricSurface.firstFundForm_apply, paramTangent_surfaceOfRevolutionMap_zero hγ,
      paramTangent_surfaceOfRevolutionMap_one hγ, real_inner_comm, ← firstFundFormF_def,
      firstFundFormF_eq]
  · simp [ParametricSurface.firstFundForm_apply, paramTangent_surfaceOfRevolutionMap_one hγ,
      firstFundFormG_def]

/-- Cross-product normal vector `∂f/∂t × ∂f/∂u` of `surfaceOfRevolutionMap γ` at `p`. -/
theorem normalCross_surfaceOfRevolutionMap {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hγ : DifferentiableAt ℝ γ (p 0)) :
    ParametricSurface.normalCross (surfaceOfRevolutionMap γ) p =
      γ (p 0) 0 •
        WithLp.toLp 2
          ![-(deriv γ (p 0) 1 * Real.cos (p 1)), -(deriv γ (p 0) 1 * Real.sin (p 1)),
            deriv γ (p 0) 0] := by
  rw [ParametricSurface.normalCross_def, paramTangent_surfaceOfRevolutionMap_zero hγ,
    paramTangent_surfaceOfRevolutionMap_one hγ]
  ext k
  fin_cases k
  · simp [cross_apply, surfaceOfRevolutionDt, surfaceOfRevolutionDu]; ring
  · simp [cross_apply, surfaceOfRevolutionDt, surfaceOfRevolutionDu]; ring
  · simp [cross_apply, surfaceOfRevolutionDt, surfaceOfRevolutionDu]
    linear_combination (deriv γ (p 0) 0 * γ (p 0) 0) * Real.cos_sq_add_sin_sq (p 1)

/-- `surfaceOfRevolutionMap γ` is regular at `p` (`normalCross ≠ 0`) if and only if
`γ₁(p 0) ≠ 0` and `γ'(p 0) ≠ 0`. -/
theorem normalCross_surfaceOfRevolutionMap_ne_zero_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hγ : DifferentiableAt ℝ γ (p 0)) :
    ParametricSurface.normalCross (surfaceOfRevolutionMap γ) p ≠ 0 ↔
      γ (p 0) 0 ≠ 0 ∧ deriv γ (p 0) ≠ 0 := by
  rw [normalCross_surfaceOfRevolutionMap hγ, smul_ne_zero_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← norm_ne_zero_iff, norm_unnormalizedNormal, norm_ne_zero_iff]

private lemma unitNormal_surfaceOfRevolutionMap_eq_sign_smul
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hγ : DifferentiableAt ℝ γ (p 0)) :
    ParametricSurface.unitNormal (surfaceOfRevolutionMap γ) p =
      (γ (p 0) 0 / |γ (p 0) 0|) • surfaceOfRevolutionNormal γ (p 0) (p 1) := by
  set w : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2
      ![-(deriv γ (p 0) 1 * Real.cos (p 1)), -(deriv γ (p 0) 1 * Real.sin (p 1)),
        deriv γ (p 0) 0]
  rw [ParametricSurface.unitNormal_def, normalCross_surfaceOfRevolutionMap hγ, norm_smul,
    Real.norm_eq_abs, norm_unnormalizedNormal, mul_inv, smul_smul, surfaceOfRevolutionNormal_def,
    smul_smul]
  congr 1
  ring

/-- When `0 < γ₁(p 0)` and `γ` is differentiable at `p 0`, `ParametricSurface.unitNormal` of
`surfaceOfRevolutionMap γ` agrees with `surfaceOfRevolutionNormal γ (p 0) (p 1)`. -/
theorem unitNormal_surfaceOfRevolutionMap {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hγ : DifferentiableAt ℝ γ (p 0)) (hγ0 : 0 < γ (p 0) 0) :
    ParametricSurface.unitNormal (surfaceOfRevolutionMap γ) p =
      surfaceOfRevolutionNormal γ (p 0) (p 1) := by
  rw [unitNormal_surfaceOfRevolutionMap_eq_sign_smul hγ, abs_of_pos hγ0, div_self hγ0.ne',
    one_smul]

/-- Second coordinate partial derivatives of `surfaceOfRevolutionMap γ` at `p` for a `C²`
profile curve `γ`. -/
theorem paramSecondDeriv_surfaceOfRevolutionMap {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hγ2 : ContDiffAt ℝ 2 γ (p 0)) (i j : Fin 2) :
    ParametricSurface.paramSecondDeriv (surfaceOfRevolutionMap γ) p i j =
      if i = 0 ∧ j = 0 then surfaceOfRevolutionDtt γ (p 0) (p 1)
      else if i = 1 ∧ j = 1 then surfaceOfRevolutionDuu γ (p 0) (p 1)
      else surfaceOfRevolutionDtu γ (p 0) (p 1) := by
  set P₀ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  set P₁ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hγ_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ γ (q 0) :=
    (P₀.continuous.continuousAt.eventually (hγ2.eventually (by simp))).mono fun q hq ↦
      hq.differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (deriv γ) (p 0) :=
    (hγ2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd0 : HasFDerivAt (fun q ↦ surfaceOfRevolutionDt γ (q 0) (q 1))
      (P₀.smulRight (surfaceOfRevolutionDtt γ (p 0) (p 1)) +
        P₁.smulRight (surfaceOfRevolutionDtu γ (p 0) (p 1))) p :=
    hasFDerivAt_surfaceOfRevolutionMap hd2
  have hd1 : HasFDerivAt (fun q ↦ surfaceOfRevolutionDu γ (q 0) (q 1))
      (P₀.smulRight (surfaceOfRevolutionDtu γ (p 0) (p 1)) +
        P₁.smulRight (surfaceOfRevolutionDuu γ (p 0) (p 1))) p := by
    have hγ1 : DifferentiableAt ℝ γ (p 0) := hγ2.differentiableAt (by norm_num)
    have hγ₀ : HasFDerivAt (fun q ↦ γ (P₀ q) 0) (deriv γ (p 0) 0 • P₀) p := by
      simpa only [Function.comp_def] using
        (hasDerivAt_coord_fin2 hγ1 0).comp_hasFDerivAt p P₀.hasFDerivAt
    have hcos : HasFDerivAt (fun q ↦ Real.cos (P₁ q)) ((-Real.sin (p 1)) • P₁) p := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p P₁.hasFDerivAt
    have hsin : HasFDerivAt (fun q ↦ Real.sin (P₁ q)) (Real.cos (p 1) • P₁) p := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p P₁.hasFDerivAt
    refine (hasFDerivAt_fin3_toLp (hγ₀.mul hsin).neg (hγ₀.mul hcos)
      (hasFDerivAt_const 0 p)).congr_fderiv ?_
    ext v k
    fin_cases k <;> simp [P₀, P₁, surfaceOfRevolutionDtu, surfaceOfRevolutionDuu] <;> ring
  rw [ParametricSurface.paramSecondDeriv_def]
  fin_cases j <;> dsimp
  · have hev0 : (fun q ↦ ParametricSurface.paramTangent (surfaceOfRevolutionMap γ) q 0) =ᶠ[𝓝 p]
        fun q ↦ surfaceOfRevolutionDt γ (q 0) (q 1) :=
      hγ_ev.mono fun q hq ↦ paramTangent_surfaceOfRevolutionMap_zero hq
    rw [hev0.fderiv_eq, hd0.fderiv]
    fin_cases i <;> simp [P₀, P₁]
  · have hev1 : (fun q ↦ ParametricSurface.paramTangent (surfaceOfRevolutionMap γ) q 1) =ᶠ[𝓝 p]
        fun q ↦ surfaceOfRevolutionDu γ (q 0) (q 1) :=
      hγ_ev.mono fun q hq ↦ paramTangent_surfaceOfRevolutionMap_one hq
    rw [hev1.fderiv_eq, hd1.fderiv]
    fin_cases i <;> simp [P₀, P₁]

/-- When `0 < γ₁(p 0)` and `γ` is `C²` at `p 0`, the coordinate second fundamental form matrix of
`surfaceOfRevolutionMap γ` is `diag(L, N)`. -/
theorem secondFundFormMat_surfaceOfRevolutionMap {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hγ2 : ContDiffAt ℝ 2 γ (p 0)) (hγ0 : 0 < γ (p 0) 0) :
    ParametricSurface.secondFundFormMat (surfaceOfRevolutionMap γ) p =
      Matrix.diagonal ![secondFundFormL γ (p 0) (p 1), secondFundFormN γ (p 0) (p 1)] := by
  have hγ1 : DifferentiableAt ℝ γ (p 0) := hγ2.differentiableAt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ParametricSurface.secondFundFormMat_apply, paramSecondDeriv_surfaceOfRevolutionMap hγ2,
      unitNormal_surfaceOfRevolutionMap hγ1 hγ0, secondFundFormL_def, ← secondFundFormM_def,
      secondFundFormM_eq, secondFundFormN_def]

/-- When `γ` is `C²` and regular at `p 0` with `0 < γ₁(p 0)`, the Weingarten matrix of
`surfaceOfRevolutionMap γ` is `diag(-κ₁, -κ₂)`. -/
theorem weingartenMatrix_surfaceOfRevolutionMap {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hγ2 : ContDiffAt ℝ 2 γ (p 0)) (hγ0 : 0 < γ (p 0) 0)
    (hreg : deriv γ (p 0) ≠ 0) :
    ParametricSurface.weingartenMatrix (surfaceOfRevolutionMap γ) p =
      Matrix.diagonal
        ![-(principalCurvature₁ γ (p 0) (p 1)), -(principalCurvature₂ γ (p 0) (p 1))] := by
  have hγ1 : DifferentiableAt ℝ γ (p 0) := hγ2.differentiableAt (by norm_num)
  have hE : firstFundFormE γ (p 0) (p 1) ≠ 0 := by
    rw [firstFundFormE_eq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hreg)
  have hG : firstFundFormG γ (p 0) (p 1) ≠ 0 := by
    rw [firstFundFormG_eq]
    exact pow_ne_zero 2 hγ0.ne'
  have hinv : (Matrix.diagonal ![firstFundFormE γ (p 0) (p 1), firstFundFormG γ (p 0) (p 1)])⁻¹ =
      Matrix.diagonal ![(firstFundFormE γ (p 0) (p 1))⁻¹, (firstFundFormG γ (p 0) (p 1))⁻¹] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hE, hG]
  rw [ParametricSurface.weingartenMatrix_def, firstFundForm_surfaceOfRevolutionMap hγ1,
    secondFundFormMat_surfaceOfRevolutionMap hγ2 hγ0, hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, principalCurvature₁_def, principalCurvature₂_def,
      div_eq_inv_mul]

/-- When `γ` is `C²` and regular at `p 0` with `0 < γ₁(p 0)`, the matrix of `TauCeti.shapeOperator`
in the standard coordinate basis is `diag(κ₁, κ₂)`. -/
theorem toMatrix_shapeOperator_surfaceOfRevolutionMap {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hγ2 : ContDiffAt ℝ 2 γ (p 0)) (hγ0 : 0 < γ (p 0) 0)
    (hreg : deriv γ (p 0) ≠ 0) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    LinearMap.toMatrix b b
        (TauCeti.shapeOperator (surfaceOfRevolutionMap γ) p
          (ParametricSurface.unitNormal (surfaceOfRevolutionMap γ) p)) =
      Matrix.diagonal ![principalCurvature₁ γ (p 0) (p 1), principalCurvature₂ γ (p 0) (p 1)] := by
  intro b
  have hW := ParametricSurface.weingartenMatrix_eq_neg_toMatrix_shapeOperator
    (contDiffAt_surfaceOfRevolutionMap hγ2)
  change ParametricSurface.weingartenMatrix (surfaceOfRevolutionMap γ) p =
    -LinearMap.toMatrix b b
      (TauCeti.shapeOperator (surfaceOfRevolutionMap γ) p
        (ParametricSurface.unitNormal (surfaceOfRevolutionMap γ) p)) at hW
  rw [neg_eq_iff_eq_neg.mp hW.symm, weingartenMatrix_surfaceOfRevolutionMap hγ2 hγ0 hreg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- When `γ` is `C²` and regular at `p 0` with `γ₁(p 0) ≠ 0`, `ParametricSurface.gaussCurvature`
of `surfaceOfRevolutionMap γ` equals `gaussianCurvature γ (p 0) (p 1)`. -/
theorem gaussCurvature_surfaceOfRevolutionMap {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hγ2 : ContDiffAt ℝ 2 γ (p 0)) (hγ0 : γ (p 0) 0 ≠ 0)
    (hreg : deriv γ (p 0) ≠ 0) :
    ParametricSurface.gaussCurvature (surfaceOfRevolutionMap γ) p =
      gaussianCurvature γ (p 0) (p 1) := by
  have hγ1 : DifferentiableAt ℝ γ (p 0) := hγ2.differentiableAt (by norm_num)
  have hnc : ParametricSurface.normalCross (surfaceOfRevolutionMap γ) p ≠ 0 :=
    (normalCross_surfaceOfRevolutionMap_ne_zero_iff hγ1).mpr ⟨hγ0, hreg⟩
  rw [ParametricSurface.gaussCurvature_eq_det_div hnc, firstFundForm_surfaceOfRevolutionMap hγ1]
  set s : ℝ := γ (p 0) 0 / |γ (p 0) 0|
  have hs2 : s ^ 2 = 1 := by
    have habs : |γ (p 0) 0| ≠ 0 := abs_ne_zero.mpr hγ0
    rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hγ0)]
  have hun : ParametricSurface.unitNormal (surfaceOfRevolutionMap γ) p =
      s • surfaceOfRevolutionNormal γ (p 0) (p 1) :=
    unitNormal_surfaceOfRevolutionMap_eq_sign_smul hγ1
  have hII_det : (ParametricSurface.secondFundFormMat (surfaceOfRevolutionMap γ) p).det =
      secondFundFormL γ (p 0) (p 1) * secondFundFormN γ (p 0) (p 1) := by
    rw [Matrix.det_fin_two]
    simp only [ParametricSurface.secondFundFormMat_apply,
      paramSecondDeriv_surfaceOfRevolutionMap hγ2, hun, real_inner_smul_right, ↓reduceIte,
      Fin.isValue, one_ne_zero, and_self, zero_ne_one, and_true, and_false, ← secondFundFormL_def,
      ← secondFundFormM_def, secondFundFormM_eq, ← secondFundFormN_def, mul_zero, sub_zero]
    calc
      s * secondFundFormL γ (p 0) (p 1) * (s * secondFundFormN γ (p 0) (p 1))
        = s ^ 2 * (secondFundFormL γ (p 0) (p 1) * secondFundFormN γ (p 0) (p 1)) := by ring
      _ = secondFundFormL γ (p 0) (p 1) * secondFundFormN γ (p 0) (p 1) := by rw [hs2, one_mul]
  have hI_det :
      (Matrix.diagonal ![firstFundFormE γ (p 0) (p 1), firstFundFormG γ (p 0) (p 1)]).det =
        firstFundFormE γ (p 0) (p 1) * firstFundFormG γ (p 0) (p 1) := by
    rw [Matrix.det_fin_two]
    simp
  rw [hII_det, hI_det, ← div_mul_div_comm, ← principalCurvature₁_def, ← principalCurvature₂_def,
    ← gaussianCurvature_def]

/-- When `γ` is `C²` and regular at `p 0` with `γ₁(p 0) ≠ 0`, `(p 0, p 1)` is a parabolic point
if and only if `ParametricSurface.gaussCurvature (surfaceOfRevolutionMap γ) p = 0`. -/
theorem isParabolicPoint_iff_gaussCurvature_eq_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hγ2 : ContDiffAt ℝ 2 γ (p 0)) (hγ0 : γ (p 0) 0 ≠ 0)
    (hreg : deriv γ (p 0) ≠ 0) :
    IsParabolicPoint γ (p 0) (p 1) ↔
      ParametricSurface.gaussCurvature (surfaceOfRevolutionMap γ) p = 0 := by
  rw [isParabolicPoint_iff, gaussCurvature_surfaceOfRevolutionMap hγ2 hγ0 hreg]

/-- When `γ` is `C²` at `p 0` with `0 < γ₁(p 0)`, `ParametricSurface.meanCurvature` of
`surfaceOfRevolutionMap γ` equals `(κ₁ + κ₂) / 2`. -/
theorem meanCurvature_surfaceOfRevolutionMap {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hγ2 : ContDiffAt ℝ 2 γ (p 0)) (hγ0 : 0 < γ (p 0) 0) :
    ParametricSurface.meanCurvature (surfaceOfRevolutionMap γ) p =
      (principalCurvature₁ γ (p 0) (p 1) + principalCurvature₂ γ (p 0) (p 1)) / 2 := by
  by_cases hreg : deriv γ (p 0) = 0
  · have hnc : ParametricSurface.normalCross (surfaceOfRevolutionMap γ) p = 0 := by
      rw [← not_ne_iff, normalCross_surfaceOfRevolutionMap_ne_zero_iff
        (hγ2.differentiableAt (by norm_num))]
      rintro ⟨_, h⟩
      exact h hreg
    have hE : firstFundFormE γ (p 0) (p 1) = 0 := by
      rw [firstFundFormE_eq, hreg, norm_zero, sq_eq_zero_iff]
    have hN : secondFundFormN γ (p 0) (p 1) = 0 := by
      rw [secondFundFormN_eq, hreg]
      simp
    rw [ParametricSurface.meanCurvature_of_normalCross_eq_zero hnc, principalCurvature₁_def,
      principalCurvature₂_def, hE, hN, div_zero, zero_div, add_zero, zero_div]
  · rw [ParametricSurface.meanCurvature_def, weingartenMatrix_surfaceOfRevolutionMap hγ2 hγ0 hreg,
      Matrix.trace_fin_two]
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- Nonvanishing of the cross-product normal for the tangential-angle surface parametrization
`(ϑ, u) ↦ surfaceOfRevolutionAngle γ c J ϑ u` when `γ₁(s(ϑ)) ≠ 0`. -/
theorem normalCross_surfaceOfRevolutionAngle_ne_zero
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hunit : HasUnitSpeedOn γ J)
    (hno : HasNoInflectionsOn γ J) {ϑ : ℝ} (hϑ : ϑ ∈ tangentialAngle γ c '' J)
    (hγ0 : γ (arcLengthOfAngle γ c J ϑ) 0 ≠ 0) (u : ℝ) :
    ParametricSurface.normalCross
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ surfaceOfRevolutionAngle γ c J (q 0) (q 1))
        (WithLp.toLp 2 ![ϑ, u]) ≠ 0 := by
  set ψ : ℝ → ℝ := arcLengthOfAngle γ c J
  set φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ WithLp.toLp 2 ![ψ (q 0), q 1]
  set p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ϑ, u]
  set P₀ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  set P₁ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hs : ψ ϑ ∈ J := arcLengthOfAngle_mem_of_mem_image hϑ
  have hγs : DifferentiableAt ℝ γ (ψ ϑ) :=
    (hγ.contDiffAt (hJ_open.mem_nhds hs)).differentiableAt (by norm_num)
  have hψd : HasDerivAt ψ (EuclideanGeometry.planarSignedCurvature γ (ψ ϑ))⁻¹ ϑ :=
    hasDerivAt_arcLengthOfAngle hJ_open hJ_conv hc hγ hunit.isRegularCurveOn hno hϑ
  have hφ0 : HasFDerivAt (fun q ↦ ψ (P₀ q))
      ((EuclideanGeometry.planarSignedCurvature γ (ψ ϑ))⁻¹ • P₀) p := by
    simpa only [Function.comp_def] using hψd.comp_hasFDerivAt p P₀.hasFDerivAt
  have hφd : HasFDerivAt φ
      (((EuclideanGeometry.planarSignedCurvature γ (ψ ϑ))⁻¹ • P₀).smulRight
          (WithLp.toLp 2 ![1, 0]) +
        P₁.smulRight (WithLp.toLp 2 ![0, 1])) p :=
    hasFDerivAt_fin2_toLp hφ0 P₁.hasFDerivAt
  have hfun : (fun q : EuclideanSpace ℝ (Fin 2) ↦ surfaceOfRevolutionAngle γ c J (q 0) (q 1)) =
      (surfaceOfRevolutionMap γ) ∘ φ := rfl
  have hσ : DifferentiableAt ℝ (surfaceOfRevolutionMap γ) (φ p) :=
    (hasFDerivAt_surfaceOfRevolutionMap hγs).differentiableAt
  rw [hfun, ParametricSurface.normalCross_comp hσ hφd.differentiableAt]
  have hdet_eq :
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det =
        (EuclideanGeometry.planarSignedCurvature γ (ψ ϑ))⁻¹ := by
    rw [Matrix.det_fin_two, hφd.fderiv]
    simp [P₀, P₁, Matrix.vecMulVec_apply]
  have hdet_ne :
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det ≠ 0 := by
    rw [hdet_eq]
    exact inv_ne_zero (hno (ψ ϑ) hs)
  have hnc_base : ParametricSurface.normalCross (surfaceOfRevolutionMap γ) (φ p) ≠ 0 :=
    (normalCross_surfaceOfRevolutionMap_ne_zero_iff hγs).mpr ⟨hγ0, hunit.deriv_ne_zero hs⟩
  exact smul_ne_zero hdet_ne hnc_base

/-- Positive definiteness of the first fundamental form for the tangential-angle surface
parametrization `(ϑ, u) ↦ surfaceOfRevolutionAngle γ c J ϑ u` when `γ₁(s(ϑ)) ≠ 0`. -/
theorem firstFundForm_posDef_surfaceOfRevolutionAngle
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J)
    (hγ : ContDiffOn ℝ 2 γ J) (hunit : HasUnitSpeedOn γ J)
    (hno : HasNoInflectionsOn γ J) {ϑ : ℝ} (hϑ : ϑ ∈ tangentialAngle γ c '' J)
    (hγ0 : γ (arcLengthOfAngle γ c J ϑ) 0 ≠ 0) (u : ℝ) :
    (ParametricSurface.firstFundForm
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ surfaceOfRevolutionAngle γ c J (q 0) (q 1))
        (WithLp.toLp 2 ![ϑ, u])).PosDef :=
  (ParametricSurface.firstFundForm_posDef_iff_normalCross_ne_zero _ _).mpr
    (normalCross_surfaceOfRevolutionAngle_ne_zero hJ_open hJ_conv hc hγ hunit hno hϑ hγ0 u)

end ParametricSurfaceBridge

/-! ### Section 5: Counterexamples for Source Discrepancies (`README.md#formalization-notes`) -/

section ErrataCounterexamples

/-- Counterexample for Lemma 2.4 of `arXiv:2508.13708`: for the
smooth nowhere-vanishing constant curvature function `κ(θ) = -1` on `ℝ`, the reconstructed curve
`angleConstructedCurve (fun _ ↦ -1) 0` has signed curvature `1 ≠ -1` (and unsigned curvature
`1 ≠ -1`). -/
theorem erratum_lemma24_constant_neg_one (θ : ℝ) :
    EuclideanGeometry.planarSignedCurvature (angleConstructedCurve (fun _ ↦ -1) 0) θ = 1 ∧
      EuclideanGeometry.planarCurvature (angleConstructedCurve (fun _ ↦ -1) 0) θ = 1 := by
  have hκ_cd : ContDiffOn ℝ 1 (fun _ : ℝ ↦ (-1 : ℝ)) univ := contDiffOn_const
  have hκ_ne : ∀ u ∈ (univ : Set ℝ), (-1 : ℝ) ≠ 0 := fun _ _ ↦ by norm_num
  have h1 : EuclideanGeometry.planarSignedCurvature (angleConstructedCurve (fun _ ↦ -1) 0) θ =
      |(-1 : ℝ)| :=
    planarSignedCurvature_angleConstructedCurve_eq_abs
      isOpen_univ convex_univ (mem_univ 0) (mem_univ θ) hκ_cd hκ_ne
  norm_num at h1
  refine ⟨h1, ?_⟩
  rw [EuclideanGeometry.planarCurvature_def, h1, abs_one]

/-- Radial coordinate function written in Example 2.9 of
`arXiv:2508.13708`. -/
noncomputable def example27Radius (θ : ℝ) : ℝ :=
  -((2 : ℝ) ^ (1 / 3 : ℝ) * (√(9 * θ ^ 2 + 4) - 3 * θ) ^ (2 / 3 : ℝ) - 2) /
    ((2 : ℝ) ^ (2 / 3 : ℝ) * (√(9 * θ ^ 2 + 4) - 3 * θ) ^ (1 / 3 : ℝ))

/-- Definitional unfolding of `example27Radius`. -/
theorem example27Radius_def (θ : ℝ) :
    example27Radius θ =
      -((2 : ℝ) ^ (1 / 3 : ℝ) * (√(9 * θ ^ 2 + 4) - 3 * θ) ^ (2 / 3 : ℝ) - 2) /
        ((2 : ℝ) ^ (2 / 3 : ℝ) * (√(9 * θ ^ 2 + 4) - 3 * θ) ^ (1 / 3 : ℝ)) := rfl

/-- Plane curve formula written in Example 2.9 of
`arXiv:2508.13708`: `θ ↦ example27Radius θ • (cos θ, sin θ)`. -/
noncomputable def example27FormulaCurve (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  example27Radius θ • WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Definitional unfolding of `example27FormulaCurve`. -/
theorem example27FormulaCurve_def (θ : ℝ) :
    example27FormulaCurve θ =
      example27Radius θ • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := rfl

private lemma sqrt_nine_sq_add_four_gt (θ : ℝ) : |3 * θ| < √(9 * θ ^ 2 + 4) := by
  have hsq : (3 * θ) ^ 2 < (√(9 * θ ^ 2 + 4)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq (Real.sqrt_nonneg _))

private lemma example27_cubic_identity (θ : ℝ) :
    example27Radius θ + (1 / 3 : ℝ) * example27Radius θ ^ 3 = θ := by
  set q : ℝ := √(9 * θ ^ 2 + 4) - 3 * θ
  have hq_pos : 0 < q := sub_pos.mpr ((le_abs_self (3 * θ)).trans_lt (sqrt_nine_sq_add_four_gt θ))
  set a : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  set b : ℝ := q ^ (1 / 3 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos two_pos _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hq_pos _
  have ha2 : (2 : ℝ) ^ (2 / 3 : ℝ) = a ^ 2 := by
    have h : (2 / 3 : ℝ) = 1 / 3 + 1 / 3 := by norm_num
    rw [h, Real.rpow_add two_pos, sq]
  have hb2 : q ^ (2 / 3 : ℝ) = b ^ 2 := by
    have h : (2 / 3 : ℝ) = 1 / 3 + 1 / 3 := by norm_num
    rw [h, Real.rpow_add hq_pos, sq]
  have ha3 : a ^ 3 = 2 := by
    have h : (3 : ℝ) = (3 : ℕ) := rfl
    rw [← Real.rpow_natCast a 3, ← Real.rpow_mul two_pos.le]
    norm_num
  have hb3 : b ^ 3 = q := by
    rw [← Real.rpow_natCast b 3, ← Real.rpow_mul hq_pos.le]
    norm_num
  have hr_eq : example27Radius θ = a / b - b / a := by
    rw [example27Radius]
    change -(a * q ^ (2 / 3 : ℝ) - 2) / ((2 : ℝ) ^ (2 / 3 : ℝ) * b) = a / b - b / a
    rw [ha2, hb2, ← ha3]
    field_simp [ha_pos.ne', hb_pos.ne']
    ring
  have h_inv_q : 2 / q = (√(9 * θ ^ 2 + 4) + 3 * θ) / 2 := by
    have hq_ne : q ≠ 0 := hq_pos.ne'
    have hdiff : (√(9 * θ ^ 2 + 4) - 3 * θ) * (√(9 * θ ^ 2 + 4) + 3 * θ) = 4 := by
      have hsq : (√(9 * θ ^ 2 + 4)) ^ 2 = 9 * θ ^ 2 + 4 := Real.sq_sqrt (by positivity)
      nlinarith
    have hdiff' : q * (√(9 * θ ^ 2 + 4) + 3 * θ) = 4 := hdiff
    field_simp [hq_ne]
    linarith
  rw [hr_eq]
  have hcubic : (a / b - b / a) + (1 / 3 : ℝ) * (a / b - b / a) ^ 3 =
      (1 / 3 : ℝ) * (a ^ 3 / b ^ 3 - b ^ 3 / a ^ 3) := by
    field_simp [ha_pos.ne', hb_pos.ne']
    ring
  rw [hcubic, ha3, hb3, h_inv_q]
  simp only [q]
  ring

private lemma differentiable_example27Radius : Differentiable ℝ example27Radius := by
  intro θ
  have hinner : DifferentiableAt ℝ (fun x : ℝ ↦ 9 * x ^ 2 + 4) θ := by fun_prop
  have hsqrt : DifferentiableAt ℝ (fun x : ℝ ↦ √(9 * x ^ 2 + 4)) θ :=
    hinner.sqrt (by positivity)
  have hq : DifferentiableAt ℝ (fun x : ℝ ↦ √(9 * x ^ 2 + 4) - 3 * x) θ :=
    hsqrt.sub (by fun_prop)
  have hq_ne : √(9 * θ ^ 2 + 4) - 3 * θ ≠ 0 :=
    (sub_pos.mpr ((le_abs_self (3 * θ)).trans_lt (sqrt_nine_sq_add_four_gt θ))).ne'
  have hp2 : DifferentiableAt ℝ (fun x : ℝ ↦ (√(9 * x ^ 2 + 4) - 3 * x) ^ (2 / 3 : ℝ)) θ :=
    (hq.hasDerivAt.rpow_const (Or.inl hq_ne)).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun x : ℝ ↦ (√(9 * x ^ 2 + 4) - 3 * x) ^ (1 / 3 : ℝ)) θ :=
    (hq.hasDerivAt.rpow_const (Or.inl hq_ne)).differentiableAt
  have hden_ne : (2 : ℝ) ^ (2 / 3 : ℝ) * (√(9 * θ ^ 2 + 4) - 3 * θ) ^ (1 / 3 : ℝ) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos two_pos _).ne'
      (Real.rpow_pos_of_pos (sub_pos.mpr
        ((le_abs_self (3 * θ)).trans_lt (sqrt_nine_sq_add_four_gt θ))) _).ne'
  exact (((hp2.const_mul ((2 : ℝ) ^ (1 / 3 : ℝ))).sub_const 2).neg).div
    (hp1.const_mul ((2 : ℝ) ^ (2 / 3 : ℝ))) hden_ne

private lemma hasDerivAt_example27Radius (θ : ℝ) :
    HasDerivAt example27Radius (1 / (1 + example27Radius θ ^ 2)) θ := by
  have hd : DifferentiableAt ℝ example27Radius θ := differentiable_example27Radius θ
  have hpoly : HasDerivAt (fun x ↦ example27Radius x + (1 / 3 : ℝ) * example27Radius x ^ 3)
      (deriv example27Radius θ +
        (1 / 3 : ℝ) * (3 * example27Radius θ ^ 2 * deriv example27Radius θ)) θ :=
    hd.hasDerivAt.add ((hd.hasDerivAt.pow 3).const_mul (1 / 3 : ℝ))
  have hid : (fun x ↦ example27Radius x + (1 / 3 : ℝ) * example27Radius x ^ 3) = id :=
    funext example27_cubic_identity
  rw [hid] at hpoly
  have h1 : deriv example27Radius θ +
      (1 / 3 : ℝ) * (3 * example27Radius θ ^ 2 * deriv example27Radius θ) = 1 :=
    hpoly.unique (hasDerivAt_id θ)
  have hpos : (1 + example27Radius θ ^ 2 : ℝ) ≠ 0 := by positivity
  have hval : deriv example27Radius θ = 1 / (1 + example27Radius θ ^ 2) := by
    field_simp [hpos]
    linarith
  exact hval ▸ hd.hasDerivAt

/-- Counterexample for Example 2.9 of `arXiv:2508.13708`:
the explicit Cardano formula curve `example27FormulaCurve` has signed curvature `2` at `θ = 0`,
whereas the target curvature function `κ(s) = 1 + s²` satisfies `κ(0) = 1 ≠ 2` (see
`angleConstructedCurve_one_add_sq_vertex` for the true integral curve). -/
theorem erratum_example27_cardano_formula_curvature :
    EuclideanGeometry.planarSignedCurvature example27FormulaCurve 0 = 2 := by
  have hr0 : example27Radius 0 = 0 := by
    have hcub := example27_cubic_identity 0
    have hfac : example27Radius 0 * (1 + (1 / 3 : ℝ) * example27Radius 0 ^ 2) = 0 := by linarith
    have hpos : (1 + (1 / 3 : ℝ) * example27Radius 0 ^ 2 : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hfac).resolve_right hpos
  have hr' : ∀ θ, deriv example27Radius θ = (1 + example27Radius θ ^ 2)⁻¹ := fun θ ↦ by
    simpa [one_div] using (hasDerivAt_example27Radius θ).deriv
  have hr'0 : deriv example27Radius 0 = 1 := by simp [hr', hr0]
  have hr''0 : HasDerivAt (deriv example27Radius) 0 0 := by
    have heq : deriv example27Radius = fun θ ↦ (1 + example27Radius θ * example27Radius θ)⁻¹ := by
      ext θ; rw [hr' θ, sq]
    rw [heq]
    have hinv :=
      (((hasDerivAt_example27Radius 0).mul (hasDerivAt_example27Radius 0)).const_add 1).inv
        (by simp [hr0])
    convert hinv using 1
    simp [hr0]
  have hγ_d : ∀ θ, HasDerivAt example27FormulaCurve
      (WithLp.toLp 2 ![deriv example27Radius θ * Real.cos θ - example27Radius θ * Real.sin θ,
        deriv example27Radius θ * Real.sin θ + example27Radius θ * Real.cos θ]) θ := by
    intro θ
    have hfun : example27FormulaCurve = fun x ↦ (WithLp.toLp 2
        ![example27Radius x * Real.cos x, example27Radius x * Real.sin x] :
        EuclideanSpace ℝ (Fin 2)) := by
      ext x i; fin_cases i <;> simp [example27FormulaCurve]
    rw [hfun]
    refine hasDerivAt_fin2_toLp
      (((hasDerivAt_example27Radius θ).mul (Real.hasDerivAt_cos θ)).congr_deriv ?_)
      (((hasDerivAt_example27Radius θ).mul (Real.hasDerivAt_sin θ)).congr_deriv ?_)
    · rw [(hasDerivAt_example27Radius θ).deriv]; ring
    · rw [(hasDerivAt_example27Radius θ).deriv]
  have hγ'0 : deriv example27FormulaCurve 0 = WithLp.toLp 2 ![1, 0] := by
    rw [(hγ_d 0).deriv]
    ext i; fin_cases i <;> simp [hr0, hr'0]
  have hγ'_fun : deriv example27FormulaCurve = fun θ ↦ (WithLp.toLp 2
      ![deriv example27Radius θ * Real.cos θ - example27Radius θ * Real.sin θ,
        deriv example27Radius θ * Real.sin θ + example27Radius θ * Real.cos θ] :
      EuclideanSpace ℝ (Fin 2)) := funext fun θ ↦ (hγ_d θ).deriv
  have hγ''0 : deriv (deriv example27FormulaCurve) 0 = WithLp.toLp 2 ![0, 2] := by
    rw [hγ'_fun]
    have hd2 : HasDerivAt (fun θ ↦ (WithLp.toLp 2
        ![deriv example27Radius θ * Real.cos θ - example27Radius θ * Real.sin θ,
          deriv example27Radius θ * Real.sin θ + example27Radius θ * Real.cos θ] :
        EuclideanSpace ℝ (Fin 2))) (WithLp.toLp 2 ![0, 2]) 0 := by
      refine hasDerivAt_fin2_toLp ?_ ?_
      · convert (hr''0.mul (Real.hasDerivAt_cos 0)).sub
          ((hasDerivAt_example27Radius 0).mul (Real.hasDerivAt_sin 0)) using 1
        simp [hr0, hr'0]
      · convert (hr''0.mul (Real.hasDerivAt_sin 0)).add
          ((hasDerivAt_example27Radius 0).mul (Real.hasDerivAt_cos 0)) using 1
        simp [hr0, hr'0]
        norm_num
    exact hd2.deriv
  have hnorm1 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_fin2]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  rw [EuclideanGeometry.planarSignedCurvature_def, hγ'0, hγ''0, planarCross_fin2, hnorm1]
  simp

/-- Counterexample for Section 3 of `arXiv:2508.13708`: for the circular cylinder of radius `2`
generated by the smooth unit-speed profile curve `γ(s) = (2, s)`, the principal curvature along
the parallel circle (`u`-curve) is `principalCurvature₂ γ s u = 1 / 2`, whereas `γ₁(s) = 2 ≠ 1 / 2`.
-/
theorem erratum_section3_cylinder_principalCurvature2 (s u : ℝ) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![2, t]
    HasUnitSpeedOn γ univ ∧
      principalCurvature₂ γ s u = 1 / 2 ∧
      γ s 0 = 2 := by
  intro γ
  have hγ_d : ∀ t, HasDerivAt γ (WithLp.toLp 2 ![0, 1]) t := fun t ↦
    hasDerivAt_fin2_toLp (hasDerivAt_const t 2) (hasDerivAt_id t)
  have hunit : HasUnitSpeedOn γ univ := by
    intro t _
    rw [(hγ_d t).deriv]
    have hsq : ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_fin2]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hγ0 : γ s 0 = 2 := rfl
  have hγ'1 : deriv γ s 1 = 1 := by rw [(hγ_d s).deriv]; rfl
  refine ⟨hunit, ?_, hγ0⟩
  rw [principalCurvature₂_eq_of_unitSpeed (by rw [hγ0]; norm_num) (hunit s (mem_univ s)),
    hγ0, hγ'1]

end ErrataCounterexamples

end Papers.arxiv_2508_13708

end
