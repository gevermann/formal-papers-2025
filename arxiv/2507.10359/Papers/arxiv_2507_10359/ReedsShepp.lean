module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Laville, Théo Bertrand, "Dynamic
   off-the-grid untangling of curves by Riemannian metric", arXiv:2507.10359,
   https://arxiv.org/abs/2507.10359. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Papers.arxiv_2507_10359.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FirstVariation
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Mul
import TauCeti.Geometry.Manifold.Riemannian.Coercive

/-!
# Relaxed Reeds–Shepp Metric, Levi-Civita Connection, and Sasaki Framework (`arXiv:2507.10359`)

This module formalizes Section 3, Appendix C, and Appendix D of Bertrand and Laville, *Dynamic
off-the-grid untangling of curves by Riemannian metric* (`arXiv:2507.10359`), using only standard
Lean axioms.

## Main results

* **Metric tensor and inverse** (`reedsSheppMatrix_isSymm`, `reedsSheppQuad_bounds`,
  `reedsSheppQuad_pos`, `reedsSheppMatrix_mul_inv`, `reedsSheppInvMatrix_mul`,
  `reedsSheppMatrix_periodic`): symmetry, uniform equivalence with the Euclidean norm, positive
  definiteness, explicit contravariant inverse, and `2π`-periodicity in `θ`.
* **Rotation-sign erratum and repair** (`reedsSheppQuad_eq_rotMatrix_transpose`,
  `erratum_reedsShepp_rotation_sign`): proves the repaired conjugation identity
  `g = R_θ diag(1, ε⁻², ξ²) R_θᵀ` and gives an explicit counterexample showing that omitting the
  transpose yields `8 ≠ 2` at `ε = 1 / 2`, `ξ = 1`, `θ = π / 4`, `v = (1, 1, 0)`.
* **Analytic Riemannian structure** (`reedsSheppRiemannianMetric`,
  `reedsSheppRiemannianMetric_inner`): packages the relaxed Reeds–Shepp tensor as a genuine
  `Bundle.ContMDiffRiemannianMetric` of regularity `ω` on `EuclideanSpace ℝ (Fin 3)`.
* **Levi-Civita Christoffel symbols and geodesic equation** (`reedsSheppChristoffel`, all 7
  nonzero formulas and vanishing of the remaining entries, plus `geodesic_eulerLagrange_iff`).
* **Riemannian optimization and Sasaki metric** (`reedsSheppRiemannianGrad`,
  `reedsSheppBilin_riemannianGrad`, `riemannianGradDescentStep`, `sasakiInner`, and
  `sasakiPenalizedEnergy` with vanishing penalty along piecewise-geodesic trajectories).
-/

public section

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2507_10359

/-! ### Relaxed Reeds–Shepp metric tensor, inverse, and norm equivalence -/

/-- The relaxed Reeds–Shepp metric tensor matrix `g_{ij}(θ)` is symmetric. -/
theorem reedsSheppMatrix_isSymm (ε ξ θ : ℝ) :
    (reedsSheppMatrix ε ξ θ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reedsSheppMatrix_def, Matrix.transpose_apply]

/-- The relaxed Reeds–Shepp bilinear form `g_p(v, w)` is symmetric in `v` and `w`. -/
theorem reedsSheppBilin_symm (ε ξ θ : ℝ) (v w : EuclideanSpace ℝ (Fin 3)) :
    reedsSheppBilin ε ξ θ v w = reedsSheppBilin ε ξ θ w v := by
  simp only [reedsSheppBilin_def, reedsSheppMatrix_def, Fin.sum_univ_three, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one]
  ring

/-- The relaxed Reeds–Shepp quadratic form is everywhere nonnegative. -/
theorem reedsSheppQuad_nonneg (ε ξ θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ reedsSheppQuad ε ξ θ v := by
  rw [reedsSheppQuad_eq_reedsSheppFormula, reedsSheppFormula_def]
  positivity

/-- The lower equivalence constant `min(1, min(ε⁻², ξ²))` is strictly positive for `ε, ξ > 0`. -/
theorem reedsSheppQuad_lower_const_pos {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) :
    0 < min 1 (min (ε⁻¹ ^ 2) (ξ ^ 2)) :=
  lt_min zero_lt_one (lt_min (by positivity) (by positivity))

/-- Uniform equivalence between the relaxed Reeds–Shepp quadratic form and the Euclidean squared
norm on `ℝ³`, independent of the angle `θ`. -/
theorem reedsSheppQuad_bounds (ε ξ θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    min 1 (min (ε⁻¹ ^ 2) (ξ ^ 2)) * ‖v‖ ^ 2 ≤ reedsSheppQuad ε ξ θ v ∧
      reedsSheppQuad ε ξ θ v ≤ max 1 (max (ε⁻¹ ^ 2) (ξ ^ 2)) * ‖v‖ ^ 2 := by
  rw [reedsSheppQuad_eq_reedsSheppFormula, reedsSheppFormula_def]
  set a := (v 0 * Real.cos θ + v 1 * Real.sin θ) ^ 2
  set b := (v 0 * Real.sin θ - v 1 * Real.cos θ) ^ 2
  set c := v 2 ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hc : 0 ≤ c := sq_nonneg _
  have hnorm : ‖v‖ ^ 2 = a + b + c := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, a, b, c]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  rw [hnorm]
  set m := min 1 (min (ε⁻¹ ^ 2) (ξ ^ 2))
  set M := max 1 (max (ε⁻¹ ^ 2) (ξ ^ 2))
  have hm1 : m ≤ 1 := min_le_left _ _
  have hm2 : m ≤ ε⁻¹ ^ 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm3 : m ≤ ξ ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : ε⁻¹ ^ 2 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM3 : ξ ^ 2 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  constructor
  · nlinarith
  · nlinarith

/-- For `ε, ξ > 0`, the relaxed Reeds–Shepp quadratic form is strictly positive on nonzero tangent
vectors. -/
theorem reedsSheppQuad_pos {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) (θ : ℝ)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    0 < reedsSheppQuad ε ξ θ v := by
  have hlow := (reedsSheppQuad_bounds ε ξ θ v).1
  have hm : 0 < min 1 (min (ε⁻¹ ^ 2) (ξ ^ 2)) := reedsSheppQuad_lower_const_pos hε hξ
  have hvn : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
  exact lt_of_lt_of_le (mul_pos hm hvn) hlow

/-- `reedsSheppInvMatrix ε ξ θ` is a right inverse of `reedsSheppMatrix ε ξ θ`. -/
theorem reedsSheppMatrix_mul_inv {ε ξ : ℝ} (hε : ε ≠ 0) (hξ : ξ ≠ 0) (θ : ℝ) :
    reedsSheppMatrix ε ξ θ * reedsSheppInvMatrix ε ξ θ = 1 := by
  ext i j
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hsq : (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 = 1 := by rw [hcs]; ring
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, reedsSheppMatrix_def, reedsSheppInvMatrix_def]
  · field_simp
    linear_combination ε ^ 2 * hsq
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    linear_combination ε ^ 2 * hsq
  · field_simp

/-- `reedsSheppInvMatrix ε ξ θ` is a left inverse of `reedsSheppMatrix ε ξ θ`. -/
theorem reedsSheppInvMatrix_mul {ε ξ : ℝ} (hε : ε ≠ 0) (hξ : ξ ≠ 0) (θ : ℝ) :
    reedsSheppInvMatrix ε ξ θ * reedsSheppMatrix ε ξ θ = 1 := by
  have h := congrArg Matrix.transpose (reedsSheppMatrix_mul_inv hε hξ θ)
  rw [Matrix.transpose_mul, Matrix.transpose_one, (reedsSheppMatrix_isSymm ε ξ θ).eq] at h
  have hinvSymm : (reedsSheppInvMatrix ε ξ θ).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reedsSheppInvMatrix_def, Matrix.transpose_apply]
  rw [hinvSymm.eq] at h
  exact h

/-- The relaxed Reeds–Shepp metric tensor is `2π`-periodic in `θ`, hence descends to `ℝ² × S¹`. -/
theorem reedsSheppMatrix_periodic (ε ξ θ : ℝ) :
    reedsSheppMatrix ε ξ (θ + 2 * Real.pi) = reedsSheppMatrix ε ξ θ := by
  simp only [reedsSheppMatrix_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-! ### Erratum 1: rotation-matrix sign in the diagonalized Reeds–Shepp formula -/

/-- The `3 × 3` block-diagonal rotation matrix `diag(R_θ, 1)` acting by rotation by `θ` in the
`(x, y)` plane and fixing `θ`. -/
def rotMatrix3 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0;
     Real.sin θ, Real.cos θ, 0;
     0, 0, 1]

theorem rotMatrix3_def (θ : ℝ) :
    rotMatrix3 θ =
      !![Real.cos θ, -Real.sin θ, 0;
         Real.sin θ, Real.cos θ, 0;
         0, 0, 1] := by
  rfl

/-- The diagonal metric tensor `diag(1, ε⁻², ξ²)` in the moving frame `(e_θ, e_θ^⊥, ∂_θ)`. -/
def reedsSheppDiag (ε ξ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, ε⁻¹ ^ 2, ξ ^ 2]

theorem reedsSheppDiag_def (ε ξ : ℝ) :
    reedsSheppDiag ε ξ = Matrix.diagonal ![1, ε⁻¹ ^ 2, ξ ^ 2] := by
  rfl

/-- Repaired matrix conjugation identity: `g(θ) = R_θ diag(1, ε⁻², ξ²) R_θᵀ`, corresponding to
evaluating the diagonal quadratic form on `R_θᵀ v` rather than `R_θ v`. -/
theorem reedsSheppMatrix_eq_rotMatrix_mul_diag_mul_transpose (ε ξ θ : ℝ) :
    reedsSheppMatrix ε ξ θ = rotMatrix3 θ * reedsSheppDiag ε ξ * (rotMatrix3 θ)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      reedsSheppMatrix_def, rotMatrix3_def, reedsSheppDiag_def] <;>
    ring

/-- Repaired quadratic-form identity using the transposed rotation `R_θᵀ`:
`g_p(v, v) = ⟨R_θᵀ v, diag(1, ε⁻², ξ²) R_θᵀ v⟩`. -/
theorem reedsSheppQuad_eq_rotMatrix_transpose (ε ξ θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    reedsSheppQuad ε ξ θ v =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (rotMatrix3 θ * reedsSheppDiag ε ξ * (rotMatrix3 θ)ᵀ) i j * v i * v j := by
  rw [reedsSheppQuad_def, reedsSheppBilin_def,
    reedsSheppMatrix_eq_rotMatrix_mul_diag_mul_transpose]

/-- Rotation-sign counterexample: at `ε = 1 / 2`, `ξ = 1`, `θ = π / 4`, and `v = (1, 1, 0)`,
the un-transposed expression `⟨R_θ v, diag(1, ε⁻², ξ²) R_θ v⟩` evaluates to `8`, whereas the
defining relaxed Reeds–Shepp formula evaluates to `2`, so the two disagree. -/
theorem erratum_reedsShepp_rotation_sign :
    let v : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 1, 0]
    let R := rotMatrix3 (Real.pi / 4)
    let D := reedsSheppDiag (1 / 2) 1
    (∑ i : Fin 3, (R.mulVec v) i * (D.mulVec (R.mulVec v)) i) = 8 ∧
      reedsSheppFormula (1 / 2) 1 (Real.pi / 4) v = 2 ∧
      (∑ i : Fin 3, (R.mulVec v) i * (D.mulVec (R.mulVec v)) i) ≠
        reedsSheppFormula (1 / 2) 1 (Real.pi / 4) v := by
  intro v R D
  have hcos : Real.cos (Real.pi / 4) = √2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin (Real.pi / 4) = √2 / 2 := Real.sin_pi_div_four
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hv0 : v 0 = 1 := rfl
  have hv1 : v 1 = 1 := rfl
  have hv2 : v 2 = 0 := rfl
  have h1 : (∑ i : Fin 3, (R.mulVec v) i * (D.mulVec (R.mulVec v)) i) = 8 := by
    simp only [R, D, rotMatrix3_def, reedsSheppDiag_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.isValue, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, ↓reduceIte, Fin.reduceEq, hv0, hv1, hv2, hcos, hsin]
    nlinarith [hsq]
  have h2 : reedsSheppFormula (1 / 2) 1 (Real.pi / 4) v = 2 := by
    simp only [reedsSheppFormula_def, hv0, hv1, hv2, hcos, hsin]
    nlinarith [hsq]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-! ### Analytic `ContMDiffRiemannianMetric` on `EuclideanSpace ℝ (Fin 3)` -/

/-- The constant coordinate bilinear form `(v, w) ↦ v i * w j` on `ℝ³`. -/
private def bilCoord (i j : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) j)

/-- The relaxed Reeds–Shepp bilinear form as a continuous bilinear map on `ℝ³`. -/
private def reedsSheppForm (ε ξ θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (Real.cos θ ^ 2 + ε⁻¹ ^ 2 * Real.sin θ ^ 2) • bilCoord 0 0 +
    ((1 - ε⁻¹ ^ 2) * Real.cos θ * Real.sin θ) • (bilCoord 0 1 + bilCoord 1 0) +
    (Real.sin θ ^ 2 + ε⁻¹ ^ 2 * Real.cos θ ^ 2) • bilCoord 1 1 +
    (ξ ^ 2) • bilCoord 2 2

private theorem reedsSheppForm_apply (ε ξ θ : ℝ) (v w : EuclideanSpace ℝ (Fin 3)) :
    reedsSheppForm ε ξ θ v w = reedsSheppBilin ε ξ θ v w := by
  simp [reedsSheppForm, bilCoord, reedsSheppBilin_def, reedsSheppMatrix_def, Fin.sum_univ_three]
  ring

private theorem contDiff_reedsSheppForm (ε ξ : ℝ) :
    ContDiff ℝ ω fun p : EuclideanSpace ℝ (Fin 3) ↦ reedsSheppForm ε ξ (p 2) := by
  have h1d : ContDiff ℝ ω fun θ : ℝ ↦ reedsSheppForm ε ξ θ := by
    have hcos : ContDiff ℝ ω Real.cos := Real.contDiff_cos
    have hsin : ContDiff ℝ ω Real.sin := Real.contDiff_sin
    have h00 : ContDiff ℝ ω fun θ : ℝ ↦ Real.cos θ ^ 2 + ε⁻¹ ^ 2 * Real.sin θ ^ 2 :=
      (hcos.pow 2).add (contDiff_const.mul (hsin.pow 2))
    have h01 : ContDiff ℝ ω fun θ : ℝ ↦ (1 - ε⁻¹ ^ 2) * Real.cos θ * Real.sin θ :=
      (contDiff_const.mul hcos).mul hsin
    have h11 : ContDiff ℝ ω fun θ : ℝ ↦ Real.sin θ ^ 2 + ε⁻¹ ^ 2 * Real.cos θ ^ 2 :=
      (hsin.pow 2).add (contDiff_const.mul (hcos.pow 2))
    exact (((h00.smul contDiff_const).add (h01.smul contDiff_const)).add
      (h11.smul contDiff_const)).add contDiff_const
  exact h1d.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

private theorem isCoercive_reedsSheppForm {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) (θ : ℝ) :
    IsCoercive (reedsSheppForm ε ξ θ) := by
  refine ⟨min 1 (min (ε⁻¹ ^ 2) (ξ ^ 2)), reedsSheppQuad_lower_const_pos hε hξ, fun v ↦ ?_⟩
  rw [reedsSheppForm_apply, ← reedsSheppQuad_def, mul_assoc, ← sq]
  exact (reedsSheppQuad_bounds ε ξ θ v).1

/-- The relaxed Reeds–Shepp metric packaged as a genuine real-analytic
`Bundle.ContMDiffRiemannianMetric` on `EuclideanSpace ℝ (Fin 3)`. -/
def reedsSheppRiemannianMetric {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ω
      (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
  TauCeti.coerciveRiemannianMetric
    (fun p : EuclideanSpace ℝ (Fin 3) ↦ reedsSheppForm ε ξ (p 2))
    (contDiff_reedsSheppForm ε ξ)
    (fun p v w ↦ by rw [reedsSheppForm_apply, reedsSheppForm_apply, reedsSheppBilin_symm])
    (fun p ↦ isCoercive_reedsSheppForm hε hξ (p 2))

/-- The inner product of `reedsSheppRiemannianMetric` at `p = (x, y, θ)` coincides with
`reedsSheppBilin ε ξ (p 2)`. -/
@[simp]
theorem reedsSheppRiemannianMetric_inner {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ)
    (p : EuclideanSpace ℝ (Fin 3))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    (reedsSheppRiemannianMetric hε hξ).inner p v w = reedsSheppBilin ε ξ (p 2) v w := by
  rw [reedsSheppRiemannianMetric, TauCeti.coerciveRiemannianMetric_inner, reedsSheppForm_apply]
  rfl

/-! ### Levi-Civita Christoffel symbols (Appendix C) and geodesic equation -/

/-- Coordinate partial derivative `∂_{x^m} g_{ab}` of the relaxed Reeds–Shepp metric tensor
(which depends only on `x^2 = θ`). -/
def reedsSheppPartialG (ε ξ θ : ℝ) (m a b : Fin 3) : ℝ :=
  if m = 2 then deriv (fun s ↦ reedsSheppMatrix ε ξ s a b) θ else 0

theorem reedsSheppPartialG_def (ε ξ θ : ℝ) (m a b : Fin 3) :
    reedsSheppPartialG ε ξ θ m a b =
      if m = 2 then deriv (fun s ↦ reedsSheppMatrix ε ξ s a b) θ else 0 := by
  rfl

/-- The coordinate Levi-Civita Christoffel symbol
`Γ^k_{ij} = (1 / 2) ∑_l g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`
of the relaxed Reeds–Shepp metric tensor. -/
def reedsSheppChristoffel (ε ξ θ : ℝ) (k i j : Fin 3) : ℝ :=
  (1 / 2) * ∑ l : Fin 3, reedsSheppInvMatrix ε ξ θ k l *
    (reedsSheppPartialG ε ξ θ i j l + reedsSheppPartialG ε ξ θ j i l -
      reedsSheppPartialG ε ξ θ l i j)

theorem reedsSheppChristoffel_def (ε ξ θ : ℝ) (k i j : Fin 3) :
    reedsSheppChristoffel ε ξ θ k i j =
      (1 / 2) * ∑ l : Fin 3, reedsSheppInvMatrix ε ξ θ k l *
        (reedsSheppPartialG ε ξ θ i j l + reedsSheppPartialG ε ξ θ j i l -
          reedsSheppPartialG ε ξ θ l i j) := by
  rfl

/-- The Levi-Civita Christoffel symbols are torsion-free (`Γ^k_{ij} = Γ^k_{ji}`). -/
theorem reedsSheppChristoffel_symm (ε ξ θ : ℝ) (k i j : Fin 3) :
    reedsSheppChristoffel ε ξ θ k i j = reedsSheppChristoffel ε ξ θ k j i := by
  simp only [reedsSheppChristoffel_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsym : reedsSheppPartialG ε ξ θ l i j = reedsSheppPartialG ε ξ θ l j i := by
    simp only [reedsSheppPartialG_def]
    split_ifs
    · congr 1
      ext s
      exact (reedsSheppMatrix_isSymm ε ξ s).apply j i
    · rfl
  rw [hsym]
  ring

private theorem deriv_g00 (ε ξ θ : ℝ) :
    deriv (fun s ↦ reedsSheppMatrix ε ξ s 0 0) θ =
      2 * (ε⁻¹ ^ 2 - 1) * Real.cos θ * Real.sin θ := by
  have hfn : (fun s ↦ reedsSheppMatrix ε ξ s 0 0) =
      fun s ↦ Real.cos s * Real.cos s + ε⁻¹ ^ 2 * (Real.sin s * Real.sin s) := by
    ext s
    simp only [reedsSheppMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, sq]
  rw [hfn]
  have h1 : HasDerivAt (fun s ↦ Real.cos s * Real.cos s)
      (-Real.sin θ * Real.cos θ + Real.cos θ * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).mul (Real.hasDerivAt_cos θ)
  have h2 : HasDerivAt (fun s ↦ ε⁻¹ ^ 2 * (Real.sin s * Real.sin s))
      (ε⁻¹ ^ 2 * (Real.cos θ * Real.sin θ + Real.sin θ * Real.cos θ)) θ :=
    ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)).const_mul (ε⁻¹ ^ 2)
  have hsum : HasDerivAt
      (fun s ↦ Real.cos s * Real.cos s + ε⁻¹ ^ 2 * (Real.sin s * Real.sin s)) _ θ :=
    h1.add h2
  rw [hsum.deriv]
  ring

private theorem deriv_g01 (ε ξ θ : ℝ) :
    deriv (fun s ↦ reedsSheppMatrix ε ξ s 0 1) θ =
      (1 - ε⁻¹ ^ 2) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
  have hfn : (fun s ↦ reedsSheppMatrix ε ξ s 0 1) =
      fun s ↦ (1 - ε⁻¹ ^ 2) * (Real.cos s * Real.sin s) := by
    ext s
    simp only [reedsSheppMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hfn]
  have hprod : HasDerivAt (fun s ↦ Real.cos s * Real.sin s)
      (-Real.sin θ * Real.sin θ + Real.cos θ * Real.cos θ) θ :=
    (Real.hasDerivAt_cos θ).mul (Real.hasDerivAt_sin θ)
  rw [(hprod.const_mul (1 - ε⁻¹ ^ 2)).deriv]
  ring

private theorem deriv_g10 (ε ξ θ : ℝ) :
    deriv (fun s ↦ reedsSheppMatrix ε ξ s 1 0) θ =
      (1 - ε⁻¹ ^ 2) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
  have hfn : (fun s ↦ reedsSheppMatrix ε ξ s 1 0) = fun s ↦ reedsSheppMatrix ε ξ s 0 1 := by
    ext s
    exact (reedsSheppMatrix_isSymm ε ξ s).apply 0 1
  rw [hfn, deriv_g01]

private theorem deriv_g11 (ε ξ θ : ℝ) :
    deriv (fun s ↦ reedsSheppMatrix ε ξ s 1 1) θ =
      2 * (1 - ε⁻¹ ^ 2) * Real.cos θ * Real.sin θ := by
  have hfn : (fun s ↦ reedsSheppMatrix ε ξ s 1 1) =
      fun s ↦ Real.sin s * Real.sin s + ε⁻¹ ^ 2 * (Real.cos s * Real.cos s) := by
    ext s
    simp only [reedsSheppMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, sq]
  rw [hfn]
  have h1 : HasDerivAt (fun s ↦ Real.sin s * Real.sin s)
      (Real.cos θ * Real.sin θ + Real.sin θ * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)
  have h2 : HasDerivAt (fun s ↦ ε⁻¹ ^ 2 * (Real.cos s * Real.cos s))
      (ε⁻¹ ^ 2 * (-Real.sin θ * Real.cos θ + Real.cos θ * (-Real.sin θ))) θ :=
    ((Real.hasDerivAt_cos θ).mul (Real.hasDerivAt_cos θ)).const_mul (ε⁻¹ ^ 2)
  have hsum : HasDerivAt
      (fun s ↦ Real.sin s * Real.sin s + ε⁻¹ ^ 2 * (Real.cos s * Real.cos s)) _ θ :=
    h1.add h2
  rw [hsum.deriv]
  ring

private theorem deriv_g_zero_of_two (ε ξ θ : ℝ) (a b : Fin 3) (h : a = 2 ∨ b = 2) :
    deriv (fun s ↦ reedsSheppMatrix ε ξ s a b) θ = 0 := by
  rcases h with rfl | rfl
  · fin_cases b <;> simp [reedsSheppMatrix_def]
  · fin_cases a <;> simp [reedsSheppMatrix_def]

private theorem reedsSheppChristoffel_planar_θ (ε ξ θ : ℝ) {k i : Fin 3}
    (hk : k ≠ 2) (hi : i ≠ 2) :
    reedsSheppChristoffel ε ξ θ k i 2 =
      (1 / 2) * (reedsSheppInvMatrix ε ξ θ k 0 * deriv (fun s ↦ reedsSheppMatrix ε ξ s i 0) θ +
        reedsSheppInvMatrix ε ξ θ k 1 * deriv (fun s ↦ reedsSheppMatrix ε ξ s i 1) θ) := by
  have hinv2 : reedsSheppInvMatrix ε ξ θ k 2 = 0 := by
    fin_cases k
    · simp [reedsSheppInvMatrix_def]
    · simp [reedsSheppInvMatrix_def]
    · exact absurd rfl hk
  simp only [reedsSheppChristoffel_def, reedsSheppPartialG_def, Fin.sum_univ_three, Fin.isValue,
    hi, hinv2, ↓reduceIte, zero_mul, add_zero, zero_add, sub_zero, Fin.reduceEq]

private theorem reedsSheppChristoffel_θ_planar (ε ξ θ : ℝ) {i j : Fin 3}
    (hi : i ≠ 2) (hj : j ≠ 2) :
    reedsSheppChristoffel ε ξ θ 2 i j =
      -(1 / 2) * ξ⁻¹ ^ 2 * deriv (fun s ↦ reedsSheppMatrix ε ξ s i j) θ := by
  simp only [reedsSheppChristoffel_def, reedsSheppPartialG_def, Fin.sum_univ_three,
    reedsSheppInvMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    hi, hj, ↓reduceIte]
  ring

/-- Christoffel symbol `Γ^x_{x,θ}` of the relaxed Reeds–Shepp Levi-Civita connection. -/
theorem reedsSheppChristoffel_x_x_θ {ε : ℝ} (hε : ε ≠ 0) (ξ θ : ℝ) :
    reedsSheppChristoffel ε ξ θ 0 0 2 =
      -(1 / (2 * ε ^ 2)) * (ε ^ 4 - 1) * Real.cos θ * Real.sin θ := by
  have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  rw [reedsSheppChristoffel_planar_θ ε ξ θ (by decide) (by decide), deriv_g00, deriv_g01]
  simp only [reedsSheppInvMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  rw [hs]
  ring

/-- Christoffel symbol `Γ^x_{y,θ}` of the relaxed Reeds–Shepp Levi-Civita connection. -/
theorem reedsSheppChristoffel_x_y_θ {ε : ℝ} (hε : ε ≠ 0) (ξ θ : ℝ) :
    reedsSheppChristoffel ε ξ θ 0 1 2 =
      -(1 / (2 * ε ^ 2)) * (ε ^ 4 - (ε ^ 4 - 1) * Real.cos θ ^ 2 - ε ^ 2) := by
  have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  rw [reedsSheppChristoffel_planar_θ ε ξ θ (by decide) (by decide), deriv_g10, deriv_g11]
  simp only [reedsSheppInvMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  rw [hs]
  ring

/-- Christoffel symbol `Γ^y_{x,θ}` of the relaxed Reeds–Shepp Levi-Civita connection. -/
theorem reedsSheppChristoffel_y_x_θ {ε : ℝ} (hε : ε ≠ 0) (ξ θ : ℝ) :
    reedsSheppChristoffel ε ξ θ 1 0 2 =
      (1 / (2 * ε ^ 2)) * ((ε ^ 4 - 1) * Real.cos θ ^ 2 - ε ^ 2 + 1) := by
  have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  rw [reedsSheppChristoffel_planar_θ ε ξ θ (by decide) (by decide), deriv_g00, deriv_g01]
  simp only [reedsSheppInvMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  rw [hs]
  ring

/-- Christoffel symbol `Γ^y_{y,θ}` of the relaxed Reeds–Shepp Levi-Civita connection. -/
theorem reedsSheppChristoffel_y_y_θ {ε : ℝ} (hε : ε ≠ 0) (ξ θ : ℝ) :
    reedsSheppChristoffel ε ξ θ 1 1 2 =
      ((ε ^ 4 - 1) / (2 * ε ^ 2)) * Real.cos θ * Real.sin θ := by
  have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  rw [reedsSheppChristoffel_planar_θ ε ξ θ (by decide) (by decide), deriv_g10, deriv_g11]
  simp only [reedsSheppInvMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  rw [hs]
  ring

/-- Christoffel symbol `Γ^θ_{x,x}` of the relaxed Reeds–Shepp Levi-Civita connection. -/
theorem reedsSheppChristoffel_θ_x_x {ε ξ : ℝ} (hε : ε ≠ 0) (hξ : ξ ≠ 0) (θ : ℝ) :
    reedsSheppChristoffel ε ξ θ 2 0 0 =
      ((ε ^ 2 - 1) / (ε ^ 2 * ξ ^ 2)) * Real.cos θ * Real.sin θ := by
  rw [reedsSheppChristoffel_θ_planar ε ξ θ (by decide) (by decide), deriv_g00]
  field_simp
  ring

/-- Christoffel symbol `Γ^θ_{x,y}` of the relaxed Reeds–Shepp Levi-Civita connection. -/
theorem reedsSheppChristoffel_θ_x_y {ε ξ : ℝ} (hε : ε ≠ 0) (hξ : ξ ≠ 0) (θ : ℝ) :
    reedsSheppChristoffel ε ξ θ 2 0 1 =
      -(1 / (2 * ε ^ 2 * ξ ^ 2)) * (2 * (ε ^ 2 - 1) * Real.cos θ ^ 2 - ε ^ 2 + 1) := by
  have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  rw [reedsSheppChristoffel_θ_planar ε ξ θ (by decide) (by decide), deriv_g01]
  field_simp
  rw [hs]
  ring

/-- Christoffel symbol `Γ^θ_{y,y}` of the relaxed Reeds–Shepp Levi-Civita connection. -/
theorem reedsSheppChristoffel_θ_y_y {ε ξ : ℝ} (hε : ε ≠ 0) (hξ : ξ ≠ 0) (θ : ℝ) :
    reedsSheppChristoffel ε ξ θ 2 1 1 =
      -((ε ^ 2 - 1) / (ε ^ 2 * ξ ^ 2)) * Real.cos θ * Real.sin θ := by
  rw [reedsSheppChristoffel_θ_planar ε ξ θ (by decide) (by decide), deriv_g11]
  field_simp

/-- Vanishing of the remaining 11 independent Christoffel symbols (all 27 symbols are determined
together with `reedsSheppChristoffel_symm` and the 7 nonzero formulas above). -/
theorem reedsSheppChristoffel_vanishing (ε ξ θ : ℝ) :
    reedsSheppChristoffel ε ξ θ 0 0 0 = 0 ∧
    reedsSheppChristoffel ε ξ θ 0 0 1 = 0 ∧
    reedsSheppChristoffel ε ξ θ 0 1 1 = 0 ∧
    reedsSheppChristoffel ε ξ θ 0 2 2 = 0 ∧
    reedsSheppChristoffel ε ξ θ 1 0 0 = 0 ∧
    reedsSheppChristoffel ε ξ θ 1 0 1 = 0 ∧
    reedsSheppChristoffel ε ξ θ 1 1 1 = 0 ∧
    reedsSheppChristoffel ε ξ θ 1 2 2 = 0 ∧
    reedsSheppChristoffel ε ξ θ 2 0 2 = 0 ∧
    reedsSheppChristoffel ε ξ θ 2 1 2 = 0 ∧
    reedsSheppChristoffel ε ξ θ 2 2 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [reedsSheppChristoffel_def, reedsSheppPartialG_def, Fin.sum_univ_three,
      reedsSheppInvMatrix_def, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      ↓reduceIte, Fin.reduceEq,
      deriv_g_zero_of_two ε ξ θ 0 2 (Or.inr rfl),
      deriv_g_zero_of_two ε ξ θ 1 2 (Or.inr rfl),
      deriv_g_zero_of_two ε ξ θ 2 0 (Or.inl rfl),
      deriv_g_zero_of_two ε ξ θ 2 1 (Or.inl rfl),
      deriv_g_zero_of_two ε ξ θ 2 2 (Or.inl rfl)] <;>
    ring

/-- **Geodesic Euler–Lagrange equation**: on any boundaryless `C^n` (`2 ≤ n`) Riemannian manifold,
a `C^n` curve `γ` is a critical point of the kinetic energy functional on `[a, b]` if and only if
it is `C²` on `(a, b)` and satisfies the coordinate geodesic ODE `u'' + Γ(u', u') = 0` in the
chart at each point. -/
theorem geodesic_eulerLagrange_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ∞} [IsManifold I 2 M] [IsManifold I n M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {a b : ℝ} (hn : 2 ≤ n)
    (hγ : ∀ t ∈ Set.uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) :
    TauCeti.Manifold.IsEnergyCritical I n γ a b ↔
      ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ (Set.uIoo a b) ∧
        ∀ r ∈ Set.uIoo a b,
          derivWithin (derivWithin (extChartAt I (γ r) ∘ γ) (Set.uIoo a b)) (Set.uIoo a b) r +
            TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E)
              ((CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOn
                (s := (trivializationAt E (TangentSpace I) (γ r)).baseSet)) (γ r)
              (derivWithin (extChartAt I (γ r) ∘ γ) (Set.uIoo a b) r)
              (derivWithin (extChartAt I (γ r) ∘ γ) (Set.uIoo a b) r) = 0 := by
  have hu : UniqueDiffOn ℝ (Set.uIoo a b) := isOpen_Ioo.uniqueDiffOn
  exact (TauCeti.Manifold.isEnergyCritical_iff_isGeodesicCurveOn hn hγ).trans
    (TauCeti.Manifold.isGeodesicCurveOn_iff_chart hu)

/-! ### Appendix D: Riemannian gradient, gradient descent, Sasaki metric, and penalized energy -/

/-- The Riemannian gradient `grad f = g⁻¹ grad_ℝ f` in relaxed Reeds–Shepp coordinates. -/
def reedsSheppRiemannianGrad (ε ξ θ : ℝ) (gradEucl : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ((reedsSheppInvMatrix ε ξ θ).mulVec gradEucl)

theorem reedsSheppRiemannianGrad_def (ε ξ θ : ℝ) (gradEucl : EuclideanSpace ℝ (Fin 3)) :
    reedsSheppRiemannianGrad ε ξ θ gradEucl =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ((reedsSheppInvMatrix ε ξ θ).mulVec gradEucl) := by
  rfl

/-- Metric compatibility of the Riemannian gradient: `g_p(g⁻¹ v, w) = ⟨v, w⟩_ℝ³`. -/
theorem reedsSheppBilin_riemannianGrad {ε ξ : ℝ} (hε : ε ≠ 0) (hξ : ξ ≠ 0) (θ : ℝ)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    reedsSheppBilin ε ξ θ (reedsSheppRiemannianGrad ε ξ θ v) w = inner ℝ v w := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hsq : (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 = 1 := by rw [hcs]; ring
  have hgrad : ∀ i : Fin 3,
      reedsSheppRiemannianGrad ε ξ θ v i = (reedsSheppInvMatrix ε ξ θ *ᵥ v) i := fun _ ↦ rfl
  rw [reedsSheppBilin_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [hgrad, Fin.sum_univ_three, reedsSheppMatrix_def, reedsSheppInvMatrix_def,
    Matrix.mulVec, dotProduct, star_trivial, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  field_simp
  linear_combination (v 0 * w 0 + v 1 * w 1) * ε ^ 2 * ξ ^ 2 * hsq

section RiemannianGD

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- One iteration of Riemannian gradient descent: `x ↦ Exp_x(-η ∇_M f(x))`. -/
def riemannianGradDescentStep (f : M → ℝ) (η : ℝ) (x : M) : M :=
  TauCeti.Manifold.riemannianExp I M x (-η • TauCeti.Manifold.mgradient I f x)

theorem riemannianGradDescentStep_def (f : M → ℝ) (η : ℝ) (x : M) :
    riemannianGradDescentStep I M f η x =
      TauCeti.Manifold.riemannianExp I M x (-η • TauCeti.Manifold.mgradient I f x) := by
  rfl

/-- A zero step size leaves the iterate fixed. -/
theorem riemannianGradDescentStep_zero_step [I.Boundaryless] [T2Space M]
    (f : M → ℝ) (x : M) :
    riemannianGradDescentStep I M f 0 x = x := by
  rw [riemannianGradDescentStep_def, neg_zero, zero_smul, TauCeti.Manifold.riemannianExp_zero]

end RiemannianGD

section Sasaki

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Horizontal lift `X ↦ X^h` into the horizontal-vertical splitting `H_{(p,u)} ⊕ V_{(p,u)}`. -/
def horizontalLift {p : M} (X : TangentSpace I p) : TangentSpace I p × TangentSpace I p :=
  (X, 0)

theorem horizontalLift_def {p : M} (X : TangentSpace I p) :
    horizontalLift I X = (X, 0) := by
  rfl

/-- Vertical lift `X ↦ X^v` into the horizontal-vertical splitting `H_{(p,u)} ⊕ V_{(p,u)}`. -/
def verticalLift {p : M} (X : TangentSpace I p) : TangentSpace I p × TangentSpace I p :=
  (0, X)

theorem verticalLift_def {p : M} (X : TangentSpace I p) :
    verticalLift I X = (0, X) := by
  rfl

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The Sasaki inner product on `T_{(p,u)}(TM) ≅ T_p M × T_p M` induced by the base Riemannian
metric `g_p`. -/
def sasakiInner (p : M) (Z₁ Z₂ : TangentSpace I p × TangentSpace I p) : ℝ :=
  inner ℝ Z₁.1 Z₂.1 + inner ℝ Z₁.2 Z₂.2

theorem sasakiInner_def (p : M) (Z₁ Z₂ : TangentSpace I p × TangentSpace I p) :
    sasakiInner I p Z₁ Z₂ = inner ℝ Z₁.1 Z₂.1 + inner ℝ Z₁.2 Z₂.2 := by
  rfl

/-- Horizontal preservation of the base metric by the Sasaki inner product:
`g^S(X^h, Y^h) = g_p(X, Y)`. -/
@[simp]
theorem sasakiInner_horizontal (p : M) (X Y : TangentSpace I p) :
    sasakiInner I p (horizontalLift I X) (horizontalLift I Y) = inner ℝ X Y := by
  simp [sasakiInner_def, horizontalLift_def]

/-- Vertical preservation of the base metric by the Sasaki inner product:
`g^S(X^v, Y^v) = g_p(X, Y)`. -/
@[simp]
theorem sasakiInner_vertical (p : M) (X Y : TangentSpace I p) :
    sasakiInner I p (verticalLift I X) (verticalLift I Y) = inner ℝ X Y := by
  simp [sasakiInner_def, verticalLift_def]

/-- Orthogonality of horizontal and vertical subspaces under the Sasaki inner product:
`g^S(X^h, Y^v) = 0`. -/
@[simp]
theorem sasakiInner_horizontal_vertical (p : M) (X Y : TangentSpace I p) :
    sasakiInner I p (horizontalLift I X) (verticalLift I Y) = 0 := by
  simp [sasakiInner_def, horizontalLift_def, verticalLift_def]

/-- The Sasaki inner product is symmetric. -/
theorem sasakiInner_symm (p : M) (Z₁ Z₂ : TangentSpace I p × TangentSpace I p) :
    sasakiInner I p Z₁ Z₂ = sasakiInner I p Z₂ Z₁ := by
  simp only [sasakiInner_def, real_inner_comm]

/-- The Sasaki quadratic form is nonnegative. -/
theorem sasakiInner_self_nonneg (p : M) (Z : TangentSpace I p × TangentSpace I p) :
    0 ≤ sasakiInner I p Z Z := by
  rw [sasakiInner_def]
  exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg

/-- The Sasaki quadratic form is strictly positive on nonzero tangent vectors. -/
theorem sasakiInner_self_pos (p : M) {Z : TangentSpace I p × TangentSpace I p} (hZ : Z ≠ 0) :
    0 < sasakiInner I p Z Z := by
  rw [sasakiInner_def]
  rcases Z with ⟨Z₁, Z₂⟩
  by_cases h1 : Z₁ = 0
  · have h2 : Z₂ ≠ 0 := fun h2 ↦ hZ (Prod.ext h1 h2)
    have hpos : 0 < inner ℝ Z₂ Z₂ := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.mpr h2) 2
    linarith [real_inner_self_nonneg (x := Z₁)]
  · have hpos : 0 < inner ℝ Z₁ Z₁ := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.mpr h1) 2
    linarith [real_inner_self_nonneg (x := Z₂)]

end Sasaki

section PenalizedEnergy

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [NormedAddCommGroup M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Penalized piecewise-geodesic energy on the tangent bundle:
`F((x_k, v_k)) = -coupling + β ∑_k (t_{k+1} - t_k) ‖v_k‖² + λ ∑_k ‖Exp_{x_k}(v_k) - x_{k+1}‖²`. -/
def sasakiPenalizedEnergy {n : ℕ} (coupling β lam : ℝ) (t : Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → M) (v : ∀ k : Fin n, TangentSpace I (x k.castSucc)) : ℝ :=
  -coupling +
    β * ∑ k : Fin n, (t k.succ - t k.castSucc) * ‖v k‖ ^ 2 +
    lam * ∑ k : Fin n, ‖TauCeti.Manifold.riemannianExp I M (x k.castSucc) (v k) - x k.succ‖ ^ 2

theorem sasakiPenalizedEnergy_def {n : ℕ} (coupling β lam : ℝ) (t : Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → M) (v : ∀ k : Fin n, TangentSpace I (x k.castSucc)) :
    sasakiPenalizedEnergy I coupling β lam t x v =
      -coupling +
        β * ∑ k : Fin n, (t k.succ - t k.castSucc) * ‖v k‖ ^ 2 +
        lam * ∑ k : Fin n,
          ‖TauCeti.Manifold.riemannianExp I M (x k.castSucc) (v k) - x k.succ‖ ^ 2 := by
  rfl

/-- Along any exact piecewise-geodesic trajectory (`Exp_{x_k}(v_k) = x_{k+1}` for all `k`),
the exponential-map penalty term in `sasakiPenalizedEnergy` vanishes identically. -/
theorem sasakiPenalizedEnergy_of_exp_eq {n : ℕ} (coupling β lam : ℝ) (t : Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → M) (v : ∀ k : Fin n, TangentSpace I (x k.castSucc))
    (hgeod : ∀ k : Fin n, TauCeti.Manifold.riemannianExp I M (x k.castSucc) (v k) = x k.succ) :
    sasakiPenalizedEnergy I coupling β lam t x v =
      -coupling + β * ∑ k : Fin n, (t k.succ - t k.castSucc) * ‖v k‖ ^ 2 := by
  rw [sasakiPenalizedEnergy_def]
  have hpen :
      ∑ k : Fin n,
        ‖TauCeti.Manifold.riemannianExp I M (x k.castSucc) (v k) - x k.succ‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hgeod k, sub_self, norm_zero, zero_pow two_ne_zero]
  rw [hpen, mul_zero, add_zero]

end PenalizedEnergy

end Papers.arxiv_2507_10359
