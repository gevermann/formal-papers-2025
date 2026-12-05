module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayanho Biswas, Soumitro Banerjee, Viktor
   Avrutin, Iryna Sushko, "Doubling bifurcations of invariant closed curves in 3D maps",
   arXiv:2509.12943 (v1), https://arxiv.org/abs/2509.12943v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12943.CertifiedOrbits
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The Möbius Kamiyama Map: Smoothness, Linear Spectrum, and Erratum 3

This module formalizes the 3D Möbius Kamiyama map (`kamiyamaMobiusMap`, from Kamiyama et al. 2014
and matching the dynamics of Sections 5.3 and 5.4) alongside the verbatim equation printed in
Section 4.2 (`kamiyamaMobiusMapPrinted`), together with their $C^\infty$ smoothness, coordinate
Jacobians, determinants, planar origin linearizations (Neimark–Sacker vs. printed trace-zero /
reflection obstruction), exact cofactor doubling eigenvectors (`cofactorVec01`), and the
10-point interleaved orbit helper (`interleavedOrbit10`).

## Main declarations

* `kamiyamaMobiusMap`, `kamiyamaMobiusMapPrinted`, `contDiff_kamiyamaMobiusMap`,
  `contDiff_kamiyamaMobiusMapPrinted`, `differentiable_kamiyamaMobiusMap`,
  `differentiable_kamiyamaMobiusMap_iterate`, `differentiable_kamiyamaMobiusMapPrinted`,
  `differentiable_kamiyamaMobiusMapPrinted_iterate`, `jacobianMatrix_kamiyamaMobiusMap`,
  `jacobianMatrix_kamiyamaMobiusMapPrinted`, `det_jacobianMatrix_kamiyamaMobiusMap`,
  `det_jacobianMatrix_kamiyamaMobiusMapPrinted`,
  `det_jacobianMatrix_kamiyamaMobiusMapPrinted_singular`.
* Origin linearization and Neimark–Sacker vs. reflection/trace-zero contrast:
  `kamiyamaMobiusMap_zero`, `kamiyamaMobiusMapPrinted_zero`,
  `det_xyBlock_kamiyamaMobiusMap_zero`, `trace_xyBlock_kamiyamaMobiusMap_zero`,
  `det_xyBlock_kamiyamaMobiusMapPrinted_zero`, `trace_xyBlock_kamiyamaMobiusMapPrinted_zero`,
  `det_xyBlock_kamiyamaMobiusMapPrinted_zero_angle_zero`,
  `charpoly_kamiyamaMobiusMap_zero_E_zero`, `isDiscreteNonhyperbolicPt_kamiyamaMobiusMap_zero_one`,
  `charpoly_kamiyamaMobiusMapPrinted_zero_E_zero`,
  `charpoly_kamiyamaMobiusMapPrinted_zero_angle_zero`,
  `spectrum_kamiyamaMobiusMapPrinted_zero_angle_zero`,
  `im_or_re_eq_zero_of_mem_spectrum_kamiyamaMobiusMapPrinted_zero_E_zero`.
* Cofactor eigenvector and interleaved 10-point orbit helpers:
  `cofactorVec01`, `mulVec_cofactorVec01_eq_smul`, `interleavedOrbit10`.

## Source correspondence

* Specification file: `main.tex`.
* Section 4.2 (Eq. (3)): `kamiyamaMobiusMap`, `kamiyamaMobiusMapPrinted`.
* Sections 5.3 & 5.4 (linear spectrum, cofactor eigenvectors, interleaved orbit):
  `jacobianMatrix_kamiyamaMobiusMap`, `cofactorVec01`, `interleavedOrbit10`.

## Formalization Notes

* Eq. (3) in `main.tex` prints
  `- R \cos\theta \cdot y_n` in the second coordinate (`kamiyamaMobiusMapPrinted`) instead of
  `+ R \cos\theta \cdot y_n` (`kamiyamaMobiusMap`, matching Kamiyama et al. 2014). Under
  `- R \cos\theta \cdot y_n`, the planar `(x, y)` linear block at the origin has trace `0` and
  determinant `-R^2 \cos(2\theta)` (`-R^2` at `\theta = 0`, an orientation-reversing reflection
  with real eigenvalues `\pm R`), so at `E = 0` every eigenvalue at `0` has either `z.im = 0` or
  `z.re = 0`, precluding a general angle-`\theta` Neimark–Sacker rotation.
-/

public section

namespace Papers.arxiv_2509_12943

open Dynamics Matrix Polynomial Set

/-! ### Section 1: Map definitions, smoothness, Jacobians, and origin linearization -/

/-- The 3D Möbius Kamiyama map (Kamiyama et al. 2014, with `θDeg` in degrees):
`p ↦ (R cos θ p₀ - R sin θ p₁ - (R - 9/10)(p₀² + p₁²) + E p₂,
      R sin θ p₀ + R cos θ p₁ - (R - 9/10)(p₀² + p₁²), p₀)`. -/
noncomputable def kamiyamaMobiusMap (R θDeg E : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let θ := θDeg * Real.pi / 180
  let r2 := p 0 ^ 2 + p 1 ^ 2
  ![R * Real.cos θ * p 0 - R * Real.sin θ * p 1 - (R - 9 / 10) * r2 + E * p 2,
    R * Real.sin θ * p 0 + R * Real.cos θ * p 1 - (R - 9 / 10) * r2,
    p 0]

/-- Definitional unfolding of `kamiyamaMobiusMap`. -/
lemma kamiyamaMobiusMap_def (R θDeg E : ℝ) (p : Fin 3 → ℝ) :
    kamiyamaMobiusMap R θDeg E p =
      let θ := θDeg * Real.pi / 180
      let r2 := p 0 ^ 2 + p 1 ^ 2
      ![R * Real.cos θ * p 0 - R * Real.sin θ * p 1 - (R - 9 / 10) * r2 + E * p 2,
        R * Real.sin θ * p 0 + R * Real.cos θ * p 1 - (R - 9 / 10) * r2,
        p 0] := by rfl

/-- Coordinate evaluation of `kamiyamaMobiusMap`. -/
@[simp, grind =] lemma kamiyamaMobiusMap_apply (R θDeg E : ℝ) (p : Fin 3 → ℝ) (i : Fin 3) :
    kamiyamaMobiusMap R θDeg E p i =
      (let θ := θDeg * Real.pi / 180
       let r2 := p 0 ^ 2 + p 1 ^ 2
       ![R * Real.cos θ * p 0 - R * Real.sin θ * p 1 - (R - 9 / 10) * r2 + E * p 2,
         R * Real.sin θ * p 0 + R * Real.cos θ * p 1 - (R - 9 / 10) * r2,
         p 0]) i := by rfl

/-- Verbatim printed variant of the 3D Möbius map (`- R cos θ · p₁` in the second coordinate). -/
noncomputable def kamiyamaMobiusMapPrinted (R θDeg E : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let θ := θDeg * Real.pi / 180
  let r2 := p 0 ^ 2 + p 1 ^ 2
  ![R * Real.cos θ * p 0 - R * Real.sin θ * p 1 - (R - 9 / 10) * r2 + E * p 2,
    R * Real.sin θ * p 0 - R * Real.cos θ * p 1 - (R - 9 / 10) * r2,
    p 0]

/-- Definitional unfolding of `kamiyamaMobiusMapPrinted`. -/
lemma kamiyamaMobiusMapPrinted_def (R θDeg E : ℝ) (p : Fin 3 → ℝ) :
    kamiyamaMobiusMapPrinted R θDeg E p =
      let θ := θDeg * Real.pi / 180
      let r2 := p 0 ^ 2 + p 1 ^ 2
      ![R * Real.cos θ * p 0 - R * Real.sin θ * p 1 - (R - 9 / 10) * r2 + E * p 2,
        R * Real.sin θ * p 0 - R * Real.cos θ * p 1 - (R - 9 / 10) * r2,
        p 0] := by rfl

/-- Coordinate evaluation of `kamiyamaMobiusMapPrinted`. -/
@[simp, grind =] lemma kamiyamaMobiusMapPrinted_apply (R θDeg E : ℝ) (p : Fin 3 → ℝ) (i : Fin 3) :
    kamiyamaMobiusMapPrinted R θDeg E p i =
      (let θ := θDeg * Real.pi / 180
       let r2 := p 0 ^ 2 + p 1 ^ 2
       ![R * Real.cos θ * p 0 - R * Real.sin θ * p 1 - (R - 9 / 10) * r2 + E * p 2,
         R * Real.sin θ * p 0 - R * Real.cos θ * p 1 - (R - 9 / 10) * r2,
         p 0]) i := by rfl

private lemma contDiff_kamiyamaMobAux (c s c2 k E : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ ↦
      ![c * p 0 - s * p 1 - k * (p 0 ^ 2 + p 1 ^ 2) + E * p 2,
        s * p 0 + c2 * p 1 - k * (p 0 ^ 2 + p 1 ^ 2), p 0]) := by
  let pr (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j
  have hr2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ ↦ k * (p 0 ^ 2 + p 1 ^ 2)) :=
    contDiff_const.mul (((pr 0).contDiff.pow 2).add ((pr 1).contDiff.pow 2))
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · change ContDiff ℝ (⊤ : ℕ∞) fun p : Fin 3 → ℝ ↦
      c * p 0 - s * p 1 - k * (p 0 ^ 2 + p 1 ^ 2) + E * p 2
    exact (((contDiff_const.mul (pr 0).contDiff).sub (contDiff_const.mul (pr 1).contDiff)).sub
      hr2).add (contDiff_const.mul (pr 2).contDiff)
  · change ContDiff ℝ (⊤ : ℕ∞) fun p : Fin 3 → ℝ ↦
      s * p 0 + c2 * p 1 - k * (p 0 ^ 2 + p 1 ^ 2)
    exact ((contDiff_const.mul (pr 0).contDiff).add (contDiff_const.mul (pr 1).contDiff)).sub hr2
  · exact (pr 0).contDiff

/-- Smoothness (`C^∞`) of `kamiyamaMobiusMap`. -/
theorem contDiff_kamiyamaMobiusMap (R θDeg E : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (kamiyamaMobiusMap R θDeg E) := by
  let θ := θDeg * Real.pi / 180
  exact contDiff_kamiyamaMobAux (R * Real.cos θ) (R * Real.sin θ) (R * Real.cos θ) (R - 9 / 10) E

/-- Smoothness (`C^∞`) of `kamiyamaMobiusMapPrinted`. -/
theorem contDiff_kamiyamaMobiusMapPrinted (R θDeg E : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (kamiyamaMobiusMapPrinted R θDeg E) := by
  let θ := θDeg * Real.pi / 180
  have heq : kamiyamaMobiusMapPrinted R θDeg E = fun p : Fin 3 → ℝ ↦
      ![R * Real.cos θ * p 0 - R * Real.sin θ * p 1 - (R - 9 / 10) * (p 0 ^ 2 + p 1 ^ 2) +
          E * p 2,
        R * Real.sin θ * p 0 + (-(R * Real.cos θ)) * p 1 - (R - 9 / 10) * (p 0 ^ 2 + p 1 ^ 2),
        p 0] := by
    ext p i; fin_cases i <;> simp [θ]; ring
  rw [heq]
  exact contDiff_kamiyamaMobAux (R * Real.cos θ) (R * Real.sin θ) (-(R * Real.cos θ))
    (R - 9 / 10) E

/-- Differentiability of `kamiyamaMobiusMap`. -/
theorem differentiable_kamiyamaMobiusMap (R θDeg E : ℝ) :
    Differentiable ℝ (kamiyamaMobiusMap R θDeg E) :=
  (contDiff_kamiyamaMobiusMap R θDeg E).differentiable (by simp)

/-- Differentiability of all iterates `(kamiyamaMobiusMap R θDeg E)^[n]`. -/
theorem differentiable_kamiyamaMobiusMap_iterate (R θDeg E : ℝ) (n : ℕ) :
    Differentiable ℝ ((kamiyamaMobiusMap R θDeg E)^[n]) :=
  (differentiable_kamiyamaMobiusMap R θDeg E).iterate n

/-- Differentiability of `kamiyamaMobiusMapPrinted`. -/
theorem differentiable_kamiyamaMobiusMapPrinted (R θDeg E : ℝ) :
    Differentiable ℝ (kamiyamaMobiusMapPrinted R θDeg E) :=
  (contDiff_kamiyamaMobiusMapPrinted R θDeg E).differentiable (by simp)

/-- Differentiability of all iterates `(kamiyamaMobiusMapPrinted R θDeg E)^[n]`. -/
theorem differentiable_kamiyamaMobiusMapPrinted_iterate (R θDeg E : ℝ) (n : ℕ) :
    Differentiable ℝ ((kamiyamaMobiusMapPrinted R θDeg E)^[n]) :=
  (differentiable_kamiyamaMobiusMapPrinted R θDeg E).iterate n

private lemma hasFDerivAt_kamiyamaMobAux (c s c2 k E : ℝ) (p₀ : Fin 3 → ℝ) :
    let pr (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j
    HasFDerivAt (fun p : Fin 3 → ℝ ↦
        ![c * p 0 - s * p 1 - k * (p 0 ^ 2 + p 1 ^ 2) + E * p 2,
          s * p 0 + c2 * p 1 - k * (p 0 ^ 2 + p 1 ^ 2), p 0])
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
        | 0 => (c - 2 * k * p₀ 0) • pr 0 + (-s - 2 * k * p₀ 1) • pr 1 + E • pr 2
        | 1 => (s - 2 * k * p₀ 0) • pr 0 + (c2 - 2 * k * p₀ 1) • pr 1
        | 2 => pr 0) p₀ := by
  let pr (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j
  have hsq0 : HasFDerivAt (fun p : Fin 3 → ℝ ↦ p 0 ^ 2) ((2 * p₀ 0) • pr 0) p₀ := by
    have hfn : (fun p : Fin 3 → ℝ ↦ p 0 ^ 2) = fun p ↦ p 0 * p 0 := funext fun p ↦ pow_two (p 0)
    rw [hfn]
    refine ((pr 0).hasFDerivAt.mul (pr 0).hasFDerivAt).congr_fderiv ?_
    ext v; simp [pr]; ring
  have hsq1 : HasFDerivAt (fun p : Fin 3 → ℝ ↦ p 1 ^ 2) ((2 * p₀ 1) • pr 1) p₀ := by
    have hfn : (fun p : Fin 3 → ℝ ↦ p 1 ^ 2) = fun p ↦ p 1 * p 1 := funext fun p ↦ pow_two (p 1)
    rw [hfn]
    refine ((pr 1).hasFDerivAt.mul (pr 1).hasFDerivAt).congr_fderiv ?_
    ext v; simp [pr]; ring
  have hr2 := (hsq0.add hsq1).const_mul k
  have hc0 : HasFDerivAt (fun p : Fin 3 → ℝ ↦
      c * p 0 - s * p 1 - k * (p 0 ^ 2 + p 1 ^ 2) + E * p 2)
      ((c - 2 * k * p₀ 0) • pr 0 + (-s - 2 * k * p₀ 1) • pr 1 + E • pr 2) p₀ := by
    refine (((((pr 0).hasFDerivAt.const_mul c).sub ((pr 1).hasFDerivAt.const_mul s)).sub hr2).add
      ((pr 2).hasFDerivAt.const_mul E)).congr_fderiv ?_
    ext v; simp [pr]; ring
  have hc1 : HasFDerivAt (fun p : Fin 3 → ℝ ↦ s * p 0 + c2 * p 1 - k * (p 0 ^ 2 + p 1 ^ 2))
      ((s - 2 * k * p₀ 0) • pr 0 + (c2 - 2 * k * p₀ 1) • pr 1) p₀ := by
    refine ((((pr 0).hasFDerivAt.const_mul s).add
      ((pr 1).hasFDerivAt.const_mul c2)).sub hr2).congr_fderiv ?_
    ext v; simp [pr]; ring
  exact hasFDerivAt_pi.mpr fun i : Fin 3 ↦ match i with
    | 0 => hc0 | 1 => hc1 | 2 => (pr 0).hasFDerivAt

/-- Coordinate Jacobian matrix of `kamiyamaMobiusMap R θDeg E` at any point `p`. -/
theorem jacobianMatrix_kamiyamaMobiusMap (R θDeg E : ℝ) (p : Fin 3 → ℝ) :
    Dynamics.jacobianMatrix (kamiyamaMobiusMap R θDeg E) p =
      let θ := θDeg * Real.pi / 180
      !![R * Real.cos θ - 2 * (R - 9 / 10) * p 0, -R * Real.sin θ - 2 * (R - 9 / 10) * p 1, E;
         R * Real.sin θ - 2 * (R - 9 / 10) * p 0, R * Real.cos θ - 2 * (R - 9 / 10) * p 1, 0;
         1, 0, 0] := by
  let θ := θDeg * Real.pi / 180
  refine Dynamics.jacobianMatrix_eq_of_hasFDerivAt ((hasFDerivAt_kamiyamaMobAux
    (R * Real.cos θ) (R * Real.sin θ) (R * Real.cos θ) (R - 9 / 10) E p).congr_fderiv ?_)
  ext v i; fin_cases i <;>
    simp [θ, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Coordinate Jacobian matrix of `kamiyamaMobiusMapPrinted R θDeg E` at any point `p`. -/
theorem jacobianMatrix_kamiyamaMobiusMapPrinted (R θDeg E : ℝ) (p : Fin 3 → ℝ) :
    Dynamics.jacobianMatrix (kamiyamaMobiusMapPrinted R θDeg E) p =
      let θ := θDeg * Real.pi / 180
      !![R * Real.cos θ - 2 * (R - 9 / 10) * p 0, -R * Real.sin θ - 2 * (R - 9 / 10) * p 1, E;
         R * Real.sin θ - 2 * (R - 9 / 10) * p 0, -R * Real.cos θ - 2 * (R - 9 / 10) * p 1, 0;
         1, 0, 0] := by
  let θ := θDeg * Real.pi / 180
  have hfn : kamiyamaMobiusMapPrinted R θDeg E = fun q : Fin 3 → ℝ ↦
      ![R * Real.cos θ * q 0 - R * Real.sin θ * q 1 - (R - 9 / 10) * (q 0 ^ 2 + q 1 ^ 2) +
          E * q 2,
        R * Real.sin θ * q 0 + (-(R * Real.cos θ)) * q 1 - (R - 9 / 10) * (q 0 ^ 2 + q 1 ^ 2),
        q 0] := by
    ext q i; fin_cases i <;> simp [θ]; ring
  rw [hfn]
  refine Dynamics.jacobianMatrix_eq_of_hasFDerivAt ((hasFDerivAt_kamiyamaMobAux
    (R * Real.cos θ) (R * Real.sin θ) (-(R * Real.cos θ)) (R - 9 / 10) E p).congr_fderiv ?_)
  ext v i; fin_cases i <;>
    simp [θ, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Jacobian determinant of `kamiyamaMobiusMap R θDeg E` at `p`. -/
theorem det_jacobianMatrix_kamiyamaMobiusMap (R θDeg E : ℝ) (p : Fin 3 → ℝ) :
    (Dynamics.jacobianMatrix (kamiyamaMobiusMap R θDeg E) p).det =
      -E * (R * Real.cos (θDeg * Real.pi / 180) - 2 * (R - 9 / 10) * p 1) := by
  rw [jacobianMatrix_kamiyamaMobiusMap, Matrix.det_fin_three]; simp

/-- Jacobian determinant of `kamiyamaMobiusMapPrinted R θDeg E` at `p`. -/
theorem det_jacobianMatrix_kamiyamaMobiusMapPrinted (R θDeg E : ℝ) (p : Fin 3 → ℝ) :
    (Dynamics.jacobianMatrix (kamiyamaMobiusMapPrinted R θDeg E) p).det =
      -E * (-R * Real.cos (θDeg * Real.pi / 180) - 2 * (R - 9 / 10) * p 1) := by
  rw [jacobianMatrix_kamiyamaMobiusMapPrinted, Matrix.det_fin_three]; simp

/-- Along the plane `p₁ = (-R cos θ) / (2 (R - 9/10))` (`R ≠ 9/10`), the Jacobian matrix of
`kamiyamaMobiusMapPrinted` is singular. -/
theorem det_jacobianMatrix_kamiyamaMobiusMapPrinted_singular {R : ℝ} (θDeg E x z : ℝ)
    (hR : R ≠ 9 / 10) :
    (Dynamics.jacobianMatrix (kamiyamaMobiusMapPrinted R θDeg E)
      ![x, (-R * Real.cos (θDeg * Real.pi / 180)) / (2 * (R - 9 / 10)), z]).det = 0 := by
  have hden : 2 * (R - 9 / 10) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hR)
  rw [det_jacobianMatrix_kamiyamaMobiusMapPrinted]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [mul_div_cancel₀ _ hden]; ring

/-- The origin `0` is a fixed point of `kamiyamaMobiusMap R θDeg E`. -/
theorem kamiyamaMobiusMap_zero (R θDeg E : ℝ) : kamiyamaMobiusMap R θDeg E 0 = 0 := by
  ext i; fin_cases i <;> (change _ = (0 : ℝ); simp)

/-- The origin `0` is a fixed point of `kamiyamaMobiusMapPrinted R θDeg E`. -/
theorem kamiyamaMobiusMapPrinted_zero (R θDeg E : ℝ) :
    kamiyamaMobiusMapPrinted R θDeg E 0 = 0 := by
  ext i; fin_cases i <;> (change _ = (0 : ℝ); simp)

/-- At the origin, the upper-left `2 × 2` planar `(x, y)` Jacobian block of `kamiyamaMobiusMap`
is a proper rotation dilation of determinant `R ^ 2`. -/
theorem det_xyBlock_kamiyamaMobiusMap_zero (R θDeg E : ℝ) :
    ((Dynamics.jacobianMatrix (kamiyamaMobiusMap R θDeg E) 0).submatrix
      Fin.castSucc Fin.castSucc).det = R ^ 2 := by
  rw [jacobianMatrix_kamiyamaMobiusMap, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Fin.castSucc_zero, Fin.castSucc_one, Pi.zero_apply, mul_zero,
    sub_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  set θ := θDeg * Real.pi / 180
  calc R * Real.cos θ * (R * Real.cos θ) - -R * Real.sin θ * (R * Real.sin θ)
      = R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Trace `2 R cos θ` of the upper-left `2 × 2` planar `(x, y)` Jacobian block of
`kamiyamaMobiusMap` at the origin. -/
theorem trace_xyBlock_kamiyamaMobiusMap_zero (R θDeg E : ℝ) :
    ((Dynamics.jacobianMatrix (kamiyamaMobiusMap R θDeg E) 0).submatrix
      Fin.castSucc Fin.castSucc).trace = 2 * R * Real.cos (θDeg * Real.pi / 180) := by
  rw [jacobianMatrix_kamiyamaMobiusMap, Matrix.trace_fin_two]
  simp only [Matrix.submatrix_apply, Fin.castSucc_zero, Fin.castSucc_one, Pi.zero_apply, mul_zero,
    sub_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- At the origin, the upper-left `2 × 2` planar `(x, y)` Jacobian block of
`kamiyamaMobiusMapPrinted` has determinant `-R ^ 2 * cos(2 θ)`. -/
theorem det_xyBlock_kamiyamaMobiusMapPrinted_zero (R θDeg E : ℝ) :
    ((Dynamics.jacobianMatrix (kamiyamaMobiusMapPrinted R θDeg E) 0).submatrix
      Fin.castSucc Fin.castSucc).det =
        -(R ^ 2) * Real.cos (2 * (θDeg * Real.pi / 180)) := by
  rw [jacobianMatrix_kamiyamaMobiusMapPrinted, Matrix.det_fin_two, Real.cos_two_mul']
  simp only [Matrix.submatrix_apply, Fin.castSucc_zero, Fin.castSucc_one, Pi.zero_apply, mul_zero,
    sub_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- At `θDeg = 0`, the upper-left `2 × 2` planar `(x, y)` Jacobian block of
`kamiyamaMobiusMapPrinted` at the origin has improper reflection determinant `-R ^ 2`. -/
theorem det_xyBlock_kamiyamaMobiusMapPrinted_zero_angle_zero (R E : ℝ) :
    ((Dynamics.jacobianMatrix (kamiyamaMobiusMapPrinted R 0 E) 0).submatrix
      Fin.castSucc Fin.castSucc).det = -(R ^ 2) := by
  rw [det_xyBlock_kamiyamaMobiusMapPrinted_zero]; simp

/-- Trace `0` of the upper-left `2 × 2` planar `(x, y)` Jacobian block of
`kamiyamaMobiusMapPrinted` at the origin for every `(R, θDeg, E)`. -/
theorem trace_xyBlock_kamiyamaMobiusMapPrinted_zero (R θDeg E : ℝ) :
    ((Dynamics.jacobianMatrix (kamiyamaMobiusMapPrinted R θDeg E) 0).submatrix
      Fin.castSucc Fin.castSucc).trace = 0 := by
  rw [jacobianMatrix_kamiyamaMobiusMapPrinted, Matrix.trace_fin_two]
  simp only [Matrix.submatrix_apply, Fin.castSucc_zero, Fin.castSucc_one, Pi.zero_apply, mul_zero,
    sub_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- At `E = 0`, the characteristic polynomial of `jacobianMatrix (kamiyamaMobiusMap R θDeg 0) 0`
factors into the delay root `0` and the rotational quadratic `X² - 2 R cos θ X + R²`. -/
theorem charpoly_kamiyamaMobiusMap_zero_E_zero (R θDeg : ℝ) :
    (Dynamics.jacobianMatrix (kamiyamaMobiusMap R θDeg 0) 0).charpoly =
      X * (X ^ 2 - C (2 * R * Real.cos (θDeg * Real.pi / 180)) * X + C (R ^ 2)) := by
  refine Polynomial.funext fun t ↦ ?_
  rw [jacobianMatrix_kamiyamaMobiusMap, charpoly_fin_three, Matrix.trace_fin_three,
    minor2Sum_def, Matrix.det_fin_three]
  simp only [Pi.zero_apply, mul_zero, sub_zero, eval_mul, eval_sub, eval_add, eval_pow, eval_X,
    eval_C, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hcs := Real.cos_sq_add_sin_sq (θDeg * Real.pi / 180)
  linear_combination t * R ^ 2 * hcs

/-- At `(R, E) = (1, 0)`, the origin is a discrete-time nonhyperbolic fixed point of
`kamiyamaMobiusMap 1 θDeg 0` with unit-modulus rotational eigenvalue `cos θ + i sin θ`. -/
theorem isDiscreteNonhyperbolicPt_kamiyamaMobiusMap_zero_one (θDeg : ℝ) :
    Dynamics.IsDiscreteNonhyperbolicPt (kamiyamaMobiusMap 1 θDeg 0) 0 := by
  let θ := θDeg * Real.pi / 180
  let z : ℂ := ⟨Real.cos θ, Real.sin θ⟩
  have hnorm_sq : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa [z, pow_two] using Real.cos_sq_add_sin_sq θ
  have hnorm : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hquad : z ^ 2 - ((2 * 1 * Real.cos θ : ℝ) : ℂ) * z + ((1 ^ 2 : ℝ) : ℂ) = 0 := by
    apply Complex.ext
    · simp only [z, pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re]
      linarith [Real.cos_sq_add_sin_sq θ]
    · simp only [z, pow_two, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_im]
      ring
  refine ⟨kamiyamaMobiusMap_zero 1 θDeg 0, (differentiable_kamiyamaMobiusMap 1 θDeg 0) 0, z,
    ?_, hnorm⟩
  rw [Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix,
    Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    charpoly_kamiyamaMobiusMap_zero_E_zero]
  simpa [θ] using congrArg (z * ·) hquad

/-- At `E = 0`, the characteristic polynomial of `jacobianMatrix (kamiyamaMobiusMapPrinted R θDeg 0)
0` equals `X * (X² - R² cos(2 θ))` (trace-zero planar quadratic). -/
theorem charpoly_kamiyamaMobiusMapPrinted_zero_E_zero (R θDeg : ℝ) :
    (Dynamics.jacobianMatrix (kamiyamaMobiusMapPrinted R θDeg 0) 0).charpoly =
      X * (X ^ 2 - C (R ^ 2 * Real.cos (2 * (θDeg * Real.pi / 180)))) := by
  refine Polynomial.funext fun t ↦ ?_
  rw [jacobianMatrix_kamiyamaMobiusMapPrinted, charpoly_fin_three, Matrix.trace_fin_three,
    minor2Sum_def, Matrix.det_fin_three, Real.cos_two_mul']
  simp only [Pi.zero_apply, mul_zero, sub_zero, eval_mul, eval_add, eval_sub, eval_pow, eval_X,
    eval_C, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- At `θDeg = 0, E = 0`, the characteristic polynomial of `kamiyamaMobiusMapPrinted R 0 0` at `0`
splits into `X * (X - C R) * (X + C R)`. -/
theorem charpoly_kamiyamaMobiusMapPrinted_zero_angle_zero (R : ℝ) :
    (Dynamics.jacobianMatrix (kamiyamaMobiusMapPrinted R 0 0) 0).charpoly =
      X * (X - C R) * (X + C R) := by
  rw [charpoly_kamiyamaMobiusMapPrinted_zero_E_zero]
  simp only [zero_mul, zero_div, mul_zero, Real.cos_zero, mul_one]
  refine Polynomial.funext fun t ↦ ?_
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C]; ring

/-- At `θDeg = 0, E = 0`, the eigenvalues of `kamiyamaMobiusMapPrinted R 0 0` at `0` are the purely
real reflection values `0`, `R`, and `-R`. -/
theorem spectrum_kamiyamaMobiusMapPrinted_zero_angle_zero (R : ℝ) (z : ℂ) :
    z ∈ Dynamics.complexifiedSpectrum
      (Matrix.toLin' (Dynamics.jacobianMatrix (kamiyamaMobiusMapPrinted R 0 0) 0)) ↔
      z = 0 ∨ z = (R : ℂ) ∨ z = -(R : ℂ) := by
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    charpoly_kamiyamaMobiusMapPrinted_zero_angle_zero]
  simp only [map_mul, map_sub, map_add, aeval_X, aeval_C, Complex.coe_algebraMap, mul_eq_zero,
    sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

/-- At `E = 0`, every eigenvalue `z` of `kamiyamaMobiusMapPrinted R θDeg 0` at `0` has `z.im = 0`
or `z.re = 0` (either purely real or purely imaginary period-4, never rotating by angle `θ`). -/
theorem im_or_re_eq_zero_of_mem_spectrum_kamiyamaMobiusMapPrinted_zero_E_zero {R θDeg : ℝ}
    {z : ℂ} (hz : z ∈ Dynamics.complexifiedSpectrum
      (Matrix.toLin' (Dynamics.jacobianMatrix (kamiyamaMobiusMapPrinted R θDeg 0) 0))) :
    z.im = 0 ∨ z.re = 0 := by
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    charpoly_kamiyamaMobiusMapPrinted_zero_E_zero] at hz
  simp only [map_mul, map_sub, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap,
    mul_eq_zero, sub_eq_zero] at hz
  rcases hz with rfl | hsq
  · exact Or.inl rfl
  · have him := congrArg Complex.im hsq
    simp only [pow_two, Complex.mul_im, Complex.ofReal_im] at him
    rcases mul_eq_zero.mp (show 2 * z.re * z.im = 0 by linarith) with h1 | h2
    · exact Or.inr ((mul_eq_zero.mp h1).resolve_left two_ne_zero)
    · exact Or.inl h2

/-! ### Section 2: Cofactor eigenvector formula and interleaved orbit helper -/

/-- Exact cofactor cross-product vector formed from rows `0` and `1` of `A - lam • 1`. -/
def cofactorVec01 (A : Matrix (Fin 3) (Fin 3) ℝ) (lam : ℝ) : Fin 3 → ℝ :=
  ![A 0 1 * A 1 2 - A 0 2 * (A 1 1 - lam),
    A 0 2 * A 1 0 - (A 0 0 - lam) * A 1 2,
    (A 0 0 - lam) * (A 1 1 - lam) - A 0 1 * A 1 0]

/-- Definitional unfolding of `cofactorVec01`. -/
lemma cofactorVec01_def (A : Matrix (Fin 3) (Fin 3) ℝ) (lam : ℝ) :
    cofactorVec01 A lam =
      ![A 0 1 * A 1 2 - A 0 2 * (A 1 1 - lam),
        A 0 2 * A 1 0 - (A 0 0 - lam) * A 1 2,
        (A 0 0 - lam) * (A 1 1 - lam) - A 0 1 * A 1 0] := by rfl

/-- Whenever `A.charpoly.eval lam = 0`, `cofactorVec01 A lam` satisfies the exact eigenvector
equation `A *ᵥ cofactorVec01 A lam = lam • cofactorVec01 A lam`. -/
theorem mulVec_cofactorVec01_eq_smul {A : Matrix (Fin 3) (Fin 3) ℝ} {lam : ℝ}
    (hroot : A.charpoly.eval lam = 0) :
    A *ᵥ cofactorVec01 A lam = lam • cofactorVec01 A lam := by
  rw [charpoly_fin_three, Matrix.trace_fin_three, minor2Sum_def, Matrix.det_fin_three] at hroot
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hroot
  ext i; match i with
  | 0 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        cofactorVec01_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
  | 1 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        cofactorVec01_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
  | 2 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        cofactorVec01_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -hroot

/-- Interleaved 10-point orbit `P₀, Q₀, f(P₀), f(Q₀), …, f⁴(P₀), f⁴(Q₀)` generated by a period-5
node `pNode` and period-5 saddle `qSaddle`. -/
noncomputable def interleavedOrbit10 (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (pNode qSaddle : Fin 3 → ℝ)
    (k : Fin 10) : Fin 3 → ℝ :=
  if k.1 % 2 = 0 then (f^[k.1 / 2]) pNode else (f^[k.1 / 2]) qSaddle

/-- Definitional unfolding of `interleavedOrbit10`. -/
lemma interleavedOrbit10_def (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (pNode qSaddle : Fin 3 → ℝ)
    (k : Fin 10) :
    interleavedOrbit10 f pNode qSaddle k =
      if k.1 % 2 = 0 then (f^[k.1 / 2]) pNode else (f^[k.1 / 2]) qSaddle := by rfl

end Papers.arxiv_2509_12943
