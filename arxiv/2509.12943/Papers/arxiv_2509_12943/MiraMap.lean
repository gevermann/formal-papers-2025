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
public import Papers.arxiv_2509_12943.InvariantCurves
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# The 3D Mira Map: Dynamics, Certified Resonant Cycles, Quasiperiodic Sample, and Erratum 2

Formalization of the 3D Mira map (`miraMap`), its smooth invertibility, Jacobian and determinant,
origin Neimark–Sacker locus, certified periodic orbits across the node-doubles-first resonant
bifurcation scenario, quasiperiodic ICC sample diagnostics, and the counterexample to the printed
equation in Section 4.1 (`miraMapPrinted`).

## Main declarations

* `miraMap`, `miraMapInv`, `miraMapPrinted`, `contDiff_miraMap`, `bijective_miraMap`,
  `jacobianMatrix_miraMap`, `det_jacobianMatrix_miraMap`, `miraMap_zero`, `neimarkSackerLocus`,
  `charpoly_miraMap_zero_of_neimarkSacker`, `isDiscreteNonhyperbolicPt_miraMap_zero`.
* Certified resonant cycles at Points A, B, and C: `miraA_P5`, `miraA_Q5`, `miraB_P5`,
  `miraB_Q5`, `miraB_P10`, `miraC_P5`, `miraC_Q5`, `miraC_P10`, `miraC_Q10`.
* Quasiperiodic ICC sample: `miraQA_sampleX0`, `miraQA_sample`.
* Erratum 2 on the printed map: `not_injective_miraMapPrinted`,
  `det_jacobianMatrix_miraMapPrinted_singular`, `miraMapPrinted_no_P5_near_miraA_P5`.

## Source correspondence

* Specification file: `main.tex`.
* Section 4.1 (Eq. (1) & Neimark–Sacker locus): `miraMap`, `miraMapPrinted`, `neimarkSackerLocus`,
  `charpoly_miraMap_zero_of_neimarkSacker`, `isDiscreteNonhyperbolicPt_miraMap_zero`.
* Section 5.1 (Fig. 7(a–d), Points A, B, C): `miraA_P5`, `miraA_Q5`, `miraB_P5`, `miraB_Q5`,
  `miraB_P10`, `miraC_P5`, `miraC_Q5`, `miraC_P10`, `miraC_Q10`.
* Section 5.2 (Fig. 9(a,b), Mira Q A): `miraQA_sample`.

## Formalization Notes

* Eq. (1) in `main.tex` prints `- x_n^2` in the third coordinate
  (`miraMapPrinted`) instead of `- y_n^2` (`miraMap`). Under `- x_n^2`, the map is non-injective
  for every parameter choice (`not_injective_miraMapPrinted`), has singular Jacobian along `x = b/2`
  (`det_jacobianMatrix_miraMapPrinted_singular`), and has no 5-cycle near the Point A stable
  5-node (`miraMapPrinted_no_P5_near_miraA_P5`).
-/

@[expose] public section

namespace Papers.arxiv_2509_12943

open Dynamics Matrix Polynomial Set

/-! ### Section 1: The 3D Mira map, invertibility, Jacobian, and Neimark–Sacker locus -/

/-- The 3D invertible Mira map
`x ↦ (x₁, x₂, b x₀ + c x₁ + a x₂ - x₁²)`. -/
noncomputable def miraMap (a b c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1, x 2, b * x 0 + c * x 1 + a * x 2 - x 1 ^ 2]

/-- Definitional unfolding of `miraMap`. -/
lemma miraMap_def (a b c : ℝ) (x : Fin 3 → ℝ) :
    miraMap a b c x = ![x 1, x 2, b * x 0 + c * x 1 + a * x 2 - x 1 ^ 2] := rfl

/-- Coordinate evaluation of `miraMap`. -/
@[simp, grind =] lemma miraMap_apply (a b c : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    miraMap a b c x i = ![x 1, x 2, b * x 0 + c * x 1 + a * x 2 - x 1 ^ 2] i := rfl

/-- Explicit inverse of `miraMap a b c` for `b ≠ 0`. -/
noncomputable def miraMapInv (a b c : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(y 2 - c * y 0 - a * y 1 + y 0 ^ 2) / b, y 0, y 1]

/-- Definitional unfolding of `miraMapInv`. -/
lemma miraMapInv_def (a b c : ℝ) (y : Fin 3 → ℝ) :
    miraMapInv a b c y = ![(y 2 - c * y 0 - a * y 1 + y 0 ^ 2) / b, y 0, y 1] := rfl

/-- Coordinate evaluation of `miraMapInv`. -/
@[simp, grind =] lemma miraMapInv_apply (a b c : ℝ) (y : Fin 3 → ℝ) (i : Fin 3) :
    miraMapInv a b c y i = ![(y 2 - c * y 0 - a * y 1 + y 0 ^ 2) / b, y 0, y 1] i := rfl

/-- Verbatim printed map from the source (`- x₀²` instead of `- x₁²` in the third coordinate). -/
noncomputable def miraMapPrinted (a b c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1, x 2, b * x 0 + c * x 1 + a * x 2 - x 0 ^ 2]

/-- Definitional unfolding of `miraMapPrinted`. -/
lemma miraMapPrinted_def (a b c : ℝ) (x : Fin 3 → ℝ) :
    miraMapPrinted a b c x = ![x 1, x 2, b * x 0 + c * x 1 + a * x 2 - x 0 ^ 2] := rfl

/-- Coordinate evaluation of `miraMapPrinted`. -/
@[simp, grind =] lemma miraMapPrinted_apply (a b c : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    miraMapPrinted a b c x i = ![x 1, x 2, b * x 0 + c * x 1 + a * x 2 - x 0 ^ 2] i := rfl

private lemma contDiff_miraCompanion (a b c : ℝ) (k : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Fin 3 → ℝ ↦ ![x 1, x 2, b * x 0 + c * x 1 + a * x 2 - x k ^ 2]) := by
  let p (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact (p 1).contDiff
  · exact (p 2).contDiff
  · change ContDiff ℝ (⊤ : ℕ∞) fun x : Fin 3 → ℝ ↦ b * x 0 + c * x 1 + a * x 2 - x k ^ 2
    exact (((contDiff_const.mul (p 0).contDiff).add (contDiff_const.mul (p 1).contDiff)).add
      (contDiff_const.mul (p 2).contDiff)).sub ((p k).contDiff.pow 2)

/-- Smoothness (`C^∞`) of `miraMap`. -/
theorem contDiff_miraMap (a b c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (miraMap a b c) :=
  contDiff_miraCompanion a b c 1

/-- Smoothness (`C^∞`) of `miraMapPrinted`. -/
theorem contDiff_miraMapPrinted (a b c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (miraMapPrinted a b c) :=
  contDiff_miraCompanion a b c 0

private lemma differentiable_miraMap (a b c : ℝ) : Differentiable ℝ (miraMap a b c) :=
  (contDiff_miraMap a b c).differentiable (by simp)
private lemma differentiable_miraMap_iterate (a b c : ℝ) (n : ℕ) :
    Differentiable ℝ ((miraMap a b c)^[n]) := (differentiable_miraMap a b c).iterate n
private lemma differentiable_miraMapPrinted (a b c : ℝ) :
    Differentiable ℝ (miraMapPrinted a b c) :=
  (contDiff_miraMapPrinted a b c).differentiable (by simp)
private lemma differentiable_miraMapPrinted_iterate (a b c : ℝ) (n : ℕ) :
    Differentiable ℝ ((miraMapPrinted a b c)^[n]) :=
  (differentiable_miraMapPrinted a b c).iterate n

/-- Left-inverse property of `miraMapInv` for `miraMap` when `b ≠ 0`. -/
theorem miraMap_leftInverse {a b c : ℝ} (hb : b ≠ 0) :
    Function.LeftInverse (miraMapInv a b c) (miraMap a b c) := fun x ↦ by
  ext i; fin_cases i
  · change (b * x 0 + c * x 1 + a * x 2 - x 1 ^ 2 - c * x 1 - a * x 2 + x 1 ^ 2) / b = x 0
    rw [show b * x 0 + c * x 1 + a * x 2 - x 1 ^ 2 - c * x 1 - a * x 2 + x 1 ^ 2 = b * x 0 by
      ring, mul_div_cancel_left₀ _ hb]
  · rfl
  · rfl

/-- Right-inverse property of `miraMapInv` for `miraMap` when `b ≠ 0`. -/
theorem miraMap_rightInverse {a b c : ℝ} (hb : b ≠ 0) :
    Function.RightInverse (miraMapInv a b c) (miraMap a b c) := fun y ↦ by
  ext i; fin_cases i
  · rfl
  · rfl
  · change b * ((y 2 - c * y 0 - a * y 1 + y 0 ^ 2) / b) + c * y 0 + a * y 1 - y 0 ^ 2 = y 2
    rw [mul_div_cancel₀ _ hb]; ring

/-- Bijectivity of `miraMap a b c` whenever `b ≠ 0`. -/
theorem bijective_miraMap {a b c : ℝ} (hb : b ≠ 0) : Function.Bijective (miraMap a b c) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨miraMapInv a b c, miraMap_leftInverse hb, miraMap_rightInverse hb⟩

private lemma hasFDerivAt_miraCompanion (a b c : ℝ) (k : Fin 3) (x₀ : Fin 3 → ℝ) :
    let p (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ ![x 1, x 2, b * x 0 + c * x 1 + a * x 2 - x k ^ 2])
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
        | 0 => p 1 | 1 => p 2
        | 2 => b • p 0 + c • p 1 + a • p 2 - (2 * x₀ k) • p k) x₀ := by
  let p (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j
  have hc2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ b * x 0 + c * x 1 + a * x 2 - x k ^ 2)
      (b • p 0 + c • p 1 + a • p 2 - (2 * x₀ k) • p k) x₀ := by
    have hfn : (fun x : Fin 3 → ℝ ↦ b * x 0 + c * x 1 + a * x 2 - x k ^ 2) =
        fun x ↦ b * x 0 + c * x 1 + a * x 2 - x k * x k := funext fun x ↦ by ring
    rw [hfn]
    refine (((((p 0).hasFDerivAt.const_mul b).add ((p 1).hasFDerivAt.const_mul c)).add
      ((p 2).hasFDerivAt.const_mul a)).sub ((p k).hasFDerivAt.mul (p k).hasFDerivAt)).congr_fderiv
      ?_
    ext v; simp [p]; ring
  exact hasFDerivAt_pi.mpr fun i : Fin 3 ↦ match i with
    | 0 => (p 1).hasFDerivAt | 1 => (p 2).hasFDerivAt | 2 => hc2

/-- Coordinate Jacobian matrix of `miraMap a b c` at any point `x`. -/
theorem jacobianMatrix_miraMap (a b c : ℝ) (x : Fin 3 → ℝ) :
    Dynamics.jacobianMatrix (miraMap a b c) x = !![0, 1, 0; 0, 0, 1; b, c - 2 * x 1, a] := by
  refine Dynamics.jacobianMatrix_eq_of_hasFDerivAt
    ((hasFDerivAt_miraCompanion a b c 1 x).congr_fderiv ?_)
  ext v i; fin_cases i <;>
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- Constant Jacobian determinant `(jacobianMatrix (miraMap a b c) x).det = b`. -/
theorem det_jacobianMatrix_miraMap (a b c : ℝ) (x : Fin 3 → ℝ) :
    (Dynamics.jacobianMatrix (miraMap a b c) x).det = b := by
  rw [jacobianMatrix_miraMap, Matrix.det_fin_three]; simp

/-- Coordinate Jacobian matrix of `miraMapPrinted a b c` at any point `x`. -/
theorem jacobianMatrix_miraMapPrinted (a b c : ℝ) (x : Fin 3 → ℝ) :
    Dynamics.jacobianMatrix (miraMapPrinted a b c) x =
      !![0, 1, 0; 0, 0, 1; b - 2 * x 0, c, a] := by
  refine Dynamics.jacobianMatrix_eq_of_hasFDerivAt
    ((hasFDerivAt_miraCompanion a b c 0 x).congr_fderiv ?_)
  ext v i; fin_cases i <;>
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- The origin `0` is a fixed point of `miraMap a b c` for all parameters `(a, b, c)`. -/
theorem miraMap_zero (a b c : ℝ) : miraMap a b c 0 = 0 := by
  ext i; fin_cases i <;> (change _ = (0 : ℝ); simp)

/-- The Neimark–Sacker bifurcation locus `b² - a b - c = 1` of the origin fixed point. -/
def neimarkSackerLocus (a b c : ℝ) : Prop := b ^ 2 - a * b - c = 1

/-- Definitional unfolding of `neimarkSackerLocus`. -/
lemma neimarkSackerLocus_def (a b c : ℝ) :
    neimarkSackerLocus a b c = (b ^ 2 - a * b - c = 1) := rfl

/-- Characterization of `neimarkSackerLocus`. -/
@[simp, grind =] lemma neimarkSackerLocus_iff {a b c : ℝ} :
    neimarkSackerLocus a b c ↔ b ^ 2 - a * b - c = 1 := Iff.rfl

/-- Characteristic polynomial of `jacobianMatrix (miraMap a b c) 0` along the Neimark–Sacker
locus `b² - a b - c = 1`. -/
theorem charpoly_miraMap_zero_of_neimarkSacker {a b c : ℝ} (hns : neimarkSackerLocus a b c) :
    (Dynamics.jacobianMatrix (miraMap a b c) 0).charpoly =
      (X - C b) * (X ^ 2 - C (a - b) * X + 1) := by
  rw [neimarkSackerLocus_iff] at hns
  have hc : c = b ^ 2 - a * b - 1 := by linarith
  refine Polynomial.funext fun t ↦ ?_
  rw [jacobianMatrix_miraMap, Matrix.eval_charpoly]
  simp only [Pi.zero_apply, mul_zero, sub_zero, eval_mul, eval_sub, eval_add, eval_pow, eval_X,
    eval_C, eval_one, Matrix.det_fin_three, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 1),
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hc]; ring

/-- Along the Neimark–Sacker locus `b² - a b - c = 1` with `|a - b| ≤ 2`, the origin is a
discrete-time nonhyperbolic fixed point of `miraMap a b c` with a unit-modulus eigenvalue
`(a - b)/2 + i √(1 - ((a - b)/2)²)`. -/
theorem isDiscreteNonhyperbolicPt_miraMap_zero {a b c : ℝ} (hns : neimarkSackerLocus a b c)
    (hab : |a - b| ≤ 2) : Dynamics.IsDiscreteNonhyperbolicPt (miraMap a b c) 0 := by
  let re₀ : ℝ := (a - b) / 2; let im₀ : ℝ := Real.sqrt (1 - re₀ ^ 2); let z : ℂ := ⟨re₀, im₀⟩
  have hre_bd : |re₀| ≤ 1 := by
    rw [abs_le]; rcases abs_le.mp hab with ⟨h1, h2⟩; constructor <;> dsimp [re₀] <;> linarith
  have him_sq : im₀ ^ 2 = 1 - re₀ ^ 2 := Real.sq_sqrt (by nlinarith [abs_le.mp hre_bd])
  have hnorm_sq : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [z]; linarith [him_sq]
  have hnorm : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hquad : z ^ 2 - ((a - b : ℝ) : ℂ) * z + 1 = 0 := by
    apply Complex.ext
    · simp only [z, pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, zero_mul, sub_zero]
      dsimp [re₀] at him_sq ⊢; linarith [him_sq]
    · simp only [z, pow_two, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_im, zero_mul, add_zero]
      dsimp [re₀]; ring
  refine ⟨miraMap_zero a b c, (differentiable_miraMap a b c) 0, z, ?_, hnorm⟩
  rw [Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix,
    Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    charpoly_miraMap_zero_of_neimarkSacker hns]
  simp only [map_mul, map_add, map_sub, map_pow, aeval_X, aeval_C, map_one, Complex.coe_algebraMap]
  rw [← Complex.ofReal_sub, hquad, mul_zero]

/-! ### Section 2: Private Mira interval steppers and certifiers -/

private def ivScaleLit : ℤ := 10000000000000000000000
private lemma ivScale_eq_lit : ivScale = ivScaleLit := rfl
private lemma ivScaleLit_pos : (0 : ℤ) < ivScaleLit := by decide
private lemma ivScaleNat_real_eq : ((ivScaleNat : ℕ) : ℝ) = (ivScale : ℝ) := rfl

private def ivMin (a b : ℤ) : ℤ := if a ≤ b then a else b
private def ivMax (a b : ℤ) : ℤ := if b ≤ a then a else b
private def ivFloorDivScale (n : ℤ) : ℤ := Int.ediv n ivScaleLit
private def ivCeilDivScale (n : ℤ) : ℤ :=
  if Int.emod n ivScaleLit = 0 then Int.ediv n ivScaleLit else Int.add (Int.ediv n ivScaleLit) 1
private def ivAddFast (I J : ScaledInterval) : ScaledInterval :=
  ⟨Int.add I.lo J.lo, Int.add I.hi J.hi⟩
private def ivSubFast (I J : ScaledInterval) : ScaledInterval :=
  ⟨Int.sub I.lo J.hi, Int.sub I.hi J.lo⟩
private def ivScaleIntFast (k : ℤ) (I : ScaledInterval) : ScaledInterval :=
  if 0 ≤ k then ⟨Int.mul k I.lo, Int.mul k I.hi⟩ else ⟨Int.mul k I.hi, Int.mul k I.lo⟩
private def ivOfRatFast (num : ℤ) (den : ℕ) : ScaledInterval :=
  let n := Int.mul num ivScaleLit; let d := Int.ofNat den
  ⟨Int.ediv n d, if Int.emod n d = 0 then Int.ediv n d else Int.add (Int.ediv n d) 1⟩
private def ivMulFast (I J : ScaledInterval) : ScaledInterval :=
  let p1 := Int.mul I.lo J.lo; let p2 := Int.mul I.lo J.hi
  let p3 := Int.mul I.hi J.lo; let p4 := Int.mul I.hi J.hi
  ⟨ivFloorDivScale (ivMin (ivMin p1 p2) (ivMin p3 p4)),
   ivCeilDivScale (ivMax (ivMax p1 p2) (ivMax p3 p4))⟩
private def ivSqFast (I : ScaledInterval) : ScaledInterval :=
  let pMin := if 0 ≤ I.lo then Int.mul I.lo I.lo else if I.hi ≤ 0 then Int.mul I.hi I.hi else 0
  ⟨ivFloorDivScale pMin, ivCeilDivScale (ivMax (Int.mul I.lo I.lo) (Int.mul I.hi I.hi))⟩

private lemma ivFloorDiv_mul_le {a b : ℤ} (hb : 0 < b) : Int.ediv a b * b ≤ a := by
  have h1 := Int.emod_nonneg a hb.ne'
  have h2 : a / b * b + a % b = a := by rw [mul_comm]; exact Int.mul_ediv_add_emod a b
  change a / b * b ≤ a; linarith

private lemma le_ivCeilDiv_mul {a b : ℤ} (hb : 0 < b) :
    a ≤ (if Int.emod a b = 0 then Int.ediv a b else Int.add (Int.ediv a b) 1) * b := by
  have h1 := Int.emod_lt_of_pos a hb
  have h2 : a / b * b + a % b = a := by rw [mul_comm]; exact Int.mul_ediv_add_emod a b
  change a ≤ (if a % b = 0 then a / b else a / b + 1) * b
  split_ifs with h0
  · rw [h0, add_zero] at h2; exact h2.symm.le
  · rw [add_mul, one_mul]; linarith

private lemma ivAddFast_mem {I J : ScaledInterval} {x y : ℝ}
    (hx : I.mem ivScaleNat x) (hy : J.mem ivScaleNat y) :
    (ivAddFast I J).mem ivScaleNat (x + y) :=
  ScaledInterval.mem_add hx hy

private lemma ivSubFast_mem {I J : ScaledInterval} {x y : ℝ}
    (hx : I.mem ivScaleNat x) (hy : J.mem ivScaleNat y) :
    (ivSubFast I J).mem ivScaleNat (x - y) :=
  ScaledInterval.mem_sub hx hy

private lemma ivScaleIntFast_mem (k : ℤ) {I : ScaledInterval} {x : ℝ}
    (hx : I.mem ivScaleNat x) : (ivScaleIntFast k I).mem ivScaleNat ((k : ℝ) * x) :=
  ivScaleInt_mem k hx

private lemma ivOfRatFast_mem (num : ℤ) {den : ℕ} (hden : 0 < den) :
    (ivOfRatFast num den).mem ivScaleNat ((num : ℝ) / den) := by
  have hdz : (0 : ℤ) < Int.ofNat den := Int.natCast_pos.mpr hden
  have hdr : (0 : ℝ) < den := by exact_mod_cast hden
  rw [ScaledInterval.mem_def, ivScaleNat_real_eq]; dsimp [ivOfRatFast]
  have h1 : ((Int.ediv (Int.mul num ivScaleLit) (Int.ofNat den) : ℤ) : ℝ) * den ≤
      (num : ℝ) * ivScale := by exact_mod_cast ivFloorDiv_mul_le hdz
  have h2 : (num : ℝ) * ivScale ≤ ((if Int.emod (Int.mul num ivScaleLit) (Int.ofNat den) = 0
      then Int.ediv (Int.mul num ivScaleLit) (Int.ofNat den)
      else Int.add (Int.ediv (Int.mul num ivScaleLit) (Int.ofNat den)) 1 : ℤ) : ℝ) * den := by
    exact_mod_cast le_ivCeilDiv_mul hdz
  exact ⟨(div_le_div_iff₀ ivScale_real_pos hdr).mpr h1,
    (div_le_div_iff₀ hdr ivScale_real_pos).mpr h2⟩

private lemma ivMin_eq (a b : ℤ) : ivMin a b = min a b := (min_def a b).symm
private lemma ivMax_eq (a b : ℤ) : ivMax a b = max a b := by
  dsimp [ivMax]; rw [max_def]; split_ifs <;> omega

private lemma iv_prod_bounds {a b c d u v : ℝ} (hu : a ≤ u ∧ u ≤ b) (hv : c ≤ v ∧ v ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ u * v ∧
      u * v ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hl : ∀ s : ℝ, min (s * c) (s * d) ≤ s * v ∧ s * v ≤ max (s * c) (s * d) := fun s ↦ by
    rcases le_total 0 s with hs | hs
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hv.1 hs),
        le_trans (mul_le_mul_of_nonneg_left hv.2 hs) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hv.2 hs),
        le_trans (mul_le_mul_of_nonpos_left hv.1 hs) (le_max_left _ _)⟩
  rcases le_total 0 v with hv0 | hv0
  · exact ⟨le_trans (le_min (le_trans (min_le_left _ _) (hl a).1)
        (le_trans (min_le_right _ _) (hl b).1))
      (le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hu.1 hv0)),
      le_trans (le_trans (mul_le_mul_of_nonneg_right hu.2 hv0) (le_max_right _ _))
        (max_le (le_trans (hl a).2 (le_max_left _ _)) (le_trans (hl b).2 (le_max_right _ _)))⟩
  · exact ⟨le_trans (le_min (le_trans (min_le_left _ _) (hl a).1)
        (le_trans (min_le_right _ _) (hl b).1))
      (le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hu.2 hv0)),
      le_trans (le_trans (mul_le_mul_of_nonpos_right hu.1 hv0) (le_max_left _ _))
        (max_le (le_trans (hl a).2 (le_max_left _ _)) (le_trans (hl b).2 (le_max_right _ _)))⟩

private lemma ivDivScale_mem {pMin pMax : ℤ} {x : ℝ}
    (hlo : (pMin : ℝ) ≤ ((ivScale : ℝ) * x) * ivScale)
    (hhi : ((ivScale : ℝ) * x) * ivScale ≤ pMax) :
    (⟨ivFloorDivScale pMin, ivCeilDivScale pMax⟩ : ScaledInterval).mem ivScaleNat x := by
  have hS := ivScale_real_pos
  have hf : (ivFloorDivScale pMin : ℝ) * ivScale ≤ pMin := by
    exact_mod_cast ivFloorDiv_mul_le ivScaleLit_pos
  have hc : (pMax : ℝ) ≤ (ivCeilDivScale pMax : ℝ) * ivScale := by
    exact_mod_cast le_ivCeilDiv_mul ivScaleLit_pos
  rw [ScaledInterval.mem_def, ivScaleNat_real_eq, div_le_iff₀ hS, le_div_iff₀ hS]
  exact ⟨(mul_le_mul_iff_right₀ hS).mp (by linarith),
    (mul_le_mul_iff_right₀ hS).mp (by linarith)⟩

private lemma ivMulFast_mem {I J : ScaledInterval} {x y : ℝ}
    (hx : I.mem ivScaleNat x) (hy : J.mem ivScaleNat y) :
    (ivMulFast I J).mem ivScaleNat (x * y) := by
  rw [ScaledInterval.mem_def, ivScaleNat_real_eq, div_le_iff₀ ivScale_real_pos,
    le_div_iff₀ ivScale_real_pos] at hx hy
  have hx' : (I.lo : ℝ) ≤ (ivScale : ℝ) * x ∧ (ivScale : ℝ) * x ≤ I.hi :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : (J.lo : ℝ) ≤ (ivScale : ℝ) * y ∧ (ivScale : ℝ) * y ≤ J.hi :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hprod := iv_prod_bounds hx' hy'
  let pMin := min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))
  let pMax := max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))
  have hmul : ((ivScale : ℝ) * x) * ((ivScale : ℝ) * y) = ((ivScale : ℝ) * (x * y)) * ivScale := by
    ring
  have h1 : ivMin (ivMin (Int.mul I.lo J.lo) (Int.mul I.lo J.hi))
      (ivMin (Int.mul I.hi J.lo) (Int.mul I.hi J.hi)) = pMin := by simp only [ivMin_eq]; rfl
  have h2 : ivMax (ivMax (Int.mul I.lo J.lo) (Int.mul I.lo J.hi))
      (ivMax (Int.mul I.hi J.lo) (Int.mul I.hi J.hi)) = pMax := by simp only [ivMax_eq]; rfl
  change (⟨ivFloorDivScale _, ivCeilDivScale _⟩ : ScaledInterval).mem ivScaleNat (x * y)
  rw [h1, h2]
  exact ivDivScale_mem (by rw [← hmul]; exact_mod_cast hprod.1)
    (by rw [← hmul]; exact_mod_cast hprod.2)

private lemma ivSqFast_mem {I : ScaledInterval} {x : ℝ} (hx : I.mem ivScaleNat x) :
    (ivSqFast I).mem ivScaleNat (x ^ 2) := by
  have hx' := hx
  rw [ScaledInterval.mem_def, ivScaleNat_real_eq, div_le_iff₀ ivScale_real_pos,
    le_div_iff₀ ivScale_real_pos] at hx'
  let u : ℝ := (ivScale : ℝ) * x
  let pMin : ℤ := if 0 ≤ I.lo then I.lo * I.lo else if I.hi ≤ 0 then I.hi * I.hi else 0
  let pMax : ℤ := max (I.lo * I.lo) (I.hi * I.hi)
  have hmin : (pMin : ℝ) ≤ u ^ 2 := by
    dsimp [pMin]; split_ifs with h1 h2
    · push_cast; nlinarith [(by exact_mod_cast h1 : (0 : ℝ) ≤ I.lo)]
    · push_cast; nlinarith [(by exact_mod_cast h2 : (I.hi : ℝ) ≤ 0)]
    · push_cast; exact sq_nonneg u
  have hmax : u ^ 2 ≤ pMax := by
    dsimp [pMax]; push_cast; rcases le_total 0 u with hu | hu
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  have hsq : u ^ 2 = ((ivScale : ℝ) * x ^ 2) * ivScale := by dsimp [u]; ring
  have h2 : ivMax (Int.mul I.lo I.lo) (Int.mul I.hi I.hi) = pMax := by simp only [ivMax_eq]; rfl
  change (⟨ivFloorDivScale _, ivCeilDivScale _⟩ : ScaledInterval).mem ivScaleNat (x ^ 2)
  rw [show (if 0 ≤ I.lo then Int.mul I.lo I.lo else if I.hi ≤ 0 then Int.mul I.hi I.hi else 0)
    = pMin from rfl, h2]
  exact ivDivScale_mem (hsq ▸ hmin) (hsq ▸ hmax)

private lemma companion_mul_row (c0 c1 c2 : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (!![0, 1, 0; 0, 0, 1; c0, c1, c2] * M) i j = match i with
      | 0 => M 1 j | 1 => M 2 j | 2 => c0 * M 0 j + c1 * M 1 j + c2 * M 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  match i with
  | 0 => change 0 * _ + 1 * _ + 0 * _ = _; ring
  | 1 => change 0 * _ + 0 * _ + 1 * _ = _; ring
  | 2 => change c0 * _ + c1 * _ + c2 * _ = _; ring

private def miraGenStepVec (printed : Bool) (a b c : ScaledInterval) (v : ScaledVec3) :
    ScaledVec3 :=
  ⟨v.x1, v.x2,
    ivSubFast (ivAddFast (ivAddFast (ivMulFast b v.x0) (ivMulFast c v.x1)) (ivMulFast a v.x2))
      (ivSqFast (if printed then v.x0 else v.x1))⟩

private def miraGenStep (printed : Bool) (a b c : ScaledInterval) (st : ScaledVec3 × ScaledMat3) :
    ScaledVec3 × ScaledMat3 :=
  let v := st.1; let m := st.2
  let b' := if printed then ivSubFast b (ivScaleIntFast 2 v.x0) else b
  let c' := if printed then c else ivSubFast c (ivScaleIntFast 2 v.x1)
  let r2 : ScaledVec3 :=
    ⟨ivAddFast (ivAddFast (ivMulFast b' m.r0.x0) (ivMulFast c' m.r1.x0)) (ivMulFast a m.r2.x0),
     ivAddFast (ivAddFast (ivMulFast b' m.r0.x1) (ivMulFast c' m.r1.x1)) (ivMulFast a m.r2.x1),
     ivAddFast (ivAddFast (ivMulFast b' m.r0.x2) (ivMulFast c' m.r1.x2)) (ivMulFast a m.r2.x2)⟩
  (miraGenStepVec printed a b c v, ⟨m.r1, m.r2, r2⟩)

private def miraGenIterVec (printed : Bool) (a b c : ScaledInterval) :
    ℕ → ScaledVec3 → ScaledVec3
  | 0, v => v
  | k + 1, v => miraGenStepVec printed a b c (miraGenIterVec printed a b c k v)

private def miraGenIter (printed : Bool) (a b c : ScaledInterval) :
    ℕ → ScaledVec3 × ScaledMat3 → ScaledVec3 × ScaledMat3
  | 0, st => st
  | k + 1, st => miraGenStep printed a b c (miraGenIter printed a b c k st)

private def miraIterPointIv (aNum : ℤ) (aDen : ℕ) (bNum : ℤ) (bDen : ℕ)
    (cNum : ℤ) (cDen : ℕ) (p : ℕ) (x0 : Fin 3 → ℤ) : ScaledVec3 :=
  miraGenIterVec false (ivOfRatFast aNum aDen) (ivOfRatFast bNum bDen) (ivOfRatFast cNum cDen) p
    (ScaledVec3.ofScaled x0)

private def miraIterBallVecIv (aNum : ℤ) (aDen : ℕ) (bNum : ℤ) (bDen : ℕ)
    (cNum : ℤ) (cDen : ℕ) (p : ℕ) (x0 : Fin 3 → ℤ) (delta : ℤ) : ScaledVec3 :=
  miraGenIterVec false (ivOfRatFast aNum aDen) (ivOfRatFast bNum bDen) (ivOfRatFast cNum cDen) p
    (ScaledVec3.ball x0 delta)

private def miraIterBoxIv (aNum : ℤ) (aDen : ℕ) (bNum : ℤ) (bDen : ℕ)
    (cNum : ℤ) (cDen : ℕ) (p : ℕ) (x0 : Fin 3 → ℤ) (delta : ℤ) : ScaledVec3 × ScaledMat3 :=
  miraGenIter false (ivOfRatFast aNum aDen) (ivOfRatFast bNum bDen) (ivOfRatFast cNum cDen) p
    (ScaledVec3.ball x0 delta, ScaledMat3.id)

private def miraIterPointMatIv (aNum : ℤ) (aDen : ℕ) (bNum : ℤ) (bDen : ℕ)
    (cNum : ℤ) (cDen : ℕ) (p : ℕ) (x0 : Fin 3 → ℤ) : ScaledMat3 :=
  (miraGenIter false (ivOfRatFast aNum aDen) (ivOfRatFast bNum bDen) (ivOfRatFast cNum cDen) p
    (ScaledVec3.ofScaled x0, ScaledMat3.id)).2

private def miraIterKrawczykEps0 (aNum : ℤ) (aDen : ℕ) (bNum : ℤ) (bDen : ℕ)
    (cNum : ℤ) (cDen : ℕ) (p : ℕ) (x0 : Fin 3 → ℤ) (Bint : Fin 3 → Fin 3 → ℤ) : ℤ :=
  krawczykEps0 Bint (miraIterPointIv aNum aDen bNum bDen cNum cDen p x0) x0

private def miraIterKrawczykAlpha (aNum : ℤ) (aDen : ℕ) (bNum : ℤ) (bDen : ℕ)
    (cNum : ℤ) (cDen : ℕ) (p : ℕ) (x0 : Fin 3 → ℤ) (delta : ℤ)
    (Bint : Fin 3 → Fin 3 → ℤ) : ℤ :=
  krawczykAlpha Bint (miraIterBoxIv aNum aDen bNum bDen cNum cDen p x0 delta).2

private def miraPrintedIterBoxIv (aNum : ℤ) (aDen : ℕ) (bNum : ℤ) (bDen : ℕ)
    (cNum : ℤ) (cDen : ℕ) (p : ℕ) (x0 : Fin 3 → ℤ) (delta : ℤ) : ScaledMat3 :=
  (miraGenIter true (ivOfRatFast aNum aDen) (ivOfRatFast bNum bDen) (ivOfRatFast cNum cDen) p
    (ScaledVec3.ball x0 delta, ScaledMat3.id)).2

private def miraPrintedMVTCheck (aNum : ℤ) (aDen : ℕ) (bNum : ℤ) (bDen : ℕ)
    (cNum : ℤ) (cDen : ℕ) (p : ℕ) (x0 : Fin 3 → ℤ) (delta : ℤ) : Bool :=
  let Fx0 := (miraGenIter true (ivOfRatFast aNum aDen) (ivOfRatFast bNum bDen)
    (ivOfRatFast cNum cDen) p (ScaledVec3.ofScaled x0, ScaledMat3.id)).1
  let Jbox := miraPrintedIterBoxIv aNum aDen bNum bDen cNum cDen p x0 delta
  decide ((Jbox.sub ScaledMat3.id).rowNormInfBound * delta <
    (Fx0.sub (ScaledVec3.ofScaled x0)).absMinMax * ivScale)

private noncomputable def miraGenMap (printed : Bool) (a b c : ℝ) : (Fin 3 → ℝ) → Fin 3 → ℝ :=
  if printed then miraMapPrinted a b c else miraMap a b c

private lemma miraGenStepVec_mem (printed : Bool) {aIv bIv cIv : ScaledInterval} {a b c : ℝ}
    (ha : aIv.mem ivScaleNat a) (hb : bIv.mem ivScaleNat b) (hc : cIv.mem ivScaleNat c)
    {v : ScaledVec3} {x : Fin 3 → ℝ} (hx : v.mem x) :
    (miraGenStepVec printed aIv bIv cIv v).mem (miraGenMap printed a b c x) := by
  have hlin : (ivAddFast (ivAddFast (ivMulFast bIv v.x0) (ivMulFast cIv v.x1))
      (ivMulFast aIv v.x2)).mem ivScaleNat (b * x 0 + c * x 1 + a * x 2) :=
    ivAddFast_mem (ivAddFast_mem (ivMulFast_mem hb hx.1) (ivMulFast_mem hc hx.2.1))
      (ivMulFast_mem ha hx.2.2)
  cases printed
  · exact ⟨hx.2.1, hx.2.2, ivSubFast_mem hlin (ivSqFast_mem hx.2.1)⟩
  · exact ⟨hx.2.1, hx.2.2, ivSubFast_mem hlin (ivSqFast_mem hx.1)⟩

private lemma miraGenIterVec_mem (printed : Bool) {aIv bIv cIv : ScaledInterval} {a b c : ℝ}
    (ha : aIv.mem ivScaleNat a) (hb : bIv.mem ivScaleNat b) (hc : cIv.mem ivScaleNat c) :
    ∀ (k : ℕ) {v : ScaledVec3} {x : Fin 3 → ℝ}, v.mem x →
      (miraGenIterVec printed aIv bIv cIv k v).mem ((miraGenMap printed a b c)^[k] x)
  | 0, _, _, hx => hx
  | k + 1, v, x, hx => by
      rw [miraGenIterVec, Function.iterate_succ_apply']
      exact miraGenStepVec_mem printed ha hb hc (miraGenIterVec_mem printed ha hb hc k hx)

private lemma miraGenStep_mem (printed : Bool) {aIv bIv cIv : ScaledInterval} {a b c : ℝ}
    (ha : aIv.mem ivScaleNat a) (hb : bIv.mem ivScaleNat b) (hc : cIv.mem ivScaleNat c)
    {v : ScaledVec3} {m : ScaledMat3} {x : Fin 3 → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hx : v.mem x) (hm : m.mem M) :
    (miraGenStep printed aIv bIv cIv (v, m)).1.mem (miraGenMap printed a b c x) ∧
      (miraGenStep printed aIv bIv cIv (v, m)).2.mem
        (Dynamics.jacobianMatrix (miraGenMap printed a b c) x * M) := by
  let b' := if printed then ivSubFast bIv (ivScaleIntFast 2 v.x0) else bIv
  let c' := if printed then cIv else ivSubFast cIv (ivScaleIntFast 2 v.x1)
  let br : ℝ := if printed then b - 2 * x 0 else b
  let cr : ℝ := if printed then c else c - 2 * x 1
  have hb' : b'.mem ivScaleNat br := by
    cases printed
    · exact hb
    · have hs := ivScaleIntFast_mem 2 hx.1; norm_cast at hs; exact ivSubFast_mem hb hs
  have hc' : c'.mem ivScaleNat cr := by
    cases printed
    · have hs := ivScaleIntFast_mem 2 hx.2.1; norm_cast at hs; exact ivSubFast_mem hc hs
    · exact hc
  have hjac : Dynamics.jacobianMatrix (miraGenMap printed a b c) x =
      !![0, 1, 0; 0, 0, 1; br, cr, a] := by
    cases printed <;>
      simp [miraGenMap, jacobianMatrix_miraMap, jacobianMatrix_miraMapPrinted, br, cr]
  refine ⟨miraGenStepVec_mem printed ha hb hc hx, ?_⟩
  rw [hjac]; dsimp only [miraGenStep]
  have hr0 : (!![0, 1, 0; 0, 0, 1; br, cr, a] * M) 0 = M 1 := by
    ext j; rw [companion_mul_row]
  have hr1 : (!![0, 1, 0; 0, 0, 1; br, cr, a] * M) 1 = M 2 := by
    ext j; rw [companion_mul_row]
  refine ⟨hr0 ▸ hm.2.1, hr1 ▸ hm.2.2, ?_, ?_, ?_⟩
  · rw [companion_mul_row]
    exact ivAddFast_mem (ivAddFast_mem (ivMulFast_mem hb' hm.1.1) (ivMulFast_mem hc' hm.2.1.1))
      (ivMulFast_mem ha hm.2.2.1)
  · rw [companion_mul_row]
    exact ivAddFast_mem (ivAddFast_mem (ivMulFast_mem hb' hm.1.2.1)
      (ivMulFast_mem hc' hm.2.1.2.1)) (ivMulFast_mem ha hm.2.2.2.1)
  · rw [companion_mul_row]
    exact ivAddFast_mem (ivAddFast_mem (ivMulFast_mem hb' hm.1.2.2)
      (ivMulFast_mem hc' hm.2.1.2.2)) (ivMulFast_mem ha hm.2.2.2.2)

private lemma miraGenIter_mem (printed : Bool) {aIv bIv cIv : ScaledInterval} {a b c : ℝ}
    (ha : aIv.mem ivScaleNat a) (hb : bIv.mem ivScaleNat b) (hc : cIv.mem ivScaleNat c) :
    ∀ (k : ℕ) {v : ScaledVec3} {m : ScaledMat3} {x : Fin 3 → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ},
      v.mem x → m.mem M →
      (miraGenIter printed aIv bIv cIv k (v, m)).1.mem ((miraGenMap printed a b c)^[k] x) ∧
        (miraGenIter printed aIv bIv cIv k (v, m)).2.mem
          (Dynamics.jacobianMatrix ((miraGenMap printed a b c)^[k]) x * M)
  | 0, _, _, _, _, hx, hm => by
      rw [miraGenIter, Function.iterate_zero, jacobianMatrix_id, one_mul]; exact ⟨hx, hm⟩
  | k + 1, v, m, x, M, hx, hm => by
      obtain ⟨ihv, ihm⟩ := miraGenIter_mem printed ha hb hc k hx hm
      have hdiff : Differentiable ℝ (miraGenMap printed a b c) := by
        cases printed <;>
          [exact differentiable_miraMap a b c; exact differentiable_miraMapPrinted a b c]
      rw [miraGenIter, Function.iterate_succ_apply', jacobianMatrix_iterate_succ hdiff,
        Matrix.mul_assoc]
      exact miraGenStep_mem printed ha hb hc ihv ihm

private lemma miraIterPointIv_mem {aNum : ℤ} {aDen : ℕ} {bNum : ℤ} {bDen : ℕ}
    {cNum : ℤ} {cDen : ℕ} (haDen : 0 < aDen) (hbDen : 0 < bDen) (hcDen : 0 < cDen)
    (p : ℕ) (x0 : Fin 3 → ℤ) :
    (miraIterPointIv aNum aDen bNum bDen cNum cDen p x0).mem
      ((miraMap ((aNum : ℝ) / aDen) ((bNum : ℝ) / bDen) ((cNum : ℝ) / cDen))^[p]
        (scaledVec3 x0)) :=
  miraGenIterVec_mem false (ivOfRatFast_mem aNum haDen) (ivOfRatFast_mem bNum hbDen)
    (ivOfRatFast_mem cNum hcDen) p (ScaledVec3.ofScaled_mem x0)

private lemma miraIterBallVecIv_mem {aNum : ℤ} {aDen : ℕ} {bNum : ℤ} {bDen : ℕ}
    {cNum : ℤ} {cDen : ℕ} (haDen : 0 < aDen) (hbDen : 0 < bDen) (hcDen : 0 < cDen)
    (p : ℕ) (x0 : Fin 3 → ℤ) {delta : ℤ} (hdelta : 0 ≤ delta) {y : Fin 3 → ℝ}
    (hy : y ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale)) :
    (miraIterBallVecIv aNum aDen bNum bDen cNum cDen p x0 delta).mem
      ((miraMap ((aNum : ℝ) / aDen) ((bNum : ℝ) / bDen) ((cNum : ℝ) / cDen))^[p] y) :=
  miraGenIterVec_mem false (ivOfRatFast_mem aNum haDen) (ivOfRatFast_mem bNum hbDen)
    (ivOfRatFast_mem cNum hcDen) p ((mem_closedBall_scaledVec3_iff_ball hdelta).mp hy)

private lemma miraIterBoxIv_mem {aNum : ℤ} {aDen : ℕ} {bNum : ℤ} {bDen : ℕ}
    {cNum : ℤ} {cDen : ℕ} (haDen : 0 < aDen) (hbDen : 0 < bDen) (hcDen : 0 < cDen)
    (p : ℕ) (x0 : Fin 3 → ℤ) {delta : ℤ} (hdelta : 0 ≤ delta) {y : Fin 3 → ℝ}
    (hy : y ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale)) :
    (miraIterBoxIv aNum aDen bNum bDen cNum cDen p x0 delta).2.mem
      (Dynamics.jacobianMatrix
        ((miraMap ((aNum : ℝ) / aDen) ((bNum : ℝ) / bDen) ((cNum : ℝ) / cDen))^[p]) y) := by
  simpa [miraGenMap, miraIterBoxIv] using (miraGenIter_mem false (ivOfRatFast_mem aNum haDen)
    (ivOfRatFast_mem bNum hbDen) (ivOfRatFast_mem cNum hcDen) p
    ((mem_closedBall_scaledVec3_iff_ball hdelta).mp hy) ScaledMat3.id_mem).2

private lemma miraIterPointMatIv_mem {aNum : ℤ} {aDen : ℕ} {bNum : ℤ} {bDen : ℕ}
    {cNum : ℤ} {cDen : ℕ} (haDen : 0 < aDen) (hbDen : 0 < bDen) (hcDen : 0 < cDen)
    (p : ℕ) (x0 : Fin 3 → ℤ) :
    (miraIterPointMatIv aNum aDen bNum bDen cNum cDen p x0).mem
      (Dynamics.jacobianMatrix ((miraMap ((aNum : ℝ) / aDen) ((bNum : ℝ) / bDen)
        ((cNum : ℝ) / cDen))^[p]) (scaledVec3 x0)) := by
  simpa [miraGenMap, miraIterPointMatIv] using (miraGenIter_mem false (ivOfRatFast_mem aNum haDen)
    (ivOfRatFast_mem bNum hbDen) (ivOfRatFast_mem cNum hcDen) p
    (ScaledVec3.ofScaled_mem x0) ScaledMat3.id_mem).2

private def miraCheckKrawczyk (aNum : ℤ) (aDen : ℕ) (bNum : ℤ) (bDen : ℕ)
    (cNum : ℤ) (cDen : ℕ) (p : ℕ) (x0 : Fin 3 → ℤ) (delta : ℤ)
    (Bint : Fin 3 → Fin 3 → ℤ) : Bool :=
  let eps0 := miraIterKrawczykEps0 aNum aDen bNum bDen cNum cDen p x0 Bint
  let alpha := miraIterKrawczykAlpha aNum aDen bNum bDen cNum cDen p x0 delta Bint
  decide (ivMat3DetInt Bint ≠ 0) && decide (eps0 * ivScale + alpha * delta < delta * ivScale)

private def miraCheckNotPeriod (aNum : ℤ) (aDen : ℕ) (bNum : ℤ) (bDen : ℕ)
    (cNum : ℤ) (cDen : ℕ) (k : ℕ) (x0 : Fin 3 → ℤ) (delta : ℤ) : Bool :=
  decide (0 < ((miraIterBallVecIv aNum aDen bNum bDen cNum cDen k x0 delta).sub
    (ScaledVec3.ball x0 delta)).absMinMax)

private def miraCheckCharpoly4 (aNum : ℤ) (aDen : ℕ) (bNum : ℤ) (bDen : ℕ)
    (cNum : ℤ) (cDen : ℕ) (p : ℕ) (x0 : Fin 3 → ℤ) (delta : ℤ) (n0 n1 n2 n3 : ℤ) : Bool :=
  let J := (miraIterBoxIv aNum aDen bNum bDen cNum cDen p x0 delta).2
  decide (n0 < n1) && decide (n1 < n2) && decide (n2 < n3) &&
    decide ((J.charpolyAt (ivOfScaled n0)).hi < 0) &&
    decide (0 < (J.charpolyAt (ivOfScaled n1)).lo) &&
    decide ((J.charpolyAt (ivOfScaled n2)).hi < 0) &&
    decide (0 < (J.charpolyAt (ivOfScaled n3)).lo)

private def miraCheckCRH (aNum : ℤ) (aDen : ℕ) (bNum : ℤ) (bDen : ℕ)
    (cNum : ℤ) (cDen : ℕ) (p : ℕ) (x0 : Fin 3 → ℤ) (delta : ℤ) : Bool :=
  let J := (miraIterBoxIv aNum aDen bNum bDen cNum cDen p x0 delta).2
  decide (0 < J.crhA3.lo) && decide (0 < J.crhA2.lo) && decide (0 < J.crhA1.lo) &&
    decide (0 < J.crhA0.lo) && decide (0 < J.crhH.lo)

private lemma not_isFixedPt_iterate_of_check {aNum : ℤ} {aDen : ℕ} {bNum : ℤ} {bDen : ℕ}
    {cNum : ℤ} {cDen : ℕ} (haDen : 0 < aDen) (hbDen : 0 < bDen) (hcDen : 0 < cDen)
    {k : ℕ} {x0 : Fin 3 → ℤ} {delta : ℤ} (hdelta : 0 ≤ delta)
    (hchk : miraCheckNotPeriod aNum aDen bNum bDen cNum cDen k x0 delta = true)
    {x : Fin 3 → ℝ} (hx : x ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale)) :
    ((miraMap ((aNum : ℝ) / aDen) ((bNum : ℝ) / bDen) ((cNum : ℝ) / cDen))^[k]) x ≠ x := by
  simp only [miraCheckNotPeriod, decide_eq_true_eq] at hchk
  exact not_isFixedPt_of_scaledVec3 (miraIterBallVecIv_mem haDen hbDen hcDen k x0 hdelta hx)
    ((mem_closedBall_scaledVec3_iff_ball hdelta).mp hx) hchk

private lemma existsUnique_of_check {aNum : ℤ} {aDen : ℕ} {bNum : ℤ} {bDen : ℕ}
    {cNum : ℤ} {cDen : ℕ} (haDen : 0 < aDen) (hbDen : 0 < bDen) (hcDen : 0 < cDen)
    {p : ℕ} {x0 : Fin 3 → ℤ} {delta : ℤ} (hdelta : 0 < delta) {Bint : Fin 3 → Fin 3 → ℤ}
    (hchk : miraCheckKrawczyk aNum aDen bNum bDen cNum cDen p x0 delta Bint = true) :
    ∃! x : Fin 3 → ℝ, x ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale) ∧
      Function.IsFixedPt
        ((miraMap ((aNum : ℝ) / aDen) ((bNum : ℝ) / bDen) ((cNum : ℝ) / cDen))^[p]) x := by
  simp only [miraCheckKrawczyk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact existsUnique_fixedPt_of_ivKrawczyk (differentiable_miraMap_iterate _ _ _ p) x0 delta hdelta
    Bint _ _ (miraIterPointIv_mem haDen hbDen hcDen p x0)
    (fun y hy ↦ miraIterBoxIv_mem haDen hbDen hcDen p x0 hdelta.le hy) hchk.1 hchk.2

private lemma hasThreeRealMultipliers_of_check {aNum : ℤ} {aDen : ℕ} {bNum : ℤ} {bDen : ℕ}
    {cNum : ℤ} {cDen : ℕ} (haDen : 0 < aDen) (hbDen : 0 < bDen) (hcDen : 0 < cDen)
    {p : ℕ} (hp : 1 ≤ p) {x0 : Fin 3 → ℤ} {delta : ℤ} (hdelta : 0 ≤ delta) {n0 n1 n2 n3 : ℤ}
    (hchk : miraCheckCharpoly4 aNum aDen bNum bDen cNum cDen p x0 delta n0 n1 n2 n3 = true)
    {x : Fin 3 → ℝ} (hx : x ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale))
    (hfp : Function.IsFixedPt
      ((miraMap ((aNum : ℝ) / aDen) ((bNum : ℝ) / bDen) ((cNum : ℝ) / cDen))^[p]) x) :
    ∃ r₁ ∈ Set.Ioo ((n0 : ℝ) / ivScale) ((n1 : ℝ) / ivScale),
      ∃ r₂ ∈ Set.Ioo ((n1 : ℝ) / ivScale) ((n2 : ℝ) / ivScale),
        ∃ r₃ ∈ Set.Ioo ((n2 : ℝ) / ivScale) ((n3 : ℝ) / ivScale),
          HasThreeRealMultipliers
            (miraMap ((aNum : ℝ) / aDen) ((bNum : ℝ) / bDen) ((cNum : ℝ) / cDen)) p x r₁ r₂ r₃ := by
  simp only [miraCheckCharpoly4, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hn01, hn12⟩, hn23⟩, hs0⟩, hs1⟩, hs2⟩, hs3⟩
  exact hasThreeRealMultipliers_of_ivCharpoly4 hp hfp ((differentiable_miraMap_iterate _ _ _ p) x)
    (miraIterBoxIv_mem haDen hbDen hcDen p x0 hdelta hx) hn01 hn12 hn23 hs0 hs1 hs2 hs3

private abbrev MiraCoreRes (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (B : Set (Fin 3 → ℝ)) (p : ℕ)
    (n0 n1 n2 n3 : ℤ) : Prop :=
  (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[p]) x) ∧
    ∀ x ∈ B, Function.IsFixedPt (f^[p]) x → Function.minimalPeriod f x = p ∧
      ∃ r₁ ∈ Set.Ioo ((n0 : ℝ) / ivScale) ((n1 : ℝ) / ivScale),
        ∃ r₂ ∈ Set.Ioo ((n1 : ℝ) / ivScale) ((n2 : ℝ) / ivScale),
          ∃ r₃ ∈ Set.Ioo ((n2 : ℝ) / ivScale) ((n3 : ℝ) / ivScale),
            HasThreeRealMultipliers f p x r₁ r₂ r₃

private abbrev MiraSaddleRes (R : ((Fin 3 → ℝ) → Fin 3 → ℝ) → ℕ → (Fin 3 → ℝ) → Prop)
    (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (B : Set (Fin 3 → ℝ)) (p : ℕ) : Prop :=
  (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[p]) x) ∧
    ∀ x ∈ B, Function.IsFixedPt (f^[p]) x →
      Function.minimalPeriod f x = p ∧ R f p x ∧ Dynamics.IsDiscreteSaddlePt (f^[p]) x

private lemma certify_mira5_threeReal {bNum : ℤ} {bDen : ℕ} {cNum : ℤ} {cDen : ℕ}
    (hbDen : 0 < bDen) (hcDen : 0 < cDen)
    {x0 : Fin 3 → ℤ} {Bint : Fin 3 → Fin 3 → ℤ} {n0 n1 n2 n3 : ℤ}
    (hkraw : miraCheckKrawczyk (-5) 2 bNum bDen cNum cDen 5 x0 100000000 Bint = true)
    (hnp1 : miraCheckNotPeriod (-5) 2 bNum bDen cNum cDen 1 x0 100000000 = true)
    (hcp4 : miraCheckCharpoly4 (-5) 2 bNum bDen cNum cDen 5 x0 100000000 n0 n1 n2 n3 = true) :
    MiraCoreRes (miraMap ((-5 : ℤ) / (2 : ℕ)) ((bNum : ℝ) / bDen) ((cNum : ℝ) / cDen))
      (Metric.closedBall (scaledVec3 x0) ((100000000 : ℤ) / ivScale)) 5 n0 n1 n2 n3 := by
  refine ⟨existsUnique_of_check (by decide) hbDen hcDen (by decide) hkraw, fun x hx hfp ↦ ?_⟩
  have hne1 : miraMap ((-5 : ℤ) / (2 : ℕ)) ((bNum : ℝ) / bDen) ((cNum : ℝ) / cDen) x ≠ x := by
    simpa [Function.iterate_one] using
      not_isFixedPt_iterate_of_check (by decide) hbDen hcDen (by decide) hnp1 hx
  exact ⟨minimalPeriod_eq_five hfp hne1,
    hasThreeRealMultipliers_of_check (by decide) hbDen hcDen (by decide) (by decide) hcp4 hx hfp⟩

private lemma certify_mira10_threeReal {bNum : ℤ} {bDen : ℕ} {cNum : ℤ} {cDen : ℕ}
    (hbDen : 0 < bDen) (hcDen : 0 < cDen)
    {x0 : Fin 3 → ℤ} {Bint : Fin 3 → Fin 3 → ℤ} {n0 n1 n2 n3 : ℤ}
    (hkraw : miraCheckKrawczyk (-5) 2 bNum bDen cNum cDen 10 x0 100000000 Bint = true)
    (hnp1 : miraCheckNotPeriod (-5) 2 bNum bDen cNum cDen 1 x0 100000000 = true)
    (hnp2 : miraCheckNotPeriod (-5) 2 bNum bDen cNum cDen 2 x0 100000000 = true)
    (hnp5 : miraCheckNotPeriod (-5) 2 bNum bDen cNum cDen 5 x0 100000000 = true)
    (hcp4 : miraCheckCharpoly4 (-5) 2 bNum bDen cNum cDen 10 x0 100000000 n0 n1 n2 n3 = true) :
    MiraCoreRes (miraMap ((-5 : ℤ) / (2 : ℕ)) ((bNum : ℝ) / bDen) ((cNum : ℝ) / cDen))
      (Metric.closedBall (scaledVec3 x0) ((100000000 : ℤ) / ivScale)) 10 n0 n1 n2 n3 := by
  refine ⟨existsUnique_of_check (by decide) hbDen hcDen (by decide) hkraw, fun x hx hfp ↦ ?_⟩
  have hne1 : miraMap ((-5 : ℤ) / (2 : ℕ)) ((bNum : ℝ) / bDen) ((cNum : ℝ) / cDen) x ≠ x := by
    simpa [Function.iterate_one] using
      not_isFixedPt_iterate_of_check (by decide) hbDen hcDen (by decide) hnp1 hx
  exact ⟨minimalPeriod_eq_ten hfp hne1
      (not_isFixedPt_iterate_of_check (by decide) hbDen hcDen (by decide) hnp2 hx)
      (not_isFixedPt_iterate_of_check (by decide) hbDen hcDen (by decide) hnp5 hx),
    hasThreeRealMultipliers_of_check (by decide) hbDen hcDen (by decide) (by decide) hcp4 hx hfp⟩

private lemma isQUSS_of_core {p : ℕ} {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {B : Set (Fin 3 → ℝ)}
    {n0 n1 n2 n3 : ℤ} (h0 : -ivScale ≤ n0) (h1u : n1 ≤ ivScale) (h1l : -ivScale ≤ n1)
    (h2u : n2 ≤ ivScale) (h2l : ivScale ≤ n2) (hcore : MiraCoreRes f B p n0 n1 n2 n3) :
    MiraSaddleRes IsQUSSPt f B p := ⟨hcore.1, fun x hx hfp ↦ by
  obtain ⟨hmp, r₁, hr1, r₂, hr2, r₃, hr3, hmult⟩ := hcore.2 x hx hfp
  have hq : IsQUSSPt f p x := ⟨r₁, r₃, r₂, hasThreeRealMultipliers_perm132 hmult,
    abs_lt_one_of_Ioo_scaled h0 h1u hr1, one_lt_abs_of_Ioo_scaled (Or.inr h2l) hr3,
    abs_lt_one_of_Ioo_scaled h1l h2u hr2⟩
  exact ⟨hmp, hq, hq.isDiscreteSaddlePt⟩⟩

private lemma isPUSS_of_core {p : ℕ} {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {B : Set (Fin 3 → ℝ)}
    {n0 n1 n2 n3 : ℤ} (h1u : n1 ≤ -ivScale) (h1l : -ivScale ≤ n1) (h2u : n2 ≤ ivScale)
    (h2l : -ivScale ≤ n2) (h3u : n3 ≤ ivScale) (hcore : MiraCoreRes f B p n0 n1 n2 n3) :
    MiraSaddleRes IsPUSSPt f B p := ⟨hcore.1, fun x hx hfp ↦ by
  obtain ⟨hmp, r₁, hr1, r₂, hr2, r₃, hr3, hmult⟩ := hcore.2 x hx hfp
  have hp : IsPUSSPt f p x := ⟨r₂, r₃, r₁, hasThreeRealMultipliers_perm231 hmult,
    abs_lt_one_of_Ioo_scaled h1l h2u hr2, abs_lt_one_of_Ioo_scaled h2l h3u hr3,
    one_lt_abs_of_Ioo_scaled (Or.inl h1u) hr1⟩
  exact ⟨hmp, hp, hp.isDiscreteSaddlePt⟩⟩

private lemma isQUUS_of_core {p : ℕ} {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {B : Set (Fin 3 → ℝ)}
    {n0 n1 n2 n3 : ℤ} (h1u : n1 ≤ -ivScale) (h1l : -ivScale ≤ n1) (h2u : n2 ≤ ivScale)
    (h2l : ivScale ≤ n2) (hcore : MiraCoreRes f B p n0 n1 n2 n3) :
    MiraSaddleRes IsQUUSPt f B p := ⟨hcore.1, fun x hx hfp ↦ by
  obtain ⟨hmp, r₁, hr1, r₂, hr2, r₃, hr3, hmult⟩ := hcore.2 x hx hfp
  have hq : IsQUUSPt f p x := ⟨r₂, r₃, r₁, hasThreeRealMultipliers_perm231 hmult,
    abs_lt_one_of_Ioo_scaled h1l h2u hr2, one_lt_abs_of_Ioo_scaled (Or.inr h2l) hr3,
    one_lt_abs_of_Ioo_scaled (Or.inl h1u) hr1⟩
  exact ⟨hmp, hq, hq.isDiscreteSaddlePt⟩⟩

private lemma isPSSS_of_core {p : ℕ} {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {B : Set (Fin 3 → ℝ)}
    {n0 n1 n2 n3 : ℤ} (h0 : -ivScale ≤ n0) (h1u : n1 ≤ ivScale) (h1l : -ivScale ≤ n1)
    (h2u : n2 ≤ ivScale) (h2l : -ivScale ≤ n2) (h3u : n3 ≤ ivScale)
    (hcore : MiraCoreRes f B p n0 n1 n2 n3) :
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[p]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[p]) x →
        Function.minimalPeriod f x = p ∧ IsPSSSPt f p x ∧
          Dynamics.IsDiscreteAttractingPt (f^[p]) x :=
  ⟨hcore.1, fun x hx hfp ↦ by
    obtain ⟨hmp, r₁, hr1, r₂, hr2, r₃, hr3, hmult⟩ := hcore.2 x hx hfp
    have hp : IsPSSSPt f p x := ⟨r₁, r₂, r₃, hmult, abs_lt_one_of_Ioo_scaled h0 h1u hr1,
      abs_lt_one_of_Ioo_scaled h1l h2u hr2, abs_lt_one_of_Ioo_scaled h2l h3u hr3⟩
    exact ⟨hmp, hp, hp.isDiscreteAttractingPt⟩⟩

/-! ### Section 3: Verified constants and certified Mira resonant cycles at A, B, C -/

/-- Scaled center of the Point A period-5 node `P₅^{sss}`. -/
def miraA_P5X0 : Fin 3 → ℤ
  | 0 => -3126083087467780093469 | 1 => 297553709052467976854 | 2 => 2564495347218507583421
lemma miraA_P5X0_def (i : Fin 3) : miraA_P5X0 i = match i with
  | 0 => -3126083087467780093469 | 1 => 297553709052467976854
  | 2 => 2564495347218507583421 := by fin_cases i <;> rfl
private def miraA_P5Bint : Fin 3 → Fin 3 → ℤ
  | 0, 0 => 226523127655576303163890 | 0, 1 => 520035531045704658699041
  | 0, 2 => 208955898903783290519738 | 1, 0 => -198106075623356097401907
  | 1, 1 => -436996731153201424578103 | 1, 2 => -167927784106807797504370
  | 2, 0 => 149540183238986626807109 | 2, 1 => 314325769971592119193917
  | 2, 2 => 111905032309740467293052

/-- Scaled center of the Point A period-5 saddle `Q₅^{uss}`. -/
def miraA_Q5X0 : Fin 3 → ℤ
  | 0 => -912701951906357910352 | 1 => 3310601435754247548209 | 2 => -4688088424230943422949
lemma miraA_Q5X0_def (i : Fin 3) : miraA_Q5X0 i = match i with
  | 0 => -912701951906357910352 | 1 => 3310601435754247548209
  | 2 => -4688088424230943422949 := by fin_cases i <;> rfl
private def miraA_Q5Bint : Fin 3 → Fin 3 → ℤ
  | 0, 0 => -174726761637873799785237 | 0, 1 => -532551879007229158559321
  | 0, 2 => -306744324152589421084442 | 1, 0 => 74638300983464939300975
  | 1, 1 => 250722690860659997600352 | 1, 2 => 152292530329074938617677
  | 2, 0 => 12793880554832299944444 | 2, 1 => 8916113357327478706030
  | 2, 2 => -7175502084449701612549

/-- Scaled center of the Point B period-5 saddle `P₅^{uss}`. -/
def miraB_P5X0 : Fin 3 → ℤ
  | 0 => -3177312154671561894448 | 1 => 254977586878231551050 | 2 => 2696617474110398792778
lemma miraB_P5X0_def (i : Fin 3) : miraB_P5X0 i = match i with
  | 0 => -3177312154671561894448 | 1 => 254977586878231551050
  | 2 => 2696617474110398792778 := by fin_cases i <;> rfl
private def miraB_P5Bint : Fin 3 → Fin 3 → ℤ
  | 0, 0 => 229915488777558244636491 | 0, 1 => 530132916680417443655292
  | 0, 2 => 213907442483211672460800 | 1, 0 => -197003764397456273817822
  | 1, 1 => -437696684006883608421912 | 1, 2 => -169651039927811326188176
  | 2, 0 => 145166533041550847382112 | 2, 1 => 307974580196679267527087
  | 2, 2 => 111139862055979026031123

/-- Scaled center of the Point B period-5 saddle `Q₅^{uss}`. -/
def miraB_Q5X0 : Fin 3 → ℤ
  | 0 => -870137341186848050266 | 1 => 3384422633174805417938 | 2 => -4853302717889609786927
lemma miraB_Q5X0_def (i : Fin 3) : miraB_Q5X0 i = match i with
  | 0 => -870137341186848050266 | 1 => 3384422633174805417938
  | 2 => -4853302717889609786927 := by fin_cases i <;> rfl
private def miraB_Q5Bint : Fin 3 → Fin 3 → ℤ
  | 0, 0 => -170956564273361176661799 | 0, 1 => -521165972042029882482280
  | 0, 2 => -300066952401736960832470 | 1, 0 => 74237722557412140335489
  | 1, 1 => 248542836012956891818223 | 1, 2 => 150500728557710370770070
  | 2, 0 => 10095333202294276323566 | 2, 1 => 2430598559911901839953
  | 2, 2 => -10108569288666206741026

/-- Scaled center of the Point B period-10 node `P₁₀^{sss}`. -/
def miraB_P10X0 : Fin 3 → ℤ
  | 0 => -2783390993922011787669 | 1 => -37128048336710311491 | 2 => 3023258659321416854773
lemma miraB_P10X0_def (i : Fin 3) : miraB_P10X0 i = match i with
  | 0 => -2783390993922011787669 | 1 => -37128048336710311491
  | 2 => 3023258659321416854773 := by fin_cases i <;> rfl
private def miraB_P10Bint : Fin 3 → Fin 3 → ℤ
  | 0, 0 => -81289864483402040029931 | 0, 1 => -168939905600653123600425
  | 0, 2 => -137397499921261898446099 | 1, 0 => 14766536266641433253502
  | 1, 1 => 34731933876299648547232 | 1, 2 => 59126762297658143938883
  | 2, 0 => -26165473480204956739709 | 2, 1 => -69579324254126605500582
  | 2, 2 => -74641981121542141601480

/-- Scaled center of the Point C period-5 saddle `P₅^{uss}`. -/
def miraC_P5X0 : Fin 3 → ℤ
  | 0 => -3228186569103758558894 | 1 => 218738521589359245780 | 2 => 2817110429924958410241
lemma miraC_P5X0_def (i : Fin 3) : miraC_P5X0 i = match i with
  | 0 => -3228186569103758558894 | 1 => 218738521589359245780
  | 2 => 2817110429924958410241 := by fin_cases i <;> rfl
private def miraC_P5Bint : Fin 3 → Fin 3 → ℤ
  | 0, 0 => 233278732559423769520850 | 0, 1 => 540097382120892744223041
  | 0, 2 => 218642651846759509673467 | 1, 0 => -196361300347790104386018
  | 1, 1 => -439092669417543672314795 | 1, 2 => -171365245143400087105444
  | 2, 0 => 141709651738280738497137 | 2, 1 => 303155170427716013764047
  | 2, 2 => 110622664609221508157597

/-- Scaled center of the Point C doubly unstable period-5 saddle `Q₅^{uus}`. -/
def miraC_Q5X0 : Fin 3 → ℤ
  | 0 => -833563061292972374359 | 1 => 3455527445207627522644 | 2 => -5008935437929051965207
lemma miraC_Q5X0_def (i : Fin 3) : miraC_Q5X0 i = match i with
  | 0 => -833563061292972374359 | 1 => 3455527445207627522644
  | 2 => -5008935437929051965207 := by fin_cases i <;> rfl
private def miraC_Q5Bint : Fin 3 → Fin 3 → ℤ
  | 0, 0 => -167873025382263739402368 | 0, 1 => -512330996852363533251499
  | 0, 2 => -294968525620781848138314 | 1, 0 => 73865840005513211024217
  | 1, 1 => 246823701548395335513494 | 1, 2 => 149099904804190356846951
  | 2, 0 => 7907797983831113995774 | 2, 1 => -2763131377821147181415
  | 2, 2 => -12420566317085756314065

/-- Scaled center of the Point C period-10 stable focus `P₁₀`. -/
def miraC_P10X0 : Fin 3 → ℤ
  | 0 => -2687928743428848750913 | 1 => -153520910398243232677 | 2 => 3219821663201180765876
lemma miraC_P10X0_def (i : Fin 3) : miraC_P10X0 i = match i with
  | 0 => -2687928743428848750913 | 1 => -153520910398243232677
  | 2 => 3219821663201180765876 := by fin_cases i <;> rfl
private def miraC_P10Bint : Fin 3 → Fin 3 → ℤ
  | 0, 0 => -18124481253983619592114 | 0, 1 => -30216428331856852253902
  | 0, 2 => -48651736800352837842805 | 1, 0 => -30667037604903429922615
  | 1, 1 => -65496622927516415017772 | 1, 2 => -5480468442942037552305
  | 2, 0 => 29052020251750749787996 | 2, 1 => 52766202502945920045457
  | 2, 2 => 1724994761174914139912

/-- Scaled center of the Point C period-10 saddle `Q₁₀^{uss}`. -/
def miraC_Q10X0 : Fin 3 → ℤ
  | 0 => -1053425099947276741653 | 1 => 3686051553677827367124 | 2 => -5285692485029005328394
lemma miraC_Q10X0_def (i : Fin 3) : miraC_Q10X0 i = match i with
  | 0 => -1053425099947276741653 | 1 => 3686051553677827367124
  | 2 => -5285692485029005328394 := by fin_cases i <;> rfl
private def miraC_Q10Bint : Fin 3 → Fin 3 → ℤ
  | 0, 0 => -324207337712223785919790 | 0, 1 => -748364785304334414855198
  | 0, 2 => -529196516169198851365043 | 1, 0 => 256808844939422832526587
  | 1, 1 => 574331706930750496346724 | 1, 2 => 428149997180601986433918
  | 2, 0 => -244307021245409946866836 | 2, 1 => -513092422689970237838223
  | 2, 2 => -408290153254702934067805

private lemma miraA_P5_checks :
    miraCheckCharpoly4 (-5) 2 (-85578) 100000 (-245869) 100000 5 miraA_P5X0 100000000
      (-ivScale) (-9900000000000000000000) 7000000000000000000000 ivScale = true ∧
    0 < ((miraIterBoxIv (-5) 2 (-85578) 100000 (-245869) 100000 5 miraA_P5X0 100000000).2.charpolyAt
      (ivOfScaled 5000000000000000000000)).lo := by decide

/-- Certified pre-bifurcation period-5 stable node `P₅^{sss}` at parameter Point A, with
minimal period `5`, `IsPSSSPt`, `IsDiscreteAttractingPt`, and isolated multipliers in
`(-1, -0.99)`, `(0.5, 0.7)`, and `(0.7, 1)` (verifying positivity of the third multiplier). -/
theorem miraA_P5 :
    let f := miraMap (-5 / 2) (-85578 / 100000) (-245869 / 100000)
    let B := Metric.closedBall (scaledVec3 miraA_P5X0) ((10 ^ 8 : ℝ) / ivScale)
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[5]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[5]) x →
        Function.minimalPeriod f x = 5 ∧ IsPSSSPt f 5 x ∧
          Dynamics.IsDiscreteAttractingPt (f^[5]) x ∧
          ∃ r₁ ∈ Set.Ioo (-1 : ℝ) (-99 / 100),
            ∃ r₂ ∈ Set.Ioo (1 / 2 : ℝ) (7 / 10),
              ∃ r₃ ∈ Set.Ioo (7 / 10 : ℝ) 1, HasThreeRealMultipliers f 5 x r₁ r₂ r₃ := by
  intro f B
  have hcore := certify_mira5_threeReal (bNum := -85578) (bDen := 100000) (cNum := -245869)
    (cDen := 100000) (x0 := miraA_P5X0) (Bint := miraA_P5Bint) (n0 := -ivScale)
    (n1 := -9900000000000000000000) (n2 := 7000000000000000000000) (n3 := ivScale)
    (by decide) (by decide) (by decide) (by decide) miraA_P5_checks.1
  rw [show f = miraMap ((-5 : ℤ) / (2 : ℕ)) ((-85578 : ℤ) / (100000 : ℕ))
        ((-245869 : ℤ) / (100000 : ℕ)) by dsimp [f]; norm_num,
      show B = Metric.closedBall (scaledVec3 miraA_P5X0) ((100000000 : ℤ) / ivScale) by
        dsimp [B]; norm_num]
  refine ⟨hcore.1, fun x hx hfp ↦ ?_⟩
  obtain ⟨hmp, r₁, hr1, r₂, hr2, r₃, hr3, hmult⟩ := hcore.2 x hx hfp
  let P := (Dynamics.jacobianMatrix ((miraMap ((-5 : ℤ) / (2 : ℕ))
    ((-85578 : ℤ) / (100000 : ℕ)) ((-245869 : ℤ) / (100000 : ℕ)))^[5]) x).charpoly
  have hM := miraIterBoxIv_mem (aNum := -5) (aDen := 2) (bNum := -85578) (bDen := 100000)
    (cNum := -245869) (cDen := 100000) (by decide) (by decide) (by decide) 5 miraA_P5X0
    (by decide) hx
  have hmid : 0 < P.eval ((5000000000000000000000 : ℤ) / (ivScale : ℝ)) := pos_of_iv_lo_pos
    (ScaledMat3.charpolyAt_mem hM (ivOfScaled_mem 5000000000000000000000)) miraA_P5_checks.2
  have hc_lt : P.eval ((7000000000000000000000 : ℤ) / (ivScale : ℝ)) < 0 := by
    have hcp := miraA_P5_checks.1
    simp only [miraCheckCharpoly4, Bool.and_eq_true, decide_eq_true_eq] at hcp
    exact neg_of_iv_hi_neg
      (ScaledMat3.charpolyAt_mem hM (ivOfScaled_mem 7000000000000000000000)) hcp.1.2
  obtain ⟨rmid, hrmid_Icc, hrmid_zero⟩ := intermediate_value_Icc'
    (by norm_num [ivScale_def] : ((5000000000000000000000 : ℤ) : ℝ) / ivScale <
      ((7000000000000000000000 : ℤ) : ℝ) / ivScale).le P.continuousOn ⟨hc_lt.le, hmid.le⟩
  change P.eval rmid = 0 at hrmid_zero
  have hrmid_Ioo : rmid ∈ Set.Ioo (1 / 2 : ℝ) (7 / 10) := by
    rw [show (1 / 2 : ℝ) = ((5000000000000000000000 : ℤ) : ℝ) / ivScale by norm_num [ivScale_def],
      show (7 / 10 : ℝ) = ((7000000000000000000000 : ℤ) : ℝ) / ivScale by norm_num [ivScale_def]]
    exact ⟨lt_of_le_of_ne hrmid_Icc.1 (fun h ↦ by linarith [h ▸ hrmid_zero]),
      lt_of_le_of_ne hrmid_Icc.2 (fun h ↦ by linarith [h ▸ hrmid_zero])⟩
  have hr2' : r₂ ∈ Set.Ioo (1 / 2 : ℝ) (7 / 10) := by
    have hr2_eq : rmid = r₂ := by
      have hprod : ((rmid - r₁) * (rmid - r₂)) * (rmid - r₃) = 0 := by
        have hev := congrArg (Polynomial.eval rmid) hmult.2.2.2; change P.eval rmid = _ at hev
        simpa [hrmid_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C] using hev.symm
      have hr1' : r₁ < -99 / 100 := by norm_num [ivScale_def] at hr1 ⊢; exact hr1.2
      have hr3' : 7 / 10 < r₃ := by norm_num [ivScale_def] at hr3; exact hr3.1
      exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
        (sub_ne_zero.mpr (hrmid_Ioo.2.trans hr3').ne))).resolve_left
        (sub_ne_zero.mpr (hr1'.trans (by linarith [hrmid_Ioo.1])).ne'))
    exact hr2_eq ▸ hrmid_Ioo
  have hr1' : r₁ ∈ Set.Ioo (-1 : ℝ) (-99 / 100) := by norm_num [ivScale_def] at hr1 ⊢; exact hr1
  have hr3' : r₃ ∈ Set.Ioo (7 / 10 : ℝ) 1 := by norm_num [ivScale_def] at hr3; exact hr3
  have hpsss : IsPSSSPt (miraMap ((-5 : ℤ) / (2 : ℕ)) ((-85578 : ℤ) / (100000 : ℕ))
      ((-245869 : ℤ) / (100000 : ℕ))) 5 x :=
    ⟨r₁, r₂, r₃, hmult, abs_lt.mpr ⟨hr1'.1, hr1'.2.trans (by norm_num)⟩,
      abs_lt.mpr ⟨(by norm_num : (-1 : ℝ) < 1 / 2).trans hr2'.1, hr2'.2.trans (by norm_num)⟩,
      abs_lt.mpr ⟨(by norm_num : (-1 : ℝ) < 7 / 10).trans hr3'.1, hr3'.2⟩⟩
  exact ⟨hmp, hpsss, hpsss.isDiscreteAttractingPt, r₁, hr1', r₂, hr2', r₃, hr3', hmult⟩

/-- Certified pre-bifurcation period-5 tangential saddle `Q₅^{uss}` at parameter Point A. -/
theorem miraA_Q5 :
    let f := miraMap (-5 / 2) (-85578 / 100000) (-245869 / 100000)
    let B := Metric.closedBall (scaledVec3 miraA_Q5X0) ((10 ^ 8 : ℝ) / ivScale)
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[5]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[5]) x →
        Function.minimalPeriod f x = 5 ∧ IsQUSSPt f 5 x ∧
          Dynamics.IsDiscreteSaddlePt (f^[5]) x := by
  intro f B
  have hcore := certify_mira5_threeReal (bNum := -85578) (bDen := 100000) (cNum := -245869)
    (cDen := 100000) (x0 := miraA_Q5X0) (Bint := miraA_Q5Bint) (n0 := -ivScale) (n1 := 0)
    (n2 := ivScale) (n3 := 15000000000000000000000) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  rw [show f = miraMap ((-5 : ℤ) / (2 : ℕ)) ((-85578 : ℤ) / (100000 : ℕ))
        ((-245869 : ℤ) / (100000 : ℕ)) by dsimp [f]; norm_num,
      show B = Metric.closedBall (scaledVec3 miraA_Q5X0) ((100000000 : ℤ) / ivScale) by
        dsimp [B]; norm_num]
  exact isQUSS_of_core (by decide) (by decide) (by decide) (by decide) (by decide) hcore

/-- Certified intermediate-stage period-5 saddle `P₅^{uss}` (node doubled first) at Point B. -/
theorem miraB_P5 :
    let f := miraMap (-5 / 2) (-8545207 / 10000000) (-24613842 / 10000000)
    let B := Metric.closedBall (scaledVec3 miraB_P5X0) ((10 ^ 8 : ℝ) / ivScale)
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[5]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[5]) x →
        Function.minimalPeriod f x = 5 ∧ IsPUSSPt f 5 x ∧
          Dynamics.IsDiscreteSaddlePt (f^[5]) x := by
  intro f B
  have hcore := certify_mira5_threeReal (bNum := -8545207) (bDen := 10000000) (cNum := -24613842)
    (cDen := 10000000) (x0 := miraB_P5X0) (Bint := miraB_P5Bint) (n0 := -15000000000000000000000)
    (n1 := -ivScale) (n2 := 7000000000000000000000) (n3 := ivScale) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [show f = miraMap ((-5 : ℤ) / (2 : ℕ)) ((-8545207 : ℤ) / (10000000 : ℕ))
        ((-24613842 : ℤ) / (10000000 : ℕ)) by dsimp [f]; norm_num,
      show B = Metric.closedBall (scaledVec3 miraB_P5X0) ((100000000 : ℤ) / ivScale) by
        dsimp [B]; norm_num]
  exact isPUSS_of_core (by decide) (by decide) (by decide) (by decide) (by decide) hcore

/-- Certified intermediate-stage period-5 saddle `Q₅^{uss}` at Point B. -/
theorem miraB_Q5 :
    let f := miraMap (-5 / 2) (-8545207 / 10000000) (-24613842 / 10000000)
    let B := Metric.closedBall (scaledVec3 miraB_Q5X0) ((10 ^ 8 : ℝ) / ivScale)
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[5]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[5]) x →
        Function.minimalPeriod f x = 5 ∧ IsQUSSPt f 5 x ∧
          Dynamics.IsDiscreteSaddlePt (f^[5]) x := by
  intro f B
  have hcore := certify_mira5_threeReal (bNum := -8545207) (bDen := 10000000) (cNum := -24613842)
    (cDen := 10000000) (x0 := miraB_Q5X0) (Bint := miraB_Q5Bint) (n0 := -ivScale) (n1 := 0)
    (n2 := ivScale) (n3 := 15000000000000000000000) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  rw [show f = miraMap ((-5 : ℤ) / (2 : ℕ)) ((-8545207 : ℤ) / (10000000 : ℕ))
        ((-24613842 : ℤ) / (10000000 : ℕ)) by dsimp [f]; norm_num,
      show B = Metric.closedBall (scaledVec3 miraB_Q5X0) ((100000000 : ℤ) / ivScale) by
        dsimp [B]; norm_num]
  exact isQUSS_of_core (by decide) (by decide) (by decide) (by decide) (by decide) hcore

/-- Certified intermediate-stage period-10 stable node `P₁₀^{sss}` at Point B. -/
theorem miraB_P10 :
    let f := miraMap (-5 / 2) (-8545207 / 10000000) (-24613842 / 10000000)
    let B := Metric.closedBall (scaledVec3 miraB_P10X0) ((10 ^ 8 : ℝ) / ivScale)
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[10]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[10]) x →
        Function.minimalPeriod f x = 10 ∧ IsPSSSPt f 10 x ∧
          Dynamics.IsDiscreteAttractingPt (f^[10]) x := by
  intro f B
  have hcore := certify_mira10_threeReal (bNum := -8545207) (bDen := 10000000) (cNum := -24613842)
    (cDen := 10000000) (x0 := miraB_P10X0) (Bint := miraB_P10Bint) (n0 := 0)
    (n1 := 5000000000000000000000) (n2 := 7000000000000000000000) (n3 := ivScale)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show f = miraMap ((-5 : ℤ) / (2 : ℕ)) ((-8545207 : ℤ) / (10000000 : ℕ))
        ((-24613842 : ℤ) / (10000000 : ℕ)) by dsimp [f]; norm_num,
      show B = Metric.closedBall (scaledVec3 miraB_P10X0) ((100000000 : ℤ) / ivScale) by
        dsimp [B]; norm_num]
  exact isPSSS_of_core (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hcore

/-- Certified post-bifurcation period-5 saddle `P₅^{uss}` at Point C. -/
theorem miraC_P5 :
    let f := miraMap (-5 / 2) (-8533 / 10000) (-2464 / 1000)
    let B := Metric.closedBall (scaledVec3 miraC_P5X0) ((10 ^ 8 : ℝ) / ivScale)
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[5]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[5]) x →
        Function.minimalPeriod f x = 5 ∧ IsPUSSPt f 5 x ∧
          Dynamics.IsDiscreteSaddlePt (f^[5]) x := by
  intro f B
  have hcore := certify_mira5_threeReal (bNum := -8533) (bDen := 10000) (cNum := -2464)
    (cDen := 1000) (x0 := miraC_P5X0) (Bint := miraC_P5Bint) (n0 := -15000000000000000000000)
    (n1 := -ivScale) (n2 := 7000000000000000000000) (n3 := ivScale) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [show f = miraMap ((-5 : ℤ) / (2 : ℕ)) ((-8533 : ℤ) / (10000 : ℕ))
        ((-2464 : ℤ) / (1000 : ℕ)) by dsimp [f]; norm_num,
      show B = Metric.closedBall (scaledVec3 miraC_P5X0) ((100000000 : ℤ) / ivScale) by
        dsimp [B]; norm_num]
  exact isPUSS_of_core (by decide) (by decide) (by decide) (by decide) (by decide) hcore

/-- Certified post-bifurcation doubly unstable period-5 saddle `Q₅^{uus}` at Point C. -/
theorem miraC_Q5 :
    let f := miraMap (-5 / 2) (-8533 / 10000) (-2464 / 1000)
    let B := Metric.closedBall (scaledVec3 miraC_Q5X0) ((10 ^ 8 : ℝ) / ivScale)
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[5]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[5]) x →
        Function.minimalPeriod f x = 5 ∧ IsQUUSPt f 5 x ∧
          Dynamics.IsDiscreteSaddlePt (f^[5]) x := by
  intro f B
  have hcore := certify_mira5_threeReal (bNum := -8533) (bDen := 10000) (cNum := -2464)
    (cDen := 1000) (x0 := miraC_Q5X0) (Bint := miraC_Q5Bint) (n0 := -15000000000000000000000)
    (n1 := -ivScale) (n2 := ivScale) (n3 := 15000000000000000000000) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [show f = miraMap ((-5 : ℤ) / (2 : ℕ)) ((-8533 : ℤ) / (10000 : ℕ))
        ((-2464 : ℤ) / (1000 : ℕ)) by dsimp [f]; norm_num,
      show B = Metric.closedBall (scaledVec3 miraC_Q5X0) ((100000000 : ℤ) / ivScale) by
        dsimp [B]; norm_num]
  exact isQUUS_of_core (by decide) (by decide) (by decide) (by decide) hcore

private lemma miraC_P10_krawczyk :
    miraCheckKrawczyk (-5) 2 (-8533) 10000 (-2464) 1000 10 miraC_P10X0 100000000
      miraC_P10Bint = true := by decide
private lemma miraC_P10_np :
    (miraCheckNotPeriod (-5) 2 (-8533) 10000 (-2464) 1000 1 miraC_P10X0 100000000 &&
      miraCheckNotPeriod (-5) 2 (-8533) 10000 (-2464) 1000 2 miraC_P10X0 100000000 &&
      miraCheckNotPeriod (-5) 2 (-8533) 10000 (-2464) 1000 5 miraC_P10X0 100000000) = true := by
  decide
private lemma miraC_P10_crh :
    miraCheckCRH (-5) 2 (-8533) 10000 (-2464) 1000 10 miraC_P10X0 100000000 = true := by decide

/-- Certified post-bifurcation period-10 stable orbit `P₁₀` at Point C, proved attracting via
the 3D Cayley–Routh–Hurwitz criterion (accommodating complex conjugate multipliers). -/
theorem miraC_P10 :
    let f := miraMap (-5 / 2) (-8533 / 10000) (-2464 / 1000)
    let B := Metric.closedBall (scaledVec3 miraC_P10X0) ((10 ^ 8 : ℝ) / ivScale)
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[10]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[10]) x →
        Function.minimalPeriod f x = 10 ∧ Dynamics.IsDiscreteAttractingPt (f^[10]) x := by
  intro f B
  rw [show f = miraMap ((-5 : ℤ) / (2 : ℕ)) ((-8533 : ℤ) / (10000 : ℕ))
        ((-2464 : ℤ) / (1000 : ℕ)) by dsimp [f]; norm_num,
      show B = Metric.closedBall (scaledVec3 miraC_P10X0) ((100000000 : ℤ) / ivScale) by
        dsimp [B]; norm_num]
  refine ⟨existsUnique_of_check (by decide) (by decide) (by decide) (by decide) miraC_P10_krawczyk,
    fun x hx hfp ↦ ?_⟩
  have hnp := miraC_P10_np; simp only [Bool.and_eq_true] at hnp
  have hne1 : miraMap ((-5 : ℤ) / (2 : ℕ)) ((-8533 : ℤ) / (10000 : ℕ))
      ((-2464 : ℤ) / (1000 : ℕ)) x ≠ x := by
    simpa [Function.iterate_one] using
      not_isFixedPt_iterate_of_check (by decide) (by decide) (by decide) (by decide) hnp.1.1 hx
  have hcrh := miraC_P10_crh; simp only [miraCheckCRH, Bool.and_eq_true, decide_eq_true_eq] at hcrh
  rcases hcrh with ⟨⟨⟨⟨h3, h2⟩, h1⟩, h0⟩, hH⟩
  exact ⟨minimalPeriod_eq_ten hfp hne1
      (not_isFixedPt_iterate_of_check (by decide) (by decide) (by decide) (by decide) hnp.1.2 hx)
      (not_isFixedPt_iterate_of_check (by decide) (by decide) (by decide) (by decide) hnp.2 hx),
    isDiscreteAttractingPt_of_ivCRH hfp ((differentiable_miraMap_iterate _ _ _ 10) x)
      (miraIterBoxIv_mem (by decide) (by decide) (by decide) 10 miraC_P10X0 (by decide) hx)
      h3 h2 h1 h0 hH⟩

/-- Certified post-bifurcation period-10 tangential saddle `Q₁₀^{uss}` at Point C. -/
theorem miraC_Q10 :
    let f := miraMap (-5 / 2) (-8533 / 10000) (-2464 / 1000)
    let B := Metric.closedBall (scaledVec3 miraC_Q10X0) ((10 ^ 8 : ℝ) / ivScale)
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[10]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[10]) x →
        Function.minimalPeriod f x = 10 ∧ IsQUSSPt f 10 x ∧
          Dynamics.IsDiscreteSaddlePt (f^[10]) x := by
  intro f B
  have hcore := certify_mira10_threeReal (bNum := -8533) (bDen := 10000) (cNum := -2464)
    (cDen := 1000) (x0 := miraC_Q10X0) (Bint := miraC_Q10Bint) (n0 := 0)
    (n1 := 5000000000000000000000) (n2 := ivScale) (n3 := 15000000000000000000000)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show f = miraMap ((-5 : ℤ) / (2 : ℕ)) ((-8533 : ℤ) / (10000 : ℕ))
        ((-2464 : ℤ) / (1000 : ℕ)) by dsimp [f]; norm_num,
      show B = Metric.closedBall (scaledVec3 miraC_Q10X0) ((100000000 : ℤ) / ivScale) by
        dsimp [B]; norm_num]
  exact isQUSS_of_core (by decide) (by decide) (by decide) (by decide) (by decide) hcore

/-! ### Section 4: Mira quasiperiodic ICC sample (`Mira Q A`) -/

/-- Scaled sample point along the pre-bifurcation quasiperiodic ICC at parameters `Mira Q A`. -/
def miraQA_sampleX0 : Fin 3 → ℤ
  | 0 => -695786909279929612474 | 1 => 3216323460119099464983 | 2 => -4689196992722060325002
lemma miraQA_sampleX0_def (i : Fin 3) : miraQA_sampleX0 i = match i with
  | 0 => -695786909279929612474 | 1 => 3216323460119099464983
  | 2 => -4689196992722060325002 := by fin_cases i <;> rfl

private lemma miraQA_checks :
    (0 < ((miraIterPointIv (-5) 2 (-862501) 1000000 (-2463746) 1000000 5
      miraQA_sampleX0).sub (ScaledVec3.ofScaled miraQA_sampleX0)).absMinMax) ∧
    ((miraIterPointMatIv (-5) 2 (-862501) 1000000 (-2463746) 1000000 5
      miraQA_sampleX0).charpolyAt (ivOfScaled (-ivScale))).hi < 0 ∧
    0 < ((miraIterPointMatIv (-5) 2 (-862501) 1000000 (-2463746) 1000000 5
      miraQA_sampleX0).charpolyAt (ivOfScaled (-9500000000000000000000))).lo := by decide

/-- Certified quasiperiodic ICC sample at parameters `Mira Q A`: the sample point is not
period-5 fixed, and the Jacobian of `F^[5]` at the sample point possesses a real doubling
eigenvalue in `(-1, -0.95)`. -/
theorem miraQA_sample :
    let F := miraMap (-5 / 2) (-862501 / 1000000) (-2463746 / 1000000)
    (F^[5]) (scaledVec3 miraQA_sampleX0) ≠ scaledVec3 miraQA_sampleX0 ∧
      ∃ r ∈ Set.Ioo (-1 : ℝ) (-0.95 : ℝ),
        (r : ℂ) ∈ Dynamics.complexifiedSpectrum
          (Matrix.toLin' (Dynamics.jacobianMatrix (F^[5]) (scaledVec3 miraQA_sampleX0))) := by
  intro F
  rw [show F = miraMap ((-5 : ℤ) / (2 : ℕ)) ((-862501 : ℤ) / (1000000 : ℕ))
    ((-2463746 : ℤ) / (1000000 : ℕ)) by dsimp [F]; norm_num]
  obtain ⟨hfp, hm1, hm095⟩ := miraQA_checks
  refine ⟨not_isFixedPt_of_scaledVec3
    (miraIterPointIv_mem (by decide) (by decide) (by decide) 5 miraQA_sampleX0)
    (ScaledVec3.ofScaled_mem miraQA_sampleX0) hfp, ?_⟩
  have hM := miraIterPointMatIv_mem (aNum := -5) (aDen := 2) (bNum := -862501)
    (bDen := 1000000) (cNum := -2463746) (cDen := 1000000) (by decide) (by decide) (by decide) 5
    miraQA_sampleX0
  have hlt := neg_of_iv_hi_neg (ScaledMat3.charpolyAt_mem hM (ivOfScaled_mem (-ivScale))) hm1
  have hgt := pos_of_iv_lo_pos
    (ScaledMat3.charpolyAt_mem hM (ivOfScaled_mem (-9500000000000000000000))) hm095
  rw [show ((-ivScale : ℤ) : ℝ) / ivScale = -1 by norm_num [ivScale_def]] at hlt
  rw [show ((-9500000000000000000000 : ℤ) : ℝ) / ivScale = -0.95 by norm_num [ivScale_def]] at hgt
  let P := (Dynamics.jacobianMatrix ((miraMap ((-5 : ℤ) / (2 : ℕ)) ((-862501 : ℤ) /
    (1000000 : ℕ)) ((-2463746 : ℤ) / (1000000 : ℕ)))^[5]) (scaledVec3 miraQA_sampleX0)).charpoly
  change P.eval (-1) < 0 at hlt; change 0 < P.eval (-0.95) at hgt
  obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ -0.95)
    P.continuousOn ⟨hlt.le, hgt.le⟩
  change P.eval r = 0 at hr0
  refine ⟨r, ⟨lt_of_le_of_ne hrIcc.1 (fun h ↦ by linarith [h ▸ hr0]),
    lt_of_le_of_ne hrIcc.2 (fun h ↦ by linarith [h ▸ hr0])⟩, ?_⟩
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    ← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply, Complex.coe_algebraMap,
    Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
  change ((P.eval r : ℝ) : ℂ) = 0; rw [hr0, Complex.ofReal_zero]

/-! ### Section 5: Erratum 2 on the verbatim printed map `miraMapPrinted` -/

/-- For every choice of `(a, b, c)`, the verbatim printed map `miraMapPrinted a b c` fails to
be injective. -/
theorem not_injective_miraMapPrinted (a b c : ℝ) : ¬ Function.Injective (miraMapPrinted a b c) := by
  intro hinj; by_cases hb : b = 0
  · subst hb
    have heq : miraMapPrinted a 0 c ![1, 0, 0] = miraMapPrinted a 0 c ![-1, 0, 0] := by
      ext i; fin_cases i <;> simp
    have hxy := congrFun (hinj heq) 0; norm_num at hxy
  · have heq : miraMapPrinted a b c ![0, 0, 0] = miraMapPrinted a b c ![b, 0, 0] := by
      ext i; fin_cases i <;> simp [pow_two]
    exact hb (by simpa using (congrFun (hinj heq) 0).symm)

/-- Along the plane `x₀ = b / 2`, the Jacobian matrix of `miraMapPrinted a b c` is singular. -/
theorem det_jacobianMatrix_miraMapPrinted_singular (a b c y z : ℝ) :
    (Dynamics.jacobianMatrix (miraMapPrinted a b c) ![b / 2, y, z]).det = 0 := by
  rw [jacobianMatrix_miraMapPrinted, Matrix.det_fin_three]; simp [show b - 2 * (b / 2) = 0 by ring]

private lemma miraPrinted_no_P5_check :
    miraPrintedMVTCheck (-5) 2 (-85578) 100000 (-245869) 100000 5 miraA_P5X0
      10000000000000000000 = true := by decide

/-- Inside the ball of radius `10^{-3} = 10^{19} / ivScale` around `miraA_P5X0`, the fifth
iterate of `miraMapPrinted (-2.5) (-0.85578) (-2.45869)` has no fixed point. -/
theorem miraMapPrinted_no_P5_near_miraA_P5 :
    ∀ y ∈ Metric.closedBall (scaledVec3 miraA_P5X0) ((10 ^ 19 : ℝ) / ivScale),
      ¬ Function.IsFixedPt ((miraMapPrinted (-2.5) (-0.85578) (-2.45869))^[5]) y := by
  rw [show miraMapPrinted (-2.5) (-0.85578) (-2.45869) = miraMapPrinted ((-5 : ℤ) / (2 : ℕ))
        ((-85578 : ℤ) / (100000 : ℕ)) ((-245869 : ℤ) / (100000 : ℕ)) by norm_num,
      show ((10 ^ 19 : ℝ) / ivScale) = ((10000000000000000000 : ℤ) : ℝ) / ivScale by norm_num]
  have hchk := miraPrinted_no_P5_check; simp only [miraPrintedMVTCheck, decide_eq_true_eq] at hchk
  have ha := ivOfRatFast_mem (-5) (by decide : 0 < 2)
  have hb := ivOfRatFast_mem (-85578) (by decide : 0 < 100000)
  have hc := ivOfRatFast_mem (-245869) (by decide : 0 < 100000)
  exact not_isFixedPt_in_ball_of_ivMVT (differentiable_miraMapPrinted_iterate _ _ _ 5)
    miraA_P5X0 _ (by decide) _ _
    (miraGenIter_mem true ha hb hc 5 (ScaledVec3.ofScaled_mem miraA_P5X0) ScaledMat3.id_mem).1
    (fun y hy ↦ by
      simpa [miraGenMap, miraPrintedIterBoxIv] using (miraGenIter_mem true ha hb hc 5
        ((mem_closedBall_scaledVec3_iff_ball (by decide)).mp hy) ScaledMat3.id_mem).2) hchk

end Papers.arxiv_2509_12943
