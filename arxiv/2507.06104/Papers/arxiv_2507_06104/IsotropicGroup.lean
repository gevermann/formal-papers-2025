module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bruno, Gabriele Peluso, "Moduli
   space of spin connections on three-dimensional homogeneous spaces", arXiv:2507.06104 (v1),
   https://arxiv.org/abs/2507.06104. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.SpecialOrthogonalThree
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.RepresentationTheory.SU2.Basic
import PaperLib.RepresentationTheory.SU2.RotationDescent
import PaperLib.Topology.Circle.MapDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Basic.Real.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Center
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Frame
import TauCeti.RepresentationTheory.SU2.ConjugacyClasses
import TauCeti.RepresentationTheory.SU2.Weyl.Basic

/-!
# Algebraic and Topological Structure of `SO(3)` and `Hom(SO(3), SU(2))`

Formalizes the group-theoretic and Lie-theoretic prerequisites for Section 5 (isotropic spaces)
of Matteo Bruno and Gabriele Peluso, *"Moduli space of spin connections on three-dimensional
homogeneous spaces"* (`arXiv:2507.06104v1`), under standard Lean axioms.

## Main declarations

* `eq_one_of_mem_center_so3`, `center_so3_eq_bot`: triviality of the center `Z(SO(3)) = ⊥`.
* `isSimpleGroup_so3`: simplicity of `SO(3)`.
* `exists_su2_euler_angles`, `isotropic_su2_hom_eq_one`: Euler-angle decomposition on `SU(2)` and
  triviality of every homomorphism `SO(3) →* SU(2)`.
* `exists_conj_eq_id_of_continuousMonoidHom_so3_ne_one`: every nontrivial continuous endomorphism
  of `SO(3)` is inner (conjugate to `id`).

## Source correspondence

`arXiv:2507.06104v1`, Section 5 (`paper.tex`, lines 475–508):
simplicity and inner automorphisms of `SO(3)` and absence of nontrivial homomorphisms
`SO(3) → SU(2)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_06104

open Function Matrix Real Topology TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

private abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Structure of `SO(3)`: Center, Simplicity, Euler Angles, Innerness,
`Hom(SO(3), SU(2))` -/

/-- Every element in the center of `SO(3)` is the identity. -/
theorem eq_one_of_mem_center_so3 (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hg : g ∈ Subgroup.center (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) : g = 1 :=
  Matrix.SpecialOrthogonalGroup.eq_one_of_mem_center_of_odd
    (IsUnit.isRegular (by norm_num : IsUnit (2 : ℝ))) g (by decide) hg

/-- The center of `SO(3)` is trivial: `Z(SO(3)) = ⊥`. -/
theorem center_so3_eq_bot :
    Subgroup.center (Matrix.specialOrthogonalGroup (Fin 3) ℝ) = ⊥ :=
  eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr (eq_one_of_mem_center_so3 g hg)

private def rotY_su2Mat (β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos β : ℂ), -(Real.sin β : ℂ); (Real.sin β : ℂ), (Real.cos β : ℂ)]

private lemma rotY_su2Mat_mem (β : ℝ) :
    rotY_su2Mat β ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hcs : (Real.cos β : ℂ) * Real.cos β + (Real.sin β : ℂ) * Real.sin β = 1 := by
    norm_cast; simpa only [sq] using Real.cos_sq_add_sin_sq β
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [rotY_su2Mat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne, ne_eq, Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one,
        one_ne_zero, not_false_eq_true, Complex.star_def, map_neg, Complex.conj_ofReal] <;>
      first | ring1 | linear_combination hcs
  · simp only [rotY_su2Mat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, neg_mul, sub_neg_eq_add]
    exact hcs

/-- Rotation about the `y`-axis inside `SU(2)`:
`exp(-i β σ_y) = !![cos β, -sin β; sin β, cos β]`. -/
def rotY_su2 (β : ℝ) : TauCeti.SU2 := ⟨rotY_su2Mat β, rotY_su2Mat_mem β⟩

@[simp]
theorem coe_rotY_su2 (β : ℝ) :
    (rotY_su2 β : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.cos β : ℂ), -(Real.sin β : ℂ); (Real.sin β : ℂ), (Real.cos β : ℂ)] := by rfl

private lemma rotY_su2_zero : rotY_su2 0 = 1 := Subtype.ext <| by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma rotY_su2_pi_div_two : rotY_su2 (π / 2) = TauCeti.SU2.weylElement := Subtype.ext <| by
  rw [coe_rotY_su2, TauCeti.SU2.coe_weylElement, TauCeti.SU2.weylMatrix_def]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma continuous_rotY_su2 : Continuous rotY_su2 := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  fin_cases i <;> fin_cases j <;> simp only [rotY_su2Mat] <;> fun_prop

private lemma torusExp_pi : TauCeti.SU2.torusExp π = TauCeti.SU2.spinNegOne := Subtype.ext <| by
  rw [TauCeti.SU2.coe_torusExp, TauCeti.SU2.coe_spinNegOne]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.exp_pi_mul_I, Complex.exp_neg]

private lemma trace_su2_re (g : TauCeti.SU2) :
    ((Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re : ℂ) =
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) :=
  Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp (TauCeti.SU2.isSelfAdjoint_trace g)])

private lemma so3_coe_inv (O : SO3) : ((O⁻¹ : SO3) : M3) = O.1ᵀ := by
  have hmem : O.1ᵀ ∈ SO3 := Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr <| by
        simpa using (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp O.2.1,
      by rw [Matrix.det_transpose]; exact O.2.2⟩
  exact congrArg Subtype.val <| (inv_eq_of_mul_eq_one_left (Subtype.ext
    ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp O.2.1) : (⟨O.1ᵀ, hmem⟩ : SO3) * O = 1)).symm

private def conjCMH {H G : Type*} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : G) (φ : ContinuousMonoidHom H G) : ContinuousMonoidHom H G where
  toFun O := U * φ O * U⁻¹
  map_one' := by simp
  map_mul' A B := by simp [map_mul, mul_assoc]
  continuous_toFun := (continuous_const.mul (map_continuous φ)).mul continuous_const

private def conjArgCMH {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : G) (ψ : ContinuousMonoidHom G G) : ContinuousMonoidHom G G where
  toFun O := R⁻¹ * ψ (R * O * R⁻¹) * R
  map_one' := by simp
  map_mul' A B := by simp [map_mul, mul_assoc]
  continuous_toFun := (continuous_const.mul ((map_continuous ψ).comp
    ((continuous_const.mul continuous_id).mul continuous_const))).mul continuous_const

private def cycMat : M3 := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

private lemma cycMat_mem : cycMat ∈ SO3 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_,
    by simp [cycMat, Matrix.det_fin_three]⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [cycMat, Matrix.mul_apply, Fin.sum_univ_three]

private def cyc : SO3 := ⟨cycMat, cycMat_mem⟩

private def rotZ_mat (z : Circle) : M3 :=
  !![(z : ℂ).re, -(z : ℂ).im, 0; (z : ℂ).im, (z : ℂ).re, 0; 0, 0, 1]

private lemma rotZ_mat_mem (z : Circle) : rotZ_mat z ∈ SO3 := by
  have hz : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    simpa [Complex.normSq_apply] using Circle.normSq_coe z
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_,
    by simp [rotZ_mat, Matrix.det_fin_three]; linarith [hz]⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotZ_mat, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith [hz]

private def rotZ_circle : ContinuousMonoidHom Circle SO3 where
  toFun z := ⟨rotZ_mat z, rotZ_mat_mem z⟩
  map_one' := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ_mat]
  map_mul' z w := Subtype.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotZ_mat, Complex.mul_re, Complex.mul_im] <;> ring
  continuous_toFun := by
    have hre : Continuous fun z : Circle ↦ (z : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have him : Continuous fun z : Circle ↦ (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
    fin_cases i <;> fin_cases j <;> simp only [rotZ_mat] <;>
      first | exact hre | exact him | exact him.neg | exact continuous_const

private def rotX_circle : ContinuousMonoidHom Circle SO3 := conjCMH cyc rotZ_circle
private def rotY_circle : ContinuousMonoidHom Circle SO3 := conjCMH cyc⁻¹ rotZ_circle

private lemma coe_rotY_circle (z : Circle) :
    (rotY_circle z : M3) =
      !![(z : ℂ).re, 0, (z : ℂ).im; 0, 1, 0; -(z : ℂ).im, 0, (z : ℂ).re] := by
  change ((cyc⁻¹ : SO3) : M3) * (rotZ_circle z : M3) * ((cyc⁻¹)⁻¹ : SO3).1 = _
  rw [inv_inv, so3_coe_inv]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [cyc, cycMat, rotZ_circle, rotZ_mat, Matrix.mul_apply, Fin.sum_univ_three]

private def halfTurnZ : SO3 := rotZ_circle (-1)
private def halfTurnX : SO3 := rotX_circle (-1)
private def halfTurnY : SO3 := rotY_circle (-1)

private lemma coe_halfTurnZ : (halfTurnZ : M3) = Matrix.diagonal ![-1, -1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [halfTurnZ, rotZ_circle, rotZ_mat]

private lemma coe_halfTurnX : (halfTurnX : M3) = Matrix.diagonal ![1, -1, -1] := by
  change (cyc : M3) * (halfTurnZ : M3) * ((cyc⁻¹ : SO3) : M3) = _
  rw [so3_coe_inv, coe_halfTurnZ]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cyc, cycMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

private lemma coe_halfTurnY : (halfTurnY : M3) = Matrix.diagonal ![-1, 1, -1] := by
  rw [show halfTurnY = rotY_circle (-1) from rfl, coe_rotY_circle]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma halfTurn_ne (A B : SO3) (i : Fin 3) (h : (A : M3) i i ≠ (B : M3) i i) :
    A ≠ B := fun hAB ↦ h (congrFun (congrFun (congrArg (fun X : SO3 ↦ (X : M3)) hAB) i) i)

private lemma halfTurnX_ne_one : halfTurnX ≠ 1 := halfTurn_ne _ _ 1 (by norm_num [coe_halfTurnX])
private lemma halfTurnZ_ne_one : halfTurnZ ≠ 1 := halfTurn_ne _ _ 0 (by norm_num [coe_halfTurnZ])
private lemma halfTurnY_ne_one : halfTurnY ≠ 1 := halfTurn_ne _ _ 0 (by norm_num [coe_halfTurnY])
private lemma halfTurnX_ne_halfTurnY : halfTurnX ≠ halfTurnY :=
  halfTurn_ne _ _ 0 (by norm_num [coe_halfTurnX, coe_halfTurnY])
private lemma halfTurnX_ne_halfTurnZ : halfTurnX ≠ halfTurnZ :=
  halfTurn_ne _ _ 0 (by norm_num [coe_halfTurnX, coe_halfTurnZ])

private lemma halfTurnZ_sq : halfTurnZ ^ 2 = 1 := by rw [halfTurnZ, ← map_pow, neg_one_sq, map_one]
private lemma halfTurnX_sq : halfTurnX ^ 2 = 1 := by rw [halfTurnX, ← map_pow, neg_one_sq, map_one]
private lemma halfTurnY_sq : halfTurnY ^ 2 = 1 := by rw [halfTurnY, ← map_pow, neg_one_sq, map_one]
private lemma halfTurnZ_inv : halfTurnZ⁻¹ = halfTurnZ :=
  inv_eq_of_mul_eq_one_left (by simpa [sq] using halfTurnZ_sq)
private lemma halfTurnX_inv : halfTurnX⁻¹ = halfTurnX :=
  inv_eq_of_mul_eq_one_left (by simpa [sq] using halfTurnX_sq)
private lemma halfTurnY_inv : halfTurnY⁻¹ = halfTurnY :=
  inv_eq_of_mul_eq_one_left (by simpa [sq] using halfTurnY_sq)

private lemma halfTurnX_mul_halfTurnY : halfTurnX * halfTurnY = halfTurnZ := Subtype.ext <| by
  change (halfTurnX : M3) * (halfTurnY : M3) = (halfTurnZ : M3)
  rw [coe_halfTurnX, coe_halfTurnY, coe_halfTurnZ, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> simp

private lemma halfTurnX_comm_halfTurnZ : halfTurnX * halfTurnZ = halfTurnZ * halfTurnX :=
  Subtype.ext <| by
    change (halfTurnX : M3) * (halfTurnZ : M3) = (halfTurnZ : M3) * (halfTurnX : M3)
    rw [coe_halfTurnX, coe_halfTurnZ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> simp

private lemma rotZ_circle_inj : Function.Injective rotZ_circle := fun _ _ h ↦ Subtype.ext <|
  Complex.ext (congrFun (congrFun (congrArg (fun X : SO3 ↦ (X : M3)) h) 0) 0)
    (congrFun (congrFun (congrArg (fun X : SO3 ↦ (X : M3)) h) 1) 0)

private lemma rotZ_circle_comm_halfTurnZ (z : Circle) :
    rotZ_circle z * halfTurnZ = halfTurnZ * rotZ_circle z := by
  rw [halfTurnZ, ← map_mul, ← map_mul, mul_comm]

private lemma circle_exp_pi_div_two : (Circle.exp (π / 2) : ℂ) = Complex.I := by
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma rotZ_pi_div_two_conj_rotX (z : Circle) :
    rotZ_circle (Circle.exp (π / 2)) * rotX_circle z * (rotZ_circle (Circle.exp (π / 2)))⁻¹ =
      rotY_circle z := Subtype.ext <| by
  let R := rotZ_circle (Circle.exp (π / 2))
  have hR : (R : M3) = !![0, -1, 0; 1, 0, 0; 0, 0, 1] := by
    change rotZ_mat (Circle.exp (π / 2)) = _; rw [rotZ_mat, circle_exp_pi_div_two]; simp
  change (R : M3) * ((cyc : M3) * (rotZ_circle z : M3) * ((cyc⁻¹ : SO3) : M3)) *
    ((R⁻¹ : SO3) : M3) = (rotY_circle z : M3)
  have hcycT : (cycMat : M3)ᵀ = !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [cycMat]
  rw [so3_coe_inv, so3_coe_inv, hR, coe_rotY_circle]
  change !![0, -1, 0; 1, 0, 0; 0, 0, 1] * (cycMat * (rotZ_circle z : M3) * cycMatᵀ) *
      (!![0, -1, 0; 1, 0, 0; 0, 0, 1] : M3)ᵀ = _
  rw [hcycT]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cycMat, rotZ_circle, rotZ_mat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma halfTurnX_conj_rotZ (z : Circle) :
    halfTurnX * rotZ_circle z * halfTurnX⁻¹ = rotZ_circle z⁻¹ := Subtype.ext <| by
  rw [halfTurnX_inv]
  change (halfTurnX : M3) * (rotZ_circle z : M3) * (halfTurnX : M3) = (rotZ_circle z⁻¹ : M3)
  rw [coe_halfTurnX]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotZ_circle, rotZ_mat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma halfTurnY_conj_rotZ (z : Circle) :
    halfTurnY * rotZ_circle z * halfTurnY⁻¹ = rotZ_circle z⁻¹ := Subtype.ext <| by
  rw [halfTurnY_inv]
  change (halfTurnY : M3) * (rotZ_circle z : M3) * (halfTurnY : M3) = (rotZ_circle z⁻¹ : M3)
  rw [coe_halfTurnY]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotZ_circle, rotZ_mat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma halfTurnZ_conj_rotX (z : Circle) :
    halfTurnZ * rotX_circle z * halfTurnZ⁻¹ = rotX_circle z⁻¹ := by
  have h := congrArg (fun X : SO3 ↦ cyc * X * cyc⁻¹) (halfTurnY_conj_rotZ z)
  have hc : cyc * (halfTurnY * rotZ_circle z * halfTurnY⁻¹) * cyc⁻¹ =
      halfTurnZ * rotX_circle z * halfTurnZ⁻¹ := by
    have hY : halfTurnY = cyc⁻¹ * halfTurnZ * cyc := by
      dsimp [halfTurnY, rotY_circle, conjCMH]; rw [inv_inv]; rfl
    rw [hY, show rotX_circle z = cyc * rotZ_circle z * cyc⁻¹ from rfl]
    group
  exact hc.symm.trans h

private lemma halfTurnZ_conj_rotY (z : Circle) :
    halfTurnZ * rotY_circle z * halfTurnZ⁻¹ = rotY_circle z⁻¹ := by
  have h := congrArg (fun X : SO3 ↦ cyc⁻¹ * X * cyc) (halfTurnX_conj_rotZ z)
  have hc : cyc⁻¹ * (halfTurnX * rotZ_circle z * halfTurnX⁻¹) * cyc =
      halfTurnZ * rotY_circle z * halfTurnZ⁻¹ := by
    have hX : halfTurnX = cyc * halfTurnZ * cyc⁻¹ := rfl
    have hY1 : rotY_circle z = cyc⁻¹ * rotZ_circle z * cyc := by
      dsimp [rotY_circle, conjCMH]; rw [inv_inv]
    rw [hX, hY1]; group
  exact hc.symm.trans h

private lemma halfTurnX_conj_rotY (z : Circle) :
    halfTurnX * rotY_circle z * halfTurnX⁻¹ = rotY_circle z⁻¹ := Subtype.ext <| by
  rw [halfTurnX_inv]
  change (halfTurnX : M3) * (rotY_circle z : M3) * (halfTurnX : M3) = (rotY_circle z⁻¹ : M3)
  rw [coe_halfTurnX, coe_rotY_circle, coe_rotY_circle]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma toSO3_torusExp (θ : ℝ) :
    TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp θ) = rotZ_circle (Circle.exp (-(2 * θ))) :=
  Subtype.ext <| by
    have h1 : (Circle.exp θ : ℂ) ^ 2 = (Circle.exp (2 * θ) : ℂ) := by
      rw [← Circle.coe_pow, ← Circle.exp_natCast_mul]; simp
    have h2 : (Circle.exp (-(2 * θ)) : ℂ) = starRingEnd ℂ (Circle.exp (2 * θ) : ℂ) := by
      rw [Circle.exp_neg, Circle.coe_inv_eq_conj]
    have hre : (Circle.exp (-(2 * θ)) : ℂ).re = (Circle.exp (2 * θ) : ℂ).re := by rw [h2]; simp
    have him : (Circle.exp (-(2 * θ)) : ℂ).im = -(Circle.exp (2 * θ) : ℂ).im := by rw [h2]; simp
    rw [TauCeti.SU2.torusExp_def, TauCeti.SU2.coe_toSO3_torusHom, h1]
    change _ = rotZ_mat (Circle.exp (-(2 * θ)))
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [rotZ_mat, Matrix.of_apply, hre, him, neg_neg]

private lemma toSO3_rotY_su2 (β : ℝ) :
    TauCeti.SU2.toSO3 (rotY_su2 β) = rotY_circle (Circle.exp (2 * β)) := Subtype.ext <| by
  rw [TauCeti.SU2.coe_toSO3, coe_rotY_circle]
  change TauCeti.pauliRotation ⟨rotY_su2Mat β, (rotY_su2 β).2.1⟩ = _
  rw [TauCeti.pauliRotation_eq_iff]; intro x
  have hcos2 : Real.cos (2 * β) = Real.cos β * Real.cos β - Real.sin β * Real.sin β := by
    simpa only [sq] using Real.cos_two_mul' β
  have hsin2 : Real.sin (2 * β) = 2 * Real.sin β * Real.cos β := by
    simpa [mul_comm] using Real.sin_two_mul β
  have hce : (Circle.exp (2 * β) : ℂ) = Real.cos (2 * β) + Real.sin (2 * β) * Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcs : (Real.cos β : ℂ) ^ 2 + (Real.sin β : ℂ) ^ 2 = 1 := by
    norm_cast; exact Real.cos_sq_add_sin_sq β
  rw [TauCeti.pauli_apply, TauCeti.pauli_apply]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [mulVec, dotProduct, hce, hcos2, Complex.ofReal_sub, Complex.ofReal_mul, hsin2,
      Complex.ofReal_ofNat, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im,
      zero_mul, add_zero, Complex.I_re, Complex.I_im, mul_one, sub_self, Complex.add_im,
      Complex.sub_im, zero_add, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.cons_val_one, Fin.sum_univ_three,
      Matrix.cons_val_zero, neg_mul, Complex.ofReal_add, Complex.ofReal_neg, one_mul,
      neg_add_rev, neg_neg, Fin.zero_eta, rotY_su2Mat, Matrix.cons_mul, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, Matrix.smul_cons, smul_eq_mul,
      Matrix.smul_empty, Matrix.tail_cons, neg_smul, mul_neg, Matrix.neg_cons, Matrix.neg_empty,
      Matrix.empty_vecMul, Matrix.add_cons, Matrix.empty_add_empty, Matrix.empty_mul,
      Equiv.symm_apply_apply, Matrix.mul_apply, Matrix.star_apply, RCLike.star_def,
      Fin.sum_univ_two, Fin.mk_one, Complex.conj_ofReal, map_neg] <;>
    first
    | ring1
    | linear_combination -(↑(x 1) * Complex.I) * hcs
    | linear_combination (↑(x 1) * Complex.I) * hcs

/-- `SO(3)` is a simple group. -/
theorem isSimpleGroup_so3 : IsSimpleGroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := by
  have : Nontrivial SO3 := ⟨⟨halfTurnZ, 1, halfTurnZ_ne_one⟩⟩
  refine ⟨fun N hN ↦ ?_⟩
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨A, hAN, hA1⟩ : ∃ A ∈ N, A ≠ 1 := by
      by_contra h; push Not at h; exact hbot (eq_bot_iff.mpr h)
    obtain ⟨g, rfl⟩ := TauCeti.SU2.toSO3_surjective A
    obtain ⟨α, hαI, u, hconj⟩ := TauCeti.SU2.exists_isConj_torusExp_mem_Icc g
    have hα0 : α ≠ 0 := by
      rintro rfl; rw [TauCeti.SU2.torusExp_zero] at hconj
      exact hA1 (by rw [mul_left_cancel ((hconj.eq.trans (one_mul _)).trans (mul_one _).symm),
        map_one])
    have hαpi : α ≠ π := by
      rintro rfl
      have hc := congrArg TauCeti.SU2.toSO3 hconj.eq
      rw [map_mul, map_mul, torusExp_pi, TauCeti.SU2.toSO3_spinNegOne, one_mul] at hc
      exact hA1 (mul_left_cancel (hc.trans (mul_one _).symm))
    have hαpos : 0 < α := lt_of_le_of_ne hαI.1 hα0.symm
    have hαlt : α < π := lt_of_le_of_ne hαI.2 hαpi
    have htorA : TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp α) ∈ N := by
      have hc : TauCeti.SU2.toSO3 u * TauCeti.SU2.toSO3 g * (TauCeti.SU2.toSO3 u)⁻¹ =
          TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp α) := by
        rw [← map_inv, ← map_mul, ← map_mul, hconj.eq, mul_inv_cancel_right]
      rw [← hc]; exact hN.conj_mem _ hAN _
    let c : ℝ → TauCeti.SU2 := fun φ ↦
      rotY_su2 φ * TauCeti.SU2.torusExp α * (rotY_su2 φ)⁻¹ * (TauCeti.SU2.torusExp α)⁻¹
    have hc_cont : Continuous fun φ : ℝ ↦ (Matrix.trace (c φ : Matrix (Fin 2) (Fin 2) ℂ)).re :=
      Complex.continuous_re.comp (continuous_subtype_val.comp
        (((continuous_rotY_su2.mul continuous_const).mul continuous_rotY_su2.inv).mul
          continuous_const)).matrix_trace
    have hc0 : (Matrix.trace (c 0 : Matrix (Fin 2) (Fin 2) ℂ)).re = 2 := by
      rw [show c 0 = 1 by simp [c, rotY_su2_zero]]; simp
    have hcpi :
        (Matrix.trace (c (π / 2) : Matrix (Fin 2) (Fin 2) ℂ)).re = 2 * Real.cos (2 * α) := by
      have h1 : c (π / 2) = TauCeti.SU2.torusExp (-(2 * α)) := by
        dsimp only [c]; rw [rotY_su2_pi_div_two]; nth_rw 1 [TauCeti.SU2.torusExp_def]
        rw [TauCeti.SU2.weylElement_conj_torusHom, ← Circle.exp_neg, ← TauCeti.SU2.torusExp_def,
          ← TauCeti.SU2.torusExp_neg, ← TauCeti.SU2.torusExp_add]; congr 1; ring
      rw [h1, TauCeti.SU2.trace_torusExp]; simp [Real.cos_neg, -Complex.ofReal_cos]
    let δ : ℝ := min α (π - α)
    have hδ : 0 < δ := lt_min hαpos (sub_pos.mpr hαlt)
    have hsmall : ∀ β ∈ Set.Icc 0 δ, TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp β) ∈ N := by
      intro β ⟨hβ0, hβδ⟩
      have hcos_ge : Real.cos (2 * α) ≤ Real.cos β := by
        rcases le_total α (π / 2) with hα_le | hα_ge
        · exact Real.strictAntiOn_cos.antitoneOn
            ⟨hβ0, by linarith [min_le_left α (π - α)]⟩ ⟨by linarith, by linarith⟩
            (by linarith [min_le_left α (π - α)])
        · rw [show Real.cos (2 * α) = Real.cos (2 * π - 2 * α) by
            rw [← Real.cos_neg (2 * π - 2 * α), neg_sub, Real.cos_sub_two_pi]]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨hβ0, by linarith [min_le_right α (π - α)]⟩ ⟨by linarith, by linarith⟩
            (by linarith [min_le_right α (π - α)])
      have hmem : 2 * Real.cos β ∈
          Set.Icc (Matrix.trace (c (π / 2) : Matrix (Fin 2) (Fin 2) ℂ)).re
            (Matrix.trace (c 0 : Matrix (Fin 2) (Fin 2) ℂ)).re := by
        rw [hc0, hcpi]; exact ⟨by linarith, by linarith [Real.cos_le_one β]⟩
      obtain ⟨φ, -, hφ⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ π / 2)
        hc_cont.continuousOn hmem
      dsimp only at hφ
      have htr : Matrix.trace (c φ : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.trace (TauCeti.SU2.torusExp β : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [← trace_su2_re (c φ), hφ, TauCeti.SU2.trace_torusExp]; simp
      obtain ⟨w, hw⟩ := TauCeti.SU2.isConj_iff_trace_eq.mpr htr
      have hcN : TauCeti.SU2.toSO3 (c φ) ∈ N := by
        dsimp only [c]; rw [map_mul, map_mul, map_mul, map_inv, map_inv]
        exact N.mul_mem (hN.conj_mem _ htorA _) (N.inv_mem htorA)
      have hwso : TauCeti.SU2.toSO3 w * TauCeti.SU2.toSO3 (c φ) * (TauCeti.SU2.toSO3 w)⁻¹ =
          TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp β) := by
        rw [← map_inv, ← map_mul, ← map_mul, hw.eq, mul_inv_cancel_right]
      rw [← hwso]; exact hN.conj_mem _ hcN _
    have hall_torus : ∀ θ : ℝ, TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp θ) ∈ N := fun θ ↦ by
      obtain ⟨k, hk⟩ := exists_nat_gt (|θ| / δ)
      have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
      have hpos_mem := hsmall (|θ| / k) ⟨by positivity, by
        rw [div_le_iff₀ hk0, mul_comm]; exact ((div_lt_iff₀ hδ).mp hk).le⟩
      have hsign : TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp (θ / k)) ∈ N := by
        rcases le_total 0 θ with h0 | h0
        · simpa [abs_of_nonneg h0] using hpos_mem
        · rw [show θ / k = -(|θ| / k) by rw [abs_of_nonpos h0]; ring,
            TauCeti.SU2.torusExp_neg, map_inv]
          exact N.inv_mem hpos_mem
      have hpow : (TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp (θ / k))) ^ k =
          TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp θ) := by
        rw [← map_pow]; congr 1
        simp only [TauCeti.SU2.torusExp_def, ← map_pow, ← Circle.exp_natCast_mul]
        congr 2; field_simp [hk0.ne']
      rw [← hpow]; exact N.pow_mem hsign k
    rw [eq_top_iff]; intro O _
    obtain ⟨h, rfl⟩ := TauCeti.SU2.toSO3_surjective O
    obtain ⟨θ, -, v, hv⟩ := TauCeti.SU2.exists_isConj_torusExp_mem_Icc h
    have hO : (TauCeti.SU2.toSO3 v)⁻¹ * TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp θ) *
        TauCeti.SU2.toSO3 v = TauCeti.SU2.toSO3 h := by
      rw [← map_inv, ← map_mul, ← map_mul, mul_assoc, ← hv.eq, inv_mul_cancel_left]
    rw [← hO]
    simpa [mul_assoc] using hN.conj_mem _ (hall_torus θ) (TauCeti.SU2.toSO3 v)⁻¹

/-- Euler-angle decomposition `g = exp(φ σ_z) · rotY(β) · exp(χ σ_z)` in `SU(2)`. -/
theorem exists_su2_euler_angles (g : TauCeti.SU2) :
    ∃ φ β χ : ℝ,
      g = TauCeti.SU2.torusExp φ * rotY_su2 β * TauCeti.SU2.torusExp χ := by
  let M := (g : Matrix (Fin 2) (Fin 2) ℂ); let a := M 0 0; let b := M 1 0
  have hunit : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp g.2.1
  have hdet : M.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
  have hnorm : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re (congrFun (congrFun hunit 0) 0)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.star_def] at hre
    simpa only [Complex.sq_norm, Complex.normSq_apply, a, b, neg_mul, sub_neg_eq_add] using hre
  let β : ℝ := Real.arccos ‖a‖
  let φ : ℝ := (Complex.arg a - Complex.arg b) / 2
  let χ : ℝ := (Complex.arg a + Complex.arg b) / 2
  refine ⟨φ, β, χ, Subtype.ext ?_⟩
  have hcos : Real.cos β = ‖a‖ :=
    Real.cos_arccos (by linarith [norm_nonneg a]) (by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖])
  have hsin : Real.sin β = ‖b‖ := by
    rw [Real.sin_arccos, show (1 : ℝ) - ‖a‖ ^ 2 = ‖b‖ ^ 2 by linarith,
      Real.sqrt_sq (norm_nonneg b)]
  have ha_eq : (‖a‖ : ℂ) * Complex.exp ((φ + χ : ℝ) * Complex.I) = a := by
    rw [show φ + χ = Complex.arg a by dsimp [φ, χ]; ring]; exact Complex.norm_mul_exp_arg_mul_I a
  have hb_eq : (‖b‖ : ℂ) * Complex.exp ((-(φ - χ) : ℝ) * Complex.I) = b := by
    rw [show -(φ - χ) = Complex.arg b by dsimp [φ, χ]; ring]
    exact Complex.norm_mul_exp_arg_mul_I b
  have hinv : Mᴴ = Matrix.adjugate M :=
    (Matrix.inv_eq_left_inv hunit).symm.trans
      (Matrix.inv_eq_right_inv (by rw [Matrix.mul_adjugate, hdet, one_smul]))
  have hd : M 1 1 = starRingEnd ℂ a := by
    simpa [Matrix.adjugate_fin_two, a] using (congrFun (congrFun hinv 0) 0).symm
  have hc : M 0 1 = -(starRingEnd ℂ b) := by
    have h01 := congrFun (congrFun hinv 0) 1
    simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    exact neg_eq_iff_eq_neg.mp h01.symm
  have hstar (t : ℝ) :
      starRingEnd ℂ (Complex.exp ((t : ℂ) * Complex.I)) = Complex.exp (-((t : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj]; simp [Complex.conj_ofReal, Complex.conj_I]
  have hexp (x y z : ℝ) :
      Complex.exp ((x : ℂ) * Complex.I) * (y : ℂ) * Complex.exp ((z : ℂ) * Complex.I) =
        (y : ℂ) * Complex.exp (((x + z : ℝ) : ℂ) * Complex.I) := by
    rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]; push_cast; congr 2; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Submonoid.coe_mul, TauCeti.SU2.coe_torusExp, coe_rotY_su2, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, Fin.zero_eta,
      Fin.isValue, Fin.mk_one, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add]
  · change a = _
    have h00 : Complex.exp ((φ : ℂ) * Complex.I) * (Real.cos β : ℂ) *
        Complex.exp ((χ : ℂ) * Complex.I) = a := by
      rw [hcos, hexp, ha_eq]
    exact h00.symm
  · change M 0 1 = _
    have h01 : Complex.exp ((φ : ℂ) * Complex.I) * -(Real.sin β : ℂ) *
        Complex.exp (-((χ : ℂ) * Complex.I)) = -(starRingEnd ℂ b) := by
      rw [hsin]; conv_rhs => rw [← hb_eq]
      rw [map_mul, Complex.conj_ofReal, hstar]
      calc Complex.exp ((φ : ℂ) * Complex.I) * -(‖b‖ : ℂ) *
            Complex.exp (-((χ : ℂ) * Complex.I))
          = -(Complex.exp ((φ : ℂ) * Complex.I) * (‖b‖ : ℂ) *
              Complex.exp (((-χ : ℝ) : ℂ) * Complex.I)) := by
              rw [mul_neg, neg_mul,
                show -((χ : ℂ) * Complex.I) = ((-χ : ℝ) : ℂ) * Complex.I by push_cast; ring]
        _ = -((‖b‖ : ℂ) * Complex.exp (((φ + -χ : ℝ) : ℂ) * Complex.I)) := by rw [hexp]
        _ = -((‖b‖ : ℂ) * Complex.exp (-(((-(φ - χ) : ℝ) : ℂ) * Complex.I))) := by
              congr 3; push_cast; ring
    exact hc.trans h01.symm
  · change b = _
    have h10 : Complex.exp (-((φ : ℂ) * Complex.I)) * (Real.sin β : ℂ) *
        Complex.exp ((χ : ℂ) * Complex.I) = b := by
      rw [hsin, show Complex.exp (-((φ : ℂ) * Complex.I)) =
          Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) by congr 1; push_cast; ring, hexp]
      calc (‖b‖ : ℂ) * Complex.exp (((-φ + χ : ℝ) : ℂ) * Complex.I)
          = (‖b‖ : ℂ) * Complex.exp (((-(φ - χ) : ℝ) : ℂ) * Complex.I) := by
              congr 3; push_cast; ring
        _ = b := hb_eq
    exact h10.symm
  · change M 1 1 = _
    have h11 : Complex.exp (-((φ : ℂ) * Complex.I)) * (Real.cos β : ℂ) *
        Complex.exp (-((χ : ℂ) * Complex.I)) = starRingEnd ℂ a := by
      rw [hcos]; conv_rhs => rw [← ha_eq]
      rw [map_mul, Complex.conj_ofReal, hstar]
      calc Complex.exp (-((φ : ℂ) * Complex.I)) * (‖a‖ : ℂ) *
            Complex.exp (-((χ : ℂ) * Complex.I))
          = Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * (‖a‖ : ℂ) *
              Complex.exp (((-χ : ℝ) : ℂ) * Complex.I) := by
              rw [show -((φ : ℂ) * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                show -((χ : ℂ) * Complex.I) = ((-χ : ℝ) : ℂ) * Complex.I by push_cast; ring]
        _ = (‖a‖ : ℂ) * Complex.exp (((-φ + -χ : ℝ) : ℂ) * Complex.I) := hexp _ _ _
        _ = (‖a‖ : ℂ) * Complex.exp (-(((φ + χ : ℝ) : ℂ) * Complex.I)) := by
              congr 3; push_cast; ring
    exact hd.trans h11.symm

private lemma su2_sq_eq_one_iff (g : TauCeti.SU2) :
    g ^ 2 = 1 ↔ g = 1 ∨ g = TauCeti.SU2.spinNegOne := by
  refine ⟨fun hg ↦ ?_, fun h ↦ h.elim (fun h1 ↦ by simp [h1])
    (fun h2 ↦ h2 ▸ TauCeti.SU2.spinNegOne_sq)⟩
  obtain ⟨θ, hθI, u, hconj⟩ := TauCeti.SU2.exists_isConj_torusExp_mem_Icc g
  have hc0 : (u : TauCeti.SU2) * g * (u : TauCeti.SU2)⁻¹ = TauCeti.SU2.torusExp θ := by
    rw [hconj.eq, mul_inv_cancel_right]
  have hsq : TauCeti.SU2.torusExp (2 * θ) = 1 := by
    have h1 : (TauCeti.SU2.torusExp θ) ^ 2 = 1 := by
      rw [← hc0, conj_pow, hg, mul_one, mul_inv_cancel]
    rwa [sq, ← TauCeti.SU2.torusExp_add, ← two_mul] at h1
  obtain ⟨k, hk⟩ := TauCeti.SU2.torusExp_eq_one_iff.mp hsq
  have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast (by nlinarith [hθI.1, Real.pi_pos] : (0 : ℝ) ≤ k)
  have hk1 : k ≤ 1 := by exact_mod_cast (by nlinarith [hθI.2, Real.pi_pos] : (k : ℝ) ≤ 1)
  interval_cases k
  · rw [show θ = 0 by simp at hk; linarith, TauCeti.SU2.torusExp_zero] at hc0
    exact Or.inl (by
      simpa [mul_assoc] using congrArg (fun x : TauCeti.SU2 ↦ (u : TauCeti.SU2)⁻¹ * x * u) hc0)
  · rw [show θ = π by simp at hk; linarith, torusExp_pi] at hc0
    have hz : (u : TauCeti.SU2)⁻¹ * TauCeti.SU2.spinNegOne * (u : TauCeti.SU2) =
        TauCeti.SU2.spinNegOne := by
      rw [Subgroup.mem_center_iff.mp TauCeti.SU2.spinNegOne_mem_center (u : TauCeti.SU2)⁻¹,
        mul_assoc, inv_mul_cancel, mul_one]
    exact Or.inr ((by rw [← hc0]; group : g = _).trans hz)

/-- Every group homomorphism `SO(3) →* SU(2)` is trivial. -/
theorem isotropic_su2_hom_eq_one
    (μ : Matrix.specialOrthogonalGroup (Fin 3) ℝ →* TauCeti.SU2) : μ = 1 := by
  rcases isSimpleGroup_so3.eq_bot_or_eq_top_of_normal μ.ker with hbot | htop
  · exfalso
    have hinj : Function.Injective μ := (MonoidHom.ker_eq_bot_iff μ).mp hbot
    have hx : μ halfTurnX = TauCeti.SU2.spinNegOne :=
      (su2_sq_eq_one_iff _).mp (by rw [← map_pow, halfTurnX_sq, map_one]) |>.resolve_left fun h1 ↦
        halfTurnX_ne_one (hinj (h1.trans (map_one μ).symm))
    have hy : μ halfTurnY = TauCeti.SU2.spinNegOne :=
      (su2_sq_eq_one_iff _).mp (by rw [← map_pow, halfTurnY_sq, map_one]) |>.resolve_left fun h1 ↦
        halfTurnY_ne_one (hinj (h1.trans (map_one μ).symm))
    exact halfTurnX_ne_halfTurnY (hinj (hx.trans hy.symm))
  · exact MonoidHom.ext fun O ↦ μ.mem_ker.mp (htop.symm ▸ Subgroup.mem_top O)

private lemma comm_halfTurnZ_entries {B : SO3} (hBZ : B * halfTurnZ = halfTurnZ * B) :
    (B : M3) 0 2 = 0 ∧ (B : M3) 1 2 = 0 ∧ (B : M3) 2 0 = 0 ∧ (B : M3) 2 1 = 0 ∧
      ((B : M3) 2 2) ^ 2 = 1 := by
  have hM := congrArg (fun X : SO3 ↦ (X : M3)) hBZ
  have h02 : (B : M3) 0 2 = 0 := by
    have h := congrFun (congrFun hM 0) 2; simp [coe_halfTurnZ] at h; linarith
  have h12 : (B : M3) 1 2 = 0 := by
    have h := congrFun (congrFun hM 1) 2; simp [coe_halfTurnZ] at h; linarith
  have h20 : (B : M3) 2 0 = 0 := by
    have h := congrFun (congrFun hM 2) 0; simp [coe_halfTurnZ] at h; linarith
  have h21 : (B : M3) 2 1 = 0 := by
    have h := congrFun (congrFun hM 2) 1; simp [coe_halfTurnZ] at h; linarith
  have h22 : ((B : M3) 2 2) ^ 2 = 1 := by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp B.2.1) 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, h02, h12,
      mul_zero, zero_add, Matrix.one_apply_eq] at h
    linarith [sq ((B : M3) 2 2)]
  exact ⟨h02, h12, h20, h21, h22⟩

private lemma eq_rotZ_circle_of_comm_halfTurnZ_of_two_two_eq_one {B : SO3}
    (hBZ : B * halfTurnZ = halfTurnZ * B) (h22 : (B : M3) 2 2 = 1) :
    ∃ w : Circle, B = rotZ_circle w := by
  obtain ⟨h02, h12, h20, h21, _⟩ := comm_halfTurnZ_entries hBZ
  have hOT := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp B.2.1
  have hn0 : (B : M3) 0 0 ^ 2 + (B : M3) 1 0 ^ 2 = 1 := by
    have h := congrFun (congrFun hOT 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, h20,
      mul_zero, add_zero, Matrix.one_apply_eq] at h
    linarith [sq ((B : M3) 0 0), sq ((B : M3) 1 0)]
  have h01 : (B : M3) 0 0 * (B : M3) 0 1 + (B : M3) 1 0 * (B : M3) 1 1 = 0 := by
    have h := congrFun (congrFun hOT 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, h20, h21,
      mul_zero, add_zero, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1)] at h
    exact h
  have hd : (B : M3) 0 0 * (B : M3) 1 1 - (B : M3) 0 1 * (B : M3) 1 0 = 1 := by
    have hdet := (Matrix.mem_specialOrthogonalGroup_iff.mp B.2).2
    rw [Matrix.det_fin_three] at hdet; simp [h02, h12, h20, h21, h22] at hdet; linarith
  have ha11 : (B : M3) 1 1 = (B : M3) 0 0 := by
    linear_combination -((B : M3) 1 1 * hn0 - (B : M3) 0 0 * hd - (B : M3) 1 0 * h01)
  have ha01 : (B : M3) 0 1 = -(B : M3) 1 0 := by
    linear_combination -((B : M3) 0 1 * hn0 + (B : M3) 1 0 * hd - (B : M3) 0 0 * h01)
  refine ⟨⟨(B : M3) 0 0 + (B : M3) 1 0 * Complex.I, by
    change (B : M3) 0 0 + (B : M3) 1 0 * Complex.I ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def,
      show Complex.normSq ((B : M3) 0 0 + (B : M3) 1 0 * Complex.I) = 1 by
        simp [Complex.normSq_apply]; nlinarith [hn0],
      Real.sqrt_one]⟩, Subtype.ext ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotZ_circle, rotZ_mat, h02, h12, h20, h21, h22, ha11, ha01]

private lemma continuous_circle_hom_fix_halfTurnZ
    (ψ : ContinuousMonoidHom SO3 SO3) (hinj : Function.Injective ψ)
    (hZ : ψ halfTurnZ = halfTurnZ) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ z : Circle, ψ (rotZ_circle z) = rotZ_circle (z ^ d) := by
  have hcomm : ∀ z : Circle, ψ (rotZ_circle z) * halfTurnZ = halfTurnZ * ψ (rotZ_circle z) :=
    fun z ↦ by rw [← hZ, ← map_mul, rotZ_circle_comm_halfTurnZ, map_mul]
  have h22_cont : Continuous fun z : Circle ↦ (ψ (rotZ_circle z) : M3) 2 2 :=
    (continuous_subtype_val.comp ((map_continuous ψ).comp
      (map_continuous rotZ_circle))).matrix_elem 2 2
  have h22_one : ∀ z : Circle, (ψ (rotZ_circle z) : M3) 2 2 = 1 := fun z ↦ by
    let S : Set Circle := {w | 0 < (ψ (rotZ_circle w) : M3) 2 2}
    have hS_closed : IsClosed S := by
      have hS_eq : S = {w | (ψ (rotZ_circle w) : M3) 2 2 = 1} := by
        ext w; simp only [S, Set.mem_ofPred_eq]
        rcases sq_eq_one_iff.mp (comm_halfTurnZ_entries (hcomm w)).2.2.2.2 with hw | hw
        · simp [hw]
        · simp [hw]; norm_num
      exact hS_eq ▸ isClosed_eq h22_cont continuous_const
    have hzS : z ∈ S :=
      (IsClopen.eq_univ ⟨hS_closed, isOpen_lt continuous_const h22_cont⟩
        ⟨1, by simp [S, map_one]⟩).symm ▸ Set.mem_univ z
    rcases sq_eq_one_iff.mp (comm_halfTurnZ_entries (hcomm z)).2.2.2.2 with hz | hz
    · exact hz
    · exfalso; simp only [S, Set.mem_ofPred_eq, hz] at hzS; norm_num at hzS
  have hblock (z : Circle) : ∃ w : Circle, ψ (rotZ_circle z) = rotZ_circle w :=
    eq_rotZ_circle_of_comm_halfTurnZ_of_two_two_eq_one (hcomm z) (h22_one z)
  let χFun : Circle → Circle := fun z ↦
    ⟨(ψ (rotZ_circle z) : M3) 0 0 + (ψ (rotZ_circle z) : M3) 1 0 * Complex.I, by
      obtain ⟨w, hw⟩ := hblock z
      rw [show (ψ (rotZ_circle z) : M3) 0 0 = (w : ℂ).re by rw [hw]; simp [rotZ_circle, rotZ_mat],
        show (ψ (rotZ_circle z) : M3) 1 0 = (w : ℂ).im by rw [hw]; simp [rotZ_circle, rotZ_mat],
        Complex.re_add_im]; exact w.2⟩
  have hχ_eq : ∀ z : Circle, rotZ_circle (χFun z) = ψ (rotZ_circle z) := fun z ↦ by
    obtain ⟨w, hw⟩ := hblock z
    have hcw : χFun z = w := Subtype.ext <| by
      change (ψ (rotZ_circle z) : M3) 0 0 + (ψ (rotZ_circle z) : M3) 1 0 * Complex.I = (w : ℂ)
      rw [show (ψ (rotZ_circle z) : M3) 0 0 = (w : ℂ).re by rw [hw]; simp [rotZ_circle, rotZ_mat],
        show (ψ (rotZ_circle z) : M3) 1 0 = (w : ℂ).im by rw [hw]; simp [rotZ_circle, rotZ_mat],
        Complex.re_add_im]
    rw [hcw, hw]
  let hmat : Continuous fun z : Circle ↦ (ψ (rotZ_circle z) : M3) :=
    continuous_subtype_val.comp ((map_continuous ψ).comp (map_continuous rotZ_circle))
  let χ : ContinuousMonoidHom Circle Circle :=
    { toFun := χFun
      map_one' := rotZ_circle_inj ((hχ_eq 1).trans (by simp))
      map_mul' := fun z w ↦
        rotZ_circle_inj ((hχ_eq (z * w)).trans (by rw [map_mul, map_mul, map_mul, hχ_eq, hχ_eq]))
      continuous_toFun := Continuous.subtype_mk
        ((Complex.continuous_ofReal.comp (hmat.matrix_elem 0 0)).add
          ((Complex.continuous_ofReal.comp (hmat.matrix_elem 1 0)).mul continuous_const)) _ }
  obtain ⟨d, hd, _⟩ := Circle.existsUnique_zpowContinuousMonoidHom χ
  have hpow : ∀ z : Circle, ψ (rotZ_circle z) = rotZ_circle (z ^ d) := fun z ↦ by
    have hcd : χFun z = z ^ d := by
      change χ z = z ^ d; rw [← hd, Circle.zpowContinuousMonoidHom_apply]
    rw [← hcd, hχ_eq z]
  refine ⟨d, ?_, hpow⟩
  by_cases hd0 : d = 0
  · exfalso; have hneg1 := hpow (-1)
    rw [hd0, zpow_zero, map_one, show rotZ_circle (-1) = halfTurnZ from rfl, hZ] at hneg1
    exact halfTurnZ_ne_one hneg1
  · have had : 0 < d.natAbs := Int.natAbs_pos.mpr hd0
    by_cases hd1 : d.natAbs = 1
    · rcases Int.natAbs_eq d with h | h <;> [left; right] <;> omega
    · exfalso; have hge : 2 ≤ d.natAbs := by omega
      let α : ℝ := 2 * π / (d.natAbs : ℝ)
      have hne0 : (d.natAbs : ℝ) ≠ 0 := by exact_mod_cast had.ne'
      have hne : Circle.exp α ≠ 1 := fun he ↦ by
        obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp he
        have h1 : (1 : ℝ) = (m : ℝ) * (d.natAbs : ℝ) := by
          have hm' : 2 * π / (d.natAbs : ℝ) = (m : ℝ) * (2 * π) := hm
          have h2 : (1 : ℝ) * (2 * π) = ((m : ℝ) * (d.natAbs : ℝ)) * (2 * π) := by
            calc (1 : ℝ) * (2 * π) = (2 * π / (d.natAbs : ℝ)) * (d.natAbs : ℝ) := by
                  rw [one_mul, div_mul_cancel₀ _ hne0]
              _ = ((m : ℝ) * (d.natAbs : ℝ)) * (2 * π) := by rw [hm']; ring
          exact mul_right_cancel₀ Real.two_pi_pos.ne' h2
        have h1' : ((1 : ℤ) : ℝ) = ((m * (d.natAbs : ℤ) : ℤ) : ℝ) := by
          rw [Int.cast_one, Int.cast_mul, Int.cast_natCast]; exact h1
        have h1z : (1 : ℤ) = m * (d.natAbs : ℤ) := Int.cast_injective h1'
        have hnat : m.natAbs * d.natAbs = 1 := by
          have h := congrArg Int.natAbs h1z.symm
          rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_one] at h
        have hd_eq : d.natAbs = 1 := Nat.eq_one_of_mul_eq_one_left hnat
        omega
      have hpow1 : Circle.exp α ^ d = 1 := by
        have hna : Circle.exp α ^ (d.natAbs : ℤ) = 1 := by
          rw [← Circle.exp_intCast_mul]
          exact Circle.exp_eq_one.mpr ⟨1, by
            dsimp only [α]
            rw [Int.cast_natCast, Int.cast_one, mul_div_cancel₀ _ hne0, one_mul]⟩
        rcases Int.natAbs_eq d with h | h
        · rw [← h] at hna; exact hna
        · rw [h, _root_.zpow_neg, hna, inv_one]
      have heq := hpow (Circle.exp α); rw [hpow1, map_one] at heq
      exact hne (rotZ_circle_inj (hinj (by rw [heq, map_one, map_one])))

private lemma exists_rotZ_conj_eq_halfTurnX {B : SO3}
    (hBZ : B * halfTurnZ = halfTurnZ * B) (hBsq : B ^ 2 = 1)
    (hB1 : B ≠ 1) (hBZ_ne : B ≠ halfTurnZ) :
    ∃ w : Circle, (rotZ_circle w)⁻¹ * B * rotZ_circle w = halfTurnX := by
  have h22 : (B : M3) 2 2 = -1 := by
    rcases sq_eq_one_iff.mp (comm_halfTurnZ_entries hBZ).2.2.2.2 with hpos | hneg
    · exfalso
      obtain ⟨w, rfl⟩ := eq_rotZ_circle_of_comm_halfTurnZ_of_two_two_eq_one hBZ hpos
      have hwsq : w ^ 2 = 1 := rotZ_circle_inj (by rw [map_pow, map_one]; exact hBsq)
      rcases sq_eq_one_iff.mp (congrArg Subtype.val hwsq) with hw | hw
      · exact hB1 (by rw [show w = 1 from Subtype.ext hw, map_one])
      · exact hBZ_ne (by rw [show w = -1 from Subtype.ext hw]; rfl)
    · exact hneg
  let C : SO3 := halfTurnX * B
  have hCZ : C * halfTurnZ = halfTurnZ * C := by
    dsimp [C]; rw [mul_assoc, hBZ, ← mul_assoc, halfTurnX_comm_halfTurnZ, mul_assoc]
  have hC22 : (C : M3) 2 2 = 1 := by
    change ((halfTurnX : M3) * (B : M3)) 2 2 = 1
    rw [coe_halfTurnX, Matrix.diagonal_mul]; simp [h22]
  obtain ⟨z, hz⟩ := eq_rotZ_circle_of_comm_halfTurnZ_of_two_two_eq_one hCZ hC22
  have hB_eq : B = halfTurnX * rotZ_circle z := by
    have : halfTurnX * C = halfTurnX * (halfTurnX * B) := rfl
    rw [hz, ← mul_assoc, show halfTurnX * halfTurnX = 1 from by simpa [sq] using halfTurnX_sq,
      one_mul] at this
    exact this.symm
  let w : Circle := Circle.exp (-Complex.arg (z : ℂ) / 2)
  have hw2z : w * z * w = 1 := by
    have hw2 : w ^ 2 = z⁻¹ := Subtype.ext <| by
      change (Circle.exp (-Complex.arg (z : ℂ) / 2) : ℂ) ^ 2 = ((z⁻¹ : Circle) : ℂ)
      rw [← Circle.coe_pow, ← Circle.exp_natCast_mul, Circle.coe_inv_eq_conj,
        show (2 : ℕ) * (-Complex.arg (z : ℂ) / 2) = -Complex.arg (z : ℂ) by push_cast; ring,
        Circle.exp_neg, Circle.coe_inv_eq_conj, Circle.coe_exp]
      congr 1
      calc Complex.exp ((Complex.arg (z : ℂ) : ℂ) * Complex.I)
          = (‖(z : ℂ)‖ : ℂ) * Complex.exp ((Complex.arg (z : ℂ) : ℂ) * Complex.I) := by
              rw [Circle.norm_coe]; simp
        _ = (z : ℂ) := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    calc w * z * w = z * w ^ 2 := by rw [sq, mul_comm w z, mul_assoc]
      _ = z * z⁻¹ := by rw [hw2]
      _ = 1 := mul_inv_cancel z
  refine ⟨w, ?_⟩; rw [hB_eq, ← map_inv rotZ_circle w]
  have hcomm : rotZ_circle w⁻¹ * halfTurnX = halfTurnX * rotZ_circle w := by
    have h := halfTurnX_conj_rotZ w; rw [halfTurnX_inv] at h
    calc rotZ_circle w⁻¹ * halfTurnX = (halfTurnX * rotZ_circle w * halfTurnX) * halfTurnX := by
          rw [h]
      _ = halfTurnX * rotZ_circle w := by
          rw [mul_assoc (halfTurnX * rotZ_circle w),
            show halfTurnX * halfTurnX = 1 from by simpa [sq] using halfTurnX_sq, mul_one]
  calc rotZ_circle w⁻¹ * (halfTurnX * rotZ_circle z) * rotZ_circle w
      = (rotZ_circle w⁻¹ * halfTurnX) * rotZ_circle z * rotZ_circle w := by simp only [mul_assoc]
    _ = halfTurnX * (rotZ_circle w * rotZ_circle z * rotZ_circle w) := by
          rw [hcomm]; simp only [mul_assoc]
    _ = halfTurnX := by rw [← map_mul, ← map_mul, hw2z, map_one, mul_one]

private lemma continuous_circle_hom_conj_fix (ψ : ContinuousMonoidHom SO3 SO3)
    (hψ_inj : Function.Injective ψ) (hψX : ψ halfTurnX = halfTurnX)
    (hψY : ψ halfTurnY = halfTurnY) (hψZ : ψ halfTurnZ = halfTurnZ) :
    ∃ V : SO3, ∀ O : SO3, V * ψ O * V⁻¹ = O := by
  obtain ⟨d₂, hd₂, hpow₂⟩ := continuous_circle_hom_fix_halfTurnZ ψ hψ_inj hψZ
  let φX := conjArgCMH cyc ψ
  have hφX_inj : Function.Injective φX := fun X Y h ↦
    mul_left_cancel (mul_right_cancel (hψ_inj (mul_left_cancel (mul_right_cancel h))))
  have hφXZ : φX halfTurnZ = halfTurnZ := by
    change cyc⁻¹ * ψ (cyc * halfTurnZ * cyc⁻¹) * cyc = halfTurnZ
    have hX : cyc * halfTurnZ * cyc⁻¹ = halfTurnX := rfl
    rw [hX, hψX, ← hX]; group
  obtain ⟨d₀, hd₀, hpow₀_aux⟩ := continuous_circle_hom_fix_halfTurnZ φX hφX_inj hφXZ
  have hpow₀ : ∀ z : Circle, ψ (rotX_circle z) = rotX_circle (z ^ d₀) := fun z ↦ by
    have h : cyc⁻¹ * ψ (cyc * rotZ_circle z * cyc⁻¹) * cyc = rotZ_circle (z ^ d₀) := hpow₀_aux z
    simpa [rotX_circle, conjCMH, mul_assoc] using congrArg (fun X : SO3 ↦ cyc * X * cyc⁻¹) h
  let φY := conjArgCMH cyc⁻¹ ψ
  have hφY_inj : Function.Injective φY := fun X Y h ↦
    mul_left_cancel (mul_right_cancel (hψ_inj (mul_left_cancel (mul_right_cancel h))))
  have hφYZ : φY halfTurnZ = halfTurnZ := by
    change (cyc⁻¹)⁻¹ * ψ (cyc⁻¹ * halfTurnZ * (cyc⁻¹)⁻¹) * cyc⁻¹ = halfTurnZ
    have hY : cyc⁻¹ * halfTurnZ * cyc = halfTurnY := by
      dsimp [halfTurnY, rotY_circle, conjCMH]; rw [inv_inv]; rfl
    rw [inv_inv, hY, hψY, ← hY]; group
  obtain ⟨d₁, hd₁, hpow₁_aux⟩ := continuous_circle_hom_fix_halfTurnZ φY hφY_inj hφYZ
  have hpow₁ : ∀ z : Circle, ψ (rotY_circle z) = rotY_circle (z ^ d₁) := fun z ↦ by
    have h : (cyc⁻¹)⁻¹ * ψ (cyc⁻¹ * rotZ_circle z * (cyc⁻¹)⁻¹) * cyc⁻¹ = rotZ_circle (z ^ d₁) :=
      hpow₁_aux z
    simpa [rotY_circle, conjCMH, mul_assoc] using congrArg (fun X : SO3 ↦ cyc⁻¹ * X * cyc) h
  have hd_prod : d₀ * d₁ * d₂ = 1 := by
    let iC : Circle := Circle.exp (π / 2)
    have hrel := congrArg ψ (rotZ_pi_div_two_conj_rotX iC)
    rw [map_mul, map_mul, map_inv, hpow₂, hpow₀, hpow₁] at hrel
    have hleft : rotZ_circle (iC ^ d₂) * rotX_circle (iC ^ d₀) * (rotZ_circle (iC ^ d₂))⁻¹ =
        rotY_circle (iC ^ (d₂ * d₀)) := by
      rcases hd₂ with rfl | rfl
      · simp only [zpow_one, one_mul]; exact rotZ_pi_div_two_conj_rotX (iC ^ d₀)
      · have hinvI : iC ^ (-1 : ℤ) = (-1 : Circle) * iC := by
          rw [_root_.zpow_neg_one]; apply Subtype.ext
          change ((iC⁻¹ : Circle) : ℂ) = (((-1 : Circle) * iC : Circle) : ℂ)
          rw [Circle.coe_inv_eq_conj, Circle.coe_mul, Circle.coe_neg, Circle.coe_one]
          dsimp only [iC]; rw [circle_exp_pi_div_two]; simp
        rw [hinvI, map_mul, show rotZ_circle (-1) = halfTurnZ from rfl]
        have hstep : (halfTurnZ * rotZ_circle iC) * rotX_circle (iC ^ d₀) *
            (halfTurnZ * rotZ_circle iC)⁻¹ =
            halfTurnZ * (rotZ_circle iC * rotX_circle (iC ^ d₀) * (rotZ_circle iC)⁻¹) *
              halfTurnZ⁻¹ := by group
        rw [hstep, rotZ_pi_div_two_conj_rotX, halfTurnZ_conj_rotY]
        congr 1; rw [← _root_.zpow_neg, neg_one_mul]
    rw [hleft] at hrel
    have hy_inj : Function.Injective rotY_circle := fun z₁ z₂ h ↦
      rotZ_circle_inj (mul_left_cancel (mul_right_cancel h))
    have hi_eq := hy_inj hrel
    have hi_ne : iC ≠ iC⁻¹ := fun h ↦ by
      have h1 := congrArg (fun z : Circle ↦ (z : ℂ).im) h
      rw [Circle.coe_inv_eq_conj, show (iC : ℂ) = Complex.I from circle_exp_pi_div_two] at h1
      simp at h1; norm_num at h1
    rcases hd₀ with rfl | rfl <;> rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl <;>
      simp_all
  let V : SO3 := if d₀ = 1 then (if d₁ = 1 then 1 else halfTurnX)
    else (if d₁ = 1 then halfTurnY else halfTurnZ)
  have hVy : ∀ z : Circle, V * rotY_circle (z ^ d₁) * V⁻¹ = rotY_circle z := fun z ↦ by
    have hcommY : halfTurnY * rotY_circle z = rotY_circle z * halfTurnY := by
      rw [halfTurnY, ← map_mul, ← map_mul, mul_comm]
    rcases hd₀ with rfl | rfl <;> rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl <;>
      try (norm_num at hd_prod; done)
    · simp only [V, ite_true, _root_.zpow_one]; group
    · simp only [V, show (-1 : ℤ) = 1 ↔ False by decide, ite_true, ite_false,
        _root_.zpow_neg_one]
      simpa using halfTurnX_conj_rotY z⁻¹
    · simp only [V, show (-1 : ℤ) = 1 ↔ False by decide, ite_true, ite_false, _root_.zpow_one,
        hcommY, mul_inv_cancel_right]
    · simp only [V, show (-1 : ℤ) = 1 ↔ False by decide, ite_false, _root_.zpow_neg_one]
      simpa using halfTurnZ_conj_rotY z⁻¹
  have hVz : ∀ z : Circle, V * rotZ_circle (z ^ d₂) * V⁻¹ = rotZ_circle z := fun z ↦ by
    rcases hd₀ with rfl | rfl <;> rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl <;>
      try (norm_num at hd_prod; done)
    · simp only [V, ite_true, _root_.zpow_one]; group
    · simp only [V, show (-1 : ℤ) = 1 ↔ False by decide, ite_true, ite_false,
        _root_.zpow_neg_one]
      simpa using halfTurnX_conj_rotZ z⁻¹
    · simp only [V, show (-1 : ℤ) = 1 ↔ False by decide, ite_true, ite_false,
        _root_.zpow_neg_one]
      simpa using halfTurnY_conj_rotZ z⁻¹
    · simp only [V, show (-1 : ℤ) = 1 ↔ False by decide, ite_false, _root_.zpow_one,
        ← rotZ_circle_comm_halfTurnZ, mul_inv_cancel_right]
  refine ⟨V, fun O ↦ ?_⟩
  obtain ⟨g, rfl⟩ := TauCeti.SU2.toSO3_surjective O
  obtain ⟨φ, β, χ, rfl⟩ := exists_su2_euler_angles g
  have hconj (A B C : SO3) : V * (A * B * C) * V⁻¹ =
      (V * A * V⁻¹) * (V * B * V⁻¹) * (V * C * V⁻¹) := by group
  simp only [map_mul, toSO3_torusExp, toSO3_rotY_su2, hconj, hpow₂, hpow₁, hVz, hVy]

/-- Every nontrivial continuous homomorphism `SO(3) →ₜ* SO(3)` is an inner automorphism. -/
theorem exists_conj_eq_id_of_continuousMonoidHom_so3_ne_one
    (lam : ContinuousMonoidHom (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) (hlam : lam ≠ 1) :
    ∃ U : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ O, lam O = U * O * U⁻¹ := by
  have hinj : Function.Injective lam := (MonoidHom.ker_eq_bot_iff lam.toMonoidHom).mp <|
    (isSimpleGroup_so3.eq_bot_or_eq_top_of_normal lam.toMonoidHom.ker).resolve_right fun htop ↦
      hlam (by ext1 O; exact lam.toMonoidHom.mem_ker.mp (htop.symm ▸ Subgroup.mem_top O))
  obtain ⟨g₀, hg₀⟩ := TauCeti.SU2.toSO3_surjective (lam halfTurnZ)
  have hg₀_sq : g₀ ^ 2 = TauCeti.SU2.spinNegOne := by
    have hso : TauCeti.SU2.toSO3 (g₀ ^ 2) = 1 := by
      rw [map_pow, hg₀, ← map_pow, halfTurnZ_sq, map_one]
    refine (TauCeti.SU2.toSO3_eq_one_iff _).mp hso |>.elim (fun h1 ↦ ?_)
      (fun h2 ↦ Subtype.ext (h2.trans TauCeti.SU2.coe_spinNegOne.symm))
    exfalso
    rcases (su2_sq_eq_one_iff g₀).mp (Subtype.ext h1) with rfl | rfl
    · exact halfTurnZ_ne_one (hinj (by rw [← hg₀, map_one, map_one]))
    · exact halfTurnZ_ne_one (hinj (by rw [← hg₀, TauCeti.SU2.toSO3_spinNegOne, map_one]))
  obtain ⟨θ, hθI, u, hconj⟩ := TauCeti.SU2.exists_isConj_torusExp_mem_Icc g₀
  have hc0 : (u : TauCeti.SU2) * g₀ * (u : TauCeti.SU2)⁻¹ = TauCeti.SU2.torusExp θ := by
    rw [hconj.eq, mul_inv_cancel_right]
  have hθpi2 : θ = π / 2 := by
    have h2 : TauCeti.SU2.torusExp (2 * θ) = TauCeti.SU2.torusExp π := by
      have hsq : (TauCeti.SU2.torusExp θ) ^ 2 = TauCeti.SU2.spinNegOne := by
        rw [← hc0, conj_pow, hg₀_sq,
          Subgroup.mem_center_iff.mp TauCeti.SU2.spinNegOne_mem_center (u : TauCeti.SU2),
          mul_inv_cancel_right]
      rwa [sq, ← TauCeti.SU2.torusExp_add, ← two_mul, ← torusExp_pi] at hsq
    obtain ⟨k, hk⟩ := TauCeti.SU2.torusExp_eq_one_iff.mp (by
      rw [sub_eq_add_neg, TauCeti.SU2.torusExp_add, h2, TauCeti.SU2.torusExp_neg,
        mul_inv_cancel] : TauCeti.SU2.torusExp (2 * θ - π) = 1)
    have hk0 : (-1 : ℤ) ≤ 2 * k := by
      exact_mod_cast (by nlinarith [hk, hθI.1, Real.pi_pos] : (-1 : ℝ) ≤ 2 * k)
    have hk1 : 2 * k ≤ 1 := by
      exact_mod_cast (by nlinarith [hk, hθI.2, Real.pi_pos] : (2 * k : ℝ) ≤ 1)
    have hkzero : k = 0 := by omega
    rw [hkzero] at hk; simp at hk; linarith
  let U₁ : SO3 := TauCeti.SU2.toSO3 u
  let ψ₁ : ContinuousMonoidHom SO3 SO3 := conjCMH U₁ lam
  have hψ₁_inj : Function.Injective ψ₁ := fun A B h ↦ hinj (mul_left_cancel (mul_right_cancel h))
  have hψ₁Z : ψ₁ halfTurnZ = halfTurnZ := by
    change U₁ * lam halfTurnZ * U₁⁻¹ = halfTurnZ
    rw [← hg₀, ← map_inv, ← map_mul, ← map_mul, hc0, hθpi2, toSO3_torusExp]
    have hnegpi : Circle.exp (-(2 * (π / 2))) = -1 := Subtype.ext <| by
      rw [Circle.coe_exp, show -(2 * (π / 2)) = -π by ring]
      simp [Complex.exp_neg, Complex.exp_pi_mul_I]
    rw [hnegpi]; rfl
  obtain ⟨w, hw⟩ := exists_rotZ_conj_eq_halfTurnX
    (by rw [← hψ₁Z, ← map_mul, ← map_mul, halfTurnX_comm_halfTurnZ])
    (by rw [← map_pow, halfTurnX_sq, map_one])
    (fun h ↦ halfTurnX_ne_one (hψ₁_inj (h.trans (map_one ψ₁).symm)))
    (fun h ↦ halfTurnX_ne_halfTurnZ (hψ₁_inj (h.trans hψ₁Z.symm)))
  let U₂ : SO3 := (rotZ_circle w)⁻¹
  let ψ₂ : ContinuousMonoidHom SO3 SO3 := conjCMH U₂ ψ₁
  have hψ₂_inj : Function.Injective ψ₂ := fun X Y h ↦
    hψ₁_inj (mul_left_cancel (mul_right_cancel h))
  have hψ₂Z : ψ₂ halfTurnZ = halfTurnZ := by
    change U₂ * ψ₁ halfTurnZ * U₂⁻¹ = halfTurnZ; rw [hψ₁Z]
    have hcommZ : (rotZ_circle w)⁻¹ * halfTurnZ = halfTurnZ * (rotZ_circle w)⁻¹ := by
      rw [← map_inv, rotZ_circle_comm_halfTurnZ]
    dsimp [U₂]; rw [hcommZ, mul_assoc, mul_inv_cancel, mul_one]
  have hψ₂X : ψ₂ halfTurnX = halfTurnX := by
    change (rotZ_circle w)⁻¹ * ψ₁ halfTurnX * ((rotZ_circle w)⁻¹)⁻¹ = halfTurnX
    simpa [inv_inv] using hw
  have hψ₂Y : ψ₂ halfTurnY = halfTurnY := by
    have h := hψ₂Z; rw [← halfTurnX_mul_halfTurnY, map_mul, hψ₂X] at h; exact mul_left_cancel h
  obtain ⟨V, hfix⟩ := continuous_circle_hom_conj_fix ψ₂ hψ₂_inj hψ₂X hψ₂Y hψ₂Z
  refine ⟨(V * U₂ * U₁)⁻¹, fun O ↦ ?_⟩
  have hO := hfix O
  change V * (U₂ * (U₁ * lam O * U₁⁻¹) * U₂⁻¹) * V⁻¹ = O at hO
  have hgrp : V * (U₂ * (U₁ * lam O * U₁⁻¹) * U₂⁻¹) * V⁻¹ =
      (V * U₂ * U₁) * lam O * (V * U₂ * U₁)⁻¹ := by group
  rw [hgrp] at hO
  calc lam O = (V * U₂ * U₁)⁻¹ * ((V * U₂ * U₁) * lam O * (V * U₂ * U₁)⁻¹) *
        ((V * U₂ * U₁)⁻¹)⁻¹ := by group
    _ = (V * U₂ * U₁)⁻¹ * O * ((V * U₂ * U₁)⁻¹)⁻¹ := by rw [hO]


/-- Coordinate `π`-rotation `diag(1, -1, -1) ∈ SO(3)` around the first axis. -/
def so3HalfTurnX : Matrix.specialOrthogonalGroup (Fin 3) ℝ := halfTurnX

/-- Coordinate `π`-rotation `diag(-1, 1, -1) ∈ SO(3)` around the second axis. -/
def so3HalfTurnY : Matrix.specialOrthogonalGroup (Fin 3) ℝ := halfTurnY

/-- Coordinate `π`-rotation `diag(-1, -1, 1) ∈ SO(3)` around the third axis. -/
def so3HalfTurnZ : Matrix.specialOrthogonalGroup (Fin 3) ℝ := halfTurnZ

@[simp]
theorem coe_so3HalfTurnX :
    (so3HalfTurnX : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![1, -1, -1] :=
  coe_halfTurnX

@[simp]
theorem coe_so3HalfTurnY :
    (so3HalfTurnY : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![-1, 1, -1] :=
  coe_halfTurnY

@[simp]
theorem coe_so3HalfTurnZ :
    (so3HalfTurnZ : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![-1, -1, 1] :=
  coe_halfTurnZ

theorem so3HalfTurnZ_ne_one : so3HalfTurnZ ≠ 1 := halfTurnZ_ne_one

end Papers.arxiv_2507_06104
