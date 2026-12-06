module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Humberto Gimenes Macedo and Luís Felipe Bueno, "An Inexact General Descent Method with
Applications in Differential Equation-Constrained Optimization", arXiv:2510.17581 (v1),
https://arxiv.org/abs/2510.17581. Original paper copyright (c) 2025 Humberto Gimenes Macedo
and Luís Felipe Bueno, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2510_17581.CalculusBridge

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Affine DECO State Equations, Adjoint Gradient Error Bounds, and AISARA

Formalization of the affine state equation Eq. (4) (`sections/study_cases.tex:3-6`) and
Section 5 (`sections/adjoint.tex`) of Macedo and Bueno (*An Inexact General Descent Method with
Applications in Differential Equation-Constrained Optimization*, `arXiv:2510.17581v1`).

## Main declarations

* **Affine state equations `R(z, y) = A(z) y - b(z)` (`AffineState`)**:
  `decoAffineResidual`, `decoAffineResidual_def`, `decoAffineResidual_apply`, `decoExactState`,
  `decoExactState_def`, `decoExactState_apply`, `decoAffineResidual_decoExactState`,
  `eq_decoExactState_of_decoAffineResidual_eq_zero`, `existsUnique_decoAffineResidual_eq_zero`,
  `sub_decoExactState_eq_inv_mulVec`, `norm_sub_decoExactState_le`,
  `decoPartialJacY_decoAffineResidual`, `decoPartialJacZ_decoAffineResidual`,
  `differentiableAt_decoExactState`, `hasFDerivAt_decoReducedObj_affine`.
* **Adjoint gradient error bounds and AISARA (`AdjointError`)**:
  `decoInexactGrad_sub_grad_norm_le`, `decoInexactGrad_sub_grad_norm_le_on`,
  `decoInexactGrad_rel_err_le_of_tol`, `aisara_sound`, `aisara_affine_sound`,
  `aisara_inner_loop_terminates`, `aisara_outer_loop_terminates`.
* **Counterexample and `Fin 2` DECO witnesses (`Witnesses`)**:
  `aisara_inner_loop_nontermination_witness`, `deco_quadratic_witness_fin_two`.

## Source correspondence

Corresponds to `sn-article.tex` (`arXiv:2510.17581v1`):

* Section 3 (Eq. (4), `sections/study_cases.tex:3-6`): `decoAffineResidual`, `decoExactState`,
  `decoAffineResidual_decoExactState`, `eq_decoExactState_of_decoAffineResidual_eq_zero`,
  `existsUnique_decoAffineResidual_eq_zero`, `differentiableAt_decoExactState`,
  `hasFDerivAt_decoReducedObj_affine`.
* Section 5 (`sections/adjoint.tex:6-34`):
  `decoInexactGrad_sub_grad_norm_le`, `decoInexactGrad_sub_grad_norm_le_on`,
  `decoInexactGrad_rel_err_le_of_tol`, `aisara_sound`, `aisara_affine_sound`,
  `aisara_inner_loop_terminates`, `aisara_outer_loop_terminates`,
  `aisara_inner_loop_nontermination_witness`, `deco_quadratic_witness_fin_two`.

## Formalization Notes

In `sections/adjoint.tex` (line 37), the prose asserts that Algorithm 2 (`lines 56-103`) terminates
whenever `∇ F̃(z_k) ≠ 0`. In general, at a coarse initial state tolerance `τR` with
`‖∇ F̃(z_k)‖ ≤ C' * τR`, the exact adjoint gradient at the inaccurate state `uBar` can vanish,
preventing the inner adjoint loop from ever exiting (`aisara_inner_loop_nontermination_witness`).
Both the inner loop (`aisara_inner_loop_terminates`) and the nested outer loop
(`aisara_outer_loop_terminates`) terminate under the sharp smallness condition
`C' * τR^{(0)} < ‖∇ F̃(z_k)‖`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2510_17581

/-! ### 1. Affine State Equations `R(z, y) = A(z) y - b(z)` -/

section AffineState

/-- Affine state residual `R(z, y) = A(z) y - b(z)`. -/
@[expose, nolint defsWithUnderscore] def decoAffineResidual {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A z *ᵥ y.ofLp) - b z

/-- Definitional unfolding of `decoAffineResidual`. -/
lemma decoAffineResidual_def {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    decoAffineResidual A b z y = WithLp.toLp 2 (A z *ᵥ y.ofLp) - b z := rfl

/-- Coordinate evaluation of `decoAffineResidual`. -/
@[simp]
lemma decoAffineResidual_apply {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    decoAffineResidual A b z y i = (A z *ᵥ y.ofLp) i - b z i := rfl

/-- Exact affine state `u(z) = A(z)⁻¹ b(z)` solving `A(z) y - b(z) = 0`. -/
@[expose, nolint defsWithUnderscore] def decoExactState {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((A z)⁻¹ *ᵥ (b z).ofLp)

/-- Definitional unfolding of `decoExactState`. -/
lemma decoExactState_def {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) :
    decoExactState A b z = WithLp.toLp 2 ((A z)⁻¹ *ᵥ (b z).ofLp) := rfl

/-- Coordinate evaluation of `decoExactState`. -/
@[simp]
lemma decoExactState_apply {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    decoExactState A b z i = ((A z)⁻¹ *ᵥ (b z).ofLp) i := rfl

/-- `decoExactState A b z` solves `decoAffineResidual A b z y = 0` when `A z` is invertible. -/
theorem decoAffineResidual_decoExactState {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin m)} (hA : IsUnit (A z)) :
    decoAffineResidual A b z (decoExactState A b z) = 0 := by
  have hdet : IsUnit (A z).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  rw [decoAffineResidual_def, decoExactState_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, WithLp.toLp_ofLp, sub_self]

/-- Uniqueness of the affine state solution: any `y` solving `decoAffineResidual A b z y = 0`
equals `decoExactState A b z` when `A z` is invertible. -/
theorem eq_decoExactState_of_decoAffineResidual_eq_zero {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hA : IsUnit (A z)) (hy : decoAffineResidual A b z y = 0) :
    y = decoExactState A b z := by
  have hdet : IsUnit (A z).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hmul : A z *ᵥ y.ofLp = (b z).ofLp := congrArg WithLp.ofLp (sub_eq_zero.mp hy)
  apply WithLp.ofLp_injective 2
  rw [decoExactState_def, WithLp.ofLp_toLp, ← hmul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Unique solvability of the affine state equation `A(z) y - b(z) = 0` for invertible `A z`. -/
theorem existsUnique_decoAffineResidual_eq_zero {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin m)} (hA : IsUnit (A z)) :
    ∃! y : EuclideanSpace ℝ (Fin n), decoAffineResidual A b z y = 0 :=
  ⟨decoExactState A b z, decoAffineResidual_decoExactState hA,
    fun _ hy ↦ eq_decoExactState_of_decoAffineResidual_eq_zero hA hy⟩

/-- Exact state error identity `y - u(z) = A(z)⁻¹ R(z, y)` for invertible `A(z)`. -/
theorem sub_decoExactState_eq_inv_mulVec {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin m)} (hA : IsUnit (A z)) (y : EuclideanSpace ℝ (Fin n)) :
    y - decoExactState A b z =
      WithLp.toLp 2 ((A z)⁻¹ *ᵥ (decoAffineResidual A b z y).ofLp) := by
  have hdet : IsUnit (A z).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_sub, decoExactState_def, decoAffineResidual_def, WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, WithLp.ofLp_sub, WithLp.ofLp_toLp, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Euclidean state error bound `‖y - u(z)‖ ≤ ‖(A z)⁻¹‖ * ‖R(z, y)‖` for invertible `A(z)`. -/
theorem norm_sub_decoExactState_le {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin m)} (hA : IsUnit (A z)) (y : EuclideanSpace ℝ (Fin n)) :
    ‖y - decoExactState A b z‖ ≤ ‖(A z)⁻¹‖ * ‖decoAffineResidual A b z y‖ := by
  rw [sub_decoExactState_eq_inv_mulVec hA y]
  exact (A z)⁻¹.l2_opNorm_mulVec (decoAffineResidual A b z y)

/-- State Jacobian of `decoAffineResidual A b` equals `A z`. -/
theorem decoPartialJacY_decoAffineResidual {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    decoPartialJacY (decoAffineResidual A b) z y = A z := by
  ext i j
  rw [decoPartialJacY_apply]
  have hlin : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin n) ↦ decoAffineResidual A b z y' i)
      (∑ k : Fin n, A z i k • EuclideanSpace.proj (𝕜 := ℝ) k) y := by
    have hsum : (fun y' : EuclideanSpace ℝ (Fin n) ↦ decoAffineResidual A b z y' i) =
        fun y' ↦ (∑ k : Fin n, A z i k * y' k) - b z i := by
      ext y'
      change ((WithLp.toLp 2 (A z *ᵥ y'.ofLp) - b z : EuclideanSpace ℝ (Fin n)).ofLp i) = _
      rw [WithLp.ofLp_sub, WithLp.ofLp_toLp]
      simp [Matrix.mulVec, dotProduct]
    rw [hsum]
    refine (HasFDerivAt.fun_sum fun k _ ↦ ?_).sub_const (b z i)
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.const_mul (A z i k)
  rw [hlin.fderiv, FunLike.coe_sum, Finset.sum_apply]
  simp [PiLp.single_apply]

private def matrixMulVecCLM {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ WithLp.toLp 2 (M *ᵥ y.ofLp)
      map_add' := fun M N ↦ by ext i; simp [Matrix.add_mulVec]
      map_smul' := fun c M ↦ by ext i; simp [Matrix.smul_mulVec] }
    ‖y‖ (fun M ↦ by
      change ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (M *ᵥ y.ofLp)‖ ≤ ‖y‖ * ‖M‖
      rw [mul_comm]; exact M.l2_opNorm_mulVec y)

/-- Control Jacobian of `decoAffineResidual A b` at `(z, y)`. -/
theorem decoPartialJacZ_decoAffineResidual {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin m)} (hA : DifferentiableAt ℝ A z) (hb : DifferentiableAt ℝ b z)
    (y : EuclideanSpace ℝ (Fin n)) :
    decoPartialJacZ (decoAffineResidual A b) z y =
      Matrix.of (fun i j ↦ (fderiv ℝ A z (EuclideanSpace.single j 1) *ᵥ y.ofLp) i) -
        decoJacobian b z := by
  have hd : HasFDerivAt (fun z' ↦ decoAffineResidual A b z' y)
      ((matrixMulVecCLM y).comp (fderiv ℝ A z) - fderiv ℝ b z) z :=
    ((matrixMulVecCLM y).hasFDerivAt.comp z hA.hasFDerivAt).fun_sub hb.hasFDerivAt
  ext i j
  have hi : HasFDerivAt (fun z' ↦ decoAffineResidual A b z' y i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        ((matrixMulVecCLM y).comp (fderiv ℝ A z) - fderiv ℝ b z)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hd
  have hbi : HasFDerivAt (fun z' ↦ b z' i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ b z)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hb.hasFDerivAt
  rw [decoPartialJacZ_apply, hi.fderiv, Matrix.sub_apply, Matrix.of_apply, decoJacobian_apply,
    hbi.fderiv]
  simp [matrixMulVecCLM]

/-- Differentiability of the exact affine state map `decoExactState A b` at `z`. -/
theorem differentiableAt_decoExactState {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin m)} (hA : DifferentiableAt ℝ A z) (hb : DifferentiableAt ℝ b z)
    (hU : IsUnit (A z)) :
    DifferentiableAt ℝ (decoExactState A b) z := by
  have hinv_ent := differentiableAt_matrix_entry (differentiableAt_matrix_inv hA hU)
  have hb_ent : ∀ j : Fin n, DifferentiableAt ℝ (fun z' ↦ b z' j) z := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp z hb.hasFDerivAt).differentiableAt
  let isoN : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  refine isoN.comp_differentiableAt_iff.mp ?_
  rw [differentiableAt_pi]; intro i
  have heq : (fun x ↦ (isoN ∘ decoExactState A b) x i) =
      fun z' ↦ ∑ j : Fin n, (A z')⁻¹ i j * b z' j := by
    ext z'; simp [isoN, decoExactState_def, Matrix.mulVec, dotProduct]
  rw [heq]
  exact DifferentiableAt.fun_sum fun j _ ↦ (hinv_ent i j).mul (hb_ent j)

private lemma differentiableAt_uncurry_decoAffineResidual {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin m)} (hA : DifferentiableAt ℝ A z) (hb : DifferentiableAt ℝ b z)
    (y : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (Function.uncurry (decoAffineResidual A b)) (z, y) := by
  let isoN : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  refine isoN.comp_differentiableAt_iff.mp ?_
  rw [differentiableAt_pi]; intro i
  have hA_ent := differentiableAt_matrix_entry (hA.comp (z, y) differentiableAt_fst)
  have hy_ent : ∀ k : Fin n, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦ p.2 k) (z, y) := fun k ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (z, y) hasFDerivAt_snd).differentiableAt
  have hb_ent : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦ b p.1 i) (z, y) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (z, y)
      (hb.comp (z, y) differentiableAt_fst).hasFDerivAt).differentiableAt
  have heq : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      (isoN ∘ Function.uncurry (decoAffineResidual A b)) p i) =
      fun p ↦ (∑ k : Fin n, A p.1 i k * p.2 k) - b p.1 i := by
    ext p
    change (decoAffineResidual A b p.1 p.2).ofLp i = _
    rw [decoAffineResidual_def, WithLp.ofLp_sub, WithLp.ofLp_toLp]
    simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact (DifferentiableAt.fun_sum fun k _ ↦ (hA_ent i k).mul (hy_ent k)).sub hb_ent

private lemma eventually_isUnit_of_differentiableAt {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    {z : EuclideanSpace ℝ (Fin m)} (hA : DifferentiableAt ℝ A z) (hU : IsUnit (A z)) :
    ∀ᶠ z' in 𝓝 z, IsUnit (A z') := by
  have hdet_ne : (A z).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have hdet := differentiableAt_matrix_det A z (differentiableAt_matrix_entry hA)
  filter_upwards [hdet.continuousAt.eventually_ne hdet_ne] with z' hz'
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz')

private lemma decoGrad_reducedObj_affine {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin m)} (hA : DifferentiableAt ℝ A z) (hb : DifferentiableAt ℝ b z)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (z, decoExactState A b z))
    (hU : IsUnit (A z)) :
    decoGrad (decoReducedObj F (decoExactState A b)) z =
      decoInexactGrad (decoAffineResidual A b) F z (decoExactState A b z)
        (decoExactAdjoint (decoAffineResidual A b) F z (decoExactState A b z)) := by
  have hR_ev : ∀ᶠ z' in 𝓝 z, decoAffineResidual A b z' (decoExactState A b z') = 0 :=
    (eventually_isUnit_of_differentiableAt hA hU).mono fun _ hz' ↦
      decoAffineResidual_decoExactState hz'
  have hR := differentiableAt_uncurry_decoAffineResidual hA hb (decoExactState A b z)
  have hu := differentiableAt_decoExactState hA hb hU
  have hJ : IsUnit (decoPartialJacY (decoAffineResidual A b) z (decoExactState A b z)) := by
    rw [decoPartialJacY_decoAffineResidual]; exact hU
  exact decoGrad_reducedObj_eq_exactAdjoint hR_ev hF hR hu hJ

/-- Fréchet derivative and exact-adjoint formula for the reduced objective of an affine state
equation `R(z, y) = A(z) y - b(z)`. -/
theorem hasFDerivAt_decoReducedObj_affine {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin m)} (hA : DifferentiableAt ℝ A z) (hb : DifferentiableAt ℝ b z)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (z, decoExactState A b z))
    (hU : IsUnit (A z)) :
    HasFDerivAt (decoReducedObj F (decoExactState A b))
      (innerSL ℝ
        (decoInexactGrad (decoAffineResidual A b) F z (decoExactState A b z)
          (decoExactAdjoint (decoAffineResidual A b) F z (decoExactState A b z)))) z := by
  have hred : DifferentiableAt ℝ (decoReducedObj F (decoExactState A b)) z := by
    change DifferentiableAt ℝ (Function.uncurry F ∘ fun z' ↦ (z', decoExactState A b z')) z
    exact hF.comp z (differentiableAt_id.prodMk (differentiableAt_decoExactState hA hb hU))
  rw [← decoGrad_reducedObj_affine hA hb hF hU]
  exact hasFDerivAt_decoGrad hred

end AffineState

/-! ### 2. Adjoint Gradient Error Bound and Adaptive Tolerance -/

section AdjointError

/-- **Pointwise Adjoint Gradient Error Bound**: for an affine state equation
`R(z, y) = A(z) y - b(z)` with invertible `A(z)`, the error between the inexact adjoint gradient
at `(uBar, ψBar)` and the exact reduced-space gradient `∇ F̃(z)` is bounded explicitly by a
linear combination of the state residual `‖R(z, uBar)‖` and adjoint residual
`‖R_ψ(ψBar; z, uBar)‖`. -/
theorem decoInexactGrad_sub_grad_norm_le {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin m)} {uBar ψBar : EuclideanSpace ℝ (Fin n)}
    {L_Fz L_Fy L_Rz : ℝ}
    (hA : DifferentiableAt ℝ A z)
    (hb : DifferentiableAt ℝ b z)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (z, decoExactState A b z))
    (hU : IsUnit (A z))
    (hLFz0 : 0 ≤ L_Fz)
    (hLFz : ∀ y₁ y₂, ‖decoPartialGradZ F z y₁ - decoPartialGradZ F z y₂‖ ≤ L_Fz * ‖y₁ - y₂‖)
    (hLFy0 : 0 ≤ L_Fy)
    (hLFy : ∀ y₁ y₂, ‖decoPartialGradY F z y₁ - decoPartialGradY F z y₂‖ ≤ L_Fy * ‖y₁ - y₂‖)
    (hLRz0 : 0 ≤ L_Rz)
    (hLRz : ∀ y₁ y₂,
      ‖decoPartialJacZ (decoAffineResidual A b) z y₁ -
        decoPartialJacZ (decoAffineResidual A b) z y₂‖ ≤ L_Rz * ‖y₁ - y₂‖) :
    ‖decoInexactGrad (decoAffineResidual A b) F z uBar ψBar -
        decoGrad (decoReducedObj F (decoExactState A b)) z‖ ≤
      ‖(A z)⁻¹‖ *
          (L_Fz + L_Rz * ‖decoExactAdjoint (decoAffineResidual A b) F z
            (decoExactState A b z)‖ +
            ‖decoPartialJacZ (decoAffineResidual A b) z uBar‖ * ‖(A z)⁻¹‖ * L_Fy) *
          ‖decoAffineResidual A b z uBar‖ +
        ‖decoPartialJacZ (decoAffineResidual A b) z uBar‖ * ‖(A z)⁻¹‖ *
          ‖decoAdjResidual (decoAffineResidual A b) F ψBar z uBar‖ := by
  let R := decoAffineResidual A b
  let uExact := decoExactState A b z
  let ψExact := decoExactAdjoint R F z uExact
  let ψTil := decoExactAdjoint R F z uBar
  let τR := ‖R z uBar‖
  let τψ := ‖decoAdjResidual R F ψBar z uBar‖
  let M_inv := ‖(A z)⁻¹‖
  let M_Rz := ‖decoPartialJacZ R z uBar‖
  have hMinv0 : 0 ≤ M_inv := norm_nonneg _
  have hMRz0 : 0 ≤ M_Rz := norm_nonneg _
  have hJacY : ∀ y, decoPartialJacY R z y = A z := decoPartialJacY_decoAffineResidual A b z
  have hState : ‖uBar - uExact‖ ≤ M_inv * τR := norm_sub_decoExactState_le hU uBar
  have hTinv : ‖((A z)ᵀ)⁻¹‖ = M_inv := l2_opNorm_transpose_inv (A z)
  have hψTil_sub : ‖ψTil - ψExact‖ ≤ M_inv * (L_Fy * (M_inv * τR)) := by
    have hdiff : ψTil - ψExact =
        WithLp.toLp 2
          (((A z)ᵀ)⁻¹ *ᵥ (decoPartialGradY F z uBar - decoPartialGradY F z uExact).ofLp) := by
      apply WithLp.ofLp_injective 2
      simp only [ψTil, ψExact, decoExactAdjoint_def, hJacY, WithLp.ofLp_sub, Matrix.mulVec_sub]
    rw [hdiff]
    calc ‖WithLp.toLp 2
          (((A z)ᵀ)⁻¹ *ᵥ (decoPartialGradY F z uBar - decoPartialGradY F z uExact).ofLp)‖
        ≤ ‖((A z)ᵀ)⁻¹‖ * ‖decoPartialGradY F z uBar - decoPartialGradY F z uExact‖ :=
          ((A z)ᵀ)⁻¹.l2_opNorm_mulVec _
      _ ≤ M_inv * (L_Fy * ‖uBar - uExact‖) := by
          rw [hTinv]; exact mul_le_mul_of_nonneg_left (hLFy uBar uExact) hMinv0
      _ ≤ M_inv * (L_Fy * (M_inv * τR)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hState hLFy0) hMinv0
  have hψBar_sub : ‖ψBar - ψTil‖ ≤ M_inv * τψ := by
    have hdet : IsUnit ((A z)ᵀ).det := by
      rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hU
    have hdiff : ψBar - ψTil =
        WithLp.toLp 2 (((A z)ᵀ)⁻¹ *ᵥ (decoAdjResidual R F ψBar z uBar).ofLp) := by
      apply WithLp.ofLp_injective 2
      rw [WithLp.ofLp_sub, WithLp.ofLp_toLp, decoAdjResidual_def, hJacY, WithLp.ofLp_sub,
        WithLp.ofLp_toLp, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mulVec]
      simp [ψTil, decoExactAdjoint_def, hJacY]
    rw [hdiff]
    exact (((A z)ᵀ)⁻¹.l2_opNorm_mulVec _).trans (by rw [hTinv])
  have hSplit :
      decoInexactGrad R F z uBar ψBar - decoGrad (decoReducedObj F (decoExactState A b)) z =
        (decoPartialGradZ F z uBar - decoPartialGradZ F z uExact) -
          WithLp.toLp 2 ((decoPartialJacZ R z uBar)ᵀ *ᵥ (ψBar - ψTil).ofLp) -
          WithLp.toLp 2 ((decoPartialJacZ R z uBar)ᵀ *ᵥ (ψTil - ψExact).ofLp) -
          WithLp.toLp 2
            ((decoPartialJacZ R z uBar - decoPartialJacZ R z uExact)ᵀ *ᵥ ψExact.ofLp) := by
    rw [decoGrad_reducedObj_affine hA hb hF hU]
    apply WithLp.ofLp_injective 2
    simp only [decoInexactGrad_def, WithLp.ofLp_sub, Matrix.transpose_sub, Matrix.sub_mulVec,
      R, uExact, ψExact, Matrix.mulVec_sub]
    abel
  rw [hSplit]
  have h1 : ‖decoPartialGradZ F z uBar - decoPartialGradZ F z uExact‖ ≤ L_Fz * (M_inv * τR) :=
    (hLFz uBar uExact).trans (mul_le_mul_of_nonneg_left hState hLFz0)
  have h2 : ‖WithLp.toLp 2 ((decoPartialJacZ R z uBar)ᵀ *ᵥ (ψBar - ψTil).ofLp)‖ ≤
      M_Rz * (M_inv * τψ) :=
    (norm_toLp_transpose_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left hψBar_sub hMRz0)
  have h3 : ‖WithLp.toLp 2 ((decoPartialJacZ R z uBar)ᵀ *ᵥ (ψTil - ψExact).ofLp)‖ ≤
      M_Rz * (M_inv * (L_Fy * (M_inv * τR))) :=
    (norm_toLp_transpose_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left hψTil_sub hMRz0)
  have h4 : ‖WithLp.toLp 2
      ((decoPartialJacZ R z uBar - decoPartialJacZ R z uExact)ᵀ *ᵥ ψExact.ofLp)‖ ≤
      L_Rz * (M_inv * τR) * ‖ψExact‖ :=
    (norm_toLp_transpose_mulVec_le _ _).trans
      (mul_le_mul_of_nonneg_right
        ((hLRz uBar uExact).trans (mul_le_mul_of_nonneg_left hState hLRz0)) (norm_nonneg _))
  have htri :
      ‖(decoPartialGradZ F z uBar - decoPartialGradZ F z uExact) -
          WithLp.toLp 2 ((decoPartialJacZ R z uBar)ᵀ *ᵥ (ψBar - ψTil).ofLp) -
          WithLp.toLp 2 ((decoPartialJacZ R z uBar)ᵀ *ᵥ (ψTil - ψExact).ofLp) -
          WithLp.toLp 2
            ((decoPartialJacZ R z uBar - decoPartialJacZ R z uExact)ᵀ *ᵥ ψExact.ofLp)‖ ≤
        ‖decoPartialGradZ F z uBar - decoPartialGradZ F z uExact‖ +
          ‖WithLp.toLp 2 ((decoPartialJacZ R z uBar)ᵀ *ᵥ (ψBar - ψTil).ofLp)‖ +
          ‖WithLp.toLp 2 ((decoPartialJacZ R z uBar)ᵀ *ᵥ (ψTil - ψExact).ofLp)‖ +
          ‖WithLp.toLp 2
            ((decoPartialJacZ R z uBar - decoPartialJacZ R z uExact)ᵀ *ᵥ ψExact.ofLp)‖ := by
    have ha := norm_sub_le
      ((decoPartialGradZ F z uBar - decoPartialGradZ F z uExact) -
        WithLp.toLp 2 ((decoPartialJacZ R z uBar)ᵀ *ᵥ (ψBar - ψTil).ofLp) -
        WithLp.toLp 2 ((decoPartialJacZ R z uBar)ᵀ *ᵥ (ψTil - ψExact).ofLp))
      (WithLp.toLp 2 ((decoPartialJacZ R z uBar - decoPartialJacZ R z uExact)ᵀ *ᵥ ψExact.ofLp))
    have hb' := norm_sub_le
      ((decoPartialGradZ F z uBar - decoPartialGradZ F z uExact) -
        WithLp.toLp 2 ((decoPartialJacZ R z uBar)ᵀ *ᵥ (ψBar - ψTil).ofLp))
      (WithLp.toLp 2 ((decoPartialJacZ R z uBar)ᵀ *ᵥ (ψTil - ψExact).ofLp))
    have hc := norm_sub_le
      (decoPartialGradZ F z uBar - decoPartialGradZ F z uExact)
      (WithLp.toLp 2 ((decoPartialJacZ R z uBar)ᵀ *ᵥ (ψBar - ψTil).ofLp))
    linarith
  calc _ ≤ _ := htri
    _ ≤ L_Fz * (M_inv * τR) + M_Rz * (M_inv * τψ) +
          M_Rz * (M_inv * (L_Fy * (M_inv * τR))) + L_Rz * (M_inv * τR) * ‖ψExact‖ := by
        linarith [h1, h2, h3, h4]
    _ = M_inv * (L_Fz + L_Rz * ‖ψExact‖ + M_Rz * M_inv * L_Fy) * τR + M_Rz * M_inv * τψ := by
        ring

/-- Uniform-domain adjoint gradient error bound over control set `U` and state region `S`,
producing uniform positive constants `C' > 0` and `C'' > 0`. -/
theorem decoInexactGrad_sub_grad_norm_le_on {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {M_inv M_Rz M_Fy L_Fz L_Fy L_Rz : ℝ}
    (hA : ∀ z ∈ U, DifferentiableAt ℝ A z)
    (hb : ∀ z ∈ U, DifferentiableAt ℝ b z)
    (hF : ∀ z ∈ U, DifferentiableAt ℝ (Function.uncurry F) (z, decoExactState A b z))
    (hU : ∀ z ∈ U, IsUnit (A z))
    (hMinv : ∀ z ∈ U, ‖(A z)⁻¹‖ ≤ M_inv)
    (hMFy : ∀ z ∈ U, ‖decoPartialGradY F z (decoExactState A b z)‖ ≤ M_Fy)
    (hLFz0 : 0 ≤ L_Fz)
    (hLFz : ∀ z ∈ U, ∀ y₁ y₂,
      ‖decoPartialGradZ F z y₁ - decoPartialGradZ F z y₂‖ ≤ L_Fz * ‖y₁ - y₂‖)
    (hLFy0 : 0 ≤ L_Fy)
    (hLFy : ∀ z ∈ U, ∀ y₁ y₂,
      ‖decoPartialGradY F z y₁ - decoPartialGradY F z y₂‖ ≤ L_Fy * ‖y₁ - y₂‖)
    (hLRz0 : 0 ≤ L_Rz)
    (hLRz : ∀ z ∈ U, ∀ y₁ y₂,
      ‖decoPartialJacZ (decoAffineResidual A b) z y₁ -
        decoPartialJacZ (decoAffineResidual A b) z y₂‖ ≤ L_Rz * ‖y₁ - y₂‖)
    (hMRz : ∀ z ∈ U, ∀ y ∈ S, ‖decoPartialJacZ (decoAffineResidual A b) z y‖ ≤ M_Rz) :
    ∃ C' > 0, ∃ C'' > 0, ∀ z ∈ U, ∀ uBar ∈ S, ∀ ψBar τR τψ,
      ‖decoAffineResidual A b z uBar‖ ≤ τR →
      ‖decoAdjResidual (decoAffineResidual A b) F ψBar z uBar‖ ≤ τψ →
      ‖decoInexactGrad (decoAffineResidual A b) F z uBar ψBar -
          decoGrad (decoReducedObj F (decoExactState A b)) z‖ ≤
        C' * τR + C'' * τψ := by
  refine ⟨max (M_inv * (L_Fz + L_Rz * (M_inv * M_Fy) + M_Rz * M_inv * L_Fy)) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    max (M_Rz * M_inv) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro z hz uBar huBar ψBar τR τψ hτR hτψ
  have hMinv0 : 0 ≤ M_inv := (norm_nonneg _).trans (hMinv z hz)
  have hMRz0 : 0 ≤ M_Rz := (norm_nonneg _).trans (hMRz z hz uBar huBar)
  have hψ_bound :
      ‖decoExactAdjoint (decoAffineResidual A b) F z (decoExactState A b z)‖ ≤ M_inv * M_Fy := by
    rw [decoExactAdjoint_def, decoPartialJacY_decoAffineResidual]
    have hTinv : ‖((A z)ᵀ)⁻¹‖ ≤ M_inv := by rw [l2_opNorm_transpose_inv]; exact hMinv z hz
    exact (((A z)ᵀ)⁻¹.l2_opNorm_mulVec _).trans
      (mul_le_mul hTinv (hMFy z hz) (norm_nonneg _) hMinv0)
  have hpt := decoInexactGrad_sub_grad_norm_le (uBar := uBar) (ψBar := ψBar)
    (hA z hz) (hb z hz) (hF z hz) (hU z hz)
    hLFz0 (hLFz z hz) hLFy0 (hLFy z hz) hLRz0 (hLRz z hz)
  have hcoef1 :
      ‖(A z)⁻¹‖ * (L_Fz + L_Rz * ‖decoExactAdjoint (decoAffineResidual A b) F z
        (decoExactState A b z)‖ + ‖decoPartialJacZ (decoAffineResidual A b) z uBar‖ *
        ‖(A z)⁻¹‖ * L_Fy) ≤
        max (M_inv * (L_Fz + L_Rz * (M_inv * M_Fy) + M_Rz * M_inv * L_Fy)) 1 := by
    refine le_trans (mul_le_mul (hMinv z hz) ?_ (by positivity) hMinv0) (le_max_left _ _)
    exact add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hψ_bound hLRz0))
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (hMRz z hz uBar huBar) (hMinv z hz) (norm_nonneg _) hMRz0) hLFy0)
  have hcoef2 : ‖decoPartialJacZ (decoAffineResidual A b) z uBar‖ * ‖(A z)⁻¹‖ ≤
      max (M_Rz * M_inv) 1 :=
    le_trans (mul_le_mul (hMRz z hz uBar huBar) (hMinv z hz) (norm_nonneg _) hMRz0)
      (le_max_left _ _)
  exact hpt.trans (add_le_add
    (mul_le_mul hcoef1 hτR (norm_nonneg _) (by positivity))
    (mul_le_mul hcoef2 hτψ (norm_nonneg _) (by positivity)))

/-- Relative gradient error bound: `τR ≤ γ₁ * ‖gBar‖` and `τψ ≤ γ₂ * ‖gBar‖` with
`γ₁ ≤ β / (2 * C')` and `γ₂ ≤ β / (2 * C'')` yield `‖gBar - gExact‖ ≤ β * ‖gBar‖`. -/
theorem decoInexactGrad_rel_err_le_of_tol {m : ℕ}
    {gBar gExact : EuclideanSpace ℝ (Fin m)}
    {C' C'' τR τψ γ₁ γ₂ β : ℝ}
    (hC' : 0 < C') (hC'' : 0 < C'')
    (hγ₁ : γ₁ ≤ β / (2 * C')) (hγ₂ : γ₂ ≤ β / (2 * C''))
    (hBound : ‖gBar - gExact‖ ≤ C' * τR + C'' * τψ)
    (hτR : τR ≤ γ₁ * ‖gBar‖) (hτψ : τψ ≤ γ₂ * ‖gBar‖) :
    ‖gBar - gExact‖ ≤ β * ‖gBar‖ := by
  have h1 : C' * τR ≤ (β / 2) * ‖gBar‖ := by
    calc C' * τR ≤ C' * (γ₁ * ‖gBar‖) := mul_le_mul_of_nonneg_left hτR hC'.le
      _ ≤ C' * ((β / (2 * C')) * ‖gBar‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ₁ (norm_nonneg _)) hC'.le
      _ = (β / 2) * ‖gBar‖ := by field_simp [hC'.ne']
  have h2 : C'' * τψ ≤ (β / 2) * ‖gBar‖ := by
    calc C'' * τψ ≤ C'' * (γ₂ * ‖gBar‖) := mul_le_mul_of_nonneg_left hτψ hC''.le
      _ ≤ C'' * ((β / (2 * C'')) * ‖gBar‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ₂ (norm_nonneg _)) hC''.le
      _ = (β / 2) * ‖gBar‖ := by field_simp [hC''.ne']
  calc ‖gBar - gExact‖
      ≤ C' * τR + C'' * τψ := hBound
    _ ≤ (β / 2) * ‖gBar‖ + (β / 2) * ‖gBar‖ := add_le_add h1 h2
    _ = β * ‖gBar‖ := by ring

/-- Partial correctness of AISARA exit guards: whenever the outer state-residual test and inner
adjoint-residual test both pass simultaneously for `(uBar, ψBar)`, the inexact adjoint gradient
satisfies `‖gBar - gExact‖ ≤ β * ‖gBar‖` (and is nonzero when the exact gradient is). -/
theorem aisara_sound {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin m)} {uBar ψBar : EuclideanSpace ℝ (Fin n)}
    {C' C'' γ₁ γ₂ β : ℝ}
    (hC' : 0 < C') (hC'' : 0 < C'')
    (hγ₁ : γ₁ ≤ β / (2 * C')) (hγ₂ : γ₂ ≤ β / (2 * C''))
    (hBound :
      ‖decoInexactGrad (decoAffineResidual A b) F z uBar ψBar -
          decoGrad (decoReducedObj F (decoExactState A b)) z‖ ≤
        C' * ‖decoAffineResidual A b z uBar‖ +
          C'' * ‖decoAdjResidual (decoAffineResidual A b) F ψBar z uBar‖)
    (hOuter :
      ‖decoAffineResidual A b z uBar‖ ≤
        γ₁ * ‖decoInexactGrad (decoAffineResidual A b) F z uBar ψBar‖)
    (hInner :
      ‖decoAdjResidual (decoAffineResidual A b) F ψBar z uBar‖ ≤
        γ₂ * ‖decoInexactGrad (decoAffineResidual A b) F z uBar ψBar‖) :
    ‖decoInexactGrad (decoAffineResidual A b) F z uBar ψBar -
        decoGrad (decoReducedObj F (decoExactState A b)) z‖ ≤
      β * ‖decoInexactGrad (decoAffineResidual A b) F z uBar ψBar‖ ∧
      (decoGrad (decoReducedObj F (decoExactState A b)) z ≠ 0 →
        decoInexactGrad (decoAffineResidual A b) F z uBar ψBar ≠ 0) := by
  have herr := decoInexactGrad_rel_err_le_of_tol hC' hC'' hγ₁ hγ₂ hBound hOuter hInner
  refine ⟨herr, fun hgExact hgBar ↦ ?_⟩
  rw [hgBar, norm_zero, mul_zero, zero_sub, norm_neg, norm_le_zero_iff] at herr
  exact hgExact herr

/-- End-to-end affine DECO AISARA soundness: deriving the error constants from `A`, `b`, `F`
directly, any `(uBar, ψBar)` satisfying both adaptive residual guards guarantees the relative
gradient error bound `‖gBar - gExact‖ ≤ β * ‖gBar‖` whenever `γ₁` and `γ₂` are sufficiently
small. -/
theorem aisara_affine_sound {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {M_inv M_Rz M_Fy L_Fz L_Fy L_Rz : ℝ}
    (hA : ∀ z ∈ U, DifferentiableAt ℝ A z)
    (hb : ∀ z ∈ U, DifferentiableAt ℝ b z)
    (hF : ∀ z ∈ U, DifferentiableAt ℝ (Function.uncurry F) (z, decoExactState A b z))
    (hU : ∀ z ∈ U, IsUnit (A z))
    (hMinv : ∀ z ∈ U, ‖(A z)⁻¹‖ ≤ M_inv)
    (hMFy : ∀ z ∈ U, ‖decoPartialGradY F z (decoExactState A b z)‖ ≤ M_Fy)
    (hLFz0 : 0 ≤ L_Fz)
    (hLFz : ∀ z ∈ U, ∀ y₁ y₂,
      ‖decoPartialGradZ F z y₁ - decoPartialGradZ F z y₂‖ ≤ L_Fz * ‖y₁ - y₂‖)
    (hLFy0 : 0 ≤ L_Fy)
    (hLFy : ∀ z ∈ U, ∀ y₁ y₂,
      ‖decoPartialGradY F z y₁ - decoPartialGradY F z y₂‖ ≤ L_Fy * ‖y₁ - y₂‖)
    (hLRz0 : 0 ≤ L_Rz)
    (hLRz : ∀ z ∈ U, ∀ y₁ y₂,
      ‖decoPartialJacZ (decoAffineResidual A b) z y₁ -
        decoPartialJacZ (decoAffineResidual A b) z y₂‖ ≤ L_Rz * ‖y₁ - y₂‖)
    (hMRz : ∀ z ∈ U, ∀ y ∈ S, ‖decoPartialJacZ (decoAffineResidual A b) z y‖ ≤ M_Rz)
    (β : ℝ) :
    ∃ C' > 0, ∃ C'' > 0, ∀ {γ₁ γ₂ : ℝ}, γ₁ ≤ β / (2 * C') → γ₂ ≤ β / (2 * C'') →
      ∀ z ∈ U, ∀ uBar ∈ S, ∀ ψBar,
        ‖decoAffineResidual A b z uBar‖ ≤
          γ₁ * ‖decoInexactGrad (decoAffineResidual A b) F z uBar ψBar‖ →
        ‖decoAdjResidual (decoAffineResidual A b) F ψBar z uBar‖ ≤
          γ₂ * ‖decoInexactGrad (decoAffineResidual A b) F z uBar ψBar‖ →
        ‖decoInexactGrad (decoAffineResidual A b) F z uBar ψBar -
            decoGrad (decoReducedObj F (decoExactState A b)) z‖ ≤
          β * ‖decoInexactGrad (decoAffineResidual A b) F z uBar ψBar‖ := by
  obtain ⟨C', hC', C'', hC'', hbound⟩ := decoInexactGrad_sub_grad_norm_le_on
    hA hb hF hU hMinv hMFy hLFz0 hLFz hLFy0 hLFy hLRz0 hLRz hMRz
  refine ⟨C', hC', C'', hC'', fun hγ₁ hγ₂ z hz uBar huBar ψBar hOuter hInner ↦ ?_⟩
  exact (aisara_sound hC' hC'' hγ₁ hγ₂
    (hbound z hz uBar huBar ψBar _ _ le_rfl le_rfl) hOuter hInner).1

/-- Inner-loop termination of AISARA: under `0 < C''`, `0 < γ₂`, and the sharp state-accuracy
condition `C' * τR < ‖gExact‖`, geometric tolerance updates
`τψ (j + 1) ≤ (1 / 10) * γ₂ * ‖gBar j‖` must satisfy the inner exit guard
`‖R_ψ(ψBar j; z, uBar)‖ ≤ γ₂ * ‖gBar j‖` at some finite index `j`. -/
theorem aisara_inner_loop_terminates {m n : ℕ}
    {R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin m)} {uBar : EuclideanSpace ℝ (Fin n)}
    {gExact : EuclideanSpace ℝ (Fin m)}
    {ψBar : ℕ → EuclideanSpace ℝ (Fin n)} {τψ : ℕ → ℝ}
    {C' C'' τR γ₂ : ℝ}
    (hC'' : 0 < C'') (hγ₂ : 0 < γ₂) (hGap : C' * τR < ‖gExact‖)
    (hRes : ∀ j, ‖decoAdjResidual R F (ψBar j) z uBar‖ ≤ τψ j)
    (hErr : ∀ j, ‖decoInexactGrad R F z uBar (ψBar j) - gExact‖ ≤ C' * τR + C'' * τψ j)
    (hUpdate : ∀ j,
      γ₂ * ‖decoInexactGrad R F z uBar (ψBar j)‖ < ‖decoAdjResidual R F (ψBar j) z uBar‖ →
        τψ (j + 1) ≤ (1 / 10 : ℝ) * γ₂ * ‖decoInexactGrad R F z uBar (ψBar j)‖) :
    ∃ j : ℕ, ‖decoAdjResidual R F (ψBar j) z uBar‖ ≤
      γ₂ * ‖decoInexactGrad R F z uBar (ψBar j)‖ := by
  by_contra hNever
  push Not at hNever
  have hdecay : ∀ j, τψ (j + 1) ≤ (1 / 10 : ℝ) * τψ j := by
    intro j
    have hupd := hUpdate j (hNever j)
    have hlt : γ₂ * ‖decoInexactGrad R F z uBar (ψBar j)‖ ≤ τψ j :=
      (hNever j).le.trans (hRes j)
    calc τψ (j + 1)
        ≤ (1 / 10 : ℝ) * (γ₂ * ‖decoInexactGrad R F z uBar (ψBar j)‖) := by linarith
      _ ≤ (1 / 10 : ℝ) * τψ j := mul_le_mul_of_nonneg_left hlt (by norm_num)
  have hgeom : ∀ j : ℕ, τψ j ≤ (1 / 10 : ℝ) ^ j * τψ 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc τψ (j + 1)
          ≤ (1 / 10 : ℝ) * τψ j := hdecay j
        _ ≤ (1 / 10 : ℝ) * ((1 / 10 : ℝ) ^ j * τψ 0) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 10 : ℝ) ^ (j + 1) * τψ 0 := by rw [pow_succ']; ring
  let δ := ‖gExact‖ - C' * τR
  have hδ : 0 < δ := sub_pos.mpr hGap
  let ε := min (δ / (2 * C'')) (γ₂ * δ / 2)
  have hε : 0 < ε := lt_min (div_pos hδ (mul_pos two_pos hC'')) (div_pos (mul_pos hγ₂ hδ) two_pos)
  have htend : Tendsto (fun j : ℕ ↦ (1 / 10 : ℝ) ^ j * τψ 0) atTop (𝓝 (0 * τψ 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (τψ 0)
  rw [zero_mul] at htend
  obtain ⟨j, hj⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  have hτj : τψ j ≤ ε := (hgeom j).trans hj.le
  have hCτ : C'' * τψ j ≤ δ / 2 := by
    calc C'' * τψ j ≤ C'' * ε := mul_le_mul_of_nonneg_left hτj hC''.le
      _ ≤ C'' * (δ / (2 * C'')) := mul_le_mul_of_nonneg_left (min_le_left _ _) hC''.le
      _ = δ / 2 := by field_simp [hC''.ne']
  have hnorm_gBar : δ / 2 ≤ ‖decoInexactGrad R F z uBar (ψBar j)‖ := by
    have htri : ‖gExact‖ - ‖decoInexactGrad R F z uBar (ψBar j)‖ ≤
        ‖decoInexactGrad R F z uBar (ψBar j) - gExact‖ := by
      have hsub := norm_sub_norm_le gExact (decoInexactGrad R F z uBar (ψBar j))
      rwa [norm_sub_rev] at hsub
    have herrj := hErr j
    linarith
  have hcontra : ‖decoAdjResidual R F (ψBar j) z uBar‖ ≤
      γ₂ * ‖decoInexactGrad R F z uBar (ψBar j)‖ := by
    calc ‖decoAdjResidual R F (ψBar j) z uBar‖
        ≤ τψ j := hRes j
      _ ≤ ε := hτj
      _ ≤ γ₂ * δ / 2 := min_le_right _ _
      _ = γ₂ * (δ / 2) := by ring
      _ ≤ γ₂ * ‖decoInexactGrad R F z uBar (ψBar j)‖ :=
          mul_le_mul_of_nonneg_left hnorm_gBar hγ₂.le
  exact not_le_of_gt (hNever j) hcontra

/-- Outer-loop termination of AISARA: under `0 < C'`, `0 ≤ C''`, `0 < γ₁`, `0 ≤ γ₂`, and the
initial state-accuracy condition `C' * τR 0 < ‖gExact‖`, coupling an inner exit iterate `ψBar i`
at every outer tolerance satisfying `C' * τR i < ‖gExact‖` with geometric outer updates
`τR (i + 1) ≤ (1 / 2) * γ₁ * ‖gBar i‖` terminates in finitely many outer iterations `i` with
both state and adjoint exit guards satisfied simultaneously. -/
theorem aisara_outer_loop_terminates {m n : ℕ}
    {R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin m)} {gExact : EuclideanSpace ℝ (Fin m)}
    {uBar ψBar : ℕ → EuclideanSpace ℝ (Fin n)} {τR : ℕ → ℝ}
    {C' C'' γ₁ γ₂ : ℝ}
    (hC' : 0 < C') (hC'' : 0 ≤ C'') (hγ₁ : 0 < γ₁) (hγ₂ : 0 ≤ γ₂)
    (hGap : C' * τR 0 < ‖gExact‖)
    (hState : ∀ i, ‖R z (uBar i)‖ ≤ τR i)
    (hInner : ∀ i, C' * τR i < ‖gExact‖ →
      ‖decoAdjResidual R F (ψBar i) z (uBar i)‖ ≤
        γ₂ * ‖decoInexactGrad R F z (uBar i) (ψBar i)‖)
    (hErr : ∀ i, ‖decoInexactGrad R F z (uBar i) (ψBar i) - gExact‖ ≤
      C' * ‖R z (uBar i)‖ + C'' * ‖decoAdjResidual R F (ψBar i) z (uBar i)‖)
    (hUpdate : ∀ i,
      γ₁ * ‖decoInexactGrad R F z (uBar i) (ψBar i)‖ < ‖R z (uBar i)‖ →
        τR (i + 1) ≤ (1 / 2 : ℝ) * γ₁ * ‖decoInexactGrad R F z (uBar i) (ψBar i)‖) :
    ∃ i : ℕ,
      ‖R z (uBar i)‖ ≤ γ₁ * ‖decoInexactGrad R F z (uBar i) (ψBar i)‖ ∧
      ‖decoAdjResidual R F (ψBar i) z (uBar i)‖ ≤
        γ₂ * ‖decoInexactGrad R F z (uBar i) (ψBar i)‖ := by
  by_contra hNever
  have hInv : ∀ i : ℕ, C' * τR i < ‖gExact‖ ∧ τR i ≤ (1 / 2 : ℝ) ^ i * τR 0 ∧
      γ₁ * ‖decoInexactGrad R F z (uBar i) (ψBar i)‖ < ‖R z (uBar i)‖ ∧
      ‖decoAdjResidual R F (ψBar i) z (uBar i)‖ ≤
        γ₂ * ‖decoInexactGrad R F z (uBar i) (ψBar i)‖ := by
    intro i
    induction i with
    | zero =>
      have hin0 := hInner 0 hGap
      have hout0 : γ₁ * ‖decoInexactGrad R F z (uBar 0) (ψBar 0)‖ < ‖R z (uBar 0)‖ := by
        by_contra hle
        exact hNever ⟨0, not_lt.mp hle, hin0⟩
      exact ⟨hGap, by simp, hout0, hin0⟩
    | succ i ih =>
      rcases ih with ⟨hgap_i, hgeom_i, hout_i, _⟩
      have hupd := hUpdate i hout_i
      have hlt : γ₁ * ‖decoInexactGrad R F z (uBar i) (ψBar i)‖ < τR i :=
        lt_of_lt_of_le hout_i (hState i)
      have hdecay : τR (i + 1) < (1 / 2 : ℝ) * τR i := by linarith
      have hgap_succ : C' * τR (i + 1) < ‖gExact‖ := by
        have hτ0 : 0 ≤ τR i := (norm_nonneg _).trans (hState i)
        have hlt_i : τR (i + 1) < τR i := lt_of_lt_of_le hdecay (by linarith)
        exact (mul_lt_mul_of_pos_left hlt_i hC').trans hgap_i
      have hgeom_succ : τR (i + 1) ≤ (1 / 2 : ℝ) ^ (i + 1) * τR 0 := by
        calc τR (i + 1) ≤ (1 / 2 : ℝ) * τR i := hdecay.le
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ i * τR 0) :=
              mul_le_mul_of_nonneg_left hgeom_i (by norm_num)
          _ = (1 / 2 : ℝ) ^ (i + 1) * τR 0 := by rw [pow_succ']; ring
      have hin_succ := hInner (i + 1) hgap_succ
      have hout_succ : γ₁ * ‖decoInexactGrad R F z (uBar (i + 1)) (ψBar (i + 1))‖ <
          ‖R z (uBar (i + 1))‖ := by
        by_contra hle
        exact hNever ⟨i + 1, not_lt.mp hle, hin_succ⟩
      exact ⟨hgap_succ, hgeom_succ, hout_succ, hin_succ⟩
  let δ := ‖gExact‖ - C' * τR 0
  have hδ : 0 < δ := sub_pos.mpr hGap
  have hτ0_nn : 0 ≤ τR 0 := (norm_nonneg _).trans (hState 0)
  have hpos_den : 0 < 1 + C'' * γ₂ := by positivity
  have hgBar_lb : ∀ i : ℕ, δ / (1 + C'' * γ₂) ≤ ‖decoInexactGrad R F z (uBar i) (ψBar i)‖ := by
    intro i
    rcases hInv i with ⟨_, hgeom_i, _, hin_i⟩
    have hτ_le0 : τR i ≤ τR 0 := by
      have hp : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact hgeom_i.trans (mul_le_of_le_one_left hτ0_nn hp)
    have htri : ‖gExact‖ - ‖decoInexactGrad R F z (uBar i) (ψBar i)‖ ≤
        ‖decoInexactGrad R F z (uBar i) (ψBar i) - gExact‖ := by
      have hsub := norm_sub_norm_le gExact (decoInexactGrad R F z (uBar i) (ψBar i))
      rwa [norm_sub_rev] at hsub
    have h1 : ‖decoInexactGrad R F z (uBar i) (ψBar i) - gExact‖ ≤
        C' * τR 0 + C'' * (γ₂ * ‖decoInexactGrad R F z (uBar i) (ψBar i)‖) := by
      have he := hErr i
      have hs := mul_le_mul_of_nonneg_left ((hState i).trans hτ_le0) hC'.le
      have ha := mul_le_mul_of_nonneg_left hin_i hC''
      linarith
    have h2 : δ ≤ (1 + C'' * γ₂) * ‖decoInexactGrad R F z (uBar i) (ψBar i)‖ := by
      dsimp [δ]; linarith
    exact (div_le_iff₀ hpos_den).2 (by linarith)
  have hε : 0 < γ₁ * (δ / (1 + C'' * γ₂)) := mul_pos hγ₁ (div_pos hδ hpos_den)
  have htend : Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i * τR 0) atTop (𝓝 (0 * τR 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (τR 0)
  rw [zero_mul] at htend
  obtain ⟨i, hi⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  rcases hInv i with ⟨_, hgeom_i, hout_i, _⟩
  have hτ_lt : τR i < γ₁ * (δ / (1 + C'' * γ₂)) := hgeom_i.trans_lt hi
  have hτ_ge : γ₁ * (δ / (1 + C'' * γ₂)) < τR i := by
    have hmul : γ₁ * (δ / (1 + C'' * γ₂)) ≤ γ₁ * ‖decoInexactGrad R F z (uBar i) (ψBar i)‖ :=
      mul_le_mul_of_nonneg_left (hgBar_lb i) hγ₁.le
    exact hmul.trans_lt (lt_of_lt_of_le hout_i (hState i))
  exact absurd (hτ_ge.trans hτ_lt) (lt_irrefl _)

end AdjointError

/-! ### 3. Non-Vacuity, Counterexample, and Concrete `Fin 2` Witness -/

section Witnesses

/-- **Inner-loop nontermination witness when `‖∇ F̃(z)‖ ≤ C' * τR`**: on `m = n = 1` with
`R(z, y) = y - z` and `F(z, y) = y^2 / 2` (`L = 1`, `∇ F̃(1) = 1 ≠ 0`), fixing a coarse
approximate state `uBar = 0` (`‖R(1, 0)‖ = 1 ≤ τR = 2`) with `β = 1 / 2 < 1 / √2`,
`γ₂ = 1 / 4 ≤ β / (2 * 1)`, `τψ j = (1 / 40) ^ j`, and `ψBar j = τψ j` satisfies every
smoothness, tolerance-scaling, residual, and geometric-update invariant of AISARA's inner loop at
every `j : ℕ`, yet `‖R_ψ‖ = τψ j > (1 / 4) * τψ j = γ₂ * ‖ḡ‖` for all `j : ℕ`. -/
theorem aisara_inner_loop_nontermination_witness :
    let A : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ y ↦ (1 / 2 : ℝ) * (y 0) ^ 2
    let R := decoAffineResidual A b
    let u := decoExactState A b
    let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let uBar : EuclideanSpace ℝ (Fin 1) := 0
    let τR : ℝ := 2
    let β : ℝ := 1 / 2
    let γ₂ : ℝ := 1 / 4
    let τψ : ℕ → ℝ := fun j ↦ (1 / 40 : ℝ) ^ j
    let ψBar : ℕ → EuclideanSpace ℝ (Fin 1) := fun j ↦ WithLp.toLp 2 (fun _ ↦ τψ j)
    TauCeti.HasLipschitzGrad (1 : ℝ) (decoReducedObj F u) (decoGrad (decoReducedObj F u)) ∧
      β < 1 / Real.sqrt (1 + 1) ∧
      γ₂ ≤ β / (2 * 1) ∧
      decoGrad (decoReducedObj F u) z ≠ 0 ∧
      ‖R z uBar‖ ≤ τR ∧
      (∀ j, ‖decoAdjResidual R F (ψBar j) z uBar‖ ≤ τψ j) ∧
      (∀ j, ‖decoInexactGrad R F z uBar (ψBar j) - decoGrad (decoReducedObj F u) z‖ ≤
        1 * τR + 1 * τψ j) ∧
      (∀ j, τψ (j + 1) = (1 / 10 : ℝ) * γ₂ * ‖decoInexactGrad R F z uBar (ψBar j)‖) ∧
      (∀ j, γ₂ * ‖decoInexactGrad R F z uBar (ψBar j)‖ <
        ‖decoAdjResidual R F (ψBar j) z uBar‖) := by
  intro A b F R u z uBar τR β γ₂ τψ ψBar
  have hred : decoReducedObj F u = fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (w 0) ^ 2 := by
    ext w
    have huw : u w = w := by
      apply WithLp.ofLp_injective 2
      simp [u, decoExactState_def, A, b]
    simp [decoReducedObj_apply, F, huw]
  have hfd : ∀ w : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (decoReducedObj F u) (w 0 • EuclideanSpace.proj (𝕜 := ℝ) 0) w := by
    intro w
    rw [hred]
    have hsq : HasFDerivAt (fun w' : EuclideanSpace ℝ (Fin 1) ↦ (w' 0) ^ 2)
        ((2 * w 0) • EuclideanSpace.proj (𝕜 := ℝ) 0) w := by
      simpa [pow_one, Nat.cast_ofNat] using
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := w)).pow 2
    have hmul := hsq.const_mul (1 / 2 : ℝ)
    refine hmul.congr_fderiv ?_
    ext v
    simp; ring
  have hgrad_id : ∀ w : EuclideanSpace ℝ (Fin 1), decoGrad (decoReducedObj F u) w = w := by
    intro w
    ext i; fin_cases i
    rw [decoGrad_apply, (hfd w).fderiv]
    simp
  have hL : TauCeti.HasLipschitzGrad (1 : ℝ) (decoReducedObj F u)
      (decoGrad (decoReducedObj F u)) := by
    refine hasLipschitzGrad_decoGrad zero_le_one (fun w ↦ (hfd w).differentiableAt) ?_
    intro w₁ w₂
    rw [hgrad_id w₁, hgrad_id w₂, one_mul]
  have hβ_lt : β < 1 / Real.sqrt (1 + 1) := by
    rw [lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    have hsq : Real.sqrt (1 + 1) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    calc β * Real.sqrt (1 + 1) = (1 / 2 : ℝ) * Real.sqrt (1 + 1) := rfl
      _ < (1 / 2 : ℝ) * 2 := mul_lt_mul_of_pos_left hsq (by norm_num)
      _ = 1 := by norm_num
  have hγ₂_le : γ₂ ≤ β / (2 * 1) := by dsimp [β, γ₂]; norm_num
  have hgExact : decoGrad (decoReducedObj F u) z = z := hgrad_id z
  have hjacZ : ∀ y, decoPartialJacZ R z y = -1 := by
    intro y
    have hA_diff : DifferentiableAt ℝ A z := differentiableAt_const (1 : Matrix (Fin 1) (Fin 1) ℝ)
    rw [decoPartialJacZ_decoAffineResidual hA_diff differentiableAt_id y]
    ext i j
    fin_cases i; fin_cases j
    have hid : fderiv ℝ (fun z' : EuclideanSpace ℝ (Fin 1) ↦ z' 0) z
        (EuclideanSpace.single 0 1) = 1 := by
      have hproj : (fun z' : EuclideanSpace ℝ (Fin 1) ↦ z' 0) =
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 := rfl
      rw [hproj, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt.fderiv]
      simp
    have hA0 : fderiv ℝ A z = 0 := fderiv_const_apply (1 : Matrix (Fin 1) (Fin 1) ℝ)
    simp [decoJacobian_apply, hA0, hid]
  have hgradZ : ∀ y, decoPartialGradZ F z y = 0 := by
    intro y
    ext j; fin_cases j
    simp [decoPartialGradZ_apply, F]
  have hgradY : decoPartialGradY F z uBar = 0 := by
    ext i; fin_cases i
    have hzero : (fun y' : EuclideanSpace ℝ (Fin 1) ↦ F z y') =
        fun y' ↦ (1 / 2 : ℝ) * (y' 0) ^ 2 := rfl
    have hfdY : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y' 0) ^ 2)
        (((1 / 2 : ℝ) * (2 * uBar 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0) uBar := by
      have hsq := ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := uBar)).pow 2
      simpa [smul_smul] using hsq.const_mul (1 / 2 : ℝ)
    rw [decoPartialGradY_apply, hzero, hfdY.fderiv]
    simp [uBar]
  have hnorm1 : ∀ c : ℝ,
      ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ c) : EuclideanSpace ℝ (Fin 1))‖ = |c| := by
    intro c
    rw [PiLp.norm_eq_of_L2]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hR_norm : ‖R z uBar‖ = 1 := by
    have hRu : R z uBar = WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) := by
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i
      simp [R, decoAffineResidual_def, uBar, A, b, z]
    rw [hRu, hnorm1, abs_neg, abs_one]
  have hAdj : ∀ j, decoAdjResidual R F (ψBar j) z uBar = ψBar j := by
    intro j
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i
    rw [decoAdjResidual_apply, decoPartialJacY_decoAffineResidual, hgradY]
    simp [A]
  have hGradBar : ∀ j, decoInexactGrad R F z uBar (ψBar j) = ψBar j := by
    intro j
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i
    rw [decoInexactGrad_apply, hgradZ, hjacZ, Matrix.transpose_neg, Matrix.transpose_one,
      Matrix.neg_mulVec, Matrix.one_mulVec]
    simp
  have hτψ_pos : ∀ j, 0 < τψ j := fun j ↦ by dsimp [τψ]; positivity
  refine ⟨hL, hβ_lt, hγ₂_le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    rw [hgExact] at h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [z] at hval
  · linarith
  · intro j; rw [hAdj, hnorm1, abs_of_pos (hτψ_pos j)]
  · intro j
    rw [hGradBar, hgExact]
    have hdiff : ψBar j - z = WithLp.toLp 2 (fun _ : Fin 1 ↦ τψ j - 1) := by
      apply WithLp.ofLp_injective 2; ext i; rfl
    rw [hdiff, hnorm1]
    have hab : |τψ j - 1| ≤ 1 + τψ j := by
      have htri := abs_sub (τψ j) 1
      have : |τψ j| = τψ j := abs_of_pos (hτψ_pos j)
      linarith [(abs_one : |(1 : ℝ)| = 1)]
    linarith [hτψ_pos j]
  · intro j
    rw [hGradBar, hnorm1, abs_of_pos (hτψ_pos j)]
    dsimp [γ₂, τψ]
    rw [pow_succ']
    ring
  · intro j
    rw [hGradBar, hAdj, hnorm1, abs_of_pos (hτψ_pos j)]
    dsimp [γ₂]
    linarith [hτψ_pos j]

private lemma inv_diagonal_ne_zero {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ (hd i)]
  · simp [hij]

private def quadWitnessA (z : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 + (z i) ^ 2 else 0

private lemma quadWitnessA_eq_diagonal (z : EuclideanSpace ℝ (Fin 2)) :
    quadWitnessA z = Matrix.diagonal (fun i ↦ 2 + (z i) ^ 2) := by
  ext i j; simp [quadWitnessA, Matrix.diagonal_apply]

private lemma quadWitnessA_isUnit (z : EuclideanSpace ℝ (Fin 2)) : IsUnit (quadWitnessA z) := by
  rw [quadWitnessA_eq_diagonal, Matrix.isUnit_diagonal]
  exact Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr (by positivity)

private lemma quadWitnessA_inv (z : EuclideanSpace ℝ (Fin 2)) :
    (quadWitnessA z)⁻¹ = Matrix.diagonal (fun i ↦ (2 + (z i) ^ 2)⁻¹) := by
  rw [quadWitnessA_eq_diagonal]
  exact inv_diagonal_ne_zero _ fun i ↦ by positivity

private lemma quadWitnessA_differentiableAt (z : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ quadWitnessA z := by
  change DifferentiableAt ℝ (fun w (i j : Fin 2) ↦ quadWitnessA w i j) z
  rw [differentiableAt_pi]; intro i; rw [differentiableAt_pi]; intro j
  by_cases hij : i = j
  · subst hij
    have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ quadWitnessA w i i) =
        fun z' ↦ 2 + (z' i) ^ 2 := by ext z'; simp [quadWitnessA]
    rw [heq]
    exact (differentiableAt_const _).add ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.pow 2)
  · have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ quadWitnessA w i j) = fun _ ↦ 0 := by
      ext z'; simp [quadWitnessA, hij]
    rw [heq]; exact differentiableAt_const _

private lemma quadWitnessA_fderiv_single (z : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    fderiv ℝ quadWitnessA z (EuclideanSpace.single j 1) =
      Matrix.diagonal (fun i ↦ if i = j then 2 * z i else 0) := by
  ext i k
  have hent : HasFDerivAt (fun z' ↦ quadWitnessA z' i k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ (Fin 2 → ℝ)) i).comp
          (fderiv ℝ quadWitnessA z))) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).hasFDerivAt.comp z
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ (Fin 2 → ℝ)) i).hasFDerivAt.comp
        z (quadWitnessA_differentiableAt z).hasFDerivAt)
  have hlhs : fderiv ℝ quadWitnessA z (EuclideanSpace.single j 1) i k =
      fderiv ℝ (fun z' ↦ quadWitnessA z' i k) z (EuclideanSpace.single j 1) := by
    rw [hent.fderiv]; rfl
  rw [hlhs]
  by_cases hik : i = k
  · subst hik
    have heq : (fun z' ↦ quadWitnessA z' i i) =
        fun z' ↦ 2 + (EuclideanSpace.proj (𝕜 := ℝ) i z') ^ 2 := by
      ext z'; simp [quadWitnessA]
    have hsq := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := z)).pow 2 |>.const_add 2
    rw [heq, hsq.fderiv]
    simp [PiLp.single_apply, eq_comm]
  · have heq : (fun z' ↦ quadWitnessA z' i k) = fun _ ↦ 0 := by ext z'; simp [quadWitnessA, hik]
    rw [heq]; simp [hik]

private lemma quadWitnessF_differentiableAt (z y : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ
      (Function.uncurry fun (_ y' : EuclideanSpace ℝ (Fin 2)) ↦ (1 / 2 : ℝ) * ‖y'‖ ^ 2)
      (z, y) := by
  have hnorm : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y'‖ ^ 2)
      (innerSL ℝ y) y := by
    have h := (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt y
    simpa [div_eq_inv_mul, mul_comm] using h
  have hsnd : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2)
      (ContinuousLinearMap.snd ℝ _ _) (z, y) := hasFDerivAt_snd
  exact (HasFDerivAt.comp (z, y) hnorm hsnd).differentiableAt

private lemma quadWitness_partialGradZ (z y : EuclideanSpace ℝ (Fin 2)) :
    decoPartialGradZ (fun _ y' ↦ (1 / 2 : ℝ) * ‖y'‖ ^ 2) z y = 0 := by
  ext j; simp [decoPartialGradZ_apply]

private lemma quadWitness_partialGradY (z y : EuclideanSpace ℝ (Fin 2)) :
    decoPartialGradY (fun _ y' ↦ (1 / 2 : ℝ) * ‖y'‖ ^ 2) z y = y := by
  have hnorm : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y'‖ ^ 2)
      (innerSL ℝ y) y := by
    have h := (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt y
    simpa [div_eq_inv_mul, mul_comm] using h
  ext i
  rw [decoPartialGradY_apply, hnorm.fderiv]
  simp [EuclideanSpace.inner_single_right]

private lemma quadWitness_partialJacZ (z y : EuclideanSpace ℝ (Fin 2)) :
    decoPartialJacZ (decoAffineResidual quadWitnessA id) z y =
      Matrix.diagonal (fun i ↦ 2 * z i * y i - 1) := by
  rw [decoPartialJacZ_decoAffineResidual (quadWitnessA_differentiableAt z) differentiableAt_id y]
  ext i j
  rw [Matrix.sub_apply, Matrix.of_apply, quadWitnessA_fderiv_single, decoJacobian_apply]
  have hid : fderiv ℝ (fun z' : EuclideanSpace ℝ (Fin 2) ↦ (id z') i) z =
      EuclideanSpace.proj (𝕜 := ℝ) i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fderiv
  rw [hid]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_two,
      EuclideanSpace.coe_proj, PiLp.single_apply]
    fin_cases i <;> simp
  · simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_two,
      EuclideanSpace.coe_proj, PiLp.single_apply, hij]
    fin_cases i <;> fin_cases j <;> simp_all

/-- Concrete invertible affine DECO instance on `Fin 2` (`A z = diag(2 + (z i)^2)`, `b z = z`,
`F z y = (1/2) * ‖y‖^2`), simultaneously verifying exact state, exact adjoint, exact reduced
gradient, nonvanishing exact gradient at `(1, 0)`, and the uniform adjoint error bound on the unit
ball. -/
theorem deco_quadratic_witness_fin_two :
    let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun z ↦ Matrix.of fun i j ↦ if i = j then 2 + (z i) ^ 2 else 0
    let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    let R := decoAffineResidual A b
    let u := decoExactState A b
    (∀ z, IsUnit (A z) ∧ ‖(A z)⁻¹‖ ≤ (1 / 2 : ℝ) ∧
      R z (u z) = 0 ∧
      (∀ i, u z i = z i / (2 + (z i) ^ 2)) ∧
      decoAdjResidual R F (decoExactAdjoint R F z (u z)) z (u z) = 0 ∧
      (∀ i, decoExactAdjoint R F z (u z) i = z i / (2 + (z i) ^ 2) ^ 2) ∧
      decoGrad (decoReducedObj F u) z =
        decoInexactGrad R F z (u z) (decoExactAdjoint R F z (u z)) ∧
      (∀ i, decoGrad (decoReducedObj F u) z i =
        z i * (2 - (z i) ^ 2) / (2 + (z i) ^ 2) ^ 3)) ∧
    decoGrad (decoReducedObj F u) (EuclideanSpace.single 0 1) ≠ 0 ∧
    (∃ C' > 0, ∃ C'' > 0,
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ uBar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ ψBar τR τψ,
        ‖R z uBar‖ ≤ τR →
        ‖decoAdjResidual R F ψBar z uBar‖ ≤ τψ →
        ‖decoInexactGrad R F z uBar ψBar - decoGrad (decoReducedObj F u) z‖ ≤
          C' * τR + C'' * τψ) := by
  dsimp only
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun _ y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  let R := decoAffineResidual quadWitnessA id
  let u := decoExactState quadWitnessA id
  have hall : ∀ z, IsUnit (quadWitnessA z) ∧ ‖(quadWitnessA z)⁻¹‖ ≤ (1 / 2 : ℝ) ∧
      R z (u z) = 0 ∧
      (∀ i, u z i = z i / (2 + (z i) ^ 2)) ∧
      decoAdjResidual R F (decoExactAdjoint R F z (u z)) z (u z) = 0 ∧
      (∀ i, decoExactAdjoint R F z (u z) i = z i / (2 + (z i) ^ 2) ^ 2) ∧
      decoGrad (decoReducedObj F u) z = decoInexactGrad R F z (u z) (decoExactAdjoint R F z (u z)) ∧
      (∀ i, decoGrad (decoReducedObj F u) z i = z i * (2 - (z i) ^ 2) / (2 + (z i) ^ 2) ^ 3) := by
    intro z
    have hU := quadWitnessA_isUnit z
    have hinv_norm : ‖(quadWitnessA z)⁻¹‖ ≤ (1 / 2 : ℝ) := by
      rw [quadWitnessA_inv, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      rw [Real.norm_of_nonneg (by positivity)]
      have h2 : (2 : ℝ) ≤ 2 + (z i) ^ 2 := by linarith [sq_nonneg (z i)]
      exact (inv_anti₀ (by norm_num) h2).trans_eq (by ring)
    have hu_eq : ∀ i, u z i = z i / (2 + (z i) ^ 2) := fun i ↦ by
      simp [u, decoExactState_apply, quadWitnessA_inv, Matrix.mulVec_diagonal, div_eq_mul_inv,
        mul_comm]
    have hJ : IsUnit (decoPartialJacY R z (u z)) := by
      rw [decoPartialJacY_decoAffineResidual]; exact hU
    have hadj_eq : ∀ i, decoExactAdjoint R F z (u z) i = z i / (2 + (z i) ^ 2) ^ 2 := by
      intro i
      rw [decoExactAdjoint_def, PiLp.toLp_apply, decoPartialJacY_decoAffineResidual,
        quadWitnessA_eq_diagonal, Matrix.diagonal_transpose,
        inv_diagonal_ne_zero _ (fun k ↦ by positivity)]
      have hgradY : decoPartialGradY F z (u z) = u z := quadWitness_partialGradY z (u z)
      rw [hgradY]
      simp only [Matrix.mulVec_diagonal, hu_eq i]
      have hpos : (2 + (z i) ^ 2) ≠ 0 := by positivity
      field_simp [hpos]
    have hgrad_eq : decoGrad (decoReducedObj F u) z =
        decoInexactGrad R F z (u z) (decoExactAdjoint R F z (u z)) :=
      decoGrad_reducedObj_affine (quadWitnessA_differentiableAt z) differentiableAt_id
        (quadWitnessF_differentiableAt z (u z)) hU
    have hgrad_comp : ∀ i, decoGrad (decoReducedObj F u) z i =
        z i * (2 - (z i) ^ 2) / (2 + (z i) ^ 2) ^ 3 := by
      intro i
      rw [hgrad_eq, decoInexactGrad_apply, quadWitness_partialGradZ, quadWitness_partialJacZ,
        Matrix.diagonal_transpose, Matrix.mulVec_diagonal, PiLp.zero_apply, zero_sub,
        hu_eq i, hadj_eq i]
      have hpos : (2 + (z i) ^ 2) ≠ 0 := by positivity
      field_simp [hpos]; ring
    refine ⟨hU, hinv_norm, decoAffineResidual_decoExactState hU, hu_eq,
      decoAdjResidual_decoExactAdjoint hJ, hadj_eq, hgrad_eq, hgrad_comp⟩
  refine ⟨hall, ?_, ?_⟩
  · intro h0
    have hcomp := (hall (EuclideanSpace.single 0 1)).2.2.2.2.2.2.2 0
    change decoGrad (decoReducedObj F u) (EuclideanSpace.single 0 1) = 0 at h0
    rw [h0, PiLp.zero_apply, PiLp.single_eq_same] at hcomp
    norm_num at hcomp
  · refine decoInexactGrad_sub_grad_norm_le_on
      (U := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (M_inv := 1 / 2) (M_Rz := 3) (M_Fy := 1 / 2) (L_Fz := 0) (L_Fy := 1) (L_Rz := 2)
      (fun z _ ↦ quadWitnessA_differentiableAt z)
      (fun _ _ ↦ differentiableAt_id)
      (fun z _ ↦ quadWitnessF_differentiableAt z (u z))
      (fun z _ ↦ (hall z).1)
      (fun z _ ↦ (hall z).2.1)
      ?_ (le_refl 0) ?_ zero_le_one ?_ (by norm_num) ?_ ?_
    · intro z hz
      have hgradY : decoPartialGradY F z (u z) = u z := quadWitness_partialGradY z (u z)
      change ‖decoPartialGradY F z (u z)‖ ≤ 1 / 2
      rw [hgradY]
      have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hsub := norm_sub_decoExactState_le (b := id) (quadWitnessA_isUnit z)
        (0 : EuclideanSpace ℝ (Fin 2))
      have hres0 : ‖R z 0‖ = ‖z‖ := by simp [R, decoAffineResidual_def, Matrix.mulVec_zero]
      rw [zero_sub, norm_neg, hres0] at hsub
      exact hsub.trans
        ((mul_le_mul (hall z).2.1 hz1 (norm_nonneg _) (by norm_num)).trans_eq (by ring))
    · intro z _ y₁ y₂
      rw [quadWitness_partialGradZ, quadWitness_partialGradZ, sub_self, norm_zero, zero_mul]
    · intro z _ y₁ y₂
      rw [quadWitness_partialGradY, quadWitness_partialGradY, one_mul]
    · intro z hz y₁ y₂
      have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hdiff : decoPartialJacZ R z y₁ - decoPartialJacZ R z y₂ =
          Matrix.diagonal (fun i ↦ 2 * z i * (y₁ i - y₂ i)) := by
        rw [quadWitness_partialJacZ, quadWitness_partialJacZ]
        ext i j
        by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij]
      change ‖decoPartialJacZ R z y₁ - decoPartialJacZ R z y₂‖ ≤ 2 * ‖y₁ - y₂‖
      rw [hdiff, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have hzi : |z i| ≤ 1 := (PiLp.norm_apply_le z i).trans hz1
      have hyi : |y₁ i - y₂ i| ≤ ‖y₁ - y₂‖ := PiLp.norm_apply_le (y₁ - y₂) i
      calc ‖2 * z i * (y₁ i - y₂ i)‖ = 2 * |z i| * |y₁ i - y₂ i| := by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * 1 * ‖y₁ - y₂‖ := by gcongr
        _ = 2 * ‖y₁ - y₂‖ := by ring
    · intro z hz y hy
      have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hy1 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      change ‖decoPartialJacZ R z y‖ ≤ 3
      rw [quadWitness_partialJacZ, Matrix.l2_opNorm_diagonal,
        pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      have hzi : |z i| ≤ 1 := (PiLp.norm_apply_le z i).trans hz1
      have hyi : |y i| ≤ 1 := (PiLp.norm_apply_le y i).trans hy1
      calc ‖2 * z i * y i - 1‖ ≤ ‖2 * z i * y i‖ + ‖(1 : ℝ)‖ := norm_sub_le _ _
        _ = 2 * |z i| * |y i| + 1 := by simp [Real.norm_eq_abs]
        _ ≤ 2 * 1 * 1 + 1 := by gcongr
        _ = 3 := by norm_num

end Witnesses

end Papers.arxiv_2510_17581

end
