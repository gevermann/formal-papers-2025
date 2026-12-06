module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Humberto Gimenes Macedo and Luís Felipe Bueno, "An Inexact General Descent Method with
Applications in Differential Equation-Constrained Optimization", arXiv:2510.17581 (v1),
https://arxiv.org/abs/2510.17581. Original paper copyright (c) 2025 Humberto Gimenes Macedo
and Luís Felipe Bueno, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Euclidean Calculus Bridges and DECO Discrete Adjoint Formulation

This module bridges `EuclideanSpace ℝ (Fin m)` differential calculus to the coordinate-space
first-order adjoint sensitivity operators in `AdjointSensitivity` and formalizes Section 2
(`sections/problem_formulation.tex`) of Macedo and Bueno (*An Inexact General Descent Method
with Applications in Differential Equation-Constrained Optimization*, `arXiv:2510.17581v1`).

## Main declarations

* **Euclidean-to-coordinate calculus bridges**:
  `decoGrad`, `decoGrad_def`, `decoGrad_apply`, `hasFDerivAt_decoGrad`,
  `hasLipschitzGrad_decoGrad`, `decoJacobian`, `decoJacobian_def`, `decoJacobian_apply`,
  `decoJacobian_mulVec`, `decoPartialGradZ`, `decoPartialGradZ_def`, `decoPartialGradZ_apply`,
  `decoPartialGradY`, `decoPartialGradY_def`, `decoPartialGradY_apply`, `decoPartialJacZ`,
  `decoPartialJacZ_def`, `decoPartialJacZ_apply`, `decoPartialJacY`, `decoPartialJacY_def`,
  `decoPartialJacY_apply`.
* **Shared matrix calculus and L2-operator norm helpers**:
  `l2_opNorm_transpose`, `l2_opNorm_transpose_inv`, `norm_toLp_transpose_mulVec_le`,
  `differentiableAt_matrix_entry`, `differentiableAt_matrix_det`,
  `differentiableAt_matrix_inv`, `differentiableAt_matrix_inv_mulVec`.
* **DECO NAND/SAND formulations and discrete adjoint sensitivity**:
  `decoReducedObj`, `decoReducedObj_def`, `decoReducedObj_apply`, `decoAdjResidual`,
  `decoAdjResidual_def`, `decoAdjResidual_apply`, `decoExactAdjoint`, `decoExactAdjoint_def`,
  `decoExactAdjoint_apply`, `decoAdjResidual_decoExactAdjoint`,
  `eq_decoExactAdjoint_of_decoAdjResidual_eq_zero`, `existsUnique_decoAdjResidual_eq_zero`,
  `decoExactAdjoint_eq_neg_firstOrderAdjoint`, `decoInexactGrad`, `decoInexactGrad_def`,
  `decoInexactGrad_apply`, `decoGrad_reducedObj_eq`, `decoGrad_reducedObj_eq_exactAdjoint`,
  `decoGrad_eq_zero_of_isLocalMin`, `decoInexactGrad_eq_zero_of_isLocalMin`,
  `decoReducedObj_isMinOn_of_sand`, `deco_nand_iff_sand_of_unique`.

## Source correspondence

Corresponds to `sections/problem_formulation.tex`
(`arXiv:2510.17581v1`):

* State equation Eq. (1) (`sections/problem_formulation.tex:6-9`), SAND (`lines 12-17`), and NAND
  (`lines 28-34`):
  `decoReducedObj`, `decoReducedObj_isMinOn_of_sand`, `deco_nand_iff_sand_of_unique`.
* Adjoint equation (`sections/problem_formulation.tex:49-55`): `decoAdjResidual`,
  `decoExactAdjoint`, `decoAdjResidual_decoExactAdjoint`,
  `eq_decoExactAdjoint_of_decoAdjResidual_eq_zero`, `existsUnique_decoAdjResidual_eq_zero`,
  `decoExactAdjoint_eq_neg_firstOrderAdjoint`.
* First-order optimality condition (`sections/problem_formulation.tex:41-47`): `decoInexactGrad`,
  `decoGrad_reducedObj_eq`, `decoGrad_reducedObj_eq_exactAdjoint`,
  `decoInexactGrad_eq_zero_of_isLocalMin`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2510_17581

/-! ### 1. Euclidean-to-Coordinate Calculus Bridges -/

section EuclideanCalculus

/-- Euclidean gradient `∇ φ(z) ∈ EuclideanSpace ℝ (Fin m)` obtained by lifting
`AdjointSensitivity.coordGrad`. -/
@[expose, nolint defsWithUnderscore] def decoGrad {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (AdjointSensitivity.coordGrad (fun z' ↦ φ (WithLp.toLp 2 z')) z.ofLp)

/-- Definitional unfolding of `decoGrad`. -/
lemma decoGrad_def {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    decoGrad φ z =
      WithLp.toLp 2 (AdjointSensitivity.coordGrad (fun z' ↦ φ (WithLp.toLp 2 z')) z.ofLp) := rfl

private lemma fderiv_comp_toLp_apply {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℝ (Fin m) → F) (z : EuclideanSpace ℝ (Fin m)) (v : Fin m → ℝ) :
    fderiv ℝ (fun z' ↦ g (WithLp.toLp 2 z')) z.ofLp v = fderiv ℝ g z (WithLp.toLp 2 v) := by
  let iso : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm
  have hiso : iso z.ofLp = z := WithLp.toLp_ofLp 2 z
  have hval := DFunLike.congr_fun (iso.comp_right_fderiv (f := g) (x := z.ofLp)) v
  rw [ContinuousLinearMap.comp_apply, hiso] at hval
  exact hval

/-- Coordinate evaluation of `decoGrad`. -/
@[simp, grind =]
lemma decoGrad_apply {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    decoGrad φ z i = fderiv ℝ φ z (EuclideanSpace.single i 1) := by
  rw [decoGrad_def, PiLp.toLp_apply, AdjointSensitivity.coordGrad_apply]
  exact fderiv_comp_toLp_apply φ z (Pi.single i 1)

private lemma innerSL_decoGrad_eq_fderiv {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    innerSL ℝ (decoGrad φ z) = fderiv ℝ φ z := by
  ext v
  rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    decoGrad_def, WithLp.ofLp_toLp, dotProduct_comm,
    ← AdjointSensitivity.fderiv_eq_dotProduct_coordGrad (fun z' ↦ φ (WithLp.toLp 2 z')) z.ofLp
      v.ofLp,
    fderiv_comp_toLp_apply, WithLp.toLp_ofLp]

/-- Fréchet derivative representation of a differentiable scalar function via `decoGrad`. -/
theorem hasFDerivAt_decoGrad {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {z : EuclideanSpace ℝ (Fin m)} (hφ : DifferentiableAt ℝ φ z) :
    HasFDerivAt φ (innerSL ℝ (decoGrad φ z)) z := by
  rw [innerSL_decoGrad_eq_fderiv]
  exact hφ.hasFDerivAt

/-- `L`-smoothness bridge connecting `decoGrad` to `TauCeti.HasLipschitzGrad`. -/
theorem hasLipschitzGrad_decoGrad {m : ℕ} {L : ℝ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : 0 ≤ L) (hφ : Differentiable ℝ φ)
    (hlip : ∀ z₁ z₂, ‖decoGrad φ z₁ - decoGrad φ z₂‖ ≤ L * ‖z₁ - z₂‖) :
    TauCeti.HasLipschitzGrad L φ (decoGrad φ) :=
  ⟨hL, fun z ↦ hasFDerivAt_decoGrad (hφ z), hlip⟩

/-- Euclidean Jacobian matrix `J G(z) ∈ ℝ^{n × m}` obtained by lifting
`AdjointSensitivity.coordJacobian`. -/
@[expose, nolint defsWithUnderscore]
def decoJacobian {m n : ℕ}
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin m) ℝ :=
  AdjointSensitivity.coordJacobian (fun z' ↦ (G (WithLp.toLp 2 z')).ofLp) z.ofLp

/-- Definitional unfolding of `decoJacobian`. -/
lemma decoJacobian_def {m n : ℕ}
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) :
    decoJacobian G z =
      AdjointSensitivity.coordJacobian (fun z' ↦ (G (WithLp.toLp 2 z')).ofLp) z.ofLp := rfl

/-- Entrywise evaluation of `decoJacobian`. -/
@[simp, grind =]
lemma decoJacobian_apply {m n : ℕ}
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) (i : Fin n) (j : Fin m) :
    decoJacobian G z i j = fderiv ℝ (fun z' ↦ G z' i) z (EuclideanSpace.single j 1) := by
  rw [decoJacobian_def, AdjointSensitivity.coordJacobian_apply]
  exact fderiv_comp_toLp_apply (fun z' ↦ G z' i) z (Pi.single j 1)

/-- For a differentiable map `G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)`,
multiplying `decoJacobian G z` by `v.ofLp` yields `fderiv ℝ G z v`. -/
theorem decoJacobian_mulVec {m n : ℕ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin m)} (hG : DifferentiableAt ℝ G z)
    (v : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (decoJacobian G z *ᵥ v.ofLp) = fderiv ℝ G z v := by
  let isoM : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm
  let isoN : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hcoord : DifferentiableAt ℝ (fun z' ↦ (G (WithLp.toLp 2 z')).ofLp) z.ofLp := by
    change DifferentiableAt ℝ (isoN ∘ (G ∘ isoM)) z.ofLp
    exact isoN.comp_differentiableAt_iff.mpr
      (isoM.comp_right_differentiableAt_iff.mpr (by simpa [isoM] using hG))
  have hm := AdjointSensitivity.coordJacobian_mulVec hcoord v.ofLp
  rw [← decoJacobian_def] at hm
  have hf : fderiv ℝ (fun z' ↦ (G (WithLp.toLp 2 z')).ofLp) z.ofLp v.ofLp =
      (fderiv ℝ G z v).ofLp := by
    change fderiv ℝ (isoN ∘ (G ∘ isoM)) z.ofLp v.ofLp = _
    rw [isoN.comp_fderiv, isoM.comp_right_fderiv]
    rfl
  rw [hm, hf, WithLp.toLp_ofLp]

/-- Control partial gradient `∇_z F(z, y) ∈ EuclideanSpace ℝ (Fin m)` in `(z, y)` order,
bridging `AdjointSensitivity.partialGradU`. -/
@[expose, nolint defsWithUnderscore]
def decoPartialGradZ {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2
    (AdjointSensitivity.partialGradU
      (fun y' z' ↦ F (WithLp.toLp 2 z') (WithLp.toLp 2 y')) y.ofLp z.ofLp)

/-- Definitional unfolding of `decoPartialGradZ`. -/
lemma decoPartialGradZ_def {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    decoPartialGradZ F z y =
      WithLp.toLp 2
        (AdjointSensitivity.partialGradU
          (fun y' z' ↦ F (WithLp.toLp 2 z') (WithLp.toLp 2 y')) y.ofLp z.ofLp) := rfl

/-- Componentwise evaluation of `decoPartialGradZ`. -/
@[simp, grind =]
lemma decoPartialGradZ_apply {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    decoPartialGradZ F z y j = fderiv ℝ (fun z' ↦ F z' y) z (EuclideanSpace.single j 1) := by
  rw [decoPartialGradZ_def, PiLp.toLp_apply, AdjointSensitivity.partialGradU_apply]
  exact fderiv_comp_toLp_apply (fun z' ↦ F z' y) z (Pi.single j 1)

/-- State partial gradient `∇_y F(z, y) ∈ EuclideanSpace ℝ (Fin n)` in `(z, y)` order,
bridging `AdjointSensitivity.partialGradX`. -/
@[expose, nolint defsWithUnderscore]
def decoPartialGradY {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2
    (AdjointSensitivity.partialGradX
      (fun y' z' ↦ F (WithLp.toLp 2 z') (WithLp.toLp 2 y')) y.ofLp z.ofLp)

/-- Definitional unfolding of `decoPartialGradY`. -/
lemma decoPartialGradY_def {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    decoPartialGradY F z y =
      WithLp.toLp 2
        (AdjointSensitivity.partialGradX
          (fun y' z' ↦ F (WithLp.toLp 2 z') (WithLp.toLp 2 y')) y.ofLp z.ofLp) := rfl

/-- Componentwise evaluation of `decoPartialGradY`. -/
@[simp, grind =]
lemma decoPartialGradY_apply {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    decoPartialGradY F z y i = fderiv ℝ (fun y' ↦ F z y') y (EuclideanSpace.single i 1) := by
  rw [decoPartialGradY_def, PiLp.toLp_apply, AdjointSensitivity.partialGradX_apply]
  exact fderiv_comp_toLp_apply (fun y' ↦ F z y') y (Pi.single i 1)

/-- Control partial Jacobian `∂R/∂z(z, y) ∈ ℝ^{n × m}` in `(z, y)` order, bridging
`AdjointSensitivity.partialJacU`. -/
@[expose, nolint defsWithUnderscore]
def decoPartialJacZ {m n : ℕ}
    (R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin m) ℝ :=
  AdjointSensitivity.partialJacU
    (fun y' z' ↦ (R (WithLp.toLp 2 z') (WithLp.toLp 2 y')).ofLp) y.ofLp z.ofLp

/-- Definitional unfolding of `decoPartialJacZ`. -/
lemma decoPartialJacZ_def {m n : ℕ}
    (R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    decoPartialJacZ R z y =
      AdjointSensitivity.partialJacU
        (fun y' z' ↦ (R (WithLp.toLp 2 z') (WithLp.toLp 2 y')).ofLp) y.ofLp z.ofLp := rfl

/-- Entrywise evaluation of `decoPartialJacZ`. -/
@[simp, grind =]
lemma decoPartialJacZ_apply {m n : ℕ}
    (R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (j : Fin m) :
    decoPartialJacZ R z y i j = fderiv ℝ (fun z' ↦ R z' y i) z (EuclideanSpace.single j 1) := by
  rw [decoPartialJacZ_def, AdjointSensitivity.partialJacU_apply]
  exact fderiv_comp_toLp_apply (fun z' ↦ R z' y i) z (Pi.single j 1)

/-- State partial Jacobian `∂R/∂y(z, y) ∈ ℝ^{n × n}` in `(z, y)` order, bridging
`AdjointSensitivity.partialJacX`. -/
@[expose, nolint defsWithUnderscore]
def decoPartialJacY {m n : ℕ}
    (R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  AdjointSensitivity.partialJacX
    (fun y' z' ↦ (R (WithLp.toLp 2 z') (WithLp.toLp 2 y')).ofLp) y.ofLp z.ofLp

/-- Definitional unfolding of `decoPartialJacY`. -/
lemma decoPartialJacY_def {m n : ℕ}
    (R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    decoPartialJacY R z y =
      AdjointSensitivity.partialJacX
        (fun y' z' ↦ (R (WithLp.toLp 2 z') (WithLp.toLp 2 y')).ofLp) y.ofLp z.ofLp := rfl

/-- Entrywise evaluation of `decoPartialJacY`. -/
@[simp, grind =]
lemma decoPartialJacY_apply {m n : ℕ}
    (R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    decoPartialJacY R z y i j = fderiv ℝ (fun y' ↦ R z y' i) y (EuclideanSpace.single j 1) := by
  rw [decoPartialJacY_def, AdjointSensitivity.partialJacX_apply]
  exact fderiv_comp_toLp_apply (fun y' ↦ R z y' i) y (Pi.single j 1)

end EuclideanCalculus

/-! ### 2. Shared Matrix Calculus and L2-Operator Norm Helpers -/

section MatrixCalculus

private def matrixEntryLE (n : ℕ) : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Fin n → Fin n → ℝ) where
  toFun M i j := M i j
  invFun f := Matrix.of f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def matrixEntryCLE (n : ℕ) : Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] (Fin n → Fin n → ℝ) :=
  let fwd : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → Fin n → ℝ) :=
    (matrixEntryLE n).toLinearMap.mkContinuous 1 fun M ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg M)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg M)]
      intro j
      have hvec := M.l2_opNorm_mulVec (EuclideanSpace.single j (1 : ℝ))
      have hj : ‖EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 := by simp
      have hij : ‖(WithLp.toLp 2 (M *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp)) i‖ ≤
          ‖WithLp.toLp 2 (M *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp)‖ :=
        PiLp.norm_apply_le _ i
      have hent : (WithLp.toLp 2 (M *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp)) i = M i j := by
        simp [Matrix.mulVec, dotProduct]
      change ‖M i j‖ ≤ ‖M‖
      rw [← hent]
      exact hij.trans (hvec.trans (mul_le_of_le_one_right (norm_nonneg M) hj))
  { matrixEntryLE n with
    continuous_toFun := fwd.continuous
    continuous_invFun := (matrixEntryLE n).symm.toLinearMap.continuous_of_finiteDimensional }

/-- Entrywise Euclidean L2-operator norm invariance under real matrix transposition. -/
theorem l2_opNorm_transpose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

/-- Inverse matrix L2-operator norm invariance under transposition. -/
theorem l2_opNorm_transpose_inv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖(Mᵀ)⁻¹‖ = ‖M⁻¹‖ := by
  rw [← Matrix.transpose_nonsing_inv, l2_opNorm_transpose]

/-- Operator-norm bound for transpose matrix-vector multiplication in `EuclideanSpace`. -/
theorem norm_toLp_transpose_mulVec_le {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (Mᵀ *ᵥ v.ofLp)‖ ≤ ‖M‖ * ‖v‖ := by
  have h := Mᵀ.l2_opNorm_mulVec v
  change ‖WithLp.toLp 2 (Mᵀ *ᵥ v.ofLp)‖ ≤ ‖Mᵀ‖ * ‖v‖ at h
  rwa [l2_opNorm_transpose] at h

/-- Entrywise Fréchet differentiability extracted from `Matrix (Fin n) (Fin n) ℝ`
differentiability under `Matrix.Norms.L2Operator`. -/
theorem differentiableAt_matrix_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {A : E → Matrix (Fin n) (Fin n) ℝ} {z : E} (hA : DifferentiableAt ℝ A z)
    (i j : Fin n) :
    DifferentiableAt ℝ (fun z' ↦ A z' i j) z := by
  have hpi := (matrixEntryCLE n).comp_differentiableAt_iff.mpr hA
  exact (differentiableAt_pi.mp ((differentiableAt_pi.mp hpi) i)) j

private lemma differentiableAt_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  exact (HasFDerivAt.finsetProd (g' := fun i ↦ fderiv ℝ (f i) x)
    fun i hi ↦ (hf i hi).hasFDerivAt).differentiableAt

/-- Fréchet differentiability of `Matrix.det` for entrywise differentiable matrix families. -/
theorem differentiableAt_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] [DecidableEq n] (A : E → Matrix n n ℝ) (x : E)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x) :
    DifferentiableAt ℝ (fun y ↦ (A y).det) x := by
  simp_rw [Matrix.det_apply']
  refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
  exact (differentiableAt_finset_prod Finset.univ (fun i y ↦ A y (σ i) i) x
    fun i _ ↦ hA (σ i) i).const_mul _

private lemma differentiableAt_matrix_adjugate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : Type*} [Fintype n] [DecidableEq n]
    (A : E → Matrix n n ℝ) (x : E)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x) (i j : n) :
    DifferentiableAt ℝ (fun y ↦ (A y).adjugate i j) x := by
  simp_rw [Matrix.adjugate_apply]
  refine differentiableAt_matrix_det (fun y ↦ (A y).updateRow j (Pi.single i 1)) x fun r s ↦ ?_
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne hr]
    exact hA r s

/-- Fréchet differentiability of matrix inversion `z' ↦ (A z')⁻¹` at an invertible point `A z`
under `Matrix.Norms.L2Operator`, proved via Cramer's formula. -/
theorem differentiableAt_matrix_inv {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    {z : EuclideanSpace ℝ (Fin m)} (hA : DifferentiableAt ℝ A z) (hU : IsUnit (A z)) :
    DifferentiableAt ℝ (fun z' ↦ (A z')⁻¹) z := by
  classical
  have hentry := differentiableAt_matrix_entry hA
  have hdet := differentiableAt_matrix_det A z hentry
  have hdet_ne : (A z).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have hdet_inv : DifferentiableAt ℝ (fun z' ↦ (A z').det⁻¹) z :=
    ((hasFDerivAt_inv hdet_ne).comp z hdet.hasFDerivAt).differentiableAt
  refine (matrixEntryCLE n).comp_differentiableAt_iff.mp ?_
  rw [differentiableAt_pi]; intro i; rw [differentiableAt_pi]; intro j
  have hinv_eq : (fun x ↦ (matrixEntryCLE n ∘ fun z' ↦ (A z')⁻¹) x i j) =
      fun z' ↦ (A z').det⁻¹ * (A z').adjugate i j := by
    ext z'
    change (A z')⁻¹ i j = (A z').det⁻¹ * (A z').adjugate i j
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact hdet_inv.mul (differentiableAt_matrix_adjugate A z hentry i j)

/-- Fréchet differentiability of `y ↦ (A y)⁻¹ *ᵥ b y` at any point where `A` and `b` are
entrywise differentiable and `A x` is invertible. -/
theorem differentiableAt_matrix_inv_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : E → Matrix n n ℝ) (b : E → (n → ℝ)) (x : E)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x)
    (hb : ∀ i, DifferentiableAt ℝ (fun y ↦ b y i) x)
    (hu : IsUnit (A x)) :
    DifferentiableAt ℝ (fun y ↦ (A y)⁻¹ *ᵥ b y) x := by
  rw [differentiableAt_pi]
  intro i
  have hdet_ne : (A x).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hinv_diff : DifferentiableAt ℝ (fun y ↦ ((A y).det)⁻¹) x :=
    (differentiableAt_matrix_det A x hA).inv hdet_ne
  have heq : (fun y ↦ ((A y)⁻¹ *ᵥ b y) i) =
      fun y ↦ ∑ j : n, (((A y).det)⁻¹ * (A y).adjugate i j) * b y j := by
    ext y
    simp [Matrix.mulVec, dotProduct, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact DifferentiableAt.fun_sum fun j _ ↦
    (hinv_diff.mul (differentiableAt_matrix_adjugate A x hA i j)).mul (hb j)

end MatrixCalculus

/-! ### 3. DECO Formulations and Discrete Adjoint Method -/

section DiscreteAdjoint

/-- Reduced-space NAND objective `F̃(z) = F(z, u(z))`. -/
@[expose, nolint defsWithUnderscore]
def decoReducedObj {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) : ℝ := F z (u z)

/-- Definitional unfolding of `decoReducedObj`. -/
lemma decoReducedObj_def {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    decoReducedObj F u = fun z ↦ F z (u z) := rfl

/-- Evaluation of `decoReducedObj`. -/
@[simp]
lemma decoReducedObj_apply {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) : decoReducedObj F u z = F z (u z) := rfl

/-- Adjoint residual `R_ψ(ψ; z, y) = (∂R/∂y(z, y))ᵀ ψ - ∇_y F(z, y)`. -/
@[expose, nolint defsWithUnderscore]
def decoAdjResidual {m n : ℕ}
    (R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((decoPartialJacY R z y)ᵀ *ᵥ ψ.ofLp) - decoPartialGradY F z y

/-- Definitional unfolding of `decoAdjResidual`. -/
lemma decoAdjResidual_def {m n : ℕ}
    (R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    decoAdjResidual R F ψ z y =
      WithLp.toLp 2 ((decoPartialJacY R z y)ᵀ *ᵥ ψ.ofLp) - decoPartialGradY F z y := rfl

/-- Coordinate evaluation of `decoAdjResidual`. -/
@[simp]
lemma decoAdjResidual_apply {m n : ℕ}
    (R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    decoAdjResidual R F ψ z y i =
      ((decoPartialJacY R z y)ᵀ *ᵥ ψ.ofLp) i - decoPartialGradY F z y i := rfl

/-- Exact discrete adjoint `ψ = ((∂R/∂y(z, y))ᵀ)⁻¹ ∇_y F(z, y)`. -/
@[expose, nolint defsWithUnderscore]
def decoExactAdjoint {m n : ℕ}
    (R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (((decoPartialJacY R z y)ᵀ)⁻¹ *ᵥ (decoPartialGradY F z y).ofLp)

/-- Definitional unfolding of `decoExactAdjoint`. -/
lemma decoExactAdjoint_def {m n : ℕ}
    (R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    decoExactAdjoint R F z y =
      WithLp.toLp 2 (((decoPartialJacY R z y)ᵀ)⁻¹ *ᵥ (decoPartialGradY F z y).ofLp) := rfl

/-- Coordinate evaluation of `decoExactAdjoint`. -/
@[simp]
lemma decoExactAdjoint_apply {m n : ℕ}
    (R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    decoExactAdjoint R F z y i =
      (((decoPartialJacY R z y)ᵀ)⁻¹ *ᵥ (decoPartialGradY F z y).ofLp) i := rfl

/-- `decoExactAdjoint` makes the adjoint residual vanish when `∂R/∂y` is invertible. -/
theorem decoAdjResidual_decoExactAdjoint {m n : ℕ}
    {R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hJ : IsUnit (decoPartialJacY R z y)) :
    decoAdjResidual R F (decoExactAdjoint R F z y) z y = 0 := by
  have hdet : IsUnit ((decoPartialJacY R z y)ᵀ).det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hJ
  rw [decoAdjResidual_def, decoExactAdjoint_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, WithLp.toLp_ofLp, sub_self]

/-- Any solution of the adjoint equation `R_ψ(ψ; z, y) = 0` equals `decoExactAdjoint` when
`∂R/∂y` is invertible. -/
theorem eq_decoExactAdjoint_of_decoAdjResidual_eq_zero {m n : ℕ}
    {R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hJ : IsUnit (decoPartialJacY R z y)) (hψ : decoAdjResidual R F ψ z y = 0) :
    ψ = decoExactAdjoint R F z y := by
  have hdet : IsUnit ((decoPartialJacY R z y)ᵀ).det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hJ
  have hmul : (decoPartialJacY R z y)ᵀ *ᵥ ψ.ofLp = (decoPartialGradY F z y).ofLp :=
    congrArg WithLp.ofLp (sub_eq_zero.mp hψ)
  apply WithLp.ofLp_injective 2
  rw [decoExactAdjoint_def, WithLp.ofLp_toLp, ← hmul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Unique solvability of the adjoint equation `R_ψ(ψ; z, y) = 0` for invertible `∂R/∂y`. -/
theorem existsUnique_decoAdjResidual_eq_zero {m n : ℕ}
    {R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hJ : IsUnit (decoPartialJacY R z y)) :
    ∃! ψ : EuclideanSpace ℝ (Fin n), decoAdjResidual R F ψ z y = 0 :=
  ⟨decoExactAdjoint R F z y, decoAdjResidual_decoExactAdjoint hJ,
    fun _ hψ ↦ eq_decoExactAdjoint_of_decoAdjResidual_eq_zero hJ hψ⟩

/-- Sign bridge between `decoExactAdjoint` and `AdjointSensitivity.firstOrderAdjoint`. -/
theorem decoExactAdjoint_eq_neg_firstOrderAdjoint {m n : ℕ}
    (R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    decoExactAdjoint R F z y =
      -WithLp.toLp 2
        (AdjointSensitivity.firstOrderAdjoint
          (fun y' z' ↦ F (WithLp.toLp 2 z') (WithLp.toLp 2 y'))
          (fun y' z' ↦ (R (WithLp.toLp 2 z') (WithLp.toLp 2 y')).ofLp)
          y.ofLp z.ofLp) := by
  apply WithLp.ofLp_injective 2
  rw [decoExactAdjoint_def, WithLp.ofLp_neg, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    AdjointSensitivity.firstOrderAdjoint_def, Matrix.neg_mulVec, neg_neg]
  rfl

/-- Adjoint-based gradient evaluation `∇_z F(z, y) - (∂R/∂z(z, y))ᵀ ψ` at state `y` and
adjoint multiplier `ψ`. -/
@[expose, nolint defsWithUnderscore]
def decoInexactGrad {m n : ℕ}
    (R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (y ψ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  decoPartialGradZ F z y - WithLp.toLp 2 ((decoPartialJacZ R z y)ᵀ *ᵥ ψ.ofLp)

/-- Definitional unfolding of `decoInexactGrad`. -/
lemma decoInexactGrad_def {m n : ℕ}
    (R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (y ψ : EuclideanSpace ℝ (Fin n)) :
    decoInexactGrad R F z y ψ =
      decoPartialGradZ F z y - WithLp.toLp 2 ((decoPartialJacZ R z y)ᵀ *ᵥ ψ.ofLp) := rfl

/-- Coordinate evaluation of `decoInexactGrad`. -/
@[simp]
lemma decoInexactGrad_apply {m n : ℕ}
    (R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (y ψ : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    decoInexactGrad R F z y ψ j =
      decoPartialGradZ F z y j - ((decoPartialJacZ R z y)ᵀ *ᵥ ψ.ofLp) j := rfl

/-- **Reduced-Space Adjoint Gradient Identity**: along a differentiable state branch `u` solving
`R(z', u(z')) = 0` near `z`, any adjoint multiplier `ψ` solving `decoAdjResidual R F ψ z (u z) = 0`
yields `decoGrad (decoReducedObj F u) z = decoInexactGrad R F z (u z) ψ`. -/
theorem decoGrad_reducedObj_eq {m n : ℕ}
    {R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin m)} {ψ : EuclideanSpace ℝ (Fin n)}
    (hR_ev : ∀ᶠ z' in 𝓝 z, R z' (u z') = 0)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (z, u z))
    (hR : DifferentiableAt ℝ (Function.uncurry R) (z, u z))
    (hu : DifferentiableAt ℝ u z)
    (hψ : decoAdjResidual R F ψ z (u z) = 0) :
    decoGrad (decoReducedObj F u) z = decoInexactGrad R F z (u z) ψ := by
  let isoM : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm
  let isoN : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ :=
    fun y' z' ↦ F (WithLp.toLp 2 z') (WithLp.toLp 2 y')
  let g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) :=
    fun y' z' ↦ (R (WithLp.toLp 2 z') (WithLp.toLp 2 y')).ofLp
  let xMap : (Fin m → ℝ) → (Fin n → ℝ) := fun z' ↦ (u (WithLp.toLp 2 z')).ofLp
  have hxMap_z : xMap z.ofLp = (u z).ofLp := by simp [xMap]
  have hg_ev : ∀ᶠ z' in 𝓝 z.ofLp, g (xMap z') z' = 0 := by
    have htend : Tendsto isoM (𝓝 z.ofLp) (𝓝 z) := by
      have hiso : isoM z.ofLp = z := WithLp.toLp_ofLp 2 z
      rw [← hiso]; exact isoM.continuous.continuousAt.tendsto
    filter_upwards [hR_ev.filter_mono htend] with z' hz'
    change (R (isoM z') (u (isoM z'))).ofLp = 0; rw [hz']; rfl
  have hswap : DifferentiableAt ℝ
      (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ (WithLp.toLp 2 p.2, WithLp.toLp 2 p.1))
      (xMap z.ofLp, z.ofLp) :=
    (isoM.toContinuousLinearMap.comp (.snd ℝ (Fin n → ℝ) (Fin m → ℝ))).differentiableAt.prodMk
      (isoN.symm.toContinuousLinearMap.comp
        (.fst ℝ (Fin n → ℝ) (Fin m → ℝ))).differentiableAt
  have hF' : DifferentiableAt ℝ (Function.uncurry F) (WithLp.toLp 2 z.ofLp,
      WithLp.toLp 2 (xMap z.ofLp)) := by simpa [hxMap_z] using hF
  have hR' : DifferentiableAt ℝ (Function.uncurry R) (WithLp.toLp 2 z.ofLp,
      WithLp.toLp 2 (xMap z.ofLp)) := by simpa [hxMap_z] using hR
  have hc : DifferentiableAt ℝ (Function.uncurry c) (xMap z.ofLp, z.ofLp) := by
    change DifferentiableAt ℝ
      (Function.uncurry F ∘ fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        (WithLp.toLp 2 p.2, WithLp.toLp 2 p.1)) (xMap z.ofLp, z.ofLp)
    exact DifferentiableAt.comp (xMap z.ofLp, z.ofLp) hF' hswap
  have hg : DifferentiableAt ℝ (Function.uncurry g) (xMap z.ofLp, z.ofLp) := by
    change DifferentiableAt ℝ
      (isoN ∘ (Function.uncurry R ∘ fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        (WithLp.toLp 2 p.2, WithLp.toLp 2 p.1))) (xMap z.ofLp, z.ofLp)
    exact isoN.comp_differentiableAt_iff.mpr
      (DifferentiableAt.comp (xMap z.ofLp, z.ofLp) hR' hswap)
  have hx : DifferentiableAt ℝ xMap z.ofLp := by
    change DifferentiableAt ℝ (isoN ∘ u ∘ isoM) z.ofLp
    exact isoN.comp_differentiableAt_iff.mpr
      (isoM.comp_right_differentiableAt_iff.mpr (by simpa [isoM] using hu))
  have hlam : AdjointSensitivity.IsFirstOrderAdjoint c g (xMap z.ofLp) z.ofLp (-ψ.ofLp) := by
    rw [AdjointSensitivity.isFirstOrderAdjoint_iff, Matrix.mulVec_neg]
    have hmul : (decoPartialJacY R z (u z))ᵀ *ᵥ ψ.ofLp = (decoPartialGradY F z (u z)).ofLp :=
      congrArg WithLp.ofLp (sub_eq_zero.mp hψ)
    rw [decoPartialJacY_def, decoPartialGradY_def, WithLp.ofLp_toLp, ← hxMap_z] at hmul
    exact neg_inj.mpr hmul
  have hadj := AdjointSensitivity.coordGrad_reduced_of_isFirstOrderAdjoint hg_ev hc hg hx hlam
  apply WithLp.ofLp_injective 2
  rw [decoGrad_def, decoInexactGrad_def, WithLp.ofLp_sub, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  have hcomp : (fun z' ↦ c (xMap z') z') = fun z' ↦ decoReducedObj F u (WithLp.toLp 2 z') := rfl
  rw [hcomp] at hadj
  rw [hadj, decoPartialGradZ_def, decoPartialJacZ_def, hxMap_z, WithLp.ofLp_toLp,
    Matrix.mulVec_neg, sub_eq_add_neg]

/-- Exact-adjoint specialization of `decoGrad_reducedObj_eq`. -/
theorem decoGrad_reducedObj_eq_exactAdjoint {m n : ℕ}
    {R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin m)}
    (hR_ev : ∀ᶠ z' in 𝓝 z, R z' (u z') = 0)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (z, u z))
    (hR : DifferentiableAt ℝ (Function.uncurry R) (z, u z))
    (hu : DifferentiableAt ℝ u z)
    (hJ : IsUnit (decoPartialJacY R z (u z))) :
    decoGrad (decoReducedObj F u) z =
      decoInexactGrad R F z (u z) (decoExactAdjoint R F z (u z)) :=
  decoGrad_reducedObj_eq hR_ev hF hR hu (decoAdjResidual_decoExactAdjoint hJ)

/-- First-order Fermat stationarity for `decoGrad`: at any local minimizer `z`, `decoGrad φ z = 0`
(in fact `fderiv ℝ φ z = 0`). -/
theorem decoGrad_eq_zero_of_isLocalMin {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {z : EuclideanSpace ℝ (Fin m)} (hmin : IsLocalMin φ z) :
    decoGrad φ z = 0 := by
  have hf0 : fderiv ℝ φ z = 0 := hmin.fderiv_eq_zero
  rw [← innerSL_decoGrad_eq_fderiv φ z] at hf0
  have h0 : ⟪decoGrad φ z, decoGrad φ z⟫_ℝ = 0 := by
    have hval := ContinuousLinearMap.ext_iff.mp hf0 (decoGrad φ z)
    simpa [innerSL_apply_apply] using hval
  exact inner_self_eq_zero.mp h0

/-- **NAND First-Order Optimality Condition**: at any local minimizer `z` of the reduced
objective `decoReducedObj F u`, every adjoint solution `ψ` satisfies
`decoInexactGrad R F z (u z) ψ = 0`. -/
theorem decoInexactGrad_eq_zero_of_isLocalMin {m n : ℕ}
    {R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin m)} {ψ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsLocalMin (decoReducedObj F u) z)
    (hR_ev : ∀ᶠ z' in 𝓝 z, R z' (u z') = 0)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (z, u z))
    (hR : DifferentiableAt ℝ (Function.uncurry R) (z, u z))
    (hu : DifferentiableAt ℝ u z)
    (hψ : decoAdjResidual R F ψ z (u z) = 0) :
    decoInexactGrad R F z (u z) ψ = 0 := by
  rw [← decoGrad_reducedObj_eq hR_ev hF hR hu hψ]
  exact decoGrad_eq_zero_of_isLocalMin hmin

/-- Any constrained global minimizer `(zStar, u zStar)` of the SAND formulation along a global state
map `u` satisfying `R z' (u z') = 0` gives a global minimizer `zStar` of the NAND formulation. -/
theorem decoReducedObj_isMinOn_of_sand {m n : ℕ}
    {R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ z', R z' (u z') = 0) {zStar : EuclideanSpace ℝ (Fin m)}
    (hsand : ∀ z' y', R z' y' = 0 → F zStar (u zStar) ≤ F z' y') :
    IsMinOn (decoReducedObj F u) Set.univ zStar :=
  fun z' _ ↦ hsand z' (u z') (hu z')

/-- When `u` uniquely characterizes the feasible manifold `R(z, y) = 0`, global minimization in
NAND is equivalent to constrained global minimization in SAND. -/
theorem deco_nand_iff_sand_of_unique {m n : ℕ}
    {R : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (huniq : ∀ z' y', R z' y' = 0 ↔ y' = u z') (zStar : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (decoReducedObj F u) Set.univ zStar ↔
      (R zStar (u zStar) = 0 ∧ ∀ z' y', R z' y' = 0 → F zStar (u zStar) ≤ F z' y') := by
  constructor
  · intro hmin
    refine ⟨(huniq zStar (u zStar)).mpr rfl, fun z' y' hR ↦ ?_⟩
    rw [(huniq z' y').mp hR]
    exact hmin (Set.mem_univ z')
  · intro ⟨_, hsand⟩
    exact decoReducedObj_isMinOn_of_sand (fun z' ↦ (huniq z' (u z')).mpr rfl) hsand

end DiscreteAdjoint

end Papers.arxiv_2510_17581

end
