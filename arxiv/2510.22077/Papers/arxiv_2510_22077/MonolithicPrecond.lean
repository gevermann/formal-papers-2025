module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangan Li, Yashar Mehmani, "Preconditioning
   and Reduced-Order Modeling of Navier-Stokes Equations in Complex Porous Microstructures",
   arXiv:2510.22077, https://arxiv.org/abs/2510.22077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSchwarz
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.RestrictedSchwarz
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Saddle-Point, Monolithic Two-Level, and Dual-Primary Preconditioners

Formalizes the saddle-point block-triangular preconditioner (including exact Schur-complement
two-step GMRES convergence and a one-step counterexample), the scaled-BFBt Schur approximation,
the multiplicative two-level monolithic preconditioner, the multi-stage local smoother, the
error-propagation matrix factorization, and the dual-primary additive-Schwarz smoother from
`arXiv:2510.22077`.

## Main declarations

- **Saddle-point block-triangular preconditioning**: `saddlePointMatrix`, `blockTriPrecond`,
  `blockTriPrecondInv`, `blockTriPrecond_mul_inv`, `saddlePointMatrix_mul_blockTriPrecondInv_schur`,
  `sq_saddlePointMatrix_mul_blockTriPrecondInv_sub_one`,
  `norm_linearResidual_blockTriPrecond_gmresIterate_two_eq_zero`,
  `exists_blockTriPrecond_gmresIterate_one_ne_zero`, `scaledBFBtInv`,
  `scaledBFBtInv_eq_schur_inv_of_eq_diagPart`.
- **Two-level monolithic preconditioner & multi-stage smoother**: `multiplicativePrecondInv`,
  `errorPropMatrix`, `residualPropMatrix`, `errorPropMatrix_multiplicativePrecondInv`,
  `residualPropMatrix_multiplicativePrecondInv`, `multiStageSmootherInv`,
  `errorPropMatrix_multiStageSmootherInv`, `residualPropMatrix_multiStageSmootherInv`.
- **Dual-primary additive-Schwarz smoother**: `galerkinAdditiveSchwarzInv`,
  `dualPrimarySmootherInv`, `errorPropMatrix_dualPrimarySmootherInv`,
  `errorPropMatrix_monolithic_dualPrimary`, `errorPropMatrix_monolithic_dualPrimary_stages`,
  `galerkinAdditiveSchwarzInv_mul_of_pairwiseDisjoint`.

## Source correspondence

- `1_Introduction.tex`:
  - `\label{eq:Ax=b}`: `saddlePointMatrix`.
  - `\label{eq:MB}` (line 60): `blockTriPrecond`, `blockTriPrecondInv`,
    `saddlePointMatrix_mul_blockTriPrecondInv_schur`,
    `norm_linearResidual_blockTriPrecond_gmresIterate_two_eq_zero`,
    `exists_blockTriPrecond_gmresIterate_one_ne_zero`.
  - `\label{eq:BFBt_scaled}`: `scaledBFBtInv`.
- `3_MultiPrecon.tex`:
  - `\label{eq:mono_struct_a}`, `\label{eq:mono_struct_b}`: `multiplicativePrecondInv`,
    `multiStageSmootherInv`, `errorPropMatrix_multiStageSmootherInv`,
    `errorPropMatrix_monolithic_dualPrimary_stages`.
  - `\label{eq:Mdp}`, `\label{eq:Mp_Md}`: `galerkinAdditiveSchwarzInv`,
    `dualPrimarySmootherInv`, `errorPropMatrix_dualPrimarySmootherInv`,
    `errorPropMatrix_monolithic_dualPrimary`.
- `5a_PrecSteady.tex`:
  - `\label{eq:err_prop}`: `errorPropMatrix`, `errorPropMatrix_multiplicativePrecondInv`.

## Formalization notes

- `1_Introduction.tex:60`: For the exact Schur complement `X = -(G * F⁻¹ * Gᵀ)`, the
  right-preconditioned operator `Â * M_B⁻¹` equals `[[I, 0], [G * F⁻¹, I]]`, which satisfies
  `(Â * M_B⁻¹ - I)^2 = 0` but is not the identity whenever `G ≠ 0`. Consequently,
  right-preconditioned GMRES converges in at most two iterations rather than one
  (`norm_linearResidual_blockTriPrecond_gmresIterate_two_eq_zero` and counterexample
  `exists_blockTriPrecond_gmresIterate_one_ne_zero`). See `Papers/arxiv-2510.22077/README.md`.
-/

public section

namespace Papers.arxiv_2510_22077

open Matrix
open scoped Polynomial

private lemma matrix_isUnit_of_mul_eq_one {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] {A B : Matrix I I R} (h : A * B = 1) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, h, Matrix.det_one]⟩)

/-! ### 1. Saddle-Point Systems and Block-Triangular Preconditioning -/

section SaddlePointBlockPrecond

variable {U P R : Type*}

/-- The linearized Navier–Stokes / Stokes saddle-point matrix
`[[F, Gᵀ], [G, 0]]` on velocity unknowns `U` and pressure unknowns `P`. -/
def saddlePointMatrix [Zero R] (F : Matrix U U R) (G : Matrix P U R) :
    Matrix (U ⊕ P) (U ⊕ P) R :=
  Matrix.fromBlocks F Gᵀ G 0

/-- Definitional expansion of `saddlePointMatrix`. -/
theorem saddlePointMatrix_def [Zero R] (F : Matrix U U R) (G : Matrix P U R) :
    saddlePointMatrix F G = Matrix.fromBlocks F Gᵀ G 0 := by rfl

@[simp] theorem saddlePointMatrix_toBlocks₁₁ [Zero R] (F : Matrix U U R) (G : Matrix P U R) :
    (saddlePointMatrix F G).toBlocks₁₁ = F := by rfl

@[simp] theorem saddlePointMatrix_toBlocks₁₂ [Zero R] (F : Matrix U U R) (G : Matrix P U R) :
    (saddlePointMatrix F G).toBlocks₁₂ = Gᵀ := by rfl

@[simp] theorem saddlePointMatrix_toBlocks₂₁ [Zero R] (F : Matrix U U R) (G : Matrix P U R) :
    (saddlePointMatrix F G).toBlocks₂₁ = G := by rfl

@[simp] theorem saddlePointMatrix_toBlocks₂₂ [Zero R] (F : Matrix U U R) (G : Matrix P U R) :
    (saddlePointMatrix F G).toBlocks₂₂ = 0 := by rfl

/-- The saddle-point matrix is symmetric whenever the velocity block `F` is symmetric. -/
theorem isSymm_saddlePointMatrix [Zero R] {F : Matrix U U R} (hF : F.IsSymm)
    (G : Matrix P U R) : (saddlePointMatrix F G).IsSymm := by
  rw [IsSymm, saddlePointMatrix_def, fromBlocks_transpose, hF.eq, transpose_transpose,
    transpose_zero]

/-- Upper block-triangular saddle-point preconditioner `M_B = [[F, Gᵀ], [0, X]]`. -/
def blockTriPrecond [Zero R] (F : Matrix U U R) (G : Matrix P U R) (X : Matrix P P R) :
    Matrix (U ⊕ P) (U ⊕ P) R :=
  Matrix.fromBlocks F Gᵀ 0 X

/-- Definitional expansion of `blockTriPrecond`. -/
theorem blockTriPrecond_def [Zero R] (F : Matrix U U R) (G : Matrix P U R) (X : Matrix P P R) :
    blockTriPrecond F G X = Matrix.fromBlocks F Gᵀ 0 X := by rfl

/-- Explicit inverse formula `M_B⁻¹ = [[F⁻¹, -F⁻¹ Gᵀ X⁻¹], [0, X⁻¹]]` for the upper
block-triangular preconditioner. -/
noncomputable def blockTriPrecondInv [Fintype U] [DecidableEq U] [Fintype P] [DecidableEq P]
    [CommRing R] (F : Matrix U U R) (G : Matrix P U R) (X : Matrix P P R) :
    Matrix (U ⊕ P) (U ⊕ P) R :=
  Matrix.fromBlocks F⁻¹ (-(F⁻¹ * Gᵀ * X⁻¹)) 0 X⁻¹

/-- Definitional expansion of `blockTriPrecondInv`. -/
theorem blockTriPrecondInv_def [Fintype U] [DecidableEq U] [Fintype P] [DecidableEq P]
    [CommRing R] (F : Matrix U U R) (G : Matrix P U R) (X : Matrix P P R) :
    blockTriPrecondInv F G X = Matrix.fromBlocks F⁻¹ (-(F⁻¹ * Gᵀ * X⁻¹)) 0 X⁻¹ := by rfl

variable [Fintype U] [DecidableEq U] [Fintype P] [DecidableEq P] [CommRing R]

/-- Right-inverse identity `M_B * M_B⁻¹ = 1` whenever `F` and `X` are invertible. -/
theorem blockTriPrecond_mul_inv {F : Matrix U U R} {G : Matrix P U R} {X : Matrix P P R}
    (hF : IsUnit F) (hX : IsUnit X) :
    blockTriPrecond F G X * blockTriPrecondInv F G X = 1 := by
  have hFdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  have hXdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  rw [blockTriPrecond_def, blockTriPrecondInv_def, fromBlocks_multiply,
    Matrix.mul_nonsing_inv F hFdet, Matrix.mul_nonsing_inv X hXdet,
    Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
    add_zero, add_zero, zero_add, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv F hFdet, Matrix.one_mul, neg_add_cancel, fromBlocks_one]

/-- Left-inverse identity `M_B⁻¹ * M_B = 1` whenever `F` and `X` are invertible. -/
theorem blockTriPrecondInv_mul {F : Matrix U U R} {G : Matrix P U R} {X : Matrix P P R}
    (hF : IsUnit F) (hX : IsUnit X) :
    blockTriPrecondInv F G X * blockTriPrecond F G X = 1 := by
  have hFdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  have hXdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  rw [blockTriPrecondInv_def, blockTriPrecond_def, fromBlocks_multiply,
    Matrix.nonsing_inv_mul F hFdet, Matrix.nonsing_inv_mul X hXdet,
    Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
    add_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_assoc (F⁻¹ * Gᵀ),
    Matrix.nonsing_inv_mul X hXdet, Matrix.mul_one, add_neg_cancel, fromBlocks_one]

/-- Invertibility of `blockTriPrecond F G X` when `F` and `X` are invertible. -/
theorem isUnit_blockTriPrecond {F : Matrix U U R} {G : Matrix P U R} {X : Matrix P P R}
    (hF : IsUnit F) (hX : IsUnit X) : IsUnit (blockTriPrecond F G X) :=
  matrix_isUnit_of_mul_eq_one (blockTriPrecond_mul_inv hF hX)

/-- The explicit formula `blockTriPrecondInv F G X` coincides with the matrix inverse
`(blockTriPrecond F G X)⁻¹` when `F` and `X` are invertible. -/
theorem inv_blockTriPrecond {F : Matrix U U R} {G : Matrix P U R} {X : Matrix P P R}
    (hF : IsUnit F) (hX : IsUnit X) :
    (blockTriPrecond F G X)⁻¹ = blockTriPrecondInv F G X :=
  Matrix.inv_eq_right_inv (blockTriPrecond_mul_inv hF hX)

/-- Exact right-preconditioned operator for the Schur complement `X = -(G * F⁻¹ * Gᵀ)`:
`Â * M_B⁻¹ = [[I, 0], [G * F⁻¹, I]]`. -/
theorem saddlePointMatrix_mul_blockTriPrecondInv_schur {F : Matrix U U R} {G : Matrix P U R}
    (hF : IsUnit F) (hS : IsUnit (-(G * F⁻¹ * Gᵀ))) :
    saddlePointMatrix F G * blockTriPrecondInv F G (-(G * F⁻¹ * Gᵀ)) =
      Matrix.fromBlocks 1 0 (G * F⁻¹) 1 := by
  have hFdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  have hSdet : IsUnit (-(G * F⁻¹ * Gᵀ)).det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  have h12 : -(F * (F⁻¹ * Gᵀ * (-(G * F⁻¹ * Gᵀ))⁻¹)) + Gᵀ * (-(G * F⁻¹ * Gᵀ))⁻¹ = 0 := by
    rw [← Matrix.mul_assoc F, ← Matrix.mul_assoc F, Matrix.mul_nonsing_inv F hFdet,
      Matrix.one_mul, neg_add_cancel]
  have h22 : G * -(F⁻¹ * Gᵀ * (-(G * F⁻¹ * Gᵀ))⁻¹) + (0 : Matrix P P R) = 1 := by
    rw [add_zero, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.neg_mul]
    exact Matrix.mul_nonsing_inv _ hSdet
  rw [saddlePointMatrix_def, blockTriPrecondInv_def, fromBlocks_multiply,
    Matrix.mul_nonsing_inv F hFdet, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
    add_zero, add_zero, Matrix.mul_neg, h12, h22]

/-- The right-preconditioned saddle-point operator with exact Schur complement satisfies
`(Â * M_B⁻¹ - 1)^2 = 0` (so its minimal polynomial divides `(t - 1)^2`). -/
theorem sq_saddlePointMatrix_mul_blockTriPrecondInv_sub_one {F : Matrix U U R} {G : Matrix P U R}
    (hF : IsUnit F) (hS : IsUnit (-(G * F⁻¹ * Gᵀ))) :
    (saddlePointMatrix F G * blockTriPrecondInv F G (-(G * F⁻¹ * Gᵀ)) - 1) ^ 2 = 0 := by
  rw [saddlePointMatrix_mul_blockTriPrecondInv_schur hF hS, ← fromBlocks_one,
    sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp [sq, fromBlocks_multiply]

/-- The right-preconditioned operator `Â * M_B⁻¹` with exact Schur complement equals `1` if and
only if `G = 0`. -/
theorem saddlePointMatrix_mul_blockTriPrecondInv_eq_one_iff {F : Matrix U U R} {G : Matrix P U R}
    (hF : IsUnit F) (hS : IsUnit (-(G * F⁻¹ * Gᵀ))) :
    saddlePointMatrix F G * blockTriPrecondInv F G (-(G * F⁻¹ * Gᵀ)) = 1 ↔ G = 0 := by
  have hFdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  rw [saddlePointMatrix_mul_blockTriPrecondInv_schur hF hS, ← fromBlocks_one, fromBlocks_inj]
  simp only [true_and, and_true]
  constructor
  · intro h
    calc G = G * (F⁻¹ * F) := by rw [Matrix.nonsing_inv_mul F hFdet, Matrix.mul_one]
      _ = (G * F⁻¹) * F := by rw [Matrix.mul_assoc]
      _ = (0 : Matrix P U R) * F := by rw [h]
      _ = 0 := Matrix.zero_mul F
  · intro h; rw [h, Matrix.zero_mul]

/-- The scaled-BFBt inverse Schur-complement approximation
`X⁻¹ = -(G D_F⁻¹ Gᵀ)⁻¹ (G D_F⁻¹ F D_F⁻¹ Gᵀ) (G D_F⁻¹ Gᵀ)⁻¹`. -/
noncomputable def scaledBFBtInv (F : Matrix U U R) (G : Matrix P U R) : Matrix P P R :=
  -((G * F.diagPart⁻¹ * Gᵀ)⁻¹ * (G * F.diagPart⁻¹ * F * F.diagPart⁻¹ * Gᵀ) *
    (G * F.diagPart⁻¹ * Gᵀ)⁻¹)

/-- Definitional expansion of `scaledBFBtInv`. -/
theorem scaledBFBtInv_def (F : Matrix U U R) (G : Matrix P U R) :
    scaledBFBtInv F G =
      -((G * F.diagPart⁻¹ * Gᵀ)⁻¹ * (G * F.diagPart⁻¹ * F * F.diagPart⁻¹ * Gᵀ) *
        (G * F.diagPart⁻¹ * Gᵀ)⁻¹) := by rfl

/-- When `F` is diagonal and invertible and `G F⁻¹ Gᵀ` is invertible, `scaledBFBtInv F G`
reduces exactly to the inverse Schur complement `(-(G F⁻¹ Gᵀ))⁻¹`. -/
theorem scaledBFBtInv_eq_schur_inv_of_eq_diagPart {F : Matrix U U R} {G : Matrix P U R}
    (hFdiag : F = F.diagPart) (hF : IsUnit F) (hS : IsUnit (G * F⁻¹ * Gᵀ)) :
    scaledBFBtInv F G = (-(G * F⁻¹ * Gᵀ))⁻¹ := by
  have hFdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  have hSdet : IsUnit (G * F⁻¹ * Gᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  have hmid : G * F⁻¹ * F * F⁻¹ * Gᵀ = G * F⁻¹ * Gᵀ := by
    rw [Matrix.mul_assoc G F⁻¹ F, Matrix.nonsing_inv_mul F hFdet, Matrix.mul_one]
  rw [scaledBFBtInv_def, ← hFdiag, hmid, Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mul]
  symm
  exact Matrix.inv_eq_right_inv (by
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv _ hSdet])

end SaddlePointBlockPrecond

section SaddlePointGMRES

variable {U P 𝕜 : Type*} [Fintype U] [DecidableEq U] [Fintype P] [DecidableEq P] [RCLike 𝕜]

/-- **Sharp two-step GMRES termination for exact Schur-complement block-triangular
preconditioning**: when `F` and `X = -(G * F⁻¹ * Gᵀ)` are invertible, right-preconditioned GMRES
reaches zero true residual in at most `2` iterations. -/
theorem norm_linearResidual_blockTriPrecond_gmresIterate_two_eq_zero
    {F : Matrix U U 𝕜} {G : Matrix P U 𝕜}
    (hF : IsUnit F) (hS : IsUnit (-(G * F⁻¹ * Gᵀ)))
    (b y₀ : EuclideanSpace 𝕜 (U ⊕ P)) :
    let A := saddlePointMatrix F G
    let P_op := blockTriPrecondInv F G (-(G * F⁻¹ * Gᵀ))
    ‖A.linearResidual b (P_op.toEuclideanLin ((A * P_op).gmresIterate b y₀ 2))‖ = 0 := by
  intro A P_op
  have hAP_eq : A * P_op = Matrix.fromBlocks 1 0 (G * F⁻¹) 1 :=
    saddlePointMatrix_mul_blockTriPrecondInv_schur hF hS
  have hAP_unit : IsUnit (A * P_op) := by
    rw [hAP_eq]
    refine matrix_isUnit_of_mul_eq_one (B := Matrix.fromBlocks 1 0 (-(G * F⁻¹)) 1) ?_
    rw [fromBlocks_multiply]
    simp [Matrix.mul_one, Matrix.one_mul, add_neg_cancel]
  have hsq : (1 - A * P_op) ^ 2 = 0 := by
    have h0 := sq_saddlePointMatrix_mul_blockTriPrecondInv_sub_one hF hS
    have hneg : 1 - A * P_op = -(A * P_op - 1) := by abel
    rw [hneg, neg_sq]; exact h0
  have hres_eq : ‖A.linearResidual b (P_op.toEuclideanLin ((A * P_op).gmresIterate b y₀ 2))‖ =
      ‖b - (A * P_op).toEuclideanLin ((A * P_op).gmresIterate b y₀ 2)‖ := by
    rw [← norm_linearResidual_rightPrecondOp, linearResidual_def]
  rw [hres_eq]
  have hleast := isLeast_residualPolySet_norm_sub_gmresIterate hAP_unit b y₀ 2
  set p : 𝕜[X] := (1 - Polynomial.X) ^ 2
  have hp_mem : p ∈ Polynomial.residualPolySet 𝕜 2 := by
    rw [Polynomial.mem_residualPolySet_iff]
    refine ⟨?_, by simp [p]⟩
    rw [Polynomial.mem_degreeLE]
    have hnd1 : (1 - Polynomial.X : 𝕜[X]).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact Polynomial.natDegree_X_le
    have hnd : p.natDegree ≤ 2 :=
      (Polynomial.natDegree_pow_le).trans (by omega)
    exact Polynomial.degree_le_of_natDegree_le hnd
  have hle : ‖b - (A * P_op).toEuclideanLin ((A * P_op).gmresIterate b y₀ 2)‖ ≤
      ‖(Polynomial.aeval (A * P_op).toEuclideanLin p) (b - (A * P_op).toEuclideanLin y₀)‖ :=
    hleast.2 ⟨p, hp_mem, rfl⟩
  have haeval_zero : Polynomial.aeval (A * P_op).toEuclideanLin p = 0 := by
    rw [Matrix.aeval_toEuclideanLin_eq]
    have hpA : Polynomial.aeval (A * P_op) p = 0 := by
      simp [p, map_pow, map_sub, map_one, Polynomial.aeval_X, hsq]
    rw [hpA, map_zero]
  rw [haeval_zero, LinearMap.zero_apply, norm_zero] at hle
  exact le_antisymm hle (norm_nonneg _)

/-- **Counterexample to one-step GMRES convergence for exact Schur-complement block-triangular
preconditioning**: for the symmetric invertible `3 × 3` Stokes saddle-point system `F = 2 I_2`,
`G = [1, 0]`, `X = -(G F⁻¹ Gᵀ) = [-1/2]` with right-hand side `b = (1, 0, 0)` and initial
iterate `y₀ = 0`, the one-step right-preconditioned GMRES residual is strictly positive, while
the two-step residual is `0`. -/
theorem exists_blockTriPrecond_gmresIterate_one_ne_zero :
    ∃ (F : Matrix (Fin 2) (Fin 2) ℝ) (G : Matrix (Fin 1) (Fin 2) ℝ)
      (b : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)),
      F.IsSymm ∧
      (∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < dotProduct v (F *ᵥ v)) ∧
      Function.Surjective G.mulVec ∧
      IsUnit (saddlePointMatrix F G) ∧
      IsUnit F ∧ IsUnit (-(G * F⁻¹ * Gᵀ)) ∧
      let A := saddlePointMatrix F G
      let P_op := blockTriPrecondInv F G (-(G * F⁻¹ * Gᵀ))
      0 < ‖A.linearResidual b (P_op.toEuclideanLin ((A * P_op).gmresIterate b 0 1))‖ ∧
      ‖A.linearResidual b (P_op.toEuclideanLin ((A * P_op).gmresIterate b 0 2))‖ = 0 := by
  let F : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let G : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let b : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
    WithLp.toLp 2 (Sum.elim (fun i ↦ if i = 0 then (1 : ℝ) else 0) (fun _ ↦ (0 : ℝ)))
  have hFsymm : F.IsSymm := by
    rw [IsSymm, transpose_smul, transpose_one]
  have hFpos : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < dotProduct v (F *ᵥ v) := by
    intro v hv
    have hexp : dotProduct v (F *ᵥ v) = 2 * (v 0) ^ 2 + 2 * (v 1) ^ 2 := by
      simp [dotProduct, mulVec, F, Fin.sum_univ_two]
      ring
    rw [hexp]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      ext i; fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1 <;> positivity
  have hGsurj : Function.Surjective G.mulVec := by
    intro y
    refine ⟨fun i ↦ if i = 0 then y 0 else 0, ?_⟩
    ext j; fin_cases j
    simp [mulVec, dotProduct, G]
  have hF : IsUnit F :=
    matrix_isUnit_of_mul_eq_one (B := (1 / 2 : ℝ) • 1) (by
      simp only [F, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num)
  have hFinv : F⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.inv_eq_right_inv (by
      simp only [F, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num)
  have hGF : G * F⁻¹ =
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 / 2 : ℝ) else 0 := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [hFinv, G, Matrix.mul_apply]
  have hS_eq : -(G * F⁻¹ * Gᵀ) = ((-1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext i j; fin_cases i; fin_cases j
    simp [hGF, G, Matrix.mul_apply]
    norm_num
  have hS : IsUnit (-(G * F⁻¹ * Gᵀ)) := by
    rw [hS_eq]
    exact matrix_isUnit_of_mul_eq_one (B := (-2 : ℝ) • 1) (by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num)
  set A := saddlePointMatrix F G
  set P_op := blockTriPrecondInv F G (-(G * F⁻¹ * Gᵀ))
  have hAP_eq : A * P_op = Matrix.fromBlocks 1 0 (G * F⁻¹) 1 :=
    saddlePointMatrix_mul_blockTriPrecondInv_schur hF hS
  have hAunit : IsUnit A := by
    refine matrix_isUnit_of_mul_eq_one (B := P_op * Matrix.fromBlocks 1 0 (-(G * F⁻¹)) 1) ?_
    rw [← Matrix.mul_assoc, hAP_eq, fromBlocks_multiply]
    simp [Matrix.mul_one, Matrix.one_mul, add_neg_cancel]
  refine ⟨F, G, b, hFsymm, hFpos, hGsurj, hAunit, hF, hS, ?_, ?_⟩
  · have hAP_unit : IsUnit (A * P_op) := by
      rw [hAP_eq]
      exact matrix_isUnit_of_mul_eq_one (B := Matrix.fromBlocks 1 0 (-(G * F⁻¹)) 1) (by
        rw [fromBlocks_multiply]
        simp [Matrix.mul_one, Matrix.one_mul, add_neg_cancel])
    rw [← norm_linearResidual_rightPrecondOp, linearResidual_def]
    have hleast := isLeast_residualPolySet_norm_sub_gmresIterate hAP_unit b 0 1
    rcases hleast.1 with ⟨p, hp_mem, hp_eq⟩
    rw [← hp_eq]
    rw [Polynomial.mem_residualPolySet_iff_exists_degreeLT] at hp_mem
    rcases hp_mem with ⟨q, hq_deg, rfl⟩
    have hq_const : ∃ c : ℝ, q = Polynomial.C c := by
      refine ⟨q.coeff 0, ?_⟩
      ext n
      cases n with
      | zero => simp
      | succ k =>
        rw [Polynomial.coeff_C_succ]
        exact Polynomial.coeff_eq_zero_of_degree_lt
          ((Polynomial.mem_degreeLT.mp hq_deg).trans_le (by
            exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)))
    rcases hq_const with ⟨c, rfl⟩
    have hr0 : b - (A * P_op).toEuclideanLin 0 = b := by simp
    dsimp only
    rw [hr0, Matrix.aeval_toEuclideanLin_eq]
    have hv_ne :
        (Polynomial.aeval (A * P_op) (1 - Polynomial.X * Polynomial.C c)).toEuclideanLin b ≠ 0 := by
      intro hzero
      have hsub : (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) *ᵥ b.ofLp -
          (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (G * F⁻¹) 1 *
            (c • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ))) *ᵥ b.ofLp = 0 := by
        have h' := congr_arg WithLp.ofLp hzero
        simp only [map_sub, map_one, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one, hAP_eq, LinearMap.sub_apply] at h'
        exact h'
      have h0 := congr_fun hsub (Sum.inl 0)
      have h1 := congr_fun hsub (Sum.inr 0)
      simp only [Matrix.one_mulVec, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec,
        Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul,
        Matrix.fromBlocks_mulVec, b, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.zero_mulVec, add_zero, hGF, mulVec, dotProduct, Matrix.of_apply,
        Fin.sum_univ_two] at h0 h1
      norm_num at h0 h1
      linarith
    exact norm_pos_iff.mpr hv_ne
  · exact norm_linearResidual_blockTriPrecond_gmresIterate_two_eq_zero hF hS b 0

end SaddlePointGMRES

/-! ### 2. Multiplicative Two-Level Preconditioner and Multi-Stage Smoother -/

section MultiplicativeTwoLevel

variable {I R : Type*} [Fintype I] [DecidableEq I] [Ring R]

/-- Multiplicative composition of two preconditioner inverses `M₁⁻¹` (applied first) and `M₂⁻¹`
(applied second): `M⁻¹ = M₁⁻¹ + M₂⁻¹ (I - A M₁⁻¹)`. -/
def multiplicativePrecondInv (A M1_inv M2_inv : Matrix I I R) : Matrix I I R :=
  M1_inv + M2_inv * (1 - A * M1_inv)

/-- Definitional expansion of `multiplicativePrecondInv`. -/
theorem multiplicativePrecondInv_def (A M1_inv M2_inv : Matrix I I R) :
    multiplicativePrecondInv A M1_inv M2_inv = M1_inv + M2_inv * (1 - A * M1_inv) := by rfl

@[simp] theorem multiplicativePrecondInv_zero_left (A M2_inv : Matrix I I R) :
    multiplicativePrecondInv A 0 M2_inv = M2_inv := by
  simp [multiplicativePrecondInv_def]

@[simp] theorem multiplicativePrecondInv_zero_right (A M1_inv : Matrix I I R) :
    multiplicativePrecondInv A M1_inv 0 = M1_inv := by
  simp [multiplicativePrecondInv_def]

/-- Left error-propagation matrix `E = I - M⁻¹ A`. -/
def errorPropMatrix (A M_inv : Matrix I I R) : Matrix I I R :=
  1 - M_inv * A

/-- Definitional expansion of `errorPropMatrix`. -/
theorem errorPropMatrix_def (A M_inv : Matrix I I R) :
    errorPropMatrix A M_inv = 1 - M_inv * A := by rfl

@[simp] theorem errorPropMatrix_zero (A : Matrix I I R) :
    errorPropMatrix A 0 = 1 := by
  simp [errorPropMatrix_def]

/-- Right residual-propagation matrix `I - A M⁻¹`. -/
def residualPropMatrix (A M_inv : Matrix I I R) : Matrix I I R :=
  1 - A * M_inv

/-- Definitional expansion of `residualPropMatrix`. -/
theorem residualPropMatrix_def (A M_inv : Matrix I I R) :
    residualPropMatrix A M_inv = 1 - A * M_inv := by rfl

@[simp] theorem residualPropMatrix_zero (A : Matrix I I R) :
    residualPropMatrix A 0 = 1 := by
  simp [residualPropMatrix_def]

/-- **Multiplicative two-level error-propagation factorization**:
`E = I - M⁻¹ A = (I - M₂⁻¹ A)(I - M₁⁻¹ A) = E₂ E₁`. -/
theorem errorPropMatrix_multiplicativePrecondInv (A M1_inv M2_inv : Matrix I I R) :
    errorPropMatrix A (multiplicativePrecondInv A M1_inv M2_inv) =
      errorPropMatrix A M2_inv * errorPropMatrix A M1_inv := by
  simp only [errorPropMatrix_def, multiplicativePrecondInv_def, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  abel

/-- **Multiplicative two-level residual-propagation factorization**:
`I - A M⁻¹ = (I - A M₂⁻¹)(I - A M₁⁻¹)`. -/
theorem residualPropMatrix_multiplicativePrecondInv (A M1_inv M2_inv : Matrix I I R) :
    residualPropMatrix A (multiplicativePrecondInv A M1_inv M2_inv) =
      residualPropMatrix A M2_inv * residualPropMatrix A M1_inv := by
  simp only [residualPropMatrix_def, multiplicativePrecondInv_def, Matrix.mul_add,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  abel

/-- Multi-stage stationary smoother inverse:
`M_L⁻¹ = ∑_{j = 0}^{n - 1} M_l⁻¹ (I - A M_l⁻¹)^j`. -/
def multiStageSmootherInv (A Ml_inv : Matrix I I R) (n : ℕ) : Matrix I I R :=
  ∑ j ∈ Finset.range n, Ml_inv * (1 - A * Ml_inv) ^ j

/-- Definitional expansion of `multiStageSmootherInv`. -/
theorem multiStageSmootherInv_def (A Ml_inv : Matrix I I R) (n : ℕ) :
    multiStageSmootherInv A Ml_inv n =
      ∑ j ∈ Finset.range n, Ml_inv * (1 - A * Ml_inv) ^ j := by rfl

@[simp] theorem multiStageSmootherInv_zero (A Ml_inv : Matrix I I R) :
    multiStageSmootherInv A Ml_inv 0 = 0 := by
  simp [multiStageSmootherInv_def]

@[simp] theorem multiStageSmootherInv_one (A Ml_inv : Matrix I I R) :
    multiStageSmootherInv A Ml_inv 1 = Ml_inv := by
  simp [multiStageSmootherInv_def]

/-- Intertwining identity `(1 - A M_l⁻¹)^j * A = A * (1 - M_l⁻¹ A)^j`. -/
private lemma residualProp_pow_mul_eq (A Ml_inv : Matrix I I R) :
    ∀ j : ℕ, (1 - A * Ml_inv) ^ j * A = A * (1 - Ml_inv * A) ^ j
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ', Matrix.mul_assoc, residualProp_pow_mul_eq A Ml_inv j, ← Matrix.mul_assoc,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    have hfactor : A - A * (Ml_inv * A) = A * (1 - Ml_inv * A) := by
      rw [Matrix.mul_sub, Matrix.mul_one]
    rw [hfactor, Matrix.mul_assoc, ← pow_succ']

/-- **Multi-stage smoother error-propagation power identity**:
`I - M_L⁻¹ A = (I - M_l⁻¹ A)^n`. -/
theorem errorPropMatrix_multiStageSmootherInv (A Ml_inv : Matrix I I R) (n : ℕ) :
    errorPropMatrix A (multiStageSmootherInv A Ml_inv n) =
      (errorPropMatrix A Ml_inv) ^ n := by
  induction n with
  | zero => simp [errorPropMatrix_def]
  | succ k ih =>
    have hsplit : multiStageSmootherInv A Ml_inv (k + 1) =
        multiStageSmootherInv A Ml_inv k + Ml_inv * (1 - A * Ml_inv) ^ k := by
      rw [multiStageSmootherInv_def, Finset.sum_range_succ, multiStageSmootherInv_def]
    rw [errorPropMatrix_def, hsplit, Matrix.add_mul, sub_add_eq_sub_sub, ← errorPropMatrix_def, ih,
      Matrix.mul_assoc Ml_inv, residualProp_pow_mul_eq A Ml_inv k, ← Matrix.mul_assoc,
      errorPropMatrix_def, pow_succ', Matrix.sub_mul, Matrix.one_mul]

/-- **Multi-stage smoother residual-propagation power identity**:
`I - A M_L⁻¹ = (I - A M_l⁻¹)^n`. -/
theorem residualPropMatrix_multiStageSmootherInv (A Ml_inv : Matrix I I R) (n : ℕ) :
    residualPropMatrix A (multiStageSmootherInv A Ml_inv n) =
      (residualPropMatrix A Ml_inv) ^ n := by
  induction n with
  | zero => simp [residualPropMatrix_def]
  | succ k ih =>
    have hsplit : multiStageSmootherInv A Ml_inv (k + 1) =
        multiStageSmootherInv A Ml_inv k + Ml_inv * (1 - A * Ml_inv) ^ k := by
      rw [multiStageSmootherInv_def, Finset.sum_range_succ, multiStageSmootherInv_def]
    rw [residualPropMatrix_def, hsplit, Matrix.mul_add, sub_add_eq_sub_sub,
      ← residualPropMatrix_def, ih, ← Matrix.mul_assoc, residualPropMatrix_def,
      pow_succ', Matrix.sub_mul, Matrix.one_mul]

end MultiplicativeTwoLevel

/-! ### 3. Dual-Primary Additive-Schwarz Local Smoother -/

section GalerkinAdditiveSchwarz

variable {I S_p R : Type*} [Fintype I] [Fintype S_p] [CommRing R]
  {N_p : S_p → Type*} [∀ i, Fintype (N_p i)] [∀ i, DecidableEq (N_p i)]

/-- Galerkin additive-Schwarz preconditioner inverse built from subdomain restriction operators
`R_sub i` and their transpose extension operators `(R_sub i)ᵀ`:
`∑ i, (R_sub i)ᵀ * (R_sub i * A * (R_sub i)ᵀ)⁻¹ * R_sub i`. -/
noncomputable def galerkinAdditiveSchwarzInv (A : Matrix I I R)
    (R_sub : ∀ i : S_p, Matrix (N_p i) I R) : Matrix I I R :=
  Matrix.additiveSchwarzPrecondInv R_sub (fun i ↦ Matrix.amgCoarseMatrix (R_sub i) A (R_sub i)ᵀ)

/-- Definitional expansion of `galerkinAdditiveSchwarzInv`. -/
theorem galerkinAdditiveSchwarzInv_def (A : Matrix I I R)
    (R_sub : ∀ i : S_p, Matrix (N_p i) I R) :
    galerkinAdditiveSchwarzInv A R_sub =
      Matrix.additiveSchwarzPrecondInv R_sub
        (fun i ↦ Matrix.amgCoarseMatrix (R_sub i) A (R_sub i)ᵀ) := by rfl

/-- `galerkinAdditiveSchwarzInv` equals the sum of subdomain coarse-grid corrections
`∑ i, E_i (R_i A E_i)⁻¹ R_i`. -/
theorem galerkinAdditiveSchwarzInv_eq_sum_amgCoarseCorrection (A : Matrix I I R)
    (R_sub : ∀ i : S_p, Matrix (N_p i) I R) :
    galerkinAdditiveSchwarzInv A R_sub =
      ∑ i : S_p, Matrix.amgCoarseCorrection (R_sub i) A (R_sub i)ᵀ :=
  Matrix.additiveSchwarzPrecondInv_galerkin_eq_sum_amgCoarseCorrection R_sub A

end GalerkinAdditiveSchwarz

section DualPrimarySmoother

variable {I S_p S_d R : Type*} [Fintype I] [DecidableEq I]
  [Fintype S_p] [Fintype S_d] [CommRing R]
  {N_p : S_p → Type*} [∀ i, Fintype (N_p i)] [∀ i, DecidableEq (N_p i)]
  {N_d : S_d → Type*} [∀ i, Fintype (N_d i)] [∀ i, DecidableEq (N_d i)]

/-- Dual-primary local smoother `M_dp⁻¹ = M_d⁻¹ + M_p⁻¹ (I - A M_d⁻¹)`, applying the dual-grid
additive-Schwarz preconditioner `M_d⁻¹` first and the primary-grid additive-Schwarz preconditioner
`M_p⁻¹` second. -/
noncomputable def dualPrimarySmootherInv (A : Matrix I I R)
    (R_p : ∀ i : S_p, Matrix (N_p i) I R)
    (R_d : ∀ i : S_d, Matrix (N_d i) I R) : Matrix I I R :=
  multiplicativePrecondInv A
    (galerkinAdditiveSchwarzInv A R_d)
    (galerkinAdditiveSchwarzInv A R_p)

/-- Definitional expansion of `dualPrimarySmootherInv`. -/
theorem dualPrimarySmootherInv_def (A : Matrix I I R)
    (R_p : ∀ i : S_p, Matrix (N_p i) I R)
    (R_d : ∀ i : S_d, Matrix (N_d i) I R) :
    dualPrimarySmootherInv A R_p R_d =
      multiplicativePrecondInv A
        (galerkinAdditiveSchwarzInv A R_d)
        (galerkinAdditiveSchwarzInv A R_p) := by rfl

/-- **Dual-primary smoother error-propagation factorization**:
`I - M_dp⁻¹ A = (I - M_p⁻¹ A)(I - M_d⁻¹ A)`. -/
theorem errorPropMatrix_dualPrimarySmootherInv (A : Matrix I I R)
    (R_p : ∀ i : S_p, Matrix (N_p i) I R)
    (R_d : ∀ i : S_d, Matrix (N_d i) I R) :
    errorPropMatrix A (dualPrimarySmootherInv A R_p R_d) =
      errorPropMatrix A (galerkinAdditiveSchwarzInv A R_p) *
        errorPropMatrix A (galerkinAdditiveSchwarzInv A R_d) :=
  errorPropMatrix_multiplicativePrecondInv A _ _

/-- **Full monolithic two-level + dual-primary error-propagation factorization** (single smoothing
stage `n_st = 1`): `I - M⁻¹ A = (I - M_p⁻¹ A)(I - M_d⁻¹ A)(I - M_G⁻¹ A)`. -/
theorem errorPropMatrix_monolithic_dualPrimary (A MG_inv : Matrix I I R)
    (R_p : ∀ i : S_p, Matrix (N_p i) I R)
    (R_d : ∀ i : S_d, Matrix (N_d i) I R) :
    let ML_inv := multiStageSmootherInv A (dualPrimarySmootherInv A R_p R_d) 1
    errorPropMatrix A (multiplicativePrecondInv A MG_inv ML_inv) =
      errorPropMatrix A (galerkinAdditiveSchwarzInv A R_p) *
        errorPropMatrix A (galerkinAdditiveSchwarzInv A R_d) *
        errorPropMatrix A MG_inv := by
  intro ML_inv
  rw [show ML_inv = dualPrimarySmootherInv A R_p R_d from multiStageSmootherInv_one A _,
    errorPropMatrix_multiplicativePrecondInv, errorPropMatrix_dualPrimarySmootherInv]

/-- **Full monolithic two-level + dual-primary error-propagation factorization** (`n`-stage
smoother): `I - M⁻¹ A = ((I - M_p⁻¹ A)(I - M_d⁻¹ A))^n (I - M_G⁻¹ A)`. -/
theorem errorPropMatrix_monolithic_dualPrimary_stages (A MG_inv : Matrix I I R)
    (R_p : ∀ i : S_p, Matrix (N_p i) I R)
    (R_d : ∀ i : S_d, Matrix (N_d i) I R) (n : ℕ) :
    let ML_inv := multiStageSmootherInv A (dualPrimarySmootherInv A R_p R_d) n
    errorPropMatrix A (multiplicativePrecondInv A MG_inv ML_inv) =
      (errorPropMatrix A (galerkinAdditiveSchwarzInv A R_p) *
        errorPropMatrix A (galerkinAdditiveSchwarzInv A R_d)) ^ n *
        errorPropMatrix A MG_inv := by
  intro ML_inv
  rw [errorPropMatrix_multiplicativePrecondInv, errorPropMatrix_multiStageSmootherInv,
    errorPropMatrix_dualPrimarySmootherInv]

/-- When primary-grid boolean restrictions partition the index set into pairwise-disjoint blocks
and `A` has no cross-subdomain coupling, `M_p⁻¹ * A = 1` (the primary-grid additive-Schwarz step
is exact). -/
theorem galerkinAdditiveSchwarzInv_mul_of_pairwiseDisjoint {ι : ∀ s : S_p, N_p s → I}
    (hinj : ∀ s, Function.Injective (ι s))
    (hdisj : ∀ s t, s ≠ t → ∀ (i : N_p s) (k : N_p t), ι s i ≠ ι t k)
    (hcover : ∀ j : I, ∃ s : S_p, ∃ i : N_p s, ι s i = j)
    {A : Matrix I I R}
    (hdecoupled : ∀ s t, s ≠ t → ∀ (i : N_p s) (k : N_p t), A (ι s i) (ι t k) = 0)
    (hloc_unit : ∀ s, IsUnit
      ((Matrix.boolRestriction (ι s) : Matrix (N_p s) I R) * A *
        (Matrix.boolRestriction (ι s) : Matrix (N_p s) I R)ᵀ)) :
    galerkinAdditiveSchwarzInv A (fun s ↦ (Matrix.boolRestriction (ι s) : Matrix (N_p s) I R)) *
        A = 1 := by
  have heq :
      galerkinAdditiveSchwarzInv A (fun s ↦ (Matrix.boolRestriction (ι s) : Matrix (N_p s) I R)) =
        Matrix.orasPrecondInv (fun s ↦ (Matrix.boolRestriction (ι s) : Matrix (N_p s) I R))
          (fun _ ↦ 1)
          (fun s ↦ (Matrix.boolRestriction (ι s) : Matrix (N_p s) I R) * A *
            (Matrix.boolRestriction (ι s) : Matrix (N_p s) I R)ᵀ) := by
    rw [galerkinAdditiveSchwarzInv_def, Matrix.additiveSchwarzPrecondInv_def,
      Matrix.orasPrecondInv_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.amgCoarseMatrix_def, Matrix.mul_one]
  rw [heq]
  exact Matrix.orasPrecondInv_mul_of_pairwiseDisjoint hinj hdisj hcover hdecoupled hloc_unit

end DualPrimarySmoother

end Papers.arxiv_2510_22077
