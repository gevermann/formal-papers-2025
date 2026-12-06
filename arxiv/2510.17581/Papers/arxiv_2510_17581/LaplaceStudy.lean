module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Humberto Gimenes Macedo and Luís Felipe Bueno, "An Inexact General Descent Method with
Applications in Differential Equation-Constrained Optimization", arXiv:2510.17581 (v1),
https://arxiv.org/abs/2510.17581. Original paper copyright (c) 2025 Humberto Gimenes Macedo
and Luís Felipe Bueno, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sylvester
public import Papers.arxiv_2510_17581.CaseStudies

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Case Study 2: Two-Dimensional Laplace Inverse Problem

Formalization of Section 3.2 (`sections/study_cases.tex:78-234`) and the
corresponding Section 6.2 parameter setup (`sections/numerical_results.tex:180-251`)
of Macedo and Bueno (*An Inexact General Descent Method with
Applications in Differential Equation-Constrained Optimization*, `arXiv:2510.17581v1`).

## Main declarations

* `laplaceBoundaryPoly`, `laplaceDiagBlock`, `laplaceOffBlock`, `laplaceStateMatrix`,
  `laplaceStateMatrixFlat`: boundary polynomial `f(y; z) = ∑ z_k y^k` on `x = 1`, five-point
  stencil blocks `T, B`, full `(M + 2)² × (M + 2)²` block-tridiagonal system matrix, and its
  flattened `Fin ((M + 2) * (M + 2))` reindexing.
* `LaplaceBoundaryIdx`, `laplaceInteriorEmbed`, `laplaceSplitEquiv`, `laplaceBoundaryCoupling`,
  `submatrix_laplaceSplitEquiv_laplaceStateMatrix`: exact block-upper-triangular reduction
  isolating the negative 2D discrete Dirichlet Laplacian `-T_M ⊕ T_M` on interior nodes and `I`
  on boundary nodes.
* `posDef_kroneckerSum_poissonTridiag`, `isSymm_neg_kroneckerSum_poissonTridiag`,
  `negDef_neg_kroneckerSum_poissonTridiag`, `laplaceStateMatrix_isUnit`,
  `laplaceStateMatrixFlat_isUnit`: symmetry and negative definiteness of the interior block,
  and nonsingularity of `laplaceStateMatrix M` for all `M : ℕ`.
* `laplaceRhs`, `laplaceExactState`, `laplaceStateResidual`,
  `laplaceStateMatrix_mulVec_laplaceExactState`, `laplaceStateResidual_laplaceExactState`,
  `eq_laplaceExactState_of_laplaceStateResidual_eq_zero`,
  `existsUnique_laplaceExactState_eq_zero`: state residual and unique solvability.
* `laplaceFullObj`, `laplaceReducedObj`, `laplaceReducedObj_eq_laplaceFullObj`,
  `differentiableAt_laplaceRhs`, `differentiableAt_laplaceExactState`,
  `differentiableAt_laplaceReducedObj`: full/reduced objectives and differentiability.
* `caseStudy2ZRef`, `caseStudy2Z0`, `laplaceBoundaryPoly_caseStudy2ZRef`,
  `laplaceBoundaryPoly_caseStudy2Z0`, `caseStudy2_fin_one_witness`,
  `caseStudy2_exact_state_fin_one_witness`: Section 6.2 parameter checks and `M = 1` witness.

## Source correspondence

Corresponds to `sections/study_cases.tex` (Section 3.2, Eq. (7) at `lines 82-88`)
and `sections/numerical_results.tex` (Section 6.2, `lines 180-251`).

## Formalization Notes

None for the results in this module.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2510_17581

section CaseStudy2

/-- Dirichlet boundary polynomial `f(y; z) = ∑ k, z_k y^k` on the right edge `x = 1` (`∂Ω₄`). -/
@[expose, nolint defsWithUnderscore]
def laplaceBoundaryPoly {ℓ : ℕ} (z : EuclideanSpace ℝ (Fin (ℓ + 1))) (y : ℝ) : ℝ :=
  ∑ k : Fin (ℓ + 1), z k * y ^ (k : ℕ)

/-- Definitional unfolding of `laplaceBoundaryPoly`. -/
theorem laplaceBoundaryPoly_def {ℓ : ℕ} (z : EuclideanSpace ℝ (Fin (ℓ + 1))) (y : ℝ) :
    laplaceBoundaryPoly z y = ∑ k : Fin (ℓ + 1), z k * y ^ (k : ℕ) := rfl

/-- Diagonal `(M + 2) × (M + 2)` block `T` of the 2D Laplace finite-difference discretization
(identity on boundary indices `0` and `M + 1`, and `tridiag(1, -4, 1)` on interior rows). -/
@[expose, nolint defsWithUnderscore]
def laplaceDiagBlock (M : ℕ) : Matrix (Fin (M + 2)) (Fin (M + 2)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∨ i.1 = M + 1 then
      if i.1 = j.1 then 1 else 0
    else if i.1 = j.1 then -4
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
    else 0

/-- Definitional unfolding of `laplaceDiagBlock`. -/
theorem laplaceDiagBlock_def (M : ℕ) :
    laplaceDiagBlock M =
      Matrix.of fun i j ↦
        if i.1 = 0 ∨ i.1 = M + 1 then
          if i.1 = j.1 then 1 else 0
        else if i.1 = j.1 then -4
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
        else 0 :=
  rfl

/-- Entrywise formula for `laplaceDiagBlock`. -/
@[simp, grind =]
theorem laplaceDiagBlock_apply (M : ℕ) (i j : Fin (M + 2)) :
    laplaceDiagBlock M i j =
      if i.1 = 0 ∨ i.1 = M + 1 then
        if i.1 = j.1 then 1 else 0
      else if i.1 = j.1 then -4
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
      else 0 :=
  rfl

/-- Off-diagonal `(M + 2) × (M + 2)` block `B` of the 2D Laplace discretization (`1` on interior
diagonal entries `1 ≤ i.1 ≤ M` with `i.1 = j.1`, and `0` elsewhere). -/
@[expose, nolint defsWithUnderscore]
def laplaceOffBlock (M : ℕ) : Matrix (Fin (M + 2)) (Fin (M + 2)) ℝ :=
  Matrix.of fun i j ↦
    if 1 ≤ i.1 ∧ i.1 ≤ M ∧ i.1 = j.1 then 1 else 0

/-- Definitional unfolding of `laplaceOffBlock`. -/
theorem laplaceOffBlock_def (M : ℕ) :
    laplaceOffBlock M =
      Matrix.of fun i j ↦
        if 1 ≤ i.1 ∧ i.1 ≤ M ∧ i.1 = j.1 then 1 else 0 :=
  rfl

/-- Entrywise formula for `laplaceOffBlock`. -/
@[simp, grind =]
theorem laplaceOffBlock_apply (M : ℕ) (i j : Fin (M + 2)) :
    laplaceOffBlock M i j = if 1 ≤ i.1 ∧ i.1 ≤ M ∧ i.1 = j.1 then 1 else 0 := rfl

/-- Full `(M + 2)² × (M + 2)²` block-tridiagonal finite-difference matrix `A` for the 2D Laplace
Dirichlet problem, indexed by row-major pairs `(j, k) : Fin (M + 2) × Fin (M + 2)`. -/
@[expose, nolint defsWithUnderscore]
def laplaceStateMatrix (M : ℕ) :
    Matrix (Fin (M + 2) × Fin (M + 2)) (Fin (M + 2) × Fin (M + 2)) ℝ :=
  Matrix.of fun p q ↦
    if p.1.1 = 0 ∨ p.1.1 = M + 1 then
      if p.1.1 = q.1.1 ∧ p.2.1 = q.2.1 then 1 else 0
    else if p.1.1 = q.1.1 then laplaceDiagBlock M p.2 q.2
    else if p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1 then laplaceOffBlock M p.2 q.2
    else 0

/-- Definitional unfolding of `laplaceStateMatrix`. -/
theorem laplaceStateMatrix_def (M : ℕ) :
    laplaceStateMatrix M =
      Matrix.of fun p q ↦
        if p.1.1 = 0 ∨ p.1.1 = M + 1 then
          if p.1.1 = q.1.1 ∧ p.2.1 = q.2.1 then 1 else 0
        else if p.1.1 = q.1.1 then laplaceDiagBlock M p.2 q.2
        else if p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1 then laplaceOffBlock M p.2 q.2
        else 0 :=
  rfl

/-- Entrywise formula for `laplaceStateMatrix`. -/
@[simp, grind =]
theorem laplaceStateMatrix_apply (M : ℕ) (p q : Fin (M + 2) × Fin (M + 2)) :
    laplaceStateMatrix M p q =
      if p.1.1 = 0 ∨ p.1.1 = M + 1 then
        if p.1.1 = q.1.1 ∧ p.2.1 = q.2.1 then 1 else 0
      else if p.1.1 = q.1.1 then laplaceDiagBlock M p.2 q.2
      else if p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1 then laplaceOffBlock M p.2 q.2
      else 0 :=
  rfl

/-- Flattened `Fin ((M + 2) * (M + 2))` version of `laplaceStateMatrix M` obtained by reindexing
along `finProdFinEquiv.symm`. -/
@[expose, nolint defsWithUnderscore]
def laplaceStateMatrixFlat (M : ℕ) :
    Matrix (Fin ((M + 2) * (M + 2))) (Fin ((M + 2) * (M + 2))) ℝ :=
  (laplaceStateMatrix M).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- Definitional unfolding of `laplaceStateMatrixFlat`. -/
theorem laplaceStateMatrixFlat_def (M : ℕ) :
    laplaceStateMatrixFlat M =
      (laplaceStateMatrix M).submatrix finProdFinEquiv.symm finProdFinEquiv.symm :=
  rfl

/-- Boundary grid points `(j, k) ∈ Fin (M + 2) × Fin (M + 2)` where `j ∈ {0, M + 1}` or
`k ∈ {0, M + 1}`. -/
@[nolint defsWithUnderscore]
abbrev LaplaceBoundaryIdx (M : ℕ) : Type :=
  { p : Fin (M + 2) × Fin (M + 2) //
    p.1.1 = 0 ∨ p.1.1 = M + 1 ∨ p.2.1 = 0 ∨ p.2.1 = M + 1 }

/-- Canonical embedding of interior `(M × M)` indices into `(M + 2) × (M + 2)` indices. -/
@[expose, nolint defsWithUnderscore]
def laplaceInteriorEmbed (M : ℕ) (q : Fin M × Fin M) : Fin (M + 2) × Fin (M + 2) :=
  (⟨q.1.1 + 1, by omega⟩, ⟨q.2.1 + 1, by omega⟩)

/-- Canonical decomposition `(Fin M × Fin M) ⊕ LaplaceBoundaryIdx M ≃ Fin (M + 2) × Fin (M + 2)`
separating the `M × M` interior nodes from the `4M + 4` boundary nodes. -/
@[expose, nolint defsWithUnderscore]
def laplaceSplitEquiv (M : ℕ) :
    (Fin M × Fin M) ⊕ LaplaceBoundaryIdx M ≃ Fin (M + 2) × Fin (M + 2) where
  toFun := Sum.elim (laplaceInteriorEmbed M) Subtype.val
  invFun p :=
    if h : p.1.1 = 0 ∨ p.1.1 = M + 1 ∨ p.2.1 = 0 ∨ p.2.1 = M + 1 then
      Sum.inr ⟨p, h⟩
    else
      Sum.inl (⟨p.1.1 - 1, by omega⟩, ⟨p.2.1 - 1, by omega⟩)
  left_inv x := by
    rcases x with ⟨i, j⟩ | ⟨p, hp⟩
    · dsimp [laplaceInteriorEmbed]
      have hnot : ¬ ((⟨i.1 + 1, by omega⟩ : Fin (M + 2)).1 = 0 ∨
          (⟨i.1 + 1, by omega⟩ : Fin (M + 2)).1 = M + 1 ∨
          (⟨j.1 + 1, by omega⟩ : Fin (M + 2)).1 = 0 ∨
          (⟨j.1 + 1, by omega⟩ : Fin (M + 2)).1 = M + 1) := by dsimp; omega
      simp only [hnot, ↓reduceDIte]
    · simp only [Sum.elim_inr, hp, ↓reduceDIte]
  right_inv p := by
    dsimp
    by_cases hp : p.1.1 = 0 ∨ p.1.1 = M + 1 ∨ p.2.1 = 0 ∨ p.2.1 = M + 1
    · simp only [hp, ↓reduceDIte, Sum.elim_inr]
    · simp only [hp, ↓reduceDIte, Sum.elim_inl, laplaceInteriorEmbed]
      ext <;> dsimp <;> omega

/-- Interior-to-boundary coupling block appearing in the upper-right block of `laplaceStateMatrix`
after splitting into interior and boundary indices. -/
@[expose, nolint defsWithUnderscore]
def laplaceBoundaryCoupling (M : ℕ) :
    Matrix (Fin M × Fin M) (LaplaceBoundaryIdx M) ℝ :=
  Matrix.of fun q b ↦ laplaceStateMatrix M (laplaceInteriorEmbed M q) b.1

private lemma laplaceStateMatrix_interior_interior (M : ℕ) (q₁ q₂ : Fin M × Fin M) :
    laplaceStateMatrix M (laplaceInteriorEmbed M q₁) (laplaceInteriorEmbed M q₂) =
      (-Matrix.kroneckerSum (Matrix.poissonTridiag M) (Matrix.poissonTridiag M)) q₁ q₂ := by
  have h1ne0 : q₁.1.1 + 1 ≠ 0 := by omega
  have h1neM : q₁.1.1 + 1 ≠ M + 1 := by omega
  have h2ne0 : q₁.2.1 + 1 ≠ 0 := by omega
  have h2neM : q₁.2.1 + 1 ≠ M + 1 := by omega
  have hbd2_le : 1 ≤ q₁.2.1 + 1 ∧ q₁.2.1 + 1 ≤ M := ⟨by omega, by omega⟩
  rw [laplaceStateMatrix_apply, laplaceDiagBlock_apply, laplaceOffBlock_apply,
    Matrix.neg_apply, Matrix.kroneckerSum_apply, Matrix.poissonTridiag_apply,
    Matrix.poissonTridiag_apply]
  dsimp [laplaceInteriorEmbed]
  simp only [h1ne0, h1neM, h2ne0, h2neM, hbd2_le.1, hbd2_le.2,
    or_self, ↓reduceIte, true_and]
  by_cases h1 : q₁.1 = q₂.1
  · simp only [h1, ↓reduceIte]
    by_cases h2 : q₁.2 = q₂.2
    · simp [h2]; norm_num
    · have h2v : q₁.2.1 ≠ q₂.2.1 := fun h ↦ h2 (Fin.ext h)
      simp only [h2, h2v, ↓reduceIte, Nat.add_right_cancel_iff]
      by_cases h2adj : q₁.2.1 + 1 = q₂.2.1 ∨ q₂.2.1 + 1 = q₁.2.1
      · simp [h2adj]
      · simp [h2adj]
  · have h1v : q₁.1.1 ≠ q₂.1.1 := fun h ↦ h1 (Fin.ext h)
    simp only [h1, h1v, ↓reduceIte, Nat.add_right_cancel_iff]
    by_cases h1adj : q₁.1.1 + 1 = q₂.1.1 ∨ q₂.1.1 + 1 = q₁.1.1
    · simp only [h1adj, ↓reduceIte]
      by_cases h2 : q₁.2 = q₂.2
      · simp [h2]
      · have h2v : q₁.2.1 ≠ q₂.2.1 := fun h ↦ h2 (Fin.ext h)
        simp [h2, h2v]
    · simp [h1adj]

private lemma laplaceStateMatrix_boundary_row (M : ℕ) (b : LaplaceBoundaryIdx M)
    (q : Fin (M + 2) × Fin (M + 2)) :
    laplaceStateMatrix M b.1 q = if b.1 = q then 1 else 0 := by
  have hb := b.2
  rw [laplaceStateMatrix_apply, laplaceDiagBlock_apply, laplaceOffBlock_apply]
  have hprod : b.1 = q ↔ b.1.1.1 = q.1.1 ∧ b.1.2.1 = q.2.1 := by
    rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
  by_cases h1 : b.1.1.1 = 0 ∨ b.1.1.1 = M + 1
  · simp only [h1, ↓reduceIte, hprod]
  · have hb2 : b.1.2.1 = 0 ∨ b.1.2.1 = M + 1 := by omega
    have hnot_off : ¬ (1 ≤ b.1.2.1 ∧ b.1.2.1 ≤ M ∧ b.1.2.1 = q.2.1) := by omega
    simp only [h1, ↓reduceIte, hb2, hnot_off, hprod]
    by_cases hq1 : b.1.1.1 = q.1.1
    · simp [hq1]
    · simp [hq1]

/-- Exact block-upper-triangular reduction of `laplaceStateMatrix M`: reindexing along
`laplaceSplitEquiv M` yields `Matrix.fromBlocks (-T_M ⊕ T_M) C 0 1`, isolating the negative
2D discrete Laplacian `-Matrix.kroneckerSum (Matrix.poissonTridiag M) (Matrix.poissonTridiag M)` on
the `M × M` interior block and the identity matrix on the boundary block. -/
theorem submatrix_laplaceSplitEquiv_laplaceStateMatrix (M : ℕ) :
    (laplaceStateMatrix M).submatrix (laplaceSplitEquiv M) (laplaceSplitEquiv M) =
      Matrix.fromBlocks
        (-Matrix.kroneckerSum (Matrix.poissonTridiag M) (Matrix.poissonTridiag M))
        (laplaceBoundaryCoupling M) 0 1 := by
  ext x y
  rcases x with q₁ | b₁ <;> rcases y with q₂ | b₂
  · simpa [laplaceSplitEquiv] using laplaceStateMatrix_interior_interior M q₁ q₂
  · simp [laplaceSplitEquiv, laplaceBoundaryCoupling]
  · have hne : b₁.1 ≠ laplaceInteriorEmbed M q₂ := by
      intro h
      have h1 : b₁.1.1.1 = q₂.1.1 + 1 := by
        have := congrArg (fun p : Fin (M + 2) × Fin (M + 2) ↦ p.1.1) h
        simpa [laplaceInteriorEmbed] using this
      have h2 : b₁.1.2.1 = q₂.2.1 + 1 := by
        have := congrArg (fun p : Fin (M + 2) × Fin (M + 2) ↦ p.2.1) h
        simpa [laplaceInteriorEmbed] using this
      have hb := b₁.2
      omega
    simpa [laplaceSplitEquiv, hne] using
      laplaceStateMatrix_boundary_row M b₁ (laplaceInteriorEmbed M q₂)
  · simp only [Matrix.submatrix_apply, laplaceSplitEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    rw [laplaceStateMatrix_boundary_row M b₁ b₂.1]
    simp [Subtype.ext_iff]

/-- The 2D discrete Dirichlet Laplacian `Matrix.kroneckerSum (Matrix.poissonTridiag M)
(Matrix.poissonTridiag M)` is symmetric positive definite for every `M : ℕ`. -/
theorem posDef_kroneckerSum_poissonTridiag (M : ℕ) :
    (Matrix.kroneckerSum (Matrix.poissonTridiag M) (Matrix.poissonTridiag M)).PosDef := by
  let K := Matrix.kroneckerSum (Matrix.poissonTridiag M) (Matrix.poissonTridiag M)
  have hsym : K.IsSymm :=
    (Matrix.isSymm_poissonTridiag M).kroneckerSum (Matrix.isSymm_poissonTridiag M)
  have hacc : K.IsStrictlyAccretive :=
    Matrix.isStrictlyAccretive_kroneckerSum_of_left
      (Matrix.posDef_poissonTridiag M).isStrictlyAccretive
      (Matrix.posDef_poissonTridiag M).isStrictlyAccretive.isAccretive
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsym)
    fun v hv ↦ ?_
  rw [star_trivial]
  exact Matrix.isStrictlyAccretive_real_iff_dotProduct.mp hacc v hv

/-- Symmetry of the interior 2D discrete Laplacian block
`-Matrix.kroneckerSum (Matrix.poissonTridiag M) (Matrix.poissonTridiag M)`. -/
theorem isSymm_neg_kroneckerSum_poissonTridiag (M : ℕ) :
    (-Matrix.kroneckerSum (Matrix.poissonTridiag M) (Matrix.poissonTridiag M)).IsSymm :=
  ((Matrix.isSymm_poissonTridiag M).kroneckerSum (Matrix.isSymm_poissonTridiag M)).neg

/-- Negative definiteness of the interior 2D discrete Laplacian block
`-Matrix.kroneckerSum (Matrix.poissonTridiag M) (Matrix.poissonTridiag M)`:
`v ⬝ᵥ ((-K) *ᵥ v) < 0` for all `v ≠ 0`. -/
theorem negDef_neg_kroneckerSum_poissonTridiag (M : ℕ) (v : Fin M × Fin M → ℝ) (hv : v ≠ 0) :
    v ⬝ᵥ ((-Matrix.kroneckerSum (Matrix.poissonTridiag M) (Matrix.poissonTridiag M)) *ᵥ v) <
      0 := by
  have hpos := (posDef_kroneckerSum_poissonTridiag M).dotProduct_mulVec_pos hv
  rw [star_trivial] at hpos
  rw [Matrix.neg_mulVec, dotProduct_neg]
  linarith

/-- `laplaceStateMatrix M` is nonsingular (`IsUnit`) for every `M : ℕ`, including `M = 0`. -/
theorem laplaceStateMatrix_isUnit (M : ℕ) : IsUnit (laplaceStateMatrix M) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet_eq : (laplaceStateMatrix M).det =
      ((-Matrix.kroneckerSum (Matrix.poissonTridiag M) (Matrix.poissonTridiag M)).det) *
        (1 : Matrix (LaplaceBoundaryIdx M) (LaplaceBoundaryIdx M) ℝ).det := by
    rw [← Matrix.det_submatrix_equiv_self (laplaceSplitEquiv M) (laplaceStateMatrix M),
      submatrix_laplaceSplitEquiv_laplaceStateMatrix, Matrix.det_fromBlocks_zero₂₁]
  rw [hdet_eq, Matrix.det_one, mul_one, Matrix.det_neg]
  have hk_pos : 0 < (Matrix.kroneckerSum (Matrix.poissonTridiag M) (Matrix.poissonTridiag M)).det :=
    (posDef_kroneckerSum_poissonTridiag M).det_pos
  have hk_ne : (Matrix.kroneckerSum (Matrix.poissonTridiag M) (Matrix.poissonTridiag M)).det ≠ 0 :=
    hk_pos.ne'
  have hpow_ne : ((-1 : ℝ) ^ Fintype.card (Fin M × Fin M)) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  exact (mul_ne_zero hpow_ne hk_ne).isUnit

/-- The flattened `(M + 2)² × (M + 2)²` Laplace discretization matrix `laplaceStateMatrixFlat M`
is a unit for every `M : ℕ`. -/
theorem laplaceStateMatrixFlat_isUnit (M : ℕ) : IsUnit (laplaceStateMatrixFlat M) := by
  rw [Matrix.isUnit_iff_isUnit_det, laplaceStateMatrixFlat_def, Matrix.det_submatrix_equiv_self]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (laplaceStateMatrix_isUnit M)

/-- Right-hand side vector `b(z) : EuclideanSpace ℝ (Fin (M + 2) × Fin (M + 2))` for the 2D
Laplace Dirichlet problem: zero everywhere except `j = M + 1` (`∂Ω₄`, `x = 1`), where entry
`(M + 1, k)` equals `laplaceBoundaryPoly z (odeGridPoint M k)`. -/
@[expose, nolint defsWithUnderscore]
def laplaceRhs (ℓ M : ℕ) (z : EuclideanSpace ℝ (Fin (ℓ + 1))) :
    EuclideanSpace ℝ (Fin (M + 2) × Fin (M + 2)) :=
  WithLp.toLp 2 fun p : Fin (M + 2) × Fin (M + 2) ↦
    if p.1.1 = M + 1 then laplaceBoundaryPoly z (odeGridPoint M p.2.1) else 0

/-- Definitional unfolding of `laplaceRhs`. -/
theorem laplaceRhs_def (ℓ M : ℕ) (z : EuclideanSpace ℝ (Fin (ℓ + 1))) :
    laplaceRhs ℓ M z =
      WithLp.toLp 2 fun p : Fin (M + 2) × Fin (M + 2) ↦
        if p.1.1 = M + 1 then laplaceBoundaryPoly z (odeGridPoint M p.2.1) else 0 :=
  rfl

/-- Componentwise formula for `laplaceRhs`. -/
@[simp, grind =]
theorem laplaceRhs_apply (ℓ M : ℕ) (z : EuclideanSpace ℝ (Fin (ℓ + 1)))
    (p : Fin (M + 2) × Fin (M + 2)) :
    laplaceRhs ℓ M z p =
      if p.1.1 = M + 1 then laplaceBoundaryPoly z (odeGridPoint M p.2.1) else 0 :=
  rfl

/-- Exact discrete 2D Laplace state `u(z) = A⁻¹ *ᵥ b(z)` in
`EuclideanSpace ℝ (Fin (M + 2) × Fin (M + 2))`. -/
@[expose, nolint defsWithUnderscore]
def laplaceExactState (ℓ M : ℕ) (z : EuclideanSpace ℝ (Fin (ℓ + 1))) :
    EuclideanSpace ℝ (Fin (M + 2) × Fin (M + 2)) :=
  WithLp.toLp 2 ((laplaceStateMatrix M)⁻¹ *ᵥ (laplaceRhs ℓ M z).ofLp)

/-- Definitional unfolding of `laplaceExactState`. -/
theorem laplaceExactState_def (ℓ M : ℕ) (z : EuclideanSpace ℝ (Fin (ℓ + 1))) :
    laplaceExactState ℓ M z =
      WithLp.toLp 2 ((laplaceStateMatrix M)⁻¹ *ᵥ (laplaceRhs ℓ M z).ofLp) :=
  rfl

/-- Discrete 2D Laplace state residual `R(z, y) = A *ᵥ y - b(z)`. -/
@[expose, nolint defsWithUnderscore]
def laplaceStateResidual (ℓ M : ℕ) (z : EuclideanSpace ℝ (Fin (ℓ + 1)))
    (y : EuclideanSpace ℝ (Fin (M + 2) × Fin (M + 2))) :
    EuclideanSpace ℝ (Fin (M + 2) × Fin (M + 2)) :=
  WithLp.toLp 2 (laplaceStateMatrix M *ᵥ y.ofLp - (laplaceRhs ℓ M z).ofLp)

/-- Definitional unfolding of `laplaceStateResidual`. -/
theorem laplaceStateResidual_def (ℓ M : ℕ) (z : EuclideanSpace ℝ (Fin (ℓ + 1)))
    (y : EuclideanSpace ℝ (Fin (M + 2) × Fin (M + 2))) :
    laplaceStateResidual ℓ M z y =
      WithLp.toLp 2 (laplaceStateMatrix M *ᵥ y.ofLp - (laplaceRhs ℓ M z).ofLp) :=
  rfl

/-- `laplaceExactState ℓ M z` solves the 2D Laplace discrete state equation `A *ᵥ y = b(z)`. -/
theorem laplaceStateMatrix_mulVec_laplaceExactState (ℓ M : ℕ)
    (z : EuclideanSpace ℝ (Fin (ℓ + 1))) :
    laplaceStateMatrix M *ᵥ (laplaceExactState ℓ M z).ofLp = (laplaceRhs ℓ M z).ofLp := by
  have hdet : IsUnit (laplaceStateMatrix M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (laplaceStateMatrix_isUnit M)
  rw [laplaceExactState_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- The discrete 2D Laplace state residual vanishes identically at `laplaceExactState ℓ M z`. -/
@[simp]
theorem laplaceStateResidual_laplaceExactState (ℓ M : ℕ)
    (z : EuclideanSpace ℝ (Fin (ℓ + 1))) :
    laplaceStateResidual ℓ M z (laplaceExactState ℓ M z) = 0 := by
  ext p
  rw [laplaceStateResidual_def]
  simp [laplaceStateMatrix_mulVec_laplaceExactState]

/-- Uniqueness of the discrete 2D Laplace state solution: any `y` solving
`laplaceStateResidual ℓ M z y = 0` equals `laplaceExactState ℓ M z`. -/
theorem eq_laplaceExactState_of_laplaceStateResidual_eq_zero (ℓ M : ℕ)
    (z : EuclideanSpace ℝ (Fin (ℓ + 1)))
    {y : EuclideanSpace ℝ (Fin (M + 2) × Fin (M + 2))}
    (hy : laplaceStateResidual ℓ M z y = 0) :
    y = laplaceExactState ℓ M z := by
  have hdet : IsUnit (laplaceStateMatrix M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (laplaceStateMatrix_isUnit M)
  have hmul : laplaceStateMatrix M *ᵥ y.ofLp = (laplaceRhs ℓ M z).ofLp :=
    sub_eq_zero.mp (congrArg WithLp.ofLp hy)
  apply WithLp.ofLp_injective 2
  rw [laplaceExactState_def, WithLp.ofLp_toLp, ← hmul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Unique solvability of the discrete 2D Laplace state equation `laplaceStateResidual ℓ M z y = 0`.
-/
theorem existsUnique_laplaceExactState_eq_zero (ℓ M : ℕ)
    (z : EuclideanSpace ℝ (Fin (ℓ + 1))) :
    ∃! y : EuclideanSpace ℝ (Fin (M + 2) × Fin (M + 2)),
      laplaceStateResidual ℓ M z y = 0 :=
  ⟨laplaceExactState ℓ M z, laplaceStateResidual_laplaceExactState ℓ M z,
    fun _ hy ↦ eq_laplaceExactState_of_laplaceStateResidual_eq_zero ℓ M z hy⟩

/-- Full-space objective `F(z, y) = ∑ p ∈ idxSet, (y p - uRef p)²` for Case Study 2. -/
@[expose, nolint defsWithUnderscore]
def laplaceFullObj (ℓ M : ℕ) (idxSet : Finset (Fin (M + 2) × Fin (M + 2)))
    (uRef : Fin (M + 2) × Fin (M + 2) → ℝ)
    (_z : EuclideanSpace ℝ (Fin (ℓ + 1)))
    (y : EuclideanSpace ℝ (Fin (M + 2) × Fin (M + 2))) : ℝ :=
  ∑ p ∈ idxSet, (y p - uRef p) ^ 2

/-- Definitional unfolding of `laplaceFullObj`. -/
theorem laplaceFullObj_def (ℓ M : ℕ) (idxSet : Finset (Fin (M + 2) × Fin (M + 2)))
    (uRef : Fin (M + 2) × Fin (M + 2) → ℝ) (z : EuclideanSpace ℝ (Fin (ℓ + 1)))
    (y : EuclideanSpace ℝ (Fin (M + 2) × Fin (M + 2))) :
    laplaceFullObj ℓ M idxSet uRef z y = ∑ p ∈ idxSet, (y p - uRef p) ^ 2 := rfl

/-- Reduced-space objective `F̃(z) = ∑ p ∈ idxSet, (u_p(z) - uRef p)²` for Case Study 2. -/
@[expose, nolint defsWithUnderscore]
def laplaceReducedObj (ℓ M : ℕ) (idxSet : Finset (Fin (M + 2) × Fin (M + 2)))
    (uRef : Fin (M + 2) × Fin (M + 2) → ℝ) (z : EuclideanSpace ℝ (Fin (ℓ + 1))) : ℝ :=
  ∑ p ∈ idxSet, (laplaceExactState ℓ M z p - uRef p) ^ 2

/-- Definitional unfolding of `laplaceReducedObj`. -/
theorem laplaceReducedObj_def (ℓ M : ℕ) (idxSet : Finset (Fin (M + 2) × Fin (M + 2)))
    (uRef : Fin (M + 2) × Fin (M + 2) → ℝ) (z : EuclideanSpace ℝ (Fin (ℓ + 1))) :
    laplaceReducedObj ℓ M idxSet uRef z =
      ∑ p ∈ idxSet, (laplaceExactState ℓ M z p - uRef p) ^ 2 :=
  rfl

/-- Exact reduction identity `laplaceReducedObj = laplaceFullObj ... (laplaceExactState ...)`. -/
@[simp, grind =]
theorem laplaceReducedObj_eq_laplaceFullObj (ℓ M : ℕ)
    (idxSet : Finset (Fin (M + 2) × Fin (M + 2)))
    (uRef : Fin (M + 2) × Fin (M + 2) → ℝ) (z : EuclideanSpace ℝ (Fin (ℓ + 1))) :
    laplaceReducedObj ℓ M idxSet uRef z =
      laplaceFullObj ℓ M idxSet uRef z (laplaceExactState ℓ M z) :=
  rfl

/-- Fréchet differentiability of `laplaceRhs ℓ M` at every control `z`. -/
theorem differentiableAt_laplaceRhs (ℓ M : ℕ) (z : EuclideanSpace ℝ (Fin (ℓ + 1))) :
    DifferentiableAt ℝ (laplaceRhs ℓ M) z := by
  let iso : EuclideanSpace ℝ (Fin (M + 2) × Fin (M + 2)) ≃L[ℝ]
      (Fin (M + 2) × Fin (M + 2) → ℝ) :=
    EuclideanSpace.equiv (Fin (M + 2) × Fin (M + 2)) ℝ
  refine iso.comp_differentiableAt_iff.mp ?_
  rw [differentiableAt_pi]
  intro p
  change DifferentiableAt ℝ (fun w ↦ laplaceRhs ℓ M w p) z
  simp only [laplaceRhs_apply]
  split_ifs
  · simp only [laplaceBoundaryPoly_def]
    exact DifferentiableAt.fun_sum fun k _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (ℓ + 1)) k).differentiableAt).mul
        (differentiableAt_const _)
  · exact differentiableAt_const _

/-- Fréchet differentiability of `laplaceExactState ℓ M` at every control `z`. -/
theorem differentiableAt_laplaceExactState (ℓ M : ℕ) (z : EuclideanSpace ℝ (Fin (ℓ + 1))) :
    DifferentiableAt ℝ (laplaceExactState ℓ M) z := by
  have hA : ∀ p q : Fin (M + 2) × Fin (M + 2),
      DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin (ℓ + 1)) ↦ laplaceStateMatrix M p q) z :=
    fun _ _ ↦ differentiableAt_const _
  have hb : ∀ p : Fin (M + 2) × Fin (M + 2),
      DifferentiableAt ℝ (fun w ↦ (laplaceRhs ℓ M w).ofLp p) z := fun p ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (M + 2) × Fin (M + 2)) p).differentiableAt.comp z
      (differentiableAt_laplaceRhs ℓ M z))
  have hmul := differentiableAt_matrix_inv_mulVec (fun _ ↦ laplaceStateMatrix M)
    (fun w ↦ (laplaceRhs ℓ M w).ofLp) z hA hb (laplaceStateMatrix_isUnit M)
  exact (EuclideanSpace.equiv (Fin (M + 2) × Fin (M + 2)) ℝ).symm.differentiableAt.comp z hmul

/-- Fréchet differentiability of `laplaceReducedObj ℓ M idxSet uRef` at every control `z`. -/
theorem differentiableAt_laplaceReducedObj (ℓ M : ℕ)
    (idxSet : Finset (Fin (M + 2) × Fin (M + 2)))
    (uRef : Fin (M + 2) × Fin (M + 2) → ℝ) (z : EuclideanSpace ℝ (Fin (ℓ + 1))) :
    DifferentiableAt ℝ (laplaceReducedObj ℓ M idxSet uRef) z := by
  have hcomp : ∀ p : Fin (M + 2) × Fin (M + 2),
      DifferentiableAt ℝ (fun w ↦ laplaceExactState ℓ M w p) z := fun p ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (M + 2) × Fin (M + 2)) p).differentiableAt.comp z
      (differentiableAt_laplaceExactState ℓ M z))
  change DifferentiableAt ℝ (fun w ↦ ∑ p ∈ idxSet, (laplaceExactState ℓ M w p - uRef p) ^ 2) z
  exact DifferentiableAt.fun_sum fun p _ ↦
    ((hcomp p).sub (differentiableAt_const _)).pow 2

/-- Section 6.2 reference control vector `z_ref = [0, 1, -1]ᵀ` (`ℓ = 2`). -/
@[expose, nolint defsWithUnderscore]
def caseStudy2ZRef : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 1, -1]

/-- Section 6.2 initial control iterate `z₀ = [0.5, 1.0, 0.25]ᵀ` (`ℓ = 2`). -/
@[expose, nolint defsWithUnderscore]
def caseStudy2Z0 : EuclideanSpace ℝ (Fin 3) :=
  !₂[0.5, 1.0, 0.25]

/-- Evaluation of the boundary polynomial at `caseStudy2ZRef`: `f(y; z_ref) = y - y²`. -/
@[simp, grind =]
theorem laplaceBoundaryPoly_caseStudy2ZRef (y : ℝ) :
    laplaceBoundaryPoly caseStudy2ZRef y = y - y ^ 2 := by
  simp [laplaceBoundaryPoly_def, caseStudy2ZRef, Fin.sum_univ_three]
  ring

/-- Evaluation of the boundary polynomial at `caseStudy2Z0`: `f(y; z₀) = 0.5 + y + 0.25 y²`. -/
@[simp, grind =]
theorem laplaceBoundaryPoly_caseStudy2Z0 (y : ℝ) :
    laplaceBoundaryPoly caseStudy2Z0 y = 0.5 + y + 0.25 * y ^ 2 := by
  rw [laplaceBoundaryPoly_def, Fin.sum_univ_three]
  simp only [caseStudy2Z0, Fin.isValue, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, pow_zero, pow_one, Fin.val_zero, Fin.val_one,
    Fin.val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  norm_num

/-- Concrete `M = 1` sanity witness for Case Study 2: invertibility of `laplaceStateMatrix 1` and
`laplaceStateMatrixFlat 1`, together with the `M = 1` interior Laplacian `T₁ ⊕ T₁` having
determinant `4`. -/
theorem caseStudy2_fin_one_witness :
    IsUnit (laplaceStateMatrix 1) ∧
      IsUnit (laplaceStateMatrixFlat 1) ∧
      (Matrix.kroneckerSum (Matrix.poissonTridiag 1) (Matrix.poissonTridiag 1)).det = 4 := by
  refine ⟨laplaceStateMatrix_isUnit 1, laplaceStateMatrixFlat_isUnit 1, ?_⟩
  have hmat : Matrix.kroneckerSum (Matrix.poissonTridiag 1) (Matrix.poissonTridiag 1) =
      Matrix.of fun _ _ : Fin 1 × Fin 1 ↦ (4 : ℝ) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁; fin_cases i₂; fin_cases j₁; fin_cases j₂
    simp [Matrix.kroneckerSum_apply, Matrix.poissonTridiag_apply]
    norm_num
  rw [hmat, Matrix.det_eq_elem_of_subsingleton _ (0, 0)]
  rfl

/-- Concrete `M = 1, ℓ = 2` state-evaluation witness for Case Study 2: at `caseStudy2ZRef`
(`f(y; z_ref) = y - y²`), the boundary midpoint value is `f(1/2; z_ref) = 1/4` and the unique
interior solution at `(1, 1)` satisfies `laplaceExactState 2 1 caseStudy2ZRef (1, 1) = 1 / 16`. -/
theorem caseStudy2_exact_state_fin_one_witness :
    (laplaceRhs 2 1 caseStudy2ZRef) (2, 1) = 1 / 4 ∧
      laplaceExactState 2 1 caseStudy2ZRef (1, 1) = 1 / 16 := by
  have hsol := laplaceStateMatrix_mulVec_laplaceExactState 2 1 caseStudy2ZRef
  have hrhs21 : laplaceRhs 2 1 caseStudy2ZRef (2, 1) = 1 / 4 := by
    rw [laplaceRhs_apply]
    have hpt : odeGridPoint 1 1 = 1 / 2 := by rw [odeGridPoint_def]; norm_num
    simp [hpt]
    norm_num
  have hrow11 := congrFun hsol (1, 1)
  have hrow_bd : ∀ p : Fin 3 × Fin 3,
      p.1.1 = 0 ∨ p.1.1 = 2 ∨ p.2.1 = 0 ∨ p.2.1 = 2 →
      (laplaceExactState 2 1 caseStudy2ZRef).ofLp p = (laplaceRhs 2 1 caseStudy2ZRef).ofLp p := by
    intro p hp
    have hrowp := congrFun hsol p
    have hbd_row : ∀ q : Fin 3 × Fin 3,
        laplaceStateMatrix 1 p q = if p = q then 1 else 0 := by
      intro q
      exact laplaceStateMatrix_boundary_row 1 ⟨p, hp⟩ q
    have hmul_p : (laplaceStateMatrix 1 *ᵥ (laplaceExactState 2 1 caseStudy2ZRef).ofLp) p =
        (laplaceExactState 2 1 caseStudy2ZRef).ofLp p := by
      simp only [Matrix.mulVec, dotProduct]
      simp_rw [hbd_row]
      simp
    rwa [hmul_p] at hrowp
  have h01 : (laplaceExactState 2 1 caseStudy2ZRef).ofLp (0, 1) = 0 := by
    rw [hrow_bd (0, 1) (Or.inl rfl)]
    simp [laplaceRhs_apply]
  have h21 : (laplaceExactState 2 1 caseStudy2ZRef).ofLp (2, 1) = 1 / 4 := by
    rw [hrow_bd (2, 1) (Or.inr (Or.inl rfl))]
    exact hrhs21
  have h10 : (laplaceExactState 2 1 caseStudy2ZRef).ofLp (1, 0) = 0 := by
    rw [hrow_bd (1, 0) (Or.inr (Or.inr (Or.inl rfl)))]
    simp [laplaceRhs_apply]
  have h12 : (laplaceExactState 2 1 caseStudy2ZRef).ofLp (1, 2) = 0 := by
    rw [hrow_bd (1, 2) (Or.inr (Or.inr (Or.inr rfl)))]
    simp [laplaceRhs_apply]
  have hrhs11 : (laplaceRhs 2 1 caseStudy2ZRef).ofLp (1, 1) = 0 := by
    simp [laplaceRhs_apply]
  have h11_eq : -4 * (laplaceExactState 2 1 caseStudy2ZRef).ofLp (1, 1) + 1 / 4 = 0 := by
    have hexpand :
        (laplaceStateMatrix 1 *ᵥ (laplaceExactState 2 1 caseStudy2ZRef).ofLp) (1, 1) =
          -4 * (laplaceExactState 2 1 caseStudy2ZRef).ofLp (1, 1) + 1 / 4 := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
        laplaceStateMatrix_apply, laplaceDiagBlock_apply, laplaceOffBlock_apply,
        h01, h21, h10, h12]
    linarith [hrow11, hrhs11, hexpand]
  refine ⟨hrhs21, ?_⟩
  linarith

end CaseStudy2

end Papers.arxiv_2510_17581

end
