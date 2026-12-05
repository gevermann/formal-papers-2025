module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghwa Kim, Jaewook Lee, Chulhee Yun,
   "Provable Benefit of Random Permutations over Uniform Sampling in Stochastic Coordinate
   Descent", arXiv:2505.23152, https://arxiv.org/abs/2505.23152. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import PaperLib.Analysis.Matrix.HermitianInverse

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Core Definitions for RCD and RPCD on Quadratic Objectives

This module defines the problem setting, iteration matrices, trajectories, uniform expectations,
matrix operators, and permutation-invariant Hessian classes for random coordinate descent (RCD)
and random-permutation coordinate descent (RPCD) on positive-definite quadratic objectives.

## Main declarations

- `quadObj`: the quadratic objective $f(x) = \frac{1}{2} x^\top A x$ on `EuclideanSpace ℝ (Fin n)`.
- `IsUnitDiag`, `diagPart`, `scaledHessian`, `sigmaParam`: unit-diagonal assumption, diagonal part
  $D = \mathrm{diag}(a_{11}, \dots, a_{nn})$, symmetrically scaled Hessian $D^{-1/2} A D^{-1/2}$,
  and condition parameter $\sigma = \lambda_{\min}(D^{-1} A)$.
- `unitMat`, `rcdStepMatrix`, `tril`, `rpcdPermMatrix`, `gammaMatrix`, `rpcdEpochMatrix`: single
  RCD step matrix $T_{A, i}^{\mathrm{RCD}}$ and single RPCD epoch matrix $T_{A, p}^{\mathrm{RPCD}}$.
- `cdStep`, `rcdIterate`, `rpcdEpochStep`, `rpcdIterate`, `unifExpect`, `rcdExpNormSq`,
  `rpcdExpNormSq`, `rcdExpQuad`, `rpcdExpQuad`: coordinate descent trajectories and expected
  squared Euclidean norms and quadratic convergence measures.
- `rcdOp`, `rpcdOp`: the linear matrix operators $\mathcal{M}_A^{\mathrm{RCD}}$ and
  $\mathcal{M}_A^{\mathrm{RPCD}}$ on `Matrix (Fin n) (Fin n) ℝ`.
- `onesMat`, `piMatrix`, `blockPiMatrix`, `IsSignVec`, `signFlipMat`, `hessianClassPI`,
  `hessianClass`: the permutation-invariant and sign-flipped Hessian classes
  $\mathcal{A}_\sigma^{\mathrm{PI}}$ and $\mathcal{A}_\sigma$.

## Source correspondence

Formalizes Section 2 (`sec2.tex`, `ass:unitdiag`, `eq:rcdmatrix`, `eq:rpcdmatrix`) and the
Hessian classes of Section 3.2 (`sec3.tex:53-61`) of `arXiv:2505.23152`.

## Formalization Notes

None.
-/

open scoped Matrix InnerProductSpace BigOperators

namespace Papers.arxiv_2505_23152

public section

variable {n : ℕ}

/-! ### Quadratic objective, diagonal scaling, and condition parameter -/

/-- The quadratic objective function $f(x) = \frac{1}{2} x^\top A x$ on $\mathbb{R}^n$. -/
noncomputable def quadObj (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ

theorem quadObj_def (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadObj A x = (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ := by rfl

theorem quadObj_eq_dotProduct (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadObj A x = (1 / 2 : ℝ) * (WithLp.ofLp x ⬝ᵥ (A *ᵥ WithLp.ofLp x)) := by
  rw [quadObj_def, EuclideanSpace.inner_eq_star_dotProduct]
  congr 1
  rw [dotProduct_comm]
  rfl

theorem quadObj_nonneg_of_posSemidef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ quadObj A x := by
  rw [quadObj_eq_dotProduct]
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (WithLp.ofLp x)
  simp only [star_trivial] at h
  linarith

theorem quadObj_pos_of_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < quadObj A x := by
  rw [quadObj_eq_dotProduct]
  have hx' : WithLp.ofLp x ≠ 0 := by
    intro h0
    apply hx
    exact (WithLp.ofLp_injective 2) h0
  have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx'
  simp only [star_trivial] at h
  linarith

/-- Unit-diagonal condition (`ass:unitdiag`): the Hessian $A$ has all diagonal entries equal to
$1$. -/
def IsUnitDiag (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i : Fin n, A i i = 1

theorem isUnitDiag_def (A : Matrix (Fin n) (Fin n) ℝ) :
    IsUnitDiag A ↔ ∀ i : Fin n, A i i = 1 := by rfl

@[simp]
theorem isUnitDiag_one : IsUnitDiag (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro i; simp

theorem IsUnitDiag.apply {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnitDiag A) (i : Fin n) :
    A i i = 1 := hA i

/-- The diagonal part $D = \mathrm{diag}(a_{11}, \dots, a_{nn})$ of a matrix $A$. -/
def diagPart (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal A.diag

theorem diagPart_def (A : Matrix (Fin n) (Fin n) ℝ) :
    diagPart A = Matrix.diagonal A.diag := by rfl

@[simp]
theorem diagPart_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    diagPart A i j = if i = j then A i i else 0 := by
  simp [diagPart_def, Matrix.diagonal_apply]

theorem diagPart_eq_one_of_isUnitDiag {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnitDiag A) :
    diagPart A = 1 := by
  ext i j
  simp [hA i, Matrix.one_apply]

theorem diagPart_posSemidef_of_posSemidef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    (diagPart A).PosSemidef := by
  rw [diagPart_def]
  exact Matrix.PosSemidef.diagonal (fun _ ↦ hA.diag_nonneg)

theorem diagPart_posDef_of_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (diagPart A).PosDef := by
  rw [diagPart_def]
  exact Matrix.PosDef.diagonal (fun _ ↦ hA.diag_pos)

/-- The symmetrically diagonally scaled Hessian $D^{-1/2} A D^{-1/2}$, which is symmetric
positive definite with unit diagonals whenever $A$ is positive definite. -/
noncomputable def scaledHessian (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹) * A *
    Matrix.diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹)

theorem scaledHessian_def (A : Matrix (Fin n) (Fin n) ℝ) :
    scaledHessian A =
      Matrix.diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹) * A *
        Matrix.diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹) := by rfl

@[simp]
theorem scaledHessian_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    scaledHessian A i j = (Real.sqrt (A i i))⁻¹ * A i j * (Real.sqrt (A j j))⁻¹ := by
  simp [scaledHessian_def, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]

theorem scaledHessian_eq_self_of_isUnitDiag {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnitDiag A) :
    scaledHessian A = A := by
  ext i j
  simp [hA i, hA j]

theorem scaledHessian_isUnitDiag {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    IsUnitDiag (scaledHessian A) := by
  intro i
  have hpos : 0 < A i i := hA.diag_pos
  rw [scaledHessian_apply]
  have hsq : Real.sqrt (A i i) * Real.sqrt (A i i) = A i i := Real.mul_self_sqrt hpos.le
  have hne : Real.sqrt (A i i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]
  linarith

theorem scaledHessian_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (scaledHessian A).PosDef := by
  rw [scaledHessian_def]
  have hD : (Matrix.diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹)).IsHermitian := by simp
  have hmul : Matrix.diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹) * A *
      (Matrix.diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹))ᴴ =
      Matrix.diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹) * A *
        Matrix.diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹) := by
    rw [hD.eq]
  rw [← hmul]
  refine hA.mul_mul_conjTranspose_same ?_
  rw [Matrix.vecMul_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  exact inv_ne_zero (Real.sqrt_pos.mpr hA.diag_pos).ne'

/-- The condition parameter $\sigma = \lambda_{\min}(D^{-1} A) =
\lambda_{\min}(D^{-1/2} A D^{-1/2})$ for a positive-definite Hessian $A$, defaulting to $0$ outside
the positive-definite cone or when $n = 0$. -/
noncomputable def sigmaParam (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := by
  classical
  exact if hn : 0 < n then
    if hA : A.PosDef then
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      (scaledHessian_posDef hA).isHermitian.minEigenvalue
    else 0
  else 0

theorem sigmaParam_eq_minEigenvalue_scaled [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) :
    sigmaParam A = (scaledHessian_posDef hA).isHermitian.minEigenvalue := by
  classical
  have hn : 0 < n := NeZero.pos n
  simp [sigmaParam, hn, hA]

theorem sigmaParam_eq_minEigenvalue_of_isUnitDiag [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hu : IsUnitDiag A) :
    sigmaParam A = hA.isHermitian.minEigenvalue := by
  rw [sigmaParam_eq_minEigenvalue_scaled hA]
  have hS : scaledHessian A = A := scaledHessian_eq_self_of_isUnitDiag hu
  exact Matrix.IsHermitian.minEigenvalue_congr hS _ _

theorem sigmaParam_pos [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    0 < sigmaParam A := by
  rw [sigmaParam_eq_minEigenvalue_scaled hA]
  have hS := scaledHessian_posDef hA
  have hmem := hS.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
  rcases hmem with ⟨i, hi⟩
  rw [← hi]
  exact hS.eigenvalues_pos i

theorem sigmaParam_le_one [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    sigmaParam A ≤ 1 := by
  rw [sigmaParam_eq_minEigenvalue_scaled hA]
  have hS := scaledHessian_posDef hA
  have hunit := scaledHessian_isUnitDiag hA
  have htr : (scaledHessian A).trace = (n : ℝ) := by
    rw [Matrix.trace]
    have hsum1 : ∑ i : Fin n, (scaledHessian A).diag i = ∑ _i : Fin n, (1 : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ hunit.apply i
    rw [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsum : ∑ i : Fin n, hS.isHermitian.eigenvalues i = (n : ℝ) := by
    have hpow := hS.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1
    simp only [pow_one, htr] at hpow
    exact hpow.symm
  have hle : ∑ _i : Fin n, hS.isHermitian.minEigenvalue ≤
      ∑ i : Fin n, hS.isHermitian.eigenvalues i :=
    Finset.sum_le_sum fun i _ ↦ hS.isHermitian.minEigenvalue_le_eigenvalues i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum] at hle
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  nlinarith

/-! ### Elementary matrices, lower triangular part, and permutation matrices -/

/-- The rank-one coordinate projector $E_i = e_i e_i^\top$. -/
def unitMat (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.single i i 1

theorem unitMat_def (i : Fin n) : unitMat i = Matrix.single i i (1 : ℝ) := by rfl

@[simp]
theorem unitMat_apply (i r c : Fin n) :
    unitMat i r c = if r = i ∧ c = i then 1 else 0 := by
  simp only [unitMat_def, Matrix.single_apply]
  congr 1
  exact propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩

@[simp]
theorem unitMat_transpose (i : Fin n) : (unitMat i)ᵀ = unitMat i := by
  ext r c
  simp [and_comm]

theorem unitMat_mul_unitMat (i j : Fin n) :
    unitMat i * unitMat j = if i = j then unitMat i else 0 := by
  ext r c
  simp only [Matrix.mul_apply, unitMat_apply]
  split_ifs with hij
  · subst hij
    rw [Finset.sum_eq_single i]
    · by_cases hr : r = i <;> by_cases hc : c = i <;> simp [hr, hc]
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ i)).elim
  · apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hki]

theorem sum_unitMat : ∑ i : Fin n, unitMat i = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext r c
  simp only [Matrix.sum_apply, unitMat_apply, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc
    rw [Finset.sum_eq_single r]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ r)).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hrc h).elim)]
    apply Finset.sum_eq_zero
    intro k _
    split_ifs with h
    · exact (hrc (h.1.trans h.2.symm)).elim
    · rfl

/-- Single-iteration RCD update matrix $T_{A, i}^{\mathrm{RCD}} = I - \frac{1}{a_{ii}} E_i A$. -/
noncomputable def rcdStepMatrix (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - (A i i)⁻¹ • (unitMat i * A)

theorem rcdStepMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rcdStepMatrix A i = 1 - (A i i)⁻¹ • (unitMat i * A) := by rfl

@[simp]
theorem rcdStepMatrix_apply (A : Matrix (Fin n) (Fin n) ℝ) (i r c : Fin n) :
    rcdStepMatrix A i r c = (if r = c then 1 else 0) -
      if r = i then (A i i)⁻¹ * A i c else 0 := by
  simp only [rcdStepMatrix_def, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, unitMat_apply]
  congr 1
  by_cases hr : r = i
  · subst hr
    rw [Finset.sum_eq_single r]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ r)).elim
  · simp [hr]

theorem rcdStepMatrix_of_isUnitDiag {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnitDiag A) (i : Fin n) :
    rcdStepMatrix A i = 1 - unitMat i * A := by
  simp [rcdStepMatrix_def, hA i]

/-- The lower-triangular part $\mathrm{tril}(A)$ of $A$, including the diagonal. -/
def tril (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j ≤ i then A i j else 0

theorem tril_def (A : Matrix (Fin n) (Fin n) ℝ) :
    tril A = Matrix.of fun i j ↦ if j ≤ i then A i j else 0 := by rfl

@[simp]
theorem tril_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    tril A i j = if j ≤ i then A i j else 0 := by rfl

theorem tril_isLowerTriangular (A : Matrix (Fin n) (Fin n) ℝ) :
    (tril A).IsLowerTriangular := by
  intro i j hij
  have h : ¬ (j ≤ i) := not_le.mpr hij
  simp [h]

theorem tril_diag (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    tril A i i = A i i := by
  simp

theorem isUnit_tril_of_diag_ne_zero {A : Matrix (Fin n) (Fin n) ℝ} (h : ∀ i, A i i ≠ 0) :
    IsUnit (tril A) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [(tril_isLowerTriangular A).det_ne_zero_iff]
  intro i
  simpa [Matrix.diag] using h i

/-- The permutation matrix $P$ associated with $p \in S_n$ satisfying $P e_j = e_{p(j)}$. -/
def rpcdPermMatrix (p : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  p⁻¹.permMatrix ℝ

theorem rpcdPermMatrix_def (p : Equiv.Perm (Fin n)) :
    rpcdPermMatrix p = p⁻¹.permMatrix ℝ := by rfl

@[simp]
theorem rpcdPermMatrix_apply (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    rpcdPermMatrix p i j = if i = p j then 1 else 0 := by
  simp only [rpcdPermMatrix_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  by_cases h : i = p j
  · subst h; simp
  · have h' : p.symm i ≠ j := fun hc ↦ h (by rw [← hc]; simp)
    simp [h, h']

@[simp]
theorem rpcdPermMatrix_one : rpcdPermMatrix (1 : Equiv.Perm (Fin n)) = 1 := by
  simp [rpcdPermMatrix_def]

theorem rpcdPermMatrix_transpose (p : Equiv.Perm (Fin n)) :
    (rpcdPermMatrix p)ᵀ = p.permMatrix ℝ := by
  simp [rpcdPermMatrix_def, Matrix.transpose_permMatrix]

@[simp]
theorem rpcdPermMatrix_mul (p q : Equiv.Perm (Fin n)) :
    rpcdPermMatrix (p * q) = rpcdPermMatrix p * rpcdPermMatrix q := by
  simp [rpcdPermMatrix_def, mul_inv_rev, Matrix.permMatrix_mul]

@[simp]
theorem rpcdPermMatrix_mul_transpose (p : Equiv.Perm (Fin n)) :
    rpcdPermMatrix p * (rpcdPermMatrix p)ᵀ = 1 := by
  rw [rpcdPermMatrix_transpose, rpcdPermMatrix_def, ← Matrix.permMatrix_mul]
  simp

@[simp]
theorem rpcdPermMatrix_transpose_mul (p : Equiv.Perm (Fin n)) :
    (rpcdPermMatrix p)ᵀ * rpcdPermMatrix p = 1 := by
  rw [rpcdPermMatrix_transpose, rpcdPermMatrix_def, ← Matrix.permMatrix_mul]
  simp

theorem rpcdPermMatrix_mulVec_single (p : Equiv.Perm (Fin n)) (j : Fin n) :
    rpcdPermMatrix p *ᵥ Pi.single j (1 : ℝ) = Pi.single (p j) 1 := by
  ext i
  rw [rpcdPermMatrix_def, Matrix.permMatrix_mulVec, Function.comp_apply]
  by_cases h : i = p j
  · subst h; simp
  · have h' : p.symm i ≠ j := fun hc ↦ h (by rw [← hc]; simp)
    simp [h, h']

theorem rpcdPermMatrix_transpose_mul_mul (A : Matrix (Fin n) (Fin n) ℝ)
    (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    ((rpcdPermMatrix p)ᵀ * A * rpcdPermMatrix p) i j = A (p i) (p j) := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (p j)]
  · rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (p i)]
    · simp [Matrix.transpose_apply]
    · intro k _ hk
      simp [Matrix.transpose_apply, hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk
    simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem rpcdPermMatrix_mul_mul_transpose (A : Matrix (Fin n) (Fin n) ℝ)
    (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    (rpcdPermMatrix p * A * (rpcdPermMatrix p)ᵀ) i j = A (p⁻¹ i) (p⁻¹ j) := by
  have h := rpcdPermMatrix_transpose_mul_mul A p⁻¹ i j
  simpa [rpcdPermMatrix_def, Matrix.transpose_permMatrix] using h

/-- The permuted lower-triangular factor $\Gamma_P = \mathrm{tril}(P^\top A P)$. -/
def gammaMatrix (A : Matrix (Fin n) (Fin n) ℝ) (p : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  tril ((rpcdPermMatrix p)ᵀ * A * rpcdPermMatrix p)

theorem gammaMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (p : Equiv.Perm (Fin n)) :
    gammaMatrix A p = tril ((rpcdPermMatrix p)ᵀ * A * rpcdPermMatrix p) := by rfl

@[simp]
theorem gammaMatrix_apply (A : Matrix (Fin n) (Fin n) ℝ) (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    gammaMatrix A p i j = if j ≤ i then A (p i) (p j) else 0 := by
  rw [gammaMatrix_def, tril_apply, rpcdPermMatrix_transpose_mul_mul]

theorem gammaMatrix_isLowerTriangular (A : Matrix (Fin n) (Fin n) ℝ) (p : Equiv.Perm (Fin n)) :
    (gammaMatrix A p).IsLowerTriangular :=
  tril_isLowerTriangular _

theorem isUnit_gammaMatrix_of_diag_ne_zero {A : Matrix (Fin n) (Fin n) ℝ} (h : ∀ i, A i i ≠ 0)
    (p : Equiv.Perm (Fin n)) : IsUnit (gammaMatrix A p) := by
  rw [gammaMatrix_def]
  apply isUnit_tril_of_diag_ne_zero
  intro i
  rw [rpcdPermMatrix_transpose_mul_mul]
  exact h (p i)

theorem isUnit_gammaMatrix_of_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (p : Equiv.Perm (Fin n)) : IsUnit (gammaMatrix A p) :=
  isUnit_gammaMatrix_of_diag_ne_zero (fun i ↦ (hA.diag_pos (i := i)).ne') p

/-- One-epoch RPCD iteration matrix $T_{A, p}^{\mathrm{RPCD}} = I - P \Gamma_P^{-1} P^\top A$. -/
noncomputable def rpcdEpochMatrix (A : Matrix (Fin n) (Fin n) ℝ) (p : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - rpcdPermMatrix p * (gammaMatrix A p)⁻¹ * (rpcdPermMatrix p)ᵀ * A

theorem rpcdEpochMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (p : Equiv.Perm (Fin n)) :
    rpcdEpochMatrix A p =
      1 - rpcdPermMatrix p * (gammaMatrix A p)⁻¹ * (rpcdPermMatrix p)ᵀ * A := by rfl

/-! ### Coordinate descent trajectories and uniform expectations -/

/-- A single exact coordinate descent step updating coordinate $i$ on
$f(x) = \frac{1}{2} x^\top A x$. -/
noncomputable def cdStep (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (rcdStepMatrix A i).toEuclideanLin x

theorem cdStep_def (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    cdStep A i x = (rcdStepMatrix A i).toEuclideanLin x := by rfl

/-- The RCD iterate $x_T$ after $T$ coordinate updates with index sequence
$\omega : \mathrm{Fin}\, T \to \mathrm{Fin}\, n$. -/
noncomputable def rcdIterate (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ {T : ℕ}, (Fin T → Fin n) → EuclideanSpace ℝ (Fin n)
  | 0, _ => x₀
  | _ + 1, ω => cdStep A (ω (Fin.last _)) (rcdIterate A x₀ (ω ∘ Fin.castSucc))

@[simp]
theorem rcdIterate_zero (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (ω : Fin 0 → Fin n) : rcdIterate A x₀ ω = x₀ := by rfl

@[simp]
theorem rcdIterate_succ (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {T : ℕ}
    (ω : Fin (T + 1) → Fin n) :
    rcdIterate A x₀ ω = cdStep A (ω (Fin.last T)) (rcdIterate A x₀ (ω ∘ Fin.castSucc)) := by rfl

/-- One full epoch of coordinate descent updating coordinates sequentially in order
$p(0), p(1), \dots, p(n-1)$. -/
noncomputable def rpcdEpochStep (A : Matrix (Fin n) (Fin n) ℝ) (p : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Fin.foldl n (fun acc ℓ ↦ cdStep A (p ℓ) acc) x

theorem rpcdEpochStep_def (A : Matrix (Fin n) (Fin n) ℝ) (p : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    rpcdEpochStep A p x = Fin.foldl n (fun acc ℓ ↦ cdStep A (p ℓ) acc) x := by rfl

/-- The RPCD iterate $x_K$ after $K$ epochs with permutation sequence
$\omega : \mathrm{Fin}\, K \to S_n$. -/
noncomputable def rpcdIterate (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ {K : ℕ}, (Fin K → Equiv.Perm (Fin n)) → EuclideanSpace ℝ (Fin n)
  | 0, _ => x₀
  | _ + 1, ω => rpcdEpochStep A (ω (Fin.last _)) (rpcdIterate A x₀ (ω ∘ Fin.castSucc))

@[simp]
theorem rpcdIterate_zero (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (ω : Fin 0 → Equiv.Perm (Fin n)) : rpcdIterate A x₀ ω = x₀ := by rfl

@[simp]
theorem rpcdIterate_succ (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {K : ℕ}
    (ω : Fin (K + 1) → Equiv.Perm (Fin n)) :
    rpcdIterate A x₀ ω =
      rpcdEpochStep A (ω (Fin.last K)) (rpcdIterate A x₀ (ω ∘ Fin.castSucc)) := by rfl

/-- Uniform expectation $\mathbb{E}_{\omega \sim \mathrm{Unif}(\Omega)}[g(\omega)]$ on a finite
sample space $\Omega$. -/
noncomputable def unifExpect {Ω : Type*} [Fintype Ω] (g : Ω → ℝ) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, g ω

theorem unifExpect_def {Ω : Type*} [Fintype Ω] (g : Ω → ℝ) :
    unifExpect g = (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, g ω := by rfl

theorem unifExpect_nonneg {Ω : Type*} [Fintype Ω] {g : Ω → ℝ} (hg : ∀ ω, 0 ≤ g ω) :
    0 ≤ unifExpect g := by
  rw [unifExpect_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun ω _ ↦ hg ω)

theorem unifExpect_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    unifExpect (fun _ : Ω ↦ c) = c := by
  rw [unifExpect_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hne]

/-- Expected squared Euclidean norm $\mathbb{E}[\|x_T\|^2]$ after $T$ RCD iterations. -/
noncomputable def rcdExpNormSq (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (T : ℕ) : ℝ :=
  unifExpect fun ω : Fin T → Fin n ↦ ‖rcdIterate A x₀ ω‖ ^ 2

theorem rcdExpNormSq_def (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    rcdExpNormSq A x₀ T = unifExpect fun ω : Fin T → Fin n ↦ ‖rcdIterate A x₀ ω‖ ^ 2 := by rfl

theorem rcdExpNormSq_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    0 ≤ rcdExpNormSq A x₀ T :=
  unifExpect_nonneg fun _ ↦ sq_nonneg _

@[simp]
theorem rcdExpNormSq_zero (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    rcdExpNormSq A x₀ 0 = ‖x₀‖ ^ 2 := by
  rw [rcdExpNormSq_def]
  exact unifExpect_const _

/-- Expected squared Euclidean norm $\mathbb{E}[\|x_K\|^2]$ after $K$ RPCD epochs. -/
noncomputable def rpcdExpNormSq (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (K : ℕ) : ℝ :=
  unifExpect fun ω : Fin K → Equiv.Perm (Fin n) ↦ ‖rpcdIterate A x₀ ω‖ ^ 2

theorem rpcdExpNormSq_def (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (K : ℕ) :
    rpcdExpNormSq A x₀ K =
      unifExpect fun ω : Fin K → Equiv.Perm (Fin n) ↦ ‖rpcdIterate A x₀ ω‖ ^ 2 := by rfl

theorem rpcdExpNormSq_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (K : ℕ) : 0 ≤ rpcdExpNormSq A x₀ K :=
  unifExpect_nonneg fun _ ↦ sq_nonneg _

@[simp]
theorem rpcdExpNormSq_zero (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    rpcdExpNormSq A x₀ 0 = ‖x₀‖ ^ 2 := by
  rw [rpcdExpNormSq_def]
  exact unifExpect_const _

/-- Expected quadratic convergence measure $\mathbb{E}[\frac{1}{2} x_T^\top \Theta x_T]$ after $T$
RCD iterations. -/
noncomputable def rcdExpQuad (A Θ : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (T : ℕ) : ℝ :=
  unifExpect fun ω : Fin T → Fin n ↦ quadObj Θ (rcdIterate A x₀ ω)

theorem rcdExpQuad_def (A Θ : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    rcdExpQuad A Θ x₀ T = unifExpect fun ω : Fin T → Fin n ↦ quadObj Θ (rcdIterate A x₀ ω) := by
  rfl

/-- Expected quadratic convergence measure $\mathbb{E}[\frac{1}{2} x_K^\top \Theta x_K]$ after $K$
RPCD epochs. -/
noncomputable def rpcdExpQuad (A Θ : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (K : ℕ) : ℝ :=
  unifExpect fun ω : Fin K → Equiv.Perm (Fin n) ↦ quadObj Θ (rpcdIterate A x₀ ω)

theorem rpcdExpQuad_def (A Θ : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (K : ℕ) :
    rpcdExpQuad A Θ x₀ K =
      unifExpect fun ω : Fin K → Equiv.Perm (Fin n) ↦ quadObj Θ (rpcdIterate A x₀ ω) := by rfl

/-! ### Linear matrix operators -/

/-- The RCD matrix operator
$\mathcal{M}_A^{\mathrm{RCD}}(X) =
\mathbb{E}_i[(T_{A,i}^{\mathrm{RCD}})^\top X T_{A,i}^{\mathrm{RCD}}]$. -/
noncomputable def rcdOp (A : Matrix (Fin n) (Fin n) ℝ) :
    Module.End ℝ (Matrix (Fin n) (Fin n) ℝ) where
  toFun X := (n : ℝ)⁻¹ • ∑ i : Fin n, (rcdStepMatrix A i)ᵀ * X * rcdStepMatrix A i
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

theorem rcdOp_apply (A X : Matrix (Fin n) (Fin n) ℝ) :
    rcdOp A X = (n : ℝ)⁻¹ • ∑ i : Fin n, (rcdStepMatrix A i)ᵀ * X * rcdStepMatrix A i := by rfl

/-- The RPCD matrix operator
$\mathcal{M}_A^{\mathrm{RPCD}}(X) =
\mathbb{E}_p[(T_{A,p}^{\mathrm{RPCD}})^\top X T_{A,p}^{\mathrm{RPCD}}]$. -/
noncomputable def rpcdOp (A : Matrix (Fin n) (Fin n) ℝ) :
    Module.End ℝ (Matrix (Fin n) (Fin n) ℝ) where
  toFun X :=
    ((Nat.factorial n : ℝ))⁻¹ •
      ∑ p : Equiv.Perm (Fin n), (rpcdEpochMatrix A p)ᵀ * X * rpcdEpochMatrix A p
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

theorem rpcdOp_apply (A X : Matrix (Fin n) (Fin n) ℝ) :
    rpcdOp A X = ((Nat.factorial n : ℝ))⁻¹ •
      ∑ p : Equiv.Perm (Fin n), (rpcdEpochMatrix A p)ᵀ * X * rpcdEpochMatrix A p := by rfl

/-! ### Permutation-invariant and sign-flipped Hessian classes -/

/-- The all-ones matrix $\mathbf{1}_n \mathbf{1}_n^\top \in \mathbb{R}^{n \times n}$. -/
def onesMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ 1

theorem onesMat_def (n : ℕ) : onesMat n = Matrix.of fun _ _ ↦ (1 : ℝ) := by rfl

@[simp]
theorem onesMat_apply (i j : Fin n) : onesMat n i j = 1 := by rfl

@[simp]
theorem onesMat_transpose : (onesMat n)ᵀ = onesMat n := by
  ext i j; rfl

theorem onesMat_mul_onesMat : onesMat n * onesMat n = (n : ℝ) • onesMat n := by
  ext i j
  simp [Matrix.mul_apply]

theorem onesMat_posSemidef : (onesMat n).PosSemidef := by
  have h : onesMat n = (Matrix.of fun (_ : Fin 1) (_ : Fin n) ↦ (1 : ℝ))ᴴ *
      (Matrix.of fun (_ : Fin 1) (_ : Fin n) ↦ (1 : ℝ)) := by
    ext i j; simp [Matrix.mul_apply]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The $k \times k$ permutation-invariant matrix
$\sigma I_k + (1 - \sigma) \mathbf{1}_k \mathbf{1}_k^\top$. -/
def piMatrix (k : ℕ) (σ : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  σ • (1 : Matrix (Fin k) (Fin k) ℝ) + (1 - σ) • onesMat k

theorem piMatrix_def (k : ℕ) (σ : ℝ) :
    piMatrix k σ = σ • (1 : Matrix (Fin k) (Fin k) ℝ) + (1 - σ) • onesMat k := by rfl

@[simp]
theorem piMatrix_apply (k : ℕ) (σ : ℝ) (i j : Fin k) :
    piMatrix k σ i j = if i = j then 1 else 1 - σ := by
  by_cases h : i = j <;> simp [piMatrix_def, h]

theorem piMatrix_isUnitDiag (k : ℕ) (σ : ℝ) : IsUnitDiag (piMatrix k σ) := by
  intro i; simp

theorem piMatrix_posDef {k : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    (piMatrix k σ).PosDef := by
  rw [piMatrix_def]
  have h1 : (σ • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hσ0
  have h2 : ((1 - σ) • onesMat k).PosSemidef :=
    onesMat_posSemidef.smul (sub_nonneg.mpr hσ1)
  exact h1.add_posSemidef h2

/-- The block-diagonal matrix
$\mathrm{diag}\{\sigma I_k + (1 - \sigma)\mathbf{1}_k \mathbf{1}_k^\top, I_{n-k}\}$. -/
def blockPiMatrix (n k : ℕ) (σ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.val < k ∧ j.val < k then (if i = j then 1 else 1 - σ)
    else (if i = j then 1 else 0)

theorem blockPiMatrix_def (n k : ℕ) (σ : ℝ) :
    blockPiMatrix n k σ = Matrix.of fun i j ↦
      if i.val < k ∧ j.val < k then (if i = j then 1 else 1 - σ)
      else (if i = j then 1 else 0) := by rfl

@[simp]
theorem blockPiMatrix_apply (n k : ℕ) (σ : ℝ) (i j : Fin n) :
    blockPiMatrix n k σ i j =
      if i.val < k ∧ j.val < k then (if i = j then 1 else 1 - σ)
      else (if i = j then 1 else 0) := by rfl

theorem blockPiMatrix_self (n : ℕ) (σ : ℝ) : blockPiMatrix n n σ = piMatrix n σ := by
  ext i j
  simp [i.isLt, j.isLt]

theorem blockPiMatrix_isUnitDiag (n k : ℕ) (σ : ℝ) : IsUnitDiag (blockPiMatrix n k σ) := by
  intro i
  by_cases hi : i.val < k <;> simp [hi]

theorem blockPiMatrix_isHermitian (n k : ℕ) (σ : ℝ) : (blockPiMatrix n k σ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, blockPiMatrix_apply]
  by_cases hi : i.val < k <;> by_cases hj : j.val < k <;> by_cases hij : i = j <;>
    simp [hi, hj, hij, eq_comm]

private theorem blockPiMatrix_quad_eq (n k : ℕ) (σ : ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (blockPiMatrix n k σ *ᵥ x) =
      σ * (∑ i : Fin n, x i ^ 2) + (1 - σ) * (∑ i : Fin n, if i.val < k then x i else 0) ^ 2 +
        (1 - σ) * ∑ i : Fin n, if k ≤ i.val then x i ^ 2 else 0 := by
  have hsplit : ∀ i j : Fin n,
      blockPiMatrix n k σ i j =
        (if i = j then σ else 0) +
        (1 - σ) * ((if i.val < k then (1 : ℝ) else 0) * (if j.val < k then 1 else 0)) +
        (1 - σ) * (if i = j ∧ k ≤ i.val then 1 else 0) := by
    intro i j
    by_cases hi : i.val < k <;> by_cases hj : j.val < k <;> by_cases hij : i = j
    · subst hij; simp [hi, not_le.mpr hi]
    · simp [hi, hj, hij]
    · subst hij; exact (hj hi).elim
    · simp [hi, hj, hij]
    · subst hij; exact (hi hj).elim
    · simp [hi, hj, hij]
    · subst hij; simp [hi, le_of_not_gt hi]
    · simp [hi, hj, hij]
  have hA : ∑ i : Fin n, x i * ∑ j : Fin n, (if i = j then σ else 0) * x j =
      σ * ∑ i : Fin n, x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]; ring
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hB : ∑ i : Fin n, x i * ∑ j : Fin n,
      (1 - σ) * ((if i.val < k then (1 : ℝ) else 0) * (if j.val < k then 1 else 0)) * x j =
      (1 - σ) * (∑ i : Fin n, if i.val < k then x i else 0) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : i.val < k <;> by_cases hj : j.val < k <;> simp [hi, hj]
    ring
  have hC : ∑ i : Fin n, x i * ∑ j : Fin n,
      (1 - σ) * (if i = j ∧ k ≤ i.val then 1 else 0) * x j =
      (1 - σ) * ∑ i : Fin n, if k ≤ i.val then x i ^ 2 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · by_cases hi : k ≤ i.val <;> simp [hi, sq]
      ring
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  simp only [dotProduct, Matrix.mulVec]
  calc ∑ i : Fin n, x i * ∑ j : Fin n, blockPiMatrix n k σ i j * x j
      = ∑ i : Fin n, (x i * ∑ j : Fin n, (if i = j then σ else 0) * x j +
          x i * ∑ j : Fin n,
            (1 - σ) * ((if i.val < k then (1 : ℝ) else 0) * (if j.val < k then 1 else 0)) * x j +
          x i * ∑ j : Fin n, (1 - σ) * (if i = j ∧ k ≤ i.val then 1 else 0) * x j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [hsplit, add_mul, Finset.sum_add_distrib, mul_add]
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hA, hB, hC]

theorem blockPiMatrix_posDef {n k : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    (blockPiMatrix n k σ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨blockPiMatrix_isHermitian n k σ, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  rw [blockPiMatrix_quad_eq]
  have hsum_pos : 0 < ∑ i : Fin n, x i ^ 2 := by
    have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ ≠ 0 := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have h1 : 0 < σ * ∑ i : Fin n, x i ^ 2 := mul_pos hσ0 hsum_pos
  have h2 : 0 ≤ (1 - σ) * (∑ i : Fin n, if i.val < k then x i else 0) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hσ1) (sq_nonneg _)
  have h3 : 0 ≤ (1 - σ) * ∑ i : Fin n, if k ≤ i.val then x i ^ 2 else 0 :=
    mul_nonneg (sub_nonneg.mpr hσ1)
      (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
  linarith

/-- Predicate asserting that every entry of $v \in \mathbb{R}^n$ lies in $\{\pm 1\}$. -/
def IsSignVec (v : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, v i = 1 ∨ v i = -1

theorem isSignVec_def (v : Fin n → ℝ) : IsSignVec v ↔ ∀ i : Fin n, v i = 1 ∨ v i = -1 := by rfl

theorem IsSignVec.sq_eq_one {v : Fin n → ℝ} (hv : IsSignVec v) (i : Fin n) : v i * v i = 1 := by
  rcases hv i with h | h <;> simp [h]

theorem IsSignVec.ne_zero {v : Fin n → ℝ} (hv : IsSignVec v) (i : Fin n) : v i ≠ 0 := by
  rcases hv i with h | h <;> simp [h]

/-- The rank-one sign-flip matrix $v v^\top$ used in Hadamard sign-flip transformations. -/
def signFlipMat (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec v v

theorem signFlipMat_def (v : Fin n → ℝ) : signFlipMat v = Matrix.vecMulVec v v := by rfl

@[simp]
theorem signFlipMat_apply (v : Fin n → ℝ) (i j : Fin n) :
    signFlipMat v i j = v i * v j := by rfl

theorem hadamard_signFlipMat_eq_conj (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    A ⊙ signFlipMat v = Matrix.diagonal v * A * Matrix.diagonal v := by
  ext i j
  simp [Matrix.hadamard_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- The permutation-invariant block Hessian class
$\mathcal{A}_\sigma^{\mathrm{PI}} =
\{\mathrm{diag}\{\sigma I_k + (1 - \sigma)\mathbf{1}_k \mathbf{1}_k^\top, I_{n-k}\} :
2 \le k \le n\}$. -/
def hessianClassPI (n : ℕ) (σ : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ∧ A = blockPiMatrix n k σ}

theorem mem_hessianClassPI_iff {n : ℕ} {σ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ hessianClassPI n σ ↔ ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ∧ A = blockPiMatrix n k σ := by rfl

/-- The sign-flipped Hessian class
$\mathcal{A}_\sigma =
\{A^{\mathrm{PI}} \odot v v^\top : A^{\mathrm{PI}} \in \mathcal{A}_\sigma^{\mathrm{PI}},
v \in \{\pm 1\}^n\}$. -/
def hessianClass (n : ℕ) (σ : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | ∃ A₀ ∈ hessianClassPI n σ, ∃ v : Fin n → ℝ, IsSignVec v ∧ A = A₀ ⊙ signFlipMat v}

theorem mem_hessianClass_iff {n : ℕ} {σ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ hessianClass n σ ↔
      ∃ A₀ ∈ hessianClassPI n σ, ∃ v : Fin n → ℝ, IsSignVec v ∧ A = A₀ ⊙ signFlipMat v := by rfl

theorem hessianClassPI_subset_hessianClass (n : ℕ) (σ : ℝ) :
    hessianClassPI n σ ⊆ hessianClass n σ := by
  intro A hA
  refine ⟨A, hA, fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_⟩
  ext i j
  simp [Matrix.hadamard_apply]

theorem posDef_of_mem_hessianClass {n : ℕ} {σ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hA : A ∈ hessianClass n σ) : A.PosDef := by
  rcases hA with ⟨A₀, ⟨k, _, _, rfl⟩, v, hv, rfl⟩
  rw [hadamard_signFlipMat_eq_conj]
  have hD : (Matrix.diagonal v).IsHermitian := by simp
  have hmul : Matrix.diagonal v * blockPiMatrix n k σ * (Matrix.diagonal v)ᴴ =
      Matrix.diagonal v * blockPiMatrix n k σ * Matrix.diagonal v := by rw [hD.eq]
  rw [← hmul]
  refine (blockPiMatrix_posDef hσ0 hσ1).mul_mul_conjTranspose_same ?_
  rw [Matrix.vecMul_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  exact hv.ne_zero i

theorem isUnitDiag_of_mem_hessianClass {n : ℕ} {σ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ hessianClass n σ) : IsUnitDiag A := by
  rcases hA with ⟨A₀, ⟨k, _, _, rfl⟩, v, hv, rfl⟩
  intro i
  simp [Matrix.hadamard_apply, hv.sq_eq_one i]

theorem sigmaParam_blockPiMatrix {n k : ℕ} {σ : ℝ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    sigmaParam (blockPiMatrix n k σ) = σ := by
  have hpd := blockPiMatrix_posDef (n := n) (k := k) hσ0 hσ1
  have hu := blockPiMatrix_isUnitDiag n k σ
  have : NeZero n := ⟨by omega⟩
  rw [sigmaParam_eq_minEigenvalue_of_isUnitDiag hpd hu]
  have hle : σ ≤ hpd.isHermitian.minEigenvalue := by
    rcases hpd.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1 with ⟨i, hi⟩
    rw [← hi, Matrix.IsHermitian.eigenvalues_eq]
    set u : Fin n → ℝ := WithLp.ofLp (hpd.isHermitian.eigenvectorBasis i)
    have hu_norm : ∑ j : Fin n, u j ^ 2 = 1 := by
      have h1 : ‖hpd.isHermitian.eigenvectorBasis i‖ = 1 :=
        hpd.isHermitian.eigenvectorBasis.orthonormal.1 i
      have h2 := EuclideanSpace.norm_sq_eq (hpd.isHermitian.eigenvectorBasis i)
      rw [h1, one_pow] at h2
      simpa [u, Real.norm_eq_abs, sq_abs] using h2.symm
    have hq := blockPiMatrix_quad_eq n k σ u
    have hnn1 : 0 ≤ (1 - σ) * (∑ j : Fin n, if j.val < k then u j else 0) ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hσ1) (sq_nonneg _)
    have hnn2 : 0 ≤ (1 - σ) * ∑ j : Fin n, if k ≤ j.val then u j ^ 2 else 0 :=
      mul_nonneg (sub_nonneg.mpr hσ1)
        (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
    have hval : σ ≤ u ⬝ᵥ (blockPiMatrix n k σ *ᵥ u) := by
      rw [hq, hu_norm, mul_one]; linarith
    simpa [u] using hval
  have hge : hpd.isHermitian.minEigenvalue ≤ σ := by
    let e0 : Fin n := ⟨0, by omega⟩
    let e1 : Fin n := ⟨1, by omega⟩
    let w : Fin n → ℝ := Pi.single e0 (1 : ℝ) - Pi.single e1 1
    have hw_ne : w ≠ 0 := by
      intro h0
      have h0' := congr_fun h0 e0
      simp [w, e0, e1] at h0'
    have he01 : e0 ≠ e1 := by simp [e0, e1]
    have he0k : e0.val < k := by simp [e0]; omega
    have he1k : e1.val < k := by simp [e1]; omega
    have hAe : blockPiMatrix n k σ *ᵥ w = σ • w := by
      ext r
      simp only [Matrix.mulVec, dotProduct, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_add e0 e1 he01]
      · by_cases hr0 : r = e0
        · subst hr0
          simp [he01, Ne.symm he01, he0k, he1k]
        · by_cases hr1 : r = e1
          · subst hr1
            simp [he01, Ne.symm he01, he0k, he1k]
            ring
          · by_cases hrk : r.val < k
            · simp [hr0, hr1, hrk, he0k, he1k, he01, Ne.symm he01]
            · simp [hr0, hr1, hrk, he0k, he1k]
      · intro c _ hc
        simp [Pi.single_eq_of_ne hc.1, Pi.single_eq_of_ne hc.2]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hspec : σ ∈ spectrum ℝ (blockPiMatrix n k σ) :=
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul).mpr ⟨w, hw_ne, hAe⟩
    have hmem : σ ∈ Set.range hpd.isHermitian.eigenvalues := by
      rwa [← hpd.isHermitian.spectrum_real_eq_range_eigenvalues]
    rcases hmem with ⟨j, hj⟩
    have hmin_le := hpd.isHermitian.minEigenvalue_le_eigenvalues j
    linarith
  exact le_antisymm hge hle

theorem sigmaParam_of_mem_hessianClass {n : ℕ} {σ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hA : A ∈ hessianClass n σ) :
    sigmaParam A = σ := by
  rcases hA with ⟨A₀, ⟨k, hk2, hkn, rfl⟩, v, hv, rfl⟩
  have hpd := posDef_of_mem_hessianClass hσ0 hσ1
    ⟨blockPiMatrix n k σ, ⟨k, hk2, hkn, rfl⟩, v, hv, rfl⟩
  have hu := isUnitDiag_of_mem_hessianClass
    ⟨blockPiMatrix n k σ, ⟨k, hk2, hkn, rfl⟩, v, hv, rfl⟩
  have : NeZero n := ⟨by omega⟩
  rw [sigmaParam_eq_minEigenvalue_of_isUnitDiag hpd hu]
  have hpd0 := blockPiMatrix_posDef (n := n) (k := k) hσ0 hσ1
  have hu0 := blockPiMatrix_isUnitDiag n k σ
  have hsig0 := sigmaParam_blockPiMatrix hk2 hkn hσ0 hσ1
  rw [sigmaParam_eq_minEigenvalue_of_isUnitDiag hpd0 hu0] at hsig0
  refine Eq.trans ?_ hsig0
  have hD_sq : Matrix.diagonal v * Matrix.diagonal v = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hv.sq_eq_one i]
    · simp [Matrix.mul_diagonal, h]
  have hconj :
      (blockPiMatrix n k σ ⊙ signFlipMat v).charpoly = (blockPiMatrix n k σ).charpoly := by
    rw [hadamard_signFlipMat_eq_conj]
    have h1 :=
      Matrix.charpoly_mul_comm (Matrix.diagonal v * blockPiMatrix n k σ) (Matrix.diagonal v)
    rw [h1, ← Matrix.mul_assoc, hD_sq, Matrix.one_mul]
  have heig : hpd.isHermitian.eigenvalues = hpd0.isHermitian.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hpd.isHermitian hpd0.isHermitian).mpr hconj
  have hrange : Set.range hpd.isHermitian.eigenvalues = Set.range hpd0.isHermitian.eigenvalues := by
    rw [heig]
  have h1 := hpd.isHermitian.isLeast_range_eigenvalues_minEigenvalue
  have h2 := hpd0.isHermitian.isLeast_range_eigenvalues_minEigenvalue
  rw [hrange] at h1
  exact h1.unique h2

end

end Papers.arxiv_2505_23152
