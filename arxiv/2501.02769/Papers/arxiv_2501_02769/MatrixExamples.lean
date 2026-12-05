module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiho Oi and Jyamira Oppekepenguin,
   "Spectral decomposition of power-bounded operators: The finite spectrum case",
   arXiv:2501.02769, https://arxiv.org/abs/2501.02769 (2025-01-06).
   Original paper copyright (c) 2025 Shiho Oi and Jyamira Oppekepenguin, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Papers.arxiv_2501_02769.SpectralDecomposition

/-!
# Concrete 2×2 Matrix Examples (`arXiv:2501.02769`)

Formalization of the two `2 × 2` matrix examples at the end of Section 3 of Shiho Oi and Jyamira
Oppekepenguin, *Spectral decomposition of power-bounded operators: The finite spectrum case*
(`arXiv:2501.02769`, `main.tex`):

1. **First Example (lines 476–519)**: For **any** norm on `ℂ²` (represented via an arbitrary complex
   normed space `E` with a linear equivalence `e : E ≃ₗ[ℂ] (Fin 2 → ℂ)`), the operator
   `A = [[5, -2], [12, -5]]` is conjugate to `diag(1, -1)` via `V = [[1, 1], [2, 3]]`, hence is
   two-sided power bounded, has spectrum and eigenvalues `{1, -1}` with explicit 1-dimensional
   eigenspaces spanned by `(1, 2)` and `(1, 3)`, and decomposes as `A = 1 • P + (-1) • Q` with
   mutually orthogonal projections `P = [[3, -1], [6, -2]]` and `Q = [[-2, 1], [-6, 3]]` coinciding
   with the point Riesz projections of `A`.
2. **Second Example (lines 520–530)**: The Jordan shear matrix `A = [[1, 1], [0, 1]]` on `ℂ²`
   satisfies `A ^ n = [[1, n], [0, 1]]` for all `n : ℤ`, fails to be two-sided power bounded, has
   spectrum `{1}` and eigenspace `ℂ • (1, 0)`, and admits no projection `P` with `A = 1 • P`.

## Main declarations

- `Papers.arxiv_2501_02769.matrixTwoAlgEquiv`, `Papers.arxiv_2501_02769.matrixTwoAlgEquiv_apply`
- Example 1 (`ex1AMat`, `ex1VMat`, `ex1DMat`, `ex1PMat`, `ex1QMat`):
  `Papers.arxiv_2501_02769.ex1A_eq_conj_diag`,
  `Papers.arxiv_2501_02769.isTwoSidedPowerBounded_ex1A`,
  `Papers.arxiv_2501_02769.spectrum_ex1A`,
  `Papers.arxiv_2501_02769.hasEigenvalue_ex1A`,
  `Papers.arxiv_2501_02769.eigenspace_ex1A_one`,
  `Papers.arxiv_2501_02769.eigenspace_ex1A_neg_one`,
  `Papers.arxiv_2501_02769.ex1P_ex1Q_spectralDecomposition`,
  `Papers.arxiv_2501_02769.ex1_euclidean_witness`.
- Example 2 (`ex2AMat`, `ex2ShearMat`):
  `Papers.arxiv_2501_02769.isUnit_ex2A`,
  `Papers.arxiv_2501_02769.ex2A_zpow_eq`,
  `Papers.arxiv_2501_02769.not_isTwoSidedPowerBounded_ex2A`,
  `Papers.arxiv_2501_02769.spectrum_ex2A`,
  `Papers.arxiv_2501_02769.hasEigenvalue_ex2A_one`,
  `Papers.arxiv_2501_02769.eigenspace_ex2A_one`,
  `Papers.arxiv_2501_02769.not_exists_proj_ex2A`.

## Source correspondence

`main.tex`, Section 3:
- Example 1 (lines 476–519): `Papers.arxiv_2501_02769.ex1A_eq_conj_diag`,
  `Papers.arxiv_2501_02769.isTwoSidedPowerBounded_ex1A`,
  `Papers.arxiv_2501_02769.spectrum_ex1A`, `Papers.arxiv_2501_02769.hasEigenvalue_ex1A`,
  `Papers.arxiv_2501_02769.eigenspace_ex1A_one`,
  `Papers.arxiv_2501_02769.eigenspace_ex1A_neg_one`,
  `Papers.arxiv_2501_02769.ex1P_ex1Q_spectralDecomposition`,
  `Papers.arxiv_2501_02769.ex1_euclidean_witness`.
- Example 2 (lines 520–530): `Papers.arxiv_2501_02769.isUnit_ex2A`,
  `Papers.arxiv_2501_02769.ex2A_zpow_eq`,
  `Papers.arxiv_2501_02769.not_isTwoSidedPowerBounded_ex2A`,
  `Papers.arxiv_2501_02769.spectrum_ex2A`, `Papers.arxiv_2501_02769.hasEigenvalue_ex2A_one`,
  `Papers.arxiv_2501_02769.eigenspace_ex2A_one`,
  `Papers.arxiv_2501_02769.not_exists_proj_ex2A`.

## Formalization Notes

None for the matrix examples; see `README.md#formalization-notes` for the Riesz contour sign
note in Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2501_02769

open ContinuousLinearMap

/-! ### Algebra Equivalence Between `2 × 2` Complex Matrices and Operators on Any Normed `ℂ²` -/

section MatrixBridge

/-- Algebra isomorphism identifying `Matrix (Fin 2) (Fin 2) ℂ` with `E →L[ℂ] E` for any normed
space `E` linearly equivalent to `Fin 2 → ℂ`. -/
noncomputable def matrixTwoAlgEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : E ≃ₗ[ℂ] (Fin 2 → ℂ)) : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] (E →L[ℂ] E) :=
  have : FiniteDimensional ℂ E := e.symm.finiteDimensional
  let toEnd : (E →L[ℂ] E) ≃ₐ[ℂ] Module.End ℂ E :=
    { toFun := ContinuousLinearMap.toLinearMap
      invFun := LinearMap.toContinuousLinearMap
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ by ext; rfl }
  (Matrix.toLinAlgEquiv').trans ((e.symm.conjAlgEquiv ℂ).trans toEnd.symm)

@[simp]
theorem matrixTwoAlgEquiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : E ≃ₗ[ℂ] (Fin 2 → ℂ)) (M : Matrix (Fin 2) (Fin 2) ℂ) (x : E) :
    matrixTwoAlgEquiv e M x = e.symm (Matrix.mulVec M (e x)) :=
  rfl

private lemma mem_eigenspace_matrixTwoAlgEquiv_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (e : E ≃ₗ[ℂ] (Fin 2 → ℂ)) (M : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ) (x : E) :
    x ∈ Module.End.eigenspace (matrixTwoAlgEquiv e M).toLinearMap μ ↔
      Matrix.mulVec M (e x) = μ • e x := by
  rw [Module.End.mem_eigenspace_iff]
  change matrixTwoAlgEquiv e M x = μ • x ↔ Matrix.mulVec M (e x) = μ • e x
  rw [matrixTwoAlgEquiv_apply]
  constructor
  · intro h
    have he := congrArg e h
    simpa [map_smul] using he
  · intro h
    apply e.injective
    simpa [map_smul] using h

private lemma symm_vec_one_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : E ≃ₗ[ℂ] (Fin 2 → ℂ)) (b : ℂ) : e.symm ![1, b] ≠ 0 := by
  intro h0
  have he : e (e.symm ![1, b]) = e 0 := congrArg e h0
  rw [e.apply_symm_apply, map_zero] at he
  have h1 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) he
  norm_num at h1

end MatrixBridge

/-! ### Example 1: Diagonalizable Two-Sided Power-Bounded Matrix Under Any Norm on `ℂ²` -/

section ExampleOne

/-- The matrix `[[5, -2], [12, -5]]` from the first example. -/
def ex1AMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![5, -2], ![12, -5]]

/-- The similarity matrix `[[1, 1], [2, 3]]` diagonalizing `ex1AMat`. -/
def ex1VMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 1], ![2, 3]]

/-- The inverse `[[3, -1], [-2, 1]]` of `ex1VMat`. -/
def ex1VInvMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![3, -1], ![-2, 1]]

/-- The diagonal matrix `diag(1, -1)`. -/
def ex1DMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![0, -1]]

/-- The spectral projection matrix `[[3, -1], [6, -2]]` onto the `1`-eigenspace. -/
def ex1PMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![3, -1], ![6, -2]]

/-- The spectral projection matrix `[[-2, 1], [-6, 3]]` onto the `-1`-eigenspace. -/
def ex1QMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![-2, 1], ![-6, 3]]

private lemma ex1VMat_mul_ex1VInvMat : ex1VMat * ex1VInvMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex1VMat, ex1VInvMat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma ex1VInvMat_mul_ex1VMat : ex1VInvMat * ex1VMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex1VMat, ex1VInvMat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma ex1AMat_eq_conj : ex1AMat = ex1VMat * ex1DMat * ex1VInvMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex1AMat, ex1VMat, ex1DMat, ex1VInvMat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma ex1AMat_mul_self : ex1AMat * ex1AMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex1AMat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma ex1PMat_mul_self : ex1PMat * ex1PMat = ex1PMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex1PMat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma ex1QMat_mul_self : ex1QMat * ex1QMat = ex1QMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex1QMat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma ex1PMat_mul_ex1QMat : ex1PMat * ex1QMat = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex1PMat, ex1QMat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma ex1QMat_mul_ex1PMat : ex1QMat * ex1PMat = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex1PMat, ex1QMat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma ex1PMat_add_ex1QMat : ex1PMat + ex1QMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex1PMat, ex1QMat] <;> norm_num

private lemma ex1AMat_eq_decomp : ex1AMat = (1 : ℂ) • ex1PMat + (-1 : ℂ) • ex1QMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex1AMat, ex1PMat, ex1QMat] <;> norm_num

private lemma ex1DMat_eq_diagonal : ex1DMat = Matrix.diagonal ![1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex1DMat]

section AnyNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (e : E ≃ₗ[ℂ] (Fin 2 → ℂ))

/-- Similarity factorization `A = V * diag(1, -1) * V⁻¹` for `ex1AMat` under any norm on `ℂ²`. -/
theorem ex1A_eq_conj_diag :
    let A := matrixTwoAlgEquiv e ex1AMat
    let V := matrixTwoAlgEquiv e ex1VMat
    let D := matrixTwoAlgEquiv e ex1DMat
    IsUnit V ∧ A = V * D * Ring.inverse V := by
  intro A V D
  let uV : (E →L[ℂ] E)ˣ :=
    ⟨V, matrixTwoAlgEquiv e ex1VInvMat,
      by rw [← map_mul, ex1VMat_mul_ex1VInvMat, map_one],
      by rw [← map_mul, ex1VInvMat_mul_ex1VMat, map_one]⟩
  refine ⟨uV.isUnit, ?_⟩
  have hinv : Ring.inverse V = matrixTwoAlgEquiv e ex1VInvMat :=
    Ring.inverse_unit uV
  rw [hinv]
  dsimp only [A, V, D]
  rw [← map_mul, ← map_mul, ex1AMat_eq_conj]

/-- For any norm on `ℂ²`, the operator `matrixTwoAlgEquiv e ex1AMat` is two-sided power bounded. -/
theorem isTwoSidedPowerBounded_ex1A :
    IsTwoSidedPowerBounded (matrixTwoAlgEquiv e ex1AMat) := by
  let A := matrixTwoAlgEquiv e ex1AMat
  have hA2 : A * A = 1 := by
    dsimp only [A]
    rw [← map_mul, ex1AMat_mul_self, map_one]
  let u : (E →L[ℂ] E)ˣ := ⟨A, A, hA2, hA2⟩
  refine ⟨u, rfl, max ‖(1 : E →L[ℂ] E)‖ ‖A‖, Set.forall_mem_range.mpr fun n ↦ ?_⟩
  have hpow : ∀ k : ℕ, ((u ^ k : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = if Even k then 1 else A := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Units.val_mul, ih]
      change (if Even k then (1 : E →L[ℂ] E) else A) * A = _
      by_cases hk : Even k
      · have hodd : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp [hk, hodd]
      · have heven : Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp [hk, heven, hA2]
  have hzpow : ((u ^ n : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = 1 ∨
      ((u ^ n : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = A := by
    cases n with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, hpow k]
      split_ifs <;> simp
    | negSucc k =>
      have huinv : ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = A := rfl
      rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, huinv]
      have hpowA : A ^ (k + 1) = ((u ^ (k + 1) : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) := rfl
      rw [hpowA, hpow (k + 1)]
      split_ifs <;> simp
  rcases hzpow with h | h <;> rw [h]
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- The spectrum of `matrixTwoAlgEquiv e ex1AMat` equals `{1, -1}`. -/
theorem spectrum_ex1A :
    spectrum ℂ (matrixTwoAlgEquiv e ex1AMat) = {1, -1} := by
  rw [AlgEquiv.spectrum_eq (matrixTwoAlgEquiv e) ex1AMat, ex1AMat_eq_conj]
  let uV : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨ex1VMat, ex1VInvMat, ex1VMat_mul_ex1VInvMat, ex1VInvMat_mul_ex1VMat⟩
  change spectrum ℂ ((uV : Matrix (Fin 2) (Fin 2) ℂ) * ex1DMat *
      (uV⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)) = _
  rw [spectrum.units_conjugate, ex1DMat_eq_diagonal, spectrum_diagonal]
  ext z
  simp [or_comm]

/-- Both `1` and `-1` are eigenvalues of `matrixTwoAlgEquiv e ex1AMat`. -/
theorem hasEigenvalue_ex1A :
    Module.End.HasEigenvalue (matrixTwoAlgEquiv e ex1AMat).toLinearMap 1 ∧
      Module.End.HasEigenvalue (matrixTwoAlgEquiv e ex1AMat).toLinearMap (-1) := by
  refine ⟨Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, symm_vec_one_ne_zero e 2⟩,
      Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, symm_vec_one_ne_zero e 3⟩⟩
  · rw [mem_eigenspace_matrixTwoAlgEquiv_iff]
    ext i
    fin_cases i <;> simp [ex1AMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · rw [mem_eigenspace_matrixTwoAlgEquiv_iff]
    ext i
    fin_cases i <;> simp [ex1AMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- The `1`-eigenspace of `matrixTwoAlgEquiv e ex1AMat` is `ℂ • e.symm ![1, 2]`. -/
theorem eigenspace_ex1A_one :
    Module.End.eigenspace (matrixTwoAlgEquiv e ex1AMat).toLinearMap 1 =
      Submodule.span ℂ {e.symm ![1, 2]} := by
  ext x
  rw [mem_eigenspace_matrixTwoAlgEquiv_iff, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have h0 : 5 * e x 0 + -(2 * e x 1) = e x 0 := by
      simpa [ex1AMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrArg (fun v : Fin 2 → ℂ ↦ v 0) hx
    have hcoord : e x 1 = 2 * e x 0 := by linear_combination -h0 / 2
    refine ⟨e x 0, e.injective ?_⟩
    rw [map_smul, e.apply_symm_apply]
    ext i
    fin_cases i
    · simp
    · simp [hcoord, mul_comm]
  · rintro ⟨r, rfl⟩
    rw [map_smul, e.apply_symm_apply]
    ext i
    fin_cases i <;> simp [ex1AMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The `-1`-eigenspace of `matrixTwoAlgEquiv e ex1AMat` is `ℂ • e.symm ![1, 3]`. -/
theorem eigenspace_ex1A_neg_one :
    Module.End.eigenspace (matrixTwoAlgEquiv e ex1AMat).toLinearMap (-1) =
      Submodule.span ℂ {e.symm ![1, 3]} := by
  ext x
  rw [mem_eigenspace_matrixTwoAlgEquiv_iff, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have h0 : 5 * e x 0 + -(2 * e x 1) = -e x 0 := by
      simpa [ex1AMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrArg (fun v : Fin 2 → ℂ ↦ v 0) hx
    have hcoord : e x 1 = 3 * e x 0 := by linear_combination -h0 / 2
    refine ⟨e x 0, e.injective ?_⟩
    rw [map_smul, e.apply_symm_apply]
    ext i
    fin_cases i
    · simp
    · simp [hcoord, mul_comm]
  · rintro ⟨r, rfl⟩
    rw [map_smul, e.apply_symm_apply]
    ext i
    fin_cases i <;> simp [ex1AMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The explicit projections `P = [[3, -1], [6, -2]]` and `Q = [[-2, 1], [-6, 3]]` decompose `A`
as `A = 1 • P + (-1) • Q` with `P² = P`, `Q² = Q`, `PQ = QP = 0`, `P + Q = 1`, and ranges equal
to the `1`- and `-1`-eigenspaces. -/
theorem ex1P_ex1Q_spectralDecomposition :
    let A := matrixTwoAlgEquiv e ex1AMat
    let P := matrixTwoAlgEquiv e ex1PMat
    let Q := matrixTwoAlgEquiv e ex1QMat
    P * P = P ∧
      Q * Q = Q ∧
      LinearMap.range P.toLinearMap = Module.End.eigenspace A.toLinearMap 1 ∧
      LinearMap.range Q.toLinearMap = Module.End.eigenspace A.toLinearMap (-1) ∧
      P * Q = 0 ∧
      Q * P = 0 ∧
      P + Q = 1 ∧
      A = (1 : ℂ) • P + (-1 : ℂ) • Q := by
  intro A P Q
  have hP2 : P * P = P := by dsimp only [P]; rw [← map_mul, ex1PMat_mul_self]
  have hQ2 : Q * Q = Q := by dsimp only [Q]; rw [← map_mul, ex1QMat_mul_self]
  have hPQ : P * Q = 0 := by dsimp only [P, Q]; rw [← map_mul, ex1PMat_mul_ex1QMat, map_zero]
  have hQP : Q * P = 0 := by dsimp only [P, Q]; rw [← map_mul, ex1QMat_mul_ex1PMat, map_zero]
  have hsum : P + Q = 1 := by dsimp only [P, Q]; rw [← map_add, ex1PMat_add_ex1QMat, map_one]
  have hdec : A = (1 : ℂ) • P + (-1 : ℂ) • Q := by
    dsimp only [A, P, Q]
    rw [← map_smul, ← map_smul, ← map_add, ex1AMat_eq_decomp]
  have hrangeP : LinearMap.range P.toLinearMap = Module.End.eigenspace A.toLinearMap 1 := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [Module.End.mem_eigenspace_iff]
      change A (P y) = (1 : ℂ) • P y
      have hAP : A * P = P := by
        rw [hdec, add_mul, smul_mul_assoc, hP2, smul_mul_assoc, hQP, smul_zero, add_zero, one_smul]
      simpa using DFunLike.congr_fun hAP y
    · intro hx
      rw [Module.End.mem_eigenspace_iff] at hx
      change A x = (1 : ℂ) • x at hx
      have hx1 : P x + Q x = x := by
        calc P x + Q x = (P + Q) x := rfl
          _ = (1 : E →L[ℂ] E) x := by rw [hsum]
          _ = x := rfl
      have hx2 : P x - Q x = x := by
        calc P x - Q x = ((1 : ℂ) • P + (-1 : ℂ) • Q) x := by simp [sub_eq_add_neg]
          _ = A x := by rw [← hdec]
          _ = x := by simpa using hx
      have hQx0 : Q x = 0 := by
        have h2 : (2 : ℂ) • Q x = 0 := by
          calc (2 : ℂ) • Q x = (P x + Q x) - (P x - Q x) := by module
            _ = x - x := by rw [hx1, hx2]
            _ = 0 := sub_self x
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      refine ⟨x, ?_⟩
      change P x = x
      simpa [hQx0] using hx1
  have hrangeQ : LinearMap.range Q.toLinearMap = Module.End.eigenspace A.toLinearMap (-1) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [Module.End.mem_eigenspace_iff]
      change A (Q y) = (-1 : ℂ) • Q y
      have hAQ : A * Q = (-1 : ℂ) • Q := by
        rw [hdec, add_mul, smul_mul_assoc, hPQ, smul_zero, zero_add, smul_mul_assoc, hQ2]
      simpa using DFunLike.congr_fun hAQ y
    · intro hx
      rw [Module.End.mem_eigenspace_iff] at hx
      change A x = (-1 : ℂ) • x at hx
      have hx1 : P x + Q x = x := by
        calc P x + Q x = (P + Q) x := rfl
          _ = (1 : E →L[ℂ] E) x := by rw [hsum]
          _ = x := rfl
      have hx2 : P x - Q x = -x := by
        calc P x - Q x = ((1 : ℂ) • P + (-1 : ℂ) • Q) x := by simp [sub_eq_add_neg]
          _ = A x := by rw [← hdec]
          _ = -x := by simpa using hx
      have hPx0 : P x = 0 := by
        have h2 : (2 : ℂ) • P x = 0 := by
          calc (2 : ℂ) • P x = (P x + Q x) + (P x - Q x) := by module
            _ = x + -x := by rw [hx1, hx2]
            _ = 0 := add_neg_cancel x
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      refine ⟨x, ?_⟩
      change Q x = x
      simpa [hPx0] using hx1
  exact ⟨hP2, hQ2, hrangeP, hrangeQ, hPQ, hQP, hsum, hdec⟩

end AnyNorm

/-- Concrete joint instantiation on `EuclideanSpace ℂ (Fin 2)` tying `ex1AMat` directly to
`eq_pointRieszProjection_of_spectralProjections`, verifying that `ex1PMat` and `ex1QMat` equal the
point Riesz projections at `1` and `-1`. -/
theorem ex1_euclidean_witness :
    let e : EuclideanSpace ℂ (Fin 2) ≃ₗ[ℂ] (Fin 2 → ℂ) := WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)
    let A := matrixTwoAlgEquiv e ex1AMat
    let P := matrixTwoAlgEquiv e ex1PMat
    let Q := matrixTwoAlgEquiv e ex1QMat
    P = (A.toLinearMap.toPMap ⊤).pointRieszProjection 1 ∧
      Q = (A.toLinearMap.toPMap ⊤).pointRieszProjection (-1) := by
  intro e A P Q
  let lam : Fin 2 → ℂ := ![1, -1]
  have hlam : Function.Injective lam := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp only [lam, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hij
      norm_num at hij
    · simp only [lam, Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one,
        Matrix.cons_val_zero] at hij
      norm_num at hij
    · rfl
  have hspec : spectrum ℂ A = Set.range lam := by
    rw [spectrum_ex1A]
    ext z
    simp [lam, or_comm]
  let PFam : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := ![P, Q]
  obtain ⟨hP2, hQ2, hPr, hQr, hPQ, hQP, hsum, hdec⟩ := ex1P_ex1Q_spectralDecomposition e
  have huniq := eq_pointRieszProjection_of_spectralProjections (T := A) hlam hspec
    (P := PFam)
    (fun j ↦ by fin_cases j <;> simp [lam])
    (by rw [Fin.sum_univ_two]; dsimp only [A, P, Q, lam, PFam]; simpa using hdec)
    (fun j ↦ by
      fin_cases j
      · simpa [PFam] using hP2
      · simpa [PFam] using hQ2)
    (fun j ↦ by
      fin_cases j
      · dsimp only [lam, PFam, P, A]; simpa using hPr
      · dsimp only [lam, PFam, Q, A]; simpa using hQr)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa [PFam] using hPQ
      · simpa [PFam] using hQP
      · exact absurd rfl hij)
    (by rw [Fin.sum_univ_two]; dsimp only [PFam, P, Q]; exact hsum.symm)
  exact ⟨by simpa [lam, PFam] using (huniq 0).1, by simpa [lam, PFam] using (huniq 1).1⟩

end ExampleOne

/-! ### Example 2: Non-Power-Bounded Jordan Shear Matrix -/

section ExampleTwo

/-- The `2 × 2` Jordan shear matrix `[[1, 1], [0, 1]]` from the second example. -/
def ex2AMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 1], ![0, 1]]

/-- The inverse `[[1, -1], [0, 1]]` of `ex2AMat`. -/
def ex2AInvMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, -1], ![0, 1]]

/-- The integer power `[[1, n], [0, 1]]` of `ex2AMat`. -/
def ex2ShearMat (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, (n : ℂ)], ![0, 1]]

private lemma ex2AMat_mul_inv : ex2AMat * ex2AInvMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex2AMat, ex2AInvMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma ex2AInvMat_mul : ex2AInvMat * ex2AMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex2AMat, ex2AInvMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma ex2ShearMat_zero : ex2ShearMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex2ShearMat]

private lemma ex2ShearMat_add (m n : ℤ) :
    ex2ShearMat m * ex2ShearMat n = ex2ShearMat (m + n) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex2ShearMat, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma ex2AMat_sub_one_sq : (ex2AMat - 1) ^ 2 = 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex2AMat, Matrix.mul_apply, Fin.sum_univ_two]

section AnyNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (e : E ≃ₗ[ℂ] (Fin 2 → ℂ))

/-- The operator `matrixTwoAlgEquiv e ex2AMat` is invertible. -/
theorem isUnit_ex2A : IsUnit (matrixTwoAlgEquiv e ex2AMat) := by
  refine ⟨⟨matrixTwoAlgEquiv e ex2AMat, matrixTwoAlgEquiv e ex2AInvMat, ?_, ?_⟩, rfl⟩
  · rw [← map_mul, ex2AMat_mul_inv, map_one]
  · rw [← map_mul, ex2AInvMat_mul, map_one]

/-- For every `n : ℤ`, the `n`-th integer power of `matrixTwoAlgEquiv e ex2AMat` corresponds to
`[[1, n], [0, 1]]`. -/
theorem ex2A_zpow_eq {u : (E →L[ℂ] E)ˣ} (hu : (u : E →L[ℂ] E) = matrixTwoAlgEquiv e ex2AMat)
    (n : ℤ) : ((u ^ n : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = matrixTwoAlgEquiv e (ex2ShearMat n) := by
  have hu_inv : ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = matrixTwoAlgEquiv e ex2AInvMat := by
    calc ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)
        = ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) *
            (matrixTwoAlgEquiv e ex2AMat * matrixTwoAlgEquiv e ex2AInvMat) := by
          rw [← map_mul, ex2AMat_mul_inv, map_one, mul_one]
      _ = (((u⁻¹ * u : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)) * matrixTwoAlgEquiv e ex2AInvMat := by
          rw [← mul_assoc, Units.val_mul, hu]
      _ = matrixTwoAlgEquiv e ex2AInvMat := by simp
  have hnat : ∀ k : ℕ,
      ((u ^ k : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = matrixTwoAlgEquiv e (ex2ShearMat k) := by
    intro k
    induction k with
    | zero =>
      simp [ex2ShearMat_zero]
    | succ k ih =>
      rw [pow_succ, Units.val_mul, ih, hu]
      rw [show ex2AMat = ex2ShearMat 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ex2AMat, ex2ShearMat]]
      rw [← map_mul, ex2ShearMat_add]
      congr 2
  have hneg : ∀ k : ℕ,
      (((u⁻¹) ^ k : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = matrixTwoAlgEquiv e (ex2ShearMat (-(k : ℤ))) := by
    intro k
    induction k with
    | zero =>
      simp [ex2ShearMat_zero]
    | succ k ih =>
      rw [pow_succ, Units.val_mul, ih, hu_inv]
      rw [show ex2AInvMat = ex2ShearMat (-1) by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ex2AInvMat, ex2ShearMat]]
      rw [← map_mul, ex2ShearMat_add]
      congr 2
      push_cast
      ring
  cases n with
  | ofNat k =>
    simpa using hnat k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, hneg (k + 1)]
    exact congrArg (matrixTwoAlgEquiv e) (congrArg ex2ShearMat (by omega))

/-- `matrixTwoAlgEquiv e ex2AMat` has unbounded integer power norms and is not two-sided power
bounded. -/
theorem not_isTwoSidedPowerBounded_ex2A :
    (∀ u : (E →L[ℂ] E)ˣ, (u : E →L[ℂ] E) = matrixTwoAlgEquiv e ex2AMat →
      ¬ BddAbove (Set.range fun n : ℤ ↦ ‖((u ^ n : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)‖)) ∧
      ¬ IsTwoSidedPowerBounded (matrixTwoAlgEquiv e ex2AMat) := by
  have hunbdd : ∀ u : (E →L[ℂ] E)ˣ, (u : E →L[ℂ] E) = matrixTwoAlgEquiv e ex2AMat →
      ¬ BddAbove (Set.range fun n : ℤ ↦ ‖((u ^ n : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)‖) := by
    intro u hu ⟨M, hM⟩
    let v₀ : E := e.symm ![1, 0]
    let v₁ : E := e.symm ![0, 1]
    have hv₀_ne : v₀ ≠ 0 := symm_vec_one_ne_zero e 0
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    obtain ⟨N, hN⟩ := exists_nat_gt ((M * ‖v₁‖ + ‖v₁‖) / ‖v₀‖)
    have hpow := ex2A_zpow_eq e hu (N : ℤ)
    have happly : ((u ^ (N : ℤ) : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) v₁ = (N : ℂ) • v₀ + v₁ := by
      rw [hpow, matrixTwoAlgEquiv_apply]
      apply e.injective
      rw [e.apply_symm_apply, map_add, map_smul, e.apply_symm_apply, e.apply_symm_apply]
      ext i
      fin_cases i <;> simp [ex2ShearMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hnorm_ge :
        (N : ℝ) * ‖v₀‖ - ‖v₁‖ ≤ ‖((u ^ (N : ℤ) : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)‖ * ‖v₁‖ := by
      calc (N : ℝ) * ‖v₀‖ - ‖v₁‖
          = ‖(N : ℂ) • v₀‖ - ‖v₁‖ := by simp [norm_smul]
        _ ≤ ‖(N : ℂ) • v₀ + v₁‖ := by
            have := norm_sub_le ((N : ℂ) • v₀ + v₁) v₁
            simpa [add_sub_cancel_right] using this
        _ = ‖((u ^ (N : ℤ) : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) v₁‖ := by rw [← happly]
        _ ≤ ‖((u ^ (N : ℤ) : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)‖ * ‖v₁‖ := le_opNorm _ _
    have hleM : ‖((u ^ (N : ℤ) : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)‖ ≤ M := hM ⟨(N : ℤ), rfl⟩
    have h1 : (N : ℝ) * ‖v₀‖ - ‖v₁‖ ≤ M * ‖v₁‖ :=
      hnorm_ge.trans (mul_le_mul_of_nonneg_right hleM (norm_nonneg _))
    have h2 : M * ‖v₁‖ + ‖v₁‖ < (N : ℝ) * ‖v₀‖ := (div_lt_iff₀ hv₀_pos).mp hN
    linarith
  refine ⟨hunbdd, fun ⟨u, hu, hbdd⟩ ↦ hunbdd u hu hbdd⟩

/-- The spectrum of `matrixTwoAlgEquiv e ex2AMat` equals `{1}`. -/
theorem spectrum_ex2A :
    spectrum ℂ (matrixTwoAlgEquiv e ex2AMat) = {1} := by
  have hNontriv : Nontrivial (E →L[ℂ] E) :=
    ⟨⟨1, 0, fun h ↦ symm_vec_one_ne_zero e 0
      (by simpa using DFunLike.congr_fun h (e.symm ![1, 0]))⟩⟩
  let A := matrixTwoAlgEquiv e ex2AMat
  let N : E →L[ℂ] E := A - 1
  have hN2 : N * N = 0 := by
    dsimp only [N, A]
    rw [← map_one (matrixTwoAlgEquiv e), ← map_sub, ← map_mul, ← sq, ex2AMat_sub_one_sq,
      map_zero]
  ext z
  rw [Set.mem_singleton_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  constructor
  · intro hz
    by_contra hne
    have hc : z - 1 ≠ 0 := sub_ne_zero.mpr hne
    have heq : z • (1 : E →L[ℂ] E) - A = (z - 1) • (1 : E →L[ℂ] E) - N := by
      dsimp only [N]
      rw [sub_smul, one_smul]
      abel
    let inv : E →L[ℂ] E := (z - 1)⁻¹ • 1 + ((z - 1)⁻¹ ^ 2) • N
    have hleft : ((z - 1) • (1 : E →L[ℂ] E) - N) * inv = 1 := by
      dsimp only [inv]
      rw [sub_mul, mul_add, mul_add, smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hc,
        one_smul, smul_mul_assoc, one_mul, smul_smul, mul_smul_comm, mul_one, mul_smul_comm,
        hN2, smul_zero, add_zero]
      rw [show (z - 1) * (z - 1)⁻¹ ^ 2 = (z - 1)⁻¹ by
          rw [sq, ← mul_assoc, mul_inv_cancel₀ hc, one_mul],
        add_sub_cancel_right]
    have hright : inv * ((z - 1) • (1 : E →L[ℂ] E) - N) = 1 := by
      dsimp only [inv]
      rw [add_mul, mul_sub ((z - 1)⁻¹ • (1 : E →L[ℂ] E)), mul_sub ((z - 1)⁻¹ ^ 2 • N),
        smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul, smul_mul_assoc,
        one_mul, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, smul_mul_assoc, hN2,
        smul_zero, sub_zero]
      rw [show (z - 1)⁻¹ ^ 2 * (z - 1) = (z - 1)⁻¹ by
          rw [sq, mul_assoc, inv_mul_cancel₀ hc, mul_one],
        sub_add_cancel]
    exact hz (heq ▸ ⟨⟨(z - 1) • 1 - N, inv, hleft, hright⟩, rfl⟩)
  · rintro rfl
    rw [one_smul]
    intro hu
    have hsq : IsUnit ((1 - A) * (1 - A)) := hu.mul hu
    have h1A : (1 - A) * (1 - A) = 0 := by
      rw [show (1 - A) = -N by dsimp only [N]; abel, neg_mul_neg, hN2]
    rw [h1A] at hsq
    exact not_isUnit_zero hsq

/-- `1` is an eigenvalue of `matrixTwoAlgEquiv e ex2AMat`. -/
theorem hasEigenvalue_ex2A_one :
    Module.End.HasEigenvalue (matrixTwoAlgEquiv e ex2AMat).toLinearMap 1 := by
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, symm_vec_one_ne_zero e 0⟩
  rw [mem_eigenspace_matrixTwoAlgEquiv_iff]
  ext i
  fin_cases i <;> simp [ex2AMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The `1`-eigenspace of `matrixTwoAlgEquiv e ex2AMat` is `ℂ • e.symm ![1, 0]`. -/
theorem eigenspace_ex2A_one :
    Module.End.eigenspace (matrixTwoAlgEquiv e ex2AMat).toLinearMap 1 =
      Submodule.span ℂ {e.symm ![1, 0]} := by
  ext x
  rw [mem_eigenspace_matrixTwoAlgEquiv_iff, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have h0 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) hx
    simp [ex2AMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    refine ⟨e x 0, e.injective ?_⟩
    rw [map_smul, e.apply_symm_apply]
    ext i
    fin_cases i <;> simp [h0]
  · rintro ⟨r, rfl⟩
    rw [map_smul, e.apply_symm_apply]
    ext i
    fin_cases i <;> simp [ex2AMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- There is no projection `P` with `matrixTwoAlgEquiv e ex2AMat = 1 • P`. -/
theorem not_exists_proj_ex2A :
    ¬ ∃ P : E →L[ℂ] E, P * P = P ∧ matrixTwoAlgEquiv e ex2AMat = (1 : ℂ) • P := by
  rintro ⟨P, hP2, hAP⟩
  rw [one_smul] at hAP
  rw [← hAP] at hP2
  have h12 : ex2AMat * ex2AMat = ex2AMat :=
    (matrixTwoAlgEquiv e).injective (by simpa [map_mul] using hP2)
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h12
  simp [ex2AMat, Matrix.mul_apply, Fin.sum_univ_two] at h01

end AnyNorm

end ExampleTwo

end Papers.arxiv_2501_02769
