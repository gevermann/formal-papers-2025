module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhao Jin, Yinhua Xia, Yan Xu, "Kernel
   compensation method for Maxwell eigenproblem with mimetic finite difference discretization",
   arXiv:2503.19379, https://arxiv.org/abs/2503.19379v1, DOI: https://doi.org/10.1002/num.23171.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Papers.arxiv_2503_19379.Preconditioner

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# 3D FFT Solver, Brillouin-Zone Positivity, and Safety Penalty

Formalization of Section 5.2 (including Algorithm 5.1), Remark 4.6 (`α = 0` and `α ≠ 0`), and
`\eqref{pnt_number}` of Jin, Xia, and Xu (`arXiv:2503.19379v1`), proved under standard Lean
axioms: 1D/3D FFT diagonalization with missing-scale erratum, Algorithm 5.1 axis-by-axis
Kronecker factorization and solver, Brillouin-zone positivity of `scalarLaplacian`, zero-mode
eigenvalue `∑ c, (α c) ^ 2`, `α = 0` mesh-independent bounds, `dim H = 0`, sharpness erratum,
and the practical safety penalty `safetyPenalty`.
-/

public section
namespace Papers.arxiv_2503_19379
open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix

/-! ### 1. 1D/3D FFT Diagonalization and Algorithm 5.1 Solver (Section 5.2) -/
section FFTSolver
private lemma fin3_eq_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
/-- 1D unitary FFT matrix `F ∈ ℂ^{N × N}`, defined as `(Matrix.unitaryDFT1D N)ᴴ`. -/
noncomputable def fftMat1D (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := (Matrix.unitaryDFT1D N)ᴴ
theorem fftMat1D_def (N : ℕ) : fftMat1D N = (Matrix.unitaryDFT1D N)ᴴ := by rfl
@[simp, grind =] theorem fftMat1D_apply (N : ℕ) (i j : Fin N) :
    fftMat1D N i j = (Real.sqrt N : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) * (j.val : ℂ) / (N : ℂ)) := by
  rw [fftMat1D_def, Matrix.conjTranspose_apply, Matrix.unitaryDFT1D_apply, star_mul', star_inv₀,
    Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2
  simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_natCast]; ring
@[simp] theorem fftMat1D_transpose (N : ℕ) : (fftMat1D N)ᵀ = fftMat1D N := by
  ext i j; simp only [Matrix.transpose_apply, fftMat1D_apply]; congr 2; ring
/-- 1D Fourier eigenvalues `ξ_i = ∑ j, a j * exp(2π I i j / N)` of `rowCirculant a`. -/
noncomputable def circulantEig1D (N : ℕ) (a : Fin N → ℂ) (i : Fin N) : ℂ := ∑ j : Fin N,
  a j * Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) * (j.val : ℂ) / (N : ℂ))
theorem circulantEig1D_def (N : ℕ) (a : Fin N → ℂ) : circulantEig1D N a = fun i ↦ ∑ j : Fin N,
    a j * Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) * (j.val : ℂ) / (N : ℂ)) := by rfl
@[simp, grind =] theorem circulantEig1D_apply (N : ℕ) (a : Fin N → ℂ) (i : Fin N) :
    circulantEig1D N a i = ∑ j : Fin N, a j *
      Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) * (j.val : ℂ) / (N : ℂ)) := by rfl
/-- 3D unitary FFT matrix `ℱ = F ⊗ F ⊗ F` on `Grid3D N`. -/
noncomputable def fftMat3D (N : ℕ) : Matrix (Grid3D N) (Grid3D N) ℂ :=
  fftMat1D N ⊗ₖ (fftMat1D N ⊗ₖ fftMat1D N)
theorem fftMat3D_def (N : ℕ) : fftMat3D N = fftMat1D N ⊗ₖ (fftMat1D N ⊗ₖ fftMat1D N) := by rfl
@[simp, grind =] theorem fftMat3D_apply (N : ℕ) (p q : Grid3D N) : fftMat3D N p q =
    fftMat1D N p.1 q.1 * (fftMat1D N p.2.1 q.2.1 * fftMat1D N p.2.2 q.2.2) := by rfl
/-- Algorithm 5.1 axis-by-axis Kronecker factorization:
`ℱ = (F ⊗ I ⊗ I) * (I ⊗ F ⊗ I) * (I ⊗ I ⊗ F)`. -/
theorem fftMat3D_eq_axis_product (N : ℕ) :
    fftMat3D N =
      (fftMat1D N ⊗ₖ ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))) *
        (((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (fftMat1D N ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))) *
          ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ
            ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ fftMat1D N))) := by
  rw [fftMat3D_def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]
/-- 3D eigenvalue vector of `kOp (rowCirculant v₁) h i`. -/
noncomputable def kOpEig {N : ℕ} (v₁ : Fin N → ℝ) (h : ℝ) (i : Fin 3) (p : Grid3D N) : ℂ :=
  let e := circulantEig1D N (fun k ↦ (v₁ k : ℂ))
  (h⁻¹ : ℂ) * match i with | 0 => e p.2.2 | 1 => e p.2.1 | 2 => e p.1
theorem kOpEig_def {N : ℕ} (v₁ : Fin N → ℝ) (h : ℝ) (i : Fin 3) : kOpEig v₁ h i = fun p ↦
    let e := circulantEig1D N (fun k ↦ (v₁ k : ℂ))
    (h⁻¹ : ℂ) * match i with | 0 => e p.2.2 | 1 => e p.2.1 | 2 => e p.1 := by rfl
@[simp, grind =] theorem kOpEig_apply {N : ℕ} (v₁ : Fin N → ℝ) (h : ℝ) (i : Fin 3)
    (p : Grid3D N) : kOpEig v₁ h i p = (h⁻¹ : ℂ) * let e := circulantEig1D N (fun k ↦ (v₁ k : ℂ))
      match i with | 0 => e p.2.2 | 1 => e p.2.1 | 2 => e p.1 := by rfl
/-- 3D eigenvalue vector of `lOp (rowCirculant v₀) α i`. -/
noncomputable def lOpEig {N : ℕ} (v₀ : Fin N → ℝ) (α : Fin 3 → ℝ) (i : Fin 3)
    (p : Grid3D N) : ℂ :=
  let e := circulantEig1D N (fun k ↦ (v₀ k : ℂ))
  (α i : ℂ) * match i with | 0 => e p.2.2 | 1 => e p.2.1 | 2 => e p.1
theorem lOpEig_def {N : ℕ} (v₀ : Fin N → ℝ) (α : Fin 3 → ℝ) (i : Fin 3) : lOpEig v₀ α i = fun p ↦
    let e := circulantEig1D N (fun k ↦ (v₀ k : ℂ))
    (α i : ℂ) * match i with | 0 => e p.2.2 | 1 => e p.2.1 | 2 => e p.1 := by rfl
@[simp, grind =] theorem lOpEig_apply {N : ℕ} (v₀ : Fin N → ℝ) (α : Fin 3 → ℝ) (i : Fin 3)
    (p : Grid3D N) : lOpEig v₀ α i p = (α i : ℂ) * let e := circulantEig1D N (fun k ↦ (v₀ k : ℂ))
      match i with | 0 => e p.2.2 | 1 => e p.2.1 | 2 => e p.1 := by rfl

private lemma conjTranspose_fftMat3D_kron {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    (fftMat3D N)ᴴ * (A ⊗ₖ (B ⊗ₖ C)) * fftMat3D N = ((fftMat1D N)ᴴ * A * fftMat1D N) ⊗ₖ
      (((fftMat1D N)ᴴ * B * fftMat1D N) ⊗ₖ ((fftMat1D N)ᴴ * C * fftMat1D N)) := by
  rw [fftMat3D_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
private lemma kron_diag_eq {N : ℕ} (eig : Fin N → ℂ) (i : Fin 3) :
    diagKron3 (fun _ ↦ Matrix.diagonal eig) i = Matrix.diagonal fun p : Grid3D N ↦
      match i with | 0 => eig p.2.2 | 1 => eig p.2.1 | 2 => eig p.1 := by
  rcases fin3_eq_cases i with rfl | rfl | rfl <;>
    simp [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
private lemma fftMat3D_conj_conjTranspose {N : ℕ} {M : Matrix (Grid3D N) (Grid3D N) ℂ}
    {d : Grid3D N → ℂ} (h : (fftMat3D N)ᴴ * M * fftMat3D N = Matrix.diagonal d) :
    (fftMat3D N)ᴴ * Mᴴ * fftMat3D N = Matrix.diagonal (star d) := by
  have ht := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose] at ht; simpa only [Matrix.mul_assoc] using ht

section FFTNeZero
variable (N : ℕ) [NeZero N]
@[simp] theorem fftMat1D_mul_conjTranspose : fftMat1D N * (fftMat1D N)ᴴ = 1 := by
  rw [fftMat1D_def, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul_unitaryDFT1D]
@[simp] theorem conjTranspose_mul_fftMat1D : (fftMat1D N)ᴴ * fftMat1D N = 1 := by
  rw [fftMat1D_def, Matrix.conjTranspose_conjTranspose, Matrix.unitaryDFT1D_mul_conjTranspose]
theorem rowCirculant_eq_fftMat1D_mul_diagonal (a : Fin N → ℂ) : Matrix.rowCirculant a =
    fftMat1D N * Matrix.diagonal (circulantEig1D N a) * (fftMat1D N)ᴴ := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmul : Matrix.rowCirculant a * fftMat1D N =
      fftMat1D N * Matrix.diagonal (circulantEig1D N a) := by
    ext k i; set r := Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) / (N : ℂ))
    have hr_pow : r ^ N = 1 := by
      rw [← Complex.exp_nat_mul, show (N : ℂ) * (2 * Real.pi * Complex.I * (i.val : ℂ) /
        (N : ℂ)) = ((i.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hN],
        Complex.exp_int_mul_two_pi_mul_I]
    have hF : ∀ m : Fin N, fftMat1D N m i = (Real.sqrt N : ℂ)⁻¹ * r ^ (m : ℕ) := fun m ↦ by
      rw [fftMat1D_apply, ← Complex.exp_nat_mul]; congr 2; ring
    have hξ : circulantEig1D N a i = ∑ j : Fin N, a j * r ^ (j : ℕ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← Complex.exp_nat_mul]; congr 2; ring
    have heig := congrFun (Matrix.rowCirculant_mulVec_pow hr_pow a) k
    simp only [Matrix.mulVec, dotProduct, Matrix.eval_circulantPoly, Pi.smul_apply,
      smul_eq_mul] at heig
    rw [Matrix.mul_diagonal]; simp only [Matrix.mul_apply, hF, hξ]
    calc ∑ j : Fin N, Matrix.rowCirculant a k j * ((Real.sqrt N : ℂ)⁻¹ * r ^ (j : ℕ))
        = (Real.sqrt N : ℂ)⁻¹ * ∑ j : Fin N, Matrix.rowCirculant a k j * r ^ (j : ℕ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (Real.sqrt N : ℂ)⁻¹ * r ^ (k : ℕ) * ∑ j : Fin N, a j * r ^ (j : ℕ) := by rw [heig]; ring
  rw [← Matrix.mul_one (Matrix.rowCirculant a), ← fftMat1D_mul_conjTranspose N,
    ← Matrix.mul_assoc, hmul]
theorem conjTranspose_fftMat1D_mul_rowCirculant_mul_fftMat1D (a : Fin N → ℂ) :
    (fftMat1D N)ᴴ * Matrix.rowCirculant a * fftMat1D N =
      Matrix.diagonal (circulantEig1D N a) := by
  rw [rowCirculant_eq_fftMat1D_mul_diagonal]
  simp only [Matrix.mul_assoc, conjTranspose_mul_fftMat1D, Matrix.mul_one]
  rw [← Matrix.mul_assoc, conjTranspose_mul_fftMat1D, Matrix.one_mul]
@[simp] theorem fftMat3D_mul_conjTranspose : fftMat3D N * (fftMat3D N)ᴴ = 1 := by
  rw [fftMat3D_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, fftMat1D_mul_conjTranspose,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]
@[simp] theorem conjTranspose_mul_fftMat3D : (fftMat3D N)ᴴ * fftMat3D N = 1 := by
  rw [fftMat3D_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, conjTranspose_mul_fftMat1D,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]
private lemma fft3d_diagKron3 (F : Fin 3 → Matrix (Fin N) (Fin N) ℝ) (i : Fin 3) :
    (fftMat3D N)ᴴ * (diagKron3 F i).map Complex.ofReal * fftMat3D N =
      diagKron3 (fun c ↦ (fftMat1D N)ᴴ * (F c).map Complex.ofReal * fftMat1D N) i := by
  rcases fin3_eq_cases i with rfl | rfl | rfl <;>
    simp only [diagKron3_zero, diagKron3_one, diagKron3_two] <;>
    rw [map_ofReal_kronecker, map_ofReal_kronecker,
      Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one,
      conjTranspose_fftMat3D_kron] <;>
    simp only [Matrix.mul_one, conjTranspose_mul_fftMat1D]
theorem conjTranspose_fftMat3D_mul_kOp_zero (D₁ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) :
    let Λ₁ := (fftMat1D N)ᴴ * D₁.map Complex.ofReal * fftMat1D N; let I_N : Matrix (Fin N) _ ℂ := 1
    (fftMat3D N)ᴴ * (kOp D₁ h 0).map Complex.ofReal * fftMat3D N =
      (h⁻¹ : ℂ) • (I_N ⊗ₖ (I_N ⊗ₖ Λ₁)) := by
  simpa [kOp_eq_diagKron3, diagKron3_zero, map_ofReal_smul_mat, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.kronecker_smul, Complex.ofReal_inv] using fft3d_diagKron3 N (fun _ ↦ h⁻¹ • D₁) 0
theorem conjTranspose_fftMat3D_mul_kOp_one (D₁ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) :
    let Λ₁ := (fftMat1D N)ᴴ * D₁.map Complex.ofReal * fftMat1D N; let I_N : Matrix (Fin N) _ ℂ := 1
    (fftMat3D N)ᴴ * (kOp D₁ h 1).map Complex.ofReal * fftMat3D N =
      (h⁻¹ : ℂ) • (I_N ⊗ₖ (Λ₁ ⊗ₖ I_N)) := by
  simpa [kOp_eq_diagKron3, diagKron3_one, map_ofReal_smul_mat, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_kronecker, Matrix.kronecker_smul, Complex.ofReal_inv] using
    fft3d_diagKron3 N (fun _ ↦ h⁻¹ • D₁) 1
theorem conjTranspose_fftMat3D_mul_kOp_two (D₁ : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) :
    let Λ₁ := (fftMat1D N)ᴴ * D₁.map Complex.ofReal * fftMat1D N; let I_N : Matrix (Fin N) _ ℂ := 1
    (fftMat3D N)ᴴ * (kOp D₁ h 2).map Complex.ofReal * fftMat3D N =
      (h⁻¹ : ℂ) • (Λ₁ ⊗ₖ (I_N ⊗ₖ I_N)) := by
  simpa [kOp_eq_diagKron3, diagKron3_two, map_ofReal_smul_mat, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_kronecker, Complex.ofReal_inv] using fft3d_diagKron3 N (fun _ ↦ h⁻¹ • D₁) 2
theorem conjTranspose_fftMat3D_mul_lOp_zero (D₀ : Matrix (Fin N) (Fin N) ℝ) (α : Fin 3 → ℝ) :
    let Λ₀ := (fftMat1D N)ᴴ * D₀.map Complex.ofReal * fftMat1D N; let I_N : Matrix (Fin N) _ ℂ := 1
    (fftMat3D N)ᴴ * (lOp D₀ α 0).map Complex.ofReal * fftMat3D N =
      (α 0 : ℂ) • (I_N ⊗ₖ (I_N ⊗ₖ Λ₀)) := by
  simpa [lOp_eq_diagKron3, diagKron3_zero, map_ofReal_smul_mat, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.kronecker_smul] using fft3d_diagKron3 N (fun c ↦ α c • D₀) 0
theorem conjTranspose_fftMat3D_mul_lOp_one (D₀ : Matrix (Fin N) (Fin N) ℝ) (α : Fin 3 → ℝ) :
    let Λ₀ := (fftMat1D N)ᴴ * D₀.map Complex.ofReal * fftMat1D N; let I_N : Matrix (Fin N) _ ℂ := 1
    (fftMat3D N)ᴴ * (lOp D₀ α 1).map Complex.ofReal * fftMat3D N =
      (α 1 : ℂ) • (I_N ⊗ₖ (Λ₀ ⊗ₖ I_N)) := by
  simpa [lOp_eq_diagKron3, diagKron3_one, map_ofReal_smul_mat, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_kronecker, Matrix.kronecker_smul] using fft3d_diagKron3 N (fun c ↦ α c • D₀) 1
theorem conjTranspose_fftMat3D_mul_lOp_two (D₀ : Matrix (Fin N) (Fin N) ℝ) (α : Fin 3 → ℝ) :
    let Λ₀ := (fftMat1D N)ᴴ * D₀.map Complex.ofReal * fftMat1D N; let I_N : Matrix (Fin N) _ ℂ := 1
    (fftMat3D N)ᴴ * (lOp D₀ α 2).map Complex.ofReal * fftMat3D N =
      (α 2 : ℂ) • (Λ₀ ⊗ₖ (I_N ⊗ₖ I_N)) := by
  simpa [lOp_eq_diagKron3, diagKron3_two, map_ofReal_smul_mat, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_kronecker] using fft3d_diagKron3 N (fun c ↦ α c • D₀) 2
private lemma fft3d_diagKron3_circ (v : Fin N → ℝ) (s : Fin 3 → ℝ) (i : Fin 3) :
    (fftMat3D N)ᴴ * (diagKron3 (fun c ↦ s c • Matrix.rowCirculant v) i).map Complex.ofReal *
        fftMat3D N = Matrix.diagonal fun p : Grid3D N ↦ (s i : ℂ) *
          let e := circulantEig1D N (fun k ↦ (v k : ℂ))
          match i with | 0 => e p.2.2 | 1 => e p.2.1 | 2 => e p.1 := by
  have hL : (fftMat1D N)ᴴ * (Matrix.rowCirculant v).map Complex.ofReal * fftMat1D N =
      Matrix.diagonal (circulantEig1D N fun k ↦ (v k : ℂ)) := by
    rw [Matrix.map_rowCirculant]; exact conjTranspose_fftMat1D_mul_rowCirculant_mul_fftMat1D N _
  rw [fft3d_diagKron3]
  have hdi : diagKron3 (fun c ↦ (fftMat1D N)ᴴ * (s c • Matrix.rowCirculant v).map Complex.ofReal *
      fftMat1D N) i = (s i : ℂ) • diagKron3 (fun _ ↦ Matrix.diagonal
        (circulantEig1D N fun k ↦ (v k : ℂ))) i := by
    rcases fin3_eq_cases i with rfl | rfl | rfl <;>
      simp [map_ofReal_smul_mat, hL, Matrix.kronecker_smul, Matrix.smul_kronecker]
  rw [hdi, kron_diag_eq]; simp [← Matrix.diagonal_smul]
theorem conjTranspose_fftMat3D_mul_kOp_rowCirculant (v₁ : Fin N → ℝ) (h : ℝ) (i : Fin 3) :
    (fftMat3D N)ᴴ * (kOp (Matrix.rowCirculant v₁) h i).map Complex.ofReal * fftMat3D N =
      Matrix.diagonal (kOpEig v₁ h i) := by
  rw [kOp_eq_diagKron3, fft3d_diagKron3_circ]; congr 1; ext p
  rw [kOpEig_apply, Complex.ofReal_inv]; rfl
theorem conjTranspose_fftMat3D_mul_lOp_rowCirculant (v₀ : Fin N → ℝ) (α : Fin 3 → ℝ) (i : Fin 3) :
    (fftMat3D N)ᴴ * (lOp (Matrix.rowCirculant v₀) α i).map Complex.ofReal * fftMat3D N =
      Matrix.diagonal (lOpEig v₀ α i) := by
  rw [lOp_eq_diagKron3, fft3d_diagKron3_circ]; rfl
private lemma fftMat3D_conj_mul {M₁ M₂ : Matrix (Grid3D N) (Grid3D N) ℂ} {d₁ d₂ : Grid3D N → ℂ}
    (h₁ : (fftMat3D N)ᴴ * M₁ * fftMat3D N = Matrix.diagonal d₁)
    (h₂ : (fftMat3D N)ᴴ * M₂ * fftMat3D N = Matrix.diagonal d₂) :
    (fftMat3D N)ᴴ * (M₁ * M₂) * fftMat3D N = Matrix.diagonal (d₁ * d₂) := by
  rw [show (fftMat3D N)ᴴ * (M₁ * M₂) * fftMat3D N =
    ((fftMat3D N)ᴴ * M₁ * fftMat3D N) * ((fftMat3D N)ᴴ * M₂ * fftMat3D N) by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (fftMat3D N), fftMat3D_mul_conjTranspose, Matrix.one_mul],
    h₁, h₂, Matrix.diagonal_mul_diagonal]; rfl
theorem conjTranspose_fftMat3D_mul_kOp_lOp_products (v₁ v₀ : Fin N → ℝ) (h : ℝ) (α : Fin 3 → ℝ)
    (i j : Fin 3) :
    let K := fun r ↦ (kOp (Matrix.rowCirculant v₁) h r).map Complex.ofReal
    let L := fun r ↦ (lOp (Matrix.rowCirculant v₀) α r).map Complex.ofReal
    ((fftMat3D N)ᴴ * (K i * K j) * fftMat3D N = Matrix.diagonal (kOpEig v₁ h i * kOpEig v₁ h j)) ∧
    ((fftMat3D N)ᴴ * (K i * (K j)ᴴ) * fftMat3D N =
      Matrix.diagonal (kOpEig v₁ h i * star (kOpEig v₁ h j))) ∧
    ((fftMat3D N)ᴴ * (K i * L j) * fftMat3D N = Matrix.diagonal (kOpEig v₁ h i * lOpEig v₀ α j)) ∧
    ((fftMat3D N)ᴴ * (K i * (L j)ᴴ) * fftMat3D N =
      Matrix.diagonal (kOpEig v₁ h i * star (lOpEig v₀ α j))) := by
  have hK := conjTranspose_fftMat3D_mul_kOp_rowCirculant N v₁ h
  have hL := conjTranspose_fftMat3D_mul_lOp_rowCirculant N v₀ α
  exact ⟨fftMat3D_conj_mul N (hK i) (hK j), fftMat3D_conj_mul N (hK i)
    (fftMat3D_conj_conjTranspose (hK j)), fftMat3D_conj_mul N (hK i) (hL j),
    fftMat3D_conj_mul N (hK i) (fftMat3D_conj_conjTranspose (hL j))⟩
private lemma diagonal_sum_eq {α R : Type*} [DecidableEq α] [AddCommMonoid R] {ι' : Type*}
    (s : Finset ι') (f : ι' → α → R) :
    ∑ j ∈ s, Matrix.diagonal (f j) = Matrix.diagonal (∑ j ∈ s, f j) := by
  ext x y; by_cases h : x = y <;> simp [Matrix.sum_apply, h]
private lemma diagonal_add_eq {α R : Type*} [DecidableEq α] [AddMonoid R] (f g : α → R) :
    Matrix.diagonal f + Matrix.diagonal g = Matrix.diagonal (f + g) := by
  ext x y; by_cases h : x = y <;> simp [h]
theorem conjTranspose_fftMat3D_mul_dHatOp (v₁ v₀ : Fin N → ℝ) (h : ℝ) (α : Fin 3 → ℝ)
    (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    let dEig := (∑ j : Fin 3, (Bmat j i : ℂ) • kOpEig v₁ h j) + Complex.I • lOpEig v₀ α i
    (fftMat3D N)ᴴ * (dHatOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α Bmat i) *
        fftMat3D N = Matrix.diagonal dEig := by
  intro dEig
  have hmap : (kHatOp (Matrix.rowCirculant v₁) h Bmat i).map Complex.ofReal =
      ∑ j : Fin 3, (Bmat j i : ℂ) • (kOp (Matrix.rowCirculant v₁) h j).map Complex.ofReal := by
    ext x y; simp [kHatOp_def, Matrix.sum_apply]
  rw [dHatOp_def, hmap]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    conjTranspose_fftMat3D_mul_kOp_rowCirculant N v₁ h,
    conjTranspose_fftMat3D_mul_lOp_rowCirculant N v₀ α i, ← Matrix.diagonal_smul, diagonal_sum_eq]
  exact diagonal_add_eq _ _
theorem conjTranspose_fftMat3D_mul_scalarLaplacian (v₁ v₀ : Fin N → ℝ) (h : ℝ) (α : Fin 3 → ℝ)
    (Bmat : Matrix (Fin 3) (Fin 3) ℝ) :
    let D := dHatOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α Bmat
    let dEig : Fin 3 → Grid3D N → ℂ := fun i ↦
      (∑ j : Fin 3, (Bmat j i : ℂ) • kOpEig v₁ h j) + Complex.I • lOpEig v₀ α i
    (fftMat3D N)ᴴ * scalarLaplacian D * fftMat3D N =
      Matrix.diagonal (∑ i : Fin 3, dEig i * star (dEig i)) := by
  intro D dEig; rw [scalarLaplacian_eq_sum]; simp only [Matrix.mul_sum, Matrix.sum_mul]
  have hterm : ∀ i : Fin 3, (fftMat3D N)ᴴ * (D i * (D i)ᴴ) * fftMat3D N =
      Matrix.diagonal (dEig i * star (dEig i)) := fun i ↦
    fftMat3D_conj_mul N (conjTranspose_fftMat3D_mul_dHatOp N v₁ v₀ h α Bmat i)
      (fftMat3D_conj_conjTranspose (conjTranspose_fftMat3D_mul_dHatOp N v₁ v₀ h α Bmat i))
  simp_rw [hterm, diagonal_sum_eq]
end FFTNeZero

private lemma eq_fftMat3D_mul_of_conj {N : ℕ} [NeZero N] {M D : Matrix (Grid3D N) (Grid3D N) ℂ}
    (h : (fftMat3D N)ᴴ * M * fftMat3D N = D) :
    M = fftMat3D N * D * (fftMat3D N)ᴴ ∧ M * fftMat3D N = fftMat3D N * D := by
  have h2 : M * fftMat3D N = fftMat3D N * D := by
    calc M * fftMat3D N = (fftMat3D N * (fftMat3D N)ᴴ) * M * fftMat3D N := by simp
      _ = fftMat3D N * ((fftMat3D N)ᴴ * M * fftMat3D N) := by simp only [Matrix.mul_assoc]
      _ = fftMat3D N * D := by rw [h]
  exact ⟨by calc M = M * (fftMat3D N * (fftMat3D N)ᴴ) := by simp
    _ = (M * fftMat3D N) * (fftMat3D N)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = fftMat3D N * D * (fftMat3D N)ᴴ := by rw [h2], h2⟩
private lemma mulVec_fftMat3D_single_of_conj {N : ℕ} [NeZero N]
    {M : Matrix (Grid3D N) (Grid3D N) ℂ} {d : Grid3D N → ℂ}
    (h : (fftMat3D N)ᴴ * M * fftMat3D N = Matrix.diagonal d) (q : Grid3D N) :
    M *ᵥ (fftMat3D N *ᵥ Pi.single q (1 : ℂ)) = d q • (fftMat3D N *ᵥ Pi.single q (1 : ℂ)) := by
  rw [Matrix.mulVec_mulVec, (eq_fftMat3D_mul_of_conj h).2, ← Matrix.mulVec_mulVec]
  have hd : Matrix.diagonal d *ᵥ Pi.single q (1 : ℂ) = d q • Pi.single q (1 : ℂ) := by
    ext p; simp only [Matrix.mulVec_diagonal, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with hp <;> simp [hp]
  rw [hd, Matrix.mulVec_smul]
/-- 3D FFT-based linear solver computing `ℱ *ᵥ (D⁻¹ *ᵥ (ℱᴴ *ᵥ b))` on `Grid3D N`. -/
noncomputable def fftSolve3D (N : ℕ) (d b : Grid3D N → ℂ) : Grid3D N → ℂ :=
  fftMat3D N *ᵥ fun p ↦ (d p)⁻¹ * ((fftMat3D N)ᴴ *ᵥ b) p
theorem fftSolve3D_def (N : ℕ) (d : Grid3D N → ℂ) :
    fftSolve3D N d = fun b ↦ fftMat3D N *ᵥ fun p ↦ (d p)⁻¹ * ((fftMat3D N)ᴴ *ᵥ b) p := by rfl
@[simp, grind =] theorem fftSolve3D_apply (N : ℕ) (d b : Grid3D N → ℂ) (q : Grid3D N) :
    fftSolve3D N d b q = (fftMat3D N *ᵥ fun p ↦ (d p)⁻¹ * ((fftMat3D N)ᴴ *ᵥ b) p) q := by rfl
/-- Two-sided inverse linear-solver guarantee for `fftSolve3D N d`. -/
theorem fftSolve3D_spec (N : ℕ) [NeZero N] {M : Matrix (Grid3D N) (Grid3D N) ℂ}
    {d : Grid3D N → ℂ} (hdiag : (fftMat3D N)ᴴ * M * fftMat3D N = Matrix.diagonal d)
    (hd : ∀ p, d p ≠ 0) (b x : Grid3D N → ℂ) :
    M *ᵥ fftSolve3D N d b = b ∧ fftSolve3D N d (M *ᵥ x) = x ∧
      (M *ᵥ x = b ↔ x = fftSolve3D N d b) := by
  set Minv := fftMat3D N * Matrix.diagonal (fun p ↦ (d p)⁻¹) * (fftMat3D N)ᴴ
  have hact : ∀ y, fftSolve3D N d y = Minv *ᵥ y := fun y ↦ by
    change fftMat3D N *ᵥ (fun p ↦ (d p)⁻¹ * ((fftMat3D N)ᴴ *ᵥ y) p) = Minv *ᵥ y
    have hv : (fun p ↦ (d p)⁻¹ * ((fftMat3D N)ᴴ *ᵥ y) p) =
        Matrix.diagonal (fun p ↦ (d p)⁻¹) *ᵥ ((fftMat3D N)ᴴ *ᵥ y) := by
      ext p; rw [Matrix.mulVec_diagonal]
    rw [hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hmul : ∀ f g : Grid3D N → ℂ, (∀ p, f p * g p = 1) →
      (fftMat3D N * Matrix.diagonal f * (fftMat3D N)ᴴ) *
        (fftMat3D N * Matrix.diagonal g * (fftMat3D N)ᴴ) = 1 := fun f g hfg ↦ by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (fftMat3D N)ᴴ, conjTranspose_mul_fftMat3D, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal f), Matrix.diagonal_mul_diagonal,
      show (fun p ↦ f p * g p) = fun _ ↦ 1 from funext hfg, Matrix.diagonal_one, Matrix.one_mul,
      fftMat3D_mul_conjTranspose]
  have hM := (eq_fftMat3D_mul_of_conj hdiag).1
  have hsol : ∀ y, M *ᵥ fftSolve3D N d y = y := fun y ↦ by
    rw [hact, Matrix.mulVec_mulVec, hM, hmul d _ fun p ↦ mul_inv_cancel₀ (hd p), Matrix.one_mulVec]
  have hleft : ∀ y, fftSolve3D N d (M *ᵥ y) = y := fun y ↦ by
    rw [hact, Matrix.mulVec_mulVec, hM, hmul _ d fun p ↦ inv_mul_cancel₀ (hd p), Matrix.one_mulVec]
  exact ⟨hsol b, hleft x, ⟨fun h ↦ by rw [← h, hleft], fun h ↦ by rw [h, hsol]⟩⟩
theorem fftSolve3D_preconditioner_one_spec (N : ℕ) [NeZero N]
    {D : Fin 3 → Matrix (Grid3D N) (Grid3D N) ℂ} (hcomm : ∀ i j, D i * (D j)ᴴ = (D j)ᴴ * D i)
    {d : Grid3D N → ℂ}
    (hdiag : (fftMat3D N)ᴴ * scalarLaplacian D * fftMat3D N = Matrix.diagonal d)
    (hd : ∀ p, d p ≠ 0) (b u : VecGrid3D N → ℂ) : preconditioner D 1 *ᵥ u = b ↔
      ∀ c : Fin 3, (fun p ↦ u (c, p)) = fftSolve3D N d (fun p ↦ b (c, p)) := by
  rw [preconditioner_one_eq_vecLaplacian, vecLaplacian_eq_one_kronecker_scalarLaplacian hcomm]
  have hcomp : ∀ c : Fin 3,
      (fun p ↦ (((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ scalarLaplacian D) *ᵥ u) (c, p)) =
        scalarLaplacian D *ᵥ fun p ↦ u (c, p) := fun c ↦ by
    ext p; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single c (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm])
      (fun hc ↦ absurd (Finset.mem_univ _) hc)]; simp
  refine ⟨fun h c ↦ (fftSolve3D_spec N hdiag hd (fun p ↦ b (c, p)) (fun p ↦ u (c, p))).2.2.mp
    (by rw [← hcomp c, h]), fun h ↦ ?_⟩
  ext ⟨c, p⟩; exact congrFun ((hcomp c).trans
    ((fftSolve3D_spec N hdiag hd (fun q ↦ b (c, q)) (fun q ↦ u (c, q))).2.2.mpr (h c))) p
/-- Unscaled Kronecker products omitting `h⁻¹` or `α 0` fail at `N = 2, h = 2, α = ![2, 0, 0]`. -/
theorem erratum_fft_missing_scale_witness :
    let Λ₁ := (fftMat1D 2)ᴴ * (diffMat1D 2).map Complex.ofReal * fftMat1D 2
    let Λ₀ := (fftMat1D 2)ᴴ * (avgMat1D 2).map Complex.ofReal * fftMat1D 2
    let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
    (fftMat3D 2)ᴴ * (kOp (diffMat1D 2) 2 0).map Complex.ofReal * fftMat3D 2 ≠
        I₂ ⊗ₖ (I₂ ⊗ₖ Λ₁) ∧
      (fftMat3D 2)ᴴ * (lOp (avgMat1D 2) ![2, 0, 0] 0).map Complex.ofReal * fftMat3D 2 ≠
        I₂ ⊗ₖ (I₂ ⊗ₖ Λ₀) := by
  intro Λ₁ Λ₀ I₂
  have hne : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (s : ℂ), A 0 0 ≠ 0 → s ≠ 1 →
      let M := (fftMat1D 2)ᴴ * A.map Complex.ofReal * fftMat1D 2
      s • (I₂ ⊗ₖ (I₂ ⊗ₖ M)) ≠ I₂ ⊗ₖ (I₂ ⊗ₖ M) := by
    intro A s hA hs M heq
    rcases smul_eq_zero.mp (show (s - 1) • (I₂ ⊗ₖ (I₂ ⊗ₖ M)) = 0 by
      rw [sub_smul, one_smul, heq, sub_self]) with hc | hm
    · exact hs (sub_eq_zero.mp hc)
    · have hM0 : M = 0 := by ext i j; simpa [I₂] using congrFun (congrFun hm (0, 0, i)) (0, 0, j)
      have hzero : A.map Complex.ofReal = 0 := by
        simpa only [M, Matrix.mul_assoc, fftMat1D_mul_conjTranspose, Matrix.mul_one,
          Matrix.mul_zero, Matrix.zero_mul, ← Matrix.mul_assoc (fftMat1D 2), Matrix.one_mul] using
          congrArg (fun X ↦ fftMat1D 2 * X * (fftMat1D 2)ᴴ) hM0
      exact hA (Complex.ofReal_eq_zero.mp (congrFun (congrFun hzero 0) 0))
  exact ⟨(conjTranspose_fftMat3D_mul_kOp_zero 2 (diffMat1D 2) 2).symm ▸
      hne (diffMat1D 2) _ (by simp [diffMat1D_apply, diffVec1D_apply]) (by norm_num),
    (conjTranspose_fftMat3D_mul_lOp_zero 2 (avgMat1D 2) ![2, 0, 0]).symm ▸
      hne (avgMat1D 2) _ (by simp [avgMat1D_apply, avgVec1D_apply]) (by norm_num)⟩
end FFTSolver

/-! ### 2. Section 4.5 Remark: Brillouin-Zone Positivity, `dim H = 0`, and Safety Penalty -/
section BrillouinZoneRemark
private lemma re_star_dotProduct_self {α : Type*} [Fintype α] (v : α → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : α, ‖v i‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
private lemma sum_norm_sq_eq_zero_iff {α : Type*} [Fintype α] (v : α → ℂ) :
    ∑ i : α, ‖v i‖ ^ 2 = 0 ↔ v = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), funext_iff]; simp
private lemma dot_mul_conjTranspose_self {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (x : m → ℂ) :
    star x ⬝ᵥ ((M * Mᴴ) *ᵥ x) = star (Mᴴ *ᵥ x) ⬝ᵥ (Mᴴ *ᵥ x) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]
private lemma exp_two_pi_I_mul_fin_one (N : ℕ) [NeZero N] (i : Fin N) :
    Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) * ((1 : Fin N).val : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) / (N : ℂ)) := by
  rcases eq_or_ne N 1 with rfl | hN
  · rw [Nat.lt_one_iff.mp i.isLt]; simp
  · rw [Fin.val_one', Nat.mod_eq_of_lt (lt_of_le_of_ne (Nat.pos_of_ne_zero (NeZero.ne N))
      hN.symm)]; simp
private lemma dOp_diffMat1D_mul_conjTranspose_comm (N : ℕ) (h : ℝ) (α : Fin 3 → ℝ)
    (i j : Fin 3) :
    dOp (diffMat1D N) (avgMat1D N) h α i * (dOp (diffMat1D N) (avgMat1D N) h α j)ᴴ =
      (dOp (diffMat1D N) (avgMat1D N) h α j)ᴴ * dOp (diffMat1D N) (avgMat1D N) h α i := by
  rw [diffMat1D_def, avgMat1D_def]
  exact dOp_rowCirculant_mul_conjTranspose_comm (diffVec1D N) (avgVec1D N) h α i j
private lemma mem_ker_div_conjTranspose_iff_scalarLaplacian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Fin 3 → Matrix ι ι ℂ) (v : ι → ℂ) :
    WithLp.toLp 2 v ∈ LinearMap.ker (discreteDiv D)ᴴ.toEuclideanLin ↔
      scalarLaplacian D *ᵥ v = 0 := by
  rw [LinearMap.mem_ker]; constructor
  · intro hv; have hv0 : (discreteDiv D)ᴴ *ᵥ v = 0 := by simpa using congrArg WithLp.ofLp hv
    rw [scalarLaplacian_eq, ← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero]
  · intro hLv; have hdot : (star v ⬝ᵥ (scalarLaplacian D *ᵥ v)).re = 0 := by rw [hLv]; simp
    rw [scalarLaplacian_eq, dot_mul_conjTranspose_self, re_star_dotProduct_self,
      sum_norm_sq_eq_zero_iff] at hdot; simp [hdot]
theorem circulantEig1D_diffVec1D (N : ℕ) [NeZero N] (i : Fin N) :
    circulantEig1D N (fun k ↦ (diffVec1D N k : ℂ)) i =
      Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) / (N : ℂ)) - 1 := by
  rw [circulantEig1D_apply, diffVec1D_eq_single]
  simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, Pi.single_apply,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.val_zero, CharP.cast_eq_zero, mul_zero,
    zero_div, Complex.exp_zero, exp_two_pi_I_mul_fin_one]
theorem circulantEig1D_avgVec1D (N : ℕ) [NeZero N] (i : Fin N) :
    circulantEig1D N (fun k ↦ (avgVec1D N k : ℂ)) i =
      (1 + Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) / (N : ℂ))) / 2 := by
  rw [circulantEig1D_apply, avgVec1D_eq_single]
  simp only [Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, Pi.single_apply,
    apply_ite Complex.ofReal, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, Complex.exp_zero,
    exp_two_pi_I_mul_fin_one]; ring
/-- Closed-form real Fourier eigenvalues of `scalarLaplacian (dOp (diffMat1D N) (avgMat1D N) h α)`
at mode `p : Grid3D N`. -/
noncomputable def scalarLaplacianSimpleEig (N : ℕ) (h : ℝ) (α : Fin 3 → ℝ) (p : Grid3D N) : ℝ :=
  ∑ c : Fin 3,
    let θ : ℝ := Real.pi * ((match c with | 0 => p.2.2 | 1 => p.2.1 | 2 => p.1).val : ℝ) / N
    (2 / h * Real.sin θ + α c * Real.cos θ) ^ 2
theorem scalarLaplacianSimpleEig_def (N : ℕ) (h : ℝ) (α : Fin 3 → ℝ) :
    scalarLaplacianSimpleEig N h α = fun p ↦ ∑ c : Fin 3,
      let θ : ℝ := Real.pi * ((match c with | 0 => p.2.2 | 1 => p.2.1 | 2 => p.1).val : ℝ) / N
      (2 / h * Real.sin θ + α c * Real.cos θ) ^ 2 := by rfl
@[simp, grind =] theorem scalarLaplacianSimpleEig_apply (N : ℕ) (h : ℝ) (α : Fin 3 → ℝ)
    (p : Grid3D N) : scalarLaplacianSimpleEig N h α p = ∑ c : Fin 3,
      let θ : ℝ := Real.pi * ((match c with | 0 => p.2.2 | 1 => p.2.1 | 2 => p.1).val : ℝ) / N
      (2 / h * Real.sin θ + α c * Real.cos θ) ^ 2 := by rfl
private lemma one_dim_symbol_norm_sq (h a φ : ℝ) :
    let z : ℂ := (h⁻¹ : ℂ) * (Complex.exp (2 * (φ : ℂ) * Complex.I) - 1) +
      Complex.I * ((a : ℂ) * ((1 + Complex.exp (2 * (φ : ℂ) * Complex.I)) / 2))
    z * star z = (((2 / h * Real.sin φ + a * Real.cos φ) ^ 2 : ℝ) : ℂ) := by
  intro z
  have hexp : Complex.exp (2 * (φ : ℂ) * Complex.I) =
      (Real.cos (2 * φ) : ℂ) + (Real.sin (2 * φ) : ℂ) * Complex.I := by
    rw [show (2 : ℂ) * (φ : ℂ) = ((2 * φ : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  set r : ℝ := h⁻¹ * (Real.cos (2 * φ) - 1) - a * (Real.sin (2 * φ) / 2)
  set i : ℝ := h⁻¹ * Real.sin (2 * φ) + a * ((1 + Real.cos (2 * φ)) / 2)
  have hz : z = (r : ℂ) + (i : ℂ) * Complex.I := by
    dsimp only [z, r, i]; rw [hexp, ← Complex.ofReal_inv]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    linear_combination ((a : ℂ) * ((Real.sin (2 * φ) : ℂ) / 2)) * Complex.I_sq
  have hmul_ri : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I) *
      star ((x : ℂ) + (y : ℂ) * Complex.I) = ((x ^ 2 + y ^ 2 : ℝ) : ℂ) := fun x y ↦ by
    rw [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]
    linear_combination -((y : ℂ) ^ 2) * Complex.I_sq
  have hc1 : Real.cos (2 * φ) - 1 = -2 * Real.sin φ ^ 2 := by
    rw [Real.cos_two_mul']; linear_combination Real.sin_sq_add_cos_sq φ
  have hc2 : 1 + Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 := by
    rw [Real.cos_two_mul']; linear_combination -(Real.sin_sq_add_cos_sq φ)
  have hr : r = -Real.sin φ * (2 / h * Real.sin φ + a * Real.cos φ) := by
    dsimp only [r]; rw [hc1, Real.sin_two_mul, div_eq_mul_inv]; ring
  have hi : i = Real.cos φ * (2 / h * Real.sin φ + a * Real.cos φ) := by
    dsimp only [i]; rw [hc2, Real.sin_two_mul, div_eq_mul_inv]; ring
  rw [hz, hmul_ri]; congr 1; rw [hr, hi]
  linear_combination (2 / h * Real.sin φ + a * Real.cos φ) ^ 2 * Real.sin_sq_add_cos_sq φ
theorem conjTranspose_fftMat3D_mul_scalarLaplacian_dOp (N : ℕ) [NeZero N] (h : ℝ)
    (α : Fin 3 → ℝ) :
    (fftMat3D N)ᴴ * scalarLaplacian (dOp (diffMat1D N) (avgMat1D N) h α) * fftMat3D N =
      Matrix.diagonal fun p ↦ (scalarLaplacianSimpleEig N h α p : ℂ) := by
  have hD : dOp (diffMat1D N) (avgMat1D N) h α =
      dHatOp (Matrix.rowCirculant (diffVec1D N)) (Matrix.rowCirculant (avgVec1D N)) h α 1 :=
    funext fun c ↦ by rw [dHatOp_one, diffMat1D_def, avgMat1D_def]
  rw [hD, conjTranspose_fftMat3D_mul_scalarLaplacian N (diffVec1D N) (avgVec1D N) h α 1]
  congr 1; ext p; simp only [Finset.sum_apply, Pi.mul_apply, Pi.star_apply,
    scalarLaplacianSimpleEig_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hsum1 : (∑ j : Fin 3, ((1 : Matrix (Fin 3) (Fin 3) ℝ) j c : ℂ) •
      kOpEig (diffVec1D N) h j) p = kOpEig (diffVec1D N) h c p := by
    rw [Finset.sum_apply, Finset.sum_eq_single c (fun j _ hj ↦ by simp [hj])
      (fun hc ↦ absurd (Finset.mem_univ c) hc)]; simp
  simp only [Pi.add_apply, Pi.smul_apply, hsum1, smul_eq_mul]
  rcases fin3_eq_cases c with rfl | rfl | rfl <;>
    simp only [kOpEig_apply, lOpEig_apply, circulantEig1D_diffVec1D, circulantEig1D_avgVec1D] <;>
    (set m : Fin N := _
     rw [show 2 * (Real.pi : ℂ) * Complex.I * (m.val : ℂ) / (N : ℂ) =
       2 * ((Real.pi * (m.val : ℝ) / N : ℝ) : ℂ) * Complex.I by push_cast; ring]
     exact one_dim_symbol_norm_sq h _ (Real.pi * (m.val : ℝ) / N))
/-- Zero-mode eigenvalue `scalarLaplacianSimpleEig N h α (0, 0, 0) = ∑ c, (α c) ^ 2` on `1`. -/
theorem scalarLaplacian_dOp_zero_mode_eig_eq_norm_sq (N : ℕ) [NeZero N] (h : ℝ) (α : Fin 3 → ℝ) :
    scalarLaplacianSimpleEig N h α (0, 0, 0) = ∑ c : Fin 3, (α c) ^ 2 ∧
      scalarLaplacian (dOp (diffMat1D N) (avgMat1D N) h α) *ᵥ (fun _ : Grid3D N ↦ (1 : ℂ)) =
        ((∑ c : Fin 3, (α c) ^ 2 : ℝ) : ℂ) • (fun _ : Grid3D N ↦ (1 : ℂ)) := by
  have heig0 : scalarLaplacianSimpleEig N h α (0, 0, 0) = ∑ c : Fin 3, (α c) ^ 2 := by
    rw [scalarLaplacianSimpleEig_apply]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rcases fin3_eq_cases c with rfl | rfl | rfl <;> simp
  refine ⟨heig0, ?_⟩; set s : ℂ := ((Real.sqrt N : ℂ)⁻¹) ^ 3
  have hs_ne : s ≠ 0 := pow_ne_zero 3 (inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))))))
  have hcol0 : fftMat3D N *ᵥ Pi.single ((0, 0, 0) : Grid3D N) (1 : ℂ) =
      s • (fun _ : Grid3D N ↦ (1 : ℂ)) := by
    ext ⟨a, b, c⟩; simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, fftMat3D_apply, fftMat1D_apply,
      Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, Complex.exp_zero, Pi.smul_apply,
      smul_eq_mul, s]; ring
  have hact := mulVec_fftMat3D_single_of_conj
    (conjTranspose_fftMat3D_mul_scalarLaplacian_dOp N h α) (0, 0, 0)
  rw [hcol0, Matrix.mulVec_smul, heig0, smul_comm] at hact
  exact smul_right_injective _ hs_ne hact

private lemma two_div_le_sin_pi_mul_div {N : ℕ} [NeZero N] (m : Fin N) (hm : m ≠ 0) :
    (2 : ℝ) / (N : ℝ) ≤ Real.sin (Real.pi * (m.val : ℝ) / (N : ℝ)) := by
  have hm_pos : 1 ≤ m.val := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hm (Fin.ext (by simpa using h0))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set k : ℕ := min m.val (N - m.val)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk_half : (2 * k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * k ≤ N by omega)
  set ψ : ℝ := Real.pi * (k : ℝ) / (N : ℝ)
  have hψ_pi2 : ψ ≤ Real.pi / 2 := (div_le_div_iff₀ hN_pos two_pos).mpr (by nlinarith [Real.pi_pos])
  have hsin_eq : Real.sin ψ = Real.sin (Real.pi * (m.val : ℝ) / (N : ℝ)) := by
    rcases le_total m.val (N - m.val) with hle | hle
    · simp [ψ, k, min_eq_left hle]
    · have hsub : Real.pi - ψ = Real.pi * (m.val : ℝ) / (N : ℝ) := by
        simp only [ψ, k, min_eq_right hle]; rw [Nat.cast_sub m.isLt.le]; field_simp [hN_pos.ne']
        ring
      rw [← hsub, Real.sin_pi_sub]
  calc (2 : ℝ) / (N : ℝ) ≤ 2 * (k : ℝ) / (N : ℝ) := by gcongr; linarith
    _ = 2 / Real.pi * ψ := by dsimp only [ψ]; field_simp [Real.pi_ne_zero]
    _ ≤ Real.sin ψ := Real.mul_le_sin (by positivity) hψ_pi2
    _ = Real.sin (Real.pi * (m.val : ℝ) / (N : ℝ)) := hsin_eq
/-- Mesh-independent lower bound `16 / l ^ 2 ≤ λ_p` for every nonzero mode at `α = 0`
(Remark 4.6, `h = l / N`). -/
theorem scalarLaplacianSimpleEig_zero_ge_of_ne_zero {N : ℕ} [NeZero N] {l : ℝ} (hl : 0 < l)
    {p : Grid3D N} (hp : p ≠ (0, 0, 0)) :
    16 / l ^ 2 ≤ scalarLaplacianSimpleEig N (l / N) 0 p := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hterm : ∀ m : Fin N, m ≠ 0 →
      16 / l ^ 2 ≤ (2 / (l / N) * Real.sin (Real.pi * (m.val : ℝ) / N) +
        (0 : ℝ) * Real.cos (Real.pi * (m.val : ℝ) / N)) ^ 2 := fun m hm ↦ by
    have hsin := two_div_le_sin_pi_mul_div m hm
    have h1 : 4 / l ≤ 2 / (l / N) * Real.sin (Real.pi * (m.val : ℝ) / N) := by
      calc 4 / l = 2 / (l / (N : ℝ)) * (2 / (N : ℝ)) := by
            field_simp [hl.ne', hN_pos.ne']; norm_num
        _ ≤ 2 / (l / (N : ℝ)) * Real.sin (Real.pi * (m.val : ℝ) / N) :=
          mul_le_mul_of_nonneg_left hsin (by positivity)
    have h2 : 16 / l ^ 2 = (4 / l) ^ 2 := by ring
    rw [zero_mul, add_zero, h2]
    exact sq_le_sq' (by linarith [show (0 : ℝ) ≤ 4 / l by positivity]) h1
  rw [scalarLaplacianSimpleEig_apply, Fin.sum_univ_three]
  dsimp only [Pi.zero_apply]
  by_cases hm0 : p.2.2 ≠ 0
  · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (hterm p.2.2 hm0) (sq_nonneg _))
      (sq_nonneg _)
  · by_cases hm1 : p.2.1 ≠ 0
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (sq_nonneg _) (hterm p.2.1 hm1))
        (sq_nonneg _)
    · have hm2 : p.1 ≠ 0 := fun h2 ↦
        hp (Prod.ext h2 (Prod.ext (not_ne_iff.mp hm1) (not_ne_iff.mp hm0)))
      exact le_add_of_nonneg_of_le (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hterm p.1 hm2)
/-- Mesh-independent upper bound `λ_{(0,0,1)} ≤ 4 π ^ 2 / l ^ 2` at `α = 0`
(Remark 4.6, `h = l / N`). -/
theorem scalarLaplacianSimpleEig_zero_fundamental_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) {l : ℝ}
    (hl : 0 < l) :
    scalarLaplacianSimpleEig N (l / N) 0 (0, 0, ⟨1, by omega⟩) ≤ 4 * Real.pi ^ 2 / l ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hθ_nonneg : 0 ≤ Real.pi / N := by positivity
  have hθ_le_pi : Real.pi / N ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ N))
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / N) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ_nonneg hθ_le_pi
  have hsin_le : Real.sin (Real.pi / N) ≤ Real.pi / N := Real.sin_le hθ_nonneg
  have hprod : 2 / (l / N) * Real.sin (Real.pi / N) ≤ 2 * Real.pi / l := by
    calc 2 / (l / (N : ℝ)) * Real.sin (Real.pi / N)
        ≤ 2 / (l / (N : ℝ)) * (Real.pi / N) := mul_le_mul_of_nonneg_left hsin_le (by positivity)
      _ = 2 * Real.pi / l := by field_simp [hl.ne', hN_pos.ne']
  rw [scalarLaplacianSimpleEig_apply, Fin.sum_univ_three]
  simp only [Pi.zero_apply, zero_mul, add_zero, Fin.val_zero, CharP.cast_eq_zero, mul_zero,
    zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  norm_num
  have hnonneg : 0 ≤ 2 / (l / (N : ℝ)) * Real.sin (Real.pi / N) := by positivity
  calc (2 / (l / (N : ℝ)) * Real.sin (Real.pi / N)) ^ 2
      ≤ (2 * Real.pi / l) ^ 2 := sq_le_sq' (by linarith) hprod
    _ = 4 * Real.pi ^ 2 / l ^ 2 := by ring
private lemma bril_term_pos {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h) {a : ℝ}
    (ha : |a| ≤ Real.pi / ((N : ℝ) * h)) {m : Fin N} (hm : m ≠ 0) :
    0 < (2 / h * Real.sin (Real.pi * (m.val : ℝ) / N) +
      a * Real.cos (Real.pi * (m.val : ℝ) / N)) ^ 2 := by
  set φ : ℝ := Real.pi * (m.val : ℝ) / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h1 : 4 / ((N : ℝ) * h) ≤ 2 / h * Real.sin φ := by
    calc 4 / ((N : ℝ) * h) = (2 / h) * (2 / (N : ℝ)) := by ring
      _ ≤ 2 / h * Real.sin φ :=
        mul_le_mul_of_nonneg_left (two_div_le_sin_pi_mul_div m hm) (by positivity)
  have h2 : |a * Real.cos φ| ≤ Real.pi / ((N : ℝ) * h) := by
    calc |a * Real.cos φ| = |a| * |Real.cos φ| := abs_mul _ _
      _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) (abs_nonneg _)
      _ ≤ Real.pi / ((N : ℝ) * h) := by linarith
  have h3 : Real.pi / ((N : ℝ) * h) < 4 / ((N : ℝ) * h) :=
    div_lt_div_of_pos_right Real.pi_lt_four (mul_pos hN_pos hh)
  exact sq_pos_of_pos (by linarith [neg_abs_le (a * Real.cos φ)])
theorem scalarLaplacianSimpleEig_pos_of_brillouinZone (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h)
    {α : Fin 3 → ℝ} (hα_ne : α ≠ 0) (hα_bz : ∀ c : Fin 3, |α c| ≤ Real.pi / ((N : ℝ) * h))
    (p : Grid3D N) : 0 < scalarLaplacianSimpleEig N h α p := by
  by_cases hp : p = (0, 0, 0)
  · subst hp; rw [(scalarLaplacian_dOp_zero_mode_eig_eq_norm_sq N h α).1]
    obtain ⟨c, hc⟩ := Function.ne_iff.mp hα_ne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hc)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (α i)) (Finset.mem_univ c))
  · rw [scalarLaplacianSimpleEig_apply, Fin.sum_univ_three]; dsimp only
    by_cases hm0 : p.2.2 ≠ 0
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (bril_term_pos hh (hα_bz 0) hm0) (sq_nonneg _)) (sq_nonneg _)
    · by_cases hm1 : p.2.1 ≠ 0
      · exact add_pos_of_pos_of_nonneg
          (add_pos_of_nonneg_of_pos (sq_nonneg _) (bril_term_pos hh (hα_bz 1) hm1)) (sq_nonneg _)
      · have hm2 : p.1 ≠ 0 := fun h2 ↦ hp (Prod.ext h2
          (Prod.ext (not_ne_iff.mp hm1) (not_ne_iff.mp hm0)))
        exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _))
          (bril_term_pos hh (hα_bz 2) hm2)
theorem posDef_scalarLaplacian_dOp_of_brillouinZone (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h)
    {α : Fin 3 → ℝ} (hα_ne : α ≠ 0) (hα_bz : ∀ c : Fin 3, |α c| ≤ Real.pi / ((N : ℝ) * h)) :
    (scalarLaplacian (dOp (diffMat1D N) (avgMat1D N) h α)).PosDef := by
  have hd_pd : (Matrix.diagonal fun p ↦ (scalarLaplacianSimpleEig N h α p : ℂ)).PosDef :=
    Matrix.PosDef.diagonal fun p ↦
      RCLike.ofReal_pos.mpr (scalarLaplacianSimpleEig_pos_of_brillouinZone N hh hα_ne hα_bz p)
  have hinj : Function.Injective (fun v : Grid3D N → ℂ ↦ v ᵥ* fftMat3D N) := fun x y hxy ↦ by
    dsimp only at hxy; calc x = x ᵥ* (fftMat3D N * (fftMat3D N)ᴴ) := by simp
      _ = (x ᵥ* fftMat3D N) ᵥ* (fftMat3D N)ᴴ := (Matrix.vecMul_vecMul _ _ _).symm
      _ = (y ᵥ* fftMat3D N) ᵥ* (fftMat3D N)ᴴ := by rw [hxy]
      _ = y ᵥ* (fftMat3D N * (fftMat3D N)ᴴ) := Matrix.vecMul_vecMul _ _ _
      _ = y := by simp
  rw [(eq_fftMat3D_mul_of_conj (conjTranspose_fftMat3D_mul_scalarLaplacian_dOp N h α)).1]
  exact hd_pd.mul_mul_conjTranspose_same hinj
/-- On a simple cubic lattice with `0 < h`, `α ≠ 0`, and `∀ c, |α c| ≤ π / (N * h)`, `dim H = 0`.
-/
theorem finrank_harmonic_dOp_brillouinZone_eq_zero (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h)
    {α : Fin 3 → ℝ} (hα_ne : α ≠ 0) (hα_bz : ∀ c : Fin 3, |α c| ≤ Real.pi / ((N : ℝ) * h)) :
    let D := dOp (diffMat1D N) (avgMat1D N) h α
    LinearMap.ker (discreteDiv D)ᴴ.toEuclideanLin = ⊥ ∧
      Module.finrank ℂ ↥(LinearMap.ker (discreteCurl D)ᴴ.toEuclideanLin ⊓
        LinearMap.ker (discreteDiv D).toEuclideanLin) = 0 := by
  intro D; have hpd := posDef_scalarLaplacian_dOp_of_brillouinZone N hh hα_ne hα_bz
  have hker : LinearMap.ker (discreteDiv D)ᴴ.toEuclideanLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx; by_contra hne
    have hLx := (mem_ker_div_conjTranspose_iff_scalarLaplacian D x.ofLp).mp hx
    have hpos := hpd.dotProduct_mulVec_pos fun h0 ↦ hne (congrArg (WithLp.toLp 2) h0)
    rw [hLx, dotProduct_zero] at hpos; exact lt_irrefl (0 : ℂ) hpos
  have hcomm : ∀ i j, D i * (D j)ᴴ = (D j)ᴴ * D i := dOp_diffMat1D_mul_conjTranspose_comm N h α
  rw [finrank_ker_harmonic_eq_three_mul_finrank_ker_div_adjoint hcomm, hker, finrank_bot,
    mul_zero]; exact ⟨rfl, rfl⟩
theorem posDef_preconditioner_dOp_of_brillouinZone (N : ℕ) [NeZero N] {h γ : ℝ} (hh : 0 < h)
    (hγ : 0 < γ) {α : Fin 3 → ℝ} (hα_ne : α ≠ 0)
    (hα_bz : ∀ c : Fin 3, |α c| ≤ Real.pi / ((N : ℝ) * h)) :
    (preconditioner (dOp (diffMat1D N) (avgMat1D N) h α) γ).PosDef :=
  posDef_preconditioner_of_finrank_harmonic_eq_zero hγ
    (finrank_harmonic_dOp_brillouinZone_eq_zero N hh hα_ne hα_bz).2
theorem fftSolve3D_scalarLaplacian_dOp_spec (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h)
    {α : Fin 3 → ℝ} (hα_ne : α ≠ 0) (hα_bz : ∀ c : Fin 3, |α c| ≤ Real.pi / ((N : ℝ) * h)) :
    let D := dOp (diffMat1D N) (avgMat1D N) h α
    let d : Grid3D N → ℂ := fun p ↦ (scalarLaplacianSimpleEig N h α p : ℂ)
    (∀ b : Grid3D N → ℂ, scalarLaplacian D *ᵥ fftSolve3D N d b = b) ∧
      (∀ b u : VecGrid3D N → ℂ, preconditioner D 1 *ᵥ u = b ↔
        ∀ c : Fin 3, (fun p ↦ u (c, p)) = fftSolve3D N d (fun p ↦ b (c, p))) := by
  intro D d; have hdiag := conjTranspose_fftMat3D_mul_scalarLaplacian_dOp N h α
  have hd : ∀ p, d p ≠ 0 := fun p ↦ Complex.ofReal_ne_zero.mpr
    (scalarLaplacianSimpleEig_pos_of_brillouinZone N hh hα_ne hα_bz p).ne'
  exact ⟨fun b ↦ (fftSolve3D_spec N hdiag hd b b).1,
    fftSolve3D_preconditioner_one_spec N (dOp_diffMat1D_mul_conjTranspose_comm N h α) hdiag hd⟩
/-- Outside the first Brillouin zone, `dim H = 0` fails: at `N = 4, α = ![2 / h, 0, 0]`, mode
`(0, 0, 3)` lies in `ker (scalarLaplacian D)` and `3 ≤ dim H`. -/
theorem erratum_remark46_outside_brillouinZone_disproof {h : ℝ} (hh : 0 < h) :
    let α : Fin 3 → ℝ := ![2 / h, 0, 0]; let D := dOp (diffMat1D 4) (avgMat1D 4) h α
    α ≠ 0 ∧ scalarLaplacianSimpleEig 4 h α (0, 0, 3) = 0 ∧ ¬ (scalarLaplacian D).PosDef ∧
      3 ≤ Module.finrank ℂ ↥(LinearMap.ker (discreteCurl D)ᴴ.toEuclideanLin ⊓
        LinearMap.ker (discreteDiv D).toEuclideanLin) := by
  intro α D; have hα_ne : α ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [α, hh.ne'] at this
  have heig0 : scalarLaplacianSimpleEig 4 h α (0, 0, 3) = 0 := by
    rw [scalarLaplacianSimpleEig_apply, Fin.sum_univ_three]
    have hangle : Real.pi * ((3 : Fin 4).val : ℝ) / ((4 : ℕ) : ℝ) = Real.pi - Real.pi / 4 := by
      simp; ring
    dsimp only; rw [hangle, Real.sin_pi_sub, Real.sin_pi_div_four, Real.cos_pi_sub,
      Real.cos_pi_div_four]
    simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, Real.sin_zero, Real.cos_zero,
      α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]; ring
  set v : Grid3D 4 → ℂ := fftMat3D 4 *ᵥ Pi.single ((0, 0, 3) : Grid3D 4) (1 : ℂ)
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h1 : (fftMat3D 4)ᴴ *ᵥ v = Pi.single ((0, 0, 3) : Grid3D 4) (1 : ℂ) := by
      dsimp only [v]; rw [Matrix.mulVec_mulVec, conjTranspose_mul_fftMat3D, Matrix.one_mulVec]
    rw [hv0, Matrix.mulVec_zero] at h1; have h2 := congrFun h1.symm (0, 0, 3); simp at h2
  have hLv : scalarLaplacian D *ᵥ v = 0 := by
    simpa only [v, heig0, Complex.ofReal_zero, zero_smul] using mulVec_fftMat3D_single_of_conj
      (conjTranspose_fftMat3D_mul_scalarLaplacian_dOp 4 h α) (0, 0, 3)
  have hnot_pd : ¬ (scalarLaplacian D).PosDef := fun hpd ↦
    lt_irrefl (0 : ℂ) (by simpa [hLv] using hpd.dotProduct_mulVec_pos hv_ne)
  have hv_ker := (mem_ker_div_conjTranspose_iff_scalarLaplacian D v).mpr hLv
  have hker_pos : 1 ≤ Module.finrank ℂ ↥(LinearMap.ker (discreteDiv D)ᴴ.toEuclideanLin) :=
    Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      rw [Submodule.finrank_eq_zero.mp h0, Submodule.mem_bot] at hv_ker
      exact hv_ne (congrArg WithLp.ofLp hv_ker)
  have hcomm : ∀ i j, D i * (D j)ᴴ = (D j)ᴴ * D i := dOp_diffMat1D_mul_conjTranspose_comm 4 h α
  have hdim : 3 ≤ Module.finrank ℂ ↥(LinearMap.ker (discreteCurl D)ᴴ.toEuclideanLin ⊓
      LinearMap.ker (discreteDiv D).toEuclideanLin) := by
    rw [finrank_ker_harmonic_eq_three_mul_finrank_ker_div_adjoint hcomm]; omega
  exact ⟨hα_ne, heig0, hnot_pd, hdim⟩

/-- Practical penalty parameter `γ = 2 * max (1 / h) ‖α‖⁻²` (`\eqref{pnt_number}`). -/
noncomputable def safetyPenalty (h : ℝ) (α : Fin 3 → ℝ) : ℝ :=
  2 * max (1 / h) ((∑ i : Fin 3, α i ^ 2)⁻¹)
theorem safetyPenalty_def :
    safetyPenalty = fun h α ↦ 2 * max (1 / h) ((∑ i : Fin 3, α i ^ 2)⁻¹) := by rfl
@[simp, grind =] theorem safetyPenalty_apply (h : ℝ) (α : Fin 3 → ℝ) :
    safetyPenalty h α = 2 * max (1 / h) ((∑ i : Fin 3, α i ^ 2)⁻¹) := by rfl
theorem safetyPenalty_pos {h : ℝ} (hh : 0 < h) (α : Fin 3 → ℝ) : 0 < safetyPenalty h α := by
  rw [safetyPenalty_apply]; exact mul_pos two_pos (lt_max_of_lt_left (one_div_pos.mpr hh))
theorem two_div_le_safetyPenalty (h : ℝ) (α : Fin 3 → ℝ) : 2 / h ≤ safetyPenalty h α := by
  rw [safetyPenalty_apply, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) two_pos.le
theorem two_mul_inv_norm_sq_le_safetyPenalty (h : ℝ) (α : Fin 3 → ℝ) :
    2 * (∑ i : Fin 3, α i ^ 2)⁻¹ ≤ safetyPenalty h α := by
  rw [safetyPenalty_apply]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) two_pos.le
end BrillouinZoneRemark

end Papers.arxiv_2503_19379
