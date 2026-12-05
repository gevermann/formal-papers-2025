module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael F. Herbst, Bonan Sun, "Efficient
   Krylov Methods for Linear Response in Plane-Wave Electronic Structure Calculations",
   arXiv:2505.02319, https://arxiv.org/abs/2505.02319, DOI: https://doi.org/10.1137/25m1759033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02319.PlaneWaveDiscretization

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Discrete Kerker Preconditioning and Screened Plane-Wave Hartree Bounds

Formalizes the discrete charge-conserving Kerker preconditioner, its exact Fourier spectral
diagonalization, Hermitian positive definiteness and unit spectral norm, real-valued Euclidean
contraction properties (including the purely real two-point DFT realization), the plane-wave
Hartree Coulomb kernel, its `O(L²)` unpreconditioned norm bound and exact `O(ℓ²)` supercell
attainment, and uniform `4π / α²` Yukawa screening of the Kerker-preconditioned Hartree operator
for Michael F. Herbst and Bonan Sun, *Efficient Krylov methods for linear response in plane-wave
electronic structure calculations* (`arXiv:2505.02319`, DOI: `10.1137/25m1759033`), under standard
Lean axioms.

## Main declarations

- **Kerker multiplier, mean projector, and preconditioner**:
  `kerkerFourierMultiplier`, `kerkerFourierMultiplier_zero`, `kerkerFourierMultiplier_zero_left`,
  `kerkerFourierMultiplier_nonneg`, `kerkerFourierMultiplier_le_one`,
  `kerkerFourierMultiplier_pos`, `kerkerFourierMultiplier_lt_one`, `onesProj`,
  `isHermitian_onesProj`, `onesProj_mul_self`, `onesProj_mulVec`, `sum_onesProj_mulVec`,
  `sum_one_sub_onesProj_mulVec`, `onesProj_mulVec_ones`, `rawKerkerPrecond`,
  `rawKerkerPrecond_eq_inv_mul`, `isHermitian_rawKerkerPrecond`, `kerkerPrecond`,
  `kerkerPrecond_eq_inv_mul`, `sum_kerkerPrecond_mulVec`.
- **Fourier diagonalization, spectral properties, and real contraction**:
  `onesProj_eq_conjTranspose_diagonal_mul`, `onesProj_eq_inv_diagonal_mul`,
  `onesProj_mul_rawKerkerPrecond`, `rawKerkerPrecond_mul_onesProj`,
  `kerkerPrecond_eq_conjTranspose_diagonal_mul`, `kerkerPrecond_eq_inv_diagonal_mul`,
  `onesProj_eq_dftMatrix`, `onesProj_mul_rawKerkerPrecond_dftMatrix`,
  `rawKerkerPrecond_dftMatrix_mul_onesProj`, `kerkerPrecond_dftMatrix_eq_diagonal`,
  `rawKerkerPrecond_mulVec_ones`, `kerkerPrecond_mulVec_ones`, `isHermitian_kerkerPrecond`,
  `posDef_kerkerPrecond`, `spectrum_real_kerkerPrecond`, `isGreatest_spectrum_real_kerkerPrecond`,
  `eigenvalues_kerkerPrecond_mem_Ioc`, `l2_opNorm_kerkerPrecond`, `kerkerPrecond_properties`,
  `kerkerPrecond_dftMatrix_properties`, `norm_kerkerPrecond_toEuclideanLin_le`,
  `not_posDef_rawKerkerPrecond_of_zero`, `kerkerPrecond_posDef_and_not_rawKerkerPrecond_posDef`,
  `kerkerPrecond_kerkerFourierMultiplier_properties`, `l2_opNorm_map_ofReal`,
  `realKerkerPrecond_properties`, `dftMatrix_two_apply`, `imagPartMatrix_dftMatrix_two`,
  `imagPartMatrix_kerkerPrecond_dftMatrix_two`,
  `map_ofReal_realPartMatrix_kerkerPrecond_dftMatrix_two`,
  `realPartMatrix_kerkerPrecond_dftMatrix_two_properties`.
- **Plane-wave Hartree kernel, supercell `O(ℓ²)` growth, and uniform Kerker screening**:
  `hartreeFourierDiag`, `hartreeFourierDiag_of_eq_zero`, `hartreeFourierDiag_of_ne_zero`,
  `hartreeFourierDiag_nonneg`, `hartreeFourierMatrix`, `isHermitian_hartreeFourierMatrix`,
  `posSemidef_hartreeFourierMatrix`, `hartreeKernelMatrix`, `hartreeKernelMatrix_eq_inv_mul`,
  `isHermitian_hartreeKernelMatrix`, `posSemidef_hartreeKernelMatrix`,
  `l2_opNorm_hartreeKernelMatrix`, `l2_opNorm_mul_hartreeFourierMatrix_conjTranspose`,
  `l2_opNorm_mul_hartreeFourierMatrix_inv`, `hartreeFourierDiag_le`,
  `l2_opNorm_hartreeFourierMatrix_le`, `l2_opNorm_hartreeKernelMatrix_le`,
  `norm_hartreeKernelMatrix_toEuclideanLin_le`, `realHartreeKernel_norm_le`,
  `imagPartMatrix_hartreeKernelMatrix_dftMatrix_two`,
  `norm_realPartMatrix_hartreeKernelMatrix_dftMatrix_two_toEuclideanLin_le`,
  `hartreeKernelMatrix_supercell_quadratic_growth`, `hartreeKernelMatrix_mul_kerkerPrecond_eq`,
  `hartreeKernelMatrix_comm_kerkerPrecond`, `l2_opNorm_hartreeKernelMatrix_mul_kerkerPrecond_le`,
  `l2_opNorm_kerkerPrecond_mul_hartreeKernelMatrix_le`,
  `norm_hartreeKernelMatrix_mul_kerkerPrecond_toEuclideanLin_le`,
  `l2_opNorm_realHartree_mul_realKerker_le`.

## Source correspondence

- `maintext_arxiv.tex` (`arXiv:2505.02319`):
  - Section 3.3 (`sec:kerker`, `eq:precond_dyson`, `eq:kerker`, `lem:kerker_properties`,
    `eq:kerker_preconditioner_1`), lines 1168–1271: discrete Kerker Fourier multiplier
    `‖G‖² / (‖G‖² + α²)`, charge-conserving rank-one zero-mode modification `T`, exact spectral
    replacement of `D_{11}` by `1`, Hermitian positive definiteness, maximum eigenvalue `1`, unit
    spectral norm `‖T‖ = 1`, and Euclidean residual contraction `‖T u‖ ≤ ‖u‖`.
  - Section 3.4.3 (`sec:approx_kernel`, `eq:bound_k_naive`), lines 1433–1523, and
    `supplement_main_arxiv.tex`, Appendix C (`supp:approx_kernel`),
    lines 110–140: plane-wave Hartree Coulomb kernel `K_F` and `K_H`, naive `L² / π` spectral-norm
    bound, exact `ℓ² (L₀² / π)` quadratic supercell norm attainment on elongated cells, and uniform
    cell-size-independent `4π / α²` bound for the Kerker-screened Hartree operator `K_H T = T K_H`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_02319

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

/-! ### 1. Kerker Fourier Multiplier, Mean Projector, and Discrete Preconditioner -/

/-- Fourier-space Kerker multiplier `‖G‖² / (‖G‖² + α²)` for parameter `α` and wavevector `G`. -/
noncomputable def kerkerFourierMultiplier (α : ℝ) (G : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖G‖ ^ 2 / (‖G‖ ^ 2 + α ^ 2)
theorem kerkerFourierMultiplier_def (α : ℝ) (G : EuclideanSpace ℝ (Fin 3)) :
    kerkerFourierMultiplier α G = ‖G‖ ^ 2 / (‖G‖ ^ 2 + α ^ 2) := by rfl

/-- At `G = 0`, the Kerker Fourier multiplier vanishes. -/
@[simp, grind =] theorem kerkerFourierMultiplier_zero (α : ℝ) :
    kerkerFourierMultiplier α 0 = 0 := by rw [kerkerFourierMultiplier_def]; simp

/-- Without screening (`α = 0`), every nonzero wavevector `G ≠ 0` has Kerker multiplier `1`. -/
@[simp] theorem kerkerFourierMultiplier_zero_left {G : EuclideanSpace ℝ (Fin 3)} (hG : G ≠ 0) :
    kerkerFourierMultiplier 0 G = 1 := by
  have hpos : 0 < ‖G‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hG)
  rw [kerkerFourierMultiplier_def, zero_pow two_ne_zero, add_zero, div_self hpos.ne']

/-- The Kerker Fourier multiplier is nonnegative for all `α` and `G`. -/
theorem kerkerFourierMultiplier_nonneg (α : ℝ) (G : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ kerkerFourierMultiplier α G := by rw [kerkerFourierMultiplier_def]; positivity

/-- The Kerker Fourier multiplier never exceeds `1`. -/
theorem kerkerFourierMultiplier_le_one (α : ℝ) (G : EuclideanSpace ℝ (Fin 3)) :
    kerkerFourierMultiplier α G ≤ 1 := by
  rw [kerkerFourierMultiplier_def]
  rcases (add_nonneg (sq_nonneg ‖G‖) (sq_nonneg α)).eq_or_lt with hzero | hpos
  · rw [← hzero, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (le_add_of_nonneg_right (sq_nonneg α))

/-- For any nonzero reciprocal wavevector `G ≠ 0`, `kerkerFourierMultiplier α G > 0`. -/
theorem kerkerFourierMultiplier_pos (α : ℝ) {G : EuclideanSpace ℝ (Fin 3)} (hG : G ≠ 0) :
    0 < kerkerFourierMultiplier α G := by
  have hG2 : 0 < ‖G‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hG)
  rw [kerkerFourierMultiplier_def]; exact div_pos hG2 (add_pos_of_pos_of_nonneg hG2 (sq_nonneg α))

/-- Whenever `α ≠ 0`, `kerkerFourierMultiplier α G < 1` for all reciprocal wavevectors `G`. -/
theorem kerkerFourierMultiplier_lt_one {α : ℝ} (hα : α ≠ 0) (G : EuclideanSpace ℝ (Fin 3)) :
    kerkerFourierMultiplier α G < 1 := by
  have hden : 0 < ‖G‖ ^ 2 + α ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg ‖G‖) (sq_pos_of_ne_zero hα)
  rw [kerkerFourierMultiplier_def, div_lt_one hden]; linarith [sq_pos_of_ne_zero hα]

/-- Spatial-mean projector `(1 / Ng) 1_{Ng} 1_{Ng}ᵀ ∈ M_{Ng × Ng}(ℂ)` onto constant grid vectors. -/
noncomputable def onesProj (Ng : ℕ) : Matrix (Fin Ng) (Fin Ng) ℂ :=
  ((Ng : ℂ)⁻¹) • Matrix.of (fun _ _ : Fin Ng ↦ (1 : ℂ))
theorem onesProj_def (Ng : ℕ) :
    onesProj Ng = ((Ng : ℂ)⁻¹) • Matrix.of (fun _ _ : Fin Ng ↦ (1 : ℂ)) := by rfl
@[simp, grind =] theorem onesProj_apply (Ng : ℕ) (i j : Fin Ng) : onesProj Ng i j = (Ng : ℂ)⁻¹ := by
  rw [onesProj_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]

/-- The spatial-mean matrix `onesProj Ng` is Hermitian. -/
theorem isHermitian_onesProj (Ng : ℕ) : (onesProj Ng).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply]

/-- For `[NeZero Ng]`, `onesProj Ng` is idempotent (`onesProj Ng * onesProj Ng = onesProj Ng`). -/
theorem onesProj_mul_self (Ng : ℕ) [NeZero Ng] : onesProj Ng * onesProj Ng = onesProj Ng := by
  have hNg : (Ng : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Ng)
  ext i j; rw [Matrix.mul_apply, onesProj_apply]
  simp only [onesProj_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hNg, one_mul]

/-- Action of `onesProj Ng` replaces every coordinate by `(Ng : ℂ)⁻¹ * ∑ j, u j`. -/
theorem onesProj_mulVec (Ng : ℕ) (u : Fin Ng → ℂ) (i : Fin Ng) :
    (onesProj Ng *ᵥ u) i = (Ng : ℂ)⁻¹ * ∑ j : Fin Ng, u j := by
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum]

/-- For `[NeZero Ng]`, `onesProj Ng` preserves the coordinate sum of every grid vector. -/
theorem sum_onesProj_mulVec (Ng : ℕ) [NeZero Ng] (u : Fin Ng → ℂ) :
    ∑ i : Fin Ng, (onesProj Ng *ᵥ u) i = ∑ i : Fin Ng, u i := by
  have hNg : (Ng : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Ng)
  simp_rw [onesProj_mulVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hNg, one_mul]

/-- For `[NeZero Ng]`, `(1 - onesProj Ng)` maps every grid vector to a zero-sum vector. -/
theorem sum_one_sub_onesProj_mulVec (Ng : ℕ) [NeZero Ng] (u : Fin Ng → ℂ) :
    ∑ i : Fin Ng, ((1 - onesProj Ng) *ᵥ u) i = 0 := by
  simp_rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec, Finset.sum_sub_distrib,
    sum_onesProj_mulVec, sub_self]

/-- For `[NeZero Ng]`, the all-ones vector `fun _ ↦ 1` is fixed by `onesProj Ng`. -/
@[simp] theorem onesProj_mulVec_ones (Ng : ℕ) [NeZero Ng] :
    onesProj Ng *ᵥ (fun _ : Fin Ng ↦ (1 : ℂ)) = fun _ ↦ 1 := by
  have hNg : (Ng : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Ng)
  ext i; rw [onesProj_mulVec]; simp [inv_mul_cancel₀ hNg]

private lemma inv_eq_conjTranspose_of_mem_unitaryGroup {Ng : ℕ}
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) : W⁻¹ = Wᴴ :=
  Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp hW)

/-- Unmodified Fourier-multiplier Kerker matrix `\widetilde{T} = Wᴴ * diag(d) * W`. -/
def rawKerkerPrecond {Ng : ℕ} (W : Matrix (Fin Ng) (Fin Ng) ℂ) (d : Fin Ng → ℝ) :
    Matrix (Fin Ng) (Fin Ng) ℂ := Wᴴ * Matrix.diagonal (fun i ↦ (d i : ℂ)) * W
theorem rawKerkerPrecond_def {Ng : ℕ} (W : Matrix (Fin Ng) (Fin Ng) ℂ) (d : Fin Ng → ℝ) :
    rawKerkerPrecond W d = Wᴴ * Matrix.diagonal (fun i ↦ (d i : ℂ)) * W := by rfl
@[simp, grind =] theorem rawKerkerPrecond_apply {Ng : ℕ} (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (d : Fin Ng → ℝ) (i j : Fin Ng) :
    rawKerkerPrecond W d i j = (Wᴴ * Matrix.diagonal (fun k ↦ (d k : ℂ)) * W) i j := by rfl

/-- When `W` is unitary, `rawKerkerPrecond W d = W⁻¹ * diag(d) * W`. -/
theorem rawKerkerPrecond_eq_inv_mul {Ng : ℕ}
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) (d : Fin Ng → ℝ) :
    rawKerkerPrecond W d = W⁻¹ * Matrix.diagonal (fun i ↦ (d i : ℂ)) * W := by
  rw [rawKerkerPrecond_def, inv_eq_conjTranspose_of_mem_unitaryGroup hW]

/-- Because `d` is real-valued, `rawKerkerPrecond W d` is Hermitian for every `W` and `d`. -/
theorem isHermitian_rawKerkerPrecond {Ng : ℕ} (W : Matrix (Fin Ng) (Fin Ng) ℂ) (d : Fin Ng → ℝ) :
    (rawKerkerPrecond W d).IsHermitian := by
  rw [rawKerkerPrecond_def]; refine Matrix.isHermitian_conjTranspose_mul_mul W ?_
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]; congr 1; ext i; simp

/-- Charge-conserving discrete Kerker preconditioner `(1 - onesProj Ng) * rawKerkerPrecond W d +
onesProj Ng`. -/
noncomputable def kerkerPrecond {Ng : ℕ} (W : Matrix (Fin Ng) (Fin Ng) ℂ) (d : Fin Ng → ℝ) :
    Matrix (Fin Ng) (Fin Ng) ℂ := (1 - onesProj Ng) * rawKerkerPrecond W d + onesProj Ng
theorem kerkerPrecond_def {Ng : ℕ} (W : Matrix (Fin Ng) (Fin Ng) ℂ) (d : Fin Ng → ℝ) :
    kerkerPrecond W d = (1 - onesProj Ng) * rawKerkerPrecond W d + onesProj Ng := by rfl
@[simp, grind =] theorem kerkerPrecond_apply {Ng : ℕ} (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (d : Fin Ng → ℝ) (i j : Fin Ng) :
    kerkerPrecond W d i j =
      ((1 - onesProj Ng) * rawKerkerPrecond W d) i j + onesProj Ng i j := by rfl

/-- Unitary `W⁻¹` form `(1 - onesProj Ng) * (W⁻¹ * diag(d) * W) + onesProj Ng`. -/
theorem kerkerPrecond_eq_inv_mul {Ng : ℕ}
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) (d : Fin Ng → ℝ) :
    kerkerPrecond W d =
      (1 - onesProj Ng) * (W⁻¹ * Matrix.diagonal (fun i ↦ (d i : ℂ)) * W) + onesProj Ng := by
  rw [kerkerPrecond_def, rawKerkerPrecond_eq_inv_mul hW]

/-- Total charge conservation: for `[NeZero Ng]`, `kerkerPrecond W d` preserves coordinate sums. -/
theorem sum_kerkerPrecond_mulVec {Ng : ℕ} [NeZero Ng]
    (W : Matrix (Fin Ng) (Fin Ng) ℂ) (d : Fin Ng → ℝ) (u : Fin Ng → ℂ) :
    ∑ i : Fin Ng, (kerkerPrecond W d *ᵥ u) i = ∑ i : Fin Ng, u i := by
  simp_rw [kerkerPrecond_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply,
    Finset.sum_add_distrib, sum_one_sub_onesProj_mulVec, zero_add, sum_onesProj_mulVec]

/-! ### 2. Fourier Diagonalization, Spectral Theory, and Real Contraction -/

private lemma inv_sqrt_mul_self (Ng : ℕ) :
    (Real.sqrt Ng : ℂ)⁻¹ * (Real.sqrt Ng : ℂ)⁻¹ = (Ng : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg Ng),
    Complex.ofReal_natCast]

private lemma norm_toEuclideanLin_le_mul_norm {Ng : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin Ng) (Fin Ng) 𝕜) (v : EuclideanSpace 𝕜 (Fin Ng)) :
    ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.le_opNorm _ v

/-- If row `0` of `W` is constant `(√Ng)⁻¹` (`[NeZero Ng]`), `onesProj Ng = Wᴴ * diag(e₀) * W`. -/
theorem onesProj_eq_conjTranspose_diagonal_mul {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) :
    onesProj Ng =
      Wᴴ * Matrix.diagonal (fun i : Fin Ng ↦ if i = 0 then (1 : ℂ) else 0) * W := by
  ext i j; rw [onesProj_apply, Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_mul, hW0 i, hW0 j, inv_sqrt_mul_self]
  · intro k _ hk; simp [Matrix.diagonal_mul, hk]
  · exact fun h0 ↦ absurd (Finset.mem_univ (0 : Fin Ng)) h0

/-- Unitary `W⁻¹` form `onesProj Ng = W⁻¹ * diag(e₀) * W` of the zero-mode projector identity. -/
theorem onesProj_eq_inv_diagonal_mul {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) :
    onesProj Ng =
      W⁻¹ * Matrix.diagonal (fun i : Fin Ng ↦ if i = 0 then (1 : ℂ) else 0) * W := by
  rw [inv_eq_conjTranspose_of_mem_unitaryGroup hW, onesProj_eq_conjTranspose_diagonal_mul hW0]

/-- Left zero-mode absorption `onesProj Ng * rawKerkerPrecond W d = (d 0 : ℂ) • onesProj Ng`. -/
theorem onesProj_mul_rawKerkerPrecond {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) (d : Fin Ng → ℝ) :
    onesProj Ng * rawKerkerPrecond W d = (d 0 : ℂ) • onesProj Ng := by
  have hWW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  have hdiag : Matrix.diagonal (fun i : Fin Ng ↦ if i = 0 then (1 : ℂ) else 0) *
      Matrix.diagonal (fun i : Fin Ng ↦ (d i : ℂ)) =
      (d 0 : ℂ) • Matrix.diagonal (fun i : Fin Ng ↦ if i = 0 then (1 : ℂ) else 0) := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]; congr 1; ext i
    by_cases hi : i = 0 <;> simp [hi]
  calc
    onesProj Ng * rawKerkerPrecond W d
      = (Wᴴ * Matrix.diagonal (fun i : Fin Ng ↦ if i = 0 then (1 : ℂ) else 0) * W) *
          (Wᴴ * Matrix.diagonal (fun i ↦ (d i : ℂ)) * W) := by
          rw [onesProj_eq_conjTranspose_diagonal_mul hW0, rawKerkerPrecond_def]
    _ = Wᴴ * (Matrix.diagonal (fun i : Fin Ng ↦ if i = 0 then (1 : ℂ) else 0) *
          ((W * Wᴴ) * Matrix.diagonal (fun i ↦ (d i : ℂ)))) * W := by simp only [Matrix.mul_assoc]
    _ = (d 0 : ℂ) • (Wᴴ * Matrix.diagonal (fun i : Fin Ng ↦ if i = 0 then (1 : ℂ) else 0) * W) := by
          rw [hWW, Matrix.one_mul, hdiag, Matrix.mul_smul, Matrix.smul_mul]
    _ = (d 0 : ℂ) • onesProj Ng := by rw [← onesProj_eq_conjTranspose_diagonal_mul hW0]

/-- Right zero-mode absorption `rawKerkerPrecond W d * onesProj Ng = (d 0 : ℂ) • onesProj Ng`. -/
theorem rawKerkerPrecond_mul_onesProj {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) (d : Fin Ng → ℝ) :
    rawKerkerPrecond W d * onesProj Ng = (d 0 : ℂ) • onesProj Ng := by
  have h := congr_arg Matrix.conjTranspose (onesProj_mul_rawKerkerPrecond hW hW0 d)
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, (isHermitian_rawKerkerPrecond W d).eq,
    (isHermitian_onesProj Ng).eq, RCLike.star_def, Complex.conj_ofReal] at h

/-- Exact spectral diagonalization of `kerkerPrecond W d`: the mean correction replaces `d 0` by `1`
while leaving all `i ≠ 0` Fourier multipliers unchanged. -/
theorem kerkerPrecond_eq_conjTranspose_diagonal_mul {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) (d : Fin Ng → ℝ) :
    kerkerPrecond W d =
      Wᴴ * Matrix.diagonal (fun i : Fin Ng ↦ ((if i = 0 then 1 else d i : ℝ) : ℂ)) * W := by
  have hdiag : Matrix.diagonal (fun i : Fin Ng ↦ (d i : ℂ)) +
      ((1 : ℂ) - (d 0 : ℂ)) • Matrix.diagonal (fun i : Fin Ng ↦ if i = 0 then (1 : ℂ) else 0) =
      Matrix.diagonal (fun i : Fin Ng ↦ ((if i = 0 then 1 else d i : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hi : i = 0 <;> simp [hi]
    · simp [Matrix.diagonal_apply_ne _ hij]
  calc
    kerkerPrecond W d
      = rawKerkerPrecond W d - onesProj Ng * rawKerkerPrecond W d + onesProj Ng := by
          rw [kerkerPrecond_def, Matrix.sub_mul, Matrix.one_mul]
    _ = rawKerkerPrecond W d + ((1 : ℂ) - (d 0 : ℂ)) • onesProj Ng := by
          rw [onesProj_mul_rawKerkerPrecond hW hW0 d, sub_smul, one_smul]; abel
    _ = Wᴴ * (Matrix.diagonal (fun i : Fin Ng ↦ (d i : ℂ)) + ((1 : ℂ) - (d 0 : ℂ)) •
          Matrix.diagonal (fun i : Fin Ng ↦ if i = 0 then (1 : ℂ) else 0)) * W := by
          rw [rawKerkerPrecond_def, onesProj_eq_conjTranspose_diagonal_mul hW0,
            ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
    _ = Wᴴ * Matrix.diagonal (fun i : Fin Ng ↦ ((if i = 0 then 1 else d i : ℝ) : ℂ)) * W := by
          rw [hdiag]

/-- Unitary `W⁻¹` form of the exact spectral diagonalization of `kerkerPrecond W d`. -/
theorem kerkerPrecond_eq_inv_diagonal_mul {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) (d : Fin Ng → ℝ) :
    kerkerPrecond W d =
      W⁻¹ * Matrix.diagonal (fun i : Fin Ng ↦ ((if i = 0 then 1 else d i : ℝ) : ℂ)) * W := by
  rw [inv_eq_conjTranspose_of_mem_unitaryGroup hW,
    kerkerPrecond_eq_conjTranspose_diagonal_mul hW hW0]

private lemma dftMatrix_zero_left {Ng : ℕ} [NeZero Ng] (j : Fin Ng) :
    Matrix.dftMatrix Ng 0 j = (Real.sqrt Ng : ℂ)⁻¹ := by simp [Matrix.dftMatrix_apply]

/-- Specialization of the zero-mode projector identity to `Matrix.dftMatrix Ng`. -/
theorem onesProj_eq_dftMatrix (Ng : ℕ) [NeZero Ng] :
    onesProj Ng = (Matrix.dftMatrix Ng)ᴴ *
      Matrix.diagonal (fun i : Fin Ng ↦ if i = 0 then (1 : ℂ) else 0) * Matrix.dftMatrix Ng :=
  onesProj_eq_conjTranspose_diagonal_mul dftMatrix_zero_left

/-- Left zero-mode absorption specialized to `Matrix.dftMatrix Ng`. -/
theorem onesProj_mul_rawKerkerPrecond_dftMatrix (Ng : ℕ) [NeZero Ng] (d : Fin Ng → ℝ) :
    onesProj Ng * rawKerkerPrecond (Matrix.dftMatrix Ng) d = (d 0 : ℂ) • onesProj Ng :=
  onesProj_mul_rawKerkerPrecond (Matrix.dftMatrix_mem_unitaryGroup Ng) dftMatrix_zero_left d

/-- Right zero-mode absorption specialized to `Matrix.dftMatrix Ng`. -/
theorem rawKerkerPrecond_dftMatrix_mul_onesProj (Ng : ℕ) [NeZero Ng] (d : Fin Ng → ℝ) :
    rawKerkerPrecond (Matrix.dftMatrix Ng) d * onesProj Ng = (d 0 : ℂ) • onesProj Ng :=
  rawKerkerPrecond_mul_onesProj (Matrix.dftMatrix_mem_unitaryGroup Ng) dftMatrix_zero_left d

/-- Exact Fourier diagonalization of `kerkerPrecond` specialized to `Matrix.dftMatrix Ng`. -/
theorem kerkerPrecond_dftMatrix_eq_diagonal (Ng : ℕ) [NeZero Ng] (d : Fin Ng → ℝ) :
    kerkerPrecond (Matrix.dftMatrix Ng) d = (Matrix.dftMatrix Ng)ᴴ *
      Matrix.diagonal (fun i : Fin Ng ↦ ((if i = 0 then 1 else d i : ℝ) : ℂ)) *
      Matrix.dftMatrix Ng :=
  kerkerPrecond_eq_conjTranspose_diagonal_mul (Matrix.dftMatrix_mem_unitaryGroup Ng)
    dftMatrix_zero_left d

/-- `fun _ ↦ 1` is an eigenvector of `rawKerkerPrecond W d` with eigenvalue `d 0`. -/
theorem rawKerkerPrecond_mulVec_ones {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) (d : Fin Ng → ℝ) :
    rawKerkerPrecond W d *ᵥ (fun _ : Fin Ng ↦ (1 : ℂ)) = (d 0 : ℂ) • (fun _ ↦ 1) := by
  calc
    rawKerkerPrecond W d *ᵥ (fun _ : Fin Ng ↦ (1 : ℂ))
      = (rawKerkerPrecond W d * onesProj Ng) *ᵥ (fun _ : Fin Ng ↦ (1 : ℂ)) := by
          rw [← Matrix.mulVec_mulVec, onesProj_mulVec_ones]
    _ = (d 0 : ℂ) • (fun _ ↦ 1) := by
          rw [rawKerkerPrecond_mul_onesProj hW hW0 d, Matrix.smul_mulVec, onesProj_mulVec_ones]

/-- `fun _ ↦ 1` is a unit-eigenvalue eigenvector of `kerkerPrecond W d`. -/
theorem kerkerPrecond_mulVec_ones {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) (d : Fin Ng → ℝ) :
    kerkerPrecond W d *ᵥ (fun _ : Fin Ng ↦ (1 : ℂ)) = fun _ ↦ 1 := by
  rw [kerkerPrecond_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    rawKerkerPrecond_mulVec_ones hW hW0 d, Matrix.mulVec_smul, Matrix.sub_mulVec,
    Matrix.one_mulVec, onesProj_mulVec_ones, sub_self, smul_zero, zero_add]

/-- For unitary `W` with zero-mode row `(√Ng)⁻¹`, `kerkerPrecond W d` is Hermitian. -/
theorem isHermitian_kerkerPrecond {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) (d : Fin Ng → ℝ) :
    (kerkerPrecond W d).IsHermitian := by
  rw [kerkerPrecond_eq_conjTranspose_diagonal_mul hW hW0 d]
  refine Matrix.isHermitian_conjTranspose_mul_mul W ?_
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]; congr 1; ext i; simp

/-- Whenever `∀ i ≠ 0, 0 < d i`, `kerkerPrecond W d` is Hermitian positive definite. -/
theorem posDef_kerkerPrecond {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) {d : Fin Ng → ℝ}
    (hd_pos : ∀ i : Fin Ng, i ≠ 0 → 0 < d i) :
    (kerkerPrecond W d).PosDef := by
  rw [kerkerPrecond_eq_conjTranspose_diagonal_mul hW hW0 d]
  have hdiag : (Matrix.diagonal (fun i : Fin Ng ↦ ((if i = 0 then 1 else d i : ℝ) : ℂ))).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by by_cases hi : i = 0 <;> simp [hi, hd_pos]
  exact hdiag.conjTranspose_mul_mul_same
    (Matrix.IsUnitaryCols.of_mem_unitaryGroup hW).mulVec_injective

private lemma l2_opNorm_conjTranspose_unitary_mul {Ng : ℕ}
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (M : Matrix (Fin Ng) (Fin Ng) ℂ) : ‖Wᴴ * M * W‖ = ‖M‖ := by
  let U : Matrix.unitaryGroup (Fin Ng) ℂ := ⟨W, hW⟩
  change ‖(star (U : Matrix (Fin Ng) (Fin Ng) ℂ)) * M * (U : Matrix (Fin Ng) (Fin Ng) ℂ)‖ = ‖M‖
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

private lemma spectrum_real_conjTranspose_unitary_mul {Ng : ℕ}
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (M : Matrix (Fin Ng) (Fin Ng) ℂ) : spectrum ℝ (Wᴴ * M * W) = spectrum ℝ M := by
  let U : Matrix.unitaryGroup (Fin Ng) ℂ := ⟨W, hW⟩
  let φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin Ng) (Fin Ng) ℂ) (star U)
  have heq : Wᴴ * M * W = φ M := by
    simp [φ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U]
  rw [heq]; exact AlgEquiv.spectrum_eq φ.toAlgEquiv M

/-- Exact real spectrum of `kerkerPrecond W d`: the range of `i ↦ if i = 0 then 1 else d i`. -/
theorem spectrum_real_kerkerPrecond {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) (d : Fin Ng → ℝ) :
    spectrum ℝ (kerkerPrecond W d) =
      Set.range (fun i : Fin Ng ↦ if i = 0 then (1 : ℝ) else d i) := by
  rw [kerkerPrecond_eq_conjTranspose_diagonal_mul hW hW0 d,
    spectrum_real_conjTranspose_unitary_mul hW]
  ext x; rw [← spectrum.algebraMap_mem_iff ℂ]; simp [Complex.ofReal_inj]

/-- When `∀ i ≠ 0, d i ≤ 1`, `1` is the greatest element of `spectrum ℝ (kerkerPrecond W d)`. -/
theorem isGreatest_spectrum_real_kerkerPrecond {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) {d : Fin Ng → ℝ}
    (hd_le : ∀ i : Fin Ng, i ≠ 0 → d i ≤ 1) :
    IsGreatest (spectrum ℝ (kerkerPrecond W d)) 1 := by
  rw [spectrum_real_kerkerPrecond hW hW0 d]
  refine ⟨⟨0, by simp⟩, fun _ ⟨i, hxi⟩ ↦ ?_⟩
  subst hxi; by_cases hi : i = 0 <;> simp [hi, hd_le]

/-- When `d i ∈ (0, 1]` for `i ≠ 0`, every eigenvalue of `kerkerPrecond W d` lies in `(0, 1]`. -/
theorem eigenvalues_kerkerPrecond_mem_Ioc {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) {d : Fin Ng → ℝ}
    (hd_pos : ∀ i : Fin Ng, i ≠ 0 → 0 < d i) (hd_le : ∀ i : Fin Ng, i ≠ 0 → d i ≤ 1)
    (k : Fin Ng) :
    (isHermitian_kerkerPrecond hW hW0 d).eigenvalues k ∈ Set.Ioc 0 1 :=
  ⟨(posDef_kerkerPrecond hW hW0 hd_pos).eigenvalues_pos k,
    (isGreatest_spectrum_real_kerkerPrecond hW hW0 hd_le).2
      ((isHermitian_kerkerPrecond hW hW0 d).eigenvalues_mem_spectrum_real k)⟩

/-- Exact Euclidean operator norm `‖kerkerPrecond W d‖ = 1` whenever `0 ≤ d i ≤ 1` for `i ≠ 0`. -/
theorem l2_opNorm_kerkerPrecond {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) {d : Fin Ng → ℝ}
    (hd_nonneg : ∀ i : Fin Ng, i ≠ 0 → 0 ≤ d i) (hd_le : ∀ i : Fin Ng, i ≠ 0 → d i ≤ 1) :
    ‖kerkerPrecond W d‖ = 1 := by
  let f : Fin Ng → ℂ := fun i ↦ ((if i = 0 then 1 else d i : ℝ) : ℂ)
  rw [kerkerPrecond_eq_conjTranspose_diagonal_mul hW hW0 d,
    l2_opNorm_conjTranspose_unitary_mul hW, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
  · by_cases hi : i = 0
    · subst hi; simp
    · simp only [hi, ↓reduceIte, Complex.norm_real]
      rw [Real.norm_of_nonneg (hd_nonneg i hi)]; exact hd_le i hi
  · simpa [f] using norm_le_pi_norm f (0 : Fin Ng)

/-- Combined spectral and norm theorem for the discrete Kerker preconditioner: for unitary `W`
with zero-mode row `(√Ng)⁻¹` and `d i ∈ (0, 1]` on nonzero modes, `kerkerPrecond W d` is Hermitian
positive definite, fixes `fun _ ↦ 1`, has maximum eigenvalue `1`, and satisfies `‖T‖ = 1`. -/
theorem kerkerPrecond_properties {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) {d : Fin Ng → ℝ}
    (hd_pos : ∀ i : Fin Ng, i ≠ 0 → 0 < d i) (hd_le : ∀ i : Fin Ng, i ≠ 0 → d i ≤ 1) :
    (kerkerPrecond W d).IsHermitian ∧ (kerkerPrecond W d).PosDef ∧
      kerkerPrecond W d *ᵥ (fun _ : Fin Ng ↦ (1 : ℂ)) = (fun _ ↦ 1) ∧
      IsGreatest (spectrum ℝ (kerkerPrecond W d)) 1 ∧ ‖kerkerPrecond W d‖ = 1 :=
  ⟨isHermitian_kerkerPrecond hW hW0 d, posDef_kerkerPrecond hW hW0 hd_pos,
    kerkerPrecond_mulVec_ones hW hW0 d, isGreatest_spectrum_real_kerkerPrecond hW hW0 hd_le,
    l2_opNorm_kerkerPrecond hW hW0 (fun i hi ↦ (hd_pos i hi).le) hd_le⟩

/-- Specialization of `kerkerPrecond_properties` to `W = Matrix.dftMatrix Ng`. -/
theorem kerkerPrecond_dftMatrix_properties (Ng : ℕ) [NeZero Ng] {d : Fin Ng → ℝ}
    (hd_pos : ∀ i : Fin Ng, i ≠ 0 → 0 < d i) (hd_le : ∀ i : Fin Ng, i ≠ 0 → d i ≤ 1) :
    (kerkerPrecond (Matrix.dftMatrix Ng) d).IsHermitian ∧
      (kerkerPrecond (Matrix.dftMatrix Ng) d).PosDef ∧
      kerkerPrecond (Matrix.dftMatrix Ng) d *ᵥ (fun _ : Fin Ng ↦ (1 : ℂ)) = (fun _ ↦ 1) ∧
      IsGreatest (spectrum ℝ (kerkerPrecond (Matrix.dftMatrix Ng) d)) 1 ∧
      ‖kerkerPrecond (Matrix.dftMatrix Ng) d‖ = 1 :=
  kerkerPrecond_properties (Matrix.dftMatrix_mem_unitaryGroup Ng) dftMatrix_zero_left hd_pos hd_le

/-- Euclidean contraction: when `0 ≤ d i ≤ 1` for `i ≠ 0`, `‖(kerkerPrecond W d) u‖ ≤ ‖u‖`. -/
theorem norm_kerkerPrecond_toEuclideanLin_le {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) {d : Fin Ng → ℝ}
    (hd_nonneg : ∀ i : Fin Ng, i ≠ 0 → 0 ≤ d i) (hd_le : ∀ i : Fin Ng, i ≠ 0 → d i ≤ 1)
    (u : EuclideanSpace ℂ (Fin Ng)) :
    ‖(kerkerPrecond W d).toEuclideanLin u‖ ≤ ‖u‖ := by
  refine (norm_toEuclideanLin_le_mul_norm (kerkerPrecond W d) u).trans_eq ?_
  rw [l2_opNorm_kerkerPrecond hW hW0 hd_nonneg hd_le, one_mul]

/-- Non-tautology separation: when `d 0 = 0`, `rawKerkerPrecond W d` annihilates `fun _ ↦ 1` and
therefore is not positive definite. -/
theorem not_posDef_rawKerkerPrecond_of_zero {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) {d : Fin Ng → ℝ} (hd0 : d 0 = 0) :
    ¬ (rawKerkerPrecond W d).PosDef := fun hpd ↦ by
  have hkill : rawKerkerPrecond W d *ᵥ (fun _ : Fin Ng ↦ (1 : ℂ)) = 0 := by
    rw [rawKerkerPrecond_mulVec_ones hW hW0 d, hd0, Complex.ofReal_zero, zero_smul]
  exact one_ne_zero (congr_fun (hpd.mulVec_injective (hkill.trans (Matrix.mulVec_zero _).symm)) 0)

/-- When `d 0 = 0` and `0 < d i` for `i ≠ 0`, `kerkerPrecond W d` is positive definite whereas
`rawKerkerPrecond W d` is not. -/
theorem kerkerPrecond_posDef_and_not_rawKerkerPrecond_posDef {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) {d : Fin Ng → ℝ}
    (hd0 : d 0 = 0) (hd_pos : ∀ i : Fin Ng, i ≠ 0 → 0 < d i) :
    (kerkerPrecond W d).PosDef ∧ ¬ (rawKerkerPrecond W d).PosDef :=
  ⟨posDef_kerkerPrecond hW hW0 hd_pos, not_posDef_rawKerkerPrecond_of_zero hW hW0 hd0⟩

/-- Reciprocal-lattice instantiation of the Kerker preconditioner properties on
`d i = kerkerFourierMultiplier α (recipGridVec B (gridIdx i))`. -/
theorem kerkerPrecond_kerkerFourierMultiplier_properties {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹)
    {A B : Matrix (Fin 3) (Fin 3) ℝ} (hAB : IsReciprocalLatticePair A B)
    {α : ℝ} (hα : α ≠ 0) {gridIdx : Fin Ng → (Fin 3 → ℤ)}
    (hgrid : ∀ i : Fin Ng, i ≠ 0 → gridIdx i ≠ 0) :
    let d : Fin Ng → ℝ := fun i ↦ kerkerFourierMultiplier α (recipGridVec B (gridIdx i))
    (∀ i : Fin Ng, i ≠ 0 → d i ∈ Set.Ioo 0 1) ∧
      (kerkerPrecond W d).IsHermitian ∧ (kerkerPrecond W d).PosDef ∧
      kerkerPrecond W d *ᵥ (fun _ : Fin Ng ↦ (1 : ℂ)) = (fun _ ↦ 1) ∧
      IsGreatest (spectrum ℝ (kerkerPrecond W d)) 1 ∧ ‖kerkerPrecond W d‖ = 1 := by
  intro d
  have hIoo : ∀ i : Fin Ng, i ≠ 0 → d i ∈ Set.Ioo 0 1 := fun i hi ↦
    ⟨kerkerFourierMultiplier_pos α
        ((hAB.recipGridVec_eq_zero_iff (gridIdx i)).not.mpr (hgrid i hi)),
      kerkerFourierMultiplier_lt_one hα (recipGridVec B (gridIdx i))⟩
  exact ⟨hIoo, kerkerPrecond_properties hW hW0 (fun i hi ↦ (hIoo i hi).1)
    (fun i hi ↦ (hIoo i hi).2.le)⟩

/-- Embedding a real matrix into `ℂ` preserves its Euclidean `ℓ²` operator norm. -/
theorem l2_opNorm_map_ofReal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : ‖M.map Complex.ofReal‖ = ‖M‖ := by
  let TR := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap M
  let TC := (Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap (M.map Complex.ofReal)
  change ‖TC‖ = ‖TR‖
  refine le_antisymm (TC.opNorm_le_bound (norm_nonneg TR) fun z ↦ ?_)
    (TR.opNorm_le_bound (norm_nonneg TC) fun u ↦ ?_)
  · let x : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ (z j).re
    let y : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ (z j).im
    have hz_norm : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖z‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, x, y, Real.norm_eq_abs, sq_abs,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hTC_coord (i : m) : (TC z) i = ((TR x i : ℝ) : ℂ) + ((TR y i : ℝ) : ℂ) * Complex.I := by
      simp only [TC, TR, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum,
        Complex.ofReal_mul, x, y]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, ← mul_add, Complex.re_add_im]
    have hTC_norm : ‖TC z‖ ^ 2 = ‖TR x‖ ^ 2 + ‖TR y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hTC_coord i, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, sq, sq]
    have hx_le : ‖TR x‖ ^ 2 ≤ ‖TR‖ ^ 2 * ‖x‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (TR.le_opNorm x) 2
    have hy_le : ‖TR y‖ ^ 2 ≤ ‖TR‖ ^ 2 * ‖y‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (TR.le_opNorm y) 2
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg TR) (norm_nonneg z))).mp ?_
    calc ‖TC z‖ ^ 2 = ‖TR x‖ ^ 2 + ‖TR y‖ ^ 2 := hTC_norm
      _ ≤ ‖TR‖ ^ 2 * ‖x‖ ^ 2 + ‖TR‖ ^ 2 * ‖y‖ ^ 2 := add_le_add hx_le hy_le
      _ = (‖TR‖ * ‖z‖) ^ 2 := by rw [← mul_add, hz_norm, mul_pow]
  · let uC : EuclideanSpace ℂ n := WithLp.toLp 2 fun j ↦ (u j : ℂ)
    have huC : ‖uC‖ = ‖u‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simp [EuclideanSpace.norm_sq_eq, uC])
    have hTR_eq : ‖TC uC‖ = ‖TR u‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp only [EuclideanSpace.norm_sq_eq, TC, TR, LinearEquiv.trans_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.map_apply, uC]
      exact Finset.sum_congr rfl fun i _ ↦ by norm_cast
    exact hTR_eq.symm.trans_le ((TC.le_opNorm uC).trans_eq (by rw [huC]))

private lemma norm_toEuclideanLin_le_of_l2_opNorm_le_one {Ng : ℕ}
    {T_real : Matrix (Fin Ng) (Fin Ng) ℝ} (hT : ‖T_real‖ ≤ 1) (u : EuclideanSpace ℝ (Fin Ng)) :
    ‖T_real.toEuclideanLin u‖ ≤ ‖u‖ :=
  (norm_toEuclideanLin_le_mul_norm T_real u).trans
    ((mul_le_mul_of_nonneg_right hT (norm_nonneg u)).trans_eq (one_mul _))

/-- Real-space Kerker bridge: if `T_real.map Complex.ofReal = kerkerPrecond W d` (`d i ∈ (0, 1]`
for `i ≠ 0`), then `T_real` is symmetric positive definite over `ℝ`, conserves real total charge,
has `‖T_real‖ = 1`, and contracts real Euclidean vectors. -/
theorem realKerkerPrecond_properties {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹) {d : Fin Ng → ℝ}
    (hd_pos : ∀ i : Fin Ng, i ≠ 0 → 0 < d i) (hd_le : ∀ i : Fin Ng, i ≠ 0 → d i ≤ 1)
    {T_real : Matrix (Fin Ng) (Fin Ng) ℝ}
    (hT_map : T_real.map Complex.ofReal = kerkerPrecond W d) :
    T_real.PosDef ∧ (∀ u : Fin Ng → ℝ, ∑ i : Fin Ng, (T_real *ᵥ u) i = ∑ i : Fin Ng, u i) ∧
      ‖T_real‖ = 1 ∧ (∀ u : EuclideanSpace ℝ (Fin Ng), ‖T_real.toEuclideanLin u‖ ≤ ‖u‖) := by
  have hC := kerkerPrecond_properties hW hW0 hd_pos hd_le
  have hSymm : T_real.IsHermitian := by
    ext i j
    have hij : ((kerkerPrecond W d)ᴴ i j).re = (kerkerPrecond W d i j).re := by rw [hC.1.eq]
    rw [← hT_map] at hij; simpa [Matrix.conjTranspose_apply] using hij
  have hPosDef : T_real.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun x hx ↦ ?_
    let xC : Fin Ng → ℂ := fun i ↦ (x i : ℂ)
    have hxC : xC ≠ 0 := fun h0 ↦ hx (funext fun i ↦ Complex.ofReal_eq_zero.mp (congr_fun h0 i))
    have hdot : ((star x ⬝ᵥ (T_real *ᵥ x) : ℝ) : ℂ) = star xC ⬝ᵥ (kerkerPrecond W d *ᵥ xC) := by
      rw [← hT_map]; simp [dotProduct, Matrix.mulVec, xC]
    have hposC : (0 : ℂ) < ((star x ⬝ᵥ (T_real *ᵥ x) : ℝ) : ℂ) := by
      rw [hdot]; exact hC.2.1.dotProduct_mulVec_pos hxC
    exact Complex.zero_lt_real.mp hposC
  have hSum : ∀ u : Fin Ng → ℝ, ∑ i : Fin Ng, (T_real *ᵥ u) i = ∑ i : Fin Ng, u i := fun u ↦ by
    have hsumC := sum_kerkerPrecond_mulVec W d (fun i ↦ (u i : ℂ))
    rw [← hT_map] at hsumC
    exact Complex.ofReal_injective (by simpa [Matrix.mulVec, dotProduct] using hsumC)
  have hNorm : ‖T_real‖ = 1 := by rw [← l2_opNorm_map_ofReal, hT_map, hC.2.2.2.2]
  exact ⟨hPosDef, hSum, hNorm, norm_toEuclideanLin_le_of_l2_opNorm_le_one hNorm.le⟩

/-- Explicit entry formula for `Matrix.dftMatrix 2`: `(√2)⁻¹` except `-(√2)⁻¹` at `(1, 1)`. -/
theorem dftMatrix_two_apply (i j : Fin 2) :
    Matrix.dftMatrix 2 i j =
      if i = 1 ∧ j = 1 then -((Real.sqrt 2 : ℂ)⁻¹) else (Real.sqrt 2 : ℂ)⁻¹ := by
  fin_cases i <;> fin_cases j
  · simp
  · simp
  · simp
  · change Matrix.dftMatrix 2 1 1 =
      if (1 : Fin 2) = 1 ∧ (1 : Fin 2) = 1 then -((Real.sqrt 2 : ℂ)⁻¹) else (Real.sqrt 2 : ℂ)⁻¹
    rw [Matrix.dftMatrix_apply]
    have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((1 : Fin 2) : ℂ) *
        ((1 : Fin 2) : ℂ) / ((2 : ℕ) : ℂ)) = -1 := by
      rw [show -2 * (Real.pi : ℂ) * Complex.I * ((1 : Fin 2) : ℂ) * ((1 : Fin 2) : ℂ) /
          ((2 : ℕ) : ℂ) = -((Real.pi : ℂ) * Complex.I) by norm_num; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hexp]; simp

/-- The `2 × 2` unitary DFT matrix `Matrix.dftMatrix 2` has identically zero imaginary part. -/
@[simp] theorem imagPartMatrix_dftMatrix_two : imagPartMatrix (Matrix.dftMatrix 2) = 0 := by
  ext i j; rw [imagPartMatrix_apply, dftMatrix_two_apply]; split_ifs <;> simp

private lemma map_ofReal_realPartMatrix_of_imagPart_eq_zero {m n : Type*}
    {M : Matrix m n ℂ} (hM : imagPartMatrix M = 0) : (realPartMatrix M).map Complex.ofReal = M := by
  ext i j
  have hij : (M i j).im = 0 := by simpa [imagPartMatrix_apply] using congr_fun (congr_fun hM i) j
  exact Complex.ext (by simp [realPartMatrix_apply]) (by simp [hij])

private lemma imagPartMatrix_conjTranspose_mul_diagonal_mul_dftMatrix_two (f : Fin 2 → ℝ) :
    imagPartMatrix ((Matrix.dftMatrix 2)ᴴ * Matrix.diagonal (fun i : Fin 2 ↦ (f i : ℂ)) *
      Matrix.dftMatrix 2) = 0 := by
  let W_R := realPartMatrix (Matrix.dftMatrix 2)
  have hW : W_R.map Complex.ofReal = Matrix.dftMatrix 2 :=
    map_ofReal_realPartMatrix_of_imagPart_eq_zero imagPartMatrix_dftMatrix_two
  have hreal : (W_Rᵀ * Matrix.diagonal f * W_R).map Complex.ofReal =
      (Matrix.dftMatrix 2)ᴴ * Matrix.diagonal (fun i : Fin 2 ↦ (f i : ℂ)) * Matrix.dftMatrix 2 := by
    rw [← hW]; ext i j; simp [Matrix.mul_apply, Matrix.diagonal_apply, apply_ite]
  rw [← hreal]; ext i j; simp [imagPartMatrix_apply]

/-- On a `2`-point Fourier grid, `kerkerPrecond (Matrix.dftMatrix 2) d` is purely real. -/
@[simp] theorem imagPartMatrix_kerkerPrecond_dftMatrix_two (d : Fin 2 → ℝ) :
    imagPartMatrix (kerkerPrecond (Matrix.dftMatrix 2) d) = 0 := by
  rw [kerkerPrecond_dftMatrix_eq_diagonal 2 d]
  exact imagPartMatrix_conjTranspose_mul_diagonal_mul_dftMatrix_two _

/-- Complexifying `realPartMatrix (kerkerPrecond (Matrix.dftMatrix 2) d)` recovers
`kerkerPrecond (Matrix.dftMatrix 2) d` identically. -/
theorem map_ofReal_realPartMatrix_kerkerPrecond_dftMatrix_two (d : Fin 2 → ℝ) :
    (realPartMatrix (kerkerPrecond (Matrix.dftMatrix 2) d)).map Complex.ofReal =
      kerkerPrecond (Matrix.dftMatrix 2) d :=
  map_ofReal_realPartMatrix_of_imagPart_eq_zero (imagPartMatrix_kerkerPrecond_dftMatrix_two d)

/-- Concrete `Fin 2` real-valued Kerker witness: for `0 < d 1 ≤ 1`,
`realPartMatrix (kerkerPrecond (Matrix.dftMatrix 2) d)` is symmetric positive definite over `ℝ`,
conserves real total charge, has unit Euclidean norm, and contracts all real vectors. -/
theorem realPartMatrix_kerkerPrecond_dftMatrix_two_properties {d : Fin 2 → ℝ}
    (hd1_pos : 0 < d 1) (hd1_le : d 1 ≤ 1) :
    let T_real := realPartMatrix (kerkerPrecond (Matrix.dftMatrix 2) d)
    T_real.map Complex.ofReal = kerkerPrecond (Matrix.dftMatrix 2) d ∧
      T_real.PosDef ∧ (∀ u : Fin 2 → ℝ, ∑ i : Fin 2, (T_real *ᵥ u) i = ∑ i : Fin 2, u i) ∧
      ‖T_real‖ = 1 ∧ (∀ u : EuclideanSpace ℝ (Fin 2), ‖T_real.toEuclideanLin u‖ ≤ ‖u‖) := by
  have hd_pos : ∀ i : Fin 2, i ≠ 0 → 0 < d i := fun i hi ↦ by
    obtain rfl : i = 1 := Fin.ext (by omega)
    exact hd1_pos
  have hd_le : ∀ i : Fin 2, i ≠ 0 → d i ≤ 1 := fun i hi ↦ by
    obtain rfl : i = 1 := Fin.ext (by omega)
    exact hd1_le
  exact ⟨map_ofReal_realPartMatrix_kerkerPrecond_dftMatrix_two d,
    realKerkerPrecond_properties (Matrix.dftMatrix_mem_unitaryGroup 2) dftMatrix_zero_left
      hd_pos hd_le (map_ofReal_realPartMatrix_kerkerPrecond_dftMatrix_two d)⟩

/-! ### 3. Plane-Wave Hartree Kernel, Supercell `O(ℓ²)` Growth, and Uniform Kerker Screening -/

/-- Diagonal entries `(K_F)_{G, G}` of the plane-wave Hartree Coulomb kernel: `0` at `gridIdx i = 0`
and `4π / ‖G_i‖²` at nonzero integer Miller indices. -/
noncomputable def hartreeFourierDiag {Ng : ℕ} (B : Matrix (Fin 3) (Fin 3) ℝ)
    (gridIdx : Fin Ng → (Fin 3 → ℤ)) (i : Fin Ng) : ℝ :=
  if gridIdx i = 0 then 0 else 4 * Real.pi / ‖recipGridVec B (gridIdx i)‖ ^ 2
theorem hartreeFourierDiag_def {Ng : ℕ} (B : Matrix (Fin 3) (Fin 3) ℝ)
    (gridIdx : Fin Ng → (Fin 3 → ℤ)) (i : Fin Ng) :
    hartreeFourierDiag B gridIdx i =
      if gridIdx i = 0 then 0 else 4 * Real.pi / ‖recipGridVec B (gridIdx i)‖ ^ 2 := by rfl

/-- At `gridIdx i = 0`, the Fourier Hartree entry vanishes due to background neutralization. -/
@[simp, grind =] theorem hartreeFourierDiag_of_eq_zero {Ng : ℕ} (B : Matrix (Fin 3) (Fin 3) ℝ)
    {gridIdx : Fin Ng → (Fin 3 → ℤ)} {i : Fin Ng} (hi : gridIdx i = 0) :
    hartreeFourierDiag B gridIdx i = 0 := by simp [hartreeFourierDiag_def, hi]

/-- At `gridIdx i ≠ 0`, `hartreeFourierDiag B gridIdx i = 4π / ‖recipGridVec B (gridIdx i)‖²`. -/
theorem hartreeFourierDiag_of_ne_zero {Ng : ℕ} (B : Matrix (Fin 3) (Fin 3) ℝ)
    {gridIdx : Fin Ng → (Fin 3 → ℤ)} {i : Fin Ng} (hi : gridIdx i ≠ 0) :
    hartreeFourierDiag B gridIdx i = 4 * Real.pi / ‖recipGridVec B (gridIdx i)‖ ^ 2 := by
  simp [hartreeFourierDiag_def, hi]

/-- Every Fourier Hartree diagonal entry is nonnegative. -/
theorem hartreeFourierDiag_nonneg {Ng : ℕ} (B : Matrix (Fin 3) (Fin 3) ℝ)
    (gridIdx : Fin Ng → (Fin 3 → ℤ)) (i : Fin Ng) : 0 ≤ hartreeFourierDiag B gridIdx i := by
  rw [hartreeFourierDiag_def]; split_ifs <;> positivity

/-- Diagonal Fourier-space Hartree Coulomb matrix `K_F ∈ M_{Ng × Ng}(ℂ)`. -/
noncomputable def hartreeFourierMatrix {Ng : ℕ} (B : Matrix (Fin 3) (Fin 3) ℝ)
    (gridIdx : Fin Ng → (Fin 3 → ℤ)) : Matrix (Fin Ng) (Fin Ng) ℂ :=
  Matrix.diagonal fun i ↦ (hartreeFourierDiag B gridIdx i : ℂ)
theorem hartreeFourierMatrix_def {Ng : ℕ} (B : Matrix (Fin 3) (Fin 3) ℝ)
    (gridIdx : Fin Ng → (Fin 3 → ℤ)) :
    hartreeFourierMatrix B gridIdx =
      Matrix.diagonal fun i ↦ (hartreeFourierDiag B gridIdx i : ℂ) := by rfl
@[simp, grind =] theorem hartreeFourierMatrix_apply_same {Ng : ℕ} (B : Matrix (Fin 3) (Fin 3) ℝ)
    (gridIdx : Fin Ng → (Fin 3 → ℤ)) (i : Fin Ng) :
    hartreeFourierMatrix B gridIdx i i = (hartreeFourierDiag B gridIdx i : ℂ) := by
  rw [hartreeFourierMatrix_def, Matrix.diagonal_apply_eq]
theorem hartreeFourierMatrix_apply_ne {Ng : ℕ} (B : Matrix (Fin 3) (Fin 3) ℝ)
    (gridIdx : Fin Ng → (Fin 3 → ℤ)) {i j : Fin Ng} (hij : i ≠ j) :
    hartreeFourierMatrix B gridIdx i j = 0 := by
  rw [hartreeFourierMatrix_def, Matrix.diagonal_apply_ne _ hij]

/-- `hartreeFourierMatrix B gridIdx` is Hermitian. -/
theorem isHermitian_hartreeFourierMatrix {Ng : ℕ} (B : Matrix (Fin 3) (Fin 3) ℝ)
    (gridIdx : Fin Ng → (Fin 3 → ℤ)) : (hartreeFourierMatrix B gridIdx).IsHermitian := by
  rw [hartreeFourierMatrix_def, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1; ext i; simp

/-- `hartreeFourierMatrix B gridIdx` is Hermitian positive semidefinite. -/
theorem posSemidef_hartreeFourierMatrix {Ng : ℕ} (B : Matrix (Fin 3) (Fin 3) ℝ)
    (gridIdx : Fin Ng → (Fin 3 → ℤ)) : (hartreeFourierMatrix B gridIdx).PosSemidef := by
  rw [hartreeFourierMatrix_def]
  exact Matrix.PosSemidef.diagonal fun i ↦
    Complex.zero_le_real.mpr (hartreeFourierDiag_nonneg B gridIdx i)

/-- Real-space plane-wave Hartree Coulomb kernel matrix `K_H = Wᴴ * K_F * W ∈ M_{Ng × Ng}(ℂ)`. -/
noncomputable def hartreeKernelMatrix {Ng : ℕ} (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (gridIdx : Fin Ng → (Fin 3 → ℤ)) : Matrix (Fin Ng) (Fin Ng) ℂ :=
  Wᴴ * hartreeFourierMatrix B gridIdx * W
theorem hartreeKernelMatrix_def {Ng : ℕ} (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (gridIdx : Fin Ng → (Fin 3 → ℤ)) :
    hartreeKernelMatrix W B gridIdx = Wᴴ * hartreeFourierMatrix B gridIdx * W := by rfl
@[simp, grind =] theorem hartreeKernelMatrix_apply {Ng : ℕ} (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (gridIdx : Fin Ng → (Fin 3 → ℤ)) (i j : Fin Ng) :
    hartreeKernelMatrix W B gridIdx i j = (Wᴴ * hartreeFourierMatrix B gridIdx * W) i j := by rfl

/-- Unitary `W⁻¹` form `W⁻¹ * hartreeFourierMatrix B gridIdx * W` of `hartreeKernelMatrix`. -/
theorem hartreeKernelMatrix_eq_inv_mul {Ng : ℕ}
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (gridIdx : Fin Ng → (Fin 3 → ℤ)) :
    hartreeKernelMatrix W B gridIdx = W⁻¹ * hartreeFourierMatrix B gridIdx * W := by
  rw [hartreeKernelMatrix_def, inv_eq_conjTranspose_of_mem_unitaryGroup hW]

/-- `hartreeKernelMatrix W B gridIdx` is Hermitian for every `W`, `B`, and `gridIdx`. -/
theorem isHermitian_hartreeKernelMatrix {Ng : ℕ} (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (gridIdx : Fin Ng → (Fin 3 → ℤ)) :
    (hartreeKernelMatrix W B gridIdx).IsHermitian := by
  rw [hartreeKernelMatrix_def]
  exact Matrix.isHermitian_conjTranspose_mul_mul W (isHermitian_hartreeFourierMatrix B gridIdx)

/-- `hartreeKernelMatrix W B gridIdx` is positive semidefinite for every `W`, `B`, and `gridIdx`. -/
theorem posSemidef_hartreeKernelMatrix {Ng : ℕ} (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (gridIdx : Fin Ng → (Fin 3 → ℤ)) :
    (hartreeKernelMatrix W B gridIdx).PosSemidef := by
  rw [hartreeKernelMatrix_def]
  exact (posSemidef_hartreeFourierMatrix B gridIdx).conjTranspose_mul_mul_same W

/-- Unitary invariance `‖hartreeKernelMatrix W B gridIdx‖ = ‖hartreeFourierMatrix B gridIdx‖`. -/
theorem l2_opNorm_hartreeKernelMatrix {Ng : ℕ}
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (gridIdx : Fin Ng → (Fin 3 → ℤ)) :
    ‖hartreeKernelMatrix W B gridIdx‖ = ‖hartreeFourierMatrix B gridIdx‖ := by
  rw [hartreeKernelMatrix_def, l2_opNorm_conjTranspose_unitary_mul hW]

/-- Opposite unitary conjugation `W * K_F * Wᴴ` has the same Euclidean operator norm as
`hartreeKernelMatrix W B gridIdx`. -/
theorem l2_opNorm_mul_hartreeFourierMatrix_conjTranspose {Ng : ℕ}
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (gridIdx : Fin Ng → (Fin 3 → ℤ)) :
    ‖W * hartreeFourierMatrix B gridIdx * Wᴴ‖ = ‖hartreeKernelMatrix W B gridIdx‖ := by
  let U : Matrix.unitaryGroup (Fin Ng) ℂ := ⟨W, hW⟩
  rw [l2_opNorm_hartreeKernelMatrix hW]
  change ‖(U : Matrix (Fin Ng) (Fin Ng) ℂ) * hartreeFourierMatrix B gridIdx *
    (star (U : Matrix (Fin Ng) (Fin Ng) ℂ))‖ = ‖hartreeFourierMatrix B gridIdx‖
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

/-- Opposite inverse conjugation `W * K_F * W⁻¹` has the same Euclidean operator norm as
`hartreeKernelMatrix W B gridIdx`. -/
theorem l2_opNorm_mul_hartreeFourierMatrix_inv {Ng : ℕ}
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (gridIdx : Fin Ng → (Fin 3 → ℤ)) :
    ‖W * hartreeFourierMatrix B gridIdx * W⁻¹‖ = ‖hartreeKernelMatrix W B gridIdx‖ := by
  rw [inv_eq_conjTranspose_of_mem_unitaryGroup hW,
    l2_opNorm_mul_hartreeFourierMatrix_conjTranspose hW]

/-- Entrywise Fourier Hartree bound: if `(A, B)` is a reciprocal lattice pair and every Bravais
column of `A` has norm at most `L > 0`, then `hartreeFourierDiag B gridIdx i ≤ L² / π`. -/
theorem hartreeFourierDiag_le {Ng : ℕ} {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hAB : IsReciprocalLatticePair A B) {L : ℝ} (hL : 0 < L)
    (hcol : ∀ k : Fin 3, ‖WithLp.toLp 2 (fun r ↦ A r k)‖ ≤ L)
    (gridIdx : Fin Ng → (Fin 3 → ℤ)) (i : Fin Ng) :
    hartreeFourierDiag B gridIdx i ≤ L ^ 2 / Real.pi := by
  by_cases hz : gridIdx i = 0
  · rw [hartreeFourierDiag_of_eq_zero B hz]; exact div_nonneg (sq_nonneg L) Real.pi_pos.le
  · rw [hartreeFourierDiag_of_ne_zero B hz]
    have hpos : 0 < 2 * Real.pi / L := div_pos (mul_pos two_pos Real.pi_pos) hL
    have hsq : (2 * Real.pi / L) ^ 2 ≤ ‖recipGridVec B (gridIdx i)‖ ^ 2 :=
      pow_le_pow_left₀ hpos.le (hAB.two_pi_div_le_norm_recipGridVec hL hcol hz) 2
    refine (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hpos) hsq).trans_eq ?_
    field_simp [hL.ne', Real.pi_ne_zero]; ring

/-- Spectral norm bound `‖K_F‖ ≤ L² / π` for the diagonal Fourier Hartree matrix. -/
theorem l2_opNorm_hartreeFourierMatrix_le {Ng : ℕ} {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hAB : IsReciprocalLatticePair A B) {L : ℝ} (hL : 0 < L)
    (hcol : ∀ k : Fin 3, ‖WithLp.toLp 2 (fun r ↦ A r k)‖ ≤ L)
    (gridIdx : Fin Ng → (Fin 3 → ℤ)) : ‖hartreeFourierMatrix B gridIdx‖ ≤ L ^ 2 / Real.pi := by
  rw [hartreeFourierMatrix_def, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (sq_nonneg L) Real.pi_pos.le)).mpr fun i ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (hartreeFourierDiag_nonneg B gridIdx i)]
  exact hartreeFourierDiag_le hAB hL hcol gridIdx i

/-- Unpreconditioned Hartree spectral norm bound `‖K_H‖ ≤ L² / π` for unitary `W`. -/
theorem l2_opNorm_hartreeKernelMatrix_le {Ng : ℕ} {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hAB : IsReciprocalLatticePair A B) {L : ℝ} (hL : 0 < L)
    (hcol : ∀ k : Fin 3, ‖WithLp.toLp 2 (fun r ↦ A r k)‖ ≤ L)
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (gridIdx : Fin Ng → (Fin 3 → ℤ)) : ‖hartreeKernelMatrix W B gridIdx‖ ≤ L ^ 2 / Real.pi := by
  rw [l2_opNorm_hartreeKernelMatrix hW]; exact l2_opNorm_hartreeFourierMatrix_le hAB hL hcol gridIdx

/-- Naive Hartree kernel-vector bound `‖K_H v‖ ≤ (L² / π) ‖v‖` (`eq:bound_k_naive`). -/
theorem norm_hartreeKernelMatrix_toEuclideanLin_le {Ng : ℕ} {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hAB : IsReciprocalLatticePair A B) {L : ℝ} (hL : 0 < L)
    (hcol : ∀ k : Fin 3, ‖WithLp.toLp 2 (fun r ↦ A r k)‖ ≤ L)
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (gridIdx : Fin Ng → (Fin 3 → ℤ)) (v : EuclideanSpace ℂ (Fin Ng)) :
    ‖(hartreeKernelMatrix W B gridIdx).toEuclideanLin v‖ ≤ (L ^ 2 / Real.pi) * ‖v‖ :=
  (norm_toEuclideanLin_le_mul_norm _ v).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_hartreeKernelMatrix_le hAB hL hcol hW gridIdx)
      (norm_nonneg v))

/-- Real-space counterpart of `eq:bound_k_naive` for any real matrix `K_real` complexifying to
`hartreeKernelMatrix W B gridIdx`. -/
theorem realHartreeKernel_norm_le {Ng : ℕ} {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hAB : IsReciprocalLatticePair A B) {L : ℝ} (hL : 0 < L)
    (hcol : ∀ k : Fin 3, ‖WithLp.toLp 2 (fun r ↦ A r k)‖ ≤ L)
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    {gridIdx : Fin Ng → (Fin 3 → ℤ)} {K_real : Matrix (Fin Ng) (Fin Ng) ℝ}
    (hK_map : K_real.map Complex.ofReal = hartreeKernelMatrix W B gridIdx) :
    ‖K_real‖ ≤ L ^ 2 / Real.pi ∧
      ∀ v : EuclideanSpace ℝ (Fin Ng), ‖K_real.toEuclideanLin v‖ ≤ (L ^ 2 / Real.pi) * ‖v‖ := by
  have hnorm : ‖K_real‖ ≤ L ^ 2 / Real.pi := by
    rw [← l2_opNorm_map_ofReal, hK_map]
    exact l2_opNorm_hartreeKernelMatrix_le hAB hL hcol hW gridIdx
  exact ⟨hnorm, fun v ↦ (norm_toEuclideanLin_le_mul_norm K_real v).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v))⟩

/-- On a `2`-point grid with `Matrix.dftMatrix 2`, `hartreeKernelMatrix` has zero imaginary part. -/
@[simp] theorem imagPartMatrix_hartreeKernelMatrix_dftMatrix_two (B : Matrix (Fin 3) (Fin 3) ℝ)
    (gridIdx : Fin 2 → (Fin 3 → ℤ)) :
    imagPartMatrix (hartreeKernelMatrix (Matrix.dftMatrix 2) B gridIdx) = 0 := by
  rw [hartreeKernelMatrix_def, hartreeFourierMatrix_def]
  exact imagPartMatrix_conjTranspose_mul_diagonal_mul_dftMatrix_two _

/-- Real `Fin 2` instantiation of `eq:bound_k_naive` on `Matrix.dftMatrix 2`. -/
theorem norm_realPartMatrix_hartreeKernelMatrix_dftMatrix_two_toEuclideanLin_le
    {A B : Matrix (Fin 3) (Fin 3) ℝ} (hAB : IsReciprocalLatticePair A B)
    {L : ℝ} (hL : 0 < L) (hcol : ∀ k : Fin 3, ‖WithLp.toLp 2 (fun r ↦ A r k)‖ ≤ L)
    (gridIdx : Fin 2 → (Fin 3 → ℤ)) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(realPartMatrix (hartreeKernelMatrix (Matrix.dftMatrix 2) B gridIdx)).toEuclideanLin v‖ ≤
      (L ^ 2 / Real.pi) * ‖v‖ :=
  (realHartreeKernel_norm_le hAB hL hcol (Matrix.dftMatrix_mem_unitaryGroup 2)
    (map_ofReal_realPartMatrix_of_imagPart_eq_zero
      (imagPartMatrix_hartreeKernelMatrix_dftMatrix_two B gridIdx))).2 v

/-- Quadratic `O(ℓ²)` supercell growth of the unpreconditioned Hartree kernel: on an elongated
orthorhombic supercell `A_ℓ = diag(ℓ L₀, L₂, L₃)` (`1 ≤ ℓ`, `0 < L₂ ≤ L₀`, `0 < L₃ ≤ L₀`) whose
Fourier grid contains `![1, 0, 0]`, `‖hartreeKernelMatrix W B_ℓ gridIdx‖ = ℓ² * (L₀² / π)` and
a unit vector `v` attains `‖(hartreeKernelMatrix W B_ℓ gridIdx).toEuclideanLin v‖ = ℓ² * (L₀² / π)`.
-/
theorem hartreeKernelMatrix_supercell_quadratic_growth {Ng : ℕ}
    {ℓ L₀ L₂ L₃ : ℝ} (hℓ : 1 ≤ ℓ) (hL₀ : 0 < L₀)
    (hL₂ : 0 < L₂) (hL₂_le : L₂ ≤ L₀) (hL₃ : 0 < L₃) (hL₃_le : L₃ ≤ L₀)
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    {gridIdx : Fin Ng → (Fin 3 → ℤ)} (hmem : ∃ i₀ : Fin Ng, gridIdx i₀ = ![1, 0, 0]) :
    let A_ℓ := Matrix.diagonal ![ℓ * L₀, L₂, L₃]
    let B_ℓ := Matrix.diagonal ![2 * Real.pi / (ℓ * L₀), 2 * Real.pi / L₂, 2 * Real.pi / L₃]
    IsReciprocalLatticePair A_ℓ B_ℓ ∧
      (∀ k : Fin 3, ‖WithLp.toLp 2 (fun r ↦ A_ℓ r k)‖ ≤ ℓ * L₀) ∧
      ‖hartreeKernelMatrix W B_ℓ gridIdx‖ = ℓ ^ 2 * (L₀ ^ 2 / Real.pi) ∧
      ∃ v : EuclideanSpace ℂ (Fin Ng),
        ‖v‖ = 1 ∧
        ‖(hartreeKernelMatrix W B_ℓ gridIdx).toEuclideanLin v‖ = ℓ ^ 2 * (L₀ ^ 2 / Real.pi) := by
  dsimp only
  obtain ⟨i₀, hi₀⟩ := hmem
  have : Nonempty (Fin Ng) := ⟨i₀⟩
  have hℓ_pos : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hL_pos : 0 < ℓ * L₀ := mul_pos hℓ_pos hL₀
  have hL₀_le : L₀ ≤ ℓ * L₀ := le_mul_of_one_le_left hL₀.le hℓ
  obtain ⟨hAB, hcol, hz_ne, hnorm_e0⟩ := norm_recipGridVec_orthogonal_attained hL_pos hL₂
    (hL₂_le.trans hL₀_le) hL₃ (hL₃_le.trans hL₀_le)
  set B_ℓ := Matrix.diagonal ![2 * Real.pi / (ℓ * L₀), 2 * Real.pi / L₂, 2 * Real.pi / L₃]
  have hgi₀_ne : gridIdx i₀ ≠ 0 := by rw [hi₀]; exact hz_ne
  have hdiag_i₀ : hartreeFourierDiag B_ℓ gridIdx i₀ = ℓ ^ 2 * (L₀ ^ 2 / Real.pi) := by
    rw [hartreeFourierDiag_of_ne_zero B_ℓ hgi₀_ne, hi₀, hnorm_e0]
    field_simp [hℓ_pos.ne', hL₀.ne', Real.pi_ne_zero]; ring
  have hUpper : ‖hartreeKernelMatrix W B_ℓ gridIdx‖ ≤ ℓ ^ 2 * (L₀ ^ 2 / Real.pi) :=
    (l2_opNorm_hartreeKernelMatrix_le hAB hL_pos hcol hW gridIdx).trans_eq (by ring)
  have hLower : ℓ ^ 2 * (L₀ ^ 2 / Real.pi) ≤ ‖hartreeKernelMatrix W B_ℓ gridIdx‖ := by
    rw [l2_opNorm_hartreeKernelMatrix hW, hartreeFourierMatrix_def, Matrix.l2_opNorm_diagonal]
    calc ℓ ^ 2 * (L₀ ^ 2 / Real.pi)
      _ = ‖(hartreeFourierDiag B_ℓ gridIdx i₀ : ℂ)‖ := by
          rw [Complex.norm_real, hdiag_i₀, Real.norm_of_nonneg (by positivity)]
      _ ≤ ‖fun i ↦ (hartreeFourierDiag B_ℓ gridIdx i : ℂ)‖ :=
          norm_le_pi_norm (fun i ↦ (hartreeFourierDiag B_ℓ gridIdx i : ℂ)) i₀
  have hNormEq : ‖hartreeKernelMatrix W B_ℓ gridIdx‖ = ℓ ^ 2 * (L₀ ^ 2 / Real.pi) :=
    le_antisymm hUpper hLower
  obtain ⟨v, hv_unit, -, hv_att⟩ :=
    Matrix.exists_unit_eigenvector_conjTranspose_mul_self (hartreeKernelMatrix W B_ℓ gridIdx)
  exact ⟨hAB, hcol, hNormEq, v, hv_unit, hv_att.trans hNormEq⟩

/-- Exact Yukawa Fourier diagonalization of the Kerker-screened Hartree operator `K_H * T`. -/
theorem hartreeKernelMatrix_mul_kerkerPrecond_eq {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (gridIdx : Fin Ng → (Fin 3 → ℤ)) (d : Fin Ng → ℝ) :
    hartreeKernelMatrix W B gridIdx * kerkerPrecond W d =
      Wᴴ * Matrix.diagonal (fun i : Fin Ng ↦
        ((hartreeFourierDiag B gridIdx i * (if i = 0 then 1 else d i) : ℝ) : ℂ)) * W := by
  have hWW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  rw [hartreeKernelMatrix_def, kerkerPrecond_eq_conjTranspose_diagonal_mul hW hW0 d,
    hartreeFourierMatrix_def]
  calc
    (Wᴴ * Matrix.diagonal (fun i ↦ (hartreeFourierDiag B gridIdx i : ℂ)) * W) *
        (Wᴴ * Matrix.diagonal (fun i ↦ ((if i = 0 then 1 else d i : ℝ) : ℂ)) * W)
      = Wᴴ * (Matrix.diagonal (fun i ↦ (hartreeFourierDiag B gridIdx i : ℂ)) *
          ((W * Wᴴ) * Matrix.diagonal (fun i ↦ ((if i = 0 then 1 else d i : ℝ) : ℂ)))) * W := by
          simp only [Matrix.mul_assoc]
    _ = Wᴴ * Matrix.diagonal (fun i : Fin Ng ↦
          ((hartreeFourierDiag B gridIdx i * (if i = 0 then 1 else d i) : ℝ) : ℂ)) * W := by
          rw [hWW, Matrix.one_mul, Matrix.diagonal_mul_diagonal]; simp only [Complex.ofReal_mul]

/-- The real-space Hartree kernel and the discrete Kerker preconditioner commute. -/
theorem hartreeKernelMatrix_comm_kerkerPrecond {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (gridIdx : Fin Ng → (Fin 3 → ℤ)) (d : Fin Ng → ℝ) :
    hartreeKernelMatrix W B gridIdx * kerkerPrecond W d =
      kerkerPrecond W d * hartreeKernelMatrix W B gridIdx := by
  have hHerm : (Wᴴ * Matrix.diagonal (fun i : Fin Ng ↦
      ((hartreeFourierDiag B gridIdx i * (if i = 0 then 1 else d i) : ℝ) : ℂ)) * W).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_mul W <| by
      rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]; congr 1; ext i; simp
  calc
    hartreeKernelMatrix W B gridIdx * kerkerPrecond W d
      = Wᴴ * Matrix.diagonal (fun i : Fin Ng ↦
          ((hartreeFourierDiag B gridIdx i * (if i = 0 then 1 else d i) : ℝ) : ℂ)) * W :=
          hartreeKernelMatrix_mul_kerkerPrecond_eq hW hW0 B gridIdx d
    _ = (hartreeKernelMatrix W B gridIdx * kerkerPrecond W d)ᴴ := by
          rw [hartreeKernelMatrix_mul_kerkerPrecond_eq hW hW0 B gridIdx d, hHerm.eq]
    _ = kerkerPrecond W d * hartreeKernelMatrix W B gridIdx := by
          rw [Matrix.conjTranspose_mul, (isHermitian_kerkerPrecond hW hW0 d).eq,
            (isHermitian_hartreeKernelMatrix W B gridIdx).eq]

/-- Uniform Kerker screening of the Hartree Coulomb singularity: when `α ≠ 0` and `gridIdx 0 = 0`,
`‖hartreeKernelMatrix W B gridIdx * kerkerPrecond W d‖ ≤ 4π / α²` uniformly in `B` and supercell
length. -/
theorem l2_opNorm_hartreeKernelMatrix_mul_kerkerPrecond_le {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹)
    (B : Matrix (Fin 3) (Fin 3) ℝ) {α : ℝ} (hα : α ≠ 0)
    {gridIdx : Fin Ng → (Fin 3 → ℤ)} (hgrid0 : gridIdx 0 = 0) :
    let d : Fin Ng → ℝ := fun i ↦ kerkerFourierMultiplier α (recipGridVec B (gridIdx i))
    ‖hartreeKernelMatrix W B gridIdx * kerkerPrecond W d‖ ≤ 4 * Real.pi / α ^ 2 := by
  intro d
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  rw [hartreeKernelMatrix_mul_kerkerPrecond_eq hW hW0 B gridIdx d,
    l2_opNorm_conjTranspose_unitary_mul hW, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (by positivity) hα2.le)).mpr fun i ↦ ?_
  rw [Complex.norm_real]
  by_cases hi : i = 0
  · subst hi; rw [hartreeFourierDiag_of_eq_zero B hgrid0, zero_mul, norm_zero]
    exact div_nonneg (by positivity) hα2.le
  · simp only [hi, ↓reduceIte]
    have hnn : 0 ≤ hartreeFourierDiag B gridIdx i * d i :=
      mul_nonneg (hartreeFourierDiag_nonneg B gridIdx i)
        (kerkerFourierMultiplier_nonneg α (recipGridVec B (gridIdx i)))
    rw [Real.norm_of_nonneg hnn]
    by_cases hz : gridIdx i = 0
    · rw [hartreeFourierDiag_of_eq_zero B hz, zero_mul]; exact div_nonneg (by positivity) hα2.le
    · rw [hartreeFourierDiag_of_ne_zero B hz]
      change (4 * Real.pi / ‖recipGridVec B (gridIdx i)‖ ^ 2) *
        kerkerFourierMultiplier α (recipGridVec B (gridIdx i)) ≤ 4 * Real.pi / α ^ 2
      rw [kerkerFourierMultiplier_def]
      set g2 : ℝ := ‖recipGridVec B (gridIdx i)‖ ^ 2
      have hg2_nn : 0 ≤ g2 := sq_nonneg _
      rcases hg2_nn.eq_or_lt with hg2_zero | hg2_pos
      · rw [← hg2_zero, div_zero, zero_mul]; exact div_nonneg (by positivity) hα2.le
      · rw [div_mul_div_comm, mul_comm (4 * Real.pi) g2, mul_div_mul_left _ _ hg2_pos.ne']
        exact div_le_div_of_nonneg_left (by positivity) hα2 (le_add_of_nonneg_left hg2_nn)

/-- Left-preconditioned uniform Kerker screening bound `‖T * K_H‖ ≤ 4π / α²`. -/
theorem l2_opNorm_kerkerPrecond_mul_hartreeKernelMatrix_le {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹)
    (B : Matrix (Fin 3) (Fin 3) ℝ) {α : ℝ} (hα : α ≠ 0)
    {gridIdx : Fin Ng → (Fin 3 → ℤ)} (hgrid0 : gridIdx 0 = 0) :
    let d : Fin Ng → ℝ := fun i ↦ kerkerFourierMultiplier α (recipGridVec B (gridIdx i))
    ‖kerkerPrecond W d * hartreeKernelMatrix W B gridIdx‖ ≤ 4 * Real.pi / α ^ 2 := by
  intro d
  rw [← hartreeKernelMatrix_comm_kerkerPrecond hW hW0 B gridIdx d]
  exact l2_opNorm_hartreeKernelMatrix_mul_kerkerPrecond_le hW hW0 B hα hgrid0

/-- Vectorwise uniform Kerker-screened Hartree bound `‖(K_H * T) v‖ ≤ (4π / α²) ‖v‖`. -/
theorem norm_hartreeKernelMatrix_mul_kerkerPrecond_toEuclideanLin_le {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹)
    (B : Matrix (Fin 3) (Fin 3) ℝ) {α : ℝ} (hα : α ≠ 0)
    {gridIdx : Fin Ng → (Fin 3 → ℤ)} (hgrid0 : gridIdx 0 = 0)
    (v : EuclideanSpace ℂ (Fin Ng)) :
    let d : Fin Ng → ℝ := fun i ↦ kerkerFourierMultiplier α (recipGridVec B (gridIdx i))
    ‖(hartreeKernelMatrix W B gridIdx * kerkerPrecond W d).toEuclideanLin v‖ ≤
      (4 * Real.pi / α ^ 2) * ‖v‖ := by
  intro d
  exact (norm_toEuclideanLin_le_mul_norm _ v).trans
    (mul_le_mul_of_nonneg_right
      (l2_opNorm_hartreeKernelMatrix_mul_kerkerPrecond_le hW hW0 B hα hgrid0) (norm_nonneg v))

/-- Real-space counterpart of uniform Kerker screening: if real matrices `K_real` and `T_real`
complexify to `hartreeKernelMatrix W B gridIdx` and `kerkerPrecond W d` (`α ≠ 0`, `gridIdx 0 = 0`),
both `K_real * T_real` and `T_real * K_real` have Euclidean operator norm at most `4π / α²`. -/
theorem l2_opNorm_realHartree_mul_realKerker_le {Ng : ℕ} [NeZero Ng]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (hW0 : ∀ j : Fin Ng, W 0 j = (Real.sqrt Ng : ℂ)⁻¹)
    (B : Matrix (Fin 3) (Fin 3) ℝ) {α : ℝ} (hα : α ≠ 0)
    {gridIdx : Fin Ng → (Fin 3 → ℤ)} (hgrid0 : gridIdx 0 = 0)
    {K_real T_real : Matrix (Fin Ng) (Fin Ng) ℝ}
    (hK : K_real.map Complex.ofReal = hartreeKernelMatrix W B gridIdx)
    (hT : T_real.map Complex.ofReal =
      kerkerPrecond W (fun i ↦ kerkerFourierMultiplier α (recipGridVec B (gridIdx i)))) :
    ‖K_real * T_real‖ ≤ 4 * Real.pi / α ^ 2 ∧ ‖T_real * K_real‖ ≤ 4 * Real.pi / α ^ 2 := by
  have hmul₁ : (K_real * T_real).map Complex.ofReal =
      hartreeKernelMatrix W B gridIdx *
        kerkerPrecond W (fun i ↦ kerkerFourierMultiplier α (recipGridVec B (gridIdx i))) := by
    rw [← hK, ← hT]; ext i j; simp [Matrix.mul_apply]
  have hmul₂ : (T_real * K_real).map Complex.ofReal =
      kerkerPrecond W (fun i ↦ kerkerFourierMultiplier α (recipGridVec B (gridIdx i))) *
        hartreeKernelMatrix W B gridIdx := by
    rw [← hK, ← hT]; ext i j; simp [Matrix.mul_apply]
  refine ⟨?_, ?_⟩
  · rw [← l2_opNorm_map_ofReal, hmul₁]
    exact l2_opNorm_hartreeKernelMatrix_mul_kerkerPrecond_le hW hW0 B hα hgrid0
  · rw [← l2_opNorm_map_ofReal, hmul₂]
    exact l2_opNorm_kerkerPrecond_mul_hartreeKernelMatrix_le hW hW0 B hα hgrid0

end Papers.arxiv_2505_02319
