module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Anahita Riahi, "Image
   reconstruction from structured subsampled 2D Fourier data", arXiv:2510.18045,
   https://arxiv.org/abs/2510.18045, DOI: https://doi.org/10.1007/s00041-025-10230-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18045.Defs

import Mathlib.Analysis.Complex.Norm

/-!
# Unitarity, Plancherel, Vectorization, and Hermitian Symmetry of Centered 2D DFT

Foundational identities for the centered unitary 1D/2D discrete Fourier transform (`centeredDFT`,
`dft2D`, `idft2D`) shared across Sections 1–5 of `arXiv:2510.18045`.

## Main declarations

- `Papers.arxiv_2510_18045.centeredDFT_transpose`,
  `Papers.arxiv_2510_18045.centeredDFT_conjTranspose_eq_map_star`,
  `Papers.arxiv_2510_18045.centeredDFT_conjTranspose_mul_self`,
  `Papers.arxiv_2510_18045.centeredDFT_mul_conjTranspose_self`,
  `Papers.arxiv_2510_18045.centeredDFT_mem_unitaryGroup`.
- `Papers.arxiv_2510_18045.idft2D_dft2D`, `Papers.arxiv_2510_18045.dft2D_idft2D`,
  `Papers.arxiv_2510_18045.frobenius_norm_dft2D`,
  `Papers.arxiv_2510_18045.frobenius_norm_idft2D`,
  `Papers.arxiv_2510_18045.sum_norm_sq_dft2D`.
- `Papers.arxiv_2510_18045.dft2D_vec`, `Papers.arxiv_2510_18045.idft2D_vec`,
  `Papers.arxiv_2510_18045.kronecker_centeredDFT_unitary`.
- `Papers.arxiv_2510_18045.dft2D_ofRealMatrix_negModIdx`,
  `Papers.arxiv_2510_18045.idft2D_im_eq_zero_of_hermitianSymm`,
  `Papers.arxiv_2510_18045.ofRealMatrix_rePartMatrix_idft2D_of_hermitianSymm`.

## Source correspondence

`IncompleteFourier_revision.tex` (`arXiv:2510.18045`):
- Section 1: unitarity `F_N⁻¹ = \overline{F_N}`, 2D DFT inversion,
  Hermitian symmetry of real-valued images, Kronecker vectorization `vec(F_N A F_M)`.
- Section 3 & 4: Plancherel identity and reality
  preservation for symmetric Fourier masks.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius Kronecker

namespace Papers.arxiv_2510_18045

/-! ### 1. Linearity and Symmetry of Centered DFT -/

section LinearityAndSymmetry

/-- Symmetry `F_Nᵀ = F_N` of the centered DFT matrix. -/
theorem centeredDFT_transpose (N : ℕ) : (centeredDFT N)ᵀ = centeredDFT N := by
  ext j k
  simp only [Matrix.transpose_apply, centeredDFT_apply]
  congr 2
  ring

/-- Conjugate transpose equals entrywise complex conjugate: `F_Nᴴ = \overline{F_N}`. -/
theorem centeredDFT_conjTranspose_eq_map_star (N : ℕ) :
    (centeredDFT N)ᴴ = (centeredDFT N).map star := by
  ext j k
  rw [Matrix.conjTranspose_apply, Matrix.map_apply]
  exact congrArg star <|
    congrArg (fun X : Matrix (Fin N) (Fin N) ℂ ↦ X j k) (centeredDFT_transpose N)

/-- `dft2D` vanishes on `0`. -/
@[simp]
theorem dft2D_zero (N M : ℕ) : dft2D (0 : Matrix (Fin N) (Fin M) ℂ) = 0 := by
  simp [dft2D_def]

/-- `dft2D` preserves addition. -/
theorem dft2D_add {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℂ) :
    dft2D (A + B) = dft2D A + dft2D B := by
  simp [dft2D_def, Matrix.mul_add, Matrix.add_mul]

/-- `dft2D` preserves subtraction. -/
theorem dft2D_sub {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℂ) :
    dft2D (A - B) = dft2D A - dft2D B := by
  simp [dft2D_def, Matrix.mul_sub, Matrix.sub_mul]

/-- `dft2D` preserves scalar multiplication. -/
theorem dft2D_smul {N M : ℕ} (c : ℂ) (A : Matrix (Fin N) (Fin M) ℂ) :
    dft2D (c • A) = c • dft2D A := by
  simp [dft2D_def, Matrix.mul_smul, Matrix.smul_mul]

/-- `idft2D` vanishes on `0`. -/
@[simp]
theorem idft2D_zero (N M : ℕ) : idft2D (0 : Matrix (Fin N) (Fin M) ℂ) = 0 := by
  simp [idft2D_def]

/-- `idft2D` preserves addition. -/
theorem idft2D_add {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℂ) :
    idft2D (A + B) = idft2D A + idft2D B := by
  simp [idft2D_def, Matrix.mul_add, Matrix.add_mul]

/-- `idft2D` preserves subtraction. -/
theorem idft2D_sub {N M : ℕ} (A B : Matrix (Fin N) (Fin M) ℂ) :
    idft2D (A - B) = idft2D A - idft2D B := by
  simp [idft2D_def, Matrix.mul_sub, Matrix.sub_mul]

/-- `idft2D` preserves scalar multiplication. -/
theorem idft2D_smul {N M : ℕ} (c : ℂ) (A : Matrix (Fin N) (Fin M) ℂ) :
    idft2D (c • A) = c • idft2D A := by
  simp [idft2D_def, Matrix.mul_smul, Matrix.smul_mul]

end LinearityAndSymmetry

/-! ### 2. Unitarity and 2D Inversion -/

section Unitarity

private lemma sum_exp_fin_eq_ite {N : ℕ} [NeZero N] (k : ℤ) :
    ∑ r : Fin N, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  split_ifs with hk
  · obtain ⟨m, rfl⟩ := hk
    have h1 (r : Fin N) :
        Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * (m : ℂ)) * (r : ℂ) / (N : ℂ)) =
          1 := by
      rw [show 2 * Real.pi * Complex.I * ((N : ℂ) * (m : ℂ)) * (r : ℂ) / (N : ℂ) =
          ((m * (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hNne]]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp [h1]
  · set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))
    have hz_pow (r : ℕ) :
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (N : ℂ)) = z ^ r := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hz_ne_one : z ≠ 1 := fun hz1 ↦ by
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hkm : (k : ℂ) / (N : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI <| by linear_combination hm
      exact hk ⟨m, by exact_mod_cast (show (k : ℂ) = (N : ℂ) * (m : ℂ) by rw [← hkm]; field_simp)⟩
    have hzN : z ^ N = 1 := by
      rw [← hz_pow N, show 2 * Real.pi * Complex.I * (k : ℂ) * (N : ℂ) / (N : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hNne]]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [show ∑ r : Fin N, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (N : ℂ)) =
        ∑ r ∈ Finset.range N, z ^ r by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun r _ ↦ hz_pow r.1,
      geom_sum_eq hz_ne_one, hzN, sub_self, zero_div]

/-- Unitarity of `centeredDFT N`: `F_Nᴴ * F_N = 1` for `N ≠ 0`. -/
theorem centeredDFT_conjTranspose_mul_self (N : ℕ) [NeZero N] :
    (centeredDFT N)ᴴ * centeredDFT N = 1 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsqrt_sq : ((Real.sqrt N : ℂ)⁻¹) * ((Real.sqrt N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
      Complex.ofReal_natCast]
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  set c : ℕ := N / 2
  set d : ℤ := (j : ℤ) - (k : ℤ)
  have hterm (r : Fin N) :
      (centeredDFT N)ᴴ j r * centeredDFT N r k =
        (N : ℂ)⁻¹ * (Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (c : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (r : ℂ) / (N : ℂ))) := by
    simp only [Matrix.conjTranspose_apply, centeredDFT_apply, RCLike.star_def, map_mul, map_inv₀,
      Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj :
        starRingEnd ℂ (-2 * Real.pi * Complex.I * (centerShift N r : ℂ) *
          (centerShift N j : ℂ) / (N : ℂ)) =
          2 * Real.pi * Complex.I * (centerShift N r : ℂ) * (centerShift N j : ℂ) / (N : ℂ) := by
      simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    rw [hconj, mul_mul_mul_comm, hsqrt_sq, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    simp only [centerShift_apply, Int.cast_sub, Int.cast_natCast, d, c]
    ring
  simp_rw [hterm, ← mul_assoc, ← Finset.mul_sum, sum_exp_fin_eq_ite]
  have hdvd : (N : ℤ) ∣ d ↔ j = k :=
    ⟨fun ⟨m, hm⟩ ↦ Fin.ext <| by
      have hm0 : m = 0 := by nlinarith [Int.ofNat_lt.mpr j.isLt, Int.ofNat_lt.mpr k.isLt]
      rw [hm0, mul_zero] at hm; omega, fun h ↦ by subst h; simp [d]⟩
  by_cases hjk : j = k
  · subst hjk; simp [d, hNne]
  · simp [hdvd, hjk]

/-- Unitarity of `centeredDFT N`: `F_N * F_Nᴴ = 1` for `N ≠ 0`. -/
theorem centeredDFT_mul_conjTranspose_self (N : ℕ) [NeZero N] :
    centeredDFT N * (centeredDFT N)ᴴ = 1 := by
  have hT : ((centeredDFT N)ᴴ * centeredDFT N)ᵀ = (1 : Matrix (Fin N) (Fin N) ℂ)ᵀ :=
    congrArg Matrix.transpose (centeredDFT_conjTranspose_mul_self N)
  rw [Matrix.transpose_mul, Matrix.transpose_one, centeredDFT_transpose,
    Matrix.conjTranspose_transpose, ← centeredDFT_conjTranspose_eq_map_star N] at hT
  exact hT

/-- `centeredDFT N` belongs to `Matrix.unitaryGroup (Fin N) ℂ` for `N ≠ 0`. -/
theorem centeredDFT_mem_unitaryGroup (N : ℕ) [NeZero N] :
    centeredDFT N ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  (Matrix.mem_unitaryGroup_iff').mpr (centeredDFT_conjTranspose_mul_self N)

/-- 2D DFT inversion: `idft2D (dft2D A) = A`. -/
@[simp]
theorem idft2D_dft2D {N M : ℕ} [NeZero N] [NeZero M] (A : Matrix (Fin N) (Fin M) ℂ) :
    idft2D (dft2D A) = A := by
  rw [idft2D_def, dft2D_def]
  simp only [Matrix.mul_assoc]
  rw [centeredDFT_mul_conjTranspose_self M, Matrix.mul_one, ← Matrix.mul_assoc,
    centeredDFT_conjTranspose_mul_self N, Matrix.one_mul]

/-- 2D DFT inversion: `dft2D (idft2D B) = B`. -/
@[simp]
theorem dft2D_idft2D {N M : ℕ} [NeZero N] [NeZero M] (B : Matrix (Fin N) (Fin M) ℂ) :
    dft2D (idft2D B) = B := by
  rw [dft2D_def, idft2D_def]
  simp only [Matrix.mul_assoc]
  rw [centeredDFT_conjTranspose_mul_self M, Matrix.mul_one, ← Matrix.mul_assoc,
    centeredDFT_mul_conjTranspose_self N, Matrix.one_mul]

end Unitarity

/-! ### 3. Plancherel Identities and Kronecker Vectorization -/

section PlancherelAndVectorization

/-- Left multiplication by a unitary matrix preserves the Frobenius norm. -/
theorem frobenius_norm_unitary_mul {N M : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : Uᴴ * U = 1) (A : Matrix (Fin N) (Fin M) ℂ) :
    ‖U * A‖ = ‖A‖ := by
  have hsq : ‖U * A‖ ^ 2 = ‖A‖ ^ 2 := by
    apply Complex.ofReal_injective
    have hnorm (B : Matrix (Fin N) (Fin M) ℂ) :
        ((‖B‖ ^ 2 : ℝ) : ℂ) = (Bᴴ * B).trace := by
      rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [hnorm, hnorm, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ U A, hU, Matrix.one_mul]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

/-- Right multiplication by a unitary matrix preserves the Frobenius norm. -/
theorem frobenius_norm_mul_unitary {N M : ℕ} (V : Matrix (Fin M) (Fin M) ℂ)
    (hV : V * Vᴴ = 1) (A : Matrix (Fin N) (Fin M) ℂ) :
    ‖A * V‖ = ‖A‖ := by
  have hsq : ‖A * V‖ ^ 2 = ‖A‖ ^ 2 := by
    apply Complex.ofReal_injective
    have hnorm (B : Matrix (Fin N) (Fin M) ℂ) :
        ((‖B‖ ^ 2 : ℝ) : ℂ) = (B * Bᴴ).trace := by
      rw [← Matrix.trace_mul_comm, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [hnorm, hnorm, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc V Vᴴ Aᴴ, hV, Matrix.one_mul]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

/-- 2D DFT preserves Frobenius norm: `‖dft2D A‖ = ‖A‖`. -/
@[simp]
theorem frobenius_norm_dft2D {N M : ℕ} [NeZero N] [NeZero M] (A : Matrix (Fin N) (Fin M) ℂ) :
    ‖dft2D A‖ = ‖A‖ := by
  rw [dft2D_def, frobenius_norm_mul_unitary (centeredDFT M)
    (centeredDFT_mul_conjTranspose_self M),
    frobenius_norm_unitary_mul (centeredDFT N) (centeredDFT_conjTranspose_mul_self N)]

/-- 2D inverse DFT preserves Frobenius norm: `‖idft2D B‖ = ‖B‖`. -/
@[simp]
theorem frobenius_norm_idft2D {N M : ℕ} [NeZero N] [NeZero M] (B : Matrix (Fin N) (Fin M) ℂ) :
    ‖idft2D B‖ = ‖B‖ := by
  rw [← frobenius_norm_dft2D (idft2D B), dft2D_idft2D]

/-- Entrywise squared-norm Plancherel identity for `dft2D`. -/
theorem sum_norm_sq_dft2D {N M : ℕ} [NeZero N] [NeZero M] (A : Matrix (Fin N) (Fin M) ℂ) :
    (∑ i : Fin N, ∑ j : Fin M, ‖dft2D A i j‖ ^ 2) =
      ∑ i : Fin N, ∑ j : Fin M, ‖A i j‖ ^ 2 := by
  have hnorm (B : Matrix (Fin N) (Fin M) ℂ) :
      ‖B‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin M, ‖B i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact Complex.normSq_eq_norm_sq _
  rw [← hnorm (dft2D A), ← hnorm A, frobenius_norm_dft2D]

/-- Kronecker vectorization of `dft2D`: `vec(F_N A F_M) = (F_M ⊗ₖ F_N) *ᵥ vec(A)`. -/
theorem dft2D_vec {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℂ) :
    (centeredDFT M ⊗ₖ centeredDFT N) *ᵥ A.vec = (dft2D A).vec := by
  rw [dft2D_def]
  have h := Matrix.kronecker_mulVec_vec (centeredDFT N) A (centeredDFT M)
  rwa [centeredDFT_transpose M] at h

/-- Kronecker vectorization of `idft2D`: `(F_M ⊗ₖ F_N)ᴴ *ᵥ vec(B) = vec(idft2D B)`. -/
theorem idft2D_vec {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℂ) :
    (centeredDFT M ⊗ₖ centeredDFT N)ᴴ *ᵥ B.vec = (idft2D B).vec := by
  rw [idft2D_def, Matrix.conjTranspose_kronecker]
  have h := Matrix.kronecker_mulVec_vec (centeredDFT N)ᴴ B (centeredDFT M)ᴴ
  rwa [Matrix.conjTranspose_transpose, ← centeredDFT_conjTranspose_eq_map_star M] at h

/-- Kronecker product `F_M ⊗ₖ F_N` is unitary on `Fin M × Fin N`. -/
theorem kronecker_centeredDFT_unitary (N M : ℕ) [NeZero N] [NeZero M] :
    (centeredDFT M ⊗ₖ centeredDFT N)ᴴ * (centeredDFT M ⊗ₖ centeredDFT N) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    centeredDFT_conjTranspose_mul_self M, centeredDFT_conjTranspose_mul_self N]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;>
    simp [Matrix.one_apply, h1, h2]

end PlancherelAndVectorization

/-! ### 4. Hermitian Symmetry and Real-Image Preservation -/

section HermitianSymmetry

/-- On `Fin N`, negating modulo `N` conjugates the centered DFT row:
`F_N(negModIdx N j, k) = star (F_N j k)`. -/
theorem centeredDFT_negModIdx (N : ℕ) [NeZero N] (j k : Fin N) :
    centeredDFT N (negModIdx N j) k = star (centeredDFT N j k) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (NeZero.pos N)
  set c : ℤ := ((N / 2 : ℕ) : ℤ)
  set x : ℤ := -((j : ℤ) - c) + c
  have hx_shift : centerShift N (negModIdx N j) = x % (N : ℤ) - c := by
    simp only [negModIdx_def, uncenterIdx_def, centerShift_apply, x, c]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
  have hmod_eq : x % (N : ℤ) = x - (N : ℤ) * (x / (N : ℤ)) := by
    have hdiv := Int.mul_ediv_add_emod x (N : ℤ)
    omega
  have hshift_eq : centerShift N (negModIdx N j) = -centerShift N j - (N : ℤ) * (x / (N : ℤ)) := by
    rw [hx_shift, hmod_eq, centerShift_apply]
    dsimp [x, c]
    ring
  simp only [centeredDFT_apply, star_mul, star_inv₀, RCLike.star_def, Complex.conj_ofReal,
    ← Complex.exp_conj]
  rw [mul_comm (Complex.exp _)]
  congr 1
  have hconj :
      starRingEnd ℂ (-2 * Real.pi * Complex.I * (centerShift N j : ℂ) *
        (centerShift N k : ℂ) / (N : ℂ)) =
        2 * Real.pi * Complex.I * (centerShift N j : ℂ) * (centerShift N k : ℂ) / (N : ℂ) := by
    simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [hconj, hshift_eq]
  have hexp :
      -2 * Real.pi * Complex.I * ((-centerShift N j - (N : ℤ) * (x / (N : ℤ)) : ℤ) : ℂ) *
          (centerShift N k : ℂ) / (N : ℂ) =
        2 * Real.pi * Complex.I * (centerShift N j : ℂ) * (centerShift N k : ℂ) / (N : ℂ) +
          ((x / (N : ℤ) * centerShift N k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hNne]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Hermitian symmetry of the centered 2D DFT of a real matrix `A : Matrix (Fin N) (Fin M) ℝ`. -/
theorem dft2D_ofRealMatrix_negModIdx {N M : ℕ} [NeZero N] [NeZero M]
    (A : Matrix (Fin N) (Fin M) ℝ) (j : Fin N) (k : Fin M) :
    dft2D (ofRealMatrix A) (negModIdx N j) (negModIdx M k) =
      star (dft2D (ofRealMatrix A) j k) := by
  simp only [dft2D_def, Matrix.mul_apply, Finset.sum_mul, star_sum, star_mul]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  have hN := centeredDFT_negModIdx N j r
  have hM : centeredDFT M s (negModIdx M k) = star (centeredDFT M s k) := by
    have hT := congrArg (fun X : Matrix (Fin M) (Fin M) ℂ ↦ X s (negModIdx M k))
      (centeredDFT_transpose M)
    have hT2 := congrArg (fun X : Matrix (Fin M) (Fin M) ℂ ↦ X s k) (centeredDFT_transpose M)
    rw [Matrix.transpose_apply] at hT hT2
    rw [← hT, ← hT2]
    exact centeredDFT_negModIdx M k s
  rw [hN, hM, ofRealMatrix_apply, RCLike.star_def, Complex.conj_ofReal]
  ring

/-- Inverse 2D DFT of a Hermitian-symmetric array has zero imaginary part everywhere. -/
theorem idft2D_im_eq_zero_of_hermitianSymm {N M : ℕ} [NeZero N] [NeZero M]
    {B : Matrix (Fin N) (Fin M) ℂ}
    (hB : ∀ j k, B (negModIdx N j) (negModIdx M k) = star (B j k))
    (i : Fin N) (j : Fin M) :
    (idft2D B i j).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  change star (idft2D B i j) = idft2D B i j
  let eN : Fin N ≃ Fin N := ⟨negModIdx N, negModIdx N, negModIdx_negModIdx N, negModIdx_negModIdx N⟩
  let eM : Fin M ≃ Fin M := ⟨negModIdx M, negModIdx M, negModIdx_negModIdx M, negModIdx_negModIdx M⟩
  simp only [idft2D_def, Matrix.mul_apply, Finset.sum_mul, star_sum, star_mul]
  have hreidxM :
      (∑ s, ∑ r, (centeredDFT N)ᴴ i r * B r s * (centeredDFT M)ᴴ s j) =
        ∑ s, ∑ r, (centeredDFT N)ᴴ i r * B r (eM s) * (centeredDFT M)ᴴ (eM s) j :=
    (Equiv.sum_comp eM fun s ↦ ∑ r, (centeredDFT N)ᴴ i r * B r s * (centeredDFT M)ᴴ s j).symm
  rw [hreidxM]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hreidxN :
      (∑ r, (centeredDFT N)ᴴ i r * B r (eM s) * (centeredDFT M)ᴴ (eM s) j) =
        ∑ r, (centeredDFT N)ᴴ i (eN r) * B (eN r) (eM s) * (centeredDFT M)ᴴ (eM s) j :=
    (Equiv.sum_comp eN fun r ↦
      (centeredDFT N)ᴴ i r * B r (eM s) * (centeredDFT M)ᴴ (eM s) j).symm
  rw [hreidxN]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : (centeredDFT N)ᴴ i (negModIdx N r) = star ((centeredDFT N)ᴴ i r) := by
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, centeredDFT_negModIdx N r i]
  have h2 : (centeredDFT M)ᴴ (negModIdx M s) j = star ((centeredDFT M)ᴴ s j) := by
    have hT := centeredDFT_negModIdx M s j
    have hsym := congrArg (fun X : Matrix (Fin M) (Fin M) ℂ ↦ X j (negModIdx M s))
      (centeredDFT_transpose M)
    have hsym2 := congrArg (fun X : Matrix (Fin M) (Fin M) ℂ ↦ X j s) (centeredDFT_transpose M)
    rw [Matrix.transpose_apply] at hsym hsym2
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    change star (centeredDFT M j (negModIdx M s)) = star (star (centeredDFT M j s))
    rw [← hsym, ← hsym2, hT]
  change star ((centeredDFT M)ᴴ s j) * (star (B r s) * star ((centeredDFT N)ᴴ i r)) =
    (centeredDFT N)ᴴ i (negModIdx N r) * B (negModIdx N r) (negModIdx M s) *
      (centeredDFT M)ᴴ (negModIdx M s) j
  rw [h1, h2, hB r s]
  ring

/-- Embedding the real part of `idft2D B` recovers `idft2D B` when `B` is Hermitian-symmetric. -/
theorem ofRealMatrix_rePartMatrix_idft2D_of_hermitianSymm {N M : ℕ} [NeZero N] [NeZero M]
    {B : Matrix (Fin N) (Fin M) ℂ}
    (hB : ∀ j k, B (negModIdx N j) (negModIdx M k) = star (B j k)) :
    ofRealMatrix (rePartMatrix (idft2D B)) = idft2D B := by
  ext i j
  apply Complex.ext
  · simp
  · simp [idft2D_im_eq_zero_of_hermitianSymm hB i j]

end HermitianSymmetry

end Papers.arxiv_2510_18045
