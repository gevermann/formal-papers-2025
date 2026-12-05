module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Kuang, Alexis Montoison, Vishwas Rao,
   François Pacaud, Mihai Anitescu, "Recovering sparse DFT from missing signals via interior
   point method on GPU", arXiv:2502.04217 (v1), https://arxiv.org/abs/2502.04217v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Unitary 1D DFT, Conjugate-Symmetric Real Bijection, and Matrix-Free Missing-Signal Operators

This module formalizes the discrete Fourier transform problem formulation, real-domain orthogonal
reformulation, missing-signal submatrices, matrix-free forward and adjoint operators, and the
synthetic sparse-DFT benchmark signal from Wei Kuang, Alexis Montoison, Vishwas Rao, François
Pacaud, and Mihai Anitescu, *Recovering sparse DFT from missing signals via interior point method
on GPU* (`arXiv:2502.04217v1`), under standard Lean axioms.

## Main declarations

- **Unitary 1D DFT and IDFT**: `dftOmega`, `dftMatrix`, `dftVec`, `idftVec`,
  `conjTranspose_mul_dftMatrix`, `dftMatrix_mul_conjTranspose`, `dftMatrix_mem_unitaryGroup`,
  `dftVec_eq_iff_idftVec_eq`, `sum_norm_sq_dftVec`, `sum_norm_sq_idftVec`.
- **Conjugate-symmetric frequency subspace**: `IsConjSymmEven`, `IsConjSymmOdd`,
  `conjSymmSubspaceEven`, `isConjSymmEven_iff_mod_symm`, `isConjSymmOdd_iff_mod_symm`,
  `isConjSymmEven_iff_idftVec_im_eq_zero`, `isConjSymmEven_iff_exists_real_dftVec`.
- **Real-domain bijection and orthogonal synthesis matrix**: `dftToRealMatrix`,
  `dftToRealMatrix_mul_conjTranspose`, `conjTranspose_mul_dftToRealMatrix`,
  `dftToRealMatrix_mem_unitaryGroup`, `freqToReal`, `realToFreq`, `conjSymmEquivReal`,
  `freqToReal_eq_zero_iff`, `freqToReal_zero_eq_zero_iff`, `freqToReal_one_eq_zero_iff`,
  `freqToReal_pair_eq_zero_iff`, `realIdftMatrix`, `map_ofReal_realIdftMatrix`,
  `idftVec_realToFreq`, `realIdftMatrix_mul_transpose`, `transpose_mul_realIdftMatrix`,
  `realIdftMatrix_mem_orthogonalGroup`.
- **Missing-signal submatrices and matrix-free operators**: `missingSubmatrix`,
  `observedSubmatrix`, `transpose_observedSubmatrix_mul_add_transpose_missingSubmatrix_mul`,
  `observedSubmatrix_mul_transpose`, `sum_norm_sq_sub_idftVec_realToFreq`,
  `sum_norm_sq_sub_idftVec_of_isConjSymmEven`, `observedSubmatrix_mulVec_eq_re_idftVec`,
  `zeroPadObserved`, `existsUnique_xi_observed_missing`, `realIdftMatrix_transpose_mulVec_eq`,
  `observedSubmatrix_transpose_mulVec_eq`, `errata_eq310_adjoint_counterexample`.
- **Synthetic sparse-DFT benchmark signal**: `synthHarmonicFactor`, `synthSignal3D`,
  `synthHarmonicFactor_realIdft_two_sparse`.

## Source correspondence

- Section 2 and Section 3:
  - `\label{FTdef}`, `\label{FTdef2}` (1D unitary DFT and IDFT): `dftOmega`, `dftMatrix`,
    `dftVec`, `idftVec`, `dftVec_eq_iff_idftVec_eq`, `dftMatrix_mem_unitaryGroup`.
  - Conjugate-symmetric subspaces $\mathcal{F}$ (even and odd length): `IsConjSymmEven`,
    `IsConjSymmOdd`, `conjSymmSubspaceEven`, `isConjSymmEven_iff_exists_real_dftVec`.
  - Eq. (3.1), Eq. (3.2), Eq. (3.3),
    Eq. (3.4): `dftToRealMatrix`, `freqToReal`, `realToFreq`, `conjSymmEquivReal`,
    `realIdftMatrix`, `map_ofReal_realIdftMatrix`, `realIdftMatrix_mem_orthogonalGroup`,
    `sum_norm_sq_sub_idftVec_realToFreq`.
  - Eq. (3.5) and Section 3.1 (`\label{xi}`, Eqs. (3.7)–(3.10)):
    `missingSubmatrix`, `observedSubmatrix`, `zeroPadObserved`,
    `observedSubmatrix_mulVec_eq_re_idftVec`, `existsUnique_xi_observed_missing`,
    `realIdftMatrix_transpose_mulVec_eq`, `observedSubmatrix_transpose_mulVec_eq`.
- Section 4.1 (`\label{sec:synth}`, Eq. (4.1)): `synthHarmonicFactor`, `synthSignal3D`,
  `synthHarmonicFactor_realIdft_two_sparse`.

## Formalization Notes

- **Section 3.1, Eq. (3.10) (`arXiv:2502.04217v1`, lines 426–429)**: For the real orthogonal
  matrix $A = C^H B^H$, taking the adjoint reverses factor order: $A^\top = A^H = (C^H B^H)^H =
  B C$. Consequently, the matrix-free evaluation of $\boldsymbol{\xi} = M_\perp^\top \boldsymbol{b}
  = A^\top \widehat{\boldsymbol{b}}$ applies the forward real-to-complex $\mathrm{DFT}$ followed by
  the real-coordinate map $B$ (`freqToReal hn (dftVec (Complex.ofReal ∘ bHat))`), rather than
  applying $\mathrm{DFT}$ after the inverse map $B^H$ (`dftVec (realToFreq hn bHat)`). For $n = 4$,
  $\mathcal{M} = \{0, 2, 3\}$, and $\widehat{\boldsymbol{b}} = [0, 1, 0, 0]^\top$, entry $k = 2$ of
  $A^\top \widehat{\boldsymbol{b}}$ equals $0$ whereas entry $k = 2$ of
  $\mathrm{DFT}(B^H \widehat{\boldsymbol{b}})$ equals $1 / 2$
  (`errata_eq310_adjoint_counterexample`). The repaired identity is proved in
  `realIdftMatrix_transpose_mulVec_eq` and `observedSubmatrix_transpose_mulVec_eq`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_04217

/-! ### 1. Unitary 1D DFT and IDFT -/

/-- Primitive $n$-th root of unity $\omega_n = \exp(-2\pi i / n)$ for the 1D DFT. -/
noncomputable def dftOmega (n : ℕ) : ℂ := Complex.exp (-Complex.I * (2 * Real.pi / n))
theorem dftOmega_def (n : ℕ) : dftOmega n = Complex.exp (-Complex.I * (2 * Real.pi / n)) := rfl

theorem dftOmega_pow (n m : ℕ) :
    dftOmega n ^ m = Complex.exp (-Complex.I * (2 * Real.pi * m / n)) := by
  rw [dftOmega_def, ← Complex.exp_nat_mul]; congr 1; ring

theorem star_dftOmega (n : ℕ) :
    star (dftOmega n) = Complex.exp (Complex.I * (2 * Real.pi / n)) := by
  rw [dftOmega_def, RCLike.star_def, ← Complex.exp_conj]; congr 1
  simp [Complex.conj_ofReal, map_ofNat]

theorem star_dftOmega_pow (n m : ℕ) :
    star (dftOmega n) ^ m = Complex.exp (Complex.I * (2 * Real.pi * m / n)) := by
  rw [star_dftOmega, ← Complex.exp_nat_mul]; congr 1; ring

theorem dftOmega_pow_self (n : ℕ) [NeZero n] : dftOmega n ^ n = 1 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [dftOmega_pow, show -Complex.I * (2 * Real.pi * (n : ℂ) / (n : ℂ)) =
      ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hn]]
  exact Complex.exp_int_mul_two_pi_mul_I (-1)

theorem star_dftOmega_pow_self (n : ℕ) [NeZero n] : star (dftOmega n) ^ n = 1 := by
  rw [← star_pow, dftOmega_pow_self, star_one]

theorem star_dftOmega_pow_half {n : ℕ} [NeZero n] (hn : Even n) :
    star (dftOmega n) ^ (n / 2) = -1 := by
  obtain ⟨m, hm⟩ := hn
  have hpos := NeZero.pos n
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : n / 2 = m := by omega
  have h2m : (n : ℂ) = 2 * (m : ℂ) := by exact_mod_cast (show n = 2 * m by omega)
  rw [star_dftOmega_pow, hdiv, show Complex.I * (2 * Real.pi * (m : ℂ) / (n : ℂ)) =
      Real.pi * Complex.I by rw [h2m]; field_simp [hmc]]
  exact Complex.exp_pi_mul_I

theorem star_dftOmega_pow_half_mul {n : ℕ} [NeZero n] (hn : Even n) (k : ℕ) :
    star (dftOmega n) ^ ((n / 2) * k) = (-1 : ℂ) ^ k := by
  rw [pow_mul, star_dftOmega_pow_half hn]

/-- Normalized $n \times n$ unitary 1D DFT matrix $C$ with entries $n^{-1/2} \omega_n^{jk}$. -/
noncomputable def dftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k j ↦ (1 / Real.sqrt n : ℂ) * dftOmega n ^ (j.1 * k.1)
theorem dftMatrix_def (n : ℕ) :
    dftMatrix n = Matrix.of fun k j ↦ (1 / Real.sqrt n : ℂ) * dftOmega n ^ (j.1 * k.1) := rfl
@[simp, grind =] theorem dftMatrix_apply (n : ℕ) (k j : Fin n) :
    dftMatrix n k j = (1 / Real.sqrt n : ℂ) * dftOmega n ^ (j.1 * k.1) := rfl

@[simp] theorem transpose_dftMatrix (n : ℕ) : (dftMatrix n)ᵀ = dftMatrix n := by
  ext k j; simp [Nat.mul_comm]

/-- Entrywise formula for the adjoint DFT matrix $C^H$. -/
@[grind =] theorem conjTranspose_dftMatrix_apply (n : ℕ) (k j : Fin n) :
    (dftMatrix n)ᴴ k j = (1 / Real.sqrt n : ℂ) * star (dftOmega n) ^ (j.1 * k.1) := by
  rw [Matrix.conjTranspose_apply, dftMatrix_apply, star_mul', star_pow, Nat.mul_comm]
  congr 1; simp [RCLike.star_def]

/-- Normalized 1D forward discrete Fourier transform
$\mathrm{DFT}(\boldsymbol{x}) = C\boldsymbol{x}$. -/
noncomputable def dftVec {n : ℕ} (x : Fin n → ℂ) : Fin n → ℂ := dftMatrix n *ᵥ x
theorem dftVec_def {n : ℕ} (x : Fin n → ℂ) : dftVec x = dftMatrix n *ᵥ x := rfl
@[simp, grind =] theorem dftVec_apply {n : ℕ} (x : Fin n → ℂ) (k : Fin n) :
    dftVec x k = (1 / Real.sqrt n : ℂ) * ∑ j : Fin n, dftOmega n ^ (j.1 * k.1) * x j := by
  rw [dftVec_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [dftMatrix_apply, mul_assoc]

/-- Normalized 1D inverse discrete Fourier transform
$\mathrm{IDFT}(\boldsymbol{v}) = C^H\boldsymbol{v}$. -/
noncomputable def idftVec {n : ℕ} (v : Fin n → ℂ) : Fin n → ℂ := (dftMatrix n)ᴴ *ᵥ v
theorem idftVec_def {n : ℕ} (v : Fin n → ℂ) : idftVec v = (dftMatrix n)ᴴ *ᵥ v := rfl
@[simp, grind =] theorem idftVec_apply {n : ℕ} (v : Fin n → ℂ) (k : Fin n) :
    idftVec v k =
      (1 / Real.sqrt n : ℂ) * ∑ j : Fin n, star (dftOmega n) ^ (j.1 * k.1) * v j := by
  rw [idftVec_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [conjTranspose_dftMatrix_apply, mul_assoc]

private lemma sum_exp_two_pi_I_fin {n : ℕ} [NeZero n] (d : ℤ) :
    ∑ r : Fin n, Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (r : ℂ) / (n : ℂ)) =
      if (n : ℤ) ∣ d then (n : ℂ) else 0 := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    have hterm (r : Fin n) :
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) * m : ℤ) : ℂ) * (r : ℂ) / (n : ℂ)) =
          1 := by
      rw [show 2 * Real.pi * Complex.I * (((n : ℤ) * m : ℤ) : ℂ) * (r : ℂ) / (n : ℂ) =
          ((m * (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hnc]]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp_rw [hterm]; simp
  · set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (n : ℂ))
    have hz_pow (r : ℕ) :
        Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (r : ℂ) / (n : ℂ)) = z ^ r := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hz_ne_one : z ≠ 1 := fun hz1 ↦ by
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdm : (d : ℂ) / (n : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hm)
      exact hd ⟨m, by exact_mod_cast (show (d : ℂ) = (n : ℂ) * (m : ℂ) by
        rw [← hdm]; field_simp [hnc])⟩
    have hzn : z ^ n = 1 := by
      rw [← hz_pow n, show 2 * Real.pi * Complex.I * (d : ℂ) * (n : ℂ) / (n : ℂ) =
          (d : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hnc]]
      exact Complex.exp_int_mul_two_pi_mul_I d
    rw [show ∑ r : Fin n, Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (r : ℂ) / (n : ℂ)) =
          ∑ r ∈ Finset.range n, z ^ r by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun r _ ↦ hz_pow r.1,
      geom_sum_eq hz_ne_one, hzn, sub_self, zero_div]

/-- Left unitarity of the 1D DFT matrix: $C^H C = I_n$. -/
theorem conjTranspose_mul_dftMatrix (n : ℕ) [NeZero n] : (dftMatrix n)ᴴ * dftMatrix n = 1 := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsqrt : (1 / Real.sqrt n : ℂ) * (1 / Real.sqrt n : ℂ) = (n : ℂ)⁻¹ := by
    have hsn : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
    have hsne : (Real.sqrt n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos n)))
    field_simp [hsne, hnc]; rw [sq]; exact hsn.symm
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (r : Fin n) :
      (dftMatrix n)ᴴ i r * dftMatrix n r j = (n : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (r : ℂ) /
          (n : ℂ)) := by
    rw [conjTranspose_dftMatrix_apply, dftMatrix_apply, star_dftOmega_pow, dftOmega_pow,
      mul_mul_mul_comm, hsqrt, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_exp_two_pi_I_fin]
  have hdvd : (n : ℤ) ∣ ((i : ℤ) - (j : ℤ)) ↔ i = j :=
    ⟨fun ⟨m, hm⟩ ↦ Fin.ext <| by
      have hm0 : m = 0 := by nlinarith [Int.ofNat_lt.mpr i.2, Int.ofNat_lt.mpr j.2]
      rw [hm0, mul_zero] at hm; omega, fun h ↦ by subst h; simp⟩
  by_cases hij : i = j <;> simp [hdvd, hij, hnc]

/-- Membership of the 1D DFT matrix in the complex unitary group. -/
theorem dftMatrix_mem_unitaryGroup (n : ℕ) [NeZero n] :
    dftMatrix n ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (conjTranspose_mul_dftMatrix n)

/-- Right unitarity of the 1D DFT matrix: $C C^H = I_n$. -/
theorem dftMatrix_mul_conjTranspose (n : ℕ) [NeZero n] : dftMatrix n * (dftMatrix n)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (dftMatrix_mem_unitaryGroup n)

@[simp] theorem idftVec_dftVec {n : ℕ} [NeZero n] (x : Fin n → ℂ) : idftVec (dftVec x) = x := by
  rw [idftVec_def, dftVec_def, Matrix.mulVec_mulVec, conjTranspose_mul_dftMatrix, Matrix.one_mulVec]

@[simp] theorem dftVec_idftVec {n : ℕ} [NeZero n] (v : Fin n → ℂ) : dftVec (idftVec v) = v := by
  rw [dftVec_def, idftVec_def, Matrix.mulVec_mulVec, dftMatrix_mul_conjTranspose, Matrix.one_mulVec]

/-- Inversion equivalence $\boldsymbol{v} = \mathrm{DFT}(\boldsymbol{x}) \iff
\boldsymbol{x} = \mathrm{IDFT}(\boldsymbol{v})$. -/
theorem dftVec_eq_iff_idftVec_eq {n : ℕ} [NeZero n] (x v : Fin n → ℂ) :
    v = dftVec x ↔ x = idftVec v :=
  ⟨fun hv ↦ by rw [hv, idftVec_dftVec], fun hx ↦ by rw [hx, dftVec_idftVec]⟩

private lemma sum_norm_sq_mulVec_of_conjTranspose_mul_eq_one {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1) (x : Fin n → ℂ) :
    ∑ k : Fin n, ‖(U *ᵥ x) k‖ ^ 2 = ∑ j : Fin n, ‖x j‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hnorm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', RCLike.star_def]
  simp only [Complex.ofReal_sum, hnorm]
  change star (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = star x ⬝ᵥ x
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]

/-- Parseval $\ell_2$-norm preservation for the forward 1D DFT. -/
theorem sum_norm_sq_dftVec {n : ℕ} [NeZero n] (x : Fin n → ℂ) :
    ∑ k : Fin n, ‖dftVec x k‖ ^ 2 = ∑ j : Fin n, ‖x j‖ ^ 2 :=
  sum_norm_sq_mulVec_of_conjTranspose_mul_eq_one (conjTranspose_mul_dftMatrix n) x

/-- Parseval $\ell_2$-norm preservation for the inverse 1D DFT. -/
theorem sum_norm_sq_idftVec {n : ℕ} [NeZero n] (v : Fin n → ℂ) :
    ∑ k : Fin n, ‖idftVec v k‖ ^ 2 = ∑ j : Fin n, ‖v j‖ ^ 2 := by
  have hU : ((dftMatrix n)ᴴ)ᴴ * (dftMatrix n)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact dftMatrix_mul_conjTranspose n
  exact sum_norm_sq_mulVec_of_conjTranspose_mul_eq_one hU v

/-! ### 2. Conjugate-Symmetric Subspace $\mathcal{F}$ -/

/-- Even-length conjugate-symmetry predicate defining $\mathcal{F} \subseteq \mathbb{C}^n$:
$v_0 \in \mathbb{R}$, $v_{n/2} \in \mathbb{R}$, and $v_k = \overline{v_{n-k}}$ for
$1 \le k < n / 2$. -/
def IsConjSymmEven {n : ℕ} [NeZero n] (v : Fin n → ℂ) : Prop :=
  (v ⟨0, NeZero.pos n⟩).im = 0 ∧
    (∀ h2 : n / 2 < n, (v ⟨n / 2, h2⟩).im = 0) ∧
    ∀ (k : ℕ), 1 ≤ k → k < n / 2 →
      ∀ (hkn : k < n) (hnk : n - k < n), v ⟨k, hkn⟩ = star (v ⟨n - k, hnk⟩)

theorem isConjSymmEven_def {n : ℕ} [NeZero n] (v : Fin n → ℂ) :
    IsConjSymmEven v ↔
      (v ⟨0, NeZero.pos n⟩).im = 0 ∧ (∀ h2 : n / 2 < n, (v ⟨n / 2, h2⟩).im = 0) ∧
        ∀ (k : ℕ), 1 ≤ k → k < n / 2 →
          ∀ (hkn : k < n) (hnk : n - k < n), v ⟨k, hkn⟩ = star (v ⟨n - k, hnk⟩) := Iff.rfl

/-- Odd-length conjugate-symmetry predicate: $v_0 \in \mathbb{R}$ and
$v_k = \overline{v_{n-k}}$ for $1 \le k \le (n + 1) / 2$ whenever $k < n$ and $n - k < n$. -/
def IsConjSymmOdd {n : ℕ} [NeZero n] (v : Fin n → ℂ) : Prop :=
  (v ⟨0, NeZero.pos n⟩).im = 0 ∧
    ∀ (k : ℕ), 1 ≤ k → k ≤ (n + 1) / 2 →
      ∀ (hkn : k < n) (hnk : n - k < n), v ⟨k, hkn⟩ = star (v ⟨n - k, hnk⟩)

theorem isConjSymmOdd_def {n : ℕ} [NeZero n] (v : Fin n → ℂ) :
    IsConjSymmOdd v ↔
      (v ⟨0, NeZero.pos n⟩).im = 0 ∧
        ∀ (k : ℕ), 1 ≤ k → k ≤ (n + 1) / 2 →
          ∀ (hkn : k < n) (hnk : n - k < n), v ⟨k, hkn⟩ = star (v ⟨n - k, hnk⟩) := Iff.rfl

/-- Real linear subspace $\mathcal{F} \subseteq \mathbb{C}^n$ of even-length conjugate-symmetric
frequency vectors. -/
def conjSymmSubspaceEven (n : ℕ) [NeZero n] : Submodule ℝ (Fin n → ℂ) where
  carrier := {v | IsConjSymmEven v}
  zero_mem' := ⟨by simp, fun _ ↦ by simp, fun _ _ _ _ _ ↦ by simp⟩
  add_mem' {v w} hv hw :=
    ⟨by rw [Pi.add_apply, Complex.add_im, hv.1, hw.1, add_zero],
      fun h2 ↦ by rw [Pi.add_apply, Complex.add_im, hv.2.1 h2, hw.2.1 h2, add_zero],
      fun k hk1 hk2 hkn hnk ↦ by
        rw [Pi.add_apply, Pi.add_apply, star_add, hv.2.2 k hk1 hk2 hkn hnk,
          hw.2.2 k hk1 hk2 hkn hnk]⟩
  smul_mem' c {v} hv :=
    ⟨by rw [Pi.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, hv.1, mul_zero, zero_mul, add_zero],
      fun h2 ↦ by rw [Pi.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, hv.2.1 h2, mul_zero, zero_mul, add_zero],
      fun k hk1 hk2 hkn hnk ↦ by
        simp [Complex.real_smul, hv.2.2 k hk1 hk2 hkn hnk, RCLike.star_def]⟩

@[simp, grind =] theorem mem_conjSymmSubspaceEven_iff {n : ℕ} [NeZero n] (v : Fin n → ℂ) :
    v ∈ conjSymmSubspaceEven n ↔ IsConjSymmEven v := Iff.rfl

/-- For even $n$, `IsConjSymmEven v` is equivalent to modular conjugate symmetry
$v_k = \overline{v_{(n - k) \bmod n}}$ for all $k \in \mathrm{Fin}\, n$. -/
theorem isConjSymmEven_iff_mod_symm {n : ℕ} [NeZero n] (hn : Even n) (v : Fin n → ℂ) :
    IsConjSymmEven v ↔
      ∀ k : Fin n, v k = star (v ⟨(n - k.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩) := by
  obtain ⟨m, hm⟩ := hn
  have h2m : n = 2 * m := by omega
  constructor
  · rintro ⟨hv0, hvhalf, hvk⟩ ⟨k, hk⟩
    by_cases hk0 : k = 0
    · subst hk0; simp only [Nat.sub_zero, Nat.mod_self]; exact (Complex.conj_eq_iff_im.mpr hv0).symm
    · by_cases hkl : k < n / 2
      · have hmod : (n - k) % n = n - k := Nat.mod_eq_of_lt (by omega)
        simpa [hmod] using hvk k (by omega) hkl hk (by omega)
      · by_cases hkeq : k = n / 2
        · subst hkeq
          have hmod : (n - n / 2) % n = n / 2 := by
            rw [show n - n / 2 = n / 2 by omega, Nat.mod_eq_of_lt hk]
          simpa [hmod] using (Complex.conj_eq_iff_im.mpr (hvhalf hk)).symm
        · have hmod : (n - k) % n = n - k := Nat.mod_eq_of_lt (by omega)
          have hsym := hvk (n - k) (by omega) (by omega) (by omega) (by omega)
          simpa [hmod, show n - (n - k) = k by omega] using (congr_arg star hsym).symm
  · intro hmod
    refine ⟨?_, fun h2 ↦ ?_, fun k hk1 hk2 hkn hnk ↦ ?_⟩
    · have h0 := hmod ⟨0, NeZero.pos n⟩
      simp only [Nat.sub_zero, Nat.mod_self] at h0; exact Complex.conj_eq_iff_im.mp h0.symm
    · have hh := hmod ⟨n / 2, h2⟩
      have hidx : (⟨(n - (⟨n / 2, h2⟩ : Fin n).1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) =
          ⟨n / 2, h2⟩ :=
        Fin.ext (by dsimp; rw [show n - n / 2 = n / 2 by omega, Nat.mod_eq_of_lt h2])
      rw [hidx] at hh; exact Complex.conj_eq_iff_im.mp hh.symm
    · simpa [Nat.mod_eq_of_lt hnk] using hmod ⟨k, hkn⟩

/-- For odd $n$, `IsConjSymmOdd v` is equivalent to modular conjugate symmetry
$v_k = \overline{v_{(n - k) \bmod n}}$ for all $k \in \mathrm{Fin}\, n$. -/
theorem isConjSymmOdd_iff_mod_symm {n : ℕ} [NeZero n] (hn : Odd n) (v : Fin n → ℂ) :
    IsConjSymmOdd v ↔
      ∀ k : Fin n, v k = star (v ⟨(n - k.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩) := by
  obtain ⟨m, hm⟩ := hn
  constructor
  · rintro ⟨hv0, hvk⟩ ⟨k, hk⟩
    by_cases hk0 : k = 0
    · subst hk0; simp only [Nat.sub_zero, Nat.mod_self]; exact (Complex.conj_eq_iff_im.mpr hv0).symm
    · by_cases hkl : k ≤ (n + 1) / 2
      · simpa [Nat.mod_eq_of_lt (by omega : n - k < n)] using hvk k (by omega) hkl hk (by omega)
      · have hsym := hvk (n - k) (by omega) (by omega) (by omega) (by omega)
        simpa [Nat.mod_eq_of_lt (by omega : n - k < n), show n - (n - k) = k by omega] using
          (congr_arg star hsym).symm
  · intro hmod
    refine ⟨?_, fun k hk1 hk2 hkn hnk ↦ ?_⟩
    · have h0 := hmod ⟨0, NeZero.pos n⟩
      simp only [Nat.sub_zero, Nat.mod_self] at h0; exact Complex.conj_eq_iff_im.mp h0.symm
    · simpa [Nat.mod_eq_of_lt hnk] using hmod ⟨k, hkn⟩

private lemma dftOmega_pow_neg_fin {n : ℕ} [NeZero n] (k : Fin n) (j : ℕ) :
    dftOmega n ^ (((-k : Fin n) : ℕ) * j) = star (dftOmega n) ^ (k.1 * j) := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  by_cases hk0 : k.1 = 0
  · have hk : k = 0 := Fin.ext hk0; subst hk; simp
  · have hneg : ((-k : Fin n) : ℕ) = n - k.1 := by
      rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega)]
    rw [hneg, dftOmega_pow, star_dftOmega_pow, Nat.cast_mul, Nat.cast_sub k.2.le,
      show -Complex.I * (2 * Real.pi * (((n : ℂ) - (k.1 : ℂ)) * (j : ℂ)) / (n : ℂ)) =
        Complex.I * (2 * Real.pi * ((k.1 * j : ℕ) : ℂ) / (n : ℂ)) +
          ((- (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hnc]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma mod_symm_iff_idftVec_im_eq_zero {n : ℕ} [NeZero n] (v : Fin n → ℂ) :
    (∀ k : Fin n, v k = star (v ⟨(n - k.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩)) ↔
      ∀ j : Fin n, (idftVec v j).im = 0 := by
  have hfin_neg (k : Fin n) : (⟨(n - k.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = -k :=
    Fin.ext (Fin.val_neg' k).symm
  have hsqrt : star (1 / Real.sqrt n : ℂ) = (1 / Real.sqrt n : ℂ) := by simp [RCLike.star_def]
  simp_rw [hfin_neg]
  constructor
  · intro hsym j
    apply Complex.conj_eq_iff_im.mp
    change star (idftVec v j) = idftVec v j
    rw [idftVec_apply, star_mul', star_sum, hsqrt]; congr 1
    rw [← Equiv.sum_comp (Equiv.neg (Fin n))
      (fun k : Fin n ↦ star (star (dftOmega n) ^ (k.1 * j.1) * v k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Equiv.neg_apply, star_mul', star_pow, star_star, (hsym k).symm,
      dftOmega_pow_neg_fin k j.1]
  · intro him k
    have hv : v = dftVec (fun j ↦ ((idftVec v j).re : ℂ)) := by
      conv_lhs => rw [← dftVec_idftVec v]
      congr 1; ext j
      exact Complex.ext (Complex.ofReal_re _).symm ((him j).trans (Complex.ofReal_im _).symm)
    rw [hv, dftVec_apply, dftVec_apply, star_mul', star_sum, hsqrt]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hxj : star (((idftVec v j).re : ℂ)) = ((idftVec v j).re : ℂ) := by simp [RCLike.star_def]
    have hneg := dftOmega_pow_neg_fin (-k) j.1
    rw [neg_neg] at hneg
    rw [star_mul', star_pow, hxj, Nat.mul_comm j.1 k.1, hneg, Nat.mul_comm j.1 (-k).1]

/-- For even $n$, `IsConjSymmEven v` holds if and only if $\mathrm{IDFT}(\boldsymbol{v})$ has
vanishing imaginary part in every coordinate. -/
theorem isConjSymmEven_iff_idftVec_im_eq_zero {n : ℕ} [NeZero n] (hn : Even n) (v : Fin n → ℂ) :
    IsConjSymmEven v ↔ ∀ j : Fin n, (idftVec v j).im = 0 :=
  (isConjSymmEven_iff_mod_symm hn v).trans (mod_symm_iff_idftVec_im_eq_zero v)

/-- For even $n$, `IsConjSymmEven v` holds if and only if $\boldsymbol{v}$ is the 1D DFT of a real
signal $\boldsymbol{x} \in \mathbb{R}^n$. -/
theorem isConjSymmEven_iff_exists_real_dftVec {n : ℕ} [NeZero n] (hn : Even n) (v : Fin n → ℂ) :
    IsConjSymmEven v ↔ ∃ x : Fin n → ℝ, dftVec (fun j ↦ (x j : ℂ)) = v := by
  rw [isConjSymmEven_iff_idftVec_im_eq_zero hn]
  constructor
  · intro him
    refine ⟨fun j ↦ (idftVec v j).re, ?_⟩
    have hre : (fun j : Fin n ↦ ((idftVec v j).re : ℂ)) = idftVec v :=
      funext fun j ↦ Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (him j).symm)
    rw [hre, dftVec_idftVec]
  · rintro ⟨x, rfl⟩ j; rw [idftVec_dftVec]; exact Complex.ofReal_im _

/-- The DFT of any real vector of even positive length lies in the conjugate-symmetric subspace. -/
theorem isConjSymmEven_dftVec_ofReal {n : ℕ} [NeZero n] (hn : Even n) (x : Fin n → ℝ) :
    IsConjSymmEven (dftVec (fun j ↦ (x j : ℂ))) :=
  (isConjSymmEven_iff_exists_real_dftVec hn _).mpr ⟨x, rfl⟩

/-! ### 3. Real-Domain Bijection $B, B^H$ and Real Orthogonal Matrix $A = C^H B^H$ -/

/-- An even positive natural number satisfies $2 \le n$. -/
theorem two_le_of_even_pos {n : ℕ} [NeZero n] (hn : Even n) : 2 ≤ n := by
  obtain ⟨m, rfl⟩ := hn; have := NeZero.pos (m + m); omega

/-- An even positive natural number satisfies $1 < n$. -/
theorem one_lt_of_even_pos {n : ℕ} [NeZero n] (hn : Even n) : 1 < n := by
  have := two_le_of_even_pos hn; omega

/-- For even $n$, $2 (n / 2) = n$. -/
theorem two_mul_div_two_of_even {n : ℕ} (hn : Even n) : 2 * (n / 2) = n := by
  obtain ⟨m, rfl⟩ := hn; omega

/-- Unitary frequency-to-real basis-change matrix $B \in \mathbb{C}^{n \times n}$ mapping
conjugate-symmetric DFT vectors $\boldsymbol{v} \in \mathcal{F}$ to real coordinate vectors
$\boldsymbol{\beta} \in \mathbb{R}^n$. -/
noncomputable def dftToRealMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then if j.1 = 0 then 1 else 0
    else if i.1 = 1 then if j.1 = n / 2 then 1 else 0
    else if i.1 ≤ n / 2 then
      if j.1 = i.1 - 1 ∨ j.1 = n - (i.1 - 1) then (1 / Real.sqrt 2 : ℂ) else 0
    else
      if j.1 = i.1 - n / 2 then -Complex.I / Real.sqrt 2
      else if j.1 = n - (i.1 - n / 2) then Complex.I / Real.sqrt 2 else 0

theorem dftToRealMatrix_def (n : ℕ) :
    dftToRealMatrix n = Matrix.of fun i j ↦
      if i.1 = 0 then if j.1 = 0 then 1 else 0
      else if i.1 = 1 then if j.1 = n / 2 then 1 else 0
      else if i.1 ≤ n / 2 then
        if j.1 = i.1 - 1 ∨ j.1 = n - (i.1 - 1) then (1 / Real.sqrt 2 : ℂ) else 0
      else
        if j.1 = i.1 - n / 2 then -Complex.I / Real.sqrt 2
        else if j.1 = n - (i.1 - n / 2) then Complex.I / Real.sqrt 2 else 0 := rfl

@[simp, grind =] theorem dftToRealMatrix_apply (n : ℕ) (i j : Fin n) :
    dftToRealMatrix n i j =
      if i.1 = 0 then if j.1 = 0 then 1 else 0
      else if i.1 = 1 then if j.1 = n / 2 then 1 else 0
      else if i.1 ≤ n / 2 then
        if j.1 = i.1 - 1 ∨ j.1 = n - (i.1 - 1) then (1 / Real.sqrt 2 : ℂ) else 0
      else
        if j.1 = i.1 - n / 2 then -Complex.I / Real.sqrt 2
        else if j.1 = n - (i.1 - n / 2) then Complex.I / Real.sqrt 2 else 0 := rfl

private lemma sum_pair_fin {n : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin n → α)
    {a b : Fin n} (hab : a ≠ b) (hzero : ∀ j : Fin n, j ≠ a → j ≠ b → f j = 0) :
    ∑ j : Fin n, f j = f a + f b := by
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin n))) (fun j _ hj ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hzero j hj.1 hj.2), Finset.sum_pair hab]

/-- Row-wise formula for `dftToRealMatrix n *ᵥ w` when $n$ is even and positive. -/
theorem dftToRealMatrix_mulVec_apply {n : ℕ} [NeZero n] (hn : Even n)
    (w : Fin n → ℂ) (i : Fin n) :
    (dftToRealMatrix n *ᵥ w) i =
      if hi0 : i.1 = 0 then w ⟨0, NeZero.pos n⟩
      else if hi1 : i.1 = 1 then w ⟨n / 2, by have := two_le_of_even_pos hn; omega⟩
      else if hile : i.1 ≤ n / 2 then
        (1 / Real.sqrt 2 : ℂ) * (w ⟨i.1 - 1, by omega⟩ + w ⟨n - (i.1 - 1), by omega⟩)
      else
        (-Complex.I / Real.sqrt 2) * w ⟨i.1 - n / 2, by omega⟩ +
          (Complex.I / Real.sqrt 2) *
            w ⟨n - (i.1 - n / 2), by have := two_mul_div_two_of_even hn; omega⟩ := by
  have h2 : 2 ≤ n := two_le_of_even_pos hn
  have h2m : 2 * (n / 2) = n := two_mul_div_two_of_even hn
  rw [Matrix.mulVec, dotProduct]
  split_ifs with hi0 hi1 hile
  · rw [Finset.sum_eq_single ⟨0, NeZero.pos n⟩]
    · simp [dftToRealMatrix_apply, hi0]
    · intro j _ hj0; simp [dftToRealMatrix_apply, hi0, show j.1 ≠ 0 from fun h ↦ hj0 (Fin.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single ⟨n / 2, by omega⟩]
    · simp [dftToRealMatrix_apply, hi1]
    · intro j _ hjh
      simp [dftToRealMatrix_apply, hi1, show j.1 ≠ n / 2 from fun h ↦ hjh (Fin.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · set a : Fin n := ⟨i.1 - 1, by omega⟩
    set b : Fin n := ⟨n - (i.1 - 1), by omega⟩
    have hab : a ≠ b := fun h ↦ by have := congr_arg Fin.val h; dsimp [a, b] at this; omega
    rw [sum_pair_fin _ hab (fun j hja hjb ↦ by
      simp [dftToRealMatrix_apply, hi0, hi1, hile, show j.1 ≠ i.1 - 1 from fun h ↦ hja (Fin.ext h),
        show j.1 ≠ n - (i.1 - 1) from fun h ↦ hjb (Fin.ext h)])]
    simp only [dftToRealMatrix_apply, hi0, hi1, hile, a, b, true_or, or_true, ↓reduceIte]; ring
  · set a : Fin n := ⟨i.1 - n / 2, by omega⟩
    set b : Fin n := ⟨n - (i.1 - n / 2), by omega⟩
    have hab : a ≠ b := fun h ↦ by
      have hv := congr_arg Fin.val h; dsimp [a, b] at hv; have := i.2; omega
    rw [sum_pair_fin _ hab (fun j hja hjb ↦ by
      simp [dftToRealMatrix_apply, hi0, hi1, hile,
        show j.1 ≠ i.1 - n / 2 from fun h ↦ hja (Fin.ext h),
        show j.1 ≠ n - (i.1 - n / 2) from fun h ↦ hjb (Fin.ext h)])]
    have hb_miss : b.1 ≠ i.1 - n / 2 := by
      change n - (i.1 - n / 2) ≠ i.1 - n / 2; have := i.2; omega
    simp [dftToRealMatrix_apply, hi0, hi1, hile, a, b, hb_miss]

private lemma dftToRealMatrix_col_zero {n : ℕ} [NeZero n] (hn : Even n) (i : Fin n) :
    dftToRealMatrix n i ⟨0, NeZero.pos n⟩ = if i.1 = 0 then 1 else 0 := by
  have := two_mul_div_two_of_even hn; have := two_le_of_even_pos hn; have := i.2
  simp only [dftToRealMatrix_apply]; split_ifs <;> first | omega | rfl

private lemma dftToRealMatrix_col_half {n : ℕ} [NeZero n] (hn : Even n) (i : Fin n) :
    dftToRealMatrix n i ⟨n / 2, by have := two_le_of_even_pos hn; omega⟩ =
      if i.1 = 1 then 1 else 0 := by
  have := two_mul_div_two_of_even hn; have := two_le_of_even_pos hn; have := i.2
  simp only [dftToRealMatrix_apply]; split_ifs <;> first | omega | rfl

private lemma dftToRealMatrix_col_low {n : ℕ} (hn : Even n) (i : Fin n)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n / 2) :
    dftToRealMatrix n i ⟨k, by omega⟩ =
      if i.1 = k + 1 then (1 / Real.sqrt 2 : ℂ)
      else if i.1 = k + n / 2 then -Complex.I / Real.sqrt 2 else 0 := by
  have := two_mul_div_two_of_even hn; have := i.2
  simp only [dftToRealMatrix_apply]; split_ifs <;> first | omega | rfl

private lemma dftToRealMatrix_col_high {n : ℕ} (hn : Even n) (i : Fin n)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n / 2) :
    dftToRealMatrix n i ⟨n - k, by omega⟩ =
      if i.1 = k + 1 then (1 / Real.sqrt 2 : ℂ)
      else if i.1 = k + n / 2 then Complex.I / Real.sqrt 2 else 0 := by
  have := two_mul_div_two_of_even hn; have := i.2
  simp only [dftToRealMatrix_apply]; split_ifs <;> first | omega | rfl

private lemma one_div_sqrt_two_mul_two : (1 / Real.sqrt 2 : ℂ) * 2 = (Real.sqrt 2 : ℂ) := by
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_ofNat]
  rw [one_div, inv_mul_eq_iff_eq_mul₀ hne, mul_comm]; exact hsq.symm

/-- Right unitarity of $B$: $B B^H = I_n$ for even positive $n$. -/
theorem dftToRealMatrix_mul_conjTranspose (n : ℕ) [NeZero n] (hn : Even n) :
    dftToRealMatrix n * (dftToRealMatrix n)ᴴ = 1 := by
  have h2m : 2 * (n / 2) = n := two_mul_div_two_of_even hn
  have hhalf : (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) * 2 = 1 := by
    rw [mul_assoc, one_div_sqrt_two_mul_two, one_div, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity)))]
  ext i₁ i₂
  have hmul : (dftToRealMatrix n * (dftToRealMatrix n)ᴴ) i₁ i₂ =
      (dftToRealMatrix n *ᵥ fun j ↦ star (dftToRealMatrix n i₂ j)) i₁ := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hmul, dftToRealMatrix_mulVec_apply hn]
  split_ifs with hi0 hi1 hile <;> simp only [Matrix.one_apply, Fin.ext_iff]
  · rw [dftToRealMatrix_col_zero hn i₂]; split_ifs <;> first | omega | simp
  · rw [dftToRealMatrix_col_half hn i₂]; split_ifs <;> first | omega | simp
  · rw [dftToRealMatrix_col_low hn i₂ (by omega) (by omega),
      dftToRealMatrix_col_high hn i₂ (by omega) (by omega)]
    split_ifs
    · simp only [RCLike.star_def, map_div₀, map_one, Complex.conj_ofReal]
      linear_combination hhalf
    · omega
    · omega
    · simp only [RCLike.star_def, map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
    · omega
    · simp
  · have hk2 : i₁.1 - n / 2 < n / 2 := by have := i₁.2; omega
    rw [dftToRealMatrix_col_low hn i₂ (by omega) hk2,
      dftToRealMatrix_col_high hn i₂ (by omega) hk2]
    split_ifs
    · omega
    · simp only [RCLike.star_def, map_div₀, map_one, Complex.conj_ofReal]; ring
    · simp only [RCLike.star_def, map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
      linear_combination (-(1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) * 2) *
        Complex.I_mul_I + hhalf
    · omega
    · omega
    · simp

/-- Membership of $B$ in the complex unitary group for even positive $n$. -/
theorem dftToRealMatrix_mem_unitaryGroup (n : ℕ) [NeZero n] (hn : Even n) :
    dftToRealMatrix n ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (dftToRealMatrix_mul_conjTranspose n hn)

/-- Left unitarity of $B$: $B^H B = I_n$ for even positive $n$. -/
theorem conjTranspose_mul_dftToRealMatrix (n : ℕ) [NeZero n] (hn : Even n) :
    (dftToRealMatrix n)ᴴ * dftToRealMatrix n = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (dftToRealMatrix_mem_unitaryGroup n hn)

/-- Forward real-coordinate mapping $\boldsymbol{v} \mapsto \boldsymbol{\beta} =
[\mathrm{Re}(v_0),\, \mathrm{Re}(v_{n/2}),\, \sqrt{2}\,\mathrm{Re}(v_{1:n/2-1}),\,
\sqrt{2}\,\mathrm{Im}(v_{1:n/2-1})]^\top$. -/
noncomputable def freqToReal {n : ℕ} [NeZero n] (hn : Even n) (v : Fin n → ℂ) : Fin n → ℝ :=
  fun i ↦
    if i = ⟨0, NeZero.pos n⟩ then (v ⟨0, NeZero.pos n⟩).re
    else if i = ⟨1, one_lt_of_even_pos hn⟩ then
      (v ⟨n / 2, Nat.div_lt_self (NeZero.pos n) (by decide)⟩).re
    else if i.1 ≤ n / 2 then Real.sqrt 2 * (v ⟨i.1 - 1, by omega⟩).re
    else Real.sqrt 2 * (v ⟨i.1 - n / 2, by omega⟩).im

theorem freqToReal_def {n : ℕ} [NeZero n] (hn : Even n) (v : Fin n → ℂ) :
    freqToReal hn v = fun i ↦
      if i = ⟨0, NeZero.pos n⟩ then (v ⟨0, NeZero.pos n⟩).re
      else if i = ⟨1, one_lt_of_even_pos hn⟩ then
        (v ⟨n / 2, Nat.div_lt_self (NeZero.pos n) (by decide)⟩).re
      else if i.1 ≤ n / 2 then Real.sqrt 2 * (v ⟨i.1 - 1, by omega⟩).re
      else Real.sqrt 2 * (v ⟨i.1 - n / 2, by omega⟩).im := rfl

@[simp, grind =] theorem freqToReal_apply {n : ℕ} [NeZero n] (hn : Even n) (v : Fin n → ℂ)
    (i : Fin n) :
    freqToReal hn v i =
      if i = ⟨0, NeZero.pos n⟩ then (v ⟨0, NeZero.pos n⟩).re
      else if i = ⟨1, one_lt_of_even_pos hn⟩ then
        (v ⟨n / 2, Nat.div_lt_self (NeZero.pos n) (by decide)⟩).re
      else if i.1 ≤ n / 2 then Real.sqrt 2 * (v ⟨i.1 - 1, by omega⟩).re
      else Real.sqrt 2 * (v ⟨i.1 - n / 2, by omega⟩).im := rfl

/-- Inverse real-to-frequency mapping $\boldsymbol{\beta} \mapsto \boldsymbol{v} \in \mathcal{F}$
reconstructing a conjugate-symmetric DFT vector from its $n$ real coordinates. -/
noncomputable def realToFreq {n : ℕ} [NeZero n] (hn : Even n) (β : Fin n → ℝ) : Fin n → ℂ :=
  fun k ↦
    if k.1 = 0 then (β ⟨0, NeZero.pos n⟩ : ℂ)
    else if hk1 : k.1 < n / 2 then
      (1 / Real.sqrt 2 : ℂ) * ((β ⟨k.1 + 1, by have := two_le_of_even_pos hn; omega⟩ : ℂ) +
        Complex.I * (β ⟨k.1 + n / 2, by omega⟩ : ℂ))
    else if hk2 : k.1 = n / 2 then (β ⟨1, one_lt_of_even_pos hn⟩ : ℂ)
    else star ((1 / Real.sqrt 2 : ℂ) *
      ((β ⟨(n - k.1) + 1, by have := two_mul_div_two_of_even hn; have := k.2; omega⟩ : ℂ) +
        Complex.I *
          (β ⟨(n - k.1) + n / 2, by have := two_mul_div_two_of_even hn; have := k.2; omega⟩ : ℂ)))

theorem realToFreq_def {n : ℕ} [NeZero n] (hn : Even n) (β : Fin n → ℝ) :
    realToFreq hn β = fun k ↦
      if k.1 = 0 then (β ⟨0, NeZero.pos n⟩ : ℂ)
      else if hk1 : k.1 < n / 2 then
        (1 / Real.sqrt 2 : ℂ) * ((β ⟨k.1 + 1, by have := two_le_of_even_pos hn; omega⟩ : ℂ) +
          Complex.I * (β ⟨k.1 + n / 2, by omega⟩ : ℂ))
      else if hk2 : k.1 = n / 2 then (β ⟨1, one_lt_of_even_pos hn⟩ : ℂ)
      else star ((1 / Real.sqrt 2 : ℂ) *
        ((β ⟨(n - k.1) + 1, by have := two_mul_div_two_of_even hn; have := k.2; omega⟩ : ℂ) +
          Complex.I * (β ⟨(n - k.1) + n / 2,
            by have := two_mul_div_two_of_even hn; have := k.2; omega⟩ : ℂ))) := rfl

@[simp, grind =] theorem realToFreq_apply {n : ℕ} [NeZero n] (hn : Even n) (β : Fin n → ℝ)
    (k : Fin n) :
    realToFreq hn β k =
      if k.1 = 0 then (β ⟨0, NeZero.pos n⟩ : ℂ)
      else if hk1 : k.1 < n / 2 then
        (1 / Real.sqrt 2 : ℂ) * ((β ⟨k.1 + 1, by have := two_le_of_even_pos hn; omega⟩ : ℂ) +
          Complex.I * (β ⟨k.1 + n / 2, by omega⟩ : ℂ))
      else if hk2 : k.1 = n / 2 then (β ⟨1, one_lt_of_even_pos hn⟩ : ℂ)
      else star ((1 / Real.sqrt 2 : ℂ) *
        ((β ⟨(n - k.1) + 1, by have := two_mul_div_two_of_even hn; have := k.2; omega⟩ : ℂ) +
          Complex.I * (β ⟨(n - k.1) + n / 2,
            by have := two_mul_div_two_of_even hn; have := k.2; omega⟩ : ℂ))) := rfl

private lemma add_star_self_eq_two_re (z : ℂ) : z + star z = 2 * (z.re : ℂ) := by
  (apply Complex.ext <;> simp [RCLike.star_def]); ring

private lemma sub_star_self_eq_two_I_im (z : ℂ) : z - star z = 2 * Complex.I * (z.im : ℂ) := by
  (apply Complex.ext <;> simp [RCLike.star_def]); ring

/-- On the conjugate-symmetric subspace $\mathcal{F}$, multiplication by $B$ coincides with
`freqToReal`: $B\boldsymbol{v} = \boldsymbol{\beta}$. -/
theorem dftToRealMatrix_mulVec_of_isConjSymmEven {n : ℕ} [NeZero n] (hn : Even n)
    {v : Fin n → ℂ} (hv : IsConjSymmEven v) :
    dftToRealMatrix n *ᵥ v = fun i ↦ (freqToReal hn v i : ℂ) := by
  have h2m : 2 * (n / 2) = n := two_mul_div_two_of_even hn
  ext i; rw [dftToRealMatrix_mulVec_apply hn, freqToReal_apply]
  simp only [show (i = ⟨0, NeZero.pos n⟩) ↔ (i.1 = 0) from Fin.ext_iff,
    show (i = ⟨1, one_lt_of_even_pos hn⟩) ↔ (i.1 = 1) from Fin.ext_iff]
  split_ifs with hi0 hi1 hile
  · exact Complex.ext (Complex.ofReal_re _).symm (hv.1.trans (Complex.ofReal_im _).symm)
  · have hhlt : n / 2 < n := Nat.div_lt_self (NeZero.pos n) (by decide)
    exact Complex.ext (Complex.ofReal_re _).symm ((hv.2.1 hhlt).trans (Complex.ofReal_im _).symm)
  · have hsym : v ⟨n - (i.1 - 1), by omega⟩ = star (v ⟨i.1 - 1, by omega⟩) :=
      ((congr_arg star (hv.2.2 (i.1 - 1) (by omega) (by omega) (by omega) (by omega))).trans
        (star_star _)).symm
    rw [hsym, add_star_self_eq_two_re, Complex.ofReal_mul, ← mul_assoc, one_div_sqrt_two_mul_two]
  · have hk_lt : i.1 - n / 2 < n / 2 := by have := i.2; omega
    have hsym : v ⟨n - (i.1 - n / 2), by omega⟩ = star (v ⟨i.1 - n / 2, by omega⟩) :=
      ((congr_arg star (hv.2.2 (i.1 - n / 2) (by omega) hk_lt (by omega) (by omega))).trans
        (star_star _)).symm
    have hII : (-Complex.I) * (2 * Complex.I) = (2 : ℂ) := by
      linear_combination -2 * Complex.I_mul_I
    rw [hsym, Complex.ofReal_mul]
    calc
      -Complex.I / (Real.sqrt 2 : ℂ) * v ⟨i.1 - n / 2, by omega⟩ +
          Complex.I / (Real.sqrt 2 : ℂ) * star (v ⟨i.1 - n / 2, by omega⟩) =
          (1 / Real.sqrt 2 : ℂ) * ((-Complex.I) *
            (v ⟨i.1 - n / 2, by omega⟩ - star (v ⟨i.1 - n / 2, by omega⟩))) := by ring
      _ = ((1 / Real.sqrt 2 : ℂ) * 2) * ((v ⟨i.1 - n / 2, by omega⟩).im : ℂ) := by
        rw [sub_star_self_eq_two_I_im,
          show (-Complex.I) * (2 * Complex.I * ((v ⟨i.1 - n / 2, by omega⟩).im : ℂ)) =
            ((-Complex.I) * (2 * Complex.I)) * ((v ⟨i.1 - n / 2, by omega⟩).im : ℂ) by ring,
          hII]; ring
      _ = (Real.sqrt 2 : ℂ) * ((v ⟨i.1 - n / 2, by omega⟩).im : ℂ) := by
        rw [one_div_sqrt_two_mul_two]

/-- Every vector reconstructed by `realToFreq` belongs to the conjugate-symmetric subspace
$\mathcal{F}$. -/
theorem isConjSymmEven_realToFreq {n : ℕ} [NeZero n] (hn : Even n) (β : Fin n → ℝ) :
    IsConjSymmEven (realToFreq hn β) := by
  have h2m : 2 * (n / 2) = n := two_mul_div_two_of_even hn
  refine ⟨by simp [realToFreq_apply], fun h2 ↦ ?_, fun k hk1 hk2 hkn hnk ↦ ?_⟩
  · simp [realToFreq_apply, show n / 2 ≠ 0 by have := two_le_of_even_pos hn; omega]
  · simp only [realToFreq_apply, show k ≠ 0 by omega, hk2, show n - k ≠ 0 by omega,
      show ¬ (n - k < n / 2) by omega, show n - k ≠ n / 2 by omega, ↓reduceDIte, ↓reduceIte,
      star_star]
    congr 2 <;> simp [show n - (n - k) = k by omega]

/-- `freqToReal` is a left inverse to `realToFreq` on $\mathbb{R}^n$. -/
@[simp] theorem freqToReal_realToFreq {n : ℕ} [NeZero n] (hn : Even n) (β : Fin n → ℝ) :
    freqToReal hn (realToFreq hn β) = β := by
  have h2 : 2 ≤ n := two_le_of_even_pos hn
  have h2m : 2 * (n / 2) = n := two_mul_div_two_of_even hn
  have hs2 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))
  have h12 : (1 / Real.sqrt 2 : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [one_div]
  ext i; rw [freqToReal_apply]
  split_ifs with hi0 hi1 hile
  · subst hi0; simp [realToFreq_apply]
  · subst hi1; simp [realToFreq_apply, show n / 2 ≠ 0 by omega]
  · have hi0v : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    have hi1v : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
    have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    simp only [realToFreq_apply, show i.1 - 1 ≠ 0 by omega, show i.1 - 1 < n / 2 by omega,
      ↓reduceDIte, ↓reduceIte, hidx, h12, Complex.re_ofReal_mul]
    rw [show ((β i : ℂ) + Complex.I * (β ⟨i.1 - 1 + n / 2, by omega⟩ : ℂ)).re = β i by simp,
      ← mul_assoc, hs2, one_mul]
  · have hk1 : i.1 - n / 2 < n / 2 := by have := i.2; omega
    have hidx : (⟨i.1 - n / 2 + n / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    simp only [realToFreq_apply, show i.1 - n / 2 ≠ 0 by omega, hk1, ↓reduceDIte, ↓reduceIte,
      hidx, h12, Complex.im_ofReal_mul]
    rw [show ((β ⟨i.1 - n / 2 + 1, by omega⟩ : ℂ) + Complex.I * (β i : ℂ)).im = β i by simp,
      ← mul_assoc, hs2, one_mul]

/-- For every $\boldsymbol{\beta} \in \mathbb{R}^n$, `realToFreq` coincides with adjoint matrix
multiplication $\boldsymbol{v} = B^H \boldsymbol{\beta}$. -/
theorem realToFreq_eq_conjTranspose_dftToRealMatrix_mulVec {n : ℕ} [NeZero n] (hn : Even n)
    (β : Fin n → ℝ) :
    realToFreq hn β = (dftToRealMatrix n)ᴴ *ᵥ fun i ↦ (β i : ℂ) := by
  have hmul : dftToRealMatrix n *ᵥ realToFreq hn β = fun i ↦ (β i : ℂ) := by
    rw [dftToRealMatrix_mulVec_of_isConjSymmEven hn (isConjSymmEven_realToFreq hn β),
      freqToReal_realToFreq hn β]
  rw [← hmul, Matrix.mulVec_mulVec, conjTranspose_mul_dftToRealMatrix n hn, Matrix.one_mulVec]

/-- `realToFreq` is a left inverse to `freqToReal` on the conjugate-symmetric subspace
$\mathcal{F}$. -/
theorem realToFreq_freqToReal {n : ℕ} [NeZero n] (hn : Even n) {v : Fin n → ℂ}
    (hv : IsConjSymmEven v) :
    realToFreq hn (freqToReal hn v) = v := by
  rw [realToFreq_eq_conjTranspose_dftToRealMatrix_mulVec,
    ← dftToRealMatrix_mulVec_of_isConjSymmEven hn hv, Matrix.mulVec_mulVec,
    conjTranspose_mul_dftToRealMatrix n hn, Matrix.one_mulVec]

/-- Real linear equivalence $\mathcal{F} \simeq_{\mathbb{R}} \mathbb{R}^n$ induced by
`freqToReal` and `realToFreq` for even positive $n$. -/
noncomputable def conjSymmEquivReal (n : ℕ) [NeZero n] (hn : Even n) :
    conjSymmSubspaceEven n ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun v := freqToReal hn v.1
  map_add' v w := by
    ext i; simp only [Submodule.coe_add, Pi.add_apply, freqToReal_apply]
    split_ifs <;> simp <;> ring
  map_smul' c v := by
    ext i; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      freqToReal_apply]; split_ifs <;> simp [Complex.real_smul] <;> ring
  invFun β := ⟨realToFreq hn β, isConjSymmEven_realToFreq hn β⟩
  left_inv v := Subtype.ext (realToFreq_freqToReal hn v.2)
  right_inv β := freqToReal_realToFreq hn β

@[simp] theorem conjSymmEquivReal_apply {n : ℕ} [NeZero n] (hn : Even n)
    (v : conjSymmSubspaceEven n) : conjSymmEquivReal n hn v = freqToReal hn v.1 := rfl

@[simp] theorem conjSymmEquivReal_symm_apply_coe {n : ℕ} [NeZero n] (hn : Even n)
    (β : Fin n → ℝ) : ((conjSymmEquivReal n hn).symm β : Fin n → ℂ) = realToFreq hn β := rfl

/-- Global zero-equivalence on $\mathcal{F}$: $\boldsymbol{\beta} = 0 \iff \boldsymbol{v} = 0$. -/
theorem freqToReal_eq_zero_iff {n : ℕ} [NeZero n] (hn : Even n) {v : Fin n → ℂ}
    (hv : IsConjSymmEven v) : freqToReal hn v = 0 ↔ v = 0 :=
  ⟨fun h0 ↦ by rw [← realToFreq_freqToReal hn hv, h0]; ext k; simp [realToFreq_apply],
   fun h0 ↦ by subst h0; ext i; simp [freqToReal_apply]⟩

@[simp] theorem realToFreq_eq_zero_iff {n : ℕ} [NeZero n] (hn : Even n) (β : Fin n → ℝ) :
    realToFreq hn β = 0 ↔ β = 0 :=
  ⟨fun h0 ↦ by rw [← freqToReal_realToFreq hn β, h0]; ext i; simp [freqToReal_apply],
   fun h0 ↦ by subst h0; ext k; simp [realToFreq_apply]⟩

/-- Zero-frequency support correspondence: $\beta_0 = 0 \iff v_0 = 0$ for
$\boldsymbol{v} \in \mathcal{F}$. -/
theorem freqToReal_zero_eq_zero_iff {n : ℕ} [NeZero n] (hn : Even n) {v : Fin n → ℂ}
    (hv : IsConjSymmEven v) :
    freqToReal hn v ⟨0, NeZero.pos n⟩ = 0 ↔ v ⟨0, NeZero.pos n⟩ = 0 := by
  rw [freqToReal_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Complex.ext_iff, hv.1]; simp

/-- Nyquist-frequency support correspondence: $\beta_1 = 0 \iff v_{n/2} = 0$ for
$\boldsymbol{v} \in \mathcal{F}$. -/
theorem freqToReal_one_eq_zero_iff {n : ℕ} [NeZero n] (hn : Even n) {v : Fin n → ℂ}
    (hv : IsConjSymmEven v) :
    freqToReal hn v ⟨1, one_lt_of_even_pos hn⟩ = 0 ↔
      v ⟨n / 2, Nat.div_lt_self (NeZero.pos n) (by decide)⟩ = 0 := by
  have h10 : (⟨1, one_lt_of_even_pos hn⟩ : Fin n) ≠ ⟨0, NeZero.pos n⟩ :=
    fun h ↦ by simpa using congr_arg Fin.val h
  simp only [freqToReal_apply, h10, ↓reduceIte, Complex.ext_iff,
    hv.2.1 (Nat.div_lt_self (NeZero.pos n) (by decide)), Complex.zero_re, Complex.zero_im, and_true]

/-- Paired harmonic support correspondence: for $1 \le k < n / 2$, both real coordinates
$\beta_{k+1}$ and $\beta_{k + n/2}$ vanish if and only if $v_k = 0$. -/
theorem freqToReal_pair_eq_zero_iff {n : ℕ} [NeZero n] (hn : Even n) (v : Fin n → ℂ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n / 2) :
    (freqToReal hn v ⟨k + 1, by have := two_le_of_even_pos hn; omega⟩ = 0 ∧
      freqToReal hn v ⟨k + n / 2, by omega⟩ = 0) ↔
      v ⟨k, by omega⟩ = 0 := by
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have ha0 : (⟨k + 1, by have := two_le_of_even_pos hn; omega⟩ : Fin n) ≠ ⟨0, NeZero.pos n⟩ :=
    fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
  have ha1 :
      (⟨k + 1, by have := two_le_of_even_pos hn; omega⟩ : Fin n) ≠ ⟨1, one_lt_of_even_pos hn⟩ :=
    fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
  have hb0 : (⟨k + n / 2, by omega⟩ : Fin n) ≠ ⟨0, NeZero.pos n⟩ :=
    fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
  have hb1 : (⟨k + n / 2, by omega⟩ : Fin n) ≠ ⟨1, one_lt_of_even_pos hn⟩ :=
    fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
  simp only [freqToReal_apply, ha0, ha1, show k + 1 ≤ n / 2 by omega, hb0, hb1,
    show ¬ (k + n / 2 ≤ n / 2) by omega, ↓reduceIte, mul_eq_zero, hsqrt2, false_or,
    Nat.add_sub_cancel, Complex.ext_iff, Complex.zero_re, Complex.zero_im]

/-- Real $n \times n$ orthogonal synthesis matrix $A$ representing
$\mathrm{IDFT}(B^H \boldsymbol{\beta})$ directly on $\mathbb{R}^n$. -/
noncomputable def realIdftMatrix (n : ℕ) [NeZero n] (hn : Even n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k c ↦
    if c = ⟨0, NeZero.pos n⟩ then 1 / Real.sqrt n
    else if c = ⟨1, one_lt_of_even_pos hn⟩ then (1 / Real.sqrt n) * (-1 : ℝ) ^ k.1
    else if c.1 ≤ n / 2 then
      (1 / Real.sqrt n) * (Real.sqrt 2 * (star (dftOmega n) ^ ((c.1 - 1) * k.1)).re)
    else -(1 / Real.sqrt n) * (Real.sqrt 2 * (star (dftOmega n) ^ ((c.1 - n / 2) * k.1)).im)

theorem realIdftMatrix_def (n : ℕ) [NeZero n] (hn : Even n) :
    realIdftMatrix n hn = Matrix.of fun k c ↦
      if c = ⟨0, NeZero.pos n⟩ then 1 / Real.sqrt n
      else if c = ⟨1, one_lt_of_even_pos hn⟩ then (1 / Real.sqrt n) * (-1 : ℝ) ^ k.1
      else if c.1 ≤ n / 2 then
        (1 / Real.sqrt n) * (Real.sqrt 2 * (star (dftOmega n) ^ ((c.1 - 1) * k.1)).re)
      else -(1 / Real.sqrt n) *
        (Real.sqrt 2 * (star (dftOmega n) ^ ((c.1 - n / 2) * k.1)).im) := rfl

@[simp, grind =] theorem realIdftMatrix_apply (n : ℕ) [NeZero n] (hn : Even n) (k c : Fin n) :
    realIdftMatrix n hn k c =
      if c = ⟨0, NeZero.pos n⟩ then 1 / Real.sqrt n
      else if c = ⟨1, one_lt_of_even_pos hn⟩ then (1 / Real.sqrt n) * (-1 : ℝ) ^ k.1
      else if c.1 ≤ n / 2 then
        (1 / Real.sqrt n) * (Real.sqrt 2 * (star (dftOmega n) ^ ((c.1 - 1) * k.1)).re)
      else -(1 / Real.sqrt n) *
        (Real.sqrt 2 * (star (dftOmega n) ^ ((c.1 - n / 2) * k.1)).im) := rfl

theorem star_dftOmega_pow_re (n m : ℕ) :
    (star (dftOmega n) ^ m).re = Real.cos (2 * Real.pi * m / n) := by
  rw [star_dftOmega_pow, show Complex.I * (2 * Real.pi * (m : ℂ) / (n : ℂ)) =
      ((2 * Real.pi * (m : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

theorem star_dftOmega_pow_im (n m : ℕ) :
    (star (dftOmega n) ^ m).im = Real.sin (2 * Real.pi * m / n) := by
  rw [star_dftOmega_pow, show Complex.I * (2 * Real.pi * (m : ℂ) / (n : ℂ)) =
      ((2 * Real.pi * (m : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]

theorem realIdftMatrix_apply_cos {n : ℕ} [NeZero n] (hn : Even n) (k : Fin n)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < n / 2) :
    realIdftMatrix n hn k ⟨j + 1, by have := two_le_of_even_pos hn; omega⟩ =
      (Real.sqrt 2 / Real.sqrt n) * Real.cos (2 * Real.pi * (j * k.1) / n) := by
  have hc0 : (⟨j + 1, by have := two_le_of_even_pos hn; omega⟩ : Fin n) ≠ ⟨0, NeZero.pos n⟩ :=
    fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
  have hc1 :
      (⟨j + 1, by have := two_le_of_even_pos hn; omega⟩ : Fin n) ≠ ⟨1, one_lt_of_even_pos hn⟩ :=
    fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
  simp only [realIdftMatrix_apply, hc0, hc1, show j + 1 ≤ n / 2 by omega, ↓reduceIte,
    Nat.add_sub_cancel, star_dftOmega_pow_re, Nat.cast_mul]; ring

theorem realIdftMatrix_apply_sin {n : ℕ} [NeZero n] (hn : Even n) (k : Fin n)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < n / 2) :
    realIdftMatrix n hn k ⟨j + n / 2, by omega⟩ =
      -(Real.sqrt 2 / Real.sqrt n) * Real.sin (2 * Real.pi * (j * k.1) / n) := by
  have hc0 : (⟨j + n / 2, by omega⟩ : Fin n) ≠ ⟨0, NeZero.pos n⟩ :=
    fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
  have hc1 : (⟨j + n / 2, by omega⟩ : Fin n) ≠ ⟨1, one_lt_of_even_pos hn⟩ :=
    fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
  simp only [realIdftMatrix_apply, hc0, hc1, show ¬ (j + n / 2 ≤ n / 2) by omega, ↓reduceIte,
    Nat.add_sub_cancel, star_dftOmega_pow_im, Nat.cast_mul]; ring

private lemma star_dftOmega_pow_sub_mul {n : ℕ} [NeZero n] {m : ℕ} (hm : m < n) (k : ℕ) :
    star (dftOmega n) ^ ((n - m) * k) = star (star (dftOmega n) ^ (m * k)) := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [star_dftOmega_pow, star_dftOmega_pow, RCLike.star_def, ← Complex.exp_conj,
    show starRingEnd ℂ (Complex.I * (2 * Real.pi * ((m * k : ℕ) : ℂ) / (n : ℂ))) =
      -Complex.I * (2 * Real.pi * ((m * k : ℕ) : ℂ) / (n : ℂ)) by
      simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat],
    Nat.cast_mul, Nat.cast_sub hm.le,
    show Complex.I * (2 * Real.pi * (((n : ℂ) - (m : ℂ)) * (k : ℂ)) / (n : ℂ)) =
      -Complex.I * (2 * Real.pi * ((m * k : ℕ) : ℂ) / (n : ℂ)) +
        (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hnc]; ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Exact matrix factorization $A = C^H B^H$ over $\mathbb{C}$. -/
theorem map_ofReal_realIdftMatrix (n : ℕ) [NeZero n] (hn : Even n) :
    (realIdftMatrix n hn).map Complex.ofReal = (dftMatrix n)ᴴ * (dftToRealMatrix n)ᴴ := by
  have h2m : 2 * (n / 2) = n := two_mul_div_two_of_even hn
  ext k c
  have hadj : ((dftMatrix n)ᴴ * (dftToRealMatrix n)ᴴ) k c =
      star ((dftToRealMatrix n *ᵥ fun j ↦ dftMatrix n j k) c) := by
    rw [← Matrix.conjTranspose_mul, Matrix.conjTranspose_apply, Matrix.mul_apply,
      Matrix.mulVec, dotProduct]
  rw [Matrix.map_apply, hadj, dftToRealMatrix_mulVec_apply hn, realIdftMatrix_apply]
  simp only [show (c = ⟨0, NeZero.pos n⟩) ↔ (c.1 = 0) from Fin.ext_iff,
    show (c = ⟨1, one_lt_of_even_pos hn⟩) ↔ (c.1 = 1) from Fin.ext_iff]
  have hstar_dft (j : Fin n) :
      star (dftMatrix n j k) = (1 / Real.sqrt n : ℂ) * star (dftOmega n) ^ (j.1 * k.1) := by
    rw [← Matrix.conjTranspose_apply, conjTranspose_dftMatrix_apply]
  split_ifs with hc0 hc1 hcle
  · rw [hstar_dft]; simp
  · rw [hstar_dft, star_dftOmega_pow_half_mul hn k.1]; push_cast; rfl
  · rw [star_mul', star_add, hstar_dft, hstar_dft,
      star_dftOmega_pow_sub_mul (by omega : c.1 - 1 < n) k.1]
    set z : ℂ := star (dftOmega n) ^ ((c.1 - 1) * k.1)
    rw [show star (1 / Real.sqrt 2 : ℂ) = (1 / Real.sqrt 2 : ℂ) by simp [RCLike.star_def]]
    push_cast
    calc
      (1 / Real.sqrt n : ℂ) * ((Real.sqrt 2 : ℂ) * (z.re : ℂ)) =
          (1 / Real.sqrt n : ℂ) * (((1 / Real.sqrt 2 : ℂ) * 2) * (z.re : ℂ)) := by
        rw [one_div_sqrt_two_mul_two]
      _ = (1 / Real.sqrt 2 : ℂ) * ((1 / Real.sqrt n : ℂ) * z +
            (1 / Real.sqrt n : ℂ) * star z) := by
        linear_combination -(1 / Real.sqrt n : ℂ) * (1 / Real.sqrt 2 : ℂ) *
          add_star_self_eq_two_re z
  · rw [star_add, star_mul', star_mul', hstar_dft, hstar_dft,
      star_dftOmega_pow_sub_mul (by have := c.2; omega : c.1 - n / 2 < n) k.1]
    set z : ℂ := star (dftOmega n) ^ ((c.1 - n / 2) * k.1)
    have hII : Complex.I * (2 * Complex.I) = (-2 : ℂ) := by
      linear_combination 2 * Complex.I_mul_I
    rw [show star (-Complex.I / Real.sqrt 2 : ℂ) = Complex.I / Real.sqrt 2 by
        simp [RCLike.star_def],
      show star (Complex.I / Real.sqrt 2 : ℂ) = -Complex.I / Real.sqrt 2 by
        simp [RCLike.star_def]]
    push_cast
    calc
      -(1 / Real.sqrt n : ℂ) * ((Real.sqrt 2 : ℂ) * (z.im : ℂ)) =
          -(1 / Real.sqrt n : ℂ) * (((1 / Real.sqrt 2 : ℂ) * 2) * (z.im : ℂ)) := by
        rw [one_div_sqrt_two_mul_two]
      _ = (1 / Real.sqrt n : ℂ) * (1 / Real.sqrt 2 : ℂ) *
            (Complex.I * (2 * Complex.I * (z.im : ℂ))) := by
        rw [show Complex.I * (2 * Complex.I * (z.im : ℂ)) =
          (Complex.I * (2 * Complex.I)) * (z.im : ℂ) by ring, hII]; ring
      _ = (Complex.I / (Real.sqrt 2 : ℂ)) * ((1 / Real.sqrt n : ℂ) * z) +
          (-Complex.I / (Real.sqrt 2 : ℂ)) * ((1 / Real.sqrt n : ℂ) * star z) := by
        rw [← sub_star_self_eq_two_I_im z]; ring

private lemma map_ofReal_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    (fun i ↦ ((M *ᵥ x) i : ℂ)) = M.map Complex.ofReal *ᵥ fun j ↦ (x j : ℂ) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private lemma map_ofReal_mul {l m n : ℕ} (M : Matrix (Fin l) (Fin m) ℝ)
    (N : Matrix (Fin m) (Fin n) ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

/-- Compatibility of the inverse DFT with the real synthesis matrix:
$\mathrm{IDFT}(B^H \boldsymbol{\beta}) = A \boldsymbol{\beta}$. -/
theorem idftVec_realToFreq {n : ℕ} [NeZero n] (hn : Even n) (β : Fin n → ℝ) :
    idftVec (realToFreq hn β) = fun k ↦ ((realIdftMatrix n hn *ᵥ β) k : ℂ) := by
  rw [idftVec_def, realToFreq_eq_conjTranspose_dftToRealMatrix_mulVec, Matrix.mulVec_mulVec,
    ← map_ofReal_realIdftMatrix n hn, ← map_ofReal_mulVec]

/-- Right orthogonality of the real synthesis matrix: $A A^\top = I_n$. -/
theorem realIdftMatrix_mul_transpose (n : ℕ) [NeZero n] (hn : Even n) :
    realIdftMatrix n hn * (realIdftMatrix n hn)ᵀ = 1 := by
  apply Matrix.ext; intro i j; apply Complex.ofReal_injective
  have hmap_tr : ((realIdftMatrix n hn)ᵀ).map Complex.ofReal =
      ((realIdftMatrix n hn).map Complex.ofReal)ᴴ := by
    ext r s; simp [Matrix.conjTranspose_apply, RCLike.star_def]
  have hprod : ((realIdftMatrix n hn * (realIdftMatrix n hn)ᵀ).map Complex.ofReal) =
      (1 : Matrix (Fin n) (Fin n) ℂ) := by
    calc
      (realIdftMatrix n hn * (realIdftMatrix n hn)ᵀ).map Complex.ofReal =
          (realIdftMatrix n hn).map Complex.ofReal *
            ((realIdftMatrix n hn)ᵀ).map Complex.ofReal :=
        map_ofReal_mul (realIdftMatrix n hn) (realIdftMatrix n hn)ᵀ
      _ = ((dftMatrix n)ᴴ * (dftToRealMatrix n)ᴴ) * ((dftMatrix n)ᴴ * (dftToRealMatrix n)ᴴ)ᴴ := by
        rw [hmap_tr, map_ofReal_realIdftMatrix]
      _ = (dftMatrix n)ᴴ * ((dftToRealMatrix n)ᴴ * dftToRealMatrix n) * dftMatrix n := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by
        rw [conjTranspose_mul_dftToRealMatrix n hn, Matrix.mul_one, conjTranspose_mul_dftMatrix]
  have hentry := congr_fun (congr_fun hprod i) j
  rw [Matrix.map_apply] at hentry; rw [hentry]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Membership of the real synthesis matrix $A$ in $\mathrm{O}(n, \mathbb{R})$. -/
theorem realIdftMatrix_mem_orthogonalGroup (n : ℕ) [NeZero n] (hn : Even n) :
    realIdftMatrix n hn ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (realIdftMatrix_mul_transpose n hn)

/-- Left orthogonality of the real synthesis matrix: $A^\top A = I_n$. -/
theorem transpose_mul_realIdftMatrix (n : ℕ) [NeZero n] (hn : Even n) :
    (realIdftMatrix n hn)ᵀ * realIdftMatrix n hn = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (realIdftMatrix_mem_orthogonalGroup n hn)

/-- Explicit $2 \times 2$ formula for `realIdftMatrix 2`. -/
theorem realIdftMatrix_two_eq (hn : Even 2) :
    realIdftMatrix 2 hn =
      !![1 / Real.sqrt 2, 1 / Real.sqrt 2; 1 / Real.sqrt 2, -(1 / Real.sqrt 2)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [realIdftMatrix_apply]

/-- Explicit $4 \times 4$ formula for `realIdftMatrix 4`. -/
theorem realIdftMatrix_four_eq (hn : Even 4) :
    realIdftMatrix 4 hn =
      !![(1 / 2 : ℝ), 1 / 2, Real.sqrt 2 / 2, 0;
         1 / 2, -(1 / 2), 0, -(Real.sqrt 2 / 2);
         1 / 2, 1 / 2, -(Real.sqrt 2 / 2), 0;
         1 / 2, -(1 / 2), 0, Real.sqrt 2 / 2] := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have hw : star (dftOmega 4) = Complex.I := by
    rw [star_dftOmega, show Complex.I * (2 * (Real.pi : ℂ) / ((4 : ℕ) : ℂ)) =
      (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hdft4 : dftOmega 4 = -Complex.I := by
    simpa [RCLike.star_def] using congr_arg star hw
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realIdftMatrix_apply, hsqrt4, hdft4, RCLike.star_def] <;> ring

/-! ### 4. Missing-Signal Submatrices, Least-Squares Equivalence, and Matrix-Free Operators -/

/-- Row submatrix $M = A_{\mathcal{M}}$ of `realIdftMatrix` indexed by missing-signal entries
$\mathcal{M} \subseteq \mathrm{Fin}\, n$. -/
noncomputable def missingSubmatrix (n : ℕ) [NeZero n] (hn : Even n) (ℳ : Finset (Fin n)) :
    Matrix {i : Fin n // i ∈ ℳ} (Fin n) ℝ :=
  Matrix.of fun i j ↦ realIdftMatrix n hn i.1 j

theorem missingSubmatrix_def (n : ℕ) [NeZero n] (hn : Even n) (ℳ : Finset (Fin n)) :
    missingSubmatrix n hn ℳ = Matrix.of fun i j ↦ realIdftMatrix n hn i.1 j := rfl

@[simp, grind =] theorem missingSubmatrix_apply (n : ℕ) [NeZero n] (hn : Even n)
    (ℳ : Finset (Fin n)) (i : {i : Fin n // i ∈ ℳ}) (j : Fin n) :
    missingSubmatrix n hn ℳ i j = realIdftMatrix n hn i.1 j := rfl

@[simp] theorem missingSubmatrix_mulVec_apply (n : ℕ) [NeZero n] (hn : Even n)
    (ℳ : Finset (Fin n)) (β : Fin n → ℝ) (i : {i : Fin n // i ∈ ℳ}) :
    (missingSubmatrix n hn ℳ *ᵥ β) i = (realIdftMatrix n hn *ᵥ β) i.1 := rfl

/-- Row submatrix $M_\perp = A_{[n] \setminus \mathcal{M}}$ of `realIdftMatrix` indexed by
observed-signal entries $[n] \setminus \mathcal{M}$. -/
noncomputable def observedSubmatrix (n : ℕ) [NeZero n] (hn : Even n) (ℳ : Finset (Fin n)) :
    Matrix {i : Fin n // i ∉ ℳ} (Fin n) ℝ :=
  Matrix.of fun i j ↦ realIdftMatrix n hn i.1 j

theorem observedSubmatrix_def (n : ℕ) [NeZero n] (hn : Even n) (ℳ : Finset (Fin n)) :
    observedSubmatrix n hn ℳ = Matrix.of fun i j ↦ realIdftMatrix n hn i.1 j := rfl

@[simp, grind =] theorem observedSubmatrix_apply (n : ℕ) [NeZero n] (hn : Even n)
    (ℳ : Finset (Fin n)) (i : {i : Fin n // i ∉ ℳ}) (j : Fin n) :
    observedSubmatrix n hn ℳ i j = realIdftMatrix n hn i.1 j := rfl

@[simp] theorem observedSubmatrix_mulVec_apply (n : ℕ) [NeZero n] (hn : Even n)
    (ℳ : Finset (Fin n)) (β : Fin n → ℝ) (i : {i : Fin n // i ∉ ℳ}) :
    (observedSubmatrix n hn ℳ *ᵥ β) i = (realIdftMatrix n hn *ᵥ β) i.1 := rfl

private lemma sum_notMem_add_sum_mem {n : ℕ} {α : Type*} [AddCommMonoid α]
    (ℳ : Finset (Fin n)) (f : Fin n → α) :
    (∑ i : {i : Fin n // i ∉ ℳ}, f i.1) + (∑ i : {i : Fin n // i ∈ ℳ}, f i.1) =
      ∑ i : Fin n, f i := by
  rw [← Equiv.sum_comp (Equiv.sumCompl (fun i : Fin n ↦ i ∉ ℳ)) f, Fintype.sum_sum_type]
  simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
  congr 1
  exact Fintype.sum_equiv
    (Equiv.subtypeEquivRight fun i : Fin n ↦ (@not_not (i ∈ ℳ)).symm)
    (fun i ↦ f i.1) (fun i ↦ f i.1) fun _ ↦ rfl

/-- Resolution of the identity $M_\perp^\top M_\perp + M^\top M = I_n$. -/
theorem transpose_observedSubmatrix_mul_add_transpose_missingSubmatrix_mul
    (n : ℕ) [NeZero n] (hn : Even n) (ℳ : Finset (Fin n)) :
    (observedSubmatrix n hn ℳ)ᵀ * observedSubmatrix n hn ℳ +
      (missingSubmatrix n hn ℳ)ᵀ * missingSubmatrix n hn ℳ = 1 := by
  rw [← transpose_mul_realIdftMatrix n hn]; ext j₁ j₂
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, observedSubmatrix_apply,
    missingSubmatrix_apply]
  exact sum_notMem_add_sum_mem ℳ
    (fun i : Fin n ↦ realIdftMatrix n hn i j₁ * realIdftMatrix n hn i j₂)

/-- Row-orthonormality of the observed submatrix: $M_\perp M_\perp^\top = I$. -/
theorem observedSubmatrix_mul_transpose (n : ℕ) [NeZero n] (hn : Even n) (ℳ : Finset (Fin n)) :
    observedSubmatrix n hn ℳ * (observedSubmatrix n hn ℳ)ᵀ = 1 := by
  ext i₁ i₂
  have horth := congr_fun (congr_fun (realIdftMatrix_mul_transpose n hn) i₁.1) i₂.1
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Subtype.ext_iff,
    observedSubmatrix_apply] using horth

/-- Row-orthonormality of the missing submatrix: $M M^\top = I$. -/
theorem missingSubmatrix_mul_transpose (n : ℕ) [NeZero n] (hn : Even n) (ℳ : Finset (Fin n)) :
    missingSubmatrix n hn ℳ * (missingSubmatrix n hn ℳ)ᵀ = 1 := by
  ext i₁ i₂
  have horth := congr_fun (congr_fun (realIdftMatrix_mul_transpose n hn) i₁.1) i₂.1
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Subtype.ext_iff,
    missingSubmatrix_apply] using horth

/-- Cross-orthogonality between missing and observed rows: $M M_\perp^\top = 0$. -/
theorem missingSubmatrix_mul_transpose_observedSubmatrix
    (n : ℕ) [NeZero n] (hn : Even n) (ℳ : Finset (Fin n)) :
    missingSubmatrix n hn ℳ * (observedSubmatrix n hn ℳ)ᵀ = 0 := by
  ext i₁ i₂
  have horth := congr_fun (congr_fun (realIdftMatrix_mul_transpose n hn) i₁.1) i₂.1
  have hne : i₁.1 ≠ i₂.1 := fun h ↦ i₂.2 (h ▸ i₁.2)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hne, ↓reduceIte] at horth
  simpa [Matrix.mul_apply] using horth

/-- Pointwise equivalence between the complex least-squares objective on
$\boldsymbol{v} = B^H\boldsymbol{\beta} \in \mathcal{F}$ and the real quadratic objective
$\|\boldsymbol{b} - M_\perp \boldsymbol{\beta}\|_2^2$. -/
theorem sum_norm_sq_sub_idftVec_realToFreq (n : ℕ) [NeZero n] (hn : Even n)
    (ℳ : Finset (Fin n)) (b : {i : Fin n // i ∉ ℳ} → ℝ) (β : Fin n → ℝ) :
    ∑ i : {i : Fin n // i ∉ ℳ}, ‖(b i : ℂ) - idftVec (realToFreq hn β) i.1‖ ^ 2 =
      ∑ i : {i : Fin n // i ∉ ℳ}, (b i - (observedSubmatrix n hn ℳ *ᵥ β) i) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hidft : idftVec (realToFreq hn β) i.1 = ((observedSubmatrix n hn ℳ *ᵥ β) i : ℂ) := by
    rw [congr_fun (idftVec_realToFreq hn β) i.1, observedSubmatrix_mulVec_apply]
  rw [hidft, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Pointwise equivalence between the constrained complex least-squares objective on
$\boldsymbol{v} \in \mathcal{F}$ and the unconstrained real objective at
$\boldsymbol{\beta} = B\boldsymbol{v}$. -/
theorem sum_norm_sq_sub_idftVec_of_isConjSymmEven (n : ℕ) [NeZero n] (hn : Even n)
    (ℳ : Finset (Fin n)) (b : {i : Fin n // i ∉ ℳ} → ℝ) {v : Fin n → ℂ} (hv : IsConjSymmEven v) :
    ∑ i : {i : Fin n // i ∉ ℳ}, ‖(b i : ℂ) - idftVec v i.1‖ ^ 2 =
      ∑ i : {i : Fin n // i ∉ ℳ},
        (b i - (observedSubmatrix n hn ℳ *ᵥ freqToReal hn v) i) ^ 2 := by
  conv_lhs => rw [← realToFreq_freqToReal hn hv]
  exact sum_norm_sq_sub_idftVec_realToFreq n hn ℳ b (freqToReal hn v)

/-- Equality of objective-value sets between the $\mathcal{F}$-constrained complex least-squares
problem and the unconstrained real least-squares problem. -/
theorem complexLeastSquares_image_eq_realLeastSquares_image (n : ℕ) [NeZero n] (hn : Even n)
    (ℳ : Finset (Fin n)) (b : {i : Fin n // i ∉ ℳ} → ℝ) :
    {y : ℝ | ∃ v : Fin n → ℂ, IsConjSymmEven v ∧
        y = ∑ i : {i : Fin n // i ∉ ℳ}, ‖(b i : ℂ) - idftVec v i.1‖ ^ 2} =
      {y : ℝ | ∃ β : Fin n → ℝ,
        y = ∑ i : {i : Fin n // i ∉ ℳ}, (b i - (observedSubmatrix n hn ℳ *ᵥ β) i) ^ 2} := by
  ext y; constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨freqToReal hn v, sum_norm_sq_sub_idftVec_of_isConjSymmEven n hn ℳ b hv⟩
  · rintro ⟨β, rfl⟩
    exact ⟨realToFreq hn β, isConjSymmEven_realToFreq hn β,
      (sum_norm_sq_sub_idftVec_realToFreq n hn ℳ b β).symm⟩

/-- Matrix-free forward operator formula: $(M_\perp \boldsymbol{\beta})_i =
\mathrm{Re}(\mathrm{IDFT}(B^H\boldsymbol{\beta})_i)$ for every observed index
$i \notin \mathcal{M}$. -/
theorem observedSubmatrix_mulVec_eq_re_idftVec (n : ℕ) [NeZero n] (hn : Even n)
    (ℳ : Finset (Fin n)) (β : Fin n → ℝ) (i : {i : Fin n // i ∉ ℳ}) :
    (observedSubmatrix n hn ℳ *ᵥ β) i = (idftVec (realToFreq hn β) i.1).re := by
  rw [congr_fun (idftVec_realToFreq hn β) i.1, Complex.ofReal_re, observedSubmatrix_mulVec_apply]

/-- Zero-padded full-length signal $\widehat{\boldsymbol{b}} \in \mathbb{R}^n$ equal to
$\boldsymbol{b}$ on $[n] \setminus \mathcal{M}$ and $0$ on $\mathcal{M}$. -/
def zeroPadObserved {n : ℕ} (ℳ : Finset (Fin n)) (b : {i : Fin n // i ∉ ℳ} → ℝ) : Fin n → ℝ :=
  fun i ↦ if hi : i ∉ ℳ then b ⟨i, hi⟩ else 0

theorem zeroPadObserved_def {n : ℕ} (ℳ : Finset (Fin n)) (b : {i : Fin n // i ∉ ℳ} → ℝ) :
    zeroPadObserved ℳ b = fun i ↦ if hi : i ∉ ℳ then b ⟨i, hi⟩ else 0 := rfl

@[simp, grind =] theorem zeroPadObserved_apply {n : ℕ} (ℳ : Finset (Fin n))
    (b : {i : Fin n // i ∉ ℳ} → ℝ) (i : Fin n) :
    zeroPadObserved ℳ b i = if hi : i ∉ ℳ then b ⟨i, hi⟩ else 0 := rfl

/-- On a missing index $i \in \mathcal{M}$, `zeroPadObserved ℳ b` evaluates to `0`. -/
theorem zeroPadObserved_of_mem {n : ℕ} (ℳ : Finset (Fin n))
    (b : {i : Fin n // i ∉ ℳ} → ℝ) {i : Fin n} (hi : i ∈ ℳ) : zeroPadObserved ℳ b i = 0 := by
  simp [hi]

/-- On an observed index $i \notin \mathcal{M}$, `zeroPadObserved ℳ b` evaluates to `b ⟨i, hi⟩`. -/
theorem zeroPadObserved_of_notMem {n : ℕ} (ℳ : Finset (Fin n))
    (b : {i : Fin n // i ∉ ℳ} → ℝ) {i : Fin n} (hi : i ∉ ℳ) :
    zeroPadObserved ℳ b i = b ⟨i, hi⟩ := by
  simp [hi]

/-- Characterization of the linear system $M_\perp \boldsymbol{\xi} = \boldsymbol{b}$,
$M \boldsymbol{\xi} = \boldsymbol{0}$: its unique solution is $\boldsymbol{\xi} = M_\perp^\top
\boldsymbol{b}$. -/
theorem observed_and_missing_eq_iff_eq_transpose_mulVec (n : ℕ) [NeZero n] (hn : Even n)
    (ℳ : Finset (Fin n)) (b : {i : Fin n // i ∉ ℳ} → ℝ) (ξ : Fin n → ℝ) :
    (observedSubmatrix n hn ℳ *ᵥ ξ = b ∧ missingSubmatrix n hn ℳ *ᵥ ξ = 0) ↔
      ξ = (observedSubmatrix n hn ℳ)ᵀ *ᵥ b := by
  constructor
  · rintro ⟨hobs, hmiss⟩
    calc
      ξ = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ ξ := (Matrix.one_mulVec ξ).symm
      _ = ((observedSubmatrix n hn ℳ)ᵀ * observedSubmatrix n hn ℳ +
            (missingSubmatrix n hn ℳ)ᵀ * missingSubmatrix n hn ℳ) *ᵥ ξ := by
        rw [transpose_observedSubmatrix_mul_add_transpose_missingSubmatrix_mul n hn ℳ]
      _ = (observedSubmatrix n hn ℳ)ᵀ *ᵥ (observedSubmatrix n hn ℳ *ᵥ ξ) +
            (missingSubmatrix n hn ℳ)ᵀ *ᵥ (missingSubmatrix n hn ℳ *ᵥ ξ) := by
        rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (observedSubmatrix n hn ℳ)ᵀ *ᵥ b := by
        rw [hobs, hmiss, Matrix.mulVec_zero, add_zero]
  · rintro rfl
    exact ⟨by rw [Matrix.mulVec_mulVec, observedSubmatrix_mul_transpose, Matrix.one_mulVec],
      by rw [Matrix.mulVec_mulVec, missingSubmatrix_mul_transpose_observedSubmatrix,
        Matrix.zero_mulVec]⟩

/-- Existence and uniqueness of $\boldsymbol{\xi} \in \mathbb{R}^n$ satisfying
$M_\perp \boldsymbol{\xi} = \boldsymbol{b}$ and $M \boldsymbol{\xi} = \boldsymbol{0}$. -/
theorem existsUnique_xi_observed_missing (n : ℕ) [NeZero n] (hn : Even n)
    (ℳ : Finset (Fin n)) (b : {i : Fin n // i ∉ ℳ} → ℝ) :
    ∃! ξ : Fin n → ℝ,
      observedSubmatrix n hn ℳ *ᵥ ξ = b ∧ missingSubmatrix n hn ℳ *ᵥ ξ = 0 :=
  ⟨(observedSubmatrix n hn ℳ)ᵀ *ᵥ b,
    (observed_and_missing_eq_iff_eq_transpose_mulVec n hn ℳ b _).mpr rfl,
    fun ξ hξ ↦ (observed_and_missing_eq_iff_eq_transpose_mulVec n hn ℳ b ξ).mp hξ⟩

/-- Matrix-free adjoint identity on $\mathbb{R}^n$:
$A^\top \widehat{\boldsymbol{b}} = B\,\mathrm{DFT}(\widehat{\boldsymbol{b}})$. -/
theorem realIdftMatrix_transpose_mulVec_eq (n : ℕ) [NeZero n] (hn : Even n)
    (bHat : Fin n → ℝ) :
    (realIdftMatrix n hn)ᵀ *ᵥ bHat = freqToReal hn (dftVec (fun j ↦ (bHat j : ℂ))) := by
  ext k; apply Complex.ofReal_injective
  have hmap_tr :
      ((realIdftMatrix n hn)ᵀ).map Complex.ofReal = dftToRealMatrix n * dftMatrix n := by
    calc
      ((realIdftMatrix n hn)ᵀ).map Complex.ofReal =
          ((realIdftMatrix n hn).map Complex.ofReal)ᴴ := by
        ext r s; simp [Matrix.conjTranspose_apply, RCLike.star_def]
      _ = ((dftMatrix n)ᴴ * (dftToRealMatrix n)ᴴ)ᴴ := by rw [map_ofReal_realIdftMatrix]
      _ = dftToRealMatrix n * dftMatrix n := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_conjTranspose]
  have hvec :
      (fun r ↦ (((realIdftMatrix n hn)ᵀ *ᵥ bHat) r : ℂ)) =
        fun r ↦ (freqToReal hn (dftVec (fun j ↦ (bHat j : ℂ))) r : ℂ) := by
    calc
      (fun r ↦ (((realIdftMatrix n hn)ᵀ *ᵥ bHat) r : ℂ)) =
          (((realIdftMatrix n hn)ᵀ).map Complex.ofReal) *ᵥ fun j ↦ (bHat j : ℂ) :=
        map_ofReal_mulVec (realIdftMatrix n hn)ᵀ bHat
      _ = dftToRealMatrix n *ᵥ (dftVec (fun j ↦ (bHat j : ℂ))) := by
        rw [hmap_tr, dftVec_def, Matrix.mulVec_mulVec]
      _ = fun r ↦ (freqToReal hn (dftVec (fun j ↦ (bHat j : ℂ))) r : ℂ) :=
        dftToRealMatrix_mulVec_of_isConjSymmEven hn (isConjSymmEven_dftVec_ofReal hn bHat)
  exact congr_fun hvec k

/-- Matrix-free adjoint formula for observed measurements:
$M_\perp^\top \boldsymbol{b} = A^\top \widehat{\boldsymbol{b}} =
B\,\mathrm{DFT}(\widehat{\boldsymbol{b}})$. -/
theorem observedSubmatrix_transpose_mulVec_eq (n : ℕ) [NeZero n] (hn : Even n)
    (ℳ : Finset (Fin n)) (b : {i : Fin n // i ∉ ℳ} → ℝ) :
    (observedSubmatrix n hn ℳ)ᵀ *ᵥ b = (realIdftMatrix n hn)ᵀ *ᵥ zeroPadObserved ℳ b ∧
      (realIdftMatrix n hn)ᵀ *ᵥ zeroPadObserved ℳ b =
        freqToReal hn (dftVec (fun j ↦ (zeroPadObserved ℳ b j : ℂ))) := by
  refine ⟨?_, realIdftMatrix_transpose_mulVec_eq n hn (zeroPadObserved ℳ b)⟩
  ext k; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, observedSubmatrix_apply]
  rw [← sum_notMem_add_sum_mem ℳ
    (fun i : Fin n ↦ realIdftMatrix n hn i k * zeroPadObserved ℳ b i)]
  have hmiss :
      ∑ i : {i : Fin n // i ∈ ℳ},
        realIdftMatrix n hn i.1 k * zeroPadObserved ℳ b i.1 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [i.2]
  rw [hmiss, add_zero]; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]

/-- Concrete $n = 4$ counterexample showing that the adjoint product
$A^\top \widehat{\boldsymbol{b}}$ differs from $\mathrm{DFT}(B^H \widehat{\boldsymbol{b}})$: for
$\mathcal{M} = \{0, 2, 3\}$ and $\widehat{\boldsymbol{b}} = [0, 1, 0, 0]^\top$, coordinate $k = 2$
has real part $0$ in $A^\top \widehat{\boldsymbol{b}}$ versus $1 / 2$ in
$\mathrm{DFT}(B^H \widehat{\boldsymbol{b}})$. -/
theorem errata_eq310_adjoint_counterexample :
    let hn : Even 4 := by decide
    let ℳ : Finset (Fin 4) := {0, 2, 3}
    let b : {i : Fin 4 // i ∉ ℳ} → ℝ := fun _ ↦ 1
    let bHat : Fin 4 → ℝ := zeroPadObserved ℳ b
    bHat = ![0, 1, 0, 0] ∧
      ((realIdftMatrix 4 hn)ᵀ *ᵥ bHat) 2 = 0 ∧
      (dftVec (realToFreq (n := 4) hn bHat) 2).re = 1 / 2 ∧
      (fun k : Fin 4 ↦ (((realIdftMatrix 4 hn)ᵀ *ᵥ bHat) k : ℂ)) ≠
        dftVec (realToFreq (n := 4) hn bHat) := by
  dsimp only
  set hn : Even 4 := by decide
  set ℳ : Finset (Fin 4) := {0, 2, 3}
  set b : {i : Fin 4 // i ∉ ℳ} → ℝ := fun _ ↦ 1
  set bHat : Fin 4 → ℝ := zeroPadObserved ℳ b
  have hbHat : bHat = ![0, 1, 0, 0] := by
    ext i; fin_cases i <;> simp [bHat, b, ℳ, zeroPadObserved_apply]
  have hadj2 : ((realIdftMatrix 4 hn)ᵀ *ᵥ bHat) 2 = 0 := by
    rw [hbHat, realIdftMatrix_four_eq hn]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hu : realToFreq (n := 4) hn bHat = ![0, 0, 1, 0] := by
    rw [hbHat]; ext k; fin_cases k <;> simp [realToFreq_apply]
  have hdft2 : dftVec (realToFreq (n := 4) hn bHat) 2 = (1 / 2 : ℂ) := by
    have hsqrt4 : (Real.sqrt 4 : ℂ) = 2 := by
      exact_mod_cast (show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)])
    rw [hu, dftVec_apply, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hpow4 : dftOmega 4 ^ (2 * 2) = 1 := dftOmega_pow_self 4
    change (1 / Real.sqrt 4 : ℂ) *
        (dftOmega 4 ^ (0 * 2) * 0 + dftOmega 4 ^ (1 * 2) * 0 +
          dftOmega 4 ^ (2 * 2) * 1 + dftOmega 4 ^ (3 * 2) * 0) = (1 / 2 : ℂ)
    rw [hpow4, hsqrt4]; ring
  have hdft2_re : (dftVec (realToFreq (n := 4) hn bHat) 2).re = 1 / 2 := by rw [hdft2]; norm_num
  refine ⟨hbHat, hadj2, hdft2_re, fun hfun ↦ ?_⟩
  have h2 := congr_arg Complex.re (congr_fun hfun 2)
  rw [Complex.ofReal_re, hadj2, hdft2_re] at h2; norm_num at h2

/-! ### 5. Synthetic 1D and 3D Sparse-DFT Benchmark Signal -/

/-- One-dimensional harmonic factor $\cos(2\pi m i / N) + 2\sin(2\pi m i / N)$ used to build the
synthetic sparse-DFT benchmark signal. -/
noncomputable def synthHarmonicFactor (N m : ℕ) (i : Fin N) : ℝ :=
  Real.cos (2 * Real.pi * (m * i.1) / N) + 2 * Real.sin (2 * Real.pi * (m * i.1) / N)

theorem synthHarmonicFactor_def (N m : ℕ) (i : Fin N) :
    synthHarmonicFactor N m i =
      Real.cos (2 * Real.pi * (m * i.1) / N) + 2 * Real.sin (2 * Real.pi * (m * i.1) / N) := rfl

@[simp, grind =] theorem synthHarmonicFactor_apply (N m : ℕ) (i : Fin N) :
    synthHarmonicFactor N m i =
      Real.cos (2 * Real.pi * (m * i.1) / N) + 2 * Real.sin (2 * Real.pi * (m * i.1) / N) := rfl

/-- Three-dimensional separable synthetic signal $\boldsymbol{x}_{ijk} =
(\cos(2\pi i / N_x) + 2\sin(2\pi i / N_x))(\cos(4\pi j / N_y) + 2\sin(4\pi j / N_y))
(\cos(6\pi k / N_z) + 2\sin(6\pi k / N_z))$. -/
noncomputable def synthSignal3D (Nx Ny Nz : ℕ) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) : ℝ :=
  synthHarmonicFactor Nx 1 i * synthHarmonicFactor Ny 2 j * synthHarmonicFactor Nz 3 k

theorem synthSignal3D_def (Nx Ny Nz : ℕ) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) :
    synthSignal3D Nx Ny Nz i j k =
      synthHarmonicFactor Nx 1 i * synthHarmonicFactor Ny 2 j * synthHarmonicFactor Nz 3 k := rfl

@[simp, grind =] theorem synthSignal3D_apply (Nx Ny Nz : ℕ) (i : Fin Nx) (j : Fin Ny)
    (k : Fin Nz) :
    synthSignal3D Nx Ny Nz i j k =
      synthHarmonicFactor Nx 1 i * synthHarmonicFactor Ny 2 j * synthHarmonicFactor Nz 3 k := rfl

/-- Exact 2-sparsity of the 1D synthetic harmonic signal `synthHarmonicFactor n 1` in the real
orthogonal DFT basis for even $n \ge 4$: its real frequency representation
$\boldsymbol{\beta} = A^\top \boldsymbol{x}$ has nonzeros only at indices $2$ and $1 + n / 2$, with
values $\sqrt{n / 2}$ and $-2\sqrt{n / 2}$. -/
theorem synthHarmonicFactor_realIdft_two_sparse {n : ℕ} [NeZero n] (hn : Even n) (hn4 : 4 ≤ n) :
    let β : Fin n → ℝ := (realIdftMatrix n hn)ᵀ *ᵥ synthHarmonicFactor n 1
    realIdftMatrix n hn *ᵥ β = synthHarmonicFactor n 1 ∧
      (∀ j : Fin n, j ∉ ({⟨2, by omega⟩, ⟨1 + n / 2, by omega⟩} : Finset (Fin n)) → β j = 0) ∧
      β ⟨2, by omega⟩ = Real.sqrt (n / 2) ∧
      β ⟨1 + n / 2, by omega⟩ = -2 * Real.sqrt (n / 2) := by
  dsimp only
  set c₁ : Fin n := ⟨2, by omega⟩
  set c₂ : Fin n := ⟨1 + n / 2, by omega⟩
  have hc_ne : c₁ ≠ c₂ := fun h ↦ by have := congr_arg Fin.val h; dsimp [c₁, c₂] at this; omega
  set β₀ : Fin n → ℝ := fun j ↦
    if j = c₁ then Real.sqrt (n / 2) else if j = c₂ then -2 * Real.sqrt (n / 2) else 0
  have hsqrt_cancel : (Real.sqrt 2 / Real.sqrt n) * Real.sqrt ((n : ℝ) / 2) = 1 := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hsn : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    rw [Real.sqrt_div (Nat.cast_nonneg n) 2]; field_simp [hsn, hs2]
  have hsynth : realIdftMatrix n hn *ᵥ β₀ = synthHarmonicFactor n 1 := by
    ext k
    rw [Matrix.mulVec, dotProduct, sum_pair_fin _ hc_ne (fun j hj1 hj2 ↦ by simp [β₀, hj1, hj2])]
    have hβ1 : β₀ c₁ = Real.sqrt ((n : ℝ) / 2) := by simp [β₀]
    have hβ2 : β₀ c₂ = -2 * Real.sqrt ((n : ℝ) / 2) := by simp [β₀, hc_ne.symm]
    have hA1 : realIdftMatrix n hn k c₁ =
        (Real.sqrt 2 / Real.sqrt n) * Real.cos (2 * Real.pi * ((1 : ℕ) * k.1) / n) :=
      realIdftMatrix_apply_cos hn k (j := 1) le_rfl (by omega)
    have hA2 : realIdftMatrix n hn k c₂ =
        -(Real.sqrt 2 / Real.sqrt n) * Real.sin (2 * Real.pi * ((1 : ℕ) * k.1) / n) :=
      realIdftMatrix_apply_sin hn k (j := 1) le_rfl (by omega)
    rw [hβ1, hβ2, hA1, hA2, synthHarmonicFactor_apply]
    linear_combination
      (Real.cos (2 * Real.pi * ((1 : ℕ) * k.1) / n) +
        2 * Real.sin (2 * Real.pi * ((1 : ℕ) * k.1) / n)) * hsqrt_cancel
  have hβ_eq : (realIdftMatrix n hn)ᵀ *ᵥ synthHarmonicFactor n 1 = β₀ := by
    rw [← hsynth, Matrix.mulVec_mulVec, transpose_mul_realIdftMatrix n hn, Matrix.one_mulVec]
  refine ⟨by rw [hβ_eq, hsynth], fun j hj ↦ ?_, by rw [hβ_eq]; simp [β₀, c₁],
    by rw [hβ_eq]; simp [β₀, c₁, c₂, hc_ne.symm]⟩
  rw [hβ_eq]; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  simp [β₀, c₁, c₂, hj.1, hj.2]

end Papers.arxiv_2502_04217
