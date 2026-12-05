module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Zizler, "Convolution and Combination
   Matrices in Non-stationary Filtering", arXiv:2503.11681 (v1),
   https://arxiv.org/abs/2503.11681. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11681.RankOneFiltering

/-!
# Frequency-Band Mask Decomposition & Fast Filtering (`arXiv:2503.11681`)

Formalization of the second half of Section 4 (Lemma 4.2, Lemma 4.5, and the full frequency-band
filtering decomposition) of Peter Zizler, *Convolution and Combination Matrices in Non-stationary
Filtering* (`arXiv:2503.11681v1`).

## Main declarations

- `Papers.arxiv_2503_11681.freqBandMask_zero`: Lemma 4.2 (part 1) showing
  `C_0 = vecMulVec (IDFT(f_0)) exp_0 = (N : ℂ)⁻¹ • (C * vecMulVec exp_0 exp_0ᴴ)`.
- `Papers.arxiv_2503_11681.freqBandMask_general`: Lemma 4.2 (part 2) showing that for
  `k ≠ -k` and Fourier-conjugate-symmetric `F`,
  `C_k(r, s) = 2 * Re(IDFT(f_k)(r) * exp_k(s))` and
  `C_k = (N : ℂ)⁻¹ • (C * vecMulVec exp_k exp_kᴴ + C * vecMulVec exp_{-k} exp_{-k}ᴴ)`.
- `Papers.arxiv_2503_11681.freqBandMask_nyquist`: Lemma 4.2 (part 3) showing that when
  `-k = k` (in particular `N = 2n` and `k = n`),
  `C_k = vecMulVec (IDFT(f_k)) exp_k = (N : ℂ)⁻¹ • (C * vecMulVec exp_k exp_kᴴ)`.
- `Papers.arxiv_2503_11681.freqResponseMat_freqBandMask`,
  `fourierMatrix_conjTranspose_mul_convMat_freqBandMask`: frequency response `comb(F_k)` of
  `conv(C_k)`.
- `Papers.arxiv_2503_11681.convMat_freqBandMask_zero_mulVec`,
  `convMat_freqBandMask_nyquist_mulVec`, `convMat_freqBandMask_general_mulVec`: Lemma 4.5
  expressing `conv(C_k) x` for real signals `x` in terms of shifted spectra `DFT(x)_k * f_k`.
- `Papers.arxiv_2503_11681.sum_freqBandMat`, `sum_freqBandMask`,
  `convMat_mulVec_freqBand_decomp`: exact partition of `F`, `C`, and `conv(C) x` across
  frequency bands `0 ≤ k ≤ N / 2`.

## Source correspondence

- `main.tex` lines 441–551 (Lemma 4.2).
- `main.tex` lines 745–803 (Lemma 4.5).

## Formalization Notes

None in Lemma 4.2 or Lemma 4.5.
-/

public section

namespace Papers.arxiv_2503_11681

open Complex Matrix
open scoped BigOperators

section Section4Bands

variable {N : ℕ} [NeZero N]

private lemma sum_stdAddChar_mul_eq_ite' (t : ZMod N) :
    ∑ x : ZMod N, ZMod.stdAddChar (t * x) = if t = 0 then (N : ℂ) else 0 := by
  have h1 : ZMod.dft (Pi.single (0 : ZMod N) (1 : ℂ)) = fun _ ↦ 1 := by
    ext k
    simp [ZMod.dft_apply, Pi.single_apply]
  have h2 := congr_fun (ZMod.dft_dft (Pi.single (0 : ZMod N) (1 : ℂ))) (-t)
  rw [h1, ZMod.dft_apply] at h2
  simpa [mul_comm, Pi.single_apply, eq_comm] using h2

private lemma transpose_idft2_nsmul_vecMulVec_single (k : ZMod N) (f : ZMod N → ℂ) :
    (idft2 ((N : ℂ) • Matrix.vecMulVec (Pi.single k (1 : ℂ)) f))ᵀ =
      Matrix.vecMulVec (ZMod.dft.symm f) (fourierExp k) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext r s
  simp only [transpose_apply, idft2_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.single_apply, smul_eq_mul, ZMod.invDFT_apply, fourierExp_apply, mul_ite, mul_zero,
    ite_mul, zero_mul]
  simp only [one_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hN]

private lemma smul_mul_rankOne_fourierExp (F : Matrix (ZMod N) (ZMod N) ℂ) (j : ZMod N) :
    (N : ℂ)⁻¹ • ((idft2 ((N : ℂ) • F))ᵀ *
      Matrix.vecMulVec (fourierExp j) (star (fourierExp j))) =
      Matrix.vecMulVec (ZMod.dft.symm (F (-j))) (fourierExp (-j)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext r s
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply, idft2_apply,
    Matrix.vecMulVec_apply, star_fourierExp, fourierExp_apply, ZMod.invDFT_apply]
  have hsum :
      (∑ m : ZMod N,
        (((N : ℂ) ^ 2)⁻¹ * ∑ p : ZMod N, ∑ q : ZMod N,
          ((N : ℂ) * F p q) * ZMod.stdAddChar (p * m) * ZMod.stdAddChar (q * r)) *
        (ZMod.stdAddChar (j * m) * ZMod.stdAddChar (-j * s))) =
      ((N : ℂ) ^ 2)⁻¹ * (N : ℂ) * (N : ℂ) * ZMod.stdAddChar (-j * s) *
        ∑ q : ZMod N, F (-j) q * ZMod.stdAddChar (q * r) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hp : ∀ p : ZMod N,
        (∑ m : ZMod N, ((N : ℂ) ^ 2)⁻¹ * ((N : ℂ) * F p q * ZMod.stdAddChar (p * m) *
          ZMod.stdAddChar (q * r)) * (ZMod.stdAddChar (j * m) * ZMod.stdAddChar (-j * s))) =
        if p = -j then ((N : ℂ) ^ 2)⁻¹ * (N : ℂ) * (N : ℂ) * ZMod.stdAddChar (-j * s) *
          (F (-j) q * ZMod.stdAddChar (q * r)) else 0 := fun p ↦ by
      calc
        ∑ m : ZMod N, ((N : ℂ) ^ 2)⁻¹ * ((N : ℂ) * F p q * ZMod.stdAddChar (p * m) *
            ZMod.stdAddChar (q * r)) * (ZMod.stdAddChar (j * m) * ZMod.stdAddChar (-j * s))
          = ((N : ℂ) ^ 2)⁻¹ * (N : ℂ) * F p q * ZMod.stdAddChar (q * r) *
              ZMod.stdAddChar (-j * s) *
              ∑ m : ZMod N, ZMod.stdAddChar ((p + j) * m) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hchar : ZMod.stdAddChar (p * m) * ZMod.stdAddChar (j * m) =
                ZMod.stdAddChar ((p + j) * m) := by
              rw [← AddChar.map_add_eq_mul]; congr 1; ring
            calc
              ((N : ℂ) ^ 2)⁻¹ * ((N : ℂ) * F p q * ZMod.stdAddChar (p * m) *
                  ZMod.stdAddChar (q * r)) * (ZMod.stdAddChar (j * m) * ZMod.stdAddChar (-j * s))
                = ((N : ℂ) ^ 2)⁻¹ * (N : ℂ) * F p q * ZMod.stdAddChar (q * r) *
                    ZMod.stdAddChar (-j * s) *
                    (ZMod.stdAddChar (p * m) * ZMod.stdAddChar (j * m)) := by ring
              _ = ((N : ℂ) ^ 2)⁻¹ * (N : ℂ) * F p q * ZMod.stdAddChar (q * r) *
                    ZMod.stdAddChar (-j * s) * ZMod.stdAddChar ((p + j) * m) := by rw [hchar]
        _ = if p = -j then ((N : ℂ) ^ 2)⁻¹ * (N : ℂ) * (N : ℂ) * ZMod.stdAddChar (-j * s) *
              (F (-j) q * ZMod.stdAddChar (q * r)) else 0 := by
            rw [sum_stdAddChar_mul_eq_ite']
            have hpj : p + j = 0 ↔ p = -j := add_eq_zero_iff_eq_neg
            simp only [hpj]
            split_ifs with h
            · subst h; ring
            · ring
    simp_rw [hp]
    simp [Finset.sum_ite_eq']
  rw [hsum]
  simp_rw [mul_comm (F (-j) _)]
  field_simp [hN]

omit [NeZero N] in
private lemma freqBandMat_zero_eq (F : Matrix (ZMod N) (ZMod N) ℂ) :
    freqBandMat F 0 = Matrix.vecMulVec (Pi.single (0 : ZMod N) (1 : ℂ)) (F 0) := by
  ext r c
  simp only [freqBandMat_apply, neg_zero, or_self, Matrix.vecMulVec_apply, Pi.single_apply,
    ite_mul, one_mul, zero_mul]
  split_ifs with h
  · subst h; rfl
  · rfl

omit [NeZero N] in
private lemma freqBandMat_of_neg_eq {k : ZMod N} (hk : -k = k)
    (F : Matrix (ZMod N) (ZMod N) ℂ) :
    freqBandMat F k = Matrix.vecMulVec (Pi.single k (1 : ℂ)) (F k) := by
  ext r c
  simp only [freqBandMat_apply, hk, or_self, Matrix.vecMulVec_apply, Pi.single_apply,
    ite_mul, one_mul, zero_mul]
  split_ifs with h
  · subst h; rfl
  · rfl

omit [NeZero N] in
private lemma freqBandMat_of_neg_ne {k : ZMod N} (hk : -k ≠ k)
    (F : Matrix (ZMod N) (ZMod N) ℂ) :
    freqBandMat F k =
      Matrix.vecMulVec (Pi.single k (1 : ℂ)) (F k) +
        Matrix.vecMulVec (Pi.single (-k) (1 : ℂ)) (F (-k)) := by
  ext r c
  simp only [freqBandMat_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.single_apply,
    ite_mul, one_mul, zero_mul]
  by_cases hr1 : r = k
  · simp [hr1, hk.symm]
  · by_cases hr2 : r = -k
    · simp [hr2, hk]
    · simp [hr1, hr2]

/-- **Lemma 4.2 (part 1, `k = 0`)**: For `C = (IDFT2(N • F))ᵀ` and `C_0 = (IDFT2(N • F_0))ᵀ`,
`C_0 = IDFT(f_0) * exp_0ᵀ = (N : ℂ)⁻¹ • (C * exp_0 * exp_0ᴴ)`. -/
theorem freqBandMask_zero (F : Matrix (ZMod N) (ZMod N) ℂ) :
    (idft2 ((N : ℂ) • freqBandMat F 0))ᵀ =
      Matrix.vecMulVec (ZMod.dft.symm (F 0)) (fourierExp 0) ∧
    (idft2 ((N : ℂ) • freqBandMat F 0))ᵀ =
      (N : ℂ)⁻¹ • ((idft2 ((N : ℂ) • F))ᵀ *
        Matrix.vecMulVec (fourierExp 0) (star (fourierExp 0))) := by
  refine ⟨?_, ?_⟩
  · rw [freqBandMat_zero_eq, transpose_idft2_nsmul_vecMulVec_single]
  · rw [freqBandMat_zero_eq, transpose_idft2_nsmul_vecMulVec_single]
    have h := smul_mul_rankOne_fourierExp F 0
    simpa using h.symm

/-- **Lemma 4.2 (part 2, `0 < k < N / 2`)**: When `F` has Fourier conjugate symmetry and
`-k ≠ k` in `ZMod N`, the `k`-th frequency-band mask `C_k = (IDFT2(N • F_k))ᵀ` satisfies
`C_k(r, s) = 2 * Re(IDFT(f_k)(r) * exp_k(s))` and
`C_k = (N : ℂ)⁻¹ • (C * exp_k * exp_kᴴ + C * exp_{-k} * exp_{-k}ᴴ)`. -/
theorem freqBandMask_general (F : Matrix (ZMod N) (ZMod N) ℂ)
    (hF : HasFourierConjSymm F) {k : ZMod N} (hk : -k ≠ k) :
    (∀ r s : ZMod N,
      (idft2 ((N : ℂ) • freqBandMat F k))ᵀ r s =
        (2 : ℂ) * ((ZMod.dft.symm (F k) r * fourierExp k s).re : ℂ)) ∧
    (idft2 ((N : ℂ) • freqBandMat F k))ᵀ =
      (N : ℂ)⁻¹ • ((idft2 ((N : ℂ) • F))ᵀ *
        Matrix.vecMulVec (fourierExp k) (star (fourierExp k)) +
        (idft2 ((N : ℂ) • F))ᵀ *
        Matrix.vecMulVec (fourierExp (-k)) (star (fourierExp (-k)))) := by
  have hdecomp : (idft2 ((N : ℂ) • freqBandMat F k))ᵀ =
      Matrix.vecMulVec (ZMod.dft.symm (F k)) (fourierExp k) +
        Matrix.vecMulVec (ZMod.dft.symm (F (-k))) (fourierExp (-k)) := by
    rw [freqBandMat_of_neg_ne hk, smul_add, idft2_add, transpose_add,
      transpose_idft2_nsmul_vecMulVec_single, transpose_idft2_nsmul_vecMulVec_single]
  refine ⟨?_, ?_⟩
  · intro r s
    have hrow := (hasFourierConjSymm_iff_row_neg F).mp hF k
    have hidft_neg : ZMod.dft.symm (F (-k)) r = star (ZMod.dft.symm (F k) r) := by
      simp only [ZMod.invDFT_apply, smul_eq_mul, star_mul, Complex.star_def,
        Complex.conj_natCast, star_inv₀]
      rw [mul_comm _ ((N : ℂ)⁻¹)]
      refine congr_arg _ ?_
      rw [map_sum]
      refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun q ↦ ?_
      have hchar : ZMod.stdAddChar (-q * r) =
          (starRingEnd ℂ) (ZMod.stdAddChar (q * r)) := by
        have h := congr_fun (star_fourierExp q) r
        simpa [fourierExp_apply, Complex.star_def] using h.symm
      simp only [Equiv.neg_apply, hrow q, reversalOp_apply, Complex.star_def,
        starRingEnd_self_apply, hchar, map_mul]
    have hexp_neg : fourierExp (-k) s = star (fourierExp k s) := by
      rw [← star_fourierExp]; rfl
    rw [hdecomp]
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, hidft_neg, hexp_neg, ← map_mul,
      Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  · rw [hdecomp, smul_add, smul_mul_rankOne_fourierExp F k,
      smul_mul_rankOne_fourierExp F (-k), neg_neg, add_comm]

/-- **Lemma 4.2 (part 3, Nyquist frequency `N = 2n, k = n`)**: When `-k = k` in `ZMod N`,
`C_k = IDFT(f_k) * exp_kᵀ = (N : ℂ)⁻¹ • (C * exp_k * exp_kᴴ)`. -/
theorem freqBandMask_nyquist (F : Matrix (ZMod N) (ZMod N) ℂ) {k : ZMod N} (hk : -k = k) :
    (idft2 ((N : ℂ) • freqBandMat F k))ᵀ =
      Matrix.vecMulVec (ZMod.dft.symm (F k)) (fourierExp k) ∧
    (idft2 ((N : ℂ) • freqBandMat F k))ᵀ =
      (N : ℂ)⁻¹ • ((idft2 ((N : ℂ) • F))ᵀ *
        Matrix.vecMulVec (fourierExp k) (star (fourierExp k))) := by
  refine ⟨?_, ?_⟩
  · rw [freqBandMat_of_neg_eq hk, transpose_idft2_nsmul_vecMulVec_single]
  · rw [freqBandMat_of_neg_eq hk, transpose_idft2_nsmul_vecMulVec_single]
    have h := smul_mul_rankOne_fourierExp F k
    rw [hk] at h
    exact h.symm

/-- The frequency response of `C_k = (IDFT2(N • F_k))ᵀ` is `F_k`, and hence
`Vᴴ * conv(C_k) * V = comb(F_k)`. -/
theorem freqResponseMat_freqBandMask (F : Matrix (ZMod N) (ZMod N) ℂ) (k : ZMod N) :
    freqResponseMat (idft2 ((N : ℂ) • freqBandMat F k))ᵀ = freqBandMat F k := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [freqResponseMat_eq_smul_dft2_transpose, transpose_transpose, dft2_idft2, smul_smul,
    inv_mul_cancel₀ hN, one_smul]

/-- Frequency-domain action of `conv(C_k)`: `Vᴴ * conv(C_k) * V = comb(F_k)`. -/
theorem fourierMatrix_conjTranspose_mul_convMat_freqBandMask
    (F : Matrix (ZMod N) (ZMod N) ℂ) (k : ZMod N) :
    (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)ᴴ *
      convMat (idft2 ((N : ℂ) • freqBandMat F k))ᵀ * fourierMatrix =
      combMat (freqBandMat F k) := by
  rw [fourierMatrix_conjTranspose_mul_convMat_mul_fourierMatrix, freqResponseMat_freqBandMask]

/-- Modulation identity for the DFT: `DFT(exp_k .* x) = freqShift k (DFT(x))`. -/
theorem dft_fourierExp_mul (k : ZMod N) (x : ZMod N → ℂ) :
    ZMod.dft (fourierExp k * x) = freqShift k (ZMod.dft x) := by
  ext j
  simp only [ZMod.dft_apply, freqShift_apply, Pi.mul_apply, fourierExp_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hchar : ZMod.stdAddChar (-(m * j)) * ZMod.stdAddChar (k * m) =
      ZMod.stdAddChar (-(m * (j - k))) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1; ring
  calc
    ZMod.stdAddChar (-(m * j)) * (ZMod.stdAddChar (k * m) * x m)
      = (ZMod.stdAddChar (-(m * j)) * ZMod.stdAddChar (k * m)) * x m := by ring
    _ = ZMod.stdAddChar (-(m * (j - k))) * x m := by rw [hchar]

/-- **Lemma 4.5 (case `k = 0`)**: For `F = F_0` and any vector `x`,
`conv(C) x = IDFT(DFT(x) .* f_0)`. -/
theorem convMat_freqBandMask_zero_mulVec (F : Matrix (ZMod N) (ZMod N) ℂ) (x : ZMod N → ℂ) :
    convMat (idft2 ((N : ℂ) • freqBandMat F 0))ᵀ *ᵥ x =
      ZMod.dft.symm (ZMod.dft x * F 0) := by
  have hC0 : (idft2 ((N : ℂ) • freqBandMat F 0))ᵀ =
      Matrix.vecMulVec (ZMod.dft.symm (F 0)) (star (fourierExp 0)) := by
    rw [(freqBandMask_zero F).1, star_fourierExp, neg_zero]
  rw [hC0, convMat_vecMulVec_star_mulVec, star_fourierExp, neg_zero, fourierExp_zero]
  have h1 : (fun _ : ZMod N ↦ (1 : ℂ)) * x = x := by ext i; simp
  rw [h1, ZMod.dft.apply_symm_apply]

/-- **Lemma 4.5 (Nyquist case `-k = k`, e.g. `N = 2n` and `k = n`)**:
`conv(C) x = IDFT(DFT(x)_k .* f_k)`. -/
theorem convMat_freqBandMask_nyquist_mulVec (F : Matrix (ZMod N) (ZMod N) ℂ)
    {k : ZMod N} (hk : -k = k) (x : ZMod N → ℂ) :
    convMat (idft2 ((N : ℂ) • freqBandMat F k))ᵀ *ᵥ x =
      ZMod.dft.symm (freqShift k (ZMod.dft x) * F k) := by
  have hCk : (idft2 ((N : ℂ) • freqBandMat F k))ᵀ =
      Matrix.vecMulVec (ZMod.dft.symm (F k)) (star (fourierExp k)) := by
    rw [(freqBandMask_nyquist F hk).1, star_fourierExp, hk]
  rw [hCk, convMat_vecMulVec_star_mulVec, star_fourierExp, hk, dft_fourierExp_mul,
    ZMod.dft.apply_symm_apply]

/-- **Lemma 4.5 (general case `-k ≠ k`)**: When `F` has Fourier conjugate symmetry and
`x : ZMod N → ℝ` is a real signal,
`conv(C_k) x = 2 * Re(IDFT(DFT(x)_k .* f_k))`. -/
theorem convMat_freqBandMask_general_mulVec (F : Matrix (ZMod N) (ZMod N) ℂ)
    (hF : HasFourierConjSymm F) {k : ZMod N} (hk : -k ≠ k) (x : ZMod N → ℝ) (t : ZMod N) :
    (convMat (idft2 ((N : ℂ) • freqBandMat F k))ᵀ *ᵥ fun i ↦ (x i : ℂ)) t =
      (2 : ℂ) *
        ((ZMod.dft.symm (freqShift k (ZMod.dft fun i ↦ (x i : ℂ)) * F k) t).re : ℂ) := by
  let xC : ZMod N → ℂ := fun i ↦ (x i : ℂ)
  let M : Matrix (ZMod N) (ZMod N) ℂ :=
    Matrix.vecMulVec (ZMod.dft.symm (F k)) (star (fourierExp (-k)))
  have hCk_entry : ∀ r s : ZMod N,
      (idft2 ((N : ℂ) • freqBandMat F k))ᵀ r s = M r s + star (M r s) := fun r s ↦ by
    rw [(freqBandMask_general F hF hk).1 r s]
    simp only [M, Matrix.vecMulVec_apply, star_fourierExp, neg_neg,
      Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hconv_M : convMat M *ᵥ xC = ZMod.dft.symm (freqShift k (ZMod.dft xC) * F k) := by
    rw [convMat_vecMulVec_star_mulVec, star_fourierExp, neg_neg, dft_fourierExp_mul,
      ZMod.dft.apply_symm_apply]
  rw [convMat_mulVec]
  have hsum :
      (∑ τ : ZMod N, (idft2 ((N : ℂ) • freqBandMat F k))ᵀ (t - τ) τ * xC τ) =
      (convMat M *ᵥ xC) t + (starRingEnd ℂ) ((convMat M *ᵥ xC) t) := by
    simp only [convMat_mulVec, map_sum, map_mul, hCk_entry, add_mul, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp [xC]
  rw [hsum, hconv_M, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]

private lemma exists_unique_nat_band (r : ZMod N) :
    ∃! k ∈ Finset.Icc 0 (N / 2), r = (k : ZMod N) ∨ r = -(k : ZMod N) := by
  have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hval : r.val < N := ZMod.val_lt r
  by_cases hle : r.val ≤ N / 2
  · refine ⟨r.val,
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩, Or.inl (ZMod.natCast_zmod_val r).symm⟩, ?_⟩
    rintro k ⟨hk, hkr | hkr⟩
    · have hklt : k < N := lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 (Nat.div_lt_self hpos (by omega))
      have h1 := congr_arg ZMod.val hkr
      rw [ZMod.val_natCast_of_lt hklt] at h1
      exact h1.symm
    · have hklt : k < N := lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 (Nat.div_lt_self hpos (by omega))
      have hk_le : k ≤ N / 2 := (Finset.mem_Icc.mp hk).2
      have hk0 : (k : ZMod N) = 0 ↔ k = 0 := ⟨fun h ↦ by
        have hv := congr_arg ZMod.val h
        rwa [ZMod.val_natCast_of_lt hklt, ZMod.val_zero] at hv, fun h ↦ by simp [h]⟩
      have hneg_val : (-(k : ZMod N)).val = if k = 0 then 0 else N - k := by
        simp only [ZMod.neg_val, hk0, ZMod.val_natCast_of_lt hklt]
      have h1 := congr_arg ZMod.val hkr
      rw [hneg_val] at h1
      split_ifs at h1 with hk0'
      · subst hk0'; exact h1.symm
      · omega
  · have hsub_le : N - r.val ≤ N / 2 := by omega
    have hsub_eq : -((N - r.val : ℕ) : ZMod N) = r := by
      rw [Nat.cast_sub (le_of_lt hval), ZMod.natCast_self, zero_sub, neg_neg,
        ZMod.natCast_zmod_val]
    refine ⟨N - r.val, ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hsub_le⟩, Or.inr hsub_eq.symm⟩, ?_⟩
    rintro k ⟨hk, hkr | hkr⟩
    · have hklt : k < N := lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 (Nat.div_lt_self hpos (by omega))
      have hk_le : k ≤ N / 2 := (Finset.mem_Icc.mp hk).2
      have h1 := congr_arg ZMod.val hkr
      rw [ZMod.val_natCast_of_lt hklt] at h1
      omega
    · have hklt : k < N := lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 (Nat.div_lt_self hpos (by omega))
      have hk_le : k ≤ N / 2 := (Finset.mem_Icc.mp hk).2
      have hk0 : (k : ZMod N) = 0 ↔ k = 0 := ⟨fun h ↦ by
        have hv := congr_arg ZMod.val h
        rwa [ZMod.val_natCast_of_lt hklt, ZMod.val_zero] at hv, fun h ↦ by simp [h]⟩
      have hneg_val : (-(k : ZMod N)).val = if k = 0 then 0 else N - k := by
        simp only [ZMod.neg_val, hk0, ZMod.val_natCast_of_lt hklt]
      have h1 := congr_arg ZMod.val hkr
      rw [hneg_val] at h1
      split_ifs at h1 with hk0'
      · omega
      · omega

/-- Partition of the frequency-response matrix `F` into frequency-band slices
`F = ∑ k ∈ Icc 0 (N / 2), F_k`. -/
theorem sum_freqBandMat (F : Matrix (ZMod N) (ZMod N) ℂ) :
    ∑ k ∈ Finset.Icc 0 (N / 2), freqBandMat F (k : ZMod N) = F := by
  ext r c
  simp only [Matrix.sum_apply, freqBandMat_apply]
  obtain ⟨k₀, ⟨hk₀_mem, hk₀_prop⟩, hk₀_uniq⟩ := exists_unique_nat_band r
  rw [Finset.sum_eq_single k₀]
  · simp [hk₀_prop]
  · intro k hk hkne
    have hnot : ¬ (r = (k : ZMod N) ∨ r = -(k : ZMod N)) := fun h ↦ hkne (hk₀_uniq k ⟨hk, h⟩)
    simp [hnot]
  · intro hnotmem
    exact False.elim (hnotmem hk₀_mem)

/-- Partition of the mask matrix `C = (IDFT2(N • F))ᵀ` into frequency-band masks
`C = ∑ k ∈ Icc 0 (N / 2), C_k`. -/
theorem sum_freqBandMask (F : Matrix (ZMod N) (ZMod N) ℂ) :
    ∑ k ∈ Finset.Icc 0 (N / 2), (idft2 ((N : ℂ) • freqBandMat F (k : ZMod N)))ᵀ =
      (idft2 ((N : ℂ) • F))ᵀ := by
  have hsum : (∑ k ∈ Finset.Icc 0 (N / 2), freqBandMat F (k : ZMod N)) = F := sum_freqBandMat F
  conv_rhs => rw [← hsum]
  simp only [Finset.smul_sum]
  ext r s
  simp only [Matrix.sum_apply, transpose_apply, idft2_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]

/-- Full frequency-band filtering decomposition: for any mask matrix `C = (IDFT2(N • F))ᵀ` and
vector `x`, `conv(C) x = ∑ k ∈ Icc 0 (N / 2), conv(C_k) x`. -/
theorem convMat_mulVec_freqBand_decomp (F : Matrix (ZMod N) (ZMod N) ℂ) (x : ZMod N → ℂ) :
    convMat (idft2 ((N : ℂ) • F))ᵀ *ᵥ x =
      ∑ k ∈ Finset.Icc 0 (N / 2),
        convMat (idft2 ((N : ℂ) • freqBandMat F (k : ZMod N)))ᵀ *ᵥ x := by
  have hC := sum_freqBandMask F
  conv_lhs => rw [← hC]
  ext t
  simp only [convMat_mulVec, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
  rw [Finset.sum_comm]

end Section4Bands

end Papers.arxiv_2503_11681
