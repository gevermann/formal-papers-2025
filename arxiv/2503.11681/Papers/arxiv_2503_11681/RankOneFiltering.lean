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

public import Papers.arxiv_2503_11681.BasicProperties
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Rank-One Mask Filtering & Fourier Conjugate Symmetry (`arXiv:2503.11681`)

Formalization of Section 3 and the first half of Section 4 of Peter Zizler, *Convolution and
Combination Matrices in Non-stationary Filtering* (`arXiv:2503.11681v1`).

## Main declarations

- `Papers.arxiv_2503_11681.dft_circConv`, `circConv_eq_idft`: discrete circular convolution
  theorem `DFT(c ⊛ x) = DFT(c) * DFT(x)` on `ZMod N`.
- `Papers.arxiv_2503_11681.combMat_vecMulVec_star_mulVec`: Lemma 3.1 for `comb(c * dᴴ) x`.
- `Papers.arxiv_2503_11681.convMat_vecMulVec_star_mulVec`: Lemma 3.2 for `conv(c * dᴴ) x`.
- `Papers.arxiv_2503_11681.freqResponseMat_vecMulVec_star`: Lemma 3.3 showing
  `F = (N : ℂ)⁻¹ • vecMulVec (DFT(star d)) (DFT(c))` when `C = vecMulVec c (star d)`.
- `Papers.arxiv_2503_11681.fourierMatrix_conjTranspose_mul_convMat_vecMulVec_star`,
  `fourierMatrix_conjTranspose_mul_combMat_vecMulVec_star`: Corollary 3.4 giving explicit
  entrywise formulas for `Vᴴ * conv(c * dᴴ) * V` and `Vᴴ * comb(c * dᴴ) * V`.
- `Papers.arxiv_2503_11681.matrix_eq_sum_orthonormal`, `matrix_orthonormal_coeff_unique`,
  `frobeniusInner_rankOne_orthonormal`: orthonormal rank-one matrix expansion, uniqueness,
  and Frobenius inner-product orthogonality.
- `Papers.arxiv_2503_11681.isReal_iff_hasFourierConjSymm_freqResponseMat`: equivalence between
  real-valued mask matrices `C` and Fourier conjugate symmetry of `F`.
- `Papers.arxiv_2503_11681.hasFourierConjSymm_tfae`: Proposition 4.1 establishing equivalence
  of Fourier conjugate symmetry for `F`, `comb(F)`, and `conv(F)`.
- `Papers.arxiv_2503_11681.hasFourierConjSymm_iff_row_neg`,
  `combMat_freqBandMat_sub_apply`, `combMat_freqBandMat_add_apply`: row symmetry
  `f_{-k} = conj(J f_k)` and diagonal band evaluations of `comb(F_k)`.

## Source correspondence

- `main.tex` lines 319–391 (Section 3: Lemmas 3.1–3.3 and
  Corollary 3.4).
- `main.tex` lines 394–440 (orthonormal decomposition, real-mask
  conjugate symmetry, Proposition 4.1, and `comb(F_k)` entries).

## Formalization Notes

None in Section 3 or lines 394–440 of Section 4.
-/

public section

namespace Papers.arxiv_2503_11681

open Complex Matrix
open scoped BigOperators

section Section3

variable {N : ℕ} [NeZero N]

/-- Discrete circular convolution theorem on `ZMod N`: the DFT of
`t ↦ ∑ τ, c (t - τ) * x τ` is the pointwise product `ZMod.dft c * ZMod.dft x`. -/
theorem dft_circConv (c x : ZMod N → ℂ) :
    ZMod.dft (fun t ↦ ∑ τ : ZMod N, c (t - τ) * x τ) = ZMod.dft c * ZMod.dft x := by
  ext j
  simp only [ZMod.dft_apply, Pi.mul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.subRight τ) _ _ fun t ↦ ?_
  simp only [Equiv.subRight_apply]
  have hchar : ZMod.stdAddChar (-(t * j)) =
      ZMod.stdAddChar (-((t - τ) * j)) * ZMod.stdAddChar (-(τ * j)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1; ring
  calc
    ZMod.stdAddChar (-(t * j)) * (c (t - τ) * x τ)
      = (ZMod.stdAddChar (-((t - τ) * j)) * ZMod.stdAddChar (-(τ * j))) *
          (c (t - τ) * x τ) := by rw [hchar]
    _ = ZMod.stdAddChar (-((t - τ) * j)) * c (t - τ) *
          (ZMod.stdAddChar (-(τ * j)) * x τ) := by ring

/-- Circular convolution expressed via `DFT` and `IDFT`:
`(∑ τ, c (t - τ) * x τ) = IDFT(DFT(c) * DFT(x))(t)`. -/
theorem circConv_eq_idft (c x : ZMod N → ℂ) :
    (fun t ↦ ∑ τ : ZMod N, c (t - τ) * x τ) = ZMod.dft.symm (ZMod.dft c * ZMod.dft x) := by
  rw [← dft_circConv, ZMod.dft.symm_apply_apply]

/-- **Lemma 3.1**: For a rank-one mask matrix `C = c * dᴴ` (`C(i, j) = c(i) * conj(d(j))`),
`comb(C) x = conj(d) .* IDFT(DFT(c) .* DFT(x))`. -/
theorem combMat_vecMulVec_star_mulVec (c d x : ZMod N → ℂ) :
    combMat (Matrix.vecMulVec c (star d)) *ᵥ x =
      star d * ZMod.dft.symm (ZMod.dft c * ZMod.dft x) := by
  ext t
  rw [combMat_mulVec, Pi.mul_apply, ← circConv_eq_idft, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, Pi.star_apply]
  ring

/-- **Lemma 3.2**: For a rank-one mask matrix `C = c * dᴴ` (`C(i, j) = c(i) * conj(d(j))`),
`conv(C) x = IDFT(DFT(conj(d) .* x) .* DFT(c))`. -/
theorem convMat_vecMulVec_star_mulVec (c d x : ZMod N → ℂ) :
    convMat (Matrix.vecMulVec c (star d)) *ᵥ x =
      ZMod.dft.symm (ZMod.dft (star d * x) * ZMod.dft c) := by
  rw [mul_comm (ZMod.dft (star d * x)) (ZMod.dft c), ← circConv_eq_idft]
  ext t
  rw [convMat_mulVec]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, Pi.mul_apply, Pi.star_apply]
  ring

/-- Conjugate identity `conj(IDFT(conj(c))) = (N : ℂ)⁻¹ • DFT(c)`. -/
theorem star_idft_star (c : ZMod N → ℂ) :
    star (ZMod.dft.symm (star c)) = (N : ℂ)⁻¹ • ZMod.dft c := by
  ext j
  simp only [Pi.star_apply, ZMod.invDFT_apply, ZMod.dft_apply, Pi.smul_apply, smul_eq_mul,
    star_mul, Complex.star_def, star_sum, starRingEnd_self_apply, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.conj_ofReal, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv]
  rw [mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm (c k)]

/-- **Lemma 3.3**: For a rank-one mask matrix `C = c * dᴴ`, the frequency-response matrix
`F = Vᴴ * Cᵀ * Vᴴ` satisfies `F = (N : ℂ)⁻¹ • vecMulVec (DFT(conj(d))) (DFT(c))`. -/
theorem freqResponseMat_vecMulVec_star (c d : ZMod N → ℂ) :
    freqResponseMat (Matrix.vecMulVec c (star d)) =
      (N : ℂ)⁻¹ • Matrix.vecMulVec (ZMod.dft (star d)) (ZMod.dft c) := by
  ext i j
  simp only [freqResponseMat_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
    smul_eq_mul, ZMod.dft_apply]
  congr 1
  calc
    ∑ m : ZMod N, ∑ n : ZMod N,
        c n * star (d m) * ZMod.stdAddChar (-(i * m)) * ZMod.stdAddChar (-(j * n))
      = ∑ m : ZMod N, (ZMod.stdAddChar (-(m * i)) * star (d m)) *
          ∑ n : ZMod N, (ZMod.stdAddChar (-(n * j)) * c n) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [mul_comm i m, mul_comm j n]
        ring
    _ = (∑ m : ZMod N, ZMod.stdAddChar (-(m * i)) * star (d m)) *
          ∑ n : ZMod N, ZMod.stdAddChar (-(n * j)) * c n := by
        rw [Finset.sum_mul]

/-- **Corollary 3.4 (part 1)**: For `C = c * dᴴ`,
`Vᴴ * conv(C) * V (i, j) = comb(F)(i, j) = (N : ℂ)⁻¹ * DFT(conj(d))(i - j) * DFT(c)(i)`. -/
theorem fourierMatrix_conjTranspose_mul_convMat_vecMulVec_star
    (c d : ZMod N → ℂ) (i j : ZMod N) :
    ((fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)ᴴ *
      convMat (Matrix.vecMulVec c (star d)) *
      (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)) i j =
      combMat (freqResponseMat (Matrix.vecMulVec c (star d))) i j ∧
    combMat (freqResponseMat (Matrix.vecMulVec c (star d))) i j =
      (N : ℂ)⁻¹ * ZMod.dft (star d) (i - j) * ZMod.dft c i := by
  refine ⟨?_, ?_⟩
  · rw [fourierMatrix_conjTranspose_mul_convMat_mul_fourierMatrix]
  · simp only [combMat_apply, freqResponseMat_vecMulVec_star, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    ring

/-- **Corollary 3.4 (part 2)**: For `C = c * dᴴ`,
`Vᴴ * comb(C) * V (i, j) = conv(F)(i, j) = (N : ℂ)⁻¹ * DFT(conj(d))(i - j) * DFT(c)(j)`. -/
theorem fourierMatrix_conjTranspose_mul_combMat_vecMulVec_star
    (c d : ZMod N → ℂ) (i j : ZMod N) :
    ((fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)ᴴ *
      combMat (Matrix.vecMulVec c (star d)) *
      (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)) i j =
      convMat (freqResponseMat (Matrix.vecMulVec c (star d))) i j ∧
    convMat (freqResponseMat (Matrix.vecMulVec c (star d))) i j =
      (N : ℂ)⁻¹ * ZMod.dft (star d) (i - j) * ZMod.dft c j := by
  refine ⟨?_, ?_⟩
  · rw [fourierMatrix_conjTranspose_mul_combMat_mul_fourierMatrix]
  · simp only [convMat_apply, freqResponseMat_vecMulVec_star, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    ring

end Section3

section Section4Symmetry

variable {N : ℕ} [NeZero N]

/-- Orthonormal rank-one decomposition: if `{v_k}_{k ∈ ZMod N}` is an orthonormal family in `ℂ^N`
(`v_lᴴ * v_k = δ_{k, l}`), then `A = ∑ k, (A *ᵥ v_k) * v_kᴴ`. -/
theorem matrix_eq_sum_orthonormal (A : Matrix (ZMod N) (ZMod N) ℂ)
    (v : ZMod N → ZMod N → ℂ)
    (hv : ∀ k l : ZMod N, dotProduct (star (v l)) (v k) = if k = l then 1 else 0) :
    A = ∑ k : ZMod N, Matrix.vecMulVec (A *ᵥ v k) (star (v k)) := by
  have hgram : (Matrix.of fun k j ↦ star (v k j)) * (Matrix.of fun j k ↦ v k j) = 1 := by
    ext l k
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    simpa [dotProduct, eq_comm] using (hv k l).symm
  have hproj : (Matrix.of fun j k ↦ v k j) * (Matrix.of fun k j ↦ star (v k j)) = 1 :=
    mul_eq_one_comm.mp hgram
  have hsum : ∀ x j : ZMod N,
      (∑ k : ZMod N, v k x * star (v k j)) = if x = j then 1 else 0 := fun x j ↦ by
    have hx := congr_fun (congr_fun hproj x) j
    simpa [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] using hx
  ext i j
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, mulVec, dotProduct,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  symm
  calc
    ∑ x : ZMod N, ∑ k : ZMod N, A i x * v k x * star (v k j)
      = ∑ x : ZMod N, A i x * ∑ k : ZMod N, v k x * star (v k j) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = A i j := by
        simp only [Complex.star_def] at hsum
        simp [hsum]

/-- Uniqueness of coefficients in an orthonormal rank-one expansion
`∑ k, u_k * v_kᴴ = ∑ k, w_k * v_kᴴ → u_k = w_k`. -/
theorem matrix_orthonormal_coeff_unique (u w : ZMod N → ZMod N → ℂ)
    (v : ZMod N → ZMod N → ℂ)
    (hv : ∀ k l : ZMod N, dotProduct (star (v l)) (v k) = if k = l then 1 else 0)
    (h : (∑ k : ZMod N, Matrix.vecMulVec (u k) (star (v k))) =
      ∑ k : ZMod N, Matrix.vecMulVec (w k) (star (v k))) (l : ZMod N) :
    u l = w l := by
  have hl := congr_arg (fun M ↦ M *ᵥ v l) h
  have eval_sum : ∀ f : ZMod N → ZMod N → ℂ,
      (∑ k : ZMod N, Matrix.vecMulVec (f k) (star (v k))) *ᵥ v l = f l := fun f ↦ by
    ext i
    simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ k : ZMod N,
        (∑ j : ZMod N, f k i * (starRingEnd ℂ) (v k j) * v l j) = if k = l then f k i else 0 :=
      fun k ↦ by
      have hkl : (∑ j : ZMod N, (starRingEnd ℂ) (v k j) * v l j) = if k = l then 1 else 0 := by
        simpa [dotProduct, Complex.star_def, eq_comm] using hv l k
      calc
        ∑ j : ZMod N, f k i * (starRingEnd ℂ) (v k j) * v l j
          = f k i * ∑ j : ZMod N, (starRingEnd ℂ) (v k j) * v l j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = if k = l then f k i else 0 := by rw [hkl]; split_ifs <;> ring
    simp [hterm]
  rw [eval_sum u, eval_sum w] at hl
  exact hl

/-- Frobenius inner product `⟪A, B⟫_F = tr(Bᴴ * A)` on `N × N` complex matrices. -/
def frobeniusInner (A B : Matrix (ZMod N) (ZMod N) ℂ) : ℂ :=
  Matrix.trace (Bᴴ * A)

theorem frobeniusInner_def (A B : Matrix (ZMod N) (ZMod N) ℂ) :
    frobeniusInner A B = Matrix.trace (Bᴴ * A) := by
  unfold frobeniusInner; rfl

/-- Orthogonality of rank-one terms under the Frobenius inner product:
`⟪A v_k v_kᴴ, A v_l v_lᴴ⟫_F = (∑ i, conj((A v_k)_i) * (A v_k)_i) * δ_{k, l}`. -/
theorem frobeniusInner_rankOne_orthonormal (A : Matrix (ZMod N) (ZMod N) ℂ)
    (v : ZMod N → ZMod N → ℂ)
    (hv : ∀ k l : ZMod N, dotProduct (star (v l)) (v k) = if k = l then 1 else 0)
    (k l : ZMod N) :
    frobeniusInner (Matrix.vecMulVec (A *ᵥ v k) (star (v k)))
      (Matrix.vecMulVec (A *ᵥ v l) (star (v l))) =
      if k = l then ∑ i : ZMod N, star ((A *ᵥ v k) i) * (A *ᵥ v k) i else 0 := by
  simp only [frobeniusInner_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, star_mul, star_star]
  calc
    ∑ j : ZMod N, ∑ i : ZMod N,
        v l j * star ((A *ᵥ v l) i) * ((A *ᵥ v k) i * star (v k j))
      = (∑ j : ZMod N, star (v k j) * v l j) *
          ∑ i : ZMod N, star ((A *ᵥ v l) i) * (A *ᵥ v k) i := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = if k = l then ∑ i : ZMod N, star ((A *ᵥ v k) i) * (A *ᵥ v k) i else 0 := by
        have hkl : (∑ j : ZMod N, star (v k j) * v l j) = if k = l then 1 else 0 := by
          simpa [dotProduct, eq_comm] using hv l k
        rw [hkl]
        split_ifs with h
        · subst h; ring
        · ring

/-- A mask matrix `C` is real-valued (`star (C i j) = C i j` for all `i, j`) if and only if
its frequency-response matrix `F = Vᴴ * Cᵀ * Vᴴ` has Fourier conjugate symmetry. -/
theorem isReal_iff_hasFourierConjSymm_freqResponseMat (C : Matrix (ZMod N) (ZMod N) ℂ) :
    (∀ i j : ZMod N, star (C i j) = C i j) ↔ HasFourierConjSymm (freqResponseMat C) := by
  constructor
  · intro hC
    rw [hasFourierConjSymm_iff]
    intro i j
    simp only [freqResponseMat_apply, star_mul, Complex.star_def,
      Complex.conj_natCast, star_inv₀]
    rw [mul_comm _ ((N : ℂ)⁻¹)]
    refine congr_arg _ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcnm : (starRingEnd ℂ) (C n m) = C n m := hC n m
    have h1 : (starRingEnd ℂ) (ZMod.stdAddChar (-(-i * m))) = ZMod.stdAddChar (-(i * m)) := by
      rw [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv,
        ZMod.stdAddChar_apply]
      congr 2; ring
    have h2 : (starRingEnd ℂ) (ZMod.stdAddChar (-(-j * n))) = ZMod.stdAddChar (-(j * n)) := by
      rw [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv,
        ZMod.stdAddChar_apply]
      congr 2; ring
    simp only [map_mul, hcnm, h1, h2]
  · intro hF
    rw [hasFourierConjSymm_iff] at hF
    have hCeq : C = (idft2 ((N : ℂ) • freqResponseMat C))ᵀ :=
      (transpose_idft2_nsmul_freqResponseMat C).symm
    intro r s
    rw [hCeq]
    simp only [transpose_apply, idft2_apply, Matrix.smul_apply, smul_eq_mul, star_mul, star_sum,
      Complex.star_def, ← Complex.ofReal_natCast, Complex.conj_ofReal, star_inv₀, star_pow]
    rw [mul_comm]
    congr 1
    refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun p ↦ ?_
    refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun q ↦ ?_
    simp only [Equiv.neg_apply]
    have hpq : (starRingEnd ℂ) (freqResponseMat C p q) = freqResponseMat C (-p) (-q) := by
      have h := congr_arg (starRingEnd ℂ) (hF p q)
      simpa [Complex.star_def] using h
    have h1 : (starRingEnd ℂ) (ZMod.stdAddChar (p * s)) = ZMod.stdAddChar (-p * s) := by
      rw [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv,
        ZMod.stdAddChar_apply]
      congr 2; ring
    have h2 : (starRingEnd ℂ) (ZMod.stdAddChar (q * r)) = ZMod.stdAddChar (-q * r) := by
      rw [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv,
        ZMod.stdAddChar_apply]
      congr 2; ring
    rw [hpq, h1, h2]
    ring

omit [NeZero N] in
/-- **Proposition 4.1**: For any `N × N` complex matrix `F` (in particular
`F = (N : ℂ)⁻¹ • DFT2(Cᵀ)` for a real mask matrix `C`), the following are equivalent:
1. `F` has Fourier conjugate symmetry;
2. `comb(F)` has Fourier conjugate symmetry;
3. `conv(F)` has Fourier conjugate symmetry. -/
theorem hasFourierConjSymm_tfae (F : Matrix (ZMod N) (ZMod N) ℂ) :
    List.TFAE [HasFourierConjSymm F, HasFourierConjSymm (combMat F),
      HasFourierConjSymm (convMat F)] := by
  have h12 : HasFourierConjSymm F ↔ HasFourierConjSymm (combMat F) := by
    simp only [hasFourierConjSymm_iff]
    constructor
    · intro hF i j
      simp only [combMat_apply]
      have h := hF (i - j) i
      have hsub : -(i - j) = -i - -j := by ring
      rwa [hsub] at h
    · intro hcomb i j
      have h := hcomb j (j - i)
      simp only [combMat_apply] at h
      have h1 : j - (j - i) = i := by ring
      have h2 : -j - -(j - i) = -i := by ring
      rwa [h1, h2] at h
  have h13 : HasFourierConjSymm F ↔ HasFourierConjSymm (convMat F) := by
    simp only [hasFourierConjSymm_iff]
    constructor
    · intro hF i j
      simp only [convMat_apply]
      have h := hF (i - j) j
      have hsub : -(i - j) = -i - -j := by ring
      rwa [hsub] at h
    · intro hconv i j
      have h := hconv (i + j) j
      simp only [convMat_apply] at h
      have h1 : i + j - j = i := by ring
      have h2 : -(i + j) - -j = -i := by ring
      rwa [h1, h2] at h
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_finish

omit [NeZero N] in
/-- Row-wise characterization of Fourier conjugate symmetry: `F` has Fourier conjugate symmetry
if and only if every row `f_{-k}` equals `conj(J f_k)`. -/
theorem hasFourierConjSymm_iff_row_neg (F : Matrix (ZMod N) (ZMod N) ℂ) :
    HasFourierConjSymm F ↔ ∀ k j : ZMod N, F (-k) j = star (reversalOp (fun c ↦ F k c) j) := by
  rw [hasFourierConjSymm_iff]
  constructor
  · intro hF k j
    simpa [reversalOp_apply] using hF (-k) j
  · intro hrow i j
    have h := hrow i (-j)
    simp only [neg_neg, reversalOp_apply] at h
    exact (star_eq_iff_star_eq.mp h.symm).symm

omit [NeZero N] in
/-- Entrywise evaluation of `comb(F_k)` along the `k`-th cyclic diagonal:
`comb(F_k)(i, i - k) = F(k, i)`. -/
theorem combMat_freqBandMat_sub_apply (F : Matrix (ZMod N) (ZMod N) ℂ) (k i : ZMod N) :
    combMat (freqBandMat F k) i (i - k) = F k i := by
  simp

omit [NeZero N] in
/-- Entrywise evaluation of `comb(F_k)` along the `(-k)`-th cyclic diagonal under Fourier
conjugate symmetry: `comb(F_k)(i, i + k) = conj(J f_k)(i)`. -/
theorem combMat_freqBandMat_add_apply (F : Matrix (ZMod N) (ZMod N) ℂ)
    (hF : HasFourierConjSymm F) (k i : ZMod N) :
    combMat (freqBandMat F k) i (i + k) = star (reversalOp (fun c ↦ F k c) i) := by
  have hrow := (hasFourierConjSymm_iff_row_neg F).mp hF k i
  simp [hrow]

end Section4Symmetry

end Papers.arxiv_2503_11681
