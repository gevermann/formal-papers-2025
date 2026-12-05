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

public import Papers.arxiv_2503_11681.Defs

/-!
# Algebraic & Fourier Properties of Convolution and Combination Matrices (`arXiv:2503.11681`)

Formalization of Sections 1 and 2 of Peter Zizler, *Convolution and Combination Matrices in
Non-stationary Filtering* (`arXiv:2503.11681v1`).

## Main declarations

- `Papers.arxiv_2503_11681.convMat_mulVec`, `combMat_mulVec`: operator representations
  `(conv(C) x)(t) = ∑ τ, C(t - τ, τ) * x(τ)` and `(comb(C) x)(t) = ∑ τ, C(t - τ, t) * x(τ)`.
- `Papers.arxiv_2503_11681.invConvMat_convMat`, `convMat_invConvMat`,
  `invCombMat_combMat`, `combMat_invCombMat`: mutual inverse identities for `conv` and `comb`.
- `Papers.arxiv_2503_11681.combMat_eq_convMat_apply`, `convMat_eq_combMat_apply`:
  Proposition 1.1 relating `comb(C)` and `conv(C)` directly via index transformations.
- `Papers.arxiv_2503_11681.convMat_stationary_eq_circulant`,
  `combMat_stationary_eq_circulant`: reduction of both operators to `Matrix.circulant` in the
  stationary (time-independent) case.
- `Papers.arxiv_2503_11681.dft_eq_fourierMatrix_conjTranspose_mulVec`,
  `idft_eq_fourierMatrix_mulVec`, `fourierMatrix_mul_mul_fourierMatrix`,
  `freqResponseMat_eq_smul_dft2_transpose`: matrix identities connecting `DFT`, `IDFT`, `DFT2`,
  `IDFT2`, `V`, and `F`.
- `Papers.arxiv_2503_11681.fourierMatrix_conjTranspose_sq_mulVec`,
  `fourierMatrix_sq_mulVec`: reversal identities `(Vᴴ)² x = J x` and `V² x = J x`.
- `Papers.arxiv_2503_11681.fourierMatrix_conjTranspose_mul_convMat_mul_fourierMatrix`,
  `fourierMatrix_conjTranspose_mul_combMat_mul_fourierMatrix`: Lemma 2.1 establishing
  `Vᴴ * conv(C) * V = comb(F)` and `Vᴴ * comb(C) * V = conv(F)`.

## Source correspondence

- `main.tex` lines 70–142 (operators and inverses).
- `main.tex` lines 145–168 (Proposition 1.1).
- `main.tex` lines 170–205 (stationary circulant case).
- `main.tex` lines 238–275 (Fourier matrix and reversal identities).
- `main.tex` lines 276–315 (Lemma 2.1).

## Formalization Notes

None in Sections 1 and 2.
-/

public section

namespace Papers.arxiv_2503_11681

open Complex Matrix
open scoped BigOperators

section Section1

variable {N : ℕ} {α : Type*}

/-- The matrix-vector product `conv(C) *ᵥ x` implements the cyclic convolution operator
`(conv(C) x)(t) = ∑ τ, C(t - τ, τ) * x(τ)`. -/
theorem convMat_mulVec [NeZero N] [NonUnitalNonAssocSemiring α]
    (C : Matrix (ZMod N) (ZMod N) α) (x : ZMod N → α) (t : ZMod N) :
    (convMat C *ᵥ x) t = ∑ τ : ZMod N, C (t - τ) τ * x τ := by
  simp [mulVec, dotProduct]

/-- The matrix-vector product `comb(C) *ᵥ x` implements the cyclic combination operator
`(comb(C) x)(t) = ∑ τ, C(t - τ, t) * x(τ)`. -/
theorem combMat_mulVec [NeZero N] [NonUnitalNonAssocSemiring α]
    (C : Matrix (ZMod N) (ZMod N) α) (x : ZMod N → α) (t : ZMod N) :
    (combMat C *ᵥ x) t = ∑ τ : ZMod N, C (t - τ) t * x τ := by
  simp [mulVec, dotProduct]

/-- `invConvMat` is a left inverse to `convMat`: `C(i, j) = conv(C)(i + j, j)`. -/
@[simp]
theorem invConvMat_convMat (C : Matrix (ZMod N) (ZMod N) α) :
    invConvMat (convMat C) = C := by
  ext i j
  simp

/-- `invConvMat` is a right inverse to `convMat`. -/
@[simp]
theorem convMat_invConvMat (M : Matrix (ZMod N) (ZMod N) α) :
    convMat (invConvMat M) = M := by
  ext i j
  simp

/-- `invCombMat` is a left inverse to `combMat`: `C(i, j) = comb(C)(j, j - i)`. -/
@[simp]
theorem invCombMat_combMat (C : Matrix (ZMod N) (ZMod N) α) :
    invCombMat (combMat C) = C := by
  ext i j
  simp

/-- `invCombMat` is a right inverse to `combMat`. -/
@[simp]
theorem combMat_invCombMat (M : Matrix (ZMod N) (ZMod N) α) :
    combMat (invCombMat M) = M := by
  ext i j
  simp

/-- **Proposition 1.1 (part 1)**: `comb(C)(i, j) = conv(C)(2i - j, i)`. -/
theorem combMat_eq_convMat_apply (C : Matrix (ZMod N) (ZMod N) α) (i j : ZMod N) :
    combMat C i j = convMat C (2 * i - j) i := by
  simp only [combMat_apply, convMat_apply]
  congr 1
  ring

/-- **Proposition 1.1 (part 2)**: `conv(C)(i, j) = comb(C)(j, 2j - i)`. -/
theorem convMat_eq_combMat_apply (C : Matrix (ZMod N) (ZMod N) α) (i j : ZMod N) :
    convMat C i j = combMat C j (2 * j - i) := by
  simp only [convMat_apply, combMat_apply]
  congr 1
  ring

/-- In the stationary case where the time-dependent mask is constant across time columns
`C(i, j) = c(i)`, `conv(C)` reduces to `Matrix.circulant c`. -/
theorem convMat_stationary_eq_circulant (c : ZMod N → α) :
    convMat (Matrix.of fun i (_ : ZMod N) ↦ c i) = Matrix.circulant c := by
  ext i j
  simp [Matrix.circulant_apply]

/-- In the stationary case where the time-dependent mask is constant across time columns
`C(i, j) = c(i)`, `comb(C)` also reduces to `Matrix.circulant c`. -/
theorem combMat_stationary_eq_circulant (c : ZMod N → α) :
    combMat (Matrix.of fun i (_ : ZMod N) ↦ c i) = Matrix.circulant c := by
  ext i j
  simp [Matrix.circulant_apply]

end Section1

section Section2

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private lemma inv_sqrt_mul_inv_sqrt :
    ((Real.sqrt N : ℂ)⁻¹) * ((Real.sqrt N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
    Complex.ofReal_natCast]

private lemma sum_stdAddChar_mul_eq_ite (t : ZMod N) :
    ∑ x : ZMod N, ZMod.stdAddChar (t * x) = if t = 0 then (N : ℂ) else 0 := by
  have h1 : ZMod.dft (Pi.single (0 : ZMod N) (1 : ℂ)) = fun _ ↦ 1 := by
    ext k
    simp [ZMod.dft_apply, Pi.single_apply]
  have h2 := congr_fun (ZMod.dft_dft (Pi.single (0 : ZMod N) (1 : ℂ))) (-t)
  rw [h1, ZMod.dft_apply] at h2
  simpa [mul_comm, Pi.single_apply, eq_comm] using h2

/-- Relation `DFT(x) = √N * Vᴴ *ᵥ x` between the 1D DFT and the conjugate transpose of the
unitary Fourier matrix `V`. -/
theorem dft_eq_fourierMatrix_conjTranspose_mulVec (x : ZMod N → ℂ) :
    ZMod.dft x = (Real.sqrt N : ℂ) • ((fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)ᴴ *ᵥ x) := by
  have hsqrt : (Real.sqrt N : ℂ) ≠ 0 := by
    simp [NeZero.ne N]
  ext j
  simp only [ZMod.dft_apply, smul_eq_mul, Pi.smul_apply, mulVec, dotProduct,
    fourierMatrix_conjTranspose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul, mul_comm j k]

/-- Relation `IDFT(x) = (√N)⁻¹ * V *ᵥ x` between the 1D inverse DFT and the unitary Fourier
matrix `V`. -/
theorem idft_eq_fourierMatrix_mulVec (x : ZMod N → ℂ) :
    ZMod.dft.symm x =
      (Real.sqrt N : ℂ)⁻¹ • ((fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ) *ᵥ x) := by
  ext k
  simp only [ZMod.invDFT_apply, smul_eq_mul, Pi.smul_apply, mulVec, dotProduct,
    fourierMatrix_apply, Finset.mul_sum]
  rw [← inv_sqrt_mul_inv_sqrt]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm j k]
  ring

private lemma dft_idft (x : ZMod N → ℂ) : ZMod.dft (ZMod.dft.symm x) = x :=
  ZMod.dft.apply_symm_apply x

private lemma idft_dft (x : ZMod N → ℂ) : ZMod.dft.symm (ZMod.dft x) = x :=
  ZMod.dft.symm_apply_apply x

private lemma sum4_swap {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
  have h1 : ∀ a : α, (∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ b : β, f a b c d := fun a ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm

/-- Two-dimensional Fourier inversion: `IDFT2(DFT2(C)) = C`. -/
@[simp]
theorem idft2_dft2 (C : Matrix (ZMod N) (ZMod N) ℂ) : idft2 (dft2 C) = C := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext m n
  simp only [idft2_apply, dft2_apply]
  have hsum :
      (∑ p : ZMod N, ∑ q : ZMod N,
        (∑ m' : ZMod N, ∑ n' : ZMod N,
          C m' n' * ZMod.stdAddChar (-(p * m')) * ZMod.stdAddChar (-(q * n'))) *
        ZMod.stdAddChar (p * m) * ZMod.stdAddChar (q * n)) =
      ∑ m' : ZMod N, ∑ n' : ZMod N, C m' n' *
        (∑ p : ZMod N, ZMod.stdAddChar ((m - m') * p)) *
        (∑ q : ZMod N, ZMod.stdAddChar ((n - n') * q)) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [sum4_swap]
    refine Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun n' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    have hp : ∀ a b c : ZMod N, ZMod.stdAddChar (-(a * b)) * ZMod.stdAddChar (a * c) =
        ZMod.stdAddChar ((c - b) * a) := fun a b c ↦ by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    calc
      C m' n' * ZMod.stdAddChar (-(p * m')) * ZMod.stdAddChar (-(q * n')) *
          ZMod.stdAddChar (p * m) * ZMod.stdAddChar (q * n)
        = C m' n' * (ZMod.stdAddChar (-(p * m')) * ZMod.stdAddChar (p * m)) *
            (ZMod.stdAddChar (-(q * n')) * ZMod.stdAddChar (q * n)) := by ring
      _ = C m' n' * ZMod.stdAddChar ((m - m') * p) *
            ZMod.stdAddChar ((n - n') * q) := by rw [hp, hp]
  rw [hsum]
  simp only [sum_stdAddChar_mul_eq_ite, sub_eq_zero, mul_ite, mul_zero]
  simp only [ite_mul, zero_mul]
  simp
  field_simp [hN]

/-- Two-dimensional Fourier inversion: `DFT2(IDFT2(G)) = G`. -/
@[simp]
theorem dft2_idft2 (G : Matrix (ZMod N) (ZMod N) ℂ) : dft2 (idft2 G) = G := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext p q
  simp only [dft2_apply, idft2_apply]
  have hsum :
      (∑ m : ZMod N, ∑ n : ZMod N,
        (((N : ℂ) ^ 2)⁻¹ * ∑ p' : ZMod N, ∑ q' : ZMod N,
          G p' q' * ZMod.stdAddChar (p' * m) * ZMod.stdAddChar (q' * n)) *
        ZMod.stdAddChar (-(p * m)) * ZMod.stdAddChar (-(q * n))) =
      ((N : ℂ) ^ 2)⁻¹ * ∑ p' : ZMod N, ∑ q' : ZMod N, G p' q' *
        (∑ m : ZMod N, ZMod.stdAddChar ((p' - p) * m)) *
        (∑ n : ZMod N, ZMod.stdAddChar ((q' - q) * n)) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [sum4_swap]
    refine Finset.sum_congr rfl fun p' _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have hp : ∀ a b c : ZMod N, ZMod.stdAddChar (a * b) * ZMod.stdAddChar (-(c * b)) =
        ZMod.stdAddChar ((a - c) * b) := fun a b c ↦ by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    calc
      ((N : ℂ) ^ 2)⁻¹ * (G p' q' * ZMod.stdAddChar (p' * m) * ZMod.stdAddChar (q' * n)) *
          ZMod.stdAddChar (-(p * m)) * ZMod.stdAddChar (-(q * n))
        = ((N : ℂ) ^ 2)⁻¹ * (G p' q' *
            (ZMod.stdAddChar (p' * m) * ZMod.stdAddChar (-(p * m))) *
            (ZMod.stdAddChar (q' * n) * ZMod.stdAddChar (-(q * n)))) := by ring
      _ = ((N : ℂ) ^ 2)⁻¹ * (G p' q' * ZMod.stdAddChar ((p' - p) * m) *
            ZMod.stdAddChar ((q' - q) * n)) := by rw [hp, hp]
  rw [hsum]
  simp only [sum_stdAddChar_mul_eq_ite, sub_eq_zero, mul_ite, mul_zero]
  simp only [ite_mul, zero_mul]
  simp
  field_simp [hN]

/-- Matrix identity `V * C * V = N • idft2 C`. -/
theorem fourierMatrix_mul_mul_fourierMatrix (C : Matrix (ZMod N) (ZMod N) ℂ) :
    (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ) * C * fourierMatrix = (N : ℂ) • idft2 C := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext p q
  simp only [Matrix.mul_apply, fourierMatrix_apply]
  calc
    ∑ x : ZMod N, (∑ x_1 : ZMod N, (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (p * x_1) * C x_1 x) *
        ((Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (x * q))
      = ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
          ∑ m : ZMod N, ∑ n : ZMod N, C m n * ZMod.stdAddChar (p * m) *
            ZMod.stdAddChar (q * n) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
        rw [mul_comm n q]
        simp only [mul_assoc, mul_left_comm]
    _ = ((N : ℂ) • idft2 C) p q := by
        rw [inv_sqrt_mul_inv_sqrt]
        simp only [Matrix.smul_apply, smul_eq_mul, idft2_apply]
        have hswap : ∀ m n : ZMod N,
            C m n * ZMod.stdAddChar (p * m) * ZMod.stdAddChar (q * n) =
              C m n * ZMod.stdAddChar (m * p) * ZMod.stdAddChar (n * q) := fun m n ↦ by
          rw [mul_comm p m, mul_comm q n]
        simp_rw [hswap]
        field_simp [hN]

/-- Matrix identity `Vᴴ * C * Vᴴ = (N : ℂ)⁻¹ • dft2 C`. -/
theorem fourierMatrix_conjTranspose_mul_mul_conjTranspose (C : Matrix (ZMod N) (ZMod N) ℂ) :
    (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)ᴴ * C *
      (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)ᴴ = (N : ℂ)⁻¹ • dft2 C := by
  ext p q
  simp only [Matrix.mul_apply, fourierMatrix_conjTranspose_apply]
  calc
    ∑ x : ZMod N, (∑ x_1 : ZMod N, (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (-(p * x_1)) * C x_1 x) *
        ((Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (-(x * q)))
      = ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
          ∑ m : ZMod N, ∑ n : ZMod N, C m n * ZMod.stdAddChar (-(p * m)) *
            ZMod.stdAddChar (-(q * n)) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
        rw [mul_comm n q]
        simp only [mul_assoc, mul_left_comm]
    _ = ((N : ℂ)⁻¹ • dft2 C) p q := by
        rw [inv_sqrt_mul_inv_sqrt]
        simp [dft2_apply]

/-- Explicit formula `F = Vᴴ * Cᵀ * Vᴴ = (N : ℂ)⁻¹ • dft2 (Cᵀ)` for the frequency-response
matrix. -/
theorem freqResponseMat_eq_smul_dft2_transpose (C : Matrix (ZMod N) (ZMod N) ℂ) :
    freqResponseMat C = (N : ℂ)⁻¹ • dft2 Cᵀ := by
  rw [freqResponseMat_def, fourierMatrix_conjTranspose_mul_mul_conjTranspose]

/-- Entrywise formula for `F = freqResponseMat C`. -/
theorem freqResponseMat_apply (C : Matrix (ZMod N) (ZMod N) ℂ) (p q : ZMod N) :
    freqResponseMat C p q = (N : ℂ)⁻¹ * ∑ m : ZMod N, ∑ n : ZMod N,
      C n m * ZMod.stdAddChar (-(p * m)) * ZMod.stdAddChar (-(q * n)) := by
  simp [freqResponseMat_eq_smul_dft2_transpose]

/-- Recovery of the mask matrix `C` from `F = freqResponseMat C`: `C = (idft2 ((N : ℂ) • F))ᵀ`. -/
theorem transpose_idft2_nsmul_freqResponseMat (C : Matrix (ZMod N) (ZMod N) ℂ) :
    (idft2 ((N : ℂ) • freqResponseMat C))ᵀ = C := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [freqResponseMat_eq_smul_dft2_transpose, smul_smul, mul_inv_cancel₀ hN, one_smul,
    idft2_dft2, transpose_transpose]

/-- Unitarity of the Fourier matrix: `Vᴴ * V = 1`. -/
@[simp]
theorem fourierMatrix_conjTranspose_mul_fourierMatrix :
    (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)ᴴ * fourierMatrix = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext j s
  simp only [Matrix.mul_apply, fourierMatrix_conjTranspose_apply, fourierMatrix_apply,
    Matrix.one_apply]
  calc
    ∑ k : ZMod N, ((Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (-(j * k))) *
        ((Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (k * s))
      = ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
          ∑ k : ZMod N, ZMod.stdAddChar ((s - j) * k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hchar : ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (k * s) =
            ZMod.stdAddChar ((s - j) * k) := by
          rw [← AddChar.map_add_eq_mul]
          congr 1; ring
        calc
          (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (-(j * k)) *
              ((Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (k * s))
            = ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
                (ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (k * s)) := by ring
          _ = ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
                ZMod.stdAddChar ((s - j) * k) := by rw [hchar]
    _ = if j = s then 1 else 0 := by
        rw [inv_sqrt_mul_inv_sqrt]
        simp [sum_stdAddChar_mul_eq_ite, sub_eq_zero, eq_comm, hN]

/-- Unitarity of the Fourier matrix: `V * Vᴴ = 1`. -/
@[simp]
theorem fourierMatrix_mul_fourierMatrix_conjTranspose :
    (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ) *
      (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)ᴴ = 1 := by
  ext j s
  have h := congr_fun (congr_fun (fourierMatrix_conjTranspose_mul_fourierMatrix (N := N)) s) j
  simp only [Matrix.mul_apply, fourierMatrix_apply, fourierMatrix_conjTranspose_apply,
    Matrix.one_apply, eq_comm] at h ⊢
  convert h using 2 with k
  ring_nf

/-- Identity `(Vᴴ)² *ᵥ x = (N : ℂ)⁻¹ • DFT(DFT(x)) = J x`. -/
theorem fourierMatrix_conjTranspose_sq_mulVec (x : ZMod N → ℂ) :
    ((fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)ᴴ *
      (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)ᴴ) *ᵥ x = reversalOp x := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdft := dft_eq_fourierMatrix_conjTranspose_mulVec (N := N) (ZMod.dft x)
  rw [ZMod.dft_dft, dft_eq_fourierMatrix_conjTranspose_mulVec] at hdft
  ext k
  have hk := congr_fun hdft k
  simp only [Pi.smul_apply, smul_eq_mul] at hk
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast] at hk
  rw [← Matrix.mulVec_mulVec, reversalOp_apply]
  exact mul_left_cancel₀ hN hk.symm

/-- Identity `V² *ᵥ x = N • IDFT(IDFT(x)) = J x`. -/
theorem fourierMatrix_sq_mulVec (x : ZMod N → ℂ) :
    ((fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ) *
      (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)) *ᵥ x = reversalOp x := by
  ext j
  simp only [mulVec, dotProduct, Matrix.mul_apply, fourierMatrix_apply, reversalOp_apply]
  calc
    ∑ s : ZMod N, (∑ k : ZMod N, ((Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (j * k)) *
        ((Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (k * s))) * x s
      = ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
          ∑ s : ZMod N, (∑ k : ZMod N, ZMod.stdAddChar ((j + s) * k)) * x s := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have hchar : ZMod.stdAddChar (j * k) * ZMod.stdAddChar (k * s) =
            ZMod.stdAddChar ((j + s) * k) := by
          rw [← AddChar.map_add_eq_mul]
          congr 1; ring
        calc
          (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (j * k) *
              ((Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (k * s)) * x s
            = ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
                ((ZMod.stdAddChar (j * k) * ZMod.stdAddChar (k * s)) * x s) := by ring
          _ = ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
                (ZMod.stdAddChar ((j + s) * k) * x s) := by rw [hchar]
    _ = x (-j) := by
        have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
        have hadd : ∀ s : ZMod N, j + s = 0 ↔ s = -j := fun s ↦ by
          rw [add_comm, add_eq_zero_iff_eq_neg]
        rw [inv_sqrt_mul_inv_sqrt]
        simp [sum_stdAddChar_mul_eq_ite, hadd, hN]

/-- **Lemma 2.1 (part 1)**: Conjugating the cyclic convolution matrix `conv(C)` by the unitary
Fourier matrix `V` yields the cyclic combination matrix `comb(F)` of `F = Vᴴ * Cᵀ * Vᴴ`:
`Vᴴ * conv(C) * V = comb(F)`. -/
theorem fourierMatrix_conjTranspose_mul_convMat_mul_fourierMatrix
    (C : Matrix (ZMod N) (ZMod N) ℂ) :
    (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)ᴴ * convMat C * fourierMatrix =
      combMat (freqResponseMat C) := by
  ext j s
  simp only [Matrix.mul_apply, fourierMatrix_conjTranspose_apply, convMat_apply,
    fourierMatrix_apply, combMat_apply, freqResponseMat_apply]
  have hsum :
      (∑ τ : ZMod N, (∑ t : ZMod N,
        (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (-(j * t)) * C (t - τ) τ) *
        ((Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (τ * s))) =
      ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
        ∑ u : ZMod N, ∑ τ : ZMod N,
          C τ u * ZMod.stdAddChar (-((j - s) * u)) * ZMod.stdAddChar (-(j * τ)) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    refine Fintype.sum_equiv (Equiv.subRight u) _ _ fun t ↦ ?_
    simp only [Equiv.subRight_apply]
    have hchar : ZMod.stdAddChar (-(j * t)) * ZMod.stdAddChar (u * s) =
        ZMod.stdAddChar (-((j - s) * u)) * ZMod.stdAddChar (-(j * (t - u))) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1; ring
    calc
      (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (-(j * t)) * C (t - u) u *
          ((Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (u * s))
        = ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
            (C (t - u) u * (ZMod.stdAddChar (-(j * t)) * ZMod.stdAddChar (u * s))) := by ring
      _ = ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
            (C (t - u) u * ZMod.stdAddChar (-((j - s) * u)) *
              ZMod.stdAddChar (-(j * (t - u)))) := by rw [hchar]; ring
  rw [hsum, inv_sqrt_mul_inv_sqrt]

/-- **Lemma 2.1 (part 2)**: Conjugating the cyclic combination matrix `comb(C)` by the unitary
Fourier matrix `V` yields the cyclic convolution matrix `conv(F)` of `F = Vᴴ * Cᵀ * Vᴴ`:
`Vᴴ * comb(C) * V = conv(F)`. -/
theorem fourierMatrix_conjTranspose_mul_combMat_mul_fourierMatrix
    (C : Matrix (ZMod N) (ZMod N) ℂ) :
    (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)ᴴ * combMat C * fourierMatrix =
      convMat (freqResponseMat C) := by
  ext j s
  simp only [Matrix.mul_apply, fourierMatrix_conjTranspose_apply, combMat_apply,
    fourierMatrix_apply, convMat_apply, freqResponseMat_apply]
  have hsum :
      (∑ τ : ZMod N, (∑ t : ZMod N,
        (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (-(j * t)) * C (t - τ) t) *
        ((Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (τ * s))) =
      ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
        ∑ t : ZMod N, ∑ u : ZMod N,
          C u t * ZMod.stdAddChar (-((j - s) * t)) * ZMod.stdAddChar (-(s * u)) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    refine Fintype.sum_equiv (Equiv.subLeft t) _ _ fun τ ↦ ?_
    simp only [Equiv.subLeft_apply]
    have hchar : ZMod.stdAddChar (-(j * t)) * ZMod.stdAddChar (τ * s) =
        ZMod.stdAddChar (-((j - s) * t)) * ZMod.stdAddChar (-(s * (t - τ))) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1; ring
    calc
      (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (-(j * t)) * C (t - τ) t *
          ((Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (τ * s))
        = ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
            (C (t - τ) t * (ZMod.stdAddChar (-(j * t)) * ZMod.stdAddChar (τ * s))) := by ring
      _ = ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
            (C (t - τ) t * ZMod.stdAddChar (-((j - s) * t)) *
              ZMod.stdAddChar (-(s * (t - τ)))) := by rw [hchar]; ring
  rw [hsum, inv_sqrt_mul_inv_sqrt]

end Section2

end Papers.arxiv_2503_11681
