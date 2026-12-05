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

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Circulant

/-!
# Definitions for Cyclic Convolution and Combination Matrices (`arXiv:2503.11681`)

Core definitions and algebraic API for the cyclic convolution matrix, cyclic combination matrix,
two-dimensional discrete Fourier transform, unitary Fourier matrix, reversal operator, frequency
response matrix, Fourier conjugate symmetry, and frequency-band slices on `ZMod N` from Peter
Zizler, *Convolution and Combination Matrices in Non-stationary Filtering* (`arXiv:2503.11681v1`).

## Main declarations

- `Papers.arxiv_2503_11681.convMat`, `invConvMat`: the cyclic convolution matrix
  `conv(C)(i, j) = C(i - j, j)` and its inverse `C(i, j) = conv(C)(i + j, j)`.
- `Papers.arxiv_2503_11681.combMat`, `invCombMat`: the cyclic combination matrix
  `comb(C)(i, j) = C(i - j, i)` and its inverse `C(i, j) = comb(C)(j, j - i)`.
- `Papers.arxiv_2503_11681.dft2`, `idft2`: two-dimensional discrete Fourier transform and
  inverse transform on `ZMod N × ZMod N`.
- `Papers.arxiv_2503_11681.fourierMatrix`: the unitary Fourier matrix
  `V(k, j) = (√N)⁻¹ * exp(2πi j k / N)`.
- `Papers.arxiv_2503_11681.reversalOp`: the cyclic index-reversal operator `(J x)(k) = x(-k)`.
- `Papers.arxiv_2503_11681.freqResponseMat`: frequency-response matrix `F = Vᴴ * Cᵀ * Vᴴ`.
- `Papers.arxiv_2503_11681.fourierExp`: discrete Fourier exponential vector
  `exp_j(k) = exp(2πi j k / N)`.
- `Papers.arxiv_2503_11681.HasFourierConjSymm`: Fourier conjugate symmetry
  `F(i, j) = conj(F(-i, -j))`.
- `Papers.arxiv_2503_11681.freqBandMat`, `freqShift`: frequency-band matrix slices `F_k` and
  shifted spectra `X(j - k)`.

## Source correspondence

- `main.tex` lines 70–142 (`conv`, `comb`, and their inverses).
- `main.tex` lines 206–275 (`DFT`, `IDFT`, `DFT2`, `IDFT2`, `V`,
  `J`, and `F = V^* C^T V^*`).
- `main.tex` lines 408–442 (`HasFourierConjSymm`, `F_k`, `exp_j`).
- `main.tex` lines 745–772 (`DFT(x)_k`).

## Formalization Notes

None in this definitions module.
-/

public section

namespace Papers.arxiv_2503_11681

open Complex Matrix
open scoped BigOperators

section CyclicOperators

variable {N : ℕ} {α : Type*}

/-- The cyclic convolution matrix `conv(C)(i, j) = C(i - j, j)` associated to a time-dependent
mask matrix `C` indexed by `ZMod N`. -/
def convMat (C : Matrix (ZMod N) (ZMod N) α) : Matrix (ZMod N) (ZMod N) α :=
  Matrix.of fun i j ↦ C (i - j) j

theorem convMat_def (C : Matrix (ZMod N) (ZMod N) α) :
    convMat C = Matrix.of fun i j ↦ C (i - j) j := by
  unfold convMat; rfl

@[simp]
theorem convMat_apply (C : Matrix (ZMod N) (ZMod N) α) (i j : ZMod N) :
    convMat C i j = C (i - j) j := by
  unfold convMat; rfl

/-- The inverse cyclic convolution map `invConv(M)(i, j) = M(i + j, j)` recovering the mask
matrix `C` from `conv(C)`. -/
def invConvMat (M : Matrix (ZMod N) (ZMod N) α) : Matrix (ZMod N) (ZMod N) α :=
  Matrix.of fun i j ↦ M (i + j) j

theorem invConvMat_def (M : Matrix (ZMod N) (ZMod N) α) :
    invConvMat M = Matrix.of fun i j ↦ M (i + j) j := by
  unfold invConvMat; rfl

@[simp]
theorem invConvMat_apply (M : Matrix (ZMod N) (ZMod N) α) (i j : ZMod N) :
    invConvMat M i j = M (i + j) j := by
  unfold invConvMat; rfl

/-- The cyclic combination matrix `comb(C)(i, j) = C(i - j, i)` associated to a time-dependent
mask matrix `C` indexed by `ZMod N`. -/
def combMat (C : Matrix (ZMod N) (ZMod N) α) : Matrix (ZMod N) (ZMod N) α :=
  Matrix.of fun i j ↦ C (i - j) i

theorem combMat_def (C : Matrix (ZMod N) (ZMod N) α) :
    combMat C = Matrix.of fun i j ↦ C (i - j) i := by
  unfold combMat; rfl

@[simp]
theorem combMat_apply (C : Matrix (ZMod N) (ZMod N) α) (i j : ZMod N) :
    combMat C i j = C (i - j) i := by
  unfold combMat; rfl

/-- The inverse cyclic combination map `invComb(M)(i, j) = M(j, j - i)` recovering the mask
matrix `C` from `comb(C)`. -/
def invCombMat (M : Matrix (ZMod N) (ZMod N) α) : Matrix (ZMod N) (ZMod N) α :=
  Matrix.of fun i j ↦ M j (j - i)

theorem invCombMat_def (M : Matrix (ZMod N) (ZMod N) α) :
    invCombMat M = Matrix.of fun i j ↦ M j (j - i) := by
  unfold invCombMat; rfl

@[simp]
theorem invCombMat_apply (M : Matrix (ZMod N) (ZMod N) α) (i j : ZMod N) :
    invCombMat M i j = M j (j - i) := by
  unfold invCombMat; rfl

@[simp]
theorem convMat_zero [Zero α] : convMat (0 : Matrix (ZMod N) (ZMod N) α) = 0 := by
  ext i j; simp

@[simp]
theorem convMat_add [Add α] (C D : Matrix (ZMod N) (ZMod N) α) :
    convMat (C + D) = convMat C + convMat D := by
  ext i j; simp

@[simp]
theorem convMat_sub [Sub α] (C D : Matrix (ZMod N) (ZMod N) α) :
    convMat (C - D) = convMat C - convMat D := by
  ext i j; simp

@[simp]
theorem convMat_neg [Neg α] (C : Matrix (ZMod N) (ZMod N) α) :
    convMat (-C) = -convMat C := by
  ext i j; simp

@[simp]
theorem convMat_smul {R : Type*} [SMul R α] (r : R) (C : Matrix (ZMod N) (ZMod N) α) :
    convMat (r • C) = r • convMat C := by
  ext i j; simp

theorem convMat_map {β : Type*} (C : Matrix (ZMod N) (ZMod N) α) (f : α → β) :
    (convMat C).map f = convMat (C.map f) := by
  ext i j; simp

@[simp]
theorem combMat_zero [Zero α] : combMat (0 : Matrix (ZMod N) (ZMod N) α) = 0 := by
  ext i j; simp

@[simp]
theorem combMat_add [Add α] (C D : Matrix (ZMod N) (ZMod N) α) :
    combMat (C + D) = combMat C + combMat D := by
  ext i j; simp

@[simp]
theorem combMat_sub [Sub α] (C D : Matrix (ZMod N) (ZMod N) α) :
    combMat (C - D) = combMat C - combMat D := by
  ext i j; simp

@[simp]
theorem combMat_neg [Neg α] (C : Matrix (ZMod N) (ZMod N) α) :
    combMat (-C) = -combMat C := by
  ext i j; simp

@[simp]
theorem combMat_smul {R : Type*} [SMul R α] (r : R) (C : Matrix (ZMod N) (ZMod N) α) :
    combMat (r • C) = r • combMat C := by
  ext i j; simp

theorem combMat_map {β : Type*} (C : Matrix (ZMod N) (ZMod N) α) (f : α → β) :
    (combMat C).map f = combMat (C.map f) := by
  ext i j; simp

end CyclicOperators

section FourierTransforms

variable {N : ℕ} [NeZero N]

/-- The two-dimensional discrete Fourier transform on `ZMod N × ZMod N`:
`DFT2(C)(p, q) = ∑ m, ∑ n, C(m, n) * exp(-2πi p m / N) * exp(-2πi q n / N)`. -/
noncomputable def dft2 (C : Matrix (ZMod N) (ZMod N) ℂ) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun p q ↦ ∑ m : ZMod N, ∑ n : ZMod N,
    C m n * ZMod.stdAddChar (-(p * m)) * ZMod.stdAddChar (-(q * n))

theorem dft2_def (C : Matrix (ZMod N) (ZMod N) ℂ) :
    dft2 C = Matrix.of fun p q ↦ ∑ m : ZMod N, ∑ n : ZMod N,
      C m n * ZMod.stdAddChar (-(p * m)) * ZMod.stdAddChar (-(q * n)) := by
  unfold dft2; rfl

@[simp]
theorem dft2_apply (C : Matrix (ZMod N) (ZMod N) ℂ) (p q : ZMod N) :
    dft2 C p q = ∑ m : ZMod N, ∑ n : ZMod N,
      C m n * ZMod.stdAddChar (-(p * m)) * ZMod.stdAddChar (-(q * n)) := by
  unfold dft2; rfl

/-- The inverse two-dimensional discrete Fourier transform on `ZMod N × ZMod N`:
`IDFT2(G)(m, n) = N⁻² * ∑ p, ∑ q, G(p, q) * exp(2πi p m / N) * exp(2πi q n / N)`. -/
noncomputable def idft2 (G : Matrix (ZMod N) (ZMod N) ℂ) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun m n ↦ ((N : ℂ) ^ 2)⁻¹ * ∑ p : ZMod N, ∑ q : ZMod N,
    G p q * ZMod.stdAddChar (p * m) * ZMod.stdAddChar (q * n)

theorem idft2_def (G : Matrix (ZMod N) (ZMod N) ℂ) :
    idft2 G = Matrix.of fun m n ↦ ((N : ℂ) ^ 2)⁻¹ * ∑ p : ZMod N, ∑ q : ZMod N,
      G p q * ZMod.stdAddChar (p * m) * ZMod.stdAddChar (q * n) := by
  unfold idft2; rfl

@[simp]
theorem idft2_apply (G : Matrix (ZMod N) (ZMod N) ℂ) (m n : ZMod N) :
    idft2 G m n = ((N : ℂ) ^ 2)⁻¹ * ∑ p : ZMod N, ∑ q : ZMod N,
      G p q * ZMod.stdAddChar (p * m) * ZMod.stdAddChar (q * n) := by
  unfold idft2; rfl

@[simp]
theorem dft2_add (C D : Matrix (ZMod N) (ZMod N) ℂ) :
    dft2 (C + D) = dft2 C + dft2 D := by
  ext p q
  simp [dft2_apply, add_mul, Finset.sum_add_distrib]

@[simp]
theorem dft2_smul (c : ℂ) (C : Matrix (ZMod N) (ZMod N) ℂ) :
    dft2 (c • C) = c • dft2 C := by
  ext p q
  simp [dft2_apply, mul_assoc, ← Finset.mul_sum]

@[simp]
theorem idft2_add (G H : Matrix (ZMod N) (ZMod N) ℂ) :
    idft2 (G + H) = idft2 G + idft2 H := by
  ext m n
  simp [idft2_apply, add_mul, Finset.sum_add_distrib, mul_add]

@[simp]
theorem idft2_smul (c : ℂ) (G : Matrix (ZMod N) (ZMod N) ℂ) :
    idft2 (c • G) = c • idft2 G := by
  ext m n
  simp [idft2_apply, mul_assoc, ← Finset.mul_sum]
  ring

/-- The `N × N` unitary Fourier matrix `V` with entries `V(k, j) = (√N)⁻¹ * exp(2πi j k / N)`. -/
noncomputable def fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun k j ↦ (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (k * j)

theorem fourierMatrix_def :
    (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ) =
      Matrix.of fun k j ↦ (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (k * j) := by
  unfold fourierMatrix; rfl

@[simp]
theorem fourierMatrix_apply (k j : ZMod N) :
    fourierMatrix k j = (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (k * j) := by
  unfold fourierMatrix; rfl

@[simp]
theorem fourierMatrix_transpose :
    (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)ᵀ = fourierMatrix := by
  ext k j
  simp [mul_comm k j]

theorem fourierMatrix_conjTranspose_apply (j k : ZMod N) :
    (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)ᴴ j k =
      (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (-(j * k)) := by
  rw [conjTranspose_apply, fourierMatrix_apply, star_mul, Complex.star_def,
    ← Complex.ofReal_inv, Complex.conj_ofReal, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, mul_comm k j, mul_comm]

/-- The cyclic index-reversal operator `(J x)(k) = x(-k)` on `ZMod N`. -/
def reversalOp {N : ℕ} {α : Type*} (x : ZMod N → α) : ZMod N → α :=
  fun k ↦ x (-k)

theorem reversalOp_def {N : ℕ} {α : Type*} (x : ZMod N → α) :
    reversalOp x = fun k ↦ x (-k) := by
  unfold reversalOp; rfl

@[simp]
theorem reversalOp_apply {N : ℕ} {α : Type*} (x : ZMod N → α) (k : ZMod N) :
    reversalOp x k = x (-k) := by
  unfold reversalOp; rfl

@[simp]
theorem reversalOp_reversalOp {N : ℕ} {α : Type*} (x : ZMod N → α) :
    reversalOp (reversalOp x) = x := by
  ext k; simp

/-- The frequency-response mask matrix `F = Vᴴ * Cᵀ * Vᴴ` associated to a mask matrix `C`. -/
noncomputable def freqResponseMat (C : Matrix (ZMod N) (ZMod N) ℂ) :
    Matrix (ZMod N) (ZMod N) ℂ :=
  (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)ᴴ * Cᵀ *
    (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)ᴴ

theorem freqResponseMat_def (C : Matrix (ZMod N) (ZMod N) ℂ) :
    freqResponseMat C =
      (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)ᴴ * Cᵀ *
        (fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ)ᴴ := by
  unfold freqResponseMat; rfl

@[simp]
theorem freqResponseMat_add (C D : Matrix (ZMod N) (ZMod N) ℂ) :
    freqResponseMat (C + D) = freqResponseMat C + freqResponseMat D := by
  simp [freqResponseMat_def, transpose_add, Matrix.mul_add, Matrix.add_mul]

@[simp]
theorem freqResponseMat_smul (c : ℂ) (C : Matrix (ZMod N) (ZMod N) ℂ) :
    freqResponseMat (c • C) = c • freqResponseMat C := by
  simp [freqResponseMat_def, transpose_smul]

/-- The discrete Fourier exponential vector `exp_j(k) = exp(2πi j k / N)` on `ZMod N`. -/
noncomputable def fourierExp (j : ZMod N) : ZMod N → ℂ :=
  fun k ↦ ZMod.stdAddChar (j * k)

theorem fourierExp_def (j : ZMod N) :
    fourierExp j = fun k ↦ ZMod.stdAddChar (j * k) := by
  unfold fourierExp; rfl

@[simp]
theorem fourierExp_apply (j k : ZMod N) :
    fourierExp j k = ZMod.stdAddChar (j * k) := by
  unfold fourierExp; rfl

@[simp]
theorem fourierExp_zero : (fourierExp (0 : ZMod N)) = fun _ ↦ 1 := by
  ext k; simp

@[simp]
theorem star_fourierExp (j : ZMod N) :
    star (fourierExp j) = fourierExp (-j) := by
  ext k
  simp [fourierExp_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv]

/-- A complex matrix `F` indexed by `ZMod N` has Fourier conjugate symmetry if
`F(i, j) = conj(F(-i, -j))` for all `i, j : ZMod N`. -/
def HasFourierConjSymm {N : ℕ} (F : Matrix (ZMod N) (ZMod N) ℂ) : Prop :=
  ∀ i j : ZMod N, F i j = star (F (-i) (-j))

theorem hasFourierConjSymm_iff {N : ℕ} (F : Matrix (ZMod N) (ZMod N) ℂ) :
    HasFourierConjSymm F ↔ ∀ i j : ZMod N, F i j = star (F (-i) (-j)) :=
  Iff.rfl

/-- The `k`-th frequency-band slice `F_k` of `F`, keeping rows `k` and `-k` and zeroing all
other rows. When `k = 0` or `2 * k = 0` in `ZMod N`, only the single row `k` is nonzero. -/
def freqBandMat {N : ℕ} (F : Matrix (ZMod N) (ZMod N) ℂ) (k : ZMod N) :
    Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun r c ↦ if r = k ∨ r = -k then F r c else 0

theorem freqBandMat_def {N : ℕ} (F : Matrix (ZMod N) (ZMod N) ℂ) (k : ZMod N) :
    freqBandMat F k = Matrix.of fun r c ↦ if r = k ∨ r = -k then F r c else 0 := by
  unfold freqBandMat; rfl

@[simp]
theorem freqBandMat_apply {N : ℕ} (F : Matrix (ZMod N) (ZMod N) ℂ) (k r c : ZMod N) :
    freqBandMat F k r c = if r = k ∨ r = -k then F r c else 0 := by
  unfold freqBandMat; rfl

@[simp]
theorem freqBandMat_neg {N : ℕ} (F : Matrix (ZMod N) (ZMod N) ℂ) (k : ZMod N) :
    freqBandMat F (-k) = freqBandMat F k := by
  ext r c
  simp only [freqBandMat_apply, neg_neg, or_comm]

/-- Cyclic spectral shift `X_k(j) = X(j - k)` on `ZMod N`. -/
def freqShift {N : ℕ} {α : Type*} (k : ZMod N) (X : ZMod N → α) : ZMod N → α :=
  fun j ↦ X (j - k)

theorem freqShift_def {N : ℕ} {α : Type*} (k : ZMod N) (X : ZMod N → α) :
    freqShift k X = fun j ↦ X (j - k) := by
  unfold freqShift; rfl

@[simp]
theorem freqShift_apply {N : ℕ} {α : Type*} (k : ZMod N) (X : ZMod N → α) (j : ZMod N) :
    freqShift k X j = X (j - k) := by
  unfold freqShift; rfl

@[simp]
theorem freqShift_zero {N : ℕ} {α : Type*} (X : ZMod N → α) :
    freqShift (0 : ZMod N) X = X := by
  ext j; simp

end FourierTransforms

end Papers.arxiv_2503_11681
