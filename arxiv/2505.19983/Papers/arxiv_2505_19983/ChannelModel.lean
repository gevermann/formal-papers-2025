module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Dazhi He, Feng Yang,
   Meixia Tao, Xiaodong Xu, Wenjun Zhang, Ping Zhang, "ICDM: Interference Cancellation Diffusion
   Models for Wireless Semantic Communications", arXiv:2505.19983 (v1),
   https://arxiv.org/abs/2505.19983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Complex.Norm

/-!
# Wireless Semantic Communication Channel Model and Real-Valued MMSE Representation

This module formalizes the complex wireless communication system model with unknown additive
interference and its equivalent real-valued block-matrix representation from Section II of
Tong Wu et al., *ICDM: Interference Cancellation Diffusion Models for Wireless Semantic
Communications* (`arXiv:2505.19983v1`).

## Main declarations

- `Papers.arxiv_2505_19983.complexReceivedSignal`: the complex baseband received signal
  `y_{c,i} = √P_x h_{x,i} x_{c,i} + √P_z h_{z,i} z_{c,i} + n_{c,i}`.
- `Papers.arxiv_2505_19983.mmseEqualizedComplex`,
  `Papers.arxiv_2505_19983.mmseEqualizedReal`: the MMSE-equalized complex signal and its
  real-imaginary Euclidean embedding via `TauCeti.complexToRealEuclidean`.
- `Papers.arxiv_2505_19983.rayleighWx`, `Papers.arxiv_2505_19983.rayleighWz`,
  `Papers.arxiv_2505_19983.rayleighWn`: the real-valued `2k × 2k` block equalizer matrices
  under Rayleigh fading with MMSE equalization.
- `Papers.arxiv_2505_19983.awgnWx`, `Papers.arxiv_2505_19983.awgnWz`,
  `Papers.arxiv_2505_19983.awgnWn`: the identity channel matrices under AWGN.
- `Papers.arxiv_2505_19983.lemma1_rayleigh_pathwise`,
  `Papers.arxiv_2505_19983.lemma1_rayleigh_noise_law`,
  `Papers.arxiv_2505_19983.lemma1_awgn`: pathwise and distributional formalizations of the
  real-valued equalized channel model (Lemma 1).
- `Papers.arxiv_2505_19983.rayleigh_gram_sum_apply`: diagonal formula for
  `W_x W_xᵀ + W_z W_zᵀ` used in guidance gradient estimation.

## Source correspondence

- `ICDM-v1.tex` (`arXiv:2505.19983v1`):
  - Eq. (1) (`ICDM-v1.tex:148`): `complexReceivedSignal`.
  - Lemma 1 (`ICDM-v1.tex:162-181`, Eqs. (3)–(4)): `rayleighWx`, `rayleighWz`,
    `rayleighWn`, `awgnWx`, `awgnWz`, `awgnWn`, `lemma1_rayleigh_pathwise`,
    `lemma1_rayleigh_noise_law`, `lemma1_awgn`.
  - Section III.B (`ICDM-v1.tex:444`): `rayleigh_gram_sum_apply`.
-/

@[expose] public section

open Complex Matrix MeasureTheory ProbabilityTheory TauCeti
open scoped ComplexConjugate MatrixOrder RealInnerProductSpace NNReal

namespace Papers.arxiv_2505_19983

section ComplexModel

variable {ι : Type*}

/-- The complex baseband received signal under desired-signal transmit power `P_x`,
interference power `P_z`, channel gains `h_x, h_z : ι → ℂ`, transmitted symbol `x_c`,
interference symbol `z_c`, and additive complex Gaussian noise `n_c` (Eq. (1)). -/
noncomputable def complexReceivedSignal (P_x P_z : ℝ) (h_x h_z x_c z_c n_c : ι → ℂ) : ι → ℂ :=
  fun i ↦ (Real.sqrt P_x : ℂ) * h_x i * x_c i +
    (Real.sqrt P_z : ℂ) * h_z i * z_c i + n_c i

/-- Definitional unfolding of `complexReceivedSignal`. -/
theorem complexReceivedSignal_def (P_x P_z : ℝ) (h_x h_z x_c z_c n_c : ι → ℂ) :
    complexReceivedSignal P_x P_z h_x h_z x_c z_c n_c =
      fun i ↦ (Real.sqrt P_x : ℂ) * h_x i * x_c i +
        (Real.sqrt P_z : ℂ) * h_z i * z_c i + n_c i := rfl

@[simp]
theorem complexReceivedSignal_apply (P_x P_z : ℝ) (h_x h_z x_c z_c n_c : ι → ℂ) (i : ι) :
    complexReceivedSignal P_x P_z h_x h_z x_c z_c n_c i =
      (Real.sqrt P_x : ℂ) * h_x i * x_c i +
        (Real.sqrt P_z : ℂ) * h_z i * z_c i + n_c i := rfl

/-- Complex MMSE-equalized symbol vector `y_{eq,i} = conj(h_{x,i}) / (|h_{x,i}|^2 + σ^2) y_{c,i}`
for known desired-channel state `h_x` and noise variance parameter `σ` (Eq. (4)). -/
noncomputable def mmseEqualizedComplex (h_x : ι → ℂ) (σ : ℝ) (y_c : ι → ℂ) : ι → ℂ :=
  fun i ↦ (starRingEnd ℂ (h_x i) / ((‖h_x i‖ ^ 2 + σ ^ 2 : ℝ) : ℂ)) * y_c i

/-- Definitional unfolding of `mmseEqualizedComplex`. -/
theorem mmseEqualizedComplex_def (h_x : ι → ℂ) (σ : ℝ) (y_c : ι → ℂ) :
    mmseEqualizedComplex h_x σ y_c =
      fun i ↦ (starRingEnd ℂ (h_x i) / ((‖h_x i‖ ^ 2 + σ ^ 2 : ℝ) : ℂ)) * y_c i := rfl

@[simp]
theorem mmseEqualizedComplex_apply (h_x : ι → ℂ) (σ : ℝ) (y_c : ι → ℂ) (i : ι) :
    mmseEqualizedComplex h_x σ y_c i =
      (starRingEnd ℂ (h_x i) / ((‖h_x i‖ ^ 2 + σ ^ 2 : ℝ) : ℂ)) * y_c i := rfl

/-- Real-valued Euclidean vector `y ∈ ℝ^{2k}` obtained by splitting `mmseEqualizedComplex` into
real (`Sum.inl`) and imaginary (`Sum.inr`) components via `TauCeti.complexToRealEuclidean`. -/
noncomputable def mmseEqualizedReal [Fintype ι] (h_x : ι → ℂ) (σ : ℝ) (y_c : ι → ℂ) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  TauCeti.complexToRealEuclidean ι (mmseEqualizedComplex h_x σ y_c)

/-- Definitional unfolding of `mmseEqualizedReal`. -/
theorem mmseEqualizedReal_def [Fintype ι] (h_x : ι → ℂ) (σ : ℝ) (y_c : ι → ℂ) :
    mmseEqualizedReal h_x σ y_c =
      TauCeti.complexToRealEuclidean ι (mmseEqualizedComplex h_x σ y_c) := rfl

/-- Effective real interference vector `z = [Re(h_z ⊙ z_c); Im(h_z ⊙ z_c)]` bundling the
unknown interference channel gains `h_z` with the interference symbols `z_c` (Lemma 1). -/
noncomputable def effectiveInterferenceReal [Fintype ι] (h_z z_c : ι → ℂ) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  TauCeti.complexToRealEuclidean ι (fun i ↦ h_z i * z_c i)

/-- Definitional unfolding of `effectiveInterferenceReal`. -/
theorem effectiveInterferenceReal_def [Fintype ι] (h_z z_c : ι → ℂ) :
    effectiveInterferenceReal h_z z_c =
      TauCeti.complexToRealEuclidean ι (fun i ↦ h_z i * z_c i) := rfl

/-- Per-coordinate phase-rotated noise `ñ_{c,i} = (conj(h_{x,i}) / ‖h_{x,i}‖) n_{c,i}` when
`h_{x,i} ≠ 0` (and `n_{c,i}` when `h_{x,i} = 0`), realizing `conj(h_{x,i}) n_{c,i} =
‖h_{x,i}‖ ñ_{c,i}`. -/
noncomputable def phaseRotatedNoise (h_x n_c : ι → ℂ) : ι → ℂ :=
  fun i ↦ if h_x i = 0 then n_c i else (starRingEnd ℂ (h_x i) / (‖h_x i‖ : ℂ)) * n_c i

/-- Definitional unfolding of `phaseRotatedNoise`. -/
theorem phaseRotatedNoise_def (h_x n_c : ι → ℂ) :
    phaseRotatedNoise h_x n_c =
      fun i ↦ if h_x i = 0 then n_c i else (starRingEnd ℂ (h_x i) / (‖h_x i‖ : ℂ)) * n_c i := rfl

/-- Multiplying `phaseRotatedNoise` by `‖h_{x,i}‖` recovers `conj(h_{x,i}) * n_{c,i}` for every
`h_{x,i} ∈ ℂ` (including `h_{x,i} = 0`). -/
theorem norm_mul_phaseRotatedNoise (h_x n_c : ι → ℂ) (i : ι) :
    (‖h_x i‖ : ℂ) * phaseRotatedNoise h_x n_c i = starRingEnd ℂ (h_x i) * n_c i := by
  by_cases h0 : h_x i = 0
  · simp [phaseRotatedNoise, h0]
  · have hnorm : (‖h_x i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
    simp only [phaseRotatedNoise, h0, ↓reduceIte]
    field_simp [hnorm]

/-- Phase rotation preserves the Euclidean norm of each complex noise sample. -/
theorem norm_phaseRotatedNoise (h_x n_c : ι → ℂ) (i : ι) :
    ‖phaseRotatedNoise h_x n_c i‖ = ‖n_c i‖ := by
  by_cases h0 : h_x i = 0
  · simp [phaseRotatedNoise, h0]
  · have hnorm : ‖h_x i‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    simp only [phaseRotatedNoise, h0, ↓reduceIte, norm_mul, norm_div, Complex.norm_conj,
      Complex.norm_real, Real.norm_eq_abs, abs_norm]
    rw [div_self hnorm, one_mul]

end ComplexModel

section EqualizerMatrices

variable {ι : Type*} [DecidableEq ι]

/-- Diagonal block matrix `H = diag(|h_x|, |h_x|)` in `Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ`
(Lemma 1). -/
noncomputable def channelModulusDiag (h_x : ι → ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.diagonal (Sum.elim (fun i ↦ ‖h_x i‖) (fun i ↦ ‖h_x i‖))

/-- Real-part diagonal matrix `H_x^r = diag(Re(h_x))`. -/
def channelReDiag (h_x : ι → ℂ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ (h_x i).re)

/-- Imaginary-part diagonal matrix `H_x^I = diag(Im(h_x))`. -/
def channelImDiag (h_x : ι → ℂ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ (h_x i).im)

/-- Desired-signal MMSE equalizer matrix `W_x = H^2 (H^2 + σ^2 I)^{-1}` (written `W_s` in
`ICDM-v1.tex:168` and `W_x` in Eq. (3)). -/
noncomputable def rayleighWx (h_x : ι → ℂ) (σ : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.diagonal (Sum.elim
    (fun i ↦ ‖h_x i‖ ^ 2 / (‖h_x i‖ ^ 2 + σ ^ 2))
    (fun i ↦ ‖h_x i‖ ^ 2 / (‖h_x i‖ ^ 2 + σ ^ 2)))

/-- Interference MMSE equalizer matrix
`W_z = [[H_x^r, H_x^I], [-H_x^I, H_x^r]] (H^2 + σ^2 I)^{-1}` (Lemma 1). -/
noncomputable def rayleighWz (h_x : ι → ℂ) (σ : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks
    (Matrix.diagonal (fun i ↦ (h_x i).re / (‖h_x i‖ ^ 2 + σ ^ 2)))
    (Matrix.diagonal (fun i ↦ (h_x i).im / (‖h_x i‖ ^ 2 + σ ^ 2)))
    (Matrix.diagonal (fun i ↦ -(h_x i).im / (‖h_x i‖ ^ 2 + σ ^ 2)))
    (Matrix.diagonal (fun i ↦ (h_x i).re / (‖h_x i‖ ^ 2 + σ ^ 2)))

/-- Noise-shaping MMSE equalizer matrix `W_n = H (H^2 + σ^2 I)^{-1}` (Lemma 1). -/
noncomputable def rayleighWn (h_x : ι → ℂ) (σ : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.diagonal (Sum.elim
    (fun i ↦ ‖h_x i‖ / (‖h_x i‖ ^ 2 + σ ^ 2))
    (fun i ↦ ‖h_x i‖ / (‖h_x i‖ ^ 2 + σ ^ 2)))

/-- AWGN desired-signal channel matrix `W_x = I_{2k}` (Lemma 1). -/
def awgnWx : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := 1

/-- AWGN interference channel matrix `W_z = I_{2k}` (Lemma 1). -/
def awgnWz : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := 1

/-- AWGN noise channel matrix `W_n = I_{2k}` (Lemma 1). -/
def awgnWn : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := 1

theorem rayleighWx_def (h_x : ι → ℂ) (σ : ℝ) :
    rayleighWx h_x σ = Matrix.diagonal (Sum.elim
      (fun i ↦ ‖h_x i‖ ^ 2 / (‖h_x i‖ ^ 2 + σ ^ 2))
      (fun i ↦ ‖h_x i‖ ^ 2 / (‖h_x i‖ ^ 2 + σ ^ 2))) := rfl

theorem rayleighWz_def (h_x : ι → ℂ) (σ : ℝ) :
    rayleighWz h_x σ = Matrix.fromBlocks
      (Matrix.diagonal (fun i ↦ (h_x i).re / (‖h_x i‖ ^ 2 + σ ^ 2)))
      (Matrix.diagonal (fun i ↦ (h_x i).im / (‖h_x i‖ ^ 2 + σ ^ 2)))
      (Matrix.diagonal (fun i ↦ -(h_x i).im / (‖h_x i‖ ^ 2 + σ ^ 2)))
      (Matrix.diagonal (fun i ↦ (h_x i).re / (‖h_x i‖ ^ 2 + σ ^ 2))) := rfl

theorem rayleighWn_def (h_x : ι → ℂ) (σ : ℝ) :
    rayleighWn h_x σ = Matrix.diagonal (Sum.elim
      (fun i ↦ ‖h_x i‖ / (‖h_x i‖ ^ 2 + σ ^ 2))
      (fun i ↦ ‖h_x i‖ / (‖h_x i‖ ^ 2 + σ ^ 2))) := rfl

/-- Closed-form inverse of `H^2 + σ^2 I` for nonzero noise standard deviation `σ ≠ 0`. -/
private lemma inv_channelModulusDiag_sq_add_smul [Fintype ι] (h_x : ι → ℂ) {σ : ℝ} (hσ : σ ≠ 0) :
    (channelModulusDiag h_x ^ 2 + (σ ^ 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))⁻¹ =
      Matrix.diagonal (Sum.elim
        (fun i ↦ (‖h_x i‖ ^ 2 + σ ^ 2)⁻¹)
        (fun i ↦ (‖h_x i‖ ^ 2 + σ ^ 2)⁻¹)) := by
  let d : ι ⊕ ι → ℝ := Sum.elim (fun i ↦ ‖h_x i‖ ^ 2 + σ ^ 2) (fun i ↦ ‖h_x i‖ ^ 2 + σ ^ 2)
  have hd_ne : ∀ a, d a ≠ 0 := fun a ↦ by
    rcases a with i | i <;>
      exact ne_of_gt (by positivity : 0 < ‖h_x i‖ ^ 2 + σ ^ 2)
  have hdiag :
      channelModulusDiag h_x ^ 2 + (σ ^ 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) =
        Matrix.diagonal d := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;>
      by_cases hij : i = j <;> simp [d, channelModulusDiag, sq, hij]
  rw [hdiag]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with a
  rcases a with i | i <;> exact mul_inv_cancel₀ (hd_ne _)

/-- `rayleighWx` equals the matrix product `H^2 (H^2 + σ^2 I)^{-1}` when `σ ≠ 0`. -/
theorem rayleighWx_eq_mul_inv [Fintype ι] (h_x : ι → ℂ) {σ : ℝ} (hσ : σ ≠ 0) :
    rayleighWx h_x σ =
      channelModulusDiag h_x ^ 2 *
        (channelModulusDiag h_x ^ 2 + (σ ^ 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))⁻¹ := by
  rw [inv_channelModulusDiag_sq_add_smul h_x hσ]
  ext a b
  rcases a with i | i <;> rcases b with j | j <;>
    by_cases hij : i = j <;>
    simp [rayleighWx, channelModulusDiag, sq, div_eq_mul_inv, hij]

/-- `rayleighWn` equals the matrix product `H (H^2 + σ^2 I)^{-1}` when `σ ≠ 0`. -/
theorem rayleighWn_eq_mul_inv [Fintype ι] (h_x : ι → ℂ) {σ : ℝ} (hσ : σ ≠ 0) :
    rayleighWn h_x σ =
      channelModulusDiag h_x *
        (channelModulusDiag h_x ^ 2 + (σ ^ 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))⁻¹ := by
  rw [inv_channelModulusDiag_sq_add_smul h_x hσ]
  ext a b
  rcases a with i | i <;> rcases b with j | j <;>
    by_cases hij : i = j <;>
    simp [rayleighWn, channelModulusDiag, sq, div_eq_mul_inv, hij]

/-- `rayleighWz` equals the block product
`[[H_x^r, H_x^I], [-H_x^I, H_x^r]] (H^2 + σ^2 I)^{-1}` when `σ ≠ 0`. -/
theorem rayleighWz_eq_mul_inv [Fintype ι] (h_x : ι → ℂ) {σ : ℝ} (hσ : σ ≠ 0) :
    rayleighWz h_x σ =
      Matrix.fromBlocks (channelReDiag h_x) (channelImDiag h_x)
        (-channelImDiag h_x) (channelReDiag h_x) *
        (channelModulusDiag h_x ^ 2 + (σ ^ 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))⁻¹ := by
  rw [inv_channelModulusDiag_sq_add_smul h_x hσ]
  ext a b
  rcases a with i | i <;> rcases b with j | j <;>
    by_cases hij : i = j <;>
    simp [rayleighWz, channelReDiag, channelImDiag, div_eq_mul_inv, hij]

/-- `rayleighWn` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_rayleighWn (h_x : ι → ℂ) (σ : ℝ) :
    (rayleighWn h_x σ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.diagonal_transpose _

/-- `rayleighWn` is invertible whenever every desired channel gain `h_{x,i}` is nonzero and
`σ ≠ 0`. -/
theorem isUnit_rayleighWn [Fintype ι] {h_x : ι → ℂ} (hh : ∀ i, h_x i ≠ 0)
    {σ : ℝ} (hσ : σ ≠ 0) :
    IsUnit (rayleighWn h_x σ) := by
  rw [rayleighWn, Matrix.isUnit_diagonal]
  exact Pi.isUnit_iff.mpr fun a ↦ by
    rcases a with i | i <;>
      exact isUnit_iff_ne_zero.mpr (div_ne_zero (norm_ne_zero_iff.mpr (hh i)) (by positivity))

/-- `rayleighWz * (rayleighWz)ᵀ` equals `rayleighWn ^ 2`. -/
theorem rayleighWz_mul_transpose [Fintype ι] (h_x : ι → ℂ) (σ : ℝ) :
    rayleighWz h_x σ * (rayleighWz h_x σ)ᵀ = rayleighWn h_x σ ^ 2 := by
  let d_re : ι → ℝ := fun i ↦ (h_x i).re / (‖h_x i‖ ^ 2 + σ ^ 2)
  let d_im : ι → ℝ := fun i ↦ (h_x i).im / (‖h_x i‖ ^ 2 + σ ^ 2)
  let d_n : ι → ℝ := fun i ↦ ‖h_x i‖ / (‖h_x i‖ ^ 2 + σ ^ 2)
  have hWz : rayleighWz h_x σ =
      Matrix.fromBlocks (Matrix.diagonal d_re) (Matrix.diagonal d_im)
        (Matrix.diagonal (-d_im)) (Matrix.diagonal d_re) := by
    rw [rayleighWz]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [d_im, hij, neg_div]
  have hWzT :
      (Matrix.fromBlocks (Matrix.diagonal d_re) (Matrix.diagonal d_im)
        (Matrix.diagonal (-d_im)) (Matrix.diagonal d_re))ᵀ =
      Matrix.fromBlocks (Matrix.diagonal d_re) (Matrix.diagonal (-d_im))
        (Matrix.diagonal d_im) (Matrix.diagonal d_re) := by
    rw [Matrix.fromBlocks_transpose, Matrix.diagonal_transpose, Matrix.diagonal_transpose,
      Matrix.diagonal_transpose]
  have hdiag_sq : (fun i ↦ d_re i * d_re i + d_im i * d_im i) = d_n * d_n := by
    ext i
    have hnorm : (h_x i).re ^ 2 + (h_x i).im ^ 2 = ‖h_x i‖ ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    simp only [Pi.mul_apply, d_re, d_im, d_n]
    rw [← sq, ← sq, ← sq, div_pow, div_pow, div_pow, ← add_div, hnorm]
  rw [hWz, hWzT, Matrix.fromBlocks_multiply]
  have h11 : Matrix.diagonal d_re * Matrix.diagonal d_re +
      Matrix.diagonal d_im * Matrix.diagonal d_im = Matrix.diagonal (d_n * d_n) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, hdiag_sq]
  have h12 : Matrix.diagonal d_re * Matrix.diagonal (-d_im) +
      Matrix.diagonal d_im * Matrix.diagonal d_re = 0 := by
    ext i j
    by_cases hij : i = j <;> simp [hij, mul_comm]
  have h21 : Matrix.diagonal (-d_im) * Matrix.diagonal d_re +
      Matrix.diagonal d_re * Matrix.diagonal d_im = 0 := by
    ext i j
    by_cases hij : i = j <;> simp [hij, mul_comm]
  have h22 : Matrix.diagonal (-d_im) * Matrix.diagonal (-d_im) +
      Matrix.diagonal d_re * Matrix.diagonal d_re = Matrix.diagonal (d_n * d_n) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
    have hneg : (fun i ↦ (-d_im) i * (-d_im) i + d_re i * d_re i) = d_n * d_n := by
      rw [← hdiag_sq]
      ext i
      dsimp
      ring
    rw [hneg]
  rw [h11, h12, h21, h22, Matrix.fromBlocks_diagonal, sq, rayleighWn,
    Matrix.diagonal_mul_diagonal]
  congr 1
  ext a
  rcases a with i | i <;> rfl

/-- Diagonal structure of `W_x W_xᵀ + W_z W_zᵀ` (`ICDM-v1.tex:444`):
`rayleighWx h_x σ * (rayleighWx h_x σ)ᵀ + rayleighWz h_x σ * (rayleighWz h_x σ)ᵀ` is diagonal
with both the `Sum.inl i` and `Sum.inr i` diagonal entries equal to
`(|h_{x,i}|^4 + |h_{x,i}|^2) / (|h_{x,i}|^2 + σ^2)^2`. -/
theorem rayleigh_gram_sum_eq_diagonal [Fintype ι] (h_x : ι → ℂ) (σ : ℝ) :
    rayleighWx h_x σ * (rayleighWx h_x σ)ᵀ + rayleighWz h_x σ * (rayleighWz h_x σ)ᵀ =
      Matrix.diagonal (Sum.elim
        (fun i ↦ (‖h_x i‖ ^ 4 + ‖h_x i‖ ^ 2) / (‖h_x i‖ ^ 2 + σ ^ 2) ^ 2)
        (fun i ↦ (‖h_x i‖ ^ 4 + ‖h_x i‖ ^ 2) / (‖h_x i‖ ^ 2 + σ ^ 2) ^ 2)) := by
  rw [rayleighWz_mul_transpose, rayleighWx, rayleighWn, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_pow, Matrix.diagonal_add]
  congr 1
  ext a
  rcases a with i | i <;>
    simp only [Pi.pow_apply, Sum.elim_inl, Sum.elim_inr] <;>
    rw [← sq, div_pow, div_pow, ← add_div, add_comm] <;>
    ring_nf

/-- Entrywise diagonal evaluation of `W_x W_xᵀ + W_z W_zᵀ` at `Sum.inl i` and `Sum.inr i`
(`ICDM-v1.tex:444`). -/
theorem rayleigh_gram_sum_apply [Fintype ι] (h_x : ι → ℂ) (σ : ℝ) (i : ι) :
    (rayleighWx h_x σ * (rayleighWx h_x σ)ᵀ + rayleighWz h_x σ * (rayleighWz h_x σ)ᵀ)
      (Sum.inl i) (Sum.inl i) =
        (‖h_x i‖ ^ 4 + ‖h_x i‖ ^ 2) / (‖h_x i‖ ^ 2 + σ ^ 2) ^ 2 ∧
    (rayleighWx h_x σ * (rayleighWx h_x σ)ᵀ + rayleighWz h_x σ * (rayleighWz h_x σ)ᵀ)
      (Sum.inr i) (Sum.inr i) =
        (‖h_x i‖ ^ 4 + ‖h_x i‖ ^ 2) / (‖h_x i‖ ^ 2 + σ ^ 2) ^ 2 := by
  rw [rayleigh_gram_sum_eq_diagonal]
  simp

end EqualizerMatrices

section Lemma1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 1 (Rayleigh fading with MMSE equalization, pathwise form)** (Lemma 1,
Eq. (3)):
The real-valued MMSE-equalized vector `y = mmseEqualizedReal h_x σ y_c` decomposes identically as
`y = √P_x W_x x + √P_z W_z z + W_n ñ`, where `x = complexToRealEuclidean ι x_c`,
`z = effectiveInterferenceReal h_z z_c`, and
`ñ = complexToRealEuclidean ι (phaseRotatedNoise h_x n_c)`. -/
theorem lemma1_rayleigh_pathwise (P_x P_z σ : ℝ) (h_x h_z x_c z_c n_c : ι → ℂ) :
    mmseEqualizedReal h_x σ (complexReceivedSignal P_x P_z h_x h_z x_c z_c n_c) =
      Real.sqrt P_x •
        (rayleighWx h_x σ).toEuclideanLin (TauCeti.complexToRealEuclidean ι x_c) +
      Real.sqrt P_z •
        (rayleighWz h_x σ).toEuclideanLin (effectiveInterferenceReal h_z z_c) +
      (rayleighWn h_x σ).toEuclideanLin
        (TauCeti.complexToRealEuclidean ι (phaseRotatedNoise h_x n_c)) := by
  have hconj : ∀ i, h_x i * starRingEnd ℂ (h_x i) = ((‖h_x i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  have hdiv : ∀ (i : ι) (w : ℂ),
      mmseEqualizedComplex h_x σ (fun _ ↦ w) i =
        (‖h_x i‖ ^ 2 + σ ^ 2)⁻¹ • (starRingEnd ℂ (h_x i) * w) := fun i w ↦ by
    dsimp only [mmseEqualizedComplex]
    rw [div_mul_eq_mul_div, div_eq_mul_inv, mul_comm, Complex.real_smul, Complex.ofReal_inv]
  have hterm :
      mmseEqualizedComplex h_x σ (complexReceivedSignal P_x P_z h_x h_z x_c z_c n_c) =
        fun i ↦ (‖h_x i‖ ^ 2 + σ ^ 2)⁻¹ •
          ((Real.sqrt P_x : ℂ) * ((‖h_x i‖ ^ 2 : ℝ) : ℂ) * x_c i +
           (Real.sqrt P_z : ℂ) * (starRingEnd ℂ (h_x i) * h_z i * z_c i) +
           (‖h_x i‖ : ℂ) * phaseRotatedNoise h_x n_c i) := funext fun i ↦ by
    change mmseEqualizedComplex h_x σ
      (fun _ ↦ complexReceivedSignal P_x P_z h_x h_z x_c z_c n_c i) i = _
    rw [hdiv]
    dsimp only [complexReceivedSignal]
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_comm _ (h_x i),
      ← mul_assoc, hconj, ← mul_assoc, mul_comm _ (h_z i), mul_assoc (starRingEnd ℂ (h_x i)),
      ← norm_mul_phaseRotatedNoise h_x n_c i]
    congr 1
    ring
  ext a
  rcases a with i | i
  · rw [mmseEqualizedReal, hterm, TauCeti.complexToRealEuclidean_apply, Sum.elim_inl]
    simp [-Complex.real_smul, -Complex.ofReal_pow, Complex.smul_re, Complex.ofReal_re,
      Complex.ofReal_im, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal_apply,
      effectiveInterferenceReal, rayleighWx, rayleighWz, rayleighWn, Complex.mul_re]
    ring
  · rw [mmseEqualizedReal, hterm, TauCeti.complexToRealEuclidean_apply, Sum.elim_inr]
    simp [-Complex.real_smul, -Complex.ofReal_pow, Complex.smul_im, Complex.ofReal_re,
      Complex.ofReal_im, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal_apply,
      effectiveInterferenceReal, rayleighWx, rayleighWz, rayleighWn, Complex.mul_im]
    ring

/-- **Lemma 1 (Distributional noise-shaping equivalence)** (Lemma 1):
For isotropic real Gaussian noise `n ~ N(0, (σ^2 / 2) I_{2k})` on `EuclideanSpace ℝ (ι ⊕ ι)`,
applying the complex-conjugation equalizer map `(rayleighWz h_x σ).toEuclideanLin` yields the
exact same multivariate Gaussian distribution `N(0, (σ^2 / 2) W_n^2)` as
`(rayleighWn h_x σ).toEuclideanLin n` (holding for all `h_x`, including `h_x i = 0`). -/
theorem lemma1_rayleigh_noise_law (h_x : ι → ℂ) (σ : ℝ) :
    (multivariateGaussian 0 ((σ ^ 2 / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).map
        (rayleighWz h_x σ).toEuclideanLin =
      (multivariateGaussian 0 ((σ ^ 2 / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).map
        (rayleighWn h_x σ).toEuclideanLin := by
  have h1 : (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hcov : ((σ ^ 2 / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).PosSemidef :=
    h1.smul (by positivity)
  have hmap1 :
      (multivariateGaussian 0 ((σ ^ 2 / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).map
          (rayleighWz h_x σ).toEuclideanLin =
        multivariateGaussian 0
          (rayleighWz h_x σ * ((σ ^ 2 / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) *
            (rayleighWz h_x σ)ᵀ) := by
    simpa using TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (ι ⊕ ι)) hcov (rayleighWz h_x σ) 0
  have hmap2 :
      (multivariateGaussian 0 ((σ ^ 2 / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).map
          (rayleighWn h_x σ).toEuclideanLin =
        multivariateGaussian 0
          (rayleighWn h_x σ * ((σ ^ 2 / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) *
            (rayleighWn h_x σ)ᵀ) := by
    simpa using TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (ι ⊕ ι)) hcov (rayleighWn h_x σ) 0
  rw [hmap1, hmap2]
  congr 1
  have hWnT : (rayleighWn h_x σ)ᵀ = rayleighWn h_x σ := Matrix.diagonal_transpose _
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, rayleighWz_mul_transpose, hWnT, sq]

/-- **Lemma 1 (AWGN channel specialization)** (Lemma 1):
Under the AWGN channel (`h_x = 1`, `h_z = 1`, without MMSE scaling), the real-valued received
vector `y = complexToRealEuclidean ι (complexReceivedSignal P_x P_z 1 1 x_c z_c n_c)` satisfies
`y = √P_x W_x x + √P_z W_z z + W_n n` with `W_x = W_z = W_n = I_{2k}`. -/
theorem lemma1_awgn (P_x P_z : ℝ) (x_c z_c n_c : ι → ℂ) :
    TauCeti.complexToRealEuclidean ι (complexReceivedSignal P_x P_z 1 1 x_c z_c n_c) =
      Real.sqrt P_x •
        (awgnWx : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).toEuclideanLin
          (TauCeti.complexToRealEuclidean ι x_c) +
      Real.sqrt P_z •
        (awgnWz : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).toEuclideanLin (effectiveInterferenceReal 1 z_c) +
      (awgnWn : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).toEuclideanLin
        (TauCeti.complexToRealEuclidean ι n_c) := by
  ext a
  rcases a with i | i <;>
    simp [awgnWx, awgnWz, awgnWn, complexReceivedSignal, effectiveInterferenceReal]

end Lemma1

end Papers.arxiv_2505_19983
