module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Filip Bělík, Yanlai Chen, Akil Narayan, "Greedy Rational
Approximation for Frequency-Domain Model Reduction of Parametric LTI Systems",
arXiv:2512.23814 (v1), https://arxiv.org/abs/2512.23814. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2512_23814/README.md. -/

public import PaperLib.LinearAlgebra.Matrix.PencilPoleResidue.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Parameter-Affine Decompositions, Frequency-Domain Lifts, and Rational Transfer Functions

Algebraic foundations for frequency-domain model order reduction of parameter-affine linear
time-invariant (LTI) systems (`arXiv:2512.23814v1`, Sections 2.1, 2.2, 3.1, and 3.3):
1. **Real-affine matrices and vectors** (`LTI.affineParametricMatrix`, `LTI.affineParametricVec`):
   $\sum_j \theta_j(p) A_j$ and $\sum_j \theta_j(p) b_j$ with $\theta_j(p) \in \mathbb{R}$,
   linearity, conjugate-transpose, and complex-to-real (`σ ⊕ σ`) splitting.
2. **Stationary frequency-domain affine lift** (`LTI.stateTransfer`, `LTI.affineFreqMatrix`,
   `LTI.freqTheta`, `LTI.freqMats`, `LTI.concatFreqTheta`, `LTI.concatRhsVec`,
   `LTI.concatRhsTheta`, `LTI.concatRhsVecs`): $(i\omega I - A(p)) w_k = b_k(p)$ along $s = i\omega$
   ($\omega \in \mathbb{R}$) and over $(\omega, p, k) \in \mathbb{R} \times P \times
   \iota_{\mathrm{in}}$.
3. **Petrov-Galerkin and Galerkin projection inheritance**
   (`LTI.conjTranspose_mul_affineParametricMatrix_mul`,
   `LTI.conjTranspose_mulVec_affineParametricVec`, `LTI.conjTranspose_mul_affineFreqMatrix_mul`,
   `LTI.galerkinReducedMats`, `LTI.galerkinReducedVecs`, `LTI.galerkin_affineFreqMatrix_eq`,
   `LTI.galerkin_affineParametricVec_eq`): offline precomputable reduced arrays
   $\widetilde{M}_j = \Phi^{\mathrm{H}} M_j \Phi$ and $\widetilde{b}_j = \Phi^{\mathrm{H}} b_j$.
4. **Multivariate rationality of transfer functions** (`LTI.coordAffineMatrix`,
   `LTI.polyAffineMatrix`, `LTI.polyPencilMatrix`, `LTI.transferDenomPoly`, `LTI.stateNumerPoly`,
   `LTI.transferNumerPoly`, `LTI.romTransferDenomPoly`, `LTI.romTransferNumerPoly`,
   `LTI.toImagFreqPoly`): Cramer/adjugate polynomial ratios over `MvPolynomial (Option (Fin d)) ℂ`
   for $W(s; p)$, $H(s; p)$, $\widetilde{W}(s; p)$, $\Phi \widetilde{W}(s; p)$, and
   $\widetilde{H}(s; p)$ over $(s, p)$ and over real $(\omega, p)$ when $s = i\omega$, plus a
   coupled `Fin 2` rational evaluation witness.

## Main declarations

* `LTI.affineParametricMatrix`, `LTI.affineParametricVec`,
  `LTI.affineParametricMatrix_complex_eq_real_split`,
  `LTI.affineParametricVec_complex_eq_real_split`.
* `LTI.stateTransfer`, `LTI.affineFreqMatrix`, `LTI.freqTheta`, `LTI.freqMats`,
  `LTI.affineFreqMatrix_eq_affineParametricMatrix`, `LTI.concatFreqTheta`, `LTI.concatRhsVec`,
  `LTI.concatRhsTheta`, `LTI.concatRhsVecs`, `LTI.concatRhsVec_eq_joint_affineParametricVec`.
* `LTI.conjTranspose_mul_affineParametricMatrix_mul`,
  `LTI.conjTranspose_mulVec_affineParametricVec`, `LTI.conjTranspose_mul_affineFreqMatrix_mul`,
  `LTI.galerkinReducedMats`, `LTI.galerkinReducedVecs`, `LTI.galerkin_affineFreqMatrix_eq`,
  `LTI.galerkin_affineParametricVec_eq`.
* `LTI.coordAffineMatrix`, `LTI.polyAffineMatrix`, `LTI.polyPencilMatrix`,
  `LTI.transferDenomPoly`, `LTI.stateNumerPoly`, `LTI.transferNumerPoly`,
  `LTI.stateTransfer_coordAffineMatrix_eq_eval_div`,
  `LTI.pencilTransfer_coordAffineMatrix_eq_eval_div`,
  `LTI.pencilTransfer_affineMap_exists_mvPolynomial_div`, `LTI.rom_pencilTransfer_eq_eval_div`,
  `LTI.toImagFreqPoly`, `LTI.rom_freq_transfer_eq_eval_div`,
  `LTI.exists_fin2_multivariate_rational_witness`.

## Source correspondence

Corresponds to `contents.tex` (`arXiv:2512.23814v1`):
* Section 2.1 (`\label{eq:W_transfer}`, line 86): `LTI.stateTransfer`,
  `LTI.pencilTransfer_one_eq_mul_stateTransfer`, `LTI.stateTransfer_coordAffineMatrix_eq_eval_div`,
  `LTI.pencilTransfer_coordAffineMatrix_eq_eval_div`,
  `LTI.pencilTransfer_affineMap_exists_mvPolynomial_div`.
* Section 2.2 & Section 3.1:
  `LTI.concatFreqTheta`, `LTI.concatRhsVec`, `LTI.col_stateTransfer_im_eq_inv_mulVec`,
  `LTI.affineFreqMatrix_mulVec_eq_iff_of_isUnit`.
* Section 3.3 (`\label{ssec:affine}`, lines 236–257):
  `LTI.affineParametricMatrix`, `LTI.affineParametricVec`,
  `LTI.affineParametricMatrix_complex_eq_real_split`,
  `LTI.affineParametricVec_complex_eq_real_split`, `LTI.affineFreqMatrix_eq_affineParametricMatrix`,
  `LTI.conjTranspose_mul_affineParametricMatrix_mul`,
  `LTI.conjTranspose_mulVec_affineParametricVec`, `LTI.conjTranspose_mul_affineFreqMatrix_mul`,
  `LTI.galerkin_affineFreqMatrix_eq`, `LTI.galerkin_affineParametricVec_eq`,
  `LTI.rom_pencilTransfer_eq_eval_div`, `LTI.rom_freq_transfer_eq_eval_div`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_23814

namespace LTI

open scoped Matrix

/-! ### 1. Real-Affine Parameter-Dependent Matrices and Vectors -/

section AffineMatrix

variable {P ι κ σ : Type*} [Fintype σ]

/-- Parameter-dependent complex matrix with real-valued scalar coefficient functions:
$A(p) = \sum_{j \in \sigma} \theta_j(p) A_j$. -/
noncomputable def affineParametricMatrix
    (θ : σ → P → ℝ) (A : σ → Matrix ι κ ℂ) (p : P) : Matrix ι κ ℂ := ∑ j, (θ j p : ℂ) • A j
theorem affineParametricMatrix_def (θ : σ → P → ℝ) (A : σ → Matrix ι κ ℂ) (p : P) :
    affineParametricMatrix θ A p = ∑ j, (θ j p : ℂ) • A j := rfl

@[simp, grind =] theorem affineParametricMatrix_apply (θ : σ → P → ℝ) (A : σ → Matrix ι κ ℂ)
    (p : P) (i : ι) (k : κ) : affineParametricMatrix θ A p i k = ∑ j, (θ j p : ℂ) * A j i k := by
  rw [affineParametricMatrix, Matrix.sum_apply]; simp only [Matrix.smul_apply, smul_eq_mul]

/-- Equivalence between complex-coerced and direct real scalar action in
`LTI.affineParametricMatrix`. -/
theorem affineParametricMatrix_eq_sum_real_smul (θ : σ → P → ℝ) (A : σ → Matrix ι κ ℂ) (p : P) :
    affineParametricMatrix θ A p = ∑ j, θ j p • A j := by
  ext i k; rw [affineParametricMatrix_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, Complex.real_smul]

@[simp, grind =] theorem affineParametricMatrix_zero_left (A : σ → Matrix ι κ ℂ) (p : P) :
    affineParametricMatrix (0 : σ → P → ℝ) A p = 0 := by
  simp only [affineParametricMatrix, Pi.zero_apply, Complex.ofReal_zero, zero_smul,
    Finset.sum_const_zero]
@[simp, grind =] theorem affineParametricMatrix_zero_right (θ : σ → P → ℝ) (p : P) :
    affineParametricMatrix θ (0 : σ → Matrix ι κ ℂ) p = 0 := by
  simp only [affineParametricMatrix, Pi.zero_apply, smul_zero, Finset.sum_const_zero]
@[simp, grind =] theorem affineParametricMatrix_of_isEmpty [IsEmpty σ] (θ : σ → P → ℝ)
    (A : σ → Matrix ι κ ℂ) (p : P) : affineParametricMatrix θ A p = 0 := by
  simp only [affineParametricMatrix, Finset.univ_eq_empty, Finset.sum_empty]

theorem affineParametricMatrix_add_left (θ₁ θ₂ : σ → P → ℝ) (A : σ → Matrix ι κ ℂ) (p : P) :
    affineParametricMatrix (θ₁ + θ₂) A p =
      affineParametricMatrix θ₁ A p + affineParametricMatrix θ₂ A p := by
  simp only [affineParametricMatrix, Pi.add_apply, Complex.ofReal_add, add_smul,
    Finset.sum_add_distrib]
theorem affineParametricMatrix_add_right (θ : σ → P → ℝ) (A₁ A₂ : σ → Matrix ι κ ℂ) (p : P) :
    affineParametricMatrix θ (A₁ + A₂) p =
      affineParametricMatrix θ A₁ p + affineParametricMatrix θ A₂ p := by
  simp only [affineParametricMatrix, Pi.add_apply, smul_add, Finset.sum_add_distrib]
theorem affineParametricMatrix_neg_left (θ : σ → P → ℝ) (A : σ → Matrix ι κ ℂ) (p : P) :
    affineParametricMatrix (-θ) A p = -affineParametricMatrix θ A p := by
  simp only [affineParametricMatrix, Pi.neg_apply, Complex.ofReal_neg, neg_smul,
    Finset.sum_neg_distrib]
theorem affineParametricMatrix_neg_right (θ : σ → P → ℝ) (A : σ → Matrix ι κ ℂ) (p : P) :
    affineParametricMatrix θ (-A) p = -affineParametricMatrix θ A p := by
  simp only [affineParametricMatrix, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]
theorem affineParametricMatrix_sub_left (θ₁ θ₂ : σ → P → ℝ) (A : σ → Matrix ι κ ℂ) (p : P) :
    affineParametricMatrix (θ₁ - θ₂) A p =
      affineParametricMatrix θ₁ A p - affineParametricMatrix θ₂ A p := by
  rw [sub_eq_add_neg, affineParametricMatrix_add_left, affineParametricMatrix_neg_left,
    ← sub_eq_add_neg]
theorem affineParametricMatrix_sub_right (θ : σ → P → ℝ) (A₁ A₂ : σ → Matrix ι κ ℂ) (p : P) :
    affineParametricMatrix θ (A₁ - A₂) p =
      affineParametricMatrix θ A₁ p - affineParametricMatrix θ A₂ p := by
  rw [sub_eq_add_neg, affineParametricMatrix_add_right, affineParametricMatrix_neg_right,
    ← sub_eq_add_neg]
theorem affineParametricMatrix_smul_left (c : ℝ) (θ : σ → P → ℝ) (A : σ → Matrix ι κ ℂ) (p : P) :
    affineParametricMatrix (c • θ) A p = (c : ℂ) • affineParametricMatrix θ A p := by
  simp only [affineParametricMatrix, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul,
    Finset.smul_sum]
theorem affineParametricMatrix_smul_right (z : ℂ) (θ : σ → P → ℝ) (A : σ → Matrix ι κ ℂ) (p : P) :
    affineParametricMatrix θ (fun j ↦ z • A j) p = z • affineParametricMatrix θ A p := by
  rw [affineParametricMatrix, affineParametricMatrix, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

/-- Conjugate transpose commutes with `LTI.affineParametricMatrix` without conjugating the
real-valued scalar coefficients. -/
theorem conjTranspose_affineParametricMatrix (θ : σ → P → ℝ) (A : σ → Matrix ι κ ℂ) (p : P) :
    (affineParametricMatrix θ A p)ᴴ = affineParametricMatrix θ (fun j ↦ (A j)ᴴ) p := by
  ext k i; simp only [Matrix.conjTranspose_apply, affineParametricMatrix_apply, star_sum,
    star_mul', Complex.star_def, Complex.conj_ofReal]
theorem transpose_affineParametricMatrix (θ : σ → P → ℝ) (A : σ → Matrix ι κ ℂ) (p : P) :
    (affineParametricMatrix θ A p)ᵀ = affineParametricMatrix θ (fun j ↦ (A j)ᵀ) p := by
  ext k i; simp only [Matrix.transpose_apply, affineParametricMatrix_apply]

/-- Parameter-dependent complex vector with real-valued scalar coefficient functions:
$b(p) = \sum_{j \in \sigma} \theta_j(p) b_j$. -/
noncomputable def affineParametricVec (θ : σ → P → ℝ) (b : σ → (ι → ℂ)) (p : P) : ι → ℂ :=
  ∑ j, (θ j p : ℂ) • b j
theorem affineParametricVec_def (θ : σ → P → ℝ) (b : σ → (ι → ℂ)) (p : P) :
    affineParametricVec θ b p = ∑ j, (θ j p : ℂ) • b j := rfl

@[simp, grind =] theorem affineParametricVec_apply (θ : σ → P → ℝ) (b : σ → (ι → ℂ)) (p : P)
    (i : ι) : affineParametricVec θ b p i = ∑ j, (θ j p : ℂ) * b j i := by
  rw [affineParametricVec, Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]

/-- Equivalence between complex-coerced and direct real scalar action in
`LTI.affineParametricVec`. -/
theorem affineParametricVec_eq_sum_real_smul (θ : σ → P → ℝ) (b : σ → (ι → ℂ)) (p : P) :
    affineParametricVec θ b p = ∑ j, θ j p • b j := by
  ext i; rw [affineParametricVec_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, Complex.real_smul]

@[simp, grind =] theorem affineParametricVec_zero_left (b : σ → (ι → ℂ)) (p : P) :
    affineParametricVec (0 : σ → P → ℝ) b p = 0 := by
  simp only [affineParametricVec, Pi.zero_apply, Complex.ofReal_zero, zero_smul,
    Finset.sum_const_zero]
@[simp, grind =] theorem affineParametricVec_zero_right (θ : σ → P → ℝ) (p : P) :
    affineParametricVec θ (0 : σ → (ι → ℂ)) p = 0 := by
  simp only [affineParametricVec, Pi.zero_apply, smul_zero, Finset.sum_const_zero]
@[simp, grind =] theorem affineParametricVec_of_isEmpty [IsEmpty σ] (θ : σ → P → ℝ)
    (b : σ → (ι → ℂ)) (p : P) : affineParametricVec θ b p = 0 := by
  simp only [affineParametricVec, Finset.univ_eq_empty, Finset.sum_empty]

theorem affineParametricVec_add_left (θ₁ θ₂ : σ → P → ℝ) (b : σ → (ι → ℂ)) (p : P) :
    affineParametricVec (θ₁ + θ₂) b p =
      affineParametricVec θ₁ b p + affineParametricVec θ₂ b p := by
  simp only [affineParametricVec, Pi.add_apply, Complex.ofReal_add, add_smul,
    Finset.sum_add_distrib]
theorem affineParametricVec_add_right (θ : σ → P → ℝ) (b₁ b₂ : σ → (ι → ℂ)) (p : P) :
    affineParametricVec θ (b₁ + b₂) p =
      affineParametricVec θ b₁ p + affineParametricVec θ b₂ p := by
  simp only [affineParametricVec, Pi.add_apply, smul_add, Finset.sum_add_distrib]
theorem affineParametricVec_neg_left (θ : σ → P → ℝ) (b : σ → (ι → ℂ)) (p : P) :
    affineParametricVec (-θ) b p = -affineParametricVec θ b p := by
  simp only [affineParametricVec, Pi.neg_apply, Complex.ofReal_neg, neg_smul,
    Finset.sum_neg_distrib]
theorem affineParametricVec_neg_right (θ : σ → P → ℝ) (b : σ → (ι → ℂ)) (p : P) :
    affineParametricVec θ (-b) p = -affineParametricVec θ b p := by
  simp only [affineParametricVec, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]
theorem affineParametricVec_sub_left (θ₁ θ₂ : σ → P → ℝ) (b : σ → (ι → ℂ)) (p : P) :
    affineParametricVec (θ₁ - θ₂) b p =
      affineParametricVec θ₁ b p - affineParametricVec θ₂ b p := by
  rw [sub_eq_add_neg, affineParametricVec_add_left, affineParametricVec_neg_left,
    ← sub_eq_add_neg]
theorem affineParametricVec_sub_right (θ : σ → P → ℝ) (b₁ b₂ : σ → (ι → ℂ)) (p : P) :
    affineParametricVec θ (b₁ - b₂) p =
      affineParametricVec θ b₁ p - affineParametricVec θ b₂ p := by
  rw [sub_eq_add_neg, affineParametricVec_add_right, affineParametricVec_neg_right,
    ← sub_eq_add_neg]
theorem affineParametricVec_smul_left (c : ℝ) (θ : σ → P → ℝ) (b : σ → (ι → ℂ)) (p : P) :
    affineParametricVec (c • θ) b p = (c : ℂ) • affineParametricVec θ b p := by
  simp only [affineParametricVec, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul,
    Finset.smul_sum]
theorem affineParametricVec_smul_right (z : ℂ) (θ : σ → P → ℝ) (b : σ → (ι → ℂ)) (p : P) :
    affineParametricVec θ (fun j ↦ z • b j) p = z • affineParametricVec θ b p := by
  rw [affineParametricVec, affineParametricVec, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

theorem col_affineParametricMatrix (θ : σ → P → ℝ) (A : σ → Matrix ι κ ℂ) (p : P) (k : κ) :
    (affineParametricMatrix θ A p).col k = affineParametricVec θ (fun j ↦ (A j).col k) p := by
  ext i; simp only [Matrix.col_apply, affineParametricMatrix_apply, affineParametricVec_apply]
theorem row_affineParametricMatrix (θ : σ → P → ℝ) (A : σ → Matrix ι κ ℂ) (p : P) (i : ι) :
    (affineParametricMatrix θ A p).row i = affineParametricVec θ (fun j ↦ (A j).row i) p := by
  ext k; simp only [Matrix.row_apply, affineParametricMatrix_apply, affineParametricVec_apply]

/-- Action of `LTI.affineParametricMatrix` on `v` yields an `LTI.affineParametricVec`. -/
theorem affineParametricMatrix_mulVec [Fintype κ] (θ : σ → P → ℝ) (A : σ → Matrix ι κ ℂ) (p : P)
    (v : κ → ℂ) :
    affineParametricMatrix θ A p *ᵥ v = affineParametricVec θ (fun j ↦ A j *ᵥ v) p := by
  ext i
  simp only [Matrix.mulVec, dotProduct, affineParametricMatrix_apply, affineParametricVec_apply]
  calc
    ∑ k, (∑ j, (θ j p : ℂ) * A j i k) * v k
      = ∑ k, ∑ j, (θ j p : ℂ) * (A j i k * v k) := Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
    _ = ∑ j, (θ j p : ℂ) * ∑ k, A j i k * v k := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

/-- Every complex-coefficient affine matrix combination over `σ` equals a real-coefficient
`LTI.affineParametricMatrix` over `σ ⊕ σ` obtained by separating real and imaginary parts. -/
theorem affineParametricMatrix_complex_eq_real_split (c : σ → P → ℂ) (A : σ → Matrix ι κ ℂ)
    (p : P) : ∑ j : σ, c j p • A j =
      affineParametricMatrix (Sum.elim (fun j q ↦ (c j q).re) (fun j q ↦ (c j q).im))
        (Sum.elim A (fun j ↦ Complex.I • A j)) p := by
  rw [affineParametricMatrix, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Sum.elim_inl, Sum.elim_inr, smul_smul, ← add_smul, Complex.re_add_im]

/-- Every complex-coefficient affine vector combination over `σ` equals a real-coefficient
`LTI.affineParametricVec` over `σ ⊕ σ` obtained by separating real and imaginary parts. -/
theorem affineParametricVec_complex_eq_real_split (c : σ → P → ℂ) (b : σ → (ι → ℂ)) (p : P) :
    ∑ j : σ, c j p • b j =
      affineParametricVec (Sum.elim (fun j q ↦ (c j q).re) (fun j q ↦ (c j q).im))
        (Sum.elim b (fun j ↦ Complex.I • b j)) p := by
  rw [affineParametricVec, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Sum.elim_inl, Sum.elim_inr, smul_smul, ← add_smul, Complex.re_add_im]

end AffineMatrix

/-! ### 2. Stationary Frequency-Domain Affine Lift (`s = i ω`) -/

section StateTransfer

variable {ι ιIn ιOut 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [CommRing 𝕜]

/-- State transfer matrix $W(s) = (s I - A)^{-1} B$ mapping Laplace-domain inputs to states. -/
noncomputable def stateTransfer (A : Matrix ι ι 𝕜) (B : Matrix ι ιIn 𝕜) (s : 𝕜) :
    Matrix ι ιIn 𝕜 := (s • (1 : Matrix ι ι 𝕜) - A)⁻¹ * B
theorem stateTransfer_def (A : Matrix ι ι 𝕜) (B : Matrix ι ιIn 𝕜) (s : 𝕜) :
    stateTransfer A B s = (s • (1 : Matrix ι ι 𝕜) - A)⁻¹ * B := rfl
@[simp, grind =] theorem stateTransfer_apply (A : Matrix ι ι 𝕜) (B : Matrix ι ιIn 𝕜) (s : 𝕜)
    (i : ι) (k : ιIn) : stateTransfer A B s i k = ((s • (1 : Matrix ι ι 𝕜) - A)⁻¹ * B) i k := rfl
@[simp, grind =] theorem stateTransfer_zero_B (A : Matrix ι ι 𝕜) (s : 𝕜) :
    stateTransfer A (0 : Matrix ι ιIn 𝕜) s = 0 := by simp only [stateTransfer, Matrix.mul_zero]

/-- Output transfer matrix $H(s) = C (s I - A)^{-1} B$ (`Matrix.pencilTransfer 1 A B C s`) factors
as $C W(s)$. -/
theorem pencilTransfer_one_eq_mul_stateTransfer (A : Matrix ι ι 𝕜) (B : Matrix ι ιIn 𝕜)
    (C : Matrix ιOut ι 𝕜) (s : 𝕜) :
    Matrix.pencilTransfer (1 : Matrix ι ι 𝕜) A B C s = C * stateTransfer A B s := by
  rw [Matrix.pencilTransfer_def, stateTransfer_def, Matrix.mul_assoc]

end StateTransfer

section FrequencyLift

variable {P ι ιIn σ σB : Type*}

/-- Frequency-domain shifted system matrix along $s = i\omega$ ($\omega \in \mathbb{R}$):
$M(\omega, p) = (i\omega) I - A(p)$. -/
noncomputable def affineFreqMatrix [Fintype σ] [DecidableEq ι] (θA : σ → P → ℝ)
    (A : σ → Matrix ι ι ℂ) (ω : ℝ) (p : P) : Matrix ι ι ℂ :=
  (Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - affineParametricMatrix θA A p
theorem affineFreqMatrix_def [Fintype σ] [DecidableEq ι] (θA : σ → P → ℝ)
    (A : σ → Matrix ι ι ℂ) (ω : ℝ) (p : P) : affineFreqMatrix θA A ω p =
      (Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - affineParametricMatrix θA A p := rfl
@[simp, grind =] theorem affineFreqMatrix_apply [Fintype σ] [DecidableEq ι] (θA : σ → P → ℝ)
    (A : σ → Matrix ι ι ℂ) (ω : ℝ) (p : P) (i j : ι) : affineFreqMatrix θA A ω p i j =
      (Complex.I * (ω : ℂ)) * (1 : Matrix ι ι ℂ) i j - ∑ m, (θA m p : ℂ) * A m i j := by
  simp only [affineFreqMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    affineParametricMatrix_apply]

/-- Lifted real scalar coefficient family over `Option σ` on `ℝ × P`: `none` carries $\omega$ and
`some j` carries $-\theta_j^A(p)$. -/
def freqTheta (θA : σ → P → ℝ) : Option σ → ℝ × P → ℝ :=
  Option.elim' (fun q ↦ q.1) (fun j q ↦ -θA j q.2)
theorem freqTheta_def (θA : σ → P → ℝ) :
    freqTheta θA = Option.elim' (fun q ↦ q.1) (fun j q ↦ -θA j q.2) := rfl
@[simp, grind =] theorem freqTheta_none (θA : σ → P → ℝ) (q : ℝ × P) :
    freqTheta θA none q = q.1 := rfl
@[simp, grind =] theorem freqTheta_some (θA : σ → P → ℝ) (j : σ) (q : ℝ × P) :
    freqTheta θA (some j) q = -θA j q.2 := rfl

/-- Lifted parameter-independent matrix family over `Option σ`: `none` carries $i I$ and `some j`
carries $A_j$. -/
noncomputable def freqMats [DecidableEq ι] (A : σ → Matrix ι ι ℂ) : Option σ → Matrix ι ι ℂ :=
  Option.elim' (Complex.I • (1 : Matrix ι ι ℂ)) A
theorem freqMats_def [DecidableEq ι] (A : σ → Matrix ι ι ℂ) :
    freqMats A = Option.elim' (Complex.I • (1 : Matrix ι ι ℂ)) A := rfl
@[simp, grind =] theorem freqMats_none [DecidableEq ι] (A : σ → Matrix ι ι ℂ) :
    freqMats A none = Complex.I • (1 : Matrix ι ι ℂ) := rfl
@[simp, grind =] theorem freqMats_some [DecidableEq ι] (A : σ → Matrix ι ι ℂ) (j : σ) :
    freqMats A (some j) = A j := rfl

/-- Along $s = i\omega$, `LTI.affineFreqMatrix θA A ω p` admits a real-coefficient
`LTI.affineParametricMatrix` decomposition over `Option σ` at `(ω, p)`. -/
theorem affineFreqMatrix_eq_affineParametricMatrix [Fintype σ] [DecidableEq ι]
    (θA : σ → P → ℝ) (A : σ → Matrix ι ι ℂ) (ω : ℝ) (p : P) :
    affineFreqMatrix θA A ω p = affineParametricMatrix (freqTheta θA) (freqMats A) (ω, p) := by
  rw [affineParametricMatrix, Fintype.sum_option, affineFreqMatrix, affineParametricMatrix]
  simp only [freqTheta_none, freqMats_none, freqTheta_some, freqMats_some, Complex.ofReal_neg,
    neg_smul, Finset.sum_neg_distrib, smul_smul, mul_comm (ω : ℂ) Complex.I, sub_eq_add_neg]

/-- Lifted real scalar coefficient family on $\mathbb{R} \times P \times \iota_{\mathrm{in}}$. -/
def concatFreqTheta (θA : σ → P → ℝ) : Option σ → ℝ × P × ιIn → ℝ :=
  fun idx q ↦ freqTheta θA idx (q.1, q.2.1)
theorem concatFreqTheta_def (θA : σ → P → ℝ) :
    concatFreqTheta (ιIn := ιIn) θA = fun idx q ↦ freqTheta θA idx (q.1, q.2.1) := rfl
@[simp, grind =] theorem concatFreqTheta_none (θA : σ → P → ℝ) (q : ℝ × P × ιIn) :
    concatFreqTheta θA none q = q.1 := rfl
@[simp, grind =] theorem concatFreqTheta_some (θA : σ → P → ℝ) (j : σ) (q : ℝ × P × ιIn) :
    concatFreqTheta θA (some j) q = -θA j q.2.1 := rfl

/-- Real-affine decomposition of `LTI.affineFreqMatrix` over `(ω, p, k)`. -/
theorem affineFreqMatrix_eq_concat_affineParametricMatrix [Fintype σ] [DecidableEq ι]
    (θA : σ → P → ℝ) (A : σ → Matrix ι ι ℂ) (ω : ℝ) (p : P) (k : ιIn) :
    affineFreqMatrix θA A ω p =
      affineParametricMatrix (concatFreqTheta θA) (freqMats A) (ω, p, k) :=
  affineFreqMatrix_eq_affineParametricMatrix θA A ω p

/-- Concatenated stationary right-hand side vector $b(\omega, p, k)$ defined as column `k` of
$B(p) = \sum_j \theta_j^B(p) B_j$. -/
noncomputable def concatRhsVec [Fintype σB] (θB : σB → P → ℝ) (B : σB → Matrix ι ιIn ℂ)
    (q : ℝ × P × ιIn) : ι → ℂ := (affineParametricMatrix θB B q.2.1).col q.2.2
theorem concatRhsVec_def [Fintype σB] (θB : σB → P → ℝ) (B : σB → Matrix ι ιIn ℂ)
    (q : ℝ × P × ιIn) : concatRhsVec θB B q = (affineParametricMatrix θB B q.2.1).col q.2.2 := rfl
@[simp, grind =] theorem concatRhsVec_apply [Fintype σB] (θB : σB → P → ℝ)
    (B : σB → Matrix ι ιIn ℂ) (q : ℝ × P × ιIn) (i : ι) :
    concatRhsVec θB B q i = ∑ j, (θB j q.2.1 : ℂ) * B j i q.2.2 := by
  simp only [concatRhsVec, Matrix.col_apply, affineParametricMatrix_apply]

/-- For each input index `k`, `b(ω, p, k)` has a real-coefficient `LTI.affineParametricVec`
expansion on `P` in terms of `(B j).col k`. -/
theorem concatRhsVec_eq_affineParametricVec_col [Fintype σB] (θB : σB → P → ℝ)
    (B : σB → Matrix ι ιIn ℂ) (ω : ℝ) (p : P) (k : ιIn) :
    concatRhsVec θB B (ω, p, k) = affineParametricVec θB (fun j ↦ (B j).col k) p :=
  col_affineParametricMatrix θB B p k

/-- Joint real scalar coefficient family over `σB × ιIn` on `ℝ × P × ιIn`. -/
def concatRhsTheta [DecidableEq ιIn] (θB : σB → P → ℝ) : σB × ιIn → ℝ × P × ιIn → ℝ :=
  fun jm q ↦ if q.2.2 = jm.2 then θB jm.1 q.2.1 else 0
theorem concatRhsTheta_def [DecidableEq ιIn] (θB : σB → P → ℝ) :
    concatRhsTheta (ιIn := ιIn) θB = fun jm q ↦ if q.2.2 = jm.2 then θB jm.1 q.2.1 else 0 := rfl
@[simp, grind =] theorem concatRhsTheta_apply [DecidableEq ιIn] (θB : σB → P → ℝ) (jm : σB × ιIn)
    (q : ℝ × P × ιIn) : concatRhsTheta θB jm q = if q.2.2 = jm.2 then θB jm.1 q.2.1 else 0 := rfl

/-- Parameter-independent basis vectors `(B j).col m` indexed by `σB × ιIn`. -/
def concatRhsVecs (B : σB → Matrix ι ιIn ℂ) : σB × ιIn → ι → ℂ := fun jm ↦ (B jm.1).col jm.2
theorem concatRhsVecs_def (B : σB → Matrix ι ιIn ℂ) :
    concatRhsVecs B = fun jm ↦ (B jm.1).col jm.2 := rfl
@[simp, grind =] theorem concatRhsVecs_apply (B : σB → Matrix ι ιIn ℂ) (jm : σB × ιIn) (i : ι) :
    concatRhsVecs B jm i = B jm.1 i jm.2 := rfl

/-- Over finite `ιIn`, `b(ω, p, k)` admits a single joint real-coefficient
`LTI.affineParametricVec` representation over `σB × ιIn` on `ℝ × P × ιIn`. -/
theorem concatRhsVec_eq_joint_affineParametricVec [Fintype σB] [Fintype ιIn] [DecidableEq ιIn]
    (θB : σB → P → ℝ) (B : σB → Matrix ι ιIn ℂ) (ω : ℝ) (p : P) (k : ιIn) :
    concatRhsVec θB B (ω, p, k) =
      affineParametricVec (concatRhsTheta θB) (concatRhsVecs B) (ω, p, k) := by
  ext i; rw [concatRhsVec_apply, affineParametricVec_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [concatRhsTheta_apply, concatRhsVecs_apply, apply_ite Complex.ofReal,
    Complex.ofReal_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Column `k` of the state transfer function along $s = i\omega$ equals
`M(ω, p)⁻¹ *ᵥ b(ω, p, k)`. -/
theorem col_stateTransfer_im_eq_inv_mulVec [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype σB]
    (θA : σ → P → ℝ) (A : σ → Matrix ι ι ℂ) (θB : σB → P → ℝ) (B : σB → Matrix ι ιIn ℂ)
    (ω : ℝ) (p : P) (k : ιIn) :
    (stateTransfer (affineParametricMatrix θA A p) (affineParametricMatrix θB B p)
        (Complex.I * (ω : ℂ))).col k =
      (affineFreqMatrix θA A ω p)⁻¹ *ᵥ concatRhsVec θB B (ω, p, k) := by
  ext i; simp only [Matrix.col_apply, stateTransfer_apply, Matrix.mul_apply, affineFreqMatrix_def,
    concatRhsVec_def, Matrix.mulVec, dotProduct]

/-- Equivalence between the stationary linear system $M(\omega, p) w = b(\omega, p, k)$ and
$w = w_k(i\omega; p)$ whenever $M(\omega, p)$ is invertible. -/
theorem affineFreqMatrix_mulVec_eq_iff_of_isUnit [Fintype ι] [DecidableEq ι] [Fintype σ]
    [Fintype σB] (θA : σ → P → ℝ) (A : σ → Matrix ι ι ℂ) (θB : σB → P → ℝ)
    (B : σB → Matrix ι ιIn ℂ) (ω : ℝ) (p : P) (k : ιIn) (w : ι → ℂ)
    (hM : IsUnit (affineFreqMatrix θA A ω p)) :
    affineFreqMatrix θA A ω p *ᵥ w = concatRhsVec θB B (ω, p, k) ↔
      w = (stateTransfer (affineParametricMatrix θA A p) (affineParametricMatrix θB B p)
        (Complex.I * (ω : ℂ))).col k := by
  have hdet : IsUnit (affineFreqMatrix θA A ω p).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  rw [col_stateTransfer_im_eq_inv_mulVec]
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · rw [← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

end FrequencyLift

/-! ### 3. Petrov-Galerkin and Galerkin Projection Affine Inheritance -/

section ProjectionInheritance

variable {P ι κ ι' κ' σ : Type*}

/-- Petrov-Galerkin two-sided projection $\Psi^{\mathrm{H}} A(p) \Phi$ preserves real-coefficient
affine parameter dependence with reduced basis matrices $\Psi^{\mathrm{H}} A_j \Phi$. -/
theorem conjTranspose_mul_affineParametricMatrix_mul [Fintype ι] [Fintype κ] [Fintype σ]
    (θ : σ → P → ℝ) (A : σ → Matrix ι κ ℂ) (Ψ : Matrix ι ι' ℂ) (Φ : Matrix κ κ' ℂ) (p : P) :
    Ψᴴ * affineParametricMatrix θ A p * Φ =
      affineParametricMatrix θ (fun j ↦ Ψᴴ * A j * Φ) p := by
  rw [affineParametricMatrix, affineParametricMatrix, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Matrix.mul_smul, Matrix.smul_mul]
theorem conjTranspose_mul_affineParametricMatrix [Fintype ι] [Fintype σ] (θ : σ → P → ℝ)
    (B : σ → Matrix ι κ ℂ) (Ψ : Matrix ι ι' ℂ) (p : P) :
    Ψᴴ * affineParametricMatrix θ B p = affineParametricMatrix θ (fun j ↦ Ψᴴ * B j) p := by
  rw [affineParametricMatrix, affineParametricMatrix, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Matrix.mul_smul _ _ _
theorem affineParametricMatrix_mul [Fintype κ] [Fintype σ] (θ : σ → P → ℝ) (C : σ → Matrix ι κ ℂ)
    (Φ : Matrix κ κ' ℂ) (p : P) :
    affineParametricMatrix θ C p * Φ = affineParametricMatrix θ (fun j ↦ C j * Φ) p := by
  rw [affineParametricMatrix, affineParametricMatrix, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ Matrix.smul_mul _ _ _
theorem mulVec_affineParametricVec [Fintype κ] [Fintype σ] (θ : σ → P → ℝ) (w : σ → (κ → ℂ))
    (Φ : Matrix ι κ ℂ) (p : P) :
    Φ *ᵥ affineParametricVec θ w p = affineParametricVec θ (fun j ↦ Φ *ᵥ w j) p := by
  ext i; simp only [Matrix.mulVec, dotProduct, affineParametricVec_apply]
  calc
    ∑ k, Φ i k * ∑ j, (θ j p : ℂ) * w j k
      = ∑ k, ∑ j, (θ j p : ℂ) * (Φ i k * w j k) := Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
    _ = ∑ j, (θ j p : ℂ) * ∑ k, Φ i k * w j k := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

/-- Petrov-Galerkin test projection $\Psi^{\mathrm{H}} b(p)$ preserves real-coefficient affine
vector dependence with reduced vectors $\Psi^{\mathrm{H}} b_j$. -/
theorem conjTranspose_mulVec_affineParametricVec [Fintype ι] [Fintype σ] (θ : σ → P → ℝ)
    (b : σ → (ι → ℂ)) (Ψ : Matrix ι ι' ℂ) (p : P) :
    Ψᴴ *ᵥ affineParametricVec θ b p = affineParametricVec θ (fun j ↦ Ψᴴ *ᵥ b j) p :=
  mulVec_affineParametricVec θ b Ψᴴ p

/-- Petrov-Galerkin projection of `LTI.affineFreqMatrix` inherits a real-coefficient
`LTI.affineParametricMatrix` decomposition over `Option σ` at `(ω, p)`. -/
theorem conjTranspose_mul_affineFreqMatrix_mul [Fintype ι] [DecidableEq ι] [Fintype σ]
    (θA : σ → P → ℝ) (A : σ → Matrix ι ι ℂ) (Ψ : Matrix ι ι' ℂ) (Φ : Matrix ι κ' ℂ) (ω : ℝ)
    (p : P) : Ψᴴ * affineFreqMatrix θA A ω p * Φ =
      affineParametricMatrix (freqTheta θA) (fun j ↦ Ψᴴ * freqMats A j * Φ) (ω, p) := by
  rw [affineFreqMatrix_eq_affineParametricMatrix, conjTranspose_mul_affineParametricMatrix_mul]

/-- Under biorthogonality $\Psi^{\mathrm{H}} \Phi = I_r$ (including semiunitary Galerkin
projection $\Phi^{\mathrm{H}} \Phi = I_r$), the projected frequency-domain matrix equals the
frequency-domain shift of $\widetilde{A}(p) = \Psi^{\mathrm{H}} A(p) \Phi$. -/
theorem conjTranspose_mul_affineFreqMatrix_mul_of_mul_eq_one [Fintype ι] [DecidableEq ι]
    [DecidableEq ι'] [Fintype σ] (θA : σ → P → ℝ) (A : σ → Matrix ι ι ℂ) (Ψ Φ : Matrix ι ι' ℂ)
    (hΨΦ : Ψᴴ * Φ = 1) (ω : ℝ) (p : P) :
    Ψᴴ * affineFreqMatrix θA A ω p * Φ = affineFreqMatrix θA (fun j ↦ Ψᴴ * A j * Φ) ω p := by
  rw [affineFreqMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hΨΦ, conjTranspose_mul_affineParametricMatrix_mul, affineFreqMatrix_def]

/-- Offline precomputable parameter-independent Galerkin reduced matrices
$\widetilde{M}_j = \Phi^{\mathrm{H}} M_j \Phi$. -/
noncomputable def galerkinReducedMats [Fintype ι] (M : σ → Matrix ι ι ℂ) (Φ : Matrix ι κ' ℂ) :
    σ → Matrix κ' κ' ℂ := fun j ↦ Φᴴ * M j * Φ
theorem galerkinReducedMats_def [Fintype ι] (M : σ → Matrix ι ι ℂ) (Φ : Matrix ι κ' ℂ) :
    galerkinReducedMats M Φ = fun j ↦ Φᴴ * M j * Φ := rfl
@[simp, grind =] theorem galerkinReducedMats_apply [Fintype ι] (M : σ → Matrix ι ι ℂ)
    (Φ : Matrix ι κ' ℂ) (j : σ) : galerkinReducedMats M Φ j = Φᴴ * M j * Φ := rfl

/-- Offline precomputable parameter-independent Galerkin reduced vectors
$\widetilde{b}_j = \Phi^{\mathrm{H}} b_j$. -/
noncomputable def galerkinReducedVecs [Fintype ι] (b : σ → (ι → ℂ)) (Φ : Matrix ι κ' ℂ) :
    σ → (κ' → ℂ) := fun j ↦ Φᴴ *ᵥ b j
theorem galerkinReducedVecs_def [Fintype ι] (b : σ → (ι → ℂ)) (Φ : Matrix ι κ' ℂ) :
    galerkinReducedVecs b Φ = fun j ↦ Φᴴ *ᵥ b j := rfl
@[simp, grind =] theorem galerkinReducedVecs_apply [Fintype ι] (b : σ → (ι → ℂ))
    (Φ : Matrix ι κ' ℂ) (j : σ) : galerkinReducedVecs b Φ j = Φᴴ *ᵥ b j := rfl

/-- Galerkin projection ($\Psi = \Phi$) of `LTI.affineFreqMatrix` expands in the offline
parameter-independent reduced matrices `galerkinReducedMats (freqMats A) Φ`. -/
theorem galerkin_affineFreqMatrix_eq [Fintype ι] [DecidableEq ι] [Fintype σ] (θA : σ → P → ℝ)
    (A : σ → Matrix ι ι ℂ) (Φ : Matrix ι κ' ℂ) (ω : ℝ) (p : P) :
    Φᴴ * affineFreqMatrix θA A ω p * Φ =
      affineParametricMatrix (freqTheta θA) (galerkinReducedMats (freqMats A) Φ) (ω, p) :=
  conjTranspose_mul_affineFreqMatrix_mul θA A Φ Φ ω p

/-- Galerkin projection ($\Psi = \Phi$) of `LTI.affineParametricVec` expands in the offline
parameter-independent reduced vectors `galerkinReducedVecs b Φ`. -/
theorem galerkin_affineParametricVec_eq [Fintype ι] [Fintype σ] (θ : σ → P → ℝ) (b : σ → (ι → ℂ))
    (Φ : Matrix ι κ' ℂ) (p : P) :
    Φᴴ *ᵥ affineParametricVec θ b p = affineParametricVec θ (galerkinReducedVecs b Φ) p :=
  conjTranspose_mulVec_affineParametricVec θ b Φ p

/-- Galerkin projection of `b(ω, p, k)` expands over `σ × ι'` in offline parameter-independent
reduced vectors `galerkinReducedVecs (concatRhsVecs B) Φ`. -/
theorem galerkin_concatRhsVec_eq [Fintype ι] [Fintype σ] [Fintype ι'] [DecidableEq ι']
    (θB : σ → P → ℝ) (B : σ → Matrix ι ι' ℂ) (Φ : Matrix ι κ' ℂ) (ω : ℝ) (p : P) (k : ι') :
    Φᴴ *ᵥ concatRhsVec θB B (ω, p, k) = affineParametricVec (concatRhsTheta θB)
      (galerkinReducedVecs (concatRhsVecs B) Φ) (ω, p, k) := by
  rw [concatRhsVec_eq_joint_affineParametricVec, galerkin_affineParametricVec_eq]

end ProjectionInheritance

/-! ### 4. Multivariate Rationality of Full- and Reduced-Order Transfer Functions -/

section CoordAffine

variable {d : ℕ} {n nIn nOut : Type*}

/-- Coordinate-affine matrix function on `ℂ^d`: $M(p) = M_0 + \sum_{m=0}^{d-1} p_m M_{1,m}$. -/
noncomputable def coordAffineMatrix (M₀ : Matrix n nIn ℂ) (M₁ : Fin d → Matrix n nIn ℂ)
    (p : Fin d → ℂ) : Matrix n nIn ℂ := M₀ + ∑ m : Fin d, p m • M₁ m
theorem coordAffineMatrix_def (M₀ : Matrix n nIn ℂ) (M₁ : Fin d → Matrix n nIn ℂ) (p : Fin d → ℂ) :
    coordAffineMatrix M₀ M₁ p = M₀ + ∑ m : Fin d, p m • M₁ m := rfl
@[simp, grind =] theorem coordAffineMatrix_apply (M₀ : Matrix n nIn ℂ) (M₁ : Fin d → Matrix n nIn ℂ)
    (p : Fin d → ℂ) (i : n) (k : nIn) :
    coordAffineMatrix M₀ M₁ p i k = M₀ i k + ∑ m : Fin d, p m * M₁ m i k := by
  rw [coordAffineMatrix, Matrix.add_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
@[simp, grind =] theorem coordAffineMatrix_zero_p (M₀ : Matrix n nIn ℂ)
    (M₁ : Fin d → Matrix n nIn ℂ) : coordAffineMatrix M₀ M₁ 0 = M₀ := by
  simp only [coordAffineMatrix, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]

private lemma affineMap_coord_decomp {𝕜 V : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (f : (Fin d → 𝕜) →ᵃ[𝕜] V) (p : Fin d → 𝕜) :
    f p = f 0 + ∑ m : Fin d, p m • f.linear (Pi.single m 1) := by
  have hp : p = ∑ m : Fin d, p m • Pi.single m (1 : 𝕜) := by
    ext m; simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hf : f p = f.linear p + f 0 := by
    have hv := f.map_vadd 0 p; rwa [vadd_eq_add, add_zero, vadd_eq_add] at hv
  rw [hf, add_comm]; congr 1; conv_lhs => rw [hp]
  rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ LinearMap.map_smul _ _ _

/-- Every `ℂ`-affine map `f : (Fin d → ℂ) →ᵃ[ℂ] Matrix n nIn ℂ` is canonically represented by
`LTI.coordAffineMatrix` via its value at `0` and its linear part on standard basis vectors. -/
theorem affineMap_eq_coordAffineMatrix (f : (Fin d → ℂ) →ᵃ[ℂ] Matrix n nIn ℂ) (p : Fin d → ℂ) :
    f p = coordAffineMatrix (f 0) (fun m ↦ f.linear (Pi.single m 1)) p :=
  affineMap_coord_decomp f p

/-- Any `LTI.affineParametricMatrix` whose real scalar coefficients are `ℝ`-affine maps on
`Fin d → ℝ` equals `LTI.coordAffineMatrix` evaluated at the complexified parameter vector. -/
theorem affineParametricMatrix_eq_coordAffineMatrix {σ : Type*} [Fintype σ]
    (θ : σ → ((Fin d → ℝ) →ᵃ[ℝ] ℝ)) (M : σ → Matrix n nIn ℂ) (p : Fin d → ℝ) :
    affineParametricMatrix (fun j q ↦ θ j q) M p =
      coordAffineMatrix (affineParametricMatrix (fun j (_ : Unit) ↦ θ j 0) M ())
        (fun m ↦ affineParametricMatrix
          (fun j (_ : Unit) ↦ (θ j).linear (Pi.single m 1)) M ()) (fun m ↦ (p m : ℂ)) := by
  ext i k; simp only [affineParametricMatrix_apply, coordAffineMatrix_apply]
  have hθ : ∀ j : σ, (θ j p : ℂ) =
      (θ j 0 : ℂ) + ∑ m : Fin d, (p m : ℂ) * ((θ j).linear (Pi.single m 1) : ℂ) := fun j ↦ by
    rw [affineMap_coord_decomp (θ j) p]
    simp only [smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
  calc
    ∑ j : σ, (θ j p : ℂ) * M j i k
      = ∑ j : σ, ((θ j 0 : ℂ) * M j i k +
          ∑ m : Fin d, (p m : ℂ) * ((θ j).linear (Pi.single m 1) : ℂ) * M j i k) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hθ j, add_mul, Finset.sum_mul]
    _ = (∑ j : σ, (θ j 0 : ℂ) * M j i k) +
          ∑ m : Fin d, (p m : ℂ) * ∑ j : σ, ((θ j).linear (Pi.single m 1) : ℂ) * M j i k := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem conjTranspose_mul_coordAffineMatrix_mul {n' nIn' : Type*} [Fintype n] [Fintype nIn]
    (M₀ : Matrix n nIn ℂ) (M₁ : Fin d → Matrix n nIn ℂ) (Ψ : Matrix n n' ℂ) (Φ : Matrix nIn nIn' ℂ)
    (p : Fin d → ℂ) : Ψᴴ * coordAffineMatrix M₀ M₁ p * Φ =
      coordAffineMatrix (Ψᴴ * M₀ * Φ) (fun m ↦ Ψᴴ * M₁ m * Φ) p := by
  rw [coordAffineMatrix, coordAffineMatrix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum,
    Matrix.sum_mul]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Matrix.mul_smul, Matrix.smul_mul]
theorem conjTranspose_mul_coordAffineMatrix {n' : Type*} [Fintype n] (B₀ : Matrix n nIn ℂ)
    (B₁ : Fin d → Matrix n nIn ℂ) (Ψ : Matrix n n' ℂ) (p : Fin d → ℂ) :
    Ψᴴ * coordAffineMatrix B₀ B₁ p = coordAffineMatrix (Ψᴴ * B₀) (fun m ↦ Ψᴴ * B₁ m) p := by
  rw [coordAffineMatrix, coordAffineMatrix, Matrix.mul_add, Matrix.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun m _ ↦ Matrix.mul_smul _ _ _
theorem coordAffineMatrix_mul {n' : Type*} [Fintype n] (C₀ : Matrix nOut n ℂ)
    (C₁ : Fin d → Matrix nOut n ℂ) (Φ : Matrix n n' ℂ) (p : Fin d → ℂ) :
    coordAffineMatrix C₀ C₁ p * Φ = coordAffineMatrix (C₀ * Φ) (fun m ↦ C₁ m * Φ) p := by
  rw [coordAffineMatrix, coordAffineMatrix, Matrix.add_mul, Matrix.sum_mul]; congr 1
  exact Finset.sum_congr rfl fun m _ ↦ Matrix.smul_mul _ _ _

/-- Multivariate polynomial lift of `LTI.coordAffineMatrix` over
`MvPolynomial (Option (Fin d)) ℂ`, where `MvPolynomial.X (some m)` represents $p_m$. -/
noncomputable def polyAffineMatrix (M₀ : Matrix n nIn ℂ) (M₁ : Fin d → Matrix n nIn ℂ) :
    Matrix n nIn (MvPolynomial (Option (Fin d)) ℂ) :=
  M₀.map MvPolynomial.C + ∑ m : Fin d,
    (MvPolynomial.X (some m) : MvPolynomial (Option (Fin d)) ℂ) • (M₁ m).map MvPolynomial.C
theorem polyAffineMatrix_def (M₀ : Matrix n nIn ℂ) (M₁ : Fin d → Matrix n nIn ℂ) :
    polyAffineMatrix M₀ M₁ = M₀.map MvPolynomial.C + ∑ m : Fin d,
      (MvPolynomial.X (some m) : MvPolynomial (Option (Fin d)) ℂ) • (M₁ m).map MvPolynomial.C :=
  rfl
@[simp, grind =]
theorem polyAffineMatrix_apply (M₀ : Matrix n nIn ℂ) (M₁ : Fin d → Matrix n nIn ℂ) (i : n)
    (k : nIn) : polyAffineMatrix M₀ M₁ i k = MvPolynomial.C (M₀ i k) + ∑ m : Fin d,
      (MvPolynomial.X (some m) : MvPolynomial (Option (Fin d)) ℂ) * MvPolynomial.C (M₁ m i k) := by
  rw [polyAffineMatrix, Matrix.add_apply, Matrix.sum_apply]
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
theorem map_eval_polyAffineMatrix (M₀ : Matrix n nIn ℂ) (M₁ : Fin d → Matrix n nIn ℂ) (z : ℂ)
    (p : Fin d → ℂ) : (polyAffineMatrix M₀ M₁).map (MvPolynomial.eval (Option.elim' z p)) =
      coordAffineMatrix M₀ M₁ p := by
  ext i k; simp only [Matrix.map_apply, polyAffineMatrix_apply, coordAffineMatrix_apply, map_add,
    map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Option.elim'_some]

/-- Multivariate polynomial pencil matrix $X_{\mathrm{none}} I - A(X_{\mathrm{some}})$ over
`MvPolynomial (Option (Fin d)) ℂ`, where `none` represents $s$ and `some m` represents $p_m$. -/
noncomputable def polyPencilMatrix [DecidableEq n] (A₀ : Matrix n n ℂ)
    (A₁ : Fin d → Matrix n n ℂ) : Matrix n n (MvPolynomial (Option (Fin d)) ℂ) :=
  (MvPolynomial.X (none : Option (Fin d)) : MvPolynomial (Option (Fin d)) ℂ) •
      (1 : Matrix n n (MvPolynomial (Option (Fin d)) ℂ)) - polyAffineMatrix A₀ A₁
theorem polyPencilMatrix_def [DecidableEq n] (A₀ : Matrix n n ℂ) (A₁ : Fin d → Matrix n n ℂ) :
    polyPencilMatrix A₀ A₁ =
      (MvPolynomial.X (none : Option (Fin d)) : MvPolynomial (Option (Fin d)) ℂ) •
        (1 : Matrix n n (MvPolynomial (Option (Fin d)) ℂ)) - polyAffineMatrix A₀ A₁ := rfl
@[simp, grind =] theorem polyPencilMatrix_apply [DecidableEq n] (A₀ : Matrix n n ℂ)
    (A₁ : Fin d → Matrix n n ℂ) (i j : n) : polyPencilMatrix A₀ A₁ i j =
      (MvPolynomial.X (none : Option (Fin d)) : MvPolynomial (Option (Fin d)) ℂ) *
        (1 : Matrix n n (MvPolynomial (Option (Fin d)) ℂ)) i j - polyAffineMatrix A₀ A₁ i j := by
  simp only [polyPencilMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
theorem mapMatrix_eval_polyPencilMatrix [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℂ)
    (A₁ : Fin d → Matrix n n ℂ) (s : ℂ) (p : Fin d → ℂ) :
    (MvPolynomial.eval (Option.elim' s p)).mapMatrix (polyPencilMatrix A₀ A₁) =
      s • (1 : Matrix n n ℂ) - coordAffineMatrix A₀ A₁ p := by
  ext i j
  have h1 : (MvPolynomial.eval (Option.elim' s p))
      ((1 : Matrix n n (MvPolynomial (Option (Fin d)) ℂ)) i j) = (1 : Matrix n n ℂ) i j := by
    by_cases hij : i = j <;> simp only [Matrix.one_apply, hij, ↓reduceIte, map_one, map_zero]
  have hA := congr_fun (congr_fun (map_eval_polyAffineMatrix A₀ A₁ s p) i) j
  rw [Matrix.map_apply] at hA
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, polyPencilMatrix_apply, map_sub, map_mul,
    MvPolynomial.eval_X, Option.elim'_none, h1, hA, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]

end CoordAffine

section PencilPolys

variable {d : ℕ} {n nIn nOut : Type*} [Fintype n] [DecidableEq n]
  (A₀ : Matrix n n ℂ) (A₁ : Fin d → Matrix n n ℂ)
  (B₀ : Matrix n nIn ℂ) (B₁ : Fin d → Matrix n nIn ℂ)
  (C₀ : Matrix nOut n ℂ) (C₁ : Fin d → Matrix nOut n ℂ)

/-- Common multivariate denominator polynomial $\det(s I - A(p))$. -/
noncomputable def transferDenomPoly : MvPolynomial (Option (Fin d)) ℂ :=
  (polyPencilMatrix A₀ A₁).det
theorem transferDenomPoly_def : transferDenomPoly A₀ A₁ = (polyPencilMatrix A₀ A₁).det := rfl
@[simp, grind =] theorem eval_transferDenomPoly (s : ℂ) (p : Fin d → ℂ) :
    (transferDenomPoly A₀ A₁).eval (Option.elim' s p) =
      (s • (1 : Matrix n n ℂ) - coordAffineMatrix A₀ A₁ p).det := by
  rw [transferDenomPoly, RingHom.map_det, mapMatrix_eval_polyPencilMatrix]

/-- Nonvanishing of `LTI.transferDenomPoly` at `(s, p)` is equivalent to invertibility of
$s I - A(p)$. -/
theorem eval_transferDenomPoly_ne_zero_iff_isUnit (s : ℂ) (p : Fin d → ℂ) :
    (transferDenomPoly A₀ A₁).eval (Option.elim' s p) ≠ 0 ↔
      IsUnit (s • (1 : Matrix n n ℂ) - coordAffineMatrix A₀ A₁ p) := by
  rw [eval_transferDenomPoly, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Multivariate numerator polynomial matrix $\mathrm{adj}(s I - A(p)) B(p)$ for $W(s; p)$. -/
noncomputable def stateNumerPoly : Matrix n nIn (MvPolynomial (Option (Fin d)) ℂ) :=
  (polyPencilMatrix A₀ A₁).adjugate * polyAffineMatrix B₀ B₁
theorem stateNumerPoly_def :
    stateNumerPoly A₀ A₁ B₀ B₁ = (polyPencilMatrix A₀ A₁).adjugate * polyAffineMatrix B₀ B₁ := rfl

/-- Multivariate numerator polynomial matrix $C(p)\, \mathrm{adj}(s I - A(p))\, B(p)$ for
$H(s; p)$. -/
noncomputable def transferNumerPoly : Matrix nOut nIn (MvPolynomial (Option (Fin d)) ℂ) :=
  polyAffineMatrix C₀ C₁ * (polyPencilMatrix A₀ A₁).adjugate * polyAffineMatrix B₀ B₁
theorem transferNumerPoly_def : transferNumerPoly A₀ A₁ B₀ B₁ C₀ C₁ =
    polyAffineMatrix C₀ C₁ * (polyPencilMatrix A₀ A₁).adjugate * polyAffineMatrix B₀ B₁ := rfl

private lemma map_eval_poly_mul {α β γ : Type*} [Fintype β]
    (f : MvPolynomial (Option (Fin d)) ℂ →+* ℂ) (L : Matrix α β (MvPolynomial (Option (Fin d)) ℂ))
    (M : Matrix β γ (MvPolynomial (Option (Fin d)) ℂ)) : (L * M).map f = L.map f * M.map f := by
  ext i k; simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
private lemma map_eval_adjugate (f : MvPolynomial (Option (Fin d)) ℂ →+* ℂ)
    (M : Matrix n n (MvPolynomial (Option (Fin d)) ℂ)) :
    M.adjugate.map f = (f.mapMatrix M).adjugate := by
  rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate]

@[simp, grind =] theorem eval_stateNumerPoly (s : ℂ) (p : Fin d → ℂ) (i : n) (k : nIn) :
    (stateNumerPoly A₀ A₁ B₀ B₁ i k).eval (Option.elim' s p) =
      ((s • (1 : Matrix n n ℂ) - coordAffineMatrix A₀ A₁ p).adjugate *
        coordAffineMatrix B₀ B₁ p) i k := by
  have hmat : (stateNumerPoly A₀ A₁ B₀ B₁).map (MvPolynomial.eval (Option.elim' s p)) =
      (s • (1 : Matrix n n ℂ) - coordAffineMatrix A₀ A₁ p).adjugate *
        coordAffineMatrix B₀ B₁ p := by
    rw [stateNumerPoly, map_eval_poly_mul, map_eval_adjugate, mapMatrix_eval_polyPencilMatrix,
      map_eval_polyAffineMatrix]
  have hi := congr_fun (congr_fun hmat i) k; rwa [Matrix.map_apply] at hi
@[simp, grind =] theorem eval_transferNumerPoly (s : ℂ) (p : Fin d → ℂ) (i : nOut) (k : nIn) :
    (transferNumerPoly A₀ A₁ B₀ B₁ C₀ C₁ i k).eval (Option.elim' s p) =
      (coordAffineMatrix C₀ C₁ p *
        (s • (1 : Matrix n n ℂ) - coordAffineMatrix A₀ A₁ p).adjugate *
        coordAffineMatrix B₀ B₁ p) i k := by
  have hmat : (transferNumerPoly A₀ A₁ B₀ B₁ C₀ C₁).map (MvPolynomial.eval (Option.elim' s p)) =
      coordAffineMatrix C₀ C₁ p *
        (s • (1 : Matrix n n ℂ) - coordAffineMatrix A₀ A₁ p).adjugate *
        coordAffineMatrix B₀ B₁ p := by
    rw [transferNumerPoly, map_eval_poly_mul, map_eval_poly_mul, map_eval_adjugate,
      mapMatrix_eval_polyPencilMatrix, map_eval_polyAffineMatrix, map_eval_polyAffineMatrix]
  have hi := congr_fun (congr_fun hmat i) k; rwa [Matrix.map_apply] at hi

/-- Cramer's rule multivariate rationality for $W(s; p) = (s I - A(p))^{-1} B(p)$: whenever
$s I - A(p)$ is invertible, every entry `(i, k)` equals a ratio of multivariate polynomials in
`(s, p)` with nonzero denominator. -/
theorem stateTransfer_coordAffineMatrix_eq_eval_div (s : ℂ) (p : Fin d → ℂ)
    (hUnit : IsUnit (s • (1 : Matrix n n ℂ) - coordAffineMatrix A₀ A₁ p)) :
    (transferDenomPoly A₀ A₁).eval (Option.elim' s p) ≠ 0 ∧
      ∀ (i : n) (k : nIn), ((s • (1 : Matrix n n ℂ) - coordAffineMatrix A₀ A₁ p)⁻¹ *
        coordAffineMatrix B₀ B₁ p) i k =
          (stateNumerPoly A₀ A₁ B₀ B₁ i k).eval (Option.elim' s p) /
            (transferDenomPoly A₀ A₁).eval (Option.elim' s p) :=
  ⟨(eval_transferDenomPoly_ne_zero_iff_isUnit A₀ A₁ s p).mpr hUnit, fun i k ↦ by
    rw [eval_stateNumerPoly, eval_transferDenomPoly, Matrix.inv_def, Ring.inverse_eq_inv,
      Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]⟩

/-- Cramer's rule multivariate rationality for `Matrix.pencilTransfer 1 (A(p)) (B(p)) (C(p)) s`
($H(s; p) = C(p)(s I - A(p))^{-1} B(p)$): whenever $s I - A(p)$ is invertible, every entry `(i, k)`
equals a ratio of multivariate polynomials in `(s, p)` with nonzero denominator. -/
theorem pencilTransfer_coordAffineMatrix_eq_eval_div (s : ℂ) (p : Fin d → ℂ)
    (hUnit : IsUnit (s • (1 : Matrix n n ℂ) - coordAffineMatrix A₀ A₁ p)) :
    (transferDenomPoly A₀ A₁).eval (Option.elim' s p) ≠ 0 ∧
      ∀ (i : nOut) (k : nIn), Matrix.pencilTransfer (1 : Matrix n n ℂ) (coordAffineMatrix A₀ A₁ p)
        (coordAffineMatrix B₀ B₁ p) (coordAffineMatrix C₀ C₁ p) s i k =
          (transferNumerPoly A₀ A₁ B₀ B₁ C₀ C₁ i k).eval (Option.elim' s p) /
            (transferDenomPoly A₀ A₁).eval (Option.elim' s p) :=
  ⟨(eval_transferDenomPoly_ne_zero_iff_isUnit A₀ A₁ s p).mpr hUnit, fun i k ↦ by
    rw [Matrix.pencilTransfer_apply, eval_transferNumerPoly, eval_transferDenomPoly,
      Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul, div_eq_inv_mul]⟩

/-- If `A, B, C` are `ℂ`-affine maps of `p : Fin d → ℂ`, fixed polynomials in
`MvPolynomial (Option (Fin d)) ℂ` represent `W(s; p)` and `H(s; p)` on the invertible locus. -/
theorem pencilTransfer_affineMap_exists_mvPolynomial_div (A : (Fin d → ℂ) →ᵃ[ℂ] Matrix n n ℂ)
    (B : (Fin d → ℂ) →ᵃ[ℂ] Matrix n nIn ℂ) (C : (Fin d → ℂ) →ᵃ[ℂ] Matrix nOut n ℂ) :
    ∃ (denom : MvPolynomial (Option (Fin d)) ℂ)
      (numerW : Matrix n nIn (MvPolynomial (Option (Fin d)) ℂ))
      (numerH : Matrix nOut nIn (MvPolynomial (Option (Fin d)) ℂ)),
      ∀ (s : ℂ) (p : Fin d → ℂ), IsUnit (s • (1 : Matrix n n ℂ) - A p) →
        denom.eval (Option.elim' s p) ≠ 0 ∧
        (∀ (i : n) (k : nIn), stateTransfer (A p) (B p) s i k =
          (numerW i k).eval (Option.elim' s p) / denom.eval (Option.elim' s p)) ∧
        (∀ (i : nOut) (k : nIn), Matrix.pencilTransfer (1 : Matrix n n ℂ) (A p) (B p) (C p) s i k =
          (numerH i k).eval (Option.elim' s p) / denom.eval (Option.elim' s p)) := by
  let A₁' : Fin d → Matrix n n ℂ := fun m ↦ A.linear (Pi.single m 1)
  let B₁' : Fin d → Matrix n nIn ℂ := fun m ↦ B.linear (Pi.single m 1)
  let C₁' : Fin d → Matrix nOut n ℂ := fun m ↦ C.linear (Pi.single m 1)
  refine ⟨transferDenomPoly (A 0) A₁', stateNumerPoly (A 0) A₁' (B 0) B₁',
    transferNumerPoly (A 0) A₁' (B 0) B₁' (C 0) C₁', fun s p hUnit ↦ ?_⟩
  rw [affineMap_eq_coordAffineMatrix A p] at hUnit ⊢
  rw [affineMap_eq_coordAffineMatrix B p, affineMap_eq_coordAffineMatrix C p]
  exact ⟨(pencilTransfer_coordAffineMatrix_eq_eval_div (A 0) A₁' (B 0) B₁' (C 0) C₁' s p hUnit).1,
    fun i k ↦ (stateTransfer_coordAffineMatrix_eq_eval_div (A 0) A₁' (B 0) B₁' s p hUnit).2 i k,
    (pencilTransfer_coordAffineMatrix_eq_eval_div (A 0) A₁' (B 0) B₁' (C 0) C₁' s p hUnit).2⟩
end PencilPolys

section ReducedRationality
variable {d : ℕ} {n nIn nOut r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
  (A₀ : Matrix n n ℂ) (A₁ : Fin d → Matrix n n ℂ) (B₀ : Matrix n nIn ℂ)
  (B₁ : Fin d → Matrix n nIn ℂ) (C₀ : Matrix nOut n ℂ) (C₁ : Fin d → Matrix nOut n ℂ)
  (Φ : Matrix n r ℂ)

/-- Denominator polynomial $\det(s I_r - \Phi^{\mathrm{H}} A(p) \Phi)$ of the Galerkin ROM. -/
noncomputable def romTransferDenomPoly : MvPolynomial (Option (Fin d)) ℂ :=
  transferDenomPoly (Φᴴ * A₀ * Φ) (fun m ↦ Φᴴ * A₁ m * Φ)
/-- Numerator polynomial matrix for the Galerkin reduced state transfer $\widetilde{W}(s; p)$. -/
noncomputable def romStateNumerPoly : Matrix r nIn (MvPolynomial (Option (Fin d)) ℂ) :=
  stateNumerPoly (Φᴴ * A₀ * Φ) (fun m ↦ Φᴴ * A₁ m * Φ) (Φᴴ * B₀) (fun m ↦ Φᴴ * B₁ m)
/-- Numerator polynomial matrix for the lifted state approximation $\Phi \widetilde{W}(s; p)$. -/
noncomputable def romLiftedStateNumerPoly : Matrix n nIn (MvPolynomial (Option (Fin d)) ℂ) :=
  Φ.map MvPolynomial.C * romStateNumerPoly A₀ A₁ B₀ B₁ Φ
/-- Numerator polynomial matrix for the Galerkin reduced output transfer $\widetilde{H}(s; p)$. -/
noncomputable def romTransferNumerPoly : Matrix nOut nIn (MvPolynomial (Option (Fin d)) ℂ) :=
  transferNumerPoly (Φᴴ * A₀ * Φ) (fun m ↦ Φᴴ * A₁ m * Φ)
    (Φᴴ * B₀) (fun m ↦ Φᴴ * B₁ m) (C₀ * Φ) (fun m ↦ C₁ m * Φ)

/-- Multivariate rationality of the Galerkin reduced-order state transfer $\widetilde{W}(s; p)$,
lifted state approximation $\Phi \widetilde{W}(s; p)$, and reduced output transfer function
`((C(p) * Φ) * (s • 1 - Φᴴ * A(p) * Φ)⁻¹ * (Φᴴ * B(p)))` in `(s, p)`. -/
theorem rom_pencilTransfer_eq_eval_div (s : ℂ) (p : Fin d → ℂ)
    (hUnit : IsUnit (s • (1 : Matrix r r ℂ) - Φᴴ * coordAffineMatrix A₀ A₁ p * Φ)) :
    (romTransferDenomPoly A₀ A₁ Φ).eval (Option.elim' s p) ≠ 0 ∧
      (∀ (j : r) (k : nIn), ((s • (1 : Matrix r r ℂ) - Φᴴ * coordAffineMatrix A₀ A₁ p * Φ)⁻¹ *
        (Φᴴ * coordAffineMatrix B₀ B₁ p)) j k =
          (romStateNumerPoly A₀ A₁ B₀ B₁ Φ j k).eval (Option.elim' s p) /
            (romTransferDenomPoly A₀ A₁ Φ).eval (Option.elim' s p)) ∧
      (∀ (i : n) (k : nIn), (Φ * ((s • (1 : Matrix r r ℂ) - Φᴴ * coordAffineMatrix A₀ A₁ p * Φ)⁻¹ *
        (Φᴴ * coordAffineMatrix B₀ B₁ p))) i k =
          (romLiftedStateNumerPoly A₀ A₁ B₀ B₁ Φ i k).eval (Option.elim' s p) /
            (romTransferDenomPoly A₀ A₁ Φ).eval (Option.elim' s p)) ∧
      (∀ (i : nOut) (k : nIn), ((coordAffineMatrix C₀ C₁ p * Φ) *
        (s • (1 : Matrix r r ℂ) - Φᴴ * coordAffineMatrix A₀ A₁ p * Φ)⁻¹ *
          (Φᴴ * coordAffineMatrix B₀ B₁ p)) i k =
          (romTransferNumerPoly A₀ A₁ B₀ B₁ C₀ C₁ Φ i k).eval (Option.elim' s p) /
            (romTransferDenomPoly A₀ A₁ Φ).eval (Option.elim' s p)) := by
  have hUnit' : IsUnit (s • (1 : Matrix r r ℂ) -
      coordAffineMatrix (Φᴴ * A₀ * Φ) (fun m ↦ Φᴴ * A₁ m * Φ) p) := by
    rwa [← conjTranspose_mul_coordAffineMatrix_mul]
  have hW := stateTransfer_coordAffineMatrix_eq_eval_div
    (Φᴴ * A₀ * Φ) (fun m ↦ Φᴴ * A₁ m * Φ) (Φᴴ * B₀) (fun m ↦ Φᴴ * B₁ m) s p hUnit'
  have hH := pencilTransfer_coordAffineMatrix_eq_eval_div
    (Φᴴ * A₀ * Φ) (fun m ↦ Φᴴ * A₁ m * Φ) (Φᴴ * B₀) (fun m ↦ Φᴴ * B₁ m)
    (C₀ * Φ) (fun m ↦ C₁ m * Φ) s p hUnit'
  have hState : ∀ (j : r) (k : nIn), ((s • (1 : Matrix r r ℂ) -
      Φᴴ * coordAffineMatrix A₀ A₁ p * Φ)⁻¹ * (Φᴴ * coordAffineMatrix B₀ B₁ p)) j k =
        (romStateNumerPoly A₀ A₁ B₀ B₁ Φ j k).eval (Option.elim' s p) /
          (romTransferDenomPoly A₀ A₁ Φ).eval (Option.elim' s p) := fun j k ↦ by
    rw [conjTranspose_mul_coordAffineMatrix_mul, conjTranspose_mul_coordAffineMatrix]
    exact hW.2 j k
  refine ⟨hH.1, hState, fun i k ↦ ?_, fun i k ↦ ?_⟩
  · rw [Matrix.mul_apply, romLiftedStateNumerPoly, Matrix.mul_apply, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.map_apply, map_mul, MvPolynomial.eval_C, mul_div_assoc, hState j k]
  · rw [conjTranspose_mul_coordAffineMatrix_mul, conjTranspose_mul_coordAffineMatrix,
      coordAffineMatrix_mul]; exact hH.2 i k

/-- Ring endomorphism substituting $X_{\mathrm{none}} \mapsto i X_{\mathrm{none}}$ to pass from
Laplace frequency $s$ to real angular frequency $\omega$ via $s = i\omega$. -/
noncomputable def toImagFreqPoly :
    MvPolynomial (Option (Fin d)) ℂ →+* MvPolynomial (Option (Fin d)) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Option.elim' (MvPolynomial.C Complex.I * MvPolynomial.X none)
      (fun m ↦ MvPolynomial.X (some m)))

@[simp, grind =] theorem eval_toImagFreqPoly (Q : MvPolynomial (Option (Fin d)) ℂ) (z : ℂ)
    (p : Fin d → ℂ) :
    (toImagFreqPoly Q).eval (Option.elim' z p) = Q.eval (Option.elim' (Complex.I * z) p) := by
  have hcomp : (MvPolynomial.eval (Option.elim' z p)).comp toImagFreqPoly =
      MvPolynomial.eval (Option.elim' (Complex.I * z) p) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp only [RingHom.coe_comp, Function.comp_apply, toImagFreqPoly,
        MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C]
    · intro idx; cases idx <;> simp only [RingHom.coe_comp, Function.comp_apply, toImagFreqPoly,
        MvPolynomial.eval₂Hom_X', Option.elim'_none, Option.elim'_some, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
  exact DFunLike.congr_fun hcomp Q

/-- Along $s = i\omega$ with real $(\omega, p) \in \mathbb{R} \times \mathbb{R}^d$, the
reduced-order state solution $\widetilde{W}(i\omega; p)$, lifted approximation
$\Phi \widetilde{W}(i\omega; p)$, and reduced transfer function $\widetilde{H}(i\omega; p)$ are
multivariate rational functions evaluated at $(\omega, p)$. -/
theorem rom_freq_transfer_eq_eval_div (ω : ℝ) (p : Fin d → ℝ)
    (hUnit : IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix r r ℂ) -
        Φᴴ * coordAffineMatrix A₀ A₁ (fun m ↦ (p m : ℂ)) * Φ)) :
    let evalPt : Option (Fin d) → ℂ := Option.elim' (ω : ℂ) (fun m ↦ (p m : ℂ))
    let pℂ : Fin d → ℂ := fun m ↦ (p m : ℂ)
    (toImagFreqPoly (romTransferDenomPoly A₀ A₁ Φ)).eval evalPt ≠ 0 ∧
      (∀ (j : r) (k : nIn), (((Complex.I * (ω : ℂ)) • (1 : Matrix r r ℂ) -
        Φᴴ * coordAffineMatrix A₀ A₁ pℂ * Φ)⁻¹ * (Φᴴ * coordAffineMatrix B₀ B₁ pℂ)) j k =
          (toImagFreqPoly (romStateNumerPoly A₀ A₁ B₀ B₁ Φ j k)).eval evalPt /
            (toImagFreqPoly (romTransferDenomPoly A₀ A₁ Φ)).eval evalPt) ∧
      (∀ (i : n) (k : nIn), (Φ * (((Complex.I * (ω : ℂ)) • (1 : Matrix r r ℂ) -
        Φᴴ * coordAffineMatrix A₀ A₁ pℂ * Φ)⁻¹ * (Φᴴ * coordAffineMatrix B₀ B₁ pℂ))) i k =
          (toImagFreqPoly (romLiftedStateNumerPoly A₀ A₁ B₀ B₁ Φ i k)).eval evalPt /
            (toImagFreqPoly (romTransferDenomPoly A₀ A₁ Φ)).eval evalPt) ∧
      (∀ (i : nOut) (k : nIn), ((coordAffineMatrix C₀ C₁ pℂ * Φ) *
        ((Complex.I * (ω : ℂ)) • (1 : Matrix r r ℂ) - Φᴴ * coordAffineMatrix A₀ A₁ pℂ * Φ)⁻¹ *
          (Φᴴ * coordAffineMatrix B₀ B₁ pℂ)) i k =
          (toImagFreqPoly (romTransferNumerPoly A₀ A₁ B₀ B₁ C₀ C₁ Φ i k)).eval evalPt /
            (toImagFreqPoly (romTransferDenomPoly A₀ A₁ Φ)).eval evalPt) := by
  intro evalPt pℂ
  have hRom := rom_pencilTransfer_eq_eval_div A₀ A₁ B₀ B₁ C₀ C₁ Φ (Complex.I * (ω : ℂ)) pℂ hUnit
  simp only [evalPt, pℂ, eval_toImagFreqPoly]; exact hRom

end ReducedRationality

/-! ### 5. Non-Trivial `Fin 2` Multivariate Rational Evaluation Witness -/

/-- Concrete coupled `Fin 2` parametric LTI witness (`d = 1`) establishing joint non-vacuity of the
full-order and Galerkin reduced-order multivariate rational transfer representations at
$s = i$ and $p_0 = 1$, with nonzero off-diagonal full-order transfer value $-1 / (9 + 6i)$ and
nonzero reduced-order transfer value $1 / (6 + i)$. -/
theorem exists_fin2_multivariate_rational_witness :
    ∃ (A₀ : Matrix (Fin 2) (Fin 2) ℂ) (A₁ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (B₀ : Matrix (Fin 2) (Fin 1) ℂ) (B₁ : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ)
      (C₀ : Matrix (Fin 1) (Fin 2) ℂ) (C₁ : Fin 1 → Matrix (Fin 1) (Fin 2) ℂ)
      (Φ : Matrix (Fin 2) (Fin 1) ℂ), let p : Fin 1 → ℂ := fun _ ↦ 1; let s : ℂ := Complex.I
      IsUnit (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - coordAffineMatrix A₀ A₁ p) ∧
      (transferDenomPoly A₀ A₁).eval (Option.elim' s p) = 9 + 6 * Complex.I ∧
      (transferNumerPoly A₀ A₁ B₀ B₁ C₀ C₁ 0 0).eval (Option.elim' s p) = -1 ∧
      Matrix.pencilTransfer (1 : Matrix (Fin 2) (Fin 2) ℂ) (coordAffineMatrix A₀ A₁ p)
          (coordAffineMatrix B₀ B₁ p) (coordAffineMatrix C₀ C₁ p) s 0 0 = -1 / (9 + 6 * Complex.I) ∧
      Matrix.pencilTransfer (1 : Matrix (Fin 2) (Fin 2) ℂ) (coordAffineMatrix A₀ A₁ p)
          (coordAffineMatrix B₀ B₁ p) (coordAffineMatrix C₀ C₁ p) s 0 0 ≠ 0 ∧
      IsUnit (s • (1 : Matrix (Fin 1) (Fin 1) ℂ) - Φᴴ * coordAffineMatrix A₀ A₁ p * Φ) ∧
      ((coordAffineMatrix C₀ C₁ p * Φ) *
          (s • (1 : Matrix (Fin 1) (Fin 1) ℂ) - Φᴴ * coordAffineMatrix A₀ A₁ p * Φ)⁻¹ *
          (Φᴴ * coordAffineMatrix B₀ B₁ p)) 0 0 = 1 / (6 + Complex.I) := by
  obtain ⟨A₀, hA₀⟩ : ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -2 else 1) else (if j = 0 then -1 else -3) := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ M : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ,
      M = fun _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else 0 := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ M : Matrix (Fin 2) (Fin 1) ℂ,
      M = Matrix.of fun i _ ↦ if i = 0 then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ M : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ, M = 0 := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ M : Matrix (Fin 1) (Fin 2) ℂ,
      M = Matrix.of fun _ j ↦ if j = 0 then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ M : Fin 1 → Matrix (Fin 1) (Fin 2) ℂ, M = 0 := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ M : Matrix (Fin 2) (Fin 1) ℂ, M = Matrix.of fun _ _ ↦ 1 := ⟨_, rfl⟩
  refine ⟨A₀, A₁, B₀, B₁, C₀, C₁, Φ, ?_⟩; dsimp only
  let p : Fin 1 → ℂ := fun _ ↦ 1; let s : ℂ := Complex.I
  have hDenVal : (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - coordAffineMatrix A₀ A₁ p).det =
      9 + 6 * Complex.I := by
    rw [Matrix.det_fin_two]; simp only [s, p, hA₀, hA₁, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, coordAffineMatrix_apply, Matrix.of_apply, Fin.sum_univ_one, Fin.isValue,
      and_self, ↓reduceIte, one_ne_zero, zero_ne_one, and_false, smul_eq_mul]
    calc (Complex.I * 1 - (-2 + 1 * -1)) * (Complex.I * 1 - (-3 + 1 * 0)) -
          (Complex.I * 0 - (1 + 1 * 0)) * (Complex.I * 0 - (-1 + 1 * 0))
        = Complex.I ^ 2 + 6 * Complex.I + 10 := by ring
      _ = 9 + 6 * Complex.I := by rw [Complex.I_sq]; ring
  have hDenNe : (9 + 6 * Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have hre := congr_arg Complex.re h; norm_num at hre
  have hUnit : IsUnit (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - coordAffineMatrix A₀ A₁ p) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hDenVal, isUnit_iff_ne_zero]; exact hDenNe)
  have hEvalDen : (transferDenomPoly A₀ A₁).eval (Option.elim' s p) = 9 + 6 * Complex.I := by
    rw [eval_transferDenomPoly, hDenVal]
  have hEvalNum : (transferNumerPoly A₀ A₁ B₀ B₁ C₀ C₁ 0 0).eval (Option.elim' s p) = -1 := by
    rw [eval_transferNumerPoly]; simp only [s, p, hA₀, hA₁, hB₀, hB₁, hC₀, hC₁, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, Matrix.adjugate_fin_two, coordAffineMatrix_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, Matrix.of_apply,
      Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, and_self, ↓reduceIte, one_ne_zero, zero_ne_one, and_false, false_and,
      smul_eq_mul]; ring
  have hPencil : Matrix.pencilTransfer (1 : Matrix (Fin 2) (Fin 2) ℂ) (coordAffineMatrix A₀ A₁ p)
      (coordAffineMatrix B₀ B₁ p) (coordAffineMatrix C₀ C₁ p) s 0 0 = -1 / (9 + 6 * Complex.I) := by
    rw [(pencilTransfer_coordAffineMatrix_eq_eval_div A₀ A₁ B₀ B₁ C₀ C₁ s p hUnit).2 0 0,
      hEvalNum, hEvalDen]
  have hPencilNe : Matrix.pencilTransfer (1 : Matrix (Fin 2) (Fin 2) ℂ) (coordAffineMatrix A₀ A₁ p)
      (coordAffineMatrix B₀ B₁ p) (coordAffineMatrix C₀ C₁ p) s 0 0 ≠ 0 := by
    rw [hPencil]; exact div_ne_zero (by norm_num) hDenNe
  have hRomDet : (s • (1 : Matrix (Fin 1) (Fin 1) ℂ) - Φᴴ * coordAffineMatrix A₀ A₁ p * Φ).det =
      6 + Complex.I := by
    rw [Matrix.det_fin_one]; simp only [s, p, hA₀, hA₁, hΦ, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, coordAffineMatrix_apply,
      Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, and_self, ↓reduceIte,
      one_ne_zero, and_false, false_and, star_one, smul_eq_mul]; ring
  have hRomDenNe : (6 + Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have hre := congr_arg Complex.re h; norm_num at hre
  have hRomUnit :
      IsUnit (s • (1 : Matrix (Fin 1) (Fin 1) ℂ) - Φᴴ * coordAffineMatrix A₀ A₁ p * Φ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hRomDet, isUnit_iff_ne_zero]; exact hRomDenNe)
  have hRomVal : ((coordAffineMatrix C₀ C₁ p * Φ) *
      (s • (1 : Matrix (Fin 1) (Fin 1) ℂ) - Φᴴ * coordAffineMatrix A₀ A₁ p * Φ)⁻¹ *
      (Φᴴ * coordAffineMatrix B₀ B₁ p)) 0 0 = 1 / (6 + Complex.I) := by
    rw [(rom_pencilTransfer_eq_eval_div A₀ A₁ B₀ B₁ C₀ C₁ Φ s p hRomUnit).2.2.2 0 0,
      romTransferDenomPoly, eval_transferDenomPoly, ← conjTranspose_mul_coordAffineMatrix_mul,
      hRomDet, romTransferNumerPoly, eval_transferNumerPoly]
    simp only [hB₀, hB₁, hC₀, hC₁, hΦ, p, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two,
      Matrix.adjugate_fin_one, Matrix.one_apply, Matrix.zero_apply, coordAffineMatrix_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Pi.zero_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, star_one]; ring
  exact ⟨hUnit, hEvalDen, hEvalNum, hPencil, hPencilNe, hRomUnit, hRomVal⟩

end LTI

end Papers.arxiv_2512_23814
