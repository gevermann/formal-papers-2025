module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Tactic.FinCases

/-!
# Floquet–Bloch Symbols and Certified Spectral Maxima

Formalizes the closed-form Floquet–Bloch symbols and algebraic spectral extrema for all eight
periodic lattices in Section 7 (`app:bloch`, `tab:lattices-combined`) of Ennaceur and Jadlaoui
(`arXiv:2510.15546`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_15546`:

* `squareBlochSymbol`, `squareBlochSymbol_le`, `squareBlochSymbol_attained` (`8`).
* `triangularBlochSymbol`, `triangularBlochSymbol_eq_nine_sub_norm_sq`,
  `triangularBlochSymbol_le`, `triangularBlochSymbol_attained` (`9`).
* `cubicBlochSymbol`, `cubicBlochSymbol_le`, `cubicBlochSymbol_attained` (`12`).
* `bccBlochSymbol`, `bccBlochSymbol_le`, `bccBlochSymbol_attained` (`16`).
* `fccBlochSymbol`, `fcc_cos_sum_eq_norm_sq_sub_four`, `fccBlochSymbol_le`,
  `fccBlochSymbol_attained` (`16`).
* `kagomeTriIncidence`, `kagomeAdjMatrix`, `kagomeAdjMatrix_isHermitian`,
  `kagomeAdjMatrix_add_two_eq_conjTranspose_mul`, `kagomeAdjMatrix_add_two_posSemidef`,
  `kagomeFlatBandVec`, `kagomeFlatBandVec_ne_zero`, `kagomeAdjMatrix_mulVec_flatBandVec` (`-2`).
* `diamondBlochSymbol`, `diamondBlochSymbol_le`, `diamondBlochSymbol_attained` (`8`).
* `hypercubic4BlochSymbol`, `hypercubic4BlochSymbol_le`,
  `hypercubic4BlochSymbol_attained` (`16`).

## Source correspondence

* Subsection `app:bloch` and Table `tab:lattices-combined` (`0712_v26.tex`, lines 1429–1462,
  1573–1596): closed-form Bloch symbols, certified upper bounds, and attained extrema.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_15546

open scoped Matrix

/-! ### 3. Floquet–Bloch symbols and certified closed-form maxima -/

/-- Floquet–Bloch scalar symbol `4 - 2 cos θ₀ - 2 cos θ₁` of the `ℤ²` square lattice. -/
noncomputable def squareBlochSymbol (θ : Fin 2 → ℝ) : ℝ :=
  4 - 2 * Real.cos (θ 0) - 2 * Real.cos (θ 1)

lemma squareBlochSymbol_def (θ : Fin 2 → ℝ) :
    squareBlochSymbol θ = 4 - 2 * Real.cos (θ 0) - 2 * Real.cos (θ 1) := rfl

/-- `squareBlochSymbol θ ≤ 8` for all `θ ∈ ℝ²`. -/
theorem squareBlochSymbol_le (θ : Fin 2 → ℝ) : squareBlochSymbol θ ≤ 8 := by
  linarith [Real.neg_one_le_cos (θ 0), Real.neg_one_le_cos (θ 1), squareBlochSymbol_def θ]

/-- `squareBlochSymbol` attains its maximum `8` at `θ = (π, π)`. -/
theorem squareBlochSymbol_attained : squareBlochSymbol ![Real.pi, Real.pi] = 8 := by
  simp [squareBlochSymbol]; norm_num

/-- Floquet–Bloch scalar symbol `6 - 2 (cos θ₀ + cos θ₁ + cos (θ₀ + θ₁))` of the triangular
lattice. -/
noncomputable def triangularBlochSymbol (θ : Fin 2 → ℝ) : ℝ :=
  6 - 2 * (Real.cos (θ 0) + Real.cos (θ 1) + Real.cos (θ 0 + θ 1))

lemma triangularBlochSymbol_def (θ : Fin 2 → ℝ) :
    triangularBlochSymbol θ =
      6 - 2 * (Real.cos (θ 0) + Real.cos (θ 1) + Real.cos (θ 0 + θ 1)) := rfl

private lemma exp_I_mul_re (t : ℝ) : (Complex.exp (Complex.I * t)).re = Real.cos t := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_re]

private lemma exp_I_mul_im (t : ℝ) : (Complex.exp (Complex.I * t)).im = Real.sin t := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_im]

private lemma exp_neg_I_mul_re (t : ℝ) : (Complex.exp (-Complex.I * t)).re = Real.cos t := by
  have h : -Complex.I * (t : ℂ) = Complex.I * ((-t : ℝ) : ℂ) := by push_cast; ring
  rw [h, exp_I_mul_re, Real.cos_neg]

private lemma exp_neg_I_mul_im (t : ℝ) : (Complex.exp (-Complex.I * t)).im = -Real.sin t := by
  have h : -Complex.I * (t : ℂ) = Complex.I * ((-t : ℝ) : ℂ) := by push_cast; ring
  rw [h, exp_I_mul_im, Real.sin_neg]

/-- Exact norm-square identity certifying
`triangularBlochSymbol θ = 9 - ‖1 + e^{iθ₀} + e^{-iθ₁}‖²`. -/
theorem triangularBlochSymbol_eq_nine_sub_norm_sq (θ : Fin 2 → ℝ) :
    triangularBlochSymbol θ =
      9 - ‖(1 : ℂ) + Complex.exp (Complex.I * θ 0) + Complex.exp (-Complex.I * θ 1)‖ ^ 2 := by
  rw [triangularBlochSymbol, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, exp_I_mul_re, exp_neg_I_mul_re,
    Complex.add_im, Complex.one_im, exp_I_mul_im, exp_neg_I_mul_im, Real.cos_add]
  linarith [Real.cos_sq_add_sin_sq (θ 0), Real.cos_sq_add_sin_sq (θ 1)]

/-- `triangularBlochSymbol θ ≤ 9` for all `θ ∈ ℝ²`. -/
theorem triangularBlochSymbol_le (θ : Fin 2 → ℝ) : triangularBlochSymbol θ ≤ 9 := by
  rw [triangularBlochSymbol_eq_nine_sub_norm_sq]
  linarith [sq_nonneg ‖(1 : ℂ) + Complex.exp (Complex.I * θ 0) + Complex.exp (-Complex.I * θ 1)‖]

/-- `triangularBlochSymbol` attains its maximum `9` at the Brillouin-zone corner `(2π/3, 2π/3)`. -/
theorem triangularBlochSymbol_attained :
    triangularBlochSymbol ![2 * Real.pi / 3, 2 * Real.pi / 3] = 9 := by
  have hc1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have hc2 : Real.cos (2 * Real.pi / 3 + 2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 + 2 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
    ring
  simp [triangularBlochSymbol, hc1, hc2]; norm_num

/-- Floquet–Bloch scalar symbol `2 (3 - cos θ₀ - cos θ₁ - cos θ₂)` of the `ℤ³` cubic lattice. -/
noncomputable def cubicBlochSymbol (θ : Fin 3 → ℝ) : ℝ :=
  2 * (3 - Real.cos (θ 0) - Real.cos (θ 1) - Real.cos (θ 2))

lemma cubicBlochSymbol_def (θ : Fin 3 → ℝ) :
    cubicBlochSymbol θ = 2 * (3 - Real.cos (θ 0) - Real.cos (θ 1) - Real.cos (θ 2)) := rfl

/-- `cubicBlochSymbol θ ≤ 12` for all `θ ∈ ℝ³`. -/
theorem cubicBlochSymbol_le (θ : Fin 3 → ℝ) : cubicBlochSymbol θ ≤ 12 := by
  linarith [Real.neg_one_le_cos (θ 0), Real.neg_one_le_cos (θ 1), Real.neg_one_le_cos (θ 2),
    cubicBlochSymbol_def θ]

/-- `cubicBlochSymbol` attains its maximum `12` at `(π, π, π)`. -/
theorem cubicBlochSymbol_attained : cubicBlochSymbol ![Real.pi, Real.pi, Real.pi] = 12 := by
  simp [cubicBlochSymbol]; norm_num

/-- Largest Floquet–Bloch eigenvalue `8 + |8 cos(θ₀/2) cos(θ₁/2) cos(θ₂/2)|` of the BCC lattice. -/
noncomputable def bccBlochSymbol (θ : Fin 3 → ℝ) : ℝ :=
  8 + |8 * Real.cos (θ 0 / 2) * Real.cos (θ 1 / 2) * Real.cos (θ 2 / 2)|

lemma bccBlochSymbol_def (θ : Fin 3 → ℝ) :
    bccBlochSymbol θ =
      8 + |8 * Real.cos (θ 0 / 2) * Real.cos (θ 1 / 2) * Real.cos (θ 2 / 2)| := rfl

/-- `bccBlochSymbol θ ≤ 16` for all `θ ∈ ℝ³`. -/
theorem bccBlochSymbol_le (θ : Fin 3 → ℝ) : bccBlochSymbol θ ≤ 16 := by
  rw [bccBlochSymbol, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
  have h0 := Real.abs_cos_le_one (θ 0 / 2)
  have h1 := Real.abs_cos_le_one (θ 1 / 2)
  have h2 := Real.abs_cos_le_one (θ 2 / 2)
  have h01 : |Real.cos (θ 0 / 2)| * |Real.cos (θ 1 / 2)| ≤ 1 := by
    nlinarith [abs_nonneg (Real.cos (θ 0 / 2)), abs_nonneg (Real.cos (θ 1 / 2))]
  have h012 : |Real.cos (θ 0 / 2)| * |Real.cos (θ 1 / 2)| * |Real.cos (θ 2 / 2)| ≤ 1 := by
    nlinarith [abs_nonneg (Real.cos (θ 2 / 2))]
  linarith

/-- `bccBlochSymbol` attains its maximum `16` at `(0, 0, 0)`. -/
theorem bccBlochSymbol_attained : bccBlochSymbol ![0, 0, 0] = 16 := by
  simp [bccBlochSymbol]; norm_num

/-- Floquet–Bloch scalar symbol of the FCC lattice. -/
noncomputable def fccBlochSymbol (θ : Fin 3 → ℝ) : ℝ :=
  12 - 2 * (Real.cos (θ 0) + Real.cos (θ 1) + Real.cos (θ 2) +
    Real.cos (θ 0 - θ 1) + Real.cos (θ 1 - θ 2) + Real.cos (θ 2 - θ 0))

lemma fccBlochSymbol_def (θ : Fin 3 → ℝ) :
    fccBlochSymbol θ = 12 - 2 * (Real.cos (θ 0) + Real.cos (θ 1) + Real.cos (θ 2) +
      Real.cos (θ 0 - θ 1) + Real.cos (θ 1 - θ 2) + Real.cos (θ 2 - θ 0)) := rfl

/-- Exact algebraic identity certifying the FCC adjacency symbol minimum `-4`:
`2 (cos θ₀ + cos θ₁ + cos θ₂ + cos(θ₀-θ₁) + cos(θ₁-θ₂) + cos(θ₂-θ₀))`
`= ‖1 + e^{iθ₀} + e^{iθ₁} + e^{iθ₂}‖² - 4`. -/
theorem fcc_cos_sum_eq_norm_sq_sub_four (θ : Fin 3 → ℝ) :
    2 * (Real.cos (θ 0) + Real.cos (θ 1) + Real.cos (θ 2) +
      Real.cos (θ 0 - θ 1) + Real.cos (θ 1 - θ 2) + Real.cos (θ 2 - θ 0)) =
      ‖(1 : ℂ) + Complex.exp (Complex.I * θ 0) + Complex.exp (Complex.I * θ 1) +
        Complex.exp (Complex.I * θ 2)‖ ^ 2 - 4 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, exp_I_mul_re,
    Complex.add_im, Complex.one_im, exp_I_mul_im, Real.cos_sub]
  linarith [Real.cos_sq_add_sin_sq (θ 0), Real.cos_sq_add_sin_sq (θ 1),
    Real.cos_sq_add_sin_sq (θ 2)]

/-- `fccBlochSymbol θ ≤ 16` for all `θ ∈ ℝ³`. -/
theorem fccBlochSymbol_le (θ : Fin 3 → ℝ) : fccBlochSymbol θ ≤ 16 := by
  rw [fccBlochSymbol, fcc_cos_sum_eq_norm_sq_sub_four]
  linarith [sq_nonneg ‖(1 : ℂ) + Complex.exp (Complex.I * θ 0) + Complex.exp (Complex.I * θ 1) +
    Complex.exp (Complex.I * θ 2)‖]

/-- `fccBlochSymbol` attains its maximum `16` at `(π, π, 0)`. -/
theorem fccBlochSymbol_attained : fccBlochSymbol ![Real.pi, Real.pi, 0] = 16 := by
  simp [fccBlochSymbol]; norm_num

/-- The `2 × 3` triangle-incidence Bloch matrix `B(θ)` of the Kagome lattice with rows
`(1, 1, 1)` and `(1, e^{-iθ₀}, e^{-iθ₁})`. -/
noncomputable def kagomeTriIncidence (θ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 3) ℂ :=
  Matrix.of fun r j ↦
    match r, j with
    | ⟨0, _⟩, _ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ => Complex.exp (-Complex.I * θ 0)
    | ⟨1, _⟩, ⟨2, _⟩ => Complex.exp (-Complex.I * θ 1)

/-- The `3 × 3` Hermitian Floquet–Bloch adjacency matrix `A(θ)` of the Kagome lattice. -/
noncomputable def kagomeAdjMatrix (θ : Fin 2 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨0, _⟩, ⟨1, _⟩ => 1 + Complex.exp (-Complex.I * θ 0)
    | ⟨0, _⟩, ⟨2, _⟩ => 1 + Complex.exp (-Complex.I * θ 1)
    | ⟨1, _⟩, ⟨0, _⟩ => 1 + Complex.exp (Complex.I * θ 0)
    | ⟨1, _⟩, ⟨1, _⟩ => 0
    | ⟨1, _⟩, ⟨2, _⟩ => 1 + Complex.exp (-Complex.I * (θ 1 - θ 0))
    | ⟨2, _⟩, ⟨0, _⟩ => 1 + Complex.exp (Complex.I * θ 1)
    | ⟨2, _⟩, ⟨1, _⟩ => 1 + Complex.exp (Complex.I * (θ 1 - θ 0))
    | ⟨2, _⟩, ⟨2, _⟩ => 0

private lemma conj_exp_neg_I_mul (t : ℝ) :
    starRingEnd ℂ (Complex.exp (-(Complex.I * t))) = Complex.exp (Complex.I * t) := by
  rw [← Complex.exp_conj]; congr 1; simp

private lemma conj_exp_I_mul (t : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * t)) = Complex.exp (-(Complex.I * t)) := by
  rw [← Complex.exp_conj]; congr 1; simp

/-- `kagomeAdjMatrix θ` is Hermitian for every `θ ∈ ℝ²`. -/
theorem kagomeAdjMatrix_isHermitian (θ : Fin 2 → ℝ) : (kagomeAdjMatrix θ).IsHermitian := by
  ext i j
  have hd1 : (Complex.I * ((θ 1 : ℂ) - θ 0)) = (Complex.I * ((θ 1 - θ 0 : ℝ) : ℂ)) := by
    push_cast; ring
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, kagomeAdjMatrix, hd1, conj_exp_neg_I_mul, conj_exp_I_mul]

/-- Exact factorization `A(θ) + 2 I = B(θ)ᴴ B(θ)` on the Kagome lattice. -/
theorem kagomeAdjMatrix_add_two_eq_conjTranspose_mul (θ : Fin 2 → ℝ) :
    kagomeAdjMatrix θ + (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      (kagomeTriIncidence θ)ᴴ * kagomeTriIncidence θ := by
  ext i j
  have hstar : ∀ t : ℝ, star (Complex.exp (-Complex.I * t)) = Complex.exp (Complex.I * t) := by
    intro t; change starRingEnd ℂ _ = _; rw [neg_mul, conj_exp_neg_I_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, kagomeAdjMatrix, kagomeTriIncidence,
      Matrix.of_apply, star_one, hstar, one_mul, mul_one, smul_eq_mul, zero_add]
  · norm_num
  · simp
  · simp
  · simp
  · rw [← Complex.exp_add]; ring_nf; simp; norm_num
  · have h12 : (⟨1, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩ := by decide
    simp only [h12, ↓reduceIte, mul_zero, add_zero]
    rw [← Complex.exp_add]; congr 2; ring
  · simp
  · have h21 : (⟨2, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩ := by decide
    simp only [h21, ↓reduceIte, mul_zero, add_zero]
    rw [← Complex.exp_add]; congr 2; ring
  · simp only [↓reduceIte, mul_one]
    rw [← Complex.exp_add]; ring_nf; simp; norm_num

/-- `A(θ) + 2 I` is positive semidefinite: `0 ≤ Re ⟨v, (A(θ) + 2 I) v⟩` for all `v ∈ ℂ³`. -/
theorem kagomeAdjMatrix_add_two_posSemidef (θ : Fin 2 → ℝ) (v : Fin 3 → ℂ) :
    0 ≤ (star v ⬝ᵥ (kagomeAdjMatrix θ + (2 : ℂ) • 1).mulVec v).re := by
  rw [kagomeAdjMatrix_add_two_eq_conjTranspose_mul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  let w := (kagomeTriIncidence θ).mulVec v
  have hre : ∀ z : ℂ, 0 ≤ ((star z) * z).re := fun z ↦ by
    change 0 ≤ (starRingEnd ℂ z * z).re
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg z
  change 0 ≤ (star w ⬝ᵥ w).re
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.add_re]
  exact add_nonneg (hre (w 0)) (hre (w 1))

/-- Explicit nonzero kernel vector of `kagomeTriIncidence θ` realizing the Kagome flat band `-2`
at every `θ ∈ ℝ²`. -/
noncomputable def kagomeFlatBandVec (θ : Fin 2 → ℝ) : Fin 3 → ℂ :=
  let e₀ := Complex.exp (-Complex.I * θ 0)
  let e₁ := Complex.exp (-Complex.I * θ 1)
  if e₀ = 1 ∧ e₁ = 1 then ![1, -1, 0] else ![e₁ - e₀, 1 - e₁, e₀ - 1]

/-- `kagomeFlatBandVec θ` is nonzero for every `θ ∈ ℝ²`. -/
theorem kagomeFlatBandVec_ne_zero (θ : Fin 2 → ℝ) : kagomeFlatBandVec θ ≠ 0 := by
  dsimp [kagomeFlatBandVec]
  split_ifs with h
  · intro hz; have h0 := congrFun hz 0; norm_num at h0
  · intro hz; apply h
    exact ⟨sub_eq_zero.mp (congrFun hz 2), (sub_eq_zero.mp (congrFun hz 1)).symm⟩

/-- `kagomeFlatBandVec θ` is an exact eigenvector of `kagomeAdjMatrix θ` with eigenvalue `-2`
for every `θ ∈ ℝ²`. -/
theorem kagomeAdjMatrix_mulVec_flatBandVec (θ : Fin 2 → ℝ) :
    (kagomeAdjMatrix θ).mulVec (kagomeFlatBandVec θ) = (-2 : ℂ) • kagomeFlatBandVec θ := by
  have hker : (kagomeTriIncidence θ).mulVec (kagomeFlatBandVec θ) = 0 := by
    dsimp [kagomeFlatBandVec]; split_ifs with h
    · ext r
      rcases h with ⟨he₀, _⟩
      rw [neg_mul] at he₀
      fin_cases r <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, kagomeTriIncidence, he₀]
    · ext r
      fin_cases r
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, kagomeTriIncidence]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, kagomeTriIncidence]; ring
  have hsum : (kagomeAdjMatrix θ + (2 : ℂ) • 1).mulVec (kagomeFlatBandVec θ) = 0 := by
    rw [kagomeAdjMatrix_add_two_eq_conjTranspose_mul, ← Matrix.mulVec_mulVec, hker,
      Matrix.mulVec_zero]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hsum
  exact (eq_neg_of_add_eq_zero_left hsum).trans (neg_smul _ _).symm

/-- Largest Floquet–Bloch eigenvalue `4 + ‖1 + e^{-iθ₀} + e^{-iθ₁} + e^{-iθ₂}‖` of the diamond
lattice. -/
noncomputable def diamondBlochSymbol (θ : Fin 3 → ℝ) : ℝ :=
  4 + ‖(1 : ℂ) + Complex.exp (-Complex.I * θ 0) + Complex.exp (-Complex.I * θ 1) +
    Complex.exp (-Complex.I * θ 2)‖

lemma diamondBlochSymbol_def (θ : Fin 3 → ℝ) :
    diamondBlochSymbol θ = 4 + ‖(1 : ℂ) + Complex.exp (-Complex.I * θ 0) +
      Complex.exp (-Complex.I * θ 1) + Complex.exp (-Complex.I * θ 2)‖ := rfl

private lemma norm_exp_neg_I_mul (t : ℝ) : ‖Complex.exp (-Complex.I * t)‖ = 1 := by
  rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- `diamondBlochSymbol θ ≤ 8` for all `θ ∈ ℝ³`. -/
theorem diamondBlochSymbol_le (θ : Fin 3 → ℝ) : diamondBlochSymbol θ ≤ 8 := by
  rw [diamondBlochSymbol]
  have h1 := norm_add_le
    ((1 : ℂ) + Complex.exp (-Complex.I * θ 0) + Complex.exp (-Complex.I * θ 1))
    (Complex.exp (-Complex.I * θ 2))
  have h2 := norm_add_le ((1 : ℂ) + Complex.exp (-Complex.I * θ 0))
    (Complex.exp (-Complex.I * θ 1))
  have h3 := norm_add_le (1 : ℂ) (Complex.exp (-Complex.I * θ 0))
  rw [norm_exp_neg_I_mul] at h1
  rw [norm_exp_neg_I_mul] at h2
  rw [norm_one, norm_exp_neg_I_mul] at h3
  linarith

/-- `diamondBlochSymbol` attains its maximum `8` at `(0, 0, 0)`. -/
theorem diamondBlochSymbol_attained : diamondBlochSymbol ![0, 0, 0] = 8 := by
  simp [diamondBlochSymbol]; norm_num

/-- Floquet–Bloch scalar symbol `8 - 2 ∑ j, cos (θ j)` of the `ℤ⁴` hypercubic lattice. -/
noncomputable def hypercubic4BlochSymbol (θ : Fin 4 → ℝ) : ℝ :=
  8 - 2 * ∑ j : Fin 4, Real.cos (θ j)

lemma hypercubic4BlochSymbol_def (θ : Fin 4 → ℝ) :
    hypercubic4BlochSymbol θ = 8 - 2 * ∑ j : Fin 4, Real.cos (θ j) := rfl

/-- `hypercubic4BlochSymbol θ ≤ 16` for all `θ ∈ ℝ⁴`. -/
theorem hypercubic4BlochSymbol_le (θ : Fin 4 → ℝ) : hypercubic4BlochSymbol θ ≤ 16 := by
  rw [hypercubic4BlochSymbol, Fin.sum_univ_four]
  linarith [Real.neg_one_le_cos (θ 0), Real.neg_one_le_cos (θ 1),
    Real.neg_one_le_cos (θ 2), Real.neg_one_le_cos (θ 3)]

/-- `hypercubic4BlochSymbol` attains its maximum `16` at `(π, π, π, π)`. -/
theorem hypercubic4BlochSymbol_attained :
    hypercubic4BlochSymbol ![Real.pi, Real.pi, Real.pi, Real.pi] = 16 := by
  simp [hypercubic4BlochSymbol, Fin.sum_univ_four]; norm_num


end Papers.arxiv_2510_15546
