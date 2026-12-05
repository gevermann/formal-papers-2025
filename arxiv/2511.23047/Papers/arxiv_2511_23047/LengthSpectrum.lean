module

/- Source paper attribution (adapted work):
   Adapted from: Eldar Sultanow and Andreas Hatziiliou,
   "Hearing the Sides: Recovering a Planar Rectangle from Eigenvalues",
   arXiv:2511.23047 (v2, 2025-12-19), https://arxiv.org/abs/2511.23047.
   Copyright (c) 2025 Eldar Sultanow, Andreas Hatziiliou. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2511_23047.RectangleSpectrum

/-!
# Semiclassical Orbit Action, Phase, and Discrete Fourier Length Spectrum

Formalizes the semiclassical periodic-orbit action $S(L, E) = L\sqrt{E}$ and conjugate phase
pairing $\exp(i L \sqrt{\lambda}) + \exp(-i L \sqrt{\lambda}) = 2\cos(L \sqrt{\lambda})$,
together with the finite-window discrete Fourier length power spectrum $S(L)$, its real
cosine/sine quadrature evaluation formula, and its specialization to the planar rectangle
$\Omega_{a,b} = (0, a) \times (0, b)$ from Eldar Sultanow and Andreas Hatziiliou, *Hearing the
Sides: Recovering a Planar Rectangle from Eigenvalues* (`arXiv:2511.23047v2`).

## Main declarations

* `Papers.«arxiv-2511.23047».semiclassicalOrbitAction`,
  `Papers.«arxiv-2511.23047».semiclassicalOrbitAction_def`,
  `Papers.«arxiv-2511.23047».semiclassicalOrbitAction_apply`,
  `Papers.«arxiv-2511.23047».exp_add_exp_neg_semiclassical_phase`: classical action
  $S(L, E) = L\sqrt{E}$ of a billiard orbit of length $L$ at energy $E$ and real cosine trace
  combination $\exp(i L \sqrt{\lambda}) + \exp(-i L \sqrt{\lambda}) = 2 \cos(L \sqrt{\lambda})$.
* `Papers.«arxiv-2511.23047».weightedLengthSpectrum`,
  `Papers.«arxiv-2511.23047».weightedLengthSpectrum_def`,
  `Papers.«arxiv-2511.23047».weightedLengthSpectrum_eq_cos_sq_add_sin_sq`,
  `Papers.«arxiv-2511.23047».weightedLengthSpectrum_nonneg`,
  `Papers.«arxiv-2511.23047».weightedLengthSpectrum_neg`,
  `Papers.«arxiv-2511.23047».weightedLengthSpectrum_zero`,
  `Papers.«arxiv-2511.23047».weightedLengthSpectrum_le_sum_abs_sq`: finite-window discrete Fourier
  power spectrum $S_{W,t,f}(L) = \left|\sum_{k \in W} f(k) e^{-i L t(k)}\right|^2$, its
  cosine/sine quadrature identity, nonnegativity, evenness, zero-length evaluation, and
  triangle-inequality envelope bound.
* `Papers.«arxiv-2511.23047».rectLengthSpectrum`,
  `Papers.«arxiv-2511.23047».rectLengthSpectrum_def`,
  `Papers.«arxiv-2511.23047».rectLengthSpectrum_eq_weightedLengthSpectrum`,
  `Papers.«arxiv-2511.23047».rectLengthSpectrum_eq_cos_sq_add_sin_sq`,
  `Papers.«arxiv-2511.23047».rectLengthSpectrum_nonneg`,
  `Papers.«arxiv-2511.23047».rectLengthSpectrum_neg`,
  `Papers.«arxiv-2511.23047».rectLengthSpectrum_zero`,
  `Papers.«arxiv-2511.23047».rectLengthSpectrum_le_sum_abs_sq`: specialization to rectangular
  Dirichlet spectral fluctuations $F(\lambda_k)$ on `rectDomain a b`, quadrature evaluation
  formula, nonnegativity, evenness, zero-length value, and envelope bound.

## Source correspondence

- `main.tex`, Section 5 (Listing 3, lines 207–226) and Appendix B
  (lines 315–322, `\label{eq:spectral-density}`): `semiclassicalOrbitAction`,
  `semiclassicalOrbitAction_def`, `semiclassicalOrbitAction_apply`,
  `exp_add_exp_neg_semiclassical_phase`, `weightedLengthSpectrum`, `weightedLengthSpectrum_def`,
  `weightedLengthSpectrum_eq_cos_sq_add_sin_sq`, `weightedLengthSpectrum_nonneg`,
  `weightedLengthSpectrum_neg`, `weightedLengthSpectrum_zero`,
  `weightedLengthSpectrum_le_sum_abs_sq`, `rectLengthSpectrum`, `rectLengthSpectrum_def`,
  `rectLengthSpectrum_eq_weightedLengthSpectrum`, `rectLengthSpectrum_eq_cos_sq_add_sin_sq`,
  `rectLengthSpectrum_nonneg`, `rectLengthSpectrum_neg`, `rectLengthSpectrum_zero`,
  `rectLengthSpectrum_le_sum_abs_sq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_23047

open TauCeti.PDE

/-! ### Semiclassical Action, Phase, and Discrete Fourier Length Spectrum -/

section SemiclassicalPhaseAndLengthSpectrum

/-- Classical action $S(L, E) = L \sqrt{E}$ (in dimensionless units $\hbar = 1$) of a periodic
billiard orbit of geometric length $L$ at energy $E$. -/
def semiclassicalOrbitAction (L E : ℝ) : ℝ :=
  L * Real.sqrt E

/-- Definitional expansion of `Papers.«arxiv-2511.23047».semiclassicalOrbitAction`. -/
theorem semiclassicalOrbitAction_def (L E : ℝ) :
    semiclassicalOrbitAction L E = L * Real.sqrt E := by rfl

/-- Pointwise evaluation of `Papers.«arxiv-2511.23047».semiclassicalOrbitAction`. -/
@[simp, grind =]
theorem semiclassicalOrbitAction_apply (L E : ℝ) :
    semiclassicalOrbitAction L E = L * Real.sqrt E := by rfl

/-- Pairing the conjugate semiclassical phase factors $\exp(\pm i L \sqrt{\lambda})$ produces the
real cosine oscillatory contribution $2 \cos(L \sqrt{\lambda})$. -/
theorem exp_add_exp_neg_semiclassical_phase (L lam : ℝ) :
    Complex.exp (Complex.I * ((L * Real.sqrt lam : ℝ) : ℂ)) +
      Complex.exp (-(Complex.I * ((L * Real.sqrt lam : ℝ) : ℂ))) =
      (2 * Real.cos (L * Real.sqrt lam) : ℝ) := by
  set θ : ℝ := semiclassicalOrbitAction L lam
  have hθ : L * Real.sqrt lam = θ := (semiclassicalOrbitAction_apply L lam).symm
  rw [hθ]
  have hpos : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
  have hneg : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Finite-window discrete Fourier power spectrum
$S_{W,t,f}(L) = \left|\sum_{k \in W} f(k)\, e^{-i L t(k)}\right|^2$ for real sample frequencies
$t : \iota \to \mathbb{R}$ and real weights $f : \iota \to \mathbb{R}$. -/
def weightedLengthSpectrum {ι : Type*} (W : Finset ι) (t f : ι → ℝ) (L : ℝ) : ℝ :=
  ‖∑ k ∈ W, (f k : ℂ) * Complex.exp (-Complex.I * ((L * t k : ℝ) : ℂ))‖ ^ 2

/-- Definitional expansion of `Papers.«arxiv-2511.23047».weightedLengthSpectrum`. -/
theorem weightedLengthSpectrum_def {ι : Type*} (W : Finset ι) (t f : ι → ℝ) (L : ℝ) :
    weightedLengthSpectrum W t f L =
      ‖∑ k ∈ W, (f k : ℂ) * Complex.exp (-Complex.I * ((L * t k : ℝ) : ℂ))‖ ^ 2 := by rfl

/-- Real cosine/sine quadrature decomposition
$S_{W,t,f}(L) = \left(\sum_{k \in W} f(k)\cos(L t(k))\right)^2 +
\left(-\sum_{k \in W} f(k)\sin(L t(k))\right)^2$ of `weightedLengthSpectrum`. -/
theorem weightedLengthSpectrum_eq_cos_sq_add_sin_sq {ι : Type*}
    (W : Finset ι) (t f : ι → ℝ) (L : ℝ) :
    weightedLengthSpectrum W t f L =
      (∑ k ∈ W, f k * Real.cos (L * t k)) ^ 2 +
        (-∑ k ∈ W, f k * Real.sin (L * t k)) ^ 2 := by
  rw [weightedLengthSpectrum_def, Complex.sq_norm, Complex.normSq_apply]
  have hterm : ∀ k : ι,
      (f k : ℂ) * Complex.exp (-Complex.I * ((L * t k : ℝ) : ℂ)) =
        ((f k * Real.cos (L * t k) : ℝ) : ℂ) +
          ((-(f k * Real.sin (L * t k)) : ℝ) : ℂ) * Complex.I := fun k ↦ by
    have hexp : -Complex.I * ((L * t k : ℝ) : ℂ) = ((-(L * t k) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  simp_rw [hterm]
  rw [Complex.re_sum, Complex.im_sum]
  have hre : (∑ k ∈ W, (((f k * Real.cos (L * t k) : ℝ) : ℂ) +
      ((-(f k * Real.sin (L * t k)) : ℝ) : ℂ) * Complex.I).re) =
      ∑ k ∈ W, f k * Real.cos (L * t k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have him : (∑ k ∈ W, (((f k * Real.cos (L * t k) : ℝ) : ℂ) +
      ((-(f k * Real.sin (L * t k)) : ℝ) : ℂ) * Complex.I).im) =
      -∑ k ∈ W, f k * Real.sin (L * t k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
  rw [hre, him]
  ring

/-- Nonnegativity of `Papers.«arxiv-2511.23047».weightedLengthSpectrum`. -/
theorem weightedLengthSpectrum_nonneg {ι : Type*} (W : Finset ι) (t f : ι → ℝ) (L : ℝ) :
    0 ≤ weightedLengthSpectrum W t f L := by
  rw [weightedLengthSpectrum_def]
  positivity

/-- Evenness $S_{W,t,f}(-L) = S_{W,t,f}(L)$ of
`Papers.«arxiv-2511.23047».weightedLengthSpectrum`. -/
@[simp, grind =]
theorem weightedLengthSpectrum_neg {ι : Type*} (W : Finset ι) (t f : ι → ℝ) (L : ℝ) :
    weightedLengthSpectrum W t f (-L) = weightedLengthSpectrum W t f L := by
  rw [weightedLengthSpectrum_eq_cos_sq_add_sin_sq, weightedLengthSpectrum_eq_cos_sq_add_sin_sq]
  have hcos : (∑ k ∈ W, f k * Real.cos ((-L) * t k)) =
      ∑ k ∈ W, f k * Real.cos (L * t k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_mul, Real.cos_neg]
  have hsin : (∑ k ∈ W, f k * Real.sin ((-L) * t k)) =
      -∑ k ∈ W, f k * Real.sin (L * t k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_mul, Real.sin_neg, mul_neg]
  rw [hcos, hsin]
  ring

/-- Zero-length evaluation $S_{W,t,f}(0) = \left(\sum_{k \in W} f(k)\right)^2$ of
`Papers.«arxiv-2511.23047».weightedLengthSpectrum`. -/
@[simp, grind =]
theorem weightedLengthSpectrum_zero {ι : Type*} (W : Finset ι) (t f : ι → ℝ) :
    weightedLengthSpectrum W t f 0 = (∑ k ∈ W, f k) ^ 2 := by
  rw [weightedLengthSpectrum_eq_cos_sq_add_sin_sq]
  simp

/-- Uniform triangle-inequality envelope bound
$S_{W,t,f}(L) \le \left(\sum_{k \in W} |f(k)|\right)^2$ for
`Papers.«arxiv-2511.23047».weightedLengthSpectrum`. -/
theorem weightedLengthSpectrum_le_sum_abs_sq {ι : Type*}
    (W : Finset ι) (t f : ι → ℝ) (L : ℝ) :
    weightedLengthSpectrum W t f L ≤ (∑ k ∈ W, |f k|) ^ 2 := by
  rw [weightedLengthSpectrum_def]
  have hnorm : ‖∑ k ∈ W, (f k : ℂ) * Complex.exp (-Complex.I * ((L * t k : ℝ) : ℂ))‖ ≤
      ∑ k ∈ W, |f k| := by
    refine (norm_sum_le W _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : -Complex.I * ((L * t k : ℝ) : ℂ) = ((-(L * t k) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Finite-window discrete Fourier length spectrum
$S_{a,b,W}(L) = \left|\sum_{k \in W} F(\lambda_k)\, e^{-i L \sqrt{\lambda_k}}\right|^2$ of the
spectral fluctuations on `rectDomain a b` over an index window $W \subset \mathbb{N}$. -/
def rectLengthSpectrum (a b : ℝ) (W : Finset ℕ) (L : ℝ) : ℝ :=
  ‖∑ k ∈ W,
    (rectSpectralFluctuation a b (dirichletVariationalEigenvalue (rectDomain a b) k) : ℂ) *
      Complex.exp (-Complex.I *
        ((L * Real.sqrt (dirichletVariationalEigenvalue (rectDomain a b) k) : ℝ) : ℂ))‖ ^ 2

/-- Definitional expansion of `Papers.«arxiv-2511.23047».rectLengthSpectrum`. -/
theorem rectLengthSpectrum_def (a b : ℝ) (W : Finset ℕ) (L : ℝ) :
    rectLengthSpectrum a b W L =
      ‖∑ k ∈ W,
        (rectSpectralFluctuation a b (dirichletVariationalEigenvalue (rectDomain a b) k) : ℂ) *
          Complex.exp (-Complex.I *
            ((L * Real.sqrt (dirichletVariationalEigenvalue (rectDomain a b) k) : ℝ) : ℂ))‖ ^ 2 :=
  by rfl

/-- Specialization of `Papers.«arxiv-2511.23047».weightedLengthSpectrum` to the rectangular
Dirichlet spectral fluctuations and square-root eigenvalues on `rectDomain a b`. -/
theorem rectLengthSpectrum_eq_weightedLengthSpectrum (a b : ℝ) (W : Finset ℕ) (L : ℝ) :
    rectLengthSpectrum a b W L =
      weightedLengthSpectrum W
        (fun k ↦ Real.sqrt (dirichletVariationalEigenvalue (rectDomain a b) k))
        (fun k ↦ rectSpectralFluctuation a b
          (dirichletVariationalEigenvalue (rectDomain a b) k)) L := by rfl

/-- Real cosine/sine quadrature identity for `Papers.«arxiv-2511.23047».rectLengthSpectrum`. -/
theorem rectLengthSpectrum_eq_cos_sq_add_sin_sq (a b : ℝ) (W : Finset ℕ) (L : ℝ) :
    rectLengthSpectrum a b W L =
      (∑ k ∈ W, rectSpectralFluctuation a b (dirichletVariationalEigenvalue (rectDomain a b) k) *
        Real.cos (L * Real.sqrt (dirichletVariationalEigenvalue (rectDomain a b) k))) ^ 2 +
      (-∑ k ∈ W, rectSpectralFluctuation a b (dirichletVariationalEigenvalue (rectDomain a b) k) *
        Real.sin (L * Real.sqrt (dirichletVariationalEigenvalue (rectDomain a b) k))) ^ 2 := by
  rw [rectLengthSpectrum_eq_weightedLengthSpectrum, weightedLengthSpectrum_eq_cos_sq_add_sin_sq]

/-- Nonnegativity $0 \le S_{a,b,W}(L)$ of the rectangular length spectrum. -/
theorem rectLengthSpectrum_nonneg (a b : ℝ) (W : Finset ℕ) (L : ℝ) :
    0 ≤ rectLengthSpectrum a b W L := by
  rw [rectLengthSpectrum_eq_weightedLengthSpectrum]
  exact weightedLengthSpectrum_nonneg W _ _ L

/-- Reflection symmetry $S_{a,b,W}(-L) = S_{a,b,W}(L)$ of the rectangular length spectrum. -/
@[simp, grind =]
theorem rectLengthSpectrum_neg (a b : ℝ) (W : Finset ℕ) (L : ℝ) :
    rectLengthSpectrum a b W (-L) = rectLengthSpectrum a b W L := by
  rw [rectLengthSpectrum_eq_weightedLengthSpectrum, weightedLengthSpectrum_neg,
    ← rectLengthSpectrum_eq_weightedLengthSpectrum]

/-- Evaluation of `Papers.«arxiv-2511.23047».rectLengthSpectrum` at $L = 0$. -/
@[simp, grind =]
theorem rectLengthSpectrum_zero (a b : ℝ) (W : Finset ℕ) :
    rectLengthSpectrum a b W 0 =
      (∑ k ∈ W,
        rectSpectralFluctuation a b (dirichletVariationalEigenvalue (rectDomain a b) k)) ^ 2 := by
  rw [rectLengthSpectrum_eq_weightedLengthSpectrum, weightedLengthSpectrum_zero]

/-- Uniform upper bound $S_{a,b,W}(L) \le \left(\sum_{k \in W} |F(\lambda_k)|\right)^2$ on
`Papers.«arxiv-2511.23047».rectLengthSpectrum` for all $L \in \mathbb{R}$. -/
theorem rectLengthSpectrum_le_sum_abs_sq (a b : ℝ) (W : Finset ℕ) (L : ℝ) :
    rectLengthSpectrum a b W L ≤
      (∑ k ∈ W,
        |rectSpectralFluctuation a b (dirichletVariationalEigenvalue (rectDomain a b) k)|) ^ 2 := by
  rw [rectLengthSpectrum_eq_weightedLengthSpectrum]
  exact weightedLengthSpectrum_le_sum_abs_sq W _ _ L

end SemiclassicalPhaseAndLengthSpectrum

end Papers.arxiv_2511_23047

end
