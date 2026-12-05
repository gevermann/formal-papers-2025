module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Airapetyan, "On the Method of Partial
   Fractions with Matrix Coefficients and Applications", arXiv:2507.09661,
   https://arxiv.org/abs/2507.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2507_09661.Defs
public import TauCeti.MeasureTheory.Integral.Exp.Decay

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Matrix Exponential and Unilateral Laplace Transform Evaluation

Formalization of Section 3 of Ruben Airapetyan, *On the Method of Partial Fractions with Matrix
Coefficients and Applications* (`arXiv:2507.09661`).

## Main declarations

- `Papers.arxiv_2507_09661.hasDerivAt_exp_smul_left`,
  `Papers.arxiv_2507_09661.hasDerivAt_exp_smul_right`:
  derivatives $\frac{d}{dt} e^{tA} = A e^{tA} = e^{tA} A$.
- `Papers.arxiv_2507_09661.hasDerivAt_exp_smul_mulVec`:
  derivative $\frac{d}{dt}(e^{tA} y_0) = A (e^{tA} y_0)$.
- `Papers.arxiv_2507_09661.eq_exp_smul_of_hasDerivAt`,
  `Papers.arxiv_2507_09661.eq_exp_smul_mulVec_of_hasDerivAt`:
  uniqueness of matrix and vector linear constant-coefficient initial value problems.
- `Papers.arxiv_2507_09661.laplace_exp`,
  `Papers.arxiv_2507_09661.laplace_pow_mul_exp`,
  `Papers.arxiv_2507_09661.laplace_exp_cos`,
  `Papers.arxiv_2507_09661.laplace_exp_sin`:
  unilateral Laplace transform identities on $(0, \infty)$ for partial-fraction kernels.
- `Papers.arxiv_2507_09661.realPFDDecomp_evalExp_eq_exp`:
  Section 3 real partial fraction evaluation $D.\mathrm{evalExp}(t) = e^{tA}$.

## Source correspondence

- `MatrixPFD3.tex` lines 267–296 (Section 3 general method).
-/

public section

namespace Papers.arxiv_2507_09661

open Matrix Polynomial MeasureTheory Set Filter
open scoped Topology

private lemma hasDerivAt_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (f' : ι → E) (t : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun u : ℝ ↦ ∑ i ∈ s, f i u) (∑ i ∈ s, f' i) t := by
  have h : (fun u : ℝ ↦ ∑ i ∈ s, f i u) = ∑ i ∈ s, f i := by ext u; simp
  rw [h]
  exact HasDerivAt.sum hf

section MatrixExponentialODE

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Left-multiplied derivative of the matrix exponential:
$\frac{d}{dt} e^{tA} = A e^{tA}$. -/
theorem hasDerivAt_exp_smul_left (A : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A)) (A * NormedSpace.exp (t • A)) t := by
  open scoped Matrix.Norms.Operator in
  exact hasDerivAt_exp_smul_const' A t

/-- Right-multiplied derivative of the matrix exponential:
$\frac{d}{dt} e^{tA} = e^{tA} A$. -/
theorem hasDerivAt_exp_smul_right (A : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A)) (NormedSpace.exp (t • A) * A) t := by
  open scoped Matrix.Norms.Operator in
  exact hasDerivAt_exp_smul_const A t

/-- Derivative of the fundamental trajectory $t \mapsto e^{tA} y_0$:
$\frac{d}{dt}(e^{tA} y_0) = A (e^{tA} y_0)$. -/
theorem hasDerivAt_exp_smul_mulVec (A : Matrix n n ℝ) (y₀ : n → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) *ᵥ y₀)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ y₀)) t := by
  rw [hasDerivAt_pi]
  intro i
  have hsum : (fun u : ℝ ↦ (NormedSpace.exp (u • A) *ᵥ y₀) i) =
      fun u : ℝ ↦ ∑ j : n, NormedSpace.exp (u • A) i j * y₀ j := by
    ext u; simp [mulVec, dotProduct]
  rw [hsum]
  have hentry : ∀ j : n,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) i j)
        ((A * NormedSpace.exp (t • A)) i j) t :=
    fun j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_exp_smul_left A t) i) j
  refine (hasDerivAt_finset_sum Finset.univ
    (fun j ↦ fun u : ℝ ↦ NormedSpace.exp (u • A) i j * y₀ j)
    (fun j ↦ (A * NormedSpace.exp (t • A)) i j * y₀ j) t
    (fun j _ ↦ (hentry j).mul_const (y₀ j))).congr_deriv ?_
  simp only [mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Uniqueness for the matrix linear initial value problem $\Phi(0) = I$, $\Phi'(t) = A \Phi(t)$:
necessarily $\Phi(t) = e^{tA}$ for all $t \in \mathbb{R}$. -/
theorem eq_exp_smul_of_hasDerivAt {A : Matrix n n ℝ} {Φ : ℝ → Matrix n n ℝ}
    (h0 : Φ 0 = 1) (hd : ∀ t : ℝ, HasDerivAt Φ (A * Φ t) t) (t : ℝ) :
    Φ t = NormedSpace.exp (t • A) := by
  open scoped Matrix.Norms.Operator in
  let g : ℝ → Matrix n n ℝ := fun s ↦ NormedSpace.exp ((t - s) • A) * Φ s
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • A))
        (-(NormedSpace.exp ((t - s) • A) * A)) s :=
      ((hasDerivAt_exp_smul_const A (t - s)).scomp s hsub).congr_deriv
        (by rw [neg_one_smul]; rfl)
    have hds : HasDerivAt Φ (A * Φ s) s :=
      hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
        hasDerivAt_pi.mp (hasDerivAt_pi.mp (hd s) i) j
    refine (hexp.mul hds).congr_deriv ?_
    simp [Matrix.mul_assoc, neg_add_cancel]
  have hconst : g t = g 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  simpa [g, h0] using hconst

/-- Uniqueness for the vector linear initial value problem $y(0) = y_0$, $y'(t) = A y(t)$:
necessarily $y(t) = e^{tA} y_0$ for all $t \in \mathbb{R}$. -/
theorem eq_exp_smul_mulVec_of_hasDerivAt {A : Matrix n n ℝ} {y₀ : n → ℝ} {y : ℝ → n → ℝ}
    (h0 : y 0 = y₀) (hd : ∀ t : ℝ, HasDerivAt y (A *ᵥ y t) t) (t : ℝ) :
    y t = NormedSpace.exp (t • A) *ᵥ y₀ := by
  let w : ℝ → n → ℝ := fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ y s
  have hw : ∀ s : ℝ, HasDerivAt w 0 s := by
    intro s
    rw [hasDerivAt_pi]
    intro i
    have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have hexp : ∀ j : n, HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • A) i j)
        (-((NormedSpace.exp ((t - s) • A) * A) i j)) s := by
      intro j
      have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) i j)
          ((NormedSpace.exp ((t - s) • A) * A) i j) (t - s) :=
        hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_exp_smul_right A (t - s)) i) j
      exact (h1.scomp s hsub).congr_deriv (by simp)
    have hsum : (fun u : ℝ ↦ w u i) =
        fun u : ℝ ↦ ∑ j : n, NormedSpace.exp ((t - u) • A) i j * y u j := by
      ext u; simp [w, mulVec, dotProduct]
    rw [hsum]
    refine (hasDerivAt_finset_sum Finset.univ
      (fun j ↦ fun u : ℝ ↦ NormedSpace.exp ((t - u) • A) i j * y u j)
      (fun j ↦ -((NormedSpace.exp ((t - s) • A) * A) i j) * y s j +
        NormedSpace.exp ((t - s) • A) i j * (A *ᵥ y s) j) s
      (fun j _ ↦ (hexp j).mul (hasDerivAt_pi.mp (hd s) j))).congr_deriv ?_
    simp only [Pi.zero_apply, mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
      mul_assoc, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    simp
  have hconst : w t = w 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hw s).differentiableAt) (fun s ↦ (hw s).deriv) t 0
  simpa [w, h0] using hconst

end MatrixExponentialODE

section UnilateralLaplace

/-- Unilateral Laplace transform of $e^{at}$ on $(0, \infty)$ for $s > a$:
$\int_0^\infty e^{-st} e^{at}\,dt = (s - a)^{-1}$. -/
theorem laplace_exp {a s : ℝ} (has : a < s) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * Real.exp (a * t) = (s - a)⁻¹ := by
  have hcongr : (fun t : ℝ ↦ Real.exp (-s * t) * Real.exp (a * t)) =
      fun t : ℝ ↦ t ^ 0 * Real.exp (-((s - a) * t)) := by
    ext t; rw [pow_zero, one_mul, ← Real.exp_add]; ring_nf
  rw [hcongr, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 (sub_pos.mpr has)]
  simp

/-- Unilateral Laplace transform of $\frac{t^m}{m!} e^{at}$ on $(0, \infty)$ for $s > a$:
$\int_0^\infty e^{-st} \frac{t^m}{m!} e^{at}\,dt = (s - a)^{-(m+1)}$. -/
theorem laplace_pow_mul_exp {a s : ℝ} (has : a < s) (m : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-s * t) * ((t ^ m / (Nat.factorial m : ℝ)) * Real.exp (a * t)) =
      ((s - a) ^ (m + 1))⁻¹ := by
  have hcongr :
      (fun t : ℝ ↦ Real.exp (-s * t) * ((t ^ m / (Nat.factorial m : ℝ)) * Real.exp (a * t))) =
      fun t : ℝ ↦ ((Nat.factorial m : ℝ))⁻¹ * (t ^ m * Real.exp (-((s - a) * t))) := by
    ext t
    have hexp : Real.exp (-s * t) * Real.exp (a * t) = Real.exp (-((s - a) * t)) := by
      rw [← Real.exp_add]; ring_nf
    calc Real.exp (-s * t) * ((t ^ m / (Nat.factorial m : ℝ)) * Real.exp (a * t))
        = (t ^ m / (Nat.factorial m : ℝ)) * (Real.exp (-s * t) * Real.exp (a * t)) := by ring
      _ = ((Nat.factorial m : ℝ))⁻¹ * (t ^ m * Real.exp (-((s - a) * t))) := by
          rw [hexp, div_eq_mul_inv]; ring
  rw [hcongr, MeasureTheory.integral_const_mul,
    TauCeti.integral_pow_mul_exp_neg_mul_Ioi m (sub_pos.mpr has)]
  have hfac : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hfac]

/-- Unilateral Laplace transform of $e^{-\alpha t} \cos(\beta t)$ on $(0, \infty)$ for
$s > -\alpha$: $\int_0^\infty e^{-st} e^{-\alpha t} \cos(\beta t)\,dt =
\frac{s + \alpha}{(s + \alpha)^2 + \beta^2}$. -/
theorem laplace_exp_cos {α β s : ℝ} (hs : -α < s) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * (Real.exp (-α * t) * Real.cos (β * t)) =
      (s + α) / ((s + α) ^ 2 + β ^ 2) := by
  let z : ℂ := ⟨-(s + α), β⟩
  have hz : z.re < 0 := by simp [z]; linarith
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (z * (t : ℂ))) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_complex_Ioi hz 0
  have hre : (fun t : ℝ ↦ Real.exp (-s * t) * (Real.exp (-α * t) * Real.cos (β * t))) =
      fun t : ℝ ↦ RCLike.re (Complex.exp (z * (t : ℂ))) := by
    ext t
    have hzt : z * (t : ℂ) = ((-(s + α) * t : ℝ) : ℂ) + ((β * t : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [z]
    rw [hzt, Complex.exp_add_mul_I, RCLike.re_to_complex]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, zero_mul, add_zero]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hsa : 0 < s + α := by linarith
  have hden : (s + α) ^ 2 + β ^ 2 ≠ 0 := by positivity
  simp_rw [hre]
  rw [integral_re hint.integrable, integral_exp_mul_complex_Ioi hz 0, RCLike.re_to_complex]
  simp only [z, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.div_re,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.normSq_mk]
  field_simp [hden]; ring

/-- Unilateral Laplace transform of $e^{-\alpha t} \sin(\beta t)$ on $(0, \infty)$ for
$s > -\alpha$:
$\int_0^\infty e^{-st} e^{-\alpha t} \sin(\beta t)\,dt = \frac{\beta}{(s + \alpha)^2 + \beta^2}$. -/
theorem laplace_exp_sin {α β s : ℝ} (hs : -α < s) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * (Real.exp (-α * t) * Real.sin (β * t)) =
      β / ((s + α) ^ 2 + β ^ 2) := by
  let z : ℂ := ⟨-(s + α), β⟩
  have hz : z.re < 0 := by simp [z]; linarith
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (z * (t : ℂ))) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_complex_Ioi hz 0
  have him : (fun t : ℝ ↦ Real.exp (-s * t) * (Real.exp (-α * t) * Real.sin (β * t))) =
      fun t : ℝ ↦ RCLike.im (Complex.exp (z * (t : ℂ))) := by
    ext t
    have hzt : z * (t : ℂ) = ((-(s + α) * t : ℝ) : ℂ) + ((β * t : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [z]
    rw [hzt, Complex.exp_add_mul_I, RCLike.im_to_complex]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, zero_mul]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hsa : 0 < s + α := by linarith
  have hden : (s + α) ^ 2 + β ^ 2 ≠ 0 := by positivity
  simp_rw [him]
  rw [integral_im hint.integrable, integral_exp_mul_complex_Ioi hz 0, RCLike.im_to_complex]
  simp only [z, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.div_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.normSq_mk]
  field_simp [hden]; ring

end UnilateralLaplace

section RealPFDEvaluation

variable {n : Type*} [Fintype n] [DecidableEq n]

private noncomputable def linDefect {A : Matrix n n ℝ} {kL kQ : ℕ}
    (D : RealPFDDecomp A kL kQ) (p : Fin kL) (m : Fin (D.mult p)) : Matrix n n ℝ :=
  if hm : m.1 + 1 < D.mult p then
    D.linCoeff p ⟨m.1 + 1, hm⟩ + (D.pole p • (1 : Matrix n n ℝ) - A) * D.linCoeff p m
  else
    (D.pole p • (1 : Matrix n n ℝ) - A) * D.linCoeff p m

private noncomputable def quadCosDefect {A : Matrix n n ℝ} {kL kQ : ℕ}
    (D : RealPFDDecomp A kL kQ) (q : Fin kQ) : Matrix n n ℝ :=
  D.beta q • D.quadSinCoeff q - (A + D.alpha q • (1 : Matrix n n ℝ)) * D.quadCosCoeff q

private noncomputable def quadSinDefect {A : Matrix n n ℝ} {kL kQ : ℕ}
    (D : RealPFDDecomp A kL kQ) (q : Fin kQ) : Matrix n n ℝ :=
  -(D.beta q • D.quadCosCoeff q) - (A + D.alpha q • (1 : Matrix n n ℝ)) * D.quadSinCoeff q

private noncomputable def defectRHS {A : Matrix n n ℝ} {kL kQ : ℕ}
    (D : RealPFDDecomp A kL kQ) (t : ℝ) : Matrix n n ℝ :=
  (∑ p : Fin kL, ∑ m : Fin (D.mult p),
    ((t ^ m.1 / (Nat.factorial m.1 : ℝ)) * Real.exp (D.pole p * t)) • linDefect D p m) +
  ∑ q : Fin kQ,
    ((Real.exp (-D.alpha q * t) * Real.cos (D.beta q * t)) • quadCosDefect D q +
     (Real.exp (-D.alpha q * t) * Real.sin (D.beta q * t)) • quadSinDefect D q)

private lemma hasDerivAt_pow_factorial_mul_exp (a : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (u ^ m / (Nat.factorial m : ℝ)) * Real.exp (a * u))
      ((if m = 0 then 0 else (t ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)) * Real.exp (a * t)) +
       a * ((t ^ m / (Nat.factorial m : ℝ)) * Real.exp (a * t))) t := by
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (a * u)) (a * Real.exp (a * t)) t := by
    have h0 : HasDerivAt (fun u : ℝ ↦ a * u) a t := by simpa using (hasDerivAt_id t).const_mul a
    simpa [mul_comm] using h0.exp
  cases m with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, ↓reduceIte, zero_add]
    exact hexp
  | succ k =>
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
        (t ^ k / (Nat.factorial k : ℝ)) t := by
      convert (hasDerivAt_pow (k + 1) t).div_const (Nat.factorial (k + 1) : ℝ) using 1
      have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      field_simp [hfac, hk1]
    convert hpow.mul hexp using 1
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; ring

private lemma hasDerivAt_exp_cos (α β t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-α * u) * Real.cos (β * u))
      (-α * (Real.exp (-α * t) * Real.cos (β * t)) -
       β * (Real.exp (-α * t) * Real.sin (β * t))) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-α * u)) (-α * Real.exp (-α * t)) t := by
    have h0 : HasDerivAt (fun u : ℝ ↦ -α * u) (-α) t := by
      simpa using (hasDerivAt_id t).const_mul (-α)
    simpa [mul_comm] using h0.exp
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.cos (β * u)) (-β * Real.sin (β * t)) t := by
    have h0 : HasDerivAt (fun u : ℝ ↦ β * u) β t := by simpa using (hasDerivAt_id t).const_mul β
    convert h0.cos using 1; ring
  convert h1.mul h2 using 1; ring

private lemma hasDerivAt_exp_sin (α β t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-α * u) * Real.sin (β * u))
      (-α * (Real.exp (-α * t) * Real.sin (β * t)) +
       β * (Real.exp (-α * t) * Real.cos (β * t))) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-α * u)) (-α * Real.exp (-α * t)) t := by
    have h0 : HasDerivAt (fun u : ℝ ↦ -α * u) (-α) t := by
      simpa using (hasDerivAt_id t).const_mul (-α)
    simpa [mul_comm] using h0.exp
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.sin (β * u)) (β * Real.cos (β * t)) t := by
    have h0 : HasDerivAt (fun u : ℝ ↦ β * u) β t := by simpa using (hasDerivAt_id t).const_mul β
    convert h0.sin using 1; ring
  convert h1.mul h2 using 1; ring

private lemma hasDerivAt_evalExp_defect {A : Matrix n n ℝ} {kL kQ : ℕ}
    (D : RealPFDDecomp A kL kQ) (t : ℝ) :
    HasDerivAt D.evalExp (A * D.evalExp t + defectRHS D t) t := by
  suffices h : open scoped Matrix.Norms.Operator in
      HasDerivAt D.evalExp (A * D.evalExp t + defectRHS D t) t by
    open scoped Matrix.Norms.Operator in
    exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
      hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j
  open scoped Matrix.Norms.Operator in
  have hlin : ∀ p : Fin kL, HasDerivAt
      (fun u : ℝ ↦ ∑ m : Fin (D.mult p),
        ((u ^ m.1 / (Nat.factorial m.1 : ℝ)) * Real.exp (D.pole p * u)) • D.linCoeff p m)
      (A * (∑ m : Fin (D.mult p),
        ((t ^ m.1 / (Nat.factorial m.1 : ℝ)) * Real.exp (D.pole p * t)) • D.linCoeff p m) +
       ∑ m : Fin (D.mult p),
        ((t ^ m.1 / (Nat.factorial m.1 : ℝ)) * Real.exp (D.pole p * t)) • linDefect D p m) t := by
    intro p
    have hentry : ∀ i j : n,
        (∑ m : Fin (D.mult p),
          ((if m.1 = 0 then 0
            else (t ^ (m.1 - 1) / (Nat.factorial (m.1 - 1) : ℝ)) * Real.exp (D.pole p * t)) +
           D.pole p * ((t ^ m.1 / (Nat.factorial m.1 : ℝ)) * Real.exp (D.pole p * t))) •
          D.linCoeff p m) i j =
        (A * (∑ m : Fin (D.mult p),
          ((t ^ m.1 / (Nat.factorial m.1 : ℝ)) * Real.exp (D.pole p * t)) • D.linCoeff p m) +
         ∑ m : Fin (D.mult p),
          ((t ^ m.1 / (Nat.factorial m.1 : ℝ)) * Real.exp (D.pole p * t)) •
            linDefect D p m) i j := by
      intro i j
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_sum, Matrix.mul_smul, linDefect]
      have hsplit : ∀ m : Fin (D.mult p),
          ((if m.1 = 0 then 0
            else (t ^ (m.1 - 1) / (Nat.factorial (m.1 - 1) : ℝ)) * Real.exp (D.pole p * t)) +
           D.pole p * ((t ^ m.1 / (Nat.factorial m.1 : ℝ)) * Real.exp (D.pole p * t))) *
          D.linCoeff p m i j =
          (if m.1 = 0 then 0
            else ((t ^ (m.1 - 1) / (Nat.factorial (m.1 - 1) : ℝ)) * Real.exp (D.pole p * t)) *
              D.linCoeff p m i j) +
          ((t ^ m.1 / (Nat.factorial m.1 : ℝ)) * Real.exp (D.pole p * t)) *
            (D.pole p * D.linCoeff p m i j) := by
        intro m; split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hshift :
          (∑ m : Fin (D.mult p), if m.1 = 0 then (0 : ℝ)
            else ((t ^ (m.1 - 1) / (Nat.factorial (m.1 - 1) : ℝ)) * Real.exp (D.pole p * t)) *
              D.linCoeff p m i j) =
          ∑ m : Fin (D.mult p), if hm : m.1 + 1 < D.mult p then
            ((t ^ m.1 / (Nat.factorial m.1 : ℝ)) * Real.exp (D.pole p * t)) *
              D.linCoeff p ⟨m.1 + 1, hm⟩ i j else 0 := by
        let g : ℕ → ℝ := fun k ↦ if k = 0 then (0 : ℝ)
          else ((t ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)) * Real.exp (D.pole p * t)) *
            (if hk : k < D.mult p then D.linCoeff p ⟨k, hk⟩ i j else 0)
        let h : ℕ → ℝ := fun k ↦ if hm : k + 1 < D.mult p then
          ((t ^ k / (Nat.factorial k : ℝ)) * Real.exp (D.pole p * t)) *
            D.linCoeff p ⟨k + 1, hm⟩ i j else 0
        have hg_eq : (∑ m : Fin (D.mult p), if m.1 = 0 then (0 : ℝ)
            else ((t ^ (m.1 - 1) / (Nat.factorial (m.1 - 1) : ℝ)) * Real.exp (D.pole p * t)) *
              D.linCoeff p m i j) = ∑ m : Fin (D.mult p), g m.1 :=
          Finset.sum_congr rfl fun m _ ↦ by simp [g, m.2]
        have hh_eq : (∑ m : Fin (D.mult p), if hm : m.1 + 1 < D.mult p then
            ((t ^ m.1 / (Nat.factorial m.1 : ℝ)) * Real.exp (D.pole p * t)) *
              D.linCoeff p ⟨m.1 + 1, hm⟩ i j else 0) = ∑ m : Fin (D.mult p), h m.1 := rfl
        rw [hg_eq, hh_eq, Fin.sum_univ_eq_sum_range g (D.mult p),
          Fin.sum_univ_eq_sum_range h (D.mult p)]
        rcases hr : D.mult p with _ | r
        · simp
        · rw [Finset.sum_range_succ', Finset.sum_range_succ]
          simp only [g, h, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, hr,
            lt_self_iff_false, ↓reduceDIte, add_zero]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk' : k + 1 < r + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hk)
          simp [hk']
      rw [hshift, add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m.1 + 1 < D.mult p
      · simp only [hm, ↓reduceDIte, sub_mul, smul_mul_assoc, one_mul,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      · simp only [hm, ↓reduceDIte, sub_mul, smul_mul_assoc, one_mul,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
    refine (hasDerivAt_finset_sum Finset.univ _ _ t fun (m : Fin (D.mult p)) _ ↦
      (hasDerivAt_pow_factorial_mul_exp (D.pole p) m.1 t).smul_const
        (D.linCoeff p m)).congr_deriv (Matrix.ext fun i j ↦ hentry i j)
  have hquad : ∀ q : Fin kQ, HasDerivAt
      (fun u : ℝ ↦
        (Real.exp (-D.alpha q * u) * Real.cos (D.beta q * u)) • D.quadCosCoeff q +
        (Real.exp (-D.alpha q * u) * Real.sin (D.beta q * u)) • D.quadSinCoeff q)
      (A * ((Real.exp (-D.alpha q * t) * Real.cos (D.beta q * t)) • D.quadCosCoeff q +
            (Real.exp (-D.alpha q * t) * Real.sin (D.beta q * t)) • D.quadSinCoeff q) +
       ((Real.exp (-D.alpha q * t) * Real.cos (D.beta q * t)) • quadCosDefect D q +
        (Real.exp (-D.alpha q * t) * Real.sin (D.beta q * t)) • quadSinDefect D q)) t := by
    intro q
    have hd1 := (hasDerivAt_exp_cos (D.alpha q) (D.beta q) t).smul_const (D.quadCosCoeff q)
    have hd2 := (hasDerivAt_exp_sin (D.alpha q) (D.beta q) t).smul_const (D.quadSinCoeff q)
    refine (hd1.add hd2).congr_deriv (Matrix.ext fun i j ↦ ?_)
    simp only [Matrix.mul_add, Matrix.mul_smul, quadCosDefect, quadSinDefect, add_mul,
      smul_mul_assoc, one_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  refine ((hasDerivAt_finset_sum Finset.univ _ _ t fun p _ ↦ hlin p).add
    (hasDerivAt_finset_sum Finset.univ _ _ t fun q _ ↦ hquad q)).congr_deriv ?_
  rw [RealPFDDecomp.evalExp_def, defectRHS]
  simp only [Finset.sum_add_distrib, Matrix.mul_add, Matrix.mul_sum]
  abel

private lemma resolventMatrix_mul_inv (A : Matrix n n ℝ) :
    resolventMatrix A * (resolventMatrix A)⁻¹ = 1 := by
  let f : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
  let M : Matrix n n ℝ[X] := (Polynomial.X : ℝ[X]) • (1 : Matrix n n ℝ[X]) - A.map Polynomial.C
  have hmap : resolventMatrix A = f.mapMatrix M := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [resolventMatrix_def, M, f, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    · simp [resolventMatrix_def, M, f, hij, RatFunc.algebraMap_C]
  have hdet_poly : M.det = A.charpoly := by
    simp only [M, Matrix.charpoly]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  have hdet : IsUnit (resolventMatrix A).det := by
    rw [hmap, ← RingHom.map_det, hdet_poly, isUnit_iff_ne_zero]
    intro hzero
    exact A.charpoly_monic.ne_zero ((RatFunc.algebraMap_injective ℝ) (by simpa [f] using hzero))
  exact Matrix.mul_nonsing_inv (resolventMatrix A) hdet

private lemma resolventMatrix_mul_map_C (A B : Matrix n n ℝ) :
    resolventMatrix A * B.map RatFunc.C =
      (RatFunc.X : RatFunc ℝ) • B.map RatFunc.C - (A * B).map RatFunc.C := by
  rw [resolventMatrix_def, sub_mul, smul_mul_assoc, one_mul, ← Matrix.map_mul]

private lemma ratFunc_clear_denom {K : Type*} [Field K] {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (P Q : ι → K[X]) (hQ : ∀ i ∈ S, Q i ≠ 0)
    (hsum : ∑ i ∈ S, algebraMap K[X] (RatFunc K) (P i) / algebraMap K[X] (RatFunc K) (Q i) = 0) :
    ∑ i ∈ S, P i * ∏ j ∈ S.erase i, Q j = 0 := by
  have hmul := congr_arg (fun r : RatFunc K ↦ algebraMap K[X] (RatFunc K) (∏ j ∈ S, Q j) * r) hsum
  rw [mul_zero, Finset.mul_sum] at hmul
  have hrat :
      (∑ i ∈ S, algebraMap K[X] (RatFunc K) (∏ j ∈ S, Q j) *
        (algebraMap K[X] (RatFunc K) (P i) / algebraMap K[X] (RatFunc K) (Q i))) =
      algebraMap K[X] (RatFunc K) (∑ i ∈ S, P i * ∏ j ∈ S.erase i, Q j) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsplit : (∏ j ∈ S, Q j) = Q i * ∏ j ∈ S.erase i, Q j :=
      (Finset.mul_prod_erase S Q hi).symm
    have hQi : algebraMap K[X] (RatFunc K) (Q i) ≠ 0 :=
      fun h0 ↦ hQ i hi ((RatFunc.algebraMap_injective K) (by simpa using h0))
    rw [hsplit, map_mul, div_eq_mul_inv]
    calc (algebraMap K[X] (RatFunc K) (Q i) * algebraMap K[X] (RatFunc K) (∏ j ∈ S.erase i, Q j)) *
          (algebraMap K[X] (RatFunc K) (P i) * (algebraMap K[X] (RatFunc K) (Q i))⁻¹)
        = (algebraMap K[X] (RatFunc K) (Q i) * (algebraMap K[X] (RatFunc K) (Q i))⁻¹) *
            (algebraMap K[X] (RatFunc K) (P i) *
              algebraMap K[X] (RatFunc K) (∏ j ∈ S.erase i, Q j)) := by ring
      _ = algebraMap K[X] (RatFunc K) (P i * ∏ j ∈ S.erase i, Q j) := by
          rw [mul_inv_cancel₀ hQi, one_mul, map_mul]
  rw [hrat] at hmul
  exact (RatFunc.algebraMap_injective K) (by simpa using hmul)

private lemma fin_sum_shift (r : ℕ) (f : ℕ → RatFunc ℝ) :
    (∑ m : Fin r, f m.1) =
      (∑ m : Fin r, if m.1 = 0 then f 0 else 0) +
      ∑ m : Fin r, if m.1 + 1 < r then f (m.1 + 1) else 0 := by
  cases r with
  | zero => simp
  | succ k =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp

private lemma resolvent_defect_ratFunc {A : Matrix n n ℝ} {kL kQ : ℕ}
    (D : RealPFDDecomp A kL kQ) (i j : n) :
    RatFunc.C ((if i = j then (1 : ℝ) else 0) - D.evalExp 0 i j) =
      (∑ p : Fin kL, ∑ m : Fin (D.mult p),
        (((RatFunc.X - RatFunc.C (D.pole p)) ^ (m.1 + 1))⁻¹ : RatFunc ℝ) *
          RatFunc.C (linDefect D p m i j)) +
      ∑ q : Fin kQ,
        ((((RatFunc.X + RatFunc.C (D.alpha q)) /
            ((RatFunc.X + RatFunc.C (D.alpha q)) ^ 2 + RatFunc.C (D.beta q ^ 2))) : RatFunc ℝ) *
          RatFunc.C (quadCosDefect D q i j) +
         ((RatFunc.C (D.beta q) /
            ((RatFunc.X + RatFunc.C (D.alpha q)) ^ 2 + RatFunc.C (D.beta q ^ 2))) : RatFunc ℝ) *
          RatFunc.C (quadSinDefect D q i j)) := by
  have hmat := congr_arg (fun M : Matrix n n (RatFunc ℝ) ↦ M i j) (resolventMatrix_mul_inv A)
  rw [D.resolvent_eq] at hmat
  simp only [Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hmat
  have hlin_id : ∀ p : Fin kL,
      (∑ m : Fin (D.mult p),
        (((RatFunc.X - RatFunc.C (D.pole p)) ^ (m.1 + 1))⁻¹ : RatFunc ℝ) *
          (resolventMatrix A * (D.linCoeff p m).map RatFunc.C) i j) =
      (∑ m : Fin (D.mult p),
        if m.1 = 0 then RatFunc.C (D.linCoeff p m i j) else 0) +
      ∑ m : Fin (D.mult p),
        (((RatFunc.X - RatFunc.C (D.pole p)) ^ (m.1 + 1))⁻¹ : RatFunc ℝ) *
          RatFunc.C (linDefect D p m i j) := by
    intro p
    have hne : (RatFunc.X - RatFunc.C (D.pole p) : RatFunc ℝ) ≠ 0 := by
      intro h0
      exact Polynomial.X_sub_C_ne_zero (D.pole p) ((RatFunc.algebraMap_injective ℝ)
        (by simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h0))
    have hsplit : ∀ m : Fin (D.mult p),
        (((RatFunc.X - RatFunc.C (D.pole p)) ^ (m.1 + 1))⁻¹ : RatFunc ℝ) *
          (resolventMatrix A * (D.linCoeff p m).map RatFunc.C) i j =
        (((RatFunc.X - RatFunc.C (D.pole p)) ^ m.1)⁻¹ : RatFunc ℝ) *
          RatFunc.C (D.linCoeff p m i j) +
        (((RatFunc.X - RatFunc.C (D.pole p)) ^ (m.1 + 1))⁻¹ : RatFunc ℝ) *
          RatFunc.C (((D.pole p • (1 : Matrix n n ℝ) - A) * D.linCoeff p m) i j) := by
      intro m
      have hmat_ij : ((D.pole p • (1 : Matrix n n ℝ) - A) * D.linCoeff p m) i j =
          D.pole p * D.linCoeff p m i j - (A * D.linCoeff p m) i j := by
        simp [sub_mul, one_mul]
      have hres : (resolventMatrix A * (D.linCoeff p m).map RatFunc.C) i j =
          (RatFunc.X - RatFunc.C (D.pole p)) * RatFunc.C (D.linCoeff p m i j) +
          RatFunc.C (((D.pole p • (1 : Matrix n n ℝ) - A) * D.linCoeff p m) i j) := by
        rw [hmat_ij]
        simp only [resolventMatrix_mul_map_C, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.map_apply, smul_eq_mul, map_sub, map_mul]
        ring
      rw [hres, mul_add]
      calc (((RatFunc.X - RatFunc.C (D.pole p)) ^ (m.1 + 1))⁻¹) *
            ((RatFunc.X - RatFunc.C (D.pole p)) * RatFunc.C (D.linCoeff p m i j)) +
          (((RatFunc.X - RatFunc.C (D.pole p)) ^ (m.1 + 1))⁻¹) *
            RatFunc.C (((D.pole p • (1 : Matrix n n ℝ) - A) * D.linCoeff p m) i j)
          = ((RatFunc.X - RatFunc.C (D.pole p)) ^ m.1)⁻¹ *
              ((RatFunc.X - RatFunc.C (D.pole p))⁻¹ * (RatFunc.X - RatFunc.C (D.pole p))) *
              RatFunc.C (D.linCoeff p m i j) +
            ((RatFunc.X - RatFunc.C (D.pole p)) ^ (m.1 + 1))⁻¹ *
              RatFunc.C (((D.pole p • (1 : Matrix n n ℝ) - A) * D.linCoeff p m) i j) := by
            rw [pow_succ, mul_inv]; ring
        _ = ((RatFunc.X - RatFunc.C (D.pole p)) ^ m.1)⁻¹ * RatFunc.C (D.linCoeff p m i j) +
            ((RatFunc.X - RatFunc.C (D.pole p)) ^ (m.1 + 1))⁻¹ *
              RatFunc.C (((D.pole p • (1 : Matrix n n ℝ) - A) * D.linCoeff p m) i j) := by
            rw [inv_mul_cancel₀ hne, mul_one]
    simp_rw [hsplit, Finset.sum_add_distrib]
    let f : ℕ → RatFunc ℝ := fun k ↦
      if hk : k < D.mult p then
        (((RatFunc.X - RatFunc.C (D.pole p)) ^ k)⁻¹ : RatFunc ℝ) *
          RatFunc.C (D.linCoeff p ⟨k, hk⟩ i j)
      else 0
    have hshift :
        (∑ m : Fin (D.mult p),
          (((RatFunc.X - RatFunc.C (D.pole p)) ^ m.1)⁻¹ : RatFunc ℝ) *
            RatFunc.C (D.linCoeff p m i j)) =
        (∑ m : Fin (D.mult p), if m.1 = 0 then RatFunc.C (D.linCoeff p m i j) else 0) +
        ∑ m : Fin (D.mult p),
          if hm : m.1 + 1 < D.mult p then
            (((RatFunc.X - RatFunc.C (D.pole p)) ^ (m.1 + 1))⁻¹ : RatFunc ℝ) *
              RatFunc.C (D.linCoeff p ⟨m.1 + 1, hm⟩ i j)
          else 0 := by
      have hf_eq : (∑ m : Fin (D.mult p),
          (((RatFunc.X - RatFunc.C (D.pole p)) ^ m.1)⁻¹ : RatFunc ℝ) *
            RatFunc.C (D.linCoeff p m i j)) = ∑ m : Fin (D.mult p), f m.1 :=
        Finset.sum_congr rfl fun m _ ↦ by simp [f, m.2]
      rw [hf_eq, fin_sum_shift (D.mult p) f]
      congr 1
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hm0 : m.1 = 0
        · have h0 : 0 < D.mult p := hm0 ▸ m.2
          have hfin : (⟨0, h0⟩ : Fin (D.mult p)) = m := Fin.ext hm0.symm
          simp [f, hm0, h0, hfin]
        · simp [hm0]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hm1 : m.1 + 1 < D.mult p
        · simp [f, hm1]
        · simp [hm1]
    rw [hshift, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m.1 + 1 < D.mult p
    · simp only [linDefect, hm, ↓reduceDIte, Matrix.add_apply, map_add]; ring
    · simp only [linDefect, hm, ↓reduceDIte, zero_add]
  have hquad_id : ∀ q : Fin kQ,
      ((((RatFunc.X + RatFunc.C (D.alpha q)) /
          ((RatFunc.X + RatFunc.C (D.alpha q)) ^ 2 + RatFunc.C (D.beta q ^ 2))) : RatFunc ℝ) *
        (resolventMatrix A * (D.quadCosCoeff q).map RatFunc.C) i j +
       ((RatFunc.C (D.beta q) /
          ((RatFunc.X + RatFunc.C (D.alpha q)) ^ 2 + RatFunc.C (D.beta q ^ 2))) : RatFunc ℝ) *
        (resolventMatrix A * (D.quadSinCoeff q).map RatFunc.C) i j) =
      RatFunc.C (D.quadCosCoeff q i j) +
      ((((RatFunc.X + RatFunc.C (D.alpha q)) /
          ((RatFunc.X + RatFunc.C (D.alpha q)) ^ 2 + RatFunc.C (D.beta q ^ 2))) : RatFunc ℝ) *
        RatFunc.C (quadCosDefect D q i j) +
       ((RatFunc.C (D.beta q) /
          ((RatFunc.X + RatFunc.C (D.alpha q)) ^ 2 + RatFunc.C (D.beta q ^ 2))) : RatFunc ℝ) *
        RatFunc.C (quadSinDefect D q i j)) := by
    intro q
    have hden :
        ((RatFunc.X + RatFunc.C (D.alpha q)) ^ 2 + RatFunc.C (D.beta q ^ 2) : RatFunc ℝ) ≠ 0 := by
      intro h0
      have h0' : algebraMap ℝ[X] (RatFunc ℝ)
          ((X + C (D.alpha q)) ^ 2 + C (D.beta q ^ 2)) = 0 := by
        simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h0
      have hp0 := (RatFunc.algebraMap_injective ℝ) (h0'.trans (map_zero _).symm)
      have hev := congr_arg (Polynomial.eval 0) hp0
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_zero, zero_add] at hev
      have hpos : 0 < D.alpha q ^ 2 + D.beta q ^ 2 := by have := D.beta_ne_zero q; positivity
      linarith
    have hres : ∀ B : Matrix n n ℝ,
        (resolventMatrix A * B.map RatFunc.C) i j =
        (RatFunc.X + RatFunc.C (D.alpha q)) * RatFunc.C (B i j) -
        RatFunc.C (((A + D.alpha q • (1 : Matrix n n ℝ)) * B) i j) := by
      intro B
      have hmat_ij : ((A + D.alpha q • (1 : Matrix n n ℝ)) * B) i j =
          (A * B) i j + D.alpha q * B i j := by
        simp [add_mul, one_mul]
      rw [hmat_ij]
      simp only [resolventMatrix_mul_map_C, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul, map_add, map_mul]
      ring
    rw [hres (D.quadCosCoeff q), hres (D.quadSinCoeff q)]
    simp only [map_pow] at hden
    simp only [quadCosDefect, quadSinDefect, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, map_sub, map_neg, map_mul, map_pow]
    field_simp [hden]; ring
  simp_rw [hlin_id, hquad_id, Finset.sum_add_distrib] at hmat
  have hev0 : D.evalExp 0 i j =
      (∑ p : Fin kL, ∑ m : Fin (D.mult p), if m.1 = 0 then D.linCoeff p m i j else 0) +
      ∑ q : Fin kQ, D.quadCosCoeff q i j := by
    simp only [RealPFDDecomp.evalExp_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one, one_mul,
      zero_mul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rcases m with ⟨_ | k, hm⟩ <;> simp
  have h1 : (if i = j then (1 : RatFunc ℝ) else 0) =
      RatFunc.C (if i = j then (1 : ℝ) else 0) := by split_ifs <;> simp
  have hsum_ite : ∀ p : Fin kL,
      (∑ m : Fin (D.mult p), if m.1 = 0 then RatFunc.C (D.linCoeff p m i j) else 0) =
      RatFunc.C (∑ m : Fin (D.mult p), if m.1 = 0 then D.linCoeff p m i j else 0) := by
    intro p; rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> simp
  rw [h1] at hmat
  simp only [hev0, map_sub, map_add]
  rw [map_sum]
  simp_rw [← hsum_ite]
  rw [map_sum]
  simp only [Finset.sum_add_distrib] at hmat ⊢
  linear_combination -hmat

private noncomputable def defectNumPoly {A : Matrix n n ℝ} {kL kQ : ℕ}
    (D : RealPFDDecomp A kL kQ) (i j : n) :
    (Σ p : Fin kL, Fin (D.mult p)) ⊕ Fin kQ → ℝ[X]
  | .inl ⟨p, m⟩ => C (linDefect D p m i j)
  | .inr q => (X + C (D.alpha q)) * C (quadCosDefect D q i j) +
      C (D.beta q) * C (quadSinDefect D q i j)

private noncomputable def defectDenPoly {A : Matrix n n ℝ} {kL kQ : ℕ}
    (D : RealPFDDecomp A kL kQ) :
    (Σ p : Fin kL, Fin (D.mult p)) ⊕ Fin kQ → ℝ[X]
  | .inl ⟨p, m⟩ => (X - C (D.pole p)) ^ (m.1 + 1)
  | .inr q => (X + C (D.alpha q)) ^ 2 + C (D.beta q ^ 2)

private lemma defectDenPoly_monic {A : Matrix n n ℝ} {kL kQ : ℕ}
    (D : RealPFDDecomp A kL kQ) (idx : (Σ p : Fin kL, Fin (D.mult p)) ⊕ Fin kQ) :
    (defectDenPoly D idx).Monic := by
  rcases idx with ⟨p, m⟩ | q
  · exact (Polynomial.monic_X_sub_C (D.pole p)).pow _
  · have hdeg : (C (D.beta q ^ 2) : ℝ[X]).degree < ((X + C (D.alpha q)) ^ 2 : ℝ[X]).degree := by
      rw [Polynomial.degree_pow, Polynomial.degree_X_add_C]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
    exact ((Polynomial.monic_X_add_C _).pow 2).add_of_left hdeg

private lemma defectDenPoly_natDegree_pos {A : Matrix n n ℝ} {kL kQ : ℕ}
    (D : RealPFDDecomp A kL kQ) (idx : (Σ p : Fin kL, Fin (D.mult p)) ⊕ Fin kQ) :
    1 ≤ (defectDenPoly D idx).natDegree := by
  rcases idx with ⟨p, m⟩ | q
  · simp [defectDenPoly, (Polynomial.monic_X_sub_C (D.pole p)).natDegree_pow]
  · have hdeg : (C (D.beta q ^ 2) : ℝ[X]).degree < ((X + C (D.alpha q)) ^ 2 : ℝ[X]).degree := by
      rw [Polynomial.degree_pow, Polynomial.degree_X_add_C]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
    simp only [defectDenPoly]
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg]
    simp

private lemma defectNumPoly_natDegree_lt {A : Matrix n n ℝ} {kL kQ : ℕ}
    (D : RealPFDDecomp A kL kQ) (i j : n)
    (idx : (Σ p : Fin kL, Fin (D.mult p)) ⊕ Fin kQ) :
    (defectNumPoly D i j idx).natDegree < (defectDenPoly D idx).natDegree := by
  rcases idx with ⟨p, m⟩ | q
  · calc (defectNumPoly D i j (.inl ⟨p, m⟩)).natDegree = 0 := Polynomial.natDegree_C _
      _ < 1 := Nat.zero_lt_one
      _ ≤ (defectDenPoly D (.inl ⟨p, m⟩)).natDegree := defectDenPoly_natDegree_pos D _
  · have hdeg : (C (D.beta q ^ 2) : ℝ[X]).degree < ((X + C (D.alpha q)) ^ 2 : ℝ[X]).degree := by
      rw [Polynomial.degree_pow, Polynomial.degree_X_add_C]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
    have hdegQ : (defectDenPoly D (.inr q)).natDegree = 2 := by
      simp only [defectDenPoly]
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg]
      simp
    rw [hdegQ]
    have hd1 : ((X + C (D.alpha q)) * C (quadCosDefect D q i j)).natDegree ≤ 1 := by
      calc ((X + C (D.alpha q)) * C (quadCosDefect D q i j)).natDegree
          ≤ (X + C (D.alpha q)).natDegree + (C (quadCosDefect D q i j)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 + 0 := by simp
    have hd2 : (C (D.beta q) * C (quadSinDefect D q i j)).natDegree ≤ 1 := by
      rw [← map_mul, Polynomial.natDegree_C]; exact Nat.zero_le 1
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt_iff.mpr ⟨by omega, by omega⟩)

private lemma defect_ratFunc_sum {A : Matrix n n ℝ} {kL kQ : ℕ}
    (D : RealPFDDecomp A kL kQ) (i j : n) :
    (∑ idx ∈ (Finset.univ : Finset ((Σ p : Fin kL, Fin (D.mult p)) ⊕ Fin kQ)),
      algebraMap ℝ[X] (RatFunc ℝ) (defectNumPoly D i j idx) /
        algebraMap ℝ[X] (RatFunc ℝ) (defectDenPoly D idx)) =
    RatFunc.C ((if i = j then (1 : ℝ) else 0) - D.evalExp 0 i j) := by
  refine Eq.trans ?_ (resolvent_defect_ratFunc D i j).symm
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp [defectNumPoly, defectDenPoly, div_eq_mul_inv, mul_comm,
      RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [defectNumPoly, defectDenPoly, div_eq_mul_inv, add_mul, mul_comm,
      map_add, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    ring

private lemma evalExp_zero_eq_one {A : Matrix n n ℝ} {kL kQ : ℕ}
    (D : RealPFDDecomp A kL kQ) :
    D.evalExp 0 = 1 := by
  ext i j
  let c0 : ℝ := (if i = j then (1 : ℝ) else 0) - D.evalExp 0 i j
  let RIdx := (Σ p : Fin kL, Fin (D.mult p)) ⊕ Fin kQ
  let P : Unit ⊕ RIdx → ℝ[X]
    | .inl _ => C (-c0)
    | .inr idx => defectNumPoly D i j idx
  let Q : Unit ⊕ RIdx → ℝ[X]
    | .inl _ => 1
    | .inr idx => defectDenPoly D idx
  have hQ : ∀ u ∈ (Finset.univ : Finset (Unit ⊕ RIdx)), Q u ≠ 0 := by
    rintro (_ | idx) _
    · exact one_ne_zero
    · exact (defectDenPoly_monic D idx).ne_zero
  have hsum_rat :
      ∑ u ∈ (Finset.univ : Finset (Unit ⊕ RIdx)),
        algebraMap ℝ[X] (RatFunc ℝ) (P u) / algebraMap ℝ[X] (RatFunc ℝ) (Q u) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_unique, defect_ratFunc_sum D i j]
    simp [P, Q, c0, RatFunc.algebraMap_C]
  have hpoly := ratFunc_clear_denom Finset.univ P Q hQ hsum_rat
  rw [Fintype.sum_sum_type, Fintype.sum_unique] at hpoly
  let Qtail : ℝ[X] := ∏ idx ∈ (Finset.univ : Finset RIdx), defectDenPoly D idx
  have hQtail_monic : Qtail.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun idx _ ↦ defectDenPoly_monic D idx
  have herase_inl : (∏ v ∈ (Finset.univ : Finset (Unit ⊕ RIdx)).erase (.inl ()), Q v) = Qtail := by
    have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Unit ⊕ RIdx)) Q
      (Finset.mem_univ (.inl ()))
    rw [Fintype.prod_sum_type, Fintype.prod_unique] at h1
    simpa [Q, Qtail] using h1
  have hcoeff := congr_arg (fun f : ℝ[X] ↦ f.coeff Qtail.natDegree) hpoly
  rw [Polynomial.coeff_add, Polynomial.coeff_zero, herase_inl] at hcoeff
  have hlead : (P (.inl ()) * Qtail).coeff Qtail.natDegree = -c0 := by
    simp only [P]
    rw [Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff, hQtail_monic.leadingCoeff, mul_one]
  have htail0 :
      (∑ idx ∈ (Finset.univ : Finset RIdx),
        P (.inr idx) * ∏ v ∈ (Finset.univ : Finset (Unit ⊕ RIdx)).erase (.inr idx), Q v).coeff
        Qtail.natDegree = 0 := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    rw [Polynomial.lcoeff_apply]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have herase_inr :
        (∏ v ∈ (Finset.univ : Finset (Unit ⊕ RIdx)).erase (.inr idx), Q v) =
        ∏ r ∈ (Finset.univ : Finset RIdx).erase idx, defectDenPoly D r := by
      let emb : RIdx ↪ Unit ⊕ RIdx := ⟨Sum.inr, Sum.inr_injective⟩
      let S_inr : Finset (Unit ⊕ RIdx) := ((Finset.univ : Finset RIdx).erase idx).map emb
      have hsub : S_inr ⊆ (Finset.univ : Finset (Unit ⊕ RIdx)).erase (.inr idx) := by
        intro v hv
        obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hv
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hr
        exact Finset.mem_erase.mpr ⟨fun h ↦ hr (Sum.inr.inj h), Finset.mem_univ _⟩
      rw [← Finset.prod_subset hsub]
      · dsimp only [S_inr]; rw [Finset.prod_map]; rfl
      · intro v hv hnot
        rcases v with u | r
        · simp [Q]
        · exfalso
          apply hnot
          have hne : r ≠ idx := fun h ↦
            (Finset.mem_erase.mp hv).1 (congr_arg Sum.inr h)
          exact Finset.mem_map.mpr ⟨r, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r⟩, rfl⟩
    rw [herase_inr]
    have herase_monic :
        (∏ r ∈ (Finset.univ : Finset RIdx).erase idx, defectDenPoly D r).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun r _ ↦ defectDenPoly_monic D r
    have hsplit_deg : Qtail.natDegree =
        (defectDenPoly D idx).natDegree +
        (∏ r ∈ (Finset.univ : Finset RIdx).erase idx, defectDenPoly D r).natDegree := by
      have h2 := Finset.mul_prod_erase (Finset.univ : Finset RIdx) (defectDenPoly D)
        (Finset.mem_univ idx)
      dsimp only [Qtail]
      rw [← h2, Polynomial.natDegree_mul (defectDenPoly_monic D idx).ne_zero herase_monic.ne_zero]
    calc (defectNumPoly D i j idx *
            ∏ r ∈ (Finset.univ : Finset RIdx).erase idx, defectDenPoly D r).natDegree
        ≤ (defectNumPoly D i j idx).natDegree +
            (∏ r ∈ (Finset.univ : Finset RIdx).erase idx, defectDenPoly D r).natDegree :=
          Polynomial.natDegree_mul_le
      _ < (defectDenPoly D idx).natDegree +
            (∏ r ∈ (Finset.univ : Finset RIdx).erase idx, defectDenPoly D r).natDegree :=
          Nat.add_lt_add_right (defectNumPoly_natDegree_lt D i j idx) _
      _ = Qtail.natDegree := hsplit_deg.symm
  rw [hlead, htail0, add_zero] at hcoeff
  simp only [c0, Matrix.one_apply] at hcoeff ⊢
  linarith

private lemma ratFunc_pole_sum_eq_zero_imp (S : Finset (ℂ × ℕ)) (c : ℂ × ℕ → ℂ)
    (hsum : ∑ p ∈ S,
      RatFunc.C (c p) * (((RatFunc.X - RatFunc.C p.1) ^ (p.2 + 1))⁻¹ : RatFunc ℂ) = 0) :
    ∀ p ∈ S, c p = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro p₀ hp₀
    let L : Finset ℂ := S.image Prod.fst
    have hL_ne : ∀ lam ∈ L, (S.filter fun p ↦ p.1 = lam).Nonempty := by
      intro lam hlam; obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hlam
      exact ⟨p, Finset.mem_filter.mpr ⟨hpS, rfl⟩⟩
    let M : ℂ → ℕ := fun lam ↦
      if h : lam ∈ L then (S.filter fun p ↦ p.1 = lam).sup' (hL_ne lam h) Prod.snd else 0
    have hM_le : ∀ p ∈ S, p.2 ≤ M p.1 := fun p hp ↦ by
      have hlam : p.1 ∈ L := Finset.mem_image.mpr ⟨p, hp, rfl⟩
      simp only [M, hlam, ↓reduceDIte]
      exact Finset.le_sup' Prod.snd (Finset.mem_filter.mpr ⟨hp, (rfl : p.1 = p.1)⟩)
    let lam₀ : ℂ := p₀.1
    have hlam₀ : lam₀ ∈ L := Finset.mem_image.mpr ⟨p₀, hp₀, rfl⟩
    let p_max : ℂ × ℕ := (lam₀, M lam₀)
    have hp_max : p_max ∈ S := by
      obtain ⟨q, hqF, hqmax⟩ := Finset.exists_mem_eq_sup' (hL_ne lam₀ hlam₀) Prod.snd
      have hM_eq : M lam₀ = q.2 := by simp [M, hlam₀, hqmax]
      have hq_eq : q = p_max := Prod.ext (Finset.mem_filter.mp hqF).2 hM_eq.symm
      rw [← hq_eq]; exact (Finset.mem_filter.mp hqF).1
    let Q : ℂ × ℕ → ℂ[X] := fun p ↦ (X - C p.1) ^ (p.2 + 1)
    have hQ : ∀ p ∈ S, Q p ≠ 0 := fun p _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero p.1)
    have hsum' : ∑ p ∈ S,
        algebraMap ℂ[X] (RatFunc ℂ) (C (c p)) / algebraMap ℂ[X] (RatFunc ℂ) (Q p) = 0 := by
      simpa [Q, div_eq_mul_inv, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using hsum
    have hpoly := ratFunc_clear_denom S (fun p ↦ C (c p)) Q hQ hsum'
    have hpoly_div :
        (∑ p ∈ S, C (c p) *
          ((X - C p.1) ^ (M p.1 - p.2) * ∏ lam ∈ L.erase p.1, (X - C lam) ^ (M lam + 1))) = 0 := by
      let Dfull : ℂ[X] := ∏ lam ∈ L, (X - C lam) ^ (M lam + 1)
      have hQprod_ne : (∏ q ∈ S, Q q) ≠ 0 := Finset.prod_ne_zero_iff.mpr hQ
      refine mul_left_cancel₀ hQprod_ne ?_
      rw [mul_zero, Finset.mul_sum, ← zero_mul Dfull, ← hpoly, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hlam : p.1 ∈ L := Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hpow : (X - C p.1) ^ (M p.1 + 1) =
          Q p * (X - C p.1) ^ (M p.1 - p.2) := by
        simp only [Q, ← pow_add]; congr 1; have := hM_le p hp; omega
      have hD_split : Dfull = (X - C p.1) ^ (M p.1 + 1) *
          ∏ lam ∈ L.erase p.1, (X - C lam) ^ (M lam + 1) :=
        (Finset.mul_prod_erase L (fun lam ↦ (X - C lam) ^ (M lam + 1)) hlam).symm
      have hQ_split : (∏ q ∈ S, Q q) = Q p * ∏ q ∈ S.erase p, Q q :=
        (Finset.mul_prod_erase S Q hp).symm
      calc (∏ q ∈ S, Q q) * (C (c p) * ((X - C p.1) ^ (M p.1 - p.2) *
            ∏ lam ∈ L.erase p.1, (X - C lam) ^ (M lam + 1)))
          = (C (c p) * ∏ q ∈ S.erase p, Q q) *
              (Q p * ((X - C p.1) ^ (M p.1 - p.2) *
                ∏ lam ∈ L.erase p.1, (X - C lam) ^ (M lam + 1))) := by rw [hQ_split]; ring
        _ = (C (c p) * ∏ q ∈ S.erase p, Q q) * Dfull := by
            rw [hD_split, hpow]; ring
    have hev' := congr_arg (Polynomial.eval lam₀) hpoly_div
    rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom, map_sum,
      ← Finset.add_sum_erase S _ hp_max] at hev'
    have hrest : ∑ p ∈ S.erase p_max,
        (Polynomial.evalRingHom lam₀) (C (c p) * ((X - C p.1) ^ (M p.1 - p.2) *
          ∏ lam ∈ L.erase p.1, (X - C lam) ^ (M lam + 1))) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpS := Finset.mem_of_mem_erase hp
      have hne := (Finset.mem_erase.mp hp).1
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      by_cases hp1 : p.1 = lam₀
      · have hlt : p.2 < M lam₀ := lt_of_le_of_ne (hp1 ▸ hM_le p hpS)
          (fun h2 ↦ hne (Prod.ext hp1 h2))
        have hpos : 0 < M lam₀ - p.2 := by omega
        simp [hp1, zero_pow hpos.ne']
      · have hmem : lam₀ ∈ L.erase p.1 := Finset.mem_erase.mpr ⟨Ne.symm hp1, hlam₀⟩
        have hprod0 : (∏ lam ∈ L.erase p.1, (lam₀ - lam) ^ (M lam + 1)) = 0 :=
          Finset.prod_eq_zero hmem (by simp)
        simp [hprod0]
    rw [hrest, add_zero] at hev'
    simp only [p_max, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Nat.sub_self, pow_zero, one_mul] at hev'
    have hprod_ne : (∏ lam ∈ L.erase lam₀, (lam₀ - lam) ^ (M lam + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun lam hlam ↦
        pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hlam).1))
    have hc_max : c p_max = 0 := (mul_eq_zero.mp hev').resolve_right hprod_ne
    by_cases hp0_max : p₀ = p_max
    · rwa [hp0_max]
    · have hsum_erase : ∑ p ∈ S.erase p_max,
          RatFunc.C (c p) * (((RatFunc.X - RatFunc.C p.1) ^ (p.2 + 1))⁻¹ : RatFunc ℂ) = 0 := by
        rw [← Finset.add_sum_erase S _ hp_max, hc_max, map_zero, zero_mul, zero_add] at hsum
        exact hsum
      exact ih (S.erase p_max) (Finset.erase_ssubset hp_max) hsum_erase p₀
        (Finset.mem_erase.mpr ⟨hp0_max, hp₀⟩)

private lemma defectRHS_eq_zero {A : Matrix n n ℝ} {kL kQ : ℕ}
    (D : RealPFDDecomp A kL kQ) (t : ℝ) :
    defectRHS D t = 0 := by
  ext i j
  let RIdx := (Σ p : Fin kL, Fin (D.mult p)) ⊕ Fin kQ
  have hsumR :
      ∑ idx ∈ (Finset.univ : Finset RIdx),
        algebraMap ℝ[X] (RatFunc ℝ) (defectNumPoly D i j idx) /
          algebraMap ℝ[X] (RatFunc ℝ) (defectDenPoly D idx) = 0 := by
    rw [defect_ratFunc_sum D i j, evalExp_zero_eq_one D, Matrix.one_apply, sub_self, map_zero]
  have hpolyR := ratFunc_clear_denom Finset.univ (defectNumPoly D i j) (defectDenPoly D)
    (fun idx _ ↦ (defectDenPoly_monic D idx).ne_zero) hsumR
  let mapRC : ℝ[X] →+* ℂ[X] := Polynomial.mapRingHom (algebraMap ℝ ℂ)
  have hpolyC := congr_arg mapRC hpolyR
  rw [map_zero, map_sum] at hpolyC
  let QC : RIdx → ℂ[X] := fun idx ↦ mapRC (defectDenPoly D idx)
  have hQC_ne : ∀ idx : RIdx, QC idx ≠ 0 := fun idx h0 ↦ (defectDenPoly_monic D idx).ne_zero
    (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
      (by simpa [QC, mapRC] using h0))
  let QprodC : ℂ[X] := ∏ idx ∈ (Finset.univ : Finset RIdx), QC idx
  have hQprodC_ne : algebraMap ℂ[X] (RatFunc ℂ) QprodC ≠ 0 := by
    intro h0
    have h0' := (RatFunc.algebraMap_injective ℂ) (by simpa using h0)
    exact Finset.prod_ne_zero_iff.mpr (fun idx _ ↦ hQC_ne idx) h0'
  have hratC_idx :
      ∑ idx ∈ (Finset.univ : Finset RIdx),
        algebraMap ℂ[X] (RatFunc ℂ) (mapRC (defectNumPoly D i j idx)) /
          algebraMap ℂ[X] (RatFunc ℂ) (QC idx) = 0 := by
    refine mul_left_cancel₀ hQprodC_ne ?_
    rw [mul_zero, Finset.mul_sum]
    have hcongr :
        (∑ idx ∈ (Finset.univ : Finset RIdx),
          algebraMap ℂ[X] (RatFunc ℂ) QprodC *
            (algebraMap ℂ[X] (RatFunc ℂ) (mapRC (defectNumPoly D i j idx)) /
              algebraMap ℂ[X] (RatFunc ℂ) (QC idx))) =
        algebraMap ℂ[X] (RatFunc ℂ)
          (∑ idx ∈ (Finset.univ : Finset RIdx),
            mapRC (defectNumPoly D i j idx * ∏ k ∈ Finset.univ.erase idx, defectDenPoly D k)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun idx hidx ↦ ?_
      have hsplit : QprodC = QC idx * ∏ k ∈ Finset.univ.erase idx, QC k :=
        (Finset.mul_prod_erase Finset.univ QC hidx).symm
      have hQi : algebraMap ℂ[X] (RatFunc ℂ) (QC idx) ≠ 0 :=
        fun h0 ↦ hQC_ne idx ((RatFunc.algebraMap_injective ℂ) (by simpa using h0))
      rw [hsplit, map_mul, div_eq_mul_inv]
      calc (algebraMap ℂ[X] (RatFunc ℂ) (QC idx) *
              algebraMap ℂ[X] (RatFunc ℂ) (∏ k ∈ Finset.univ.erase idx, QC k)) *
            (algebraMap ℂ[X] (RatFunc ℂ) (mapRC (defectNumPoly D i j idx)) *
              (algebraMap ℂ[X] (RatFunc ℂ) (QC idx))⁻¹)
          = (algebraMap ℂ[X] (RatFunc ℂ) (QC idx) *
              (algebraMap ℂ[X] (RatFunc ℂ) (QC idx))⁻¹) *
              (algebraMap ℂ[X] (RatFunc ℂ) (mapRC (defectNumPoly D i j idx)) *
                algebraMap ℂ[X] (RatFunc ℂ) (∏ k ∈ Finset.univ.erase idx, QC k)) := by ring
        _ = algebraMap ℂ[X] (RatFunc ℂ)
              (mapRC (defectNumPoly D i j idx * ∏ k ∈ Finset.univ.erase idx,
                defectDenPoly D k)) := by
            rw [mul_inv_cancel₀ hQi, one_mul, ← map_mul]
            simp [QC, map_mul, map_prod]
    rw [hcongr, hpolyC, map_zero]
  let Idx := (Σ p : Fin kL, Fin (D.mult p)) ⊕ (Fin kQ × Bool)
  let c : Idx → ℂ
    | .inl ⟨p, m⟩ => (linDefect D p m i j : ℂ)
    | .inr ⟨q, true⟩ =>
        (quadCosDefect D q i j : ℂ) / 2 + (quadSinDefect D q i j : ℂ) / (2 * Complex.I)
    | .inr ⟨q, false⟩ =>
        (quadCosDefect D q i j : ℂ) / 2 - (quadSinDefect D q i j : ℂ) / (2 * Complex.I)
  let lam : Idx → ℂ
    | .inl ⟨p, _⟩ => (D.pole p : ℂ)
    | .inr ⟨q, true⟩ => -(D.alpha q : ℂ) + (D.beta q : ℂ) * Complex.I
    | .inr ⟨q, false⟩ => -(D.alpha q : ℂ) - (D.beta q : ℂ) * Complex.I
  let deg : Idx → ℕ
    | .inl ⟨_, m⟩ => m.1
    | .inr _ => 0
  have hquad_ratC : ∀ q : Fin kQ,
      algebraMap ℂ[X] (RatFunc ℂ) (mapRC (defectNumPoly D i j (.inr q))) /
        algebraMap ℂ[X] (RatFunc ℂ) (QC (.inr q)) =
      RatFunc.C (c (.inr ⟨q, true⟩)) *
        (((RatFunc.X - RatFunc.C (lam (.inr ⟨q, true⟩))) ^ 1)⁻¹ : RatFunc ℂ) +
      RatFunc.C (c (.inr ⟨q, false⟩)) *
        (((RatFunc.X - RatFunc.C (lam (.inr ⟨q, false⟩))) ^ 1)⁻¹ : RatFunc ℂ) := by
    intro q
    have hne1 : (RatFunc.X - RatFunc.C (lam (.inr ⟨q, true⟩)) : RatFunc ℂ) ≠ 0 := by
      intro h0
      exact Polynomial.X_sub_C_ne_zero _ ((RatFunc.algebraMap_injective ℂ)
        (by simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h0))
    have hne2 : (RatFunc.X - RatFunc.C (lam (.inr ⟨q, false⟩)) : RatFunc ℂ) ≠ 0 := by
      intro h0
      exact Polynomial.X_sub_C_ne_zero _ ((RatFunc.algebraMap_injective ℂ)
        (by simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h0))
    have hdenC :
        ((RatFunc.X + RatFunc.C (D.alpha q : ℂ)) ^ 2 +
          RatFunc.C ((D.beta q : ℂ) ^ 2) : RatFunc ℂ) ≠ 0 := by
      intro h0
      have h0' : algebraMap ℂ[X] (RatFunc ℂ)
          ((X + C (D.alpha q : ℂ)) ^ 2 + C ((D.beta q : ℂ) ^ 2)) = 0 := by
        simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h0
      have hp0 := (RatFunc.algebraMap_injective ℂ) (h0'.trans (map_zero _).symm)
      have hev := congr_arg (Polynomial.eval 0) hp0
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_zero, zero_add] at hev
      have hevRe := congr_arg Complex.re hev
      simp only [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.add_re, Complex.zero_re] at hevRe
      have ha : 0 ≤ D.alpha q * D.alpha q := mul_self_nonneg _
      have hb : 0 < D.beta q * D.beta q := mul_self_pos.mpr (D.beta_ne_zero q)
      linarith
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    simp only [defectNumPoly, defectDenPoly, QC, mapRC, c, lam, pow_one,
      Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C] at hdenC hne1 hne2 ⊢
    simp only [map_div₀, map_add, map_sub, map_mul, map_pow, map_neg,
      RatFunc.algebraMap_X, RatFunc.algebraMap_C, Complex.coe_algebraMap] at hdenC hne1 hne2 ⊢
    field_simp [hdenC, hne1, hne2, h2I]
    ring_nf
    have hI2 : (RatFunc.C Complex.I : RatFunc ℂ) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    have hI3 : (RatFunc.C Complex.I : RatFunc ℂ) ^ 3 = -RatFunc.C Complex.I := by
      calc (RatFunc.C Complex.I : RatFunc ℂ) ^ 3
          = (RatFunc.C Complex.I : RatFunc ℂ) ^ 2 * RatFunc.C Complex.I := by ring
        _ = -RatFunc.C Complex.I := by rw [hI2]; ring
    have hC2 : (RatFunc.C 2 : RatFunc ℂ) = 2 := map_ofNat (algebraMap ℂ (RatFunc ℂ)) 2
    rw [hI3, hC2]
    ring
  have hsum_idx :
      ∑ idx ∈ (Finset.univ : Finset Idx),
        RatFunc.C (c idx) * (((RatFunc.X - RatFunc.C (lam idx)) ^ (deg idx + 1))⁻¹ : RatFunc ℂ) =
      0 := by
    conv => lhs; dsimp only [Idx]; rw [Fintype.sum_sum_type, Fintype.sum_sigma,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, c, lam, deg, zero_add]
    conv at hratC_idx => lhs; dsimp only [RIdx]; rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    rw [← hratC_idx]
    congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      simp [defectNumPoly, defectDenPoly, QC, mapRC, div_eq_mul_inv,
        RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    · refine Finset.sum_congr rfl fun q _ ↦ (hquad_ratC q).symm
  let key : Idx → ℂ × ℕ := fun idx ↦ (lam idx, deg idx)
  let S : Finset (ℂ × ℕ) := Finset.univ.image key
  let Cgrp : ℂ × ℕ → ℂ := fun p ↦ ∑ idx ∈ Finset.univ with key idx = p, c idx
  have hsum_grp : ∑ p ∈ S,
      RatFunc.C (Cgrp p) * (((RatFunc.X - RatFunc.C p.1) ^ (p.2 + 1))⁻¹ : RatFunc ℂ) = 0 := by
    rw [← hsum_idx, ← Finset.sum_fiberwise_of_maps_to (g := key) (t := S)
      (fun idx _ ↦ Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, rfl⟩)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Cgrp, key, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hidx
    rfl
  have hCgrp0 := ratFunc_pole_sum_eq_zero_imp S Cgrp hsum_grp
  have hquad_exp : ∀ q : Fin kQ,
      ((Real.exp (-D.alpha q * t) * Real.cos (D.beta q * t) * quadCosDefect D q i j +
        Real.exp (-D.alpha q * t) * Real.sin (D.beta q * t) * quadSinDefect D q i j : ℝ) : ℂ) =
      c (.inr ⟨q, true⟩) *
        (((t : ℂ) ^ deg (.inr ⟨q, true⟩) / (Nat.factorial (deg (.inr ⟨q, true⟩)) : ℂ)) *
          Complex.exp (lam (.inr ⟨q, true⟩) * (t : ℂ))) +
      c (.inr ⟨q, false⟩) *
        (((t : ℂ) ^ deg (.inr ⟨q, false⟩) / (Nat.factorial (deg (.inr ⟨q, false⟩)) : ℂ)) *
          Complex.exp (lam (.inr ⟨q, false⟩) * (t : ℂ))) := by
    intro q
    have he1 : lam (.inr ⟨q, true⟩) * (t : ℂ) =
        ((-D.alpha q * t : ℝ) : ℂ) + ((D.beta q * t : ℝ) : ℂ) * Complex.I := by
      simp only [lam, Complex.ofReal_mul, Complex.ofReal_neg]; ring
    have he2 : lam (.inr ⟨q, false⟩) * (t : ℂ) =
        ((-D.alpha q * t : ℝ) : ℂ) + ((-(D.beta q * t) : ℝ) : ℂ) * Complex.I := by
      simp only [lam, Complex.ofReal_mul, Complex.ofReal_neg]; ring
    rw [he1, he2, Complex.exp_add_mul_I, Complex.exp_add_mul_I]
    simp only [c, deg, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_cos,
      Complex.ofReal_sin, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    field_simp [h2I]
    ring_nf
  have hdef_C : (defectRHS D t i j : ℂ) =
      ∑ idx ∈ (Finset.univ : Finset Idx),
        c idx * (((t : ℂ) ^ deg idx / (Nat.factorial (deg idx) : ℂ)) *
          Complex.exp (lam idx * (t : ℂ))) := by
    conv => rhs; dsimp only [Idx]; rw [Fintype.sum_sum_type, Fintype.sum_sigma,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, defectRHS, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sum]
    congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [c, lam, deg, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_natCast, Complex.ofReal_exp]; ring
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Complex.ofReal_add]; exact hquad_exp q
  rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := S)
    (fun idx _ ↦ Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, rfl⟩)] at hdef_C
  have hdef0 : (defectRHS D t i j : ℂ) = 0 := by
    rw [hdef_C]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum_p : (∑ idx ∈ Finset.univ with key idx = p,
        c idx * (((t : ℂ) ^ deg idx / (Nat.factorial (deg idx) : ℂ)) *
          Complex.exp (lam idx * (t : ℂ)))) =
        Cgrp p * (((t : ℂ) ^ p.2 / (Nat.factorial p.2 : ℂ)) *
          Complex.exp (p.1 * (t : ℂ))) := by
      simp only [Cgrp, key, Finset.sum_mul]
      refine Finset.sum_congr rfl fun idx hidx ↦ ?_
      obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hidx
      rfl
    rw [hsum_p, hCgrp0 p hp, zero_mul]
  exact Complex.ofReal_eq_zero.mp hdef0

/-- Section 3 real partial fraction evaluation: for any real partial fraction decomposition `D`
of $(sI - A)^{-1}$, the inverse Laplace transform expression `D.evalExp t` equals $e^{tA}$ for
all $t \in \mathbb{R}$. -/
theorem realPFDDecomp_evalExp_eq_exp {A : Matrix n n ℝ} {kL kQ : ℕ}
    (D : RealPFDDecomp A kL kQ) (t : ℝ) :
    D.evalExp t = NormedSpace.exp (t • A) := by
  refine eq_exp_smul_of_hasDerivAt (evalExp_zero_eq_one D) (fun u ↦ ?_) t
  simpa [defectRHS_eq_zero D u] using hasDerivAt_evalExp_defect D u

end RealPFDEvaluation

end Papers.arxiv_2507_09661

end
