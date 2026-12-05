module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Coyle, Nilima Nigam, "The whys and
   hows of conditioning of DG plane wave Trefftz methods: a single element", arXiv:2509.14500v1,
   https://arxiv.org/abs/2509.14500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2509_14500.Defs

import PaperLib.Analysis.SpecialFunctions.BesselZero
import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Circulant
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Bessel Integral Identities and Circulant Spectral Theory

Integral representations, shifted cosine-exponential transforms, small-argument bounds and
asymptotics, and Fourier-coefficient reciprocity for integer-order Bessel functions, together with
discrete Fourier diagonalization, quadrature exactness, and real symmetric eigenvalue multiplicity
parity for circulant matrices (Subsections 2.1 and 2.2 of Joseph Coyle and Nilima Nigam, *"The whys
and hows of conditioning of DG plane wave Trefftz methods: a single element"*,
`arXiv:2509.14500v1`). All results are proved under standard Lean axioms.

## Main declarations

- **Subsection 2.1**: `besselJ_int_eq_integral_two_pi`, `besselJ_int_eq_cos_integral_two_pi`,
  `integral_exp_sin_mul_cos_of_even`, `integral_exp_sin_mul_cos_of_odd`,
  `abs_besselJ_nat_le_pow_div_factorial`, `tendsto_besselJ_div_pow_zero`, `besselFourierCoeff`,
  `besselFourierCoeff_swap`, `besselFourierCoeff_eq_cos_integral`, `besselFourierCoeff_im`.
- **Subsection 2.2**: `circulantEig`, `circulantEigvec`, `unitaryDFT`, `diagEigMatrix`,
  `spectralCirculant`, `isCirculantMatrix_iff_sub_eq`, `IsCirculantMatrix.isToeplitz`,
  `unitaryDFT_mem_unitaryGroup`, `IsCirculantMatrix.mulVec_circulantEigvec`,
  `IsCirculantMatrix.eq_spectralCirculant`,
  `IsCirculantMatrix.eq_conjTranspose_mul_diagEigMatrix_mul_of_isSymm`,
  `isCirculantMatrix_spectralCirculant`, `circulantEig_spectralCirculant`, `spectralCirculant_mul`,
  `spectralCirculant_conjTranspose`, `inv_spectralCirculant`, `charpoly_eq_prod_circulantEig`,
  `dft_quadrature_exact_mode`, `real_entries_iff_circulantEig_conj_neg`,
  `IsCirculantMatrix.circulantEig_eq_neg_of_isSymm`,
  `IsCirculantMatrix.circulantEig_im_eq_zero_of_real_isSymm`,
  `IsCirculantMatrix.roots_count_parity_of_isSymm_odd`,
  `IsCirculantMatrix.roots_count_parity_of_isSymm_even`.

## Source correspondence

- `CoyleNigamArxiv_2025.tex`, Subsection 2.1:
  Bessel integral formulas, factorial bound, small-argument limit, and Lemma 2.1 reciprocity.
- `CoyleNigamArxiv_2025.tex`, Subsection 2.2:
  Toeplitz/circulant structure, unitary DFT diagonalization, quadrature exactness, and real
  symmetric eigenvalue multiplicity parity.

## Formalization Notes

- `\label{BesselIntegral}` (line 272): on $[0, 2\pi]$ the cosine-integral prefactor is $(2\pi)^{-1}$
  (`besselJ_int_eq_cos_integral_two_pi`), whereas $\pi^{-1}$ applies on $[0, \pi]$.
- `\label{eq:integralconvertp}` (line 286): for odd $q$, the prefactor is $-2\pi i$ rather than
  $+2\pi i$ (`integral_exp_sin_mul_cos_of_odd`).
- `\label{eq:defineU}` and `\label{eq:cdecomp}` (lines 353, 375): `unitaryDFT p` includes the
  $p^{-1/2}$ normalization factor; any circulant satisfies $\mathtt{C} = \mathtt{U} \Lambda
  \mathtt{U}^*$ (`IsCirculantMatrix.eq_spectralCirculant`), while $\mathtt{U}^* \Lambda \mathtt{U}
  = \mathtt{C}^{\mathsf{T}}$ equals $\mathtt{C}$ when $\mathtt{C}$ is symmetric.
- Line 361: $p$-point quadrature exactness for $\int_0^{2\pi} e^{i j x} e^{-i q x}\,dx$ holds under
  the non-aliasing condition $|j - q| < p$ (`dft_quadrature_exact_mode`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14500

open Complex Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate Matrix Polynomial Topology

/-! ### 1. Bessel Integral Identities, Bounds, and Fourier Reciprocity -/

private lemma exp_neg_I_mul_int_add_two_pi (n : ℤ) (t : ℝ) :
    Complex.exp (-Complex.I * (n : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) := by
  rw [show -Complex.I * (n : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ) =
      -Complex.I * (n : ℂ) * (t : ℂ) + ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Complex integral representation $J_n(x) = (2\pi)^{-1} \int_0^{2\pi} e^{i x \sin t - i n t}\,dt$
for integer order `n` and real argument `x`. -/
theorem besselJ_int_eq_integral_two_pi (n : ℤ) (x : ℝ) :
    (Real.besselJ n x : ℂ) = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (x : ℂ) * Real.sin t - Complex.I * (n : ℂ) * t) := by
  rw [Real.ofReal_besselJ_intCast, Complex.besselJ_int_eq_integral]
  congr 1
  let f : ℝ → ℂ := fun t ↦
    Complex.exp (Complex.I * (x : ℂ) * Real.sin t - Complex.I * (n : ℂ) * t)
  have hper : Function.Periodic f (2 * Real.pi) := fun t ↦ by
    simp only [f, Real.sin_add_two_pi]
    rw [sub_eq_add_neg, sub_eq_add_neg, Complex.exp_add, Complex.exp_add]
    congr 1; simpa [neg_mul] using exp_neg_I_mul_int_add_two_pi n t
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  rw [← hshift]
  exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [f]; congr 1; ring

/-- Real cosine integral representation
$J_n(x) = (2\pi)^{-1} \int_0^{2\pi} \cos(x \sin t - n t)\,dt$ over $[0, 2\pi]$. -/
theorem besselJ_int_eq_cos_integral_two_pi (n : ℤ) (x : ℝ) :
    Real.besselJ n x = (2 * Real.pi)⁻¹ *
      ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (x * Real.sin t - n * t) := by
  have hc := congrArg Complex.re (besselJ_int_eq_integral_two_pi n x)
  have hinv : ((2 * (Real.pi : ℂ))⁻¹ : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [Complex.ofReal_re] at hc
  rw [hc, hinv, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
    ← intervalIntegral.intervalIntegral_re ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * (x : ℂ) * Real.sin t - Complex.I * (n : ℂ) * t)).intervalIntegrable
      0 (2 * Real.pi))]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [RCLike.re_to_complex, show Complex.I * (x : ℂ) * Real.sin t - Complex.I * (n : ℂ) * t =
      ((x * Real.sin t - n * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

private lemma integral_exp_sin_mul_cos_aux (A β₁ β₂ : ℝ) (q : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (A : ℂ) * Real.sin (t - β₁)) * (Real.cos (q * t - β₂) : ℂ) =
      (Real.pi : ℂ) * (Real.besselJ (-q : ℤ) A : ℂ) *
        Complex.exp (Complex.I * ((q * β₁ - β₂ : ℝ) : ℂ)) +
      (Real.pi : ℂ) * (Real.besselJ q A : ℂ) *
        Complex.exp (-Complex.I * ((q * β₁ - β₂ : ℝ) : ℂ)) := by
  let g : ℝ → ℂ := fun s ↦
    Complex.exp (Complex.I * (A : ℂ) * Real.sin s) * (Real.cos (q * (s + β₁) - β₂) : ℂ)
  have hper : Function.Periodic g (2 * Real.pi) := fun s ↦ by
    dsimp [g]; rw [Real.sin_add_two_pi]; congr 2
    rw [show (q : ℝ) * (s + 2 * Real.pi + β₁) - β₂ =
      (q * (s + β₁) - β₂) + (q : ℤ) * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
  have hsub : (∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (A : ℂ) * Real.sin (t - β₁)) * (Real.cos (q * t - β₂) : ℂ)) =
      ∫ s in (0 : ℝ)..(2 * Real.pi), g s := by
    have hcomp := intervalIntegral.integral_comp_sub_right g β₁ (a := 0) (b := 2 * Real.pi)
    have hper_eq := hper.intervalIntegral_add_eq (-β₁) 0
    rw [zero_sub] at hcomp
    rw [show -β₁ + 2 * Real.pi = 2 * Real.pi - β₁ by ring, zero_add] at hper_eq
    rw [← hper_eq, ← hcomp]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [g, sub_add_cancel]
  rw [hsub]
  set φ : ℝ := q * β₁ - β₂
  let g₁ : ℝ → ℂ := fun s ↦ (2 : ℂ)⁻¹ * Complex.exp (Complex.I * (φ : ℂ)) *
    Complex.exp (Complex.I * (A : ℂ) * Real.sin s - Complex.I * ((-q : ℤ) : ℂ) * s)
  let g₂ : ℝ → ℂ := fun s ↦ (2 : ℂ)⁻¹ * Complex.exp (-Complex.I * (φ : ℂ)) *
    Complex.exp (Complex.I * (A : ℂ) * Real.sin s - Complex.I * (q : ℂ) * s)
  have hsplit : ∀ s : ℝ, g s = g₁ s + g₂ s := fun s ↦ by
    dsimp [g, g₁, g₂]; rw [Complex.ofReal_cos, Complex.cos]
    have ha1 : (((q : ℝ) * (s + β₁) - β₂ : ℝ) : ℂ) * Complex.I =
        Complex.I * (φ : ℂ) + (-(Complex.I * ((-q : ℤ) : ℂ) * (s : ℂ))) := by
      dsimp [φ]; push_cast; ring
    have ha2 : -(((q : ℝ) * (s + β₁) - β₂ : ℝ) : ℂ) * Complex.I =
        -Complex.I * (φ : ℂ) + (-(Complex.I * (q : ℂ) * (s : ℂ))) := by
      dsimp [φ]; push_cast; ring
    rw [ha1, ha2, Complex.exp_add, Complex.exp_add, sub_eq_add_neg, sub_eq_add_neg,
      Complex.exp_add, Complex.exp_add]
    ring
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous g₁).intervalIntegrable _ _)
    ((by fun_prop : Continuous g₂).intervalIntegrable _ _)]
  dsimp [g₁, g₂]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hI (n : ℤ) : (∫ s in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (A : ℂ) * Real.sin s - Complex.I * (n : ℂ) * s)) =
      2 * (Real.pi : ℂ) * (Real.besselJ n A : ℂ) := by
    rw [besselJ_int_eq_integral_two_pi n A, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
  rw [hI (-q), hI q]; dsimp [φ]; ring

/-- Shifted cosine-exponential Bessel integral for even integer frequency `q`. -/
theorem integral_exp_sin_mul_cos_of_even (A β₁ β₂ : ℝ) {q : ℤ} (hq : Even q) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (A : ℂ) * Real.sin (t - β₁)) * (Real.cos (q * t - β₂) : ℂ) =
      2 * Real.pi * (Real.besselJ q A : ℂ) * (Real.cos (q * β₁ - β₂) : ℂ) := by
  rw [integral_exp_sin_mul_cos_aux, Real.besselJ_neg_int, hq.neg_one_zpow, one_mul,
    Complex.ofReal_cos, Complex.cos]
  set z : ℂ := ((q * β₁ - β₂ : ℝ) : ℂ)
  rw [show Complex.I * z = z * Complex.I by ring, show -Complex.I * z = -z * Complex.I by ring]
  ring

/-- Shifted cosine-exponential Bessel integral for odd integer frequency `q`. -/
theorem integral_exp_sin_mul_cos_of_odd (A β₁ β₂ : ℝ) {q : ℤ} (hq : Odd q) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (A : ℂ) * Real.sin (t - β₁)) * (Real.cos (q * t - β₂) : ℂ) =
      -2 * Real.pi * Complex.I * (Real.besselJ q A : ℂ) * (Real.sin (q * β₁ - β₂) : ℂ) := by
  rw [integral_exp_sin_mul_cos_aux, Real.besselJ_neg_int, hq.neg_one_zpow, neg_one_mul,
    Complex.ofReal_neg, Complex.ofReal_sin, Complex.sin]
  set z : ℂ := ((q * β₁ - β₂ : ℝ) : ℂ)
  rw [show Complex.I * z = z * Complex.I by ring, show -Complex.I * z = -z * Complex.I by ring]
  linear_combination (Real.pi : ℂ) * (Real.besselJ q A : ℂ) *
    (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I_sq

/-- Nonnegative-integer order factorial bound $|J_n(z)| \le |z / 2|^n / n!$ for all `z : ℝ`. -/
theorem abs_besselJ_nat_le_pow_div_factorial (n : ℕ) (z : ℝ) :
    |Real.besselJ n z| ≤ |z / 2| ^ n / (n.factorial : ℝ) := by
  have hpos : ∀ x : ℝ, 0 < x → |Real.besselJ n x| ≤ |x / 2| ^ n / (n.factorial : ℝ) := by
    intro x hx
    have h := Real.abs_besselJ_le_div_Gamma (ν := (n : ℝ)) (by linarith [n.cast_nonneg (α := ℝ)]) hx
    rwa [Real.rpow_natCast, Real.Gamma_nat_eq_factorial, ← abs_of_pos (half_pos hx)] at h
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hneg : Real.besselJ (n : ℤ) z = (-1 : ℝ) ^ (n : ℤ) * Real.besselJ (n : ℤ) (-z) := by
      simpa using Real.besselJ_int_neg (n : ℤ) (-z)
    have habs : |Real.besselJ n z| = |Real.besselJ n (-z)| := by
      simpa [Int.cast_natCast, abs_mul] using congrArg abs hneg
    rw [habs, show |z / 2| = |-z / 2| by rw [neg_div, abs_neg]]
    exact hpos (-z) (neg_pos.mpr hz)
  · rw [Real.besselJ_natCast_eq_pow_mul_besselJReduced]
    rcases n with _ | n
    · norm_num [Real.besselJReduced_zero]
    · simp
  · exact hpos z hz

/-- Small-argument asymptotic limit $\lim_{z \to 0^+} J_n(z) / (z / 2)^n = (n!)^{-1}$. -/
theorem tendsto_besselJ_div_pow_zero (n : ℕ) :
    Filter.Tendsto (fun z : ℝ ↦ Real.besselJ n z / (z / 2) ^ n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((n.factorial : ℝ)⁻¹)) := by
  have hcont : Continuous (fun z : ℝ ↦ Real.besselJReduced n (z ^ 2)) :=
    (Real.contDiff_besselJReduced n).continuous.comp (continuous_pow 2)
  have htend : Filter.Tendsto (fun z : ℝ ↦ Real.besselJReduced n (z ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((n.factorial : ℝ)⁻¹)) := by
    simpa [Real.besselJReduced_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  rw [Real.besselJ_natCast_eq_pow_mul_besselJReduced,
    mul_div_cancel_left₀ _ (pow_ne_zero n (half_pos hz).ne')]

/-- Even-order half-angle Bessel Fourier integral
$I_1(M, L) = \int_0^{2\pi} J_{2M}(B \sin(x / 2)) e^{-i L x}\,dx$. -/
def besselFourierCoeff (B : ℝ) (M L : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi),
    (Real.besselJ (2 * M : ℤ) (B * Real.sin (x / 2)) : ℂ) *
      Complex.exp (-Complex.I * (L : ℂ) * x)

/-- Definitional expansion of `besselFourierCoeff`. -/
theorem besselFourierCoeff_def (B : ℝ) (M L : ℤ) :
    besselFourierCoeff B M L =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ (2 * M : ℤ) (B * Real.sin (x / 2)) : ℂ) *
          Complex.exp (-Complex.I * (L : ℂ) * x) := by rfl

/-- Reciprocity identity exchanging order and Fourier mode in `besselFourierCoeff`:
$\int_0^{2\pi} J_{2M}(B \sin(x / 2)) e^{-i L x}\,dx =
\int_0^{2\pi} J_{2L}(B \sin t) e^{-i 2 M t}\,dt$. -/
theorem besselFourierCoeff_swap (B : ℝ) (M L : ℤ) :
    besselFourierCoeff B M L =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ (2 * L : ℤ) (B * Real.sin t) : ℂ) *
          Complex.exp (-Complex.I * (2 * M : ℤ) * t) := by
  rw [besselFourierCoeff_def]
  let g : ℝ → ℂ := fun s ↦ (Real.besselJ (2 * M : ℤ) (B * Real.sin s) : ℂ) *
    Complex.exp (-Complex.I * ((2 * L : ℤ) : ℂ) * s)
  have hmul2 : (∫ x in (0 : ℝ)..(2 * Real.pi),
      (Real.besselJ (2 * M : ℤ) (B * Real.sin (x / 2)) : ℂ) *
        Complex.exp (-Complex.I * (L : ℂ) * x)) = 2 * ∫ s in (0 : ℝ)..Real.pi, g s := by
    have hcomp := (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi)
      (f := fun x ↦ (Real.besselJ (2 * M : ℤ) (B * Real.sin (x / 2)) : ℂ) *
        Complex.exp (-Complex.I * (L : ℂ) * x)) (2 : ℝ)).symm
    rw [mul_zero, Complex.real_smul, Complex.ofReal_ofNat] at hcomp
    rw [hcomp]; congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by
      dsimp [g]; rw [mul_div_cancel_left₀ s two_ne_zero]; congr 2; push_cast; ring
  have hg_pi : ∀ s : ℝ, g (s + Real.pi) = g s := fun s ↦ by
    dsimp [g]
    have hb : Real.besselJ (2 * M : ℤ) (B * Real.sin (s + Real.pi)) =
        Real.besselJ (2 * M : ℤ) (B * Real.sin s) := by
      rw [Real.sin_add_pi, mul_neg, Real.besselJ_int_neg, (even_two_mul M).neg_one_zpow, one_mul]
    have he : Complex.exp (-Complex.I * ((2 * L : ℤ) : ℂ) * ((s + Real.pi : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((2 * L : ℤ) : ℂ) * (s : ℂ)) := by
      rw [show -Complex.I * ((2 * L : ℤ) : ℂ) * ((s + Real.pi : ℝ) : ℂ) =
          -Complex.I * ((2 * L : ℤ) : ℂ) * (s : ℂ) +
            ((-L : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hb, he]
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp ((Real.continuous_besselJ_int (2 * M)).comp (by fun_prop))).mul
      (by fun_prop)
  have hdouble : 2 * (∫ s in (0 : ℝ)..Real.pi, g s) = ∫ s in (0 : ℝ)..(2 * Real.pi), g s := by
    have hc := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := Real.pi)
    rw [zero_add, ← two_mul] at hc
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 Real.pi) (hg_cont.intervalIntegrable Real.pi (2 * Real.pi)),
      ← hc, intervalIntegral.integral_congr fun s _ ↦ hg_pi s, two_mul]
  rw [hmul2, hdouble]
  let K : ℝ → ℝ → ℂ := fun s t ↦ Complex.exp (Complex.I * (B : ℂ) * Real.sin s * Real.sin t -
    Complex.I * ((2 * M : ℤ) : ℂ) * t - Complex.I * ((2 * L : ℤ) : ℂ) * s)
  have hK_cont : Continuous K.uncurry := by
    change Continuous fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (B : ℂ) * Real.sin p.1 *
      Real.sin p.2 - Complex.I * ((2 * M : ℤ) : ℂ) * p.2 - Complex.I * ((2 * L : ℤ) : ℂ) * p.1)
    fun_prop
  have hK_int : IntegrableOn K.uncurry
      (uIoc (0 : ℝ) (2 * Real.pi) ×ˢ uIoc (0 : ℝ) (2 * Real.pi)) :=
    (hK_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hexpand : (∫ s in (0 : ℝ)..(2 * Real.pi), g s) = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi), K s t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [g, K]
    rw [besselJ_int_eq_integral_two_pi (2 * M) (B * Real.sin s), mul_assoc,
      ← intervalIntegral.integral_mul_const]
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexpand, MeasureTheory.intervalIntegral_intervalIntegral_swap hK_int,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [besselJ_int_eq_integral_two_pi (2 * L) (B * Real.sin t), mul_assoc,
    ← intervalIntegral.integral_mul_const]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ by
    dsimp [K]; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- `besselFourierCoeff B M L` has vanishing imaginary part for all `B : ℝ` and `M, L : ℤ`. -/
theorem besselFourierCoeff_im (B : ℝ) (M L : ℤ) :
    (besselFourierCoeff B M L).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [besselFourierCoeff_def, ← intervalIntegral.intervalIntegral_conj]
  let h : ℝ → ℂ := fun x ↦ (Real.besselJ (2 * M : ℤ) (B * Real.sin (x / 2)) : ℂ) *
    Complex.exp (-Complex.I * (L : ℂ) * x)
  have hrefl := intervalIntegral.integral_comp_sub_left h (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
  rw [sub_self, sub_zero] at hrefl
  rw [← hrefl]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  dsimp [h]
  have hs : B * Real.sin ((2 * Real.pi - x) / 2) = B * Real.sin (x / 2) := by
    rw [show (2 * Real.pi - x) / 2 = Real.pi - x / 2 by ring, Real.sin_pi_sub]
  have he : Complex.exp (-Complex.I * (L : ℂ) * ((2 * Real.pi - x : ℝ) : ℂ)) =
      conj (Complex.exp (-Complex.I * (L : ℂ) * (x : ℂ))) := by
    rw [← Complex.exp_conj, show -Complex.I * (L : ℂ) * ((2 * Real.pi - x : ℝ) : ℂ) =
        Complex.I * (L : ℂ) * (x : ℂ) + ((-L : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    congr 1; simp
  rw [map_mul, Complex.conj_ofReal, hs, he]

/-- Real cosine-integral formula for `besselFourierCoeff`:
$I_1(M, L) = \int_0^{2\pi} J_{2L}(B \sin t) \cos(2 M t)\,dt$. -/
theorem besselFourierCoeff_eq_cos_integral (B : ℝ) (M L : ℤ) :
    besselFourierCoeff B M L =
      ((∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ (2 * L : ℤ) (B * Real.sin t) * Real.cos (2 * M * t) : ℝ) : ℂ) := by
  apply Complex.ext _ (by simp [besselFourierCoeff_im])
  rw [Complex.ofReal_re, besselFourierCoeff_swap, ← RCLike.re_to_complex]
  have hcont : Continuous fun t : ℝ ↦ (Real.besselJ (2 * L : ℤ) (B * Real.sin t) : ℂ) *
      Complex.exp (-Complex.I * (2 * M : ℤ) * t) :=
    (Complex.continuous_ofReal.comp ((Real.continuous_besselJ_int (2 * L)).comp (by fun_prop))).mul
      (by fun_prop)
  rw [← intervalIntegral.intervalIntegral_re (hcont.intervalIntegrable 0 (2 * Real.pi))]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [RCLike.re_to_complex, Complex.re_ofReal_mul,
    show -Complex.I * ((2 * M : ℤ) : ℂ) * (t : ℂ) =
      ((-(2 * (M : ℝ) * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-! ### 2. Circulant and Toeplitz Matrices and Unitary DFT Diagonalization -/

/-- Discrete Fourier eigenvalue functional $\lambda_q(\mathtt{C}) =
\sum_{j=0}^{p-1} \mathtt{C}_{0,j} e^{-i j \theta_q}$ generated by the first row of `C`. -/
def circulantEig {p : ℕ} (C : Matrix (Fin p) (Fin p) ℂ) (q : Fin p) : ℂ :=
  ∑ j : Fin p, C ⟨0, q.pos⟩ j * Complex.exp (-Complex.I * (j.1 : ℂ) * (dirAngle p q.1 : ℂ))

/-- Definitional expansion of `circulantEig`. -/
theorem circulantEig_def {p : ℕ} (C : Matrix (Fin p) (Fin p) ℂ) (q : Fin p) :
    circulantEig C q =
      ∑ j : Fin p, C ⟨0, q.pos⟩ j * Complex.exp (-Complex.I * (j.1 : ℂ) * (dirAngle p q.1 : ℂ)) :=
  by rfl

/-- Discrete Fourier eigenvector $v_q = (e^{-i m \theta_q})_{m \in \mathrm{Fin}\,p}$. -/
def circulantEigvec {p : ℕ} (q : Fin p) : Fin p → ℂ :=
  fun m ↦ Complex.exp (-Complex.I * (m.1 : ℂ) * (dirAngle p q.1 : ℂ))

/-- Definitional expansion of `circulantEigvec`. -/
theorem circulantEigvec_def {p : ℕ} (q : Fin p) :
    circulantEigvec q = fun m ↦ Complex.exp (-Complex.I * (m.1 : ℂ) * (dirAngle p q.1 : ℂ)) :=
  by rfl

/-- Entrywise evaluation of `circulantEigvec`. -/
@[simp]
theorem circulantEigvec_apply {p : ℕ} (q m : Fin p) :
    circulantEigvec q m = Complex.exp (-Complex.I * (m.1 : ℂ) * (dirAngle p q.1 : ℂ)) := by rfl

/-- Normalized $p \times p$ unitary discrete Fourier matrix
$\mathtt{U}_{m, q} = p^{-1/2} e^{-i m \theta_q}$. -/
def unitaryDFT (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun m q ↦ ((Real.sqrt p : ℝ) : ℂ)⁻¹ * circulantEigvec q m

/-- Definitional expansion of `unitaryDFT`. -/
theorem unitaryDFT_def (p : ℕ) :
    unitaryDFT p = Matrix.of fun m q ↦ ((Real.sqrt p : ℝ) : ℂ)⁻¹ * circulantEigvec q m := by rfl

/-- Entrywise evaluation of `unitaryDFT`. -/
@[simp]
theorem unitaryDFT_apply (p : ℕ) (m q : Fin p) :
    unitaryDFT p m q = ((Real.sqrt p : ℝ) : ℂ)⁻¹ * circulantEigvec q m := by rfl

/-- Diagonal matrix $\Lambda(\mathtt{A}) = \mathrm{diag}(\lambda_0(\mathtt{A}), \dots,
\lambda_{p-1}(\mathtt{A}))$ of discrete Fourier eigenvalues. -/
def diagEigMatrix {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.diagonal (circulantEig A)

/-- Definitional expansion of `diagEigMatrix`. -/
theorem diagEigMatrix_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    diagEigMatrix A = Matrix.diagonal (circulantEig A) := by rfl

/-- Circulant matrix $\mathtt{U} \, \mathrm{diag}(d) \, \mathtt{U}^*$ synthesized from a prescribed
spectral vector `d : Fin p → ℂ`. -/
def spectralCirculant {p : ℕ} (d : Fin p → ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  unitaryDFT p * Matrix.diagonal d * (unitaryDFT p)ᴴ

/-- Definitional expansion of `spectralCirculant`. -/
theorem spectralCirculant_def {p : ℕ} (d : Fin p → ℂ) :
    spectralCirculant d = unitaryDFT p * Matrix.diagonal d * (unitaryDFT p)ᴴ := by rfl

/-- Modular index-difference characterization of circulant matrices: `C` is circulant if and only
if `C m ℓ = C i j` whenever `m - ℓ = i - j` in `Fin p`. -/
theorem isCirculantMatrix_iff_sub_eq {p : ℕ} [NeZero p] {R : Type*}
    (C : Matrix (Fin p) (Fin p) R) :
    IsCirculantMatrix C ↔ ∀ m ℓ i j : Fin p, m - ℓ = i - j → C m ℓ = C i j := by
  rw [isCirculantMatrix_iff]
  refine ⟨?_, fun h ↦ ⟨fun j ↦ C 0 j, ?_⟩⟩
  · rintro ⟨c, rfl⟩ m ℓ i j hsub
    have hneg : ℓ - m = j - i := by simpa only [neg_sub] using congrArg Neg.neg hsub
    simp [Matrix.rowCirculant_apply, hneg]
  · ext m ℓ; rw [Matrix.rowCirculant_apply]; exact h m ℓ 0 (ℓ - m) (by abel)

/-- Every circulant matrix is a Toeplitz matrix. -/
theorem IsCirculantMatrix.isToeplitz {p : ℕ} {R : Type*} {C : Matrix (Fin p) (Fin p) R}
    (hC : IsCirculantMatrix C) : C.IsToeplitz := by
  rw [isCirculantMatrix_iff] at hC
  rcases hC with ⟨c, rfl⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · intro i; exact Fin.elim0 i
  · have : NeZero p := ⟨hp.ne'⟩
    intro i j i' j' hij
    have hfin : (i : Fin p) + j' = i' + j :=
      Fin.ext (by simp only [Fin.val_add]; congr 1; omega)
    have hji : j - i = j' - i' := by
      calc j - i = (i' + j) - (i + i') := by abel
        _ = (i + j') - (i + i') := by rw [hfin]
        _ = j' - i' := by abel
    simp [Matrix.rowCirculant_apply, hji]

private def dftRoot (p : ℕ) : ℂ :=
  (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)))⁻¹

private lemma isPrimitiveRoot_dftRoot (p : ℕ) [NeZero p] : IsPrimitiveRoot (dftRoot p) p :=
  (Complex.isPrimitiveRoot_exp p (NeZero.ne p)).inv

private lemma dftRoot_pow_eq_one (p : ℕ) [NeZero p] : (dftRoot p) ^ p = 1 :=
  (isPrimitiveRoot_dftRoot p).pow_eq_one

private lemma circulantEigvec_eq_fourierMode {p : ℕ} (q : Fin p) :
    circulantEigvec q = PaperLib.Matrix.fourierMode (dftRoot p) q := by
  ext m
  rw [circulantEigvec_apply, PaperLib.Matrix.fourierMode_apply, dftRoot, dirAngle_def, inv_pow,
    ← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1; push_cast; ring

private lemma dftRoot_pow_mod {p : ℕ} [NeZero p] (n : ℕ) :
    (dftRoot p) ^ (n % p) = (dftRoot p) ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, dftRoot_pow_eq_one, one_pow, one_mul]

private lemma dftRoot_fin_add {p : ℕ} [NeZero p] (a b : Fin p) :
    (dftRoot p) ^ (a + b).1 = (dftRoot p) ^ a.1 * (dftRoot p) ^ b.1 := by
  rw [Fin.val_add, dftRoot_pow_mod, pow_add]

private lemma dftRoot_fin_mul {p : ℕ} [NeZero p] (a b : Fin p) :
    (dftRoot p) ^ (a * b).1 = (dftRoot p) ^ (a.1 * b.1) := by
  rw [Fin.val_mul, dftRoot_pow_mod]

private lemma fin_add_mul {p : ℕ} (a b c : Fin p) :
    (a + b) * c = a * c + b * c :=
  Fin.ext (by simp [Fin.val_add, Fin.val_mul, Nat.add_mul])

private lemma fin_neg_mul {p : ℕ} [NeZero p] (a b : Fin p) : (-a) * b = -(a * b) :=
  eq_neg_of_add_eq_zero_left (by rw [← fin_add_mul, neg_add_cancel]; apply Fin.ext; simp)

private lemma fin_mul_neg {p : ℕ} [NeZero p] (a b : Fin p) : a * (-b) = -(a * b) := by
  rw [mul_comm, fin_neg_mul, mul_comm]

private lemma star_dftRoot_pow {p : ℕ} [NeZero p] (a : Fin p) :
    star ((dftRoot p) ^ a.1) = (dftRoot p) ^ (-a).1 := by
  have hunit : star (dftRoot p) * dftRoot p = 1 := by
    have harg : -(2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) =
        ((-(2 * Real.pi / p) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [dftRoot, ← Complex.exp_neg, harg, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have h0 : conj (((-(2 * Real.pi / p) : ℝ) : ℂ) * Complex.I) +
        ((-(2 * Real.pi / p) : ℝ) : ℂ) * Complex.I = 0 := by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [h0, Complex.exp_zero]
  have h1 : star ((dftRoot p) ^ a.1) * (dftRoot p) ^ a.1 = 1 := by
    rw [star_pow, ← mul_pow, hunit, one_pow]
  have h2 : (dftRoot p) ^ (-a).1 * (dftRoot p) ^ a.1 = 1 := by
    rw [← dftRoot_fin_add, neg_add_cancel, Fin.val_zero, pow_zero]
  exact mul_right_cancel₀ (pow_ne_zero a.1 (by simp [dftRoot, Complex.exp_ne_zero]))
    (h1.trans h2.symm)

private lemma circulantEigvec_comm {p : ℕ} (q m : Fin p) :
    circulantEigvec q m = circulantEigvec m q := by
  simp only [circulantEigvec_apply, dirAngle_def]; congr 1; push_cast; ring

private lemma transpose_unitaryDFT (p : ℕ) : (unitaryDFT p)ᵀ = unitaryDFT p := by
  ext m q; rw [Matrix.transpose_apply, unitaryDFT_apply, unitaryDFT_apply, circulantEigvec_comm]

private lemma circulantEig_rowCirculant_eq_eval {p : ℕ} (c : Fin p → ℂ) (q : Fin p) :
    circulantEig (Matrix.rowCirculant c) q =
      (Matrix.circulantPoly c).eval ((dftRoot p) ^ q.1) := by
  have : NeZero p := ⟨q.pos.ne'⟩
  rw [circulantEig_def, Matrix.eval_circulantPoly]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change Matrix.rowCirculant c 0 j * _ = _
  rw [Matrix.rowCirculant_row_zero, ← pow_mul, mul_comm q.1 j.1]
  congr 1
  simpa [PaperLib.Matrix.fourierMode_apply] using congrFun (circulantEigvec_eq_fourierMode q) j

private lemma unitaryDFT_mul_conjTranspose_term {p : ℕ} [NeZero p] (m ℓ q : Fin p) :
    unitaryDFT p m q * (unitaryDFT p)ᴴ q ℓ = (p : ℂ)⁻¹ * (dftRoot p) ^ ((m - ℓ) * q).1 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hsqrt_sq : (((Real.sqrt p : ℝ) : ℂ)⁻¹) * (((Real.sqrt p : ℝ) : ℂ)⁻¹) = (p : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hp_pos.le, Complex.ofReal_natCast]
  have hstar_s : star (((Real.sqrt p : ℝ) : ℂ)⁻¹) = ((Real.sqrt p : ℝ) : ℂ)⁻¹ := by simp
  rw [Matrix.conjTranspose_apply, unitaryDFT_apply, unitaryDFT_apply, star_mul', hstar_s,
    congrFun (circulantEigvec_eq_fourierMode q) m, congrFun (circulantEigvec_eq_fourierMode q) ℓ,
    PaperLib.Matrix.fourierMode_apply, PaperLib.Matrix.fourierMode_apply, ← dftRoot_fin_mul m q,
    ← dftRoot_fin_mul ℓ q, star_dftRoot_pow, ← fin_neg_mul]
  calc (((Real.sqrt p : ℝ) : ℂ)⁻¹ * (dftRoot p) ^ (m * q).1) *
        (((Real.sqrt p : ℝ) : ℂ)⁻¹ * (dftRoot p) ^ ((-ℓ) * q).1)
      = ((((Real.sqrt p : ℝ) : ℂ)⁻¹) * (((Real.sqrt p : ℝ) : ℂ)⁻¹)) *
          ((dftRoot p) ^ (m * q).1 * (dftRoot p) ^ ((-ℓ) * q).1) := by ring
    _ = (p : ℂ)⁻¹ * (dftRoot p) ^ ((m - ℓ) * q).1 := by
        rw [hsqrt_sq, ← dftRoot_fin_add, ← fin_add_mul, ← sub_eq_add_neg]

/-- Right orthogonality $\mathtt{U} \mathtt{U}^* = I_p$ of `unitaryDFT`. -/
@[simp]
theorem unitaryDFT_mul_conjTranspose_self (p : ℕ) [NeZero p] :
    unitaryDFT p * (unitaryDFT p)ᴴ = 1 := by
  ext m ℓ
  rw [Matrix.mul_apply]
  have hterm : ∀ q : Fin p, unitaryDFT p m q * (unitaryDFT p)ᴴ q ℓ =
      (p : ℂ)⁻¹ * PaperLib.Matrix.fourierMode (dftRoot p) (m - ℓ) q := fun q ↦ by
    rw [unitaryDFT_mul_conjTranspose_term, mul_comm (m - ℓ) q, dftRoot_fin_mul,
      PaperLib.Matrix.fourierMode_apply]
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hmℓ : m = ℓ
  · subst hmℓ; simp [sub_self, PaperLib.Matrix.fourierMode_apply, NeZero.ne p]
  · rw [PaperLib.Matrix.sum_fourierMode_eq_zero (isPrimitiveRoot_dftRoot p) (sub_ne_zero.mpr hmℓ),
      mul_zero, Matrix.one_apply_ne hmℓ]

/-- The normalized discrete Fourier matrix `unitaryDFT p` belongs to the unitary group. -/
theorem unitaryDFT_mem_unitaryGroup (p : ℕ) [NeZero p] :
    unitaryDFT p ∈ Matrix.unitaryGroup (Fin p) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (unitaryDFT_mul_conjTranspose_self p)

/-- Left orthogonality $\mathtt{U}^* \mathtt{U} = I_p$ of `unitaryDFT`. -/
@[simp]
theorem conjTranspose_unitaryDFT_mul_self (p : ℕ) [NeZero p] :
    (unitaryDFT p)ᴴ * unitaryDFT p = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (unitaryDFT_mem_unitaryGroup p)

/-- Eigenvector equation $\mathtt{C} v_q = \lambda_q(\mathtt{C}) v_q$ for every circulant matrix
`C` and Fourier mode `q`. -/
theorem IsCirculantMatrix.mulVec_circulantEigvec {p : ℕ} {C : Matrix (Fin p) (Fin p) ℂ}
    (hC : IsCirculantMatrix C) (q : Fin p) :
    C *ᵥ circulantEigvec q = circulantEig C q • circulantEigvec q := by
  have : NeZero p := ⟨q.pos.ne'⟩
  rw [isCirculantMatrix_iff] at hC
  rcases hC with ⟨c, rfl⟩
  have hpow : ((dftRoot p) ^ q.1) ^ p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, dftRoot_pow_eq_one, one_pow]
  have hvec : (fun m : Fin p ↦ ((dftRoot p) ^ q.1) ^ m.1) = circulantEigvec q := by
    ext m
    rw [circulantEigvec_eq_fourierMode, PaperLib.Matrix.fourierMode_apply, ← pow_mul, mul_comm]
  simpa only [hvec, circulantEig_rowCirculant_eq_eval] using Matrix.rowCirculant_mulVec_pow hpow c

private lemma IsCirculantMatrix.mul_unitaryDFT {p : ℕ} {C : Matrix (Fin p) (Fin p) ℂ}
    (hC : IsCirculantMatrix C) :
    C * unitaryDFT p = unitaryDFT p * diagEigMatrix C := by
  ext m q
  have h := congrFun (hC.mulVec_circulantEigvec q) m
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  rw [diagEigMatrix_def, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, unitaryDFT_apply]
  calc ∑ j : Fin p, C m j * (((Real.sqrt p : ℝ) : ℂ)⁻¹ * circulantEigvec q j)
      = ((Real.sqrt p : ℝ) : ℂ)⁻¹ * ∑ j : Fin p, C m j * circulantEigvec q j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ((Real.sqrt p : ℝ) : ℂ)⁻¹ * circulantEigvec q m * circulantEig C q := by rw [h]; ring

/-- Spectral decomposition $\mathtt{C} = \mathtt{U} \Lambda(\mathtt{C}) \mathtt{U}^*$ of any
circulant matrix `C`. -/
theorem IsCirculantMatrix.eq_spectralCirculant {p : ℕ} [NeZero p]
    {C : Matrix (Fin p) (Fin p) ℂ} (hC : IsCirculantMatrix C) :
    C = spectralCirculant (circulantEig C) := by
  calc C = C * (unitaryDFT p * (unitaryDFT p)ᴴ) := by
          rw [unitaryDFT_mul_conjTranspose_self, mul_one]
    _ = (C * unitaryDFT p) * (unitaryDFT p)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = spectralCirculant (circulantEig C) := by
          rw [hC.mul_unitaryDFT, diagEigMatrix_def, spectralCirculant_def]

private lemma transpose_spectralCirculant {p : ℕ} (d : Fin p → ℂ) :
    (spectralCirculant d)ᵀ = (unitaryDFT p)ᴴ * Matrix.diagonal d * unitaryDFT p := by
  have hU : ((unitaryDFT p)ᴴ)ᵀ = (unitaryDFT p)ᴴ := by
    ext m q
    rw [Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      unitaryDFT_apply, unitaryDFT_apply, circulantEigvec_comm]
  rw [spectralCirculant_def, Matrix.transpose_mul, Matrix.transpose_mul, hU,
    Matrix.diagonal_transpose, transpose_unitaryDFT, Matrix.mul_assoc]

/-- Symmetric circulant spectral decomposition $\mathtt{C} = \mathtt{U}^* \Lambda(\mathtt{C})
\mathtt{U}$. -/
theorem IsCirculantMatrix.eq_conjTranspose_mul_diagEigMatrix_mul_of_isSymm {p : ℕ} [NeZero p]
    {C : Matrix (Fin p) (Fin p) ℂ} (hC : IsCirculantMatrix C) (hsym : C.IsSymm) :
    C = (unitaryDFT p)ᴴ * diagEigMatrix C * unitaryDFT p := by
  conv_lhs => rw [← hsym.eq, hC.eq_spectralCirculant, transpose_spectralCirculant]
  rw [diagEigMatrix_def]

private lemma spectralCirculant_apply_formula {p : ℕ} [NeZero p] (d : Fin p → ℂ) (m ℓ : Fin p) :
    spectralCirculant d m ℓ = (p : ℂ)⁻¹ * ∑ q : Fin p, d q * (dftRoot p) ^ ((m - ℓ) * q).1 := by
  rw [spectralCirculant_def, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.mul_diagonal]
  linear_combination d q * unitaryDFT_mul_conjTranspose_term m ℓ q

/-- Every matrix of the form `spectralCirculant d` is circulant. -/
theorem isCirculantMatrix_spectralCirculant {p : ℕ} [NeZero p] (d : Fin p → ℂ) :
    IsCirculantMatrix (spectralCirculant d) := by
  rw [isCirculantMatrix_iff_sub_eq]
  intro m ℓ i j hsub
  rw [spectralCirculant_apply_formula, spectralCirculant_apply_formula, hsub]

/-- The discrete Fourier eigenvalues of `spectralCirculant d` recover `d`. -/
@[simp]
theorem circulantEig_spectralCirculant {p : ℕ} [NeZero p] (d : Fin p → ℂ) (q : Fin p) :
    circulantEig (spectralCirculant d) q = d q := by
  have h1 : spectralCirculant d * unitaryDFT p = unitaryDFT p * Matrix.diagonal d := by
    rw [spectralCirculant_def, Matrix.mul_assoc, conjTranspose_unitaryDFT_mul_self, mul_one]
  have h2 := (isCirculantMatrix_spectralCirculant d).mul_unitaryDFT
  have heq : Matrix.diagonal (circulantEig (spectralCirculant d)) = Matrix.diagonal d := by
    calc Matrix.diagonal (circulantEig (spectralCirculant d))
        = ((unitaryDFT p)ᴴ * unitaryDFT p) * diagEigMatrix (spectralCirculant d) := by
            rw [conjTranspose_unitaryDFT_mul_self, one_mul, diagEigMatrix_def]
      _ = (unitaryDFT p)ᴴ * (spectralCirculant d * unitaryDFT p) := by rw [Matrix.mul_assoc, ← h2]
      _ = Matrix.diagonal d := by
            rw [h1, ← Matrix.mul_assoc, conjTranspose_unitaryDFT_mul_self, one_mul]
  simpa using congrArg (fun M ↦ M q q) heq

/-- Multiplication of `spectralCirculant` matrices multiplies their spectral vectors pointwise. -/
theorem spectralCirculant_mul {p : ℕ} [NeZero p] (d₁ d₂ : Fin p → ℂ) :
    spectralCirculant d₁ * spectralCirculant d₂ = spectralCirculant (d₁ * d₂) := by
  simp only [spectralCirculant_def, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (unitaryDFT p)ᴴ, conjTranspose_unitaryDFT_mul_self, one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal d₁), Matrix.diagonal_mul_diagonal]
  rfl

/-- Conjugate transpose of `spectralCirculant d` conjugates the spectral vector pointwise. -/
theorem spectralCirculant_conjTranspose {p : ℕ} (d : Fin p → ℂ) :
    (spectralCirculant d)ᴴ = spectralCirculant (fun q ↦ star (d q)) := by
  rw [spectralCirculant_def, spectralCirculant_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.mul_assoc]
  rfl

/-- Nonsingular inverse of `spectralCirculant d` when all spectral entries are nonzero. -/
theorem inv_spectralCirculant {p : ℕ} [NeZero p] {d : Fin p → ℂ} (hd : ∀ q : Fin p, d q ≠ 0) :
    (spectralCirculant d)⁻¹ = spectralCirculant d⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [spectralCirculant_mul, show d * d⁻¹ = 1 from funext fun q ↦ mul_inv_cancel₀ (hd q),
    spectralCirculant_def, show (1 : Fin p → ℂ) = fun _ ↦ 1 by rfl, Matrix.diagonal_one,
    mul_one, unitaryDFT_mul_conjTranspose_self]

/-- Nonsingular inverse of a symmetric circulant matrix $\mathtt{C}^{-1} = \mathtt{U}^*
\Lambda(\mathtt{C})^{-1} \mathtt{U}$ when all eigenvalues are nonzero. -/
theorem IsCirculantMatrix.inv_eq_conjTranspose_mul_inv_diagEigMatrix_mul_of_isSymm {p : ℕ}
    [NeZero p] {C : Matrix (Fin p) (Fin p) ℂ} (hC : IsCirculantMatrix C) (hsym : C.IsSymm)
    (heig : ∀ q : Fin p, circulantEig C q ≠ 0) :
    C⁻¹ = (unitaryDFT p)ᴴ * (diagEigMatrix C)⁻¹ * unitaryDFT p := by
  have hdiag : (diagEigMatrix C)⁻¹ = Matrix.diagonal (circulantEig C)⁻¹ := by
    rw [diagEigMatrix_def]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal,
      show (fun i ↦ circulantEig C i * (circulantEig C)⁻¹ i) = fun _ ↦ 1 from
        funext fun q ↦ mul_inv_cancel₀ (heig q), Matrix.diagonal_one]
  have hC_inv : C⁻¹ = spectralCirculant (circulantEig C)⁻¹ := by
    conv_lhs => rw [hC.eq_spectralCirculant]
    exact inv_spectralCirculant heig
  have hsym_inv : (spectralCirculant (circulantEig C)⁻¹).IsSymm := by
    rw [← hC_inv, Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsym.eq]
  rw [hC_inv, ← hsym_inv.eq, transpose_spectralCirculant, hdiag]

/-- Characteristic polynomial factorization $\det(X I_p - \mathtt{C}) =
\prod_{q \in \mathrm{Fin}\,p} (X - \lambda_q(\mathtt{C}))$ of a circulant matrix. -/
theorem charpoly_eq_prod_circulantEig {p : ℕ} [NeZero p] {C : Matrix (Fin p) (Fin p) ℂ}
    (hC : IsCirculantMatrix C) :
    C.charpoly = ∏ q : Fin p, (Polynomial.X - Polynomial.C (circulantEig C q)) := by
  rw [isCirculantMatrix_iff] at hC
  rcases hC with ⟨c, rfl⟩
  rw [PaperLib.Matrix.charpoly_rowCirculant c (isPrimitiveRoot_dftRoot p)]
  exact Finset.prod_congr rfl fun q _ ↦ by rw [circulantEig_rowCirculant_eq_eval]

/-- Multiset of characteristic roots of a circulant matrix equals the image of `circulantEig C`. -/
theorem roots_charpoly_eq_map_circulantEig {p : ℕ} [NeZero p] {C : Matrix (Fin p) (Fin p) ℂ}
    (hC : IsCirculantMatrix C) :
    C.charpoly.roots = Finset.univ.val.map (circulantEig C) := by
  rw [charpoly_eq_prod_circulantEig hC]
  exact Polynomial.roots_prod_X_sub_C_map Finset.univ (circulantEig C)

/-- Exactness of the $p$-point discrete Fourier quadrature rule on any Fourier mode $e^{i j x}$
satisfying the non-aliasing condition $|j - q| < p$. -/
theorem dft_quadrature_exact_mode {p : ℕ} [NeZero p] (j : ℤ) (q : Fin p)
    (hjq : |j - (q.1 : ℤ)| < (p : ℤ)) :
    ∑ r : Fin p, Complex.exp (Complex.I * (j : ℂ) * (dirAngle p r.1 : ℂ)) *
        Complex.exp (-Complex.I * (q.1 : ℂ) * (dirAngle p r.1 : ℂ)) =
      ((p : ℝ) / (2 * Real.pi) : ℂ) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (j : ℂ) * x) * Complex.exp (-Complex.I * (q.1 : ℂ) * x) := by
  set k : ℤ := j - (q.1 : ℤ)
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hk : k = 0
  · have hj_eq : (j : ℂ) = (q.1 : ℂ) := by exact_mod_cast sub_eq_zero.mp hk
    have h1 : ∀ y : ℂ, Complex.exp (Complex.I * (q.1 : ℂ) * y) *
        Complex.exp (-Complex.I * (q.1 : ℂ) * y) = 1 := fun y ↦ by rw [← Complex.exp_add]; simp
    rw [hj_eq]; simp_rw [h1]; simp [Complex.real_smul, hpiC]
  · have hIk : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let z : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (p : ℂ))
    have hz_pow : z ^ p = 1 := by
      rw [← Complex.exp_nat_mul, show (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
        (p : ℂ)) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by field_simp [hpC],
        Complex.exp_int_mul_two_pi_mul_I]
    have hz_ne_one : z ≠ 1 := fun hz1 ↦ by
      rcases Complex.exp_eq_one_iff.mp hz1 with ⟨m, hm⟩
      have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hpiC) Complex.I_ne_zero
      have hkm : (k : ℂ) = ((m * (p : ℤ) : ℤ) : ℂ) := by
        push_cast; apply mul_left_cancel₀ h2piI
        calc 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
            = (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (p : ℂ)) * (p : ℂ) := by field_simp [hpC]
          _ = 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (p : ℂ)) := by rw [hm]; ring
      have hkmZ : k = m * (p : ℤ) := Int.cast_injective hkm
      have hp_le : (p : ℤ) ≤ |k| := by
        rw [hkmZ, abs_mul, abs_of_nonneg (a := (p : ℤ)) (Nat.cast_nonneg p)]
        exact le_mul_of_one_le_left (Nat.cast_nonneg p)
          (Int.one_le_abs fun hm0 ↦ hk (by simp [hkmZ, hm0]))
      omega
    have hsum : (∑ r : Fin p, Complex.exp (Complex.I * (j : ℂ) * (dirAngle p r.1 : ℂ)) *
        Complex.exp (-Complex.I * (q.1 : ℂ) * (dirAngle p r.1 : ℂ))) = 0 := by
      have hterm : ∀ r : Fin p, Complex.exp (Complex.I * (j : ℂ) * (dirAngle p r.1 : ℂ)) *
          Complex.exp (-Complex.I * (q.1 : ℂ) * (dirAngle p r.1 : ℂ)) = z ^ r.1 := fun r ↦ by
        rw [← Complex.exp_add, dirAngle_def]; dsimp [z]; rw [← Complex.exp_nat_mul]
        congr 1; dsimp [k]; push_cast; ring
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ z ^ r), geom_sum_eq hz_ne_one, hz_pow, sub_self,
        zero_div]
    have hint : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (j : ℂ) * x) * Complex.exp (-Complex.I * (q.1 : ℂ) * x)) = 0 := by
      let F : ℝ → ℂ := fun x ↦ (Complex.I * (k : ℂ))⁻¹ * Complex.exp (Complex.I * (k : ℂ) * x)
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F
          (Complex.exp (Complex.I * (j : ℂ) * x) * Complex.exp (-Complex.I * (q.1 : ℂ) * x)) x := by
        intro x _
        have hd1 : HasDerivAt (fun y : ℝ ↦ Complex.I * (k : ℂ) * (y : ℂ))
            (Complex.I * (k : ℂ)) x := by
          simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (k : ℂ))
        refine (((Complex.hasDerivAt_exp _).comp x hd1).const_mul
          (Complex.I * (k : ℂ))⁻¹).congr_deriv ?_
        have hcancel : (Complex.I * (k : ℂ))⁻¹ *
            (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (Complex.I * (k : ℂ))) =
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by field_simp [hIk]
        rw [hcancel, ← Complex.exp_add]; congr 1; dsimp [k]; push_cast; ring
      have hcont : Continuous (fun x : ℝ ↦
          Complex.exp (Complex.I * (j : ℂ) * x) * Complex.exp (-Complex.I * (q.1 : ℂ) * x)) := by
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
      dsimp [F]
      rw [show Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
      simp
    rw [hsum, hint, mul_zero]

/-! ### 3. Real and Real-Symmetric Circulant Eigenvalue Structure -/

/-- A circulant matrix has real entries if and only if $\lambda_0(\mathtt{C}) \in \mathbb{R}$ and
$\lambda_q(\mathtt{C}) = \overline{\lambda_{-q}(\mathtt{C})}$ for all `q : Fin p`. -/
theorem real_entries_iff_circulantEig_conj_neg {p : ℕ} [NeZero p]
    {C : Matrix (Fin p) (Fin p) ℂ} (hC : IsCirculantMatrix C) :
    (∀ m ℓ : Fin p, (C m ℓ).im = 0) ↔
      (circulantEig C ⟨0, NeZero.pos p⟩).im = 0 ∧
        ∀ q : Fin p, circulantEig C q = star (circulantEig C (-q)) := by
  constructor
  · intro hreal
    have hconj : ∀ q : Fin p, circulantEig C q = star (circulantEig C (-q)) := fun q ↦ by
      rw [circulantEig_def, circulantEig_def, star_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change C 0 j * circulantEigvec q j = star (C 0 j * circulantEigvec (-q) j)
      rw [star_mul', show star (C 0 j) = C 0 j from Complex.conj_eq_iff_im.mpr (hreal 0 j),
        congrFun (circulantEigvec_eq_fourierMode q) j,
        congrFun (circulantEigvec_eq_fourierMode (-q)) j,
        PaperLib.Matrix.fourierMode_apply, PaperLib.Matrix.fourierMode_apply,
        ← dftRoot_fin_mul j q, ← dftRoot_fin_mul j (-q), star_dftRoot_pow,
        fin_mul_neg, neg_neg]
    refine ⟨?_, hconj⟩
    have h0 := hconj 0; rw [neg_zero] at h0
    exact Complex.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using h0.symm)
  · rintro ⟨_, hconj⟩ m ℓ
    rw [← Complex.conj_eq_iff_im, ← RCLike.star_def]
    have hmℓ := congrArg (fun M ↦ M m ℓ) hC.eq_spectralCirculant
    have hstar_p : star ((p : ℂ)⁻¹) = (p : ℂ)⁻¹ := by simp
    rw [hmℓ, spectralCirculant_apply_formula, star_mul', hstar_p, star_sum]
    congr 1
    have hterm : ∀ q : Fin p, star (circulantEig C q * (dftRoot p) ^ ((m - ℓ) * q).1) =
        circulantEig C (-q) * (dftRoot p) ^ ((m - ℓ) * (-q)).1 := fun q ↦ by
      have h := congrArg star (hconj q); rw [star_star] at h
      rw [star_mul', star_dftRoot_pow, ← fin_mul_neg, h]
    simp_rw [hterm]
    exact Fintype.sum_equiv (Equiv.neg (Fin p)) _ _ fun _ ↦ rfl

/-- For any symmetric circulant matrix `C`, the eigenvalues satisfy
$\lambda_q(\mathtt{C}) = \lambda_{-q}(\mathtt{C})$. -/
theorem IsCirculantMatrix.circulantEig_eq_neg_of_isSymm {p : ℕ} [NeZero p]
    {C : Matrix (Fin p) (Fin p) ℂ} (hC : IsCirculantMatrix C) (hsym : C.IsSymm) (q : Fin p) :
    circulantEig C q = circulantEig C (-q) := by
  rw [isCirculantMatrix_iff] at hC
  rcases hC with ⟨c, rfl⟩
  have hc_even : ∀ j : Fin p, c (-j) = c j := fun j ↦ by
    have h := congrArg (fun M ↦ M j 0) hsym.eq
    simpa [Matrix.transpose_apply, Matrix.rowCirculant_apply] using h.symm
  rw [circulantEig_def, circulantEig_def]
  have hterm : ∀ j : Fin p,
      Matrix.rowCirculant c ⟨0, (-q).pos⟩ j * circulantEigvec (-q) j =
        Matrix.rowCirculant c ⟨0, q.pos⟩ (-j) * circulantEigvec q (-j) := fun j ↦ by
    change Matrix.rowCirculant c 0 j * _ = Matrix.rowCirculant c 0 (-j) * _
    rw [Matrix.rowCirculant_row_zero, Matrix.rowCirculant_row_zero, hc_even,
      congrFun (circulantEigvec_eq_fourierMode (-q)) j,
      congrFun (circulantEigvec_eq_fourierMode q) (-j),
      PaperLib.Matrix.fourierMode_apply, PaperLib.Matrix.fourierMode_apply,
      ← dftRoot_fin_mul j (-q), ← dftRoot_fin_mul (-j) q, fin_mul_neg, fin_neg_mul]
  symm
  change ∑ j : Fin p, Matrix.rowCirculant c ⟨0, (-q).pos⟩ j * circulantEigvec (-q) j =
    ∑ j : Fin p, Matrix.rowCirculant c ⟨0, q.pos⟩ j * circulantEigvec q j
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.neg (Fin p)) _ _ fun _ ↦ rfl

/-- Every eigenvalue of a real symmetric circulant matrix is real. -/
theorem IsCirculantMatrix.circulantEig_im_eq_zero_of_real_isSymm {p : ℕ} [NeZero p]
    {C : Matrix (Fin p) (Fin p) ℂ} (hC : IsCirculantMatrix C)
    (hreal : ∀ m ℓ : Fin p, (C m ℓ).im = 0) (hsym : C.IsSymm) (q : Fin p) :
    (circulantEig C q).im = 0 := by
  have hconj := ((real_entries_iff_circulantEig_conj_neg hC).mp hreal).2 q
  rw [← hC.circulantEig_eq_neg_of_isSymm hsym q] at hconj
  exact Complex.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using hconj.symm)

private lemma even_card_filter_neg_ne {p : ℕ} (S : Finset (Fin p))
    (hS : ∀ q ∈ S, -q ∈ S) : Even (S.filter (fun q : Fin p ↦ -q ≠ q)).card := by
  let N := S.filter (fun q : Fin p ↦ -q ≠ q)
  let N₁ := N.filter (fun q : Fin p ↦ q.1 < (-q).1)
  let N₂ := N.filter (fun q : Fin p ↦ ¬ q.1 < (-q).1)
  have hsum : N₁.card + N₂.card = N.card :=
    Finset.card_filter_add_card_filter_not (fun q : Fin p ↦ q.1 < (-q).1)
  have hbij : N₁.card = N₂.card := by
    refine Finset.card_bij (fun q _ ↦ -q) ?_ (fun _ _ _ _ heq ↦ neg_inj.mp heq) ?_
    · intro q hq; simp only [N₁, N₂, N, Finset.mem_filter, neg_neg] at hq ⊢
      exact ⟨⟨hS q hq.1.1, hq.1.2.symm⟩, by omega⟩
    · intro r hr; refine ⟨-r, ?_, neg_neg r⟩
      simp only [N₁, N₂, N, Finset.mem_filter, neg_neg] at hr ⊢
      exact ⟨⟨hS r hr.1.1, hr.1.2.symm⟩,
        have : r.1 ≠ (-r).1 := fun hv ↦ hr.1.2 (Fin.ext hv).symm; by omega⟩
  change Even N.card; rw [← hsum, ← hbij]; exact ⟨N₁.card, rfl⟩

private lemma fin_neg_eq_self_iff {p : ℕ} [NeZero p] (q : Fin p) :
    -q = q ↔ q.1 = 0 ∨ 2 * q.1 = p := by
  rw [neg_eq_iff_add_eq_zero, Fin.ext_iff, Fin.val_add, Fin.val_zero]
  refine ⟨fun hmod ↦ ?_, fun h ↦ h.elim (fun h0 ↦ by simp [h0])
    (fun hp2 ↦ by rw [show q.1 + q.1 = p by omega, Nat.mod_self])⟩
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hmod
  rcases c with _ | _ | c
  · left; omega
  · right; omega
  · exfalso
    rw [show p * (c + 2) = p * c + 2 * p by ring] at hc
    have : 0 ≤ p * c := Nat.zero_le _
    omega

private lemma roots_count_eq_fixed_add_even {p : ℕ} [NeZero p] {C : Matrix (Fin p) (Fin p) ℂ}
    (hC : IsCirculantMatrix C) (hsym : C.IsSymm) (μ : ℂ) :
    ∃ m : ℕ, Even m ∧ C.charpoly.roots.count μ =
      ((Finset.univ.filter (fun q : Fin p ↦ -q = q)).filter
        (fun q : Fin p ↦ circulantEig C q = μ)).card + m := by
  let S := Finset.univ.filter (fun q : Fin p ↦ circulantEig C q = μ)
  have hS : ∀ q ∈ S, -q ∈ S := fun q hq ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rwa [← hC.circulantEig_eq_neg_of_isSymm hsym q]
  refine ⟨(S.filter (fun q : Fin p ↦ -q ≠ q)).card, even_card_filter_neg_ne S hS, ?_⟩
  rw [roots_charpoly_eq_map_circulantEig hC, Multiset.count_map]
  have heq : (Finset.univ.val.filter fun q : Fin p ↦ μ = circulantEig C q) = S.val := by
    rw [Finset.filter_val]; congr 1; ext q; exact eq_comm
  have hcomm : S.filter (fun q : Fin p ↦ -q = q) =
      (Finset.univ.filter (fun q : Fin p ↦ -q = q)).filter
        (fun q : Fin p ↦ circulantEig C q = μ) := by
    ext q; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  rw [heq, ← Finset.card_def,
    ← Finset.card_filter_add_card_filter_not (s := S) (fun q : Fin p ↦ -q = q), hcomm]

/-- Multiplicity parity for a symmetric circulant matrix of odd order `p`:
$\lambda_0(\mathtt{C})$ has odd algebraic multiplicity, and every other complex scalar has even
algebraic multiplicity. -/
theorem IsCirculantMatrix.roots_count_parity_of_isSymm_odd {p : ℕ} [NeZero p] (hp : Odd p)
    {C : Matrix (Fin p) (Fin p) ℂ} (hC : IsCirculantMatrix C) (hsym : C.IsSymm) :
    Odd (C.charpoly.roots.count (circulantEig C ⟨0, NeZero.pos p⟩)) ∧
      ∀ μ : ℂ, μ ≠ circulantEig C ⟨0, NeZero.pos p⟩ → Even (C.charpoly.roots.count μ) := by
  let q₀ : Fin p := ⟨0, NeZero.pos p⟩
  have hfix : Finset.univ.filter (fun q : Fin p ↦ -q = q) = {q₀} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fin_neg_eq_self_iff,
      Finset.mem_singleton]
    rcases hp with ⟨k, rfl⟩
    exact ⟨fun h ↦ h.elim (fun h0 ↦ Fin.ext h0) (fun hp2 ↦ by omega),
      fun h ↦ Or.inl (by subst h; rfl)⟩
  constructor
  · obtain ⟨m, hm, hc⟩ := roots_count_eq_fixed_add_even hC hsym (circulantEig C q₀)
    rw [hc, hfix]
    simp only [Finset.filter_singleton, ↓reduceIte, Finset.card_singleton, add_comm 1 m]
    exact hm.add_one
  · intro μ hμ
    have hμ' : circulantEig C q₀ ≠ μ := hμ.symm
    obtain ⟨m, hm, hc⟩ := roots_count_eq_fixed_add_even hC hsym μ
    rw [hc, hfix]
    simp only [Finset.filter_singleton, hμ', ↓reduceIte, Finset.card_empty, zero_add]
    exact hm

/-- Multiplicity parity for a symmetric circulant matrix of even order `p`: every scalar distinct
from $\lambda_0(\mathtt{C})$ and $\lambda_{p/2}(\mathtt{C})$ has even algebraic multiplicity, and
either $\lambda_0(\mathtt{C}) = \lambda_{p/2}(\mathtt{C})$ (zero odd-multiplicity eigenvalues) or
$\lambda_0(\mathtt{C}) \ne \lambda_{p/2}(\mathtt{C})$ (precisely those two eigenvalues have odd
algebraic multiplicity). -/
theorem IsCirculantMatrix.roots_count_parity_of_isSymm_even {p : ℕ} [NeZero p] (hp : Even p)
    {C : Matrix (Fin p) (Fin p) ℂ} (hC : IsCirculantMatrix C) (hsym : C.IsSymm) :
    let q₀ : Fin p := ⟨0, NeZero.pos p⟩
    let q_half : Fin p := ⟨p / 2, Nat.div_lt_self (NeZero.pos p) (by decide)⟩
    (∀ μ : ℂ, μ ≠ circulantEig C q₀ → μ ≠ circulantEig C q_half →
      Even (C.charpoly.roots.count μ)) ∧
      ((circulantEig C q₀ = circulantEig C q_half ∧
          ∀ μ : ℂ, Even (C.charpoly.roots.count μ)) ∨
        (circulantEig C q₀ ≠ circulantEig C q_half ∧
          Odd (C.charpoly.roots.count (circulantEig C q₀)) ∧
          Odd (C.charpoly.roots.count (circulantEig C q_half)))) := by
  let q₀ : Fin p := ⟨0, NeZero.pos p⟩
  let q_half : Fin p := ⟨p / 2, Nat.div_lt_self (NeZero.pos p) (by decide)⟩
  have hq_ne : q₀ ≠ q_half := fun heq ↦ by
    have hv := congrArg Fin.val heq; dsimp [q₀, q_half] at hv; rcases hp with ⟨k, rfl⟩; omega
  have hfix : Finset.univ.filter (fun q : Fin p ↦ -q = q) = {q₀, q_half} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fin_neg_eq_self_iff,
      Finset.mem_insert, Finset.mem_singleton]
    rcases hp with ⟨k, rfl⟩
    exact ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl (Fin.ext h0))
      (fun hp2 ↦ Or.inr (Fin.ext (by dsimp [q_half]; omega))),
      fun h ↦ h.elim (fun h0 ↦ Or.inl (by subst h0; rfl))
        (fun hh ↦ Or.inr (by subst hh; dsimp [q_half]; omega))⟩
  have hother : ∀ μ : ℂ, μ ≠ circulantEig C q₀ → μ ≠ circulantEig C q_half →
      Even (C.charpoly.roots.count μ) := fun μ hμ0 hμh ↦ by
    obtain ⟨m, hm, hc⟩ := roots_count_eq_fixed_add_even hC hsym μ
    rw [hc, hfix]
    simp only [Finset.filter_insert, Finset.filter_singleton, hμ0.symm, hμh.symm, ↓reduceIte,
      Finset.card_empty, zero_add]
    exact hm
  refine ⟨hother, ?_⟩
  by_cases heig_eq : circulantEig C q₀ = circulantEig C q_half
  · refine Or.inl ⟨heig_eq, fun μ ↦ ?_⟩
    by_cases hμ0 : μ = circulantEig C q₀
    · subst hμ0
      obtain ⟨m, hm, hc⟩ := roots_count_eq_fixed_add_even hC hsym (circulantEig C q₀)
      rw [hc, hfix]
      simp only [Finset.filter_insert, Finset.filter_singleton, heig_eq.symm, ↓reduceIte,
        Finset.card_pair hq_ne]
      exact Even.add ⟨1, rfl⟩ hm
    · exact hother μ hμ0 (heig_eq ▸ hμ0)
  · refine Or.inr ⟨heig_eq, ?_, ?_⟩
    · obtain ⟨m, hm, hc⟩ := roots_count_eq_fixed_add_even hC hsym (circulantEig C q₀)
      rw [hc, hfix]
      simp only [Finset.filter_insert, Finset.filter_singleton, Ne.symm heig_eq, ↓reduceIte,
        Finset.notMem_empty, not_false_eq_true, Finset.card_insert_of_notMem, Finset.card_empty,
        zero_add, add_comm 1 m]
      exact hm.add_one
    · obtain ⟨m, hm, hc⟩ := roots_count_eq_fixed_add_even hC hsym (circulantEig C q_half)
      rw [hc, hfix]
      simp only [Finset.filter_insert, Finset.filter_singleton, heig_eq, ↓reduceIte,
        Finset.card_singleton, add_comm 1 m]
      exact hm.add_one

end Papers.arxiv_2509_14500
