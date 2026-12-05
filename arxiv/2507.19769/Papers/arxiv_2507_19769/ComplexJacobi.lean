module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Solitons of
   the Symmetric $ϕ^4$-$ϕ^2 |ϕ|$-$ϕ^2$ Triple Well Model", arXiv:2507.19769 (v1),
   https://arxiv.org/abs/2507.19769v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Reciprocal
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition

/-!
# Complex Jacobi Elliptic Continuation for Superposed Periodic Solitons

Formalizes the complex-argument continuation `complexJacobiSn`, `complexJacobiCn`, and
`complexJacobiDn` (Abramowitz and Stegun 16.21.2–4) of `TauCeti.Real.jacobiSn`, `jacobiCn`, and
`jacobiDn`, together with the extended reciprocal-modulus wrapper `complexJacobiSnExt` and
quarter-period shift identities needed for the complex shift $\Delta$ in Solution AV of
`arXiv:2507.19769v1` (Appendix, Eqs. `(A19)`–`(A23a)`).

## Main declarations

* `Papers.arxiv_2507_19769.complexJacobiDenom`: common denominator
  $\mathrm{cn}^2(v, k') + k^2\mathrm{sn}^2(u, k)\mathrm{sn}^2(v, k')$ at $z = u + iv$.
* `Papers.arxiv_2507_19769.complexJacobiSn`, `Papers.arxiv_2507_19769.complexJacobiCn`,
  `Papers.arxiv_2507_19769.complexJacobiDn`: complex Jacobi elliptic functions agreeing with
  `jacobiSn`, `jacobiCn`, `jacobiDn` on $\mathbb{R}$ (`_ofReal`), parity identities, Pythagorean
  relations, complex holomorphicity `hasDerivAt_complexJacobiSn` along `sn' = cn * dn`, and
  quarter-period shift identities at $K(k) + iv$.
* `Papers.arxiv_2507_19769.complexJacobiSnExt`: reciprocal-modulus extension to $\mathbb{C}$
  and `periodicSqrt_mul_complexJacobiSn` (complex Eq. `(A23a)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_19769

open TauCeti.Real

/-- Common denominator $\mathrm{cn}^2(z.\mathrm{im}, \sqrt{1-k^2}) +
k^2\mathrm{sn}^2(z.\mathrm{re}, k)\mathrm{sn}^2(z.\mathrm{im}, \sqrt{1-k^2})$ for the complex
Jacobi elliptic continuation. -/
@[expose] def complexJacobiDenom (k : ℝ) (z : ℂ) : ℝ :=
  jacobiCnExt (√(1 - k ^ 2)) z.im ^ 2 +
    k ^ 2 * jacobiSnExt k z.re ^ 2 * jacobiSnExt (√(1 - k ^ 2)) z.im ^ 2

theorem complexJacobiDenom_def (k : ℝ) (z : ℂ) :
    complexJacobiDenom k z = jacobiCnExt (√(1 - k ^ 2)) z.im ^ 2 +
      k ^ 2 * jacobiSnExt k z.re ^ 2 * jacobiSnExt (√(1 - k ^ 2)) z.im ^ 2 := rfl

/-- Nonnegativity of `complexJacobiDenom k z`. -/
theorem complexJacobiDenom_nonneg (k : ℝ) (z : ℂ) : 0 ≤ complexJacobiDenom k z := by
  rw [complexJacobiDenom_def]
  positivity

/-- Positivity of `complexJacobiDenom k z` when
$\mathrm{cn}(z.\mathrm{im}, \sqrt{1-k^2}) \ne 0$. -/
theorem complexJacobiDenom_pos_of_cn_ne_zero {k : ℝ} {z : ℂ}
    (hc : jacobiCnExt (√(1 - k ^ 2)) z.im ≠ 0) : 0 < complexJacobiDenom k z := by
  rw [complexJacobiDenom_def]
  have h1 : 0 < jacobiCnExt (√(1 - k ^ 2)) z.im ^ 2 := sq_pos_of_ne_zero hc
  have h2 : 0 ≤ k ^ 2 * jacobiSnExt k z.re ^ 2 * jacobiSnExt (√(1 - k ^ 2)) z.im ^ 2 := by
    positivity
  linarith

/-- Complex Jacobi elliptic sine $\mathrm{sn}(z, k)$ via Abramowitz–Stegun 16.21.2. -/
@[expose] def complexJacobiSn (k : ℝ) (z : ℂ) : ℂ :=
  ((jacobiSnExt k z.re * jacobiDnExt (√(1 - k ^ 2)) z.im / complexJacobiDenom k z : ℝ) : ℂ) +
    Complex.I * ((jacobiCnExt k z.re * jacobiDnExt k z.re *
      jacobiSnExt (√(1 - k ^ 2)) z.im * jacobiCnExt (√(1 - k ^ 2)) z.im /
        complexJacobiDenom k z : ℝ) : ℂ)

theorem complexJacobiSn_def (k : ℝ) (z : ℂ) :
    complexJacobiSn k z =
      ((jacobiSnExt k z.re * jacobiDnExt (√(1 - k ^ 2)) z.im /
        complexJacobiDenom k z : ℝ) : ℂ) +
      Complex.I * ((jacobiCnExt k z.re * jacobiDnExt k z.re *
        jacobiSnExt (√(1 - k ^ 2)) z.im * jacobiCnExt (√(1 - k ^ 2)) z.im /
          complexJacobiDenom k z : ℝ) : ℂ) := rfl

/-- Complex Jacobi elliptic cosine $\mathrm{cn}(z, k)$ via Abramowitz–Stegun 16.21.3. -/
@[expose] def complexJacobiCn (k : ℝ) (z : ℂ) : ℂ :=
  ((jacobiCnExt k z.re * jacobiCnExt (√(1 - k ^ 2)) z.im / complexJacobiDenom k z : ℝ) : ℂ) -
    Complex.I * ((jacobiSnExt k z.re * jacobiDnExt k z.re *
      jacobiSnExt (√(1 - k ^ 2)) z.im * jacobiDnExt (√(1 - k ^ 2)) z.im /
        complexJacobiDenom k z : ℝ) : ℂ)

theorem complexJacobiCn_def (k : ℝ) (z : ℂ) :
    complexJacobiCn k z =
      ((jacobiCnExt k z.re * jacobiCnExt (√(1 - k ^ 2)) z.im /
        complexJacobiDenom k z : ℝ) : ℂ) -
      Complex.I * ((jacobiSnExt k z.re * jacobiDnExt k z.re *
        jacobiSnExt (√(1 - k ^ 2)) z.im * jacobiDnExt (√(1 - k ^ 2)) z.im /
          complexJacobiDenom k z : ℝ) : ℂ) := rfl

/-- Complex Jacobi delta amplitude $\mathrm{dn}(z, k)$ via Abramowitz–Stegun 16.21.4. -/
@[expose] def complexJacobiDn (k : ℝ) (z : ℂ) : ℂ :=
  ((jacobiDnExt k z.re * jacobiCnExt (√(1 - k ^ 2)) z.im *
    jacobiDnExt (√(1 - k ^ 2)) z.im / complexJacobiDenom k z : ℝ) : ℂ) -
    Complex.I * ((k ^ 2 * jacobiSnExt k z.re * jacobiCnExt k z.re *
      jacobiSnExt (√(1 - k ^ 2)) z.im / complexJacobiDenom k z : ℝ) : ℂ)

theorem complexJacobiDn_def (k : ℝ) (z : ℂ) :
    complexJacobiDn k z =
      ((jacobiDnExt k z.re * jacobiCnExt (√(1 - k ^ 2)) z.im *
        jacobiDnExt (√(1 - k ^ 2)) z.im / complexJacobiDenom k z : ℝ) : ℂ) -
      Complex.I * ((k ^ 2 * jacobiSnExt k z.re * jacobiCnExt k z.re *
        jacobiSnExt (√(1 - k ^ 2)) z.im / complexJacobiDenom k z : ℝ) : ℂ) := rfl

/-- Real-axis agreement for `complexJacobiSn`: agrees with `jacobiSn k x` for `k^2 < 1`. -/
theorem complexJacobiSn_ofReal {k : ℝ} (hk : k ^ 2 < 1) (x : ℝ) :
    complexJacobiSn k (x : ℂ) = (jacobiSn k x : ℂ) := by
  simp [complexJacobiSn_def, complexJacobiDenom_def, jacobiSnExt_of_sq_lt_one hk,
    jacobiSnExt_zero, jacobiCnExt_zero, jacobiDnExt_zero]

/-- Real-axis agreement for `complexJacobiCn`: agrees with `jacobiCn k x` for `k^2 < 1`. -/
theorem complexJacobiCn_ofReal {k : ℝ} (hk : k ^ 2 < 1) (x : ℝ) :
    complexJacobiCn k (x : ℂ) = (jacobiCn k x : ℂ) := by
  simp [complexJacobiCn_def, complexJacobiDenom_def, jacobiCnExt_of_sq_lt_one hk,
    jacobiSnExt_zero, jacobiCnExt_zero, jacobiDnExt_zero]

/-- Real-axis agreement for `complexJacobiDn`: agrees with `jacobiDn k x` for `k^2 < 1`. -/
theorem complexJacobiDn_ofReal {k : ℝ} (hk : k ^ 2 < 1) (x : ℝ) :
    complexJacobiDn k (x : ℂ) = (jacobiDn k x : ℂ) := by
  simp [complexJacobiDn_def, complexJacobiDenom_def, jacobiDnExt_of_sq_lt_one hk,
    jacobiSnExt_zero, jacobiCnExt_zero, jacobiDnExt_zero]

/-- Invariance of `complexJacobiDenom` under negation. -/
theorem complexJacobiDenom_neg (k : ℝ) (z : ℂ) :
    complexJacobiDenom k (-z) = complexJacobiDenom k z := by
  simp [complexJacobiDenom_def, jacobiSnExt_neg, jacobiCnExt_neg]

/-- Oddness of `complexJacobiSn`: $\mathrm{sn}(-z, k) = -\mathrm{sn}(z, k)$. -/
theorem complexJacobiSn_neg (k : ℝ) (z : ℂ) :
    complexJacobiSn k (-z) = -complexJacobiSn k z := by
  simp only [complexJacobiSn_def, Complex.neg_re, Complex.neg_im,
    jacobiSnExt_neg, jacobiCnExt_neg, jacobiDnExt_neg, complexJacobiDenom_def]
  push_cast
  ring

/-- Evenness of `complexJacobiCn`: $\mathrm{cn}(-z, k) = \mathrm{cn}(z, k)$. -/
theorem complexJacobiCn_neg (k : ℝ) (z : ℂ) :
    complexJacobiCn k (-z) = complexJacobiCn k z := by
  simp only [complexJacobiCn_def, Complex.neg_re, Complex.neg_im,
    jacobiSnExt_neg, jacobiCnExt_neg, jacobiDnExt_neg, complexJacobiDenom_def]
  push_cast
  ring

/-- Evenness of `complexJacobiDn`: $\mathrm{dn}(-z, k) = \mathrm{dn}(z, k)$. -/
theorem complexJacobiDn_neg (k : ℝ) (z : ℂ) :
    complexJacobiDn k (-z) = complexJacobiDn k z := by
  simp only [complexJacobiDn_def, Complex.neg_re, Complex.neg_im,
    jacobiSnExt_neg, jacobiCnExt_neg, jacobiDnExt_neg, complexJacobiDenom_def]
  push_cast
  ring

private lemma complex_sq_re_add_I (a b : ℝ) :
    (((a : ℂ) + Complex.I * (b : ℂ)) ^ 2).re = a ^ 2 - b ^ 2 := by
  rw [sq]
  simp [Complex.mul_re, Complex.mul_im]
  ring

private lemma complex_sq_im_add_I (a b : ℝ) :
    (((a : ℂ) + Complex.I * (b : ℂ)) ^ 2).im = 2 * a * b := by
  rw [sq]
  simp [Complex.mul_re, Complex.mul_im]
  ring

private lemma jacobiCnExt_sq_eq (k u : ℝ) :
    jacobiCnExt k u ^ 2 = 1 - jacobiSnExt k u ^ 2 := by
  linear_combination jacobiSnExt_sq_add_jacobiCnExt_sq k u

private lemma jacobiDnExt_sq_eq (k u : ℝ) :
    jacobiDnExt k u ^ 2 = 1 - k ^ 2 * jacobiSnExt k u ^ 2 := by
  linear_combination jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq k u

private lemma jacobiDnExt_compl_sq_eq {k : ℝ} (hk : k ^ 2 ≤ 1) (v : ℝ) :
    jacobiDnExt (√(1 - k ^ 2)) v ^ 2 = 1 - (1 - k ^ 2) * jacobiSnExt (√(1 - k ^ 2)) v ^ 2 := by
  rw [jacobiDnExt_sq_eq, Real.sq_sqrt (sub_nonneg.mpr hk)]

private lemma pyth_sn_cn_num {k s c d s₁ c₁ d₁ : ℝ}
    (hc : c ^ 2 = 1 - s ^ 2) (hd : d ^ 2 = 1 - k ^ 2 * s ^ 2)
    (hc₁ : c₁ ^ 2 = 1 - s₁ ^ 2) (hd₁ : d₁ ^ 2 = 1 - (1 - k ^ 2) * s₁ ^ 2) :
    (s * d₁) ^ 2 - (c * d * s₁ * c₁) ^ 2 + ((c * c₁) ^ 2 - (s * d * s₁ * d₁) ^ 2) =
      (c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2) ^ 2 := by
  calc (s * d₁) ^ 2 - (c * d * s₁ * c₁) ^ 2 + ((c * c₁) ^ 2 - (s * d * s₁ * d₁) ^ 2)
      = (s ^ 2 * d₁ ^ 2 + c ^ 2 * c₁ ^ 2) * (1 - d ^ 2 * s₁ ^ 2) := by ring
    _ = (s ^ 2 * (1 - (1 - k ^ 2) * s₁ ^ 2) + (1 - s ^ 2) * (1 - s₁ ^ 2)) *
          (1 - (1 - k ^ 2 * s ^ 2) * s₁ ^ 2) := by rw [hd₁, hc, hc₁, hd]
    _ = (1 - s₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2) ^ 2 := by ring
    _ = (c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2) ^ 2 := by rw [← hc₁]

private lemma pyth_dn_sn_num {k s c d s₁ c₁ d₁ : ℝ}
    (hc : c ^ 2 = 1 - s ^ 2) (hd : d ^ 2 = 1 - k ^ 2 * s ^ 2)
    (hc₁ : c₁ ^ 2 = 1 - s₁ ^ 2) (hd₁ : d₁ ^ 2 = 1 - (1 - k ^ 2) * s₁ ^ 2) :
    (d * c₁ * d₁) ^ 2 - (k ^ 2 * s * c * s₁) ^ 2 +
      k ^ 2 * ((s * d₁) ^ 2 - (c * d * s₁ * c₁) ^ 2) =
      (c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2) ^ 2 := by
  calc (d * c₁ * d₁) ^ 2 - (k ^ 2 * s * c * s₁) ^ 2 +
        k ^ 2 * ((s * d₁) ^ 2 - (c * d * s₁ * c₁) ^ 2)
      = (d₁ ^ 2 - k ^ 2 * s₁ ^ 2 * c ^ 2) * (d ^ 2 * c₁ ^ 2 + k ^ 2 * s ^ 2) := by ring
    _ = ((1 - (1 - k ^ 2) * s₁ ^ 2) - k ^ 2 * s₁ ^ 2 * (1 - s ^ 2)) *
          ((1 - k ^ 2 * s ^ 2) * (1 - s₁ ^ 2) + k ^ 2 * s ^ 2) := by rw [hd₁, hc, hd, hc₁]
    _ = (1 - s₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2) ^ 2 := by ring
    _ = (c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2) ^ 2 := by rw [← hc₁]

/-- Complex Pythagorean identity $\mathrm{sn}^2(z, k) + \mathrm{cn}^2(z, k) = 1$ for $k^2 \le 1$
and `complexJacobiDenom k z ≠ 0`. -/
theorem complexJacobiSn_sq_add_cn_sq {k : ℝ} (hk : k ^ 2 ≤ 1) {z : ℂ}
    (hD : complexJacobiDenom k z ≠ 0) :
    complexJacobiSn k z ^ 2 + complexJacobiCn k z ^ 2 = 1 := by
  have hid := pyth_sn_cn_num (jacobiCnExt_sq_eq k z.re) (jacobiDnExt_sq_eq k z.re)
    (jacobiCnExt_sq_eq (√(1 - k ^ 2)) z.im) (jacobiDnExt_compl_sq_eq hk z.im)
  have hC : complexJacobiCn k z =
      ((jacobiCnExt k z.re * jacobiCnExt (√(1 - k ^ 2)) z.im /
        complexJacobiDenom k z : ℝ) : ℂ) + Complex.I *
        ((-(jacobiSnExt k z.re * jacobiDnExt k z.re * jacobiSnExt (√(1 - k ^ 2)) z.im *
          jacobiDnExt (√(1 - k ^ 2)) z.im / complexJacobiDenom k z) : ℝ) : ℂ) := by
    rw [complexJacobiCn_def]; push_cast; ring
  rw [complexJacobiSn_def, hC]
  apply Complex.ext
  · rw [Complex.add_re, complex_sq_re_add_I, complex_sq_re_add_I, Complex.one_re]
    field_simp [hD]
    rw [complexJacobiDenom_def]
    linear_combination hid
  · rw [Complex.add_im, complex_sq_im_add_I, complex_sq_im_add_I, Complex.one_im]
    field_simp [hD]
    ring

/-- Complex Pythagorean identity $\mathrm{dn}^2(z, k) + k^2\mathrm{sn}^2(z, k) = 1$ for $k^2 \le 1$
and `complexJacobiDenom k z ≠ 0`. -/
theorem complexJacobiDn_sq_add_sq_mul_sn_sq {k : ℝ} (hk : k ^ 2 ≤ 1) {z : ℂ}
    (hD : complexJacobiDenom k z ≠ 0) :
    complexJacobiDn k z ^ 2 + (k : ℂ) ^ 2 * complexJacobiSn k z ^ 2 = 1 := by
  have hid := pyth_dn_sn_num (jacobiCnExt_sq_eq k z.re) (jacobiDnExt_sq_eq k z.re)
    (jacobiCnExt_sq_eq (√(1 - k ^ 2)) z.im) (jacobiDnExt_compl_sq_eq hk z.im)
  have hN : complexJacobiDn k z =
      ((jacobiDnExt k z.re * jacobiCnExt (√(1 - k ^ 2)) z.im *
        jacobiDnExt (√(1 - k ^ 2)) z.im / complexJacobiDenom k z : ℝ) : ℂ) + Complex.I *
        ((-(k ^ 2 * jacobiSnExt k z.re * jacobiCnExt k z.re *
          jacobiSnExt (√(1 - k ^ 2)) z.im / complexJacobiDenom k z) : ℝ) : ℂ) := by
    rw [complexJacobiDn_def]; push_cast; ring
  have hk2c : (k : ℂ) ^ 2 = ((k ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hN, complexJacobiSn_def, hk2c]
  apply Complex.ext
  · rw [Complex.add_re, Complex.re_ofReal_mul, complex_sq_re_add_I, complex_sq_re_add_I,
      Complex.one_re]
    field_simp [hD]
    rw [complexJacobiDenom_def]
    linear_combination hid
  · rw [Complex.add_im, Complex.im_ofReal_mul, complex_sq_im_add_I, complex_sq_im_add_I,
      Complex.one_im]
    field_simp [hD]
    ring

/-- Complex holomorphicity and Jacobi ODE $\frac{d}{dz}\mathrm{sn}(z, k) = \mathrm{cn}(z, k)
\mathrm{dn}(z, k)$ for $k^2 \le 1$ on the domain where `complexJacobiDenom k z ≠ 0`. -/
theorem hasDerivAt_complexJacobiSn {k : ℝ} (hk : k ^ 2 ≤ 1) {z : ℂ}
    (hD : complexJacobiDenom k z ≠ 0) :
    HasDerivAt (complexJacobiSn k) (complexJacobiCn k z * complexJacobiDn k z) z := by
  set k' := √(1 - k ^ 2)
  have hk' : k' ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hk)
  set p : ℝ × ℝ := (z.re, z.im)
  set s := jacobiSnExt k z.re
  set c := jacobiCnExt k z.re
  set d := jacobiDnExt k z.re
  set s₁ := jacobiSnExt k' z.im
  set c₁ := jacobiCnExt k' z.im
  set d₁ := jacobiDnExt k' z.im
  set D := complexJacobiDenom k z
  have hs : HasFDerivAt (fun q : ℝ × ℝ ↦ jacobiSnExt k q.1)
      ((c * d) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasDerivAt_jacobiSnExt k z.re).comp_hasFDerivAt (f := Prod.fst) p
      (hasFDerivAt_fst (𝕜 := ℝ))
  have hc : HasFDerivAt (fun q : ℝ × ℝ ↦ jacobiCnExt k q.1)
      ((-s * d) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasDerivAt_jacobiCnExt k z.re).comp_hasFDerivAt (f := Prod.fst) p
      (hasFDerivAt_fst (𝕜 := ℝ))
  have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ jacobiDnExt k q.1)
      ((-k ^ 2 * s * c) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasDerivAt_jacobiDnExt k z.re).comp_hasFDerivAt (f := Prod.fst) p
      (hasFDerivAt_fst (𝕜 := ℝ))
  have hs₁ : HasFDerivAt (fun q : ℝ × ℝ ↦ jacobiSnExt k' q.2)
      ((c₁ * d₁) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasDerivAt_jacobiSnExt k' z.im).comp_hasFDerivAt (f := Prod.snd) p
      (hasFDerivAt_snd (𝕜 := ℝ))
  have hc₁ : HasFDerivAt (fun q : ℝ × ℝ ↦ jacobiCnExt k' q.2)
      ((-s₁ * d₁) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasDerivAt_jacobiCnExt k' z.im).comp_hasFDerivAt (f := Prod.snd) p
      (hasFDerivAt_snd (𝕜 := ℝ))
  have hd₁ : HasFDerivAt (fun q : ℝ × ℝ ↦ jacobiDnExt k' q.2)
      ((-(1 - k ^ 2) * s₁ * c₁) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := hasDerivAt_jacobiDnExt k' z.im
    rw [hk'] at h
    exact h.comp_hasFDerivAt (f := Prod.snd) p (hasFDerivAt_snd (𝕜 := ℝ))
  have hden : HasFDerivAt (fun q : ℝ × ℝ ↦ jacobiCnExt k' q.2 ^ 2 +
      k ^ 2 * jacobiSnExt k q.1 ^ 2 * jacobiSnExt k' q.2 ^ 2)
      ((2 * k ^ 2 * s * c * d * s₁ ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-2 * s₁ * c₁ * d₁ * d ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h1 := hc₁.pow 2
    have h2 := ((hs.pow 2).const_mul (k ^ 2)).mul (hs₁.pow 2)
    have hsd : d ^ 2 + k ^ 2 * s ^ 2 = 1 := jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq k z.re
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    linear_combination 2 * s₁ * c₁ * d₁ * v.2 * hsd
  have hinv : HasFDerivAt (fun q : ℝ × ℝ ↦ (jacobiCnExt k' q.2 ^ 2 +
      k ^ 2 * jacobiSnExt k q.1 ^ 2 * jacobiSnExt k' q.2 ^ 2)⁻¹)
      ((-(D ^ 2)⁻¹) • ((2 * k ^ 2 * s * c * d * s₁ ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-2 * s₁ * c₁ * d₁ * d ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hasDerivAt_inv hD).comp_hasFDerivAt p hden
  let Lre : ℝ × ℝ →L[ℝ] ℝ :=
    ((c * d * d₁ * D - s * d₁ * (2 * k ^ 2 * s * c * d * s₁ ^ 2)) / D ^ 2) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((-(1 - k ^ 2) * s * s₁ * c₁ * D - s * d₁ * (-2 * s₁ * c₁ * d₁ * d ^ 2)) / D ^ 2) •
        ContinuousLinearMap.snd ℝ ℝ ℝ
  let Lim : ℝ × ℝ →L[ℝ] ℝ :=
    (((-s * (d ^ 2 + k ^ 2 * c ^ 2) * s₁ * c₁) * D -
        (c * d * s₁ * c₁) * (2 * k ^ 2 * s * c * d * s₁ ^ 2)) / D ^ 2) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
      (((c * d * d₁ * (c₁ ^ 2 - s₁ ^ 2)) * D -
        (c * d * s₁ * c₁) * (-2 * s₁ * c₁ * d₁ * d ^ 2)) / D ^ 2) •
        ContinuousLinearMap.snd ℝ ℝ ℝ
  have hs_p : jacobiSnExt k p.1 = s := rfl
  have hc_p : jacobiCnExt k p.1 = c := rfl
  have hd_p : jacobiDnExt k p.1 = d := rfl
  have hs1_p : jacobiSnExt k' p.2 = s₁ := rfl
  have hc1_p : jacobiCnExt k' p.2 = c₁ := rfl
  have hd1_p : jacobiDnExt k' p.2 = d₁ := rfl
  have hden_p : jacobiCnExt k' p.2 ^ 2 +
      k ^ 2 * jacobiSnExt k p.1 ^ 2 * jacobiSnExt k' p.2 ^ 2 = D :=
    rfl
  have hre : HasFDerivAt (fun q : ℝ × ℝ ↦ jacobiSnExt k q.1 * jacobiDnExt k' q.2 /
      (jacobiCnExt k' q.2 ^ 2 + k ^ 2 * jacobiSnExt k q.1 ^ 2 * jacobiSnExt k' q.2 ^ 2))
      Lre p := by
    have hdiv : HasFDerivAt (fun q : ℝ × ℝ ↦ jacobiSnExt k q.1 * jacobiDnExt k' q.2 /
        (jacobiCnExt k' q.2 ^ 2 + k ^ 2 * jacobiSnExt k q.1 ^ 2 * jacobiSnExt k' q.2 ^ 2))
        _ p :=
      ((hs.mul hd₁).mul hinv).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by simp [div_eq_mul_inv])
    refine hdiv.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [Lre, Pi.mul_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [hden_p, hs_p, hd1_p]
    field_simp [hD]
    ring
  have him : HasFDerivAt (fun q : ℝ × ℝ ↦
      jacobiCnExt k q.1 * jacobiDnExt k q.1 * jacobiSnExt k' q.2 * jacobiCnExt k' q.2 /
        (jacobiCnExt k' q.2 ^ 2 + k ^ 2 * jacobiSnExt k q.1 ^ 2 * jacobiSnExt k' q.2 ^ 2))
      Lim p := by
    have hdiv : HasFDerivAt (fun q : ℝ × ℝ ↦
        jacobiCnExt k q.1 * jacobiDnExt k q.1 * jacobiSnExt k' q.2 * jacobiCnExt k' q.2 /
          (jacobiCnExt k' q.2 ^ 2 + k ^ 2 * jacobiSnExt k q.1 ^ 2 * jacobiSnExt k' q.2 ^ 2))
        _ p :=
      ((((hc.mul hd).mul hs₁).mul hc₁).mul hinv).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by simp [div_eq_mul_inv])
    refine hdiv.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [Lim, Pi.mul_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [hden_p, hc_p, hd_p, hs1_p, hc1_p]
    field_simp [hD]
    ring
  let L : ℂ →L[ℝ] ℂ :=
    (Lre.smulRight (1 : ℂ) + Lim.smulRight Complex.I) ∘L (Complex.reCLM.prod Complex.imCLM)
  have hF : HasFDerivAt (fun q : ℝ × ℝ ↦
      ((jacobiSnExt k q.1 * jacobiDnExt k' q.2 /
          (jacobiCnExt k' q.2 ^ 2 + k ^ 2 * jacobiSnExt k q.1 ^ 2 * jacobiSnExt k' q.2 ^ 2)) •
          (1 : ℂ)) +
        ((jacobiCnExt k q.1 * jacobiDnExt k q.1 * jacobiSnExt k' q.2 * jacobiCnExt k' q.2 /
          (jacobiCnExt k' q.2 ^ 2 + k ^ 2 * jacobiSnExt k q.1 ^ 2 * jacobiSnExt k' q.2 ^ 2)) •
          Complex.I))
      (Lre.smulRight (1 : ℂ) + Lim.smulRight Complex.I) p :=
    (hre.smul_const 1).add (him.smul_const Complex.I)
  have hG : HasFDerivAt (complexJacobiSn k) L z := by
    refine (hF.comp z (Complex.reCLM.prod Complex.imCLM).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ ?_)
    simp [complexJacobiSn_def, complexJacobiDenom_def, k', Complex.real_smul,
      mul_comm Complex.I]
  set w := complexJacobiCn k z * complexJacobiDn k z
  have hcn2 : c ^ 2 = 1 - s ^ 2 := by
    linear_combination jacobiSnExt_sq_add_jacobiCnExt_sq k z.re
  have hdn2 : d ^ 2 = 1 - k ^ 2 * s ^ 2 := by
    linear_combination jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq k z.re
  have hcn1 : c₁ ^ 2 = 1 - s₁ ^ 2 := by
    linear_combination jacobiSnExt_sq_add_jacobiCnExt_sq k' z.im
  have hdn1 : d₁ ^ 2 = 1 - (1 - k ^ 2) * s₁ ^ 2 := by
    have h := jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq k' z.im
    rw [hk'] at h
    linear_combination h
  have hD_def : D = c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2 := rfl
  have hC_eq : complexJacobiCn k z =
      ((c * c₁ / D : ℝ) : ℂ) + Complex.I * ((-(s * d * s₁ * d₁ / D) : ℝ) : ℂ) := by
    rw [complexJacobiCn_def]; push_cast; ring
  have hN_eq : complexJacobiDn k z =
      ((d * c₁ * d₁ / D : ℝ) : ℂ) + Complex.I * ((-(k ^ 2 * s * c * s₁ / D) : ℝ) : ℂ) := by
    rw [complexJacobiDn_def]; push_cast; ring
  have hre_I_add : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
  have him_I_add : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
  have hre_I_mul : ∀ q : ℂ, (Complex.I * q).re = -q.im := by simp
  have him_I_mul : ∀ q : ℂ, (Complex.I * q).im = q.re := by simp
  have hmul_re : ∀ a₁ b₁ a₂ b₂ : ℝ,
      (((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * ((a₂ : ℂ) + Complex.I * (b₂ : ℂ))).re =
        a₁ * a₂ - b₁ * b₂ := fun _ _ _ _ ↦ by simp [Complex.mul_re, Complex.mul_im]
  have hmul_im : ∀ a₁ b₁ a₂ b₂ : ℝ,
      (((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * ((a₂ : ℂ) + Complex.I * (b₂ : ℂ))).im =
        a₁ * b₂ + b₁ * a₂ := fun _ _ _ _ ↦ by simp [Complex.mul_re, Complex.mul_im]
  have hid1_re : c * d * d₁ * D - s * d₁ * (2 * k ^ 2 * s * c * d * s₁ ^ 2) =
      c * c₁ * (d * c₁ * d₁) - -(s * d * s₁ * d₁) * -(k ^ 2 * s * c * s₁) := by
    rw [hD_def]; ring
  have hid1_im : (-s * (d ^ 2 + k ^ 2 * c ^ 2) * s₁ * c₁) * D -
      (c * d * s₁ * c₁) * (2 * k ^ 2 * s * c * d * s₁ ^ 2) =
      c * c₁ * -(k ^ 2 * s * c * s₁) + -(s * d * s₁ * d₁) * (d * c₁ * d₁) := by
    rw [hD_def]
    calc (-s * (d ^ 2 + k ^ 2 * c ^ 2) * s₁ * c₁) * (c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2) -
          (c * d * s₁ * c₁) * (2 * k ^ 2 * s * c * d * s₁ ^ 2)
        = -s * s₁ * c₁ * ((d ^ 2 + k ^ 2 * c ^ 2) * (c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2) +
            2 * k ^ 2 * c ^ 2 * d ^ 2 * s₁ ^ 2) := by ring
      _ = -s * s₁ * c₁ * (((1 - k ^ 2 * s ^ 2) + k ^ 2 * (1 - s ^ 2)) *
              (1 - s₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2) +
            2 * k ^ 2 * (1 - s ^ 2) * (1 - k ^ 2 * s ^ 2) * s₁ ^ 2) := by
          rw [hdn2, hcn2, hcn1]
      _ = -s * s₁ * c₁ * (k ^ 2 * (1 - s ^ 2) +
            (1 - k ^ 2 * s ^ 2) * (1 - (1 - k ^ 2) * s₁ ^ 2)) := by ring
      _ = c * c₁ * -(k ^ 2 * s * c * s₁) + -(s * d * s₁ * d₁) * (d * c₁ * d₁) := by
          rw [← hcn2, ← hdn2, ← hdn1]; ring
  have hidI_re : -(1 - k ^ 2) * s * s₁ * c₁ * D - s * d₁ * (-2 * s₁ * c₁ * d₁ * d ^ 2) =
      -(c * c₁ * -(k ^ 2 * s * c * s₁) + -(s * d * s₁ * d₁) * (d * c₁ * d₁)) := by
    rw [hD_def]
    calc -(1 - k ^ 2) * s * s₁ * c₁ * (c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2) -
          s * d₁ * (-2 * s₁ * c₁ * d₁ * d ^ 2)
        = s * s₁ * c₁ * (2 * d ^ 2 * d₁ ^ 2 -
            (1 - k ^ 2) * (c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2)) := by ring
      _ = s * s₁ * c₁ * (2 * (1 - k ^ 2 * s ^ 2) * (1 - (1 - k ^ 2) * s₁ ^ 2) -
            (1 - k ^ 2) * (1 - s₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2)) := by
          rw [hdn2, hdn1, hcn1]
      _ = s * s₁ * c₁ * (k ^ 2 * (1 - s ^ 2) +
            (1 - k ^ 2 * s ^ 2) * (1 - (1 - k ^ 2) * s₁ ^ 2)) := by ring
      _ = -(c * c₁ * -(k ^ 2 * s * c * s₁) + -(s * d * s₁ * d₁) * (d * c₁ * d₁)) := by
          rw [← hcn2, ← hdn2, ← hdn1]; ring
  have hidI_im : c * d * d₁ * (c₁ ^ 2 - s₁ ^ 2) * D -
      c * d * s₁ * c₁ * (-2 * s₁ * c₁ * d₁ * d ^ 2) =
      c * c₁ * (d * c₁ * d₁) - -(s * d * s₁ * d₁) * -(k ^ 2 * s * c * s₁) := by
    rw [hD_def]
    calc c * d * d₁ * (c₁ ^ 2 - s₁ ^ 2) * (c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2) -
          c * d * s₁ * c₁ * (-2 * s₁ * c₁ * d₁ * d ^ 2)
        = c * d * d₁ * ((c₁ ^ 2 - s₁ ^ 2) * (c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2) +
            2 * s₁ ^ 2 * c₁ ^ 2 * d ^ 2) := by ring
      _ = c * d * d₁ * ((1 - s₁ ^ 2 - s₁ ^ 2) * (1 - s₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2) +
            2 * s₁ ^ 2 * (1 - s₁ ^ 2) * (1 - k ^ 2 * s ^ 2)) := by rw [hcn1, hdn2]
      _ = c * d * d₁ * (1 - s₁ ^ 2 - k ^ 2 * s ^ 2 * s₁ ^ 2) := by ring
      _ = c * c₁ * (d * c₁ * d₁) - -(s * d * s₁ * d₁) * -(k ^ 2 * s * c * s₁) := by
          rw [← hcn1]; ring
  have hL1 : L (1 : ℂ) = w := by
    simp only [L, Lre, Lim, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero, Complex.real_smul]
    rw [show w = complexJacobiCn k z * complexJacobiDn k z from rfl, hC_eq, hN_eq]
    apply Complex.ext
    · rw [hre_I_add, hmul_re]
      field_simp [hD]
      linear_combination hid1_re
    · rw [him_I_add, hmul_im]
      field_simp [hD]
      linear_combination hid1_im
  have hLI : L Complex.I = Complex.I * w := by
    simp only [L, Lre, Lim, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, Complex.I_re, Complex.I_im, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one, zero_add, Complex.real_smul]
    rw [show w = complexJacobiCn k z * complexJacobiDn k z from rfl, hC_eq, hN_eq]
    apply Complex.ext
    · rw [hre_I_add, hre_I_mul, hmul_im]
      field_simp [hD]
      linear_combination hidI_re
    · rw [him_I_add, him_I_mul, hmul_re]
      field_simp [hD]
      linear_combination hidI_im
  have hlin : ∀ h : ℂ, L h = h * w := by
    intro h
    have hsplit : h = h.re • (1 : ℂ) + h.im • Complex.I := by
      apply Complex.ext <;> simp
    rw [hsplit]
    conv_lhs => rw [map_add, map_smul, map_smul, hL1, hLI]
    simp only [Complex.real_smul]
    ring
  rw [hasDerivAt_iff_tendsto]
  simpa only [smul_eq_mul, ← hlin] using hasFDerivAt_iff_tendsto.mp hG

/-- Extended complex Jacobi elliptic sine $\mathrm{sn}(z, k)$ for all real moduli
$k \in \mathbb{R}$, agreeing with `jacobiSnExt k` on $\mathbb{R}$ and satisfying Eq. `(A23a)`
for complex arguments. -/
@[expose] def complexJacobiSnExt (k : ℝ) (z : ℂ) : ℂ :=
  if k ^ 2 < 1 then complexJacobiSn k z
  else if k ^ 2 = 1 then Complex.tanh z
  else (k : ℂ)⁻¹ * complexJacobiSn k⁻¹ ((k : ℂ) * z)

theorem complexJacobiSnExt_def (k : ℝ) (z : ℂ) :
    complexJacobiSnExt k z =
      if k ^ 2 < 1 then complexJacobiSn k z
      else if k ^ 2 = 1 then Complex.tanh z
      else (k : ℂ)⁻¹ * complexJacobiSn k⁻¹ ((k : ℂ) * z) := rfl

/-- Real-axis agreement for `complexJacobiSnExt`. -/
theorem complexJacobiSnExt_ofReal (k x : ℝ) :
    complexJacobiSnExt k (x : ℂ) = (jacobiSnExt k x : ℂ) := by
  rw [complexJacobiSnExt_def, jacobiSnExt_def]
  split_ifs with h1 h2
  · exact complexJacobiSn_ofReal h1 x
  · apply Complex.ext <;> simp [Complex.tanh_ofReal_re, Complex.tanh_ofReal_im]
  · have hnot : ¬ (k ^ 2 ≤ 1) := not_le.mpr (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))
    have hk_sq : 1 < k ^ 2 := lt_of_not_ge hnot
    have hk_inv : k⁻¹ ^ 2 < 1 := by
      rw [inv_pow]
      exact inv_lt_one_of_one_lt₀ hk_sq
    rw [← Complex.ofReal_mul, complexJacobiSn_ofReal hk_inv (k * x)]
    simp [Complex.ofReal_inv]

/-- Complex Jacobi reciprocal-modulus identity Eq. `(A23a)` for $0 < m < 1$ and
$z \in \mathbb{C}$:
$\sqrt{m}\,\mathrm{sn}(z, \sqrt{m}) = \mathrm{sn}(\sqrt{m}\,z, 1/\sqrt{m})$. -/
theorem periodicSqrt_mul_complexJacobiSn {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (z : ℂ) :
    (√m : ℂ) * complexJacobiSn √m z = complexJacobiSnExt (1 / √m) ((√m : ℂ) * z) := by
  have hkpos : 0 < √m := Real.sqrt_pos.mpr hm0
  have hk2 : √m ^ 2 = m := Real.sq_sqrt hm0.le
  have hinv_sq : 1 < (1 / √m) ^ 2 := by
    rw [one_div, inv_pow, hk2]
    exact (one_lt_inv₀ hm0).mpr hm1
  have hnot1 : ¬ ((1 / √m) ^ 2 < 1) := not_lt.mpr hinv_sq.le
  have hnot2 : (1 / √m) ^ 2 ≠ 1 := hinv_sq.ne'
  rw [complexJacobiSnExt_def]
  simp only [hnot1, hnot2, ↓reduceIte]
  have h1 : (1 / √m)⁻¹ = √m := by rw [one_div, inv_inv]
  have h2 : ((1 / √m : ℝ) : ℂ)⁻¹ = (√m : ℂ) := by
    rw [← Complex.ofReal_inv, h1]
  have h3 : ((1 / √m : ℝ) : ℂ) * ((√m : ℂ) * z) = z := by
    rw [← mul_assoc, ← Complex.ofReal_mul, one_div_mul_cancel hkpos.ne', Complex.ofReal_one,
      one_mul]
  rw [h1, h2, h3]

/-- Common denominator at a quarter-period shift $z = K(k) + iv$ for $k^2 < 1$:
$\mathrm{cn}^2(v, k') + k^2\mathrm{sn}^2(v, k') = \mathrm{dn}^2(v, k')$ where
$k' = \sqrt{1-k^2}$. -/
theorem complexJacobiDenom_legendreK_add_I {k : ℝ} (hk : k ^ 2 < 1) (v : ℝ) :
    complexJacobiDenom k ((legendreK k : ℂ) + Complex.I * (v : ℂ)) =
      jacobiDnExt (√(1 - k ^ 2)) v ^ 2 := by
  have hre : ((legendreK k : ℂ) + Complex.I * (v : ℂ)).re = legendreK k := by simp
  have him : ((legendreK k : ℂ) + Complex.I * (v : ℂ)).im = v := by simp
  rw [complexJacobiDenom_def, hre, him, jacobiSnExt_of_sq_lt_one hk, jacobiSn_legendreK hk,
    one_pow, mul_one]
  have h1 := jacobiSnExt_sq_add_jacobiCnExt_sq (√(1 - k ^ 2)) v
  have h2 := jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq (√(1 - k ^ 2)) v
  rw [Real.sq_sqrt (by linarith)] at h2
  linear_combination h1 - h2

/-- Quarter-period value $\mathrm{sn}(K(k) + iv, k) = 1 / \mathrm{dn}(v, \sqrt{1-k^2})$ for
$k^2 < 1$ and $v \in \mathbb{R}$. -/
theorem complexJacobiSn_legendreK_add_I {k : ℝ} (hk : k ^ 2 < 1) (v : ℝ) :
    complexJacobiSn k ((legendreK k : ℂ) + Complex.I * (v : ℂ)) =
      ((1 / jacobiDnExt (√(1 - k ^ 2)) v : ℝ) : ℂ) := by
  have hre : ((legendreK k : ℂ) + Complex.I * (v : ℂ)).re = legendreK k := by simp
  have him : ((legendreK k : ℂ) + Complex.I * (v : ℂ)).im = v := by simp
  have hk'le : √(1 - k ^ 2) ^ 2 ≤ 1 := by
    rw [Real.sq_sqrt (by linarith)]; linarith [sq_nonneg k]
  have hdn_ne : jacobiDnExt (√(1 - k ^ 2)) v ≠ 0 := (jacobiDnExt_pos_of_sq_le_one hk'le v).ne'
  rw [complexJacobiSn_def, complexJacobiDenom_legendreK_add_I hk, hre, him,
    jacobiSnExt_of_sq_lt_one hk, jacobiCnExt_of_sq_lt_one hk,
    jacobiSn_legendreK hk, jacobiCn_legendreK hk]
  have hq : 1 * jacobiDnExt (√(1 - k ^ 2)) v / jacobiDnExt (√(1 - k ^ 2)) v ^ 2 =
      1 / jacobiDnExt (√(1 - k ^ 2)) v := by
    field_simp [hdn_ne]
  rw [hq]
  simp

/-- Quarter-period value $\mathrm{dn}(K(k) + iv, k) =
\sqrt{1-k^2}\,\mathrm{cn}(v, \sqrt{1-k^2}) / \mathrm{dn}(v, \sqrt{1-k^2})$ for $k^2 < 1$ and
$v \in \mathbb{R}$. -/
theorem complexJacobiDn_legendreK_add_I {k : ℝ} (hk : k ^ 2 < 1) (v : ℝ) :
    complexJacobiDn k ((legendreK k : ℂ) + Complex.I * (v : ℂ)) =
      ((√(1 - k ^ 2) * jacobiCnExt (√(1 - k ^ 2)) v /
        jacobiDnExt (√(1 - k ^ 2)) v : ℝ) : ℂ) := by
  have hre : ((legendreK k : ℂ) + Complex.I * (v : ℂ)).re = legendreK k := by simp
  have him : ((legendreK k : ℂ) + Complex.I * (v : ℂ)).im = v := by simp
  have hk'le : √(1 - k ^ 2) ^ 2 ≤ 1 := by
    rw [Real.sq_sqrt (by linarith)]; linarith [sq_nonneg k]
  have hdn_ne : jacobiDnExt (√(1 - k ^ 2)) v ≠ 0 := (jacobiDnExt_pos_of_sq_le_one hk'le v).ne'
  rw [complexJacobiDn_def, complexJacobiDenom_legendreK_add_I hk, hre, him,
    jacobiCnExt_of_sq_lt_one hk, jacobiDnExt_of_sq_lt_one hk,
    jacobiCn_legendreK hk, jacobiDn_legendreK hk]
  have hq : √(1 - k ^ 2) * jacobiCnExt (√(1 - k ^ 2)) v * jacobiDnExt (√(1 - k ^ 2)) v /
      jacobiDnExt (√(1 - k ^ 2)) v ^ 2 =
      √(1 - k ^ 2) * jacobiCnExt (√(1 - k ^ 2)) v / jacobiDnExt (√(1 - k ^ 2)) v := by
    field_simp [hdn_ne]
  rw [hq]
  simp

/-- General quarter-period difference identity for $\mathrm{sn}(y + (K(k) + iv), k) -
\mathrm{sn}(y - (K(k) + iv), k)$ ($k^2 < 1$, $y, v \in \mathbb{R}$) away from the poles
$\mathrm{cn}(v, \sqrt{1-k^2}) = 0$: the imaginary parts cancel identically. -/
theorem complexJacobiSn_add_legendreK_add_I_sub {k : ℝ} (hk : k ^ 2 < 1) (y v : ℝ)
    (hv : jacobiCnExt (√(1 - k ^ 2)) v ≠ 0) :
    let k' := √(1 - k ^ 2)
    let z₀ : ℂ := (legendreK k : ℂ) + Complex.I * (v : ℂ)
    complexJacobiSn k ((y : ℂ) + z₀) - complexJacobiSn k ((y : ℂ) - z₀) =
      ((2 * (jacobiCn k y / jacobiDn k y) * jacobiDnExt k' v /
        (jacobiCnExt k' v ^ 2 +
          k ^ 2 * (jacobiCn k y / jacobiDn k y) ^ 2 * jacobiSnExt k' v ^ 2) : ℝ) : ℂ) := by
  intro k' z₀
  set K := legendreK k
  have hre1 : ((y : ℂ) + z₀).re = y + K := by simp [z₀, K]
  have him1 : ((y : ℂ) + z₀).im = v := by simp [z₀]
  have hre2 : ((y : ℂ) - z₀).re = y - K := by simp [z₀, K]
  have him2 : ((y : ℂ) - z₀).im = -v := by simp [z₀]
  have hK_split : y + K = (y - K) + 2 * K := by ring
  have hsn_anti : jacobiSn k (y - K) = -jacobiSn k (y + K) := by
    have h := jacobiSn_antiperiodic hk (y - K); rw [← hK_split] at h; linarith
  have hcn_anti : jacobiCn k (y - K) = -jacobiCn k (y + K) := by
    have h := jacobiCn_antiperiodic hk (y - K); rw [← hK_split] at h; linarith
  have hdn_per : jacobiDn k (y - K) = jacobiDn k (y + K) := by
    have h := jacobiDn_periodic hk (y - K); rw [← hK_split] at h; exact h.symm
  have hD_pos : 0 < complexJacobiDenom k ((y : ℂ) + z₀) :=
    complexJacobiDenom_pos_of_cn_ne_zero (by rwa [him1])
  have hD_eq : complexJacobiDenom k ((y : ℂ) - z₀) = complexJacobiDenom k ((y : ℂ) + z₀) := by
    rw [complexJacobiDenom_def, complexJacobiDenom_def, hre1, him1, hre2, him2,
      jacobiSnExt_of_sq_lt_one hk, jacobiSnExt_of_sq_lt_one hk,
      hsn_anti, jacobiSnExt_neg, jacobiCnExt_neg, neg_sq, neg_sq]
  have hS_add : jacobiSn k (y + K) = jacobiCn k y / jacobiDn k y := by
    have hdy_pos : 0 < jacobiDn k y := jacobiDn_pos hk y
    have hdy2 : jacobiDn k y ^ 2 = 1 - k ^ 2 * jacobiSn k y ^ 2 := jacobiDn_sq hk.le y
    rw [jacobiSn_add hk y K, jacobiSn_legendreK hk, jacobiCn_legendreK hk, jacobiDn_legendreK hk]
    have hden1 : 1 - k ^ 2 * jacobiSn k y ^ 2 * 1 ^ 2 = jacobiDn k y ^ 2 := by rw [hdy2]; ring
    rw [hden1]
    field_simp [hdy_pos.ne']
    ring
  rw [complexJacobiSn_def, complexJacobiSn_def, hD_eq, hre1, him1, hre2, him2,
    jacobiSnExt_of_sq_lt_one hk, jacobiSnExt_of_sq_lt_one hk,
    jacobiCnExt_of_sq_lt_one hk, jacobiCnExt_of_sq_lt_one hk,
    jacobiDnExt_of_sq_lt_one hk, jacobiDnExt_of_sq_lt_one hk,
    hsn_anti, hcn_anti, hdn_per, jacobiSnExt_neg, jacobiCnExt_neg, jacobiDnExt_neg]
  have hDen_eq : complexJacobiDenom k ((y : ℂ) + z₀) =
      jacobiCnExt k' v ^ 2 + k ^ 2 * (jacobiCn k y / jacobiDn k y) ^ 2 * jacobiSnExt k' v ^ 2 := by
    rw [complexJacobiDenom_def, hre1, him1, jacobiSnExt_of_sq_lt_one hk, hS_add]
  have hDen_ne : jacobiCnExt k' v ^ 2 +
      k ^ 2 * (jacobiCn k y / jacobiDn k y) ^ 2 * jacobiSnExt k' v ^ 2 ≠ 0 := by
    rw [← hDen_eq]; exact hD_pos.ne'
  have hdy_C : (jacobiDn k y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (jacobiDn_pos hk y).ne'
  have hDen_C : ((jacobiCnExt (√(1 - k ^ 2)) v ^ 2 +
      k ^ 2 * (jacobiCn k y / jacobiDn k y) ^ 2 *
        jacobiSnExt (√(1 - k ^ 2)) v ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by simpa [k'] using hDen_ne)
  push_cast at hDen_C
  rw [hS_add, hDen_eq]
  dsimp only [k']
  push_cast
  field_simp [hDen_C, hdy_C]
  ring

end Papers.arxiv_2507_19769
