module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadar Tal, Oron Sabag, "Optimal Online
   Bookmaking for Any Number of Outcomes", arXiv:2506.16253 (v1),
   https://arxiv.org/abs/2506.16253v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import TauCeti.RingTheory.Polynomial.Hermite.Derivative
public import TauCeti.RingTheory.Polynomial.Hermite.Real
public import TauCeti.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Polynomial.Roots

/-!
# Probabilists' Hermite Polynomials, Stirling Diagonal Polynomials, and Gould's Identity

This module formalizes the analytic and combinatorial identities connecting probabilists' Hermite
polynomials $\mathrm{He}_K$ to Stirling numbers of the first kind under standard Lean axioms:

1. **Probabilists' Hermite polynomials and Rodrigues representation**: the standard normal density
   $\varphi(x) = \frac{1}{\sqrt{2\pi}} e^{-x^2/2}$, the Rodrigues derivative formula
   $\mathrm{He}_K(x) = (-1)^K \frac{1}{\varphi(x)} \frac{\mathrm{d}^K}{\mathrm{d}x^K} \varphi(x)$,
   three-term recurrence, and explicit coefficient expansion.
2. **Alternating binomial sums, Stirling codiagonal polynomials, and Gould's identity**: vanishing
   of alternating binomial sums of polynomials of degree $< n$, existence and explicit construction
   of degree-$\le 2n$ polynomials $G_n(d) = \genfrac{[}{]}{0pt}{}{d}{d-n}$, and Gould's closed-form
   evaluation $\sum_{m=0}^n (-1)^m \binom{2n}{n+m} \mathrm{s}(n+m, m) = \frac{(2n)!}{n! 2^n}$.

## Main declarations

- `Papers.arxiv_2506_16253.stdNormalPdf`,
  `Papers.arxiv_2506_16253.hermiteℝ_eval_eq_deriv_stdNormalPdf`,
  `Papers.arxiv_2506_16253.monic_hermiteℝ`, `Papers.arxiv_2506_16253.hermiteℝ_eval_add_two`,
  `Papers.arxiv_2506_16253.hermiteℝ_eval_eq_sum_half`.
- `Papers.arxiv_2506_16253.alternating_binomial_sum_of_natDegree_lt`,
  `Papers.arxiv_2506_16253.alternating_binomial_sum_of_degree_lt`,
  `Papers.arxiv_2506_16253.alternating_binomial_sum_eq_coeff_mul_factorial`.
- `Papers.arxiv_2506_16253.stirlingDiagPoly`,
  `Papers.arxiv_2506_16253.stirlingDiagPoly_natDegree_le`,
  `Papers.arxiv_2506_16253.stirlingDiagPoly_eval_nat`,
  `Papers.arxiv_2506_16253.exists_poly_stirlingFirst`,
  `Papers.arxiv_2506_16253.gould_stirling_identity`,
  `Papers.arxiv_2506_16253.gould_signed_stirling_identity`.

## Source correspondence

Source file: `main.tex` (arXiv:2506.16253v1)

- Section 3: `stdNormalPdf`,
  `hermiteℝ_eval_eq_deriv_stdNormalPdf`.
- Appendix D.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16253

open Polynomial Finset
open scoped Nat fwdDiff

/-! ### 1. Probabilists' Hermite Polynomials and Gaussian Density Representation -/

/-- The probability density function $\varphi(x) = \frac{1}{\sqrt{2\pi}} e^{-x^2/2}$ of the
standard normal distribution. -/
noncomputable def stdNormalPdf (x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2))

theorem stdNormalPdf_def (x : ℝ) :
    stdNormalPdf x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2)) := by rfl

@[simp, grind =]
theorem stdNormalPdf_apply (x : ℝ) :
    stdNormalPdf x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2)) := by rfl

/-- The standard normal probability density function $\varphi(x)$ is strictly positive for all
$x \in \mathbb{R}$. -/
theorem stdNormalPdf_pos (x : ℝ) : 0 < stdNormalPdf x :=
  mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos))) (Real.exp_pos _)

/-- Nonvanishing of $\varphi(x)$ on $\mathbb{R}$. -/
theorem stdNormalPdf_ne_zero (x : ℝ) : stdNormalPdf x ≠ 0 := (stdNormalPdf_pos x).ne'

private theorem iterate_deriv_const_mul (K : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    deriv^[K] (fun y : ℝ ↦ c * f y) = fun y : ℝ ↦ c * deriv^[K] f y := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; funext x
    exact deriv_const_mul_field c

/-- Rodrigues representation of the $K$-th probabilists' Hermite polynomial $\mathrm{He}_K$ in
terms of the $K$-th derivative of the standard normal density $\varphi$:
$\mathrm{He}_K(x) = (-1)^K \frac{1}{\varphi(x)} \frac{\mathrm{d}^K}{\mathrm{d}x^K} \varphi(x)$. -/
theorem hermiteℝ_eval_eq_deriv_stdNormalPdf (K : ℕ) (x : ℝ) :
    (TauCeti.hermiteℝ K).eval x =
      (-1 : ℝ) ^ K * (1 / stdNormalPdf x) * deriv^[K] stdNormalPdf x := by
  have hiter : deriv^[K] stdNormalPdf x =
      (1 / Real.sqrt (2 * Real.pi)) * deriv^[K] (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) x :=
    congrFun (iterate_deriv_const_mul K (1 / Real.sqrt (2 * Real.pi))
      (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2)))) x
  rw [hiter, Polynomial.deriv_gaussian_eq_hermite_mul_gaussian, ← TauCeti.eval_hermiteℝ]
  have hpdf : (1 / Real.sqrt (2 * Real.pi)) *
      ((-1 : ℝ) ^ K * (TauCeti.hermiteℝ K).eval x * Real.exp (-(x ^ 2 / 2))) =
      (-1 : ℝ) ^ K * (TauCeti.hermiteℝ K).eval x * stdNormalPdf x := by
    rw [stdNormalPdf_def]; ring
  rw [hpdf]
  have hne : stdNormalPdf x ≠ 0 := stdNormalPdf_ne_zero x
  have hsign : (-1 : ℝ) ^ K * (-1 : ℝ) ^ K = 1 := by rw [← mul_pow]; norm_num
  calc (TauCeti.hermiteℝ K).eval x
      = ((-1 : ℝ) ^ K * (-1 : ℝ) ^ K) * (TauCeti.hermiteℝ K).eval x *
          ((1 / stdNormalPdf x) * stdNormalPdf x) := by
        rw [hsign, one_div_mul_cancel hne, one_mul, mul_one]
    _ = (-1 : ℝ) ^ K * (1 / stdNormalPdf x) *
          ((-1 : ℝ) ^ K * (TauCeti.hermiteℝ K).eval x * stdNormalPdf x) := by ring

/-- Identification of `TauCeti.hermiteℝ K` with the real cast of `Polynomial.hermite K`. -/
theorem hermiteℝ_eq_map (K : ℕ) :
    TauCeti.hermiteℝ K = (Polynomial.hermite K).map (Int.castRingHom ℝ) := by
  apply Polynomial.funext; intro x
  rw [TauCeti.eval_hermiteℝ, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; rfl

/-- Coefficient cast identity for `TauCeti.hermiteℝ`. -/
@[local simp]
theorem coeff_hermiteℝ (K k : ℕ) :
    (TauCeti.hermiteℝ K).coeff k = ((Polynomial.hermite K).coeff k : ℝ) := by
  rw [hermiteℝ_eq_map, Polynomial.coeff_map, Int.coe_castRingHom]

/-- Degree identity $\mathrm{natDegree}(\mathrm{He}_K) = K$. -/
@[local simp]
theorem natDegree_hermiteℝ (K : ℕ) : (TauCeti.hermiteℝ K).natDegree = K := by
  rw [hermiteℝ_eq_map, (Polynomial.hermite_monic K).natDegree_map, Polynomial.natDegree_hermite]

/-- Monicity of the $K$-th probabilists' Hermite polynomial $\mathrm{He}_K$. -/
theorem monic_hermiteℝ (K : ℕ) : (TauCeti.hermiteℝ K).Monic := by
  rw [hermiteℝ_eq_map]; exact (Polynomial.hermite_monic K).map (Int.castRingHom ℝ)

/-- Base case $\mathrm{He}_0 = 1$. -/
@[local simp]
theorem hermiteℝ_zero : TauCeti.hermiteℝ 0 = 1 := by
  rw [hermiteℝ_eq_map, Polynomial.hermite_zero, Polynomial.map_C, map_one, Polynomial.C_1]

/-- Base case $\mathrm{He}_1 = X$. -/
@[local simp]
theorem hermiteℝ_one : TauCeti.hermiteℝ 1 = X := by
  rw [hermiteℝ_eq_map, Polynomial.hermite_one, Polynomial.map_X]

/-- Three-term polynomial recurrence
$\mathrm{He}_{n+2} = X \mathrm{He}_{n+1} - (n+1)\mathrm{He}_n$. -/
theorem hermiteℝ_add_two (n : ℕ) :
    TauCeti.hermiteℝ (n + 2) =
      X * TauCeti.hermiteℝ (n + 1) - C ((n + 1 : ℕ) : ℝ) * TauCeti.hermiteℝ n := by
  simp only [hermiteℝ_eq_map, Polynomial.hermite_add_two, nsmul_eq_mul, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_X, Polynomial.map_natCast, Polynomial.C_eq_natCast]

/-- Pointwise three-term recurrence
$\mathrm{He}_{n+2}(x) = x \mathrm{He}_{n+1}(x) - (n+1)\mathrm{He}_n(x)$. -/
theorem hermiteℝ_eval_add_two (n : ℕ) (x : ℝ) :
    (TauCeti.hermiteℝ (n + 2)).eval x =
      x * (TauCeti.hermiteℝ (n + 1)).eval x -
        ((n + 1 : ℕ) : ℝ) * (TauCeti.hermiteℝ n).eval x := by
  rw [hermiteℝ_add_two]; simp

private theorem factorial_two_mul_eq_doubleFactorial_mul (n : ℕ) :
    ((2 * n).factorial : ℝ) = ((2 * n - 1)‼ : ℝ) * (2 : ℝ) ^ n * (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    have h2' : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [h2', h2, Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n),
      Nat.doubleFactorial_add_one, Nat.factorial_succ n, pow_succ]
    push_cast; rw [ih]; ring

/-- Explicit coefficient summation expansion of the $K$-th probabilists' Hermite polynomial:
$\mathrm{He}_K(x) = K! \sum_{n=0}^{\lfloor K/2 \rfloor} \frac{(-1)^n}{n! (K - 2n)!}
\frac{x^{K - 2n}}{2^n}$. -/
theorem hermiteℝ_eval_eq_sum_half (K : ℕ) (x : ℝ) :
    (TauCeti.hermiteℝ K).eval x =
      (K.factorial : ℝ) *
        ∑ n ∈ Finset.range (K / 2 + 1),
          ((-1 : ℝ) ^ n / ((n.factorial : ℝ) * ((K - 2 * n).factorial : ℝ))) *
            (x ^ (K - 2 * n) / (2 : ℝ) ^ n) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (by rw [natDegree_hermiteℝ])),
    Finset.mul_sum]
  have hfilter :
      ∑ k ∈ Finset.range (K + 1), (TauCeti.hermiteℝ K).coeff k * x ^ k =
        ∑ k ∈ (Finset.range (K + 1)).filter (fun k ↦ Even (K + k)),
          (TauCeti.hermiteℝ K).coeff k * x ^ k := by
    refine (Finset.sum_filter_of_ne ?_).symm
    intro k _ hne; by_contra hodd'
    have hodd : Odd (K + k) := Nat.not_even_iff_odd.mp hodd'
    exact hne (by simp [coeff_hermiteℝ, Polynomial.coeff_hermite_of_odd_add hodd])
  rw [hfilter]; symm
  refine Finset.sum_bij (fun n _ ↦ K - 2 * n) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_range]
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    exact ⟨by omega, ⟨K - n, by omega⟩⟩
  · intro n₁ hn₁ n₂ hn₂ _
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₁)
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₂)
    omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hkle : k ≤ K := Nat.lt_succ_iff.mp hk.1
    rcases (Nat.even_sub hkle).mpr (Nat.even_add.mp hk.2) with ⟨n, hn⟩
    exact ⟨n, Finset.mem_range.mpr (by omega), by omega⟩
  · intro n hn
    have hn' : 2 * n ≤ K := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn); omega
    have hK : K = 2 * n + (K - 2 * n) := by omega
    have hcoeff : (Polynomial.hermite K).coeff (K - 2 * n) =
        (-1) ^ n * ↑(2 * n - 1)‼ * ↑(K.choose (K - 2 * n)) := by
      have h1 := Polynomial.coeff_hermite_explicit n (K - 2 * n)
      rwa [← hK] at h1
    rw [coeff_hermiteℝ, hcoeff]; push_cast
    have hchoose :
        (K.choose (K - 2 * n) : ℝ) * ((K - 2 * n).factorial : ℝ) * ((2 * n).factorial : ℝ) =
          (K.factorial : ℝ) := by
      have hsub : K - (K - 2 * n) = 2 * n := by omega
      have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le K (2 * n))
      rw [hsub] at hnat; exact_mod_cast hnat
    have : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    have : ((K - 2 * n).factorial : ℝ) ≠ 0 := by positivity
    have : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [← hchoose, factorial_two_mul_eq_doubleFactorial_mul n]; field_simp

/-! ### 2. Alternating Binomial Sums, Stirling Polynomiality, and Gould's Identity -/

private theorem alternating_binomial_sum_eq_fwdDiff_iter (n : ℕ) (f : ℝ → ℝ) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * f (j : ℝ) =
      (-1 : ℝ) ^ n * (Δ_[1]^[n] f 0) := by
  rw [fwdDiff_iter_eq_sum_shift (1 : ℝ) f n 0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, nsmul_eq_mul, mul_one, zero_add]
  have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - j) = (-1 : ℝ) ^ j := by
    have h1 : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - j) * (-1 : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjle]
    have h2 : (-1 : ℝ) ^ (n - j) * (-1 : ℝ) ^ (n - j) = 1 := by rw [← mul_pow]; norm_num
    calc (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - j)
        = ((-1 : ℝ) ^ (n - j) * (-1 : ℝ) ^ (n - j)) * (-1 : ℝ) ^ j := by rw [h1]; ring
      _ = (-1 : ℝ) ^ j := by rw [h2, one_mul]
  calc (-1 : ℝ) ^ j * (n.choose j : ℝ) * f (j : ℝ)
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - j)) * (n.choose j : ℝ) * f (j : ℝ) := by rw [hpow]
    _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * f (j : ℝ)) := by ring

/-- For any $k < m$, the alternating binomial power sum
$\sum_{j=0}^m (-1)^j \binom{m}{j} j^k$ vanishes. -/
theorem alternating_binomial_sum_pow_eq_zero {m k : ℕ} (hk : k < m) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) * (j : ℝ) ^ k = 0 := by
  rw [alternating_binomial_sum_eq_fwdDiff_iter m (fun x : ℝ ↦ x ^ k),
    fwdDiff_iter_pow_eq_zero_of_lt hk]; simp

/-- The $m$-th alternating binomial power sum satisfies
$\sum_{j=0}^m (-1)^j \binom{m}{j} j^m = (-1)^m m!$. -/
theorem alternating_binomial_sum_pow_self (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) * (j : ℝ) ^ m =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) := by
  rw [alternating_binomial_sum_eq_fwdDiff_iter m (fun x : ℝ ↦ x ^ m),
    fwdDiff_iter_eq_factorial]; simp

/-- If a real polynomial $P$ has degree strictly less than $n$ (in the sense that $P \neq 0$
implies $\mathrm{natDegree}(P) < n$), then $\sum_{j=0}^n (-1)^j \binom{n}{j} P(j) = 0$. -/
theorem alternating_binomial_sum_of_natDegree_lt {n : ℕ} {P : Polynomial ℝ}
    (hP : P ≠ 0 → P.natDegree < n) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * P.eval (j : ℝ) = 0 := by
  by_cases h0 : P = 0
  · subst h0; simp
  · rw [alternating_binomial_sum_eq_fwdDiff_iter n P.eval,
      Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (hP h0)]; simp

/-- If a real polynomial $P$ satisfies $\deg(P) < n$, then
$\sum_{j=0}^n (-1)^j \binom{n}{j} P(j) = 0$. -/
theorem alternating_binomial_sum_of_degree_lt {n : ℕ} {P : Polynomial ℝ}
    (hP : P.degree < (n : WithBot ℕ)) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * P.eval (j : ℝ) = 0 :=
  alternating_binomial_sum_of_natDegree_lt fun h0 ↦ by
    rwa [Polynomial.degree_eq_natDegree h0, Nat.cast_lt] at hP

/-- For any polynomial $P \in \mathbb{R}[X]$ of degree at most $n$,
$\sum_{j=0}^n (-1)^j \binom{n}{j} P(j) = (-1)^n n! [X^n] P$. -/
theorem alternating_binomial_sum_eq_coeff_mul_factorial (n : ℕ) {P : Polynomial ℝ}
    (hP : P.natDegree ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * P.eval (j : ℝ) =
      (-1 : ℝ) ^ n * (n.factorial : ℝ) * P.coeff n := by
  rcases lt_or_eq_of_le hP with hlt | heq
  · rw [alternating_binomial_sum_of_natDegree_lt (fun _ ↦ hlt),
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  · rw [alternating_binomial_sum_eq_fwdDiff_iter n P.eval]
    conv_lhs => rw [← heq]
    rw [Polynomial.fwdDiff_iter_degree_eq_factorial]
    simp only [heq, Polynomial.leadingCoeff, Pi.smul_apply, Pi.natCast_apply, smul_eq_mul]; ring

private noncomputable def monomialAntideriv (m : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    C ((m.stirlingSecond j : ℝ) / ((j : ℝ) + 1)) * descPochhammer ℝ (j + 1)

private theorem monomialAntideriv_eval_zero (m : ℕ) :
    (monomialAntideriv m).eval 0 = 0 := by
  unfold monomialAntideriv; rw [Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Polynomial.eval_mul, descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
    zero_mul, mul_zero]

private theorem monomialAntideriv_fwdDiff_eval (m : ℕ) (x : ℝ) :
    (monomialAntideriv m).eval (x + 1) - (monomialAntideriv m).eval x = x ^ m := by
  unfold monomialAntideriv
  rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, ← Finset.sum_sub_distrib,
    TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval m x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, ← mul_sub]
  have hfd := congrFun (TauCeti.fwdDiff_descPochhammer_succ_eval (R := ℝ) j) x
  simp only [fwdDiff, Nat.cast_add, Nat.cast_one] at hfd
  rw [hfd]
  have : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem monomialAntideriv_coeff_of_gt {m k : ℕ} (hk : m + 1 < k) :
    (monomialAntideriv m).coeff k = 0 := by
  unfold monomialAntideriv; rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_C_mul_le _ _).trans_lt ?_)
  rw [TauCeti.descPochhammer_natDegree]; omega

private theorem monomialAntideriv_coeff_succ (m : ℕ) :
    (monomialAntideriv m).coeff (m + 1) = 1 / ((m : ℝ) + 1) := by
  unfold monomialAntideriv
  rw [Polynomial.finsetSum_coeff, Finset.sum_range_succ]
  have hzero : ∑ j ∈ Finset.range m,
      (C ((m.stirlingSecond j : ℝ) / ((j : ℝ) + 1)) *
        descPochhammer ℝ (j + 1)).coeff (m + 1) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjlt : j < m := Finset.mem_range.mp hj
    refine Polynomial.coeff_eq_zero_of_natDegree_lt
      ((Polynomial.natDegree_C_mul_le _ _).trans_lt ?_)
    rw [TauCeti.descPochhammer_natDegree]; omega
  rw [hzero, zero_add, Polynomial.coeff_C_mul, Nat.stirlingSecond_self, Nat.cast_one]
  have hlead : (descPochhammer ℝ (m + 1)).coeff (m + 1) = 1 := by
    have hmon := TauCeti.monic_descPochhammer (R := ℝ) (m + 1)
    rwa [Polynomial.Monic, Polynomial.leadingCoeff, TauCeti.descPochhammer_natDegree] at hmon
  rw [hlead, mul_one]

/-- The $n$-th Stirling diagonal polynomial $G_n \in \mathbb{R}[X]$ of degree at most $2n$ such
that $G_n(d) = \genfrac{[}{]}{0pt}{}{d}{d-n}$ for all $d \ge n$ and $G_n(d) = 0$ for all
$0 \le d < n$. -/
noncomputable def stirlingDiagPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 =>
      ∑ m ∈ Finset.range (2 * n + 1),
        C ((stirlingDiagPoly n).coeff m) *
          ∑ j ∈ Finset.range (m + 2),
            C (((m + 1).stirlingSecond j : ℝ) / ((j : ℝ) + 1)) * descPochhammer ℝ (j + 1)

@[simp]
theorem stirlingDiagPoly_zero : stirlingDiagPoly 0 = 1 := by rfl

private theorem stirlingDiagPoly_succ (n : ℕ) :
    stirlingDiagPoly (n + 1) =
      ∑ m ∈ Finset.range (2 * n + 1),
        C ((stirlingDiagPoly n).coeff m) * monomialAntideriv (m + 1) := by rfl

/-- For every $n \in \mathbb{N}$, the Stirling diagonal polynomial $G_n$ has degree at most
$2n$. -/
theorem stirlingDiagPoly_natDegree_le (n : ℕ) :
    (stirlingDiagPoly n).natDegree ≤ 2 * n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [stirlingDiagPoly_succ, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk; rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmle : m ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Polynomial.coeff_C_mul, monomialAntideriv_coeff_of_gt (by omega), mul_zero]

/-- For $n \ge 1$, the Stirling diagonal polynomial $G_n$ vanishes at $0$. -/
theorem stirlingDiagPoly_eval_zero_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (stirlingDiagPoly n).eval 0 = 0 := by
  rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩
  rw [add_comm 1 k, stirlingDiagPoly_succ, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [Polynomial.eval_mul, monomialAntideriv_eval_zero, mul_zero]

/-- Forward difference identity $G_{n+1}(x + 1) - G_{n+1}(x) = x G_n(x)$. -/
theorem stirlingDiagPoly_fwdDiff_eval (n : ℕ) (x : ℝ) :
    (stirlingDiagPoly (n + 1)).eval (x + 1) - (stirlingDiagPoly (n + 1)).eval x =
      x * (stirlingDiagPoly n).eval x := by
  rw [stirlingDiagPoly_succ, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
    ← Finset.sum_sub_distrib]
  have hsum : ∑ m ∈ Finset.range (2 * n + 1),
      ((C ((stirlingDiagPoly n).coeff m) * monomialAntideriv (m + 1)).eval (x + 1) -
        (C ((stirlingDiagPoly n).coeff m) * monomialAntideriv (m + 1)).eval x) =
      x * ∑ m ∈ Finset.range (2 * n + 1), (stirlingDiagPoly n).coeff m * x ^ m := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, ← mul_sub,
      monomialAntideriv_fwdDiff_eval, pow_succ']; ring
  rw [hsum]; congr 1
  exact (Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le (stirlingDiagPoly_natDegree_le n)) x).symm

/-- For every $n, d \in \mathbb{N}$, evaluating $G_n$ at $d$ gives the unsigned Stirling number of
the first kind $\genfrac{[}{]}{0pt}{}{d}{d-n}$ when $n \le d$, and $0$ when $d < n$. -/
theorem stirlingDiagPoly_eval_nat_ite (n d : ℕ) :
    (stirlingDiagPoly n).eval (d : ℝ) =
      if n ≤ d then (Nat.stirlingFirst d (d - n) : ℝ) else 0 := by
  induction n generalizing d with
  | zero => simp [Nat.stirlingFirst_self]
  | succ n ih =>
    induction d with
    | zero => rw [Nat.cast_zero, stirlingDiagPoly_eval_zero_of_pos (Nat.succ_pos n)]; simp
    | succ d ihd =>
      have hstep := stirlingDiagPoly_fwdDiff_eval n (d : ℝ)
      have heval : (stirlingDiagPoly (n + 1)).eval ((d + 1 : ℕ) : ℝ) =
          (stirlingDiagPoly (n + 1)).eval (d : ℝ) +
            (d : ℝ) * (stirlingDiagPoly n).eval (d : ℝ) := by push_cast; linarith
      rw [heval, ihd, ih d]
      rcases lt_trichotomy d n with hlt | heq | hgt
      · simp [show ¬ (n + 1 ≤ d + 1) by omega, show ¬ (n + 1 ≤ d) by omega,
          show ¬ (n ≤ d) by omega]
      · subst heq
        simp only [le_rfl, show ¬ (d + 1 ≤ d) by omega, ↓reduceIte, Nat.sub_self,
          Nat.stirlingFirst_succ_zero, Nat.cast_zero, zero_add]
        cases d <;> simp
      · have h2 : n + 1 ≤ d := by omega
        simp only [show n + 1 ≤ d + 1 by omega, h2, show n ≤ d by omega, ↓reduceIte]
        obtain ⟨k, hk⟩ : ∃ k, d = n + 1 + k := Nat.exists_eq_add_of_le h2
        rw [show d + 1 - (n + 1) = k + 1 by omega, show d - (n + 1) = k by omega,
          show d - n = k + 1 by omega, Nat.stirlingFirst_succ_succ]; push_cast; ring

/-- For all $d \ge n$, the polynomial $G_n$ evaluates at $d$ to the unsigned Stirling number of
the first kind $\genfrac{[}{]}{0pt}{}{d}{d-n}$. -/
theorem stirlingDiagPoly_eval_nat (n d : ℕ) (hd : n ≤ d) :
    (stirlingDiagPoly n).eval (d : ℝ) = (Nat.stirlingFirst d (d - n) : ℝ) := by
  rw [stirlingDiagPoly_eval_nat_ite, ite_eq_left_iff.mpr (fun h ↦ (h hd).elim)]

/-- For all $d < n$, the polynomial $G_n$ vanishes at $d$. -/
theorem stirlingDiagPoly_eval_of_lt {n d : ℕ} (hd : d < n) :
    (stirlingDiagPoly n).eval (d : ℝ) = 0 := by
  rw [stirlingDiagPoly_eval_nat_ite, ite_eq_right_iff.mpr (fun h ↦ (not_le_of_gt hd h).elim)]

/-- Polynomiality of the unsigned Stirling numbers of the first kind along fixed codiagonals:
for every $n \in \mathbb{N}$, there exists a polynomial $G \in \mathbb{R}[X]$ of degree at most
$2n$ such that $G(d) = \genfrac{[}{]}{0pt}{}{d}{d-n}$ for all $d \ge n$. -/
theorem exists_poly_stirlingFirst (n : ℕ) :
    ∃ G : Polynomial ℝ, G.natDegree ≤ 2 * n ∧
      ∀ d : ℕ, n ≤ d → G.eval (d : ℝ) = (Nat.stirlingFirst d (d - n) : ℝ) :=
  ⟨stirlingDiagPoly n, stirlingDiagPoly_natDegree_le n, stirlingDiagPoly_eval_nat n⟩

/-- The degree-$2n$ coefficient of the Stirling diagonal polynomial $G_n$ is
$\frac{1}{2^n n!}$. -/
theorem stirlingDiagPoly_coeff_two_mul (n : ℕ) :
    (stirlingDiagPoly n).coeff (2 * n) = 1 / ((2 : ℝ) ^ n * (n.factorial : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, stirlingDiagPoly_succ,
      Polynomial.finsetSum_coeff, Finset.sum_range_succ]
    have hzero : ∑ m ∈ Finset.range (2 * n),
        (C ((stirlingDiagPoly n).coeff m) * monomialAntideriv (m + 1)).coeff (2 * n + 2) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        have := Finset.mem_range.mp hm
        rw [Polynomial.coeff_C_mul, monomialAntideriv_coeff_of_gt (by omega), mul_zero]
    rw [hzero, zero_add, Polynomial.coeff_C_mul, ih,
      monomialAntideriv_coeff_succ (2 * n + 1), pow_succ, Nat.factorial_succ]; push_cast
    have : (2 : ℝ) ^ n ≠ 0 := by positivity
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [show (2 : ℝ) * (n : ℝ) + 1 + 1 = 2 * ((n : ℝ) + 1) by ring]; field_simp

/-- Gould's identity for unsigned Stirling numbers of the first kind:
$\sum_{d=0}^{2n} (-1)^d \binom{2n}{d} \genfrac{[}{]}{0pt}{}{d}{d-n} = \frac{(2n)!}{n! 2^n}$. -/
theorem gould_stirling_identity (n : ℕ) :
    ∑ d ∈ Finset.range (2 * n + 1),
      (-1 : ℝ) ^ d * ((2 * n).choose d : ℝ) *
        (if n ≤ d then (Nat.stirlingFirst d (d - n) : ℝ) else 0) =
      ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) * (2 : ℝ) ^ n) := by
  have hsum : ∑ d ∈ Finset.range (2 * n + 1), (-1 : ℝ) ^ d * ((2 * n).choose d : ℝ) *
      (if n ≤ d then (Nat.stirlingFirst d (d - n) : ℝ) else 0) =
    ∑ d ∈ Finset.range (2 * n + 1),
      (-1 : ℝ) ^ d * ((2 * n).choose d : ℝ) * (stirlingDiagPoly n).eval (d : ℝ) :=
    Finset.sum_congr rfl fun d _ ↦ by rw [stirlingDiagPoly_eval_nat_ite]
  rw [hsum, alternating_binomial_sum_eq_coeff_mul_factorial (2 * n)
    (stirlingDiagPoly_natDegree_le n), stirlingDiagPoly_coeff_two_mul,
    show (-1 : ℝ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num]; ring

/-- Re-indexed form of Gould's identity with $d = n + m$:
$\sum_{m=0}^n (-1)^m \binom{2n}{n+m} \genfrac{[}{]}{0pt}{}{n+m}{m} =
(-1)^n \frac{(2n)!}{n! 2^n}$. -/
theorem gould_reindexed_stirling_identity (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ m * ((2 * n).choose (n + m) : ℝ) * (Nat.stirlingFirst (n + m) m : ℝ) =
      (-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) * (2 : ℝ) ^ n) := by
  have hg := gould_stirling_identity n
  rw [show 2 * n + 1 = n + (n + 1) by omega, Finset.sum_range_add] at hg
  have hlow : ∑ d ∈ Finset.range n, (-1 : ℝ) ^ d * ((2 * n).choose d : ℝ) *
      (if n ≤ d then (Nat.stirlingFirst d (d - n) : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun d hd ↦ by simp [not_le_of_gt (Finset.mem_range.mp hd)]
  rw [hlow, zero_add] at hg
  have hshift : ∑ m ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ m * ((2 * n).choose (n + m) : ℝ) * (Nat.stirlingFirst (n + m) m : ℝ) =
    (-1 : ℝ) ^ n * ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n + m) * ((2 * n).choose (n + m) : ℝ) *
      (if n ≤ n + m then (Nat.stirlingFirst (n + m) (n + m - n) : ℝ) else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Nat.le_add_right n m, ↓reduceIte, Nat.add_sub_cancel_left, pow_add]
    have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    calc (-1 : ℝ) ^ m * ((2 * n).choose (n + m) : ℝ) * (Nat.stirlingFirst (n + m) m : ℝ)
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (-1 : ℝ) ^ m *
            ((2 * n).choose (n + m) : ℝ) * (Nat.stirlingFirst (n + m) m : ℝ) := by rw [h1, one_mul]
      _ = (-1 : ℝ) ^ n * (((-1 : ℝ) ^ n * (-1 : ℝ) ^ m) * ((2 * n).choose (n + m) : ℝ) *
            (Nat.stirlingFirst (n + m) m : ℝ)) := by ring
  rw [hshift, hg, mul_div_assoc]

/-- Re-indexed signed form of Gould's identity:
$\sum_{m=0}^n (-1)^m \binom{2n}{n+m} \mathrm{s}(n+m, m) = \frac{(2n)!}{n! 2^n}$,
where $\mathrm{s}(n+m, m) = (-1)^n \genfrac{[}{]}{0pt}{}{n+m}{m}$. -/
theorem gould_signed_stirling_identity (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ m * ((2 * n).choose (n + m) : ℝ) *
        ((-1 : ℝ) ^ n * (Nat.stirlingFirst (n + m) m : ℝ)) =
      ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) * (2 : ℝ) ^ n) := by
  have h1 : ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * ((2 * n).choose (n + m) : ℝ) *
      ((-1 : ℝ) ^ n * (Nat.stirlingFirst (n + m) m : ℝ)) =
    (-1 : ℝ) ^ n * ∑ m ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ m * ((2 * n).choose (n + m) : ℝ) * (Nat.stirlingFirst (n + m) m : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [h1, gould_reindexed_stirling_identity]
  have h2 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) * (2 : ℝ) ^ n))
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((2 * n).factorial : ℝ) /
          ((n.factorial : ℝ) * (2 : ℝ) ^ n) := by ring
    _ = ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) * (2 : ℝ) ^ n) := by rw [h2, one_mul]

end Papers.arxiv_2506_16253
