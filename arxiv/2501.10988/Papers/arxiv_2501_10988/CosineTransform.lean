module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balint Negyesi, Cornelis W. Oosterlee, "A
   numerical Fourier cosine expansion method with higher order Taylor schemes for fully coupled
   FBSDEs", arXiv:2501.10988, https://arxiv.org/abs/2501.10988. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Finite Fourier Cosine Expansions, Analytical Derivatives, and Type-II DCT Recovery

This module develops the Fourier cosine expansion (COS) and Type-II Discrete Cosine Transform
(DCT-II) infrastructure used in the backward-COS discretization of coupled forward-backward
stochastic differential equations on a truncated spatial interval $[a, b]$:

1. **Halved-zero summation and finite cosine expansions**: `halvedZeroWeight`, `halvedZeroSum`,
   and `cosExpansion`, together with algebraic, recurrence, linearity, and triangle-inequality
   identities for finite $\sideset{}{'}\sum_{k=0}^{K-1}$ series whose $k = 0$ mode is halved.
2. **Exact analytical spatial derivatives**: closed-form first and second spatial derivative
   series `cosExpansionDeriv1` and `cosExpansionDeriv2`, smoothness (`contDiff_cosExpansion`),
   and exact pointwise differentiation identities (`hasDerivAt_cosExpansion`,
   `deriv_cosExpansion`, `hasDerivAt_cosExpansionDeriv1`, `deriv_cosExpansionDeriv1`,
   `deriv_deriv_cosExpansion`) showing that differentiating finite cosine decoupling fields
   introduces zero spatial discretization error.
3. **Continuous Fourier cosine coefficients and orthogonality**: `cosFourierCoeff`, exact
   $L^2([a, b])$ orthogonality of the cosine modes (`integral_cos_mode_mul_cos_mode`), and exact
   coefficient recovery for finite cosine expansions (`cosFourierCoeff_cosExpansion`).
4. **Midpoint spatial grid, DCT-II recovery, and $O(K^{-2})$ quadrature error**: midpoint grid
   nodes `dctGridPoint` and Type-II DCT coefficients `dctCoeff`, the grid phase identity
   (`dctGridPoint_phase_eq`), discrete orthogonality on `Fin K` (`sum_cos_dct_mul_cos_dct`),
   exact discrete recovery of finite cosine expansions (`dctCoeff_cosExpansion`), and
   quantitative $O(K^{-2})$ midpoint-quadrature error bounds
   (`abs_cosFourierCoeff_sub_dctCoeff_le`, `abs_cosFourierCoeff_sub_dctCoeff_le_of_bounds`).

## Main declarations

- `Papers.arxiv_2501_10988.halvedZeroWeight`, `Papers.arxiv_2501_10988.halvedZeroSum`,
  `Papers.arxiv_2501_10988.cosExpansion`.
- `Papers.arxiv_2501_10988.cosExpansionDeriv1`, `Papers.arxiv_2501_10988.cosExpansionDeriv2`,
  `Papers.arxiv_2501_10988.contDiff_cosExpansion`,
  `Papers.arxiv_2501_10988.contDiff_cosExpansionDeriv1`,
  `Papers.arxiv_2501_10988.contDiff_cosExpansionDeriv2`,
  `Papers.arxiv_2501_10988.hasDerivAt_cosExpansion`,
  `Papers.arxiv_2501_10988.deriv_cosExpansion`,
  `Papers.arxiv_2501_10988.hasDerivAt_cosExpansionDeriv1`,
  `Papers.arxiv_2501_10988.deriv_cosExpansionDeriv1`,
  `Papers.arxiv_2501_10988.deriv_deriv_cosExpansion`.
- `Papers.arxiv_2501_10988.cosFourierCoeff`,
  `Papers.arxiv_2501_10988.integral_cos_mode_mul_cos_mode`,
  `Papers.arxiv_2501_10988.cosFourierCoeff_cosExpansion`,
  `Papers.arxiv_2501_10988.cosFourierCoeff_cosExpansion_of_le`.
- `Papers.arxiv_2501_10988.dctGridPoint`, `Papers.arxiv_2501_10988.dctGridPoint_mem_Ioo`,
  `Papers.arxiv_2501_10988.dctGridPoint_mem_Icc`, `Papers.arxiv_2501_10988.dctCoeff`,
  `Papers.arxiv_2501_10988.dctCoeff_add`, `Papers.arxiv_2501_10988.dctCoeff_sub`,
  `Papers.arxiv_2501_10988.dctCoeff_const_mul`,
  `Papers.arxiv_2501_10988.dctGridPoint_phase_eq`,
  `Papers.arxiv_2501_10988.sum_cos_dct_mul_cos_dct`,
  `Papers.arxiv_2501_10988.dctCoeff_cosExpansion`,
  `Papers.arxiv_2501_10988.abs_cosFourierCoeff_sub_dctCoeff_le`,
  `Papers.arxiv_2501_10988.abs_cosFourierCoeff_sub_dctCoeff_le_of_bounds`.

## Source correspondence

Corresponds to `arXiv:2501.10988v1`, Section 3:
- `\label{eq:def:cosine_expansion_coefficients}` (lines 250–253): `halvedZeroWeight`,
  `halvedZeroSum`, `cosFourierCoeff`, `integral_cos_mode_mul_cos_mode`,
  `cosFourierCoeff_cosExpansion`.
- `\label{eq:derivative_approximations:0}` (lines 431–435): `cosExpansion`.
- `\label{eq:derivative_approximations:1}` and `\label{eq:derivative_approximations:2}`
  (lines 437–453, 522): `cosExpansionDeriv1`, `cosExpansionDeriv2`, `contDiff_cosExpansion`,
  `hasDerivAt_cosExpansion`, `deriv_cosExpansion`, `hasDerivAt_cosExpansionDeriv1`,
  `deriv_cosExpansionDeriv1`, `deriv_deriv_cosExpansion`.
- `\label{eq:dct:discretization}` and `\label{eq:dct_approximation}` (lines 454–464):
  `dctGridPoint`, `dctGridPoint_mem_Ioo`, `dctCoeff`, `dctGridPoint_phase_eq`,
  `sum_cos_dct_mul_cos_dct`, `dctCoeff_cosExpansion`.
- Section 3.3 (`\label{sec:computational_complexity}`, line 513): quantitative $O(K^{-2})$
  midpoint-quadrature error bounds `abs_cosFourierCoeff_sub_dctCoeff_le` and
  `abs_cosFourierCoeff_sub_dctCoeff_le_of_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_10988

open scoped ContDiff
open MeasureTheory ProbabilityTheory Set

/-! ### 1. Halved-Zero Summation and Finite COS Expansion -/

/-- Mode weight equal to $1/2$ at $k = 0$ and $1$ for $k \ge 1$, implementing the halved-zero
summation convention $\sideset{}{'}\sum_k$. -/
def halvedZeroWeight (k : ℕ) : ℝ :=
  if k = 0 then (1 / 2 : ℝ) else 1

/-- Definitional unfolding of `halvedZeroWeight`. -/
theorem halvedZeroWeight_def (k : ℕ) :
    halvedZeroWeight k = if k = 0 then (1 / 2 : ℝ) else 1 := rfl

@[simp, grind =]
theorem halvedZeroWeight_zero : halvedZeroWeight 0 = 1 / 2 := rfl

@[simp, grind =]
theorem halvedZeroWeight_succ (k : ℕ) : halvedZeroWeight (k + 1) = 1 :=
  ite_eq_right (Nat.succ_ne_zero k)

/-- For $k \neq 0$, `halvedZeroWeight k` equals $1$. -/
theorem halvedZeroWeight_of_ne_zero {k : ℕ} (hk : k ≠ 0) : halvedZeroWeight k = 1 :=
  ite_eq_right hk

/-- Every `halvedZeroWeight` is strictly positive. -/
theorem halvedZeroWeight_pos (k : ℕ) : 0 < halvedZeroWeight k := by
  rw [halvedZeroWeight_def]
  split_ifs <;> positivity

/-- Every `halvedZeroWeight` is nonnegative. -/
theorem halvedZeroWeight_nonneg (k : ℕ) : 0 ≤ halvedZeroWeight k :=
  (halvedZeroWeight_pos k).le

/-- Every `halvedZeroWeight` is at most $1$. -/
theorem halvedZeroWeight_le_one (k : ℕ) : halvedZeroWeight k ≤ 1 := by
  rw [halvedZeroWeight_def]
  split_ifs <;> norm_num

/-- Finite $K$-term halved-zero sum $\sum_{k=0}^{K-1} w_k g(k)$ with $w_0 = 1/2$ and $w_k = 1$
for $k \ge 1$. -/
def halvedZeroSum (K : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, halvedZeroWeight k * g k

/-- Definitional unfolding of `halvedZeroSum`. -/
theorem halvedZeroSum_def (K : ℕ) (g : ℕ → ℝ) :
    halvedZeroSum K g = ∑ k ∈ Finset.range K, halvedZeroWeight k * g k := rfl

@[simp, grind =]
theorem halvedZeroSum_apply (K : ℕ) (g : ℕ → ℝ) :
    halvedZeroSum K g = ∑ k ∈ Finset.range K, halvedZeroWeight k * g k := rfl

/-- The $0$-term halved-zero sum vanishes. -/
theorem halvedZeroSum_zero (g : ℕ → ℝ) : halvedZeroSum 0 g = 0 := by
  simp

/-- The $1$-term halved-zero sum equals $\frac{1}{2} g(0)$. -/
theorem halvedZeroSum_one (g : ℕ → ℝ) : halvedZeroSum 1 g = (1 / 2 : ℝ) * g 0 := by
  simp

/-- Step recurrence for `halvedZeroSum` when $K > 0$: appending index $K \ge 1$ adds $g(K)$
with unit weight. -/
theorem halvedZeroSum_succ_of_pos {K : ℕ} (hK : 0 < K) (g : ℕ → ℝ) :
    halvedZeroSum (K + 1) g = halvedZeroSum K g + g K := by
  rw [halvedZeroSum_def, halvedZeroSum_def, Finset.sum_range_succ,
    halvedZeroWeight_of_ne_zero hK.ne', one_mul]

/-- Additivity of `halvedZeroSum` in the summand sequence. -/
theorem halvedZeroSum_add (K : ℕ) (f g : ℕ → ℝ) :
    halvedZeroSum K (fun k ↦ f k + g k) = halvedZeroSum K f + halvedZeroSum K g := by
  simp only [halvedZeroSum_def, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `halvedZeroSum` in the summand sequence. -/
theorem halvedZeroSum_sub (K : ℕ) (f g : ℕ → ℝ) :
    halvedZeroSum K (fun k ↦ f k - g k) = halvedZeroSum K f - halvedZeroSum K g := by
  simp only [halvedZeroSum_def, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `halvedZeroSum`. -/
theorem halvedZeroSum_const_mul (K : ℕ) (c : ℝ) (g : ℕ → ℝ) :
    halvedZeroSum K (fun k ↦ c * g k) = c * halvedZeroSum K g := by
  rw [halvedZeroSum_def, halvedZeroSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Triangle inequality for `halvedZeroSum`. -/
theorem abs_halvedZeroSum_le (K : ℕ) (g : ℕ → ℝ) :
    |halvedZeroSum K g| ≤ halvedZeroSum K (fun k ↦ |g k|) := by
  rw [halvedZeroSum_def, halvedZeroSum_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
  rw [abs_mul, abs_of_nonneg (halvedZeroWeight_nonneg k)]

/-- Finite $K$-term Fourier cosine expansion on $[a, b]$:
$\sideset{}{'}\sum_{k=0}^{K-1} c_k \cos\!\left(\frac{k \pi (x - a)}{b - a}\right)$. -/
def cosExpansion (a b : ℝ) (K : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  halvedZeroSum K fun k ↦ c k * Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a))

/-- Definitional unfolding of `cosExpansion`. -/
theorem cosExpansion_def (a b : ℝ) (K : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    cosExpansion a b K c x =
      halvedZeroSum K fun k ↦ c k * Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a)) := rfl

@[simp, grind =]
theorem cosExpansion_apply (a b : ℝ) (K : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    cosExpansion a b K c x =
      halvedZeroSum K fun k ↦ c k * Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a)) := rfl

/-! ### 2. Exact Analytical First and Second Spatial Derivatives -/

/-- Exact analytical first spatial derivative series of `cosExpansion a b K c`:
$\sideset{}{'}\sum_{k=0}^{K-1} -\frac{k \pi}{b - a} c_k
\sin\!\left(\frac{k \pi (x - a)}{b - a}\right)$. -/
def cosExpansionDeriv1 (a b : ℝ) (K : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  halvedZeroSum K fun k ↦
    -((k : ℝ) * Real.pi / (b - a)) * c k * Real.sin ((k : ℝ) * Real.pi * (x - a) / (b - a))

/-- Definitional unfolding of `cosExpansionDeriv1`. -/
theorem cosExpansionDeriv1_def (a b : ℝ) (K : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    cosExpansionDeriv1 a b K c x =
      halvedZeroSum K fun k ↦
        -((k : ℝ) * Real.pi / (b - a)) * c k *
          Real.sin ((k : ℝ) * Real.pi * (x - a) / (b - a)) := rfl

@[simp, grind =]
theorem cosExpansionDeriv1_apply (a b : ℝ) (K : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    cosExpansionDeriv1 a b K c x =
      halvedZeroSum K fun k ↦
        -((k : ℝ) * Real.pi / (b - a)) * c k *
          Real.sin ((k : ℝ) * Real.pi * (x - a) / (b - a)) := rfl

/-- Exact analytical second spatial derivative series of `cosExpansion a b K c`:
$\sideset{}{'}\sum_{k=0}^{K-1} -\left(\frac{k \pi}{b - a}\right)^2 c_k
\cos\!\left(\frac{k \pi (x - a)}{b - a}\right)$. -/
def cosExpansionDeriv2 (a b : ℝ) (K : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  halvedZeroSum K fun k ↦
    -(((k : ℝ) * Real.pi / (b - a)) ^ 2) * c k *
      Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a))

/-- Definitional unfolding of `cosExpansionDeriv2`. -/
theorem cosExpansionDeriv2_def (a b : ℝ) (K : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    cosExpansionDeriv2 a b K c x =
      halvedZeroSum K fun k ↦
        -(((k : ℝ) * Real.pi / (b - a)) ^ 2) * c k *
          Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a)) := rfl

@[simp, grind =]
theorem cosExpansionDeriv2_apply (a b : ℝ) (K : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    cosExpansionDeriv2 a b K c x =
      halvedZeroSum K fun k ↦
        -(((k : ℝ) * Real.pi / (b - a)) ^ 2) * c k *
          Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a)) := rfl

private lemma hasDerivAt_cos_phase (a b : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (k : ℝ) * Real.pi * (y - a) / (b - a))
      ((k : ℝ) * Real.pi / (b - a)) x := by
  have hfun : (fun y : ℝ ↦ (k : ℝ) * Real.pi * (y - a) / (b - a)) =
      fun y : ℝ ↦ ((k : ℝ) * Real.pi / (b - a)) * (y - a) :=
    funext fun y ↦ by ring
  rw [hfun]
  simpa using (((hasDerivAt_id x).sub_const a).const_mul ((k : ℝ) * Real.pi / (b - a)))

/-- Every finite Fourier cosine expansion `cosExpansion a b K c` is smooth ($C^\infty$) on
$\mathbb{R}$. -/
theorem contDiff_cosExpansion (a b : ℝ) (K : ℕ) (c : ℕ → ℝ) :
    ContDiff ℝ ∞ (cosExpansion a b K c) := by
  have hfun : cosExpansion a b K c = fun x ↦
      ∑ k ∈ Finset.range K,
        halvedZeroWeight k * (c k * Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a))) :=
    funext fun _ ↦ rfl
  rw [hfun]
  fun_prop

/-- Every first-derivative series `cosExpansionDeriv1 a b K c` is smooth ($C^\infty$) on
$\mathbb{R}$. -/
theorem contDiff_cosExpansionDeriv1 (a b : ℝ) (K : ℕ) (c : ℕ → ℝ) :
    ContDiff ℝ ∞ (cosExpansionDeriv1 a b K c) := by
  have hfun : cosExpansionDeriv1 a b K c = fun x ↦
      ∑ k ∈ Finset.range K,
        halvedZeroWeight k *
          (-((k : ℝ) * Real.pi / (b - a)) * c k *
            Real.sin ((k : ℝ) * Real.pi * (x - a) / (b - a))) :=
    funext fun _ ↦ rfl
  rw [hfun]
  fun_prop

/-- Every second-derivative series `cosExpansionDeriv2 a b K c` is smooth ($C^\infty$) on
$\mathbb{R}$. -/
theorem contDiff_cosExpansionDeriv2 (a b : ℝ) (K : ℕ) (c : ℕ → ℝ) :
    ContDiff ℝ ∞ (cosExpansionDeriv2 a b K c) := by
  have hfun : cosExpansionDeriv2 a b K c = fun x ↦
      ∑ k ∈ Finset.range K,
        halvedZeroWeight k *
          (-(((k : ℝ) * Real.pi / (b - a)) ^ 2) * c k *
            Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a))) :=
    funext fun _ ↦ rfl
  rw [hfun]
  fun_prop

/-- Exact `HasDerivAt` formula for `cosExpansion a b K c` at any point $x \in \mathbb{R}$. -/
theorem hasDerivAt_cosExpansion (a b : ℝ) (K : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (cosExpansion a b K c) (cosExpansionDeriv1 a b K c x) x := by
  have hfun : cosExpansion a b K c = fun y ↦
      ∑ k ∈ Finset.range K,
        halvedZeroWeight k * (c k * Real.cos ((k : ℝ) * Real.pi * (y - a) / (b - a))) :=
    funext fun _ ↦ rfl
  rw [hfun, cosExpansionDeriv1_def, halvedZeroSum_def]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hcos := (hasDerivAt_cos_phase a b k x).cos
  convert (hcos.const_mul (c k)).const_mul (halvedZeroWeight k) using 1
  ring

/-- Pointwise first spatial derivative of `cosExpansion a b K c`. -/
@[simp]
theorem deriv_cosExpansion (a b : ℝ) (K : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    deriv (cosExpansion a b K c) x = cosExpansionDeriv1 a b K c x :=
  (hasDerivAt_cosExpansion a b K c x).deriv

/-- Exact `HasDerivAt` formula for `cosExpansionDeriv1 a b K c` at any point $x \in \mathbb{R}$. -/
theorem hasDerivAt_cosExpansionDeriv1 (a b : ℝ) (K : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (cosExpansionDeriv1 a b K c) (cosExpansionDeriv2 a b K c x) x := by
  have hfun : cosExpansionDeriv1 a b K c = fun y ↦
      ∑ k ∈ Finset.range K,
        halvedZeroWeight k *
          (-((k : ℝ) * Real.pi / (b - a)) * c k *
            Real.sin ((k : ℝ) * Real.pi * (y - a) / (b - a))) :=
    funext fun _ ↦ rfl
  rw [hfun, cosExpansionDeriv2_def, halvedZeroSum_def]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hsin := (hasDerivAt_cos_phase a b k x).sin
  convert (hsin.const_mul (-((k : ℝ) * Real.pi / (b - a)) * c k)).const_mul
    (halvedZeroWeight k) using 1
  ring

/-- Pointwise spatial derivative of `cosExpansionDeriv1 a b K c`. -/
@[simp]
theorem deriv_cosExpansionDeriv1 (a b : ℝ) (K : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    deriv (cosExpansionDeriv1 a b K c) x = cosExpansionDeriv2 a b K c x :=
  (hasDerivAt_cosExpansionDeriv1 a b K c x).deriv

/-- Pointwise second spatial derivative of `cosExpansion a b K c`. -/
theorem deriv_deriv_cosExpansion (a b : ℝ) (K : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    deriv (deriv (cosExpansion a b K c)) x = cosExpansionDeriv2 a b K c x := by
  rw [show deriv (cosExpansion a b K c) = cosExpansionDeriv1 a b K c from
    funext (deriv_cosExpansion a b K c), deriv_cosExpansionDeriv1]

/-! ### 3. Continuous Fourier Cosine Expansion Coefficients and Orthogonality -/

/-- Continuous $k$-th Fourier cosine expansion coefficient of $v$ on $[a, b]$:
$\frac{2}{b - a} \int_a^b v(x) \cos\!\left(\frac{k \pi (x - a)}{b - a}\right)\,dx$. -/
def cosFourierCoeff (a b : ℝ) (v : ℝ → ℝ) (k : ℕ) : ℝ :=
  (2 / (b - a)) * ∫ x in a..b, v x * Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a))

/-- Definitional unfolding of `cosFourierCoeff`. -/
theorem cosFourierCoeff_def (a b : ℝ) (v : ℝ → ℝ) (k : ℕ) :
    cosFourierCoeff a b v k =
      (2 / (b - a)) * ∫ x in a..b, v x * Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a)) := rfl

@[simp, grind =]
theorem cosFourierCoeff_apply (a b : ℝ) (v : ℝ → ℝ) (k : ℕ) :
    cosFourierCoeff a b v k =
      (2 / (b - a)) * ∫ x in a..b, v x * Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a)) := rfl

private lemma integral_cos_int_mode {a b : ℝ} (hab : a < b) (m : ℤ) :
    (∫ x in a..b, Real.cos ((m : ℝ) * Real.pi * (x - a) / (b - a))) =
      if m = 0 then b - a else 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  split_ifs with hm
  · subst hm
    simp
  · set w : ℝ := (m : ℝ) * Real.pi / (b - a)
    have hw : w ≠ 0 :=
      div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero) hba
    have hderiv : ∀ x ∈ uIcc a b,
        HasDerivAt (fun y : ℝ ↦ Real.sin (w * (y - a)) / w)
          (Real.cos ((m : ℝ) * Real.pi * (x - a) / (b - a))) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ w * (y - a)) w x := by
        simpa using (((hasDerivAt_id x).sub_const a).const_mul w)
      convert hlin.sin.div_const w using 1
      dsimp [w]
      field_simp [hw]
    have hint : IntervalIntegrable
        (fun x : ℝ ↦ Real.cos ((m : ℝ) * Real.pi * (x - a) / (b - a))) volume a b :=
      (by fun_prop : Continuous _).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have htop : w * (b - a) = (m : ℝ) * Real.pi := by
      dsimp [w]
      field_simp [hba]
    rw [htop, Real.sin_int_mul_pi, sub_self, mul_zero, Real.sin_zero, zero_div, sub_self]

/-- Exact $L^2([a, b])$ orthogonality of the Fourier cosine modes
$x \mapsto \cos(j \pi (x - a) / (b - a))$ on $[a, b]$ for $a < b$. -/
theorem integral_cos_mode_mul_cos_mode {a b : ℝ} (hab : a < b) (j k : ℕ) :
    (∫ x in a..b,
        Real.cos ((j : ℝ) * Real.pi * (x - a) / (b - a)) *
          Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a))) =
      if j = k then (if k = 0 then b - a else (b - a) / 2) else 0 := by
  have hprod : ∀ x : ℝ,
      Real.cos ((j : ℝ) * Real.pi * (x - a) / (b - a)) *
          Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a)) =
        Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * (x - a) / (b - a)) / 2 +
          Real.cos ((((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * Real.pi * (x - a) / (b - a)) / 2 := by
    intro x
    set α : ℝ := (j : ℝ) * Real.pi * (x - a) / (b - a)
    set β : ℝ := (k : ℝ) * Real.pi * (x - a) / (b - a)
    have hsub : (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * (x - a) / (b - a) = α - β := by
      dsimp [α, β]; push_cast; ring
    have hadd : (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * Real.pi * (x - a) / (b - a) = α + β := by
      dsimp [α, β]; push_cast; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable a b)
      ((by fun_prop : Continuous _).intervalIntegrable a b),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_cos_int_mode hab ((j : ℤ) - (k : ℤ)),
    integral_cos_int_mode hab ((j : ℤ) + (k : ℤ))]
  by_cases hjk : j = k
  · subst hjk
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte, Nat.cast_zero, sub_self, add_zero]
      ring
    · have hsum_ne : (j : ℤ) + (j : ℤ) ≠ 0 := by omega
      simp only [hj0, hsum_ne, sub_self, ↓reduceIte, zero_div, add_zero]
  · have hdiff_ne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
    have hsum_ne : (j : ℤ) + (k : ℤ) ≠ 0 := by omega
    simp only [hjk, hdiff_ne, hsum_ne, ↓reduceIte, zero_div, add_zero]

/-- Continuous Fourier cosine coefficient recovery: for $a < b$ and $k < K$, the $k$-th continuous
Fourier cosine coefficient of `cosExpansion a b K c` recovers $c_k$ exactly. -/
theorem cosFourierCoeff_cosExpansion {a b : ℝ} (hab : a < b) (c : ℕ → ℝ) {k K : ℕ}
    (hk : k < K) :
    cosFourierCoeff a b (cosExpansion a b K c) k = c k := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [cosFourierCoeff_def]
  have hsum : (fun x : ℝ ↦
        cosExpansion a b K c x * Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a))) =
      fun x : ℝ ↦
        ∑ j ∈ Finset.range K,
          (halvedZeroWeight j * c j) *
            (Real.cos ((j : ℝ) * Real.pi * (x - a) / (b - a)) *
              Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a))) := by
    funext x
    rw [cosExpansion_def, halvedZeroSum_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_cos_mode_mul_cos_mode hab]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, halvedZeroWeight_def]
      split_ifs <;> field_simp [hba]
    · intro j _ hjk
      simp [hjk]
    · intro hk_mem
      exact absurd (Finset.mem_range.mpr hk) hk_mem
  · intro j _
    exact (by fun_prop : Continuous _).intervalIntegrable a b

/-- Higher Fourier cosine modes $k \ge K$ of a $K$-term expansion `cosExpansion a b K c` vanish
identically on $[a, b]$ ($a < b$). -/
theorem cosFourierCoeff_cosExpansion_of_le {a b : ℝ} (hab : a < b) (c : ℕ → ℝ) {k K : ℕ}
    (hk : K ≤ k) :
    cosFourierCoeff a b (cosExpansion a b K c) k = 0 := by
  rw [cosFourierCoeff_def]
  have hsum : (fun x : ℝ ↦
        cosExpansion a b K c x * Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a))) =
      fun x : ℝ ↦
        ∑ j ∈ Finset.range K,
          (halvedZeroWeight j * c j) *
            (Real.cos ((j : ℝ) * Real.pi * (x - a) / (b - a)) *
              Real.cos ((k : ℝ) * Real.pi * (x - a) / (b - a))) := by
    funext x
    rw [cosExpansion_def, halvedZeroSum_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_cos_mode_mul_cos_mode hab]
    rw [Finset.sum_eq_zero fun j hj ↦ ?_, mul_zero]
    have hjk : j ≠ k := by
      have hjK : j < K := Finset.mem_range.mp hj
      omega
    simp [hjk]
  · intro j _
    exact (by fun_prop : Continuous _).intervalIntegrable a b

/-! ### 4. Midpoint Spatial Grid, Type-II DCT Recovery, and $O(K^{-2})$ Quadrature Error -/

/-- The $l$-th midpoint grid node partitioning $[a, b]$ into $K$ equal subintervals:
$x_l = a + (l + 1/2)(b - a)/K$. -/
def dctGridPoint (a b : ℝ) (K l : ℕ) : ℝ :=
  a + ((l : ℝ) + 1 / 2) * (b - a) / K

/-- Definitional unfolding of `dctGridPoint`. -/
theorem dctGridPoint_def (a b : ℝ) (K l : ℕ) :
    dctGridPoint a b K l = a + ((l : ℝ) + 1 / 2) * (b - a) / K := rfl

@[simp, grind =]
theorem dctGridPoint_apply (a b : ℝ) (K l : ℕ) :
    dctGridPoint a b K l = a + ((l : ℝ) + 1 / 2) * (b - a) / K := rfl

/-- For $a < b$ and $l < K$, the midpoint grid node `dctGridPoint a b K l` lies strictly in
$(a, b)$. -/
theorem dctGridPoint_mem_Ioo {a b : ℝ} {K l : ℕ} (hab : a < b) (hl : l < K) :
    dctGridPoint a b K l ∈ Ioo a b := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hl)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hl_lt : (l : ℝ) + 1 / 2 < K := by
    have hle : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
    linarith
  rw [dctGridPoint_def]
  refine ⟨?_, ?_⟩
  · have hpos : 0 < ((l : ℝ) + 1 / 2) * (b - a) / K := by positivity
    linarith
  · have hdiv : ((l : ℝ) + 1 / 2) * (b - a) / K < b - a := by
      rw [div_lt_iff₀ hK]
      nlinarith
    linarith

/-- For $a \le b$ and $l < K$, the midpoint grid node `dctGridPoint a b K l` lies in $[a, b]$. -/
theorem dctGridPoint_mem_Icc {a b : ℝ} {K l : ℕ} (hab : a ≤ b) (hl : l < K) :
    dctGridPoint a b K l ∈ Icc a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · exact Ioo_subset_Icc_self (dctGridPoint_mem_Ioo hlt hl)

/-- Type-II Discrete Cosine Transform (DCT-II) approximation of the $k$-th Fourier cosine
expansion coefficient from evaluations on a $K$-point midpoint grid:
$\frac{2}{K} \sum_{l=0}^{K-1} v_l \cos\!\left(\frac{k \pi (2 l + 1)}{2 K}\right)$. -/
def dctCoeff (K : ℕ) (vGrid : Fin K → ℝ) (k : ℕ) : ℝ :=
  (2 / (K : ℝ)) *
    ∑ l : Fin K, vGrid l * Real.cos ((k : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K))

/-- Definitional unfolding of `dctCoeff`. -/
theorem dctCoeff_def (K : ℕ) (vGrid : Fin K → ℝ) (k : ℕ) :
    dctCoeff K vGrid k =
      (2 / (K : ℝ)) *
        ∑ l : Fin K, vGrid l * Real.cos ((k : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K)) := rfl

@[simp, grind =]
theorem dctCoeff_apply (K : ℕ) (vGrid : Fin K → ℝ) (k : ℕ) :
    dctCoeff K vGrid k =
      (2 / (K : ℝ)) *
        ∑ l : Fin K, vGrid l * Real.cos ((k : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K)) := rfl

/-- Additivity of `dctCoeff` in the grid vector. -/
theorem dctCoeff_add (K : ℕ) (uGrid vGrid : Fin K → ℝ) (k : ℕ) :
    dctCoeff K (fun l ↦ uGrid l + vGrid l) k = dctCoeff K uGrid k + dctCoeff K vGrid k := by
  simp only [dctCoeff_def, add_mul, Finset.sum_add_distrib, mul_add]

/-- Subtractivity of `dctCoeff` in the grid vector. -/
theorem dctCoeff_sub (K : ℕ) (uGrid vGrid : Fin K → ℝ) (k : ℕ) :
    dctCoeff K (fun l ↦ uGrid l - vGrid l) k = dctCoeff K uGrid k - dctCoeff K vGrid k := by
  simp only [dctCoeff_def, sub_mul, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `dctCoeff`. -/
theorem dctCoeff_const_mul (K : ℕ) (c : ℝ) (vGrid : Fin K → ℝ) (k : ℕ) :
    dctCoeff K (fun l ↦ c * vGrid l) k = c * dctCoeff K vGrid k := by
  simp_rw [dctCoeff_def, mul_assoc, ← Finset.mul_sum]
  ring

/-- Grid phase identity: for $a < b$ and $K > 0$, evaluating the continuous cosine phase at the
$l$-th midpoint node `dctGridPoint a b K l` produces the Type-II DCT phase
$k \pi (2 l + 1) / (2 K)$. -/
theorem dctGridPoint_phase_eq {a b : ℝ} {K : ℕ} (hab : a < b) (hK : 0 < K) (k l : ℕ) :
    (k : ℝ) * Real.pi * (dctGridPoint a b K l - a) / (b - a) =
      (k : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [dctGridPoint_def]
  field_simp [hba, hKr]
  ring

private lemma sum_cos_dct_int_eq_zero {K : ℕ} (hK : 0 < K) {m : ℤ}
    (hm_ne : m ≠ 0) (hm_lt : |m| < 2 * (K : ℤ)) :
    ∑ l ∈ Finset.range K,
      Real.cos ((m : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K)) = 0 := by
  set φ : ℝ := (m : ℝ) * Real.pi / (2 * (K : ℝ))
  have hKr_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h2K_ne : 2 * (K : ℝ) ≠ 0 := by positivity
  have htele :
      2 * Real.sin φ *
          ∑ l ∈ Finset.range K, Real.cos ((m : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K)) =
        0 := by
    rw [Finset.mul_sum]
    have hterm : ∀ l : ℕ,
        2 * Real.sin φ * Real.cos ((m : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K)) =
          Real.sin (2 * ((l + 1 : ℕ) : ℝ) * φ) - Real.sin (2 * (l : ℝ) * φ) := by
      intro l
      have harg : (m : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K) = (2 * (l : ℝ) + 1) * φ := by
        dsimp [φ]; ring
      have h1 : 2 * ((l + 1 : ℕ) : ℝ) * φ = (2 * (l : ℝ) + 1) * φ + φ := by push_cast; ring
      have h2 : 2 * (l : ℝ) * φ = (2 * (l : ℝ) + 1) * φ - φ := by ring
      rw [harg, h1, h2, Real.sin_add, Real.sin_sub]
      ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun l : ℕ ↦ Real.sin (2 * (l : ℝ) * φ)) K]
    have htop : 2 * (K : ℝ) * φ = (m : ℝ) * Real.pi := by
      dsimp [φ]; field_simp [h2K_ne]
    rw [htop, Real.sin_int_mul_pi, Nat.cast_zero, mul_zero, zero_mul, Real.sin_zero, sub_zero]
  have hsin_ne : Real.sin φ ≠ 0 := by
    have habs_lt : |φ| < Real.pi := by
      dsimp [φ]
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * K), div_lt_iff₀ (by positivity)]
      have hm_cast : |(m : ℝ)| < 2 * (K : ℝ) := by exact_mod_cast hm_lt
      nlinarith [Real.pi_pos]
    have hφ_ne : φ ≠ 0 :=
      div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hm_ne) Real.pi_ne_zero) h2K_ne
    rcases lt_or_gt_of_ne hφ_ne with hneg | hpos
    · have hpos' : 0 < Real.sin (-φ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [abs_lt.mp habs_lt])
      rw [Real.sin_neg] at hpos'
      linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos (abs_lt.mp habs_lt).2).ne'
  exact (mul_eq_zero.mp htele).resolve_left (mul_ne_zero two_ne_zero hsin_ne)

/-- Discrete orthogonality of the Type-II DCT cosine basis on `Fin K` for $0 < K$, $j < K$, and
$k < K$. -/
theorem sum_cos_dct_mul_cos_dct {K j k : ℕ} (hK : 0 < K) (hj : j < K) (hk : k < K) :
    ∑ l : Fin K,
        Real.cos ((j : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K)) *
          Real.cos ((k : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K)) =
      if j = k then (if k = 0 then (K : ℝ) else (K : ℝ) / 2) else 0 := by
  rw [Fin.sum_univ_eq_sum_range
    (fun l : ℕ ↦
      Real.cos ((j : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K)) *
        Real.cos ((k : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K))) K]
  have hprod : ∀ l : ℕ,
      Real.cos ((j : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K)) *
          Real.cos ((k : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K)) =
        Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K)) / 2 +
          Real.cos ((((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K)) / 2 := by
    intro l
    set α : ℝ := (j : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K)
    set β : ℝ := (k : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K)
    have hsub : (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K) =
        α - β := by
      dsimp [α, β]; push_cast; ring
    have hadd : (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K) =
        α + β := by
      dsimp [α, β]; push_cast; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hprod]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
  have hsum_lt : |(j : ℤ) + (k : ℤ)| < 2 * (K : ℤ) := by
    rw [abs_of_nonneg (by omega)]
    omega
  by_cases hjk : j = k
  · subst hjk
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte, Nat.cast_zero, sub_self, add_zero, Int.cast_zero, zero_mul, zero_div,
        Real.cos_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      ring
    · have hsum_ne : (j : ℤ) + (j : ℤ) ≠ 0 := by omega
      simp only [hj0, ↓reduceIte, sub_self, Int.cast_zero, zero_mul, zero_div, Real.cos_zero,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [sum_cos_dct_int_eq_zero hK hsum_ne hsum_lt, zero_div, add_zero]
  · have hdiff_ne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
    have hdiff_lt : |(j : ℤ) - (k : ℤ)| < 2 * (K : ℤ) := by
      rw [abs_lt]
      omega
    have hsum_ne : (j : ℤ) + (k : ℤ) ≠ 0 := by omega
    simp only [hjk, ↓reduceIte]
    rw [sum_cos_dct_int_eq_zero hK hdiff_ne hdiff_lt,
      sum_cos_dct_int_eq_zero hK hsum_ne hsum_lt, zero_div, add_zero]

/-- Exact Type-II DCT recovery of finite Fourier cosine expansions: for $a < b$, $0 < K$, and
$k < K$, evaluating `cosExpansion a b K c` at the midpoint nodes `dctGridPoint a b K` and applying
`dctCoeff K` recovers $c_k$ with zero error. -/
theorem dctCoeff_cosExpansion {a b : ℝ} (hab : a < b) {K k : ℕ} (hK : 0 < K) (hk : k < K)
    (c : ℕ → ℝ) :
    dctCoeff K (fun l : Fin K ↦ cosExpansion a b K c (dctGridPoint a b K l)) k = c k := by
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [dctCoeff_def]
  have hgrid : ∀ l : Fin K,
      cosExpansion a b K c (dctGridPoint a b K l) *
          Real.cos ((k : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K)) =
        ∑ j ∈ Finset.range K,
          (halvedZeroWeight j * c j) *
            (Real.cos ((j : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K)) *
              Real.cos ((k : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K))) := by
    intro l
    rw [cosExpansion_def, halvedZeroSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dctGridPoint_phase_eq hab hK j l]
    ring
  simp_rw [hgrid]
  rw [Finset.sum_comm]
  have Dinner : ∀ j ∈ Finset.range K,
      ∑ l : Fin K,
          (halvedZeroWeight j * c j) *
            (Real.cos ((j : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K)) *
              Real.cos ((k : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K))) =
        (halvedZeroWeight j * c j) *
          (if j = k then (if k = 0 then (K : ℝ) else (K : ℝ) / 2) else 0) := by
    intro j hj
    rw [← Finset.mul_sum, sum_cos_dct_mul_cos_dct hK (Finset.mem_range.mp hj) hk]
  rw [Finset.sum_congr rfl Dinner, Finset.sum_eq_single k]
  · simp only [↓reduceIte, halvedZeroWeight_def]
    split_ifs <;> field_simp [hKr]
  · intro j _ hjk
    simp [hjk]
  · intro hk_mem
    exact absurd (Finset.mem_range.mpr hk) hk_mem

/-! ### 5. Quantitative $O(K^{-2})$ Midpoint-Quadrature Error Bounds -/

private lemma abs_symm_second_diff_le {g g' g'' : ℝ → ℝ} {u v M t : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn g (Icc u v))
    (hg : ∀ x ∈ Ioo u v, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo u v, HasDerivAt g' (g'' x) x)
    (hbound : ∀ x ∈ Ioo u v, |g'' x| ≤ M)
    (ht : t ∈ Icc 0 ((v - u) / 2)) :
    |g ((u + v) / 2 + t) + g ((u + v) / 2 - t) - 2 * g ((u + v) / 2)| ≤ M * t ^ 2 := by
  set m : ℝ := (u + v) / 2 with hm
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · simp only [add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    rw [show g m + g m - 2 * g m = 0 by ring, abs_zero]
  · let φ : ℝ → ℝ := fun s ↦ g (m + s) + g (m - s) - 2 * g m
    let φ' : ℝ → ℝ := fun s ↦ g' (m + s) - g' (m - s)
    have hφ_cont : ContinuousOn φ (Icc 0 t) :=
      ((hcont.comp (by fun_prop : Continuous fun s ↦ m + s).continuousOn fun s hs ↦
          ⟨by linarith [hs.1, hs.2, ht.2, hm], by linarith [hs.1, hs.2, ht.2, hm]⟩).add
        (hcont.comp (by fun_prop : Continuous fun s ↦ m - s).continuousOn fun s hs ↦
          ⟨by linarith [hs.1, hs.2, ht.2, hm], by linarith [hs.1, hs.2, ht.2, hm]⟩)).sub
        continuousOn_const
    have hφ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt φ (φ' s) s := fun s hs ↦ by
      have hd1 : HasDerivAt (fun r ↦ g (m + r)) (g' (m + s) * 1) s :=
        (hg (m + s) ⟨by linarith [hs.1, hs.2, ht.2, hm],
          by linarith [hs.1, hs.2, ht.2, hm]⟩).comp s ((hasDerivAt_id s).const_add m)
      have hd2 : HasDerivAt (fun r ↦ g (m - r)) (g' (m - s) * (-1)) s :=
        (hg (m - s) ⟨by linarith [hs.1, hs.2, ht.2, hm],
          by linarith [hs.1, hs.2, ht.2, hm]⟩).comp s ((hasDerivAt_id s).const_sub m)
      convert (hd1.add hd2).sub (hasDerivAt_const s (2 * g m)) using 1
      simp only [φ']
      ring
    obtain ⟨s, hs, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ' htpos hφ_cont hφ_deriv
      (fun r ↦ r ^ 2) (fun r ↦ 2 * r) (by fun_prop) (fun r _ ↦ by simpa using hasDerivAt_pow 2 r)
    have hsub : Icc (m - s) (m + s) ⊆ Ioo u v := fun _ hx ↦
      ⟨by linarith [hx.1, hs.2, ht.2, hm], by linarith [hx.2, hs.2, ht.2, hm]⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g' g'' (by linarith [hs.1])
      (fun x hx ↦ (hg' x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hg' x (hsub (Ioo_subset_Icc_self hx)))
    have hφs : φ' s = g'' ξ * (2 * s) := by
      rw [show (m + s) - (m - s) = 2 * s by ring] at hslope
      change g' (m + s) - g' (m - s) = g'' ξ * (2 * s)
      rw [hslope, div_mul_cancel₀ _ (by linarith [hs.1])]
    have hφt : φ t = g'' ξ * t ^ 2 := by
      have hφ0 : φ 0 = 0 := by simp only [φ, add_zero, sub_zero]; ring
      rw [hφ0, sub_zero, zero_pow two_ne_zero, sub_zero, hφs] at hratio
      exact mul_right_cancel₀ (by linarith [hs.1] : (2 * s : ℝ) ≠ 0) (by linarith)
    change |φ t| ≤ M * t ^ 2
    rw [hφt, abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact mul_le_mul_of_nonneg_right (hbound ξ (hsub (Ioo_subset_Icc_self hξ))) (sq_nonneg t)

private lemma abs_panel_midpoint_error_le {g g' g'' : ℝ → ℝ} {u v M : ℝ}
    (huv : u ≤ v) (hcont : ContinuousOn g (Icc u v))
    (hg : ∀ x ∈ Ioo u v, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo u v, HasDerivAt g' (g'' x) x)
    (hbound : ∀ x ∈ Ioo u v, |g'' x| ≤ M) :
    |(∫ x in u..v, g x) - (v - u) * g ((u + v) / 2)| ≤ M * (v - u) ^ 3 / 24 := by
  set m : ℝ := (u + v) / 2 with hm
  set h : ℝ := (v - u) / 2 with hh_def
  have hh : 0 ≤ h := by linarith
  have hum : u ≤ m := by linarith
  have hmv : m ≤ v := by linarith
  have hint_g : IntervalIntegrable g volume u v := by
    rw [← uIcc_of_le huv] at hcont
    exact hcont.intervalIntegrable
  have hplus_int : IntervalIntegrable (fun t ↦ g (m + t)) volume 0 h :=
    (hcont.comp (by fun_prop : Continuous fun t ↦ m + t).continuousOn fun _ ht ↦ by
      rw [uIcc_of_le hh] at ht
      exact ⟨by linarith [ht.1, ht.2, hm, hh_def], by linarith [ht.1, ht.2, hm, hh_def]⟩
    ).intervalIntegrable
  have hminus_int : IntervalIntegrable (fun t ↦ g (m - t)) volume 0 h :=
    (hcont.comp (by fun_prop : Continuous fun t ↦ m - t).continuousOn fun _ ht ↦ by
      rw [uIcc_of_le hh] at ht
      exact ⟨by linarith [ht.1, ht.2, hm, hh_def], by linarith [ht.1, ht.2, hm, hh_def]⟩
    ).intervalIntegrable
  have hr_eq : ∫ x in m..v, g x = ∫ t in (0 : ℝ)..h, g (m + t) := by
    have hc := intervalIntegral.integral_comp_add_left g m (a := (0 : ℝ)) (b := h)
    rw [add_zero, show m + h = v by rw [hm, hh_def]; ring] at hc
    exact hc.symm
  have hl_eq : ∫ x in u..m, g x = ∫ t in (0 : ℝ)..h, g (m - t) := by
    have hc := intervalIntegral.integral_comp_sub_left g m (a := (0 : ℝ)) (b := h)
    rw [sub_zero, show m - h = u by rw [hm, hh_def]; ring] at hc
    exact hc.symm
  rw [show (∫ x in u..v, g x) - (v - u) * g m =
      ∫ t in (0 : ℝ)..h, (g (m + t) + g (m - t) - 2 * g m) by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_g.mono_set (by rw [uIcc_of_le hum, uIcc_of_le huv]; exact Icc_subset_Icc_right hmv))
      (hint_g.mono_set (by rw [uIcc_of_le hmv, uIcc_of_le huv]; exact Icc_subset_Icc_left hum)),
      hl_eq, hr_eq,
      intervalIntegral.integral_sub (hplus_int.add hminus_int) intervalIntegrable_const,
      intervalIntegral.integral_add hplus_int hminus_int, intervalIntegral.integral_const,
      smul_eq_mul, hh_def]
    ring]
  exact ((intervalIntegral.abs_integral_le_integral_abs hh).trans
    (intervalIntegral.integral_mono_on hh ((hplus_int.add hminus_int).sub
      intervalIntegrable_const).abs
      ((by fun_prop : Continuous fun t : ℝ ↦ M * t ^ 2).intervalIntegrable 0 h)
      fun _ ht ↦ abs_symm_second_diff_le huv hcont hg hg' hbound ht)).trans_eq
    (by rw [intervalIntegral.integral_const_mul, integral_pow, hh_def]; norm_num; ring)

private lemma abs_integral_sub_dctGrid_sum_le {a b M : ℝ} {K : ℕ} (hab : a ≤ b) (hK : 0 < K)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hM : ∀ x ∈ Icc a b, |deriv (deriv g) x| ≤ M) :
    |(∫ x in a..b, g x) - ((b - a) / K) * ∑ l ∈ Finset.range K, g (dctGridPoint a b K l)| ≤
      (b - a) ^ 3 * M / (24 * (K : ℝ) ^ 2) := by
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hg1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv (n := 1)).mp hg |>.2.2
  have hd1 : ∀ x : ℝ, HasDerivAt g (deriv g x) x :=
    fun x ↦ (hg.differentiable (by decide)).differentiableAt.hasDerivAt
  have hd2 : ∀ x : ℝ, HasDerivAt (deriv g) (deriv (deriv g) x) x :=
    fun x ↦ (hg1.differentiable (by decide)).differentiableAt.hasDerivAt
  let node : ℕ → ℝ := fun l ↦ a + (l : ℝ) * ((b - a) / K)
  have hnode_bounds : ∀ l < K,
      a ≤ node l ∧ node l ≤ node (l + 1) ∧ node (l + 1) ≤ b := by
    intro l hl
    have hh : 0 ≤ (b - a) / K := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg K)
    have hlK : ((l + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hl
    refine ⟨by dsimp [node]; nlinarith [Nat.cast_nonneg (α := ℝ) l],
      by dsimp [node]; push_cast; nlinarith, ?_⟩
    have hle : a + ((l + 1 : ℕ) : ℝ) * ((b - a) / K) ≤ a + (K : ℝ) * ((b - a) / K) := by
      nlinarith
    rw [mul_div_cancel₀ _ hKr] at hle
    dsimp [node]
    linarith
  have hsum_int := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := node)
    (n := K) fun l _ ↦ hg.continuous.intervalIntegrable _ _
  rw [show node 0 = a by simp [node],
    show node K = b by dsimp [node]; rw [mul_div_cancel₀ _ hKr]; ring] at hsum_int
  rw [← hsum_int, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun _ ↦ M * ((b - a) / K) ^ 3 / 24) fun l hl ↦ ?_)).trans_eq ?_
  · have hlK : l < K := Finset.mem_range.mp hl
    obtain ⟨h1, huv, h3⟩ := hnode_bounds l hlK
    have hmid : (node l + node (l + 1)) / 2 = dctGridPoint a b K l := by
      dsimp [node]; push_cast; ring
    have hwidth : node (l + 1) - node l = (b - a) / K := by
      dsimp [node]; push_cast; ring
    rw [← hmid, ← hwidth]
    exact (abs_panel_midpoint_error_le (M := M) huv hg.continuous.continuousOn
      (fun x _ ↦ hd1 x) (fun x _ ↦ hd2 x)
      (fun x hx ↦ hM x ⟨h1.trans hx.1.le, hx.2.le.trans h3⟩)).trans_eq
      (by rw [hwidth])
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hKr]

/-- **Quantitative $O(K^{-2})$ midpoint-quadrature error bound** between the continuous Fourier
cosine coefficient `cosFourierCoeff a b v k` and its $K$-point Type-II DCT approximation
`dctCoeff K (fun l ↦ v (dctGridPoint a b K l)) k`: for $a < b$, $K > 0$, $v \in C^2(\mathbb{R})$,
and $|(v(x) \cos(k \pi (x - a) / (b - a)))''| \le M$ on $[a, b]$,
$$|\mathcal{V}_k - \widehat{\mathcal{V}}_k^{\mathrm{DCT}}| \le \frac{(b - a)^2 M}{12 K^2}.$$ -/
theorem abs_cosFourierCoeff_sub_dctCoeff_le {a b M : ℝ} {K : ℕ} (hab : a < b) (hK : 0 < K)
    {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (k : ℕ)
    (hM : ∀ x ∈ Icc a b,
      |deriv (deriv fun y ↦ v y * Real.cos ((k : ℝ) * Real.pi * (y - a) / (b - a))) x| ≤ M) :
    |cosFourierCoeff a b v k - dctCoeff K (fun l : Fin K ↦ v (dctGridPoint a b K l)) k| ≤
      (b - a) ^ 2 * M / (12 * (K : ℝ) ^ 2) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hba : b - a ≠ 0 := hba_pos.ne'
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  let g : ℝ → ℝ := fun y ↦ v y * Real.cos ((k : ℝ) * Real.pi * (y - a) / (b - a))
  have hg : ContDiff ℝ 2 g := hv.mul (by fun_prop)
  have hdct_eq : dctCoeff K (fun l : Fin K ↦ v (dctGridPoint a b K l)) k =
      (2 / (b - a)) * (((b - a) / K) * ∑ l ∈ Finset.range K, g (dctGridPoint a b K l)) := by
    rw [dctCoeff_def, Fin.sum_univ_eq_sum_range
      (fun l : ℕ ↦
        v (dctGridPoint a b K l) * Real.cos ((k : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K))) K]
    have hsum : ∑ l ∈ Finset.range K,
          v (dctGridPoint a b K l) * Real.cos ((k : ℝ) * Real.pi * (2 * (l : ℝ) + 1) / (2 * K)) =
        ∑ l ∈ Finset.range K, g (dctGridPoint a b K l) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change _ =
        v (dctGridPoint a b K l) *
          Real.cos ((k : ℝ) * Real.pi * (dctGridPoint a b K l - a) / (b - a))
      rw [dctGridPoint_phase_eq hab hK k l]
    rw [hsum]
    field_simp [hba, hKr]
  rw [cosFourierCoeff_def, hdct_eq, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < 2 / (b - a))]
  refine (mul_le_mul_of_nonneg_left (abs_integral_sub_dctGrid_sum_le hab.le hK hg hM)
    (by positivity)).trans_eq ?_
  field_simp [hba, hKr]
  ring

/-- Explicit $O(K^{-2})$ Type-II DCT quadrature error bound directly in terms of uniform bounds
$|v| \le M_0$, $|v'| \le M_1$, and $|v''| \le M_2$ on $[a, b]$. -/
theorem abs_cosFourierCoeff_sub_dctCoeff_le_of_bounds {a b M₀ M₁ M₂ : ℝ} {K : ℕ}
    (hab : a < b) (hK : 0 < K) {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (k : ℕ)
    (hM₀ : ∀ x ∈ Icc a b, |v x| ≤ M₀)
    (hM₁ : ∀ x ∈ Icc a b, |deriv v x| ≤ M₁)
    (hM₂ : ∀ x ∈ Icc a b, |deriv (deriv v) x| ≤ M₂) :
    |cosFourierCoeff a b v k - dctCoeff K (fun l : Fin K ↦ v (dctGridPoint a b K l)) k| ≤
      (b - a) ^ 2 *
        (M₂ + 2 * ((k : ℝ) * Real.pi / (b - a)) * M₁ +
          ((k : ℝ) * Real.pi / (b - a)) ^ 2 * M₀) /
        (12 * (K : ℝ) ^ 2) := by
  set w : ℝ := (k : ℝ) * Real.pi / (b - a)
  have hw_nonneg : 0 ≤ w := by
    have hba : 0 < b - a := sub_pos.mpr hab
    dsimp [w]
    positivity
  have hv1 : ContDiff ℝ 1 (deriv v) := (contDiff_succ_iff_deriv (n := 1)).mp hv |>.2.2
  have hdv1 : ∀ x : ℝ, HasDerivAt v (deriv v x) x :=
    fun x ↦ (hv.differentiable (by decide)).differentiableAt.hasDerivAt
  have hdv2 : ∀ x : ℝ, HasDerivAt (deriv v) (deriv (deriv v) x) x :=
    fun x ↦ (hv1.differentiable (by decide)).differentiableAt.hasDerivAt
  let φ : ℝ → ℝ := fun y ↦ (k : ℝ) * Real.pi * (y - a) / (b - a)
  have hdcos : ∀ y : ℝ, HasDerivAt (fun z ↦ Real.cos (φ z)) (-w * Real.sin (φ y)) y := by
    intro y
    convert (hasDerivAt_cos_phase a b k y).cos using 1
    dsimp [φ, w]; ring
  have hdsin : ∀ y : ℝ, HasDerivAt (fun z ↦ Real.sin (φ z)) (w * Real.cos (φ y)) y := by
    intro y
    convert (hasDerivAt_cos_phase a b k y).sin using 1
    dsimp [φ, w]; ring
  have hg1_eq : deriv (fun y ↦ v y * Real.cos (φ y)) =
      fun y ↦ deriv v y * Real.cos (φ y) - w * v y * Real.sin (φ y) := by
    funext y
    refine HasDerivAt.deriv ?_
    convert (hdv1 y).mul (hdcos y) using 1
    ring
  refine abs_cosFourierCoeff_sub_dctCoeff_le hab hK hv k fun x hx ↦ ?_
  have hg2_at : HasDerivAt (fun y ↦ deriv v y * Real.cos (φ y) - w * v y * Real.sin (φ y))
      (deriv (deriv v) x * Real.cos (φ x) - 2 * w * deriv v x * Real.sin (φ x) -
        w ^ 2 * v x * Real.cos (φ x)) x := by
    have hp1 := (hdv2 x).mul (hdcos x)
    have hp2 := ((hdv1 x).const_mul w).mul (hdsin x)
    convert hp1.sub hp2 using 1
    ring
  change |deriv (deriv fun y ↦ v y * Real.cos (φ y)) x| ≤ _
  rw [hg1_eq, hg2_at.deriv]
  have hc1 : |deriv (deriv v) x * Real.cos (φ x)| ≤ M₂ := by
    rw [abs_mul]
    exact (mul_le_mul (hM₂ x hx) (Real.abs_cos_le_one _) (abs_nonneg _)
      ((abs_nonneg _).trans (hM₂ x hx))).trans_eq (mul_one M₂)
  have hc2 : |2 * w * deriv v x * Real.sin (φ x)| ≤ 2 * w * M₁ := by
    rw [show 2 * w * deriv v x * Real.sin (φ x) = (2 * w) * (deriv v x * Real.sin (φ x)) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * w), abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (mul_le_mul (hM₁ x hx) (Real.abs_sin_le_one _) (abs_nonneg _)
      ((abs_nonneg _).trans (hM₁ x hx))).trans_eq (mul_one M₁)
  have hc3 : |w ^ 2 * v x * Real.cos (φ x)| ≤ w ^ 2 * M₀ := by
    rw [show w ^ 2 * v x * Real.cos (φ x) = w ^ 2 * (v x * Real.cos (φ x)) by ring,
      abs_mul, abs_of_nonneg (sq_nonneg w), abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg w)
    exact (mul_le_mul (hM₀ x hx) (Real.abs_cos_le_one _) (abs_nonneg _)
      ((abs_nonneg _).trans (hM₀ x hx))).trans_eq (mul_one M₀)
  have htri1 := abs_sub (deriv (deriv v) x * Real.cos (φ x) - 2 * w * deriv v x * Real.sin (φ x))
    (w ^ 2 * v x * Real.cos (φ x))
  have htri2 := abs_sub (deriv (deriv v) x * Real.cos (φ x)) (2 * w * deriv v x * Real.sin (φ x))
  linarith

end Papers.arxiv_2501_10988

end
