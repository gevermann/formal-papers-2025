module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Abhinav, Partha Guha, Indranil
   Mukherjee, "Quasi-integrability from PT-symmetry", arXiv:2510.05065 (v1),
   https://arxiv.org/abs/2510.05065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05065.IntroConservation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Miura–Gardner Conserved Densities and Euler–Lagrange $\mathcal{PT}$-Parity (Section 1)

Formalizes the conserved-charge hierarchy part of Section 1 (`\label{Se1}`) of Abhinav, Guha, and
Mukherjee: all-orders smoothness and $\mathcal{PT}$-evenness of the Miura–Gardner recursion
(`E45`, `E51`), $k$-fold integration by parts and Euler–Lagrange variational derivative
$\mathcal{PT}$-parity (`E52`, `E53`), and explicit low-order density expansions (`E53A`).

## Main results

- `contDiff_kdvRecV`, `isPTEvenScalar_kdvRecV`, `isPTEvenScalar_kdvRecDensity`: all-orders
  smoothness and $\mathcal{PT}$-evenness of the Miura–Gardner iterates $v_n$ and conserved KdV
  densities $\rho^{n+1} = 3(-1)^n v_{2n}$ (`E45`, `E51`, `E53`).
- `isPTEvenScalar_eulerLagrangeTerm`, `isPTEvenScalar_eulerLagrangeSum`,
  `integral_iteratedDeriv_mul_eq_of_periodic`: $k$-fold periodic integration by parts (`E52`) and
  $\mathcal{PT}$-evenness of Euler–Lagrange variational derivatives (`E53`).
- `kdvRecDensity_zero`, `kdvRecDensity_one`, `kdvRecDensity_two`,
  `e53a_third_density_counterexample`: explicit low-order density formulas and periodic integral
  counterexample to the third-density coefficients in `E53A`.

## Source correspondence

- `MS_arxiv_Final.tex` (`arXiv:2510.05065v1`), Section 1
  (`\label{Se1}`, lines 158–191, equations `Eq7`–`E53A`).

## Formalization notes

- In `E53A`, the third KdV density is stated as $\frac{1}{6}u^3 + 4u_x^2 + u u_{xx} + \text{T.D.}$,
  whereas the recursion `E45` and `E51` yield
  $3 v_4 = \frac{1}{6}u^3 + \frac{5}{2}u_x^2 + 3 u u_{xx} + 3 u_{xxxx}$. On the
  $\mathcal{PT}$-even $2\pi$-periodic profile $u(x, t) = \cos x$, the integrals over $[-\pi, \pi]$
  evaluate to $-\pi/2 \neq 3\pi$ (`e53a_third_density_counterexample`), ruling out any
  $2\pi$-periodic total derivative reconciliation.
-/

namespace Papers.arxiv_2510_05065

open Complex MeasureTheory intervalIntegral

public section

/-! ### All-orders induction on the Miura–Gardner recursion (`E45`, `E51`) -/

/-- Smoothness in $x$ is preserved at every order of the Miura–Gardner recursion (`E45`). -/
theorem contDiff_kdvRecV {u : ℝ → ℝ → ℂ} (hu : ∀ t, ContDiff ℝ ⊤ (fun x ↦ u x t))
    (n : ℕ) (t : ℝ) : ContDiff ℝ ⊤ (fun x ↦ kdvRecV u n x t) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
        simpa [kdvRecV_zero] using hu t
    | succ k =>
        have hprev : ContDiff ℝ ⊤ (fun x ↦ kdvRecV u k x t) := ih k (Nat.lt_succ_self k)
        have hderiv : ContDiff ℝ ⊤ (fun x ↦ deriv (fun y ↦ kdvRecV u k y t) x) :=
          hprev.deriv'
        have hsum : ContDiff ℝ ⊤ (fun x ↦ ∑ m ∈ Finset.range k,
            kdvRecV u (k - 1 - m) x t * kdvRecV u m x t) := by
          refine ContDiff.sum fun m hm ↦ ?_
          have hm' : m < k := Finset.mem_range.mp hm
          exact (ih (k - 1 - m) (by omega)).mul (ih m (Nat.lt_succ_of_lt hm'))
        have hfn : (fun x ↦ kdvRecV u (k + 1) x t) =
            fun x ↦ (-I) * deriv (fun y ↦ kdvRecV u k y t) x -
              (1 / 6 : ℂ) * ∑ m ∈ Finset.range k,
                kdvRecV u (k - 1 - m) x t * kdvRecV u m x t :=
          funext fun x ↦ kdvRecV_succ u k x t
        rw [hfn]
        exact (contDiff_const.mul hderiv).sub (contDiff_const.mul hsum)

/-- Strong induction: every Miura–Gardner iterate $v_n$ is $\mathcal{PT}$-even whenever $u$ is
$\mathcal{PT}$-even (`E45`, `E53`). -/
theorem isPTEvenScalar_kdvRecV {u : ℝ → ℝ → ℂ} (hu : IsPTEvenScalar u) (n : ℕ) :
    IsPTEvenScalar (kdvRecV u n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
        simpa [kdvRecV_zero] using hu
    | succ k =>
        intro x t
        have hk : IsPTEvenScalar (kdvRecV u k) := ih k (Nat.lt_succ_self k)
        have hkpt : ptScalar (kdvRecV u k) = kdvRecV u k := funext fun y ↦ funext (hk y)
        have hderiv : star (deriv (fun y ↦ kdvRecV u k y (-t)) (-x)) =
            -deriv (fun y ↦ kdvRecV u k y t) x := by
          have h := deriv_x_ptScalar_uncond (kdvRecV u k) x t
          rw [hkpt] at h
          linear_combination h
        rw [ptScalar_apply, kdvRecV_succ, kdvRecV_succ]
        simp only [star_sub, star_mul, star_neg, Complex.star_def, Complex.conj_I,
          star_div₀, star_ofNat, star_sum, hderiv]
        have hsum :
            (∑ m ∈ Finset.range k,
              star (kdvRecV u m (-x) (-t)) * star (kdvRecV u (k - 1 - m) (-x) (-t))) =
            ∑ m ∈ Finset.range k, kdvRecV u (k - 1 - m) x t * kdvRecV u m x t := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm' : m < k := Finset.mem_range.mp hm
          have h1 : star (kdvRecV u (k - 1 - m) (-x) (-t)) = kdvRecV u (k - 1 - m) x t :=
            ih (k - 1 - m) (by omega) x t
          have h2 : star (kdvRecV u m (-x) (-t)) = kdvRecV u m x t :=
            ih m (Nat.lt_succ_of_lt hm') x t
          rw [h1, h2, mul_comm]
        simp only [Complex.star_def] at hsum
        rw [hsum]
        simp only [map_one]
        ring

/-- Every conserved KdV charge density $\rho^{n+1} = 3(-1)^n v_{2n}$ is $\mathcal{PT}$-even in the
unbroken phase $u^{\mathcal{PT}} = u$ (`E51`, `E53`). -/
theorem isPTEvenScalar_kdvRecDensity {u : ℝ → ℝ → ℂ} (hu : IsPTEvenScalar u) (n : ℕ) :
    IsPTEvenScalar (kdvRecDensity u n) := by
  intro x t
  have hv : star (kdvRecV u (2 * n) (-x) (-t)) = kdvRecV u (2 * n) x t :=
    isPTEvenScalar_kdvRecV hu (2 * n) x t
  rw [ptScalar_apply, kdvRecDensity_def, kdvRecDensity_def]
  simp only [star_mul, star_ofNat, star_pow, star_neg, star_one, hv]
  ring

/-! ### Euler–Lagrange $\mathcal{PT}$-parity and $k$-fold periodic integration by parts
(`E52`, `E53`) -/

/-- Each Euler–Lagrange term $(-1)^k \partial_x^k g$ is $\mathcal{PT}$-even whenever $g$ has
$\mathcal{PT}$-parity $(-1)^k$ (`E53`). -/
theorem isPTEvenScalar_eulerLagrangeTerm {g : ℝ → ℝ → ℂ} {k : ℕ}
    (heven : Even k → IsPTEvenScalar g) (hodd : Odd k → IsPTOddScalar g) :
    IsPTEvenScalar (fun x t ↦ (-1 : ℂ) ^ k * iteratedDeriv k (fun y ↦ g y t) x) := by
  intro x t
  have hiter := iteratedDeriv_x_ptScalar_uncond k g x t
  simp only [ptScalar_apply, star_mul, star_pow, star_neg, star_one]
  rcases Nat.even_or_odd k with hk | hk
  · have hpt : ptScalar g = g := funext fun y ↦ funext ((heven hk) y)
    rw [hpt] at hiter
    rw [mul_comm _ ((-1 : ℂ) ^ k), ← hiter, hk.neg_one_pow, one_mul]
  · have hpt : ptScalar g = -g := funext fun y ↦ funext ((hodd hk) y)
    have hd_neg : iteratedDeriv k (fun y ↦ (-g) y t) x =
        -iteratedDeriv k (fun y ↦ g y t) x := by
      have hfn : (fun y ↦ (-g) y t) = fun y ↦ (-1 : ℂ) * g y t := funext fun _ ↦ by simp
      rw [hfn, iteratedDeriv_const_mul_uncond]
      ring
    rw [hpt, hd_neg] at hiter
    rw [mul_comm _ ((-1 : ℂ) ^ k), ← hiter, hk.neg_one_pow]
    ring

/-- The Euler–Lagrange variational derivative $\sum_{k=0}^{M-1} (-1)^k \partial_x^k g_k$ is
$\mathcal{PT}$-even whenever each $g_k$ has $\mathcal{PT}$-parity $(-1)^k$ (`E53`). -/
theorem isPTEvenScalar_eulerLagrangeSum {g : ℕ → ℝ → ℝ → ℂ} (M : ℕ)
    (heven : ∀ k < M, Even k → IsPTEvenScalar (g k))
    (hodd : ∀ k < M, Odd k → IsPTOddScalar (g k)) :
    IsPTEvenScalar (fun x t ↦
      ∑ k ∈ Finset.range M, (-1 : ℂ) ^ k * iteratedDeriv k (fun y ↦ g k y t) x) := by
  intro x t
  simp only [ptScalar_apply, star_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < M := Finset.mem_range.mp hk
  exact isPTEvenScalar_eulerLagrangeTerm (heven k hk') (hodd k hk') x t

/-- $k$-fold integration by parts on $[-L, L]$ with matching boundary derivatives (`E52`). -/
theorem integral_iteratedDeriv_mul_eq_of_periodic {g h : ℝ → ℂ} {k : ℕ} {L : ℝ}
    (hg : ContDiff ℝ k g) (hh : ContDiff ℝ k h)
    (hbc : ∀ j < k, iteratedDeriv j g L * iteratedDeriv (k - 1 - j) h L =
      iteratedDeriv j g (-L) * iteratedDeriv (k - 1 - j) h (-L)) :
    (∫ x in (-L)..L, g x * iteratedDeriv k h x) =
      (-1 : ℂ) ^ k * ∫ x in (-L)..L, iteratedDeriv k g x * h x := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
      have hg_diff : Differentiable ℝ g :=
        hg.differentiable (by exact_mod_cast Nat.succ_ne_zero k)
      have hg_deriv_cont : ContDiff ℝ k (deriv g) := hg.deriv'
      have hg_deriv_diff : Continuous (deriv g) := hg_deriv_cont.continuous
      have hh_k : ContDiff ℝ k h := hh.of_le (by exact_mod_cast Nat.le_succ k)
      have hu_cont : ContDiff ℝ 1 (iteratedDeriv k h) := by
        rw [contDiff_iff_contDiffAt]
        intro x
        have h1 := contDiffAt_iteratedDeriv_x (u := fun y _ ↦ h y) (x := x) (t := 0)
          (hh.contDiffAt (x := x)) (Nat.le_succ k)
        have hcast : (((k + 1 : ℕ) : WithTop ℕ∞) - (k : WithTop ℕ∞)) =
            (((k + 1 - k : ℕ) : WithTop ℕ∞)) := by
          norm_cast
        rw [hcast] at h1
        simpa using h1
      have hu_diff : Differentiable ℝ (iteratedDeriv k h) := hu_cont.differentiable (by decide)
      have hdu_cont : Continuous (deriv (iteratedDeriv k h)) := by
        have h0 : ContDiff ℝ ((0 : ℕ) + 1) (iteratedDeriv k h) := hu_cont
        exact h0.deriv'.continuous
      have hprod_deriv : ∀ x : ℝ,
          HasDerivAt (fun y ↦ g y * iteratedDeriv k h y)
            (deriv g x * iteratedDeriv k h x + g x * deriv (iteratedDeriv k h) x) x :=
        fun x ↦ (hg_diff.differentiableAt.hasDerivAt).mul (hu_diff.differentiableAt.hasDerivAt)
      have h_int1 : IntervalIntegrable (fun x ↦ deriv g x * iteratedDeriv k h x) volume (-L) L :=
        (hg_deriv_diff.mul hu_cont.continuous).intervalIntegrable (-L) L
      have h_int2 : IntervalIntegrable (fun x ↦ g x * deriv (iteratedDeriv k h) x) volume (-L) L :=
        (hg.continuous.mul hdu_cont).intervalIntegrable (-L) L
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hprod_deriv x) (h_int1.add h_int2)
      have hbc0 := hbc 0 (Nat.zero_lt_succ k)
      simp only [iteratedDeriv_zero, Nat.add_sub_cancel, Nat.sub_zero] at hbc0
      rw [intervalIntegral.integral_add h_int1 h_int2, hbc0, sub_self] at hftc
      have hstep : (∫ x in (-L)..L, g x * iteratedDeriv (k + 1) h x) =
          -(∫ x in (-L)..L, deriv g x * iteratedDeriv k h x) := by
        rw [iteratedDeriv_succ]
        linear_combination hftc
      have hbc_next : ∀ j < k,
          iteratedDeriv j (deriv g) L * iteratedDeriv (k - 1 - j) h L =
            iteratedDeriv j (deriv g) (-L) * iteratedDeriv (k - 1 - j) h (-L) := by
        intro j hj
        have hidx : k - 1 - j = k + 1 - 1 - (j + 1) := by omega
        rw [← iteratedDeriv_succ', hidx]
        exact hbc (j + 1) (Nat.succ_lt_succ hj)
      rw [hstep, ih hg_deriv_cont hh_k hbc_next]
      have hiter_g : iteratedDeriv k (deriv g) = iteratedDeriv (k + 1) g :=
        (iteratedDeriv_succ' (n := k) (f := g)).symm
      rw [hiter_g, pow_succ']
      ring

/-! ### Explicit low-order KdV densities (`E53A`) -/

/-- First KdV density $\rho^1 = 3 v_0 = 3u$ (`E51`, `E53A`). -/
theorem kdvRecDensity_zero (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    kdvRecDensity u 0 x t = 3 * u x t := by
  rw [kdvRecDensity_def, kdvRecV_zero]
  ring

/-- Second KdV density $\rho^2 = -3 v_2 = \frac{1}{2}u^2 + 3 u_{xx}$ (`E51`, `E53A`). -/
theorem kdvRecDensity_one (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    kdvRecDensity u 1 x t = (1 / 2 : ℂ) * u x t ^ 2 + 3 * iteratedDeriv 2 (fun y ↦ u y t) x := by
  have hv1 : (fun y ↦ kdvRecV u 1 y t) = fun y ↦ (-I) * deriv (fun z ↦ u z t) y := by
    funext y
    rw [kdvRecV_succ, kdvRecV_zero]
    simp
  rw [kdvRecDensity_def, kdvRecV_succ, hv1, deriv_const_mul_field,
    iteratedDeriv_succ, iteratedDeriv_one]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_one, kdvRecV_zero]
  have hI : (-I : ℂ) * (-I) = -1 := by
    calc
      (-I : ℂ) * (-I) = I ^ 2 := by ring
      _ = -1 := Complex.I_sq
  calc
    3 * (-1 : ℂ) * (-I * (-I * deriv (deriv (fun z ↦ u z t)) x) -
        1 / 6 * (u x t * u x t))
      = 3 * (-1 : ℂ) * (((-I) * (-I)) * deriv (deriv (fun z ↦ u z t)) x -
          1 / 6 * u x t ^ 2) := by ring
    _ = (1 / 2 : ℂ) * u x t ^ 2 + 3 * deriv (deriv (fun z ↦ u z t)) x := by
          rw [hI]
          ring

/-- Third KdV density $\rho^3 = 3 v_4 = \frac{1}{6}u^3 + \frac{5}{2}u_x^2 + 3 u u_{xx} +
3 u_{xxxx}$ (`E51`, `E53A`). -/
theorem kdvRecDensity_two {u : ℝ → ℝ → ℂ} {t : ℝ} (hx : ContDiff ℝ 4 (fun y ↦ u y t)) (x : ℝ) :
    kdvRecDensity u 2 x t =
      (1 / 6 : ℂ) * u x t ^ 3 + (5 / 2 : ℂ) * deriv (fun y ↦ u y t) x ^ 2 +
        3 * u x t * iteratedDeriv 2 (fun y ↦ u y t) x +
        3 * iteratedDeriv 4 (fun y ↦ u y t) x := by
  have hu0 : Differentiable ℝ (fun y ↦ u y t) := hx.differentiable (by decide)
  have hu1 : Differentiable ℝ (deriv (fun y ↦ u y t)) :=
    (hx.of_le (by decide)).differentiable_deriv_two
  have hu2 : Differentiable ℝ (iteratedDeriv 2 (fun y ↦ u y t)) := by
    have h2 : ContDiff ℝ 2 (deriv (deriv (fun y ↦ u y t))) := hx.deriv'.deriv'
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact h2.differentiable (by decide)
  have hu3 : Differentiable ℝ (iteratedDeriv 3 (fun y ↦ u y t)) := by
    have h3 : ContDiff ℝ 1 (deriv (deriv (deriv (fun y ↦ u y t)))) := hx.deriv'.deriv'.deriv'
    have h3eq : iteratedDeriv 3 (fun y ↦ u y t) =
        deriv (deriv (deriv (fun y ↦ u y t))) := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    rw [h3eq]
    exact h3.differentiable (by decide)
  have hv1 : ∀ y, kdvRecV u 1 y t = (-I) * deriv (fun z ↦ u z t) y := by
    intro y
    rw [kdvRecV_succ, kdvRecV_zero]
    simp
  have hv2 : ∀ y, kdvRecV u 2 y t =
      -iteratedDeriv 2 (fun z ↦ u z t) y - (1 / 6 : ℂ) * u y t ^ 2 := by
    intro y
    have hv1fun : (fun z ↦ kdvRecV u 1 z t) = fun z ↦ (-I) * deriv (fun w ↦ u w t) z :=
      funext hv1
    rw [kdvRecV_succ, hv1fun, deriv_const_mul_field, iteratedDeriv_succ, iteratedDeriv_one]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, kdvRecV_zero]
    have hI : (-I : ℂ) * (-I) = -1 := by
      calc
        (-I : ℂ) * (-I) = I ^ 2 := by ring
        _ = -1 := Complex.I_sq
    calc
      -I * (-I * deriv (deriv (fun z ↦ u z t)) y) - 1 / 6 * (u y t * u y t)
        = ((-I) * (-I)) * deriv (deriv (fun z ↦ u z t)) y - 1 / 6 * u y t ^ 2 := by ring
      _ = -deriv (deriv (fun z ↦ u z t)) y - 1 / 6 * u y t ^ 2 := by rw [hI]; ring
  have hv3 : ∀ y, kdvRecV u 3 y t =
      I * iteratedDeriv 3 (fun z ↦ u z t) y +
        ((2 * I) / 3 : ℂ) * (u y t * deriv (fun z ↦ u z t) y) := by
    intro y
    have hv2fun : (fun z ↦ kdvRecV u 2 z t) =
        fun z ↦ -iteratedDeriv 2 (fun w ↦ u w t) z - (1 / 6 : ℂ) * u z t ^ 2 :=
      funext hv2
    have hdu2 : HasDerivAt (iteratedDeriv 2 (fun z ↦ u z t))
        (iteratedDeriv 3 (fun z ↦ u z t) y) y := by
      rw [iteratedDeriv_succ (n := 2)]
      exact (hu2.differentiableAt (x := y)).hasDerivAt
    have hdv2 : HasDerivAt
        (fun z ↦ -iteratedDeriv 2 (fun w ↦ u w t) z - (1 / 6 : ℂ) * u z t ^ 2)
        (-iteratedDeriv 3 (fun z ↦ u z t) y -
          (1 / 6 : ℂ) * (2 * u y t ^ 1 * deriv (fun z ↦ u z t) y)) y :=
      hdu2.neg.sub (((hu0.differentiableAt (x := y)).hasDerivAt.pow 2).const_mul (1 / 6 : ℂ))
    rw [kdvRecV_succ, hv2fun, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      kdvRecV_zero, hv1, hdv2.deriv]
    have hI : (-I : ℂ) * (-1) = I := by ring
    calc
      -I * (-iteratedDeriv 3 (fun z ↦ u z t) y -
          1 / 6 * (2 * u y t ^ 1 * deriv (fun z ↦ u z t) y)) -
          1 / 6 * (-I * deriv (fun z ↦ u z t) y * u y t +
            u y t * (-I * deriv (fun z ↦ u z t) y))
        = ((-I) * (-1)) * iteratedDeriv 3 (fun z ↦ u z t) y +
            ((2 * I) / 3 : ℂ) * (u y t * deriv (fun z ↦ u z t) y) := by ring
      _ = I * iteratedDeriv 3 (fun z ↦ u z t) y +
            ((2 * I) / 3 : ℂ) * (u y t * deriv (fun z ↦ u z t) y) := by rw [hI]
  have hv3fun : (fun y ↦ kdvRecV u 3 y t) =
      fun y ↦ I * iteratedDeriv 3 (fun z ↦ u z t) y +
        ((2 * I) / 3 : ℂ) * (u y t * deriv (fun z ↦ u z t) y) :=
    funext hv3
  have hdu3 : HasDerivAt (iteratedDeriv 3 (fun z ↦ u z t))
      (iteratedDeriv 4 (fun z ↦ u z t) x) x := by
    rw [iteratedDeriv_succ (n := 3)]
    exact (hu3.differentiableAt (x := x)).hasDerivAt
  have hprod : HasDerivAt (fun y ↦ u y t * deriv (fun z ↦ u z t) y)
      (deriv (fun y ↦ u y t) x * deriv (fun z ↦ u z t) x +
        u x t * iteratedDeriv 2 (fun z ↦ u z t) x) x := by
    have h := (hu0.differentiableAt (x := x)).hasDerivAt.fun_mul
      (hu1.differentiableAt (x := x)).hasDerivAt
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
  have hdv3 : HasDerivAt
      (fun y ↦ I * iteratedDeriv 3 (fun z ↦ u z t) y +
        ((2 * I) / 3 : ℂ) * (u y t * deriv (fun z ↦ u z t) y))
      (I * iteratedDeriv 4 (fun z ↦ u z t) x +
        ((2 * I) / 3 : ℂ) * (deriv (fun y ↦ u y t) x * deriv (fun z ↦ u z t) x +
          u x t * iteratedDeriv 2 (fun z ↦ u z t) x)) x :=
    (hdu3.const_mul I).add (hprod.const_mul (((2 * I) / 3 : ℂ)))
  rw [kdvRecDensity_def, kdvRecV_succ, hv3fun,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    kdvRecV_zero, hv1, hv2, hdv3.deriv]
  have hI2 : (-I : ℂ) * I = 1 := by
    calc
      (-I : ℂ) * I = -(I ^ 2) := by ring
      _ = 1 := by rw [Complex.I_sq]; ring
  have hIneg : (-I : ℂ) * (-I) = -1 := by
    calc
      (-I : ℂ) * (-I) = I ^ 2 := by ring
      _ = -1 := Complex.I_sq
  calc
    3 * (-1 : ℂ) ^ 2 *
        (-I * (I * iteratedDeriv 4 (fun z ↦ u z t) x +
            (2 * I) / 3 * (deriv (fun y ↦ u y t) x * deriv (fun z ↦ u z t) x +
              u x t * iteratedDeriv 2 (fun z ↦ u z t) x)) -
          1 / 6 * ((-iteratedDeriv 2 (fun z ↦ u z t) x - 1 / 6 * u x t ^ 2) * u x t +
            -I * deriv (fun z ↦ u z t) x * (-I * deriv (fun z ↦ u z t) x) +
            u x t * (-iteratedDeriv 2 (fun z ↦ u z t) x - 1 / 6 * u x t ^ 2)))
      = 3 * ((-I * I) * iteratedDeriv 4 (fun z ↦ u z t) x +
          ((-I * I) * (2 / 3 : ℂ) - 1 / 6 * (-I * -I)) * deriv (fun y ↦ u y t) x ^ 2 +
          ((-I * I) * (2 / 3 : ℂ) + 1 / 3) * (u x t * iteratedDeriv 2 (fun z ↦ u z t) x) +
          (1 / 18 : ℂ) * u x t ^ 3) := by ring
    _ = (1 / 6 : ℂ) * u x t ^ 3 + (5 / 2 : ℂ) * deriv (fun y ↦ u y t) x ^ 2 +
          3 * u x t * iteratedDeriv 2 (fun y ↦ u y t) x +
          3 * iteratedDeriv 4 (fun y ↦ u y t) x := by
        rw [hI2, hIneg]
        ring

private lemma integral_cos_neg_pi_pi : (∫ x in (-Real.pi)..Real.pi, Real.cos x) = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable _ _)
    (a := -Real.pi) (b := Real.pi)
  simpa using h

private lemma integral_sin_sq_neg_pi_pi :
    (∫ x in (-Real.pi)..Real.pi, Real.sin x ^ 2) = Real.pi := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ (y - Real.sin y * Real.cos y) / 2) (Real.sin x ^ 2) x := by
    intro x
    have h1 := ((hasDerivAt_id x).sub
      ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x))).div_const (2 : ℝ)
    convert h1 using 1
    · rfl
    · have hid := Real.sin_sq_add_cos_sq x
      calc
        Real.sin x ^ 2 = (1 - (Real.cos x ^ 2 - Real.sin x ^ 2)) / 2 := by rw [← hid]; ring
        _ = (1 - (Real.cos x * Real.cos x + Real.sin x * -Real.sin x)) / 2 := by ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hd x) ((Real.continuous_sin.pow 2).intervalIntegrable _ _)
    (a := -Real.pi) (b := Real.pi)
  simp only [Real.sin_pi, Real.sin_neg, Real.cos_pi, Real.cos_neg] at h
  linarith

private lemma integral_cos_sq_neg_pi_pi :
    (∫ x in (-Real.pi)..Real.pi, Real.cos x ^ 2) = Real.pi := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ (y + Real.sin y * Real.cos y) / 2) (Real.cos x ^ 2) x := by
    intro x
    have h1 := ((hasDerivAt_id x).add
      ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x))).div_const (2 : ℝ)
    convert h1 using 1
    · rfl
    · have hid := Real.sin_sq_add_cos_sq x
      calc
        Real.cos x ^ 2 = (1 + (Real.cos x ^ 2 - Real.sin x ^ 2)) / 2 := by rw [← hid]; ring
        _ = (1 + (Real.cos x * Real.cos x + Real.sin x * -Real.sin x)) / 2 := by ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hd x) ((Real.continuous_cos.pow 2).intervalIntegrable _ _)
    (a := -Real.pi) (b := Real.pi)
  simp only [Real.sin_pi, Real.sin_neg, Real.cos_pi, Real.cos_neg] at h
  linarith

private lemma integral_cos_cube_neg_pi_pi :
    (∫ x in (-Real.pi)..Real.pi, Real.cos x ^ 3) = 0 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ Real.sin y - Real.sin y ^ 3 / 3) (Real.cos x ^ 3) x := by
    intro x
    have h1 := (Real.hasDerivAt_sin x).sub (((Real.hasDerivAt_sin x).pow 3).div_const (3 : ℝ))
    convert h1 using 1
    have hid := Real.sin_sq_add_cos_sq x
    linear_combination Real.cos x * hid
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hd x) ((Real.continuous_cos.pow 3).intervalIntegrable _ _)
    (a := -Real.pi) (b := Real.pi)
  simp [Real.sin_pi, Real.sin_neg] at h
  linarith

private lemma deriv_ofReal_comp (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y : ℝ ↦ ((f y : ℝ) : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv
  · have hns : ¬DifferentiableAt ℝ (fun y : ℝ ↦ ((f y : ℝ) : ℂ)) x := by
      intro hcf
      have hcomp := Complex.reCLM.differentiableAt.comp x hcf
      have hre : (⇑Complex.reCLM ∘ fun y : ℝ ↦ ((f y : ℝ) : ℂ)) = f :=
        funext fun y ↦ Complex.ofReal_re (f y)
      rw [hre] at hcomp
      exact hf hcomp
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hns,
      Complex.ofReal_zero]

/-- Periodic integral counterexample ruling out all $2\pi$-periodic total derivatives in `E53A`:
on the $\mathcal{PT}$-even profile $u(x, t) = \cos x$, the integral of `kdvRecDensity u 2` over
$[-\pi, \pi]$ is $-\pi / 2$, whereas the integral of $\frac{1}{6}u^3 + 4u_x^2 + u u_{xx}$ is
$3\pi$. -/
theorem e53a_third_density_counterexample :
    let u : ℝ → ℝ → ℂ := fun x _ ↦ ((Real.cos x : ℝ) : ℂ)
    IsPTEvenScalar u ∧
      (∫ x in (-Real.pi)..Real.pi, kdvRecDensity u 2 x 0) ≠
        ∫ x in (-Real.pi)..Real.pi,
          ((1 / 6 : ℂ) * u x 0 ^ 3 + 4 * deriv (fun y ↦ u y 0) x ^ 2 +
            u x 0 * iteratedDeriv 2 (fun y ↦ u y 0) x) := by
  intro u
  have hx : ContDiff ℝ 4 (fun y : ℝ ↦ u y 0) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_cos
  have hd1 : ∀ y : ℝ, deriv (fun z ↦ u z 0) y = ((-Real.sin y : ℝ) : ℂ) := fun y ↦ by
    rw [deriv_ofReal_comp Real.cos y, (Real.hasDerivAt_cos y).deriv]
  have hd2 : ∀ y : ℝ, iteratedDeriv 2 (fun z ↦ u z 0) y = ((-Real.cos y : ℝ) : ℂ) := fun y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1, deriv_ofReal_comp]
    exact congrArg Complex.ofReal (Real.hasDerivAt_sin y).neg.deriv
  have hd3 : ∀ y : ℝ, iteratedDeriv 3 (fun z ↦ u z 0) y = ((Real.sin y : ℝ) : ℂ) := fun y ↦ by
    rw [iteratedDeriv_succ, funext hd2, deriv_ofReal_comp]
    exact congrArg Complex.ofReal ((Real.hasDerivAt_cos y).neg.deriv.trans (neg_neg _))
  have hd4 : ∀ y : ℝ, iteratedDeriv 4 (fun z ↦ u z 0) y = ((Real.cos y : ℝ) : ℂ) := fun y ↦ by
    rw [iteratedDeriv_succ, funext hd3, deriv_ofReal_comp, (Real.hasDerivAt_sin y).deriv]
  refine ⟨?_, ?_⟩
  · intro x t
    simp only [ptScalar_apply, u, Complex.star_def, Complex.conj_ofReal, Real.cos_neg]
  · have hlhs_fn : (fun x : ℝ ↦ kdvRecDensity u 2 x 0) = fun x : ℝ ↦
        (((1 / 6 : ℝ) * Real.cos x ^ 3 + (5 / 2 : ℝ) * Real.sin x ^ 2 -
          3 * Real.cos x ^ 2 + 3 * Real.cos x : ℝ) : ℂ) := by
      ext x
      rw [kdvRecDensity_two hx x, hd1, hd2, hd4]
      dsimp only [u]
      push_cast
      ring
    have hrhs_fn : (fun x : ℝ ↦ (1 / 6 : ℂ) * u x 0 ^ 3 + 4 * deriv (fun y ↦ u y 0) x ^ 2 +
          u x 0 * iteratedDeriv 2 (fun y ↦ u y 0) x) = fun x : ℝ ↦
        (((1 / 6 : ℝ) * Real.cos x ^ 3 + 4 * Real.sin x ^ 2 - Real.cos x ^ 2 : ℝ) : ℂ) := by
      ext x
      rw [hd1, hd2]
      dsimp only [u]
      push_cast
      ring
    have hc1 : IntervalIntegrable (fun x : ℝ ↦ (1 / 6 : ℝ) * Real.cos x ^ 3)
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul (Real.continuous_cos.pow 3)).intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun x : ℝ ↦ (5 / 2 : ℝ) * Real.sin x ^ 2)
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
    have hc3 : IntervalIntegrable (fun x : ℝ ↦ 3 * Real.cos x ^ 2)
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
    have hc4 : IntervalIntegrable (fun x : ℝ ↦ 3 * Real.cos x)
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
    have hc5 : IntervalIntegrable (fun x : ℝ ↦ 4 * Real.sin x ^ 2)
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
    have hc6 : IntervalIntegrable (fun x : ℝ ↦ Real.cos x ^ 2)
        volume (-Real.pi) Real.pi :=
      (Real.continuous_cos.pow 2).intervalIntegrable _ _
    have hlhs_real :
        (∫ x in (-Real.pi)..Real.pi,
          ((1 / 6 : ℝ) * Real.cos x ^ 3 + (5 / 2 : ℝ) * Real.sin x ^ 2 -
            3 * Real.cos x ^ 2 + 3 * Real.cos x)) = -Real.pi / 2 := by
      rw [intervalIntegral.integral_add ((hc1.add hc2).sub hc3) hc4,
        intervalIntegral.integral_sub (hc1.add hc2) hc3,
        intervalIntegral.integral_add hc1 hc2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_cube_neg_pi_pi, integral_sin_sq_neg_pi_pi,
        integral_cos_sq_neg_pi_pi, integral_cos_neg_pi_pi]
      ring
    have hrhs_real :
        (∫ x in (-Real.pi)..Real.pi,
          ((1 / 6 : ℝ) * Real.cos x ^ 3 + 4 * Real.sin x ^ 2 - Real.cos x ^ 2)) =
        3 * Real.pi := by
      rw [intervalIntegral.integral_sub (hc1.add hc5) hc6,
        intervalIntegral.integral_add hc1 hc5,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_cube_neg_pi_pi, integral_sin_sq_neg_pi_pi, integral_cos_sq_neg_pi_pi]
      ring
    have hL := Complex.ofRealCLM.intervalIntegral_comp_comm ((hc1.add hc2).sub hc3 |>.add hc4)
    have hR := Complex.ofRealCLM.intervalIntegral_comp_comm ((hc1.add hc5).sub hc6)
    rw [hlhs_fn, hrhs_fn]
    change (∫ x in (-Real.pi)..Real.pi,
        Complex.ofRealCLM ((1 / 6 : ℝ) * Real.cos x ^ 3 + (5 / 2 : ℝ) * Real.sin x ^ 2 -
          3 * Real.cos x ^ 2 + 3 * Real.cos x)) ≠
      ∫ x in (-Real.pi)..Real.pi,
        Complex.ofRealCLM ((1 / 6 : ℝ) * Real.cos x ^ 3 + 4 * Real.sin x ^ 2 - Real.cos x ^ 2)
    rw [hL, hR, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, hlhs_real, hrhs_real]
    simp only [ne_eq, Complex.ofReal_inj]
    linarith [Real.pi_pos]

end

end Papers.arxiv_2510_05065
