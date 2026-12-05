module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Cass, Francesco Piatti, Jeffrey Pei,
   "Numerical Schemes for Signature Kernels", arXiv:2502.08470,
   https://arxiv.org/abs/2502.08470v1, DOI: https://doi.org/10.1137/25m1740681. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentLimit
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Riemann Kernel and Modified Bessel Identities

This module defines the Riemann kernel and its normalized derivative kernel for the constant-
coefficient linear Goursat PDE $\partial_s \partial_t k = C k$, together with their Bessel,
hypergeometric, power-series, smoothness, and partial-derivative properties, under standard Lean
axioms.

## Main declarations

* `riemannKernel`, `riemannKernelDeriv`: the entire Riemann kernel
  $R(w, z) = \mathrm{Re}\, J_0(2 i \sqrt{C w z}) = I_0(2 \sqrt{C w z}) = {}_0 F_1(; 1; C w z)$ and
  its normalized derivative kernel ${}_0 F_1(; 2; C w z)$.
* `riemannKernel_eq_besselI_complex`, `riemannKernel_eq_hypergeometric0F1`, `hasSum_riemannKernel`,
  `riemannKernel_eq_besselI_of_nonneg`, `riemannKernel_symm`, `riemannKernelDeriv_symm`.
* `besselI_nat_eq_besselJ_and_hasSum`: link $I_n(z) = i^{-n} J_n(i z)$ and the power series of
  $I_n(2 x)$.
* `hasSum_riemannKernelDeriv`, `riemannKernelDeriv_eq_besselI_one_of_pos`,
  `contDiff_riemannKernel`, `contDiff_riemannKernelDeriv`, `hasDerivAt_riemannKernel_fst`,
  `hasDerivAt_riemannKernel_snd`, `hasDerivAt_riemannKernel_mixed`.

## Source correspondence

Formalizes Section 3.1 (Remark 3.1) and the Riemann-kernel calculus prerequisites
from *Numerical Schemes for Signature Kernels* (`arXiv:2502.08470`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_08470

open scoped ContDiff Nat

/-- The Riemann function $R(w, z) = \mathrm{Re}\, J_0(2 i \sqrt{C w z})$ for the constant-
coefficient Goursat equation $\partial_s \partial_t k = C k$. Defined for all real $C, w, z$ via
the complex square root; its imaginary part vanishes identically. -/
noncomputable def riemannKernel (C w z : ℝ) : ℝ :=
  (Complex.besselJ 0 (2 * Complex.I * Complex.sqrt ((C * w * z : ℝ) : ℂ))).re

/-- Definitional unfolding of `riemannKernel`. -/
theorem riemannKernel_def (C w z : ℝ) :
    riemannKernel C w z =
      (Complex.besselJ 0 (2 * Complex.I * Complex.sqrt ((C * w * z : ℝ) : ℂ))).re := by
  rw [riemannKernel]

/-- Normalized derivative kernel associated with `riemannKernel`, equal to
$\mathrm{Re}\, {}_0 F_1(; 2; C w z) = \sum_{m=0}^{\infty} \frac{(C w z)^m}{m!(m+1)!}$. -/
noncomputable def riemannKernelDeriv (C w z : ℝ) : ℝ :=
  (Complex.hypergeometric0F1 2 ((C * w * z : ℝ) : ℂ)).re

/-- Definitional unfolding of `riemannKernelDeriv`. -/
theorem riemannKernelDeriv_def (C w z : ℝ) :
    riemannKernelDeriv C w z = (Complex.hypergeometric0F1 2 ((C * w * z : ℝ) : ℂ)).re := by
  rw [riemannKernelDeriv]

private lemma one_add_nat_ne_zero_complex (n : ℕ) : (1 : ℂ) + (n : ℂ) ≠ 0 := by
  exact_mod_cast (show 1 + n ≠ 0 by omega)

private lemma two_add_nat_ne_zero_complex (n : ℕ) : (2 : ℂ) + (n : ℂ) ≠ 0 := by
  exact_mod_cast (show 2 + n ≠ 0 by omega)

private lemma one_add_nat_ne_zero_real (n : ℕ) : (1 : ℝ) + (n : ℝ) ≠ 0 := by
  exact_mod_cast (show 1 + n ≠ 0 by omega)

private lemma two_add_nat_ne_zero_real (n : ℕ) : (2 : ℝ) + (n : ℝ) ≠ 0 := by
  exact_mod_cast (show 2 + n ≠ 0 by omega)

private lemma complex_sq_sqrt (z : ℂ) : (Complex.sqrt z) ^ 2 = z := by
  rw [Complex.sqrt_eq_real_add_ite]
  have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have h1 : 0 ≤ (‖z‖ + z.re) / 2 := by linarith [(abs_le.mp hre_le).1]
  have h2 : 0 ≤ (‖z‖ - z.re) / 2 := by linarith [(abs_le.mp hre_le).2]
  set a : ℝ := √((‖z‖ + z.re) / 2)
  set b : ℝ := √((‖z‖ - z.re) / 2)
  set s : ℝ := if 0 ≤ z.im then 1 else -1
  have ha2 : a * a = (‖z‖ + z.re) / 2 := Real.mul_self_sqrt h1
  have hb2 : b * b = (‖z‖ - z.re) / 2 := Real.mul_self_sqrt h2
  have hs2 : s * s = 1 := by simp only [s]; split_ifs <;> norm_num
  have hsim : s * |z.im| = z.im := by
    simp only [s]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h), neg_neg]
  have hmul : a * b = |z.im| / 2 := by
    rw [← Real.sqrt_mul h1]
    have hsq : (‖z‖ + z.re) / 2 * ((‖z‖ - z.re) / 2) = (z.im / 2) ^ 2 := by
      have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      nlinarith
    rw [hsq, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hite : (if 0 ≤ z.im then (1 : ℂ) else -1) = (s : ℂ) := by
    simp only [s]; split_ifs <;> simp
  rw [hite]
  apply Complex.ext
  · simp only [sq, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, add_zero, zero_mul, mul_one]
    nlinarith [ha2, hb2, hs2]
  · simp only [sq, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, add_zero, zero_mul, mul_one]
    linear_combination 2 * s * hmul + hsim

private lemma complex_sqrt_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp [Complex.norm_real, abs_of_nonneg hx, show (x + x) / 2 = x by ring]

private lemma ascPochhammer_eval_one_real (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 : ℝ) = (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

private lemma ascPochhammer_eval_two_real (n : ℕ) :
    (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1)! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1), Nat.cast_mul]
    push_cast
    ring

/-- The Riemann kernel agrees with the complex modified Bessel function $I_0(2\sqrt{Cwz})$. -/
theorem riemannKernel_eq_besselI_complex (C w z : ℝ) :
    riemannKernel C w z =
      (Complex.besselI 0 (2 * Complex.sqrt ((C * w * z : ℝ) : ℂ))).re := by
  rw [riemannKernel_def, Complex.besselI_zero_eq_besselJ_zero]
  congr 2
  ring

/-- The Riemann kernel agrees with the confluent hypergeometric limit function ${}_0F_1(;1;Cwz)$
for all real $C, w, z$. -/
theorem riemannKernel_eq_hypergeometric0F1 (C w z : ℝ) :
    riemannKernel C w z = (Complex.hypergeometric0F1 1 ((C * w * z : ℝ) : ℂ)).re := by
  rw [riemannKernel_def]
  have h0 : ∀ n : ℕ, (0 : ℂ) + 1 + n ≠ 0 := fun n ↦ by
    simpa using one_add_nat_ne_zero_complex n
  rw [Complex.besselJ_eq_cpow_mul_hypergeometric0F1_div_Gamma h0]
  have hsq : -(2 * Complex.I * Complex.sqrt ((C * w * z : ℝ) : ℂ) / 2) ^ 2 =
      ((C * w * z : ℝ) : ℂ) := by
    have hmul : 2 * Complex.I * Complex.sqrt ((C * w * z : ℝ) : ℂ) / 2 =
        Complex.I * Complex.sqrt ((C * w * z : ℝ) : ℂ) := by ring
    rw [hmul, mul_pow, Complex.I_sq, complex_sq_sqrt]
    ring
  rw [Complex.cpow_zero, zero_add, Complex.Gamma_one, div_one, one_mul, hsq]

/-- Power-series expansion of `riemannKernel` valid for all $C, w, z \in \mathbb{R}$. -/
theorem hasSum_riemannKernel (C w z : ℝ) :
    HasSum (fun m : ℕ ↦ (C * w * z) ^ m / ((m ! : ℝ) ^ 2)) (riemannKernel C w z) := by
  rw [riemannKernel_eq_hypergeometric0F1]
  have h := Complex.hasSum_hypergeometric0F1_ofReal one_add_nat_ne_zero_real (C * w * z)
  refine h.congr_fun fun m ↦ ?_
  rw [ascPochhammer_eval_one_real, sq]

/-- When $C w z \ge 0$, the Riemann kernel coincides with $I_0(2\sqrt{C w z})$. -/
theorem riemannKernel_eq_besselI_of_nonneg {C w z : ℝ} (h : 0 ≤ C * w * z) :
    riemannKernel C w z = Real.besselI 0 (2 * Real.sqrt (C * w * z)) := by
  rw [riemannKernel_eq_besselI_complex, complex_sqrt_ofReal_of_nonneg h]
  have h2 : (2 : ℂ) * ((Real.sqrt (C * w * z) : ℝ) : ℂ) =
      ((2 * Real.sqrt (C * w * z) : ℝ) : ℂ) := by push_cast; ring
  rw [h2]
  simpa using Complex.besselI_ofReal_re 0 (2 * Real.sqrt (C * w * z))

/-- Evaluating `riemannKernel` at $w = 0$ yields $1$. -/
@[simp]
theorem riemannKernel_zero_left (C z : ℝ) : riemannKernel C 0 z = 1 := by
  rw [riemannKernel_eq_hypergeometric0F1]
  simp [Complex.hypergeometric0F1_zero_right]

/-- Evaluating `riemannKernel` at $z = 0$ yields $1$. -/
@[simp]
theorem riemannKernel_zero_right (C w : ℝ) : riemannKernel C w 0 = 1 := by
  rw [riemannKernel_eq_hypergeometric0F1]
  simp [Complex.hypergeometric0F1_zero_right]

/-- Evaluating `riemannKernel` at $C = 0$ yields $1$. -/
@[simp]
theorem riemannKernel_zero_const (w z : ℝ) : riemannKernel 0 w z = 1 := by
  rw [riemannKernel_eq_hypergeometric0F1]
  simp [Complex.hypergeometric0F1_zero_right]

/-- Symmetry of `riemannKernel` in its spatial arguments. -/
theorem riemannKernel_symm (C w z : ℝ) : riemannKernel C w z = riemannKernel C z w := by
  rw [riemannKernel_eq_hypergeometric0F1, riemannKernel_eq_hypergeometric0F1]
  congr 2
  push_cast
  ring

/-- Symmetry of `riemannKernelDeriv` in its spatial arguments. -/
theorem riemannKernelDeriv_symm (C w z : ℝ) :
    riemannKernelDeriv C w z = riemannKernelDeriv C z w := by
  rw [riemannKernelDeriv_def, riemannKernelDeriv_def]
  congr 2
  push_cast
  ring

/-- For every $n \in \mathbb{N}$, the modified Bessel function satisfies
$I_n(z) = i^{-n} J_n(i z)$ for all $z \in \mathbb{C}$, and
$I_n(2 x) = \sum_{k=0}^\infty \frac{x^{2 k + n}}{k!(n + k)!}$ for all $x \in \mathbb{R}$. -/
theorem besselI_nat_eq_besselJ_and_hasSum (n : ℕ) :
    (∀ z : ℂ, Complex.besselI (n : ℂ) z =
        (Complex.I : ℂ) ^ (-(n : ℤ)) * Complex.besselJ n (Complex.I * z)) ∧
      (∀ x : ℝ, HasSum (fun k : ℕ ↦ x ^ (2 * k + n) / ((k ! : ℝ) * ((n + k)! : ℝ)))
        (Real.besselI n (2 * x))) := by
  refine ⟨fun z ↦ ?_, fun x ↦ ?_⟩
  · simpa using Complex.besselI_int_eq_besselJ (n : ℤ) z
  · refine (Real.hasSum_besselI_natCast n (2 * x)).congr_fun fun k ↦ ?_
    have h2 : (2 * x) / 2 = x := by ring
    rw [h2, Nat.add_comm k n]

/-- Power-series expansion of `riemannKernelDeriv` valid for all $C, w, z \in \mathbb{R}$. -/
theorem hasSum_riemannKernelDeriv (C w z : ℝ) :
    HasSum (fun m : ℕ ↦ (C * w * z) ^ m / ((m ! : ℝ) * ((m + 1)! : ℝ)))
      (riemannKernelDeriv C w z) := by
  rw [riemannKernelDeriv_def]
  have h := Complex.hasSum_hypergeometric0F1_ofReal two_add_nat_ne_zero_real (C * w * z)
  refine h.congr_fun fun m ↦ ?_
  rw [ascPochhammer_eval_two_real]
  ring

/-- When $C w z > 0$, `riemannKernelDeriv` equals $I_1(2\sqrt{Cwz}) / \sqrt{Cwz}$. -/
theorem riemannKernelDeriv_eq_besselI_one_of_pos {C w z : ℝ} (h : 0 < C * w * z) :
    riemannKernelDeriv C w z =
      Real.besselI 1 (2 * Real.sqrt (C * w * z)) / Real.sqrt (C * w * z) := by
  have hs : 0 < Real.sqrt (C * w * z) := Real.sqrt_pos.mpr h
  have h1 := ((besselI_nat_eq_besselJ_and_hasSum 1).2 (Real.sqrt (C * w * z))).div_const
    (Real.sqrt (C * w * z))
  rw [Nat.cast_one] at h1
  have h2 := hasSum_riemannKernelDeriv C w z
  refine h2.unique (h1.congr_fun fun m ↦ ?_)
  have hpow : Real.sqrt (C * w * z) ^ (2 * m + 1) =
      (C * w * z) ^ m * Real.sqrt (C * w * z) := by
    rw [pow_succ, pow_mul, Real.sq_sqrt h.le]
  rw [hpow, Nat.add_comm 1 m]
  have hs0 : Real.sqrt (C * w * z) ≠ 0 := hs.ne'
  field_simp [hs0]

private lemma hasDerivAt_hypergeometric0F1_re {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (Complex.hypergeometric0F1 (b : ℂ) (u : ℂ)).re)
      (b⁻¹ * (Complex.hypergeometric0F1 ((b + 1 : ℝ) : ℂ) (x : ℂ)).re) x := by
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hb n
  have hdC : HasDerivAt (fun u : ℝ ↦ Complex.hypergeometric0F1 (b : ℂ) (u : ℂ))
      ((b : ℂ)⁻¹ * Complex.hypergeometric0F1 ((b : ℂ) + 1) (x : ℂ)) x := by
    simpa using (Complex.hasDerivAt_hypergeometric0F1 hbC (x : ℂ)).comp_ofReal
  have hdR := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdC
  refine hdR.congr_deriv ?_
  change (((b : ℂ)⁻¹ * Complex.hypergeometric0F1 ((b : ℂ) + 1) (x : ℂ))).re = _
  rw [show (b : ℂ)⁻¹ = ((b⁻¹ : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
  push_cast
  rfl

private lemma contDiff_hypergeometric0F1_re {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) :
    ContDiff ℝ ∞ (fun u : ℝ ↦ (Complex.hypergeometric0F1 (b : ℂ) (u : ℂ)).re) := by
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hb n
  have ha : ContDiff ℂ ∞ (Complex.hypergeometric0F1 (b : ℂ)) :=
    contDiffOn_univ.mp ((Complex.analyticOnNhd_hypergeometric0F1 hbC).contDiffOn uniqueDiffOn_univ)
  have haR : ContDiff ℝ ∞ (Complex.hypergeometric0F1 (b : ℂ)) := ha.restrict_scalars ℝ
  exact Complex.reCLM.contDiff.comp (haR.comp Complex.ofRealCLM.contDiff)

/-- Smoothness ($C^\infty$) of `riemannKernel C` as a function of $(w, z) \in \mathbb{R}^2$. -/
theorem contDiff_riemannKernel (C : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ riemannKernel C p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ riemannKernel C p.1 p.2) =
      fun p : ℝ × ℝ ↦
        (Complex.hypergeometric0F1 ((1 : ℝ) : ℂ) (((C * p.1 * p.2 : ℝ) : ℂ))).re := by
    ext p
    simpa using riemannKernel_eq_hypergeometric0F1 C p.1 p.2
  rw [heq]
  exact (contDiff_hypergeometric0F1_re one_add_nat_ne_zero_real).comp
    ((contDiff_const.mul contDiff_fst).mul contDiff_snd)

/-- Smoothness ($C^\infty$) of `riemannKernelDeriv C` as a function of $(w, z) \in \mathbb{R}^2$.
-/
theorem contDiff_riemannKernelDeriv (C : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ riemannKernelDeriv C p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ riemannKernelDeriv C p.1 p.2) =
      fun p : ℝ × ℝ ↦
        (Complex.hypergeometric0F1 ((2 : ℝ) : ℂ) (((C * p.1 * p.2 : ℝ) : ℂ))).re := by
    ext p
    simp [riemannKernelDeriv_def]
  rw [heq]
  exact (contDiff_hypergeometric0F1_re two_add_nat_ne_zero_real).comp
    ((contDiff_const.mul contDiff_fst).mul contDiff_snd)

/-- Derivative of `riemannKernel` in the first spatial argument. -/
theorem hasDerivAt_riemannKernel_fst (C w z : ℝ) :
    HasDerivAt (fun u ↦ riemannKernel C u z) (C * z * riemannKernelDeriv C w z) w := by
  have heq : (fun u ↦ riemannKernel C u z) =
      fun u ↦ (Complex.hypergeometric0F1 ((1 : ℝ) : ℂ) (((C * u * z : ℝ) : ℂ))).re := by
    ext u
    simpa using riemannKernel_eq_hypergeometric0F1 C u z
  rw [heq]
  have hlin : HasDerivAt (fun u ↦ C * u * z) (C * z) w := by
    simpa [mul_comm, mul_assoc] using ((hasDerivAt_id w).const_mul C).mul_const z
  have hcomp := (hasDerivAt_hypergeometric0F1_re one_add_nat_ne_zero_real (C * w * z)).comp w hlin
  refine hcomp.congr_deriv ?_
  rw [riemannKernelDeriv_def]
  norm_num
  ring

/-- Derivative of `riemannKernel` in the second spatial argument. -/
theorem hasDerivAt_riemannKernel_snd (C w z : ℝ) :
    HasDerivAt (fun v ↦ riemannKernel C w v) (C * w * riemannKernelDeriv C w z) z := by
  have heq : (fun v ↦ riemannKernel C w v) = fun v ↦ riemannKernel C v w :=
    funext fun v ↦ riemannKernel_symm C w v
  rw [heq]
  have hd := hasDerivAt_riemannKernel_fst C z w
  refine hd.congr_deriv ?_
  rw [riemannKernelDeriv_symm]

private lemma hypergeometric0F1_one_re_ode (x : ℝ) :
    x * (2⁻¹ * (Complex.hypergeometric0F1 ((3 : ℝ) : ℂ) (x : ℂ)).re) +
      (Complex.hypergeometric0F1 ((2 : ℝ) : ℂ) (x : ℂ)).re =
      (Complex.hypergeometric0F1 ((1 : ℝ) : ℂ) (x : ℂ)).re := by
  have hode := Complex.hypergeometric0F1_ode one_add_nat_ne_zero_complex (x : ℂ)
  have hd1 : deriv (Complex.hypergeometric0F1 1) = Complex.hypergeometric0F1 2 := by
    ext z
    rw [Complex.deriv_hypergeometric0F1 one_add_nat_ne_zero_complex z]
    norm_num
  have hd2 : deriv (deriv (Complex.hypergeometric0F1 1)) (x : ℂ) =
      (2 : ℂ)⁻¹ * Complex.hypergeometric0F1 3 (x : ℂ) := by
    rw [hd1, Complex.deriv_hypergeometric0F1 two_add_nat_ne_zero_complex (x : ℂ)]
    norm_num
  rw [hd2, congr_fun hd1 (x : ℂ), one_mul] at hode
  have hre := congr_arg Complex.re hode
  simp only [Complex.sub_re, Complex.add_re, Complex.zero_re] at hre
  have h1 : ((x : ℂ) * ((2 : ℂ)⁻¹ * Complex.hypergeometric0F1 3 (x : ℂ))).re =
      x * (2⁻¹ * (Complex.hypergeometric0F1 ((3 : ℝ) : ℂ) (x : ℂ)).re) := by
    rw [Complex.re_ofReal_mul, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
    norm_num
  rw [h1] at hre
  norm_num at hre ⊢
  linarith

/-- Mixed derivative identity: $\partial_z (C z \, R_1(w, z)) = C \, R(w, z)$. -/
theorem hasDerivAt_riemannKernel_mixed (C w z : ℝ) :
    HasDerivAt (fun v ↦ C * v * riemannKernelDeriv C w v) (C * riemannKernel C w z) z := by
  have heq : (fun v ↦ riemannKernelDeriv C w v) =
      fun v ↦ (Complex.hypergeometric0F1 ((2 : ℝ) : ℂ) (((C * w * v : ℝ) : ℂ))).re := by
    ext v
    simp [riemannKernelDeriv_def]
  have hlin : HasDerivAt (fun v ↦ C * w * v) (C * w) z := by
    simpa using (hasDerivAt_id z).const_mul (C * w)
  have hRd : HasDerivAt (fun v ↦ riemannKernelDeriv C w v)
      ((2⁻¹ * (Complex.hypergeometric0F1 ((3 : ℝ) : ℂ) (((C * w * z : ℝ) : ℂ))).re) * (C * w))
      z := by
    rw [heq]
    have hcomp :=
      (hasDerivAt_hypergeometric0F1_re two_add_nat_ne_zero_real (C * w * z)).comp z hlin
    refine hcomp.congr_deriv ?_
    norm_num
  have hCv : HasDerivAt (fun v ↦ C * v) C z := by
    simpa using (hasDerivAt_id z).const_mul C
  refine (hCv.mul hRd).congr_deriv ?_
  rw [riemannKernel_eq_hypergeometric0F1, riemannKernelDeriv_def]
  have hode := hypergeometric0F1_one_re_ode (C * w * z)
  norm_num at hode ⊢
  linear_combination C * hode

end Papers.arxiv_2502_08470
