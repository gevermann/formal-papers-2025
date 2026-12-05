module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Linear
   Superposition of Quadratic Functions in a Fifth Order KdV-Type Equation", arXiv:2512.12173
   (v1), https://arxiv.org/abs/2512.12173v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12173.Defs
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Quadratic Basis Functions and Higher-Order Derivatives for Elliptic and Hyperbolic Triples

Unified differential and algebraic calculus for triples $(s, c, d)$ satisfying
$s' = c d$, $c' = -s d$, $d' = -m s c$, $s^2 + c^2 = 1$, and $d^2 = 1 - m s^2$.
This covers both the Jacobi elliptic triple $(\mathrm{sn}(\cdot, k), \mathrm{cn}(\cdot, k),
\mathrm{dn}(\cdot, k))$ with parameter $m = k^2$ and the hyperbolic triple
$(\tanh, \mathrm{sech}, \mathrm{sech})$ with parameter $m = 1$.

## Main declarations

- `Papers.arxiv_2512_12173.IsEllipticTriple`: differential and algebraic system satisfied
  by elliptic and hyperbolic function triples.
- `Papers.arxiv_2512_12173.isEllipticTriple_jacobi`: instantiation on
  `TauCeti.Real.jacobiSn`, `jacobiCn`, `jacobiDn` for $k^2 < 1$ with $m = k^2$.
- `Papers.arxiv_2512_12173.isEllipticTriple_hyperbolic`: instantiation on
  `Real.tanh` and `(Real.cosh ·)⁻¹` with $m = 1$.
- `Papers.arxiv_2512_12173.quadDD`, `Papers.arxiv_2512_12173.quadCD`,
  `Papers.arxiv_2512_12173.quadSD`, `Papers.arxiv_2512_12173.quadSC`: the four quadratic
  basis functions $d^2$, $c d$, $s d$, and $s c$.
- `Papers.arxiv_2512_12173.quadCombination`: complex linear combinations of the four
  quadratic basis functions, together with 1st, 3rd, and 5th derivative formulas.

## Source correspondence

- `quadsup3.tex`, Sections 2–4 (differentiation of
  $\mathrm{dn}^2$, $\mathrm{cn}\,\mathrm{dn}$, $\mathrm{sn}\,\mathrm{dn}$,
  $\mathrm{sn}\,\mathrm{cn}$, $\mathrm{sech}^2$, and $\mathrm{sech}\,\tanh$).
-/

public section

namespace Papers.arxiv_2512_12173

/-- A triple of real functions $(s, c, d)$ with parameter $m \in \mathbb{R}$ satisfying the
first-order Jacobi elliptic differential system and fundamental Pythagorean identities. -/
@[expose] def IsEllipticTriple (m : ℝ) (s c d : ℝ → ℝ) : Prop :=
  (∀ y, deriv s y = c y * d y) ∧
    (∀ y, deriv c y = -s y * d y) ∧
    (∀ y, deriv d y = -m * s y * c y) ∧
    (∀ y, DifferentiableAt ℝ s y) ∧
    (∀ y, DifferentiableAt ℝ c y) ∧
    (∀ y, DifferentiableAt ℝ d y) ∧
    (∀ y, s y ^ 2 + c y ^ 2 = 1) ∧
    (∀ y, d y ^ 2 = 1 - m * s y ^ 2)

namespace IsEllipticTriple

lemma deriv_s {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) (y : ℝ) :
    deriv s y = c y * d y := h.1 y

lemma deriv_c {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) (y : ℝ) :
    deriv c y = -s y * d y := h.2.1 y

lemma deriv_d {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) (y : ℝ) :
    deriv d y = -m * s y * c y := h.2.2.1 y

lemma differentiable_s {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) :
    Differentiable ℝ s := h.2.2.2.1

lemma differentiable_c {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) :
    Differentiable ℝ c := h.2.2.2.2.1

lemma differentiable_d {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) :
    Differentiable ℝ d := h.2.2.2.2.2.1

lemma s_sq_add_c_sq {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) (y : ℝ) :
    s y ^ 2 + c y ^ 2 = 1 := h.2.2.2.2.2.2.1 y

lemma d_sq {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) (y : ℝ) :
    d y ^ 2 = 1 - m * s y ^ 2 := h.2.2.2.2.2.2.2 y

lemma c_sq {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) (y : ℝ) :
    c y ^ 2 = 1 - s y ^ 2 := by
  linarith [h.s_sq_add_c_sq y]

lemma hasDerivAt_s {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) (y : ℝ) :
    HasDerivAt s (c y * d y) y := by
  rw [← h.deriv_s y]
  exact (h.differentiable_s y).hasDerivAt

lemma hasDerivAt_c {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) (y : ℝ) :
    HasDerivAt c (-s y * d y) y := by
  rw [← h.deriv_c y]
  exact (h.differentiable_c y).hasDerivAt

lemma hasDerivAt_d {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) (y : ℝ) :
    HasDerivAt d (-m * s y * c y) y := by
  rw [← h.deriv_d y]
  exact (h.differentiable_d y).hasDerivAt

lemma contDiff_nat {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) (n : ℕ) :
    ContDiff ℝ n s ∧ ContDiff ℝ n c ∧ ContDiff ℝ n d := by
  induction n with
  | zero =>
    exact ⟨contDiff_zero.mpr h.differentiable_s.continuous,
      contDiff_zero.mpr h.differentiable_c.continuous,
      contDiff_zero.mpr h.differentiable_d.continuous⟩
  | succ n ih =>
    rcases ih with ⟨hs, hc, hd⟩
    have hds : ContDiff ℝ (n : WithTop ℕ∞) (deriv s) := by
      have hfn : deriv s = fun y ↦ c y * d y := funext h.deriv_s
      rw [hfn]
      exact hc.mul hd
    have hdc : ContDiff ℝ (n : WithTop ℕ∞) (deriv c) := by
      have hfn : deriv c = fun y ↦ -s y * d y := funext h.deriv_c
      rw [hfn]
      exact hs.neg.mul hd
    have hdd : ContDiff ℝ (n : WithTop ℕ∞) (deriv d) := by
      have hfn : deriv d = fun y ↦ -m * s y * c y := funext h.deriv_d
      rw [hfn]
      exact (contDiff_const.mul hs).mul hc
    refine ⟨?_, ?_, ?_⟩
    · have h1 := contDiff_succ_iff_deriv.mpr ⟨h.differentiable_s, by simp, hds⟩
      exact_mod_cast h1
    · have h1 := contDiff_succ_iff_deriv.mpr ⟨h.differentiable_c, by simp, hdc⟩
      exact_mod_cast h1
    · have h1 := contDiff_succ_iff_deriv.mpr ⟨h.differentiable_d, by simp, hdd⟩
      exact_mod_cast h1

lemma contDiff_five_s {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) :
    ContDiff ℝ 5 s := (h.contDiff_nat 5).1

lemma contDiff_five_c {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) :
    ContDiff ℝ 5 c := (h.contDiff_nat 5).2.1

lemma contDiff_five_d {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) :
    ContDiff ℝ 5 d := (h.contDiff_nat 5).2.2

end IsEllipticTriple

/-- The Jacobi elliptic triple $(\mathrm{sn}(\cdot, k), \mathrm{cn}(\cdot, k),
\mathrm{dn}(\cdot, k))$ satisfies `IsEllipticTriple` with parameter $m = k^2$ when $k^2 < 1$. -/
theorem isEllipticTriple_jacobi {k : ℝ} (hk : k ^ 2 < 1) :
    IsEllipticTriple (k ^ 2)
      (TauCeti.Real.jacobiSn k) (TauCeti.Real.jacobiCn k) (TauCeti.Real.jacobiDn k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y; exact (TauCeti.Real.hasDerivAt_jacobiSn hk y).deriv
  · intro y; exact (TauCeti.Real.hasDerivAt_jacobiCn hk y).deriv
  · intro y; exact (TauCeti.Real.hasDerivAt_jacobiDn hk y).deriv
  · intro y; exact (TauCeti.Real.hasDerivAt_jacobiSn hk y).differentiableAt
  · intro y; exact (TauCeti.Real.hasDerivAt_jacobiCn hk y).differentiableAt
  · intro y; exact (TauCeti.Real.hasDerivAt_jacobiDn hk y).differentiableAt
  · intro y; exact TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k y
  · intro y; exact TauCeti.Real.jacobiDn_sq hk.le y

/-- The hyperbolic triple $(\tanh, \mathrm{sech}, \mathrm{sech})$ satisfies `IsEllipticTriple`
with parameter $m = 1$. -/
theorem isEllipticTriple_hyperbolic :
    IsEllipticTriple 1 Real.tanh (fun y ↦ (Real.cosh y)⁻¹) (fun y ↦ (Real.cosh y)⁻¹) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    rw [(Real.hasDerivAt_tanh y).deriv, one_div, sq, mul_inv]
  · intro y
    exact (Real.hasDerivAt_inv_cosh y).deriv
  · intro y
    rw [(Real.hasDerivAt_inv_cosh y).deriv]
    ring
  · intro y; exact (Real.hasDerivAt_tanh y).differentiableAt
  · intro y; exact (Real.hasDerivAt_inv_cosh y).differentiableAt
  · intro y; exact (Real.hasDerivAt_inv_cosh y).differentiableAt
  · intro y
    have h1 := Real.one_sub_tanh_sq y
    rw [one_div, ← inv_pow] at h1
    dsimp only
    linarith
  · intro y
    have h1 := Real.one_sub_tanh_sq y
    rw [one_div, ← inv_pow] at h1
    dsimp only
    linarith

/-- First quadratic basis function $\phi_1(y) = d(y)^2 \in \mathbb{C}$. -/
@[expose] def quadDD (_s _c d : ℝ → ℝ) (y : ℝ) : ℂ :=
  ((d y ^ 2 : ℝ) : ℂ)

/-- Second quadratic basis function $\phi_2(y) = c(y) d(y) \in \mathbb{C}$. -/
@[expose] def quadCD (_s c d : ℝ → ℝ) (y : ℝ) : ℂ :=
  ((c y * d y : ℝ) : ℂ)

/-- Third quadratic basis function $\phi_3(y) = s(y) d(y) \in \mathbb{C}$. -/
@[expose] def quadSD (s _c d : ℝ → ℝ) (y : ℝ) : ℂ :=
  ((s y * d y : ℝ) : ℂ)

/-- Fourth quadratic basis function $\phi_4(y) = s(y) c(y) \in \mathbb{C}$. -/
@[expose] def quadSC (s c _d : ℝ → ℝ) (y : ℝ) : ℂ :=
  ((s y * c y : ℝ) : ℂ)

@[simp] lemma quadDD_apply (s c d : ℝ → ℝ) (y : ℝ) : quadDD s c d y = ((d y ^ 2 : ℝ) : ℂ) := rfl
@[simp] lemma quadCD_apply (s c d : ℝ → ℝ) (y : ℝ) : quadCD s c d y = ((c y * d y : ℝ) : ℂ) := rfl
@[simp] lemma quadSD_apply (s c d : ℝ → ℝ) (y : ℝ) : quadSD s c d y = ((s y * d y : ℝ) : ℂ) := rfl
@[simp] lemma quadSC_apply (s c d : ℝ → ℝ) (y : ℝ) : quadSC s c d y = ((s y * c y : ℝ) : ℂ) := rfl

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' : ℝ} {y : ℝ} (hf : HasDerivAt f f' y) :
    HasDerivAt (fun x ↦ (f x : ℂ)) (f' : ℂ) y :=
  hf.ofReal_comp

private lemma hasDerivAt_ofReal_eq {f g : ℝ → ℝ} {f' g' : ℝ} {y : ℝ}
    (hf : HasDerivAt f f' y) (hfg : ∀ x, f x = g x) (heq : f' = g') :
    deriv (fun x ↦ (g x : ℂ)) y = (g' : ℂ) := by
  have h1 : (fun x ↦ (g x : ℂ)) = fun x ↦ (f x : ℂ) := funext fun x ↦ by rw [hfg x]
  rw [h1, (hasDerivAt_ofReal_comp hf).deriv, heq]

lemma contDiff_quadDD {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) :
    ContDiff ℝ 5 (quadDD s c d) :=
  Complex.ofRealCLM.contDiff.comp (h.contDiff_five_d.pow 2)

lemma contDiff_quadCD {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) :
    ContDiff ℝ 5 (quadCD s c d) :=
  Complex.ofRealCLM.contDiff.comp (h.contDiff_five_c.mul h.contDiff_five_d)

lemma contDiff_quadSD {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) :
    ContDiff ℝ 5 (quadSD s c d) :=
  Complex.ofRealCLM.contDiff.comp (h.contDiff_five_s.mul h.contDiff_five_d)

lemma contDiff_quadSC {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d) :
    ContDiff ℝ 5 (quadSC s c d) :=
  Complex.ofRealCLM.contDiff.comp (h.contDiff_five_s.mul h.contDiff_five_c)

section Derivatives

variable {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d)
include h

private lemma hasDerivAt_s_pow (n : ℕ) (y : ℝ) :
    HasDerivAt (fun x ↦ s x ^ (n + 1)) ((n + 1 : ℝ) * s y ^ n * c y * d y) y := by
  have h1 : HasDerivAt (fun x ↦ s x ^ (n + 1))
      ((((n + 1 : ℕ) : ℝ) * s y ^ n) * (c y * d y)) y :=
    HasDerivAt.pow (h.hasDerivAt_s y) (n + 1)
  convert h1 using 1
  push_cast
  ring

private lemma hasDerivAt_cds_pow (n : ℕ) (y : ℝ) :
    HasDerivAt (fun x ↦ c x * d x * s x ^ n)
      ((n : ℝ) * s y ^ (n - 1) * (1 - s y ^ 2) * (1 - m * s y ^ 2) -
        s y ^ (n + 1) * (1 - m * s y ^ 2) - m * s y ^ (n + 1) * (1 - s y ^ 2)) y := by
  have h1 : HasDerivAt (fun x ↦ c x * d x * s x ^ n)
      ((-s y * d y * d y + c y * (-m * s y * c y)) * s y ^ n +
        c y * d y * ((n : ℝ) * s y ^ (n - 1) * (c y * d y))) y :=
    ((h.hasDerivAt_c y).mul (h.hasDerivAt_d y)).mul
      (HasDerivAt.pow (h.hasDerivAt_s y) n)
  convert h1 using 1
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, pow_zero, mul_one]
    have hc2 := h.c_sq y
    have hd2 := h.d_sq y
    rw [← hd2, ← hc2]
    ring
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
    have hc2 := h.c_sq y
    have hd2 := h.d_sq y
    have hstep :
        (-s y * d y * d y + c y * (-m * s y * c y)) * s y ^ (n + 1) +
            c y * d y * (((n : ℝ) + 1) * s y ^ n * (c y * d y)) =
          ((n : ℝ) + 1) * s y ^ n * c y ^ 2 * d y ^ 2 -
            s y ^ (n + 2) * d y ^ 2 - m * s y ^ (n + 2) * c y ^ 2 := by ring
    rw [hstep, hc2, hd2]

private lemma hasDerivAt_cs_pow (n : ℕ) (y : ℝ) :
    HasDerivAt (fun x ↦ c x * s x ^ n)
      (d y * ((n : ℝ) * s y ^ (n - 1) * (1 - s y ^ 2) - s y ^ (n + 1))) y := by
  have h1 : HasDerivAt (fun x ↦ c x * s x ^ n)
      ((-s y * d y) * s y ^ n + c y * ((n : ℝ) * s y ^ (n - 1) * (c y * d y))) y :=
    (h.hasDerivAt_c y).mul (HasDerivAt.pow (h.hasDerivAt_s y) n)
  convert h1 using 1
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, pow_zero, mul_one]
    ring
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
    have hc2 := h.c_sq y
    have hstep :
        -s y * d y * s y ^ (n + 1) + c y * (((n : ℝ) + 1) * s y ^ n * (c y * d y)) =
          d y * (((n : ℝ) + 1) * s y ^ n * c y ^ 2 - s y ^ (n + 2)) := by ring
    rw [hstep, hc2]

private lemma hasDerivAt_ds_pow (n : ℕ) (y : ℝ) :
    HasDerivAt (fun x ↦ d x * s x ^ n)
      (c y * ((n : ℝ) * s y ^ (n - 1) * (1 - m * s y ^ 2) - m * s y ^ (n + 1))) y := by
  have h1 : HasDerivAt (fun x ↦ d x * s x ^ n)
      ((-m * s y * c y) * s y ^ n + d y * ((n : ℝ) * s y ^ (n - 1) * (c y * d y))) y :=
    (h.hasDerivAt_d y).mul (HasDerivAt.pow (h.hasDerivAt_s y) n)
  convert h1 using 1
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, pow_zero, mul_one]
    ring
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
    have hd2 := h.d_sq y
    have hstep :
        -m * s y * c y * s y ^ (n + 1) + d y * (((n : ℝ) + 1) * s y ^ n * (c y * d y)) =
          c y * (((n : ℝ) + 1) * s y ^ n * d y ^ 2 - m * s y ^ (n + 2)) := by ring
    rw [hstep, hd2]

/-- First, third, and fifth derivatives of $\phi_1(y) = d(y)^2$. -/
theorem iteratedDeriv_quadDD (y : ℝ) :
    iteratedDeriv 1 (quadDD s c d) y =
      ((-2 * m * c y * d y * s y : ℝ) : ℂ) ∧
    iteratedDeriv 3 (quadDD s c d) y =
      (((-24 * m ^ 2 * c y * d y * s y ^ 3 +
        8 * m * (m + 1) * c y * d y * s y) : ℝ) : ℂ) ∧
    iteratedDeriv 5 (quadDD s c d) y =
      (((-720 * m ^ 3 * c y * d y * s y ^ 5 +
        480 * m ^ 2 * (m + 1) * c y * d y * s y ^ 3 -
        16 * m * (2 * m ^ 2 + 13 * m + 2) * c y * d y * s y) : ℝ) : ℂ) := by
  have hd1 : ∀ x, deriv (quadDD s c d) x = ((-2 * m * c x * d x * s x : ℝ) : ℂ) := by
    intro x
    refine hasDerivAt_ofReal_eq (HasDerivAt.pow (h.hasDerivAt_d x) 2) (fun _ ↦ rfl) ?_
    push_cast
    ring
  have hd2 : ∀ x, deriv (deriv (quadDD s c d)) x =
      (((-6 * m ^ 2 * s x ^ 4 + 4 * m * (m + 1) * s x ^ 2 - 2 * m) : ℝ) : ℂ) := by
    intro x
    rw [funext hd1]
    refine hasDerivAt_ofReal_eq ((hasDerivAt_cds_pow h 1 x).const_mul (-2 * m))
      (fun z ↦ by ring) ?_
    simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
    ring
  have hd3 : ∀ x, deriv (deriv (deriv (quadDD s c d))) x =
      (((-24 * m ^ 2 * c x * d x * s x ^ 3 +
        8 * m * (m + 1) * c x * d x * s x) : ℝ) : ℂ) := by
    intro x
    rw [funext hd2]
    have h4 := (hasDerivAt_s_pow h 3 x).const_mul (-6 * m ^ 2)
    have h2 := (hasDerivAt_s_pow h 1 x).const_mul (4 * m * (m + 1))
    refine hasDerivAt_ofReal_eq ((h4.add h2).sub (hasDerivAt_const x (2 * m)))
      (fun z ↦ by simp only [Pi.add_apply, Pi.sub_apply]) ?_
    ring
  have hd4 : ∀ x, deriv (deriv (deriv (deriv (quadDD s c d)))) x =
      (((-120 * m ^ 3 * s x ^ 6 + 120 * m ^ 2 * (m + 1) * s x ^ 4 -
        8 * m * (2 * m ^ 2 + 13 * m + 2) * s x ^ 2 + 8 * m * (m + 1)) : ℝ) : ℂ) := by
    intro x
    rw [funext hd3]
    have h3 := (hasDerivAt_cds_pow h 3 x).const_mul (-24 * m ^ 2)
    have h1' := (hasDerivAt_cds_pow h 1 x).const_mul (8 * m * (m + 1))
    refine hasDerivAt_ofReal_eq (h3.add h1') (fun z ↦ by simp only [Pi.add_apply]; ring) ?_
    norm_num
    ring
  have hd5 : ∀ x, deriv (deriv (deriv (deriv (deriv (quadDD s c d))))) x =
      (((-720 * m ^ 3 * c x * d x * s x ^ 5 +
        480 * m ^ 2 * (m + 1) * c x * d x * s x ^ 3 -
        16 * m * (2 * m ^ 2 + 13 * m + 2) * c x * d x * s x) : ℝ) : ℂ) := by
    intro x
    rw [funext hd4]
    have h6 := (hasDerivAt_s_pow h 5 x).const_mul (-120 * m ^ 3)
    have h4 := (hasDerivAt_s_pow h 3 x).const_mul (120 * m ^ 2 * (m + 1))
    have h2 := (hasDerivAt_s_pow h 1 x).const_mul (-8 * m * (2 * m ^ 2 + 13 * m + 2))
    refine hasDerivAt_ofReal_eq (((h6.add h4).add h2).add (hasDerivAt_const x (8 * m * (m + 1))))
      (fun z ↦ by simp only [Pi.add_apply]; ring) ?_
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [iteratedDeriv_one]; exact hd1 y
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]; exact hd3 y
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one]
    exact hd5 y

/-- First, third, and fifth derivatives of $\phi_2(y) = c(y) d(y)$. -/
theorem iteratedDeriv_quadCD (y : ℝ) :
    iteratedDeriv 1 (quadCD s c d) y =
      (((2 * m * s y ^ 3 - (m + 1) * s y) : ℝ) : ℂ) ∧
    iteratedDeriv 3 (quadCD s c d) y =
      (((24 * m ^ 2 * s y ^ 5 - 20 * m * (m + 1) * s y ^ 3 +
        (m ^ 2 + 14 * m + 1) * s y) : ℝ) : ℂ) ∧
    iteratedDeriv 5 (quadCD s c d) y =
      (((720 * m ^ 3 * s y ^ 7 - 840 * m ^ 2 * (m + 1) * s y ^ 5 +
        2 * m * (91 * m ^ 2 + 434 * m + 91) * s y ^ 3 -
        (m ^ 3 + 135 * m ^ 2 + 135 * m + 1) * s y) : ℝ) : ℂ) := by
  have hd1 : ∀ x, deriv (quadCD s c d) x =
      (((2 * m * s x ^ 3 - (m + 1) * s x) : ℝ) : ℂ) := by
    intro x
    refine hasDerivAt_ofReal_eq (hasDerivAt_cds_pow h 0 x) (fun z ↦ by simp) ?_
    simp only [Nat.cast_zero, zero_mul]
    ring
  have hd2 : ∀ x, deriv (deriv (quadCD s c d)) x =
      (((6 * m * c x * d x * s x ^ 2 - (m + 1) * c x * d x) : ℝ) : ℂ) := by
    intro x
    rw [funext hd1]
    have h3 := (hasDerivAt_s_pow h 2 x).const_mul (2 * m)
    have h1 := (h.hasDerivAt_s x).const_mul (m + 1)
    refine hasDerivAt_ofReal_eq (h3.sub h1) (fun z ↦ by simp only [Pi.sub_apply]) ?_
    ring
  have hd3 : ∀ x, deriv (deriv (deriv (quadCD s c d))) x =
      (((24 * m ^ 2 * s x ^ 5 - 20 * m * (m + 1) * s x ^ 3 +
        (m ^ 2 + 14 * m + 1) * s x) : ℝ) : ℂ) := by
    intro x
    rw [funext hd2]
    have h2 := (hasDerivAt_cds_pow h 2 x).const_mul (6 * m)
    have h0 := (hasDerivAt_cds_pow h 0 x).const_mul (m + 1)
    refine hasDerivAt_ofReal_eq (h2.sub h0) (fun z ↦ by simp; ring) ?_
    norm_num
    ring
  have hd4 : ∀ x, deriv (deriv (deriv (deriv (quadCD s c d)))) x =
      (((120 * m ^ 2 * c x * d x * s x ^ 4 - 60 * m * (m + 1) * c x * d x * s x ^ 2 +
        (m ^ 2 + 14 * m + 1) * c x * d x) : ℝ) : ℂ) := by
    intro x
    rw [funext hd3]
    have h5 := (hasDerivAt_s_pow h 4 x).const_mul (24 * m ^ 2)
    have h3 := (hasDerivAt_s_pow h 2 x).const_mul (-20 * m * (m + 1))
    have h1 := (h.hasDerivAt_s x).const_mul (m ^ 2 + 14 * m + 1)
    refine hasDerivAt_ofReal_eq ((h5.add h3).add h1) (fun z ↦ by simp only [Pi.add_apply]; ring) ?_
    ring
  have hd5 : ∀ x, deriv (deriv (deriv (deriv (deriv (quadCD s c d))))) x =
      (((720 * m ^ 3 * s x ^ 7 - 840 * m ^ 2 * (m + 1) * s x ^ 5 +
        2 * m * (91 * m ^ 2 + 434 * m + 91) * s x ^ 3 -
        (m ^ 3 + 135 * m ^ 2 + 135 * m + 1) * s x) : ℝ) : ℂ) := by
    intro x
    rw [funext hd4]
    have h4 := (hasDerivAt_cds_pow h 4 x).const_mul (120 * m ^ 2)
    have h2 := (hasDerivAt_cds_pow h 2 x).const_mul (-60 * m * (m + 1))
    have h0 := (hasDerivAt_cds_pow h 0 x).const_mul (m ^ 2 + 14 * m + 1)
    refine hasDerivAt_ofReal_eq ((h4.add h2).add h0) (fun z ↦ by simp; ring) ?_
    norm_num
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [iteratedDeriv_one]; exact hd1 y
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]; exact hd3 y
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one]
    exact hd5 y

/-- First, third, and fifth derivatives of $\phi_3(y) = s(y) d(y)$. -/
theorem iteratedDeriv_quadSD (y : ℝ) :
    iteratedDeriv 1 (quadSD s c d) y =
      (((-2 * m * c y * s y ^ 2 + c y) : ℝ) : ℂ) ∧
    iteratedDeriv 3 (quadSD s c d) y =
      (((-24 * m ^ 2 * c y * s y ^ 4 + 4 * m * (2 * m + 5) * c y * s y ^ 2 -
        (4 * m + 1) * c y) : ℝ) : ℂ) ∧
    iteratedDeriv 5 (quadSD s c d) y =
      (((-720 * m ^ 3 * c y * s y ^ 6 + 120 * m ^ 2 * (4 * m + 7) * c y * s y ^ 4 -
        2 * m * (16 * m ^ 2 + 224 * m + 91) * c y * s y ^ 2 +
        (16 * m ^ 2 + 44 * m + 1) * c y) : ℝ) : ℂ) := by
  have hd1 : ∀ x, deriv (quadSD s c d) x =
      (((-2 * m * c x * s x ^ 2 + c x) : ℝ) : ℂ) := by
    intro x
    refine hasDerivAt_ofReal_eq (hasDerivAt_ds_pow h 1 x) (fun z ↦ by simp; ring) ?_
    simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
    ring
  have hd2 : ∀ x, deriv (deriv (quadSD s c d)) x =
      (((6 * m * d x * s x ^ 3 - (4 * m + 1) * d x * s x) : ℝ) : ℂ) := by
    intro x
    rw [funext hd1]
    have h2 := (hasDerivAt_cs_pow h 2 x).const_mul (-2 * m)
    have h0 := hasDerivAt_cs_pow h 0 x
    refine hasDerivAt_ofReal_eq (h2.add h0) (fun z ↦ by simp; ring) ?_
    norm_num
    ring
  have hd3 : ∀ x, deriv (deriv (deriv (quadSD s c d))) x =
      (((-24 * m ^ 2 * c x * s x ^ 4 + 4 * m * (2 * m + 5) * c x * s x ^ 2 -
        (4 * m + 1) * c x) : ℝ) : ℂ) := by
    intro x
    rw [funext hd2]
    have h3 := (hasDerivAt_ds_pow h 3 x).const_mul (6 * m)
    have h1 := (hasDerivAt_ds_pow h 1 x).const_mul (4 * m + 1)
    refine hasDerivAt_ofReal_eq (h3.sub h1) (fun z ↦ by simp only [Pi.sub_apply]; ring) ?_
    norm_num
    ring
  have hd4 : ∀ x, deriv (deriv (deriv (deriv (quadSD s c d)))) x =
      (((120 * m ^ 2 * d x * s x ^ 5 - 60 * m * (2 * m + 1) * d x * s x ^ 3 +
        (16 * m ^ 2 + 44 * m + 1) * d x * s x) : ℝ) : ℂ) := by
    intro x
    rw [funext hd3]
    have h4 := (hasDerivAt_cs_pow h 4 x).const_mul (-24 * m ^ 2)
    have h2 := (hasDerivAt_cs_pow h 2 x).const_mul (4 * m * (2 * m + 5))
    have h0 := (hasDerivAt_cs_pow h 0 x).const_mul (4 * m + 1)
    refine hasDerivAt_ofReal_eq ((h4.add h2).sub h0) (fun z ↦ by simp; ring) ?_
    norm_num
    ring
  have hd5 : ∀ x, deriv (deriv (deriv (deriv (deriv (quadSD s c d))))) x =
      (((-720 * m ^ 3 * c x * s x ^ 6 + 120 * m ^ 2 * (4 * m + 7) * c x * s x ^ 4 -
        2 * m * (16 * m ^ 2 + 224 * m + 91) * c x * s x ^ 2 +
        (16 * m ^ 2 + 44 * m + 1) * c x) : ℝ) : ℂ) := by
    intro x
    rw [funext hd4]
    have h5 := (hasDerivAt_ds_pow h 5 x).const_mul (120 * m ^ 2)
    have h3 := (hasDerivAt_ds_pow h 3 x).const_mul (-60 * m * (2 * m + 1))
    have h1 := (hasDerivAt_ds_pow h 1 x).const_mul (16 * m ^ 2 + 44 * m + 1)
    refine hasDerivAt_ofReal_eq ((h5.add h3).add h1) (fun z ↦ by simp only [Pi.add_apply]; ring) ?_
    norm_num
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [iteratedDeriv_one]; exact hd1 y
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]; exact hd3 y
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one]
    exact hd5 y

/-- First, third, and fifth derivatives of $\phi_4(y) = s(y) c(y)$. -/
theorem iteratedDeriv_quadSC (y : ℝ) :
    iteratedDeriv 1 (quadSC s c d) y =
      (((-2 * d y * s y ^ 2 + d y) : ℝ) : ℂ) ∧
    iteratedDeriv 3 (quadSC s c d) y =
      (((-24 * m * d y * s y ^ 4 + 4 * (5 * m + 2) * d y * s y ^ 2 -
        (m + 4) * d y) : ℝ) : ℂ) ∧
    iteratedDeriv 5 (quadSC s c d) y =
      (((-720 * m ^ 2 * d y * s y ^ 6 + 120 * m * (7 * m + 4) * d y * s y ^ 4 -
        2 * (91 * m ^ 2 + 224 * m + 16) * d y * s y ^ 2 +
        (m ^ 2 + 44 * m + 16) * d y) : ℝ) : ℂ) := by
  have hd1 : ∀ x, deriv (quadSC s c d) x =
      (((-2 * d x * s x ^ 2 + d x) : ℝ) : ℂ) := by
    intro x
    refine hasDerivAt_ofReal_eq (hasDerivAt_cs_pow h 1 x) (fun z ↦ by simp; ring) ?_
    simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
    ring
  have hd2 : ∀ x, deriv (deriv (quadSC s c d)) x =
      (((6 * m * c x * s x ^ 3 - (m + 4) * c x * s x) : ℝ) : ℂ) := by
    intro x
    rw [funext hd1]
    have h2 := (hasDerivAt_ds_pow h 2 x).const_mul (-2)
    have h0 := hasDerivAt_ds_pow h 0 x
    refine hasDerivAt_ofReal_eq (h2.add h0) (fun z ↦ by simp; ring) ?_
    norm_num
    ring
  have hd3 : ∀ x, deriv (deriv (deriv (quadSC s c d))) x =
      (((-24 * m * d x * s x ^ 4 + 4 * (5 * m + 2) * d x * s x ^ 2 -
        (m + 4) * d x) : ℝ) : ℂ) := by
    intro x
    rw [funext hd2]
    have h3 := (hasDerivAt_cs_pow h 3 x).const_mul (6 * m)
    have h1 := (hasDerivAt_cs_pow h 1 x).const_mul (m + 4)
    refine hasDerivAt_ofReal_eq (h3.sub h1) (fun z ↦ by simp only [Pi.sub_apply]; ring) ?_
    norm_num
    ring
  have hd4 : ∀ x, deriv (deriv (deriv (deriv (quadSC s c d)))) x =
      (((120 * m ^ 2 * c x * s x ^ 5 - 60 * m * (m + 2) * c x * s x ^ 3 +
        (m ^ 2 + 44 * m + 16) * c x * s x) : ℝ) : ℂ) := by
    intro x
    rw [funext hd3]
    have h4 := (hasDerivAt_ds_pow h 4 x).const_mul (-24 * m)
    have h2 := (hasDerivAt_ds_pow h 2 x).const_mul (4 * (5 * m + 2))
    have h0 := (hasDerivAt_ds_pow h 0 x).const_mul (m + 4)
    refine hasDerivAt_ofReal_eq ((h4.add h2).sub h0) (fun z ↦ by simp; ring) ?_
    norm_num
    ring
  have hd5 : ∀ x, deriv (deriv (deriv (deriv (deriv (quadSC s c d))))) x =
      (((-720 * m ^ 2 * d x * s x ^ 6 + 120 * m * (7 * m + 4) * d x * s x ^ 4 -
        2 * (91 * m ^ 2 + 224 * m + 16) * d x * s x ^ 2 +
        (m ^ 2 + 44 * m + 16) * d x) : ℝ) : ℂ) := by
    intro x
    rw [funext hd4]
    have h5 := (hasDerivAt_cs_pow h 5 x).const_mul (120 * m ^ 2)
    have h3 := (hasDerivAt_cs_pow h 3 x).const_mul (-60 * m * (m + 2))
    have h1 := (hasDerivAt_cs_pow h 1 x).const_mul (m ^ 2 + 44 * m + 16)
    refine hasDerivAt_ofReal_eq ((h5.add h3).add h1) (fun z ↦ by simp only [Pi.add_apply]; ring) ?_
    norm_num
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [iteratedDeriv_one]; exact hd1 y
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]; exact hd3 y
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one]
    exact hd5 y

end Derivatives

/-- General complex linear combination $a_1 d^2 + a_2 c d + a_3 s d + a_4 s c$ of the four
quadratic basis functions. -/
@[expose] def quadCombination (a₁ a₂ a₃ a₄ : ℂ) (s c d : ℝ → ℝ) (y : ℝ) : ℂ :=
  a₁ * quadDD s c d y + a₂ * quadCD s c d y + a₃ * quadSD s c d y + a₄ * quadSC s c d y

@[simp]
lemma quadCombination_apply (a₁ a₂ a₃ a₄ : ℂ) (s c d : ℝ → ℝ) (y : ℝ) :
    quadCombination a₁ a₂ a₃ a₄ s c d y =
      a₁ * quadDD s c d y + a₂ * quadCD s c d y + a₃ * quadSD s c d y + a₄ * quadSC s c d y :=
  rfl

/-- Any complex linear combination of the four quadratic basis functions is $C^5$ smooth. -/
theorem contDiff_quadCombination {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d)
    (a₁ a₂ a₃ a₄ : ℂ) :
    ContDiff ℝ 5 (quadCombination a₁ a₂ a₃ a₄ s c d) :=
  (((contDiff_const.mul (contDiff_quadDD h)).add
    (contDiff_const.mul (contDiff_quadCD h))).add
    (contDiff_const.mul (contDiff_quadSD h))).add
    (contDiff_const.mul (contDiff_quadSC h))

/-- Linearity of `iteratedDeriv n` for `quadCombination` when $n \le 5$. -/
theorem iteratedDeriv_quadCombination {m : ℝ} {s c d : ℝ → ℝ} (h : IsEllipticTriple m s c d)
    (a₁ a₂ a₃ a₄ : ℂ) {n : ℕ} (hn : n ≤ 5) (y : ℝ) :
    iteratedDeriv n (quadCombination a₁ a₂ a₃ a₄ s c d) y =
      a₁ * iteratedDeriv n (quadDD s c d) y +
      a₂ * iteratedDeriv n (quadCD s c d) y +
      a₃ * iteratedDeriv n (quadSD s c d) y +
      a₄ * iteratedDeriv n (quadSC s c d) y := by
  have hle : (n : WithTop ℕ∞) ≤ 5 := mod_cast hn
  have h1 := (contDiff_quadDD h).of_le hle
  have h2 := (contDiff_quadCD h).of_le hle
  have h3 := (contDiff_quadSD h).of_le hle
  have h4 := (contDiff_quadSC h).of_le hle
  have hc1 : ContDiff ℝ n (fun _ : ℝ ↦ a₁) := contDiff_const
  have hc2 : ContDiff ℝ n (fun _ : ℝ ↦ a₂) := contDiff_const
  have hc3 : ContDiff ℝ n (fun _ : ℝ ↦ a₃) := contDiff_const
  have hc4 : ContDiff ℝ n (fun _ : ℝ ↦ a₄) := contDiff_const
  have h1a := (hc1.mul h1).contDiffAt (x := y)
  have h2a := (hc2.mul h2).contDiffAt (x := y)
  have h3a := (hc3.mul h3).contDiffAt (x := y)
  have h4a := (hc4.mul h4).contDiffAt (x := y)
  have h12a := h1a.add h2a
  have h123a := h12a.add h3a
  calc
    iteratedDeriv n (quadCombination a₁ a₂ a₃ a₄ s c d) y =
        iteratedDeriv n
          ((fun x ↦ a₁ * quadDD s c d x + a₂ * quadCD s c d x + a₃ * quadSD s c d x) +
            (fun x ↦ a₄ * quadSC s c d x)) y := rfl
    _ = iteratedDeriv n
          (fun x ↦ a₁ * quadDD s c d x + a₂ * quadCD s c d x + a₃ * quadSD s c d x) y +
        iteratedDeriv n (fun x ↦ a₄ * quadSC s c d x) y :=
      iteratedDeriv_add h123a h4a
    _ = iteratedDeriv n
          ((fun x ↦ a₁ * quadDD s c d x + a₂ * quadCD s c d x) +
            (fun x ↦ a₃ * quadSD s c d x)) y +
        iteratedDeriv n (fun x ↦ a₄ * quadSC s c d x) y := rfl
    _ = iteratedDeriv n (fun x ↦ a₁ * quadDD s c d x + a₂ * quadCD s c d x) y +
        iteratedDeriv n (fun x ↦ a₃ * quadSD s c d x) y +
        iteratedDeriv n (fun x ↦ a₄ * quadSC s c d x) y := by
      rw [iteratedDeriv_add h12a h3a]
    _ = iteratedDeriv n ((fun x ↦ a₁ * quadDD s c d x) + (fun x ↦ a₂ * quadCD s c d x)) y +
        iteratedDeriv n (fun x ↦ a₃ * quadSD s c d x) y +
        iteratedDeriv n (fun x ↦ a₄ * quadSC s c d x) y := rfl
    _ = iteratedDeriv n (fun x ↦ a₁ * quadDD s c d x) y +
        iteratedDeriv n (fun x ↦ a₂ * quadCD s c d x) y +
        iteratedDeriv n (fun x ↦ a₃ * quadSD s c d x) y +
        iteratedDeriv n (fun x ↦ a₄ * quadSC s c d x) y := by
      rw [iteratedDeriv_add h1a h2a]
    _ = a₁ * iteratedDeriv n (quadDD s c d) y +
        a₂ * iteratedDeriv n (quadCD s c d) y +
        a₃ * iteratedDeriv n (quadSD s c d) y +
        a₄ * iteratedDeriv n (quadSC s c d) y := by
      rw [iteratedDeriv_const_mul_field a₁ (quadDD s c d),
        iteratedDeriv_const_mul_field a₂ (quadCD s c d),
        iteratedDeriv_const_mul_field a₃ (quadSD s c d),
        iteratedDeriv_const_mul_field a₄ (quadSC s c d)]

/-- Expansion of `travellingWaveODEOperator` on any `quadCombination` in terms of the 1st,
3rd, and 5th derivatives of the four quadratic basis functions. -/
theorem travellingWaveODEOperator_quadCombination {m : ℝ} {s c d : ℝ → ℝ}
    (h : IsEllipticTriple m s c d) (α β γ : ℂ) (η v : ℝ) (a₁ a₂ a₃ a₄ : ℂ) (y : ℝ) :
    travellingWaveODEOperator α β γ η v (quadCombination a₁ a₂ a₃ a₄ s c d) y =
      -(v : ℂ) * (a₁ * iteratedDeriv 1 (quadDD s c d) y +
          a₂ * iteratedDeriv 1 (quadCD s c d) y +
          a₃ * iteratedDeriv 1 (quadSD s c d) y +
          a₄ * iteratedDeriv 1 (quadSC s c d) y) +
        α * (quadCombination a₁ a₂ a₃ a₄ s c d y) ^ 2 *
          (a₁ * iteratedDeriv 1 (quadDD s c d) y +
            a₂ * iteratedDeriv 1 (quadCD s c d) y +
            a₃ * iteratedDeriv 1 (quadSD s c d) y +
            a₄ * iteratedDeriv 1 (quadSC s c d) y) +
        β * ((η : ℂ) ^ 2) *
          (a₁ * iteratedDeriv 3 (quadDD s c d) y +
            a₂ * iteratedDeriv 3 (quadCD s c d) y +
            a₃ * iteratedDeriv 3 (quadSD s c d) y +
            a₄ * iteratedDeriv 3 (quadSC s c d) y) +
        γ * ((η : ℂ) ^ 4) *
          (a₁ * iteratedDeriv 5 (quadDD s c d) y +
            a₂ * iteratedDeriv 5 (quadCD s c d) y +
            a₃ * iteratedDeriv 5 (quadSD s c d) y +
            a₄ * iteratedDeriv 5 (quadSC s c d) y) := by
  rw [travellingWaveODEOperator_def,
    iteratedDeriv_quadCombination h _ _ _ _ (by decide : 1 ≤ 5) y,
    iteratedDeriv_quadCombination h _ _ _ _ (by decide : 3 ≤ 5) y,
    iteratedDeriv_quadCombination h _ _ _ _ (by decide : 5 ≤ 5) y]

end Papers.arxiv_2512_12173
