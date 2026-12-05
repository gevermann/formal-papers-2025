module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Bivariate
   $q$-Appell Polynomials", arXiv:2505.22500 (arXiv:2505.22500v1),
   https://arxiv.org/abs/2505.22500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2505_22500.Bivariate
public import TauCeti.RingTheory.PowerSeries.Log

/-!
# Complex Order Powers and Partial Jackson $q$-Derivatives of Bivariate $q$-Appell Polynomials

This module formalizes complex-order power series $(\mathcal{A}(t))^\alpha$, complex-order
convolution identities (Theorem 9 and Corollaries 1--2), and partial and iterated Jackson
$q$-derivatives (Theorems 6--7) of Section 2.1 of Ronald Orozco López, *Deformed Bivariate
$q$-Appell Polynomials* (`arXiv:2505.22500v1`):

1. **Formal Power Series Order Powers (`psUnitPow`, `psComplexPow`)**: fractional and arbitrary
   $\alpha$-powers of unit-constant-term series over $\mathbb{Q}$-algebras via
   `PowerSeries.exp` and `PowerSeries.logOf`, and principal-branch complex powers
   $(\mathcal{A}(t))^\alpha \in \mathbb{C}\llbracket t \rrbracket$ for arbitrary
   $\alpha \in \mathbb{C}$ and $\mathcal{A}(0) \ne 0$.
2. **Complex-Order $u$-Deformed $q$-Appell Polynomials**: `deformedQAppellOrder`, `qAppellOrder`,
   and `deformedBivariateQAppellOrder`, together with unconditional complex-order addition,
   doubling, and inverse convolution identities.
3. **Partial and Iterated Jackson $q$-Derivatives**: first and $k$-th partial Jackson
   $q$-derivatives of $\mathrm{P}_{n,q}^{(\alpha)}(x, y; u)$ with respect to $x$ and $y$.

## Main declarations

* `Papers.«arxiv-2505.22500».psUnitPow`, `Papers.«arxiv-2505.22500».psComplexPow`,
  `Papers.«arxiv-2505.22500».psComplexPow_add`, `Papers.«arxiv-2505.22500».psComplexPow_natCast`.
* `Papers.«arxiv-2505.22500».deformedQAppellOrder`,
  `Papers.«arxiv-2505.22500».deformedBivariateQAppellOrder`,
  `Papers.«arxiv-2505.22500».deformedBivariateQAppellOrder_add`,
  `Papers.«arxiv-2505.22500».deformedBivariateQAppellOrder_two_mul`,
  `Papers.«arxiv-2505.22500».deformedHomogPoly_eq_sum_order_neg`.
* `Papers.«arxiv-2505.22500».qDeriv_deformedBivariateQAppell_left`,
  `Papers.«arxiv-2505.22500».qDeriv_deformedBivariateQAppell_right`,
  `Papers.«arxiv-2505.22500».iterated_qDeriv_deformedBivariateQAppell_left`,
  `Papers.«arxiv-2505.22500».iterated_qDeriv_deformedBivariateQAppell_right`.

## Source correspondence

* `main.tex` (`arXiv:2505.22500v1`, Section 2.1):
  - Definitions 1--2 (complex order $\alpha \in \mathbb{C}$): `psComplexPow`,
    `deformedQAppellOrder`, `deformedBivariateQAppellOrder`, `qEGF_deformedQAppellOrder`,
    `qEGF_deformedBivariateQAppellOrder`.
  - Theorem 6 (`\label{theo_iden6}`), Theorem 7 (`\label{theo_iden7}`):
    `qDeriv_deformedBivariateQAppell_left`, `qDeriv_deformedBivariateQAppell_right`,
    `iterated_qDeriv_deformedBivariateQAppell_left`,
    `iterated_qDeriv_deformedBivariateQAppell_right`.
  - Theorem 9 (`\label{theo_iden9}`) & Corollaries 1--2: `deformedBivariateQAppellOrder_add`,
    `deformedBivariateQAppellOrder_two_mul`, `deformedHomogPoly_eq_sum_order_neg`.
-/

@[expose] public section

namespace Papers.arxiv_2505_22500

open Finset

/-! ### Formal power series powers $F^\alpha$ over $\mathbb{Q}$-algebras and $\mathbb{C}$ -/

section UnitPowers

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Exponential-logarithm power $F^\alpha = \exp(\alpha \log F) \in A\llbracket X \rrbracket$ for a
power series $F$ with unit constant coefficient $1$ over a $\mathbb{Q}$-algebra `A`. -/
noncomputable def psUnitPow (F : PowerSeries A) (α : A) : PowerSeries A :=
  (PowerSeries.exp A).subst (PowerSeries.C α * PowerSeries.logOf F)

/-- Unfolding formula for `psUnitPow`. -/
theorem psUnitPow_def (F : PowerSeries A) (α : A) :
    psUnitPow F α = (PowerSeries.exp A).subst (PowerSeries.C α * PowerSeries.logOf F) := rfl

private lemma subst_exp_add {u v : PowerSeries A}
    (hu : PowerSeries.constantCoeff u = 0) (hv : PowerSeries.constantCoeff v = 0) :
    (PowerSeries.exp A).subst u * (PowerSeries.exp A).subst v =
      (PowerSeries.exp A).subst (u + v) := by
  have hu1 : PowerSeries.constantCoeff ((PowerSeries.exp A).subst u) = 1 :=
    PowerSeries.constantCoeff_subst_exp hu
  have hv1 : PowerSeries.constantCoeff ((PowerSeries.exp A).subst v) = 1 :=
    PowerSeries.constantCoeff_subst_exp hv
  have huv0 : PowerSeries.constantCoeff (u + v) = 0 := by simp [hu, hv]
  have huv1 : PowerSeries.constantCoeff ((PowerSeries.exp A).subst (u + v)) = 1 :=
    PowerSeries.constantCoeff_subst_exp huv0
  have hmul1 : PowerSeries.constantCoeff
      ((PowerSeries.exp A).subst u * (PowerSeries.exp A).subst v) = 1 := by
    simp [hu1, hv1]
  rw [← PowerSeries.logOf_inj hmul1 huv1, PowerSeries.logOf_mul hu1 hv1,
    PowerSeries.logOf_subst_exp hu, PowerSeries.logOf_subst_exp hv,
    PowerSeries.logOf_subst_exp huv0]

/-- Constant coefficient of `psUnitPow F α` is $1$ when `constantCoeff F = 1`. -/
@[simp, grind =]
theorem constantCoeff_psUnitPow {F : PowerSeries A} (hF : PowerSeries.constantCoeff F = 1)
    (α : A) : PowerSeries.constantCoeff (psUnitPow F α) = 1 := by
  have h0 : PowerSeries.constantCoeff (PowerSeries.C α * PowerSeries.logOf F) = 0 := by
    simp [PowerSeries.constantCoeff_logOf hF]
  exact PowerSeries.constantCoeff_subst_exp h0

/-- Zeroth power `psUnitPow F 0 = 1`. -/
@[simp, grind =]
theorem psUnitPow_zero (F : PowerSeries A) : psUnitPow F 0 = 1 := by
  have h0 : PowerSeries.constantCoeff (0 : PowerSeries A) = 0 := by simp
  have h1 : PowerSeries.constantCoeff ((PowerSeries.exp A).subst (0 : PowerSeries A)) = 1 :=
    PowerSeries.constantCoeff_subst_exp h0
  rw [psUnitPow, map_zero, zero_mul, ← PowerSeries.logOf_inj h1 (by simp),
    PowerSeries.logOf_subst_exp h0, PowerSeries.logOf_one]

/-- First power `psUnitPow F 1 = F` when `constantCoeff F = 1`. -/
@[simp, grind =]
theorem psUnitPow_one {F : PowerSeries A} (hF : PowerSeries.constantCoeff F = 1) :
    psUnitPow F 1 = F := by
  have h0 : PowerSeries.constantCoeff (PowerSeries.logOf F) = 0 :=
    PowerSeries.constantCoeff_logOf hF
  have h1 : PowerSeries.constantCoeff ((PowerSeries.exp A).subst (PowerSeries.logOf F)) = 1 :=
    PowerSeries.constantCoeff_subst_exp h0
  rw [psUnitPow, map_one, one_mul, ← PowerSeries.logOf_inj h1 hF,
    PowerSeries.logOf_subst_exp h0]

/-- Addition of exponents `psUnitPow F (α + β) = psUnitPow F α * psUnitPow F β` when
`constantCoeff F = 1`. -/
theorem psUnitPow_add {F : PowerSeries A} (hF : PowerSeries.constantCoeff F = 1) (α β : A) :
    psUnitPow F (α + β) = psUnitPow F α * psUnitPow F β := by
  have h0 : PowerSeries.constantCoeff (PowerSeries.logOf F) = 0 :=
    PowerSeries.constantCoeff_logOf hF
  have ha0 : PowerSeries.constantCoeff (PowerSeries.C α * PowerSeries.logOf F) = 0 := by
    simp [h0]
  have hb0 : PowerSeries.constantCoeff (PowerSeries.C β * PowerSeries.logOf F) = 0 := by
    simp [h0]
  rw [psUnitPow, psUnitPow, psUnitPow, subst_exp_add ha0 hb0, map_add, add_mul]

/-- Natural-number exponent compatibility `psUnitPow F m = F ^ m` when `constantCoeff F = 1`. -/
theorem psUnitPow_natCast {F : PowerSeries A} (hF : PowerSeries.constantCoeff F = 1) (m : ℕ) :
    psUnitPow F (m : A) = F ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [psUnitPow_add hF, ih, psUnitPow_one hF, pow_succ]

end UnitPowers

section ComplexPowers

/-- Principal-branch complex power $(\mathcal{A}(t))^\alpha \in \mathbb{C}\llbracket t \rrbracket$
for $\alpha \in \mathbb{C}$ and $\mathcal{A} \in \mathbb{C}\llbracket t \rrbracket$ (using
`Complex.exp (α * Complex.log (constantCoeff A))` on the constant term and `psUnitPow` on the
normalized series). -/
noncomputable def psComplexPow (A : PowerSeries ℂ) (α : ℂ) : PowerSeries ℂ :=
  PowerSeries.C (Complex.exp (α * Complex.log (PowerSeries.constantCoeff A))) *
    psUnitPow (PowerSeries.C (PowerSeries.constantCoeff A)⁻¹ * A) α

/-- Unfolding formula for `psComplexPow`. -/
theorem psComplexPow_def (A : PowerSeries ℂ) (α : ℂ) :
    psComplexPow A α =
      PowerSeries.C (Complex.exp (α * Complex.log (PowerSeries.constantCoeff A))) *
        psUnitPow (PowerSeries.C (PowerSeries.constantCoeff A)⁻¹ * A) α := rfl

/-- Zeroth complex power `psComplexPow A 0 = 1`. -/
@[simp, grind =]
theorem psComplexPow_zero (A : PowerSeries ℂ) : psComplexPow A 0 = 1 := by
  simp [psComplexPow]

/-- First complex power `psComplexPow A 1 = A` when `constantCoeff A ≠ 0`. -/
@[simp, grind =]
theorem psComplexPow_one {A : PowerSeries ℂ} (hA : PowerSeries.constantCoeff A ≠ 0) :
    psComplexPow A 1 = A := by
  have hnorm :
      PowerSeries.constantCoeff (PowerSeries.C (PowerSeries.constantCoeff A)⁻¹ * A) = 1 := by
    simp [inv_mul_cancel₀ hA]
  rw [psComplexPow, one_mul, Complex.exp_log hA, psUnitPow_one hnorm, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ hA, map_one, one_mul]

/-- Constant coefficient of `psComplexPow A α` when `constantCoeff A ≠ 0`. -/
theorem constantCoeff_psComplexPow {A : PowerSeries ℂ} (hA : PowerSeries.constantCoeff A ≠ 0)
    (α : ℂ) :
    PowerSeries.constantCoeff (psComplexPow A α) =
      Complex.exp (α * Complex.log (PowerSeries.constantCoeff A)) := by
  have hnorm :
      PowerSeries.constantCoeff (PowerSeries.C (PowerSeries.constantCoeff A)⁻¹ * A) = 1 := by
    simp [inv_mul_cancel₀ hA]
  simp [psComplexPow, constantCoeff_psUnitPow hnorm]

/-- Nonvanishing constant coefficient of `psComplexPow A α` when `constantCoeff A ≠ 0`. -/
theorem constantCoeff_psComplexPow_ne_zero {A : PowerSeries ℂ}
    (hA : PowerSeries.constantCoeff A ≠ 0) (α : ℂ) :
    PowerSeries.constantCoeff (psComplexPow A α) ≠ 0 := by
  rw [constantCoeff_psComplexPow hA]
  exact Complex.exp_ne_zero _

/-- Addition of complex orders `psComplexPow A (α + β) = psComplexPow A α * psComplexPow A β`
when `constantCoeff A ≠ 0`. -/
theorem psComplexPow_add {A : PowerSeries ℂ} (hA : PowerSeries.constantCoeff A ≠ 0) (α β : ℂ) :
    psComplexPow A (α + β) = psComplexPow A α * psComplexPow A β := by
  have hnorm :
      PowerSeries.constantCoeff (PowerSeries.C (PowerSeries.constantCoeff A)⁻¹ * A) = 1 := by
    simp [inv_mul_cancel₀ hA]
  rw [psComplexPow, psComplexPow, psComplexPow, add_mul, Complex.exp_add, map_mul,
    psUnitPow_add hnorm]
  ring

/-- Iterated complex power `(A^α)^β = A^(α * β)` when `constantCoeff A = 1`. -/
theorem psComplexPow_mul_of_constantCoeff_eq_one {A : PowerSeries ℂ}
    (hA : PowerSeries.constantCoeff A = 1) (α β : ℂ) :
    psComplexPow (psComplexPow A α) β = psComplexPow A (α * β) := by
  have h1 : ∀ {F : PowerSeries ℂ}, PowerSeries.constantCoeff F = 1 → ∀ γ,
      psComplexPow F γ = psUnitPow F γ := fun {F} hF γ ↦ by
    rw [psComplexPow_def, hF]
    simp
  have hAα : PowerSeries.constantCoeff (psComplexPow A α) = 1 := by
    rw [constantCoeff_psComplexPow (by simp [hA]), hA, Complex.log_one, mul_zero, Complex.exp_zero]
  rw [h1 hAα, h1 hA, h1 hA, psUnitPow_def (psUnitPow A α) β, psUnitPow_def A (α * β)]
  have hlog : PowerSeries.logOf (psUnitPow A α) = PowerSeries.C α * PowerSeries.logOf A :=
    PowerSeries.logOf_subst_exp (by simp [PowerSeries.constantCoeff_logOf hA])
  rw [hlog, ← mul_assoc, ← map_mul, mul_comm β α]

/-- Natural-number complex powers agree with ring powers when `constantCoeff A ≠ 0`. -/
theorem psComplexPow_natCast {A : PowerSeries ℂ} (hA : PowerSeries.constantCoeff A ≠ 0) (m : ℕ) :
    psComplexPow A (m : ℂ) = A ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [psComplexPow_add hA, ih, psComplexPow_one hA, pow_succ]

/-- Reciprocal relation `psComplexPow A α * psComplexPow A (-α) = 1` when `constantCoeff A ≠ 0`. -/
theorem psComplexPow_mul_neg {A : PowerSeries ℂ} (hA : PowerSeries.constantCoeff A ≠ 0) (α : ℂ) :
    psComplexPow A α * psComplexPow A (-α) = 1 := by
  rw [← psComplexPow_add hA, add_neg_cancel, psComplexPow_zero]

end ComplexPowers

/-! ### Complex-order $u$-deformed $q$-Appell polynomials ($\alpha \in \mathbb{C}$) -/

section ComplexOrder

/-- Univariate $u$-deformed $q$-Appell polynomial
$\mathrm{P}_{n,q}^{(\alpha)}(X; u) \in \mathbb{C}[X]$ of arbitrary complex order
$\alpha \in \mathbb{C}$ associated with determining series
$\mathcal{A} \in \mathbb{C}\llbracket t \rrbracket$. -/
noncomputable def deformedQAppellOrder (q u : ℂ) (A : PowerSeries ℂ) (α : ℂ) (n : ℕ) :
    Polynomial ℂ :=
  deformedQAppellPoly q u (seqOfQEGF q (psComplexPow A α)) n

/-- Unfolding formula for `deformedQAppellOrder`. -/
theorem deformedQAppellOrder_def (q u : ℂ) (A : PowerSeries ℂ) (α : ℂ) (n : ℕ) :
    deformedQAppellOrder q u A α n =
      deformedQAppellPoly q u (seqOfQEGF q (psComplexPow A α)) n := rfl

/-- Undeformed ($u = 1$) $q$-Appell polynomial $\mathrm{P}_{n,q}^{(\alpha)}(X) \in \mathbb{C}[X]$
of complex order $\alpha \in \mathbb{C}$. -/
noncomputable def qAppellOrder (q : ℂ) (A : PowerSeries ℂ) (α : ℂ) (n : ℕ) : Polynomial ℂ :=
  deformedQAppellOrder q 1 A α n

/-- Unfolding formula for `qAppellOrder`. -/
theorem qAppellOrder_def (q : ℂ) (A : PowerSeries ℂ) (α : ℂ) (n : ℕ) :
    qAppellOrder q A α n = deformedQAppellOrder q 1 A α n := rfl

/-- Bivariate $u$-deformed $q$-Appell polynomial $\mathrm{P}_{n,q}^{(\alpha)}(x, y; u)$ of
arbitrary complex order $\alpha \in \mathbb{C}$. -/
noncomputable def deformedBivariateQAppellOrder (q u : ℂ) (A : PowerSeries ℂ) (α : ℂ) (n : ℕ)
    (x y : ℂ) : ℂ :=
  deformedBivariateQAppell q u (seqOfQEGF q (psComplexPow A α)) n x y

/-- Unfolding formula for `deformedBivariateQAppellOrder`. -/
theorem deformedBivariateQAppellOrder_def (q u : ℂ) (A : PowerSeries ℂ) (α : ℂ) (n : ℕ)
    (x y : ℂ) :
    deformedBivariateQAppellOrder q u A α n x y =
      deformedBivariateQAppell q u (seqOfQEGF q (psComplexPow A α)) n x y := rfl

/-- Formal $q$-EGF of `deformedQAppellOrder`:
$(\mathcal{A}(t))^\alpha \mathrm{e}_q(t x, u) =
\sum_{n=0}^\infty \mathrm{P}_{n,q}^{(\alpha)}(x; u) \frac{t^n}{[n]_q!}$. -/
theorem qEGF_deformedQAppellOrder {q : ℂ} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : ℂ) (A : PowerSeries ℂ) (α : ℂ) (x : ℂ) :
    psComplexPow A α * PowerSeries.rescale x (deformedQExpSeries q u) =
      qEGF q (fun n ↦ (deformedQAppellOrder q u A α n).eval x) := by
  simp_rw [deformedQAppellOrder_def]
  rw [← qEGF_deformedQAppellPoly hq, qEGF_seqOfQEGF hq]

/-- Formal $q$-EGF of `deformedBivariateQAppellOrder`:
$(\mathcal{A}(t))^\alpha \mathrm{e}_q(t x) \mathrm{e}_q(t y, u) =
\sum_{n=0}^\infty \mathrm{P}_{n,q}^{(\alpha)}(x, y; u) \frac{t^n}{[n]_q!}$. -/
theorem qEGF_deformedBivariateQAppellOrder {q : ℂ} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : ℂ) (A : PowerSeries ℂ) (α : ℂ) (x y : ℂ) :
    psComplexPow A α * PowerSeries.rescale x (deformedQExpSeries q 1) *
        PowerSeries.rescale y (deformedQExpSeries q u) =
      qEGF q (fun n ↦ deformedBivariateQAppellOrder q u A α n x y) := by
  simp_rw [deformedBivariateQAppellOrder_def]
  rw [← qEGF_deformedBivariateQAppell hq, qEGF_seqOfQEGF hq]

/-- Unconditional complex-order addition identity: for all $\alpha, \beta \in \mathbb{C}$ and
$\mathcal{A}(0) \ne 0$,
$\mathrm{P}_{n,q}^{(\alpha + \beta)}(x, y; u) =
\sum_{k=0}^n \binom{n}{k}_q \mathrm{P}_{k,q}^{(\alpha)}(x) \mathrm{P}_{n-k,q}^{(\beta)}(y; u)$. -/
theorem deformedBivariateQAppellOrder_add {q : ℂ} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : ℂ) {A : PowerSeries ℂ} (hA : PowerSeries.constantCoeff A ≠ 0) (α β : ℂ)
    (n : ℕ) (x y : ℂ) :
    deformedBivariateQAppellOrder q u A (α + β) n x y =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * (qAppellOrder q A α k).eval x *
          (deformedQAppellOrder q u A β (n - k)).eval y := by
  apply deformedBivariateQAppell_add_order hq u
  intro m
  have hmul : qEGF q (seqOfQEGF q (psComplexPow A (α + β))) =
      qEGF q (seqOfQEGF q (psComplexPow A α)) * qEGF q (seqOfQEGF q (psComplexPow A β)) := by
    rw [qEGF_seqOfQEGF hq, qEGF_seqOfQEGF hq, qEGF_seqOfQEGF hq, psComplexPow_add hA]
  have hc := congrArg (PowerSeries.coeff m) hmul
  rw [coeff_qEGF, coeff_qEGF_mul_qEGF hq] at hc
  exact (div_left_inj₀ (hq m)).mp hc

/-- Complex-order doubling identity ($\alpha \mapsto 2\alpha$). -/
theorem deformedBivariateQAppellOrder_two_mul {q : ℂ}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : ℂ) {A : PowerSeries ℂ}
    (hA : PowerSeries.constantCoeff A ≠ 0) (α : ℂ) (n : ℕ) (x y : ℂ) :
    deformedBivariateQAppellOrder q u A (2 * α) n x y =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * (qAppellOrder q A α k).eval x *
          (deformedQAppellOrder q u A α (n - k)).eval y := by
  rw [two_mul]
  exact deformedBivariateQAppellOrder_add hq u hA α α n x y

/-- Complex-order inverse convolution recovering $\mathrm{R}_n(x, y; u \mid q)$: for all
$\alpha \in \mathbb{C}$ and $\mathcal{A}(0) \ne 0$,
$\mathrm{R}_n(x, y; u \mid q) =
\sum_{k=0}^n \binom{n}{k}_q \mathrm{P}_{k,q}^{(\alpha)}(x) \mathrm{P}_{n-k,q}^{(-\alpha)}(y; u)$. -/
theorem deformedHomogPoly_eq_sum_order_neg {q : ℂ}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : ℂ) {A : PowerSeries ℂ}
    (hA : PowerSeries.constantCoeff A ≠ 0) (α : ℂ) (n : ℕ) (x y : ℂ) :
    deformedHomogPoly q u n x y =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * (qAppellOrder q A α k).eval x *
          (deformedQAppellOrder q u A (-α) (n - k)).eval y := by
  have hz : deformedBivariateQAppellOrder q u A 0 n x y = deformedHomogPoly q u n x y := by
    rw [deformedBivariateQAppellOrder_def, psComplexPow_zero]
    have hseq : seqOfQEGF q (1 : PowerSeries ℂ) = fun k ↦ if k = 0 then 1 else 0 :=
      funext (seqOfQEGF_one q)
    rw [hseq, deformedBivariateQAppell_zero_order]
  rw [← hz, ← add_neg_cancel α]
  exact deformedBivariateQAppellOrder_add hq u hA α (-α) n x y

end ComplexOrder

/-! ### Partial and iterated Jackson $q$-derivatives of $\mathrm{P}_{n,q}^{(\alpha)}(x, y; u)$ -/

section QDerivativesBivariate

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Partial Jackson $q$-derivative of $\mathrm{P}_{n,q}^{(\alpha)}(x, y; u)$ with respect to $x$:
$D_{q, x} \mathrm{P}_{n,q}^{(\alpha)}(x, y; u) = [n]_q \mathrm{P}_{n-1,q}^{(\alpha)}(x, y; u)$. -/
theorem qDeriv_deformedBivariateQAppell_left {q : 𝕜} (hq : q ≠ 1)
    (hqf : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : 𝕜) (a : ℕ → 𝕜) (n : ℕ) (x y : 𝕜) :
    QCalculus.qDeriv q (fun t ↦ deformedBivariateQAppell q u a n t y) x =
      QAnalogue.qInt q n * deformedBivariateQAppell q u a (n - 1) x y := by
  have heq : (fun t : 𝕜 ↦ deformedBivariateQAppell q u a n t y) =
      fun t ↦ ∑ j ∈ Finset.range (n + 1),
        (QAnalogue.qBinom q n (n - j) * (deformedQAppellPoly q u a (n - j)).eval y) * t ^ j := by
    funext t
    rw [deformedBivariateQAppell_eq_sum_deformedQAppell hqf, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Nat.add_sub_cancel]
    rw [show n - (n - j) = j by omega]
  rw [heq, QCalculus.qDeriv_sum_pow hq, ← Finset.sum_range_reflect]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ _ (m + 1)]
    simp only [Nat.sub_self, QAnalogue.qInt_zero, zero_mul, mul_zero, add_zero]
    rw [deformedBivariateQAppell_eq_sum_deformedQAppell hqf u a m x y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : m + 1 - (m + 1 - k) = k := by omega
    have habs := QAnalogue.qBinom_mul_qInt_sub q m k
    rw [hsub, show m + 1 - k - 1 = m - k by omega]
    calc
      QAnalogue.qBinom q (m + 1) k * (deformedQAppellPoly q u a k).eval y *
          (QAnalogue.qInt q (m + 1 - k) * x ^ (m - k))
          = (QAnalogue.qBinom q (m + 1) k * QAnalogue.qInt q (m + 1 - k)) *
              (deformedQAppellPoly q u a k).eval y * x ^ (m - k) := by ring
      _ = QAnalogue.qInt q (m + 1) *
            (QAnalogue.qBinom q m k * (deformedQAppellPoly q u a k).eval y * x ^ (m - k)) := by
          rw [habs]; ring

/-- Partial Jackson $q$-derivative of $\mathrm{P}_{n,q}^{(\alpha)}(x, y; u)$ with respect to $y$:
$D_{q, y} \mathrm{P}_{n,q}^{(\alpha)}(x, y; u) =
[n]_q \mathrm{P}_{n-1,q}^{(\alpha)}(x, u y; u)$. -/
theorem qDeriv_deformedBivariateQAppell_right {q : 𝕜} (hq : q ≠ 1)
    (hqf : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : 𝕜) (a : ℕ → 𝕜) (n : ℕ) (x y : 𝕜) :
    QCalculus.qDeriv q (fun t ↦ deformedBivariateQAppell q u a n x t) y =
      QAnalogue.qInt q n * deformedBivariateQAppell q u a (n - 1) x (u * y) := by
  have heq : (fun t : 𝕜 ↦ deformedBivariateQAppell q u a n x t) =
      fun t ↦ ∑ j ∈ Finset.range (n + 1),
        (QAnalogue.qBinom q n (n - j) * u ^ (j.choose 2) *
          (qAppellPoly q a (n - j)).eval x) * t ^ j := by
    funext t
    rw [deformedBivariateQAppell_eq_sum_qAppell hqf, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Nat.add_sub_cancel]
    rw [show n - (n - j) = j by omega]
  rw [heq, QCalculus.qDeriv_sum_pow hq, ← Finset.sum_range_reflect]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ _ (m + 1)]
    simp only [Nat.sub_self, QAnalogue.qInt_zero, zero_mul, mul_zero, add_zero]
    rw [deformedBivariateQAppell_eq_sum_qAppell hqf u a m x (u * y), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub1 : m + 1 - (m + 1 - k) = k := by omega
    have hsub2 : m + 1 - k = (m - k) + 1 := by omega
    have hch : (m + 1 - k).choose 2 = (m - k).choose 2 + (m - k) := by
      rw [hsub2, Nat.choose_succ_succ' (m - k) 1, Nat.choose_one_right, add_comm]
    have habs := QAnalogue.qBinom_mul_qInt_sub q m k
    rw [hsub1, hch, pow_add u ((m - k).choose 2) (m - k),
      show m + 1 - k - 1 = m - k by omega, mul_pow u y (m - k)]
    calc
      QAnalogue.qBinom q (m + 1) k * (u ^ (m - k).choose 2 * u ^ (m - k)) *
          (qAppellPoly q a k).eval x * (QAnalogue.qInt q (m + 1 - k) * y ^ (m - k))
          = (QAnalogue.qBinom q (m + 1) k * QAnalogue.qInt q (m + 1 - k)) *
              u ^ (m - k).choose 2 * (qAppellPoly q a k).eval x *
              (u ^ (m - k) * y ^ (m - k)) := by ring
      _ = QAnalogue.qInt q (m + 1) *
            (QAnalogue.qBinom q m k * u ^ (m - k).choose 2 * (qAppellPoly q a k).eval x *
              (u ^ (m - k) * y ^ (m - k))) := by
          rw [habs]; ring

/-- Iterated partial Jackson $q$-derivative of $\mathrm{P}_{n,q}^{(\alpha)}(x, y; u)$ with respect
to $x$:
$D_{q, x}^k \mathrm{P}_{n,q}^{(\alpha)}(x, y; u) =
\frac{[n]_q!}{[n-k]_q!} \mathrm{P}_{n-k,q}^{(\alpha)}(x, y; u)$ for $k \le n$. -/
theorem iterated_qDeriv_deformedBivariateQAppell_left {q : 𝕜} (hq : q ≠ 1)
    (hqf : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : 𝕜) (a : ℕ → 𝕜)
    {k n : ℕ} (hkn : k ≤ n) (x y : 𝕜) :
    (fun f : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q f)^[k]
        (fun t ↦ deformedBivariateQAppell q u a n t y) x =
      (QAnalogue.qFactorial q n / QAnalogue.qFactorial q (n - k)) *
        deformedBivariateQAppell q u a (n - k) x y := by
  induction k generalizing x with
  | zero =>
    simp [div_self (hqf n)]
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hkn
    rw [Function.iterate_succ_apply']
    have hfun : (fun f : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q f)^[k]
        (fun t ↦ deformedBivariateQAppell q u a n t y) =
        fun t ↦ (QAnalogue.qFactorial q n / QAnalogue.qFactorial q (n - k)) *
          deformedBivariateQAppell q u a (n - k) t y := funext fun t ↦ ih hk_le t
    rw [hfun, qDeriv_const_mul_all q, qDeriv_deformedBivariateQAppell_left hq hqf, Nat.sub_sub]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hfac : QAnalogue.qFactorial q (n - k) =
        QAnalogue.qFactorial q (n - (k + 1)) * QAnalogue.qInt q (n - k) := by
      conv_lhs => rw [hsub, QAnalogue.qFactorial_succ, ← hsub]
    have hqint_ne : QAnalogue.qInt q (n - k) ≠ 0 := fun h0 ↦
      hqf (n - k) (by rw [hfac, h0, mul_zero])
    rw [hfac]
    field_simp [hqf (n - (k + 1)), hqint_ne]

/-- Iterated partial Jackson $q$-derivative of $\mathrm{P}_{n,q}^{(\alpha)}(x, y; u)$ with respect
to $y$:
$D_{q, y}^k \mathrm{P}_{n,q}^{(\alpha)}(x, y; u) =
\frac{[n]_q!}{[n-k]_q!} u^{\binom{k}{2}} \mathrm{P}_{n-k,q}^{(\alpha)}(x, u^k y; u)$
for $k \le n$. -/
theorem iterated_qDeriv_deformedBivariateQAppell_right {q : 𝕜} (hq : q ≠ 1)
    (hqf : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : 𝕜) (a : ℕ → 𝕜)
    {k n : ℕ} (hkn : k ≤ n) (x y : 𝕜) :
    (fun f : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q f)^[k]
        (fun t ↦ deformedBivariateQAppell q u a n x t) y =
      (QAnalogue.qFactorial q n / QAnalogue.qFactorial q (n - k)) *
        u ^ (k.choose 2) * deformedBivariateQAppell q u a (n - k) x (u ^ k * y) := by
  induction k generalizing y with
  | zero =>
    simp [div_self (hqf n)]
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hkn
    rw [Function.iterate_succ_apply']
    have hfun : (fun f : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q f)^[k]
        (fun t ↦ deformedBivariateQAppell q u a n x t) =
        fun t ↦ ((QAnalogue.qFactorial q n / QAnalogue.qFactorial q (n - k)) *
          u ^ (k.choose 2)) * deformedBivariateQAppell q u a (n - k) x (u ^ k * t) :=
      funext fun t ↦ by rw [ih hk_le t, mul_assoc]
    rw [hfun, qDeriv_const_mul_all q]
    let P : Polynomial 𝕜 :=
      ∑ j ∈ Finset.range (n - k + 1),
        Polynomial.monomial (n - k - j)
          (QAnalogue.qBinom q (n - k) j * u ^ ((n - k - j).choose 2) * (qAppellPoly q a j).eval x)
    have hP : ∀ t : 𝕜, P.eval t = deformedBivariateQAppell q u a (n - k) x t := by
      intro t
      rw [deformedBivariateQAppell_eq_sum_qAppell hqf]
      dsimp only [P]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    have hP_comp : (fun t : 𝕜 ↦ deformedBivariateQAppell q u a (n - k) x (u ^ k * t)) =
        fun t ↦ (P.comp (Polynomial.C (u ^ k) * Polynomial.X)).eval t := by
      funext t
      simp [Polynomial.eval_comp, hP]
    have hP_fun : (fun t : 𝕜 ↦ deformedBivariateQAppell q u a (n - k) x t) = fun t ↦ P.eval t :=
      funext fun t ↦ (hP t).symm
    have hscale : QCalculus.qDeriv q
        (fun t ↦ deformedBivariateQAppell q u a (n - k) x (u ^ k * t)) y =
        u ^ k * QCalculus.qDeriv q
          (fun t ↦ deformedBivariateQAppell q u a (n - k) x t) (u ^ k * y) := by
      rw [hP_comp, ← eval_polyQDeriv_eq_qDeriv hq, polyQDeriv_comp_C_mul_X,
        Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, smul_eq_mul, eval_polyQDeriv_eq_qDeriv hq, ← hP_fun]
    rw [hscale, qDeriv_deformedBivariateQAppell_right hq hqf, Nat.sub_sub]
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hfac : QAnalogue.qFactorial q (n - k) =
        QAnalogue.qFactorial q (n - (k + 1)) * QAnalogue.qInt q (n - k) := by
      conv_lhs => rw [hsub, QAnalogue.qFactorial_succ, ← hsub]
    have hqint_ne : QAnalogue.qInt q (n - k) ≠ 0 := fun h0 ↦
      hqf (n - k) (by rw [hfac, h0, mul_zero])
    rw [hch, pow_add u (k.choose 2) k, pow_succ' u k, hfac, ← mul_assoc u (u ^ k) y]
    field_simp [hqf (n - (k + 1)), hqint_ne]

end QDerivativesBivariate

end Papers.arxiv_2505_22500
