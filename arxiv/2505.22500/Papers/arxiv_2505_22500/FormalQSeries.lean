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

public import Mathlib.RingTheory.PowerSeries.Log
public import PaperLib.RingTheory.HabiroRing.QDeRham
public import PaperLib.RingTheory.HabiroRing.QFallingFactorial
public import Papers.arxiv_2505_22500.DeformedQExp

/-!
# Polynomial $q$-Derivatives and Formal $q$-Generating Series

This module develops the algebraic and formal-power-series $q$-calculus layer for
`arXiv:2505.22500v1`:

1. **Polynomial & Monomial Jackson $q$-Derivatives**: iterated action of canonical
   `QAnalogue.polyQDeriv` on monomials $X^n$, $q$-Pochhammer ratio formulas, agreement with
   analytic `QCalculus.qDeriv` over nontrivially normed fields (including iterated monomial
   derivatives $D_q^k(x^n)$), and linear-scaling chain rule.
2. **Formal $q$-Exponential Generating Series (`qEGF`, `seqOfQEGF`, `deformedQExpSeries`)**:
   formal $q$-EGF series in `PowerSeries K`, Cauchy-product $q$-binomial convolution, formal
   Jackson $q$-derivative `psQDeriv`, formal $q$-Leibniz rule `iterate_psQDeriv_mul`, and
   $q$-Pochhammer shift identities for $\mathrm{e}_q(q^k z t)$ and $\mathrm{E}_q(q^k z t)$.

## Main declarations

* `Papers.«arxiv-2505.22500».iterate_polyQDeriv_X_pow`,
  `Papers.«arxiv-2505.22500».qPochhammer_self_eq_pow_mul_qFactorial`,
  `Papers.«arxiv-2505.22500».iterate_polyQDeriv_X_pow_eq_qPochhammer`,
  `Papers.«arxiv-2505.22500».eval_polyQDeriv_eq_qDeriv`,
  `Papers.«arxiv-2505.22500».iterate_qDeriv_pow`,
  `Papers.«arxiv-2505.22500».iterate_qDeriv_pow_eq_qPochhammer`,
  `Papers.«arxiv-2505.22500».polyQDeriv_comp_C_mul_X`.
* `Papers.«arxiv-2505.22500».qEGF`, `Papers.«arxiv-2505.22500».seqOfQEGF`,
  `Papers.«arxiv-2505.22500».deformedQExpSeries`, `Papers.«arxiv-2505.22500».psQDeriv`,
  `Papers.«arxiv-2505.22500».psQDeriv_mul`, `Papers.«arxiv-2505.22500».iterate_psQDeriv_mul`,
  `Papers.«arxiv-2505.22500».psQPochhammer`,
  `Papers.«arxiv-2505.22500».rescale_q_pow_littleQExpSeries`,
  `Papers.«arxiv-2505.22500».rescale_bigQExpSeries_eq_mul_q_pow`.

## Source correspondence

* `main.tex` (`arXiv:2505.22500v1`, Sections 1--3):
  - Eq. (`\label{eqn_leibniz}`) and monomial $q$-derivatives (lines 98--104):
    `iterate_polyQDeriv_X_pow`, `iterate_polyQDeriv_X_pow_eq_qPochhammer`, `iterate_qDeriv_pow`,
    `iterate_qDeriv_pow_eq_qPochhammer`, `iterate_psQDeriv_mul`.
  - Formal $q$-exponential generating series and $q$-Pochhammer shifts (Definitions 1--2,
    Section 3): `qEGF`, `deformedQExpSeries`, `psQPochhammer`.
-/

@[expose] public section

namespace Papers.arxiv_2505_22500

open Finset

/-! ### Algebraic & analytic iterated monomial Jackson $q$-derivatives -/

section PolyQDeriv

variable {R : Type*} [CommRing R]

/-- Iterated action of `QAnalogue.polyQDeriv` on monomials $X^n$. -/
theorem iterate_polyQDeriv_X_pow (q : R) (k n : ℕ) :
    (⇑(QAnalogue.polyQDeriv q))^[k] ((Polynomial.X : Polynomial R) ^ n) =
      (QAnalogue.qBinom q n k * QAnalogue.qFactorial q k) •
        (Polynomial.X : Polynomial R) ^ (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, QAnalogue.polyQDeriv_X_pow,
      ← Polynomial.smul_eq_C_mul, smul_smul, Nat.sub_sub]
    by_cases hkn : k + 1 ≤ n
    · congr 1
      have habs := QAnalogue.qBinom_mul_qInt_sub q (n - 1) k
      have hn1 : n - 1 + 1 = n := by omega
      rw [hn1] at habs
      have hsucc := QAnalogue.qBinom_succ_mul_qInt q (n - 1) k
      rw [hn1] at hsucc
      calc
        QAnalogue.qBinom q n k * QAnalogue.qFactorial q k * QAnalogue.qInt q (n - k)
            = (QAnalogue.qBinom q n k * QAnalogue.qInt q (n - k)) * QAnalogue.qFactorial q k := by
              ring
        _ = (QAnalogue.qInt q n * QAnalogue.qBinom q (n - 1) k) * QAnalogue.qFactorial q k := by
              rw [habs]
        _ = (QAnalogue.qBinom q n (k + 1) * QAnalogue.qInt q (k + 1)) *
              QAnalogue.qFactorial q k := by
              rw [hsucc]
        _ = QAnalogue.qBinom q n (k + 1) * QAnalogue.qFactorial q (k + 1) := by
              rw [QAnalogue.qFactorial_succ]; ring
    · have hlt : n < k + 1 := by omega
      rw [QAnalogue.qBinom_eq_zero_of_lt q hlt, zero_mul, zero_smul]
      rcases eq_or_lt_of_le (show n ≤ k by omega) with rfl | hnk
      · simp
      · rw [QAnalogue.qBinom_eq_zero_of_lt q hnk, zero_mul, zero_mul, zero_smul]

/-- Identity $(q; q)_m = (1 - q)^m [m]_q!$ relating `TauCeti.qPochhammer` and `QAnalogue.qFactorial`
over a commutative ring. -/
theorem qPochhammer_self_eq_pow_mul_qFactorial (q : R) (m : ℕ) :
    TauCeti.qPochhammer q q m = (1 - q) ^ m * QAnalogue.qFactorial q m := by
  induction m with
  | zero => simp [TauCeti.qPochhammer_zero]
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ, ih, QAnalogue.qFactorial_succ, pow_succ]
    have h1q : 1 - q * q ^ m = (1 - q) * QAnalogue.qInt q (m + 1) := by
      rw [← pow_succ', ← QAnalogue.one_sub_mul_qInt]
    rw [h1q]
    ring

/-- Repaired $q$-Pochhammer formula for the $k$-th polynomial Jackson $q$-derivative of $X^n$:
for $q \ne 1$, $[m]_q! \ne 0$, and $k \le n$,
$D_q^k X^n = (1 - q)^{-k} \frac{(q; q)_n}{(q; q)_{n-k}} X^{n-k}$. -/
theorem iterate_polyQDeriv_X_pow_eq_qPochhammer {K : Type*} [Field K] {q : K} (hq1 : q ≠ 1)
    (hqf : ∀ m : ℕ, QAnalogue.qFactorial q m ≠ 0) {k n : ℕ} (hkn : k ≤ n) :
    (⇑(QAnalogue.polyQDeriv q))^[k] ((Polynomial.X : Polynomial K) ^ n) =
      (((1 - q) ^ k)⁻¹ * (TauCeti.qPochhammer q q n / TauCeti.qPochhammer q q (n - k))) •
        (Polynomial.X : Polynomial K) ^ (n - k) := by
  rw [iterate_polyQDeriv_X_pow]
  congr 1
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  have hbin := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hkn
  have hpow : (1 - q) ^ n = (1 - q) ^ k * (1 - q) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkn]
  rw [qPochhammer_self_eq_pow_mul_qFactorial, qPochhammer_self_eq_pow_mul_qFactorial, hpow]
  field_simp [h1q, pow_ne_zero k h1q, pow_ne_zero (n - k) h1q, hqf (n - k)]
  linear_combination hbin

/-- Evaluating `QAnalogue.polyQDeriv q P` at $x \in \mathbb{k}$ over a nontrivially normed field
agrees with `QCalculus.qDeriv q (fun t ↦ P.eval t) x` whenever $q \ne 1$. -/
theorem eval_polyQDeriv_eq_qDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q : 𝕜} (hq : q ≠ 1)
    (P : Polynomial 𝕜) (x : 𝕜) :
    (QAnalogue.polyQDeriv q P).eval x = QCalculus.qDeriv q (fun t ↦ P.eval t) x := by
  have heval : (fun t : 𝕜 ↦ P.eval t) =
      fun t ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * t ^ i := by
    funext t
    rw [Polynomial.eval_eq_sum_range]
  rw [heval, QCalculus.qDeriv_sum_pow hq, QAnalogue.polyQDeriv_def,
    Polynomial.sum_over_range' P (fun _ ↦ by simp) (P.natDegree + 1) (Nat.lt_succ_self _),
    ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_assoc]

/-- Analytic iterated Jackson $q$-derivative of monomials $t \mapsto t^n$:
for $q \ne 1$, $(D_q^k (t \mapsto t^n))(x) = \binom{n}{k}_q [k]_q! x^{n-k}$ for all
$k, n \in \mathbb{N}$ and $x \in \mathbb{k}$. -/
theorem iterate_qDeriv_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q : 𝕜} (hq : q ≠ 1)
    (k n : ℕ) (x : 𝕜) :
    (fun f : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q f)^[k] (fun t ↦ t ^ n) x =
      QAnalogue.qBinom q n k * QAnalogue.qFactorial q k * x ^ (n - k) := by
  have hpoly : ∀ (m : ℕ) (P : Polynomial 𝕜),
      (fun f : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q f)^[m] (fun t ↦ P.eval t) =
        fun y ↦ ((⇑(QAnalogue.polyQDeriv q))^[m] P).eval y := by
    intro m P
    induction m generalizing P with
    | zero => rfl
    | succ m ih =>
      have hstep : QCalculus.qDeriv q (fun t ↦ P.eval t) =
          fun t ↦ (QAnalogue.polyQDeriv q P).eval t :=
        funext fun y ↦ (eval_polyQDeriv_eq_qDeriv hq P y).symm
      rw [Function.iterate_succ_apply, hstep, ih (QAnalogue.polyQDeriv q P)]
      funext y
      rw [Function.iterate_succ_apply]
  have hx := congrFun (hpoly k ((Polynomial.X : Polynomial 𝕜) ^ n)) x
  simpa [iterate_polyQDeriv_X_pow] using hx

/-- Repaired analytic $q$-Pochhammer formula for the $k$-th Jackson $q$-derivative of
$t \mapsto t^n$: for $q \ne 1$, $[m]_q! \ne 0$, and $k \le n$,
$(D_q^k (t \mapsto t^n))(x) = (1 - q)^{-k} \frac{(q; q)_n}{(q; q)_{n-k}} x^{n-k}$. -/
theorem iterate_qDeriv_pow_eq_qPochhammer {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q : 𝕜}
    (hq1 : q ≠ 1) (hqf : ∀ m : ℕ, QAnalogue.qFactorial q m ≠ 0) {k n : ℕ} (hkn : k ≤ n) (x : 𝕜) :
    (fun f : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q f)^[k] (fun t ↦ t ^ n) x =
      ((1 - q) ^ k)⁻¹ * (TauCeti.qPochhammer q q n / TauCeti.qPochhammer q q (n - k)) *
        x ^ (n - k) := by
  have heval := congrArg (fun P : Polynomial 𝕜 ↦ P.eval x)
    (iterate_polyQDeriv_X_pow_eq_qPochhammer hq1 hqf hkn)
  rw [iterate_polyQDeriv_X_pow] at heval
  simp only [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul] at heval
  rw [iterate_qDeriv_pow hq1, heval]

private lemma coeff_comp_C_mul_X (u : R) (P : Polynomial R) (j : ℕ) :
    (P.comp (Polynomial.C u * Polynomial.X)).coeff j = P.coeff j * u ^ j := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, ihP, ihQ, Polynomial.coeff_add, add_mul]
  | monomial n c =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : n = j <;> simp [h]

/-- Scaling rule $D_q(P(u X)) = u (D_q P)(u X)$ on `Polynomial R`. -/
theorem polyQDeriv_comp_C_mul_X (q u : R) (P : Polynomial R) :
    QAnalogue.polyQDeriv q (P.comp (Polynomial.C u * Polynomial.X)) =
      u • (QAnalogue.polyQDeriv q P).comp (Polynomial.C u * Polynomial.X) := by
  ext j
  rw [QAnalogue.coeff_polyQDeriv, coeff_comp_C_mul_X, AddMonoidAlgebra.coeff_smul_apply,
    coeff_comp_C_mul_X, QAnalogue.coeff_polyQDeriv, smul_eq_mul, pow_succ]
  ring

end PolyQDeriv

/-! ### Formal $q$-exponential generating series and formal $q$-derivatives -/

section FieldQCalculus

variable {K : Type*} [Field K]

/-- The formal $q$-exponential generating function
$\sum_{n=0}^\infty a_n \frac{t^n}{[n]_q!} \in K\llbracket t \rrbracket$. -/
noncomputable def qEGF (q : K) (a : ℕ → K) : PowerSeries K :=
  PowerSeries.mk fun n ↦ a n / QAnalogue.qFactorial q n

/-- Unfolding formula for `qEGF`. -/
theorem qEGF_def (q : K) (a : ℕ → K) :
    qEGF q a = PowerSeries.mk fun n ↦ a n / QAnalogue.qFactorial q n := rfl

/-- Coefficient formula for `qEGF`. -/
@[simp, grind =]
theorem coeff_qEGF (q : K) (a : ℕ → K) (n : ℕ) :
    PowerSeries.coeff n (qEGF q a) = a n / QAnalogue.qFactorial q n :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `qEGF q a` is $a_0$. -/
@[simp, grind =]
theorem constantCoeff_qEGF (q : K) (a : ℕ → K) :
    PowerSeries.constantCoeff (qEGF q a) = a 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp

/-- Inverse map extracting the $q$-EGF coefficient sequence $a_n = [n]_q! [t^n] F(t)$ from a
formal power series $F \in K\llbracket t \rrbracket$. -/
noncomputable def seqOfQEGF (q : K) (F : PowerSeries K) (n : ℕ) : K :=
  QAnalogue.qFactorial q n * PowerSeries.coeff n F

/-- Unfolding formula for `seqOfQEGF`. -/
theorem seqOfQEGF_def (q : K) (F : PowerSeries K) (n : ℕ) :
    seqOfQEGF q F n = QAnalogue.qFactorial q n * PowerSeries.coeff n F := rfl

/-- At $n = 0$, `seqOfQEGF q F 0 = constantCoeff F`. -/
@[simp, grind =]
theorem seqOfQEGF_zero (q : K) (F : PowerSeries K) :
    seqOfQEGF q F 0 = PowerSeries.constantCoeff F := by
  simp [seqOfQEGF]

/-- Coefficient extraction from the unit formal series $1$: $a_0 = 1$ and $a_n = 0$ for
$n \ge 1$. -/
@[simp, grind =]
theorem seqOfQEGF_one (q : K) (n : ℕ) :
    seqOfQEGF q (1 : PowerSeries K) n = if n = 0 then 1 else 0 := by
  rcases n with _ | m <;> simp [seqOfQEGF]

/-- Round-trip `qEGF q (seqOfQEGF q F) = F` when $[n]_q! \ne 0$ for all $n$. -/
@[simp, grind =]
theorem qEGF_seqOfQEGF {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (F : PowerSeries K) :
    qEGF q (seqOfQEGF q F) = F := by
  ext n
  simp [seqOfQEGF, mul_div_cancel_left₀ _ (hq n)]

/-- Round-trip `seqOfQEGF q (qEGF q a) = a` when $[n]_q! \ne 0$ for all $n$. -/
@[simp, grind =]
theorem seqOfQEGF_qEGF {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (a : ℕ → K) :
    seqOfQEGF q (qEGF q a) = a := by
  funext n
  simp [seqOfQEGF, mul_div_cancel₀ _ (hq n)]

/-- Additivity of `qEGF`. -/
theorem qEGF_add (q : K) (a b : ℕ → K) :
    qEGF q (fun n ↦ a n + b n) = qEGF q a + qEGF q b := by
  ext n
  simp [add_div]

/-- Scalar linearity of `qEGF`. -/
theorem qEGF_smul (q c : K) (a : ℕ → K) :
    qEGF q (fun n ↦ c * a n) = PowerSeries.C c * qEGF q a := by
  ext n
  simp [mul_div_assoc]

/-- Cauchy product of two formal $q$-exponential generating series in `PowerSeries K` when
$[n]_q! \ne 0$ for all $n$. -/
theorem coeff_qEGF_mul_qEGF {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (a b : ℕ → K) (n : ℕ) :
    PowerSeries.coeff n (qEGF q a * qEGF q b) =
      (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * a k * b (n - k)) /
        QAnalogue.qFactorial q n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_qEGF, coeff_qEGF]
  have hfk := hq k
  have hfnk := hq (n - k)
  have hfn := hq n
  have hbin := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hkn
  field_simp [hfk, hfnk, hfn]
  rw [← hbin]
  ring

/-- Product of two `qEGF` series written as a `qEGF` of their $q$-binomial convolution. -/
theorem qEGF_mul_qEGF {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (a b : ℕ → K) :
    qEGF q a * qEGF q b =
      qEGF q (fun n ↦ ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * a k * b (n - k)) := by
  ext n
  rw [coeff_qEGF_mul_qEGF hq, coeff_qEGF]

/-- The formal $u$-deformed $q$-exponential power series
$\mathrm{e}_q(t, u) = \sum_{n=0}^\infty u^{\binom{n}{2}} \frac{t^n}{[n]_q!}
\in K\llbracket t \rrbracket$. -/
noncomputable def deformedQExpSeries (q u : K) : PowerSeries K :=
  qEGF q (fun n ↦ u ^ (n.choose 2))

/-- Unfolding formula for `deformedQExpSeries`. -/
theorem deformedQExpSeries_def (q u : K) :
    deformedQExpSeries q u = qEGF q (fun n ↦ u ^ (n.choose 2)) := rfl

/-- Coefficient formula for `deformedQExpSeries`. -/
@[simp, grind =]
theorem coeff_deformedQExpSeries (q u : K) (n : ℕ) :
    PowerSeries.coeff n (deformedQExpSeries q u) = u ^ (n.choose 2) / QAnalogue.qFactorial q n :=
  coeff_qEGF q _ n

/-- Constant coefficient of `deformedQExpSeries` is $1$. -/
@[simp, grind =]
theorem constantCoeff_deformedQExpSeries (q u : K) :
    PowerSeries.constantCoeff (deformedQExpSeries q u) = 1 := by
  simp [deformedQExpSeries]

/-- Rescaling `deformedQExpSeries q u` by $x$ gives
`qEGF q (fun n ↦ u ^ (n.choose 2) * x ^ n)`. -/
theorem rescale_deformedQExpSeries_eq_qEGF (q u x : K) :
    PowerSeries.rescale x (deformedQExpSeries q u) =
      qEGF q (fun n ↦ u ^ (n.choose 2) * x ^ n) := by
  ext n
  rw [PowerSeries.coeff_rescale, coeff_deformedQExpSeries, coeff_qEGF]
  ring

/-- At $u = 0$, `deformedQExpSeries q 0 = 1 + X`. -/
theorem deformedQExpSeries_zero_param (q : K) :
    deformedQExpSeries q 0 = 1 + PowerSeries.X := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp [PowerSeries.coeff_X]
  · have hpos : 0 < (n + 2).choose 2 := Nat.choose_pos (by omega)
    rw [coeff_deformedQExpSeries, zero_pow hpos.ne', zero_div]
    simp [PowerSeries.coeff_X]

/-- Formal Jackson $q$-derivative on `PowerSeries K`:
$(D_q F)(t) = \sum_{n=0}^\infty [n+1]_q c_{n+1} t^n$. -/
noncomputable def psQDeriv (q : K) (F : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n ↦ QAnalogue.qInt q (n + 1) * PowerSeries.coeff (n + 1) F

/-- Unfolding formula for `psQDeriv`. -/
theorem psQDeriv_def (q : K) (F : PowerSeries K) :
    psQDeriv q F =
      PowerSeries.mk fun n ↦ QAnalogue.qInt q (n + 1) * PowerSeries.coeff (n + 1) F := rfl

/-- Coefficient formula for `psQDeriv`. -/
@[simp, grind =]
theorem coeff_psQDeriv (q : K) (F : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (psQDeriv q F) = QAnalogue.qInt q (n + 1) * PowerSeries.coeff (n + 1) F :=
  PowerSeries.coeff_mk n _

/-- Additivity of `psQDeriv`. -/
theorem psQDeriv_add (q : K) (F G : PowerSeries K) :
    psQDeriv q (F + G) = psQDeriv q F + psQDeriv q G := by
  ext n; simp [mul_add]

/-- Constant-multiple linearity of `psQDeriv`. -/
theorem psQDeriv_C_mul (q c : K) (F : PowerSeries K) :
    psQDeriv q (PowerSeries.C c * F) = PowerSeries.C c * psQDeriv q F := by
  ext n; simp [mul_left_comm]

/-- Finite-sum linearity of `psQDeriv`. -/
theorem psQDeriv_finset_sum {ι : Type*} (q : K) (s : Finset ι) (f : ι → PowerSeries K) :
    psQDeriv q (∑ i ∈ s, f i) = ∑ i ∈ s, psQDeriv q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext n; simp
  | @insert a s has ih => rw [Finset.sum_insert has, psQDeriv_add, ih, Finset.sum_insert has]

/-- Formal $q$-derivative shifts the sequence of a `qEGF` by $1$. -/
theorem psQDeriv_qEGF {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (a : ℕ → K) :
    psQDeriv q (qEGF q a) = qEGF q (fun n ↦ a (n + 1)) := by
  ext n
  rw [coeff_psQDeriv, coeff_qEGF, coeff_qEGF, QAnalogue.qFactorial_succ]
  have hqint_ne : QAnalogue.qInt q (n + 1) ≠ 0 := fun h0 ↦
    hq (n + 1) (by rw [QAnalogue.qFactorial_succ, h0, mul_zero])
  field_simp [hq n, hqint_ne]

/-- Iterated formal $q$-derivative shifts the sequence of a `qEGF` by $k$:
$D_q^k \mathcal{A}_q(t) = \sum_{n \ge 0} a_{n+k} \frac{t^n}{[n]_q!}$. -/
theorem iterate_psQDeriv_qEGF {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (a : ℕ → K) (k : ℕ) :
    (psQDeriv q)^[k] (qEGF q a) = qEGF q (fun n ↦ a (n + k)) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, psQDeriv_qEGF hq, ih]
    simp only [Nat.add_assoc]

/-- Chain rule for `psQDeriv` under `PowerSeries.rescale`:
$D_q(F(a t)) = a (D_q F)(a t)$. -/
theorem psQDeriv_rescale (q a : K) (F : PowerSeries K) :
    psQDeriv q (PowerSeries.rescale a F) =
      PowerSeries.C a * PowerSeries.rescale a (psQDeriv q F) := by
  ext n
  rw [coeff_psQDeriv, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, coeff_psQDeriv, pow_succ]
  ring

/-- Iterated chain rule for `psQDeriv` under `PowerSeries.rescale`. -/
theorem iterate_psQDeriv_rescale (q a : K) (F : PowerSeries K) (k : ℕ) :
    (psQDeriv q)^[k] (PowerSeries.rescale a F) =
      PowerSeries.C (a ^ k) * PowerSeries.rescale a ((psQDeriv q)^[k] F) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, psQDeriv_C_mul, psQDeriv_rescale,
      ← Function.iterate_succ_apply' (psQDeriv q) k, ← mul_assoc, ← map_mul, pow_succ]

/-- Formal $q$-derivative of the rescaled $u$-deformed $q$-exponential series:
$D_q \mathrm{e}_q(x t, u) = x \mathrm{e}_q(u x t, u)$. -/
theorem psQDeriv_rescale_deformedQExpSeries {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (x u : K) :
    psQDeriv q (PowerSeries.rescale x (deformedQExpSeries q u)) =
      PowerSeries.C x * PowerSeries.rescale (u * x) (deformedQExpSeries q u) := by
  rw [rescale_deformedQExpSeries_eq_qEGF, rescale_deformedQExpSeries_eq_qEGF,
    psQDeriv_qEGF hq, ← qEGF_smul]
  congr 1
  funext n
  have hch : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
  rw [hch, pow_add, pow_succ, mul_pow]
  ring

/-- Iterated formal $q$-derivative of the rescaled $u$-deformed $q$-exponential series:
$D_q^k \mathrm{e}_q(x t, u) = u^{\binom{k}{2}} x^k \mathrm{e}_q(u^k x t, u)$. -/
theorem iterate_psQDeriv_rescale_deformedQExpSeries {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (x u : K) (k : ℕ) :
    (psQDeriv q)^[k] (PowerSeries.rescale x (deformedQExpSeries q u)) =
      PowerSeries.C (u ^ (k.choose 2) * x ^ k) *
        PowerSeries.rescale (u ^ k * x) (deformedQExpSeries q u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, psQDeriv_C_mul,
      psQDeriv_rescale_deformedQExpSeries hq, ← mul_assoc, ← map_mul]
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
    rw [hch, pow_add u (k.choose 2) k, pow_succ' u k, ← mul_assoc u (u ^ k) x]
    congr 2
    ring

private lemma qInt_add_self (q : K) (a b : ℕ) :
    QAnalogue.qInt q a + q ^ a * QAnalogue.qInt q b = QAnalogue.qInt q (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, QAnalogue.qInt_succ, QAnalogue.qInt_succ, ← ih]
    ring

/-- Formal $q$-product rule on `PowerSeries K`:
$D_q(F \cdot G)(t) = F(t) (D_q G)(t) + (D_q F)(t) G(q t)$. -/
theorem psQDeriv_mul (q : K) (F G : PowerSeries K) :
    psQDeriv q (F * G) = F * psQDeriv q G + psQDeriv q F * PowerSeries.rescale q G := by
  ext n
  rw [coeff_psQDeriv, PowerSeries.coeff_mul, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  have h1 : (∑ j ∈ Finset.range (n + 1),
      PowerSeries.coeff j F * PowerSeries.coeff (n - j) (psQDeriv q G)) =
      ∑ j ∈ Finset.range (n + 1 + 1),
        QAnalogue.qInt q (n + 1 - j) *
          (PowerSeries.coeff j F * PowerSeries.coeff (n + 1 - j) G) := by
    rw [Finset.sum_range_succ _ (n + 1)]
    simp only [Nat.sub_self, QAnalogue.qInt_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : n - j + 1 = n + 1 - j := by omega
    rw [coeff_psQDeriv, hsub]
    ring
  have h2 : (∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff k (psQDeriv q F) *
        PowerSeries.coeff (n - k) (PowerSeries.rescale q G)) =
      ∑ j ∈ Finset.range (n + 1 + 1),
        q ^ (n + 1 - j) * QAnalogue.qInt q j *
          (PowerSeries.coeff j F * PowerSeries.coeff (n + 1 - j) G) := by
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [QAnalogue.qInt_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_psQDeriv, PowerSeries.coeff_rescale, Nat.succ_sub_succ_eq_sub]
    ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn1 : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hqadd := qInt_add_self q (n + 1 - j) j
  rw [Nat.sub_add_cancel hjn1] at hqadd
  calc
    QAnalogue.qInt q (n + 1) * (PowerSeries.coeff j F * PowerSeries.coeff (n + 1 - j) G)
        = (QAnalogue.qInt q (n + 1 - j) + q ^ (n + 1 - j) * QAnalogue.qInt q j) *
            (PowerSeries.coeff j F * PowerSeries.coeff (n + 1 - j) G) := by rw [hqadd]
    _ = QAnalogue.qInt q (n + 1 - j) *
          (PowerSeries.coeff j F * PowerSeries.coeff (n + 1 - j) G) +
        q ^ (n + 1 - j) * QAnalogue.qInt q j *
          (PowerSeries.coeff j F * PowerSeries.coeff (n + 1 - j) G) := by ring

/-- Formal Jackson $q$-Leibniz rule on `PowerSeries K`:
$D_q^n(F \cdot G)(t) = \sum_{k=0}^n \binom{n}{k}_q (D_q^k F)(t) (D_q^{n-k} G)(q^k t)$. -/
theorem iterate_psQDeriv_mul (q : K) (F G : PowerSeries K) (n : ℕ) :
    (psQDeriv q)^[n] (F * G) =
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.C (QAnalogue.qBinom q n k) *
          (psQDeriv q)^[k] F * PowerSeries.rescale (q ^ k) ((psQDeriv q)^[n - k] G) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, QAnalogue.qBinom_zero_right,
      map_one, one_mul, Function.iterate_zero_apply, Nat.sub_zero, pow_zero]
    ext m; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, psQDeriv_finset_sum]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        psQDeriv q (PowerSeries.C (QAnalogue.qBinom q n k) *
          (psQDeriv q)^[k] F * PowerSeries.rescale (q ^ k) ((psQDeriv q)^[n - k] G)) =
        PowerSeries.C (QAnalogue.qBinom q n k) *
          ((psQDeriv q)^[k + 1] F * PowerSeries.rescale (q ^ (k + 1)) ((psQDeriv q)^[n - k] G) +
            PowerSeries.C (q ^ k) * (psQDeriv q)^[k] F *
              PowerSeries.rescale (q ^ k) ((psQDeriv q)^[n - k + 1] G)) := by
      intro k _
      have hresc : ∀ a b : K, ∀ H : PowerSeries K,
          PowerSeries.rescale a (PowerSeries.rescale b H) = PowerSeries.rescale (b * a) H := by
        intro a b H; ext m; simp only [PowerSeries.coeff_rescale]; rw [mul_pow]; ring
      rw [mul_assoc, psQDeriv_C_mul, psQDeriv_mul, psQDeriv_rescale, hresc,
        ← Function.iterate_succ_apply' (psQDeriv q) k,
        ← Function.iterate_succ_apply' (psQDeriv q) (n - k), ← pow_succ]
      ring
    rw [Finset.sum_congr rfl hterm]
    have hsplit :
        (∑ k ∈ Finset.range (n + 1),
          PowerSeries.C (QAnalogue.qBinom q n k) *
            ((psQDeriv q)^[k + 1] F *
                PowerSeries.rescale (q ^ (k + 1)) ((psQDeriv q)^[n - k] G) +
              PowerSeries.C (q ^ k) * (psQDeriv q)^[k] F *
                PowerSeries.rescale (q ^ k) ((psQDeriv q)^[n - k + 1] G))) =
        (∑ k ∈ Finset.range (n + 1),
          PowerSeries.C (QAnalogue.qBinom q n k) * (psQDeriv q)^[k + 1] F *
            PowerSeries.rescale (q ^ (k + 1)) ((psQDeriv q)^[n - k] G)) +
        ∑ k ∈ Finset.range (n + 1),
          PowerSeries.C (q ^ k * QAnalogue.qBinom q n k) * (psQDeriv q)^[k] F *
            PowerSeries.rescale (q ^ k) ((psQDeriv q)^[n - k + 1] G) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul]
      ring
    rw [hsplit]
    rw [Finset.sum_range_succ
      (fun j ↦ PowerSeries.C (QAnalogue.qBinom q (n + 1) j) * (psQDeriv q)^[j] F *
        PowerSeries.rescale (q ^ j) ((psQDeriv q)^[n + 1 - j] G)) (n + 1)]
    rw [Finset.sum_range_succ'
      (fun j ↦ PowerSeries.C (QAnalogue.qBinom q (n + 1) j) * (psQDeriv q)^[j] F *
        PowerSeries.rescale (q ^ j) ((psQDeriv q)^[n + 1 - j] G)) n]
    rw [Finset.sum_range_succ
      (fun k ↦ PowerSeries.C (QAnalogue.qBinom q n k) * (psQDeriv q)^[k + 1] F *
        PowerSeries.rescale (q ^ (k + 1)) ((psQDeriv q)^[n - k] G)) n]
    rw [Finset.sum_range_succ'
      (fun k ↦ PowerSeries.C (q ^ k * QAnalogue.qBinom q n k) * (psQDeriv q)^[k] F *
        PowerSeries.rescale (q ^ k) ((psQDeriv q)^[n - k + 1] G)) n]
    simp only [QAnalogue.qBinom_self, map_one, one_mul, Nat.sub_self, pow_zero,
      QAnalogue.qBinom_zero_right, Nat.sub_zero]
    have hmid :
        (∑ k ∈ Finset.range n,
          PowerSeries.C (QAnalogue.qBinom q n k) * (psQDeriv q)^[k + 1] F *
            PowerSeries.rescale (q ^ (k + 1)) ((psQDeriv q)^[n - k] G)) +
        (∑ k ∈ Finset.range n,
          PowerSeries.C (q ^ (k + 1) * QAnalogue.qBinom q n (k + 1)) * (psQDeriv q)^[k + 1] F *
            PowerSeries.rescale (q ^ (k + 1)) ((psQDeriv q)^[n - (k + 1) + 1] G)) =
        ∑ k ∈ Finset.range n,
          PowerSeries.C (QAnalogue.qBinom q (n + 1) (k + 1)) * (psQDeriv q)^[k + 1] F *
            PowerSeries.rescale (q ^ (k + 1)) ((psQDeriv q)^[n + 1 - (k + 1)] G) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hsub1 : n - (k + 1) + 1 = n - k := by omega
      have hsub2 : n + 1 - (k + 1) = n - k := by omega
      rw [hsub1, hsub2, QAnalogue.qBinom_succ_succ, map_add]
      ring
    linear_combination hmid

/-- Formal $q$-Pochhammer factor $(a X; q)_k = \prod_{j=0}^{k-1} (1 - a q^j X)$ in
`PowerSeries K`. -/
noncomputable def psQPochhammer (a q : K) (k : ℕ) : PowerSeries K :=
  TauCeti.qPochhammer (PowerSeries.C a * PowerSeries.X) (PowerSeries.C q) k

/-- Unfolding formula for `psQPochhammer`. -/
theorem psQPochhammer_def (a q : K) (k : ℕ) :
    psQPochhammer a q k =
      TauCeti.qPochhammer (PowerSeries.C a * PowerSeries.X) (PowerSeries.C q) k := rfl

@[simp, grind =]
theorem psQPochhammer_zero (a q : K) : psQPochhammer a q 0 = 1 := by
  simp [psQPochhammer]

/-- Step formula $(a X; q)_{k+1} = (a X; q)_k (1 - a q^k X)$ in `PowerSeries K`. -/
theorem psQPochhammer_succ (a q : K) (k : ℕ) :
    psQPochhammer a q (k + 1) =
      psQPochhammer a q k * (1 - PowerSeries.C (a * q ^ k) * PowerSeries.X) := by
  rw [psQPochhammer, TauCeti.qPochhammer_succ, ← psQPochhammer]
  have h : PowerSeries.C a * PowerSeries.X * PowerSeries.C q ^ k =
      PowerSeries.C (a * q ^ k) * PowerSeries.X := by
    rw [← map_pow, mul_right_comm _ PowerSeries.X, ← map_mul]
  rw [h]

@[simp, grind =]
theorem psQPochhammer_zero_left (q : K) (k : ℕ) : psQPochhammer 0 q k = 1 := by
  induction k with
  | zero => simp
  | succ k ih => simp [psQPochhammer_succ, ih]

/-- Constant coefficient of `psQPochhammer a q k` is $1$. -/
@[simp, grind =]
theorem constantCoeff_psQPochhammer (a q : K) (k : ℕ) :
    PowerSeries.constantCoeff (psQPochhammer a q k) = 1 := by
  induction k with
  | zero => simp [psQPochhammer]
  | succ k ih =>
    rw [psQPochhammer, TauCeti.qPochhammer_succ, map_mul, ← psQPochhammer, ih]
    simp

/-- `psQPochhammer a q k` is a unit in `PowerSeries K`. -/
theorem isUnit_psQPochhammer (a q : K) (k : ℕ) : IsUnit (psQPochhammer a q k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp

/-- Formal $q$-Pochhammer shift identity for $\mathrm{e}_q(t) = \mathrm{e}_q(t, 1)$:
$\mathrm{e}_q(q^k z t) = ((1 - q) z t; q)_k \mathrm{e}_q(z t)$ in `PowerSeries K`. -/
theorem rescale_q_pow_littleQExpSeries {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (z : K) (k : ℕ) :
    PowerSeries.rescale (q ^ k * z) (deformedQExpSeries q 1) =
      psQPochhammer ((1 - q) * z) q k * PowerSeries.rescale z (deformedQExpSeries q 1) := by
  have hstep : ∀ w : K,
      PowerSeries.rescale (q * w) (deformedQExpSeries q 1) =
        (1 - PowerSeries.C ((1 - q) * w) * PowerSeries.X) *
          PowerSeries.rescale w (deformedQExpSeries q 1) := by
    intro w
    ext n
    rcases n with _ | m
    · rw [PowerSeries.coeff_zero_eq_constantCoeff]
      simp only [map_mul, map_sub, map_one, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_X, mul_zero, sub_zero, one_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero,
        coeff_deformedQExpSeries]
    · rw [PowerSeries.coeff_rescale, coeff_deformedQExpSeries, one_pow, sub_mul, one_mul,
        map_sub, PowerSeries.coeff_rescale, coeff_deformedQExpSeries, one_pow, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale,
        coeff_deformedQExpSeries, one_pow, QAnalogue.qFactorial_succ]
      have h1q : (1 - q) * QAnalogue.qInt q (m + 1) = 1 - q ^ (m + 1) :=
        QAnalogue.one_sub_mul_qInt q (m + 1)
      rw [pow_succ q m] at h1q
      have hqint_ne : QAnalogue.qInt q (m + 1) ≠ 0 := fun h0 ↦
        hq (m + 1) (by rw [QAnalogue.qFactorial_succ, h0, mul_zero])
      rw [mul_pow q w (m + 1), pow_succ w m, pow_succ q m]
      field_simp [hq m, hqint_ne]
      linear_combination (w ^ m * w) * h1q
  induction k with
  | zero => simp [psQPochhammer]
  | succ k ih =>
    rw [pow_succ' q k, mul_assoc q (q ^ k) z, hstep (q ^ k * z), ih]
    simp only [psQPochhammer, TauCeti.qPochhammer_succ]
    have hcoeff : PowerSeries.C ((1 - q) * (q ^ k * z)) * PowerSeries.X =
        PowerSeries.C ((1 - q) * z) * PowerSeries.X * PowerSeries.C q ^ k := by
      rw [← map_pow, mul_right_comm _ PowerSeries.X, ← map_mul]
      congr 2
      ring
    rw [hcoeff]
    ring

/-- Formal $q$-Pochhammer shift identity for $\mathrm{E}_q(t) = \mathrm{e}_q(t, q)$:
$\mathrm{E}_q(z t) = (-(1 - q) z t; q)_k \mathrm{E}_q(q^k z t)$ in `PowerSeries K`. -/
theorem rescale_bigQExpSeries_eq_mul_q_pow {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (z : K) (k : ℕ) :
    PowerSeries.rescale z (deformedQExpSeries q q) =
      psQPochhammer (-((1 - q) * z)) q k *
        PowerSeries.rescale (q ^ k * z) (deformedQExpSeries q q) := by
  have hstep : ∀ w : K,
      PowerSeries.rescale w (deformedQExpSeries q q) =
        (1 - PowerSeries.C (-((1 - q) * w)) * PowerSeries.X) *
          PowerSeries.rescale (q * w) (deformedQExpSeries q q) := by
    intro w
    ext n
    rcases n with _ | m
    · rw [PowerSeries.coeff_zero_eq_constantCoeff]
      simp only [map_mul, map_sub, map_one, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_X, mul_zero, sub_zero, one_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero,
        coeff_deformedQExpSeries]
    · rw [PowerSeries.coeff_rescale, coeff_deformedQExpSeries, sub_mul, one_mul, map_sub,
        PowerSeries.coeff_rescale, coeff_deformedQExpSeries, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale,
        coeff_deformedQExpSeries, QAnalogue.qFactorial_succ]
      have hch : (m + 1).choose 2 = m.choose 2 + m := by
        rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, add_comm]
      have h1q : (1 - q) * QAnalogue.qInt q (m + 1) = 1 - q ^ (m + 1) :=
        QAnalogue.one_sub_mul_qInt q (m + 1)
      have hqint_ne : QAnalogue.qInt q (m + 1) ≠ 0 := fun h0 ↦
        hq (m + 1) (by rw [QAnalogue.qFactorial_succ, h0, mul_zero])
      rw [hch, pow_add q (m.choose 2) m, mul_pow q w (m + 1), mul_pow q w m, pow_succ w m,
        pow_succ q m]
      field_simp [hq m, hqint_ne]
      linear_combination -(w ^ m * w * q ^ m.choose 2 * q ^ m) * h1q +
        (w ^ m * w * q ^ m.choose 2 * q) * (pow_add q m m).symm
  induction k with
  | zero => simp [psQPochhammer]
  | succ k ih =>
    rw [ih, hstep (q ^ k * z), pow_succ' q k, mul_assoc q (q ^ k) z]
    simp only [psQPochhammer, TauCeti.qPochhammer_succ]
    have hcoeff : PowerSeries.C (-((1 - q) * (q ^ k * z))) * PowerSeries.X =
        PowerSeries.C (-((1 - q) * z)) * PowerSeries.X * PowerSeries.C q ^ k := by
      rw [← map_pow, mul_right_comm _ PowerSeries.X, ← map_mul]
      congr 2
      ring
    rw [hcoeff]
    ring

end FieldQCalculus

end Papers.arxiv_2505_22500
