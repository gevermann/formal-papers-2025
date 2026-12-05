module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hyunseok Lee,
   Kyo-Shin Hwang, "Degenerate Euler- Seidel Method for degenerate Bernoulli, Euler, and
   Genocchi polynomials", arXiv:2512.20078 (v1), https://arxiv.org/abs/2512.20078. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.HeterogeneousStirling
public import PaperLib.NumberTheory.BernoulliPolynomial.DegenerateBernoulli
public import PaperLib.NumberTheory.BernoulliPolynomial.DegenerateEuler
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi

/-!
# Degenerate Bernoulli, Euler, and Genocchi Polynomials

This module formalizes endpoint difference equations, triangular recurrences, Bernoulli--Genocchi
bridges, degenerate Genocchi generating series and polynomial evaluations, and classical
$\lambda \to 0$ limits for degenerate Bernoulli, Euler, and Genocchi numbers and polynomials over
commutative $\mathbb{Q}$-algebras and $\mathbb{R}$, building directly on the canonical carriers
`Bernoulli.degenerateBernoulli`, `Bernoulli.degenerateBernoulliNum`,
`PowerSeries.degenerateEulerPoly`, `Polynomial.degenerateEuler`, and
`Bernoulli.degenerateEulerNumber`.

## Main declarations

- `Papers.arxiv_2512_20078.degenerateBernoulli_one_sub`,
  `Papers.arxiv_2512_20078.sum_choose_degenerateDescFactorial_mul_degenerateBernoulli_sub`:
  endpoint difference identity and triangular recurrence for degenerate Bernoulli numbers
- `Papers.arxiv_2512_20078.eval_degenerateEuler_eq_sum_choose`,
  `Papers.arxiv_2512_20078.degenerateEuler_one_add`,
  `Papers.arxiv_2512_20078.sum_choose_degenerateDescFactorial_mul_degenerateEuler`,
  `Papers.arxiv_2512_20078.degenerateEulerNumber_eq_sub_sum`: binomial expansion, endpoint sum
  identity, and triangular recurrence on `Polynomial.degenerateEuler` and
  `Bernoulli.degenerateEulerNumber`
- `Papers.arxiv_2512_20078.degenerateGenocchiNumberSeries`,
  `Papers.arxiv_2512_20078.degenerateGenocchiSeries`,
  `Papers.arxiv_2512_20078.degenerateGenocchi`,
  `Papers.arxiv_2512_20078.degenerateGenocchiNum`: formal generating series, functional
  equations, binomial expansion, Bernoulli bridge
  $\mathcal{G}_{n,\lambda} = 2(\beta_{n,\lambda} - 2^n \beta_{n,\lambda/2})$, umbral recurrence,
  and classical specialization
- `Papers.arxiv_2512_20078.tendsto_degenerateBernoulli_zero`,
  `Papers.arxiv_2512_20078.tendsto_degenerateEuler_zero`,
  `Papers.arxiv_2512_20078.tendsto_degenerateGenocchi_zero`: classical $\lambda \to 0$ limits

## Source correspondence

Source: `arXiv:2512.20078`
(`No.12_Degenerate_Euler-Seidel_matheod_for_degnerate_Bernoulli_and_Euler_polynomials.tex`,
`arXiv:2512.20078v1`):
- Equations `\eqref{1}`--`\eqref{6}`: canonical `degenerateDescFactorial`, `PowerSeries.degExp`,
  `Real.degenerateExp`, `Bernoulli.degenerateBernoulli`, `PowerSeries.degenerateEulerPoly`,
  `Polynomial.degenerateEuler`, `Bernoulli.degenerateEulerNumber`,
  `eval_degenerateEuler_eq_sum_choose`
- Equations `\eqref{7}`--`\eqref{10}`: `degenerateGenocchiSeries`, `degenerateGenocchi`,
  `degenerateGenocchiNum`, `degenerateGenocchi_eq_sum_choose`,
  `degenerateGenocchiNumberSeries_eq_two_mul_sub`, `degenerateGenocchiNum_eq_two_mul_sub`
- Equations `\eqref{16}`--`\eqref{17}`, `\eqref{19}`--`\eqref{20}`, `\eqref{22}`--`\eqref{23}`:
  endpoint identities and triangular recurrences for degenerate Bernoulli, Euler, and Genocchi
- Remark 3.6: `tendsto_degenerateBernoulli_zero`, `tendsto_degenerateEuler_zero`,
  `tendsto_degenerateGenocchi_zero`
-/

public section

namespace Papers.arxiv_2512_20078

open Combinatorics Finset Filter Topology
open scoped PowerSeries

/-! ### Degenerate Bernoulli endpoint and triangular identities -/

section DegenerateBernoulliIdentities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Triangular recurrence
$\sum_{k=0}^n \binom{n}{k} (1)_{n-k,\lambda} \beta_{k,\lambda} - \beta_{n,\lambda} =
\delta_{1,n}$. -/
theorem sum_choose_degenerateDescFactorial_mul_degenerateBernoulli_sub (lam : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (n.choose k : R) * degenerateDescFactorial lam 1 (n - k) *
        Bernoulli.degenerateBernoulliNum lam k) -
      Bernoulli.degenerateBernoulliNum lam n = if n = 1 then 1 else 0 := by
  cases n with
  | zero => simp [Bernoulli.degenerateBernoulliNum_zero]
  | succ m =>
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      degenerateDescFactorial_zero, one_mul, add_sub_cancel_right]
    have hrec := Bernoulli.sum_choose_degenerateDescFactorial_mul_degenerateBernoulli lam 0 m
    simp_rw [← Bernoulli.degenerateBernoulliNum_def] at hrec
    rw [hrec]
    cases m with
    | zero => simp
    | succ k => rw [degenerateDescFactorial_zero_arg_succ, mul_zero]; simp

/-- Endpoint difference identity $\beta_{n,\lambda}(1) - \beta_{n,\lambda} = \delta_{1,n}$. -/
theorem degenerateBernoulli_one_sub (lam : R) (n : ℕ) :
    Bernoulli.degenerateBernoulli lam 1 n - Bernoulli.degenerateBernoulliNum lam n =
      if n = 1 then 1 else 0 := by
  rw [Bernoulli.degenerateBernoulli_eq_sum_choose]
  exact sum_choose_degenerateDescFactorial_mul_degenerateBernoulli_sub lam n

end DegenerateBernoulliIdentities

/-! ### Degenerate Euler endpoint and triangular identities -/

section DegenerateEulerIdentities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Binomial expansion of degenerate Euler polynomials:
$\mathcal{E}_{n,\lambda}(x) = \sum_{k=0}^n \binom{n}{k} \mathcal{E}_{k,\lambda}
(x)_{n-k,\lambda}$. -/
theorem eval_degenerateEuler_eq_sum_choose (lam x : R) (n : ℕ) :
    (Polynomial.degenerateEuler lam n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * Bernoulli.degenerateEulerNumber lam k *
          degenerateDescFactorial lam x (n - k) := by
  rw [Polynomial.eval_degenerateEuler, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.add_sub_cancel, Nat.choose_symm hkn, Nat.sub_sub_self hkn]

/-- Endpoint sum identity $\mathcal{E}_{n,\lambda}(1) + \mathcal{E}_{n,\lambda} = 2\delta_{0,n}$. -/
theorem degenerateEuler_one_add (lam : R) (n : ℕ) :
    (Polynomial.degenerateEuler lam n).eval 1 + Bernoulli.degenerateEulerNumber lam n =
      if n = 0 then 2 else 0 := by
  have h := Polynomial.eval_degenerateEuler_add_one_add lam 0 n
  rw [zero_add, Polynomial.eval_zero_degenerateEuler] at h
  cases n with
  | zero => simpa using h
  | succ m => simp [h]

/-- Triangular recurrence $\sum_{k=0}^n \binom{n}{k} (1)_{n-k,\lambda} \mathcal{E}_{k,\lambda} +
\mathcal{E}_{n,\lambda} = 2\delta_{0,n}$. -/
theorem sum_choose_degenerateDescFactorial_mul_degenerateEuler (lam : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (n.choose k : R) * degenerateDescFactorial lam 1 (n - k) *
        Bernoulli.degenerateEulerNumber lam k) +
      Bernoulli.degenerateEulerNumber lam n = if n = 0 then 2 else 0 := by
  have h1 := eval_degenerateEuler_eq_sum_choose lam 1 n
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * Bernoulli.degenerateEulerNumber lam k *
          degenerateDescFactorial lam 1 (n - k) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateDescFactorial lam 1 (n - k) *
          Bernoulli.degenerateEulerNumber lam k :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← hsum, ← h1]
  exact degenerateEuler_one_add lam n

/-- Recursive step expressing $\mathcal{E}_{n,\lambda}$ from lower-degree degenerate Euler
numbers. -/
theorem degenerateEulerNumber_eq_sub_sum (lam : R) (n : ℕ) :
    Bernoulli.degenerateEulerNumber lam n =
      (if n = 0 then 1 else 0) -
        algebraMap ℚ R (1 / 2) *
          ∑ k ∈ Finset.range n,
            (n.choose k : R) * degenerateDescFactorial lam 1 (n - k) *
              Bernoulli.degenerateEulerNumber lam k := by
  have h := sum_choose_degenerateDescFactorial_mul_degenerateEuler lam n
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    degenerateDescFactorial_zero, one_mul] at h
  have hhalf : algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, ← map_one (algebraMap ℚ R)]; congr 1; norm_num
  have hrhs : algebraMap ℚ R (1 / 2) * (if n = 0 then (2 : R) else 0) =
      if n = 0 then 1 else 0 := by
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]; exact hhalf
    · simp [hn]
  have hmul := congr_arg (algebraMap ℚ R (1 / 2) * ·) h
  rw [mul_add, mul_add, hrhs] at hmul
  linear_combination hmul - Bernoulli.degenerateEulerNumber lam n * hhalf

end DegenerateEulerIdentities

/-! ### Degenerate Genocchi numbers and polynomials -/

section DegenerateGenocchi

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma algebraMap_factorial_mul_inv_eq {n k : ℕ} (hkn : k ≤ n) :
    algebraMap ℚ R (n.factorial : ℚ) * algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
        algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹) =
      (n.choose k : R) := by
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [← map_mul, ← map_mul, ← map_natCast (algebraMap ℚ R)]
  congr 1; field_simp [hk0, hnk0]; linarith

/-- Addition law for degenerate Euler generating series:
$\mathcal{E}_\lambda(x + y, X) = \mathcal{E}_\lambda(x, X)\,e_\lambda^y(X)$. -/
theorem degenerateEulerPoly_add (lam x y : R) :
    PowerSeries.degenerateEulerPoly lam (x + y) =
      PowerSeries.degenerateEulerPoly lam x * PowerSeries.degExp lam y := by
  rw [PowerSeries.degenerateEulerPoly_eq_mul_degExp lam (x + y), PowerSeries.degExp_add,
    ← mul_assoc, ← PowerSeries.degenerateEulerPoly_eq_mul_degExp]

/-- Formal generating power series
$\sum_{n=0}^\infty \mathcal{G}_{n,\lambda} \frac{X^n}{n!} = \frac{2X}{e_\lambda^1(X) + 1}
\in R\llbracket X \rrbracket$ of the degenerate Genocchi numbers over a commutative
$\mathbb{Q}$-algebra $R$. -/
noncomputable def degenerateGenocchiNumberSeries (lam : R) : R⟦X⟧ :=
  PowerSeries.X * PowerSeries.degenerateEulerPoly lam 0

/-- Definitional formula for `degenerateGenocchiNumberSeries`. -/
theorem degenerateGenocchiNumberSeries_def (lam : R) :
    degenerateGenocchiNumberSeries lam =
      PowerSeries.X * PowerSeries.degenerateEulerPoly lam 0 := by rfl

/-- Constant term of `degenerateGenocchiNumberSeries lam` equals $0$. -/
@[simp, grind =]
theorem constantCoeff_degenerateGenocchiNumberSeries (lam : R) :
    PowerSeries.constantCoeff (degenerateGenocchiNumberSeries lam) = 0 := by
  rw [degenerateGenocchiNumberSeries_def, map_mul, PowerSeries.constantCoeff_X, zero_mul]

/-- Generating functional equation $(e_\lambda^1(X) + 1)\,\mathcal{G}_\lambda(X) = 2X$ in
$R\llbracket X \rrbracket$. -/
theorem degExp_add_one_mul_degenerateGenocchiNumberSeries (lam : R) :
    (PowerSeries.degExp lam 1 + 1) * degenerateGenocchiNumberSeries lam =
      (2 : R⟦X⟧) * PowerSeries.X := by
  rw [degenerateGenocchiNumberSeries_def, ← mul_assoc, mul_comm (PowerSeries.degExp lam 1 + 1),
    mul_assoc, PowerSeries.degExp_add_one_mul_degenerateEulerPoly_zero, mul_comm]

/-- Formal exponential generating power series
$\sum_{n=0}^\infty \mathcal{G}_{n,\lambda}(x) \frac{X^n}{n!} =
\frac{2X}{e_\lambda^1(X) + 1} e_\lambda^x(X) \in R\llbracket X \rrbracket$ of the degenerate
Genocchi polynomials evaluated at $x \in R$. -/
noncomputable def degenerateGenocchiSeries (lam x : R) : R⟦X⟧ :=
  degenerateGenocchiNumberSeries lam * PowerSeries.degExp lam x

/-- Definitional formula for `degenerateGenocchiSeries`. -/
theorem degenerateGenocchiSeries_def (lam x : R) :
    degenerateGenocchiSeries lam x =
      degenerateGenocchiNumberSeries lam * PowerSeries.degExp lam x := by rfl

/-- Relation $\mathcal{G}_\lambda(x, X) = X\,\mathcal{E}_\lambda(x, X)$. -/
theorem degenerateGenocchiSeries_eq_X_mul_degenerateEulerPoly (lam x : R) :
    degenerateGenocchiSeries lam x = PowerSeries.X * PowerSeries.degenerateEulerPoly lam x := by
  rw [degenerateGenocchiSeries_def, degenerateGenocchiNumberSeries_def, mul_assoc,
    ← PowerSeries.degenerateEulerPoly_eq_mul_degExp]

/-- Constant term of `degenerateGenocchiSeries lam x` equals $0$. -/
@[simp, grind =]
theorem constantCoeff_degenerateGenocchiSeries (lam x : R) :
    PowerSeries.constantCoeff (degenerateGenocchiSeries lam x) = 0 := by
  rw [degenerateGenocchiSeries_def, map_mul, constantCoeff_degenerateGenocchiNumberSeries,
    zero_mul]

/-- Specialization of `degenerateGenocchiSeries` at $x = 0$ recovers
`degenerateGenocchiNumberSeries`. -/
theorem degenerateGenocchiSeries_zero_right (lam : R) :
    degenerateGenocchiSeries lam 0 = degenerateGenocchiNumberSeries lam := by
  rw [degenerateGenocchiSeries_def, PowerSeries.degExp_zero_right, mul_one]

/-- Addition law $\mathcal{G}_\lambda(x + y, X) = \mathcal{G}_\lambda(x, X)\,e_\lambda^y(X)$. -/
theorem degenerateGenocchiSeries_add (lam x y : R) :
    degenerateGenocchiSeries lam (x + y) =
      degenerateGenocchiSeries lam x * PowerSeries.degExp lam y := by
  rw [degenerateGenocchiSeries_def, PowerSeries.degExp_add, ← mul_assoc,
    ← degenerateGenocchiSeries_def]

/-- Generating functional equation
$(e_\lambda^1(X) + 1)\,\mathcal{G}_\lambda(x, X) = 2 X e_\lambda^x(X)$ in
$R\llbracket X \rrbracket$. -/
theorem degExp_add_one_mul_degenerateGenocchiSeries (lam x : R) :
    (PowerSeries.degExp lam 1 + 1) * degenerateGenocchiSeries lam x =
      (2 : R⟦X⟧) * PowerSeries.X * PowerSeries.degExp lam x := by
  rw [degenerateGenocchiSeries_def, ← mul_assoc, degExp_add_one_mul_degenerateGenocchiNumberSeries]

/-- Difference equation $\mathcal{G}_\lambda(x + 1, X) + \mathcal{G}_\lambda(x, X) =
2 X e_\lambda^x(X)$ in $R\llbracket X \rrbracket$. -/
theorem degenerateGenocchiSeries_add_one_add (lam x : R) :
    degenerateGenocchiSeries lam (x + 1) + degenerateGenocchiSeries lam x =
      (2 : R⟦X⟧) * PowerSeries.X * PowerSeries.degExp lam x := by
  rw [degenerateGenocchiSeries_add, mul_comm (degenerateGenocchiSeries lam x), ← add_one_mul,
    degExp_add_one_mul_degenerateGenocchiSeries]

/-- The $n$-th degenerate Genocchi polynomial $\mathcal{G}_{n,\lambda}(x)$ evaluated at
$(\lambda, x)$ in a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def degenerateGenocchi (lam x : R) (n : ℕ) : R :=
  algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n (degenerateGenocchiSeries lam x)

/-- Definitional formula for `degenerateGenocchi`. -/
theorem degenerateGenocchi_def (lam x : R) (n : ℕ) :
    degenerateGenocchi lam x n =
      algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n (degenerateGenocchiSeries lam x) := by
  rfl

/-- The $n$-th degenerate Genocchi number $\mathcal{G}_{n,\lambda} = \mathcal{G}_{n,\lambda}(0)$
in a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def degenerateGenocchiNum (lam : R) (n : ℕ) : R :=
  degenerateGenocchi lam 0 n

/-- Definitional formula for `degenerateGenocchiNum`. -/
theorem degenerateGenocchiNum_def (lam : R) (n : ℕ) :
    degenerateGenocchiNum lam n = degenerateGenocchi lam 0 n := by rfl

/-- Extracting the $n$-th coefficient of `degenerateGenocchiSeries lam x` yields
$(n!)^{-1} \mathcal{G}_{n,\lambda}(x)$. -/
@[simp, grind =]
theorem coeff_degenerateGenocchiSeries (lam x : R) (n : ℕ) :
    PowerSeries.coeff n (degenerateGenocchiSeries lam x) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * degenerateGenocchi lam x n := by
  rw [degenerateGenocchi_def, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

/-- Zeroth degenerate Genocchi polynomial: $\mathcal{G}_{0,\lambda}(x) = 0$. -/
@[simp, grind =]
theorem degenerateGenocchi_zero (lam x : R) : degenerateGenocchi lam x 0 = 0 := by
  rw [degenerateGenocchi_def, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_degenerateGenocchiSeries, mul_zero]

/-- Zeroth degenerate Genocchi number: $\mathcal{G}_{0,\lambda} = 0$. -/
@[simp, grind =]
theorem degenerateGenocchiNum_zero (lam : R) : degenerateGenocchiNum lam 0 = 0 := by
  rw [degenerateGenocchiNum_def, degenerateGenocchi_zero]

/-- Shift relation $\mathcal{G}_{n+1,\lambda}(x) = (n + 1)\,\mathcal{E}_{n,\lambda}(x)$. -/
theorem degenerateGenocchi_succ_eq_mul_degenerateEuler (lam x : R) (n : ℕ) :
    degenerateGenocchi lam x (n + 1) =
      ((n : R) + 1) * (Polynomial.degenerateEuler lam n).eval x := by
  rw [degenerateGenocchi_def, degenerateGenocchiSeries_eq_X_mul_degenerateEulerPoly,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_degenerateEulerPoly, Algebra.smul_def,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, map_mul, mul_assoc,
    ← mul_assoc (algebraMap ℚ R (n.factorial : ℚ)), ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul,
    map_add, map_natCast, map_one]

/-- Shift relation $\mathcal{G}_{n+1,\lambda} = (n + 1)\,\mathcal{E}_{n,\lambda}$ on numbers. -/
theorem degenerateGenocchiNum_succ_eq_mul_degenerateEulerNumber (lam : R) (n : ℕ) :
    degenerateGenocchiNum lam (n + 1) = ((n : R) + 1) * Bernoulli.degenerateEulerNumber lam n := by
  rw [degenerateGenocchiNum_def, degenerateGenocchi_succ_eq_mul_degenerateEuler,
    Polynomial.eval_zero_degenerateEuler]

/-- Binomial expansion of degenerate Genocchi polynomials:
$\mathcal{G}_{n,\lambda}(x) = \sum_{k=0}^n \binom{n}{k} \mathcal{G}_{k,\lambda}
(x)_{n-k,\lambda}$. -/
theorem degenerateGenocchi_eq_sum_choose (lam x : R) (n : ℕ) :
    degenerateGenocchi lam x n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateGenocchiNum lam k * degenerateDescFactorial lam x (n - k) := by
  rw [degenerateGenocchi_def, degenerateGenocchiSeries_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← degenerateGenocchiSeries_zero_right, coeff_degenerateGenocchiSeries,
    ← degenerateGenocchiNum_def, PowerSeries.coeff_degExp, Algebra.smul_def]
  have hfac := algebraMap_factorial_mul_inv_eq (R := R) hkn
  linear_combination degenerateGenocchiNum lam k * degenerateDescFactorial lam x (n - k) * hfac

/-- Addition formula for degenerate Genocchi polynomials:
$\mathcal{G}_{n,\lambda}(x + y) = \sum_{k=0}^n \binom{n}{k} \mathcal{G}_{k,\lambda}(x)
(y)_{n-k,\lambda}$. -/
theorem degenerateGenocchi_add (lam x y : R) (n : ℕ) :
    degenerateGenocchi lam (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateGenocchi lam x k * degenerateDescFactorial lam y (n - k) := by
  rw [degenerateGenocchi_def, degenerateGenocchiSeries_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_degenerateGenocchiSeries, PowerSeries.coeff_degExp, Algebra.smul_def]
  have hfac := algebraMap_factorial_mul_inv_eq (R := R) hkn
  linear_combination degenerateGenocchi lam x k * degenerateDescFactorial lam y (n - k) * hfac

/-- Difference identity $\mathcal{G}_{n,\lambda}(x + 1) + \mathcal{G}_{n,\lambda}(x) =
2 n (x)_{n - 1, \lambda}$. -/
theorem degenerateGenocchi_add_one_add (lam x : R) (n : ℕ) :
    degenerateGenocchi lam (x + 1) n + degenerateGenocchi lam x n =
      2 * (n : R) * degenerateDescFactorial lam x (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [degenerateGenocchi_succ_eq_mul_degenerateEuler,
      degenerateGenocchi_succ_eq_mul_degenerateEuler, ← mul_add,
      Polynomial.eval_degenerateEuler_add_one_add, Nat.add_sub_cancel, Nat.cast_add_one]
    ring

/-- Endpoint sum identity $\mathcal{G}_{n,\lambda}(1) + \mathcal{G}_{n,\lambda} = 2\delta_{1,n}$. -/
theorem degenerateGenocchi_one_add (lam : R) (n : ℕ) :
    degenerateGenocchi lam 1 n + degenerateGenocchiNum lam n = if n = 1 then 2 else 0 := by
  have h := degenerateGenocchi_add_one_add lam 0 n
  rw [zero_add, ← degenerateGenocchiNum_def] at h
  rcases n with _ | (_ | m)
  · simp
  · simpa using h
  · simp [h]

/-- Triangular recurrence $\sum_{k=0}^n \binom{n}{k} (1)_{n-k,\lambda} \mathcal{G}_{k,\lambda} +
\mathcal{G}_{n,\lambda} = 2\delta_{1,n}$. -/
theorem sum_choose_degenerateDescFactorial_mul_degenerateGenocchi (lam : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (n.choose k : R) * degenerateDescFactorial lam 1 (n - k) * degenerateGenocchiNum lam k) +
      degenerateGenocchiNum lam n = if n = 1 then 2 else 0 := by
  have h1 := degenerateGenocchi_eq_sum_choose lam 1 n
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateGenocchiNum lam k * degenerateDescFactorial lam 1 (n - k) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateDescFactorial lam 1 (n - k) * degenerateGenocchiNum lam k :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← hsum, ← h1]
  exact degenerateGenocchi_one_add lam n

private lemma degExp_one_sq_eq_rescale_two (lam : R) :
    PowerSeries.degExp lam 1 * PowerSeries.degExp lam 1 =
      PowerSeries.rescale (2 : R) (PowerSeries.degExp (algebraMap ℚ R (1 / 2) * lam) 1) := by
  rw [← PowerSeries.degExp_add]
  ext n
  rw [PowerSeries.coeff_degExp, PowerSeries.coeff_rescale, PowerSeries.coeff_degExp,
    Algebra.smul_def, Algebra.smul_def, mul_left_comm]
  congr 1
  have hhalf : (2 : R) * (algebraMap ℚ R (1 / 2) * lam) = lam := by
    have h21 : algebraMap ℚ R (OfNat.ofNat 2 * (1 / 2)) = 1 := by
      rw [← map_one (algebraMap ℚ R)]; congr 1; norm_num
    rw [← mul_assoc, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul, h21, one_mul]
  rw [show (1 : R) + 1 = 2 * 1 by ring]
  nth_rw 1 [← hhalf]
  exact (pow_mul_degenerateDescFactorial (2 : R) (algebraMap ℚ R (1 / 2) * lam) 1 n).symm

/-- Generating-series Bernoulli bridge
$\mathcal{G}_\lambda(X) = 2\bigl(\mathcal{B}_\lambda(X) -
\mathrm{rescale}_2(\mathcal{B}_{\lambda / 2}(X))\bigr)$ in $R\llbracket X \rrbracket$. -/
theorem degenerateGenocchiNumberSeries_eq_two_mul_sub (lam : R) :
    degenerateGenocchiNumberSeries lam =
      (2 : R⟦X⟧) * (PowerSeries.degenerateBernoulliNumberSeries lam -
        PowerSeries.rescale (2 : R)
          (PowerSeries.degenerateBernoulliNumberSeries (algebraMap ℚ R (1 / 2) * lam))) := by
  set B₁ := PowerSeries.degenerateBernoulliNumberSeries lam
  set B₂ := PowerSeries.rescale (2 : R)
    (PowerSeries.degenerateBernoulliNumberSeries (algebraMap ℚ R (1 / 2) * lam))
  have hB₁ : B₁ * (PowerSeries.degExp lam 1 - 1) = PowerSeries.X :=
    PowerSeries.degenerateBernoulliNumberSeries_mul_degExp_sub_one lam
  have hB₂_raw := congr_arg (PowerSeries.rescale (2 : R))
    (PowerSeries.degenerateBernoulliNumberSeries_mul_degExp_sub_one
      (algebraMap ℚ R (1 / 2) * lam))
  rw [map_mul, map_sub, map_one, PowerSeries.rescale_X, ← degExp_one_sq_eq_rescale_two,
    map_ofNat PowerSeries.C 2,
    show PowerSeries.degExp lam 1 * PowerSeries.degExp lam 1 - 1 =
      (PowerSeries.degExp lam 1 - 1) * (PowerSeries.degExp lam 1 + 1) by ring] at hB₂_raw
  have hprod :
      (PowerSeries.degExp lam 1 - 1) *
        ((PowerSeries.degExp lam 1 + 1) * ((2 : R⟦X⟧) * (B₁ - B₂))) =
      (PowerSeries.degExp lam 1 - 1) * ((2 : R⟦X⟧) * PowerSeries.X) := by
    calc
      _ = (2 : R⟦X⟧) * ((B₁ * (PowerSeries.degExp lam 1 - 1)) * (PowerSeries.degExp lam 1 + 1) -
            B₂ * ((PowerSeries.degExp lam 1 - 1) * (PowerSeries.degExp lam 1 + 1))) := by ring
      _ = (2 : R⟦X⟧) * (PowerSeries.X * (PowerSeries.degExp lam 1 + 1) -
            (2 : R⟦X⟧) * PowerSeries.X) := by rw [hB₁, hB₂_raw]
      _ = _ := by ring
  have hshift : (PowerSeries.degExp lam 1 + 1) * ((2 : R⟦X⟧) * (B₁ - B₂)) =
      (2 : R⟦X⟧) * PowerSeries.X := by
    rw [← PowerSeries.X_mul_degExpShift, mul_assoc PowerSeries.X, mul_assoc PowerSeries.X] at hprod
    have hX := PowerSeries.X_mul_inj.mp hprod
    have hmul := congr_arg (B₁ * ·) hX
    have hinv : B₁ * PowerSeries.degExpShift lam = 1 :=
      PowerSeries.degenerateBernoulliNumberSeries_mul_degExpShift lam
    rw [← mul_assoc B₁, hinv, one_mul, ← mul_assoc B₁, hinv, one_mul] at hmul
    exact hmul
  have hu : IsUnit (PowerSeries.degExp lam 1 + 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_degExp,
      PowerSeries.constantCoeff_one, one_add_one_eq_two, ← map_ofNat (algebraMap ℚ R) 2]
    exact (IsUnit.mk0 (2 : ℚ) (by norm_num)).map (algebraMap ℚ R)
  exact hu.mul_left_cancel
    ((degExp_add_one_mul_degenerateGenocchiNumberSeries lam).trans hshift.symm)

/-- Bernoulli bridge for degenerate Genocchi numbers:
$\mathcal{G}_{n,\lambda} = 2\bigl(\beta_{n,\lambda} - 2^n \beta_{n,\lambda/2}\bigr)$. -/
theorem degenerateGenocchiNum_eq_two_mul_sub (lam : R) (n : ℕ) :
    degenerateGenocchiNum lam n =
      2 * (Bernoulli.degenerateBernoulliNum lam n -
        (2 : R) ^ n * Bernoulli.degenerateBernoulliNum (algebraMap ℚ R (1 / 2) * lam) n) := by
  have h := congr_arg (fun f ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n f)
    (degenerateGenocchiNumberSeries_eq_two_mul_sub lam)
  rw [← degenerateGenocchiSeries_zero_right, ← degenerateGenocchi_def, ← degenerateGenocchiNum_def,
    PowerSeries.coeff_ofNat_mul, map_sub, PowerSeries.coeff_rescale,
    ← PowerSeries.degenerateBernoulliSeries_zero_right, PowerSeries.coeff_degenerateBernoulliSeries,
    ← Bernoulli.degenerateBernoulliNum_def,
    ← PowerSeries.degenerateBernoulliSeries_zero_right, PowerSeries.coeff_degenerateBernoulliSeries,
    ← Bernoulli.degenerateBernoulliNum_def] at h
  have hfac : algebraMap ℚ R (n.factorial : ℚ) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  linear_combination h +
    2 * (Bernoulli.degenerateBernoulliNum lam n -
      (2 : R) ^ n * Bernoulli.degenerateBernoulliNum (algebraMap ℚ R (1 / 2) * lam) n) * hfac

/-- At $\lambda = 0$, `degenerateGenocchi` specializes to the classical Genocchi polynomial
evaluation $G_n(x)$. -/
theorem degenerateGenocchi_zero_left (x : R) (n : ℕ) :
    degenerateGenocchi (0 : R) x n = Polynomial.aeval x (Polynomial.genocchi n) := by
  have huniq : degenerateGenocchiSeries (0 : R) x = PowerSeries.genocchiPoly x := by
    have h1 : (PowerSeries.exp R + 1) * degenerateGenocchiSeries (0 : R) x =
        (2 : R⟦X⟧) * PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp R) := by
      simpa [PowerSeries.degExp_zero_left, PowerSeries.rescale_one] using
        degExp_add_one_mul_degenerateGenocchiSeries (0 : R) x
    have h2 : (PowerSeries.exp R + 1) * PowerSeries.genocchiPoly x =
        (2 : R⟦X⟧) * PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp R) := by
      simpa [nsmul_eq_mul] using PowerSeries.exp_add_one_mul_genocchiPoly x
    have hu : IsUnit (PowerSeries.exp R + 1) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_exp,
        PowerSeries.constantCoeff_one, one_add_one_eq_two, ← map_ofNat (algebraMap ℚ R) 2]
      exact (IsUnit.mk0 (2 : ℚ) (by norm_num)).map (algebraMap ℚ R)
    exact hu.mul_left_cancel (h1.trans h2.symm)
  rw [degenerateGenocchi_def, huniq, PowerSeries.coeff_genocchiPoly, Algebra.smul_def, ← mul_assoc,
    ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

/-- At $\lambda = 0$, `degenerateGenocchiNum` specializes to the classical Genocchi number $G_n$. -/
theorem degenerateGenocchiNum_zero_left (n : ℕ) :
    degenerateGenocchiNum (0 : R) n = algebraMap ℚ R (genocchiNumber n) := by
  rw [degenerateGenocchiNum_def, degenerateGenocchi_zero_left, ← Polynomial.eval_map_algebraMap,
    Polynomial.eval_zero_map, Polynomial.eval_genocchi_zero]

end DegenerateGenocchi

/-! ### Real continuity and classical $\lambda \to 0$ limits -/

section RealLimits

private lemma continuous_degenerateDescFactorial (x : ℝ) (n : ℕ) :
    Continuous (fun lam : ℝ ↦ degenerateDescFactorial lam x n) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp_rw [degenerateDescFactorial_succ]
    exact ih.mul (continuous_const.sub (continuous_const.mul continuous_id))

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of $\lambda \mapsto \mathcal{E}_{n,\lambda}$ on $\mathbb{R}$. -/
theorem continuous_degenerateEulerNumber (n : ℕ) :
    Continuous (fun lam : ℝ ↦ Bernoulli.degenerateEulerNumber lam n) := by
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  have heq : (fun lam : ℝ ↦ Bernoulli.degenerateEulerNumber lam n) =
      fun lam : ℝ ↦ (if n = 0 then (1 : ℝ) else 0) -
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range n,
          (n.choose k : ℝ) * degenerateDescFactorial lam 1 (n - k) *
            Bernoulli.degenerateEulerNumber lam k := by
    ext lam; rw [degenerateEulerNumber_eq_sub_sum]; norm_num
  rw [heq]
  refine continuous_const.sub (continuous_const.mul (continuous_sum_finset _ _ fun k hk ↦ ?_))
  exact (continuous_const.mul (continuous_degenerateDescFactorial 1 (n - k))).mul
    (ih k (Finset.mem_range.mp hk))

/-- Continuity of $\lambda \mapsto \mathcal{E}_{n,\lambda}(x)$ on $\mathbb{R}$. -/
theorem continuous_eval_degenerateEuler (x : ℝ) (n : ℕ) :
    Continuous (fun lam : ℝ ↦ (Polynomial.degenerateEuler lam n).eval x) := by
  have heq : (fun lam : ℝ ↦ (Polynomial.degenerateEuler lam n).eval x) =
      fun lam : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * Bernoulli.degenerateEulerNumber lam k *
          degenerateDescFactorial lam x (n - k) := by
    ext lam; exact eval_degenerateEuler_eq_sum_choose lam x n
  rw [heq]
  exact continuous_sum_finset _ _ fun k _ ↦
    (continuous_const.mul (continuous_degenerateEulerNumber k)).mul
      (continuous_degenerateDescFactorial x (n - k))

/-- Classical limit $\lim_{\lambda \to 0} \beta_{n,\lambda}(x) = B_n(x)$ on $\mathbb{R}$. -/
theorem tendsto_degenerateBernoulli_zero (x : ℝ) (n : ℕ) :
    Tendsto (fun lam : ℝ ↦ Bernoulli.degenerateBernoulli lam x n) (𝓝 0)
      (𝓝 (Polynomial.aeval x (Polynomial.bernoulli n))) :=
  Real.tendsto_degenerateBernoulli_zero x n

/-- Classical limit $\lim_{\lambda \to 0} \mathcal{E}_{n,\lambda}(x) = E_n(x)$ on $\mathbb{R}$. -/
theorem tendsto_degenerateEuler_zero (x : ℝ) (n : ℕ) :
    Tendsto (fun lam : ℝ ↦ (Polynomial.degenerateEuler lam n).eval x) (𝓝 0)
      (𝓝 (Polynomial.aeval x (Polynomial.euler n))) := by
  have h0 : (Polynomial.degenerateEuler (0 : ℝ) n).eval x =
      Polynomial.aeval x (Polynomial.euler n) := by
    rw [Polynomial.degenerateEuler_zero_left, Polynomial.eval_map_algebraMap]
  simpa [h0] using (continuous_eval_degenerateEuler x n).tendsto 0

/-- Continuity of $\lambda \mapsto \mathcal{G}_{n,\lambda}(x)$ on $\mathbb{R}$. -/
theorem continuous_degenerateGenocchi (x : ℝ) (n : ℕ) :
    Continuous (fun lam : ℝ ↦ degenerateGenocchi lam x n) := by
  cases n with
  | zero => simp [continuous_const]
  | succ m =>
    have heq : (fun lam : ℝ ↦ degenerateGenocchi lam x (m + 1)) =
        fun lam : ℝ ↦ ((m : ℝ) + 1) * (Polynomial.degenerateEuler lam m).eval x := by
      ext lam; exact degenerateGenocchi_succ_eq_mul_degenerateEuler lam x m
    rw [heq]
    exact continuous_const.mul (continuous_eval_degenerateEuler x m)

/-- Classical limit $\lim_{\lambda \to 0} \mathcal{G}_{n,\lambda}(x) = G_n(x)$ on $\mathbb{R}$. -/
theorem tendsto_degenerateGenocchi_zero (x : ℝ) (n : ℕ) :
    Tendsto (fun lam : ℝ ↦ degenerateGenocchi lam x n) (𝓝 0)
      (𝓝 (Polynomial.aeval x (Polynomial.genocchi n))) := by
  simpa [degenerateGenocchi_zero_left] using (continuous_degenerateGenocchi x n).tendsto 0

end RealLimits

end Papers.arxiv_2512_20078
