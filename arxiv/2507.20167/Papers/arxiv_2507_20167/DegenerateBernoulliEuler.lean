module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Degenerate
   Sheffer-type polynomials and degenerate Sheffer polynomials associated with a random variable",
   arXiv:2507.20167, https://arxiv.org/abs/2507.20167. Original paper copyright (c) 2025 Taekyun Kim
   and Dae San Kim, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or arXiv is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.DegenerateBernoulli
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import Mathlib.Analysis.Calculus.DSlope

import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Degenerate Euler Polynomials and Explicit Bernoulli/Euler Numbers

Formalization of Section 1 (Eqs. (1)–(6)) and the first-order parts of Section 2
(Eqs. (7)–(10) and explicit low-degree formulas $\beta_{0..5,\lambda}$ and
$\mathcal{E}_{0..5,\lambda}$) of Taekyun Kim and Dae San Kim, *Degenerate Sheffer-type polynomials
and degenerate Sheffer polynomials associated with a random variable*
(`TK_Kim_136.tex`, `arXiv:2507.20167`).

## Main declarations

- **Degenerate Euler generating series & API**: `degExpHalfShift`,
  `degenerateEulerNumberSeries`, `degenerateEulerSeries`,
  `degenerateEuler`, `degenerateEulerNum`, `map_degenerateEuler`,
  `map_degenerateEulerNum`, `degenerateEuler_eq_sum_choose`,
  `degenerateEuler_add`, `degenerateEuler_add_one_add`,
  `degenerateEulerNum_add_one_add_self`, `degenerateEuler_eq_sub_sum`,
  `degenerateEuler_zero_left`.
- **Explicit Bernoulli and Euler numbers**: `degenerateBernoulli_one_sub_self_eq_ite`,
  `degenerateBernoulliNum_three` through `degenerateBernoulliNum_five`,
  `degenerateEulerNum_one` through `degenerateEulerNum_five`.
- **Real continuity, $\lambda \to 0$ limit, and analytic generating function**:
  `continuous_degenerateEuler`, `tendsto_degenerateEuler_zero`,
  `tendsto_degenerateEulerNum_zero`, `degenerateEulerGenFun`,
  `analyticAt_degenerateEulerGenFun_zero`, `eventually_hasSum_degenerateEuler`.

## Source correspondence

- **Section 1, Eqs. (1)–(6) (`lines 103–144`)**:
  `degenerateDescFactorial_add`, `Real.degenerateExp`, `tendsto_degenerateExp_zero`,
  `Real.hasSum_degenerateExp` (`PaperLib.Combinatorics.Enumerative.DegenerateStirling`);
  `degenerateBernoulli`, `degenerateBernoulli_eq_sum_choose`,
  `tendsto_degenerateBernoulli_zero`, `Real.eventually_hasSum_degenerateBernoulli_ne_zero`
  (`PaperLib.NumberTheory.BernoulliPolynomial.DegenerateBernoulli`);
  `degenerateEuler`, `degenerateEulerNum`, `degenerateEuler_eq_sum_choose`,
  `degenerateEuler_zero_left`, `tendsto_degenerateEuler_zero`,
  `eventually_hasSum_degenerateEuler`.
- **Section 2, Eqs. (7)–(10) and explicit evaluations (`lines 167–200`)**:
  `degenerateBernoulli_eq_sum_choose`,
  `degenerateBernoulli_one_sub_self_eq_ite`, `degenerateBernoulliNum_zero`..
  `degenerateBernoulliNum_five`, `degenerateEuler_eq_sum_choose`,
  `degenerateEulerNum_add_one_add_self`, `degenerateEulerNum_zero`..
  `degenerateEulerNum_five`.
-/

namespace Papers.arxiv_2507_20167

@[expose] public section

open Finset Polynomial Bernoulli RingHom
open scoped Polynomial PowerSeries Topology

private lemma ratCast_mul_factorial_inv_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {n k : ℕ} (hkn : k ≤ n) :
    algebraMap ℚ R (n.factorial : ℚ) * algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
        algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹) = (n.choose k : R) := by
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [← map_mul, ← map_mul, ← map_natCast (algebraMap ℚ R)]
  congr 1; field_simp [hk0, hnk0]; linarith

/-! ### Degenerate Euler numbers, polynomials, and shifted half-exponential -/

section DegenerateEulerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The shifted degenerate Euler denominator series
$\frac{e_\lambda^1(X) + 1}{2} = 1 + \frac{1}{2} \sum_{n=1}^{\infty} \frac{(1)_{n,\lambda}}{n!} X^n
\in R\llbracket X \rrbracket$, with constant term $1$. -/
noncomputable def degExpHalfShift (lam : R) : R⟦X⟧ :=
  (1 / 2 : ℚ) • (PowerSeries.degExp lam 1 + 1)

/-- Definitional formula for `degExpHalfShift`. -/
theorem degExpHalfShift_def (lam : R) :
    degExpHalfShift lam = (1 / 2 : ℚ) • (PowerSeries.degExp lam 1 + 1) := rfl

@[simp, grind =]
theorem coeff_degExpHalfShift_zero (lam : R) :
    PowerSeries.coeff 0 (degExpHalfShift lam) = 1 := by
  rw [degExpHalfShift_def, PowerSeries.coeff_smul, map_add,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_degExp,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_one,
    one_add_one_eq_two, Algebra.smul_def, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
  norm_num

@[simp, grind =]
theorem coeff_degExpHalfShift_succ (lam : R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (degExpHalfShift lam) =
      algebraMap ℚ R (1 / 2 : ℚ) *
        (algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * degenerateDescFactorial lam 1 (n + 1)) := by
  rw [degExpHalfShift_def, PowerSeries.coeff_smul, map_add, PowerSeries.coeff_degExp,
    PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), add_zero, Algebra.smul_def,
    Algebra.smul_def]

@[simp, grind =]
theorem constantCoeff_degExpHalfShift (lam : R) :
    PowerSeries.constantCoeff (degExpHalfShift lam) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_degExpHalfShift_zero]

@[simp]
theorem two_mul_degExpHalfShift (lam : R) :
    (2 : R⟦X⟧) * degExpHalfShift lam = PowerSeries.degExp lam 1 + 1 := by
  ext n
  rw [degExpHalfShift_def, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_smul, Algebra.smul_def,
    ← mul_assoc, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
  norm_num

@[simp]
theorem map_degExpHalfShift {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (lam : R) :
    PowerSeries.map f (degExpHalfShift lam) = degExpHalfShift (f lam) := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_map, coeff_degExpHalfShift_zero, coeff_degExpHalfShift_zero, map_one]
  | succ n =>
    rw [PowerSeries.coeff_map, coeff_degExpHalfShift_succ, coeff_degExpHalfShift_succ,
      map_mul, map_mul, RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap,
      map_degenerateDescFactorial, map_one]

/-- Formal exponential generating series
$\sum_{n=0}^{\infty} \frac{\mathcal{E}_{n,\lambda}}{n!} X^n \in R\llbracket X \rrbracket$
of the degenerate Euler numbers. -/
noncomputable def degenerateEulerNumberSeries (lam : R) : R⟦X⟧ :=
  PowerSeries.invOfUnit (degExpHalfShift lam) 1

/-- Definitional formula for `degenerateEulerNumberSeries`. -/
theorem degenerateEulerNumberSeries_def (lam : R) :
    degenerateEulerNumberSeries lam = PowerSeries.invOfUnit (degExpHalfShift lam) 1 := rfl

@[simp]
theorem constantCoeff_degenerateEulerNumberSeries (lam : R) :
    PowerSeries.constantCoeff (degenerateEulerNumberSeries lam) = 1 := by
  rw [degenerateEulerNumberSeries_def, PowerSeries.constantCoeff_invOfUnit]
  simp

/-- Inverse product relation for `degenerateEulerNumberSeries`:
$\mathcal{E}_\lambda(X) \cdot \frac{e_\lambda^1(X) + 1}{2} = 1$. -/
theorem degenerateEulerNumberSeries_mul_degExpHalfShift (lam : R) :
    degenerateEulerNumberSeries lam * degExpHalfShift lam = 1 :=
  PowerSeries.invOfUnit_mul (degExpHalfShift lam) 1 (by simp)

/-- Functional equation $\mathcal{E}_\lambda(X) \cdot (e_\lambda^1(X) + 1) = 2$ in
$R\llbracket X \rrbracket$. -/
theorem degenerateEulerNumberSeries_mul_degExp_add_one (lam : R) :
    degenerateEulerNumberSeries lam * (PowerSeries.degExp lam 1 + 1) = 2 := by
  rw [← two_mul_degExpHalfShift, mul_left_comm, degenerateEulerNumberSeries_mul_degExpHalfShift,
    mul_one]

@[simp]
theorem map_degenerateEulerNumberSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) :
    PowerSeries.map f (degenerateEulerNumberSeries lam) =
      degenerateEulerNumberSeries (f lam) := by
  have hmul : PowerSeries.map f (degenerateEulerNumberSeries lam) *
      degExpHalfShift (f lam) = 1 := by
    rw [← map_degExpHalfShift, ← map_mul, degenerateEulerNumberSeries_mul_degExpHalfShift, map_one]
  calc
    PowerSeries.map f (degenerateEulerNumberSeries lam)
        = PowerSeries.map f (degenerateEulerNumberSeries lam) *
            (degExpHalfShift (f lam) * degenerateEulerNumberSeries (f lam)) := by
          rw [mul_comm (degExpHalfShift _), degenerateEulerNumberSeries_mul_degExpHalfShift,
            mul_one]
    _ = (PowerSeries.map f (degenerateEulerNumberSeries lam) * degExpHalfShift (f lam)) *
          degenerateEulerNumberSeries (f lam) := by ring
    _ = degenerateEulerNumberSeries (f lam) := by rw [hmul, one_mul]

/-- Formal exponential generating series
$\sum_{n=0}^{\infty} \frac{\mathcal{E}_{n,\lambda}(x)}{n!} X^n \in R\llbracket X \rrbracket$
of the degenerate Euler polynomials evaluated at $x \in R$. -/
noncomputable def degenerateEulerSeries (lam x : R) : R⟦X⟧ :=
  degenerateEulerNumberSeries lam * PowerSeries.degExp lam x

/-- Definitional formula for `degenerateEulerSeries`. -/
theorem degenerateEulerSeries_def (lam x : R) :
    degenerateEulerSeries lam x = degenerateEulerNumberSeries lam * PowerSeries.degExp lam x := rfl

@[simp]
theorem constantCoeff_degenerateEulerSeries (lam x : R) :
    PowerSeries.constantCoeff (degenerateEulerSeries lam x) = 1 := by
  rw [degenerateEulerSeries_def, map_mul, constantCoeff_degenerateEulerNumberSeries,
    PowerSeries.constantCoeff_degExp, mul_one]

/-- Functional equation $\mathcal{E}_\lambda(x, X) \cdot (e_\lambda^1(X) + 1) = 2 e_\lambda^x(X)$
in $R\llbracket X \rrbracket$. -/
theorem degenerateEulerSeries_mul_degExp_add_one (lam x : R) :
    degenerateEulerSeries lam x * (PowerSeries.degExp lam 1 + 1) =
      2 * PowerSeries.degExp lam x := by
  rw [degenerateEulerSeries_def, mul_right_comm, degenerateEulerNumberSeries_mul_degExp_add_one]

@[simp]
theorem map_degenerateEulerSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam x : R) :
    PowerSeries.map f (degenerateEulerSeries lam x) = degenerateEulerSeries (f lam) (f x) := by
  rw [degenerateEulerSeries_def, degenerateEulerSeries_def, map_mul,
    map_degenerateEulerNumberSeries, PowerSeries.map_degExp]

theorem degenerateEulerSeries_zero_right (lam : R) :
    degenerateEulerSeries lam 0 = degenerateEulerNumberSeries lam := by
  rw [degenerateEulerSeries_def, PowerSeries.degExp_zero_right, mul_one]

theorem degenerateEulerSeries_add (lam x y : R) :
    degenerateEulerSeries lam (x + y) = degenerateEulerSeries lam x * PowerSeries.degExp lam y := by
  rw [degenerateEulerSeries_def, PowerSeries.degExp_add, ← mul_assoc, ← degenerateEulerSeries_def]

end DegenerateEulerSeries


section DegenerateEulerAPI

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $n$-th degenerate Euler polynomial $\mathcal{E}_{n,\lambda}(x)$ evaluated at
$(\lambda, x)$ in a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def degenerateEuler (lam x : R) (n : ℕ) : R :=
  algebraMap ℚ R (n.factorial : ℚ) *
    PowerSeries.coeff n (degenerateEulerSeries lam x)

/-- Definitional formula for `degenerateEuler`. -/
theorem degenerateEuler_def (lam x : R) (n : ℕ) :
    degenerateEuler lam x n =
      algebraMap ℚ R (n.factorial : ℚ) *
        PowerSeries.coeff n (degenerateEulerSeries lam x) := rfl

/-- The $n$-th degenerate Euler number $\mathcal{E}_{n,\lambda} = \mathcal{E}_{n,\lambda}(0)$. -/
noncomputable def degenerateEulerNum (lam : R) (n : ℕ) : R :=
  degenerateEuler lam 0 n

/-- Definitional formula for `degenerateEulerNum`. -/
theorem degenerateEulerNum_def (lam : R) (n : ℕ) :
    degenerateEulerNum lam n = degenerateEuler lam 0 n := rfl

end DegenerateEulerAPI


section EulerRingHomMaps

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`degenerateEuler`. -/
theorem map_degenerateEuler (f : R →+* S) (lam x : R) (n : ℕ) :
    f (degenerateEuler lam x n) = degenerateEuler (f lam) (f x) n := by
  rw [degenerateEuler_def, degenerateEuler_def, map_mul, RingHom.map_rat_algebraMap,
    ← PowerSeries.coeff_map, map_degenerateEulerSeries]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`degenerateEulerNum`. -/
theorem map_degenerateEulerNum (f : R →+* S) (lam : R) (n : ℕ) :
    f (degenerateEulerNum lam n) = degenerateEulerNum (f lam) n := by
  rw [degenerateEulerNum_def, degenerateEulerNum_def, map_degenerateEuler f, map_zero]

end EulerRingHomMaps

section DegenerateEulerIdentities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

@[simp, grind =]
theorem coeff_degenerateEulerSeries (lam x : R) (n : ℕ) :
    PowerSeries.coeff n (degenerateEulerSeries lam x) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * degenerateEuler lam x n := by
  rw [degenerateEuler_def, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]


@[simp, grind =]
theorem degenerateEuler_zero (lam x : R) : degenerateEuler lam x 0 = 1 := by
  rw [degenerateEuler_def, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_degenerateEulerSeries]
  simp

@[simp, grind =]
theorem degenerateEulerNum_zero (lam : R) : degenerateEulerNum lam 0 = 1 := by
  rw [degenerateEulerNum_def, degenerateEuler_zero]

/-- Appell expansion of degenerate Euler polynomials (Eqs. (6), (9)):
$\mathcal{E}_{n,\lambda}(x) = \sum_{k=0}^n \binom{n}{k} \mathcal{E}_{k,\lambda}
(x)_{n-k,\lambda}$. -/
theorem degenerateEuler_eq_sum_choose (lam x : R) (n : ℕ) :
    degenerateEuler lam x n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateDescFactorial lam x (n - k) * degenerateEulerNum lam k := by
  rw [degenerateEuler_def, degenerateEulerSeries_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← degenerateEulerSeries_zero_right, coeff_degenerateEulerSeries,
    ← degenerateEulerNum_def, PowerSeries.coeff_degExp, Algebra.smul_def]
  have hfac := ratCast_mul_factorial_inv_eq (R := R) hkn
  linear_combination degenerateDescFactorial lam x (n - k) * degenerateEulerNum lam k * hfac

/-- Addition identity for degenerate Euler polynomials:
$\mathcal{E}_{n,\lambda}(x + y) = \sum_{k=0}^n \binom{n}{k} \mathcal{E}_{k,\lambda}(x)
(y)_{n-k,\lambda}$. -/
theorem degenerateEuler_add (lam x y : R) (n : ℕ) :
    degenerateEuler lam (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateDescFactorial lam y (n - k) * degenerateEuler lam x k := by
  rw [degenerateEuler_def, degenerateEulerSeries_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_degenerateEulerSeries, PowerSeries.coeff_degExp, Algebra.smul_def]
  have hfac := ratCast_mul_factorial_inv_eq (R := R) hkn
  linear_combination degenerateDescFactorial lam y (n - k) * degenerateEuler lam x k * hfac

/-- Defining difference equation for degenerate Euler polynomials:
$\mathcal{E}_{n,\lambda}(x + 1) + \mathcal{E}_{n,\lambda}(x) = 2 (x)_{n,\lambda}$. -/
theorem degenerateEuler_add_one_add (lam x : R) (n : ℕ) :
    degenerateEuler lam (x + 1) n + degenerateEuler lam x n =
      2 * degenerateDescFactorial lam x n := by
  have hps : degenerateEulerSeries lam (x + 1) +
      degenerateEulerSeries lam x = 2 * PowerSeries.degExp lam x := by
    rw [degenerateEulerSeries_add, ← mul_add_one,
      degenerateEulerSeries_mul_degExp_add_one]
  have hc := congr_arg (fun F ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n F) hps
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [map_add, mul_add, ← degenerateEuler_def, ← degenerateEuler_def,
    PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_degExp, Algebra.smul_def] at hc
  calc
    degenerateEuler lam (x + 1) n + degenerateEuler lam x n
        = algebraMap ℚ R (n.factorial : ℚ) *
            (2 * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degenerateDescFactorial lam x n)) := hc
    _ = 2 * (algebraMap ℚ R (n.factorial : ℚ) * algebraMap ℚ R (n.factorial : ℚ)⁻¹) *
          degenerateDescFactorial lam x n := by ring
    _ = 2 * degenerateDescFactorial lam x n := by
        rw [← map_mul, mul_inv_cancel₀ hn0, map_one, mul_one]

/-- Recurrence relation for degenerate Euler numbers (Eq. (10)):
$\sum_{k=0}^n \binom{n}{k} \mathcal{E}_{k,\lambda} (1)_{n-k,\lambda} + \mathcal{E}_{n,\lambda} =
\begin{cases} 2, & n = 0 \\ 0, & n \ne 0. \end{cases}$ -/
theorem degenerateEulerNum_add_one_add_self (lam : R) (n : ℕ) :
    degenerateEuler lam 1 n + degenerateEulerNum lam n = if n = 0 then 2 else 0 := by
  have h := degenerateEuler_add_one_add lam (0 : R) n
  rw [zero_add, ← degenerateEulerNum_def] at h
  cases n with
  | zero => simpa using h
  | succ n => simpa using h

/-- Recursive formula expressing $\mathcal{E}_{n,\lambda}(x)$ in terms of $(x)_{n,\lambda}$ and
$\mathcal{E}_{k,\lambda}(x)$ for $k < n$. -/
theorem degenerateEuler_eq_sub_sum (lam x : R) (n : ℕ) :
    degenerateEuler lam x n =
      degenerateDescFactorial lam x n -
        algebraMap ℚ R (1 / 2) *
          ∑ k ∈ Finset.range n,
            (n.choose k : R) * degenerateDescFactorial lam 1 (n - k) * degenerateEuler lam x k := by
  have hsum := degenerateEuler_add_one_add lam x n
  rw [degenerateEuler_add, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
    degenerateDescFactorial_zero, Nat.cast_one, one_mul, one_mul] at hsum
  have hhalf : algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have h2 : (2 : R) * degenerateEuler lam x n =
      2 * degenerateDescFactorial lam x n -
        ∑ k ∈ Finset.range n,
          (n.choose k : R) * degenerateDescFactorial lam 1 (n - k) * degenerateEuler lam x k := by
    linear_combination hsum
  calc
    degenerateEuler lam x n
        = algebraMap ℚ R (1 / 2) * ((2 : R) * degenerateEuler lam x n) := by
          rw [← mul_assoc, hhalf, one_mul]
    _ = algebraMap ℚ R (1 / 2) * (2 * degenerateDescFactorial lam x n -
          ∑ k ∈ Finset.range n, (n.choose k : R) * degenerateDescFactorial lam 1 (n - k) *
            degenerateEuler lam x k) := by
          rw [h2]
    _ = degenerateDescFactorial lam x n -
          algebraMap ℚ R (1 / 2) * ∑ k ∈ Finset.range n,
            (n.choose k : R) * degenerateDescFactorial lam 1 (n - k) * degenerateEuler lam x k := by
          rw [mul_sub, ← mul_assoc, hhalf, one_mul]

/-- At $\lambda = 0$, `degenerateEuler` specializes to the classical Euler polynomial
evaluation $E_n(x)$. -/
theorem degenerateEuler_zero_left (x : R) (n : ℕ) :
    degenerateEuler (0 : R) x n = Polynomial.aeval x (Polynomial.euler n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hdiff : Polynomial.aeval (x + 1) (Polynomial.euler n) +
        Polynomial.aeval x (Polynomial.euler n) = 2 * x ^ n :=
      Polynomial.aeval_euler_add_one_add n x
    rw [Polynomial.aeval_euler_add, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
      pow_zero, Nat.cast_one, one_mul, mul_one] at hdiff
    have heul : Polynomial.aeval x (Polynomial.euler n) =
        x ^ n - algebraMap ℚ R (1 / 2) * ∑ k ∈ Finset.range n,
          (n.choose k : R) * (1 : R) ^ (n - k) * Polynomial.aeval x (Polynomial.euler k) := by
      have hhalf : algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
        rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
      have h2 : (2 : R) * Polynomial.aeval x (Polynomial.euler n) = 2 * x ^ n -
          ∑ k ∈ Finset.range n, (n.choose k : R) * (1 : R) ^ (n - k) *
            Polynomial.aeval x (Polynomial.euler k) := by
        have hsum_congr :
            ∑ k ∈ Finset.range n, (n.choose k : R) * Polynomial.aeval x (Polynomial.euler k) *
              (1 : R) ^ (n - k) =
            ∑ k ∈ Finset.range n, (n.choose k : R) * (1 : R) ^ (n - k) *
              Polynomial.aeval x (Polynomial.euler k) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        linear_combination hdiff - hsum_congr
      calc
        Polynomial.aeval x (Polynomial.euler n)
            = algebraMap ℚ R (1 / 2) * ((2 : R) * Polynomial.aeval x (Polynomial.euler n)) := by
              rw [← mul_assoc, hhalf, one_mul]
        _ = _ := by rw [h2, mul_sub, ← mul_assoc, hhalf, one_mul]
    rw [degenerateEuler_eq_sub_sum, heul, degenerateDescFactorial_zero_left]
    congr 2
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [degenerateDescFactorial_zero_left, ih k (Finset.mem_range.mp hk)]


end DegenerateEulerIdentities

/-! ### Explicit evaluations of $\beta_{0..5,\lambda}$ and $\mathcal{E}_{0..5,\lambda}$ -/

section ExplicitLowDegreeEvaluations

private theorem degenerateBernoulliNum_succ_eq_sub_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (n : ℕ) :
    degenerateBernoulliNum lam (n + 1) =
      -∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (((n + 2).choose k : ℚ) / (n + 2 : ℚ)) *
          degenerateDescFactorial lam 1 (n + 2 - k) *
          degenerateBernoulliNum lam k := by
  rw [degenerateBernoulliNum_def, degenerateBernoulli_eq_sub_sum,
    degenerateDescFactorial_zero_arg_succ, zero_sub]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show n + 1 + 1 = n + 2 from rfl, ← degenerateBernoulliNum_def]
  congr 3; push_cast; ring

/-- Unit recurrence for Carlitz degenerate Bernoulli numbers (Eq. (8)):
$\beta_{n,\lambda}(1) - \beta_{n,\lambda} = \delta_{n,1}$. -/
theorem degenerateBernoulli_one_sub_self_eq_ite {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (n : ℕ) :
    degenerateBernoulli lam 1 n - degenerateBernoulliNum lam n =
      if n = 1 then 1 else 0 := by
  have hps : PowerSeries.degenerateBernoulliSeries lam 1 -
      PowerSeries.degenerateBernoulliNumberSeries lam = PowerSeries.X := by
    rw [PowerSeries.degenerateBernoulliSeries_def,
      ← mul_sub_one, PowerSeries.degenerateBernoulliNumberSeries_mul_degExp_sub_one]
  have hc := congr_arg (fun F ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n F) hps
  rw [map_sub, mul_sub, ← degenerateBernoulli_def,
    ← PowerSeries.degenerateBernoulliSeries_zero_right, ← degenerateBernoulli_def,
    ← degenerateBernoulliNum_def, PowerSeries.coeff_X] at hc
  split_ifs with hn
  · subst hn
    simpa only [Nat.factorial_one, Nat.cast_one, map_one, one_mul, ↓reduceIte, mul_one] using hc
  · rw [ite_eq_right hn, mul_zero] at hc; exact hc

private noncomputable def evalHom {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    ℚ[X] →+* R :=
  (Polynomial.aeval lam).toRingHom

private lemma evalHom_C {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (q : ℚ) :
    evalHom lam (C q) = algebraMap ℚ R q := by
  simp [evalHom]

private lemma evalHom_X {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    evalHom lam X = lam := by
  simp [evalHom]

private lemma evalHom_eval_rat (q : ℚ) (P : ℚ[X]) : evalHom q P = P.eval q := by
  simp [evalHom]

/-- $\beta_{3,\lambda} = -\frac{1}{4}\lambda + \frac{1}{4}\lambda^3$. -/
theorem degenerateBernoulliNum_three {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    degenerateBernoulliNum lam 3 =
      algebraMap ℚ R (-1 / 4) * lam + algebraMap ℚ R (1 / 4) * lam ^ 3 := by
  have hq : degenerateBernoulliNum (X : ℚ[X]) 3 =
      C (-1 / 4 : ℚ) * X + C (1 / 4 : ℚ) * X ^ 3 := by
    refine Polynomial.funext fun q ↦ ?_
    rw [← evalHom_eval_rat q, ← evalHom_eval_rat q, map_degenerateBernoulliNum (evalHom q) X 3,
      evalHom_X, degenerateBernoulliNum_succ_eq_sub_sum, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [degenerateBernoulliNum_zero, degenerateBernoulliNum_one,
      degenerateBernoulliNum_two, degenerateDescFactorial_def, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one,
      Nat.cast_ofNat, eq_ratCast, evalHom_C, evalHom_X, map_add, map_mul, map_pow]
    norm_num [Nat.choose]; ring
  have hev := congr_arg (evalHom lam) hq
  rw [map_degenerateBernoulliNum (evalHom lam) X 3, evalHom_X] at hev
  simpa only [map_add, map_mul, map_pow, evalHom_C, evalHom_X] using hev

/-- $\beta_{4,\lambda} = -\frac{1}{30} + \frac{2}{3}\lambda^2 - \frac{19}{30}\lambda^4$. -/
theorem degenerateBernoulliNum_four {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    degenerateBernoulliNum lam 4 =
      algebraMap ℚ R (-1 / 30) + algebraMap ℚ R (2 / 3) * lam ^ 2 -
        algebraMap ℚ R (19 / 30) * lam ^ 4 := by
  have hq : degenerateBernoulliNum (X : ℚ[X]) 4 =
      C (-1 / 30 : ℚ) + C (2 / 3 : ℚ) * X ^ 2 - C (19 / 30 : ℚ) * X ^ 4 := by
    refine Polynomial.funext fun q ↦ ?_
    rw [← evalHom_eval_rat q, ← evalHom_eval_rat q, map_degenerateBernoulliNum (evalHom q) X 4,
      evalHom_X, degenerateBernoulliNum_succ_eq_sub_sum, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [degenerateBernoulliNum_zero, degenerateBernoulliNum_one,
      degenerateBernoulliNum_two, degenerateBernoulliNum_three,
      degenerateDescFactorial_def, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one, Nat.cast_ofNat, eq_ratCast, evalHom_C,
      evalHom_X, map_add, map_sub, map_mul, map_pow]
    norm_num [Nat.choose]; ring
  have hev := congr_arg (evalHom lam) hq
  rw [map_degenerateBernoulliNum (evalHom lam) X 4, evalHom_X] at hev
  simpa only [map_add, map_sub, map_mul, map_pow, evalHom_C, evalHom_X] using hev

/-- $\beta_{5,\lambda} = \frac{1}{4}\lambda - \frac{5}{2}\lambda^3 + \frac{9}{4}\lambda^5$. -/
theorem degenerateBernoulliNum_five {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    degenerateBernoulliNum lam 5 =
      algebraMap ℚ R (1 / 4) * lam - algebraMap ℚ R (5 / 2) * lam ^ 3 +
        algebraMap ℚ R (9 / 4) * lam ^ 5 := by
  have hq : degenerateBernoulliNum (X : ℚ[X]) 5 =
      C (1 / 4 : ℚ) * X - C (5 / 2 : ℚ) * X ^ 3 + C (9 / 4 : ℚ) * X ^ 5 := by
    refine Polynomial.funext fun q ↦ ?_
    rw [← evalHom_eval_rat q, ← evalHom_eval_rat q, map_degenerateBernoulliNum (evalHom q) X 5,
      evalHom_X, degenerateBernoulliNum_succ_eq_sub_sum, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [degenerateBernoulliNum_zero, degenerateBernoulliNum_one,
      degenerateBernoulliNum_two, degenerateBernoulliNum_three,
      degenerateBernoulliNum_four, degenerateDescFactorial_def, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one,
      Nat.cast_ofNat, eq_ratCast, evalHom_C, evalHom_X, map_add, map_sub, map_mul, map_pow]
    norm_num [Nat.choose]; ring
  have hev := congr_arg (evalHom lam) hq
  rw [map_degenerateBernoulliNum (evalHom lam) X 5, evalHom_X] at hev
  simpa only [map_add, map_sub, map_mul, map_pow, evalHom_C, evalHom_X] using hev

private theorem degenerateEulerNum_succ_eq_sub_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (n : ℕ) :
    degenerateEulerNum lam (n + 1) =
      -(algebraMap ℚ R (1 / 2) * ∑ k ∈ Finset.range (n + 1),
        ((n + 1).choose k : R) * degenerateDescFactorial lam 1 (n + 1 - k) *
          degenerateEulerNum lam k) := by
  rw [degenerateEulerNum_def, degenerateEuler_eq_sub_sum,
    degenerateDescFactorial_zero_arg_succ, zero_sub]
  simp only [degenerateEulerNum_def]

/-- $\mathcal{E}_{1,\lambda} = -\frac{1}{2}$. -/
theorem degenerateEulerNum_one {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    degenerateEulerNum lam 1 = algebraMap ℚ R (-1 / 2) := by
  rw [degenerateEulerNum_succ_eq_sub_sum, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.sub_zero, degenerateEulerNum_zero, Nat.cast_one,
    mul_one]
  rw [degenerateDescFactorial_one, mul_one, mul_one, ← map_neg]
  congr 1; norm_num

/-- $\mathcal{E}_{2,\lambda} = \frac{1}{2}\lambda$. -/
theorem degenerateEulerNum_two {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    degenerateEulerNum lam 2 = algebraMap ℚ R (1 / 2) * lam := by
  have hq : degenerateEulerNum (X : ℚ[X]) 2 = C (1 / 2 : ℚ) * X := by
    refine Polynomial.funext fun q ↦ ?_
    rw [← evalHom_eval_rat q, ← evalHom_eval_rat q, map_degenerateEulerNum (evalHom q) X 2,
      evalHom_X, degenerateEulerNum_succ_eq_sub_sum, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [degenerateEulerNum_zero, degenerateEulerNum_one,
      degenerateDescFactorial_def, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one, eq_ratCast, evalHom_C, evalHom_X, map_mul]
    norm_num [Nat.choose]; ring
  have hev := congr_arg (evalHom lam) hq
  rw [map_degenerateEulerNum (evalHom lam) X 2, evalHom_X] at hev
  simpa only [map_mul, evalHom_C, evalHom_X] using hev

/-- $\mathcal{E}_{3,\lambda} = \frac{1}{4} - \lambda^2$. -/
theorem degenerateEulerNum_three {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    degenerateEulerNum lam 3 = algebraMap ℚ R (1 / 4) - lam ^ 2 := by
  have hq : degenerateEulerNum (X : ℚ[X]) 3 = C (1 / 4 : ℚ) - X ^ 2 := by
    refine Polynomial.funext fun q ↦ ?_
    rw [← evalHom_eval_rat q, ← evalHom_eval_rat q, map_degenerateEulerNum (evalHom q) X 3,
      evalHom_X, degenerateEulerNum_succ_eq_sub_sum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [degenerateEulerNum_zero, degenerateEulerNum_one,
      degenerateEulerNum_two, degenerateDescFactorial_def, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one,
      Nat.cast_ofNat, eq_ratCast, evalHom_C, evalHom_X, map_sub, map_pow]
    norm_num [Nat.choose]; ring
  have hev := congr_arg (evalHom lam) hq
  rw [map_degenerateEulerNum (evalHom lam) X 3, evalHom_X] at hev
  simpa only [map_sub, map_pow, evalHom_C, evalHom_X] using hev

/-- $\mathcal{E}_{4,\lambda} = -\frac{3}{2}\lambda + 3\lambda^3$. -/
theorem degenerateEulerNum_four {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    degenerateEulerNum lam 4 =
      algebraMap ℚ R (-3 / 2) * lam + (3 : R) * lam ^ 3 := by
  have hq : degenerateEulerNum (X : ℚ[X]) 4 =
      C (-3 / 2 : ℚ) * X + C (3 : ℚ) * X ^ 3 := by
    refine Polynomial.funext fun q ↦ ?_
    rw [← evalHom_eval_rat q, ← evalHom_eval_rat q, map_degenerateEulerNum (evalHom q) X 4,
      evalHom_X, degenerateEulerNum_succ_eq_sub_sum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [degenerateEulerNum_zero, degenerateEulerNum_one,
      degenerateEulerNum_two, degenerateEulerNum_three, degenerateDescFactorial_def,
      Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, zero_mul, sub_zero,
      Nat.cast_one, Nat.cast_ofNat, eq_ratCast, evalHom_C, evalHom_X, map_add, map_mul, map_pow]
    norm_num [Nat.choose]; ring
  have hev := congr_arg (evalHom lam) hq
  rw [map_degenerateEulerNum (evalHom lam) X 4, evalHom_X] at hev
  simpa only [map_add, map_mul, map_pow, evalHom_C, evalHom_X, map_ofNat] using hev

/-- $\mathcal{E}_{5,\lambda} = -\frac{1}{2} + \frac{35}{4}\lambda^2 - 12\lambda^4$. -/
theorem degenerateEulerNum_five {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    degenerateEulerNum lam 5 =
      algebraMap ℚ R (-1 / 2) + algebraMap ℚ R (35 / 4) * lam ^ 2 - (12 : R) * lam ^ 4 := by
  have hq : degenerateEulerNum (X : ℚ[X]) 5 =
      C (-1 / 2 : ℚ) + C (35 / 4 : ℚ) * X ^ 2 - C (12 : ℚ) * X ^ 4 := by
    refine Polynomial.funext fun q ↦ ?_
    rw [← evalHom_eval_rat q, ← evalHom_eval_rat q, map_degenerateEulerNum (evalHom q) X 5,
      evalHom_X, degenerateEulerNum_succ_eq_sub_sum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [degenerateEulerNum_zero, degenerateEulerNum_one,
      degenerateEulerNum_two, degenerateEulerNum_three, degenerateEulerNum_four,
      degenerateDescFactorial_def, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one, Nat.cast_ofNat, eq_ratCast, evalHom_C,
      evalHom_X, map_add, map_sub, map_mul, map_pow]
    norm_num [Nat.choose]; ring
  have hev := congr_arg (evalHom lam) hq
  rw [map_degenerateEulerNum (evalHom lam) X 5, evalHom_X] at hev
  simpa only [map_add, map_sub, map_mul, map_pow, evalHom_C, evalHom_X, map_ofNat] using hev

end ExplicitLowDegreeEvaluations

/-! ### Real continuity, classical limit, and analytic generating function for Euler polynomials -/


open Topology
open scoped NNReal ENNReal

private lemma continuous_degenerateDescFactorial (x : ℝ) (n : ℕ) :
    Continuous (fun lam : ℝ ↦ degenerateDescFactorial lam x n) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp_rw [degenerateDescFactorial_succ]
    exact ih.mul (continuous_const.sub (continuous_const.mul continuous_id))

/-- For fixed $x \in \mathbb{R}$ and $n \in \mathbb{N}$, the map
$\lambda \mapsto \mathcal{E}_{n,\lambda}(x)$ is continuous on $\mathbb{R}$. -/
theorem continuous_degenerateEuler (x : ℝ) (n : ℕ) :
    Continuous (fun lam : ℝ ↦ degenerateEuler lam x n) := by
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  have heq : (fun lam : ℝ ↦ degenerateEuler lam x n) =
      fun lam : ℝ ↦ degenerateDescFactorial lam x n -
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range n,
          (n.choose k : ℝ) * degenerateDescFactorial lam 1 (n - k) *
            degenerateEuler lam x k := by
    ext lam
    rw [degenerateEuler_eq_sub_sum, eq_ratCast]
    push_cast; rfl
  have hsum : ∀ m ≤ n, Continuous fun lam : ℝ ↦
      ∑ k ∈ Finset.range m,
        (n.choose k : ℝ) * degenerateDescFactorial lam 1 (n - k) *
          degenerateEuler lam x k := fun m hm ↦ by
    induction m with
    | zero => simp [continuous_const]
    | succ m ihm =>
      simp_rw [Finset.sum_range_succ]
      exact (ihm (Nat.le_of_succ_le hm)).add
        ((continuous_const.mul (continuous_degenerateDescFactorial 1 (n - m))).mul (ih m hm))
  rw [heq]
  exact (continuous_degenerateDescFactorial x n).sub
    (continuous_const.mul (hsum n le_rfl))

/-- Classical limit $\lim_{\lambda \to 0} \mathcal{E}_{n,\lambda}(x) = E_n(x)$ for every
$x \in \mathbb{R}$ and $n \in \mathbb{N}$ (Section 1). -/
theorem tendsto_degenerateEuler_zero (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateEuler lam x n) (𝓝 0)
      (𝓝 (Polynomial.aeval x (Polynomial.euler n))) := by
  simpa [degenerateEuler_zero_left] using (continuous_degenerateEuler x n).tendsto 0

/-- Classical limit $\lim_{\lambda \to 0} \mathcal{E}_{n,\lambda} = E_n(0)$ for every
$n \in \mathbb{N}$. -/
theorem tendsto_degenerateEulerNum_zero (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateEulerNum lam n) (𝓝 0)
      (𝓝 (Polynomial.aeval (0 : ℝ) (Polynomial.euler n))) := by
  simpa [degenerateEulerNum_def] using tendsto_degenerateEuler_zero 0 n

/-- The real exponential generating function of the degenerate Euler polynomials (Eq. (5)):
$\frac{2}{e_\lambda^1(t) + 1} e_\lambda^x(t)$. -/
noncomputable def degenerateEulerGenFun (lam x t : ℝ) : ℝ :=
  2 / (Real.degenerateExp lam 1 t + 1) * Real.degenerateExp lam x t

/-- Definitional formula for `degenerateEulerGenFun`. -/
theorem degenerateEulerGenFun_def (lam x t : ℝ) :
    degenerateEulerGenFun lam x t =
      2 / (Real.degenerateExp lam 1 t + 1) * Real.degenerateExp lam x t := rfl

@[simp, grind =]
theorem degenerateEulerGenFun_zero (lam x : ℝ) :
    degenerateEulerGenFun lam x 0 = 1 := by
  simp [degenerateEulerGenFun_def]; norm_num

private lemma abs_mul_lt_one_of_lt_inv_norm_add_one {lam t : ℝ} (ht : |t| < (|lam| + 1)⁻¹) :
    |lam * t| < 1 := by
  have hpos : 0 < |lam| + 1 := by positivity
  have hmul : (|lam| + 1) * |t| < 1 := calc
    (|lam| + 1) * |t| < (|lam| + 1) * (|lam| + 1)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hpos.ne'
  rw [abs_mul]
  nlinarith [abs_nonneg t]

private lemma hasFPowerSeriesOnBall_degenerateExp (lam x : ℝ) :
    HasFPowerSeriesOnBall (Real.degenerateExp lam x)
      (.ofScalars ℝ fun k ↦ degenerateDescFactorial lam x k / (k.factorial : ℝ))
      0 (((‖lam‖₊ + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  let r0 : ℝ≥0 := (‖lam‖₊ + 1)⁻¹
  let p := FormalMultilinearSeries.ofScalars ℝ
    fun k ↦ degenerateDescFactorial lam x k / (k.factorial : ℝ)
  have hr0_pos : (0 : ℝ≥0) < r0 := by dsimp only [r0]; positivity
  have hrad : (r0 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_real : (r : ℝ) < (|lam| + 1)⁻¹ := by
      simpa [r0, Real.norm_eq_abs] using (mod_cast hr : (r : ℝ) < r0)
    have hlt : |lam * (r : ℝ)| < 1 := abs_mul_lt_one_of_lt_inv_norm_add_one
      (by simpa [abs_of_nonneg r.coe_nonneg] using hr_real)
    have hnorm := (Real.hasSum_degenerateExp (x := x) hlt).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at hnorm
    refine p.le_radius_of_tendsto (l := 0) (hnorm.congr fun n ↦ ?_)
    dsimp only [p]
    simp only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_div, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg r.coe_nonneg n), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    ring
  refine ⟨hrad, ENNReal.coe_pos.mpr hr0_pos, fun {y} hy ↦ ?_⟩
  rw [zero_add]
  have hy_lt : |y| < (|lam| + 1)⁻¹ := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr0_pos)]
      at hy
    simpa [r0, coe_nnNorm, Real.norm_eq_abs] using hy
  have hlt := abs_mul_lt_one_of_lt_inv_norm_add_one hy_lt
  exact (Real.hasSum_degenerateExp hlt).congr_fun fun k ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; ring

private lemma taylorSeries_degenerateExp (lam x : ℝ) :
    TauCeti.taylorSeries (Real.degenerateExp lam x) 0 = PowerSeries.degExp lam x := by
  have hp := (hasFPowerSeriesOnBall_degenerateExp lam x).hasFPowerSeriesAt
  ext k
  rw [hp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_degExp,
    Algebra.smul_def, eq_ratCast]
  push_cast; ring

private lemma analyticAt_degenerateExpHalf (lam : ℝ) :
    AnalyticAt ℝ (fun t ↦ (Real.degenerateExp lam 1 t + 1) / 2) 0 ∧
      (Real.degenerateExp lam 1 0 + 1) / 2 = 1 ∧
      TauCeti.taylorSeries (fun t ↦ (Real.degenerateExp lam 1 t + 1) / 2) 0 =
        degExpHalfShift lam := by
  have ha1 := (hasFPowerSeriesOnBall_degenerateExp lam 1).analyticAt
  have hfun : (fun t : ℝ ↦ (Real.degenerateExp lam 1 t + 1) / 2) =
      (fun _ : ℝ ↦ (1 / 2 : ℝ)) * (Real.degenerateExp lam 1 + fun _ ↦ 1) := by
    ext t; simp [div_eq_mul_inv, mul_comm]
  have ha_half : AnalyticAt ℝ (fun t ↦ (Real.degenerateExp lam 1 t + 1) / 2) 0 := by
    rw [hfun]; exact analyticAt_const.mul (ha1.add analyticAt_const)
  have h0 : (Real.degenerateExp lam 1 0 + 1) / 2 = 1 := by norm_num
  refine ⟨ha_half, h0, ?_⟩
  have hadd :
      TauCeti.taylorSeries (fun t ↦ (Real.degenerateExp lam 1 t + 1) / 2) 0 =
        PowerSeries.C (1 / 2 : ℝ) * (PowerSeries.degExp lam 1 + 1) := by
    rw [hfun, TauCeti.taylorSeries_mul analyticAt_const (ha1.add analyticAt_const),
      TauCeti.taylorSeries_add ha1 analyticAt_const, TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_const, map_one, taylorSeries_degenerateExp]
  rw [hadd, degExpHalfShift_def, Algebra.smul_def,
    IsScalarTower.algebraMap_apply ℚ ℝ ℝ⟦X⟧, PowerSeries.algebraMap_eq]
  norm_num

private lemma taylorSeries_degenerateEulerGenFun (lam x : ℝ) :
    TauCeti.taylorSeries (degenerateEulerGenFun lam x) 0 =
      degenerateEulerSeries lam x := by
  obtain ⟨ha_h, hh0, hth⟩ := analyticAt_degenerateExpHalf lam
  have ha_inv : AnalyticAt ℝ (fun t ↦ ((Real.degenerateExp lam 1 t + 1) / 2)⁻¹) 0 :=
    ha_h.inv (by rw [hh0]; exact one_ne_zero)
  have hev : (fun t ↦ ((Real.degenerateExp lam 1 t + 1) / 2)⁻¹ *
      ((Real.degenerateExp lam 1 t + 1) / 2)) =ᶠ[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    filter_upwards [ha_h.continuousAt.eventually_ne (by rw [hh0]; exact one_ne_zero)] with t ht
    exact inv_mul_cancel₀ ht
  have hprod :
      TauCeti.taylorSeries (fun t ↦ ((Real.degenerateExp lam 1 t + 1) / 2)⁻¹) 0 *
          TauCeti.taylorSeries (fun t ↦ (Real.degenerateExp lam 1 t + 1) / 2) 0 = 1 := by
    have hmul : (fun t ↦ ((Real.degenerateExp lam 1 t + 1) / 2)⁻¹) *
        (fun t ↦ (Real.degenerateExp lam 1 t + 1) / 2) =ᶠ[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := hev
    rw [← TauCeti.taylorSeries_mul ha_inv ha_h, TauCeti.taylorSeries_congr hmul,
      TauCeti.taylorSeries_const, map_one]
  have hts_inv :
      TauCeti.taylorSeries (fun t ↦ ((Real.degenerateExp lam 1 t + 1) / 2)⁻¹) 0 =
        degenerateEulerNumberSeries lam := by
    have hmul := congr_arg (· * degenerateEulerNumberSeries lam) hprod
    rw [hth, mul_assoc, mul_comm (degExpHalfShift lam),
      degenerateEulerNumberSeries_mul_degExpHalfShift, mul_one, one_mul] at hmul
    exact hmul
  have heq : degenerateEulerGenFun lam x =
      (fun t ↦ ((Real.degenerateExp lam 1 t + 1) / 2)⁻¹) * Real.degenerateExp lam x := by
    ext t
    simp only [degenerateEulerGenFun_def, Pi.mul_apply, inv_div]
  rw [heq, TauCeti.taylorSeries_mul ha_inv (hasFPowerSeriesOnBall_degenerateExp lam x).analyticAt,
    hts_inv, taylorSeries_degenerateExp, degenerateEulerSeries_def]

/-- For all $\lambda, x \in \mathbb{R}$, the generating function
$t \mapsto \frac{2}{e_\lambda^1(t) + 1} e_\lambda^x(t)$ is real analytic at $t = 0$. -/
theorem analyticAt_degenerateEulerGenFun_zero (lam x : ℝ) :
    AnalyticAt ℝ (degenerateEulerGenFun lam x) 0 := by
  obtain ⟨ha_h, hh0, _⟩ := analyticAt_degenerateExpHalf lam
  have heq : degenerateEulerGenFun lam x =
      (fun t ↦ ((Real.degenerateExp lam 1 t + 1) / 2)⁻¹) * Real.degenerateExp lam x := by
    ext t
    simp only [degenerateEulerGenFun_def, Pi.mul_apply, inv_div]
  rw [heq]
  exact (ha_h.inv (by rw [hh0]; exact one_ne_zero)).mul
    (hasFPowerSeriesOnBall_degenerateExp lam x).analyticAt

/-- Convergent Taylor expansion of `degenerateEulerGenFun` around $t = 0$ (Eq. (5)):
there exists $r > 0$ such that for all $|t| < r$,
$\sum_{n=0}^\infty \mathcal{E}_{n,\lambda}(x) \frac{t^n}{n!} =
\frac{2}{e_\lambda^1(t) + 1} e_\lambda^x(t)$. -/
theorem eventually_hasSum_degenerateEuler (lam x : ℝ) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun n : ℕ ↦ degenerateEuler lam x n * t ^ n / (n.factorial : ℝ))
        (2 / (Real.degenerateExp lam 1 t + 1) * Real.degenerateExp lam x t) := by
  obtain ⟨p, r, hp⟩ := analyticAt_degenerateEulerGenFun_zero lam x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Metric.eball_mem_nhds (0 : ℝ) hp.r_pos)
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have ht_mem : t ∈ Metric.eball (0 : ℝ) r :=
    hball (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  have hs := hp.hasSum ht_mem
  rw [zero_add] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ← hp.hasFPowerSeriesAt.coeff_taylorSeries,
    taylorSeries_degenerateEulerGenFun, coeff_degenerateEulerSeries, eq_ratCast]
  push_cast; ring



/-- Non-vacuity and $\lambda$-separation witness on $\mathbb{Q}$,
$\mathbb{Q}\llbracket X \rrbracket$, and $\mathbb{R}$ for degenerate Euler and explicit
low-degree Bernoulli numbers. -/
theorem exists_degenerateEuler_witness :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧
      degenerateEulerNum (2 : ℚ) 2 = 1 ∧
      degenerateEulerNum (0 : ℚ) 2 = 0 ∧
      degenerateEulerNum (2 : ℚ) 3 = -15 / 4 ∧
      degenerateEulerNum (2 : ℝ) 2 = 1 ∧
      degenerateBernoulliNum (2 : ℚ) 3 = 3 / 2 ∧
      degenerateBernoulliNum (0 : ℚ) 3 = 0 ∧
      degenerateEulerSeries (2 : ℚ) 0 ≠
        degenerateEulerSeries (0 : ℚ) 0 := by
  have he2 : degenerateEulerNum (2 : ℚ) 2 = 1 := by
    rw [degenerateEulerNum_two]; norm_num
  have he0 : degenerateEulerNum (0 : ℚ) 2 = 0 := by
    rw [degenerateEulerNum_two]; norm_num
  have hps : degenerateEulerSeries (2 : ℚ) 0 ≠
      degenerateEulerSeries (0 : ℚ) 0 := fun h ↦ by
    have hc := congr_arg (PowerSeries.coeff 2) h
    rw [coeff_degenerateEulerSeries, coeff_degenerateEulerSeries,
      ← degenerateEulerNum_def, ← degenerateEulerNum_def, he2, he0] at hc
    norm_num at hc
  refine ⟨inferInstance, inferInstance, he2, he0,
    by rw [degenerateEulerNum_three]; norm_num,
    by rw [degenerateEulerNum_two, eq_ratCast]; norm_num,
    by rw [degenerateBernoulliNum_three]; norm_num,
    by rw [degenerateBernoulliNum_three]; norm_num, hps⟩


end

end Papers.arxiv_2507_20167
