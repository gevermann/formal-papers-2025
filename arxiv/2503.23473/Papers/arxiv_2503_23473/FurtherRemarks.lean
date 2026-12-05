module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Heterogeneous
   Stirling numbers and heterogeneous Bell polynomials", arXiv:2503.23473 (v1),
   https://arxiv.org/abs/2503.23473v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23473.Bell
public import Papers.arxiv_2503_23473.Generating
public import Papers.arxiv_2503_23473.Stirling
public import PaperLib.Combinatorics.Enumerative.RBell

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Heterogeneous $r$-Stirling Numbers and Heterogeneous $r$-Bell Polynomials

Formalization of the $r$-analogues and generating-function degree-shift identities in Section 3
("Further remarks") of Kim and Kim (`arXiv:2503.23473v1`):

- Heterogeneous $r$-Stirling numbers of the second kind $H_\lambda^{(r)}(n + r, k + r)$ defined
  via $\langle x + r \rangle_{n, \lambda} = \sum_{k=0}^n H_\lambda^{(r)}(n + r, k + r) (x)_k$
  (`\eqref{42}`), their formal and real exponential generating functions
  $\frac{1}{k!} (e_\lambda^{-1}(-t) - 1)^k e_\lambda^{-r}(-t) =
  \sum_{n=k}^\infty H_\lambda^{(r)}(n + r, k + r) \frac{t^n}{n!}$ (`\eqref{43}`--`\eqref{45}`),
  and their triangular recurrence relation (`\eqref{46}`).
- Heterogeneous $r$-Bell polynomials $H_{n, \lambda}^{(r)}(x)$ and numbers $H_{n, \lambda}^{(r)}$
  (`\eqref{47}`), their formal and real exponential generating function
  $e^{x(e_\lambda^{-1}(-t) - 1)} e_\lambda^{-r}(-t) = \sum_{n=0}^\infty H_{n, \lambda}^{(r)}(x)
  \frac{t^n}{n!}$ (`\eqref{48}`), the generating-function derivative and polynomial shift
  identities (`\eqref{49}`--`\eqref{50}`), and concrete intended-domain separation witnesses.

## Main declarations

- `rHeterogeneousStirlingSecond`,
  `degenerateAscPochhammer_add_natCast_eq_sum_rHeterogeneousStirlingSecond`,
  `degenerateAscFactorial_add_natCast_eq_sum_rHeterogeneousStirlingSecond`,
  `rHeterogeneousStirlingSecond_eq_sum_choose_mul_heterogeneousStirlingSecond`,
  `rHetStirlingSecondPow`, `degExp_neg_one_rescale_neg_one_sub_one_pow_mul_degExp`,
  `rHetStirlingSecondPow_eq_inv_factorial_smul`,
  `hasSum_rHeterogeneousStirlingSecond_div_factorial`,
  `tsum_rHeterogeneousStirlingSecond_add_div_factorial`,
  `rHeterogeneousStirlingSecond_succ_succ`, `rHeterogeneousStirlingSecond_succ_zero`:
  heterogeneous $r$-Stirling numbers (`\eqref{42}`--`\eqref{46}`).
- `rHeterogeneousBellPoly`, `rHeterogeneousBellNum`, `rHetBellSeries`,
  `exp_C_mul_degExp_sub_one_mul_degExp_eq_rHetBellSeries`, `hasSum_rHeterogeneousBellPoly`,
  `tsum_rHeterogeneousBellPoly`, `derivative_hetBellSeries`,
  `heterogeneousBellPoly_succ_eq_mul_sum`, `heterogeneousBellPoly_succ_eq_sum_Icc`:
  heterogeneous $r$-Bell polynomials and degree-shift identities (`\eqref{47}`--`\eqref{50}`).
- `exists_nontrivial_heterogeneous_witness`: concrete intended-domain witness separating
  heterogeneous Stirling numbers and $r$-Bell polynomials from classical specializations.

## Source correspondence

Source file: `main.tex` (`arXiv:2503.23473v1`, Section 3):

- Eq. `\eqref{42}`--`\eqref{45}`: `rHeterogeneousStirlingSecond`,
  `degenerateAscPochhammer_add_natCast_eq_sum_rHeterogeneousStirlingSecond`,
  `degenerateAscFactorial_add_natCast_eq_sum_rHeterogeneousStirlingSecond`,
  `rHetStirlingSecondPow`, `degExp_neg_one_rescale_neg_one_sub_one_pow_mul_degExp`,
  `rHetStirlingSecondPow_eq_inv_factorial_smul`,
  `hasSum_rHeterogeneousStirlingSecond_div_factorial`,
  `tsum_rHeterogeneousStirlingSecond_add_div_factorial`.
- Eq. `\eqref{46}`: `rHeterogeneousStirlingSecond_succ_succ`,
  `rHeterogeneousStirlingSecond_succ_zero`.
- Eq. `\eqref{47}`--`\eqref{50}`: `rHeterogeneousBellPoly`, `rHeterogeneousBellNum`,
  `rHetBellSeries`, `exp_C_mul_degExp_sub_one_mul_degExp_eq_rHetBellSeries`,
  `hasSum_rHeterogeneousBellPoly`, `tsum_rHeterogeneousBellPoly`, `derivative_hetBellSeries`,
  `heterogeneousBellPoly_succ_eq_mul_sum`, `heterogeneousBellPoly_succ_eq_sum_Icc`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_23473

open Finset Polynomial PowerSeries
open scoped Topology PowerSeries

/-! ### Heterogeneous $r$-Stirling numbers of the second kind (`\eqref{42}`--`\eqref{46}`) -/

section RHeterogeneousStirlingSecond

variable {A : Type*} [CommRing A]

/-- The heterogeneous $r$-Stirling numbers of the second kind $H_\lambda^{(r)}(n + r, k + r)$
over any commutative ring $A$, defined so that
$\langle x + r \rangle_{n, \lambda} = \sum_{k=0}^{n} H_\lambda^{(r)}(n + r, k + r) (x)_k$
(`\eqref{42}`). Here `rHeterogeneousStirlingSecond r lam n k` represents
$H_\lambda^{(r)}(n + r, k + r)$. -/
def rHeterogeneousStirlingSecond (r : ℕ) (lam : A) (n k : ℕ) : A :=
  ∑ m ∈ Finset.range (n + 1),
    degenerateStirlingFirst (-lam) n m * (Nat.rStirlingSecond r (m + r) (k + r) : A)

/-- Unfolding identity for `rHeterogeneousStirlingSecond`. -/
theorem rHeterogeneousStirlingSecond_def (r : ℕ) (lam : A) (n k : ℕ) :
    rHeterogeneousStirlingSecond r lam n k =
      ∑ m ∈ Finset.range (n + 1),
        degenerateStirlingFirst (-lam) n m * (Nat.rStirlingSecond r (m + r) (k + r) : A) := rfl

/-- Upper triangular vanishing: $H_\lambda^{(r)}(n + r, k + r) = 0$ whenever $n < k$. -/
theorem rHeterogeneousStirlingSecond_eq_zero_of_lt (r : ℕ) (lam : A) {n k : ℕ} (hnk : n < k) :
    rHeterogeneousStirlingSecond r lam n k = 0 := by
  rw [rHeterogeneousStirlingSecond_def]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Nat.rStirlingSecond_eq_zero_of_lt (by omega : m + r < k + r), Nat.cast_zero, mul_zero]

/-- Diagonal value $H_\lambda^{(r)}(n + r, n + r) = 1$. -/
@[simp, grind =] theorem rHeterogeneousStirlingSecond_self (r : ℕ) (lam : A) (n : ℕ) :
    rHeterogeneousStirlingSecond r lam n n = 1 := by
  rw [rHeterogeneousStirlingSecond_def, Finset.sum_range_succ,
    degenerateStirlingFirst_self, Nat.rStirlingSecond_self_of_le (Nat.le_add_left r n),
    Nat.cast_one, mul_one]
  have hlow : ∑ m ∈ Finset.range n,
      degenerateStirlingFirst (-lam) n m * (Nat.rStirlingSecond r (m + r) (n + r) : A) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      have hmn : m < n := Finset.mem_range.mp hm
      rw [Nat.rStirlingSecond_eq_zero_of_lt (by omega : m + r < n + r), Nat.cast_zero, mul_zero]
  rw [hlow, zero_add]

/-- Ring homomorphisms preserve `rHeterogeneousStirlingSecond`. -/
theorem map_rHeterogeneousStirlingSecond {B : Type*} [CommRing B] (f : A →+* B)
    (r : ℕ) (lam : A) (n k : ℕ) :
    f (rHeterogeneousStirlingSecond r lam n k) =
      rHeterogeneousStirlingSecond r (f lam) n k := by
  simp [rHeterogeneousStirlingSecond_def, RingHom.map_degenerateStirlingFirst]

/-- Specialization at $r = 0$: $H_\lambda^{(0)}(n, k) = H_\lambda(n, k)$. -/
@[simp, grind =] theorem rHeterogeneousStirlingSecond_zero_left (lam : A) (n k : ℕ) :
    rHeterogeneousStirlingSecond 0 lam n k = heterogeneousStirlingSecond lam n k := by
  rw [rHeterogeneousStirlingSecond_def, heterogeneousStirlingSecond_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp

/-- Specialization at $\lambda = 0$:
$H_0^{(r)}(n + r, k + r) = \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r$. -/
@[simp, grind =] theorem rHeterogeneousStirlingSecond_zero_param (r : ℕ) (n k : ℕ) :
    rHeterogeneousStirlingSecond r (0 : A) n k =
      (Nat.rStirlingSecond r (n + r) (k + r) : A) := by
  rw [rHeterogeneousStirlingSecond_def, neg_zero]
  simp_rw [degenerateStirlingFirst_zero_left, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- Limiting behavior $\lim_{\lambda \to 0} H_\lambda^{(r)}(n + r, k + r) =
\genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r$ in any topological commutative ring $A$. -/
theorem tendsto_rHeterogeneousStirlingSecond_zero [TopologicalSpace A] [IsTopologicalRing A]
    (r n k : ℕ) :
    Filter.Tendsto (fun lam : A ↦ rHeterogeneousStirlingSecond r lam n k)
      (𝓝 0) (𝓝 (Nat.rStirlingSecond r (n + r) (k + r) : A)) := by
  have hcont : Continuous (fun lam : A ↦ rHeterogeneousStirlingSecond r lam n k) := by
    simp only [rHeterogeneousStirlingSecond_def, degenerateStirlingFirst_def]
    fun_prop
  simpa using hcont.tendsto 0

/-- Polynomial basis expansion (`\eqref{42}`) in $A[X]$:
$\langle X + r \rangle_{n, \lambda} = \sum_{k=0}^{n} H_\lambda^{(r)}(n + r, k + r) (X)_k$. -/
theorem degenerateAscPochhammer_add_natCast_eq_sum_rHeterogeneousStirlingSecond
    (r : ℕ) (lam : A) (n : ℕ) :
    (degenerateAscPochhammer A lam n).comp (Polynomial.X + Polynomial.C (r : A)) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (rHeterogeneousStirlingSecond r lam n k) * descPochhammer A k := by
  rw [degenerateAscPochhammer_eq_degenerateDescPochhammer_neg,
    degenerateDescPochhammer_eq_sum_degenerateStirlingFirst]
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_pow_comp, X_add_pow_eq_sum_rStirlingSecond_descPochhammer,
    Polynomial.smul_eq_C_mul, Finset.mul_sum]
  have hext : ∀ m ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (degenerateStirlingFirst (-lam) n m) *
          (Polynomial.C (Nat.rStirlingSecond r (m + r) (k + r) : A) * descPochhammer A k) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (degenerateStirlingFirst (-lam) n m) *
          (Polynomial.C (Nat.rStirlingSecond r (m + r) (k + r) : A) * descPochhammer A k) := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmn)) fun k _ hkm ↦ ?_
    have hmk : m < k := by simp only [Finset.mem_range, not_lt] at hkm; omega
    rw [Nat.rStirlingSecond_eq_zero_of_lt (by omega : m + r < k + r), Nat.cast_zero,
      map_zero, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hext, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rHeterogeneousStirlingSecond_def, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, mul_assoc]

/-- Pointwise shifted falling-factorial expansion (`\eqref{42}`):
$\langle x + r \rangle_{n, \lambda} = \sum_{k=0}^{n} H_\lambda^{(r)}(n + r, k + r) (x)_k$
for any $x \in A$. -/
theorem degenerateAscFactorial_add_natCast_eq_sum_rHeterogeneousStirlingSecond
    (r : ℕ) (lam x : A) (n : ℕ) :
    degenerateAscFactorial lam (x + (r : A)) n =
      ∑ k ∈ Finset.range (n + 1),
        rHeterogeneousStirlingSecond r lam n k * (descPochhammer A k).eval x := by
  have h := congrArg (Polynomial.eval x)
    (degenerateAscPochhammer_add_natCast_eq_sum_rHeterogeneousStirlingSecond r lam n)
  simpa [eval_degenerateAscPochhammer, Polynomial.eval_comp, Polynomial.eval_finsetSum] using h

private lemma signedStirlingFirst_add_eq_sum (n j l : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℤ) * (Nat.signedStirlingFirst i j : ℤ) *
          (Nat.signedStirlingFirst (n - i) l : ℤ) =
      ((j + l).choose j : ℤ) * (Nat.signedStirlingFirst n (j + l) : ℤ) := by
  have h := congrArg (PowerSeries.coeff n) (PowerSeries.stirlingFirstPow_mul (R := ℚ) j l)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_smul] at h
  simp only [PowerSeries.coeff_stirlingFirstPow, smul_eq_mul, Algebra.algebraMap_self,
    RingHom.id_apply] at h
  have hmul := congrArg (· * (n.factorial : ℚ)) h
  rw [Finset.sum_mul] at hmul
  have hlhs :
      ∑ i ∈ Finset.range (n + 1),
        ((Nat.signedStirlingFirst i j : ℚ) / (i.factorial : ℚ)) *
          ((Nat.signedStirlingFirst (n - i) l : ℚ) / ((n - i).factorial : ℚ)) *
          (n.factorial : ℚ) =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℚ) * (Nat.signedStirlingFirst i j : ℚ) *
          (Nat.signedStirlingFirst (n - i) l : ℚ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hni0 : ((n - i).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
    have hch : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
    rw [← hch]
    field_simp [hi0, hni0]
  have hrhs :
      ((j + l).choose j : ℚ) *
          ((Nat.signedStirlingFirst n (j + l) : ℚ) / (n.factorial : ℚ)) *
          (n.factorial : ℚ) =
        ((j + l).choose j : ℚ) * (Nat.signedStirlingFirst n (j + l) : ℚ) := by
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn0]
  rw [hlhs, hrhs] at hmul
  exact_mod_cast hmul

private lemma degenerateStirlingFirst_add_eq_sum_ring
    (lam : A) (n j l : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
        (n.choose i : A) * degenerateStirlingFirst lam i j *
          degenerateStirlingFirst lam (n - i) l =
      ((j + l).choose j : A) * degenerateStirlingFirst lam n (j + l) := by
  have hcast := congrArg (Int.cast (R := A)) (signedStirlingFirst_add_eq_sum n j l)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hcast
  by_cases hjl : j + l ≤ n
  · have hmul := congrArg (· * lam ^ (n - (j + l))) hcast
    rw [Finset.sum_mul] at hmul
    have hpow : ∀ i ∈ Finset.range (n + 1),
        (n.choose i : A) * (Nat.signedStirlingFirst i j : A) *
            (Nat.signedStirlingFirst (n - i) l : A) * lam ^ (n - (j + l)) =
          (n.choose i : A) * degenerateStirlingFirst lam i j *
            degenerateStirlingFirst lam (n - i) l := by
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hij : j ≤ i ∧ l ≤ n - i
      · rw [degenerateStirlingFirst_def, degenerateStirlingFirst_def]
        have hp : lam ^ (i - j) * lam ^ ((n - i) - l) = lam ^ (n - (j + l)) := by
          rw [← pow_add]; congr 1; omega
        calc
          (n.choose i : A) * (Nat.signedStirlingFirst i j : A) *
              (Nat.signedStirlingFirst (n - i) l : A) * lam ^ (n - (j + l))
              = (n.choose i : A) * (Nat.signedStirlingFirst i j : A) *
                  (Nat.signedStirlingFirst (n - i) l : A) *
                  (lam ^ (i - j) * lam ^ ((n - i) - l)) := by rw [hp]
          _ = (n.choose i : A) * ((Nat.signedStirlingFirst i j : A) * lam ^ (i - j)) *
                ((Nat.signedStirlingFirst (n - i) l : A) * lam ^ ((n - i) - l)) := by ring
      · rw [not_and_or] at hij
        rcases hij with h1 | h2
        · have hji : i < j := Nat.lt_of_not_le h1
          simp [Nat.signedStirlingFirst_eq_zero_of_lt hji,
            degenerateStirlingFirst_eq_zero_of_lt lam hji]
        · have hlni : n - i < l := Nat.lt_of_not_le h2
          simp [Nat.signedStirlingFirst_eq_zero_of_lt hlni,
            degenerateStirlingFirst_eq_zero_of_lt lam hlni]
    rw [Finset.sum_congr rfl hpow] at hmul
    rw [hmul, degenerateStirlingFirst_def]
    ring
  · have hlt : n < j + l := Nat.lt_of_not_le hjl
    rw [degenerateStirlingFirst_eq_zero_of_lt lam hlt, mul_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hij : j ≤ i
    · have hlni : n - i < l := by omega
      simp [degenerateStirlingFirst_eq_zero_of_lt lam hlni]
    · have hji : i < j := Nat.lt_of_not_le hij
      simp [degenerateStirlingFirst_eq_zero_of_lt lam hji]

/-- Binomial convolution identity (`\eqref{44}`--`\eqref{45}`):
$H_\lambda^{(r)}(n + r, k + r) = \sum_{i=0}^{n} \binom{n}{i} H_\lambda(i, k)\,
\langle r \rangle_{n - i, \lambda}$ over any commutative ring $A$. -/
theorem rHeterogeneousStirlingSecond_eq_sum_choose_mul_heterogeneousStirlingSecond
    (r : ℕ) (lam : A) (n k : ℕ) :
    rHeterogeneousStirlingSecond r lam n k =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : A) * heterogeneousStirlingSecond lam i k *
          degenerateAscFactorial lam (r : A) (n - i) := by
  rw [rHeterogeneousStirlingSecond_def]
  simp_rw [Nat.rStirlingSecond_add_add_eq_sum_range, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
    Finset.mul_sum]
  have hrect :
      ∑ m ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (m + 1),
          degenerateStirlingFirst (-lam) n m *
            ((m.choose j : A) * (j.stirlingSecond k : A) * (r : A) ^ (m - j)) =
      ∑ m ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (n + 1),
          degenerateStirlingFirst (-lam) n m *
            ((m.choose j : A) * (j.stirlingSecond k : A) * (r : A) ^ (m - j)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmn)) fun j _ hjm ↦ ?_
    have hmj : m < j := by rw [Finset.mem_range, not_lt] at hjm; omega
    rw [Nat.choose_eq_zero_of_lt hmj, Nat.cast_zero, zero_mul, zero_mul, mul_zero]
  rw [hrect, Finset.sum_comm]
  have hcut : ∀ j ∈ Finset.range (n + 1),
      ∑ m ∈ Finset.range (n + 1),
        degenerateStirlingFirst (-lam) n m *
          ((m.choose j : A) * (j.stirlingSecond k : A) * (r : A) ^ (m - j)) =
      ∑ m ∈ Finset.Ico j (n + 1),
        degenerateStirlingFirst (-lam) n m *
          ((m.choose j : A) * (j.stirlingSecond k : A) * (r : A) ^ (m - j)) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hjn)]
    have hlow : ∑ m ∈ Finset.range j,
        degenerateStirlingFirst (-lam) n m *
          ((m.choose j : A) * (j.stirlingSecond k : A) * (r : A) ^ (m - j)) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hm), Nat.cast_zero, zero_mul,
          zero_mul, mul_zero]
    rw [hlow, zero_add]
  rw [Finset.sum_congr rfl hcut]
  simp_rw [degenerateAscFactorial_eq_degenerateDescFactorial_neg,
    degenerateDescFactorial_eq_sum_degenerateStirlingFirst,
    heterogeneousStirlingSecond_def, degenerateStirlingSecond_def]
  have hext_rhs :
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : A) *
          (∑ j ∈ Finset.range (i + 1),
            degenerateStirlingFirst (-lam) i j * (j.stirlingSecond k : A)) *
          ∑ l ∈ Finset.range (n - i + 1), degenerateStirlingFirst (-lam) (n - i) l * (r : A) ^ l =
      ∑ i ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (n + 1),
          ∑ l ∈ Finset.range (n - i + 1),
            (n.choose i : A) * (degenerateStirlingFirst (-lam) i j * (j.stirlingSecond k : A)) *
              (degenerateStirlingFirst (-lam) (n - i) l * (r : A) ^ l) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hin)) fun j _ hji ↦ ?_
    have hij : i < j := by rw [Finset.mem_range, not_lt] at hji; omega
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [degenerateStirlingFirst_eq_zero_of_lt (-lam) hij, zero_mul, mul_zero, zero_mul]
  rw [hext_rhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsplit_i :
      ∑ i ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.range (n - i + 1),
          (n.choose i : A) * (degenerateStirlingFirst (-lam) i j * (j.stirlingSecond k : A)) *
            (degenerateStirlingFirst (-lam) (n - i) l * (r : A) ^ l) =
      ∑ i ∈ Finset.Ico j (n + 1),
        ∑ l ∈ Finset.range (n - i + 1),
          (n.choose i : A) * (degenerateStirlingFirst (-lam) i j * (j.stirlingSecond k : A)) *
            (degenerateStirlingFirst (-lam) (n - i) l * (r : A) ^ l) := by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hjn)]
    have hlow : ∑ i ∈ Finset.range j,
        ∑ l ∈ Finset.range (n - i + 1),
          (n.choose i : A) * (degenerateStirlingFirst (-lam) i j * (j.stirlingSecond k : A)) *
            (degenerateStirlingFirst (-lam) (n - i) l * (r : A) ^ l) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun l _ ↦ by
        rw [degenerateStirlingFirst_eq_zero_of_lt (-lam) (Finset.mem_range.mp hi), zero_mul,
          mul_zero, zero_mul]
    rw [hlow, zero_add]
  rw [hsplit_i]
  have hreidx :
      ∑ m ∈ Finset.Ico j (n + 1),
        degenerateStirlingFirst (-lam) n m *
          ((m.choose j : A) * (j.stirlingSecond k : A) * (r : A) ^ (m - j)) =
      ∑ l ∈ Finset.range (n - j + 1),
        degenerateStirlingFirst (-lam) n (j + l) *
          (((j + l).choose j : A) * (j.stirlingSecond k : A) * (r : A) ^ l) := by
    refine Finset.sum_bij (fun m _ ↦ m - j) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Ico] at hm; exact Finset.mem_range.mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Ico] at hm₁ hm₂; omega
    · intro l hl; rw [Finset.mem_range] at hl
      exact ⟨j + l, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm; rw [Finset.mem_Ico] at hm
      rw [Nat.add_sub_of_le hm.1]
  rw [hreidx]
  have hinner_l : ∀ l ∈ Finset.range (n - j + 1),
      ∑ i ∈ Finset.Ico j (n + 1),
        (if l ≤ n - i then
          (n.choose i : A) * (degenerateStirlingFirst (-lam) i j * (j.stirlingSecond k : A)) *
            (degenerateStirlingFirst (-lam) (n - i) l * (r : A) ^ l)
        else 0) =
      ∑ i ∈ Finset.Ico j (n - l + 1),
        (n.choose i : A) * (degenerateStirlingFirst (-lam) i j * (j.stirlingSecond k : A)) *
          (degenerateStirlingFirst (-lam) (n - i) l * (r : A) ^ l) := by
    intro l hl
    have hlnj : l ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hsub_ico : Finset.Ico j (n - l + 1) ⊆ Finset.Ico j (n + 1) := by
      intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
    rw [← Finset.sum_subset hsub_ico]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      rw [ite_eq_left]
      exact by omega
    · intro i hi hni
      rw [Finset.mem_Ico] at hi hni
      rw [ite_eq_right]
      intro hle
      exact False.elim (hni ⟨hi.1, by omega⟩)
  have hswap :
      ∑ i ∈ Finset.Ico j (n + 1),
        ∑ l ∈ Finset.range (n - i + 1),
          (n.choose i : A) * (degenerateStirlingFirst (-lam) i j * (j.stirlingSecond k : A)) *
            (degenerateStirlingFirst (-lam) (n - i) l * (r : A) ^ l) =
      ∑ l ∈ Finset.range (n - j + 1),
        ∑ i ∈ Finset.Ico j (n - l + 1),
          (n.choose i : A) * (degenerateStirlingFirst (-lam) i j * (j.stirlingSecond k : A)) *
            (degenerateStirlingFirst (-lam) (n - i) l * (r : A) ^ l) := by
    have hext_l : ∀ i ∈ Finset.Ico j (n + 1),
        ∑ l ∈ Finset.range (n - i + 1),
          (n.choose i : A) * (degenerateStirlingFirst (-lam) i j * (j.stirlingSecond k : A)) *
            (degenerateStirlingFirst (-lam) (n - i) l * (r : A) ^ l) =
        ∑ l ∈ Finset.range (n - j + 1),
          if l ≤ n - i then
            (n.choose i : A) * (degenerateStirlingFirst (-lam) i j * (j.stirlingSecond k : A)) *
              (degenerateStirlingFirst (-lam) (n - i) l * (r : A) ^ l)
          else 0 := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      rw [← Finset.sum_subset (Finset.range_mono (by omega : n - i + 1 ≤ n - j + 1))]
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [ite_eq_left]
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      · intro l _ hlni
        simp only [Finset.mem_range, not_lt] at hlni
        rw [ite_eq_right]
        intro hle
        omega
    rw [Finset.sum_congr rfl hext_l, Finset.sum_comm]
    exact Finset.sum_congr rfl hinner_l
  rw [hswap]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlnj : l ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hconv := degenerateStirlingFirst_add_eq_sum_ring (-lam) n j l
  have hconv' :
      ∑ i ∈ Finset.Ico j (n - l + 1),
        (n.choose i : A) * degenerateStirlingFirst (-lam) i j *
          degenerateStirlingFirst (-lam) (n - i) l =
      ((j + l).choose j : A) * degenerateStirlingFirst (-lam) n (j + l) := by
    have hsplit_full :
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : A) * degenerateStirlingFirst (-lam) i j *
            degenerateStirlingFirst (-lam) (n - i) l =
        ∑ i ∈ Finset.Ico j (n - l + 1),
          (n.choose i : A) * degenerateStirlingFirst (-lam) i j *
            degenerateStirlingFirst (-lam) (n - i) l := by
      have hsub : Finset.Ico j (n - l + 1) ⊆ Finset.range (n + 1) := by
        intro i hi; rw [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      intro i hi hni
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Ico, not_and_or] at hni
      rcases hni with hij | hil
      · rw [degenerateStirlingFirst_eq_zero_of_lt (-lam) (by omega : i < j), mul_zero, zero_mul]
      · rw [degenerateStirlingFirst_eq_zero_of_lt (-lam) (by omega : n - i < l), mul_zero]
    rw [← hsplit_full]
    exact hconv
  refine Eq.symm ?_
  calc
    ∑ i ∈ Finset.Ico j (n - l + 1),
        (n.choose i : A) * (degenerateStirlingFirst (-lam) i j * (j.stirlingSecond k : A)) *
          (degenerateStirlingFirst (-lam) (n - i) l * (r : A) ^ l)
        = (∑ i ∈ Finset.Ico j (n - l + 1),
            (n.choose i : A) * degenerateStirlingFirst (-lam) i j *
              degenerateStirlingFirst (-lam) (n - i) l) *
            ((j.stirlingSecond k : A) * (r : A) ^ l) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ((j + l).choose j : A) * degenerateStirlingFirst (-lam) n (j + l) *
          ((j.stirlingSecond k : A) * (r : A) ^ l) := by rw [hconv']
    _ = degenerateStirlingFirst (-lam) n (j + l) *
          (((j + l).choose j : A) * (j.stirlingSecond k : A) * (r : A) ^ l) := by ring

end RHeterogeneousStirlingSecond

/-! ### Formal and real EGF and recurrence for heterogeneous $r$-Stirling numbers -/

section RHeterogeneousStirlingGenerating

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The $(r, k)$-th formal exponential generating series
$\sum_{n=0}^{\infty} \frac{H_\lambda^{(r)}(n + r, k + r)}{n!} X^n \in R\llbracket X \rrbracket$
of the heterogeneous $r$-Stirling numbers of the second kind over a commutative
$\mathbb{Q}$-algebra $R$. -/
def rHetStirlingSecondPow (r : ℕ) (lam : R) (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * rHeterogeneousStirlingSecond r lam n k

variable {R}

/-- Unfolding identity for `rHetStirlingSecondPow`. -/
theorem rHetStirlingSecondPow_def (r : ℕ) (lam : R) (k : ℕ) :
    rHetStirlingSecondPow R r lam k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * rHeterogeneousStirlingSecond r lam n k := rfl

/-- Coefficient of $X^n$ in `rHetStirlingSecondPow R r lam k`. -/
@[simp, grind =] theorem coeff_rHetStirlingSecondPow (r : ℕ) (lam : R) (k n : ℕ) :
    PowerSeries.coeff n (rHetStirlingSecondPow R r lam k) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * rHeterogeneousStirlingSecond r lam n k :=
  PowerSeries.coeff_mk _ _

/-- Factorization identity
$\sum_{n=0}^{\infty} \frac{H_\lambda^{(r)}(n + r, k + r)}{n!} X^n =
\left(\sum_{n=0}^{\infty} \frac{H_\lambda(n, k)}{n!} X^n\right) e_\lambda^{-r}(-X)$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem rHetStirlingSecondPow_eq_hetStirlingSecondPow_mul_degExp (r : ℕ) (lam : R) (k : ℕ) :
    rHetStirlingSecondPow R r lam k =
      hetStirlingSecondPow R lam k * (PowerSeries.degExp lam (-(r : R))).rescale (-1) := by
  ext n
  rw [coeff_rHetStirlingSecondPow, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    rHeterogeneousStirlingSecond_eq_sum_choose_mul_heterogeneousStirlingSecond,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [coeff_hetStirlingSecondPow, PowerSeries.coeff_rescale, PowerSeries.coeff_degExp,
    Algebra.smul_def, degenerateDescFactorial_neg_arg]
  have hfac :
      algebraMap ℚ R (1 / (i.factorial : ℚ)) * algebraMap ℚ R ((n - i).factorial : ℚ)⁻¹ =
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.choose i : R) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul]
    congr 1
    have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hni0 : ((n - i).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hch : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
    field_simp [hi0, hni0, hn0]
    linarith
  have hni_pow : (-1 : R) ^ (n - i) * (-1 : R) ^ (n - i) = 1 := by
    rw [← pow_add, ← two_mul, mul_comm 2 (n - i), mul_comm, pow_mul]
    norm_num
  calc
    algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        ((n.choose i : R) * heterogeneousStirlingSecond lam i k *
          degenerateAscFactorial lam (r : R) (n - i))
        = (algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.choose i : R)) *
            heterogeneousStirlingSecond lam i k *
            degenerateAscFactorial lam (r : R) (n - i) * 1 := by ring
    _ = (algebraMap ℚ R (1 / (i.factorial : ℚ)) *
            algebraMap ℚ R ((n - i).factorial : ℚ)⁻¹) *
          heterogeneousStirlingSecond lam i k *
          degenerateAscFactorial lam (r : R) (n - i) *
          ((-1 : R) ^ (n - i) * (-1 : R) ^ (n - i)) := by rw [hfac, hni_pow]
    _ = algebraMap ℚ R (1 / (i.factorial : ℚ)) * heterogeneousStirlingSecond lam i k *
          ((-1 : R) ^ (n - i) *
            (algebraMap ℚ R ((n - i).factorial : ℚ)⁻¹ *
              ((-1 : R) ^ (n - i) * degenerateAscFactorial lam (r : R) (n - i)))) := by ring

/-- Formal exponential generating identity (`\eqref{45}`):
$(e_\lambda^{-1}(-X) - 1)^k e_\lambda^{-r}(-X) =
k!\, \sum_{n=0}^{\infty} \frac{H_\lambda^{(r)}(n + r, k + r)}{n!} X^n$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degExp_neg_one_rescale_neg_one_sub_one_pow_mul_degExp (r : ℕ) (lam : R) (k : ℕ) :
    ((PowerSeries.degExp lam (-1)).rescale (-1) - 1) ^ k *
        (PowerSeries.degExp lam (-(r : R))).rescale (-1) =
      (k.factorial : R) • rHetStirlingSecondPow R r lam k := by
  rw [degExp_neg_one_rescale_neg_one_sub_one_pow, smul_mul_assoc,
    ← rHetStirlingSecondPow_eq_hetStirlingSecondPow_mul_degExp]

/-- Divided formal exponential generating identity (`\eqref{45}`):
$\sum_{n=0}^{\infty} \frac{H_\lambda^{(r)}(n + r, k + r)}{n!} X^n =
\frac{1}{k!} (e_\lambda^{-1}(-X) - 1)^k e_\lambda^{-r}(-X)$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem rHetStirlingSecondPow_eq_inv_factorial_smul (r : ℕ) (lam : R) (k : ℕ) :
    rHetStirlingSecondPow R r lam k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) •
        (((PowerSeries.degExp lam (-1)).rescale (-1) - 1) ^ k *
          (PowerSeries.degExp lam (-(r : R))).rescale (-1)) := by
  rw [degExp_neg_one_rescale_neg_one_sub_one_pow_mul_degExp, smul_smul,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_smul]

end RHeterogeneousStirlingGenerating

section RealRHeterogeneousStirling

private lemma abs_degenerateStirlingFirst_real (lam : ℝ) (i m : ℕ) :
    |degenerateStirlingFirst (-lam) i m| = degenerateStirlingFirst (-|lam|) i m := by
  rw [degenerateStirlingFirst_def, degenerateStirlingFirst_def, Nat.signedStirlingFirst_def]
  push_cast
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast, abs_pow, abs_neg, neg_eq_neg_one_mul |lam|, mul_pow]
  have h1 : (-1 : ℝ) ^ (i - m) * (-1 : ℝ) ^ (i - m) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  calc
    (i.stirlingFirst m : ℝ) * |lam| ^ (i - m)
        = (i.stirlingFirst m : ℝ) * |lam| ^ (i - m) * 1 := by ring
    _ = (i.stirlingFirst m : ℝ) * |lam| ^ (i - m) *
          ((-1 : ℝ) ^ (i - m) * (-1 : ℝ) ^ (i - m)) := by rw [h1]
    _ = (-1 : ℝ) ^ (i - m) * (i.stirlingFirst m : ℝ) *
          ((-1 : ℝ) ^ (i - m) * |lam| ^ (i - m)) := by ring

private lemma abs_degenerateAscFactorial_natCast_le (lam : ℝ) (r j : ℕ) :
    |degenerateAscFactorial lam (r : ℝ) j| ≤ degenerateAscFactorial |lam| (r : ℝ) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [degenerateAscFactorial_succ, degenerateAscFactorial_succ, abs_mul]
    refine mul_le_mul ih ?_ (abs_nonneg _) (by
      rw [degenerateAscFactorial_def]
      exact Finset.prod_nonneg fun _ _ ↦ by positivity)
    calc
      |(r : ℝ) + (j : ℝ) * lam| ≤ |(r : ℝ)| + |(j : ℝ) * lam| := abs_add_le _ _
      _ = (r : ℝ) + (j : ℝ) * |lam| := by
        rw [Nat.abs_cast, abs_mul, Nat.abs_cast]

/-- Reflection identity $e_\lambda^{-r}(-t) = e_{-\lambda}^r(t)$ on $\mathbb{R}$. -/
theorem degenerateExp_neg_natCast_neg_eq (r : ℕ) (lam t : ℝ) :
    Real.degenerateExp lam (-(r : ℝ)) (-t) = Real.degenerateExp (-lam) (r : ℝ) t := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  · have hneg : -lam ≠ 0 := neg_ne_zero.mpr hlam
    simp only [Real.degenerateExp_of_ne_zero hlam, Real.degenerateExp_of_ne_zero hneg]
    congr 1 <;> ring

/-- Convergent real exponential generating series (`\eqref{45}`):
$\sum_{n=0}^{\infty} H_\lambda^{(r)}(n + r, k + r) \frac{t^n}{n!} =
\frac{1}{k!} (e_\lambda^{-1}(-t) - 1)^k e_\lambda^{-r}(-t)$
for all $r, k \in \mathbb{N}$ and $\lambda, t \in \mathbb{R}$ with $|\lambda t| < 1$. -/
theorem hasSum_rHeterogeneousStirlingSecond_div_factorial (r : ℕ) (lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ rHeterogeneousStirlingSecond r lam n k * (t ^ n / (n.factorial : ℝ)))
      (((Real.degenerateExp lam (-1) (-t) - 1) ^ k *
          Real.degenerateExp lam (-(r : ℝ)) (-t)) / (k.factorial : ℝ)) := by
  have hneg : |(-lam) * t| < 1 := by simpa [neg_mul, abs_neg] using ht
  let f : ℕ → ℝ := fun i ↦ heterogeneousStirlingSecond lam i k * (t ^ i / (i.factorial : ℝ))
  let g : ℕ → ℝ := fun j ↦ degenerateAscFactorial lam (r : ℝ) j * (t ^ j / (j.factorial : ℝ))
  have hf_sum : HasSum f ((Real.degenerateExp lam (-1) (-t) - 1) ^ k / (k.factorial : ℝ)) :=
    hasSum_heterogeneousStirlingSecond_div_factorial lam k ht
  have hg_sum : HasSum g (Real.degenerateExp lam (-(r : ℝ)) (-t)) := by
    rw [degenerateExp_neg_natCast_neg_eq]
    refine (Real.hasSum_degenerateExp hneg).congr_fun fun j ↦ ?_
    dsimp only [g]
    rw [degenerateAscFactorial_eq_degenerateDescFactorial_neg]
  have hf_norm : Summable (fun i ↦ ‖f i‖) := by
    have ht_abs : |(|lam| * abs t)| < 1 := by
      rw [abs_mul, abs_abs, abs_abs, ← abs_mul]; exact ht
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (hasSum_heterogeneousStirlingSecond_div_factorial |lam| k ht_abs).summable
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast,
      heterogeneousStirlingSecond_def, heterogeneousStirlingSecond_def]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc
      |∑ m ∈ Finset.range (i + 1), degenerateStirlingFirst (-lam) i m * (m.stirlingSecond k : ℝ)|
          ≤ ∑ m ∈ Finset.range (i + 1),
              |degenerateStirlingFirst (-lam) i m * (m.stirlingSecond k : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m ∈ Finset.range (i + 1),
            degenerateStirlingFirst (-|lam|) i m * (m.stirlingSecond k : ℝ) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [abs_mul, Nat.abs_cast, abs_degenerateStirlingFirst_real]
  have hg_norm : Summable (fun j ↦ ‖g j‖) := by
    have ht_abs : |(-|lam|) * abs t| < 1 := by
      rw [abs_mul, abs_neg, abs_abs, abs_abs, ← abs_mul]; exact ht
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (Real.hasSum_degenerateExp (x := (r : ℝ)) ht_abs).summable
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast,
      ← degenerateAscFactorial_eq_degenerateDescFactorial_neg]
    exact mul_le_mul_of_nonneg_right (abs_degenerateAscFactorial_natCast_le lam r j)
      (by positivity)
  have hprod_norm : Summable (fun x : ℕ × ℕ ↦ ‖f x.1‖ * ‖g x.2‖) :=
    hf_norm.mul_of_nonneg hg_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hprod_summable : Summable (fun x : ℕ × ℕ ↦ f x.1 * g x.2) :=
    Summable.of_norm (by simpa only [norm_mul] using hprod_norm)
  have hcauchy_sum : Summable (fun n : ℕ ↦ ∑ ab ∈ Finset.antidiagonal n, f ab.1 * g ab.2) :=
    summable_sum_mul_antidiagonal_of_summable_mul hprod_summable
  have hcauchy_hasSum : HasSum (fun n : ℕ ↦ ∑ ab ∈ Finset.antidiagonal n, f ab.1 * g ab.2)
      (((Real.degenerateExp lam (-1) (-t) - 1) ^ k *
          Real.degenerateExp lam (-(r : ℝ)) (-t)) / (k.factorial : ℝ)) := by
    have hts := hf_sum.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal
      hg_sum.summable hprod_summable
    rw [hf_sum.tsum_eq, hg_sum.tsum_eq, div_mul_eq_mul_div] at hts
    rw [hts]
    exact hcauchy_sum.hasSum
  refine hcauchy_hasSum.congr_fun fun n ↦ Eq.symm ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    rHeterogeneousStirlingSecond_eq_sum_choose_mul_heterogeneousStirlingSecond,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hi0 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) = (n.factorial : ℝ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have ht_pow : t ^ i * t ^ (n - i) = t ^ n := by rw [← pow_add, Nat.add_sub_cancel' hin]
  dsimp only [f, g]
  calc
    heterogeneousStirlingSecond lam i k * (t ^ i / (i.factorial : ℝ)) *
        (degenerateAscFactorial lam (r : ℝ) (n - i) * (t ^ (n - i) / ((n - i).factorial : ℝ)))
        = heterogeneousStirlingSecond lam i k * degenerateAscFactorial lam (r : ℝ) (n - i) *
            ((t ^ i * t ^ (n - i)) / ((i.factorial : ℝ) * ((n - i).factorial : ℝ))) := by ring
    _ = (n.choose i : ℝ) * heterogeneousStirlingSecond lam i k *
          degenerateAscFactorial lam (r : ℝ) (n - i) * (t ^ n / (n.factorial : ℝ)) := by
          rw [ht_pow]
          have hfrac : (1 : ℝ) / ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) =
              (n.choose i : ℝ) / (n.factorial : ℝ) := by
            rw [div_eq_div_iff (mul_ne_zero hi0 hni0) hn0, ← hch]; ring
          calc
            heterogeneousStirlingSecond lam i k * degenerateAscFactorial lam (r : ℝ) (n - i) *
                (t ^ n / ((i.factorial : ℝ) * ((n - i).factorial : ℝ)))
                = heterogeneousStirlingSecond lam i k * degenerateAscFactorial lam (r : ℝ) (n - i) *
                    t ^ n * ((1 : ℝ) / ((i.factorial : ℝ) * ((n - i).factorial : ℝ))) := by ring
            _ = heterogeneousStirlingSecond lam i k * degenerateAscFactorial lam (r : ℝ) (n - i) *
                  t ^ n * ((n.choose i : ℝ) / (n.factorial : ℝ)) := by rw [hfrac]
            _ = (n.choose i : ℝ) * heterogeneousStirlingSecond lam i k *
                  degenerateAscFactorial lam (r : ℝ) (n - i) * (t ^ n / (n.factorial : ℝ)) := by
                ring

/-- `tsum` form (`\eqref{45}`):
$\frac{1}{k!} (e_\lambda^{-1}(-t) - 1)^k e_\lambda^{-r}(-t) =
\sum_{n=0}^{\infty} H_\lambda^{(r)}(n + k + r, k + r) \frac{t^{n + k}}{(n + k)!}$
for all $r, k \in \mathbb{N}$ and $\lambda, t \in \mathbb{R}$ with $|\lambda t| < 1$. -/
theorem tsum_rHeterogeneousStirlingSecond_add_div_factorial (r : ℕ) (lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    ((Real.degenerateExp lam (-1) (-t) - 1) ^ k *
        Real.degenerateExp lam (-(r : ℝ)) (-t)) / (k.factorial : ℝ) =
      ∑' n : ℕ, rHeterogeneousStirlingSecond r lam (n + k) k *
        (t ^ (n + k) / ((n + k).factorial : ℝ)) := by
  have h := hasSum_rHeterogeneousStirlingSecond_div_factorial r lam k ht
  rw [← hasSum_nat_add_iff' k] at h
  have hlow : ∑ i ∈ Finset.range k,
      rHeterogeneousStirlingSecond r lam i k * (t ^ i / (i.factorial : ℝ)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [rHeterogeneousStirlingSecond_eq_zero_of_lt r lam (Finset.mem_range.mp hi), zero_mul]
  rw [hlow, sub_zero] at h
  exact h.tsum_eq.symm

end RealRHeterogeneousStirling

/-! ### Triangular recurrence for heterogeneous $r$-Stirling numbers (`\eqref{46}`) -/

section RHeterogeneousRecurrence

/-- Triangular recurrence relation (`\eqref{46}`) for $k + 1$:
$H_\lambda^{(r)}(n + 1 + r, k + 1 + r) = H_\lambda^{(r)}(n + r, k + r) +
(k + 1 + r + n\lambda) H_\lambda^{(r)}(n + r, k + 1 + r)$
over any commutative ring $A$. -/
theorem rHeterogeneousStirlingSecond_succ_succ {A : Type*} [CommRing A]
    (r : ℕ) (lam : A) (n k : ℕ) :
    rHeterogeneousStirlingSecond r lam (n + 1) (k + 1) =
      rHeterogeneousStirlingSecond r lam n k +
        ((k + 1 : A) + (r : A) + (n : A) * lam) *
          rHeterogeneousStirlingSecond r lam n (k + 1) := by
  rw [rHeterogeneousStirlingSecond_eq_sum_choose_mul_heterogeneousStirlingSecond,
    rHeterogeneousStirlingSecond_eq_sum_choose_mul_heterogeneousStirlingSecond,
    rHeterogeneousStirlingSecond_eq_sum_choose_mul_heterogeneousStirlingSecond]
  rw [Finset.sum_range_succ']
  have hi0 : ((n + 1).choose 0 : A) * heterogeneousStirlingSecond lam 0 (k + 1) *
      degenerateAscFactorial lam (r : A) (n + 1 - 0) = 0 := by simp
  rw [hi0, add_zero]
  have hsplit_i :
      ∑ i ∈ Finset.range (n + 1),
        ((n + 1).choose (i + 1) : A) * heterogeneousStirlingSecond lam (i + 1) (k + 1) *
          degenerateAscFactorial lam (r : A) (n + 1 - (i + 1)) =
      (∑ i ∈ Finset.range (n + 1),
        ((n + 1).choose (i + 1) : A) * heterogeneousStirlingSecond lam i k *
          degenerateAscFactorial lam (r : A) (n - i)) +
      (∑ i ∈ Finset.range (n + 1),
        ((n + 1).choose (i + 1) : A) * ((k + 1 : A) + (i : A) * lam) *
          heterogeneousStirlingSecond lam i (k + 1) *
          degenerateAscFactorial lam (r : A) (n - i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub, heterogeneousStirlingSecond_succ_succ]
    ring
  rw [hsplit_i]
  have hpart1 :
      ∑ i ∈ Finset.range (n + 1),
        ((n + 1).choose (i + 1) : A) * heterogeneousStirlingSecond lam i k *
          degenerateAscFactorial lam (r : A) (n - i) =
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : A) * heterogeneousStirlingSecond lam i k *
          degenerateAscFactorial lam (r : A) (n - i)) +
      (∑ i ∈ Finset.range (n + 1),
        (n.choose (i + 1) : A) * heterogeneousStirlingSecond lam i k *
          degenerateAscFactorial lam (r : A) (n - i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  have hpart2 :
      ∑ i ∈ Finset.range (n + 1),
        ((n + 1).choose (i + 1) : A) * ((k + 1 : A) + (i : A) * lam) *
          heterogeneousStirlingSecond lam i (k + 1) *
          degenerateAscFactorial lam (r : A) (n - i) =
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : A) * ((k + 1 : A) + (i : A) * lam) *
          heterogeneousStirlingSecond lam i (k + 1) *
          degenerateAscFactorial lam (r : A) (n - i)) +
      (∑ i ∈ Finset.range (n + 1),
        (n.choose (i + 1) : A) * ((k + 1 : A) + (i : A) * lam) *
          heterogeneousStirlingSecond lam i (k + 1) *
          degenerateAscFactorial lam (r : A) (n - i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  have hshift_sum :
      (∑ i ∈ Finset.range (n + 1),
        (n.choose (i + 1) : A) * heterogeneousStirlingSecond lam i k *
          degenerateAscFactorial lam (r : A) (n - i)) +
      (∑ i ∈ Finset.range (n + 1),
        (n.choose (i + 1) : A) * ((k + 1 : A) + (i : A) * lam) *
          heterogeneousStirlingSecond lam i (k + 1) *
          degenerateAscFactorial lam (r : A) (n - i)) =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : A) * heterogeneousStirlingSecond lam i (k + 1) *
          ((r : A) + ((n - i : ℕ) : A) * lam) *
          degenerateAscFactorial lam (r : A) (n - i) := by
    have hlhs_zero :
        (n.choose (n + 1) : A) * heterogeneousStirlingSecond lam n k *
          degenerateAscFactorial lam (r : A) (n - n) +
        (n.choose (n + 1) : A) * ((k + 1 : A) + (n : A) * lam) *
          heterogeneousStirlingSecond lam n (k + 1) *
          degenerateAscFactorial lam (r : A) (n - n) = 0 := by
      simp
    have hrhs_zero :
        (n.choose 0 : A) * heterogeneousStirlingSecond lam 0 (k + 1) *
          ((r : A) + ((n - 0 : ℕ) : A) * lam) *
          degenerateAscFactorial lam (r : A) (n - 0) = 0 := by simp
    rw [Finset.sum_range_succ (fun i ↦ (n.choose (i + 1) : A) *
          heterogeneousStirlingSecond lam i k * degenerateAscFactorial lam (r : A) (n - i)) n,
      Finset.sum_range_succ (fun i ↦ (n.choose (i + 1) : A) * ((k + 1 : A) + (i : A) * lam) *
          heterogeneousStirlingSecond lam i (k + 1) *
          degenerateAscFactorial lam (r : A) (n - i)) n,
      Finset.sum_range_succ' (fun i ↦ (n.choose i : A) * heterogeneousStirlingSecond lam i (k + 1) *
          ((r : A) + ((n - i : ℕ) : A) * lam) *
          degenerateAscFactorial lam (r : A) (n - i)) n,
      hrhs_zero, add_zero]
    have hrearr : ∀ a b c d : A, (a + b) + (c + d) = (a + c) + (b + d) := fun _ _ _ _ ↦ by ring
    rw [hrearr, hlhs_zero, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    have hsub : n - i = (n - (i + 1)) + 1 := by omega
    rw [hsub, degenerateAscFactorial_succ, heterogeneousStirlingSecond_succ_succ]
    ring
  rw [hpart1, hpart2]
  have hrearr2 : ∀ a b c d : A, (a + b) + (c + d) = a + ((b + d) + c) := fun _ _ _ _ ↦ by ring
  rw [hrearr2, hshift_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcast : ((n - i : ℕ) : A) = (n : A) - (i : A) := Nat.cast_sub hin
  rw [hcast]
  ring

/-- Boundary recurrence (`\eqref{46}`) at $k = 0$:
$H_\lambda^{(r)}(n + 1 + r, r) = (r + n\lambda) H_\lambda^{(r)}(n + r, r)$
over any commutative ring $A$. -/
theorem rHeterogeneousStirlingSecond_succ_zero {A : Type*} [CommRing A]
    (r : ℕ) (lam : A) (n : ℕ) :
    rHeterogeneousStirlingSecond r lam (n + 1) 0 =
      ((r : A) + (n : A) * lam) * rHeterogeneousStirlingSecond r lam n 0 := by
  rw [rHeterogeneousStirlingSecond_eq_sum_choose_mul_heterogeneousStirlingSecond,
    rHeterogeneousStirlingSecond_eq_sum_choose_mul_heterogeneousStirlingSecond]
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ']
  have hrest_lhs : ∑ i ∈ Finset.range (n + 1),
      ((n + 1).choose (i + 1) : A) * heterogeneousStirlingSecond lam (i + 1) 0 *
        degenerateAscFactorial lam (r : A) (n + 1 - (i + 1)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [heterogeneousStirlingSecond_succ_zero]
  have hrest_rhs : ∑ i ∈ Finset.range n,
      (n.choose (i + 1) : A) * heterogeneousStirlingSecond lam (i + 1) 0 *
        degenerateAscFactorial lam (r : A) (n - (i + 1)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [heterogeneousStirlingSecond_succ_zero]
  rw [hrest_lhs, hrest_rhs, zero_add, zero_add]
  simp [degenerateAscFactorial_succ]
  ring

end RHeterogeneousRecurrence

/-! ### Heterogeneous $r$-Bell polynomials and degree-shift (`\eqref{47}`--`\eqref{50}`) -/

section RHeterogeneousBell

variable {A : Type*} [CommRing A]

/-- The heterogeneous $r$-Bell polynomial
$H_{n, \lambda}^{(r)}(x) = \sum_{k=0}^{n} H_\lambda^{(r)}(n + r, k + r)\, x^k$ (`\eqref{47}`)
over any commutative ring $A$. -/
def rHeterogeneousBellPoly (r : ℕ) (lam x : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), rHeterogeneousStirlingSecond r lam n k * x ^ k

/-- Unfolding identity for `rHeterogeneousBellPoly`. -/
theorem rHeterogeneousBellPoly_def (r : ℕ) (lam x : A) (n : ℕ) :
    rHeterogeneousBellPoly r lam x n =
      ∑ k ∈ Finset.range (n + 1), rHeterogeneousStirlingSecond r lam n k * x ^ k := rfl

/-- The $n$-th heterogeneous $r$-Bell number $H_{n, \lambda}^{(r)} = H_{n, \lambda}^{(r)}(1)$. -/
def rHeterogeneousBellNum (r : ℕ) (lam : A) (n : ℕ) : A :=
  rHeterogeneousBellPoly r lam 1 n

/-- Unfolding identity for `rHeterogeneousBellNum`. -/
theorem rHeterogeneousBellNum_def (r : ℕ) (lam : A) (n : ℕ) :
    rHeterogeneousBellNum r lam n = rHeterogeneousBellPoly r lam 1 n := rfl

/-- Base evaluation $H_{0, \lambda}^{(r)}(x) = 1$. -/
@[simp, grind =] theorem rHeterogeneousBellPoly_zero (r : ℕ) (lam x : A) :
    rHeterogeneousBellPoly r lam x 0 = 1 := by simp [rHeterogeneousBellPoly_def]

/-- Specialization at $r = 0$: $H_{n, \lambda}^{(0)}(x) = H_{n, \lambda}(x)$. -/
@[simp, grind =] theorem rHeterogeneousBellPoly_zero_left (lam x : A) (n : ℕ) :
    rHeterogeneousBellPoly 0 lam x n = heterogeneousBellPoly lam x n := by
  simp [rHeterogeneousBellPoly_def, heterogeneousBellPoly_def]

/-- Specialization at $\lambda = 0$: $H_{n, 0}^{(r)}(x) = B_{r, n}(x)$. -/
@[simp, grind =] theorem rHeterogeneousBellPoly_zero_param (r : ℕ) (x : A) (n : ℕ) :
    rHeterogeneousBellPoly r (0 : A) x n = Combinatorics.rBellPoly r n x := by
  simp [rHeterogeneousBellPoly_def, Combinatorics.rBellPoly_def]

/-- Evaluation at $x = 1$ recovers `rHeterogeneousBellNum`. -/
@[simp, grind =] theorem rHeterogeneousBellPoly_one_eval (r : ℕ) (lam : A) (n : ℕ) :
    rHeterogeneousBellPoly r lam 1 n = rHeterogeneousBellNum r lam n := rfl

/-- Binomial convolution connecting $H_{n, \lambda}^{(r)}(x)$ and $H_{i, \lambda}(x)$:
$H_{n, \lambda}^{(r)}(x) = \sum_{i=0}^{n} \binom{n}{i} H_{i, \lambda}(x)\,
\langle r \rangle_{n - i, \lambda}$. -/
theorem rHeterogeneousBellPoly_eq_sum_choose_mul_heterogeneousBellPoly
    (r : ℕ) (lam x : A) (n : ℕ) :
    rHeterogeneousBellPoly r lam x n =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : A) * heterogeneousBellPoly lam x i *
          degenerateAscFactorial lam (r : A) (n - i) := by
  rw [rHeterogeneousBellPoly_def]
  simp_rw [rHeterogeneousStirlingSecond_eq_sum_choose_mul_heterogeneousStirlingSecond,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [heterogeneousBellPoly_def, Finset.mul_sum, Finset.sum_mul]
  have hext :
      ∑ k ∈ Finset.range (i + 1),
        (n.choose i : A) * (heterogeneousStirlingSecond lam i k * x ^ k) *
          degenerateAscFactorial lam (r : A) (n - i) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose i : A) * (heterogeneousStirlingSecond lam i k * x ^ k) *
          degenerateAscFactorial lam (r : A) (n - i) := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hin)) fun k _ hki ↦ ?_
    have hik : i < k := by simp only [Finset.mem_range, not_lt] at hki; omega
    rw [heterogeneousStirlingSecond_eq_zero_of_lt lam hik, zero_mul, mul_zero, zero_mul]
  rw [hext]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

end RHeterogeneousBell

section RHeterogeneousBellGenerating

/-- Formal exponential generating series
$\sum_{n=0}^{\infty} H_{n, \lambda}^{(r)}(x) \frac{X^n}{n!} \in R\llbracket X \rrbracket$
of the heterogeneous $r$-Bell polynomials over a commutative $\mathbb{Q}$-algebra $R$. -/
def rHetBellSeries (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) (lam x : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * rHeterogeneousBellPoly r lam x n

/-- Coefficient of $X^n$ in `rHetBellSeries R r lam x`. -/
@[simp, grind =] theorem coeff_rHetBellSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : ℕ) (lam x : R) (n : ℕ) :
    PowerSeries.coeff n (rHetBellSeries R r lam x) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * rHeterogeneousBellPoly r lam x n :=
  PowerSeries.coeff_mk _ _

/-- Formal exponential generating identity (`\eqref{48}`):
$\exp\!\bigl(x(e_\lambda^{-1}(-X) - 1)\bigr)\, e_\lambda^{-r}(-X) =
\sum_{n=0}^{\infty} H_{n, \lambda}^{(r)}(x) \frac{X^n}{n!}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem exp_C_mul_degExp_sub_one_mul_degExp_eq_rHetBellSeries
    {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (lam x : R) :
    ((PowerSeries.exp R).subst
        (PowerSeries.C x * ((PowerSeries.degExp lam (-1)).rescale (-1) - 1))) *
      (PowerSeries.degExp lam (-(r : R))).rescale (-1) =
    rHetBellSeries R r lam x := by
  rw [exp_C_mul_degExp_neg_one_rescale_neg_one_sub_one]
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_rHetBellSeries, rHeterogeneousBellPoly_eq_sum_choose_mul_heterogeneousBellPoly,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [coeff_hetBellSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_degExp,
    Algebra.smul_def, degenerateDescFactorial_neg_arg]
  have hfac :
      algebraMap ℚ R (1 / (i.factorial : ℚ)) * algebraMap ℚ R ((n - i).factorial : ℚ)⁻¹ =
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.choose i : R) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul]
    congr 1
    have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hni0 : ((n - i).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hch : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
    field_simp [hi0, hni0, hn0]
    linarith
  have hni_pow : (-1 : R) ^ (n - i) * (-1 : R) ^ (n - i) = 1 := by
    rw [← pow_add, ← two_mul, mul_comm 2 (n - i), mul_comm, pow_mul]
    norm_num
  calc
    algebraMap ℚ R (1 / (i.factorial : ℚ)) * heterogeneousBellPoly lam x i *
        ((-1 : R) ^ (n - i) *
          (algebraMap ℚ R ((n - i).factorial : ℚ)⁻¹ *
            ((-1 : R) ^ (n - i) * degenerateAscFactorial lam (r : R) (n - i))))
        = (algebraMap ℚ R (1 / (i.factorial : ℚ)) *
            algebraMap ℚ R ((n - i).factorial : ℚ)⁻¹) *
          heterogeneousBellPoly lam x i * degenerateAscFactorial lam (r : R) (n - i) *
          ((-1 : R) ^ (n - i) * (-1 : R) ^ (n - i)) := by ring
    _ = algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          ((n.choose i : R) * heterogeneousBellPoly lam x i *
            degenerateAscFactorial lam (r : R) (n - i)) := by rw [hfac, hni_pow]; ring

/-- Convergent real exponential generating series (`\eqref{48}`):
$\sum_{n=0}^{\infty} H_{n, \lambda}^{(r)}(x) \frac{t^n}{n!} =
\exp\!\bigl(x(e_\lambda^{-1}(-t) - 1)\bigr)\, e_\lambda^{-r}(-t)$
for all $r \in \mathbb{N}$ and $\lambda, x, t \in \mathbb{R}$ with $|\lambda t| < 1$. -/
theorem hasSum_rHeterogeneousBellPoly (r : ℕ) (lam x : ℝ) {t : ℝ} (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ rHeterogeneousBellPoly r lam x n * (t ^ n / (n.factorial : ℝ)))
      (Real.exp (x * (Real.degenerateExp lam (-1) (-t) - 1)) *
        Real.degenerateExp lam (-(r : ℝ)) (-t)) := by
  have hneg : |(-lam) * t| < 1 := by simpa [neg_mul, abs_neg] using ht
  let f : ℕ → ℝ := fun i ↦ heterogeneousBellPoly lam x i * (t ^ i / (i.factorial : ℝ))
  let g : ℕ → ℝ := fun j ↦ degenerateAscFactorial lam (r : ℝ) j * (t ^ j / (j.factorial : ℝ))
  have hf_sum : HasSum f (Real.exp (x * (Real.degenerateExp lam (-1) (-t) - 1))) :=
    hasSum_heterogeneousBellPoly lam x ht
  have hg_sum : HasSum g (Real.degenerateExp lam (-(r : ℝ)) (-t)) := by
    rw [degenerateExp_neg_natCast_neg_eq]
    refine (Real.hasSum_degenerateExp hneg).congr_fun fun j ↦ ?_
    dsimp only [g]
    rw [degenerateAscFactorial_eq_degenerateDescFactorial_neg]
  have hf_norm : Summable (fun i ↦ ‖f i‖) := by
    have ht_abs : |(|lam| * abs t)| < 1 := by
      rw [abs_mul, abs_abs, abs_abs, ← abs_mul]; exact ht
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (hasSum_heterogeneousBellPoly |lam| |x| ht_abs).summable
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [heterogeneousBellPoly_def, heterogeneousBellPoly_def]
    calc
      |∑ k ∈ Finset.range (i + 1), heterogeneousStirlingSecond lam i k * x ^ k|
          ≤ ∑ k ∈ Finset.range (i + 1),
              |heterogeneousStirlingSecond lam i k * x ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range (i + 1),
            |heterogeneousStirlingSecond lam i k| * |x| ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_pow]
      _ ≤ ∑ k ∈ Finset.range (i + 1),
            heterogeneousStirlingSecond |lam| i k * |x| ^ k := by
          refine Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg x) k)
          rw [heterogeneousStirlingSecond_def, heterogeneousStirlingSecond_def]
          calc
            |∑ m ∈ Finset.range (i + 1),
                degenerateStirlingFirst (-lam) i m * (m.stirlingSecond k : ℝ)|
                ≤ ∑ m ∈ Finset.range (i + 1),
                    |degenerateStirlingFirst (-lam) i m| * (m.stirlingSecond k : ℝ) := by
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _)
                    (Finset.sum_le_sum fun m _ ↦ ?_)
                  rw [abs_mul, Nat.abs_cast]
            _ = ∑ m ∈ Finset.range (i + 1),
                  degenerateStirlingFirst (-|lam|) i m * (m.stirlingSecond k : ℝ) := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [abs_degenerateStirlingFirst_real]
  have hg_norm : Summable (fun j ↦ ‖g j‖) := by
    have ht_abs : |(-|lam|) * abs t| < 1 := by
      rw [abs_mul, abs_neg, abs_abs, abs_abs, ← abs_mul]; exact ht
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (Real.hasSum_degenerateExp (x := (r : ℝ)) ht_abs).summable
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast,
      ← degenerateAscFactorial_eq_degenerateDescFactorial_neg]
    exact mul_le_mul_of_nonneg_right (abs_degenerateAscFactorial_natCast_le lam r j)
      (by positivity)
  have hprod_norm : Summable (fun x : ℕ × ℕ ↦ ‖f x.1‖ * ‖g x.2‖) :=
    hf_norm.mul_of_nonneg hg_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hprod_summable : Summable (fun x : ℕ × ℕ ↦ f x.1 * g x.2) :=
    Summable.of_norm (by simpa only [norm_mul] using hprod_norm)
  have hcauchy_sum : Summable (fun n : ℕ ↦ ∑ ab ∈ Finset.antidiagonal n, f ab.1 * g ab.2) :=
    summable_sum_mul_antidiagonal_of_summable_mul hprod_summable
  have hcauchy_hasSum : HasSum (fun n : ℕ ↦ ∑ ab ∈ Finset.antidiagonal n, f ab.1 * g ab.2)
      (Real.exp (x * (Real.degenerateExp lam (-1) (-t) - 1)) *
        Real.degenerateExp lam (-(r : ℝ)) (-t)) := by
    have hts := hf_sum.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal
      hg_sum.summable hprod_summable
    rw [hf_sum.tsum_eq, hg_sum.tsum_eq] at hts
    rw [hts]
    exact hcauchy_sum.hasSum
  refine hcauchy_hasSum.congr_fun fun n ↦ Eq.symm ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    rHeterogeneousBellPoly_eq_sum_choose_mul_heterogeneousBellPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hi0 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) = (n.factorial : ℝ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have ht_pow : t ^ i * t ^ (n - i) = t ^ n := by rw [← pow_add, Nat.add_sub_cancel' hin]
  dsimp only [f, g]
  calc
    heterogeneousBellPoly lam x i * (t ^ i / (i.factorial : ℝ)) *
        (degenerateAscFactorial lam (r : ℝ) (n - i) * (t ^ (n - i) / ((n - i).factorial : ℝ)))
        = heterogeneousBellPoly lam x i * degenerateAscFactorial lam (r : ℝ) (n - i) *
            ((t ^ i * t ^ (n - i)) / ((i.factorial : ℝ) * ((n - i).factorial : ℝ))) := by ring
    _ = (n.choose i : ℝ) * heterogeneousBellPoly lam x i *
          degenerateAscFactorial lam (r : ℝ) (n - i) * (t ^ n / (n.factorial : ℝ)) := by
          rw [ht_pow]
          have hfrac : (1 : ℝ) / ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) =
              (n.choose i : ℝ) / (n.factorial : ℝ) := by
            rw [div_eq_div_iff (mul_ne_zero hi0 hni0) hn0, ← hch]; ring
          calc
            heterogeneousBellPoly lam x i * degenerateAscFactorial lam (r : ℝ) (n - i) *
                (t ^ n / ((i.factorial : ℝ) * ((n - i).factorial : ℝ)))
                = heterogeneousBellPoly lam x i * degenerateAscFactorial lam (r : ℝ) (n - i) *
                    t ^ n * ((1 : ℝ) / ((i.factorial : ℝ) * ((n - i).factorial : ℝ))) := by ring
            _ = heterogeneousBellPoly lam x i * degenerateAscFactorial lam (r : ℝ) (n - i) *
                  t ^ n * ((n.choose i : ℝ) / (n.factorial : ℝ)) := by rw [hfrac]
            _ = (n.choose i : ℝ) * heterogeneousBellPoly lam x i *
                  degenerateAscFactorial lam (r : ℝ) (n - i) * (t ^ n / (n.factorial : ℝ)) := by
                ring

/-- `tsum` form (`\eqref{48}`):
$\exp\!\bigl(x(e_\lambda^{-1}(-t) - 1)\bigr)\, e_\lambda^{-r}(-t) =
\sum_{n=0}^{\infty} H_{n, \lambda}^{(r)}(x) \frac{t^n}{n!}$
for all $r \in \mathbb{N}$ and $\lambda, x, t \in \mathbb{R}$ with $|\lambda t| < 1$. -/
theorem tsum_rHeterogeneousBellPoly (r : ℕ) (lam x : ℝ) {t : ℝ} (ht : |lam * t| < 1) :
    Real.exp (x * (Real.degenerateExp lam (-1) (-t) - 1)) *
        Real.degenerateExp lam (-(r : ℝ)) (-t) =
      ∑' n : ℕ, rHeterogeneousBellPoly r lam x n * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_rHeterogeneousBellPoly r lam x ht).tsum_eq.symm

/-- Generating-function derivative identity (`\eqref{49}`):
$\frac{\mathrm{d}}{\mathrm{d}X} \sum_{n=0}^{\infty} H_{n, \lambda}(x) \frac{X^n}{n!} =
\sum_{n=0}^{\infty} H_{n + 1, \lambda}(x) \frac{X^n}{n!}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem derivative_hetBellSeries {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    PowerSeries.derivative (hetBellSeries R lam x) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * heterogeneousBellPoly lam x (n + 1) := by
  ext n
  simp only [PowerSeries.coeff_derivative, coeff_hetBellSeries, PowerSeries.coeff_mk]
  have hfac :
      algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) * ((n + 1 : ℕ) : R) =
        algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
  calc
    algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
        heterogeneousBellPoly lam x (n + 1) * ((n : R) + 1)
        = (algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) * ((n : R) + 1)) *
            heterogeneousBellPoly lam x (n + 1) := by ring
    _ = algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          heterogeneousBellPoly lam x (n + 1) := by
          have hfac' : algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) * ((n : R) + 1) =
              algebraMap ℚ R (1 / (n.factorial : ℚ)) := by exact_mod_cast hfac
          rw [hfac']

/-- Polynomial degree-shift identity (`\eqref{50}`, first form):
$H_{n + 1, \lambda}(x) = x \sum_{k=0}^{n} H_\lambda(n + 1, k + 1)\, x^k$
over any commutative ring $A$. -/
theorem heterogeneousBellPoly_succ_eq_mul_sum {A : Type*} [CommRing A]
    (lam x : A) (n : ℕ) :
    heterogeneousBellPoly lam x (n + 1) =
      x * ∑ k ∈ Finset.range (n + 1), heterogeneousStirlingSecond lam (n + 1) (k + 1) * x ^ k := by
  rw [heterogeneousBellPoly_def, Finset.sum_range_succ', heterogeneousStirlingSecond_succ_zero,
    zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_succ']
  ring

/-- Polynomial degree-shift identity (`\eqref{50}`, second form):
$H_{n + 1, \lambda}(x) = \sum_{k=1}^{n + 1} H_\lambda(n + 1, k)\, x^k$
over any commutative ring $A$. -/
theorem heterogeneousBellPoly_succ_eq_sum_Icc {A : Type*} [CommRing A]
    (lam x : A) (n : ℕ) :
    heterogeneousBellPoly lam x (n + 1) =
      ∑ k ∈ Finset.Icc 1 (n + 1), heterogeneousStirlingSecond lam (n + 1) k * x ^ k := by
  rw [heterogeneousBellPoly_def, Finset.sum_range_succ', heterogeneousStirlingSecond_succ_zero,
    zero_mul, add_zero]
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k₁ _ k₂ _ heq; omega
  · intro m hm; rw [Finset.mem_Icc] at hm
    exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

end RHeterogeneousBellGenerating

/-! ### Non-vacuity and intended-domain separation witnesses -/

section NonVacuityWitnesses

/-- Concrete intended-domain witness confirming that for nontrivial parameters
($\lambda = 2$, $r = 1$, $n = 2$, $x = 3$), the heterogeneous Stirling numbers,
$r$-Stirling numbers, and $r$-Bell polynomials are simultaneously well-defined, non-degenerate,
and strictly distinct from both the Stirling ($\lambda = 0$) and Lah ($\lambda = 1$)
specializations. -/
theorem exists_nontrivial_heterogeneous_witness :
    ∃ (lam x : ℚ) (r n : ℕ),
      lam ≠ 0 ∧ lam ≠ 1 ∧ 0 < r ∧ 0 < n ∧
      heterogeneousStirlingSecond lam n 1 ≠ (n.stirlingSecond 1 : ℚ) ∧
      heterogeneousStirlingSecond lam n 1 ≠ (Nat.lahNumber n 1 : ℚ) ∧
      rHeterogeneousBellPoly r lam x n ≠ heterogeneousBellPoly lam x n ∧
      rHeterogeneousBellPoly r lam x n ≠ Combinatorics.rBellPoly r n x := by
  refine ⟨2, 3, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [heterogeneousStirlingSecond_def, rHeterogeneousBellPoly_def,
      rHeterogeneousStirlingSecond_def, heterogeneousBellPoly_def, Combinatorics.rBellPoly_def,
      degenerateStirlingSecond_def, Finset.sum_range_succ, degenerateStirlingFirst_def,
      Nat.signedStirlingFirst_def, Nat.rStirlingSecond_one_left,
      Nat.stirlingFirst, Nat.stirlingSecond]

end NonVacuityWitnesses

end Papers.arxiv_2503_23473
