module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen Cung, Son Duong Hong, "On the
   largest prime divisor of polynomial and related problem", arXiv:2503.07793,
   https://arxiv.org/abs/2503.07793. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import PaperLib.NumberTheory.EulerProduct.MertensProduct

/-!
# Number-Theoretic and Polynomial Preliminaries

This module formalizes the Section 2 background results of Cung and Duong Hong
(`arXiv:2503.07793v1`), proving every external theorem under standard Lean axioms:

1. **Schur's theorem** (`exists_infinite_prime_divisors_poly`, `exists_prime_divisor_poly_gt`):
   every nonconstant polynomial $f(x) \in \mathbb{Z}[x]$ has infinitely many prime divisors $p$
   (primes dividing $f(n)$ for some $n \in \mathbb{N}$).
2. **Legendre's formula** (`factorization_factorial_eq_sum`, `div_le_factorization_factorial`):
   the $p$-adic valuation of $n!$ equals
   $\sum_{i=1}^{\lfloor \log_p n \rfloor} \lfloor n/p^i \rfloor$ and is at least
   $\lfloor n/p \rfloor$.
3. **Cyclotomic polynomial properties**: degree $\varphi(n)$, monicity over $\mathbb{Z}$,
   $X^n - 1 = \prod_{d \mid n} \Phi_d(X)$, and self-reciprocity of $\Phi_n(X)$ for $n \ge 2$.
4. **Chebyshev polynomial properties**: composition $T_{mn}(X) = T_m(T_n(X))$, construction and
   evaluation of the reciprocal-cyclotomic polynomials $\psi_k(X) \in \mathbb{Z}[X]$ satisfying
   $\psi_k(z + z^{-1}) = z^{-\varphi(k)/2} \Phi_k(z)$ for $k \ge 3$, and the factorization
   $2 T_n(X) = \prod_{d \mid n,\, n/d \text{ odd}} \psi_{4d}(2X)$ in $\mathbb{Z}[X]$.
5. **Divergence of prime reciprocal products** (`tendsto_prod_prime_div_sub_one`,
   `exists_finset_primes_gt_prod_gt`):
   $\lim_{N \to \infty} \prod_{m \le p \le N} \frac{p}{p-1} = \infty$.

## Main declarations

- `Papers.arxiv_2503_07793.exists_infinite_prime_divisors_poly`: Schur's theorem for
  $\mathbb{Z}[X]$.
- `Papers.arxiv_2503_07793.factorization_factorial_eq_sum`: Legendre's formula for $\nu_p(n!)$.
- `Papers.arxiv_2503_07793.invCyclotomicPoly`: polynomial $\psi_k(X) \in \mathbb{Z}[X]$ for
  $k \ge 3$.
- `Papers.arxiv_2503_07793.two_mul_chebyshevT_eq_prod_invCyclotomicPoly`: factorization
  $2 T_n(X) = \prod_{d \mid n,\, \mathrm{Odd}(n/d)} \psi_{4d}(2X)$.
- `Papers.arxiv_2503_07793.tendsto_prod_prime_div_sub_one`: divergence of
  $\prod_{m \le p \le N} p/(p-1)$.

## Source correspondence

- `main.tex`, Section 2, Theorem 2.1 (lines 55–57):
  `exists_infinite_prime_divisors_poly`, `exists_prime_divisor_poly_gt`.
- `main.tex`, Section 2, Theorem 2.2 (lines 59–61):
  `factorization_factorial_eq_sum`, `div_le_factorization_factorial`.
- `main.tex`, Section 2, Cyclotomic & Chebyshev properties
  (lines 63–84): `natDegree_cyclotomic_int`, `cyclotomic_int_monic`,
  `prod_cyclotomic_int_eq_X_pow_sub_one`, `chebyshev_T_mul`, `invCyclotomicPoly`, and
  `two_mul_chebyshevT_eq_prod_invCyclotomicPoly`.
- `main.tex`, Section 2, Corollary 2.4 (lines 90–92):
  `tendsto_prod_prime_div_sub_one`, `exists_finset_primes_gt_prod_gt`.

## Formalization notes

- In Section 2 (line 77 of `main.tex`), the Chebyshev recurrence is written as
  $T_{n+1}(x) = x T_n(x) - T_{n-1}(x)$, omitting the factor of $2$; the paper's subsequent
  identities and results use the standard Chebyshev polynomials of the first kind
  `Polynomial.Chebyshev.T ℤ n` satisfying $T_{n+1}(x) = 2x T_n(x) - T_{n-1}(x)$. See
  `README.md#formalization-notes`.
-/

open scoped BigOperators Polynomial
open Polynomial Finset Filter

namespace Papers.arxiv_2503_07793

public section

private lemma sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot _ => simp [Finset.sum_insert hnot]

private lemma eval₂_sum_finset {ι R S : Type*} [Semiring R] [CommSemiring S] (f : R →+* S)
    (x : S) (s : Finset ι) (g : ι → R[X]) :
    eval₂ f x (∑ i ∈ s, g i) = ∑ i ∈ s, eval₂ f x (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, ih]

private lemma eval_sum_finset {ι R : Type*} [CommSemiring R] (x : R) (s : Finset ι)
    (g : ι → R[X]) : (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, ih]

/-! ### 1. Schur's Theorem on Prime Divisors of Nonconstant Integer Polynomials -/

private lemma dvd_coeff_linear_shift_pow (x₀ c : ℤ) (j : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    c ∣ ((C x₀ + C c * X) ^ j).coeff i := by
  induction j generalizing i with
  | zero =>
    rw [pow_zero, coeff_one, ite_eq_right (by omega)]
    exact dvd_zero c
  | succ j ih =>
    rw [pow_succ, coeff_mul]
    refine Finset.dvd_sum fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases eq_or_ne p.2 0 with hp2 | hp2
    · rw [hp2, add_zero] at hp; subst hp
      rw [hp2, coeff_add, coeff_C_zero, coeff_C_mul_X, ite_eq_right (by omega), add_zero]
      exact dvd_mul_of_dvd_left (ih hi) _
    · rcases eq_or_ne p.2 1 with hp2' | hp2'
      · rw [hp2', coeff_add, coeff_C, ite_eq_right one_ne_zero, zero_add, coeff_C_mul_X,
          ite_eq_left rfl]
        exact dvd_mul_of_dvd_right (dvd_refl c) _
      · rw [coeff_add, coeff_C, ite_eq_right (by omega), zero_add, coeff_C_mul_X,
          ite_eq_right (by omega), mul_zero]
        exact dvd_zero c

private lemma exists_normalized_shift_poly {f : ℤ[X]} (hf : 1 ≤ f.natDegree) {x₀ : ℤ}
    (hx₀ : f.eval x₀ ≠ 0) :
    ∃ g : ℤ[X], g.eval 0 = 1 ∧ 1 ≤ g.natDegree ∧
      ∀ y : ℤ, f.eval (x₀ + f.eval x₀ * y) = f.eval x₀ * g.eval y := by
  set c := f.eval x₀
  set F : ℤ[X] := f.comp (C x₀ + C c * X)
  have hF_eval : ∀ y : ℤ, F.eval y = f.eval (x₀ + c * y) := fun y ↦ by simp [F]
  have hF_deg : F.natDegree = f.natDegree := by
    rw [natDegree_comp, add_comm (C x₀), natDegree_add_C, natDegree_C_mul_X c hx₀, mul_one]
  have hdvd_coeff : ∀ i : ℕ, c ∣ F.coeff i := fun i ↦ by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [coeff_zero_eq_eval_zero, hF_eval, mul_zero, add_zero]
    · have hF_sum : F = ∑ j ∈ Finset.range (f.natDegree + 1),
          C (f.coeff j) * (C x₀ + C c * X) ^ j := by
        rw [show F = f.comp (C x₀ + C c * X) from rfl, comp_eq_sum_left,
          Polynomial.sum_over_range _ (by simp)]
      rw [hF_sum, sum_coeff]
      refine Finset.dvd_sum fun j _ ↦ ?_
      rw [coeff_C_mul]
      exact dvd_mul_of_dvd_right (dvd_coeff_linear_shift_pow x₀ c j (by omega)) _
  let g : ℤ[X] := ∑ i ∈ Finset.range (F.natDegree + 1), monomial i (F.coeff i / c)
  have hg_mul : C c * g = F := by
    ext i
    rw [coeff_C_mul]
    by_cases hi : i ≤ F.natDegree
    · simp only [g, sum_coeff]
      rw [Finset.sum_eq_single i]
      · simp only [coeff_monomial, Finsupp.single_eq_same]
        exact Int.mul_ediv_cancel' (hdvd_coeff i)
      · intro j _ hji; simp [coeff_monomial, hji]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot
    · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi)]
      simp only [g, sum_coeff]
      rw [Finset.sum_eq_zero (fun j hj ↦ ?_), mul_zero]
      have hj' : j ≤ F.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      simp [coeff_monomial, show j ≠ i by omega]
  have hg_deg : g.natDegree = f.natDegree := by
    have h1 : (C c * g).natDegree = g.natDegree := natDegree_C_mul hx₀
    rw [hg_mul, hF_deg] at h1; exact h1.symm
  have hg_eval : ∀ y : ℤ, f.eval (x₀ + c * y) = c * g.eval y := fun y ↦ by
    rw [← hF_eval, ← hg_mul, eval_mul, eval_C]
  have hg0 : g.eval 0 = 1 := by
    have h0 := hg_eval 0
    rw [mul_zero, add_zero] at h0
    exact mul_left_cancel₀ hx₀ (h0.symm.trans (mul_one c).symm)
  exact ⟨g, hg0, hg_deg.symm ▸ hf, hg_eval⟩

private lemma exists_nat_forall_ge_natAbs_eval_ge_two {g : ℤ[X]} (hg : 1 ≤ g.natDegree) :
    ∃ Y : ℕ, ∀ y : ℤ, Y ≤ y.natAbs → 2 ≤ (g.eval y).natAbs := by
  have hg_ne : g ≠ 0 := fun h0 ↦ by simp [h0] at hg
  set m := g.natDegree
  set B : ℤ := ∑ j ∈ Finset.range m, |g.coeff j|
  refine ⟨B.toNat + 3, fun y hy ↦ ?_⟩
  have hy_B : (B.toNat + 3 : ℤ) ≤ |y| := by
    have : (B.toNat + 3 : ℤ) ≤ (y.natAbs : ℤ) := by exact_mod_cast hy
    linarith [Int.natCast_natAbs y]
  have hy_ge3 : (3 : ℤ) ≤ |y| := by omega
  have hy_gt_B : B + 2 < |y| := by linarith [Int.self_le_toNat B]
  have hlow : |∑ j ∈ Finset.range m, g.coeff j * y ^ j| ≤ B * |y| ^ (m - 1) := by
    calc |∑ j ∈ Finset.range m, g.coeff j * y ^ j|
      _ ≤ ∑ j ∈ Finset.range m, |g.coeff j * y ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range m, |g.coeff j| * |y| ^ j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_pow]
      _ ≤ ∑ j ∈ Finset.range m, |g.coeff j| * |y| ^ (m - 1) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith) (by have := Finset.mem_range.mp hj; omega))
          (abs_nonneg _)
      _ = B * |y| ^ (m - 1) := by rw [← Finset.sum_mul]
  have hlead_ge1 : (1 : ℤ) ≤ |g.leadingCoeff| := by
    have hpos : (0 : ℤ) < |g.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hg_ne)
    omega
  have htop : |y| ^ m ≤ |g.leadingCoeff * y ^ m| := by
    rw [abs_mul, abs_pow]; nlinarith [pow_pos (by linarith : (0 : ℤ) < |y|) m]
  have hpow_diff : B * |y| ^ (m - 1) + 2 ≤ |y| ^ m := by
    have h1 : (B + 2) * |y| ^ (m - 1) ≤ |y| * |y| ^ (m - 1) :=
      mul_le_mul_of_nonneg_right hy_gt_B.le (pow_nonneg (abs_nonneg y) _)
    rw [← pow_succ', show m - 1 + 1 = m by omega] at h1
    nlinarith [one_le_pow₀ (by linarith : (1 : ℤ) ≤ |y|) (n := m - 1)]
  have htri : |g.leadingCoeff * y ^ m| ≤
      |g.eval y| + |∑ j ∈ Finset.range m, g.coeff j * y ^ j| := by
    set a : ℤ := g.leadingCoeff * y ^ m
    set b : ℤ := ∑ j ∈ Finset.range m, g.coeff j * y ^ j
    have hev : g.eval y = a + b := by rw [eval_eq_sum_range, Finset.sum_range_succ, add_comm]; rfl
    rw [hev]
    calc |a| = |(a + b) + (-b)| := congr_arg abs (by ring)
      _ ≤ |a + b| + |-b| := abs_add_le (a + b) (-b)
      _ = |a + b| + |b| := by rw [abs_neg]
  have habs_ge2 : (2 : ℤ) ≤ |g.eval y| := by linarith
  have hcast : ((g.eval y).natAbs : ℤ) = |g.eval y| := Int.natCast_natAbs _
  omega

/-- **Schur's theorem**: every nonconstant polynomial `f : ℤ[X]` has infinitely many prime
divisors `p` (primes dividing `f.eval (n : ℤ)` for some `n : ℕ`). -/
theorem exists_infinite_prime_divisors_poly {f : ℤ[X]} (hf : 1 ≤ f.natDegree) :
    Set.Infinite {p : ℕ | p.Prime ∧ ∃ n : ℕ, (p : ℤ) ∣ f.eval (n : ℤ)} := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, f.eval (n₀ : ℤ) ≠ 0 := by
    by_contra hall; push Not at hall
    have hinf := Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))
    exact hf_ne (Polynomial.eq_zero_of_infinite_isRoot f
      (hinf.mono fun _ hz ↦ by rcases hz with ⟨n, rfl⟩; exact hall n))
  obtain ⟨g, hg0, hg_deg, hg_eval⟩ := exists_normalized_shift_poly hf hn₀
  set S := hfin.toFinset
  set c := f.eval (n₀ : ℤ)
  set P : ℕ := ∏ p ∈ S, p
  have hP_pos : 0 < P := Finset.prod_pos fun p hp ↦ ((Set.Finite.mem_toFinset hfin).mp hp).1.pos
  obtain ⟨Y, hY⟩ := exists_nat_forall_ge_natAbs_eval_ge_two hg_deg
  set k : ℕ := Y + 1
  obtain ⟨sgn, hsgn, hsgn_abs⟩ : ∃ sgn : ℤ, (c.natAbs : ℤ) = c * sgn ∧ sgn.natAbs = 1 := by
    by_cases hc : 0 ≤ c
    · exact ⟨1, by rw [Int.natAbs_of_nonneg hc, mul_one], rfl⟩
    · exact ⟨-1, by rw [Int.ofNat_natAbs_of_nonpos (by omega), mul_neg_one], rfl⟩
  set y : ℤ := sgn * (k : ℤ) * (P : ℤ)
  have hy_abs : y.natAbs = k * P := by
    simp only [y, Int.natAbs_mul, hsgn_abs, one_mul, Int.natAbs_natCast]
  have hy_ge_Y : Y ≤ y.natAbs := by
    rw [hy_abs]; have := Nat.le_mul_of_pos_right k hP_pos; omega
  have hg_ge2 : 2 ≤ (g.eval y).natAbs := hY y hy_ge_Y
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : (g.eval y).natAbs ≠ 1)
  have hq_dvd_g : (q : ℤ) ∣ g.eval y := Int.ofNat_dvd_left.mpr hq_dvd
  have hq_mem : q ∈ S := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨hq_prime, n₀ + c.natAbs * (k * P), ?_⟩
    have harg : ((n₀ + c.natAbs * (k * P) : ℕ) : ℤ) = (n₀ : ℤ) + c * y := by
      rw [Nat.cast_add, Nat.cast_mul, hsgn]; simp only [y, Nat.cast_mul]; ring
    rw [harg, hg_eval]
    exact dvd_mul_of_dvd_right hq_dvd_g c
  have hq_dvd_y : (q : ℤ) ∣ y :=
    dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Finset.dvd_prod_of_mem _ hq_mem)) _
  have hy_dvd_sub : y ∣ g.eval y - 1 := by simpa [hg0] using sub_dvd_eval_sub y 0 g
  have hq_dvd_one : (q : ℤ) ∣ 1 := by
    simpa using dvd_sub hq_dvd_g (dvd_trans hq_dvd_y hy_dvd_sub)
  exact absurd (Nat.le_of_dvd zero_lt_one (Int.ofNat_dvd.mp hq_dvd_one))
    (not_le.mpr hq_prime.one_lt)

/-- For any nonconstant `f : ℤ[X]` and bound `B : ℕ`, there exists a prime `q > B` and `l : ℕ`
such that `(q : ℤ) ∣ f.eval (l : ℤ)`. -/
theorem exists_prime_divisor_poly_gt {f : ℤ[X]} (hf : 1 ≤ f.natDegree) (B : ℕ) :
    ∃ q : ℕ, q.Prime ∧ B < q ∧ ∃ l : ℕ, (q : ℤ) ∣ f.eval (l : ℤ) := by
  obtain ⟨q, ⟨hq_prime, l, hl⟩, hgt⟩ := (exists_infinite_prime_divisors_poly hf).exists_gt B
  exact ⟨q, hq_prime, hgt, l, hl⟩

/-! ### 2. Legendre's Formula for Prime Valuations of Factorials -/

/-- **Legendre's formula**: for any prime `p` and `n, b : ℕ` with `Nat.log p n < b`, the `p`-adic
valuation `(n.factorial).factorization p` equals `∑ i ∈ Finset.Ico 1 b, n / p ^ i`. -/
theorem factorization_factorial_eq_sum {p n b : ℕ} (hp : p.Prime) (hnb : Nat.log p n < b) :
    (n.factorial).factorization p = ∑ i ∈ Finset.Ico 1 b, n / p ^ i := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, multiplicity_factorial hnb]

/-- Lower bound from Legendre's formula: `n / p ≤ (n.factorial).factorization p` for every
prime `p` and `n : ℕ`. -/
theorem div_le_factorization_factorial {p n : ℕ} (hp : p.Prime) :
    n / p ≤ (n.factorial).factorization p := by
  have hlog : Nat.log p n < n + 2 := lt_of_le_of_lt (Nat.log_le_self p n) (by omega)
  rw [factorization_factorial_eq_sum hp hlog]
  have hmem : 1 ∈ Finset.Ico 1 (n + 2) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hle := Finset.single_le_sum (f := fun i ↦ n / p ^ i) (fun _ _ ↦ Nat.zero_le _) hmem
  simpa only [pow_one] using hle

/-! ### 3. Cyclotomic Polynomial Properties -/

/-- The `n`-th cyclotomic polynomial `Polynomial.cyclotomic n ℤ` has degree `Nat.totient n`. -/
theorem natDegree_cyclotomic_int (n : ℕ) :
    (Polynomial.cyclotomic n ℤ).natDegree = n.totient :=
  Polynomial.natDegree_cyclotomic n ℤ

/-- Every cyclotomic polynomial `Polynomial.cyclotomic n ℤ` is monic over `ℤ`. -/
theorem cyclotomic_int_monic (n : ℕ) :
    (Polynomial.cyclotomic n ℤ).Monic :=
  Polynomial.cyclotomic.monic n ℤ

/-- Factorization `X ^ n - 1 = ∏ d ∈ n.divisors, Polynomial.cyclotomic d ℤ` for `0 < n`. -/
theorem prod_cyclotomic_int_eq_X_pow_sub_one {n : ℕ} (hn : 0 < n) :
    ∏ d ∈ n.divisors, Polynomial.cyclotomic d ℤ = X ^ n - 1 :=
  Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ

private lemma sum_range_succ_reflect {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), f (m - i) = ∑ i ∈ Finset.range (m + 1), f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ' (fun i ↦ f (m + 1 - i)) (m + 1), Nat.sub_zero]
    simp only [Nat.succ_sub_succ_eq_sub]
    rw [ih, ← Finset.sum_range_succ]

/-- Coefficient-reflected polynomial `∑ i ∈ range (m + 1), monomial i (P.coeff (m - i))`. -/
private noncomputable def reflectPoly (m : ℕ) (P : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (m + 1), monomial i (P.coeff (m - i))

private lemma reflectPoly_coeff (m : ℕ) (P : ℤ[X]) (i : ℕ) :
    (reflectPoly m P).coeff i = if i ≤ m then P.coeff (m - i) else 0 := by
  simp only [reflectPoly, sum_coeff]
  by_cases hi : i ≤ m
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · simp [coeff_monomial]
    · intro j _ hji; simp [coeff_monomial, hji]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have := Finset.mem_range.mp hj
    simp [coeff_monomial, show j ≠ i by omega]

private lemma reflectPoly_natDegree_le (m : ℕ) (P : ℤ[X]) :
    (reflectPoly m P).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [reflectPoly_coeff, ite_eq_right (by omega)]

private lemma eval₂_reflectPoly_inv {m : ℕ} {P : ℤ[X]} (hdeg : P.natDegree ≤ m) {z : ℂ}
    (hz : z ≠ 0) :
    eval₂ (Int.castRingHom ℂ) z⁻¹ (reflectPoly m P) =
      (z⁻¹) ^ m * eval₂ (Int.castRingHom ℂ) z P := by
  rw [reflectPoly, eval₂_sum_finset,
    eval₂_eq_sum_range' (Int.castRingHom ℂ) (Nat.lt_succ_of_le hdeg) z, Finset.mul_sum,
    ← sum_range_succ_reflect (fun j ↦ (z⁻¹) ^ m * ((Int.castRingHom ℂ) (P.coeff j) * z ^ j)) m]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hm_pow : (z⁻¹) ^ m = (z⁻¹) ^ (m - i) * (z⁻¹) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi_le]
  have hpow : (z⁻¹) ^ m * z ^ (m - i) = (z⁻¹) ^ i := by
    rw [hm_pow, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hz, one_pow, one_mul]
  rw [eval₂_monomial, ← hpow]
  ring

/-- For `2 ≤ n`, every coefficient of `Polynomial.cyclotomic n ℤ` satisfies
`(cyclotomic n ℤ).coeff i = (cyclotomic n ℤ).coeff (n.totient - i)` for `i ≤ n.totient`. -/
theorem cyclotomic_int_coeff_symm {n : ℕ} (hn : 2 ≤ n) {i : ℕ} (hi : i ≤ n.totient) :
    (Polynomial.cyclotomic n ℤ).coeff i = (Polynomial.cyclotomic n ℤ).coeff (n.totient - i) := by
  have hpos : 0 < n := by omega
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hpos.ne'
  have hprim_inv : IsPrimitiveRoot ζ⁻¹ n := hprim.inv
  have hmin : Polynomial.cyclotomic n ℤ = minpoly ℤ ζ⁻¹ :=
    Polynomial.cyclotomic_eq_minpoly hprim_inv hpos
  have hcoeff0 : (Polynomial.cyclotomic n ℤ).coeff 0 = 1 :=
    Polynomial.cyclotomic_coeff_zero ℤ (by omega)
  set R := reflectPoly n.totient (Polynomial.cyclotomic n ℤ)
  have hR_coeff_top : R.coeff n.totient = 1 := by
    rw [reflectPoly_coeff, ite_eq_left le_rfl, Nat.sub_self, hcoeff0]
  have hR_deg : R.natDegree = n.totient :=
    le_antisymm (reflectPoly_natDegree_le _ _)
      (le_natDegree_of_ne_zero (by rw [hR_coeff_top]; exact one_ne_zero))
  have hR_monic : R.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hR_deg, hR_coeff_top]
  have hroot_zeta : eval₂ (Int.castRingHom ℂ) ζ (Polynomial.cyclotomic n ℤ) = 0 := by
    rw [eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def]
    exact hprim.isRoot_cyclotomic hpos
  have hroot_inv : aeval ζ⁻¹ R = 0 := by
    rw [aeval_def]
    change eval₂ (Int.castRingHom ℂ) _ R = 0
    rw [eval₂_reflectPoly_inv (le_of_eq (natDegree_cyclotomic_int n)) (Complex.exp_ne_zero _),
      hroot_zeta, mul_zero]
  have hdvd : Polynomial.cyclotomic n ℤ ∣ R :=
    hmin ▸ minpoly.isIntegrallyClosed_dvd (hprim_inv.isIntegral hpos) hroot_inv
  have hR_eq : Polynomial.cyclotomic n ℤ = R :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (cyclotomic_int_monic n) hR_monic hdvd
      (by rw [hR_deg, natDegree_cyclotomic_int])).symm
  have hci := congr_arg (fun P : ℤ[X] ↦ P.coeff i) hR_eq
  rwa [reflectPoly_coeff, ite_eq_left hi] at hci

/-! ### 4. Chebyshev Composition and Reciprocal-Cyclotomic Factorization -/

/-- Composition law `T_{m * n}(X) = T_m(T_n(X))` for Chebyshev polynomials of the first kind. -/
theorem chebyshev_T_mul (m n : ℤ) :
    Polynomial.Chebyshev.T ℤ (m * n) =
      (Polynomial.Chebyshev.T ℤ m).comp (Polynomial.Chebyshev.T ℤ n) :=
  Polynomial.Chebyshev.T_mul ℤ m n

private lemma coeff_mul_X_sq_add_one (P : ℤ[X]) (i : ℕ) :
    (P * (X ^ 2 + 1)).coeff i = (if 2 ≤ i then P.coeff (i - 2) else 0) + P.coeff i := by
  have hmul : P * (X ^ 2 + 1) = X * (X * P) + P := by ring
  rw [hmul, coeff_add]
  congr 1
  rcases i with _ | _ | d
  · rw [coeff_X_mul_zero, ite_eq_right (by omega)]
  · rw [coeff_X_mul, coeff_X_mul_zero, ite_eq_right (by omega)]
  · rw [coeff_X_mul, coeff_X_mul, ite_eq_left (by omega)]
    rfl

private def IsPalindromicOf (m : ℕ) (F : ℤ[X]) : Prop :=
  F.natDegree ≤ m ∧ ∀ i ≤ m, F.coeff i = F.coeff (m - i)

private lemma exists_palindromic_chebyshev_basis :
    ∀ (r : ℕ) (F : ℤ[X]), IsPalindromicOf (2 * r) F →
      ∃ ψ : ℤ[X], ψ.natDegree ≤ r ∧ ψ.coeff r = F.coeff 0 ∧
        F = ∑ j ∈ Finset.range (r + 1),
          C (ψ.coeff j) * (X ^ (r - j) * (X ^ 2 + 1) ^ j)
  | 0, F, hF => by
    refine ⟨C (F.coeff 0), le_of_eq (natDegree_C _), by simp, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton]
    simp only [Nat.sub_zero, pow_zero, mul_one, coeff_C_zero]
    ext i
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · rw [coeff_C, ite_eq_right hi, coeff_eq_zero_of_natDegree_lt (by have := hF.1; omega)]
  | r + 1, F, hF => by
    set c : ℤ := F.coeff 0
    set B : ℤ[X] := C c * (X ^ 2 + 1) ^ (r + 1)
    have hX2_deg : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by simp
    have hB_deg : ((X ^ 2 + 1 : ℤ[X]) ^ (r + 1)).natDegree = 2 * (r + 1) := by
      rw [natDegree_pow, hX2_deg]; ring
    have hpow_pal : ∀ m : ℕ, IsPalindromicOf (2 * m) ((X ^ 2 + 1 : ℤ[X]) ^ m) := fun m ↦ by
      induction m with
      | zero =>
        refine ⟨by simp, fun i hi ↦ ?_⟩
        obtain rfl : i = 0 := by omega
        simp
      | succ m ihm =>
        refine ⟨by rw [natDegree_pow, hX2_deg]; omega, fun i hi ↦ ?_⟩
        rw [pow_succ, coeff_mul_X_sq_add_one, coeff_mul_X_sq_add_one]
        set Q : ℤ[X] := (X ^ 2 + 1) ^ m
        have hA : (if 2 ≤ i then Q.coeff (i - 2) else 0) = Q.coeff (2 * (m + 1) - i) := by
          by_cases hi2 : 2 ≤ i
          · rw [ite_eq_left hi2, ihm.2 (i - 2) (by omega)]; congr 1; omega
          · rw [ite_eq_right hi2,
              coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ihm.1 (by omega))]
        have hB : Q.coeff i =
            (if 2 ≤ 2 * (m + 1) - i then Q.coeff (2 * (m + 1) - i - 2) else 0) := by
          by_cases hi2m : i ≤ 2 * m
          · rw [ite_eq_left (by omega), ihm.2 i hi2m]; congr 1; omega
          · rw [ite_eq_right (by omega),
              coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ihm.1 (by omega))]
        linarith [hA, hB]
    have hB_pal : IsPalindromicOf (2 * (r + 1)) B := by
      refine ⟨le_trans (natDegree_C_mul_le _ _) hB_deg.le, fun i hi ↦ ?_⟩
      simp only [B, coeff_C_mul, (hpow_pal (r + 1)).2 i hi]
    set G : ℤ[X] := F - B
    have hB0 : ((X ^ 2 + 1 : ℤ[X]) ^ (r + 1)).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero]; simp
    have hG0 : G.coeff 0 = 0 := by simp [G, B, c, hB0]
    have hG_top : G.coeff (2 * (r + 1)) = 0 := by
      have hF_top : F.coeff (2 * (r + 1)) = c := by simpa [c] using hF.2 (2 * (r + 1)) le_rfl
      have hB_top : B.coeff (2 * (r + 1)) = c := by
        simpa [B, hB0] using hB_pal.2 (2 * (r + 1)) le_rfl
      simp [G, hF_top, hB_top]
    have hG_deg : G.natDegree ≤ 2 * r + 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rcases eq_or_ne i (2 * (r + 1)) with rfl | hne
      · exact hG_top
      · have hi_gt : 2 * (r + 1) < i := by omega
        simp [G, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF.1 hi_gt),
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB_pal.1 hi_gt)]
    let F₁ : ℤ[X] := ∑ i ∈ Finset.range (2 * r + 1), monomial i (G.coeff (i + 1))
    have hXF₁ : X * F₁ = G := by
      ext i
      rcases i with _ | i
      · simp [hG0]
      · rw [coeff_X_mul]
        by_cases hi : i < 2 * r + 1
        · simp only [F₁, sum_coeff]
          rw [Finset.sum_eq_single i]
          · simp [coeff_monomial]
          · intro j _ hji; simp [coeff_monomial, hji]
          · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
        · simp only [F₁, sum_coeff]
          rw [Finset.sum_eq_zero (fun j hj ↦ ?_)]
          · exact (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hG_deg (by omega))).symm
          · have := Finset.mem_range.mp hj
            have hji : j ≠ i := by omega
            simp [coeff_monomial, hji]
    have hF₁_pal : IsPalindromicOf (2 * r) F₁ := by
      refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · simp only [F₁, sum_coeff]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have := Finset.mem_range.mp hj
        have hji : j ≠ i := by omega
        simp [coeff_monomial, hji]
      · have h1 : F₁.coeff i = G.coeff (i + 1) := by
          simpa [coeff_X_mul] using congr_arg (fun P : ℤ[X] ↦ P.coeff (i + 1)) hXF₁
        have h2 : F₁.coeff (2 * r - i) = G.coeff (2 * r - i + 1) := by
          simpa [coeff_X_mul] using congr_arg (fun P : ℤ[X] ↦ P.coeff (2 * r - i + 1)) hXF₁
        have hidx : 2 * (r + 1) - (i + 1) = 2 * r - i + 1 := by omega
        rw [h1, h2, ← hidx]
        simp only [G, coeff_sub, hF.2 (i + 1) (by omega), hB_pal.2 (i + 1) (by omega)]
    obtain ⟨ψ₁, hψ₁_deg, _, hψ₁_eq⟩ := exists_palindromic_chebyshev_basis r F₁ hF₁_pal
    have hψ₁_r1 : ψ₁.coeff (r + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    refine ⟨ψ₁ + C c * X ^ (r + 1), ?_, by simp [hψ₁_r1], ?_⟩
    · refine le_trans (natDegree_add_le _ _) (max_le (le_trans hψ₁_deg (Nat.le_succ r)) ?_)
      exact le_trans (natDegree_C_mul_le _ _) (by simp)
    · rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
      have htop_term : (ψ₁ + C c * X ^ (r + 1)).coeff (r + 1) = c := by simp [hψ₁_r1]
      have hlow_sum : ∑ j ∈ Finset.range (r + 1),
          C ((ψ₁ + C c * X ^ (r + 1)).coeff j) * (X ^ (r + 1 - j) * (X ^ 2 + 1) ^ j) =
          X * F₁ := by
        rw [hψ₁_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hcoeff_j : (ψ₁ + C c * X ^ (r + 1)).coeff j = ψ₁.coeff j := by
          simp [coeff_X_pow, show j ≠ r + 1 by omega]
        rw [hcoeff_j, show r + 1 - j = (r - j) + 1 by omega, pow_succ']
        ring
      rw [htop_term, hlow_sum, hXF₁]
      simp [G, B]

private lemma cyclotomic_isPalindromicOf {k : ℕ} (hk : 3 ≤ k) :
    IsPalindromicOf (2 * (k.totient / 2)) (Polynomial.cyclotomic k ℤ) := by
  have h2r : 2 * (k.totient / 2) = k.totient :=
    Nat.two_mul_div_two_of_even (Nat.totient_even (by omega))
  refine ⟨by rw [h2r, natDegree_cyclotomic_int], fun i hi ↦ ?_⟩
  rw [h2r] at hi ⊢
  exact cyclotomic_int_coeff_symm (by omega) hi

/-- For `k ≥ 3`, the reciprocal-cyclotomic polynomial `invCyclotomicPoly k : ℤ[X]` ($\psi_k(X)$),
the unique monic integer polynomial of degree `k.totient / 2` satisfying
`ψ_k(z + z⁻¹) = z ^ (-(k.totient / 2)) * Φ_k(z)` for all `z : ℂˣ`. -/
noncomputable def invCyclotomicPoly (k : ℕ) : ℤ[X] :=
  if hk : 3 ≤ k then
    (exists_palindromic_chebyshev_basis (k.totient / 2) (Polynomial.cyclotomic k ℤ)
      (cyclotomic_isPalindromicOf hk)).choose
  else 1

/-- Specification of `invCyclotomicPoly k` for `3 ≤ k`: degree `≤ k.totient / 2`, leading
coefficient `1` in degree `k.totient / 2`, and Chebyshev-basis expansion of `cyclotomic k ℤ`. -/
theorem invCyclotomicPoly_spec {k : ℕ} (hk : 3 ≤ k) :
    (invCyclotomicPoly k).natDegree ≤ k.totient / 2 ∧
      (invCyclotomicPoly k).coeff (k.totient / 2) = 1 ∧
      Polynomial.cyclotomic k ℤ = ∑ j ∈ Finset.range (k.totient / 2 + 1),
        C ((invCyclotomicPoly k).coeff j) *
          (X ^ (k.totient / 2 - j) * (X ^ 2 + 1) ^ j) := by
  simp only [invCyclotomicPoly, hk, ↓reduceDIte]
  have hspec :=
    (exists_palindromic_chebyshev_basis (k.totient / 2) (Polynomial.cyclotomic k ℤ)
      (cyclotomic_isPalindromicOf hk)).choose_spec
  exact ⟨hspec.1, hspec.2.1.trans (Polynomial.cyclotomic_coeff_zero ℤ (by omega)), hspec.2.2⟩

/-- For `3 ≤ k`, `invCyclotomicPoly k` is monic of exact degree `k.totient / 2`. -/
theorem invCyclotomicPoly_monic {k : ℕ} (hk : 3 ≤ k) :
    (invCyclotomicPoly k).Monic := by
  obtain ⟨hdeg, hcoeff, _⟩ := invCyclotomicPoly_spec hk
  have hdeg_eq : (invCyclotomicPoly k).natDegree = k.totient / 2 :=
    le_antisymm hdeg (le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff]

/-- For `3 ≤ k`, `(invCyclotomicPoly k).natDegree = k.totient / 2`. -/
theorem natDegree_invCyclotomicPoly {k : ℕ} (hk : 3 ≤ k) :
    (invCyclotomicPoly k).natDegree = k.totient / 2 := by
  obtain ⟨hdeg, hcoeff, _⟩ := invCyclotomicPoly_spec hk
  exact le_antisymm hdeg (le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))

/-- Complex evaluation identity `(invCyclotomicPoly k)(z + z⁻¹) * z ^ (k.totient / 2) = Φ_k(z)`
for `3 ≤ k` and `z : ℂ` with `z ≠ 0`. -/
theorem invCyclotomicPoly_eval_complex {k : ℕ} (hk : 3 ≤ k) {z : ℂ} (hz : z ≠ 0) :
    (map (Int.castRingHom ℂ) (invCyclotomicPoly k)).eval (z + z⁻¹) * z ^ (k.totient / 2) =
      (map (Int.castRingHom ℂ) (Polynomial.cyclotomic k ℤ)).eval z := by
  obtain ⟨hdeg, _, hexp⟩ := invCyclotomicPoly_spec hk
  set r := k.totient / 2
  have hexp_c := congr_arg (fun P : ℤ[X] ↦ (map (Int.castRingHom ℂ) P).eval z) hexp
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, eval_sum_finset, eval_mul, eval_C,
    eval_pow, eval_add, eval_X, eval_one] at hexp_c
  have hdeg_c : (map (Int.castRingHom ℂ) (invCyclotomicPoly k)).natDegree ≤ r :=
    le_trans natDegree_map_le hdeg
  rw [hexp_c, eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_c), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hz_id : (z + z⁻¹) ^ j * z ^ r = z ^ (r - j) * (z ^ 2 + 1) ^ j := by
    have hsplit : z ^ r = z ^ (r - j) * z ^ j := by rw [← pow_add, Nat.sub_add_cancel hj_le]
    rw [hsplit, ← mul_assoc, mul_comm ((z + z⁻¹) ^ j), mul_assoc, ← mul_pow]
    congr 2
    field_simp [hz]
  rw [coeff_map, mul_assoc, hz_id]

private lemma chebyshevC_eval_add_inv (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (map (Int.castRingHom ℂ) (Polynomial.Chebyshev.C ℤ n)).eval (z + z⁻¹) =
      z ^ n + (z⁻¹) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.cast_zero, Polynomial.Chebyshev.C_zero, Polynomial.map_ofNat, eval_ofNat,
      pow_zero]
    norm_num
  | one => simp
  | more n ih1 ih2 =>
    have hcast : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have hcast1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [hcast, Polynomial.Chebyshev.C_add_two, ← hcast1]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, eval_sub, eval_mul,
      eval_X, ih1, ih2]
    calc (z + z⁻¹) * (z ^ (n + 1) + (z⁻¹) ^ (n + 1)) - (z ^ n + (z⁻¹) ^ n)
      _ = z ^ (n + 2) + (z * z⁻¹) * (z⁻¹) ^ n + (z⁻¹ * z) * z ^ n + (z⁻¹) ^ (n + 2) -
          (z ^ n + (z⁻¹) ^ n) := by
        rw [pow_succ' z (n + 1), pow_succ' z⁻¹ (n + 1), pow_succ' z n, pow_succ' z⁻¹ n]; ring
      _ = z ^ (n + 2) + (z⁻¹) ^ (n + 2) := by
        rw [mul_inv_cancel₀ hz, inv_mul_cancel₀ hz]; ring

private lemma filter_divisors_four_mul_eq_image {n : ℕ} (hn : 0 < n) :
    (4 * n).divisors.filter (fun k ↦ ¬ k ∣ 2 * n) =
      (n.divisors.filter (fun d ↦ Odd (n / d))).image (4 * ·) := by
  ext k
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨hk4n, _⟩, hnot⟩
    have h4k : 4 ∣ k := by
      by_cases hk_even : Even k
      · obtain ⟨m, rfl⟩ := hk_even
        rw [← two_mul] at hk4n hnot
        have hm2n : m ∣ 2 * n := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2)
          (by rwa [show 4 * n = 2 * (2 * n) by ring] at hk4n)
        by_cases hm_even : Even m
        · obtain ⟨d, rfl⟩ := hm_even; exact ⟨d, by ring⟩
        · have hm_odd : Odd m := Nat.not_even_iff_odd.mp hm_even
          have hmn : m ∣ n := hm_odd.coprime_two_left.symm.dvd_of_dvd_mul_left hm2n
          exact False.elim (hnot (Nat.mul_dvd_mul_left 2 hmn))
      · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk_even
        have hcop : Nat.Coprime k 4 := hk_odd.coprime_two_left.symm.pow_right 2
        exact False.elim (hnot (dvd_mul_of_dvd_right (hcop.dvd_of_dvd_mul_left hk4n) 2))
    obtain ⟨d, rfl⟩ := h4k
    have hdn : d ∣ n := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 4) hk4n
    refine ⟨d, ⟨⟨hdn, hn.ne'⟩, ?_⟩, rfl⟩
    rw [← Nat.not_even_iff_odd]
    rintro ⟨t, ht⟩
    refine hnot ⟨t, ?_⟩
    have hn_eq : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
    calc 2 * n = 2 * (d * (n / d)) := congr_arg (2 * ·) hn_eq
      _ = 2 * (d * (t + t)) := by rw [ht]
      _ = 4 * d * t := by ring
  · rintro ⟨d, ⟨⟨hdn, _⟩, hodd⟩, rfl⟩
    refine ⟨⟨Nat.mul_dvd_mul_left 4 hdn, by omega⟩, fun h2 ↦ ?_⟩
    have h2'' : 2 * (2 * d) ∣ 2 * n := by rwa [show 2 * (2 * d) = 4 * d by ring]
    obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) h2''
    have hnd : n / d = 2 * t := by
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
      rw [show n = d * (2 * t) by linarith, Nat.mul_div_cancel_left _ hd_pos]
    rcases hodd with ⟨s, hs⟩
    omega

/-- **Chebyshev-cyclotomic factorization**: for every positive integer `n ≥ 1`,
`2 * T_n(X) = ∏_{d ∣ n, Odd (n / d)} ψ_{4d}(2X)` in `ℤ[X]`. -/
theorem two_mul_chebyshevT_eq_prod_invCyclotomicPoly {n : ℕ} (hn : 0 < n) :
    2 * Polynomial.Chebyshev.T ℤ n =
      ∏ d ∈ n.divisors.filter (fun d ↦ Odd (n / d)),
        (invCyclotomicPoly (4 * d)).comp (2 * X) := by
  have hC_eq : Polynomial.Chebyshev.C ℤ n =
      ∏ d ∈ n.divisors.filter (fun d ↦ Odd (n / d)), invCyclotomicPoly (4 * d) := by
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    apply Polynomial.eq_of_infinite_eval_eq
    have hinj : Function.Injective
        (fun k : ℕ ↦ ((k + 2 : ℕ) : ℂ) + ((k + 2 : ℕ) : ℂ)⁻¹) := by
      intro a b hab
      have ha_pos : (0 : ℝ) < (a + 2 : ℕ) := by positivity
      have hb_pos : (0 : ℝ) < (b + 2 : ℕ) := by positivity
      have hre := congr_arg Complex.re hab
      simp only [Complex.add_re, Complex.natCast_re, Complex.inv_re, Complex.normSq_natCast]
        at hre
      by_contra hne
      have h1 : (((a + 2 : ℕ) : ℝ) * ((b + 2 : ℕ) : ℝ) - 1) *
          (((a + 2 : ℕ) : ℝ) - ((b + 2 : ℕ) : ℝ)) = 0 := by
        have ha0 : ((a + 2 : ℕ) : ℝ) ≠ 0 := ha_pos.ne'
        have hb0 : ((b + 2 : ℕ) : ℝ) ≠ 0 := hb_pos.ne'
        field_simp [ha0, hb0] at hre
        linarith
      have ha2 : (2 : ℝ) ≤ ((a + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ a + 2)
      have hb2 : (2 : ℝ) ≤ ((b + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ b + 2)
      rcases mul_eq_zero.mp h1 with h0 | h0
      · nlinarith
      · exact absurd (sub_eq_zero.mp h0) (by exact_mod_cast (by omega : a + 2 ≠ b + 2))
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨k, rfl⟩
    simp only [Set.mem_ofPred_eq]
    set z : ℂ := ((k + 2 : ℕ) : ℂ)
    have hz : (1 : ℝ) < ‖z‖ := by
      rw [Complex.norm_natCast]
      exact_mod_cast (by omega : 1 < k + 2)
    have hz0 : z ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [chebyshevC_eval_add_inv n hz0, Polynomial.map_prod, eval_prod]
    set S := n.divisors.filter (fun d ↦ Odd (n / d))
    have hsub : (2 * n).divisors ⊆ (4 * n).divisors :=
      Nat.divisors_subset_of_dvd (by omega) ⟨2, by ring⟩
    have hsdiff : (4 * n).divisors \ (2 * n).divisors =
        (4 * n).divisors.filter (fun k ↦ ¬ k ∣ 2 * n) := by
      ext m; simp [Nat.mem_divisors, hn.ne']
    have hdeg_sum : ∑ d ∈ S, (4 * d).totient / 2 = n := by
      have h2sum : 2 * ∑ d ∈ S, (4 * d).totient / 2 = ∑ d ∈ S, (4 * d).totient := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
        exact Nat.two_mul_div_two_of_even (Nat.totient_even (by omega))
      have himg_sum : ∑ d ∈ S, (4 * d).totient =
          ∑ m ∈ (4 * n).divisors.filter (fun m ↦ ¬ m ∣ 2 * n), m.totient := by
        rw [filter_divisors_four_mul_eq_image hn, Finset.sum_image]
        intro a _ b _ hab; dsimp at hab; omega
      have hdiv_split : ∑ m ∈ (4 * n).divisors, m.totient =
          (∑ m ∈ (2 * n).divisors, m.totient) +
          ∑ m ∈ (4 * n).divisors.filter (fun m ↦ ¬ m ∣ 2 * n), m.totient := by
        rw [← hsdiff, add_comm, Finset.sum_sdiff hsub]
      rw [Nat.sum_totient (4 * n), Nat.sum_totient (2 * n)] at hdiv_split
      omega
    apply mul_right_cancel₀ (pow_ne_zero n hz0)
    have hprod_mul :
        (∏ d ∈ S, (Polynomial.map (Int.castRingHom ℂ)
          (invCyclotomicPoly (4 * d))).eval (z + z⁻¹)) * z ^ n =
        ∏ d ∈ S, (Polynomial.map (Int.castRingHom ℂ)
          (Polynomial.cyclotomic (4 * d) ℤ)).eval z := by
      conv_lhs => rw [← hdeg_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun d hd ↦ ?_
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
      exact invCyclotomicPoly_eval_complex (by omega) hz0
    rw [hprod_mul]
    have hcyc_prod :
        (∏ d ∈ S, (Polynomial.map (Int.castRingHom ℂ)
            (Polynomial.cyclotomic (4 * d) ℤ)).eval z) *
          ((Polynomial.map (Int.castRingHom ℂ) (X ^ (2 * n) - 1)).eval z) =
          (Polynomial.map (Int.castRingHom ℂ) (X ^ (4 * n) - 1)).eval z := by
      rw [← prod_cyclotomic_int_eq_X_pow_sub_one (by omega : 0 < 2 * n),
        ← prod_cyclotomic_int_eq_X_pow_sub_one (by omega : 0 < 4 * n)]
      simp only [Polynomial.map_prod, eval_prod]
      have himg :
          ∏ d ∈ S, (Polynomial.map (Int.castRingHom ℂ)
              (Polynomial.cyclotomic (4 * d) ℤ)).eval z =
            ∏ m ∈ (4 * n).divisors.filter (fun m ↦ ¬ m ∣ 2 * n),
              (Polynomial.map (Int.castRingHom ℂ) (Polynomial.cyclotomic m ℤ)).eval z := by
        rw [filter_divisors_four_mul_eq_image hn, Finset.prod_image]
        intro a _ b _ hab; dsimp at hab; omega
      rw [himg, ← hsdiff, Finset.prod_sdiff hsub]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      eval_sub, eval_pow, eval_X, eval_one] at hcyc_prod
    have hlhs_z : (z ^ n + (z⁻¹) ^ n) * z ^ n = z ^ (2 * n) + 1 := by
      rw [add_mul, ← pow_add, ← two_mul, ← mul_pow, inv_mul_cancel₀ hz0, one_pow]
    have hzn : z ^ (2 * n) - 1 ≠ 0 := fun hsub0 ↦ by
      have hnorm1 : ‖z‖ ^ (2 * n) = 1 := by rw [← norm_pow, sub_eq_zero.mp hsub0, norm_one]
      linarith [one_lt_pow₀ hz (by omega : 2 * n ≠ 0)]
    rw [hlhs_z]
    apply mul_right_cancel₀ hzn
    rw [hcyc_prod]
    calc (z ^ (2 * n) + 1) * (z ^ (2 * n) - 1) = (z ^ (2 * n)) ^ 2 - 1 := by ring
      _ = z ^ (4 * n) - 1 := by rw [← pow_mul]; ring
  rw [← Polynomial.Chebyshev.C_comp_two_mul_X ℤ n, hC_eq, Polynomial.prod_comp]

/-! ### 5. Divergence of Prime Reciprocal Products -/

/-- **Mertens's third theorem**: as `n → ∞`,
`Real.log n * ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 - 1 / (p : ℝ))` converges to
`Real.exp (-Real.eulerMascheroniConstant)`. -/
theorem tendsto_log_mul_prod_prime_one_sub_one_div :
    Tendsto (fun n : ℕ ↦
      Real.log (n : ℝ) * ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 - 1 / (p : ℝ)))
      atTop (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
  have h :=
    EulerProduct.tendsto_prod_prime_one_sub_one_div_mul_log.comp tendsto_natCast_atTop_atTop
  exact h.congr fun n ↦ by simp only [Function.comp_apply, Nat.floor_natCast]; ring

/-- **Divergence of prime reciprocal products**: for any lower bound `m : ℕ`,
`∏ p ∈ (Finset.Icc m N).filter Nat.Prime, (p : ℝ) / (p - 1) → ∞` as `N → ∞`. -/
theorem tendsto_prod_prime_div_sub_one (m : ℕ) :
    Tendsto (fun N : ℕ ↦
      ∏ p ∈ (Finset.Icc m N).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)) atTop atTop := by
  have h1 : Tendsto (fun N : ℕ ↦
      ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)) atTop atTop := by
    have hdiv : Tendsto (fun N : ℕ ↦
        (∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)) /
          Real.log (N : ℝ))
        atTop (nhds (Real.exp Real.eulerMascheroniConstant)) :=
      (EulerProduct.tendsto_prod_prime_div_sub_one_div_log.comp tendsto_natCast_atTop_atTop).congr
        fun N ↦ by simp only [Function.comp_apply, Nat.floor_natCast]
    have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine (Filter.Tendsto.pos_mul_atTop
      (Real.exp_pos Real.eulerMascheroniConstant) hdiv hlog).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact div_mul_cancel₀ _ (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
  set M := max m 1
  set C₀ : ℝ := ∏ p ∈ (Finset.Icc 1 (M - 1)).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)
  have hC₀_pos : 0 < C₀ := Finset.prod_pos fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    exact div_pos (by linarith) (by linarith)
  have hsplit : ∀ᶠ N : ℕ in atTop,
      (∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)) =
      C₀ * ∏ p ∈ (Finset.Icc m N).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1) := by
    filter_upwards [eventually_ge_atTop M] with N hNM
    have hdisj : Disjoint ((Finset.Icc 1 (M - 1)).filter Nat.Prime)
        ((Finset.Icc m N).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
      have := hp1.2.two_le
      omega
    have hunion : (Finset.Icc 1 N).filter Nat.Prime =
        (Finset.Icc 1 (M - 1)).filter Nat.Prime ∪ (Finset.Icc m N).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
      constructor
      · rintro ⟨⟨h1p, hpN⟩, hp⟩
        by_cases hpm : p < m
        · exact Or.inl ⟨⟨h1p, by omega⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, hpN⟩, hp⟩
      · rintro (⟨⟨h1p, _⟩, hp⟩ | ⟨⟨_, hpN⟩, hp⟩) <;>
          (have := hp.two_le; exact ⟨⟨by omega, by omega⟩, hp⟩)
    rw [hunion, Finset.prod_union hdisj]
  have hprod_tend := h1.congr' hsplit
  rw [tendsto_atTop] at hprod_tend ⊢
  intro B
  filter_upwards [hprod_tend (C₀ * B)] with N hN
  exact le_of_mul_le_mul_left hN hC₀_pos

/-- For any lower bound `m : ℕ` and threshold `B : ℝ`, there exists `N ≥ m + 1` such that the
finite set `S = (Finset.Icc (m + 1) N).filter Nat.Prime` of primes `> m` satisfies
`B < ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1)`. -/
theorem exists_finset_primes_gt_prod_gt (m : ℕ) (B : ℝ) :
    ∃ N : ℕ, m + 1 ≤ N ∧
      B < ∏ p ∈ (Finset.Icc (m + 1) N).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1) := by
  have ht := (tendsto_prod_prime_div_sub_one (m + 1)).eventually_gt_atTop B
  obtain ⟨N, hN⟩ := (ht.and (eventually_ge_atTop (m + 1))).exists
  exact ⟨N, hN.2, hN.1⟩

end

end Papers.arxiv_2503_07793
