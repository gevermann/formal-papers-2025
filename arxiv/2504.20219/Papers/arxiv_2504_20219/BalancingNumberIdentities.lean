module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meryem Bouzeraib, Ali Boussayoud, Salah
   Boulaaras, "The new combinatorial identities of symmetric functions", arXiv:2504.20219,
   https://arxiv.org/abs/2504.20219. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20219.NumberConvolutions
public import TauCeti.Analysis.Complex.Sqrt

/-!
# Bivariate Balancing and Lucas-Balancing Number Identities (`arXiv:2504.20219v1`)

This module formalizes Section 3.2, Case 2 (Corollaries 1–7) of Bouzeraib, Boussayoud, and
Boulaaras, *"The new combinatorial identities of symmetric functions"* (`arXiv:2504.20219v1`),
specializing Section 3.1 (Theorems 3–9) to the characteristic roots
$x_1 = 3y + \sqrt{9y^2 - t}$ and $x_2 = 3y - \sqrt{9y^2 - t}$ of bivariate balancing sequences
`bivBalancing` ($B^*_n(y, t)$) and bivariate Lucas-balancing sequences `bivLucasBalancing`
($C_n(y, t)$).

## Main declarations

* `Papers.arxiv_2504_20219.section3_case2_corollary1`,
  `Papers.arxiv_2504_20219.section3_case2_corollary2_of_sq`,
  `Papers.arxiv_2504_20219.section3_case2_corollary3` (plus `_field`, `_real`, `_complex`
  specializations): parity-filtered, weighted, and divided binomial convolutions of
  `bivLucasBalancing` and power sums with classical Genocchi numbers `genocchiNumber`.
* `Papers.arxiv_2504_20219.section3_case2_corollary4_part1`,
  `Papers.arxiv_2504_20219.section3_case2_corollary4_part2`,
  `Papers.arxiv_2504_20219.section3_case2_corollary5_part1`,
  `Papers.arxiv_2504_20219.section3_case2_corollary5_part2`,
  `Papers.arxiv_2504_20219.section3_case2_corollary6_part1_divFree`,
  `Papers.arxiv_2504_20219.section3_case2_corollary6_part1`,
  `Papers.arxiv_2504_20219.section3_case2_corollary6_part2` (plus `_field`, `_real`, `_complex`
  specializations): parity-filtered, weighted, and divided binomial convolutions of
  `bivLucasBalancing` and power sums with classical Bernoulli numbers `_root_.bernoulli`.
* `Papers.arxiv_2504_20219.section3_case2_corollary7_of_sq` (plus `_real`, `_complex`
  specializations): parity-filtered binomial convolutions of `bivLucasBalancing` and power sums
  with classical Euler numbers `eulerNumber`.
* `Papers.arxiv_2504_20219.section3_case2_balLucasPoly_real`,
  `Papers.arxiv_2504_20219.section3_case2_balLucasNumber_real`,
  `Papers.arxiv_2504_20219.section3_case2_specializations`: specializations at $t = 1$ to
  `balancingPoly` / `lucasBalancingPoly` and at $y = t = 1$ ($\delta = \sqrt{8}$) to
  `Nat.balancingNumber` / `Nat.lucasBalancingNumber`.

## Source correspondence

- `main.tex` (Section 3.2, Case 2):
  - Corollary 1: `section3_case2_corollary1`, `section3_case2_corollary1_field`,
    `section3_case2_corollary1_real`, `section3_case2_corollary1_complex`
  - Corollary 2: `section3_case2_corollary2_of_sq`, `section3_case2_corollary2_real`,
    `section3_case2_corollary2_complex`
  - Corollary 3: `section3_case2_corollary3`, `section3_case2_corollary3_real`,
    `section3_case2_corollary3_complex`
  - Corollary 4: `section3_case2_corollary4_part1`, `section3_case2_corollary4_part1_field`,
    `section3_case2_corollary4_part1_real`, `section3_case2_corollary4_part1_complex`,
    `section3_case2_corollary4_part2`, `section3_case2_corollary4_part2_field`,
    `section3_case2_corollary4_part2_real`, `section3_case2_corollary4_part2_complex`
  - Corollary 5: `section3_case2_corollary5_part1`, `section3_case2_corollary5_part1_real`,
    `section3_case2_corollary5_part1_complex`, `section3_case2_corollary5_part2`,
    `section3_case2_corollary5_part2_real`, `section3_case2_corollary5_part2_complex`
  - Corollary 6: `section3_case2_corollary6_part1_divFree`, `section3_case2_corollary6_part1`,
    `section3_case2_corollary6_part1_real`, `section3_case2_corollary6_part1_complex`,
    `section3_case2_corollary6_part2`, `section3_case2_corollary6_part2_real`,
    `section3_case2_corollary6_part2_complex`
  - Corollary 7: `section3_case2_corollary7_of_sq`, `section3_case2_corollary7_real`,
    `section3_case2_corollary7_complex`
  - Specializations ($t = 1$ and $y = t = 1$): `section3_case2_balLucasPoly_real`,
    `section3_case2_balLucasNumber_real`, `section3_case2_specializations`

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2504_20219/Errata.lean` (item 15) for
explicit counterexamples against the printed discrepancies in Corollaries 1 and 3–6:

- **Section 3.2, Case 2, Corollary 1**: the right-hand side in `main.tex` prints a
  squared discriminant factor $(9x^2 - y)^2$ instead of $(9x^2 - y)$.
- **Section 3.2, Case 2, Corollary 3**: `main.tex` prints the index $G_{n-k-2} / (n - k - 2)$
  instead of $G_{m+2-k} / (m + 2 - k)$ and includes a stray discriminant factor $4(9x^2 - y)$ on
  the right-hand side (writing $-8(9x^2 - y)(6x)^n$ instead of $-2(6x)^m$).
- **Section 3.2, Case 2, Corollary 4**: both displayed identities in `main.tex` omit the parity
  filter $n \equiv k \pmod{2}$ on the summation (which is nonzero at $k = n - 1$ since
  $B_1 = -1/2$), and the second identity omits the factor of $2$ inside $(2\sqrt{9x^2 - y})^{n-k}$.
- **Section 3.2, Case 2, Corollary 5 (second identity)**: the right-hand side in `main.tex` prints
  $-2n(1 - n)(9x^2 - y)(6x)^{n-2}$ instead of $+2n(1 - n)(9x^2 - y)(6x)^{n-2}$.
- **Section 3.2, Case 2, Corollary 6**: both identities in `main.tex` print the index
  $B_{m-k-2} / (m - k - 2)$ instead of $B_{m+2-k} / (m + 2 - k)$; the first identity omits
  parentheses around the numerator $2^{m+2} C_{m+2}(x, y) - (6x)^{m+2}$ and writes $-(6x)^n$
  instead of $-\frac{1}{2}(6x)^m$; the second identity prints the upper summation limit as $n$
  instead of $m$ and the right-hand side as $-2(6x)^m$ instead of $+(6x)^m$.
-/

public section

namespace Papers.arxiv_2504_20219

open Finset Nat PaperLib

/-! ### Private algebraic and parity helpers -/

section Helpers

private lemma half_mul_two {R : Type*} [CommRing R] [Algebra ℚ R] :
    algebraMap ℚ R (1 / 2 : ℚ) * (2 : R) = 1 := by
  rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
  norm_num

private lemma eq_of_two_mul_eq {R : Type*} [CommRing R] [Algebra ℚ R] {a b : R}
    (h : 2 * a = 2 * b) : a = b := by
  calc
    a = (algebraMap ℚ R (1 / 2 : ℚ) * 2) * a := by rw [half_mul_two, one_mul]
    _ = algebraMap ℚ R (1 / 2 : ℚ) * (2 * a) := by ring
    _ = algebraMap ℚ R (1 / 2 : ℚ) * (2 * b) := by rw [h]
    _ = (algebraMap ℚ R (1 / 2 : ℚ) * 2) * b := by ring
    _ = b := by rw [half_mul_two, one_mul]

private lemma eq_of_two_pow_mul_eq {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) {a b : R}
    (h : (2 : R) ^ k * a = (2 : R) ^ k * b) : a = b := by
  induction k generalizing a b with
  | zero => simpa using h
  | succ m ih =>
    apply ih
    apply eq_of_two_mul_eq
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h

private lemma sub_pow_eq_four_mul_pow_div_two {R : Type*} [CommRing R] {a b : R}
    (hab : a ^ 2 = 4 * b) {n k : ℕ} (hmod : n ≡ k [MOD 2]) (hkn : k ≤ n) :
    a ^ (n - k) = (4 * b) ^ ((n - k) / 2) := by
  have hdvd : 2 ∣ n - k := Nat.dvd_of_mod_eq_zero (by rw [Nat.ModEq] at hmod; omega)
  calc
    a ^ (n - k) = a ^ (2 * ((n - k) / 2)) := by rw [Nat.mul_div_cancel' hdvd]
    _ = (a ^ 2) ^ ((n - k) / 2) := by rw [pow_mul]
    _ = (4 * b) ^ ((n - k) / 2) := by rw [hab]

private lemma two_mul_real_sqrt_pow_eq {y t : ℝ} (hnonneg : 0 ≤ 9 * y ^ 2 - t)
    {n k : ℕ} (hmod : n ≡ k [MOD 2]) (hkn : k ≤ n) :
    (2 * √(9 * y ^ 2 - t)) ^ (n - k) = (4 * (9 * y ^ 2 - t)) ^ ((n - k) / 2) :=
  sub_pow_eq_four_mul_pow_div_two (by rw [mul_pow, Real.sq_sqrt hnonneg]; ring) hmod hkn

private lemma two_mul_complex_sqrt_pow_eq (y t : ℂ)
    {n k : ℕ} (hmod : n ≡ k [MOD 2]) (hkn : k ≤ n) :
    (2 * Complex.sqrt (9 * y ^ 2 - t)) ^ (n - k) = (4 * (9 * y ^ 2 - t)) ^ ((n - k) / 2) :=
  sub_pow_eq_four_mul_pow_div_two (by rw [mul_pow, Complex.sq_sqrt]; ring) hmod hkn

private lemma two_pow_sub_one_mul_four {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (2 : R) ^ (n - 1) * 4 = (2 : R) ^ (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, show (4 : R) = 2 * 2 by norm_num, ← mul_assoc, ← pow_succ,
    ← pow_succ]

private lemma not_modEq_two_iff_odd_sub {n k : ℕ} (hkn : k ≤ n) :
    ¬ (n ≡ k [MOD 2]) ↔ Odd (n - k) := by
  rw [Nat.ModEq, Nat.odd_iff]
  omega

private lemma sum_filter_modEq_two_weighted {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ)
    (g : ℕ → R) (a : ℕ → ℚ) (ha_odd : ∀ j : ℕ, Odd j → 1 < j → a j = 0) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (((n : ℤ) - k - 1 : ℤ) : R) * g k * algebraMap ℚ R (a (n - k)) =
      ∑ k ∈ range (n + 1),
        (((n : ℤ) - k - 1 : ℤ) : R) * g k * algebraMap ℚ R (a (n - k)) := by
  refine Finset.sum_filter_of_ne fun k hk hne ↦ ?_
  by_contra hnot
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hodd : Odd (n - k) := (not_modEq_two_iff_odd_sub hkn).mp hnot
  have hpos : 0 < n - k := Odd.pos hodd
  rcases eq_or_ne (n - k) 1 with h1 | hne1
  · have hnk : n = k + 1 := by omega
    subst hnk
    simp at hne
  · have ha0 : a (n - k) = 0 := ha_odd (n - k) hodd (by omega)
    rw [ha0, map_zero, mul_zero] at hne
    exact hne rfl

private noncomputable abbrev polyY : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X

private noncomputable abbrev polyT : Polynomial (Polynomial ℚ) := Polynomial.X

private lemma bivPolyEval_balLucas_eq {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R)
    {P Q : Polynomial (Polynomial ℚ)} {lhs rhs : R}
    (hlhs : bivPolyEval y t P = lhs) (hrhs : bivPolyEval y t Q = rhs)
    (hδ : ∀ {S : Type} [CommRing S] [IsDomain S] [CharZero S] [Algebra ℚ S] (y' t' δ : S),
      let x₁ := 3 * y' + δ
      let x₂ := 3 * y' - δ
      δ ^ 2 = 9 * y' ^ 2 - t' →
        x₁ + x₂ = 6 * y' →
        (x₁ - x₂) ^ 2 = 4 * (9 * y' ^ 2 - t') →
        (∀ m : ℕ, symmS x₁ x₂ ((m : ℤ) - 1) = bivBalancing y' t' m) →
        (∀ m : ℕ, symmPhi x₁ x₂ m = 2 * bivLucasBalancing y' t' m) →
        bivPolyEval y' t' P = bivPolyEval y' t' Q) :
    lhs = rhs := by
  rw [← hlhs, ← hrhs]
  exact bivPolyEval_eq_of_balLucas_roots hδ y t

private lemma sum_range_weighted_even_odd_eq {S : Type*} [CommRing S] [Algebra ℚ S]
    {a b : S} (hab : a ^ 2 = 4 * b) (n : ℕ) (g : ℕ → S) :
    ∑ k ∈ range (n + 1),
        (((n : ℤ) - k - 1 : ℤ) : S) *
          ((n.choose k : S) * (4 * b) ^ ((n - k) / 2) * g k) *
          algebraMap ℚ S (_root_.bernoulli (n - k)) =
      ∑ k ∈ range (n + 1),
        (n.choose k : S) * a ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) * g k *
          algebraMap ℚ S (_root_.bernoulli (n - k)) := by
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rcases Nat.even_or_odd (n - k) with heven | hodd
  · have hmod : n ≡ k [MOD 2] := by
      rw [Nat.ModEq]
      obtain ⟨j, hj⟩ := heven
      omega
    rw [sub_pow_eq_four_mul_pow_div_two hab hmod hkn]
    ring
  · have hpos : 0 < n - k := Odd.pos hodd
    rcases eq_or_ne (n - k) 1 with h1 | hne1
    · have hnk : n = k + 1 := by omega
      subst hnk
      simp
    · have hb0 : _root_.bernoulli (n - k) = 0 := _root_.bernoulli_eq_zero_of_odd hodd (by omega)
      rw [hb0, map_zero, mul_zero, mul_zero]

end Helpers

/-! ### Section 3.2, Case 2: Bivariate Balancing and Lucas-Balancing Corollaries -/

section Case2Identities

/-- Parity-filtered binomial convolution of bivariate Lucas-balancing polynomials
`bivLucasBalancing` with classical Genocchi numbers, producing `bivBalancing` for $n \ge 1$. -/
theorem section3_case2_corollary1 {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * (4 * (9 * y ^ 2 - t)) ^ ((n - k) / 2) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) *
          algebraMap ℚ R (genocchiNumber (n - k)) =
      -(n : R) * 2 ^ (n + 1) * (9 * y ^ 2 - t) * bivBalancing y t (n - 1) := by
  refine bivPolyEval_balLucas_eq y t
    (P := ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
      (n.choose k : Polynomial (Polynomial ℚ)) *
        (4 * (9 * polyY ^ 2 - polyT)) ^ ((n - k) / 2) *
        (2 ^ (k + 1) * bivLucasBalancing polyY polyT k + 2 * (6 * polyY) ^ k) *
        Polynomial.C (Polynomial.C (genocchiNumber (n - k))))
    (Q := -((n : Polynomial (Polynomial ℚ))) * 2 ^ (n + 1) * (9 * polyY ^ 2 - polyT) *
      bivBalancing polyY polyT (n - 1))
    (by simp only [map_mul, map_add, map_sub, map_pow, map_sum, map_ofNat, map_natCast,
      bivPolyEval_C_C, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivLucasBalancing])
    (by simp only [map_neg, map_mul, map_sub, map_pow, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivBalancing])
    fun y' t' δ _ hsum hdiff hB hC ↦ ?_
  have hthm := theorem3 (3 * y' + δ) (3 * y' - δ) hn
  have hBn1 : symmS (3 * y' + δ) (3 * y' - δ) ((n : ℤ) - 2) = bivBalancing y' t' (n - 1) := by
    have hsub : ((n : ℤ) - 2) = (((n - 1 : ℕ) : ℤ) - 1) := by omega
    rw [hsub]
    exact hB (n - 1)
  rw [hdiff, hBn1] at hthm
  simp only [map_neg, map_mul, map_add, map_sub, map_pow, map_sum, map_ofNat, map_natCast,
    bivPolyEval_C_C, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivBalancing,
    bivPolyEval_bivLucasBalancing]
  have hlhs :
      (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : _) * (4 * (9 * y' ^ 2 - t')) ^ ((n - k) / 2) *
          (2 ^ (k + 1) * bivLucasBalancing y' t' k + 2 * (6 * y') ^ k) *
          algebraMap ℚ _ (genocchiNumber (n - k))) =
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : _) * ((3 * y' + δ) - (3 * y' - δ)) ^ (n - k) *
          (2 ^ k * symmPhi (3 * y' + δ) (3 * y' - δ) k +
            2 * ((3 * y' + δ) + (3 * y' - δ)) ^ k) *
          algebraMap ℚ _ (genocchiNumber (n - k)) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
    rw [sub_pow_eq_four_mul_pow_div_two hdiff (mem_filter.mp hk).2 hkn, hsum, hC k, pow_succ]
    ring
  rw [hlhs, hthm, ← two_pow_sub_one_mul_four hn]
  ring

/-- Field form of `section3_case2_corollary1`, valid for all $n \in \mathbb{N}$. -/
theorem section3_case2_corollary1_field {K : Type*} [Field K] [CharZero K] (y t : K) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : K) * (4 * (9 * y ^ 2 - t)) ^ ((n - k) / 2) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) *
          algebraMap ℚ K (genocchiNumber (n - k)) =
      -(n : K) * 2 ^ (n + 1) * (9 * y ^ 2 - t) * bivBalancing y t (n - 1) := by
  cases n with
  | zero => simp [Finset.filter_singleton, Nat.ModEq.rfl]
  | succ m => exact section3_case2_corollary1 y t (by omega)

/-- Real specialization of `section3_case2_corollary1` for $9y^2 - t \ge 0$. -/
theorem section3_case2_corollary1_real {y t : ℝ} (hnonneg : 0 ≤ 9 * y ^ 2 - t) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - t)) ^ (n - k) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      -(n : ℝ) * 2 ^ (n + 1) * (9 * y ^ 2 - t) * bivBalancing y t (n - 1) := by
  rw [← section3_case2_corollary1_field y t n]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
  rw [two_mul_real_sqrt_pow_eq hnonneg (mem_filter.mp hk).2 hkn]

/-- Complex specialization of `section3_case2_corollary1`. -/
theorem section3_case2_corollary1_complex (y t : ℂ) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℂ) * (2 * Complex.sqrt (9 * y ^ 2 - t)) ^ (n - k) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) *
          algebraMap ℚ ℂ (genocchiNumber (n - k)) =
      -(n : ℂ) * 2 ^ (n + 1) * (9 * y ^ 2 - t) * bivBalancing y t (n - 1) := by
  rw [← section3_case2_corollary1_field y t n]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
  rw [two_mul_complex_sqrt_pow_eq y t (mem_filter.mp hk).2 hkn]

/-- Weighted binomial convolution of bivariate Lucas-balancing polynomials with factor
$(n - k - 1)$ and classical Genocchi numbers over any commutative $\mathbb{Q}$-algebra. -/
theorem section3_case2_corollary2_of_sq {R : Type*} [CommRing R] [Algebra ℚ R] {y t δ : R}
    (hδ : δ ^ 2 = 9 * y ^ 2 - t) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) * (2 * δ) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) *
          algebraMap ℚ R (genocchiNumber (n - k)) =
      8 * (n : R) * (1 - (n : R)) * (9 * y ^ 2 - t) * (6 * y) ^ (n - 2) := by
  have hthm := theorem4 (3 * y + δ) (3 * y - δ) n
  have hsub : (3 * y + δ) - (3 * y - δ) = 2 * δ := by ring
  have hsum : (3 * y + δ) + (3 * y - δ) = 6 * y := by ring
  have hsq : (2 * δ) ^ 2 = 4 * (9 * y ^ 2 - t) := by rw [mul_pow, hδ]; ring
  rw [hsub, hsum, hsq] at hthm
  have hlhs :
      (∑ k ∈ range (n + 1),
        (n.choose k : R) * (2 * δ) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) *
          algebraMap ℚ R (genocchiNumber (n - k))) =
      ∑ k ∈ range (n + 1),
        (n.choose k : R) * (2 * δ) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * symmPhi (3 * y + δ) (3 * y - δ) k + 2 * (6 * y) ^ k) *
          algebraMap ℚ R (genocchiNumber (n - k)) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [(symmS_symmPhi_eq_bivBalancing_bivLucasBalancing hδ k).2, pow_succ]
    ring
  rw [hlhs, hthm]
  ring

/-- Real specialization of `section3_case2_corollary2_of_sq` for $9y^2 - t \ge 0$. -/
theorem section3_case2_corollary2_real {y t : ℝ} (hnonneg : 0 ≤ 9 * y ^ 2 - t) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - t)) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      8 * (n : ℝ) * (1 - (n : ℝ)) * (9 * y ^ 2 - t) * (6 * y) ^ (n - 2) :=
  section3_case2_corollary2_of_sq (Real.sq_sqrt hnonneg) n

/-- Complex specialization of `section3_case2_corollary2_of_sq`. -/
theorem section3_case2_corollary2_complex (y t : ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * (2 * Complex.sqrt (9 * y ^ 2 - t)) ^ (n - k) *
          ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) *
          algebraMap ℚ ℂ (genocchiNumber (n - k)) =
      8 * (n : ℂ) * (1 - (n : ℂ)) * (9 * y ^ 2 - t) * (6 * y) ^ (n - 2) :=
  section3_case2_corollary2_of_sq (Complex.sq_sqrt (9 * y ^ 2 - t)) n

/-- Parity-filtered binomial convolution of bivariate Lucas-balancing polynomials with divided
Genocchi numbers $G_{m+2-k} / (m + 2 - k)$. -/
theorem section3_case2_corollary3 {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : R) * (4 * (9 * y ^ 2 - t)) ^ ((m - k) / 2) *
          algebraMap ℚ R (genocchiNumber (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) =
      -2 * (6 * y) ^ m := by
  refine bivPolyEval_balLucas_eq y t
    (P := ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
      (m.choose k : Polynomial (Polynomial ℚ)) *
        (4 * (9 * polyY ^ 2 - polyT)) ^ ((m - k) / 2) *
        Polynomial.C (Polynomial.C (genocchiNumber (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ))) *
        (2 ^ (k + 1) * bivLucasBalancing polyY polyT k + 2 * (6 * polyY) ^ k))
    (Q := -2 * (6 * polyY) ^ m)
    (by simp only [map_mul, map_add, map_sub, map_pow, map_sum, map_ofNat, map_natCast,
      bivPolyEval_C_C, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivLucasBalancing])
    (by simp only [map_neg, map_mul, map_pow, map_ofNat, bivPolyEval_C_X])
    fun y' t' δ _ hsum hdiff _ hC ↦ ?_
  have hthm := theorem5 (3 * y' + δ) (3 * y' - δ) m
  rw [hsum] at hthm
  simp only [map_neg, map_mul, map_add, map_sub, map_pow, map_sum, map_ofNat, map_natCast,
    bivPolyEval_C_C, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivLucasBalancing]
  rw [← hthm]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
  rw [sub_pow_eq_four_mul_pow_div_two hdiff (mem_filter.mp hk).2 hkm, hC k, pow_succ]
  ring

/-- Real specialization of `section3_case2_corollary3` for $9y^2 - t \ge 0$. -/
theorem section3_case2_corollary3_real {y t : ℝ} (hnonneg : 0 ≤ 9 * y ^ 2 - t) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : ℝ) * (2 * √(9 * y ^ 2 - t)) ^ (m - k) *
          algebraMap ℚ ℝ (genocchiNumber (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) =
      -2 * (6 * y) ^ m := by
  rw [← section3_case2_corollary3 y t m]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
  rw [two_mul_real_sqrt_pow_eq hnonneg (mem_filter.mp hk).2 hkm]

/-- Complex specialization of `section3_case2_corollary3`. -/
theorem section3_case2_corollary3_complex (y t : ℂ) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : ℂ) * (2 * Complex.sqrt (9 * y ^ 2 - t)) ^ (m - k) *
          algebraMap ℚ ℂ (genocchiNumber (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) =
      -2 * (6 * y) ^ m := by
  rw [← section3_case2_corollary3 y t m]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
  rw [two_mul_complex_sqrt_pow_eq y t (mem_filter.mp hk).2 hkm]

/-- Parity-filtered binomial convolution of bivariate Lucas-balancing polynomials with classical
Bernoulli numbers (first identity) for $n \ge 1$. -/
theorem section3_case2_corollary4_part1 {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * (4 * (9 * y ^ 2 - t)) ^ ((n - k) / 2) *
          (2 ^ k * bivLucasBalancing y t k - (6 * y) ^ k) *
          algebraMap ℚ R (_root_.bernoulli (n - k)) =
      (n : R) * 2 ^ (n - 1) * (9 * y ^ 2 - t) * bivBalancing y t (n - 1) := by
  refine bivPolyEval_balLucas_eq y t
    (P := ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
      (n.choose k : Polynomial (Polynomial ℚ)) *
        (4 * (9 * polyY ^ 2 - polyT)) ^ ((n - k) / 2) *
        (2 ^ k * bivLucasBalancing polyY polyT k - (6 * polyY) ^ k) *
        Polynomial.C (Polynomial.C (_root_.bernoulli (n - k))))
    (Q := (n : Polynomial (Polynomial ℚ)) * 2 ^ (n - 1) * (9 * polyY ^ 2 - polyT) *
      bivBalancing polyY polyT (n - 1))
    (by simp only [map_mul, map_sub, map_pow, map_sum, map_ofNat, map_natCast,
      bivPolyEval_C_C, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivLucasBalancing])
    (by simp only [map_mul, map_sub, map_pow, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivBalancing])
    fun y' t' δ _ hsum hdiff hB hC ↦ ?_
  have hthm := theorem6_part1 (3 * y' + δ) (3 * y' - δ) hn
  have hBn1 : symmS (3 * y' + δ) (3 * y' - δ) ((n : ℤ) - 2) = bivBalancing y' t' (n - 1) := by
    have hsub : ((n : ℤ) - 2) = (((n - 1 : ℕ) : ℤ) - 1) := by omega
    rw [hsub]
    exact hB (n - 1)
  rw [hdiff, hBn1] at hthm
  simp only [map_mul, map_sub, map_pow, map_sum, map_ofNat, map_natCast,
    bivPolyEval_C_C, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivBalancing,
    bivPolyEval_bivLucasBalancing]
  refine eq_of_two_mul_eq ?_
  rw [Finset.mul_sum]
  have hlhs :
      (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        2 * ((n.choose k : _) * (4 * (9 * y' ^ 2 - t')) ^ ((n - k) / 2) *
          (2 ^ k * bivLucasBalancing y' t' k - (6 * y') ^ k) *
          algebraMap ℚ _ (_root_.bernoulli (n - k)))) =
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : _) * ((3 * y' + δ) - (3 * y' - δ)) ^ (n - k) *
          (2 ^ k * symmPhi (3 * y' + δ) (3 * y' - δ) k -
            2 * ((3 * y' + δ) + (3 * y' - δ)) ^ k) *
          algebraMap ℚ _ (_root_.bernoulli (n - k)) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
    rw [sub_pow_eq_four_mul_pow_div_two hdiff (mem_filter.mp hk).2 hkn, hsum, hC k]
    ring
  rw [hlhs, hthm]
  rcases n with _ | _ | m
  · omega
  · simp
  · rw [show m + 1 + 1 - 2 = m by omega, show m + 1 + 1 - 1 = m + 1 by omega, pow_succ]
    ring

/-- Field form of `section3_case2_corollary4_part1`, valid for all $n \in \mathbb{N}$. -/
theorem section3_case2_corollary4_part1_field {K : Type*} [Field K] [CharZero K]
    (y t : K) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : K) * (4 * (9 * y ^ 2 - t)) ^ ((n - k) / 2) *
          (2 ^ k * bivLucasBalancing y t k - (6 * y) ^ k) *
          algebraMap ℚ K (_root_.bernoulli (n - k)) =
      (n : K) * (2 : K) ^ ((n : ℤ) - 1) * (9 * y ^ 2 - t) * bivBalancing y t (n - 1) := by
  cases n with
  | zero => simp [Finset.filter_singleton, Nat.ModEq.rfl]
  | succ m =>
    have h := section3_case2_corollary4_part1 y t (by omega : 1 ≤ m + 1)
    have hexp : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hexp, zpow_natCast]
    simpa [Nat.add_sub_cancel] using h

/-- Real specialization of `section3_case2_corollary4_part1` for $9y^2 - t \ge 0$. -/
theorem section3_case2_corollary4_part1_real {y t : ℝ} (hnonneg : 0 ≤ 9 * y ^ 2 - t) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - t)) ^ (n - k) *
          (2 ^ k * bivLucasBalancing y t k - (6 * y) ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      (n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 1) * (9 * y ^ 2 - t) * bivBalancing y t (n - 1) := by
  rw [← section3_case2_corollary4_part1_field y t n]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
  rw [two_mul_real_sqrt_pow_eq hnonneg (mem_filter.mp hk).2 hkn]

/-- Complex specialization of `section3_case2_corollary4_part1`. -/
theorem section3_case2_corollary4_part1_complex (y t : ℂ) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℂ) * (2 * Complex.sqrt (9 * y ^ 2 - t)) ^ (n - k) *
          (2 ^ k * bivLucasBalancing y t k - (6 * y) ^ k) *
          algebraMap ℚ ℂ (_root_.bernoulli (n - k)) =
      (n : ℂ) * (2 : ℂ) ^ ((n : ℤ) - 1) * (9 * y ^ 2 - t) * bivBalancing y t (n - 1) := by
  rw [← section3_case2_corollary4_part1_field y t n]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
  rw [two_mul_complex_sqrt_pow_eq y t (mem_filter.mp hk).2 hkn]

/-- Parity-filtered binomial convolution of bivariate Lucas-balancing polynomials with classical
Bernoulli numbers (second identity) for $n \ge 1$. -/
theorem section3_case2_corollary4_part2 {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * (1 - 2 ^ (n - k)) * (4 * (9 * y ^ 2 - t)) ^ ((n - k) / 2) *
          (2 ^ k * bivLucasBalancing y t k + (6 * y) ^ k) *
          algebraMap ℚ R (_root_.bernoulli (n - k)) =
      -(n : R) * 2 ^ (n - 1) * (9 * y ^ 2 - t) * bivBalancing y t (n - 1) := by
  refine eq_of_two_pow_mul_eq 2 ?_
  rw [Finset.mul_sum]
  have hlhs :
      (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (2 : R) ^ 2 * ((n.choose k : R) * (1 - 2 ^ (n - k)) *
          (4 * (9 * y ^ 2 - t)) ^ ((n - k) / 2) *
          (2 ^ k * bivLucasBalancing y t k + (6 * y) ^ k) *
          algebraMap ℚ R (_root_.bernoulli (n - k)))) =
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * (4 * (9 * y ^ 2 - t)) ^ ((n - k) / 2) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) *
          algebraMap ℚ R (genocchiNumber (n - k)) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [genocchiNumber_eq_mul_bernoulli]
    simp only [map_mul, map_sub, map_one, map_pow, map_ofNat]
    rw [pow_succ]
    ring
  rw [hlhs, section3_case2_corollary1 y t hn]
  have h2pow : (2 : R) ^ (n + 1) = (2 : R) ^ 2 * (2 : R) ^ (n - 1) := by
    rw [← two_pow_sub_one_mul_four hn]
    norm_num
    ring
  rw [h2pow]
  ring

/-- Field form of `section3_case2_corollary4_part2`, valid for all $n \in \mathbb{N}$. -/
theorem section3_case2_corollary4_part2_field {K : Type*} [Field K] [CharZero K]
    (y t : K) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : K) * (1 - 2 ^ (n - k)) * (4 * (9 * y ^ 2 - t)) ^ ((n - k) / 2) *
          (2 ^ k * bivLucasBalancing y t k + (6 * y) ^ k) *
          algebraMap ℚ K (_root_.bernoulli (n - k)) =
      -(n : K) * (2 : K) ^ ((n : ℤ) - 1) * (9 * y ^ 2 - t) * bivBalancing y t (n - 1) := by
  cases n with
  | zero => simp [Finset.filter_singleton, Nat.ModEq.rfl]
  | succ m =>
    have h := section3_case2_corollary4_part2 y t (by omega : 1 ≤ m + 1)
    have hexp : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hexp, zpow_natCast]
    simpa [Nat.add_sub_cancel] using h

/-- Real specialization of `section3_case2_corollary4_part2` for $9y^2 - t \ge 0$. -/
theorem section3_case2_corollary4_part2_real {y t : ℝ} (hnonneg : 0 ≤ 9 * y ^ 2 - t) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (1 - 2 ^ (n - k)) * (2 * √(9 * y ^ 2 - t)) ^ (n - k) *
          (2 ^ k * bivLucasBalancing y t k + (6 * y) ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      -(n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 1) * (9 * y ^ 2 - t) * bivBalancing y t (n - 1) := by
  rw [← section3_case2_corollary4_part2_field y t n]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
  rw [two_mul_real_sqrt_pow_eq hnonneg (mem_filter.mp hk).2 hkn]

/-- Complex specialization of `section3_case2_corollary4_part2`. -/
theorem section3_case2_corollary4_part2_complex (y t : ℂ) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℂ) * (1 - 2 ^ (n - k)) * (2 * Complex.sqrt (9 * y ^ 2 - t)) ^ (n - k) *
          (2 ^ k * bivLucasBalancing y t k + (6 * y) ^ k) *
          algebraMap ℚ ℂ (_root_.bernoulli (n - k)) =
      -(n : ℂ) * (2 : ℂ) ^ ((n : ℤ) - 1) * (9 * y ^ 2 - t) * bivBalancing y t (n - 1) := by
  rw [← section3_case2_corollary4_part2_field y t n]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
  rw [two_mul_complex_sqrt_pow_eq y t (mem_filter.mp hk).2 hkn]

/-- Parity-filtered weighted binomial convolution of bivariate Lucas-balancing polynomials with
factor $(n - k - 1)$ and Bernoulli numbers (first identity). -/
theorem section3_case2_corollary5_part1 {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * (4 * (9 * y ^ 2 - t)) ^ ((n - k) / 2) *
          ((n : ℤ) - k - 1 : ℤ) * (2 ^ k * bivLucasBalancing y t k - (6 * y) ^ k) *
          algebraMap ℚ R (_root_.bernoulli (n - k)) =
      2 * (n : R) * (1 - (n : R)) * (9 * y ^ 2 - t) * (6 * y) ^ (n - 2) := by
  refine bivPolyEval_balLucas_eq y t
    (P := ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
      (n.choose k : Polynomial (Polynomial ℚ)) *
        (4 * (9 * polyY ^ 2 - polyT)) ^ ((n - k) / 2) *
        (((n : ℤ) - k - 1 : ℤ) : Polynomial (Polynomial ℚ)) *
        (2 ^ k * bivLucasBalancing polyY polyT k - (6 * polyY) ^ k) *
        Polynomial.C (Polynomial.C (_root_.bernoulli (n - k))))
    (Q := 2 * (n : Polynomial (Polynomial ℚ)) * (1 - (n : Polynomial (Polynomial ℚ))) *
      (9 * polyY ^ 2 - polyT) * (6 * polyY) ^ (n - 2))
    (by simp only [map_mul, map_sub, map_pow, map_sum, map_ofNat, map_natCast,
      map_intCast, bivPolyEval_C_C, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivLucasBalancing])
    (by simp only [map_mul, map_sub, map_one, map_pow, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X])
    fun y' t' δ _ hsum hdiff _ hC ↦ ?_
  have hthm := theorem7_part1 (3 * y' + δ) (3 * y' - δ) n
  rw [hdiff, hsum] at hthm
  simp only [map_mul, map_sub, map_one, map_pow, map_sum, map_ofNat, map_natCast, map_intCast,
    bivPolyEval_C_C, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivLucasBalancing]
  refine eq_of_two_mul_eq ?_
  have hfilt :
      (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        2 * ((n.choose k : _) * (4 * (9 * y' ^ 2 - t')) ^ ((n - k) / 2) *
          (((n : ℤ) - k - 1 : ℤ) : _) * (2 ^ k * bivLucasBalancing y' t' k - (6 * y') ^ k) *
          algebraMap ℚ _ (_root_.bernoulli (n - k)))) =
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (((n : ℤ) - k - 1 : ℤ) : _) *
          ((n.choose k : _) * (4 * (9 * y' ^ 2 - t')) ^ ((n - k) / 2) *
            (2 ^ k * symmPhi (3 * y' + δ) (3 * y' - δ) k - 2 * (6 * y') ^ k)) *
          algebraMap ℚ _ (_root_.bernoulli (n - k)) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hC k]
    ring
  rw [Finset.mul_sum, hfilt, sum_filter_modEq_two_weighted n _ _root_.bernoulli
    (fun j hj1 hj2 ↦ _root_.bernoulli_eq_zero_of_odd hj1 hj2),
    sum_range_weighted_even_odd_eq hdiff n _, hthm]
  ring

/-- Real specialization of `section3_case2_corollary5_part1` for $9y^2 - t \ge 0$. -/
theorem section3_case2_corollary5_part1_real {y t : ℝ} (hnonneg : 0 ≤ 9 * y ^ 2 - t) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - t)) ^ (n - k) *
          ((n : ℤ) - k - 1 : ℤ) * (2 ^ k * bivLucasBalancing y t k - (6 * y) ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      2 * (n : ℝ) * (1 - (n : ℝ)) * (9 * y ^ 2 - t) * (6 * y) ^ (n - 2) := by
  rw [← section3_case2_corollary5_part1 y t n]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
  rw [two_mul_real_sqrt_pow_eq hnonneg (mem_filter.mp hk).2 hkn]

/-- Complex specialization of `section3_case2_corollary5_part1`. -/
theorem section3_case2_corollary5_part1_complex (y t : ℂ) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℂ) * (2 * Complex.sqrt (9 * y ^ 2 - t)) ^ (n - k) *
          ((n : ℤ) - k - 1 : ℤ) * (2 ^ k * bivLucasBalancing y t k - (6 * y) ^ k) *
          algebraMap ℚ ℂ (_root_.bernoulli (n - k)) =
      2 * (n : ℂ) * (1 - (n : ℂ)) * (9 * y ^ 2 - t) * (6 * y) ^ (n - 2) := by
  rw [← section3_case2_corollary5_part1 y t n]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
  rw [two_mul_complex_sqrt_pow_eq y t (mem_filter.mp hk).2 hkn]

/-- Parity-filtered weighted binomial convolution of bivariate Lucas-balancing polynomials with
factor $(n - k - 1)$ and Bernoulli numbers (second identity). -/
theorem section3_case2_corollary5_part2 {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * (1 - 2 ^ (n - k)) * (4 * (9 * y ^ 2 - t)) ^ ((n - k) / 2) *
          ((n : ℤ) - k - 1 : ℤ) * (2 ^ k * bivLucasBalancing y t k + (6 * y) ^ k) *
          algebraMap ℚ R (_root_.bernoulli (n - k)) =
      2 * (n : R) * (1 - (n : R)) * (9 * y ^ 2 - t) * (6 * y) ^ (n - 2) := by
  refine bivPolyEval_balLucas_eq y t
    (P := ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
      (n.choose k : Polynomial (Polynomial ℚ)) *
        (1 - 2 ^ (n - k)) *
        (4 * (9 * polyY ^ 2 - polyT)) ^ ((n - k) / 2) *
        (((n : ℤ) - k - 1 : ℤ) : Polynomial (Polynomial ℚ)) *
        (2 ^ k * bivLucasBalancing polyY polyT k + (6 * polyY) ^ k) *
        Polynomial.C (Polynomial.C (_root_.bernoulli (n - k))))
    (Q := 2 * (n : Polynomial (Polynomial ℚ)) * (1 - (n : Polynomial (Polynomial ℚ))) *
      (9 * polyY ^ 2 - polyT) * (6 * polyY) ^ (n - 2))
    (by simp only [map_mul, map_add, map_sub, map_one, map_pow, map_sum, map_ofNat, map_natCast,
      map_intCast, bivPolyEval_C_C, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivLucasBalancing])
    (by simp only [map_mul, map_sub, map_one, map_pow, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X])
    fun y' t' δ _ hsum hdiff _ hC ↦ ?_
  have hthm := theorem7_part2 (3 * y' + δ) (3 * y' - δ) n
  rw [hdiff, hsum] at hthm
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_sum, map_ofNat, map_natCast,
    map_intCast, bivPolyEval_C_C, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivLucasBalancing]
  refine eq_of_two_mul_eq ?_
  have hfilt :
      (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        2 * ((n.choose k : _) * (1 - 2 ^ (n - k)) *
          (4 * (9 * y' ^ 2 - t')) ^ ((n - k) / 2) *
          (((n : ℤ) - k - 1 : ℤ) : _) * (2 ^ k * bivLucasBalancing y' t' k + (6 * y') ^ k) *
          algebraMap ℚ _ (_root_.bernoulli (n - k)))) =
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (((n : ℤ) - k - 1 : ℤ) : _) *
          ((n.choose k : _) * (4 * (9 * y' ^ 2 - t')) ^ ((n - k) / 2) *
            ((1 - 2 ^ (n - k)) *
              (2 ^ k * symmPhi (3 * y' + δ) (3 * y' - δ) k + 2 * (6 * y') ^ k))) *
          algebraMap ℚ _ (_root_.bernoulli (n - k)) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hC k]
    ring
  have hcomm :
      (∑ k ∈ range (n + 1),
        (n.choose k : _) * ((3 * y' + δ) - (3 * y' - δ)) ^ (n - k) *
          ((n : ℤ) - k - 1 : ℤ) *
          ((1 - 2 ^ (n - k)) *
            (2 ^ k * symmPhi (3 * y' + δ) (3 * y' - δ) k + 2 * (6 * y') ^ k)) *
          algebraMap ℚ _ (_root_.bernoulli (n - k))) =
      ∑ k ∈ range (n + 1),
        (n.choose k : _) * ((3 * y' + δ) - (3 * y' - δ)) ^ (n - k) *
          (1 - 2 ^ (n - k)) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * symmPhi (3 * y' + δ) (3 * y' - δ) k + 2 * (6 * y') ^ k) *
          algebraMap ℚ _ (_root_.bernoulli (n - k)) :=
    sum_congr rfl fun k _ ↦ by ring
  rw [Finset.mul_sum, hfilt, sum_filter_modEq_two_weighted n _ _root_.bernoulli
    (fun j hj1 hj2 ↦ _root_.bernoulli_eq_zero_of_odd hj1 hj2),
    sum_range_weighted_even_odd_eq hdiff n _, hcomm, hthm]
  ring

/-- Real specialization of `section3_case2_corollary5_part2` for $9y^2 - t \ge 0$. -/
theorem section3_case2_corollary5_part2_real {y t : ℝ} (hnonneg : 0 ≤ 9 * y ^ 2 - t) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (1 - 2 ^ (n - k)) * (2 * √(9 * y ^ 2 - t)) ^ (n - k) *
          ((n : ℤ) - k - 1 : ℤ) * (2 ^ k * bivLucasBalancing y t k + (6 * y) ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      2 * (n : ℝ) * (1 - (n : ℝ)) * (9 * y ^ 2 - t) * (6 * y) ^ (n - 2) := by
  rw [← section3_case2_corollary5_part2 y t n]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
  rw [two_mul_real_sqrt_pow_eq hnonneg (mem_filter.mp hk).2 hkn]

/-- Complex specialization of `section3_case2_corollary5_part2`. -/
theorem section3_case2_corollary5_part2_complex (y t : ℂ) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℂ) * (1 - 2 ^ (n - k)) * (2 * Complex.sqrt (9 * y ^ 2 - t)) ^ (n - k) *
          ((n : ℤ) - k - 1 : ℤ) * (2 ^ k * bivLucasBalancing y t k + (6 * y) ^ k) *
          algebraMap ℚ ℂ (_root_.bernoulli (n - k)) =
      2 * (n : ℂ) * (1 - (n : ℂ)) * (9 * y ^ 2 - t) * (6 * y) ^ (n - 2) := by
  rw [← section3_case2_corollary5_part2 y t n]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
  rw [two_mul_complex_sqrt_pow_eq y t (mem_filter.mp hk).2 hkn]

/-- Division-free parity-filtered binomial convolution of bivariate Lucas-balancing polynomials
with divided Bernoulli numbers $B_{m+2-k} / (m + 2 - k)$ (first identity). -/
theorem section3_case2_corollary6_part1_divFree {R : Type*} [CommRing R] [Algebra ℚ R]
    (y t : R) (m : ℕ) :
    4 * (9 * y ^ 2 - t) * ((m : R) + 2) * ((m : R) + 1) *
        ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
          (m.choose k : R) * (4 * (9 * y ^ 2 - t)) ^ ((m - k) / 2) *
            algebraMap ℚ R (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
            (2 ^ k * bivLucasBalancing y t k - (6 * y) ^ k) =
      2 ^ (m + 2) * bivLucasBalancing y t (m + 2) - (6 * y) ^ (m + 2) -
        2 * (9 * y ^ 2 - t) * ((m : R) + 2) * ((m : R) + 1) * (6 * y) ^ m := by
  refine bivPolyEval_balLucas_eq y t
    (P := 4 * (9 * polyY ^ 2 - polyT) *
      ((m : Polynomial (Polynomial ℚ)) + 2) * ((m : Polynomial (Polynomial ℚ)) + 1) *
      ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : Polynomial (Polynomial ℚ)) *
          (4 * (9 * polyY ^ 2 - polyT)) ^ ((m - k) / 2) *
          Polynomial.C (Polynomial.C (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ))) *
          (2 ^ k * bivLucasBalancing polyY polyT k - (6 * polyY) ^ k))
    (Q := 2 ^ (m + 2) * bivLucasBalancing polyY polyT (m + 2) - (6 * polyY) ^ (m + 2) -
      2 * (9 * polyY ^ 2 - polyT) *
        ((m : Polynomial (Polynomial ℚ)) + 2) * ((m : Polynomial (Polynomial ℚ)) + 1) *
        (6 * polyY) ^ m)
    (by simp only [map_mul, map_add, map_sub, map_one, map_pow, map_sum, map_ofNat, map_natCast,
      bivPolyEval_C_C, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivLucasBalancing])
    (by simp only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivLucasBalancing])
    fun {S} _ _ _ _ y' t' δ _ hsum hdiff _ hC ↦ ?_
  have hthm := theorem8_part1_divFree (3 * y' + δ) (3 * y' - δ) m
  rw [hdiff, hsum, hC (m + 2)] at hthm
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_sum, map_ofNat, map_natCast,
    bivPolyEval_C_C, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivLucasBalancing]
  refine eq_of_two_mul_eq ?_
  have hlhs :
      2 * (4 * (9 * y' ^ 2 - t') * ((m : S) + 2) * ((m : S) + 1) *
        ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
          (m.choose k : S) * (4 * (9 * y' ^ 2 - t')) ^ ((m - k) / 2) *
            algebraMap ℚ S (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
            (2 ^ k * bivLucasBalancing y' t' k - (6 * y') ^ k)) =
      4 * (9 * y' ^ 2 - t') * ((m : S) + 2) * ((m : S) + 1) *
        ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
          (m.choose k : S) * ((3 * y' + δ) - (3 * y' - δ)) ^ (m - k) *
            algebraMap ℚ S (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
            (2 ^ k * symmPhi (3 * y' + δ) (3 * y' - δ) k - 2 * (6 * y') ^ k) := by
    rw [mul_left_comm 2, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
    rw [sub_pow_eq_four_mul_pow_div_two hdiff (mem_filter.mp hk).2 hkm, hC k]
    ring
  rw [hlhs, hthm]
  ring

/-- Parity-filtered binomial convolution of bivariate Lucas-balancing polynomials with divided
Bernoulli numbers $B_{m+2-k} / (m + 2 - k)$ (first identity) over a characteristic-zero field. -/
theorem section3_case2_corollary6_part1 {K : Type*} [Field K] [CharZero K] {y t : K}
    (hd : 9 * y ^ 2 - t ≠ 0) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : K) * (4 * (9 * y ^ 2 - t)) ^ ((m - k) / 2) *
          algebraMap ℚ K (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * bivLucasBalancing y t k - (6 * y) ^ k) =
      (2 ^ (m + 2) * bivLucasBalancing y t (m + 2) - (6 * y) ^ (m + 2)) /
        (4 * (9 * y ^ 2 - t) * ((m : K) + 2) * ((m : K) + 1)) - (6 * y) ^ m / 2 := by
  have hm2 : ((m : K) + 2) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  have hm1 : ((m : K) + 1) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
  have hden : 4 * (9 * y ^ 2 - t) * ((m : K) + 2) * ((m : K) + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd) hm2) hm1
  have hdf := section3_case2_corollary6_part1_divFree y t m
  rw [eq_sub_iff_add_eq, eq_div_iff hden]
  linear_combination hdf

/-- Real specialization of `section3_case2_corollary6_part1` for $9y^2 - t > 0$. -/
theorem section3_case2_corollary6_part1_real {y t : ℝ} (hpos : 0 < 9 * y ^ 2 - t) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : ℝ) * (2 * √(9 * y ^ 2 - t)) ^ (m - k) *
          algebraMap ℚ ℝ (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * bivLucasBalancing y t k - (6 * y) ^ k) =
      (2 ^ (m + 2) * bivLucasBalancing y t (m + 2) - (6 * y) ^ (m + 2)) /
        (4 * (9 * y ^ 2 - t) * ((m : ℝ) + 2) * ((m : ℝ) + 1)) - (6 * y) ^ m / 2 := by
  rw [← section3_case2_corollary6_part1 hpos.ne' m]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
  rw [two_mul_real_sqrt_pow_eq hpos.le (mem_filter.mp hk).2 hkm]

/-- Complex specialization of `section3_case2_corollary6_part1` for $9y^2 - t \neq 0$. -/
theorem section3_case2_corollary6_part1_complex {y t : ℂ} (hne : 9 * y ^ 2 - t ≠ 0) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : ℂ) * (2 * Complex.sqrt (9 * y ^ 2 - t)) ^ (m - k) *
          algebraMap ℚ ℂ (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * bivLucasBalancing y t k - (6 * y) ^ k) =
      (2 ^ (m + 2) * bivLucasBalancing y t (m + 2) - (6 * y) ^ (m + 2)) /
        (4 * (9 * y ^ 2 - t) * ((m : ℂ) + 2) * ((m : ℂ) + 1)) - (6 * y) ^ m / 2 := by
  rw [← section3_case2_corollary6_part1 hne m]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
  rw [two_mul_complex_sqrt_pow_eq y t (mem_filter.mp hk).2 hkm]

/-- Parity-filtered binomial convolution of bivariate Lucas-balancing polynomials with divided
Bernoulli numbers $B_{m+2-k} / (m + 2 - k)$ (second identity). -/
theorem section3_case2_corollary6_part2 {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : R) * (2 ^ (m - k + 2) - 1) * (4 * (9 * y ^ 2 - t)) ^ ((m - k) / 2) *
          algebraMap ℚ R (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) =
      (6 * y) ^ m := by
  refine bivPolyEval_balLucas_eq y t
    (P := ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
      (m.choose k : Polynomial (Polynomial ℚ)) *
        (2 ^ (m - k + 2) - 1) *
        (4 * (9 * polyY ^ 2 - polyT)) ^ ((m - k) / 2) *
        Polynomial.C (Polynomial.C (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ))) *
        (2 ^ (k + 1) * bivLucasBalancing polyY polyT k + 2 * (6 * polyY) ^ k))
    (Q := (6 * polyY) ^ m)
    (by simp only [map_mul, map_add, map_sub, map_one, map_pow, map_sum, map_ofNat, map_natCast,
      bivPolyEval_C_C, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivLucasBalancing])
    (by simp only [map_mul, map_pow, map_ofNat, bivPolyEval_C_X])
    fun y' t' δ _ hsum hdiff _ hC ↦ ?_
  have hthm := theorem8_part2 (3 * y' + δ) (3 * y' - δ) m
  rw [hsum] at hthm
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_sum, map_ofNat, map_natCast,
    bivPolyEval_C_C, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivLucasBalancing]
  rw [← hthm]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
  rw [sub_pow_eq_four_mul_pow_div_two hdiff (mem_filter.mp hk).2 hkm, hC k, pow_succ]
  ring

/-- Real specialization of `section3_case2_corollary6_part2` for $9y^2 - t \ge 0$. -/
theorem section3_case2_corollary6_part2_real {y t : ℝ} (hnonneg : 0 ≤ 9 * y ^ 2 - t) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : ℝ) * (2 ^ (m - k + 2) - 1) * (2 * √(9 * y ^ 2 - t)) ^ (m - k) *
          algebraMap ℚ ℝ (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) =
      (6 * y) ^ m := by
  rw [← section3_case2_corollary6_part2 y t m]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
  rw [two_mul_real_sqrt_pow_eq hnonneg (mem_filter.mp hk).2 hkm]

/-- Complex specialization of `section3_case2_corollary6_part2`. -/
theorem section3_case2_corollary6_part2_complex (y t : ℂ) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : ℂ) * (2 ^ (m - k + 2) - 1) * (2 * Complex.sqrt (9 * y ^ 2 - t)) ^ (m - k) *
          algebraMap ℚ ℂ (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) =
      (6 * y) ^ m := by
  rw [← section3_case2_corollary6_part2 y t m]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
  rw [two_mul_complex_sqrt_pow_eq y t (mem_filter.mp hk).2 hkm]

/-- Parity-filtered binomial convolution of bivariate Lucas-balancing polynomials with classical
Euler numbers over any commutative $\mathbb{Q}$-algebra. -/
theorem section3_case2_corollary7_of_sq {R : Type*} [CommRing R] [Algebra ℚ R] {y t δ : R}
    (hδ : δ ^ 2 = 9 * y ^ 2 - t) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * δ ^ (n - k) *
          (2 ^ k * bivLucasBalancing y t k + (6 * y) ^ k) *
          algebraMap ℚ R (eulerNumber (n - k)) =
      (6 * y + δ) ^ n + (6 * y - δ) ^ n := by
  have hthm := theorem9_commRing (3 * y + δ) (3 * y - δ) n
  refine eq_of_two_pow_mul_eq (n + 1) ?_
  rw [Finset.mul_sum]
  have hlhs :
      (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (2 : R) ^ (n + 1) * ((n.choose k : R) * δ ^ (n - k) *
          (2 ^ k * bivLucasBalancing y t k + (6 * y) ^ k) *
          algebraMap ℚ R (eulerNumber (n - k)))) =
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * ((3 * y + δ) - (3 * y - δ)) ^ (n - k) * 2 ^ k *
          (2 ^ k * symmPhi (3 * y + δ) (3 * y - δ) k +
            2 * ((3 * y + δ) + (3 * y - δ)) ^ k) *
          algebraMap ℚ R (eulerNumber (n - k)) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
    have hsub : (3 * y + δ) - (3 * y - δ) = 2 * δ := by ring
    have hsum : (3 * y + δ) + (3 * y - δ) = 6 * y := by ring
    have h2pow : (2 : R) ^ (n + 1) = 2 * (2 ^ (n - k) * 2 ^ k) := by
      rw [← pow_add, mul_comm 2, ← pow_succ, show n - k + k + 1 = n + 1 by omega]
    rw [hsub, hsum, mul_pow, (symmS_symmPhi_eq_bivBalancing_bivLucasBalancing hδ k).2, h2pow]
    ring
  rw [hlhs, hthm]
  have ha : 3 * (3 * y + δ) + (3 * y - δ) = 2 * (6 * y + δ) := by ring
  have hb : (3 * y + δ) + 3 * (3 * y - δ) = 2 * (6 * y - δ) := by ring
  rw [ha, hb, mul_pow, mul_pow, pow_succ]
  ring

/-- Real specialization of `section3_case2_corollary7_of_sq` for $9y^2 - t \ge 0$. -/
theorem section3_case2_corollary7_real {y t : ℝ} (hnonneg : 0 ≤ 9 * y ^ 2 - t) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(9 * y ^ 2 - t) ^ (n - k) *
          (2 ^ k * bivLucasBalancing y t k + (6 * y) ^ k) *
          algebraMap ℚ ℝ (eulerNumber (n - k)) =
      (6 * y + √(9 * y ^ 2 - t)) ^ n + (6 * y - √(9 * y ^ 2 - t)) ^ n :=
  section3_case2_corollary7_of_sq (Real.sq_sqrt hnonneg) n

/-- Complex specialization of `section3_case2_corollary7_of_sq`. -/
theorem section3_case2_corollary7_complex (y t : ℂ) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℂ) * Complex.sqrt (9 * y ^ 2 - t) ^ (n - k) *
          (2 ^ k * bivLucasBalancing y t k + (6 * y) ^ k) *
          algebraMap ℚ ℂ (eulerNumber (n - k)) =
      (6 * y + Complex.sqrt (9 * y ^ 2 - t)) ^ n + (6 * y - Complex.sqrt (9 * y ^ 2 - t)) ^ n :=
  section3_case2_corollary7_of_sq (Complex.sq_sqrt (9 * y ^ 2 - t)) n

end Case2Identities

/-! ### Specializations at $t = 1$ and $y = t = 1$ -/

section Case2Specializations

/-- Real specialization at $t = 1$ ($9y^2 - 1 > 0$) of the Genocchi, Bernoulli, and Euler number
convolutions to univariate balancing `balancingPoly` and Lucas-balancing `lucasBalancingPoly`
polynomials. -/
theorem section3_case2_balLucasPoly_real {y : ℝ} (hy : 0 < 9 * y ^ 2 - 1) (n : ℕ) :
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) *
          (2 ^ (k + 1) * Polynomial.eval y (lucasBalancingPoly ℝ k) + 2 * (6 * y) ^ k) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      -(n : ℝ) * 2 ^ (n + 1) * (9 * y ^ 2 - 1) *
        Polynomial.eval y (balancingPoly ℝ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ (k + 1) * Polynomial.eval y (lucasBalancingPoly ℝ k) + 2 * (6 * y) ^ k) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      8 * (n : ℝ) * (1 - (n : ℝ)) * (9 * y ^ 2 - 1) * (6 * y) ^ (n - 2)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) *
          algebraMap ℚ ℝ (genocchiNumber (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ (k + 1) * Polynomial.eval y (lucasBalancingPoly ℝ k) + 2 * (6 * y) ^ k) =
      -2 * (6 * y) ^ n) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) *
          (2 ^ k * Polynomial.eval y (lucasBalancingPoly ℝ k) - (6 * y) ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      (n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 1) * (9 * y ^ 2 - 1) *
        Polynomial.eval y (balancingPoly ℝ (n - 1))) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (1 - 2 ^ (n - k)) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) *
          (2 ^ k * Polynomial.eval y (lucasBalancingPoly ℝ k) + (6 * y) ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      -(n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 1) * (9 * y ^ 2 - 1) *
        Polynomial.eval y (balancingPoly ℝ (n - 1))) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * Polynomial.eval y (lucasBalancingPoly ℝ k) - (6 * y) ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      2 * (n : ℝ) * (1 - (n : ℝ)) * (9 * y ^ 2 - 1) * (6 * y) ^ (n - 2)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (1 - 2 ^ (n - k)) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) *
          ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * Polynomial.eval y (lucasBalancingPoly ℝ k) + (6 * y) ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      2 * (n : ℝ) * (1 - (n : ℝ)) * (9 * y ^ 2 - 1) * (6 * y) ^ (n - 2)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * Polynomial.eval y (lucasBalancingPoly ℝ k) - (6 * y) ^ k) =
      (2 ^ (n + 2) * Polynomial.eval y (lucasBalancingPoly ℝ (n + 2)) - (6 * y) ^ (n + 2)) /
        (4 * (9 * y ^ 2 - 1) * ((n : ℝ) + 2) * ((n : ℝ) + 1)) - (6 * y) ^ n / 2) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 ^ (n - k + 2) - 1) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ (k + 1) * Polynomial.eval y (lucasBalancingPoly ℝ k) + 2 * (6 * y) ^ k) =
      (6 * y) ^ n) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(9 * y ^ 2 - 1) ^ (n - k) *
          (2 ^ k * Polynomial.eval y (lucasBalancingPoly ℝ k) + (6 * y) ^ k) *
          algebraMap ℚ ℝ (eulerNumber (n - k)) =
      (6 * y + √(9 * y ^ 2 - 1)) ^ n + (6 * y - √(9 * y ^ 2 - 1)) ^ n) := by
  have hpos : (0 : ℝ) < 9 * y ^ 2 - 1 := hy
  have h1 := section3_case2_corollary1_real hpos.le n
  have h2 := section3_case2_corollary2_real hpos.le n
  have h3 := section3_case2_corollary3_real hpos.le n
  have h41 := section3_case2_corollary4_part1_real hpos.le n
  have h42 := section3_case2_corollary4_part2_real hpos.le n
  have h51 := section3_case2_corollary5_part1_real hpos.le n
  have h52 := section3_case2_corollary5_part2_real hpos.le n
  have h61 := section3_case2_corollary6_part1_real hpos n
  have h62 := section3_case2_corollary6_part2_real hpos.le n
  have h7 := section3_case2_corollary7_real hpos.le n
  simp only [bivBalancing_one_right, bivLucasBalancing_one_right]
    at h1 h2 h3 h41 h42 h51 h52 h61 h62 h7
  exact ⟨h1, h2, h3, h41, h42, h51, h52, h61, h62, h7⟩

/-- Real specialization at $y = t = 1$ ($\delta = \sqrt{8}$) of the Genocchi, Bernoulli, and Euler
number convolutions to classical balancing `Nat.balancingNumber` and Lucas-balancing
`Nat.lucasBalancingNumber` numbers. -/
theorem section3_case2_balLucasNumber_real (n : ℕ) :
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √8) ^ (n - k) *
          (2 ^ (k + 1) * (Nat.lucasBalancingNumber k : ℝ) + 2 * 6 ^ k) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      -(n : ℝ) * 2 ^ (n + 1) * 8 * (Nat.balancingNumber (n - 1) : ℝ)) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √8) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ (k + 1) * (Nat.lucasBalancingNumber k : ℝ) + 2 * 6 ^ k) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      8 * (n : ℝ) * (1 - (n : ℝ)) * 8 * 6 ^ (n - 2)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √8) ^ (n - k) *
          algebraMap ℚ ℝ (genocchiNumber (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ (k + 1) * (Nat.lucasBalancingNumber k : ℝ) + 2 * 6 ^ k) =
      -2 * 6 ^ n) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √8) ^ (n - k) *
          (2 ^ k * (Nat.lucasBalancingNumber k : ℝ) - 6 ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      (n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 1) * 8 * (Nat.balancingNumber (n - 1) : ℝ)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (1 - 2 ^ (n - k)) * (2 * √8) ^ (n - k) *
          (2 ^ k * (Nat.lucasBalancingNumber k : ℝ) + 6 ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      -(n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 1) * 8 * (Nat.balancingNumber (n - 1) : ℝ)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √8) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * (Nat.lucasBalancingNumber k : ℝ) - 6 ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      2 * (n : ℝ) * (1 - (n : ℝ)) * 8 * 6 ^ (n - 2)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (1 - 2 ^ (n - k)) * (2 * √8) ^ (n - k) *
          ((n : ℤ) - k - 1 : ℤ) * (2 ^ k * (Nat.lucasBalancingNumber k : ℝ) + 6 ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      2 * (n : ℝ) * (1 - (n : ℝ)) * 8 * 6 ^ (n - 2)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √8) ^ (n - k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * (Nat.lucasBalancingNumber k : ℝ) - 6 ^ k) =
      (2 ^ (n + 2) * (Nat.lucasBalancingNumber (n + 2) : ℝ) - 6 ^ (n + 2)) /
        (32 * ((n : ℝ) + 2) * ((n : ℝ) + 1)) - 6 ^ n / 2) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 ^ (n - k + 2) - 1) * (2 * √8) ^ (n - k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ (k + 1) * (Nat.lucasBalancingNumber k : ℝ) + 2 * 6 ^ k) =
      6 ^ n) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √8 ^ (n - k) *
          (2 ^ k * (Nat.lucasBalancingNumber k : ℝ) + 6 ^ k) *
          algebraMap ℚ ℝ (eulerNumber (n - k)) =
      (6 + √8) ^ n + (6 - √8) ^ n) := by
  have hpos : (0 : ℝ) < 9 * (1 : ℝ) ^ 2 - 1 := by norm_num
  have h98 : (9 * (1 : ℝ) ^ 2 - 1) = 8 := by norm_num
  have h48 : (4 * (8 : ℝ)) = 32 := by norm_num
  have h1 := section3_case2_corollary1_real hpos.le n
  have h2 := section3_case2_corollary2_real hpos.le n
  have h3 := section3_case2_corollary3_real hpos.le n
  have h41 := section3_case2_corollary4_part1_real hpos.le n
  have h42 := section3_case2_corollary4_part2_real hpos.le n
  have h51 := section3_case2_corollary5_part1_real hpos.le n
  have h52 := section3_case2_corollary5_part2_real hpos.le n
  have h61 := section3_case2_corollary6_part1_real hpos n
  have h62 := section3_case2_corollary6_part2_real hpos.le n
  have h7 := section3_case2_corollary7_real hpos.le n
  simp only [h98, mul_one, bivBalancing_one_right, bivLucasBalancing_one_right,
    eval_one_balancingPoly, eval_one_lucasBalancingPoly]
    at h1 h2 h3 h41 h42 h51 h52 h61 h62 h7
  rw [h48] at h61
  exact ⟨h1, h2, h3, h41, h42, h51, h52, h61, h62, h7⟩

/-- Combined $t = 1$ (balancing and Lucas-balancing polynomials) and $y = t = 1$ (balancing and
Lucas-balancing numbers, $\delta = \sqrt{8}$) specializations. -/
theorem section3_case2_specializations {y : ℝ} (hy : 0 < 9 * y ^ 2 - 1) (n : ℕ) :
    ((∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) *
          (2 ^ (k + 1) * Polynomial.eval y (lucasBalancingPoly ℝ k) + 2 * (6 * y) ^ k) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      -(n : ℝ) * 2 ^ (n + 1) * (9 * y ^ 2 - 1) *
        Polynomial.eval y (balancingPoly ℝ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ (k + 1) * Polynomial.eval y (lucasBalancingPoly ℝ k) + 2 * (6 * y) ^ k) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      8 * (n : ℝ) * (1 - (n : ℝ)) * (9 * y ^ 2 - 1) * (6 * y) ^ (n - 2)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) *
          algebraMap ℚ ℝ (genocchiNumber (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ (k + 1) * Polynomial.eval y (lucasBalancingPoly ℝ k) + 2 * (6 * y) ^ k) =
      -2 * (6 * y) ^ n) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) *
          (2 ^ k * Polynomial.eval y (lucasBalancingPoly ℝ k) - (6 * y) ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      (n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 1) * (9 * y ^ 2 - 1) *
        Polynomial.eval y (balancingPoly ℝ (n - 1))) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (1 - 2 ^ (n - k)) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) *
          (2 ^ k * Polynomial.eval y (lucasBalancingPoly ℝ k) + (6 * y) ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      -(n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 1) * (9 * y ^ 2 - 1) *
        Polynomial.eval y (balancingPoly ℝ (n - 1))) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * Polynomial.eval y (lucasBalancingPoly ℝ k) - (6 * y) ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      2 * (n : ℝ) * (1 - (n : ℝ)) * (9 * y ^ 2 - 1) * (6 * y) ^ (n - 2)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (1 - 2 ^ (n - k)) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) *
          ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * Polynomial.eval y (lucasBalancingPoly ℝ k) + (6 * y) ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      2 * (n : ℝ) * (1 - (n : ℝ)) * (9 * y ^ 2 - 1) * (6 * y) ^ (n - 2)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * Polynomial.eval y (lucasBalancingPoly ℝ k) - (6 * y) ^ k) =
      (2 ^ (n + 2) * Polynomial.eval y (lucasBalancingPoly ℝ (n + 2)) - (6 * y) ^ (n + 2)) /
        (4 * (9 * y ^ 2 - 1) * ((n : ℝ) + 2) * ((n : ℝ) + 1)) - (6 * y) ^ n / 2) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 ^ (n - k + 2) - 1) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ (k + 1) * Polynomial.eval y (lucasBalancingPoly ℝ k) + 2 * (6 * y) ^ k) =
      (6 * y) ^ n) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(9 * y ^ 2 - 1) ^ (n - k) *
          (2 ^ k * Polynomial.eval y (lucasBalancingPoly ℝ k) + (6 * y) ^ k) *
          algebraMap ℚ ℝ (eulerNumber (n - k)) =
      (6 * y + √(9 * y ^ 2 - 1)) ^ n + (6 * y - √(9 * y ^ 2 - 1)) ^ n)) ∧
    ((∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √8) ^ (n - k) *
          (2 ^ (k + 1) * (Nat.lucasBalancingNumber k : ℝ) + 2 * 6 ^ k) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      -(n : ℝ) * 2 ^ (n + 1) * 8 * (Nat.balancingNumber (n - 1) : ℝ)) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √8) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ (k + 1) * (Nat.lucasBalancingNumber k : ℝ) + 2 * 6 ^ k) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      8 * (n : ℝ) * (1 - (n : ℝ)) * 8 * 6 ^ (n - 2)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √8) ^ (n - k) *
          algebraMap ℚ ℝ (genocchiNumber (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ (k + 1) * (Nat.lucasBalancingNumber k : ℝ) + 2 * 6 ^ k) =
      -2 * 6 ^ n) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √8) ^ (n - k) *
          (2 ^ k * (Nat.lucasBalancingNumber k : ℝ) - 6 ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      (n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 1) * 8 * (Nat.balancingNumber (n - 1) : ℝ)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (1 - 2 ^ (n - k)) * (2 * √8) ^ (n - k) *
          (2 ^ k * (Nat.lucasBalancingNumber k : ℝ) + 6 ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      -(n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 1) * 8 * (Nat.balancingNumber (n - 1) : ℝ)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √8) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * (Nat.lucasBalancingNumber k : ℝ) - 6 ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      2 * (n : ℝ) * (1 - (n : ℝ)) * 8 * 6 ^ (n - 2)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (1 - 2 ^ (n - k)) * (2 * √8) ^ (n - k) *
          ((n : ℤ) - k - 1 : ℤ) * (2 ^ k * (Nat.lucasBalancingNumber k : ℝ) + 6 ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      2 * (n : ℝ) * (1 - (n : ℝ)) * 8 * 6 ^ (n - 2)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 * √8) ^ (n - k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * (Nat.lucasBalancingNumber k : ℝ) - 6 ^ k) =
      (2 ^ (n + 2) * (Nat.lucasBalancingNumber (n + 2) : ℝ) - 6 ^ (n + 2)) /
        (32 * ((n : ℝ) + 2) * ((n : ℝ) + 1)) - 6 ^ n / 2) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (2 ^ (n - k + 2) - 1) * (2 * √8) ^ (n - k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ (k + 1) * (Nat.lucasBalancingNumber k : ℝ) + 2 * 6 ^ k) =
      6 ^ n) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √8 ^ (n - k) *
          (2 ^ k * (Nat.lucasBalancingNumber k : ℝ) + 6 ^ k) *
          algebraMap ℚ ℝ (eulerNumber (n - k)) =
      (6 + √8) ^ n + (6 - √8) ^ n)) :=
  ⟨section3_case2_balLucasPoly_real hy n, section3_case2_balLucasNumber_real n⟩

end Case2Specializations

end Papers.arxiv_2504_20219

end
