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
# Bivariate Fibonacci and Lucas Convolutions with Number Sequences (`arXiv:2504.20219v1`)

This module formalizes Section 3.2, Case 1 (Corollaries 1–7) of Bouzeraib, Boussayoud, and
Boulaaras, *"The new combinatorial identities of symmetric functions"* (`arXiv:2504.20219v1`),
specializing Section 3.1 to $x_1 = \frac{y + \sqrt{y^2 + 4t}}{2}$ and
$x_2 = \frac{y - \sqrt{y^2 + 4t}}{2}$.

## Main declarations

* `Papers.arxiv_2504_20219.section3_case1_corollary1`,
  `Papers.arxiv_2504_20219.section3_case1_corollary2_of_sq`,
  `Papers.arxiv_2504_20219.section3_case1_corollary3` (plus `_field`, `_real`, `_complex`
  specializations): parity-filtered, weighted, and divided binomial convolutions of bivariate Lucas
  sequences `bivLucas` and power sums with classical Genocchi numbers `genocchiNumber`.
* `Papers.arxiv_2504_20219.section3_case1_corollary4_part1`,
  `Papers.arxiv_2504_20219.section3_case1_corollary4_part2`,
  `Papers.arxiv_2504_20219.section3_case1_corollary5_part1`,
  `Papers.arxiv_2504_20219.section3_case1_corollary5_part2`,
  `Papers.arxiv_2504_20219.section3_case1_corollary6_part1_divFree`,
  `Papers.arxiv_2504_20219.section3_case1_corollary6_part1`,
  `Papers.arxiv_2504_20219.section3_case1_corollary6_part2` (plus `_field`, `_real`, `_complex`
  specializations): parity-filtered, weighted, and divided binomial convolutions of `bivLucas` and
  power sums with classical Bernoulli numbers `_root_.bernoulli`.
* `Papers.arxiv_2504_20219.section3_case1_corollary7_commRing`,
  `Papers.arxiv_2504_20219.section3_case1_corollary7_of_sq` (plus `_real`, `_complex`
  specializations): parity-filtered binomial convolutions of `bivLucas` and power sums with
  classical Euler numbers `eulerNumber`.
* `Papers.arxiv_2504_20219.section3_case1_fibLucasPoly_real`,
  `Papers.arxiv_2504_20219.section3_case1_fibLucasNumber_real`,
  `Papers.arxiv_2504_20219.section3_case1_specializations`: specializations at $t = 1$ to
  `Polynomial.fibonacciPoly` / `Polynomial.lucasPoly` and at $y = t = 1$ ($\delta = \sqrt{5}$) to
  `Nat.fib` / `Nat.lucas`.

## Source correspondence

- `main.tex`:
  - Section 3.2, Case 1, Corollary 1: `section3_case1_corollary1`,
    `section3_case1_corollary1_field`, `section3_case1_corollary1_real`,
    `section3_case1_corollary1_complex`
  - Section 3.2, Case 1, Corollary 2: `section3_case1_corollary2_of_sq`,
    `section3_case1_corollary2_real`, `section3_case1_corollary2_complex`
  - Section 3.2, Case 1, Corollary 3: `section3_case1_corollary3`,
    `section3_case1_corollary3_real`, `section3_case1_corollary3_complex`
  - Section 3.2, Case 1, Corollary 4: `section3_case1_corollary4_part1`,
    `section3_case1_corollary4_part1_field`, `section3_case1_corollary4_part1_real`,
    `section3_case1_corollary4_part1_complex`, `section3_case1_corollary4_part2`,
    `section3_case1_corollary4_part2_field`, `section3_case1_corollary4_part2_real`,
    `section3_case1_corollary4_part2_complex`
  - Section 3.2, Case 1, Corollary 5: `section3_case1_corollary5_part1`,
    `section3_case1_corollary5_part1_real`, `section3_case1_corollary5_part1_complex`,
    `section3_case1_corollary5_part2`, `section3_case1_corollary5_part2_real`,
    `section3_case1_corollary5_part2_complex`
  - Section 3.2, Case 1, Corollary 6: `section3_case1_corollary6_part1_divFree`,
    `section3_case1_corollary6_part1`, `section3_case1_corollary6_part1_real`,
    `section3_case1_corollary6_part1_complex`, `section3_case1_corollary6_part2`,
    `section3_case1_corollary6_part2_real`, `section3_case1_corollary6_part2_complex`
  - Section 3.2, Case 1, Corollary 7: `section3_case1_corollary7_commRing`,
    `section3_case1_corollary7_of_sq`, `section3_case1_corollary7_real`,
    `section3_case1_corollary7_complex`
  - Section 3.2, Case 1 ($t = 1$ and $y = t = 1$): `section3_case1_fibLucasPoly_real`,
    `section3_case1_fibLucasNumber_real`, `section3_case1_specializations`

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2504_20219/Errata.lean` (items 10–14) for
explicit counterexamples against the printed discrepancies in Corollaries 1–6:

- **Section 3.2, Case 1, Corollary 1**: `main.tex` prints $2 x^k$ instead of $2 y^k$
  on the left-hand side (stray variable $x$ for $y$).
- **Section 3.2, Case 1, Corollary 2**: `main.tex` prints $2 x^k$ on the left-hand side and
  $x^{n-2}$ on the right-hand side instead of $2 y^k$ and $y^{n-2}$.
- **Section 3.2, Case 1, Corollary 3**: `main.tex` inherits the shifted index $G_{m-k-2}$
  (repaired to $G_{m+2-k}$), prints denominator $n - k - 2$ (repaired to $m + 2 - k$), and
  prints a stray factor $(y^2 + 4t)$ and $x^m$ on the right-hand side ($-2(y^2 + 4t)x^m$ instead
  of $-2 y^m$).
- **Section 3.2, Case 1, Corollary 4**: `main.tex` omits the parity filter $n \equiv k \pmod{2}$
  on both summations and prints $L_{n-1}(y, t)$ instead of $F_{n-1}(y, t)$ on both right-hand
  sides.
- **Section 3.2, Case 1, Corollary 5**: `main.tex` prints $(y^2 + 4t)^2$ instead of $(y^2 + 4t)$
  on both right-hand sides (and $x^{n-2}$ instead of $y^{n-2}$ in the first identity).
- **Section 3.2, Case 1, Corollary 6**: `main.tex` prints $n$ in place of $m$ in the summation
  bounds, writes index $n - k - 2$ instead of $m + 2 - k$ (and $(2^{n-k} - 1)$ instead of
  $(2^{m-k+2} - 1)$ in the second identity), and omits parentheses around
  $L_{m+2}(y, t) - 2 y^{m+2}$ (also printing $2 x^{m+2}$ for $2 y^{m+2}$) in the numerator of the
  first identity.
- **Section 3.2, Case 1, Corollary 7**: `main.tex` places the exponent $n - k$ inside
  the parentheses of $\left(\frac{\sqrt{y^2 + 4t}}{2}\right)^{n-k}$; the mathematical identity
  itself is exact.
-/

public section

namespace Papers.arxiv_2504_20219

open Finset Nat

/-! ### Private parity-power and bivariate root-transfer helpers -/

section Helpers

private lemma pow_sub_eq_sq_pow_div_two {R : Type*} [CommMonoid R] {δ d : R} (hδ : δ ^ 2 = d)
    {n k : ℕ} (hkn : k ≤ n) (hmod : n ≡ k [MOD 2]) :
    δ ^ (n - k) = d ^ ((n - k) / 2) := by
  have hmul : 2 * ((n - k) / 2) = n - k := by
    rw [Nat.ModEq] at hmod
    omega
  conv_lhs => rw [← hmul, pow_mul, hδ]

private lemma sum_filter_parity_sq_eq {R : Type*} [CommRing R] {y t δ : R}
    (hδ : δ ^ 2 = y ^ 2 + 4 * t) (n : ℕ) (f : ℕ → R) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * (y ^ 2 + 4 * t) ^ ((n - k) / 2) * f k =
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * δ ^ (n - k) * f k := by
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_filter, mem_range] at hk
  rw [pow_sub_eq_sq_pow_div_two hδ (Nat.lt_succ_iff.mp hk.1) hk.2]

private lemma half_add_sub_half_sub {S : Type*} [CommRing S] [Algebra ℚ S] (y δ : S) :
    algebraMap ℚ S (1 / 2 : ℚ) * (y + δ) - algebraMap ℚ S (1 / 2 : ℚ) * (y - δ) = δ := by
  have hhalf : algebraMap ℚ S (1 / 2 : ℚ) * (2 : S) = 1 := by
    rw [← map_ofNat (algebraMap ℚ S) 2, ← map_mul]
    norm_num
  calc
    algebraMap ℚ S (1 / 2 : ℚ) * (y + δ) - algebraMap ℚ S (1 / 2 : ℚ) * (y - δ)
        = (algebraMap ℚ S (1 / 2 : ℚ) * 2) * δ := by ring
    _ = δ := by rw [hhalf, one_mul]

private lemma bivPolyEval_parity_sum_eq_of_roots (n : ℕ)
    (f : ℕ → Polynomial (Polynomial ℚ)) (Q : Polynomial (Polynomial ℚ))
    (hroots : ∀ {S : Type} [CommRing S] [IsDomain S] [CharZero S] [Algebra ℚ S] (y t δ : S),
      let x₁ := algebraMap ℚ S (1 / 2 : ℚ) * (y + δ)
      let x₂ := algebraMap ℚ S (1 / 2 : ℚ) * (y - δ)
      δ ^ 2 = y ^ 2 + 4 * t →
        x₁ + x₂ = y →
        (x₁ - x₂) ^ 2 = y ^ 2 + 4 * t →
        (∀ m : ℕ, symmS x₁ x₂ ((m : ℤ) - 1) = bivFibonacci y t m) →
        (∀ m : ℕ, symmPhi x₁ x₂ m = bivLucas y t m) →
        ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
          (n.choose k : S) * (x₁ - x₂) ^ (n - k) * bivPolyEval y t (f k) = bivPolyEval y t Q)
    {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * (y ^ 2 + 4 * t) ^ ((n - k) / 2) * bivPolyEval y t (f k) =
      bivPolyEval y t Q := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let P : Polynomial (Polynomial ℚ) :=
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
      Polynomial.C (Polynomial.C (n.choose k : ℚ)) * (Y ^ 2 + 4 * T) ^ ((n - k) / 2) * f k
  suffices hgen : bivPolyEval y t P = bivPolyEval y t Q by
    simpa only [P, map_sum, map_mul, map_pow, map_add, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, Y, T] using hgen
  refine bivPolyEval_eq_of_fibLucas_roots (fun y' t' δ hδ hsum hdiff hF hL ↦ ?_) y t
  have hx : algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ) -
      algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ) = δ := half_add_sub_half_sub y' δ
  have hsum_eq := sum_filter_parity_sq_eq hδ n (fun k ↦ bivPolyEval y' t' (f k))
  rw [← hx] at hsum_eq
  simp only [P, map_sum, map_mul, map_pow, map_add, map_ofNat, map_natCast,
    bivPolyEval_C_X, bivPolyEval_X, Y, T]
  rw [hsum_eq]
  exact hroots y' t' δ hδ hsum hdiff hF hL

private lemma symmS_natCast_sub_two_eq {S : Type*} [CommRing S] (x₁ x₂ : S) {n : ℕ}
    {F : ℕ → S} (hF : ∀ m : ℕ, symmS x₁ x₂ ((m : ℤ) - 1) = F m) :
    symmS x₁ x₂ ((n : ℤ) - 2) = F (n - 1) := by
  rcases n with _ | m
  · simpa using hF 0
  · have hexp : (((m + 1 : ℕ) : ℤ) - 2) = ((m : ℤ) - 1) := by omega
    rw [hexp, Nat.add_sub_cancel, hF m]

private lemma not_modEq_two_iff_odd_sub {n k : ℕ} (hkn : k ≤ n) :
    ¬ (n ≡ k [MOD 2]) ↔ Odd (n - k) := by
  rw [Nat.ModEq, Nat.odd_iff]
  omega

end Helpers

/-! ### Section 3.2, Case 1: Genocchi Convolutions (Corollaries 1–3) -/

section GenocchiCorollaries

/-- Parity-filtered binomial convolution of $2^k L_k(y, t) + 2 y^k$ with classical Genocchi
numbers for $n \ge 1$ over a commutative $\mathbb{Q}$-algebra. -/
theorem section3_case1_corollary1 {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * (y ^ 2 + 4 * t) ^ ((n - k) / 2) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          algebraMap ℚ R (genocchiNumber (n - k)) =
      -(n : R) * 2 ^ (n - 1) * (y ^ 2 + 4 * t) * bivFibonacci y t (n - 1) := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let f : ℕ → Polynomial (Polynomial ℚ) := fun k ↦
    (2 ^ k * bivLucas Y T k + 2 * Y ^ k) *
      Polynomial.C (Polynomial.C (genocchiNumber (n - k)))
  let Q : Polynomial (Polynomial ℚ) :=
    -Polynomial.C (Polynomial.C (n : ℚ)) * 2 ^ (n - 1) * (Y ^ 2 + 4 * T) *
      bivFibonacci Y T (n - 1)
  have hgen := bivPolyEval_parity_sum_eq_of_roots n f Q (fun y' t' δ _ hsum hdiff hF hL ↦ ?_) y t
  · simpa only [f, Q, map_neg, map_mul, map_add, map_pow, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_C_C, bivPolyEval_bivFibonacci,
      bivPolyEval_bivLucas, mul_assoc, Y, T] using hgen
  · have hthm := theorem3
      (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ)) (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) hn
    rw [hsum, hdiff, symmS_natCast_sub_two_eq _ _ hF] at hthm
    simp only [f, Q, map_neg, map_mul, map_add, map_pow, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_C_C, bivPolyEval_bivFibonacci,
      bivPolyEval_bivLucas, Y, T]
    rw [← hthm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hL k]
    ring

/-- Field form of `section3_case1_corollary1`, valid for all $n \in \mathbb{N}$. -/
theorem section3_case1_corollary1_field {K : Type*} [Field K] [CharZero K] (y t : K) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : K) * (y ^ 2 + 4 * t) ^ ((n - k) / 2) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          algebraMap ℚ K (genocchiNumber (n - k)) =
      -(n : K) * (2 : K) ^ ((n : ℤ) - 1) * (y ^ 2 + 4 * t) * bivFibonacci y t (n - 1) := by
  cases n with
  | zero => simp [Finset.filter_singleton, Nat.ModEq.rfl]
  | succ m =>
    have h := section3_case1_corollary1 y t (by omega : 1 ≤ m + 1)
    have hexp : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hexp, zpow_natCast]
    simpa [Nat.add_sub_cancel] using h

/-- Real specialization of `section3_case1_corollary1_field` for $y^2 + 4t \ge 0$. -/
theorem section3_case1_corollary1_real {y t : ℝ} (hnonneg : 0 ≤ y ^ 2 + 4 * t) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4 * t) ^ (n - k) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      -(n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 1) * (y ^ 2 + 4 * t) * bivFibonacci y t (n - 1) := by
  have h := section3_case1_corollary1_field y t n
  simp_rw [mul_assoc ((n.choose _ : ℝ) * _)] at h ⊢
  rw [← sum_filter_parity_sq_eq (Real.sq_sqrt hnonneg) n]
  exact h

/-- Complex specialization of `section3_case1_corollary1_field`. -/
theorem section3_case1_corollary1_complex (y t : ℂ) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℂ) * Complex.sqrt (y ^ 2 + 4 * t) ^ (n - k) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          algebraMap ℚ ℂ (genocchiNumber (n - k)) =
      -(n : ℂ) * (2 : ℂ) ^ ((n : ℤ) - 1) * (y ^ 2 + 4 * t) * bivFibonacci y t (n - 1) := by
  have h := section3_case1_corollary1_field y t n
  simp_rw [mul_assoc ((n.choose _ : ℂ) * _)] at h ⊢
  rw [← sum_filter_parity_sq_eq (Complex.sq_sqrt (y ^ 2 + 4 * t)) n]
  exact h

/-- Weighted binomial convolution of $2^k L_k(y, t) + 2 y^k$ with factor $(n - k - 1)$ and
classical Genocchi numbers whenever $\delta^2 = y^2 + 4t$ in a commutative $\mathbb{Q}$-algebra. -/
theorem section3_case1_corollary2_of_sq {R : Type*} [CommRing R] [Algebra ℚ R] {y t δ : R}
    (hδ : δ ^ 2 = y ^ 2 + 4 * t) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) * δ ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          algebraMap ℚ R (genocchiNumber (n - k)) =
      2 * (n : R) * (1 - (n : R)) * (y ^ 2 + 4 * t) * y ^ (n - 2) := by
  let x₁ := algebraMap ℚ R (1 / 2 : ℚ) * (y + δ)
  let x₂ := algebraMap ℚ R (1 / 2 : ℚ) * (y - δ)
  have hhalf : algebraMap ℚ R (1 / 2 : ℚ) * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  have hsum : x₁ + x₂ = y := by
    dsimp only [x₁, x₂]
    calc
      algebraMap ℚ R (1 / 2 : ℚ) * (y + δ) + algebraMap ℚ R (1 / 2 : ℚ) * (y - δ)
          = (algebraMap ℚ R (1 / 2 : ℚ) * 2) * y := by ring
      _ = y := by rw [hhalf, one_mul]
  have hsub : x₁ - x₂ = δ := half_add_sub_half_sub y δ
  have hthm := theorem4 x₁ x₂ n
  rw [hsub, hsum, hδ] at hthm
  have hrhs : -2 * (n : R) * ((n : R) - 1) * (y ^ 2 + 4 * t) * y ^ (n - 2) =
      2 * (n : R) * (1 - (n : R)) * (y ^ 2 + 4 * t) * y ^ (n - 2) := by
    ring
  rw [← hrhs, ← hthm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [(symmS_symmPhi_eq_bivFibonacci_bivLucas hδ k).2]

/-- Real specialization of `section3_case1_corollary2_of_sq` for $y^2 + 4t \ge 0$. -/
theorem section3_case1_corollary2_real {y t : ℝ} (hnonneg : 0 ≤ y ^ 2 + 4 * t) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √(y ^ 2 + 4 * t) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      2 * (n : ℝ) * (1 - (n : ℝ)) * (y ^ 2 + 4 * t) * y ^ (n - 2) :=
  section3_case1_corollary2_of_sq (Real.sq_sqrt hnonneg) n

/-- Complex specialization of `section3_case1_corollary2_of_sq`. -/
theorem section3_case1_corollary2_complex (y t : ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * Complex.sqrt (y ^ 2 + 4 * t) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          algebraMap ℚ ℂ (genocchiNumber (n - k)) =
      2 * (n : ℂ) * (1 - (n : ℂ)) * (y ^ 2 + 4 * t) * y ^ (n - 2) :=
  section3_case1_corollary2_of_sq (Complex.sq_sqrt (y ^ 2 + 4 * t)) n

/-- Parity-filtered binomial convolution of $2^k L_k(y, t) + 2 y^k$ with divided Genocchi numbers
$G_{m+2-k} / (m + 2 - k)$ over a commutative $\mathbb{Q}$-algebra. -/
theorem section3_case1_corollary3 {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : R) * (y ^ 2 + 4 * t) ^ ((m - k) / 2) *
          algebraMap ℚ R (genocchiNumber (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) =
      -2 * y ^ m := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let f : ℕ → Polynomial (Polynomial ℚ) := fun k ↦
    Polynomial.C (Polynomial.C (genocchiNumber (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ))) *
      (2 ^ k * bivLucas Y T k + 2 * Y ^ k)
  let Q : Polynomial (Polynomial ℚ) := -2 * Y ^ m
  have hgen := bivPolyEval_parity_sum_eq_of_roots m f Q (fun y' t' δ _ hsum _ _ hL ↦ ?_) y t
  · simpa only [f, Q, map_neg, map_mul, map_add, map_pow, map_ofNat,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_C_C, bivPolyEval_bivLucas,
      mul_assoc, Y, T] using hgen
  · have hthm := theorem5
      (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ)) (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) m
    rw [hsum] at hthm
    simp only [f, Q, map_neg, map_mul, map_add, map_pow, map_ofNat,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_C_C, bivPolyEval_bivLucas, Y, T]
    rw [← hthm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hL k]
    ring

/-- Real specialization of `section3_case1_corollary3` for $y^2 + 4t \ge 0$. -/
theorem section3_case1_corollary3_real {y t : ℝ} (hnonneg : 0 ≤ y ^ 2 + 4 * t) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : ℝ) * √(y ^ 2 + 4 * t) ^ (m - k) *
          algebraMap ℚ ℝ (genocchiNumber (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) =
      -2 * y ^ m := by
  have h := section3_case1_corollary3 y t m
  simp_rw [mul_assoc ((m.choose _ : ℝ) * _)] at h ⊢
  rw [← sum_filter_parity_sq_eq (Real.sq_sqrt hnonneg) m]
  exact h

/-- Complex specialization of `section3_case1_corollary3`. -/
theorem section3_case1_corollary3_complex (y t : ℂ) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : ℂ) * Complex.sqrt (y ^ 2 + 4 * t) ^ (m - k) *
          algebraMap ℚ ℂ (genocchiNumber (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) =
      -2 * y ^ m := by
  have h := section3_case1_corollary3 y t m
  simp_rw [mul_assoc ((m.choose _ : ℂ) * _)] at h ⊢
  rw [← sum_filter_parity_sq_eq (Complex.sq_sqrt (y ^ 2 + 4 * t)) m]
  exact h

end GenocchiCorollaries

/-! ### Section 3.2, Case 1: Bernoulli Convolutions (Corollaries 4–6) -/

section BernoulliCorollaries

/-- Parity-filtered binomial convolution of $2^k L_k(y, t) - 2 y^k$ with classical Bernoulli
numbers for $n \ge 1$ over a commutative $\mathbb{Q}$-algebra. -/
theorem section3_case1_corollary4_part1 {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * (y ^ 2 + 4 * t) ^ ((n - k) / 2) *
          (2 ^ k * bivLucas y t k - 2 * y ^ k) *
          algebraMap ℚ R (_root_.bernoulli (n - k)) =
      (n : R) * 2 ^ (n - 2) * (y ^ 2 + 4 * t) * bivFibonacci y t (n - 1) := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let f : ℕ → Polynomial (Polynomial ℚ) := fun k ↦
    (2 ^ k * bivLucas Y T k - 2 * Y ^ k) *
      Polynomial.C (Polynomial.C (_root_.bernoulli (n - k)))
  let Q : Polynomial (Polynomial ℚ) :=
    Polynomial.C (Polynomial.C (n : ℚ)) * 2 ^ (n - 2) * (Y ^ 2 + 4 * T) *
      bivFibonacci Y T (n - 1)
  have hgen := bivPolyEval_parity_sum_eq_of_roots n f Q (fun y' t' δ _ hsum hdiff hF hL ↦ ?_) y t
  · simpa only [f, Q, map_sub, map_mul, map_add, map_pow, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_C_C, bivPolyEval_bivFibonacci,
      bivPolyEval_bivLucas, mul_assoc, Y, T] using hgen
  · have hthm := theorem6_part1
      (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ)) (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) hn
    rw [hsum, hdiff, symmS_natCast_sub_two_eq _ _ hF] at hthm
    simp only [f, Q, map_sub, map_mul, map_add, map_pow, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_C_C, bivPolyEval_bivFibonacci,
      bivPolyEval_bivLucas, Y, T]
    rw [← hthm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hL k]
    ring

/-- Field form of `section3_case1_corollary4_part1`, valid for all $n \in \mathbb{N}$. -/
theorem section3_case1_corollary4_part1_field {K : Type*} [Field K] [CharZero K] (y t : K)
    (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : K) * (y ^ 2 + 4 * t) ^ ((n - k) / 2) *
          (2 ^ k * bivLucas y t k - 2 * y ^ k) *
          algebraMap ℚ K (_root_.bernoulli (n - k)) =
      (n : K) * (2 : K) ^ ((n : ℤ) - 2) * (y ^ 2 + 4 * t) * bivFibonacci y t (n - 1) := by
  rcases lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    simp [Finset.filter_singleton, Nat.ModEq.rfl]
  · simpa using section3_case1_corollary4_part1 y t le_rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h := section3_case1_corollary4_part1 y t (by omega : 1 ≤ m + 2)
    have hexp : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by omega
    rw [hexp, zpow_natCast]
    simpa [show m + 2 - 2 = m by omega] using h

/-- Real specialization of `section3_case1_corollary4_part1_field` for $y^2 + 4t \ge 0$. -/
theorem section3_case1_corollary4_part1_real {y t : ℝ} (hnonneg : 0 ≤ y ^ 2 + 4 * t) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4 * t) ^ (n - k) *
          (2 ^ k * bivLucas y t k - 2 * y ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      (n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 2) * (y ^ 2 + 4 * t) * bivFibonacci y t (n - 1) := by
  have h := section3_case1_corollary4_part1_field y t n
  simp_rw [mul_assoc ((n.choose _ : ℝ) * _)] at h ⊢
  rw [← sum_filter_parity_sq_eq (Real.sq_sqrt hnonneg) n]
  exact h

/-- Complex specialization of `section3_case1_corollary4_part1_field`. -/
theorem section3_case1_corollary4_part1_complex (y t : ℂ) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℂ) * Complex.sqrt (y ^ 2 + 4 * t) ^ (n - k) *
          (2 ^ k * bivLucas y t k - 2 * y ^ k) *
          algebraMap ℚ ℂ (_root_.bernoulli (n - k)) =
      (n : ℂ) * (2 : ℂ) ^ ((n : ℤ) - 2) * (y ^ 2 + 4 * t) * bivFibonacci y t (n - 1) := by
  have h := section3_case1_corollary4_part1_field y t n
  simp_rw [mul_assoc ((n.choose _ : ℂ) * _)] at h ⊢
  rw [← sum_filter_parity_sq_eq (Complex.sq_sqrt (y ^ 2 + 4 * t)) n]
  exact h

/-- Parity-filtered binomial convolution of $(1 - 2^{n-k})(2^k L_k(y, t) + 2 y^k)$ with classical
Bernoulli numbers for $n \ge 1$ over a commutative $\mathbb{Q}$-algebra. -/
theorem section3_case1_corollary4_part2 {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * (y ^ 2 + 4 * t) ^ ((n - k) / 2) * (1 - 2 ^ (n - k)) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          algebraMap ℚ R (_root_.bernoulli (n - k)) =
      -(n : R) * 2 ^ (n - 2) * (y ^ 2 + 4 * t) * bivFibonacci y t (n - 1) := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let f : ℕ → Polynomial (Polynomial ℚ) := fun k ↦
    (1 - 2 ^ (n - k)) * (2 ^ k * bivLucas Y T k + 2 * Y ^ k) *
      Polynomial.C (Polynomial.C (_root_.bernoulli (n - k)))
  let Q : Polynomial (Polynomial ℚ) :=
    -Polynomial.C (Polynomial.C (n : ℚ)) * 2 ^ (n - 2) * (Y ^ 2 + 4 * T) *
      bivFibonacci Y T (n - 1)
  have hgen := bivPolyEval_parity_sum_eq_of_roots n f Q (fun y' t' δ _ hsum hdiff hF hL ↦ ?_) y t
  · simpa only [f, Q, map_neg, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat,
      map_natCast, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_C_C, bivPolyEval_bivFibonacci,
      bivPolyEval_bivLucas, mul_assoc, Y, T] using hgen
  · have hthm := theorem6_part2
      (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ)) (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) hn
    rw [hsum, hdiff, symmS_natCast_sub_two_eq _ _ hF] at hthm
    simp only [f, Q, map_neg, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat,
      map_natCast, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_C_C, bivPolyEval_bivFibonacci,
      bivPolyEval_bivLucas, Y, T]
    rw [← hthm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hL k]
    ring

/-- Field form of `section3_case1_corollary4_part2`, valid for all $n \in \mathbb{N}$. -/
theorem section3_case1_corollary4_part2_field {K : Type*} [Field K] [CharZero K] (y t : K)
    (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : K) * (y ^ 2 + 4 * t) ^ ((n - k) / 2) * (1 - 2 ^ (n - k)) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          algebraMap ℚ K (_root_.bernoulli (n - k)) =
      -(n : K) * (2 : K) ^ ((n : ℤ) - 2) * (y ^ 2 + 4 * t) * bivFibonacci y t (n - 1) := by
  rcases lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    simp [Finset.filter_singleton, Nat.ModEq.rfl]
  · simpa using section3_case1_corollary4_part2 y t le_rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h := section3_case1_corollary4_part2 y t (by omega : 1 ≤ m + 2)
    have hexp : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by omega
    rw [hexp, zpow_natCast]
    simpa [show m + 2 - 2 = m by omega] using h

/-- Real specialization of `section3_case1_corollary4_part2_field` for $y^2 + 4t \ge 0$. -/
theorem section3_case1_corollary4_part2_real {y t : ℝ} (hnonneg : 0 ≤ y ^ 2 + 4 * t) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4 * t) ^ (n - k) * (1 - 2 ^ (n - k)) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      -(n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 2) * (y ^ 2 + 4 * t) * bivFibonacci y t (n - 1) := by
  have h := section3_case1_corollary4_part2_field y t n
  simp_rw [mul_assoc ((n.choose _ : ℝ) * _)] at h ⊢
  rw [← sum_filter_parity_sq_eq (Real.sq_sqrt hnonneg) n]
  exact h

/-- Complex specialization of `section3_case1_corollary4_part2_field`. -/
theorem section3_case1_corollary4_part2_complex (y t : ℂ) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℂ) * Complex.sqrt (y ^ 2 + 4 * t) ^ (n - k) * (1 - 2 ^ (n - k)) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          algebraMap ℚ ℂ (_root_.bernoulli (n - k)) =
      -(n : ℂ) * (2 : ℂ) ^ ((n : ℤ) - 2) * (y ^ 2 + 4 * t) * bivFibonacci y t (n - 1) := by
  have h := section3_case1_corollary4_part2_field y t n
  simp_rw [mul_assoc ((n.choose _ : ℂ) * _)] at h ⊢
  rw [← sum_filter_parity_sq_eq (Complex.sq_sqrt (y ^ 2 + 4 * t)) n]
  exact h

/-- Parity-filtered weighted binomial convolution of $(n - k - 1)(2^k L_k(y, t) - 2 y^k)$ with
classical Bernoulli numbers over a commutative $\mathbb{Q}$-algebra. -/
theorem section3_case1_corollary5_part1 {R : Type*} [CommRing R] [Algebra ℚ R]
    (y t : R) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * (y ^ 2 + 4 * t) ^ ((n - k) / 2) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * bivLucas y t k - 2 * y ^ k) *
          algebraMap ℚ R (_root_.bernoulli (n - k)) =
      (n : R) * (1 - (n : R)) * (y ^ 2 + 4 * t) * y ^ (n - 2) := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let f : ℕ → Polynomial (Polynomial ℚ) := fun k ↦
    Polynomial.C (Polynomial.C (((n : ℤ) - k - 1 : ℤ) : ℚ)) *
      (2 ^ k * bivLucas Y T k - 2 * Y ^ k) *
      Polynomial.C (Polynomial.C (_root_.bernoulli (n - k)))
  let Q : Polynomial (Polynomial ℚ) :=
    Polynomial.C (Polynomial.C (n : ℚ)) * (1 - Polynomial.C (Polynomial.C (n : ℚ))) *
      (Y ^ 2 + 4 * T) * Y ^ (n - 2)
  have hgen := bivPolyEval_parity_sum_eq_of_roots n f Q (fun y' t' δ _ hsum hdiff _ hL ↦ ?_) y t
  · simpa only [f, Q, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, map_natCast,
      map_intCast, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_C_C, bivPolyEval_bivLucas,
      mul_assoc, Y, T] using hgen
  · have hthm := theorem7_part1
      (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ)) (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) n
    rw [hsum, hdiff] at hthm
    simp only [f, Q, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, map_natCast,
      map_intCast, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_C_C, bivPolyEval_bivLucas, Y, T]
    have hfilt :
        (∑ k ∈ range (n + 1),
          (n.choose k : _) *
            (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ) -
              algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) ^ (n - k) *
            ((n : ℤ) - k - 1 : ℤ) *
            (2 ^ k * symmPhi (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ))
              (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) k - 2 * y' ^ k) *
            algebraMap ℚ _ (_root_.bernoulli (n - k))) =
        ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
          (n.choose k : _) *
            (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ) -
              algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) ^ (n - k) *
            ((n : ℤ) - k - 1 : ℤ) *
            (2 ^ k * symmPhi (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ))
              (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) k - 2 * y' ^ k) *
            algebraMap ℚ _ (_root_.bernoulli (n - k)) := by
      symm
      refine Finset.sum_filter_of_ne fun k hk hne ↦ ?_
      by_contra hnot
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hodd : Odd (n - k) := (not_modEq_two_iff_odd_sub hkn).mp hnot
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hodd.pos) with h1 | hgt
      · have hz : ((n : ℤ) - (k : ℤ) - 1 : ℤ) = 0 := by omega
        exact hne (by simp [hz])
      · have hb0 : _root_.bernoulli (n - k) = 0 := _root_.bernoulli_eq_zero_of_odd hodd hgt
        exact hne (by simp [hb0])
    rw [hfilt] at hthm
    rw [← hthm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hL k]
    ring

/-- Real specialization of `section3_case1_corollary5_part1` for $y^2 + 4t \ge 0$. -/
theorem section3_case1_corollary5_part1_real {y t : ℝ} (hnonneg : 0 ≤ y ^ 2 + 4 * t) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4 * t) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * bivLucas y t k - 2 * y ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      (n : ℝ) * (1 - (n : ℝ)) * (y ^ 2 + 4 * t) * y ^ (n - 2) := by
  have h := section3_case1_corollary5_part1 y t n
  simp_rw [mul_assoc ((n.choose _ : ℝ) * _)] at h ⊢
  rw [← sum_filter_parity_sq_eq (Real.sq_sqrt hnonneg) n]
  exact h

/-- Complex specialization of `section3_case1_corollary5_part1`. -/
theorem section3_case1_corollary5_part1_complex (y t : ℂ) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℂ) * Complex.sqrt (y ^ 2 + 4 * t) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * bivLucas y t k - 2 * y ^ k) *
          algebraMap ℚ ℂ (_root_.bernoulli (n - k)) =
      (n : ℂ) * (1 - (n : ℂ)) * (y ^ 2 + 4 * t) * y ^ (n - 2) := by
  have h := section3_case1_corollary5_part1 y t n
  simp_rw [mul_assoc ((n.choose _ : ℂ) * _)] at h ⊢
  rw [← sum_filter_parity_sq_eq (Complex.sq_sqrt (y ^ 2 + 4 * t)) n]
  exact h

/-- Parity-filtered weighted binomial convolution of
$(2^{n-k} - 1)(n - k - 1)(2^k L_k(y, t) + 2 y^k)$ with classical Bernoulli numbers over a
commutative $\mathbb{Q}$-algebra. -/
theorem section3_case1_corollary5_part2 {R : Type*} [CommRing R] [Algebra ℚ R]
    (y t : R) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * (y ^ 2 + 4 * t) ^ ((n - k) / 2) * (2 ^ (n - k) - 1) *
          ((n : ℤ) - k - 1 : ℤ) * (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          algebraMap ℚ R (_root_.bernoulli (n - k)) =
      -(n : R) * (1 - (n : R)) * (y ^ 2 + 4 * t) * y ^ (n - 2) := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let f : ℕ → Polynomial (Polynomial ℚ) := fun k ↦
    (2 ^ (n - k) - 1) * Polynomial.C (Polynomial.C (((n : ℤ) - k - 1 : ℤ) : ℚ)) *
      (2 ^ k * bivLucas Y T k + 2 * Y ^ k) *
      Polynomial.C (Polynomial.C (_root_.bernoulli (n - k)))
  let Q : Polynomial (Polynomial ℚ) :=
    -Polynomial.C (Polynomial.C (n : ℚ)) * (1 - Polynomial.C (Polynomial.C (n : ℚ))) *
      (Y ^ 2 + 4 * T) * Y ^ (n - 2)
  have hgen := bivPolyEval_parity_sum_eq_of_roots n f Q (fun y' t' δ _ hsum hdiff _ hL ↦ ?_) y t
  · simpa only [f, Q, map_neg, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat,
      map_natCast, map_intCast, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_C_C,
      bivPolyEval_bivLucas, mul_assoc, Y, T] using hgen
  · have hthm := congr_arg Neg.neg (theorem7_part2
      (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ)) (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) n)
    rw [hsum, hdiff, ← Finset.sum_neg_distrib] at hthm
    simp only [f, Q, map_neg, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat,
      map_natCast, map_intCast, bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_C_C,
      bivPolyEval_bivLucas, Y, T]
    have hfilt :
        (∑ k ∈ range (n + 1),
          -((n.choose k : _) *
            (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ) -
              algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) ^ (n - k) *
            (1 - 2 ^ (n - k)) * ((n : ℤ) - k - 1 : ℤ) *
            (2 ^ k * symmPhi (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ))
              (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) k + 2 * y' ^ k) *
            algebraMap ℚ _ (_root_.bernoulli (n - k)))) =
        ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
          -((n.choose k : _) *
            (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ) -
              algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) ^ (n - k) *
            (1 - 2 ^ (n - k)) * ((n : ℤ) - k - 1 : ℤ) *
            (2 ^ k * symmPhi (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ))
              (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) k + 2 * y' ^ k) *
            algebraMap ℚ _ (_root_.bernoulli (n - k))) := by
      symm
      refine Finset.sum_filter_of_ne fun k hk hne ↦ ?_
      by_contra hnot
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hodd : Odd (n - k) := (not_modEq_two_iff_odd_sub hkn).mp hnot
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hodd.pos) with h1 | hgt
      · have hz : ((n : ℤ) - (k : ℤ) - 1 : ℤ) = 0 := by omega
        exact hne (by simp [hz])
      · have hb0 : _root_.bernoulli (n - k) = 0 := _root_.bernoulli_eq_zero_of_odd hodd hgt
        exact hne (by simp [hb0])
    rw [hfilt] at hthm
    convert hthm using 1
    · refine sum_congr rfl fun k _ ↦ ?_
      rw [hL k]
      ring
    · ring

/-- Real specialization of `section3_case1_corollary5_part2` for $y^2 + 4t \ge 0$. -/
theorem section3_case1_corollary5_part2_real {y t : ℝ} (hnonneg : 0 ≤ y ^ 2 + 4 * t) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4 * t) ^ (n - k) * (2 ^ (n - k) - 1) *
          ((n : ℤ) - k - 1 : ℤ) * (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      -(n : ℝ) * (1 - (n : ℝ)) * (y ^ 2 + 4 * t) * y ^ (n - 2) := by
  have h := section3_case1_corollary5_part2 y t n
  simp_rw [mul_assoc ((n.choose _ : ℝ) * _)] at h ⊢
  rw [← sum_filter_parity_sq_eq (Real.sq_sqrt hnonneg) n]
  exact h

/-- Complex specialization of `section3_case1_corollary5_part2`. -/
theorem section3_case1_corollary5_part2_complex (y t : ℂ) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℂ) * Complex.sqrt (y ^ 2 + 4 * t) ^ (n - k) * (2 ^ (n - k) - 1) *
          ((n : ℤ) - k - 1 : ℤ) * (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          algebraMap ℚ ℂ (_root_.bernoulli (n - k)) =
      -(n : ℂ) * (1 - (n : ℂ)) * (y ^ 2 + 4 * t) * y ^ (n - 2) := by
  have h := section3_case1_corollary5_part2 y t n
  simp_rw [mul_assoc ((n.choose _ : ℂ) * _)] at h ⊢
  rw [← sum_filter_parity_sq_eq (Complex.sq_sqrt (y ^ 2 + 4 * t)) n]
  exact h

/-- Division-free parity-filtered binomial convolution of $2^k L_k(y, t) - 2 y^k$ with divided
Bernoulli numbers $B_{m+2-k} / (m + 2 - k)$ over a commutative $\mathbb{Q}$-algebra. -/
theorem section3_case1_corollary6_part1_divFree {R : Type*} [CommRing R] [Algebra ℚ R]
    (y t : R) (m : ℕ) :
    (y ^ 2 + 4 * t) * ((m : R) + 2) * ((m : R) + 1) *
        ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
          (m.choose k : R) * (y ^ 2 + 4 * t) ^ ((m - k) / 2) *
            algebraMap ℚ R (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
            (2 ^ k * bivLucas y t k - 2 * y ^ k) =
      2 ^ (m + 2) * bivLucas y t (m + 2) - 2 * y ^ (m + 2) -
        ((m : R) + 2) * ((m : R) + 1) * (y ^ 2 + 4 * t) * y ^ m := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let c : Polynomial (Polynomial ℚ) :=
    (Y ^ 2 + 4 * T) * (Polynomial.C (Polynomial.C (m : ℚ)) + 2) *
      (Polynomial.C (Polynomial.C (m : ℚ)) + 1)
  let f : ℕ → Polynomial (Polynomial ℚ) := fun k ↦
    c * Polynomial.C (Polynomial.C (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ))) *
      (2 ^ k * bivLucas Y T k - 2 * Y ^ k)
  let Q : Polynomial (Polynomial ℚ) :=
    2 ^ (m + 2) * bivLucas Y T (m + 2) - 2 * Y ^ (m + 2) - c * Y ^ m
  have hgen := bivPolyEval_parity_sum_eq_of_roots m f Q (fun y' t' δ _ hsum hdiff _ hL ↦ ?_) y t
  · simp only [f, Q, c, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_C_C, bivPolyEval_bivLucas, Y, T] at hgen
    rw [Finset.mul_sum]
    convert hgen using 1
    · refine sum_congr rfl fun k _ ↦ ?_
      ring
    · ring
  · have hthm := theorem8_part1_divFree
      (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ)) (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) m
    rw [hsum, hdiff, hL (m + 2)] at hthm
    simp only [f, Q, c, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_C_C, bivPolyEval_bivLucas, Y, T]
    have hsum_eq :
        (∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
          (m.choose k : _) *
            (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ) -
              algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) ^ (m - k) *
            ((y' ^ 2 + 4 * t') * ((m : _) + 2) * ((m : _) + 1) *
              algebraMap ℚ _ (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
              (2 ^ k * bivLucas y' t' k - 2 * y' ^ k))) =
        (y' ^ 2 + 4 * t') * ((m : _) + 2) * ((m : _) + 1) *
          ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
            (m.choose k : _) *
              (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ) -
                algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) ^ (m - k) *
              algebraMap ℚ _ (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
              (2 ^ k * symmPhi (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ))
                (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) k - 2 * y' ^ k) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [hL k]
      ring
    rw [hsum_eq, hthm]
    ring

/-- Parity-filtered binomial convolution of $2^k L_k(y, t) - 2 y^k$ with divided Bernoulli
numbers $B_{m+2-k} / (m + 2 - k)$ for $y^2 + 4t \neq 0$ over a characteristic-zero field. -/
theorem section3_case1_corollary6_part1 {K : Type*} [Field K] [CharZero K] {y t : K}
    (hd : y ^ 2 + 4 * t ≠ 0) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : K) * (y ^ 2 + 4 * t) ^ ((m - k) / 2) *
          algebraMap ℚ K (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * bivLucas y t k - 2 * y ^ k) =
      (2 ^ (m + 2) * bivLucas y t (m + 2) - 2 * y ^ (m + 2)) /
        ((y ^ 2 + 4 * t) * ((m : K) + 2) * ((m : K) + 1)) - y ^ m := by
  have hm2 : ((m : K) + 2) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  have hm1 : ((m : K) + 1) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
  have hden : (y ^ 2 + 4 * t) * ((m : K) + 2) * ((m : K) + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hd hm2) hm1
  have hdf := section3_case1_corollary6_part1_divFree y t m
  rw [eq_sub_iff_add_eq, eq_div_iff hden]
  linear_combination hdf

/-- Real specialization of `section3_case1_corollary6_part1` for $y^2 + 4t > 0$. -/
theorem section3_case1_corollary6_part1_real {y t : ℝ} (hpos : 0 < y ^ 2 + 4 * t) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : ℝ) * √(y ^ 2 + 4 * t) ^ (m - k) *
          algebraMap ℚ ℝ (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * bivLucas y t k - 2 * y ^ k) =
      (2 ^ (m + 2) * bivLucas y t (m + 2) - 2 * y ^ (m + 2)) /
        ((y ^ 2 + 4 * t) * ((m : ℝ) + 2) * ((m : ℝ) + 1)) - y ^ m := by
  have h := section3_case1_corollary6_part1 hpos.ne' m
  simp_rw [mul_assoc ((m.choose _ : ℝ) * _)] at h ⊢
  rw [← sum_filter_parity_sq_eq (Real.sq_sqrt hpos.le) m]
  exact h

/-- Complex specialization of `section3_case1_corollary6_part1` for $y^2 + 4t \neq 0$. -/
theorem section3_case1_corollary6_part1_complex {y t : ℂ} (hne : y ^ 2 + 4 * t ≠ 0) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : ℂ) * Complex.sqrt (y ^ 2 + 4 * t) ^ (m - k) *
          algebraMap ℚ ℂ (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * bivLucas y t k - 2 * y ^ k) =
      (2 ^ (m + 2) * bivLucas y t (m + 2) - 2 * y ^ (m + 2)) /
        ((y ^ 2 + 4 * t) * ((m : ℂ) + 2) * ((m : ℂ) + 1)) - y ^ m := by
  have h := section3_case1_corollary6_part1 hne m
  simp_rw [mul_assoc ((m.choose _ : ℂ) * _)] at h ⊢
  rw [← sum_filter_parity_sq_eq (Complex.sq_sqrt (y ^ 2 + 4 * t)) m]
  exact h

/-- Parity-filtered binomial convolution of $2^k L_k(y, t) + 2 y^k$ with
$(2^{m-k+2} - 1) B_{m+2-k} / (m + 2 - k)$ over a commutative $\mathbb{Q}$-algebra. -/
theorem section3_case1_corollary6_part2 {R : Type*} [CommRing R] [Algebra ℚ R]
    (y t : R) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : R) * (y ^ 2 + 4 * t) ^ ((m - k) / 2) * (2 ^ (m - k + 2) - 1) *
          algebraMap ℚ R (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) =
      y ^ m := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let f : ℕ → Polynomial (Polynomial ℚ) := fun k ↦
    (2 ^ (m - k + 2) - 1) *
      Polynomial.C (Polynomial.C (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ))) *
      (2 ^ k * bivLucas Y T k + 2 * Y ^ k)
  let Q : Polynomial (Polynomial ℚ) := Y ^ m
  have hgen := bivPolyEval_parity_sum_eq_of_roots m f Q (fun y' t' δ _ hsum _ _ hL ↦ ?_) y t
  · simpa only [f, Q, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_C_C, bivPolyEval_bivLucas,
      mul_assoc, Y, T] using hgen
  · have hthm := theorem8_part2
      (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ)) (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) m
    rw [hsum] at hthm
    simp only [f, Q, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_C_C, bivPolyEval_bivLucas, Y, T]
    rw [← hthm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hL k]
    ring

/-- Real specialization of `section3_case1_corollary6_part2` for $y^2 + 4t \ge 0$. -/
theorem section3_case1_corollary6_part2_real {y t : ℝ} (hnonneg : 0 ≤ y ^ 2 + 4 * t) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : ℝ) * √(y ^ 2 + 4 * t) ^ (m - k) * (2 ^ (m - k + 2) - 1) *
          algebraMap ℚ ℝ (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) =
      y ^ m := by
  have h := section3_case1_corollary6_part2 y t m
  simp_rw [mul_assoc ((m.choose _ : ℝ) * _)] at h ⊢
  rw [← sum_filter_parity_sq_eq (Real.sq_sqrt hnonneg) m]
  exact h

/-- Complex specialization of `section3_case1_corollary6_part2`. -/
theorem section3_case1_corollary6_part2_complex (y t : ℂ) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : ℂ) * Complex.sqrt (y ^ 2 + 4 * t) ^ (m - k) * (2 ^ (m - k + 2) - 1) *
          algebraMap ℚ ℂ (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) =
      y ^ m := by
  have h := section3_case1_corollary6_part2 y t m
  simp_rw [mul_assoc ((m.choose _ : ℂ) * _)] at h ⊢
  rw [← sum_filter_parity_sq_eq (Complex.sq_sqrt (y ^ 2 + 4 * t)) m]
  exact h

end BernoulliCorollaries

/-! ### Section 3.2, Case 1: Euler Convolution (Corollary 7) -/

section EulerCorollaries

/-- Division-free parity-filtered binomial convolution of $2^k L_k(y, t) + 2 y^k$ with classical
Euler numbers whenever $\delta^2 = y^2 + 4t$ in a commutative $\mathbb{Q}$-algebra. -/
theorem section3_case1_corollary7_commRing {R : Type*} [CommRing R] [Algebra ℚ R]
    {y t δ : R} (hδ : δ ^ 2 = y ^ 2 + 4 * t) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * δ ^ (n - k) * 2 ^ k *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          algebraMap ℚ R (eulerNumber (n - k)) =
      2 * ((2 * y + δ) ^ n + (2 * y - δ) ^ n) := by
  let x₁ := algebraMap ℚ R (1 / 2 : ℚ) * (y + δ)
  let x₂ := algebraMap ℚ R (1 / 2 : ℚ) * (y - δ)
  have hhalf : algebraMap ℚ R (1 / 2 : ℚ) * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  have hsum : x₁ + x₂ = y := by
    dsimp only [x₁, x₂]
    calc
      algebraMap ℚ R (1 / 2 : ℚ) * (y + δ) + algebraMap ℚ R (1 / 2 : ℚ) * (y - δ)
          = (algebraMap ℚ R (1 / 2 : ℚ) * 2) * y := by ring
      _ = y := by rw [hhalf, one_mul]
  have hsub : x₁ - x₂ = δ := half_add_sub_half_sub y δ
  have h31 : 3 * x₁ + x₂ = 2 * y + δ := by
    dsimp only [x₁, x₂]
    calc
      3 * (algebraMap ℚ R (1 / 2 : ℚ) * (y + δ)) + algebraMap ℚ R (1 / 2 : ℚ) * (y - δ)
          = (algebraMap ℚ R (1 / 2 : ℚ) * 2) * (2 * y + δ) := by ring
      _ = 2 * y + δ := by rw [hhalf, one_mul]
  have h13 : x₁ + 3 * x₂ = 2 * y - δ := by
    dsimp only [x₁, x₂]
    calc
      algebraMap ℚ R (1 / 2 : ℚ) * (y + δ) + 3 * (algebraMap ℚ R (1 / 2 : ℚ) * (y - δ))
          = (algebraMap ℚ R (1 / 2 : ℚ) * 2) * (2 * y - δ) := by ring
      _ = 2 * y - δ := by rw [hhalf, one_mul]
  have hthm := theorem9_commRing x₁ x₂ n
  rw [hsub, hsum, h31, h13] at hthm
  rw [← hthm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [(symmS_symmPhi_eq_bivFibonacci_bivLucas hδ k).2]

/-- Parity-filtered binomial convolution of $2^k L_k(y, t) + 2 y^k$ with classical Euler numbers
whenever $\delta^2 = y^2 + 4t$ over a characteristic-zero field. -/
theorem section3_case1_corollary7_of_sq {K : Type*} [Field K] [CharZero K]
    {y t δ : K} (hδ : δ ^ 2 = y ^ 2 + 4 * t) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : K) * (δ / 2) ^ (n - k) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          algebraMap ℚ K (eulerNumber (n - k)) =
      (2 : K) ^ (1 - (n : ℤ)) * ((2 * y + δ) ^ n + (2 * y - δ) ^ n) := by
  have h7 := congr_arg ((2 : K) ^ (-(n : ℤ)) * ·) (section3_case1_corollary7_commRing hδ n)
  rw [Finset.mul_sum] at h7
  have hlhs :
      (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (2 : K) ^ (-(n : ℤ)) *
          ((n.choose k : K) * δ ^ (n - k) * 2 ^ k *
            (2 ^ k * bivLucas y t k + 2 * y ^ k) *
            algebraMap ℚ K (eulerNumber (n - k)))) =
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : K) * (δ / 2) ^ (n - k) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          algebraMap ℚ K (eulerNumber (n - k)) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
    have h2pow : (2 : K) ^ (-(n : ℤ)) * (2 : K) ^ k = (2⁻¹ : K) ^ (n - k) := by
      rw [← zpow_natCast (2 : K) k, ← zpow_add₀ (two_ne_zero (α := K)),
        show -(n : ℤ) + (k : ℤ) = -((n - k : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]
    rw [div_eq_mul_inv, mul_pow, ← h2pow]
    ring
  have hrhs :
      (2 : K) ^ (-(n : ℤ)) * (2 * ((2 * y + δ) ^ n + (2 * y - δ) ^ n)) =
        (2 : K) ^ (1 - (n : ℤ)) * ((2 * y + δ) ^ n + (2 * y - δ) ^ n) := by
    have h2 : (2 : K) ^ (-(n : ℤ)) * (2 : K) = (2 : K) ^ (1 - (n : ℤ)) := by
      conv_lhs => rhs; rw [← zpow_one (2 : K)]
      rw [← zpow_add₀ (two_ne_zero (α := K)), add_comm]
      rfl
    rw [← mul_assoc, h2]
  rwa [hlhs, hrhs] at h7

/-- Real specialization of `section3_case1_corollary7_of_sq` for $y^2 + 4t \ge 0$. -/
theorem section3_case1_corollary7_real {y t : ℝ} (hnonneg : 0 ≤ y ^ 2 + 4 * t) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (√(y ^ 2 + 4 * t) / 2) ^ (n - k) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          algebraMap ℚ ℝ (eulerNumber (n - k)) =
      (2 : ℝ) ^ (1 - (n : ℤ)) *
        ((2 * y + √(y ^ 2 + 4 * t)) ^ n + (2 * y - √(y ^ 2 + 4 * t)) ^ n) :=
  section3_case1_corollary7_of_sq (Real.sq_sqrt hnonneg) n

/-- Complex specialization of `section3_case1_corollary7_of_sq`. -/
theorem section3_case1_corollary7_complex (y t : ℂ) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℂ) * (Complex.sqrt (y ^ 2 + 4 * t) / 2) ^ (n - k) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          algebraMap ℚ ℂ (eulerNumber (n - k)) =
      (2 : ℂ) ^ (1 - (n : ℤ)) *
        ((2 * y + Complex.sqrt (y ^ 2 + 4 * t)) ^ n +
          (2 * y - Complex.sqrt (y ^ 2 + 4 * t)) ^ n) :=
  section3_case1_corollary7_of_sq (Complex.sq_sqrt (y ^ 2 + 4 * t)) n

end EulerCorollaries

/-! ### Section 3.2, Case 1: Specializations at $t = 1$ and $y = t = 1$ -/

section Specializations

/-- Real specialization at $t = 1$ of the Genocchi, Bernoulli, and Euler number convolutions to
univariate Fibonacci polynomials `Polynomial.fibonacciPoly` and univariate Lucas polynomials
`Polynomial.lucasPoly`. -/
theorem section3_case1_fibLucasPoly_real (y : ℝ) (n : ℕ) :
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) + 2 * y ^ k) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      -(n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 1) * (y ^ 2 + 4) *
        Polynomial.eval y (Polynomial.fibonacciPoly ℝ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) + 2 * y ^ k) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      2 * (n : ℝ) * (1 - (n : ℝ)) * (y ^ 2 + 4) * y ^ (n - 2)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) *
          algebraMap ℚ ℝ (genocchiNumber (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) + 2 * y ^ k) =
      -2 * y ^ n) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) - 2 * y ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      (n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 2) * (y ^ 2 + 4) *
        Polynomial.eval y (Polynomial.fibonacciPoly ℝ (n - 1))) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) * (1 - 2 ^ (n - k)) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) + 2 * y ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      -(n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 2) * (y ^ 2 + 4) *
        Polynomial.eval y (Polynomial.fibonacciPoly ℝ (n - 1))) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) - 2 * y ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      (n : ℝ) * (1 - (n : ℝ)) * (y ^ 2 + 4) * y ^ (n - 2)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) * (2 ^ (n - k) - 1) *
          ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) + 2 * y ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      -(n : ℝ) * (1 - (n : ℝ)) * (y ^ 2 + 4) * y ^ (n - 2)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) - 2 * y ^ k) =
      (2 ^ (n + 2) * Polynomial.eval y (Polynomial.lucasPoly ℝ (n + 2)) - 2 * y ^ (n + 2)) /
        ((y ^ 2 + 4) * ((n : ℝ) + 2) * ((n : ℝ) + 1)) - y ^ n) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) * (2 ^ (n - k + 2) - 1) *
          algebraMap ℚ ℝ (_root_.bernoulli (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) + 2 * y ^ k) =
      y ^ n) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (√(y ^ 2 + 4) / 2) ^ (n - k) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) + 2 * y ^ k) *
          algebraMap ℚ ℝ (eulerNumber (n - k)) =
      (2 : ℝ) ^ (1 - (n : ℤ)) *
        ((2 * y + √(y ^ 2 + 4)) ^ n + (2 * y - √(y ^ 2 + 4)) ^ n)) := by
  have hpos : (0 : ℝ) < y ^ 2 + 4 * 1 := by positivity
  have h1 := section3_case1_corollary1_real hpos.le n
  have h2 := section3_case1_corollary2_real hpos.le n
  have h3 := section3_case1_corollary3_real hpos.le n
  have h4a := section3_case1_corollary4_part1_real hpos.le n
  have h4b := section3_case1_corollary4_part2_real hpos.le n
  have h5a := section3_case1_corollary5_part1_real hpos.le n
  have h5b := section3_case1_corollary5_part2_real hpos.le n
  have h6a := section3_case1_corollary6_part1_real hpos n
  have h6b := section3_case1_corollary6_part2_real hpos.le n
  have h7 := section3_case1_corollary7_real hpos.le n
  simp only [mul_one, bivFibonacci_one_right, bivLucas_one_right]
    at h1 h2 h3 h4a h4b h5a h5b h6a h6b h7
  exact ⟨h1, h2, h3, h4a, h4b, h5a, h5b, h6a, h6b, h7⟩

/-- Real specialization at $y = t = 1$ ($\delta = \sqrt{5}$) of the Genocchi, Bernoulli, and Euler
number convolutions to classical Fibonacci numbers `Nat.fib` and classical Lucas numbers
`Nat.lucas`. -/
theorem section3_case1_fibLucasNumber_real (n : ℕ) :
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √5 ^ (n - k) * (2 ^ k * (Nat.lucas k : ℝ) + 2) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      -(n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 1) * 5 * (Nat.fib (n - 1) : ℝ)) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √5 ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * (Nat.lucas k : ℝ) + 2) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      2 * (n : ℝ) * (1 - (n : ℝ)) * 5) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √5 ^ (n - k) *
          algebraMap ℚ ℝ (genocchiNumber (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * (Nat.lucas k : ℝ) + 2) =
      -2) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √5 ^ (n - k) * (2 ^ k * (Nat.lucas k : ℝ) - 2) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      (n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 2) * 5 * (Nat.fib (n - 1) : ℝ)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √5 ^ (n - k) * (1 - 2 ^ (n - k)) *
          (2 ^ k * (Nat.lucas k : ℝ) + 2) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      -(n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 2) * 5 * (Nat.fib (n - 1) : ℝ)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √5 ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * (Nat.lucas k : ℝ) - 2) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      (n : ℝ) * (1 - (n : ℝ)) * 5) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √5 ^ (n - k) * (2 ^ (n - k) - 1) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * (Nat.lucas k : ℝ) + 2) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      -(n : ℝ) * (1 - (n : ℝ)) * 5) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √5 ^ (n - k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * (Nat.lucas k : ℝ) - 2) =
      (2 ^ (n + 2) * (Nat.lucas (n + 2) : ℝ) - 2) / (5 * ((n : ℝ) + 2) * ((n : ℝ) + 1)) - 1) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √5 ^ (n - k) * (2 ^ (n - k + 2) - 1) *
          algebraMap ℚ ℝ (_root_.bernoulli (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * (Nat.lucas k : ℝ) + 2) =
      1) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (√5 / 2) ^ (n - k) * (2 ^ k * (Nat.lucas k : ℝ) + 2) *
          algebraMap ℚ ℝ (eulerNumber (n - k)) =
      (2 : ℝ) ^ (1 - (n : ℤ)) * ((2 + √5) ^ n + (2 - √5) ^ n)) := by
  have hpos : (0 : ℝ) < (1 : ℝ) ^ 2 + 4 * 1 := by norm_num
  have h1 := section3_case1_corollary1_real hpos.le n
  have h2 := section3_case1_corollary2_real hpos.le n
  have h3 := section3_case1_corollary3_real hpos.le n
  have h4a := section3_case1_corollary4_part1_real hpos.le n
  have h4b := section3_case1_corollary4_part2_real hpos.le n
  have h5a := section3_case1_corollary5_part1_real hpos.le n
  have h5b := section3_case1_corollary5_part2_real hpos.le n
  have h6a := section3_case1_corollary6_part1_real hpos n
  have h6b := section3_case1_corollary6_part2_real hpos.le n
  have h7 := section3_case1_corollary7_real hpos.le n
  simp only [one_pow, mul_one, bivFibonacci_one_one, bivLucas_one_one]
    at h1 h2 h3 h4a h4b h5a h5b h6a h6b h7
  have h5 : (1 : ℝ) + 4 = 5 := by norm_num
  rw [h5] at h1 h2 h3 h4a h4b h5a h5b h6a h6b h7
  exact ⟨h1, h2, h3, h4a, h4b, h5a, h5b, h6a, h6b, h7⟩

/-- Combined $t = 1$ (Fibonacci and Lucas polynomials) and $y = t = 1$ (Fibonacci and Lucas
numbers, $\delta = \sqrt{5}$) real specializations of the Genocchi, Bernoulli, and Euler number
convolutions. -/
theorem section3_case1_specializations (y : ℝ) (n : ℕ) :
    ((∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) + 2 * y ^ k) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      -(n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 1) * (y ^ 2 + 4) *
        Polynomial.eval y (Polynomial.fibonacciPoly ℝ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) + 2 * y ^ k) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      2 * (n : ℝ) * (1 - (n : ℝ)) * (y ^ 2 + 4) * y ^ (n - 2)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) *
          algebraMap ℚ ℝ (genocchiNumber (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) + 2 * y ^ k) =
      -2 * y ^ n) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) - 2 * y ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      (n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 2) * (y ^ 2 + 4) *
        Polynomial.eval y (Polynomial.fibonacciPoly ℝ (n - 1))) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) * (1 - 2 ^ (n - k)) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) + 2 * y ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      -(n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 2) * (y ^ 2 + 4) *
        Polynomial.eval y (Polynomial.fibonacciPoly ℝ (n - 1))) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) - 2 * y ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      (n : ℝ) * (1 - (n : ℝ)) * (y ^ 2 + 4) * y ^ (n - 2)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) * (2 ^ (n - k) - 1) *
          ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) + 2 * y ^ k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      -(n : ℝ) * (1 - (n : ℝ)) * (y ^ 2 + 4) * y ^ (n - 2)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) - 2 * y ^ k) =
      (2 ^ (n + 2) * Polynomial.eval y (Polynomial.lucasPoly ℝ (n + 2)) - 2 * y ^ (n + 2)) /
        ((y ^ 2 + 4) * ((n : ℝ) + 2) * ((n : ℝ) + 1)) - y ^ n) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) * (2 ^ (n - k + 2) - 1) *
          algebraMap ℚ ℝ (_root_.bernoulli (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) + 2 * y ^ k) =
      y ^ n) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (√(y ^ 2 + 4) / 2) ^ (n - k) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) + 2 * y ^ k) *
          algebraMap ℚ ℝ (eulerNumber (n - k)) =
      (2 : ℝ) ^ (1 - (n : ℤ)) *
        ((2 * y + √(y ^ 2 + 4)) ^ n + (2 * y - √(y ^ 2 + 4)) ^ n))) ∧
    ((∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √5 ^ (n - k) * (2 ^ k * (Nat.lucas k : ℝ) + 2) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      -(n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 1) * 5 * (Nat.fib (n - 1) : ℝ)) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √5 ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * (Nat.lucas k : ℝ) + 2) *
          algebraMap ℚ ℝ (genocchiNumber (n - k)) =
      2 * (n : ℝ) * (1 - (n : ℝ)) * 5) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √5 ^ (n - k) *
          algebraMap ℚ ℝ (genocchiNumber (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * (Nat.lucas k : ℝ) + 2) =
      -2) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √5 ^ (n - k) * (2 ^ k * (Nat.lucas k : ℝ) - 2) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      (n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 2) * 5 * (Nat.fib (n - 1) : ℝ)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √5 ^ (n - k) * (1 - 2 ^ (n - k)) *
          (2 ^ k * (Nat.lucas k : ℝ) + 2) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      -(n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 2) * 5 * (Nat.fib (n - 1) : ℝ)) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √5 ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * (Nat.lucas k : ℝ) - 2) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      (n : ℝ) * (1 - (n : ℝ)) * 5) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √5 ^ (n - k) * (2 ^ (n - k) - 1) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * (Nat.lucas k : ℝ) + 2) *
          algebraMap ℚ ℝ (_root_.bernoulli (n - k)) =
      -(n : ℝ) * (1 - (n : ℝ)) * 5) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √5 ^ (n - k) *
          algebraMap ℚ ℝ (_root_.bernoulli (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * (Nat.lucas k : ℝ) - 2) =
      (2 ^ (n + 2) * (Nat.lucas (n + 2) : ℝ) - 2) / (5 * ((n : ℝ) + 2) * ((n : ℝ) + 1)) - 1) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * √5 ^ (n - k) * (2 ^ (n - k + 2) - 1) *
          algebraMap ℚ ℝ (_root_.bernoulli (n + 2 - k) / ((n + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * (Nat.lucas k : ℝ) + 2) =
      1) ∧
    (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : ℝ) * (√5 / 2) ^ (n - k) * (2 ^ k * (Nat.lucas k : ℝ) + 2) *
          algebraMap ℚ ℝ (eulerNumber (n - k)) =
      (2 : ℝ) ^ (1 - (n : ℤ)) * ((2 + √5) ^ n + (2 - √5) ^ n))) :=
  ⟨section3_case1_fibLucasPoly_real y n, section3_case1_fibLucasNumber_real n⟩

end Specializations

end Papers.arxiv_2504_20219

end
