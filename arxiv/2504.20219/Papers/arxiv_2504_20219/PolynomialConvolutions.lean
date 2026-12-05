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

public import Papers.arxiv_2504_20219.SymmetricConvolutions
public import TauCeti.Analysis.Complex.Sqrt

/-!
# Genocchi, Bernoulli, and Euler Polynomial Convolutions (`arXiv:2504.20219v1`)

This module formalizes Section 4 of Bouzeraib, Boussayoud, and Boulaaras, *"The new combinatorial
identities of symmetric functions"* (`arXiv:2504.20219v1`).

## Main declarations

* `Papers.arxiv_2504_20219.theorem10`, `Papers.arxiv_2504_20219.theorem11_divFree`,
  `Papers.arxiv_2504_20219.theorem11`, `Papers.arxiv_2504_20219.theorem12`: binomial
  convolutions combining `symmPhi` and power sums with Genocchi polynomials `Polynomial.genocchi`,
  Bernoulli polynomials `Polynomial.bernoulli`, and Euler polynomials `Polynomial.euler`.
* `Papers.arxiv_2504_20219.section4_case1_corollary1_of_sq`,
  `Papers.arxiv_2504_20219.section4_case1_corollary1_div_of_sq`,
  `Papers.arxiv_2504_20219.section4_case1_corollary2_divFree_of_sq`,
  `Papers.arxiv_2504_20219.section4_case1_corollary2_of_sq`,
  `Papers.arxiv_2504_20219.section4_case1_corollary3_of_sq` (plus `_real`, `_complex`, and
  $t = 1$ / $y = t = 1$ specializations): specializations to bivariate Lucas sequences `bivLucas`,
  univariate Lucas polynomials `Polynomial.lucasPoly`, and classical Lucas numbers `Nat.lucas`.
* `Papers.arxiv_2504_20219.section4_case2_corollary1_of_sq`,
  `Papers.arxiv_2504_20219.section4_case2_corollary2_divFree_of_sq`,
  `Papers.arxiv_2504_20219.section4_case2_corollary2_of_sq`,
  `Papers.arxiv_2504_20219.section4_case2_corollary3_of_sq` (plus `_real`, `_complex`, and
  $t = 1$ / $y = t = 1$ specializations): specializations to bivariate Lucas-balancing sequences
  `bivLucasBalancing`, univariate Lucas-balancing polynomials `lucasBalancingPoly`, and classical
  Lucas-balancing numbers `Nat.lucasBalancingNumber`.

## Source correspondence

- `main.tex`:
  - Section 4.1, Theorem 10: `theorem10`
  - Section 4.1, Theorem 11: `theorem11_divFree`, `theorem11`
  - Section 4.1, Theorem 12: `theorem12`
  - Section 4.2, Case 1, Corollary 1: `section4_case1_corollary1_of_sq`,
    `section4_case1_corollary1_div_of_sq`, `section4_case1_corollary1_real`,
    `section4_case1_corollary1_complex`
  - Section 4.2, Case 1, Corollary 2: `section4_case1_corollary2_divFree_of_sq`,
    `section4_case1_corollary2_of_sq`, `section4_case1_corollary2_real`,
    `section4_case1_corollary2_complex`
  - Section 4.2, Case 1, Corollary 3: `section4_case1_corollary3_of_sq`,
    `section4_case1_corollary3_real`, `section4_case1_corollary3_complex`
  - Section 4.2, Case 1 ($t = 1$ and $y = t = 1$): `section4_case1_lucasPoly_real`,
    `section4_case1_lucasNumber_real`, `section4_case1_specializations`
  - Section 4.2, Case 2, Corollary 1: `section4_case2_corollary1_of_sq`,
    `section4_case2_corollary1_real`, `section4_case2_corollary1_complex`
  - Section 4.2, Case 2, Corollary 2: `section4_case2_corollary2_divFree_of_sq`,
    `section4_case2_corollary2_of_sq`, `section4_case2_corollary2_real`,
    `section4_case2_corollary2_complex`
  - Section 4.2, Case 2, Corollary 3: `section4_case2_corollary3_of_sq`,
    `section4_case2_corollary3_real`, `section4_case2_corollary3_complex`
  - Section 4.2, Case 2 ($t = 1$ and $y = t = 1$): `section4_case2_lucasBalancingPoly_real`,
    `section4_case2_lucasBalancingNumber_real`, `section4_case2_specializations`

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2504_20219/Errata.lean` (item 16) for
explicit counterexamples against the printed discrepancies in Section 4.2:

- **Section 4.2, Case 1, Corollary 1**: the right-hand side in `main.tex` omits the
  factor $\delta = \sqrt{y^2 + 4t}$ coming from $x_1 - x_2$ in Theorem 10 (writing $2n(\dots)$
  instead of $2n\sqrt{y^2 + 4t}(\dots)$ with $\sqrt{y^2 + 4t}^{n-k}$ on the left-hand side). Both
  the repaired division-free form (restoring $\delta$ on the right-hand side) and the divided form
  (with $\delta^{n-k-1}$ on the left-hand side) are proved.
- **Section 4.2, Case 2, Corollary 2**: the summand factor in `main.tex` writes
  $2^{k+1} C_k(y, t) - (6y)^k$ instead of $2^{k+1} C_k(y, t) - 2(6y)^k$.
- **Section 4.2, Case 2, Corollary 3**: the second right-hand side base in `main.tex`
  writes $6y + (x - 2)\sqrt{9y^2 - t}$ instead of $6y + (2x - 2)\sqrt{9y^2 - t}$.
- **Section 4.1, Proof of Theorem 12**: the intermediate generating-function expansion in `main.tex`
  prints an extra factor of $2$ before $(2x_2 + (x_1 - x_2)x)^n$; the theorem statement itself is
  unaffected.
-/

public section

namespace Papers.arxiv_2504_20219

open Finset PaperLib

/-! ### Power-series and division helpers -/

section Helpers

private lemma rescale_rescale_exp {R : Type*} [CommRing R] [Algebra ℚ R] (c x : R) :
    PowerSeries.rescale c (PowerSeries.rescale x (PowerSeries.exp R)) =
      PowerSeries.rescale (c * x) (PowerSeries.exp R) := by
  rw [rescale_exp_eq_egf, rescale_egf, rescale_exp_eq_egf]
  simp_rw [mul_pow]

private lemma rescale_X_eq_C_mul_X {R : Type*} [CommRing R] (c : R) :
    PowerSeries.rescale c (PowerSeries.X : PowerSeries R) = PowerSeries.C c * PowerSeries.X := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul]
  rcases eq_or_ne n 1 with rfl | hn
  · simp
  · simp [PowerSeries.coeff_X, hn]

private lemma C_mul_X_mul_rescale_exp {R : Type*} [CommRing R] [Algebra ℚ R] (c a : R) :
    PowerSeries.C c * PowerSeries.X * PowerSeries.rescale a (PowerSeries.exp R) =
      PowerSeries.egf (fun n ↦ (n : R) * c * a ^ (n - 1)) := by
  ext n
  rw [PowerSeries.coeff_egf]
  cases n with
  | zero =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]
    simp
  | succ m =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Nat.add_sub_cancel]
    have hcast : ((m + 1 : ℕ) : R) = algebraMap ℚ R ((m + 1 : ℕ) : ℚ) := by
      rw [map_natCast]
    have hrat : (1 / ((m + 1).factorial : ℚ)) * ((m + 1 : ℕ) : ℚ) =
        1 / (m.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [show (m.factorial : ℚ) ≠ 0 from mod_cast Nat.factorial_ne_zero m]
    calc
      c * (a ^ m * algebraMap ℚ R (1 / (m.factorial : ℚ)))
          = algebraMap ℚ R (1 / (m.factorial : ℚ)) * (c * a ^ m) := by ring
      _ = algebraMap ℚ R ((1 / ((m + 1).factorial : ℚ)) * ((m + 1 : ℕ) : ℚ)) *
            (c * a ^ m) := by rw [hrat]
      _ = algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) *
            (((m + 1 : ℕ) : R) * c * a ^ m) := by rw [map_mul, ← hcast]; ring

private lemma rescale_exp_add_sub_identities {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) :
    (PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
        (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) + 1) ^ 2 =
      PowerSeries.egf (fun k ↦ 2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k)) ∧
    (PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
        (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) - 1) ^ 2 =
      PowerSeries.egf (fun k ↦ 2 ^ k * symmPhi x₁ x₂ k - 2 * (x₁ + x₂) ^ k)) ∧
    (PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
        (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) + 1) =
      PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) +
        PowerSeries.rescale (2 * x₂) (PowerSeries.exp R)) ∧
    (PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
        (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) - 1) =
      PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) -
        PowerSeries.rescale (2 * x₂) (PowerSeries.exp R)) := by
  have h2d : PowerSeries.rescale x₂ (PowerSeries.exp R) *
      PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) =
      PowerSeries.rescale x₁ (PowerSeries.exp R) := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, add_sub_cancel]
  have h22 : PowerSeries.rescale x₂ (PowerSeries.exp R) *
      PowerSeries.rescale x₂ (PowerSeries.exp R) =
      PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, ← two_mul]
  have h11 : PowerSeries.rescale x₁ (PowerSeries.exp R) *
      PowerSeries.rescale x₁ (PowerSeries.exp R) =
      PowerSeries.rescale (2 * x₁) (PowerSeries.exp R) := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, ← two_mul]
  have h12 : PowerSeries.rescale x₁ (PowerSeries.exp R) *
      PowerSeries.rescale x₂ (PowerSeries.exp R) =
      PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) :=
    PowerSeries.exp_mul_exp_eq_exp_add x₁ x₂
  have hadd1 : PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
      (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) + 1) =
      PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) +
        PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) := by
    rw [mul_add, mul_one, PowerSeries.exp_mul_exp_eq_exp_add,
      show 2 * x₂ + (x₁ - x₂) = x₁ + x₂ by ring]
  have hsub1 : PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
      (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) - 1) =
      PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) -
        PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) := by
    rw [mul_sub, mul_one, PowerSeries.exp_mul_exp_eq_exp_add,
      show 2 * x₂ + (x₁ - x₂) = x₁ + x₂ by ring]
  refine ⟨?_, ?_, hadd1, hsub1⟩
  · have hps : PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
        (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) + 1) ^ 2 =
        PowerSeries.rescale (2 * x₁) (PowerSeries.exp R) +
          PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) +
          2 * PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) := by
      calc
        PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
            (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) + 1) ^ 2
            = (PowerSeries.rescale x₂ (PowerSeries.exp R) *
                PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) +
                PowerSeries.rescale x₂ (PowerSeries.exp R)) *
              (PowerSeries.rescale x₂ (PowerSeries.exp R) *
                PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) +
                PowerSeries.rescale x₂ (PowerSeries.exp R)) := by
              rw [← h22]; ring
        _ = (PowerSeries.rescale x₁ (PowerSeries.exp R) +
              PowerSeries.rescale x₂ (PowerSeries.exp R)) *
            (PowerSeries.rescale x₁ (PowerSeries.exp R) +
              PowerSeries.rescale x₂ (PowerSeries.exp R)) := by rw [h2d]
        _ = PowerSeries.rescale (2 * x₁) (PowerSeries.exp R) +
              PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) +
              2 * PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) := by
              linear_combination h11 + h22 + 2 * h12
    rw [hps, rescale_exp_eq_egf, rescale_exp_eq_egf, rescale_exp_eq_egf]
    ext k
    rw [map_add, map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_egf,
      PowerSeries.coeff_egf, PowerSeries.coeff_egf, PowerSeries.coeff_egf, symmPhi_def]
    ring
  · have hps : PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
        (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) - 1) ^ 2 =
        PowerSeries.rescale (2 * x₁) (PowerSeries.exp R) +
          PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) -
          2 * PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) := by
      calc
        PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
            (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) - 1) ^ 2
            = (PowerSeries.rescale x₂ (PowerSeries.exp R) *
                PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) -
                PowerSeries.rescale x₂ (PowerSeries.exp R)) *
              (PowerSeries.rescale x₂ (PowerSeries.exp R) *
                PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) -
                PowerSeries.rescale x₂ (PowerSeries.exp R)) := by
              rw [← h22]; ring
        _ = (PowerSeries.rescale x₁ (PowerSeries.exp R) -
              PowerSeries.rescale x₂ (PowerSeries.exp R)) *
            (PowerSeries.rescale x₁ (PowerSeries.exp R) -
              PowerSeries.rescale x₂ (PowerSeries.exp R)) := by rw [h2d]
        _ = PowerSeries.rescale (2 * x₁) (PowerSeries.exp R) +
              PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) -
              2 * PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) := by
              linear_combination h11 + h22 - 2 * h12
    rw [hps, rescale_exp_eq_egf, rescale_exp_eq_egf, rescale_exp_eq_egf]
    ext k
    rw [map_sub, map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_egf,
      PowerSeries.coeff_egf, PowerSeries.coeff_egf, PowerSeries.coeff_egf, symmPhi_def]
    ring

private lemma sum_zpow_sub_one_eq_of_sum_pow_eq {K : Type*} [Field K] {d : K} (hd : d ≠ 0)
    (f : ℕ → K) {lhs rhs : K} (n : ℕ)
    (h : ∑ k ∈ range (n + 1), (n.choose k : K) * d ^ (n - k) * f k = lhs)
    (hrhs : lhs = rhs * d) :
    ∑ k ∈ range (n + 1), (n.choose k : K) * d ^ ((n : ℤ) - k - 1) * f k = rhs := by
  apply mul_right_cancel₀ hd
  rw [sum_mul, ← hrhs, ← h]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hz : d ^ ((n : ℤ) - k - 1) * d = d ^ (n - k) := by
    rw [← zpow_add_one₀ hd, sub_add_cancel, ← Nat.cast_sub hkn, zpow_natCast]
  calc
    (n.choose k : K) * d ^ ((n : ℤ) - k - 1) * f k * d
        = (n.choose k : K) * (d ^ ((n : ℤ) - k - 1) * d) * f k := by ring
    _ = (n.choose k : K) * d ^ (n - k) * f k := by rw [hz]

private lemma complex_sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 :=
  fun h0 ↦ hz (by rw [← Complex.sq_sqrt z, h0, zero_pow (by norm_num)])

end Helpers

/-! ### Section 4.1: Convolutions of Symmetric Functions with Genocchi, Bernoulli, and Euler
Polynomials -/

section PolynomialConvolutionTheorems

/-- Binomial convolution of the symmetric power-sum function $\phi_k(x_1 + x_2)$ with Genocchi
polynomials $G_{n-k}(x)$ over any commutative $\mathbb{Q}$-algebra $R$:
$\sum_{k=0}^n \binom{n}{k} (x_1 - x_2)^{n-k} \bigl(2^k \phi_k(x_1 + x_2) + 2(x_1 + x_2)^k\bigr)
G_{n-k}(x) = 2n(x_1 - x_2)\bigl((x_1 + x_2 + x(x_1 - x_2))^{n-1} +
(2x_2 + x(x_1 - x_2))^{n-1}\bigr)$. -/
theorem theorem10 {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ x : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) * (x₁ - x₂) ^ (n - k) *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
          Polynomial.aeval x (Polynomial.genocchi (n - k)) =
      2 * (n : R) * (x₁ - x₂) *
        ((x₁ + x₂ + x * (x₁ - x₂)) ^ (n - 1) + (2 * x₂ + x * (x₁ - x₂)) ^ (n - 1)) := by
  set c := x₁ - x₂
  obtain ⟨hsq, _, hadd1, _⟩ := rescale_exp_add_sub_identities x₁ x₂
  have hgen : (PowerSeries.rescale c (PowerSeries.exp R) + 1) *
      PowerSeries.rescale c (PowerSeries.genocchiPoly x) =
      2 * PowerSeries.C c * PowerSeries.X * PowerSeries.rescale (c * x) (PowerSeries.exp R) := by
    have hr := congrArg (PowerSeries.rescale c) (PowerSeries.exp_add_one_mul_genocchiPoly x)
    simp only [map_mul, map_add, map_one, rescale_X_eq_C_mul_X, rescale_rescale_exp,
      two_smul] at hr
    rw [hr]
    ring
  have hmul : PowerSeries.egf (fun k ↦ 2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
      PowerSeries.egf (fun m ↦ c ^ m * Polynomial.aeval x (Polynomial.genocchi m)) =
      PowerSeries.egf (fun m ↦ 2 * (m : R) * c *
        ((x₁ + x₂ + x * c) ^ (m - 1) + (2 * x₂ + x * c) ^ (m - 1))) := by
    have hresc_g : PowerSeries.rescale c (PowerSeries.genocchiPoly x) =
        PowerSeries.egf (fun m ↦ c ^ m * Polynomial.aeval x (Polynomial.genocchi m)) := by
      ext m
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_genocchiPoly, PowerSeries.coeff_egf,
        Algebra.smul_def, one_div]
      ring
    rw [← hsq, ← hresc_g]
    have e1 : PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) *
        PowerSeries.rescale (c * x) (PowerSeries.exp R) =
        PowerSeries.rescale (x₁ + x₂ + x * c) (PowerSeries.exp R) := by
      rw [PowerSeries.exp_mul_exp_eq_exp_add, mul_comm c x]
    have e2 : PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
        PowerSeries.rescale (c * x) (PowerSeries.exp R) =
        PowerSeries.rescale (2 * x₂ + x * c) (PowerSeries.exp R) := by
      rw [PowerSeries.exp_mul_exp_eq_exp_add, mul_comm c x]
    calc
      PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
          (PowerSeries.rescale c (PowerSeries.exp R) + 1) ^ 2 *
          PowerSeries.rescale c (PowerSeries.genocchiPoly x)
          = PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
              (PowerSeries.rescale c (PowerSeries.exp R) + 1) *
              ((PowerSeries.rescale c (PowerSeries.exp R) + 1) *
                PowerSeries.rescale c (PowerSeries.genocchiPoly x)) := by ring
      _ = (PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) +
              PowerSeries.rescale (2 * x₂) (PowerSeries.exp R)) *
            (2 * PowerSeries.C c * PowerSeries.X *
              PowerSeries.rescale (c * x) (PowerSeries.exp R)) := by rw [hadd1, hgen]
      _ = 2 * (PowerSeries.C c * PowerSeries.X *
              PowerSeries.rescale (x₁ + x₂ + x * c) (PowerSeries.exp R)) +
            2 * (PowerSeries.C c * PowerSeries.X *
              PowerSeries.rescale (2 * x₂ + x * c) (PowerSeries.exp R)) := by
            linear_combination 2 * PowerSeries.C c * PowerSeries.X * e1 +
              2 * PowerSeries.C c * PowerSeries.X * e2
      _ = PowerSeries.egf (fun m ↦ 2 * (m : R) * c *
              ((x₁ + x₂ + x * c) ^ (m - 1) + (2 * x₂ + x * c) ^ (m - 1))) := by
            rw [C_mul_X_mul_rescale_exp, C_mul_X_mul_rescale_exp]
            ext m
            rw [map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
              PowerSeries.coeff_egf, PowerSeries.coeff_egf, PowerSeries.coeff_egf]
            ring
  have hc := sum_choose_eq_of_egf_mul_eq hmul n
  rw [← hc]
  refine sum_congr rfl fun k _ ↦ ?_
  ring

/-- Division-free binomial convolution of $\phi_k(x_1 + x_2)$ with Bernoulli polynomials
$B_{n-k}(x)$ over any commutative $\mathbb{Q}$-algebra $R$:
$\sum_{k=0}^n \binom{n}{k} (x_1 - x_2)^{n-k} \bigl(2^k \phi_k(x_1 + x_2) - 2(x_1 + x_2)^k\bigr)
B_{n-k}(x) = n(x_1 - x_2)\bigl((x_1 + x_2 + (x_1 - x_2)x)^{n-1} -
((x_1 - x_2)x + 2x_2)^{n-1}\bigr)$. -/
theorem theorem11_divFree {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ x : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) * (x₁ - x₂) ^ (n - k) *
          (2 ^ k * symmPhi x₁ x₂ k - 2 * (x₁ + x₂) ^ k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : R) * (x₁ - x₂) *
        ((x₁ + x₂ + (x₁ - x₂) * x) ^ (n - 1) - ((x₁ - x₂) * x + 2 * x₂) ^ (n - 1)) := by
  set c := x₁ - x₂
  obtain ⟨_, hsq, _, hsub1⟩ := rescale_exp_add_sub_identities x₁ x₂
  have hbern_base : (PowerSeries.exp R - 1) * PowerSeries.bernoulliPoly x =
      PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp R) := by
    rw [PowerSeries.bernoulliPoly_eq_mul_exp, ← mul_assoc,
      mul_comm (PowerSeries.exp R - 1) (bernoulliPowerSeries R),
      bernoulliPowerSeries_mul_exp_sub_one R]
  have hbern : (PowerSeries.rescale c (PowerSeries.exp R) - 1) *
      PowerSeries.rescale c (PowerSeries.bernoulliPoly x) =
      PowerSeries.C c * PowerSeries.X * PowerSeries.rescale (c * x) (PowerSeries.exp R) := by
    have hr := congrArg (PowerSeries.rescale c) hbern_base
    simp only [map_mul, map_sub, map_one, rescale_X_eq_C_mul_X, rescale_rescale_exp] at hr
    exact hr
  have hmul : PowerSeries.egf (fun k ↦ 2 ^ k * symmPhi x₁ x₂ k - 2 * (x₁ + x₂) ^ k) *
      PowerSeries.egf (fun m ↦ c ^ m * Polynomial.aeval x (Polynomial.bernoulli m)) =
      PowerSeries.egf (fun m ↦ (m : R) * c *
        ((x₁ + x₂ + c * x) ^ (m - 1) - (c * x + 2 * x₂) ^ (m - 1))) := by
    have hresc_b : PowerSeries.rescale c (PowerSeries.bernoulliPoly x) =
        PowerSeries.egf (fun m ↦ c ^ m * Polynomial.aeval x (Polynomial.bernoulli m)) := by
      ext m
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_bernoulliPoly, PowerSeries.coeff_egf]
      ring
    rw [← hsq, ← hresc_b]
    have e1 : PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) *
        PowerSeries.rescale (c * x) (PowerSeries.exp R) =
        PowerSeries.rescale (x₁ + x₂ + c * x) (PowerSeries.exp R) :=
      PowerSeries.exp_mul_exp_eq_exp_add _ _
    have e2 : PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
        PowerSeries.rescale (c * x) (PowerSeries.exp R) =
        PowerSeries.rescale (c * x + 2 * x₂) (PowerSeries.exp R) := by
      rw [PowerSeries.exp_mul_exp_eq_exp_add, add_comm (2 * x₂) (c * x)]
    calc
      PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
          (PowerSeries.rescale c (PowerSeries.exp R) - 1) ^ 2 *
          PowerSeries.rescale c (PowerSeries.bernoulliPoly x)
          = PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
              (PowerSeries.rescale c (PowerSeries.exp R) - 1) *
              ((PowerSeries.rescale c (PowerSeries.exp R) - 1) *
                PowerSeries.rescale c (PowerSeries.bernoulliPoly x)) := by ring
      _ = (PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) -
              PowerSeries.rescale (2 * x₂) (PowerSeries.exp R)) *
            (PowerSeries.C c * PowerSeries.X *
              PowerSeries.rescale (c * x) (PowerSeries.exp R)) := by rw [hsub1, hbern]
      _ = PowerSeries.C c * PowerSeries.X *
              PowerSeries.rescale (x₁ + x₂ + c * x) (PowerSeries.exp R) -
            PowerSeries.C c * PowerSeries.X *
              PowerSeries.rescale (c * x + 2 * x₂) (PowerSeries.exp R) := by
            linear_combination PowerSeries.C c * PowerSeries.X * e1 -
              PowerSeries.C c * PowerSeries.X * e2
      _ = PowerSeries.egf (fun m ↦ (m : R) * c *
              ((x₁ + x₂ + c * x) ^ (m - 1) - (c * x + 2 * x₂) ^ (m - 1))) := by
            rw [C_mul_X_mul_rescale_exp, C_mul_X_mul_rescale_exp]
            ext m
            rw [map_sub, PowerSeries.coeff_egf, PowerSeries.coeff_egf, PowerSeries.coeff_egf]
            ring
  have hc := sum_choose_eq_of_egf_mul_eq hmul n
  rw [← hc]
  refine sum_congr rfl fun k _ ↦ ?_
  ring

/-- Binomial convolution of $\phi_k(x_1 + x_2)$ with Bernoulli polynomials $B_{n-k}(x)$ over any
characteristic-zero field $K$ with $x_1 \neq x_2$:
$\sum_{k=0}^n \binom{n}{k} (x_1 - x_2)^{n-k-1} \bigl(2^k \phi_k(x_1 + x_2) - 2(x_1 + x_2)^k\bigr)
B_{n-k}(x) = n\bigl((x_1 + x_2 + (x_1 - x_2)x)^{n-1} -
((x_1 - x_2)x + 2x_2)^{n-1}\bigr)$. -/
theorem theorem11 {K : Type*} [Field K] [CharZero K] {x₁ x₂ : K} (hne : x₁ ≠ x₂) (x : K)
    (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : K) * (x₁ - x₂) ^ ((n : ℤ) - k - 1) *
          (2 ^ k * symmPhi x₁ x₂ k - 2 * (x₁ + x₂) ^ k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : K) * ((x₁ + x₂ + (x₁ - x₂) * x) ^ (n - 1) - ((x₁ - x₂) * x + 2 * x₂) ^ (n - 1)) := by
  have h := theorem11_divFree x₁ x₂ x n
  simp_rw [mul_assoc ((n.choose _ : K) * _)] at h ⊢
  exact sum_zpow_sub_one_eq_of_sum_pow_eq (sub_ne_zero.mpr hne) _ n h (by ring)

/-- Binomial convolution of $\phi_k(x_1 + x_2)$ with Euler polynomials $E_{n-k}(x)$ over any
commutative $\mathbb{Q}$-algebra $R$:
$\sum_{k=0}^n \binom{n}{k} (x_1 - x_2)^{n-k} \bigl(2^k \phi_k(x_1 + x_2) + 2(x_1 + x_2)^k\bigr)
E_{n-k}(x) = 2\bigl((x_1 + x_2 + (x_1 - x_2)x)^n + (2x_2 + (x_1 - x_2)x)^n\bigr)$. -/
theorem theorem12 {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ x : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) * (x₁ - x₂) ^ (n - k) *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
          Polynomial.aeval x (Polynomial.euler (n - k)) =
      2 * ((x₁ + x₂ + (x₁ - x₂) * x) ^ n + (2 * x₂ + (x₁ - x₂) * x) ^ n) := by
  set c := x₁ - x₂
  obtain ⟨hsq, _, hadd1, _⟩ := rescale_exp_add_sub_identities x₁ x₂
  have heul : (PowerSeries.rescale c (PowerSeries.exp R) + 1) *
      PowerSeries.rescale c (PowerSeries.eulerPoly x) =
      2 * PowerSeries.rescale (c * x) (PowerSeries.exp R) := by
    have hr := congrArg (PowerSeries.rescale c) (PowerSeries.exp_add_one_mul_eulerPoly x)
    simp only [map_mul, map_add, map_one, map_ofNat, rescale_rescale_exp] at hr
    exact hr
  have hmul : PowerSeries.egf (fun k ↦ 2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
      PowerSeries.egf (fun m ↦ c ^ m * Polynomial.aeval x (Polynomial.euler m)) =
      PowerSeries.egf (fun m ↦ 2 * ((x₁ + x₂ + c * x) ^ m + (2 * x₂ + c * x) ^ m)) := by
    have hresc_e : PowerSeries.rescale c (PowerSeries.eulerPoly x) =
        PowerSeries.egf (fun m ↦ c ^ m * Polynomial.aeval x (Polynomial.euler m)) := by
      ext m
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_eulerPoly, PowerSeries.coeff_egf,
        Algebra.smul_def, one_div]
      ring
    rw [← hsq, ← hresc_e]
    have e1 : PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) *
        PowerSeries.rescale (c * x) (PowerSeries.exp R) =
        PowerSeries.rescale (x₁ + x₂ + c * x) (PowerSeries.exp R) :=
      PowerSeries.exp_mul_exp_eq_exp_add _ _
    have e2 : PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
        PowerSeries.rescale (c * x) (PowerSeries.exp R) =
        PowerSeries.rescale (2 * x₂ + c * x) (PowerSeries.exp R) :=
      PowerSeries.exp_mul_exp_eq_exp_add _ _
    calc
      PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
          (PowerSeries.rescale c (PowerSeries.exp R) + 1) ^ 2 *
          PowerSeries.rescale c (PowerSeries.eulerPoly x)
          = PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
              (PowerSeries.rescale c (PowerSeries.exp R) + 1) *
              ((PowerSeries.rescale c (PowerSeries.exp R) + 1) *
                PowerSeries.rescale c (PowerSeries.eulerPoly x)) := by ring
      _ = (PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) +
              PowerSeries.rescale (2 * x₂) (PowerSeries.exp R)) *
            (2 * PowerSeries.rescale (c * x) (PowerSeries.exp R)) := by rw [hadd1, heul]
      _ = 2 * (PowerSeries.rescale (x₁ + x₂ + c * x) (PowerSeries.exp R) +
              PowerSeries.rescale (2 * x₂ + c * x) (PowerSeries.exp R)) := by
            linear_combination 2 * e1 + 2 * e2
      _ = PowerSeries.egf (fun m ↦ 2 * ((x₁ + x₂ + c * x) ^ m + (2 * x₂ + c * x) ^ m)) := by
            rw [rescale_exp_eq_egf, rescale_exp_eq_egf]
            ext m
            rw [PowerSeries.coeff_ofNat_mul, map_add, PowerSeries.coeff_egf, PowerSeries.coeff_egf,
              PowerSeries.coeff_egf]
            ring
  have hc := sum_choose_eq_of_egf_mul_eq hmul n
  rw [← hc]
  refine sum_congr rfl fun k _ ↦ ?_
  ring

end PolynomialConvolutionTheorems

/-! ### Section 4.2, Case 1: Bivariate Fibonacci and Lucas Specializations -/

section Case1BivariateLucas

private lemma case1_roots_algebra {R : Type*} [CommRing R] [Algebra ℚ R] (y δ x : R) :
    let x₁ := algebraMap ℚ R (1 / 2 : ℚ) * (y + δ)
    let x₂ := algebraMap ℚ R (1 / 2 : ℚ) * (y - δ)
    (x₁ - x₂ = δ) ∧ (x₁ + x₂ = y) ∧
      (x₁ + x₂ + x * (x₁ - x₂) = y + x * δ) ∧
      (x₁ + x₂ + (x₁ - x₂) * x = y + δ * x) ∧
      (2 * x₂ + x * (x₁ - x₂) = y + (x - 1) * δ) ∧
      (2 * x₂ + (x₁ - x₂) * x = y + (x - 1) * δ) ∧
      ((x₁ - x₂) * x + 2 * x₂ = y + (x - 1) * δ) := by
  intro x₁ x₂
  have hhalf : algebraMap ℚ R (1 / 2 : ℚ) * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  have hsub : x₁ - x₂ = δ := by
    calc
      x₁ - x₂ = (algebraMap ℚ R (1 / 2 : ℚ) * 2) * δ := by dsimp [x₁, x₂]; ring
      _ = δ := by rw [hhalf, one_mul]
  have hsum : x₁ + x₂ = y := by
    calc
      x₁ + x₂ = (algebraMap ℚ R (1 / 2 : ℚ) * 2) * y := by dsimp [x₁, x₂]; ring
      _ = y := by rw [hhalf, one_mul]
  have h2x2 : 2 * x₂ = y - δ := by
    calc
      2 * x₂ = (algebraMap ℚ R (1 / 2 : ℚ) * 2) * (y - δ) := by dsimp [x₂]; ring
      _ = y - δ := by rw [hhalf, one_mul]
  refine ⟨hsub, hsum, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsum, hsub]
  · rw [hsum, hsub]
  · rw [h2x2, hsub]; ring
  · rw [h2x2, hsub]; ring
  · rw [h2x2, hsub]; ring

/-- **Bivariate Lucas–Genocchi binomial convolution (repaired division-free algebraic form)**:
whenever $\delta^2 = y^2 + 4t$ in a commutative $\mathbb{Q}$-algebra $R$,
$\sum_{k=0}^n \binom{n}{k} \delta^{n-k} \bigl(2^k L_k(y, t) + 2 y^k\bigr) G_{n-k}(x) =
2 n \delta \bigl((y + x\delta)^{n-1} + (y + (x - 1)\delta)^{n-1}\bigr)$. -/
theorem section4_case1_corollary1_of_sq {R : Type*} [CommRing R] [Algebra ℚ R] {y t δ : R}
    (hδ : δ ^ 2 = y ^ 2 + 4 * t) (x : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) * δ ^ (n - k) * (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          Polynomial.aeval x (Polynomial.genocchi (n - k)) =
      2 * (n : R) * δ * ((y + x * δ) ^ (n - 1) + (y + (x - 1) * δ) ^ (n - 1)) := by
  let x₁ := algebraMap ℚ R (1 / 2 : ℚ) * (y + δ)
  let x₂ := algebraMap ℚ R (1 / 2 : ℚ) * (y - δ)
  obtain ⟨hsub, hsum, ha, _, hb, _, _⟩ := case1_roots_algebra y δ x
  have hthm := theorem10 x₁ x₂ x n
  dsimp only [x₁, x₂] at hsub hsum ha hb hthm
  rw [ha, hb, hsub, hsum] at hthm
  rw [← hthm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [(symmS_symmPhi_eq_bivFibonacci_bivLucas hδ k).2]

/-- **Bivariate Lucas–Genocchi binomial convolution (divided field form)**:
whenever $\delta^2 = y^2 + 4t$ and $\delta \neq 0$ in a characteristic-zero field $K$,
$\sum_{k=0}^n \binom{n}{k} \delta^{n-k-1} \bigl(2^k L_k(y, t) + 2 y^k\bigr) G_{n-k}(x) =
2 n \bigl((y + x\delta)^{n-1} + (y + (x - 1)\delta)^{n-1}\bigr)$. -/
theorem section4_case1_corollary1_div_of_sq {K : Type*} [Field K] [CharZero K] {y t δ : K}
    (hδ : δ ^ 2 = y ^ 2 + 4 * t) (hne : δ ≠ 0) (x : K) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : K) * δ ^ ((n : ℤ) - k - 1) * (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          Polynomial.aeval x (Polynomial.genocchi (n - k)) =
      2 * (n : K) * ((y + x * δ) ^ (n - 1) + (y + (x - 1) * δ) ^ (n - 1)) := by
  have h := section4_case1_corollary1_of_sq hδ x n
  simp_rw [mul_assoc ((n.choose _ : K) * _)] at h ⊢
  exact sum_zpow_sub_one_eq_of_sum_pow_eq hne _ n h (by ring)

/-- Real specialization of the bivariate Lucas–Genocchi binomial convolution for
$y^2 + 4t \ge 0$. -/
theorem section4_case1_corollary1_real {y t : ℝ} (hnonneg : 0 ≤ y ^ 2 + 4 * t) (x : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √(y ^ 2 + 4 * t) ^ (n - k) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          Polynomial.aeval x (Polynomial.genocchi (n - k)) =
      2 * (n : ℝ) * √(y ^ 2 + 4 * t) *
        ((y + x * √(y ^ 2 + 4 * t)) ^ (n - 1) +
          (y + (x - 1) * √(y ^ 2 + 4 * t)) ^ (n - 1)) :=
  section4_case1_corollary1_of_sq (Real.sq_sqrt hnonneg) x n

/-- Complex specialization of the bivariate Lucas–Genocchi binomial convolution. -/
theorem section4_case1_corollary1_complex (y t x : ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * Complex.sqrt (y ^ 2 + 4 * t) ^ (n - k) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          Polynomial.aeval x (Polynomial.genocchi (n - k)) =
      2 * (n : ℂ) * Complex.sqrt (y ^ 2 + 4 * t) *
        ((y + x * Complex.sqrt (y ^ 2 + 4 * t)) ^ (n - 1) +
          (y + (x - 1) * Complex.sqrt (y ^ 2 + 4 * t)) ^ (n - 1)) :=
  section4_case1_corollary1_of_sq (Complex.sq_sqrt (y ^ 2 + 4 * t)) x n

/-- **Bivariate Lucas–Bernoulli binomial convolution (division-free algebraic form)**:
whenever $\delta^2 = y^2 + 4t$ in a commutative $\mathbb{Q}$-algebra $R$,
$\sum_{k=0}^n \binom{n}{k} \delta^{n-k} \bigl(2^k L_k(y, t) - 2 y^k\bigr) B_{n-k}(x) =
n \delta \bigl((y + \delta x)^{n-1} - (y + (x - 1)\delta)^{n-1}\bigr)$. -/
theorem section4_case1_corollary2_divFree_of_sq {R : Type*} [CommRing R] [Algebra ℚ R] {y t δ : R}
    (hδ : δ ^ 2 = y ^ 2 + 4 * t) (x : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) * δ ^ (n - k) * (2 ^ k * bivLucas y t k - 2 * y ^ k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : R) * δ * ((y + δ * x) ^ (n - 1) - (y + (x - 1) * δ) ^ (n - 1)) := by
  let x₁ := algebraMap ℚ R (1 / 2 : ℚ) * (y + δ)
  let x₂ := algebraMap ℚ R (1 / 2 : ℚ) * (y - δ)
  obtain ⟨hsub, hsum, _, ha, _, _, hb⟩ := case1_roots_algebra y δ x
  have hthm := theorem11_divFree x₁ x₂ x n
  dsimp only [x₁, x₂] at hsub hsum ha hb hthm
  rw [ha, hb, hsub, hsum] at hthm
  rw [← hthm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [(symmS_symmPhi_eq_bivFibonacci_bivLucas hδ k).2]

/-- **Bivariate Lucas–Bernoulli binomial convolution (algebraic field form)**:
whenever $\delta^2 = y^2 + 4t$ and $\delta \neq 0$ in a characteristic-zero field $K$,
$\sum_{k=0}^n \binom{n}{k} \delta^{n-k-1} \bigl(2^k L_k(y, t) - 2 y^k\bigr) B_{n-k}(x) =
n \bigl((y + \delta x)^{n-1} - (y + (x - 1)\delta)^{n-1}\bigr)$. -/
theorem section4_case1_corollary2_of_sq {K : Type*} [Field K] [CharZero K] {y t δ : K}
    (hδ : δ ^ 2 = y ^ 2 + 4 * t) (hne : δ ≠ 0) (x : K) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : K) * δ ^ ((n : ℤ) - k - 1) * (2 ^ k * bivLucas y t k - 2 * y ^ k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : K) * ((y + δ * x) ^ (n - 1) - (y + (x - 1) * δ) ^ (n - 1)) := by
  have h := section4_case1_corollary2_divFree_of_sq hδ x n
  simp_rw [mul_assoc ((n.choose _ : K) * _)] at h ⊢
  exact sum_zpow_sub_one_eq_of_sum_pow_eq hne _ n h (by ring)

/-- Real specialization of the bivariate Lucas–Bernoulli binomial convolution for
$y^2 + 4t > 0$. -/
theorem section4_case1_corollary2_real {y t : ℝ} (hpos : 0 < y ^ 2 + 4 * t) (x : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √(y ^ 2 + 4 * t) ^ ((n : ℤ) - k - 1) *
          (2 ^ k * bivLucas y t k - 2 * y ^ k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : ℝ) *
        ((y + √(y ^ 2 + 4 * t) * x) ^ (n - 1) -
          (y + (x - 1) * √(y ^ 2 + 4 * t)) ^ (n - 1)) :=
  section4_case1_corollary2_of_sq (Real.sq_sqrt hpos.le) (Real.sqrt_ne_zero'.mpr hpos) x n

/-- Complex specialization of the bivariate Lucas–Bernoulli binomial convolution for
$y^2 + 4t \neq 0$. -/
theorem section4_case1_corollary2_complex {y t : ℂ} (hne : y ^ 2 + 4 * t ≠ 0) (x : ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * Complex.sqrt (y ^ 2 + 4 * t) ^ ((n : ℤ) - k - 1) *
          (2 ^ k * bivLucas y t k - 2 * y ^ k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : ℂ) *
        ((y + Complex.sqrt (y ^ 2 + 4 * t) * x) ^ (n - 1) -
          (y + (x - 1) * Complex.sqrt (y ^ 2 + 4 * t)) ^ (n - 1)) :=
  section4_case1_corollary2_of_sq (Complex.sq_sqrt _) (complex_sqrt_ne_zero hne) x n

/-- **Bivariate Lucas–Euler binomial convolution (algebraic form)**:
whenever $\delta^2 = y^2 + 4t$ in a commutative $\mathbb{Q}$-algebra $R$,
$\sum_{k=0}^n \binom{n}{k} \delta^{n-k} \bigl(2^k L_k(y, t) + 2 y^k\bigr) E_{n-k}(x) =
2 \bigl((y + \delta x)^n + (y + (x - 1)\delta)^n\bigr)$. -/
theorem section4_case1_corollary3_of_sq {R : Type*} [CommRing R] [Algebra ℚ R] {y t δ : R}
    (hδ : δ ^ 2 = y ^ 2 + 4 * t) (x : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) * δ ^ (n - k) * (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          Polynomial.aeval x (Polynomial.euler (n - k)) =
      2 * ((y + δ * x) ^ n + (y + (x - 1) * δ) ^ n) := by
  let x₁ := algebraMap ℚ R (1 / 2 : ℚ) * (y + δ)
  let x₂ := algebraMap ℚ R (1 / 2 : ℚ) * (y - δ)
  obtain ⟨hsub, hsum, _, ha, _, hb, _⟩ := case1_roots_algebra y δ x
  have hthm := theorem12 x₁ x₂ x n
  dsimp only [x₁, x₂] at hsub hsum ha hb hthm
  rw [ha, hb, hsub, hsum] at hthm
  rw [← hthm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [(symmS_symmPhi_eq_bivFibonacci_bivLucas hδ k).2]

/-- Real specialization of the bivariate Lucas–Euler binomial convolution for
$y^2 + 4t \ge 0$. -/
theorem section4_case1_corollary3_real {y t : ℝ} (hnonneg : 0 ≤ y ^ 2 + 4 * t) (x : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √(y ^ 2 + 4 * t) ^ (n - k) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          Polynomial.aeval x (Polynomial.euler (n - k)) =
      2 * ((y + √(y ^ 2 + 4 * t) * x) ^ n + (y + (x - 1) * √(y ^ 2 + 4 * t)) ^ n) :=
  section4_case1_corollary3_of_sq (Real.sq_sqrt hnonneg) x n

/-- Complex specialization of the bivariate Lucas–Euler binomial convolution. -/
theorem section4_case1_corollary3_complex (y t x : ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * Complex.sqrt (y ^ 2 + 4 * t) ^ (n - k) *
          (2 ^ k * bivLucas y t k + 2 * y ^ k) *
          Polynomial.aeval x (Polynomial.euler (n - k)) =
      2 *
        ((y + Complex.sqrt (y ^ 2 + 4 * t) * x) ^ n +
          (y + (x - 1) * Complex.sqrt (y ^ 2 + 4 * t)) ^ n) :=
  section4_case1_corollary3_of_sq (Complex.sq_sqrt (y ^ 2 + 4 * t)) x n

/-- Real specialization at $t = 1$ of the bivariate Lucas convolutions with Genocchi, Bernoulli,
and Euler polynomials to univariate Lucas polynomials `Polynomial.lucasPoly`. -/
theorem section4_case1_lucasPoly_real (y x : ℝ) (n : ℕ) :
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) + 2 * y ^ k) *
          Polynomial.aeval x (Polynomial.genocchi (n - k)) =
      2 * (n : ℝ) * √(y ^ 2 + 4) *
        ((y + x * √(y ^ 2 + 4)) ^ (n - 1) + (y + (x - 1) * √(y ^ 2 + 4)) ^ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ ((n : ℤ) - k - 1) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) - 2 * y ^ k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : ℝ) *
        ((y + √(y ^ 2 + 4) * x) ^ (n - 1) - (y + (x - 1) * √(y ^ 2 + 4)) ^ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) + 2 * y ^ k) *
          Polynomial.aeval x (Polynomial.euler (n - k)) =
      2 * ((y + √(y ^ 2 + 4) * x) ^ n + (y + (x - 1) * √(y ^ 2 + 4)) ^ n)) := by
  have hpos : (0 : ℝ) < y ^ 2 + 4 * 1 := by positivity
  have h1 := section4_case1_corollary1_real hpos.le x n
  have h2 := section4_case1_corollary2_real hpos x n
  have h3 := section4_case1_corollary3_real hpos.le x n
  simp only [mul_one, bivLucas_one_right] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Real specialization at $y = t = 1$ ($\delta = \sqrt{5}$) of the bivariate Lucas convolutions
with Genocchi, Bernoulli, and Euler polynomials to classical Lucas numbers `Nat.lucas`. -/
theorem section4_case1_lucasNumber_real (x : ℝ) (n : ℕ) :
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √5 ^ (n - k) * (2 ^ k * (Nat.lucas k : ℝ) + 2) *
          Polynomial.aeval x (Polynomial.genocchi (n - k)) =
      2 * (n : ℝ) * √5 * ((1 + x * √5) ^ (n - 1) + (1 + (x - 1) * √5) ^ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √5 ^ ((n : ℤ) - k - 1) * (2 ^ k * (Nat.lucas k : ℝ) - 2) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : ℝ) * ((1 + √5 * x) ^ (n - 1) - (1 + (x - 1) * √5) ^ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √5 ^ (n - k) * (2 ^ k * (Nat.lucas k : ℝ) + 2) *
          Polynomial.aeval x (Polynomial.euler (n - k)) =
      2 * ((1 + √5 * x) ^ n + (1 + (x - 1) * √5) ^ n)) := by
  have hpos : (0 : ℝ) < (1 : ℝ) ^ 2 + 4 * 1 := by norm_num
  have h1 := section4_case1_corollary1_real hpos.le x n
  have h2 := section4_case1_corollary2_real hpos x n
  have h3 := section4_case1_corollary3_real hpos.le x n
  norm_num [bivLucas_one_one] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Combined $t = 1$ (Lucas polynomials `Polynomial.lucasPoly`) and $y = t = 1$ (Lucas numbers
`Nat.lucas`, $\delta = \sqrt{5}$) specializations of the Case 1 Genocchi, Bernoulli, and Euler
polynomial convolutions. -/
theorem section4_case1_specializations (y x : ℝ) (n : ℕ) :
    ((∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) + 2 * y ^ k) *
          Polynomial.aeval x (Polynomial.genocchi (n - k)) =
      2 * (n : ℝ) * √(y ^ 2 + 4) *
        ((y + x * √(y ^ 2 + 4)) ^ (n - 1) + (y + (x - 1) * √(y ^ 2 + 4)) ^ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ ((n : ℤ) - k - 1) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) - 2 * y ^ k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : ℝ) *
        ((y + √(y ^ 2 + 4) * x) ^ (n - 1) - (y + (x - 1) * √(y ^ 2 + 4)) ^ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √(y ^ 2 + 4) ^ (n - k) *
          (2 ^ k * Polynomial.eval y (Polynomial.lucasPoly ℝ k) + 2 * y ^ k) *
          Polynomial.aeval x (Polynomial.euler (n - k)) =
      2 * ((y + √(y ^ 2 + 4) * x) ^ n + (y + (x - 1) * √(y ^ 2 + 4)) ^ n))) ∧
    ((∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √5 ^ (n - k) * (2 ^ k * (Nat.lucas k : ℝ) + 2) *
          Polynomial.aeval x (Polynomial.genocchi (n - k)) =
      2 * (n : ℝ) * √5 * ((1 + x * √5) ^ (n - 1) + (1 + (x - 1) * √5) ^ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √5 ^ ((n : ℤ) - k - 1) * (2 ^ k * (Nat.lucas k : ℝ) - 2) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : ℝ) * ((1 + √5 * x) ^ (n - 1) - (1 + (x - 1) * √5) ^ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * √5 ^ (n - k) * (2 ^ k * (Nat.lucas k : ℝ) + 2) *
          Polynomial.aeval x (Polynomial.euler (n - k)) =
      2 * ((1 + √5 * x) ^ n + (1 + (x - 1) * √5) ^ n))) :=
  ⟨section4_case1_lucasPoly_real y x n, section4_case1_lucasNumber_real x n⟩

end Case1BivariateLucas

/-! ### Section 4.2, Case 2: Bivariate Balancing and Lucas-Balancing Specializations -/

section Case2BivariateLucasBalancing

private lemma case2_roots_algebra {R : Type*} [CommRing R] (y δ x : R) :
    let x₁ := 3 * y + δ
    let x₂ := 3 * y - δ
    (x₁ - x₂ = 2 * δ) ∧ (x₁ + x₂ = 6 * y) ∧
      (x₁ + x₂ + x * (x₁ - x₂) = 2 * (3 * y + x * δ)) ∧
      (x₁ + x₂ + (x₁ - x₂) * x = 6 * y + 2 * x * δ) ∧
      (x₁ + x₂ + (x₁ - x₂) * x = 6 * y + 2 * δ * x) ∧
      (2 * x₂ + x * (x₁ - x₂) = 2 * (3 * y + (x - 1) * δ)) ∧
      (2 * x₂ + (x₁ - x₂) * x = 6 * y + (2 * x - 2) * δ) ∧
      ((x₁ - x₂) * x + 2 * x₂ = 6 * y + (2 * x - 2) * δ) := by
  intro x₁ x₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [x₁, x₂] <;> ring

/-- **Bivariate Lucas-balancing–Genocchi binomial convolution (algebraic form)**:
whenever $\delta^2 = 9y^2 - t$ in a commutative $\mathbb{Q}$-algebra $R$,
$\sum_{k=0}^n \binom{n}{k} (2\delta)^{n-k} \bigl(2^{k+1} C_k(y, t) + 2(6y)^k\bigr) G_{n-k}(x) =
n \cdot 2^{n+1} \delta \bigl((3y + x\delta)^{n-1} + (3y + (x - 1)\delta)^{n-1}\bigr)$. -/
theorem section4_case2_corollary1_of_sq {R : Type*} [CommRing R] [Algebra ℚ R] {y t δ : R}
    (hδ : δ ^ 2 = 9 * y ^ 2 - t) (x : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) * (2 * δ) ^ (n - k) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) *
          Polynomial.aeval x (Polynomial.genocchi (n - k)) =
      (n : R) * 2 ^ (n + 1) * δ *
        ((3 * y + x * δ) ^ (n - 1) + (3 * y + (x - 1) * δ) ^ (n - 1)) := by
  obtain ⟨hsub, hsum, ha, _, _, hb, _, _⟩ := case2_roots_algebra y δ x
  have hthm := theorem10 (3 * y + δ) (3 * y - δ) x n
  rw [ha, hb, hsub, hsum] at hthm
  have hlhs : ∑ k ∈ range (n + 1),
      (n.choose k : R) * (2 * δ) ^ (n - k) *
        (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) *
        Polynomial.aeval x (Polynomial.genocchi (n - k)) =
      ∑ k ∈ range (n + 1),
        (n.choose k : R) * (2 * δ) ^ (n - k) *
          (2 ^ k * symmPhi (3 * y + δ) (3 * y - δ) k + 2 * (6 * y) ^ k) *
          Polynomial.aeval x (Polynomial.genocchi (n - k)) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [(symmS_symmPhi_eq_bivBalancing_bivLucasBalancing hδ k).2, pow_succ]
    ring
  rw [hlhs, hthm]
  rcases n with _ | m
  · simp
  · rw [Nat.add_sub_cancel, mul_pow, mul_pow]
    have h2m : (4 : R) * (2 : R) ^ m = (2 : R) ^ (m + 1 + 1) := by
      rw [pow_succ, pow_succ]
      ring
    calc
      (2 : R) * ((m + 1 : ℕ) : R) * (2 * δ) *
          ((2 : R) ^ m * (3 * y + x * δ) ^ m + (2 : R) ^ m * (3 * y + (x - 1) * δ) ^ m)
          = ((m + 1 : ℕ) : R) * (4 * (2 : R) ^ m) * δ *
              ((3 * y + x * δ) ^ m + (3 * y + (x - 1) * δ) ^ m) := by ring
      _ = ((m + 1 : ℕ) : R) * 2 ^ (m + 1 + 1) * δ *
              ((3 * y + x * δ) ^ m + (3 * y + (x - 1) * δ) ^ m) := by rw [h2m]

/-- Real specialization of the bivariate Lucas-balancing–Genocchi binomial convolution for
$9y^2 - t \ge 0$. -/
theorem section4_case2_corollary1_real {y t : ℝ} (hnonneg : 0 ≤ 9 * y ^ 2 - t) (x : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - t)) ^ (n - k) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) *
          Polynomial.aeval x (Polynomial.genocchi (n - k)) =
      (n : ℝ) * 2 ^ (n + 1) * √(9 * y ^ 2 - t) *
        ((3 * y + x * √(9 * y ^ 2 - t)) ^ (n - 1) +
          (3 * y + (x - 1) * √(9 * y ^ 2 - t)) ^ (n - 1)) :=
  section4_case2_corollary1_of_sq (Real.sq_sqrt hnonneg) x n

/-- Complex specialization of the bivariate Lucas-balancing–Genocchi binomial convolution. -/
theorem section4_case2_corollary1_complex (y t x : ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * (2 * Complex.sqrt (9 * y ^ 2 - t)) ^ (n - k) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) *
          Polynomial.aeval x (Polynomial.genocchi (n - k)) =
      (n : ℂ) * 2 ^ (n + 1) * Complex.sqrt (9 * y ^ 2 - t) *
        ((3 * y + x * Complex.sqrt (9 * y ^ 2 - t)) ^ (n - 1) +
          (3 * y + (x - 1) * Complex.sqrt (9 * y ^ 2 - t)) ^ (n - 1)) :=
  section4_case2_corollary1_of_sq (Complex.sq_sqrt (9 * y ^ 2 - t)) x n

/-- **Bivariate Lucas-balancing–Bernoulli binomial convolution (repaired division-free algebraic
form)**: whenever $\delta^2 = 9y^2 - t$ in a commutative $\mathbb{Q}$-algebra $R$,
$\sum_{k=0}^n \binom{n}{k} (2\delta)^{n-k} \bigl(2^{k+1} C_k(y, t) - 2(6y)^k\bigr) B_{n-k}(x) =
n (2\delta) \bigl((6y + 2x\delta)^{n-1} - (6y + (2x - 2)\delta)^{n-1}\bigr)$. -/
theorem section4_case2_corollary2_divFree_of_sq {R : Type*} [CommRing R] [Algebra ℚ R] {y t δ : R}
    (hδ : δ ^ 2 = 9 * y ^ 2 - t) (x : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) * (2 * δ) ^ (n - k) *
          (2 ^ (k + 1) * bivLucasBalancing y t k - 2 * (6 * y) ^ k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : R) * (2 * δ) *
        ((6 * y + 2 * x * δ) ^ (n - 1) - (6 * y + (2 * x - 2) * δ) ^ (n - 1)) := by
  obtain ⟨hsub, hsum, _, ha, _, _, _, hb⟩ := case2_roots_algebra y δ x
  have hthm := theorem11_divFree (3 * y + δ) (3 * y - δ) x n
  rw [ha, hb, hsub, hsum] at hthm
  rw [← hthm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [(symmS_symmPhi_eq_bivBalancing_bivLucasBalancing hδ k).2, pow_succ]
  ring

/-- **Bivariate Lucas-balancing–Bernoulli binomial convolution (repaired algebraic field form)**:
whenever $\delta^2 = 9y^2 - t$ and $\delta \neq 0$ in a characteristic-zero field $K$,
$\sum_{k=0}^n \binom{n}{k} (2\delta)^{n-k-1} \bigl(2^{k+1} C_k(y, t) - 2(6y)^k\bigr) B_{n-k}(x) =
n \bigl((6y + 2x\delta)^{n-1} - (6y + (2x - 2)\delta)^{n-1}\bigr)$. -/
theorem section4_case2_corollary2_of_sq {K : Type*} [Field K] [CharZero K] {y t δ : K}
    (hδ : δ ^ 2 = 9 * y ^ 2 - t) (hne : δ ≠ 0) (x : K) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : K) * (2 * δ) ^ ((n : ℤ) - k - 1) *
          (2 ^ (k + 1) * bivLucasBalancing y t k - 2 * (6 * y) ^ k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : K) * ((6 * y + 2 * x * δ) ^ (n - 1) - (6 * y + (2 * x - 2) * δ) ^ (n - 1)) := by
  have h := section4_case2_corollary2_divFree_of_sq hδ x n
  simp_rw [mul_assoc ((n.choose _ : K) * _)] at h ⊢
  exact sum_zpow_sub_one_eq_of_sum_pow_eq (mul_ne_zero two_ne_zero hne) _ n h (by ring)

/-- Real specialization of the repaired bivariate Lucas-balancing–Bernoulli binomial convolution
for $9y^2 - t > 0$. -/
theorem section4_case2_corollary2_real {y t : ℝ} (hpos : 0 < 9 * y ^ 2 - t) (x : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - t)) ^ ((n : ℤ) - k - 1) *
          (2 ^ (k + 1) * bivLucasBalancing y t k - 2 * (6 * y) ^ k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : ℝ) *
        ((6 * y + 2 * x * √(9 * y ^ 2 - t)) ^ (n - 1) -
          (6 * y + (2 * x - 2) * √(9 * y ^ 2 - t)) ^ (n - 1)) :=
  section4_case2_corollary2_of_sq (Real.sq_sqrt hpos.le) (Real.sqrt_ne_zero'.mpr hpos) x n

/-- Complex specialization of the repaired bivariate Lucas-balancing–Bernoulli binomial convolution
for $9y^2 - t \neq 0$. -/
theorem section4_case2_corollary2_complex {y t : ℂ} (hne : 9 * y ^ 2 - t ≠ 0) (x : ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * (2 * Complex.sqrt (9 * y ^ 2 - t)) ^ ((n : ℤ) - k - 1) *
          (2 ^ (k + 1) * bivLucasBalancing y t k - 2 * (6 * y) ^ k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : ℂ) *
        ((6 * y + 2 * x * Complex.sqrt (9 * y ^ 2 - t)) ^ (n - 1) -
          (6 * y + (2 * x - 2) * Complex.sqrt (9 * y ^ 2 - t)) ^ (n - 1)) :=
  section4_case2_corollary2_of_sq (Complex.sq_sqrt _) (complex_sqrt_ne_zero hne) x n

/-- **Bivariate Lucas-balancing–Euler binomial convolution (repaired algebraic form)**:
whenever $\delta^2 = 9y^2 - t$ in a commutative $\mathbb{Q}$-algebra $R$,
$\sum_{k=0}^n \binom{n}{k} (2\delta)^{n-k} \bigl(2^{k+1} C_k(y, t) + 2(6y)^k\bigr) E_{n-k}(x) =
2 \bigl((6y + 2\delta x)^n + (6y + (2x - 2)\delta)^n\bigr)$. -/
theorem section4_case2_corollary3_of_sq {R : Type*} [CommRing R] [Algebra ℚ R] {y t δ : R}
    (hδ : δ ^ 2 = 9 * y ^ 2 - t) (x : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) * (2 * δ) ^ (n - k) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) *
          Polynomial.aeval x (Polynomial.euler (n - k)) =
      2 * ((6 * y + 2 * δ * x) ^ n + (6 * y + (2 * x - 2) * δ) ^ n) := by
  obtain ⟨hsub, hsum, _, _, ha, _, hb, _⟩ := case2_roots_algebra y δ x
  have hthm := theorem12 (3 * y + δ) (3 * y - δ) x n
  rw [ha, hb, hsub, hsum] at hthm
  rw [← hthm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [(symmS_symmPhi_eq_bivBalancing_bivLucasBalancing hδ k).2, pow_succ]
  ring

/-- Real specialization of the repaired bivariate Lucas-balancing–Euler binomial convolution for
$9y^2 - t \ge 0$. -/
theorem section4_case2_corollary3_real {y t : ℝ} (hnonneg : 0 ≤ 9 * y ^ 2 - t) (x : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - t)) ^ (n - k) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) *
          Polynomial.aeval x (Polynomial.euler (n - k)) =
      2 * ((6 * y + 2 * √(9 * y ^ 2 - t) * x) ^ n + (6 * y + (2 * x - 2) * √(9 * y ^ 2 - t)) ^ n) :=
  section4_case2_corollary3_of_sq (Real.sq_sqrt hnonneg) x n

/-- Complex specialization of the repaired bivariate Lucas-balancing–Euler binomial convolution. -/
theorem section4_case2_corollary3_complex (y t x : ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * (2 * Complex.sqrt (9 * y ^ 2 - t)) ^ (n - k) *
          (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) *
          Polynomial.aeval x (Polynomial.euler (n - k)) =
      2 *
        ((6 * y + 2 * Complex.sqrt (9 * y ^ 2 - t) * x) ^ n +
          (6 * y + (2 * x - 2) * Complex.sqrt (9 * y ^ 2 - t)) ^ n) :=
  section4_case2_corollary3_of_sq (Complex.sq_sqrt (9 * y ^ 2 - t)) x n

/-- Real specialization at $t = 1$ ($9y^2 - 1 > 0$) of the bivariate Lucas-balancing convolutions
with Genocchi, Bernoulli, and Euler polynomials to univariate Lucas-balancing polynomials
`lucasBalancingPoly`. -/
theorem section4_case2_lucasBalancingPoly_real {y : ℝ} (hy : 0 < 9 * y ^ 2 - 1) (x : ℝ) (n : ℕ) :
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) *
          (2 ^ (k + 1) * Polynomial.eval y (lucasBalancingPoly ℝ k) + 2 * (6 * y) ^ k) *
          Polynomial.aeval x (Polynomial.genocchi (n - k)) =
      (n : ℝ) * 2 ^ (n + 1) * √(9 * y ^ 2 - 1) *
        ((3 * y + x * √(9 * y ^ 2 - 1)) ^ (n - 1) +
          (3 * y + (x - 1) * √(9 * y ^ 2 - 1)) ^ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - 1)) ^ ((n : ℤ) - k - 1) *
          (2 ^ (k + 1) * Polynomial.eval y (lucasBalancingPoly ℝ k) - 2 * (6 * y) ^ k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : ℝ) *
        ((6 * y + 2 * x * √(9 * y ^ 2 - 1)) ^ (n - 1) -
          (6 * y + (2 * x - 2) * √(9 * y ^ 2 - 1)) ^ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) *
          (2 ^ (k + 1) * Polynomial.eval y (lucasBalancingPoly ℝ k) + 2 * (6 * y) ^ k) *
          Polynomial.aeval x (Polynomial.euler (n - k)) =
      2 *
        ((6 * y + 2 * √(9 * y ^ 2 - 1) * x) ^ n +
          (6 * y + (2 * x - 2) * √(9 * y ^ 2 - 1)) ^ n)) := by
  have hpos : (0 : ℝ) < 9 * y ^ 2 - 1 := hy
  have h1 := section4_case2_corollary1_real hpos.le x n
  have h2 := section4_case2_corollary2_real hpos x n
  have h3 := section4_case2_corollary3_real hpos.le x n
  simp only [bivLucasBalancing_one_right] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Real specialization at $y = t = 1$ ($\delta = \sqrt{8}$) of the bivariate Lucas-balancing
convolutions with Genocchi, Bernoulli, and Euler polynomials to classical Lucas-balancing numbers
`Nat.lucasBalancingNumber`. -/
theorem section4_case2_lucasBalancingNumber_real (x : ℝ) (n : ℕ) :
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √8) ^ (n - k) *
          (2 ^ (k + 1) * (Nat.lucasBalancingNumber k : ℝ) + 2 * 6 ^ k) *
          Polynomial.aeval x (Polynomial.genocchi (n - k)) =
      (n : ℝ) * 2 ^ (n + 1) * √8 *
        ((3 + x * √8) ^ (n - 1) + (3 + (x - 1) * √8) ^ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √8) ^ ((n : ℤ) - k - 1) *
          (2 ^ (k + 1) * (Nat.lucasBalancingNumber k : ℝ) - 2 * 6 ^ k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : ℝ) * ((6 + 2 * x * √8) ^ (n - 1) - (6 + (2 * x - 2) * √8) ^ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √8) ^ (n - k) *
          (2 ^ (k + 1) * (Nat.lucasBalancingNumber k : ℝ) + 2 * 6 ^ k) *
          Polynomial.aeval x (Polynomial.euler (n - k)) =
      2 * ((6 + 2 * √8 * x) ^ n + (6 + (2 * x - 2) * √8) ^ n)) := by
  have hpos : (0 : ℝ) < 9 * (1 : ℝ) ^ 2 - 1 := by norm_num
  have h1 := section4_case2_corollary1_real hpos.le x n
  have h2 := section4_case2_corollary2_real hpos x n
  have h3 := section4_case2_corollary3_real hpos.le x n
  norm_num [bivLucasBalancing_one_one] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Combined $t = 1$ (Lucas-balancing polynomials `lucasBalancingPoly`) and $y = t = 1$
(Lucas-balancing numbers `Nat.lucasBalancingNumber`, $\delta = \sqrt{8}$) specializations of the
Case 2 Genocchi, Bernoulli, and Euler polynomial convolutions. -/
theorem section4_case2_specializations {y : ℝ} (hy : 0 < 9 * y ^ 2 - 1) (x : ℝ) (n : ℕ) :
    ((∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) *
          (2 ^ (k + 1) * Polynomial.eval y (lucasBalancingPoly ℝ k) + 2 * (6 * y) ^ k) *
          Polynomial.aeval x (Polynomial.genocchi (n - k)) =
      (n : ℝ) * 2 ^ (n + 1) * √(9 * y ^ 2 - 1) *
        ((3 * y + x * √(9 * y ^ 2 - 1)) ^ (n - 1) +
          (3 * y + (x - 1) * √(9 * y ^ 2 - 1)) ^ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - 1)) ^ ((n : ℤ) - k - 1) *
          (2 ^ (k + 1) * Polynomial.eval y (lucasBalancingPoly ℝ k) - 2 * (6 * y) ^ k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : ℝ) *
        ((6 * y + 2 * x * √(9 * y ^ 2 - 1)) ^ (n - 1) -
          (6 * y + (2 * x - 2) * √(9 * y ^ 2 - 1)) ^ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - 1)) ^ (n - k) *
          (2 ^ (k + 1) * Polynomial.eval y (lucasBalancingPoly ℝ k) + 2 * (6 * y) ^ k) *
          Polynomial.aeval x (Polynomial.euler (n - k)) =
      2 *
        ((6 * y + 2 * √(9 * y ^ 2 - 1) * x) ^ n +
          (6 * y + (2 * x - 2) * √(9 * y ^ 2 - 1)) ^ n))) ∧
    ((∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √8) ^ (n - k) *
          (2 ^ (k + 1) * (Nat.lucasBalancingNumber k : ℝ) + 2 * 6 ^ k) *
          Polynomial.aeval x (Polynomial.genocchi (n - k)) =
      (n : ℝ) * 2 ^ (n + 1) * √8 *
        ((3 + x * √8) ^ (n - 1) + (3 + (x - 1) * √8) ^ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √8) ^ ((n : ℤ) - k - 1) *
          (2 ^ (k + 1) * (Nat.lucasBalancingNumber k : ℝ) - 2 * 6 ^ k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : ℝ) * ((6 + 2 * x * √8) ^ (n - 1) - (6 + (2 * x - 2) * √8) ^ (n - 1))) ∧
    (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (2 * √8) ^ (n - k) *
          (2 ^ (k + 1) * (Nat.lucasBalancingNumber k : ℝ) + 2 * 6 ^ k) *
          Polynomial.aeval x (Polynomial.euler (n - k)) =
      2 * ((6 + 2 * √8 * x) ^ n + (6 + (2 * x - 2) * √8) ^ n))) :=
  ⟨section4_case2_lucasBalancingPoly_real hy x n, section4_case2_lucasBalancingNumber_real x n⟩

end Case2BivariateLucasBalancing

end Papers.arxiv_2504_20219

end
