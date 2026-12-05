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

/-!
# Symmetric Function Convolutions with Genocchi, Bernoulli, and Euler Numbers (`arXiv:2504.20219v1`)

This module formalizes Section 3.1 (Theorems 3–9) of Bouzeraib, Boussayoud, and Boulaaras,
*"The new combinatorial identities of symmetric functions"* (`arXiv:2504.20219v1`).

## Main declarations

* `Papers.arxiv_2504_20219.theorem3_unfiltered`, `Papers.arxiv_2504_20219.theorem3`,
  `Papers.arxiv_2504_20219.theorem3_field`: unfiltered and parity-filtered binomial convolutions
  of `symmPhi` and power sums with classical Genocchi numbers.
* `Papers.arxiv_2504_20219.theorem4`, `Papers.arxiv_2504_20219.theorem5`: weighted and
  divided-Genocchi binomial convolutions (`genocchiNumber (m + 2 - k) / (m + 2 - k)`).
* `Papers.arxiv_2504_20219.theorem6_part1_unfiltered`, `Papers.arxiv_2504_20219.theorem6_part1`,
  `Papers.arxiv_2504_20219.theorem6_part1_field`, `Papers.arxiv_2504_20219.theorem6_part2`,
  `Papers.arxiv_2504_20219.theorem6_part2_field`: parity-filtered binomial convolutions of
  `symmPhi` and power sums with classical Bernoulli numbers.
* `Papers.arxiv_2504_20219.theorem7_part1`, `Papers.arxiv_2504_20219.theorem7_part2`,
  `Papers.arxiv_2504_20219.theorem8_part1_divFree`, `Papers.arxiv_2504_20219.theorem8_part1`,
  `Papers.arxiv_2504_20219.theorem8_part2`: weighted and divided-Bernoulli binomial convolutions.
* `Papers.arxiv_2504_20219.theorem9_commRing`, `Papers.arxiv_2504_20219.theorem9`:
  parity-filtered binomial convolutions of `symmPhi` and power sums with classical Euler numbers.

## Source correspondence

- `main.tex` (Section 3.1):
  - Theorem 3 (`\label{th6}`, `\eqref{qxa}`): `theorem3_unfiltered`, `theorem3`, `theorem3_field`
  - Theorem 4: `theorem4`
  - Theorem 5: `theorem5`
  - Theorem 6: `theorem6_part1_unfiltered`, `theorem6_part1`,
    `theorem6_part1_field`, `theorem6_part2`, `theorem6_part2_field`
  - Theorem 7 (`\label{fvd}`, `\eqref{dw}`): `theorem7_part1`, `theorem7_part2`
  - Theorem 8 (`\eqref{wcx}`, `\eqref{qm}`): `theorem8_part1_divFree`, `theorem8_part1`,
    `theorem8_part2`
  - Theorem 9 (`\label{gj}`, `\eqref{sxv}`): `theorem9_commRing`, `theorem9`

## Formalization Notes

- **Section 3.1, Theorem 5** (`main.tex:520`): `main.tex` writes $G_{m-k-2} / (m-k-2)$
  (and $n$ for $m$ in $\binom{n}{k}$ and $n \equiv k [2]$) and a stray $(x_1 - x_2)^2$ factor on
  the right-hand side; the true identity uses $G_{m+2-k} / (m+2-k)$ and right-hand side
  $-2(x_1 + x_2)^m$.
- **Section 3.1, Theorem 7, second identity** (`main.tex:591`, `\eqref{dw}`): `main.tex` omits the
  factor $(1 - 2^{n-k})$ from the summand when substituting $G_{n-k} = 2(1 - 2^{n-k}) B_{n-k}$ and
  prints $-n(1 - n)$ instead of $+n(1 - n)$ on the right-hand side.
- **Section 3.1, Theorem 8** (`main.tex:626–631`, `\eqref{wcx}`, `\eqref{qm}`): `main.tex` writes
  $B_{m-k-2} / (m-k-2)$ instead of $B_{m+2-k} / (m+2-k)$ in both identities, omits parentheses
  around the numerator $2^{m+2} \phi_{m+2}(x_1 + x_2) - 2(x_1 + x_2)^{m+2}$ and writes
  $-2(x_1 + x_2)^m$ for $-(x_1 + x_2)^m$ in `\eqref{wcx}` (which also requires $x_1 \neq x_2$ when
  dividing by $(x_1 - x_2)^2$), and writes $(e_1 + e_2)^m$ for $(x_1 + x_2)^m$ in `\eqref{qm}`.
-/

public section

namespace Papers.arxiv_2504_20219

open Finset Nat

/-! ### Private algebraic, generating-series, and parity helpers -/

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

private lemma mvPoly_X_zero_ne_one :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ≠ MvPolynomial.X 1 := by
  intro h
  have h1 := congrArg (MvPolynomial.eval ![0, 1]) h
  simp at h1

private lemma smul_egf {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) (a : ℕ → R) :
    c • PowerSeries.egf a = PowerSeries.egf (fun n ↦ c * a n) :=
  (PowerSeries.egf_smul c a).symm

private lemma egfSymmPhi_sq {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) :
    egfSymmPhi x₁ x₂ * egfSymmPhi x₁ x₂ =
      PowerSeries.egf (fun k ↦ 2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) := by
  rw [egfSymmPhi_eq]
  have h11 := PowerSeries.exp_mul_exp_eq_exp_add x₁ x₁
  have h22 := PowerSeries.exp_mul_exp_eq_exp_add x₂ x₂
  have h12 := PowerSeries.exp_mul_exp_eq_exp_add x₁ x₂
  have hsum : (PowerSeries.rescale x₁ (PowerSeries.exp R) +
        PowerSeries.rescale x₂ (PowerSeries.exp R)) *
      (PowerSeries.rescale x₁ (PowerSeries.exp R) +
        PowerSeries.rescale x₂ (PowerSeries.exp R)) =
      PowerSeries.rescale (x₁ + x₁) (PowerSeries.exp R) +
        PowerSeries.rescale (x₂ + x₂) (PowerSeries.exp R) +
        2 * PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) := by
    linear_combination h11 + h22 + 2 * h12
  rw [hsum, rescale_exp_eq_egf, rescale_exp_eq_egf, rescale_exp_eq_egf]
  ext n
  rw [map_add, map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_egf, PowerSeries.coeff_egf,
    PowerSeries.coeff_egf, PowerSeries.coeff_egf, symmPhi_def, ← two_mul x₁, ← two_mul x₂]
  ring

private lemma sub_sq_smul_egfSymmS_sq {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) :
    (x₁ - x₂) ^ 2 • (egfSymmS x₁ x₂ * egfSymmS x₁ x₂) =
      PowerSeries.egf (fun k ↦ 2 ^ k * symmPhi x₁ x₂ k - 2 * (x₁ + x₂) ^ k) := by
  have hmul : (x₁ - x₂) ^ 2 • (egfSymmS x₁ x₂ * egfSymmS x₁ x₂) =
      ((x₁ - x₂) • egfSymmS x₁ x₂) * ((x₁ - x₂) • egfSymmS x₁ x₂) := by
    rw [smul_mul_smul_comm, sq]
  rw [hmul, sub_smul_egfSymmS]
  have h11 := PowerSeries.exp_mul_exp_eq_exp_add x₁ x₁
  have h22 := PowerSeries.exp_mul_exp_eq_exp_add x₂ x₂
  have h12 := PowerSeries.exp_mul_exp_eq_exp_add x₁ x₂
  have hdiff : (PowerSeries.rescale x₁ (PowerSeries.exp R) -
        PowerSeries.rescale x₂ (PowerSeries.exp R)) *
      (PowerSeries.rescale x₁ (PowerSeries.exp R) -
        PowerSeries.rescale x₂ (PowerSeries.exp R)) =
      PowerSeries.rescale (x₁ + x₁) (PowerSeries.exp R) +
        PowerSeries.rescale (x₂ + x₂) (PowerSeries.exp R) -
        2 * PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) := by
    linear_combination h11 + h22 - 2 * h12
  rw [hdiff, rescale_exp_eq_egf, rescale_exp_eq_egf, rescale_exp_eq_egf]
  ext n
  rw [map_sub, map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_egf, PowerSeries.coeff_egf,
    PowerSeries.coeff_egf, PowerSeries.coeff_egf, symmPhi_def, ← two_mul x₁, ← two_mul x₂]
  ring

private lemma egf_genocchi (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.genocchi R =
      PowerSeries.egf (fun n ↦ algebraMap ℚ R (genocchiNumber n)) := by
  ext n
  rw [PowerSeries.coeff_genocchi, PowerSeries.coeff_egf, ← map_mul, div_eq_inv_mul, one_div]

private lemma egf_bernoulli (R : Type*) [CommRing R] [Algebra ℚ R] :
    bernoulliPowerSeries R =
      PowerSeries.egf (fun n ↦ algebraMap ℚ R (_root_.bernoulli n)) := by
  ext n
  rw [bernoulliPowerSeries, PowerSeries.coeff_mk, PowerSeries.coeff_egf, ← map_mul,
    div_eq_inv_mul, one_div]

private lemma egf_euler (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.euler R = PowerSeries.egf (fun n ↦ algebraMap ℚ R (eulerNumber n)) := by
  ext n
  rw [PowerSeries.coeff_euler, PowerSeries.coeff_egf, ← map_mul, div_eq_inv_mul, one_div]

private lemma derivative_rescale {R : Type*} [CommRing R] (c : R) (f : PowerSeries R) :
    PowerSeries.derivative (PowerSeries.rescale c f) =
      PowerSeries.C c * PowerSeries.rescale c (PowerSeries.derivative f) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
     PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, pow_succ]
  ring

private lemma inv_factorial_eq_succ_mul {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ) :
    algebraMap ℚ R (1 / (m.factorial : ℚ)) =
      algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) * ((m + 1 : ℕ) : R) := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 1
  have hm1 : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ m
  have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [hm1]
  field_simp

private lemma X_mul_derivative_egf_sub {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R) :
    PowerSeries.X * PowerSeries.derivative (PowerSeries.egf a) - PowerSeries.egf a =
      PowerSeries.egf (fun n ↦ (((n : ℤ) - 1 : ℤ) : R) * a n) := by
  ext n
  cases n with
  | zero =>
    rw [map_sub, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_egf]
    simp
  | succ m =>
    rw [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_egf, PowerSeries.coeff_egf]
    push_cast
    ring

private lemma X_mul_rescale_exp_eq_egf {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) :
    PowerSeries.X * PowerSeries.rescale c (PowerSeries.exp R) =
      PowerSeries.egf (fun n ↦ (n : R) * c ^ (n - 1)) := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_egf]
    simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      PowerSeries.coeff_egf, Nat.add_sub_cancel, inv_factorial_eq_succ_mul m]
    ring

private lemma X_sq_mul_rescale_exp_eq_egf {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) :
    PowerSeries.X ^ 2 * PowerSeries.rescale c (PowerSeries.exp R) =
      PowerSeries.egf (fun n ↦ (n : R) * ((n : R) - 1) * c ^ (n - 2)) := by
  ext n
  rcases n with _ | _ | m
  · rw [sq, mul_assoc, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_egf]
    simp
  · rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_egf]
    simp
  · have hsub : m + 1 + 1 - 2 = m := by omega
    have hadd : m + 1 + 1 = m + 2 := by omega
    rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_egf, hsub, hadd,
      inv_factorial_eq_succ_mul m, inv_factorial_eq_succ_mul (m + 1)]
    push_cast
    ring

private lemma rescale_exp_mul_sub_one_sq {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) :
    PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
        (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) - 1) ^ 2 =
      PowerSeries.egf (fun k ↦ 2 ^ k * symmPhi x₁ x₂ k - 2 * (x₁ + x₂) ^ k) := by
  have h1 : PowerSeries.rescale x₂ (PowerSeries.exp R) *
      (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) - 1) =
      (x₁ - x₂) • egfSymmS x₁ x₂ := by
    rw [sub_smul_egfSymmS, mul_sub, mul_one, PowerSeries.exp_mul_exp_eq_exp_add,
      add_sub_cancel]
  calc
    PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
        (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) - 1) ^ 2
        = (PowerSeries.rescale x₂ (PowerSeries.exp R) *
            (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) - 1)) ^ 2 := by
          rw [two_mul, ← PowerSeries.exp_mul_exp_eq_exp_add]
          ring
    _ = ((x₁ - x₂) • egfSymmS x₁ x₂) ^ 2 := by rw [h1]
    _ = (x₁ - x₂) ^ 2 • (egfSymmS x₁ x₂ * egfSymmS x₁ x₂) := by
          rw [sq, sq, smul_mul_smul_comm]
    _ = PowerSeries.egf (fun k ↦ 2 ^ k * symmPhi x₁ x₂ k - 2 * (x₁ + x₂) ^ k) :=
          sub_sq_smul_egfSymmS_sq x₁ x₂

private lemma rescale_exp_mul_add_one_sq {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) :
    PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
        (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) + 1) ^ 2 =
      PowerSeries.egf (fun k ↦ 2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) := by
  have h1 : PowerSeries.rescale x₂ (PowerSeries.exp R) *
      (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) + 1) =
      egfSymmPhi x₁ x₂ := by
    rw [egfSymmPhi_eq, mul_add, mul_one, PowerSeries.exp_mul_exp_eq_exp_add, add_sub_cancel]
  calc
    PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
        (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) + 1) ^ 2
        = (PowerSeries.rescale x₂ (PowerSeries.exp R) *
            (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) + 1)) ^ 2 := by
          rw [two_mul, ← PowerSeries.exp_mul_exp_eq_exp_add]
          ring
    _ = egfSymmPhi x₁ x₂ * egfSymmPhi x₁ x₂ := by rw [h1, sq]
    _ = PowerSeries.egf (fun k ↦ 2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) :=
          egfSymmPhi_sq x₁ x₂

private lemma derivative_identity_of_mul_eq {R : Type*} [CommRing R] [Algebra ℚ R] (d c a : R)
    (G : PowerSeries R)
    (h1 : (PowerSeries.rescale d (PowerSeries.exp R) + PowerSeries.C c) * G =
      PowerSeries.C a * PowerSeries.X) :
    (PowerSeries.rescale d (PowerSeries.exp R) + PowerSeries.C c) ^ 2 *
        (PowerSeries.X * PowerSeries.derivative G - G) =
      -PowerSeries.C (d * a) * PowerSeries.X ^ 2 * PowerSeries.rescale d (PowerSeries.exp R) := by
  set E := PowerSeries.rescale d (PowerSeries.exp R)
  have hderiv := congr_arg (PowerSeries.derivative (R := R)) h1
  rw [Derivation.leibniz, map_add, PowerSeries.derivative_C, add_zero, derivative_rescale,
    PowerSeries.derivative_exp, Derivation.leibniz, PowerSeries.derivative_C,
    PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, smul_zero,
    add_zero] at hderiv
  have h2 : PowerSeries.C d * E * G + (E + PowerSeries.C c) * PowerSeries.derivative G =
      PowerSeries.C a := by
    simpa [E, add_comm, mul_comm, mul_assoc] using hderiv
  have h3 : (E + PowerSeries.C c) ^ 2 * (PowerSeries.X * PowerSeries.derivative G - G) +
      PowerSeries.C d * PowerSeries.C a * PowerSeries.X ^ 2 * E = 0 := by
    linear_combination (E + PowerSeries.C c) * PowerSeries.X * h2 -
      (E + PowerSeries.C c + PowerSeries.C d * PowerSeries.X * E) * h1
  rw [← map_mul, ← eq_neg_iff_add_eq_zero] at h3
  simpa [E, neg_mul, mul_assoc] using h3

private lemma not_modEq_two_iff_odd_sub {n k : ℕ} (hkn : k ≤ n) :
    ¬ (n ≡ k [MOD 2]) ↔ Odd (n - k) := by
  rw [Nat.ModEq, Nat.odd_iff]
  omega

private lemma sum_filter_modEq_succ {R : Type*} [AddCommMonoid R] (m : ℕ) (f : ℕ → R)
    (hodd : ∀ k < m, Odd (m + 1 - k) → f k = 0) :
    ∑ k ∈ range (m + 2), f k =
      (∑ k ∈ (range (m + 2)).filter (fun k ↦ m + 1 ≡ k [MOD 2]), f k) + f m := by
  rw [← Finset.sum_filter_add_sum_filter_not (range (m + 2)) (fun k ↦ m + 1 ≡ k [MOD 2])]
  congr 1
  refine Finset.sum_eq_single m (fun k hk hkm ↦ ?_) (fun hm ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_range] at hk
    have hlt : k < m := by
      rcases eq_or_ne k (m + 1) with rfl | hk1
      · exact False.elim (hk.2 Nat.ModEq.rfl)
      · omega
    exact hodd k hlt ((not_modEq_two_iff_odd_sub (by omega)).mp hk.2)
  · exact False.elim (hm (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by rw [Nat.ModEq]; omega⟩))

private lemma choose_add_two_mul_rat {m k : ℕ} (hk : k ≤ m) :
    ((m + 2).choose k : ℚ) * (((m + 2 : ℤ) - (k : ℤ) - 1 : ℤ) : ℚ) =
      ((m + 2 : ℚ) * (m + 1 : ℚ) * (m.choose k : ℚ)) / ((m + 2 - k : ℕ) : ℚ) := by
  have hnat : (m + 2).choose k * (m + 1 - k) * (m + 2 - k) =
      (m + 2) * (m + 1) * m.choose k := by
    have hpos : 0 < k ! * (m - k)! := Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (m - k))
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    have hfac : (m + 2 - k)! = (m + 2 - k) * (m + 1 - k) * (m - k)! := by
      have h1 : m + 2 - k = (m - k + 1) + 1 := by omega
      have h2 : m - k + 1 = m + 1 - k := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ, ← h1, h2]
      ring
    have hc1 : (m + 2).choose k * (k ! * (m + 2 - k)!) = (m + 2)! := by
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial (by omega)
    have hc2 : m.choose k * (k ! * (m - k)!) = m ! := by
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hk
    calc
      (m + 2).choose k * (m + 1 - k) * (m + 2 - k) * (k ! * (m - k)!)
          = (m + 2).choose k * (k ! * ((m + 2 - k) * (m + 1 - k) * (m - k)!)) := by ring
      _ = (m + 2).choose k * (k ! * (m + 2 - k)!) := by rw [hfac]
      _ = (m + 2)! := hc1
      _ = (m + 2) * (m + 1) * m ! := by rw [Nat.factorial_succ, Nat.factorial_succ]; ring
      _ = (m + 2) * (m + 1) * (m.choose k * (k ! * (m - k)!)) := by rw [hc2]
      _ = (m + 2) * (m + 1) * m.choose k * (k ! * (m - k)!) := by ring
  have hcast : ((m + 2).choose k : ℚ) * ((m + 1 - k : ℕ) : ℚ) * ((m + 2 - k : ℕ) : ℚ) =
      (m + 2 : ℚ) * (m + 1 : ℚ) * (m.choose k : ℚ) := by
    exact_mod_cast hnat
  have hne : ((m + 2 - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hint : (((m + 2 : ℤ) - (k : ℤ) - 1 : ℤ) : ℚ) = ((m + 1 - k : ℕ) : ℚ) := by
    have h1 : (m + 2 : ℤ) - (k : ℤ) - 1 = ((m + 1 - k : ℕ) : ℤ) := by omega
    rw [h1, Int.cast_natCast]
  rw [hint, eq_div_iff hne]
  exact hcast

private lemma sum_add_two_weighted_eq {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) (m : ℕ)
    (Φ : ℕ → R) (a : ℕ → ℚ) (ha_odd : ∀ j : ℕ, Odd j → 1 < j → a j = 0) :
    ∑ k ∈ range (m + 3),
        ((m + 2).choose k : R) * (x₁ - x₂) ^ (m + 2 - k) * ((m + 2 : ℤ) - k - 1 : ℤ) *
          Φ k * algebraMap ℚ R (a (m + 2 - k)) =
      (x₁ - x₂) ^ 2 * ((m : R) + 2) * ((m : R) + 1) *
        (∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
          (m.choose k : R) * (x₁ - x₂) ^ (m - k) *
            algebraMap ℚ R (a (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) * Φ k) -
        Φ (m + 2) * algebraMap ℚ R (a 0) := by
  rw [sum_range_succ, sum_range_succ]
  have hm1 : ((m + 2).choose (m + 1) : R) * (x₁ - x₂) ^ (m + 2 - (m + 1)) *
      (((m + 2 : ℤ) - ((m + 1 : ℕ) : ℤ) - 1 : ℤ) : R) *
      Φ (m + 1) * algebraMap ℚ R (a (m + 2 - (m + 1))) = 0 := by
    have hz : ((m + 2 : ℤ) - ((m + 1 : ℕ) : ℤ) - 1 : ℤ) = 0 := by omega
    rw [hz, Int.cast_zero, mul_zero, zero_mul, zero_mul]
  have hm2 : ((m + 2).choose (m + 2) : R) * (x₁ - x₂) ^ (m + 2 - (m + 2)) *
      (((m + 2 : ℤ) - ((m + 2 : ℕ) : ℤ) - 1 : ℤ) : R) *
      Φ (m + 2) * algebraMap ℚ R (a (m + 2 - (m + 2))) =
      -(Φ (m + 2) * algebraMap ℚ R (a 0)) := by
    have hneg : ((m + 2 : ℤ) - ((m + 2 : ℕ) : ℤ) - 1 : ℤ) = -1 := by omega
    rw [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, one_mul, hneg,
      Int.cast_neg, Int.cast_one]
    ring
  rw [hm1, add_zero, hm2, ← sub_eq_add_neg]
  congr 1
  have hfilt :
      (∑ k ∈ range (m + 1),
        ((m + 2).choose k : R) * (x₁ - x₂) ^ (m + 2 - k) *
          (((m + 2 : ℤ) - (k : ℤ) - 1 : ℤ) : R) * Φ k * algebraMap ℚ R (a (m + 2 - k))) =
      ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        ((m + 2).choose k : R) * (x₁ - x₂) ^ (m + 2 - k) *
          (((m + 2 : ℤ) - (k : ℤ) - 1 : ℤ) : R) * Φ k * algebraMap ℚ R (a (m + 2 - k)) := by
    symm
    refine Finset.sum_filter_of_ne fun k hk hne ↦ ?_
    by_contra hnot
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hodd_mk : Odd (m - k) := (not_modEq_two_iff_odd_sub hkm).mp hnot
    have hodd_m2k : Odd (m + 2 - k) := by
      rcases hodd_mk with ⟨j, hj⟩
      exact ⟨j + 1, by omega⟩
    have ha0 : a (m + 2 - k) = 0 := ha_odd (m + 2 - k) hodd_m2k (by omega)
    exact hne (by simp [ha0])
  rw [hfilt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
  have hpow : (x₁ - x₂) ^ (m + 2 - k) = (x₁ - x₂) ^ 2 * (x₁ - x₂) ^ (m - k) := by
    rw [← pow_add, show 2 + (m - k) = m + 2 - k by omega]
  have hrat : ((m + 2).choose k : R) * (((m + 2 : ℤ) - (k : ℤ) - 1 : ℤ) : R) *
      algebraMap ℚ R (a (m + 2 - k)) =
      ((m : R) + 2) * ((m : R) + 1) * (m.choose k : R) *
        algebraMap ℚ R (a (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) := by
    have hq : ((m + 2).choose k : ℚ) * (((m + 2 : ℤ) - (k : ℤ) - 1 : ℤ) : ℚ) *
        a (m + 2 - k) =
        ((m : ℚ) + 2) * ((m : ℚ) + 1) * (m.choose k : ℚ) *
          (a (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) := by
      rw [choose_add_two_mul_rat hkm]
      ring
    have hq' := congr_arg (algebraMap ℚ R) hq
    simpa only [map_mul, map_add, map_one, map_natCast, map_intCast, map_ofNat] using hq'
  calc
    ((m + 2).choose k : R) * (x₁ - x₂) ^ (m + 2 - k) * (((m + 2 : ℤ) - (k : ℤ) - 1 : ℤ) : R) *
        Φ k * algebraMap ℚ R (a (m + 2 - k))
        = (x₁ - x₂) ^ (m + 2 - k) * Φ k *
            (((m + 2).choose k : R) * (((m + 2 : ℤ) - (k : ℤ) - 1 : ℤ) : R) *
              algebraMap ℚ R (a (m + 2 - k))) := by ring
    _ = ((x₁ - x₂) ^ 2 * (x₁ - x₂) ^ (m - k)) * Φ k *
          (((m : R) + 2) * ((m : R) + 1) * (m.choose k : R) *
            algebraMap ℚ R (a (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ))) := by rw [hpow, hrat]
    _ = (x₁ - x₂) ^ 2 * ((m : R) + 2) * ((m : R) + 1) *
          ((m.choose k : R) * (x₁ - x₂) ^ (m - k) *
            algebraMap ℚ R (a (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) * Φ k) := by ring

private lemma rescale_exp_add_one_mul_genocchi {R : Type*} [CommRing R] [Algebra ℚ R] (d : R) :
    (PowerSeries.rescale d (PowerSeries.exp R) + 1) *
      PowerSeries.rescale d (PowerSeries.genocchi R) =
      PowerSeries.C (2 * d) * PowerSeries.X := by
  have h0 := congr_arg (PowerSeries.rescale d) (PowerSeries.exp_add_one_mul_genocchi R)
  rw [map_mul, map_add, map_one, two_smul, map_add, PowerSeries.rescale_X, ← add_mul,
    ← map_add, ← two_mul] at h0
  exact h0

private lemma rescale_exp_sub_one_mul_bernoulli {R : Type*} [CommRing R] [Algebra ℚ R] (d : R) :
    (PowerSeries.rescale d (PowerSeries.exp R) - 1) *
      PowerSeries.rescale d (bernoulliPowerSeries R) =
      PowerSeries.C d * PowerSeries.X := by
  have h0 := congr_arg (PowerSeries.rescale d) (bernoulliPowerSeries_mul_exp_sub_one R)
  rw [map_mul, map_sub, map_one, PowerSeries.rescale_X, mul_comm] at h0
  exact h0

private lemma rescale_cosh {R : Type*} [CommRing R] [Algebra ℚ R] (d : R) :
    2 * PowerSeries.rescale d (PowerSeries.cosh R) =
      PowerSeries.rescale d (PowerSeries.exp R) + PowerSeries.rescale (-d) (PowerSeries.exp R) := by
  ext n
  rw [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_cosh,
    map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    ← neg_one_mul d, mul_pow]
  rcases Nat.even_or_odd n with heven | hodd
  · rw [ite_eq_left heven, heven.neg_one_pow, one_mul]
    ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), mul_zero, hodd.neg_one_pow, neg_one_mul]
    ring

private lemma rescale_two_mul_exp_mul_sub {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) :
    PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
        PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) =
      PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) := by
  rw [PowerSeries.exp_mul_exp_eq_exp_add, show 2 * x₂ + (x₁ - x₂) = x₁ + x₂ by ring]

private lemma weighted_derivative_egf_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (x₁ x₂ c a : R) (G : PowerSeries R)
    (h1 : (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) + PowerSeries.C c) * G =
      PowerSeries.C a * PowerSeries.X) :
    PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
        (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) + PowerSeries.C c) ^ 2 *
        (PowerSeries.X * PowerSeries.derivative G - G) =
      PowerSeries.egf (fun m ↦
        -(x₁ - x₂) * a * (m : R) * ((m : R) - 1) * (x₁ + x₂) ^ (m - 2)) := by
  have hderiv := derivative_identity_of_mul_eq (x₁ - x₂) c a G h1
  calc
    PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
        (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) + PowerSeries.C c) ^ 2 *
        (PowerSeries.X * PowerSeries.derivative G - G)
        = PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
            ((PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) + PowerSeries.C c) ^ 2 *
              (PowerSeries.X * PowerSeries.derivative G - G)) := by ring
    _ = PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
          (-PowerSeries.C ((x₁ - x₂) * a) * PowerSeries.X ^ 2 *
            PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R)) := by rw [hderiv]
    _ = -PowerSeries.C ((x₁ - x₂) * a) * PowerSeries.X ^ 2 *
          (PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
            PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R)) := by ring
    _ = -PowerSeries.C ((x₁ - x₂) * a) *
          (PowerSeries.X ^ 2 * PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R)) := by
        rw [rescale_two_mul_exp_mul_sub]; ring
    _ = PowerSeries.egf (fun m ↦
          -(x₁ - x₂) * a * (m : R) * ((m : R) - 1) * (x₁ + x₂) ^ (m - 2)) := by
        rw [X_sq_mul_rescale_exp_eq_egf, neg_mul, ← PowerSeries.smul_eq_C_mul, ← neg_smul,
          smul_egf]
        ext m
        rw [PowerSeries.coeff_egf, PowerSeries.coeff_egf]
        ring

end Helpers

/-! ### Section 3.1: Theorems 3–9 (`\label{th6}`–`\label{gj}`) -/

section Theorems

/-- Unfiltered binomial convolution of `symmPhi` and power sums with Genocchi numbers. -/
theorem theorem3_unfiltered {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) * (x₁ - x₂) ^ (n - k) *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
          algebraMap ℚ R (genocchiNumber (n - k)) =
      2 * (n : R) * (x₁ - x₂) * ((x₁ + x₂) ^ (n - 1) + (2 * x₂) ^ (n - 1)) := by
  have hg := rescale_exp_add_one_mul_genocchi (x₁ - x₂)
  have hprod :
      PowerSeries.egf (fun k ↦ 2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
        PowerSeries.egf (fun m ↦ (x₁ - x₂) ^ m * algebraMap ℚ R (genocchiNumber m)) =
      PowerSeries.egf (fun m ↦
        2 * (m : R) * (x₁ - x₂) * ((x₁ + x₂) ^ (m - 1) + (2 * x₂) ^ (m - 1))) := by
    rw [← rescale_exp_mul_add_one_sq x₁ x₂, ← rescale_egf, ← egf_genocchi]
    have hleft :
        PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
            (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) + 1) ^ 2 *
            PowerSeries.rescale (x₁ - x₂) (PowerSeries.genocchi R) =
          PowerSeries.C (2 * (x₁ - x₂)) * PowerSeries.X *
            (PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) +
              PowerSeries.rescale (2 * x₂) (PowerSeries.exp R)) := by
      calc
        PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
            (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) + 1) ^ 2 *
            PowerSeries.rescale (x₁ - x₂) (PowerSeries.genocchi R)
            = PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
                (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) + 1) *
                ((PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) + 1) *
                  PowerSeries.rescale (x₁ - x₂) (PowerSeries.genocchi R)) := by ring
        _ = PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
              (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) + 1) *
              (PowerSeries.C (2 * (x₁ - x₂)) * PowerSeries.X) := by rw [hg]
        _ = PowerSeries.C (2 * (x₁ - x₂)) * PowerSeries.X *
              (PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
                PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) +
                PowerSeries.rescale (2 * x₂) (PowerSeries.exp R)) := by ring
        _ = PowerSeries.C (2 * (x₁ - x₂)) * PowerSeries.X *
              (PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) +
                PowerSeries.rescale (2 * x₂) (PowerSeries.exp R)) := by
            rw [rescale_two_mul_exp_mul_sub]
    rw [hleft, mul_add, mul_assoc (PowerSeries.C (2 * (x₁ - x₂))),
      mul_assoc (PowerSeries.C (2 * (x₁ - x₂))), X_mul_rescale_exp_eq_egf,
      X_mul_rescale_exp_eq_egf, ← PowerSeries.smul_eq_C_mul, ← PowerSeries.smul_eq_C_mul,
      smul_egf, smul_egf]
    ext m
    rw [map_add, PowerSeries.coeff_egf, PowerSeries.coeff_egf, PowerSeries.coeff_egf]
    ring
  have hsum := sum_choose_eq_of_egf_mul_eq hprod n
  rw [← hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Parity-filtered binomial convolution of `symmPhi` and power sums with Genocchi numbers for
$n \ge 1$. -/
theorem theorem3 {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * (x₁ - x₂) ^ (n - k) *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
          algebraMap ℚ R (genocchiNumber (n - k)) =
      -(n : R) * 2 ^ (n - 1) * (x₁ - x₂) ^ 2 * symmS x₁ x₂ ((n : ℤ) - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let f : ℕ → R := fun k ↦
    ((m + 1).choose k : R) * (x₁ - x₂) ^ (m + 1 - k) *
      (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
      algebraMap ℚ R (genocchiNumber (m + 1 - k))
  have hunf := theorem3_unfiltered x₁ x₂ (m + 1)
  have hsplit : ∑ k ∈ range (m + 2), f k =
      (∑ k ∈ (range (m + 2)).filter (fun k ↦ m + 1 ≡ k [MOD 2]), f k) + f m :=
    sum_filter_modEq_succ m f fun k hk hodd ↦ by
      have hg0 : genocchiNumber (m + 1 - k) = 0 :=
        genocchiNumber_eq_zero_of_odd hodd (by omega)
      simp [f, hg0]
  have hfm : f m = ((m : R) + 1) * (x₁ - x₂) *
      (2 ^ m * symmPhi x₁ x₂ m + 2 * (x₁ + x₂) ^ m) := by
    simp [f]
  have hphi := symmPhi_sub_sub_mul_symmS x₁ x₂ m
  have hsub : ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 := by omega
  rw [Nat.add_sub_cancel, hsub]
  change ∑ k ∈ (range (m + 2)).filter (fun k ↦ m + 1 ≡ k [MOD 2]), f k =
    -((m + 1 : ℕ) : R) * 2 ^ m * (x₁ - x₂) ^ 2 * symmS x₁ x₂ ((m : ℤ) - 1)
  have hunf' : ∑ k ∈ range (m + 2), f k =
      2 * ((m : R) + 1) * (x₁ - x₂) * ((x₁ + x₂) ^ m + (2 * x₂) ^ m) := by
    simpa [f] using hunf
  have h2x2 : (2 * x₂) ^ m = 2 ^ m * x₂ ^ m := mul_pow 2 x₂ m
  push_cast
  linear_combination hunf' - hsplit - hfm -
    ((m : R) + 1) * 2 ^ m * (x₁ - x₂) * hphi -
    ((m : R) + 1) * (x₁ - x₂) * h2x2

/-- Field form of `theorem3`, valid for all $n \in \mathbb{N}$ via integer powers of $2$. -/
theorem theorem3_field {K : Type*} [Field K] [CharZero K] (x₁ x₂ : K) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : K) * (x₁ - x₂) ^ (n - k) *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
          algebraMap ℚ K (genocchiNumber (n - k)) =
      -(n : K) * (2 : K) ^ ((n : ℤ) - 1) * (x₁ - x₂) ^ 2 * symmS x₁ x₂ ((n : ℤ) - 2) := by
  cases n with
  | zero => simp [Finset.filter_singleton, Nat.ModEq.rfl]
  | succ m =>
    have h := theorem3 x₁ x₂ (by omega : 1 ≤ m + 1)
    have hexp : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hexp, zpow_natCast]
    simpa [Nat.add_sub_cancel] using h

/-- Weighted binomial convolution with factor $(n - k - 1)$ and Genocchi numbers. -/
theorem theorem4 {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) * (x₁ - x₂) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
          algebraMap ℚ R (genocchiNumber (n - k)) =
      -2 * (n : R) * ((n : R) - 1) * (x₁ - x₂) ^ 2 * (x₁ + x₂) ^ (n - 2) := by
  have hg := rescale_exp_add_one_mul_genocchi (x₁ - x₂)
  rw [← map_one PowerSeries.C] at hg
  have hw := weighted_derivative_egf_eq x₁ x₂ 1 (2 * (x₁ - x₂))
    (PowerSeries.rescale (x₁ - x₂) (PowerSeries.genocchi R)) hg
  rw [map_one] at hw
  have hprod :
      PowerSeries.egf (fun k ↦ 2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
        PowerSeries.egf (fun m ↦ (((m : ℤ) - 1 : ℤ) : R) *
          ((x₁ - x₂) ^ m * algebraMap ℚ R (genocchiNumber m))) =
      PowerSeries.egf (fun m ↦
        -2 * (m : R) * ((m : R) - 1) * (x₁ - x₂) ^ 2 * (x₁ + x₂) ^ (m - 2)) := by
    rw [← rescale_exp_mul_add_one_sq x₁ x₂, ← X_mul_derivative_egf_sub, ← rescale_egf,
      ← egf_genocchi, hw]
    ext m
    rw [PowerSeries.coeff_egf, PowerSeries.coeff_egf]
    ring
  have hsum := sum_choose_eq_of_egf_mul_eq hprod n
  rw [← hsum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hint : ((((n - k : ℕ) : ℤ) - 1 : ℤ) : R) = (((n : ℤ) - (k : ℤ) - 1 : ℤ) : R) := by
    rw [Nat.cast_sub (mem_range_succ_iff.mp hk)]
  rw [hint]
  ring

private lemma theorem5_generic (m : ℕ) :
    let x₁ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let x₂ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : MvPolynomial (Fin 2) ℚ) * (x₁ - x₂) ^ (m - k) *
          algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
            (genocchiNumber (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) =
      -2 * (x₁ + x₂) ^ m := by
  intro x₁ x₂
  have h4 := theorem4 x₁ x₂ (m + 2)
  have hw := sum_add_two_weighted_eq x₁ x₂ m
    (fun k ↦ 2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) genocchiNumber
    (fun j hj1 hj2 ↦ genocchiNumber_eq_zero_of_odd hj1 hj2)
  rw [genocchiNumber_zero, map_zero, mul_zero, sub_zero] at hw
  have hrhs : -2 * ((m + 2 : ℕ) : MvPolynomial (Fin 2) ℚ) *
      (((m + 2 : ℕ) : MvPolynomial (Fin 2) ℚ) - 1) * (x₁ - x₂) ^ 2 *
      (x₁ + x₂) ^ (m + 2 - 2) =
      ((x₁ - x₂) ^ 2 * ((m : MvPolynomial (Fin 2) ℚ) + 2) *
        ((m : MvPolynomial (Fin 2) ℚ) + 1)) * (-2 * (x₁ + x₂) ^ m) := by
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  have hmul_eq :
      ((x₁ - x₂) ^ 2 * ((m : MvPolynomial (Fin 2) ℚ) + 2) *
        ((m : MvPolynomial (Fin 2) ℚ) + 1)) *
        (∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
          (m.choose k : MvPolynomial (Fin 2) ℚ) * (x₁ - x₂) ^ (m - k) *
            algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
              (genocchiNumber (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
            (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k)) =
      ((x₁ - x₂) ^ 2 * ((m : MvPolynomial (Fin 2) ℚ) + 2) *
        ((m : MvPolynomial (Fin 2) ℚ) + 1)) * (-2 * (x₁ + x₂) ^ m) := by
    calc
      ((x₁ - x₂) ^ 2 * ((m : MvPolynomial (Fin 2) ℚ) + 2) *
          ((m : MvPolynomial (Fin 2) ℚ) + 1)) *
          (∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
            (m.choose k : MvPolynomial (Fin 2) ℚ) * (x₁ - x₂) ^ (m - k) *
              algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
                (genocchiNumber (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
              (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k))
          = ∑ k ∈ range (m + 3),
              ((m + 2).choose k : MvPolynomial (Fin 2) ℚ) * (x₁ - x₂) ^ (m + 2 - k) *
                ((m + 2 : ℤ) - k - 1 : ℤ) *
                (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
                algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (genocchiNumber (m + 2 - k)) := hw.symm
      _ = -2 * ((m + 2 : ℕ) : MvPolynomial (Fin 2) ℚ) *
            (((m + 2 : ℕ) : MvPolynomial (Fin 2) ℚ) - 1) * (x₁ - x₂) ^ 2 *
            (x₁ + x₂) ^ (m + 2 - 2) := h4
      _ = ((x₁ - x₂) ^ 2 * ((m : MvPolynomial (Fin 2) ℚ) + 2) *
            ((m : MvPolynomial (Fin 2) ℚ) + 1)) * (-2 * (x₁ + x₂) ^ m) := hrhs
  have hm2_ne : ((m : MvPolynomial (Fin 2) ℚ) + 2) ≠ 0 := by
    exact_mod_cast (by omega : m + 2 ≠ 0)
  have hm1_ne : ((m : MvPolynomial (Fin 2) ℚ) + 1) ≠ 0 := by
    exact_mod_cast (by omega : m + 1 ≠ 0)
  have hfac_ne : (x₁ - x₂) ^ 2 * ((m : MvPolynomial (Fin 2) ℚ) + 2) *
      ((m : MvPolynomial (Fin 2) ℚ) + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr mvPoly_X_zero_ne_one)) hm2_ne) hm1_ne
  exact mul_left_cancel₀ hfac_ne hmul_eq

/-- Parity-filtered binomial convolution of `symmPhi` and power sums with divided Genocchi numbers
$G_{m+2-k} / (m + 2 - k)$. -/
theorem theorem5 {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : R) * (x₁ - x₂) ^ (m - k) *
          algebraMap ℚ R (genocchiNumber (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) =
      -2 * (x₁ + x₂) ^ m := by
  let f : MvPolynomial (Fin 2) ℚ →+* R := (MvPolynomial.aeval ![x₁, x₂]).toRingHom
  have h := congrArg f (theorem5_generic m)
  have hx0 : f (MvPolynomial.X 0) = x₁ := by simp [f]
  have hx1 : f (MvPolynomial.X 1) = x₂ := by simp [f]
  have hrat : ∀ q : ℚ, f (algebraMap ℚ (MvPolynomial (Fin 2) ℚ) q) = algebraMap ℚ R q :=
    fun q ↦ RingHom.map_rat_algebraMap f q
  simpa only [map_sum, map_mul, map_sub, map_add, map_pow, map_neg, map_natCast, map_ofNat,
    map_symmPhi, hrat, hx0, hx1] using h

/-- Unfiltered binomial convolution of `symmPhi` and power sums with Bernoulli numbers. -/
theorem theorem6_part1_unfiltered {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) * (x₁ - x₂) ^ (n - k) *
          (2 ^ k * symmPhi x₁ x₂ k - 2 * (x₁ + x₂) ^ k) *
          algebraMap ℚ R (_root_.bernoulli (n - k)) =
      (n : R) * (x₁ - x₂) * ((x₁ + x₂) ^ (n - 1) - (2 * x₂) ^ (n - 1)) := by
  have hb := rescale_exp_sub_one_mul_bernoulli (x₁ - x₂)
  have hprod :
      PowerSeries.egf (fun k ↦ 2 ^ k * symmPhi x₁ x₂ k - 2 * (x₁ + x₂) ^ k) *
        PowerSeries.egf (fun m ↦ (x₁ - x₂) ^ m * algebraMap ℚ R (_root_.bernoulli m)) =
      PowerSeries.egf
        (fun m ↦ (m : R) * (x₁ - x₂) * ((x₁ + x₂) ^ (m - 1) - (2 * x₂) ^ (m - 1))) := by
    rw [← rescale_exp_mul_sub_one_sq x₁ x₂, ← rescale_egf, ← egf_bernoulli]
    have hleft :
        PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
            (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) - 1) ^ 2 *
            PowerSeries.rescale (x₁ - x₂) (bernoulliPowerSeries R) =
          PowerSeries.C (x₁ - x₂) * PowerSeries.X *
            (PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) -
              PowerSeries.rescale (2 * x₂) (PowerSeries.exp R)) := by
      calc
        PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
            (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) - 1) ^ 2 *
            PowerSeries.rescale (x₁ - x₂) (bernoulliPowerSeries R)
            = PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
                (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) - 1) *
                ((PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) - 1) *
                  PowerSeries.rescale (x₁ - x₂) (bernoulliPowerSeries R)) := by ring
        _ = PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
              (PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) - 1) *
              (PowerSeries.C (x₁ - x₂) * PowerSeries.X) := by rw [hb]
        _ = PowerSeries.C (x₁ - x₂) * PowerSeries.X *
              (PowerSeries.rescale (2 * x₂) (PowerSeries.exp R) *
                PowerSeries.rescale (x₁ - x₂) (PowerSeries.exp R) -
                PowerSeries.rescale (2 * x₂) (PowerSeries.exp R)) := by ring
        _ = PowerSeries.C (x₁ - x₂) * PowerSeries.X *
              (PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) -
                PowerSeries.rescale (2 * x₂) (PowerSeries.exp R)) := by
            rw [rescale_two_mul_exp_mul_sub]
    rw [hleft, mul_sub, mul_assoc (PowerSeries.C (x₁ - x₂)), mul_assoc (PowerSeries.C (x₁ - x₂)),
      X_mul_rescale_exp_eq_egf, X_mul_rescale_exp_eq_egf, ← PowerSeries.smul_eq_C_mul,
      ← PowerSeries.smul_eq_C_mul, smul_egf, smul_egf]
    ext m
    rw [map_sub, PowerSeries.coeff_egf, PowerSeries.coeff_egf, PowerSeries.coeff_egf]
    ring
  have hsum := sum_choose_eq_of_egf_mul_eq hprod n
  rw [← hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Parity-filtered binomial convolution of `symmPhi` and power sums with Bernoulli numbers for
$n \ge 1$ (first identity). -/
theorem theorem6_part1 {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * (x₁ - x₂) ^ (n - k) *
          (2 ^ k * symmPhi x₁ x₂ k - 2 * (x₁ + x₂) ^ k) *
          algebraMap ℚ R (_root_.bernoulli (n - k)) =
      (n : R) * 2 ^ (n - 2) * (x₁ - x₂) ^ 2 * symmS x₁ x₂ ((n : ℤ) - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let f : ℕ → R := fun k ↦
    ((m + 1).choose k : R) * (x₁ - x₂) ^ (m + 1 - k) *
      (2 ^ k * symmPhi x₁ x₂ k - 2 * (x₁ + x₂) ^ k) *
      algebraMap ℚ R (_root_.bernoulli (m + 1 - k))
  have hunf := theorem6_part1_unfiltered x₁ x₂ (m + 1)
  have hsplit : ∑ k ∈ range (m + 2), f k =
      (∑ k ∈ (range (m + 2)).filter (fun k ↦ m + 1 ≡ k [MOD 2]), f k) + f m :=
    sum_filter_modEq_succ m f fun k hk hodd ↦ by
      have hb0 : _root_.bernoulli (m + 1 - k) = 0 :=
        _root_.bernoulli_eq_zero_of_odd hodd (by omega)
      simp [f, hb0]
  have hfm : f m = -((m : R) + 1) * (x₁ - x₂) *
      (2 ^ m * symmPhi x₁ x₂ m - 2 * (x₁ + x₂) ^ m) * algebraMap ℚ R (1 / 2 : ℚ) := by
    simp only [f, Nat.add_sub_cancel_left, Nat.choose_succ_self_right, pow_one,
      _root_.bernoulli_one]
    have hneg : algebraMap ℚ R (-1 / 2 : ℚ) = -algebraMap ℚ R (1 / 2 : ℚ) := by
      rw [← map_neg]
      congr 1
      norm_num
    rw [hneg]
    push_cast
    ring
  have hphi := symmPhi_sub_sub_mul_symmS x₁ x₂ m
  have hphi2 : algebraMap ℚ R (1 / 2 : ℚ) * symmPhi x₁ x₂ m -
      algebraMap ℚ R (1 / 2 : ℚ) * (x₁ - x₂) * symmS x₁ x₂ ((m : ℤ) - 1) = x₂ ^ m := by
    linear_combination (algebraMap ℚ R (1 / 2 : ℚ)) * hphi + x₂ ^ m * (half_mul_two (R := R))
  have hsub : ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 := by omega
  rw [hsub]
  change ∑ k ∈ (range (m + 2)).filter (fun k ↦ m + 1 ≡ k [MOD 2]), f k =
    ((m + 1 : ℕ) : R) * 2 ^ (m + 1 - 2) * (x₁ - x₂) ^ 2 * symmS x₁ x₂ ((m : ℤ) - 1)
  have hunf' : ∑ k ∈ range (m + 2), f k =
      ((m : R) + 1) * (x₁ - x₂) * ((x₁ + x₂) ^ m - (2 * x₂) ^ m) := by
    simpa [f] using hunf
  have hsum_eq : ∑ k ∈ (range (m + 2)).filter (fun k ↦ m + 1 ≡ k [MOD 2]), f k =
      ((m : R) + 1) * (2 ^ m * algebraMap ℚ R (1 / 2 : ℚ)) *
        (x₁ - x₂) ^ 2 * symmS x₁ x₂ ((m : ℤ) - 1) := by
    have h2x2 : (2 * x₂) ^ m = 2 ^ m * x₂ ^ m := mul_pow 2 x₂ m
    have h2sum : 2 * (x₁ + x₂) ^ m * algebraMap ℚ R (1 / 2 : ℚ) = (x₁ + x₂) ^ m := by
      calc
        2 * (x₁ + x₂) ^ m * algebraMap ℚ R (1 / 2 : ℚ)
            = (algebraMap ℚ R (1 / 2 : ℚ) * 2) * (x₁ + x₂) ^ m := by ring
        _ = (x₁ + x₂) ^ m := by rw [half_mul_two, one_mul]
    linear_combination hunf' - hsplit - hfm -
      ((m : R) + 1) * (x₁ - x₂) * h2x2 -
      ((m : R) + 1) * (x₁ - x₂) * h2sum +
      ((m : R) + 1) * 2 ^ m * (x₁ - x₂) * hphi2
  rw [hsum_eq]
  rcases m with _ | k
  · simp
  · have hpow : (2 : R) ^ (k + 1) * algebraMap ℚ R (1 / 2 : ℚ) = 2 ^ (k + 1 + 1 - 2) := by
      rw [show k + 1 + 1 - 2 = k by omega, pow_succ]
      calc
        (2 : R) ^ k * 2 * algebraMap ℚ R (1 / 2 : ℚ)
            = (2 : R) ^ k * (algebraMap ℚ R (1 / 2 : ℚ) * 2) := by ring
        _ = (2 : R) ^ k := by rw [half_mul_two, mul_one]
    rw [hpow]
    push_cast
    ring

/-- Field form of `theorem6_part1`, valid for all $n \in \mathbb{N}$ via integer powers of $2$. -/
theorem theorem6_part1_field {K : Type*} [Field K] [CharZero K] (x₁ x₂ : K) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : K) * (x₁ - x₂) ^ (n - k) *
          (2 ^ k * symmPhi x₁ x₂ k - 2 * (x₁ + x₂) ^ k) *
          algebraMap ℚ K (_root_.bernoulli (n - k)) =
      (n : K) * (2 : K) ^ ((n : ℤ) - 2) * (x₁ - x₂) ^ 2 * symmS x₁ x₂ ((n : ℤ) - 2) := by
  rcases lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    simp [Finset.filter_singleton, Nat.ModEq.rfl]
  · simpa using theorem6_part1 x₁ x₂ le_rfl
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have h := theorem6_part1 x₁ x₂ (by omega : 1 ≤ k + 2)
    have hexp : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
    rw [hexp, zpow_natCast]
    simpa [show k + 2 - 2 = k by omega] using h

/-- Parity-filtered binomial convolution of `symmPhi` and power sums with Bernoulli numbers for
$n \ge 1$ (second identity). -/
theorem theorem6_part2 {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * (x₁ - x₂) ^ (n - k) * (1 - 2 ^ (n - k)) *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
          algebraMap ℚ R (_root_.bernoulli (n - k)) =
      -(n : R) * 2 ^ (n - 2) * (x₁ - x₂) ^ 2 * symmS x₁ x₂ ((n : ℤ) - 2) := by
  refine eq_of_two_mul_eq ?_
  rw [Finset.mul_sum]
  have hlhs :
      (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        2 * ((n.choose k : R) * (x₁ - x₂) ^ (n - k) * (1 - 2 ^ (n - k)) *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
          algebraMap ℚ R (_root_.bernoulli (n - k)))) =
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * (x₁ - x₂) ^ (n - k) *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
          algebraMap ℚ R (genocchiNumber (n - k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [genocchiNumber_eq_mul_bernoulli]
    simp only [map_mul, map_sub, map_one, map_pow, map_ofNat]
    ring
  rw [hlhs, theorem3 x₁ x₂ hn]
  rcases lt_trichotomy n 1 with hn0 | rfl | hn2
  · omega
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, pow_succ]
    ring

/-- Field form of `theorem6_part2`, valid for all $n \in \mathbb{N}$ via integer powers of $2$. -/
theorem theorem6_part2_field {K : Type*} [Field K] [CharZero K] (x₁ x₂ : K) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : K) * (x₁ - x₂) ^ (n - k) * (1 - 2 ^ (n - k)) *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
          algebraMap ℚ K (_root_.bernoulli (n - k)) =
      -(n : K) * (2 : K) ^ ((n : ℤ) - 2) * (x₁ - x₂) ^ 2 * symmS x₁ x₂ ((n : ℤ) - 2) := by
  rcases lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    simp [Finset.filter_singleton, Nat.ModEq.rfl]
  · simpa using theorem6_part2 x₁ x₂ le_rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h := theorem6_part2 x₁ x₂ (by omega : 1 ≤ m + 2)
    have hexp : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by omega
    rw [hexp, zpow_natCast]
    simpa [show m + 2 - 2 = m by omega] using h

/-- Weighted binomial convolution with factor $(n - k - 1)$ and Bernoulli numbers (first
identity). -/
theorem theorem7_part1 {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) * (x₁ - x₂) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * symmPhi x₁ x₂ k - 2 * (x₁ + x₂) ^ k) *
          algebraMap ℚ R (_root_.bernoulli (n - k)) =
      (n : R) * (1 - (n : R)) * (x₁ - x₂) ^ 2 * (x₁ + x₂) ^ (n - 2) := by
  have hb := rescale_exp_sub_one_mul_bernoulli (x₁ - x₂)
  rw [sub_eq_add_neg, ← map_one PowerSeries.C, ← map_neg PowerSeries.C] at hb
  have hw := weighted_derivative_egf_eq x₁ x₂ (-1 : R) (x₁ - x₂)
    (PowerSeries.rescale (x₁ - x₂) (bernoulliPowerSeries R)) hb
  rw [map_neg, map_one, ← sub_eq_add_neg] at hw
  have hprod :
      PowerSeries.egf (fun k ↦ 2 ^ k * symmPhi x₁ x₂ k - 2 * (x₁ + x₂) ^ k) *
        PowerSeries.egf (fun m ↦ (((m : ℤ) - 1 : ℤ) : R) *
          ((x₁ - x₂) ^ m * algebraMap ℚ R (_root_.bernoulli m))) =
      PowerSeries.egf
        (fun m ↦ (m : R) * (1 - (m : R)) * (x₁ - x₂) ^ 2 * (x₁ + x₂) ^ (m - 2)) := by
    rw [← rescale_exp_mul_sub_one_sq x₁ x₂, ← X_mul_derivative_egf_sub, ← rescale_egf,
      ← egf_bernoulli, hw]
    ext m
    rw [PowerSeries.coeff_egf, PowerSeries.coeff_egf]
    ring
  have hsum := sum_choose_eq_of_egf_mul_eq hprod n
  rw [← hsum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hint : ((((n - k : ℕ) : ℤ) - 1 : ℤ) : R) = (((n : ℤ) - (k : ℤ) - 1 : ℤ) : R) := by
    rw [Nat.cast_sub (mem_range_succ_iff.mp hk)]
  rw [hint]
  ring

/-- Weighted binomial convolution with factor $(n - k - 1)$ and Bernoulli numbers (second
identity). -/
theorem theorem7_part2 {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) * (x₁ - x₂) ^ (n - k) * (1 - 2 ^ (n - k)) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
          algebraMap ℚ R (_root_.bernoulli (n - k)) =
      (n : R) * (1 - (n : R)) * (x₁ - x₂) ^ 2 * (x₁ + x₂) ^ (n - 2) := by
  refine eq_of_two_mul_eq ?_
  rw [Finset.mul_sum]
  have hlhs :
      (∑ k ∈ range (n + 1),
        2 * ((n.choose k : R) * (x₁ - x₂) ^ (n - k) * (1 - 2 ^ (n - k)) *
          ((n : ℤ) - k - 1 : ℤ) * (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
          algebraMap ℚ R (_root_.bernoulli (n - k)))) =
      ∑ k ∈ range (n + 1),
        (n.choose k : R) * (x₁ - x₂) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
          algebraMap ℚ R (genocchiNumber (n - k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [genocchiNumber_eq_mul_bernoulli]
    simp only [map_mul, map_sub, map_one, map_pow, map_ofNat]
    ring
  rw [hlhs, theorem4 x₁ x₂ n]
  ring

/-- Division-free parity-filtered binomial convolution of $2^k \phi_k(x_1 + x_2) - 2(x_1 + x_2)^k$
with divided Bernoulli numbers $B_{m+2-k} / (m + 2 - k)$ over a commutative $\mathbb{Q}$-algebra. -/
theorem theorem8_part1_divFree {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) (m : ℕ) :
    (x₁ - x₂) ^ 2 * ((m : R) + 2) * ((m : R) + 1) *
        ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
          (m.choose k : R) * (x₁ - x₂) ^ (m - k) *
            algebraMap ℚ R (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
            (2 ^ k * symmPhi x₁ x₂ k - 2 * (x₁ + x₂) ^ k) =
      2 ^ (m + 2) * symmPhi x₁ x₂ (m + 2) - 2 * (x₁ + x₂) ^ (m + 2) -
        ((m : R) + 2) * ((m : R) + 1) * (x₁ - x₂) ^ 2 * (x₁ + x₂) ^ m := by
  have h7 := theorem7_part1 x₁ x₂ (m + 2)
  have hw := sum_add_two_weighted_eq x₁ x₂ m
    (fun k ↦ 2 ^ k * symmPhi x₁ x₂ k - 2 * (x₁ + x₂) ^ k) _root_.bernoulli
    (fun j hj1 hj2 ↦ _root_.bernoulli_eq_zero_of_odd hj1 hj2)
  rw [_root_.bernoulli_zero, map_one, mul_one] at hw
  rw [show m + 2 + 1 = m + 3 from rfl, Nat.add_sub_cancel] at h7
  push_cast at h7 hw
  rw [hw] at h7
  linear_combination h7

/-- Parity-filtered binomial convolution of $2^k \phi_k(x_1 + x_2) - 2(x_1 + x_2)^k$ with divided
Bernoulli numbers $B_{m+2-k} / (m + 2 - k)$ for distinct $x_1 \neq x_2$ over a characteristic-zero
field. -/
theorem theorem8_part1 {K : Type*} [Field K] [CharZero K] {x₁ x₂ : K} (hne : x₁ ≠ x₂) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : K) * (x₁ - x₂) ^ (m - k) *
          algebraMap ℚ K (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * symmPhi x₁ x₂ k - 2 * (x₁ + x₂) ^ k) =
      (2 ^ (m + 2) * symmPhi x₁ x₂ (m + 2) - 2 * (x₁ + x₂) ^ (m + 2)) /
        ((x₁ - x₂) ^ 2 * ((m : K) + 2) * ((m : K) + 1)) - (x₁ + x₂) ^ m := by
  have hm2 : ((m : K) + 2) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  have hm1 : ((m : K) + 1) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
  have hden : (x₁ - x₂) ^ 2 * ((m : K) + 2) * ((m : K) + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hne)) hm2) hm1
  have hdf := theorem8_part1_divFree x₁ x₂ m
  rw [eq_sub_iff_add_eq, eq_div_iff hden]
  linear_combination hdf

/-- Parity-filtered binomial convolution of $2^k \phi_k(x_1 + x_2) + 2(x_1 + x_2)^k$ with
$(2^{m-k+2} - 1) B_{m+2-k} / (m + 2 - k)$ over a commutative $\mathbb{Q}$-algebra. -/
theorem theorem8_part2 {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) (m : ℕ) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : R) * (x₁ - x₂) ^ (m - k) * (2 ^ (m - k + 2) - 1) *
          algebraMap ℚ R (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) =
      (x₁ + x₂) ^ m := by
  refine eq_of_two_mul_eq ?_
  have h5 := theorem5 x₁ x₂ m
  have hlhs :
      -(2 * ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : R) * (x₁ - x₂) ^ (m - k) * (2 ^ (m - k + 2) - 1) *
          algebraMap ℚ R (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k)) =
      ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
        (m.choose k : R) * (x₁ - x₂) ^ (m - k) *
          algebraMap ℚ R (genocchiNumber (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) := by
    rw [← neg_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
    have hexp : m + 2 - k = m - k + 2 := by omega
    rw [genocchiNumber_eq_mul_bernoulli, hexp]
    simp only [mul_div_assoc, map_mul, map_sub, map_one, map_pow, map_ofNat]
    ring
  linear_combination -hlhs - h5

private lemma theorem9_unfiltered {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) * (x₁ - x₂) ^ (n - k) * 2 ^ k *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
          algebraMap ℚ R (eulerNumber (n - k)) =
      2 * ((3 * x₁ + x₂) ^ n + (x₁ + 3 * x₂) ^ n) := by
  set d := x₁ - x₂
  have hcosh_sum := rescale_cosh d
  have hphi2 : PowerSeries.rescale (2 : R) (egfSymmPhi x₁ x₂) =
      2 * (PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) *
        PowerSeries.rescale d (PowerSeries.cosh R)) := by
    rw [egfSymmPhi_eq, map_add, PowerSeries.rescale_rescale, PowerSeries.rescale_rescale]
    have hx1 : PowerSeries.rescale (x₁ * 2) (PowerSeries.exp R) =
        PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) *
          PowerSeries.rescale d (PowerSeries.exp R) := by
      rw [PowerSeries.exp_mul_exp_eq_exp_add, show x₁ * 2 = (x₁ + x₂) + d by dsimp [d]; ring]
    have hx2 : PowerSeries.rescale (x₂ * 2) (PowerSeries.exp R) =
        PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) *
          PowerSeries.rescale (-d) (PowerSeries.exp R) := by
      rw [PowerSeries.exp_mul_exp_eq_exp_add, show x₂ * 2 = (x₁ + x₂) + -d by dsimp [d]; ring]
    rw [hx1, hx2, ← mul_add, ← hcosh_sum]
    ring
  have hce : PowerSeries.rescale d (PowerSeries.cosh R) *
      PowerSeries.rescale d (PowerSeries.euler R) = 1 := by
    have h0 := congr_arg (PowerSeries.rescale d) (PowerSeries.cosh_mul_euler R)
    simpa [map_mul, map_one] using h0
  have hprod :
      PowerSeries.egf (fun k ↦ 2 ^ k * (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k)) *
        PowerSeries.egf (fun m ↦ d ^ m * algebraMap ℚ R (eulerNumber m)) =
      PowerSeries.egf (fun m ↦ 2 * ((3 * x₁ + x₂) ^ m + (x₁ + 3 * x₂) ^ m)) := by
    rw [← rescale_egf, ← egfSymmPhi_sq, ← sq, map_pow, hphi2, ← rescale_egf, ← egf_euler]
    have hleft :
        (2 * (PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) *
            PowerSeries.rescale d (PowerSeries.cosh R))) ^ 2 *
            PowerSeries.rescale d (PowerSeries.euler R) =
          2 * (PowerSeries.rescale (3 * x₁ + x₂) (PowerSeries.exp R) +
            PowerSeries.rescale (x₁ + 3 * x₂) (PowerSeries.exp R)) := by
      have h31 : PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) ^ 2 *
          PowerSeries.rescale d (PowerSeries.exp R) =
          PowerSeries.rescale (3 * x₁ + x₂) (PowerSeries.exp R) := by
        rw [sq, PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.exp_mul_exp_eq_exp_add,
          show (x₁ + x₂) + (x₁ + x₂) + d = 3 * x₁ + x₂ by dsimp [d]; ring]
      have h13 : PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) ^ 2 *
          PowerSeries.rescale (-d) (PowerSeries.exp R) =
          PowerSeries.rescale (x₁ + 3 * x₂) (PowerSeries.exp R) := by
        rw [sq, PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.exp_mul_exp_eq_exp_add,
          show (x₁ + x₂) + (x₁ + x₂) + -d = x₁ + 3 * x₂ by dsimp [d]; ring]
      calc
        (2 * (PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) *
            PowerSeries.rescale d (PowerSeries.cosh R))) ^ 2 *
            PowerSeries.rescale d (PowerSeries.euler R)
            = 4 * PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) ^ 2 *
                PowerSeries.rescale d (PowerSeries.cosh R) *
                (PowerSeries.rescale d (PowerSeries.cosh R) *
                  PowerSeries.rescale d (PowerSeries.euler R)) := by ring
        _ = 2 * PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) ^ 2 *
              (2 * PowerSeries.rescale d (PowerSeries.cosh R)) := by rw [hce, mul_one]; ring
        _ = 2 * (PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) ^ 2 *
              PowerSeries.rescale d (PowerSeries.exp R) +
              PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) ^ 2 *
              PowerSeries.rescale (-d) (PowerSeries.exp R)) := by
            rw [hcosh_sum]; ring
        _ = 2 * (PowerSeries.rescale (3 * x₁ + x₂) (PowerSeries.exp R) +
              PowerSeries.rescale (x₁ + 3 * x₂) (PowerSeries.exp R)) := by rw [h31, h13]
    rw [hleft, rescale_exp_eq_egf, rescale_exp_eq_egf]
    ext m
    rw [PowerSeries.coeff_ofNat_mul, map_add, PowerSeries.coeff_egf, PowerSeries.coeff_egf,
      PowerSeries.coeff_egf]
    ring
  have hsum := sum_choose_eq_of_egf_mul_eq hprod n
  rw [← hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [d]
  ring

/-- Division-free parity-filtered binomial convolution of `symmPhi` and power sums with Euler
numbers over a commutative $\mathbb{Q}$-algebra. -/
theorem theorem9_commRing {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : R) * (x₁ - x₂) ^ (n - k) * 2 ^ k *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
          algebraMap ℚ R (eulerNumber (n - k)) =
      2 * ((3 * x₁ + x₂) ^ n + (x₁ + 3 * x₂) ^ n) := by
  rw [← theorem9_unfiltered x₁ x₂ n]
  refine Finset.sum_filter_of_ne fun k hk hne ↦ ?_
  by_contra hnot
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have he0 : eulerNumber (n - k) = 0 :=
    eulerNumber_eq_zero_of_odd ((not_modEq_two_iff_odd_sub hkn).mp hnot)
  exact hne (by simp [he0])

/-- Parity-filtered binomial convolution of `symmPhi` and power sums with Euler numbers over a
characteristic-zero field. -/
theorem theorem9 {K : Type*} [Field K] [CharZero K] (x₁ x₂ : K) (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : K) * ((x₁ - x₂) / 2) ^ (n - k) *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
          algebraMap ℚ K (eulerNumber (n - k)) =
      (2 : K) ^ (1 - (n : ℤ)) * ((3 * x₁ + x₂) ^ n + (x₁ + 3 * x₂) ^ n) := by
  have h9 := congr_arg ((2 : K) ^ (-(n : ℤ)) * ·) (theorem9_commRing x₁ x₂ n)
  rw [Finset.mul_sum] at h9
  have hlhs :
      (∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (2 : K) ^ (-(n : ℤ)) *
          ((n.choose k : K) * (x₁ - x₂) ^ (n - k) * 2 ^ k *
            (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
            algebraMap ℚ K (eulerNumber (n - k)))) =
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
        (n.choose k : K) * ((x₁ - x₂) / 2) ^ (n - k) *
          (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
          algebraMap ℚ K (eulerNumber (n - k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
    have h2pow : (2 : K) ^ (-(n : ℤ)) * (2 : K) ^ k = (2⁻¹ : K) ^ (n - k) := by
      rw [← zpow_natCast (2 : K) k, ← zpow_add₀ (two_ne_zero (α := K)),
        show -(n : ℤ) + (k : ℤ) = -((n - k : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]
    rw [div_eq_mul_inv, mul_pow, ← h2pow]
    ring
  have hrhs :
      (2 : K) ^ (-(n : ℤ)) * (2 * ((3 * x₁ + x₂) ^ n + (x₁ + 3 * x₂) ^ n)) =
        (2 : K) ^ (1 - (n : ℤ)) * ((3 * x₁ + x₂) ^ n + (x₁ + 3 * x₂) ^ n) := by
    have h2 : (2 : K) ^ (-(n : ℤ)) * (2 : K) = (2 : K) ^ (1 - (n : ℤ)) := by
      conv_lhs => rhs; rw [← zpow_one (2 : K)]
      rw [← zpow_add₀ (two_ne_zero (α := K)), add_comm]
      rfl
    rw [← mul_assoc, h2]
  rwa [hlhs, hrhs] at h9

end Theorems

end Papers.arxiv_2504_20219

end
