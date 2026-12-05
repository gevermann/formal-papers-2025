module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, "Three
   combinatorial sums involving central binomial coefficients", arXiv:2505.09636,
   https://arxiv.org/abs/2505.09636. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.RStirling
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2505_09636.GouldIdentities

/-!
# Closed-Form Odd-Harmonic and Central Binomial Identities

This module formalizes the half-integer specializations ($t = -1/2$ and $t = 1/2$) of the
Gould–$r$-Stirling and reversed Stirling harmonic binomial identities from Section 4 of
*Three combinatorial sums involving central binomial coefficients* (`arXiv:2505.09636`), yielding
rational closed forms in terms of Stirling numbers, $r$-Stirling numbers of the second kind,
central binomial coefficients, and odd harmonic numbers.

## Main declarations

* `ringChoose_neg_half`, `ringChoose_one_half`, `ringChoose_nat_add_half`,
  `ringChoose_nat_sub_half`: half-integer evaluations of `Ring.choose` in `ℂ`.
* `sumSO_eq_rStirling`, `sumSO_eq_rStirling_of_le`, `sumSO_zero_shifted`, `sumSO_one_shifted`:
  closed forms of `sumSO r n` via `Nat.rStirlingSecond` and $r = 0, 1$ specializations.
* `sum_centralBinomWeight_div_two_mul_sub_one_mul_one_sub_oddHarmonic` (`_of_le`, `_zero`) and
  `sum_centralBinomWeight_div_two_mul_sub_one_mul_oddHarmonic`: Riordan-type odd-harmonic sums.
* `sum_four_pow_mul_centralBinom_sub_mul_oddHarmonic` and
  `sum_four_pow_div_two_mul_sub_one_mul_centralBinom_sub`: reversed Stirling forms.
* `sum_alternating_choose_div_centralBinom_mul_oddHarmonic_sub` (`_of_le`),
  `sum_alternating_choose_div_two_mul_add_one_centralBinom`,
  `sum_alternating_choose_div_centralBinom_mul_oddHarmonic_succ`,
  `sum_alternating_choose_div_two_mul_add_one_sq`: alternating central-binomial sums and
  inverse-odd-square binomial transforms.
* `sum_alternating_choose_inv_centralBinom_oddHarmonic_sub` (`_of_lt`, `_zero`),
  `sum_alternating_choose_inv_centralBinom_mul_oddHarmonic`,
  `sum_alternating_choose_mul_two_mul_div_sq`: symmetric $t = 1/2$ identities and transforms.

## Source correspondence (`main.tex`, Section 4, lines 502–690)

* Proposition (lines 504–515): `sumSO_eq_rStirling`, `sumSO_eq_rStirling_of_le`,
  `sumSO_zero_shifted`, `sumSO_one_shifted`.
* Proposition and Corollary (lines 531–560, `\eqref{Riordan2}`):
  `sum_centralBinomWeight_div_two_mul_sub_one_mul_one_sub_oddHarmonic`, `_of_le`, `_zero`, and
  `sum_centralBinomWeight_div_two_mul_sub_one_mul_oddHarmonic`.
* Propositions (lines 585–612): `sum_four_pow_mul_centralBinom_sub_mul_oddHarmonic` and
  `sum_four_pow_div_two_mul_sub_one_mul_centralBinom_sub`.
* Proposition and specializations (lines 644–665, `\eqref{eq.k194mhu}`):
  `sum_alternating_choose_div_centralBinom_mul_oddHarmonic_sub`, `_of_le`,
  `sum_alternating_choose_div_two_mul_add_one_centralBinom`,
  `sum_alternating_choose_div_centralBinom_mul_oddHarmonic_succ`,
  `sum_alternating_choose_div_two_mul_add_one_sq`.
* Proposition and specializations (lines 667–689, `\eqref{eq.gbx6l42}`):
  `sum_alternating_choose_inv_centralBinom_oddHarmonic_sub`, `_of_lt`, `_zero`,
  `sum_alternating_choose_inv_centralBinom_mul_oddHarmonic`,
  `sum_alternating_choose_mul_two_mul_div_sq`.

## Formalization Notes

None. (The nonnegative index-domain guards `k ≤ min r n` in lines 508, 535, 648 and
`k < min (r + 1) n` / `1 ≤ n` in lines 671, 680 are recorded in `README.md#formalization-notes`
§2.)
-/

@[expose] public section

namespace Papers.arxiv_2505_09636

open Finset

/-! ### Half-Integer Binomial Helper Identities -/

private lemma ringChoose_complex_succ (z : ℂ) (k : ℕ) :
    Ring.choose z (k + 1) = (z - (k : ℂ)) / ((k : ℂ) + 1) * Ring.choose z k := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one, Nat.factorial_succ]
  push_cast; simp only [smul_eq_mul]; field_simp

private lemma not_int_neg_half : ∀ m : ℤ, (-1 / 2 : ℂ) ≠ m := fun m hm ↦ by
  have hre := congr_arg Complex.re hm
  simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.one_re, Complex.intCast_re] at hre
  have hz : (-1 : ℤ) = 2 * m := by exact_mod_cast (by linarith : (-1 : ℝ) = 2 * (m : ℝ))
  omega

private lemma not_int_one_half : ∀ m : ℤ, (1 / 2 : ℂ) ≠ m := fun m hm ↦ by
  have hre := congr_arg Complex.re hm
  simp only [Complex.div_ofNat_re, Complex.one_re, Complex.intCast_re] at hre
  have hz : (1 : ℤ) = 2 * m := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (m : ℝ))
  omega

private lemma two_mul_nat_sub_one_ne_zero (k : ℕ) : 2 * (k : ℂ) - 1 ≠ 0 := fun h ↦
  not_int_one_half k (by linear_combination -h / 2)

private lemma neg_one_pow_sub_complex {n k : ℕ} (hkn : k ≤ n) :
    (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ k := by
  have hn : n = (n - k) + k := by omega
  conv_rhs => rw [hn, pow_add, mul_assoc, ← mul_pow]
  norm_num

private lemma neg_one_pow_sub_succ_complex {n k : ℕ} (hkn : k ≤ n) :
    (-1 : ℂ) ^ (n - k + 1) = -((-1 : ℂ) ^ n * (-1 : ℂ) ^ k) := by
  rw [pow_succ, neg_one_pow_sub_complex hkn]; ring

private lemma neg_one_pow_mul_neg_one_pow_sub {n k : ℕ} (hkn : k ≤ n) :
    (-1 : ℂ) ^ k * (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ n := by
  rw [← pow_add, Nat.add_sub_of_le hkn]

private lemma neg_one_pow_mul_neg_one_pow_sub_succ {n k : ℕ} (hkn : k ≤ n) :
    (-1 : ℂ) ^ k * (-1 : ℂ) ^ (n - k + 1) = -((-1 : ℂ) ^ n) := by
  rw [pow_succ, ← mul_assoc, neg_one_pow_mul_neg_one_pow_sub hkn, mul_neg_one]

private lemma four_inv_pow_sub_complex {n k : ℕ} (hkn : k ≤ n) :
    (4 : ℂ)⁻¹ ^ (n - k) = (4 : ℂ)⁻¹ ^ n * (4 : ℂ) ^ k := by
  have hn : n = (n - k) + k := by omega
  conv_rhs => rw [hn, pow_add, mul_assoc, ← mul_pow]
  norm_num

private lemma half_cancel_ne_zero (n : ℕ) :
    (-1 : ℂ) ^ n * (-2 : ℂ) * (4 : ℂ)⁻¹ ^ n ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num))
    (pow_ne_zero _ (by norm_num))

private lemma centralBinom_mul_factorial_sq (m : ℕ) :
    Nat.centralBinom m * m.factorial ^ 2 = (2 * m).factorial := by
  rw [Nat.centralBinom_eq_two_mul_choose, sq, ← mul_assoc]
  have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  rwa [show 2 * m - m = m by omega] at h

private lemma succ_mul_choose_eq' {n k : ℕ} (hkn : k < n) :
    (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < k.factorial * (n - k - 1).factorial)
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_of_lt hkn)
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hkn)
  have hnk : n - k = (n - k - 1) + 1 := by omega
  calc
    (k + 1) * n.choose (k + 1) * (k.factorial * (n - k - 1).factorial)
      = n.choose (k + 1) * (k + 1).factorial * (n - (k + 1)).factorial := by
          rw [show n - (k + 1) = n - k - 1 by omega, Nat.factorial_succ]; ring
    _ = n.choose k * k.factorial * (n - k).factorial := h1.trans h2.symm
    _ = (n - k) * n.choose k * (k.factorial * (n - k - 1).factorial) := by
          rw [hnk, Nat.factorial_succ, ← hnk]; ring

private lemma two_mul_add_one_mul_centralBinom_mul_choose_sq {n k : ℕ} (hkn : k ≤ n) :
    (2 * n + 1) * Nat.centralBinom n * n.choose k ^ 2 =
      (2 * k + 1) * (2 * n + 1).choose (2 * k + 1) *
        Nat.centralBinom (n - k) * Nat.centralBinom k := by
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < k.factorial ^ 2 * (n - k).factorial ^ 2)
  have hch := Nat.choose_mul_factorial_mul_factorial hkn
  have hsq : n.choose k ^ 2 * (k.factorial ^ 2 * (n - k).factorial ^ 2) = n.factorial ^ 2 := by
    linear_combination (n.choose k * k.factorial * (n - k).factorial + n.factorial) * hch
  have hch' := Nat.choose_mul_factorial_mul_factorial (show 2 * k + 1 ≤ 2 * n + 1 by omega)
  rw [show 2 * n + 1 - (2 * k + 1) = 2 * (n - k) by omega] at hch'
  calc
    (2 * n + 1) * Nat.centralBinom n * n.choose k ^ 2 * (k.factorial ^ 2 * (n - k).factorial ^ 2)
      = (2 * n + 1) * (Nat.centralBinom n * n.factorial ^ 2) := by
          linear_combination ((2 * n + 1) * Nat.centralBinom n) * hsq
    _ = (2 * n + 1).factorial := by
          rw [centralBinom_mul_factorial_sq, Nat.factorial_succ (2 * n)]
    _ = (2 * n + 1).choose (2 * k + 1) * ((2 * k + 1) * (Nat.centralBinom k * k.factorial ^ 2)) *
          (Nat.centralBinom (n - k) * (n - k).factorial ^ 2) := by
          rw [centralBinom_mul_factorial_sq, centralBinom_mul_factorial_sq,
            ← Nat.factorial_succ, hch']
    _ = (2 * k + 1) * (2 * n + 1).choose (2 * k + 1) * Nat.centralBinom (n - k) *
          Nat.centralBinom k * (k.factorial ^ 2 * (n - k).factorial ^ 2) := by ring

private lemma nat_add_half_step_rel {p q : ℕ} (hqp : q < p) :
    (q + 1) * (2 * p + 1).choose (2 * (q + 1)) * Nat.centralBinom (q + 1) * p.choose q =
      2 * (2 * (p - q) + 1) * (2 * p + 1).choose (2 * q) *
        Nat.centralBinom q * p.choose (q + 1) := by
  have h1 := succ_mul_choose_eq' (show 2 * q < 2 * p + 1 by omega)
  have h2 := succ_mul_choose_eq' (show 2 * q + 1 < 2 * p + 1 by omega)
  have hp := succ_mul_choose_eq' hqp
  have hcb := Nat.succ_mul_centralBinom_succ q
  rw [show 2 * p + 1 - 2 * q = 2 * (p - q) + 1 by omega] at h1
  rw [show 2 * p + 1 - (2 * q + 1) = 2 * (p - q) by omega] at h2
  have hmul : (2 * q + 2) * (2 * q + 1) * (2 * p + 1).choose (2 * q + 2) =
      2 * (p - q) * (2 * (p - q) + 1) * (2 * p + 1).choose (2 * q) := by
    calc
      (2 * q + 2) * (2 * q + 1) * (2 * p + 1).choose (2 * q + 2)
        = (2 * q + 1) * ((2 * q + 1 + 1) * (2 * p + 1).choose (2 * q + 1 + 1)) := by ring
      _ = 2 * (p - q) * ((2 * q + 1) * (2 * p + 1).choose (2 * q + 1)) := by rw [h2]; ring
      _ = 2 * (p - q) * (2 * (p - q) + 1) * (2 * p + 1).choose (2 * q) := by rw [h1]; ring
  have h12 : (q + 1) * (2 * q + 1) * (2 * p + 1).choose (2 * q + 2) =
      (p - q) * (2 * (p - q) + 1) * (2 * p + 1).choose (2 * q) :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) (by linear_combination hmul)
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q + 1)
  calc
    (q + 1) * ((q + 1) * (2 * p + 1).choose (2 * (q + 1)) * Nat.centralBinom (q + 1) *
        p.choose q)
      = ((q + 1) * (2 * q + 1) * (2 * p + 1).choose (2 * q + 2)) *
          (2 * Nat.centralBinom q * p.choose q) := by
          rw [show 2 * (q + 1) = 2 * q + 2 by omega]
          linear_combination ((q + 1) * (2 * p + 1).choose (2 * q + 2) * p.choose q) * hcb
    _ = ((p - q) * p.choose q) *
          (2 * (2 * (p - q) + 1) * (2 * p + 1).choose (2 * q) * Nat.centralBinom q) := by
          rw [h12]; ring
    _ = _ := by rw [← hp]; ring

/-- Half-integer binomial coefficient `C(-1/2, p) = (-1)^p * C(2p, p) * 4⁻¹^p` in `ℂ`. -/
theorem ringChoose_neg_half (p : ℕ) :
    Ring.choose (-1 / 2 : ℂ) p = (-1 : ℂ) ^ p * (Nat.centralBinom p : ℂ) * (4 : ℂ)⁻¹ ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hrec := congr_arg (Nat.cast : ℕ → ℂ) (Nat.succ_mul_centralBinom_succ p)
    push_cast at hrec
    have hp1 : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
    have hstep :
        (2 * (p : ℂ) + 1) * (Nat.centralBinom p : ℂ) / (2 * ((p : ℂ) + 1)) =
          (Nat.centralBinom (p + 1) : ℂ) * (4 : ℂ)⁻¹ := by
      field_simp [hp1]; linear_combination 2 * hrec.symm
    have hneg : (-1 : ℂ) ^ (p + 1) = -((-1 : ℂ) ^ p) := by rw [pow_succ]; ring
    calc
      Ring.choose (-1 / 2 : ℂ) (p + 1)
        = (-1 / 2 - (p : ℂ)) / ((p : ℂ) + 1) *
            ((-1 : ℂ) ^ p * (Nat.centralBinom p : ℂ) * (4 : ℂ)⁻¹ ^ p) := by
            rw [ringChoose_complex_succ, ih]
      _ = -((-1 : ℂ) ^ p) *
            ((2 * (p : ℂ) + 1) * (Nat.centralBinom p : ℂ) / (2 * ((p : ℂ) + 1))) *
            (4 : ℂ)⁻¹ ^ p := by field_simp [hp1]; ring
      _ = (-1 : ℂ) ^ (p + 1) * (Nat.centralBinom (p + 1) : ℂ) * (4 : ℂ)⁻¹ ^ (p + 1) := by
          rw [← hneg, hstep, pow_succ (4 : ℂ)⁻¹ p]; ring

/-- Half-integer binomial coefficient `C(1/2, k) = (-1)^(k+1) * 4⁻¹^k / (2k - 1) * C(2k, k)` in
`ℂ`. -/
theorem ringChoose_one_half (k : ℕ) :
    Ring.choose (1 / 2 : ℂ) k =
      (-1 : ℂ) ^ (k + 1) * (4 : ℂ)⁻¹ ^ k / (2 * (k : ℂ) - 1) * (Nat.centralBinom k : ℂ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hrec := congr_arg (Nat.cast : ℕ → ℂ) (Nat.succ_mul_centralBinom_succ k)
    push_cast at hrec
    have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h2k : 2 * (k : ℂ) - 1 ≠ 0 := two_mul_nat_sub_one_ne_zero k
    have h2k1 : 2 * (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * k)
    have hstep :
        (Nat.centralBinom k : ℂ) / (2 * ((k : ℂ) + 1)) =
          (Nat.centralBinom (k + 1) : ℂ) * (4 : ℂ)⁻¹ / (2 * ((k + 1 : ℕ) : ℂ) - 1) := by
      rw [show 2 * ((k + 1 : ℕ) : ℂ) - 1 = 2 * (k : ℂ) + 1 by push_cast; ring]
      field_simp [hk1, h2k1]; linear_combination 2 * hrec.symm
    have hneg : (-1 : ℂ) ^ (k + 1 + 1) = -((-1 : ℂ) ^ (k + 1)) := by
      rw [pow_succ (-1 : ℂ) (k + 1)]; ring
    calc
      Ring.choose (1 / 2 : ℂ) (k + 1)
        = (1 / 2 - (k : ℂ)) / ((k : ℂ) + 1) *
            ((-1 : ℂ) ^ (k + 1) * (4 : ℂ)⁻¹ ^ k / (2 * (k : ℂ) - 1) *
              (Nat.centralBinom k : ℂ)) := by rw [ringChoose_complex_succ, ih]
      _ = -((-1 : ℂ) ^ (k + 1)) * (4 : ℂ)⁻¹ ^ k *
            ((Nat.centralBinom k : ℂ) / (2 * ((k : ℂ) + 1))) := by field_simp [h2k]; ring
      _ = (-1 : ℂ) ^ (k + 1 + 1) * (4 : ℂ)⁻¹ ^ (k + 1) / (2 * ((k + 1 : ℕ) : ℂ) - 1) *
            (Nat.centralBinom (k + 1) : ℂ) := by
            rw [← hneg, hstep, pow_succ (4 : ℂ)⁻¹ k]; ring

/-- Half-integer binomial coefficient `C(p + 1/2, q)` for `q ≤ p` in `ℂ`. -/
theorem ringChoose_nat_add_half {p q : ℕ} (hqp : q ≤ p) :
    Ring.choose ((p : ℂ) + 1 / 2) q =
      (4 : ℂ)⁻¹ ^ q * ((2 * p + 1).choose (2 * q) : ℂ) *
        (Nat.centralBinom q : ℂ) * (p.choose q : ℂ)⁻¹ := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hqp' : q < p := Nat.lt_of_succ_le hqp
    have hrel := congr_arg (Nat.cast : ℕ → ℂ) (nat_add_half_step_rel hqp')
    push_cast [Nat.cast_sub hqp'.le] at hrel
    have hq1 : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
    have hchq : (p.choose q : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hqp'.le).ne'
    have hchs : (p.choose (q + 1) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hqp).ne'
    rw [ringChoose_complex_succ, ih hqp'.le, pow_succ (4 : ℂ)⁻¹ q]
    field_simp [hq1, hchq, hchs]; linear_combination 2 * hrel.symm

private lemma ringChoose_nat_add_half_sub {n k : ℕ} (hkn : k ≤ n) :
    Ring.choose ((n : ℂ) + 1 / 2) (n - k) =
      (2 * (n : ℂ) + 1) / (2 * (k : ℂ) + 1) * (Nat.centralBinom n : ℂ) *
        (Nat.centralBinom k : ℂ)⁻¹ * (4 : ℂ)⁻¹ ^ n * (4 : ℂ) ^ k * (n.choose k : ℂ) := by
  rw [ringChoose_nat_add_half (Nat.sub_le n k),
    show 2 * (n - k) = (2 * n + 1) - (2 * k + 1) by omega,
    Nat.choose_symm (show 2 * k + 1 ≤ 2 * n + 1 by omega),
    Nat.choose_symm hkn, four_inv_pow_sub_complex hkn]
  have hnat := congr_arg (Nat.cast : ℕ → ℂ) (two_mul_add_one_mul_centralBinom_mul_choose_sq hkn)
  push_cast at hnat
  have h2k1 : 2 * (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * k)
  have hcbk : (Nat.centralBinom k : ℂ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero k
  have hch : (n.choose k : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  have hmid :
      ((2 * n + 1).choose (2 * k + 1) : ℂ) * (Nat.centralBinom (n - k) : ℂ) *
          (n.choose k : ℂ)⁻¹ =
        (2 * (n : ℂ) + 1) / (2 * (k : ℂ) + 1) * (Nat.centralBinom n : ℂ) *
          (Nat.centralBinom k : ℂ)⁻¹ * (n.choose k : ℂ) := by
    field_simp [h2k1, hcbk, hch]; linear_combination hnat.symm
  calc
    (4 : ℂ)⁻¹ ^ n * (4 : ℂ) ^ k * ((2 * n + 1).choose (2 * k + 1) : ℂ) *
        (Nat.centralBinom (n - k) : ℂ) * (n.choose k : ℂ)⁻¹
      = (4 : ℂ)⁻¹ ^ n * (4 : ℂ) ^ k * (((2 * n + 1).choose (2 * k + 1) : ℂ) *
          (Nat.centralBinom (n - k) : ℂ) * (n.choose k : ℂ)⁻¹) := by ring
    _ = _ := by rw [hmid]; ring

private lemma ringChoose_nat_sub_half_self (m : ℕ) :
    Ring.choose ((m : ℂ) - 1 / 2) m = (Nat.centralBinom m : ℂ) * (4 : ℂ)⁻¹ ^ m := by
  have h := Ring.choose_neg (1 / 2 : ℂ) m
  rw [show -(1 / 2 : ℂ) = -1 / 2 by ring, ringChoose_neg_half, Units.smul_def, zsmul_eq_mul,
    Int.cast_negOnePow_natCast, show (1 / 2 : ℂ) + (m : ℂ) - 1 = (m : ℂ) - 1 / 2 by ring,
    mul_assoc] at h
  exact mul_left_cancel₀ (pow_ne_zero m (by norm_num : (-1 : ℂ) ≠ 0)) h.symm

/-- Half-integer binomial coefficient `C(n - 1/2, n - k)` for `k ≤ n` in `ℂ`. -/
theorem ringChoose_nat_sub_half {n k : ℕ} (hkn : k ≤ n) :
    Ring.choose ((n : ℂ) - 1 / 2) (n - k) =
      (4 : ℂ) ^ k * (4 : ℂ)⁻¹ ^ n * (Nat.centralBinom n : ℂ) *
        (Nat.centralBinom k : ℂ)⁻¹ * (n.choose k : ℂ) := by
  have hsmul := Ring.choose_smul_choose ((n : ℂ) - 1 / 2) (Nat.sub_le n k)
  rw [nsmul_eq_mul, Nat.choose_symm hkn, Nat.sub_sub_self hkn,
    show (n : ℂ) - 1 / 2 - ((n - k : ℕ) : ℂ) = (k : ℂ) - 1 / 2 by rw [Nat.cast_sub hkn]; ring,
    ringChoose_nat_sub_half_self n, ringChoose_nat_sub_half_self k] at hsmul
  set R : ℂ := Ring.choose ((n : ℂ) - 1 / 2) (n - k)
  have hcbk : (Nat.centralBinom k : ℂ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero k
  have h4n : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h4k : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [inv_pow] at hsmul ⊢
  field_simp [hcbk, h4n, h4k] at hsmul ⊢; linear_combination -hsmul

/-! ### Closed Forms for `sumSO` and Riordan-Type Sums -/

/-- Closed-form evaluation of `sumSO r n` in terms of `Nat.rStirlingSecond` and `oddHarmonic`
for all `n r : ℕ`. -/
theorem sumSO_eq_rStirling (n r : ℕ) :
    sumSO r n =
      (4 : ℚ)⁻¹ ^ n * ∑ k ∈ Finset.range (min r n + 1),
        (-1 : ℚ) ^ k * (k.factorial : ℚ) *
          (Nat.rStirlingSecond (n - k) (r + n - k) n : ℚ) *
          (4 : ℚ) ^ k * ((2 * n + 1).choose (2 * k + 1) : ℚ) *
          (Nat.centralBinom (n - k) : ℚ) * (n.choose k : ℚ)⁻¹ *
          (oddHarmonic (n + 1) - oddHarmonic (k + 1)) := by
  set R := (4 : ℚ)⁻¹ ^ n * ∑ k ∈ Finset.range (min r n + 1),
    (-1 : ℚ) ^ k * (k.factorial : ℚ) * (Nat.rStirlingSecond (n - k) (r + n - k) n : ℚ) *
      (4 : ℚ) ^ k * ((2 * n + 1).choose (2 * k + 1) : ℚ) * (Nat.centralBinom (n - k) : ℚ) *
      (n.choose k : ℚ)⁻¹ * (oddHarmonic (n + 1) - oddHarmonic (k + 1))
  have h := sum_gould_harmonicExt n r not_int_neg_half
  have hlhs :
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose (-1 / 2 : ℂ) k *
          (harmonicExt (-1 / 2 : ℂ) - harmonicExt (-1 / 2 - (k : ℂ))) =
        (-2 : ℂ) * (sumSO r n : ℂ) := by
    rw [sumSO_def]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ringChoose_neg_half, harmonicExt_neg_half_sub_harmonicExt_neg_half_sub_nat,
      centralBinomWeight_def]
    have hpow : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    push_cast; rw [div_eq_mul_inv, ← inv_pow]
    linear_combination
      (k : ℂ) ^ r * (Nat.centralBinom k : ℂ) * (4 : ℂ)⁻¹ ^ k *
        (-2 * (oddHarmonic k : ℂ)) * hpow
  have hrhs :
      ∑ k ∈ Finset.range (min r n + 1),
          (-1 : ℂ) ^ k * (k.factorial : ℂ) * (Nat.rStirlingSecond (n - k) (r + n - k) n : ℂ) *
            Ring.choose ((n : ℂ) - (-1 / 2 : ℂ)) (n - k) *
            (harmonicExt ((k : ℂ) - (-1 / 2 : ℂ)) - harmonicExt ((n : ℂ) - (-1 / 2 : ℂ))) =
        (-2 : ℂ) * (R : ℂ) := by
    dsimp only [R]; push_cast; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (min_le_right r n)
    rw [show (n : ℂ) - (-1 / 2 : ℂ) = (n : ℂ) + 1 / 2 by ring,
      show (k : ℂ) - (-1 / 2 : ℂ) = (k : ℂ) + 1 / 2 by ring,
      ringChoose_nat_add_half (Nat.sub_le n k),
      show 2 * (n - k) = (2 * n + 1) - (2 * k + 1) by omega,
      Nat.choose_symm (show 2 * k + 1 ≤ 2 * n + 1 by omega),
      Nat.choose_symm hkn, four_inv_pow_sub_complex hkn, harmonicExt_nat_add_half_sub]; ring
  rw [hlhs, hrhs] at h
  exact_mod_cast mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) h

/-- Closed-form evaluation of `sumSO r n` when `r ≤ n`, with RHS summed to `r`. -/
theorem sumSO_eq_rStirling_of_le {n r : ℕ} (hrn : r ≤ n) :
    sumSO r n =
      (4 : ℚ)⁻¹ ^ n * ∑ k ∈ Finset.range (r + 1),
        (-1 : ℚ) ^ k * (k.factorial : ℚ) *
          (Nat.rStirlingSecond (n - k) (r + n - k) n : ℚ) *
          (4 : ℚ) ^ k * ((2 * n + 1).choose (2 * k + 1) : ℚ) *
          (Nat.centralBinom (n - k) : ℚ) * (n.choose k : ℚ)⁻¹ *
          (oddHarmonic (n + 1) - oddHarmonic (k + 1)) := by
  simpa [Nat.min_eq_left hrn] using sumSO_eq_rStirling n r

/-- Shifted `r = 0` evaluation `sumSO 0 n = (2n + 1) w_n (O_{n+1} - 1)`. -/
theorem sumSO_zero_shifted (n : ℕ) :
    sumSO 0 n = (2 * (n : ℚ) + 1) * centralBinomWeight n * (oddHarmonic (n + 1) - 1) := by
  rw [sumSO_zero, oddHarmonic_succ]
  have h2n : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  field_simp [h2n]; ring

/-- Shifted `r = 1` evaluation `sumSO 1 n = n (2n + 1) / 3 * w_n (O_{n+1} - 1/3)`. -/
theorem sumSO_one_shifted (n : ℕ) :
    sumSO 1 n =
      (n : ℚ) * (2 * (n : ℚ) + 1) / 3 * centralBinomWeight n * (oddHarmonic (n + 1) - 1 / 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := sumSO_eq_rStirling_of_le hn
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    have h0 : Nat.rStirlingSecond n (1 + n) n = n := by
      simpa [Nat.add_sub_cancel] using
        Nat.rStirlingSecond_self_left_eq_pow (show n ≤ 1 + n by omega)
    have h1 : Nat.rStirlingSecond (n - 1) (1 + n - 1) n = 1 := by
      rw [show 1 + n - 1 = n by omega]; exact Nat.rStirlingSecond_self_of_le (by omega)
    have hch3 : ((2 * n + 1).choose 3 : ℚ) =
        (2 * (n : ℚ) + 1) * (n : ℚ) * (2 * (n : ℚ) - 1) / 3 := by
      have h3 := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ 2 * n + 1 by omega)
      have hfac : (2 * n + 1).factorial =
          (2 * n + 1) * (2 * n) * (2 * n - 1) * (2 * n - 2).factorial := by
        rw [show 2 * n + 1 = (2 * n - 2) + 1 + 1 + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ, Nat.factorial_succ, show (2 * n - 2) + 1 + 1 = 2 * n by omega,
          show (2 * n - 2) + 1 = 2 * n - 1 by omega]; ring
      rw [show 2 * n + 1 - 3 = 2 * n - 2 by omega, hfac, show Nat.factorial 3 = 6 by decide] at h3
      have hmul : 6 * (2 * n + 1).choose 3 = (2 * n + 1) * (2 * n) * (2 * n - 1) :=
        Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) (by linear_combination h3)
      have hmulq := congr_arg (Nat.cast : ℕ → ℚ) hmul
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * n)] at hmulq; linear_combination hmulq / 6
    have hcb_eq : (Nat.centralBinom (n - 1) : ℚ) * (2 * (n : ℚ) - 1) =
        (n : ℚ) * (Nat.centralBinom n : ℚ) / 2 := by
      have hrec := congr_arg (Nat.cast : ℕ → ℚ) (Nat.succ_mul_centralBinom_succ (n - 1))
      rw [show n - 1 + 1 = n by omega] at hrec
      push_cast [Nat.cast_sub hn] at hrec; linear_combination hrec.symm / 2
    have hO2 : oddHarmonic (1 + 1) = 4 / 3 := by
      rw [oddHarmonic_succ, oddHarmonic_one]; norm_num
    simp only [Nat.sub_zero, pow_zero, mul_zero, zero_add, one_mul, Nat.factorial_zero,
      Nat.cast_one, h0, Nat.choose_one_right, Nat.choose_zero_right, inv_one, mul_one,
      oddHarmonic_one, pow_one, Nat.factorial_one, h1, hO2] at h
    have hnq : (n : ℚ) ≠ 0 := by positivity
    have hch3' : (2 * n + 1).choose (2 + 1) = (2 * n + 1).choose 3 := rfl
    rw [h, hch3', hch3, centralBinomWeight_def]; push_cast
    have hk1 :
        (-1 : ℚ) * 4 * ((2 * (n : ℚ) + 1) * (n : ℚ) * (2 * (n : ℚ) - 1) / 3) *
            (Nat.centralBinom (n - 1) : ℚ) * (n : ℚ)⁻¹ * (oddHarmonic (n + 1) - 4 / 3) =
          -(2 : ℚ) / 3 * (2 * (n : ℚ) + 1) * (n : ℚ) * (Nat.centralBinom n : ℚ) *
            (oddHarmonic (n + 1) - 4 / 3) := by
      calc
        (-1 : ℚ) * 4 * ((2 * (n : ℚ) + 1) * (n : ℚ) * (2 * (n : ℚ) - 1) / 3) *
            (Nat.centralBinom (n - 1) : ℚ) * (n : ℚ)⁻¹ * (oddHarmonic (n + 1) - 4 / 3)
          = -(4 : ℚ) / 3 * (2 * (n : ℚ) + 1) * ((n : ℚ) * (n : ℚ)⁻¹) *
              ((Nat.centralBinom (n - 1) : ℚ) * (2 * (n : ℚ) - 1)) *
              (oddHarmonic (n + 1) - 4 / 3) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hnq, hcb_eq]; ring
    rw [hk1, inv_pow]; field_simp; ring

/-- Riordan-type odd-harmonic sum with factor `(2k - 1)⁻¹` and `k^r` in terms of
`Nat.rStirlingSecond` for all `n r : ℕ`. -/
theorem sum_centralBinomWeight_div_two_mul_sub_one_mul_one_sub_oddHarmonic (n r : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        centralBinomWeight k / (2 * (k : ℚ) - 1) * (k : ℚ) ^ r * (1 - oddHarmonic (k - 1)) =
      centralBinomWeight n * ∑ k ∈ Finset.range (min r n + 1),
        (-1 : ℚ) ^ k * (k.factorial : ℚ) *
          (Nat.rStirlingSecond (n - k) (r + n - k) n : ℚ) *
          (n.choose k : ℚ) * (4 : ℚ) ^ k * (Nat.centralBinom k : ℚ)⁻¹ *
          (oddHarmonic n - oddHarmonic k) := by
  set L := ∑ k ∈ Finset.Icc 1 n,
    centralBinomWeight k / (2 * (k : ℚ) - 1) * (k : ℚ) ^ r * (1 - oddHarmonic (k - 1))
  set R := centralBinomWeight n * ∑ k ∈ Finset.range (min r n + 1),
    (-1 : ℚ) ^ k * (k.factorial : ℚ) * (Nat.rStirlingSecond (n - k) (r + n - k) n : ℚ) *
      (n.choose k : ℚ) * (4 : ℚ) ^ k * (Nat.centralBinom k : ℚ)⁻¹ *
      (oddHarmonic n - oddHarmonic k)
  have h := sum_gould_harmonicExt n r not_int_one_half
  have hsplit :
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose (1 / 2 : ℂ) k *
          (harmonicExt (1 / 2 : ℂ) - harmonicExt (1 / 2 - (k : ℂ))) =
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose (1 / 2 : ℂ) k *
          (harmonicExt (1 / 2 : ℂ) - harmonicExt (1 / 2 - (k : ℂ))) := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n), Nat.succ_eq_add_one,
      Finset.Ico_add_one_right_eq_Icc]; simp
  rw [hsplit] at h
  have hlhs :
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose (1 / 2 : ℂ) k *
          (harmonicExt (1 / 2 : ℂ) - harmonicExt (1 / 2 - (k : ℂ))) = (-2 : ℂ) * (L : ℂ) := by
    dsimp only [L]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
    rw [ringChoose_one_half, harmonicExt_half_sub_harmonicExt_half_sub_nat,
      ite_eq_right hk1, centralBinomWeight_def]
    have hpow : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k + 1) = -1 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    push_cast; simp only [div_eq_mul_inv, ← inv_pow]
    linear_combination
      (2 * (1 - (oddHarmonic (k - 1) : ℂ)) * (k : ℂ) ^ r *
        (4 : ℂ)⁻¹ ^ k * (Nat.centralBinom k : ℂ) * (2 * (k : ℂ) - 1)⁻¹) * hpow
  have hrhs :
      ∑ k ∈ Finset.range (min r n + 1),
          (-1 : ℂ) ^ k * (k.factorial : ℂ) * (Nat.rStirlingSecond (n - k) (r + n - k) n : ℂ) *
            Ring.choose ((n : ℂ) - (1 / 2 : ℂ)) (n - k) *
            (harmonicExt ((k : ℂ) - (1 / 2 : ℂ)) - harmonicExt ((n : ℂ) - (1 / 2 : ℂ))) =
        (-2 : ℂ) * (R : ℂ) := by
    dsimp only [R]; push_cast; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (min_le_right r n)
    rw [ringChoose_nat_sub_half hkn, harmonicExt_nat_sub_half_sub, centralBinomWeight_def]
    push_cast; simp only [div_eq_mul_inv, ← inv_pow]; ring
  rw [hlhs, hrhs] at h
  exact_mod_cast mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) h

/-- Riordan-type odd-harmonic sum with `(2k - 1)⁻¹` when `r ≤ n`, summed to `r`. -/
theorem sum_centralBinomWeight_div_two_mul_sub_one_mul_one_sub_oddHarmonic_of_le
    {n r : ℕ} (hrn : r ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        centralBinomWeight k / (2 * (k : ℚ) - 1) * (k : ℚ) ^ r * (1 - oddHarmonic (k - 1)) =
      centralBinomWeight n * ∑ k ∈ Finset.range (r + 1),
        (-1 : ℚ) ^ k * (k.factorial : ℚ) *
          (Nat.rStirlingSecond (n - k) (r + n - k) n : ℚ) *
          (n.choose k : ℚ) * (4 : ℚ) ^ k * (Nat.centralBinom k : ℚ)⁻¹ *
          (oddHarmonic n - oddHarmonic k) := by
  simpa [Nat.min_eq_left hrn] using
    sum_centralBinomWeight_div_two_mul_sub_one_mul_one_sub_oddHarmonic n r

/-- Riordan-type odd-harmonic sum at `r = 0`:
`∑_{k=1}^n w_k / (2k - 1) * (1 - O_{k-1}) = w_n O_n`. -/
theorem sum_centralBinomWeight_div_two_mul_sub_one_mul_one_sub_oddHarmonic_zero (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        centralBinomWeight k / (2 * (k : ℚ) - 1) * (1 - oddHarmonic (k - 1)) =
      centralBinomWeight n * oddHarmonic n := by
  simpa using sum_centralBinomWeight_div_two_mul_sub_one_mul_one_sub_oddHarmonic_of_le
    (Nat.zero_le n)

/-- Corollary of Riordan's identity:
`∑_{k=1}^n w_k / (2k - 1) * O_{k-1} = 1 - w_n (O_n + 1)`. -/
theorem sum_centralBinomWeight_div_two_mul_sub_one_mul_oddHarmonic (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, centralBinomWeight k / (2 * (k : ℚ) - 1) * oddHarmonic (k - 1) =
      1 - centralBinomWeight n * (oddHarmonic n + 1) := by
  set A := ∑ k ∈ Finset.Icc 1 n, centralBinomWeight k / (2 * (k : ℚ) - 1)
  set S := ∑ k ∈ Finset.Icc 1 n, centralBinomWeight k / (2 * (k : ℚ) - 1) * oddHarmonic (k - 1)
  have h1 := sum_centralBinomWeight_div_one_sub_two_mul n
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n), Nat.succ_eq_add_one,
    Finset.Ico_add_one_right_eq_Icc] at h1
  simp only [Nat.cast_zero, mul_zero, sub_zero, inv_one, mul_one, centralBinomWeight_zero] at h1
  have hneg : ∑ k ∈ Finset.Icc 1 n, centralBinomWeight k * (1 - 2 * (k : ℚ))⁻¹ = -A := by
    dsimp only [A]; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 1 - 2 * (k : ℚ) = -(2 * (k : ℚ) - 1) by ring, inv_neg, div_eq_mul_inv]; ring
  have h2 := sum_centralBinomWeight_div_two_mul_sub_one_mul_one_sub_oddHarmonic_zero n
  have hsplit : ∑ k ∈ Finset.Icc 1 n,
      centralBinomWeight k / (2 * (k : ℚ) - 1) * (1 - oddHarmonic (k - 1)) = A - S := by
    dsimp only [A, S]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-! ### Closed Forms from the Reversed and Symmetric Harmonic Identities -/

/-- Closed form for `∑_{k=0}^n 4^k C(2(n-k), n-k) k^r O_{n-k}` in terms of Stirling numbers
for all `n r : ℕ`. -/
theorem sum_four_pow_mul_centralBinom_sub_mul_oddHarmonic (n r : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (4 : ℚ) ^ k * (Nat.centralBinom (n - k) : ℚ) * (k : ℚ) ^ r * oddHarmonic (n - k) =
      (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) *
        ∑ k ∈ Finset.range (r + 1),
          (4 : ℚ) ^ k / (2 * (k : ℚ) + 1) * (k.factorial : ℚ) *
            (Nat.stirlingSecond r k : ℚ) * (n.choose k : ℚ) *
            (Nat.centralBinom k : ℚ)⁻¹ * (oddHarmonic (n + 1) - oddHarmonic (k + 1)) := by
  set L := ∑ k ∈ Finset.range (n + 1),
    (4 : ℚ) ^ k * (Nat.centralBinom (n - k) : ℚ) * (k : ℚ) ^ r * oddHarmonic (n - k)
  set Rtrunc := (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) *
    ∑ k ∈ Finset.range (min r n + 1), (4 : ℚ) ^ k / (2 * (k : ℚ) + 1) * (k.factorial : ℚ) *
      (Nat.stirlingSecond r k : ℚ) * (n.choose k : ℚ) * (Nat.centralBinom k : ℚ)⁻¹ *
      (oddHarmonic (n + 1) - oddHarmonic (k + 1))
  have h := sum_gould_rev_harmonicExt n r not_int_neg_half
  have hlhs :
      ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * Ring.choose (-1 / 2 : ℂ) (n - k) * (k : ℂ) ^ r *
            (harmonicExt (-1 / 2 : ℂ) - harmonicExt (-1 / 2 - (n : ℂ) + (k : ℂ))) =
        (-1 : ℂ) ^ n * (-2 : ℂ) * (4 : ℂ)⁻¹ ^ n * (L : ℂ) := by
    dsimp only [L]; push_cast; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [ringChoose_neg_half,
      show (-1 / 2 : ℂ) - (n : ℂ) + (k : ℂ) = -1 / 2 - ((n - k : ℕ) : ℂ) by
        rw [Nat.cast_sub hkn]; ring,
      harmonicExt_neg_half_sub_harmonicExt_neg_half_sub_nat, four_inv_pow_sub_complex hkn]
    linear_combination
      (-2 : ℂ) * (4 : ℂ)⁻¹ ^ n * (4 : ℂ) ^ k * (Nat.centralBinom (n - k) : ℂ) *
        (k : ℂ) ^ r * (oddHarmonic (n - k) : ℂ) * neg_one_pow_mul_neg_one_pow_sub hkn
  have hrhs :
      (-1 : ℂ) ^ n * ∑ k ∈ Finset.range (min r n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) *
            Ring.choose ((n : ℂ) - (-1 / 2 : ℂ)) (n - k) *
            (harmonicExt ((k : ℂ) - (-1 / 2 : ℂ)) - harmonicExt ((n : ℂ) - (-1 / 2 : ℂ))) =
        (-1 : ℂ) ^ n * (-2 : ℂ) * (4 : ℂ)⁻¹ ^ n * (Rtrunc : ℂ) := by
    dsimp only [Rtrunc]; push_cast; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (min_le_right r n)
    rw [show (n : ℂ) - (-1 / 2 : ℂ) = (n : ℂ) + 1 / 2 by ring,
      show (k : ℂ) - (-1 / 2 : ℂ) = (k : ℂ) + 1 / 2 by ring,
      ringChoose_nat_add_half_sub hkn, harmonicExt_nat_add_half_sub]; ring
  rw [hlhs, hrhs] at h
  have htrunc : L = Rtrunc := by exact_mod_cast mul_left_cancel₀ (half_cancel_ne_zero n) h
  rw [htrunc]; dsimp only [Rtrunc]; congr 1
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left r n))) ?_
  intro k hk hknot
  have hkn : n < k := by
    have : min r n < k :=
      Nat.lt_of_not_ge (fun hle ↦ hknot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
    have : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    omega
  simp [Nat.choose_eq_zero_of_lt hkn]

/-- Closed form for `∑_{k=0}^{n-1} 4^k / (2(n-k) - 1) C(2(n-k), n-k) k^r (1 - O_{n-k-1})` for
all `n r : ℕ`. -/
theorem sum_four_pow_div_two_mul_sub_one_mul_centralBinom_sub (n r : ℕ) :
    ∑ k ∈ Finset.range n,
        (4 : ℚ) ^ k / (2 * ((n - k : ℕ) : ℚ) - 1) * (Nat.centralBinom (n - k) : ℚ) *
          (k : ℚ) ^ r * (1 - oddHarmonic (n - k - 1)) =
      (Nat.centralBinom n : ℚ) *
        ∑ k ∈ Finset.range (r + 1),
          (4 : ℚ) ^ k * (Nat.centralBinom k : ℚ)⁻¹ * (k.factorial : ℚ) *
            (Nat.stirlingSecond r k : ℚ) * (n.choose k : ℚ) *
            (oddHarmonic n - oddHarmonic k) := by
  set L := ∑ k ∈ Finset.range n,
    (4 : ℚ) ^ k / (2 * ((n - k : ℕ) : ℚ) - 1) * (Nat.centralBinom (n - k) : ℚ) *
      (k : ℚ) ^ r * (1 - oddHarmonic (n - k - 1))
  set Rtrunc := (Nat.centralBinom n : ℚ) * ∑ k ∈ Finset.range (min r n + 1),
    (4 : ℚ) ^ k * (Nat.centralBinom k : ℚ)⁻¹ * (k.factorial : ℚ) *
      (Nat.stirlingSecond r k : ℚ) * (n.choose k : ℚ) * (oddHarmonic n - oddHarmonic k)
  have h := sum_gould_rev_harmonicExt n r not_int_one_half
  have hsplit :
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * Ring.choose (1 / 2 : ℂ) (n - k) * (k : ℂ) ^ r *
          (harmonicExt (1 / 2 : ℂ) - harmonicExt (1 / 2 - (n : ℂ) + (k : ℂ))) =
        ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k * Ring.choose (1 / 2 : ℂ) (n - k) * (k : ℂ) ^ r *
          (harmonicExt (1 / 2 : ℂ) - harmonicExt (1 / 2 - (n : ℂ) + (k : ℂ))) := by
    rw [Finset.sum_range_succ]; simp
  rw [hsplit] at h
  have hlhs :
      ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k * Ring.choose (1 / 2 : ℂ) (n - k) * (k : ℂ) ^ r *
          (harmonicExt (1 / 2 : ℂ) - harmonicExt (1 / 2 - (n : ℂ) + (k : ℂ))) =
        (-1 : ℂ) ^ n * (-2 : ℂ) * (4 : ℂ)⁻¹ ^ n * (L : ℂ) := by
    dsimp only [L]; push_cast; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt (Finset.mem_range.mp hk)
    have hnk_ne : n - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
    rw [ringChoose_one_half,
      show (1 / 2 : ℂ) - (n : ℂ) + (k : ℂ) = 1 / 2 - ((n - k : ℕ) : ℂ) by
        rw [Nat.cast_sub hkn]; ring,
      harmonicExt_half_sub_harmonicExt_half_sub_nat, ite_eq_right hnk_ne,
      four_inv_pow_sub_complex hkn]
    simp only [div_eq_mul_inv]
    linear_combination
      2 * (4 : ℂ)⁻¹ ^ n * (4 : ℂ) ^ k * (2 * ((n - k : ℕ) : ℂ) - 1)⁻¹ *
        (Nat.centralBinom (n - k) : ℂ) * (k : ℂ) ^ r *
        (1 - (oddHarmonic (n - k - 1) : ℂ)) * neg_one_pow_mul_neg_one_pow_sub_succ hkn
  have hrhs :
      (-1 : ℂ) ^ n * ∑ k ∈ Finset.range (min r n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) *
            Ring.choose ((n : ℂ) - (1 / 2 : ℂ)) (n - k) *
            (harmonicExt ((k : ℂ) - (1 / 2 : ℂ)) - harmonicExt ((n : ℂ) - (1 / 2 : ℂ))) =
        (-1 : ℂ) ^ n * (-2 : ℂ) * (4 : ℂ)⁻¹ ^ n * (Rtrunc : ℂ) := by
    dsimp only [Rtrunc]; push_cast; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (min_le_right r n)
    rw [ringChoose_nat_sub_half hkn, harmonicExt_nat_sub_half_sub]; ring
  rw [hlhs, hrhs] at h
  have htrunc : L = Rtrunc := by exact_mod_cast mul_left_cancel₀ (half_cancel_ne_zero n) h
  rw [htrunc]; dsimp only [Rtrunc]; congr 1
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left r n))) ?_
  intro k hk hknot
  have hkn : n < k := by
    have : min r n < k :=
      Nat.lt_of_not_ge (fun hle ↦ hknot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
    have : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    omega
  simp [Nat.choose_eq_zero_of_lt hkn]

/-- Alternating central-binomial odd-harmonic identity from the `t = -1/2` specialization of the
symmetric reversed identity, for all `n r : ℕ`. -/
theorem sum_alternating_choose_div_centralBinom_mul_oddHarmonic_sub (n r : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k / (2 * (k : ℚ) + 1) * (n.choose k : ℚ) * (4 : ℚ) ^ k *
          (Nat.centralBinom k : ℚ)⁻¹ * (k : ℚ) ^ r *
          (oddHarmonic (n + 1) - oddHarmonic (k + 1)) =
      (2 * (n : ℚ) + 1)⁻¹ * (Nat.centralBinom n : ℚ)⁻¹ *
        ∑ k ∈ Finset.range (min r n + 1),
          (-1 : ℚ) ^ k * (k.factorial : ℚ) * (Nat.stirlingSecond r k : ℚ) * (4 : ℚ) ^ k *
            (Nat.centralBinom (n - k) : ℚ) * oddHarmonic (n - k) := by
  set L := ∑ k ∈ Finset.range (n + 1),
    (-1 : ℚ) ^ k / (2 * (k : ℚ) + 1) * (n.choose k : ℚ) * (4 : ℚ) ^ k *
      (Nat.centralBinom k : ℚ)⁻¹ * (k : ℚ) ^ r * (oddHarmonic (n + 1) - oddHarmonic (k + 1))
  set R := ∑ k ∈ Finset.range (min r n + 1),
    (-1 : ℚ) ^ k * (k.factorial : ℚ) * (Nat.stirlingSecond r k : ℚ) * (4 : ℚ) ^ k *
      (Nat.centralBinom (n - k) : ℚ) * oddHarmonic (n - k)
  have h := sum_gould_symm_harmonicExt n r not_int_neg_half
  have hlhs :
      ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ (n - k) * Ring.choose ((n : ℂ) - (-1 / 2 : ℂ)) (n - k) * (k : ℂ) ^ r *
            (harmonicExt ((k : ℂ) - (-1 / 2 : ℂ)) - harmonicExt ((n : ℂ) - (-1 / 2 : ℂ))) =
        (-1 : ℂ) ^ n * (-2 : ℂ) * (4 : ℂ)⁻¹ ^ n *
          ((((2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ)) * L : ℚ) : ℂ) := by
    dsimp only [L]; push_cast; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show (n : ℂ) - (-1 / 2 : ℂ) = (n : ℂ) + 1 / 2 by ring,
      show (k : ℂ) - (-1 / 2 : ℂ) = (k : ℂ) + 1 / 2 by ring,
      ringChoose_nat_add_half_sub hkn, harmonicExt_nat_add_half_sub, neg_one_pow_sub_complex hkn]
    ring
  have hrhs :
      ∑ k ∈ Finset.range (min r n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose (-1 / 2 : ℂ) (n - k) *
            (harmonicExt (-1 / 2 : ℂ) - harmonicExt (-1 / 2 - (n : ℂ) + (k : ℂ))) =
        (-1 : ℂ) ^ n * (-2 : ℂ) * (4 : ℂ)⁻¹ ^ n * (R : ℂ) := by
    dsimp only [R]; push_cast; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (min_le_right r n)
    rw [ringChoose_neg_half,
      show (-1 / 2 : ℂ) - (n : ℂ) + (k : ℂ) = -1 / 2 - ((n - k : ℕ) : ℂ) by
        rw [Nat.cast_sub hkn]; ring,
      harmonicExt_neg_half_sub_harmonicExt_neg_half_sub_nat,
      neg_one_pow_sub_complex hkn, four_inv_pow_sub_complex hkn]; ring
  rw [hlhs, hrhs] at h
  have hq : ((2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ)) * L = R := by
    exact_mod_cast mul_left_cancel₀ (half_cancel_ne_zero n) h
  have hc_ne : (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) ≠ 0 :=
    mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n))
  rw [← mul_inv]; exact (eq_inv_mul_iff_mul_eq₀ hc_ne).mpr hq

/-- Alternating central-binomial odd-harmonic identity when `r ≤ n`, summed to `r`. -/
theorem sum_alternating_choose_div_centralBinom_mul_oddHarmonic_sub_of_le
    {n r : ℕ} (hrn : r ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k / (2 * (k : ℚ) + 1) * (n.choose k : ℚ) * (4 : ℚ) ^ k *
          (Nat.centralBinom k : ℚ)⁻¹ * (k : ℚ) ^ r *
          (oddHarmonic (n + 1) - oddHarmonic (k + 1)) =
      (2 * (n : ℚ) + 1)⁻¹ * (Nat.centralBinom n : ℚ)⁻¹ *
        ∑ k ∈ Finset.range (r + 1),
          (-1 : ℚ) ^ k * (k.factorial : ℚ) * (Nat.stirlingSecond r k : ℚ) * (4 : ℚ) ^ k *
            (Nat.centralBinom (n - k) : ℚ) * oddHarmonic (n - k) := by
  simpa [Nat.min_eq_left hrn] using sum_alternating_choose_div_centralBinom_mul_oddHarmonic_sub n r

private lemma prod_range_half_add (n : ℕ) :
    ∏ j ∈ Finset.range (n + 1), ((1 / 2 : ℚ) + j) =
      (n.factorial : ℚ) * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) / (2 * 4 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hrec := congr_arg (Nat.cast : ℕ → ℚ) (Nat.succ_mul_centralBinom_succ n)
    push_cast at hrec
    have h4 : (4 : ℚ) ^ n ≠ 0 := by positivity
    rw [show ((1 / 2 : ℚ) + ((n + 1 : ℕ) : ℚ)) = (2 * (n : ℚ) + 3) / 2 by push_cast; ring,
      Nat.factorial_succ, pow_succ']; push_cast; field_simp [h4]
    linear_combination -(2 * (2 * (n : ℚ) + 3)) * hrec

private lemma sum_alternating_choose_div_two_mul_add_one (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) / (2 * (k : ℚ) + 1) =
      (4 : ℚ) ^ n / (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ)⁻¹ := by
  have h := sum_neg_one_pow_choose_div_add n
    (fun j _ ↦ by positivity : ∀ j ≤ n, (1 / 2 : ℚ) + j ≠ 0)
  rw [prod_range_half_add] at h
  have hmul := congr_arg (fun t : ℚ ↦ (1 / 2 : ℚ) * t) h
  rw [Finset.mul_sum] at hmul
  have hlhs : ∑ k ∈ Finset.range (n + 1),
      (1 / 2 : ℚ) * ((-1 : ℚ) ^ k * (n.choose k : ℚ) * ((1 / 2 : ℚ) + k)⁻¹) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) / (2 * (k : ℚ) + 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : 2 * (k : ℚ) + 1 ≠ 0 := by positivity
    rw [show (1 / 2 : ℚ) + k = (2 * (k : ℚ) + 1) / 2 by ring]; field_simp [hk]
  have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h2n : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
  have hcb : (Nat.centralBinom n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n)
  rw [hlhs] at hmul; rw [hmul]; field_simp [hf, h2n, hcb]

/-- Alternating central-binomial identity
`∑_{k=0}^n (-1)^k 4^k / (2k + 1) C(n, k) C(2k, k)⁻¹ = (2n + 1)⁻¹`. -/
theorem sum_alternating_choose_div_two_mul_add_one_centralBinom (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * (4 : ℚ) ^ k / (2 * (k : ℚ) + 1) *
          (n.choose k : ℚ) * (Nat.centralBinom k : ℚ)⁻¹ =
      (2 * (n : ℚ) + 1)⁻¹ := by
  have hfwd : ∀ m : ℕ,
      (4 : ℚ) ^ m / (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ)⁻¹ =
        ∑ k ∈ Finset.range (m + 1), (-1 : ℚ) ^ k * (m.choose k : ℚ) * (2 * (k : ℚ) + 1)⁻¹ :=
    fun m ↦ by simpa [div_eq_mul_inv] using (sum_alternating_choose_div_two_mul_add_one m).symm
  have hinv := ((binomial_inversion_ring
    (fun k ↦ (2 * (k : ℚ) + 1)⁻¹)
    (fun k ↦ (4 : ℚ) ^ k / (2 * (k : ℚ) + 1) * (Nat.centralBinom k : ℚ)⁻¹)).mp hfwd n).symm
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hinv; ring

/-- Alternating central-binomial odd-harmonic identity
`∑_{k=0}^n (-1)^k / (2k + 1) C(n, k) 4^k C(2k, k)⁻¹ O_{k+1} = (2n + 1)⁻²`. -/
theorem sum_alternating_choose_div_centralBinom_mul_oddHarmonic_succ (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k / (2 * (k : ℚ) + 1) * (n.choose k : ℚ) * (4 : ℚ) ^ k *
          (Nat.centralBinom k : ℚ)⁻¹ * oddHarmonic (k + 1) =
      ((2 * (n : ℚ) + 1) ^ 2)⁻¹ := by
  set B := ∑ k ∈ Finset.range (n + 1),
    (-1 : ℚ) ^ k * (4 : ℚ) ^ k / (2 * (k : ℚ) + 1) * (n.choose k : ℚ) * (Nat.centralBinom k : ℚ)⁻¹
  set S := ∑ k ∈ Finset.range (n + 1),
    (-1 : ℚ) ^ k / (2 * (k : ℚ) + 1) * (n.choose k : ℚ) * (4 : ℚ) ^ k *
      (Nat.centralBinom k : ℚ)⁻¹ * oddHarmonic (k + 1)
  have h0 := sum_alternating_choose_div_centralBinom_mul_oddHarmonic_sub_of_le (Nat.zero_le n)
  rw [Finset.range_one, Finset.sum_singleton] at h0
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Nat.stirlingSecond_zero,
    Nat.sub_zero, mul_one] at h0
  have hsplit : ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k / (2 * (k : ℚ) + 1) * (n.choose k : ℚ) *
      (4 : ℚ) ^ k * (Nat.centralBinom k : ℚ)⁻¹ * (oddHarmonic (n + 1) - oddHarmonic (k + 1)) =
      oddHarmonic (n + 1) * B - S := by
    dsimp only [B, S]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hbase : B = (2 * (n : ℚ) + 1)⁻¹ :=
    sum_alternating_choose_div_two_mul_add_one_centralBinom n
  have hcbn : (Nat.centralBinom n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n)
  have hrhs : (2 * (n : ℚ) + 1)⁻¹ * (Nat.centralBinom n : ℚ)⁻¹ *
      ((Nat.centralBinom n : ℚ) * oddHarmonic n) = (2 * (n : ℚ) + 1)⁻¹ * oddHarmonic n := by
    field_simp [hcbn]
  rw [hsplit, hbase, hrhs] at h0
  have hstep : oddHarmonic (n + 1) * (2 * (n : ℚ) + 1)⁻¹ -
      (2 * (n : ℚ) + 1)⁻¹ * oddHarmonic n = ((2 * (n : ℚ) + 1) ^ 2)⁻¹ := by
    rw [oddHarmonic_succ]; have h2n : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp [h2n]; ring
  linarith

/-- Binomial-transform evaluation
`∑_{k=0}^n (-1)^k C(n, k) (2k + 1)⁻² = 4^n / (2n + 1) C(2n, n)⁻¹ O_{n+1}`. -/
theorem sum_alternating_choose_div_two_mul_add_one_sq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * ((2 * (k : ℚ) + 1) ^ 2)⁻¹ =
      (4 : ℚ) ^ n / (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ)⁻¹ * oddHarmonic (n + 1) := by
  have hfwd : ∀ m : ℕ,
      ((2 * (m : ℚ) + 1) ^ 2)⁻¹ =
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ k * (m.choose k : ℚ) *
            ((4 : ℚ) ^ k / (2 * (k : ℚ) + 1) * (Nat.centralBinom k : ℚ)⁻¹ *
              oddHarmonic (k + 1)) := by
    intro m; rw [← sum_alternating_choose_div_centralBinom_mul_oddHarmonic_succ m]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  exact ((binomial_inversion_ring
    (fun k ↦ (4 : ℚ) ^ k / (2 * (k : ℚ) + 1) * (Nat.centralBinom k : ℚ)⁻¹ * oddHarmonic (k + 1))
    (fun k ↦ ((2 * (k : ℚ) + 1) ^ 2)⁻¹)).mp hfwd n).symm

/-- Symmetric `t = 1/2` alternating central-binomial odd-harmonic identity, truncated at
`min (r + 1) n` so it holds for all `n r : ℕ`. -/
theorem sum_alternating_choose_inv_centralBinom_oddHarmonic_sub (n r : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * (n.choose k : ℚ) * (4 : ℚ) ^ k * (Nat.centralBinom k : ℚ)⁻¹ *
          (k : ℚ) ^ r * (oddHarmonic n - oddHarmonic k) =
      (Nat.centralBinom n : ℚ)⁻¹ *
        ∑ k ∈ Finset.range (min (r + 1) n),
          (-1 : ℚ) ^ k / (2 * ((n - k : ℕ) : ℚ) - 1) * (k.factorial : ℚ) *
            (Nat.stirlingSecond r k : ℚ) * (4 : ℚ) ^ k * (Nat.centralBinom (n - k) : ℚ) *
            (1 - oddHarmonic (n - k - 1)) := by
  set L := ∑ k ∈ Finset.range (n + 1),
    (-1 : ℚ) ^ k * (n.choose k : ℚ) * (4 : ℚ) ^ k * (Nat.centralBinom k : ℚ)⁻¹ *
      (k : ℚ) ^ r * (oddHarmonic n - oddHarmonic k)
  set R := ∑ k ∈ Finset.range (min (r + 1) n),
    (-1 : ℚ) ^ k / (2 * ((n - k : ℕ) : ℚ) - 1) * (k.factorial : ℚ) *
      (Nat.stirlingSecond r k : ℚ) * (4 : ℚ) ^ k * (Nat.centralBinom (n - k) : ℚ) *
      (1 - oddHarmonic (n - k - 1))
  have h := sum_gould_symm_harmonicExt n r not_int_one_half
  have hlhs :
      ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ (n - k) * Ring.choose ((n : ℂ) - (1 / 2 : ℂ)) (n - k) * (k : ℂ) ^ r *
            (harmonicExt ((k : ℂ) - (1 / 2 : ℂ)) - harmonicExt ((n : ℂ) - (1 / 2 : ℂ))) =
        (-1 : ℂ) ^ n * (-2 : ℂ) * (4 : ℂ)⁻¹ ^ n * (((Nat.centralBinom n : ℚ) * L : ℚ) : ℂ) := by
    dsimp only [L]; push_cast; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [ringChoose_nat_sub_half hkn, harmonicExt_nat_sub_half_sub, neg_one_pow_sub_complex hkn]
    ring
  have hrhs_trunc :
      ∑ k ∈ Finset.range (min r n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose (1 / 2 : ℂ) (n - k) *
            (harmonicExt (1 / 2 : ℂ) - harmonicExt (1 / 2 - (n : ℂ) + (k : ℂ))) =
        ∑ k ∈ Finset.range (min (r + 1) n),
          (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose (1 / 2 : ℂ) (n - k) *
            (harmonicExt (1 / 2 : ℂ) - harmonicExt (1 / 2 - (n : ℂ) + (k : ℂ))) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hknot ↦ ?_
    have hk_le_min : k ≤ min r n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkeq : k = n := by
      have hk_not_lt : ¬ k < min (r + 1) n := fun hlt ↦ hknot (Finset.mem_range.mpr hlt)
      omega
    subst hkeq; simp
  have hrhs :
      ∑ k ∈ Finset.range (min r n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) * Ring.choose (1 / 2 : ℂ) (n - k) *
            (harmonicExt (1 / 2 : ℂ) - harmonicExt (1 / 2 - (n : ℂ) + (k : ℂ))) =
        (-1 : ℂ) ^ n * (-2 : ℂ) * (4 : ℂ)⁻¹ ^ n * (R : ℂ) := by
    rw [hrhs_trunc]; dsimp only [R]; push_cast; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn_lt : k < n := (Finset.mem_range.mp hk).trans_le (min_le_right (r + 1) n)
    have hkn : k ≤ n := Nat.le_of_lt hkn_lt
    have hnk_ne : n - k ≠ 0 := by omega
    rw [ringChoose_one_half,
      show (1 / 2 : ℂ) - (n : ℂ) + (k : ℂ) = 1 / 2 - ((n - k : ℕ) : ℂ) by
        rw [Nat.cast_sub hkn]; ring,
      harmonicExt_half_sub_harmonicExt_half_sub_nat, ite_eq_right hnk_ne,
      neg_one_pow_sub_succ_complex hkn, four_inv_pow_sub_complex hkn]; ring
  rw [hlhs, hrhs] at h
  have hq : (Nat.centralBinom n : ℚ) * L = R := by
    exact_mod_cast mul_left_cancel₀ (half_cancel_ne_zero n) h
  have hcbnq : (Nat.centralBinom n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n)
  exact (eq_inv_mul_iff_mul_eq₀ hcbnq).mpr hq

/-- Symmetric `t = 1/2` alternating central-binomial odd-harmonic identity when `r < n`. -/
theorem sum_alternating_choose_inv_centralBinom_oddHarmonic_sub_of_lt
    {n r : ℕ} (hrn : r < n) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * (n.choose k : ℚ) * (4 : ℚ) ^ k * (Nat.centralBinom k : ℚ)⁻¹ *
          (k : ℚ) ^ r * (oddHarmonic n - oddHarmonic k) =
      (Nat.centralBinom n : ℚ)⁻¹ *
        ∑ k ∈ Finset.range (r + 1),
          (-1 : ℚ) ^ k / (2 * ((n - k : ℕ) : ℚ) - 1) * (k.factorial : ℚ) *
            (Nat.stirlingSecond r k : ℚ) * (4 : ℚ) ^ k * (Nat.centralBinom (n - k) : ℚ) *
            (1 - oddHarmonic (n - k - 1)) := by
  simpa [Nat.min_eq_left (Nat.succ_le_of_lt hrn)] using
    sum_alternating_choose_inv_centralBinom_oddHarmonic_sub n r

/-- Specialization `r = 0` for `1 ≤ n`:
`∑_{k=0}^n (-1)^k C(n, k) 4^k C(2k, k)⁻¹ (O_n - O_k) = (1 - O_{n-1}) / (2n - 1)`. -/
theorem sum_alternating_choose_inv_centralBinom_oddHarmonic_sub_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * (n.choose k : ℚ) * (4 : ℚ) ^ k * (Nat.centralBinom k : ℚ)⁻¹ *
          (oddHarmonic n - oddHarmonic k) =
      (1 - oddHarmonic (n - 1)) / (2 * (n : ℚ) - 1) := by
  have h := sum_alternating_choose_inv_centralBinom_oddHarmonic_sub_of_lt hn
  rw [Finset.range_one, Finset.sum_singleton] at h
  simp only [pow_zero, mul_one, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one,
    Nat.stirlingSecond_zero] at h
  have hcbn : (Nat.centralBinom n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n)
  rw [h]; field_simp [hcbn]

/-- Alternating central-binomial odd-harmonic identity
`∑_{k=0}^n (-1)^k C(n, k) 4^k C(2k, k)⁻¹ O_k = -2n / (2n - 1)^2` for all `n : ℕ`. -/
theorem sum_alternating_choose_inv_centralBinom_mul_oddHarmonic (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * (n.choose k : ℚ) * (4 : ℚ) ^ k *
          (Nat.centralBinom k : ℚ)⁻¹ * oddHarmonic k =
      -(2 * (n : ℚ)) / (2 * (n : ℚ) - 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · set B := ∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ k * (n.choose k : ℚ) * (4 : ℚ) ^ k * (Nat.centralBinom k : ℚ)⁻¹
    set S := ∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ k * (n.choose k : ℚ) * (4 : ℚ) ^ k * (Nat.centralBinom k : ℚ)⁻¹ * oddHarmonic k
    have hsub := sum_alternating_choose_inv_centralBinom_oddHarmonic_sub_zero hn
    have hbase' : B = -(2 * (n : ℚ) - 1)⁻¹ := by
      have hterm : ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ k * (n.choose k : ℚ) * (centralBinomWeight k)⁻¹ = B := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [centralBinomWeight_def, inv_div]; ring
      rw [← hterm, sum_neg_one_pow_choose_inv_centralBinomWeight n,
        show 1 - 2 * (n : ℚ) = -(2 * (n : ℚ) - 1) by ring, inv_neg]
    have hsplit : ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * (4 : ℚ) ^ k *
        (Nat.centralBinom k : ℚ)⁻¹ * (oddHarmonic n - oddHarmonic k) = oddHarmonic n * B - S := by
      dsimp only [B, S]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, hbase', div_eq_mul_inv] at hsub
    have hO : oddHarmonic n - oddHarmonic (n - 1) = (2 * (n : ℚ) - 1)⁻¹ := by
      conv_lhs => rw [(Nat.sub_add_cancel hn).symm, oddHarmonic_succ]
      push_cast [Nat.cast_sub hn]; ring_nf
    have h1n : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have hden : 2 * (n : ℚ) - 1 ≠ 0 := by linarith
    have hcomb : S = -((oddHarmonic n - oddHarmonic (n - 1)) + 1) * (2 * (n : ℚ) - 1)⁻¹ := by
      linarith
    rw [hcomb, hO]; field_simp [hden]; ring

/-- Binomial-transform evaluation
`∑_{k=0}^n (-1)^k C(n, k) (2k / (2k - 1)^2) = -4^n C(2n, n)⁻¹ O_n` for all `n : ℕ`. -/
theorem sum_alternating_choose_mul_two_mul_div_sq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * (n.choose k : ℚ) * (2 * (k : ℚ) / (2 * (k : ℚ) - 1) ^ 2) =
      -(4 : ℚ) ^ n * (Nat.centralBinom n : ℚ)⁻¹ * oddHarmonic n := by
  have hfwd : ∀ m : ℕ,
      -(2 * (m : ℚ)) / (2 * (m : ℚ) - 1) ^ 2 =
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ k * (m.choose k : ℚ) *
            ((4 : ℚ) ^ k * (Nat.centralBinom k : ℚ)⁻¹ * oddHarmonic k) := by
    intro m; rw [← sum_alternating_choose_inv_centralBinom_mul_oddHarmonic m]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hinv := ((binomial_inversion_ring
    (fun k ↦ (4 : ℚ) ^ k * (Nat.centralBinom k : ℚ)⁻¹ * oddHarmonic k)
    (fun k ↦ -(2 * (k : ℚ)) / (2 * (k : ℚ) - 1) ^ 2)).mp hfwd n).symm
  have hneg := congr_arg Neg.neg hinv
  have hrhs_eq :
      -((4 : ℚ) ^ n * (Nat.centralBinom n : ℚ)⁻¹ * oddHarmonic n) =
        -(4 : ℚ) ^ n * (Nat.centralBinom n : ℚ)⁻¹ * oddHarmonic n := by ring
  rw [← Finset.sum_neg_distrib, hrhs_eq] at hneg
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hneg; ring

end Papers.arxiv_2505_09636
