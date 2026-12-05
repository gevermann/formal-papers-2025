module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Marc Chamberland and Karl Dilcher, "Sums of the floor
function related to class numbers of imaginary quadratic fields",
arXiv:2510.04387 (2025-10-05), https://arxiv.org/abs/2510.04387v1. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2510_04387/README.md. -/

public import PaperLib.NumberTheory.QuadraticOrder.ImaginaryClassNumber
public import Papers.arxiv_2510_04387.FloorSums
public import Papers.arxiv_2510_04387.OddPrimeCases
public import Papers.arxiv_2510_04387.QuadraticResidues

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Evaluations of `f(p^α)` at Prime Powers

Lean 4 formalization of Section 6 of Marc Chamberland and Karl Dilcher, *Sums of the floor
function related to class numbers of imaginary quadratic fields*
(`floor11.tex`, `arXiv:2510.04387`).

## Main declarations

* `sq_mod_prime_pow_mul` (Lemma 6.3(a), `(6.12)`):
  `Rem((kp)^2 ÷ p^(α+2)) = p^2 * Rem(k^2 ÷ p^α)`.
* `not_sq_mod_prime_pow_inj_at_two`, `not_sq_mod_prime_pow_inj`, and
  `sq_mod_odd_prime_pow_injOn` (Lemma 6.3(b), `(6.13)`):
  counterexample at `p = 2` (`r = 1, α = 0`), negation of the unrestricted statement,
  and repaired injectivity for all odd primes `p ≠ 2`, together with `sq_mod_two_pow_odd_injOn`
  on the odd-index range `0 ≤ ℓ ≤ 2^(α-1) - 1` modulo `2^(α+2)`.
* `sq_mod_two_pow_symm` (Lemma 6.3(c), `(6.14)`) & `sq_odd_mod_two_pow_mod_eight`
  (Lemma 6.3(d), `(6.15)`).
* `sum_sq_mod_two_pow_even`, `sum_sq_mod_two_pow_odd` (Lemma 6.2(a), `(6.6)`–`(6.7)`),
  `sum_sq_mod_prime_pow_even_of_mod_four_eq_one`, `sum_sq_mod_prime_pow_odd_of_mod_four_eq_one`
  (Lemma 6.2(b), `(6.8)`–`(6.9)`), and
  `sum_sq_mod_prime_pow_even_of_mod_four_eq_three`, `sum_sq_mod_prime_pow_odd_of_mod_four_eq_three`
  (Lemma 6.2(c), `(6.10)`–`(6.11)`).
* `bouniakowskiDefect_two_pow_even`, `bouniakowskiDefect_two_pow_odd` (Proposition 6.1(a),
  `(6.1)`–`(6.2)`), `bouniakowskiDefect_prime_pow_even_of_mod_four_eq_one`,
  `bouniakowskiDefect_prime_pow_odd_of_mod_four_eq_one` (Proposition 6.1(b), `(6.3)`), and
  `bouniakowskiDefect_prime_pow_even_of_mod_four_eq_three`,
  `bouniakowskiDefect_prime_pow_odd_of_mod_four_eq_three` (Proposition 6.1(c), `(6.4)`–`(6.5)`).
-/

@[expose] public section

namespace Papers.arxiv_2510_04387

/-! ### Lemma 6.3: Modular Square Identities and Injectivity -/

/-- **Lemma 6.3(a) (`(6.12)`).** For any `p, k, α : ℕ`,
`Rem((kp)^2 ÷ p^(α+2)) = p^2 * Rem(k^2 ÷ p^α)`. -/
theorem sq_mod_prime_pow_mul (p k α : ℕ) :
    (k * p) ^ 2 % p ^ (α + 2) = p ^ 2 * (k ^ 2 % p ^ α) := by
  have h1 : (k * p) ^ 2 = p ^ 2 * k ^ 2 := by ring
  have h2 : p ^ (α + 2) = p ^ 2 * p ^ α := by
    rw [pow_add, mul_comm]
  rw [h1, h2, Nat.mul_mod_mul_left]

/-- **Statement discrepancy in Lemma 6.3(b) (`(6.13)`) at `p = 2`.** For `p = 2`, `r = 1`, and
`α = 0`, `Rem((2j + 1)^2 ÷ 4)` takes the same value `1` at `j = 0` and `j = 1`. -/
theorem not_sq_mod_prime_pow_inj_at_two :
    ∃ r α : ℕ, 1 ≤ r ∧ r ≤ 2 - 1 ∧
      ¬ Set.InjOn (fun j ↦ (j * 2 + r) ^ 2 % 2 ^ (α + 2))
        (Finset.Icc 0 (2 ^ (α + 1) - 1)) := by
  refine ⟨1, 0, le_rfl, le_rfl, fun hinj ↦ ?_⟩
  have h0 : 0 ∈ (Finset.Icc 0 (2 ^ (0 + 1) - 1) : Finset ℕ) := by decide
  have h1 : 1 ∈ (Finset.Icc 0 (2 ^ (0 + 1) - 1) : Finset ℕ) := by decide
  have heq : (0 * 2 + 1) ^ 2 % 2 ^ (0 + 2) = (1 * 2 + 1) ^ 2 % 2 ^ (0 + 2) := by decide
  exact absurd (hinj h0 h1 heq) (by decide)

/-- **Statement discrepancy in Lemma 6.3(b) (`(6.13)`).** The stated injectivity fails when
`p = 2`. -/
theorem not_sq_mod_prime_pow_inj :
    ¬ ∀ (p : ℕ), p.Prime → ∀ (r α : ℕ), 1 ≤ r → r ≤ p - 1 →
      Set.InjOn (fun j ↦ (j * p + r) ^ 2 % p ^ (α + 2))
        (Finset.Icc 0 (p ^ (α + 1) - 1)) := by
  intro h
  rcases not_sq_mod_prime_pow_inj_at_two with ⟨r, α, hr1, hr2, hnot⟩
  exact hnot (h 2 Nat.prime_two r α hr1 hr2)

/-- **Lemma 6.3(b) (`(6.13)`, repaired for odd primes).** For any odd prime `p`, fixed
`1 ≤ r ≤ p - 1`, and `α ≥ 0`, the remainders `Rem((jp + r)^2 ÷ p^(α+2))` are distinct for
`0 ≤ j ≤ p^(α+1) - 1`. -/
theorem sq_mod_odd_prime_pow_injOn
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ p - 1) (α : ℕ) :
    Set.InjOn (fun j ↦ (j * p + r) ^ 2 % p ^ (α + 2))
      (Finset.Icc 0 (p ^ (α + 1) - 1)) := by
  intro j hj k hk heq
  simp only [Finset.mem_coe, Finset.mem_Icc] at hj hk
  dsimp only at heq
  have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
  have hp_pow_pos : 0 < p ^ (α + 1) := pow_pos hp.out.pos _
  have hdvd_pow : (p : ℤ) ^ (α + 2) ∣
      (((j : ℤ) * p + r) ^ 2 - ((k : ℤ) * p + r) ^ 2) := by
    have hz : (((j * p + r) ^ 2 % p ^ (α + 2) : ℕ) : ZMod (p ^ (α + 2))) =
        (((k * p + r) ^ 2 % p ^ (α + 2) : ℕ) : ZMod (p ^ (α + 2))) := congrArg Nat.cast heq
    rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_pow] at hz
    have hsub : ((((j : ℤ) * p + r) ^ 2 - ((k : ℤ) * p + r) ^ 2 : ℤ) :
        ZMod (p ^ (α + 2))) = 0 := by
      push_cast at hz ⊢; exact sub_eq_zero.mpr hz
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
  have hfac : ((j : ℤ) * p + r) ^ 2 - ((k : ℤ) * p + r) ^ 2 =
      (((j : ℤ) + k) * p + 2 * r) * ((j : ℤ) - k) * p := by ring
  rw [hfac, pow_succ] at hdvd_pow
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.out.ne_zero
  have hdvd1 : (p : ℤ) ^ (α + 1) ∣ (((j : ℤ) + k) * p + 2 * r) * ((j : ℤ) - k) :=
    (mul_dvd_mul_iff_right hp0).mp hdvd_pow
  have hnot_dvd : ¬ (p : ℤ) ∣ (((j : ℤ) + k) * p + 2 * r) := by
    intro hdvd_p
    have hdvd_2r : (p : ℤ) ∣ 2 * (r : ℤ) := by
      have : 2 * (r : ℤ) = (((j : ℤ) + k) * p + 2 * r) - ((j : ℤ) + k) * p := by ring
      rw [this]
      exact dvd_sub hdvd_p (dvd_mul_left (p : ℤ) ((j : ℤ) + k))
    have hdvd_2r_nat : p ∣ 2 * r := Int.natCast_dvd_natCast.mp hdvd_2r
    rcases hp.out.dvd_mul.mp hdvd_2r_nat with hp_dvd2 | hp_dvdr
    · exact absurd (Nat.le_of_dvd (by decide) hp_dvd2) (by have := hp.out.two_le; omega)
    · exact absurd (Nat.le_of_dvd (by omega) hp_dvdr) (by omega)
  have hcop : IsCoprime ((p : ℤ) ^ (α + 1)) (((j : ℤ) + k) * p + 2 * r) :=
    ((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr hnot_dvd).pow_left
  have hdvd_jk : (p : ℤ) ^ (α + 1) ∣ (j : ℤ) - k := hcop.dvd_of_dvd_mul_left hdvd1
  rcases hdvd_jk with ⟨c, hc⟩
  have hj_lt : (j : ℤ) < (p : ℤ) ^ (α + 1) := by exact_mod_cast (by omega : j < p ^ (α + 1))
  have hk_lt : (k : ℤ) < (p : ℤ) ^ (α + 1) := by exact_mod_cast (by omega : k < p ^ (α + 1))
  have hp_pow_z : (0 : ℤ) < (p : ℤ) ^ (α + 1) := by exact_mod_cast hp_pow_pos
  have hc_lt : c < 1 := by nlinarith
  have hc_gt : -1 < c := by nlinarith
  have hc0 : c = 0 := by omega
  rw [hc0, mul_zero] at hc
  omega

/-- **Lemma 6.3(b) (`(6.13)`, odd-index repair at `p = 2, r = 1`).** For `α ≥ 1`, the
remainders `Rem((2ℓ + 1)^2 ÷ 2^(α+2))` are distinct for `0 ≤ ℓ ≤ 2^(α-1) - 1`. -/
theorem sq_mod_two_pow_odd_injOn {α : ℕ} (hα : 1 ≤ α) :
    Set.InjOn (fun ℓ ↦ (2 * ℓ + 1) ^ 2 % 2 ^ (α + 2))
      (Finset.Icc 0 (2 ^ (α - 1) - 1)) := by
  intro j hj k hk heq
  simp only [Finset.mem_coe, Finset.mem_Icc] at hj hk
  dsimp only at heq
  have hdvd_pow : (2 : ℤ) ^ (α + 2) ∣
      ((2 * (j : ℤ) + 1) ^ 2 - (2 * (k : ℤ) + 1) ^ 2) := by
    have hz : (((2 * j + 1) ^ 2 % 2 ^ (α + 2) : ℕ) : ZMod (2 ^ (α + 2))) =
        (((2 * k + 1) ^ 2 % 2 ^ (α + 2) : ℕ) : ZMod (2 ^ (α + 2))) := congrArg Nat.cast heq
    rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_pow] at hz
    have hsub : (((2 * (j : ℤ) + 1) ^ 2 - (2 * (k : ℤ) + 1) ^ 2 : ℤ) :
        ZMod (2 ^ (α + 2))) = 0 := by
      push_cast at hz ⊢; exact sub_eq_zero.mpr hz
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
  have hfac : (2 * (j : ℤ) + 1) ^ 2 - (2 * (k : ℤ) + 1) ^ 2 =
      ((j : ℤ) + k + 1) * ((j : ℤ) - k) * 4 := by ring
  have hpow2 : (2 : ℤ) ^ (α + 2) = (2 : ℤ) ^ α * 4 := by
    rw [pow_add]; norm_num
  rw [hfac, hpow2] at hdvd_pow
  have hdvd1 : (2 : ℤ) ^ α ∣ ((j : ℤ) + k + 1) * ((j : ℤ) - k) :=
    (mul_dvd_mul_iff_right (by decide : (4 : ℤ) ≠ 0)).mp hdvd_pow
  have hnot_two_dvd_sum_or_diff :
      ¬ (2 : ℤ) ∣ ((j : ℤ) + k + 1) ∨ ¬ (2 : ℤ) ∣ ((j : ℤ) - k) := by
    by_contra! hboth
    rcases hboth with ⟨h1, h2⟩
    have hsum : (2 : ℤ) ∣ ((j : ℤ) + k + 1) + ((j : ℤ) - k) := dvd_add h1 h2
    have hodd : ((j : ℤ) + k + 1) + ((j : ℤ) - k) = 2 * (j : ℤ) + 1 := by ring
    rw [hodd] at hsum
    omega
  have hdvd_jk : (2 : ℤ) ^ α ∣ (j : ℤ) - k := by
    rcases hnot_two_dvd_sum_or_diff with hnot1 | hnot2
    · have hcop : IsCoprime ((2 : ℤ) ^ α) ((j : ℤ) + k + 1) :=
        ((Nat.prime_iff_prime_int.mp Nat.prime_two).coprime_iff_not_dvd.mpr hnot1).pow_left
      exact hcop.dvd_of_dvd_mul_left hdvd1
    · exfalso
      have hcop : IsCoprime ((2 : ℤ) ^ α) ((j : ℤ) - k) :=
        ((Nat.prime_iff_prime_int.mp Nat.prime_two).coprime_iff_not_dvd.mpr hnot2).pow_left
      have hdvd_sum : (2 : ℤ) ^ α ∣ ((j : ℤ) + k + 1) := hcop.dvd_of_dvd_mul_right hdvd1
      have hpow_split : 2 ^ α = 2 * 2 ^ (α - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hα, pow_succ']
      have hpow_pos : 0 < 2 ^ (α - 1) := pow_pos (by decide) _
      have hsum_le : (j : ℤ) + k + 1 < (2 : ℤ) ^ α := by
        exact_mod_cast (by omega : j + k + 1 < 2 ^ α)
      rcases hdvd_sum with ⟨c, hc⟩
      have hpow_z : (0 : ℤ) < (2 : ℤ) ^ α := by exact_mod_cast (by omega : 0 < 2 ^ α)
      have hc_gt : 0 < c := by nlinarith
      have hc_lt : c < 1 := by nlinarith
      omega
  have hpow_split : 2 ^ α = 2 * 2 ^ (α - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hα, pow_succ']
  have hpow_pos : 0 < 2 ^ (α - 1) := pow_pos (by decide) _
  have hj_lt : (j : ℤ) < (2 : ℤ) ^ α := by exact_mod_cast (by omega : j < 2 ^ α)
  have hk_lt : (k : ℤ) < (2 : ℤ) ^ α := by exact_mod_cast (by omega : k < 2 ^ α)
  rcases hdvd_jk with ⟨c, hc⟩
  have hpow_z : (0 : ℤ) < (2 : ℤ) ^ α := by exact_mod_cast (by omega : 0 < 2 ^ α)
  have hc_lt : c < 1 := by nlinarith
  have hc_gt : -1 < c := by nlinarith
  have hc0 : c = 0 := by omega
  rw [hc0, mul_zero] at hc
  omega

/-- **Lemma 6.3(c) (`(6.14)`).** For `α ≥ 2` and `0 ≤ k ≤ 2^(α-1)`,
`Rem((2^(α-1) - k)^2 ÷ 2^α) = Rem(k^2 ÷ 2^α)`. -/
theorem sq_mod_two_pow_symm {α k : ℕ} (hα : 2 ≤ α) (hk : k ≤ 2 ^ (α - 1)) :
    (2 ^ (α - 1) - k) ^ 2 % 2 ^ α = k ^ 2 % 2 ^ α := by
  have hid : (2 ^ (α - 1) - k) ^ 2 + 2 ^ α * k = 2 ^ (2 * α - 2) + k ^ 2 := by
    have hpow2 : 2 ^ α = 2 * 2 ^ (α - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ α), pow_succ']
    have hpow2z : (2 : ℤ) ^ α = 2 * (2 : ℤ) ^ (α - 1) := by exact_mod_cast hpow2
    have hz : (((2 ^ (α - 1) - k) ^ 2 + 2 ^ α * k : ℕ) : ℤ) =
        ((2 ^ (2 * α - 2) + k ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sub hk]
      have hsq : ((2 : ℤ) ^ (α - 1)) ^ 2 = (2 : ℤ) ^ (2 * α - 2) := by
        rw [← pow_mul]
        congr 1
        omega
      push_cast
      rw [hpow2z]
      linear_combination hsq
    exact_mod_cast hz
  have hdvd : 2 ^ α ∣ 2 ^ (2 * α - 2) := pow_dvd_pow 2 (by omega)
  rcases hdvd with ⟨q, hq⟩
  have hlhs : ((2 ^ (α - 1) - k) ^ 2 + 2 ^ α * k) % 2 ^ α = (2 ^ (α - 1) - k) ^ 2 % 2 ^ α := by
    rw [mul_comm (2 ^ α) k, Nat.add_mul_mod_self_right]
  rw [← hlhs, hid, hq, Nat.mul_add_mod]

/-- **Lemma 6.3(d) (`(6.15)`).** For any `ℓ ≥ 0` and `α ≥ 1`,
`Rem((2ℓ + 1)^2 ÷ 2^(α+2)) ≡ 1 (mod 8)`. -/
theorem sq_odd_mod_two_pow_mod_eight (ℓ : ℕ) {α : ℕ} (hα : 1 ≤ α) :
    (2 * ℓ + 1) ^ 2 % 2 ^ (α + 2) % 8 = 1 := by
  have hdvd8 : 8 ∣ 2 ^ (α + 2) := by
    have : 8 = 2 ^ 3 := by decide
    rw [this]
    exact pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd8]
  have hsq : (2 * ℓ + 1) ^ 2 = 8 * (ℓ * (ℓ + 1) / 2) + 1 := by
    have hev : 2 ∣ ℓ * (ℓ + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self ℓ)
    have h2 : 2 * (ℓ * (ℓ + 1) / 2) = ℓ * (ℓ + 1) := Nat.mul_div_cancel' hev
    linarith [show (2 * ℓ + 1) ^ 2 = 4 * (ℓ * (ℓ + 1)) + 1 by ring]
  rw [hsq, Nat.mul_add_mod]

/-! ### Auxiliary Summation Identities for Lemma 6.2 -/

private lemma sum_sq_mod_two_pow_odd_range {α : ℕ} (hα : 1 ≤ α) :
    ∑ ℓ ∈ Finset.range (2 ^ (α - 1)), ((2 * ℓ + 1) ^ 2 % 2 ^ (α + 2)) =
      2 ^ (α - 1) + 4 * (2 ^ (α - 1) - 1) * 2 ^ (α - 1) := by
  let S := Finset.range (2 ^ (α - 1))
  let f : ℕ → ℕ := fun ℓ ↦ ((2 * ℓ + 1) ^ 2 % 2 ^ (α + 2)) / 8
  have hpow_split : 2 ^ (α + 2) = 8 * 2 ^ (α - 1) := by
    have : 2 ^ (α + 2) = 2 ^ 3 * 2 ^ (α - 1) := by
      rw [← pow_add]; congr 1; omega
    simpa using this
  have hmod8 : ∀ ℓ, (2 * ℓ + 1) ^ 2 % 2 ^ (α + 2) = 8 * f ℓ + 1 := by
    intro ℓ
    have h1 := sq_odd_mod_two_pow_mod_eight ℓ hα
    have h2 := Nat.div_add_mod ((2 * ℓ + 1) ^ 2 % 2 ^ (α + 2)) 8
    dsimp [f]; omega
  have hf_mem : ∀ ℓ ∈ S, f ℓ ∈ S := by
    intro ℓ _
    simp only [S, Finset.mem_range]
    have hlt := Nat.mod_lt ((2 * ℓ + 1) ^ 2) (pow_pos (by decide : 0 < 2) (α + 2))
    have h1 := hmod8 ℓ
    omega
  have hf_inj : Set.InjOn f S := by
    intro a ha b hb hab
    simp only [S, Finset.coe_range, Set.mem_Iio] at ha hb
    have hpow_pos : 0 < 2 ^ (α - 1) := pow_pos (by decide) _
    have ha' : a ∈ (Finset.Icc 0 (2 ^ (α - 1) - 1) : Finset ℕ) :=
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    have hb' : b ∈ (Finset.Icc 0 (2 ^ (α - 1) - 1) : Finset ℕ) :=
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    have heq : (2 * a + 1) ^ 2 % 2 ^ (α + 2) = (2 * b + 1) ^ 2 % 2 ^ (α + 2) := by
      rw [hmod8 a, hmod8 b, hab]
    exact sq_mod_two_pow_odd_injOn hα ha' hb' heq
  have hbij : Finset.image f S = S :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr hf_mem)
      (by rw [Finset.card_image_of_injOn hf_inj])
  have hsum_f : ∑ ℓ ∈ S, f ℓ = ∑ q ∈ S, q := by
    conv_rhs => rw [← hbij]
    rw [Finset.sum_image hf_inj]
  have hrange_id : ∑ q ∈ S, q = (2 ^ (α - 1) - 1) * 2 ^ (α - 1) / 2 := by
    simpa [S, mul_comm] using Finset.sum_range_id (2 ^ (α - 1))
  calc
    ∑ ℓ ∈ S, ((2 * ℓ + 1) ^ 2 % 2 ^ (α + 2))
      = ∑ ℓ ∈ S, (8 * f ℓ + 1) := Finset.sum_congr rfl fun ℓ _ ↦ hmod8 ℓ
    _ = 8 * (∑ ℓ ∈ S, f ℓ) + 2 ^ (α - 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, Nat.cast_id, mul_one]
    _ = 8 * ((2 ^ (α - 1) - 1) * 2 ^ (α - 1) / 2) + 2 ^ (α - 1) := by rw [hsum_f, hrange_id]
    _ = 2 ^ (α - 1) + 4 * (2 ^ (α - 1) - 1) * 2 ^ (α - 1) := by
        have hev : 2 ∣ (2 ^ (α - 1) - 1) * 2 ^ (α - 1) := by
          rw [mul_comm]; exact even_iff_two_dvd.mp (Nat.even_mul_pred_self _)
        have h2 := Nat.mul_div_cancel' hev
        linarith [show 4 * (2 ^ (α - 1) - 1) * 2 ^ (α - 1) =
          4 * ((2 ^ (α - 1) - 1) * 2 ^ (α - 1)) by ring]

private lemma sum_sq_mod_odd_prime_pow_shift
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (α : ℕ) :
    ∑ r ∈ Finset.Icc 1 (p - 1), ∑ j ∈ Finset.range (p ^ (α + 1)),
      ((j * p + r) ^ 2 % p ^ (α + 2)) =
      p ^ (α + 1) * (∑ r ∈ Finset.Icc 1 (p - 1), (r ^ 2 % p)) +
        (p - 1) * p ^ (α + 2) * (p ^ (α + 1) - 1) / 2 := by
  have hp_pos : 0 < p := hp.out.pos
  have hp_pow_pos : 0 < p ^ (α + 1) := pow_pos hp_pos _
  have hinner : ∀ r ∈ Finset.Icc 1 (p - 1),
      ∑ j ∈ Finset.range (p ^ (α + 1)), ((j * p + r) ^ 2 % p ^ (α + 2)) =
        p ^ (α + 1) * (r ^ 2 % p) + p * ((p ^ (α + 1) - 1) * p ^ (α + 1) / 2) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    let S := Finset.range (p ^ (α + 1))
    let a := r ^ 2 % p
    let f : ℕ → ℕ := fun j ↦ ((j * p + r) ^ 2 % p ^ (α + 2)) / p
    have ha_lt : a < p := Nat.mod_lt _ hp_pos
    have hmod_p : ∀ j, ((j * p + r) ^ 2 % p ^ (α + 2)) % p = a := by
      intro j
      have hdvd : p ∣ p ^ (α + 2) := dvd_pow_self p (by omega)
      rw [Nat.mod_mod_of_dvd _ hdvd]
      have hsq : (j * p + r) ^ 2 = p * (j * (j * p + 2 * r)) + r ^ 2 := by ring
      rw [hsq, Nat.mul_add_mod]
    have hdecomp : ∀ j, (j * p + r) ^ 2 % p ^ (α + 2) = p * f j + a := by
      intro j
      have h1 := Nat.div_add_mod ((j * p + r) ^ 2 % p ^ (α + 2)) p
      rw [hmod_p j] at h1
      exact h1.symm
    have hpow_split : p ^ (α + 2) = p * p ^ (α + 1) := by rw [pow_succ']
    have hf_mem : ∀ j ∈ S, f j ∈ S := by
      intro j _
      simp only [S, Finset.mem_range]
      have hlt := Nat.mod_lt ((j * p + r) ^ 2) (pow_pos hp_pos (α + 2))
      have h1 := hdecomp j
      nlinarith
    have hf_inj : Set.InjOn f S := by
      intro u hu v hv hab
      simp only [S, Finset.coe_range, Set.mem_Iio] at hu hv
      have hu' : u ∈ (Finset.Icc 0 (p ^ (α + 1) - 1) : Finset ℕ) :=
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
      have hv' : v ∈ (Finset.Icc 0 (p ^ (α + 1) - 1) : Finset ℕ) :=
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
      have heq : (u * p + r) ^ 2 % p ^ (α + 2) = (v * p + r) ^ 2 % p ^ (α + 2) := by
        rw [hdecomp u, hdecomp v, hab]
      exact sq_mod_odd_prime_pow_injOn hp2 hr.1 hr.2 α hu' hv' heq
    have hbij : Finset.image f S = S :=
      Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr hf_mem)
        (by rw [Finset.card_image_of_injOn hf_inj])
    have hsum_f : ∑ j ∈ S, f j = ∑ q ∈ S, q := by
      conv_rhs => rw [← hbij]
      rw [Finset.sum_image hf_inj]
    have hrange_id : ∑ q ∈ S, q = (p ^ (α + 1) - 1) * p ^ (α + 1) / 2 := by
      simpa [S, mul_comm] using Finset.sum_range_id (p ^ (α + 1))
    calc
      ∑ j ∈ S, ((j * p + r) ^ 2 % p ^ (α + 2))
        = ∑ j ∈ S, (p * f j + a) := Finset.sum_congr rfl fun j _ ↦ hdecomp j
      _ = p * (∑ j ∈ S, f j) + p ^ (α + 1) * a := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, Nat.cast_id]
      _ = p ^ (α + 1) * a + p * ((p ^ (α + 1) - 1) * p ^ (α + 1) / 2) := by
          rw [hsum_f, hrange_id]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.cast_id]
  have hcard_r : p - 1 + 1 - 1 = p - 1 := by omega
  have hev : 2 ∣ (p ^ (α + 1) - 1) * p ^ (α + 1) := by
    rw [mul_comm]; exact even_iff_two_dvd.mp (Nat.even_mul_pred_self _)
  have h2 := Nat.mul_div_cancel' hev
  have hpow_split : p ^ (α + 2) = p * p ^ (α + 1) := by rw [pow_succ']
  have hpow_split_z : (p : ℤ) ^ (α + 2) = (p : ℤ) * (p : ℤ) ^ (α + 1) := by
    exact_mod_cast hpow_split
  rw [hcard_r]
  zify [show 1 ≤ p by omega, show 1 ≤ p ^ (α + 1) by omega]
  have h2z : (2 : ℤ) * (((p ^ (α + 1) - 1) * p ^ (α + 1) / 2 : ℕ) : ℤ) =
      (((p ^ (α + 1) - 1) * p ^ (α + 1) : ℕ) : ℤ) := by exact_mod_cast h2
  have hdiv_tot : 2 ∣ (p - 1) * p ^ (α + 2) * (p ^ (α + 1) - 1) := by
    have hmul : (p - 1) * p ^ (α + 2) * (p ^ (α + 1) - 1) =
        (p - 1) * p * ((p ^ (α + 1) - 1) * p ^ (α + 1)) := by
      rw [hpow_split]; ring
    rw [hmul]
    exact dvd_mul_of_dvd_right hev _
  have h2tot : (2 : ℤ) * (((p - 1) * p ^ (α + 2) * (p ^ (α + 1) - 1) / 2 : ℕ) : ℤ) =
      (((p - 1) * p ^ (α + 2) * (p ^ (α + 1) - 1) : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hdiv_tot
  push_cast at h2z h2tot ⊢
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hp_pos), Nat.cast_pow] at h2z
  rw [hpow_split_z]
  have hdiv_step : ((p : ℤ) - 1) * ((p : ℤ) * (((p : ℤ) ^ (α + 1) - 1) * (p : ℤ) ^ (α + 1) / 2)) =
      ((p : ℤ) - 1) * ((p : ℤ) * (p : ℤ) ^ (α + 1)) * ((p : ℤ) ^ (α + 1) - 1) / 2 := by
    calc ((p : ℤ) - 1) * ((p : ℤ) * (((p : ℤ) ^ (α + 1) - 1) * (p : ℤ) ^ (α + 1) / 2))
        = ((2 : ℤ) * (((p : ℤ) - 1) * ((p : ℤ) *
            (((p : ℤ) ^ (α + 1) - 1) * (p : ℤ) ^ (α + 1) / 2)))) / 2 :=
          (Int.mul_ediv_cancel_left _ (by decide)).symm
      _ = (((p : ℤ) - 1) * ((p : ℤ) * (p : ℤ) ^ (α + 1)) * ((p : ℤ) ^ (α + 1) - 1)) / 2 := by
          congr 1
          calc (2 : ℤ) * (((p : ℤ) - 1) * ((p : ℤ) *
                  (((p : ℤ) ^ (α + 1) - 1) * (p : ℤ) ^ (α + 1) / 2)))
              = ((p : ℤ) - 1) * (p : ℤ) *
                  (2 * (((p : ℤ) ^ (α + 1) - 1) * (p : ℤ) ^ (α + 1) / 2)) := by ring
            _ = ((p : ℤ) - 1) * (p : ℤ) *
                  (((p : ℤ) ^ (α + 1) - 1) * (p : ℤ) ^ (α + 1)) := by
                congr 1
            _ = ((p : ℤ) - 1) * ((p : ℤ) * (p : ℤ) ^ (α + 1)) *
                  ((p : ℤ) ^ (α + 1) - 1) := by ring
  congr 1

private lemma sum_sq_mod_prime_pow_full_split
    {p : ℕ} [hp : Fact p.Prime] (_hp2 : p ≠ 2) (α : ℕ) :
    ∑ k ∈ Finset.Ico 1 (p ^ (α + 2)), (k ^ 2 % p ^ (α + 2)) =
      p ^ 3 * (∑ s ∈ Finset.Ico 1 (p ^ α), (s ^ 2 % p ^ α)) +
        ∑ r ∈ Finset.Icc 1 (p - 1), ∑ j ∈ Finset.range (p ^ (α + 1)),
          ((j * p + r) ^ 2 % p ^ (α + 2)) := by
  have hp_pos : 0 < p := hp.out.pos
  have hfull : ∑ k ∈ Finset.range (p ^ (α + 2)), (k ^ 2 % p ^ (α + 2)) =
      ∑ r ∈ Finset.range p, ∑ j ∈ Finset.range (p ^ (α + 1)),
        ((j * p + r) ^ 2 % p ^ (α + 2)) := by
    rw [← Finset.sum_product']
    refine (Finset.sum_nbij (fun x : ℕ × ℕ ↦ x.2 * p + x.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · rintro ⟨r, j⟩ hx
      simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
      have hpow : p ^ (α + 2) = p ^ (α + 1) * p := by rw [pow_succ]
      nlinarith
    · rintro ⟨r1, j1⟩ hx1 ⟨r2, j2⟩ hx2 hab
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx1 hx2
      dsimp only at hab
      have hr_eq : r1 = r2 := by
        have hmod := congrArg (· % p) hab
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx1.1,
          Nat.mod_eq_of_lt hx2.1] at hmod
        exact hmod
      have hj_eq : j1 = j2 := by nlinarith
      subst hr_eq; subst hj_eq; rfl
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_range] at hk
      have hpow : p ^ (α + 2) = p ^ (α + 1) * p := by rw [pow_succ]
      have hq : k / p < p ^ (α + 1) := by
        rw [Nat.div_lt_iff_lt_mul hp_pos]; linarith
      refine ⟨(k % p, k / p),
        Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt k hp_pos), Finset.mem_range.mpr hq⟩), ?_⟩
      dsimp only
      have := Nat.div_add_mod k p
      linarith
  have hrange_p : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 (p - 1) := by simp
  rw [hrange_p, Finset.sum_insert h0_not_mem] at hfull
  have hr0 : ∑ j ∈ Finset.range (p ^ (α + 1)), ((j * p + 0) ^ 2 % p ^ (α + 2)) =
      p ^ 3 * (∑ s ∈ Finset.Ico 1 (p ^ α), (s ^ 2 % p ^ α)) := by
    have hmul : ∑ j ∈ Finset.range (p ^ (α + 1)), ((j * p + 0) ^ 2 % p ^ (α + 2)) =
        p ^ 2 * ∑ j ∈ Finset.range (p ^ (α + 1)), (j ^ 2 % p ^ α) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_zero, sq_mod_prime_pow_mul]
    rw [hmul]
    have hsplit_j : ∑ j ∈ Finset.range (p ^ (α + 1)), (j ^ 2 % p ^ α) =
        ∑ ℓ ∈ Finset.range p, ∑ s ∈ Finset.range (p ^ α),
          ((ℓ * p ^ α + s) ^ 2 % p ^ α) := by
      rw [← Finset.sum_product']
      refine (Finset.sum_nbij (fun x : ℕ × ℕ ↦ x.1 * p ^ α + x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
      · rintro ⟨ℓ, s⟩ hx
        simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
        have hpow : p ^ (α + 1) = p * p ^ α := by rw [pow_succ']
        nlinarith
      · rintro ⟨ℓ1, s1⟩ hx1 ⟨ℓ2, s2⟩ hx2 hab
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx1 hx2
        dsimp only at hab
        have hℓ_eq : ℓ1 = ℓ2 := by nlinarith
        have hs_eq : s1 = s2 := by nlinarith
        subst hℓ_eq; subst hs_eq; rfl
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        have hpα_pos : 0 < p ^ α := pow_pos hp_pos α
        have hpow : p ^ (α + 1) = p * p ^ α := by rw [pow_succ']
        have hq : j / p ^ α < p := by
          rw [Nat.div_lt_iff_lt_mul hpα_pos]; linarith
        refine ⟨(j / p ^ α, j % p ^ α),
          Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hq, Finset.mem_range.mpr (Nat.mod_lt j hpα_pos)⟩), ?_⟩
        dsimp only
        rw [mul_comm]; exact Nat.div_add_mod j (p ^ α)
    have hper : ∀ ℓ ∈ Finset.range p, ∑ s ∈ Finset.range (p ^ α),
        ((ℓ * p ^ α + s) ^ 2 % p ^ α) = ∑ s ∈ Finset.Ico 1 (p ^ α), (s ^ 2 % p ^ α) := by
      intro ℓ _
      have hcongr : ∑ s ∈ Finset.range (p ^ α), ((ℓ * p ^ α + s) ^ 2 % p ^ α) =
          ∑ s ∈ Finset.range (p ^ α), (s ^ 2 % p ^ α) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hsq : (ℓ * p ^ α + s) ^ 2 = p ^ α * (ℓ * (ℓ * p ^ α + 2 * s)) + s ^ 2 := by ring
        rw [hsq, Nat.mul_add_mod]
      rw [hcongr]
      have hrange_s : Finset.range (p ^ α) = insert 0 (Finset.Ico 1 (p ^ α)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        have : 0 < p ^ α := pow_pos hp_pos α
        omega
      rw [hrange_s, Finset.sum_insert (by simp), zero_pow (by decide), Nat.zero_mod, zero_add]
    rw [hsplit_j, Finset.sum_congr rfl hper, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_id]
    ring
  have hrange_k : Finset.range (p ^ (α + 2)) = insert 0 (Finset.Ico 1 (p ^ (α + 2))) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    have : 0 < p ^ (α + 2) := pow_pos hp_pos _
    omega
  rw [hrange_k, Finset.sum_insert (by simp), zero_pow (by decide), Nat.zero_mod, zero_add] at hfull
  rw [hfull, hr0]

/-! ### Lemma 6.2: Closed-Form Sums of Quadratic Remainders Modulo `p^α` -/

/-- **Lemma 6.2(a), first identity (`(6.6)`).** For any integer `β ≥ 1`,
`∑_{k=1}^{2^{2β-1}} Rem(k^2 ÷ 2^{2β}) = 2^{2β-2}(2^{2β} - 3 * 2^β + 3)`. -/
theorem sum_sq_mod_two_pow_even {β : ℕ} (hβ : 1 ≤ β) :
    ∑ k ∈ Finset.Icc 1 (2 ^ (2 * β - 1)), ((k ^ 2 % 2 ^ (2 * β) : ℕ) : ℚ) =
      (2 : ℚ) ^ (2 * β - 2) * ((2 : ℚ) ^ (2 * β) - 3 * (2 : ℚ) ^ β + 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, β = m + 1 := ⟨β - 1, by omega⟩
  clear hβ
  induction m with
  | zero =>
    have hset : (Finset.Icc 1 (2 ^ (2 * (0 + 1) - 1)) : Finset ℕ) = {1, 2} := by decide
    rw [hset]
    norm_num
  | succ m ih =>
    have hhalf : ∑ k ∈ Finset.Icc 1 (2 ^ (2 * (m + 2) - 1)), (k ^ 2 % 2 ^ (2 * (m + 2))) =
        2 * ∑ k ∈ Finset.Icc 1 (2 ^ (2 * (m + 1))), (k ^ 2 % 2 ^ (2 * (m + 2))) := by
      have hpow_even : 2 ^ (2 * (m + 2) - 1) = 2 * 2 ^ (2 * (m + 1)) := by
        have he : 2 * (m + 2) - 1 = 2 * (m + 1) + 1 := by omega
        rw [he, pow_succ']
      have hA_zero : (2 ^ (2 * (m + 1))) ^ 2 % 2 ^ (2 * (m + 2)) = 0 := by
        rw [← pow_mul]
        exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega))
      have hA : 1 ≤ 2 ^ (2 * (m + 1)) := Nat.one_le_pow _ _ (by decide)
      generalize hA_def : 2 ^ (2 * (m + 1)) = A at hpow_even hA_zero hA ⊢
      have hIcc : Finset.Icc 1 (2 ^ (2 * (m + 2) - 1)) =
          Finset.Icc 1 A ∪ Finset.Ioc A (2 ^ (2 * (m + 2) - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc, hpow_even]; omega
      have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Ioc A (2 ^ (2 * (m + 2) - 1))) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2; omega
      have hrange_eq : ∑ k ∈ Finset.range A, (k ^ 2 % 2 ^ (2 * (m + 2))) =
          ∑ k ∈ Finset.Icc 1 A, (k ^ 2 % 2 ^ (2 * (m + 2))) := by
        have hr : Finset.range A = insert 0 (Finset.Icc 1 (A - 1)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        have hi : Finset.Icc 1 A = insert A (Finset.Icc 1 (A - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hr, hi, Finset.sum_insert (by simp),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hA_zero]
        simp
      have hupper : ∑ k ∈ Finset.Ioc A (2 ^ (2 * (m + 2) - 1)),
          (k ^ 2 % 2 ^ (2 * (m + 2))) =
          ∑ k ∈ Finset.range A, (k ^ 2 % 2 ^ (2 * (m + 2))) := by
        refine (Finset.sum_nbij (fun k ↦ 2 * A - k) ?_ ?_ ?_ ?_).symm
        · intro k hk; simp only [Finset.mem_range, Finset.mem_Ioc, hpow_even] at hk ⊢; omega
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          dsimp only at hab; omega
        · intro b hb; rw [Finset.mem_coe, Finset.mem_Ioc, hpow_even] at hb
          exact ⟨2 * A - b,
            Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
            by dsimp only; omega⟩
        · intro k hk
          simp only [Finset.mem_range] at hk
          have hsym := sq_mod_two_pow_symm (α := 2 * (m + 2)) (by omega)
            (by rw [hpow_even]; omega : k ≤ 2 ^ (2 * (m + 2) - 1))
          rw [hpow_even] at hsym
          exact hsym.symm
      rw [hIcc, Finset.sum_union hdisj, hupper, hrange_eq]
      linarith
    have hsplit_par : ∑ k ∈ Finset.Icc 1 (2 ^ (2 * (m + 1))), (k ^ 2 % 2 ^ (2 * (m + 2))) =
        4 * ∑ ℓ ∈ Finset.Icc 1 (2 ^ (2 * (m + 1) - 1)), (ℓ ^ 2 % 2 ^ (2 * (m + 1))) +
          ∑ ℓ ∈ Finset.range (2 ^ (2 * (m + 1) - 1)),
            ((2 * ℓ + 1) ^ 2 % 2 ^ (2 * (m + 2))) := by
      have hpow : 2 ^ (2 * (m + 1)) = 2 * 2 ^ (2 * (m + 1) - 1) := by
        conv_lhs => rw [show 2 * (m + 1) = (2 * (m + 1) - 1) + 1 by omega]
        rw [pow_succ']
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 ^ (2 * (m + 1))))
        (fun k ↦ ¬ Odd k)]
      congr 1
      · rw [Finset.mul_sum]
        refine (Finset.sum_nbij (fun ℓ ↦ 2 * ℓ) ?_ ?_ ?_ ?_).symm
        · intro ℓ hℓ; simp only [Finset.mem_Icc, Finset.mem_filter, hpow] at hℓ ⊢
          exact ⟨⟨by omega, by omega⟩, fun h ↦ by obtain ⟨r, hr⟩ := h; omega⟩
        · intro a _ b _ hab; dsimp only at hab; omega
        · intro k hk; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, hpow] at hk
          obtain ⟨ℓ, rfl⟩ := Nat.not_odd_iff_even.mp hk.2
          exact ⟨ℓ, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by
            dsimp only; omega⟩
        · intro ℓ _
          have hexp : 2 * (m + 2) = 2 * (m + 1) + 2 := by omega
          rw [hexp, mul_comm 2 ℓ, sq_mod_prime_pow_mul]
          norm_num
      · refine (Finset.sum_nbij (fun ℓ ↦ 2 * ℓ + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
        · intro ℓ hℓ; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Icc, hpow] at hℓ ⊢
          exact ⟨⟨by omega, by omega⟩, not_not.mpr ⟨ℓ, rfl⟩⟩
        · intro a _ b _ hab; dsimp only at hab; omega
        · intro k hk; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, hpow] at hk
          obtain ⟨ℓ, rfl⟩ := not_not.mp hk.2
          exact ⟨ℓ, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩
    have hodd_sum : (∑ ℓ ∈ Finset.range (2 ^ (2 * (m + 1) - 1)),
        ((2 * ℓ + 1) ^ 2 % 2 ^ (2 * (m + 2)) : ℕ) : ℚ) =
        (2 : ℚ) ^ (2 * m + 1) * ((2 : ℚ) ^ (2 * m + 3) - 3) := by
      have hexp : 2 * (m + 2) = (2 * m + 2) + 2 := by omega
      have h1 := sum_sq_mod_two_pow_odd_range (α := 2 * m + 2) (by omega)
      have hsub1 : 2 * m + 2 - 1 = 2 * (m + 1) - 1 := by omega
      rw [hsub1] at h1
      rw [hexp]
      have h1q : (∑ ℓ ∈ Finset.range (2 ^ (2 * (m + 1) - 1)),
          ((2 * ℓ + 1) ^ 2 % 2 ^ ((2 * m + 2) + 2) : ℕ) : ℚ) =
          (2 : ℚ) ^ (2 * m + 1) +
            4 * (((2 ^ (2 * m + 1) - 1 : ℕ) : ℚ)) * (2 : ℚ) ^ (2 * m + 1) := by
        have hsub2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [hsub2] at h1
        exact_mod_cast h1
      have hpred : (((2 ^ (2 * m + 1) - 1 : ℕ) : ℚ)) = (2 : ℚ) ^ (2 * m + 1) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow]
        norm_num
      rw [h1q, hpred]
      have hp23 : (2 : ℚ) ^ (2 * m + 3) = 4 * (2 : ℚ) ^ (2 * m + 1) := by
        rw [show 2 * m + 3 = (2 * m + 1) + 2 by omega, pow_add]; norm_num; ring
      rw [hp23]
      ring
    have hhalf_q :
        ∑ k ∈ Finset.Icc 1 (2 ^ (2 * (m + 2) - 1)), ((k ^ 2 % 2 ^ (2 * (m + 2)) : ℕ) : ℚ) =
        2 * (4 * ∑ ℓ ∈ Finset.Icc 1 (2 ^ (2 * (m + 1) - 1)), ((ℓ ^ 2 % 2 ^ (2 * (m + 1)) : ℕ) : ℚ) +
          ∑ ℓ ∈ Finset.range (2 ^ (2 * (m + 1) - 1)),
            (((2 * ℓ + 1) ^ 2 % 2 ^ (2 * (m + 2)) : ℕ) : ℚ)) := by
      have htot := hhalf.trans (congrArg (2 * ·) hsplit_par)
      exact_mod_cast htot
    rw [hhalf_q, ih, hodd_sum]
    have he1 : 2 * (m + 2) - 2 = (2 * (m + 1) - 2) + 2 := by omega
    have he2 : 2 * m + 1 = (2 * (m + 1) - 2) + 1 := by omega
    have he3 : 2 * (m + 2) = 2 * (m + 1) + 2 := by omega
    have he4 : 2 * m + 3 = 2 * (m + 1) + 1 := by omega
    rw [he1, he2, he3, he4, pow_add, pow_add, pow_add, pow_add, pow_succ]
    norm_num
    ring

/-- **Lemma 6.2(a), second identity (`(6.7)`).** For any integer `β ≥ 1`,
`∑_{k=1}^{2^{2β}} Rem(k^2 ÷ 2^{2β+1}) = 2^{2β-1}(2^{2β+1} - 4 * 2^β + 3)`. -/
theorem sum_sq_mod_two_pow_odd {β : ℕ} (hβ : 1 ≤ β) :
    ∑ k ∈ Finset.Icc 1 (2 ^ (2 * β)), ((k ^ 2 % 2 ^ (2 * β + 1) : ℕ) : ℚ) =
      (2 : ℚ) ^ (2 * β - 1) * ((2 : ℚ) ^ (2 * β + 1) - 4 * (2 : ℚ) ^ β + 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, β = m + 1 := ⟨β - 1, by omega⟩
  clear hβ
  induction m with
  | zero =>
    have hset : (Finset.Icc 1 (2 ^ (2 * (0 + 1))) : Finset ℕ) = {1, 2, 3, 4} := by decide
    rw [hset]
    norm_num
  | succ m ih =>
    have hhalf : ∑ k ∈ Finset.Icc 1 (2 ^ (2 * (m + 2))), (k ^ 2 % 2 ^ (2 * (m + 2) + 1)) =
        2 * ∑ k ∈ Finset.Icc 1 (2 ^ (2 * (m + 1) + 1)), (k ^ 2 % 2 ^ (2 * (m + 2) + 1)) := by
      have hpow_odd : 2 ^ (2 * (m + 2)) = 2 * 2 ^ (2 * (m + 1) + 1) := by
        conv_lhs => rw [show 2 * (m + 2) = (2 * (m + 1) + 1) + 1 by omega]
        rw [pow_succ']
      have hB_zero : (2 ^ (2 * (m + 1) + 1)) ^ 2 % 2 ^ (2 * (m + 2) + 1) = 0 := by
        rw [← pow_mul]
        exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega))
      have hB : 1 ≤ 2 ^ (2 * (m + 1) + 1) := Nat.one_le_pow _ _ (by decide)
      generalize hB_def : 2 ^ (2 * (m + 1) + 1) = B at hpow_odd hB_zero hB ⊢
      have hIcc : Finset.Icc 1 (2 ^ (2 * (m + 2))) =
          Finset.Icc 1 B ∪ Finset.Ioc B (2 ^ (2 * (m + 2))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc, hpow_odd]; omega
      have hdisj : Disjoint (Finset.Icc 1 B) (Finset.Ioc B (2 ^ (2 * (m + 2)))) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2; omega
      have hrange_eq : ∑ k ∈ Finset.range B, (k ^ 2 % 2 ^ (2 * (m + 2) + 1)) =
          ∑ k ∈ Finset.Icc 1 B, (k ^ 2 % 2 ^ (2 * (m + 2) + 1)) := by
        have hr : Finset.range B = insert 0 (Finset.Icc 1 (B - 1)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        have hi : Finset.Icc 1 B = insert B (Finset.Icc 1 (B - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hr, hi, Finset.sum_insert (by simp),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hB_zero]
        simp
      have hupper : ∑ k ∈ Finset.Ioc B (2 ^ (2 * (m + 2))),
          (k ^ 2 % 2 ^ (2 * (m + 2) + 1)) =
          ∑ k ∈ Finset.range B, (k ^ 2 % 2 ^ (2 * (m + 2) + 1)) := by
        refine (Finset.sum_nbij (fun k ↦ 2 * B - k) ?_ ?_ ?_ ?_).symm
        · intro k hk; simp only [Finset.mem_range, Finset.mem_Ioc, hpow_odd] at hk ⊢; omega
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          dsimp only at hab; omega
        · intro b hb; rw [Finset.mem_coe, Finset.mem_Ioc, hpow_odd] at hb
          exact ⟨2 * B - b,
            Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
            by dsimp only; omega⟩
        · intro k hk
          simp only [Finset.mem_range] at hk
          have hle : k ≤ 2 ^ (2 * (m + 2) + 1 - 1) := by
            change k ≤ 2 ^ (2 * (m + 2)); rw [hpow_odd]; omega
          have hsym : (2 ^ (2 * (m + 2)) - k) ^ 2 % 2 ^ (2 * (m + 2) + 1) =
              k ^ 2 % 2 ^ (2 * (m + 2) + 1) :=
            sq_mod_two_pow_symm (α := 2 * (m + 2) + 1) (by omega) hle
          rw [hpow_odd] at hsym
          exact hsym.symm
      rw [hIcc, Finset.sum_union hdisj, hupper, hrange_eq]
      linarith
    have hsplit_par : ∑ k ∈ Finset.Icc 1 (2 ^ (2 * (m + 1) + 1)), (k ^ 2 % 2 ^ (2 * (m + 2) + 1)) =
        4 * ∑ ℓ ∈ Finset.Icc 1 (2 ^ (2 * (m + 1))), (ℓ ^ 2 % 2 ^ (2 * (m + 1) + 1)) +
          ∑ ℓ ∈ Finset.range (2 ^ (2 * (m + 1))),
            ((2 * ℓ + 1) ^ 2 % 2 ^ (2 * (m + 2) + 1)) := by
      have hpow : 2 ^ (2 * (m + 1) + 1) = 2 * 2 ^ (2 * (m + 1)) := by rw [pow_succ']
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 ^ (2 * (m + 1) + 1)))
        (fun k ↦ ¬ Odd k)]
      congr 1
      · rw [Finset.mul_sum]
        refine (Finset.sum_nbij (fun ℓ ↦ 2 * ℓ) ?_ ?_ ?_ ?_).symm
        · intro ℓ hℓ; simp only [Finset.mem_Icc, Finset.mem_filter, hpow] at hℓ ⊢
          exact ⟨⟨by omega, by omega⟩, fun h ↦ by obtain ⟨r, hr⟩ := h; omega⟩
        · intro a _ b _ hab; dsimp only at hab; omega
        · intro k hk; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, hpow] at hk
          obtain ⟨ℓ, rfl⟩ := Nat.not_odd_iff_even.mp hk.2
          exact ⟨ℓ, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by
            dsimp only; omega⟩
        · intro ℓ _
          have hexp : 2 * (m + 2) + 1 = (2 * (m + 1) + 1) + 2 := by omega
          rw [hexp, mul_comm 2 ℓ, sq_mod_prime_pow_mul]
          norm_num
      · refine (Finset.sum_nbij (fun ℓ ↦ 2 * ℓ + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
        · intro ℓ hℓ; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Icc, hpow] at hℓ ⊢
          exact ⟨⟨by omega, by omega⟩, not_not.mpr ⟨ℓ, rfl⟩⟩
        · intro a _ b _ hab; dsimp only at hab; omega
        · intro k hk; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, hpow] at hk
          obtain ⟨ℓ, rfl⟩ := not_not.mp hk.2
          exact ⟨ℓ, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩
    have hodd_sum : (∑ ℓ ∈ Finset.range (2 ^ (2 * (m + 1))),
        ((2 * ℓ + 1) ^ 2 % 2 ^ (2 * (m + 2) + 1) : ℕ) : ℚ) =
        (2 : ℚ) ^ (2 * (m + 1)) * ((2 : ℚ) ^ (2 * m + 4) - 3) := by
      have hexp : 2 * (m + 2) + 1 = (2 * m + 3) + 2 := by omega
      have h1 := sum_sq_mod_two_pow_odd_range (α := 2 * m + 3) (by omega)
      have hsub1 : 2 * m + 3 - 1 = 2 * (m + 1) := by omega
      rw [hsub1] at h1
      rw [hexp]
      have h1q : (∑ ℓ ∈ Finset.range (2 ^ (2 * (m + 1))),
          ((2 * ℓ + 1) ^ 2 % 2 ^ ((2 * m + 3) + 2) : ℕ) : ℚ) =
          (2 : ℚ) ^ (2 * (m + 1)) +
            4 * (((2 ^ (2 * (m + 1)) - 1 : ℕ) : ℚ)) * (2 : ℚ) ^ (2 * (m + 1)) := by
        exact_mod_cast h1
      have hpred : (((2 ^ (2 * (m + 1)) - 1 : ℕ) : ℚ)) = (2 : ℚ) ^ (2 * (m + 1)) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow]
        norm_num
      rw [h1q, hpred]
      have hp24 : (2 : ℚ) ^ (2 * m + 4) = 4 * (2 : ℚ) ^ (2 * (m + 1)) := by
        rw [show 2 * m + 4 = 2 * (m + 1) + 2 by omega, pow_add]; norm_num; ring
      rw [hp24]
      ring
    have hhalf_q :
        ∑ k ∈ Finset.Icc 1 (2 ^ (2 * (m + 2))), ((k ^ 2 % 2 ^ (2 * (m + 2) + 1) : ℕ) : ℚ) =
        2 * (4 * ∑ ℓ ∈ Finset.Icc 1 (2 ^ (2 * (m + 1))), ((ℓ ^ 2 % 2 ^ (2 * (m + 1) + 1) : ℕ) : ℚ) +
          ∑ ℓ ∈ Finset.range (2 ^ (2 * (m + 1))),
            (((2 * ℓ + 1) ^ 2 % 2 ^ (2 * (m + 2) + 1) : ℕ) : ℚ)) := by
      have htot := hhalf.trans (congrArg (2 * ·) hsplit_par)
      exact_mod_cast htot
    rw [hhalf_q, ih, hodd_sum]
    have hp1 : (2 : ℚ) ^ (2 * (m + 2) - 1) = 4 * (2 : ℚ) ^ (2 * (m + 1) - 1) := by
      rw [show 2 * (m + 2) - 1 = (2 * (m + 1) - 1) + 2 by omega, pow_add]; norm_num; ring
    have hp2 : (2 : ℚ) ^ (2 * (m + 1)) = 2 * (2 : ℚ) ^ (2 * (m + 1) - 1) := by
      conv_lhs => rw [show 2 * (m + 1) = (2 * (m + 1) - 1) + 1 by omega]
      rw [pow_succ']
    have hp3 : (2 : ℚ) ^ (2 * m + 4) = 2 * (2 : ℚ) ^ (2 * (m + 1) + 1) := by
      rw [show 2 * m + 4 = (2 * (m + 1) + 1) + 1 by omega, pow_succ']
    have hp4 : (2 : ℚ) ^ (2 * (m + 2) + 1) = 4 * (2 : ℚ) ^ (2 * (m + 1) + 1) := by
      rw [show 2 * (m + 2) + 1 = (2 * (m + 1) + 1) + 2 by omega, pow_add]; norm_num; ring
    have hp5 : (2 : ℚ) ^ (m + 2) = 2 * (2 : ℚ) ^ (m + 1) := by rw [pow_succ']
    rw [hp1, hp2, hp3, hp4, hp5]
    ring

private lemma sum_sq_mod_odd_prime_pow_half_step
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (α : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 ((p ^ (α + 2) - 1) / 2), ((k ^ 2 % p ^ (α + 2) : ℕ) : ℚ) =
      (p : ℚ) ^ 3 * (2 * ∑ s ∈ Finset.Icc 1 ((p ^ α - 1) / 2), ((s ^ 2 % p ^ α : ℕ) : ℚ)) +
        (p : ℚ) ^ (α + 1) * (∑ r ∈ Finset.Icc 1 (p - 1), ((r ^ 2 % p : ℕ) : ℚ)) +
        ((p : ℚ) - 1) * (p : ℚ) ^ (α + 2) * ((p : ℚ) ^ (α + 1) - 1) / 2 := by
  have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
  have hsym_Ico : ∀ m : ℕ,
      ∑ k ∈ Finset.Ico 1 (p ^ m), (k ^ 2 % p ^ m) =
        2 * ∑ k ∈ Finset.Icc 1 ((p ^ m - 1) / 2), (k ^ 2 % p ^ m) := by
    intro m
    have hodd_pow : Odd (p ^ m) := hp_odd.pow
    obtain ⟨t, ht⟩ := hodd_pow
    have hhalf : (p ^ m - 1) / 2 = t := by omega
    rw [hhalf]
    have hIco : Finset.Ico 1 (p ^ m) = Finset.Icc 1 t ∪ Finset.Ioc t (2 * t) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 t) (Finset.Ioc t (2 * t)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2; omega
    have hupper : ∑ k ∈ Finset.Ioc t (2 * t), (k ^ 2 % p ^ m) =
        ∑ k ∈ Finset.Icc 1 t, (k ^ 2 % p ^ m) := by
      refine (Finset.sum_nbij (fun k ↦ p ^ m - k) ?_ ?_ ?_ ?_).symm
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk ⊢; omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
      · intro b hb; rw [Finset.mem_coe, Finset.mem_Ioc] at hb
        exact ⟨p ^ m - b, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by
          dsimp only; omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hid : (p ^ m - k) ^ 2 + p ^ m * (2 * k) = p ^ m * p ^ m + k ^ 2 := by
          have hz : (((p ^ m - k) ^ 2 + p ^ m * (2 * k) : ℕ) : ℤ) =
              ((p ^ m * p ^ m + k ^ 2 : ℕ) : ℤ) := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
            push_cast
            ring
          exact_mod_cast hz
        have hlhs : ((p ^ m - k) ^ 2 + p ^ m * (2 * k)) % p ^ m = (p ^ m - k) ^ 2 % p ^ m := by
          rw [mul_comm (p ^ m) _, Nat.add_mul_mod_self_right]
        rw [← hlhs, hid, Nat.mul_add_mod]
    rw [hIco, Finset.sum_union hdisj, hupper, two_mul]
  have h1 := sum_sq_mod_prime_pow_full_split hp2 α
  have h2 := sum_sq_mod_odd_prime_pow_shift hp2 α
  rw [hsym_Ico (α + 2), hsym_Ico α, h2] at h1
  have h1q : (2 * ∑ k ∈ Finset.Icc 1 ((p ^ (α + 2) - 1) / 2), (k ^ 2 % p ^ (α + 2)) : ℕ) =
      (p ^ 3 * (2 * ∑ s ∈ Finset.Icc 1 ((p ^ α - 1) / 2), (s ^ 2 % p ^ α)) +
        p ^ (α + 1) * (∑ r ∈ Finset.Icc 1 (p - 1), (r ^ 2 % p)) +
          (p - 1) * p ^ (α + 2) * (p ^ (α + 1) - 1) / 2 : ℕ) := by
    linarith
  have hev : 2 ∣ (p - 1) * p ^ (α + 2) * (p ^ (α + 1) - 1) := by
    have h2dvd : 2 ∣ p - 1 := even_iff_two_dvd.mp (Nat.Odd.sub_odd hp_odd odd_one)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2dvd _) _
  have h2div_q : (2 : ℚ) * (((p - 1) * p ^ (α + 2) * (p ^ (α + 1) - 1) / 2 : ℕ) : ℚ) =
      ((p : ℚ) - 1) * (p : ℚ) ^ (α + 2) * ((p : ℚ) ^ (α + 1) - 1) := by
    have h2n := Nat.mul_div_cancel' hev
    have h2z : (2 : ℚ) * (((p - 1) * p ^ (α + 2) * (p ^ (α + 1) - 1) / 2 : ℕ) : ℚ) =
        (((p - 1) * p ^ (α + 2) * (p ^ (α + 1) - 1) : ℕ) : ℚ) := by exact_mod_cast h2n
    rw [h2z, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by have := hp.out.two_le; omega),
      Nat.cast_sub (Nat.one_le_pow _ _ hp.out.pos)]
    push_cast
    ring
  have h1q' : 2 * ∑ k ∈ Finset.Icc 1 ((p ^ (α + 2) - 1) / 2), ((k ^ 2 % p ^ (α + 2) : ℕ) : ℚ) =
      (p : ℚ) ^ 3 * (2 * ∑ s ∈ Finset.Icc 1 ((p ^ α - 1) / 2), ((s ^ 2 % p ^ α : ℕ) : ℚ)) +
        (p : ℚ) ^ (α + 1) * (∑ r ∈ Finset.Icc 1 (p - 1), ((r ^ 2 % p : ℕ) : ℚ)) +
        (((p - 1) * p ^ (α + 2) * (p ^ (α + 1) - 1) / 2 : ℕ) : ℚ) := by
    exact_mod_cast h1q
  linarith

private lemma sum_Icc_sq_mod_prime_of_mod_four_eq_one
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    ∑ r ∈ Finset.Icc 1 (p - 1), ((r ^ 2 % p : ℕ) : ℚ) = (p : ℚ) * ((p : ℚ) - 1) / 2 := by
  have hp5 : 5 ≤ p := by have := hp.out.two_le; omega
  have hsym : ∑ r ∈ Finset.Icc 1 (p - 1), ((r ^ 2 % p : ℕ) : ℚ) =
      2 * ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), ((k ^ 2 % p : ℕ) : ℚ) := by
    have hIcc : Finset.Icc 1 (p - 1) =
        Finset.Icc 1 ((p - 1) / 2) ∪ Finset.Ioc ((p - 1) / 2) (p - 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 ((p - 1) / 2)) (Finset.Ioc ((p - 1) / 2) (p - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2; omega
    have hupper : ∑ r ∈ Finset.Ioc ((p - 1) / 2) (p - 1), ((r ^ 2 % p : ℕ) : ℚ) =
        ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), ((k ^ 2 % p : ℕ) : ℚ) := by
      have hnat : ∑ r ∈ Finset.Ioc ((p - 1) / 2) (p - 1), (r ^ 2 % p) =
          ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (k ^ 2 % p) := by
        refine (Finset.sum_nbij (fun k ↦ p - k) ?_ ?_ ?_ ?_).symm
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk ⊢; omega
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
        · intro b hb; rw [Finset.mem_coe, Finset.mem_Ioc] at hb
          exact ⟨p - b, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by
            dsimp only; omega⟩
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          have hid : (p - k) ^ 2 + p * (2 * k) = p * p + k ^ 2 := by
            have hz : (((p - k) ^ 2 + p * (2 * k) : ℕ) : ℤ) = ((p * p + k ^ 2 : ℕ) : ℤ) := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
              push_cast
              ring
            exact_mod_cast hz
          have hlhs : ((p - k) ^ 2 + p * (2 * k)) % p = (p - k) ^ 2 % p := by
            rw [mul_comm p _, Nat.add_mul_mod_self_right]
          rw [← hlhs, hid, Nat.mul_add_mod]
      exact_mod_cast hnat
    rw [hIcc, Finset.sum_union hdisj, hupper, two_mul]
  rw [hsym, sum_sq_mod_prime (by omega : 3 ≤ p),
    sum_mul_legendreSym_eq_zero_of_mod_four_eq_one_rat hp4]
  ring

private lemma sum_Icc_sq_mod_prime_of_mod_four_eq_three
    {p : ℕ} [hp : Fact p.Prime] [NeZero p] (hp4 : p % 4 = 3) :
    ∑ r ∈ Finset.Icc 1 (p - 1), ((r ^ 2 % p : ℕ) : ℚ) =
      (p : ℚ) * ((p : ℚ) - 1) / 2 - (p : ℚ) * hStar p := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hIco : Finset.Ico 1 p = Finset.Icc 1 (p - 1) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [← hIco, sum_sq_mod_prime_of_mod_four_eq_three hp4]

/-- **Lemma 6.2(b), first identity (`(6.8)`).** For any prime `p ≡ 1 (mod 4)` and `β ≥ 1`,
`∑_{k=1}^{(p^{2β}-1)/2} Rem(k^2 ÷ p^{2β}) = (1/4) * p^{3β} * (p^β - 1)`. -/
theorem sum_sq_mod_prime_pow_even_of_mod_four_eq_one
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) {β : ℕ} (hβ : 1 ≤ β) :
    ∑ k ∈ Finset.Icc 1 ((p ^ (2 * β) - 1) / 2), ((k ^ 2 % p ^ (2 * β) : ℕ) : ℚ) =
      (1 / 4 : ℚ) * (p : ℚ) ^ (3 * β) * ((p : ℚ) ^ β - 1) := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨m, rfl⟩ : ∃ m, β = m + 1 := ⟨β - 1, by omega⟩
  clear hβ
  induction m with
  | zero =>
    have hstep := sum_sq_mod_odd_prime_pow_half_step hp2 0
    have h0 : Finset.Icc 1 ((p ^ 0 - 1) / 2) = ∅ := by simp
    rw [h0, Finset.sum_empty, sum_Icc_sq_mod_prime_of_mod_four_eq_one hp4] at hstep
    simp only [zero_add, pow_one, mul_zero] at hstep
    linarith
  | succ m ih =>
    have hstep := sum_sq_mod_odd_prime_pow_half_step hp2 (2 * (m + 1))
    have hexp : 2 * (m + 1) + 2 = 2 * (m + 2) := by omega
    rw [hexp, ih, sum_Icc_sq_mod_prime_of_mod_four_eq_one hp4] at hstep
    have he1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    have he2 : 3 * (m + 2) = 3 * (m + 1) + 3 := by omega
    have he3 : m + 2 = (m + 1) + 1 := by omega
    rw [he1] at hstep
    rw [← he3, he2]
    have hp3 : (p : ℚ) ^ (3 * (m + 1) + 3) = (p : ℚ) ^ 3 * (p : ℚ) ^ (3 * (m + 1)) := by
      rw [pow_add]; ring
    have hp2m3 : (p : ℚ) ^ (2 * m + 3) = (p : ℚ) ^ (m + 1) * (p : ℚ) ^ (m + 2) := by
      rw [← pow_add]; congr 1; omega
    have hp2m4 : (p : ℚ) ^ (2 * (m + 2)) = (p : ℚ) ^ (m + 2) * (p : ℚ) ^ (m + 2) := by
      rw [← pow_add]; congr 1; omega
    have hp3m3 : (p : ℚ) ^ (3 * (m + 1)) = (p : ℚ) ^ (2 * (m + 1)) * (p : ℚ) ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    have hp2m2 : (p : ℚ) ^ (2 * (m + 1)) = (p : ℚ) ^ (m + 1) * (p : ℚ) ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    have hpm2 : (p : ℚ) ^ (m + 2) = (p : ℚ) * (p : ℚ) ^ (m + 1) := by rw [pow_succ']
    rw [hp2m3, hp2m4, hp3m3, hp2m2, hpm2] at hstep
    rw [hp3, hp3m3, hp2m2, hpm2]
    linarith

/-- **Lemma 6.2(b), second identity (`(6.9)`).** For any prime `p ≡ 1 (mod 4)` and `β ≥ 0`,
`∑_{k=1}^{(p^{2β+1}-1)/2} Rem(k^2 ÷ p^{2β+1}) = (1/4) * p^{3β+1} * (p^{β+1} - 1)`. -/
theorem sum_sq_mod_prime_pow_odd_of_mod_four_eq_one
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) (β : ℕ) :
    ∑ k ∈ Finset.Icc 1 ((p ^ (2 * β + 1) - 1) / 2), ((k ^ 2 % p ^ (2 * β + 1) : ℕ) : ℚ) =
      (1 / 4 : ℚ) * (p : ℚ) ^ (3 * β + 1) * ((p : ℚ) ^ (β + 1) - 1) := by
  have hp2 : p ≠ 2 := by omega
  have hp5 : 5 ≤ p := by have := hp.out.two_le; omega
  induction β with
  | zero =>
    simp only [mul_zero, zero_add, pow_one]
    rw [sum_sq_mod_prime (by omega : 3 ≤ p),
      sum_mul_legendreSym_eq_zero_of_mod_four_eq_one_rat hp4]
    ring
  | succ β ih =>
    have hstep := sum_sq_mod_odd_prime_pow_half_step hp2 (2 * β + 1)
    have hexp : (2 * β + 1) + 2 = 2 * (β + 1) + 1 := by omega
    rw [hexp, ih, sum_Icc_sq_mod_prime_of_mod_four_eq_one hp4] at hstep
    have he1 : (2 * β + 1) + 1 = 2 * β + 2 := by omega
    have he2 : 3 * (β + 1) + 1 = (3 * β + 1) + 3 := by omega
    have he3 : (β + 1) + 1 = β + 2 := by omega
    have he4 : 2 * (β + 1) + 1 = 2 * β + 3 := by omega
    rw [he1, he4] at hstep
    rw [he2, he3, he4]
    have hp3 : (p : ℚ) ^ ((3 * β + 1) + 3) = (p : ℚ) ^ 3 * (p : ℚ) ^ (3 * β + 1) := by
      rw [pow_add]; ring
    have hp3b1 : (p : ℚ) ^ (3 * β + 1) = (p : ℚ) ^ (2 * β + 1) * (p : ℚ) ^ β := by
      rw [← pow_add]; congr 1; omega
    have hp2b3 : (p : ℚ) ^ (2 * β + 3) = (p : ℚ) ^ (2 * β + 1) * (p : ℚ) ^ 2 := by rw [← pow_add]
    have hp2b2 : (p : ℚ) ^ (2 * β + 2) = (p : ℚ) ^ (2 * β + 1) * (p : ℚ) := by rw [pow_succ]
    have hpb2 : (p : ℚ) ^ (β + 2) = (p : ℚ) ^ 2 * (p : ℚ) ^ β := by
      rw [← pow_add]; congr 1; omega
    have hpb1 : (p : ℚ) ^ (β + 1) = (p : ℚ) * (p : ℚ) ^ β := by rw [pow_succ']
    have hp3_eq : (p : ℚ) ^ 3 = (p : ℚ) * (p : ℚ) ^ 2 := by rw [pow_succ']
    rw [hp3b1, hp2b3, hp2b2, hp3_eq, hpb1] at hstep
    rw [hp3, hp3_eq, hp3b1, hpb2]
    calc ∑ k ∈ Finset.Icc 1 ((p ^ (2 * β + 3) - 1) / 2), ((k ^ 2 % p ^ (2 * β + 3) : ℕ) : ℚ)
        = (2 * ∑ k ∈ Finset.Icc 1 ((p ^ (2 * β + 3) - 1) / 2),
            ((k ^ 2 % p ^ (2 * β + 3) : ℕ) : ℚ)) / 2 := by ring
      _ = _ := by rw [hstep]; ring

/-- **Lemma 6.2(c), first identity (`(6.10)`).** For any prime `p ≡ 3 (mod 4)` and `β ≥ 1`,
`∑_{k=1}^{(p^{2β}-1)/2} Rem(k^2 ÷ p^{2β}) =`
`(1/4) * p^{2β} * (p^β - 1) * (p^β - 2/(p-1) * h^*(-p))`. -/
theorem sum_sq_mod_prime_pow_even_of_mod_four_eq_three
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3) {β : ℕ} (hβ : 1 ≤ β) :
    ∑ k ∈ Finset.Icc 1 ((p ^ (2 * β) - 1) / 2), ((k ^ 2 % p ^ (2 * β) : ℕ) : ℚ) =
      (1 / 4 : ℚ) * (p : ℚ) ^ (2 * β) * ((p : ℚ) ^ β - 1) *
        ((p : ℚ) ^ β - (2 / ((p : ℚ) - 1)) * hStar p) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp2 : p ≠ 2 := by omega
  have hp_sub0 : (p : ℚ) - 1 ≠ 0 := by
    have : (3 : ℚ) ≤ p := by exact_mod_cast (by have := hp.out.two_le; omega : 3 ≤ p)
    linarith
  obtain ⟨m, rfl⟩ : ∃ m, β = m + 1 := ⟨β - 1, by omega⟩
  clear hβ
  induction m with
  | zero =>
    have hstep := sum_sq_mod_odd_prime_pow_half_step hp2 0
    have h0 : Finset.Icc 1 ((p ^ 0 - 1) / 2) = ∅ := by simp
    rw [h0, Finset.sum_empty, sum_Icc_sq_mod_prime_of_mod_four_eq_three hp4] at hstep
    simp only [zero_add, pow_one, mul_zero, mul_one] at hstep ⊢
    have hmul : 2 * ∑ k ∈ Finset.Icc 1 ((p ^ 2 - 1) / 2), ((k ^ 2 % p ^ 2 : ℕ) : ℚ) =
        (1 / 2 : ℚ) * (p : ℚ) ^ 2 * ((p : ℚ) - 1) *
          ((p : ℚ) - (2 / ((p : ℚ) - 1)) * hStar p) := by
      rw [hstep]
      field_simp [hp_sub0]
      ring
    linarith
  | succ m ih =>
    have hstep := sum_sq_mod_odd_prime_pow_half_step hp2 (2 * (m + 1))
    have hexp : 2 * (m + 1) + 2 = 2 * (m + 2) := by omega
    rw [hexp, ih, sum_Icc_sq_mod_prime_of_mod_four_eq_three hp4] at hstep
    have he1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    have he2 : 2 * (m + 2) = 2 * (m + 1) + 2 := by omega
    have he3 : m + 2 = (m + 1) + 1 := by omega
    rw [he1] at hstep
    rw [← he3, he2]
    have hp3 : (p : ℚ) ^ 3 = (p : ℚ) * (p : ℚ) ^ 2 := by rw [pow_succ']
    have hp2m2 : (p : ℚ) ^ (2 * (m + 1) + 2) = (p : ℚ) ^ (2 * (m + 1)) * (p : ℚ) ^ 2 := by
      rw [pow_add]
    have hp2m3 : (p : ℚ) ^ (2 * m + 3) = (p : ℚ) ^ (2 * (m + 1)) * (p : ℚ) := by
      rw [show 2 * m + 3 = 2 * (m + 1) + 1 by omega, pow_succ]
    have hp2m4 : (p : ℚ) ^ (2 * (m + 2)) = (p : ℚ) ^ (2 * (m + 1)) * (p : ℚ) ^ 2 := by
      rw [show 2 * (m + 2) = 2 * (m + 1) + 2 by omega, pow_add]
    have hpm1 : (p : ℚ) ^ ((m + 1) + 1) = (p : ℚ) * (p : ℚ) ^ (m + 1) := by rw [pow_succ']
    have hp2m1 : (p : ℚ) ^ (2 * (m + 1)) = (p : ℚ) ^ (m + 1) * (p : ℚ) ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hp3, hp2m3, hp2m4, hp2m1] at hstep
    rw [hp2m2, hpm1, hp2m1, ← he2]
    field_simp [hp_sub0] at hstep ⊢
    linarith

/-- **Lemma 6.2(c), second identity (`(6.11)`).** For any prime `p ≡ 3 (mod 4)` and `β ≥ 0`,
`∑_{k=1}^{(p^{2β+1}-1)/2} Rem(k^2 ÷ p^{2β+1}) =`
`(1/4) * p^{2β+1} * (p^{β+1} - 1) * (p^β - 2/(p-1) * h^*(-p))`. -/
theorem sum_sq_mod_prime_pow_odd_of_mod_four_eq_three
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3) (β : ℕ) :
    ∑ k ∈ Finset.Icc 1 ((p ^ (2 * β + 1) - 1) / 2), ((k ^ 2 % p ^ (2 * β + 1) : ℕ) : ℚ) =
      (1 / 4 : ℚ) * (p : ℚ) ^ (2 * β + 1) * ((p : ℚ) ^ (β + 1) - 1) *
        ((p : ℚ) ^ β - (2 / ((p : ℚ) - 1)) * hStar p) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp2 : p ≠ 2 := by omega
  have hp_sub0 : (p : ℚ) - 1 ≠ 0 := by
    have : (3 : ℚ) ≤ p := by exact_mod_cast (by have := hp.out.two_le; omega : 3 ≤ p)
    linarith
  have hp_ne0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  induction β with
  | zero =>
    simp only [mul_zero, zero_add, pow_one, pow_zero]
    rw [sum_sq_mod_prime (by omega : 3 ≤ p), hStar_prime_mod_four_eq_three hp4]
    field_simp [hp_sub0, hp_ne0]
    ring
  | succ β ih =>
    have hstep := sum_sq_mod_odd_prime_pow_half_step hp2 (2 * β + 1)
    have hexp : (2 * β + 1) + 2 = 2 * (β + 1) + 1 := by omega
    rw [hexp, ih, sum_Icc_sq_mod_prime_of_mod_four_eq_three hp4] at hstep
    have he1 : (2 * β + 1) + 1 = 2 * β + 2 := by omega
    have he2 : (β + 1) + 1 = β + 2 := by omega
    have he3 : 2 * (β + 1) + 1 = 2 * β + 3 := by omega
    rw [he1, he3] at hstep
    rw [he2, he3]
    have hp3 : (p : ℚ) ^ 3 = (p : ℚ) * (p : ℚ) ^ 2 := by rw [pow_succ']
    have hp2b3 : (p : ℚ) ^ (2 * β + 3) = (p : ℚ) ^ (2 * β + 1) * (p : ℚ) ^ 2 := by rw [← pow_add]
    have hp2b2 : (p : ℚ) ^ (2 * β + 2) = (p : ℚ) ^ (2 * β + 1) * (p : ℚ) := by rw [pow_succ]
    have hpb2 : (p : ℚ) ^ (β + 2) = (p : ℚ) ^ 2 * (p : ℚ) ^ β := by
      rw [← pow_add]; congr 1; omega
    have hpb1 : (p : ℚ) ^ (β + 1) = (p : ℚ) * (p : ℚ) ^ β := by rw [pow_succ']
    have hp2b1 : (p : ℚ) ^ (2 * β + 1) = (p : ℚ) * ((p : ℚ) ^ β * (p : ℚ) ^ β) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    rw [hp3, hp2b3, hp2b2, hp2b1, hpb1] at hstep
    rw [hp2b3, hpb2, hpb1, hp2b1]
    field_simp [hp_sub0] at hstep ⊢
    calc (∑ k ∈ Finset.Icc 1 ((p ^ (2 * β + 3) - 1) / 2), ((k ^ 2 % p ^ (2 * β + 3) : ℕ) : ℚ)) *
            4 * ((p : ℚ) - 1)
        = ((2 ^ 2 * ∑ k ∈ Finset.Icc 1 ((p ^ (2 * β + 3) - 1) / 2),
            ((k ^ 2 % p ^ (2 * β + 3) : ℕ) : ℚ)) * 4 * ((p : ℚ) - 1)) / 4 := by ring
      _ = _ := by rw [hstep]; ring

/-! ### Proposition 6.1: Evaluations of `f(p^α)` at Prime Powers -/

/-- **Proposition 6.1(a), first identity (`(6.1)`).** For any integer `β ≥ 1`,
`f(2^{2β}) = 2^{2β-3} - 2^{β-2} + 3 / 4`. -/
theorem bouniakowskiDefect_two_pow_even {β : ℕ} (hβ : 1 ≤ β) :
    bouniakowskiDefect (2 ^ (2 * β)) =
      (2 : ℚ) ^ (2 * (β : ℤ) - 3) - (2 : ℚ) ^ ((β : ℤ) - 2) + 3 / 4 := by
  rcases eq_or_lt_of_le hβ with rfl | hβ2
  · norm_num [bouniakowskiDefect_four]
  have h4 : 4 ∣ 2 ^ (2 * β) := by
    have : 4 = 2 ^ 2 := by decide
    rw [this]; exact pow_dvd_pow 2 (by omega)
  have hdiv : 2 ^ (2 * β) / 4 = 1 * (2 ^ (β - 1)) ^ 2 := by
    rw [one_mul, ← pow_mul, mul_comm (β - 1) 2]
    have : 2 ^ (2 * β) = 4 * 2 ^ (2 * (β - 1)) := by
      have : 4 = 2 ^ 2 := by decide
      rw [this, ← pow_add]; congr 1; omega
    rw [this, Nat.mul_div_right _ (by decide)]
  rw [bouniakowskiDefect_eq_of_four_dvd (pow_pos (by decide) _) h4 squarefree_one hdiv]
  have hhalf : 2 ^ (2 * β) / 2 = 2 ^ (2 * β - 1) := by
    have : 2 ^ (2 * β) = 2 * 2 ^ (2 * β - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * β), pow_succ']
    rw [this, Nat.mul_div_right _ (by decide)]
  rw [hhalf, sum_sq_mod_two_pow_even hβ]
  have hp2b : ((2 ^ (2 * β) : ℕ) : ℚ) = 8 * (2 : ℚ) ^ (2 * β - 3) := by
    have : 2 ^ (2 * β) = 8 * 2 ^ (2 * β - 3) := by
      have : 8 = 2 ^ 3 := by decide
      rw [this, ← pow_add]; congr 1; omega
    exact_mod_cast this
  have hp2b2 : (2 : ℚ) ^ (2 * β - 2) = 2 * (2 : ℚ) ^ (2 * β - 3) := by
    conv_lhs => rw [show 2 * β - 2 = (2 * β - 3) + 1 by omega, pow_succ]
    ring
  have hpb1 : ((2 ^ (β - 1) : ℕ) : ℚ) = 2 * (2 : ℚ) ^ (β - 2) := by
    have : 2 ^ (β - 1) = 2 * 2 ^ (β - 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ β - 1), pow_succ',
        show β - 1 - 1 = β - 2 by omega]
    exact_mod_cast this
  have hpb : (2 : ℚ) ^ β = 4 * (2 : ℚ) ^ (β - 2) := by
    rw [show β = (β - 2) + 2 by omega, pow_add]; norm_num; ring
  have hp2b' : (2 : ℚ) ^ (2 * β) = 8 * (2 : ℚ) ^ (2 * β - 3) := by
    rw [show 2 * β = (2 * β - 3) + 3 by omega, pow_add]; norm_num; ring
  rw [hp2b, hp2b2, hpb1, hpb, hp2b',
    show 2 * (β : ℤ) - 3 = ((2 * β - 3 : ℕ) : ℤ) by omega,
    show (β : ℤ) - 2 = ((β - 2 : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast]
  have hne : (2 : ℚ) ^ (2 * β - 3) ≠ 0 := pow_ne_zero _ (by decide)
  field_simp [hne]
  ring

/-- **Proposition 6.1(a), second identity (`(6.2)`).** For any integer `β ≥ 1`,
`f(2^{2β+1}) = 2^{2β-2} - 2^{β-1} + 3 / 4`. -/
theorem bouniakowskiDefect_two_pow_odd {β : ℕ} (hβ : 1 ≤ β) :
    bouniakowskiDefect (2 ^ (2 * β + 1)) =
      (2 : ℚ) ^ (2 * β - 2) - (2 : ℚ) ^ (β - 1) + 3 / 4 := by
  have h4 : 4 ∣ 2 ^ (2 * β + 1) := by
    have : 4 = 2 ^ 2 := by decide
    rw [this]; exact pow_dvd_pow 2 (by omega)
  have hdiv : 2 ^ (2 * β + 1) / 4 = 2 * (2 ^ (β - 1)) ^ 2 := by
    rw [← pow_mul, mul_comm (β - 1) 2]
    have : 2 ^ (2 * β + 1) = 4 * (2 * 2 ^ (2 * (β - 1))) := by
      have : 4 = 2 ^ 2 := by decide
      rw [this, mul_left_comm, ← pow_add, ← pow_succ']; congr 1; omega
    rw [this, Nat.mul_div_right _ (by decide)]
  rw [bouniakowskiDefect_eq_of_four_dvd (pow_pos (by decide) _) h4 Nat.prime_two.squarefree hdiv]
  have hhalf : 2 ^ (2 * β + 1) / 2 = 2 ^ (2 * β) := by
    rw [pow_succ', Nat.mul_div_right _ (by decide)]
  rw [hhalf, sum_sq_mod_two_pow_odd hβ]
  have hp2b1 : ((2 ^ (2 * β + 1) : ℕ) : ℚ) = 8 * (2 : ℚ) ^ (2 * β - 2) := by
    have : 2 ^ (2 * β + 1) = 8 * 2 ^ (2 * β - 2) := by
      have : 8 = 2 ^ 3 := by decide
      rw [this, ← pow_add]; congr 1; omega
    exact_mod_cast this
  have hp2b1' : (2 : ℚ) ^ (2 * β + 1) = 8 * (2 : ℚ) ^ (2 * β - 2) := by
    rw [show 2 * β + 1 = (2 * β - 2) + 3 by omega, pow_add]; norm_num; ring
  have hp2b_sub : (2 : ℚ) ^ (2 * β - 1) = 2 * (2 : ℚ) ^ (2 * β - 2) := by
    conv_lhs => rw [show 2 * β - 1 = (2 * β - 2) + 1 by omega, pow_succ]
    ring
  have hpb1 : ((2 ^ (β - 1) : ℕ) : ℚ) = (2 : ℚ) ^ (β - 1) := by exact_mod_cast rfl
  have hpb : (2 : ℚ) ^ β = 2 * (2 : ℚ) ^ (β - 1) := by
    conv_lhs => rw [show β = (β - 1) + 1 by omega, pow_succ]
    ring
  rw [hp2b1, hp2b1', hp2b_sub, hpb1, hpb]
  have hne : (2 : ℚ) ^ (2 * β - 2) ≠ 0 := pow_ne_zero _ (by decide)
  field_simp [hne]
  ring

/-- **Proposition 6.1(b), first identity (`(6.3)`).** For any prime `p ≡ 1 (mod 4)` and `β ≥ 1`,
`f(p^{2β}) = (1 / 4) * (p^β - 1)`. -/
theorem bouniakowskiDefect_prime_pow_even_of_mod_four_eq_one
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) {β : ℕ} (hβ : 1 ≤ β) :
    bouniakowskiDefect (p ^ (2 * β)) = (1 / 4 : ℚ) * ((p : ℚ) ^ β - 1) := by
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hodd_pow : Odd (p ^ (2 * β)) := hp_odd.pow
  have h4 : ¬ 4 ∣ p ^ (2 * β) := by obtain ⟨k, hk⟩ := hodd_pow; omega
  have hdiv : p ^ (2 * β) = 1 * (p ^ β) ^ 2 := by
    rw [one_mul, ← pow_mul, mul_comm]
  rw [bouniakowskiDefect_eq_of_not_four_dvd (pow_pos hp.out.pos _) h4 squarefree_one hdiv]
  have h2div : 2 * (p ^ (2 * β) / 4) = (p ^ (2 * β) - 1) / 2 := by
    obtain ⟨m, hm⟩ : ∃ m, p ^ (2 * β) = 4 * m + 1 := by
      have : p ^ (2 * β) % 4 = 1 := by
        rw [Nat.pow_mod, hp4, one_pow]; norm_num
      exact ⟨p ^ (2 * β) / 4, by omega⟩
    omega
  have hdiv_q : ((p ^ (2 * β) / 4 : ℕ) : ℚ) = ((p : ℚ) ^ (2 * β) - 1) / 4 := by
    have hmod : p ^ (2 * β) % 4 = 1 := by rw [Nat.pow_mod, hp4, one_pow]; norm_num
    have h1 : 4 * (p ^ (2 * β) / 4) + 1 = p ^ (2 * β) := by omega
    have h2 : (4 : ℚ) * ((p ^ (2 * β) / 4 : ℕ) : ℚ) + 1 = (p : ℚ) ^ (2 * β) := by
      exact_mod_cast h1
    linarith
  rw [h2div, sum_sq_mod_prime_pow_even_of_mod_four_eq_one hp4 hβ, hdiv_q]
  have hp_pow_q : ((p ^ (2 * β) : ℕ) : ℚ) = (p : ℚ) ^ (2 * β) := by exact_mod_cast rfl
  have hpb_q : ((p ^ β : ℕ) : ℚ) = (p : ℚ) ^ β := by exact_mod_cast rfl
  rw [hp_pow_q, hpb_q]
  have hp3b : (p : ℚ) ^ (3 * β) = (p : ℚ) ^ (2 * β) * (p : ℚ) ^ β := by
    rw [← pow_add]; congr 1; omega
  have hp2b : (p : ℚ) ^ (2 * β) = (p : ℚ) ^ β * (p : ℚ) ^ β := by
    rw [← pow_add]; congr 1; omega
  rw [hp3b, hp2b]
  have hne : (p : ℚ) ^ β ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  field_simp [hne]
  ring

/-- **Proposition 6.1(b), second identity (`(6.3)`).** For any prime `p ≡ 1 (mod 4)` and `β ≥ 0`,
`f(p^{2β+1}) = (1 / 4) * (p^β - 1)` (recovering Proposition 1.1 at `β = 0`). -/
theorem bouniakowskiDefect_prime_pow_odd_of_mod_four_eq_one
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) (β : ℕ) :
    bouniakowskiDefect (p ^ (2 * β + 1)) = (1 / 4 : ℚ) * ((p : ℚ) ^ β - 1) := by
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hodd_pow : Odd (p ^ (2 * β + 1)) := hp_odd.pow
  have h4 : ¬ 4 ∣ p ^ (2 * β + 1) := by obtain ⟨k, hk⟩ := hodd_pow; omega
  have hdiv : p ^ (2 * β + 1) = p * (p ^ β) ^ 2 := by
    rw [← pow_mul, mul_comm β 2, pow_succ']
  rw [bouniakowskiDefect_eq_of_not_four_dvd (pow_pos hp.out.pos _) h4 hp.out.squarefree hdiv]
  have hmod4 : p ^ (2 * β + 1) % 4 = 1 := by
    rw [Nat.pow_mod, hp4, one_pow]; norm_num
  have h2div : 2 * (p ^ (2 * β + 1) / 4) = (p ^ (2 * β + 1) - 1) / 2 := by omega
  have hdiv_q : ((p ^ (2 * β + 1) / 4 : ℕ) : ℚ) = ((p : ℚ) ^ (2 * β + 1) - 1) / 4 := by
    have h1 : 4 * (p ^ (2 * β + 1) / 4) + 1 = p ^ (2 * β + 1) := by omega
    have h2 : (4 : ℚ) * ((p ^ (2 * β + 1) / 4 : ℕ) : ℚ) + 1 = (p : ℚ) ^ (2 * β + 1) := by
      exact_mod_cast h1
    linarith
  rw [h2div, sum_sq_mod_prime_pow_odd_of_mod_four_eq_one hp4 β, hdiv_q]
  have hp_pow_q : ((p ^ (2 * β + 1) : ℕ) : ℚ) = (p : ℚ) ^ (2 * β + 1) := by exact_mod_cast rfl
  have hpb_q : ((p ^ β : ℕ) : ℚ) = (p : ℚ) ^ β := by exact_mod_cast rfl
  rw [hp_pow_q, hpb_q]
  have hp3b1 : (p : ℚ) ^ (3 * β + 1) = (p : ℚ) ^ (2 * β + 1) * (p : ℚ) ^ β := by
    rw [← pow_add]; congr 1; omega
  have hp2b1 : (p : ℚ) ^ (2 * β + 1) = (p : ℚ) * ((p : ℚ) ^ β * (p : ℚ) ^ β) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  have hpb1 : (p : ℚ) ^ (β + 1) = (p : ℚ) * (p : ℚ) ^ β := by rw [pow_succ']
  rw [hp3b1, hp2b1, hpb1]
  have hne : (p : ℚ) ^ β ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  field_simp [hne, hp0]
  ring

private lemma pow_two_mul_mod_four_eq_one {p : ℕ} (hp4 : p % 4 = 3) (β : ℕ) :
    p ^ (2 * β) % 4 = 1 := by
  have : p ^ (2 * β) = (p ^ 2) ^ β := by rw [← pow_mul, mul_comm]
  rw [this, Nat.pow_mod, show p ^ 2 % 4 = 1 by
    obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
    have : p ^ 2 = 4 * (4 * k ^ 2 + 6 * k + 2) + 1 := by rw [hk]; ring
    rw [this, Nat.mul_add_mod], one_pow]
  norm_num

/-- **Proposition 6.1(c), first identity (`(6.4)`).** For any prime `p ≡ 3 (mod 4)` and `β ≥ 1`,
`f(p^{2β}) = (1 / 4) * (p^β - 1) * (1 - 2/(p-1) * h^*(-p))`. -/
theorem bouniakowskiDefect_prime_pow_even_of_mod_four_eq_three
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3) {β : ℕ} (hβ : 1 ≤ β) :
    bouniakowskiDefect (p ^ (2 * β)) =
      (1 / 4 : ℚ) * ((p : ℚ) ^ β - 1) *
        (1 - (2 / ((p : ℚ) - 1)) * hStar p) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hodd_pow : Odd (p ^ (2 * β)) := hp_odd.pow
  have h4 : ¬ 4 ∣ p ^ (2 * β) := by obtain ⟨k, hk⟩ := hodd_pow; omega
  have hdiv : p ^ (2 * β) = 1 * (p ^ β) ^ 2 := by
    rw [one_mul, ← pow_mul, mul_comm]
  rw [bouniakowskiDefect_eq_of_not_four_dvd (pow_pos hp.out.pos _) h4 squarefree_one hdiv]
  have hmod4 : p ^ (2 * β) % 4 = 1 := pow_two_mul_mod_four_eq_one hp4 β
  have h2div : 2 * (p ^ (2 * β) / 4) = (p ^ (2 * β) - 1) / 2 := by omega
  have hdiv_q : ((p ^ (2 * β) / 4 : ℕ) : ℚ) = ((p : ℚ) ^ (2 * β) - 1) / 4 := by
    have h1 : 4 * (p ^ (2 * β) / 4) + 1 = p ^ (2 * β) := by omega
    have h2 : (4 : ℚ) * ((p ^ (2 * β) / 4 : ℕ) : ℚ) + 1 = (p : ℚ) ^ (2 * β) := by
      exact_mod_cast h1
    linarith
  rw [h2div, sum_sq_mod_prime_pow_even_of_mod_four_eq_three hp4 hβ, hdiv_q]
  have hp_pow_q : ((p ^ (2 * β) : ℕ) : ℚ) = (p : ℚ) ^ (2 * β) := by exact_mod_cast rfl
  have hpb_q : ((p ^ β : ℕ) : ℚ) = (p : ℚ) ^ β := by exact_mod_cast rfl
  rw [hp_pow_q, hpb_q]
  have hp2b : (p : ℚ) ^ (2 * β) = (p : ℚ) ^ β * (p : ℚ) ^ β := by
    rw [← pow_add]; congr 1; omega
  rw [hp2b]
  have hne : (p : ℚ) ^ β ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hp_sub0 : (p : ℚ) - 1 ≠ 0 := by
    have : (3 : ℚ) ≤ p := by exact_mod_cast (by have := hp.out.two_le; omega : 3 ≤ p)
    linarith
  field_simp [hne, hp_sub0]
  ring

/-- **Auxiliary boundary congruence `(6.11a)`.** For any `p ≡ 3 (mod 4)` (in particular, any
prime `p ≡ 3 (mod 4)`) and `β ≥ 0`, `Rem(((p^{2β+1} - 1)/2)^2 ÷ p^{2β+1}) = (p^{2β+1} + 1) / 4`. -/
theorem sq_half_sub_one_mod_prime_pow_odd
    {p : ℕ} (hp4 : p % 4 = 3) (β : ℕ) :
    (((p ^ (2 * β + 1) - 1) / 2) ^ 2 % p ^ (2 * β + 1) : ℕ) =
      (p ^ (2 * β + 1) + 1) / 4 := by
  have hmod4 : p ^ (2 * β + 1) % 4 = 3 := by
    rw [pow_succ', Nat.mul_mod, hp4, pow_two_mul_mod_four_eq_one hp4 β]
  obtain ⟨m, hm⟩ : ∃ m, p ^ (2 * β + 1) = 4 * m + 3 := ⟨p ^ (2 * β + 1) / 4, by omega⟩
  have hhalf : (p ^ (2 * β + 1) - 1) / 2 = 2 * m + 1 := by omega
  have hrhs : (p ^ (2 * β + 1) + 1) / 4 = m + 1 := by omega
  rw [hhalf, hrhs]
  have hid : (2 * m + 1) ^ 2 = p ^ (2 * β + 1) * m + (m + 1) := by
    rw [hm]; ring
  rw [hid, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : m + 1 < p ^ (2 * β + 1))]

/-- **Proposition 6.1(c), second identity (`(6.5)`).** For any prime `p ≡ 3 (mod 4)` and `β ≥ 0`,
`f(p^{2β+1}) = (-1 / 4) * (p^{β+1} - 1) * (p^β + 2/(p-1) * h^*(-p))` (recovering Proposition 1.2
at `β = 0`). -/
theorem bouniakowskiDefect_prime_pow_odd_of_mod_four_eq_three
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3) (β : ℕ) :
    bouniakowskiDefect (p ^ (2 * β + 1)) =
      (-1 / 4 : ℚ) * ((p : ℚ) ^ (β + 1) - 1) *
        ((p : ℚ) ^ β + (2 / ((p : ℚ) - 1)) * hStar p) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hodd_pow : Odd (p ^ (2 * β + 1)) := hp_odd.pow
  have h4 : ¬ 4 ∣ p ^ (2 * β + 1) := by obtain ⟨k, hk⟩ := hodd_pow; omega
  have hdiv : p ^ (2 * β + 1) = p * (p ^ β) ^ 2 := by
    rw [← pow_mul, mul_comm β 2, pow_succ']
  rw [bouniakowskiDefect_eq_of_not_four_dvd (pow_pos hp.out.pos _) h4 hp.out.squarefree hdiv]
  have hmod4 : p ^ (2 * β + 1) % 4 = 3 := by
    rw [pow_succ', Nat.mul_mod, hp4, pow_two_mul_mod_four_eq_one hp4 β]
  have h2div : 2 * (p ^ (2 * β + 1) / 4) = (p ^ (2 * β + 1) - 3) / 2 := by omega
  have hIcc : Finset.Icc 1 ((p ^ (2 * β + 1) - 1) / 2) =
      insert ((p ^ (2 * β + 1) - 1) / 2) (Finset.Icc 1 ((p ^ (2 * β + 1) - 3) / 2)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot_mem : (p ^ (2 * β + 1) - 1) / 2 ∉ Finset.Icc 1 ((p ^ (2 * β + 1) - 3) / 2) := by
    simp only [Finset.mem_Icc]; omega
  have hsum_split : ∑ k ∈ Finset.Icc 1 ((p ^ (2 * β + 1) - 3) / 2),
      ((k ^ 2 % p ^ (2 * β + 1) : ℕ) : ℚ) =
      ∑ k ∈ Finset.Icc 1 ((p ^ (2 * β + 1) - 1) / 2), ((k ^ 2 % p ^ (2 * β + 1) : ℕ) : ℚ) -
        ((p : ℚ) ^ (2 * β + 1) + 1) / 4 := by
    have h1 : ∑ k ∈ Finset.Icc 1 ((p ^ (2 * β + 1) - 1) / 2),
        ((k ^ 2 % p ^ (2 * β + 1) : ℕ) : ℚ) =
        ((((p ^ (2 * β + 1) - 1) / 2) ^ 2 % p ^ (2 * β + 1) : ℕ) : ℚ) +
          ∑ k ∈ Finset.Icc 1 ((p ^ (2 * β + 1) - 3) / 2),
            ((k ^ 2 % p ^ (2 * β + 1) : ℕ) : ℚ) := by
      rw [hIcc, Finset.sum_insert hnot_mem]
    have hlast : ((((p ^ (2 * β + 1) - 1) / 2) ^ 2 % p ^ (2 * β + 1) : ℕ) : ℚ) =
        ((p : ℚ) ^ (2 * β + 1) + 1) / 4 := by
      rw [sq_half_sub_one_mod_prime_pow_odd hp4 β]
      have h4dvd : 4 ∣ p ^ (2 * β + 1) + 1 := by omega
      have h4n := Nat.mul_div_cancel' h4dvd
      have h4q : (4 : ℚ) * (((p ^ (2 * β + 1) + 1) / 4 : ℕ) : ℚ) = (p : ℚ) ^ (2 * β + 1) + 1 := by
        exact_mod_cast h4n
      linarith
    linarith
  have hdiv_q : ((p ^ (2 * β + 1) / 4 : ℕ) : ℚ) = ((p : ℚ) ^ (2 * β + 1) - 3) / 4 := by
    have h1 : 4 * (p ^ (2 * β + 1) / 4) + 3 = p ^ (2 * β + 1) := by omega
    have h2 : (4 : ℚ) * ((p ^ (2 * β + 1) / 4 : ℕ) : ℚ) + 3 = (p : ℚ) ^ (2 * β + 1) := by
      exact_mod_cast h1
    linarith
  rw [h2div, hsum_split, sum_sq_mod_prime_pow_odd_of_mod_four_eq_three hp4 β, hdiv_q]
  have hp_pow_q : ((p ^ (2 * β + 1) : ℕ) : ℚ) = (p : ℚ) ^ (2 * β + 1) := by exact_mod_cast rfl
  have hpb_q : ((p ^ β : ℕ) : ℚ) = (p : ℚ) ^ β := by exact_mod_cast rfl
  rw [hp_pow_q, hpb_q]
  have hp2b1 : (p : ℚ) ^ (2 * β + 1) = (p : ℚ) * ((p : ℚ) ^ β * (p : ℚ) ^ β) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  have hpb1 : (p : ℚ) ^ (β + 1) = (p : ℚ) * (p : ℚ) ^ β := by rw [pow_succ']
  rw [hp2b1, hpb1]
  have hne : (p : ℚ) ^ β ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp_sub0 : (p : ℚ) - 1 ≠ 0 := by
    have : (3 : ℚ) ≤ p := by exact_mod_cast (by have := hp.out.two_le; omega : 3 ≤ p)
    linarith
  field_simp [hne, hp0, hp_sub0]
  ring

/-! ### Table 2 Spot Checks -/

/-- Table 2 spot check: `4 * f(2^4) = 7`. -/
theorem bouniakowskiDefect_two_pow_four : 4 * bouniakowskiDefect (2 ^ 4) = 7 := by
  have h := bouniakowskiDefect_two_pow_even (β := 2) (by decide)
  norm_num at h ⊢
  linarith

/-- Table 2 spot check: `3 * f(3^5) = -182`. -/
theorem bouniakowskiDefect_three_pow_five : 3 * bouniakowskiDefect (3 ^ 5) = -182 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := bouniakowskiDefect_prime_pow_odd_of_mod_four_eq_three (p := 3) rfl 2
  rw [hStar_three] at h
  norm_num at h ⊢
  linarith

/-- Table 2 spot check: `f(5^6) = 31`. -/
theorem bouniakowskiDefect_five_pow_six : bouniakowskiDefect (5 ^ 6) = 31 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := bouniakowskiDefect_prime_pow_even_of_mod_four_eq_one (p := 5) rfl (β := 3) (by decide)
  norm_num at h ⊢
  exact h

/-- Table 2 spot check: `f(7^5) = -4218`. -/
theorem bouniakowskiDefect_seven_pow_five : bouniakowskiDefect (7 ^ 5) = -4218 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := bouniakowskiDefect_prime_pow_odd_of_mod_four_eq_three (p := 7) rfl 2
  rw [hStar_of_ne_three (by decide), QuadraticAlgebra.classNumber_neg_seven] at h
  norm_num at h ⊢
  exact h

end Papers.arxiv_2510_04387
