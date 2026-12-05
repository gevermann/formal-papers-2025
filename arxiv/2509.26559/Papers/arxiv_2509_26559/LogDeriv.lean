module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Sriram, A. David Christopher,
   "Congruences Relating Regular Partition Functions, a Genearalised Tau Function and Partition
   Function Weighted Composition Sums", arXiv:2509.26559, https://arxiv.org/abs/2509.26559.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26559.Defs

/-!
# Divisibility Properties of $\tau_k(n)$ via Logarithmic Differentiation

This module formalizes Section 2 of S. Sriram and A. David Christopher, *Congruences Relating
Regular Partition Functions, a Genearalised Tau Function and Partition Function Weighted
Composition Sums* (`arXiv:2509.26559`), proved under standard Lean axioms:

1. **Modulo $k - 1$ when $k - 1$ is prime**: the pentagonal convolution identity connecting
   $\tau_{k-1}$ and $\tau_k$, the logarithmic-derivative recurrence for $n \tau_k(n+1)$ in terms
   of $\sigma_1$, the coprimality divisibility step, the pentagonal-avoidance criterion for
   $\tau_k(n) \equiv 0 \pmod{k - 1}$, its specialization to $\tau(n) \pmod{23}$ (with explicit
   witness at $n = 5$), and Mordell's divisibility criterion $\tau(23n + m) \equiv 0 \pmod{23}$.
2. **Modulo divisors of $k$**: the formal power-series derivative congruence $n [X^n] f^k \equiv 0
   \pmod k$, the recurrence congruence $n \tau_k(n + 1) \equiv 0 \pmod{|k|}$, its divisor
   generalization $\tau_k(|k|m + dr + 1) \equiv 0 \pmod{|k|/d}$ for $d \mid |k|$ with $d < |k|$
   and $\gcd(r, |k|/d) = 1$, and the $k = 24$ congruences for $\tau(n)$ (including a direct proof
   of $\tau(8k + 7) \equiv 0 \pmod 8$, explicit values $\tau(5) = 4830$, $\tau(9) = -113643$,
   $\tau(13) = -577738$, counterexamples to three mispaired modulus/residue items in the source,
   and the sharp repaired congruences).

## Main declarations

- `Papers.«arxiv-2509.26559».sum_tauGen_sub_one_mul_eulerOmega`,
  `Papers.«arxiv-2509.26559».mul_tauGen_succ_eq_neg_mul_sum_sigma`,
  `Papers.«arxiv-2509.26559».mul_tauGen_sub_one_succ_eq`,
  `Papers.«arxiv-2509.26559».tauGen_succ_modEq_zero_of_coprime`,
  `Papers.«arxiv-2509.26559».tauGen_modEq_zero_mod_sub_one_of_forall_pentagonal`,
  `Papers.«arxiv-2509.26559».tauGen_modEq_zero_mod_sub_one_of_pentagonal_avoid`:
  pentagonal convolution, logarithmic-derivative recurrence, and prime-$k-1$ divisibility
  criterion.
- `Papers.«arxiv-2509.26559».ramanujanTau_modEq_zero_mod_twentyThree_of_pentagonal_avoid`,
  `Papers.«arxiv-2509.26559».ramanujanTau_five_modEq_zero_mod_twentyThree_via_prop`,
  `Papers.«arxiv-2509.26559».ramanujanTau_twentyThree_mul_add_modEq_zero`:
  specialization to $\tau(n) \pmod{23}$ and Mordell's congruence.
- `Papers.«arxiv-2509.26559».mul_coeff_pow_modEq_zero`,
  `Papers.«arxiv-2509.26559».mul_tauGen_succ_modEq_zero_all`,
  `Papers.«arxiv-2509.26559».tauGen_mul_add_mul_add_one_modEq_zero`,
  `Papers.«arxiv-2509.26559».tauGen_mul_add_mul_add_one_modEq_zero_int`:
  power-series derivative congruence and divisor-of-$k$ congruences for $\tau_k$.
- `Papers.«arxiv-2509.26559».ramanujanTau_twentyFour_mul_add_one_mod_twentyFour`,
  `Papers.«arxiv-2509.26559».ramanujanTau_eight_mul_add_seven_mod_eight`,
  `Papers.«arxiv-2509.26559».ramanujanTau_twentyFour_mul_add_one_mod_eight`,
  `Papers.«arxiv-2509.26559».ramanujanTau_twentyFour_mul_add_twentyTwo_mod_eight`,
  `Papers.«arxiv-2509.26559».ramanujanTau_five`,
  `Papers.«arxiv-2509.26559».ramanujanTau_nine`,
  `Papers.«arxiv-2509.26559».ramanujanTau_thirteen`,
  `Papers.«arxiv-2509.26559».not_ramanujanTau_mod_twelve_prop25_two`,
  `Papers.«arxiv-2509.26559».not_ramanujanTau_mod_six_prop25_four`,
  `Papers.«arxiv-2509.26559».not_ramanujanTau_mod_four_prop25_five`,
  `Papers.«arxiv-2509.26559».ramanujanTau_twentyFour_mul_add_one_mod_twelve`,
  `Papers.«arxiv-2509.26559».ramanujanTau_twentyFour_mul_add_one_mod_six`,
  `Papers.«arxiv-2509.26559».ramanujanTau_twentyFour_mul_add_one_mod_four`,
  `Papers.«arxiv-2509.26559».ramanujanTau_twentyFour_mul_add_one_mod_three`,
  `Papers.«arxiv-2509.26559».ramanujanTau_twentyFour_mul_add_thirteen_mod_two`:
  congruences for $\tau(n)$ modulo divisors of $24$, counterexamples, and repaired statements.

## Source correspondence

Source file: `manuscript-new.tex`, Section 2 (lines 135–219):

- Subsection 2.1 (lines 137–175):
  - Eq. `\eqref{identity1}` (line 152): `sum_tauGen_sub_one_mul_eulerOmega`.
  - Eq. `\eqref{recurrence}` (line 161): `mul_tauGen_succ_eq_neg_mul_sum_sigma` and
    `mul_tauGen_sub_one_succ_eq`.
  - Coprimality divisibility step (lines 163–164): `tauGen_succ_modEq_zero_of_coprime`.
  - Proposition 2.1 (`\label{modulok-1}`, lines 138–142):
    `tauGen_modEq_zero_mod_sub_one_of_forall_pentagonal` and
    `tauGen_modEq_zero_mod_sub_one_of_pentagonal_avoid`.
  - Remark 2.2 (lines 166–175):
    `ramanujanTau_modEq_zero_mod_twentyThree_of_pentagonal_avoid`,
    `ramanujanTau_five_modEq_zero_mod_twentyThree_via_prop`, and
    `ramanujanTau_twentyThree_mul_add_modEq_zero`.
- Subsection 2.2 (lines 176–219):
  - Derivative congruence (lines 177–185): `mul_coeff_pow_modEq_zero`.
  - Proposition 2.3 (`\label{modulok}`, lines 187–192): `mul_tauGen_succ_modEq_zero_all`
    (generalizing Proposition 2.3 to all $n \in \mathbb{N}$ and $k \in \mathbb{Z}$).
  - Proposition 2.4 (`\label{modulo-divisorsofk}`, lines 194–200):
    `tauGen_mul_add_mul_add_one_modEq_zero` and `tauGen_mul_add_mul_add_one_modEq_zero_int`.
  - Proposition 2.5 (lines 210–219):
    - Item (1) (line 213): `ramanujanTau_twentyFour_mul_add_one_mod_twentyFour`.
    - Item (3) (line 215): `ramanujanTau_eight_mul_add_seven_mod_eight`,
      `ramanujanTau_twentyFour_mul_add_one_mod_eight`, and
      `ramanujanTau_twentyFour_mul_add_twentyTwo_mod_eight`.
    - Disproofs of items (2), (4), (5) as printed (lines 214, 216, 217):
      `not_ramanujanTau_mod_twelve_prop25_two`, `not_ramanujanTau_mod_six_prop25_four`,
      `not_ramanujanTau_mod_four_prop25_five`.
    - Sharp repaired congruences for items (2), (4), (5):
      `ramanujanTau_twentyFour_mul_add_one_mod_twelve`,
      `ramanujanTau_twentyFour_mul_add_one_mod_six`,
      `ramanujanTau_twentyFour_mul_add_one_mod_four`,
      `ramanujanTau_twentyFour_mul_add_one_mod_three`,
      `ramanujanTau_twentyFour_mul_add_thirteen_mod_two`.
-/

public section

open scoped ArithmeticFunction.sigma Finset PowerSeries

namespace Papers.arxiv_2509_26559

/-! ### 1. Subsection 2.1: $\tau_k(n)$ Modulo $k - 1$ when $k - 1$ is Prime -/

/-- Pentagonal convolution identity connecting $\tau_{k-1}$ and $\tau_k$: for every $n \ge 1$ and
$k \in \mathbb{Z}$, $\sum_{i = 0}^{n - 1} \tau_{k-1}(n - i) \omega(i) = \tau_k(n)$. -/
theorem sum_tauGen_sub_one_mul_eulerOmega {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    ∑ i ∈ Finset.range n, tauGen (k - 1) (n - i) * eulerOmega i = tauGen k n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hcoeff := congrArg (PowerSeries.coeff m) (tauGenUnitSeries_sub_one_mul k)
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  dsimp only at hcoeff
  rw [tauGen_succ, ← hcoeff]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hsub : m + 1 - i = (m - i) + 1 := by omega
  rw [hsub, tauGen_succ, eulerOmega_def, mul_comm]

/-- Logarithmic-derivative recurrence for the generalized tau function: for every $k \in \mathbb{Z}$
and $n \in \mathbb{N}$,
$n \tau_k(n + 1) = -k \sum_{i = 1}^n \tau_k(i) \sigma_1(n + 1 - i)$. -/
theorem mul_tauGen_succ_eq_neg_mul_sum_sigma (k : ℤ) (n : ℕ) :
    (n : ℤ) * tauGen k (n + 1) =
      -k * ∑ i ∈ Finset.Icc 1 n, tauGen k i * (ArithmeticFunction.sigma 1 (n + 1 - i) : ℤ) := by
  rcases n with _ | m
  · simp
  · have hcoeff := congrArg (PowerSeries.coeff (m + 1)) (X_mul_derivative_tauGenUnitSeries k)
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, ← tauGen_succ,
      mul_comm (tauGen k (m + 1 + 1)), ← Nat.cast_succ, neg_mul, smul_mul_assoc,
      map_neg, map_zsmul, zsmul_eq_mul, Int.cast_id] at hcoeff
    rw [hcoeff, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ']
    dsimp only
    have hD0 : (TauCeti.divisorSumSeries (R := ℤ) 1).coeff 0 = 0 := by simp
    rw [hD0, zero_mul, add_zero]
    have hbij :
        ∑ x ∈ Finset.range (m + 1),
            (TauCeti.divisorSumSeries (R := ℤ) 1).coeff (x + 1) *
              (tauGenUnitSeries k).coeff (m + 1 - (x + 1)) =
          ∑ i ∈ Finset.Icc 1 (m + 1),
            tauGen k i * (ArithmeticFunction.sigma 1 (m + 1 + 1 - i) : ℤ) := by
      refine Finset.sum_bij (fun x _ ↦ m + 1 - x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_range] at hx
        rw [Finset.mem_Icc]
        omega
      · intro x₁ hx₁ x₂ hx₂ h
        rw [Finset.mem_range] at hx₁ hx₂
        omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        refine ⟨m + 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro x hx
        rw [Finset.mem_range] at hx
        have hi1 : m + 1 - x = (m - x) + 1 := by omega
        have hj : m + 1 + 1 - (m + 1 - x) = x + 1 := by omega
        have hsub : m + 1 - (x + 1) = m - x := by omega
        rw [hj, hi1, hsub, tauGen_succ, TauCeti.coeff_divisorSumSeries]
        ring
    rw [hbij, neg_mul]

/-- Logarithmic-derivative recurrence specialized to parameter $k - 1$:
$n \tau_{k-1}(n + 1) = -(k - 1) \sum_{i = 1}^n \tau_{k-1}(i) \sigma_1(n + 1 - i)$. -/
theorem mul_tauGen_sub_one_succ_eq (k : ℤ) (n : ℕ) :
    (n : ℤ) * tauGen (k - 1) (n + 1) =
      -(k - 1) * ∑ i ∈ Finset.Icc 1 n,
        tauGen (k - 1) i * (ArithmeticFunction.sigma 1 (n + 1 - i) : ℤ) :=
  mul_tauGen_succ_eq_neg_mul_sum_sigma (k - 1) n

/-- Coprimality divisibility step: if $n$ and $k$ are coprime in $\mathbb{Z}$, then
$\tau_k(n + 1) \equiv 0 \pmod k$. -/
theorem tauGen_succ_modEq_zero_of_coprime (k : ℤ) {n : ℕ} (hcop : IsCoprime (n : ℤ) k) :
    tauGen k (n + 1) ≡ 0 [ZMOD k] := by
  rw [Int.modEq_zero_iff_dvd]
  have hdvd : k ∣ (n : ℤ) * tauGen k (n + 1) := by
    rw [mul_tauGen_succ_eq_neg_mul_sum_sigma]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl k)) _
  exact hcop.symm.dvd_of_dvd_mul_left hdvd

private lemma isCoprime_of_prime_not_dvd {p a : ℤ} (hp : Prime p) (hnd : ¬ p ∣ a) :
    IsCoprime a p := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  obtain ⟨c, hc⟩ := Int.gcd_dvd_right a p
  have hdvd_a : ((Int.gcd a p : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left a p
  rcases hp.irreducible.isUnit_or_isUnit hc with hunit | hunit
  · rcases Int.isUnit_iff.mp hunit with h1 | h1
    · exact Int.ofNat.inj h1
    · omega
  · exfalso
    have hp_dvd_g : p ∣ ((Int.gcd a p : ℕ) : ℤ) := by
      obtain ⟨u, hu⟩ := hunit
      refine ⟨(u⁻¹ : ℤˣ).val, ?_⟩
      calc ((Int.gcd a p : ℕ) : ℤ)
          = (((Int.gcd a p : ℕ) : ℤ) * c) * (u⁻¹ : ℤˣ).val := by
              rw [← hu, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        _ = p * (u⁻¹ : ℤˣ).val := by rw [← hc]
    exact hnd (hp_dvd_g.trans hdvd_a)

/-- Pentagonal-avoidance divisibility criterion (indexed by `pentagonal : ℤ → ℕ`): if $k - 1$ is
prime and $n - 1 - \mathrm{pentagonal}(z) \not\equiv 0 \pmod{k - 1}$ for every $z \in \mathbb{Z}$
with $\mathrm{pentagonal}(z) \le n - 1$, then $\tau_k(n) \equiv 0 \pmod{k - 1}$. -/
theorem tauGen_modEq_zero_mod_sub_one_of_forall_pentagonal {n : ℕ} (hn : 1 ≤ n) {k : ℤ}
    (hp : Prime (k - 1))
    (h : ∀ z : ℤ, pentagonal z ≤ n - 1 → ¬ ((n - 1 : ℤ) - pentagonal z ≡ 0 [ZMOD (k - 1)])) :
    tauGen k n ≡ 0 [ZMOD (k - 1)] := by
  rw [Int.modEq_zero_iff_dvd, ← sum_tauGen_sub_one_mul_eulerOmega hn k]
  refine Finset.dvd_sum fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  by_cases hir : i ∈ Set.range pentagonal
  · obtain ⟨z, rfl⟩ := hir
    have hle : pentagonal z ≤ n - 1 := by omega
    have hne : ¬ ((n - 1 : ℤ) - pentagonal z ≡ 0 [ZMOD (k - 1)]) := h z hle
    have hnd : ¬ (k - 1 ∣ ((n - 1 - pentagonal z : ℕ) : ℤ)) := by
      intro hd
      apply hne
      rw [Int.modEq_zero_iff_dvd]
      have hsub : ((n - 1 - pentagonal z : ℕ) : ℤ) = (n - 1 : ℤ) - pentagonal z := by omega
      rwa [← hsub]
    have hcop : IsCoprime ((n - 1 - pentagonal z : ℕ) : ℤ) (k - 1) :=
      isCoprime_of_prime_not_dvd hp hnd
    have hdvd_tau : k - 1 ∣ tauGen (k - 1) (n - pentagonal z) := by
      have hmod := tauGen_succ_modEq_zero_of_coprime (k - 1) hcop
      rw [Int.modEq_zero_iff_dvd] at hmod
      have hidx : n - 1 - pentagonal z + 1 = n - pentagonal z := by omega
      rwa [← hidx]
    exact dvd_mul_of_dvd_left hdvd_tau _
  · rw [eulerOmega_eq_zero hir, mul_zero]
    exact dvd_zero _

/-- Pentagonal-avoidance divisibility criterion in explicit $r(3r \mp 1)/2$ form: if $n \ge 1$,
$k - 1$ is prime, and neither $(n - 1) - r(3r - 1)/2$ nor $(n - 1) - r(3r + 1)/2$ is divisible
by $k - 1$ for any $r \in \mathbb{N}$ where the difference is non-negative, then
$\tau_k(n) \equiv 0 \pmod{k - 1}$. -/
theorem tauGen_modEq_zero_mod_sub_one_of_pentagonal_avoid {n : ℕ} (hn : 1 ≤ n) {k : ℤ}
    (hp : Prime (k - 1))
    (hminus : ∀ r : ℕ, r * (3 * r - 1) / 2 ≤ n - 1 →
      ¬ ((n - 1 : ℤ) - (r * (3 * r - 1) / 2 : ℕ) ≡ 0 [ZMOD (k - 1)]))
    (hplus : ∀ r : ℕ, r * (3 * r + 1) / 2 ≤ n - 1 →
      ¬ ((n - 1 : ℤ) - (r * (3 * r + 1) / 2 : ℕ) ≡ 0 [ZMOD (k - 1)])) :
    tauGen k n ≡ 0 [ZMOD (k - 1)] := by
  refine tauGen_modEq_zero_mod_sub_one_of_forall_pentagonal hn hp fun z hz ↦ ?_
  rcases le_or_gt 0 z with hz0 | hz0
  · lift z to ℕ using hz0
    rw [pentagonal_natCast_eq] at hz ⊢
    exact hminus z hz
  · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -z)
    have hzr : z = -(r : ℤ) := by omega
    rw [hzr, pentagonal_neg_natCast_eq] at hz ⊢
    exact hplus r hz

/-- Specialization of the pentagonal-avoidance criterion at $k = 24$ for Ramanujan's tau function
modulo $23$. -/
theorem ramanujanTau_modEq_zero_mod_twentyThree_of_pentagonal_avoid {n : ℕ} (hn : 1 ≤ n)
    (hminus : ∀ r : ℕ, r * (3 * r - 1) / 2 ≤ n - 1 →
      ¬ ((n - 1 : ℤ) - (r * (3 * r - 1) / 2 : ℕ) ≡ 0 [ZMOD 23]))
    (hplus : ∀ r : ℕ, r * (3 * r + 1) / 2 ≤ n - 1 →
      ¬ ((n - 1 : ℤ) - (r * (3 * r + 1) / 2 : ℕ) ≡ 0 [ZMOD 23])) :
    ModularForm.ramanujanTau n ≡ 0 [ZMOD 23] := by
  rw [← tauGen_twentyFour]
  have hp23 : Prime ((24 : ℤ) - 1) := by
    rw [show (24 : ℤ) - 1 = ((23 : ℕ) : ℤ) by norm_num, ← Nat.prime_iff_prime_int]
    decide
  exact tauGen_modEq_zero_mod_sub_one_of_pentagonal_avoid hn hp23 hminus hplus

/-- Concrete non-vacuity witness at $n = 5$ verifying all hypotheses of
`ramanujanTau_modEq_zero_mod_twentyThree_of_pentagonal_avoid` and concluding
$\tau(5) \equiv 0 \pmod{23}$. -/
theorem ramanujanTau_five_modEq_zero_mod_twentyThree_via_prop :
    ModularForm.ramanujanTau 5 ≡ 0 [ZMOD 23] := by
  refine ramanujanTau_modEq_zero_mod_twentyThree_of_pentagonal_avoid (by decide) ?_ ?_
  · intro r hr
    have hr3 : r < 3 := by
      by_contra hge
      have h3 : 3 ≤ r := Nat.le_of_not_lt hge
      have hsub : 8 ≤ 3 * r - 1 := by omega
      have h1 : 24 ≤ r * (3 * r - 1) := by nlinarith
      omega
    interval_cases r <;> decide
  · intro r hr
    have hr3 : r < 3 := by
      by_contra hge
      have h3 : 3 ≤ r := Nat.le_of_not_lt hge
      have h1 : 30 ≤ r * (3 * r + 1) := by nlinarith
      omega
    interval_cases r <;> decide

private lemma zmod23_not_sq_of_mem :
    ∀ m ∈ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℕ),
      ∀ x : ZMod 23, x ^ 2 ≠ (m : ZMod 23) := by
  decide

/-- Mordell's divisibility criterion modulo $23$: for every $n \in \mathbb{N}$ and every
$m \in \{5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22\}$,
$\tau(23n + m) \equiv 0 \pmod{23}$. -/
theorem ramanujanTau_twentyThree_mul_add_modEq_zero (n : ℕ) {m : ℕ}
    (hm : m ∈ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℕ)) :
    ModularForm.ramanujanTau (23 * n + m) ≡ 0 [ZMOD 23] := by
  have hm1 : 1 ≤ m := by
    fin_cases hm <;> decide
  set N : ℕ := 23 * n + m - 1
  have hN : 23 * n + m = N + 1 := by omega
  rw [hN, ← tauGen_twentyFour, tauGen_succ, show (24 : ℤ) = ((24 : ℕ) : ℤ) from rfl,
    tauGenUnitSeries_natCast, Int.modEq_zero_iff_dvd,
    show (23 : ℤ) = ((23 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast :
      ((((PowerSeries.pentagonalSeries ℤ) ^ 24).coeff N : ℤ) : ZMod 23) =
        ((PowerSeries.pentagonalSeries (ZMod 23)) ^ 24).coeff N := by
    rw [← PowerSeries.map_pentagonalSeries (Int.castRingHom (ZMod 23)), ← map_pow,
      PowerSeries.coeff_map]
    rfl
  rw [hcast]
  have hpow24 :
      (PowerSeries.pentagonalSeries (ZMod 23)) ^ 24 =
        PowerSeries.pentagonalSeries (ZMod 23) *
          PowerSeries.expand 23 (by decide) (PowerSeries.pentagonalSeries (ZMod 23)) := by
    rw [show (24 : ℕ) = 1 + 23 by rfl, pow_add, pow_one,
      PowerSeries.pentagonalSeries_pow_prime_zmod (by decide : Nat.Prime 23)]
  rw [hpow24, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  dsimp only
  by_cases hir : i ∈ Set.range pentagonal
  · obtain ⟨z, rfl⟩ := hir
    by_cases hdvd : 23 ∣ N - pentagonal z
    · exfalso
      obtain ⟨q, hq⟩ := hdvd
      have hNmod : (pentagonal z : ZMod 23) + 1 = (m : ZMod 23) := by
        have heq : pentagonal z + 1 + 23 * q = 23 * n + m := by omega
        have hc := congrArg (fun u : ℕ ↦ (u : ZMod 23)) heq
        push_cast at hc
        have h23z : (23 : ZMod 23) = 0 := rfl
        rw [h23z, zero_mul, add_zero, zero_mul, zero_add] at hc
        exact hc
      have hsq_int : (6 * z - 1) ^ 2 = 24 * (pentagonal z : ℤ) + 1 := by
        have hpz := two_mul_natCast_pentagonal z
        linear_combination -12 * hpz
      have hsq_mod : ((6 * (z : ZMod 23) - 1) ^ 2) = (m : ZMod 23) := by
        have hc := congrArg (fun u : ℤ ↦ (u : ZMod 23)) hsq_int
        push_cast at hc
        have h24 : (24 : ZMod 23) = 1 := rfl
        rw [hc, h24, one_mul, hNmod]
      exact zmod23_not_sq_of_mem m hm (6 * (z : ZMod 23) - 1) hsq_mod
    · rw [PowerSeries.coeff_expand_of_not_dvd 23 (by decide) _ hdvd, mul_zero]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero (ZMod 23) hir, zero_mul]

/-! ### 2. Subsection 2.2: $\tau_k(n)$ Modulo Divisors of $k$ -/

/-- Formal power-series derivative congruence: for any $f \in \mathbb{Z}\llbracket X \rrbracket$ and
$k, n \in \mathbb{N}$, $n \cdot [X^n](f^k) \equiv 0 \pmod k$. -/
theorem mul_coeff_pow_modEq_zero (f : ℤ⟦X⟧) (k n : ℕ) :
    (n : ℤ) * (f ^ k).coeff n ≡ 0 [ZMOD (k : ℤ)] := by
  rw [Int.modEq_zero_iff_dvd]
  rcases n with _ | m
  · simp
  · have hder :
        ((m + 1 : ℕ) : ℤ) * (f ^ k).coeff (m + 1) = (PowerSeries.derivative (f ^ k)).coeff m := by
      rw [PowerSeries.coeff_derivative]
      push_cast
      ring
    have hpow := PowerSeries.derivative_pow f k
    have hcoeff : (PowerSeries.derivative (f ^ k)).coeff m =
        (k : ℤ) * (f ^ (k - 1) * PowerSeries.derivative f).coeff m := by
      rw [hpow, mul_assoc]
      simp
    rw [hder, hcoeff]
    exact dvd_mul_right (k : ℤ) _

/-- Generalized divisibility congruence for $\tau_k$: for every $n \in \mathbb{N}$ and
$k \in \mathbb{Z}$, $n \tau_k(n + 1) \equiv 0 \pmod{|k|}$. -/
theorem mul_tauGen_succ_modEq_zero_all (n : ℕ) (k : ℤ) :
    (n : ℤ) * tauGen k (n + 1) ≡ 0 [ZMOD (k.natAbs : ℤ)] := by
  rw [Int.modEq_zero_iff_dvd, mul_tauGen_succ_eq_neg_mul_sum_sigma]
  exact dvd_mul_of_dvd_left (dvd_neg.mpr (Int.natAbs_dvd.mpr (dvd_refl k))) _

/-- Congruence modulo divisors of $k$: for every $m \in \mathbb{N}$, $k \in \mathbb{Z}$, divisor
$d \mid |k|$ with $d < |k|$, and $r \in \mathbb{N}$ coprime to $|k|/d$,
$\tau_k(|k| m + d r + 1) \equiv 0 \pmod{|k|/d}$. -/
theorem tauGen_mul_add_mul_add_one_modEq_zero (m : ℕ) {k : ℤ} {d : ℕ}
    (hd : d ∣ k.natAbs) (hdlt : d < k.natAbs) {r : ℕ} (hcop : Nat.Coprime r (k.natAbs / d)) :
    tauGen k (k.natAbs * m + d * r + 1) ≡ 0 [ZMOD ((k.natAbs / d : ℕ) : ℤ)] := by
  have hkpos : 0 < k.natAbs := (Nat.zero_le d).trans_lt hdlt
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hkpos
  set q : ℕ := k.natAbs / d
  have hmul : d * q = k.natAbs := Nat.mul_div_cancel' hd
  have hcongr := mul_tauGen_succ_modEq_zero_all (k.natAbs * m + d * r) k
  rw [Int.modEq_zero_iff_dvd] at hcongr ⊢
  have hidx : k.natAbs * m + d * r = d * (q * m + r) := by
    rw [← hmul]
    ring
  have hdvd_d : (d : ℤ) * (q : ℤ) ∣ (d : ℤ) * (((q * m + r : ℕ) : ℤ) *
      tauGen k (k.natAbs * m + d * r + 1)) := by
    have hleft : (d : ℤ) * (q : ℤ) = (k.natAbs : ℤ) := by exact_mod_cast hmul
    have hright : (d : ℤ) * ((q * m + r : ℕ) : ℤ) = ((k.natAbs * m + d * r : ℕ) : ℤ) := by
      exact_mod_cast hidx.symm
    rw [hleft, ← mul_assoc, hright]
    exact hcongr
  have hdvd_q : (q : ℤ) ∣ ((q * m + r : ℕ) : ℤ) * tauGen k (k.natAbs * m + d * r + 1) :=
    (mul_dvd_mul_iff_left (by exact_mod_cast hdpos.ne' : (d : ℤ) ≠ 0)).mp hdvd_d
  have hcop_int : IsCoprime ((q * m + r : ℕ) : ℤ) (q : ℤ) := by
    obtain ⟨a, b, hab⟩ := hcop.isCoprime
    refine ⟨a, b - a * m, ?_⟩
    push_cast
    linear_combination hab
  exact hcop_int.symm.dvd_of_dvd_mul_left hdvd_q

/-- Congruence modulo divisors of $k$ for integer shifts: for every $m \in \mathbb{N}$,
$k \in \mathbb{Z}$, divisor $d \mid |k|$ with $d < |k|$, and $r \in \mathbb{Z}$ coprime to
$|k|/d$ such that $|k| m + d r \ge 0$,
$\tau_k(|k| m + d r + 1) \equiv 0 \pmod{|k|/d}$. -/
theorem tauGen_mul_add_mul_add_one_modEq_zero_int (m : ℕ) {k : ℤ} {d : ℕ}
    (hd : d ∣ k.natAbs) (hdlt : d < k.natAbs) {r : ℤ}
    (hcop : IsCoprime r ((k.natAbs / d : ℕ) : ℤ))
    (hnonneg : 0 ≤ (k.natAbs : ℤ) * m + d * r) :
    tauGen k ((k.natAbs : ℤ) * m + d * r + 1).toNat ≡ 0 [ZMOD ((k.natAbs / d : ℕ) : ℤ)] := by
  have hkpos : 0 < k.natAbs := (Nat.zero_le d).trans_lt hdlt
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hkpos
  set q : ℕ := k.natAbs / d
  have hmul : d * q = k.natAbs := Nat.mul_div_cancel' hd
  have hmulZ : (d : ℤ) * (q : ℤ) = (k.natAbs : ℤ) := by exact_mod_cast hmul
  have hfactor : (k.natAbs : ℤ) * m + d * r = (d : ℤ) * ((q : ℤ) * m + r) := by
    rw [← hmulZ]
    ring
  have hqr_nonneg : 0 ≤ (q : ℤ) * m + r := by
    have hdZ : (0 : ℤ) < d := by exact_mod_cast hdpos
    nlinarith
  set r' : ℕ := ((q : ℤ) * m + r).toNat
  have hr' : (r' : ℤ) = (q : ℤ) * m + r := Int.toNat_of_nonneg hqr_nonneg
  have hcop_int : IsCoprime (r' : ℤ) (q : ℤ) := by
    rw [hr']
    obtain ⟨a, b, hab⟩ := hcop
    refine ⟨a, b - a * m, ?_⟩
    linear_combination hab
  have hcop' : Nat.Coprime r' q := by
    simpa using (Int.isCoprime_iff_nat_coprime (a := r') (b := q)).mp hcop_int
  have hidx : ((k.natAbs : ℤ) * m + d * r + 1).toNat = k.natAbs * 0 + d * r' + 1 := by
    apply Nat.cast_injective (R := ℤ)
    rw [Int.toNat_of_nonneg (by omega), hfactor, ← hr']
    simp
  rw [hidx]
  exact tauGen_mul_add_mul_add_one_modEq_zero 0 hd hdlt hcop'

/-- Congruences for Ramanujan's tau function modulo $24$: for every $m \in \mathbb{N}$ and every
$r \in \{1, 5, 7, 11, 13, 17, 19, 23\}$, $\tau(24m + r + 1) \equiv 0 \pmod{24}$. -/
theorem ramanujanTau_twentyFour_mul_add_one_mod_twentyFour (m : ℕ) {r : ℕ}
    (hr : r ∈ ({1, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ)) :
    ModularForm.ramanujanTau (24 * m + r + 1) ≡ 0 [ZMOD 24] := by
  rw [← tauGen_twentyFour]
  have h := tauGen_mul_add_mul_add_one_modEq_zero m (k := 24) (d := 1) (by decide) (by decide)
    (r := r) (by fin_cases hr <;> decide)
  simpa using h

/-! ### 3. Direct Proof of $\tau(8k + 7) \equiv 0 \pmod 8$ and Prop. 2.5 Item (3) -/

private lemma map_eight_zmod8 : ((8 : ℤ⟦X⟧).map (Int.castRingHom (ZMod 8))) = 0 := by
  rw [show (8 : ℤ⟦X⟧) = PowerSeries.C 8 by rfl, PowerSeries.map_C,
    show Int.castRingHom (ZMod 8) 8 = 0 by decide, map_zero]

private lemma pow_eight_zmod8_eq_expand_two_pow_four (f : ℤ⟦X⟧) :
    (f.map (Int.castRingHom (ZMod 8))) ^ 8 =
      PowerSeries.expand 2 (by decide) ((f.map (Int.castRingHom (ZMod 8))) ^ 4) := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set φ₂ := Int.castRingHom (ZMod 2)
  set φ₈ := Int.castRingHom (ZMod 8)
  set g : ℤ⟦X⟧ := PowerSeries.expand 2 (by decide) f
  have hpow2 : (f.map φ₂) ^ 2 = PowerSeries.expand 2 (by decide) (f.map φ₂) := by
    simpa [ZMod.card 2] using
      (FiniteField.PowerSeries.expand_card (K := ZMod 2) (f.map φ₂)).symm
  have hdiff_mod2 : (f ^ 2 - g).map φ₂ = 0 := by
    rw [map_sub, map_pow, PowerSeries.map_expand, hpow2, sub_self]
  set h₁ : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ (f ^ 2 - g).coeff n / 2
  have hf2 : f ^ 2 = g + 2 * h₁ := by
    have hdiff : f ^ 2 - g = 2 * h₁ := by
      ext n
      have h0 : ((f ^ 2 - g).coeff n : ZMod 2) = 0 := by
        have hc := congrArg (PowerSeries.coeff n) hdiff_mod2
        rw [PowerSeries.coeff_map, map_zero] at hc
        exact hc
      have hdvd : (2 : ℤ) ∣ (f ^ 2 - g).coeff n :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
      rw [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_mk]
      exact (Int.mul_ediv_cancel' hdvd).symm
    linear_combination hdiff
  set h₂ : ℤ⟦X⟧ := g * h₁ + h₁ ^ 2
  have hf4 : f ^ 4 = g ^ 2 + 4 * h₂ := by
    calc f ^ 4 = (f ^ 2) ^ 2 := by ring
      _ = (g + 2 * h₁) ^ 2 := by rw [hf2]
      _ = g ^ 2 + 4 * h₂ := by
        dsimp [h₂]
        ring
  have hf8 : f ^ 8 = g ^ 4 + 8 * (g ^ 2 * h₂ + 2 * h₂ ^ 2) := by
    calc f ^ 8 = (f ^ 4) ^ 2 := by ring
      _ = (g ^ 2 + 4 * h₂) ^ 2 := by rw [hf4]
      _ = g ^ 4 + 8 * (g ^ 2 * h₂ + 2 * h₂ ^ 2) := by ring
  have hmap8 := congrArg (PowerSeries.map φ₈) hf8
  have hzero8 : ((8 : ℤ⟦X⟧) * (g ^ 2 * h₂ + 2 * h₂ ^ 2)).map φ₈ = 0 := by
    rw [map_mul, map_eight_zmod8, zero_mul]
  rw [map_pow, map_add, map_pow, hzero8, add_zero, PowerSeries.map_expand] at hmap8
  rw [hmap8, ← map_pow]

private lemma map_jacobiCubeSeries_zmod8 :
    (PowerSeries.jacobiCubeSeries ℤ).map (Int.castRingHom (ZMod 8)) =
      PowerSeries.jacobiCubeSeries (ZMod 8) := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_jacobiCubeSeries,
    PowerSeries.coeff_jacobiCubeSeries]
  dsimp only
  split_ifs <;>
    simp only [Int.coe_castRingHom, map_mul, map_pow, map_neg, map_one, map_add, map_ofNat,
      Int.cast_natCast, Int.cast_zero]

private lemma map_ramanujanPsi_zmod8 :
    (PowerSeries.ramanujanPsi ℤ).map (Int.castRingHom (ZMod 8)) =
      PowerSeries.ramanujanPsi (ZMod 8) := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_ramanujanPsi, PowerSeries.coeff_ramanujanPsi]
  dsimp only
  split_ifs <;> simp

private lemma jacobiCubeSeries_pow_four_zmod8 :
    (PowerSeries.jacobiCubeSeries (ZMod 8)) ^ 4 = (PowerSeries.ramanujanPsi (ZMod 8)) ^ 4 := by
  set φ₈ := Int.castRingHom (ZMod 8)
  have hdvd4 : ∀ n : ℕ,
      (4 : ℤ) ∣ (PowerSeries.jacobiCubeSeries ℤ - PowerSeries.ramanujanPsi ℤ).coeff n := by
    intro n
    rw [map_sub, PowerSeries.coeff_jacobiCubeSeries, PowerSeries.coeff_ramanujanPsi]
    dsimp only
    split_ifs with h
    · set m : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2
      rcases Nat.even_or_odd' m with ⟨j, hm | hm⟩ <;> rw [hm]
      · refine ⟨(j : ℤ), ?_⟩
        rw [pow_mul, neg_one_sq, one_pow, one_mul]
        push_cast
        ring
      · refine ⟨-((j : ℤ) + 1), ?_⟩
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
        push_cast
        ring
    · rw [sub_self]
      exact dvd_zero 4
  set g : ℤ⟦X⟧ := PowerSeries.mk fun n ↦
    (PowerSeries.jacobiCubeSeries ℤ - PowerSeries.ramanujanPsi ℤ).coeff n / 4
  have hj : PowerSeries.jacobiCubeSeries ℤ = PowerSeries.ramanujanPsi ℤ + 4 * g := by
    have hsub : PowerSeries.jacobiCubeSeries ℤ - PowerSeries.ramanujanPsi ℤ = 4 * g := by
      ext n
      rw [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_mk]
      exact (Int.mul_ediv_cancel' (hdvd4 n)).symm
    linear_combination hsub
  set A : ℤ⟦X⟧ := PowerSeries.ramanujanPsi ℤ
  have hj4 : (PowerSeries.jacobiCubeSeries ℤ) ^ 4 =
      A ^ 4 + 8 * (2 * A ^ 3 * g + 12 * A ^ 2 * g ^ 2 + 32 * A * g ^ 3 + 32 * g ^ 4) := by
    rw [hj]
    ring
  have hmap4 := congrArg (PowerSeries.map φ₈) hj4
  have hzero8 :
      ((8 : ℤ⟦X⟧) * (2 * A ^ 3 * g + 12 * A ^ 2 * g ^ 2 + 32 * A * g ^ 3 + 32 * g ^ 4)).map φ₈ =
        0 := by
    rw [map_mul, map_eight_zmod8, zero_mul]
  rw [map_pow, map_add, map_pow, hzero8, add_zero, map_jacobiCubeSeries_zmod8,
    map_ramanujanPsi_zmod8] at hmap4
  exact hmap4

private lemma two_mul_triangular_eq (m : ℕ) : 2 * triangular m = m * (m + 1) := by
  rw [triangular_def]
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))

private lemma le_triangular_self (m : ℕ) : m ≤ triangular m := by
  have h := two_mul_triangular_eq m
  rcases m with _ | m
  · simp [triangular_def]
  · nlinarith

private lemma sqrt_tri_eq_self (m : ℕ) :
    (Nat.sqrt (8 * triangular m + 1) - 1) / 2 = m := by
  rw [show 8 * triangular m + 1 = (2 * m + 1) * (2 * m + 1) by
    have := two_mul_triangular_eq m; linarith, Nat.sqrt_eq]
  omega

private lemma eight_mul_tri_add_one (m : ℕ) : 8 * triangular m + 1 = (2 * m + 1) ^ 2 := by
  have h := two_mul_triangular_eq m
  linarith

private lemma two_sq_add_two_sq_cd (c d : ℕ) (hcd : c ≤ d) :
    (2 * c + 1) ^ 2 + (2 * d + 1) ^ 2 = 2 * ((c + d + 1) ^ 2 + (d - c) ^ 2) := by
  zify [hcd]
  ring

private lemma sq_sub_add_sq_add (u v : ℕ) (hvu : v ≤ u) :
    (u - v) ^ 2 + (u + v) ^ 2 = 2 * (u ^ 2 + v ^ 2) := by
  zify [hvu]
  ring

private lemma odd_sq_mod_eight (m : ℕ) : (2 * m + 1) ^ 2 % 8 = 1 := by
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · have : (2 * (2 * j) + 1) ^ 2 = 8 * (2 * j ^ 2 + j) + 1 := by ring
    omega
  · have : (2 * (2 * j + 1) + 1) ^ 2 = 8 * (2 * j ^ 2 + 3 * j + 1) + 1 := by ring
    omega

private lemma no_fixed_point_mod_eight (k a w : ℕ) :
    (2 * a + 1) ^ 2 + 2 * w ^ 2 ≠ 8 * k + 7 := by
  intro h
  have hoddsq := odd_sq_mod_eight a
  have hw_mod : w ^ 2 % 4 = 3 := by omega
  set q := w / 4
  set r := w % 4
  have hw_div : w = 4 * q + r := (Nat.div_add_mod w 4).symm
  have hr : r < 4 := Nat.mod_lt w (by decide)
  interval_cases r
  · have : w ^ 2 = 4 * (4 * q ^ 2) := by rw [hw_div]; ring
    omega
  · have : w ^ 2 = 4 * (4 * q ^ 2 + 2 * q) + 1 := by rw [hw_div]; ring
    omega
  · have : w ^ 2 = 4 * (4 * q ^ 2 + 4 * q + 1) := by rw [hw_div]; ring
    omega
  · have : w ^ 2 = 4 * (4 * q ^ 2 + 6 * q + 2) + 1 := by rw [hw_div]; ring
    omega

private lemma even_card_of_fixed_point_free_invol {α : Type*} (s : Finset α)
    (f : α → α) (hmem : ∀ x ∈ s, f x ∈ s) (hinvol : ∀ x ∈ s, f (f x) = x)
    (hne : ∀ x ∈ s, f x ≠ x) : Even s.card := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨0, rfl⟩
    · have hsne : s.Nonempty := Finset.card_pos.mp (hn ▸ Nat.pos_of_ne_zero hn0)
      obtain ⟨x, hx⟩ := hsne
      set y := f x
      have hy : y ∈ s := hmem x hx
      have hxy : x ≠ y := (hne x hx).symm
      set s' := (s.erase x).erase y
      have hcard_s' : s'.card + 2 = s.card := by
        have hy' : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
        rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx]
        have h2 : 2 ≤ s.card := by
          have hsub : ({x, y} : Finset α) ⊆ s := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          exact (Finset.card_pair hxy) ▸ Finset.card_le_card hsub
        omega
      have hs'_even : Even s'.card := by
        refine ih s'.card (by omega) s' ?_ ?_ ?_ rfl
        · intro z hz
          have hz1 : z ≠ y ∧ z ∈ s.erase x := Finset.mem_erase.mp hz
          have hz2 : z ≠ x ∧ z ∈ s := Finset.mem_erase.mp hz1.2
          have hsz : f z ∈ s := hmem z hz2.2
          have hsz_x : f z ≠ x := fun h ↦ hz1.1 (by
            have := congrArg f h
            rwa [hinvol z hz2.2] at this)
          have hsz_y : f z ≠ y := fun h ↦ hz2.1 (by
            have := congrArg f h
            rw [hinvol z hz2.2] at this
            simpa [y, hinvol x hx] using this)
          exact Finset.mem_erase.mpr ⟨hsz_y, Finset.mem_erase.mpr ⟨hsz_x, hsz⟩⟩
        · intro z hz
          exact hinvol z (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
        · intro z hz
          exact hne z (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
      obtain ⟨r, hr⟩ := hs'_even
      refine ⟨r + 1, ?_⟩
      omega

private lemma finset_sum_modEq {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (m : ℤ)
    (h : ∀ x ∈ s, f x ≡ g x [ZMOD m]) : ∑ x ∈ s, f x ≡ ∑ x ∈ s, g x [ZMOD m] := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

private lemma sum_odd_pair_eq_two_mul (ψ : ℤ⟦X⟧) (t : ℕ) :
    ∑ k ∈ Finset.range (2 * t + 1).succ, ψ.coeff k * ψ.coeff (2 * t + 1 - k) =
      2 * ∑ i ∈ Finset.range (t + 1), ψ.coeff i * ψ.coeff (2 * t + 1 - i) := by
  have htail :
      ∑ k ∈ Finset.range (t + 1), ψ.coeff (t + 1 + k) * ψ.coeff (2 * t + 1 - (t + 1 + k)) =
        ∑ i ∈ Finset.range (t + 1), ψ.coeff i * ψ.coeff (2 * t + 1 - i) := by
    refine Finset.sum_bij (fun k _ ↦ t - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_range] at hk₁ hk₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨t - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_range] at hk
      have h1 : t + 1 + k = 2 * t + 1 - (t - k) := by omega
      have h2 : 2 * t + 1 - (t + 1 + k) = t - k := by omega
      rw [h2, h1, mul_comm]
  rw [show (2 * t + 1).succ = (t + 1) + (t + 1) by omega, Finset.sum_range_add, htail, ← two_mul]

private lemma coeff_psi_sq_even_of_odd_and_non_tri :
    (∀ u : ℕ, Odd u → (2 : ℤ) ∣ ((PowerSeries.ramanujanPsi ℤ ^ 2).coeff u)) ∧
    (∀ j : ℕ, ¬ (∃ a : ℕ, triangular a = j) →
      (2 : ℤ) ∣ ((PowerSeries.ramanujanPsi ℤ ^ 2).coeff (2 * j))) := by
  set ψ : ℤ⟦X⟧ := PowerSeries.ramanujanPsi ℤ
  have hodd : ∀ u : ℕ, Odd u → (2 : ℤ) ∣ (ψ ^ 2).coeff u := by
    intro u hu
    rcases hu with ⟨t, rfl⟩
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only
    rw [sum_odd_pair_eq_two_mul]
    exact dvd_mul_right 2 _
  refine ⟨hodd, fun j hj ↦ ?_⟩
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only
  rw [show (2 * j).succ = (j + 1) + j by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have hψj : ψ.coeff j = 0 := by
    refine PowerSeries.coeff_ramanujanPsi_eq_zero ℤ fun k hk ↦ hj ⟨k, ?_⟩
    simpa [triangular_def] using hk
  have hflip : ∑ x ∈ Finset.range j, ψ.coeff (j + 1 + x) * ψ.coeff (2 * j - (j + 1 + x)) =
      ∑ x ∈ Finset.range j, ψ.coeff x * ψ.coeff (2 * j - x) := by
    refine Finset.sum_bij (fun x _ ↦ j - 1 - x) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_range] at hx ⊢; omega
    · intro x₁ hx₁ x₂ hx₂ h; rw [Finset.mem_range] at hx₁ hx₂; omega
    · intro x hx; rw [Finset.mem_range] at hx
      exact ⟨j - 1 - x, Finset.mem_range.mpr (by omega), by omega⟩
    · intro x hx
      rw [Finset.mem_range] at hx
      have h1 : j + 1 + x = 2 * j - (j - 1 - x) := by omega
      have h2 : 2 * j - (j + 1 + x) = j - 1 - x := by omega
      rw [h2, h1, mul_comm]
  rw [hψj, zero_mul, add_zero, hflip, ← two_mul]
  exact dvd_mul_right 2 _

private lemma ramanujanPsi_coeff_eq_ite_tri (u : ℕ) :
    (PowerSeries.ramanujanPsi ℤ).coeff u =
      if triangular ((Nat.sqrt (8 * u + 1) - 1) / 2) = u then 1 else 0 := by
  rw [PowerSeries.coeff_ramanujanPsi]
  simp only [triangular_def]

private lemma ramanujanPsi_sq_coeff_odd_eq_two_mul_card {u : ℕ} (hu : Odd u) :
    ((PowerSeries.ramanujanPsi ℤ ^ 2).coeff u) =
      2 * (((Finset.range (u + 1) ×ˢ Finset.range (u + 1)).filter fun p ↦
        p.1 < p.2 ∧ triangular p.1 + triangular p.2 = u).card : ℤ) := by
  set ψ : ℤ⟦X⟧ := PowerSeries.ramanujanPsi ℤ
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only
  rcases hu with ⟨t, rfl⟩
  rw [sum_odd_pair_eq_two_mul]
  congr 1
  let Ppred : ℕ → Prop := fun i ↦
    triangular ((Nat.sqrt (8 * i + 1) - 1) / 2) = i ∧
      triangular ((Nat.sqrt (8 * (2 * t + 1 - i) + 1) - 1) / 2) = 2 * t + 1 - i
  have hsum1 :
      ∑ i ∈ Finset.range (t + 1), ψ.coeff i * ψ.coeff (2 * t + 1 - i) =
        ∑ i ∈ (Finset.range (t + 1)).filter Ppred, (1 : ℤ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ramanujanPsi_coeff_eq_ite_tri, ramanujanPsi_coeff_eq_ite_tri]
    split_ifs <;> simp_all
  have hpair_eq :
      ∑ i ∈ (Finset.range (t + 1)).filter Ppred, (1 : ℤ) =
        ∑ p ∈ (Finset.range (2 * t + 1 + 1) ×ˢ Finset.range (2 * t + 1 + 1)).filter (fun p ↦
          p.1 < p.2 ∧ triangular p.1 + triangular p.2 = 2 * t + 1), (1 : ℤ) := by
    refine Finset.sum_bij
      (fun i _ ↦ ((Nat.sqrt (8 * i + 1) - 1) / 2,
        (Nat.sqrt (8 * (2 * t + 1 - i) + 1) - 1) / 2))
      ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product, Ppred] at hi ⊢
      rcases hi with ⟨hi_lt, hc, hd⟩
      set c := (Nat.sqrt (8 * i + 1) - 1) / 2
      set d := (Nat.sqrt (8 * (2 * t + 1 - i) + 1) - 1) / 2
      have hcd_tri : triangular c < triangular d := by omega
      have hcd : c < d := by
        by_contra hle
        have hle' : d ≤ c := Nat.le_of_not_lt hle
        have h1 := two_mul_triangular_eq c
        have h2 := two_mul_triangular_eq d
        have hmul_le : d * (d + 1) ≤ c * (c + 1) := Nat.mul_le_mul hle' (by omega)
        omega
      have hcl : c ≤ 2 * t + 1 := (le_triangular_self c).trans (by omega)
      have hdl : d ≤ 2 * t + 1 := (le_triangular_self d).trans (by omega)
      exact ⟨⟨by omega, by omega⟩, hcd, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_range, Ppred] at hi₁ hi₂
      have hfst := congrArg Prod.fst heq
      dsimp only at hfst
      calc i₁ = triangular ((Nat.sqrt (8 * i₁ + 1) - 1) / 2) := hi₁.2.1.symm
        _ = triangular ((Nat.sqrt (8 * i₂ + 1) - 1) / 2) := by rw [hfst]
        _ = i₂ := hi₂.2.1
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rcases hp with ⟨⟨_, _⟩, hlt, hsum⟩
      have htri_lt : triangular p.1 < triangular p.2 := by
        have h1 := two_mul_triangular_eq p.1
        have h2 := two_mul_triangular_eq p.2
        nlinarith
      refine ⟨triangular p.1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range, Ppred]
        refine ⟨by omega, ?_, ?_⟩
        · rw [sqrt_tri_eq_self p.1]
        · rw [show 2 * t + 1 - triangular p.1 = triangular p.2 by omega, sqrt_tri_eq_self]
      · ext <;> dsimp only
        · exact sqrt_tri_eq_self p.1
        · rw [show 2 * t + 1 - triangular p.1 = triangular p.2 by omega, sqrt_tri_eq_self]
  rw [hsum1, hpair_eq, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma ramanujanPsi_sq_coeff_even_mod_two (a : ℕ) :
    ((PowerSeries.ramanujanPsi ℤ ^ 2).coeff (2 * triangular a)) ≡ 1 [ZMOD 2] := by
  set ψ : ℤ⟦X⟧ := PowerSeries.ramanujanPsi ℤ
  set u := triangular a
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only
  rw [show (2 * u).succ = (u + 1) + u by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have hflip : ∑ x ∈ Finset.range u, ψ.coeff (u + 1 + x) * ψ.coeff (2 * u - (u + 1 + x)) =
      ∑ x ∈ Finset.range u, ψ.coeff x * ψ.coeff (2 * u - x) := by
    refine Finset.sum_bij (fun x _ ↦ u - 1 - x) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_range] at hx ⊢; omega
    · intro x₁ hx₁ x₂ hx₂ h; rw [Finset.mem_range] at hx₁ hx₂; omega
    · intro x hx; rw [Finset.mem_range] at hx
      exact ⟨u - 1 - x, Finset.mem_range.mpr (by omega), by omega⟩
    · intro x hx
      rw [Finset.mem_range] at hx
      have h1 : u + 1 + x = 2 * u - (u - 1 - x) := by omega
      have h2 : 2 * u - (u + 1 + x) = u - 1 - x := by omega
      rw [h2, h1, mul_comm]
  have hmid : ψ.coeff u * ψ.coeff (2 * u - u) = 1 := by
    have hψu : ψ.coeff u = 1 := by
      have h0 := PowerSeries.coeff_ramanujanPsi_tri ℤ a
      change (PowerSeries.ramanujanPsi ℤ).coeff (a * (a + 1) / 2) = 1 at h0
      rwa [← triangular_def] at h0
    rw [show 2 * u - u = u by omega, hψu, one_mul]
  rw [hflip, add_right_comm, ← two_mul, hmid, Int.modEq_iff_dvd]
  refine ⟨-(∑ x ∈ Finset.range u, ψ.coeff x * ψ.coeff (2 * u - x)), by ring⟩

private lemma invol_step_tri (k a c d : ℕ) (hcd : c < d)
    (heq : 2 * triangular a + triangular c + triangular d = 4 * k + 3) :
    let u := c + d + 1
    let v := d - c
    let x := 2 * a + 1
    let yo := if u % 2 = 1 then u else v
    let ye := if u % 2 = 1 then v else u
    let a' := (yo - 1) / 2
    let u' := max x ye
    let v' := min x ye
    let c' := (u' - v' - 1) / 2
    let d' := (u' + v' - 1) / 2
    c' < d' ∧ 2 * triangular a' + triangular c' + triangular d' = 4 * k + 3 ∧
      2 * a' + 1 = yo ∧ ye % 2 = 0 ∧ 2 ≤ ye ∧ c' + d' + 1 = u' ∧ d' - c' = v' := by
  intro u v x yo ye a' u' v' c' d'
  have huv_sum : u + v = 2 * d + 1 := by omega
  have huv_sub : u - v = 2 * c + 1 := by omega
  have hyo_odd : yo % 2 = 1 := by dsimp [yo]; split_ifs with h <;> omega
  have hye_even : ye % 2 = 0 := by dsimp [ye]; split_ifs with h <;> omega
  have hye2 : 2 ≤ ye := by dsimp [ye]; split_ifs with h <;> omega
  have ha' : 2 * a' + 1 = yo := by omega
  have huv'_lt : v' < u' := lt_of_le_of_ne min_le_max (by
    dsimp [u', v']; rcases le_or_gt x ye with h | h <;> simp [h] <;> omega)
  have huv'_sum_odd : (u' + v') % 2 = 1 := by
    dsimp [u', v']; rcases le_or_gt x ye with h | h <;> simp [h] <;> omega
  have hc'_eq : 2 * c' + 1 = u' - v' := by omega
  have hd'_eq : 2 * d' + 1 = u' + v' := by omega
  have hcd' : c' < d' := by omega
  have hcd'_sum : c' + d' + 1 = u' := by omega
  have hcd'_sub : d' - c' = v' := by omega
  have hsq_yo_ye : yo ^ 2 + ye ^ 2 = u ^ 2 + v ^ 2 := by
    dsimp [yo, ye]; split_ifs <;> ring
  have hsq_uv' : u' ^ 2 + v' ^ 2 = x ^ 2 + ye ^ 2 := by
    dsimp [u', v']
    rcases le_or_gt x ye with h | h
    · simp [h]; ring
    · simp [h.le]
  have hsq_cd' : (2 * c' + 1) ^ 2 + (2 * d' + 1) ^ 2 = 2 * (u' ^ 2 + v' ^ 2) := by
    rw [hc'_eq, hd'_eq]
    exact sq_sub_add_sq_add u' v' (le_of_lt huv'_lt)
  have hsq_cd : (2 * c + 1) ^ 2 + (2 * d + 1) ^ 2 = 2 * (u ^ 2 + v ^ 2) :=
    two_sq_add_two_sq_cd c d (le_of_lt hcd)
  have h8 : 2 * x ^ 2 + ((2 * c + 1) ^ 2 + (2 * d + 1) ^ 2) = 32 * k + 28 := by
    have ha := eight_mul_tri_add_one a
    have hc := eight_mul_tri_add_one c
    have hd := eight_mul_tri_add_one d
    change 2 * (2 * a + 1) ^ 2 + ((2 * c + 1) ^ 2 + (2 * d + 1) ^ 2) = 32 * k + 28
    omega
  have h8' : 2 * (2 * a' + 1) ^ 2 + (2 * c' + 1) ^ 2 + (2 * d' + 1) ^ 2 = 32 * k + 28 := by
    calc 2 * (2 * a' + 1) ^ 2 + (2 * c' + 1) ^ 2 + (2 * d' + 1) ^ 2
        = 2 * (2 * a' + 1) ^ 2 + ((2 * c' + 1) ^ 2 + (2 * d' + 1) ^ 2) := by ring
      _ = 2 * yo ^ 2 + 2 * (u' ^ 2 + v' ^ 2) := by rw [ha', hsq_cd']
      _ = 2 * (yo ^ 2 + ye ^ 2 + x ^ 2) := by rw [hsq_uv']; ring
      _ = 2 * x ^ 2 + 2 * (u ^ 2 + v ^ 2) := by rw [hsq_yo_ye]; ring
      _ = 2 * x ^ 2 + ((2 * c + 1) ^ 2 + (2 * d + 1) ^ 2) := by rw [← hsq_cd]
      _ = 32 * k + 28 := h8
  have heq' : 2 * triangular a' + triangular c' + triangular d' = 4 * k + 3 := by
    have ha := eight_mul_tri_add_one a'
    have hc := eight_mul_tri_add_one c'
    have hd := eight_mul_tri_add_one d'
    omega
  exact ⟨hcd', heq', ha', hye_even, hye2, hcd'_sum, hcd'_sub⟩

private lemma ramanujanPsi_pow_four_coeff_four_mul_add_three_mod_eight (k : ℕ) :
    ((PowerSeries.ramanujanPsi ℤ ^ 4).coeff (4 * k + 3)) ≡ 0 [ZMOD 8] := by
  classical
  set S : ℤ⟦X⟧ := PowerSeries.ramanujanPsi ℤ ^ 2
  set N : ℕ := 4 * k + 3
  have hS4 : (PowerSeries.ramanujanPsi ℤ ^ 4).coeff N = (S ^ 2).coeff N := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
  rw [hS4, sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only
  have hsplit_par :
      ∑ i ∈ Finset.range (N + 1), S.coeff i * S.coeff (N - i) =
        2 * ∑ j ∈ Finset.range (2 * k + 2), S.coeff (2 * j) * S.coeff (N - 2 * j) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) Even]
    have heven_bij :
        ∑ i ∈ (Finset.range (N + 1)).filter Even, S.coeff i * S.coeff (N - i) =
          ∑ j ∈ Finset.range (2 * k + 2), S.coeff (2 * j) * S.coeff (N - 2 * j) := by
      refine Finset.sum_bij (fun i _ ↦ i / 2) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_filter] at hi₁ hi₂
        obtain ⟨r₁, rfl⟩ := hi₁.2; obtain ⟨r₂, rfl⟩ := hi₂.2; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j, by ring⟩⟩,
          by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi
        obtain ⟨r, rfl⟩ := hi.2
        rw [show r + r = 2 * r by ring, Nat.mul_div_cancel_left r (by decide)]
    have hodd_bij :
        ∑ i ∈ (Finset.range (N + 1)).filter (fun i ↦ ¬ Even i), S.coeff i * S.coeff (N - i) =
          ∑ i ∈ (Finset.range (N + 1)).filter Even, S.coeff i * S.coeff (N - i) := by
      refine Finset.sum_bij (fun i _ ↦ N - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        have hnot : i % 2 = 1 := by by_contra h0; exact hi.2 ⟨i / 2, by omega⟩
        exact ⟨by omega, ⟨(N - i) / 2, by omega⟩⟩
      · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂; omega
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi
        obtain ⟨r, hr⟩ := hi.2
        refine ⟨N - i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
        rintro ⟨s, hs⟩; omega
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi
        rw [show N - (N - i) = i by omega, mul_comm]
    rw [hodd_bij, ← two_mul, heven_bij]
  rw [hsplit_par, Int.modEq_zero_iff_dvd]
  suffices hd4 : (4 : ℤ) ∣ ∑ j ∈ Finset.range (2 * k + 2), S.coeff (2 * j) * S.coeff (N - 2 * j) by
    obtain ⟨q, hq⟩ := hd4
    exact ⟨q, by rw [hq]; ring⟩
  let P : ℕ → Finset (ℕ × ℕ) := fun a ↦
    (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun p ↦
      p.1 < p.2 ∧ triangular p.1 + triangular p.2 = N - 2 * triangular a
  let T : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      fun t ↦ t.2.1 < t.2.2 ∧ 2 * triangular t.1 + triangular t.2.1 + triangular t.2.2 = N
  have hT_card : (T.card : ℤ) = ∑ a ∈ triangularLeFinset (2 * k + 1), ((P a).card : ℤ) := by
    norm_cast
    rw [← Finset.card_sigma]
    symm
    refine Finset.card_bij (fun x _ ↦ (x.1, x.2)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma, mem_triangularLeFinset] at hx
      rcases hx with ⟨ha_le, hxP⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxP
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      have haN : x.1 < N + 1 := Nat.lt_succ_of_le ((le_triangular_self x.1).trans (by omega))
      exact ⟨⟨haN, hxP.1.1, hxP.1.2⟩, hxP.2.1, by omega⟩
    · intro x₁ _ x₂ _ h
      cases x₁; cases x₂; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    · intro t ht
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      have htri_a : triangular t.1 ≤ 2 * k + 1 := by omega
      refine ⟨⟨t.1, t.2⟩, Finset.mem_sigma.mpr ⟨mem_triangularLeFinset.mpr htri_a, ?_⟩, rfl⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨ht.1.2.1, ht.1.2.2⟩, ht.2.1, by omega⟩
  have hsum_mod4 :
      (∑ j ∈ Finset.range (2 * k + 2), S.coeff (2 * j) * S.coeff (N - 2 * j)) ≡
        (2 : ℤ) * (T.card : ℤ) [ZMOD 4] := by
    have hstep : ∀ j ∈ Finset.range (2 * k + 2),
        S.coeff (2 * j) * S.coeff (N - 2 * j) ≡
          (if ∃ a : ℕ, triangular a = j then S.coeff (N - 2 * j) else 0) [ZMOD 4] := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hNodd : Odd (N - 2 * j) := ⟨2 * k + 1 - j, by omega⟩
      obtain ⟨c, hc⟩ := coeff_psi_sq_even_of_odd_and_non_tri.1 (N - 2 * j) hNodd
      split_ifs with hex
      · obtain ⟨a, rfl⟩ := hex
        have hmod2 := ramanujanPsi_sq_coeff_even_mod_two a
        rw [Int.modEq_iff_dvd] at hmod2 ⊢
        obtain ⟨b, hb⟩ := hmod2
        refine ⟨b * c, ?_⟩
        have hb' : 1 - S.coeff (2 * triangular a) = 2 * b := hb
        calc S.coeff (N - 2 * triangular a) -
                S.coeff (2 * triangular a) * S.coeff (N - 2 * triangular a)
            = (1 - S.coeff (2 * triangular a)) * S.coeff (N - 2 * triangular a) := by ring
          _ = (2 * b) * (2 * c) := by rw [hb', hc]
          _ = 4 * (b * c) := by ring
      · obtain ⟨b, hb⟩ := coeff_psi_sq_even_of_odd_and_non_tri.2 j hex
        rw [hb, hc, Int.modEq_iff_dvd]
        exact ⟨-(b * c), by ring⟩
    have hsum_mod := finset_sum_modEq (Finset.range (2 * k + 2))
      (fun j ↦ S.coeff (2 * j) * S.coeff (N - 2 * j))
      (fun j ↦ if ∃ a : ℕ, triangular a = j then S.coeff (N - 2 * j) else 0) 4 hstep
    have htri_sum_eq :
        (∑ j ∈ Finset.range (2 * k + 2),
          (if ∃ a : ℕ, triangular a = j then S.coeff (N - 2 * j) else 0)) =
          2 * (T.card : ℤ) := by
      rw [hT_card, Finset.mul_sum, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun a _ ↦ triangular a) ?_ ?_ ?_ ?_
      · intro a ha; rw [mem_triangularLeFinset] at ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨a, rfl⟩⟩
      · intro a₁ _ a₂ _ h; exact triangular_injective h
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
        obtain ⟨hj_lt, ⟨a, rfl⟩⟩ := hj
        exact ⟨a, mem_triangularLeFinset.mpr (by omega), rfl⟩
      · intro a ha
        rw [mem_triangularLeFinset] at ha
        have hodd : Odd (N - 2 * triangular a) := ⟨2 * k + 1 - triangular a, by omega⟩
        rw [ramanujanPsi_sq_coeff_odd_eq_two_mul_card hodd]
        have hPeq : P a = (Finset.range (N - 2 * triangular a + 1) ×ˢ
            Finset.range (N - 2 * triangular a + 1)).filter (fun p ↦
              p.1 < p.2 ∧ triangular p.1 + triangular p.2 = N - 2 * triangular a) := by
          ext p
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          constructor
          · rintro ⟨⟨hp1, hp2⟩, hlt, heq⟩
            have h1 : p.1 ≤ N - 2 * triangular a := (le_triangular_self p.1).trans (by omega)
            have h2 : p.2 ≤ N - 2 * triangular a := (le_triangular_self p.2).trans (by omega)
            exact ⟨⟨by omega, by omega⟩, hlt, heq⟩
          · rintro ⟨⟨hp1, hp2⟩, hlt, heq⟩
            exact ⟨⟨by omega, by omega⟩, hlt, heq⟩
        rw [hPeq]
    rwa [htri_sum_eq] at hsum_mod
  have hTeven : Even T.card := by
    let f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t ↦
      let u := t.2.1 + t.2.2 + 1
      let v := t.2.2 - t.2.1
      let x := 2 * t.1 + 1
      let yo := if u % 2 = 1 then u else v
      let ye := if u % 2 = 1 then v else u
      let a' := (yo - 1) / 2
      let u' := max x ye
      let v' := min x ye
      (a', ((u' - v' - 1) / 2, (u' + v' - 1) / 2))
    refine even_card_of_fixed_point_free_invol T f ?_ ?_ ?_
    · intro ⟨a, c, d⟩ ht
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
      obtain ⟨hcd', heq', _, _, _, _, _⟩ := invol_step_tri k a c d ht.2.1 ht.2.2
      dsimp only [f]
      set a' := ((if (c + d + 1) % 2 = 1 then c + d + 1 else d - c) - 1) / 2
      set c' := (max (2 * a + 1) (if (c + d + 1) % 2 = 1 then d - c else c + d + 1) -
        min (2 * a + 1) (if (c + d + 1) % 2 = 1 then d - c else c + d + 1) - 1) / 2
      set d' := (max (2 * a + 1) (if (c + d + 1) % 2 = 1 then d - c else c + d + 1) +
        min (2 * a + 1) (if (c + d + 1) % 2 = 1 then d - c else c + d + 1) - 1) / 2
      have ha' : a' ≤ N := (le_triangular_self a').trans (by omega)
      have hc' : c' ≤ N := (le_triangular_self c').trans (by omega)
      have hd' : d' ≤ N := (le_triangular_self d').trans (by omega)
      exact ⟨⟨by omega, by omega, by omega⟩, hcd', heq'⟩
    · intro ⟨a, c, d⟩ ht
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      obtain ⟨_, _, ha', hye_even, _, hsum', hsub'⟩ := invol_step_tri k a c d ht.2.1 ht.2.2
      dsimp only [f]
      set u := c + d + 1
      set v := d - c
      set x := 2 * a + 1
      set yo := if u % 2 = 1 then u else v
      set ye := if u % 2 = 1 then v else u
      set u' := max x ye
      set v' := min x ye
      rw [hsum', hsub', ha']
      have hu'_par : (u' % 2 = 1) ↔ (u' = x) := by
        dsimp [u']; rcases le_or_gt x ye with h | h <;> simp [h] <;> omega
      have hyo2 : (if u' % 2 = 1 then u' else v') = x := by
        split_ifs with h
        · exact hu'_par.mp h
        · dsimp [u', v'] at hu'_par h ⊢
          rcases le_or_gt x ye with hle | hlt
          · simp [hle]
          · exfalso; exact h (hu'_par.mpr (by simp [hlt.le]))
      have hye2' : (if u' % 2 = 1 then v' else u') = ye := by
        split_ifs with h
        · dsimp [u', v'] at hu'_par h ⊢
          have hx := hu'_par.mp h
          rcases le_or_gt x ye with hle | hlt
          · exfalso
            have hyex : ye = x := by
              rw [max_eq_right hle] at hx
              exact hx
            omega
          · simp [hlt.le]
        · dsimp [u', v'] at hu'_par h ⊢
          rcases le_or_gt x ye with hle | hlt
          · simp [hle]
          · exfalso; exact h (hu'_par.mpr (by simp [hlt.le]))
      rw [hyo2, hye2']
      have huv_lt : v < u := by omega
      have hmax_uv : max yo ye = u := by
        dsimp [yo, ye]; split_ifs <;> simp [huv_lt.le]
      have hmin_uv : min yo ye = v := by
        dsimp [yo, ye]; split_ifs <;> simp [huv_lt.le]
      rw [hmax_uv, hmin_uv]
      ext <;> dsimp <;> omega
    · intro ⟨a, c, d⟩ ht hfix
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      have ha_fix := congrArg Prod.fst hfix
      dsimp only [f] at ha_fix
      obtain ⟨_, _, ha', hye_even, _, _, _⟩ := invol_step_tri k a c d ht.2.1 ht.2.2
      set u := c + d + 1
      set v := d - c
      set yo := if u % 2 = 1 then u else v
      set ye := if u % 2 = 1 then v else u
      have hyo_eq : yo = 2 * a + 1 := by omega
      have h8 : 2 * (2 * a + 1) ^ 2 + (2 * c + 1) ^ 2 + (2 * d + 1) ^ 2 = 32 * k + 28 := by
        have ha := eight_mul_tri_add_one a
        have hc := eight_mul_tri_add_one c
        have hd := eight_mul_tri_add_one d
        omega
      have hcd_sq := two_sq_add_two_sq_cd c d (le_of_lt ht.2.1)
      have hyo_ye_sq : yo ^ 2 + ye ^ 2 = u ^ 2 + v ^ 2 := by
        dsimp [yo, ye]; split_ifs <;> ring
      have hye_mul : ye = 2 * (ye / 2) := by omega
      have hsq_ye : ye ^ 2 = 4 * (ye / 2) ^ 2 := by
        conv_lhs => rw [hye_mul]
        ring
      have htot : 2 * ((2 * a + 1) ^ 2 + 2 * (ye / 2) ^ 2) = 2 * (8 * k + 7) := by
        calc 2 * ((2 * a + 1) ^ 2 + 2 * (ye / 2) ^ 2)
            = 2 * (2 * a + 1) ^ 2 + 4 * (ye / 2) ^ 2 := by ring
          _ = (2 * a + 1) ^ 2 + (yo ^ 2 + ye ^ 2) := by rw [hyo_eq, hsq_ye]; ring
          _ = (2 * a + 1) ^ 2 + (u ^ 2 + v ^ 2) := by rw [hyo_ye_sq]
          _ = 16 * k + 14 := by
              have h2uv : 2 * (u ^ 2 + v ^ 2) = (2 * c + 1) ^ 2 + (2 * d + 1) ^ 2 := hcd_sq.symm
              omega
          _ = 2 * (8 * k + 7) := by ring
      exact no_fixed_point_mod_eight k a (ye / 2) (Nat.mul_left_cancel (by decide) htot)
  obtain ⟨r, hr⟩ := hTeven
  rw [Int.modEq_iff_dvd] at hsum_mod4
  obtain ⟨q, hq⟩ := hsum_mod4
  have hrZ : (T.card : ℤ) = 2 * (r : ℤ) := by omega
  refine ⟨r - q, ?_⟩
  linear_combination -hq + 2 * hrZ

/-- Congruence for Ramanujan's tau function modulo $8$: for every $k \in \mathbb{N}$,
$\tau(8k + 7) \equiv 0 \pmod 8$. -/
theorem ramanujanTau_eight_mul_add_seven_mod_eight (k : ℕ) :
    ModularForm.ramanujanTau (8 * k + 7) ≡ 0 [ZMOD 8] := by
  rw [show 8 * k + 7 = (8 * k + 6) + 1 by omega, ← tauGen_twentyFour, tauGen_succ,
    show (24 : ℤ) = ((24 : ℕ) : ℤ) from rfl, tauGenUnitSeries_natCast,
    Int.modEq_zero_iff_dvd, show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast :
      ((((PowerSeries.pentagonalSeries ℤ) ^ 24).coeff (8 * k + 6) : ℤ) : ZMod 8) =
        ((PowerSeries.pentagonalSeries (ZMod 8)) ^ 24).coeff (8 * k + 6) := by
    rw [← PowerSeries.map_pentagonalSeries (Int.castRingHom (ZMod 8)), ← map_pow,
      PowerSeries.coeff_map]
    rfl
  rw [hcast]
  have hpow8 : (PowerSeries.pentagonalSeries (ZMod 8)) ^ 8 =
      PowerSeries.expand 2 (by decide) ((PowerSeries.pentagonalSeries (ZMod 8)) ^ 4) := by
    have h := pow_eight_zmod8_eq_expand_two_pow_four (PowerSeries.pentagonalSeries ℤ)
    rwa [PowerSeries.map_pentagonalSeries] at h
  have hpow24 : (PowerSeries.pentagonalSeries (ZMod 8)) ^ 24 =
      PowerSeries.expand 2 (by decide) ((PowerSeries.ramanujanPsi (ZMod 8)) ^ 4) := by
    calc (PowerSeries.pentagonalSeries (ZMod 8)) ^ 24
        = ((PowerSeries.pentagonalSeries (ZMod 8)) ^ 8) ^ 3 := by ring
      _ = (PowerSeries.expand 2 (by decide) ((PowerSeries.pentagonalSeries (ZMod 8)) ^ 4)) ^ 3 := by
          rw [hpow8]
      _ = PowerSeries.expand 2 (by decide) (((PowerSeries.pentagonalSeries (ZMod 8)) ^ 3) ^ 4) := by
          rw [← map_pow, show ((PowerSeries.pentagonalSeries (ZMod 8)) ^ 4) ^ 3 =
            ((PowerSeries.pentagonalSeries (ZMod 8)) ^ 3) ^ 4 by ring]
      _ = PowerSeries.expand 2 (by decide) ((PowerSeries.jacobiCubeSeries (ZMod 8)) ^ 4) := by
          rw [PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]
      _ = PowerSeries.expand 2 (by decide) ((PowerSeries.ramanujanPsi (ZMod 8)) ^ 4) := by
          rw [jacobiCubeSeries_pow_four_zmod8]
  rw [hpow24, show 8 * k + 6 = 2 * (4 * k + 3) by omega, PowerSeries.coeff_expand_mul]
  have hcast_psi :
      ((PowerSeries.ramanujanPsi (ZMod 8)) ^ 4).coeff (4 * k + 3) =
        ((((PowerSeries.ramanujanPsi ℤ) ^ 4).coeff (4 * k + 3) : ℤ) : ZMod 8) := by
    rw [← map_ramanujanPsi_zmod8, ← map_pow, PowerSeries.coeff_map]
    rfl
  rw [hcast_psi, ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
  exact ramanujanPsi_pow_four_coeff_four_mul_add_three_mod_eight k

/-- Congruences for Ramanujan's tau function modulo $8$: for every $m \in \mathbb{N}$ and every
$r \in \{3, 9, 6, 15\}$, $\tau(24m + r + 1) \equiv 0 \pmod 8$. -/
theorem ramanujanTau_twentyFour_mul_add_one_mod_eight (m : ℕ) {r : ℕ}
    (hr : r ∈ ({3, 9, 6, 15} : Finset ℕ)) :
    ModularForm.ramanujanTau (24 * m + r + 1) ≡ 0 [ZMOD 8] := by
  fin_cases hr
  · rw [← tauGen_twentyFour]
    simpa using tauGen_mul_add_mul_add_one_modEq_zero m (k := 24) (d := 3) (by decide)
      (by decide) (r := 1) (by decide)
  · rw [← tauGen_twentyFour]
    simpa using tauGen_mul_add_mul_add_one_modEq_zero m (k := 24) (d := 3) (by decide)
      (by decide) (r := 3) (by decide)
  · rw [show 24 * m + 6 + 1 = 8 * (3 * m) + 7 by omega]
    exact ramanujanTau_eight_mul_add_seven_mod_eight (3 * m)
  · rw [← tauGen_twentyFour]
    simpa using tauGen_mul_add_mul_add_one_modEq_zero m (k := 24) (d := 3) (by decide)
      (by decide) (r := 5) (by decide)

/-- Remaining residue class $r = 21$ from divisor $d = 3$: for every $m \in \mathbb{N}$,
$\tau(24m + 22) \equiv 0 \pmod 8$. -/
theorem ramanujanTau_twentyFour_mul_add_twentyTwo_mod_eight (m : ℕ) :
    ModularForm.ramanujanTau (24 * m + 22) ≡ 0 [ZMOD 8] := by
  rw [← tauGen_twentyFour]
  simpa using tauGen_mul_add_mul_add_one_modEq_zero m (k := 24) (d := 3) (by decide) (by decide)
    (r := 7) (by decide)

/-! ### 4. Explicit Low-Order Values, Counterexamples, and Repaired Congruences -/

private def sumTo : ℕ → (ℕ → ℤ) → ℤ
  | 0, f => f 0
  | n + 1, f => sumTo n f + f (n + 1)

private lemma sumTo_eq_sum_range (n : ℕ) (f : ℕ → ℤ) :
    sumTo n f = ∑ i ∈ Finset.range (n + 1), f i := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, Finset.sum_range_succ, ih]

private def truncMul (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  sumTo n fun i ↦ a i * b (n - i)

private def jVec : ℕ → ℤ
  | 0 => 1
  | 1 => -3
  | 3 => 5
  | 6 => -7
  | 10 => 9
  | _ => 0

private def j2Vec : ℕ → ℤ :=
  fun n ↦ if n ≤ 12 then truncMul jVec jVec n else 0

private def j4Vec : ℕ → ℤ :=
  fun n ↦ if n ≤ 12 then truncMul j2Vec j2Vec n else 0

private lemma coeff_jacobiCubeSeries_zero_of_not_tri {n : ℕ}
    (hnot : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 3 ∧ n ≠ 6 ∧ n ≠ 10 ∧ n ≤ 12) :
    (PowerSeries.jacobiCubeSeries ℤ).coeff n = 0 := by
  refine PowerSeries.coeff_jacobiCubeSeries_eq_zero ℤ fun k hk ↦ ?_
  have hk5 : k < 5 := by
    by_contra h
    have h5 : 5 ≤ k := Nat.le_of_not_lt h
    have h2 := two_mul_triangular_eq k
    rw [triangular_def] at h2
    nlinarith
  interval_cases k <;> norm_num at hk <;> omega

private lemma coeff_jacobiCubeSeries_le12 (n : ℕ) (hn : n ≤ 12) :
    (PowerSeries.jacobiCubeSeries ℤ).coeff n = jVec n := by
  interval_cases n
  · simp [jVec]
  · simpa [jVec] using PowerSeries.coeff_jacobiCubeSeries_tri ℤ 1
  · exact coeff_jacobiCubeSeries_zero_of_not_tri (by omega)
  · simpa [jVec] using PowerSeries.coeff_jacobiCubeSeries_tri ℤ 2
  · exact coeff_jacobiCubeSeries_zero_of_not_tri (by omega)
  · exact coeff_jacobiCubeSeries_zero_of_not_tri (by omega)
  · simpa [jVec] using PowerSeries.coeff_jacobiCubeSeries_tri ℤ 3
  · exact coeff_jacobiCubeSeries_zero_of_not_tri (by omega)
  · exact coeff_jacobiCubeSeries_zero_of_not_tri (by omega)
  · exact coeff_jacobiCubeSeries_zero_of_not_tri (by omega)
  · simpa [jVec] using PowerSeries.coeff_jacobiCubeSeries_tri ℤ 4
  · exact coeff_jacobiCubeSeries_zero_of_not_tri (by omega)
  · exact coeff_jacobiCubeSeries_zero_of_not_tri (by omega)

private lemma coeff_mul_eq_truncMul {f g : ℤ⟦X⟧} {a b : ℕ → ℤ}
    (hf : ∀ n ≤ 12, f.coeff n = a n) (hg : ∀ n ≤ 12, g.coeff n = b n) :
    ∀ n ≤ 12, (f * g).coeff n = truncMul a b n := by
  intro n hn
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    truncMul, sumTo_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  dsimp only
  rw [hf i (by omega), hg (n - i) (by omega)]

private lemma coeff_jacobiCubeSeries_pow_eight_le12 (n : ℕ) (hn : n ≤ 12) :
    ((PowerSeries.jacobiCubeSeries ℤ) ^ 8).coeff n = truncMul j4Vec j4Vec n := by
  have h2 : ∀ m ≤ 12,
      (PowerSeries.jacobiCubeSeries ℤ * PowerSeries.jacobiCubeSeries ℤ).coeff m = j2Vec m := by
    intro m hm
    rw [coeff_mul_eq_truncMul coeff_jacobiCubeSeries_le12 coeff_jacobiCubeSeries_le12 m hm,
      j2Vec, ite_eq_left hm]
  have h4 : ∀ m ≤ 12,
      ((PowerSeries.jacobiCubeSeries ℤ * PowerSeries.jacobiCubeSeries ℤ) *
        (PowerSeries.jacobiCubeSeries ℤ * PowerSeries.jacobiCubeSeries ℤ)).coeff m = j4Vec m := by
    intro m hm
    rw [coeff_mul_eq_truncMul h2 h2 m hm, j4Vec, ite_eq_left hm]
  have h8 := coeff_mul_eq_truncMul h4 h4 n hn
  have hpow : (PowerSeries.jacobiCubeSeries ℤ) ^ 8 =
      ((PowerSeries.jacobiCubeSeries ℤ * PowerSeries.jacobiCubeSeries ℤ) *
          (PowerSeries.jacobiCubeSeries ℤ * PowerSeries.jacobiCubeSeries ℤ)) *
        ((PowerSeries.jacobiCubeSeries ℤ * PowerSeries.jacobiCubeSeries ℤ) *
          (PowerSeries.jacobiCubeSeries ℤ * PowerSeries.jacobiCubeSeries ℤ)) := by ring
  rw [hpow]
  exact h8

private lemma ramanujanTau_eq_j8 {n : ℕ} (hn : n ≤ 12) :
    ModularForm.ramanujanTau (n + 1) = truncMul j4Vec j4Vec n := by
  rw [← tauGen_twentyFour, tauGen_succ, show (24 : ℤ) = ((24 : ℕ) : ℤ) from rfl,
    tauGenUnitSeries_natCast, show (PowerSeries.pentagonalSeries ℤ) ^ 24 =
      (PowerSeries.jacobiCubeSeries ℤ) ^ 8 by
      rw [show (24 : ℕ) = 3 * 8 by rfl, pow_mul,
        PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]]
  exact coeff_jacobiCubeSeries_pow_eight_le12 n hn

/-- Explicit value $\tau(5) = 4830$. -/
theorem ramanujanTau_five : ModularForm.ramanujanTau 5 = 4830 := by
  rw [ramanujanTau_eq_j8 (n := 4) (by decide)]
  rfl

/-- Explicit value $\tau(9) = -113643$. -/
theorem ramanujanTau_nine : ModularForm.ramanujanTau 9 = -113643 := by
  rw [ramanujanTau_eq_j8 (n := 8) (by decide)]
  rfl

/-- Explicit value $\tau(13) = -577738$. -/
theorem ramanujanTau_thirteen : ModularForm.ramanujanTau 13 = -577738 := by
  rw [ramanujanTau_eq_j8 (n := 12) (by decide)]
  rfl

/-- Counterexample refuting the printed modulus-$12$ claim for $r \in \{4, 20\}$: at $m = 0$ and
$r = 4$, $\tau(5) = 4830 \equiv 6 \not\equiv 0 \pmod{12}$. -/
theorem not_ramanujanTau_mod_twelve_prop25_two :
    ¬ ∀ m : ℕ, ∀ r ∈ ({4, 20} : Finset ℕ),
      ModularForm.ramanujanTau (24 * m + r + 1) ≡ 0 [ZMOD 12] := by
  intro h
  have h5 := h 0 4 (by decide)
  rw [show 24 * 0 + 4 + 1 = 5 by decide, ramanujanTau_five] at h5
  exact (by decide : ¬ (4830 : ℤ) ≡ 0 [ZMOD 12]) h5

/-- Counterexample refuting the printed modulus-$6$ claim for $r \in \{8, 16\}$: at $m = 0$ and
$r = 8$, $\tau(9) = -113643 \equiv 3 \not\equiv 0 \pmod{6}$. -/
theorem not_ramanujanTau_mod_six_prop25_four :
    ¬ ∀ m : ℕ, ∀ r ∈ ({8, 16} : Finset ℕ),
      ModularForm.ramanujanTau (24 * m + r + 1) ≡ 0 [ZMOD 6] := by
  intro h
  have h9 := h 0 8 (by decide)
  rw [show 24 * 0 + 8 + 1 = 9 by decide, ramanujanTau_nine] at h9
  exact (by decide : ¬ (-113643 : ℤ) ≡ 0 [ZMOD 6]) h9

/-- Counterexample refuting the printed modulus-$4$ claim for $24m + 13$: at $m = 0$,
$\tau(13) = -577738 \equiv 2 \not\equiv 0 \pmod{4}$. -/
theorem not_ramanujanTau_mod_four_prop25_five :
    ¬ ∀ m : ℕ, ModularForm.ramanujanTau (24 * m + 13) ≡ 0 [ZMOD 4] := by
  intro h
  have h13 := h 0
  rw [show 24 * 0 + 13 = 13 by decide, ramanujanTau_thirteen] at h13
  exact (by decide : ¬ (-577738 : ℤ) ≡ 0 [ZMOD 4]) h13

/-- Sharp congruence modulo $12$ (from divisor $d = 2$ of $24$): for every $m \in \mathbb{N}$ and
$r \in \{2, 10, 14, 22\}$, $\tau(24m + r + 1) \equiv 0 \pmod{12}$. -/
theorem ramanujanTau_twentyFour_mul_add_one_mod_twelve (m : ℕ) {r : ℕ}
    (hr : r ∈ ({2, 10, 14, 22} : Finset ℕ)) :
    ModularForm.ramanujanTau (24 * m + r + 1) ≡ 0 [ZMOD 12] := by
  fin_cases hr <;> rw [← tauGen_twentyFour]
  · simpa using tauGen_mul_add_mul_add_one_modEq_zero m (k := 24) (d := 2) (by decide)
      (by decide) (r := 1) (by decide)
  · simpa using tauGen_mul_add_mul_add_one_modEq_zero m (k := 24) (d := 2) (by decide)
      (by decide) (r := 5) (by decide)
  · simpa using tauGen_mul_add_mul_add_one_modEq_zero m (k := 24) (d := 2) (by decide)
      (by decide) (r := 7) (by decide)
  · simpa using tauGen_mul_add_mul_add_one_modEq_zero m (k := 24) (d := 2) (by decide)
      (by decide) (r := 11) (by decide)

/-- Sharp congruence modulo $6$ (from divisor $d = 4$ of $24$): for every $m \in \mathbb{N}$ and
$r \in \{4, 20\}$, $\tau(24m + r + 1) \equiv 0 \pmod{6}$. -/
theorem ramanujanTau_twentyFour_mul_add_one_mod_six (m : ℕ) {r : ℕ}
    (hr : r ∈ ({4, 20} : Finset ℕ)) :
    ModularForm.ramanujanTau (24 * m + r + 1) ≡ 0 [ZMOD 6] := by
  fin_cases hr <;> rw [← tauGen_twentyFour]
  · simpa using tauGen_mul_add_mul_add_one_modEq_zero m (k := 24) (d := 4) (by decide)
      (by decide) (r := 1) (by decide)
  · simpa using tauGen_mul_add_mul_add_one_modEq_zero m (k := 24) (d := 4) (by decide)
      (by decide) (r := 5) (by decide)

/-- Sharp congruence modulo $4$ (from divisor $d = 6$ of $24$): for every $m \in \mathbb{N}$ and
$r \in \{6, 18\}$, $\tau(24m + r + 1) \equiv 0 \pmod{4}$. -/
theorem ramanujanTau_twentyFour_mul_add_one_mod_four (m : ℕ) {r : ℕ}
    (hr : r ∈ ({6, 18} : Finset ℕ)) :
    ModularForm.ramanujanTau (24 * m + r + 1) ≡ 0 [ZMOD 4] := by
  fin_cases hr <;> rw [← tauGen_twentyFour]
  · simpa using tauGen_mul_add_mul_add_one_modEq_zero m (k := 24) (d := 6) (by decide)
      (by decide) (r := 1) (by decide)
  · simpa using tauGen_mul_add_mul_add_one_modEq_zero m (k := 24) (d := 6) (by decide)
      (by decide) (r := 3) (by decide)

/-- Sharp congruence modulo $3$ (from divisor $d = 8$ of $24$): for every $m \in \mathbb{N}$ and
$r \in \{8, 16\}$, $\tau(24m + r + 1) \equiv 0 \pmod{3}$. -/
theorem ramanujanTau_twentyFour_mul_add_one_mod_three (m : ℕ) {r : ℕ}
    (hr : r ∈ ({8, 16} : Finset ℕ)) :
    ModularForm.ramanujanTau (24 * m + r + 1) ≡ 0 [ZMOD 3] := by
  fin_cases hr <;> rw [← tauGen_twentyFour]
  · simpa using tauGen_mul_add_mul_add_one_modEq_zero m (k := 24) (d := 8) (by decide)
      (by decide) (r := 1) (by decide)
  · simpa using tauGen_mul_add_mul_add_one_modEq_zero m (k := 24) (d := 8) (by decide)
      (by decide) (r := 2) (by decide)

/-- Sharp congruence modulo $2$ (from divisor $d = 12$ of $24$): for every $m \in \mathbb{N}$,
$\tau(24m + 13) \equiv 0 \pmod{2}$. -/
theorem ramanujanTau_twentyFour_mul_add_thirteen_mod_two (m : ℕ) :
    ModularForm.ramanujanTau (24 * m + 13) ≡ 0 [ZMOD 2] := by
  rw [← tauGen_twentyFour]
  simpa using tauGen_mul_add_mul_add_one_modEq_zero m (k := 24) (d := 12) (by decide)
    (by decide) (r := 1) (by decide)

end Papers.arxiv_2509_26559
