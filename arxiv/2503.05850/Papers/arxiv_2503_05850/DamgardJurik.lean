module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sefik Serengil, Alper Ozpinar, "Encrypted
   Vector Similarity Computations Using Partially Homomorphic Encryption: Applications and
   Performance Analysis", arXiv:2503.05850, https://arxiv.org/abs/2503.05850. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05850.Defs
public import Papers.arxiv_2503_05850.Paillier
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Damgård–Jurik Cryptosystem: Homomorphic Properties and Decryption

This module formalizes Section 2.2 of Serengil and Ozpinar (`arXiv:2503.05850`,
`main.tex:232-308`, Equations `eq:damgard_generic` through `eq:damgard_scalar_3`), including the
special-case reduction to Paillier at `s = 1` (`main.tex:234`), the algebraic proofs of additive
homomorphism and scalar multiplication modulo `n ^ (s + 1)`, and full Damgård–Jurik iterative
decryption modulo `n ^ s` for arbitrary `s : ℕ` (`main.tex:307`).

## Main definitions

* `Papers.arxiv_2503_05850.damgardJurikEncryptMod`: Equation `eq:damgard_generic` in
  `ZMod (n ^ (s + 1))`.
* `Papers.arxiv_2503_05850.damgardJurikEncryptNat`: Equation `eq:damgard_generic` as a natural
  number modulo `n ^ (s + 1)`.
* `Papers.arxiv_2503_05850.djLogOneAdd`: iterative Hensel discrete logarithm to base `1 + N`
  modulo `N ^ (s + 1)`, inverting `a ↦ (1 + N) ^ a` on `ZMod (N ^ s)`.
* `Papers.arxiv_2503_05850.damgardJurikDecrypt`: full Damgård–Jurik decryption modulo `N ^ s`.
* `Papers.arxiv_2503_05850.damgardJurikAdditivePHE`: `AdditivePHE` instantiation over
  `ZMod (N ^ s)` for any `2 < N` with `gcd(N, φ(N)) = 1`.

## Main results

* `Papers.arxiv_2503_05850.damgardJurikEncryptMod_one_eq_paillier`: Paillier is the `s = 1`
  special case of Damgård–Jurik (`main.tex:234`).
* `Papers.arxiv_2503_05850.damgardJurikEncryptMod_mul`: additive homomorphism
  (`eq:damgard_c1`–`eq:damgard_summary`).
* `Papers.arxiv_2503_05850.damgardJurikEncryptMod_pow`: scalar multiplication
  (`eq:damgard_scalar_1`–`eq:damgard_scalar_3`).
* `Papers.arxiv_2503_05850.djLogOneAdd_oneAdd_pow`: correctness of the iterative discrete
  logarithm for all `s : ℕ` and odd `N > 1`.
* `Papers.arxiv_2503_05850.damgardJurikDecrypt_encrypt`: full decryption correctness
  (`main.tex:307`).
* `Papers.arxiv_2503_05850.damgardJurik_nonvacuity_witness`: unconditional witness at
  `N = 35, s = 2`.
-/

public section

namespace Papers.arxiv_2503_05850

/-! ### Algebraic Damgård–Jurik Equations (`main.tex:234-305`) -/

/-- **Equation `eq:damgard_generic`** (`main.tex:236-239`) in `ZMod (n ^ (s + 1))`:
`ε(m, r) = g ^ m * r ^ (n ^ s) (mod n ^ (s + 1))`. -/
def damgardJurikEncryptMod (n s g m r : ℕ) : ZMod (n ^ (s + 1)) :=
  (g : ZMod (n ^ (s + 1))) ^ m * (r : ZMod (n ^ (s + 1))) ^ (n ^ s)

/-- **Equation `eq:damgard_generic`** (`main.tex:236-239`) as a natural number modulo
`n ^ (s + 1)`: `ε(m, r) = (g ^ m * r ^ (n ^ s)) mod n ^ (s + 1)`. -/
def damgardJurikEncryptNat (n s g m r : ℕ) : ℕ :=
  (g ^ m * r ^ (n ^ s)) % (n ^ (s + 1))

/-- Casting `damgardJurikEncryptNat` into `ZMod (n ^ (s + 1))` agrees with
`damgardJurikEncryptMod`. -/
@[norm_cast]
theorem natCast_damgardJurikEncryptNat (n s g m r : ℕ) :
    (damgardJurikEncryptNat n s g m r : ZMod (n ^ (s + 1))) =
      damgardJurikEncryptMod n s g m r := by
  simp only [damgardJurikEncryptNat, damgardJurikEncryptMod, ZMod.natCast_mod, Nat.cast_mul,
    Nat.cast_pow]

/-- **Section 2.2 special case (`main.tex:234`)**: Paillier is the `s = 1` special case of
Damgård–Jurik in `ZMod (n ^ 2)`. -/
theorem damgardJurikEncryptMod_one_eq_paillier (n g m r : ℕ) :
    damgardJurikEncryptMod n 1 g m r = paillierEncryptMod n g m r := by
  rw [damgardJurikEncryptMod, pow_one]
  rfl

/-- Natural-number modular form of the `s = 1` special-case identity (`main.tex:234`). -/
theorem damgardJurikEncryptNat_one_eq_paillier (n g m r : ℕ) :
    damgardJurikEncryptNat n 1 g m r = paillierEncryptNat n g m r := by
  rw [damgardJurikEncryptNat, pow_one]
  rfl

/-- **Equations `eq:damgard_c1`–`eq:damgard_summary`** (`main.tex:243-284`):
`ε(m₁, r₁) * ε(m₂, r₂) = ε(m₁ + m₂, r₁ * r₂)` in `ZMod (n ^ (s + 1))`. -/
theorem damgardJurikEncryptMod_mul (n s g m₁ m₂ r₁ r₂ : ℕ) :
    damgardJurikEncryptMod n s g m₁ r₁ * damgardJurikEncryptMod n s g m₂ r₂ =
      damgardJurikEncryptMod n s g (m₁ + m₂) (r₁ * r₂) := by
  simp only [damgardJurikEncryptMod, Nat.cast_mul, pow_add, mul_pow]
  ring

/-- Natural-number modular form of **Equations `eq:damgard_c1`–`eq:damgard_summary`**
(`main.tex:243-284`). -/
theorem damgardJurikEncryptNat_mul_mod (n s g m₁ m₂ r₁ r₂ : ℕ) :
    (damgardJurikEncryptNat n s g m₁ r₁ * damgardJurikEncryptNat n s g m₂ r₂) % (n ^ (s + 1)) =
      damgardJurikEncryptNat n s g (m₁ + m₂) (r₁ * r₂) := by
  simp only [damgardJurikEncryptNat, Nat.mul_mod_mod, Nat.mod_mul_mod, pow_add, mul_pow]
  congr 1
  ring

/-- **Equations `eq:damgard_scalar_1`–`eq:damgard_scalar_3`** (`main.tex:290-305`):
`ε(m₁, r₁) ^ k = ε(m₁ * k, r₁ ^ k)` in `ZMod (n ^ (s + 1))`. -/
theorem damgardJurikEncryptMod_pow (n s g m₁ r₁ k : ℕ) :
    damgardJurikEncryptMod n s g m₁ r₁ ^ k = damgardJurikEncryptMod n s g (m₁ * k) (r₁ ^ k) := by
  simp only [damgardJurikEncryptMod, Nat.cast_pow, mul_pow, ← pow_mul, mul_comm (n ^ s) k]

/-- Natural-number modular form of **Equations `eq:damgard_scalar_1`–`eq:damgard_scalar_3`**
(`main.tex:290-305`). -/
theorem damgardJurikEncryptNat_pow_mod (n s g m₁ r₁ k : ℕ) :
    (damgardJurikEncryptNat n s g m₁ r₁ ^ k) % (n ^ (s + 1)) =
      damgardJurikEncryptNat n s g (m₁ * k) (r₁ ^ k) := by
  rw [damgardJurikEncryptNat, damgardJurikEncryptNat, ← Nat.pow_mod, mul_pow, ← pow_mul,
    ← pow_mul, ← pow_mul, mul_comm (n ^ s) k]

/-- Encrypted inner product identity for Damgård–Jurik ciphertexts in `ZMod (n ^ (s + 1))`. -/
theorem damgardJurikEncryptMod_prod_pow {ι : Type*} (S : Finset ι) (n s g : ℕ) (u v r : ι → ℕ) :
    ∏ i ∈ S, damgardJurikEncryptMod n s g (u i) (r i) ^ v i =
      damgardJurikEncryptMod n s g (∑ i ∈ S, u i * v i) (∏ i ∈ S, r i ^ v i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, damgardJurikEncryptMod, pow_zero, Nat.cast_one,
      one_pow, mul_one]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
      damgardJurikEncryptMod_pow, damgardJurikEncryptMod_mul]

/-! ### Number-Theoretic Lifting Lemmas for Damgård–Jurik Decryption -/

/-- Euler's totient of a prime-power-like modulus power: `φ(N ^ (s + 1)) = N ^ s * φ(N)`. -/
theorem totient_pow_succ (N s : ℕ) : (N ^ (s + 1)).totient = N ^ s * N.totient := by
  induction s with
  | zero => simp
  | succ s ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hdvd : N ∣ N ^ (s + 1) := dvd_pow_self N (Nat.succ_ne_zero s)
    have hgcd : N.gcd (N ^ (s + 1)) = N := Nat.gcd_eq_left hdvd
    have key := Nat.totient_gcd_mul_totient_mul N (N ^ (s + 1))
    rw [hgcd, ← pow_succ'] at key
    have hpos : 0 < N.totient := Nat.totient_pos.mpr hN
    have hstep : (N ^ (s + 2)).totient = N * (N ^ (s + 1)).totient :=
      Nat.eq_of_mul_eq_mul_left hpos (by rw [key]; ring)
    rw [hstep, ih]
    ring

/-- Any modulus `N > 2` coprime to `φ(N)` is odd (since `φ(N)` is even for `N > 2`). -/
theorem odd_of_two_lt_of_coprime_totient {N : ℕ} (hN : 2 < N) (hcop : N.Coprime N.totient) :
    Odd N := by
  by_contra hnot
  have hevenN : Even N := Nat.not_odd_iff_even.mp hnot
  have hevenT : Even N.totient := Nat.totient_even hN
  have h2N : 2 ∣ N := even_iff_two_dvd.mp hevenN
  have h2T : 2 ∣ N.totient := even_iff_two_dvd.mp hevenT
  have h2g : 2 ∣ Nat.gcd N N.totient := Nat.dvd_gcd h2N h2T
  rw [hcop.gcd_eq_one] at h2g
  omega

/-- Helper: `(N : ZMod (N ^ m)) ^ k = 0` whenever `m ≤ k`. -/
private theorem natCast_pow_eq_zero_of_le (N : ℕ) {m k : ℕ} (h : m ≤ k) :
    (N : ZMod (N ^ m)) ^ k = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow N h

/-- Helper: for any `m ≥ 1`, `(x + y * N ^ m) ^ N = x ^ N` in `ZMod (N ^ (m + 1))`. -/
private theorem add_mul_pow_self_eq (N m : ℕ) (hm : 1 ≤ m) (x y : ZMod (N ^ (m + 1))) :
    (x + y * (N : ZMod (N ^ (m + 1))) ^ m) ^ N = x ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [add_comm x, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
  suffices hzero : ∑ k ∈ Finset.range N,
      (y * (N : ZMod (N ^ (m + 1))) ^ m) ^ (k + 1) * x ^ (N - (k + 1)) *
        (N.choose (k + 1) : ZMod (N ^ (m + 1))) = 0 by
    rw [hzero, zero_add]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  cases k with
  | zero =>
    rw [pow_one, Nat.choose_one_right]
    have hpow : (N : ZMod (N ^ (m + 1))) ^ m * (N : ZMod (N ^ (m + 1))) = 0 := by
      rw [← pow_succ]
      exact natCast_pow_eq_zero_of_le N le_rfl
    calc
      y * (N : ZMod (N ^ (m + 1))) ^ m * x ^ (N - 1) * (N : ZMod (N ^ (m + 1)))
        = y * x ^ (N - 1) * ((N : ZMod (N ^ (m + 1))) ^ m * (N : ZMod (N ^ (m + 1)))) := by ring
      _ = 0 := by rw [hpow, mul_zero]
  | succ k =>
    rw [mul_pow, ← pow_mul]
    have hle : m + 1 ≤ m * (k + 2) := by nlinarith
    rw [natCast_pow_eq_zero_of_le N hle, mul_zero, zero_mul, zero_mul]

/-- Lifting congruence: if `a ≡ b [MOD N]`, then `a ^ (N ^ s) ≡ b ^ (N ^ s) [MOD N ^ (s + 1)]`. -/
theorem natCast_pow_pow_mod (N s a : ℕ) :
    (a : ZMod (N ^ (s + 1))) ^ (N ^ s) = ((a % N : ℕ) : ZMod (N ^ (s + 1))) ^ (N ^ s) := by
  induction s with
  | zero =>
    simp only [pow_zero, pow_one]
    rw [ZMod.natCast_eq_natCast_iff, pow_one]
    exact (Nat.mod_modEq a N).symm
  | succ s ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hmod : a ^ (N ^ s) % N ^ (s + 1) = (a % N) ^ (N ^ s) % N ^ (s + 1) := by
      have hcast : ((a ^ (N ^ s) : ℕ) : ZMod (N ^ (s + 1))) =
          (((a % N) ^ (N ^ s) : ℕ) : ZMod (N ^ (s + 1))) := by
        simpa [Nat.cast_pow] using ih
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    have hdiv : ∀ u : ℕ,
        (u : ZMod (N ^ (s + 2))) =
          ((u % N ^ (s + 1) : ℕ) : ZMod (N ^ (s + 2))) +
            ((u / N ^ (s + 1) : ℕ) : ZMod (N ^ (s + 2))) *
              (N : ZMod (N ^ (s + 2))) ^ (s + 1) := by
      intro u
      have h := (Nat.mod_add_div u (N ^ (s + 1))).symm
      calc
        (u : ZMod (N ^ (s + 2)))
          = ((u % N ^ (s + 1) + N ^ (s + 1) * (u / N ^ (s + 1)) : ℕ) : ZMod (N ^ (s + 2))) := by
            rw [← h]
        _ = ((u % N ^ (s + 1) : ℕ) : ZMod (N ^ (s + 2))) +
              ((u / N ^ (s + 1) : ℕ) : ZMod (N ^ (s + 2))) *
                (N : ZMod (N ^ (s + 2))) ^ (s + 1) := by
            push_cast
            ring
    rw [pow_succ N s, pow_mul, pow_mul, ← Nat.cast_pow a, ← Nat.cast_pow (a % N)]
    rw [hdiv (a ^ (N ^ s)), hdiv ((a % N) ^ (N ^ s)), hmod]
    rw [add_mul_pow_self_eq N (s + 1) (Nat.succ_pos s),
      add_mul_pow_self_eq N (s + 1) (Nat.succ_pos s)]

/-- Euler's theorem in `ZMod (N ^ (s + 1))`: for `r` coprime to `N`,
`r ^ (N ^ s * φ(N)) = 1` in `ZMod (N ^ (s + 1))`. -/
theorem natCast_pow_pow_mul_totient {N r : ℕ} (s : ℕ) (hr : r.Coprime N) :
    (r : ZMod (N ^ (s + 1))) ^ (N ^ s * N.totient) = 1 := by
  have hcop : r.Coprime (N ^ (s + 1)) := hr.pow_right (s + 1)
  have hu := ZMod.pow_totient (ZMod.unitOfCoprime r hcop)
  have hval := congrArg Units.val hu
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, totient_pow_succ] at hval
  exact hval

/-- Binomial lifting step for odd `N` and `1 ≤ j`:
`(1 + c * N ^ j) ^ N = 1 + c * N ^ (j + 1)` in `ZMod (N ^ (j + 2))`. -/
private theorem one_add_mul_pow_self_zmod {N : ℕ} (hodd : Odd N) {j : ℕ} (hj : 1 ≤ j) (c : ℕ) :
    (1 + (c : ZMod (N ^ (j + 2))) * (N : ZMod (N ^ (j + 2))) ^ j) ^ N =
      1 + (c : ZMod (N ^ (j + 2))) * (N : ZMod (N ^ (j + 2))) ^ (j + 1) := by
  obtain ⟨t, rfl⟩ := hodd
  cases t with
  | zero =>
    simp
  | succ t =>
    set N' : ℕ := 2 * (t + 1) + 1
    set x : ZMod (N' ^ (j + 2)) := (c : ZMod (N' ^ (j + 2))) * (N' : ZMod (N' ^ (j + 2))) ^ j
    rw [add_comm (1 : ZMod (N' ^ (j + 2))) x, add_pow x 1 N', Finset.sum_range_succ']
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
    have hrange1 : Finset.range N' = Finset.range ((2 * t + 2) + 1) := by
      congr 1
    rw [hrange1, Finset.sum_range_succ']
    simp only [one_pow, mul_one]
    have hterm1 :
        x ^ (0 + 1) * ((N'.choose (0 + 1) : ℕ) : ZMod (N' ^ (j + 2))) =
          (c : ZMod (N' ^ (j + 2))) * (N' : ZMod (N' ^ (j + 2))) ^ (j + 1) := by
      rw [zero_add, pow_one, Nat.choose_one_right]
      simp only [x, pow_succ]
      ring
    have hrange2 : Finset.range (2 * t + 2) = Finset.range ((2 * t + 1) + 1) := by
      congr 1
    rw [hrange2, Finset.sum_range_succ']
    have hterm2 :
        x ^ (0 + 1 + 1) * ((N'.choose (0 + 1 + 1) : ℕ) : ZMod (N' ^ (j + 2))) = 0 := by
      have hchoose : N'.choose 2 = N' * (t + 1) := by
        rw [Nat.choose_two_right]
        have hsub : N' - 1 = 2 * (t + 1) := by omega
        rw [hsub]
        have : N' * (2 * (t + 1)) = 2 * (N' * (t + 1)) := by ring
        rw [this, Nat.mul_div_right _ (by omega)]
      rw [show (0 + 1 + 1 : ℕ) = 2 from rfl, hchoose]
      simp only [x, mul_pow, ← pow_mul, Nat.cast_mul]
      have hle : j + 2 ≤ j * 2 + 1 := by omega
      have hpow0 : (N' : ZMod (N' ^ (j + 2))) ^ (j * 2) * (N' : ZMod (N' ^ (j + 2))) = 0 := by
        rw [← pow_succ]
        exact natCast_pow_eq_zero_of_le N' hle
      calc
        (c : ZMod (N' ^ (j + 2))) ^ 2 * (N' : ZMod (N' ^ (j + 2))) ^ (j * 2) *
            ((N' : ZMod (N' ^ (j + 2))) * ((t + 1 : ℕ) : ZMod (N' ^ (j + 2))))
          = (c : ZMod (N' ^ (j + 2))) ^ 2 * ((t + 1 : ℕ) : ZMod (N' ^ (j + 2))) *
              ((N' : ZMod (N' ^ (j + 2))) ^ (j * 2) * (N' : ZMod (N' ^ (j + 2)))) := by ring
        _ = 0 := by rw [hpow0, mul_zero]
    have htail :
        ∑ k ∈ Finset.range (2 * t + 1),
            x ^ (k + 1 + 1 + 1) * ((N'.choose (k + 1 + 1 + 1) : ℕ) : ZMod (N' ^ (j + 2))) =
          0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [x, mul_pow, ← pow_mul]
      have hle : j + 2 ≤ j * (k + 1 + 1 + 1) := by nlinarith
      rw [natCast_pow_eq_zero_of_le N' hle, mul_zero, zero_mul]
    rw [htail, hterm2, zero_add, zero_add, hterm1]
    ring

/-- Key Damgård–Jurik power identity: for odd `N > 1` and every `j : ℕ`,
`(1 + N) ^ (N ^ j) = 1 + N ^ (j + 1)` in `ZMod (N ^ (j + 2))`. -/
theorem one_add_pow_pow_zmod {N : ℕ} (hodd : Odd N) (hN : 1 < N) (j : ℕ) :
    (1 + (N : ZMod (N ^ (j + 2)))) ^ (N ^ j) = 1 + (N : ZMod (N ^ (j + 2))) ^ (j + 1) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have hmod : (1 + N) ^ (N ^ j) % N ^ (j + 2) = 1 + N ^ (j + 1) := by
      have hcast : (((1 + N) ^ (N ^ j) : ℕ) : ZMod (N ^ (j + 2))) =
          ((1 + N ^ (j + 1) : ℕ) : ZMod (N ^ (j + 2))) := by
        simpa [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using ih
      have hmeq := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
      have hlt : 1 + N ^ (j + 1) < N ^ (j + 2) := by
        have hpow_ge : 2 ≤ N ^ (j + 1) := by
          calc
            2 ≤ N := hN
            _ = N ^ 1 := (pow_one N).symm
            _ ≤ N ^ (j + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos j)
        have hmul : N ^ (j + 2) = N * N ^ (j + 1) := by rw [pow_succ']
        nlinarith
      rwa [Nat.mod_eq_of_lt hlt] at hmeq
    set q : ℕ := (1 + N) ^ (N ^ j) / N ^ (j + 2)
    have hnat : (1 + N) ^ (N ^ j) = 1 + (1 + q * N) * N ^ (j + 1) := by
      have hdiv := (Nat.mod_add_div ((1 + N) ^ (N ^ j)) (N ^ (j + 2))).symm
      rw [hmod] at hdiv
      have hpow : N ^ (j + 2) = N * N ^ (j + 1) := by rw [pow_succ']
      calc
        (1 + N) ^ (N ^ j) = 1 + N ^ (j + 1) + N ^ (j + 2) * q := hdiv
        _ = 1 + N ^ (j + 1) + (N * N ^ (j + 1)) * q := by rw [hpow]
        _ = 1 + (1 + q * N) * N ^ (j + 1) := by ring
    have hcast_step :
        (1 + (N : ZMod (N ^ (j + 3)))) ^ (N ^ j) =
          1 + ((1 + q * N : ℕ) : ZMod (N ^ (j + 3))) * (N : ZMod (N ^ (j + 3))) ^ (j + 1) := by
      calc
        (1 + (N : ZMod (N ^ (j + 3)))) ^ (N ^ j)
          = (((1 + N) ^ (N ^ j) : ℕ) : ZMod (N ^ (j + 3))) := by push_cast; rfl
        _ = ((1 + (1 + q * N) * N ^ (j + 1) : ℕ) : ZMod (N ^ (j + 3))) := by rw [hnat]
        _ = 1 + ((1 + q * N : ℕ) : ZMod (N ^ (j + 3))) *
              (N : ZMod (N ^ (j + 3))) ^ (j + 1) := by push_cast; ring
    rw [pow_succ N j, pow_mul, hcast_step,
      one_add_mul_pow_self_zmod hodd (Nat.succ_pos j) (1 + q * N)]
    have hzero : (N : ZMod (N ^ (j + 3))) ^ (j + 3) = 0 :=
      natCast_pow_eq_zero_of_le N le_rfl
    push_cast
    calc
      1 + (1 + (q : ZMod (N ^ (j + 3))) * (N : ZMod (N ^ (j + 3)))) *
            (N : ZMod (N ^ (j + 3))) ^ (j + 2)
        = 1 + (N : ZMod (N ^ (j + 3))) ^ (j + 2) +
            (q : ZMod (N ^ (j + 3))) * (N : ZMod (N ^ (j + 3))) ^ (j + 3) := by
          rw [pow_succ _ (j + 2)]; ring
      _ = 1 + (N : ZMod (N ^ (j + 3))) ^ (j + 2) := by rw [hzero, mul_zero, add_zero]

/-- Raising `(1 + N) ^ (N ^ j)` to the `q`-th power modulo `N ^ (j + 2)` yields
`1 + q * N ^ (j + 1)`. -/
theorem one_add_pow_pow_pow_zmod {N : ℕ} (hodd : Odd N) (hN : 1 < N) (j q : ℕ) :
    ((1 + (N : ZMod (N ^ (j + 2)))) ^ (N ^ j)) ^ q =
      1 + (q : ZMod (N ^ (j + 2))) * (N : ZMod (N ^ (j + 2))) ^ (j + 1) := by
  rw [one_add_pow_pow_zmod hodd hN j]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ _ q, ih]
    have hsq : (N : ZMod (N ^ (j + 2))) ^ (j + 1) * (N : ZMod (N ^ (j + 2))) ^ (j + 1) = 0 := by
      rw [← pow_add]
      exact natCast_pow_eq_zero_of_le N (by omega)
    calc
      (1 + (q : ZMod (N ^ (j + 2))) * (N : ZMod (N ^ (j + 2))) ^ (j + 1)) *
          (1 + (N : ZMod (N ^ (j + 2))) ^ (j + 1))
        = 1 + ((q : ZMod (N ^ (j + 2))) + 1) * (N : ZMod (N ^ (j + 2))) ^ (j + 1) +
            (q : ZMod (N ^ (j + 2))) *
              ((N : ZMod (N ^ (j + 2))) ^ (j + 1) * (N : ZMod (N ^ (j + 2))) ^ (j + 1)) := by ring
      _ = 1 + ((q + 1 : ℕ) : ZMod (N ^ (j + 2))) * (N : ZMod (N ^ (j + 2))) ^ (j + 1) := by
          rw [hsq, mul_zero, add_zero]
          push_cast
          ring

/-- Order bound for `1 + N`: for odd `N > 1` and any `s : ℕ`,
`(1 + N) ^ (N ^ s) = 1` in `ZMod (N ^ (s + 1))`. -/
theorem one_add_pow_pow_eq_one {N : ℕ} (hodd : Odd N) (hN : 1 < N) (s : ℕ) :
    (1 + (N : ZMod (N ^ (s + 1)))) ^ (N ^ s) = 1 := by
  cases s with
  | zero =>
    rw [pow_zero N, pow_one (1 + (N : ZMod (N ^ 1)))]
    have hN0 : (N : ZMod (N ^ 1)) = 0 := by
      simpa [pow_one] using natCast_pow_eq_zero_of_le N (m := 1) (k := 1) le_rfl
    rw [hN0, add_zero]
  | succ j =>
    rw [pow_succ N j, pow_mul, one_add_pow_pow_pow_zmod hodd hN j N]
    have hzero : (N : ZMod (N ^ (j + 2))) * (N : ZMod (N ^ (j + 2))) ^ (j + 1) = 0 := by
      rw [← pow_succ']
      exact natCast_pow_eq_zero_of_le N le_rfl
    rw [hzero, add_zero]

/-! ### Iterative Hensel Discrete Logarithm and Damgård–Jurik Decryption -/

/-- One step of the iterative Hensel discrete logarithm modulo `N ^ (s + 1)`: given `a` with
`a ≡ log (mod N ^ j)`, extracts the next base-`N` digit via
`(x * (1 + N) ^ (N ^ s - a)) mod N ^ (j + 2)`. -/
def djLogStep (N s : ℕ) (x : ZMod (N ^ (s + 1))) (a j : ℕ) : ℕ :=
  a +
    (((x * (1 + (N : ZMod (N ^ (s + 1)))) ^ (N ^ s - a % N ^ s)).val % N ^ (j + 2) - 1) /
      N ^ (j + 1) % N) * N ^ j

/-- Auxiliary recursion computing the first `j` base-`N` digits of `log_{1+N}(x)` in
`ZMod (N ^ (s + 1))`. -/
def djLogAux (N s : ℕ) (x : ZMod (N ^ (s + 1))) : ℕ → ℕ
  | 0 => 0
  | j + 1 => djLogStep N s x (djLogAux N s x j) j

/-- The Damgård–Jurik discrete logarithm `L_s : ZMod (N ^ (s + 1)) → ZMod (N ^ s)` inverting
`a ↦ (1 + N) ^ a` (`main.tex:307`). -/
def djLogOneAdd (N s : ℕ) (x : ZMod (N ^ (s + 1))) : ZMod (N ^ s) :=
  (djLogAux N s x s : ZMod (N ^ s))

/-- Value of `1 + q * N ^ (j + 1)` in `ZMod (N ^ (j + 2))` for `1 < N`. -/
private theorem val_one_add_mul_pow {N : ℕ} (hN : 1 < N) (j q : ℕ) :
    (1 + (q : ZMod (N ^ (j + 2))) * (N : ZMod (N ^ (j + 2))) ^ (j + 1)).val =
      1 + q % N * N ^ (j + 1) := by
  have hlt : 1 + q % N * N ^ (j + 1) < N ^ (j + 2) := by
    have hqle : q % N ≤ N - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt q (by omega))
    have hpow_ge : 2 ≤ N ^ (j + 1) := by
      calc
        2 ≤ N := hN
        _ = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ (j + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos j)
    have hmul : N ^ (j + 2) = N * N ^ (j + 1) := by rw [pow_succ']
    have h1 : q % N * N ^ (j + 1) ≤ (N - 1) * N ^ (j + 1) := Nat.mul_le_mul_right _ hqle
    have h2 : (N - 1) * N ^ (j + 1) + N ^ (j + 1) = N * N ^ (j + 1) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hcast :
      1 + (q : ZMod (N ^ (j + 2))) * (N : ZMod (N ^ (j + 2))) ^ (j + 1) =
        ((1 + q % N * N ^ (j + 1) : ℕ) : ZMod (N ^ (j + 2))) := by
    have hdiv := (Nat.mod_add_div q N).symm
    have hzero : (N : ZMod (N ^ (j + 2))) ^ (j + 2) = 0 :=
      natCast_pow_eq_zero_of_le N le_rfl
    calc
      1 + (q : ZMod (N ^ (j + 2))) * (N : ZMod (N ^ (j + 2))) ^ (j + 1)
        = 1 + ((q % N + N * (q / N) : ℕ) : ZMod (N ^ (j + 2))) *
            (N : ZMod (N ^ (j + 2))) ^ (j + 1) := by rw [← hdiv]
      _ = 1 + ((q % N : ℕ) : ZMod (N ^ (j + 2))) * (N : ZMod (N ^ (j + 2))) ^ (j + 1) +
            ((q / N : ℕ) : ZMod (N ^ (j + 2))) * (N : ZMod (N ^ (j + 2))) ^ (j + 2) := by
          push_cast
          rw [pow_succ']
          ring
      _ = ((1 + q % N * N ^ (j + 1) : ℕ) : ZMod (N ^ (j + 2))) := by
          rw [hzero, mul_zero, add_zero]
          push_cast
          ring
  rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- Inductive invariant for `djLogAux`: after `j ≤ s` iterations, `djLogAux` recovers
`a % N ^ j`. -/
private theorem djLogAux_oneAdd_pow {N s : ℕ} (hodd : Odd N) (hN : 1 < N) (a : ℕ) :
    ∀ j ≤ s, djLogAux N s ((1 + (N : ZMod (N ^ (s + 1)))) ^ a) j = a % N ^ j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [djLogAux, Nat.mod_one]
  | succ j ih =>
    intro hj
    have hjle : j ≤ s := Nat.le_of_succ_le hj
    rw [djLogAux, ih hjle]
    unfold djLogStep
    set a' : ℕ := a % N ^ s
    set aⱼ : ℕ := a % N ^ j
    have ha_pow : (1 + (N : ZMod (N ^ (s + 1)))) ^ a = (1 + (N : ZMod (N ^ (s + 1)))) ^ a' := by
      conv_lhs => rw [← Nat.mod_add_div a (N ^ s)]
      rw [pow_add _ (a % N ^ s), pow_mul _ (N ^ s), one_add_pow_pow_eq_one hodd hN s,
        one_pow, mul_one]
    have hdvd_js : N ^ j ∣ N ^ s := pow_dvd_pow N hjle
    have haⱼ_eq : aⱼ = a' % N ^ j := (Nat.mod_mod_of_dvd a hdvd_js).symm
    have haⱼ_lt_s : aⱼ < N ^ s := by
      have hlt : aⱼ < N ^ j := Nat.mod_lt a (pow_pos (by omega) j)
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hjle)
    have haⱼ_le_a' : aⱼ ≤ a' := by
      rw [haⱼ_eq]
      exact Nat.mod_le a' (N ^ j)
    set q : ℕ := (a' - aⱼ) / N ^ j
    have hq_mul : q * N ^ j = a' - aⱼ := by
      have hd : N ^ j ∣ a' - aⱼ := by
        rw [haⱼ_eq]
        exact Nat.dvd_sub_mod a'
      exact Nat.div_mul_cancel hd
    have hy_eq :
        (1 + (N : ZMod (N ^ (s + 1)))) ^ a *
            (1 + (N : ZMod (N ^ (s + 1)))) ^ (N ^ s - aⱼ % N ^ s) =
          ((1 + (N : ZMod (N ^ (s + 1)))) ^ (N ^ j)) ^ q := by
      rw [ha_pow, Nat.mod_eq_of_lt haⱼ_lt_s, ← pow_add, ← pow_mul]
      have hexp : a' + (N ^ s - aⱼ) = N ^ s + N ^ j * q := by
        have : N ^ j * q = a' - aⱼ := by rw [mul_comm, hq_mul]
        omega
      rw [hexp, pow_add _ (N ^ s), one_add_pow_pow_eq_one hodd hN s, one_mul]
    rw [hy_eq]
    have hdvd2 : N ^ (j + 2) ∣ N ^ (s + 1) := pow_dvd_pow N (by omega)
    have hval_mod :
        (((1 + (N : ZMod (N ^ (s + 1)))) ^ (N ^ j)) ^ q).val % N ^ (j + 2) =
          1 + q % N * N ^ (j + 1) := by
      have hcast_eq :
          ((((((1 + (N : ZMod (N ^ (s + 1)))) ^ (N ^ j)) ^ q).val : ℕ) :
              ZMod (N ^ (j + 2)))) =
            ((1 + (N : ZMod (N ^ (j + 2)))) ^ (N ^ j)) ^ q := by
        have h1 : ZMod.castHom hdvd2 (ZMod (N ^ (j + 2)))
            (((1 + (N : ZMod (N ^ (s + 1)))) ^ (N ^ j)) ^ q) =
            ((1 + (N : ZMod (N ^ (j + 2)))) ^ (N ^ j)) ^ q := by
          simp only [map_pow, map_add, map_one, map_natCast]
        have h2 : ZMod.castHom hdvd2 (ZMod (N ^ (j + 2)))
            (((1 + (N : ZMod (N ^ (s + 1)))) ^ (N ^ j)) ^ q) =
            ((((((1 + (N : ZMod (N ^ (s + 1)))) ^ (N ^ j)) ^ q).val : ℕ) :
              ZMod (N ^ (j + 2)))) := by
          have : NeZero (N ^ (s + 1)) := ⟨pow_ne_zero (s + 1) (by omega)⟩
          rw [ZMod.castHom_apply, ZMod.cast_eq_val]
        exact h2.symm.trans h1
      have hval := congrArg ZMod.val hcast_eq
      rw [ZMod.val_natCast, one_add_pow_pow_pow_zmod hodd hN j q,
        val_one_add_mul_pow hN j q] at hval
      exact hval
    rw [hval_mod, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (pow_pos (by omega) (j + 1)),
      Nat.mod_mod]
    have ha'_decomp : a' = aⱼ + q % N * N ^ j + (q / N) * N ^ (j + 1) := by
      have hqdiv := (Nat.mod_add_div q N).symm
      have hpow : N ^ (j + 1) = N * N ^ j := by rw [pow_succ']
      calc
        a' = aⱼ + (a' - aⱼ) := (Nat.add_sub_of_le haⱼ_le_a').symm
        _ = aⱼ + q * N ^ j := by rw [hq_mul]
        _ = aⱼ + (q % N + N * (q / N)) * N ^ j := by rw [← hqdiv]
        _ = aⱼ + q % N * N ^ j + (q / N) * (N * N ^ j) := by ring
        _ = aⱼ + q % N * N ^ j + (q / N) * N ^ (j + 1) := by rw [← hpow]
    have hlt_next : aⱼ + q % N * N ^ j < N ^ (j + 1) := by
      have haⱼ_lt : aⱼ < N ^ j := Nat.mod_lt a (pow_pos (by omega) j)
      have hqle : q % N ≤ N - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt q (by omega))
      have h1 : q % N * N ^ j ≤ (N - 1) * N ^ j := Nat.mul_le_mul_right _ hqle
      have h2 : (N - 1) * N ^ j + N ^ j = N * N ^ j := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      have hpow : N ^ (j + 1) = N * N ^ j := by rw [pow_succ']
      omega
    have hmod_next : a' % N ^ (j + 1) = aⱼ + q % N * N ^ j := by
      rw [ha'_decomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_next]
    have hdvd_next : N ^ (j + 1) ∣ N ^ s := pow_dvd_pow N hj
    rw [← hmod_next]
    exact Nat.mod_mod_of_dvd a hdvd_next

/-- `djLogOneAdd` inverts `a ↦ (1 + N) ^ a` modulo `N ^ s` for every `s : ℕ` and odd `N > 1`. -/
theorem djLogOneAdd_oneAdd_pow {N s : ℕ} (hodd : Odd N) (hN : 1 < N) (a : ℕ) :
    djLogOneAdd N s ((1 + (N : ZMod (N ^ (s + 1)))) ^ a) = (a : ZMod (N ^ s)) := by
  rw [djLogOneAdd, djLogAux_oneAdd_pow hodd hN a s le_rfl, ZMod.natCast_mod]

/-! ### Damgård–Jurik Group Decomposition and `AdditivePHE` Instantiation -/

/-- The unit `1 + N` in `(ZMod (N ^ (s + 1)))ˣ` for odd `N > 1`. -/
def djOneAddUnit (N s : ℕ) (hodd : Odd N) (hN : 1 < N) : (ZMod (N ^ (s + 1)))ˣ :=
  Units.ofPowEqOne (1 + (N : ZMod (N ^ (s + 1)))) (N ^ s) (one_add_pow_pow_eq_one hodd hN s)
    (pow_ne_zero s (by omega))

/-- The underlying value of `djOneAddUnit N s` in `ZMod (N ^ (s + 1))` is `1 + N`. -/
@[simp]
theorem coe_djOneAddUnit (N s : ℕ) (hodd : Odd N) (hN : 1 < N) :
    (djOneAddUnit N s hodd hN : ZMod (N ^ (s + 1))) = 1 + N := by
  rfl

/-- `(djOneAddUnit N s) ^ (N ^ s) = 1`. -/
private theorem djOneAddUnit_pow_self (N s : ℕ) (hodd : Odd N) (hN : 1 < N) :
    djOneAddUnit N s hodd hN ^ (N ^ s) = 1 :=
  Units.pow_ofPowEqOne _ _

/-- `a ↦ (1 + N) ^ a` as a group homomorphism
`Multiplicative (ZMod (N ^ s)) →* (ZMod (N ^ (s + 1)))ˣ`. -/
def djOneAddPowHom (N s : ℕ) (hodd : Odd N) (hN : 1 < N) :
    Multiplicative (ZMod (N ^ s)) →* (ZMod (N ^ (s + 1)))ˣ where
  toFun a := djOneAddUnit N s hodd hN ^ (Multiplicative.toAdd a).val
  map_one' := by
    have : NeZero (N ^ s) := ⟨pow_ne_zero s (by omega)⟩
    simp
  map_mul' a b := by
    have : NeZero (N ^ s) := ⟨pow_ne_zero s (by omega)⟩
    simp only [toAdd_mul, ZMod.val_add]
    rw [← pow_eq_pow_mod _ (djOneAddUnit_pow_self N s hodd hN),
      pow_add (djOneAddUnit N s hodd hN)]

/-- Lifting a unit from `(ZMod N)ˣ` to `(ZMod (N ^ (s + 1)))ˣ` via its least representative. -/
def djLiftUnit (N s : ℕ) (b : (ZMod N)ˣ) : (ZMod (N ^ (s + 1)))ˣ :=
  ZMod.unitOfCoprime (b : ZMod N).val (Nat.Coprime.pow_right (s + 1) (ZMod.val_coe_unit_coprime b))

/-- `b ↦ b ^ (N ^ s)` as a group homomorphism `(ZMod N)ˣ →* (ZMod (N ^ (s + 1)))ˣ`. -/
def djPowSelfHom (N s : ℕ) : (ZMod N)ˣ →* (ZMod (N ^ (s + 1)))ˣ where
  toFun b := djLiftUnit N s b ^ (N ^ s)
  map_one' := by
    ext
    simp only [djLiftUnit, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one,
      ZMod.val_one_eq_one_mod]
    rw [← natCast_pow_pow_mod, Nat.cast_one, one_pow]
  map_mul' a b := by
    ext
    simp only [djLiftUnit, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_mul,
      ZMod.val_mul]
    rw [← natCast_pow_pow_mod, Nat.cast_mul, mul_pow]

/-- **Damgård–Jurik decryption** (`main.tex:307`): raises `c` to `t = φ(N)`, applies `djLogOneAdd`,
and multiplies by `t⁻¹` modulo `N ^ s`. -/
def damgardJurikDecrypt (N s t : ℕ) (c : (ZMod (N ^ (s + 1)))ˣ) : ZMod (N ^ s) :=
  djLogOneAdd N s ↑(c ^ t) * (t : ZMod (N ^ s))⁻¹

/-- Decryption inverts `(a, r) ↦ (1 + N) ^ a * r ^ (N ^ s)` in its first argument and discards
the randomness `r` (`main.tex:307`). -/
theorem damgardJurikDecrypt_oneAddPowHom_mul {N s : ℕ} (hN : 2 < N) (hcop : N.Coprime N.totient)
    (a : Multiplicative (ZMod (N ^ s))) (r : (ZMod N)ˣ) :
    damgardJurikDecrypt N s N.totient
        (djOneAddPowHom N s (odd_of_two_lt_of_coprime_totient hN hcop) (by omega) a *
          djPowSelfHom N s r) =
      Multiplicative.toAdd a := by
  have hodd := odd_of_two_lt_of_coprime_totient hN hcop
  have hN1 : 1 < N := by omega
  have hr : djPowSelfHom N s r ^ N.totient = 1 := by
    rw [← map_pow, ZMod.pow_totient, map_one]
  have hval :
      ((djOneAddPowHom N s hodd hN1 a ^ N.totient : (ZMod (N ^ (s + 1)))ˣ) :
          ZMod (N ^ (s + 1))) =
        (1 + (N : ZMod (N ^ (s + 1)))) ^ ((Multiplicative.toAdd a).val * N.totient) := by
    simp only [djOneAddPowHom, MonoidHom.coe_mk, OneHom.coe_mk, ← pow_mul,
      Units.val_pow_eq_pow_val, coe_djOneAddUnit]
  have : NeZero (N ^ s) := ⟨pow_ne_zero s (by omega)⟩
  rw [damgardJurikDecrypt, mul_pow, hr, mul_one, hval, djLogOneAdd_oneAdd_pow hodd hN1]
  push_cast
  rw [ZMod.natCast_zmod_val, mul_assoc]
  have hcopS : N.totient.Coprime (N ^ s) := hcop.symm.pow_right s
  rw [ZMod.coe_mul_inv_eq_one N.totient hcopS, mul_one]

/-- Group isomorphism `Multiplicative (ZMod (N ^ s)) × (ZMod N)ˣ ≃* (ZMod (N ^ (s + 1)))ˣ`
underlying Damgård–Jurik when `2 < N` and `gcd(N, φ(N)) = 1`. -/
theorem bijective_djCoprod {N s : ℕ} (hN : 2 < N) (hcop : N.Coprime N.totient) :
    Function.Bijective
      ((djOneAddPowHom N s (odd_of_two_lt_of_coprime_totient hN hcop) (by omega)).coprod
        (djPowSelfHom N s)) := by
  have hodd := odd_of_two_lt_of_coprime_totient hN hcop
  have hN1 : 1 < N := by omega
  have : NeZero N := ⟨by omega⟩
  have : NeZero (N ^ s) := ⟨pow_ne_zero s (by omega)⟩
  have : NeZero (N ^ (s + 1)) := ⟨pow_ne_zero (s + 1) (by omega)⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨(injective_iff_map_eq_one _).mpr ?_, ?_⟩
  · rintro ⟨a, b⟩ hab
    have hval := congrArg Units.val hab
    simp only [MonoidHom.coprod_apply, djOneAddPowHom, djPowSelfHom, djLiftUnit,
      MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, Units.val_pow_eq_pow_val, coe_djOneAddUnit,
      ZMod.coe_unitOfCoprime, Units.val_one] at hval
    have hcast := congrArg (ZMod.castHom (dvd_pow_self N (Nat.succ_ne_zero s)) (ZMod N)) hval
    simp only [map_mul, map_pow, map_add, map_one, map_natCast, ZMod.natCast_self, add_zero,
      one_pow, one_mul, ZMod.natCast_zmod_val] at hcast
    have hbNs : b ^ (N ^ s) = 1 := Units.ext (by simpa using hcast)
    have hcopS : (N ^ s).Coprime N.totient := hcop.pow_left s
    obtain rfl : b = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcopS
      (orderOf_dvd_of_pow_eq_one hbNs) (ZMod.card_units_eq_totient N ▸ orderOf_dvd_card))
    have hpow : (1 + (N : ZMod (N ^ (s + 1)))) ^ (Multiplicative.toAdd a).val = 1 := by
      simpa only [MonoidHom.coprod_apply, map_one, mul_one, djOneAddPowHom, MonoidHom.coe_mk,
        OneHom.coe_mk, Units.val_pow_eq_pow_val, coe_djOneAddUnit, Units.val_one] using
        congrArg Units.val hab
    have hlog := congrArg (djLogOneAdd N s) hpow
    rw [djLogOneAdd_oneAdd_pow hodd hN1, ZMod.natCast_zmod_val] at hlog
    have hlog1 : djLogOneAdd N s 1 = 0 := by
      simpa [pow_zero] using djLogOneAdd_oneAdd_pow (s := s) hodd hN1 0
    rw [hlog1] at hlog
    have ha1 : a = 1 := by
      simpa using congrArg Multiplicative.ofAdd hlog
    simp [ha1]
  · rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
      totient_pow_succ, Fintype.card_congr Multiplicative.toAdd, ZMod.card]

/-- Every unit in `(ZMod (N ^ (s + 1)))ˣ` decomposes as `(1 + N) ^ m * r ^ (N ^ s)`. -/
private theorem exists_dj_decomp {N s : ℕ} (hN : 2 < N) (hcop : N.Coprime N.totient)
    (c : (ZMod (N ^ (s + 1)))ˣ) :
    ∃ (m : ZMod (N ^ s)) (r : (ZMod N)ˣ),
      c = djOneAddPowHom N s (odd_of_two_lt_of_coprime_totient hN hcop) (by omega) (.ofAdd m) *
        djPowSelfHom N s r := by
  obtain ⟨⟨a, r⟩, h⟩ := (bijective_djCoprod (s := s) hN hcop).surjective c
  refine ⟨Multiplicative.toAdd a, r, ?_⟩
  rw [← h]
  rfl

/-- `damgardJurikDecrypt` is an additive homomorphism on all units `(ZMod (N ^ (s + 1)))ˣ`. -/
theorem damgardJurikDecrypt_mul {N s : ℕ} (hN : 2 < N) (hcop : N.Coprime N.totient)
    (c₁ c₂ : (ZMod (N ^ (s + 1)))ˣ) :
    damgardJurikDecrypt N s N.totient (c₁ * c₂) =
      damgardJurikDecrypt N s N.totient c₁ + damgardJurikDecrypt N s N.totient c₂ := by
  obtain ⟨m₁, r₁, rfl⟩ := exists_dj_decomp (s := s) hN hcop c₁
  obtain ⟨m₂, r₂, rfl⟩ := exists_dj_decomp (s := s) hN hcop c₂
  rw [damgardJurikDecrypt_oneAddPowHom_mul hN hcop, damgardJurikDecrypt_oneAddPowHom_mul hN hcop,
    mul_mul_mul_comm, ← map_mul (djOneAddPowHom N s _ _), ← map_mul (djPowSelfHom N s),
    damgardJurikDecrypt_oneAddPowHom_mul hN hcop]
  rfl

/-- `damgardJurikDecrypt` respects scalar multiplication by `k : ZMod (N ^ s)` on all units. -/
theorem damgardJurikDecrypt_pow {N s : ℕ} (hN : 2 < N) (hcop : N.Coprime N.totient)
    (k : ZMod (N ^ s)) (c : (ZMod (N ^ (s + 1)))ˣ) :
    damgardJurikDecrypt N s N.totient (c ^ k.val) =
      k * damgardJurikDecrypt N s N.totient c := by
  have : NeZero (N ^ s) := ⟨pow_ne_zero s (by omega)⟩
  obtain ⟨m, r, rfl⟩ := exists_dj_decomp (s := s) hN hcop c
  rw [damgardJurikDecrypt_oneAddPowHom_mul hN hcop, mul_pow, ← map_pow (djOneAddPowHom N s _ _),
    ← map_pow (djPowSelfHom N s), damgardJurikDecrypt_oneAddPowHom_mul hN hcop]
  simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- `damgardJurikDecrypt` respects signed `ℤ`-exponentiation on all units. -/
theorem damgardJurikDecrypt_zpow {N s : ℕ} (hN : 2 < N) (hcop : N.Coprime N.totient)
    (k : ℤ) (c : (ZMod (N ^ (s + 1)))ˣ) :
    damgardJurikDecrypt N s N.totient (c ^ k) =
      (k : ZMod (N ^ s)) * damgardJurikDecrypt N s N.totient c := by
  obtain ⟨m, r, rfl⟩ := exists_dj_decomp (s := s) hN hcop c
  rw [damgardJurikDecrypt_oneAddPowHom_mul hN hcop, mul_zpow, ← map_zpow (djOneAddPowHom N s _ _),
    ← map_zpow (djPowSelfHom N s), damgardJurikDecrypt_oneAddPowHom_mul hN hcop]
  simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]

/-- The Damgård–Jurik cryptosystem as an `AdditivePHE` over `ZMod (N ^ s)` for any `2 < N` with
`gcd(N, φ(N)) = 1` and any expansion parameter `s : ℕ`. -/
def damgardJurikAdditivePHE (N s : ℕ) (hN : 2 < N) (hcop : N.Coprime N.totient) :
    AdditivePHE (ZMod (N ^ s)) (ZMod N)ˣ (ZMod (N ^ (s + 1)))ˣ where
  enc m r :=
    djOneAddPowHom N s (odd_of_two_lt_of_coprime_totient hN hcop) (by omega) (.ofAdd m) *
      djPowSelfHom N s r
  dec := damgardJurikDecrypt N s N.totient
  cAdd := (· * ·)
  cSmul k c := c ^ k.val
  dec_enc m r := damgardJurikDecrypt_oneAddPowHom_mul hN hcop (.ofAdd m) r
  dec_cAdd := damgardJurikDecrypt_mul hN hcop
  dec_cSmul := damgardJurikDecrypt_pow hN hcop

/-- Homomorphic addition in `damgardJurikAdditivePHE` is ciphertext multiplication. -/
@[simp]
theorem damgardJurikAdditivePHE_cAdd (N s : ℕ) (hN : 2 < N) (hcop : N.Coprime N.totient)
    (c₁ c₂ : (ZMod (N ^ (s + 1)))ˣ) :
    (damgardJurikAdditivePHE N s hN hcop).cAdd c₁ c₂ = c₁ * c₂ := by
  rfl

/-- Homomorphic scalar multiplication in `damgardJurikAdditivePHE` is ciphertext exponentiation. -/
@[simp]
theorem damgardJurikAdditivePHE_cSmul (N s : ℕ) (hN : 2 < N) (hcop : N.Coprime N.totient)
    (k : ZMod (N ^ s)) (c : (ZMod (N ^ (s + 1)))ˣ) :
    (damgardJurikAdditivePHE N s hN hcop).cSmul k c = c ^ k.val := by
  rfl

/-! ### Non-Vacuity Witness -/

/-- Unconditional non-degenerate witness for Damgård–Jurik at `N = 5 * 7 = 35` and `s = 2`
(plaintext space `ZMod 1225`, ciphertext space `(ZMod 42875)ˣ`). -/
theorem damgardJurik_nonvacuity_witness :
    ∃ (hcop : (35 : ℕ).Coprime (35 : ℕ).totient),
      let S := damgardJurikAdditivePHE 35 2 (by decide) hcop
      let r₁ : (ZMod 35)ˣ := ZMod.unitOfCoprime 2 (by decide)
      let r₂ : (ZMod 35)ˣ := ZMod.unitOfCoprime 3 (by decide)
      S.dec (S.cAdd (S.enc 100 r₁) (S.cSmul 7 (S.enc 150 r₂))) = (1150 : ZMod (35 ^ 2)) := by
  have hcop : (35 : ℕ).Coprime (35 : ℕ).totient := by
    simpa using Cslib.Crypto.Paillier.coprime_totient (p := 5) (q := 7) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  refine ⟨hcop, ?_⟩
  simp only [AdditivePHE.dec_cAdd, AdditivePHE.dec_cSmul, AdditivePHE.dec_enc]
  decide

end Papers.arxiv_2503_05850
