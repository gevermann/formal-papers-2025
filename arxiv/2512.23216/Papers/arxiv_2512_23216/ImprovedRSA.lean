module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Paul, Keshav Sinha, "Multiparty
   Authorization for Secure Data Storage in Cloud Environments using Improved Attribute-Based
   Encryption", arXiv:2512.23216, https://arxiv.org/abs/2512.23216. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import Papers.arxiv_2512_23216.Defs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Improved RSA with Chinese Remainder Theorem Decryption (Section 3.4)

Formalization of Algorithm 3 and Eqs. (16)–(24) of `arXiv:2512.23216`, built directly on
`Cslib.Crypto.RSADesc` (`CslibFrontier.Crypto.Computational.RSATrapdoor`) and Mathlib's
Chinese Remainder Theorem and Euler totient libraries.

## Main results

* **Euler's theorem, prime totient, and Fermat's Little Theorem (Eqs. 16, 20)**:
  `euler_totient_modEq`, `totient_prime_eq_mul_one_sub_inv`, `fermat_little_modEq`.
* **General CRT existence and uniqueness (Eqs. 17–19 repaired)**:
  `crt_finset_exists_unique` (plus `crt_eq18_modulus_counterexample` and
  `crt_line302_inverse_counterexample` refuting the literal modulus/inverse typos at
  `paper.md:267,302`).
* **Carmichael totient strengthening (Algorithm 3, Step 3)**:
  `carmichael_totient_dvd_euler`, `rsa_pow_mul_modEq_of_carmichael`.
* **CRT-RSA decryption equivalence and recovery (Eqs. 21–24)**:
  `crtDecrypt_eq_rsaInvert_of_odd` and `crtDecrypt_rsaEval_of_odd` (for any odd primes
  `2 < p`, `2 < q` and all messages `m < p * q`), plus `crtDecrypt_eq_rsaInvert_of_coprime`
  (all coprime ciphertexts without odd-prime restriction).
* **Counterexample for `p = 2` (Eqs. 21–22 missing odd-prime guard)**:
  `crtDecrypt_even_prime_counterexample` (`p = 2, q = 5, e = 3, d = 3, m = 2`: `rsaEval` gives
  `8`, `rsaInvert` recovers `2`, whereas Eq. (21)–(23) yields `7 ≠ 2`).
* **Non-degenerate witness**: `improvedRSA_nonvacuity_witness` (`p = 11, q = 13, e = 7, d = 103`,
  testing both coprime `m = 42` and non-coprime `m = 11`).
-/

public section

namespace Papers.arxiv_2512_23216

open Cslib.Crypto

/-! ### Section 3.4.2: Euler's Theorem, Prime Totient, Fermat, and General CRT (Eqs. 16–20) -/

/-- **Euler's theorem (Section 3.4.2, Eq. 16)**: if `gcd(a, n) = 1`, then
`a ^ φ(n) ≡ 1 [MOD n]`. -/
theorem euler_totient_modEq {a n : ℕ} (hcop : Nat.Coprime a n) :
    a ^ Nat.totient n ≡ 1 [MOD n] :=
  Nat.ModEq.pow_totient hcop

/-- **Prime totient identity (Section 3.4.2, Eq. 20)**: for any prime `p`,
`φ(p) = p * (1 - 1 / p)` in `ℚ`. -/
theorem totient_prime_eq_mul_one_sub_inv {p : ℕ} (hp : p.Prime) :
    (Nat.totient p : ℚ) = (p : ℚ) * (1 - 1 / (p : ℚ)) := by
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  field_simp [hp_ne]

/-- **Fermat's Little Theorem (Section 3.4.2, line 282)**: for prime `p` and `gcd(c, p) = 1`,
`c ^ (p - 1) ≡ 1 [MOD p]`. -/
theorem fermat_little_modEq {c p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime c p) :
    c ^ (p - 1) ≡ 1 [MOD p] := by
  simpa only [Nat.totient_prime hp] using Nat.ModEq.pow_totient hcop

/-- **General Chinese Remainder Theorem (Section 3.4.2, Eqs. 17–19 repaired)**: for any finite
family of positive pairwise coprime moduli `s : ι → ℕ` and target residues `a : ι → ℕ`, there
exists a solution `x < ∏ i ∈ t, s i` satisfying `x ≡ a i [MOD s i]` for all `i ∈ t`, and any
two solutions are congruent modulo `∏ i ∈ t, s i`. -/
theorem crt_finset_exists_unique {ι : Type*} (t : Finset ι) (a s : ι → ℕ)
    (hs : ∀ i ∈ t, s i ≠ 0) (hpair : Set.Pairwise (t : Set ι) (Function.onFun Nat.Coprime s)) :
    ∃ x : ℕ, x < ∏ i ∈ t, s i ∧ (∀ i ∈ t, x ≡ a i [MOD s i]) ∧
      ∀ y : ℕ, (∀ i ∈ t, y ≡ a i [MOD s i]) → y ≡ x [MOD ∏ i ∈ t, s i] := by
  classical
  have hprod_pos : 0 < ∏ i ∈ t, s i :=
    Finset.prod_pos fun i hi => Nat.pos_of_ne_zero (hs i hi)
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a s t hs hpair
  refine ⟨k % ∏ i ∈ t, s i, Nat.mod_lt _ hprod_pos, ?_, ?_⟩
  · intro i hi
    have hdvd : s i ∣ ∏ j ∈ t, s j := Finset.dvd_prod_of_mem s hi
    exact (Nat.ModEq.of_dvd hdvd (Nat.mod_modEq k _)).trans (hk i hi)
  · intro y hy
    have hmod_each : ∀ i ∈ t, y ≡ k [MOD s i] := fun i hi => (hy i hi).trans (hk i hi).symm
    have hmod_prod : y ≡ k [MOD ∏ i ∈ t, s i] := by
      clear hprod_pos hk hy
      induction t using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact Nat.modEq_one
      | insert j u hj ih =>
        rw [Finset.prod_insert hj]
        have hcop_prod : Nat.Coprime (s j) (∏ i ∈ u, s i) :=
          Nat.Coprime.prod_right fun i hi =>
            hpair (Finset.mem_insert_self j u) (Finset.mem_insert_of_mem hi)
              (fun hjeq => hj (hjeq ▸ hi))
        have hu_pos : ∀ i ∈ u, s i ≠ 0 := fun i hi => hs i (Finset.mem_insert_of_mem hi)
        have hu_pair : Set.Pairwise (u : Set ι) (Function.onFun Nat.Coprime s) :=
          hpair.mono (Finset.coe_subset.mpr (Finset.subset_insert j u))
        have hu_mod : ∀ i ∈ u, y ≡ k [MOD s i] :=
          fun i hi => hmod_each i (Finset.mem_insert_of_mem hi)
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_prod).mp
          ⟨hmod_each j (Finset.mem_insert_self j u), ih hu_pos hu_pair hu_mod⟩
    exact hmod_prod.trans (Nat.mod_modEq k _).symm

/-- **Counterexample to literal Eq. (18)** (`paper.md:267`): Eq. (18) prints
`X̄_i · N_i ≡ 1 (mod N)` instead of `(mod n_i)`. For pairwise coprime moduli `n₁ = 3, n₂ = 5`
with `N = 15` and `N₁ = N / n₁ = 5`, no integer `x` satisfies `x * 5 ≡ 1 [MOD 15]` (since
`5 ∣ 15` forces `5 ∣ (x * 5) % 15`). -/
theorem crt_eq18_modulus_counterexample :
    ¬ ∃ x : ℕ, x * 5 ≡ 1 [MOD 15] := by
  rintro ⟨x, hx⟩
  have h5 : x * 5 ≡ 1 [MOD 5] := hx.of_dvd (by decide : 5 ∣ 15)
  have h0 : x * 5 ≡ 0 [MOD 5] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left 5 x)
  have h10 : 0 ≡ 1 [MOD 5] := h0.symm.trans h5
  exact absurd h10 (by decide)

/-- **Counterexample to literal line-302 inverse prose** (`paper.md:302`): line 302 writes
"`p⁻¹ = p mod q` and `q⁻¹ = q mod p`", whereas the modular inverse required in Eq. (23) satisfies
`p · p⁻¹ ≡ 1 [MOD q]`. For distinct primes `p = 3, q = 5`, `p * (p % q) = 9 ≡ 4 ≢ 1 [MOD 5]`. -/
theorem crt_line302_inverse_counterexample :
    ¬ (3 * (3 % 5) ≡ 1 [MOD 5]) := by
  decide

/-! ### Section 3.4.1: Carmichael Totient Strengthening (Algorithm 3, Step 3) -/

/-- Carmichael's totient `λ(p * q) = lcm(p - 1, q - 1)` divides Euler's totient
`φ(p * q) = (p - 1) * (q - 1)` (Algorithm 3, Step 3). -/
theorem carmichael_totient_dvd_euler (p q : ℕ) :
    Nat.lcm (p - 1) (q - 1) ∣ (p - 1) * (q - 1) :=
  Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)

private theorem pow_mod_prime_of_modEq_one {p k x : ℕ} (hp : p.Prime)
    (hk : k ≡ 1 [MOD p - 1]) (hkpos : 0 < k) :
    x ^ k ≡ x [MOD p] := by
  by_cases hdiv : p ∣ x
  · rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd (dvd_pow hdiv hkpos.ne'), Nat.mod_eq_zero_of_dvd hdiv]
  · have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]
    have hx0 : (x : ZMod p) ≠ 0 := fun h0 => hdiv ((ZMod.natCast_eq_zero_iff x p).mp h0)
    have hdvd : p - 1 ∣ k - 1 := (Nat.modEq_iff_dvd' hkpos).mp hk.symm
    obtain ⟨m, hm⟩ := hdvd
    have hkeq : k = 1 + (p - 1) * m := by omega
    rw [hkeq, pow_add, pow_one, pow_mul, ZMod.pow_card_sub_one_eq_one hx0, one_pow, mul_one]

/-- **Carmichael-totient RSA round-trip identity (Algorithm 3, Steps 3–6)**: if `p, q` are
distinct primes and `e * d ≡ 1 [MOD lcm(p - 1, q - 1)]` with `0 < e * d`, then
`x ^ (e * d) ≡ x [MOD p * q]` for every `x : ℕ`. -/
theorem rsa_pow_mul_modEq_of_carmichael {p q e d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hed : e * d ≡ 1 [MOD Nat.lcm (p - 1) (q - 1)]) (hpos : 0 < e * d) (x : ℕ) :
    x ^ (e * d) ≡ x [MOD p * q] := by
  rw [← Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).mpr hpq)]
  exact ⟨pow_mod_prime_of_modEq_one hp (hed.of_dvd (Nat.dvd_lcm_left _ _)) hpos,
    pow_mod_prime_of_modEq_one hq (hed.of_dvd (Nat.dvd_lcm_right _ _)) hpos⟩

/-! ### Section 3.4.2: CRT-RSA Decryption Equivalence and Recovery (Eqs. 21–24) -/

private theorem pow_mod_sub_one_modEq_of_pos {p d c : ℕ} (hp : p.Prime)
    (hrem : 0 < d % (p - 1)) :
    c ^ (d % (p - 1)) ≡ c ^ d [MOD p] := by
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    simp [hd0] at hrem
  by_cases hdiv : p ∣ c
  · rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd (dvd_pow hdiv hrem.ne'),
      Nat.mod_eq_zero_of_dvd (dvd_pow hdiv hd_pos.ne')]
  · have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow]
    have hc0 : (c : ZMod p) ≠ 0 := fun h0 => hdiv ((ZMod.natCast_eq_zero_iff c p).mp h0)
    have hdiv_eq : d = (p - 1) * (d / (p - 1)) + d % (p - 1) := (Nat.div_add_mod d (p - 1)).symm
    conv_rhs => rw [hdiv_eq]
    rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hc0, one_pow, one_mul]

private theorem pow_mod_sub_one_modEq_of_coprime {p d c : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime c p) :
    c ^ (d % (p - 1)) ≡ c ^ d [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow]
  have hc0 : (c : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ c := (ZMod.natCast_eq_zero_iff c p).mp h0
    exact hp.not_dvd_one (Nat.dvd_gcd hdvd (dvd_refl p) |> fun h => by rwa [hcop.gcd_eq_one] at h)
  have hdiv_eq : d = (p - 1) * (d / (p - 1)) + d % (p - 1) := (Nat.div_add_mod d (p - 1)).symm
  conv_rhs => rw [hdiv_eq]
  rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hc0, one_pow, one_mul]

private theorem crtExponent_pos_of_two_lt {p q e d : ℕ} (hp2 : 2 < p)
    (hed : e * d ≡ 1 [MOD (p - 1) * (q - 1)]) :
    0 < d % (p - 1) := by
  have hmod_p : e * d ≡ 1 [MOD p - 1] := hed.of_dvd (dvd_mul_right _ _)
  by_contra h0
  have hd_zero : d % (p - 1) = 0 := Nat.eq_zero_of_not_pos h0
  have hd_dvd : p - 1 ∣ d := Nat.dvd_of_mod_eq_zero hd_zero
  have hed_zero : e * d ≡ 0 [MOD p - 1] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd_dvd e)
  have h01 : 0 ≡ 1 [MOD p - 1] := hed_zero.symm.trans hmod_p
  have h1_lt : 1 < p - 1 := by omega
  rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt h1_lt] at h01
  omega

private theorem crtRecombine_modEq_left (desc : RSADesc) (xp xq : ℕ) :
    (xp * desc.q * ((desc.q : ZMod desc.p)⁻¹).val +
        xq * desc.p * ((desc.p : ZMod desc.q)⁻¹).val) ≡ xp [MOD desc.p] := by
  have : Fact desc.p.Prime := ⟨desc.hp⟩
  have hcop : Nat.Coprime desc.q desc.p := (Nat.coprime_primes desc.hq desc.hp).mpr desc.hpq.symm
  have hq0 : (desc.q : ZMod desc.p) ≠ 0 := by
    intro h0
    have hdvd : desc.p ∣ desc.q := (ZMod.natCast_eq_zero_iff desc.q desc.p).mp h0
    exact desc.hp.not_dvd_one
      (by simpa only [hcop.gcd_eq_one] using Nat.dvd_gcd hdvd (dvd_refl desc.p))
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, zero_mul, add_zero, mul_assoc,
    mul_inv_cancel₀ hq0, mul_one]

private theorem crtRecombine_modEq_right (desc : RSADesc) (xp xq : ℕ) :
    (xp * desc.q * ((desc.q : ZMod desc.p)⁻¹).val +
        xq * desc.p * ((desc.p : ZMod desc.q)⁻¹).val) ≡ xq [MOD desc.q] := by
  have : Fact desc.q.Prime := ⟨desc.hq⟩
  have hcop : Nat.Coprime desc.p desc.q := (Nat.coprime_primes desc.hp desc.hq).mpr desc.hpq
  have hp0 : (desc.p : ZMod desc.q) ≠ 0 := by
    intro h0
    have hdvd : desc.q ∣ desc.p := (ZMod.natCast_eq_zero_iff desc.p desc.q).mp h0
    exact desc.hq.not_dvd_one
      (by simpa only [hcop.gcd_eq_one] using Nat.dvd_gcd hdvd (dvd_refl desc.q))
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, zero_mul, zero_add, mul_assoc,
    mul_inv_cancel₀ hp0, mul_one]

private theorem crtDecrypt_eq_rsaInvert_of_partial_modEq (desc : RSADesc) (c : ℕ)
    (hp_eq : crtPartialP desc c ≡ c ^ desc.d [MOD desc.p])
    (hq_eq : crtPartialQ desc c ≡ c ^ desc.d [MOD desc.q]) :
    crtDecrypt desc c = rsaInvert desc.modulus desc.d c := by
  have hcop : Nat.Coprime desc.p desc.q := (Nat.coprime_primes desc.hp desc.hq).mpr desc.hpq
  have hmod_p :
      (crtPartialP desc c * desc.q * ((desc.q : ZMod desc.p)⁻¹).val +
        crtPartialQ desc c * desc.p * ((desc.p : ZMod desc.q)⁻¹).val) ≡ c ^ desc.d [MOD desc.p] :=
    (crtRecombine_modEq_left desc _ _).trans hp_eq
  have hmod_q :
      (crtPartialP desc c * desc.q * ((desc.q : ZMod desc.p)⁻¹).val +
        crtPartialQ desc c * desc.p * ((desc.p : ZMod desc.q)⁻¹).val) ≡ c ^ desc.d [MOD desc.q] :=
    (crtRecombine_modEq_right desc _ _).trans hq_eq
  have hmod_n :
      (crtPartialP desc c * desc.q * ((desc.q : ZMod desc.p)⁻¹).val +
        crtPartialQ desc c * desc.p * ((desc.p : ZMod desc.q)⁻¹).val) ≡
          c ^ desc.d [MOD desc.modulus] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_p, hmod_q⟩
  rw [crtDecrypt_eq, rsaInvert]
  exact hmod_n

/-- **CRT-RSA Decryption Equivalence for Odd Primes (Section 3.4.2, Eqs. 21–24)**: for any
`RSADesc` with odd primes `2 < p` and `2 < q`, the CRT decryption `crtDecrypt desc c` equals
standard RSA decryption `rsaInvert desc.modulus desc.d c = c ^ d % (p * q)` for every `c : ℕ`. -/
theorem crtDecrypt_eq_rsaInvert_of_odd (desc : RSADesc) (hp2 : 2 < desc.p) (hq2 : 2 < desc.q)
    (c : ℕ) :
    crtDecrypt desc c = rsaInvert desc.modulus desc.d c := by
  have hdp_pos : 0 < desc.d % (desc.p - 1) :=
    crtExponent_pos_of_two_lt hp2 desc.hed
  have hdq_pos : 0 < desc.d % (desc.q - 1) :=
    crtExponent_pos_of_two_lt hq2 (by simpa only [mul_comm (desc.p - 1)] using desc.hed)
  refine crtDecrypt_eq_rsaInvert_of_partial_modEq desc c ?_ ?_
  · rw [crtPartialP_eq, crtExponentP_eq]
    exact (Nat.mod_modEq _ _).trans (pow_mod_sub_one_modEq_of_pos desc.hp hdp_pos)
  · rw [crtPartialQ_eq, crtExponentQ_eq]
    exact (Nat.mod_modEq _ _).trans (pow_mod_sub_one_modEq_of_pos desc.hq hdq_pos)

/-- **CRT-RSA Round-Trip Recovery for Odd Primes (Section 3.4, Algorithm 3 & Eqs. 21–24)**: for
any `RSADesc` with odd primes `2 < p`, `2 < q` and any plaintext key `m < p * q`, encrypting with
`rsaEval` (Algorithm 3 Step 6) and decrypting via `crtDecrypt` (Eqs. 21–23) recovers `m` exactly. -/
theorem crtDecrypt_rsaEval_of_odd (desc : RSADesc) (hp2 : 2 < desc.p) (hq2 : 2 < desc.q)
    {m : ℕ} (hm : m < desc.modulus) :
    crtDecrypt desc (rsaEval desc.modulus desc.e m) = m := by
  rw [crtDecrypt_eq_rsaInvert_of_odd desc hp2 hq2, rsaInvert_rsaEval desc hm]

/-- **CRT-RSA Decryption Equivalence for Coprime Ciphertexts**: even when `p = 2` or `q = 2`,
`crtDecrypt desc c` equals `rsaInvert desc.modulus desc.d c` whenever `gcd(c, p * q) = 1`. -/
theorem crtDecrypt_eq_rsaInvert_of_coprime (desc : RSADesc) {c : ℕ}
    (hcop : Nat.Coprime c desc.modulus) :
    crtDecrypt desc c = rsaInvert desc.modulus desc.d c := by
  have hcop_p : Nat.Coprime c desc.p := hcop.coprime_dvd_right (dvd_mul_right _ _)
  have hcop_q : Nat.Coprime c desc.q := hcop.coprime_dvd_right (dvd_mul_left _ _)
  refine crtDecrypt_eq_rsaInvert_of_partial_modEq desc c ?_ ?_
  · rw [crtPartialP_eq, crtExponentP_eq]
    exact (Nat.mod_modEq _ _).trans (pow_mod_sub_one_modEq_of_coprime desc.hp hcop_p)
  · rw [crtPartialQ_eq, crtExponentQ_eq]
    exact (Nat.mod_modEq _ _).trans (pow_mod_sub_one_modEq_of_coprime desc.hq hcop_q)

/-- **Counterexample to unguarded Eqs. (21)–(23) when `p = 2`** (`paper.md:283-307`):
with valid RSA parameters `p = 2, q = 5, n = 10, φ(10) = 4, e = 3, d = 3` and plaintext `m = 2`,
standard RSA recovers `rsaInvert 10 3 (rsaEval 10 3 2) = 2`, whereas Eq. (21) sets
`D_p = 3 % (2 - 1) = 0`, causing `X_p = 8^0 % 2 = 1 ≠ 0` and `crtDecrypt = 7 ≠ 2`. -/
theorem crtDecrypt_even_prime_counterexample :
    ∃ (desc : RSADesc) (m : ℕ), m < desc.modulus ∧
      rsaInvert desc.modulus desc.d (rsaEval desc.modulus desc.e m) = m ∧
      crtDecrypt desc (rsaEval desc.modulus desc.e m) ≠ m := by
  let desc : RSADesc :=
    { p := 2
      q := 5
      e := 3
      d := 3
      hp := by decide
      hq := by decide
      hpq := by decide
      he := by decide
      hed := by decide }
  refine ⟨desc, 2, by decide, rsaInvert_rsaEval desc (by decide), ?_⟩
  have hqinv : ((5 : ZMod 2)⁻¹).val = 1 := by
    have : (5 : ZMod 2)⁻¹ = 1 := by
      rw [show (5 : ZMod 2) = 1 from rfl, inv_one]
    rw [this]
    rfl
  have hpinv : ((2 : ZMod 5)⁻¹).val = 3 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hmul : (2 : ZMod 5) * 3 = 1 := rfl
    have : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right hmul
    rw [this]
    rfl
  have hval : crtDecrypt desc (rsaEval desc.modulus desc.e 2) = 7 := by
    rw [crtDecrypt_eq, crtPartialP_eq, crtPartialQ_eq, crtExponentP_eq, crtExponentQ_eq, rsaEval]
    change ((2 ^ 3 % (2 * 5)) ^ (3 % (2 - 1)) % 2 * 5 * ((5 : ZMod 2)⁻¹).val +
      (2 ^ 3 % (2 * 5)) ^ (3 % (5 - 1)) % 5 * 2 * ((2 : ZMod 5)⁻¹).val) % (2 * 5) = 7
    rw [hqinv, hpinv]
    norm_num
  rw [hval]
  decide

/-- Unconditional non-degenerate witness for CRT-RSA decryption (`p = 11, q = 13, n = 143,
e = 7, d = 103`), verifying exact round-trip recovery on both a coprime message (`m = 42`) and a
non-coprime message (`m = 11`, divisible by `p`). -/
theorem improvedRSA_nonvacuity_witness :
    ∃ desc : RSADesc, 2 < desc.p ∧ 2 < desc.q ∧ desc.modulus = 143 ∧
      crtDecrypt desc (rsaEval desc.modulus desc.e 42) = 42 ∧
      crtDecrypt desc (rsaEval desc.modulus desc.e 11) = 11 := by
  let desc : RSADesc :=
    { p := 11
      q := 13
      e := 7
      d := 103
      hp := by decide
      hq := by decide
      hpq := by decide
      he := by decide
      hed := by decide }
  refine ⟨desc, by decide, by decide, rfl,
    crtDecrypt_rsaEval_of_odd desc (by decide) (by decide) (by decide),
    crtDecrypt_rsaEval_of_odd desc (by decide) (by decide) (by decide)⟩

end Papers.arxiv_2512_23216
