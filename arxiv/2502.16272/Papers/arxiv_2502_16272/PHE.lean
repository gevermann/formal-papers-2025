module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William J Buchanan, Jamie Gilchrist, Zakwan
   Jaroucheh, Dmitri Timosenko, Nanik Ramchandani, Hisham Ali, "Privacy-Aware White and Black
   List Searching for Fraud Analysis", arXiv:2502.16272, https://arxiv.org/abs/2502.16272.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.Bitwise
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Partially Homomorphic Encryption Schemes (Benaloh, Okamoto–Uchiyama, Naccache–Stern, GM)

This module formalizes Sections 3.2–3.5 (`main.tex:301-443`) of `arXiv:2502.16272`:

- **Section 3.2 (Benaloh, `main.tex:301-353`)**: concrete counterexample
  (`benaloh_composite_r_counterexample`) showing that for composite block size `r`, the condition
  `x = y^(φ(n)/r) mod n ≠ 1` (`main.tex:320`) is insufficient for decryption, plus a counterexample
  (`benaloh_mul_randomizer_counterexample`) to the un-squared randomizer expression in Eq. (24)
  (`main.tex:351`); repaired `BenalohKey` with the exact order condition `orderOf x = r` (proved
  automatic when `r` is prime), decryption correctness via Bob's discrete-log search, and additive
  and subtractive homomorphism.
- **Section 3.3 (Okamoto–Uchiyama, `main.tex:354-374`)**: `OkamotoUchiyamaKey` over `n = p^2 * q`,
  decryption correctness via `L(x) = (x - 1) / p`, and additive, subtractive, and scalar
  homomorphism.
- **Section 3.4 (Naccache–Stern knapsack, `main.tex:376-400`)**: `NaccacheSternKey`, exact
  decryption correctness for all `m < 2^n`, proof that ciphertext multiplication implements
  bitwise OR (`m₁ ||| m₂`) when below `p` (hence addition on disjoint bit supports), and concrete
  non-additivity counterexample (`ns_knapsack_not_additive_counterexample`) clarifying
  `main.tex:244`.
- **Section 3.5 (Goldwasser–Micali, `main.tex:401-443`)**: `GoldwasserMicaliKey` on canonical
  `Mathlib.NumberTheory.LegendreSymbol.Basic` (`legendreSym`), pseudosquare non-residuosity,
  single-prime Legendre decryption (`main.tex:439-443`), bit-level and multi-bit XOR homomorphic
  correctness, verification of the paper's `17 ⊕ 16 = 1` example (`main.tex:402`), and multi-bit
  Word-IND-CPA lifting via `CslibFrontier.Crypto.Computational.Encryption.Bitwise`.
-/

public section

namespace Papers.arxiv_2502_16272

open Cslib.Crypto

/-! ### Section 3.2: Benaloh Cryptosystem (`main.tex:301-353`) -/

/-- Bob's linear discrete-logarithm search (`main.tex:335-339`): finds the smallest `md < r`
such that `x ^ md = a` in `ZMod n`. -/
def benalohSearch (n r : ℕ) (x a : ZMod n) : Option ℕ :=
  (List.range r).find? (fun md ↦ decide (x ^ md = a))

/-- **Counterexample to Benaloh key condition (`main.tex:319-321`) for composite `r`**:
with `p = 31`, `q = 3`, `n = 93`, `r = 15`, and `y = 2`, all key-generation conditions of
`main.tex:305-321` hold (`r ∣ p - 1`, `gcd(r, (p - 1) / r) = 1`, `gcd(r, q - 1) = 1`, and
`x = y^(φ(n)/r) mod n = 16 ≠ 1`), yet `x^5 ≡ 1 [MOD 93]`, so Bob's decryption loop outputs
`some 0 ≠ some 5` on a valid encryption of `m = 5 < r`. -/
theorem benaloh_composite_r_counterexample :
    let p := 31
    let q := 3
    let n := p * q
    let phi := (p - 1) * (q - 1)
    let r : ℕ := 15
    let y : ℕ := 2
    let x : ZMod n := (y : ZMod n) ^ (phi / r)
    p.Prime ∧ q.Prime ∧ p ≠ q ∧
    r ∣ p - 1 ∧ Nat.Coprime r ((p - 1) / r) ∧ Nat.Coprime r (q - 1) ∧
    Nat.Coprime y n ∧ x ≠ 1 ∧
    5 < r ∧
    (let c : ZMod n := (y : ZMod n) ^ 5 * (1 : ZMod n) ^ r
     benalohSearch n r x (c ^ (phi / r)) = some 0 ∧ some 0 ≠ some 5) := by
  decide

/-- **Counterexample to un-squared randomizer in Benaloh Eq. (24) (`main.tex:351`)**:
multiplying `c₁ = y^m₁ * u^r mod n` and `c₂ = y^m₂ * u^r mod n` produces `y^(m₁+m₂) * u^(2*r) mod n`
rather than `y^(m₁+m₂) * u^r mod n` whenever `u^r ≢ 1 [MOD n]`. -/
theorem benaloh_mul_randomizer_counterexample :
    let p := 7
    let q := 11
    let n := p * q
    let r := 3
    let y := 2
    let u := 2
    let m₁ := 1
    let m₂ := 1
    p.Prime ∧ q.Prime ∧ p ≠ q ∧ r ∣ p - 1 ∧ Nat.Coprime r ((p - 1) / r) ∧
    Nat.Coprime r (q - 1) ∧ Nat.Coprime u n ∧
    ((y ^ m₁ * u ^ r % n) * (y ^ m₂ * u ^ r % n) % n ≠ y ^ (m₁ + m₂) * u ^ r % n) := by
  decide

/-- Repaired Benaloh key pair (`main.tex:304-322`) with exact multiplicative order condition
`orderOf (y^(φ(n)/r)) = r` (which is automatic from `x ≠ 1` whenever `r` is prime). -/
@[ext]
structure BenalohKey where
  /-- First prime factor `p`. -/
  p : ℕ
  /-- Second prime factor `q`. -/
  q : ℕ
  /-- Plaintext block size `r > 1`. -/
  r : ℕ
  /-- Public base `y ∈ (ZMod (p * q))ˣ`. -/
  y : ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Primality of `q`. -/
  hq : q.Prime
  /-- Distinctness of `p` and `q`. -/
  hne : p ≠ q
  /-- `1 < r`. -/
  hr : 1 < r
  /-- `r ∣ p - 1` (`main.tex:312`). -/
  hr_dvd : r ∣ p - 1
  /-- `gcd(r, (p - 1) / r) = 1` (`main.tex:313`). -/
  hr_cop_p : r.Coprime ((p - 1) / r)
  /-- `gcd(r, q - 1) = 1` (`main.tex:314`). -/
  hr_cop_q : r.Coprime (q - 1)
  /-- `y` is a unit modulo `n = p * q`. -/
  hy : y.Coprime (p * q)
  /-- Exact order condition: `x = y^(φ(n)/r)` has multiplicative order `r` in `ZMod (p * q)`. -/
  hord : orderOf ((y : ZMod (p * q)) ^ ((p - 1) * (q - 1) / r)) = r

/-- For prime block size `r`, the paper's condition `x = y^(φ(n)/r) ≠ 1` in `ZMod (p * q)`
(`main.tex:320`) is sufficient to guarantee `orderOf x = r`. -/
theorem benaloh_orderOf_eq_of_prime {p q r y : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hr_prime : r.Prime) (hr_dvd : r ∣ p - 1) (hy : y.Coprime (p * q))
    (hx_ne : (y : ZMod (p * q)) ^ ((p - 1) * (q - 1) / r) ≠ 1) :
    orderOf ((y : ZMod (p * q)) ^ ((p - 1) * (q - 1) / r)) = r := by
  have hn_pos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have : NeZero (p * q) := ⟨hn_pos.ne'⟩
  have hdvd_phi : r ∣ (p - 1) * (q - 1) := dvd_mul_of_dvd_left hr_dvd (q - 1)
  have hphi : (p * q).totient = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne), Nat.totient_prime hp,
      Nat.totient_prime hq]
  have hpow_r : ((y : ZMod (p * q)) ^ ((p - 1) * (q - 1) / r)) ^ r = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hdvd_phi, ← hphi]
    have hu : (ZMod.unitOfCoprime y hy) ^ (p * q).totient = 1 := ZMod.pow_totient _
    simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] using
      congrArg Units.val hu
  have hdvd_ord : orderOf ((y : ZMod (p * q)) ^ ((p - 1) * (q - 1) / r)) ∣ r :=
    orderOf_dvd_of_pow_eq_one hpow_r
  rcases hr_prime.eq_one_or_self_of_dvd _ hdvd_ord with h1 | hr_eq
  · exact absurd (orderOf_eq_one_iff.mp h1) hx_ne
  · exact hr_eq

namespace BenalohKey

/-- Public modulus `n = p * q` (`main.tex:305`). -/
def n (K : BenalohKey) : ℕ :=
  K.p * K.q

/-- Euler's totient `φ(n) = (p - 1)(q - 1)` (`main.tex:306`). -/
def phi (K : BenalohKey) : ℕ :=
  (K.p - 1) * (K.q - 1)

/-- Decryption exponent `φ(n) / r` (`main.tex:320, 332`). -/
def exp (K : BenalohKey) : ℕ :=
  K.phi / K.r

/-- Public decryption base `x = y^(φ(n)/r) mod n` (`main.tex:320`). -/
def x (K : BenalohKey) : ZMod K.n :=
  (K.y : ZMod K.n) ^ K.exp

/-- `0 < K.n`. -/
theorem n_pos (K : BenalohKey) : 0 < K.n :=
  Nat.mul_pos K.hp.pos K.hq.pos

/-- `K.phi = K.n.totient`. -/
theorem phi_eq_totient (K : BenalohKey) : K.phi = K.n.totient := by
  rw [phi, n, Nat.totient_mul ((Nat.coprime_primes K.hp K.hq).mpr K.hne),
    Nat.totient_prime K.hp, Nat.totient_prime K.hq]

/-- `K.r * K.exp = K.phi`. -/
theorem r_mul_exp (K : BenalohKey) : K.r * K.exp = K.phi :=
  Nat.mul_div_cancel' (dvd_mul_of_dvd_left K.hr_dvd (K.q - 1))

/-- Benaloh encryption `c = y^m * u^r mod n` (`main.tex:326`). -/
def encrypt (K : BenalohKey) (m u : ℕ) : ZMod K.n :=
  (K.y : ZMod K.n) ^ m * (u : ZMod K.n) ^ K.r

/-- Benaloh decryption via Bob's linear search for `x^md = c^(φ(n)/r) mod n`
(`main.tex:332-339`). -/
def decrypt (K : BenalohKey) (c : ZMod K.n) : Option ℕ :=
  benalohSearch K.n K.r K.x (c ^ K.exp)

private lemma x_pow_inj (K : BenalohKey) {i j : ℕ} (hi : i < K.r) (hj : j < K.r)
    (heq : K.x ^ i = K.x ^ j) : i = j := by
  have : NeZero K.n := ⟨K.n_pos.ne'⟩
  have hux : IsUnit K.x := ((ZMod.isUnit_iff_coprime _ _).mpr K.hy).pow K.exp
  obtain ⟨u, hu⟩ := hux
  have hord_u : orderOf u = K.r := by
    have hcoe : orderOf (u : ZMod K.n) = orderOf u :=
      orderOf_injective (Units.coeHom (ZMod K.n)) Units.val_injective u
    rw [← hcoe, hu]
    exact K.hord
  have hu_eq : u ^ i = u ^ j := Units.ext (by simpa only [Units.val_pow_eq_pow_val, hu] using heq)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : u ^ (j - i) = 1 := by
      have hmul : u ^ i * u ^ (j - i) = u ^ i * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, hu_eq]
      exact mul_left_cancel hmul
    have hdvd : K.r ∣ j - i := by rw [← hord_u]; exact orderOf_dvd_of_pow_eq_one h1
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · have h1 : u ^ (i - j) = 1 := by
      have hmul : u ^ j * u ^ (i - j) = u ^ j * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one, hu_eq]
      exact mul_left_cancel hmul
    have hdvd : K.r ∣ i - j := by rw [← hord_u]; exact orderOf_dvd_of_pow_eq_one h1
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

private lemma decrypt_of_pow_exp (K : BenalohKey) {c : ZMod K.n} {m : ℕ}
    (hc : c ^ K.exp = K.x ^ m) : K.decrypt c = some (m % K.r) := by
  have hxr : K.x ^ K.r = 1 := by
    rw [← K.hord]
    exact pow_orderOf_eq_one K.x
  have hmod : K.x ^ m = K.x ^ (m % K.r) := by
    conv_lhs => rw [← Nat.div_add_mod m K.r, pow_add, pow_mul, hxr, one_pow, one_mul]
  rw [decrypt, benalohSearch, hc, hmod, List.find?_eq_some_iff_getElem]
  have hlt : m % K.r < (List.range K.r).length := by
    simp only [List.length_range]
    exact Nat.mod_lt m (lt_trans Nat.zero_lt_one K.hr)
  refine ⟨by simp, m % K.r, hlt, by simp, ?_⟩
  intro j hj
  simp only [List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not]
  intro heq
  have hlt_m : m % K.r < K.r := Nat.mod_lt m (lt_trans Nat.zero_lt_one K.hr)
  have hlt_j : j < K.r := lt_trans hj hlt_m
  have := x_pow_inj K hlt_j hlt_m heq
  omega

private lemma u_pow_phi_eq_one (K : BenalohKey) {u : ℕ} (hu : u.Coprime K.n) :
    (u : ZMod K.n) ^ K.phi = 1 := by
  have : NeZero K.n := ⟨K.n_pos.ne'⟩
  rw [K.phi_eq_totient]
  have h := ZMod.pow_totient (ZMod.unitOfCoprime u hu)
  simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] using
    congrArg Units.val h

/-- **Correctness of Benaloh decryption (`main.tex:326-341`)**: for every message `m` and
randomizer `u` coprime to `n`, Bob's decryption recovers `some (m % r)` (hence `some m` for
every `m < r`). -/
theorem decrypt_encrypt (K : BenalohKey) (m : ℕ) {u : ℕ} (hu : u.Coprime K.n) :
    K.decrypt (K.encrypt m u) = some (m % K.r) := by
  apply decrypt_of_pow_exp
  rw [encrypt, mul_pow, ← pow_mul (u : ZMod K.n), K.r_mul_exp, u_pow_phi_eq_one K hu, mul_one,
    ← pow_mul, mul_comm m K.exp, pow_mul, x]

/-- Additive homomorphism of Benaloh (`main.tex:341-352`, with true combined randomizer
`u₁ * u₂`): multiplying encryptions of `m₁` and `m₂` decrypts to `some ((m₁ + m₂) % r)`. -/
theorem decrypt_mul (K : BenalohKey) (m₁ m₂ : ℕ) {u₁ u₂ : ℕ}
    (hu₁ : u₁.Coprime K.n) (hu₂ : u₂.Coprime K.n) :
    K.decrypt (K.encrypt m₁ u₁ * K.encrypt m₂ u₂) = some ((m₁ + m₂) % K.r) := by
  have hprod : K.encrypt m₁ u₁ * K.encrypt m₂ u₂ = K.encrypt (m₁ + m₂) (u₁ * u₂) := by
    simp only [encrypt, pow_add, Nat.cast_mul, mul_pow]
    ring
  rw [hprod, decrypt_encrypt K (m₁ + m₂) (hu₁.mul_left hu₂)]

/-- Subtractive homomorphism of Benaloh: multiplying `encrypt m₁ u₁` by `(encrypt m₂ u₂)⁻¹` in
`ZMod n` decrypts to `some (((m₁ : ZMod r) - (m₂ : ZMod r)).val)`. -/
theorem decrypt_div (K : BenalohKey) (m₁ m₂ : ℕ) {u₁ u₂ : ℕ}
    (hu₁ : u₁.Coprime K.n) (hu₂ : u₂.Coprime K.n) :
    K.decrypt (K.encrypt m₁ u₁ * (K.encrypt m₂ u₂)⁻¹) =
      some (((m₁ : ZMod K.r) - (m₂ : ZMod K.r)).val) := by
  have : NeZero K.n := ⟨K.n_pos.ne'⟩
  have : NeZero K.r := ⟨(lt_trans Nat.zero_lt_one K.hr).ne'⟩
  have hunit₂ : IsUnit (K.encrypt m₂ u₂) :=
    (((ZMod.isUnit_iff_coprime _ _).mpr K.hy).pow m₂).mul
      (((ZMod.isUnit_iff_coprime _ _).mpr hu₂).pow K.r)
  obtain ⟨v, hv⟩ := hunit₂
  have hinv_pow : ((K.encrypt m₂ u₂)⁻¹) ^ K.exp = ((K.encrypt m₂ u₂) ^ K.exp)⁻¹ := by
    rw [← hv, ZMod.inv_coe_unit, ← Units.val_pow_eq_pow_val, inv_pow, ← ZMod.inv_coe_unit,
      Units.val_pow_eq_pow_val]
  have hpow₁ : (K.encrypt m₁ u₁) ^ K.exp = K.x ^ m₁ := by
    rw [encrypt, mul_pow, ← pow_mul (u₁ : ZMod K.n), K.r_mul_exp, u_pow_phi_eq_one K hu₁, mul_one,
      ← pow_mul, mul_comm m₁ K.exp, pow_mul, x]
  have hpow₂ : (K.encrypt m₂ u₂) ^ K.exp = K.x ^ m₂ := by
    rw [encrypt, mul_pow, ← pow_mul (u₂ : ZMod K.n), K.r_mul_exp, u_pow_phi_eq_one K hu₂, mul_one,
      ← pow_mul, mul_comm m₂ K.exp, pow_mul, x]
  have hxr : K.x ^ K.r = 1 := by rw [← K.hord]; exact pow_orderOf_eq_one K.x
  let m₂_neg : ℕ := K.r - m₂ % K.r
  have hinv_x : (K.x ^ m₂)⁻¹ = K.x ^ m₂_neg := by
    have hmul_one : K.x ^ m₂ * K.x ^ m₂_neg = 1 := by
      have hdvd : K.r ∣ m₂ + m₂_neg := by
        have hlt : m₂ % K.r < K.r := Nat.mod_lt m₂ (lt_trans Nat.zero_lt_one K.hr)
        have hdiv : m₂ = K.r * (m₂ / K.r) + m₂ % K.r := (Nat.div_add_mod m₂ K.r).symm
        refine ⟨m₂ / K.r + 1, ?_⟩
        rw [mul_add, mul_one]
        omega
      obtain ⟨k, hk⟩ := hdvd
      rw [← pow_add, hk, pow_mul, hxr, one_pow]
    obtain ⟨w, hw⟩ := IsUnit.of_mul_eq_one _ hmul_one
    rw [← hw, ZMod.inv_coe_unit]
    calc ((w⁻¹ : (ZMod K.n)ˣ) : ZMod K.n)
        = ((w⁻¹ : (ZMod K.n)ˣ) : ZMod K.n) * ((w : ZMod K.n) * K.x ^ m₂_neg) := by
            rw [hw, hmul_one, mul_one]
      _ = K.x ^ m₂_neg := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hcomb : (K.encrypt m₁ u₁ * (K.encrypt m₂ u₂)⁻¹) ^ K.exp = K.x ^ (m₁ + m₂_neg) := by
    rw [mul_pow, hinv_pow, hpow₁, hpow₂, hinv_x, ← pow_add]
  rw [decrypt_of_pow_exp K hcomb]
  congr 1
  have hmod_eq : ((m₁ + m₂_neg : ℕ) : ZMod K.r) = (m₁ : ZMod K.r) - (m₂ : ZMod K.r) := by
    have hle : m₂ % K.r ≤ K.r := (Nat.mod_lt m₂ (lt_trans Nat.zero_lt_one K.hr)).le
    simp only [m₂_neg, Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self, ZMod.natCast_mod,
      sub_eq_add_neg, zero_add]
  rw [← hmod_eq, ZMod.val_natCast]

end BenalohKey

/-! ### Section 3.3: Okamoto–Uchiyama Cryptosystem (`main.tex:354-374`) -/

/-- Quotient function `L_p(x) = (x - 1) / p` for Okamoto–Uchiyama decryption (`main.tex:368`). -/
def ouL (p x : ℕ) : ℕ :=
  (x - 1) / p

/-- Okamoto–Uchiyama key pair (`main.tex:357-363`): `n = p^2 * q`, `g ∈ (ZMod n)ˣ` with
`g^(p - 1) ≢ 1 [MOD p^2]`, and `h = g^n mod n`. -/
@[ext]
structure OkamotoUchiyamaKey where
  /-- First prime factor `p` (plaintext modulus). -/
  p : ℕ
  /-- Second prime factor `q`. -/
  q : ℕ
  /-- Public base `g ∈ (ZMod (p^2 * q))ˣ`. -/
  g : ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Primality of `q`. -/
  hq : q.Prime
  /-- Distinctness of `p` and `q`. -/
  hne : p ≠ q
  /-- `g` is coprime to `n = p^2 * q`. -/
  hg : g.Coprime (p ^ 2 * q)
  /-- Non-degeneracy: `g^(p - 1) ≠ 1` in `ZMod (p^2)` (`main.tex:359`). -/
  hgp : (g : ZMod (p ^ 2)) ^ (p - 1) ≠ 1

namespace OkamotoUchiyamaKey

/-- Public modulus `n = p^2 * q` (`main.tex:358`). -/
def n (K : OkamotoUchiyamaKey) : ℕ :=
  K.p ^ 2 * K.q

/-- Public randomizer base `h = g^n mod n` (`main.tex:360`). -/
def h (K : OkamotoUchiyamaKey) : ZMod K.n :=
  (K.g : ZMod K.n) ^ K.n

/-- `0 < K.n`. -/
theorem n_pos (K : OkamotoUchiyamaKey) : 0 < K.n :=
  Nat.mul_pos (pow_pos K.hp.pos 2) K.hq.pos

/-- Okamoto–Uchiyama encryption `C = g^m * h^r mod n` (`main.tex:365`). -/
def encrypt (K : OkamotoUchiyamaKey) (m r : ℕ) : ZMod K.n :=
  (K.g : ZMod K.n) ^ m * K.h ^ r

/-- Okamoto–Uchiyama decryption (`main.tex:372`):
`m = L(C^(p-1) mod p^2) * L(g^(p-1) mod p^2)⁻¹ mod p`. -/
def decrypt (K : OkamotoUchiyamaKey) (c : ZMod K.n) : ZMod K.p :=
  (ouL K.p ((c.val : ZMod (K.p ^ 2)) ^ (K.p - 1)).val : ZMod K.p) *
    (ouL K.p (((K.g : ZMod (K.p ^ 2)) ^ (K.p - 1)).val) : ZMod K.p)⁻¹

private lemma g_coprime_p (K : OkamotoUchiyamaKey) : K.g.Coprime K.p :=
  K.hg.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self K.p (by decide)) K.q)

private lemma g_pow_p_sub_one_decomp (K : OkamotoUchiyamaKey) :
    let k := ouL K.p (((K.g : ZMod (K.p ^ 2)) ^ (K.p - 1)).val)
    ((K.g : ZMod (K.p ^ 2)) ^ (K.p - 1)) = 1 + (k : ZMod (K.p ^ 2)) * (K.p : ZMod (K.p ^ 2)) ∧
      (k : ZMod K.p) ≠ 0 := by
  have : Fact K.p.Prime := ⟨K.hp⟩
  have : NeZero (K.p ^ 2) := ⟨(pow_pos K.hp.pos 2).ne'⟩
  set v : ℕ := ((K.g : ZMod (K.p ^ 2)) ^ (K.p - 1)).val
  have hv_lt : v < K.p ^ 2 := ZMod.val_lt _
  have hflt : (K.g : ZMod K.p) ^ (K.p - 1) = 1 := by
    apply ZMod.pow_card_sub_one_eq_one
    intro hg0
    have hdvd : K.p ∣ K.g := (ZMod.natCast_eq_zero_iff K.g K.p).mp hg0
    have h1 := Nat.dvd_gcd hdvd (dvd_refl K.p)
    rw [K.g_coprime_p.gcd_eq_one] at h1
    exact K.hp.ne_one (Nat.dvd_one.mp h1)
  have hv_mod_p : v % K.p = 1 := by
    have hcast_p : (v : ZMod K.p) = 1 := by
      have hhom : ZMod.castHom (dvd_pow_self K.p (by decide)) (ZMod K.p)
          ((K.g : ZMod (K.p ^ 2)) ^ (K.p - 1)) = (K.g : ZMod K.p) ^ (K.p - 1) := by
        simp only [map_pow, map_natCast]
      rw [← hflt, ← hhom]
      have hval_cast : ZMod.castHom (dvd_pow_self K.p (by decide)) (ZMod K.p)
          ((K.g : ZMod (K.p ^ 2)) ^ (K.p - 1)) = (v : ZMod K.p) := by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      exact hval_cast.symm
    have := congrArg ZMod.val hcast_p
    simpa only [ZMod.val_natCast, ZMod.val_one] using this
  have h1_le_v : 1 ≤ v := by
    by_contra h0
    have hv0 : v = 0 := by omega
    rw [hv0, Nat.zero_mod] at hv_mod_p
    omega
  have hp_dvd : K.p ∣ v - 1 := by
    have hmod : v ≡ 1 [MOD K.p] := by
      rw [Nat.ModEq, hv_mod_p, Nat.mod_eq_of_lt K.hp.one_lt]
    exact (Nat.modEq_iff_dvd' h1_le_v).mp hmod.symm
  have hv_eq : v = 1 + ouL K.p v * K.p := by
    rw [ouL, Nat.div_mul_cancel hp_dvd]
    omega
  have hk_lt : ouL K.p v < K.p := by
    have : ouL K.p v * K.p < K.p * K.p := by
      rw [← pow_two]
      omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hk_ne_zero : ouL K.p v ≠ 0 := by
    intro hk0
    have hv1 : v = 1 := by rw [hv_eq, hk0, zero_mul, add_zero]
    have h1 : (K.g : ZMod (K.p ^ 2)) ^ (K.p - 1) = 1 := by
      rw [← ZMod.natCast_zmod_val ((K.g : ZMod (K.p ^ 2)) ^ (K.p - 1))]
      change (v : ZMod (K.p ^ 2)) = 1
      rw [hv1, Nat.cast_one]
    exact K.hgp h1
  refine ⟨?_, ?_⟩
  · rw [← ZMod.natCast_zmod_val ((K.g : ZMod (K.p ^ 2)) ^ (K.p - 1))]
    change (v : ZMod (K.p ^ 2)) = _
    conv_lhs => rw [hv_eq]
    push_cast
    rfl
  · intro hkz
    have hdvd := (ZMod.natCast_eq_zero_iff (ouL K.p v) K.p).mp hkz
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk_ne_zero) hdvd
    omega

private lemma one_add_mul_pow_p_sq {p k : ℕ} (m : ℕ) :
    ((1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) ^ m) =
      1 + ((m * k : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ _ m, ih]
    have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      rw [← pow_two, ← Nat.cast_pow, ZMod.natCast_self]
    push_cast
    calc (1 + (m : ZMod (p ^ 2)) * k * p) * (1 + k * p)
        = 1 + ((m : ZMod (p ^ 2)) + 1) * k * p +
            (m : ZMod (p ^ 2)) * k * k * ((p : ZMod (p ^ 2)) * p) := by ring
      _ = 1 + ((m : ZMod (p ^ 2)) + 1) * k * p := by rw [hp2, mul_zero, add_zero]

private lemma ouL_one_add_mul {p : ℕ} (hp : 1 < p) (k : ℕ) :
    (ouL p ((1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))).val) : ZMod p) = (k : ZMod p) := by
  have hp0 : p ≠ 0 := by omega
  have : NeZero p := ⟨hp0⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp0⟩
  have hval : (1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))).val = 1 + (k % p) * p := by
    have hlt : 1 + (k % p) * p < p ^ 2 := by
      have hmod : k % p + 1 ≤ p := Nat.mod_lt k (by omega)
      have hmul : (k % p + 1) * p ≤ p * p := Nat.mul_le_mul_right p hmod
      rw [pow_two]
      nlinarith
    have hcast : ((1 + (k % p) * p : ℕ) : ZMod (p ^ 2)) =
        1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
      have hdiv : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
      have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
        rw [← pow_two, ← Nat.cast_pow, ZMod.natCast_self]
      conv_rhs => rw [hdiv]
      push_cast
      calc 1 + (k % p : ZMod (p ^ 2)) * p
          = 1 + ((p : ZMod (p ^ 2)) * p) * (k / p : ZMod (p ^ 2)) +
              (k % p : ZMod (p ^ 2)) * p := by rw [hp2, zero_mul, add_zero]
        _ = 1 + (p * (k / p : ZMod (p ^ 2)) + (k % p : ZMod (p ^ 2))) * p := by ring
    rw [← hcast, ZMod.val_natCast_of_lt hlt]
  rw [hval, ouL, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by omega : 0 < p),
    ZMod.natCast_mod]

private lemma g_pow_n_pow_p_sub_one_eq_one (K : OkamotoUchiyamaKey) :
    ((K.g : ZMod (K.p ^ 2)) ^ K.n) ^ (K.p - 1) = 1 := by
  have : NeZero (K.p ^ 2) := ⟨(pow_pos K.hp.pos 2).ne'⟩
  have hcop : K.g.Coprime (K.p ^ 2) := K.g_coprime_p.pow_right 2
  have htot : (K.p ^ 2).totient = K.p * (K.p - 1) := by
    rw [Nat.totient_prime_pow K.hp (by decide), pow_one]
  have heuler : (K.g : ZMod (K.p ^ 2)) ^ (K.p * (K.p - 1)) = 1 := by
    rw [← htot]
    have hu := ZMod.pow_totient (ZMod.unitOfCoprime K.g hcop)
    simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] using
      congrArg Units.val hu
  have hexp : K.n * (K.p - 1) = K.p * (K.p - 1) * (K.p * K.q) := by
    unfold n
    ring
  rw [← pow_mul, hexp, pow_mul, heuler, one_pow]

/-- **Correctness of Okamoto–Uchiyama decryption (`main.tex:365-373`)**: for every message `m`
and randomizer `r`, `decrypt K (encrypt K m r) = (m : ZMod K.p)`. -/
theorem decrypt_encrypt (K : OkamotoUchiyamaKey) (m r : ℕ) :
    K.decrypt (K.encrypt m r) = (m : ZMod K.p) := by
  have : Fact K.p.Prime := ⟨K.hp⟩
  have : NeZero K.n := ⟨K.n_pos.ne'⟩
  have hred : ((K.encrypt m r).val : ZMod (K.p ^ 2)) =
      (K.g : ZMod (K.p ^ 2)) ^ m * ((K.g : ZMod (K.p ^ 2)) ^ K.n) ^ r := by
    let hhom : ZMod K.n →+* ZMod (K.p ^ 2) :=
      ZMod.castHom (show K.p ^ 2 ∣ K.n from dvd_mul_right (K.p ^ 2) K.q) (ZMod (K.p ^ 2))
    have h1 : hhom (K.encrypt m r) = ((K.encrypt m r).val : ZMod (K.p ^ 2)) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    rw [← h1]
    simp only [encrypt, h, map_mul, map_pow, map_natCast]
  obtain ⟨hg_decomp, hk_ne⟩ := g_pow_p_sub_one_decomp K
  set k := ouL K.p (((K.g : ZMod (K.p ^ 2)) ^ (K.p - 1)).val)
  have hpow : ((K.encrypt m r).val : ZMod (K.p ^ 2)) ^ (K.p - 1) =
      1 + ((m * k : ℕ) : ZMod (K.p ^ 2)) * (K.p : ZMod (K.p ^ 2)) := by
    rw [hred, mul_pow, ← pow_mul ((K.g : ZMod (K.p ^ 2)) ^ K.n), mul_comm r (K.p - 1), pow_mul,
      g_pow_n_pow_p_sub_one_eq_one K, one_pow, mul_one, ← pow_mul, mul_comm m (K.p - 1), pow_mul,
      hg_decomp, one_add_mul_pow_p_sq]
  rw [decrypt, hpow, ouL_one_add_mul K.hp.one_lt, Nat.cast_mul, mul_assoc,
    mul_inv_cancel₀ hk_ne, mul_one]

/-- Additive homomorphism of Okamoto–Uchiyama (`main.tex:355`). -/
theorem decrypt_mul (K : OkamotoUchiyamaKey) (m₁ m₂ r₁ r₂ : ℕ) :
    K.decrypt (K.encrypt m₁ r₁ * K.encrypt m₂ r₂) = (m₁ : ZMod K.p) + (m₂ : ZMod K.p) := by
  have hprod : K.encrypt m₁ r₁ * K.encrypt m₂ r₂ = K.encrypt (m₁ + m₂) (r₁ + r₂) := by
    simp only [encrypt, pow_add]
    ring
  rw [hprod, decrypt_encrypt, Nat.cast_add]

/-- Scalar multiplication homomorphism of Okamoto–Uchiyama (`main.tex:355`). -/
theorem decrypt_pow (K : OkamotoUchiyamaKey) (m r k : ℕ) :
    K.decrypt ((K.encrypt m r) ^ k) = (k : ZMod K.p) * (m : ZMod K.p) := by
  have hpow : (K.encrypt m r) ^ k = K.encrypt (k * m) (k * r) := by
    simp only [encrypt]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m k, mul_comm r k]
  rw [hpow, decrypt_encrypt, Nat.cast_mul]

/-- Subtractive homomorphism of Okamoto–Uchiyama: multiplying `encrypt m₁ r₁` by
`(encrypt m₂ r₂)⁻¹` in `ZMod n` decrypts to `(m₁ : ZMod K.p) - (m₂ : ZMod K.p)`. -/
theorem decrypt_div (K : OkamotoUchiyamaKey) (m₁ m₂ r₁ r₂ : ℕ) :
    K.decrypt (K.encrypt m₁ r₁ * (K.encrypt m₂ r₂)⁻¹) = (m₁ : ZMod K.p) - (m₂ : ZMod K.p) := by
  have : Fact K.p.Prime := ⟨K.hp⟩
  have : NeZero K.n := ⟨K.n_pos.ne'⟩
  have : NeZero (K.p ^ 2) := ⟨(pow_pos K.hp.pos 2).ne'⟩
  have hunit_g : IsUnit (K.g : ZMod K.n) := (ZMod.isUnit_iff_coprime _ _).mpr K.hg
  have hunit₂ : IsUnit (K.encrypt m₂ r₂) :=
    (hunit_g.pow m₂).mul ((hunit_g.pow K.n).pow r₂)
  let hhom : ZMod K.n →+* ZMod (K.p ^ 2) :=
    ZMod.castHom (show K.p ^ 2 ∣ K.n from dvd_mul_right (K.p ^ 2) K.q) (ZMod (K.p ^ 2))
  have hred_inv : (((K.encrypt m₂ r₂)⁻¹).val : ZMod (K.p ^ 2)) =
      ((K.encrypt m₂ r₂).val : ZMod (K.p ^ 2))⁻¹ := by
    obtain ⟨u, hu⟩ := hunit₂
    have hcast_u : hhom (u : ZMod K.n) = ((K.encrypt m₂ r₂).val : ZMod (K.p ^ 2)) := by
      rw [hu, ZMod.castHom_apply, ZMod.cast_eq_val]
    have hcast_uinv : hhom ((u⁻¹ : (ZMod K.n)ˣ) : ZMod K.n) =
        (((K.encrypt m₂ r₂)⁻¹).val : ZMod (K.p ^ 2)) := by
      rw [← ZMod.inv_coe_unit, hu, ZMod.castHom_apply, ZMod.cast_eq_val]
    rw [← hcast_u, ← hcast_uinv]
    have hmap :
        hhom ((u⁻¹ : (ZMod K.n)ˣ) : ZMod K.n) = ((Units.map hhom u)⁻¹ : (ZMod (K.p ^ 2))ˣ) := by
      simp
    rw [hmap, ← ZMod.inv_coe_unit]
    rfl
  obtain ⟨hg_decomp, hk_ne⟩ := g_pow_p_sub_one_decomp K
  set k := ouL K.p (((K.g : ZMod (K.p ^ 2)) ^ (K.p - 1)).val)
  have hred_enc : ∀ m r, ((K.encrypt m r).val : ZMod (K.p ^ 2)) ^ (K.p - 1) =
      1 + ((m * k : ℕ) : ZMod (K.p ^ 2)) * (K.p : ZMod (K.p ^ 2)) := by
    intro m r
    have hred : ((K.encrypt m r).val : ZMod (K.p ^ 2)) =
        (K.g : ZMod (K.p ^ 2)) ^ m * ((K.g : ZMod (K.p ^ 2)) ^ K.n) ^ r := by
      have h1 : hhom (K.encrypt m r) = ((K.encrypt m r).val : ZMod (K.p ^ 2)) := by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      rw [← h1]
      simp only [encrypt, h, map_mul, map_pow, map_natCast]
    rw [hred, mul_pow, ← pow_mul ((K.g : ZMod (K.p ^ 2)) ^ K.n), mul_comm r (K.p - 1), pow_mul,
      g_pow_n_pow_p_sub_one_eq_one K, one_pow, mul_one, ← pow_mul, mul_comm m (K.p - 1), pow_mul,
      hg_decomp, one_add_mul_pow_p_sq]
  have hred_comb : ((K.encrypt m₁ r₁ * (K.encrypt m₂ r₂)⁻¹).val : ZMod (K.p ^ 2)) =
      ((K.encrypt m₁ r₁).val : ZMod (K.p ^ 2)) * ((K.encrypt m₂ r₂).val : ZMod (K.p ^ 2))⁻¹ := by
    have h1 : hhom (K.encrypt m₁ r₁ * (K.encrypt m₂ r₂)⁻¹) =
        ((K.encrypt m₁ r₁ * (K.encrypt m₂ r₂)⁻¹).val : ZMod (K.p ^ 2)) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    rw [← h1, map_mul, ← hred_inv]
    simp only [hhom, ZMod.castHom_apply, ZMod.cast_eq_val]
  have hunit_red₂ : IsUnit ((K.encrypt m₂ r₂).val : ZMod (K.p ^ 2)) := by
    have h1 : hhom (K.encrypt m₂ r₂) = ((K.encrypt m₂ r₂).val : ZMod (K.p ^ 2)) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    rw [← h1]
    exact hunit₂.map hhom
  obtain ⟨v₂, hv₂⟩ := hunit_red₂
  have hinv_pow : (((K.encrypt m₂ r₂).val : ZMod (K.p ^ 2))⁻¹) ^ (K.p - 1) =
      (((K.encrypt m₂ r₂).val : ZMod (K.p ^ 2)) ^ (K.p - 1))⁻¹ := by
    rw [← hv₂, ZMod.inv_coe_unit, ← Units.val_pow_eq_pow_val, inv_pow, ← ZMod.inv_coe_unit,
      Units.val_pow_eq_pow_val]
  let m₂_neg : ℕ := K.p - (m₂ * k) % K.p
  have hinv_one :
      (1 + ((m₂ * k : ℕ) : ZMod (K.p ^ 2)) * (K.p : ZMod (K.p ^ 2)))⁻¹ =
        1 + (m₂_neg : ZMod (K.p ^ 2)) * (K.p : ZMod (K.p ^ 2)) := by
    have hmul_one :
        (1 + ((m₂ * k : ℕ) : ZMod (K.p ^ 2)) * (K.p : ZMod (K.p ^ 2))) *
          (1 + (m₂_neg : ZMod (K.p ^ 2)) * (K.p : ZMod (K.p ^ 2))) = 1 := by
      have hp2 : (K.p : ZMod (K.p ^ 2)) * (K.p : ZMod (K.p ^ 2)) = 0 := by
        rw [← pow_two, ← Nat.cast_pow, ZMod.natCast_self]
      have hdvd : K.p ∣ m₂ * k + m₂_neg := by
        have hlt : (m₂ * k) % K.p < K.p := Nat.mod_lt _ K.hp.pos
        have hdiv : m₂ * k = K.p * (m₂ * k / K.p) + (m₂ * k) % K.p := (Nat.div_add_mod _ _).symm
        refine ⟨m₂ * k / K.p + 1, ?_⟩
        rw [mul_add, mul_one]
        omega
      obtain ⟨t, ht⟩ := hdvd
      have hterm0 : (((m₂ * k : ℕ) : ZMod (K.p ^ 2)) + (m₂_neg : ZMod (K.p ^ 2))) *
          (K.p : ZMod (K.p ^ 2)) = 0 := by
        rw [← Nat.cast_add, ht, Nat.cast_mul, mul_assoc, mul_comm (t : ZMod (K.p ^ 2)),
          ← mul_assoc, hp2, zero_mul]
      calc (1 + ((m₂ * k : ℕ) : ZMod (K.p ^ 2)) * K.p) *
            (1 + (m₂_neg : ZMod (K.p ^ 2)) * K.p)
          = 1 + (((m₂ * k : ℕ) : ZMod (K.p ^ 2)) + (m₂_neg : ZMod (K.p ^ 2))) * K.p +
              ((m₂ * k : ℕ) : ZMod (K.p ^ 2)) * (m₂_neg : ZMod (K.p ^ 2)) * (K.p * K.p) := by ring
        _ = 1 := by rw [hterm0, hp2, mul_zero, add_zero, add_zero]
    obtain ⟨w, hw⟩ := IsUnit.of_mul_eq_one _ hmul_one
    rw [← hw, ZMod.inv_coe_unit]
    calc ((w⁻¹ : (ZMod (K.p ^ 2))ˣ) : ZMod (K.p ^ 2))
        = ((w⁻¹ : (ZMod (K.p ^ 2))ˣ) : ZMod (K.p ^ 2)) *
            ((w : ZMod (K.p ^ 2)) * (1 + (m₂_neg : ZMod (K.p ^ 2)) * K.p)) := by
            rw [hw, hmul_one, mul_one]
      _ = 1 + (m₂_neg : ZMod (K.p ^ 2)) * K.p := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hpow_tot : ((K.encrypt m₁ r₁ * (K.encrypt m₂ r₂)⁻¹).val : ZMod (K.p ^ 2)) ^ (K.p - 1) =
      1 + (((m₁ * k + m₂_neg : ℕ) : ZMod (K.p ^ 2)) * (K.p : ZMod (K.p ^ 2))) := by
    rw [hred_comb, mul_pow, hinv_pow, hred_enc m₁ r₁, hred_enc m₂ r₂, hinv_one]
    have hp2 : (K.p : ZMod (K.p ^ 2)) * (K.p : ZMod (K.p ^ 2)) = 0 := by
      rw [← pow_two, ← Nat.cast_pow, ZMod.natCast_self]
    push_cast
    calc (1 + (m₁ : ZMod (K.p ^ 2)) * k * K.p) * (1 + (m₂_neg : ZMod (K.p ^ 2)) * K.p)
        = 1 + ((m₁ : ZMod (K.p ^ 2)) * k + (m₂_neg : ZMod (K.p ^ 2))) * K.p +
            (m₁ : ZMod (K.p ^ 2)) * k * (m₂_neg : ZMod (K.p ^ 2)) * (K.p * K.p) := by ring
      _ = 1 + ((m₁ : ZMod (K.p ^ 2)) * k + (m₂_neg : ZMod (K.p ^ 2))) * K.p := by
            rw [hp2, mul_zero, add_zero]
  rw [decrypt, hpow_tot, ouL_one_add_mul K.hp.one_lt, Nat.cast_add]
  have hneg : (m₂_neg : ZMod K.p) = -((m₂ * k : ℕ) : ZMod K.p) := by
    have hle : (m₂ * k) % K.p ≤ K.p := (Nat.mod_lt _ K.hp.pos).le
    simp only [m₂_neg, Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
  rw [hneg, Nat.cast_mul, Nat.cast_mul, ← sub_eq_add_neg, ← sub_mul, mul_assoc,
    mul_inv_cancel₀ hk_ne, mul_one]

end OkamotoUchiyamaKey

/-! ### Section 3.4: Naccache–Stern Knapsack Cryptosystem (`main.tex:376-400`) -/

/-- Naccache–Stern knapsack key pair (`main.tex:376-389`): prime `p`, `n` distinct primes
`p_0, ..., p_{n-1}` with `∏ p_i < p`, and secret `s` coprime to `p - 1`. -/
@[ext]
structure NaccacheSternKey where
  /-- Modulus prime `p`. -/
  p : ℕ
  /-- Message bit-length `n`. -/
  n : ℕ
  /-- Secret exponent `s` coprime to `p - 1`. -/
  s : ℕ
  /-- Distinct prime factors `p_0, ..., p_{n-1}`. -/
  primes : Fin n → ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Each `primes i` is prime. -/
  hprimes : ∀ i, (primes i).Prime
  /-- The primes `primes i` are pairwise distinct. -/
  hinj : Function.Injective primes
  /-- Knapsack product bound `∏ i, primes i < p` (`main.tex:380`). -/
  hprod_lt : (∏ i : Fin n, primes i) < p
  /-- `gcd(s, p - 1) = 1` (`main.tex:385`). -/
  hs : s.Coprime (p - 1)

namespace NaccacheSternKey

/-- Public key element `v_i = p_i^(s⁻¹ mod (p - 1)) mod p` (`main.tex:389`). -/
def pubKey (K : NaccacheSternKey) (i : Fin K.n) : ZMod K.p :=
  (K.primes i : ZMod K.p) ^ (((K.s : ZMod (K.p - 1))⁻¹).val)

/-- Naccache–Stern encryption `c = ∏ i, v_i^(m_i) mod p` (`main.tex:393`). -/
def encrypt (K : NaccacheSternKey) (m : ℕ) : ZMod K.p :=
  ∏ i : Fin K.n, (K.pubKey i) ^ (if m.testBit i.val then 1 else 0)

/-- Naccache–Stern decryption (`main.tex:398`):
`m = ∑ i, 2^i * (gcd(p_i, c^s mod p) - 1) / (p_i - 1)`. -/
def decrypt (K : NaccacheSternKey) (c : ZMod K.p) : ℕ :=
  ∑ i : Fin K.n, 2 ^ i.val * ((Nat.gcd (K.primes i) (c ^ K.s).val - 1) / (K.primes i - 1))

private lemma prime_lt_p (K : NaccacheSternKey) (i : Fin K.n) : K.primes i < K.p := by
  have hle : K.primes i ≤ ∏ j : Fin K.n, K.primes j := by
    have hprod_pos : ∀ j : Fin K.n, 0 < K.primes j := fun j ↦ (K.hprimes j).pos
    calc K.primes i
        = K.primes i * 1 := (mul_one _).symm
      _ ≤ K.primes i * ∏ j ∈ Finset.univ.erase i, K.primes j := by
            apply Nat.mul_le_mul_left
            exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hprod_pos j).ne')
      _ = ∏ j : Fin K.n, K.primes j :=
            Finset.mul_prod_erase Finset.univ K.primes (Finset.mem_univ i)
  exact lt_of_le_of_lt hle K.hprod_lt

private lemma pubKey_pow_s (K : NaccacheSternKey) (i : Fin K.n) :
    (K.pubKey i) ^ K.s = (K.primes i : ZMod K.p) := by
  have : Fact K.p.Prime := ⟨K.hp⟩
  have hpi_lt : K.primes i < K.p := prime_lt_p K i
  have hp_gt2 : 2 < K.p := lt_of_le_of_lt (K.hprimes i).two_le hpi_lt
  have : NeZero (K.p - 1) := ⟨by omega⟩
  set d : ℕ := ((K.s : ZMod (K.p - 1))⁻¹).val
  have hsd_one : (K.s : ZMod (K.p - 1)) * (d : ZMod (K.p - 1)) = 1 := by
    rw [ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr K.hs)
  have hmod1 : d * K.s ≡ 1 [MOD K.p - 1] := by
    have hcast : ((d * K.s : ℕ) : ZMod (K.p - 1)) = ((1 : ℕ) : ZMod (K.p - 1)) := by
      rw [Nat.cast_mul, mul_comm, hsd_one, Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hds_pos : 1 ≤ d * K.s := by
    by_contra h0
    have hz : d * K.s = 0 := by omega
    rw [hz] at hmod1
    have h1 : 0 = 1 % (K.p - 1) := hmod1
    rw [Nat.mod_eq_of_lt (by omega : 1 < K.p - 1)] at h1
    omega
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hds_pos).mp hmod1.symm
  have hds_eq : d * K.s = 1 + (K.p - 1) * k := by omega
  have hpi_ne : (K.primes i : ZMod K.p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff (K.primes i) K.p).mp h0
    have hle := Nat.le_of_dvd (K.hprimes i).pos hdvd
    omega
  rw [pubKey, ← pow_mul, hds_eq, pow_add, pow_one, pow_mul,
    ZMod.pow_card_sub_one_eq_one hpi_ne, one_pow, mul_one]

private lemma sum_testBit_eq :
    ∀ (n m : ℕ), m < 2 ^ n →
      (∑ i : Fin n, 2 ^ i.val * (if m.testBit i.val then 1 else 0)) = m
  | 0, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0
    simp
  | n + 1, m, hm => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
    have hhalf : m / 2 < 2 ^ n := by
      rw [pow_succ'] at hm
      omega
    have hih := sum_testBit_eq n (m / 2) hhalf
    have hsucc :
        (∑ i : Fin n, 2 ^ (i.val + 1) * (if m.testBit (i.val + 1) then 1 else 0)) =
          2 * (∑ i : Fin n, 2 ^ i.val * (if (m / 2).testBit i.val then 1 else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ', mul_assoc, Nat.testBit_succ]
    rw [hsucc, hih]
    have hbit0 : (if m.testBit 0 then 1 else 0) = m % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    change (if m.testBit 0 then 1 else 0) + 2 * (m / 2) = m
    rw [hbit0]
    omega

private lemma decrypt_of_prod_lt (K : NaccacheSternKey) (exps : Fin K.n → ℕ)
    (hprod : (∏ i : Fin K.n, (K.primes i) ^ exps i) < K.p) :
    K.decrypt (∏ i : Fin K.n, (K.pubKey i) ^ exps i) =
      ∑ i : Fin K.n, 2 ^ i.val * (if 0 < exps i then 1 else 0) := by
  have : NeZero K.p := ⟨K.hp.pos.ne'⟩
  have hpow_s :
      (∏ i : Fin K.n, (K.pubKey i) ^ exps i) ^ K.s =
        ((∏ i : Fin K.n, (K.primes i) ^ exps i : ℕ) : ZMod K.p) := by
    rw [← Finset.prod_pow, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← pow_mul, mul_comm (exps i) K.s, pow_mul, pubKey_pow_s, Nat.cast_pow]
  rw [decrypt, hpow_s, ZMod.val_natCast_of_lt hprod]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hexp
  · have hdvd : K.primes i ∣ ∏ j : Fin K.n, (K.primes j) ^ exps j := by
      have h1 : K.primes i ∣ (K.primes i) ^ exps i := dvd_pow_self (K.primes i) (by omega)
      exact dvd_trans h1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    rw [Nat.gcd_eq_left hdvd, Nat.div_self (by have := (K.hprimes i).two_le; omega)]
  · have hcop : (K.primes i).Coprime (∏ j : Fin K.n, (K.primes j) ^ exps j) := by
      refine Nat.Coprime.prod_right fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji
        have he0 : exps j = 0 := by omega
        rw [he0, pow_zero]
        exact Nat.coprime_one_right _
      · exact ((Nat.coprime_primes (K.hprimes i) (K.hprimes j)).mpr
          (K.hinj.ne (Ne.symm hji))).pow_right _
    rw [hcop.gcd_eq_one, Nat.sub_self, Nat.zero_div]

/-- **Correctness of Naccache–Stern knapsack decryption (`main.tex:393, 398`)**: for every
message `m < 2 ^ K.n`, `K.decrypt (K.encrypt m) = m`. -/
theorem decrypt_encrypt (K : NaccacheSternKey) {m : ℕ} (hm : m < 2 ^ K.n) :
    K.decrypt (K.encrypt m) = m := by
  have hprod : (∏ i : Fin K.n, (K.primes i) ^ (if m.testBit i.val then 1 else 0)) < K.p := by
    calc (∏ i : Fin K.n, (K.primes i) ^ (if m.testBit i.val then 1 else 0))
        ≤ ∏ i : Fin K.n, K.primes i := by
          refine Finset.prod_le_prod fun i _ ↦ ?_
          split_ifs
          · rw [pow_one]
          · rw [pow_zero]; exact (K.hprimes i).pos
      _ < K.p := K.hprod_lt
  rw [encrypt, decrypt_of_prod_lt K _ hprod]
  have hbits :
      (∑ i : Fin K.n, 2 ^ i.val * (if 0 < (if m.testBit i.val then 1 else 0) then 1 else 0)) =
        ∑ i : Fin K.n, 2 ^ i.val * (if m.testBit i.val then 1 else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases m.testBit i.val <;> simp
  rw [hbits, sum_testBit_eq K.n m hm]

/-- **Ciphertext product in Naccache–Stern knapsack computes bitwise OR**: when
`∏ p_i^(m₁_i + m₂_i) < p`, decrypting `encrypt m₁ * encrypt m₂` returns `m₁ ||| m₂` (which
equals `m₁ + m₂` iff `m₁` and `m₂` have disjoint bit supports). -/
theorem decrypt_mul_eq_or (K : NaccacheSternKey) {m₁ m₂ : ℕ}
    (hm₁ : m₁ < 2 ^ K.n) (hm₂ : m₂ < 2 ^ K.n)
    (hprod : (∏ i : Fin K.n, (K.primes i) ^
      ((if m₁.testBit i.val then 1 else 0) + (if m₂.testBit i.val then 1 else 0))) < K.p) :
    K.decrypt (K.encrypt m₁ * K.encrypt m₂) = m₁ ||| m₂ := by
  have hmul : K.encrypt m₁ * K.encrypt m₂ =
      ∏ i : Fin K.n, (K.pubKey i) ^
        ((if m₁.testBit i.val then 1 else 0) + (if m₂.testBit i.val then 1 else 0)) := by
    simp only [encrypt, ← Finset.prod_mul_distrib, ← pow_add]
  rw [hmul, decrypt_of_prod_lt K _ hprod]
  have hor_lt : (m₁ ||| m₂) < 2 ^ K.n := Nat.or_lt_two_pow hm₁ hm₂
  have hbits :
      (∑ i : Fin K.n, 2 ^ i.val *
        (if 0 < (if m₁.testBit i.val then 1 else 0) + (if m₂.testBit i.val then 1 else 0)
          then 1 else 0)) =
        ∑ i : Fin K.n, 2 ^ i.val * (if (m₁ ||| m₂).testBit i.val then 1 else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.testBit_or]
    cases m₁.testBit i.val <;> cases m₂.testBit i.val <;> simp
  rw [hbits, sum_testBit_eq K.n (m₁ ||| m₂) hor_lt]

end NaccacheSternKey

/-- **Counterexample to unrestricted additive homomorphism of Naccache–Stern knapsack
(`main.tex:244, 376-399`)**: with `p = 11`, `n = 2`, primes `[2, 3]` (`2 * 3 = 6 < 11`), `s = 3`,
and `m₁ = m₂ = 1`, multiplying ciphertexts decrypts to `1 ||| 1 = 1 ≠ 2 = 1 + 1`. -/
theorem ns_knapsack_not_additive_counterexample :
    ∃ K : NaccacheSternKey,
      1 < 2 ^ K.n ∧ K.decrypt (K.encrypt 1 * K.encrypt 1) ≠ 1 + 1 := by
  let K : NaccacheSternKey :=
    { p := 11
      n := 2
      s := 3
      primes := ![2, 3]
      hp := by norm_num
      hprimes := fun i ↦ by fin_cases i <;> norm_num
      hinj := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
      hprod_lt := by decide
      hs := by decide }
  refine ⟨K, by decide, ?_⟩
  have hprod :
      (∏ i : Fin K.n, (K.primes i) ^
        ((if (1 : ℕ).testBit i.val then 1 else 0) + (if (1 : ℕ).testBit i.val then 1 else 0))) <
        K.p := by
    decide
  rw [K.decrypt_mul_eq_or (by decide) (by decide) hprod]
  decide

/-! ### Section 3.5: Goldwasser–Micali (`main.tex:401-443`) -/

/-- Goldwasser–Micali key pair (`main.tex:406-428`): distinct odd primes `p, q`, modulus
`N = p * q`, and pseudosquare `a` satisfying `(a / p) = (a / q) = -1`. -/
@[ext]
structure GoldwasserMicaliKey where
  /-- First odd prime `p`. -/
  p : ℕ
  /-- Second odd prime `q`. -/
  q : ℕ
  /-- Public pseudosquare `a` (`(a / p) = (a / q) = -1`). -/
  a : ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Primality of `q`. -/
  hq : q.Prime
  /-- Distinctness of `p` and `q`. -/
  hne : p ≠ q
  /-- `p` is odd (`2 < p`). -/
  hp2 : 2 < p
  /-- `q` is odd (`2 < q`). -/
  hq2 : 2 < q
  /-- `a` is a quadratic non-residue modulo `p` (`main.tex:426`). -/
  hleg_p : @legendreSym p ⟨hp⟩ (a : ℤ) = -1
  /-- `a` is a quadratic non-residue modulo `q` (`main.tex:426`). -/
  hleg_q : @legendreSym q ⟨hq⟩ (a : ℤ) = -1

namespace GoldwasserMicaliKey

/-- Public modulus `N = p * q` (`main.tex:407`). -/
def N (K : GoldwasserMicaliKey) : ℕ :=
  K.p * K.q

/-- `0 < K.N`. -/
theorem N_pos (K : GoldwasserMicaliKey) : 0 < K.N :=
  Nat.mul_pos K.hp.pos K.hq.pos

/-- `1 < K.N`. -/
theorem one_lt_N (K : GoldwasserMicaliKey) : 1 < K.N := by
  have hp2 := K.hp2
  have hq2 := K.hq2
  unfold N
  nlinarith

/-- The pseudosquare `a` is coprime to `N = p * q`. -/
theorem coprime_a (K : GoldwasserMicaliKey) : K.a.Coprime K.N := by
  have hp_ndvd : ¬ K.p ∣ K.a := by
    intro hdvd
    have h0 : ((K.a : ℤ) : ZMod K.p) = 0 := by
      rw [Int.cast_natCast]
      exact (ZMod.natCast_eq_zero_iff K.a K.p).mpr hdvd
    have : Fact K.p.Prime := ⟨K.hp⟩
    have hleg0 : legendreSym K.p (K.a : ℤ) = 0 := (legendreSym.eq_zero_iff K.p K.a).mpr h0
    have := K.hleg_p
    omega
  have hq_ndvd : ¬ K.q ∣ K.a := by
    intro hdvd
    have h0 : ((K.a : ℤ) : ZMod K.q) = 0 := by
      rw [Int.cast_natCast]
      exact (ZMod.natCast_eq_zero_iff K.a K.q).mpr hdvd
    have : Fact K.q.Prime := ⟨K.hq⟩
    have hleg0 : legendreSym K.q (K.a : ℤ) = 0 := (legendreSym.eq_zero_iff K.q K.a).mpr h0
    have := K.hleg_q
    omega
  exact ((K.hp.coprime_iff_not_dvd.mpr hp_ndvd).symm).mul_right
    ((K.hq.coprime_iff_not_dvd.mpr hq_ndvd).symm)

/-- Pseudosquare property (`main.tex:416-420`): `u^2 ≡ a [MOD p]` and `u^2 ≡ a [MOD q]` have no
solutions in `ZMod p` or `ZMod q`. -/
theorem pseudosquare_no_solutions (K : GoldwasserMicaliKey) :
    (∀ u : ZMod K.p, u ^ 2 ≠ (K.a : ZMod K.p)) ∧
      (∀ u : ZMod K.q, u ^ 2 ≠ (K.a : ZMod K.q)) := by
  have : Fact K.p.Prime := ⟨K.hp⟩
  have : Fact K.q.Prime := ⟨K.hq⟩
  constructor
  · intro u hu
    have hsq : IsSquare ((K.a : ℤ) : ZMod K.p) := by
      rw [Int.cast_natCast]
      exact ⟨u, by rw [← pow_two, hu]⟩
    exact ((legendreSym.eq_neg_one_iff K.p).mp K.hleg_p) hsq
  · intro u hu
    have hsq : IsSquare ((K.a : ℤ) : ZMod K.q) := by
      rw [Int.cast_natCast]
      exact ⟨u, by rw [← pow_two, hu]⟩
    exact ((legendreSym.eq_neg_one_iff K.q).mp K.hleg_q) hsq

/-- Goldwasser–Micali 1-bit encryption (`main.tex:435-436`):
`c = r^2 mod N` if `m = false` (`0`), `c = a * r^2 mod N` if `m = true` (`1`). -/
def encrypt (K : GoldwasserMicaliKey) (m : Bool) (r : ℕ) : ZMod K.N :=
  (if m then (K.a : ZMod K.N) else 1) * (r : ZMod K.N) ^ 2

/-- Every valid Goldwasser–Micali bit ciphertext is a unit in `ZMod K.N`. -/
theorem isUnit_encrypt (K : GoldwasserMicaliKey) (m : Bool) {r : ℕ} (hr : r.Coprime K.N) :
    IsUnit (K.encrypt m r) := by
  have : NeZero K.N := ⟨K.N_pos.ne'⟩
  have hu_base : IsUnit (if m then (K.a : ZMod K.N) else 1) := by
    cases m
    · exact isUnit_one
    · exact (ZMod.isUnit_iff_coprime _ _).mpr K.coprime_a
  exact hu_base.mul (((ZMod.isUnit_iff_coprime _ _).mpr hr).pow 2)

/-- Goldwasser–Micali decryption (`main.tex:439-443`): returns `true` (`m = 1`) iff
`(c / p) = -1`, and `false` (`m = 0`) when `(c / p) = 1`. -/
def decrypt (K : GoldwasserMicaliKey) (c : ZMod K.N) : Bool :=
  decide (@legendreSym K.p ⟨K.hp⟩ (c.val : ℤ) = -1)

private lemma legendre_encrypt (K : GoldwasserMicaliKey) (m : Bool) {r : ℕ}
    (hr : r.Coprime K.N) :
    @legendreSym K.p ⟨K.hp⟩ ((K.encrypt m r).val : ℤ) = if m then -1 else 1 := by
  have : Fact K.p.Prime := ⟨K.hp⟩
  have : NeZero K.N := ⟨K.N_pos.ne'⟩
  have hr_ne_p : ((r : ℤ) : ZMod K.p) ≠ 0 := by
    rw [Int.cast_natCast]
    intro h0
    have hdvd : K.p ∣ r := (ZMod.natCast_eq_zero_iff r K.p).mp h0
    have hrp : r.Coprime K.p := hr.coprime_dvd_right (dvd_mul_right K.p K.q)
    have h1 := Nat.dvd_gcd hdvd (dvd_refl K.p)
    rw [hrp.gcd_eq_one] at h1
    exact K.hp.ne_one (Nat.dvd_one.mp h1)
  have hcast :
      (((K.encrypt m r).val : ℤ) : ZMod K.p) =
        (if m then ((K.a : ℤ) : ZMod K.p) else 1) * ((r : ℤ) : ZMod K.p) ^ 2 := by
    let hhom : ZMod K.N →+* ZMod K.p :=
      ZMod.castHom (show K.p ∣ K.N from dvd_mul_right K.p K.q) (ZMod K.p)
    have h1 : hhom (K.encrypt m r) = ((K.encrypt m r).val : ZMod K.p) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    rw [Int.cast_natCast, ← h1]
    cases m <;> simp [encrypt]
  cases m with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hcast ⊢
    have hEq : (((K.encrypt false r).val : ℤ) : ZMod K.p) = (((r : ℤ) ^ 2 : ℤ) : ZMod K.p) := by
      simpa only [Int.cast_pow] using hcast
    have hleg : legendreSym K.p ((K.encrypt false r).val : ℤ) = legendreSym K.p ((r : ℤ) ^ 2) := by
      simp only [legendreSym, hEq]
    rw [hleg, legendreSym.sq_one' K.p hr_ne_p]
  | true =>
    simp only [↓reduceIte] at hcast ⊢
    have hEq : (((K.encrypt true r).val : ℤ) : ZMod K.p) =
        (((K.a : ℤ) * (r : ℤ) ^ 2 : ℤ) : ZMod K.p) := by
      simpa only [Int.cast_mul, Int.cast_pow] using hcast
    have hleg : legendreSym K.p ((K.encrypt true r).val : ℤ) =
        legendreSym K.p ((K.a : ℤ) * (r : ℤ) ^ 2) := by
      simp only [legendreSym, hEq]
    rw [hleg, legendreSym.mul, K.hleg_p, legendreSym.sq_one' K.p hr_ne_p, mul_one]

/-- **Correctness of Goldwasser–Micali decryption (`main.tex:435-443`)**: for every bit `m` and
randomizer `r` coprime to `N`, `K.decrypt (K.encrypt m r) = m`. -/
theorem decrypt_encrypt (K : GoldwasserMicaliKey) (m : Bool) {r : ℕ} (hr : r.Coprime K.N) :
    K.decrypt (K.encrypt m r) = m := by
  rw [decrypt, legendre_encrypt K m hr]
  cases m <;> decide

/-- **XOR homomorphic correctness of Goldwasser–Micali (`main.tex:402`)**: multiplying two
ciphertexts modulo `N` decrypts to `b₁ ^^ b₂`. -/
theorem decrypt_mul (K : GoldwasserMicaliKey) (b₁ b₂ : Bool) {r₁ r₂ : ℕ}
    (hr₁ : r₁.Coprime K.N) (hr₂ : r₂.Coprime K.N) :
    K.decrypt (K.encrypt b₁ r₁ * K.encrypt b₂ r₂) = (b₁ ^^ b₂) := by
  have hmul :
      K.encrypt b₁ r₁ * K.encrypt b₂ r₂ =
        K.encrypt (b₁ ^^ b₂) ((if b₁ && b₂ then K.a else 1) * r₁ * r₂) := by
    simp only [encrypt]
    cases b₁ <;> cases b₂ <;> simp <;> ring
  have hcop : ((if b₁ && b₂ then K.a else 1) * r₁ * r₂).Coprime K.N := by
    cases b₁ <;> cases b₂
    · simpa using hr₁.mul_left hr₂
    · simpa using hr₁.mul_left hr₂
    · simpa using hr₁.mul_left hr₂
    · simpa using (K.coprime_a.mul_left hr₁).mul_left hr₂
  rw [hmul, decrypt_encrypt K (b₁ ^^ b₂) hcop]

/-- Multi-bit XOR homomorphic correctness of Goldwasser–Micali (`main.tex:402, 524-547`):
componentwise ciphertext multiplication decrypts to componentwise XOR on bit lists. -/
theorem decryptBits_xor (K : GoldwasserMicaliKey) (bits₁ bits₂ : List Bool)
    (r₁ r₂ : ℕ → ℕ)
    (hr₁ : ∀ i < bits₁.length, (r₁ i).Coprime K.N)
    (hr₂ : ∀ i < bits₂.length, (r₂ i).Coprime K.N) :
    let enc₁ := (List.range bits₁.length).map fun i ↦ K.encrypt (bits₁.getD i false) (r₁ i)
    let enc₂ := (List.range bits₂.length).map fun i ↦ K.encrypt (bits₂.getD i false) (r₂ i)
    (List.zipWith (· * ·) enc₁ enc₂).map K.decrypt = List.zipWith xor bits₁ bits₂ := by
  dsimp only
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi₁ : i < bits₁.length := by
      simp only [List.length_map, List.length_zipWith, List.length_range] at h1
      omega
    have hi₂ : i < bits₂.length := by
      simp only [List.length_map, List.length_zipWith, List.length_range] at h1
      omega
    simp only [List.getElem_map, List.getElem_zipWith, List.getElem_range]
    have hg₁ : bits₁.getD i false = bits₁[i] := by simp [List.getD, hi₁]
    have hg₂ : bits₂.getD i false = bits₂[i] := by simp [List.getD, hi₂]
    rw [hg₁, hg₂]
    exact K.decrypt_mul bits₁[i] bits₂[i] (hr₁ i hi₁) (hr₂ i hi₂)

end GoldwasserMicaliKey

/-- Multi-bit Word-IND-CPA privacy lifting via
`CslibFrontier.Crypto.Computational.Encryption.Bitwise`:
any PPT 1-bit IND-CPA scheme (such as Goldwasser–Micali) lifted bit-by-bit via
`Encryption.bitwiseEncrypt` achieves multi-bit `WordINDCPA` security for 32-bit IPv4 addresses. -/
theorem bitwise_wordINDCPA_of_indcpa {keyGen : ℕ → Cslib.ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → Cslib.ProbComp (List Bool)}
    (hkeyGen : Cslib.Probability.IsPPTOn Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) keyGen)
    (hencrypt : Cslib.Probability.IsPPTOn (encKeyedInput Turing.MultiTapeTM.encBool)
      Turing.MultiTapeTM.encBits (fun ⟨n, pk, b⟩ ↦ encrypt n pk b))
    (hsec : Encryption.INDCPA keyGen encrypt) :
    Encryption.WordINDCPA keyGen (Encryption.bitwiseEncrypt encrypt) :=
  Encryption.INDCPA.wordINDCPA_bitwiseEncrypt hkeyGen hencrypt hsec

/-- Verification of the paper's concrete Goldwasser–Micali XOR example (`main.tex:402`):
for `17 = 10001₂` and `16 = 10000₂`, homomorphic ciphertext multiplication bit-by-bit decrypts
to `00001₂ = 1`. -/
theorem gm_example_17_xor_16 (K : GoldwasserMicaliKey) :
    let bits17 : List Bool := [true, false, false, false, true]
    let bits16 : List Bool := [true, false, false, false, false]
    let cts := List.zipWith (· * ·)
      (bits17.map fun b ↦ K.encrypt b 1) (bits16.map fun b ↦ K.encrypt b 1)
    cts.map K.decrypt = [false, false, false, false, true] := by
  have h1 : Nat.Coprime 1 K.N := Nat.coprime_one_left _
  simp [K.decrypt_mul _ _ h1 h1]

/-! ### Concrete Non-Degenerate Witnesses -/

/-- Non-degenerate intended-domain witness for `BenalohKey` (`p = 7`, `q = 11`, `n = 77`,
prime block size `r = 3`, generator `y = 2`). -/
def benalohWitnessKey : BenalohKey where
  p := 7
  q := 11
  r := 3
  y := 2
  hp := by norm_num
  hq := by norm_num
  hne := by decide
  hr := by decide
  hr_dvd := by decide
  hr_cop_p := by decide
  hr_cop_q := by decide
  hy := by decide
  hord := benaloh_orderOf_eq_of_prime (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)

/-- Non-degenerate intended-domain witness for `OkamotoUchiyamaKey` (`p = 11`, `q = 13`, `g = 2`,
satisfying `2^10 ≠ 1` in `ZMod 121`). -/
def okamotoUchiyamaWitnessKey : OkamotoUchiyamaKey where
  p := 11
  q := 13
  g := 2
  hp := by norm_num
  hq := by norm_num
  hne := by decide
  hg := by decide
  hgp := by decide

/-- Non-degenerate intended-domain witness for `NaccacheSternKey` (`n = 4`, first four primes
`2, 3, 5, 7` with product `210 < p = 211`, secret `s = 13` coprime to `210`). -/
def naccacheSternWitnessKey : NaccacheSternKey where
  p := 211
  n := 4
  s := 13
  primes := ![2, 3, 5, 7]
  hp := by norm_num
  hprimes := fun i ↦ by fin_cases i <;> norm_num
  hinj := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  hprod_lt := by decide
  hs := by decide

/-- Non-degenerate intended-domain witness for `GoldwasserMicaliKey` (`p = 11`, `q = 19`,
Blum modulus `N = 209`, pseudosquare `a = 208 ≡ -1 [MOD 209]`). -/
def gmWitnessKey : GoldwasserMicaliKey where
  p := 11
  q := 19
  a := 208
  hp := by norm_num
  hq := by norm_num
  hne := by decide
  hp2 := by decide
  hq2 := by decide
  hleg_p := by
    have hEq : ((208 : ℤ) : ZMod 11) = ((-1 : ℤ) : ZMod 11) := by decide
    have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    change legendreSym 11 (208 : ℤ) = -1
    have hleg : legendreSym 11 (208 : ℤ) = legendreSym 11 (-1) := by
      simp only [legendreSym, hEq]
    rw [hleg, legendreSym.at_neg_one (by decide)]
    decide
  hleg_q := by
    have hEq : ((208 : ℤ) : ZMod 19) = ((-1 : ℤ) : ZMod 19) := by decide
    have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    change legendreSym 19 (208 : ℤ) = -1
    have hleg : legendreSym 19 (208 : ℤ) = legendreSym 19 (-1) := by
      simp only [legendreSym, hEq]
    rw [hleg, legendreSym.at_neg_one (by decide)]
    decide

end Papers.arxiv_2502_16272
