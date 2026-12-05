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

public import CslibFrontier.Crypto.Computational.Paillier.Algebra
public import Papers.arxiv_2503_05850.Defs
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Okamoto–Uchiyama Cryptosystem: Homomorphic Properties and Decryption

This module formalizes Section 2.3 of Serengil and Ozpinar (`arXiv:2503.05850`,
`main.tex:309-395`, Equations `eq:okamoto_generic` through `eq:okamoto_scalar_3`), together with
full Okamoto–Uchiyama key parameters and decryption modulo `p` (`main.tex:394`), and a compiling
witness for the prose slip on `main.tex:387`.

## Main definitions

* `Papers.arxiv_2503_05850.okamotoUchiyamaEncryptMod`: Equation `eq:okamoto_generic` in `ZMod n`.
* `Papers.arxiv_2503_05850.okamotoUchiyamaEncryptNat`: Equation `eq:okamoto_generic` modulo `n`.
* `Papers.arxiv_2503_05850.OkamotoUchiyamaKey`: valid Okamoto–Uchiyama key parameters
  `(p, q, g)` with `n = p ^ 2 * q`, `gcd(g, n) = 1`, and `L_p(g ^ (p - 1) mod p ^ 2) ≠ 0`.
* `Papers.arxiv_2503_05850.OkamotoUchiyamaKey.toAdditivePHE`: `AdditivePHE` instantiation over
  `ZMod key.p`.

## Main results

* `Papers.arxiv_2503_05850.okamotoUchiyamaEncryptMod_mul`: additive homomorphism
  (`eq:okamoto_c1`–`eq:okamoto_summary`).
* `Papers.arxiv_2503_05850.okamotoUchiyamaEncryptMod_pow`: scalar multiplication
  (`eq:okamoto_scalar_1`–`eq:okamoto_scalar_3`).
* `Papers.arxiv_2503_05850.okamotoUchiyama_scalar_pow_randomness_counterexample`: concrete
  counterexample showing that the prose phrasing `r₁ ^ k` on `main.tex:387` fails, confirming
  Equation `eq:okamoto_scalar_3` (`r₁ * k`, `main.tex:391`).
* `Papers.arxiv_2503_05850.OkamotoUchiyamaKey.decrypt_encrypt`: full decryption correctness
  (`main.tex:394`).
* `Papers.arxiv_2503_05850.okamotoUchiyama_nonvacuity_witness`: unconditional witness at
  `p = 5, q = 7, n = 175, g = 2`.
-/

public section

namespace Papers.arxiv_2503_05850

open Cslib.Crypto.Paillier

/-! ### Algebraic Okamoto–Uchiyama Equations (`main.tex:313-392`) -/

/-- **Equation `eq:okamoto_generic`** (`main.tex:313-316`) in `ZMod n`:
`ε(m, r) = g ^ m * h ^ r (mod n)`. -/
def okamotoUchiyamaEncryptMod (n g h m r : ℕ) : ZMod n :=
  (g : ZMod n) ^ m * (h : ZMod n) ^ r

/-- **Equation `eq:okamoto_generic`** (`main.tex:313-316`) as a natural number modulo `n`:
`ε(m, r) = (g ^ m * h ^ r) mod n`. -/
def okamotoUchiyamaEncryptNat (n g h m r : ℕ) : ℕ :=
  (g ^ m * h ^ r) % n

/-- Casting `okamotoUchiyamaEncryptNat` into `ZMod n` agrees with `okamotoUchiyamaEncryptMod`. -/
@[norm_cast]
theorem natCast_okamotoUchiyamaEncryptNat (n g h m r : ℕ) :
    (okamotoUchiyamaEncryptNat n g h m r : ZMod n) = okamotoUchiyamaEncryptMod n g h m r := by
  simp only [okamotoUchiyamaEncryptNat, okamotoUchiyamaEncryptMod, ZMod.natCast_mod, Nat.cast_mul,
    Nat.cast_pow]

/-- **Equations `eq:okamoto_c1`–`eq:okamoto_summary`** (`main.tex:320-371`):
`ε(m₁, r₁) * ε(m₂, r₂) = ε(m₁ + m₂, r₁ + r₂)` in `ZMod n`. -/
theorem okamotoUchiyamaEncryptMod_mul (n g h m₁ m₂ r₁ r₂ : ℕ) :
    okamotoUchiyamaEncryptMod n g h m₁ r₁ * okamotoUchiyamaEncryptMod n g h m₂ r₂ =
      okamotoUchiyamaEncryptMod n g h (m₁ + m₂) (r₁ + r₂) := by
  simp only [okamotoUchiyamaEncryptMod, pow_add]
  ring

/-- Natural-number modular form of **Equations `eq:okamoto_c1`–`eq:okamoto_summary`**
(`main.tex:320-371`). -/
theorem okamotoUchiyamaEncryptNat_mul_mod (n g h m₁ m₂ r₁ r₂ : ℕ) :
    (okamotoUchiyamaEncryptNat n g h m₁ r₁ * okamotoUchiyamaEncryptNat n g h m₂ r₂) % n =
      okamotoUchiyamaEncryptNat n g h (m₁ + m₂) (r₁ + r₂) := by
  simp only [okamotoUchiyamaEncryptNat, Nat.mul_mod_mod, Nat.mod_mul_mod, pow_add]
  congr 1
  ring

/-- **Equations `eq:okamoto_scalar_1`–`eq:okamoto_scalar_3`** (`main.tex:377-392`):
`ε(m₁, r₁) ^ k = ε(m₁ * k, r₁ * k)` in `ZMod n`. -/
theorem okamotoUchiyamaEncryptMod_pow (n g h m₁ r₁ k : ℕ) :
    okamotoUchiyamaEncryptMod n g h m₁ r₁ ^ k =
      okamotoUchiyamaEncryptMod n g h (m₁ * k) (r₁ * k) := by
  simp only [okamotoUchiyamaEncryptMod, mul_pow, ← pow_mul]

/-- Natural-number modular form of **Equations `eq:okamoto_scalar_1`–`eq:okamoto_scalar_3`**
(`main.tex:377-392`). -/
theorem okamotoUchiyamaEncryptNat_pow_mod (n g h m₁ r₁ k : ℕ) :
    (okamotoUchiyamaEncryptNat n g h m₁ r₁ ^ k) % n =
      okamotoUchiyamaEncryptNat n g h (m₁ * k) (r₁ * k) := by
  rw [okamotoUchiyamaEncryptNat, okamotoUchiyamaEncryptNat, ← Nat.pow_mod, mul_pow, ← pow_mul,
    ← pow_mul]

/-- Encrypted inner product identity for Okamoto–Uchiyama ciphertexts in `ZMod n`. -/
theorem okamotoUchiyamaEncryptMod_prod_pow {ι : Type*} (S : Finset ι) (n g h : ℕ)
    (u v r : ι → ℕ) :
    ∏ i ∈ S, okamotoUchiyamaEncryptMod n g h (u i) (r i) ^ v i =
      okamotoUchiyamaEncryptMod n g h (∑ i ∈ S, u i * v i) (∑ i ∈ S, r i * v i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, okamotoUchiyamaEncryptMod, pow_zero, mul_one]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih,
      okamotoUchiyamaEncryptMod_pow, okamotoUchiyamaEncryptMod_mul]

/-- Formalization note counterexample for the prose sentence on `main.tex:387`: unlike Paillier and
Damgård–Jurik, Okamoto–Uchiyama scalar multiplication multiplies the randomness (`r₁ * k`, as in
Equation `eq:okamoto_scalar_3`, `main.tex:391`) rather than raising it to the `k`-th power
(`r₁ ^ k`). At valid Okamoto–Uchiyama parameters `p = 5`, `q = 7`, `n = 175`, `g = 2`,
`h = 2 ^ 175 mod 175`, `m₁ = 1`, `r₁ = 2`, `k = 3`, we have `ε(m₁, r₁) ^ k ≠ ε(m₁ * k, r₁ ^ k)`. -/
theorem okamotoUchiyama_scalar_pow_randomness_counterexample :
    let n : ℕ := 5 ^ 2 * 7
    let g : ℕ := 2
    let h : ℕ := g ^ n % n
    Nat.Prime 5 ∧ Nat.Prime 7 ∧ g.Coprime n ∧
      logOneAdd 5 ((g : ZMod (5 ^ 2)) ^ (5 - 1)) ≠ 0 ∧
      okamotoUchiyamaEncryptMod n g h 1 2 ^ 3 ≠
        okamotoUchiyamaEncryptMod n g h (1 * 3) (2 ^ 3) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  unfold okamotoUchiyamaEncryptMod
  decide

/-! ### Full Okamoto–Uchiyama Key Structure and Decryption (`main.tex:394`) -/

/-- Valid Okamoto–Uchiyama cryptosystem parameters: prime `p`, positive cofactor `q`, modulus
`n = p ^ 2 * q`, generator `g` coprime to `n` such that `L_p(g ^ (p - 1) mod p ^ 2) ≠ 0`. -/
@[ext]
structure OkamotoUchiyamaKey where
  /-- Prime factor `p` whose square divides the modulus and defines the plaintext space `ZMod p`. -/
  p : ℕ
  /-- Positive cofactor `q` (in cryptographic instantiations, a large prime). -/
  q : ℕ
  /-- Generator `g` of the `p`-Sylow subgroup modulo `p ^ 2`. -/
  g : ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Positivity of `q`. -/
  hq : 0 < q
  /-- `g` is coprime to `p ^ 2 * q`. -/
  hg_coprime : g.Coprime (p ^ 2 * q)
  /-- Non-degeneracy of `g`: `L_p(g ^ (p - 1) mod p ^ 2) ≠ 0` (equivalently
  `g ^ (p - 1) ≢ 1 (mod p ^ 2)`). -/
  hg_order : logOneAdd p ((g : ZMod (p ^ 2)) ^ (p - 1)) ≠ 0

namespace OkamotoUchiyamaKey

/-- The Okamoto–Uchiyama modulus `n = p ^ 2 * q`. -/
abbrev n (key : OkamotoUchiyamaKey) : ℕ :=
  key.p ^ 2 * key.q

/-- Positivity of `key.n = p ^ 2 * q`. -/
theorem n_pos (key : OkamotoUchiyamaKey) : 0 < key.n :=
  Nat.mul_pos (pow_pos key.hp.pos 2) key.hq

/-- `NeZero` instance for `key.p`. -/
theorem p_ne_zero (key : OkamotoUchiyamaKey) : key.p ≠ 0 :=
  key.hp.ne_zero

/-- The generator `g` viewed as a unit in `(ZMod key.n)ˣ`. -/
def gUnit (key : OkamotoUchiyamaKey) : (ZMod key.n)ˣ :=
  ZMod.unitOfCoprime key.g key.hg_coprime

/-- The public key element `h = g ^ n` in `(ZMod key.n)ˣ`. -/
def hUnit (key : OkamotoUchiyamaKey) : (ZMod key.n)ˣ :=
  key.gUnit ^ key.n

/-- Okamoto–Uchiyama encryption in `(ZMod key.n)ˣ`: `E(m, r) = g ^ m * h ^ r`. -/
def encrypt (key : OkamotoUchiyamaKey) (m : ZMod key.p) (r : ℕ) : (ZMod key.n)ˣ :=
  key.gUnit ^ m.val * key.hUnit ^ r

/-- The unit `g` reduced modulo `p ^ 2`. -/
private def gUnitModPSq (key : OkamotoUchiyamaKey) : (ZMod (key.p ^ 2))ˣ :=
  ZMod.unitsMap (dvd_mul_right (key.p ^ 2) key.q) key.gUnit

/-- Okamoto–Uchiyama decryption (`main.tex:394`):
`D(c) = L_p((c mod p ^ 2) ^ (p - 1)) * L_p((g mod p ^ 2) ^ (p - 1))⁻¹` in `ZMod p`. -/
def decrypt (key : OkamotoUchiyamaKey) (c : (ZMod key.n)ˣ) : ZMod key.p :=
  let cPSq : (ZMod (key.p ^ 2))ˣ := ZMod.unitsMap (dvd_mul_right (key.p ^ 2) key.q) c
  logOneAdd key.p ↑(cPSq ^ (key.p - 1)) *
    (logOneAdd key.p ((key.g : ZMod (key.p ^ 2)) ^ (key.p - 1)))⁻¹

/-- Helper: in `ZMod (p ^ 2)` for prime `p`, every unit raised to `p - 1` equals
`1 + logOneAdd p (u ^ (p - 1)) * p`. -/
private theorem unit_pow_pred_eq_one_add {p : ℕ} (hp : p.Prime) (u : (ZMod (p ^ 2))ˣ) :
    ((u ^ (p - 1) : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) =
      1 + ((logOneAdd p ↑(u ^ (p - 1))).val : ZMod (p ^ 2)) * p := by
  have hp1 : 1 < p := hp.one_lt
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hmod1 : ((u ^ (p - 1) : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)).val % p = 1 := by
    have hmap : ZMod.unitsMap (dvd_pow_self p two_ne_zero) (u ^ (p - 1)) = 1 := by
      rw [map_pow, ← Nat.totient_prime hp, ZMod.pow_totient]
    have hval := congrArg Units.val hmap
    rw [ZMod.unitsMap_val, Units.val_one, ZMod.cast_eq_val] at hval
    have h1 := congrArg ZMod.val hval
    rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp1] at h1
    exact h1
  set v : ℕ := ((u ^ (p - 1) : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)).val
  have hvlt : v < p ^ 2 := ZMod.val_lt _
  have hvge : 1 ≤ v := by
    by_contra h
    have hv0 : v = 0 := by omega
    rw [hv0, Nat.zero_mod] at hmod1
    omega
  have hdiv : (v - 1) / p * p = v - 1 := by
    have hd := Nat.mod_add_div v p
    rw [hmod1] at hd
    have hsub : v - 1 = p * (v / p) := by omega
    have hmod0 : (v - 1) % p = 0 := by rw [hsub, Nat.mul_mod_right]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod0)
  have hqlt : (v - 1) / p < p := by
    rw [Nat.div_lt_iff_lt_mul hp.pos]
    have hsq : p ^ 2 = p * p := sq p
    omega
  have hlog : (logOneAdd p ↑(u ^ (p - 1))).val = (v - 1) / p := by
    rw [logOneAdd, ZMod.val_natCast, Nat.mod_eq_of_lt hqlt]
  rw [hlog]
  have hveq : v = 1 + (v - 1) / p * p := by omega
  calc
    ((u ^ (p - 1) : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2))
      = (v : ZMod (p ^ 2)) := (ZMod.natCast_zmod_val _).symm
    _ = ((1 + (v - 1) / p * p : ℕ) : ZMod (p ^ 2)) := by rw [← hveq]
    _ = 1 + (((v - 1) / p : ℕ) : ZMod (p ^ 2)) * p := by push_cast; ring

/-- Helper: `(1 + a * p) ^ m = 1 + (m * a) * p` in `ZMod (p ^ 2)`. -/
private theorem one_add_mul_p_pow (p a m : ℕ) :
    (1 + (a : ZMod (p ^ 2)) * p) ^ m = 1 + ((m * a : ℕ) : ZMod (p ^ 2)) * p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ _ m, ih]
    have hsq : (p : ZMod (p ^ 2)) * p = 0 := ZMod.natCast_mul_self_eq_zero p
    calc
      (1 + ((m * a : ℕ) : ZMod (p ^ 2)) * p) * (1 + (a : ZMod (p ^ 2)) * p)
        = 1 + (((m * a : ℕ) : ZMod (p ^ 2)) + (a : ZMod (p ^ 2))) * p +
            ((m * a : ℕ) : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * p) := by ring
      _ = 1 + (((m + 1) * a : ℕ) : ZMod (p ^ 2)) * p := by
          rw [hsq, mul_zero, add_zero]
          push_cast
          ring

/-- The blinding element `h = g ^ n` vanishes upon raising to `p - 1` modulo `p ^ 2`:
`(h mod p ^ 2) ^ (p - 1) = 1`. -/
theorem hUnit_mod_pSq_pow_pred (key : OkamotoUchiyamaKey) :
    (ZMod.unitsMap (dvd_mul_right (key.p ^ 2) key.q) key.hUnit) ^ (key.p - 1) = 1 := by
  rw [hUnit, map_pow, ← pow_mul]
  have htot : (key.p ^ 2).totient = key.p * (key.p - 1) := by
    simpa [pow_one] using Nat.totient_prime_pow_succ key.hp 1
  have hexp : key.n * (key.p - 1) = (key.p ^ 2).totient * (key.p * key.q) := by
    rw [n, htot]
    ring
  rw [hexp, pow_mul, ZMod.pow_totient, one_pow]

/-- Reducing `key.gUnit` modulo `p ^ 2` casts to `(key.g : ZMod (key.p ^ 2))`. -/
private theorem coe_gUnitModPSq (key : OkamotoUchiyamaKey) :
    (key.gUnitModPSq : ZMod (key.p ^ 2)) = (key.g : ZMod (key.p ^ 2)) := by
  rw [gUnitModPSq, gUnit, ZMod.unitsMap_val, ZMod.coe_unitOfCoprime,
    ZMod.cast_natCast (dvd_mul_right (key.p ^ 2) key.q)]

/-- **Correctness of Okamoto–Uchiyama decryption** (`main.tex:394`): decrypting `E(m, r)` recovers
`m : ZMod key.p` and discards the randomness `r`. -/
theorem decrypt_encrypt (key : OkamotoUchiyamaKey) (m : ZMod key.p) (r : ℕ) :
    key.decrypt (key.encrypt m r) = m := by
  have : Fact key.p.Prime := ⟨key.hp⟩
  have : NeZero key.p := ⟨key.hp.ne_zero⟩
  have hgp : ((key.gUnitModPSq ^ (key.p - 1) : (ZMod (key.p ^ 2))ˣ) : ZMod (key.p ^ 2)) =
      (key.g : ZMod (key.p ^ 2)) ^ (key.p - 1) := by
    rw [Units.val_pow_eq_pow_val, coe_gUnitModPSq]
  set u : ZMod key.p := logOneAdd key.p ((key.g : ZMod (key.p ^ 2)) ^ (key.p - 1))
  have hgu : ((key.gUnitModPSq ^ (key.p - 1) : (ZMod (key.p ^ 2))ˣ) : ZMod (key.p ^ 2)) =
      1 + (u.val : ZMod (key.p ^ 2)) * key.p := by
    have h := unit_pow_pred_eq_one_add key.hp key.gUnitModPSq
    have hu : logOneAdd key.p ↑(key.gUnitModPSq ^ (key.p - 1)) = u := by
      rw [hgp]
    rwa [hu] at h
  have hpow :
      (((ZMod.unitsMap (dvd_mul_right (key.p ^ 2) key.q) (key.encrypt m r)) ^ (key.p - 1) :
          (ZMod (key.p ^ 2))ˣ) : ZMod (key.p ^ 2)) =
        1 + ((m.val * u.val : ℕ) : ZMod (key.p ^ 2)) * key.p := by
    rw [encrypt, map_mul, map_pow, map_pow, mul_pow, ← pow_mul _ m.val, mul_comm m.val (key.p - 1),
      pow_mul, ← pow_mul _ r, mul_comm r (key.p - 1), pow_mul, hUnit_mod_pSq_pow_pred, one_pow,
      mul_one, Units.val_pow_eq_pow_val]
    change ((key.gUnitModPSq ^ (key.p - 1) : (ZMod (key.p ^ 2))ˣ) : ZMod (key.p ^ 2)) ^ m.val = _
    rw [hgu, one_add_mul_p_pow]
  rw [decrypt, hpow, logOneAdd_one_add_natCast_mul key.hp.one_lt, Nat.cast_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_assoc]
  change m * (u * u⁻¹) = m
  rw [mul_inv_cancel₀ key.hg_order, mul_one]

/-- Okamoto–Uchiyama decryption is an additive homomorphism on all units `(ZMod key.n)ˣ`. -/
theorem decrypt_mul (key : OkamotoUchiyamaKey) (c₁ c₂ : (ZMod key.n)ˣ) :
    key.decrypt (c₁ * c₂) = key.decrypt c₁ + key.decrypt c₂ := by
  have : NeZero key.p := ⟨key.hp.ne_zero⟩
  set f := ZMod.unitsMap (dvd_mul_right (key.p ^ 2) key.q)
  set a : ℕ := (logOneAdd key.p ↑((f c₁) ^ (key.p - 1))).val
  set b : ℕ := (logOneAdd key.p ↑((f c₂) ^ (key.p - 1))).val
  have h1 : (((f c₁) ^ (key.p - 1) : (ZMod (key.p ^ 2))ˣ) : ZMod (key.p ^ 2)) =
      1 + (a : ZMod (key.p ^ 2)) * key.p := unit_pow_pred_eq_one_add key.hp (f c₁)
  have h2 : (((f c₂) ^ (key.p - 1) : (ZMod (key.p ^ 2))ˣ) : ZMod (key.p ^ 2)) =
      1 + (b : ZMod (key.p ^ 2)) * key.p := unit_pow_pred_eq_one_add key.hp (f c₂)
  have hprod :
      (((f (c₁ * c₂)) ^ (key.p - 1) : (ZMod (key.p ^ 2))ˣ) : ZMod (key.p ^ 2)) =
        1 + ((a + b : ℕ) : ZMod (key.p ^ 2)) * key.p := by
    rw [map_mul, mul_pow, Units.val_mul, h1, h2]
    have hsq : (key.p : ZMod (key.p ^ 2)) * key.p = 0 := ZMod.natCast_mul_self_eq_zero key.p
    calc
      (1 + (a : ZMod (key.p ^ 2)) * key.p) * (1 + (b : ZMod (key.p ^ 2)) * key.p)
        = 1 + ((a : ZMod (key.p ^ 2)) + (b : ZMod (key.p ^ 2))) * key.p +
            (a : ZMod (key.p ^ 2)) * (b : ZMod (key.p ^ 2)) *
              ((key.p : ZMod (key.p ^ 2)) * key.p) := by ring
      _ = 1 + ((a + b : ℕ) : ZMod (key.p ^ 2)) * key.p := by
          rw [hsq, mul_zero, add_zero]
          push_cast
          ring
  rw [decrypt, decrypt, decrypt]
  change logOneAdd key.p ↑((f (c₁ * c₂)) ^ (key.p - 1)) * _ =
    logOneAdd key.p ↑((f c₁) ^ (key.p - 1)) * _ + logOneAdd key.p ↑((f c₂) ^ (key.p - 1)) * _
  rw [hprod, logOneAdd_one_add_natCast_mul key.hp.one_lt, Nat.cast_add]
  have ha : (a : ZMod key.p) = logOneAdd key.p ↑((f c₁) ^ (key.p - 1)) := ZMod.natCast_zmod_val _
  have hb : (b : ZMod key.p) = logOneAdd key.p ↑((f c₂) ^ (key.p - 1)) := ZMod.natCast_zmod_val _
  rw [ha, hb, add_mul]

/-- Okamoto–Uchiyama decryption respects scalar multiplication by `k : ZMod key.p` on all units. -/
theorem decrypt_pow (key : OkamotoUchiyamaKey) (k : ZMod key.p) (c : (ZMod key.n)ˣ) :
    key.decrypt (c ^ k.val) = k * key.decrypt c := by
  have : NeZero key.p := ⟨key.hp.ne_zero⟩
  set f := ZMod.unitsMap (dvd_mul_right (key.p ^ 2) key.q)
  set a : ℕ := (logOneAdd key.p ↑((f c) ^ (key.p - 1))).val
  have h1 : (((f c) ^ (key.p - 1) : (ZMod (key.p ^ 2))ˣ) : ZMod (key.p ^ 2)) =
      1 + (a : ZMod (key.p ^ 2)) * key.p := unit_pow_pred_eq_one_add key.hp (f c)
  have hpow :
      (((f (c ^ k.val)) ^ (key.p - 1) : (ZMod (key.p ^ 2))ˣ) : ZMod (key.p ^ 2)) =
        1 + ((k.val * a : ℕ) : ZMod (key.p ^ 2)) * key.p := by
    rw [map_pow, ← pow_mul, mul_comm k.val (key.p - 1), pow_mul, Units.val_pow_eq_pow_val, h1,
      one_add_mul_p_pow]
  rw [decrypt, decrypt]
  change logOneAdd key.p ↑((f (c ^ k.val)) ^ (key.p - 1)) * _ =
    k * (logOneAdd key.p ↑((f c) ^ (key.p - 1)) * _)
  rw [hpow, logOneAdd_one_add_natCast_mul key.hp.one_lt, Nat.cast_mul]
  have ha : (a : ZMod key.p) = logOneAdd key.p ↑((f c) ^ (key.p - 1)) := ZMod.natCast_zmod_val _
  rw [ZMod.natCast_zmod_val, ha, mul_assoc]

/-- The Okamoto–Uchiyama cryptosystem as an `AdditivePHE` over `ZMod key.p`. -/
def toAdditivePHE (key : OkamotoUchiyamaKey) :
    AdditivePHE (ZMod key.p) ℕ (ZMod key.n)ˣ where
  enc := key.encrypt
  dec := key.decrypt
  cAdd := (· * ·)
  cSmul k c := c ^ k.val
  dec_enc := key.decrypt_encrypt
  dec_cAdd := key.decrypt_mul
  dec_cSmul := key.decrypt_pow

/-- Homomorphic addition in `key.toAdditivePHE` is ciphertext multiplication. -/
@[simp]
theorem toAdditivePHE_cAdd (key : OkamotoUchiyamaKey) (c₁ c₂ : (ZMod key.n)ˣ) :
    key.toAdditivePHE.cAdd c₁ c₂ = c₁ * c₂ := by
  rfl

/-- Homomorphic scalar multiplication in `key.toAdditivePHE` is ciphertext exponentiation. -/
@[simp]
theorem toAdditivePHE_cSmul (key : OkamotoUchiyamaKey) (k : ZMod key.p) (c : (ZMod key.n)ˣ) :
    key.toAdditivePHE.cSmul k c = c ^ k.val := by
  rfl

end OkamotoUchiyamaKey

/-! ### Non-Vacuity Witness -/

/-- Unconditional non-degenerate witness for Okamoto–Uchiyama at `p = 5`, `q = 7`, `n = 175`,
`g = 2`. -/
theorem okamotoUchiyama_nonvacuity_witness :
    ∃ key : OkamotoUchiyamaKey,
      key.p = 5 ∧ key.q = 7 ∧ key.n = 175 ∧
      let S := key.toAdditivePHE
      S.dec (S.cAdd (S.enc 2 3) (S.cSmul 3 (S.enc 1 4))) = (0 : ZMod key.p) := by
  let key : OkamotoUchiyamaKey :=
    { p := 5
      q := 7
      g := 2
      hp := by decide
      hq := by decide
      hg_coprime := by decide
      hg_order := by decide }
  refine ⟨key, rfl, rfl, rfl, ?_⟩
  simp only [AdditivePHE.dec_cAdd, AdditivePHE.dec_cSmul, AdditivePHE.dec_enc]
  decide

end Papers.arxiv_2503_05850
