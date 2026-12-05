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

public import CslibFrontier.Crypto.Computational.Paillier
public import CslibFrontier.Crypto.Computational.Paillier.Finite
public import Papers.arxiv_2503_05850.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paillier Cryptosystem: Homomorphic Properties and Decryption

This module formalizes Section 2.1 of Serengil and Ozpinar (`arXiv:2503.05850`,
`main.tex:155-231`, Equations `eq:paillier_generic` through `eq:paillier_scalar_3`), linking the
paper's general-generator Paillier equations to the upstream `CslibFrontier` Paillier
formalization (`Cslib.Crypto.Paillier.*` and `Cslib.Crypto.paillierEncrypt` /
`Cslib.Crypto.paillierDecrypt`).

## Main definitions

* `Papers.arxiv_2503_05850.paillierEncryptMod`: Equation `eq:paillier_generic` in `ZMod (n ^ 2)`.
* `Papers.arxiv_2503_05850.paillierEncryptNat`: Equation `eq:paillier_generic` as a natural
  number modulo `n ^ 2`.
* `Papers.arxiv_2503_05850.paillierAdditivePHE`: canonical `AdditivePHE` instantiation backed by
  `Cslib.Crypto.Paillier.oneAddPowHom`, `powSelfHom`, and `Cslib.Crypto.paillierDecrypt`.
* `Papers.arxiv_2503_05850.paillierGeneralDecrypt`: Paillier decryption for an arbitrary valid
  generator `g : (ZMod (n ^ 2))ˣ`.

## Main results

* `Papers.arxiv_2503_05850.paillierEncryptMod_mul`: additive homomorphism
  (`eq:paillier_c1`–`eq:paillier_summary`).
* `Papers.arxiv_2503_05850.paillierEncryptMod_pow`: scalar multiplication
  (`eq:paillier_scalar_1`–`eq:paillier_scalar_3`).
* `Papers.arxiv_2503_05850.paillierDecrypt_mul_recall`: recall of upstream
  `Cslib.Crypto.paillierDecrypt_mul` (`eq:homomorphic_computation_add`, `eq:paillier_summary`).
* `Papers.arxiv_2503_05850.paillierCPAAdvantage_le_dcrAdvantage_recall`: recall of upstream
  `Cslib.Crypto.paillierCPAAdvantage_le_dcrAdvantage` (`main.tex:157` DCR hardness).
* `Papers.arxiv_2503_05850.paillierDecrypt_pow_of_mem_support` and
  `Papers.arxiv_2503_05850.paillierDecrypt_dotProduct_of_mem_support`: decryption recovery for
  scalar multiplication (`main.tex:230`) and encrypted dot products under
  `Cslib.Crypto.paillierEncrypt`.
* `Papers.arxiv_2503_05850.paillierGeneralDecrypt_encrypt`: decryption correctness for a general
  generator `g`.
* `Papers.arxiv_2503_05850.paillier_nonvacuity_witness`: unconditional non-degenerate witness at
  `n = 5 * 7 = 35`.
-/

public section

namespace Papers.arxiv_2503_05850

open Cslib Cslib.Crypto Cslib.Crypto.Paillier

/-! ### Algebraic Paillier Equations (`main.tex:159-228`) -/

/-- **Equation `eq:paillier_generic`** (`main.tex:159-162`) in `ZMod (n ^ 2)`:
`ε(m, r) = g ^ m * r ^ n (mod n ^ 2)`. -/
@[expose]
def paillierEncryptMod (n g m r : ℕ) : ZMod (n ^ 2) :=
  (g : ZMod (n ^ 2)) ^ m * (r : ZMod (n ^ 2)) ^ n

/-- **Equation `eq:paillier_generic`** (`main.tex:159-162`) as a natural number modulo `n ^ 2`:
`ε(m, r) = (g ^ m * r ^ n) mod n ^ 2`. -/
@[expose]
def paillierEncryptNat (n g m r : ℕ) : ℕ :=
  (g ^ m * r ^ n) % (n ^ 2)

/-- Casting `paillierEncryptNat` into `ZMod (n ^ 2)` agrees with `paillierEncryptMod`. -/
@[norm_cast]
theorem natCast_paillierEncryptNat (n g m r : ℕ) :
    (paillierEncryptNat n g m r : ZMod (n ^ 2)) = paillierEncryptMod n g m r := by
  simp only [paillierEncryptNat, paillierEncryptMod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]

/-- At the canonical generator `g = 1 + n`, `paillierEncryptMod` coincides with the upstream
`Cslib.Crypto.Paillier.ciphertext`. -/
theorem paillierEncryptMod_one_add_eq_ciphertext {n : ℕ} (hn : n ≠ 0) (m r : ℕ) :
    paillierEncryptMod n (1 + n) m r = (Cslib.Crypto.Paillier.ciphertext n m r : ZMod (n ^ 2)) := by
  rw [Cslib.Crypto.Paillier.natCast_ciphertext hn m r, paillierEncryptMod, Nat.cast_add,
    Nat.cast_one]

/-- **Equations `eq:paillier_c1`–`eq:paillier_summary`** (`main.tex:166-207`):
`ε(m₁, r₁) * ε(m₂, r₂) = ε(m₁ + m₂, r₁ * r₂)` in `ZMod (n ^ 2)`. -/
theorem paillierEncryptMod_mul (n g m₁ m₂ r₁ r₂ : ℕ) :
    paillierEncryptMod n g m₁ r₁ * paillierEncryptMod n g m₂ r₂ =
      paillierEncryptMod n g (m₁ + m₂) (r₁ * r₂) := by
  simp only [paillierEncryptMod, Nat.cast_mul, pow_add, mul_pow]
  ring

/-- Natural-number modular form of **Equations `eq:paillier_c1`–`eq:paillier_summary`**
(`main.tex:166-207`). -/
theorem paillierEncryptNat_mul_mod (n g m₁ m₂ r₁ r₂ : ℕ) :
    (paillierEncryptNat n g m₁ r₁ * paillierEncryptNat n g m₂ r₂) % (n ^ 2) =
      paillierEncryptNat n g (m₁ + m₂) (r₁ * r₂) := by
  simp only [paillierEncryptNat, Nat.mul_mod_mod, Nat.mod_mul_mod, pow_add, mul_pow]
  congr 1
  ring

/-- **Equations `eq:paillier_scalar_1`–`eq:paillier_scalar_3`** (`main.tex:213-228`):
`ε(m₁, r₁) ^ k = ε(m₁ * k, r₁ ^ k)` in `ZMod (n ^ 2)`. -/
theorem paillierEncryptMod_pow (n g m₁ r₁ k : ℕ) :
    paillierEncryptMod n g m₁ r₁ ^ k = paillierEncryptMod n g (m₁ * k) (r₁ ^ k) := by
  simp only [paillierEncryptMod, Nat.cast_pow, mul_pow, ← pow_mul, mul_comm n k]

/-- Natural-number modular form of **Equations `eq:paillier_scalar_1`–`eq:paillier_scalar_3`**
(`main.tex:213-228`). -/
theorem paillierEncryptNat_pow_mod (n g m₁ r₁ k : ℕ) :
    (paillierEncryptNat n g m₁ r₁ ^ k) % (n ^ 2) = paillierEncryptNat n g (m₁ * k) (r₁ ^ k) := by
  rw [paillierEncryptNat, paillierEncryptNat, ← Nat.pow_mod, mul_pow, ← pow_mul, ← pow_mul,
    ← pow_mul, mul_comm n k]

/-- Encrypted inner product identity for general-generator Paillier ciphertexts in
`ZMod (n ^ 2)`. -/
theorem paillierEncryptMod_prod_pow {ι : Type*} (s : Finset ι) (n g : ℕ) (u v r : ι → ℕ) :
    ∏ i ∈ s, paillierEncryptMod n g (u i) (r i) ^ v i =
      paillierEncryptMod n g (∑ i ∈ s, u i * v i) (∏ i ∈ s, r i ^ v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, paillierEncryptMod, pow_zero, Nat.cast_one,
      one_pow, mul_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
      paillierEncryptMod_pow, paillierEncryptMod_mul]

/-! ### Upstream `CslibFrontier` Paillier Decryption and `AdditivePHE` Instantiation -/

/-- For every ciphertext `c` in the support of `Cslib.Crypto.paillierEncrypt`, raising `c` to the
plaintext scalar `k.val` decrypts to `k * m` (`main.tex:230`). -/
theorem paillierDecrypt_pow_of_mem_support {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    {m : ZMod N} {c : (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (paillierEncrypt N m)).support)
    (k : ZMod N) :
    paillierDecrypt N N.totient (c ^ k.val) = k * m := by
  obtain ⟨r, rfl⟩ := mem_support_paillierEncrypt.mp hc
  rw [mul_pow, ← map_pow (oneAddPowHom N), ← map_pow (powSelfHom N),
    paillierDecrypt_oneAddPowHom_mul hcop]
  simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- Signed (`ℤ`-scalar) multiplication on ciphertexts in the support of
`Cslib.Crypto.paillierEncrypt`. -/
theorem paillierDecrypt_zpow_of_mem_support {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    {m : ZMod N} {c : (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (paillierEncrypt N m)).support)
    (k : ℤ) :
    paillierDecrypt N N.totient (c ^ k) = (k : ZMod N) * m := by
  obtain ⟨r, rfl⟩ := mem_support_paillierEncrypt.mp hc
  rw [mul_zpow, ← map_zpow (oneAddPowHom N), ← map_zpow (powSelfHom N),
    paillierDecrypt_oneAddPowHom_mul hcop]
  simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]

/-- Recall of `Cslib.Crypto.paillierDecrypt_mul` matching `eq:homomorphic_computation_add` and
`eq:paillier_summary`. -/
theorem paillierDecrypt_mul_recall {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    {m₁ m₂ : ZMod N} {c₁ c₂ : (ZMod (N ^ 2))ˣ}
    (hc₁ : c₁ ∈ (ProbComp.eval (paillierEncrypt N m₁)).support)
    (hc₂ : c₂ ∈ (ProbComp.eval (paillierEncrypt N m₂)).support) :
    paillierDecrypt N N.totient (c₁ * c₂) = m₁ + m₂ :=
  Cslib.Crypto.paillierDecrypt_mul hcop hc₁ hc₂

/-- Recall of `Cslib.Crypto.paillierCPAAdvantage_le_dcrAdvantage`, grounding Section 2.1's remark
(`main.tex:157`) that Paillier relies on the Decisional Composite Residuosity assumption. -/
theorem paillierCPAAdvantage_le_dcrAdvantage_recall {N : ℕ} [NeZero N] {σ : Type}
    (A : TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool σ) :
    paillierCPAAdvantage N A ≤
      dcrAdvantage N (paillierToDCR N A false) + dcrAdvantage N (paillierToDCR N A true) :=
  Cslib.Crypto.paillierCPAAdvantage_le_dcrAdvantage A

/-- Every unit in `(ZMod (N ^ 2))ˣ` lies in the support of `paillierEncrypt N` when
`gcd(N, φ(N)) = 1`, via `Cslib.Crypto.Paillier.unitsEquiv`. -/
private theorem exists_paillier_decomp {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    (c : (ZMod (N ^ 2))ˣ) :
    ∃ (m : ZMod N) (r : (ZMod N)ˣ), c = oneAddPowHom N (.ofAdd m) * powSelfHom N r := by
  obtain ⟨⟨a, r⟩, h⟩ := (unitsEquiv N hcop).surjective c
  refine ⟨Multiplicative.toAdd a, r, ?_⟩
  rw [← h]
  rfl

/-- `Cslib.Crypto.paillierDecrypt` is an additive homomorphism on the entire unit group
`(ZMod (N ^ 2))ˣ`. -/
theorem paillierDecrypt_mul_units {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    (c₁ c₂ : (ZMod (N ^ 2))ˣ) :
    paillierDecrypt N N.totient (c₁ * c₂) =
      paillierDecrypt N N.totient c₁ + paillierDecrypt N N.totient c₂ := by
  obtain ⟨m₁, r₁, rfl⟩ := exists_paillier_decomp hcop c₁
  obtain ⟨m₂, r₂, rfl⟩ := exists_paillier_decomp hcop c₂
  rw [paillierDecrypt_oneAddPowHom_mul hcop, paillierDecrypt_oneAddPowHom_mul hcop,
    mul_mul_mul_comm, ← map_mul (oneAddPowHom N), ← map_mul (powSelfHom N),
    paillierDecrypt_oneAddPowHom_mul hcop]
  rfl

/-- `Cslib.Crypto.paillierDecrypt` respects scalar multiplication by `k : ZMod N` on the entire
unit group `(ZMod (N ^ 2))ˣ`. -/
theorem paillierDecrypt_pow_units {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    (k : ZMod N) (c : (ZMod (N ^ 2))ˣ) :
    paillierDecrypt N N.totient (c ^ k.val) = k * paillierDecrypt N N.totient c := by
  obtain ⟨m, r, rfl⟩ := exists_paillier_decomp hcop c
  rw [paillierDecrypt_oneAddPowHom_mul hcop, mul_pow, ← map_pow (oneAddPowHom N),
    ← map_pow (powSelfHom N), paillierDecrypt_oneAddPowHom_mul hcop]
  simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- `Cslib.Crypto.paillierDecrypt` respects signed `ℤ`-exponentiation on `(ZMod (N ^ 2))ˣ`. -/
theorem paillierDecrypt_zpow_units {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    (k : ℤ) (c : (ZMod (N ^ 2))ˣ) :
    paillierDecrypt N N.totient (c ^ k) = (k : ZMod N) * paillierDecrypt N N.totient c := by
  obtain ⟨m, r, rfl⟩ := exists_paillier_decomp hcop c
  rw [paillierDecrypt_oneAddPowHom_mul hcop, mul_zpow, ← map_zpow (oneAddPowHom N),
    ← map_zpow (powSelfHom N), paillierDecrypt_oneAddPowHom_mul hcop]
  simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]

/-- The canonical Paillier cryptosystem as an `AdditivePHE` over `ZMod N`, backed directly by
`CslibFrontier.Crypto.Computational.Paillier.Finite`. -/
def paillierAdditivePHE (N : ℕ) [NeZero N] (hcop : N.Coprime N.totient) :
    AdditivePHE (ZMod N) (ZMod N)ˣ (ZMod (N ^ 2))ˣ where
  enc m r := oneAddPowHom N (.ofAdd m) * powSelfHom N r
  dec := paillierDecrypt N N.totient
  cAdd := (· * ·)
  cSmul k c := c ^ k.val
  dec_enc m r := paillierDecrypt_oneAddPowHom_mul hcop (.ofAdd m) r
  dec_cAdd := paillierDecrypt_mul_units hcop
  dec_cSmul := paillierDecrypt_pow_units hcop

/-- Homomorphic addition in `paillierAdditivePHE` is ciphertext multiplication. -/
@[simp]
theorem paillierAdditivePHE_cAdd (N : ℕ) [NeZero N] (hcop : N.Coprime N.totient)
    (c₁ c₂ : (ZMod (N ^ 2))ˣ) :
    (paillierAdditivePHE N hcop).cAdd c₁ c₂ = c₁ * c₂ := by
  rfl

/-- Homomorphic scalar multiplication in `paillierAdditivePHE` is ciphertext exponentiation. -/
@[simp]
theorem paillierAdditivePHE_cSmul (N : ℕ) [NeZero N] (hcop : N.Coprime N.totient)
    (k : ZMod N) (c : (ZMod (N ^ 2))ˣ) :
    (paillierAdditivePHE N hcop).cSmul k c = c ^ k.val := by
  rfl

/-- Encrypted dot product recovery for probabilistic `Cslib.Crypto.paillierEncrypt` ciphertexts:
if each `c i` lies in the support of `paillierEncrypt N (u i)`, then `∏ i, c i ^ (v i).val`
decrypts to `∑ i, u i * v i`. -/
theorem paillierDecrypt_dotProduct_of_mem_support {N d : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) (u v : Fin d → ZMod N) (c : Fin d → (ZMod (N ^ 2))ˣ)
    (hc : ∀ i, c i ∈ (ProbComp.eval (paillierEncrypt N (u i))).support) :
    paillierDecrypt N N.totient (∏ i : Fin d, c i ^ (v i).val) = ∑ i : Fin d, u i * v i := by
  have hprod : ∀ s : Finset (Fin d),
      paillierDecrypt N N.totient (∏ i ∈ s, c i ^ (v i).val) = ∑ i ∈ s, u i * v i := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      have h1 : (1 : (ZMod (N ^ 2))ˣ) = oneAddPowHom N (.ofAdd 0) * powSelfHom N 1 := by
        simp [map_one]
      rw [Finset.prod_empty, Finset.sum_empty, h1, paillierDecrypt_oneAddPowHom_mul hcop]
      rfl
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, paillierDecrypt_mul_units hcop, ih,
        paillierDecrypt_pow_of_mem_support hcop (hc a) (v a), mul_comm]
  exact hprod Finset.univ

/-! ### General-Generator Paillier Decryption (`eq:paillier_generic`) -/

/-- Helper: in `ZMod (N ^ 2)`, any unit raised to `φ(N)` has the form `1 + k * N` where
`k = logOneAdd N (x ^ φ(N))`. -/
private theorem pow_totient_eq_one_add_mul {N : ℕ} (hN : 1 < N)
    (x : (ZMod (N ^ 2))ˣ) :
    ((x ^ N.totient : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)) =
      1 + ((logOneAdd N ↑(x ^ N.totient)).val : ZMod (N ^ 2)) * N := by
  have hN0 : N ≠ 0 := by omega
  have : NeZero N := ⟨hN0⟩
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN0
  have : NeZero (N ^ 2) := ⟨hN2⟩
  -- Reducing modulo `N` gives `(x mod N) ^ φ(N) = 1`.
  have hmod1 : ((x ^ N.totient : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)).val % N = 1 := by
    have hmap : ZMod.unitsMap (dvd_pow_self N two_ne_zero) (x ^ N.totient) = 1 := by
      rw [map_pow, ZMod.pow_totient]
    have hval := congrArg Units.val hmap
    rw [ZMod.unitsMap_val, Units.val_one, ZMod.cast_eq_val] at hval
    have h1 := congrArg ZMod.val hval
    rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hN] at h1
    exact h1
  set v : ℕ := ((x ^ N.totient : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)).val
  have hvlt : v < N ^ 2 := ZMod.val_lt _
  have hvge : 1 ≤ v := by
    by_contra h
    have hv0 : v = 0 := by omega
    rw [hv0, Nat.zero_mod] at hmod1
    omega
  have hdiv : (v - 1) / N * N = v - 1 := by
    have hd := Nat.mod_add_div v N
    rw [hmod1] at hd
    have hsub : v - 1 = N * (v / N) := by omega
    have hmod0 : (v - 1) % N = 0 := by rw [hsub, Nat.mul_mod_right]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod0)
  have hqlt : (v - 1) / N < N := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have hsq : N ^ 2 = N * N := sq N
    omega
  have hlog : (logOneAdd N ↑(x ^ N.totient)).val = (v - 1) / N := by
    rw [logOneAdd, ZMod.val_natCast, Nat.mod_eq_of_lt hqlt]
  rw [hlog]
  have hveq : v = 1 + (v - 1) / N * N := by omega
  calc
    ((x ^ N.totient : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2))
      = (v : ZMod (N ^ 2)) := (ZMod.natCast_zmod_val _).symm
    _ = ((1 + (v - 1) / N * N : ℕ) : ZMod (N ^ 2)) := by rw [← hveq]
    _ = 1 + (((v - 1) / N : ℕ) : ZMod (N ^ 2)) * N := by
      push_cast
      ring

/-- Helper: `(1 + a * N) ^ m = 1 + (m * a) * N` in `ZMod (N ^ 2)`. -/
private theorem one_add_mul_natCast_pow (N a m : ℕ) :
    (1 + (a : ZMod (N ^ 2)) * N) ^ m = 1 + ((m * a : ℕ) : ZMod (N ^ 2)) * N := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ _ m, ih]
    have hsq : (N : ZMod (N ^ 2)) * N = 0 := ZMod.natCast_mul_self_eq_zero N
    calc
      (1 + ((m * a : ℕ) : ZMod (N ^ 2)) * N) * (1 + (a : ZMod (N ^ 2)) * N)
        = 1 + (((m * a : ℕ) : ZMod (N ^ 2)) + (a : ZMod (N ^ 2))) * N +
            ((m * a : ℕ) : ZMod (N ^ 2)) * (a : ZMod (N ^ 2)) * ((N : ZMod (N ^ 2)) * N) := by
          ring
      _ = 1 + (((m + 1) * a : ℕ) : ZMod (N ^ 2)) * N := by
          rw [hsq, mul_zero, add_zero]
          push_cast
          ring

/-- General-generator Paillier decryption (`main.tex:157, 230`):
`D_g(c) = L(c ^ φ(N) mod N ^ 2) * L(g ^ φ(N) mod N ^ 2)⁻¹ mod N`. -/
def paillierGeneralDecrypt (N : ℕ) (g c : (ZMod (N ^ 2))ˣ) : ZMod N :=
  logOneAdd N ↑(c ^ N.totient) * (logOneAdd N ↑(g ^ N.totient))⁻¹

/-- When `g = 1 + N`, `paillierGeneralDecrypt` agrees identically with
`Cslib.Crypto.paillierDecrypt`. -/
theorem paillierGeneralDecrypt_oneAddUnit {N : ℕ} [NeZero N] (hN : 1 < N) (c : (ZMod (N ^ 2))ˣ) :
    paillierGeneralDecrypt N (oneAddUnit N) c = paillierDecrypt N N.totient c := by
  rw [paillierGeneralDecrypt, paillierDecrypt]
  congr 2
  rw [Units.val_pow_eq_pow_val, coe_oneAddUnit, ZMod.one_add_natCast_pow,
    logOneAdd_one_add_natCast_mul hN]

/-- General-generator Paillier decryption recovers `m : ZMod N` from `g ^ m * r ^ N` whenever
`L(g ^ φ(N))` is coprime to `N`. -/
theorem paillierGeneralDecrypt_encrypt {N : ℕ} [NeZero N] (hN : 1 < N) (g : (ZMod (N ^ 2))ˣ)
    (hg : (logOneAdd N ↑(g ^ N.totient)).val.Coprime N) (m : ℕ) (r : (ZMod N)ˣ) :
    paillierGeneralDecrypt N g (g ^ m * powSelfHom N r) = (m : ZMod N) := by
  have hr : powSelfHom N r ^ N.totient = 1 := by
    rw [← map_pow, ZMod.pow_totient, map_one]
  set u : ZMod N := logOneAdd N ↑(g ^ N.totient)
  have hgu : ((g ^ N.totient : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)) =
      1 + (u.val : ZMod (N ^ 2)) * N := pow_totient_eq_one_add_mul hN g
  have hpow : (((g ^ m * powSelfHom N r) ^ N.totient : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)) =
      1 + ((m * u.val : ℕ) : ZMod (N ^ 2)) * N := by
    rw [mul_pow, hr, mul_one, ← pow_mul, mul_comm m N.totient, pow_mul,
      Units.val_pow_eq_pow_val, hgu, one_add_mul_natCast_pow]
  rw [paillierGeneralDecrypt, hpow, logOneAdd_one_add_natCast_mul hN]
  have hcast : ((m * u.val : ℕ) : ZMod N) = (m : ZMod N) * u := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hcast, mul_assoc]
  have hinv : u * u⁻¹ = 1 := by
    have h1 := ZMod.coe_mul_inv_eq_one u.val hg
    rwa [ZMod.natCast_zmod_val] at h1
  change (m : ZMod N) * (u * u⁻¹) = (m : ZMod N)
  rw [hinv, mul_one]

/-- General-generator Paillier decryption is additive on all units `(ZMod (N ^ 2))ˣ`. -/
theorem paillierGeneralDecrypt_mul {N : ℕ} [NeZero N] (hN : 1 < N) (g c₁ c₂ : (ZMod (N ^ 2))ˣ) :
    paillierGeneralDecrypt N g (c₁ * c₂) =
      paillierGeneralDecrypt N g c₁ + paillierGeneralDecrypt N g c₂ := by
  set a : ℕ := (logOneAdd N ↑(c₁ ^ N.totient)).val
  set b : ℕ := (logOneAdd N ↑(c₂ ^ N.totient)).val
  have h1 : ((c₁ ^ N.totient : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)) = 1 + (a : ZMod (N ^ 2)) * N :=
    pow_totient_eq_one_add_mul hN c₁
  have h2 : ((c₂ ^ N.totient : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)) = 1 + (b : ZMod (N ^ 2)) * N :=
    pow_totient_eq_one_add_mul hN c₂
  have hprod : (((c₁ * c₂) ^ N.totient : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)) =
      1 + ((a + b : ℕ) : ZMod (N ^ 2)) * N := by
    rw [mul_pow, Units.val_mul, h1, h2]
    have hsq : (N : ZMod (N ^ 2)) * N = 0 := ZMod.natCast_mul_self_eq_zero N
    calc
      (1 + (a : ZMod (N ^ 2)) * N) * (1 + (b : ZMod (N ^ 2)) * N)
        = 1 + ((a : ZMod (N ^ 2)) + (b : ZMod (N ^ 2))) * N +
            (a : ZMod (N ^ 2)) * (b : ZMod (N ^ 2)) * ((N : ZMod (N ^ 2)) * N) := by ring
      _ = 1 + ((a + b : ℕ) : ZMod (N ^ 2)) * N := by
          rw [hsq, mul_zero, add_zero]
          push_cast
          ring
  rw [paillierGeneralDecrypt, paillierGeneralDecrypt, paillierGeneralDecrypt, hprod,
    logOneAdd_one_add_natCast_mul hN, Nat.cast_add]
  have ha : (a : ZMod N) = logOneAdd N ↑(c₁ ^ N.totient) := ZMod.natCast_zmod_val _
  have hb : (b : ZMod N) = logOneAdd N ↑(c₂ ^ N.totient) := ZMod.natCast_zmod_val _
  rw [ha, hb, add_mul]

/-- General-generator Paillier decryption respects scalar multiplication by `k : ZMod N`. -/
theorem paillierGeneralDecrypt_pow {N : ℕ} [NeZero N] (hN : 1 < N) (g c : (ZMod (N ^ 2))ˣ)
    (k : ZMod N) :
    paillierGeneralDecrypt N g (c ^ k.val) = k * paillierGeneralDecrypt N g c := by
  set a : ℕ := (logOneAdd N ↑(c ^ N.totient)).val
  have h1 : ((c ^ N.totient : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)) = 1 + (a : ZMod (N ^ 2)) * N :=
    pow_totient_eq_one_add_mul hN c
  have hpow : (((c ^ k.val) ^ N.totient : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)) =
      1 + ((k.val * a : ℕ) : ZMod (N ^ 2)) * N := by
    rw [← pow_mul, mul_comm k.val N.totient, pow_mul, Units.val_pow_eq_pow_val, h1,
      one_add_mul_natCast_pow]
  rw [paillierGeneralDecrypt, paillierGeneralDecrypt, hpow, logOneAdd_one_add_natCast_mul hN,
    Nat.cast_mul]
  have ha : (a : ZMod N) = logOneAdd N ↑(c ^ N.totient) := ZMod.natCast_zmod_val _
  rw [ZMod.natCast_zmod_val, ha, mul_assoc]

/-- General-generator Paillier cryptosystem as an `AdditivePHE` over `ZMod N`. -/
def paillierGeneralAdditivePHE (N : ℕ) [NeZero N] (hN : 1 < N) (g : (ZMod (N ^ 2))ˣ)
    (hg : (logOneAdd N ↑(g ^ N.totient)).val.Coprime N) :
    AdditivePHE (ZMod N) (ZMod N)ˣ (ZMod (N ^ 2))ˣ where
  enc m r := g ^ m.val * powSelfHom N r
  dec := paillierGeneralDecrypt N g
  cAdd := (· * ·)
  cSmul k c := c ^ k.val
  dec_enc m r := by
    rw [paillierGeneralDecrypt_encrypt hN g hg m.val r, ZMod.natCast_zmod_val]
  dec_cAdd := paillierGeneralDecrypt_mul hN g
  dec_cSmul k c := paillierGeneralDecrypt_pow hN g c k

/-! ### Non-Vacuity Witness -/

/-- Unconditional non-degenerate witness for Paillier: `p = 5`, `q = 7`, `N = 35` satisfies
`gcd(N, φ(N)) = 1`, and encrypting `m₁ = 4, m₂ = 9` with scalar `k = 3` decrypts exactly. -/
theorem paillier_nonvacuity_witness :
    ∃ (hcop : (35 : ℕ).Coprime (35 : ℕ).totient),
      let S := paillierAdditivePHE 35 hcop
      let r₁ : (ZMod 35)ˣ := ZMod.unitOfCoprime 2 (by decide)
      let r₂ : (ZMod 35)ˣ := ZMod.unitOfCoprime 3 (by decide)
      S.dec (S.cAdd (S.enc 4 r₁) (S.cSmul 3 (S.enc 9 r₂))) = (31 : ZMod 35) := by
  have hcop : (35 : ℕ).Coprime (35 : ℕ).totient := by
    simpa using coprime_totient (p := 5) (q := 7) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  refine ⟨hcop, ?_⟩
  simp only [AdditivePHE.dec_cAdd, AdditivePHE.dec_cSmul, AdditivePHE.dec_enc]
  decide

end Papers.arxiv_2503_05850
