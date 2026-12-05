module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sefik Serengil, Alper Ozpinar, "LightDSA: A
   Python-Based Hybrid Digital Signature Library and Performance Analysis of RSA, DSA, ECDSA and
   EdDSA in Variable Configurations, Elliptic Curve Forms and Curves", arXiv:2505.23773,
   https://arxiv.org/abs/2505.23773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient

import Mathlib.FieldTheory.Finite.Basic

/-!
# RSA Digital Signatures (`arXiv:2505.23773`, Section 2.1)

Formalizes the RSA digital signature signing, verification, and correctness proof presented in
Section 2.1 (`main.tex:122-198`, Equations `eq:rsa_encrypt`–`eq:rsa_proof_3_3`) of Serengil and
Ozpinar (`arXiv:2505.23773`).

## Main definitions

* `Papers.arxiv_2505_23773.rsaSign`: RSA signing `m ^ d % n`, directly reusing
  `Cslib.Crypto.rsaInvert` (`eq:rsa_encrypt`, `main.tex:130`).
* `Papers.arxiv_2505_23773.rsaVerifyVal`: RSA verification exponentiation `c ^ e % n`, directly
  reusing `Cslib.Crypto.rsaEval` (`eq:rsa_decrypt`, `main.tex:137`).
* `Papers.arxiv_2505_23773.rsaVerify`: RSA signature verification predicate
  `rsaVerifyVal n e c = m % n`.

## Main results

* `Papers.arxiv_2505_23773.rsa_euler_step`: Euler–Fermat derivation `(m ^ d) ^ e ≡ m [MOD n]`
  whenever `e * d = k * n.totient + 1` and `Nat.Coprime m n`
  (`eq:rsa_proof_1`–`eq:rsa_proof_3_3`, `main.tex:142-196`).
* `Papers.arxiv_2505_23773.rsa_sign_verify_of_coprime`: RSA signing/verification correctness
  under Euler's totient key relation `e * d ≡ 1 [MOD n.totient]` for coprime messages.
* `Papers.arxiv_2505_23773.rsa_coprime_sharp`: sharpness witness showing coprimality is
  necessary for non-squarefree moduli (`n = 4`).
* `Papers.arxiv_2505_23773.rsa_sign_verify_desc` and
  `Papers.arxiv_2505_23773.rsa_sign_verify_desc_lt`: full two-prime RSA signature correctness
  for arbitrary messages via `Cslib.Crypto.RSADesc` and `Cslib.Crypto.rsaEval_rsaInvert_mod`.
* `Papers.arxiv_2505_23773.rsa_nonvacuity`: unconditional non-degenerate witness (`p = 11`,
  `q = 13`, `e = 7`, `d = 103`, `m = 42`).
-/

public section

namespace Papers.arxiv_2505_23773

/-- RSA signing of a hashed message `m` with private exponent `d` and modulus `n`:
`c = m ^ d % n` (`main.tex:130`, `eq:rsa_encrypt`). Directly delegates to
`Cslib.Crypto.rsaInvert`. -/
abbrev rsaSign (n d m : ℕ) : ℕ :=
  Cslib.Crypto.rsaInvert n d m

/-- RSA verification exponentiation on signature `c` with public exponent `e` and modulus `n`:
`c ^ e % n` (`main.tex:137`, `eq:rsa_decrypt`). Directly delegates to `Cslib.Crypto.rsaEval`. -/
abbrev rsaVerifyVal (n e c : ℕ) : ℕ :=
  Cslib.Crypto.rsaEval n e c

/-- RSA signature verification predicate: signature `c` verifies for hashed message `m` under
public key `(n, e)` iff `c ^ e % n = m % n` (`main.tex:137, 195`). -/
def rsaVerify (n e m c : ℕ) : Prop :=
  rsaVerifyVal n e c = m % n

/-- Characterization of `rsaVerify` as equality of `c ^ e % n` and `m % n`. -/
theorem rsaVerify_iff (n e m c : ℕ) :
    rsaVerify n e m c ↔ c ^ e % n = m % n :=
  Iff.rfl

/-- Euler–Fermat correctness derivation for RSA (`main.tex:149-196`,
`eq:rsa_theory_1_1`–`eq:rsa_proof_3_3`): if `e * d = k * φ(n) + 1` and `m` is coprime to `n`,
then `(m ^ d) ^ e ≡ m [MOD n]`. -/
theorem rsa_euler_step {n e d k m : ℕ} (hed : e * d = k * n.totient + 1)
    (hcop : Nat.Coprime m n) :
    (m ^ d) ^ e ≡ m [MOD n] := by
  have hexp : (m ^ d) ^ e = (m ^ n.totient) ^ k * m := by
    rw [← pow_mul, mul_comm d e, hed, pow_succ, mul_comm k n.totient, pow_mul]
  rw [hexp]
  have hpow : (m ^ n.totient) ^ k ≡ 1 [MOD n] := by
    simpa [one_pow] using (Nat.ModEq.pow_totient hcop).pow k
  simpa [one_mul] using hpow.mul_right m

/-- Exact modular identity `(m ^ d) ^ e % n = m % n` (`main.tex:195`, `eq:rsa_proof_3_3`)
for coprime messages under `e * d = k * φ(n) + 1`. -/
theorem rsa_pow_pow_mod_of_eq {n e d k m : ℕ} (hed : e * d = k * n.totient + 1)
    (hcop : Nat.Coprime m n) :
    (m ^ d) ^ e % n = m % n :=
  rsa_euler_step hed hcop

/-- Verification of RSA signatures under Euler's totient relation `e * d ≡ 1 [MOD φ(n)]`
(`main.tex:130-196`, `eq:rsa_encrypt`–`eq:rsa_proof_3_3`): when `0 < e * d` and `m` is coprime to
`n`, verifying `rsaSign n d m` recovers `m % n`. -/
theorem rsa_sign_verify_of_coprime {n e d m : ℕ} (hed : e * d ≡ 1 [MOD n.totient])
    (hpos : 0 < e * d) (hcop : Nat.Coprime m n) :
    rsaVerify n e m (rsaSign n d m) := by
  rw [rsaVerify_iff, rsaSign, Cslib.Crypto.rsaInvert, ← Nat.pow_mod]
  rcases (Nat.modEq_iff_dvd' hpos).mp hed.symm with ⟨k, hk⟩
  have hmul : e * d = k * n.totient + 1 := by
    rw [mul_comm k]
    omega
  exact rsa_pow_pow_mod_of_eq hmul hcop

/-- For messages `m < n` coprime to `n`, RSA verification recovers `m` verbatim
(`main.tex:137`, `eq:rsa_decrypt`). -/
theorem rsa_verifyVal_sign_of_coprime_lt {n e d m : ℕ} (hed : e * d ≡ 1 [MOD n.totient])
    (hpos : 0 < e * d) (hcop : Nat.Coprime m n) (hm : m < n) :
    rsaVerifyVal n e (rsaSign n d m) = m :=
  (rsa_sign_verify_of_coprime hed hpos hcop).trans (Nat.mod_eq_of_lt hm)

/-- Sharpness of the coprimality condition in `rsa_euler_step` (`main.tex:174`): for the
non-squarefree modulus `n = 4` (`φ(4) = 2`), `e = 3`, `d = 3` satisfy `e * d = 4 * φ(4) + 1`,
yet the non-coprime message `m = 2` fails verification (`((2 ^ 3 % 4) ^ 3) % 4 = 0 ≠ 2 % 4`). -/
theorem rsa_coprime_sharp :
    3 * 3 = 4 * Nat.totient 4 + 1 ∧ ¬ rsaVerify 4 3 2 (rsaSign 4 3 2) := by
  refine ⟨by decide, ?_⟩
  rw [rsaVerify_iff]
  decide

/-- Full two-prime RSA signature correctness for every message `m : ℕ` (without requiring
coprimality), directly instantiating `Cslib.Crypto.rsaEval_rsaInvert_mod` on
`Cslib.Crypto.RSADesc` (`main.tex:130-196`). -/
theorem rsa_sign_verify_desc (desc : Cslib.Crypto.RSADesc) (m : ℕ) :
    rsaVerify desc.modulus desc.e m (rsaSign desc.modulus desc.d m) :=
  Cslib.Crypto.rsaEval_rsaInvert_mod desc m

/-- Full two-prime RSA signature recovery `rsaVerifyVal N e (rsaSign N d m) = m` for any
message `m < desc.modulus` (`main.tex:137`, `eq:rsa_decrypt`), directly instantiating
`Cslib.Crypto.rsaEval_rsaInvert`. -/
theorem rsa_verifyVal_sign_desc_lt (desc : Cslib.Crypto.RSADesc) {m : ℕ} (hm : m < desc.modulus) :
    rsaVerifyVal desc.modulus desc.e (rsaSign desc.modulus desc.d m) = m :=
  Cslib.Crypto.rsaEval_rsaInvert desc hm

/-- Unconditional non-degenerate RSA witness on distinct primes `p = 11`, `q = 13` (`N = 143`,
`φ(N) = 120`, `e = 7`, `d = 103`, message `m = 42 < 143`), showing joint satisfiability of
`Cslib.Crypto.RSADesc` and exact signature recovery. -/
theorem rsa_nonvacuity :
    ∃ desc : Cslib.Crypto.RSADesc,
      desc.modulus = 143 ∧
      Nat.Coprime 42 desc.modulus ∧
      42 < desc.modulus ∧
      rsaVerify desc.modulus desc.e 42 (rsaSign desc.modulus desc.d 42) ∧
      rsaVerifyVal desc.modulus desc.e (rsaSign desc.modulus desc.d 42) = 42 := by
  let desc : Cslib.Crypto.RSADesc :=
    { p := 11
      q := 13
      e := 7
      d := 103
      hp := by decide
      hq := by decide
      hpq := by decide
      he := by decide
      hed := by decide }
  refine ⟨desc, rfl, by decide, by decide, rsa_sign_verify_desc desc 42,
    rsa_verifyVal_sign_desc_lt desc (by decide)⟩

end Papers.arxiv_2505_23773
