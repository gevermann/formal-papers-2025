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

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# DSA Digital Signatures (`arXiv:2505.23773`, Section 2.2)

Formalizes the Digital Signature Algorithm (DSA) parameters, subgroup-order property, signing,
verification, and correctness proof from Section 2.2 (`main.tex:202-343`, Equations
`eq:dsa_1`–`eq:dsa_21`) of Serengil and Ozpinar (`arXiv:2505.23773`).

## Main definitions

* `Papers.arxiv_2505_23773.DSAParams`: prime domain parameters `(p, q, h, g)` satisfying
  `q ∣ p - 1`, `2 ≤ h ≤ p - 2`, and `g = h ^ ((p - 1) / q) % p` (`eq:dsa_1`–`eq:dsa_2`).
* `Papers.arxiv_2505_23773.DSAParams.publicKey`: public key `y = g ^ x % p` (`eq:dsa_6`).
* `Papers.arxiv_2505_23773.DSAParams.signR`, `DSAParams.signS`: DSA signature pair `(r, s)`
  (`eq:dsa_7`–`eq:dsa_8`).
* `Papers.arxiv_2505_23773.DSAParams.verifyU1`, `DSAParams.verifyU2`, `DSAParams.verifyVal`:
  DSA verification scalars and check value `((g ^ u₁ * y ^ u₂) % p) % q`
  (`eq:dsa_9`–`eq:dsa_10`, `eq:dsa_21`).
* `Papers.arxiv_2505_23773.DSAParams.verifyValLiteralEq11`: literal Equation `eq:dsa_11`
  (`main.tex:272`), which omits the outer `% p` reduction before `% q`.

## Main results

* `Papers.arxiv_2505_23773.DSAParams.g_pow_q_mod_p`: `g ^ q % p = 1` via Fermat's Little Theorem
  (`eq:dsa_3`–`eq:dsa_5`, `main.tex:220-235`).
* `Papers.arxiv_2505_23773.DSAParams.orderOf_g_eq_q`: whenever `1 < g`, `g` has exact
  multiplicative order `q` in `ZMod p`.
* `Papers.arxiv_2505_23773.DSAParams.verify_pow_mod_p`:
  `(g ^ u₁.val * y ^ u₂.val) % p = g ^ k % p` (`eq:dsa_15`–`eq:dsa_19`, `main.tex:298-329`).
* `Papers.arxiv_2505_23773.DSAParams.verify_correct` and
  `Papers.arxiv_2505_23773.DSAParams.verify_correct_factored`: full DSA verification
  correctness (`eq:dsa_20`–`eq:dsa_21`, `main.tex:335-343`).
* `Papers.arxiv_2505_23773.dsa_eq11_counterexample`: concrete counterexample (`p = 7`, `q = 3`,
  `h = 2`, `g = 4`, `x = 1`, `k = 2`, `H(m) = 2`) refuting literal `eq:dsa_11` (`main.tex:272`)
  under all standing hypotheses, paired with verification of the repaired `eq:dsa_21`.
* `Papers.arxiv_2505_23773.dsa_nonvacuity`: unconditional non-degenerate DSA witness
  (`p = 23`, `q = 11`, `h = 2`, `g = 4`, `x = 3`, `k = 5`, `H(m) = 7`).
-/

public section

namespace Papers.arxiv_2505_23773

/-- Domain parameters for the Digital Signature Algorithm (`main.tex:204-216`,
`eq:dsa_1`–`eq:dsa_2`): primes `p` and `q` with `q ∣ p - 1`, witness `h ∈ [2, p - 2]`, and
subgroup generator `g = h ^ ((p - 1) / q) % p`. -/
@[ext]
structure DSAParams where
  /-- Prime modulus `p`. -/
  p : ℕ
  /-- Prime subgroup order `q` dividing `p - 1`. -/
  q : ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Primality of `q`. -/
  hq : q.Prime
  /-- Divisibility `q ∣ p - 1` (`eq:dsa_1`, `main.tex:208`). -/
  hq_dvd : q ∣ p - 1
  /-- Base witness `h ∈ [2, p - 2]` (`main.tex:211`). -/
  h : ℕ
  /-- Lower bound `2 ≤ h`. -/
  hh_lo : 2 ≤ h
  /-- Upper bound `h ≤ p - 2`. -/
  hh_hi : h ≤ p - 2
  /-- Subgroup generator `g = h ^ ((p - 1) / q) % p` (`eq:dsa_2`, `main.tex:215`). -/
  g : ℕ
  /-- Defining equation for `g`. -/
  hg : g = h ^ ((p - 1) / q) % p

namespace DSAParams

/-- `p` is strictly positive. -/
theorem p_pos (params : DSAParams) : 0 < params.p :=
  params.hp.pos

/-- `q` is strictly positive. -/
theorem q_pos (params : DSAParams) : 0 < params.q :=
  params.hq.pos

/-- `1 < p` holds for any DSA modulus. -/
theorem one_lt_p (params : DSAParams) : 1 < params.p :=
  params.hp.one_lt

/-- `h` is coprime to the prime modulus `p` since `2 ≤ h ≤ p - 2`. -/
theorem coprime_h_p (params : DSAParams) : Nat.Coprime params.h params.p := by
  have hlo := params.hh_lo
  have hhi := params.hh_hi
  have hp1 := params.one_lt_p
  have hpos : 0 < params.h := by omega
  have hlt : params.h < params.p := by omega
  exact (params.hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm

/-- Subgroup order identity `g ^ q % p = 1` via Fermat's Little Theorem
(`main.tex:220-235`, `eq:dsa_3`–`eq:dsa_5`). -/
theorem g_pow_q_mod_p (params : DSAParams) :
    params.g ^ params.q % params.p = 1 := by
  have h1 : params.g ^ params.q ≡ params.h ^ (params.p - 1) [MOD params.p] := by
    calc params.g ^ params.q
        = (params.h ^ ((params.p - 1) / params.q) % params.p) ^ params.q := by rw [params.hg]
      _ ≡ (params.h ^ ((params.p - 1) / params.q)) ^ params.q [MOD params.p] :=
          (Nat.mod_modEq _ _).pow params.q
      _ = params.h ^ (((params.p - 1) / params.q) * params.q) := by rw [← pow_mul]
      _ = params.h ^ (params.p - 1) := by rw [Nat.div_mul_cancel params.hq_dvd]
  have hflt : params.h ^ (params.p - 1) ≡ 1 [MOD params.p] :=
    Nat.ModEq.pow_card_sub_one_eq_one params.hp params.coprime_h_p
  have hmod := h1.trans hflt
  rw [Nat.ModEq, Nat.mod_eq_of_lt params.one_lt_p] at hmod
  exact hmod

/-- In `ZMod p`, `g ^ q = 1` (`eq:dsa_5`, `main.tex:234`). -/
theorem g_pow_q_zmod (params : DSAParams) :
    (params.g : ZMod params.p) ^ params.q = 1 := by
  have h : params.g ^ params.q ≡ 1 [MOD params.p] := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt params.one_lt_p]
    exact params.g_pow_q_mod_p
  simpa [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

/-- Whenever `1 < g`, the generator `g` has exact multiplicative order `q` in `ZMod p`. -/
theorem orderOf_g_eq_q (params : DSAParams) (hg1 : 1 < params.g) :
    orderOf (params.g : ZMod params.p) = params.q := by
  have : Fact params.q.Prime := ⟨params.hq⟩
  have hglt : params.g < params.p := by
    rw [params.hg]
    exact Nat.mod_lt _ params.p_pos
  have hg_ne_one : (params.g : ZMod params.p) ≠ 1 := by
    intro h
    have hmod : params.g ≡ 1 [MOD params.p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hglt, Nat.mod_eq_of_lt params.one_lt_p] at hmod
    omega
  exact orderOf_eq_prime params.g_pow_q_zmod hg_ne_one

/-- Exponent reduction modulo `q`: if `a ≡ b [MOD q]`, then `g ^ a % p = g ^ b % p`. -/
theorem g_pow_mod_p_of_modEq (params : DSAParams) {a b : ℕ} (hab : a ≡ b [MOD params.q]) :
    params.g ^ a % params.p = params.g ^ b % params.p := by
  have hred (n : ℕ) : params.g ^ n ≡ params.g ^ (n % params.q) [MOD params.p] := by
    have hdiv : n = params.q * (n / params.q) + n % params.q := (Nat.div_add_mod n params.q).symm
    conv_lhs => rw [hdiv]
    rw [pow_add, pow_mul]
    have hpow : (params.g ^ params.q) ^ (n / params.q) ≡ 1 [MOD params.p] := by
      have hgq : params.g ^ params.q ≡ 1 [MOD params.p] := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt params.one_lt_p]
        exact params.g_pow_q_mod_p
      simpa [one_pow] using hgq.pow (n / params.q)
    simpa [one_mul] using hpow.mul_right (params.g ^ (n % params.q))
  have heq : params.g ^ a ≡ params.g ^ b [MOD params.p] :=
    (hred a).trans (by rw [hab]; exact (hred b).symm)
  exact heq

/-- DSA public key `y = g ^ x % p` (`main.tex:241`, `eq:dsa_6`). -/
def publicKey (params : DSAParams) (x : ℕ) : ℕ :=
  params.g ^ x % params.p

/-- First component `r = (g ^ k % p) % q` of a DSA signature (`main.tex:248`, `eq:dsa_7`). -/
def signR (params : DSAParams) (k : ℕ) : ℕ :=
  (params.g ^ k % params.p) % params.q

/-- Second component `s = (H(m) + x * r) * k⁻¹` in `ZMod q` of a DSA signature
(`main.tex:253`, `eq:dsa_8`). -/
def signS (params : DSAParams) (x hm k : ℕ) : ZMod params.q :=
  ((hm : ZMod params.q) + (x : ZMod params.q) * (params.signR k : ZMod params.q)) *
    (k : ZMod params.q)⁻¹

/-- First verification exponent `u₁ = H(m) * s⁻¹` in `ZMod q` (`main.tex:260`, `eq:dsa_9`). -/
def verifyU1 (params : DSAParams) (hm : ℕ) (s : ZMod params.q) : ZMod params.q :=
  (hm : ZMod params.q) * s⁻¹

/-- Second verification exponent `u₂ = r * s⁻¹` in `ZMod q` (`main.tex:265`, `eq:dsa_10`). -/
def verifyU2 (params : DSAParams) (r : ℕ) (s : ZMod params.q) : ZMod params.q :=
  (r : ZMod params.q) * s⁻¹

/-- Standard DSA verification value `((g ^ u₁ * y ^ u₂) % p) % q` (`main.tex:342`, `eq:dsa_21`). -/
def verifyVal (params : DSAParams) (y hm r : ℕ) (s : ZMod params.q) : ℕ :=
  ((params.g ^ (params.verifyU1 hm s).val * y ^ (params.verifyU2 r s).val) % params.p) % params.q

/-- Literal Equation `eq:dsa_11` (`main.tex:272`), which reduces `g ^ u₁` and `y ^ u₂` modulo `p`
individually and then reduces their product directly modulo `q` without an outer `% p`. -/
def verifyValLiteralEq11 (params : DSAParams) (y hm r : ℕ) (s : ZMod params.q) : ℕ :=
  ((params.g ^ (params.verifyU1 hm s).val % params.p) *
    (y ^ (params.verifyU2 r s).val % params.p)) % params.q

/-- Core modular exponent relation `u₁ + x * u₂ = k` in `ZMod q` (`main.tex:278-294`,
`eq:dsa_12`–`eq:dsa_14`). -/
theorem verify_exponent_identity (params : DSAParams) (x hm k : ℕ)
    (hk : (k : ZMod params.q) ≠ 0) (hs : params.signS x hm k ≠ 0) :
    params.verifyU1 hm (params.signS x hm k) +
      (x : ZMod params.q) * params.verifyU2 (params.signR k) (params.signS x hm k) =
      (k : ZMod params.q) := by
  have : Fact params.q.Prime := ⟨params.hq⟩
  set s := params.signS x hm k
  have hsk : s * (k : ZMod params.q) =
      (hm : ZMod params.q) + (x : ZMod params.q) * (params.signR k : ZMod params.q) := by
    simp only [s, signS]
    rw [mul_assoc, inv_mul_cancel₀ hk, mul_one]
  calc params.verifyU1 hm s + (x : ZMod params.q) * params.verifyU2 (params.signR k) s
      = ((hm : ZMod params.q) + (x : ZMod params.q) * (params.signR k : ZMod params.q)) * s⁻¹ := by
        simp only [verifyU1, verifyU2]
        ring
    _ = (s * (k : ZMod params.q)) * s⁻¹ := by rw [← hsk]
    _ = (k : ZMod params.q) := by rw [mul_comm s, mul_assoc, mul_inv_cancel₀ hs, mul_one]

/-- Verification group-element recovery `(g ^ u₁ * y ^ u₂) % p = g ^ k % p`
(`main.tex:298-329`, `eq:dsa_15`–`eq:dsa_19`). -/
theorem verify_pow_mod_p (params : DSAParams) (x hm k : ℕ)
    (hk : (k : ZMod params.q) ≠ 0) (hs : params.signS x hm k ≠ 0) :
    (params.g ^ (params.verifyU1 hm (params.signS x hm k)).val *
      (params.publicKey x) ^ (params.verifyU2 (params.signR k) (params.signS x hm k)).val) %
      params.p = params.g ^ k % params.p := by
  have : NeZero params.q := ⟨params.q_pos.ne'⟩
  set s := params.signS x hm k
  set u₁ := params.verifyU1 hm s
  set u₂ := params.verifyU2 (params.signR k) s
  have hexp_zmod : ((u₁.val + x * u₂.val : ℕ) : ZMod params.q) = (k : ZMod params.q) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact params.verify_exponent_identity x hm k hk hs
  have hexp_mod : u₁.val + x * u₂.val ≡ k [MOD params.q] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hexp_zmod
  have hmod : params.g ^ u₁.val * (params.publicKey x) ^ u₂.val ≡
      params.g ^ (u₁.val + x * u₂.val) [MOD params.p] := by
    calc params.g ^ u₁.val * (params.g ^ x % params.p) ^ u₂.val
        ≡ params.g ^ u₁.val * (params.g ^ x) ^ u₂.val [MOD params.p] :=
          Nat.ModEq.mul_left _ ((Nat.mod_modEq _ _).pow u₂.val)
      _ = params.g ^ (u₁.val + x * u₂.val) := by rw [← pow_mul, ← pow_add]
  exact hmod.trans (params.g_pow_mod_p_of_modEq hexp_mod)

/-- DSA verification correctness (`main.tex:335-343`, `eq:dsa_20`–`eq:dsa_21`):
under `k ≢ 0 [MOD q]` and `s ≠ 0`, `verifyVal y H(m) r s = r`. -/
theorem verify_correct (params : DSAParams) (x hm k : ℕ)
    (hk : (k : ZMod params.q) ≠ 0) (hs : params.signS x hm k ≠ 0) :
    params.verifyVal (params.publicKey x) hm (params.signR k) (params.signS x hm k) =
      params.signR k := by
  simp only [verifyVal]
  rw [params.verify_pow_mod_p x hm k hk hs]
  rfl

/-- Equivalent factored-mod-`p` form of DSA verification repairing `eq:dsa_11` (`main.tex:272`):
`(((g ^ u₁ % p) * (y ^ u₂ % p)) % p) % q = r`. -/
theorem verify_correct_factored (params : DSAParams) (x hm k : ℕ)
    (hk : (k : ZMod params.q) ≠ 0) (hs : params.signS x hm k ≠ 0) :
    (((params.g ^ (params.verifyU1 hm (params.signS x hm k)).val % params.p) *
      ((params.publicKey x) ^ (params.verifyU2 (params.signR k) (params.signS x hm k)).val %
        params.p)) % params.p) % params.q = params.signR k := by
  rw [← Nat.mul_mod]
  exact params.verify_correct x hm k hk hs

end DSAParams

/-- Concrete counterexample to literal Equation `eq:dsa_11` (`main.tex:272`) under all standing
and local hypotheses of Section 2.2 (`p = 7`, `q = 3`, `h = 2 ∈ [2, p - 2]`, `g = 4 > 1`,
`x = 1 ∈ [1, q - 1]`, `k = 2 ∈ [1, q - 1]`, `H(m) = 2`, `r = 2 ≠ 0`, `s = 2 ≠ 0`):
literal `((g ^ u₁ % p) * (y ^ u₂ % p)) % q` evaluates to `1 ≠ 2 = r`, while the repaired
Equation `eq:dsa_21` (`((g ^ u₁ * y ^ u₂) % p) % q`) evaluates to `2 = r`. -/
theorem dsa_eq11_counterexample :
    ∃ (params : DSAParams) (x hm k : ℕ),
      1 < params.g ∧
      1 ≤ x ∧ x < params.q ∧
      1 ≤ k ∧ k < params.q ∧
      params.signR k ≠ 0 ∧
      params.signS x hm k ≠ 0 ∧
      params.verifyValLiteralEq11 (params.publicKey x) hm (params.signR k)
        (params.signS x hm k) ≠ params.signR k ∧
      params.verifyVal (params.publicKey x) hm (params.signR k)
        (params.signS x hm k) = params.signR k := by
  let params : DSAParams :=
    { p := 7
      q := 3
      hp := by decide
      hq := by decide
      hq_dvd := by decide
      h := 2
      hh_lo := by decide
      hh_hi := by decide
      g := 4
      hg := by decide }
  have hinv2 : ((2 : ZMod 3)⁻¹) = 2 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact inv_eq_of_mul_eq_one_right (a := (2 : ZMod 3)) rfl
  have hr_eq : params.signR 2 = 2 := by
    simp only [DSAParams.signR, params]
    decide
  have hs_eq : params.signS 1 2 2 = (2 : ZMod 3) := by
    simp only [DSAParams.signS, hr_eq, params]
    rw [show ((2 : ℕ) : ZMod 3)⁻¹ = (2 : ZMod 3) from hinv2]
    decide
  have hs : params.signS 1 2 2 ≠ 0 := by
    rw [hs_eq]
    decide
  have hneq : params.verifyValLiteralEq11 (params.publicKey 1) 2 (params.signR 2)
      (params.signS 1 2 2) ≠ params.signR 2 := by
    rw [hr_eq, hs_eq]
    simp only [DSAParams.verifyValLiteralEq11, DSAParams.verifyU1, DSAParams.verifyU2,
      DSAParams.publicKey, params]
    rw [hinv2]
    decide
  refine ⟨params, 1, 2, 2, by decide, by decide, by decide, by decide, by decide,
    ?_, hs, hneq, params.verify_correct 1 2 2 (by decide) hs⟩
  rw [hr_eq]
  decide

/-- Unconditional non-degenerate DSA witness (`p = 23`, `q = 11`, `h = 2`, `g = 4`,
`orderOf g = 11`, `x = 3`, `k = 5`, `H(m) = 7`, `r ≠ 0`, `s ≠ 0`), showing joint satisfiability
of `DSAParams` and exact verification. -/
theorem dsa_nonvacuity :
    ∃ (params : DSAParams) (x hm k : ℕ),
      params.p = 23 ∧ params.q = 11 ∧
      orderOf (params.g : ZMod params.p) = params.q ∧
      1 ≤ x ∧ x < params.q ∧
      1 ≤ k ∧ k < params.q ∧
      params.signR k ≠ 0 ∧
      params.signS x hm k ≠ 0 ∧
      params.verifyVal (params.publicKey x) hm (params.signR k)
        (params.signS x hm k) = params.signR k := by
  let params : DSAParams :=
    { p := 23
      q := 11
      hp := by decide
      hq := by decide
      hq_dvd := by decide
      h := 2
      hh_lo := by decide
      hh_hi := by decide
      g := 4
      hg := by decide }
  have hinv5 : ((5 : ZMod 11)⁻¹) = 9 := by
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact inv_eq_of_mul_eq_one_right (a := (5 : ZMod 11)) rfl
  have hr_eq : params.signR 5 = 1 := by
    simp only [DSAParams.signR, params]
    decide
  have hs_eq : params.signS 3 7 5 = (2 : ZMod 11) := by
    simp only [DSAParams.signS, hr_eq, params]
    rw [show ((5 : ℕ) : ZMod 11)⁻¹ = (9 : ZMod 11) from hinv5]
    decide
  have hs : params.signS 3 7 5 ≠ 0 := by
    rw [hs_eq]
    decide
  have hr : params.signR 5 ≠ 0 := by
    rw [hr_eq]
    decide
  refine ⟨params, 3, 7, 5, rfl, rfl, params.orderOf_g_eq_q (by decide),
    by decide, by decide, by decide, by decide, hr, hs,
    params.verify_correct 3 7 5 (by decide) hs⟩

end Papers.arxiv_2505_23773
