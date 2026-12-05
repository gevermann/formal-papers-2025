module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Vasavi Venkata Lakshmi, Ziaul Haque
   Choudhury, "Secure Data Access in Cloud Environments Using Quantum Cryptography",
   arXiv:2506.10028, https://arxiv.org/abs/2506.10028. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.ShannonCiphers
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Characterization
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.LawfulXor.Equiv

/-!
# One-Time Pad Encryption and Key-Reuse Analysis (`arXiv:2506.10028` §3.2, §3.10–3.11, §4.4)

This module formalizes the one-time pad encryption layer ("QOTP" in the source paper's terminology,
meaning classical bitwise XOR encryption keyed by QKD) from Sections 3.2, 3.10, 3.11, and 4.4 of
S. Vasavi Venkata Lakshmi and Ziaul Haque Choudhury, *Secure Data Access in Cloud Environments
Using Quantum Cryptography* (`arXiv:2506.10028`).

## Main definitions

* `Papers.arxiv_2506_10028.cloudOTP`: the `l`-bit bitwise XOR one-time pad
  (`Cslib.Crypto.Protocols.PerfectSecrecy.otp`).
* `Papers.arxiv_2506_10028.modularOTP`: the modular-addition one-time pad over any finite
  additive group (`Cslib.Crypto.Protocols.PerfectSecrecy.additiveOTP`, §3.2).
* `Papers.arxiv_2506_10028.xorEncScheme`: bitwise XOR encryption with an arbitrary key
  distribution `gen : PMF (BitVec l)`, used to characterize Criterion 2 (key uniformity).
* `Papers.arxiv_2506_10028.twoTimePad`: two-message encryption reusing a single uniform `l`-bit
  key (`c₁ = p₁ ⊕ k`, `c₂ = p₂ ⊕ k`, Equations (1)–(2)).

## Main results

* `Papers.arxiv_2506_10028.cloudOTP_decrypt_encrypt`: XOR decryption recovers the plaintext
  (§3.10–3.11, Equation (3)).
* `Papers.arxiv_2506_10028.cloudOTP_worked_example`: verification of the 4-bit example
  `1101 ⊕ 1010 = 0111` and `0111 ⊕ 1010 = 1101` (§3.10–3.11).
* `Papers.arxiv_2506_10028.cloudOTP_perfectlySecret` and
  `Papers.arxiv_2506_10028.modularOTP_perfectlySecret`: unconditional Shannon perfect secrecy
  (§3.2, §4.4, §4.5 Table).
* `Papers.arxiv_2506_10028.perfectlySecret_key_length_ge`: Criterion 1 — key bit-length must be
  at least message bit-length (§3.2).
* `Papers.arxiv_2506_10028.xorEncScheme_perfectlySecret_iff_uniform`: Criterion 2 — bitwise XOR
  encryption is perfectly secret if and only if the key distribution is uniform (§3.2).
* `Papers.arxiv_2506_10028.twoTimePad_xor_cancel`,
  `Papers.arxiv_2506_10028.twoTimePad_support_xor_eq`, and
  `Papers.arxiv_2506_10028.not_perfectlySecret_twoTimePad`: Criterion 3 and Equations (1)–(2) —
  key reuse reveals `p₁ ⊕ p₂` and strictly violates perfect secrecy for every `l ≥ 1`.
-/

public section

namespace Papers.arxiv_2506_10028

open Cslib.Crypto.Protocols.PerfectSecrecy Cslib.Probability.PMF

private lemma fintype_card_bitVec (l : ℕ) : Fintype.card (BitVec l) = 2 ^ l := by
  let e : BitVec l ≃ Fin (2 ^ l) :=
    { toFun := BitVec.toFin
      invFun := BitVec.ofFin
      left_inv := BitVec.ofFin_toFin
      right_inv := BitVec.toFin_ofFin }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-! ### Bitwise XOR and modular-addition one-time pad (§3.2, §3.10–3.11, §4.4) -/

/-- The bitwise XOR one-time pad over `l`-bit binary strings (`arXiv:2506.10028` §3.2, §3.10–3.11,
Equation (3)), recalling `Cslib.Crypto.Protocols.PerfectSecrecy.otp`. -/
noncomputable abbrev cloudOTP (l : ℕ) : EncScheme (BitVec l) (BitVec l) (BitVec l) :=
  otp l

/-- The modular-addition one-time pad over any finite additive group `G` (`arXiv:2506.10028` §3.2,
`paper.md:65`; e.g. `G = ZMod q` with `[NeZero q]`), recalling
`Cslib.Crypto.Protocols.PerfectSecrecy.additiveOTP`. -/
noncomputable abbrev modularOTP (G : Type*) [AddGroup G] [Fintype G] : EncScheme G G G :=
  additiveOTP G

/-- Bitwise XOR decryption restores the original plaintext (`(m ⊕ k) ⊕ k = m`,
`arXiv:2506.10028` §3.10–3.11, Equation (3)). -/
theorem cloudOTP_decrypt_encrypt {l : ℕ} (m k : BitVec l) :
    (m ^^^ k) ^^^ k = m := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Applying `cloudOTP`'s decryption function to an encrypted message recovers the plaintext
(`arXiv:2506.10028` §3.11). -/
theorem cloudOTP_dec_enc {l : ℕ} (k m : BitVec l) :
    (cloudOTP l).dec k (k ^^^ m) = m :=
  xor_cancel_left k m

/-- Worked 4-bit encryption and decryption example (`arXiv:2506.10028` §3.10–3.11,
`paper.md:175-182`): `M = 1101`, `K = 1010`, `C = 1101 ⊕ 1010 = 0111`, and
`0111 ⊕ 1010 = 1101`. -/
theorem cloudOTP_worked_example :
    ((0b1101#4 : BitVec 4) ^^^ (0b1010#4 : BitVec 4) = 0b0111#4) ∧
    ((0b0111#4 : BitVec 4) ^^^ (0b1010#4 : BitVec 4) = 0b1101#4) := by
  decide

/-- Every plaintext under `cloudOTP l` induces the uniform ciphertext distribution
(`arXiv:2506.10028` §3.2, `paper.md:57`). -/
theorem cloudOTP_ciphertextDist_eq_uniform (l : ℕ) (m : BitVec l) :
    (cloudOTP l).ciphertextDist m = uniformOfFintype (BitVec l) :=
  otp_ciphertextDist_eq_uniform l m

/-- Unconditional (Shannon) perfect secrecy of the bitwise XOR one-time pad
(`arXiv:2506.10028` §3.2, §4.4, §4.5 Table). -/
theorem cloudOTP_perfectlySecret (l : ℕ) : (cloudOTP l).PerfectlySecret :=
  otp_perfectlySecret l

/-- Unconditional (Shannon) perfect secrecy of the modular-addition one-time pad over any finite
additive group `G` (`arXiv:2506.10028` §3.2, `paper.md:65`). -/
theorem modularOTP_perfectlySecret (G : Type*) [AddGroup G] [Fintype G] :
    (modularOTP G).PerfectlySecret :=
  additiveOTP_perfectlySecret G

/-! ### Necessity of the OTP security criteria (§3.2, Equations (1)–(2)) -/

/-- Criterion 1 (`arXiv:2506.10028` §3.2, `paper.md:67`): any perfectly secret encryption scheme
mapping `m`-bit plaintexts with `k`-bit keys must satisfy `m ≤ k` (Shannon's key-space bound). -/
theorem perfectlySecret_key_length_ge {m k : ℕ} {C : Type}
    (scheme : EncScheme (BitVec m) (BitVec k) C) (h : scheme.PerfectlySecret) :
    m ≤ k := by
  have hcard := scheme.perfectlySecret_keySpace_ge h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, fintype_card_bitVec,
    fintype_card_bitVec] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard

/-- Bitwise XOR encryption over `BitVec l` parameterized by an arbitrary key distribution `gen`. -/
noncomputable def xorEncScheme {l : ℕ} (gen : PMF (BitVec l)) :
    EncScheme (BitVec l) (BitVec l) (BitVec l) :=
  .ofPure gen (· ^^^ ·) (· ^^^ ·) fun _ _ => by simp [xor_cancel_left]

/-- With the uniform key distribution, `xorEncScheme` coincides with `cloudOTP l`. -/
theorem xorEncScheme_uniform_eq_cloudOTP (l : ℕ) :
    xorEncScheme (uniformOfFintype (BitVec l)) = cloudOTP l := by
  rfl

/-- Exact ciphertext probability mass of `xorEncScheme gen` on plaintext `m` and ciphertext `c`:
the probability that the key equals `c ⊕ m`. -/
theorem xorEncScheme_ciphertextDist_apply {l : ℕ} (gen : PMF (BitVec l)) (m c : BitVec l) :
    (xorEncScheme gen).ciphertextDist m c = gen (c ^^^ m) := by
  rw [xorEncScheme, EncScheme.ciphertextDist_ofPure]
  have hfn : (fun k : BitVec l => k ^^^ m) = ⇑(Equiv.xor m) := by
    funext k
    simp [Equiv.xor, BitVec.xor_comm]
  rw [hfn, map_equiv_apply]
  simp [Equiv.xor, BitVec.xor_comm]

/-- Criterion 2 (`arXiv:2506.10028` §3.2, `paper.md:68`): bitwise XOR encryption over `BitVec l`
achieves Shannon perfect secrecy if and only if the key distribution is uniform. -/
theorem xorEncScheme_perfectlySecret_iff_uniform {l : ℕ} (gen : PMF (BitVec l)) :
    (xorEncScheme gen).PerfectlySecret ↔ gen = uniformOfFintype (BitVec l) := by
  constructor
  · intro hsec
    have hind : (xorEncScheme gen).CiphertextIndist :=
      (EncScheme.perfectlySecret_iff_ciphertextIndist _).mp hsec
    have hconst : ∀ k₁ k₂ : BitVec l, gen k₁ = gen k₂ := by
      intro k₁ k₂
      have heq := congrArg (fun p : PMF (BitVec l) => p k₁) (hind 0#l (k₁ ^^^ k₂))
      rw [xorEncScheme_ciphertextDist_apply, xorEncScheme_ciphertextDist_apply] at heq
      rw [BitVec.xor_zero, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at heq
      exact heq
    ext k
    rw [uniformOfFintype_apply]
    have hsum : ∑ x : BitVec l, gen x = 1 := by
      simpa [tsum_fintype] using gen.tsum_coe
    have hcard_mul : (Fintype.card (BitVec l) : ENNReal) * gen k = 1 := by
      calc
        (Fintype.card (BitVec l) : ENNReal) * gen k = ∑ _ : BitVec l, gen k := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ x : BitVec l, gen x := Finset.sum_congr rfl fun x _ => hconst k x
        _ = 1 := hsum
    have hne0 : (Fintype.card (BitVec l) : ENNReal) ≠ 0 := by
      rw [fintype_card_bitVec]
      positivity
    have hneTop : (Fintype.card (BitVec l) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc
      gen k = (Fintype.card (BitVec l) : ENNReal)⁻¹ *
          ((Fintype.card (BitVec l) : ENNReal) * gen k) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hneTop, one_mul]
      _ = (Fintype.card (BitVec l) : ENNReal)⁻¹ := by rw [hcard_mul, mul_one]
  · intro hgen
    subst hgen
    exact otp_perfectlySecret l

/-- Equations (1)–(2) key-reuse cancellation (`arXiv:2506.10028` §3.2, `paper.md:78-82`):
if `c₁ = p₁ ⊕ k` and `c₂ = p₂ ⊕ k`, then `c₁ ⊕ c₂ = p₁ ⊕ p₂` (since `k ⊕ k = 0`). -/
theorem twoTimePad_xor_cancel {l : ℕ} (p₁ p₂ k : BitVec l) :
    (p₁ ^^^ k) ^^^ (p₂ ^^^ k) = p₁ ^^^ p₂ := by
  calc
    (p₁ ^^^ k) ^^^ (p₂ ^^^ k) = p₁ ^^^ ((k ^^^ p₂) ^^^ k) := by
      simp only [BitVec.xor_assoc]
    _ = p₁ ^^^ ((p₂ ^^^ k) ^^^ k) := by rw [BitVec.xor_comm k p₂]
    _ = p₁ ^^^ p₂ := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Two-time pad encryption scheme reusing a single uniform `l`-bit key across a pair of messages
`(p₁, p₂) ↦ (p₁ ⊕ k, p₂ ⊕ k)` (`arXiv:2506.10028` §3.2, Equations (1)–(2)). -/
noncomputable def twoTimePad (l : ℕ) :
    EncScheme (BitVec l × BitVec l) (BitVec l) (BitVec l × BitVec l) :=
  .ofPure (uniformOfFintype (BitVec l))
    (fun k p => (p.1 ^^^ k, p.2 ^^^ k))
    (fun k c => (c.1 ^^^ k, c.2 ^^^ k))
    fun k p => by
      ext <;> simp

/-- Exact ciphertext distribution of `twoTimePad l`: probability `(2^l)⁻¹` when
`c₁ ⊕ c₂ = p₁ ⊕ p₂`, and `0` otherwise (`arXiv:2506.10028` §3.2, Equations (1)–(2)). -/
theorem twoTimePad_ciphertextDist_apply (l : ℕ) (p c : BitVec l × BitVec l) :
    (twoTimePad l).ciphertextDist p c =
      if c.1 ^^^ c.2 = p.1 ^^^ p.2 then (2 ^ l : ENNReal)⁻¹ else 0 := by
  rw [twoTimePad, EncScheme.ciphertextDist_ofPure, uniformOfFintype_map_apply]
  have hcard : Fintype.card (BitVec l) = 2 ^ l := fintype_card_bitVec l
  split_ifs with hxor
  · have huniq : Nat.card {k : BitVec l // (p.1 ^^^ k, p.2 ^^^ k) = c} = 1 := by
      have : Unique {k : BitVec l // (p.1 ^^^ k, p.2 ^^^ k) = c} :=
        { default := ⟨p.1 ^^^ c.1, by
            refine Prod.ext ?_ ?_
            · rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
            · calc
                p.2 ^^^ (p.1 ^^^ c.1) = (p.1 ^^^ p.2) ^^^ c.1 := by
                  rw [BitVec.xor_comm p.2, BitVec.xor_assoc, BitVec.xor_comm c.1 p.2,
                    ← BitVec.xor_assoc]
                _ = (c.1 ^^^ c.2) ^^^ c.1 := by rw [← hxor]
                _ = c.2 := by
                  rw [BitVec.xor_comm c.1 c.2, BitVec.xor_assoc, BitVec.xor_self,
                    BitVec.xor_zero]⟩
          uniq := fun ⟨k, hk⟩ => by
            apply Subtype.ext
            change k = p.1 ^^^ c.1
            have h1 : p.1 ^^^ k = c.1 := congrArg Prod.fst hk
            rw [← h1, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] }
      exact Nat.card_unique
    rw [huniq, hcard, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_div]
  · have hempty : IsEmpty {k : BitVec l // (p.1 ^^^ k, p.2 ^^^ k) = c} := by
      refine ⟨fun ⟨k, hk⟩ => hxor ?_⟩
      have h1 : p.1 ^^^ k = c.1 := congrArg Prod.fst hk
      have h2 : p.2 ^^^ k = c.2 := congrArg Prod.snd hk
      rw [← h1, ← h2, twoTimePad_xor_cancel]
    have hzero : Nat.card {k : BitVec l // (p.1 ^^^ k, p.2 ^^^ k) = c} = 0 :=
      Nat.card_eq_zero.mpr (Or.inl hempty)
    rw [hzero, Nat.cast_zero, ENNReal.zero_div]

/-- Every ciphertext pair in the support of `twoTimePad l` leaks the plaintext XOR `p₁ ⊕ p₂`
(`arXiv:2506.10028` §3.2, Equations (1)–(2)). -/
theorem twoTimePad_support_xor_eq {l : ℕ} {p c : BitVec l × BitVec l}
    (hc : c ∈ ((twoTimePad l).ciphertextDist p).support) :
    c.1 ^^^ c.2 = p.1 ^^^ p.2 := by
  by_contra hne
  have h0 : (twoTimePad l).ciphertextDist p c = 0 := by
    rw [twoTimePad_ciphertextDist_apply]
    simp only [hne, ↓reduceIte]
  exact Function.mem_support.mp hc h0

/-- Criterion 3 (`arXiv:2506.10028` §3.2, `paper.md:71-82`): for any positive bit-length `l ≥ 1`,
reusing an OTP key across two messages fails ciphertext indistinguishability. -/
theorem not_ciphertextIndist_twoTimePad {l : ℕ} (hl : 1 ≤ l) :
    ¬ (twoTimePad l).CiphertextIndist := by
  intro hind
  have h10 : (1#l : BitVec l) ≠ 0#l := by
    intro h
    have hval := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hval
    have h2 : 1 < 2 ^ l := one_lt_pow₀ (by decide : 1 < 2) (by omega)
    rw [Nat.mod_eq_of_lt h2, Nat.zero_mod] at hval
    exact one_ne_zero hval
  have heq := congrArg (fun d : PMF (BitVec l × BitVec l) => d (0#l, 0#l))
    (hind (0#l, 0#l) (0#l, 1#l))
  rw [twoTimePad_ciphertextDist_apply, twoTimePad_ciphertextDist_apply] at heq
  simp only [BitVec.xor_self, BitVec.zero_xor, Ne.symm h10, ↓reduceIte] at heq
  have hne : ((2 ^ l : ENNReal))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by norm_num))
  exact hne heq

/-- Criterion 3 (`arXiv:2506.10028` §3.2, `paper.md:71-82`): for any positive bit-length `l ≥ 1`,
the two-time pad is not perfectly secret. -/
theorem not_perfectlySecret_twoTimePad {l : ℕ} (hl : 1 ≤ l) :
    ¬ (twoTimePad l).PerfectlySecret := fun h =>
  not_ciphertextIndist_twoTimePad hl
    ((EncScheme.perfectlySecret_iff_ciphertextIndist _).mp h)

/-- Concrete non-degenerate witness on 4-bit strings: `cloudOTP 4` is perfectly secret, reproduces
the §3.10–3.11 example `1101 ⊕ 1010 = 0111`, and key reuse breaks perfect secrecy. -/
theorem oneTimePad_nonvacuity :
    (cloudOTP 4).PerfectlySecret ∧
    ((0b1101#4 : BitVec 4) ^^^ (0b1010#4 : BitVec 4) = 0b0111#4) ∧
    ¬ (twoTimePad 4).PerfectlySecret :=
  ⟨cloudOTP_perfectlySecret 4, cloudOTP_worked_example.1,
    not_perfectlySecret_twoTimePad (by decide)⟩

end Papers.arxiv_2506_10028
