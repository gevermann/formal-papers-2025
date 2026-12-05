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

public import Papers.arxiv_2502_16272.BFV
public import Papers.arxiv_2502_16272.PHE
public import Papers.arxiv_2502_16272.PaillierDamgardJurik

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.NormNum

/-!
# Privacy-Aware IPv4 White and Black List Searching (Algorithms 1 & 2)

This module formalizes Section 4 (`main.tex:495-560`) of `arXiv:2502.16272`:

- **IPv4 addressing and CIDR subnetting (`main.tex:496`)**: canonical `BitVec 32` carrier,
  4-octet construction, CIDR subnet masks, network/host decomposition, and subnet membership
  equivalence (`inSubnet`).
- **Source discrepancies in compiled Algorithms 1 & 2 (`main.tex:502-547`)**:
  1. Missing subnet mask on target `IP` (`main.tex:509, 534`): concrete false-negative
     counterexamples (`alg1_literal_unmasked_false_negative`,
     `alg2_literal_unmasked_false_negative`) on `192.168.0.10` in `192.168.0.0/24`.
  2. Comparing undecrypted ciphertext `Enc_diff = 0` (`main.tex:514, 539`): proofs that valid
     Paillier and Goldwasser–Micali ciphertexts are nonzero units
     (`paillier_sub_ciphertext_ne_zero`, `gm_mul_ciphertext_ne_zero`), so decryption prior to the
     zero test is mathematically necessary.
- **Repaired Algorithm 1 (`main.tex:498-522`)**:
  - Exact 32-bit modulus threshold (`ipv4_sub_mod_eq_zero_iff` for `2 ^ 32 ≤ M`, and sharpness
    false-positive construction `ipv4_sub_mod_false_positive_of_lt` for `1 ≤ M < 2 ^ 32`,
    specifically instantiated for `t = 65537` from `main.tex:208`).
  - Complete correctness theorems for BFV (single-slot and 16,384-slot OpenFHE SIMD batching),
    Paillier (both general-base and `CslibFrontier.Paillier`, paired with IND-CPA privacy under
    DCR), Damgård–Jurik (arbitrary `s ≥ 1`), Benaloh, and Okamoto–Uchiyama, plus list-level
    blacklist/whitelist search correctness.
- **Repaired Algorithm 2 (`main.tex:524-547`)**:
  - Complete correctness for 32-bit bitwise Goldwasser–Micali XOR subnet detection on
    `GoldwasserMicaliKey` (plus list-level blacklist/whitelist search correctness), paired with
    multi-bit Word-IND-CPA lifting via `CslibFrontier.Crypto.Computational.Encryption.Bitwise`.
-/

public section

namespace Papers.arxiv_2502_16272

open Cslib.Crypto

/-! ### IPv4 Addresses, CIDR Subnet Masks, and Blacklist/Whitelist Membership (`main.tex:496`) -/

/-- Canonical 32-bit IPv4 address carrier (`main.tex:496`). -/
abbrev IPv4Addr : Type :=
  BitVec 32

/-- Construct a 32-bit IPv4 address from its four 8-bit octets `a.b.c.d` (`main.tex:496`). -/
def ipv4OfOctets (a b c d : UInt8) : IPv4Addr :=
  BitVec.ofNat 32 (a.toNat * 2 ^ 24 + b.toNat * 2 ^ 16 + c.toNat * 2 ^ 8 + d.toNat)

/-- CIDR subnet mask `/prefixLen` (`0 ≤ prefixLen ≤ 32`) with `prefixLen` leading `1` bits
followed by `0` bits (`main.tex:496`). -/
def cidrMask (prefixLen : ℕ) : IPv4Addr :=
  if prefixLen = 0 then 0#32 else BitVec.allOnes 32 <<< (32 - min prefixLen 32)

/-- Network portion `ip ∧ mask` of an IPv4 address (`main.tex:496, 510`). -/
def networkPart (ip mask : IPv4Addr) : IPv4Addr :=
  ip &&& mask

/-- Host portion `ip ∧ ¬mask` of an IPv4 address (`main.tex:496`). -/
def hostPart (ip mask : IPv4Addr) : IPv4Addr :=
  ip &&& ~~~mask

/-- Subnet membership: `ip` belongs to the subnet `(net, mask)` iff their masked network parts
agree (`main.tex:496, 500`). -/
def inSubnet (ip net mask : IPv4Addr) : Prop :=
  networkPart ip mask = networkPart net mask

instance instDecidableInSubnet (ip net mask : IPv4Addr) : Decidable (inSubnet ip net mask) :=
  inferInstanceAs (Decidable (networkPart ip mask = networkPart net mask))

/-- A subnet rule pairing a network address with its subnet mask (`main.tex:506-507`). -/
@[ext]
structure SubnetRule where
  /-- Reference network address. -/
  network : IPv4Addr
  /-- Subnet mask selecting the network bits. -/
  mask : IPv4Addr

/-- Membership of `ip` in a list of subnet rules (blacklist or whitelist). -/
def matchesRuleList (ip : IPv4Addr) (rules : List SubnetRule) : Prop :=
  ∃ r ∈ rules, inSubnet ip r.network r.mask

/-- Every IPv4 address decomposes as the bitwise OR of its network part and host part
(`main.tex:496`). -/
theorem networkPart_or_hostPart (ip mask : IPv4Addr) :
    networkPart ip mask ||| hostPart ip mask = ip := by
  ext i
  simp only [networkPart, hostPart, BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
  cases ip[i] <;> cases mask[i] <;> rfl

/-- The network part and host part of any IPv4 address have disjoint bit supports. -/
theorem networkPart_and_hostPart (ip mask : IPv4Addr) :
    networkPart ip mask &&& hostPart ip mask = 0#32 := by
  ext i
  simp only [networkPart, hostPart, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
  cases ip[i] <;> cases mask[i] <;> rfl

/-- The `/24` CIDR subnet mask equals `0xffffff00` and `255.255.255.0` (`main.tex:496`). -/
theorem cidrMask_24_eq :
    cidrMask 24 = 0xffffff00#32 ∧ cidrMask 24 = ipv4OfOctets 255 255 255 0 := by
  decide

/-- Concrete check of the paper's `192.168.0.10/24` example (`main.tex:496`): network part is
`192.168.0.0` and host part is `0.0.0.10` (noting that `main.tex:496` misprints the host part as
`0.0.0.24`). -/
theorem example_192_168_0_10_subnet :
    let ip := ipv4OfOctets 192 168 0 10
    let mask := cidrMask 24
    networkPart ip mask = ipv4OfOctets 192 168 0 0 ∧
      hostPart ip mask = ipv4OfOctets 0 0 0 10 := by
  decide

/-- `inSubnet` is reflexive for every subnet mask. -/
theorem inSubnet_refl (ip mask : IPv4Addr) : inSubnet ip ip mask := by
  rw [inSubnet]

/-- `inSubnet` is symmetric for every subnet mask. -/
theorem inSubnet_symm {ip net mask : IPv4Addr} (h : inSubnet ip net mask) :
    inSubnet net ip mask :=
  h.symm

/-- `inSubnet` is transitive for every subnet mask. -/
theorem inSubnet_trans {ip₁ ip₂ ip₃ mask : IPv4Addr}
    (h₁ : inSubnet ip₁ ip₂ mask) (h₂ : inSubnet ip₂ ip₃ mask) :
    inSubnet ip₁ ip₃ mask :=
  h₁.trans h₂

/-! ### Source Discrepancies in Compiled Algorithms 1 & 2 (`main.tex:502-547`) -/

/-- **Counterexample to unmasked `IP` in Algorithm 1 (`main.tex:509-512`)**:
for `IP = 192.168.0.10`, `Network = 192.168.0.0`, and `Mask = /24`, `IP` belongs to the
blacklisted subnet (`inSubnet ip net mask`), yet encrypting unmasked `IP` and subtracting
`Network ∧ Mask` gives a nonzero residue modulo EVERY modulus `M ≥ 2 ^ 32` (false negative). -/
theorem alg1_literal_unmasked_false_negative {M : ℕ} (hM : 2 ^ 32 ≤ M) :
    let ip := ipv4OfOctets 192 168 0 10
    let net := ipv4OfOctets 192 168 0 0
    let mask := cidrMask 24
    inSubnet ip net mask ∧
      (ip.toNat : ZMod M) - ((networkPart net mask).toNat : ZMod M) ≠ 0 := by
  refine ⟨by decide, ?_⟩
  intro h0
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have : NeZero M := ⟨hMpos.ne'⟩
  have heq : (ipv4OfOctets 192 168 0 10).toNat =
      (networkPart (ipv4OfOctets 192 168 0 0) (cidrMask 24)).toNat := by
    have hcast : ((ipv4OfOctets 192 168 0 10).toNat : ZMod M) =
        ((networkPart (ipv4OfOctets 192 168 0 0) (cidrMask 24)).toNat : ZMod M) :=
      sub_eq_zero.mp h0
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (BitVec.isLt _) hM),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (BitVec.isLt _) hM)] at hval
    exact hval
  have hne : (ipv4OfOctets 192 168 0 10).toNat ≠
      (networkPart (ipv4OfOctets 192 168 0 0) (cidrMask 24)).toNat := by
    decide
  exact hne heq

/-- **Counterexample to unmasked `IP` in Algorithm 2 (`main.tex:534-537`)**:
for `IP = 192.168.0.10`, `Network = 192.168.0.0`, and `Mask = /24`, `IP` belongs to the
blacklisted subnet, yet unmasked `IP ⊕ (Network ∧ Mask) = 0.0.0.10 ≠ 0` (false negative). -/
theorem alg2_literal_unmasked_false_negative :
    let ip := ipv4OfOctets 192 168 0 10
    let net := ipv4OfOctets 192 168 0 0
    let mask := cidrMask 24
    inSubnet ip net mask ∧ ip ^^^ networkPart net mask ≠ 0#32 := by
  decide

/-- **Undecrypted ciphertext comparison failure in Algorithm 1 (`main.tex:514`)**:
every valid Paillier ciphertext (and every homomorphic difference ciphertext, even of two equal
plaintexts) is a unit in `ZMod (K.N ^ 2)` and therefore strictly nonzero, so comparing
`Enc_diff = 0` without decryption always fails. -/
theorem paillier_sub_ciphertext_ne_zero (K : PaillierGeneralKey) (m₁ m₂ : ℕ) {r₁ r₂ : ℕ}
    (hr₁ : r₁.Coprime K.N) (hr₂ : r₂.Coprime K.N) :
    K.encrypt m₁ r₁ * (K.encrypt m₂ r₂)⁻¹ ≠ 0 := by
  have : NeZero (K.N ^ 2) := ⟨(pow_pos K.N_pos 2).ne'⟩
  have : Nontrivial (ZMod (K.N ^ 2)) :=
    ZMod.nontrivial_iff.mpr (by have := K.one_lt_N; nlinarith)
  have hu₁ : IsUnit (K.encrypt m₁ r₁) := K.isUnit_encrypt m₁ hr₁
  have hu₂ : IsUnit (K.encrypt m₂ r₂) := K.isUnit_encrypt m₂ hr₂
  obtain ⟨u₂, hu₂_eq⟩ := hu₂
  have hu₂_inv : IsUnit ((K.encrypt m₂ r₂)⁻¹) := by
    rw [← hu₂_eq, ZMod.inv_coe_unit]
    exact Units.isUnit u₂⁻¹
  exact (hu₁.mul hu₂_inv).ne_zero

/-- **Undecrypted ciphertext comparison failure in Algorithm 2 (`main.tex:539`)**:
every valid Goldwasser–Micali bit ciphertext (and every product of two valid bit ciphertexts,
even for equal bits) is a unit in `ZMod K.N` and strictly nonzero, so comparing `Enc_diff = 0`
without decryption always fails. -/
theorem gm_mul_ciphertext_ne_zero (K : GoldwasserMicaliKey) (b₁ b₂ : Bool) {r₁ r₂ : ℕ}
    (hr₁ : r₁.Coprime K.N) (hr₂ : r₂.Coprime K.N) :
    K.encrypt b₁ r₁ * K.encrypt b₂ r₂ ≠ 0 := by
  have : Nontrivial (ZMod K.N) := ZMod.nontrivial_iff.mpr K.one_lt_N.ne'
  exact ((K.isUnit_encrypt b₁ hr₁).mul (K.isUnit_encrypt b₂ hr₂)).ne_zero

/-! ### Repaired Algorithm 1: Subtractive Homomorphic IP Subnet Detection (`main.tex:498-522`) -/

/-- **Exact 32-bit modulus threshold for subtractive IPv4 matching (`main.tex:559, 605`)**:
whenever the plaintext modulus satisfies `2 ^ 32 ≤ M`, the modular difference of two masked
32-bit IPv4 addresses vanishes in `ZMod M` if and only if they lie in the same subnet. -/
theorem ipv4_sub_mod_eq_zero_iff {M : ℕ} (hM : 2 ^ 32 ≤ M) (ip net mask : IPv4Addr) :
    ((networkPart ip mask).toNat : ZMod M) - ((networkPart net mask).toNat : ZMod M) = 0 ↔
      inSubnet ip net mask := by
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have : NeZero M := ⟨hMpos.ne'⟩
  constructor
  · intro h0
    have hcast : ((networkPart ip mask).toNat : ZMod M) =
        ((networkPart net mask).toNat : ZMod M) :=
      sub_eq_zero.mp h0
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (BitVec.isLt _) hM),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (BitVec.isLt _) hM)] at hval
    exact BitVec.eq_of_toNat_eq hval
  · intro hin
    rw [inSubnet] at hin
    rw [hin, sub_self]

/-- **Sharpness of the 32-bit modulus threshold**: for any modulus `1 ≤ M < 2 ^ 32`, there exist
distinct IPv4 addresses that collide modulo `M` under `/32` matching (false positive). -/
theorem ipv4_sub_mod_false_positive_of_lt {M : ℕ} (hM_pos : 1 ≤ M) (hM_lt : M < 2 ^ 32) :
    ∃ ip net : IPv4Addr,
      ¬ inSubnet ip net (cidrMask 32) ∧
        ((networkPart ip (cidrMask 32)).toNat : ZMod M) -
          ((networkPart net (cidrMask 32)).toNat : ZMod M) = 0 := by
  let ip : IPv4Addr := BitVec.ofNat 32 M
  let net : IPv4Addr := 0#32
  have hmask : cidrMask 32 = BitVec.allOnes 32 := by decide
  have hip_net : networkPart ip (cidrMask 32) = ip := by
    rw [networkPart, hmask, BitVec.and_allOnes]
  have hnet_net : networkPart net (cidrMask 32) = net := by
    rw [networkPart, hmask, BitVec.and_allOnes]
  have hip_toNat : ip.toNat = M := by
    simp only [ip, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hM_lt
  refine ⟨ip, net, ?_, ?_⟩
  · intro hin
    rw [inSubnet, hip_net, hnet_net] at hin
    have htoNat := congrArg BitVec.toNat hin
    rw [hip_toNat] at htoNat
    simp only [net, BitVec.toNat_ofNat, Nat.zero_mod] at htoNat
    omega
  · rw [hip_net, hnet_net, hip_toNat]
    simp [net]

/-- Concrete false-positive collision for the BFV example plaintext modulus `t = 65537`
(`main.tex:208`): `0.1.0.1` (`65537`) collides with `0.0.0.0` under `/32` matching mod `65537`. -/
theorem bfv_small_modulus_65537_false_positive :
    let ip := ipv4OfOctets 0 1 0 1
    let net := ipv4OfOctets 0 0 0 0
    let mask := cidrMask 32
    ¬ inSubnet ip net mask ∧
      ((networkPart ip mask).toNat : ZMod 65537) -
        ((networkPart net mask).toNat : ZMod 65537) = 0 := by
  decide

/-! #### Repaired Algorithm 1 on BFV (Including OpenFHE 16,384-Slot SIMD Batching) -/

/-- **Repaired Algorithm 1 under BFV (`main.tex:498-522, 549-560`)**:
encrypting masked IPv4 addresses and masked blacklist subnets into the `n` slots of a BFV
plaintext vector (with `t ∣ q`, `2 ^ 32 ≤ t`, and combined noise `2 * t * |e₁_i - e₂_i| < q`),
homomorphic ciphertext subtraction followed by decryption yields `0` in slot `i` if and only if
`ips i` belongs to the subnet `(nets i, masks i)`. -/
theorem bfv_alg1_subnet_match_iff (P : BFVParams) (hdvd : P.t ∣ P.q) (ht32 : 2 ^ 32 ≤ P.t)
    (s a₁ a₂ : CyclotomicRing P.q P.n) (e₁ e₂ : Fin P.n → ℤ)
    (herr : ∀ i, 2 * (P.t : ℤ) * |e₁ i - e₂ i| < (P.q : ℤ))
    (ips nets masks : Fin P.n → IPv4Addr) (i : Fin P.n) :
    let m₁ : Fin P.n → ZMod P.t := fun j ↦ ((networkPart (ips j) (masks j)).toNat : ZMod P.t)
    let m₂ : Fin P.n → ZMod P.t := fun j ↦ ((networkPart (nets j) (masks j)).toNat : ZMod P.t)
    bfvDecrypt P s (bfvSub (bfvEncrypt P s a₁ e₁ m₁) (bfvEncrypt P s a₂ e₂ m₂)) i = 0 ↔
      inSubnet (ips i) (nets i) (masks i) := by
  dsimp only
  rw [bfvDecrypt_sub_of_dvd P hdvd s a₁ a₂ e₁ e₂ _ _ herr, Pi.sub_apply]
  exact ipv4_sub_mod_eq_zero_iff ht32 (ips i) (nets i) (masks i)

/-- Instantiation of repaired Algorithm 1 on the concrete OpenFHE parameters
(`RDim = 16384`, `PtMod = 35184372744193`, `main.tex:554, 559`), checking up to 16,384
IPv4/subnet pairs simultaneously. -/
theorem openFHE_bfv_alg1_subnet_match_iff
    (s a₁ a₂ : CyclotomicRing openFHEBFVParams.q openFHEBFVParams.n)
    (e₁ e₂ : Fin openFHEBFVParams.n → ℤ)
    (herr : ∀ i, 2 * (openFHEBFVParams.t : ℤ) * |e₁ i - e₂ i| < (openFHEBFVParams.q : ℤ))
    (ips nets masks : Fin openFHEBFVParams.n → IPv4Addr) (i : Fin openFHEBFVParams.n) :
    let m₁ : Fin openFHEBFVParams.n → ZMod openFHEBFVParams.t :=
      fun j ↦ ((networkPart (ips j) (masks j)).toNat : ZMod openFHEBFVParams.t)
    let m₂ : Fin openFHEBFVParams.n → ZMod openFHEBFVParams.t :=
      fun j ↦ ((networkPart (nets j) (masks j)).toNat : ZMod openFHEBFVParams.t)
    bfvDecrypt openFHEBFVParams s
      (bfvSub (bfvEncrypt openFHEBFVParams s a₁ e₁ m₁)
        (bfvEncrypt openFHEBFVParams s a₂ e₂ m₂)) i = 0 ↔
      inSubnet (ips i) (nets i) (masks i) :=
  bfv_alg1_subnet_match_iff openFHEBFVParams openFHEBFVParams_valid.1
    openFHEBFVParams_valid.2.le s a₁ a₂ e₁ e₂ herr ips nets masks i

/-! #### Repaired Algorithm 1 on Paillier, Damgård–Jurik, Benaloh, and Okamoto–Uchiyama -/

/-- **Repaired Algorithm 1 under General-Base Paillier (`main.tex:246-295, 498-522`)**:
for any `PaillierGeneralKey` with `2 ^ 32 ≤ K.N`, decrypting the homomorphic quotient
`Enc(IP ∧ mask) * Enc(Network ∧ mask)⁻¹` returns `0` iff `inSubnet ip net mask`. -/
theorem paillierGen_alg1_subnet_match_iff (K : PaillierGeneralKey) (hN32 : 2 ^ 32 ≤ K.N)
    (ip net mask : IPv4Addr) {r₁ r₂ : ℕ} (hr₁ : r₁.Coprime K.N) (hr₂ : r₂.Coprime K.N) :
    K.decrypt (K.encrypt (networkPart ip mask).toNat r₁ *
      (K.encrypt (networkPart net mask).toNat r₂)⁻¹) = 0 ↔
      inSubnet ip net mask := by
  rw [K.decrypt_div _ _ hr₁ hr₂]
  exact ipv4_sub_mod_eq_zero_iff hN32 ip net mask

/-- **Repaired Algorithm 1 under `CslibFrontier.Paillier` (`main.tex:246-256, 498-522`)**:
directly using `Cslib.Crypto.Paillier` key generation, encryption, subtraction, and decryption,
whenever `2 ^ 32 ≤ N`, decrypting `paillierSubCiphertexts pk ct_ip ct_net` returns `encNat 0`
iff `inSubnet ip net mask`. -/
theorem paillierCslib_alg1_subnet_match_iff {gen : ℕ → Cslib.ProbComp BalancedModulus.Desc}
    {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (Cslib.ProbComp.eval (Paillier.keyGen gen n)).support)
    (hN32 : 2 ^ 32 ≤ Turing.MultiTapeTM.ofBits keys.1)
    (ip net mask : IPv4Addr) {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (Cslib.ProbComp.eval
      (Paillier.encrypt n keys.1 (networkPart ip mask).toNat)).support)
    (hct₂ : ct₂ ∈ (Cslib.ProbComp.eval
      (Paillier.encrypt n keys.1 (networkPart net mask).toNat)).support) :
    Paillier.decrypt keys.2 (paillierSubCiphertexts keys.1 ct₁ ct₂) =
      Turing.MultiTapeTM.encNat 0 ↔ inSubnet ip net mask := by
  rw [paillier_decrypt_subCiphertexts hkeys hct₁ hct₂,
    Turing.MultiTapeTM.encNat.injective.eq_iff, zmodSubVal_eq_zero_iff]
  exact ipv4_sub_mod_eq_zero_iff hN32 ip net mask

/-- **Repaired Algorithm 1 under Damgård–Jurik (`main.tex:444-494, 498-522`)**:
for any `DamgardJurikKey` (`s ≥ 1`) with `2 ^ 32 ≤ K.n ^ K.s`, decrypting the modular quotient
`Enc(IP ∧ mask) * Enc(Network ∧ mask)⁻¹` returns `0` iff `inSubnet ip net mask`. -/
theorem damgardJurik_alg1_subnet_match_iff (K : DamgardJurikKey) (h32 : 2 ^ 32 ≤ K.n ^ K.s)
    (ip net mask : IPv4Addr) {r₁ r₂ : ℕ} (hr₁ : r₁.Coprime K.n) (hr₂ : r₂.Coprime K.n) :
    K.decrypt (K.encrypt (networkPart ip mask).toNat r₁ *
      (K.encrypt (networkPart net mask).toNat r₂)⁻¹) = 0 ↔
      inSubnet ip net mask := by
  rw [K.decrypt_div _ _ hr₁ hr₂]
  exact ipv4_sub_mod_eq_zero_iff h32 ip net mask

/-- **Repaired Algorithm 1 under Benaloh (`main.tex:301-353, 498-522`)**:
for any `BenalohKey` with `2 ^ 32 ≤ K.r`, decrypting `Enc(IP ∧ mask) * Enc(Network ∧ mask)⁻¹`
returns `some 0` iff `inSubnet ip net mask`. -/
theorem benaloh_alg1_subnet_match_iff (K : BenalohKey) (h32 : 2 ^ 32 ≤ K.r)
    (ip net mask : IPv4Addr) {u₁ u₂ : ℕ} (hu₁ : u₁.Coprime K.n) (hu₂ : u₂.Coprime K.n) :
    K.decrypt (K.encrypt (networkPart ip mask).toNat u₁ *
      (K.encrypt (networkPart net mask).toNat u₂)⁻¹) = some 0 ↔
      inSubnet ip net mask := by
  have : NeZero K.r := ⟨(lt_of_lt_of_le (by norm_num) h32).ne'⟩
  rw [K.decrypt_div _ _ hu₁ hu₂, Option.some.injEq, ZMod.val_eq_zero]
  exact ipv4_sub_mod_eq_zero_iff h32 ip net mask

/-- **Repaired Algorithm 1 under Okamoto–Uchiyama (`main.tex:354-374, 498-522`)**:
for any `OkamotoUchiyamaKey` with `2 ^ 32 ≤ K.p`, decrypting
`Enc(IP ∧ mask) * Enc(Network ∧ mask)⁻¹` returns `0` iff `inSubnet ip net mask`. -/
theorem ou_alg1_subnet_match_iff (K : OkamotoUchiyamaKey) (h32 : 2 ^ 32 ≤ K.p)
    (ip net mask : IPv4Addr) (r₁ r₂ : ℕ) :
    K.decrypt (K.encrypt (networkPart ip mask).toNat r₁ *
      (K.encrypt (networkPart net mask).toNat r₂)⁻¹) = 0 ↔
      inSubnet ip net mask := by
  rw [K.decrypt_div]
  exact ipv4_sub_mod_eq_zero_iff h32 ip net mask

/-- **Full Blacklist / Whitelist Search via Paillier Subtraction (`main.tex:500, 584`)**:
scanning a list of subnet rules `rules` using repaired Algorithm 1 detects a match iff
`matchesRuleList ip rules`. -/
theorem paillierGen_ruleList_search_iff (K : PaillierGeneralKey) (hN32 : 2 ^ 32 ≤ K.N)
    (ip : IPv4Addr) (rules : List SubnetRule)
    (r_ip r_rule : SubnetRule → ℕ)
    (hr_ip : ∀ r ∈ rules, (r_ip r).Coprime K.N)
    (hr_rule : ∀ r ∈ rules, (r_rule r).Coprime K.N) :
    (∃ r ∈ rules,
      K.decrypt (K.encrypt (networkPart ip r.mask).toNat (r_ip r) *
        (K.encrypt (networkPart r.network r.mask).toNat (r_rule r))⁻¹) = 0) ↔
      matchesRuleList ip rules := by
  constructor
  · rintro ⟨r, hr, hdec⟩
    exact ⟨r, hr, (paillierGen_alg1_subnet_match_iff K hN32 ip r.network r.mask
      (hr_ip r hr) (hr_rule r hr)).mp hdec⟩
  · rintro ⟨r, hr, hin⟩
    exact ⟨r, hr, (paillierGen_alg1_subnet_match_iff K hN32 ip r.network r.mask
      (hr_ip r hr) (hr_rule r hr)).mpr hin⟩

/-! ### Repaired Algorithm 2: Goldwasser–Micali XOR IP Subnet Detection (`main.tex:524-547`) -/

/-- Canonical 32-bit LSB-first boolean list encoding of an `IPv4Addr`. -/
def ipv4ToBits (ip : IPv4Addr) : List Bool :=
  (List.range 32).map (fun i ↦ ip.getLsbD i)

/-- `ipv4ToBits` always has length `32`. -/
theorem length_ipv4ToBits (ip : IPv4Addr) : (ipv4ToBits ip).length = 32 := by
  simp [ipv4ToBits]

/-- Componentwise XOR of two `ipv4ToBits` encodings is all-`false` iff the two IPv4 addresses are
equal. -/
theorem zipWith_xor_ipv4ToBits_eq_replicate_false_iff (x y : IPv4Addr) :
    List.zipWith xor (ipv4ToBits x) (ipv4ToBits y) = List.replicate 32 false ↔ x = y := by
  constructor
  · intro h
    ext i hi
    have hget := congrArg (fun l ↦ l[i]?) h
    simp only [ipv4ToBits, List.getElem?_zipWith, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, List.getElem?_replicate, hi, ↓reduceIte, Option.some.injEq] at hget
    have hxor : (x.getLsbD i ^^ y.getLsbD i) = false := hget
    have heq : x.getLsbD i = y.getLsbD i := by
      cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all
    simpa only [BitVec.getLsbD_eq_getElem hi] using heq
  · rintro rfl
    apply List.ext_getElem
    · simp [ipv4ToBits]
    · intro i h1 h2
      simp only [ipv4ToBits, List.getElem_zipWith, List.getElem_map, List.getElem_range,
        List.getElem_replicate, Bool.xor_self]

/-- **Repaired Algorithm 2 under Goldwasser–Micali (`main.tex:524-547`)**:
encrypting the 32 bits of `IP ∧ mask` and `Network ∧ mask` with `K : GoldwasserMicaliKey`,
multiplying ciphertexts bit-by-bit modulo `K.N`, and decrypting via `K.decrypt` yields
all-`false` (`List.replicate 32 false`) if and only if `inSubnet ip net mask`. -/
theorem gm_alg2_subnet_match_iff (K : GoldwasserMicaliKey) (ip net mask : IPv4Addr)
    (r₁ r₂ : ℕ → ℕ) (hr₁ : ∀ i < 32, (r₁ i).Coprime K.N)
    (hr₂ : ∀ i < 32, (r₂ i).Coprime K.N) :
    ((List.range 32).map fun i ↦
      K.decrypt (K.encrypt ((networkPart ip mask).getLsbD i) (r₁ i) *
        K.encrypt ((networkPart net mask).getLsbD i) (r₂ i)))
      = List.replicate 32 false ↔ inSubnet ip net mask := by
  have hmap_eq :
      ((List.range 32).map fun i ↦
        K.decrypt (K.encrypt ((networkPart ip mask).getLsbD i) (r₁ i) *
          K.encrypt ((networkPart net mask).getLsbD i) (r₂ i)))
        = List.zipWith xor (ipv4ToBits (networkPart ip mask))
            (ipv4ToBits (networkPart net mask)) := by
    apply List.ext_getElem
    · simp [ipv4ToBits]
    · intro i h1 h2
      have hi : i < 32 := by simpa using h1
      simp only [List.getElem_map, List.getElem_range, ipv4ToBits, List.getElem_zipWith]
      exact K.decrypt_mul _ _ (hr₁ i hi) (hr₂ i hi)
  rw [hmap_eq, zipWith_xor_ipv4ToBits_eq_replicate_false_iff]
  rfl

/-- **Full Blacklist / Whitelist Search via Goldwasser–Micali XOR (`main.tex:524-547`)**:
scanning a list of subnet rules `rules` using repaired Algorithm 2 detects a match iff
`matchesRuleList ip rules`. -/
theorem gm_ruleList_search_iff (K : GoldwasserMicaliKey) (ip : IPv4Addr) (rules : List SubnetRule)
    (r_ip r_rule : SubnetRule → ℕ → ℕ)
    (hr_ip : ∀ r ∈ rules, ∀ i < 32, (r_ip r i).Coprime K.N)
    (hr_rule : ∀ r ∈ rules, ∀ i < 32, (r_rule r i).Coprime K.N) :
    (∃ r ∈ rules,
      ((List.range 32).map fun i ↦
        K.decrypt (K.encrypt ((networkPart ip r.mask).getLsbD i) (r_ip r i) *
          K.encrypt ((networkPart r.network r.mask).getLsbD i) (r_rule r i))) =
        List.replicate 32 false) ↔
      matchesRuleList ip rules := by
  constructor
  · rintro ⟨r, hr, hdec⟩
    exact ⟨r, hr, (gm_alg2_subnet_match_iff K ip r.network r.mask (r_ip r) (r_rule r)
      (hr_ip r hr) (hr_rule r hr)).mp hdec⟩
  · rintro ⟨r, hr, hin⟩
    exact ⟨r, hr, (gm_alg2_subnet_match_iff K ip r.network r.mask (r_ip r) (r_rule r)
      (hr_ip r hr) (hr_rule r hr)).mpr hin⟩

/-! ### Joint Non-Degenerate End-to-End Protocol Witnesses -/

/-- Joint non-degenerate end-to-end witness demonstrating matching (`192.168.0.10 ∈ 192.168.0.0/24`)
and non-matching (`10.0.0.1 ∉ 192.168.0.0/24`) queries across repaired Algorithm 1 (OpenFHE BFV,
Paillier, Damgård–Jurik `s = 2`) and repaired Algorithm 2 (Goldwasser–Micali). -/
theorem end_to_end_subnet_search_witness :
    let ipMatch := ipv4OfOctets 192 168 0 10
    let ipMiss := ipv4OfOctets 10 0 0 1
    let net := ipv4OfOctets 192 168 0 0
    let mask := cidrMask 24
    let mMatch : Fin openFHEBFVParams.n → ZMod openFHEBFVParams.t :=
      fun _ ↦ ((networkPart ipMatch mask).toNat : ZMod openFHEBFVParams.t)
    let mMiss : Fin openFHEBFVParams.n → ZMod openFHEBFVParams.t :=
      fun _ ↦ ((networkPart ipMiss mask).toNat : ZMod openFHEBFVParams.t)
    let mNet : Fin openFHEBFVParams.n → ZMod openFHEBFVParams.t :=
      fun _ ↦ ((networkPart net mask).toNat : ZMod openFHEBFVParams.t)
    (bfvDecrypt openFHEBFVParams 1
      (bfvSub (bfvEncrypt openFHEBFVParams 1 1 (fun _ ↦ 1) mMatch)
        (bfvEncrypt openFHEBFVParams 1 1 (fun _ ↦ 0) mNet)) ⟨0, openFHEBFVParams.hn⟩ = 0) ∧
    (bfvDecrypt openFHEBFVParams 1
      (bfvSub (bfvEncrypt openFHEBFVParams 1 1 (fun _ ↦ 1) mMiss)
        (bfvEncrypt openFHEBFVParams 1 1 (fun _ ↦ 0) mNet)) ⟨0, openFHEBFVParams.hn⟩ ≠ 0) ∧
    (paillierIPv4Key.decrypt (paillierIPv4Key.encrypt (networkPart ipMatch mask).toNat 1 *
      (paillierIPv4Key.encrypt (networkPart net mask).toNat 1)⁻¹) = 0) ∧
    (paillierIPv4Key.decrypt (paillierIPv4Key.encrypt (networkPart ipMiss mask).toNat 1 *
      (paillierIPv4Key.encrypt (networkPart net mask).toNat 1)⁻¹) ≠ 0) ∧
    (damgardJurikIPv4Key.decrypt (damgardJurikIPv4Key.encrypt (networkPart ipMatch mask).toNat 1 *
      (damgardJurikIPv4Key.encrypt (networkPart net mask).toNat 1)⁻¹) = 0) ∧
    (damgardJurikIPv4Key.decrypt (damgardJurikIPv4Key.encrypt (networkPart ipMiss mask).toNat 1 *
      (damgardJurikIPv4Key.encrypt (networkPart net mask).toNat 1)⁻¹) ≠ 0) ∧
    (((List.range 32).map fun i ↦
      gmWitnessKey.decrypt
        (gmWitnessKey.encrypt ((networkPart ipMatch mask).getLsbD i) 1 *
          gmWitnessKey.encrypt ((networkPart net mask).getLsbD i) 1)) =
      List.replicate 32 false) ∧
    (((List.range 32).map fun i ↦
      gmWitnessKey.decrypt
        (gmWitnessKey.encrypt ((networkPart ipMiss mask).getLsbD i) 1 *
          gmWitnessKey.encrypt ((networkPart net mask).getLsbD i) 1)) ≠
      List.replicate 32 false) := by
  dsimp only
  have herr : ∀ i : Fin openFHEBFVParams.n,
      2 * (openFHEBFVParams.t : ℤ) * |(1 : ℤ) - 0| < (openFHEBFVParams.q : ℤ) := by
    intro _
    rw [openFHEBFVParams_spec.2.1, openFHEBFVParams_spec.2.2]
    norm_num
  have h1 : Nat.Coprime 1 paillierIPv4Key.N := Nat.coprime_one_left _
  have h2 : Nat.Coprime 1 damgardJurikIPv4Key.n := Nat.coprime_one_left _
  have h3 : ∀ i < 32, Nat.Coprime 1 gmWitnessKey.N := fun _ _ ↦ Nat.coprime_one_left _
  have hmatch : inSubnet (ipv4OfOctets 192 168 0 10) (ipv4OfOctets 192 168 0 0) (cidrMask 24) :=
    by decide
  have hmiss : ¬ inSubnet (ipv4OfOctets 10 0 0 1) (ipv4OfOctets 192 168 0 0) (cidrMask 24) :=
    by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (openFHE_bfv_alg1_subnet_match_iff 1 1 1 (fun _ ↦ 1) (fun _ ↦ 0) herr
      (fun _ ↦ ipv4OfOctets 192 168 0 10) (fun _ ↦ ipv4OfOctets 192 168 0 0)
      (fun _ ↦ cidrMask 24) ⟨0, openFHEBFVParams.hn⟩).mpr hmatch
  · intro h
    exact hmiss ((openFHE_bfv_alg1_subnet_match_iff 1 1 1 (fun _ ↦ 1) (fun _ ↦ 0) herr
      (fun _ ↦ ipv4OfOctets 10 0 0 1) (fun _ ↦ ipv4OfOctets 192 168 0 0)
      (fun _ ↦ cidrMask 24) ⟨0, openFHEBFVParams.hn⟩).mp h)
  · exact (paillierGen_alg1_subnet_match_iff paillierIPv4Key paillierIPv4Key_N_gt_two_pow_32.le
      _ _ _ h1 h1).mpr hmatch
  · intro h
    exact hmiss ((paillierGen_alg1_subnet_match_iff paillierIPv4Key
      paillierIPv4Key_N_gt_two_pow_32.le _ _ _ h1 h1).mp h)
  · exact (damgardJurik_alg1_subnet_match_iff damgardJurikIPv4Key
      damgardJurikIPv4Key_plaintext_gt_two_pow_32.le _ _ _ h2 h2).mpr hmatch
  · intro h
    exact hmiss ((damgardJurik_alg1_subnet_match_iff damgardJurikIPv4Key
      damgardJurikIPv4Key_plaintext_gt_two_pow_32.le _ _ _ h2 h2).mp h)
  · exact (gm_alg2_subnet_match_iff gmWitnessKey _ _ _ (fun _ ↦ 1) (fun _ ↦ 1) h3 h3).mpr hmatch
  · intro h
    exact hmiss
      ((gm_alg2_subnet_match_iff gmWitnessKey _ _ _ (fun _ ↦ 1) (fun _ ↦ 1) h3 h3).mp h)

end Papers.arxiv_2502_16272
