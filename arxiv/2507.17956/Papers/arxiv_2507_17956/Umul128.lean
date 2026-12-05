module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Russell O'Connor, Andrew Poelstra, "Formal
   Verification of the Safegcd Implementation", arXiv:2507.17956,
   https://arxiv.org/abs/2507.17956. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Heap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Verification of `secp256k1_umul128`

This module formalizes the 64×64→128-bit unsigned multiplication subroutine `secp256k1_umul128`
from Sections 5 and 6 and Appendix A (Figures 4, 5, 6, and 12) of *Formal Verification of the
Safegcd Implementation* (`arXiv:2507.17956`).

## Main definitions

* `umul128`: faithful 64-bit word-level translation of Figure 6 (`ll`, `lh`, `hl`, `hh`, `mid34`,
  high 64-bit output, and low 64-bit return value).
* `umul128Mem`: memory-effecting wrapper storing the high 64 bits through pointer `hiPtr` into a
  RAM heap `ℕ → ℕ`.

## Main results

* `umul128_lo_toNat`, `umul128_hi_toNat`, `umul128_full_toNat`: exact low/high 64-bit product
  decomposition with zero intermediate 64-bit overflow.
* `umul128_spec_int`: exact `ℤ` specification matching `secp256k1_umul128_spec` (Figure 5) and
  `body_secp256k1_umul128` (Appendix A, Figure 12).
* `umul128_sep_spec`: separation-logic heap specification with arbitrary disjoint frame `F` via
  `Cslib.WordRAM.HeapAssertion` (Section 5, Figure 5).
-/

public section

namespace Papers.arxiv_2507_17956

/-- Low 32-bit mask `0xffffffff` as a 64-bit word. -/
private def mask32 : BitVec 64 := BitVec.ofNat 64 (2 ^ 32 - 1)

/-- Faithful `BitVec 64` model of `secp256k1_umul128` (Figure 6), returning `(lo, hi)`. -/
def umul128 (a b : BitVec 64) : BitVec 64 × BitVec 64 :=
  let aLo : BitVec 64 := a &&& mask32
  let bLo : BitVec 64 := b &&& mask32
  let aHi : BitVec 64 := a >>> 32
  let bHi : BitVec 64 := b >>> 32
  let ll : BitVec 64 := aLo * bLo
  let lh : BitVec 64 := aLo * bHi
  let hl : BitVec 64 := aHi * bLo
  let hh : BitVec 64 := aHi * bHi
  let mid34 : BitVec 64 := (ll >>> 32) + (lh &&& mask32) + (hl &&& mask32)
  let hi : BitVec 64 := hh + (lh >>> 32) + (hl >>> 32) + (mid34 >>> 32)
  let lo : BitVec 64 := (mid34 <<< 32) + (ll &&& mask32)
  (lo, hi)

/-- Memory-effecting model of `secp256k1_umul128(a, b, hiPtr)` storing `*hiPtr = hi` and returning
the low 64 bits (Figures 4 and 5). -/
def umul128Mem (a b : BitVec 64) (hiPtr : ℕ) (mem : ℕ → ℕ) : BitVec 64 × (ℕ → ℕ) :=
  let (lo, hi) := umul128 a b
  (lo, Function.update mem hiPtr hi.toNat)

private theorem toNat_and_mask32 (x : BitVec 64) :
    (x &&& mask32).toNat = x.toNat % 2 ^ 32 := by
  have h : mask32 = BitVec.ofNat 64 (2 ^ 32 - 1) := rfl
  rw [h, BitVec.toNat_and, BitVec.toNat_ofNat]
  have hmod : (2 ^ 32 - 1) % 2 ^ 64 = 2 ^ 32 - 1 := by norm_num
  rw [hmod, Nat.and_two_pow_sub_one_eq_mod]

private theorem toNat_ushiftRight32 (x : BitVec 64) :
    (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem toNat_shiftLeft32 (x : BitVec 64) :
    (x <<< 32).toNat = (x.toNat * 2 ^ 32) % 2 ^ 64 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

private theorem mul_limb_lt_pow64 {x y : ℕ} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    x * y < 2 ^ 64 := by
  have h1 : x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt hx) (Nat.le_sub_one_of_lt hy)
  omega

/-- Combined low/high 64-bit correctness theorem for `secp256k1_umul128` on natural values
(Figure 6, Appendix A Figure 12). -/
theorem umul128_spec_nat (a b : BitVec 64) :
    (umul128 a b).1.toNat = (a.toNat * b.toNat) % 2 ^ 64 ∧
    (umul128 a b).2.toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  set a0 : ℕ := a.toNat % 2 ^ 32
  set a1 : ℕ := a.toNat / 2 ^ 32
  set b0 : ℕ := b.toNat % 2 ^ 32
  set b1 : ℕ := b.toNat / 2 ^ 32
  have ha0 : a0 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
  have hb0 : b0 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
  have ha1 : a1 < 2 ^ 32 := by
    have ha := a.isLt; omega
  have hb1 : b1 < 2 ^ 32 := by
    have hb := b.isLt; omega
  have ha_eq : a.toNat = a0 + 2 ^ 32 * a1 := by omega
  have hb_eq : b.toNat = b0 + 2 ^ 32 * b1 := by omega
  have hll_lt : a0 * b0 < 2 ^ 64 := mul_limb_lt_pow64 ha0 hb0
  have hlh_lt : a0 * b1 < 2 ^ 64 := mul_limb_lt_pow64 ha0 hb1
  have hhl_lt : a1 * b0 < 2 ^ 64 := mul_limb_lt_pow64 ha1 hb0
  have hhh_lt : a1 * b1 < 2 ^ 64 := mul_limb_lt_pow64 ha1 hb1
  have hll : ((a &&& mask32) * (b &&& mask32)).toNat = a0 * b0 := by
    rw [BitVec.toNat_mul, toNat_and_mask32, toNat_and_mask32, Nat.mod_eq_of_lt hll_lt]
  have hlh : ((a &&& mask32) * (b >>> 32)).toNat = a0 * b1 := by
    rw [BitVec.toNat_mul, toNat_and_mask32, toNat_ushiftRight32, Nat.mod_eq_of_lt hlh_lt]
  have hhl : ((a >>> 32) * (b &&& mask32)).toNat = a1 * b0 := by
    rw [BitVec.toNat_mul, toNat_ushiftRight32, toNat_and_mask32, Nat.mod_eq_of_lt hhl_lt]
  have hhh : ((a >>> 32) * (b >>> 32)).toNat = a1 * b1 := by
    rw [BitVec.toNat_mul, toNat_ushiftRight32, toNat_ushiftRight32, Nat.mod_eq_of_lt hhh_lt]
  set M : ℕ := a0 * b0 / 2 ^ 32 + a0 * b1 % 2 ^ 32 + a1 * b0 % 2 ^ 32
  have hM_lt : M < 2 ^ 34 := by
    have h1 : a0 * b0 / 2 ^ 32 < 2 ^ 32 := by omega
    have h2 : a0 * b1 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
    have h3 : a1 * b0 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
    omega
  have hmid34 :
      ((((a &&& mask32) * (b &&& mask32)) >>> 32) +
        (((a &&& mask32) * (b >>> 32)) &&& mask32) +
        (((a >>> 32) * (b &&& mask32)) &&& mask32)).toNat = M := by
    rw [BitVec.toNat_add, BitVec.toNat_add, toNat_ushiftRight32, toNat_and_mask32,
      toNat_and_mask32, hll, hlh, hhl]
    have h1 : a0 * b0 / 2 ^ 32 + a0 * b1 % 2 ^ 32 < 2 ^ 64 := by omega
    have h2 : M < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  set H : ℕ := a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 + M / 2 ^ 32
  set L : ℕ := (M % 2 ^ 32) * 2 ^ 32 + a0 * b0 % 2 ^ 32
  have hL_lt : L < 2 ^ 64 := by
    have h1 : M % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
    have h2 : a0 * b0 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
    omega
  have hprod : a.toNat * b.toNat = L + 2 ^ 64 * H := by
    have hll_d : a0 * b0 = a0 * b0 % 2 ^ 32 + 2 ^ 32 * (a0 * b0 / 2 ^ 32) := by omega
    have hlh_d : a0 * b1 = a0 * b1 % 2 ^ 32 + 2 ^ 32 * (a0 * b1 / 2 ^ 32) := by omega
    have hhl_d : a1 * b0 = a1 * b0 % 2 ^ 32 + 2 ^ 32 * (a1 * b0 / 2 ^ 32) := by omega
    have hM_d : M = M % 2 ^ 32 + 2 ^ 32 * (M / 2 ^ 32) := by omega
    have hbase : a.toNat * b.toNat =
        a0 * b0 + 2 ^ 32 * (a0 * b1 + a1 * b0) + 2 ^ 64 * (a1 * b1) := by
      rw [ha_eq, hb_eq]; ring
    dsimp only [L, H, M] at hM_d ⊢
    linarith
  have hH_lt : H < 2 ^ 64 := by
    have ha := a.isLt
    have hb := b.isLt
    have hmax : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
    nlinarith
  have hlo_eq : (umul128 a b).1.toNat = L := by
    unfold umul128
    dsimp only
    rw [BitVec.toNat_add, toNat_shiftLeft32, toNat_and_mask32, hmid34, hll]
    have hsh : (M * 2 ^ 32) % 2 ^ 64 = (M % 2 ^ 32) * 2 ^ 32 := by
      have hMd : M = M % 2 ^ 32 + 2 ^ 32 * (M / 2 ^ 32) := by omega
      have hmul : M * 2 ^ 32 = (M % 2 ^ 32) * 2 ^ 32 + 2 ^ 64 * (M / 2 ^ 32) := by
        calc M * 2 ^ 32 = (M % 2 ^ 32 + 2 ^ 32 * (M / 2 ^ 32)) * 2 ^ 32 := by rw [← hMd]
          _ = (M % 2 ^ 32) * 2 ^ 32 + 2 ^ 64 * (M / 2 ^ 32) := by ring
      rw [hmul, Nat.add_mul_mod_self_left]
      have h1 : M % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
      have h2 : M % 2 ^ 32 * 2 ^ 32 < 2 ^ 64 := by
        calc M % 2 ^ 32 * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
          _ = 2 ^ 64 := by norm_num
      exact Nat.mod_eq_of_lt h2
    rw [hsh, Nat.mod_eq_of_lt hL_lt]
  have hhi_eq : (umul128 a b).2.toNat = H := by
    unfold umul128
    dsimp only
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      toNat_ushiftRight32, toNat_ushiftRight32, toNat_ushiftRight32, hhh, hlh, hhl, hmid34]
    have h1 : a1 * b1 + a0 * b1 / 2 ^ 32 < 2 ^ 64 := by omega
    have h2 : a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt hH_lt]
  rw [hlo_eq, hhi_eq, hprod]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hL_lt]
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hL_lt, zero_add]

/-- Low 64 bits of `umul128 a b` equal `(a.toNat * b.toNat) % 2^64`. -/
theorem umul128_lo_toNat (a b : BitVec 64) :
    (umul128 a b).1.toNat = (a.toNat * b.toNat) % 2 ^ 64 :=
  (umul128_spec_nat a b).1

/-- High 64 bits of `umul128 a b` equal `(a.toNat * b.toNat) / 2^64`. -/
theorem umul128_hi_toNat (a b : BitVec 64) :
    (umul128 a b).2.toNat = (a.toNat * b.toNat) / 2 ^ 64 :=
  (umul128_spec_nat a b).2

/-- Full 128-bit reconstruction identity `lo + 2^64 * hi = a * b`. -/
theorem umul128_full_toNat (a b : BitVec 64) :
    (umul128 a b).1.toNat + 2 ^ 64 * (umul128 a b).2.toNat = a.toNat * b.toNat := by
  rw [umul128_lo_toNat, umul128_hi_toNat]
  omega

/-- Exact `ℤ`-parameterized specification matching Verifiable C `secp256k1_umul128_spec`
(Figure 5) and `body_secp256k1_umul128` (Appendix A, Figure 12). -/
theorem umul128_spec_int {a b : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 64) (hb0 : 0 ≤ b) (hb1 : b < 2 ^ 64) :
    (umul128 (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)).1 = BitVec.ofInt 64 (a * b) ∧
    (umul128 (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)).2 = BitVec.ofInt 64 (a * b / 2 ^ 64) := by
  have haN : (BitVec.ofInt 64 a).toNat = a.toNat := by
    rw [BitVec.toNat_ofInt]
    have hlt : a < ((2 ^ 64 : ℕ) : ℤ) := by exact_mod_cast ha1
    rw [Int.emod_eq_of_lt ha0 hlt]
  have hbN : (BitVec.ofInt 64 b).toNat = b.toNat := by
    rw [BitVec.toNat_ofInt]
    have hlt : b < ((2 ^ 64 : ℕ) : ℤ) := by exact_mod_cast hb1
    rw [Int.emod_eq_of_lt hb0 hlt]
  have hab_nn : 0 ≤ a * b := mul_nonneg ha0 hb0
  have hab_nat : ((a.toNat * b.toNat : ℕ) : ℤ) = a * b := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0]
  obtain ⟨hlo, hhi⟩ := umul128_spec_nat (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)
  rw [haN, hbN] at hlo hhi
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [hlo, BitVec.toNat_ofInt]
    have hmod : (a * b % ((2 ^ 64 : ℕ) : ℤ)).toNat = a.toNat * b.toNat % 2 ^ 64 := by
      rw [← hab_nat]
      norm_cast
    exact hmod.symm
  · apply BitVec.eq_of_toNat_eq
    rw [hhi, BitVec.toNat_ofInt]
    have hdiv_lt : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := by
      have ha' : a.toNat < 2 ^ 64 := by omega
      have hb' : b.toNat < 2 ^ 64 := by omega
      have hmul : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha' hb'
      exact Nat.div_lt_of_lt_mul hmul
    have hdivZ : a * b / (2 ^ 64 : ℤ) = ((a.toNat * b.toNat / 2 ^ 64 : ℕ) : ℤ) := by
      rw [← hab_nat]
      norm_cast
    rw [hdivZ]
    have hltZ : ((a.toNat * b.toNat / 2 ^ 64 : ℕ) : ℤ) < ((2 ^ 64 : ℕ) : ℤ) :=
      Nat.cast_lt.mpr hdiv_lt
    rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) hltZ, Int.toNat_natCast]

/-- Separation-logic Hoare triple specification for `secp256k1_umul128` using
`Cslib.WordRAM.HeapAssertion` (Section 5, Figure 5): writing the high 64 bits to `hiPtr`
preserves any disjoint heap frame `F`. -/
theorem umul128_sep_spec {a b : ℤ} {hiPtr oldVal : ℕ}
    {F : Cslib.WordRAM.HeapAssertion} {mem : ℕ → ℕ}
    (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 64) (hb0 : 0 ≤ b) (hb1 : b < 2 ^ 64)
    (hpre : ((Cslib.WordRAM.HeapAssertion.pointsto hiPtr oldVal).sep F).holds mem) :
    let res := umul128Mem (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) hiPtr mem
    res.1 = BitVec.ofInt 64 (a * b) ∧
    ((Cslib.WordRAM.HeapAssertion.pointsto hiPtr ((a * b / 2 ^ 64).toNat)).sep F).holds res.2 ∧
    Cslib.WordRAM.Modifies {hiPtr} mem res.2 := by
  obtain ⟨hdisj, _, hF⟩ := hpre
  obtain ⟨hlo, hhi⟩ := umul128_spec_int ha0 ha1 hb0 hb1
  have hhi_nat : (umul128 (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)).2.toNat =
      (a * b / 2 ^ 64).toNat := by
    rw [hhi, BitVec.toNat_ofInt]
    have hdiv_nn : 0 ≤ a * b / 2 ^ 64 := Int.ediv_nonneg (mul_nonneg ha0 hb0) (by norm_num)
    have hdiv_lt : a * b / 2 ^ 64 < ((2 ^ 64 : ℕ) : ℤ) := by
      have hmul : a * b < (2 ^ 64 : ℤ) * (2 ^ 64 : ℤ) := by nlinarith
      have hpow : ((2 ^ 64 : ℕ) : ℤ) = (2 ^ 64 : ℤ) := by norm_num
      rw [hpow]
      exact Int.ediv_lt_of_lt_mul (by norm_num) hmul
    rw [Int.emod_eq_of_lt hdiv_nn hdiv_lt]
  have hmod : Cslib.WordRAM.Modifies {hiPtr} mem
      (Function.update mem hiPtr (umul128 (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)).2.toNat) :=
    Cslib.WordRAM.Modifies.update mem hiPtr _
  dsimp only [umul128Mem]
  refine ⟨hlo, ⟨hdisj, ?_, ?_⟩, hmod⟩
  · rw [hhi_nat]
    exact Cslib.WordRAM.HeapAssertion.pointsto_update mem hiPtr _
  · exact Cslib.WordRAM.HeapAssertion.frame hF hdisj.symm hmod

/-- Concrete non-degenerate witness exercising `umul128_sep_spec` with two full 64-bit operands
and a disjoint heap frame. -/
theorem umul128_sep_spec_witness :
    let a : ℤ := 0x123456789abcdef0
    let b : ℤ := 0xfedcba9876543210
    let F := Cslib.WordRAM.HeapAssertion.pointsto 1 42
    let mem : ℕ → ℕ := fun i => if i = 1 then 42 else 0
    let res := umul128Mem (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) 0 mem
    res.1 = BitVec.ofInt 64 (a * b) ∧
    ((Cslib.WordRAM.HeapAssertion.pointsto 0 ((a * b / 2 ^ 64).toNat)).sep F).holds res.2 ∧
    Cslib.WordRAM.Modifies {0} mem res.2 := by
  apply umul128_sep_spec (oldVal := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, rfl, rfl⟩
  simp [Cslib.WordRAM.HeapAssertion.pointsto]

end Papers.arxiv_2507_17956
