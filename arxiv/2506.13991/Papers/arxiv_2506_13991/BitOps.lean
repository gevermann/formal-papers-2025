module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Krapivensky, "glass: ordered set
   data structure for client-side order books", arXiv:2506.13991,
   https://arxiv.org/abs/2506.13991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.OrderedSet.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Bitmask Search, Exact Division of Bit Offsets, and `clz` Common Prefix Length

Formalization of Sections 4.3 (`main.tex:339-363`), 4.6 (`main.tex:681-734`), and 5.1.2
(`main.tex:855-884`) of Viktor Krapivensky, *"glass: ordered set data structure for client-side
order books"* (`arXiv:2506.13991`).

## Main definitions

* `Papers.arxiv_2506_13991.zeroLowerBitsMask`, `Papers.arxiv_2506_13991.zeroHigherBitsMask`:
  bitmasks `(-2 : BitVec W) <<< i` and `((1 : BitVec W) <<< i) - 1` for clearing bits `≤ i` and
  `≥ i` respectively.
* `Papers.arxiv_2506_13991.nextSetBit`, `Papers.arxiv_2506_13991.prevSetBit`: hardware-style
  next/previous set-bit search on a `W`-bit mask.
* `Papers.arxiv_2506_13991.bitOffset`, `Papers.arxiv_2506_13991.chunkShift`,
  `Papers.arxiv_2506_13991.chunkOddPart`, `Papers.arxiv_2506_13991.depthFromOffset`: exact
  division of bit offset `κ = C * (L - 1 - δ)` by `C = 2 ^ ℓ * ω` via shift and multiplication by
  `ω⁻¹` in `ZMod (2 ^ W)`.
* `Papers.arxiv_2506_13991.clz`, `Papers.arxiv_2506_13991.trieHeight`,
  `Papers.arxiv_2506_13991.keyChunk`, `Papers.arxiv_2506_13991.commonPrefixLen`,
  `Papers.arxiv_2506_13991.clzCommonPrefix`: common prefix length in `C`-bit chunks via
  `clz_W (k₁ ⊕ k₂)` (Equation `(1)`, `eq:lambdak1k2`).

## Main results

* `Papers.arxiv_2506_13991.zeroLowerBitsMask_eq_negOne_shift`,
  `Papers.arxiv_2506_13991.nextSetBit_eq_least_gt`,
  `Papers.arxiv_2506_13991.prevSetBit_eq_predecessor`,
  `Papers.arxiv_2506_13991.modWidthShift_fails_at_top_bit`: correctness of mask-based next/prev
  set-bit search and failure of modulo-`W` shift-right-then-left at bit `W - 1`.
* `Papers.arxiv_2506_13991.chunk_decomp_unique`,
  `Papers.arxiv_2506_13991.depthFromOffset_eq`: uniqueness of `C = 2 ^ ℓ * ω` and exact depth
  recovery from `κ` via `ω⁻¹ ∈ ZMod (2 ^ W)`.
* `Papers.arxiv_2506_13991.clzCommonPrefix_eq_commonPrefixLen`: proof of Equation `(1)`
  (`main.tex:859`) for all `1 ≤ K ≤ W`, `C ≥ 1`, and `K`-bit keys `k₁, k₂`.
* `Papers.arxiv_2506_13991.div3_mul_shift`, `Papers.arxiv_2506_13991.div5_mul_shift`,
  `Papers.arxiv_2506_13991.div6_mul_shift`: single-multiply, single-shift division identities for
  non-power-of-two chunk widths `C ∈ {3, 5, 6}` (`main.tex:879-880`).
-/

public section

namespace Papers.arxiv_2506_13991

open Cslib.DataStructure.OrderedSet

section BitMaskSearch

/-- Mask `(-2 : BitVec W) <<< i` that zeros bits `0, ..., i` and keeps bits `i + 1, ..., W - 1`
(`main.tex:355-358`). -/
def zeroLowerBitsMask (W : ℕ) (i : ℕ) : BitVec W :=
  (-2 : BitVec W) <<< i

/-- Mask `((1 : BitVec W) <<< i) - 1` that zeros bits `i, ..., W - 1` and keeps bits `0, ..., i - 1`
(`main.tex:362`). -/
def zeroHigherBitsMask (W : ℕ) (i : ℕ) : BitVec W :=
  ((1 : BitVec W) <<< i) - 1

/-- The two-shift form `((-1) <<< i) <<< 1` equals the single-shift mask `(-2) <<< i`
(`main.tex:355-357`). -/
theorem zeroLowerBitsMask_eq_negOne_shift (W i : ℕ) :
    (((-1 : BitVec W) <<< i) <<< 1) = zeroLowerBitsMask W i := by
  unfold zeroLowerBitsMask
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_neg]
  have h1val : (1 : BitVec W).toNat = 1 % 2 ^ W := rfl
  have h2val : (2 : BitVec W).toNat = 2 % 2 ^ W := rfl
  rw [h1val, h2val]
  cases W with
  | zero => simp
  | succ W =>
    cases W with
    | zero =>
      simp [Nat.shiftLeft_eq]
    | succ W' =>
      have h2 : 2 < 2 ^ (W' + 2) := by
        have : 2 ^ 2 ≤ 2 ^ (W' + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ (W' + 2)), Nat.mod_eq_of_lt h2]
      rw [Nat.mod_eq_of_lt (by omega : 2 ^ (W' + 2) - 1 < 2 ^ (W' + 2)),
        Nat.mod_eq_of_lt (by omega : 2 ^ (W' + 2) - 2 < 2 ^ (W' + 2))]
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_mul_mod]
      have hmul : (2 ^ (W' + 2) - 1) * 2 ^ i * 2 ^ 1 =
          (2 ^ (W' + 2) - 2) * 2 ^ i + 2 ^ (W' + 2) * 2 ^ i := by
        zify [show 1 ≤ 2 ^ (W' + 2) by omega, show 2 ≤ 2 ^ (W' + 2) by omega]
        ring
      rw [hmul, Nat.add_mul_mod_self_left]

/-- Bit `j < W` of `zeroLowerBitsMask W i` is set iff `i < j`. -/
theorem getLsbD_zeroLowerBitsMask {W i j : ℕ} (hj : j < W) :
    (zeroLowerBitsMask W i).getLsbD j = decide (i < j) := by
  unfold zeroLowerBitsMask
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hji : j < i
  · have hnot : ¬ i < j := by omega
    simp [hj, hji, hnot]
  · by_cases heq : j = i
    · subst heq
      have h0 : (-2 : BitVec W).getLsbD 0 = false := by
        rw [BitVec.getLsbD, BitVec.toNat_neg]
        have h2val : (2 : BitVec W).toNat = 2 % 2 ^ W := rfl
        rw [h2val]
        cases W with
        | zero => omega
        | succ W' =>
          cases W' with
          | zero => decide
          | succ W'' =>
            have hpow : 2 < 2 ^ (W'' + 2) := by
              have : 2 ^ 2 ≤ 2 ^ (W'' + 2) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            rw [Nat.mod_eq_of_lt hpow, Nat.mod_eq_of_lt (by omega)]
            have heven : 2 ∣ (2 ^ (W'' + 2) - 2) := by
              refine ⟨2 ^ (W'' + 1) - 1, ?_⟩
              have hp : 2 ^ (W'' + 2) = 2 * 2 ^ (W'' + 1) := by
                rw [Nat.pow_succ, Nat.mul_comm]
              have hpos : 1 ≤ 2 ^ (W'' + 1) := Nat.one_le_pow _ _ (by decide)
              omega
            rcases heven with ⟨k, hk⟩
            simp [Nat.testBit_zero, hk]
      simp only [hj, Nat.lt_irrefl, decide_false, Nat.sub_self]
      exact h0
    · have hij : i < j := by omega
      have hpos : 1 ≤ j - i := by omega
      have hbit : (-2 : BitVec W).getLsbD (j - i) = true := by
        rw [BitVec.getLsbD, BitVec.toNat_neg]
        have h2val : (2 : BitVec W).toNat = 2 % 2 ^ W := rfl
        rw [h2val]
        have hW2 : 2 ≤ W := by omega
        have hpow : 2 < 2 ^ W := by
          have : 2 ^ 2 ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hW2
          omega
        rw [Nat.mod_eq_of_lt hpow, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hq : 2 ^ W = 2 ^ (j - i) * 2 ^ (W - (j - i)) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        have hge2 : 2 ≤ 2 ^ (j - i) := by
          have : 2 ^ 1 ≤ 2 ^ (j - i) := Nat.pow_le_pow_right (by decide) hpos
          omega
        have hWsub : 2 ≤ 2 ^ (W - (j - i)) := by
          have : 2 ^ 1 ≤ 2 ^ (W - (j - i)) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hdiv : (2 ^ W - 2) / 2 ^ (j - i) = 2 ^ (W - (j - i)) - 1 := by
          have h1 : 2 ^ W - 2 = 2 ^ (j - i) * (2 ^ (W - (j - i)) - 1) + (2 ^ (j - i) - 2) := by
            zify [show 2 ≤ 2 ^ W by omega, show 1 ≤ 2 ^ (W - (j - i)) by omega, hge2]
            have hqz : (2 ^ W : ℤ) = (2 ^ (j - i) : ℤ) * (2 ^ (W - (j - i)) : ℤ) := by
              exact_mod_cast hq
            linarith
          rw [h1, Nat.mul_add_div (by positivity)]
          have hrem : (2 ^ (j - i) - 2) / 2 ^ (j - i) = 0 := Nat.div_eq_of_lt (by omega)
          omega
        rw [hdiv]
        have heven : 2 ∣ 2 ^ (W - (j - i)) := dvd_pow_self 2 (by omega)
        rcases heven with ⟨m, hm⟩
        have hmpos : 1 ≤ m := by omega
        have hodd : (2 * m - 1) % 2 = 1 := by omega
        simp [hm, hodd]
      simp only [hj, hji, hij, decide_true, Bool.true_and]
      exact hbit

/-- Bit `j < W` of `zeroHigherBitsMask W i` is set iff `j < i`, for all `i < W`. -/
theorem getLsbD_zeroHigherBitsMask {W i j : ℕ} (hi : i < W) (hj : j < W) :
    (zeroHigherBitsMask W i).getLsbD j = decide (j < i) := by
  unfold zeroHigherBitsMask
  have hpow : 2 ^ i < 2 ^ W := Nat.pow_lt_pow_right (by decide) hi
  have h1 : 1 < 2 ^ W := by
    have : 2 ^ 1 ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h1val : (1 : BitVec W).toNat = 1 % 2 ^ W := rfl
  have htoNat : (((1 : BitVec W) <<< i) - 1).toNat = 2 ^ i - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, h1val,
      Nat.mod_eq_of_lt h1, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt hpow]
    have hpos : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by decide)
    have hsub : 2 ^ W - 1 + 2 ^ i = 2 ^ W + (2 ^ i - 1) := by omega
    rw [hsub, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.getLsbD, htoNat, Nat.testBit_two_pow_sub_one]

/-- Masking with `(-2) <<< i` zeros bits `0, ..., i` and preserves all bits `> i`
(`main.tex:355`). -/
theorem getLsbD_and_zeroLowerBitsMask {W i j : ℕ} (mask : BitVec W) (hj : j < W) :
    (mask &&& zeroLowerBitsMask W i).getLsbD j = (decide (i < j) && mask.getLsbD j) := by
  rw [BitVec.getLsbD_and, getLsbD_zeroLowerBitsMask hj, Bool.and_comm]

/-- Masking with `(1 <<< i) - 1` zeros bits `i, ..., W - 1` and preserves all bits `< i`
(`main.tex:362`). -/
theorem getLsbD_and_zeroHigherBitsMask {W i j : ℕ} (mask : BitVec W) (hi : i < W) (hj : j < W) :
    (mask &&& zeroHigherBitsMask W i).getLsbD j = (decide (j < i) && mask.getLsbD j) := by
  rw [BitVec.getLsbD_and, getLsbD_zeroHigherBitsMask hi hj, Bool.and_comm]

/-- Under x86-64 modulo-`W` shift semantics, shifting right then left by `(i + 1) mod W` fails to
zero the value when `i = W - 1` and `mask ≠ 0` (`main.tex:350-354`). -/
theorem modWidthShift_fails_at_top_bit {W : ℕ} (hW : 0 < W) (mask : BitVec W) (hmask : mask ≠ 0) :
    let s := (W - 1 + 1) % W
    (mask >>> s) <<< s = mask ∧ (mask >>> s) <<< s ≠ 0 := by
  dsimp only
  have hs : (W - 1 + 1) % W = 0 := by
    rw [Nat.sub_add_cancel hW, Nat.mod_self]
  rw [hs]
  exact ⟨by simp, by simpa using hmask⟩

/-- The finite set of bit positions `j : Fin W` set to `1` in `mask`. -/
def maskBits {W : ℕ} (mask : BitVec W) : Finset (Fin W) :=
  Finset.univ.filter (fun j ↦ mask.getLsbD j.val)

/-- Membership in `maskBits mask` is equivalent to the bit being `true`. -/
theorem mem_maskBits_iff {W : ℕ} {mask : BitVec W} {j : Fin W} :
    j ∈ maskBits mask ↔ mask.getLsbD j.val = true := by
  simp [maskBits]

/-- `maskBits mask` is empty iff `mask = 0`. -/
theorem maskBits_eq_empty_iff {W : ℕ} {mask : BitVec W} :
    maskBits mask = ∅ ↔ mask = 0 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hnot : (⟨j, hj⟩ : Fin W) ∉ maskBits mask := by simp [h]
    rw [mem_maskBits_iff] at hnot
    simpa [BitVec.getLsbD_zero] using Bool.eq_false_iff.mpr hnot
  · rintro rfl
    ext j
    simp [mem_maskBits_iff]

/-- Find-first-set (least set bit) of `mask`, returning `none` if `mask = 0`. -/
def firstSetBit {W : ℕ} (mask : BitVec W) : Option (Fin W) :=
  least (maskBits mask)

/-- Find-last-set (highest set bit) of `mask`, returning `none` if `mask = 0`. -/
def lastSetBit {W : ℕ} (mask : BitVec W) : Option (Fin W) :=
  greatest (maskBits mask)

/-- Next set bit strictly above `i` computed via `(-2) <<< i` and find-first-set
(`main.tex:345-358`). -/
def nextSetBit {W : ℕ} (mask : BitVec W) (i : Fin W) : Option (Fin W) :=
  firstSetBit (mask &&& zeroLowerBitsMask W i.val)

/-- Previous set bit strictly below `i` computed via `(1 <<< i) - 1` and find-last-set
(`main.tex:360-362`). -/
def prevSetBit {W : ℕ} (mask : BitVec W) (i : Fin W) : Option (Fin W) :=
  lastSetBit (mask &&& zeroHigherBitsMask W i.val)

/-- `nextSetBit mask i` equals the exact strict successor in `maskBits mask`
(`main.tex:341-358`). -/
theorem nextSetBit_eq_least_gt {W : ℕ} (mask : BitVec W) (i : Fin W) :
    nextSetBit mask i = least ((maskBits mask).filter (i < ·)) := by
  unfold nextSetBit firstSetBit
  congr 1
  ext j
  simp only [mem_maskBits_iff, Finset.mem_filter, getLsbD_and_zeroLowerBitsMask mask j.isLt,
    Bool.and_eq_true, decide_eq_true_eq, Fin.lt_def, and_comm]

/-- `prevSetBit mask i` equals `Cslib.DataStructure.OrderedSet.predecessor (maskBits mask) i`
(`main.tex:341-362`). -/
theorem prevSetBit_eq_predecessor {W : ℕ} (mask : BitVec W) (i : Fin W) :
    prevSetBit mask i = predecessor (maskBits mask) i := by
  unfold prevSetBit lastSetBit predecessor
  congr 1
  ext j
  simp only [mem_maskBits_iff, Finset.mem_filter,
    getLsbD_and_zeroHigherBitsMask mask i.isLt j.isLt, Bool.and_eq_true, decide_eq_true_eq,
    Fin.lt_def, and_comm]

end BitMaskSearch

section ExactDivision

/-- Number of internal trie levels `L = ⌈K / C⌉` (`main.tex:264`). -/
@[expose]
def trieHeight (K C : ℕ) : ℕ := (K + C - 1) / C

/-- `trieHeight K C ≥ 1` whenever `K ≥ 1` and `C ≥ 1`. -/
theorem trieHeight_pos {K C : ℕ} (hK : 0 < K) (hC : 0 < C) : 0 < trieHeight K C := by
  unfold trieHeight
  exact Nat.div_pos (by omega) hC

/-- `K ≤ C * trieHeight K C` whenever `C > 0`. -/
theorem le_mul_trieHeight {K C : ℕ} (hC : 0 < C) : K ≤ C * trieHeight K C := by
  unfold trieHeight
  have hdiv := Nat.div_add_mod (K + C - 1) C
  have hmod : (K + C - 1) % C < C := Nat.mod_lt _ hC
  omega

/-- `C * trieHeight K C < K + C` whenever `K > 0` and `C > 0`. -/
theorem mul_trieHeight_lt {K C : ℕ} (hK : 0 < K) (hC : 0 < C) : C * trieHeight K C < K + C := by
  unfold trieHeight
  have hdiv := Nat.div_add_mod (K + C - 1) C
  omega

/-- Bit offset `κ = C * (L - 1 - δ)` of a depth-`δ` internal iterator (`main.tex:684`). -/
def bitOffset (L C δ : ℕ) : ℕ := C * (L - 1 - δ)

/-- Root (`δ = 0`) has bit offset `C * (L - 1)` (`main.tex:685`). -/
theorem bitOffset_root (L C : ℕ) : bitOffset L C 0 = C * (L - 1) := by
  simp [bitOffset]

/-- Pre-leaf (`δ = L - 1`) has bit offset `0` (`main.tex:685`). -/
theorem bitOffset_preLeaf (L C : ℕ) : bitOffset L C (L - 1) = 0 := by
  simp [bitOffset]

/-- Stepping down one level (`δ ↦ δ + 1`) decreases `κ` by `C` (`main.tex:689`). -/
theorem bitOffset_succ {L C δ : ℕ} (hδ : δ + 1 < L) :
    bitOffset L C δ = bitOffset L C (δ + 1) + C := by
  unfold bitOffset
  have h1 : L - 1 - δ = (L - 1 - (δ + 1)) + 1 := by omega
  rw [h1, Nat.mul_add, Nat.mul_one]

/-- Extracting a `C`-bit chunk at bit offset `κ` via `(key >>> κ) &&& ((1 <<< C) - 1)` equals
`(key / 2 ^ κ) % 2 ^ C` (`main.tex:690`). -/
theorem extractChunk_toNat {W C κ : ℕ} (key : BitVec W) (hC : C < W) :
    ((key >>> κ) &&& (((1 : BitVec W) <<< C) - 1)).toNat = (key.toNat / 2 ^ κ) % 2 ^ C := by
  have hpow : 2 ^ C < 2 ^ W := Nat.pow_lt_pow_right (by decide) hC
  have h1 : 1 < 2 ^ W := by
    have : 2 ^ 1 ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h1val : (1 : BitVec W).toNat = 1 % 2 ^ W := rfl
  have hmask : (((1 : BitVec W) <<< C) - 1).toNat = 2 ^ C - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, h1val,
      Nat.mod_eq_of_lt h1, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt hpow]
    have hpos : 1 ≤ 2 ^ C := Nat.one_le_pow _ _ (by decide)
    have hsub : 2 ^ W - 1 + 2 ^ C = 2 ^ W + (2 ^ C - 1) := by omega
    rw [hsub, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hmask, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]

/-- Exponent `ℓ` of the largest power of two dividing `C` (`main.tex:709-711`). -/
def chunkShift (C : ℕ) : ℕ := C.factorization 2

/-- Odd factor `ω = C / 2 ^ ℓ` in `C = 2 ^ ℓ * ω` (`main.tex:709-711`). -/
def chunkOddPart (C : ℕ) : ℕ := C / 2 ^ chunkShift C

/-- Decomposition `2 ^ ℓ * ω = C` for all `C : ℕ` (`main.tex:709`). -/
theorem chunk_decomp_eq (C : ℕ) : 2 ^ chunkShift C * chunkOddPart C = C := by
  unfold chunkShift chunkOddPart
  exact Nat.mul_div_cancel' (Nat.ordProj_dvd C 2)

/-- The odd factor `ω = chunkOddPart C` is odd whenever `C > 0` (`main.tex:709-711`). -/
theorem chunkOddPart_odd {C : ℕ} (hC : 0 < C) : Odd (chunkOddPart C) := by
  rw [Nat.odd_iff]
  have hndvd : ¬ 2 ∣ chunkOddPart C := by
    unfold chunkOddPart chunkShift
    exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.ne_of_gt hC)
  omega

/-- Uniqueness of the decomposition `C = 2 ^ ℓ * ω` with `ω` odd (`main.tex:710`). -/
theorem chunk_decomp_unique {C ℓ ω : ℕ} (hω : Odd ω) (heq : 2 ^ ℓ * ω = C) :
    ℓ = chunkShift C ∧ ω = chunkOddPart C := by
  have hωpos : 0 < ω := by
    rcases hω with ⟨k, rfl⟩
    omega
  have hcop : ¬ 2 ∣ ω := by
    rcases hω with ⟨k, rfl⟩
    omega
  have hfact : C.factorization 2 = ℓ := by
    rw [← heq, Nat.factorization_mul (by positivity) (Nat.ne_of_gt hωpos), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have hω0 : ω.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hcop
    omega
  have hℓ : ℓ = chunkShift C := hfact.symm
  refine ⟨hℓ, ?_⟩
  have hmul : 2 ^ chunkShift C * ω = 2 ^ chunkShift C * chunkOddPart C := by
    calc
      2 ^ chunkShift C * ω = 2 ^ ℓ * ω := by rw [← hℓ]
      _ = C := heq
      _ = 2 ^ chunkShift C * chunkOddPart C := (chunk_decomp_eq C).symm
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

/-- For odd `ω`, `ω` is a unit in `ZMod (2 ^ W)` (`main.tex:715`). -/
theorem isUnit_zmod_two_pow_of_odd {ω W : ℕ} (hω : Odd ω) :
    IsUnit (ω : ZMod (2 ^ W)) := by
  have hne : NeZero (2 ^ W) := ⟨by positivity⟩
  rw [ZMod.isUnit_iff_coprime]
  have h2 : Nat.Coprime ω 2 := by
    rw [Nat.coprime_two_right]
    exact hω
  exact h2.pow_right W

/-- Multiplicative inverse `ω⁻¹` of `chunkOddPart C` in `ZMod (2 ^ W)` (`main.tex:715`). -/
noncomputable def oddPartInv (C W : ℕ) : ZMod (2 ^ W) :=
  (chunkOddPart C : ZMod (2 ^ W))⁻¹

/-- `ω * ω⁻¹ = 1` in `ZMod (2 ^ W)` whenever `C > 0` (`main.tex:715`). -/
theorem chunkOddPart_mul_inv {C W : ℕ} (hC : 0 < C) :
    (chunkOddPart C : ZMod (2 ^ W)) * oddPartInv C W = 1 := by
  unfold oddPartInv
  have hne : NeZero (2 ^ W) := ⟨by positivity⟩
  have hu : IsUnit (chunkOddPart C : ZMod (2 ^ W)) :=
    isUnit_zmod_two_pow_of_odd (chunkOddPart_odd hC)
  exact ZMod.mul_inv_of_unit _ hu

/-- Depth recovery formula `δ = L - 1 - (((κ >>> ℓ) * ω⁻¹) mod 2 ^ W)` (`main.tex:721-729`). -/
noncomputable def depthFromOffset (L C W κ : ℕ) : ℕ :=
  L - 1 - (((κ >>> chunkShift C) * (oddPartInv C W).val) % 2 ^ W)

/-- Exact recovery of depth `δ` from bit offset `κ = C * (L - 1 - δ)` using shift by `ℓ` and
multiplication by `ω⁻¹` modulo `2 ^ W` (`main.tex:721-729`). -/
theorem depthFromOffset_eq {L C W δ : ℕ} (hC : 0 < C) (hδ : δ < L) (hq : L - 1 - δ < 2 ^ W) :
    depthFromOffset L C W (bitOffset L C δ) = δ := by
  unfold depthFromOffset bitOffset
  have hne : NeZero (2 ^ W) := ⟨by positivity⟩
  set q := L - 1 - δ
  have hshift : (C * q) >>> chunkShift C = chunkOddPart C * q := by
    rw [Nat.shiftRight_eq_div_pow]
    calc
      C * q / 2 ^ chunkShift C
          = 2 ^ chunkShift C * chunkOddPart C * q / 2 ^ chunkShift C := by
            rw [chunk_decomp_eq C]
      _ = 2 ^ chunkShift C * (chunkOddPart C * q) / 2 ^ chunkShift C := by
            rw [Nat.mul_assoc]
      _ = chunkOddPart C * q := Nat.mul_div_cancel_left _ (by positivity)
  rw [hshift]
  have hmod : (chunkOddPart C * q * (oddPartInv C W).val) % 2 ^ W = q := by
    have hz : ((chunkOddPart C * q * (oddPartInv C W).val : ℕ) : ZMod (2 ^ W)) =
        (q : ZMod (2 ^ W)) := by
      push_cast
      rw [ZMod.natCast_zmod_val, mul_right_comm, chunkOddPart_mul_inv hC, one_mul]
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hq] at hval
    exact hval
  rw [hmod]
  omega

/-- Special case: when `C` is odd, `ℓ = 0` so no shift is needed (`main.tex:731`). -/
theorem chunkShift_eq_zero_of_odd {C : ℕ} (hodd : Odd C) : chunkShift C = 0 := by
  have h := chunk_decomp_unique hodd (by rw [pow_zero, one_mul])
  exact h.1.symm

/-- Special case: when `C = 2 ^ m`, `ω = 1` and `ω⁻¹ = 1`, so no multiplication is needed
(`main.tex:732-733`). -/
theorem chunk_decomp_of_pow_two (m W : ℕ) :
    chunkShift (2 ^ m) = m ∧ chunkOddPart (2 ^ m) = 1 ∧ oddPartInv (2 ^ m) W = 1 := by
  have h := chunk_decomp_unique odd_one (by simp : 2 ^ m * 1 = 2 ^ m)
  refine ⟨h.1.symm, h.2.symm, ?_⟩
  unfold oddPartInv
  rw [← h.2]
  simp

end ExactDivision

section ClzCommonPrefix

/-- Count leading zeros of a `W`-bit vector `x`, returning `W` when `x = 0` (`main.tex:861-862`). -/
def clz {W : ℕ} (x : BitVec W) : ℕ :=
  if x.toNat = 0 then W else W - 1 - Nat.log 2 x.toNat

/-- `clz 0 = W` (`main.tex:862`). -/
@[simp]
theorem clz_zero (W : ℕ) : clz (0#W) = W := by
  simp [clz]

/-- `clz x ≤ W` for every `W`-bit vector. -/
theorem clz_le {W : ℕ} (x : BitVec W) : clz x ≤ W := by
  unfold clz
  split_ifs <;> omega

/-- `clz x = W` iff `x = 0`. -/
theorem clz_eq_width_iff {W : ℕ} (x : BitVec W) : clz x = W ↔ x = 0 := by
  unfold clz
  constructor
  · intro h
    split_ifs at h with hx
    · exact BitVec.eq_of_toNat_eq hx
    · have hlog : Nat.log 2 x.toNat < W := Nat.log_lt_of_lt_pow hx x.isLt
      omega
  · rintro rfl
    simp

/-- Exact bit-level specification of `clz`: bits strictly above `W - 1 - clz x` are `false`,
and when `x ≠ 0`, bit `W - 1 - clz x` is `true` (`main.tex:861-862`). -/
theorem clz_bit_spec {W : ℕ} (x : BitVec W) :
    (∀ j, W - clz x ≤ j → j < W → x.getLsbD j = false) ∧
    (x ≠ 0 → clz x < W ∧ x.getLsbD (W - 1 - clz x) = true) := by
  by_cases hx : x.toNat = 0
  · have hx0 : x = 0 := BitVec.eq_of_toNat_eq hx
    subst hx0
    simp [clz]
  · have hne : x ≠ 0 := fun h ↦ hx (by simp [h])
    have hlog : Nat.log 2 x.toNat < W := Nat.log_lt_of_lt_pow hx x.isLt
    have hclz : clz x = W - 1 - Nat.log 2 x.toNat := by simp [clz, hx]
    have hidx : W - 1 - clz x = Nat.log 2 x.toNat := by omega
    refine ⟨?_, fun _ ↦ ⟨by omega, ?_⟩⟩
    · intro j hj1 hj2
      rw [BitVec.getLsbD]
      apply Nat.testBit_lt_two_pow
      have hlt : x.toNat < 2 ^ (Nat.log 2 x.toNat + 1) := Nat.lt_pow_succ_log_self (by decide) _
      have hle : 2 ^ (Nat.log 2 x.toNat + 1) ≤ 2 ^ j :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · rw [hidx, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have hge : 2 ^ Nat.log 2 x.toNat ≤ x.toNat := Nat.pow_log_le_self 2 hx
      have hlt : x.toNat < 2 ^ (Nat.log 2 x.toNat + 1) := Nat.lt_pow_succ_log_self (by decide) _
      have hdiv : x.toNat / 2 ^ Nat.log 2 x.toNat = 1 := by
        have h1 : 1 ≤ x.toNat / 2 ^ Nat.log 2 x.toNat := Nat.div_pos hge (by positivity)
        have h2 : x.toNat / 2 ^ Nat.log 2 x.toNat < 2 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          simpa [Nat.pow_succ, Nat.mul_comm] using hlt
        omega
      simp [hdiv]

/-- `lastSetBit mask` equals `W - 1 - clz mask` when `mask ≠ 0`. -/
theorem lastSetBit_eq_of_ne_zero {W : ℕ} {mask : BitVec W} (hmask : mask ≠ 0) :
    ∃ h : W - 1 - clz mask < W, lastSetBit mask = some ⟨W - 1 - clz mask, h⟩ := by
  have hspec := clz_bit_spec mask
  rcases hspec.2 hmask with ⟨hclz_lt, hbit⟩
  have hlt : W - 1 - clz mask < W := by omega
  refine ⟨hlt, ?_⟩
  unfold lastSetBit
  rw [greatest_eq_iff, GreatestResult]
  refine ⟨mem_maskBits_iff.mpr hbit, fun b hb ↦ ?_⟩
  rw [mem_maskBits_iff] at hb
  by_contra hnot
  have hgt : W - clz mask ≤ b.val := by
    have : W - 1 - clz mask < b.val := not_le.mp hnot
    omega
  have hf := hspec.1 b.val hgt b.isLt
  rw [hf] at hb
  exact Bool.false_ne_true hb

/-- The `d`-th chunk of `C` bits (counting from MSB, `0 ≤ d < trieHeight K C`) of a key `k`
(`main.tex:209-211, 690`). -/
@[expose]
def keyChunk (K C k d : ℕ) : ℕ :=
  (k / 2 ^ (C * (trieHeight K C - 1 - d))) % 2 ^ C

/-- Every chunk lies strictly below `2 ^ C`. -/
theorem keyChunk_lt {K C k d : ℕ} : keyChunk K C k d < 2 ^ C :=
  Nat.mod_lt _ (by positivity)

/-- One-step prefix-chunk decomposition: shifting `k` down to depth `d` and appending chunk `d`
recovers the depth-`(d + 1)` prefix of `k`. -/
theorem div_add_keyChunk {K C k d : ℕ} (hd : d < trieHeight K C) :
    (k / 2 ^ (C * (trieHeight K C - d))) * 2 ^ C + keyChunk K C k d =
      k / 2 ^ (C * (trieHeight K C - (d + 1))) := by
  unfold keyChunk
  set s := C * (trieHeight K C - 1 - d)
  have h1 : trieHeight K C - (d + 1) = trieHeight K C - 1 - d := by omega
  have h2 : C * (trieHeight K C - d) = s + C := by
    have : trieHeight K C - d = (trieHeight K C - 1 - d) + 1 := by omega
    rw [this, Nat.mul_add, Nat.mul_one]
  rw [h1, h2, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  have hdm := Nat.div_add_mod (k / 2 ^ s) (2 ^ C)
  rw [Nat.mul_comm] at hdm
  exact hdm

/-- Chunk `d` of `k₁` equals chunk `d` of `k₂` iff `k₁` and `k₂` agree on every bit in
`[C * (L - 1 - d), C * (L - d))`. -/
theorem keyChunk_eq_iff_testBit {K C k₁ k₂ d : ℕ} :
    keyChunk K C k₁ d = keyChunk K C k₂ d ↔
      ∀ b < C, k₁.testBit (C * (trieHeight K C - 1 - d) + b) =
        k₂.testBit (C * (trieHeight K C - 1 - d) + b) := by
  unfold keyChunk
  set s := C * (trieHeight K C - 1 - d)
  constructor
  · intro heq b hb
    have h1 : ((k₁ / 2 ^ s) % 2 ^ C).testBit b = (k₁ / 2 ^ s).testBit b := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and]
    have h2 : ((k₂ / 2 ^ s) % 2 ^ C).testBit b = (k₂ / 2 ^ s).testBit b := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and]
    have hdiv : (k₁ / 2 ^ s).testBit b = (k₂ / 2 ^ s).testBit b := by
      rw [← h1, ← h2, heq]
    simpa [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight] using hdiv
  · intro hbits
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hb : b < C
    · simp only [decide_eq_true hb, Bool.true_and, ← Nat.shiftRight_eq_div_pow,
        Nat.testBit_shiftRight]
      exact hbits b hb
    · simp [hb]

/-- Exact length `λ ≤ trieHeight K C` of the longest common prefix (in `C`-bit chunks) of two
keys `k₁, k₂`. -/
@[expose]
def commonPrefixLen (K C k₁ k₂ : ℕ) : ℕ :=
  let L := trieHeight K C
  ((List.range L).takeWhile (fun d ↦ keyChunk K C k₁ d = keyChunk K C k₂ d)).length

/-- `commonPrefixLen K C k₁ k₂ ≤ trieHeight K C` for all keys. -/
theorem commonPrefixLen_le (K C k₁ k₂ : ℕ) :
    commonPrefixLen K C k₁ k₂ ≤ trieHeight K C := by
  unfold commonPrefixLen
  exact le_trans (List.IsPrefix.length_le (List.takeWhile_prefix _)) (by simp)

/-- Characterization of `commonPrefixLen`: it is the unique `λ ≤ L` such that chunks `< λ` agree
and (if `λ < L`) chunk `λ` differs. -/
theorem commonPrefixLen_eq_iff {K C k₁ k₂ lam : ℕ} (hlam : lam ≤ trieHeight K C) :
    commonPrefixLen K C k₁ k₂ = lam ↔
      (∀ d < lam, keyChunk K C k₁ d = keyChunk K C k₂ d) ∧
      (lam < trieHeight K C → keyChunk K C k₁ lam ≠ keyChunk K C k₂ lam) := by
  unfold commonPrefixLen
  set L := trieHeight K C
  set p : ℕ → Bool := fun d ↦ decide (keyChunk K C k₁ d = keyChunk K C k₂ d)
  have hgen : ∀ (a n m : ℕ), m ≤ n →
      (((List.range' a n).takeWhile p).length = m ↔
        (∀ d < m, p (a + d) = true) ∧ (m < n → p (a + m) = false)) := by
    intro a n
    induction n generalizing a with
    | zero =>
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      simp
    | succ n ih =>
      intro m hm
      rw [List.range'_succ, List.takeWhile_cons]
      cases hp : p a with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]
        constructor
        · intro h0
          subst h0
          exact ⟨fun d hd ↦ by omega, fun _ ↦ by simpa using hp⟩
        · rintro ⟨hall, _⟩
          by_contra hne
          have h0lt : 0 < m := by omega
          have htrue := hall 0 h0lt
          simp [hp] at htrue
      | true =>
        simp only [↓reduceIte, List.length_cons]
        cases m with
        | zero =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff]
          rintro ⟨_, hfalse⟩
          have := hfalse (Nat.succ_pos n)
          simp [hp] at this
        | succ m =>
          have hm' : m ≤ n := by omega
          rw [Nat.add_right_cancel_iff, ih (a + 1) m hm']
          constructor
          · rintro ⟨hall, hfalse⟩
            refine ⟨fun d hd ↦ ?_, fun hlt ↦ ?_⟩
            · cases d with
              | zero => simpa using hp
              | succ d' =>
                have := hall d' (by omega)
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
            · have := hfalse (by omega)
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
          · rintro ⟨hall, hfalse⟩
            refine ⟨fun d hd ↦ ?_, fun hlt ↦ ?_⟩
            · have := hall (d + 1) (by omega)
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
            · have := hfalse (by omega)
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  have hres := hgen 0 L lam hlam
  simpa [List.range_eq_range', p, decide_eq_true_eq, decide_eq_false_iff_not] using hres

/-- Bias `β = (-K) mod C` from Equation `(1)` (`main.tex:861`). -/
def prefixBias (K C : ℕ) : ℕ := (((-(K : ℤ)) % (C : ℤ)).toNat)

/-- Algebraic identity `prefixBias K C = C * trieHeight K C - K` for `K ≥ 1, C ≥ 1`. -/
theorem prefixBias_eq {K C : ℕ} (hK : 0 < K) (hC : 0 < C) :
    prefixBias K C = C * trieHeight K C - K := by
  unfold prefixBias
  have hle : K ≤ C * trieHeight K C := le_mul_trieHeight hC
  have hlt : C * trieHeight K C < K + C := mul_trieHeight_lt hK hC
  have hmod : (-(K : ℤ)) % (C : ℤ) = ((C * trieHeight K C - K : ℕ) : ℤ) := by
    have hdiff : (-(K : ℤ)) =
        ((C * trieHeight K C - K : ℕ) : ℤ) + (C : ℤ) * (-(trieHeight K C : ℤ)) := by
      zify [hle]
      ring
    rw [hdiff, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by positivity) (by zify [hle]; omega)
  rw [hmod]
  exact Int.toNat_natCast _

/-- Formula `(1)` (`eq:lambdak1k2`, `main.tex:859`):
`λ = ⌊(β - (W - K) + clz_W (k₁ ⊕ k₂)) / C⌋`. -/
def clzCommonPrefix (W K C : ℕ) (k₁ k₂ : BitVec W) : ℕ :=
  (prefixBias K C + clz (k₁ ^^^ k₂) - (W - K)) / C

/-- Main theorem for Equation `(1)` (`eq:lambdak1k2`, `main.tex:856-862`): for any `1 ≤ K ≤ W`,
`C ≥ 1`, and `K`-bit keys `k₁, k₂` stored in `W`-bit words, the `clz`-based formula computes the
exact length `λ` (in `C`-bit chunks) of their longest common prefix, including `λ = L` when
`k₁ = k₂`. -/
theorem clzCommonPrefix_eq_commonPrefixLen {W K C : ℕ} (hK : 0 < K) (hKW : K ≤ W) (hC : 0 < C)
    (k₁ k₂ : BitVec W) (hk₁ : k₁.toNat < 2 ^ K) (hk₂ : k₂.toNat < 2 ^ K) :
    clzCommonPrefix W K C k₁ k₂ = commonPrefixLen K C k₁.toNat k₂.toNat := by
  have hbias : prefixBias K C = C * trieHeight K C - K := prefixBias_eq hK hC
  have hle : K ≤ C * trieHeight K C := le_mul_trieHeight hC
  have hxor_lt : (k₁ ^^^ k₂).toNat < 2 ^ K := by
    rw [BitVec.toNat_xor]
    exact Nat.xor_lt_two_pow hk₁ hk₂
  by_cases heq : k₁ = k₂
  · subst heq
    have hxor0 : k₁ ^^^ k₁ = 0 := BitVec.xor_self
    have hlhs : clzCommonPrefix W K C k₁ k₁ = trieHeight K C := by
      unfold clzCommonPrefix
      have hclz : clz (0 : BitVec W) = W := clz_zero W
      rw [hxor0, hclz, hbias]
      have hnum : C * trieHeight K C - K + W - (W - K) = C * trieHeight K C := by omega
      rw [hnum, Nat.mul_div_cancel_left _ hC]
    rw [hlhs]
    symm
    rw [commonPrefixLen_eq_iff (le_refl _)]
    exact ⟨fun _ _ ↦ rfl, fun h ↦ False.elim (lt_irrefl _ h)⟩
  · have hxor_ne : k₁ ^^^ k₂ ≠ 0 := by
      intro h0
      exact heq (BitVec.xor_eq_zero_iff.mp h0)
    have hxor_pos : (k₁ ^^^ k₂).toNat ≠ 0 := fun h ↦ hxor_ne (BitVec.eq_of_toNat_eq h)
    set p := Nat.log 2 (k₁ ^^^ k₂).toNat
    have hp_lt_K : p < K := Nat.log_lt_of_lt_pow hxor_pos hxor_lt
    have hp_lt_W : p < W := by omega
    have hclz : clz (k₁ ^^^ k₂) = W - 1 - p := by
      unfold clz
      split_ifs with h0
      · exact False.elim (hxor_pos h0)
      · rfl
    have hlam_eq : clzCommonPrefix W K C k₁ k₂ = trieHeight K C - 1 - p / C := by
      unfold clzCommonPrefix
      rw [hbias, hclz]
      have hnum : C * trieHeight K C - K + (W - 1 - p) - (W - K) =
          C * trieHeight K C - 1 - p := by omega
      rw [hnum]
      have hp_lt_CL : p < C * trieHeight K C := by omega
      have hLpos : 0 < trieHeight K C := trieHeight_pos hK hC
      have hdiv_lt : p / C < trieHeight K C := (Nat.div_lt_iff_lt_mul hC).mpr (by
        rw [Nat.mul_comm]; exact hp_lt_CL)
      have hmod : p % C < C := Nat.mod_lt p hC
      have hdecomp : C * trieHeight K C - 1 - p =
          C * (trieHeight K C - 1 - p / C) + (C - 1 - p % C) := by
        have hpm := Nat.div_add_mod p C
        have h1 : C * (trieHeight K C - 1 - p / C) + C * (p / C) + C = C * trieHeight K C := by
          have : (trieHeight K C - 1 - p / C) + p / C + 1 = trieHeight K C := by omega
          calc
            C * (trieHeight K C - 1 - p / C) + C * (p / C) + C
                = C * ((trieHeight K C - 1 - p / C) + p / C + 1) := by ring
            _ = C * trieHeight K C := by rw [this]
        omega
      rw [hdecomp, Nat.mul_add_div hC]
      have hrem : (C - 1 - p % C) / C = 0 := Nat.div_eq_of_lt (by omega)
      rw [hrem, Nat.add_zero]
    rw [hlam_eq]
    symm
    have hlam_lt : trieHeight K C - 1 - p / C < trieHeight K C := by
      have hLpos : 0 < trieHeight K C := trieHeight_pos hK hC
      have hsub : trieHeight K C - 1 - p / C ≤ trieHeight K C - 1 := Nat.sub_le _ _
      omega
    rw [commonPrefixLen_eq_iff (le_of_lt hlam_lt)]
    have hspec := clz_bit_spec (k₁ ^^^ k₂)
    have hbit_p : (k₁ ^^^ k₂).getLsbD p = true := by
      have h2 := (hspec.2 hxor_ne).2
      have hidx : W - 1 - clz (k₁ ^^^ k₂) = p := by omega
      rwa [hidx] at h2
    have hbit_gt : ∀ j, p < j → j < W → (k₁ ^^^ k₂).getLsbD j = false := by
      intro j hj1 hj2
      exact hspec.1 j (by omega) hj2
    constructor
    · intro d hd
      rw [keyChunk_eq_iff_testBit]
      intro b hb
      set bitIdx := C * (trieHeight K C - 1 - d) + b
      have hgt : p < bitIdx := by
        have h1 : p / C + 1 ≤ trieHeight K C - 1 - d := by omega
        have h2 : C * (p / C + 1) ≤ C * (trieHeight K C - 1 - d) := Nat.mul_le_mul_left C h1
        have hpm := Nat.div_add_mod p C
        have hmod : p % C < C := Nat.mod_lt p hC
        have : C * (p / C + 1) = C * (p / C) + C := by ring
        omega
      by_cases hltW : bitIdx < W
      · have h0 := hbit_gt bitIdx hgt hltW
        rw [BitVec.getLsbD_xor, BitVec.getLsbD, BitVec.getLsbD] at h0
        cases h1 : k₁.toNat.testBit bitIdx <;> cases h2 : k₂.toNat.testBit bitIdx <;> simp_all
      · have h1 : k₁.toNat.testBit bitIdx = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hk₁ (Nat.pow_le_pow_right (by decide) (by omega)))
        have h2 : k₂.toNat.testBit bitIdx = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hk₂ (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [h1, h2]
    · intro _
      rw [ne_eq, keyChunk_eq_iff_testBit]
      push Not
      refine ⟨p % C, Nat.mod_lt p hC, ?_⟩
      have hLpos : 0 < trieHeight K C := trieHeight_pos hK hC
      have hdiv_lt : p / C < trieHeight K C := (Nat.div_lt_iff_lt_mul hC).mpr (by
        rw [Nat.mul_comm]; omega)
      have hidx : C * (trieHeight K C - 1 - (trieHeight K C - 1 - p / C)) + p % C = p := by
        have hsub : trieHeight K C - 1 - (trieHeight K C - 1 - p / C) = p / C := by omega
        rw [hsub, Nat.div_add_mod]
      rw [hidx]
      rw [BitVec.getLsbD_xor, BitVec.getLsbD, BitVec.getLsbD] at hbit_p
      intro hsame
      simp [hsame] at hbit_p

/-- Worked example from Section 5.1.2 (`main.tex:864-872`): for `W = 8, K = 3, C = 1`, keys
`0b010` (`2`) and `0b011` (`3`) have `clzCommonPrefix = 2`. -/
theorem clzCommonPrefix_paper_example :
    clzCommonPrefix 8 3 1 (BitVec.ofNat 8 2) (BitVec.ofNat 8 3) = 2 ∧
    commonPrefixLen 3 1 2 3 = 2 := by
  have h1 : clzCommonPrefix 8 3 1 (BitVec.ofNat 8 2) (BitVec.ofNat 8 3) =
      commonPrefixLen 3 1 2 3 :=
    clzCommonPrefix_eq_commonPrefixLen (by decide) (by decide) (by decide)
      (BitVec.ofNat 8 2) (BitVec.ofNat 8 3) (by decide) (by decide)
  have h2 : commonPrefixLen 3 1 2 3 = 2 := by decide
  exact ⟨h1.trans h2, h2⟩

/-- Exact single-multiply, single-shift division by `C = 3` for all `x ≤ 127`
(`main.tex:879-880`). -/
theorem div3_mul_shift {x : ℕ} (hx : x ≤ 127) : (x * 43) >>> 7 = x / 3 := by
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- Exact single-multiply, single-shift division by `C = 5` for all `x ≤ 204`
(`main.tex:879-880`). -/
theorem div5_mul_shift {x : ℕ} (hx : x ≤ 204) : (x * 205) >>> 10 = x / 5 := by
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- Exact single-multiply, single-shift division by `C = 6` for all `x ≤ 170`
(`main.tex:879-880`). -/
theorem div6_mul_shift {x : ℕ} (hx : x ≤ 170) : (x * 171) >>> 10 = x / 6 := by
  rw [Nat.shiftRight_eq_div_pow]
  omega

end ClzCommonPrefix

end Papers.arxiv_2506_13991
