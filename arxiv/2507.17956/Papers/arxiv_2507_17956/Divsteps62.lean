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

public import Papers.arxiv_2507_17956.Defs

import Papers.arxiv_2507_17956.Safegcd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Verification of `secp256k1_modinv64_divsteps_62_var` and Figure 9 Loop Invariant

This module formalizes the variable-time 62-divstep batching routine
`secp256k1_modinv64_divsteps_62_var` from Section 6.1 (Figure 9) and Appendix B (Figure 13) of
*Formal Verification of the Safegcd Implementation* (`arXiv:2507.17956`).

## Main definitions

* `Divsteps62State`: register state `(eta, f, g, u, v, q, r, rem)` of the main `for (;;)` loop
  in Figure 13.
* `divsteps62Shift`, `divsteps62Cancel`, `divsteps62Loop`, `divsteps62Var`: exact 64-bit
  word-level translation of Figure 13, including the sentinel-capped `ctz64` shift, the 6-bit
  cancellation `w = (f * g * (f * f - 2)) & m` for `eta < 0`, and the 4-bit cancellation
  `w = (-(f + (((f + 1) & 4) << 1)) * g) & m` for `eta ≥ 0`.
* `Divsteps62LoopInv`: the exact Figure 9 loop invariant relating the C registers (with deferred
  `2^j` factor on `g`, `u`, `v`, and `eta`) to `divstepN i st` and `transN i st`.

## Main results

* `odd_cancel_neg_mod64`, `odd_cancel_nonneg_mod16`: exact modular cancellation identities for
  the two `w` formulas in Figure 13 (`VERIFY_CHECK((g & m) == 0)`, line 593).
* `divsteps62_verify_checks`: verification of all five loop-body `VERIFY_CHECK` assertions
  (Figure 13, lines 555–560).
* `divsteps62Var_spec`: full correctness, termination within 63 iterations, signed 64-bit
  overflow-freedom, and `det = 2^62` check (`VERIFY_CHECK(det_check_pow2)`, line 605) of
  `secp256k1_modinv64_divsteps_62_var`.
-/

public section

namespace Papers.arxiv_2507_17956

/-- Register state of the `for (;;)` loop in `secp256k1_modinv64_divsteps_62_var` (Figure 13). -/
@[ext]
structure Divsteps62State where
  /-- Current `int64_t eta` register (`-delta`). -/
  eta : BitVec 64
  /-- Low 64 bits of current `f`. -/
  f : BitVec 64
  /-- Low 64 bits of current `g` (scaled by `2^j` at loop header). -/
  g : BitVec 64
  /-- Matrix entry `u` (unshifted by `2^j` at loop header). -/
  u : BitVec 64
  /-- Matrix entry `v` (unshifted by `2^j` at loop header). -/
  v : BitVec 64
  /-- Matrix entry `q`. -/
  q : BitVec 64
  /-- Matrix entry `r`. -/
  r : BitVec 64
  /-- Remaining divstep counter `i` (`62 - i_done + j`). -/
  rem : ℕ
  deriving DecidableEq, Repr

/-- Shift phase at the top of the loop in Figure 13 (lines 546–552): count trailing zeros of
`g | (UINT64_MAX << i)` and advance `g, u, v, eta, i`. -/
def divsteps62Shift (s : Divsteps62State) : Divsteps62State :=
  let zeros := ctz64 (s.g ||| (BitVec.allOnes 64 <<< s.rem))
  ⟨s.eta - BitVec.ofNat 64 zeros, s.f, s.g >>> zeros,
   s.u <<< zeros, s.v <<< zeros, s.q, s.r, s.rem - zeros⟩

/-- Cancellation phase in the body of Figure 13 (lines 562–592): optionally negate/swap when
`eta < 0`, compute the bit-cancelling multiplier `w`, and update `g, q, r`. -/
def divsteps62Cancel (s : Divsteps62State) : Divsteps62State :=
  if s.eta.toInt < 0 then
    let eta' := -s.eta
    let f' := s.g
    let g' := -s.f
    let u' := s.q
    let q' := -s.u
    let v' := s.r
    let r' := -s.v
    let limit := min (eta'.toInt.toNat + 1) s.rem
    let m := (BitVec.allOnes 64 >>> (64 - limit)) &&& 63#64
    let w := (f' * g' * (f' * f' - 2#64)) &&& m
    ⟨eta', f', g' + f' * w, u', v', q' + u' * w, r' + v' * w, s.rem⟩
  else
    let limit := min (s.eta.toInt.toNat + 1) s.rem
    let m := (BitVec.allOnes 64 >>> (64 - limit)) &&& 15#64
    let w0 := s.f + (((s.f + 1#64) &&& 4#64) <<< 1)
    let w := (-w0 * s.g) &&& m
    ⟨s.eta, s.f, s.g + s.f * w, s.u, s.v, s.q + s.u * w, s.r + s.v * w, s.rem⟩

/-- Bounded loop driver for Figure 13 (`fuel = 63` suffices for all odd `f0` and `|eta| ≤ 683`). -/
def divsteps62Loop : ℕ → Divsteps62State → Divsteps62State
  | 0, s => s
  | fuel + 1, s =>
    let s1 := divsteps62Shift s
    if s1.rem = 0 then s1 else divsteps62Loop fuel (divsteps62Cancel s1)

/-- Faithful `BitVec 64` model of `secp256k1_modinv64_divsteps_62_var` (Figure 13), returning
the final `int64_t eta` and signed 2×2 transition matrix `t`. -/
def divsteps62Var (eta f0 g0 : BitVec 64) : BitVec 64 × Trans2x2 :=
  let sOut := divsteps62Loop 63 ⟨eta, f0, g0, 1#64, 0#64, 0#64, 1#64, 62⟩
  (sOut.eta, ⟨sOut.u.toInt, sOut.v.toInt, sOut.q.toInt, sOut.r.toInt⟩)

/-- Indexed form of the Figure 9 loop invariant at explicit progress parameters `(i, j)`. -/
def Divsteps62LoopInvAt (st : DivstepState) (i j : ℕ) (s : Divsteps62State) : Prop :=
  ∃ (u v f g : ℤ),
    j ≤ i ∧ i ≤ 62 ∧
    (transN i st).u = u * 2 ^ j ∧
    (transN i st).v = v * 2 ^ j ∧
    f ≡ (divstepN i st).f [ZMOD (2 ^ (64 - i) : ℤ)] ∧
    g ≡ (divstepN i st).g [ZMOD (2 ^ (64 - i) : ℤ)] ∧
    s.rem = 62 - i + j ∧
    s.g = BitVec.ofInt 64 (g * 2 ^ j) ∧
    s.f = BitVec.ofInt 64 f ∧
    s.r = BitVec.ofInt 64 (transN i st).r ∧
    s.q = BitVec.ofInt 64 (transN i st).q ∧
    s.v = BitVec.ofInt 64 v ∧
    s.u = BitVec.ofInt 64 u ∧
    s.eta = BitVec.ofInt 64 ((divstepN i st).eta + j)

/-- Exact loop invariant from Figure 9 (`secp256k1_modinv64_divsteps_62_var`, Section 6.1):
at the loop header, `i` divsteps have been logically performed up to a deferred factor `2^j`
(`j ≤ i ≤ 62`) on `g`, `u`, `v`, and `eta`. -/
def Divsteps62LoopInv (st : DivstepState) (s : Divsteps62State) : Prop :=
  ∃ i j : ℕ, Divsteps62LoopInvAt st i j s

/-! ### BitVec 64 Arithmetic & Modular Cancellation Helpers -/

private theorem ofInt_eq_of_modEq {a b : ℤ} (h : a ≡ b [ZMOD (2 ^ 64 : ℤ)]) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hmod : a % ((2 ^ 64 : ℕ) : ℤ) = b % ((2 ^ 64 : ℕ) : ℤ) := by exact_mod_cast h
  rw [hmod]

private theorem ofInt_add (a b : ℤ) :
    BitVec.ofInt 64 (a + b) = BitVec.ofInt 64 a + BitVec.ofInt 64 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have ha : 0 ≤ a % ((2 ^ 64 : ℕ) : ℤ) := Int.emod_nonneg a (by norm_num)
  have hb : 0 ≤ b % ((2 ^ 64 : ℕ) : ℤ) := Int.emod_nonneg b (by norm_num)
  have hab : 0 ≤ (a + b) % ((2 ^ 64 : ℕ) : ℤ) := Int.emod_nonneg _ (by norm_num)
  have hz : (((a + b) % ((2 ^ 64 : ℕ) : ℤ)).toNat : ℤ) =
      (((a % ((2 ^ 64 : ℕ) : ℤ)).toNat + (b % ((2 ^ 64 : ℕ) : ℤ)).toNat) % 2 ^ 64 : ℕ) := by
    rw [Int.natCast_emod, Nat.cast_add, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb,
      Int.toNat_of_nonneg hab, Int.add_emod]
  exact_mod_cast hz

private theorem ofInt_neg (a : ℤ) :
    BitVec.ofInt 64 (-a) = -BitVec.ofInt 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have h1 : 0 ≤ (-a) % ((2 ^ 64 : ℕ) : ℤ) := Int.emod_nonneg _ (by norm_num)
  have h2 : 0 ≤ a % ((2 ^ 64 : ℕ) : ℤ) := Int.emod_nonneg _ (by norm_num)
  have hlt : a % ((2 ^ 64 : ℕ) : ℤ) < ((2 ^ 64 : ℕ) : ℤ) := Int.emod_lt_of_pos _ (by norm_num)
  have hle : (a % ((2 ^ 64 : ℕ) : ℤ)).toNat ≤ 2 ^ 64 := by omega
  have hz : (((-a) % ((2 ^ 64 : ℕ) : ℤ)).toNat : ℤ) =
      ((2 ^ 64 - (a % ((2 ^ 64 : ℕ) : ℤ)).toNat) % 2 ^ 64 : ℕ) := by
    rw [Int.natCast_emod, Int.ofNat_sub hle, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
    omega
  exact_mod_cast hz

private theorem ofInt_sub (a b : ℤ) :
    BitVec.ofInt 64 (a - b) = BitVec.ofInt 64 a - BitVec.ofInt 64 b := by
  rw [sub_eq_add_neg, ofInt_add, ofInt_neg]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_sub]
  omega

private theorem ofInt_mul (a b : ℤ) :
    BitVec.ofInt 64 (a * b) = BitVec.ofInt 64 a * BitVec.ofInt 64 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofInt, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have ha : 0 ≤ a % ((2 ^ 64 : ℕ) : ℤ) := Int.emod_nonneg a (by norm_num)
  have hb : 0 ≤ b % ((2 ^ 64 : ℕ) : ℤ) := Int.emod_nonneg b (by norm_num)
  have hab : 0 ≤ (a * b) % ((2 ^ 64 : ℕ) : ℤ) := Int.emod_nonneg _ (by norm_num)
  have hz : (((a * b) % ((2 ^ 64 : ℕ) : ℤ)).toNat : ℤ) =
      (((a % ((2 ^ 64 : ℕ) : ℤ)).toNat * (b % ((2 ^ 64 : ℕ) : ℤ)).toNat) % 2 ^ 64 : ℕ) := by
    rw [Int.natCast_emod, Nat.cast_mul, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb,
      Int.toNat_of_nonneg hab, Int.mul_emod]
  exact_mod_cast hz

private theorem ofInt_ofNat (n : ℕ) : BitVec.ofInt 64 (n : ℤ) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

private theorem ofInt_toNat (x : BitVec 64) : BitVec.ofInt 64 (x.toNat : ℤ) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have hlt : (x.toNat : ℤ) < ((2 ^ 64 : ℕ) : ℤ) := Nat.cast_lt.mpr x.isLt
  rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt, Int.toNat_natCast]

private theorem ofInt_shiftLeft (a : ℤ) (n : ℕ) :
    BitVec.ofInt 64 (a * (2 ^ n : ℤ)) = BitVec.ofInt 64 a <<< n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have ha : 0 ≤ a % ((2 ^ 64 : ℕ) : ℤ) := Int.emod_nonneg a (by norm_num)
  have h1 : 0 ≤ (a * (2 ^ n : ℤ)) % ((2 ^ 64 : ℕ) : ℤ) := Int.emod_nonneg _ (by norm_num)
  have hz : (((a * (2 ^ n : ℤ)) % ((2 ^ 64 : ℕ) : ℤ)).toNat : ℤ) =
      (((a % ((2 ^ 64 : ℕ) : ℤ)).toNat * 2 ^ n) % 2 ^ 64 : ℕ) := by
    rw [Int.natCast_emod, Nat.cast_mul, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg h1]
    have h2n : ((2 ^ n : ℕ) : ℤ) = (2 ^ n : ℤ) := by norm_cast
    rw [h2n]
    calc a * 2 ^ n % ↑(2 ^ 64)
        = a % ↑(2 ^ 64) * (2 ^ n % ↑(2 ^ 64)) % ↑(2 ^ 64) := Int.mul_emod _ _ _
      _ = a % ↑(2 ^ 64) % ↑(2 ^ 64) * (2 ^ n % ↑(2 ^ 64)) % ↑(2 ^ 64) := by rw [Int.emod_emod]
      _ = a % ↑(2 ^ 64) * 2 ^ n % ↑(2 ^ 64) := (Int.mul_emod _ _ _).symm
  exact_mod_cast hz

private theorem toInt_ofInt_eq {x : ℤ} (hlo : -(2 ^ 63 : ℤ) ≤ x) (hhi : x < 2 ^ 63) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

private theorem dvd_of_forall_getLsbD_false {x : ℤ} {n : ℕ} (hn : n ≤ 64)
    (h : ∀ j < n, (BitVec.ofInt 64 x).getLsbD j = false) : (2 ^ n : ℤ) ∣ x := by
  have hnat : 2 ^ n ∣ (BitVec.ofInt 64 x).toNat := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hzero : ∀ j < n, ((BitVec.ofInt 64 x).toNat % 2 ^ n).testBit j = false := by
      intro j hj
      rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
      exact h j hj
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    by_cases hj : j < n
    · exact hzero j hj
    · rw [Nat.testBit_mod_two_pow, decide_eq_false hj, Bool.false_and]
  have hmod64 : (2 ^ n : ℤ) ∣ (x % ((2 ^ 64 : ℕ) : ℤ)) := by
    rw [BitVec.toNat_ofInt] at hnat
    have hnn : 0 ≤ x % ((2 ^ 64 : ℕ) : ℤ) := Int.emod_nonneg x (by norm_num)
    rcases hnat with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hz : ((x % ((2 ^ 64 : ℕ) : ℤ)).toNat : ℤ) = (2 ^ n : ℤ) * (k : ℤ) := by exact_mod_cast hk
    rwa [Int.toNat_of_nonneg hnn] at hz
  have hdiv64 : (2 ^ n : ℤ) ∣ ((2 ^ 64 : ℕ) : ℤ) := by
    have : 2 ^ n ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hn
    exact_mod_cast this
  have hx_eq : x = x % ((2 ^ 64 : ℕ) : ℤ) + ((2 ^ 64 : ℕ) : ℤ) * (x / ((2 ^ 64 : ℕ) : ℤ)) := by
    omega
  rw [hx_eq]
  exact dvd_add hmod64 (dvd_mul_of_dvd_left hdiv64 _)

private theorem ushiftRight_ofInt_modEq {x : ℤ} {n : ℕ} (hn : n ≤ 64) (hdvd : (2 ^ n : ℤ) ∣ x) :
    (((BitVec.ofInt 64 x >>> n).toNat : ℤ)) ≡ x / (2 ^ n : ℤ) [ZMOD (2 ^ (64 - n) : ℤ)] := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt]
  have hnn : 0 ≤ x % ((2 ^ 64 : ℕ) : ℤ) := Int.emod_nonneg x (by norm_num)
  rcases hdvd with ⟨q, hq⟩
  have hdiv_eq : x / (2 ^ n : ℤ) = q := by
    rw [hq]; exact Int.mul_ediv_cancel_left q (by positivity)
  rw [hdiv_eq]
  have h64 : ((2 ^ 64 : ℕ) : ℤ) = (2 ^ n : ℤ) * (2 ^ (64 - n) : ℤ) := by
    have : 2 ^ 64 = 2 ^ n * 2 ^ (64 - n) := by rw [← pow_add]; congr 1; omega
    exact_mod_cast this
  have hrem : x = ((x % ((2 ^ 64 : ℕ) : ℤ)).toNat : ℤ) +
      ((2 ^ 64 : ℕ) : ℤ) * (x / ((2 ^ 64 : ℕ) : ℤ)) := by omega
  have hnat_eq : ((x % ((2 ^ 64 : ℕ) : ℤ)).toNat : ℤ) =
      (2 ^ n : ℤ) * (q - (2 ^ (64 - n) : ℤ) * (x / ((2 ^ 64 : ℕ) : ℤ))) := by
    have h1 : (2 ^ n : ℤ) * q = ((x % ((2 ^ 64 : ℕ) : ℤ)).toNat : ℤ) +
        (2 ^ n : ℤ) * (2 ^ (64 - n) : ℤ) * (x / ((2 ^ 64 : ℕ) : ℤ)) := by
      calc (2 ^ n : ℤ) * q = x := hq.symm
        _ = ((x % ((2 ^ 64 : ℕ) : ℤ)).toNat : ℤ) +
            ((2 ^ 64 : ℕ) : ℤ) * (x / ((2 ^ 64 : ℕ) : ℤ)) := hrem
        _ = ((x % ((2 ^ 64 : ℕ) : ℤ)).toNat : ℤ) +
            (2 ^ n : ℤ) * (2 ^ (64 - n) : ℤ) * (x / ((2 ^ 64 : ℕ) : ℤ)) := by rw [h64]
    linarith
  have hpos : (0 : ℤ) < 2 ^ n := by positivity
  have hnn_d : 0 ≤ q - (2 ^ (64 - n) : ℤ) * (x / ((2 ^ 64 : ℕ) : ℤ)) := by nlinarith
  have hdiv_nat : (((x % ((2 ^ 64 : ℕ) : ℤ)).toNat / 2 ^ n : ℕ) : ℤ) =
      q - (2 ^ (64 - n) : ℤ) * (x / ((2 ^ 64 : ℕ) : ℤ)) := by
    have hmul : (x % ((2 ^ 64 : ℕ) : ℤ)).toNat =
        2 ^ n * (q - (2 ^ (64 - n) : ℤ) * (x / ((2 ^ 64 : ℕ) : ℤ))).toNat := by
      have hz : ((x % ((2 ^ 64 : ℕ) : ℤ)).toNat : ℤ) =
          (2 ^ n : ℤ) * ((q - (2 ^ (64 - n) : ℤ) * (x / ((2 ^ 64 : ℕ) : ℤ))).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hnn_d]; exact hnat_eq
      exact_mod_cast hz
    rw [hmul, Nat.mul_div_cancel_left _ (by positivity)]
    exact Int.toNat_of_nonneg hnn_d
  rw [hdiv_nat, Int.modEq_iff_dvd]
  exact ⟨x / ((2 ^ 64 : ℕ) : ℤ), by ring⟩

/-- Modular inverse identity modulo 64 used in the `eta < 0` branch of Figure 13 (line 577):
for every odd `f : ℤ`, `64 ∣ (1 + f * (f * (f * f - 2)))`. -/
theorem odd_cancel_neg_mod64 {f : ℤ} (hf : Odd f) :
    (64 : ℤ) ∣ (1 + f * (f * (f * f - 2))) := by
  rcases hf with ⟨t, rfl⟩
  have hev : (2 : ℤ) ∣ t * (t + 1) := by
    by_cases ht : Even t
    · rcases ht with ⟨k, rfl⟩; exact ⟨k * (k + k + 1), by ring⟩
    · rcases Int.not_even_iff_odd.mp ht with ⟨k, rfl⟩
      exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  rcases hev with ⟨s, hs⟩
  refine ⟨s ^ 2, ?_⟩
  have hsq : (t * (t + 1)) ^ 2 = 4 * s ^ 2 := by rw [hs]; ring
  calc 1 + (2 * t + 1) * ((2 * t + 1) * ((2 * t + 1) * (2 * t + 1) - 2))
      = 16 * (t * (t + 1)) ^ 2 := by ring
    _ = 16 * (4 * s ^ 2) := by rw [hsq]
    _ = 64 * s ^ 2 := by ring

private theorem odd_cancel_nonneg_bv4 :
    ∀ x : BitVec 4, x.toNat % 2 = 1 → x * (x + (((x + 1#4) &&& 4#4) <<< 1)) = 1#4 := by
  decide

/-- Modular inverse identity modulo 16 used in the `eta ≥ 0` branch of Figure 13 (lines 587–588):
for every odd `f : BitVec 64`, `((f * (f + (((f + 1#64) &&& 4#64) <<< 1))) &&& 15#64) = 1#64`. -/
theorem odd_cancel_nonneg_mod16 {f : BitVec 64} (hf : f.toNat % 2 = 1) :
    ((f * (f + (((f + 1#64) &&& 4#64) <<< 1))) &&& 15#64) = 1#64 := by
  have htrunc : BitVec.setWidth 4 (f * (f + (((f + 1#64) &&& 4#64) <<< 1))) = 1#4 := by
    have hf4 : (BitVec.setWidth 4 f).toNat % 2 = 1 := by
      rw [BitVec.toNat_setWidth]; omega
    have h4 := odd_cancel_nonneg_bv4 (BitVec.setWidth 4 f) hf4
    have hmul : ∀ x y : BitVec 64,
        BitVec.setWidth 4 (x * y) = BitVec.setWidth 4 x * BitVec.setWidth 4 y := by
      intro x y; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_mul,
        BitVec.toNat_setWidth, BitVec.toNat_setWidth]
      have hdvd : 2 ^ 4 ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod]
    have hadd : ∀ x y : BitVec 64,
        BitVec.setWidth 4 (x + y) = BitVec.setWidth 4 x + BitVec.setWidth 4 y := by
      intro x y; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add,
        BitVec.toNat_setWidth, BitVec.toNat_setWidth]
      have hdvd : 2 ^ 4 ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]
    have hand : ∀ x y : BitVec 64,
        BitVec.setWidth 4 (x &&& y) = BitVec.setWidth 4 x &&& BitVec.setWidth 4 y := by
      intro x y; apply BitVec.eq_of_getLsbD_eq; intro k
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
      by_cases hk : k < 4 <;> simp [hk]
    have hsh : ∀ x : BitVec 64,
        BitVec.setWidth 4 (x <<< 1) = BitVec.setWidth 4 x <<< 1 := by
      intro x; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
        BitVec.toNat_setWidth, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      omega
    have hsw : BitVec.setWidth 4 (f * (f + (((f + 1#64) &&& 4#64) <<< 1))) =
        BitVec.setWidth 4 f * (BitVec.setWidth 4 f +
          (((BitVec.setWidth 4 f + 1#4) &&& 4#4) <<< 1)) := by
      rw [hmul, hadd, hsh, hand, hadd]
      rfl
    rw [hsw, h4]
  apply BitVec.eq_of_toNat_eq
  have h15 : (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 := by norm_num
  rw [BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod]
  have h := congrArg BitVec.toNat htrunc
  rw [BitVec.toNat_setWidth] at h
  exact h

private theorem mask_and_eq (limit cap : ℕ) (hlim1 : 1 ≤ limit) (hlim62 : limit ≤ 62)
    (hcap : cap ≤ 6) :
    ((BitVec.allOnes 64 >>> (64 - limit)) &&& BitVec.ofNat 64 (2 ^ cap - 1)) =
      BitVec.ofNat 64 (2 ^ min limit cap - 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  have hbit_pow : ∀ (m : ℕ), m ≤ 6 →
      (BitVec.ofNat 64 (2 ^ m - 1)).getLsbD k = decide (k < m) := by
    intro m hm
    rw [BitVec.getLsbD_ofNat]
    have hlt64 : 2 ^ m - 1 < 2 ^ 64 := by
      have : 2 ^ m ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hm
      omega
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hk : k < m
    · simp [hk, show k < 64 by omega]
    · simp [hk]
  rw [hbit_pow cap hcap, hbit_pow (min limit cap) (le_trans (Nat.min_le_right _ _) hcap)]
  by_cases hk : k < min limit cap
  · have h1 : 64 - limit + k < 64 := by omega
    have h2 : k < cap := by omega
    simp [hk, h1, h2]
  · by_cases hkc : k < cap
    · have h1 : ¬ (64 - limit + k < 64) := by omega
      simp [hk, h1]
    · simp [hk, hkc]

private theorem cancel_neg_bits {f g : BitVec 64} {k : ℕ} (hf : f.toNat % 2 = 1) (hk : k ≤ 6) :
    let m := BitVec.ofNat 64 (2 ^ k - 1)
    let w := (f * g * (f * f - 2#64)) &&& m
    w.toNat < 2 ^ k ∧
    (2 ^ k : ℤ) ∣ ((g.toNat : ℤ) + (w.toNat : ℤ) * (f.toNat : ℤ)) ∧
    ((g + f * w) &&& m) = 0#64 := by
  intro m w
  have hm_lt : 2 ^ k - 1 < 2 ^ 64 := by
    have : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hm_nat : m.toNat = 2 ^ k - 1 := by
    dsimp only [m]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt]
  have hw_nat : w.toNat = (f * g * (f * f - 2#64)).toNat % 2 ^ k := by
    dsimp only [w]
    rw [BitVec.toNat_and, hm_nat, Nat.and_two_pow_sub_one_eq_mod]
  have hw_lt : w.toNat < 2 ^ k := by
    rw [hw_nat]; exact Nat.mod_lt _ (by positivity)
  have h2k_dvd_64 : (2 ^ k : ℤ) ∣ (64 : ℤ) := by
    have : 2 ^ k ∣ 2 ^ 6 := Nat.pow_dvd_pow 2 hk
    exact_mod_cast this
  have h2k_dvd_264 : (2 ^ k : ℤ) ∣ (2 ^ 64 : ℤ) := by
    have : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
    exact_mod_cast this
  have hw_mod : (w.toNat : ℤ) ≡ (f.toNat : ℤ) * (g.toNat : ℤ) * ((f.toNat : ℤ) * (f.toNat : ℤ) - 2)
      [ZMOD (2 ^ k : ℤ)] := by
    have hbv : f * g * (f * f - 2#64) =
        BitVec.ofInt 64 ((f.toNat : ℤ) * (g.toNat : ℤ) * ((f.toNat : ℤ) * (f.toNat : ℤ) - 2)) := by
      rw [ofInt_mul, ofInt_mul, ofInt_sub, ofInt_mul, ofInt_toNat, ofInt_toNat]
      rfl
    have hmod64 : ((f * g * (f * f - 2#64)).toNat : ℤ) ≡
        (f.toNat : ℤ) * (g.toNat : ℤ) * ((f.toNat : ℤ) * (f.toNat : ℤ) - 2)
        [ZMOD (2 ^ 64 : ℤ)] := by
      rw [hbv, BitVec.toNat_ofInt]
      have hnn : 0 ≤ ((f.toNat : ℤ) * (g.toNat : ℤ) * ((f.toNat : ℤ) * (f.toNat : ℤ) - 2)) %
          ((2 ^ 64 : ℕ) : ℤ) := Int.emod_nonneg _ (by norm_num)
      rw [Int.toNat_of_nonneg hnn]
      exact Int.mod_modEq _ _
    have hmodk1 : (w.toNat : ℤ) ≡ ((f * g * (f * f - 2#64)).toNat : ℤ) [ZMOD (2 ^ k : ℤ)] := by
      rw [hw_nat]
      have : (((f * g * (f * f - 2#64)).toNat % 2 ^ k : ℕ) : ℤ) =
          ((f * g * (f * f - 2#64)).toNat : ℤ) % (2 ^ k : ℤ) := by norm_cast
      rw [this]
      exact Int.mod_modEq _ _
    exact hmodk1.trans (Int.ModEq.of_dvd h2k_dvd_264 hmod64)
  have hf_odd : Odd (f.toNat : ℤ) := Int.odd_iff.mpr (by omega)
  have h64 := odd_cancel_neg_mod64 hf_odd
  have hdvd : (2 ^ k : ℤ) ∣ ((g.toNat : ℤ) + (w.toNat : ℤ) * (f.toNat : ℤ)) := by
    have hcong : (g.toNat : ℤ) + (w.toNat : ℤ) * (f.toNat : ℤ) ≡
        (g.toNat : ℤ) * (1 + (f.toNat : ℤ) * ((f.toNat : ℤ) * ((f.toNat : ℤ) * (f.toNat : ℤ) - 2)))
        [ZMOD (2 ^ k : ℤ)] := by
      have h1 := Int.ModEq.add_left (g.toNat : ℤ) (Int.ModEq.mul_right (f.toNat : ℤ) hw_mod)
      convert h1 using 1
      ring
    have h0 : (2 ^ k : ℤ) ∣ ((g.toNat : ℤ) *
        (1 + (f.toNat : ℤ) * ((f.toNat : ℤ) * ((f.toNat : ℤ) * (f.toNat : ℤ) - 2)))) :=
      dvd_mul_of_dvd_right (dvd_trans h2k_dvd_64 h64) _
    exact (Int.ModEq.dvd_iff hcong).mpr h0
  refine ⟨hw_lt, hdvd, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, hm_nat, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_ofNat]
  have hnat_dvd : 2 ^ k ∣ (g.toNat + f.toNat * w.toNat) := by
    have hz : (2 ^ k : ℤ) ∣ ((g.toNat + f.toNat * w.toNat : ℕ) : ℤ) := by
      push_cast; rw [mul_comm]; exact hdvd
    exact_mod_cast hz
  have h2k_nat : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ h2k_nat, Nat.add_mod, Nat.mod_mod_of_dvd _ h2k_nat, ← Nat.add_mod]
  exact Nat.mod_eq_zero_of_dvd hnat_dvd

private theorem cancel_nonneg_bits {f g : BitVec 64} {k : ℕ} (hf : f.toNat % 2 = 1) (hk : k ≤ 4) :
    let m := BitVec.ofNat 64 (2 ^ k - 1)
    let w0 := f + (((f + 1#64) &&& 4#64) <<< 1)
    let w := (-w0 * g) &&& m
    w.toNat < 2 ^ k ∧
    (2 ^ k : ℤ) ∣ ((g.toNat : ℤ) + (w.toNat : ℤ) * (f.toNat : ℤ)) ∧
    ((g + f * w) &&& m) = 0#64 := by
  intro m w0 w
  have hm_lt : 2 ^ k - 1 < 2 ^ 64 := by
    have : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hm_nat : m.toNat = 2 ^ k - 1 := by
    dsimp only [m]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt]
  have hw_nat : w.toNat = (-w0 * g).toNat % 2 ^ k := by
    dsimp only [w]
    rw [BitVec.toNat_and, hm_nat, Nat.and_two_pow_sub_one_eq_mod]
  have hw_lt : w.toNat < 2 ^ k := by
    rw [hw_nat]; exact Nat.mod_lt _ (by positivity)
  have h16 := odd_cancel_nonneg_mod16 hf
  have h16_nat : (f * w0).toNat % 16 = 1 := by
    have h := congrArg BitVec.toNat h16
    have h15 : (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 := by norm_num
    rw [BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod] at h
    simpa [w0] using h
  have h2k_dvd_16 : (2 ^ k : ℤ) ∣ (16 : ℤ) := by
    have : 2 ^ k ∣ 2 ^ 4 := Nat.pow_dvd_pow 2 hk
    exact_mod_cast this
  have h2k_dvd_264 : (2 ^ k : ℤ) ∣ (2 ^ 64 : ℤ) := by
    have : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
    exact_mod_cast this
  have hfw0_mod : (f.toNat : ℤ) * (w0.toNat : ℤ) ≡ 1 [ZMOD (2 ^ k : ℤ)] := by
    have h1 : ((f * w0).toNat : ℤ) ≡ 1 [ZMOD 16] := by
      rw [Int.ModEq]; omega
    have h2 : ((f * w0).toNat : ℤ) ≡ (f.toNat : ℤ) * (w0.toNat : ℤ) [ZMOD (2 ^ 64 : ℤ)] := by
      rw [BitVec.toNat_mul]
      have : (((f.toNat * w0.toNat) % 2 ^ 64 : ℕ) : ℤ) =
          ((f.toNat : ℤ) * (w0.toNat : ℤ)) % (2 ^ 64 : ℤ) := by norm_cast
      rw [this]
      exact Int.mod_modEq _ _
    exact (Int.ModEq.of_dvd h2k_dvd_264 h2).symm.trans (Int.ModEq.of_dvd h2k_dvd_16 h1)
  have hw_mod : (w.toNat : ℤ) ≡ -(w0.toNat : ℤ) * (g.toNat : ℤ) [ZMOD (2 ^ k : ℤ)] := by
    have hbv : -w0 * g = BitVec.ofInt 64 (-(w0.toNat : ℤ) * (g.toNat : ℤ)) := by
      rw [ofInt_mul, ofInt_neg, ofInt_toNat, ofInt_toNat]
    have hmod64 : ((-w0 * g).toNat : ℤ) ≡ -(w0.toNat : ℤ) * (g.toNat : ℤ) [ZMOD (2 ^ 64 : ℤ)] := by
      rw [hbv, BitVec.toNat_ofInt]
      have hnn : 0 ≤ (-(w0.toNat : ℤ) * (g.toNat : ℤ)) % ((2 ^ 64 : ℕ) : ℤ) :=
        Int.emod_nonneg _ (by norm_num)
      rw [Int.toNat_of_nonneg hnn]
      exact Int.mod_modEq _ _
    have hmodk1 : (w.toNat : ℤ) ≡ ((-w0 * g).toNat : ℤ) [ZMOD (2 ^ k : ℤ)] := by
      rw [hw_nat]
      have : (((-w0 * g).toNat % 2 ^ k : ℕ) : ℤ) =
          ((-w0 * g).toNat : ℤ) % (2 ^ k : ℤ) := by norm_cast
      rw [this]
      exact Int.mod_modEq _ _
    exact hmodk1.trans (Int.ModEq.of_dvd h2k_dvd_264 hmod64)
  have hdvd : (2 ^ k : ℤ) ∣ ((g.toNat : ℤ) + (w.toNat : ℤ) * (f.toNat : ℤ)) := by
    have hcong : (g.toNat : ℤ) + (w.toNat : ℤ) * (f.toNat : ℤ) ≡
        (g.toNat : ℤ) * (1 - (f.toNat : ℤ) * (w0.toNat : ℤ)) [ZMOD (2 ^ k : ℤ)] := by
      have h1 := Int.ModEq.add_left (g.toNat : ℤ) (Int.ModEq.mul_right (f.toNat : ℤ) hw_mod)
      convert h1 using 1
      ring
    have hcong0 : (g.toNat : ℤ) * (1 - (f.toNat : ℤ) * (w0.toNat : ℤ)) ≡ 0 [ZMOD (2 ^ k : ℤ)] := by
      have hsub : 1 - (f.toNat : ℤ) * (w0.toNat : ℤ) ≡ 0 [ZMOD (2 ^ k : ℤ)] := by
        simpa using Int.ModEq.sub_left 1 hfw0_mod
      simpa using Int.ModEq.mul_left (g.toNat : ℤ) hsub
    have htot := hcong.trans hcong0
    exact (Int.ModEq.dvd_iff htot).mpr (dvd_zero _)
  refine ⟨hw_lt, hdvd, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, hm_nat, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_ofNat]
  have hnat_dvd : 2 ^ k ∣ (g.toNat + f.toNat * w.toNat) := by
    have hz : (2 ^ k : ℤ) ∣ ((g.toNat + f.toNat * w.toNat : ℕ) : ℤ) := by
      push_cast; rw [mul_comm]; exact hdvd
    exact_mod_cast hz
  have h2k_nat : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ h2k_nat, Nat.add_mod, Nat.mod_mod_of_dvd _ h2k_nat, ← Nat.add_mod]
  exact Nat.mod_eq_zero_of_dvd hnat_dvd

/-! ### Preservation of the Figure 9 Loop Invariant and `VERIFY_CHECK` Assertions -/

private theorem divsteps62Shift_preserves {st : DivstepState} {i j : ℕ} {s : Divsteps62State}
    (hinv : Divsteps62LoopInvAt st i j s) :
    ∃ (i' : ℕ) (f' g' : ℤ),
      i ≤ i' ∧ i' ≤ 62 ∧
      (divsteps62Shift s).rem = 62 - i' ∧
      f' ≡ (divstepN i' st).f [ZMOD (2 ^ (64 - i') : ℤ)] ∧
      g' ≡ (divstepN i' st).g [ZMOD (2 ^ (64 - i') : ℤ)] ∧
      (divsteps62Shift s).g = BitVec.ofInt 64 g' ∧
      (divsteps62Shift s).f = BitVec.ofInt 64 f' ∧
      (divsteps62Shift s).r = BitVec.ofInt 64 (transN i' st).r ∧
      (divsteps62Shift s).q = BitVec.ofInt 64 (transN i' st).q ∧
      (divsteps62Shift s).v = BitVec.ofInt 64 (transN i' st).v ∧
      (divsteps62Shift s).u = BitVec.ofInt 64 (transN i' st).u ∧
      (divsteps62Shift s).eta = BitVec.ofInt 64 (divstepN i' st).eta ∧
      (i' < 62 → Odd (divstepN i' st).g ∧ (divsteps62Shift s).g.toNat % 2 = 1) := by
  obtain ⟨u, v, f, g, hji, hi62, hu, hv, hfmod, hgmod, hrem, hsg, hsf, hsr, hsq, hsv, hsu,
    heta⟩ := hinv
  set zeros := ctz64 (s.g ||| (BitVec.allOnes 64 <<< s.rem))
  have hrem_lt64 : s.rem < 64 := by omega
  have hzeros_le : zeros ≤ s.rem := ctz64_or_sentinel_le s.g hrem_lt64
  have hj_le_zeros : j ≤ zeros := by
    by_contra hlt
    have hlt' : zeros < j := by omega
    have hlt_rem : zeros < s.rem := by omega
    have hbit : s.g.getLsbD zeros = true := getLsbD_ctz64_or_sentinel_of_lt s.g hrem_lt64 hlt_rem
    have hfalse : s.g.getLsbD zeros = false := by
      rw [hsg, ofInt_shiftLeft, BitVec.getLsbD_shiftLeft]
      simp [hlt']
    simp [hfalse] at hbit
  set z : ℕ := zeros - j
  have hzeros_eq : zeros = j + z := by omega
  have hz_le : z ≤ 62 - i := by omega
  have hdvd_g2j : (2 ^ zeros : ℤ) ∣ (g * 2 ^ j) := by
    apply dvd_of_forall_getLsbD_false (by omega)
    intro b hb
    rw [← hsg]
    exact getLsbD_of_lt_ctz64_or_sentinel s.g hb
  have hdvd_gz : (2 ^ z : ℤ) ∣ g := by
    rcases hdvd_g2j with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hpow : (2 ^ zeros : ℤ) = (2 ^ z : ℤ) * (2 ^ j : ℤ) := by
      rw [hzeros_eq, pow_add]; ring
    rw [hpow] at hc
    have hpos : (0 : ℤ) < 2 ^ j := by positivity
    nlinarith
  have hdvd_stz : (2 ^ z : ℤ) ∣ (divstepN i st).g := by
    have h2z_dvd : (2 ^ z : ℤ) ∣ (2 ^ (64 - i) : ℤ) := by
      have : 2 ^ z ∣ 2 ^ (64 - i) := Nat.pow_dvd_pow 2 (by omega)
      exact_mod_cast this
    have hmod_z : g ≡ (divstepN i st).g [ZMOD (2 ^ z : ℤ)] := Int.ModEq.of_dvd h2z_dvd hgmod
    exact (Int.ModEq.dvd_iff hmod_z).mp hdvd_gz
  obtain ⟨hstep_z, htrans_z⟩ := divstepN_of_dvd_g z hdvd_stz
  set i' : ℕ := i + z
  have hi'62 : i' ≤ 62 := by omega
  have hdiv_eq : divstepN i' st =
      ⟨(divstepN i st).delta + z, (divstepN i st).f, (divstepN i st).g / 2 ^ z⟩ := by
    rw [show i' = i + z from rfl, divstepN_add, hstep_z]
  have htr_eq : transN i' st = Trans2x2.mul ⟨2 ^ z, 0, 0, 1⟩ (transN i st) := by
    rw [show i' = i + z from rfl, transN_add, htrans_z]
  set g' : ℤ := ((s.g >>> zeros).toNat : ℤ)
  have hg'_mod : g' ≡ (divstepN i' st).g [ZMOD (2 ^ (64 - i') : ℤ)] := by
    have h1 := ushiftRight_ofInt_modEq (x := g * 2 ^ j) (n := zeros) (by omega) hdvd_g2j
    rw [← hsg] at h1
    have hdiv_g : g * 2 ^ j / (2 ^ zeros : ℤ) = g / (2 ^ z : ℤ) := by
      rcases hdvd_gz with ⟨c, rfl⟩
      have hpow : (2 ^ zeros : ℤ) = (2 ^ j : ℤ) * (2 ^ z : ℤ) := by
        rw [hzeros_eq, pow_add]
      have h1' : (2 ^ z * c) * 2 ^ j / (2 ^ zeros : ℤ) = c := by
        rw [hpow, show (2 ^ z * c) * 2 ^ j = (2 ^ j * 2 ^ z) * c by ring]
        exact Int.mul_ediv_cancel_left c (by positivity)
      have h2' : 2 ^ z * c / (2 ^ z : ℤ) = c := Int.mul_ediv_cancel_left c (by positivity)
      rw [h1', h2']
    rw [hdiv_g] at h1
    have hsub_dvd : (2 ^ (64 - i') : ℤ) ∣ (2 ^ (64 - zeros) : ℤ) := by
      have : 2 ^ (64 - i') ∣ 2 ^ (64 - zeros) := Nat.pow_dvd_pow 2 (by omega)
      exact_mod_cast this
    have h1' : g' ≡ g / (2 ^ z : ℤ) [ZMOD (2 ^ (64 - i') : ℤ)] := Int.ModEq.of_dvd hsub_dvd h1
    have h2 : g / (2 ^ z : ℤ) ≡ (divstepN i st).g / (2 ^ z : ℤ) [ZMOD (2 ^ (64 - i') : ℤ)] := by
      rcases hdvd_gz with ⟨c1, hc1⟩
      rcases hdvd_stz with ⟨c2, hc2⟩
      rw [hc1, hc2, Int.mul_ediv_cancel_left c1 (by positivity),
        Int.mul_ediv_cancel_left c2 (by positivity), Int.modEq_iff_dvd]
      rw [hc1, hc2, Int.modEq_iff_dvd] at hgmod
      rcases hgmod with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hpow : (2 ^ (64 - i) : ℤ) = (2 ^ z : ℤ) * (2 ^ (64 - i') : ℤ) := by
        have : 64 - i = z + (64 - i') := by omega
        rw [this, pow_add]
      rw [hpow] at hq
      have hpos : (0 : ℤ) < 2 ^ z := by positivity
      nlinarith
    rw [hdiv_eq]
    exact h1'.trans h2
  have hf'_mod : f ≡ (divstepN i' st).f [ZMOD (2 ^ (64 - i') : ℤ)] := by
    rw [hdiv_eq]
    have hdvd_f : (2 ^ (64 - i') : ℤ) ∣ (2 ^ (64 - i) : ℤ) := by
      have : 2 ^ (64 - i') ∣ 2 ^ (64 - i) := Nat.pow_dvd_pow 2 (by omega)
      exact_mod_cast this
    exact Int.ModEq.of_dvd hdvd_f hfmod
  have hs1_u : (divsteps62Shift s).u = BitVec.ofInt 64 (transN i' st).u := by
    dsimp only [divsteps62Shift]
    rw [hsu, ← ofInt_shiftLeft, htr_eq]
    simp only [Trans2x2.mul_u, zero_mul, add_zero, hu]
    congr 1
    change u * 2 ^ zeros = 2 ^ z * (u * 2 ^ j)
    rw [hzeros_eq, pow_add]; ring
  have hs1_v : (divsteps62Shift s).v = BitVec.ofInt 64 (transN i' st).v := by
    dsimp only [divsteps62Shift]
    rw [hsv, ← ofInt_shiftLeft, htr_eq]
    simp only [Trans2x2.mul_v, zero_mul, add_zero, hv]
    congr 1
    change v * 2 ^ zeros = 2 ^ z * (v * 2 ^ j)
    rw [hzeros_eq, pow_add]; ring
  have hs1_q : (divsteps62Shift s).q = BitVec.ofInt 64 (transN i' st).q := by
    dsimp only [divsteps62Shift]
    rw [hsq, htr_eq]; simp
  have hs1_r : (divsteps62Shift s).r = BitVec.ofInt 64 (transN i' st).r := by
    dsimp only [divsteps62Shift]
    rw [hsr, htr_eq]; simp
  have hs1_eta : (divsteps62Shift s).eta = BitVec.ofInt 64 (divstepN i' st).eta := by
    dsimp only [divsteps62Shift]
    rw [heta, ← ofInt_ofNat, ← ofInt_sub, hdiv_eq]
    simp only [DivstepState.eta_eq]
    congr 1
    have : (zeros : ℤ) = (j : ℤ) + (z : ℤ) := by exact_mod_cast hzeros_eq
    linarith
  have hs1_g : (divsteps62Shift s).g = BitVec.ofInt 64 g' := by
    dsimp only [divsteps62Shift, g']
    exact (ofInt_toNat _).symm
  refine ⟨i', f, g', by omega, hi'62, by dsimp only [divsteps62Shift]; omega, hf'_mod, hg'_mod,
    hs1_g, hsf, hs1_r, hs1_q, hs1_v, hs1_u, hs1_eta, ?_⟩
  intro hi'_lt
  have hzeros_lt : zeros < s.rem := by omega
  have hbit : s.g.getLsbD zeros = true := getLsbD_ctz64_or_sentinel_of_lt s.g hrem_lt64 hzeros_lt
  have hbit0 : (divsteps62Shift s).g.getLsbD 0 = true := by
    dsimp only [divsteps62Shift]
    rw [BitVec.getLsbD_ushiftRight, add_zero]
    exact hbit
  have hg'_mod2 : (divsteps62Shift s).g.toNat % 2 = 1 := by
    have htb : ((divsteps62Shift s).g.toNat).testBit 0 = true := hbit0
    rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod,
      bne_iff_ne, ne_eq] at htb
    omega
  have h2dvd : (2 : ℤ) ∣ (2 ^ (64 - i') : ℤ) := ⟨2 ^ (63 - i'), by
    have : 64 - i' = 1 + (63 - i') := by omega
    rw [this, pow_add, pow_one]⟩
  have hg_mod2 : g' ≡ (divstepN i' st).g [ZMOD 2] := Int.ModEq.of_dvd h2dvd hg'_mod
  have hodd_st : Odd (divstepN i' st).g := by
    rw [Int.odd_iff]
    have h1 : g' % 2 = (divstepN i' st).g % 2 := hg_mod2
    dsimp only [g'] at h1
    have h2 : ((s.g >>> zeros).toNat : ℤ) % 2 = 1 := by exact_mod_cast hg'_mod2
    omega
  exact ⟨hodd_st, hg'_mod2⟩

/-- Verification of the five loop-body `VERIFY_CHECK` assertions in Figure 13 (lines 555–560):
oddness of `f` and `g`, matrix-vector identities modulo `2^64`, and `-745 ≤ eta ≤ 745`. -/
theorem divsteps62_verify_checks {st : DivstepState} {s : Divsteps62State}
    (hf0 : Odd st.f) (heta0 : |st.eta| ≤ 683)
    (hinv : Divsteps62LoopInv st s) (hrem_pos : 0 < (divsteps62Shift s).rem) :
    let s1 := divsteps62Shift s
    let f0 := BitVec.ofInt 64 st.f
    let g0 := BitVec.ofInt 64 st.g
    (s1.f &&& 1#64) = 1#64 ∧
    (s1.g &&& 1#64) = 1#64 ∧
    s1.u * f0 + s1.v * g0 = s1.f <<< (62 - s1.rem) ∧
    s1.q * f0 + s1.r * g0 = s1.g <<< (62 - s1.rem) ∧
    -745 ≤ s1.eta.toInt ∧ s1.eta.toInt ≤ 745 := by
  obtain ⟨i, j, hinvAt⟩ := hinv
  obtain ⟨i', f', g', _, hi'62, hrem', hfmod', hgmod', hsg', hsf', hsr', hsq', hsv', hsu',
    heta', hodd'⟩ := divsteps62Shift_preserves hinvAt
  have hi'_lt : i' < 62 := by omega
  obtain ⟨_, hg_odd_nat⟩ := hodd' hi'_lt
  have hf_odd_st : Odd (divstepN i' st).f := divstepN_odd_f i' hf0
  have hf_odd_nat : (divsteps62Shift s).f.toNat % 2 = 1 := by
    have h2dvd : (2 : ℤ) ∣ (2 ^ (64 - i') : ℤ) := ⟨2 ^ (63 - i'), by
      have : 64 - i' = 1 + (63 - i') := by omega
      rw [this, pow_add, pow_one]⟩
    have hf2 : f' ≡ (divstepN i' st).f [ZMOD 2] := Int.ModEq.of_dvd h2dvd hfmod'
    have hf1 : f' % 2 = 1 := by
      have h1 : f' % 2 = (divstepN i' st).f % 2 := hf2
      have h2 := Int.odd_iff.mp hf_odd_st
      omega
    rw [hsf', BitVec.toNat_ofInt]
    omega
  have hbit1 : ∀ x : BitVec 64, x.toNat % 2 = 1 → (x &&& 1#64) = 1#64 := by
    intro x hx
    apply BitVec.eq_of_toNat_eq
    have h1 : (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 := rfl
    rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod]
    exact hx
  obtain ⟨happ_f, happ_g⟩ := transN_apply i' hf0
  have h62sub : 62 - (divsteps62Shift s).rem = i' := by omega
  have heta_bnd : |(divstepN i' st).eta| ≤ 745 := by
    have h := divstepN_eta_abs_le i' st
    linarith [show (i' : ℤ) ≤ 62 by exact_mod_cast hi'62]
  have heta_toInt : (divsteps62Shift s).eta.toInt = (divstepN i' st).eta := by
    rw [heta']
    rw [abs_le] at heta_bnd
    exact toInt_ofInt_eq (by linarith) (by linarith)
  refine ⟨hbit1 _ hf_odd_nat, hbit1 _ hg_odd_nat, ?_, ?_, ?_, ?_⟩
  · rw [h62sub, hsu', hsv', hsf', ← ofInt_mul, ← ofInt_mul, ← ofInt_add, ← ofInt_shiftLeft, happ_f]
    apply ofInt_eq_of_modEq
    rw [Int.modEq_iff_dvd] at hfmod' ⊢
    rcases hfmod' with ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    have hpow : (2 ^ i' : ℤ) * (2 ^ (64 - i') : ℤ) = (2 ^ 64 : ℤ) := by
      rw [← pow_add]; congr 1; omega
    calc f' * 2 ^ i' - 2 ^ i' * (divstepN i' st).f
        = -(2 ^ i' * ((divstepN i' st).f - f')) := by ring
      _ = -(2 ^ i' * (2 ^ (64 - i') * c)) := by rw [hc]
      _ = 2 ^ 64 * (-c) := by rw [← mul_assoc, hpow]; ring
  · rw [h62sub, hsq', hsr', hsg', ← ofInt_mul, ← ofInt_mul, ← ofInt_add, ← ofInt_shiftLeft, happ_g]
    apply ofInt_eq_of_modEq
    rw [Int.modEq_iff_dvd] at hgmod' ⊢
    rcases hgmod' with ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    have hpow : (2 ^ i' : ℤ) * (2 ^ (64 - i') : ℤ) = (2 ^ 64 : ℤ) := by
      rw [← pow_add]; congr 1; omega
    calc g' * 2 ^ i' - 2 ^ i' * (divstepN i' st).g
        = -(2 ^ i' * ((divstepN i' st).g - g')) := by ring
      _ = -(2 ^ i' * (2 ^ (64 - i') * c)) := by rw [hc]
      _ = 2 ^ 64 * (-c) := by rw [← mul_assoc, hpow]; ring
  · rw [heta_toInt]; exact (abs_le.mp heta_bnd).1
  · rw [heta_toInt]; exact (abs_le.mp heta_bnd).2

private theorem divsteps62Cancel_preserves_neg {st : DivstepState} {s1 : Divsteps62State}
    {i' : ℕ} {f' g' : ℤ}
    (hf0 : Odd st.f) (heta0 : |st.eta| ≤ 683)
    (hi'_lt : i' < 62) (hrem' : s1.rem = 62 - i')
    (hfmod' : f' ≡ (divstepN i' st).f [ZMOD (2 ^ (64 - i') : ℤ)])
    (hgmod' : g' ≡ (divstepN i' st).g [ZMOD (2 ^ (64 - i') : ℤ)])
    (hsg' : s1.g = BitVec.ofInt 64 g') (hsf' : s1.f = BitVec.ofInt 64 f')
    (hsr' : s1.r = BitVec.ofInt 64 (transN i' st).r)
    (hsq' : s1.q = BitVec.ofInt 64 (transN i' st).q)
    (hsv' : s1.v = BitVec.ofInt 64 (transN i' st).v)
    (hsu' : s1.u = BitVec.ofInt 64 (transN i' st).u)
    (heta' : s1.eta = BitVec.ofInt 64 (divstepN i' st).eta)
    (hodd_st : Odd (divstepN i' st).g) (hg_odd_nat : s1.g.toNat % 2 = 1)
    (hneg : s1.eta.toInt < 0) :
    ∃ (i'' j'' : ℕ), i' < i'' ∧ i'' ≤ 62 ∧
      Divsteps62LoopInvAt st i'' j'' (divsteps62Cancel s1) := by
  have hf_odd_st : Odd (divstepN i' st).f := divstepN_odd_f i' hf0
  have heta_bnd : |(divstepN i' st).eta| ≤ 745 := by
    have h := divstepN_eta_abs_le i' st
    linarith [show (i' : ℤ) ≤ 62 by omega]
  have heta_toInt : s1.eta.toInt = (divstepN i' st).eta := by
    rw [heta']
    rw [abs_le] at heta_bnd
    exact toInt_ofInt_eq (by linarith) (by linarith)
  have hd_pos : 0 < (divstepN i' st).delta := by
    have : (divstepN i' st).eta < 0 := heta_toInt ▸ hneg
    rw [DivstepState.eta_eq] at this; omega
  have hneg_eta : (-s1.eta).toInt = (divstepN i' st).delta := by
    rw [heta', ← ofInt_neg, DivstepState.eta_eq, neg_neg]
    rw [abs_le, DivstepState.eta_eq] at heta_bnd
    exact toInt_ofInt_eq (by linarith) (by linarith)
  set limit : ℕ := min ((-s1.eta).toInt.toNat + 1) s1.rem
  have hlim1 : 1 ≤ limit := by omega
  have hlim62 : limit ≤ 62 := by omega
  set k : ℕ := min limit 6
  have hk1 : 1 ≤ k := by omega
  have hk6 : k ≤ 6 := Nat.min_le_right _ _
  have hk_rem : k ≤ 62 - i' := by omega
  have hkd : (k : ℤ) ≤ (divstepN i' st).delta + 1 := by
    have h1 : k ≤ limit := Nat.min_le_left _ _
    have h2 : limit ≤ (-s1.eta).toInt.toNat + 1 := Nat.min_le_left _ _
    rw [hneg_eta] at h2
    omega
  have hm_eq : ((BitVec.allOnes 64 >>> (64 - limit)) &&& 63#64) =
      BitVec.ofNat 64 (2 ^ k - 1) :=
    mask_and_eq limit 6 hlim1 hlim62 le_rfl
  set wBV : BitVec 64 := (s1.g * (-s1.f) * (s1.g * s1.g - 2#64)) &&& BitVec.ofNat 64 (2 ^ k - 1)
  obtain ⟨hw_lt, hw_dvd_nat, _⟩ := cancel_neg_bits (f := s1.g) (g := -s1.f) hg_odd_nat hk6
  set w : ℤ := (wBV.toNat : ℤ)
  have hw0 : 0 ≤ w := Int.natCast_nonneg _
  have hw1 : w < (2 ^ k : ℤ) := by
    have hcast : (wBV.toNat : ℤ) < ((2 ^ k : ℕ) : ℤ) := Nat.cast_lt.mpr hw_lt
    simpa [w] using hcast
  have hcancel_eq : divsteps62Cancel s1 =
      ⟨-s1.eta, s1.g, -s1.f + s1.g * wBV, s1.q, s1.r,
       -s1.u + s1.q * wBV, -s1.v + s1.r * wBV, s1.rem⟩ := by
    unfold divsteps62Cancel
    simp only [hneg, ↓reduceIte]
    change Divsteps62State.mk (-s1.eta) s1.g
      (-s1.f + s1.g * ((s1.g * -s1.f * (s1.g * s1.g - 2#64)) &&&
        ((BitVec.allOnes 64 >>> (64 - limit)) &&& 63#64)))
      s1.q s1.r
      (-s1.u + s1.q * ((s1.g * -s1.f * (s1.g * s1.g - 2#64)) &&&
        ((BitVec.allOnes 64 >>> (64 - limit)) &&& 63#64)))
      (-s1.v + s1.r * ((s1.g * -s1.f * (s1.g * s1.g - 2#64)) &&&
        ((BitVec.allOnes 64 >>> (64 - limit)) &&& 63#64)))
      s1.rem = _
    rw [hm_eq]
  have h2k_dvd_rem : (2 ^ k : ℤ) ∣ (2 ^ (64 - i') : ℤ) := by
    have : 2 ^ k ∣ 2 ^ (64 - i') := Nat.pow_dvd_pow 2 (by omega)
    exact_mod_cast this
  have hnegf_mod : ((-s1.f).toNat : ℤ) ≡ -(divstepN i' st).f [ZMOD (2 ^ (64 - i') : ℤ)] := by
    have h1 : (-s1.f) = BitVec.ofInt 64 (-f') := by rw [hsf', ofInt_neg]
    have h2 : ((-s1.f).toNat : ℤ) ≡ -f' [ZMOD (2 ^ 64 : ℤ)] := by
      rw [h1, BitVec.toNat_ofInt]
      have hnn : 0 ≤ (-f') % ((2 ^ 64 : ℕ) : ℤ) := Int.emod_nonneg _ (by norm_num)
      rw [Int.toNat_of_nonneg hnn]
      exact Int.mod_modEq _ _
    have h3 : (2 ^ (64 - i') : ℤ) ∣ (2 ^ 64 : ℤ) := by
      have : 2 ^ (64 - i') ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      exact_mod_cast this
    exact (Int.ModEq.of_dvd h3 h2).trans hfmod'.neg
  have hsg_mod : (s1.g.toNat : ℤ) ≡ (divstepN i' st).g [ZMOD (2 ^ (64 - i') : ℤ)] := by
    have h2 : (s1.g.toNat : ℤ) ≡ g' [ZMOD (2 ^ 64 : ℤ)] := by
      rw [hsg', BitVec.toNat_ofInt]
      have hnn : 0 ≤ g' % ((2 ^ 64 : ℕ) : ℤ) := Int.emod_nonneg _ (by norm_num)
      rw [Int.toNat_of_nonneg hnn]
      exact Int.mod_modEq _ _
    have h3 : (2 ^ (64 - i') : ℤ) ∣ (2 ^ 64 : ℤ) := by
      have : 2 ^ (64 - i') ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      exact_mod_cast this
    exact (Int.ModEq.of_dvd h3 h2).trans hgmod'
  have hcomb_mod : ((-s1.f).toNat : ℤ) + w * (s1.g.toNat : ℤ) ≡
      -(divstepN i' st).f + w * (divstepN i' st).g [ZMOD (2 ^ (64 - i') : ℤ)] :=
    hnegf_mod.add (Int.ModEq.mul_left w hsg_mod)
  have hdvd_st : (2 ^ k : ℤ) ∣ (-(divstepN i' st).f + w * (divstepN i' st).g) := by
    have hmodk := Int.ModEq.of_dvd h2k_dvd_rem hcomb_mod
    exact (Int.ModEq.dvd_iff hmodk).mp hw_dvd_nat
  obtain ⟨hdel_b, hf_b, hg_b, htr_b⟩ := divstepN_pos_odd_batch hf_odd_st hodd_st hd_pos
    hk1 hkd hw0 hw1 hdvd_st
  set i'' : ℕ := i' + k
  have hi''62 : i'' ≤ 62 := by omega
  have hdiv_d : (divstepN i'' st).delta = (k : ℤ) - (divstepN i' st).delta := by
    rw [show i'' = i' + k from rfl, divstepN_add]; exact hdel_b
  have hdiv_f : (divstepN i'' st).f = (divstepN i' st).g := by
    rw [show i'' = i' + k from rfl, divstepN_add]; exact hf_b
  have hdiv_g : 2 ^ k * (divstepN i'' st).g = -(divstepN i' st).f + w * (divstepN i' st).g := by
    rw [show i'' = i' + k from rfl, divstepN_add]; exact hg_b
  have htr_new : transN i'' st = Trans2x2.mul ⟨0, 2 ^ k, -1, w⟩ (transN i' st) := by
    rw [show i'' = i' + k from rfl, transN_add, htr_b]
  set g'' : ℤ := (((-s1.f).toNat : ℤ) + w * (s1.g.toNat : ℤ)) / (2 ^ k : ℤ)
  have hg''_mul : g'' * 2 ^ k = ((-s1.f).toNat : ℤ) + w * (s1.g.toNat : ℤ) := by
    rcases hw_dvd_nat with ⟨c, hc⟩
    have : g'' = c := by dsimp only [g'']; rw [hc]; exact Int.mul_ediv_cancel_left c (by positivity)
    rw [this, hc]; ring
  have hg''_mod : g'' ≡ (divstepN i'' st).g [ZMOD (2 ^ (64 - i'') : ℤ)] := by
    rw [Int.modEq_iff_dvd] at hcomb_mod ⊢
    rcases hcomb_mod with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hpow : (2 ^ (64 - i') : ℤ) = (2 ^ k : ℤ) * (2 ^ (64 - i'') : ℤ) := by
      have : 64 - i' = k + (64 - i'') := by omega
      rw [this, pow_add]
    rw [hpow, ← hdiv_g, ← hg''_mul] at hc
    apply mul_left_cancel₀ (by positivity : (2 ^ k : ℤ) ≠ 0)
    calc (2 ^ k : ℤ) * ((divstepN i'' st).g - g'')
        = 2 ^ k * (divstepN i'' st).g - g'' * 2 ^ k := by ring
      _ = (2 ^ k : ℤ) * (2 ^ (64 - i'')) * c := hc
      _ = (2 ^ k : ℤ) * ((2 ^ (64 - i'')) * c) := by ring
  have hf''_mod : g' ≡ (divstepN i'' st).f [ZMOD (2 ^ (64 - i'') : ℤ)] := by
    rw [hdiv_f]
    have hdvd_f : (2 ^ (64 - i'') : ℤ) ∣ (2 ^ (64 - i') : ℤ) := by
      have : 2 ^ (64 - i'') ∣ 2 ^ (64 - i') := Nat.pow_dvd_pow 2 (by omega)
      exact_mod_cast this
    exact Int.ModEq.of_dvd hdvd_f hgmod'
  refine ⟨i'', k, by omega, hi''62,
    (transN i' st).q, (transN i' st).r, g', g'', by omega, hi''62,
    ?_, ?_, hf''_mod, hg''_mod, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htr_new]; simp [mul_comm]
  · rw [htr_new]; simp [mul_comm]
  · rw [hcancel_eq]; dsimp only; omega
  · rw [hcancel_eq]; dsimp only
    rw [hg''_mul, ofInt_add, ofInt_mul, ofInt_toNat, ofInt_toNat, ofInt_toNat, BitVec.mul_comm wBV]
  · rw [hcancel_eq]; exact hsg'
  · rw [hcancel_eq, htr_new]; dsimp only
    simp only [Trans2x2.mul_r, neg_one_mul]
    rw [ofInt_add, ofInt_neg, ofInt_mul, ← hsv', ← hsr', ofInt_toNat, BitVec.mul_comm wBV]
  · rw [hcancel_eq, htr_new]; dsimp only
    simp only [Trans2x2.mul_q, neg_one_mul]
    rw [ofInt_add, ofInt_neg, ofInt_mul, ← hsu', ← hsq', ofInt_toNat, BitVec.mul_comm wBV]
  · rw [hcancel_eq]; exact hsr'
  · rw [hcancel_eq]; exact hsq'
  · rw [hcancel_eq]; dsimp only
    rw [heta', ← ofInt_neg, DivstepState.eta_eq, DivstepState.eta_eq, hdiv_d]
    congr 1; ring

private theorem divsteps62Cancel_preserves_nonneg {st : DivstepState} {s1 : Divsteps62State}
    {i' : ℕ} {f' g' : ℤ}
    (hf0 : Odd st.f) (heta0 : |st.eta| ≤ 683)
    (hi'_lt : i' < 62) (hrem' : s1.rem = 62 - i')
    (hfmod' : f' ≡ (divstepN i' st).f [ZMOD (2 ^ (64 - i') : ℤ)])
    (hgmod' : g' ≡ (divstepN i' st).g [ZMOD (2 ^ (64 - i') : ℤ)])
    (hsg' : s1.g = BitVec.ofInt 64 g') (hsf' : s1.f = BitVec.ofInt 64 f')
    (hsr' : s1.r = BitVec.ofInt 64 (transN i' st).r)
    (hsq' : s1.q = BitVec.ofInt 64 (transN i' st).q)
    (hsv' : s1.v = BitVec.ofInt 64 (transN i' st).v)
    (hsu' : s1.u = BitVec.ofInt 64 (transN i' st).u)
    (heta' : s1.eta = BitVec.ofInt 64 (divstepN i' st).eta)
    (hneg : ¬ s1.eta.toInt < 0) :
    ∃ (i'' j'' : ℕ), i' < i'' ∧ i'' ≤ 62 ∧
      Divsteps62LoopInvAt st i'' j'' (divsteps62Cancel s1) := by
  have hf_odd_st : Odd (divstepN i' st).f := divstepN_odd_f i' hf0
  have hf_odd_nat : s1.f.toNat % 2 = 1 := by
    have h2dvd : (2 : ℤ) ∣ (2 ^ (64 - i') : ℤ) := ⟨2 ^ (63 - i'), by
      have : 64 - i' = 1 + (63 - i') := by omega
      rw [this, pow_add, pow_one]⟩
    have hf2 : f' ≡ (divstepN i' st).f [ZMOD 2] := Int.ModEq.of_dvd h2dvd hfmod'
    have hf1 : f' % 2 = 1 := by
      have h1 : f' % 2 = (divstepN i' st).f % 2 := hf2
      have h2 := Int.odd_iff.mp hf_odd_st
      omega
    rw [hsf', BitVec.toNat_ofInt]
    omega
  have heta_bnd : |(divstepN i' st).eta| ≤ 745 := by
    have h := divstepN_eta_abs_le i' st
    linarith [show (i' : ℤ) ≤ 62 by omega]
  have heta_toInt : s1.eta.toInt = (divstepN i' st).eta := by
    rw [heta']
    rw [abs_le] at heta_bnd
    exact toInt_ofInt_eq (by linarith) (by linarith)
  have heta_nn : 0 ≤ (divstepN i' st).eta := by
    have : 0 ≤ s1.eta.toInt := by omega
    rwa [heta_toInt] at this
  set limit : ℕ := min (s1.eta.toInt.toNat + 1) s1.rem
  have hlim1 : 1 ≤ limit := by omega
  have hlim62 : limit ≤ 62 := by omega
  set k : ℕ := min limit 4
  have hk1 : 1 ≤ k := by omega
  have hk4 : k ≤ 4 := Nat.min_le_right _ _
  have hk_rem : k ≤ 62 - i' := by omega
  have hdk : (divstepN i' st).delta + (k : ℤ) ≤ 1 := by
    have h1 : k ≤ limit := Nat.min_le_left _ _
    have h2 : limit ≤ s1.eta.toInt.toNat + 1 := Nat.min_le_left _ _
    rw [heta_toInt] at h2
    rw [DivstepState.eta_eq] at h2 heta_nn
    omega
  have hm_eq : ((BitVec.allOnes 64 >>> (64 - limit)) &&& 15#64) =
      BitVec.ofNat 64 (2 ^ k - 1) :=
    mask_and_eq limit 4 hlim1 hlim62 (by omega)
  set w0 : BitVec 64 := s1.f + (((s1.f + 1#64) &&& 4#64) <<< 1)
  set wBV : BitVec 64 := (-w0 * s1.g) &&& BitVec.ofNat 64 (2 ^ k - 1)
  obtain ⟨hw_lt, hw_dvd_nat, _⟩ := cancel_nonneg_bits (f := s1.f) (g := s1.g) hf_odd_nat hk4
  set w : ℤ := (wBV.toNat : ℤ)
  have hw0 : 0 ≤ w := Int.natCast_nonneg _
  have hw1 : w < (2 ^ k : ℤ) := by
    have hcast : (wBV.toNat : ℤ) < ((2 ^ k : ℕ) : ℤ) := Nat.cast_lt.mpr hw_lt
    simpa [w] using hcast
  have hcancel_eq : divsteps62Cancel s1 =
      ⟨s1.eta, s1.f, s1.g + s1.f * wBV, s1.u, s1.v,
       s1.q + s1.u * wBV, s1.r + s1.v * wBV, s1.rem⟩ := by
    unfold divsteps62Cancel
    simp only [hneg, ↓reduceIte]
    change Divsteps62State.mk s1.eta s1.f
      (s1.g + s1.f * ((-w0 * s1.g) &&& ((BitVec.allOnes 64 >>> (64 - limit)) &&& 15#64)))
      s1.u s1.v
      (s1.q + s1.u * ((-w0 * s1.g) &&& ((BitVec.allOnes 64 >>> (64 - limit)) &&& 15#64)))
      (s1.r + s1.v * ((-w0 * s1.g) &&& ((BitVec.allOnes 64 >>> (64 - limit)) &&& 15#64)))
      s1.rem = _
    rw [hm_eq]
  have h2k_dvd_rem : (2 ^ k : ℤ) ∣ (2 ^ (64 - i') : ℤ) := by
    have : 2 ^ k ∣ 2 ^ (64 - i') := Nat.pow_dvd_pow 2 (by omega)
    exact_mod_cast this
  have hsf_mod : (s1.f.toNat : ℤ) ≡ (divstepN i' st).f [ZMOD (2 ^ (64 - i') : ℤ)] := by
    have h2 : (s1.f.toNat : ℤ) ≡ f' [ZMOD (2 ^ 64 : ℤ)] := by
      rw [hsf', BitVec.toNat_ofInt]
      have hnn : 0 ≤ f' % ((2 ^ 64 : ℕ) : ℤ) := Int.emod_nonneg _ (by norm_num)
      rw [Int.toNat_of_nonneg hnn]
      exact Int.mod_modEq _ _
    have h3 : (2 ^ (64 - i') : ℤ) ∣ (2 ^ 64 : ℤ) := by
      have : 2 ^ (64 - i') ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      exact_mod_cast this
    exact (Int.ModEq.of_dvd h3 h2).trans hfmod'
  have hsg_mod : (s1.g.toNat : ℤ) ≡ (divstepN i' st).g [ZMOD (2 ^ (64 - i') : ℤ)] := by
    have h2 : (s1.g.toNat : ℤ) ≡ g' [ZMOD (2 ^ 64 : ℤ)] := by
      rw [hsg', BitVec.toNat_ofInt]
      have hnn : 0 ≤ g' % ((2 ^ 64 : ℕ) : ℤ) := Int.emod_nonneg _ (by norm_num)
      rw [Int.toNat_of_nonneg hnn]
      exact Int.mod_modEq _ _
    have h3 : (2 ^ (64 - i') : ℤ) ∣ (2 ^ 64 : ℤ) := by
      have : 2 ^ (64 - i') ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      exact_mod_cast this
    exact (Int.ModEq.of_dvd h3 h2).trans hgmod'
  have hcomb_mod : (s1.g.toNat : ℤ) + w * (s1.f.toNat : ℤ) ≡
      (divstepN i' st).g + w * (divstepN i' st).f [ZMOD (2 ^ (64 - i') : ℤ)] :=
    hsg_mod.add (Int.ModEq.mul_left w hsf_mod)
  have hdvd_st : (2 ^ k : ℤ) ∣ ((divstepN i' st).g + w * (divstepN i' st).f) := by
    have hmodk := Int.ModEq.of_dvd h2k_dvd_rem hcomb_mod
    exact (Int.ModEq.dvd_iff hmodk).mp hw_dvd_nat
  obtain ⟨hdel_b, hf_b, hg_b, htr_b⟩ := divstepN_nonpos_batch k hf_odd_st hdk hw0 hw1 hdvd_st
  set i'' : ℕ := i' + k
  have hi''62 : i'' ≤ 62 := by omega
  have hdiv_d : (divstepN i'' st).delta = (divstepN i' st).delta + k := by
    rw [show i'' = i' + k from rfl, divstepN_add]; exact hdel_b
  have hdiv_f : (divstepN i'' st).f = (divstepN i' st).f := by
    rw [show i'' = i' + k from rfl, divstepN_add]; exact hf_b
  have hdiv_g : 2 ^ k * (divstepN i'' st).g = (divstepN i' st).g + w * (divstepN i' st).f := by
    rw [show i'' = i' + k from rfl, divstepN_add]; exact hg_b
  have htr_new : transN i'' st = Trans2x2.mul ⟨2 ^ k, 0, w, 1⟩ (transN i' st) := by
    rw [show i'' = i' + k from rfl, transN_add, htr_b]
  set g'' : ℤ := ((s1.g.toNat : ℤ) + w * (s1.f.toNat : ℤ)) / (2 ^ k : ℤ)
  have hg''_mul : g'' * 2 ^ k = (s1.g.toNat : ℤ) + w * (s1.f.toNat : ℤ) := by
    rcases hw_dvd_nat with ⟨c, hc⟩
    have : g'' = c := by dsimp only [g'']; rw [hc]; exact Int.mul_ediv_cancel_left c (by positivity)
    rw [this, hc]; ring
  have hg''_mod : g'' ≡ (divstepN i'' st).g [ZMOD (2 ^ (64 - i'') : ℤ)] := by
    rw [Int.modEq_iff_dvd] at hcomb_mod ⊢
    rcases hcomb_mod with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hpow : (2 ^ (64 - i') : ℤ) = (2 ^ k : ℤ) * (2 ^ (64 - i'') : ℤ) := by
      have : 64 - i' = k + (64 - i'') := by omega
      rw [this, pow_add]
    rw [hpow, ← hdiv_g, ← hg''_mul] at hc
    apply mul_left_cancel₀ (by positivity : (2 ^ k : ℤ) ≠ 0)
    calc (2 ^ k : ℤ) * ((divstepN i'' st).g - g'')
        = 2 ^ k * (divstepN i'' st).g - g'' * 2 ^ k := by ring
      _ = (2 ^ k : ℤ) * (2 ^ (64 - i'')) * c := hc
      _ = (2 ^ k : ℤ) * ((2 ^ (64 - i'')) * c) := by ring
  have hf''_mod : f' ≡ (divstepN i'' st).f [ZMOD (2 ^ (64 - i'') : ℤ)] := by
    rw [hdiv_f]
    have hdvd_f : (2 ^ (64 - i'') : ℤ) ∣ (2 ^ (64 - i') : ℤ) := by
      have : 2 ^ (64 - i'') ∣ 2 ^ (64 - i') := Nat.pow_dvd_pow 2 (by omega)
      exact_mod_cast this
    exact Int.ModEq.of_dvd hdvd_f hfmod'
  refine ⟨i'', k, by omega, hi''62,
    (transN i' st).u, (transN i' st).v, f', g'', by omega, hi''62,
    ?_, ?_, hf''_mod, hg''_mod, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htr_new]; simp [mul_comm]
  · rw [htr_new]; simp [mul_comm]
  · rw [hcancel_eq]; dsimp only; omega
  · rw [hcancel_eq]; dsimp only
    rw [hg''_mul, ofInt_add, ofInt_mul, ofInt_toNat, ofInt_toNat, ofInt_toNat, BitVec.mul_comm wBV]
  · rw [hcancel_eq]; exact hsf'
  · rw [hcancel_eq, htr_new]; dsimp only
    simp only [Trans2x2.mul_r, one_mul]
    rw [ofInt_add, ofInt_mul, ← hsv', ← hsr', ofInt_toNat, BitVec.add_comm, BitVec.mul_comm wBV]
  · rw [hcancel_eq, htr_new]; dsimp only
    simp only [Trans2x2.mul_q, one_mul]
    rw [ofInt_add, ofInt_mul, ← hsu', ← hsq', ofInt_toNat, BitVec.add_comm, BitVec.mul_comm wBV]
  · rw [hcancel_eq]; exact hsv'
  · rw [hcancel_eq]; exact hsu'
  · rw [hcancel_eq]; dsimp only
    rw [heta', DivstepState.eta_eq, DivstepState.eta_eq, hdiv_d]
    congr 1; ring

private theorem divsteps62Cancel_preserves {st : DivstepState} {s1 : Divsteps62State}
    {i' : ℕ} {f' g' : ℤ}
    (hf0 : Odd st.f) (heta0 : |st.eta| ≤ 683)
    (hi'_lt : i' < 62) (hrem' : s1.rem = 62 - i')
    (hfmod' : f' ≡ (divstepN i' st).f [ZMOD (2 ^ (64 - i') : ℤ)])
    (hgmod' : g' ≡ (divstepN i' st).g [ZMOD (2 ^ (64 - i') : ℤ)])
    (hsg' : s1.g = BitVec.ofInt 64 g') (hsf' : s1.f = BitVec.ofInt 64 f')
    (hsr' : s1.r = BitVec.ofInt 64 (transN i' st).r)
    (hsq' : s1.q = BitVec.ofInt 64 (transN i' st).q)
    (hsv' : s1.v = BitVec.ofInt 64 (transN i' st).v)
    (hsu' : s1.u = BitVec.ofInt 64 (transN i' st).u)
    (heta' : s1.eta = BitVec.ofInt 64 (divstepN i' st).eta)
    (hodd_st : Odd (divstepN i' st).g) (hg_odd_nat : s1.g.toNat % 2 = 1) :
    ∃ (i'' j'' : ℕ), i' < i'' ∧ i'' ≤ 62 ∧
      Divsteps62LoopInvAt st i'' j'' (divsteps62Cancel s1) := by
  by_cases hneg : s1.eta.toInt < 0
  · exact divsteps62Cancel_preserves_neg hf0 heta0 hi'_lt hrem' hfmod' hgmod' hsg' hsf' hsr' hsq'
      hsv' hsu' heta' hodd_st hg_odd_nat hneg
  · exact divsteps62Cancel_preserves_nonneg hf0 heta0 hi'_lt hrem' hfmod' hgmod' hsg' hsf' hsr' hsq'
      hsv' hsu' heta' hneg

private theorem divsteps62Loop_correct :
    ∀ (fuel : ℕ) {st : DivstepState} {s : Divsteps62State} {i j : ℕ},
      Odd st.f → |st.eta| ≤ 683 →
      Divsteps62LoopInvAt st i j s → 62 - i < fuel →
      let sOut := divsteps62Loop fuel s
      sOut.rem = 0 ∧
      sOut.eta = BitVec.ofInt 64 (divstepN 62 st).eta ∧
      sOut.u = BitVec.ofInt 64 (transN 62 st).u ∧
      sOut.v = BitVec.ofInt 64 (transN 62 st).v ∧
      sOut.q = BitVec.ofInt 64 (transN 62 st).q ∧
      sOut.r = BitVec.ofInt 64 (transN 62 st).r
  | 0, _, _, _, _, _, _, _, hfuel => by omega
  | fuel + 1, st, s, i, j, hf0, heta0, hinv, hfuel => by
    obtain ⟨i', f', g', hi_le, hi'62, hrem', hfmod', hgmod', hsg', hsf', hsr', hsq', hsv', hsu',
      heta', hodd'⟩ := divsteps62Shift_preserves hinv
    dsimp only [divsteps62Loop]
    split_ifs with h0
    · have hi'eq : i' = 62 := by omega
      subst hi'eq
      exact ⟨h0, heta', hsu', hsv', hsq', hsr'⟩
    · have hi'_lt : i' < 62 := by omega
      obtain ⟨hodd_st, hg_odd_nat⟩ := hodd' hi'_lt
      obtain ⟨i'', j'', hi'_lt'', _, hinv''⟩ :=
        divsteps62Cancel_preserves hf0 heta0 hi'_lt hrem' hfmod' hgmod' hsg' hsf' hsr' hsq'
          hsv' hsu' heta' hodd_st hg_odd_nat
      exact divsteps62Loop_correct fuel hf0 heta0 hinv'' (by omega)

/-- Main verification theorem for `secp256k1_modinv64_divsteps_62_var` (Section 6.1, Figure 9,
Appendix B Figure 13): for any `st` with odd `st.f` and `|st.eta| ≤ 683`, the 64-bit variable-time
implementation returns the exact final `eta` (both as `BitVec 64` and signed `ℤ`), the exact
62-step transition matrix `transN 62 st` without signed 64-bit overflow, and satisfies the
determinant check `t.det = 2^62` (Figure 13, line 605). -/
theorem divsteps62Var_spec {st : DivstepState} (hf : Odd st.f) (heta : |st.eta| ≤ 683) :
    let res := divsteps62Var (BitVec.ofInt 64 st.eta) (BitVec.ofInt 64 st.f) (BitVec.ofInt 64 st.g)
    res.1 = BitVec.ofInt 64 (divstepN 62 st).eta ∧
    res.1.toInt = (divstepN 62 st).eta ∧
    res.2 = transN 62 st ∧
    res.2.det = 2 ^ 62 := by
  have hinit : Divsteps62LoopInvAt st 0 0
      ⟨BitVec.ofInt 64 st.eta, BitVec.ofInt 64 st.f, BitVec.ofInt 64 st.g,
       1#64, 0#64, 0#64, 1#64, 62⟩ := by
    refine ⟨1, 0, st.f, st.g, le_rfl, by norm_num, ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_, ?_,
      ?_, ?_, ?_⟩
    · simp
    · simp
    · simp [Int.ModEq.refl]
    · simp [Int.ModEq.refl]
    · simp
    · rw [transN_zero, Trans2x2.one_r]; rfl
    · rw [transN_zero, Trans2x2.one_q]; rfl
    · rfl
    · rfl
    · simp
  have hloop := divsteps62Loop_correct 63 hf heta hinit (by norm_num)
  obtain ⟨_, hetaOut, huOut, hvOut, hqOut, hrOut⟩ := hloop
  obtain ⟨hu_lo, hu_hi, hv_lo, hv_hi, hq_lo, hq_hi, hr_lo, hr_hi⟩ := transN_62_fits_int64 st
  have heta_bnd : |(divstepN 62 st).eta| ≤ 745 := by
    have h := divstepN_eta_abs_le 62 st
    push_cast at h
    linarith
  have heta_toInt : (BitVec.ofInt 64 (divstepN 62 st).eta).toInt = (divstepN 62 st).eta := by
    rw [abs_le] at heta_bnd
    exact toInt_ofInt_eq (by linarith) (by linarith)
  have ht_eq : (divsteps62Var (BitVec.ofInt 64 st.eta) (BitVec.ofInt 64 st.f)
      (BitVec.ofInt 64 st.g)).2 = transN 62 st := by
    dsimp only [divsteps62Var]
    rw [huOut, hvOut, hqOut, hrOut]
    ext
    · exact toInt_ofInt_eq hu_lo hu_hi
    · exact toInt_ofInt_eq hv_lo hv_hi
    · exact toInt_ofInt_eq hq_lo hq_hi
    · exact toInt_ofInt_eq hr_lo hr_hi
  refine ⟨hetaOut, by dsimp only [divsteps62Var]; rw [hetaOut]; exact heta_toInt, ht_eq, ?_⟩
  rw [ht_eq]
  exact transN_det 62 st

end Papers.arxiv_2507_17956
